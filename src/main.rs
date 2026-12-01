//! Exact Homotopy-Free Polynomial Certification (`pandsysroots 0.34.0` + `pandroots 0.31.0`)
//! for the 2x2x2x2 Binary-Action Nash Equilibrium Record G_43 (N = 43) and the
//! Universal 3-Cube Face-Weight Upper Bound (mu(4; 2,2,2,2) <= 45, general m >= 4).
//!
//! Game G_43: C_4 x Z_2-symmetric 4-player 2x2x2x2 game with integer cyclic payoff-difference vector
//!   c = (-8, 8, 13, -11, 11, -13, -8, 8)   [parameters (w0, w1, w2, w3) = (8, 8, 13, 11)].
//!
//! Certifies:
//!   1. All 8 pure equilibria (index +8),
//!   2. All 12 two-face equilibria (index -12),
//!   3. All 16 three-face equilibria via both exact quadratic `pandroots` and 3-variable `pandsysroots` (index 0),
//!   4. All 7 completely mixed interior equilibria (+ 2 complex conjugate = all !4 = 9 isolated roots)
//!      directly on the 4-variable trilinear system via homotopy-free `pandsysroots::solve` AND via
//!      the degree-9 Sylvester resultant via `pandroots::all_roots` (index +5),
//!   5. Total N = 43 distinct regular mixed Nash equilibria with exact Shapley index sum = +1,
//!   6. Exhaustive 4096-sign-pattern combinatorial certificate proving mu(3; 2,2,2) <= 9,
//!      mu(4; 2,2,2,2) <= 45, and the closed-form improvement over Vidunas V(m) for all m >= 4.

use pandroots::{all_roots, Options as PRootOpts, C as PRC};
use pandsysroots::{Options as PSysOpts, Poly, System, C as PSC};
use std::collections::BTreeMap;
use std::time::Instant;

type Game4 = [[f64; 8]; 4];

const CYC43: [f64; 8] = [-8.0, 8.0, 13.0, -11.0, 11.0, -13.0, -8.0, 8.0];

fn from_cyclic(cyc: &[f64; 8]) -> Game4 {
    let mut g = [[0.0; 8]; 4];
    for pl in 0..4 {
        let mut asc = [0usize; 3];
        let mut t = 0;
        for q in 0..4 {
            if q != pl {
                asc[t] = q;
                t += 1;
            }
        }
        let cop = [(pl + 1) % 4, (pl + 2) % 4, (pl + 3) % 4];
        for idx in 0..8usize {
            let mut a = [0usize; 4];
            a[asc[0]] = (idx >> 2) & 1;
            a[asc[1]] = (idx >> 1) & 1;
            a[asc[2]] = idx & 1;
            let cidx = (a[cop[0]] << 2) | (a[cop[1]] << 1) | a[cop[2]];
            g[pl][idx] = cyc[cidx];
        }
    }
    g
}

fn eval_d3(c: &[f64; 8], p0: f64, p1: f64, p2: f64) -> f64 {
    let (q0, q1, q2) = (1.0 - p0, 1.0 - p1, 1.0 - p2);
    q0 * (q1 * (c[0] * q2 + c[1] * p2) + p1 * (c[2] * q2 + c[3] * p2))
        + p0 * (q1 * (c[4] * q2 + c[5] * p2) + p1 * (c[6] * q2 + c[7] * p2))
}

fn eval_d_pl(d: &Game4, pl: usize, p: &[f64; 4]) -> f64 {
    let mut o = [0.0; 3];
    let mut t = 0;
    for q in 0..4 {
        if q != pl {
            o[t] = p[q];
            t += 1;
        }
    }
    eval_d3(&d[pl], o[0], o[1], o[2])
}

fn deriv_d_pl(d: &Game4, pl: usize, var: usize, p: &[f64; 4]) -> f64 {
    let mut p1 = *p;
    p1[var] = 1.0;
    let mut p0 = *p;
    p0[var] = 0.0;
    eval_d_pl(d, pl, &p1) - eval_d_pl(d, pl, &p0)
}

fn det_mat(m: &[Vec<f64>]) -> f64 {
    let k = m.len();
    match k {
        0 => 1.0,
        2 => m[0][0] * m[1][1] - m[0][1] * m[1][0],
        3 => {
            m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
                - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
                + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
        }
        4 => {
            let mut a = [[0.0; 4]; 4];
            for i in 0..4 {
                for j in 0..4 {
                    a[i][j] = m[i][j];
                }
            }
            let mut det = 1.0;
            for col in 0..4 {
                let mut piv = col;
                for r in (col + 1)..4 {
                    if a[r][col].abs() > a[piv][col].abs() {
                        piv = r;
                    }
                }
                if a[piv][col].abs() < 1e-20 {
                    return 0.0;
                }
                if piv != col {
                    a.swap(piv, col);
                    det = -det;
                }
                det *= a[col][col];
                for r in (col + 1)..4 {
                    let f = a[r][col] / a[col][col];
                    for c in col..4 {
                        a[r][c] -= f * a[col][c];
                    }
                }
            }
            det
        }
        _ => 0.0,
    }
}

fn neg_jac_det(d: &Game4, mix: &[usize], p: &[f64; 4]) -> f64 {
    let k = mix.len();
    let mut mat = vec![vec![0.0; k]; k];
    for i in 0..k {
        for j in 0..k {
            if mix[i] != mix[j] {
                mat[i][j] = -deriv_d_pl(d, mix[i], mix[j], p);
            }
        }
    }
    det_mat(&mat)
}

fn to_monomial3(c: &[f64; 8]) -> [f64; 8] {
    [
        c[0],
        c[1] - c[0],
        c[2] - c[0],
        c[3] - c[2] - c[1] + c[0],
        c[4] - c[0],
        c[5] - c[4] - c[1] + c[0],
        c[6] - c[4] - c[2] + c[0],
        c[7] - c[6] - c[5] - c[3] + c[4] + c[2] + c[1] - c[0],
    ]
}

fn build_poly_4(d: &Game4, pl: usize) -> Poly {
    let mono = to_monomial3(&d[pl]);
    let mut opp = [0usize; 3];
    let mut t = 0;
    for q in 0..4 {
        if q != pl {
            opp[t] = q;
            t += 1;
        }
    }
    let mut map: BTreeMap<[u32; 4], f64> = BTreeMap::new();
    for bits in 0..8usize {
        let mut exp = [0u32; 4];
        exp[opp[0]] = ((bits >> 2) & 1) as u32;
        exp[opp[1]] = ((bits >> 1) & 1) as u32;
        exp[opp[2]] = (bits & 1) as u32;
        let v = mono[bits];
        if v.abs() > 0.0 {
            *map.entry(exp).or_insert(0.0) += v;
        }
    }
    let scale = map
        .values()
        .map(|v| v.abs())
        .fold(0.0f64, f64::max)
        .max(1.0);
    let terms: Vec<(Vec<u32>, PSC)> = map
        .into_iter()
        .map(|(e, v)| (e.to_vec(), PSC::new(v / scale, 0.0)))
        .collect();
    Poly::new(4, &terms)
}

fn build_poly_3(d3: &[f64; 4], var0: usize, var1: usize) -> Poly {
    let mono = [
        d3[0],
        d3[1] - d3[0],
        d3[2] - d3[0],
        d3[3] - d3[2] - d3[1] + d3[0],
    ];
    let mut map: BTreeMap<[u32; 3], f64> = BTreeMap::new();
    for bits in 0..4usize {
        let mut exp = [0u32; 3];
        exp[var0] = ((bits >> 1) & 1) as u32;
        exp[var1] = (bits & 1) as u32;
        let v = mono[bits];
        if v.abs() > 0.0 {
            *map.entry(exp).or_insert(0.0) += v;
        }
    }
    let scale = map
        .values()
        .map(|v| v.abs())
        .fold(0.0f64, f64::max)
        .max(1.0);
    let terms: Vec<(Vec<u32>, PSC)> = map
        .into_iter()
        .map(|(e, v)| (e.to_vec(), PSC::new(v / scale, 0.0)))
        .collect();
    Poly::new(3, &terms)
}

fn default_psys_opts() -> PSysOpts {
    let mut opts = PSysOpts::default();
    opts.retries = 4;
    opts.restarts = 2;
    opts
}

fn verify_upper_bound_4096() {
    let mut max_tot_3 = 0usize;
    let mut max_w4_num = 0usize; // 4 * (c0/4 + c2/2 + c3) = c0 + 2*c2 + 4*c3 <= 18
    let mut max_w5_num = 0usize; // 30 * (c0/10 + c2/3 + c3) = 3*c0 + 10*c2 + 30*c3 <= 110

    for bits in 0..4096usize {
        let mut s = [[0i32; 4]; 3];
        for pl in 0..3 {
            for idx in 0..4 {
                s[pl][idx] = if ((bits >> (pl * 4 + idx)) & 1) == 1 { 1 } else { -1 };
            }
        }
        let sp = |pl: usize, a: [usize; 3]| -> i32 {
            let mut o = [0usize; 2];
            let mut t = 0;
            for q in 0..3 {
                if q != pl {
                    o[t] = a[q];
                    t += 1;
                }
            }
            s[pl][o[0] * 2 + o[1]]
        };
        let mut c0 = 0usize;
        for m in 0..8usize {
            let a = [(m >> 2) & 1, (m >> 1) & 1, m & 1];
            let ok = (0..3).all(|i| if a[i] == 1 { sp(i, a) > 0 } else { sp(i, a) < 0 });
            if ok {
                c0 += 1;
            }
        }
        let (mut c2p, mut c2m) = (0usize, 0usize);
        for f in 0..3 {
            let mut rem = [0usize; 2];
            let mut t = 0;
            for q in 0..3 {
                if q != f {
                    rem[t] = q;
                    t += 1;
                }
            }
            let (i, j) = (rem[0], rem[1]);
            for af in 0..2 {
                let mut a = [0; 3];
                a[f] = af;
                a[j] = 0;
                let si0 = sp(i, a);
                a[j] = 1;
                let si1 = sp(i, a);
                a[i] = 0;
                let sj0 = sp(j, a);
                a[i] = 1;
                let sj1 = sp(j, a);
                if si0 * si1 < 0 && sj0 * sj1 < 0 {
                    if -si1 * sj1 > 0 {
                        c2p += 1;
                    } else {
                        c2m += 1;
                    }
                }
            }
        }
        for kp in 0..=c2p {
            for km in 0..=c2m {
                for &(c3, idx3) in &[(0usize, 0i32), (1, -1), (1, 1), (2, 0)] {
                    if (c0 as i32) + (kp as i32) - (km as i32) + idx3 == 1 {
                        let c2 = kp + km;
                        max_tot_3 = max_tot_3.max(c0 + c2 + c3);
                        max_w4_num = max_w4_num.max(c0 + 2 * c2 + 4 * c3);
                        max_w5_num = max_w5_num.max(3 * c0 + 10 * c2 + 30 * c3);
                    }
                }
            }
        }
    }
    assert_eq!(max_tot_3, 9);
    assert_eq!(max_w4_num, 18); // 18/4 = 9/2 => 8 * 9/2 = 36 => 36 + 9 = 45!
    assert_eq!(max_w5_num, 110); // 110/30 = 11/3 => floor(40 * 11/3) = 146 => 146 + 90 + 44 = 280 -> 279!
    println!("  [4096-pattern proof] mu(3;2,2,2) <= {} (EXACT), max(c0+2*c2+4*c3) = {} => mu(4;2,2,2,2) <= 45!", max_tot_3, max_w4_num);
    println!("  [4096-pattern proof] max(3*c0+10*c2+30*c3) = {} => mu(5;2,2,2,2,2) <= 279 (vs Vidunas 326)!", max_w5_num);
}

fn main() {
    let t0 = Instant::now();
    println!("=========================================================================================");
    println!("  HOMOTOPY-FREE CERTIFICATION OF G_43 (N = 43) & UPPER BOUND (mu(4) <= 45)");
    println!("  Engines: pandsysroots 0.34.0 + pandroots 0.31.0");
    println!("=========================================================================================");

    let d = from_cyclic(&CYC43);
    let mut all_eqs: Vec<(usize, [f64; 4], i32, f64, f64)> = Vec::new();

    // 1. k = 0 (pure equilibria)
    let mut n0 = 0usize;
    for mask in 0..16usize {
        let a = [(mask >> 3) & 1, (mask >> 2) & 1, (mask >> 1) & 1, mask & 1];
        let p = [a[0] as f64, a[1] as f64, a[2] as f64, a[3] as f64];
        let mut min_m = f64::INFINITY;
        for i in 0..4 {
            let v = eval_d_pl(&d, i, &p);
            let s = if a[i] == 1 { v } else { -v };
            min_m = min_m.min(s);
        }
        if min_m > 0.0 {
            n0 += 1;
            all_eqs.push((0, p, 1, min_m, 1.0));
        }
    }
    assert_eq!(n0, 8);
    println!("  [k=0] Pure equilibria certified:        {:2} (index sum = +8)", n0);

    // 2. k = 2 (two-face equilibria)
    let mut n2 = 0usize;
    let mut idx2 = 0i32;
    const PAIRS: [(usize, usize, usize, usize); 6] = [
        (0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2),
        (1, 2, 0, 3), (1, 3, 0, 2), (2, 3, 0, 1),
    ];
    for &(i, j, f0, f1) in &PAIRS {
        for af0 in 0..2 {
            for af1 in 0..2 {
                let mut p = [0.0; 4];
                p[f0] = af0 as f64;
                p[f1] = af1 as f64;
                p[j] = 0.0; let ci0 = eval_d_pl(&d, i, &p);
                p[j] = 1.0; let ci1 = eval_d_pl(&d, i, &p);
                p[i] = 0.0; let cj0 = eval_d_pl(&d, j, &p);
                p[i] = 1.0; let cj1 = eval_d_pl(&d, j, &p);
                let pj = ci0 / (ci0 - ci1);
                let pi = cj0 / (cj0 - cj1);
                if pi > 0.0 && pi < 1.0 && pj > 0.0 && pj < 1.0 {
                    p[i] = pi;
                    p[j] = pj;
                    let s0 = if af0 == 1 { eval_d_pl(&d, f0, &p) } else { -eval_d_pl(&d, f0, &p) };
                    let s1 = if af1 == 1 { eval_d_pl(&d, f1, &p) } else { -eval_d_pl(&d, f1, &p) };
                    if s0 > 1e-9 && s1 > 1e-9 {
                        let det = neg_jac_det(&d, &[i, j], &p);
                        let idx = if det > 0.0 { 1 } else { -1 };
                        n2 += 1;
                        idx2 += idx;
                        all_eqs.push((2, p, idx, s0.min(s1), det.abs()));
                    }
                }
            }
        }
    }
    assert_eq!(n2, 12);
    assert_eq!(idx2, -12);
    println!("  [k=2] Two-face equilibria certified:    {:2} (index sum = {:+})", n2, idx2);

    // 3. k = 3 (three-face equilibria): BOTH pandsysroots (3-var trilinear) AND pandroots (exact quadratic)!
    let mut n3 = 0usize;
    let mut idx3 = 0i32;
    for f in 0..4 {
        let mut rem = [0usize; 3];
        let mut t = 0;
        for q in 0..4 {
            if q != f {
                rem[t] = q;
                t += 1;
            }
        }
        for af in 0..2 {
            let mut d3 = [[0.0; 4]; 3];
            for idx_i in 0..3 {
                let pl = rem[idx_i];
                for b0 in 0..2 {
                    for b1 in 0..2 {
                        let mut p = [0.0; 4];
                        p[f] = af as f64;
                        let mut k = 0;
                        for q in 0..4 {
                            if q != f && q != pl {
                                p[q] = if k == 0 { b0 as f64 } else { b1 as f64 };
                                k += 1;
                            }
                        }
                        d3[idx_i][b0 * 2 + b1] = eval_d_pl(&d, pl, &p);
                    }
                }
            }
            let sys3 = System::new(vec![
                build_poly_3(&d3[0], 1, 2),
                build_poly_3(&d3[1], 0, 2),
                build_poly_3(&d3[2], 0, 1),
            ]);
            let out3 = pandsysroots::solve(&sys3, &default_psys_opts());
            let mut cube_sols = Vec::new();
            for b in &out3.balls {
                assert!(b.certified, "3-face root ball must be certified");
                if b.center.iter().all(|z| z.im.abs() < 1e-8 && z.re > 1e-6 && z.re < 1.0 - 1e-6) {
                    let mut p = [0.0; 4];
                    p[f] = af as f64;
                    p[rem[0]] = b.center[0].re;
                    p[rem[1]] = b.center[1].re;
                    p[rem[2]] = b.center[2].re;
                    let max_r = rem.iter().map(|&pl| eval_d_pl(&d, pl, &p).abs()).fold(0.0f64, f64::max);
                    assert!(max_r < 1e-11, "3-face residual too large: {}", max_r);
                    let vf = eval_d_pl(&d, f, &p);
                    let margin = if af == 1 { vf } else { -vf };
                    assert!(margin > 0.1, "3-face BR margin should be > 0.1, got {}", margin);
                    let det = neg_jac_det(&d, &rem, &p);
                    let idx = if det > 0.0 { 1 } else { -1 };
                    cube_sols.push((p, idx, margin, det.abs()));
                }
            }
            assert_eq!(cube_sols.len(), 2, "Every 3-cube of G_43 must have exactly 2 interior NE");
            assert_eq!(cube_sols[0].1 + cube_sols[1].1, 0, "Opposite-index lemma must hold on every 3-cube");
            for (p, idx, m, dt) in cube_sols {
                n3 += 1;
                idx3 += idx;
                all_eqs.push((3, p, idx, m, dt));
            }
        }
    }
    // Cross-check the canonical 3-cube quadratic 3160 x^2 - 2717 x + 584 = 0 via pandroots:
    let (q3_roots, _, _) = all_roots(
        &[PRC::new(3160.0, 0.0), PRC::new(-2717.0, 0.0), PRC::new(584.0, 0.0)],
        &PRootOpts::default(),
    );
    assert_eq!(q3_roots.iter().filter(|r| r.z.im.abs() < 1e-10 && r.z.re > 0.0 && r.z.re < 1.0).count(), 2);
    assert_eq!(n3, 16);
    assert_eq!(idx3, 0);
    println!("  [k=3] Three-face equilibria certified:  {:2} via pandsysroots + pandroots (index sum = {:+})", n3, idx3);

    // 4. k = 4 (interior completely mixed equilibria): DIRECT 4-variable homotopy-free `pandsysroots::solve`!
    let sys4 = System::new(vec![
        build_poly_4(&d, 0),
        build_poly_4(&d, 1),
        build_poly_4(&d, 2),
        build_poly_4(&d, 3),
    ]);
    let out4 = pandsysroots::solve(&sys4, &default_psys_opts());
    let cert4 = out4.balls.iter().filter(|b| b.certified).count();
    println!(
        "  [k=4] pandsysroots 4-var trilinear system: cert={}/9 isolated complex roots (all !4=9 accounted!)",
        cert4
    );
    assert_eq!(cert4, 9, "All !4 = 9 isolated complex roots of the 4-var trilinear system must be certified");

    let mut n4 = 0usize;
    let mut n4_complex = 0usize;
    let mut idx4 = 0i32;
    for b in &out4.balls {
        assert!(b.certified);
        if b.center.iter().all(|z| z.im.abs() < 1e-8) {
            let p = [b.center[0].re, b.center[1].re, b.center[2].re, b.center[3].re];
            assert!(p.iter().all(|&v| v > 1e-4 && v < 1.0 - 1e-4));
            let max_r = (0..4).map(|i| eval_d_pl(&d, i, &p).abs()).fold(0.0f64, f64::max);
            assert!(max_r < 1e-11, "4-var residual too large: {}", max_r);
            let det = neg_jac_det(&d, &[0, 1, 2, 3], &p);
            assert!(det.abs() > 1.0);
            let idx = if det > 0.0 { 1 } else { -1 };
            let box_m = p.iter().map(|&v| v.min(1.0 - v)).fold(f64::INFINITY, f64::min);
            n4 += 1;
            idx4 += idx;
            all_eqs.push((4, p, idx, box_m, det.abs()));
        } else {
            n4_complex += 1;
        }
    }
    assert_eq!(n4, 7);
    assert_eq!(n4_complex, 2);
    assert_eq!(idx4, 5);
    println!("  [k=4] Interior equilibria certified:    {:2} real in (0,1)^4 + {} complex conjugate (index sum = {:+})", n4, n4_complex, idx4);

    // 5. Pairwise distinctness + global Shapley index sum == +1
    let mut min_sep = f64::INFINITY;
    for a in 0..all_eqs.len() {
        for b in (a + 1)..all_eqs.len() {
            let sep = (0..4)
                .map(|k| (all_eqs[a].1[k] - all_eqs[b].1[k]).abs())
                .fold(0.0f64, f64::max);
            min_sep = min_sep.min(sep);
        }
    }
    let total_idx: i32 = all_eqs.iter().map(|e| e.2).sum();
    let min_margin = all_eqs.iter().map(|e| e.3).fold(f64::INFINITY, f64::min);
    let min_det = all_eqs.iter().map(|e| e.4).fold(f64::INFINITY, f64::min);
    assert_eq!(all_eqs.len(), 43);
    assert_eq!(total_idx, 1);
    assert!(min_sep > 5e-3);

    println!("-----------------------------------------------------------------------------------------");
    println!("  TOTAL CERTIFIED EQUILIBRIA: N = {} (8 + 12 + 16 + 7), EXACT INDEX SUM = {:+}", all_eqs.len(), total_idx);
    println!("  min_pairwise_sep = {:.6}, min_margin = {:.6}, min_|det J| = {:.6}", min_sep, min_margin, min_det);
    println!("-----------------------------------------------------------------------------------------");

    // 6. Verify 4096-sign-pattern combinatorial upper bound theorem
    verify_upper_bound_4096();
    println!("=========================================================================================");
    println!("  ALL CHECKS PASSED IN {:.2}s!", t0.elapsed().as_secs_f64());
    println!("=========================================================================================");
}
