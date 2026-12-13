# Disproving the Hertling–Vujić Conjecture on Binary-Action Nash Equilibria (`43 <= mu(4; 2,2,2,2) <= 45`)

[![CI](https://github.com/ivan-fr/nash-binary-records/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/nash-binary-records/actions/workflows/ci.yml)

**Author:** Ivan Besevic (ESIEE-IT, Pontoise, France — `ivan.besevic@edu.esiee-it.fr`, ORCID [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465))

## Main Results

Let $\mu(m; 2,\dots,2)$ be the maximal number of isolated mixed Nash equilibria in a generic $m$-player binary-action ($2 \times \dots \times 2$) game. While $\mu(2;2,2) = 3$ is classical and $\mu(3;2,2,2) = 9$ was proved by Jahani & von Stengel (2024), Hertling & Vujić (`arXiv:2412.17890`, 2024; v2, Sept. 25, 2026) established the lower bound $\frac{1}{2}(V(m) + !m)$ (giving $37$ for $m=4$) and **conjectured equality for all $m \ge 2$ (Conjecture 4.5)**. Meanwhile, the best known upper bound for $m \ge 4$ remained Vidūnas's derangement bound $V(m)$ (*Ann. Comb.* 21(1), 2017, 131–152), giving $V(4) = 65$.

We **disprove Conjecture 4.5 of Hertling & Vujić** already at the first open case $m=4$, collapsing the interval $[37, 65]$ down to **just two odd integers**:
$$43 \;\le\; \mu(4; 2, 2, 2, 2) \;\le\; 45,$$
and establish a **strict closed-form upper bound improvement over Vidūnas's $V(m)$ for every $m \ge 4$**.

| $m$ | Prev. LB (Hertling–Vujić `arXiv:2412.17890`) | **New LB** | **New UB (Thm. 1.4)** | Vidūnas $V(m)$ (2017) | **UB Saved** |
|---:|---:|---:|---:|---:|---:|
| 4 | 37 | **43** | **45** | 65 | **20** |
| 5 | 185 | 185 | **279** | 326 | **47** |
| 6 | 1111 | 1111 | **1853** | 1957 | **104** |
| 7 | 7777 | 7777 | **13459** | 13700 | **241** |
| 8 | 62217 | 62217 | **109045** | 109601 | **556** |
| 9 | 559953 | 559953 | **985129** | 986410 | **1281** |
| 10 | 5599531 | 5599531 | **9861157** | 9864101 | **2944** |

### 1. Explicit 3-Integer Counterexample $G_{43}$ to Conjecture 4.5 (43 Regular Mixed Nash Equilibria)
The $C_4 \times \mathbb{Z}_2$-symmetric integer game $G_{43}$ with cyclic payoff-difference vector
$$c = (-8,\; 8,\; 13,\; -11,\; 11,\; -13,\; -8,\; 8)$$
admits **43** pairwise distinct, strictly regular mixed Nash equilibria (`8` pure + `12` two-face + `16` three-face + `7` interior, exact Shapley index sum $= +1$), all given by **exact closed-form expressions** in $\mathbb{Q}(\sqrt{5}, \sqrt{329}, \sqrt{10 \pm 3\sqrt{10}})$. We also prove an exact algebraic obstruction showing $n_4 \le 7$ throughout the entire 4-parameter $C_4 \times \mathbb{Z}_2$ slice.

### 2. Universal Upper Bounds via the Opposite-Index Lemma & 3-Cube Double Counting
- **Exact Polynomial Derivative Identity:** For any $2 \times 2 \times 2$ game, $\det J(x,y,z) = -q'(x)$ at every completely mixed equilibrium, forcing opposite Shapley indices ($\idx(p_1) + \idx(p_2) = 0$) whenever $c_3 = 2$.
- **Concrete Game-to-Sign-Pattern Bridge & 4096-Pattern Kernel Proof (`decide`):** Proves simultaneously an independent proof of $\mu(3; 2,2,2) \le 9$, $c_0 + 2c_2 + 4c_3 \le 18$ ($\implies \mu(4; 2,2,2,2) \le 45$), and $3c_0 + 10c_2 + 30c_3 \le 110 \land c_2 + 3c_3 \le 11$ ($\implies$ strict improvement of $\ge 2^{m-3}(8 + m(m-1)/6)$ over $V(m)$ for all $m \ge 5$).

### Scope of Formal Verification in Lean 4.36.0
All Lean proofs compile with zero `sorry`, zero `native_decide`, and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- **Lower bound & obstruction (`Record43.lean`):** Verified **end-to-end from first principles** on `G43` (`G43_has_43_regular_nash_equilibria`, `C4xZ2_interior_obstruction`).
- **Upper bound (`UpperBound.lean`):** Machine-checks the derivative identity (`det_jac_eq_neg_deriv_q`), the opposite-index lemma (`opposite_index_lemma`), the concrete mapping from real $2 \times 2 \times 2$ payoff tables to `Fin 4096` and 2-face index signs (`signBit_signPattern3`, `face2_mix_index_iff_signs`, `face2_negJacDet_sign`), the exhaustive 4096-pattern certificate (`cube3_universal_bounds`), and the double-counting inequalities (`upper_bound_m4_45`, `upper_bound_general_m`). Connecting these formally verified theorems to an arbitrary generic $2^m$ game uses two classical external results (the Shapley/Poincaré–Hopf index theorem on $2\times 2\times 2$ and McKelvey–McLennan's bound $!k$ for $k \ge 4$) and the face-restriction incidence count on paper.

## Reproducibility & Independent Verification

```bash
# 1. Rust homotopy-free polynomial certification (pandsysroots 0.34.0 + pandroots 0.31.0)
cargo run --release

# 2. Independent 250-digit mpmath + SymPy certification
python3 verify_250digits.py

# 3. Formal Lean 4.36.0 proof (zero sorry, zero native_decide, standard axioms only)
(cd lean && lake build)

# 4. Compile AMS LaTeX paper
(cd paper && tectonic nash_binary_records.tex)
```

Verification reads the archived JSON and compares every field with the recomputed results. A mismatch fails without modifying the archive. Run `python3 test_records.py` to test rejection of changed weights in normal and optimized Python. Only use `python3 verify_250digits.py --write` to regenerate the archive intentionally, then inspect the diff.

## Repository Layout

- `src/main.rs` — Homotopy-free Rust certifier (`pandsysroots 0.34.0` + `pandroots 0.31.0`) certifying all 9/9 isolated complex roots of the 4-variable trilinear interior system, all 16 three-face roots, all 12 two-face roots, all 8 pure equilibria, and the 4096-pattern combinatorial bound.
- `verify_250digits.py` & `records_data.json` — Independent 260-digit `mpmath` + `SymPy` verification.
- `lean/NashBinary/` — Lean 4.36.0 formalization (`Game.lean`, `Record43.lean`, `UpperBound.lean`).
- `paper/nash_binary_records.tex` & `paper/nash_binary_records.pdf` — Pure 7-bit ASCII AMS LaTeX paper.
