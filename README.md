# Sharp Bounds on Mixed Nash Equilibria in Generic Binary-Action Games (`43 <= mu(4; 2,2,2,2) <= 45`)

[![CI](https://github.com/ivan-fr/nash-binary-records/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/nash-binary-records/actions/workflows/ci.yml)

**Author:** Ivan Besevic (ESIEE-IT, Pontoise, France — `ivan.besevic@edu.esiee-it.fr`, ORCID [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465))

## Main Results

Let $\mu(m; 2,\dots,2)$ be the maximal number of isolated mixed Nash equilibria in a generic $m$-player binary-action ($2 \times \dots \times 2$) game. Prior to this work, for $m=4$ there was a 9-year-old gap between the lower bound $37$ of Hertling & Vujić (*Int. J. Game Theory*, Sept. 2026, `arXiv:2412.17890`) and the derangement upper bound $V(4) = 65$ of Vidūnas (*Ann. Comb.*, 2017).

We collapse the $m=4$ window $[37, 65]$ down to **just two odd integers**:
$$43 \;\le\; \mu(4; 2, 2, 2, 2) \;\le\; 45,$$
and establish a **strict closed-form upper bound improvement over Vidūnas's $V(m)$ for every $m \ge 4$**.

| $m$ | Prev. LB (Hertling–Vujić 2026) | **New LB** | **New UB (Thm. 1.4)** | Vidūnas $V(m)$ (2017) | **UB Saved** |
|---:|---:|---:|---:|---:|---:|
| 4 | 37 | **43** | **45** | 65 | **20** |
| 5 | 185 | 185 | **279** | 326 | **47** |
| 6 | 1111 | 1111 | **1853** | 1957 | **104** |
| 7 | 7777 | 7777 | **13459** | 13700 | **241** |
| 8 | 62217 | 62217 | **109045** | 109601 | **556** |
| 9 | 559953 | 559953 | **985129** | 986410 | **1281** |
| 10 | 5599531 | 5599531 | **9861157** | 9864101 | **2944** |

### 1. Explicit 3-Integer Game $G_{43}$ with 43 Regular Mixed Nash Equilibria
The $C_4 \times \mathbb{Z}_2$-symmetric integer game $G_{43}$ with cyclic payoff-difference vector
$$c = (-8,\; 8,\; 13,\; -11,\; 11,\; -13,\; -8,\; 8)$$
admits **43** pairwise distinct, strictly regular mixed Nash equilibria (`8` pure + `12` two-face + `16` three-face + `7` interior, exact Shapley index sum $= +1$), all given by **exact closed-form expressions** in $\mathbb{Q}(\sqrt{5}, \sqrt{329}, \sqrt{10 \pm 3\sqrt{10}})$.

### 2. Universal Upper Bounds via the Opposite-Index Lemma & 3-Cube Double Counting
- **Exact Polynomial Derivative Identity:** For any $2 \times 2 \times 2$ game, $\det J(x,y,z) = -q'(x)$ at every completely mixed equilibrium, forcing opposite Shapley indices ($\idx(p_1) + \idx(p_2) = 0$) whenever $c_3 = 2$.
- **4096-Sign-Pattern Kernel Proof (`decide`):** Proves simultaneously $\mu(3; 2,2,2) \le 9$, $c_0 + 2c_2 + 4c_3 \le 18$ ($\implies \mu(4; 2,2,2,2) \le 45$), and $3c_0 + 10c_2 + 30c_3 \le 110 \land c_2 + 3c_3 \le 11$ ($\implies$ strict improvement of $\ge 2^{m-3}(8 + m(m-1)/6)$ over $V(m)$ for all $m \ge 5$).

## Reproducibility & Independent Verification

```bash
# 1. Rust homotopy-free polynomial certification (pandsysroots 0.34.0 + pandroots 0.31.0)
cargo run --release

# 2. Independent 250-digit mpmath + SymPy certification
python3 verify_250digits.py

# 3. Formal Lean 4.36.0 proof (zero sorry, zero native_decide, standard axioms only)
cd lean && lake build

# 4. Compile AMS LaTeX paper
cd paper && tectonic nash_binary_records.tex
```

## Repository Layout

- `src/main.rs` — Homotopy-free Rust certifier (`pandsysroots 0.34.0` + `pandroots 0.31.0`) certifying all 9/9 isolated complex roots of the 4-variable trilinear interior system, all 16 three-face roots, all 12 two-face roots, all 8 pure equilibria, and the 4096-pattern combinatorial bound.
- `verify_250digits.py` & `records_data.json` — Independent 260-digit `mpmath` + `SymPy` verification.
- `lean/NashBinary/` — Complete Lean 4.36.0 formalization (`Game.lean`, `Record43.lean`, `UpperBound.lean`).
- `paper/nash_binary_records.tex` & `paper/nash_binary_records.pdf` — Pure 7-bit ASCII AMS LaTeX paper.
