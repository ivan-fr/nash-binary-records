import NashBinary.Game
import Mathlib.Analysis.Real.Sqrt

/-!
# Exact Closed-Form Certification of 43 Regular Mixed Nash Equilibria for `G43`

We construct the explicit list `equilibria43 : List Profile4` of **43** exact closed-form
mixed strategy profiles for the `C_4 × Z_2`-symmetric integer game `G43` (`w = (8, 8, 13, 11)`):
- `8` pure equilibria (`k = 0`, index `+8`),
- `12` two-face equilibria (`k = 2`, index `-12`),
- `16` three-face equilibria (`k = 3`, index `0`),
- `7` completely mixed interior equilibria (`k = 4`, index `+5`).

Every equilibrium is certified **exactly** (zero numerical approximations, completely proved
in the Lean 4 kernel):
1. `G43_length : equilibria43.length = 43`
2. `G43_all_regular : ∀ p ∈ equilibria43, IsRegularNashEq G43 p`
3. `G43_index_sum : (equilibria43.map (shapleyIndex G43)).sum = 1`
4. `G43_nodup : equilibria43.Nodup`
5. `C4xZ2_interior_obstruction`: exact algebraic proof that within the entire 4-parameter
   `C_4 × Z_2` family, the diagonal, alternating-diagonal, and 4-cycle interior orbits
   cannot simultaneously be real.
-/

namespace NashBinary

/-! ### Exact Radical Constants and Elementary Rational Bounds -/

noncomputable def s5 : ℝ := Real.sqrt 5
noncomputable def s10 : ℝ := Real.sqrt 10
noncomputable def s329 : ℝ := Real.sqrt 329
noncomputable def u4 : ℝ := Real.sqrt ((10 + 3 * s10) / 20)
noncomputable def v4 : ℝ := Real.sqrt ((10 - 3 * s10) / 20)

lemma s5_sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
lemma s10_sq : s10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
lemma s329_sq : s329 ^ 2 = 329 := Real.sq_sqrt (by norm_num)

lemma s5_pos : 0 < s5 := Real.sqrt_pos.mpr (by norm_num)
lemma s10_pos : 0 < s10 := Real.sqrt_pos.mpr (by norm_num)
lemma s329_pos : 0 < s329 := Real.sqrt_pos.mpr (by norm_num)

lemma s5_bounds : (223 / 100 : ℝ) < s5 ∧ s5 < 224 / 100 := by
  have h0 := s5_pos; have hsq := s5_sq
  constructor <;> nlinarith

lemma s10_bounds : (31622 / 10000 : ℝ) < s10 ∧ s10 < 31623 / 10000 := by
  have h0 := s10_pos; have hsq := s10_sq
  constructor <;> nlinarith

lemma s329_bounds : (1813 / 100 : ℝ) < s329 ∧ s329 < 1814 / 100 := by
  have h0 := s329_pos; have hsq := s329_sq
  constructor <;> nlinarith

lemma u4_arg_pos : 0 < (10 + 3 * s10) / 20 := by linarith [s10_pos]
lemma v4_arg_pos : 0 < (10 - 3 * s10) / 20 := by linarith [s10_bounds.2]

lemma u4_sq : u4 ^ 2 = (10 + 3 * s10) / 20 := Real.sq_sqrt (le_of_lt u4_arg_pos)
lemma v4_sq : v4 ^ 2 = (10 - 3 * s10) / 20 := Real.sq_sqrt (le_of_lt v4_arg_pos)
lemma u4_pos : 0 < u4 := Real.sqrt_pos.mpr u4_arg_pos
lemma v4_pos : 0 < v4 := Real.sqrt_pos.mpr v4_arg_pos

lemma u4_mul_v4 : u4 * v4 = s10 / 20 := by
  have hsq : (u4 * v4) ^ 2 = (s10 / 20) ^ 2 := by
    calc (u4 * v4) ^ 2 = u4 ^ 2 * v4 ^ 2 := by ring
      _ = ((10 + 3 * s10) / 20) * ((10 - 3 * s10) / 20) := by rw [u4_sq, v4_sq]
      _ = (100 - 9 * s10 ^ 2) / 400 := by ring
      _ = (100 - 9 * 10) / 400 := by rw [s10_sq]
      _ = 10 / 400 := by norm_num
      _ = s10 ^ 2 / 400 := by rw [s10_sq]
      _ = (s10 / 20) ^ 2 := by ring
  have hpos1 : 0 < u4 * v4 := mul_pos u4_pos v4_pos
  have hpos2 : 0 < s10 / 20 := by linarith [s10_pos]
  nlinarith

lemma u4_bounds : (987 / 1000 : ℝ) < u4 ∧ u4 < 988 / 1000 := by
  have h1 := s10_bounds.1; have h2 := s10_bounds.2
  have h0 := u4_pos; have hsq := u4_sq
  constructor <;> nlinarith

lemma v4_bounds : (160 / 1000 : ℝ) < v4 ∧ v4 < 161 / 1000 := by
  have h1 := s10_bounds.1; have h2 := s10_bounds.2
  have h0 := v4_pos; have hsq := v4_sq
  constructor <;> nlinarith

/-! ### Explicit `4 x 4` Determinant Expansion and `derivD G43` Lemmas -/

lemma det_fin4 (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) - M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) - M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove]
  norm_num [Fin.lt_def]
  ring

lemma mix_cond {D : Game4} {p : Profile4} {i : Fin 4}
    (hm : isMixing p i) (hev : evalD D i p = 0) :
    0 ≤ p i ∧ p i ≤ 1 ∧ (p i = 0 → evalD D i p < 0) ∧
    (p i = 1 → 0 < evalD D i p) ∧ (isMixing p i → evalD D i p = 0) :=
  ⟨le_of_lt hm.1, le_of_lt hm.2,
   fun hz => by linarith [hm.1], fun ho => by linarith [hm.2], fun _ => hev⟩

lemma pure0_cond {D : Game4} {p : Profile4} {i : Fin 4}
    (hp : p i = 0) (hev : evalD D i p < 0) :
    0 ≤ p i ∧ p i ≤ 1 ∧ (p i = 0 → evalD D i p < 0) ∧
    (p i = 1 → 0 < evalD D i p) ∧ (isMixing p i → evalD D i p = 0) :=
  ⟨by rw [hp], by rw [hp]; norm_num, fun _ => hev,
   fun ho => by rw [hp] at ho; norm_num at ho,
   fun hm => by have := hm.1; rw [hp] at this; linarith⟩

lemma pure1_cond {D : Game4} {p : Profile4} {i : Fin 4}
    (hp : p i = 1) (hev : 0 < evalD D i p) :
    0 ≤ p i ∧ p i ≤ 1 ∧ (p i = 0 → evalD D i p < 0) ∧
    (p i = 1 → 0 < evalD D i p) ∧ (isMixing p i → evalD D i p = 0) :=
  ⟨by rw [hp]; norm_num, by rw [hp],
   fun hz => by rw [hp] at hz; norm_num at hz, fun _ => hev,
   fun hm => by have := hm.2; rw [hp] at this; linarith⟩

lemma derivD_G43_01 (p : Profile4) :
    derivD G43 0 1 p = evalCyc43 1 (p 2) (p 3) - evalCyc43 0 (p 2) (p 3) := by
  simp [derivD, evalD_G43_0]

lemma derivD_G43_02 (p : Profile4) :
    derivD G43 0 2 p = evalCyc43 (p 1) 1 (p 3) - evalCyc43 (p 1) 0 (p 3) := by
  simp [derivD, evalD_G43_0]

lemma derivD_G43_03 (p : Profile4) :
    derivD G43 0 3 p = evalCyc43 (p 1) (p 2) 1 - evalCyc43 (p 1) (p 2) 0 := by
  simp [derivD, evalD_G43_0]

lemma derivD_G43_10 (p : Profile4) :
    derivD G43 1 0 p = evalCyc43 (p 2) (p 3) 1 - evalCyc43 (p 2) (p 3) 0 := by
  simp [derivD, evalD_G43_1]

lemma derivD_G43_12 (p : Profile4) :
    derivD G43 1 2 p = evalCyc43 1 (p 3) (p 0) - evalCyc43 0 (p 3) (p 0) := by
  simp [derivD, evalD_G43_1]

lemma derivD_G43_13 (p : Profile4) :
    derivD G43 1 3 p = evalCyc43 (p 2) 1 (p 0) - evalCyc43 (p 2) 0 (p 0) := by
  simp [derivD, evalD_G43_1]

lemma derivD_G43_20 (p : Profile4) :
    derivD G43 2 0 p = evalCyc43 (p 3) 1 (p 1) - evalCyc43 (p 3) 0 (p 1) := by
  simp [derivD, evalD_G43_2]

lemma derivD_G43_21 (p : Profile4) :
    derivD G43 2 1 p = evalCyc43 (p 3) (p 0) 1 - evalCyc43 (p 3) (p 0) 0 := by
  simp [derivD, evalD_G43_2]

lemma derivD_G43_23 (p : Profile4) :
    derivD G43 2 3 p = evalCyc43 1 (p 0) (p 1) - evalCyc43 0 (p 0) (p 1) := by
  simp [derivD, evalD_G43_2]

lemma derivD_G43_30 (p : Profile4) :
    derivD G43 3 0 p = evalCyc43 1 (p 1) (p 2) - evalCyc43 0 (p 1) (p 2) := by
  simp [derivD, evalD_G43_3]

lemma derivD_G43_31 (p : Profile4) :
    derivD G43 3 1 p = evalCyc43 (p 0) 1 (p 2) - evalCyc43 (p 0) 0 (p 2) := by
  simp [derivD, evalD_G43_3]

lemma derivD_G43_32 (p : Profile4) :
    derivD G43 3 2 p = evalCyc43 (p 0) (p 1) 1 - evalCyc43 (p 0) (p 1) 0 := by
  simp [derivD, evalD_G43_3]

lemma negJacDet_pure {D : Game4} {p : Profile4} (hp : ∀ i, ¬ isMixing p i) :
    negJacDet D p = 1 := by
  have hmat : negJacMat D p = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    simp [negJacMat, hp i, Matrix.one_apply]
  rw [negJacDet, hmat, Matrix.det_one]

lemma negJacDet_mix01 {D : Game4} {p : Profile4}
    (h0 : isMixing p 0) (h1 : isMixing p 1) (h2 : ¬ isMixing p 2) (h3 : ¬ isMixing p 3) :
    negJacDet D p = -derivD D 0 1 p * derivD D 1 0 p := by
  unfold negJacDet
  rw [det_fin4]
  simp only [negJacMat, Matrix.of_apply, h0, h1, h2, h3, ↓reduceIte]
  norm_num

lemma negJacDet_mix02 {D : Game4} {p : Profile4}
    (h0 : isMixing p 0) (h1 : ¬ isMixing p 1) (h2 : isMixing p 2) (h3 : ¬ isMixing p 3) :
    negJacDet D p = -derivD D 0 2 p * derivD D 2 0 p := by
  unfold negJacDet
  rw [det_fin4]
  simp only [negJacMat, Matrix.of_apply, h0, h1, h2, h3, ↓reduceIte]
  norm_num

lemma negJacDet_mix012 {D : Game4} {p : Profile4}
    (h0 : isMixing p 0) (h1 : isMixing p 1) (h2 : isMixing p 2) (h3 : ¬ isMixing p 3) :
    negJacDet D p =
      -(derivD D 0 1 p * derivD D 1 2 p * derivD D 2 0 p +
        derivD D 0 2 p * derivD D 1 0 p * derivD D 2 1 p) := by
  unfold negJacDet
  rw [det_fin4]
  simp only [negJacMat, Matrix.of_apply, h0, h1, h2, h3, ↓reduceIte]
  norm_num
  ring

lemma negJacDet_mix0123 {D : Game4} {p : Profile4}
    (h0 : isMixing p 0) (h1 : isMixing p 1) (h2 : isMixing p 2) (h3 : isMixing p 3) :
    negJacDet D p =
      let a01 := derivD D 0 1 p; let a02 := derivD D 0 2 p; let a03 := derivD D 0 3 p
      let a10 := derivD D 1 0 p; let a12 := derivD D 1 2 p; let a13 := derivD D 1 3 p
      let a20 := derivD D 2 0 p; let a21 := derivD D 2 1 p; let a23 := derivD D 2 3 p
      let a30 := derivD D 3 0 p; let a31 := derivD D 3 1 p; let a32 := derivD D 3 2 p
      a01 * a10 * a23 * a32 + a02 * a20 * a13 * a31 + a03 * a30 * a12 * a21
      - a01 * a12 * a23 * a30 - a01 * a13 * a32 * a20
      - a02 * a21 * a13 * a30 - a02 * a23 * a31 * a10
      - a03 * a31 * a12 * a20 - a03 * a32 * a21 * a10 := by
  unfold negJacDet
  rw [det_fin4]
  simp only [negJacMat, Matrix.of_apply, h0, h1, h2, h3, ↓reduceIte]
  norm_num
  ring

/-! ### The 10 Exact Base Orbit Representatives of `G43` -/

def p0a : Profile4 := ![0, 0, 0, 0]
def p0b : Profile4 := ![1, 1, 0, 0]
def p0c : Profile4 := ![1, 0, 1, 0]

noncomputable def p2a : Profile4 := ![13 / 24, 8 / 21, 0, 1]
noncomputable def p2b : Profile4 := ![8 / 21, 0, 8 / 21, 0]

noncomputable def p3a : Profile4 :=
  ![(2717 - s329) / 6320, 69 / 80 + s329 / 560, (797 - s329) / 1280, 0]

noncomputable def p3b : Profile4 :=
  ![(2717 + s329) / 6320, 69 / 80 - s329 / 560, (797 + s329) / 1280, 0]

noncomputable def p4a : Profile4 := ![1 / 2, 1 / 2, 1 / 2, 1 / 2]

noncomputable def p4b : Profile4 :=
  ![(5 + s5) / 10, (5 + s5) / 10, (5 + s5) / 10, (5 + s5) / 10]

noncomputable def p4c : Profile4 :=
  ![(1 + u4) / 2, (1 + v4) / 2, (1 - u4) / 2, (1 - v4) / 2]

/-! ### Exact Regularity & Shapley Index Proofs for Each of the 10 Representatives -/

lemma p0a_cert : IsRegularNashEq G43 p0a ∧ shapleyIndex G43 p0a = 1 := by
  have hdet : negJacDet G43 p0a = 1 := by
    apply negJacDet_pure; intro i; fin_cases i <;> simp [p0a, isMixing]
  refine ⟨⟨fun i => ?_, by rw [hdet]; norm_num⟩, shapleyIndex_pos (by rw [hdet]; norm_num)⟩
  fin_cases i <;>
    simp [p0a, isMixing, evalD_G43_0, evalD_G43_1, evalD_G43_2, evalD_G43_3, evalCyc43, evalD3, cyc43]

lemma p0b_cert : IsRegularNashEq G43 p0b ∧ shapleyIndex G43 p0b = 1 := by
  have hdet : negJacDet G43 p0b = 1 := by
    apply negJacDet_pure; intro i; fin_cases i <;> simp [p0b, isMixing]
  refine ⟨⟨fun i => ?_, by rw [hdet]; norm_num⟩, shapleyIndex_pos (by rw [hdet]; norm_num)⟩
  fin_cases i <;>
    simp [p0b, isMixing, evalD_G43_0, evalD_G43_1, evalD_G43_2, evalD_G43_3, evalCyc43, evalD3, cyc43]

lemma p0c_cert : IsRegularNashEq G43 p0c ∧ shapleyIndex G43 p0c = 1 := by
  have hdet : negJacDet G43 p0c = 1 := by
    apply negJacDet_pure; intro i; fin_cases i <;> simp [p0c, isMixing]
  refine ⟨⟨fun i => ?_, by rw [hdet]; norm_num⟩, shapleyIndex_pos (by rw [hdet]; norm_num)⟩
  fin_cases i <;>
    simp [p0c, isMixing, evalD_G43_0, evalD_G43_1, evalD_G43_2, evalD_G43_3, evalCyc43, evalD3, cyc43]

lemma p2a_cert : IsRegularNashEq G43 p2a ∧ shapleyIndex G43 p2a = -1 := by
  have h0 : isMixing p2a 0 := by simp [p2a, isMixing]; norm_num
  have h1 : isMixing p2a 1 := by simp [p2a, isMixing]; norm_num
  have h2 : ¬ isMixing p2a 2 := by simp [p2a, isMixing]
  have h3 : ¬ isMixing p2a 3 := by simp [p2a, isMixing]
  have hdet : negJacDet G43 p2a = -504 := by
    rw [negJacDet_mix01 h0 h1 h2 h3, derivD_G43_01, derivD_G43_10]
    simp only [p2a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      evalCyc43, evalD3, cyc43]
    norm_num
  refine ⟨⟨fun i => ?_, by rw [hdet]; norm_num⟩, shapleyIndex_neg (by rw [hdet]; norm_num)⟩
  match i with
  | 0 => exact mix_cond h0 (by rw [evalD_G43_0]; simp only [p2a, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, evalCyc43, evalD3, cyc43]; norm_num)
  | 1 => exact mix_cond h1 (by rw [evalD_G43_1]; simp only [p2a, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, evalCyc43, evalD3, cyc43]; norm_num)
  | 2 => exact pure0_cond (by simp [p2a]) (by rw [evalD_G43_2]; simp only [p2a,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, evalCyc43, evalD3, cyc43]; norm_num)
  | 3 => exact pure1_cond (by simp [p2a]) (by rw [evalD_G43_3]; simp only [p2a,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, evalCyc43, evalD3, cyc43]; norm_num)

lemma p2b_cert : IsRegularNashEq G43 p2b ∧ shapleyIndex G43 p2b = -1 := by
  have h0 : isMixing p2b 0 := by simp [p2b, isMixing]; norm_num
  have h1 : ¬ isMixing p2b 1 := by simp [p2b, isMixing]
  have h2 : isMixing p2b 2 := by simp [p2b, isMixing]; norm_num
  have h3 : ¬ isMixing p2b 3 := by simp [p2b, isMixing]
  have hdet : negJacDet G43 p2b = -441 := by
    rw [negJacDet_mix02 h0 h1 h2 h3, derivD_G43_02, derivD_G43_20]
    simp only [p2b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      evalCyc43, evalD3, cyc43]
    norm_num
  refine ⟨⟨fun i => ?_, by rw [hdet]; norm_num⟩, shapleyIndex_neg (by rw [hdet]; norm_num)⟩
  match i with
  | 0 => exact mix_cond h0 (by rw [evalD_G43_0]; simp only [p2b, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, evalCyc43, evalD3, cyc43]; norm_num)
  | 1 => exact pure0_cond (by simp [p2b]) (by rw [evalD_G43_1]; simp only [p2b,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, evalCyc43, evalD3, cyc43]; norm_num)
  | 2 => exact mix_cond h2 (by rw [evalD_G43_2]; simp only [p2b, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, evalCyc43, evalD3, cyc43]; norm_num)
  | 3 => exact pure0_cond (by simp [p2b]) (by rw [evalD_G43_3]; simp only [p2b,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, evalCyc43, evalD3, cyc43]; norm_num)

lemma p3a_cert : IsRegularNashEq G43 p3a ∧ shapleyIndex G43 p3a = -1 := by
  have hb := s329_bounds
  have hsq : s329 ^ 2 - 329 = 0 := sub_eq_zero.mpr s329_sq
  have h0 : isMixing p3a 0 := by simp [p3a, isMixing]; constructor <;> linarith
  have h1 : isMixing p3a 1 := by simp [p3a, isMixing]; constructor <;> linarith
  have h2 : isMixing p3a 2 := by simp [p3a, isMixing]; constructor <;> linarith
  have h3 : ¬ isMixing p3a 3 := by simp [p3a, isMixing]
  have hdet : negJacDet G43 p3a = -s329 := by
    rw [negJacDet_mix012 h0 h1 h2 h3, derivD_G43_01, derivD_G43_12, derivD_G43_20,
      derivD_G43_02, derivD_G43_10, derivD_G43_21]
    simp only [p3a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      evalCyc43, evalD3, cyc43]
    linear_combination (s329 / 35392 : ℝ) * hsq
  have hdet_neg : negJacDet G43 p3a < 0 := by rw [hdet]; linarith [s329_pos]
  refine ⟨⟨fun i => ?_, ne_of_lt hdet_neg⟩, shapleyIndex_neg hdet_neg⟩
  match i with
  | 0 =>
    refine mix_cond h0 ?_
    rw [evalD_G43_0]
    simp only [p3a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      evalCyc43, evalD3, cyc43]
    linear_combination (1 / 17920 : ℝ) * hsq
  | 1 =>
    refine mix_cond h1 ?_
    rw [evalD_G43_1]
    simp only [p3a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      evalCyc43, evalD3, cyc43]
    linear_combination (-(1 / 202240 : ℝ)) * hsq
  | 2 =>
    refine mix_cond h2 ?_
    rw [evalD_G43_2]
    simp only [p3a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      evalCyc43, evalD3, cyc43]
    linear_combination (1 / 88480 : ℝ) * hsq
  | 3 =>
    refine pure0_cond (by simp [p3a]) ?_
    have hev : evalD G43 3 p3a = -615859 / 2022400 + 68969 * s329 / 14156800 := by
      rw [evalD_G43_3]
      simp only [p3a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        evalCyc43, evalD3, cyc43]
      linear_combination ((s329 + 489) / 56627200 : ℝ) * hsq
    rw [hev]; linarith

lemma p3b_cert : IsRegularNashEq G43 p3b ∧ shapleyIndex G43 p3b = 1 := by
  have hb := s329_bounds
  have hsq : s329 ^ 2 - 329 = 0 := sub_eq_zero.mpr s329_sq
  have h0 : isMixing p3b 0 := by simp [p3b, isMixing]; constructor <;> linarith
  have h1 : isMixing p3b 1 := by simp [p3b, isMixing]; constructor <;> linarith
  have h2 : isMixing p3b 2 := by simp [p3b, isMixing]; constructor <;> linarith
  have h3 : ¬ isMixing p3b 3 := by simp [p3b, isMixing]
  have hdet : negJacDet G43 p3b = s329 := by
    rw [negJacDet_mix012 h0 h1 h2 h3, derivD_G43_01, derivD_G43_12, derivD_G43_20,
      derivD_G43_02, derivD_G43_10, derivD_G43_21]
    simp only [p3b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      evalCyc43, evalD3, cyc43]
    linear_combination (-(s329 / 35392 : ℝ)) * hsq
  have hdet_pos : 0 < negJacDet G43 p3b := by rw [hdet]; exact s329_pos
  refine ⟨⟨fun i => ?_, ne_of_gt hdet_pos⟩, shapleyIndex_pos hdet_pos⟩
  match i with
  | 0 =>
    refine mix_cond h0 ?_
    rw [evalD_G43_0]
    simp only [p3b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      evalCyc43, evalD3, cyc43]
    linear_combination (1 / 17920 : ℝ) * hsq
  | 1 =>
    refine mix_cond h1 ?_
    rw [evalD_G43_1]
    simp only [p3b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      evalCyc43, evalD3, cyc43]
    linear_combination (-(1 / 202240 : ℝ)) * hsq
  | 2 =>
    refine mix_cond h2 ?_
    rw [evalD_G43_2]
    simp only [p3b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      evalCyc43, evalD3, cyc43]
    linear_combination (1 / 88480 : ℝ) * hsq
  | 3 =>
    refine pure0_cond (by simp [p3b]) ?_
    have hev : evalD G43 3 p3b = -615859 / 2022400 - 68969 * s329 / 14156800 := by
      rw [evalD_G43_3]
      simp only [p3b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        evalCyc43, evalD3, cyc43]
      linear_combination ((-s329 + 489) / 56627200 : ℝ) * hsq
    rw [hev]; linarith

lemma p4a_cert : IsRegularNashEq G43 p4a ∧ shapleyIndex G43 p4a = -1 := by
  have hm : ∀ i, isMixing p4a i := fun i => by fin_cases i <;> simp [p4a, isMixing] <;> norm_num
  have hdet : negJacDet G43 p4a = -240 := by
    rw [negJacDet_mix0123 (hm 0) (hm 1) (hm 2) (hm 3),
      derivD_G43_01, derivD_G43_02, derivD_G43_03, derivD_G43_10, derivD_G43_12, derivD_G43_13,
      derivD_G43_20, derivD_G43_21, derivD_G43_23, derivD_G43_30, derivD_G43_31, derivD_G43_32]
    simp only [p4a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      evalCyc43, evalD3, cyc43]
    norm_num
  refine ⟨⟨fun i => ?_, by rw [hdet]; norm_num⟩, shapleyIndex_neg (by rw [hdet]; norm_num)⟩
  match i with
  | 0 => exact mix_cond (hm 0) (by rw [evalD_G43_0]; simp only [p4a, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, evalCyc43, evalD3, cyc43]; norm_num)
  | 1 => exact mix_cond (hm 1) (by rw [evalD_G43_1]; simp only [p4a, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, evalCyc43, evalD3, cyc43]; norm_num)
  | 2 => exact mix_cond (hm 2) (by rw [evalD_G43_2]; simp only [p4a, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, evalCyc43, evalD3, cyc43]; norm_num)
  | 3 => exact mix_cond (hm 3) (by rw [evalD_G43_3]; simp only [p4a, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, evalCyc43, evalD3, cyc43]; norm_num)

lemma p4b_cert : IsRegularNashEq G43 p4b ∧ shapleyIndex G43 p4b = 1 := by
  have hb := s5_bounds
  have hsq : s5 ^ 2 - 5 = 0 := sub_eq_zero.mpr s5_sq
  have hm : ∀ i, isMixing p4b i := fun i => by
    fin_cases i <;> simp [p4b, isMixing] <;> constructor <;> linarith
  have hev_cyc : evalCyc43 ((5 + s5) / 10) ((5 + s5) / 10) ((5 + s5) / 10) = 0 := by
    simp only [evalCyc43, evalD3, cyc43]
    linear_combination (2 / 25 : ℝ) * s5 * hsq
  have hd1 : evalCyc43 1 ((5 + s5) / 10) ((5 + s5) / 10) -
      evalCyc43 0 ((5 + s5) / 10) ((5 + s5) / 10) = 3 := by
    simp only [evalCyc43, evalD3, cyc43]
    linear_combination (4 / 5 : ℝ) * hsq
  have hd2 : evalCyc43 ((5 + s5) / 10) 1 ((5 + s5) / 10) -
      evalCyc43 ((5 + s5) / 10) 0 ((5 + s5) / 10) = 5 := by
    simp only [evalCyc43, evalD3, cyc43]
    linear_combination (4 / 5 : ℝ) * hsq
  have hd3 : evalCyc43 ((5 + s5) / 10) ((5 + s5) / 10) 1 -
      evalCyc43 ((5 + s5) / 10) ((5 + s5) / 10) 0 = 0 := by
    simp only [evalCyc43, evalD3, cyc43]
    linear_combination (4 / 5 : ℝ) * hsq
  have hdet : negJacDet G43 p4b = 544 := by
    rw [negJacDet_mix0123 (hm 0) (hm 1) (hm 2) (hm 3),
      derivD_G43_01, derivD_G43_02, derivD_G43_03, derivD_G43_10, derivD_G43_12, derivD_G43_13,
      derivD_G43_20, derivD_G43_21, derivD_G43_23, derivD_G43_30, derivD_G43_31, derivD_G43_32]
    simp only [p4b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hd1, hd2, hd3]
    norm_num
  refine ⟨⟨fun i => ?_, by rw [hdet]; norm_num⟩, shapleyIndex_pos (by rw [hdet]; norm_num)⟩
  match i with
  | 0 => exact mix_cond (hm 0) (by rw [evalD_G43_0]; simp only [p4b, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hev_cyc])
  | 1 => exact mix_cond (hm 1) (by rw [evalD_G43_1]; simp only [p4b, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hev_cyc])
  | 2 => exact mix_cond (hm 2) (by rw [evalD_G43_2]; simp only [p4b, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hev_cyc])
  | 3 => exact mix_cond (hm 3) (by rw [evalD_G43_3]; simp only [p4b, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hev_cyc])

lemma p4c_cert : IsRegularNashEq G43 p4c ∧ shapleyIndex G43 p4c = 1 := by
  have hub := u4_bounds
  have hvb := v4_bounds
  have hu2 := u4_sq
  have hv2 := v4_sq
  have huv := u4_mul_v4
  have h10 := s10_sq
  have hm : ∀ i, isMixing p4c i := fun i => by
    fin_cases i <;> simp [p4c, isMixing] <;> constructor <;> linarith
  have hev0 : evalCyc43 ((1 + v4) / 2) ((1 - u4) / 2) ((1 - v4) / 2) = 0 := by
    have hpoly : evalCyc43 ((1 + v4) / 2) ((1 - u4) / 2) ((1 - v4) / 2) =
        10 * u4 * v4 ^ 2 - (1 / 2) * u4 + (3 / 2) * v4 := by
      simp only [evalCyc43, evalD3, cyc43]; ring
    rw [hpoly]
    have hmul : u4 * (10 * u4 * v4 ^ 2 - (1 / 2) * u4 + (3 / 2) * v4) = 0 := by
      calc u4 * (10 * u4 * v4 ^ 2 - (1 / 2) * u4 + (3 / 2) * v4)
          = 10 * u4 ^ 2 * v4 ^ 2 - (1 / 2) * u4 ^ 2 + (3 / 2) * (u4 * v4) := by ring
        _ = 10 * ((10 + 3 * s10) / 20) * ((10 - 3 * s10) / 20)
            - (1 / 2) * ((10 + 3 * s10) / 20) + (3 / 2) * (s10 / 20) := by rw [hu2, hv2, huv]
        _ = -(9 / 40) * (s10 ^ 2 - 10) := by ring
        _ = 0 := by rw [h10]; norm_num
    exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt u4_pos)
  have hev1 : evalCyc43 ((1 - u4) / 2) ((1 - v4) / 2) ((1 + u4) / 2) = 0 := by
    have hpoly : evalCyc43 ((1 - u4) / 2) ((1 - v4) / 2) ((1 + u4) / 2) =
        10 * u4 ^ 2 * v4 - (3 / 2) * u4 - (1 / 2) * v4 := by
      simp only [evalCyc43, evalD3, cyc43]; ring
    rw [hpoly]
    have hmul : v4 * (10 * u4 ^ 2 * v4 - (3 / 2) * u4 - (1 / 2) * v4) = 0 := by
      calc v4 * (10 * u4 ^ 2 * v4 - (3 / 2) * u4 - (1 / 2) * v4)
          = 10 * u4 ^ 2 * v4 ^ 2 - (3 / 2) * (u4 * v4) - (1 / 2) * v4 ^ 2 := by ring
        _ = 10 * ((10 + 3 * s10) / 20) * ((10 - 3 * s10) / 20)
            - (3 / 2) * (s10 / 20) - (1 / 2) * ((10 - 3 * s10) / 20) := by rw [hu2, hv2, huv]
        _ = -(9 / 40) * (s10 ^ 2 - 10) := by ring
        _ = 0 := by rw [h10]; norm_num
    exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt v4_pos)
  have hev2 : evalCyc43 ((1 - v4) / 2) ((1 + u4) / 2) ((1 + v4) / 2) = 0 := by
    have hflip := evalCyc43_flip ((1 + v4) / 2) ((1 - u4) / 2) ((1 - v4) / 2)
    have h1 : 1 - (1 + v4) / 2 = (1 - v4) / 2 := by ring
    have h2 : 1 - (1 - u4) / 2 = (1 + u4) / 2 := by ring
    have h3 : 1 - (1 - v4) / 2 = (1 + v4) / 2 := by ring
    rw [h1, h2, h3, hev0, neg_zero] at hflip
    exact hflip
  have hev3 : evalCyc43 ((1 + u4) / 2) ((1 + v4) / 2) ((1 - u4) / 2) = 0 := by
    have hflip := evalCyc43_flip ((1 - u4) / 2) ((1 - v4) / 2) ((1 + u4) / 2)
    have h1 : 1 - (1 - u4) / 2 = (1 + u4) / 2 := by ring
    have h2 : 1 - (1 - v4) / 2 = (1 + v4) / 2 := by ring
    have h3 : 1 - (1 + u4) / 2 = (1 - u4) / 2 := by ring
    rw [h1, h2, h3, hev1, neg_zero] at hflip
    exact hflip
  have hdet : negJacDet G43 p4c = 1360 := by
    have hpoly : negJacDet G43 p4c =
        -480000 * (u4 ^ 2) ^ 2 * (v4 ^ 2) ^ 2 + 16000 * (u4 ^ 2) ^ 2 * v4 ^ 2 + 400 * (u4 ^ 2) ^ 2 +
        16000 * u4 ^ 2 * (v4 ^ 2) ^ 2 + 33600 * u4 ^ 2 * v4 ^ 2 + 280 * u4 ^ 2 +
        400 * (v4 ^ 2) ^ 2 + 280 * v4 ^ 2 - 240 := by
      rw [negJacDet_mix0123 (hm 0) (hm 1) (hm 2) (hm 3),
        derivD_G43_01, derivD_G43_02, derivD_G43_03, derivD_G43_10, derivD_G43_12, derivD_G43_13,
        derivD_G43_20, derivD_G43_21, derivD_G43_23, derivD_G43_30, derivD_G43_31, derivD_G43_32]
      simp only [p4c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        evalCyc43, evalD3, cyc43]
      ring
    rw [hpoly, hu2, hv2]
    have h10_4 : s10 ^ 4 = 100 := by nlinarith [h10]
    nlinarith [h10, h10_4]
  refine ⟨⟨fun i => ?_, by rw [hdet]; norm_num⟩, shapleyIndex_pos (by rw [hdet]; norm_num)⟩
  match i with
  | 0 => exact mix_cond (hm 0) (by rw [evalD_G43_0]; simp only [p4c, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hev0])
  | 1 => exact mix_cond (hm 1) (by rw [evalD_G43_1]; simp only [p4c, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hev1])
  | 2 => exact mix_cond (hm 2) (by rw [evalD_G43_2]; simp only [p4c, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hev2])
  | 3 => exact mix_cond (hm 3) (by rw [evalD_G43_3]; simp only [p4c, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hev3])

/-! ### Generating All 43 Equilibria via `C_4 × Z_2` Orbits and Proving Pairwise Distinctness -/

def shiftN : Nat → Profile4 → Profile4
  | 0, p => p
  | n + 1, p => shiftP (shiftN n p)

lemma isRegularNashEq_G43_shiftN (n : Nat) {p : Profile4} (h : IsRegularNashEq G43 p) :
    IsRegularNashEq G43 (shiftN n p) := by
  induction n with
  | zero => exact h
  | succ k ih => exact isRegularNashEq_G43_shift ih

lemma shapleyIndex_G43_shiftN (n : Nat) (p : Profile4) :
    shapleyIndex G43 (shiftN n p) = shapleyIndex G43 p := by
  induction n with
  | zero => rfl
  | succ k ih => simp [shiftN, shapleyIndex_G43_shift, ih]

def orb1 (p : Profile4) : List Profile4 := [p]
def orb2F (p : Profile4) : List Profile4 := [p, flipP p]
def orb2S (p : Profile4) : List Profile4 := [p, shiftP p]
def orb4S (p : Profile4) : List Profile4 := [p, shiftN 1 p, shiftN 2 p, shiftN 3 p]
def orb4SF (p : Profile4) : List Profile4 := [p, shiftP p, flipP p, shiftP (flipP p)]
def orb8 (p : Profile4) : List Profile4 :=
  [p, shiftN 1 p, shiftN 2 p, shiftN 3 p,
   flipP p, shiftN 1 (flipP p), shiftN 2 (flipP p), shiftN 3 (flipP p)]

/-- The explicit list of all **43** exact closed-form regular mixed Nash equilibria of `G43`. -/
noncomputable def equilibria43 : List Profile4 :=
  orb2F p0a ++ orb4S p0b ++ orb2S p0c ++
  orb8 p2a ++ orb4SF p2b ++
  orb8 p3a ++ orb8 p3b ++
  orb1 p4a ++ orb2F p4b ++ orb4S p4c

/-- **Theorem 1a:** `equilibria43` contains exactly `43` profiles. -/
theorem G43_length : equilibria43.length = 43 := by
  simp [equilibria43, orb1, orb2F, orb2S, orb4S, orb4SF, orb8]

/-- **Theorem 1b:** Every profile in `equilibria43` is a strictly regular mixed Nash equilibrium of `G43`. -/
theorem G43_all_regular : ∀ p ∈ equilibria43, IsRegularNashEq G43 p := by
  have hreg : ∀ {q : Profile4}, IsRegularNashEq G43 q →
      (∀ p ∈ orb1 q, IsRegularNashEq G43 p) ∧
      (∀ p ∈ orb2F q, IsRegularNashEq G43 p) ∧
      (∀ p ∈ orb2S q, IsRegularNashEq G43 p) ∧
      (∀ p ∈ orb4S q, IsRegularNashEq G43 p) ∧
      (∀ p ∈ orb4SF q, IsRegularNashEq G43 p) ∧
      (∀ p ∈ orb8 q, IsRegularNashEq G43 p) := by
    intro q hq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [orb1, List.mem_singleton]; rintro _ rfl; exact hq
    · simp only [orb2F, List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl); exact hq; exact isRegularNashEq_G43_flip hq
    · simp only [orb2S, List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl); exact hq; exact isRegularNashEq_G43_shift hq
    · simp only [orb4S, List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl | rfl | rfl)
      · exact hq
      · exact isRegularNashEq_G43_shiftN 1 hq
      · exact isRegularNashEq_G43_shiftN 2 hq
      · exact isRegularNashEq_G43_shiftN 3 hq
    · simp only [orb4SF, List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl | rfl | rfl)
      · exact hq
      · exact isRegularNashEq_G43_shift hq
      · exact isRegularNashEq_G43_flip hq
      · exact isRegularNashEq_G43_shift (isRegularNashEq_G43_flip hq)
    · simp only [orb8, List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact hq
      · exact isRegularNashEq_G43_shiftN 1 hq
      · exact isRegularNashEq_G43_shiftN 2 hq
      · exact isRegularNashEq_G43_shiftN 3 hq
      · exact isRegularNashEq_G43_flip hq
      · exact isRegularNashEq_G43_shiftN 1 (isRegularNashEq_G43_flip hq)
      · exact isRegularNashEq_G43_shiftN 2 (isRegularNashEq_G43_flip hq)
      · exact isRegularNashEq_G43_shiftN 3 (isRegularNashEq_G43_flip hq)
  intro p hp
  simp only [equilibria43, List.mem_append] at hp
  rcases hp with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact (hreg p0a_cert.1).2.1 p h
  · exact (hreg p0b_cert.1).2.2.2.1 p h
  · exact (hreg p0c_cert.1).2.2.1 p h
  · exact (hreg p2a_cert.1).2.2.2.2.2 p h
  · exact (hreg p2b_cert.1).2.2.2.2.1 p h
  · exact (hreg p3a_cert.1).2.2.2.2.2 p h
  · exact (hreg p3b_cert.1).2.2.2.2.2 p h
  · exact (hreg p4a_cert.1).1 p h
  · exact (hreg p4b_cert.1).2.1 p h
  · exact (hreg p4c_cert.1).2.2.2.1 p h

/-- **Theorem 1c:** Exact Shapley / Lemke-Howson index sum across all `43` equilibria equals `+1`
(`+8 - 12 + 0 + 5 = +1`). -/
theorem G43_index_sum : (equilibria43.map (shapleyIndex G43)).sum = 1 := by
  simp only [equilibria43, orb1, orb2F, orb2S, orb4S, orb4SF, orb8,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil,
    shapleyIndex_G43_shiftN, shapleyIndex_G43_shift, shapleyIndex_G43_flip,
    p0a_cert.2, p0b_cert.2, p0c_cert.2, p2a_cert.2, p2b_cert.2,
    p3a_cert.2, p3b_cert.2, p4a_cert.2, p4b_cert.2, p4c_cert.2]
  norm_num

/-! ### Pairwise Distinctness via Integer-Scaled (`168000`) Grid & Kernel `decide` -/

/-- Integer-scaled profile: each entry `z i` represents `z i / 168000` (since
`lcm(24, 21, 1000) = 168000`). Pure `Int` arithmetic reduces instantly in `decide`. -/
abbrev Profile4Z := Fin 4 → Int

def shiftZ (z : Profile4Z) : Profile4Z := fun i => z (cycEquiv i)
def flipZ (z : Profile4Z) : Profile4Z := fun i => 168000 - z i
def shiftNZ : Nat → Profile4Z → Profile4Z
  | 0, z => z
  | n + 1, z => shiftZ (shiftNZ n z)

def orb1Z (z : Profile4Z) : List Profile4Z := [z]
def orb2FZ (z : Profile4Z) : List Profile4Z := [z, flipZ z]
def orb2SZ (z : Profile4Z) : List Profile4Z := [z, shiftZ z]
def orb4SZ (z : Profile4Z) : List Profile4Z := [z, shiftNZ 1 z, shiftNZ 2 z, shiftNZ 3 z]
def orb4SFZ (z : Profile4Z) : List Profile4Z := [z, shiftZ z, flipZ z, shiftZ (flipZ z)]
def orb8Z (z : Profile4Z) : List Profile4Z :=
  [z, shiftNZ 1 z, shiftNZ 2 z, shiftNZ 3 z,
   flipZ z, shiftNZ 1 (flipZ z), shiftNZ 2 (flipZ z), shiftNZ 3 (flipZ z)]

-- Exact integer multiples of 168000 (13/24*168000 = 91000, 8/21*168000 = 64000, k/1000*168000 = 168*k):
def z0a : Profile4Z := ![0, 0, 0, 0]
def z0b : Profile4Z := ![168000, 168000, 0, 0]
def z0c : Profile4Z := ![168000, 0, 168000, 0]
def z2a : Profile4Z := ![91000, 64000, 0, 168000]
def z2b : Profile4Z := ![64000, 0, 64000, 0]
def z3a : Profile4Z := ![71736, 150360, 102144, 0]
def z3b : Profile4Z := ![72744, 139440, 107016, 0]
def z4a : Profile4Z := ![84000, 84000, 84000, 84000]
def z4b : Profile4Z := ![121632, 121632, 121632, 121632]
def z4c : Profile4Z := ![166992, 97440, 1008, 70560]

def approx43Z : List Profile4Z :=
  orb2FZ z0a ++ orb4SZ z0b ++ orb2SZ z0c ++
  orb8Z z2a ++ orb4SFZ z2b ++
  orb8Z z3a ++ orb8Z z3b ++
  orb1Z z4a ++ orb2FZ z4b ++ orb4SZ z4c

/-- `|168000 * p i - z i| < 168`, i.e., `|p i - z i / 168000| < 1 / 1000`. -/
def CloseZ (p : Profile4) (z : Profile4Z) : Prop :=
  ∀ i : Fin 4, |168000 * p i - (z i : ℝ)| < 168

lemma closeZ_shift {p : Profile4} {z : Profile4Z} (h : CloseZ p z) :
    CloseZ (shiftP p) (shiftZ z) := fun i => h (cycEquiv i)

lemma closeZ_shiftN (n : Nat) {p : Profile4} {z : Profile4Z} (h : CloseZ p z) :
    CloseZ (shiftN n p) (shiftNZ n z) := by
  induction n with
  | zero => exact h
  | succ k ih => exact closeZ_shift ih

lemma closeZ_flip {p : Profile4} {z : Profile4Z} (h : CloseZ p z) :
    CloseZ (flipP p) (flipZ z) := by
  intro i
  have hi := h i
  simp only [flipP, flipZ, Int.cast_sub, Int.cast_ofNat]
  have heq : 168000 * (1 - p i) - (168000 - (z i : ℝ)) = -(168000 * p i - (z i : ℝ)) := by ring
  rw [heq, abs_neg]
  exact hi

lemma closeZ_p0a : CloseZ p0a z0a := fun i => by fin_cases i <;> simp [p0a, z0a]
lemma closeZ_p0b : CloseZ p0b z0b := fun i => by fin_cases i <;> simp [p0b, z0b]
lemma closeZ_p0c : CloseZ p0c z0c := fun i => by fin_cases i <;> simp [p0c, z0c]
lemma closeZ_p2a : CloseZ p2a z2a := fun i => by
  fin_cases i <;> simp [p2a, z2a] <;> norm_num
lemma closeZ_p2b : CloseZ p2b z2b := fun i => by
  fin_cases i <;> simp [p2b, z2b] <;> norm_num
lemma closeZ_p4a : CloseZ p4a z4a := fun i => by
  fin_cases i <;> simp [p4a, z4a] <;> norm_num

lemma closeZ_p3a : CloseZ p3a z3a := by
  have hb := s329_bounds
  intro i; fin_cases i <;> simp [p3a, z3a, abs_lt] <;> constructor <;> linarith

lemma closeZ_p3b : CloseZ p3b z3b := by
  have hb := s329_bounds
  intro i; fin_cases i <;> simp [p3b, z3b, abs_lt] <;> constructor <;> linarith

lemma closeZ_p4b : CloseZ p4b z4b := by
  have hb := s5_bounds
  intro i; fin_cases i <;> simp [p4b, z4b, abs_lt] <;> constructor <;> linarith

lemma closeZ_p4c : CloseZ p4c z4c := by
  have hu := u4_bounds; have hv := v4_bounds
  intro i; fin_cases i <;> simp [p4c, z4c, abs_lt] <;> constructor <;> linarith

/-- Pure `Int` separation: `max_i |z1 i - z2 i| >= 1680` (corresponding to `>= 1/100`). -/
def sepZ (z1 z2 : Profile4Z) : Bool :=
  (1680 <= Int.natAbs (z1 0 - z2 0)) ||
  (1680 <= Int.natAbs (z1 1 - z2 1)) ||
  (1680 <= Int.natAbs (z1 2 - z2 2)) ||
  (1680 <= Int.natAbs (z1 3 - z2 3))

def pairwiseSepZ : List Profile4Z → Bool
  | [] => true
  | z :: zs => zs.all (fun z' => sepZ z z') && pairwiseSepZ zs

/-- All `C(43, 2) = 903` pairs are separated by `>= 1680 / 168000 = 1/100`, verified in the
Lean 4 kernel (`decide`). -/
theorem approx43Z_pairwiseSep : pairwiseSepZ approx43Z = true := by decide

lemma ne_of_closeZ_sep {p1 p2 : Profile4} {z1 z2 : Profile4Z}
    (h1 : CloseZ p1 z1) (h2 : CloseZ p2 z2) (hsep : sepZ z1 z2 = true) : p1 ≠ p2 := by
  intro heq
  subst heq
  have check_coord : ∀ i : Fin 4, ¬ (1680 ≤ Int.natAbs (z1 i - z2 i)) := by
    intro i hle
    have hleR : (1680 : ℝ) ≤ |(z1 i : ℝ) - (z2 i : ℝ)| := by
      have h1' : (1680 : ℝ) ≤ ((Int.natAbs (z1 i - z2 i) : ℕ) : ℝ) := by exact_mod_cast hle
      have h2' : ((Int.natAbs (z1 i - z2 i) : ℕ) : ℝ) = |(z1 i : ℝ) - (z2 i : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
      linarith
    have hc1 := h1 i
    have hc2 := h2 i
    have htri : |(z1 i : ℝ) - (z2 i : ℝ)| ≤
        |168000 * p1 i - (z1 i : ℝ)| + |168000 * p1 i - (z2 i : ℝ)| := by
      have : (z1 i : ℝ) - (z2 i : ℝ) =
          (168000 * p1 i - (z2 i : ℝ)) - (168000 * p1 i - (z1 i : ℝ)) := by ring
      rw [this]
      calc |(168000 * p1 i - (z2 i : ℝ)) - (168000 * p1 i - (z1 i : ℝ))|
          ≤ |168000 * p1 i - (z2 i : ℝ)| + |168000 * p1 i - (z1 i : ℝ)| := abs_sub _ _
        _ = |168000 * p1 i - (z1 i : ℝ)| + |168000 * p1 i - (z2 i : ℝ)| := add_comm _ _
    linarith
  unfold sepZ at hsep
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hsep
  rcases hsep with ((h | h) | h) | h
  · exact check_coord 0 h
  · exact check_coord 1 h
  · exact check_coord 2 h
  · exact check_coord 3 h

lemma nodup_of_forall₂_closeZ :
    ∀ {ps : List Profile4} {zs : List Profile4Z},
      List.Forall₂ CloseZ ps zs → pairwiseSepZ zs = true → ps.Nodup
  | [], [], _, _ => List.nodup_nil
  | p :: ps, z :: zs, List.Forall₂.cons hp hps, hsep => by
    simp only [pairwiseSepZ, Bool.and_eq_true, List.all_eq_true] at hsep
    refine List.nodup_cons.mpr ⟨?_, nodup_of_forall₂_closeZ hps hsep.2⟩
    intro hmem
    have rec_ne : ∀ {ps' : List Profile4} {zs' : List Profile4Z},
        List.Forall₂ CloseZ ps' zs' → (∀ z' ∈ zs', sepZ z z' = true) → p ∉ ps' := by
      intro ps' zs' hfa hall hmp
      induction hfa with
      | nil => cases hmp
      | cons hx hxs ih =>
        rcases List.mem_cons.mp hmp with rfl | htail
        · exact ne_of_closeZ_sep hp hx (hall _ List.mem_cons_self) rfl
        · exact ih (fun z' hz' => hall z' (List.mem_cons_of_mem _ hz')) htail
    exact rec_ne hps hsep.1 hmem

lemma forall₂_append {α β : Type*} {R : α → β → Prop} :
    ∀ {l1 l2 : List α} {r1 r2 : List β},
      List.Forall₂ R l1 r1 → List.Forall₂ R l2 r2 → List.Forall₂ R (l1 ++ l2) (r1 ++ r2)
  | [], _, [], _, List.Forall₂.nil, h2 => h2
  | _ :: _, _, _ :: _, _, List.Forall₂.cons hx hxs, h2 =>
      List.Forall₂.cons hx (forall₂_append hxs h2)

lemma equilibria43_closeZ_approx43Z : List.Forall₂ CloseZ equilibria43 approx43Z := by
  have f1 : ∀ {p z}, CloseZ p z → List.Forall₂ CloseZ (orb1 p) (orb1Z z) :=
    fun h => List.Forall₂.cons h List.Forall₂.nil
  have f2F : ∀ {p z}, CloseZ p z → List.Forall₂ CloseZ (orb2F p) (orb2FZ z) :=
    fun h => List.Forall₂.cons h (List.Forall₂.cons (closeZ_flip h) List.Forall₂.nil)
  have f2S : ∀ {p z}, CloseZ p z → List.Forall₂ CloseZ (orb2S p) (orb2SZ z) :=
    fun h => List.Forall₂.cons h (List.Forall₂.cons (closeZ_shift h) List.Forall₂.nil)
  have f4S : ∀ {p z}, CloseZ p z → List.Forall₂ CloseZ (orb4S p) (orb4SZ z) :=
    fun h => List.Forall₂.cons h (List.Forall₂.cons (closeZ_shiftN 1 h)
      (List.Forall₂.cons (closeZ_shiftN 2 h) (List.Forall₂.cons (closeZ_shiftN 3 h) List.Forall₂.nil)))
  have f4SF : ∀ {p z}, CloseZ p z → List.Forall₂ CloseZ (orb4SF p) (orb4SFZ z) :=
    fun h => List.Forall₂.cons h (List.Forall₂.cons (closeZ_shift h)
      (List.Forall₂.cons (closeZ_flip h) (List.Forall₂.cons (closeZ_shift (closeZ_flip h)) List.Forall₂.nil)))
  have f8 : ∀ {p z}, CloseZ p z → List.Forall₂ CloseZ (orb8 p) (orb8Z z) :=
    fun h => List.Forall₂.cons h (List.Forall₂.cons (closeZ_shiftN 1 h)
      (List.Forall₂.cons (closeZ_shiftN 2 h) (List.Forall₂.cons (closeZ_shiftN 3 h)
      (List.Forall₂.cons (closeZ_flip h) (List.Forall₂.cons (closeZ_shiftN 1 (closeZ_flip h))
      (List.Forall₂.cons (closeZ_shiftN 2 (closeZ_flip h))
        (List.Forall₂.cons (closeZ_shiftN 3 (closeZ_flip h)) List.Forall₂.nil)))))))
  exact forall₂_append (forall₂_append (forall₂_append (forall₂_append (forall₂_append
    (forall₂_append (forall₂_append (forall₂_append (forall₂_append
      (f2F closeZ_p0a) (f4S closeZ_p0b)) (f2S closeZ_p0c))
      (f8 closeZ_p2a)) (f4SF closeZ_p2b)) (f8 closeZ_p3a))
      (f8 closeZ_p3b)) (f1 closeZ_p4a)) (f2F closeZ_p4b)) (f4S closeZ_p4c)

/-- **Theorem 1d:** All `43` regular mixed Nash equilibria in `equilibria43` are pairwise distinct. -/
theorem G43_nodup : equilibria43.Nodup :=
  nodup_of_forall₂_closeZ equilibria43_closeZ_approx43Z approx43Z_pairwiseSep

/-- **Main Lower Bound Theorem (`G43_has_43_regular_nash_equilibria`):**
The explicit integer `2 x 2 x 2 x 2` game `G43` admits **43** pairwise distinct strictly
regular mixed Nash equilibria whose exact Shapley index sum equals `+1`. -/
theorem G43_has_43_regular_nash_equilibria :
    equilibria43.length = 43 ∧
    equilibria43.Nodup ∧
    (∀ p ∈ equilibria43, IsRegularNashEq G43 p) ∧
    (equilibria43.map (shapleyIndex G43)).sum = 1 :=
  ⟨G43_length, G43_nodup, G43_all_regular, G43_index_sum⟩

/-! ### Exact Algebraic Obstruction in the 4-Parameter `C_4 × Z_2` Family -/

/-- **Algebraic Obstruction Theorem in `C_4 × Z_2`:**
For any positive parameters `(w0, w1, w2, w3)`, the diagonal interior pair requires
`w1 + w2 + w3 > 3 * w0`, the alternating-diagonal interior pair requires
`w0 + w1 + w3 > 3 * w2`, and a real nontrivial 4-cycle `(x, y, 1 - x, 1 - y)` (`u, v ≠ 0`)
requires `A := w0 - w1 + w2 - w3 > 0`. These three conditions are algebraically incompatible,
explaining why the maximal interior equilibrium count in `C_4 × Z_2` is `7` (giving `N = 43`). -/
theorem C4xZ2_interior_obstruction (w0 w1 w2 w3 u v : ℝ)
    (hw0 : 0 < w0) (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3)
    (hdiag : 3 * w0 < w1 + w2 + w3)
    (halt  : 3 * w2 < w0 + w1 + w3)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hf0 : u * ((w0 + w1 + w2 + w3) * v ^ 2 - (w0 - w1 + w2 - w3)) - 2 * v * (w1 - w3) = 0)
    (hf1 : v * ((w0 + w1 + w2 + w3) * u ^ 2 - (w0 - w1 + w2 - w3)) + 2 * u * (w1 - w3) = 0) :
    False := by
  have hA : w0 - w1 + w2 - w3 < 0 := by linarith
  have hS : 0 < w0 + w1 + w2 + w3 := by linarith
  have hcomb :
      u * (u * ((w0 + w1 + w2 + w3) * v ^ 2 - (w0 - w1 + w2 - w3)) - 2 * v * (w1 - w3)) +
      v * (v * ((w0 + w1 + w2 + w3) * u ^ 2 - (w0 - w1 + w2 - w3)) + 2 * u * (w1 - w3)) = 0 := by
    rw [hf0, hf1]; ring
  have hpos :
      0 < 2 * (w0 + w1 + w2 + w3) * (u * v) ^ 2 + (-(w0 - w1 + w2 - w3)) * (u ^ 2 + v ^ 2) := by
    have huv2 : 0 < (u * v) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hu hv)
    have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu
    have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
    nlinarith
  have heq :
      u * (u * ((w0 + w1 + w2 + w3) * v ^ 2 - (w0 - w1 + w2 - w3)) - 2 * v * (w1 - w3)) +
      v * (v * ((w0 + w1 + w2 + w3) * u ^ 2 - (w0 - w1 + w2 - w3)) + 2 * u * (w1 - w3)) =
      2 * (w0 + w1 + w2 + w3) * (u * v) ^ 2 + (-(w0 - w1 + w2 - w3)) * (u ^ 2 + v ^ 2) := by ring
  linarith

end NashBinary
