import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Binary-Action 4-Player Games and Symmetry Equivariance of `G43`

We formalize generic 4-player binary-action ($2 \times 2 \times 2 \times 2$) games via their
four multilinear payoff-difference functions `evalD`, exact Nash equilibrium conditions,
strict regularity (strict best-response margins on pure actions, exact indifference and
nondegenerate reduced Jacobian on mixing actions), and the exact Shapley / Poincaré-Hopf index.

We then define the explicit $C_4 \times \mathbb{Z}_2$-symmetric integer game `G43` with
cyclic payoff-difference vector `(-8, 8, 13, -11, 11, -13, -8, 8)` and prove that both
the cyclic player shift `shiftP` and the simultaneous action flip `flipP` preserve
`IsRegularNashEq G43` and `shapleyIndex G43`.
-/

namespace NashBinary

/-- A mixed strategy profile in `[0, 1]^4`. -/
abbrev Profile4 := Fin 4 → ℝ

/-- A `2 x 2 x 2 x 2` game parameterized by the 8 payoff differences
`u_i(1, a_{-i}) - u_i(0, a_{-i})` for each player `i : Fin 4` and opponent pure profile
`(a_0, a_1, a_2) ∈ {0, 1}^3` indexed in ascending player order. -/
abbrev Game4 := Fin 4 → Fin 8 → ℝ

/-- Multilinear evaluation of a 3-opponent payoff-difference table `c : Fin 8 → ℝ`. -/
def evalD3 (c : Fin 8 → ℝ) (p0 p1 p2 : ℝ) : ℝ :=
  let q0 := 1 - p0
  let q1 := 1 - p1
  let q2 := 1 - p2
  q0 * (q1 * (c 0 * q2 + c 1 * p2) + p1 * (c 2 * q2 + c 3 * p2)) +
  p0 * (q1 * (c 4 * q2 + c 5 * p2) + p1 * (c 6 * q2 + c 7 * p2))

/-- Expected payoff difference `u_pl(1, p_{-pl}) - u_pl(0, p_{-pl})` for player `pl`. -/
def evalD (D : Game4) (pl : Fin 4) (p : Profile4) : ℝ :=
  match pl with
  | 0 => evalD3 (D 0) (p 1) (p 2) (p 3)
  | 1 => evalD3 (D 1) (p 0) (p 2) (p 3)
  | 2 => evalD3 (D 2) (p 0) (p 1) (p 3)
  | 3 => evalD3 (D 3) (p 0) (p 1) (p 2)

/-- Exact coordinate derivative `∂(evalD D pl)/∂p_var` (since `evalD` is multilinear). -/
def derivD (D : Game4) (pl var : Fin 4) (p : Profile4) : ℝ :=
  evalD D pl (Function.update p var 1) - evalD D pl (Function.update p var 0)

/-- Indicator of whether player `i` strictly mixes at profile `p`. -/
def isMixing (p : Profile4) (i : Fin 4) : Prop :=
  0 < p i ∧ p i < 1

/-- Standard mixed-strategy Nash equilibrium predicate on `[0, 1]^4`. -/
def IsNashEq (D : Game4) (p : Profile4) : Prop :=
  ∀ i : Fin 4,
    0 ≤ p i ∧ p i ≤ 1 ∧
    (p i = 0 → evalD D i p ≤ 0) ∧
    (p i = 1 → evalD D i p ≥ 0) ∧
    (isMixing p i → evalD D i p = 0)

/-- The `4 x 4` padded negative Jacobian matrix whose determinant equals `det(-J_mix)`:
on pure coordinates it is the identity block, and on mixing coordinates it is `-∂d_i/∂p_j`. -/
noncomputable def negJacMat (D : Game4) (p : Profile4) : Matrix (Fin 4) (Fin 4) ℝ :=
  open Classical in
  Matrix.of fun i j =>
    if isMixing p i then
      if isMixing p j then
        if i = j then 0 else -derivD D i j p
      else 0
    else
      if i = j then 1 else 0

/-- Determinant of the reduced negative Jacobian `det(-J_mix)`. -/
noncomputable def negJacDet (D : Game4) (p : Profile4) : ℝ :=
  (negJacMat D p).det

/-- Strict regularity of a mixed Nash equilibrium: strict best-response margins on pure
actions, exact indifference on mixing actions, and nondegenerate reduced Jacobian. -/
def IsRegularNashEq (D : Game4) (p : Profile4) : Prop :=
  (∀ i : Fin 4,
    0 ≤ p i ∧ p i ≤ 1 ∧
    (p i = 0 → evalD D i p < 0) ∧
    (p i = 1 → 0 < evalD D i p) ∧
    (isMixing p i → evalD D i p = 0)) ∧
  negJacDet D p ≠ 0

lemma IsRegularNashEq.isNashEq {D : Game4} {p : Profile4} (h : IsRegularNashEq D p) :
    IsNashEq D p := by
  intro i
  obtain ⟨h0, h1, hlt, hgt, heq⟩ := h.1 i
  exact ⟨h0, h1, fun hz => le_of_lt (hlt hz), fun ho => le_of_lt (hgt ho), heq⟩

/-- Exact Shapley / Lemke-Howson / Poincaré-Hopf index `sgn(det(-J_mix)) ∈ {-1, 0, +1}`. -/
noncomputable def shapleyIndex (D : Game4) (p : Profile4) : ℤ :=
  open Classical in
  if 0 < negJacDet D p then 1 else if negJacDet D p < 0 then -1 else 0

lemma shapleyIndex_pos {D : Game4} {p : Profile4} (h : 0 < negJacDet D p) :
    shapleyIndex D p = 1 := by
  unfold shapleyIndex
  simp [h]

lemma shapleyIndex_neg {D : Game4} {p : Profile4} (h : negJacDet D p < 0) :
    shapleyIndex D p = -1 := by
  unfold shapleyIndex
  have hnot : ¬ (0 < negJacDet D p) := not_lt.mpr (le_of_lt h)
  simp [h, hnot]

/-! ### The Explicit `C_4 × Z_2`-Symmetric Integer Game `G43` -/

/-- Cyclic payoff-difference evaluation for `(w0, w1, w2, w3) = (8, 8, 13, 11)`:
`cyc = (-8, 8, 13, -11, 11, -13, -8, 8)`. -/
def cyc43 : Fin 8 → ℝ
  | 0 => -8
  | 1 => 8
  | 2 => 13
  | 3 => -11
  | 4 => 11
  | 5 => -13
  | 6 => -8
  | 7 => 8

/-- Explicit `2 x 2 x 2 x 2` game `G43` obtained from `cyc43` under `C_4` cyclic symmetry. -/
def G43 : Game4
  | 0 => ![(-8 : ℝ), 8, 13, -11, 11, -13, -8, 8]
  | 1 => ![(-8 : ℝ), 13, 11, -8, 8, -11, -13, 8]
  | 2 => ![(-8 : ℝ), 11, 8, -13, 13, -8, -11, 8]
  | 3 => ![(-8 : ℝ), 8, 13, -11, 11, -13, -8, 8]

/-- Closed-form cyclic evaluation of `G43`: player `i` sees cyclic opponents `(p_{i+1}, p_{i+2}, p_{i+3})`. -/
def evalCyc43 (a b c : ℝ) : ℝ :=
  evalD3 cyc43 a b c

lemma evalD_G43_0 (p : Profile4) : evalD G43 0 p = evalCyc43 (p 1) (p 2) (p 3) := by
  simp only [evalD, evalCyc43, evalD3, G43, cyc43, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]

lemma evalD_G43_1 (p : Profile4) : evalD G43 1 p = evalCyc43 (p 2) (p 3) (p 0) := by
  simp only [evalD, evalCyc43, evalD3, G43, cyc43, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

lemma evalD_G43_2 (p : Profile4) : evalD G43 2 p = evalCyc43 (p 3) (p 0) (p 1) := by
  simp only [evalD, evalCyc43, evalD3, G43, cyc43, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

lemma evalD_G43_3 (p : Profile4) : evalD G43 3 p = evalCyc43 (p 0) (p 1) (p 2) := by
  simp only [evalD, evalCyc43, evalD3, G43, cyc43, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]

/-- Cyclic index permutation `i ↦ i + 1 (mod 4)`. -/
def cycEquiv : Equiv.Perm (Fin 4) where
  toFun i := i + 1
  invFun i := i - 1
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

/-- Cyclic shift of a strategy profile: `(shiftP p) i = p (i + 1)`. -/
def shiftP (p : Profile4) : Profile4 := fun i => p (cycEquiv i)

/-- Simultaneous action flip `0 ↔ 1`: `(flipP p) i = 1 - p i`. -/
def flipP (p : Profile4) : Profile4 := fun i => 1 - p i

lemma evalD_G43_shift (i : Fin 4) (p : Profile4) :
    evalD G43 i (shiftP p) = evalD G43 (cycEquiv i) p := by
  fin_cases i
  · simp [shiftP, cycEquiv, evalD_G43_0, evalD_G43_1]
  · simp [shiftP, cycEquiv, evalD_G43_1, evalD_G43_2]
  · simp [shiftP, cycEquiv, evalD_G43_2, evalD_G43_3]
  · simp [shiftP, cycEquiv, evalD_G43_3, evalD_G43_0]

lemma evalCyc43_flip (a b c : ℝ) :
    evalCyc43 (1 - a) (1 - b) (1 - c) = -evalCyc43 a b c := by
  simp only [evalCyc43, evalD3, cyc43]
  ring

lemma evalD_G43_flip (i : Fin 4) (p : Profile4) :
    evalD G43 i (flipP p) = -evalD G43 i p := by
  fin_cases i
  · simp [flipP, evalD_G43_0, evalCyc43_flip]
  · simp [flipP, evalD_G43_1, evalCyc43_flip]
  · simp [flipP, evalD_G43_2, evalCyc43_flip]
  · simp [flipP, evalD_G43_3, evalCyc43_flip]

lemma update_shiftP (p : Profile4) (j : Fin 4) (v : ℝ) :
    Function.update (shiftP p) j v = shiftP (Function.update p (cycEquiv j) v) := by
  funext k
  by_cases h : k = j
  · subst h
    simp [shiftP]
  · have h' : cycEquiv k ≠ cycEquiv j := fun heq => h (cycEquiv.injective heq)
    simp [shiftP, h, h']

lemma derivD_G43_shift (i j : Fin 4) (p : Profile4) :
    derivD G43 i j (shiftP p) = derivD G43 (cycEquiv i) (cycEquiv j) p := by
  simp only [derivD, update_shiftP, evalD_G43_shift]

lemma update_flipP (p : Profile4) (j : Fin 4) (v : ℝ) :
    Function.update (flipP p) j v = flipP (Function.update p j (1 - v)) := by
  funext k
  by_cases h : k = j
  · subst h
    simp [flipP]
  · simp [flipP, h]

lemma derivD_G43_flip (i j : Fin 4) (p : Profile4) :
    derivD G43 i j (flipP p) = derivD G43 i j p := by
  simp only [derivD, update_flipP, evalD_G43_flip]
  norm_num
  ring

lemma isMixing_shiftP (p : Profile4) (i : Fin 4) :
    isMixing (shiftP p) i ↔ isMixing p (cycEquiv i) := Iff.rfl

lemma isMixing_flipP (p : Profile4) (i : Fin 4) :
    isMixing (flipP p) i ↔ isMixing p i := by
  simp only [isMixing, flipP]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma negJacMat_G43_shift (p : Profile4) :
    negJacMat G43 (shiftP p) = (negJacMat G43 p).submatrix cycEquiv cycEquiv := by
  ext i j
  simp only [negJacMat, Matrix.of_apply, Matrix.submatrix_apply, derivD_G43_shift,
    cycEquiv.injective.eq_iff]
  have hi : isMixing (shiftP p) i ↔ isMixing p (cycEquiv i) := isMixing_shiftP p i
  have hj : isMixing (shiftP p) j ↔ isMixing p (cycEquiv j) := isMixing_shiftP p j
  by_cases h1 : isMixing p (cycEquiv i) <;> by_cases h2 : isMixing p (cycEquiv j) <;>
    simp [hi, hj, h1, h2]

lemma negJacDet_G43_shift (p : Profile4) :
    negJacDet G43 (shiftP p) = negJacDet G43 p := by
  unfold negJacDet
  rw [negJacMat_G43_shift, Matrix.det_submatrix_equiv_self]

lemma negJacMat_G43_flip (p : Profile4) :
    negJacMat G43 (flipP p) = negJacMat G43 p := by
  ext i j
  simp only [negJacMat, Matrix.of_apply, derivD_G43_flip]
  have hi : isMixing (flipP p) i ↔ isMixing p i := isMixing_flipP p i
  have hj : isMixing (flipP p) j ↔ isMixing p j := isMixing_flipP p j
  by_cases h1 : isMixing p i <;> by_cases h2 : isMixing p j <;>
    simp [hi, hj, h1, h2]

lemma negJacDet_G43_flip (p : Profile4) :
    negJacDet G43 (flipP p) = negJacDet G43 p := by
  unfold negJacDet
  rw [negJacMat_G43_flip]

/-- Cyclic shift preserves `IsRegularNashEq G43`. -/
theorem isRegularNashEq_G43_shift {p : Profile4} (h : IsRegularNashEq G43 p) :
    IsRegularNashEq G43 (shiftP p) := by
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨h0, h1, hlt, hgt, heq⟩ := h.1 (cycEquiv i)
    refine ⟨h0, h1, ?_, ?_, ?_⟩
    · intro hz; rw [evalD_G43_shift]; exact hlt hz
    · intro ho; rw [evalD_G43_shift]; exact hgt ho
    · intro hm; rw [evalD_G43_shift]; exact heq hm
  · rw [negJacDet_G43_shift]; exact h.2

/-- Simultaneous action flip preserves `IsRegularNashEq G43`. -/
theorem isRegularNashEq_G43_flip {p : Profile4} (h : IsRegularNashEq G43 p) :
    IsRegularNashEq G43 (flipP p) := by
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨h0, h1, hlt, hgt, heq⟩ := h.1 i
    refine ⟨by simp [flipP]; linarith, by simp [flipP]; linarith, ?_, ?_, ?_⟩
    · intro hz
      have hp1 : p i = 1 := by simp [flipP] at hz; linarith
      rw [evalD_G43_flip]
      linarith [hgt hp1]
    · intro ho
      have hp0 : p i = 0 := by simp [flipP] at ho; linarith
      rw [evalD_G43_flip]
      linarith [hlt hp0]
    · intro hm
      rw [evalD_G43_flip, heq ((isMixing_flipP p i).mp hm), neg_zero]
  · rw [negJacDet_G43_flip]; exact h.2

/-- Cyclic shift preserves the exact Shapley index. -/
theorem shapleyIndex_G43_shift (p : Profile4) :
    shapleyIndex G43 (shiftP p) = shapleyIndex G43 p := by
  simp only [shapleyIndex, negJacDet_G43_shift]

/-- Action flip preserves the exact Shapley index. -/
theorem shapleyIndex_G43_flip (p : Profile4) :
    shapleyIndex G43 (flipP p) = shapleyIndex G43 p := by
  simp only [shapleyIndex, negJacDet_G43_flip]

end NashBinary
