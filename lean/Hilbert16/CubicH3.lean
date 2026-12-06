import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic

/-!
# Exact Algebraic & Analytical Verification of the 13-Cycle Planar Cubic System (`cubic_h3_13`)

This module formalizes the exact algebraic, symmetry, degree, equilibrium, linearization,
and positive time-rescaling properties of our explicit exact dyadic-rational 13-cycle
planar cubic vector field `cubic_h3_13` (`H(3) >= 13`, configuration `1 \subset (6 \cup 6)`):

1. `cubic_h3_13_c01_add_a21`: Exact dyadic cancellation `c01 + a21 = -1`.
2. `cubic_h3_13_exact_degree_3`: Every ray slice `t ↦ P(t u, t v)` and `t ↦ Q(t u, t v)`
   has polynomial degree `<= 3`, with exact degree `= 3` achieved for both `P` and `Q`.
3. `cubic_h3_13_z2_equivariant`: Exact `Z_2`-equivariance
   `P(-x, -y) = -P(x, y)` and `Q(-x, -y) = -Q(x, y)`.
4. `cubic_h3_13_equilibria`: Exact equilibria at `(0, 0)`, `(+1, 0)`, and `(-1, 0)`.
5. `cubic_h3_13_focus_linearization`: Exact Jacobian at both symmetric foci `(±1, 0)` has
   `P_x = 2 * halfDelta > 0`, `P_y = -1`, `Q_x = 1`, `Q_y = 0`, hence exact determinant `1`
   and strictly positive trace `δ = 2 * halfDelta > 0`.
6. `time_rescaling_inv_one_add_sq_equiv`: Proves that dividing any planar vector field `(P, Q)`
   by `D(x, y) = 1 + x^2 + y^2 >= 1 > 0` preserves equilibria and exact oriented trajectories
   under the smooth time reparameterization `s'(t) = 1 + x(s(t))^2 + y(s(t))^2` (used by the
   standalone verifier to certify the flaring `Outer` cycle without step-size collapse).
-/

namespace Hilbert16

open Polynomial

/-! ### Exact Dyadic-Rational Coefficients of `cubic_h3_13` (matching `verifier/witnesses.json`) -/

noncomputable def cubic13_halfDelta : ℝ :=
  3344794411569047 / 356811923176489970264571492362373784095686656

noncomputable def cubic13_c01 : ℝ :=
  7309062691711534993523377572549068247680336120182841751914332544127 /
  13479973333575319897333507543509815336818572211270286240551805124608

noncomputable def cubic13_a21 : ℝ :=
  -20789036025286854890856885116058883584498908331453127992466137668735 /
  13479973333575319897333507543509815336818572211270286240551805124608

noncomputable def cubic13_a12 : ℝ :=
  -74446880483177410766039448514476190719236405710814889395935881629 /
  1684996666696914987166688442938726917102321526408785780068975640576

noncomputable def cubic13_a03 : ℝ :=
  -96419527729403877369502994713759712347647976634176038019515713989 /
  842498333348457493583344221469363458551160763204392890034487820288

noncomputable def cubic13_b21 : ℝ := 51 / 64

noncomputable def cubic13_b12 : ℝ :=
  -675087470645921195496479062062235718134069740840809211618005654893 /
  421249166674228746791672110734681729275580381602196445017243910144

noncomputable def cubic13_b03 : ℝ :=
  -83833898829834597487056691522818339918979071186963060533896275189 /
  210624583337114373395836055367340864637790190801098222508621955072

/-- Homogeneous linear and cubic parts of `P` and `Q` for `cubic_h3_13`. -/
noncomputable def cubic13_P1 (x y : ℝ) : ℝ :=
  -cubic13_halfDelta * x + cubic13_c01 * y

noncomputable def cubic13_P3 (x y : ℝ) : ℝ :=
  cubic13_halfDelta * x ^ 3 + cubic13_a21 * x ^ 2 * y +
  cubic13_a12 * x * y ^ 2 + cubic13_a03 * y ^ 3

noncomputable def cubic13_Q1 (x y : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * x - cubic13_b21 * y

noncomputable def cubic13_Q3 (x y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * x ^ 3 + cubic13_b21 * x ^ 2 * y +
  cubic13_b12 * x * y ^ 2 + cubic13_b03 * y ^ 3

/-- Exact planar cubic vector field `cubic_h3_13`: `x' = P(x, y)`, `y' = Q(x, y)`. -/
noncomputable def cubic13_P (x y : ℝ) : ℝ :=
  cubic13_P1 x y + cubic13_P3 x y

noncomputable def cubic13_Q (x y : ℝ) : ℝ :=
  cubic13_Q1 x y + cubic13_Q3 x y

lemma cubic13_halfDelta_pos : 0 < cubic13_halfDelta := by
  unfold cubic13_halfDelta
  positivity

/-- Exact dyadic cancellation `c01 + a21 = -1` ensuring unit determinant at both foci `(±1, 0)`. -/
theorem cubic_h3_13_c01_add_a21 : cubic13_c01 + cubic13_a21 = -1 := by
  unfold cubic13_c01 cubic13_a21
  norm_num

/-- Ray-slice polynomials `t ↦ P(t u, t v)` and `t ↦ Q(t u, t v)`. -/
noncomputable def cubic13_P_slice (u v : ℝ) : Polynomial ℝ :=
  C (cubic13_P1 u v) * X + C (cubic13_P3 u v) * X ^ 3

noncomputable def cubic13_Q_slice (u v : ℝ) : Polynomial ℝ :=
  C (cubic13_Q1 u v) * X + C (cubic13_Q3 u v) * X ^ 3

/-- Exact total degree 3 of `cubic_h3_13`: every ray slice has degree `<= 3`,
and both `P` and `Q` attain exact degree `= 3` along `(1, 0)`. -/
theorem cubic_h3_13_exact_degree_3 :
    (∀ u v t : ℝ, (cubic13_P_slice u v).eval t = cubic13_P (t * u) (t * v)) ∧
    (∀ u v t : ℝ, (cubic13_Q_slice u v).eval t = cubic13_Q (t * u) (t * v)) ∧
    (∀ u v : ℝ, (cubic13_P_slice u v).natDegree ≤ 3) ∧
    (∀ u v : ℝ, (cubic13_Q_slice u v).natDegree ≤ 3) ∧
    (cubic13_P_slice 1 0).natDegree = 3 ∧
    (cubic13_Q_slice 1 0).natDegree = 3 := by
  have hP_le : ∀ u v : ℝ, (cubic13_P_slice u v).natDegree ≤ 3 := by
    intro u v
    unfold cubic13_P_slice
    refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (natDegree_C_mul_le _ _) (by rw [natDegree_X]; decide)
    · exact le_trans (natDegree_C_mul_le _ _) (by rw [natDegree_X_pow])
  have hQ_le : ∀ u v : ℝ, (cubic13_Q_slice u v).natDegree ≤ 3 := by
    intro u v
    unfold cubic13_Q_slice
    refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (natDegree_C_mul_le _ _) (by rw [natDegree_X]; decide)
    · exact le_trans (natDegree_C_mul_le _ _) (by rw [natDegree_X_pow])
  refine ⟨?_, ?_, hP_le, hQ_le, ?_, ?_⟩
  · intro u v t
    unfold cubic13_P_slice cubic13_P cubic13_P1 cubic13_P3
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    ring
  · intro u v t
    unfold cubic13_Q_slice cubic13_Q cubic13_Q1 cubic13_Q3
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    ring
  · refine le_antisymm (hP_le 1 0) (le_natDegree_of_ne_zero ?_)
    have hcoeff : (cubic13_P_slice 1 0).coeff 3 = cubic13_halfDelta := by
      unfold cubic13_P_slice cubic13_P3
      simp only [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow]
      norm_num
    rw [hcoeff]
    exact ne_of_gt cubic13_halfDelta_pos
  · refine le_antisymm (hQ_le 1 0) (le_natDegree_of_ne_zero ?_)
    have hcoeff : (cubic13_Q_slice 1 0).coeff 3 = (1 / 2 : ℝ) := by
      unfold cubic13_Q_slice cubic13_Q3
      simp only [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow]
      norm_num
    rw [hcoeff]
    norm_num

/-- Exact `Z_2`-equivariance of `cubic_h3_13`: `P(-x, -y) = -P(x, y)` and `Q(-x, -y) = -Q(x, y)`. -/
theorem cubic_h3_13_z2_equivariant (x y : ℝ) :
    cubic13_P (-x) (-y) = -cubic13_P x y ∧ cubic13_Q (-x) (-y) = -cubic13_Q x y := by
  unfold cubic13_P cubic13_P1 cubic13_P3 cubic13_Q cubic13_Q1 cubic13_Q3
  constructor <;> ring

/-- Exact equilibria of `cubic_h3_13` at the origin `(0, 0)` and both symmetric foci `(±1, 0)`. -/
theorem cubic_h3_13_equilibria :
    (cubic13_P 0 0 = 0 ∧ cubic13_Q 0 0 = 0) ∧
    (cubic13_P 1 0 = 0 ∧ cubic13_Q 1 0 = 0) ∧
    (cubic13_P (-1) 0 = 0 ∧ cubic13_Q (-1) 0 = 0) := by
  unfold cubic13_P cubic13_P1 cubic13_P3 cubic13_Q cubic13_Q1 cubic13_Q3
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

/-- Exact linearization of `cubic_h3_13` at both symmetric foci `(s, 0)` (`s = ±1`):
`DF(±1, 0) = [[2 * halfDelta, -1], [1, 0]]`, with exact determinant `1` and trace `δ > 0`. -/
theorem cubic_h3_13_focus_linearization (s : ℝ) (hs : s = 1 ∨ s = -1) :
    HasDerivAt (fun x => cubic13_P x 0) (2 * cubic13_halfDelta) s ∧
    HasDerivAt (fun y => cubic13_P s y) (-1) 0 ∧
    HasDerivAt (fun x => cubic13_Q x 0) 1 s ∧
    HasDerivAt (fun y => cubic13_Q s y) 0 0 ∧
    (2 * cubic13_halfDelta) * 0 - (-1) * 1 = 1 ∧
    0 < (2 * cubic13_halfDelta) + 0 := by
  have hPx : HasDerivAt (fun x => cubic13_P x 0) (2 * cubic13_halfDelta) s := by
    have h1 := ((hasDerivAt_pow 3 s).sub (hasDerivAt_id s)).const_mul cubic13_halfDelta
    have h2 : HasDerivAt (fun x => cubic13_P x 0)
        (cubic13_halfDelta * (↑3 * s ^ (3 - 1) - 1)) s :=
      h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
        unfold cubic13_P cubic13_P1 cubic13_P3
        simp only [Pi.sub_apply, id_eq]
        ring)
    have hval : cubic13_halfDelta * (↑3 * s ^ (3 - 1) - 1) = 2 * cubic13_halfDelta := by
      rcases hs with rfl | rfl <;> (norm_num; ring)
    rwa [hval] at h2
  have hPy : HasDerivAt (fun y => cubic13_P s y) (-1) 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) (cubic13_halfDelta * (s ^ 3 - s))).add
      ((hasDerivAt_id (0 : ℝ)).const_mul (cubic13_c01 + cubic13_a21 * s ^ 2))
    have h2 := (h1.add ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (cubic13_a12 * s))).add
      ((hasDerivAt_pow 3 (0 : ℝ)).const_mul cubic13_a03)
    have h3 : HasDerivAt (fun y => cubic13_P s y)
        (0 + (cubic13_c01 + cubic13_a21 * s ^ 2) * 1 +
          cubic13_a12 * s * (↑2 * (0 : ℝ) ^ (2 - 1)) +
          cubic13_a03 * (↑3 * (0 : ℝ) ^ (3 - 1))) 0 :=
      h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
        unfold cubic13_P cubic13_P1 cubic13_P3
        simp only [Pi.add_apply, id_eq]
        ring)
    have hval : 0 + (cubic13_c01 + cubic13_a21 * s ^ 2) * 1 +
        cubic13_a12 * s * (↑2 * (0 : ℝ) ^ (2 - 1)) +
        cubic13_a03 * (↑3 * (0 : ℝ) ^ (3 - 1)) = -1 := by
      have hc := cubic_h3_13_c01_add_a21
      rcases hs with rfl | rfl <;> (norm_num; linarith)
    rwa [hval] at h3
  have hQx : HasDerivAt (fun x => cubic13_Q x 0) 1 s := by
    have h1 := ((hasDerivAt_pow 3 s).sub (hasDerivAt_id s)).const_mul (1 / 2 : ℝ)
    have h2 : HasDerivAt (fun x => cubic13_Q x 0)
        ((1 / 2 : ℝ) * (↑3 * s ^ (3 - 1) - 1)) s :=
      h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
        unfold cubic13_Q cubic13_Q1 cubic13_Q3
        simp only [Pi.sub_apply, id_eq]
        ring)
    have hval : (1 / 2 : ℝ) * (↑3 * s ^ (3 - 1) - 1) = 1 := by
      rcases hs with rfl | rfl <;> norm_num
    rwa [hval] at h2
  have hQy : HasDerivAt (fun y => cubic13_Q s y) 0 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) ((1 / 2 : ℝ) * (s ^ 3 - s))).add
      ((hasDerivAt_id (0 : ℝ)).const_mul (cubic13_b21 * (s ^ 2 - 1)))
    have h2 := (h1.add ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (cubic13_b12 * s))).add
      ((hasDerivAt_pow 3 (0 : ℝ)).const_mul cubic13_b03)
    have h3 : HasDerivAt (fun y => cubic13_Q s y)
        (0 + cubic13_b21 * (s ^ 2 - 1) * 1 +
          cubic13_b12 * s * (↑2 * (0 : ℝ) ^ (2 - 1)) +
          cubic13_b03 * (↑3 * (0 : ℝ) ^ (3 - 1))) 0 :=
      h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
        unfold cubic13_Q cubic13_Q1 cubic13_Q3
        simp only [Pi.add_apply, id_eq]
        ring)
    have hval : 0 + cubic13_b21 * (s ^ 2 - 1) * 1 +
        cubic13_b12 * s * (↑2 * (0 : ℝ) ^ (2 - 1)) +
        cubic13_b03 * (↑3 * (0 : ℝ) ^ (3 - 1)) = 0 := by
      rcases hs with rfl | rfl <;> norm_num
    rwa [hval] at h3
  exact ⟨hPx, hPy, hQx, hQy, by ring, by linarith [cubic13_halfDelta_pos]⟩

/-- **Globally Positive Time-Rescaling Equivalence (`D(x, y) = 1 + x^2 + y^2`).**
Dividing any planar vector field `(P, Q)` by `D(x, y) = 1 + x^2 + y^2 >= 1 > 0`
preserves equilibria identically and yields the exact same oriented trajectories under
the smooth strictly increasing time reparameterization `s'(t) = 1 + x(s(t))^2 + y(s(t))^2`. -/
theorem time_rescaling_inv_one_add_sq_equiv
    (P Q : ℝ → ℝ → ℝ) (x y s : ℝ → ℝ) (t : ℝ)
    (hs : HasDerivAt s (1 + (x (s t)) ^ 2 + (y (s t)) ^ 2) t)
    (hx : HasDerivAt x (P (x (s t)) (y (s t)) / (1 + (x (s t)) ^ 2 + (y (s t)) ^ 2)) (s t))
    (hy : HasDerivAt y (Q (x (s t)) (y (s t)) / (1 + (x (s t)) ^ 2 + (y (s t)) ^ 2)) (s t)) :
    (∀ u v : ℝ, 1 ≤ 1 + u ^ 2 + v ^ 2) ∧
    (∀ u v : ℝ,
      (P u v / (1 + u ^ 2 + v ^ 2) = 0 ∧ Q u v / (1 + u ^ 2 + v ^ 2) = 0) ↔
      (P u v = 0 ∧ Q u v = 0)) ∧
    HasDerivAt (fun τ => x (s τ)) (P (x (s t)) (y (s t))) t ∧
    HasDerivAt (fun τ => y (s τ)) (Q (x (s t)) (y (s t))) t := by
  have hD_ge : ∀ u v : ℝ, 1 ≤ 1 + u ^ 2 + v ^ 2 := by
    intro u v
    nlinarith [sq_nonneg u, sq_nonneg v]
  have hD_ne : ∀ u v : ℝ, 1 + u ^ 2 + v ^ 2 ≠ 0 := by
    intro u v
    linarith [hD_ge u v]
  refine ⟨hD_ge, ?_, ?_, ?_⟩
  · intro u v
    simp [div_eq_zero_iff, hD_ne u v]
  · have hcx : HasDerivAt (fun τ => x (s τ))
        (P (x (s t)) (y (s t)) / (1 + (x (s t)) ^ 2 + (y (s t)) ^ 2) *
          (1 + (x (s t)) ^ 2 + (y (s t)) ^ 2)) t := hx.comp t hs
    rwa [div_mul_cancel₀ _ (hD_ne (x (s t)) (y (s t)))] at hcx
  · have hcy : HasDerivAt (fun τ => y (s τ))
        (Q (x (s t)) (y (s t)) / (1 + (x (s t)) ^ 2 + (y (s t)) ^ 2) *
          (1 + (x (s t)) ^ 2 + (y (s t)) ^ 2)) t := hy.comp t hs
    rwa [div_mul_cancel₀ _ (hD_ne (x (s t)) (y (s t)))] at hcy

end Hilbert16
