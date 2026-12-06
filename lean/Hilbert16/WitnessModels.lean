import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic
import Hilbert16.ReversibleLienard

/-!
# Exact Algebraic Verification of the Concrete Rational Polynomial Witnesses

This module verifies exact algebraic properties (exact degrees, exact normal forms,
and exact equilibrium classifications) of our concrete rational witnesses in
`verifier/witnesses.json`:

1. `kukles_cubic_7_unique_equilibrium`: Proves `(0, 0)` is the **unique** real
   equilibrium of our 7-cycle canonical planar cubic Kukles witness `kukles_cubic_7`
   (by exact negative quadratic discriminant `Δ < 0`).
2. `lienard_deg6_4_unique_equilibrium` & `lienard_deg7_5_unique_equilibrium`:
   Proves `(0, 0)` is the **unique** real equilibrium of our explicit classical
   Lienard witnesses `L(6) >= 4` and `L(7) >= 5`.
3. `gen_lienard_h7_5_exact_degrees` & `gen_lienard_h7_5_equilibria`:
   Proves our 9-cycle witness `gen_lienard_h7_5` has exact degrees
   `natDegree g = 5`, `natDegree f = 6` (hence `deg F = 7`, `deg g = 5`),
   and exact 5 equilibria `(-37/20, 0), (-1, 0), (1/10, 0), (1, 0), (37/20, 0)`.
4. `gen_lienard_h7_3_exact_degrees` & `gen_lienard_h7_3_equilibria`:
   Proves our 8-cycle witness `gen_lienard_h7_3` has exact degrees
   `natDegree g = 3`, `natDegree f = 6` (hence `deg F = 7`, `deg g = 3`),
   and exact 3 equilibria `(-1, 0), (1/50, 0), (1, 0)`.
5. `gen_lienard_h6_3_exact_degrees` & `gen_lienard_h6_3_equilibria`:
   Proves our 6-cycle witness `gen_lienard_h6_3` has exact degrees
   `natDegree g = 3`, `natDegree f = 5` (hence `deg F = 6`, `deg g = 3`),
   and exact 3 equilibria `(-1, 0), (9/20, 0), (1, 0)`.
-/

namespace Hilbert16

open Polynomial

/-! ### Helper for exact `natDegree` of explicit polynomials -/

lemma natDegree_eq_of_coeff_top {p : Polynomial ℝ} {n : ℕ}
    (hle : p.natDegree ≤ n) (htop : p.coeff n ≠ 0) : p.natDegree = n :=
  le_antisymm hle (le_natDegree_of_ne_zero htop)

/-! ### 1. Canonical Planar Cubic Kukles (`kukles_cubic_7`, 7 limit cycles) -/

def kukles7P (_x y : ℝ) : ℝ := y

noncomputable def kukles7Q (x y : ℝ) : ℝ :=
  -x - (936655603 / 10000000000000 : ℝ) * y
  - (2767565631 / 1250000000 : ℝ) * x ^ 2
  + (2298201247 / 2000000000 : ℝ) * x * y
  + (7967534979 / 5000000000 : ℝ) * y ^ 2
  - (16521131539 / 10000000000 : ℝ) * x ^ 3
  - (11414343077 / 5000000000 : ℝ) * x ^ 2 * y
  + (395879191 / 312500000 : ℝ) * x * y ^ 2
  + y ^ 3

/-- `(0, 0)` is the **unique** real equilibrium of `kukles_cubic_7`. -/
theorem kukles_cubic_7_unique_equilibrium (x y : ℝ) :
    (kukles7P x y = 0 ∧ kukles7Q x y = 0) ↔ (x = 0 ∧ y = 0) := by
  constructor
  · rintro ⟨hP, hQ⟩
    have hy : y = 0 := hP
    subst hy
    refine ⟨?_, rfl⟩
    unfold kukles7Q at hQ
    have hfac : x * (1 + (2767565631 / 1250000000 : ℝ) * x +
        (16521131539 / 10000000000 : ℝ) * x ^ 2) = 0 := by linarith
    have hquad_pos :
        0 < 1 + (2767565631 / 1250000000 : ℝ) * x +
          (16521131539 / 10000000000 : ℝ) * x ^ 2 := by
      have hsq : 0 ≤ (x + (2767565631 / 1250000000 : ℝ) /
          (2 * (16521131539 / 10000000000 : ℝ))) ^ 2 := sq_nonneg _
      nlinarith
    exact (mul_eq_zero.mp hfac).resolve_right (ne_of_gt hquad_pos)
  · rintro ⟨rfl, rfl⟩
    unfold kukles7P kukles7Q
    constructor <;> ring

/-! ### 2. Classical Lienard `L(6) >= 4` and `L(7) >= 5` -/

noncomputable def lienard6F (x : ℝ) : ℝ :=
  -(319 / 5000000 : ℝ) * x + (978573 / 100000 : ℝ) * x ^ 2
  + (1261 / 50000 : ℝ) * x ^ 3 - (115191 / 10000 : ℝ) * x ^ 4
  - (299 / 6250 : ℝ) * x ^ 5 + (380951 / 100000 : ℝ) * x ^ 6

noncomputable def lienard7F (x : ℝ) : ℝ :=
  -(35211 / 20000000000 : ℝ) * x + (823737501 / 100000000 : ℝ) * x ^ 2
  + (146301 / 12500000 : ℝ) * x ^ 3 - (867118073 / 100000000 : ℝ) * x ^ 4
  - (13 / 500 : ℝ) * x ^ 5 + (26178257 / 10000000 : ℝ) * x ^ 6
  + (81551 / 12500000 : ℝ) * x ^ 7

theorem lienard_deg6_4_unique_equilibrium (x y : ℝ) :
    (y - lienard6F x = 0 ∧ -x = 0) ↔ (x = 0 ∧ y = 0) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hx : x = 0 := by linarith
    subst hx
    unfold lienard6F at h1
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    unfold lienard6F
    constructor <;> ring

theorem lienard_deg7_5_unique_equilibrium (x y : ℝ) :
    (y - lienard7F x = 0 ∧ -x = 0) ↔ (x = 0 ∧ y = 0) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hx : x = 0 := by linarith
    subst hx
    unfold lienard7F at h1
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    unfold lienard7F
    constructor <;> ring

/-! ### 3. Generalized Lienard `H(7, 5) >= 9`, `H(7, 3) >= 8`, `H(6, 3) >= 6` -/

noncomputable def g75Poly : Polynomial ℝ :=
  (X + C (37 / 20)) * (X + C 1) * (X - C (1 / 10)) * (X - C 1) * (X - C (37 / 20))

noncomputable def b75Poly : Polynomial ℝ :=
  C (332 / 10000) + C (-2803 / 10000) * X + C (-1952 / 10000) * X ^ 2 +
  C (841 / 10000) * X ^ 3 + C (9022 / 10000) * X ^ 4 + C (-2474 / 10000) * X ^ 6

noncomputable def f75Poly : Polynomial ℝ :=
  -(C (1 / 2) * g75Poly + C (1 / 500) * b75Poly)

/-- Exact degrees `(deg f, deg g) = (6, 5)` (hence `(deg F, deg g) = (7, 5)`) for `gen_lienard_h7_5`. -/
theorem gen_lienard_h7_5_exact_degrees :
    g75Poly.natDegree = 5 ∧ f75Poly.natDegree = 6 := by
  have hm1 : (X + C (37 / 20 : ℝ)).Monic := monic_X_add_C _
  have hm2 : (X + C (1 : ℝ)).Monic := monic_X_add_C _
  have hm3 : (X - C (1 / 10 : ℝ)).Monic := monic_X_sub_C _
  have hm4 : (X - C (1 : ℝ)).Monic := monic_X_sub_C _
  have hm5 : (X - C (37 / 20 : ℝ)).Monic := monic_X_sub_C _
  have hg_deg : g75Poly.natDegree = 5 := by
    unfold g75Poly
    rw [(hm1.mul hm2 |>.mul hm3 |>.mul hm4).natDegree_mul hm5,
        (hm1.mul hm2 |>.mul hm3).natDegree_mul hm4,
        (hm1.mul hm2).natDegree_mul hm3,
        hm1.natDegree_mul hm2,
        natDegree_X_add_C, natDegree_X_add_C, natDegree_X_sub_C, natDegree_X_sub_C,
        natDegree_X_sub_C]
  have hb_le : b75Poly.natDegree ≤ 6 := by
    unfold b75Poly
    compute_degree!
  have hf_le : f75Poly.natDegree ≤ 6 := by
    have h := (gen_lienard_normal_form_equiv g75Poly b75Poly (1 / 2) (1 / 500)).2
    change f75Poly.natDegree ≤ max g75Poly.natDegree b75Poly.natDegree at h
    omega
  have hg_c6 : g75Poly.coeff 6 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hf_c6 : f75Poly.coeff 6 ≠ 0 := by
    unfold f75Poly b75Poly
    simp only [coeff_neg, coeff_add, coeff_C_mul, hg_c6, coeff_C, coeff_X, coeff_X_pow]
    norm_num
  exact ⟨hg_deg, natDegree_eq_of_coeff_top hf_le hf_c6⟩

/-- Exact 5 equilibria of `gen_lienard_h7_5`: `(-37/20, 0), (-1, 0), (1/10, 0), (1, 0), (37/20, 0)`. -/
theorem gen_lienard_h7_5_equilibria (x y : ℝ) :
    (y = 0 ∧ -g75Poly.eval x - f75Poly.eval x * y = 0) ↔
      (y = 0 ∧ (x = -37 / 20 ∨ x = -1 ∨ x = 1 / 10 ∨ x = 1 ∨ x = 37 / 20)) := by
  constructor
  · rintro ⟨rfl, hQ⟩
    refine ⟨rfl, ?_⟩
    simp only [mul_zero, sub_zero, neg_eq_zero] at hQ
    simp only [g75Poly, eval_mul, eval_add, eval_sub, eval_X, eval_C] at hQ
    rcases mul_eq_zero.mp hQ with h1234 | h5
    · rcases mul_eq_zero.mp h1234 with h123 | h4
      · rcases mul_eq_zero.mp h123 with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · left; linarith
          · right; left; linarith
        · right; right; left; linarith
      · right; right; right; left; linarith
    · right; right; right; right; linarith
  · rintro ⟨rfl, hx⟩
    refine ⟨rfl, ?_⟩
    simp only [mul_zero, sub_zero, neg_eq_zero, g75Poly, eval_mul, eval_add, eval_sub,
      eval_X, eval_C]
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num

noncomputable def g73Poly : Polynomial ℝ :=
  (X + C 1) * (X - C (1 / 50)) * (X - C 1)

noncomputable def b73Poly : Polynomial ℝ :=
  C (-529 / 10000) + C (-75 / 10000) * X + C (-5560 / 10000) * X ^ 2 +
  C (8059 / 10000) * X ^ 4 + C (72 / 10000) * X ^ 5 + C (-1962 / 10000) * X ^ 6

noncomputable def f73Poly : Polynomial ℝ :=
  -(C (1 / 2) * g73Poly + C (1 / 500) * b73Poly)

/-- Exact degrees `(deg f, deg g) = (6, 3)` (hence `(deg F, deg g) = (7, 3)`) for `gen_lienard_h7_3`. -/
theorem gen_lienard_h7_3_exact_degrees :
    g73Poly.natDegree = 3 ∧ f73Poly.natDegree = 6 := by
  have hm1 : (X + C (1 : ℝ)).Monic := monic_X_add_C _
  have hm2 : (X - C (1 / 50 : ℝ)).Monic := monic_X_sub_C _
  have hm3 : (X - C (1 : ℝ)).Monic := monic_X_sub_C _
  have hg_deg : g73Poly.natDegree = 3 := by
    unfold g73Poly
    rw [(hm1.mul hm2).natDegree_mul hm3, hm1.natDegree_mul hm2,
        natDegree_X_add_C, natDegree_X_sub_C, natDegree_X_sub_C]
  have hb_le : b73Poly.natDegree ≤ 6 := by
    unfold b73Poly
    compute_degree!
  have hf_le : f73Poly.natDegree ≤ 6 := by
    have h := (gen_lienard_normal_form_equiv g73Poly b73Poly (1 / 2) (1 / 500)).2
    change f73Poly.natDegree ≤ max g73Poly.natDegree b73Poly.natDegree at h
    omega
  have hg_c6 : g73Poly.coeff 6 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hf_c6 : f73Poly.coeff 6 ≠ 0 := by
    unfold f73Poly b73Poly
    simp only [coeff_neg, coeff_add, coeff_C_mul, hg_c6, coeff_C, coeff_X, coeff_X_pow]
    norm_num
  exact ⟨hg_deg, natDegree_eq_of_coeff_top hf_le hf_c6⟩

/-- Exact 3 equilibria of `gen_lienard_h7_3`: `(-1, 0), (1/50, 0), (1, 0)`. -/
theorem gen_lienard_h7_3_equilibria (x y : ℝ) :
    (y = 0 ∧ -g73Poly.eval x - f73Poly.eval x * y = 0) ↔
      (y = 0 ∧ (x = -1 ∨ x = 1 / 50 ∨ x = 1)) := by
  constructor
  · rintro ⟨rfl, hQ⟩
    refine ⟨rfl, ?_⟩
    simp only [mul_zero, sub_zero, neg_eq_zero, g73Poly, eval_mul, eval_add, eval_sub,
      eval_X, eval_C] at hQ
    rcases mul_eq_zero.mp hQ with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · left; linarith
      · right; left; linarith
    · right; right; linarith
  · rintro ⟨rfl, hx⟩
    refine ⟨rfl, ?_⟩
    simp only [mul_zero, sub_zero, neg_eq_zero, g73Poly, eval_mul, eval_add, eval_sub,
      eval_X, eval_C]
    rcases hx with rfl | rfl | rfl <;> norm_num

noncomputable def g63Poly : Polynomial ℝ :=
  (X + C 1) * (X - C (9 / 20)) * (X - C 1)

noncomputable def b63Poly : Polynomial ℝ :=
  C (-899 / 10000) + C (3306 / 10000) * X + C (6675 / 10000) * X ^ 2 +
  C (-5744 / 10000) * X ^ 4 + C (-3265 / 10000) * X ^ 5

noncomputable def f63Poly : Polynomial ℝ :=
  -(C (1 / 2) * g63Poly + C (1 / 100) * b63Poly)

/-- Exact degrees `(deg f, deg g) = (5, 3)` (hence `(deg F, deg g) = (6, 3)`) for `gen_lienard_h6_3`. -/
theorem gen_lienard_h6_3_exact_degrees :
    g63Poly.natDegree = 3 ∧ f63Poly.natDegree = 5 := by
  have hm1 : (X + C (1 : ℝ)).Monic := monic_X_add_C _
  have hm2 : (X - C (9 / 20 : ℝ)).Monic := monic_X_sub_C _
  have hm3 : (X - C (1 : ℝ)).Monic := monic_X_sub_C _
  have hg_deg : g63Poly.natDegree = 3 := by
    unfold g63Poly
    rw [(hm1.mul hm2).natDegree_mul hm3, hm1.natDegree_mul hm2,
        natDegree_X_add_C, natDegree_X_sub_C, natDegree_X_sub_C]
  have hb_le : b63Poly.natDegree ≤ 5 := by
    unfold b63Poly
    compute_degree!
  have hf_le : f63Poly.natDegree ≤ 5 := by
    have h := (gen_lienard_normal_form_equiv g63Poly b63Poly (1 / 2) (1 / 100)).2
    change f63Poly.natDegree ≤ max g63Poly.natDegree b63Poly.natDegree at h
    omega
  have hg_c5 : g63Poly.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hf_c5 : f63Poly.coeff 5 ≠ 0 := by
    unfold f63Poly b63Poly
    simp only [coeff_neg, coeff_add, coeff_C_mul, hg_c5, coeff_C, coeff_X, coeff_X_pow]
    norm_num
  exact ⟨hg_deg, natDegree_eq_of_coeff_top hf_le hf_c5⟩

/-- Exact 3 equilibria of `gen_lienard_h6_3`: `(-1, 0), (9/20, 0), (1, 0)`. -/
theorem gen_lienard_h6_3_equilibria (x y : ℝ) :
    (y = 0 ∧ -g63Poly.eval x - f63Poly.eval x * y = 0) ↔
      (y = 0 ∧ (x = -1 ∨ x = 9 / 20 ∨ x = 1)) := by
  constructor
  · rintro ⟨rfl, hQ⟩
    refine ⟨rfl, ?_⟩
    simp only [mul_zero, sub_zero, neg_eq_zero, g63Poly, eval_mul, eval_add, eval_sub,
      eval_X, eval_C] at hQ
    rcases mul_eq_zero.mp hQ with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · left; linarith
      · right; left; linarith
    · right; right; linarith
  · rintro ⟨rfl, hx⟩
    refine ⟨rfl, ?_⟩
    simp only [mul_zero, sub_zero, neg_eq_zero, g63Poly, eval_mul, eval_add, eval_sub,
      eval_X, eval_C]
    rcases hx with rfl | rfl | rfl <;> norm_num

/-! ### 4. World-Record Generalized Lienard Systems: `deg(f,g) = (8,3)>=10, (10,3)>=13, (12,3)>=15` -/

noncomputable def gWR3Poly : Polynomial ℝ :=
  X * (X - C 1) * (X + C 1)

lemma gWR3Poly_natDegree : gWR3Poly.natDegree = 3 := by
  have hm1 : (X : Polynomial ℝ).Monic := monic_X
  have hm2 : (X - C (1 : ℝ)).Monic := monic_X_sub_C _
  have hm3 : (X + C (1 : ℝ)).Monic := monic_X_add_C _
  unfold gWR3Poly
  rw [(hm1.mul hm2).natDegree_mul hm3, hm1.natDegree_mul hm2,
      natDegree_X, natDegree_X_sub_C, natDegree_X_add_C]

noncomputable def bWR83Poly : Polynomial ℝ :=
  C (-567453 / 16777216) + C (-11356774 / 16777216) * X ^ 2 +
  C (11906162 / 16777216) * X ^ 4 + C (2291423 / 16777216) * X ^ 6 +
  C (-2273619 / 16777216) * X ^ 8

noncomputable def fWR83Poly : Polynomial ℝ :=
  -(C (9 / 4) * gWR3Poly + C (1 / 4096) * bWR83Poly)

/-- Exact degrees `(deg f, deg g) = (8, 3)` (hence `(deg F, deg g) = (9, 3)`) for `gen_lienard_wr_8_3`. -/
theorem gen_lienard_wr_8_3_exact_degrees :
    gWR3Poly.natDegree = 3 ∧ fWR83Poly.natDegree = 8 := by
  have hg_deg : gWR3Poly.natDegree = 3 := gWR3Poly_natDegree
  have hb_le : bWR83Poly.natDegree ≤ 8 := by
    unfold bWR83Poly
    compute_degree!
  have hf_le : fWR83Poly.natDegree ≤ 8 := by
    have h := (gen_lienard_normal_form_equiv gWR3Poly bWR83Poly (9 / 4) (1 / 4096)).2
    change fWR83Poly.natDegree ≤ max gWR3Poly.natDegree bWR83Poly.natDegree at h
    omega
  have hg_c8 : gWR3Poly.coeff 8 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hf_c8 : fWR83Poly.coeff 8 ≠ 0 := by
    unfold fWR83Poly bWR83Poly
    simp only [coeff_neg, coeff_add, coeff_C_mul, hg_c8, coeff_C, coeff_X_pow]
    norm_num
  exact ⟨hg_deg, natDegree_eq_of_coeff_top hf_le hf_c8⟩

/-- Exact 3 equilibria of `gen_lienard_wr_8_3`: `(-1, 0), (0, 0), (1, 0)`. -/
theorem gen_lienard_wr_8_3_equilibria (x y : ℝ) :
    (y = 0 ∧ -gWR3Poly.eval x - fWR83Poly.eval x * y = 0) ↔
      (y = 0 ∧ (x = -1 ∨ x = 0 ∨ x = 1)) := by
  constructor
  · rintro ⟨rfl, hQ⟩
    refine ⟨rfl, ?_⟩
    simp only [mul_zero, sub_zero, neg_eq_zero, gWR3Poly, eval_mul, eval_add, eval_sub,
      eval_X, eval_C] at hQ
    rcases mul_eq_zero.mp hQ with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · right; left; exact h1
      · right; right; linarith
    · left; linarith
  · rintro ⟨rfl, hx⟩
    refine ⟨rfl, ?_⟩
    simp only [mul_zero, sub_zero, neg_eq_zero, gWR3Poly, eval_mul, eval_add, eval_sub,
      eval_X, eval_C]
    rcases hx with rfl | rfl | rfl <;> norm_num

noncomputable def bWR103Poly : Polynomial ℝ :=
  C (-17792731 / 1073741824) + C (-486771008 / 1073741824) * X ^ 2 +
  C (105950735 / 1073741824) * X ^ 4 + C (818827037 / 1073741824) * X ^ 6 +
  C (-479982610 / 1073741824) * X ^ 8 + C (59768958 / 1073741824) * X ^ 10

noncomputable def fWR103Poly : Polynomial ℝ :=
  -(C (5 / 8) * gWR3Poly + C (1 / 16384) * bWR103Poly)

/-- Exact degrees `(deg f, deg g) = (10, 3)` (hence `(deg F, deg g) = (11, 3)`) for `gen_lienard_wr_10_3`. -/
theorem gen_lienard_wr_10_3_exact_degrees :
    gWR3Poly.natDegree = 3 ∧ fWR103Poly.natDegree = 10 := by
  have hg_deg : gWR3Poly.natDegree = 3 := gWR3Poly_natDegree
  have hb_le : bWR103Poly.natDegree ≤ 10 := by
    unfold bWR103Poly
    compute_degree!
  have hf_le : fWR103Poly.natDegree ≤ 10 := by
    have h := (gen_lienard_normal_form_equiv gWR3Poly bWR103Poly (5 / 8) (1 / 16384)).2
    change fWR103Poly.natDegree ≤ max gWR3Poly.natDegree bWR103Poly.natDegree at h
    omega
  have hg_c10 : gWR3Poly.coeff 10 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hf_c10 : fWR103Poly.coeff 10 ≠ 0 := by
    unfold fWR103Poly bWR103Poly
    simp only [coeff_neg, coeff_add, coeff_C_mul, hg_c10, coeff_C, coeff_X_pow]
    norm_num
  exact ⟨hg_deg, natDegree_eq_of_coeff_top hf_le hf_c10⟩

/-- Exact 3 equilibria of `gen_lienard_wr_10_3`: `(-1, 0), (0, 0), (1, 0)`. -/
theorem gen_lienard_wr_10_3_equilibria (x y : ℝ) :
    (y = 0 ∧ -gWR3Poly.eval x - fWR103Poly.eval x * y = 0) ↔
      (y = 0 ∧ (x = -1 ∨ x = 0 ∨ x = 1)) := by
  constructor
  · rintro ⟨rfl, hQ⟩
    refine ⟨rfl, ?_⟩
    simp only [mul_zero, sub_zero, neg_eq_zero, gWR3Poly, eval_mul, eval_add, eval_sub,
      eval_X, eval_C] at hQ
    rcases mul_eq_zero.mp hQ with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · right; left; exact h1
      · right; right; linarith
    · left; linarith
  · rintro ⟨rfl, hx⟩
    refine ⟨rfl, ?_⟩
    simp only [mul_zero, sub_zero, neg_eq_zero, gWR3Poly, eval_mul, eval_add, eval_sub,
      eval_X, eval_C]
    rcases hx with rfl | rfl | rfl <;> norm_num

noncomputable def bWR123Poly : Polynomial ℝ :=
  C (-215883740 / 68719476736) + C (-12304762813 / 68719476736) * X ^ 2 +
  C (-21783429901 / 68719476736) * X ^ 4 + C (59218085639 / 68719476736) * X ^ 6 +
  C (-24095206876 / 68719476736) * X ^ 8 + C (-2494945816 / 68719476736) * X ^ 10 +
  C (1676142967 / 68719476736) * X ^ 12

noncomputable def fWR123Poly : Polynomial ℝ :=
  -(C (3 / 2) * gWR3Poly + C (1 / 65536) * bWR123Poly)

/-- Exact degrees `(deg f, deg g) = (12, 3)` (hence `(deg F, deg g) = (13, 3)`) for `gen_lienard_wr_12_3`. -/
theorem gen_lienard_wr_12_3_exact_degrees :
    gWR3Poly.natDegree = 3 ∧ fWR123Poly.natDegree = 12 := by
  have hg_deg : gWR3Poly.natDegree = 3 := gWR3Poly_natDegree
  have hb_le : bWR123Poly.natDegree ≤ 12 := by
    unfold bWR123Poly
    compute_degree!
  have hf_le : fWR123Poly.natDegree ≤ 12 := by
    have h := (gen_lienard_normal_form_equiv gWR3Poly bWR123Poly (3 / 2) (1 / 65536)).2
    change fWR123Poly.natDegree ≤ max gWR3Poly.natDegree bWR123Poly.natDegree at h
    omega
  have hg_c12 : gWR3Poly.coeff 12 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hf_c12 : fWR123Poly.coeff 12 ≠ 0 := by
    unfold fWR123Poly bWR123Poly
    simp only [coeff_neg, coeff_add, coeff_C_mul, hg_c12, coeff_C, coeff_X_pow]
    norm_num
  exact ⟨hg_deg, natDegree_eq_of_coeff_top hf_le hf_c12⟩

/-- Exact 3 equilibria of `gen_lienard_wr_12_3`: `(-1, 0), (0, 0), (1, 0)`. -/
theorem gen_lienard_wr_12_3_equilibria (x y : ℝ) :
    (y = 0 ∧ -gWR3Poly.eval x - fWR123Poly.eval x * y = 0) ↔
      (y = 0 ∧ (x = -1 ∨ x = 0 ∨ x = 1)) := by
  constructor
  · rintro ⟨rfl, hQ⟩
    refine ⟨rfl, ?_⟩
    simp only [mul_zero, sub_zero, neg_eq_zero, gWR3Poly, eval_mul, eval_add, eval_sub,
      eval_X, eval_C] at hQ
    rcases mul_eq_zero.mp hQ with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · right; left; exact h1
      · right; right; linarith
    · left; linarith
  · rintro ⟨rfl, hx⟩
    refine ⟨rfl, ?_⟩
    simp only [mul_zero, sub_zero, neg_eq_zero, gWR3Poly, eval_mul, eval_add, eval_sub,
      eval_X, eval_C]
    rcases hx with rfl | rfl | rfl <;> norm_num

end Hilbert16
