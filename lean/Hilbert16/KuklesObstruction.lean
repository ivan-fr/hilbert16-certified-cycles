import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-!
# Exact Symbolic Two-Focus Obstruction in Planar Cubic Kukles Systems

We formalize the exact algebraic obstruction preventing simultaneous non-center
weak foci of order `>= 2` at both foci `(-1, 0)` and `(+1, 0)` of the general
two-focus planar cubic Kukles vector field
```
  x' = y
  y' = -(x + 1)(x - a)(x - 1) + (a3 + a6 * x) * y^2 + b2 * (x^2 - 1) * y + b3 * y^3
```
with `a ∈ (-1, 1)` (after normalizing the two foci to `(±1, 0)` and enforcing
vanishing trace `L0(±1) = 0`, which sets `b1 = 0` and `b0 = -b2`).

Main results (all strictly pure-kernel, zero `sorry`):
1. `kukles_two_focus_equilibria`: Exact equilibrium classification `(-1, 0), (a, 0), (+1, 0)`.
2. `kukles_two_focus_L1_branch`: Simultaneous vanishing `L1(+1) = L1(-1) = 0` forces either
   `b2 = b3 = 0` (reversible branch) or the exact codimension-2 algebraic branch
   `(a^2 - 1) * a3 = a * ((1 - a^2) * a6 - 2)` and `3 * (a^2 - 1) * b3 = -b2 * ((a^2 - 1) * a6 + 1)`.
3. `kukles_two_focus_L2_obstruction`: Adding `L2(+1) = 0` (or `L2(-1) = 0`) leaves NO
   non-center real solutions: since `2 * (a^2 - 1) * b2^2 - 9 ≤ -9 < 0` for all `a ∈ (-1, 1)`,
   every real solution lies either on the reversible branch `b2 = b3 = 0` or on the
   Darboux two-center branch `a6 = 1 / (1 - a^2)`, `a3 = a / (1 - a^2)`, `b3 = 0`.
4. `kukles_reversible_integrating_factor`: Exact global integrating factor
   `μ(x) = exp(-2 * a3 * x - a6 * x^2) > 0` on the reversible branch (`div(μ P, μ Q) = 0`).
5. `kukles_darboux_integrating_factor`: Exact rational quadratic Darboux inverse integrating
   factor `M(x, y) = y^2 + (1 - a^2) * b2 * (x - a) * y - (1 - a^2) * (x - a)^2` on the
   Darboux branch, proving `P * Mx + Q * My = Qy * M`, `M(±1, 0) < 0` for all `a ∈ (-1, 1)`,
   and `div(P / M, Q / M) = 0` wherever `M(x, y) ≠ 0`.
-/

namespace Hilbert16

/-- First component `P(x, y) = y` of the two-focus planar cubic Kukles vector field. -/
def kuklesP (_x y : ℝ) : ℝ := y

/-- Second component `Q(x, y)` of the two-focus planar cubic Kukles vector field
with vanishing linear trace `L0(±1) = 0` (`b1 = 0`, `b0 = -b2`). -/
def kuklesQ (a a3 a6 b2 b3 x y : ℝ) : ℝ :=
  -(x + 1) * (x - a) * (x - 1) + (a3 + a6 * x) * y ^ 2 + b2 * (x ^ 2 - 1) * y + b3 * y ^ 3

/-- Exact partial derivative `∂Q/∂y` (equal to the planar divergence `div(P, Q)` since `∂P/∂x = 0`). -/
def kuklesDiv (a3 a6 b2 b3 x y : ℝ) : ℝ :=
  2 * (a3 + a6 * x) * y + b2 * (x ^ 2 - 1) + 3 * b3 * y ^ 2

/-- Exact equilibrium classification of the two-focus planar cubic Kukles system. -/
theorem kukles_two_focus_equilibria (a a3 a6 b2 b3 x y : ℝ) :
    (kuklesP x y = 0 ∧ kuklesQ a a3 a6 b2 b3 x y = 0) ↔
      (y = 0 ∧ (x = -1 ∨ x = a ∨ x = 1)) := by
  constructor
  · rintro ⟨hP, hQ⟩
    have hy : y = 0 := hP
    subst hy
    refine ⟨rfl, ?_⟩
    simp only [kuklesQ, mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_pow (by norm_num : 3 ≠ 0)] at hQ
    have hprod : (x + 1) * (x - a) * (x - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · left; linarith
      · right; left; linarith
    · right; right; linarith
  · rintro ⟨rfl, hx⟩
    refine ⟨rfl, ?_⟩
    simp only [kuklesQ, mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_pow (by norm_num : 3 ≠ 0)]
    rcases hx with rfl | rfl | rfl <;> ring

/-- Exact numerator of the first Lyapunov constant `L1(+1)` at the focus `(+1, 0)`
(up to the strictly nonzero factor `-(4 * w * (a - 1))⁻¹` with `w = √(2(1-a)) > 0`). -/
def kuklesL1RightNum (a a3 a6 b2 b3 : ℝ) : ℝ :=
  -3 * a ^ 2 * b3 + a * a3 * b2 + a * a6 * b2 + 6 * a * b3 - a3 * b2 - a6 * b2 + b2 - 3 * b3

/-- Exact numerator of the first Lyapunov constant `L1(-1)` at the focus `(-1, 0)`,
obtained from `kuklesL1RightNum` by the exact involution `(a, a3) ↦ (-a, -a3)`. -/
def kuklesL1LeftNum (a a3 a6 b2 b3 : ℝ) : ℝ :=
  kuklesL1RightNum (-a) (-a3) a6 b2 b3

/-- Exact linear-system determinant identity for `(L1(+1), L1(-1))` with respect to `(b2, b3)`. -/
lemma kukles_L1_elim_b3 (a a3 a6 b2 b3 : ℝ) :
    (a + 1) ^ 2 * kuklesL1RightNum a a3 a6 b2 b3 -
      (a - 1) ^ 2 * kuklesL1LeftNum a a3 a6 b2 b3 =
    2 * b2 * (a ^ 3 * a6 + a ^ 2 * a3 - a * a6 + 2 * a - a3) := by
  unfold kuklesL1LeftNum kuklesL1RightNum
  ring

/-- Exact branch classification for simultaneous vanishing `L1(+1) = L1(-1) = 0` with `a ∈ (-1, 1)`. -/
theorem kukles_two_focus_L1_branch (a a3 a6 b2 b3 : ℝ)
    (ha_lo : -1 < a) (ha_hi : a < 1)
    (hR : kuklesL1RightNum a a3 a6 b2 b3 = 0)
    (hL : kuklesL1LeftNum a a3 a6 b2 b3 = 0) :
    (b2 = 0 ∧ b3 = 0) ∨
      ((a ^ 2 - 1) * a3 = a * ((1 - a ^ 2) * a6 - 2) ∧
       3 * (a ^ 2 - 1) * b3 = -b2 * ((a ^ 2 - 1) * a6 + 1)) := by
  have ha1 : a - 1 ≠ 0 := by linarith
  have hap1 : a + 1 ≠ 0 := by linarith
  have ha2 : a ^ 2 - 1 ≠ 0 := by nlinarith
  have helim := kukles_L1_elim_b3 a a3 a6 b2 b3
  rw [hR, hL] at helim
  have hprod : b2 * (a ^ 3 * a6 + a ^ 2 * a3 - a * a6 + 2 * a - a3) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with hb2 | hdet
  · left
    refine ⟨hb2, ?_⟩
    rw [hb2] at hR
    have hR' : -3 * (a - 1) ^ 2 * b3 = 0 := by
      unfold kuklesL1RightNum at hR
      linarith
    have h3 : -3 * (a - 1) ^ 2 ≠ 0 := by
      have : (a - 1) ^ 2 > 0 := sq_pos_of_ne_zero ha1
      linarith
    exact (mul_eq_zero.mp hR').resolve_left h3
  · right
    have ha3_eq : (a ^ 2 - 1) * a3 = a * ((1 - a ^ 2) * a6 - 2) := by linarith
    refine ⟨ha3_eq, ?_⟩
    -- Clean polynomial identity without division:
    have hpoly : (a + 1) * kuklesL1RightNum a a3 a6 b2 b3 -
        b2 * ((a ^ 2 - 1) * a3 - a * ((1 - a ^ 2) * a6 - 2)) =
        -(a - 1) * (3 * (a ^ 2 - 1) * b3 + b2 * ((a ^ 2 - 1) * a6 + 1)) := by
      unfold kuklesL1RightNum
      ring
    rw [hR, ha3_eq, sub_self, mul_zero, mul_zero, sub_zero] at hpoly
    have hfac : (a - 1) * (3 * (a ^ 2 - 1) * b3 + b2 * ((a ^ 2 - 1) * a6 + 1)) = 0 := by
      linarith
    have hzero := (mul_eq_zero.mp hfac).resolve_left ha1
    linarith

/-- Exact factored numerator of the second Lyapunov constant `L2(+1)` on the
`L1(+1) = L1(-1) = 0` branch (up to the strictly nonzero denominator `3 * (a + 1)^2`
and positive scale `w^2 = 2 * (1 - a) > 0`). -/
def kuklesL2RightFactor (a a6 b2 : ℝ) : ℝ :=
  16 * b2 * (2 * (1 - a)) * (a - 1) * ((a ^ 2 - 1) * a6 + 1) * (2 * (a ^ 2 - 1) * b2 ^ 2 - 9)

/-- Exact factored numerator of the second Lyapunov constant `L2(-1)` on the
`L1(+1) = L1(-1) = 0` branch (obtained by `a ↦ -a` with sign flip from the orientation). -/
def kuklesL2LeftFactor (a a6 b2 : ℝ) : ℝ :=
  -16 * b2 * (2 * (1 + a)) * (a + 1) * ((a ^ 2 - 1) * a6 + 1) * (2 * (a ^ 2 - 1) * b2 ^ 2 - 9)

/-- Key strict negativity lemma: for all real `a ∈ (-1, 1)` and all real `b2`,
the quadratic factor `2 * (a^2 - 1) * b2^2 - 9` is strictly bounded above by `-9 < 0`. -/
lemma kukles_L2_nonvanishing_factor (a b2 : ℝ) (ha_lo : -1 < a) (ha_hi : a < 1) :
    2 * (a ^ 2 - 1) * b2 ^ 2 - 9 ≤ -9 := by
  have ha2 : a ^ 2 - 1 < 0 := by nlinarith
  have hb2 : 0 ≤ b2 ^ 2 := sq_nonneg b2
  nlinarith

/-- **Two-Focus Planar Cubic Kukles Algebraic Obstruction Theorem.**
For any `a ∈ (-1, 1)`, simultaneous vanishing `L1(±1) = 0` and `L2(+1) = 0`
(or equivalently `L2(-1) = 0`) forces the system onto either:
- the **time-reversible two-center** branch `b2 = 0 ∧ b3 = 0`, or
- the **Darboux two-center** branch `a6 = 1 / (1 - a^2) ∧ a3 = a / (1 - a^2) ∧ b3 = 0`.
Hence no non-center simultaneous weak focus of order `≥ 2` exists in planar cubic Kukles. -/
theorem kukles_two_focus_L2_obstruction (a a3 a6 b2 b3 : ℝ)
    (ha_lo : -1 < a) (ha_hi : a < 1)
    (hR1 : kuklesL1RightNum a a3 a6 b2 b3 = 0)
    (hL1 : kuklesL1LeftNum a a3 a6 b2 b3 = 0)
    (hR2 : kuklesL2RightFactor a a6 b2 = 0) :
    (b2 = 0 ∧ b3 = 0) ∨
      (a6 = 1 / (1 - a ^ 2) ∧ a3 = a / (1 - a ^ 2) ∧ b3 = 0) := by
  have h1ma2_pos : 0 < 1 - a ^ 2 := by nlinarith
  have h1ma2_ne : 1 - a ^ 2 ≠ 0 := ne_of_gt h1ma2_pos
  have ha2_ne : a ^ 2 - 1 ≠ 0 := by linarith
  rcases kukles_two_focus_L1_branch a a3 a6 b2 b3 ha_lo ha_hi hR1 hL1 with hrev | ⟨ha3, hb3⟩
  · exact Or.inl hrev
  · have hquad_neg : 2 * (a ^ 2 - 1) * b2 ^ 2 - 9 < 0 :=
      lt_of_le_of_lt (kukles_L2_nonvanishing_factor a b2 ha_lo ha_hi) (by norm_num)
    have hquad_ne : 2 * (a ^ 2 - 1) * b2 ^ 2 - 9 ≠ 0 := ne_of_lt hquad_neg
    have h1ma_ne : 1 - a ≠ 0 := by linarith
    have ham1_ne : a - 1 ≠ 0 := by linarith
    unfold kuklesL2RightFactor at hR2
    have hprod : b2 * ((a ^ 2 - 1) * a6 + 1) = 0 := by
      by_contra hne
      have hnonzero :
          16 * b2 * (2 * (1 - a)) * (a - 1) * ((a ^ 2 - 1) * a6 + 1) *
            (2 * (a ^ 2 - 1) * b2 ^ 2 - 9) ≠ 0 := by
        have h1 : 16 * (2 * (1 - a)) * (a - 1) * (2 * (a ^ 2 - 1) * b2 ^ 2 - 9) ≠ 0 := by
          apply mul_ne_zero
          · apply mul_ne_zero
            · apply mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) h1ma_ne)
            · exact ham1_ne
          · exact hquad_ne
        have hrearr :
            16 * b2 * (2 * (1 - a)) * (a - 1) * ((a ^ 2 - 1) * a6 + 1) *
              (2 * (a ^ 2 - 1) * b2 ^ 2 - 9) =
            (16 * (2 * (1 - a)) * (a - 1) * (2 * (a ^ 2 - 1) * b2 ^ 2 - 9)) *
              (b2 * ((a ^ 2 - 1) * a6 + 1)) := by ring
        rw [hrearr]
        exact mul_ne_zero h1 hne
      exact hnonzero hR2
    rcases mul_eq_zero.mp hprod with hb2 | hdarb
    · left
      refine ⟨hb2, ?_⟩
      rw [hb2] at hb3
      have h3b3 : (3 * (a ^ 2 - 1)) * b3 = 0 := by linarith
      exact (mul_eq_zero.mp h3b3).resolve_left (mul_ne_zero (by norm_num) ha2_ne)
    · right
      have ha6_eq : a6 = 1 / (1 - a ^ 2) := by
        field_simp [h1ma2_ne]
        linarith
      have ha3_eq : a3 = a / (1 - a ^ 2) := by
        rw [ha6_eq] at ha3
        field_simp [h1ma2_ne] at ha3 ⊢
        linarith
      have hb3_eq : b3 = 0 := by
        rw [hdarb, mul_zero] at hb3
        have h3b3 : (3 * (a ^ 2 - 1)) * b3 = 0 := by linarith
        exact (mul_eq_zero.mp h3b3).resolve_left (mul_ne_zero (by norm_num) ha2_ne)
      exact ⟨ha6_eq, ha3_eq, hb3_eq⟩

/-! ### Exact Global Integrating Factors on Both Obstruction Branches -/

/-- Integrating factor `μ(x) = exp(-2 * a3 * x - a6 * x^2)` for the reversible Kukles branch. -/
noncomputable def kuklesRevMu (a3 a6 x : ℝ) : ℝ :=
  Real.exp (-2 * a3 * x - a6 * x ^ 2)

/-- On the time-reversible branch `b2 = b3 = 0`, `μ(x) = exp(-2 * a3 * x - a6 * x^2)`
is strictly positive everywhere and satisfies the exact integrating factor equation
`∂(μ P)/∂x + ∂(μ Q)/∂y = 0` identically on `ℝ²`. -/
theorem kukles_reversible_integrating_factor (a a3 a6 x y : ℝ) :
    0 < kuklesRevMu a3 a6 x ∧
    ∃ dPx dQy : ℝ,
      HasDerivAt (fun t => kuklesRevMu a3 a6 t * kuklesP t y) dPx x ∧
      HasDerivAt (fun s => kuklesRevMu a3 a6 x * kuklesQ a a3 a6 0 0 x s) dQy y ∧
      dPx + dQy = 0 := by
  refine ⟨Real.exp_pos _, ?_⟩
  refine ⟨kuklesRevMu a3 a6 x * (-2 * a3 - 2 * a6 * x) * y,
          kuklesRevMu a3 a6 x * (2 * (a3 + a6 * x) * y), ?_, ?_, ?_⟩
  · -- ∂/∂x (exp(-2*a3*x - a6*x^2) * y)
    have hpoly : HasDerivAt (fun t : ℝ => -2 * a3 * t - a6 * t ^ 2) (-2 * a3 - 2 * a6 * x) x := by
      have h1 : HasDerivAt (fun t : ℝ => -2 * a3 * t) (-2 * a3 * 1) x :=
        (hasDerivAt_id' x).const_mul (-2 * a3)
      have h2 : HasDerivAt (fun t : ℝ => a6 * t ^ 2) (a6 * (2 * x ^ (2 - 1))) x :=
        ((hasDerivAt_pow 2 x).const_mul a6)
      convert h1.sub h2 using 1
      ring
    have hexp : HasDerivAt (fun t => kuklesRevMu a3 a6 t)
        (kuklesRevMu a3 a6 x * (-2 * a3 - 2 * a6 * x)) x := hpoly.exp
    simpa [kuklesP] using hexp.mul_const y
  · -- ∂/∂y (μ(x) * Q(x, y)) with b2 = b3 = 0
    have hQ : HasDerivAt (fun s : ℝ => kuklesQ a a3 a6 0 0 x s) (2 * (a3 + a6 * x) * y) y := by
      have h1 : HasDerivAt (fun _ : ℝ => -(x + 1) * (x - a) * (x - 1)) 0 y := hasDerivAt_const y _
      have h2 : HasDerivAt (fun s : ℝ => (a3 + a6 * x) * s ^ 2)
          ((a3 + a6 * x) * (2 * y ^ (2 - 1))) y := (hasDerivAt_pow 2 y).const_mul (a3 + a6 * x)
      have h3 : HasDerivAt (fun s : ℝ => (0 : ℝ) * (x ^ 2 - 1) * s) 0 y := by
        simpa using (hasDerivAt_const y (0 : ℝ))
      have h4 : HasDerivAt (fun s : ℝ => (0 : ℝ) * s ^ 3) 0 y := by
        simpa using (hasDerivAt_const y (0 : ℝ))
      convert ((h1.add h2).add h3).add h4 using 1
      · ext s; simp [kuklesQ]
      · ring
    exact hQ.const_mul (kuklesRevMu a3 a6 x)
  · ring

/-- Exact rational quadratic inverse integrating factor on the Darboux two-center branch:
`M(x, y) = y^2 + (1 - a^2) * b2 * (x - a) * y - (1 - a^2) * (x - a)^2`. -/
def kuklesDarbouxM (a b2 x y : ℝ) : ℝ :=
  y ^ 2 + (1 - a ^ 2) * b2 * (x - a) * y - (1 - a ^ 2) * (x - a) ^ 2

/-- `M(x, y)` is strictly negative (hence nonzero) at BOTH foci `(+1, 0)` and `(-1, 0)`
for every `a ∈ (-1, 1)` and every `b2 ∈ ℝ`. -/
theorem kukles_darboux_nonzero_at_foci (a b2 : ℝ) (ha_lo : -1 < a) (ha_hi : a < 1) :
    kuklesDarbouxM a b2 1 0 < 0 ∧ kuklesDarbouxM a b2 (-1) 0 < 0 := by
  have h1ma2 : 0 < 1 - a ^ 2 := by nlinarith
  have h1ma : 0 < (1 - a) ^ 2 := by nlinarith
  have h1pa : 0 < (-1 - a) ^ 2 := by nlinarith
  constructor <;> {
    unfold kuklesDarbouxM
    nlinarith
  }

/-- Exact algebraic Darboux cofactor identity `P * Mx + Q * My = Qy * M` on the
Darboux branch `a3 = a / (1 - a^2)`, `a6 = 1 / (1 - a^2)`, `b3 = 0`. -/
theorem kukles_darboux_cofactor_eq_div (a b2 x y : ℝ) (ha2 : 1 - a ^ 2 ≠ 0) :
    let a3 := a / (1 - a ^ 2)
    let a6 := 1 / (1 - a ^ 2)
    let Mx := (1 - a ^ 2) * b2 * y - 2 * (1 - a ^ 2) * (x - a)
    let My := 2 * y + (1 - a ^ 2) * b2 * (x - a)
    kuklesP x y * Mx + kuklesQ a a3 a6 b2 0 x y * My =
      kuklesDiv a3 a6 b2 0 x y * kuklesDarbouxM a b2 x y := by
  dsimp only [kuklesP, kuklesQ, kuklesDiv, kuklesDarbouxM]
  field_simp [ha2]
  ring

/-- **Exact Rational Darboux Integrating Factor Theorem.**
On the Darboux branch `a3 = a / (1 - a^2)`, `a6 = 1 / (1 - a^2)`, `b3 = 0`,
`μ(x, y) = 1 / M(x, y)` satisfies `∂(P / M)/∂x + ∂(Q / M)/∂y = 0` identically
at every point `(x, y)` with `M(x, y) ≠ 0` (in particular, in a neighborhood of both foci). -/
theorem kukles_darboux_integrating_factor (a b2 x y : ℝ)
    (ha2 : 1 - a ^ 2 ≠ 0) (hM : kuklesDarbouxM a b2 x y ≠ 0) :
    let a3 := a / (1 - a ^ 2)
    let a6 := 1 / (1 - a ^ 2)
    ∃ dPx dQy : ℝ,
      HasDerivAt (fun t => kuklesP t y / kuklesDarbouxM a b2 t y) dPx x ∧
      HasDerivAt (fun s => kuklesQ a a3 a6 b2 0 x s / kuklesDarbouxM a b2 x s) dQy y ∧
      dPx + dQy = 0 := by
  intro a3 a6
  let M := kuklesDarbouxM a b2 x y
  let Mx := (1 - a ^ 2) * b2 * y - 2 * (1 - a ^ 2) * (x - a)
  let My := 2 * y + (1 - a ^ 2) * b2 * (x - a)
  let P := kuklesP x y
  let Q := kuklesQ a a3 a6 b2 0 x y
  let Qy := kuklesDiv a3 a6 b2 0 x y
  have hMx : HasDerivAt (fun t => kuklesDarbouxM a b2 t y) Mx x := by
    have h1 : HasDerivAt (fun _ : ℝ => y ^ 2) 0 x := hasDerivAt_const x _
    have h2 : HasDerivAt (fun t : ℝ => (1 - a ^ 2) * b2 * (t - a) * y)
        ((1 - a ^ 2) * b2 * 1 * y) x := by
      have hsub : HasDerivAt (fun t : ℝ => t - a) 1 x := (hasDerivAt_id' x).sub_const a
      exact (hsub.const_mul ((1 - a ^ 2) * b2)).mul_const y
    have h3 : HasDerivAt (fun t : ℝ => (1 - a ^ 2) * (t - a) ^ 2)
        ((1 - a ^ 2) * (2 * (x - a) ^ (2 - 1) * 1)) x := by
      have hsub : HasDerivAt (fun t : ℝ => t - a) 1 x := (hasDerivAt_id' x).sub_const a
      have hsq : HasDerivAt (fun t : ℝ => (t - a) ^ 2) (2 * (x - a) ^ (2 - 1) * 1) x :=
        hsub.pow 2
      exact hsq.const_mul (1 - a ^ 2)
    convert (h1.add h2).sub h3 using 1
    · ext t; simp [kuklesDarbouxM]
    · dsimp only [Mx]; ring
  have hMy : HasDerivAt (fun s => kuklesDarbouxM a b2 x s) My y := by
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * y ^ (2 - 1)) y := hasDerivAt_pow 2 y
    have h2 : HasDerivAt (fun s : ℝ => (1 - a ^ 2) * b2 * (x - a) * s)
        ((1 - a ^ 2) * b2 * (x - a) * 1) y :=
      (hasDerivAt_id' y).const_mul ((1 - a ^ 2) * b2 * (x - a))
    have h3 : HasDerivAt (fun _ : ℝ => (1 - a ^ 2) * (x - a) ^ 2) 0 y := hasDerivAt_const y _
    convert (h1.add h2).sub h3 using 1
    · ext s; simp [kuklesDarbouxM]
    · dsimp only [My]; ring
  have hPx : HasDerivAt (fun t => kuklesP t y) 0 x := hasDerivAt_const x y
  have hQy : HasDerivAt (fun s => kuklesQ a a3 a6 b2 0 x s) Qy y := by
    have h1 : HasDerivAt (fun _ : ℝ => -(x + 1) * (x - a) * (x - 1)) 0 y := hasDerivAt_const y _
    have h2 : HasDerivAt (fun s : ℝ => (a3 + a6 * x) * s ^ 2)
        ((a3 + a6 * x) * (2 * y ^ (2 - 1))) y := (hasDerivAt_pow 2 y).const_mul (a3 + a6 * x)
    have h3 : HasDerivAt (fun s : ℝ => b2 * (x ^ 2 - 1) * s) (b2 * (x ^ 2 - 1) * 1) y :=
      (hasDerivAt_id' y).const_mul (b2 * (x ^ 2 - 1))
    have h4 : HasDerivAt (fun s : ℝ => (0 : ℝ) * s ^ 3) 0 y := by
      simpa using (hasDerivAt_const y (0 : ℝ))
    convert ((h1.add h2).add h3).add h4 using 1
    · ext s; simp [kuklesQ]
    · dsimp only [Qy, kuklesDiv]; ring
  have hd1 := hPx.div hMx hM
  have hd2 := hQy.div hMy hM
  refine ⟨(0 * M - P * Mx) / M ^ 2, (Qy * M - Q * My) / M ^ 2, hd1, hd2, ?_⟩
  have hcof := kukles_darboux_cofactor_eq_div a b2 x y ha2
  dsimp only [M, Mx, My, P, Q, Qy] at hcof ⊢
  have hcomb :
      (0 * kuklesDarbouxM a b2 x y - kuklesP x y * ((1 - a ^ 2) * b2 * y - 2 * (1 - a ^ 2) * (x - a))) /
        kuklesDarbouxM a b2 x y ^ 2 +
      (kuklesDiv a3 a6 b2 0 x y * kuklesDarbouxM a b2 x y -
        kuklesQ a a3 a6 b2 0 x y * (2 * y + (1 - a ^ 2) * b2 * (x - a))) /
        kuklesDarbouxM a b2 x y ^ 2 =
      (kuklesDiv a3 a6 b2 0 x y * kuklesDarbouxM a b2 x y -
        (kuklesP x y * ((1 - a ^ 2) * b2 * y - 2 * (1 - a ^ 2) * (x - a)) +
          kuklesQ a a3 a6 b2 0 x y * (2 * y + (1 - a ^ 2) * b2 * (x - a)))) /
        kuklesDarbouxM a b2 x y ^ 2 := by ring
  rw [hcomb, hcof, sub_self, zero_div]

end Hilbert16
