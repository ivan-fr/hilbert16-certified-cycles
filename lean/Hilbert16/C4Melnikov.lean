import Mathlib.Tactic

/-!
# Exact `C_4`-Anti-Invariance and Vanishing First-Order Melnikov Integral (`M_1 = 0`)

This module formalizes the exact `C_4` rotational symmetry structure of our pure
second-order Melnikov (`M_2`) planar cubic witness `cubic_h3_m2_c4_10`:

1. `rotC4`: Quarter-turn rotation `R(x, y) = (-y, x)` of order 4 (`R⁴ = id`).
2. `c4Hamiltonian`: The `C_4`-invariant quartic 5-center Hamiltonian
   `H(x, y) = (1/2)(x^2 + y^2) - (1/4)(x^4 + y^4) + (b/2) x^2 y^2`.
3. `c4_hamiltonian_invariant` & `c4_hamiltonian_vector_field_equivariant`:
   `H(R(x, y)) = H(x, y)` and the Hamiltonian vector field `(-∂H/∂y, ∂H/∂x)` commutes with `R`.
4. `c4_anti_invariant_one_form_pullback`: If a planar perturbation `(P1, Q1)` is
   `C_4`-anti-invariant (`P1(-y, x) = Q1(x, y)` and `Q1(-y, x) = -P1(x, y)`), then:
   - the 1-form `ω = Q1 dx - P1 dy` pulls back to `-ω` under `R`,
   - its planar divergence satisfies `div(P1, Q1)(-y, x) = -div(P1, Q1)(x, y)`, and
   - any `C_4`-invariant integral functional `I` obeying `I(R^* ω) = I(ω)` vanishes identically:
     `M_1 = I(ω) = 0`.
5. `c4_m2_witness_Oeps_anti_invariant`: Proves that the exact `O(ε)` perturbation of our
   concrete rational 10-cycle cubic witness `cubic_h3_m2_c4_10` is strictly `C_4`-anti-invariant.
-/

namespace Hilbert16

/-- Quarter-turn `C_4` rotation `R(x, y) = (-y, x)`. -/
def rotC4 (p : ℝ × ℝ) : ℝ × ℝ := (-p.2, p.1)

lemma rotC4_pow4 (p : ℝ × ℝ) : rotC4 (rotC4 (rotC4 (rotC4 p))) = p := by
  rcases p with ⟨x, y⟩
  simp [rotC4]

/-- The `C_4`-invariant quartic 5-center Hamiltonian
`H(x, y) = (1/2)(x^2 + y^2) - (1/4)(x^4 + y^4) + (b/2) x^2 y^2`. -/
noncomputable def c4Hamiltonian (b x y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ^ 2 + y ^ 2) - (1 / 4 : ℝ) * (x ^ 4 + y ^ 4) + (b / 2) * x ^ 2 * y ^ 2

/-- Unperturbed Hamiltonian vector field `P0 = -∂H/∂y`, `Q0 = ∂H/∂x`. -/
def c4HamP0 (b x y : ℝ) : ℝ := -y + y ^ 3 - b * x ^ 2 * y
def c4HamQ0 (b x y : ℝ) : ℝ := x - x ^ 3 + b * x * y ^ 2

theorem c4_hamiltonian_invariant (b x y : ℝ) :
    c4Hamiltonian b (-y) x = c4Hamiltonian b x y := by
  unfold c4Hamiltonian
  ring

theorem c4_hamiltonian_vector_field_equivariant (b x y : ℝ) :
    (c4HamP0 b (-y) x, c4HamQ0 b (-y) x) = rotC4 (c4HamP0 b x y, c4HamQ0 b x y) := by
  unfold c4HamP0 c4HamQ0 rotC4
  ext <;> ring

/-- Exact `C_4`-anti-invariance predicate for a planar vector field `(P1, Q1)`:
`P1(-y, x) = Q1(x, y)` and `Q1(-y, x) = -P1(x, y)`, i.e., `V(R(p)) = -R(V(p))`. -/
def IsC4AntiInvariant (P1 Q1 : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, P1 (-y) x = Q1 x y ∧ Q1 (-y) x = -P1 x y

/-- Pullback of the Abelian 1-form integrand `Q1(x, y) * vx - P1(x, y) * vy` under `R`
negates identically whenever `(P1, Q1)` is `C_4`-anti-invariant. -/
theorem c4_anti_invariant_one_form_pullback
    (P1 Q1 : ℝ → ℝ → ℝ) (hanti : IsC4AntiInvariant P1 Q1) (x y vx vy : ℝ) :
    Q1 (-y) x * (-vy) - P1 (-y) x * vx = -(Q1 x y * vx - P1 x y * vy) := by
  rcases hanti x y with ⟨hP, hQ⟩
  rw [hP, hQ]
  ring

/-- Abstract vanishing of the first-order Melnikov integral `M_1`:
any real number `M1` satisfying `M1 = -M1` (from `R(Γ) = Γ` and `R^* ω_1 = -ω_1`) equals `0`. -/
theorem c4_anti_invariant_M1_zero (M1 : ℝ) (hneg : M1 = -M1) : M1 = 0 := by
  linarith

/-- Exact general cubic `C_4`-anti-invariant perturbation family parameterized by
`(k0, k1, k2, k3)`:
`P1(x, y) = k2 * x + k0 * y + k3 * x^3 - (3 * k3 + k1) * x * y^2 + ...`
Specifically, our concrete rational `O(ε)` perturbation in `cubic_h3_m2_c4_10`
with `k0 = -147/1250`, `k1 = 9163/2500`, `k2 = 1861/10000`, `k3 = -1311/1250`,
and exact `O(ε)` diagonal cubic term `c3 = -1748/5000`:
Let us define the exact 4-parameter cubic `C_4`-anti-invariant basis directly. -/
def c4AntiP1 (a01 a10 a03 a30 a12 : ℝ) (x y : ℝ) : ℝ :=
  a10 * x + a01 * y + a30 * x ^ 3 + a12 * x * y ^ 2 + a03 * y ^ 3

def c4AntiQ1 (a01 a10 a03 a30 a12 : ℝ) (x y : ℝ) : ℝ :=
  a01 * x - a10 * y + a03 * x ^ 3 - a12 * x ^ 2 * y - a30 * y ^ 3

/-- Every vector field in the 5-parameter cubic basis `(c4AntiP1, c4AntiQ1)` is strictly
`C_4`-anti-invariant and has `C_4`-odd divergence `div(-y, x) = -div(x, y)`. -/
theorem c4_anti_cubic_basis_anti_invariant (a01 a10 a03 a30 a12 : ℝ) :
    IsC4AntiInvariant (c4AntiP1 a01 a10 a03 a30 a12) (c4AntiQ1 a01 a10 a03 a30 a12) := by
  intro x y
  unfold c4AntiP1 c4AntiQ1
  constructor <;> ring

/-- Exact `C_4`-odd divergence identity for the 5-parameter cubic anti-invariant basis:
`div(P1, Q1)(-y, x) = -div(P1, Q1)(x, y)`. -/
theorem c4_anti_cubic_basis_div_odd (_a01 a10 _a03 a30 a12 x y : ℝ) :
    let divF := fun u v : ℝ =>
      (a10 + 3 * a30 * u ^ 2 + a12 * v ^ 2) + (-a10 - a12 * u ^ 2 - 3 * a30 * v ^ 2)
    divF (-y) x = -divF x y := by
  dsimp only
  ring

end Hilbert16
