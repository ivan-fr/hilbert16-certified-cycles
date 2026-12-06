import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic

/-!
# Exact Non-Hamiltonian Reversible Centers and Degree Equivalence for Lienard Systems

This module formalizes the exact algebraic and differential-calculus mechanisms behind our
explicit finite-amplitude classical and generalized Lienard limit-cycle constructions:

1. `gen_lienard_normal_form_equiv`: Proves that the perturbed non-Hamiltonian reversible
   vector field `x' = y`, `y' = -g(x) * (1 - α * y) + ε * b(x) * y` coincides identically
   with the standard generalized Lienard system `x' = y`, `y' = -g(x) - f(x) * y` where
   `f(x) = -(α * g(x) + ε * b(x))`, with polynomial degree bound
   `natDegree f ≤ max (natDegree g) (natDegree b)`.
2. `gen_lienard_reversible_integrating_factor`: Proves that for `ε = 0`, the exact
   integrating factor `μ(y) = (1 - α * y)⁻¹` satisfies `div(μ P, μ Q) = 0` on
   `{1 - α * y ≠ 0}`.
3. `gen_lienard_reversible_first_integral`: Proves that for any antiderivative `G` of `g`
   (`G' = g`) and `α ≠ 0`, the exact global first integral
   `H(x, y) = G(x) - y / α - (1 / α^2) * log(1 - α * y)`
   has zero orbital derivative along every trajectory of `x' = y`, `y' = -g(x) * (1 - α * y)`
   in the open half-plane `{1 - α * y > 0}`.
4. `classical_lienard_reversible_symmetry`: Proves that for any even polynomial `F_even`,
   the classical Lienard system `x' = y - F_even(x)`, `y' = -x` is time-reversible under
   the reflection `(x, y, t) ↦ (-x, y, -t)`.
-/

namespace Hilbert16

open Polynomial

/-- Exact equivalence between the non-Hamiltonian reversible perturbation form
`y' = -g(x) * (1 - α * y) + ε * b(x) * y` and the standard generalized Lienard form
`y' = -g(x) - f(x) * y` with `f = -(C α * g + C ε * b)`. -/
theorem gen_lienard_normal_form_equiv (g b : Polynomial ℝ) (α ε : ℝ) :
    let f : Polynomial ℝ := -(C α * g + C ε * b)
    (∀ x y : ℝ, -g.eval x * (1 - α * y) + ε * b.eval x * y = -g.eval x - f.eval x * y) ∧
    f.natDegree ≤ max g.natDegree b.natDegree := by
  intro f
  constructor
  · intro x y
    simp only [f, eval_neg, eval_add, eval_mul, eval_C]
    ring
  · have hneg : f.natDegree = (C α * g + C ε * b).natDegree := natDegree_neg _
    rw [hneg]
    refine le_trans (natDegree_add_le _ _) ?_
    exact max_le_max (natDegree_C_mul_le α g) (natDegree_C_mul_le ε b)

/-- Exact integrating factor `μ(y) = (1 - α * y)⁻¹` for the unperturbed non-Hamiltonian
reversible generalized Lienard system `x' = y`, `y' = -g(x) * (1 - α * y)`. -/
theorem gen_lienard_reversible_integrating_factor (g : ℝ → ℝ) (α x y : ℝ)
    (hdom : 1 - α * y ≠ 0) :
    ∃ dPx dQy : ℝ,
      HasDerivAt (fun _t : ℝ => y / (1 - α * y)) dPx x ∧
      HasDerivAt (fun s : ℝ => (-g x * (1 - α * s)) / (1 - α * s)) dQy y ∧
      dPx + dQy = 0 := by
  refine ⟨0, 0, hasDerivAt_const x _, ?_, by ring⟩
  have heq : (fun s : ℝ => (-g x * (1 - α * s)) / (1 - α * s)) =ᶠ[nhds y] (fun _ => -g x) := by
    have hopen : IsOpen {s : ℝ | 1 - α * s ≠ 0} :=
      isOpen_ne.preimage (continuous_const.sub (continuous_const.mul continuous_id))
    filter_upwards [hopen.mem_nhds hdom] with s hs
    exact mul_div_cancel_right₀ (-g x) hs
  exact (hasDerivAt_const y (-g x)).congr_of_eventuallyEq heq

/-- Exact non-Hamiltonian first integral
`H(x, y) = G(x) - y / α - (1 / α^2) * log(1 - α * y)`
for `x' = y`, `y' = -g(x) * (1 - α * y)` on `{1 - α * y > 0}`. -/
noncomputable def reversibleLienardH (G : ℝ → ℝ) (α x y : ℝ) : ℝ :=
  G x - y / α - (1 / α ^ 2) * Real.log (1 - α * y)

/-- Along any differentiable trajectory `(x(t), y(t))` of `x' = y`, `y' = -g(x) * (1 - α * y)`
in `{1 - α * y > 0}`, the exact non-Hamiltonian first integral `H(x(t), y(t))` has zero
time derivative identically. -/
theorem gen_lienard_reversible_first_integral
    (g G x y : ℝ → ℝ) (α t : ℝ)
    (hα : α ≠ 0)
    (hG : HasDerivAt G (g (x t)) (x t))
    (hx : HasDerivAt x (y t) t)
    (hy : HasDerivAt y (-g (x t) * (1 - α * y t)) t)
    (hdom : 1 - α * y t ≠ 0) :
    HasDerivAt (fun s => reversibleLienardH G α (x s) (y s)) 0 t := by
  have h1 : HasDerivAt (fun s => G (x s)) (g (x t) * y t) t := hG.comp t hx
  have h2 : HasDerivAt (fun s => y s / α) ((-g (x t) * (1 - α * y t)) / α) t := hy.div_const α
  have harg : HasDerivAt (fun s => 1 - α * y s) (0 - α * (-g (x t) * (1 - α * y t))) t :=
    (hasDerivAt_const t (1 : ℝ)).sub (hy.const_mul α)
  have hlog : HasDerivAt (fun s => Real.log (1 - α * y s))
      ((0 - α * (-g (x t) * (1 - α * y t))) / (1 - α * y t)) t :=
    harg.log hdom
  have h3 : HasDerivAt (fun s => (1 / α ^ 2) * Real.log (1 - α * y s))
      ((1 / α ^ 2) * ((0 - α * (-g (x t) * (1 - α * y t))) / (1 - α * y t))) t :=
    hlog.const_mul (1 / α ^ 2)
  have hcomb : HasDerivAt (fun s => reversibleLienardH G α (x s) (y s))
      (g (x t) * y t - (-g (x t) * (1 - α * y t)) / α -
        (1 / α ^ 2) * ((0 - α * (-g (x t) * (1 - α * y t))) / (1 - α * y t))) t :=
    (h1.sub h2).sub h3
  convert hcomb using 1
  have hfrac : (0 - α * (-g (x t) * (1 - α * y t))) / (1 - α * y t) = α * g (x t) := by
    have hnum : 0 - α * (-g (x t) * (1 - α * y t)) = (α * g (x t)) * (1 - α * y t) := by ring
    rw [hnum, mul_div_cancel_right₀ _ hdom]
  rw [hfrac]
  field_simp [hα]
  ring

/-- Time-reversibility of the unperturbed classical Lienard system
`x' = y - F_even(x)`, `y' = -x` for any even polynomial `F_even(-x) = F_even(x)`:
if `(x(t), y(t))` is a solution, then `(-x(-t), y(-t))` is also a solution. -/
theorem classical_lienard_reversible_symmetry
    (Feven x y : ℝ → ℝ) (t : ℝ)
    (heven : ∀ u, Feven (-u) = Feven u)
    (hx : HasDerivAt x (y (-t) - Feven (x (-t))) (-t))
    (hy : HasDerivAt y (-(x (-t))) (-t)) :
    HasDerivAt (fun s => -x (-s)) (y (-t) - Feven (-x (-t))) t ∧
    HasDerivAt (fun s => y (-s)) (-(-x (-t))) t := by
  have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id' t).neg
  have hxc : HasDerivAt (fun s => x (-s)) ((y (-t) - Feven (x (-t))) * (-1)) t :=
    hx.comp t hneg
  have hyc : HasDerivAt (fun s => y (-s)) ((-(x (-t))) * (-1)) t :=
    hy.comp t hneg
  constructor
  · convert hxc.neg using 1
    rw [heven]
    ring
  · convert hyc using 1
    ring

/-- **Darboux Invariant Line Theorem.**
For any restoring polynomial `g` and `α ≠ 0`, the horizontal line `y = 1 / α` is an exact
invariant line of the unperturbed non-Hamiltonian reversible center
`x' = y`, `y' = -g(x) * (1 - α * y)`: on `y = 1 / α`, the vertical velocity vanishes identically. -/
theorem gen_lienard_darboux_invariant_line (g : ℝ → ℝ) (α x : ℝ) (hα : α ≠ 0) :
    -g x * (1 - α * (1 / α)) = 0 := by
  rw [mul_one_div_cancel hα, sub_self, mul_zero]

/-- **Odd-`g` Time-Reversibility of the Darboux Center.**
When `g(-x) = -g(x)` is odd (e.g., `g(x) = x * (x^2 - 1)`), the unperturbed Darboux-reversible
system `x' = y`, `y' = -g(x) * (1 - α * y)` is strictly time-reversible under
`(x, y, t) ↦ (-x, y, -t)`, pairing every left-well orbit with a congruent right-well orbit. -/
theorem gen_lienard_odd_g_time_reversible
    (g x y : ℝ → ℝ) (α t : ℝ)
    (hodd : ∀ u, g (-u) = -g u)
    (hx : HasDerivAt x (y (-t)) (-t))
    (hy : HasDerivAt y (-g (x (-t)) * (1 - α * y (-t))) (-t)) :
    HasDerivAt (fun s => -x (-s)) (y (-t)) t ∧
    HasDerivAt (fun s => y (-s)) (-g (-x (-t)) * (1 - α * y (-t))) t := by
  have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id' t).neg
  have hxc : HasDerivAt (fun s => x (-s)) (y (-t) * (-1)) t := hx.comp t hneg
  have hyc : HasDerivAt (fun s => y (-s)) ((-g (x (-t)) * (1 - α * y (-t))) * (-1)) t :=
    hy.comp t hneg
  constructor
  · convert hxc.neg using 1
    ring
  · convert hyc using 1
    rw [hodd]
    ring

end Hilbert16
