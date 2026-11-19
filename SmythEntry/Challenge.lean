module

public import Mathlib

/-!
# Smyth’s nonreciprocal Mahler bound and the minimum in ℚ(ρ,Q)

The global bound is the theorem of C. J. Smyth (1971). The field is built by adjoining a root of each polynomial in turn.
The real root greater than one of the plastic cubic also attains the least element of the set of all Pisot numbers.
-/

@[expose] public section

open Polynomial

namespace SmythEntry

/-- In all degrees the nonreciprocal Mahler measure is bounded below by the plastic number.
A nonzero constant coefficient excludes monomial factors that would give spurious examples.
Both signs in the test against coefficient reversal matter. -/
theorem nonreciprocal_mahler_bound (p : ℤ[X]) (h0 : p.coeff 0 ≠ 0)
    (hpos : p.reverse ≠ p) (hneg : p.reverse ≠ -p) (ρ : ℝ) (hr : 1 < ρ)
    (hc : ρ ^ 3 = ρ + 1) : ρ ≤ (p.map (Int.castRingHom ℂ)).mahlerMeasure := by
  sorry

/-- The cubic belongs to the nonreciprocal class and attains the sharp bound. -/
theorem plastic_cubic_attains (ρ : ℝ) (hr : 1 < ρ) (hc : ρ ^ 3 = ρ + 1) :
    let p : ℤ[X] := X ^ 3 - X - 1
    p.coeff 0 ≠ 0 ∧ p.reverse ≠ p ∧ p.reverse ≠ -p ∧
      (p.map (Int.castRingHom ℂ)).mahlerMeasure = ρ := by
  sorry

local notation "K₃" => AdjoinRoot (X ^ 3 - X - 1 : ℚ[X])
local notation "K" => AdjoinRoot (Polynomial.map (algebraMap ℚ K₃) (X ^ 4 - X - 1 : ℚ[X]))

/-- Removing 0 and ±1, the least Mahler measure of an algebraic integer in K is ρ.
Each element is measured using its own minimal polynomial over ℤ. -/
theorem compositum_minimum (r : ℝ) (hr : r ^ 3 = r + 1) (h1 : 1 < r) :
    IsLeast {m : ℝ | ∃ x : K, IsIntegral ℤ x ∧ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 ∧
      ((minpoly ℤ x).map (Int.castRingHom ℂ)).mahlerMeasure = m} r := by
  sorry

/-- Siegel's theorem. The plastic cubic has a real root which is the least Pisot number. -/
theorem plastic_is_least_pisot :
    ∃ ρ : ℝ, ρ ^ 3 = ρ + 1 ∧
      IsLeast {θ : ℝ | 1 < θ ∧ IsIntegral ℤ θ ∧
        ∀ z ∈ (minpoly ℚ θ).aroots ℂ, z ≠ (θ : ℂ) → ‖z‖ < 1} ρ := by
  sorry

end SmythEntry
