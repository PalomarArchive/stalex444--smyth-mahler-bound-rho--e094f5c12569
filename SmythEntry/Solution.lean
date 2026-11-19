module

public import Smyth.Field
public import Smyth.Main
public import Smyth.Siegel

@[expose] public section

open Polynomial

namespace SmythEntry

/-- In all degrees the nonreciprocal Mahler measure is bounded below by the plastic number.
A nonzero constant coefficient excludes monomial factors that would give spurious examples.
Both signs in the test against coefficient reversal matter. -/
theorem nonreciprocal_mahler_bound (p : ℤ[X]) (h0 : p.coeff 0 ≠ 0)
    (hpos : p.reverse ≠ p) (hneg : p.reverse ≠ -p) (ρ : ℝ) (hr : 1 < ρ)
    (hc : ρ ^ 3 = ρ + 1) : ρ ≤ (p.map (Int.castRingHom ℂ)).mahlerMeasure :=
  Smyth.nonreciprocal_mahler_bound p h0 hpos hneg ρ hr hc

/-- The cubic belongs to the nonreciprocal class and attains the sharp bound. -/
theorem plastic_cubic_attains (ρ : ℝ) (hr : 1 < ρ) (hc : ρ ^ 3 = ρ + 1) :
    let p : ℤ[X] := X ^ 3 - X - 1
    p.coeff 0 ≠ 0 ∧ p.reverse ≠ p ∧ p.reverse ≠ -p ∧
      (p.map (Int.castRingHom ℂ)).mahlerMeasure = ρ := by
  let p : ℤ[X] := X ^ 3 - X - 1
  have hd : p.natDegree = 3 := by dsimp [p]; compute_degree!
  have h0 : p.coeff 0 = -1 := by simp [p, coeff_X_pow, coeff_one, coeff_X]
  have h1 : p.coeff 1 = -1 := by simp [p, coeff_X_pow, coeff_one, coeff_X]
  have h2 : p.coeff 2 = 0 := by simp [p, coeff_X_pow, coeff_one, coeff_X]
  have hr1 : p.reverse.coeff 1 = 0 := by
    rw [coeff_reverse, hd, revAt_le (by decide : 1 ≤ 3)]
    exact h2
  refine ⟨by change p.coeff 0 ≠ 0; omega, ?_, ?_, ?_⟩
  · intro he
    have e : p.reverse.coeff 1 = p.coeff 1 := congrArg (fun f : ℤ[X] => f.coeff 1) he
    omega
  · intro he
    have e : p.reverse.coeff 1 = -p.coeff 1 := by rw [he, coeff_neg]
    omega
  · exact Smyth.Field.cubic_measure.trans (RulerSelection.Emb.rhoR_unique ρ hc hr).symm

local notation "K₃" => AdjoinRoot (X ^ 3 - X - 1 : ℚ[X])
local notation "K" => AdjoinRoot (Polynomial.map (algebraMap ℚ K₃) (X ^ 4 - X - 1 : ℚ[X]))

/-- Removing 0 and ±1, the least Mahler measure of an algebraic integer in K is ρ.
Each element is measured using its own minimal polynomial over ℤ. -/
theorem compositum_minimum (r : ℝ) (hr : r ^ 3 = r + 1) (h1 : 1 < r) :
    IsLeast {m : ℝ | ∃ x : K, IsIntegral ℤ x ∧ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 ∧
      ((minpoly ℤ x).map (Int.castRingHom ℂ)).mahlerMeasure = m} r := by
  have heq := RulerSelection.Emb.rhoR_unique r hr h1
  subst r
  obtain ⟨⟨a, ha0, ha1, ham, hamahler⟩, hmin⟩ := Smyth.Field.isLeast
  constructor
  · exact ⟨a.val, a.property,
      fun h => ha0 (Subtype.ext h), fun h => ha1 (Subtype.ext h),
      fun h => ham (Subtype.ext h), hamahler⟩
  · rintro m ⟨x, hx, h0, h1, hm, hM⟩
    let a : NumberField.RingOfIntegers HermiteCompositum.Instance.L := ⟨x, hx⟩
    exact hmin ⟨a, fun h => h0 (congrArg Subtype.val h),
      fun h => h1 (congrArg Subtype.val h), fun h => hm (congrArg Subtype.val h), hM⟩

/-- Siegel's theorem. The plastic cubic has a real root which is the least Pisot number. -/
theorem plastic_is_least_pisot :
    ∃ ρ : ℝ, ρ ^ 3 = ρ + 1 ∧
      IsLeast {θ : ℝ | 1 < θ ∧ IsIntegral ℤ θ ∧
        ∀ z ∈ (minpoly ℚ θ).aroots ℂ, z ≠ (θ : ℂ) → ‖z‖ < 1} ρ :=
  ⟨RulerSelection.Emb.rhoR, RulerSelection.Emb.rhoR_eq,
    Smyth.Siegel.isLeast _ RulerSelection.Emb.rhoR_gt_one RulerSelection.Emb.rhoR_eq⟩

end SmythEntry
