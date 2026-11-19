module

public import Smyth.Main
public import HeightT2.Instance.Generators
public import PdtMahlerWindow

/-!
# The least nontrivial Mahler measure in ℚ(ρ,Q)

Here the measure of an algebraic integer is that of its own minimal polynomial over ℤ.
The minimum over the full ring of integers, with 0 and ±1 removed, is attained by ρ.
The proof uses the subfield lattice and the degree-specific minima and hence is independent
of the universal nonreciprocal inequality.

The constituent results are recorded in Palomar entries PALOMAR-2026-08-31-000004
(degree minima), PALOMAR-2026-10-21-000012 (subfields and circle-freeness), and
PALOMAR-2026-11-17-000004 (integral generators).
-/

@[expose] public section

open NumberField Polynomial IntermediateField
open HermiteCompositum.Instance HermiteCompositum.Assembly
open RulerSelection.Emb RulerSelection.LaneC

namespace Smyth.Field

noncomputable section

/-- The ordinary multiplicative Mahler measure of the minimal polynomial, independent of
the multiplicity with which each conjugate occurs among embeddings of the ambient field. -/
def measure (x : 𝓞 L) : ℝ := ((minpoly ℤ (x : L)).map (Int.castRingHom ℂ)).mahlerMeasure

theorem cubic_measure :
    (((X ^ 3 - X - 1 : ℤ[X]).map (Int.castRingHom ℂ)).mahlerMeasure) = rhoR := by
  rw [← PDT.Mahler.zq3_fam]
  exact rhoR_unique _ PDT.Mahler.mahler_cubic_rho.1 PDT.Mahler.mahler_cubic_rho.2

theorem rho_attains : measure ρ' = rhoR := by
  have hi := RingOfIntegers.isIntegral_coe ρ'
  change IsIntegral ℤ ρ at hi
  have hm : minpoly ℤ ρ = (X ^ 3 - X - 1 : ℤ[X]) := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi, minpoly_ρ]
    simp [HermiteCompositum.Port014.fρ]
  change ((minpoly ℤ ρ).map (Int.castRingHom ℂ)).mahlerMeasure = rhoR
  rw [hm, cubic_measure]

private theorem one_lt_measure (x : 𝓞 L) (hx : x ≠ 0) (h1 : x ≠ 1) (hm1 : x ≠ -1) :
    1 < measure x := by
  let p := minpoly ℤ (x : L)
  let σ := φL (0, 0)
  have hp : p.Monic := minpoly.monic (RingOfIntegers.isIntegral_coe x)
  apply lt_of_le_of_ne (one_le_mahlerMeasure_of_ne_zero hp.ne_zero)
  intro he
  have hx0 : (x : L) ≠ 0 := fun h => hx (Subtype.ext h)
  have hz0 : σ (x : L) ≠ 0 := (map_ne_zero σ).2 hx0
  have hz : σ (x : L) ∈ p.aroots ℂ := by
    rw [aroots_def, mem_roots ((hp.map _).ne_zero), IsRoot.def, eval_map_algebraMap]
    let σ' : L →ₐ[ℤ] ℂ := σ.toIntAlgHom
    change (aeval (σ' (x : L))) p = 0
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  obtain ⟨n, hn, hpow⟩ := pow_eq_one_of_mahlerMeasure_eq_one he.symm hz0 hz
  rcases circle_free_L _ σ (Complex.norm_eq_one_of_pow_eq_one hpow hn.ne') with h | h
  · exact h1 (Subtype.ext h)
  · exact hm1 (Subtype.ext h)

private theorem quartic_floor_ge :
    rhoR ≤ ((PDT.Mahler.zq4 (0, 0, -1, -1)).map (Int.castRingHom ℂ)).mahlerMeasure := by
  set t := ((PDT.Mahler.zq4 (0, 0, -1, -1)).map (Int.castRingHom ℂ)).mahlerMeasure
  obtain ⟨ht, ht1⟩ := PDT.Mahler.mahler_fam_pisot
  change t ^ 4 = t ^ 3 + 1 at ht
  change 1 < t at ht1
  by_contra! h
  have ht4 : t ≤ 4 / 3 := by linarith [rhoR_hi]
  have h3 := pow_le_pow_left₀ (by linarith : 0 ≤ t) ht4 3
  have hprod := mul_le_mul h3 (show t - 1 ≤ 1 / 3 by linarith) (by linarith : 0 ≤ t - 1)
    (by norm_num : (0 : ℝ) ≤ (4 / 3) ^ 3)
  nlinarith

/-- The degree-one case: integrality forces the element to be a rational integer. -/
private theorem degree_one (x : 𝓞 L) (hx : x ≠ 0) (h1 : x ≠ 1) (hm1 : x ≠ -1)
    (hd : (minpoly ℤ (x : L)).natDegree = 1) : rhoR ≤ measure x := by
  obtain ⟨a, ha⟩ := minpoly.natDegree_eq_one_iff.mp hd
  have h01 : a ≠ 0 := by
    rintro rfl; apply hx; apply Subtype.ext; change (x : L) = 0
    simpa only [map_zero] using ha.symm
  have h11 : a ≠ 1 := by
    rintro rfl; apply h1; apply Subtype.ext; change (x : L) = 1
    simpa only [map_one] using ha.symm
  have hm11 : a ≠ -1 := by
    rintro rfl; apply hm1; apply Subtype.ext; change (x : L) = -1
    simpa only [map_neg, map_one] using ha.symm
  have habs : (2 : ℤ) ≤ |a| := by
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  have haR : (2 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast habs
  unfold measure
  rw [← ha, minpoly.eq_X_sub_C_of_algebraMap_inj a (algebraMap ℤ L).injective_int]
  simp only [Polynomial.map_sub, map_X, map_C, Int.coe_castRingHom, mahlerMeasure_X_sub_C,
    Complex.norm_intCast]
  exact (show rhoR ≤ |(a : ℝ)| by linarith [rhoR_hi]).trans (le_max_right _ _)

/-- All nontrivial integral elements of the compositum have Mahler measure at least ρ. -/
theorem lower_bound (x : 𝓞 L) (hx : x ≠ 0) (h1 : x ≠ 1) (hm1 : x ≠ -1) :
    rhoR ≤ measure x := by
  let p := minpoly ℤ (x : L)
  have hi := RingOfIntegers.isIntegral_coe x
  have hQ : IsIntegral ℚ (x : L) := Algebra.IsIntegral.isIntegral _
  have hd : p.natDegree = Module.finrank ℚ ℚ⟮(x : L)⟯ := by
    rw [adjoin.finrank hQ, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi,
      (minpoly.monic hi).natDegree_map]
    rfl
  rcases subfield_lattice_L ℚ⟮(x : L)⟯ with h | h | h | h
  · apply degree_one x hx h1 hm1
    rwa [h, IntermediateField.finrank_bot] at hd
  · have h3 : p.natDegree = 3 := by rwa [h, finrank_S₃] at hd
    rw [← cubic_measure]
    exact PDT.Mahler.cubic_mahler_min' p (minpoly.monic hi) h3 (minpoly.irreducible hi)
      (one_lt_measure x hx h1 hm1)
  · have h4 : p.natDegree = 4 := by rwa [h, finrank_S₄] at hd
    exact quartic_floor_ge.trans (PDT.Mahler.quartic_mahler_min p (minpoly.monic hi) h4
      (minpoly.irreducible hi) (one_lt_measure x hx h1 hm1))
  · apply le_trans _ (HeightT2.mahlerMeasure_generator_ge x h)
    rw [mahler_ρQ]
    linarith [rhoR_hi, H_ge]

/-- Discharge the universal hypothesis in statement 18 of PALOMAR-2026-10-21-000012
by the all-degree bound, independently of the degree-by-degree proof of `lower_bound`. -/
theorem lower_bound_via_smyth (x : 𝓞 L) (hx : x ≠ 0) (h1 : x ≠ 1) (hm1 : x ≠ -1) :
    rhoR ≤ measure x :=
  mahlerMeasure_ge_of_smyth_L rhoR
    (fun p _ h0 hpos hneg =>
      Smyth.nonreciprocal_mahler_bound p h0 hpos hneg rhoR rhoR_gt_one rhoR_eq)
    x hx h1 hm1

/-- The minimum as a set-theoretic statement, including attainment. -/
theorem isLeast :
    IsLeast {m : ℝ | ∃ x : 𝓞 L, x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 ∧ measure x = m} rhoR := by
  constructor
  · refine ⟨ρ', ?_, ?_, ?_, rho_attains⟩
    · intro h
      exact ρ_ne_zero (congrArg (fun x : 𝓞 L => (x : L)) h)
    · intro h
      have hz : ρ = 1 := congrArg (fun x : 𝓞 L => (x : L)) h
      have := ρ_cubic
      norm_num [hz] at this
    · intro h
      have hz : ρ = -1 := congrArg (fun x : 𝓞 L => (x : L)) h
      have := ρ_cubic
      norm_num [hz] at this
  · rintro _ ⟨x, hx, h1, hm1, rfl⟩
    exact lower_bound x hx h1 hm1

end
end Smyth.Field
