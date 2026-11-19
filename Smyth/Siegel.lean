module

public import Smyth.Main
public import SlowestClock

/-!
# Siegel's smallest Pisot number

For a Pisot number, the Mahler measure of its minimal polynomial is the number
itself. Smyth treats the nonreciprocal case. In the reciprocal case inversion
pairs each conjugate inside the unit circle with the unique conjugate outside.
There are consequently at most two conjugates, so the earlier degree bound applies.
-/

@[expose] public section

open Polynomial

namespace Smyth.Siegel

/-- Coefficient reversal, with either sign, preserves the roots up to inversion. -/
private theorem inv_mem_aroots {p : ℤ[X]} {z : ℂ} (hp : p.reverse = p ∨ p.reverse = -p)
    (hz : z ∈ p.aroots ℂ) (hz0 : z ≠ 0) : z⁻¹ ∈ p.aroots ℂ := by
  obtain ⟨hp0, he⟩ := mem_aroots.mp hz
  refine mem_aroots.mpr ⟨hp0, ?_⟩
  let : Invertible z := invertibleOfNonzero hz0
  have hi := (eval₂_reverse_eq_zero_iff (algebraMap ℤ ℂ) z p).2 he
  rw [invOf_eq_inv] at hi
  rcases hp with h | h
  · rwa [h] at hi
  · simpa [h, aeval_def] using hi

private theorem minpoly_const_ne {θ : ℝ} (hint : IsIntegral ℤ θ) (hθ : θ ≠ 0) :
    (minpoly ℤ θ).coeff 0 ≠ 0 := by
  have hq := minpoly.coeff_zero_ne_zero (A := ℚ) hint.tower_top hθ
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, coeff_map] at hq
  exact fun h => hq (by simp [h])

/-- A reciprocal Pisot minimal polynomial can have only the two roots θ and θ⁻¹. -/
private theorem degree_le_two {θ : ℝ} (hint : IsIntegral ℤ θ) (hθ : 1 < θ)
    (hpisot : ∀ z ∈ (minpoly ℚ θ).aroots ℂ, z ≠ (θ : ℂ) → ‖z‖ < 1)
    (hrec : (minpoly ℤ θ).reverse = minpoly ℤ θ ∨
      (minpoly ℤ θ).reverse = -(minpoly ℤ θ)) : (minpoly ℚ θ).natDegree ≤ 2 := by
  classical
  have hQ : IsIntegral ℚ θ := hint.tower_top
  have hroots : (minpoly ℚ θ).aroots ℂ = (minpoly ℤ θ).aroots ℂ := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint]
    simp only [aroots_def, Polynomial.map_map, IsScalarTower.algebraMap_eq ℤ ℚ ℂ]
  have h0 := minpoly_const_ne hint (show θ ≠ 0 by linarith)
  have hsub : ((minpoly ℚ θ).aroots ℂ).toFinset ⊆ {(θ : ℂ), (θ : ℂ)⁻¹} := by
    intro z hz
    have hz' := Multiset.mem_toFinset.mp hz
    by_cases he : z = (θ : ℂ)
    · simp [he]
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [hroots] at hz'
      have heval := (mem_aroots.mp hz').2
      exact h0 (by simpa [aeval_def] using heval)
    have hi : z⁻¹ ∈ (minpoly ℚ θ).aroots ℂ := by
      rw [hroots] at hz' ⊢
      exact inv_mem_aroots hrec hz' hz0
    have hiθ : z⁻¹ = (θ : ℂ) := by
      by_contra hne
      have hsmall := hpisot z⁻¹ hi hne
      rw [norm_inv] at hsmall
      exact (not_lt_of_ge (one_le_inv_iff₀.mpr ⟨norm_pos_iff.mpr hz0, (hpisot z hz' he).le⟩)) hsmall
    have he' := congrArg (fun w : ℂ => w⁻¹) hiθ
    simp only [inv_inv] at he'
    simp [he']
  have hn : ((minpoly ℚ θ).aroots ℂ).Nodup :=
    nodup_roots (PerfectField.separable_of_irreducible (minpoly.irreducible hQ)).map
  calc (minpoly ℚ θ).natDegree = ((minpoly ℚ θ).aroots ℂ).card :=
          IsAlgClosed.card_aroots_eq_natDegree.symm
    _ = ((minpoly ℚ θ).aroots ℂ).toFinset.card := (Multiset.toFinset_card_of_nodup hn).symm
    _ ≤ ({(θ : ℂ), (θ : ℂ)⁻¹} : Finset ℂ).card := Finset.card_le_card hsub
    _ ≤ 2 := by
      rcases Finset.card_pair_eq_one_or_two (a := (θ : ℂ)) (b := (θ : ℂ)⁻¹) with h | h <;> omega

/-- The positive root of the plastic cubic is an algebraic integer and all of
its other conjugates lie strictly inside the unit circle. -/
private theorem plastic_mem {ρ : ℝ} (hc : ρ ^ 3 = ρ + 1) :
    IsIntegral ℤ ρ ∧ ∀ z ∈ (minpoly ℚ ρ).aroots ℂ, z ≠ (ρ : ℂ) → ‖z‖ < 1 := by
  have root (K : Type) [CommRing K] [Algebra K ℝ] :
      aeval ρ (X ^ 3 - X - 1 : K[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, map_one]
    linarith
  refine ⟨⟨X ^ 3 - X - 1, by monicity!, root ℤ⟩, ?_⟩
  have hm : minpoly ℚ ρ = X ^ 3 - X - 1 :=
    (minpoly.eq_of_irreducible_of_monic Time.cubicQ_irreducible (root ℚ) (by monicity!)).symm
  intro z hz hne
  rw [hm, mem_aroots] at hz
  have he := hz.2
  simp only [map_sub, map_pow, aeval_X, map_one] at he
  have hc' : z ^ 3 = z + 1 := by linear_combination he
  by_cases hi : z.im = 0
  · have hr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hi])
    have hzre : z.re ^ 3 = z.re + 1 := by
      rw [hr] at hc'
      exact_mod_cast hc'
    exact (hne (hr.trans (congrArg Complex.ofReal (Time.Clock.cubic_root_unique hc hzre)))).elim
  · exact PDT.cubic_conj_norm_lt_one z hc' hi

/-- Siegel's smallest-Pisot theorem, with membership and the bound in every degree. -/
theorem isLeast (ρ : ℝ) (hr : 1 < ρ) (hc : ρ ^ 3 = ρ + 1) :
    IsLeast {θ : ℝ | 1 < θ ∧ IsIntegral ℤ θ ∧
      ∀ z ∈ (minpoly ℚ θ).aroots ℂ, z ≠ (θ : ℂ) → ‖z‖ < 1} ρ := by
  refine ⟨⟨hr, plastic_mem hc⟩, ?_⟩
  rintro θ ⟨hθ, hint, hpisot⟩
  let p := minpoly ℤ θ
  by_cases hrec : p.reverse = p ∨ p.reverse = -p
  · have hd := degree_le_two hint hθ hpisot hrec
    exact Time.Clock.pisot_ge_rho hθ hint (by omega) hpisot hc
  · have h0 := minpoly_const_ne hint (show θ ≠ 0 by linarith)
    exact (Smyth.nonreciprocal_mahler_bound p h0 (fun h => hrec (.inl h))
      (fun h => hrec (.inr h)) ρ hr hc).trans_eq (Time.Clock.mahler_eq_of_pisot hθ hint hpisot)

end Smyth.Siegel
