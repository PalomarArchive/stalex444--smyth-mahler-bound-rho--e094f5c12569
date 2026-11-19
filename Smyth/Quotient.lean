module
public import Smyth.Factorization

/-! The sign-normalized reciprocal quotient has integer coefficients. The
normalized numerator and denominator have the same positive constant term. -/

@[expose] public section
namespace Smyth
open PowerSeries
open scoped Polynomial

noncomputable section

private theorem integer_quotient (p : Polynomial ℤ) (hp : p.Monic)
    (hε : p.coeff 0 = 1 ∨ p.coeff 0 = -1) (hpos : p.reverse ≠ p) (hneg : p.reverse ≠ -p) :
    ∃ a : PowerSeries ℤ, constantCoeff a = 1 ∧ a ≠ 1 ∧
      (p.reverse : PowerSeries ℤ) * a = C (p.coeff 0) * (p : PowerSeries ℤ) := by
  have h0 : constantCoeff (p.reverse : PowerSeries ℤ) = 1 := by
    simp [Polynomial.coeff_zero_reverse, hp.leadingCoeff]
  have hu : IsUnit (p.reverse : PowerSeries ℤ) := isUnit_iff_constantCoeff.mpr (h0 ▸ isUnit_one)
  obtain ⟨u, hu⟩ := hu
  let a : PowerSeries ℤ := ↑u⁻¹ * (C (p.coeff 0) * ↑p)
  have ha : (p.reverse : PowerSeries ℤ) * a = C (p.coeff 0) * ↑p := by
    rw [← hu]; simp [a]
  refine ⟨a, ?_, ?_, ha⟩
  · have he := congrArg (constantCoeff (R := ℤ)) ha
    rcases hε with h|h <;> simpa [h0, h] using he
  · intro h
    rw [h, mul_one] at ha
    rcases hε with e|e
    · apply hpos; apply Polynomial.coe_injective ℤ
      simpa [e] using ha
    · apply hneg; apply Polynomial.coe_injective ℤ
      simpa [e] using ha

theorem normalized_pair (p : Polynomial ℤ) (hp : p.Monic)
    (hε : p.coeff 0 = 1 ∨ p.coeff 0 = -1) (hpos : p.reverse ≠ p) (hneg : p.reverse ≠ -p) :
    let M := (p.map (Int.castRingHom ℂ)).mahlerMeasure
    ∃ (f g : PowerSeries ℂ) (a : PowerSeries ℤ),
      Contractive f ∧ Contractive g ∧ constantCoeff f = (M⁻¹ : ℝ) ∧
      constantCoeff g = (M⁻¹ : ℝ) ∧ constantCoeff a = 1 ∧ a ≠ 1 ∧
      g * map (Int.castRingHom ℂ) a = f := by
  let M := (p.map (Int.castRingHom ℂ)).mahlerMeasure
  let ε : ℂ := (p.coeff 0 : ℤ)
  have e_cases : ε = 1 ∨ ε = -1 := by rcases hε with e|e <;> simp [ε, e]
  have e2 : ε * ε = 1 := by rcases e_cases with e|e <;> simp [e]
  have eSchur : Contractive (C ε) := contractive_C (by rcases e_cases with e|e <;> simp [e])
  obtain ⟨a, ha₀, hane, ha⟩ := integer_quotient p hp hε hpos hneg
  obtain ⟨d, f, g, hf, hg, hdf, hdg, hM⟩ := polynomial_pair p hp
  have mpos : 0 < M := (Polynomial.mahlerMeasure_pos_of_ne_zero (hp.map _).ne_zero)
  have hdpos : 0 < ‖constantCoeff d‖ := by rw [hM]; exact mpos
  let z : ℂ := constantCoeff d / (M : ℂ)
  have hz : ‖z‖ = 1 := by simp [z, hM, M, Real.norm_eq_abs, abs_of_pos mpos, mpos.ne']
  have hzS : Contractive (C z) := contractive_C (by rw [← Complex.sq_norm, hz]; norm_num)
  have df0 : constantCoeff d * constantCoeff f = ε := by
    simpa only [map_mul, Polynomial.constantCoeff_coe, Polynomial.coeff_map, Int.coe_castRingHom, ε] using congrArg (constantCoeff (R := ℂ)) hdf
  have dg0 : constantCoeff d * constantCoeff g = 1 := by
    simpa only [map_mul, Polynomial.constantCoeff_coe, Polynomial.coeff_map, Polynomial.coeff_zero_reverse, hp.leadingCoeff, map_one] using congrArg (constantCoeff (R := ℂ)) hdg
  have aC := congrArg (map (Int.castRingHom ℂ)) ha
  have ag : g * map (Int.castRingHom ℂ) a = C ε * f := by
    have hd : d ≠ 0 := by intro h; simp [h] at hdpos
    apply mul_left_cancel₀ hd
    rw [← mul_assoc, hdg, mul_left_comm d, hdf]
    simpa [ε] using aC
  refine ⟨C z * (C ε * f), C z * g, a, hzS.mul (eSchur.mul hf), hzS.mul hg, ?_, ?_, ha₀, hane, ?_⟩
  · simp only [map_mul, constantCoeff_C, z, Complex.ofReal_inv]
    calc constantCoeff d / (M : ℂ) * (ε * constantCoeff f)
        = (ε * (constantCoeff d * constantCoeff f)) / M := by ring
      _ = _ := by rw [df0, e2, one_div]
  · simp only [map_mul, constantCoeff_C, z, Complex.ofReal_inv]
    calc constantCoeff d / (M : ℂ) * constantCoeff g = (constantCoeff d * constantCoeff g) / M := by ring
      _ = _ := by rw [dg0, one_div]
  · rw [mul_assoc, ag]

end
end Smyth
