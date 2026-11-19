module
public import Smyth.Quotient
public import Smyth.Compression
public import Smyth.CoefficientBound

/-! The sharp, unrestricted-degree bound for an integer polynomial with
nonzero constant term that differs from both signs of its reciprocal.
Source: C. J. Smyth, Bull. London Math. Soc. 3 (1971), 169–175. -/

@[expose] public section
namespace Smyth
open Polynomial PowerSeries

private theorem integer_sign {z : ℤ} (hne : z ≠ 0) (hz : ‖(z : ℂ)‖ < 2) :
    z = 1 ∨ z = -1 := by
  rw [Complex.norm_intCast, abs_lt] at hz
  have h1 : -2 < z := by exact_mod_cast hz.1
  have h2 : z < 2 := by exact_mod_cast hz.2
  omega

private theorem monic_unit_bound (p : Polynomial ℤ) (hm : p.Monic)
    (hu : p.coeff 0 = 1 ∨ p.coeff 0 = -1) (hpos : p.reverse ≠ p) (hneg : p.reverse ≠ -p)
    (ρ : ℝ) (hr : 1 < ρ) (hc : ρ^3 = ρ + 1) :
    ρ ≤ (p.map (Int.castRingHom ℂ)).mahlerMeasure := by
  let M := (p.map (Int.castRingHom ℂ)).mahlerMeasure
  have hm1 : 1 ≤ M := one_le_mahlerMeasure_of_ne_zero hm.ne_zero
  have hm0 : 0 < M := by linarith
  obtain ⟨f,g,a,hf,hg,hf0,hg0,ha0,ha,hfg⟩ := normalized_pair p hm hu hpos hneg
  have f0 : coeff 0 (realPart f) = M⁻¹ := by rw [coeff_realPart, coeff_zero_eq_constantCoeff_apply, hf0]; rfl
  have g0 : coeff 0 (realPart g) = M⁻¹ := by rw [coeff_realPart, coeff_zero_eq_constantCoeff_apply, hg0]; rfl
  have h := sharp_coefficient_bound (finite_compression hf) (finite_compression hg)
    ((realPart_int_mul g a).symm.trans (congrArg realPart hfg)) ha0 ha
    (f0 ▸ inv_pos.mpr hm0) (g0.trans f0.symm)
  rw [f0] at h
  have hm3 : M + 1 ≤ M^3 := by
    calc M + 1 = (M⁻¹^2 + M⁻¹^3) * M^3 := by field_simp
         _ ≤ 1 * M^3 := mul_le_mul_of_nonneg_right h (by positivity)
         _ = M^3 := one_mul _
  change ρ ≤ M
  by_contra! hlt
  have hprod : 0 < (ρ - M) * (ρ^2 + ρ*M + M^2 - 1) := by
    apply mul_pos (sub_pos.mpr hlt)
    nlinarith [sq_nonneg (ρ-1), sq_nonneg (M-1), mul_pos (by linarith : 0<ρ) hm0]
  nlinarith

/-- Smyth's theorem for arbitrary integer polynomials, with the two possible
signs of reciprocity explicitly excluded. The constant is the plastic number. -/
theorem nonreciprocal_mahler_bound (p : Polynomial ℤ) (h0 : p.coeff 0 ≠ 0)
    (hpos : p.reverse ≠ p) (hneg : p.reverse ≠ -p)
    (ρ : ℝ) (hr : 1 < ρ) (hc : ρ^3 = ρ + 1) :
    ρ ≤ (p.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have hp : p ≠ 0 := by intro e; simp [e] at h0
  have hr2 : ρ < 2 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg ρ), sq_nonneg (ρ-1)]
  by_cases hbig : 2 ≤ (p.map (Int.castRingHom ℂ)).mahlerMeasure
  · exact hr2.le.trans hbig
  have hsmall := lt_of_not_ge hbig
  have hlead := (p.map (Int.castRingHom ℂ)).leadingCoeff_le_mahlerMeasure.trans_lt hsmall
  rw [leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int] at hlead
  have hcoeff := (norm_coeff_le_choose_mul_mahlerMeasure 0 (p.map (Int.castRingHom ℂ))).trans_lt
    (by simpa using hsmall)
  rw [Polynomial.coeff_map] at hcoeff
  have hu := integer_sign h0 hcoeff
  rcases integer_sign (leadingCoeff_ne_zero.mpr hp) hlead with hm|hm
  · exact monic_unit_bound p hm hu hpos hneg ρ hr hc
  · have hm' : (-p).Monic := by simp [Monic, hm]
    have hu' : (-p).coeff 0 = 1 ∨ (-p).coeff 0 = -1 := by rcases hu with e|e <;> simp [e]
    have hrp : (-p).reverse ≠ -p := by simpa [reverse_neg] using hpos
    have hrn : (-p).reverse ≠ -(-p) := by
      rw [reverse_neg, neg_neg]
      simpa [neg_eq_iff_eq_neg] using hneg
    have hsign (q : ℂ[X]) : (-q).mahlerMeasure = q.mahlerMeasure := by
      have e : -q = Polynomial.C (-1 : ℂ) * q := by simp
      rw [e, mahlerMeasure_mul, mahlerMeasure_const]
      simp
    simpa [hsign] using monic_unit_bound (-p) hm' hu' hrp hrn ρ hr hc

end Smyth
