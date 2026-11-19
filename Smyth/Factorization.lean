module
public import Smyth.Contractions

/-! A monic polynomial and its conjugate reciprocal have contractive series
representatives with a common denominator. Its constant coefficient has
modulus equal to the Mahler measure. -/

@[expose] public section
namespace Smyth
open Polynomial
open scoped ComplexConjugate

noncomputable section

private theorem reverse_linear (z : ℂ) :
    (X - C z).reverse = 1 - C z * X := by
  simp [Polynomial.reverse, reflect_sub, reflect_C]

private theorem pair_prod (s : Multiset ℂ) :
    let p : ℂ[X] := (s.map (fun z => X - C z)).prod
    ∃ d f g : PowerSeries ℂ, Contractive f ∧ Contractive g ∧
      d * f = ↑p ∧ d * g = ↑((p.map (starRingEnd ℂ)).reverse) ∧
      ‖PowerSeries.constantCoeff d‖ = p.mahlerMeasure := by
  dsimp only
  induction s using Multiset.induction_on with
  | empty =>
    have hr : (1 : ℂ[X]).reverse = 1 := by
      change reflect (1 : ℂ[X]).natDegree 1 = 1
      rw [natDegree_one, ← C_1, reflect_C]
      simp
    exact ⟨1,1,1,contractive_one,contractive_one,by simp,by simp [hr],by simp⟩
  | cons z s ih =>
    let p : ℂ[X] := (s.map (fun r => X - C r)).prod
    obtain ⟨d,f,g,hf,hg,he,he',hn⟩ := ih
    obtain ⟨t,a,b,ha,hb,hta,htb,ht⟩ := factor_pair z
    have hm : p.Monic := monic_multisetProd_X_sub_C _
    have hc : ((X - C (conj z)) * p.map (starRingEnd ℂ)).reverse =
        (1 - C (conj z) * X) * (p.map (starRingEnd ℂ)).reverse := by
      rw [reverse_mul, reverse_linear]
      simp [(hm.map _).leadingCoeff]
    simp only [Multiset.map_cons, Multiset.prod_cons]
    refine ⟨t*d, a*f, b*g, ha.mul hf, hb.mul hg, ?_, ?_, ?_⟩
    · rw [mul_mul_mul_comm, hta, he]
      simp [lin]
    · rw [mul_mul_mul_comm, htb, he']
      simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
      change _ = (((X - C (conj z)) * p.map (starRingEnd ℂ)).reverse : PowerSeries ℂ)
      rw [hc]
      simp [revLin, p]
    · rw [map_mul, norm_mul, ht, hn, mahlerMeasure_mul, mahlerMeasure_X_sub_C]

theorem polynomial_pair (p : ℤ[X]) (hm : p.Monic) :
    let q := p.map (Int.castRingHom ℂ)
    ∃ d f g : PowerSeries ℂ, Contractive f ∧ Contractive g ∧
      d*f = ↑q ∧ d*g = ↑(p.reverse.map (Int.castRingHom ℂ)) ∧
      ‖PowerSeries.constantCoeff d‖ = q.mahlerMeasure := by
  let q := p.map (Int.castRingHom ℂ)
  have fac := (IsAlgClosed.splits q).eq_prod_roots_of_monic (hm.map _)
  have realq : q.map (starRingEnd ℂ) = q := by ext; simp [q]
  have rev : q.reverse = p.reverse.map (Int.castRingHom ℂ) := by
    simp [q, Polynomial.reverse, reflect_map, hm.natDegree_map]
  have H := pair_prod q.roots
  dsimp only at H
  rwa [← fac, realq, rev] at H

end
end Smyth
