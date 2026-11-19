module
public import Smyth.Contractions

/-! Real parts of a complex contractive formal series satisfy every finite
real coefficient inequality used in Smyth's proof. -/

@[expose] public section
namespace Smyth
open PowerSeries
noncomputable section

def realPart (f : PowerSeries ℂ) : PowerSeries ℝ := mk fun i => (coeff i f).re

@[simp] theorem coeff_realPart (f : PowerSeries ℂ) (i : ℕ) :
    coeff i (realPart f) = (coeff i f).re := coeff_mk _ _

theorem realPart_int_mul (f : PowerSeries ℂ) (a : PowerSeries ℤ) :
    realPart (f * map (Int.castRingHom ℂ) a) =
      realPart f * map (Int.castRingHom ℝ) a := by
  ext n
  simp [coeff_mul, Complex.re_sum, Complex.mul_re]

theorem finite_compression {f : PowerSeries ℂ} (hf : Contractive f)
    (I J : Finset ℕ) (u : ℕ → ℝ) :
    (∑ i ∈ J, (∑ j ∈ I, if j ≤ i then u j * coeff (i-j) (realPart f) else 0)^2)
      ≤ ∑ j ∈ I, (u j)^2 := by
  classical
  let p : PowerSeries ℂ := ∑ j ∈ I, C (u j : ℂ) * X^j
  let n := (I ∪ J).sup id + 1
  have hsub : I ∪ J ⊆ Finset.range n := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have inp (i : ℕ) : coeff i p = if i ∈ I then (u i : ℂ) else 0 := by
    by_cases h : i ∈ I <;> simp [p, coeff_C_mul, coeff_X_pow, apply_ite, h]
  have out (i : ℕ) : (coeff i (f*p)).re =
      ∑ j ∈ I, if j ≤ i then u j * coeff (i-j) (realPart f) else 0 := by
    simp only [p, Finset.mul_sum, map_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc, mul_comm f, mul_assoc, coeff_C_mul, coeff_mul_X_pow']
    by_cases h : j ≤ i <;> simp [h]
  calc
    _ = ∑ i ∈ J, (coeff i (f*p)).re^2 := by simp_rw [out]
    _ ≤ ∑ i ∈ J, Complex.normSq (coeff i (f*p)) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [Complex.normSq_apply]; nlinarith [sq_nonneg (coeff i (f*p)).im]
    _ ≤ energy n (f*p) := Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => hsub (Finset.mem_union_right I hi)) (fun _ _ _ => Complex.normSq_nonneg _)
    _ ≤ energy n p := hf _ _
    _ = ∑ i ∈ I, (u i)^2 := by
      unfold energy
      rw [← Finset.sum_subset (s₁ := I) (s₂ := Finset.range n)
        (fun i hi => hsub (Finset.mem_union_left J hi)) (fun i _ hi => by simp [inp, hi])]
      apply Finset.sum_congr rfl
      intro i hi; simp [inp, hi, Complex.normSq_apply, pow_two]
end
end Smyth
