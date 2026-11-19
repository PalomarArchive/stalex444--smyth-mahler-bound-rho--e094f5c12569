module
public import Mathlib

/-! Finite coefficient energy for the two linear factors in Smyth's argument.
The telescoping identity constructs the Schur factors without an infinite-series
boundary convergence argument. -/

@[expose] public section

namespace Smyth
open PowerSeries
open scoped ComplexConjugate

noncomputable section

def energy (n : ℕ) (p : PowerSeries ℂ) : ℝ :=
  ∑ i ∈ Finset.range n, Complex.normSq (coeff i p)

def Contractive (f : PowerSeries ℂ) : Prop :=
  ∀ (n : ℕ) (p : PowerSeries ℂ), energy n (f * p) ≤ energy n p

theorem contractive_one : Contractive 1 := by
  intro n p
  simp

theorem Contractive.mul {f g : PowerSeries ℂ} (hf : Contractive f) (hg : Contractive g) :
    Contractive (f * g) := by
  intro n p
  rw [mul_assoc]
  exact (hf n (g * p)).trans (hg n p)

theorem contractive_C {z : ℂ} (hz : Complex.normSq z ≤ 1) : Contractive (C z) := by
  intro n p
  apply Finset.sum_le_sum
  intro i _
  rw [coeff_C_mul, Complex.normSq_mul]
  exact mul_le_of_le_one_left (Complex.normSq_nonneg _) hz

/-- The numerator and conjugate-reversed denominator of a single disc factor. -/
def lin (r : ℂ) : PowerSeries ℂ := X - C r
def revLin (r : ℂ) : PowerSeries ℂ := 1 - C (conj r) * X

private theorem local_energy (r a b : ℂ) :
    Complex.normSq (a - conj r * b) - Complex.normSq (b - r * a) =
      (1 - Complex.normSq r) * (Complex.normSq a - Complex.normSq b) := by
  simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  ring

/-- All interior coefficient terms cancel. Only the last coefficient remains. -/
theorem linear_energy (r : ℂ) (p : PowerSeries ℂ) (n : ℕ) :
    energy (n+1) (revLin r * p) - energy (n+1) (lin r * p) =
      (1 - Complex.normSq r) * Complex.normSq (coeff n p) := by
  have eqn (i : ℕ) :
      coeff (i+1) (revLin r * p) = coeff (i+1) p - conj r * coeff i p := by
    simp [revLin, sub_mul, mul_assoc, coeff_C_mul, coeff_succ_X_mul]
  have eqd (i : ℕ) : coeff (i+1) (lin r * p) = coeff i p - r * coeff (i+1) p := by
    simp [lin, sub_mul, coeff_C_mul, coeff_succ_X_mul]
  induction n with
  | zero =>
    simp [energy, revLin, lin, sub_mul, mul_assoc, Complex.normSq_mul]
  | succ n ih =>
    unfold energy at *
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun i => Complex.normSq (coeff i (lin r * p)))]
    rw [eqn, eqd]
    linarith [local_energy r (coeff (n+1) p) (coeff n p)]

/-- Division by a factor with nonzero constant term yields an actual
contractive formal power series, with the defining identity retained. -/
private theorem quotient_contractive (a d : PowerSeries ℂ) (hd : IsUnit d)
    (h : ∀ n p, energy n (a * p) ≤ energy n (d * p)) :
    ∃ f, Contractive f ∧ d * f = a := by
  obtain ⟨u, rfl⟩ := hd
  refine ⟨a * ↑u⁻¹, ?_, by simp [mul_left_comm]⟩
  intro n p
  simpa [mul_assoc] using h n ((↑u⁻¹ : PowerSeries ℂ) * p)

theorem factor_pair (r : ℂ) :
    ∃ d f g : PowerSeries ℂ, Contractive f ∧ Contractive g ∧
      d * f = lin r ∧ d * g = revLin r ∧ ‖constantCoeff d‖ = max 1 ‖r‖ := by
  by_cases hr : ‖r‖ ≤ 1
  · have h : Complex.normSq r ≤ 1 := by nlinarith [Complex.sq_norm r, norm_nonneg r]
    have hd : IsUnit (revLin r) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp [revLin]
    obtain ⟨f, hf, hf'⟩ := quotient_contractive (lin r) (revLin r) hd (fun n p => by
      cases n with
      | zero => simp [energy]
      | succ n =>
        have H := linear_energy r p n
        linarith [mul_nonneg (sub_nonneg.mpr h) (Complex.normSq_nonneg (coeff n p))])
    exact ⟨revLin r, f, 1, hf, contractive_one, hf', mul_one _, by simp [revLin, max_eq_left hr]⟩
  · have hr' : 1 ≤ ‖r‖ := (lt_of_not_ge hr).le
    have h : 1 ≤ Complex.normSq r := by nlinarith [Complex.sq_norm r]
    have hn : r ≠ 0 := by intro e; simp [e] at hr
    have hd : IsUnit (lin r) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simpa [lin] using hn
    obtain ⟨g, hg, hg'⟩ := quotient_contractive (revLin r) (lin r) hd (fun n p => by
      cases n with
      | zero => simp [energy]
      | succ n =>
        have H := linear_energy r p n
        linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (Complex.normSq_nonneg (coeff n p))])
    exact ⟨lin r, 1, g, contractive_one, hg, mul_one _, hg', by simp [lin, max_eq_right hr']⟩

end
end Smyth
