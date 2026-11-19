module

public import Mathlib

/-!
# Smyth's coefficient estimate

The finite compression of a contractive Toeplitz matrix suffices for the
coefficient argument of Smyth (1971), as given in Schinzel (1973), pp. 389–391.
-/

@[expose] public section
namespace Smyth

/-- Every finite restriction of multiplication by the power series with coefficients
`f` has operator norm at most one on real square-summable sequences. -/
def CoefficientContraction (f : ℕ → ℝ) : Prop :=
  ∀ (I J : Finset ℕ) (u : ℕ → ℝ),
    (∑ i ∈ J, (∑ j ∈ I, if j ≤ i then u j * f (i-j) else 0)^2) ≤
      ∑ j ∈ I, (u j)^2

/-- This rational separates the smaller positive zero of the quartic in the
early-coefficient case from the reciprocal of the plastic number. -/
private theorem above_cut {c : ℝ} (hc : 0 ≤ c) (h : 1 < c^2 + c^3) :
    (75485 / 100000 : ℝ) < c := by
  by_contra! h'
  have h₂ := pow_le_pow_left₀ hc h' 2
  have h₃ := pow_le_pow_left₀ hc h' 3
  norm_num at h₂ h₃
  linarith

/-- The branch where another nonzero coefficient occurs strictly before index `2k`.
Here `v` is the common coefficient of the two power series at index `l-k`. -/
theorem bound_of_early_coefficient {c v : ℝ} {a : ℤ}
    (hc : 0 ≤ c) (hfirst : c ≤ 2 * (1-c^2)) (ha : a ≠ 0)
    (htest : ∀ b g : ℝ, 5*c^2/4 + (v+g*c)^2 +
      ((a:ℝ)*c/2-v/2+g*c/2+b*c)^2 ≤ 2+g^2+b^2) :
    c^2 + c^3 ≤ 1 := by
  by_contra! h
  have hcut := above_cut hc h
  have hu : c < 79/100 := by
    by_contra! hn
    have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 79/100) hn 2
    nlinarith
  have hsq := pow_le_pow_left₀ hc hu.le 2
  have hd : 0 < 5-8*c^2 := by nlinarith
  -- At b = g = s the test expression is a convex quadratic in v.
  -- Its exact minimum is m, attained at t. This avoids diagonalizing a matrix.
  let d := 5-8*c^2
  let s := 2*(a:ℝ)*c^2/d
  let t := (a:ℝ)*c*(1-2*c^2)/d
  let m := (4*(a:ℝ)^2*c^2+25*c^2-40*c^4)/(4*d)
  have hsplit :
      5*c^2/4 + (v+s*c)^2 + ((a:ℝ)*c/2-v/2+s*c/2+s*c)^2 - 2*s^2 =
        m + 5/4*(v-t)^2 := by
    dsimp only [s,t,m]
    field_simp [show d ≠ 0 from ne_of_gt hd]
    dsimp only [d]
    ring
  have hm : m ≤ 2 := by nlinarith [htest s s, sq_nonneg (v-t)]
  have hm' := (div_le_iff₀ (show 0 < 4*d by dsimp [d]; positivity)).mp hm
  have hA : (1:ℤ) ≤ a^2 := by
    have hpos : 0 < a^2 := sq_pos_of_ne_zero ha
    omega
  have hAr : (1:ℝ) ≤ (a:ℝ)^2 := by exact_mod_cast hA
  dsimp [d] at hm'
  have hp : 0 ≤ 40*c^4-93*c^2+40 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hAr) (sq_nonneg c)]
  let q : ℝ := 75485/100000
  have hq : q^2 < c^2 := by
    exact pow_lt_pow_left₀ hcut (by norm_num [q]) (by decide)
  have hh : (c^2-q^2)*(93-40*(c^2+q^2)) ≥ 0 := by
    apply mul_nonneg (sub_nonneg.mpr hq.le)
    dsimp [q]
    nlinarith
  dsimp [q] at hh
  nlinarith

/-- On the interval allowed by the first coefficient estimate, the extreme value
in Schinzel (18) is reached at `x = 1-c²`. All divisions are cleared. -/
private theorem endpoint_bound {c x : ℝ}
    (hc : 3/4 ≤ c) (hx : x ≤ 1-c^2)
    (h : (c-(1-c^2))*(1-c^2) + (1-c)*x^2 + (1+c)*(c-x)^2 ≤ 2*(1-c^2)^2) :
    c^2+c^3 ≤ 1 := by
  have hc2 : (3/4:ℝ)^2 ≤ c^2 := pow_le_pow_left₀ (by norm_num) hc 2
  have hprod : 0 ≤ ((1-c^2)-x)*(2*c^2+c-1-x) := by
    apply mul_nonneg (by linarith) (by nlinarith)
  have hb : (1+c)*(1-c^2-c^3) ≥ 0 := by nlinarith
  by_contra! hn
  exact (not_lt_of_ge hb) (mul_neg_of_pos_of_neg (by linarith) (by linarith))

/-- The branch where all quotient coefficients strictly between `k` and `2k` vanish.
The integral coefficient `a` at `2k` can itself vanish. The inequalities on the
second coefficients are stated with positive denominators cleared. -/
theorem bound_of_late_coefficient {c u v z w : ℝ} {a : ℤ}
    (hc : 0 ≤ c) (hc1 : c < 1) (hu : u ≤ 1-c^2) (hv : -v ≤ 1-c^2)
    (hfirst : u = c+v) (hnext : z-w = (a:ℝ)*c + v)
    (uz : (1-c)*z ≤ (1-c)*(1-c^2)-u^2)
    (lz : -(1+c)*(1-c^2)+u^2 ≤ (1+c)*z)
    (uw : (1-c)*w ≤ (1-c)*(1-c^2)-v^2)
    (lw : -(1+c)*(1-c^2)+v^2 ≤ (1+c)*w) :
    c^2 + c^3 ≤ 1 := by
  by_contra! hn
  have hcut := above_cut hc hn
  have hc' : 3/4 ≤ c := by linarith
  have hm : 0 ≤ 1-c := by linarith
  have hp : 0 ≤ 1+c := by linarith
  have hh : 0 ≤ 1-c^2 := by nlinarith [mul_nonneg hm hp]
  rcases le_or_gt a 0 with ha | ha
  · have har : (a:ℝ) ≤ 0 := by exact_mod_cast ha
    have hx : c-(1-c^2) ≤ w-z := by nlinarith [mul_nonpos_of_nonpos_of_nonneg har hc]
    apply not_le_of_gt hn (endpoint_bound (x:=u) hc' hu ?_)
    rw [show c-u = -v by linarith]
    nlinarith only [mul_le_mul_of_nonneg_right hx hh, mul_le_mul_of_nonneg_right uw hp,
      mul_le_mul_of_nonneg_right lz hm]
  · have ha' : (1:ℝ) ≤ (a:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ a by omega)
    have hx : c-(1-c^2) ≤ z-w := by nlinarith [mul_le_mul_of_nonneg_right ha' hc]
    apply not_le_of_gt hn (endpoint_bound (x:=-v) hc' hv ?_)
    rw [hfirst] at uz
    nlinarith [mul_le_mul_of_nonneg_right hx hh, mul_le_mul_of_nonneg_right uz hp,
      mul_le_mul_of_nonneg_right lw hm]


private theorem compression₂ {f : ℕ → ℝ} (hf : CoefficientContraction f)
    {k : ℕ} (hk : 0 < k) (x y : ℝ) :
    (x*f 0)^2 + (x*f k+y*f 0)^2 ≤ x^2+y^2 := by
  classical
  have h := hf {0,k} {0,k} (fun j => if j = 0 then x else y)
  simpa [Finset.sum_insert, hk.ne', hk.ne, show ¬k ≤ 0 by omega] using h

private theorem compression₃ {f : ℕ → ℝ} (hf : CoefficientContraction f)
    {k : ℕ} (hk : 0 < k) (x y z : ℝ) :
    (x*f 0)^2 + (x*f k+y*f 0)^2 + (x*f (2*k)+y*f k+z*f 0)^2 ≤
      x^2+y^2+z^2 := by
  classical
  have h := hf {0,k,2*k} {0,k,2*k} (fun j => if j=0 then x else if j=k then y else z)
  have h2 : 0 < 2*k := by omega
  have h3 : k < 2*k := by omega
  simpa [Finset.sum_insert, hk.ne', hk.ne, h2.ne', h2.ne, h3.ne', h3.ne, h3.le,
    show ¬k ≤ 0 by omega, show ¬2*k ≤ 0 by omega, show ¬2*k ≤ k by omega,
    show 2*k-k = k by omega, add_assoc] using h

theorem schur_first {f : ℕ → ℝ} (hf : CoefficientContraction f)
    {k : ℕ} (hk : 0 < k) : |f k| ≤ 1-(f 0)^2 := by
  have hplus := compression₂ hf hk 1 (f 0)
  have hminus := compression₂ hf hk 1 (- f 0)
  rw [abs_le]
  constructor
  · by_contra! h
    nlinarith [sq_nonneg (f k-(f 0)^2+1)]
  · by_contra! h
    nlinarith [sq_nonneg (f k+(f 0)^2-1)]

/-- Apply the three-index compression to a vector and pair the output with
its reversed input. The positive and negative quadratic-form bounds, tested
on the two displayed vectors, give the sharp second-coefficient inequalities. -/
theorem schur_second {f : ℕ → ℝ} (hf : CoefficientContraction f) {k : ℕ}
    (hk : 0 < k) (hc : 0 ≤ f 0) (hc1 : f 0 < 1) :
    (1-f 0)*f (2*k) ≤ (1-f 0)*(1-(f 0)^2)-(f k)^2 ∧
    -(1+f 0)*(1-(f 0)^2)+(f k)^2 ≤ (1+f 0)*f (2*k) := by
  let c := f 0
  let u := f k
  let v := f (2*k)
  have hp (x y z : ℝ) :
      x*(x*v+y*u+z*c) + y*(x*u+y*c) + z*(x*c) ≤ x^2+y^2+z^2 := by
    have h := compression₃ hf hk x y z
    change (x*c)^2+(x*u+y*c)^2+(x*v+y*u+z*c)^2 ≤ _ at h
    nlinarith only [h, sq_nonneg (z-x*c), sq_nonneg (y-(x*u+y*c)),
      sq_nonneg (x-(x*v+y*u+z*c))]
  have hm (x y z : ℝ) :
      -(x^2+y^2+z^2) ≤ x*(x*v+y*u+z*c) + y*(x*u+y*c) + z*(x*c) := by
    have h := compression₃ hf hk x y z
    change (x*c)^2+(x*u+y*c)^2+(x*v+y*u+z*c)^2 ≤ _ at h
    nlinarith only [h, sq_nonneg (z+x*c), sq_nonneg (y+(x*u+y*c)),
      sq_nonneg (x+(x*v+y*u+z*c))]
  change (1-c)*v ≤ (1-c)*(1-c^2)-u^2 ∧ -(1+c)*(1-c^2)+u^2 ≤ (1+c)*v
  constructor
  · apply le_of_mul_le_mul_left (a := 1-c) _ (by dsimp [c]; linarith)
    nlinarith only [hp (1-c) u (c*(1-c))]
  · apply le_of_mul_le_mul_left (a := 1+c) _ (by dsimp [c]; linarith)
    nlinarith only [hm (1+c) (-u) (-c*(1+c))]

private theorem compression₄ {f : ℕ → ℝ} (hf : CoefficientContraction f)
    {i k : ℕ} (hi : 0 < i) (hik : i < k) (g s b : ℝ) :
    (f 0)^2 + (f i+g*f 0)^2 + (f k+g*f (k-i)+s*f 0)^2 +
      (f (k+i)+g*f k+s*f i+b*f 0)^2 ≤ 1+g^2+s^2+b^2 := by
  classical
  let I : Finset ℕ := {0,i,k,k+i}
  have h := hf I I (fun j => if j=0 then 1 else if j=i then g else if j=k then s else b)
  have h₁ : 0 < k := by omega
  have h₂ : k < k+i := by omega
  have h₃ : i < k+i := by omega
  have h₄ : 0 < k+i := by omega
  simpa [I, Finset.sum_insert, hi.ne, hi.ne', h₁.ne, h₁.ne', h₂.ne, h₂.ne', h₃.ne,
    h₃.ne', h₄.ne, h₄.ne', hik.ne, hik.ne', hi.le, h₁.le, h₂.le, h₃.le, h₄.le,
    hik.le, not_le.mpr hi, not_le.mpr h₁, not_le.mpr h₂, not_le.mpr h₃,
    not_le.mpr h₄, not_le.mpr hik, add_assoc] using h

private theorem early_test {f g : ℕ → ℝ} (hf : CoefficientContraction f)
    (hg : CoefficientContraction g) {i k : ℕ} (hi : 0 < i) (hik : i < k)
    {c a : ℝ} (hf0 : f 0=c) (hg0 : g 0=c)
    (hsmall : ∀ j < k, f j = g j)
    (hfirst : f k = c + g k) (hsecond : f (k+i) = a*c + g i + g (k+i))
    (b t : ℝ) :
    5*c^2/4 + (g i+t*c)^2 + (a*c/2-g i/2+t*c/2+b*c)^2 ≤ 2+t^2+b^2 := by
  -- Use the two test inputs 1 + t X^i ∓ X^k ± b X^(k+i).
  have h₁ := compression₄ hf hi hik t (-1) b
  have h₂ := compression₄ hg hi hik t 1 (-b)
  have hki : k-i < k := by omega
  rw [hf0, hfirst, hsecond, hsmall i hik, hsmall (k-i) hki] at h₁
  rw [hg0] at h₂
  -- At indices k and k+i project onto the difference of the two outputs.
  have hs (x y : ℝ) : 2*((x-y)/2)^2 ≤ x^2+y^2 := by nlinarith [sq_nonneg (x+y)]
  have hkproj := hs (c+g k+t*g (k-i)+(-1)*c) (g k+t*g (k-i)+1*c)
  have hlproj := hs (a*c+g i+g (k+i)+t*(c+g k)+(-1)*g i+b*c)
    (g (k+i)+t*g k+1*g i+-b*c)
  nlinarith only [h₁,h₂,hkproj,hlproj]

open PowerSeries

private theorem coeff_sparse {f g : PowerSeries ℝ} {a : PowerSeries ℤ}
    (hfg : g * PowerSeries.map (Int.castRingHom ℝ) a = f) (n : ℕ) (S : Finset ℕ)
    (hs : S ⊆ Finset.range (n+1))
    (hzero : ∀ j ≤ n, j ∉ S → coeff j a = 0) :
    coeff n f = ∑ j ∈ S, ((coeff j a : ℤ) : ℝ) * coeff (n-j) g := by
  rw [← hfg, mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_map, Int.coe_castRingHom]
  symm
  apply Finset.sum_subset hs
  intro j hj hnot
  simp [hzero j (by simpa [Nat.lt_succ_iff] using hj) hnot]

private theorem coeff_before {f g : PowerSeries ℝ} {a : PowerSeries ℤ}
    (hfg : g * PowerSeries.map (Int.castRingHom ℝ) a = f) (h0 : coeff 0 a = 1)
    {k : ℕ} (hzero : ∀ j, 0 < j → j < k → coeff j a = 0) {n : ℕ} (hn : n < k) :
    coeff n f = coeff n g := by
  have e := coeff_sparse hfg n {0} (by simp)
    (fun j hj hnot => hzero j (by simp at hnot; omega)
      (by omega))
  simpa [h0] using e

private theorem coeff_at_first {f g : PowerSeries ℝ} {a : PowerSeries ℤ}
    (hfg : g * PowerSeries.map (Int.castRingHom ℝ) a = f) (h0 : coeff 0 a = 1)
    {k : ℕ} (hk : 0 < k) (hzero : ∀ j, 0 < j → j < k → coeff j a = 0) :
    coeff k f = ((coeff k a : ℤ) : ℝ)*coeff 0 g + coeff k g := by
  have e := coeff_sparse hfg k {0,k} (by intro j hj; simp at hj; rcases hj with rfl | rfl <;> simp)
    (fun j hj hnot => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hzero j (by omega) (by omega))
  simpa [h0,hk.ne,hk.ne',add_comm] using e

private theorem coeff_at_second {f g : PowerSeries ℝ} {a : PowerSeries ℤ}
    (hfg : g * PowerSeries.map (Int.castRingHom ℝ) a = f) (h0 : coeff 0 a = 1)
    {k n : ℕ} (hk : 0 < k) (hkn : k < n)
    (hzero : ∀ j, 0 < j → j < n → j ≠ k → coeff j a = 0) :
    coeff n f = ((coeff n a : ℤ) : ℝ)*coeff 0 g + ((coeff k a : ℤ) : ℝ)*coeff (n-k) g + coeff n g := by
  have hn : 0 < n := by omega
  have e := coeff_sparse hfg n {0,k,n} (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl <;> simp [hkn.le])
    (fun j hj hnot => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hzero j (by omega) (by omega) (by tauto))
  simpa [h0,hk.ne,hk.ne',hn.ne,hn.ne',hkn.ne,hkn.ne',add_comm,add_assoc,add_left_comm] using e

private theorem late_test {f g : ℕ → ℝ} (hf : CoefficientContraction f)
    (hg : CoefficientContraction g) {k : ℕ} (hk : 0 < k)
    {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) (hf0 : f 0=c) (hg0 : g 0=c)
    (hfirst : f k = c + g k) {a : ℤ} (hsecond : f (2*k) - g (2*k) = (a:ℝ)*c + g k) :
    c^2+c^3 ≤ 1 := by
  obtain ⟨uz,lz⟩ := schur_second hf hk (hf0 ▸ hc) (hf0 ▸ hc1)
  obtain ⟨uw,lw⟩ := schur_second hg hk (hg0 ▸ hc) (hg0 ▸ hc1)
  have hu := schur_first hf hk
  have hv := schur_first hg hk
  rw [hf0, abs_le] at hu
  rw [hg0, abs_le] at hv
  rw [hf0] at uz lz
  rw [hg0] at uw lw
  exact bound_of_late_coefficient hc hc1 hu.2 (by linarith [hv.1]) hfirst hsecond uz lz uw lw

/-- **Smyth's sharp coefficient bound.** The integral quotient has constant term
one and at least one further nonzero coefficient. Both real Taylor series must
act contractively on finite vectors and have equal positive constant terms. -/
theorem sharp_coefficient_bound {f g : PowerSeries ℝ} {a : PowerSeries ℤ}
    (hf : CoefficientContraction (fun n => coeff n f))
    (hg : CoefficientContraction (fun n => coeff n g))
    (hfg : g * PowerSeries.map (Int.castRingHom ℝ) a = f)
    (ha0 : constantCoeff a = 1) (ha : a ≠ 1)
    (hc : 0 < coeff 0 f) (h0 : coeff 0 g = coeff 0 f) :
    (coeff 0 f)^2 + (coeff 0 f)^3 ≤ 1 := by
  classical
  let c := coeff 0 f
  change c^2+c^3 ≤ 1
  change 0 < c at hc
  change coeff 0 g = c at h0
  have ha0' : coeff 0 a = 1 := by simpa only [coeff_zero_eq_constantCoeff_apply] using ha0
  have hex : ∃ n, 0 < n ∧ coeff n a ≠ 0 := by
    by_contra! hn
    apply ha
    ext n
    rcases n with _ | n
    · simpa using ha0
    · simp [hn _ (Nat.succ_pos n)]
  let k := Nat.find hex
  have hk : 0 < k := (Nat.find_spec hex).1
  have hak : coeff k a ≠ 0 := (Nat.find_spec hex).2
  have hbelow (j : ℕ) (hj : 0 < j) (hjk : j < k) : coeff j a = 0 := by
    by_contra h
    have := Nat.find_min' hex (show 0 < j ∧ coeff j a ≠ 0 from ⟨hj,h⟩)
    omega
  have hsmall (j : ℕ) (hj : j < k) : coeff j f = coeff j g := coeff_before hfg ha0' hbelow hj
  have hu := (abs_le.mp (schur_first hf hk))
  have hv := (abs_le.mp (schur_first hg hk))
  change -(1-c^2) ≤ coeff k f ∧ coeff k f ≤ 1-c^2 at hu
  change -(1-(coeff 0 g)^2) ≤ coeff k g ∧ coeff k g ≤ 1-(coeff 0 g)^2 at hv
  rw [h0] at hv
  have eqk := coeff_at_first hfg ha0' hk hbelow
  rw [h0] at eqk
  by_contra! hn
  have hcut := above_cut hc.le hn
  have hbig : 1-c^2 < c := by nlinarith [sq_nonneg (c-3/4)]
  have hc1 : c < 1 := by
    by_contra! hh
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hh 2
    have he : (coeff k a : ℤ) = 0 := by
      have hh' : (((coeff k a : ℤ) : ℝ))*c = 0 := by linarith [hu.1,hu.2,hv.1,hv.2]
      exact_mod_cast (mul_eq_zero.mp hh').resolve_right hc.ne'
    exact hak he
  have hak' : coeff k a = 1 ∨ coeff k a = -1 := by
    by_contra! he
    have hcases : coeff k a ≤ -2 ∨ 2 ≤ coeff k a := by omega
    rcases hcases with h | h
    · have hr : ((coeff k a : ℤ) : ℝ) ≤ -2 := by exact_mod_cast h
      nlinarith [mul_le_mul_of_nonneg_right hr hc.le, hu.1, hv.2]
    · have hr : (2:ℝ) ≤ ((coeff k a : ℤ) : ℝ) := by exact_mod_cast h
      nlinarith [mul_le_mul_of_nonneg_right hr hc.le, hu.2, hv.1]
  have hfirst : c ≤ 2*(1-c^2) := by
    rcases hak' with h | h <;> rw [h] at eqk <;> norm_num at eqk <;>
      linarith [hu.1,hu.2,hv.1,hv.2]
  -- The first integral coefficient is ±1. For the negative sign exchange
  -- the two series. At index 2k the exchanged coefficient is 1-a₂ₖ.
  by_cases hearly : ∃ l : ℕ, k < l ∧ l < 2*k ∧ coeff l a ≠ 0
  · let l := Nat.find hearly
    obtain ⟨hkl,hl2,hal⟩ := Nat.find_spec hearly
    change k < l at hkl
    change l < 2*k at hl2
    change coeff l a ≠ 0 at hal
    have hb (j : ℕ) (hj : 0 < j) (hjl : j < l) (hjk : j ≠ k) : coeff j a = 0 := by
      rcases lt_or_gt_of_ne hjk with h | h
      · exact hbelow j hj h
      · by_contra hne
        have := Nat.find_min' hearly (show k < j ∧ j < 2*k ∧ coeff j a ≠ 0 from ⟨h,by omega,hne⟩)
        omega
    have eql := coeff_at_second hfg ha0' hk hkl hb
    rw [h0] at eql
    let i := l-k
    have hi : 0 < i := by dsimp [i]; omega
    have hik : i < k := by dsimp [i]; omega
    have hidx : k+i=l := by dsimp [i]; omega
    change coeff l f = ((coeff l a : ℤ):ℝ)*c + ((coeff k a : ℤ):ℝ)*coeff i g + coeff l g at eql
    rcases hak' with h | h
    · rw [h] at eqk eql
      norm_num at eqk eql
      refine not_le_of_gt hn (bound_of_early_coefficient (v:=coeff i g) hc.le hfirst hal ?_)
      refine early_test hf hg hi hik rfl h0 hsmall eqk ?_
      simpa only [hidx] using eql
    · rw [h] at eqk eql
      norm_num at eqk eql
      refine not_le_of_gt hn (bound_of_early_coefficient (v:=coeff i f) hc.le hfirst (neg_ne_zero.mpr hal) ?_)
      refine early_test hg hf hi hik h0 rfl (fun j h => (hsmall j h).symm) (by linarith) ?_
      rw [hidx,hsmall i hik,Int.cast_neg]
      linarith
  · have hb (j : ℕ) (hj : 0 < j) (hj2 : j < 2*k) (hjk : j ≠ k) : coeff j a = 0 := by
      rcases lt_or_gt_of_ne hjk with h | h
      · exact hbelow j hj h
      · by_contra hne
        exact hearly ⟨j,h,hj2,hne⟩
    have eql := coeff_at_second hfg ha0' hk (show k < 2*k by omega) hb
    rw [show 2*k-k = k by omega, h0] at eql
    rcases hak' with h | h
    · rw [h] at eqk eql
      norm_num at eqk eql
      apply not_le_of_gt hn (late_test hf hg hk hc.le hc1 rfl h0 eqk (a:=coeff (2*k) a) ?_)
      linarith
    · rw [h] at eqk eql
      norm_num at eqk eql
      apply not_le_of_gt hn (late_test hg hf hk hc.le hc1 h0 rfl (by linarith)
        (a:=1-coeff (2*k) a) ?_)
      push_cast
      linarith

end Smyth
