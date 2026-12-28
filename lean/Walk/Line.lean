import Walk.Main

/-! The statements on the line. -/

namespace Walk

open Real Set MeasureTheory ProbabilityTheory

variable {μ : ℝ → Measure ℝ} (h : IsSymmSemigroup μ) {p : ℝ}
include h

/-- Both bounds between two times. -/
theorem moment_bounds (h1 : 1 ≤ p) (h2 : p < 2) (hi : Integrable (fun x => |x| ^ p) (μ 1)) (hG : ¬ IsGaussian (μ 1)) {k l : ℝ} (hk : 0 < k) (hkl : k < l) :
    (l / k) ^ (p / 2) * ∫ x, |x| ^ p ∂μ k < ∫ x, |x| ^ p ∂μ l ∧ ∫ x, |x| ^ p ∂μ l < l / k * ∫ x, |x| ^ p ∂μ k := by
  have h0 : 0 < p := by linarith
  have hl := hk.trans hkl
  have hf := lintegral_ofReal_ne_top (fun x => by positivity) hi
  have hfk := lintegral_ne_top h h0 h2 hf hk
  have hfl := lintegral_ne_top h h0 h2 hf hl
  have hm : Measurable fun x : ℝ => |x| ^ p := by fun_prop
  constructor
  · have := lt_of_lintegral_lt (a := k ^ (-(p / 2))) (b := l ^ (-(p / 2))) hm (fun x => by positivity) (by positivity) (by positivity) hfk hfl (lintegral_lt h h1 h2 hf hG hk hkl)
    rw [rpow_neg hk.le, rpow_neg hl.le, inv_mul_lt_iff₀ (by positivity)] at this
    rw [div_rpow hl.le hk.le, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have h3 := mul_lt_mul_of_pos_left this (rpow_pos_of_pos hl (p / 2))
    have h4 : l ^ (p / 2) * (k ^ (p / 2) * ((l ^ (p / 2))⁻¹ * ∫ x, |x| ^ p ∂μ l)) = (∫ x, |x| ^ p ∂μ l) * k ^ (p / 2) := by
      have := (rpow_pos_of_pos hl (p / 2)).ne'; field_simp
    rwa [h4] at h3
  · have := lintegral_lt_linear h h0 h2 hf hG hk hkl
    have := lt_of_lintegral_lt (a := 1) (b := l / k) hm (fun x => by positivity) zero_le_one (by positivity) hfl hfk (by rwa [ENNReal.ofReal_one, one_mul])
    rwa [one_mul] at this

/-- **Main theorem.** For a symmetric convolution semigroup on the line, `E|Y_t|^p / t^(p/2)` is strictly increasing in `t`, for `1 ≤ p < 2`, unless it is Gaussian. -/
theorem strictMonoOn_moment (h1 : 1 ≤ p) (h2 : p < 2) (hi : Integrable (fun x => |x| ^ p) (μ 1)) (hG : ¬ IsGaussian (μ 1)) :
    StrictMonoOn (fun t => (∫ x, |x| ^ p ∂μ t) / t ^ (p / 2)) (Ioi 0) := by
  intro k hk l hl hkl
  have hk : 0 < k := hk
  have hl : 0 < l := hl
  have := (moment_bounds h h1 h2 hi hG hk hkl).1
  rw [div_rpow hl.le hk.le, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at this
  beta_reduce
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith

/-- The first moment: the case `p = 1`. -/
theorem strictMonoOn_first_moment (hi : Integrable (fun x => x) (μ 1)) (hG : ¬ IsGaussian (μ 1)) :
    StrictMonoOn (fun t => (∫ x, |x| ∂μ t) / √t) (Ioi 0) := by
  have := strictMonoOn_moment h le_rfl one_lt_two (by simpa using hi.abs) hG
  simpa [sqrt_eq_rpow] using this

/-- For a Gaussian semigroup the quotient does not depend on the time. -/
theorem moment_of_isGaussian (hG : IsGaussian (μ 1)) {t : ℝ} (ht : 0 < t) : (∫ x, |x| ^ p ∂μ t) / t ^ (p / 2) = ∫ x, |x| ^ p ∂μ 1 := by
  rw [eq_map_of_isGaussian h hG ht, integral_map (by fun_prop) (by fun_prop : Measurable fun x : ℝ => |x| ^ p).aestronglyMeasurable]
  have : ∀ x : ℝ, |√t * x| ^ p = t ^ (p / 2) * |x| ^ p := fun x => by
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg t), mul_rpow (sqrt_nonneg t) (abs_nonneg x), sqrt_eq_rpow, ← rpow_mul ht.le]; congr 2; ring
  simp_rw [this]
  rw [integral_const_mul, mul_div_cancel_left₀ _ (rpow_pos_of_pos ht _).ne']

/-- Equality at two times happens only for the Gaussian. -/
theorem moment_eq_iff (h1 : 1 ≤ p) (h2 : p < 2) (hi : Integrable (fun x => |x| ^ p) (μ 1)) {k l : ℝ} (hk : 0 < k) (hkl : k < l) :
    (∫ x, |x| ^ p ∂μ k) / k ^ (p / 2) = (∫ x, |x| ^ p ∂μ l) / l ^ (p / 2) ↔ IsGaussian (μ 1) := by
  constructor
  · intro he; by_contra hG
    exact (strictMonoOn_moment h h1 h2 hi hG (mem_Ioi.2 hk) (mem_Ioi.2 (hk.trans hkl)) hkl).ne he
  · intro hG; rw [moment_of_isGaussian h hG hk, moment_of_isGaussian h hG (hk.trans hkl)]

end Walk
