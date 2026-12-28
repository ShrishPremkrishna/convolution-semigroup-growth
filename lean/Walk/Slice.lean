import Walk.Semigroup

/-! For a proper open additive semigroup `A`, `r ∫_{(0,∞) \ A} exp (-(r t)²) dt` is strictly increasing in `r`. -/

namespace Walk

open Real Set MeasureTheory

lemma hasDerivAt_exp_sq_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s => exp (-(f s) ^ 2)) (-(2 * f x) * exp (-(f x) ^ 2) * f') x := by
  have := HasDerivAt.comp x (hasDerivAt_exp_sq (f x)) hf
  exact this

lemma integrable_exp_mul {r : ℝ} (hr : 0 < r) : Integrable fun t : ℝ => exp (-(r * t) ^ 2) := by
  have := integrable_exp_neg_mul_sq (b := r ^ 2) (by positivity)
  refine this.congr (.of_forall fun t => ?_); beta_reduce; congr 1; ring

lemma hasDerivAt_slice (A : Set ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r => ∫ t in A, r * exp (-(r * t) ^ 2)) (∫ t in A, ker (r * t)) r := by
  have hd : ∀ t s : ℝ, HasDerivAt (fun r => r * exp (-(r * t) ^ 2)) (ker (s * t)) s := by
    intro t s
    have h1 : HasDerivAt (fun r : ℝ => r * t) t s := by simpa using (hasDerivAt_id s).mul_const t
    have h2 : HasDerivAt (fun r : ℝ => exp (-(r * t) ^ 2)) (-(2 * (s * t)) * exp (-(s * t) ^ 2) * t) s := hasDerivAt_exp_sq_comp h1
    refine HasDerivAt.congr_deriv ((hasDerivAt_id s).mul h2) ?_
    simp only [id, ker]; ring
  have hb : Integrable (fun t : ℝ => (1 + 8 * r ^ 2 * t ^ 2) * exp (-(r / 2 * t) ^ 2)) := by
    have h0 := integrable_exp_mul (half_pos hr)
    have h2 := ((integrable_pow_mul_exp 2).comp_mul_left' (half_pos hr).ne').const_mul (8 * r ^ 2 * (r / 2)⁻¹ ^ 2)
    refine (h0.add h2).congr (.of_forall fun t => ?_)
    simp only [Pi.add_apply]; field_simp
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds r (half_pos hr))
    (.of_forall fun s => (by fun_prop : Continuous fun t : ℝ => s * exp (-(s * t) ^ 2)).aestronglyMeasurable)
    ((integrable_exp_mul hr).const_mul r).integrableOn
    (by unfold ker; exact (by fun_prop : Continuous fun t : ℝ => (1 - 2 * (r * t) ^ 2) * exp (-(r * t) ^ 2)).aestronglyMeasurable)
    (.of_forall fun t s hs => ?_) hb.integrableOn (.of_forall fun t s _ => hd t s)).2
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
  have hs1 : r / 2 ≤ s := by linarith [hs.1]
  have hs2 : s ≤ 2 * r := by linarith [hs.2]
  rw [ker, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  have h3 : (s * t) ^ 2 ≤ 4 * r ^ 2 * t ^ 2 := by
    have : s ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ (by linarith) hs2 2
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg t)]
  have h4 : (r / 2 * t) ^ 2 ≤ (s * t) ^ 2 := by
    have : (r / 2) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by linarith) hs1 2
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg t)]
  refine mul_le_mul ?_ (exp_le_exp.2 (neg_le_neg h4)) (exp_pos _).le (by positivity)
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (s * t), sq_nonneg (r * t)]

lemma integral_ker_mul_neg {A : Set ℝ} (hA : IsOpen A) (hpos : A ⊆ Ioi 0) (hne : A.Nonempty)
    (hadd : ∀ a ∈ A, ∀ b ∈ A, a + b ∈ A) (hprop : A ≠ Ioi 0) {r : ℝ} (hr : 0 < r) : ∫ t in A, ker (r * t) < 0 := by
  set B : Set ℝ := (fun y => r⁻¹ * y) ⁻¹' A
  have hmem : ∀ t, r * t ∈ B ↔ t ∈ A := fun t => by simp [B, hr.ne']
  have hB : ∫ y in B, ker y < 0 := by
    refine integral_ker_neg (hA.preimage (by fun_prop)) (fun y hy => ?_) ?_ (fun a ha b hb => ?_) fun h => hprop (hpos.antisymm fun t ht => ?_)
    · have : 0 < r⁻¹ * y := hpos hy
      exact (mul_pos_iff_of_pos_left (inv_pos.2 hr)).1 this
    · obtain ⟨a, ha⟩ := hne; exact ⟨r * a, (hmem a).2 ha⟩
    · simp only [B, mem_preimage, mul_add]; exact hadd _ ha _ hb
    · rw [← hmem, h]; exact mul_pos hr ht
  have e : ∫ t in A, ker (r * t) = r⁻¹ * ∫ y in B, ker y := by
    rw [← integral_indicator hA.measurableSet, ← integral_indicator (hA.preimage (by fun_prop) : IsOpen B).measurableSet]
    have := Measure.integral_comp_mul_left (B.indicator ker) r
    rw [abs_of_pos (inv_pos.2 hr), smul_eq_mul] at this
    rw [← this]
    refine integral_congr_ae (.of_forall fun t => ?_)
    beta_reduce
    by_cases hy : t ∈ A
    · rw [indicator_of_mem hy, indicator_of_mem ((hmem t).2 hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy ((hmem t).1 h))]
  rw [e]; exact mul_neg_of_pos_of_neg (inv_pos.2 hr) hB

lemma integral_slice_Ioi {r : ℝ} (hr : 0 < r) : ∫ t in Ioi 0, r * exp (-(r * t) ^ 2) = √π / 2 := by
  have h := integral_comp_mul_left_Ioi (fun y : ℝ => exp (-y ^ 2)) 0 hr
  have h2 := integral_gaussian_Ioi 1
  simp only [mul_zero, neg_mul, one_mul, div_one, smul_eq_mul] at h h2
  rw [integral_const_mul, h, h2]; field_simp

/-- The mass of the complement of a semigroup under a centred Gaussian density grows as the Gaussian narrows. -/
theorem slice_lt {A : Set ℝ} (hA : IsOpen A) (hpos : A ⊆ Ioi 0) (hne : A.Nonempty)
    (hadd : ∀ a ∈ A, ∀ b ∈ A, a + b ∈ A) (hprop : A ≠ Ioi 0) {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    ∫ t in Ioi 0 \ A, r * exp (-(r * t) ^ 2) < ∫ t in Ioi 0 \ A, s * exp (-(s * t) ^ 2) := by
  have hanti : StrictAntiOn (fun r => ∫ t in A, r * exp (-(r * t) ^ 2)) (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun r hr => (hasDerivAt_slice A hr).continuousAt.continuousWithinAt) fun r hr => ?_
    rw [interior_Ioi] at hr
    rw [(hasDerivAt_slice A hr).deriv]; exact integral_ker_mul_neg hA hpos hne hadd hprop hr
  have h := hanti (mem_Ioi.2 hr) (mem_Ioi.2 (hr.trans hrs)) hrs
  have hs := hr.trans hrs
  rw [setIntegral_sdiff hA.measurableSet ((integrable_exp_mul hr).const_mul r).integrableOn hpos,
    setIntegral_sdiff hA.measurableSet ((integrable_exp_mul hs).const_mul s).integrableOn hpos]
  have hc := integral_slice_Ioi hr
  have hc' := integral_slice_Ioi hs
  beta_reduce at h
  linarith

end Walk
