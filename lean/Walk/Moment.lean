import Walk.Exponent

/-! `c_p E|X|^p = ∫_0^∞ (1 - E cos (t X)) t^(-1-p) dt` for `0 < p < 2`. -/

namespace Walk

open Real Set MeasureTheory
open scoped ENNReal

noncomputable def cosConst (p : ℝ) : ℝ := ∫ t in Ioi 0, (1 - cos t) / t ^ (1 + p)

variable {p : ℝ}

lemma integrable_cosConst (h0 : 0 < p) (h2 : p < 2) : IntegrableOn (fun t : ℝ => (1 - cos t) / t ^ (1 + p)) (Ioi 0) := by
  have hm : Measurable fun t : ℝ => (1 - cos t) / t ^ (1 + p) := by fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hi : IntegrableOn (fun t : ℝ => t ^ (1 - p)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine hi.mono' hm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun t ht => ?_))
    have ht0 := ht.1
    rw [norm_div, Real.norm_of_nonneg (by linarith [cos_le_one t]), Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity), ← rpow_add ht0]
    rw [show 1 - p + (1 + p) = 2 by ring, rpow_two]
    nlinarith [one_sub_sq_div_two_le_cos (x := t), sq_nonneg t]
  · have hi := (integrableOn_Ioi_rpow_of_lt (show -(1 + p) < -1 by linarith) one_pos).const_mul 2
    refine hi.mono' hm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t (ht : 1 < t) => ?_))
    have ht0 : 0 < t := by linarith
    rw [norm_div, Real.norm_of_nonneg (by linarith [cos_le_one t]), Real.norm_of_nonneg (by positivity), rpow_neg ht0.le, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith [neg_one_le_cos t]) (by positivity)

lemma cosConst_pos (h0 : 0 < p) (h2 : p < 2) : 0 < cosConst p := by
  rw [cosConst, setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t (ht : 0 < t) =>
    div_nonneg (by linarith [cos_le_one t]) (by positivity))) (integrable_cosConst h0 h2)]
  refine lt_of_lt_of_le (by simp : (0 : ℝ≥0∞) < volume (Ioo (0 : ℝ) 1)) (measure_mono fun t ht => ⟨?_, ht.1⟩)
  have h1 : cos t < 1 := by
    rw [← cos_zero]; exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [ht.2, pi_gt_three]) ht.1
  exact (div_pos (by linarith) (rpow_pos_of_pos ht.1 _)).ne'

lemma integral_cos_mul (h0 : 0 < p) (a : ℝ) : ∫ t in Ioi 0, (1 - cos (t * a)) / t ^ (1 + p) = cosConst p * |a| ^ p := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [zero_rpow h0.ne']
  have ha' := abs_pos.2 ha
  have h := integral_comp_mul_left_Ioi (fun t : ℝ => (1 - cos t) / t ^ (1 + p)) 0 ha'
  rw [mul_zero, smul_eq_mul] at h
  have e : ∫ t in Ioi 0, (1 - cos (t * a)) / t ^ (1 + p) = ∫ t in Ioi 0, |a| ^ (1 + p) * ((1 - cos (|a| * t)) / (|a| * t) ^ (1 + p)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    have hc : cos (|a| * t) = cos (t * a) := by
      rw [← cos_abs (t * a), abs_mul, abs_of_pos ht, mul_comm]
    rw [hc, mul_rpow ha'.le ht.le]
    have := rpow_pos_of_pos ha' (1 + p); have := rpow_pos_of_pos ht (1 + p); field_simp
  rw [e, integral_const_mul, h, rpow_add ha', rpow_one, cosConst]; field_simp

/-- The moment formula for any s-finite measure. -/
lemma lintegral_abs_rpow (h0 : 0 < p) (h2 : p < 2) (μ : Measure ℝ) [SFinite μ] :
    ENNReal.ofReal (cosConst p) * ∫⁻ x, ENNReal.ofReal (|x| ^ p) ∂μ =
      ∫⁻ t in Ioi 0, ∫⁻ x, ENNReal.ofReal ((1 - cos (t * x)) / t ^ (1 + p)) ∂μ := by
  have hm : Measurable fun z : ℝ × ℝ => ENNReal.ofReal ((1 - cos (z.1 * z.2)) / z.1 ^ (1 + p)) := by fun_prop
  rw [lintegral_lintegral_swap hm.aemeasurable, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_mul (cosConst_pos h0 h2).le, ← integral_cos_mul h0 x]
  refine ofReal_integral_eq_lintegral_ofReal ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t (ht : 0 < t) =>
    div_nonneg (by linarith [cos_le_one (t * x)]) (by positivity)))
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · refine not_imp_comm.1 integral_undef ?_
    rw [integral_cos_mul h0]; exact (mul_pos (cosConst_pos h0 h2) (rpow_pos_of_pos (abs_pos.2 hx) _)).ne'

lemma lintegral_abs_rpow_cf (h0 : 0 < p) (h2 : p < 2) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ENNReal.ofReal (cosConst p) * ∫⁻ x, ENNReal.ofReal (|x| ^ p) ∂μ = ∫⁻ t in Ioi 0, ENNReal.ofReal ((1 - cf μ t) / t ^ (1 + p)) := by
  rw [lintegral_abs_rpow h0 h2]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  have hi : Integrable (fun x => (1 - cos (t * x)) / t ^ (1 + p)) μ := ((integrable_const 1).sub (integrable_cos μ t)).div_const _
  rw [one_sub_cf, ← integral_div, ofReal_integral_eq_lintegral_ofReal hi
    (.of_forall fun x => div_nonneg (by linarith [cos_le_one (t * x)]) (by positivity))]

end Walk
