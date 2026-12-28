import Walk.Moment
import Walk.Mix

/-! The growth theorem on the line. -/

namespace Walk

open Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal

section exponents
variable {ψ : ℝ → ℝ} {p : ℝ}

lemma mom_le (hψ : IsExponent ψ) (l : ℝ) : mom p ψ l ≤ ENNReal.ofReal (max 1 l) * mom p ψ 1 := by
  have := hψ.cont.measurable
  rw [mom, mom, ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_
  rw [← ENNReal.ofReal_mul (by positivity), one_mul, ← mul_div_assoc]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
  have h0 := hψ.nonneg t
  have h1 := exp_le_one_iff.2 (neg_nonpos.2 h0)
  rcases le_total l 1 with h | h
  · rw [max_eq_left h, one_mul]
    have := exp_le_exp.2 (show -(ψ t) ≤ -(l * ψ t) by nlinarith)
    linarith
  · rw [max_eq_right h]
    have := one_add_mul_self_le_rpow_one_add (s := exp (-ψ t) - 1) (by linarith [exp_pos (-ψ t)]) h
    rw [add_sub_cancel, ← exp_mul, show -ψ t * l = -(l * ψ t) by ring] at this
    linarith

/-- `mom` grows more slowly than linearly. -/
lemma mom_lt_linear (hψ : IsExponent ψ) {k l : ℝ} (hk : 0 < k) (hkl : k < l) (hfin : mom p ψ k ≠ ∞) {b : ℝ} (hb : 0 < b) (hψb : 0 < ψ b) :
    mom p ψ l < ENNReal.ofReal (l / k) * mom p ψ k := by
  have := hψ.cont.measurable
  have hl := hk.trans hkl
  have key : ∀ t, 0 ≤ 1 - exp (-(k * ψ t)) := fun t => by
    have := exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hk.le (hψ.nonneg t))); linarith
  have hlk : 1 < l / k := (one_lt_div hk).2 hkl
  have e : ∀ t, exp (-(l * ψ t)) = (1 + (exp (-(k * ψ t)) - 1)) ^ (l / k) := fun t => by
    rw [add_sub_cancel, ← exp_mul]; congr 1; field_simp
  have hle : ∀ t, 1 - exp (-(l * ψ t)) ≤ l / k * (1 - exp (-(k * ψ t))) := fun t => by
    have := one_add_mul_self_le_rpow_one_add (s := exp (-(k * ψ t)) - 1) (by linarith [exp_pos (-(k * ψ t))]) hlk.le
    rw [← e] at this; linarith
  have hlt : ∀ t, 0 < ψ t → 1 - exp (-(l * ψ t)) < l / k * (1 - exp (-(k * ψ t))) := fun t ht => by
    have h1 : exp (-(k * ψ t)) < 1 := exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos hk ht))
    have := one_add_mul_self_lt_rpow_one_add (s := exp (-(k * ψ t)) - 1) (by linarith [exp_pos (-(k * ψ t))]) (by linarith) hlk
    rw [← e] at this; linarith
  have hfl : mom p ψ l ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := l / k)) hfin) ?_
    rw [mom, mom, ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_div_assoc]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hle t) (by positivity))
  rw [mom] at hfl
  rw [mom, mom, ← lintegral_const_mul _ (by fun_prop)]
  have ho : IsOpen (Ioi 0 ∩ {t | 0 < ψ t}) := isOpen_Ioi.inter (isOpen_lt continuous_const hψ.cont)
  refine lintegral_strict_mono_of_ae_le_of_ae_lt_on (by fun_prop) hfl ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t (ht : 0 < t) => ?_))
    (s := Ioi 0 ∩ {t | 0 < ψ t}) ?_ (.of_forall fun t (ht : t ∈ Ioi 0 ∩ {t | 0 < ψ t}) => ?_)
  · beta_reduce
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_div_assoc]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hle t) (by positivity))
  · rw [Measure.restrict_apply ho.measurableSet, inter_eq_left.2 inter_subset_left]
    exact (ho.measure_pos volume ⟨b, hb, hψb⟩).ne'
  · have ht0 : 0 < t := ht.1
    have h1 : 0 < 1 - exp (-(k * ψ t)) := by have := exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos hk ht.2)); linarith
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_div_assoc]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (div_lt_div_of_pos_right (hlt t ht.2) (by positivity))

lemma exists_ratio_lt (hψ : IsExponent ψ) (hev : ∀ t, ψ (-t) = ψ t) (h : ¬ ∀ t, ψ t = ψ 1 * t ^ 2) : ∃ a b, 0 < a ∧ 0 < b ∧ √(ψ a) / a < √(ψ b) / b := by
  by_contra! hc
  have hr : ∀ t, 0 < t → ψ t = ψ 1 * t ^ 2 := fun t ht => by
    have e : √(ψ t) / t = √(ψ 1) / 1 := le_antisymm (hc 1 t one_pos ht) (hc t 1 ht one_pos)
    rw [div_one, div_eq_iff ht.ne'] at e
    rw [← sq_sqrt (hψ.nonneg t), e, mul_pow, sq_sqrt (hψ.nonneg 1)]
  have h0 : ψ 0 = 0 := by
    have h1 : Filter.Tendsto (fun t : ℝ => ψ 1 * t ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have : Continuous fun t : ℝ => ψ 1 * t ^ 2 := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique ((hψ.cont.tendsto 0).mono_left nhdsWithin_le_nhds) (h1.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht using (hr t ht).symm
  refine h fun t => ?_
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have := hr (-t) (neg_pos.2 ht); rw [hev] at this; rw [this]; ring
  · simp [h0]
  · exact hr t ht

end exponents

section semigroup
variable {μ : ℝ → Measure ℝ} (h : IsSymmSemigroup μ) {p : ℝ}
include h

lemma isExponent_expo : IsExponent (expo μ) := ⟨continuous_expo h, expo_nonneg h, sqrt_expo_add_le h⟩

lemma lintegral_eq_mom (h0 : 0 < p) (h2 : p < 2) {l : ℝ} (hl : 0 < l) :
    ENNReal.ofReal (cosConst p) * ∫⁻ x, ENNReal.ofReal (|x| ^ p) ∂μ l = mom p (expo μ) l := by
  have := h.prob l hl
  rw [lintegral_abs_rpow_cf h0 h2, mom]
  refine lintegral_congr fun t => ?_
  rw [cf_eq_exp h hl]

lemma lintegral_ne_top (h0 : 0 < p) (h2 : p < 2) (hf : ∫⁻ x, ENNReal.ofReal (|x| ^ p) ∂μ 1 ≠ ∞) {l : ℝ} (hl : 0 < l) :
    ∫⁻ x, ENNReal.ofReal (|x| ^ p) ∂μ l ≠ ∞ := by
  have hc : ENNReal.ofReal (cosConst p) ≠ 0 := by simpa using cosConst_pos h0 h2
  have h1 : mom p (expo μ) 1 ≠ ∞ := by rw [← lintegral_eq_mom h h0 h2 one_pos]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf
  have h3 : mom p (expo μ) l ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1) (mom_le (isExponent_expo h) l)
  rw [← lintegral_eq_mom h h0 h2 hl] at h3
  exact ne_top_of_mul hc h3

/-- The law at time `1` is Gaussian exactly when the exponent is a multiple of `t²`. -/
lemma isGaussian_iff : IsGaussian (μ 1) ↔ ∀ t, expo μ t = expo μ 1 * t ^ 2 := by
  have := h.prob 1 one_pos
  have hcf : ∀ t, charFun (μ 1) t = ((exp (-expo μ t) : ℝ) : ℂ) := fun t => by
    rw [charFun_eq_cf (h.symm 1 one_pos), cf_eq_exp h one_pos, one_mul]
  constructor
  · intro hg
    have e : ∀ t, exp (-expo μ t) = exp (-((Var[id; μ 1] : ℝ) * t ^ 2 / 2)) := fun t => by
      have h1 := hcf t
      rw [hg.eq_gaussianReal, charFun_gaussianReal] at h1
      have h2 := congrArg norm h1
      rw [Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le] at h2
      rw [← h2]; congr 1
      simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      have : ((((Var[id; μ 1]).toNNReal : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2).re = Var[id; μ 1] * t ^ 2 / 2 := by
        rw [Real.coe_toNNReal _ (variance_nonneg _ _)]
        rw [show (((Var[id; μ 1] : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) = ((Var[id; μ 1] * t ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
      rw [this]; ring
    have e' : ∀ t, expo μ t = Var[id; μ 1] * t ^ 2 / 2 := fun t => by have := exp_injective (e t); linarith
    intro t; rw [e' t, e' 1]; ring
  · intro hq
    have hs : 0 ≤ 2 * expo μ 1 := by have := expo_nonneg h 1; linarith
    have : μ 1 = gaussianReal 0 (2 * expo μ 1).toNNReal := by
      refine Measure.ext_of_charFun (funext fun t => ?_)
      rw [hcf, charFun_gaussianReal, hq t, Real.coe_toNNReal _ hs]
      push_cast; congr 1; ring
    rw [this]; infer_instance

lemma exists_ratio_lt_of_not_isGaussian (hG : ¬ IsGaussian (μ 1)) :
    ∃ a b, 0 < a ∧ 0 < b ∧ √(expo μ a) / a < √(expo μ b) / b :=
  exists_ratio_lt (isExponent_expo h) expo_neg fun hq => hG ((isGaussian_iff h).2 hq)

/-- The growth theorem in `ℝ≥0∞`. -/
theorem lintegral_lt (h1 : 1 ≤ p) (h2 : p < 2) (hf : ∫⁻ x, ENNReal.ofReal (|x| ^ p) ∂μ 1 ≠ ∞) (hG : ¬ IsGaussian (μ 1)) {k l : ℝ} (hk : 0 < k) (hkl : k < l) :
    ENNReal.ofReal (k ^ (-(p / 2))) * ∫⁻ x, ENNReal.ofReal (|x| ^ p) ∂μ k < ENNReal.ofReal (l ^ (-(p / 2))) * ∫⁻ x, ENNReal.ofReal (|x| ^ p) ∂μ l := by
  have h0 : 0 < p := by linarith
  obtain ⟨a, b, ha, hb, hab⟩ := exists_ratio_lt_of_not_isGaussian h hG
  have hc : ENNReal.ofReal (cosConst p) ≠ 0 := by simpa using cosConst_pos h0 h2
  have hfin : mom p (expo μ) k ≠ ∞ := by
    rw [← lintegral_eq_mom h h0 h2 hk]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_ne_top h h0 h2 hf hk)
  have key := mom_lt h1 h2 (isExponent_expo h) hk hkl hfin ha hb hab
  rw [← lintegral_eq_mom h h0 h2 hk, ← lintegral_eq_mom h h0 h2 (hk.trans hkl), mul_left_comm, mul_left_comm (ENNReal.ofReal (l ^ _))] at key
  exact (ENNReal.mul_lt_mul_iff_right hc ENNReal.ofReal_ne_top).1 key

theorem lintegral_lt_linear (h0 : 0 < p) (h2 : p < 2) (hf : ∫⁻ x, ENNReal.ofReal (|x| ^ p) ∂μ 1 ≠ ∞) (hG : ¬ IsGaussian (μ 1)) {k l : ℝ} (hk : 0 < k) (hkl : k < l) :
    ∫⁻ x, ENNReal.ofReal (|x| ^ p) ∂μ l < ENNReal.ofReal (l / k) * ∫⁻ x, ENNReal.ofReal (|x| ^ p) ∂μ k := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_ratio_lt_of_not_isGaussian h hG
  have hc : ENNReal.ofReal (cosConst p) ≠ 0 := by simpa using cosConst_pos h0 h2
  have hfin : mom p (expo μ) k ≠ ∞ := by
    rw [← lintegral_eq_mom h h0 h2 hk]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_ne_top h h0 h2 hf hk)
  have hb' : 0 < expo μ b := by
    have : 0 < √(expo μ b) / b := lt_of_le_of_lt (by positivity) hab
    exact sqrt_pos.1 ((div_pos_iff_of_pos_right hb).1 this)
  have key := mom_lt_linear (isExponent_expo h) hk hkl hfin hb hb'
  rw [← lintegral_eq_mom h h0 h2 hk, ← lintegral_eq_mom h h0 h2 (hk.trans hkl), mul_left_comm] at key
  exact (ENNReal.mul_lt_mul_iff_right hc ENNReal.ofReal_ne_top).1 key

/-- If the law at time `1` is Gaussian, the law at time `l` is its dilation by `√l`. -/
lemma eq_map_of_isGaussian (hG : IsGaussian (μ 1)) {l : ℝ} (hl : 0 < l) : μ l = (μ 1).map (fun x => √l * x) := by
  have := h.prob l hl; have := h.prob 1 one_pos
  have : IsProbabilityMeasure ((μ 1).map fun x => √l * x) := inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_map_mul, charFun_eq_cf (h.symm l hl), charFun_eq_cf (h.symm 1 one_pos), cf_eq_exp h hl, cf_eq_exp h one_pos,
    (isGaussian_iff h).1 hG t, (isGaussian_iff h).1 hG (√l * t), mul_pow, sq_sqrt hl.le]
  congr 3; ring

end semigroup

lemma lintegral_ofReal_ne_top {E : Type*} [MeasurableSpace E] {μ : Measure E} {f : E → ℝ} (h0 : ∀ x, 0 ≤ f x) (hi : Integrable f μ) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≠ ∞ := by
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall h0)]; exact ENNReal.ofReal_ne_top

lemma lt_of_lintegral_lt {E : Type*} [MeasurableSpace E] {μ ν : Measure E} {f : E → ℝ} (hm : Measurable f) (h0 : ∀ x, 0 ≤ f x) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≠ ∞) (hf' : ∫⁻ x, ENNReal.ofReal (f x) ∂ν ≠ ∞)
    (h : ENNReal.ofReal a * ∫⁻ x, ENNReal.ofReal (f x) ∂μ < ENNReal.ofReal b * ∫⁻ x, ENNReal.ofReal (f x) ∂ν) : a * ∫ x, f x ∂μ < b * ∫ x, f x ∂ν := by
  have e : ∀ ρ : Measure E, ∫ x, f x ∂ρ = (∫⁻ x, ENNReal.ofReal (f x) ∂ρ).toReal := fun ρ =>
    integral_eq_lintegral_of_nonneg_ae (.of_forall h0) hm.aestronglyMeasurable
  have := (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf')).2 h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, ← e, ← e] at this

end Walk
