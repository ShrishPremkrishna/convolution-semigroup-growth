import Walk.Line

/-! An instance: the compound Poisson laws of a finite symmetric jump measure on the line. -/

namespace Walk

open Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal Nat

/-- The `n`-fold convolution power. -/
noncomputable def convPow (ν : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => convPow ν n ∗ ν

/-- The law of the sum of a Poisson number of independent jumps: `exp (-ν(ℝ)) ∑ ν^{∗n} / n!`. -/
noncomputable def compoundPoisson (ν : Measure ℝ) : Measure ℝ :=
  Measure.sum fun n => ENNReal.ofReal (exp (-ν.real univ) / n !) • convPow ν n

variable (ν : Measure ℝ) [IsFiniteMeasure ν]

instance isFiniteMeasure_convPow (n : ℕ) : IsFiniteMeasure (convPow ν n) := by
  induction n with
  | zero => rw [convPow]; infer_instance
  | succ n ih => rw [convPow]; infer_instance

lemma charFun_convPow (n : ℕ) (t : ℝ) : charFun (convPow ν n) t = charFun ν t ^ n := by
  induction n with
  | zero => simp [convPow]
  | succ n ih => rw [convPow, charFun_conv, ih, pow_succ]

lemma convPow_univ (n : ℕ) : convPow ν n univ = ν univ ^ n := by
  induction n with
  | zero => simp [convPow]
  | succ n ih =>
    rw [convPow, Measure.conv, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, ← univ_prod_univ, Measure.prod_prod, ih, pow_succ]

instance isProbabilityMeasure_compoundPoisson : IsProbabilityMeasure (compoundPoisson ν) := by
  constructor
  rw [compoundPoisson, Measure.sum_apply _ MeasurableSet.univ]
  have hm : ν univ = ENNReal.ofReal (ν.real univ) := (ofReal_measureReal (measure_ne_top _ _)).symm
  have h0 : 0 ≤ ν.real univ := measureReal_nonneg
  have hs : HasSum (fun n : ℕ => exp (-ν.real univ) / n ! * ν.real univ ^ n) 1 := by
    have := (NormedSpace.expSeries_div_hasSum_exp (ν.real univ)).mul_left (exp (-ν.real univ))
    rw [← exp_eq_exp_ℝ, ← exp_add, neg_add_cancel, exp_zero] at this
    refine this.congr_fun fun n => ?_
    ring
  have e : ∀ n : ℕ, (ENNReal.ofReal (exp (-ν.real univ) / n !) • convPow ν n) univ = ENNReal.ofReal (exp (-ν.real univ) / n ! * ν.real univ ^ n) := fun n => by
    rw [smul_apply, smul_eq_mul, convPow_univ, hm, ← ENNReal.ofReal_pow h0, ← ENNReal.ofReal_mul (by positivity)]
  simp_rw [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable, hs.tsum_eq, ENNReal.ofReal_one]

lemma charFun_compoundPoisson (t : ℝ) : charFun (compoundPoisson ν) t = Complex.exp (charFun ν t - ν.real univ) := by
  have hi : Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I)) (compoundPoisson ν) := by
    refine Integrable.of_bound (by fun_prop) 1 (.of_forall fun x => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have h1 := hasSum_integral_measure hi
  have h2 := (NormedSpace.expSeries_div_hasSum_exp (charFun ν t)).mul_left (Complex.exp (-(ν.real univ : ℂ)))
  rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_add, neg_add_eq_sub] at h2
  rw [charFun_apply_real]
  refine HasSum.unique h1 (h2.congr_fun fun n => ?_)
  rw [integral_smul_measure, ← charFun_apply_real, charFun_convPow, ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  push_cast; ring

section semigroup
variable {ν}

lemma charFun_compoundPoisson_smul {l : ℝ} (hl : 0 < l) (t : ℝ) :
    charFun (compoundPoisson (ENNReal.ofReal l • ν)) t = Complex.exp (l * (charFun ν t - ν.real univ)) := by
  have : IsFiniteMeasure (ENNReal.ofReal l • ν) := ν.smul_finite ENNReal.ofReal_ne_top
  rw [charFun_compoundPoisson, charFun_apply_real, integral_smul_measure, ← charFun_apply_real, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hl.le, Complex.real_smul]
  push_cast; congr 1; ring

omit [IsFiniteMeasure ν] in
lemma charFun_neg_of_symm (hs : ν.map (fun x => -x) = ν) (t : ℝ) : charFun ν (-t) = charFun ν t := by
  have := charFun_map_mul (μ := ν) (-1) t
  simp only [neg_mul, one_mul] at this
  rw [← this, hs]

/-- Compound Poisson laws with symmetric jumps form a symmetric convolution semigroup. -/
theorem isSymmSemigroup_compoundPoisson (hs : ν.map (fun x => -x) = ν) : IsSymmSemigroup fun t => compoundPoisson (ENNReal.ofReal t • ν) where
  prob t _ := by have : IsFiniteMeasure (ENNReal.ofReal t • ν) := ν.smul_finite ENNReal.ofReal_ne_top; infer_instance
  conv s t hs' ht := by
    have h : ∀ l : ℝ, IsFiniteMeasure (ENNReal.ofReal l • ν) := fun l => ν.smul_finite ENNReal.ofReal_ne_top
    have := h s; have := h t; have := h (s + t)
    refine Measure.ext_of_charFun (funext fun u => ?_)
    rw [charFun_conv, charFun_compoundPoisson_smul hs', charFun_compoundPoisson_smul ht, charFun_compoundPoisson_smul (add_pos hs' ht), ← Complex.exp_add]
    congr 1; push_cast; ring
  symm t ht := by
    have : IsFiniteMeasure (ENNReal.ofReal t • ν) := ν.smul_finite ENNReal.ofReal_ne_top
    have : IsProbabilityMeasure ((compoundPoisson (ENNReal.ofReal t • ν)).map fun x => -x) := inferInstance
    refine Measure.ext_of_charFun (funext fun u => ?_)
    have := charFun_map_mul (μ := compoundPoisson (ENNReal.ofReal t • ν)) (-1) u
    simp only [neg_mul, one_mul] at this
    rw [this, charFun_compoundPoisson_smul ht, charFun_compoundPoisson_smul ht, charFun_neg_of_symm hs]

lemma expo_compoundPoisson (hs : ν.map (fun x => -x) = ν) (t : ℝ) : expo (fun t => compoundPoisson (ENNReal.ofReal t • ν)) t = ∫ x, (1 - cos (t * x)) ∂ν := by
  have h := isSymmSemigroup_compoundPoisson hs
  have := h.prob 1 one_pos
  have e := charFun_compoundPoisson_smul (ν := ν) one_pos t
  rw [charFun_eq_cf (h.symm 1 one_pos), charFun_eq_cf hs, Complex.ofReal_one, one_mul, ← Complex.ofReal_sub, ← Complex.ofReal_exp, Complex.ofReal_inj] at e
  rw [expo, e, log_exp, integral_sub (integrable_const 1) (integrable_cos ν t)]
  simp [cf]

lemma lintegral_one_sub_cos (t : ℝ) {c : ℝ} (hc : 0 < c) : ∫⁻ x, ENNReal.ofReal ((1 - cos (t * x)) / c) ∂ν = ENNReal.ofReal ((∫ x, (1 - cos (t * x)) ∂ν) / c) := by
  have hi : Integrable (fun x => (1 - cos (t * x)) / c) ν := ((integrable_const 1).sub (integrable_cos ν t)).div_const _
  rw [← integral_div, ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => div_nonneg (by linarith [cos_le_one (t * x)]) hc.le)]

variable {p : ℝ}

lemma integrable_compoundPoisson (hs : ν.map (fun x => -x) = ν) (h0 : 0 < p) (h2 : p < 2) (hi : Integrable (fun x => |x| ^ p) ν) :
    Integrable (fun x => |x| ^ p) (compoundPoisson (ENNReal.ofReal 1 • ν)) := by
  have h := isSymmSemigroup_compoundPoisson hs
  have hc : ENNReal.ofReal (cosConst p) ≠ 0 := by simpa using cosConst_pos h0 h2
  have key : ENNReal.ofReal (cosConst p) * ∫⁻ x, ENNReal.ofReal (|x| ^ p) ∂compoundPoisson (ENNReal.ofReal 1 • ν) ≤ ENNReal.ofReal (cosConst p) * ∫⁻ x, ENNReal.ofReal (|x| ^ p) ∂ν := by
    rw [lintegral_eq_mom h h0 h2 one_pos, lintegral_abs_rpow h0 h2, mom]
    refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_
    rw [lintegral_one_sub_cos t (by positivity), one_mul, expo_compoundPoisson hs]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
    linarith [add_one_le_exp (-∫ x, (1 - cos (t * x)) ∂ν)]
  have hf := lintegral_ofReal_ne_top (fun x : ℝ => by positivity) hi
  refine ⟨(by fun_prop : Measurable fun x : ℝ => |x| ^ p).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => by positivity)]
  exact (((ENNReal.mul_le_mul_iff_right hc ENNReal.ofReal_ne_top).1 key).trans_lt hf.lt_top)

lemma not_isGaussian_compoundPoisson (hs : ν.map (fun x => -x) = ν) (hν : ν {0}ᶜ ≠ 0) : ¬ IsGaussian (compoundPoisson (ENNReal.ofReal 1 • ν)) := by
  intro hG
  have h := isSymmSemigroup_compoundPoisson hs
  have hq := (isGaussian_iff h).1 hG
  set ψ := expo fun t => compoundPoisson (ENNReal.ofReal t • ν) with hψ
  have hb : ∀ t, ψ t ≤ 2 * ν.real univ := fun t => by
    rw [hψ, expo_compoundPoisson hs]
    have hi : Integrable (fun x => 1 - cos (t * x)) ν := (integrable_const 1).sub (integrable_cos ν t)
    refine (integral_mono hi (integrable_const (2 : ℝ)) fun x => ?_).trans (by simp [mul_comm])
    linarith [neg_one_le_cos (t * x)]
  have h1 : ψ 1 = 0 := by
    refine le_antisymm (not_lt.1 fun hpos => ?_) (expo_nonneg h 1)
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * ν.real univ / ψ 1)
    have := hb (n + 1)
    rw [hq, div_lt_iff₀ hpos] at *
    nlinarith [n.cast_nonneg (α := ℝ), mul_nonneg hpos.le (n.cast_nonneg (α := ℝ)), mul_nonneg hpos.le (sq_nonneg (n : ℝ))]
  have h2 : ENNReal.ofReal (cosConst 1) * ∫⁻ x, ENNReal.ofReal (|x| ^ (1 : ℝ)) ∂ν = 0 := by
    rw [lintegral_abs_rpow one_pos one_lt_two]
    refine (setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_).trans lintegral_zero
    rw [lintegral_one_sub_cos t (by positivity), ← expo_compoundPoisson hs, ← hψ, hq, h1]
    simp
  have hc : ENNReal.ofReal (cosConst 1) ≠ 0 := by simpa using cosConst_pos one_pos one_lt_two
  rw [mul_eq_zero, or_iff_right hc, lintegral_eq_zero_iff (by fun_prop)] at h2
  refine hν (measure_mono_null (fun x hx => ?_) h2)
  have : 0 < |x| := abs_pos.2 hx
  simpa using this

/-- **The compound Poisson case.** -/
theorem strictMonoOn_compoundPoisson (hs : ν.map (fun x => -x) = ν) (hν : ν {0}ᶜ ≠ 0) (h1 : 1 ≤ p) (h2 : p < 2) (hi : Integrable (fun x => |x| ^ p) ν) :
    StrictMonoOn (fun t => (∫ x, |x| ^ p ∂compoundPoisson (ENNReal.ofReal t • ν)) / t ^ (p / 2)) (Ioi 0) :=
  strictMonoOn_moment (isSymmSemigroup_compoundPoisson hs) h1 h2 (integrable_compoundPoisson hs (by linarith) h2 hi) (not_isGaussian_compoundPoisson hs hν)

end semigroup

end Walk
