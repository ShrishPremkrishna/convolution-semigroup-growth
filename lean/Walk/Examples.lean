import Walk.Defs

/-! Two examples: neither symmetry nor the semigroup can be left out. -/

namespace Walk

open Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat

lemma hasSum_poisson_mean (r : ℝ≥0) : HasSum (fun n : ℕ => exp (-r) * r ^ n / n ! * (n : ℝ)) r := by
  have h := (hasSum_one_poissonMeasure r).mul_left (r : ℝ)
  rw [mul_one] at h
  refine (hasSum_nat_add_iff' 1).1 ?_
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, sub_zero]
  refine h.congr_fun fun n => ?_
  rw [Nat.factorial_succ]; push_cast; field_simp; ring

lemma integrable_poisson (r : ℝ≥0) : Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure r) :=
  integrable_poissonMeasure_iff.2 (by simpa using (hasSum_poisson_mean r).summable)

lemma integral_poisson (r : ℝ≥0) : ∫ n, (n : ℝ) ∂poissonMeasure r = r := by
  rw [integral_poissonMeasure]; simpa using (hasSum_poisson_mean r).tsum_eq

/-- The centred Poisson law. -/
noncomputable def centredPoisson (t : ℝ) : Measure ℝ := (poissonMeasure t.toNNReal).map fun n : ℕ => (n : ℝ) - t

instance (t : ℝ) : IsProbabilityMeasure (centredPoisson t) := by rw [centredPoisson]; infer_instance

lemma charFun_centredPoisson {t : ℝ} (ht : 0 < t) (u : ℝ) : charFun (centredPoisson t) u = Complex.exp (t * (Complex.exp (u * Complex.I) - 1 - u * Complex.I)) := by
  have e : centredPoisson t = ((poissonMeasure t.toNNReal).map (Nat.cast : ℕ → ℝ)).map (· + -t) := by
    rw [centredPoisson, Measure.map_map (by fun_prop) .of_discrete]; simp only [Function.comp_def, sub_eq_add_neg]
  rw [e, charFun_map_add_const, charFun_map_cast_poissonMeasure, ← Complex.exp_add]
  congr 1
  rw [Real.coe_toNNReal _ ht.le, Real.inner_apply]; push_cast; ring

lemma integral_abs_centredPoisson {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) : ∫ x, |x| ∂centredPoisson t = 2 * t * exp (-t) := by
  have hc : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal _ ht.le
  rw [centredPoisson, integral_map .of_discrete (by fun_prop)]
  have e : ∀ n : ℕ, |(n : ℝ) - t| = ((n : ℝ) - t) + ({0} : Set ℕ).indicator (fun _ => 2 * t) n := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [abs_of_pos ht]; ring
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [indicator_of_notMem (by simpa using hn.ne'), add_zero, abs_of_nonneg (by linarith)]
  simp_rw [e]
  have hi := integrable_poisson t.toNNReal
  have hi' : Integrable (fun n : ℕ => (n : ℝ) - t) (poissonMeasure t.toNNReal) := hi.sub (integrable_const t)
  rw [integral_add hi' ((integrable_const (2 * t)).indicator .of_discrete), integral_sub hi (integrable_const t), integral_poisson,
    integral_indicator .of_discrete, setIntegral_const, poissonMeasure_real_singleton, hc]
  simp; ring

/-- **Symmetry is needed.** The centred Poisson laws are a convolution semigroup of mean zero, and `E|Y_t| / √t` falls from `t = 1/2` to `t = 1`. -/
theorem symmetry_needed : ∃ μ : ℝ → Measure ℝ, (∀ t, 0 < t → IsProbabilityMeasure (μ t)) ∧ (∀ s t, 0 < s → 0 < t → μ s ∗ μ t = μ (s + t)) ∧
    (∀ t, 0 < t → Integrable (fun x => x) (μ t) ∧ ∫ x, x ∂μ t = 0) ∧ (∫ x, |x| ∂μ 1) / √1 < (∫ x, |x| ∂μ (1 / 2)) / √(1 / 2) := by
  refine ⟨centredPoisson, fun t _ => inferInstance, fun s t hs ht => ?_, fun t ht => ⟨?_, ?_⟩, ?_⟩
  · refine Measure.ext_of_charFun (funext fun u => ?_)
    rw [charFun_conv, charFun_centredPoisson hs, charFun_centredPoisson ht, charFun_centredPoisson (add_pos hs ht), ← Complex.exp_add]
    congr 1; push_cast; ring
  · rw [centredPoisson, integrable_map_measure (by fun_prop) .of_discrete]
    exact (integrable_poisson _).sub (integrable_const t)
  · rw [centredPoisson, integral_map .of_discrete (by fun_prop), integral_sub (integrable_poisson _) (integrable_const t), integral_poisson, Real.coe_toNNReal _ ht.le]
    simp
  · rw [integral_abs_centredPoisson one_pos le_rfl, integral_abs_centredPoisson (by norm_num) (by norm_num), sqrt_one, div_one, lt_div_iff₀ (by positivity)]
    have h1 : √(1 / 2) < 3 / 4 := by rw [sqrt_lt' (by norm_num)]; norm_num
    have h2 : exp (-1) = exp (-(1 / 2)) * exp (-(1 / 2)) := by rw [← exp_add]; norm_num
    have h3 : exp (-(1 / 2)) ≤ 2 / 3 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      have := add_one_le_exp (1 / 2 : ℝ); linarith
    rw [h2]
    have h4 := exp_pos (-(1 / 2) : ℝ)
    have h5 : exp (-(1 / 2)) * √(1 / 2) < 2 / 3 * (3 / 4) := by
      refine mul_lt_mul' h3 h1 (sqrt_nonneg _) (by norm_num)
    nlinarith

/-- A fair random sign. -/
noncomputable def sign : Measure ℝ := (2⁻¹ : ℝ≥0∞) • (Measure.dirac 1 + Measure.dirac (-1))

/-- **The semigroup is needed.** For one fair sign `X` and an independent copy `X'`, `E|X + X'| = 1 < √2 E|X|`. -/
theorem semigroup_needed : ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ.map (fun x => -x) = μ ∧ ∫ x, |x| ∂(μ ∗ μ) < √2 * ∫ x, |x| ∂μ := by
  have hint : ∀ f : ℝ → ℝ, ∫ x, f x ∂sign = (f 1 + f (-1)) / 2 := fun f => by
    rw [sign, integral_smul_measure, integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)), integral_dirac, integral_dirac]
    simp; ring
  have hp : IsProbabilityMeasure sign := ⟨by simp [sign, ← two_mul, ENNReal.mul_inv_cancel]⟩
  refine ⟨sign, hp, ?_, ?_⟩
  · rw [sign, Measure.map_smul _ measurable_neg.aemeasurable, Measure.map_add _ _ measurable_neg, Measure.map_dirac' measurable_neg, Measure.map_dirac' measurable_neg, neg_neg, add_comm]
  · have h1 : Integrable (fun x : ℝ => |x|) sign := by
      rw [sign]; exact ((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).smul_measure (by simp)
    have h2 : ∫ x, |x| ∂(sign ∗ sign) = 1 := by
      have hc : Integrable (fun x : ℝ => |x|) (sign ∗ sign) := by
        rw [Measure.conv, integrable_map_measure (by fun_prop) (by fun_prop)]
        exact ((h1.comp_fst sign).add (h1.comp_snd sign)).mono' (by fun_prop) (.of_forall fun z => by simpa using abs_add_le z.1 z.2)
      rw [integral_conv hc, hint, hint, hint]; norm_num
    rw [h2, hint]
    have : 1 < √2 := by rw [lt_sqrt zero_le_one]; norm_num
    norm_num; linarith

end Walk
