import Walk.Line

/-! Vectors: norms that are averages of `|linear functional|^p`, and Euclidean space. -/

namespace Walk

open Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

lemma IsSymmSemigroup.map {E : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableNeg E] {μ : ℝ → Measure E} (h : IsSymmSemigroup μ)
    (f : E →+ ℝ) (hf : Measurable f) : IsSymmSemigroup fun t => (μ t).map f where
  prob t ht := by have := h.prob t ht; exact inferInstance
  conv s t hs ht := by have := h.prob t ht; rw [← Measure.map_conv_addMonoidHom f hf, h.conv s t hs ht]
  symm t ht := by
    rw [Measure.map_map (by fun_prop) hf]
    conv_rhs => rw [← h.symm t ht]
    rw [Measure.map_map hf (by fun_prop)]
    congr 1; ext x; simp

/-- **Growth for norms.** `N^p` is the average of `|f ω|^p` over a family of additive functions (so `N` is a seminorm that embeds in `L^p`).
Then `E N(Y_t)^p / t^(p/2)` is strictly increasing, unless almost every `f ω (Y_1)` is Gaussian. -/
theorem strictMonoOn_moment_of_family {E Ω : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableNeg E] [MeasurableSpace Ω] {μ : ℝ → Measure E}
    (h : IsSymmSemigroup μ) {ρ : Measure Ω} [SFinite ρ] (f : Ω → E →+ ℝ) (hf : Measurable fun z : Ω × E => f z.1 z.2) {p : ℝ} (h1 : 1 ≤ p) (h2 : p < 2)
    {N : E → ℝ} (hN0 : ∀ x, 0 ≤ N x) (hN : ∀ x, ENNReal.ofReal (N x ^ p) = ∫⁻ ω, ENNReal.ofReal (|f ω x| ^ p) ∂ρ)
    (hi : Integrable (fun x => N x ^ p) (μ 1)) (hG : ¬ ∀ᵐ ω ∂ρ, IsGaussian ((μ 1).map (f ω))) :
    StrictMonoOn (fun t => (∫ x, N x ^ p ∂μ t) / t ^ (p / 2)) (Ioi 0) := by
  have h0 : 0 < p := by linarith
  have hfm : ∀ ω, Measurable (f ω) := fun ω => hf.comp measurable_prodMk_left
  have hFm : Measurable fun z : Ω × E => ENNReal.ofReal (|f z.1 z.2| ^ p) := by fun_prop
  have hNm : Measurable fun x => N x ^ p := by
    have : Measurable fun x => (∫⁻ ω, ENNReal.ofReal (|f ω x| ^ p) ∂ρ).toReal := (hFm.lintegral_prod_left' (μ := ρ)).ennreal_toReal
    have e : (fun x => N x ^ p) = fun x => (∫⁻ ω, ENNReal.ofReal (|f ω x| ^ p) ∂ρ).toReal := by
      ext x; rw [← hN, ENNReal.toReal_ofReal (rpow_nonneg (hN0 x) p)]
    rw [e]; exact this
  have key : ∀ t, 0 < t → ∫⁻ x, ENNReal.ofReal (N x ^ p) ∂μ t = ∫⁻ ω, ∫⁻ y, ENNReal.ofReal (|y| ^ p) ∂((μ t).map (f ω)) ∂ρ := fun t ht => by
    have := h.prob t ht
    simp_rw [hN]
    rw [lintegral_lintegral_swap (f := fun x ω => ENNReal.ofReal (|f ω x| ^ p)) (hFm.comp measurable_swap).aemeasurable]
    refine lintegral_congr fun ω => ?_
    rw [lintegral_map (by fun_prop) (hfm ω)]
  have hmeas : ∀ t, 0 < t → Measurable fun ω => ∫⁻ y, ENNReal.ofReal (|y| ^ p) ∂((μ t).map (f ω)) := fun t ht => by
    have := h.prob t ht
    have e : (fun ω => ∫⁻ y, ENNReal.ofReal (|y| ^ p) ∂((μ t).map (f ω))) = fun ω => ∫⁻ x, ENNReal.ofReal (|f ω x| ^ p) ∂μ t := by
      ext ω; rw [lintegral_map (by fun_prop) (hfm ω)]
    rw [e]; exact hFm.lintegral_prod_right'
  have hfin1 := lintegral_ofReal_ne_top (fun x => rpow_nonneg (hN0 x) p) hi
  have hae : ∀ᵐ ω ∂ρ, ∫⁻ y, ENNReal.ofReal (|y| ^ p) ∂((μ 1).map (f ω)) ≠ ∞ := by
    rw [key 1 one_pos] at hfin1
    filter_upwards [ae_lt_top (hmeas 1 one_pos) hfin1] with ω hω using hω.ne
  have hle : ∀ k l, 0 < k → k < l → ∀ᵐ ω ∂ρ, ENNReal.ofReal (k ^ (-(p / 2))) * ∫⁻ y, ENNReal.ofReal (|y| ^ p) ∂((μ k).map (f ω)) ≤
      ENNReal.ofReal (l ^ (-(p / 2))) * ∫⁻ y, ENNReal.ofReal (|y| ^ p) ∂((μ l).map (f ω)) := fun k l hk hkl => by
    filter_upwards [hae] with ω hω
    by_cases hg : IsGaussian ((μ 1).map (f ω))
    · have e : ∀ t, 0 < t → ENNReal.ofReal (t ^ (-(p / 2))) * ∫⁻ y, ENNReal.ofReal (|y| ^ p) ∂((μ t).map (f ω)) = ∫⁻ y, ENNReal.ofReal (|y| ^ p) ∂((μ 1).map (f ω)) := fun t ht => by
        rw [eq_map_of_isGaussian (h.map (f ω) (hfm ω)) hg ht, lintegral_map (by fun_prop) (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
        refine lintegral_congr fun x => ?_
        rw [← ENNReal.ofReal_mul (by positivity), abs_mul, abs_of_nonneg (sqrt_nonneg t), mul_rpow (sqrt_nonneg t) (abs_nonneg x), sqrt_eq_rpow, ← rpow_mul ht.le,
          ← mul_assoc, ← rpow_add ht, show -(p / 2) + 1 / 2 * p = 0 by ring, rpow_zero, one_mul]
      rw [e k hk, e l (hk.trans hkl)]
    · exact (lintegral_lt (h.map (f ω) (hfm ω)) h1 h2 hω hg hk hkl).le
  have hfin : ∀ t, 0 < t → ∫⁻ x, ENNReal.ofReal (N x ^ p) ∂μ t ≠ ∞ := fun t ht => by
    rcases lt_trichotomy t 1 with h3 | rfl | h3
    · have h4 : ENNReal.ofReal (t ^ (-(p / 2))) * ∫⁻ x, ENNReal.ofReal (N x ^ p) ∂μ t ≤ ENNReal.ofReal (1 ^ (-(p / 2))) * ∫⁻ x, ENNReal.ofReal (N x ^ p) ∂μ 1 := by
        rw [key t ht, key 1 one_pos, ← lintegral_const_mul _ (hmeas t ht), ← lintegral_const_mul _ (hmeas 1 one_pos)]
        exact lintegral_mono_ae (hle t 1 ht h3)
      exact ne_top_of_mul (a := ENNReal.ofReal (t ^ (-(p / 2)))) (by simpa using rpow_pos_of_pos ht _)
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin1) h4)
    · exact hfin1
    · have h4 : ∫⁻ x, ENNReal.ofReal (N x ^ p) ∂μ t ≤ ENNReal.ofReal (max 1 t) * ∫⁻ x, ENNReal.ofReal (N x ^ p) ∂μ 1 := by
        rw [key t ht, key 1 one_pos, ← lintegral_const_mul _ (hmeas 1 one_pos)]
        refine lintegral_mono fun ω => ?_
        have hs := h.map (f ω) (hfm ω)
        have hc : ENNReal.ofReal (cosConst p) ≠ 0 := by simpa using cosConst_pos h0 h2
        have := mom_le (p := p) (isExponent_expo hs) t
        rw [← lintegral_eq_mom hs h0 h2 ht, ← lintegral_eq_mom hs h0 h2 one_pos, mul_left_comm] at this
        exact (ENNReal.mul_le_mul_iff_right hc ENNReal.ofReal_ne_top).1 this
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin1) h4
  intro k hk l hl hkl
  have hk : 0 < k := hk
  have hl : 0 < l := hl
  have hlt : ENNReal.ofReal (k ^ (-(p / 2))) * ∫⁻ x, ENNReal.ofReal (N x ^ p) ∂μ k < ENNReal.ofReal (l ^ (-(p / 2))) * ∫⁻ x, ENNReal.ofReal (N x ^ p) ∂μ l := by
    have hf1 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := k ^ (-(p / 2)))) (hfin k hk)
    rw [key k hk, ← lintegral_const_mul _ (hmeas k hk)] at hf1 ⊢
    rw [key l hl, ← lintegral_const_mul _ (hmeas l hl)]
    refine lintegral_strict_mono_of_ae_le_of_frequently_ae_lt ((hmeas l hl).const_mul _).aemeasurable hf1 (hle k l hk hkl) ?_
    have hfr : ∃ᵐ ω ∂ρ, ¬ IsGaussian ((μ 1).map (f ω)) := by simpa [Filter.not_eventually] using hG
    exact (hfr.and_eventually hae).mono fun ω hω => (lintegral_lt (h.map (f ω) (hfm ω)) h1 h2 hω.2 hω.1 hk hkl).ne
  have := lt_of_lintegral_lt (a := k ^ (-(p / 2))) (b := l ^ (-(p / 2))) hNm (fun x => rpow_nonneg (hN0 x) p) (by positivity) (by positivity) (hfin k hk) (hfin l hl) hlt
  rwa [rpow_neg hk.le, rpow_neg hl.le, ← div_eq_inv_mul, ← div_eq_inv_mul] at this

section euclid
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

instance isOpenPosMeasure_stdGaussian : (stdGaussian E).IsOpenPosMeasure := by
  have : (gaussianReal 0 1).IsOpenPosMeasure := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  rw [stdGaussian]
  refine Continuous.isOpenPosMeasure_map (by fun_prop) fun y => ⟨fun i => (stdOrthonormalBasis ℝ E).repr y i, ?_⟩
  exact (stdOrthonormalBasis ℝ E).sum_repr y

lemma map_inner_stdGaussian (x : E) : (stdGaussian E).map (fun g => ⟪g, x⟫) = (gaussianReal 0 1).map (fun y => ‖x‖ * y) := by
  have : IsProbabilityMeasure ((stdGaussian E).map fun g => ⟪g, x⟫) := inferInstance
  have : IsProbabilityMeasure ((gaussianReal 0 1).map fun y => ‖x‖ * y) := inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_map_mul, charFun_gaussianReal, charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
  have := charFun_stdGaussian (t • x)
  rw [charFun_apply] at this
  simp only [real_inner_smul_right, norm_smul, Complex.ofReal_mul, Real.norm_eq_abs] at this
  rw [this]; congr 1
  have : (((|t| : ℝ) : ℂ)) ^ 2 = (t : ℂ) ^ 2 := by rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
  rw [mul_pow, this]; push_cast; ring

/-- The norm as an average over Gaussian directions. -/
lemma norm_average {p : ℝ} (h0 : 0 < p) : ∃ c : ℝ, 0 < c ∧ ∀ x : E, ENNReal.ofReal (‖x‖ ^ p) = ∫⁻ g, ENNReal.ofReal (|c * ⟪g, x⟫| ^ p) ∂stdGaussian E := by
  have hi : Integrable (fun y : ℝ => |y| ^ p) (gaussianReal 0 1) := by
    have := (IsGaussian.memLp_id (gaussianReal 0 1) (ENNReal.ofReal p) ENNReal.ofReal_ne_top).integrable_norm_rpow (by simpa using h0) ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal h0.le] using this
  set M := ∫ y, |y| ^ p ∂gaussianReal 0 1 with hM
  have hMp : 0 < M := by
    rw [hM, integral_pos_iff_support_of_nonneg (fun y => by positivity) hi]
    have hs : Function.support (fun y : ℝ => |y| ^ p) = {0}ᶜ := by
      ext y; simp only [Function.mem_support, mem_compl_iff, mem_singleton_iff]
      constructor
      · rintro hy rfl; simp [zero_rpow h0.ne'] at hy
      · intro hy; exact (rpow_pos_of_pos (abs_pos.2 hy) p).ne'
    have : (gaussianReal 0 1).IsOpenPosMeasure := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
    rw [hs]; exact isOpen_compl_singleton.measure_pos _ ⟨1, by simp⟩
  have hMl : ∫⁻ y, ENNReal.ofReal (|y| ^ p) ∂gaussianReal 0 1 = ENNReal.ofReal M := (ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun y => by positivity)).symm
  refine ⟨M ^ (-(1 / p)), by positivity, fun x => ?_⟩
  have e1 : ∀ y : ℝ, |M ^ (-(1 / p)) * y| ^ p = M⁻¹ * |y| ^ p := fun y => by
    rw [abs_mul, abs_of_pos (by positivity), mul_rpow (by positivity) (abs_nonneg y), ← rpow_mul hMp.le, neg_mul, one_div_mul_cancel h0.ne', rpow_neg_one]
  have e2 : ∫⁻ g, ENNReal.ofReal (|M ^ (-(1 / p)) * ⟪g, x⟫| ^ p) ∂stdGaussian E = ∫⁻ y, ENNReal.ofReal (M⁻¹ * |y| ^ p) ∂((stdGaussian E).map fun g => ⟪g, x⟫) := by
    rw [lintegral_map (by fun_prop) (by fun_prop)]; simp_rw [e1]
  rw [e2, map_inner_stdGaussian, lintegral_map (by fun_prop) (by fun_prop)]
  have e3 : ∀ y : ℝ, ENNReal.ofReal (M⁻¹ * |‖x‖ * y| ^ p) = ENNReal.ofReal (M⁻¹ * ‖x‖ ^ p) * ENNReal.ofReal (|y| ^ p) := fun y => by
    rw [← ENNReal.ofReal_mul (by positivity), abs_mul, abs_norm, mul_rpow (norm_nonneg x) (abs_nonneg y), mul_assoc]
  simp_rw [e3]
  rw [lintegral_const_mul _ (by fun_prop), hMl, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp

variable {μ : ℝ → Measure E} (h : IsSymmSemigroup μ) {p : ℝ}
include h

lemma isGaussian_of_ae (hae : ∀ᵐ g ∂stdGaussian E, IsGaussian ((μ 1).map fun x => ⟪g, x⟫)) : IsGaussian (μ 1) := by
  have := h.prob 1 one_pos
  set F : E → AddMonoidHom E ℝ := fun g => (innerSL ℝ g : E →L[ℝ] ℝ).toLinearMap.toAddMonoidHom with hF
  have hs : ∀ g, IsSymmSemigroup fun t => (μ t).map fun x => ⟪g, x⟫ := fun g => h.map (F g) (by simp only [hF]; exact (innerSL ℝ g).measurable)
  have hiff : ∀ g, IsGaussian ((μ 1).map fun x => ⟪g, x⟫) ↔ ∀ t, expo (fun t => (μ t).map fun x => ⟪g, x⟫) t = expo (fun t => (μ t).map fun x => ⟪g, x⟫) 1 * t ^ 2 :=
    fun g => isGaussian_iff (hs g)
  have hcf : ∀ t g, cf ((μ 1).map fun x => ⟪g, x⟫) t = ∫ x, cos (t * ⟪g, x⟫) ∂μ 1 := fun t g => by rw [cf, integral_map (by fun_prop) (by fun_prop)]
  have hcont : ∀ t, Continuous fun g => expo (fun t => (μ t).map fun x => ⟪g, x⟫) t := fun t => by
    have h1 : Continuous fun g => cf ((μ 1).map fun x => ⟪g, x⟫) t := by
      simp_rw [hcf]
      exact continuous_of_dominated (fun g => by fun_prop) (fun g => .of_forall fun x => by simpa using abs_cos_le_one (t * ⟪g, x⟫)) (integrable_const (1 : ℝ)) (.of_forall fun x => by fun_prop)
    exact (h1.log fun g => (cf_pos (hs g) one_pos t).ne').neg
  have hclosed : IsClosed {g : E | IsGaussian ((μ 1).map fun x => ⟪g, x⟫)} := by
    have e : {g : E | IsGaussian ((μ 1).map fun x => ⟪g, x⟫)} = ⋂ t : ℝ, {g : E | expo (fun t => (μ t).map fun x => ⟪g, x⟫) t = expo (fun t => (μ t).map fun x => ⟪g, x⟫) 1 * t ^ 2} := by
      ext g; exact (hiff g).trans (by simp)
    rw [e]
    exact isClosed_iInter fun t => isClosed_eq (hcont t) ((hcont 1).mul continuous_const)
  have huniv : {g : E | IsGaussian ((μ 1).map fun x => ⟪g, x⟫)} = univ := by
    have := (Measure.dense_of_ae hae).closure_eq; rwa [hclosed.closure_eq] at this
  refine isGaussian_of_isGaussian_map fun L => ?_
  have : (L : E → ℝ) = fun x => ⟪(InnerProductSpace.toDual ℝ E).symm L, x⟫ := by ext x; simp
  rw [this]
  exact (huniv ▸ mem_univ _ : (InnerProductSpace.toDual ℝ E).symm L ∈ {g : E | IsGaussian ((μ 1).map fun x => ⟪g, x⟫)})

/-- **Growth in Euclidean space.** -/
theorem strictMonoOn_moment_norm (h1 : 1 ≤ p) (h2 : p < 2) (hi : Integrable (fun x => ‖x‖ ^ p) (μ 1)) (hG : ¬ IsGaussian (μ 1)) :
    StrictMonoOn (fun t => (∫ x, ‖x‖ ^ p ∂μ t) / t ^ (p / 2)) (Ioi 0) := by
  have := h.prob 1 one_pos
  obtain ⟨c, hc, hN⟩ := norm_average (E := E) (show 0 < p by linarith)
  refine strictMonoOn_moment_of_family h (ρ := stdGaussian E) (fun g => (c • innerSL ℝ g : E →L[ℝ] ℝ).toLinearMap.toAddMonoidHom) ?_ h1 h2 (N := fun x => ‖x‖)
    (fun x => norm_nonneg x) (fun x => ?_) hi fun hae => hG (isGaussian_of_ae h ?_)
  · have : Continuous fun z : E × E => c * ⟪z.1, z.2⟫ := by fun_prop
    simpa using this.measurable
  · rw [hN x]; simp
  · filter_upwards [hae] with g hg
    have e : ((μ 1).map fun x => ⟪g, x⟫) = ((μ 1).map fun x => c * ⟪g, x⟫).map (c⁻¹ • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]; congr 1; ext x; simp [hc.ne']
    have hg' : IsGaussian ((μ 1).map fun x => c * ⟪g, x⟫) := hg
    rw [e]; infer_instance

end euclid

end Walk
