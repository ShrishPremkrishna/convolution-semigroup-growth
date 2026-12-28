import Walk.Defs

/-! A symmetric convolution semigroup on the line has characteristic functions `exp (-t ψ)`, with `ψ ≥ 0` continuous and `√ψ` subadditive. -/

namespace Walk

open Real Set MeasureTheory Filter Topology

/-- The real characteristic function. -/
noncomputable def cf (μ : Measure ℝ) (t : ℝ) : ℝ := ∫ x, cos (t * x) ∂μ

lemma integrable_cos (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) : Integrable (fun x => cos (t * x)) μ :=
  Integrable.of_bound (by fun_prop) 1 (.of_forall fun x => by simpa using abs_cos_le_one (t * x))

lemma integrable_sin (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) : Integrable (fun x => sin (t * x)) μ :=
  Integrable.of_bound (by fun_prop) 1 (.of_forall fun x => by simpa using abs_sin_le_one (t * x))

lemma charFun_eq_cf {μ : Measure ℝ} [IsFiniteMeasure μ] (h : μ.map (fun x => -x) = μ) (t : ℝ) : charFun μ t = cf μ t := by
  have hs : ∫ x, sin (t * x) ∂μ = 0 := by
    have : ∫ x, sin (t * x) ∂μ = -∫ x, sin (t * x) ∂μ := by
      conv_lhs => rw [← h]
      rw [integral_map (by fun_prop) (by fun_prop), ← integral_neg]
      simp
    linarith
  have hc : Integrable (fun x => ((cos (t * x) : ℝ) : ℂ)) μ := (integrable_cos μ t).ofReal
  have hs' : Integrable (fun x => ((sin (t * x) : ℝ) : ℂ) * Complex.I) μ := (integrable_sin μ t).ofReal.mul_const _
  have e : ∀ x : ℝ, Complex.exp (t * x * Complex.I) = ((cos (t * x) : ℝ) : ℂ) + ((sin (t * x) : ℝ) : ℂ) * Complex.I := fun x => by
    rw [Complex.exp_mul_I]; push_cast; rfl
  have e1 : ∫ x, ((cos (t * x) : ℝ) : ℂ) ∂μ = ((∫ x, cos (t * x) ∂μ : ℝ) : ℂ) := integral_ofReal
  have e2 : ∫ x, ((sin (t * x) : ℝ) : ℂ) ∂μ = ((∫ x, sin (t * x) ∂μ : ℝ) : ℂ) := integral_ofReal
  rw [charFun_apply_real, integral_congr_ae (.of_forall e), integral_add hc hs', integral_mul_const, e1, e2, hs, cf]
  simp

lemma continuous_cf (μ : Measure ℝ) [IsFiniteMeasure μ] : Continuous (cf μ) :=
  continuous_of_dominated (fun t => by fun_prop) (fun t => .of_forall fun x => by simpa using abs_cos_le_one (t * x))
    (integrable_const (1 : ℝ)) (.of_forall fun x => by fun_prop)

lemma cf_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] : cf μ 0 = 1 := by simp [cf]

lemma cf_neg (μ : Measure ℝ) (t : ℝ) : cf μ (-t) = cf μ t := by simp [cf]

lemma cf_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) : cf μ t ≤ 1 := by
  have := integral_mono (integrable_cos μ t) (integrable_const (1 : ℝ)) fun x => cos_le_one (t * x)
  simpa [cf] using this

lemma one_sub_cf (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) : 1 - cf μ t = ∫ x, (1 - cos (t * x)) ∂μ := by
  rw [integral_sub (integrable_const 1) (integrable_cos μ t)]; simp [cf]

lemma one_sub_cf_two_mul (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) : 1 - cf μ (2 * t) ≤ 4 * (1 - cf μ t) := by
  rw [one_sub_cf, one_sub_cf, ← integral_const_mul]
  refine integral_mono ((integrable_const 1).sub (integrable_cos μ _)) (((integrable_const 1).sub (integrable_cos μ _)).const_mul 4) fun x => ?_
  simp only []
  rw [mul_assoc, cos_two_mul]
  nlinarith [cos_le_one (t * x), neg_one_le_cos (t * x), sq_nonneg (1 - cos (t * x))]

lemma one_sub_cos_add_le (a b : ℝ) {e : ℝ} (he : 0 < e) : 1 - cos (a + b) ≤ (1 + e) * (1 - cos a) + (1 + 1 / e) * (1 - cos b) := by
  have h : ∀ u : ℝ, 1 - cos u = 2 * sin (u / 2) ^ 2 := fun u => by
    have := cos_sq' (u / 2); have h2 := cos_two_mul (u / 2); rw [mul_div_cancel₀ u two_ne_zero] at h2; linarith
  rw [h, h, h, add_div, sin_add]
  set s := sin (a / 2); set c := cos (a / 2); set s' := sin (b / 2); set c' := cos (b / 2)
  have h1 : s ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq _
  have h2 : s' ^ 2 + c' ^ 2 = 1 := sin_sq_add_cos_sq _
  have h3 : (s * c' + c * s') ^ 2 ≤ (1 + e) * (s * c') ^ 2 + (1 + 1 / e) * (c * s') ^ 2 := by
    have : (1 + e) * (s * c') ^ 2 + (1 + 1 / e) * (c * s') ^ 2 - (s * c' + c * s') ^ 2 = (e * (s * c') - c * s') ^ 2 / e := by field_simp; ring
    have : 0 ≤ (e * (s * c') - c * s') ^ 2 / e := by positivity
    linarith
  have h4 : (s * c') ^ 2 ≤ s ^ 2 := by nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg s')]
  have h5 : (c * s') ^ 2 ≤ s' ^ 2 := by nlinarith [mul_nonneg (sq_nonneg s') (sq_nonneg s)]
  have h6 : 0 < 1 + 1 / e := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 1 + e), mul_le_mul_of_nonneg_left h5 h6.le]

lemma one_sub_cf_add_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (s t : ℝ) {e : ℝ} (he : 0 < e) :
    1 - cf μ (s + t) ≤ (1 + e) * (1 - cf μ s) + (1 + 1 / e) * (1 - cf μ t) := by
  have i : ∀ u, Integrable (fun x => 1 - cos (u * x)) μ := fun u => (integrable_const (1 : ℝ)).sub (integrable_cos μ u)
  rw [one_sub_cf, one_sub_cf, one_sub_cf, ← integral_const_mul, ← integral_const_mul, ← integral_add ((i s).const_mul _) ((i t).const_mul _)]
  refine integral_mono (i _) (((i s).const_mul _).add ((i t).const_mul _)) fun x => ?_
  simp only [add_mul s t x]
  exact one_sub_cos_add_le _ _ he

section semigroup
variable {μ : ℝ → Measure ℝ} (h : IsSymmSemigroup μ)
include h

lemma cf_add {k l : ℝ} (hk : 0 < k) (hl : 0 < l) (t : ℝ) : cf (μ (k + l)) t = cf (μ k) t * cf (μ l) t := by
  have := h.prob k hk; have := h.prob l hl; have := h.prob (k + l) (by linarith)
  have e := charFun_conv (μ := μ k) (ν := μ l) t
  rw [h.conv k l hk hl, charFun_eq_cf (h.symm _ (by linarith)), charFun_eq_cf (h.symm k hk), charFun_eq_cf (h.symm l hl)] at e
  exact_mod_cast e

lemma cf_nonneg {l : ℝ} (hl : 0 < l) (t : ℝ) : 0 ≤ cf (μ l) t := by
  have := cf_add h (half_pos hl) (half_pos hl) t
  rw [add_halves] at this; rw [this]; exact mul_self_nonneg _

lemma cf_half_pow {l : ℝ} (hl : 0 < l) (t : ℝ) (n : ℕ) : cf (μ (l / 2 ^ n)) t ^ (2 ^ n) = cf (μ l) t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 < l / 2 ^ (n + 1) := by positivity
    have := cf_add h hp hp t
    rw [show l / 2 ^ (n + 1) + l / 2 ^ (n + 1) = l / 2 ^ n by field_simp; ring] at this
    rw [show (2 : ℕ) ^ (n + 1) = 2 * 2 ^ n from pow_succ' 2 n, pow_mul, sq, ← this, ih]

lemma cf_pos {l : ℝ} (hl : 0 < l) (t : ℝ) : 0 < cf (μ l) t := by
  have := h.prob l hl
  refine lt_of_le_of_ne (cf_nonneg h hl t) fun h0 => ?_
  have hlim : Tendsto (fun m : ℕ => cf (μ l) (t / 2 ^ m)) atTop (𝓝 1) := by
    rw [← cf_zero (μ l)]
    refine ((continuous_cf (μ l)).tendsto 0).comp ?_
    simpa [div_eq_mul_inv, inv_pow] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).const_mul t
  obtain ⟨m, hm⟩ := (hlim.eventually (lt_mem_nhds one_pos)).exists
  set c := cf (μ l) (t / 2 ^ m)
  have hn : ∀ n : ℕ, (1 : ℝ) ≤ 4 ^ m * (1 - c ^ ((1 : ℝ) / 2 ^ n)) := by
    intro n
    have hp : 0 < l / 2 ^ n := by positivity
    have := h.prob _ hp
    have hz : cf (μ (l / 2 ^ n)) t = 0 := by
      have := cf_half_pow h hl t n; rw [← h0] at this; exact pow_eq_zero_iff (by positivity) |>.1 this
    have hd : ∀ j : ℕ, 1 - cf (μ (l / 2 ^ n)) (2 ^ j * (t / 2 ^ m)) ≤ 4 ^ j * (1 - cf (μ (l / 2 ^ n)) (t / 2 ^ m)) := by
      intro j; induction j with
      | zero => simp
      | succ j ih => have := one_sub_cf_two_mul (μ (l / 2 ^ n)) (2 ^ j * (t / 2 ^ m)); rw [pow_succ', mul_assoc, pow_succ', mul_assoc]; linarith
    have h1 := hd m
    rw [mul_div_cancel₀ t (by positivity), hz, sub_zero] at h1
    have h2 : cf (μ (l / 2 ^ n)) (t / 2 ^ m) = c ^ ((1 : ℝ) / 2 ^ n) := by
      have e := cf_half_pow h hl (t / 2 ^ m) n
      have := pow_rpow_inv_natCast (cf_nonneg h hp (t / 2 ^ m)) (by positivity : (2 ^ n : ℕ) ≠ 0)
      rw [e] at this; rw [← this]; push_cast; rw [one_div]
    rwa [h2] at h1
  have hl2 : Tendsto (fun n : ℕ => 4 ^ m * (1 - c ^ ((1 : ℝ) / 2 ^ n))) atTop (𝓝 (4 ^ m * (1 - c ^ (0 : ℝ)))) := by
    refine ((tendsto_const_nhds.sub (((continuous_const_rpow hm.ne').tendsto 0).comp ?_))).const_mul _
    simpa [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  have := ge_of_tendsto' hl2 hn
  simp at this; linarith

/-- The exponent. -/
noncomputable def expo (μ : ℝ → Measure ℝ) (t : ℝ) : ℝ := -log (cf (μ 1) t)

lemma cf_eq_exp {l : ℝ} (hl : 0 < l) (t : ℝ) : cf (μ l) t = exp (-(l * expo μ t)) := by
  set g : ℝ → ℝ := fun l => -log (cf (μ l) t) with hg
  have hadd : ∀ k l, 0 < k → 0 < l → g (k + l) = g k + g l := fun k l hk hl => by
    simp only [hg]; rw [cf_add h hk hl, log_mul (cf_pos h hk t).ne' (cf_pos h hl t).ne']; ring
  have hnn : ∀ l, 0 < l → 0 ≤ g l := fun l hl => by
    have := h.prob l hl
    simp only [hg]; have := log_nonpos (cf_nonneg h hl t) (cf_le_one (μ l) t); linarith
  have hmono : ∀ k l, 0 < k → k ≤ l → g k ≤ g l := fun k l hk hkl => by
    rcases hkl.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have := hadd k (l - k) hk (sub_pos.2 hlt); rw [add_sub_cancel] at this; linarith [hnn _ (sub_pos.2 hlt)]
  have hnat : ∀ (n : ℕ) l, 0 < l → g ((n + 1 : ℕ) * l) = (n + 1 : ℕ) * g l := fun n l hl => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := hadd ((n + 1 : ℕ) * l) l (by positivity) hl
      rw [ih] at this; push_cast at this ⊢; rw [show ((n : ℝ) + 1 + 1) * l = (n + 1) * l + l by ring, this]; ring
  have key : g l = l * g 1 := by
    have hb : ∀ n : ℕ, |g l - l * g 1| ≤ g 1 * (1 / ((n : ℝ) + 1)) := by
      intro n
      have hn : (0 : ℝ) < n + 1 := by positivity
      have h0 : 0 < ((n + 1 : ℕ) : ℝ) * l := by positivity
      set m := ⌊((n + 1 : ℕ) : ℝ) * l⌋₊
      have h1 : (m : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * l := Nat.floor_le h0.le
      have h2 : ((n + 1 : ℕ) : ℝ) * l < m + 1 := Nat.lt_floor_add_one _
      have h3 : g (((n + 1 : ℕ) : ℝ) * l) ≤ (m + 1) * g 1 := by
        have := hmono _ (((m + 1 : ℕ) : ℝ) * 1) h0 (by push_cast at h2 ⊢; linarith)
        rw [hnat m 1 one_pos] at this; exact_mod_cast this
      have h4 : (m : ℝ) * g 1 ≤ g (((n + 1 : ℕ) : ℝ) * l) := by
        rcases Nat.eq_zero_or_eq_succ_pred m with hm | hm
        · rw [hm]; simpa using hnn _ h0
        · have := hmono (((m.pred + 1 : ℕ) : ℝ) * 1) (((n + 1 : ℕ) : ℝ) * l) (by positivity) (by rw [mul_one, ← Nat.succ_eq_add_one, ← hm]; exact h1)
          rwa [hnat m.pred 1 one_pos, ← Nat.succ_eq_add_one, ← hm] at this
      rw [hnat n l hl] at h3 h4
      push_cast at h1 h2 h3 h4
      have g1 := hnn 1 one_pos
      rw [mul_one_div, abs_le, le_div_iff₀ hn, neg_le_iff_add_nonneg, ← sub_nonneg]
      constructor
      · have : 0 ≤ (g l - l * g 1) * (n + 1) + g 1 := by nlinarith [mul_le_mul_of_nonneg_right h2.le g1]
        have h5 : (g l - l * g 1 + g 1 / (n + 1)) * (n + 1) = (g l - l * g 1) * (n + 1) + g 1 := by field_simp
        rw [sub_zero]; exact nonneg_of_mul_nonneg_left (h5 ▸ this) hn
      · nlinarith [mul_le_mul_of_nonneg_right h1 g1]
    have := ge_of_tendsto' ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (g 1)) hb
    rw [mul_zero] at this
    linarith [abs_nonpos_iff.1 this]
  have : exp (-(g l)) = cf (μ l) t := by simp only [hg, neg_neg]; exact exp_log (cf_pos h hl t)
  rw [← this, key]; rfl

lemma expo_nonneg (t : ℝ) : 0 ≤ expo μ t := by
  have := h.prob 1 one_pos
  have := log_nonpos (cf_nonneg h one_pos t) (cf_le_one (μ 1) t); unfold expo; linarith

lemma continuous_expo : Continuous (expo μ) := by
  have := h.prob 1 one_pos
  exact ((continuous_cf (μ 1)).log fun t => (cf_pos h one_pos t).ne').neg

omit h in
lemma expo_neg (t : ℝ) : expo μ (-t) = expo μ t := by rw [expo, cf_neg, expo]

lemma expo_zero : expo μ 0 = 0 := by have := h.prob 1 one_pos; simp [expo, cf_zero]

/-- Schoenberg: the square root of the exponent is subadditive. -/
lemma sqrt_expo_add_le (s t : ℝ) : √(expo μ (s + t)) ≤ √(expo μ s) + √(expo μ t) := by
  have hlim : ∀ u : ℝ, Tendsto (fun l : ℝ => l⁻¹ * (1 - exp (-(l * expo μ u)))) (𝓝[>] 0) (𝓝 (expo μ u)) := by
    intro u
    have hd : HasDerivAt (fun l : ℝ => 1 - exp (-(l * expo μ u))) (expo μ u) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const (expo μ u)).neg.exp).const_sub 1
      refine HasDerivAt.congr_deriv this ?_; simp
    have := hd.tendsto_slope_zero_right
    simpa using this
  have key : ∀ e : ℝ, 0 < e → expo μ (s + t) ≤ (1 + e) * expo μ s + (1 + 1 / e) * expo μ t := by
    intro e he
    refine le_of_tendsto_of_tendsto (hlim (s + t)) (((hlim s).const_mul (1 + e)).add ((hlim t).const_mul (1 + 1 / e))) ?_
    filter_upwards [self_mem_nhdsWithin] with l (hl : 0 < l)
    have := h.prob l hl
    have := one_sub_cf_add_le (μ l) s t he
    rw [cf_eq_exp h hl, cf_eq_exp h hl, cf_eq_exp h hl] at this
    have := mul_le_mul_of_nonneg_left this (inv_pos.2 hl).le
    linarith
  set A := √(expo μ s); set B := √(expo μ t)
  have hA : 0 ≤ A := sqrt_nonneg _
  have hB : 0 ≤ B := sqrt_nonneg _
  have hA2 : A ^ 2 = expo μ s := sq_sqrt (expo_nonneg h s)
  have hB2 : B ^ 2 = expo μ t := sq_sqrt (expo_nonneg h t)
  refine le_of_forall_pos_le_add fun d hd => ?_
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have hd' := half_pos hd
  have ha : 0 < A + d / 2 := by linarith
  have hb : 0 < B + d / 2 := by linarith
  have k := key ((B + d / 2) / (A + d / 2)) (div_pos hb ha)
  rw [← hA2, ← hB2, one_div_div] at k
  have k1 : (1 + (B + d / 2) / (A + d / 2)) * A ^ 2 ≤ (1 + (B + d / 2) / (A + d / 2)) * (A + d / 2) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA (by linarith) 2) (by positivity)
  have k2 : (1 + (A + d / 2) / (B + d / 2)) * B ^ 2 ≤ (1 + (A + d / 2) / (B + d / 2)) * (B + d / 2) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB (by linarith) 2) (by positivity)
  have k3 : (1 + (B + d / 2) / (A + d / 2)) * (A + d / 2) ^ 2 + (1 + (A + d / 2) / (B + d / 2)) * (B + d / 2) ^ 2 = (A + B + d) ^ 2 := by
    field_simp; ring
  linarith

end semigroup

end Walk
