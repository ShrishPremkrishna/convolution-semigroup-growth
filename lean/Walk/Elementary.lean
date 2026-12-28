import Walk.Main

/-! What follows without the lemma on additive semigroups: `n^p E|Y_t|^p ≤ E|Y_{n²t}|^p`, concavity in the time, growth like `√t` up to the constant `2√2/3`,
and the growth when `ψ(s)/s²` is nonincreasing. All but the constant holds for `0 < p < 2`. Only the moment formula of `Walk.Main` is used, not its growth theorem. -/

namespace Walk

open Real Set MeasureTheory
open scoped ENNReal

section exponents
variable {ψ : ℝ → ℝ} {p : ℝ}

/-- If `ψ(cs) ≤ c² ψ(s)`, the substitution `s ↦ cs` compares the times `t` and `c² t`. -/
lemma mom_dilate (hm : Measurable ψ) {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (hψ : ∀ s, 0 < s → ψ (c * s) ≤ c ^ 2 * ψ s) :
    ENNReal.ofReal (c ^ p) * mom p ψ t ≤ mom p ψ (c ^ 2 * t) := by
  have e : mom p ψ t = ∫⁻ s in Ioi 0, ENNReal.ofReal c * ENNReal.ofReal ((1 - exp (-(t * ψ (c * s)))) / (c * s) ^ (1 + p)) := by
    have hpre : (fun s => c * s) ⁻¹' Ioi 0 = Ioi 0 := by ext s; simp [hc]
    have hf : Measurable fun s => ENNReal.ofReal ((1 - exp (-(t * ψ s))) / s ^ (1 + p)) := by fun_prop
    rw [lintegral_const_mul _ (by fun_prop), mom]
    have h1 := setLIntegral_map (μ := volume) measurableSet_Ioi hf (measurable_const_mul c) (s := Ioi (0 : ℝ))
    rw [hpre] at h1
    rw [← h1, ← smul_eq_mul, ← lintegral_smul_measure, ← Measure.restrict_smul]
    have h2 := Real.smul_map_volume_mul_left hc.ne'
    rw [abs_of_pos hc] at h2
    rw [h2]
  rw [e, mom, ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_mono' measurableSet_Ioi fun s (hs : 0 < s) => ?_
  rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : c ^ p * (c * ((1 - exp (-(t * ψ (c * s)))) / (c * s) ^ (1 + p))) = (1 - exp (-(t * ψ (c * s)))) / s ^ (1 + p) := by
    rw [mul_rpow hc.le hs.le, rpow_add hc, rpow_one]
    have := rpow_pos_of_pos hc p; have := rpow_pos_of_pos hs (1 + p); field_simp
  rw [h3]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have := exp_le_exp.2 (show -(c ^ 2 * t * ψ s) ≤ -(t * ψ (c * s)) by nlinarith [mul_le_mul_of_nonneg_left (hψ s hs) ht.le])
  linarith

lemma sqrt_nat_mul_le (hψ : IsExponent ψ) (s : ℝ) (n : ℕ) : √(ψ ((n + 1 : ℕ) * s)) ≤ (n + 1 : ℕ) * √(ψ s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := hψ.sub ((n + 1 : ℕ) * s) s
    rw [show ((n + 1 + 1 : ℕ) : ℝ) * s = (n + 1 : ℕ) * s + s by push_cast; ring]
    push_cast at *; linarith

/-- `ψ(ns) ≤ n² ψ(s)`. -/
lemma nat_mul_le (hψ : IsExponent ψ) {n : ℕ} (hn : 0 < n) (s : ℝ) : ψ (n * s) ≤ (n : ℝ) ^ 2 * ψ s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_nat_mul_le hψ s m) 2
  rwa [sq_sqrt (hψ.nonneg _), mul_pow, sq_sqrt (hψ.nonneg _)] at h

/-- `mom` is concave in the time. -/
lemma mom_concave (hψ : IsExponent ψ) {k l a b : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ENNReal.ofReal a * mom p ψ k + ENNReal.ofReal b * mom p ψ l ≤ mom p ψ (a * k + b * l) := by
  have := hψ.cont.measurable
  rw [mom, mom, mom, ← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop), ← lintegral_add_left (by fun_prop)]
  refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb]
  have hc := convexOn_exp.2 (mem_univ (-(k * ψ t))) (mem_univ (-(l * ψ t))) ha hb hab
  simp only [smul_eq_mul] at hc
  rw [show a * -(k * ψ t) + b * -(l * ψ t) = -((a * k + b * l) * ψ t) by ring] at hc
  have h1 : ∀ {u : ℝ}, 0 ≤ u → 0 ≤ (1 - exp (-(u * ψ t))) / t ^ (1 + p) := fun hu => by
    have := exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hu (hψ.nonneg t)))
    exact div_nonneg (by linarith) (by positivity)
  rw [← ENNReal.ofReal_add (mul_nonneg ha (h1 hk)) (mul_nonneg hb (h1 hl)), ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
  linarith

end exponents

/-- A nonnegative concave function with `n f(t) ≤ f(n² t)` grows like the square root, up to the constant `2√2/3`. -/
theorem sqrt_growth_of_concaveOn {f : ℝ → ℝ} (hc : ConcaveOn ℝ (Ioi 0) f) (h0 : ∀ t, 0 < t → 0 ≤ f t) (hn : ∀ n : ℕ, 0 < n → ∀ t, 0 < t → n * f t ≤ f (n ^ 2 * t))
    {k l : ℝ} (hk : 0 < k) (hkl : k ≤ l) : 2 * √2 / 3 * √(l / k) * f k ≤ f l := by
  have hr : 1 ≤ l / k := (one_le_div hk).2 hkl
  set r := l / k with hrdef
  have hl : l = r * k := by rw [hrdef]; field_simp
  set n := ⌊√r⌋₊ with hndef
  have hr1 : 1 ≤ √r := one_le_sqrt.2 hr
  have hn1 : 1 ≤ n := (Nat.one_le_floor_iff _).2 hr1
  have hsq : √r ^ 2 = r := sq_sqrt (by linarith)
  have hle : (n : ℝ) ≤ √r := Nat.floor_le (sqrt_nonneg _)
  have hlt : √r < n + 1 := Nat.lt_floor_add_one _
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hd : (0 : ℝ) < 2 * n + 1 := by linarith
  have hb0 : 0 ≤ (r - n ^ 2) / (2 * n + 1) := div_nonneg (by nlinarith) hd.le
  have ha0 : 0 ≤ ((n + 1) ^ 2 - r) / (2 * n + 1) := div_nonneg (by nlinarith) hd.le
  have hab : ((n + 1) ^ 2 - r) / (2 * n + 1) + (r - n ^ 2) / (2 * n + 1) = 1 := by field_simp; ring
  have h := hc.2 (show (n : ℝ) ^ 2 * k ∈ Ioi 0 from mem_Ioi.2 (by positivity)) (show ((n : ℝ) + 1) ^ 2 * k ∈ Ioi 0 from mem_Ioi.2 (by positivity)) ha0 hb0 hab
  simp only [smul_eq_mul] at h
  rw [show ((n + 1) ^ 2 - r) / (2 * n + 1) * ((n : ℝ) ^ 2 * k) + (r - n ^ 2) / (2 * n + 1) * ((n + 1) ^ 2 * k) = l by rw [hl]; field_simp; ring] at h
  have h1 := mul_le_mul_of_nonneg_left (hn n hn1 k hk) ha0
  have h2 := mul_le_mul_of_nonneg_left (hn (n + 1) n.succ_pos k hk) hb0
  push_cast at h2
  have h3 : ((n + 1) ^ 2 - r) / (2 * n + 1) * (n * f k) + (r - n ^ 2) / (2 * n + 1) * ((n + 1) * f k) = (r + n * (n + 1)) / (2 * n + 1) * f k := by
    field_simp; ring
  have h4 : 2 * √2 / 3 * √r ≤ (r + n * (n + 1)) / (2 * n + 1) := by
    rw [le_div_iff₀ hd]
    have hs2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
    have hs0 := sqrt_nonneg 2
    have hx : 0 ≤ √r := sqrt_nonneg _
    refine le_of_sq_le_sq ?_ (by positivity)
    have h5 : (2 * √2 / 3 * √r * (2 * n + 1)) ^ 2 = 8 / 9 * r * (2 * n + 1) ^ 2 := by
      rw [show (2 * √2 / 3 * √r * (2 * n + 1)) ^ 2 = 4 / 9 * √2 ^ 2 * √r ^ 2 * (2 * n + 1) ^ 2 by ring, hs2, hsq]; ring
    rw [h5]
    have h6 : 8 / 9 * (2 * (n : ℝ) + 1) ^ 2 ≤ 4 * (n * (n + 1)) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ r), sq_nonneg (r - n * (n + 1))]
  have h7 := mul_le_mul_of_nonneg_right h4 (h0 k hk)
  linarith

/-- The symmetric normal inverse Gaussian exponent `δ (√(α² + s²) - α)` satisfies the condition of `monotoneOn_moment_of_antitoneOn`. -/
theorem antitoneOn_normalInverseGaussian {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ) : AntitoneOn (fun s => δ * (√(α ^ 2 + s ^ 2) - α) / s ^ 2) (Ioi 0) := by
  have e : ∀ s : ℝ, 0 < s → δ * (√(α ^ 2 + s ^ 2) - α) / s ^ 2 = δ / (√(α ^ 2 + s ^ 2) + α) := fun s hs => by
    have h1 : 0 < √(α ^ 2 + s ^ 2) := sqrt_pos.2 (by positivity)
    have h2 : √(α ^ 2 + s ^ 2) ^ 2 = α ^ 2 + s ^ 2 := sq_sqrt (by positivity)
    rw [div_eq_div_iff (by positivity) (by positivity)]; linear_combination δ * h2
  intro s (hs : 0 < s) t (ht : 0 < t) hst
  beta_reduce
  rw [e s hs, e t ht]
  have h1 : 0 < √(α ^ 2 + s ^ 2) := sqrt_pos.2 (by positivity)
  exact div_le_div_of_nonneg_left hδ (by positivity) (add_le_add_left (sqrt_le_sqrt (by nlinarith)) α)

section semigroup
variable {μ : ℝ → Measure ℝ} (h : IsSymmSemigroup μ) {p : ℝ}
include h

lemma ofReal_moment (h0 : 0 < p) (h2 : p < 2) (hi : Integrable (fun x => |x| ^ p) (μ 1)) {l : ℝ} (hl : 0 < l) :
    ENNReal.ofReal (∫ x, |x| ^ p ∂μ l) = ∫⁻ x, ENNReal.ofReal (|x| ^ p) ∂μ l := by
  have hm : Measurable fun x : ℝ => |x| ^ p := by fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => by positivity) hm.aestronglyMeasurable,
    ENNReal.ofReal_toReal (lintegral_ne_top h h0 h2 (lintegral_ofReal_ne_top (fun x => by positivity) hi) hl)]

lemma le_of_mom_le (h0 : 0 < p) (h2 : p < 2) (hi : Integrable (fun x => |x| ^ p) (μ 1)) {a k l : ℝ} (ha : 0 ≤ a) (hk : 0 < k) (hl : 0 < l)
    (hle : ENNReal.ofReal a * mom p (expo μ) k ≤ mom p (expo μ) l) : a * ∫ x, |x| ^ p ∂μ k ≤ ∫ x, |x| ^ p ∂μ l := by
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x => by positivity), ENNReal.ofReal_mul ha, ofReal_moment h h0 h2 hi hk, ofReal_moment h h0 h2 hi hl]
  rw [← lintegral_eq_mom h h0 h2 hk, ← lintegral_eq_mom h h0 h2 hl, mul_left_comm] at hle
  exact (ENNReal.mul_le_mul_iff_right (by simpa using cosConst_pos h0 h2) ENNReal.ofReal_ne_top).1 hle

/-- For whole `n ≥ 1` the moment at time `n² t` is at least `n^p` times the moment at time `t`. -/
theorem moment_nat_sq (h0 : 0 < p) (h2 : p < 2) (hi : Integrable (fun x => |x| ^ p) (μ 1)) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    (n : ℝ) ^ p * ∫ x, |x| ^ p ∂μ t ≤ ∫ x, |x| ^ p ∂μ (n ^ 2 * t) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact le_of_mom_le h h0 h2 hi (by positivity) ht (by positivity)
    (mom_dilate (continuous_expo h).measurable hn' ht fun s _ => nat_mul_le (isExponent_expo h) hn s)

/-- The moment is concave in the time. -/
theorem concaveOn_moment (h0 : 0 < p) (h2 : p < 2) (hi : Integrable (fun x => |x| ^ p) (μ 1)) : ConcaveOn ℝ (Ioi 0) fun t => ∫ x, |x| ^ p ∂μ t := by
  refine ⟨convex_Ioi 0, fun k (hk : 0 < k) l (hl : 0 < l) a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hs : 0 < a * k + b * l := (convex_Ioi (0 : ℝ)) hk hl ha hb hab
  have hc : ENNReal.ofReal (cosConst p) ≠ 0 := by simpa using cosConst_pos h0 h2
  have key := mom_concave (p := p) (isExponent_expo h) hk.le hl.le ha hb hab
  rw [← lintegral_eq_mom h h0 h2 hk, ← lintegral_eq_mom h h0 h2 hl, ← lintegral_eq_mom h h0 h2 hs, mul_left_comm, mul_left_comm (ENNReal.ofReal b), ← mul_add] at key
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x => by positivity), ENNReal.ofReal_add (mul_nonneg ha (integral_nonneg fun x => by positivity))
    (mul_nonneg hb (integral_nonneg fun x => by positivity)), ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb, ofReal_moment h h0 h2 hi hk, ofReal_moment h h0 h2 hi hl,
    ofReal_moment h h0 h2 hi hs]
  exact (ENNReal.mul_le_mul_iff_right hc ENNReal.ofReal_ne_top).1 key

/-- Growth like the square root of the time up to a constant, from the last two statements. -/
theorem first_moment_ge (hi : Integrable (fun x => x) (μ 1)) {k l : ℝ} (hk : 0 < k) (hkl : k ≤ l) :
    2 * √2 / 3 * √(l / k) * ∫ x, |x| ∂μ k ≤ ∫ x, |x| ∂μ l := by
  have hi' : Integrable (fun x => |x| ^ (1 : ℝ)) (μ 1) := by simpa using hi.abs
  have hc := concaveOn_moment h one_pos one_lt_two hi'
  have hn := fun (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) => moment_nat_sq h one_pos one_lt_two hi' hn ht
  simp only [rpow_one] at hc hn
  exact sqrt_growth_of_concaveOn hc (fun t _ => integral_nonneg fun x => abs_nonneg x) hn hk hkl

/-- If `ψ(s)/s²` is nonincreasing, where `ψ(s) = -log E cos (s Y_1)`, the normalized moment does not decrease, for all `0 < p < 2`. -/
theorem monotoneOn_moment_of_antitoneOn (h0 : 0 < p) (h2 : p < 2) (hi : Integrable (fun x => |x| ^ p) (μ 1))
    (ha : AntitoneOn (fun s => -log (∫ x, cos (s * x) ∂μ 1) / s ^ 2) (Ioi 0)) : MonotoneOn (fun t => (∫ x, |x| ^ p ∂μ t) / t ^ (p / 2)) (Ioi 0) := by
  intro k (hk : 0 < k) l (hl : 0 < l) hkl
  have hr : 1 ≤ l / k := (one_le_div hk).2 hkl
  have hc : 0 < √(l / k) := sqrt_pos.2 (by linarith)
  have hsq : √(l / k) ^ 2 = l / k := sq_sqrt (by linarith)
  have key := mom_dilate (p := p) (continuous_expo h).measurable hc hk fun s hs => by
    have := ha (mem_Ioi.2 hs) (mem_Ioi.2 (mul_pos hc hs)) (le_mul_of_one_le_left hs.le (one_le_sqrt.2 hr))
    simp only [] at this
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_pow] at this
    have hs2 : 0 < s ^ 2 := by positivity
    have h3 : expo μ (√(l / k) * s) * s ^ 2 ≤ √(l / k) ^ 2 * expo μ s * s ^ 2 := by
      have e : ∀ u, expo μ u = -log (∫ x, cos (u * x) ∂μ 1) := fun u => rfl
      rw [e, e]; linarith
    exact le_of_mul_le_mul_right h3 hs2
  rw [hsq, div_mul_cancel₀ l hk.ne'] at key
  have := le_of_mom_le h h0 h2 hi (by positivity) hk hl key
  rw [sqrt_eq_rpow, ← rpow_mul (by positivity), show 1 / 2 * p = p / 2 by ring, div_rpow hl.le hk.le, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
  beta_reduce
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith

end semigroup

end Walk
