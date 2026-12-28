import Walk.One

/-! From `p = 1` to `1 < p < 2`: `t^(-1-p)` is a mixture of `t^(-2) exp (-σ t²)`, and `ψ + σ t²` is again an exponent. -/

namespace Walk

open Real Set MeasureTheory
open scoped ENNReal

variable {ψ : ℝ → ℝ} {p : ℝ}

lemma ne_top_of_mul {a b : ℝ≥0∞} (ha : a ≠ 0) (h : a * b ≠ ∞) : b ≠ ∞ := fun hb => h (by rw [hb, ENNReal.mul_top ha])

lemma IsExponent.add_sq (hψ : IsExponent ψ) {σ : ℝ} (hσ : 0 ≤ σ) : IsExponent fun t => ψ t + σ * t ^ 2 where
  cont := hψ.cont.add (by fun_prop)
  nonneg t := add_nonneg (hψ.nonneg t) (by positivity)
  sub s t := by
    have h1 := hψ.sub s t
    set A := √(ψ s); set B := √(ψ t)
    have hA : A ^ 2 = ψ s := sq_sqrt (hψ.nonneg s)
    have hB : B ^ 2 = ψ t := sq_sqrt (hψ.nonneg t)
    have hA0 : 0 ≤ A := sqrt_nonneg _
    have hB0 : 0 ≤ B := sqrt_nonneg _
    have hC : ψ (s + t) ≤ (A + B) ^ 2 := by
      rw [← sq_sqrt (hψ.nonneg (s + t))]; exact pow_le_pow_left₀ (sqrt_nonneg _) h1 2
    set U := √(ψ s + σ * s ^ 2); set V := √(ψ t + σ * t ^ 2)
    have hU : U ^ 2 = ψ s + σ * s ^ 2 := sq_sqrt (by have := hψ.nonneg s; positivity)
    have hV : V ^ 2 = ψ t + σ * t ^ 2 := sq_sqrt (by have := hψ.nonneg t; positivity)
    have hUV : A * B + σ * (s * t) ≤ U * V := by
      refine le_of_sq_le_sq ?_ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
      rw [mul_pow, hU, hV, ← hA, ← hB]
      nlinarith [mul_nonneg hσ (sq_nonneg (A * t - B * s))]
    refine sqrt_le_iff.2 ⟨add_nonneg (sqrt_nonneg _) (sqrt_nonneg _), ?_⟩
    nlinarith

lemma isExponent_sq {σ : ℝ} (hσ : 0 ≤ σ) : IsExponent fun t => σ * t ^ 2 := by
  have h : IsExponent fun _ : ℝ => (0 : ℝ) := ⟨continuous_const, fun _ => le_rfl, fun _ _ => by simp⟩
  simpa using h.add_sq hσ

lemma mom_ne_top_of_le (h0 : 0 < p) (h2 : p < 2) (hψ : IsExponent ψ) {C l : ℝ} (hC : ∀ t, ψ t ≤ C * t ^ 2) (hl : 0 < l) : mom p ψ l ≠ ∞ := by
  have hC0 : 0 ≤ C := by have := (hψ.nonneg 1).trans (hC 1); simpa using this
  have hm : Measurable fun t : ℝ => (1 - exp (-(l * ψ t))) / t ^ (1 + p) := by have := hψ.cont.measurable; fun_prop
  have hi : IntegrableOn (fun t : ℝ => (1 - exp (-(l * ψ t))) / t ^ (1 + p)) (Ioi 0) := by
    have h01 : ∀ t, 0 ≤ 1 - exp (-(l * ψ t)) := fun t => by
      have := exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hl.le (hψ.nonneg t))); linarith
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · have hi : IntegrableOn (fun t : ℝ => l * C * t ^ (1 - p)) (Ioc 0 1) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
      refine hi.mono' hm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun t ht => ?_))
      have ht0 := ht.1
      rw [norm_div, Real.norm_of_nonneg (h01 t), Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity), mul_assoc, ← rpow_add ht0,
        show 1 - p + (1 + p) = 2 by ring, rpow_two]
      have := add_one_le_exp (-(l * ψ t))
      nlinarith [mul_le_mul_of_nonneg_left (hC t) hl.le]
    · have hi := integrableOn_Ioi_rpow_of_lt (show -(1 + p) < -1 by linarith) one_pos
      refine hi.mono' hm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t (ht : 1 < t) => ?_))
      have ht0 : 0 < t := by linarith
      rw [norm_div, Real.norm_of_nonneg (h01 t), Real.norm_of_nonneg (by positivity), rpow_neg ht0.le, div_eq_mul_inv]
      exact mul_le_of_le_one_left (by positivity) (by linarith [exp_pos (-(l * ψ t))])
  exact (hi.lintegral_lt_top).ne

lemma mom_one_ne_top (h1 : 1 ≤ p) (hψ : IsExponent ψ) {l : ℝ} (hl : 0 < l) (h : mom p ψ l ≠ ∞) : mom 1 ψ l ≠ ∞ := by
  have hi : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-2 : ℝ)) ≠ ∞ := (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).lintegral_lt_top.ne
  have h01 : ∀ t, 0 ≤ 1 - exp (-(l * ψ t)) := fun t => by
    have := exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hl.le (hψ.nonneg t))); linarith
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, hi⟩) ?_
  rw [mom, mom, ← Ioc_union_Ioi_eq_Ioi zero_le_one, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  refine add_le_add ((setLIntegral_mono' measurableSet_Ioc fun t ht => ?_).trans (lintegral_mono_set subset_union_left)) (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_)
  · refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (h01 t) (rpow_pos_of_pos ht.1 _) (rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)))
  · have ht0 : 0 < t := one_pos.trans ht
    refine ENNReal.ofReal_le_ofReal ?_
    rw [rpow_neg ht0.le, show (1 : ℝ) + 1 = 2 by norm_num, div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (by linarith [exp_pos (-(l * ψ t))])

/-- For the Gaussian exponent nothing grows. -/
lemma mom_one_sq {k l σ : ℝ} (hk : 0 < k) (hl : 0 < l) (hσ : 0 ≤ σ) :
    ENNReal.ofReal (1 / √k) * mom 1 (fun t => σ * t ^ 2) k = ENNReal.ofReal (1 / √l) * mom 1 (fun t => σ * t ^ 2) l := by
  rw [mom_eq_slabs (isExponent_sq hσ) hk, mom_eq_slabs (isExponent_sq hσ) hl]
  refine setLIntegral_congr_fun measurableSet_Ioi fun q (hq : 0 < q) => ?_
  congr 1
  have hlev : lev (fun t => σ * t ^ 2) q = ∅ ∨ lev (fun t => σ * t ^ 2) q = Ioi 0 := by
    have : ∀ t, 0 < t → (√(σ * t ^ 2) < q * t ↔ √σ < q) := fun t ht => by
      rw [sqrt_mul hσ, sqrt_sq ht.le]; exact mul_lt_mul_iff_left₀ ht
    by_cases h : √σ < q
    · right; ext t; exact ⟨fun ht => ht.1, fun ht => ⟨ht, (this t ht).2 h⟩⟩
    · left; ext t; simp only [lev, mem_ofPred_eq, mem_empty_iff_false, iff_false]; exact fun ht => h ((this t ht.1).1 ht.2)
  rw [slab_eq hk hq, slab_eq hl hq]
  rcases hlev with h | h <;> rw [h]
  · rw [sdiff_empty, integral_slice_Ioi (mul_pos (sqrt_pos.2 hk) hq), integral_slice_Ioi (mul_pos (sqrt_pos.2 hl) hq)]
  · simp

/-- The part of the moment at mixing parameter `σ`. -/
noncomputable def part (ψ : ℝ → ℝ) (σ l : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / √l) * ∫⁻ t in Ioi 0, ENNReal.ofReal (exp (-(l * (σ * t ^ 2))) * (1 - exp (-(l * ψ t))) / t ^ (2 : ℝ))

lemma part_add (hψ : IsExponent ψ) {σ l : ℝ} (hσ : 0 ≤ σ) (hl : 0 < l) :
    part ψ σ l + ENNReal.ofReal (1 / √l) * mom 1 (fun t => σ * t ^ 2) l = ENNReal.ofReal (1 / √l) * mom 1 (fun t => ψ t + σ * t ^ 2) l := by
  have := hψ.cont.measurable
  rw [part, mom, mom, ← mul_add, ← lintegral_add_left (by fun_prop)]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  have e1 := exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hl.le (hψ.nonneg t)))
  have e2 := exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hl.le (mul_nonneg hσ (sq_nonneg t))))
  rw [← ENNReal.ofReal_add (div_nonneg (mul_nonneg (exp_pos _).le (by linarith)) (by positivity)) (div_nonneg (by linarith) (by positivity)),
    show (1 : ℝ) + 1 = 2 by norm_num, ← add_div]
  congr 2
  rw [mul_add, neg_add, exp_add]; ring

lemma part_lt (hψ : IsExponent ψ) {k l σ : ℝ} (hσ : 0 < σ) (hk : 0 < k) (hkl : k < l) (hfin : mom 1 ψ k ≠ ∞) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : √(ψ a) / a < √(ψ b) / b) : part ψ σ k < part ψ σ l := by
  have hl := hk.trans hkl
  have hG : mom 1 (fun t => σ * t ^ 2) k ≠ ∞ := mom_ne_top_of_le one_pos one_lt_two (isExponent_sq hσ.le) (fun t => le_rfl) hk
  have hG' : ENNReal.ofReal (1 / √k) * mom 1 (fun t => σ * t ^ 2) k ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG
  have hfin' : part ψ σ k ≠ ∞ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hfin (setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ENNReal.ofReal_le_ofReal ?_))
    have e1 := exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hk.le (hψ.nonneg t)))
    have e2 := exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hk.le (mul_nonneg hσ.le (sq_nonneg t))))
    rw [show (1 : ℝ) + 1 = 2 by norm_num]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by linarith) e2) (by positivity)
  have hr : ∀ t, 0 < t → √(ψ t + σ * t ^ 2) / t = √((√(ψ t) / t) ^ 2 + σ) := fun t ht => by
    rw [div_pow, sq_sqrt (hψ.nonneg t), ← sqrt_sq ht.le, ← sqrt_div' _ (sq_nonneg t), sqrt_sq ht.le]
    congr 1; field_simp
  have h := mom_one_lt (hψ.add_sq hσ.le) hk hkl (ne_top_of_mul (a := ENNReal.ofReal (1 / √k)) (by
      simpa using sqrt_pos.2 hk) (by rw [← part_add hψ hσ.le hk]; exact ENNReal.add_ne_top.2 ⟨hfin', hG'⟩)) ha hb
    (by rw [hr a ha, hr b hb]; exact sqrt_lt_sqrt (by positivity) (by have := pow_lt_pow_left₀ hab (by positivity) two_ne_zero; linarith))
  rw [← part_add hψ hσ.le hk, ← part_add hψ hσ.le hl, mom_one_sq hk hl hσ.le] at h
  exact lt_of_add_lt_add_right h

lemma gamma_mix {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    ∫⁻ σ in Ioi 0, ENNReal.ofReal (σ ^ (b - 1) * exp (-(r * σ))) = ENNReal.ofReal (r ^ (-b) * Gamma b) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi hb hr
  rw [one_div, inv_rpow hr.le, ← rpow_neg hr.le] at h
  rw [← h, ofReal_integral_eq_lintegral_ofReal]
  · refine not_imp_comm.1 integral_undef ?_
    rw [h]; exact (mul_pos (rpow_pos_of_pos hr _) (Gamma_pos_of_pos hb)).ne'
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun σ (hσ : 0 < σ) => by positivity)

lemma mom_eq_mix (hψ : IsExponent ψ) (h1 : 1 < p) {l : ℝ} (hl : 0 < l) :
    ENNReal.ofReal (Gamma ((p - 1) / 2)) * (ENNReal.ofReal (l ^ (-(p / 2))) * mom p ψ l) = ∫⁻ σ in Ioi 0, ENNReal.ofReal (σ ^ ((p - 1) / 2 - 1)) * part ψ σ l := by
  have hb : 0 < (p - 1) / 2 := by linarith
  have hψm := hψ.cont.measurable
  have hswap := lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume.restrict (Ioi (0 : ℝ)))
    (f := fun σ t => ENNReal.ofReal (σ ^ ((p - 1) / 2 - 1)) * (ENNReal.ofReal (1 / √l) * ENNReal.ofReal (exp (-(l * (σ * t ^ 2))) * (1 - exp (-(l * ψ t))) / t ^ (2 : ℝ))))
    (by fun_prop)
  have e1 : ∀ σ, ENNReal.ofReal (σ ^ ((p - 1) / 2 - 1)) * part ψ σ l = ∫⁻ t in Ioi 0, ENNReal.ofReal (σ ^ ((p - 1) / 2 - 1)) *
      (ENNReal.ofReal (1 / √l) * ENNReal.ofReal (exp (-(l * (σ * t ^ 2))) * (1 - exp (-(l * ψ t))) / t ^ (2 : ℝ))) := fun σ => by
    rw [part, lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
  simp_rw [e1]
  rw [hswap, mom, ← mul_assoc, ← ENNReal.ofReal_mul (Gamma_pos_of_pos hb).le, ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  have hE : 0 ≤ 1 - exp (-(l * ψ t)) := by have := exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hl.le (hψ.nonneg t))); linarith
  have hs := sqrt_pos.2 hl
  have e2 : ∫⁻ σ in Ioi 0, ENNReal.ofReal (σ ^ ((p - 1) / 2 - 1)) * (ENNReal.ofReal (1 / √l) * ENNReal.ofReal (exp (-(l * (σ * t ^ 2))) * (1 - exp (-(l * ψ t))) / t ^ (2 : ℝ)))
      = ∫⁻ σ in Ioi 0, ENNReal.ofReal (1 / √l * ((1 - exp (-(l * ψ t))) / t ^ (2 : ℝ))) * ENNReal.ofReal (σ ^ ((p - 1) / 2 - 1) * exp (-(l * t ^ 2 * σ))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun σ (hσ : 0 < σ) => ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show l * (σ * t ^ 2) = l * t ^ 2 * σ by ring]; ring
  rw [e2, lintegral_const_mul _ (by fun_prop), gamma_mix hb (by positivity), ← ENNReal.ofReal_mul (Gamma_pos_of_pos hb |>.le.trans' (by rfl) |> fun h => mul_nonneg h (by positivity)),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e3 : (l * t ^ 2) ^ (-((p - 1) / 2)) = l ^ (-((p - 1) / 2)) * t ^ (-(p - 1)) := by
    rw [mul_rpow hl.le (by positivity), ← rpow_natCast t 2, ← rpow_mul ht.le]; congr 2; push_cast; ring
  have e4 : l ^ (-(p / 2)) = l ^ (-((p - 1) / 2)) * (√l)⁻¹ := by
    rw [sqrt_eq_rpow, ← rpow_neg hl.le, ← rpow_add hl]; congr 1; ring
  have e5 : t ^ (1 + p) = t ^ (2 : ℝ) * t ^ (p - 1) := by rw [← rpow_add ht]; congr 1; ring
  rw [e3, e4, e5, rpow_neg ht.le]
  have := rpow_pos_of_pos ht (p - 1)
  field_simp

/-- The growth theorem for `1 ≤ p < 2`, on the side of the exponent. -/
theorem mom_lt (h1 : 1 ≤ p) (h2 : p < 2) (hψ : IsExponent ψ) {k l : ℝ} (hk : 0 < k) (hkl : k < l) (hfin : mom p ψ k ≠ ∞) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : √(ψ a) / a < √(ψ b) / b) : ENNReal.ofReal (k ^ (-(p / 2))) * mom p ψ k < ENNReal.ofReal (l ^ (-(p / 2))) * mom p ψ l := by
  have hl := hk.trans hkl
  rcases h1.eq_or_lt with rfl | h1
  · have e : ∀ l : ℝ, 0 < l → l ^ (-((1 : ℝ) / 2)) = 1 / √l := fun l hl => by rw [rpow_neg hl.le, ← sqrt_eq_rpow, one_div]
    rw [e k hk, e l hl]; exact mom_one_lt hψ hk hkl hfin ha hb hab
  have hG : ENNReal.ofReal (Gamma ((p - 1) / 2)) ≠ 0 := by simpa using Gamma_pos_of_pos (show 0 < (p - 1) / 2 by linarith)
  refine (ENNReal.mul_lt_mul_iff_right hG ENNReal.ofReal_ne_top).1 ?_
  have hf : ENNReal.ofReal (Gamma ((p - 1) / 2)) * (ENNReal.ofReal (k ^ (-(p / 2))) * mom p ψ k) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
  rw [mom_eq_mix hψ h1 hk] at hf ⊢
  rw [mom_eq_mix hψ h1 hl]
  have hψm := hψ.cont.measurable
  refine lintegral_strict_mono (by simp [Measure.restrict_eq_zero]) ?_ hf ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun σ (hσ : 0 < σ) => ?_))
  · unfold part
    refine (Measurable.mul (by fun_prop) (Measurable.const_mul ?_ _)).aemeasurable
    exact Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi 0))
      (f := fun z : ℝ × ℝ => ENNReal.ofReal (exp (-(l * (z.1 * z.2 ^ 2))) * (1 - exp (-(l * ψ z.2))) / z.2 ^ (2 : ℝ))) (by fun_prop)
  · exact (ENNReal.mul_lt_mul_iff_right (by simpa using rpow_pos_of_pos hσ _) ENNReal.ofReal_ne_top).2
      (part_lt hψ hσ hk hkl (mom_one_ne_top h1.le hψ hk hfin) ha hb hab)

end Walk
