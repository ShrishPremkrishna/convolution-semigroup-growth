import Walk.Growth

/-! The integral cut into the levels of `√ψ(t) / t`. -/

namespace Walk

open Real Set MeasureTheory
open scoped ENNReal

variable {ψ : ℝ → ℝ} (hψ : IsExponent ψ)
include hψ

omit hψ in
/-- One point `t`, cut into the levels `q ≤ √ψ(t) / t`. -/
lemma levels {l t : ℝ} (hl : 0 < l) (ht : 0 < t) (hn : 0 ≤ ψ t) :
    ENNReal.ofReal (1 / √l) * ENNReal.ofReal ((1 - exp (-(l * ψ t))) / t ^ (2 : ℝ)) =
      ∫⁻ q in Ioc 0 (√(ψ t) / t), ENNReal.ofReal (2 * (√l * q * exp (-(√l * q * t) ^ 2))) := by
  have hs := sqrt_pos.2 hl
  have hs2 : √l ^ 2 = l := sq_sqrt hl.le
  have hn2 : √(ψ t) ^ 2 = ψ t := sq_sqrt hn
  have h0 : 0 ≤ √(ψ t) / t := by positivity
  have hd : ∀ q : ℝ, HasDerivAt (fun q => -(1 / (√l * t ^ 2)) * exp (-(√l * q * t) ^ 2)) (2 * (√l * q * exp (-(√l * q * t) ^ 2))) q := by
    intro q
    have h1 : HasDerivAt (fun q : ℝ => √l * q * t) (√l * t) q := by simpa using ((hasDerivAt_id q).const_mul (√l)).mul_const t
    have h2 : HasDerivAt (fun q : ℝ => exp (-(√l * q * t) ^ 2)) (-(2 * (√l * q * t)) * exp (-(√l * q * t) ^ 2) * (√l * t)) q := hasDerivAt_exp_sq_comp h1
    refine HasDerivAt.congr_deriv (h2.const_mul _) ?_
    field_simp
  have hc : Continuous fun q : ℝ => 2 * (√l * q * exp (-(√l * q * t) ^ 2)) := by fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => hd q) (hc.intervalIntegrable 0 (√(ψ t) / t))
  rw [← ofReal_integral_eq_lintegral_ofReal ((hc.integrableOn_Icc (a := 0) (b := √(ψ t) / t)).mono_set Ioc_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun q hq => by have := hq.1; positivity)),
    ← intervalIntegral.integral_of_le h0, hi, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e : (√l * (√(ψ t) / t) * t) ^ 2 = l * ψ t := by rw [mul_assoc, div_mul_cancel₀ _ ht.ne', mul_pow, hs2, hn2]
  rw [e, rpow_two]
  simp only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, exp_zero]
  field_simp; ring

/-- The whole integral, cut into levels. -/
lemma mom_eq_slabs {l : ℝ} (hl : 0 < l) : ENNReal.ofReal (1 / √l) * mom 1 ψ l = ∫⁻ q in Ioi 0, 2 * slab ψ l q := by
  have hm : Measurable fun x : ℝ × ℝ => {x : ℝ × ℝ | x.2 * x.1 ≤ √(ψ x.1)}.indicator
      (fun x => ENNReal.ofReal (2 * (√l * x.2 * exp (-(√l * x.2 * x.1) ^ 2)))) x := by
    refine Measurable.indicator (by fun_prop) (measurableSet_le (by fun_prop) ?_)
    exact (hψ.cont.sqrt.comp continuous_fst).measurable
  rw [mom, ← lintegral_const_mul _ (by have := hψ.cont.measurable; fun_prop)]
  calc _ = ∫⁻ t in Ioi 0, ∫⁻ q in Ioi 0, {x : ℝ × ℝ | x.2 * x.1 ≤ √(ψ x.1)}.indicator
        (fun x => ENNReal.ofReal (2 * (√l * x.2 * exp (-(√l * x.2 * x.1) ^ 2)))) (t, q) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
        rw [show (1 : ℝ) + 1 = 2 by norm_num, levels hl ht (hψ.nonneg t), ← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun q => ?_
        by_cases hq : 0 < q
        · by_cases h : q * t ≤ √(ψ t)
          · rw [indicator_of_mem (show q ∈ Ioc 0 _ from ⟨hq, (le_div_iff₀ ht).2 h⟩), indicator_of_mem (show q ∈ Ioi 0 from hq), indicator_of_mem (show (t, q) ∈ _ from h)]
          · rw [indicator_of_notMem (fun h' : q ∈ Ioc 0 _ => h ((le_div_iff₀ ht).1 h'.2)), indicator_of_mem (show q ∈ Ioi 0 from hq), indicator_of_notMem (show (t, q) ∉ _ from h)]
        · rw [indicator_of_notMem (fun h' : q ∈ Ioc 0 _ => hq h'.1), indicator_of_notMem (show q ∉ Ioi 0 from hq)]
    _ = ∫⁻ q in Ioi 0, ∫⁻ t in Ioi 0, {x : ℝ × ℝ | x.2 * x.1 ≤ √(ψ x.1)}.indicator
        (fun x => ENNReal.ofReal (2 * (√l * x.2 * exp (-(√l * x.2 * x.1) ^ 2)))) (t, q) := lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun q (hq : 0 < q) => ?_
        rw [slab, ← lintegral_const_mul _ (by fun_prop), ← lintegral_indicator measurableSet_Ioi,
          ← lintegral_indicator (MeasurableSet.diff measurableSet_Ioi (isOpen_lev hψ q).measurableSet)]
        refine lintegral_congr fun t => ?_
        have e : ENNReal.ofReal (2 * (√l * q * exp (-(√l * q * t) ^ 2))) = 2 * ENNReal.ofReal (√l * q * exp (-(√l * q * t) ^ 2)) := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
        by_cases ht : 0 < t
        · by_cases h : q * t ≤ √(ψ t)
          · rw [indicator_of_mem (show t ∈ Ioi 0 from ht), indicator_of_mem (show (t, q) ∈ _ from h),
              indicator_of_mem (show t ∈ Ioi 0 \ lev ψ q from ⟨ht, fun h' => not_lt.2 h h'.2⟩), ← e]
          · rw [indicator_of_mem (show t ∈ Ioi 0 from ht), indicator_of_notMem (show (t, q) ∉ _ from h),
              indicator_of_notMem (show t ∉ Ioi 0 \ lev ψ q from fun h' => h'.2 ⟨ht, not_le.1 h⟩)]
        · rw [indicator_of_notMem (show t ∉ Ioi 0 from ht), indicator_of_notMem (show t ∉ Ioi 0 \ lev ψ q from fun h' => ht h'.1)]

end Walk
