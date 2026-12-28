import Walk.Levels

/-! The growth theorem for `p = 1`, on the side of the exponent. -/

namespace Walk

open Real Set MeasureTheory
open scoped ENNReal

variable {ψ : ℝ → ℝ} (hψ : IsExponent ψ)
include hψ

/-- The growth theorem for `p = 1`. -/
theorem mom_one_lt {k l : ℝ} (hk : 0 < k) (hkl : k < l) (hfin : mom 1 ψ k ≠ ∞) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : √(ψ a) / a < √(ψ b) / b) : ENNReal.ofReal (1 / √k) * mom 1 ψ k < ENNReal.ofReal (1 / √l) * mom 1 ψ l := by
  have hf : ENNReal.ofReal (1 / √k) * mom 1 ψ k ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hl := hk.trans hkl
  have hm : AEMeasurable (fun q => 2 * slab ψ l q) (volume.restrict (Ioi 0)) := by
    have : Measurable fun x : ℝ × ℝ => {x : ℝ × ℝ | x.1 * x.2 ≤ √(ψ x.2)}.indicator
        (fun x => ENNReal.ofReal (√l * x.1 * exp (-(√l * x.1 * x.2) ^ 2))) x := by
      refine Measurable.indicator (by fun_prop) (measurableSet_le (by fun_prop) ?_)
      exact (hψ.cont.sqrt.comp continuous_snd).measurable
    refine ((this.lintegral_prod_right' (ν := volume.restrict (Ioi 0))).const_mul 2).aemeasurable.congr (.of_forall fun q => ?_)
    beta_reduce
    congr 1
    rw [slab, ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator (MeasurableSet.diff measurableSet_Ioi (isOpen_lev hψ q).measurableSet)]
    refine lintegral_congr fun t => ?_
    by_cases ht : 0 < t
    · by_cases h : q * t ≤ √(ψ t)
      · rw [indicator_of_mem (show t ∈ Ioi 0 from ht), indicator_of_mem (show (q, t) ∈ _ from h),
          indicator_of_mem (show t ∈ Ioi 0 \ lev ψ q from ⟨ht, fun h' => not_lt.2 h h'.2⟩)]
      · rw [indicator_of_mem (show t ∈ Ioi 0 from ht), indicator_of_notMem (show (q, t) ∉ _ from h),
          indicator_of_notMem (show t ∉ Ioi 0 \ lev ψ q from fun h' => h'.2 ⟨ht, not_le.1 h⟩)]
    · rw [indicator_of_notMem (show t ∉ Ioi 0 from ht), indicator_of_notMem (show t ∉ Ioi 0 \ lev ψ q from fun h' => ht h'.1)]
  rw [mom_eq_slabs hψ hk] at hf ⊢
  rw [mom_eq_slabs hψ hl]
  have ha0 : 0 ≤ √(ψ a) / a := by positivity
  refine lintegral_strict_mono_of_ae_le_of_ae_lt_on hm hf ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun q (hq : 0 < q) => mul_le_mul_right (slab_le hψ hk hkl hq) 2))
    (s := Ioo (√(ψ a) / a) (√(ψ b) / b)) ?_ (.of_forall fun q (hq : q ∈ Ioo _ _) => ?_)
  · rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 (fun q (hq : q ∈ Ioo (√(ψ a) / a) (√(ψ b) / b)) => mem_Ioi.2 (ha0.trans_lt hq.1)), volume_Ioo]
    simpa using hab
  · refine (ENNReal.mul_lt_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).2 (slab_lt hψ hk hkl (ha0.trans_lt hq.1) ⟨a, ha, (div_lt_iff₀ ha).1 hq.1⟩ fun h => ?_)
    have : b ∈ lev ψ q := h ▸ hb
    exact absurd ((lt_div_iff₀ hb).1 hq.2) (not_lt.2 this.2.le)

end Walk
