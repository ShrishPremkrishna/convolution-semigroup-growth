import Walk.Kernel

/-! Open additive semigroups of positive numbers, and the integral of the kernel over them. -/

namespace Walk

open Real Set MeasureTheory

/-- The structure of open additive semigroups of positive numbers. -/
lemma semigroup_inf {A : Set ℝ} (hA : IsOpen A) (hpos : A ⊆ Ioi 0) (hne : A.Nonempty) (hadd : ∀ a ∈ A, ∀ b ∈ A, a + b ∈ A)
    (hprop : A ≠ Ioi 0) : ∃ x, 0 < x ∧ (∀ a ∈ A, x ≤ a) ∧ ∀ a ∈ A, a + x ∈ A := by
  have hbdd : BddBelow A := ⟨0, fun a ha => (hpos ha).le⟩
  have hnear : ∀ ε > 0, ∃ s ∈ A, s < sInf A + ε := fun ε hε => exists_lt_of_csInf_lt hne (by linarith)
  have hx0 : 0 ≤ sInf A := le_csInf hne fun a ha => (hpos ha).le
  have hle : ∀ a ∈ A, sInf A ≤ a := fun a ha => csInf_le hbdd ha
  refine ⟨sInf A, lt_of_le_of_ne hx0 fun h0 => hprop (Subset.antisymm hpos fun y (hy : 0 < y) => ?_), hle, fun a ha => ?_⟩
  · rw [← h0] at hnear
    obtain ⟨a, ha, hay⟩ := hnear y hy
    rw [zero_add] at hay
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hA a ha
    obtain ⟨s, hs, hsε⟩ := hnear ε hε
    rw [zero_add] at hsε
    have hs0 : 0 < s := hpos hs
    have hmul : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * s ∈ A := by
      intro n; induction n with
      | zero => simpa using hs
      | succ n ih => have := hadd _ ih _ hs; push_cast at this ⊢; convert this using 1; ring
    set m := ⌊(y - a) / s⌋₊
    have h1 : (m : ℝ) * s ≤ y - a := (le_div_iff₀ hs0).1 (Nat.floor_le (div_nonneg (by linarith) hs0.le))
    have h2 : y - a < (m + 1) * s := (div_lt_iff₀ hs0).1 (Nat.lt_floor_add_one _)
    have hin : y - m * s ∈ A := hb (by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
    rcases Nat.eq_zero_or_eq_succ_pred m with h | h
    · simpa [h] using hin
    · have := hadd _ hin _ (hmul m.pred); rw [← Nat.succ_eq_add_one, ← h] at this; simpa using this
  · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hA a ha
    obtain ⟨s, hs, hsε⟩ := hnear ε hε
    have := hadd _ (hb (show a - (s - sInf A) ∈ Metric.ball a ε by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hle s hs])) _ hs
    convert this using 1; ring

theorem integral_ker_neg {A : Set ℝ} (hA : IsOpen A) (hpos : A ⊆ Ioi 0) (hne : A.Nonempty)
    (hadd : ∀ a ∈ A, ∀ b ∈ A, a + b ∈ A) (hprop : A ≠ Ioi 0) : ∫ y in A, ker y < 0 := by
  obtain ⟨x, hx, hle, hsh⟩ := semigroup_inf hA hpos hne hadd hprop
  set G : ℝ → ℝ := fun y => min (cmp x y) 0 with hG
  have hGi : Integrable G := (integrable_cmp x).inf (integrable_zero _ _ _)
  have hGs : Integrable fun y => G (y + x) := hGi.comp_add_right x
  have hm := hA.measurableSet
  set A' : Set ℝ := (fun y => y - x) ⁻¹' A
  have hA' : A' ⊆ A := fun y (hy : y - x ∈ A) => by simpa using hsh _ hy
  have hm' : MeasurableSet A' := hm.preimage (measurable_id.sub_const x)
  have h1 : ∫ y in A, ker y < ∫ y in A, (G y - G (y + x)) := by
    have e := integral_sub (hGi.sub hGs).integrableOn (integrable_ker.integrableOn (s := A))
    simp only [Pi.sub_apply] at e
    rw [← sub_pos, ← e]
    have hpt : ∀ y ∈ A, 0 < G y - G (y + x) - ker y := fun y hy => sub_pos.2 (min_step hx (hle y hy))
    rw [setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' hm).2 (.of_forall fun y hy => (hpt y hy).le))
      ((hGi.sub hGs).sub integrable_ker).integrableOn]
    refine (hA.measure_pos volume hne).trans_le (measure_mono fun y hy => ⟨(hpt y hy).ne', hy⟩)
  have h2 : ∫ y in A, G (y + x) = ∫ y in A', G y := by
    rw [← integral_indicator hm, ← integral_indicator hm', ← integral_add_right_eq_self (A'.indicator G) x]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have : y + x ∈ A' ↔ y ∈ A := by simp [A']
    simp only []
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy, indicator_of_mem (this.2 hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy (this.1 h))]
  have h3 : ∫ y in A, (G y - G (y + x)) = ∫ y in A \ A', G y := by
    rw [integral_sub hGi.integrableOn hGs.integrableOn, h2, setIntegral_sdiff hm' hGi.integrableOn hA']
  have h4 : ∫ y in A \ A', G y ≤ 0 := integral_nonpos fun y => min_le_right _ _
  linarith

end Walk
