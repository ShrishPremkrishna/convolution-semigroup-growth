import Walk.Slice

/-! The growth theorem for exponents: with `√ψ` subadditive, `l^(-1/2) ∫ (1 - exp (-l ψ(t))) t^(-2) dt` increases in `l`. -/

namespace Walk

open Real Set MeasureTheory
open scoped ENNReal

/-- What the proof needs of the exponent. -/
structure IsExponent (ψ : ℝ → ℝ) : Prop where
  cont : Continuous ψ
  nonneg : ∀ t, 0 ≤ ψ t
  sub : ∀ s t, √(ψ (s + t)) ≤ √(ψ s) + √(ψ t)

/-- `∫_0^∞ (1 - exp (-l ψ(t))) t^(-1-p) dt`. -/
noncomputable def mom (p : ℝ) (ψ : ℝ → ℝ) (l : ℝ) : ℝ≥0∞ := ∫⁻ t in Ioi 0, ENNReal.ofReal ((1 - exp (-(l * ψ t))) / t ^ (1 + p))

/-- The set `{t > 0 : √ψ(t) < q t}`. -/
def lev (ψ : ℝ → ℝ) (q : ℝ) : Set ℝ := {t | 0 < t ∧ √(ψ t) < q * t}

noncomputable def slab (ψ : ℝ → ℝ) (l q : ℝ) : ℝ≥0∞ := ∫⁻ t in Ioi 0 \ lev ψ q, ENNReal.ofReal (√l * q * exp (-(√l * q * t) ^ 2))

variable {ψ : ℝ → ℝ} (hψ : IsExponent ψ)
include hψ

lemma isOpen_lev (q : ℝ) : IsOpen (lev ψ q) := by
  have h : IsOpen {t : ℝ | √(ψ t) < q * t} := isOpen_lt hψ.cont.sqrt (continuous_const.mul continuous_id)
  have h0 : IsOpen {t : ℝ | 0 < t} := isOpen_Ioi
  have e : lev ψ q = {t : ℝ | 0 < t} ∩ {t : ℝ | √(ψ t) < q * t} := rfl
  rw [e]; exact h0.inter h

lemma lev_add (q : ℝ) : ∀ a ∈ lev ψ q, ∀ b ∈ lev ψ q, a + b ∈ lev ψ q := fun a ha b hb =>
  ⟨add_pos ha.1 hb.1, (hψ.sub a b).trans_lt (by have := add_lt_add ha.2 hb.2; linarith)⟩

omit hψ in
lemma slab_eq {l q : ℝ} (hl : 0 < l) (hq : 0 < q) :
    slab ψ l q = ENNReal.ofReal (∫ t in Ioi 0 \ lev ψ q, √l * q * exp (-(√l * q * t) ^ 2)) := by
  have hr : 0 < √l * q := mul_pos (sqrt_pos.2 hl) hq
  rw [slab, ofReal_integral_eq_lintegral_ofReal ((integrable_exp_mul hr).const_mul _).integrableOn (.of_forall fun t => by positivity)]

lemma slab_lt {k l q : ℝ} (hk : 0 < k) (hkl : k < l) (hq : 0 < q) (hne : (lev ψ q).Nonempty) (hprop : lev ψ q ≠ Ioi 0) :
    slab ψ k q < slab ψ l q := by
  have h := slice_lt (isOpen_lev hψ q) (fun t ht => ht.1) hne (lev_add hψ q) hprop (mul_pos (sqrt_pos.2 hk) hq)
    (mul_lt_mul_of_pos_right (sqrt_lt_sqrt hk.le hkl) hq)
  rw [slab_eq hk hq, slab_eq (hk.trans hkl) hq]
  refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (integral_nonneg fun t => ?_)).2 h
  have := sqrt_nonneg k; positivity

lemma slab_le {k l q : ℝ} (hk : 0 < k) (hkl : k < l) (hq : 0 < q) : slab ψ k q ≤ slab ψ l q := by
  by_cases hne : (lev ψ q).Nonempty
  · by_cases hprop : lev ψ q = Ioi 0
    · simp [slab, hprop]
    · exact (slab_lt hψ hk hkl hq hne hprop).le
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [slab_eq hk hq, slab_eq (hk.trans hkl) hq, hne, sdiff_empty, integral_slice_Ioi (mul_pos (sqrt_pos.2 hk) hq),
      integral_slice_Ioi (mul_pos (sqrt_pos.2 (hk.trans hkl)) hq)]

end Walk
