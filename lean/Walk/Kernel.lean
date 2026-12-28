import Mathlib

/-! The kernel inequality: `∫_A (1 - 2 y²) exp (-y²) dy < 0` for every open additive semigroup `A` of positive numbers, not empty and not everything. -/

namespace Walk

open Real Set MeasureTheory

noncomputable def ker (y : ℝ) : ℝ := (1 - 2 * y ^ 2) * exp (-y ^ 2)

noncomputable def maj (y : ℝ) : ℝ := (11 - 6 * y + 4 * y ^ 3) * exp (-y ^ 2)

/-- The comparison function: trapezoidal rule with step `x` and a bound for its error. -/
noncomputable def cmp (x y : ℝ) : ℝ := -(y * exp (-y ^ 2)) / x + ker y / 2 + x / 8 * maj y

lemma quartic_pos {z : ℝ} (hz : 0 < z) : 0 < 12 + 22 * z - 48 * z ^ 2 + 16 * z ^ 4 := by
  nlinarith [sq_nonneg (z ^ 2 - 23 / 20), mul_nonneg hz.le (sq_nonneg (z - 107 / 100)), sq_nonneg (z - 107 / 100), sq_nonneg (z ^ 2 - 107 / 100 * z)]

lemma hasDerivAt_exp_sq (y : ℝ) : HasDerivAt (fun y : ℝ => exp (-y ^ 2)) (-(2 * y) * exp (-y ^ 2)) y := by
  have := ((hasDerivAt_pow 2 y).neg).exp
  convert this using 1; simp; ring

lemma cmp_step {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : ker y < cmp x y - cmp x (y + x) := by
  set Q : ℝ → ℝ := fun s => (-(s * (x - s) / 2) * (4 * (y + s) ^ 3 - 6 * (y + s)) + (x - 2 * s) / 2 * (1 - 2 * (y + s) ^ 2) + (y + s)
    - x ^ 2 / 8 * (11 - 6 * (y + s) + 4 * (y + s) ^ 3)) * exp (-(y + s) ^ 2) with hQ
  have hd : ∀ s, HasDerivAt Q ((-(s * (x - s) / 2) * (-6 + 24 * (y + s) ^ 2 - 8 * (y + s) ^ 4)
      + x ^ 2 / 8 * (6 + 22 * (y + s) - 24 * (y + s) ^ 2 + 8 * (y + s) ^ 4)) * exp (-(y + s) ^ 2)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => y + s) 1 s := by simpa using (hasDerivAt_id s).const_add y
    have he : HasDerivAt (fun s : ℝ => exp (-(y + s) ^ 2)) (-(2 * (y + s)) * exp (-(y + s) ^ 2)) s := by
      exact HasDerivAt.congr_deriv ((hasDerivAt_exp_sq (y + s)).comp s h1) (mul_one _)
    have h0 := hasDerivAt_id s
    have hp : HasDerivAt (fun s : ℝ => -(s * (x - s) / 2) * (4 * (y + s) ^ 3 - 6 * (y + s)) + (x - 2 * s) / 2 * (1 - 2 * (y + s) ^ 2) + (y + s)
        - x ^ 2 / 8 * (11 - 6 * (y + s) + 4 * (y + s) ^ 3))
        (-((x - 2 * s) / 2) * (4 * (y + s) ^ 3 - 6 * (y + s)) - (s * (x - s) / 2) * (12 * (y + s) ^ 2 - 6)
          - (1 - 2 * (y + s) ^ 2) - (x - 2 * s) / 2 * (4 * (y + s)) + 1 - x ^ 2 / 8 * (-6 + 12 * (y + s) ^ 2)) s := by
      have a1 := (((h0.mul (h0.const_sub x)).div_const 2).neg.mul (((h1.pow 3).const_mul 4).sub (h1.const_mul 6)))
      have a2 := (((h0.const_mul 2).const_sub x).div_const 2).mul (((h1.pow 2).const_mul 2).const_sub 1)
      have a3 := (((h1.const_mul 6).const_sub 11).add ((h1.pow 3).const_mul 4)).const_mul (x ^ 2 / 8)
      refine HasDerivAt.congr_deriv (((a1.add a2).add h1).sub a3) ?_
      simp only [id, Pi.mul_apply, Pi.neg_apply, Pi.sub_apply, Pi.pow_apply]; push_cast; ring
    refine HasDerivAt.congr_deriv (hp.mul he) ?_; ring
  have hmono : StrictMonoOn Q (Icc 0 x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x) (fun s _ => (hd s).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hd s).deriv]
    refine mul_pos ?_ (exp_pos _)
    have hz : 0 < y + s := by linarith [hs.1]
    have hc0 : 0 ≤ s * (x - s) / 2 := by have := mul_nonneg hs.1.le (sub_nonneg.2 hs.2.le); linarith
    have hc1 : s * (x - s) / 2 ≤ x ^ 2 / 8 := by nlinarith [sq_nonneg (x - 2 * s)]
    have hq := quartic_pos hz
    set z := y + s
    set c := s * (x - s) / 2
    have h8 : 0 < x ^ 2 / 8 := by positivity
    rcases le_total 0 (-6 + 24 * z ^ 2 - 8 * z ^ 4) with h | h
    · nlinarith [mul_le_mul_of_nonneg_right hc1 h, mul_pos h8 hq]
    · nlinarith [mul_nonneg hc0 (neg_nonneg.2 h), mul_nonneg (sub_nonneg.2 hc1) (neg_nonneg.2 h), mul_pos h8 hz]
  have h := hmono (left_mem_Icc.2 hx.le) (right_mem_Icc.2 hx.le) hx
  have e : cmp x y - cmp x (y + x) - ker y = (Q x - Q 0) / x := by
    simp only [hQ, cmp, ker, maj, add_zero]; field_simp; ring
  have : 0 < (Q x - Q 0) / x := div_pos (sub_pos.2 h) hx
  linarith

lemma cmp_neg {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : 2 * y ^ 2 ≤ 1) : cmp x y < 0 := by
  have hy0 : 0 < y := hx.trans_le hxy
  have hy1 : y ≤ 3 / 4 := by nlinarith
  have hP : 0 ≤ 11 - 6 * y + 4 * y ^ 3 := by nlinarith [pow_pos hy0 3]
  have key : -y + x * ((1 - 2 * y ^ 2) / 2) + x ^ 2 / 8 * (11 - 6 * y + 4 * y ^ 3) < 0 := by
    have h1 : x * ((1 - 2 * y ^ 2) / 2) ≤ y * ((1 - 2 * y ^ 2) / 2) := mul_le_mul_of_nonneg_right hxy (by linarith)
    have h2 : x ^ 2 / 8 * (11 - 6 * y + 4 * y ^ 3) ≤ y ^ 2 / 8 * (11 - 6 * y + 4 * y ^ 3) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hP
    have h3 : -(1 / 2) - y ^ 2 + y / 8 * (11 - 6 * y + 4 * y ^ 3) < 0 := by
      nlinarith [sq_nonneg (y - 2 / 5), sq_nonneg (y - 3 / 5), sq_nonneg (y ^ 2 - 1 / 2), pow_pos hy0 2]
    nlinarith [mul_neg_of_pos_of_neg hy0 h3]
  have e : cmp x y = (-y + x * ((1 - 2 * y ^ 2) / 2) + x ^ 2 / 8 * (11 - 6 * y + 4 * y ^ 3)) * exp (-y ^ 2) / x := by
    simp only [cmp, ker, maj]; field_simp
  rw [e]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos key (exp_pos _)) hx

lemma min_step {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : ker y < min (cmp x y) 0 - min (cmp x (y + x)) 0 := by
  have hy0 : 0 < y := hx.trans_le hxy
  have h := cmp_step hx hy0
  rcases le_or_gt (cmp x y) 0 with h0 | h0
  · rw [min_eq_left h0]; linarith [min_le_left (cmp x (y + x)) 0]
  · have : 1 < 2 * y ^ 2 := by by_contra hc; exact absurd (cmp_neg hx hxy (not_lt.1 hc)) (not_lt.2 h0.le)
    have : ker y < 0 := mul_neg_of_neg_of_pos (by linarith) (exp_pos _)
    rw [min_eq_right h0.le]; linarith [min_le_right (cmp x (y + x)) 0]

lemma integrable_pow_mul_exp (n : ℕ) : Integrable fun y : ℝ => y ^ n * exp (-y ^ 2) := by
  have := integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := n) (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
  simpa [rpow_natCast] using this

lemma integrable_ker : Integrable ker := by
  have := (integrable_pow_mul_exp 0).sub ((integrable_pow_mul_exp 2).const_mul 2)
  refine this.congr (.of_forall fun y => ?_); simp only [ker, Pi.sub_apply]; ring

lemma integrable_cmp (x : ℝ) : Integrable (cmp x) := by
  have hm : Integrable maj := by
    have := (((integrable_pow_mul_exp 0).const_mul 11).sub ((integrable_pow_mul_exp 1).const_mul 6)).add ((integrable_pow_mul_exp 3).const_mul 4)
    refine this.congr (.of_forall fun y => ?_); simp only [maj, Pi.sub_apply, Pi.add_apply]; ring
  have := ((integrable_pow_mul_exp 1).const_mul (-1 / x)).add ((integrable_ker.div_const 2).add (hm.const_mul (x / 8)))
  refine this.congr (.of_forall fun y => ?_); simp only [cmp, Pi.add_apply]; ring

end Walk
