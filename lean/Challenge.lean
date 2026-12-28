import Mathlib

/-!
The definitions and the theorems, written with mathlib alone; nothing of `Walk/` is imported. For an independent kernel (`con-leche --compare`, see
`second-kernel.sh`): it accepts the proof only if it proves exactly these statements about exactly these definitions. This file is not part of the proof.
-/

namespace Walk

open Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal Nat

/-- Probability measures `μ t`, `t > 0`, with `μ s ∗ μ t = μ (s + t)`, each symmetric. -/
structure IsSymmSemigroup {E : Type*} [AddCommGroup E] [MeasurableSpace E] (μ : ℝ → Measure E) : Prop where
  prob : ∀ t, 0 < t → IsProbabilityMeasure (μ t)
  conv : ∀ s t, 0 < s → 0 < t → μ s ∗ μ t = μ (s + t)
  symm : ∀ t, 0 < t → (μ t).map (fun x => -x) = μ t

noncomputable def convPow (ν : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => convPow ν n ∗ ν

noncomputable def compoundPoisson (ν : Measure ℝ) : Measure ℝ :=
  Measure.sum fun n => ENNReal.ofReal (exp (-ν.real univ) / n !) • convPow ν n

theorem strictMonoOn_first_moment {μ : ℝ → Measure ℝ} (h : IsSymmSemigroup μ) (hi : Integrable (fun x => x) (μ 1)) (hG : ¬ IsGaussian (μ 1)) :
    StrictMonoOn (fun t => (∫ x, |x| ∂μ t) / √t) (Ioi 0) := sorry

theorem strictMonoOn_moment {μ : ℝ → Measure ℝ} (h : IsSymmSemigroup μ) {p : ℝ} (h1 : 1 ≤ p) (h2 : p < 2) (hi : Integrable (fun x => |x| ^ p) (μ 1))
    (hG : ¬ IsGaussian (μ 1)) : StrictMonoOn (fun t => (∫ x, |x| ^ p ∂μ t) / t ^ (p / 2)) (Ioi 0) := sorry

theorem moment_eq_iff {μ : ℝ → Measure ℝ} (h : IsSymmSemigroup μ) {p : ℝ} (h1 : 1 ≤ p) (h2 : p < 2) (hi : Integrable (fun x => |x| ^ p) (μ 1))
    {k l : ℝ} (hk : 0 < k) (hkl : k < l) :
    (∫ x, |x| ^ p ∂μ k) / k ^ (p / 2) = (∫ x, |x| ^ p ∂μ l) / l ^ (p / 2) ↔ IsGaussian (μ 1) := sorry

theorem moment_bounds {μ : ℝ → Measure ℝ} (h : IsSymmSemigroup μ) {p : ℝ} (h1 : 1 ≤ p) (h2 : p < 2) (hi : Integrable (fun x => |x| ^ p) (μ 1))
    (hG : ¬ IsGaussian (μ 1)) {k l : ℝ} (hk : 0 < k) (hkl : k < l) :
    (l / k) ^ (p / 2) * ∫ x, |x| ^ p ∂μ k < ∫ x, |x| ^ p ∂μ l ∧ ∫ x, |x| ^ p ∂μ l < l / k * ∫ x, |x| ^ p ∂μ k := sorry

theorem strictMonoOn_moment_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : ℝ → Measure E} (h : IsSymmSemigroup μ) {p : ℝ} (h1 : 1 ≤ p) (h2 : p < 2) (hi : Integrable (fun x => ‖x‖ ^ p) (μ 1)) (hG : ¬ IsGaussian (μ 1)) :
    StrictMonoOn (fun t => (∫ x, ‖x‖ ^ p ∂μ t) / t ^ (p / 2)) (Ioi 0) := sorry

theorem strictMonoOn_moment_of_family {E Ω : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableNeg E] [MeasurableSpace Ω] {μ : ℝ → Measure E}
    (h : IsSymmSemigroup μ) {ρ : Measure Ω} [SFinite ρ] (f : Ω → E →+ ℝ) (hf : Measurable fun z : Ω × E => f z.1 z.2) {p : ℝ} (h1 : 1 ≤ p) (h2 : p < 2)
    {N : E → ℝ} (hN0 : ∀ x, 0 ≤ N x) (hN : ∀ x, ENNReal.ofReal (N x ^ p) = ∫⁻ ω, ENNReal.ofReal (|f ω x| ^ p) ∂ρ)
    (hi : Integrable (fun x => N x ^ p) (μ 1)) (hG : ¬ ∀ᵐ ω ∂ρ, IsGaussian ((μ 1).map (f ω))) :
    StrictMonoOn (fun t => (∫ x, N x ^ p ∂μ t) / t ^ (p / 2)) (Ioi 0) := sorry

theorem isSymmSemigroup_compoundPoisson {ν : Measure ℝ} [IsFiniteMeasure ν] (hs : ν.map (fun x => -x) = ν) :
    IsSymmSemigroup fun t => compoundPoisson (ENNReal.ofReal t • ν) := sorry

theorem strictMonoOn_compoundPoisson {ν : Measure ℝ} [IsFiniteMeasure ν] {p : ℝ} (hs : ν.map (fun x => -x) = ν) (hν : ν {0}ᶜ ≠ 0) (h1 : 1 ≤ p) (h2 : p < 2)
    (hi : Integrable (fun x => |x| ^ p) ν) :
    StrictMonoOn (fun t => (∫ x, |x| ^ p ∂compoundPoisson (ENNReal.ofReal t • ν)) / t ^ (p / 2)) (Ioi 0) := sorry

theorem symmetry_needed : ∃ μ : ℝ → Measure ℝ, (∀ t, 0 < t → IsProbabilityMeasure (μ t)) ∧ (∀ s t, 0 < s → 0 < t → μ s ∗ μ t = μ (s + t)) ∧
    (∀ t, 0 < t → Integrable (fun x => x) (μ t) ∧ ∫ x, x ∂μ t = 0) ∧ (∫ x, |x| ∂μ 1) / √1 < (∫ x, |x| ∂μ (1 / 2)) / √(1 / 2) := sorry

theorem semigroup_needed : ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ.map (fun x => -x) = μ ∧ ∫ x, |x| ∂(μ ∗ μ) < √2 * ∫ x, |x| ∂μ := sorry

theorem moment_nat_sq {μ : ℝ → Measure ℝ} (h : IsSymmSemigroup μ) {p : ℝ} (h0 : 0 < p) (h2 : p < 2) (hi : Integrable (fun x => |x| ^ p) (μ 1))
    {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) : (n : ℝ) ^ p * ∫ x, |x| ^ p ∂μ t ≤ ∫ x, |x| ^ p ∂μ (n ^ 2 * t) := sorry

theorem concaveOn_moment {μ : ℝ → Measure ℝ} (h : IsSymmSemigroup μ) {p : ℝ} (h0 : 0 < p) (h2 : p < 2) (hi : Integrable (fun x => |x| ^ p) (μ 1)) :
    ConcaveOn ℝ (Ioi 0) fun t => ∫ x, |x| ^ p ∂μ t := sorry

theorem first_moment_ge {μ : ℝ → Measure ℝ} (h : IsSymmSemigroup μ) (hi : Integrable (fun x => x) (μ 1)) {k l : ℝ} (hk : 0 < k) (hkl : k ≤ l) :
    2 * √2 / 3 * √(l / k) * ∫ x, |x| ∂μ k ≤ ∫ x, |x| ∂μ l := sorry

theorem monotoneOn_moment_of_antitoneOn {μ : ℝ → Measure ℝ} (h : IsSymmSemigroup μ) {p : ℝ} (h0 : 0 < p) (h2 : p < 2) (hi : Integrable (fun x => |x| ^ p) (μ 1))
    (ha : AntitoneOn (fun s => -log (∫ x, cos (s * x) ∂μ 1) / s ^ 2) (Ioi 0)) : MonotoneOn (fun t => (∫ x, |x| ^ p ∂μ t) / t ^ (p / 2)) (Ioi 0) := sorry

end Walk
