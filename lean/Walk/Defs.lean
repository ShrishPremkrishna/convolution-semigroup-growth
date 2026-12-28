import Mathlib

/-! The one definition of the statements: a symmetric convolution semigroup of probability measures. -/

namespace Walk

open MeasureTheory

/-- The laws `μ t`, `t > 0`, of a process with independent stationary symmetric increments: probability measures with
`μ s ∗ μ t = μ (s + t)`, each invariant under `x ↦ -x`. Nothing is asked of `μ t` for `t ≤ 0`, and no continuity in `t`. -/
structure IsSymmSemigroup {E : Type*} [AddCommGroup E] [MeasurableSpace E] (μ : ℝ → Measure E) : Prop where
  prob : ∀ t, 0 < t → IsProbabilityMeasure (μ t)
  conv : ∀ s t, 0 < s → 0 < t → μ s ∗ μ t = μ (s + t)
  symm : ∀ t, 0 < t → (μ t).map (fun x => -x) = μ t

end Walk
