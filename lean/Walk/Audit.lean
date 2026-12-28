import Walk.Vector
import Walk.Compound
import Walk.Examples

/-! What is proven, printed for `audit.txt`. -/

set_option pp.funBinderTypes true

#print Walk.IsSymmSemigroup
#print Walk.convPow
#print Walk.compoundPoisson
#check @Walk.integral_ker_neg
#check @Walk.strictMonoOn_first_moment
#print axioms Walk.strictMonoOn_first_moment
#check @Walk.strictMonoOn_moment
#print axioms Walk.strictMonoOn_moment
#check @Walk.moment_eq_iff
#print axioms Walk.moment_eq_iff
#check @Walk.moment_bounds
#print axioms Walk.moment_bounds
#check @Walk.strictMonoOn_moment_norm
#print axioms Walk.strictMonoOn_moment_norm
#check @Walk.strictMonoOn_moment_of_family
#print axioms Walk.strictMonoOn_moment_of_family
#check @Walk.isSymmSemigroup_compoundPoisson
#print axioms Walk.isSymmSemigroup_compoundPoisson
#check @Walk.strictMonoOn_compoundPoisson
#print axioms Walk.strictMonoOn_compoundPoisson
#check @Walk.symmetry_needed
#print axioms Walk.symmetry_needed
#check @Walk.semigroup_needed
#print axioms Walk.semigroup_needed
#print axioms Walk.integral_ker_neg
