# From the paper to the Lean statements

This index goes through the paper in order. It names for each statement of ours the Lean declaration that proves it and compares hypotheses and constants. Results of others are marked as cited, and steps inside a proof as inside.

Names are relative to the namespace `Walk`. The column File gives the module in [lean/Walk](lean/README.md), or `Challenge`. `make check` looks up the names in these modules.

| Comparison | Meaning |
|---|---|
| equal | same statement |
| Lean stronger, Lean weaker | the difference is named |
| definition | the notion itself, not a claim |
| inside | a step within the proof of the declaration named |
| cited | a result of others |
| not formal | said in the paper, not proved in Lean |

## Section 1

| Paper | Lean | File | Comparison |
|---|---|---|---|
| Symmetric semigroup | `IsSymmSemigroup` | Defs, Challenge | definition. For t > 0 only, no continuity. In Lean on any additive commutative group with a σ-algebra |
| Gaussian law | | | definition. mathlib's `IsGaussian`, which includes point masses |
| One jump size: Vila and Saulo (the Bessel formula), Kanter, Baricz and Pogány, Klass, Reeds | | | cited |
| Theorem 1.1, not Gaussian | `strictMonoOn_moment` | Line, Challenge | equal |
| Theorem 1.1, Gaussian | `moment_of_isGaussian` | Line | Lean stronger: every real p |
| Theorem 1.1, p = 1, not Gaussian | `strictMonoOn_first_moment` | Line, Challenge | equal |
| A finite moment at time 1 is finite at every time | `lintegral_ne_top` | Main | Lean stronger: 0 < p < 2 |
| Equality at two times only for the Gaussian | `moment_eq_iff` | Line, Challenge | equal |
| Theorem 1.2 | `moment_bounds` | Line, Challenge | equal, both bounds strict |
| The slope between ½ and 1 for p = 1, not Gaussian | `moment_bounds` | Line | the logarithm of Theorem 1.2 |
| ψ(ns) ≤ n²ψ(s) | `nat_mul_le` | Elementary | equal |
| (1.1), whole n ≥ 1, 0 < p < 2 | `moment_nat_sq` | Elementary, Challenge | equal |
| E\|Y_t\|ᵖ is concave in t, 0 < p < 2 | `concaveOn_moment` | Elementary, Challenge | equal |
| (1.2), the constant 2√2/3 | `first_moment_ge` | Elementary, Challenge | equal. It is weaker than Theorem 1.2. Its proof uses only (1.1) and the concavity |
| The interpolation between n²k and (n+1)²k | `sqrt_growth_of_concaveOn` | Elementary | Lean stronger: every nonnegative concave function f with n f(t) ≤ f(n²t) |
| ψ(s)/s² nonincreasing | `monotoneOn_moment_of_antitoneOn` | Elementary, Challenge | equal. ψ is written as −log ∫cos(sx)dμ₁ |
| The substitution in these proofs | `mom_dilate` | Elementary | inside `moment_nat_sq` and `monotoneOn_moment_of_antitoneOn` |
| ψ(s)/s² for the normal inverse Gaussian process | `antitoneOn_normalInverseGaussian` | Elementary | Lean: the quotient is nonincreasing. That ψ is the exponent of this process is cited |
| Π(ν) | `convPow`, `compoundPoisson` | Compound, Challenge | definition |
| Corollary 1.3, semigroup | `isSymmSemigroup_compoundPoisson` | Compound, Challenge | Lean stronger: no moment is assumed |
| Corollary 1.3, growth | `strictMonoOn_compoundPoisson` | Compound, Challenge | equal |
| Theorem 1.4 | `strictMonoOn_moment_norm` | Vector, Challenge | Lean stronger: every real inner product space of finite dimension |
| Example 1.5 | `symmetry_needed` | Examples, Challenge | Lean weaker: some semigroup of mean zero with this fall exists. That it is N_t − t is in the proof |
| Example 1.5, E\|Y_t\| = 2te^{-t} for 0 < t ≤ 1 | `integral_abs_centredPoisson` | Examples | equal |
| Example 1.5, the decimals .857 and .735 | | | not formal. `make check` compares them |
| Example 1.6 | `semigroup_needed` | Examples, Challenge | Lean weaker: some symmetric law with E\|X+X'\| < √2 E\|X\| exists. The fair sign and the value 1 are in the proof |
| Related work, with the constant c = 1/5 | | | cited. The constant follows from the factors ¼ and 5/4 of Marcus and Rosiński and is not formal |
| Related work, the growth for stable laws | | | not formal. Elementary, by scaling |
| The numerical search | | | not formal |

## Section 2

| Paper | Lean | File | Comparison |
|---|---|---|---|
| Lemma 2.1, the exponent ψ | `expo`, `cf` | Exponent | definition. ψ = −log ∫cos(sx)dμ₁ |
| Lemma 2.1, formula for all t | `cf_eq_exp` | Exponent | equal |
| Lemma 2.1, continuous, even, nonnegative | `continuous_expo`, `expo_neg`, `expo_nonneg` | Exponent | equal |
| (2.1) | `sqrt_expo_add_le` | Exponent | equal |
| Lemma 2.1, Gaussian case | `isGaussian_iff` | Main | equal |
| φ_t has no zero | `cf_pos` | Exponent | inside `cf_eq_exp`. Lean: positive |
| The inequality with ε | `one_sub_cos_add_le` | Exponent | inside `sqrt_expo_add_le` |

## Section 3

| Paper | Lean | File | Comparison |
|---|---|---|---|
| The functions k and c_x | `ker`, `cmp` | Kernel | definition |
| Lemma 3.1 | `semigroup_inf` | Semigroup | Lean weaker: there is an x > 0 with x ≤ a and a + x ∈ A for all a ∈ A. That x = inf A is in its proof, not in its statement |
| Lemma 3.2(i) | `cmp_step` | Kernel | equal |
| Lemma 3.2(ii) | `cmp_neg` | Kernel | equal. y ≤ 1/√2 is written as 2y² ≤ 1 |
| f(y) > 0 | `quartic_pos` | Kernel | inside `cmp_step` |
| (3.1) | `min_step` | Kernel | equal |
| Lemma 3.3 | `integral_ker_neg` | Semigroup | equal |
| Lemma 3.4 | `slice_lt` | Slice | equal |
| The derivative of H | `hasDerivAt_slice`, `integral_ker_mul_neg` | Slice | inside `slice_lt` |

## Section 4

| Paper | Lean | File | Comparison |
|---|---|---|---|
| C_p is positive; the formula for C_p\|a\|ᵖ | `cosConst_pos`, `integral_cos_mul` | Moment | equal |
| (4.1) | `mom`, `lintegral_eq_mom` | Growth, Main | equal |
| Finite at all times, and the upper bound | `mom_le`, `mom_lt_linear`, `lintegral_lt_linear` | Main | equal. In Lean for 0 < p < 2 |
| A_q is an open additive semigroup | `isOpen_lev`, `lev_add` | Growth | equal |
| (4.2) | `mom_eq_slabs` | Levels | equal |
| The case p = 1 | `mom_one_lt` | One | equal, given two points where √ψ(s)/s differs (`exists_ratio_lt`) |
| Two points where √ψ(s)/s differs | `exists_ratio_lt` | Main | equal |
| The gamma integral and the formula with D_σ | `gamma_mix`, `mom_eq_mix` | Mix | equal |
| D_σ increases | `part_lt` | Mix | equal, given two points where √ψ(s)/s differs (`exists_ratio_lt`) |
| The case 1 < p < 2 | `mom_lt` | Mix | equal, given the same two points. It contains p = 1 |
| The Gaussian case | `eq_map_of_isGaussian` | Main | equal |
| Characteristic function of Π(tν) | `charFun_compoundPoisson_smul`, `expo_compoundPoisson` | Compound | equal |
| Π(ν) has a finite p-th moment and is not Gaussian | `integrable_compoundPoisson`, `not_isGaussian_compoundPoisson` | Compound | equal |

## Section 5

| Paper | Lean | File | Comparison |
|---|---|---|---|
| Proposition 5.1 | `strictMonoOn_moment_of_family` | Vector, Challenge | equal |
| The norm as an average | `norm_average` | Vector | equal |
| Gaussian for almost every g implies Gaussian | `isGaussian_of_ae` | Vector | equal |
