# The normalized first absolute moment of a symmetric Lévy process increases: the Lean proof

[Challenge.lean](Challenge.lean) states the definitions and fourteen theorems from mathlib alone, with `sorry` in place of each proof. It is only for comparison, and no file imports it. The files in `Walk/` prove them. [claims.md](../claims.md) maps the [paper](../paper/growth.pdf) to its declarations.

| File | Content |
|---|---|
| `Walk/Defs.lean` | symmetric convolution semigroups |
| `Walk/Exponent.lean` | the exponent ψ, and √ψ is subadditive |
| `Walk/Kernel.lean`, `Walk/Semigroup.lean`, `Walk/Slice.lean` | open additive semigroups of positive numbers |
| `Walk/Growth.lean`, `Walk/Levels.lean`, `Walk/One.lean`, `Walk/Mix.lean` | the growth for exponents, p = 1 and 1 < p < 2 |
| `Walk/Moment.lean`, `Walk/Main.lean`, `Walk/Line.lean` | the theorems on the line |
| `Walk/Elementary.lean` | what follows without the additive semigroups |
| `Walk/Compound.lean`, `Walk/Vector.lean` | compound Poisson laws, norms |
| `Walk/Examples.lean` | the two examples |
| `Walk/Audit.lean` | prints statements and axioms |

## Check the proof

Use Bash, Python 3.10 or later, Git and [elan](https://github.com/leanprover/elan) in its default location. The toolchain and the manifest pin Lean and mathlib to v4.37.0-rc2 (mathlib commit 0c200c9b). In this folder run

```bash
lake exe cache get
JOBS=1 ./check.sh
```

This scans the files in `Walk/` for `sorry`, new axioms and changes of the language, compiles all 17 files, stops at any error or warning, and compares the definitions, statements and axioms with [audit.txt](audit.txt). On December 28, 2026 all 17 files (1,907 lines) were compiled into an empty folder in 70 seconds ([check.txt](check.txt)). The axioms are `propext`, `Classical.choice` and `Quot.sound`. `moment_of_isGaussian` and `integral_abs_centredPoisson` are not printed there. They are used in the proofs of `moment_eq_iff` and `symmetry_needed`, whose axioms are.

[second-kernel.sh](second-kernel.sh), run after `check.sh`, lets two proof checkers written independently of Lean's kernel read the fourteen theorems with everything they use, mathlib included. Both come with the Lean toolchain. On December 28, 2026 `con-leche` and `nanoda` accepted them. `con-leche` also matched them with the statements of `Challenge.lean`, and it refused the proof for the statements with p < 3 in place of p < 2 ([kernel.txt](kernel.txt)).
