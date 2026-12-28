# The normalized first absolute moment of a symmetric Lévy process increases

Shrish Premkrishna · December 28, 2026

[Paper (PDF)](paper/growth.pdf) · [LaTeX source](paper/growth.tex) · [Each statement and its Lean theorem](claims.md)

Lean's kernel checked Theorems 1 and 2.

Let Y_t be the position at time t of a process with independent stationary symmetric increments. In terms of laws: (μ_t), t > 0, are symmetric probability measures with μ_s ∗ μ_t = μ_{s+t}, and Y_t has law μ_t. No continuity in t is assumed. A point mass counts as Gaussian.

**Theorem 1.** Let 1 ≤ p < 2 and E|Y₁|ᵖ < ∞. If Y₁ is not Gaussian, then E|Y_t|ᵖ / t^{p/2} is strictly increasing in t. If Y₁ is Gaussian, it is constant.

**Theorem 2.** Under the same assumptions, if Y₁ is not Gaussian and 0 < k < l, then (l/k)^{p/2} E|Y_k|ᵖ < E|Y_l|ᵖ < (l/k) E|Y_k|ᵖ.

The growth in Theorem 1 holds in particular for compound Poisson laws with any finite symmetric jump measure that has a finite p-th moment and is not concentrated at 0. It also holds for the Euclidean norm in ℝᵈ, if E‖Y₁‖ᵖ < ∞ and Y₁ is not Gaussian. Two examples show that neither the symmetry nor the semigroup can be left out.

**What is elementary.** Let 0 < p < 2 and E|Y₁|ᵖ < ∞. For whole n ≥ 1 a substitution in the moment formula gives E|Y_{n²t}|ᵖ ≥ nᵖ E|Y_t|ᵖ. For p = 1 this and the concavity of E|Y_t| in t give E|Y_l| ≥ (2√2/3) √(l/k) E|Y_k| for k ≤ l. So growth like √t up to a constant is easy, and Theorem 1 is about the constant 1. With E cos(sY_t) = exp(−tψ(s)), it is also easy that E|Y_t|ᵖ / t^{p/2} does not decrease if ψ(s)/s² is nonincreasing. These statements are in the Lean files too.

**What was known.** For a single jump size the growth is due to Kanter ([1976](https://doi.org/10.1016/0047-259X%2876%2990032-4), Lemma 4.5) and Klass ([1980](https://doi.org/10.1214/aop/1176994782), Proposition 6) for p = 1, and to Reeds (Ann. Probab. 8 (1980), 368–371) for all 0 < p < 2. Marcus and Rosiński ([2001](https://doi.org/10.1214/ECP.v6-1031)) bound the first moment in general up to constant factors. Peligrad and Utev ([2006](https://doi.org/10.1016/j.spa.2005.09.004)) characterized Brownian motion by the same quotient for increments on [0, 1], and by its lower limit at time 0, without symmetry. We have not found the growth for general jump laws in the literature. For stable laws it follows from scaling.

**What it does not give.** For 0 < p < 1 the theorem does not contain that of Reeds, and the case of several jump sizes is left open. It is not known to us whether (E|X+Y|)² ≥ (E|X|)² + (E|Y|)² for all independent symmetric compound Poisson variables X and Y.

**What is formal.** [lean/Challenge.lean](lean/Challenge.lean) states fourteen theorems with mathlib alone, among them both theorems above, with `sorry` in place of the proofs, which are in `lean/Walk`. The Gaussian case of Theorem 1 is part of `moment_eq_iff`. [claims.md](claims.md) compares the statements of the paper with their Lean declarations, and [lean/README.md](lean/README.md) says how to check the proof. It uses the axioms `propext`, `Classical.choice` and `Quot.sound` and no others.

AI systems (Anthropic Claude) found the proof, formalized it, searched the literature and wrote the paper. No person has checked it. The search was not exhaustive.

`make pdf` builds the paper with latexmk and pdfLaTeX. `make check` checks the references, looks up the names of the claim index in the Lean files and compares some numbers and identities of the paper, in Python 3.10 or later without other packages. It does not repeat the proof.

The text is under [CC BY 4.0](LICENSE-PAPER.txt), the files in `lean/` under the [MIT License](lean/LICENSE).
