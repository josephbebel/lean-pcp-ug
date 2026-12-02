# Source notes: Kindler, O'Donnell, Gaussian Noise Sensitivity and Fourier Tails

Guy Kindler, Ryan O'Donnell, *Gaussian Noise Sensitivity and Fourier Tails*, IEEE Conference on
Computational Complexity (CCC 2012). We read the version dated December 8, 2011; numbering below
follows it.

[author’s PDF](https://www.cs.cmu.edu/~odonnell/papers/gaussian-noise-sensitivity.pdf)

See the [notes index](../../ERRATA.md) for the classifications. Each entry is scoped to the cited version.

## E104 — Clarification

The definition permits real `ε` and immediately gives the usual range
`[0,π]`. In an origin halfspace the event depends on two real Gaussian
projections, with correlation `cos ε`. By rotational symmetry in their
two-dimensional representation the disagreement sector has angular
fraction `arccos(cos ε)/π`, which is `ε/π` on that principal range.
[Definition 2.2 and Sheppard's formula](https://www.cs.cmu.edu/~odonnell/papers/gaussian-noise-sensitivity.pdf) · [Lean halfspace theorem](Sheppard.lean#L276)

## E105 — Erratum — algebraic typo

After separating degrees `j ≤ 1/(4ε²)`, the remaining contribution
comes from `j > 1/(4ε²)`. The multiplier `1−cos(ε)^j ≤ 1` bounds
it by the sum of the Hermite weights over this same range. The
printed cutoff `4/ε²` can omit weights of degrees present in the
remainder. The proof uses the original splitting threshold.
[Proof of Theorem 2.9](https://www.cs.cmu.edu/~odonnell/papers/gaussian-noise-sensitivity.pdf) · [Lean tail bound](HermiteTail.lean#L142)

## E106 — Erratum — calculus typo

Differentiate the degree-`j` term of
`NS_f(δ) = (1/2)∑ⱼ (1−(1−2δ)^j) W^j[f]`. This gives
`j(1−2δ)^{j−1} W^j[f]` for `j≥1`. The printed derivative omits
`j`. Fact 3.1 agrees with the corrected derivative.
[Section 3.1, equation (7) and following display](https://www.cs.cmu.edu/~odonnell/papers/gaussian-noise-sensitivity.pdf) · [Lean derivative](Cube/Defs.lean#L85)

## E107 — Erratum — algebraic typo

The finite difference is half the difference between the evaluations
at `xᵢ=1` and `xᵢ=−1`. It takes the character `x^S` to
`x^{S∖{i}}` if `i∈S` and to zero otherwise. For `f(x)=xᵢ`
this gives `1`, whereas the printed sum evaluates to `xᵢ`.
[Section 3.1, formula for `Dᵢ`](https://www.cs.cmu.edu/~odonnell/papers/gaussian-noise-sensitivity.pdf) · [Lean Fourier identity](Cube/Defs.lean#L413)

## E108 — Erratum — numerical slips only

With `p=Pr[f=1]` and `v=Var[f]=4p(1−p)`, the smaller of the two
sign masses is at least `v/4`. For `p=1/4` it is strictly below
the printed `v/2`. If `g` is the degree-`k` truncation, on
`{f=1,g<2/3}` the squared error is at least `1/9`. Hence either
`E[(f−g)²]≥v/72` or the cube probabilities of `g≥2/3` and
`g≤−2/3` are both at least `v/8`. The cited Lévy bound under
hypothesis 4 with `r=4` is `O((10^k τ)^{1/5})` for
Rademacher and Gaussian ensembles. Taking `τ=v^5 C^{−k}` and
`C` sufficiently large makes the Lévy shift smaller than `1/3`
and its probability loss smaller than `v/16`. Transferring both cube
probabilities gives Gaussian sign variance at least a constant
multiple of `v`. The bound with a degree-dependent exponent on
`τ` is the separate estimate (30).
[Theorem 3.2 proof](https://www.cs.cmu.edu/~odonnell/papers/gaussian-noise-sensitivity.pdf#page=8) · [MOO Theorem 3.19, equations (28) and (30)](https://annals.math.princeton.edu/wp-content/uploads/annals-v171-n1-p05-p.pdf) · [Lean tail theorem](Invariance/Basic.lean#L602)

## E109 — Clarification

The proof of Theorem 3.17 compares `⌊log₂(1/δ)⌋` with
`log(8/δ)`. Base 2 gives the claimed comparison with the stated
constants. At `δ=2^{-20}` the natural-log version would require
`20≤23 ln 2`, which fails. The asymptotic order does not depend on
the fixed logarithm base.
[Definition 3.6 and proof of Theorem 3.17](https://www.cs.cmu.edu/~odonnell/papers/gaussian-noise-sensitivity.pdf) · [Lean estimate with base 2](Cube/NoisySensitivity.lean#L330)

## E110 — Clarification

Definition 3.6 supplies the domain `[0,1]` for `Q`, so the
inequality `Q(s+t)≥Q(s)−Q(|t|)` requires each argument in that
interval. If `t≥0` monotonicity suffices. If `t<0` use
`Q(s)≤Q(s+t)+Q(-t)`, which follows by concavity and `Q(0)=0`
since the two nonnegative arguments add to `s`.
[Definition 3.6 and Fact 3.8](https://www.cs.cmu.edu/~odonnell/papers/gaussian-noise-sensitivity.pdf) · [Lean domain-explicit inequality](Cube/QFunction.lean#L156)

## E111 — Erratum — proof

The proof uses a `2δ`-random set `R`. Under that law the
centered variables printed in the calculation, `1_{i∈R}−δ`, each
have mean `δ` and second moment `2δ−3δ²`. To obtain mean zero
and second moment `δ(1−δ)`, sample `R` at rate `δ` instead.
Then the expected restricted variance equals `2 NS_f(δ/2)`: two
independent uniform inputs on the free coordinates disagree in each
original coordinate with probability `δ/2`. Monotonicity bounds
this by `2 NS_f(δ)`, as required for the theorem.
[Proof of Theorem 3.10](https://www.cs.cmu.edu/~odonnell/papers/gaussian-noise-sensitivity.pdf#page=10) · [Lean corrected estimate](Cube/Intermediate.lean#L228)

## E112 — Erratum — proof sketch, narrowed

In the proof sketch let `g=f−E[f|x_J]`. Fixing all of `J`
does make the residual shifted Boolean, as needed for the initial
step. The later averages involve new restrictions, and the absence
of global level-one coefficients on `J` does not persist under those
restrictions. For example `f=x₁x₂` and `J={1}` give `g=f`,
but setting `x₂=1` produces the nonzero level-one coefficient of
`x₁`. The Lean proof uses a separate free-coordinate rate on `J`
`of order 1/k`. A monomial of degree at most `k` survives the
required fixing on its `J` coordinates with probability at least
`(1−1/(2k))^k≥1/2`, and the higher degrees are charged to the tail.
[Theorem 3.20 proof sketch](https://www.cs.cmu.edu/~odonnell/papers/gaussian-noise-sensitivity.pdf#page=14) · [Lean two-rate bound](Junta/Basic.lean#L303)

## E113 — Erratum — reversed comparison

For constant `f` every coordinate has zero influence, so the
printed set `{i : Inf_i^{(1−1/(Ck))}[f]≤κ}` can have arbitrary
cardinality with `C,k,κ` fixed. Summing the noisy influences
instead bounds the cardinality of `{i : Inf_i^{(1−1/(Ck))}[f]>κ}`,
since every member contributes more than `κ`. Its complement then
has the small influences required by Theorem 3.20.
[Proof of Corollary 3.21](https://www.cs.cmu.edu/~odonnell/papers/gaussian-noise-sensitivity.pdf#page=14) · [Lean junta conclusion](Junta/Basic.lean#L521)
