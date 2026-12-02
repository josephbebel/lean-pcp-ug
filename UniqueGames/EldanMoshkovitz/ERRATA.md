# Source notes: Eldan, Moshkovitz, Reduction From Non-Unique Games To Boolean Unique Games

Ronen Eldan, Dana Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games*, ECCC
TR20-093. We read the version dated June 23, 2020.

See the [notes index](../../ERRATA.md) for the classifications. Each entry is scoped to the cited version.

## E236 — Erratum — projection and normalization in Theorem 6.1

The displayed estimate in Theorem 6.1 claims
`E_θ ‖b_k(f;θ)−b_k(f)‖²_HS = O_k(n⁻²)`. The two barycenters integrate
the ambient degree-`k` Hermite tensor multiplied by `f` against the
Gaussian on `θ⊥` and the ambient Gaussian, respectively. The preceding
definition of `Q_k` and the proof project the difference onto `θ⊥` in
each tensor slot. For `f ≡ 1` and `k = 2`, the ambient Hermite tensor is
`H⁽²⁾(x) = xxᵀ − I`. Its ambient mean is zero. Its mean under the
Gaussian on `θ⊥` is `−θθᵀ`, since the restricted Gaussian has covariance
`I − θθᵀ`. The unprojected squared Hilbert–Schmidt norm is therefore
`1` for every dimension, even with `‖f‖₂ = 1`. Projection in both slots
kills this tensor. The same omission appears in the ITCS 2022 version
(Theorem 29) and ECCC revision 1 (Theorem 5.1).

The uniform projected bound also needs a norm bound on `f`, as used in
Lemma 6.2, or a factor `‖f‖₂²` on the right. At degree zero,
`f(x)=x₁²/‖x‖²` has restriction mean `(1−θ₁²)/(n−1)` and ambient mean
`1/n`. The difference is nonzero, so scaling `f` makes its second moment
arbitrarily large. Theorem 1.8 already assumes a bounded norm. Dependence
on that bound is a clarification there.

The projected tensor accounts for the top Hermite degree on the
hyperplane. The Parseval display before Theorem 6.1 compares it to the
difference involving the full restriction of the ambient degree-`k`
part. That restriction can contain lower degrees. For the same
`f(x)=x₁²/‖x‖²`, take `θ=e₁` and `k=2`. The coefficient of
`x₁²−1` in the ambient degree-two part is
`(E[f X₁²]−E[f])/2 = (n−1)/(n(n+2))`, since the fourth moment of
the first coordinate of a uniform direction is `3/(n(n+2))`
and `E[‖X‖²]=n`. On `e₁⊥` this term becomes a nonzero constant,
whereas the other surviving degree-two terms have mean zero.
For the difference of the top-degree projections, the squared
`L²` norm is `1/k!` times the squared projected tensor norm.
The [Lean second-moment theorem](ConcentrationFinal.lean#L45)
bounds the full restriction defect with its norm factor and includes
the [lower-degree terms](Concentration.lean#L308).

[Original ECCC report, §§6.1–6.2](https://eccc.weizmann.ac.il/report/2020/093/download/#page=21),
[ITCS 2022, Theorem 29](https://drops.dagstuhl.de/storage/00lipics/lipics-vol215-itcs2022/LIPIcs.ITCS.2022.64/LIPIcs.ITCS.2022.64.pdf#page=18),
[ECCC revision 1, Theorem 5.1](https://eccc.weizmann.ac.il/report/2020/093/revision/1/download#page=22).

## E237 — Erratum — proof estimate

The residual compares `h(x)` with `h(cx)`, where
`x = √n Γ₁/R`, `R = ‖Γ₃‖`, and
`c = √((1−θ₁²)/(1+Γ₁²/R²))`. Equation (24) bounds this difference
by `C_k (1−c)(2+|x|)^(8k)`. The next display uses `2+|Γ₁|` for the
polynomial weight. At `Γ₁=1` the correct weight is unbounded as
`R → 0`, while the substituted weight is fixed. Even for `h(x)=x`
and `θ₁=0`, the difference divided by `1−c` is `|x|`.
For the tensor estimate the first Parseval equality in the residual
display can be replaced by a Bessel bound. A multi-index `α` of total
degree `k` appears `k!/α!` times among the ordered tensor coordinates,
and its unnormalized Hermite polynomial has squared norm `α!`.
The squared tensor norm contributed by the scalar residual is therefore
at most `k!` times its squared `L²` norm.

To bound the expectation, keep `x` and use
`1−c ≤ 1−c² ≤ θ₁²+Γ₁²/R²`. For a standard Gaussian in dimension
`N = n−2` its radial inverse moments are

```text
E[R^(-2j)] = 1/((N−2)(N−4)⋯(N−2j))   (N > 2j).
```

This follows by integrating the density of `R²`, which is chi-squared
with `N` degrees of freedom. For `N ≥ 4j+1` the moment is bounded by
`(2/N)^j`. Bound the polynomial weight `(2+|x|)^(16k)` by
`C_k(1+|x|^(16k))` and use independence of `Γ₁` and `R`. The largest
inverse power then contributes `n^(8k) E[R^(-16k−4)] = O_k(n⁻²)`
to `E[Γ₁⁴ R⁻⁴ (2+|x|)^(16k)]`. The same calculation with inverse
power `16k` gives `E[(2+|x|)^(16k)] = O_k(1)`. These estimates hold
for sufficiently large `n` depending on `k`, and bound the residual by
`O_k(θ₁⁴+n⁻²)`. In the second residual, replace `Γ₁` in the base
argument by `√(1−θ₁²)Γ₁+θ₁Γ₂` and use
`1−c ≤ (Γ₁²+Γ₂²)/R²`. The Gaussian moments are still uniformly
bounded because the two coefficients form a unit vector.
[Lean residual estimate](Residual/Scaled.lean#L107) ·
[Lean inverse moments](Radial/InverseEven.lean#L420)

Source location — [§6.3, equation (24) and the residual displays](https://eccc.weizmann.ac.il/report/2020/093/download/#page=26)

## E21 — Clarification

The heat operator has correlation `ρ = √(1−θ₁²)`. Its eigenvalue on the
degree-`α(I)` Hermite factor is `ρ^α(I)`, which gives exponent
`α(I)/2` in the identity immediately before the Parseval estimate.
The estimate uses the exponent `α(I)`. With `t = θ₁² ∈ [0,1]` and
`α = α(I) ≤ k`,

```text
0 ≤ 1−(1−t)^(α/2) ≤ 1−(1−t)^α ≤ αt ≤ kt.
```

The middle inequality follows from the monotonicity in the exponent.
The next inequality is Bernoulli's inequality for the integer `α`.
After squaring and multiplying termwise by the squared coefficient,
the estimate for the larger factor also bounds the sum for the actual
heat eigenvalue. The ordered tensor sum can use the Bessel factor
`k!` above, giving the same `O_k(θ₁⁴)` estimate. The Lean comparison
isolates the larger-factor bound.
[Lean summed inequality](PointwiseCombination.lean#L67)

Source location — [§6.3, heat-operator and Parseval displays](https://eccc.weizmann.ac.il/report/2020/093/download/#page=27)
