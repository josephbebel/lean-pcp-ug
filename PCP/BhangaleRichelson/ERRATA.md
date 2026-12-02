# Source notes on Plane vs. Plane Low Degree Test

Amey Bhangale and Silas Richelson, *Plane vs. Plane Low Degree Test*,
original ECCC report TR25-126 (2025).

## E244 — Erratum — general plane interpolation in Appendix A.2

The restated Lemma 5 in Appendix A.2 applies to any set of `r`
planes. It requires a vanishing interpolant of weighted degree at
most `D` with nonzero discriminant in `Z`. Lemma 10 supplies that
last property from a nonzero `Z`-derivative through its citation to
[HKSS Lemma 2.9](../HKSS/ERRATA.md#e243--erratum--the-discriminant-in-lemma-29).

Use `F=F₅₁₂`, `d=1`, `D=s=180`, and `r=361`. These satisfy
`d<|F|`, `d|D`, `D≥5`, `s≥10`, and `r<Ds/60=540`. In coordinates
`(U,Y,V)` choose 361 distinct `a∈F` and take the planes `P_a` given
by `Y=a²`. Squaring is injective in this field, so the planes are
distinct. Assign the constant table entry `a` to `P_a` and zero to
other planes. Each table entry has degree at most `d`.

If an interpolant `A(U,Y,V,Z)` of total degree at most `D` vanishes
identically after restricting to each `(P_a,a)`, consider the
polynomial `A(U,Z²,V,Z)`. Each coefficient as a polynomial in
`(U,V)` has `Z`-degree at most `2D=360` and vanishes at all 361
values of `a`. Thus `A(U,Z²,V,Z)≡0`, and `Y−Z²` divides `A`. Its
derivative in `Z` is zero, so that factor also divides `∂_Z A`.
Every such interpolant has zero discriminant. The polynomial
`Z(Y−Z²)` belongs to the interpolating space and has nonzero
`Z`-derivative, so the implication in Lemma 10 fails too.

The appendix example can also use planes through the origin. Keep
the same `D,r,d` and use `P_a={Y=a²U}` with `T(P_a)=aU`. Substitution
now gives the polynomial identity `A(U,a²U,V,aU)≡0` in the parameter
`a`, again by the `2D` bound. After inverting `U` and writing `a=Z/U`,
this says that `UY−Z²` divides `A` in the localized ring. The factor
is linear in `Y` with coprime coefficients `U` and `−Z²`, so it is
irreducible. It is coprime to `U`, hence divides `A` before
localization as well. Its `Z`-derivative is zero. The interpolant
`Z(UY−Z²)` has a nonzero `Z`-derivative and meets the degree bound.

The main-text application uses specific values `D=64d` and `r=65d`
and a more restricted family of planes. The argument above applies
to `r>2D` and leaves that main-text application to be checked on its
own hypotheses.

[Appendix A.2, Lemma 5 (Restated)](https://eccc.weizmann.ac.il/report/2025/126/download/#page=24) · [Lemma 10](https://eccc.weizmann.ac.il/report/2025/126/download/#page=25)
