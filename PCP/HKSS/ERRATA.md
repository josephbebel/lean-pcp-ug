# Source notes on An Improved Line-Point Low-Degree Test

Prahladh Harsha, Mrinal Kumar, Ramprasad Saptharishi and Madhu Sudan,
*An Improved Line-Point Low-Degree Test*, arXiv:2311.12752v1 (November 2023).

## E243 — Erratum — the discriminant in Lemma 2.9

Lemma 2.9 chooses a polynomial of smallest weighted degree among
polynomials vanishing on a specified point set that have nonzero
derivative in the first variable. It claims the resulting discriminant
in that variable is nonzero.

Take variables `(Z,Y)` with both weights 1 over `F₈`, and let
`S={(a,a²): a∈F₈}`. The polynomial `Z(Y−Z²)` vanishes on `S` and
has nonzero `Z`-derivative `Y−Z²` in characteristic two. A minimal
candidate therefore has degree at most 3. Any polynomial `A` of
degree at most 3 vanishing on `S` has `A(Z,Z²)≡0`: the substituted
polynomial has degree at most 6 and eight distinct roots. Dividing
in `Y` by the monic polynomial `Y−Z²` shows `Y−Z² | A`. Because
`∂_Z(Y−Z²)=0`, the same factor divides `∂_Z A`. It is nonconstant
as a polynomial in `Z` over `F₈(Y)`, so the resultant defining
the discriminant is zero. This applies to every minimal candidate.

The example identifies the distinction behind the failed proof.
Over the rational function field `F₈(Y)`, the factor `Y−Z²` is
irreducible since `Y` is not a square, as seen by its odd valuation at
`Y=0`. It nevertheless has a double root over an algebraic closure.
Removing repeated irreducible factors over the coefficient field
does not ensure separability there. The proof of Theorem 4.3 invokes
Lemma 2.9. The example concerns the general interpolation lemma and
leaves the special point sets in that proof to be analyzed separately.

[Lemma 2.9 and its proof](https://arxiv.org/html/2311.12752v1#S2.SS1)

The same inseparability mechanism occurs in the
[Bhangale–Richelson interpolation restatement](../BhangaleRichelson/ERRATA.md#e244--erratum--general-plane-interpolation-in-appendix-a2).
