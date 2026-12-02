import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import PCP.HarshaSudan.AP.Basic
import PCP.HarshaSudan.AP.GaloisGraph

/-!
# Appendix A.3: Proposition 23

> Prahladh Harsha, Madhu Sudan, *Small PCPs with low query complexity*, ECCC TR00-061.

This file formalizes the arithmetization layer of **Proposition 23** ("SAT
reduces to `AP'_{m,h}` under length preserving reductions"), following the paper's proof.  The
paper's Lemma 8 deduces a reduction to `AP` from it, which does not follow (see
`PCP.HarshaSudan.AP.Basic`); Lemma 10 uses Proposition 23's concrete `APPrimeInstance`
directly.

The pieces, in the order they appear below:

* `lagrangeDelta` — the univariate Lagrange delta at a point `s` of a finite set `S ⊆ H`, viewed
  as a polynomial in one designated variable of `MvPolynomial (Fin k) H`. Every polynomial the
  paper asks for is built out of these; this is the "Lagrange interpolation" behind
  the paper's remark ("the `φ_i`'s can be defined such that they are all of constant degree where
  the degree depends only on `|C₁|` and `|C₂|`").
* `ColorArithmetization` — the data `φ₁, φ₂, φ₃, φ₄` together with the
  two colour embeddings `C₁ ↪ H`, `C₂ ↪ H`, and
  `exists_colorArithmetization`, which builds them.
* `apPrimePsi` — the polynomial `ψ`, with `totalDegree_apPrimePsi_le` and the
  evaluation lemma `eval_apPrimePsi_tag` that reads off the four branches.
* `scaledSelect`, the projection `rhoProj`, the two selector-independent homogeneous successor
  matrices `rhoHomogeneousStep`, and `rhoTag`, each with its `mulVec` identity.
* `exists_apPrime_of_deBruijnColor` (the core of Proposition 23) and
  `exists_apPrime_reduction` (Proposition 23 itself).

## Index conventions

`APPrimeInstance H m` (from `PCP.HarshaSudan.AP.Basic`) uses **our `m` = the paper's `m - 1`** (the
*assignment* dimension), so `APPrimeInstance H (m' + 1)` is the paper's `AP'_{m'+2, h}`: the paper's
`m' = m - 2` is our `mm`, the assignment lives on `H^{m'+1} = H^{mm+1}` and the constraint is
checked on `H^{m'+2} = H^{mm+2}`. Concretely a constraint point is `x = (x̄, y, z)` with
`x̄ ∈ H^{mm}` (coordinates `0, …, mm-1`), `y = x_{mm}` and `z = x_{mm+1}`.

Correspondingly the paper's hypothesis `h(n)^{m(n)-2} ≥ n` reads `n ≤ h ^ mm` here.

## Errata

Each of the following is checked against the formalization below.

1. **The subfield embedding.** "as `h^{m-2} ≥ n`, there exists a field `H` of
   size `h(n)` such that the field `GF(2^{n/m'})` can be embedded in `H`". A cardinality
   inequality does not produce a subfield embedding: `GF(2^a) ↪ H` forces `char H = 2` and
   `a ∣ log₂ |H|`. Concrete witness: `n = 5`, `m = 4` (so `m' = 2`), `h = 5`. Then
   `h^{m-2} = 25 ≥ 5 = n`, so the paper's hypothesis holds; but the only field of size `5` is
   `GF(5)`, of characteristic `5`, which contains no copy of `GF(2^{n/m'}) = GF(2^2) = GF(4)` —
   indeed no copy of `GF(2)`. The embedding is therefore carried below as an explicit hypothesis
   `ι : AdjoinRoot p →+* H` (a ring hom out of a field is automatically injective, so this is
   exactly "`GF(2^{n'/mm})` is a subfield of `H`").
2. **`n` versus `n'`.** Proposition 17 is applied to produce an instance
   `(𝓑_{n'}, T)` on `n'` bits with `N = 2^{n'} ≈ n`, and then every subsequent occurrence of the
   graph parameter is written `n`: "`GF(2^{n/m'})`", "`the graph B_n`", "`𝒞 = {1, α, …, α^{5n}}`".
   These must all be `n'` (the graph `𝓑_{n'}` has `5n'·2^{n'}` vertices, and its layer counter
   runs mod `5n'`, not mod `5n`). Everything below is stated in `n'`.
3. **The name `ρ₆`.** "Also define `ρ : H^m → H` such that `ρ₆ : (x̄,y,z) ↦ z`."
   Definition 22's seventh map is named `ρ`, and `AP'` has no `ρ₆` (that name belongs to
   Definition 7's sixth map, a different problem). Read as `ρ : (x̄,y,z) ↦ z`; formalized as
   `rhoTag`.
4. **`φ₁|_{C₁×C₂³} = φ`.** Specifying `φ₁` by *equality of values* with `φ` is
   not what the construction needs, and is in general impossible: `φ` takes values in `ℤ⁺`
   (`ℕ` after the Definition 16 errata recorded in `PCP.HarshaSudan.AP.DeBruijn`) while `φ₁`
   takes values in `H`, which has positive characteristic, so a violated constraint whose value
   `φ(⋯)` happens to be a multiple of `char H` would be cast to `0` and read as satisfied. What
   Definition 22's `ψ(⋯) = 0` constraint actually needs is only `φ₁ = 0 ⟺ φ = 0` on `C₁ × C₂³`; that
   is the reading formalized in `ColorArithmetization.φ₁_spec`, in the sharp form "`φ₁` evaluates to
   `0` or `1` according as `φ` vanishes or not".
5. **The four tags `t = 1,2,3,4`.** These must be four *distinct* elements of
   `H`, and in the case at hand they are not: `H` contains `GF(2^{n'/m'})`, so `char H = 2`, and
   `{1,2,3,4} = {1,0,1,0} = {0,1}` has two elements. The case split would then conflate the `φ₁`
   branch with the `φ₃` branch and the `φ₂` branch with the `φ₄` branch. Carried below as an
   explicit injective `tag : Fin 4 → H` (which additionally needs `4 ≤ |H|`).
6. **"arbitrary otherwise".** `ψ` must satisfy `ψ(⋯) = 0` for **every**
   `x ∈ H^m` (Definition 22), and `ρ(x) = z` ranges over all of `H`, not just over the four tags.
   An arbitrary choice on the remaining `|H| - 4` values of `t` therefore makes the
   instance unsatisfiable. Worse, *no* constant-degree `ψ` can vanish identically on
   `H^6 × (H ∖ {tags})` without vanishing identically: for fixed `a,…,f` the univariate
   polynomial `t ↦ ψ(a,…,f,t)` would have `|H| - 4` roots, so `deg_t ψ ≥ |H| - 4` unless
   `ψ(a,…,f,·) ≡ 0`. The construction can nevertheless be repaired, and `apPrimePsi` below does
   so: taking `ψ := δ₁(t)·φ₁ + δ₂(t)·φ₂ + δ₃(t)·φ₃ + δ₄(t)·φ₄` with `δ_j` the Lagrange
   deltas of the four tags, the "otherwise" value is the corresponding linear combination, which
   is automatically `0` once all four branches vanish — and conversely specializing `z` to
   `tag j` recovers branch `j` (`eval_apPrimePsi_tag`). So "arbitrary" must be read as "whatever
   the interpolation gives", not as a free choice.
7. **"Note each of the `ρ_i`'s are linear transformations".** Three of the five
   are *affine*, not linear, so they are not given by `m × (m-1)` matrices as Definition 22
   requires:
   * `ρ₃ : (x̄,y,z) ↦ ϱ₂(x̄,y)`, since `ϱ₂` is `ϱ₁` plus the constant `1` in one coordinate
     (`PCP.HarshaSudan.galoisBlockSucc` with `b = true`);
   * `ρ₄ : (x̄,y,z) ↦ (x̄,1)` and `ρ₅ : (x̄,y,z) ↦ (x̄,α^{5n})`, whose last coordinate is a nonzero
     constant.
   A linear map sends `0` to `0`, and all three send `0 ∈ H^m` to a vector with a nonzero
   coordinate, so none of them is linear. The corrected construction projectively scales the
   block row by the layer coordinate and retains that coordinate: the affine `+1` becomes a
   linear `α·y` term. Thus `rhoHomogeneousStep` ignores the selector `z`. The paper's endpoint maps
   `ρ₄, ρ₅` are both replaced by the projection `rhoProj`, which suffices because Proposition 17's
   constraint on the last router layer does not depend on the neighbour colours.
8. **The edge labelling.** `ρ₂ = ϱ₁` and `ρ₃ = ϱ₂` presuppose that the
   algebraic description of `𝓑_{n'}` matches the *labelled* edges `ϱ₁, ϱ₂` of Definition 15. It
   does not: Claim 19 itself only claims the two out-neighbours match "(not necessarily in that
   order)", and `PCP.HarshaSudan.AP.GaloisGraph` records why no linear map can do
   better — the swap bit is `κ(x) = x_1 + ∑_i c_{n-i+1} x_i`, a nonzero `GF(2)`-linear functional
   of `x`, which as a function of the *algebraic* coordinate is a trace form of degree
   `2^{n'/m'-1}`, not a constant-degree one. Since Definition 16's `φ(T(v), A(v), A(ϱ₁ v),
   A(ϱ₂ v))` is not symmetric in its last two arguments, the arithmetized constraint built from
   `ρ₂, ρ₃` is the one for the *unordered* pair, which is strictly weaker.
   `exists_apPrime_of_deBruijnColor` therefore assumes that `φ` is symmetric in its two neighbour
   colours (`hsymmetric`), which the fixed Proposition 17 problem `booleanRuleColorProblem`
   satisfies.
9. **The points outside the graph.** "we can view the graph `𝓑_n` as a
   graph on `H^{m'} × 𝒞` … we can further view `𝓑_n` as a graph on `H^{m'+1}`". The image of the
   vertex set under Proposition 21's embedding is `H^{m'} × 𝒞` with `|𝒞| = 5n'+1`, a *proper*
   subset of `H^{m'+1}` as soon as `|H| > 5n'+1`; but Definition 22 imposes the constraint at
   every `x ∈ H^m`, hence at every `(x̄,y) ∈ H^{m'+1}`, including the `|H| - (5n'+1)` layers that
   correspond to no vertex. On those points `φ₄` still forces `T(x̄,y) ∈ C₁` and `φ₃` still forces
   `A(x̄,y) ∈ C₂`, and `φ₁` still imposes the colouring constraint — and the layers outside `𝒞`
   are *not* closed under `ϱ_1, ϱ_2` (as soon as `orderOf α > 5n' + 1` we have `α^{-1} ∉ 𝒞`,
   while `ϱ_b(x̄, α^{-1})` has layer `α·α^{-1} = 1 ∈ 𝒞`),
   so those constraints interact with the real vertices. The paper never says how to
   extend `T` and the sought colouring off the image, and for a general Proposition 17 problem
   `P` no extension need exist. `exists_apPrime_of_deBruijnColor` therefore assumes a wildcard
   theorem colour (`hwildcard`: `φ(wildcard, ·, ·, ·) = 0`), which `T` takes at every point off
   the graph image; `booleanRuleColorProblem` has one.

## Degree bookkeeping

`exists_colorArithmetization` produces `deg = |C₁| + 3|C₂| + 1`. The stated bound is
`4·(|C₁| + |C₂|) + 1` rather than `4·(|C₁| + |C₂|)`: the `+1` is forced by the
degenerate case `C₁ = C₂ = ∅`, where `φ₂ = X₀ - X₁` still has degree `1` while
`4·(0 + 0) = 0`. `apPrimePsi` then has degree `≤ deg + 4`, whence the `+5` in Proposition 23.
-/

namespace PCP.HarshaSudan
section

open scoped BigOperators

noncomputable section

open MvPolynomial

/-! ## Lagrange deltas -/

section LagrangeDelta

variable {H : Type*} [Field H] [DecidableEq H]

/-- The Lagrange delta at `s` relative to the finite set `S ⊆ H`, as a polynomial in the single
variable `i` of `MvPolynomial (Fin k) H`: it evaluates to `1` at `x i = s` and to `0` at every
other point of `S`. This is the interpolation primitive behind the `φ_i`. -/
def lagrangeDelta {k : ℕ} (S : Finset H) (s : H) (i : Fin k) : MvPolynomial (Fin k) H :=
  C (∏ u ∈ S.erase s, (s - u))⁻¹ * ∏ u ∈ S.erase s, (X i - C u)

/-- `lagrangeDelta` has total degree at most `|S|` (in fact at most `|S| - 1`). -/
theorem totalDegree_lagrangeDelta_le {k : ℕ} (S : Finset H) (s : H) (i : Fin k) :
    (lagrangeDelta S s i).totalDegree ≤ S.card := by
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
  refine le_trans (Finset.sum_le_card_nsmul _ _ 1 ?_) ?_
  · intro u _
    refine le_trans (MvPolynomial.totalDegree_sub _ _) ?_
    simp [MvPolynomial.totalDegree_X]
  · simpa using Finset.card_erase_le

/-- The defining property of `lagrangeDelta`: at any point whose `i`-th coordinate lies in `S`,
it evaluates to `1` or `0` according as that coordinate equals `s`. -/
theorem eval_lagrangeDelta {k : ℕ} (S : Finset H) (s : H) (i : Fin k) (x : Fin k → H)
    (hx : x i ∈ S) : eval x (lagrangeDelta S s i) = if x i = s then 1 else 0 := by
  rw [lagrangeDelta]
  simp only [map_mul, map_prod, map_sub, eval_C, eval_X]
  by_cases h : x i = s
  · subst h
    simp only [↓reduceIte]
    refine inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr ?_)
    intro u hu
    exact sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase hu))
  · simp only [h, ↓reduceIte]
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, hx⟩) (sub_self _), mul_zero]

end LagrangeDelta

section Membership

variable {H : Type*} [Field H]

/-- The membership test `∏_{c} (X i - emb c)`, whose zero set is exactly the range of `emb`. -/
def membershipPoly {Col : Type*} [Fintype Col] {k : ℕ} (emb : Col → H) (i : Fin k) :
    MvPolynomial (Fin k) H :=
  ∏ c : Col, (X i - C (emb c))

theorem totalDegree_membershipPoly_le {Col : Type*} [Fintype Col] {k : ℕ} (emb : Col → H)
    (i : Fin k) : (membershipPoly emb i).totalDegree ≤ Fintype.card Col := by
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
  refine le_trans (Finset.sum_le_card_nsmul _ _ 1 ?_) ?_
  · intro u _
    refine le_trans (MvPolynomial.totalDegree_sub _ _) ?_
    simp [MvPolynomial.totalDegree_X]
  · simp [Finset.card_univ]

theorem eval_membershipPoly_eq_zero_iff {Col : Type*} [Fintype Col] {k : ℕ} (emb : Col → H)
    (i : Fin k) (x : Fin k → H) :
    eval x (membershipPoly emb i) = 0 ↔ x i ∈ Set.range emb := by
  rw [membershipPoly]
  simp only [map_prod, map_sub, eval_X, eval_C]
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨c, -, hc⟩
    exact ⟨c, (sub_eq_zero.mp hc).symm⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, Finset.mem_univ c, sub_eq_zero.mpr hc.symm⟩

/-- The concrete membership product acquires no new roots after mapping its coefficients into a
field extension. -/
theorem eval_map_membershipPoly_eq_zero_iff {Col : Type*} [Fintype Col]
    {F : Type*} [Field F] (ι : H →+* F) {k : ℕ} (emb : Col → H) (i : Fin k)
    (x : Fin k → F) :
    eval x ((membershipPoly emb i).map ι) = 0 ↔
      x i ∈ Set.range (fun c => ι (emb c)) := by
  simp only [membershipPoly, map_prod, map_sub, map_X, map_C, eval_X, eval_C,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, hc.symm⟩

end Membership

/-! ## The polynomials `φ₁, …, φ₄` -/

/-- The arithmetizations `φ₁, φ₂, φ₃, φ₄`, in the proof of Proposition 23, together with the
embeddings of the colour sets `C₁`, `C₂` into `H` (the paper's "We can also view the set of colors
`C₁` and `C₂` as embedded in the field `H`").

`φ₁` is specified by "evaluates to `0` exactly where `φ` vanishes" rather than by the paper's
`φ₁|_{C₁×C₂³} = φ`; see errata item 4 in the module docstring. -/
structure ColorArithmetization (P : DeBruijnColorProblem) (H : Type*) [Field H] where
  /-- The embedding `C₁ ↪ H`. -/
  emb₁ : P.C₁ → H
  /-- The embedding `C₂ ↪ H`. -/
  emb₂ : P.C₂ → H
  emb₁_injective : Function.Injective emb₁
  emb₂_injective : Function.Injective emb₂
  /-- The common degree bound ("all of constant degree"). -/
  deg : ℕ
  /-- `φ₁ : H^4 → H`, the arithmetization of the colouring constraint `φ`. -/
  φ₁ : MvPolynomial (Fin 4) H
  /-- `φ₂ : H^2 → H`, the equality test. -/
  φ₂ : MvPolynomial (Fin 2) H
  φ₁_deg : φ₁.totalDegree ≤ deg
  φ₂_deg : φ₂.totalDegree ≤ deg
  φ₃_deg : (membershipPoly emb₂ (0 : Fin 1)).totalDegree ≤ deg
  φ₄_deg : (membershipPoly emb₁ (0 : Fin 1)).totalDegree ≤ deg
  φ₁_spec : ∀ (t : P.C₁) (a b c : P.C₂),
    eval ![emb₁ t, emb₂ a, emb₂ b, emb₂ c] φ₁ = (if P.varphi t a b c = 0 then 0 else 1)
  φ₂_spec : ∀ a b : H, eval ![a, b] φ₂ = 0 ↔ a = b

namespace ColorArithmetization

variable {P : DeBruijnColorProblem} {H : Type*} [Field H]

/-- `φ₃` is definitionally the concrete membership product for `C₂`. -/
def φ₃ (CA : ColorArithmetization P H) : MvPolynomial (Fin 1) H :=
  membershipPoly CA.emb₂ 0

/-- `φ₄` is definitionally the concrete membership product for `C₁`. -/
def φ₄ (CA : ColorArithmetization P H) : MvPolynomial (Fin 1) H :=
  membershipPoly CA.emb₁ 0

theorem φ₃_spec (CA : ColorArithmetization P H) (a : H) :
    eval ![a] CA.φ₃ = 0 ↔ a ∈ Set.range CA.emb₂ := by
  simpa [φ₃] using eval_membershipPoly_eq_zero_iff CA.emb₂ 0 ![a]

theorem φ₄_spec (CA : ColorArithmetization P H) (a : H) :
    eval ![a] CA.φ₄ = 0 ↔ a ∈ Set.range CA.emb₁ := by
  simpa [φ₄] using eval_membershipPoly_eq_zero_iff CA.emb₁ 0 ![a]

end ColorArithmetization

/-! ## Building the `φ_i` -/

section Build

variable {P : DeBruijnColorProblem} {H : Type*} [Field H] [DecidableEq H]

/-- `φ₁`: the Lagrange interpolation on `C₁ × C₂³` of the `0/1`-valued
indicator of "`φ` does not vanish". -/
def colorConstraintPoly (P : DeBruijnColorProblem) (e₁ : P.C₁ → H) (e₂ : P.C₂ → H) :
    MvPolynomial (Fin 4) H :=
  ∑ w : P.C₁ × P.C₂ × P.C₂ × P.C₂,
    C (if P.varphi w.1 w.2.1 w.2.2.1 w.2.2.2 = 0 then (0 : H) else 1) *
      (lagrangeDelta (Finset.image e₁ Finset.univ) (e₁ w.1) 0 *
        lagrangeDelta (Finset.image e₂ Finset.univ) (e₂ w.2.1) 1 *
        lagrangeDelta (Finset.image e₂ Finset.univ) (e₂ w.2.2.1) 2 *
        lagrangeDelta (Finset.image e₂ Finset.univ) (e₂ w.2.2.2) 3)

theorem totalDegree_colorConstraintPoly_le (P : DeBruijnColorProblem) (e₁ : P.C₁ → H)
    (e₂ : P.C₂ → H) : (colorConstraintPoly P e₁ e₂).totalDegree ≤
      Fintype.card P.C₁ + 3 * Fintype.card P.C₂ := by
  have hb₁ : ∀ (u : P.C₁) (i : Fin 4),
      (lagrangeDelta (Finset.image e₁ Finset.univ) (e₁ u) i).totalDegree
        ≤ Fintype.card P.C₁ := fun u i =>
    le_trans (totalDegree_lagrangeDelta_le _ _ _)
      (le_trans Finset.card_image_le (le_of_eq (Finset.card_univ)))
  have hb₂ : ∀ (u : P.C₂) (i : Fin 4),
      (lagrangeDelta (Finset.image e₂ Finset.univ) (e₂ u) i).totalDegree
        ≤ Fintype.card P.C₂ := fun u i =>
    le_trans (totalDegree_lagrangeDelta_le _ _ _)
      (le_trans Finset.card_image_le (le_of_eq (Finset.card_univ)))
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le ?_)
  intro w _
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  refine le_trans (add_le_add (le_trans (MvPolynomial.totalDegree_mul _ _)
    (add_le_add (le_trans (MvPolynomial.totalDegree_mul _ _)
      (add_le_add (hb₁ w.1 0) (hb₂ w.2.1 1))) (hb₂ w.2.2.1 2))) (hb₂ w.2.2.2 3)) ?_
  omega

theorem eval_colorConstraintPoly (P : DeBruijnColorProblem) {e₁ : P.C₁ → H} {e₂ : P.C₂ → H}
    (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂)
    (t : P.C₁) (a b c : P.C₂) :
    eval ![e₁ t, e₂ a, e₂ b, e₂ c] (colorConstraintPoly P e₁ e₂)
      = if P.varphi t a b c = 0 then 0 else 1 := by
  classical
  set x : Fin 4 → H := ![e₁ t, e₂ a, e₂ b, e₂ c] with hx
  have hx0 : x 0 = e₁ t := by simp [hx]
  have hx1 : x 1 = e₂ a := by simp [hx]
  have hx2 : x 2 = e₂ b := by simp [hx]
  have hx3 : x 3 = e₂ c := by simp [hx]
  have hδ₁ : ∀ u : P.C₁,
      eval x (lagrangeDelta (Finset.image e₁ Finset.univ) (e₁ u) 0) = if u = t then 1 else 0 := by
    intro u
    rw [eval_lagrangeDelta _ _ _ _ (by rw [hx0]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))]
    rw [hx0]
    by_cases h : u = t
    · simp [h]
    · simp only [h, ↓reduceIte]
      exact ite_eq_right fun hh => absurd (he₁ hh).symm h
  have hδ₂ : ∀ (u v : P.C₂) (i : Fin 4), x i = e₂ v →
      eval x (lagrangeDelta (Finset.image e₂ Finset.univ) (e₂ u) i) = if u = v then 1 else 0 := by
    intro u v i hi
    rw [eval_lagrangeDelta _ _ _ _ (by rw [hi]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))]
    rw [hi]
    by_cases h : u = v
    · simp [h]
    · simp only [h, ↓reduceIte]
      exact ite_eq_right fun hh => absurd (he₂ hh).symm h
  rw [colorConstraintPoly]
  simp only [map_sum, map_mul, eval_C, hδ₁, hδ₂ _ a 1 hx1, hδ₂ _ b 2 hx2, hδ₂ _ c 3 hx3]
  refine Finset.sum_eq_single_of_mem (t, a, b, c) (Finset.mem_univ _) ?_ |>.trans (by simp)
  rintro ⟨u, v, w, y⟩ - hne
  by_cases h1 : u = t
  · by_cases h2 : v = a
    · by_cases h3 : w = b
      · by_cases h4 : y = c
        · exact absurd (by subst h1; subst h2; subst h3; subst h4; rfl) hne
        · simp [h4]
      · simp [h3]
    · simp [h2]
  · simp [h1]

/-- **Construction of the `φ_i`** (proof of Proposition 23): "It can easily be seen that the `φ_i`'s
can be defined such that they are all of constant degree where the degree depends only on the
cardinality of the sets `C₁` and `C₂`." The construction is Lagrange interpolation over `H`: `φ₁`
interpolates the `0/1` indicator of "`φ` does not vanish" on `C₁ × C₂³`, `φ₂ = X₀ - X₁`, and `φ₃`,
`φ₄` are the vanishing polynomials of the embedded colour sets.

The degree bound carries a `+1` relative to `4·(|C₁| + |C₂|)`: in the degenerate case
`C₁ = C₂ = ∅` the equality test `φ₂ = X₀ - X₁` still has degree `1`. -/
noncomputable def colorArithmetizationOfEmbeddings (P : DeBruijnColorProblem) (H : Type*)
    [Field H] [DecidableEq H] (e₁ : P.C₁ → H) (e₂ : P.C₂ → H)
    (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂) :
    ColorArithmetization P H := by
  classical
  refine { emb₁ := e₁,
            emb₂ := e₂,
            emb₁_injective := he₁,
            emb₂_injective := he₂,
            deg := Fintype.card P.C₁ + 3 * Fintype.card P.C₂ + 1,
            φ₁ := colorConstraintPoly P e₁ e₂,
            φ₂ := X 0 - X 1,
            φ₁_deg := le_trans (totalDegree_colorConstraintPoly_le P e₁ e₂) (by omega),
            φ₂_deg := ?_,
            φ₃_deg := le_trans (totalDegree_membershipPoly_le e₂ _) (by omega),
            φ₄_deg := le_trans (totalDegree_membershipPoly_le e₁ _) (by omega),
            φ₁_spec := fun t a b c =>
              eval_colorConstraintPoly P he₁ he₂ t a b c,
            φ₂_spec := ?_ }
  · refine le_trans (MvPolynomial.totalDegree_sub _ _) ?_
    simp [MvPolynomial.totalDegree_X]
  · intro a b
    simp [sub_eq_zero]

theorem exists_colorArithmetization (P : DeBruijnColorProblem) (H : Type*) [Field H] [Fintype H]
    [DecidableEq H] (hcard : Fintype.card P.C₁ + Fintype.card P.C₂ ≤ Fintype.card H) :
    ∃ CA : ColorArithmetization P H,
      CA.deg ≤ 4 * (Fintype.card P.C₁ + Fintype.card P.C₂) + 1 := by
  obtain ⟨e₁⟩ := Function.Embedding.nonempty_of_card_le (α := P.C₁) (β := H) (by omega)
  obtain ⟨e₂⟩ := Function.Embedding.nonempty_of_card_le (α := P.C₂) (β := H) (by omega)
  refine ⟨colorArithmetizationOfEmbeddings P H e₁ e₂ e₁.injective e₂.injective, ?_⟩
  change Fintype.card P.C₁ + 3 * Fintype.card P.C₂ + 1 ≤
    4 * (Fintype.card P.C₁ + Fintype.card P.C₂) + 1
  omega

end Build

/-! ## `ψ` -/

section Psi

variable {P : DeBruijnColorProblem} {H : Type*} [Field H] [DecidableEq H]

/-- The four case selectors of `ψ`. `δ_j` is the Lagrange delta of `tag j` among
the four tags, in the last variable of `MvPolynomial (Fin 7) H` — the variable that Definition 22
feeds `ρ(x)` into. See errata item 5 for why the tags cannot be taken to be `1, 2, 3, 4`. -/
def apPrimeSelector (tag : Fin 4 → H) (j : Fin 4) : MvPolynomial (Fin 7) H :=
  lagrangeDelta (Finset.image tag Finset.univ) (tag j) 6

theorem totalDegree_apPrimeSelector_le (tag : Fin 4 → H) (j : Fin 4) :
    (apPrimeSelector tag j).totalDegree ≤ 4 :=
  le_trans (totalDegree_lagrangeDelta_le _ _ _)
    (le_trans Finset.card_image_le (by simp))

theorem eval_apPrimeSelector (tag : Fin 4 → H) (htag : Function.Injective tag) (i j : Fin 4)
    (v : Fin 7 → H) (hv : v 6 = tag j) :
    eval v (apPrimeSelector tag i) = if j = i then 1 else 0 := by
  rw [apPrimeSelector,
    eval_lagrangeDelta _ _ _ _
      (by rw [hv]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)), hv]
  by_cases h : j = i
  · simp [h]
  · simp only [h, ↓reduceIte]
    exact ite_eq_right fun hh => absurd (htag hh) h

/-- Transporting a selector polynomial is the selector for the transported tags. -/
theorem map_apPrimeSelector {F : Type*} [Field F] [DecidableEq F] (ι : H →+* F)
    (tag : Fin 4 → H) (i : Fin 4) :
    (apPrimeSelector tag i).map ι = apPrimeSelector (fun j => ι (tag j)) i := by
  classical
  rw [apPrimeSelector, apPrimeSelector, lagrangeDelta, lagrangeDelta]
  simp only [map_mul, map_C, map_prod, map_sub, map_X]
  let S : Finset H := Finset.image tag Finset.univ
  have himage : (S.erase (tag i)).image ι =
      (Finset.image (fun j => ι (tag j)) Finset.univ).erase (ι (tag i)) := by
    rw [Finset.image_erase ι.injective]
    simp only [S, Finset.image_image]
    change (Finset.image (fun j => ι (tag j)) Finset.univ).erase (ι (tag i)) = _
    rfl
  rw [← himage]
  congr 1
  · congr 1
    simp only [map_inv₀, map_prod, map_sub]
    rw [Finset.prod_image ι.injective.injOn]
  · rw [Finset.prod_image ι.injective.injOn]

/-- **The polynomial `ψ` of Proposition 23's proof.** The variables of `MvPolynomial (Fin 7) H` are
the paper's `(a, b, c, d, e, f, t)`, matching `PCP.HarshaSudan.APPrimeInstance.args`: `a = T(ρ₁ x)`,
`b, c, d, e, f = A(ρ₁ x), …, A(ρ₅ x)` and `t = ρ(x)`.

The paper's case split "`φ₁(a,b,c,d)` if `t = 1`, …, arbitrary otherwise" is arithmetized as the
Lagrange combination `∑_j δ_j(t)·φ_j`; the "otherwise" value is then *not* free — see errata
item 6. -/
def apPrimePsi (tag : Fin 4 → H) (CA : ColorArithmetization P H) : MvPolynomial (Fin 7) H :=
  apPrimeSelector tag 0 * rename (![0, 1, 2, 3] : Fin 4 → Fin 7) CA.φ₁
    + apPrimeSelector tag 1 * rename (![4, 5] : Fin 2 → Fin 7) CA.φ₂
    + apPrimeSelector tag 2 * rename (![1] : Fin 1 → Fin 7) CA.φ₃
    + apPrimeSelector tag 3 * rename (![0] : Fin 1 → Fin 7) CA.φ₄

theorem totalDegree_apPrimePsi_le (tag : Fin 4 → H) (CA : ColorArithmetization P H) :
    (apPrimePsi tag CA).totalDegree ≤ CA.deg + 4 := by
  have hstep : ∀ {k : ℕ} (j : Fin 4) (f : Fin k → Fin 7)
      (q : MvPolynomial (Fin k) H), q.totalDegree ≤ CA.deg →
      (apPrimeSelector tag j * rename f q).totalDegree ≤ CA.deg + 4 := by
    intro k j f q hq
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    have hr := MvPolynomial.totalDegree_rename_le f q
    have := totalDegree_apPrimeSelector_le tag j
    omega
  have h₁ := hstep 0 (![0, 1, 2, 3] : Fin 4 → Fin 7) CA.φ₁ CA.φ₁_deg
  have h₂ := hstep 1 (![4, 5] : Fin 2 → Fin 7) CA.φ₂ CA.φ₂_deg
  have h₃ := hstep 2 (![1] : Fin 1 → Fin 7) CA.φ₃ CA.φ₃_deg
  have h₄ := hstep 3 (![0] : Fin 1 → Fin 7) CA.φ₄ CA.φ₄_deg
  rw [apPrimePsi]
  refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
  refine max_le (le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ h₃)) h₄
  exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le h₁ h₂)

/-- The four branch values of `ψ` at an argument vector `v`, in the order `φ₁, φ₂, φ₃, φ₄`. -/
def apPrimeBranch (CA : ColorArithmetization P H) (v : Fin 7 → H) : Fin 4 → H :=
  ![eval ![v 0, v 1, v 2, v 3] CA.φ₁, eval ![v 4, v 5] CA.φ₂,
    eval ![v 1] CA.φ₃, eval ![v 0] CA.φ₄]

/-- The four branch polynomials evaluated after transporting their coefficients to a
field extension. -/
def apPrimeBranchOver {F : Type*} [Field F] (ι : H →+* F)
    (CA : ColorArithmetization P H) (v : Fin 7 → F) : Fin 4 → F :=
  ![eval ![v 0, v 1, v 2, v 3] (CA.φ₁.map ι),
    eval ![v 4, v 5] (CA.φ₂.map ι), eval ![v 1] (CA.φ₃.map ι),
    eval ![v 0] (CA.φ₄.map ι)]

theorem eval_apPrimePsi (tag : Fin 4 → H) (CA : ColorArithmetization P H) (v : Fin 7 → H) :
    eval v (apPrimePsi tag CA)
      = ∑ j : Fin 4, eval v (apPrimeSelector tag j) * apPrimeBranch CA v j := by
  have h₁ : (v ∘ (![0, 1, 2, 3] : Fin 4 → Fin 7)) = ![v 0, v 1, v 2, v 3] := by
    funext i; fin_cases i <;> rfl
  have h₂ : (v ∘ (![4, 5] : Fin 2 → Fin 7)) = ![v 4, v 5] := by
    funext i; fin_cases i <;> rfl
  have h₃ : (v ∘ (![1] : Fin 1 → Fin 7)) = ![v 1] := by
    funext i; fin_cases i; rfl
  have h₄ : (v ∘ (![0] : Fin 1 → Fin 7)) = ![v 0] := by
    funext i; fin_cases i; rfl
  rw [apPrimePsi]
  simp only [map_add, map_mul, eval_rename, h₁, h₂, h₃, h₄, apPrimeBranch,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf
  rfl

/-- The selector expansion remains exact after transporting coefficients to an extension field.
-/
theorem eval_map_apPrimePsi {F : Type*} [Field F] (ι : H →+* F) (tag : Fin 4 → H)
    (CA : ColorArithmetization P H) (v : Fin 7 → F) :
    eval v ((apPrimePsi tag CA).map ι) =
      ∑ j : Fin 4, eval v ((apPrimeSelector tag j).map ι) * apPrimeBranchOver ι CA v j := by
  have h₁ : (v ∘ (![0, 1, 2, 3] : Fin 4 → Fin 7)) = ![v 0, v 1, v 2, v 3] := by
    funext i; fin_cases i <;> rfl
  have h₂ : (v ∘ (![4, 5] : Fin 2 → Fin 7)) = ![v 4, v 5] := by
    funext i; fin_cases i <;> rfl
  have h₃ : (v ∘ (![1] : Fin 1 → Fin 7)) = ![v 1] := by
    funext i; fin_cases i; rfl
  have h₄ : (v ∘ (![0] : Fin 1 → Fin 7)) = ![v 0] := by
    funext i; fin_cases i; rfl
  rw [apPrimePsi]
  simp only [map_add, map_mul, MvPolynomial.map_rename, eval_rename, h₁, h₂, h₃, h₄,
    apPrimeBranchOver, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf
  rfl

/-- At a transported branch tag, the mapped selector polynomial reads the corresponding
mapped branch. -/
theorem eval_map_apPrimePsi_tag {F : Type*} [Field F] [DecidableEq F] (ι : H →+* F)
    (tag : Fin 4 → H) (htag : Function.Injective tag) (CA : ColorArithmetization P H)
    (v : Fin 7 → F) (j : Fin 4) (hv : v 6 = ι (tag j)) :
    eval v ((apPrimePsi tag CA).map ι) = apPrimeBranchOver ι CA v j := by
  rw [eval_map_apPrimePsi]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [map_apPrimeSelector, eval_apPrimeSelector (fun i => ι (tag i))
      (ι.injective.comp htag) j j v hv]
    simp
  · intro i _ hi
    rw [map_apPrimeSelector, eval_apPrimeSelector (fun k => ι (tag k))
      (ι.injective.comp htag) i j v hv]
    simp [Ne.symm hi]

/-- The concrete tag-3 membership branch has no spurious extension-field solutions. -/
theorem assignment_mem_of_eval_map_apPrimePsi_tag_three {F : Type*} [Field F] [DecidableEq F]
    (ι : H →+* F) (tag : Fin 4 → H) (htag : Function.Injective tag)
    (CA : ColorArithmetization P H) (v : Fin 7 → F) (hv : v 6 = ι (tag 2))
    (hzero : eval v ((apPrimePsi tag CA).map ι) = 0) :
    v 1 ∈ Set.range (fun c => ι (CA.emb₂ c)) := by
  have hbranch := (eval_map_apPrimePsi_tag ι tag htag CA v 2 hv).symm.trans hzero
  have hmem : eval ![v 1] (CA.φ₃.map ι) = 0 := by
    simpa [apPrimeBranchOver] using hbranch
  simpa [ColorArithmetization.φ₃] using
    (eval_map_membershipPoly_eq_zero_iff ι CA.emb₂ 0 ![v 1]).1 hmem

/-- **The `t = tag j` branch of `ψ`**: specializing the tag coordinate to
`tag j` reads off exactly the `j`-th of `φ₁, φ₂, φ₃, φ₄`. -/
theorem eval_apPrimePsi_tag (tag : Fin 4 → H) (htag : Function.Injective tag)
    (CA : ColorArithmetization P H) (v : Fin 7 → H) (j : Fin 4) (hv : v 6 = tag j) :
    eval v (apPrimePsi tag CA) = apPrimeBranch CA v j := by
  rw [eval_apPrimePsi]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [eval_apPrimeSelector tag htag j j v hv]
    simp
  · intro i _ hi
    rw [eval_apPrimeSelector tag htag i j v hv]
    simp [Ne.symm hi]

/-- **The "otherwise" branch of `ψ`** (errata item 6): once all four `φ_i` vanish at `v`, `ψ`
vanishes at `v` *whatever* the tag coordinate `v 6` is — including at the `|H| - 4` values that
correspond to no branch of the paper's case split. -/
theorem eval_apPrimePsi_eq_zero (tag : Fin 4 → H) (CA : ColorArithmetization P H)
    (v : Fin 7 → H) (h : ∀ j : Fin 4, apPrimeBranch CA v j = 0) :
    eval v (apPrimePsi tag CA) = 0 := by
  rw [eval_apPrimePsi]
  refine Finset.sum_eq_zero ?_
  intro j _
  rw [h j, mul_zero]

end Psi

/-! ## The linear maps `ρ_1, …, ρ_5, ρ`

Here `mm` is the paper's `m' = m - 2`; a constraint point is `x = (x̄, y, z) ∈ H^{mm+2}` with
`x̄ = (x_0, …, x_{mm-1})`, `y = x_{mm}`, `z = x_{mm+1}`, and each `ρ_i` maps into the assignment
space `H^{mm+1}`.

Errata item 7: `ρ₃, ρ₄, ρ₅` as the paper writes them are affine, not linear. The versions below
replace the paper's constants by multiples of the free coordinate `z`, and agree with the paper's
maps exactly on the slice `z = τ` where `τ` is the tag of the branch that uses them. The instance
`colorAPPrimeInstance` uses the homogeneous successors `rhoHomogeneousStep` instead. -/

section Rho

variable {H : Type*} [Field H]

/-- The matrix of the linear map `x ↦ fun i => co i * x (src i)` — every `ρ_i` below is a sum of
at most two of these. -/
def scaledSelect {r c : ℕ} (co : Fin r → H) (src : Fin r → Fin c) : Matrix (Fin r) (Fin c) H :=
  Matrix.of fun i j => if j = src i then co i else 0

theorem scaledSelect_mulVec {r c : ℕ} (co : Fin r → H) (src : Fin r → Fin c) (x : Fin c → H) :
    (scaledSelect co src).mulVec x = fun i => co i * x (src i) := by
  funext i
  simp [scaledSelect, Matrix.mulVec, dotProduct, Finset.sum_ite_eq']

/-- `ρ₁ : (x̄, y, z) ↦ (x̄, y)`, the projection forgetting `z`. -/
def rhoProj (H : Type*) [Field H] (mm : ℕ) : Matrix (Fin (mm + 1)) (Fin (mm + 2)) H :=
  scaledSelect (fun _ => 1) (fun i => i.castSucc)

theorem rhoProj_mulVec {mm : ℕ} (x : Fin (mm + 2) → H) :
    (rhoProj H mm).mulVec x = fun i => x i.castSucc := by
  rw [rhoProj, scaledSelect_mulVec]
  funext i
  rw [one_mul]

/-- The coefficient vector of the block shift `ϱ₁` read on `H^{mm+2}`. -/
def stepCo (α : H) (mm : ℕ) : Fin (mm + 1) → H :=
  fun i => if (i : ℕ) = mm then α else if (i : ℕ) + 1 = mm then α else 1

/-- The source-index vector of the block shift `ϱ₁` read on `H^{mm+2}`. -/
def stepSrc (mm : ℕ) : Fin (mm + 1) → Fin (mm + 2) :=
  fun i => if (i : ℕ) = mm then ⟨mm, by omega⟩ else
    if (i : ℕ) + 1 = mm then 0 else ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩

/-- Coefficients of the selector-independent homogeneous block successor. -/
def homogeneousStepCo (α : H) (mm : ℕ) : Fin (mm + 1) → H :=
  fun i => if (i : ℕ) + 1 = mm then α ^ 2 else α

/-- The two homogeneous Galois successors as matrices on the AP constraint space.  The final
constraint coordinate is ignored, so the assignment arguments stay fixed while the interpolation
selector varies. -/
def rhoHomogeneousStep (α : H) (mm : ℕ) (b : Bool) :
    Matrix (Fin (mm + 1)) (Fin (mm + 2)) H :=
  scaledSelect (homogeneousStepCo α mm) (stepSrc mm) +
    scaledSelect (fun i => if b = true ∧ (i : ℕ) + 1 = mm then α else 0)
      (fun _ => ⟨mm, by omega⟩)

theorem rhoHomogeneousStep_mulVec {mm : ℕ} [NeZero mm] (α : H) (b : Bool)
    (x : Fin (mm + 2) → H) :
    (rhoHomogeneousStep α mm b).mulVec x =
      homogeneousBlockSucc α (fun i => x i.castSucc) b := by
  rw [rhoHomogeneousStep, Matrix.add_mulVec, scaledSelect_mulVec, scaledSelect_mulVec]
  funext i
  have hlast : (⟨mm, by omega⟩ : Fin (mm + 2)) = (Fin.last mm).castSucc := by
    ext
    simp
  induction i using Fin.lastCases with
  | last =>
      simp [homogeneousStepCo, stepSrc, homogeneousBlockSucc, hlast]
  | cast j =>
      have hjm : (j : ℕ) < mm := j.isLt
      have hne : ¬((j : ℕ) = mm) := by omega
      by_cases hj : (j : ℕ) + 1 = mm
      ·
        simp [homogeneousBlockSucc, homogeneousStepCo, stepSrc, hne, hj, hlast]
      ·
        simp only [Pi.add_apply, homogeneousBlockSucc, Fin.snoc_castSucc, homogeneousStepCo,
          stepSrc, Fin.val_castSucc, hne, hj, and_false, ite_false, zero_mul, add_zero]
        have hmm : 1 < mm := by omega
        have h1 : ((j + 1 : Fin mm) : ℕ) = (j : ℕ) + 1 := by
          rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hmm, Nat.mod_eq_of_lt (by omega)]
        have hnext : (⟨(j : ℕ) + 1, by omega⟩ : Fin (mm + 2)) =
            ((j + 1 : Fin mm).castSucc).castSucc := by
          apply Fin.ext
          exact h1.symm
        exact congrArg (fun u => α * x u) hnext

/-- `ρ₂ : (x̄, y, z) ↦ ϱ₁(x̄, y)`. -/
def rhoStep₁ (α : H) (mm : ℕ) : Matrix (Fin (mm + 1)) (Fin (mm + 2)) H :=
  scaledSelect (stepCo α mm) (stepSrc mm)

/-- `ρ₃ : (x̄, y, z) ↦ ϱ₂(x̄, y)`, with the constant `1` of `ϱ₂` replaced by
`τ⁻¹ z`; see errata item 7. -/
def rhoStep₂ (α τ : H) (mm : ℕ) : Matrix (Fin (mm + 1)) (Fin (mm + 2)) H :=
  scaledSelect (stepCo α mm) (stepSrc mm)
    + scaledSelect (fun i => if (i : ℕ) + 1 = mm then τ⁻¹ else 0) (fun _ => Fin.last (mm + 1))

/-- `ρ₄ : (x̄, y, z) ↦ (x̄, 1)`, with the constant `1` replaced by `τ⁻¹ z`;
see errata item 7. -/
def rhoWrapLow (τ : H) (mm : ℕ) : Matrix (Fin (mm + 1)) (Fin (mm + 2)) H :=
  scaledSelect (fun i => if (i : ℕ) = mm then τ⁻¹ else 1)
    (fun i => if (i : ℕ) = mm then Fin.last (mm + 1) else i.castSucc)

/-- `ρ₅ : (x̄, y, z) ↦ (x̄, α^{5n'})`, with the constant `α^{5n'}` replaced by
`τ⁻¹ α^{5n'} z`; see errata item 7. -/
def rhoWrapHigh (α τ : H) (mm L : ℕ) : Matrix (Fin (mm + 1)) (Fin (mm + 2)) H :=
  scaledSelect (fun i => if (i : ℕ) = mm then τ⁻¹ * α ^ L else 1)
    (fun i => if (i : ℕ) = mm then Fin.last (mm + 1) else i.castSucc)

/-- `ρ : (x̄, y, z) ↦ z` (the paper misnames it `ρ₆`, errata item 3). -/
def rhoTag (H : Type*) [Field H] (mm : ℕ) : Fin (mm + 2) → H :=
  fun j => if j = Fin.last (mm + 1) then 1 else 0

theorem rhoStep₁_mulVec {mm : ℕ} [NeZero mm] (α : H) (x : Fin (mm + 2) → H) :
    (rhoStep₁ α mm).mulVec x = galoisExtendedSucc α (fun i => x i.castSucc) false := by
  rw [rhoStep₁, scaledSelect_mulVec]
  funext i
  induction i using Fin.lastCases with
  | last =>
      simp only [galoisExtendedSucc, Fin.snoc_last, stepCo, stepSrc, Fin.val_last, ↓reduceIte]
      exact congrArg (fun u => α * x u) (by ext; simp)
  | cast j =>
      have hjm : (j : ℕ) < mm := j.isLt
      have hne : ¬((j : ℕ) = mm) := by omega
      simp only [galoisExtendedSucc, Fin.snoc_castSucc, galoisBlockSucc, stepCo, stepSrc,
        Fin.val_castSucc, hne, ↓reduceIte]
      by_cases hj : (j : ℕ) + 1 = mm
      · simp only [hj, ↓reduceIte]
        simp
      · simp only [hj, ↓reduceIte, one_mul]
        have hmm : 1 < mm := by omega
        have h1 : ((j + 1 : Fin mm) : ℕ) = (j : ℕ) + 1 := by
          rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hmm, Nat.mod_eq_of_lt (by omega)]
        exact congrArg x (Fin.ext (by simp [h1]))

/-- `ϱ₂` differs from `ϱ₁` by the constant `1` in the single coordinate `i` with `i + 1 = mm` —
the concrete witness for errata item 7. -/
theorem galoisExtendedSucc_true {mm : ℕ} [NeZero mm] (α : H) (v : Fin (mm + 1) → H)
    (i : Fin (mm + 1)) :
    galoisExtendedSucc α v true i
      = galoisExtendedSucc α v false i + (if (i : ℕ) + 1 = mm then 1 else 0) := by
  induction i using Fin.lastCases with
  | last => simp [galoisExtendedSucc]
  | cast j =>
      have hjm : (j : ℕ) < mm := j.isLt
      simp only [galoisExtendedSucc, Fin.snoc_castSucc, galoisBlockSucc, Fin.val_castSucc]
      by_cases hj : (j : ℕ) + 1 = mm <;> simp [hj]

theorem rhoStep₂_mulVec {mm : ℕ} [NeZero mm] (α τ : H) (hτ : τ ≠ 0) (x : Fin (mm + 2) → H)
    (hx : x (Fin.last (mm + 1)) = τ) :
    (rhoStep₂ α τ mm).mulVec x = galoisExtendedSucc α (fun i => x i.castSucc) true := by
  have h1 := rhoStep₁_mulVec (mm := mm) α x
  rw [rhoStep₁, scaledSelect_mulVec] at h1
  rw [rhoStep₂, Matrix.add_mulVec, scaledSelect_mulVec, scaledSelect_mulVec]
  funext i
  rw [Pi.add_apply, congrFun h1 i, hx, galoisExtendedSucc_true]
  congr 1
  by_cases h : (i : ℕ) + 1 = mm <;> simp [h, inv_mul_cancel₀ hτ]

theorem rhoWrapLow_mulVec {mm : ℕ} (τ : H) (hτ : τ ≠ 0) (x : Fin (mm + 2) → H)
    (hx : x (Fin.last (mm + 1)) = τ) :
    (rhoWrapLow τ mm).mulVec x = Fin.snoc (fun j : Fin mm => x j.castSucc.castSucc) 1 := by
  rw [rhoWrapLow, scaledSelect_mulVec]
  funext i
  induction i using Fin.lastCases with
  | last => simp [hx, inv_mul_cancel₀ hτ]
  | cast j =>
      have hjm : (j : ℕ) < mm := j.isLt
      simp [Nat.ne_of_lt hjm]

theorem rhoWrapHigh_mulVec {mm L : ℕ} (α τ : H) (hτ : τ ≠ 0) (x : Fin (mm + 2) → H)
    (hx : x (Fin.last (mm + 1)) = τ) :
    (rhoWrapHigh α τ mm L).mulVec x
      = Fin.snoc (fun j : Fin mm => x j.castSucc.castSucc) (α ^ L) := by
  rw [rhoWrapHigh, scaledSelect_mulVec]
  funext i
  induction i using Fin.lastCases with
  | last =>
      simp only [Fin.val_last, ↓reduceIte, Fin.snoc_last, hx]
      field_simp
  | cast j =>
      have hjm : (j : ℕ) < mm := j.isLt
      simp [Nat.ne_of_lt hjm]

theorem rhoTag_dotProduct {mm : ℕ} (x : Fin (mm + 2) → H) :
    ∑ j, rhoTag H mm j * x j = x (Fin.last (mm + 1)) := by
  simp [rhoTag, ite_mul, Finset.sum_ite_eq']

end Rho

/-! ## The concrete AP′ instance of Proposition 23 -/

section ConcreteInstance

variable {P : DeBruijnColorProblem} {H : Type*} [Field H] [Fintype H] [DecidableEq H]
  {mm : ℕ}

/-- The paper's AP′ instance once the total table `TH : H^(mm+1) → H` has been chosen.  The
selector polynomial `apPrimePsi tag CA` and all six linear maps are given explicitly. -/
def colorAPPrimeInstance (TH : (Fin (mm + 1) → H) → H) (tag : Fin 4 → H)
    (CA : ColorArithmetization P H) (α : H) (_L : ℕ) : APPrimeInstance H (mm + 1) where
  T := TH
  psiDeg := CA.deg + 4
  psi := apPrimePsi tag CA
  psi_totalDegree_le := totalDegree_apPrimePsi_le tag CA
  rho := ![rhoProj H mm, rhoHomogeneousStep α mm false, rhoHomogeneousStep α mm true,
    rhoProj H mm, rhoProj H mm]
  rhoLast := rhoTag H mm

@[simp] theorem colorAPPrimeInstance_psi (TH : (Fin (mm + 1) → H) → H)
    (tag : Fin 4 → H) (CA : ColorArithmetization P H) (α : H) (L : ℕ) :
    (colorAPPrimeInstance TH tag CA α L).psi = apPrimePsi tag CA := rfl

@[simp] theorem colorAPPrimeInstance_rho_zero (TH : (Fin (mm + 1) → H) → H)
    (tag : Fin 4 → H) (CA : ColorArithmetization P H) (α : H) (L : ℕ) :
    (colorAPPrimeInstance TH tag CA α L).rho 0 = rhoProj H mm := rfl

@[simp] theorem colorAPPrimeInstance_rho_one (TH : (Fin (mm + 1) → H) → H)
    (tag : Fin 4 → H) (CA : ColorArithmetization P H) (α : H) (L : ℕ) :
    (colorAPPrimeInstance TH tag CA α L).rho 1 = rhoHomogeneousStep α mm false := rfl

@[simp] theorem colorAPPrimeInstance_rho_two (TH : (Fin (mm + 1) → H) → H)
    (tag : Fin 4 → H) (CA : ColorArithmetization P H) (α : H) (L : ℕ) :
    (colorAPPrimeInstance TH tag CA α L).rho 2 = rhoHomogeneousStep α mm true := rfl

@[simp] theorem colorAPPrimeInstance_rho_three (TH : (Fin (mm + 1) → H) → H)
    (tag : Fin 4 → H) (CA : ColorArithmetization P H) (α : H) (L : ℕ) :
    (colorAPPrimeInstance TH tag CA α L).rho 3 = rhoProj H mm := rfl

@[simp] theorem colorAPPrimeInstance_rho_four (TH : (Fin (mm + 1) → H) → H)
    (tag : Fin 4 → H) (CA : ColorArithmetization P H) (α : H) (L : ℕ) :
    (colorAPPrimeInstance TH tag CA α L).rho 4 = rhoProj H mm := rfl

@[simp] theorem colorAPPrimeInstance_rhoLast (TH : (Fin (mm + 1) → H) → H)
    (tag : Fin 4 → H) (CA : ColorArithmetization P H) (α : H) (L : ℕ) :
    (colorAPPrimeInstance TH tag CA α L).rhoLast = rhoTag H mm := rfl

end ConcreteInstance

/-! ## Extension-stable color recovery -/

section ExtensionRecovery

variable {P : DeBruijnColorProblem} {H : Type*} [Field H] [Fintype H] [DecidableEq H]
  {F : Type*} [Field F] [DecidableEq F] {mm : ℕ}

/-- The tag-3 branch of the Proposition 23 construction forces every extension-valued
assignment value to be the image of an actual `C₂` color.  The hypotheses are the three equations of
the construction that the argument uses: `I.psi = apPrimePsi tag CA`, `I.rho 0 = rhoProj H mm`
(the projection `ρ₁`), and `I.rhoLast = rhoTag H mm` (the tag map `ρ`). -/
theorem satisfiesOver_assignment_mem_of_colorData (ι : H →+* F) (tag : Fin 4 → H)
    (htag : Function.Injective tag) (CA : ColorArithmetization P H)
    (I : APPrimeInstance H (mm + 1))
    (hpsi : I.psi = apPrimePsi tag CA) (hrho : I.rho 0 = rhoProj H mm)
    (hrhoLast : I.rhoLast = rhoTag H mm) {A : (Fin (mm + 1) → H) → F}
    (hA : I.SatisfiesOver ι A) (y : Fin (mm + 1) → H) :
    A y ∈ Set.range (fun c => ι (CA.emb₂ c)) := by
  let x : Fin (mm + 2) → H := Fin.snoc y (tag 2)
  let v : Fin 7 → F := I.argsOver ι A x
  have hrhoEval : I.rhoEval x = tag 2 := by
    rw [APPrimeInstance.rhoEval, hrhoLast, rhoTag_dotProduct]
    simp [x]
  have hv : v 6 = ι (tag 2) := by
    change I.argsOver ι A x (Fin.last 6) = ι (tag 2)
    simp only [APPrimeInstance.argsOver, Fin.cons_last, Fin.snoc_last, hrhoEval]
  have hzero : eval v ((apPrimePsi tag CA).map ι) = 0 := by
    rw [← hpsi]
    exact hA x
  have hmem := assignment_mem_of_eval_map_apPrimePsi_tag_three ι tag htag CA v hv hzero
  have hrhoProj : (I.rho 0).mulVec x = y := by
    rw [hrho, rhoProj_mulVec]
    funext i
    simp [x]
  have hv1 : v 1 = A y := by
    simp [v, APPrimeInstance.argsOver, hrhoProj]
  rwa [hv1] at hmem

/-- Specialization of extension-stable color recovery to the concrete Proposition 23 instance. -/
theorem colorAPPrimeInstance_satisfiesOver_assignment_mem (ι : H →+* F)
    (tag : Fin 4 → H) (htag : Function.Injective tag) (CA : ColorArithmetization P H)
    (TH : (Fin (mm + 1) → H) → H) (α : H) (L : ℕ)
    {A : (Fin (mm + 1) → H) → F}
    (hA : (colorAPPrimeInstance TH tag CA α L).SatisfiesOver ι A)
    (y : Fin (mm + 1) → H) :
    A y ∈ Set.range (fun c => ι (CA.emb₂ c)) :=
  satisfiesOver_assignment_mem_of_colorData ι tag htag CA
    (colorAPPrimeInstance TH tag CA α L) rfl rfl rfl hA y

/-- Extension-valued and base-field acceptance coincide for the concrete color-constrained AP′
instance.  The nontrivial direction is exactly the tag-3 membership recovery above. -/
theorem colorAPPrimeInstance_accepts_of_acceptsOver (ι : H →+* F)
    (tag : Fin 4 → H) (htag : Function.Injective tag) (CA : ColorArithmetization P H)
    (TH : (Fin (mm + 1) → H) → H) (α : H) (L : ℕ)
    (hI : (colorAPPrimeInstance TH tag CA α L).AcceptsOver ι) :
    (colorAPPrimeInstance TH tag CA α L).Accepts := by
  obtain ⟨A, hA⟩ := hI
  refine (colorAPPrimeInstance TH tag CA α L).accepts_of_satisfiesOver_of_mem_range ι A hA ?_
  intro y
  obtain ⟨c, hc⟩ :=
    colorAPPrimeInstance_satisfiesOver_assignment_mem ι tag htag CA TH α L hA y
  exact ⟨CA.emb₂ c, hc⟩

end ExtensionRecovery

/-! ## Proposition 23 -/

section Reduction

/-- The extended de Bruijn vertices whose layer is below `5n` (the vertices of the wrapped graph),
listed by word number and then layer; see `mem_activeVertexCandidates`. -/
def activeVertexCandidates (n : ℕ) : List (ExtendedDeBruijnVertex n) :=
  (List.range (2 ^ n)).flatMap fun w =>
    List.ofFn fun j : Fin (5 * n) =>
      (PCP.BenSassonSudan.wordOfNat n w, ⟨j.val, by omega⟩)

theorem activeVertexCandidates_length (n : ℕ) :
    (activeVertexCandidates n).length = 2 ^ n * (5 * n) := by
  simp [activeVertexCandidates]

theorem mem_activeVertexCandidates (n : ℕ) (v : ExtendedDeBruijnVertex n) :
    v ∈ activeVertexCandidates n ↔ v.2.val < 5 * n := by
  constructor
  · intro hv
    obtain ⟨w, hw, hj⟩ := List.mem_flatMap.mp hv
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hj
    rw [← hi]
    exact i.isLt
  · intro hv
    apply List.mem_flatMap.mpr
    refine ⟨PCP.BenSassonSudan.wnum v.1,
      List.mem_range.mpr (PCP.BenSassonSudan.wnum_lt_two_pow v.1), ?_⟩
    apply List.mem_ofFn.mpr
    refine ⟨⟨v.2.val, hv⟩, ?_⟩
    apply Prod.ext
    · exact PCP.BenSassonSudan.wordOfNat_wnum v.1
    · rfl

/-- The first vertex `v` of `activeVertexCandidates n` with `e v = y`, if any. For injective `e` it
inverts `e` on the vertices of layer below `5n` (`activeVertexSearch_eq_some`). -/
def activeVertexSearch {A : Type*} [DecidableEq A] (n : ℕ)
    (e : ExtendedDeBruijnVertex n → A) (y : A) :
    Option (ExtendedDeBruijnVertex n) :=
  (activeVertexCandidates n).find? fun v => decide (e v = y)

theorem activeVertexSearch_eq_some {A : Type*} [DecidableEq A] (n : ℕ)
    (e : ExtendedDeBruijnVertex n → A) (he : Function.Injective e)
    (v : ExtendedDeBruijnVertex n) (hv : v.2.val < 5 * n) :
    activeVertexSearch n e (e v) = some v := by
  have hmem := (mem_activeVertexCandidates n v).mpr hv
  have hex : ∃ w ∈ activeVertexCandidates n, decide (e w = e v) = true :=
    ⟨v, hmem, by simp⟩
  have hs := List.find?_isSome.mpr hex
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
  have hp := List.find?_some hw
  have heq : e w = e v := of_decide_eq_true hp
  have h := he heq
  rw [h] at hw
  exact hw

theorem activeVertexSearch_eq_none {A : Type*} [DecidableEq A] (n : ℕ)
    (e : ExtendedDeBruijnVertex n → A) (y : A) :
    activeVertexSearch n e y = none ↔
      ¬ ∃ v : ExtendedDeBruijnVertex n, v.2.val < 5 * n ∧ e v = y := by
  simp only [activeVertexSearch, List.find?_eq_none, Bool.not_eq_true,
    decide_eq_false_iff_not, mem_activeVertexCandidates]
  constructor
  · intro h ⟨v, hv, he⟩
    exact h v hv he
  · intro h v hv he
    exact h ⟨v, hv, he⟩

/-- The theorem-color table of Proposition 23: scan the finite embedded graph image, read
its wrapped theorem color, and use the wildcard outside the image. -/
noncomputable def colorAPPrimeSourceTable (P : DeBruijnColorProblem)
    {mm k : ℕ} [NeZero (mm * k)]
    (wildcard : P.C₁) (T : WrappedDeBruijnVertex (mm * k) → P.C₁)
    (p : Polynomial (ZMod 2)) (H : Type*) [Field H] [DecidableEq H]
    (ι : AdjoinRoot p →+* H) (CA : ColorArithmetization P H) :
    (Fin (mm + 1) → H) → H :=
  let e : ExtendedDeBruijnVertex (mm * k) → (Fin (mm + 1) → H) :=
    fun v i => ι (homogeneousExtendedEncode p mm k v i)
  fun y => CA.emb₁ <|
    match activeVertexSearch (mm * k) e y with
    | some v => T (v.1, (v.2.val : ZMod (5 * (mm * k))))
    | none => wildcard

/-- **The core of Proposition 23**: an instance `(𝓑_{n'}, T)` of
`de-Bruijn-graph-Color` is turned into an `AP'`-instance on the assignment space `H^{mm+1}` with
constraints on `H^{mm+2}` (the paper's `m = mm + 2`, `m' = mm`).

The hypotheses the paper leaves implicit are explicit:

* `ι : AdjoinRoot p →+* H` is the embedding `GF(2^{n'/mm}) ↪ H` (errata item 1 — a cardinality
  inequality does not produce one);
* `hord` is Proposition 21's unstated primitivity hypothesis `5n' < orderOf α`, needed for
  `|𝒞| = 5n' + 1` (`PCP.HarshaSudan.card_cyclePowers`);
* `CA` is the proved interpolation of the colour sets in `H`;
* `tag` replaces the paper's `t = 1,2,3,4` (errata item 5);
* `wildcard`/`hwildcard` supply a theorem colour satisfied by every proof colour, used at the
  points outside the graph image (errata item 9);
* `hsymmetric` makes `φ` symmetric in its two neighbour colours (errata item 8), and `hfinal`
  says that on the last router layer `φ` ignores them.

The conclusion also records that the total table takes values in the embedded colour set `C₁`.

The construction: `T` becomes the total table that
uses the projectively scaled graph image and the wildcard off it, `ψ := apPrimePsi tag CA`, and
`ρ₁, …, ρ₅, ρ := rhoProj, rhoHomogeneousStep false, rhoHomogeneousStep true, rhoProj, rhoProj,
rhoTag`, whose `mulVec` identities are proved above. -/
theorem exists_apPrime_of_deBruijnColor (P : DeBruijnColorProblem)
    (mm k : ℕ) [NeZero mm] [NeZero k] [NeZero (mm * k)]
    (wildcard : P.C₁) (hwildcard : ∀ a b c, P.varphi wildcard a b c = 0)
    (hsymmetric : ∀ t a b c, P.varphi t a b c = 0 ↔ P.varphi t a c b = 0)
    (T : WrappedDeBruijnVertex (mm * k) → P.C₁)
    (hfinal : ∀ (u : Fin (mm * k) → Bool) (a b c b' c' : P.C₂),
      P.varphi (T (wrappedVertexEquiv (mm * k) (u, lastRouterLayer (mm * k)))) a b c = 0 ↔
        P.varphi (T (wrappedVertexEquiv (mm * k) (u, lastRouterLayer (mm * k)))) a b' c' = 0)
    (p : Polynomial (ZMod 2)) (hmonic : p.Monic) (hirr : Irreducible p)
    (hdeg : p.natDegree = k) (hord : 5 * (mm * k) < orderOf (AdjoinRoot.root p))
    (H : Type*) [Field H] [Fintype H] [DecidableEq H]
    (ι : AdjoinRoot p →+* H)
    (CA : ColorArithmetization P H)
    (tag : Fin 4 → H) (htag : Function.Injective tag) :
    (∀ y, colorAPPrimeSourceTable P wildcard T p H ι CA y ∈ Set.range CA.emb₁) ∧
      ((colorAPPrimeInstance (colorAPPrimeSourceTable P wildcard T p H ι CA) tag CA
        (ι (AdjoinRoot.root p)) (5 * (mm * k))).Accepts ↔ P.Accepts T) := by
  -- The paper leaves two steps of its proof implicit (errata items 8 and 9):
  --
  -- (a) *Points outside the graph.* Definition 22 imposes `ψ(⋯) = 0` at **every** `x ∈ H^{mm+2}`,
  --     hence the colouring constraint at every `(x̄, y) ∈ H^{mm+1}`, while Proposition 21's
  --     embedding only covers `H^{mm} × 𝒞` with `|𝒞| = 5n' + 1`. The remaining layers are not
  --     closed under `ϱ_1, ϱ_2` (`α^{-1} ∉ 𝒞` steps into `𝒞`), and the `φ₃`/`φ₄` branches still
  --     force a colour there. The table takes the wildcard theorem colour exactly off the
  --     injective homogeneous graph image, so those constraints hold by `hwildcard`.
  -- (b) *Edge labelling.* `ρ₂ = ϱ₁`, `ρ₃ = ϱ₂` need the *labelled* isomorphism, but Claim 19
  --     (`PCP.HarshaSudan.galoisPhi_deBruijnSucc`) only gives the two out-neighbours up to a swap
  --     bit `κ(x)`, a trace form of degree `2^{n'/mm - 1}` with no constant-degree
  --     arithmetization. The arithmetized constraint is the one for the unordered pair, which
  --     is equivalent to the labelled one by `hsymmetric`.
  classical
  have hmmPos : 0 < mm := Nat.pos_of_ne_zero (NeZero.ne mm)
  have hk : p.natDegree = k := hdeg
  let : Fact (Irreducible p) := ⟨hirr⟩
  let α := AdjoinRoot.root p
  let αH := ι α
  let e : ExtendedDeBruijnVertex (mm * k) → (Fin (mm + 1) → H) :=
    fun v i => ι (homogeneousExtendedEncode p mm k v i)
  have he : Function.Injective e := by
    intro v w hvw
    apply homogeneousExtendedEncode_injective p hirr hk hord
    funext i
    exact ι.injective (congrFun hvw i)
  let wrap : ExtendedDeBruijnVertex (mm * k) → WrappedDeBruijnVertex (mm * k) :=
    fun v => (v.1, (v.2.val : ZMod (5 * (mm * k))))
  let lift : WrappedDeBruijnVertex (mm * k) → ExtendedDeBruijnVertex (mm * k) :=
    fun v => (v.1, ⟨v.2.val, by have := ZMod.val_lt v.2; omega⟩)
  have hfinEquiv : ∀ {N : ℕ} [NeZero N] (i : Fin N),
      (ZMod.finEquiv N) i = (i.val : ZMod N) := by
    intro N hN i
    cases N with
    | zero => exact Fin.elim0 i
    | succ N =>
      apply Fin.ext
      change i.val = i.val % (N + 1)
      exact (Nat.mod_eq_of_lt i.isLt).symm
  have hwrapLift : ∀ v, wrap (lift v) = v := by
    intro v
    apply Prod.ext
    · rfl
    · exact ZMod.natCast_zmod_val v.2
  have hliftWrap : ∀ (v : ExtendedDeBruijnVertex (mm * k)),
      (v.2 : ℕ) < 5 * (mm * k) → lift (wrap v) = v := by
    intro v hv
    apply Prod.ext
    · rfl
    · apply Fin.ext
      simp [lift, wrap, ZMod.val_natCast_of_lt hv]
  have hwrapSucc : ∀ (v : ExtendedDeBruijnVertex (mm * k))
      (hv : (v.2 : ℕ) < 5 * (mm * k)), ∀ b : Bool,
      wrap (deBruijnSucc v.1 b, ⟨(v.2 : ℕ) + 1, by omega⟩) =
        wrappedDeBruijnSucc (wrap v) b := by
    intro v hv b
    apply Prod.ext
    · rfl
    · simp [wrap, wrappedDeBruijnSucc]
  have hmapSucc : ∀ (row : Fin (mm + 1) → AdjoinRoot p) (b : Bool),
      (fun i => ι (homogeneousBlockSucc α row b i)) =
        homogeneousBlockSucc αH (fun i => ι (row i)) b := by
    intro row b
    funext i
    induction i using Fin.lastCases with
    | last => simp [homogeneousBlockSucc, αH, α]
    | cast j =>
        by_cases hj : j.val + 1 = mm
        · cases b <;> simp [homogeneousBlockSucc, hj, αH, α]
        · simp [homogeneousBlockSucc, hj, αH, α]
  have hpair : ∀ (v : ExtendedDeBruijnVertex (mm * k))
      (hv : (v.2 : ℕ) < 5 * (mm * k)),
      ({e (deBruijnSucc v.1 false, ⟨(v.2 : ℕ) + 1, by omega⟩),
          e (deBruijnSucc v.1 true, ⟨(v.2 : ℕ) + 1, by omega⟩)} :
          Set (Fin (mm + 1) → H)) =
        {homogeneousBlockSucc αH (e v) false,
          homogeneousBlockSucc αH (e v) true} := by
    intro v hv
    have hbase := homogeneousExtendedEncode_succ p hmonic hk v hv
    have himage := congrArg
      (Set.image (fun row : Fin (mm + 1) → AdjoinRoot p => fun i => ι (row i))) hbase
    simp only [Set.image_pair] at himage
    rw [hmapSucc (homogeneousExtendedEncode p mm k v) false,
      hmapSucc (homogeneousExtendedEncode p mm k v) true] at himage
    simpa only [e] using himage
  let active : (Fin (mm + 1) → H) → Prop := fun y =>
    ∃ v : ExtendedDeBruijnVertex (mm * k), (v.2 : ℕ) < 5 * (mm * k) ∧ e v = y
  let TC : (Fin (mm + 1) → H) → P.C₁ := fun y =>
    match activeVertexSearch (mm * k) e y with
    | some v => T (wrap v)
    | none => wildcard
  let TH : (Fin (mm + 1) → H) → H := fun y => CA.emb₁ (TC y)
  have hTH : TH = colorAPPrimeSourceTable P wildcard T p H ι CA := rfl
  have hTC (v : ExtendedDeBruijnVertex (mm * k)) (hv : (v.2 : ℕ) < 5 * (mm * k)) :
      TC (e v) = T (wrap v) := by
    simp only [TC, activeVertexSearch_eq_some (mm * k) e he v hv]
  have hTCoff (y : Fin (mm + 1) → H) (hy : ¬ active y) : TC y = wildcard := by
    have hnone : activeVertexSearch (mm * k) e y = none :=
      (activeVertexSearch_eq_none (mm * k) e y).mpr hy
    simp only [TC, hnone]
  rw [← hTH]
  constructor
  · intro y
    exact ⟨TC y, rfl⟩
  constructor
  · rintro ⟨AH, hAH⟩
    have hmem (y : Fin (mm + 1) → H) : AH y ∈ Set.range CA.emb₂ := by
      let x : Fin (mm + 2) → H := Fin.snoc y (tag 2)
      let av := (colorAPPrimeInstance TH tag CA αH (5 * (mm * k))).args AH x
      have hr0 : (rhoProj H mm).mulVec x = y := by
        rw [rhoProj_mulVec]
        funext i
        simp [x]
      have hav1 : av 1 = AH y := by
        simp [av, APPrimeInstance.args, colorAPPrimeInstance, hr0]
      have hav6 : av 6 = tag 2 := by
        change (colorAPPrimeInstance TH tag CA αH (5 * (mm * k))).rhoEval x = tag 2
        rw [APPrimeInstance.rhoEval, colorAPPrimeInstance_rhoLast, rhoTag_dotProduct]
        simp [x]
      have hzero : eval av (apPrimePsi tag CA) = 0 := hAH x
      have hbranch : apPrimeBranch CA av 2 = 0 := by
        rw [← eval_apPrimePsi_tag tag htag CA av 2 hav6]
        exact hzero
      have hφ₃ : eval ![AH y] CA.φ₃ = 0 := by
        change eval ![av 1] CA.φ₃ = 0 at hbranch
        simpa only [hav1] using hbranch
      exact (CA.φ₃_spec _).1 hφ₃
    let AC : (Fin (mm + 1) → H) → P.C₂ := fun y => Classical.choose (hmem y)
    have hACval (y : Fin (mm + 1) → H) : CA.emb₂ (AC y) = AH y := by
      exact Classical.choose_spec (hmem y)
    let A : WrappedDeBruijnVertex (mm * k) → P.C₂ := fun w => AC (e (lift w))
    refine ⟨A, ?_⟩
    intro w
    let v := lift w
    have hv : (v.2 : ℕ) < 5 * (mm * k) := by
      simpa [v, lift] using ZMod.val_lt w.2
    have hwv : wrap v = w := by simpa [v] using hwrapLift w
    let s₀ := homogeneousBlockSucc αH (e v) false
    let s₁ := homogeneousBlockSucc αH (e v) true
    let x : Fin (mm + 2) → H := Fin.snoc (e v) (tag 0)
    let av := (colorAPPrimeInstance TH tag CA αH (5 * (mm * k))).args AH x
    have hr0 : (rhoProj H mm).mulVec x = e v := by
      rw [rhoProj_mulVec]
      funext i
      simp [x]
    have hrFalse : (rhoHomogeneousStep αH mm false).mulVec x = s₀ := by
      simpa [s₀, x] using rhoHomogeneousStep_mulVec αH false x
    have hrTrue : (rhoHomogeneousStep αH mm true).mulVec x = s₁ := by
      simpa [s₁, x] using rhoHomogeneousStep_mulVec αH true x
    have hav0 : av 0 = TH (e v) := by
      simp [av, APPrimeInstance.args, colorAPPrimeInstance, hr0]
    have hav1 : av 1 = AH (e v) := by
      simp [av, APPrimeInstance.args, colorAPPrimeInstance, hr0]
    have hav2 : av 2 = AH s₀ := by
      change AH (((colorAPPrimeInstance TH tag CA αH (5 * (mm * k))).rho 1).mulVec x) = _
      rw [colorAPPrimeInstance_rho_one, hrFalse]
    have hav3 : av 3 = AH s₁ := by
      change AH (((colorAPPrimeInstance TH tag CA αH (5 * (mm * k))).rho 2).mulVec x) = _
      rw [colorAPPrimeInstance_rho_two, hrTrue]
    have hav6 : av 6 = tag 0 := by
      change (colorAPPrimeInstance TH tag CA αH (5 * (mm * k))).rhoEval x = tag 0
      rw [APPrimeInstance.rhoEval, colorAPPrimeInstance_rhoLast, rhoTag_dotProduct]
      simp [x]
    have hzero : eval av (apPrimePsi tag CA) = 0 := hAH x
    have hbranch : apPrimeBranch CA av 0 = 0 := by
      rw [← eval_apPrimePsi_tag tag htag CA av 0 hav6]
      exact hzero
    have hφ₁ : eval ![TH (e v), AH (e v), AH s₀, AH s₁] CA.φ₁ = 0 := by
      change eval ![av 0, av 1, av 2, av 3] CA.φ₁ = 0 at hbranch
      simpa only [hav0, hav1, hav2, hav3] using hbranch
    change eval ![CA.emb₁ (TC (e v)), AH (e v), AH s₀, AH s₁] CA.φ₁ = 0 at hφ₁
    rw [hTC v hv, hwv, ← hACval (e v), ← hACval s₀, ← hACval s₁,
      CA.φ₁_spec] at hφ₁
    have hlocal : P.varphi (T w) (AC (e v)) (AC s₀) (AC s₁) = 0 := by
      by_contra hne
      simp [hne] at hφ₁
    have hself : AC (e v) = A w := by
      simp [A, v]
    by_cases hvLast : (v.2 : ℕ) + 1 = 5 * (mm * k)
    · have hwrapLast : w = wrappedVertexEquiv (mm * k)
          (reverseWord v.1, lastRouterLayer (mm * k)) := by
        rw [← hwv]
        apply Prod.ext
        · dsimp [wrap, wrappedVertexEquiv]
          exact (reverseWord_reverseWord v.1).symm
        · dsimp [wrap, wrappedVertexEquiv]
          rw [hfinEquiv]
          exact congrArg (fun q : ℕ => (q : ZMod (5 * (mm * k)))) (by
            change (v.2 : ℕ) = 5 * (mm * k) - 1
            omega)
      have hf := hfinal (reverseWord v.1) (A w) (AC s₀) (AC s₁)
        (A (varrho₁ w)) (A (varrho₂ w))
      rw [← hwrapLast] at hf
      exact hf.mp (by simpa only [hself] using hlocal)
    · have hvNext : (v.2 : ℕ) + 1 < 5 * (mm * k) := by omega
      let vf : ExtendedDeBruijnVertex (mm * k) :=
        (deBruijnSucc v.1 false, ⟨(v.2 : ℕ) + 1, by omega⟩)
      let vt : ExtendedDeBruijnVertex (mm * k) :=
        (deBruijnSucc v.1 true, ⟨(v.2 : ℕ) + 1, by omega⟩)
      have hp : (e vf = s₀ ∧ e vt = s₁) ∨ (e vf = s₁ ∧ e vt = s₀) := by
        exact Set.pair_eq_pair_iff.mp (by simpa [vf, vt, s₀, s₁] using hpair v hv)
      have hwf : wrap vf = varrho₁ w := by
        rw [← hwv]
        simpa [vf, varrho₁] using hwrapSucc v hv false
      have hwt : wrap vt = varrho₂ w := by
        rw [← hwv]
        simpa [vt, varrho₂] using hwrapSucc v hv true
      have hlvf : lift (varrho₁ w) = vf := by
        rw [← hwf]
        exact hliftWrap vf (by simpa [vf] using hvNext)
      have hlvt : lift (varrho₂ w) = vt := by
        rw [← hwt]
        exact hliftWrap vt (by simpa [vt] using hvNext)
      rcases hp with hp | hp
      · simpa only [hself, A, hlvf, hlvt, hp.1, hp.2] using hlocal
      · have hswapped := (hsymmetric (T w) (AC (e v)) (AC s₀) (AC s₁)).mp hlocal
        simpa only [hself, A, hlvf, hlvt, hp.1, hp.2] using hswapped
  · rintro ⟨A, hA⟩
    let base : WrappedDeBruijnVertex (mm * k) := (fun _ => false, 0)
    let AC : (Fin (mm + 1) → H) → P.C₂ := fun y =>
      if h : ∃ v : ExtendedDeBruijnVertex (mm * k), e v = y then
        A (wrap (Classical.choose h))
      else A base
    let AH : (Fin (mm + 1) → H) → H := fun y => CA.emb₂ (AC y)
    have hAC (v : ExtendedDeBruijnVertex (mm * k)) : AC (e v) = A (wrap v) := by
      have hex : ∃ w : ExtendedDeBruijnVertex (mm * k), e w = e v := ⟨v, rfl⟩
      simp only [AC, dite_eq_left hex]
      rw [he (Classical.choose_spec hex)]
    refine ⟨AH, ?_⟩
    intro x
    let y : Fin (mm + 1) → H := fun i => x i.castSucc
    let s₀ := homogeneousBlockSucc αH y false
    let s₁ := homogeneousBlockSucc αH y true
    let av := (colorAPPrimeInstance TH tag CA αH (5 * (mm * k))).args AH x
    have hr0 : (rhoProj H mm).mulVec x = y := rhoProj_mulVec x
    have hrFalse : (rhoHomogeneousStep αH mm false).mulVec x = s₀ := by
      simpa [s₀, y] using rhoHomogeneousStep_mulVec αH false x
    have hrTrue : (rhoHomogeneousStep αH mm true).mulVec x = s₁ := by
      simpa [s₁, y] using rhoHomogeneousStep_mulVec αH true x
    have hav0 : av 0 = TH y := by
      simp [av, APPrimeInstance.args, colorAPPrimeInstance, hr0]
    have hav1 : av 1 = AH y := by
      simp [av, APPrimeInstance.args, colorAPPrimeInstance, hr0]
    have hav2 : av 2 = AH s₀ := by
      change AH (((colorAPPrimeInstance TH tag CA αH (5 * (mm * k))).rho 1).mulVec x) = _
      rw [colorAPPrimeInstance_rho_one, hrFalse]
    have hav3 : av 3 = AH s₁ := by
      change AH (((colorAPPrimeInstance TH tag CA αH (5 * (mm * k))).rho 2).mulVec x) = _
      rw [colorAPPrimeInstance_rho_two, hrTrue]
    have hav4 : av 4 = AH y := by
      change AH (((colorAPPrimeInstance TH tag CA αH (5 * (mm * k))).rho 3).mulVec x) = _
      rw [colorAPPrimeInstance_rho_three, hr0]
    have hav5 : av 5 = AH y := by
      change AH (((colorAPPrimeInstance TH tag CA αH (5 * (mm * k))).rho 4).mulVec x) = _
      rw [colorAPPrimeInstance_rho_four, hr0]
    apply eval_apPrimePsi_eq_zero tag CA av
    intro j
    fin_cases j
    · have hlocal : P.varphi (TC y) (AC y) (AC s₀) (AC s₁) = 0 := by
        by_cases hy : active y
        · obtain ⟨v, hv, hev⟩ := hy
          have hself : TC y = T (wrap v) := by rw [← hev, hTC v hv]
          have hcolor : AC y = A (wrap v) := by rw [← hev, hAC v]
          rw [hself, hcolor]
          by_cases hvLast : (v.2 : ℕ) + 1 = 5 * (mm * k)
          · have hwrapLast : wrap v = wrappedVertexEquiv (mm * k)
                (reverseWord v.1, lastRouterLayer (mm * k)) := by
              apply Prod.ext
              · dsimp [wrap, wrappedVertexEquiv]
                exact (reverseWord_reverseWord v.1).symm
              · dsimp [wrap, wrappedVertexEquiv]
                rw [hfinEquiv]
                exact congrArg (fun q : ℕ => (q : ZMod (5 * (mm * k)))) (by
                  change (v.2 : ℕ) = 5 * (mm * k) - 1
                  omega)
            have hf := hfinal (reverseWord v.1) (A (wrap v))
              (A (varrho₁ (wrap v))) (A (varrho₂ (wrap v))) (AC s₀) (AC s₁)
            rw [← hwrapLast] at hf
            exact hf.mp (hA (wrap v))
          · have hvNext : (v.2 : ℕ) + 1 < 5 * (mm * k) := by omega
            let vf : ExtendedDeBruijnVertex (mm * k) :=
              (deBruijnSucc v.1 false, ⟨(v.2 : ℕ) + 1, by omega⟩)
            let vt : ExtendedDeBruijnVertex (mm * k) :=
              (deBruijnSucc v.1 true, ⟨(v.2 : ℕ) + 1, by omega⟩)
            have hs0 : s₀ = homogeneousBlockSucc αH (e v) false := by
              simp [s₀, ← hev]
            have hs1 : s₁ = homogeneousBlockSucc αH (e v) true := by
              simp [s₁, ← hev]
            have hp : (e vf = s₀ ∧ e vt = s₁) ∨ (e vf = s₁ ∧ e vt = s₀) := by
              rw [hs0, hs1]
              exact Set.pair_eq_pair_iff.mp (by simpa [vf, vt] using hpair v hv)
            have hwf : wrap vf = varrho₁ (wrap v) := by
              simpa [vf, varrho₁] using hwrapSucc v hv false
            have hwt : wrap vt = varrho₂ (wrap v) := by
              simpa [vt, varrho₂] using hwrapSucc v hv true
            rcases hp with hp | hp
            · rw [← hp.1, ← hp.2, hAC vf, hAC vt, hwf, hwt]
              exact hA (wrap v)
            · rw [← hp.2, ← hp.1, hAC vt, hAC vf, hwt, hwf]
              exact (hsymmetric _ _ _ _).mp (hA (wrap v))
        · rw [hTCoff y hy]
          exact hwildcard _ _ _
      simp only [apPrimeBranch, hav0, hav1, hav2, hav3, TH, AH]
      rw [CA.φ₁_spec]
      simp [hlocal]
    · simp only [apPrimeBranch, hav4, hav5]
      exact (CA.φ₂_spec _ _).2 rfl
    · simp only [apPrimeBranch, hav1, AH]
      exact (CA.φ₃_spec _).2 ⟨AC y, rfl⟩
    · simp only [apPrimeBranch, hav0, TH]
      exact (CA.φ₄_spec _).2 ⟨TC y, rfl⟩

end Reduction

end

end
end PCP.HarshaSudan
