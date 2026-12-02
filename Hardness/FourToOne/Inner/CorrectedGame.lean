import Hardness.FourToOne.Inner.Game3
import Hardness.FourToOne.Prelim.SquareForms

/-!
# The corrected 4-to-1 game `G_□` (repair of Definition 6.29 of TR26-179)

TR26-179, "On the Hardness of 4-to-1 Games with Perfect Completeness", asserts that the game of its
Definition 6.29 is at most 4-to-1. That is false (`Hardness/FourToOne/ERRATA.md` E84): a supported
edge can have a 16-element Bob fiber, and `Hardness.FourToOne.Inner.finrank_tensorSquare_gap`
refutes the linear-algebra step of the paper's justification. The paper counts
`dim(U'_c ⊗ U'_c) - dim(U_c ⊗ U_c)` as `1`, whereas adjoining one vector to `U_c` adds
`2 dim U_c + 1` dimensions to the tensor square.

This file defines the corrected game `G_□` and proves that it is at most 4-to-1, by an explicit
two-bit injection rather than by a dimension count. It also proves that the corrected edge relation
is a partial projection from Bob to Alice, that `G_□` has value `1` on 2-colourable hypergraphs,
and that `val(G_□) ≤ val(Game3)`.

## What changes

`G_□` has the same sampling, the same questions, the same Alice alphabet and the same consistency
test as `game3`. The only change is Bob's legal alphabet: for a Bob question `(ℰ', 𝒰', L')` a
linear `g : L' + ⊕𝒰' → 𝔽₂` is legal when, for every block `j`, the bilinear form

  `b_j(u, v) := g(ι_j(u ⊗ v))`   on `U'_j`

is symmetric of rank at most one, equivalently
(`Hardness.FourToOne.isSquareForm_iff_isSymm_and_rank_le_one`) a *square form* `b_j = α_j ⊗ α_j`,
equivalently (`Hardness.FourToOne.isSquareForm_iff_forall`) the matrix test
`b_j(u,v) = b_j(u,u) · b_j(v,v)`.

Three points about the condition:

* The condition is blockwise, not one global rank-one condition on the packet: the honest answer
  of Lemma 6.30 is a sum of blockwise rank-one forms, and is not itself rank one on `⊕𝒰'`.
* It is rank at most one, not exactly one: an honest global colouring functional restricts to
  `0` on any `U'_j` on which the colouring functional vanishes, and `0` is a square form
  (`Hardness.FourToOne.isSquareForm_zero`).
* It is imposed on every block, not only the critical one. Legality is therefore a function of
  Bob's own question alone, so it never asks Bob to identify the critical index. It costs nothing
  in the fiber bound either: off the critical index `U'_j = U_j` and the consistency test already
  pins `g` on `U_j ⊗ U_j`.

## How Bob's alphabet is modelled

There are two presentations:

* `BobLabel x`, the subtype `{g : (L' + ⊕𝒰')^* // IsSquareBob x g}` of the functionals on Bob's
  space. This is the paper's alphabet, and the ≤ 4 fiber bound is stated about it
  (`card_correctedBobFiber_le_four`), as `card_bobFunctionals_eq` in
  `Hardness.FourToOne.Inner.Game3` is stated about the raw functionals.
* In the `Games.Game` presentation `gameSq` the answer type stays the ambient coefficient vector
  `PacketVec V k t` (a `Game` needs a non-dependent `Fintype` answer type, and `BobLabel x`
  depends on `x`), and the square condition is the extra conjunct `BobLegal x a` of the acceptance
  predicate. The two agree by definition: `BobLegal x a` is `IsSquareBob x` applied to the
  restriction of `funOfCoeff a` to Bob's space. Restricting the alphabet and adding the conjunct
  to `accept` have the same effect on the game's value, which is why
  `value_gameSq_le_value_game3` is a one-line monotonicity argument.

## The fiber bound is an injection, not a dimension count

`eq_of_fiberBits_eq` records two bits of an accepted corrected Bob answer,

  `Φ(g) = (g(ι_c(x ⊗ x)), g(z))  ∈  𝔽₂²`,

for witnesses `x`, `z` with `U'_c ⊆ U_c + ⟨x⟩` and `L' ⊆ L + ⟨z⟩`, and proves `Φ` injective on the
accepted answers. The argument does not need `x` independent of `U_c`, `z` independent of `L`, or
the fiber nonempty; the inclusions are stated as `≤` so that a degenerate edge (where an inclusion
is an equality) is covered. The witnesses appear only in the analysis: neither the game `gameSq`
nor the predicate `BobLegal` mentions them.

The mechanism is `Hardness.FourToOne.eq_on_sup_singleton_of_diag`: a square form is determined by
its diagonal on a spanning set, so "agree on `U_c`, and agree at `x ⊗ x`" forces agreement on all
of `U'_c ⊗ U'_c`. That is one bit per codimension-one step, where the raw game paid one dimension
of the tensor square.

## Dependencies

Nothing in this file uses `card_bobFunctionals_eq`, `card_bobFunctionals_le_four` or any other form
of the false at-most-4-to-1 assertion for the raw game. The soundness bound `value_gameSq_le_delta`
is proved in `Hardness.FourToOne.Inner.Strategy.Soundness` from the value comparison of this file,
which does not depend on Lemma 6.31.
-/

-- The question types are the nested `Fin t → …` function spaces of
-- `Hardness.FourToOne.Inner.Game3`.
set_option synthInstance.maxSize 4000

namespace Hardness.FourToOne.Inner

open scoped BigOperators Classical

open Probability Hardness.FourToOne.Outer Probability Hardness.FourToOne.Middle Probability
open Games

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]

/-! ## A functional on a submodule is pinned by a generating family -/

/-- Two linear functionals on a submodule `B` are equal as soon as every element of `B` is the image
of an element of the kernel of their difference.  This is the shape in which every "they agree on a
spanning family, hence everywhere" argument of this file is discharged: it lets the spanning family
be described by *submodule* inequalities in the ambient space rather than by a set inside the
subtype `↥B`. -/
theorem eq_of_le_map_ker {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    {B : Submodule (ZMod 2) W} {g₁ g₂ : ↥B →ₗ[ZMod 2] ZMod 2}
    (h : B ≤ Submodule.map B.subtype (LinearMap.ker (g₁ - g₂))) : g₁ = g₂ := by
  refine sub_eq_zero.1 (LinearMap.ext fun w => ?_)
  obtain ⟨u, hu, huw⟩ := h w.2
  have huw' : u = w := Subtype.ext huw
  rw [← huw']
  simpa using LinearMap.mem_ker.1 hu

/-- The membership test used throughout: an element of `B` on which the two functionals agree lies
in the image of the kernel of their difference. -/
theorem mem_map_ker_of_eq {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    {B : Submodule (ZMod 2) W} {g₁ g₂ : ↥B →ₗ[ZMod 2] ZMod 2} {w : W} (hw : w ∈ B)
    (h : g₁ ⟨w, hw⟩ = g₂ ⟨w, hw⟩) :
    w ∈ Submodule.map B.subtype (LinearMap.ker (g₁ - g₂)) :=
  ⟨⟨w, hw⟩, by simp [LinearMap.mem_ker, h], rfl⟩

/-! ## Bob's corrected legality condition -/

/-- The bilinear map `(u, v) ↦ ι_j(u ⊗ v)` on a subspace `U` of `𝔽₂^{𝒱(H,k)}`, landing in the
ambient packet space.  `ι_j` is the block embedding `block j` of Definition 6.3. -/
def bobBlockTensor {k t : ℕ} (U : Submodule (ZMod 2) (F2Vec (VertexIndex V k))) (j : Fin t) :
    ↥U →ₗ[ZMod 2] ↥U →ₗ[ZMod 2] PacketVec V k t :=
  (tensorMap.compr₂ (block j)).compl₁₂ U.subtype U.subtype

@[simp] theorem bobBlockTensor_apply {k t : ℕ}
    (U : Submodule (ZMod 2) (F2Vec (VertexIndex V k))) (j : Fin t) (u v : ↥U) :
    bobBlockTensor U j u v
      = block j (tensorOf (u : F2Vec (VertexIndex V k)) (v : F2Vec (VertexIndex V k))) := rfl

/-- `ι_j(u ⊗ v)` lies in Bob's space `L' + ⊕𝒰'` whenever `u, v ∈ U'_j`. -/
theorem block_tensorOf_mem_bobSpace {k t : ℕ} (x : BobQ3 V k t) (j : Fin t)
    {u v : F2Vec (VertexIndex V k)} (hu : u ∈ x.2.1 j) (hv : v ∈ x.2.1 j) :
    block j (tensorOf u v) ∈ bobSpace x := by
  refine Submodule.mem_sup_right ?_
  exact le_iSup (fun j => Submodule.map (block j) (tensorSquare (x.2.1 j))) j
    ⟨tensorOf u v, tensorOf_mem_tensorSquare hu hv, rfl⟩

theorem bobBlockTensor_mem_bobSpace {k t : ℕ} (x : BobQ3 V k t) (j : Fin t)
    (u v : ↥(x.2.1 j)) : bobBlockTensor (x.2.1 j) j u v ∈ bobSpace x :=
  block_tensorOf_mem_bobSpace x j u.2 v.2

/-- **The `j`-th blockwise form of a Bob answer.**  For `g` a linear functional on Bob's space
`L' + ⊕𝒰'`, this is the bilinear form `b_j(u, v) = g(ι_j(u ⊗ v))` on `U'_j` whose rank the
corrected Definition 6.29 constrains. -/
def bobForm {k t : ℕ} (x : BobQ3 V k t) (g : ↥(bobSpace x) →ₗ[ZMod 2] ZMod 2) (j : Fin t) :
    LinearMap.BilinForm (ZMod 2) ↥(x.2.1 j) :=
  bilinOfSubFun (bobBlockTensor (x.2.1 j) j) (bobBlockTensor_mem_bobSpace x j) g

@[simp] theorem bobForm_apply {k t : ℕ} (x : BobQ3 V k t)
    (g : ↥(bobSpace x) →ₗ[ZMod 2] ZMod 2) (j : Fin t) (u v : ↥(x.2.1 j)) :
    bobForm x g j u v
      = g ⟨block j (tensorOf (u : F2Vec (VertexIndex V k)) (v : F2Vec (VertexIndex V k))),
          block_tensorOf_mem_bobSpace x j u.2 v.2⟩ := rfl

/-- **Bob's corrected legality condition (the repair of Definition 6.29).**  A functional `g` on
Bob's space `L' + ⊕𝒰'` is legal when, for *every* block `j`, the form `b_j(u,v) = g(ι_j(u ⊗ v))` on
`U'_j` is a square form `α_j ⊗ α_j` — equivalently symmetric of rank at most one
(`Hardness.FourToOne.isSquareForm_iff_isSymm_and_rank_le_one`).

The condition reads only Bob's own question, so it does not require Bob to know the critical
index. -/
def IsSquareBob {k t : ℕ} (x : BobQ3 V k t) (g : ↥(bobSpace x) →ₗ[ZMod 2] ZMod 2) : Prop :=
  ∀ j : Fin t, IsSquareForm (bobForm x g j)

/-- **Bob's corrected alphabet**, as a subtype of the functionals on `L' + ⊕𝒰'` carved out by
`IsSquareBob`.  This is the paper's alphabet for `G_□`; the `Games.Game` presentation
below keeps ambient coefficient vectors as the answer type (a `Game` needs a non-dependent `Fintype`
answer type) and carries the same condition in its acceptance predicate. -/
def BobLabel {k t : ℕ} (x : BobQ3 V k t) : Type _ :=
  {g : ↥(bobSpace x) →ₗ[ZMod 2] ZMod 2 // IsSquareBob x g}

/-- Bob's corrected legality, read on the ambient coefficient vector `a` that represents his
answer: `IsSquareBob` of the restriction of `funOfCoeff a` to Bob's space. -/
def BobLegal {k t : ℕ} (x : BobQ3 V k t) (a : PacketVec V k t) : Prop :=
  IsSquareBob x ((funOfCoeff a).domRestrict (bobSpace x))

theorem bobForm_domRestrict_apply {k t : ℕ} (x : BobQ3 V k t) (a : PacketVec V k t) (j : Fin t)
    (u v : ↥(x.2.1 j)) :
    bobForm x ((funOfCoeff a).domRestrict (bobSpace x)) j u v
      = funOfCoeff a (block j (tensorOf (u : F2Vec (VertexIndex V k))
          (v : F2Vec (VertexIndex V k)))) := rfl

/-! ## Definition 6.29 corrected: the game `G_□` -/

/-- **The corrected game `G_□`** (the repair of Definition 6.29 of TR26-179).

Identical sampling (`game3Questions`), identical questions, identical Alice alphabet and identical
consistency test to `game3`; the only change is the extra conjunct `BobLegal x a`, which restricts
Bob's legal answers to those whose blockwise forms on `U'_j ⊗ U'_j` are symmetric of rank at most
one.  Because the change only *shrinks* Bob's alphabet, `val(G_□) ≤ val(Game3)`
(`value_gameSq_le_value_game3`), while completeness is unaffected because the honest answer of
Lemma 6.30 is blockwise rank one (`value_gameSq_eq_one_of_twoColorable`). -/
def gameSq (H : Hypergraph3 V) (k ℓ₁ ℓ₂ t s : ℕ) (hℓ₁ : 1 ≤ ℓ₁) (β : NNReal) (hβ : β ≤ 1)
    [NeZero t] [Nonempty (EdgeChoice H k)] :
    Game (BobQ3 V k t) (AliceQ3 H k t) (PacketVec V k t) (PacketVec V k t) where
  q := game3Questions H k ℓ₁ ℓ₂ t s hℓ₁ β hβ
  accept x y a b :=
    BobLegal x a ∧
      SNRSatisfying (packetOf y.1 y.2.1)
          ((funOfCoeff b).domRestrict (packetOf y.1 y.2.1).packetN) ∧
        ∀ z ∈ checkSpace x y, funOfCoeff a z = funOfCoeff b z

@[simp] theorem gameSq_accept (H : Hypergraph3 V) (k ℓ₁ ℓ₂ t s : ℕ) (hℓ₁ : 1 ≤ ℓ₁) (β : NNReal)
    (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)] (x : BobQ3 V k t) (y : AliceQ3 H k t)
    (a b : PacketVec V k t) :
    (gameSq H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).accept x y a b ↔
      BobLegal x a ∧
        SNRSatisfying (packetOf y.1 y.2.1)
            ((funOfCoeff b).domRestrict (packetOf y.1 y.2.1).packetN) ∧
          ∀ z ∈ checkSpace x y, funOfCoeff a z = funOfCoeff b z :=
  Iff.rfl

/-- `G_□` has the same question distribution as `Game3`. -/
theorem gameSq_q (H : Hypergraph3 V) (k ℓ₁ ℓ₂ t s : ℕ) (hℓ₁ : 1 ≤ ℓ₁) (β : NNReal)
    (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)] :
    (gameSq H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).q = (game3 H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).q := rfl

/-- **`G_□` only shrinks Bob's alphabet**: every accepted pair of `G_□` is accepted by the literal
Definition 6.29 game. -/
theorem accept_game3_of_accept_gameSq {H : Hypergraph3 V} {k ℓ₁ ℓ₂ t s : ℕ} {hℓ₁ : 1 ≤ ℓ₁}
    {β : NNReal} {hβ : β ≤ 1} [NeZero t] [Nonempty (EdgeChoice H k)] {x : BobQ3 V k t}
    {y : AliceQ3 H k t} {a b : PacketVec V k t}
    (h : (gameSq H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).accept x y a b) :
    (game3 H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).accept x y a b :=
  h.2

/-! ## (B) The fiber bound, by an explicit two-bit injection

Fix an edge and a legal Alice answer.  Choose witnesses `x` and `z` with `U'_c ⊆ U_c + ⟨x⟩` and
`L' ⊆ L + ⟨z⟩`.  The two recorded bits are `g(ι_c(x ⊗ x))` and `g(z)`; `eq_of_fiberBits_eq` shows
they determine `g`, and `card_correctedBobFiber_le_four` converts that into "at most four accepted
Bob answers".

The witnesses exist for *every* edge (take `x ∈ U'_c`, `z ∈ L'` realising the codimension-one steps
of Definition 6.29; a degenerate step where the inclusion is an equality is covered because the
hypotheses are stated as `≤`, so `x = 0` and `z = 0` then work).  They are used only inside these
proofs; no player ever receives them. -/

/-- The critical-block half of the fiber bound.  Two square forms on `U'_c` agreeing on the diagonal
over `U_c` and at the single extra vector `x` are equal — this is
`Hardness.FourToOne.eq_on_sup_singleton_of_diag`, transported to the subtype `↥U'_c`. -/
theorem bobForm_eq_of_diag {k t : ℕ} {x : BobQ3 V k t} {c : Fin t}
    {Uc : Submodule (ZMod 2) (F2Vec (VertexIndex V k))}
    {xw : F2Vec (VertexIndex V k)} (hxw : xw ∈ x.2.1 c)
    (hUc : x.2.1 c ≤ Uc ⊔ Submodule.span (ZMod 2) {xw})
    {g₁ g₂ : ↥(bobSpace x) →ₗ[ZMod 2] ZMod 2}
    (h₁ : IsSquareForm (bobForm x g₁ c)) (h₂ : IsSquareForm (bobForm x g₂ c))
    (hdiag : ∀ u : ↥(x.2.1 c), (u : F2Vec (VertexIndex V k)) ∈ Uc →
      bobForm x g₁ c u u = bobForm x g₂ c u u)
    (hbit : bobForm x g₁ c ⟨xw, hxw⟩ ⟨xw, hxw⟩ = bobForm x g₂ c ⟨xw, hxw⟩ ⟨xw, hxw⟩) :
    bobForm x g₁ c = bobForm x g₂ c := by
  set xv : ↥(x.2.1 c) := ⟨xw, hxw⟩ with hxv
  have htop : ∀ w : ↥(x.2.1 c),
      w ∈ Submodule.comap (x.2.1 c).subtype Uc ⊔ Submodule.span (ZMod 2) {xv} := by
    intro w
    obtain ⟨a, ha, r, hr, hw⟩ := Submodule.mem_sup.1 (hUc w.2)
    obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.1 hr
    have haU : a ∈ x.2.1 c := by
      have hae : a = (w : F2Vec (VertexIndex V k)) - μ • xw := eq_sub_of_add_eq hw
      rw [hae]
      exact Submodule.sub_mem _ w.2 (Submodule.smul_mem _ _ hxw)
    have hdecomp : w = (⟨a, haU⟩ : ↥(x.2.1 c)) + μ • xv := by
      apply Subtype.ext
      simpa [hxv] using hw.symm
    rw [hdecomp]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ha)
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  have key := eq_on_sup_singleton_of_diag h₁ h₂
    (U := Submodule.comap (x.2.1 c).subtype Uc) (x := xv)
    (fun u hu => hdiag u hu) hbit
  exact LinearMap.ext fun u => LinearMap.ext fun v => key u (htop u) v (htop v)

/-- **The two recorded bits** `Φ(g) = (g(ι_c(x ⊗ x)), g(z))`.  `x` and `z` are the witnesses of the
two codimension-one steps of Definition 6.29; they are internal to the analysis and are not part of
any question or answer. -/
def fiberBits {k t : ℕ} {x : BobQ3 V k t} {c : Fin t} {xw : F2Vec (VertexIndex V k)}
    (hxw : xw ∈ x.2.1 c) {zw : PacketVec V k t} (hzw : zw ∈ x.2.2)
    (g : ↥(bobSpace x) →ₗ[ZMod 2] ZMod 2) : ZMod 2 × ZMod 2 :=
  (g ⟨block c (tensorOf xw xw), block_tensorOf_mem_bobSpace x c hxw hxw⟩,
    g ⟨zw, Submodule.mem_sup_left hzw⟩)

/-- **`Φ` is injective on accepted corrected Bob answers.**

Let `g₁, g₂` be legal corrected Bob answers that agree with the same Alice answer on the comparison
space `S = L + ⊕𝒰` (this is the verifier's consistency test).  If they also agree on the two
recorded bits `g(ι_c(x ⊗ x))` and `g(z)`, they are equal.

The proof uses no dimension count:

* off the critical index `U'_j ⊆ U_j`, so consistency already pins `g` on `U'_j ⊗ U'_j`;
* on the critical index the two blockwise forms are squares `α_i ⊗ α_i`, consistency gives
  `α₁ = α₂` on `U_c` (the diagonal of a square form *is* its root,
  `Hardness.FourToOne.sqRoot_apply`), the first recorded bit gives `α₁(x) = α₂(x)`, and since
  `U'_c ⊆ U_c + ⟨x⟩` the two forms agree on all of `U'_c ⊗ U'_c`
  (`Hardness.FourToOne.eq_on_sup_singleton_of_diag`, via `bobForm_eq_of_diag`);
* on `L'` consistency gives agreement on `L` and the second recorded bit gives agreement at `z`,
  and `L' ⊆ L + ⟨z⟩`.

Nothing assumes `x ∉ U_c`, `z ∉ L`, or that the fiber is nonempty. -/
theorem eq_of_fiberBits_eq {H : Hypergraph3 V} {k t : ℕ} {x : BobQ3 V k t} {y : AliceQ3 H k t}
    {S L : Submodule (ZMod 2) (PacketVec V k t)}
    (hS : S ≤ bobSpace x) (hUS : oplusU y.2.1 ≤ S) (hLS : L ≤ S) {c : Fin t}
    {xw : F2Vec (VertexIndex V k)} (hxw : xw ∈ x.2.1 c)
    (hUc : x.2.1 c ≤ y.2.1 c ⊔ Submodule.span (ZMod 2) {xw})
    (hUj : ∀ j, j ≠ c → x.2.1 j ≤ y.2.1 j)
    {zw : PacketVec V k t} (hzw : zw ∈ x.2.2)
    (hL : x.2.2 ≤ L ⊔ Submodule.span (ZMod 2) {zw})
    {g₁ g₂ : ↥(bobSpace x) →ₗ[ZMod 2] ZMod 2}
    (h₁ : IsSquareBob x g₁) (h₂ : IsSquareBob x g₂)
    (hcons : ∀ z, ∀ hz : z ∈ S, g₁ ⟨z, hS hz⟩ = g₂ ⟨z, hS hz⟩)
    (hbits : fiberBits hxw hzw g₁ = fiberBits hxw hzw g₂) :
    g₁ = g₂ := by
  classical
  -- agreement on `L + ⊕𝒰` transported to blocks of `⊕𝒰`
  have hblockU : ∀ (j : Fin t) (u v : F2Vec (VertexIndex V k)), u ∈ y.2.1 j → v ∈ y.2.1 j →
      ∀ hm : block j (tensorOf u v) ∈ bobSpace x,
        g₁ ⟨block j (tensorOf u v), hm⟩ = g₂ ⟨block j (tensorOf u v), hm⟩ := by
    intro j u v hu hv hm
    have hmem : block j (tensorOf u v) ∈ S :=
      hUS (le_iSup (fun j => Submodule.map (block j)
        (tensorSquare (y.2.1 j))) j ⟨tensorOf u v, tensorOf_mem_tensorSquare hu hv, rfl⟩)
    exact hcons _ hmem
  -- the critical block: the two square forms coincide
  have hcrit : bobForm x g₁ c = bobForm x g₂ c := by
    refine bobForm_eq_of_diag hxw hUc (h₁ c) (h₂ c) (fun u hu => ?_) ?_
    · exact hblockU c _ _ hu hu _
    · exact congrArg Prod.fst hbits
  refine eq_of_le_map_ker ?_
  show x.2.2 ⊔ oplusU x.2.1 ≤ _
  refine sup_le ?_ ?_
  · -- Bob's `L'`: consistency on `L`, plus the second recorded bit at `z`
    intro w hw
    obtain ⟨a, ha, r, hr, hwa⟩ := Submodule.mem_sup.1 (hL hw)
    obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.1 hr
    have haS : a ∈ S := hLS ha
    have hzS : zw ∈ bobSpace x := Submodule.mem_sup_left hzw
    have hwB : w ∈ bobSpace x := Submodule.mem_sup_left hw
    have hdecomp : (⟨w, hwB⟩ : ↥(bobSpace x))
        = ⟨a, hS haS⟩ + μ • ⟨zw, hzS⟩ := by
      apply Subtype.ext
      simpa using hwa.symm
    have hsnd : g₁ ⟨zw, hzS⟩ = g₂ ⟨zw, hzS⟩ := congrArg Prod.snd hbits
    refine mem_map_ker_of_eq hwB ?_
    rw [hdecomp, map_add, map_add, map_smul, map_smul, hcons a haS, hsnd]
  · -- Bob's `⊕𝒰'`, blockwise
    refine iSup_le fun j => ?_
    rw [Submodule.map_le_iff_le_comap, tensorSquare, Submodule.span_le]
    rintro z ⟨u, hu, v, hv, rfl⟩
    have hm : block j (tensorOf u v) ∈ bobSpace x :=
      block_tensorOf_mem_bobSpace x j hu hv
    refine mem_map_ker_of_eq hm ?_
    by_cases hjc : j = c
    · subst hjc
      have := congrArg (fun b : LinearMap.BilinForm (ZMod 2) ↥(x.2.1 j) =>
        b ⟨u, hu⟩ ⟨v, hv⟩) hcrit
      simpa using this
    · exact hblockU j _ _ (hUj j hjc hu) (hUj j hjc hv) hm

/-- **At most four accepted corrected Bob answers.**  For a fixed edge and a fixed Alice answer `b`,
the corrected Bob labels (functionals on `L' + ⊕𝒰'` that are blockwise square forms) agreeing
with `b` on the comparison space `S ⊇ L + ⊕𝒰` number at most four, given witnesses `x`, `z` with
`U'_c ⊆ U_c + ⟨x⟩`, `U'_j ⊆ U_j` for `j ≠ c`, and `L' ⊆ L + ⟨z⟩`.

TR26-179 asserts this property for Definition 6.29, where it is false; here it is proved by the
two-bit injection `fiberBits`. Contrast `card_bobFunctionals_eq` in
`Hardness.FourToOne.Inner.Game3`, which computes the raw fiber exactly and is not bounded by `4`. -/
theorem card_correctedBobFiber_le_four {H : Hypergraph3 V} {k t : ℕ} {x : BobQ3 V k t}
    {y : AliceQ3 H k t} {S L : Submodule (ZMod 2) (PacketVec V k t)}
    (hS : S ≤ bobSpace x) (hUS : oplusU y.2.1 ≤ S) (hLS : L ≤ S) {c : Fin t}
    {xw : F2Vec (VertexIndex V k)} (hxw : xw ∈ x.2.1 c)
    (hUc : x.2.1 c ≤ y.2.1 c ⊔ Submodule.span (ZMod 2) {xw})
    (hUj : ∀ j, j ≠ c → x.2.1 j ≤ y.2.1 j)
    {zw : PacketVec V k t} (hzw : zw ∈ x.2.2)
    (hL : x.2.2 ≤ L ⊔ Submodule.span (ZMod 2) {zw})
    (b : PacketVec V k t) :
    Nat.card {g : ↥(bobSpace x) →ₗ[ZMod 2] ZMod 2 //
        IsSquareBob x g ∧ ∀ z, ∀ hz : z ∈ S, g ⟨z, hS hz⟩ = funOfCoeff b z} ≤ 4 := by
  classical
  have hinj : Function.Injective
      (fun g : {g : ↥(bobSpace x) →ₗ[ZMod 2] ZMod 2 //
          IsSquareBob x g ∧ ∀ z, ∀ hz : z ∈ S, g ⟨z, hS hz⟩ = funOfCoeff b z} =>
        fiberBits hxw hzw g.1) := by
    rintro ⟨g₁, hg₁sq, hg₁c⟩ ⟨g₂, hg₂sq, hg₂c⟩ hEq
    refine Subtype.ext ?_
    refine eq_of_fiberBits_eq hS hUS hLS hxw hUc hUj hzw hL hg₁sq hg₂sq
      (fun z hz => by rw [hg₁c z hz, hg₂c z hz]) hEq
  have hcard : Nat.card (ZMod 2 × ZMod 2) = 4 := by
    rw [Nat.card_eq_fintype_card]
    simp
  calc Nat.card {g : ↥(bobSpace x) →ₗ[ZMod 2] ZMod 2 //
          IsSquareBob x g ∧ ∀ z, ∀ hz : z ∈ S, g ⟨z, hS hz⟩ = funOfCoeff b z}
      ≤ Nat.card (ZMod 2 × ZMod 2) := Nat.card_le_card_of_injective _ hinj
    _ = 4 := hcard

/-! ### Tying the fiber bound to the game

The `≤ 4` bound above is about Bob's *alphabet* — the functionals on `L' + ⊕𝒰'` — because that is
the paper's datum; the `Game` presentation carries the highly redundant ambient representatives.
The two are connected by `bobLabelOf` and `mem_correctedBobFiber_of_accept`: every accepted answer
of `gameSq` denotes a member of the counted fiber. -/

/-- The label denoted by a legal ambient Bob answer: the restriction of `funOfCoeff a` to Bob's
space, together with its square-form certificate. It maps the `gameSq` presentation of Bob's
answers to `BobLabel x`. -/
def bobLabelOf {k t : ℕ} {x : BobQ3 V k t} {a : PacketVec V k t} (h : BobLegal x a) :
    BobLabel x :=
  ⟨(funOfCoeff a).domRestrict (bobSpace x), h⟩

/-- **Every accepted `gameSq` answer lands in the counted fiber.**  Combined with
`card_correctedBobFiber_le_four`: at most four *distinct corrected Bob answers in the sense of
Definition 6.29* are accepted against a given Alice answer, however many ambient coefficient vectors
represent them. -/
theorem mem_correctedBobFiber_of_accept {H : Hypergraph3 V} {k ℓ₁ ℓ₂ t s : ℕ} {hℓ₁ : 1 ≤ ℓ₁}
    {β : NNReal} {hβ : β ≤ 1} [NeZero t] [Nonempty (EdgeChoice H k)] {x : BobQ3 V k t}
    {y : AliceQ3 H k t} (hS : checkSpace x y ≤ bobSpace x) {a b : PacketVec V k t}
    (h : (gameSq H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).accept x y a b) :
    IsSquareBob x ((funOfCoeff a).domRestrict (bobSpace x)) ∧
      ∀ z, ∀ hz : z ∈ checkSpace x y,
        ((funOfCoeff a).domRestrict (bobSpace x)) ⟨z, hS hz⟩ = funOfCoeff b z :=
  ⟨h.1, fun z hz => h.2.2 z hz⟩

/-- `G_□` rejects the zero Alice answer, as `Game3` does (for `0 < k` and `0 < t`). -/
theorem not_accept_zero_gameSq {H : Hypergraph3 V} {k ℓ₁ ℓ₂ t s : ℕ} (hℓ₁ : 1 ≤ ℓ₁) {β : NNReal}
    (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)] (hk : 0 < k) (ht : 0 < t)
    (x : BobQ3 V k t) (y : AliceQ3 H k t) (a : PacketVec V k t) :
    ¬ (gameSq H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).accept x y a 0 := fun h =>
  not_accept_zero hℓ₁ hβ hk ht x y a (accept_game3_of_accept_gameSq h)

/-! ## (C) The projection direction: at most one Alice answer per Bob answer -/

/-- `N₀ = ⊕_j 𝒩(E_j)`, the part of Alice's domain on which Proposition 6.2 pins her answer. -/
def packetN₀ {H : Hypergraph3 V} {k t : ℕ} (y : AliceQ3 H k t) :
    Submodule (ZMod 2) (PacketVec V k t) :=
  ⨆ j, Submodule.map (block j) (N (tripledOf (y.1 j)))

theorem block_mem_packetN₀ {H : Hypergraph3 V} {k t : ℕ} (y : AliceQ3 H k t) (j : Fin t)
    {z : F2Vec (VertexIndex V k × VertexIndex V k)} (hz : z ∈ N (tripledOf (y.1 j))) :
    block j z ∈ packetN₀ y :=
  le_iSup (fun j => Submodule.map (block j) (N (tripledOf (y.1 j)))) j ⟨z, hz, rfl⟩

theorem packetN₀_le_packetN {H : Hypergraph3 V} {k t : ℕ} (y : AliceQ3 H k t) :
    packetN₀ y ≤ (packetOf y.1 y.2.1).packetN := by
  refine iSup_le fun j => ?_
  exact le_trans (Submodule.map_mono le_sup_left)
    (le_iSup (fun j => Submodule.map (block j)
      (N ((packetOf y.1 y.2.1).tripled j) ⊔ tensorSquare ((packetOf y.1 y.2.1).sub j))) j)

theorem tensorSquare_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U U' : Submodule (ZMod 2) (F2Vec ι)} (h : U ≤ U') : tensorSquare U ≤ tensorSquare U' := by
  refine Submodule.span_mono ?_
  rintro z ⟨u, hu, v, hv, rfl⟩
  exact ⟨u, h hu, v, h hv, rfl⟩

/-- `𝒩(ℰ,𝒰) ⊆ ⊕𝒰 + ⊕_j 𝒩(E_j)`: the noise space is the join of the tensor squares with the
per-edge noise.  This is the whole content of the splitting of Alice's domain. -/
theorem packetN_le_oplusU_sup_packetN₀ {H : Hypergraph3 V} {k t : ℕ} (y : AliceQ3 H k t) :
    (packetOf y.1 y.2.1).packetN ≤ oplusU y.2.1 ⊔ packetN₀ y := by
  refine iSup_le fun j => ?_
  rw [Submodule.map_sup]
  refine sup_le ?_ ?_
  · exact le_trans (le_iSup (fun j => Submodule.map (block j)
      (N (tripledOf (y.1 j)))) j) le_sup_right
  · refine le_trans (Submodule.map_mono (tensorSquare_mono inf_le_left)) ?_
    exact le_trans (le_iSup (fun j => Submodule.map (block j)
      (tensorSquare (y.2.1 j))) j) le_sup_left

/-- **Alice's domain splits as `D_A = S + N₀`**, for *any* comparison space `S` between
`L + ⊕𝒰` and `L + 𝒩(ℰ,𝒰)`.  Stated this way it covers both Definition 6.29's own comparison space
and the folded `checkSpace x y`: what the splitting needs is only that `S` contains `L` and `⊕𝒰`
and sits inside Alice's domain. -/
theorem aliceSpace_eq_sup_packetN₀ {H : Hypergraph3 V} {k t : ℕ} (y : AliceQ3 H k t)
    {S L : Submodule (ZMod 2) (PacketVec V k t)}
    (hfold : aliceSpace y = L ⊔ (packetOf y.1 y.2.1).packetN)
    (hLS : L ≤ S) (hUS : oplusU y.2.1 ≤ S) (hSA : S ≤ aliceSpace y) :
    aliceSpace y = S ⊔ packetN₀ y := by
  refine le_antisymm ?_ (sup_le hSA (le_trans (packetN₀_le_packetN y) le_sup_right))
  rw [hfold]
  exact sup_le (le_sup_of_le_left hLS)
    (le_trans (packetN_le_oplusU_sup_packetN₀ y) (sup_le (le_sup_of_le_left hUS) le_sup_right))

/-- **Proposition 6.2, read on the packet.**  An SNR-satisfying functional takes the canonical value
`ν` — the unique SymNAE-satisfying functional of Proposition 6.2 — on every block of `N₀`. -/
theorem eq_symNAEAmbient_of_snrSatisfying {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : TripledPacket ι} {f : P.packetN →ₗ[ZMod 2] ZMod 2} (hf : SNRSatisfying P f)
    (j : Fin P.size) {z : F2Vec (ι × ι)} (hz : z ∈ N (P.tripled j)) :
    f ⟨block j z, TripledPacket.block_N_mem_packetN j hz⟩ = symNAEAmbient (P.tripled j) z := by
  have h := (hf.symNAE j).eq_symNAEFunctional
  exact congrArg (fun φ : N (P.tripled j) →ₗ[ZMod 2] ZMod 2 => φ ⟨z, hz⟩) h

/-- The ambient form of the previous lemma, for an Alice answer carried by a coefficient vector. -/
theorem funOfCoeff_block_eq_symNAEAmbient {H : Hypergraph3 V} {k t : ℕ} {y : AliceQ3 H k t}
    {b : PacketVec V k t}
    (hb : SNRSatisfying (packetOf y.1 y.2.1)
      ((funOfCoeff b).domRestrict (packetOf y.1 y.2.1).packetN))
    (j : Fin t) {z : F2Vec (VertexIndex V k × VertexIndex V k)} (hz : z ∈ N (tripledOf (y.1 j))) :
    funOfCoeff b (block j z) = symNAEAmbient (tripledOf (y.1 j)) z :=
  eq_symNAEAmbient_of_snrSatisfying hb j hz

/-- **Alice's answer is pinned on `N₀` by her own legality.**  Two SNR-satisfying Alice answers
agree on `N₀ = ⊕_j 𝒩(E_j)`, because both restrict to Proposition 6.2's unique SymNAE-satisfying
functional on each block. -/
theorem eq_on_packetN₀_of_snrSatisfying {H : Hypergraph3 V} {k t : ℕ} {y : AliceQ3 H k t}
    {b₁ b₂ : PacketVec V k t}
    (h₁ : SNRSatisfying (packetOf y.1 y.2.1)
      ((funOfCoeff b₁).domRestrict (packetOf y.1 y.2.1).packetN))
    (h₂ : SNRSatisfying (packetOf y.1 y.2.1)
      ((funOfCoeff b₂).domRestrict (packetOf y.1 y.2.1).packetN)) :
    ∀ w ∈ packetN₀ y, funOfCoeff b₁ w = funOfCoeff b₂ w := by
  have hker : packetN₀ y ≤ LinearMap.ker (funOfCoeff b₁ - funOfCoeff b₂) := by
    refine iSup_le fun j => ?_
    rw [Submodule.map_le_iff_le_comap]
    intro z hz
    simp only [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    rw [funOfCoeff_block_eq_symNAEAmbient h₁ j hz, funOfCoeff_block_eq_symNAEAmbient h₂ j hz]
  intro w hw
  have := LinearMap.mem_ker.1 (hker hw)
  simpa [sub_eq_zero] using this

/-- **(C) At most one Alice answer per Bob answer.**  If two Alice answers are both accepted against
the same Bob answer at the same edge, they agree on all of Alice's domain `D_A = L + 𝒩(ℰ,𝒰)`: they
agree on `S = L + ⊕𝒰` by the consistency test, and on `N₀` by Proposition 6.2 (their own legality).

So the corrected edge relation is a *projection* in the Bob → Alice direction: each Bob answer has
at most one compatible Alice label. -/
theorem eq_on_aliceSpace_of_accept {H : Hypergraph3 V} {k ℓ₁ ℓ₂ t s : ℕ} {hℓ₁ : 1 ≤ ℓ₁}
    {β : NNReal} {hβ : β ≤ 1} [NeZero t] [Nonempty (EdgeChoice H k)] {x : BobQ3 V k t}
    {y : AliceQ3 H k t} {a b₁ b₂ : PacketVec V k t}
    {L : Submodule (ZMod 2) (PacketVec V k t)}
    (hfold : aliceSpace y = L ⊔ (packetOf y.1 y.2.1).packetN)
    (hLS : L ≤ checkSpace x y)
    (hU : ∀ j, y.2.1 j ≤ coordSubspace (tripledOf (y.1 j)).carrier)
    (h₁ : (gameSq H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).accept x y a b₁)
    (h₂ : (gameSq H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).accept x y a b₂) :
    ∀ w ∈ aliceSpace y, funOfCoeff b₁ w = funOfCoeff b₂ w := by
  have hN₀ := eq_on_packetN₀_of_snrSatisfying h₁.2.1 h₂.2.1
  have hker : aliceSpace y ≤ LinearMap.ker (funOfCoeff b₁ - funOfCoeff b₂) := by
    rw [aliceSpace_eq_sup_packetN₀ y hfold hLS le_sup_left (checkSpace_le_aliceSpace x y hU)]
    refine sup_le (fun w hw => ?_) (fun w hw => ?_)
    · simp only [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
      rw [← h₁.2.2 w hw, ← h₂.2.2 w hw]
    · simp only [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
      exact hN₀ w hw
  intro w hw
  have := LinearMap.mem_ker.1 (hker hw)
  simpa [sub_eq_zero] using this

/-! ### The existence half: the projection can be partial

`ν` is carried ambiently as `nuAmbient`, the blockwise sum of the functionals of Proposition 6.2.
A corrected Bob answer `g` admits a compatible Alice answer exactly when `g` agrees with `ν` on
`S ∩ N₀`; when it does, the unique compatible answer is `f(s + n) = g(s) + ν(n)`.  Neither the
rank-one restriction nor the `≤ 4` fiber bound makes the relation total: `exists_accept_alice_iff`
is an `iff`, and its right-hand side is a nontrivial condition on `g`. -/

-- `blockProj` and its two equations are in `Hardness.FourToOne.Inner.Game3`.

/-- Proposition 6.2's functional `ν` on `N₀ = ⊕_j 𝒩(E_j)`, carried as an ambient functional: the
blockwise sum of the rank-one SymNAE-satisfying functionals. -/
def nuAmbient {H : Hypergraph3 V} {k t : ℕ} (y : AliceQ3 H k t) :
    PacketVec V k t →ₗ[ZMod 2] ZMod 2 :=
  ∑ j : Fin t, (symNAEAmbient (tripledOf (y.1 j))).comp (blockProj j)

theorem nuAmbient_block {H : Hypergraph3 V} {k t : ℕ} (y : AliceQ3 H k t) (j : Fin t)
    (X : F2Vec (VertexIndex V k × VertexIndex V k)) :
    nuAmbient y (block j X) = symNAEAmbient (tripledOf (y.1 j)) X := by
  rw [nuAmbient, LinearMap.sum_apply, Finset.sum_eq_single j]
  · simp [blockProj_block]
  · intro j' _ hj'
    simp [blockProj_block, hj']
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- Every ambient functional on the packet space is `funOfCoeff` of a coefficient vector. -/
theorem exists_funOfCoeff_eq {k t : ℕ} (φ : PacketVec V k t →ₗ[ZMod 2] ZMod 2) :
    ∃ b : PacketVec V k t, funOfCoeff b = φ :=
  ⟨coeffVec φ, funOfCoeff_coeffVec φ⟩

/-- **The existence characterization.**  A corrected Bob answer admits a compatible Alice answer
exactly when it agrees with Proposition 6.2's functional `ν` on `S ∩ N₀`.  The forward direction is
Alice's legality; the backward direction glues `g` on `S` to `ν` on `N₀` — the unique compatible
answer is `f(s + n) = g(s) + ν(n)` — and the glued functional is SNR-satisfying precisely because
`g`'s blockwise forms are squares, hence of rank at most one on `U_j ⊆ U'_j`.

The `iff` is what makes the edge relation a **partial** projection: its right-hand side is a real
condition, and neither Bob's rank-one restriction nor the `≤ 4` fiber bound implies it. -/
theorem exists_accept_alice_iff {H : Hypergraph3 V} {k ℓ₁ ℓ₂ t s : ℕ} {hℓ₁ : 1 ≤ ℓ₁}
    {β : NNReal} {hβ : β ≤ 1} [NeZero t] [Nonempty (EdgeChoice H k)] {x : BobQ3 V k t}
    {y : AliceQ3 H k t} {a : PacketVec V k t} (hsq : BobLegal x a)
    (hUle : ∀ j, y.2.1 j ≤ x.2.1 j) :
    (∃ b, (gameSq H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).accept x y a b)
      ↔ ∀ w ∈ checkSpace x y ⊓ packetN₀ y, funOfCoeff a w = nuAmbient y w := by
  constructor
  · rintro ⟨b, -, hsnr, hcons⟩ w hw
    have hwS : w ∈ checkSpace x y := hw.1
    have hwN : w ∈ packetN₀ y := hw.2
    rw [hcons w hwS]
    -- `funOfCoeff b` and `nuAmbient y` agree on `N₀`
    have hker : packetN₀ y ≤ LinearMap.ker (funOfCoeff b - nuAmbient y) := by
      refine iSup_le fun j => ?_
      rw [Submodule.map_le_iff_le_comap]
      intro z hz
      simp only [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
      rw [funOfCoeff_block_eq_symNAEAmbient hsnr j hz, nuAmbient_block]
    have := LinearMap.mem_ker.1 (hker hwN)
    simpa [sub_eq_zero] using this
  · intro hagree
    -- glue `funOfCoeff a` on `S` to `ν` on `N₀`
    set fS : PacketVec V k t →ₗ.[ZMod 2] ZMod 2 :=
      ⟨checkSpace x y, (funOfCoeff a).domRestrict (checkSpace x y)⟩ with hfS
    set fN : PacketVec V k t →ₗ.[ZMod 2] ZMod 2 :=
      ⟨packetN₀ y, (nuAmbient y).domRestrict (packetN₀ y)⟩ with hfN
    have hglue : ∀ (u : fS.domain) (v : fN.domain),
        (u : PacketVec V k t) = v → fS u = fN v := by
      rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
      simp only at huv
      subst huv
      exact hagree u ⟨hu, hv⟩
    set F := fS.sup fN hglue with hF
    have hdom : F.domain = checkSpace x y ⊔ packetN₀ y := LinearPMap.domain_sup _ _ _
    obtain ⟨φ, hφ⟩ : ∃ φ : PacketVec V k t →ₗ[ZMod 2] ZMod 2,
        φ.comp F.domain.subtype = F.toFun :=
      LinearMap.dualMap_surjective_of_injective (Submodule.subtype_injective _) F.toFun
    obtain ⟨b, hb⟩ := exists_funOfCoeff_eq φ
    have hFvalS : ∀ w, ∀ hw : w ∈ checkSpace x y,
        φ w = funOfCoeff a w := by
      intro w hw
      have hle := LinearPMap.left_le_sup fS fN hglue
      have := hle.2 (x := ⟨w, hw⟩) (y := ⟨w, hle.1 hw⟩) rfl
      have hval : φ w = F ⟨w, hle.1 hw⟩ := congrArg (fun ψ => ψ ⟨w, hle.1 hw⟩) hφ
      rw [hval, ← this]
      rfl
    have hFvalN : ∀ w, ∀ hw : w ∈ packetN₀ y, φ w = nuAmbient y w := by
      intro w hw
      have hle := LinearPMap.right_le_sup fS fN hglue
      have := hle.2 (x := ⟨w, hw⟩) (y := ⟨w, hle.1 hw⟩) rfl
      have hval : φ w = F ⟨w, hle.1 hw⟩ := congrArg (fun ψ => ψ ⟨w, hle.1 hw⟩) hφ
      rw [hval, ← this]
      rfl
    refine ⟨b, hsq, ?_, ?_⟩
    · constructor
      · intro j
        constructor
        · intro i
          show funOfCoeff b (block j (naeTensor (tripledOf (y.1 j)) i)) = 1
          rw [hb, hFvalN _ (block_mem_packetN₀ y j (naeTensor_mem_N _ i)), nuAmbient_block]
          exact (symNAESatisfying_symNAEFunctional (tripledOf (y.1 j))).nae i
        · intro u v hu hv
          show funOfCoeff b (block j (symTensor u v)) = 0
          rw [hb, hFvalN _ (block_mem_packetN₀ y j (symTensor_mem_N hu hv)), nuAmbient_block]
          exact (symNAESatisfying_symNAEFunctional (tripledOf (y.1 j))).symZero u v hu hv
      · intro j
        -- on `U_j ⊗ U_j ⊆ S` the answer equals `a`, whose blockwise form is a square
        obtain ⟨α, hα⟩ := hsq j
        have hsubU : (packetOf y.1 y.2.1).sub j ≤ y.2.1 j := inf_le_left
        have hle : (packetOf y.1 y.2.1).sub j ≤ x.2.1 j := le_trans hsubU (hUle j)
        have hsubmem : ∀ u : ↥((packetOf y.1 y.2.1).sub j), (u : F2Vec (VertexIndex V k))
            ∈ x.2.1 j := fun u => hle u.2
        have hform : (packetOf y.1 y.2.1).restrictSub
            ((funOfCoeff b).domRestrict (packetOf y.1 y.2.1).packetN) j
              = squareForm (α.comp (Submodule.inclusion hle)) := by
          refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
          have hmemS : block j (tensorOf (u : F2Vec (VertexIndex V k))
              (v : F2Vec (VertexIndex V k))) ∈ checkSpace x y :=
            Submodule.mem_sup_left (le_iSup (fun j => Submodule.map (block j)
              (tensorSquare (y.2.1 j))) j
              ⟨_, tensorOf_mem_tensorSquare (hsubU u.2) (hsubU v.2), rfl⟩)
          show funOfCoeff b (block j (tensorOf (u : F2Vec (VertexIndex V k))
            (v : F2Vec (VertexIndex V k)))) = _
          rw [hb, hFvalS _ hmemS]
          exact congrArg (fun bl : LinearMap.BilinForm (ZMod 2) ↥(x.2.1 j) =>
            bl ⟨(u : F2Vec (VertexIndex V k)), hsubmem u⟩
              ⟨(v : F2Vec (VertexIndex V k)), hsubmem v⟩) hα
        rw [subBilinRank, hform]
        exact finrank_range_squareForm_le_one _
    · intro z hz
      rw [hb, hFvalS z hz]

/-! ### The conclusion of (C)

The corrected edge relation is a partial projection from Bob to Alice with fibers of size at most
four: at most one Alice answer is compatible with a given Bob answer, and at most four Bob answers
are compatible with a given Alice answer. It may be partial: neither the rank-one restriction on
Bob nor the `≤ 4` bound makes some Alice answer exist for every Bob answer, since the condition in
`exists_accept_alice_iff` is a nontrivial condition on `g`. -/

/-- **The edge relation of `G_□` is a partial projection with fibers of size at most four.**  Given
witnesses `x ∈ U'_c` and `z ∈ L'` with `U'_c ⊆ U_c + ⟨x⟩`, `U'_j ⊆ U_j` for `j ≠ c`, and
`L' ⊆ L + ⟨z⟩`: two Alice answers accepted against the same Bob answer agree on Alice's domain,
and for every Alice answer `b` at most four corrected Bob labels agree with `b` on
`checkSpace x y`. -/
theorem partialProjection_fibers_le_four {H : Hypergraph3 V} {k ℓ₁ ℓ₂ t s : ℕ} {hℓ₁ : 1 ≤ ℓ₁}
    {β : NNReal} {hβ : β ≤ 1} [NeZero t] [Nonempty (EdgeChoice H k)] {x : BobQ3 V k t}
    {y : AliceQ3 H k t} {L : Submodule (ZMod 2) (PacketVec V k t)}
    (hS : checkSpace x y ≤ bobSpace x)
    (hfold : aliceSpace y = L ⊔ (packetOf y.1 y.2.1).packetN)
    (hLS : L ≤ checkSpace x y)
    (hU : ∀ j, y.2.1 j ≤ coordSubspace (tripledOf (y.1 j)).carrier) {c : Fin t}
    {xw : F2Vec (VertexIndex V k)} (hxw : xw ∈ x.2.1 c)
    (hUc : x.2.1 c ≤ y.2.1 c ⊔ Submodule.span (ZMod 2) {xw})
    (hUj : ∀ j, j ≠ c → x.2.1 j ≤ y.2.1 j)
    {zw : PacketVec V k t} (hzw : zw ∈ x.2.2)
    (hL : x.2.2 ≤ L ⊔ Submodule.span (ZMod 2) {zw}) :
    (∀ (a b₁ b₂ : PacketVec V k t),
        (gameSq H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).accept x y a b₁ →
        (gameSq H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).accept x y a b₂ →
        ∀ w ∈ aliceSpace y, funOfCoeff b₁ w = funOfCoeff b₂ w)
      ∧ ∀ b : PacketVec V k t,
          Nat.card {g : ↥(bobSpace x) →ₗ[ZMod 2] ZMod 2 //
            IsSquareBob x g ∧ ∀ z, ∀ hz : z ∈ checkSpace x y,
              g ⟨z, hS hz⟩ = funOfCoeff b z} ≤ 4 :=
  ⟨fun _ _ _ h₁ h₂ => eq_on_aliceSpace_of_accept hfold hLS hU h₁ h₂,
    fun b => card_correctedBobFiber_le_four hS le_sup_left hLS hxw hUc hUj hzw hL b⟩

/-! ## (D) Completeness and value transfer -/

/-- The honest answer of Lemma 6.30 is blockwise a square form: on each `U'_j` its form is
`(u, v) ↦ h(u) h(v)` for the colouring functional `h`.  This is exactly Bob's corrected legality. -/
theorem bobLegal_colorPacket {k t : ℕ} (x : BobQ3 V k t) (χ : V → Bool) :
    BobLegal x (colorPacket k t χ) := by
  intro j
  refine ⟨(funOfCoeff (colorVec k χ)).comp (x.2.1 j).subtype, ?_⟩
  refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
  rw [bobForm_domRestrict_apply, colorPacket, funOfCoeff_packetVecOfMats_block,
    tensorFun_tensorOf, bilinOfMat_colorMat]
  simp

/-- **Completeness of `G_□`** (Lemma 6.30, corrected game): for a 2-colourable 3-uniform hypergraph
`H`, `val(G_□[H, k, ℓ₁, ℓ₂, t, s, β]) = 1`.

The honest strategy is the one of Lemma 6.30 — the blockwise quadratic encoding `(u,v) ↦ h(u)h(v)`
of a proper 2-colouring — and it is legal for the corrected Bob because its restriction to each
`U'_j ⊗ U'_j` is a square form (`bobLegal_colorPacket`).  The Alice side is unchanged and reuses
`snrSatisfying_colorPacket`. -/
theorem value_gameSq_eq_one_of_twoColorable {H : Hypergraph3 V} {k ℓ₁ ℓ₂ t s : ℕ} (hℓ₁ : 1 ≤ ℓ₁)
    {β : NNReal} (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)] (h2 : IsTwoColorable H) :
    (gameSq H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).value = 1 := by
  classical
  obtain ⟨χ, hχ⟩ := h2
  refine le_antisymm (Game.value_le_one _) ?_
  set σ : Strategy (BobQ3 V k t) (AliceQ3 H k t) (PacketVec V k t) (PacketVec V k t) :=
    (fun _ => colorPacket k t χ, fun _ => colorPacket k t χ) with hσ
  have hall : ∀ z : BobQ3 V k t × AliceQ3 H k t,
      (gameSq H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).wins z.1 z.2 (σ.1 z.1) (σ.2 z.2) := by
    intro z
    exact ⟨bobLegal_colorPacket z.1 χ,
      snrSatisfying_colorPacket hχ z.2.1 z.2.2.1, fun _ _ => rfl⟩
  have hwin : (gameSq H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).winProb σ = 1 := by
    unfold Game.winProb
    rw [FDist.prob_congr _ (fun z => iff_of_true (hall z) trivial)]
    exact FDist.prob_true _
  rw [← hwin]
  exact Game.strategyValue_le_value _ σ

/-- **Value transfer**: `val(G_□) ≤ val(Game3)`.  The corrected game only shrinks Bob's alphabet, so
every corrected strategy is a raw `Game3` strategy with at least the same acceptance probability.
The proof compares acceptance predicates and uses no counting statement about `game3`. -/
theorem value_gameSq_le_value_game3 (H : Hypergraph3 V) (k ℓ₁ ℓ₂ t s : ℕ) (hℓ₁ : 1 ≤ ℓ₁)
    (β : NNReal) (hβ : β ≤ 1) [NeZero t] [Nonempty (EdgeChoice H k)] :
    (gameSq H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).value ≤ (game3 H k ℓ₁ ℓ₂ t s hℓ₁ β hβ).value := by
  classical
  refine Game.value_le_of_forall_strategy _ fun σ => ?_
  refine le_trans ?_ (Game.strategyValue_le_value (game3 H k ℓ₁ ℓ₂ t s hℓ₁ β hβ) σ)
  unfold Game.winProb
  exact FDist.prob_mono _ fun z hz => hz.2


end

end Hardness.FourToOne.Inner
