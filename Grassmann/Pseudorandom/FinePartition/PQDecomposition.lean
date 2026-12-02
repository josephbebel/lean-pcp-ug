import Grassmann.Pseudorandom.ThreeRow.CanonicalBasis
import Grassmann.Pseudorandom.ThreeRow.Dimensions
import Grassmann.Subspace.DirectSum
import Grassmann.Pseudorandom.NormalForm.Blocks.Bridge
import Grassmann.Pseudorandom.FinePartition.A7.Shear

/-!
# Fourth-row P/Q decomposition

Section 5.4 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), puts `rowspan(M₄)` (the "fourth row" of this file) into normal
form using the matched basis vectors `p₁,…,pₙ` and `q₁,…,qₙ` of the form-(18) presentation of
the first two rowspaces.  There
`P = Span(p)`, `Q = Span(q)`, `dim P = dim Q = n`, and the matching `pᵢ + qᵢ ∈ rowspan(M₃)`
makes `Span(p) ⊕ Span(q)` an internal direct sum.

The file is organised in tiers.  Tier A defines `P` and `Q` as spans of the matched vectors of
the canonical Lemma 4.6 form, proves their disjointness and equal finrank, and builds the
product equivalence `(↥P × ↥Q) ≃ₗ[K] ↥(P ⊔ Q)` (`pqProductEquiv`).  Tier B places the fourth-row
block `W = rowspan(M₄) ∩ Span(p, q)` in that product.  Tier C defines the `Ψ₇` z-tail graph map.
The remaining sections carry out the intersect-and-decompose step of §5.4 Part II and, for
the family `A₇ = {z_k + σ(·) | k ∈ Ψ₇}` of basis (19), the graph-rank split of §5.5 Step 2
(`a7GraphRankSplit`).

## Implementation notes

In the canonical Lemma 4.6 coordinates of §5.2, the matched `p`-vectors and the
matched `q`-vectors are the mixed block `productFstRange (ThreeRowNormalForm.mixedComplement)`
viewed in the two product axes: the left-axis (`yMixed`, first row) view is `p`
and the right-axis (`zMixed`, second row) view is `q`.  They share one mixed
index type, which is the paper's matching `p ↔ q` (`pᵢ + qᵢ ∈ rowspan(M₃)`,
`n = dim P = dim Q`).  Both are distinct subfamilies of the single
basis `ThreeRowNormalForm.variableBasis hA hB : Basis _ K ↥(A ⊔ B)`:

* `pᵢ = b (Sum.inr (Sum.inl (Sum.inl i)))`  for `i` a `productFstRange` (mixed) index,
* `qⱼ = b (Sum.inr (Sum.inr (Sum.inl j)))`  for `j` the same `productFstRange` index.

Hence `P, Q : Submodule K ↥(A ⊔ B)` are spans of disjoint index subfamilies of a
single basis, so `Disjoint P Q` follows from
`LinearIndependent.disjoint_span_image`, and both finranks equal the mixed-block dimension.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Module

universe u v

variable {K : Type u} {E : Type v}
variable [DivisionRing K] [AddCommGroup E] [Module K E]

namespace FinePartition.PQ

/-- The basis of `↥(A ⊔ B)` from the canonical three-row normal form whose subfamilies are the
matched `p, q` vectors (and the `w, y_head, z_head` variables).  All of §5.4's `P × Q`
constructions are expressed in this basis. -/
def variableBasis {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) :
    Basis
      (Basis.ofVectorSpaceIndex K ↥(A ⊓ B) ⊕
        ((Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
            Basis.ofVectorSpaceIndex K
              (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C))) ⊕
          (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
            Basis.ofVectorSpaceIndex K
              (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))))
      K ↥(A ⊔ B) :=
  ThreeRowNormalForm.variableBasis hA hB

/-- The index inclusion of the matched `p` block into the variable basis index.
The paper's matched `p` is the mixed block (`productFstRange (ThreeRowNormalForm.mixedComplement)`)
viewed on the left (first-row) product axis: the `Sum.inr ∘ Sum.inl ∘ Sum.inl`
summand (the `yMixed` first-row mixed coordinate). -/
def pIndexIncl (A B C : Submodule K E) :
    Basis.ofVectorSpaceIndex K
        (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) →
      Basis.ofVectorSpaceIndex K ↥(A ⊓ B) ⊕
        ((Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
            Basis.ofVectorSpaceIndex K
              (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C))) ⊕
          (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
            Basis.ofVectorSpaceIndex K
              (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))) :=
  fun i => Sum.inr (Sum.inl (Sum.inl i))

/-- The index inclusion of the matched `q` block into the variable basis index.
The paper's matched `q` is the same mixed block
(`productFstRange (ThreeRowNormalForm.mixedComplement)`) viewed on the right (second-row)
product axis: the `Sum.inr ∘ Sum.inr ∘ Sum.inl` summand (the `zMixed` second-row mixed
coordinate).  Since `p` and `q` share one mixed index type, `pᵢ + qᵢ ∈ rowspan(M₃)` is
the paper's matching. -/
def qIndexIncl (A B C : Submodule K E) :
    Basis.ofVectorSpaceIndex K
        (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) →
      Basis.ofVectorSpaceIndex K ↥(A ⊓ B) ⊕
        ((Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
            Basis.ofVectorSpaceIndex K
              (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C))) ⊕
          (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
            Basis.ofVectorSpaceIndex K
              (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))) :=
  fun j => Sum.inr (Sum.inr (Sum.inl j))

theorem pIndexIncl_injective (A B C : Submodule K E) :
    Function.Injective (pIndexIncl A B C) := by
  intro i j h
  simpa [pIndexIncl] using h

theorem qIndexIncl_injective (A B C : Submodule K E) :
    Function.Injective (qIndexIncl A B C) := by
  intro i j h
  simpa [qIndexIncl] using h

/-- The `p` and `q` index inclusions land in disjoint subsets of the variable
basis index: a `p` tag (`Sum.inl` after the first `Sum.inr`) is never a
`q` tag (`Sum.inr` after the first `Sum.inr`). -/
theorem range_pIndexIncl_disjoint_range_qIndexIncl (A B C : Submodule K E) :
    Disjoint (Set.range (pIndexIncl A B C)) (Set.range (qIndexIncl A B C)) := by
  rw [Set.disjoint_left]
  rintro x ⟨i, rfl⟩ ⟨j, hj⟩
  simp [pIndexIncl, qIndexIncl] at hj

/-- The matched `p` family realized inside `↥(A ⊔ B)`: the left-axis mixed-block
subfamily of the variable basis. -/
def pFamily {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) :
    Basis.ofVectorSpaceIndex K
        (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) → ↥(A ⊔ B) :=
  fun i => variableBasis hA hB (pIndexIncl A B C i)

/-- The matched `q` family realized inside `↥(A ⊔ B)`: the right-axis mixed-block
subfamily of the variable basis. -/
def qFamily {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) :
    Basis.ofVectorSpaceIndex K
        (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) → ↥(A ⊔ B) :=
  fun j => variableBasis hA hB (qIndexIncl A B C j)

/-- Paper §5.4 `P = Span(p)`: the span of the matched `p`-vectors inside
`↥(A ⊔ B)`. -/
def PSpan {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) :
    Submodule K ↥(A ⊔ B) :=
  Submodule.span K (Set.range (pFamily hA hB))

/-- Paper §5.4 `Q = Span(q)`: the span of the matched `q`-vectors inside
`↥(A ⊔ B)`. -/
def QSpan {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) :
    Submodule K ↥(A ⊔ B) :=
  Submodule.span K (Set.range (qFamily hA hB))

/-- `PSpan` is the span of the variable basis over the `p`-index image. -/
theorem PSpan_eq_span_image {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) :
    PSpan hA hB =
      Submodule.span K (variableBasis hA hB '' Set.range (pIndexIncl A B C)) := by
  rw [PSpan]
  congr 1
  rw [← Set.range_comp]
  rfl

/-- `QSpan` is the span of the variable basis over the `q`-index image. -/
theorem QSpan_eq_span_image {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) :
    QSpan hA hB =
      Submodule.span K (variableBasis hA hB '' Set.range (qIndexIncl A B C)) := by
  rw [QSpan]
  congr 1
  rw [← Set.range_comp]
  rfl

/-- The matched `p` family is linearly independent (subfamily of a basis). -/
theorem pFamily_linearIndependent {A B C : Submodule K E}
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) :
    LinearIndependent K (pFamily hA hB) :=
  (variableBasis hA hB).linearIndependent.comp _ (pIndexIncl_injective A B C)

/-- The matched `q` family is linearly independent (subfamily of a basis). -/
theorem qFamily_linearIndependent {A B C : Submodule K E}
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) :
    LinearIndependent K (qFamily hA hB) :=
  (variableBasis hA hB).linearIndependent.comp _ (qIndexIncl_injective A B C)

/-- **Tier A, step 3** — the matched `p, q` spans are disjoint: `Span(p) ⊕ Span(q)`.
They are spans of disjoint index subfamilies of the single variable basis. -/
theorem PSpan_disjoint_QSpan {A B C : Submodule K E}
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) :
    Disjoint (PSpan hA hB) (QSpan hA hB) := by
  rw [PSpan_eq_span_image, QSpan_eq_span_image]
  exact (variableBasis hA hB).linearIndependent.disjoint_span_image
    (range_pIndexIncl_disjoint_range_qIndexIncl A B C)

/-- `finrank PSpan` equals the cardinality of the matched `p`-index (= the
left-axis mixed-block dimension), since `PSpan` is the span of an LI family. -/
theorem finrank_PSpan_eq_card {A B C : Submodule K E}
    [FiniteDimensional K E] (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) :
    finrank K ↥(PSpan hA hB) =
      Fintype.card (Basis.ofVectorSpaceIndex K
        (productFstRange (ThreeRowNormalForm.mixedComplement A B C))) :=
  finrank_span_eq_card (pFamily_linearIndependent hA hB)

/-- `finrank QSpan` equals the cardinality of the matched `q`-index (= the
right-axis mixed-block dimension), since `QSpan` is the span of an LI family. -/
theorem finrank_QSpan_eq_card {A B C : Submodule K E}
    [FiniteDimensional K E] (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) :
    finrank K ↥(QSpan hA hB) =
      Fintype.card (Basis.ofVectorSpaceIndex K
        (productFstRange (ThreeRowNormalForm.mixedComplement A B C))) :=
  finrank_span_eq_card (qFamily_linearIndependent hA hB)

/-- `finrank PSpan` equals the mixed-block coordinate finrank. -/
theorem finrank_PSpan_eq_mixedFst {A B C : Submodule K E}
    [FiniteDimensional K E] (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) :
    finrank K ↥(PSpan hA hB) =
      finrank K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) := by
  rw [finrank_PSpan_eq_card,
    Module.finrank_eq_card_basis (ThreeRowNormalForm.mixedFirstBasis A B C)]

/-- `finrank QSpan` equals the mixed-block coordinate finrank. -/
theorem finrank_QSpan_eq_mixedFst {A B C : Submodule K E}
    [FiniteDimensional K E] (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) :
    finrank K ↥(QSpan hA hB) =
      finrank K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) := by
  rw [finrank_QSpan_eq_card,
    Module.finrank_eq_card_basis (ThreeRowNormalForm.mixedFirstBasis A B C)]

/-- **Tier A, step 4** — the matched `p, q` spans have equal finrank (the paper's
`n = dim P = dim Q`).  Since `p` and `q` are the left-axis/right-axis views of
one mixed block `productFstRange (ThreeRowNormalForm.mixedComplement)`, both finranks equal
the mixed-block dimension. -/
theorem finrank_PSpan_eq_finrank_QSpan {A B C : Submodule K E}
    [FiniteDimensional K E] (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) :
    finrank K ↥(PSpan hA hB) = finrank K ↥(QSpan hA hB) := by
  rw [finrank_PSpan_eq_mixedFst, finrank_QSpan_eq_mixedFst]

/-- **Tier A, step 5** — the `P × Q` product ambient of paper §5.4.

Since `Span(p)` and `Span(q)` are disjoint, addition gives a linear
equivalence `(↥PSpan × ↥QSpan) ≃ₗ[K] ↥(PSpan ⊔ QSpan)`.  Tier B places the fourth-row
`W`-block in this product; the resulting product presentation is the input of
`NormalForm.BlockBridge.exists_deltaOmegaFinSplit_ofProductPresentation`
and `FinePartition.A7Shear.aA7bIndexSplitEquiv_ofGraphPresentation`. -/
def pqProductEquiv {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) :
    (↥(PSpan hA hB) × ↥(QSpan hA hB)) ≃ₗ[K] ↥(PSpan hA hB ⊔ QSpan hA hB) :=
  submodulePairSumEquivSup (PSpan hA hB) (QSpan hA hB) (PSpan_disjoint_QSpan hA hB)

@[simp] theorem pqProductEquiv_apply {A B C : Submodule K E}
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) (x : ↥(PSpan hA hB) × ↥(QSpan hA hB)) :
    ((pqProductEquiv hA hB x : ↥(PSpan hA hB ⊔ QSpan hA hB)) : ↥(A ⊔ B)) =
      (x.1 : ↥(A ⊔ B)) + (x.2 : ↥(A ⊔ B)) :=
  rfl

/-! ## Tier B — placing the fourth-row block `W` inside the `P × Q` product

Paper §5.4: after setting `v = u = w = 0`, the
fourth-row block to put into normal form is

```
W = rowspan(M₄) ∩ Span(p, q)
```

and since `W ⊆ P ⊕ Q` (the direct sum `Span(p) ⊕ Span(q)` of Tier A),
Lemma A.3 supplies the `Δ/Ω` normal form.  Here `rowspan(M₄)` is an
arbitrary fourth-row submodule `M4 : Submodule K ↥(A ⊔ B)` (the fourth row,
viewed inside the span of the first two rows after the §5.2 quotient); `W` is its
intersection with `PSpan ⊔ QSpan`.

The containment `W ⊆ Span(p) ⊕ Span(q)` then holds by definition (`inf_le_right`).
The content, that `Span(p) ⊕ Span(q)` is an internal direct sum, is Tier A's
`PSpan_disjoint_QSpan`, used through `pqProductEquiv`.
-/

/-- **Tier B, step 1** — the paper §5.4 fourth-row block `W = rowspan(M₄) ∩ Span(p, q)`
inside `↥(A ⊔ B)`, with the fourth rowspace supplied as `M4`. -/
def fourthRowPQBlock {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (M4 : Submodule K ↥(A ⊔ B)) : Submodule K ↥(A ⊔ B) :=
  M4 ⊓ (PSpan hA hB ⊔ QSpan hA hB)

/-- **Tier B, step 2** — the paper's `W ⊆ Span(p) ⊕ Span(q)` (§5.4): every vector of the
fourth-row block is a `p,q`-combination.  `W` is defined as an intersection with
`PSpan ⊔ QSpan`, so this is `inf_le_right`. -/
theorem fourthRowPQBlock_le_sup {A B C : Submodule K E}
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) (M4 : Submodule K ↥(A ⊔ B)) :
    fourthRowPQBlock hA hB M4 ≤ PSpan hA hB ⊔ QSpan hA hB :=
  inf_le_right

/-- `W` viewed as a submodule of `↥(PSpan ⊔ QSpan)` (the `comap` of the inclusion), the domain
of the pullback along `pqProductEquiv.symm`. -/
def fourthRowPQBlockInSup {A B C : Submodule K E}
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) (M4 : Submodule K ↥(A ⊔ B)) :
    Submodule K ↥(PSpan hA hB ⊔ QSpan hA hB) :=
  Submodule.comap (PSpan hA hB ⊔ QSpan hA hB).subtype (fourthRowPQBlock hA hB M4)

/-- **Tier B, step 3** — the pullback `W'` of `W` under `pqProductEquiv`, a subspace of the product
`↥PSpan × ↥QSpan`.  This is the `W' ⊆ P × Q` to which Lemma A.3 is applied. -/
def fourthRowPQBlockProduct {A B C : Submodule K E}
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) (M4 : Submodule K ↥(A ⊔ B)) :
    Submodule K (↥(PSpan hA hB) × ↥(QSpan hA hB)) :=
  Submodule.map (pqProductEquiv hA hB).symm.toLinearMap
    (fourthRowPQBlockInSup hA hB M4)

/-- **Tier B, step 3, presentation** — the linear equivalence `e : ↥W ≃ₗ[K] ↥W'`
induced by `pqProductEquiv.symm` restricted to `W`: the `comap` identification
`↥W ≃ ↥(W in PSpan ⊔ QSpan)` followed by `pqProductEquiv.symm.submoduleMap`. -/
def fourthRowPQBlockProductEquiv {A B C : Submodule K E}
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) (M4 : Submodule K ↥(A ⊔ B)) :
    ↥(fourthRowPQBlock hA hB M4) ≃ₗ[K] ↥(fourthRowPQBlockProduct hA hB M4) :=
  (Submodule.comapSubtypeEquivOfLe (fourthRowPQBlock_le_sup hA hB M4)).symm.trans
    ((pqProductEquiv hA hB).symm.submoduleMap (fourthRowPQBlockInSup hA hB M4))

/-- **Tier B, step 4** — the index `Fin (finrank W)` of the fourth-row block splits into the
Lemma A.3 `Δ/Ω` counts.  The proof applies
`NormalForm.BlockBridge.exists_deltaOmegaFinSplit_ofProductPresentation` to the product
presentation `(W', e)`. -/
theorem fourthRowPQBlock_exists_deltaOmegaSplit {A B C : Submodule K E}
    [FiniteDimensional K E] (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (M4 : Submodule K ↥(A ⊔ B)) :
    ∃ δ ω : ℕ,
      Nonempty
        (Fin (finrank K ↥(fourthRowPQBlock hA hB M4)) ≃ (Fin δ ⊕ Fin ω)) :=
  NormalForm.BlockBridge.exists_deltaOmegaFinSplit_ofProductPresentation
    (fourthRowPQBlockProduct hA hB M4) (fourthRowPQBlockProductEquiv hA hB M4)

/-! ## Tier C — the `Ψ₇` z-tail graph presentation for the A₇a/A₇b split

Paper §5.5 Step 2: the `A₇` z-tail `{z_k + σ(p_{Δ₀})}`
is sheared into `A₇a = {z_k + p_s | k ∈ Ψ₇a, s ∈ Δ₀'}` and a `p_{Δ₀}`-independent
remainder `A₇b`, with the emphasized equality `|Δ₀'| = |Ψ₇a|`.  That equality is
the rank of the graph map `f : Z_{Ψ₇} → P_{Δ₀}` sending a z-tail vector to
its `σ(p_{Δ₀})` component: `|Ψ₇a| = rank f`, `|Ψ₇b| = nullity f`.

In the §5.4 `P × Q` ambient built above, the `Ψ₇` z-tail fourth-row block is
`fourthRowPQBlock hA hB M4` and its product presentation
`fourthRowPQBlockProduct hA hB M4 ⊆ ↥PSpan × ↥QSpan` is the domain on which the
`σ(p_{Δ₀})` form is read off: the `σ(p)` component of a product pair `(p, q)` is
its `PSpan`-coordinate `p`, i.e. the first projection `LinearMap.fst`.

So the A₇a graph map is the `PSpan`-component projection restricted to the
product block, and the domain presentation `e : M ≃ₗ Z` is Tier B's
`fourthRowPQBlockProductEquiv`.  Applying
`FinePartition.A7Shear.aA7bIndexSplitEquiv_ofGraphPresentation` to `(f, e)` gives the A₇a/A₇b
index split of the `Ψ₇` z-tail, with `finrank (range f) = |Ψ₇a| = psi7a`.

Like Tier B, this tier is stated for an arbitrary `M4 : Submodule K ↥(A ⊔ B)`. -/

/-- **Tier C, step 1** — the `Ψ₇` z-tail **graph map** `f : Z_{Ψ₇} → P_{Δ₀}`, the
`σ(p_{Δ₀})` component map.

On the product presentation `Z = ↥(fourthRowPQBlockProduct …) ⊆ ↥PSpan × ↥QSpan`,
the `σ(p)` component of a z-tail vector is its `PSpan`-coordinate, the first
projection.  So `f` is `LinearMap.fst` (`PSpan`-component) restricted
to the product block: the linear `σ(p_{Δ₀})` form, whose image rank is
`|Δ₀'| = |Ψ₇a|` and whose kernel is the `p_{Δ₀}`-independent `A₇b` remainder. -/
def psi7GraphMap {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (M4 : Submodule K ↥(A ⊔ B)) :
    ↥(fourthRowPQBlockProduct hA hB M4) →ₗ[K] ↥(PSpan hA hB) :=
  (LinearMap.fst K ↥(PSpan hA hB) ↥(QSpan hA hB)).comp
    (fourthRowPQBlockProduct hA hB M4).subtype

@[simp] theorem psi7GraphMap_apply {A B C : Submodule K E}
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) (M4 : Submodule K ↥(A ⊔ B))
    (x : ↥(fourthRowPQBlockProduct hA hB M4)) :
    psi7GraphMap hA hB M4 x = (x : ↥(PSpan hA hB) × ↥(QSpan hA hB)).1 :=
  rfl

/-- **Tier C, step 2** — the `Ψ₇` z-tail domain presentation `e : M ≃ₗ Z`.

`M = ↥(fourthRowPQBlock …)` is the fourth-row `Ψ₇` z-tail block; `Z =
↥(fourthRowPQBlockProduct …)` is the product domain `W' ⊆ ↥PSpan × ↥QSpan`
on which `psi7GraphMap` reads off the `σ(p)` form.  It is Tier B's
`fourthRowPQBlockProductEquiv` (`pqProductEquiv.symm` restricted to `W`). -/
def psi7TailPresentation {A B C : Submodule K E}
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) (M4 : Submodule K ↥(A ⊔ B)) :
    ↥(fourthRowPQBlock hA hB M4) ≃ₗ[K] ↥(fourthRowPQBlockProduct hA hB M4) :=
  fourthRowPQBlockProductEquiv hA hB M4

-- `maxHeartbeats` is raised because unfolding the statement's `finrank`/`fourthRowPQBlock`
-- times out at whnf under the default limit.
set_option maxHeartbeats 2000000 in
/-- Rank–nullity index split of the fourth-row block:
`Fin (finrank W) ≃ Fin (finrank (range f)) ⊕ Fin (finrank (ker f))` for `f = psi7GraphMap`,
the first projection restricted to `fourthRowPQBlockProduct`, transported along
`psi7TailPresentation`.  It is an equivalence of index types only; it does not choose a
`Ψ₇` z-tail family or matched `Δ₀'` basis vectors. -/
def psi7Tail_exists_a7Split {A B C : Submodule K E}
    [FiniteDimensional K E] (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (M4 : Submodule K ↥(A ⊔ B)) :
    Fin (finrank K ↥(fourthRowPQBlock hA hB M4)) ≃
      Fin (finrank K ↥(LinearMap.range (psi7GraphMap hA hB M4))) ⊕
        Fin (finrank K ↥(LinearMap.ker (psi7GraphMap hA hB M4))) := by
  haveI : FiniteDimensional K ↥(fourthRowPQBlockProduct hA hB M4) :=
    FiniteDimensional.finiteDimensional_submodule _
  have split := FinePartition.A7Shear.aA7bIndexSplitEquiv_ofGraphPresentation
    (K := K) (Z := ↥(fourthRowPQBlockProduct hA hB M4)) (P := ↥(PSpan hA hB))
    (M := ↥(fourthRowPQBlock hA hB M4))
    (psi7GraphMap hA hB M4) (psi7TailPresentation hA hB M4)
  exact split

/-! ## §5.4 Part II — intersect-and-decompose

In §5.4 Part II the paper realizes the ambient fourth rowspace `M₄ : Submodule K E`
inside the span `↥(A ⊔ B)` of the first two rows and intersects with `Span(p, q)` to
obtain the space of the `A₈`–`A₁₁` `p,q`-pivots, to which it applies Lemma A.3.

The realization is the `comap` of the inclusion `(A ⊔ B).subtype`.  Since
`PSpan ⊔ QSpan ⊆ A ⊔ B`, `M₄ ∩ Span(p,q)` is a subspace of `A ⊔ B`, so nothing is lost.  With
`M4real := Submodule.comap (A ⊔ B).subtype M4f`,

```
fourthRowPQBlock hA hB M4real = M4real ⊓ (PSpan ⊔ QSpan)
                              = comap (A⊔B).subtype (M4f ⊓ map (A⊔B).subtype (PSpan⊔QSpan))
```

is the paper's `M₄ ∩ Span(p,q)` (`comap` commutes with `⊓`, and the right factor is the image
of `Span(p,q)` in `E`). -/

/-- **§5.4 Part II.1 — the ambient fourth rowspace `M₄ : Submodule K E` realized
inside `↥(A ⊔ B)`.**  This is the `comap` of the inclusion; its
intersection with `PSpan ⊔ QSpan` is the paper's `M₄ ∩ Span(p,q)`. -/
def fourthRowRealized (A B : Submodule K E)
    (M4f : Submodule K E) : Submodule K ↥(A ⊔ B) :=
  Submodule.comap (A ⊔ B).subtype M4f

/-- **§5.4 Part II.2 — the realized fourth-row `p,q` block is the pullback of
`M₄ ∩ Span(p,q)`.**  Intersecting the realized `M₄` with `PSpan ⊔ QSpan` gives the `comap`
of `M₄ ⊓ (image of the p,q span in E)`; this uses `PSpan ⊔ QSpan ⊆ A ⊔ B`. -/
theorem fourthRowPQBlock_fourthRowRealized_eq {A B C : Submodule K E}
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) (M4f : Submodule K E) :
    fourthRowPQBlock hA hB (fourthRowRealized A B M4f) =
      Submodule.comap (A ⊔ B).subtype
        (M4f ⊓ Submodule.map (A ⊔ B).subtype (PSpan hA hB ⊔ QSpan hA hB)) := by
  rw [fourthRowPQBlock, fourthRowRealized, Submodule.comap_inf]
  congr 1
  rw [Submodule.comap_map_eq_self]
  rw [Submodule.ker_subtype]
  exact bot_le

/-! ### §5.4 Part II.3 — the `Vblk` complement decomposition.

The `Vblk` index is the variable-basis index of `↥(A ⊔ B)`, so
`Fin (finrank ↥(A ⊔ B)) ≃ Vblk` (`Basis.indexEquiv`).  The space
`↥(A ⊔ B)` decomposes as the fourth-row `p,q` block `W = fourthRowPQBlock` plus a
complement (via `Submodule.exists_isCompl`), giving the finrank identity

```
finrank ↥(A ⊔ B) = finrank ↥W + finrank ↥(complement).
```

The `W` factor splits into `Δ/Ω` (`fourthRowPQBlock_exists_deltaOmegaSplit`); the
complement accounts for the `v`, `u` and remaining `p,q` directions. -/

/-- A complement of the fourth-row p,q block `W` inside `↥(A ⊔ B)`. -/
def vblkComplement {A B C : Submodule K E} (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (M4 : Submodule K ↥(A ⊔ B)) : Submodule K ↥(A ⊔ B) :=
  Classical.choose (Submodule.exists_isCompl (fourthRowPQBlock hA hB M4))

theorem vblkComplement_isCompl {A B C : Submodule K E} (hA : A ≤ B ⊔ C)
    (hB : B ≤ A ⊔ C) (M4 : Submodule K ↥(A ⊔ B)) :
    IsCompl (fourthRowPQBlock hA hB M4) (vblkComplement hA hB M4) :=
  Classical.choose_spec (Submodule.exists_isCompl (fourthRowPQBlock hA hB M4))

/-- **§5.4 Part II.3 — the `Vblk` finrank decomposition.**  `↥(A ⊔ B)` splits as
the fourth-row `p,q` block plus its complement `vblkComplement`, so
`finrank (A ⊔ B) = finrank W + finrank (vblkComplement)`. -/
theorem finrank_sup_eq_fourthRowPQBlock_add_complement {A B C : Submodule K E}
    [FiniteDimensional K E] (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (M4 : Submodule K ↥(A ⊔ B)) :
    finrank K ↥(A ⊔ B) =
      finrank K ↥(fourthRowPQBlock hA hB M4) +
        finrank K ↥(vblkComplement hA hB M4) := by
  have h := (vblkComplement_isCompl hA hB M4)
  have hprod :
      (↥(fourthRowPQBlock hA hB M4) × ↥(vblkComplement hA hB M4)) ≃ₗ[K]
        ↥(A ⊔ B) :=
    Submodule.prodEquivOfIsCompl _ _ h
  have := hprod.finrank_eq
  rw [finrank_prod] at this
  omega

/-- **§5.4 Part II.3 (index form)** — the `Fin`-index decomposition of the
`Vblk` variable basis into the dimension of the fourth-row `p,q` block and that of its
complement, obtained from the finrank identity by `finSumFinEquiv`. -/
def vblkSplitEquiv {A B C : Submodule K E} [FiniteDimensional K E]
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) (M4 : Submodule K ↥(A ⊔ B)) :
    Fin (finrank K ↥(A ⊔ B)) ≃
      Fin (finrank K ↥(fourthRowPQBlock hA hB M4)) ⊕
        Fin (finrank K ↥(vblkComplement hA hB M4)) :=
  (finCongr (finrank_sup_eq_fourthRowPQBlock_add_complement hA hB M4)).trans
    finSumFinEquiv.symm

/-! ### §5.4 Part II.4 — the matched `p ↔ q` pairing.

Paper §5.4 (eq. (19)): each `Δ`-pivot of `W = M₄ ∩ Span(p,q)`
has the form `p_i + σ(q)`; it pairs one `p`-side (`PSpan`) coordinate with one
`q`-side (`QSpan`) coordinate.  The doubling `2·d0Right`/`2·delta1` in eq. (29)
(a `p`-copy and a `q`-copy per `Δ`-pivot) rests on the matched count
`|P| = |Q|`, i.e. `finrank_PSpan_eq_finrank_QSpan`.  This subsection expresses that
matching as a bijection of `Fin` indices, and defines the `P`- and `Q`-component projections
of `W`. -/

/-- **§5.4 Part II.4 — the matched `p ↔ q` index pairing.**  Since `|P| = |Q|`
(`finrank_PSpan_eq_finrank_QSpan`), the `PSpan` coordinate index and the `QSpan` coordinate
index are in bijection: each matched `p_i` pairs with its `q_i`.  This is the index fact behind
the per-`Δ` `p`-copy/`q`-copy doubling of eq. (29). -/
def pqMatchedIndexEquiv {A B C : Submodule K E} [FiniteDimensional K E]
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) :
    Fin (finrank K ↥(PSpan hA hB)) ≃ Fin (finrank K ↥(QSpan hA hB)) :=
  finCongr (finrank_PSpan_eq_finrank_QSpan hA hB)

/-- **§5.4 Part II.4 — the `P`-component projection of the fourth-row block `W`.**
`W = M₄ ∩ Span(p,q) ⊆ PSpan ⊔ QSpan`, and via `pqProductEquiv.symm` every `W`
vector is a pair `(p, q) ∈ ↥PSpan × ↥QSpan`.  Its `P`-component is the
first projection, the `p_i` of the eq. (19) pivot `p_i + σ(q)`. -/
def fourthRowPQBlock_pComponent {A B C : Submodule K E}
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) (M4 : Submodule K ↥(A ⊔ B)) :
    ↥(fourthRowPQBlock hA hB M4) →ₗ[K] ↥(PSpan hA hB) :=
  psi7GraphMap hA hB M4 ∘ₗ (psi7TailPresentation hA hB M4).toLinearMap

/-- **§5.4 Part II.4 — the `Q`-component projection of the fourth-row block `W`.**
The second projection of the product presentation: the `σ(q)`
of the eq. (19) pivot `p_i + σ(q)`. -/
def fourthRowPQBlock_qComponent {A B C : Submodule K E}
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) (M4 : Submodule K ↥(A ⊔ B)) :
    ↥(fourthRowPQBlock hA hB M4) →ₗ[K] ↥(QSpan hA hB) :=
  (LinearMap.snd K ↥(PSpan hA hB) ↥(QSpan hA hB)).comp
    ((fourthRowPQBlockProduct hA hB M4).subtype ∘ₗ
      (psi7TailPresentation hA hB M4).toLinearMap)


/-! ### §5.4 Part II.5 — a complement of the fourth-row block inside the `p,q`-span

`vblkComplement` above is an arbitrary complement of
`W = fourthRowPQBlock` inside the whole `↥(A ⊔ B)`; it need not consist of
`p, q`-directions, so it does not supply the second display copies (the `p_i` / `q_i`
columns) of eq. (29).

This subsection builds a complement of `W` inside the span `PSpan ⊔ QSpan` (via
`exists_inf_complement_inside` with `A = M4`, `C = PSpan ⊔ QSpan`, so `A ⊓ C = W`).  Every one
of its vectors is a `p, q`-combination.  This gives

```
finrank ↥(PSpan ⊔ QSpan) = finrank ↥W + finrank ↥(pureComplement)
                         = finrank ↥PSpan + finrank ↥QSpan = 2 · finrank ↥PSpan,
```

so the complement has dimension `2·finrank PSpan − finrank W`, the number of
matched `p/q` directions available for the second copies of eq. (29). -/

/-- **§5.4 Part II.5 — the complement of `W` inside `PSpan ⊔ QSpan`.**
A complement of the fourth-row block `W = fourthRowPQBlock` chosen inside
the `p, q`-span `PSpan ⊔ QSpan`, via `exists_inf_complement_inside M4 (PSpan ⊔ QSpan)`
(note `M4 ⊓ (PSpan ⊔ QSpan) = fourthRowPQBlock`). -/
def fourthRowPQBlockPureComplement {A B C : Submodule K E}
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) (M4 : Submodule K ↥(A ⊔ B)) :
    Submodule K ↥(A ⊔ B) :=
  Classical.choose
    (exists_inf_complement_inside M4 (PSpan hA hB ⊔ QSpan hA hB))

/-- The pure complement is contained in the `p, q`-span. -/
theorem fourthRowPQBlockPureComplement_le_sup {A B C : Submodule K E}
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) (M4 : Submodule K ↥(A ⊔ B)) :
    fourthRowPQBlockPureComplement hA hB M4 ≤ PSpan hA hB ⊔ QSpan hA hB :=
  (Classical.choose_spec
    (exists_inf_complement_inside M4 (PSpan hA hB ⊔ QSpan hA hB))).1

/-- The pure complement is disjoint from `W = fourthRowPQBlock`. -/
theorem fourthRowPQBlockPureComplement_disjoint {A B C : Submodule K E}
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) (M4 : Submodule K ↥(A ⊔ B)) :
    Disjoint (fourthRowPQBlock hA hB M4)
      (fourthRowPQBlockPureComplement hA hB M4) :=
  (Classical.choose_spec
    (exists_inf_complement_inside M4 (PSpan hA hB ⊔ QSpan hA hB))).2.1

/-- `W ⊔ pureComplement = PSpan ⊔ QSpan`: the fourth-row block together with its
pure complement spans the whole `p, q`-span. -/
theorem fourthRowPQBlock_sup_pureComplement {A B C : Submodule K E}
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) (M4 : Submodule K ↥(A ⊔ B)) :
    fourthRowPQBlock hA hB M4 ⊔ fourthRowPQBlockPureComplement hA hB M4 =
      PSpan hA hB ⊔ QSpan hA hB :=
  (Classical.choose_spec
    (exists_inf_complement_inside M4 (PSpan hA hB ⊔ QSpan hA hB))).2.2

/-- **§5.4 Part II.5 — finrank of the `p,q`-span.**  The `p, q`-span splits
as the fourth-row block plus its complement inside the span:

```
finrank ↥(PSpan ⊔ QSpan) = finrank ↥W + finrank ↥(pureComplement).
```

This follows from `fourthRowPQBlockPureComplement_disjoint` and
`fourthRowPQBlock_sup_pureComplement`. -/
theorem finrank_pqSpan_eq_fourthRowPQBlock_add_pureComplement
    {A B C : Submodule K E} [FiniteDimensional K E]
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) (M4 : Submodule K ↥(A ⊔ B)) :
    finrank K ↥(PSpan hA hB ⊔ QSpan hA hB) =
      finrank K ↥(fourthRowPQBlock hA hB M4) +
        finrank K ↥(fourthRowPQBlockPureComplement hA hB M4) := by
  have hsup := fourthRowPQBlock_sup_pureComplement hA hB M4
  have hdis := disjoint_iff.mp (fourthRowPQBlockPureComplement_disjoint hA hB M4)
  have hkey :=
    Submodule.finrank_sup_add_finrank_inf_eq
      (fourthRowPQBlock hA hB M4) (fourthRowPQBlockPureComplement hA hB M4)
  rw [hsup, hdis, finrank_bot, Nat.add_zero] at hkey
  exact hkey

/-- **§5.4 Part II.5 — the matched second-copy count.**  Since
`finrank(PSpan ⊔ QSpan) = finrank PSpan + finrank QSpan = 2·finrank PSpan`
(disjoint, equal finranks), the complement of `W` inside the `p,q`-span has dimension
`2·finrank PSpan − finrank W`: the number of matched `p/q` directions available for the
second copies of eq. (29). -/
theorem finrank_pureComplement_eq {A B C : Submodule K E} [FiniteDimensional K E]
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (M4 : Submodule K ↥(A ⊔ B)) :
    finrank K ↥(fourthRowPQBlock hA hB M4) +
        finrank K ↥(fourthRowPQBlockPureComplement hA hB M4) =
      2 * finrank K ↥(PSpan hA hB) := by
  have hpq := finrank_pqSpan_eq_fourthRowPQBlock_add_pureComplement hA hB M4
  have hdisP := disjoint_iff.mp (PSpan_disjoint_QSpan hA hB)
  have hsumeq :
      finrank K ↥(PSpan hA hB ⊔ QSpan hA hB) =
        finrank K ↥(PSpan hA hB) + finrank K ↥(QSpan hA hB) := by
    have hkey :=
      Submodule.finrank_sup_add_finrank_inf_eq (PSpan hA hB) (QSpan hA hB)
    rw [hdisP, finrank_bot, Nat.add_zero] at hkey
    exact hkey
  have hPQ := finrank_PSpan_eq_finrank_QSpan hA hB
  rw [← hpq, hsumeq, hPQ]
  omega

/-! ## §5.5 Step 2 — the A₇ graph-rank split

Paper §5.5 Step 2.  The `A₇` z-tail vectors are
`{z_k + σ(p, u) ∣ k ∈ Ψ₇}`.  After absorbing `A₈` the `σ(·)`-form no longer
depends on `p_{Δ₁}`; the *relevant* remaining part is the linear map

```
f : Span(z_{Ψ₇}) → Span(p_{Δ₀})
```

(the `σ(p_{Δ₀})`-component of each A₇ vector, landing in the `Δ₀` `p`-space).  The
paper then changes the matched basis for `p_{Δ₀}` so that, for a *simultaneous*
partition `Δ₀ = Δ₀' ∪ Δ₀''` of the codomain basis and `Ψ₇ = Ψ₇a ∪ Ψ₇b` of the
domain, the components turn into `{z_k + p_s ∣ k ∈ Ψ₇a, s ∈ Δ₀'}` (the matched
`A₇a` block) and a `Δ₀'`-only remainder for `Ψ₇b`, with the emphasized identity

```
|Ψ₇a| = |Δ₀'| = finrank(range f).
```

Both partitions come from one rank–nullity decomposition of `f`:
`Ψ₇a` = the `range f` (image) branch, `Ψ₇b` = the `ker f` branch, `Δ₀'` =
`range f` (inside the codomain), `Δ₀''` = a complement of `range f` in the
codomain.  The two partitions are constructed together, and both use the count
`finrank(range f)`, so `|Ψ₇a| = |Δ₀'|` holds by construction.
-/

/-- The codomain (`Δ₀` `p`-space) complement of `range f`: the `Δ₀''` block of the
§5.5 Step 2 partition `Δ₀ = Δ₀' ∪ Δ₀''`, where `Δ₀' = range f`. -/
def a7GraphCodomainComplement {Z P : Type*} [AddCommGroup Z] [AddCommGroup P]
    [Module K Z] [Module K P] (f : Z →ₗ[K] P) : Submodule K P :=
  Classical.choose (Submodule.exists_isCompl (LinearMap.range f))

theorem a7GraphCodomainComplement_isCompl {Z P : Type*} [AddCommGroup Z]
    [AddCommGroup P] [Module K Z] [Module K P] (f : Z →ₗ[K] P) :
    IsCompl (LinearMap.range f) (a7GraphCodomainComplement f) :=
  Classical.choose_spec (Submodule.exists_isCompl (LinearMap.range f))

/-- **§5.5 Step 2 — the codomain `Δ₀ = Δ₀' ∪ Δ₀''` finrank split.**  The `Δ₀`
`p`-space (`= P`) decomposes as `range f` (`= Δ₀'`) plus a complement (`= Δ₀''`),
so `finrank P = finrank(range f) + finrank(Δ₀'')`. -/
theorem finrank_codomain_eq_range_add_complement {Z P : Type*} [AddCommGroup Z]
    [AddCommGroup P] [Module K Z] [Module K P] [FiniteDimensional K P]
    (f : Z →ₗ[K] P) :
    finrank K P =
      finrank K ↥(LinearMap.range f) +
        finrank K ↥(a7GraphCodomainComplement f) := by
  have h := a7GraphCodomainComplement_isCompl f
  have hprod :
      (↥(LinearMap.range f) × ↥(a7GraphCodomainComplement f)) ≃ₗ[K] P :=
    Submodule.prodEquivOfIsCompl _ _ h
  have := hprod.finrank_eq
  rw [finrank_prod] at this
  omega

/-- **§5.5 Step 2 — the A₇ graph-rank simultaneous split** of a graph map
`f : Z →ₗ[K] P` (`Z = Span(z_{Ψ₇})`, `P = Span(p_{Δ₀})`).  It records both halves of the
§5.5 Step 2 partition with one shared count `rank = finrank(range f)`:

* the domain split `Fin (finrank Z) ≃ Fin rank ⊕ Fin psi7b`
  (`Ψ₇ = Ψ₇a ∪ Ψ₇b`, with `|Ψ₇a| = rank` the image part and `psi7b` the kernel part), and
* the codomain split `Fin (finrank P) ≃ Fin rank ⊕ Fin d0Right`
  (`Δ₀ = Δ₀' ∪ Δ₀''`, with `|Δ₀'| = rank` and `d0Right = |Δ₀''|`).

So `|Ψ₇a| = |Δ₀'|` holds because both sides are the same field `rank`. -/
structure A7GraphRankSplit {Z P : Type*} [AddCommGroup Z] [AddCommGroup P]
    [Module K Z] [Module K P] [FiniteDimensional K Z] [FiniteDimensional K P]
    (f : Z →ₗ[K] P) where
  /-- `|Ψ₇a| = |Δ₀'| = finrank(range f)` — the one shared invariant. -/
  rank : ℕ
  /-- `|Ψ₇b|`, which equals `finrank(ker f)` by rank–nullity and `domainSplit`. -/
  psi7b : ℕ
  /-- `|Δ₀''|`, the number of unmatched `Δ₀` `p`-pivots; it equals the dimension of a complement
  of `range f` by `codomainSplit`. -/
  d0Right : ℕ
  /-- `rank = finrank(range f)` (the `Ψ₇a/Δ₀'` matched-pivot count). -/
  rank_eq : rank = finrank K ↥(LinearMap.range f)
  /-- The domain `Ψ₇ = Ψ₇a ∪ Ψ₇b` index split. -/
  domainSplit : Fin (finrank K Z) ≃ Fin rank ⊕ Fin psi7b
  /-- The codomain `Δ₀ = Δ₀' ∪ Δ₀''` index split, with the same `rank` on the
  `Δ₀'` side; this realizes `|Δ₀'| = rank = |Ψ₇a|`. -/
  codomainSplit : Fin (finrank K P) ≃ Fin rank ⊕ Fin d0Right

/-- **Construction of the A₇ graph-rank simultaneous split.**  The domain
split comes from rank–nullity of `f` and the codomain split from `range f` and its complement
`a7GraphCodomainComplement f`; both use `rank = finrank(range f)`. -/
def a7GraphRankSplit {Z P : Type*} [AddCommGroup Z] [AddCommGroup P]
    [Module K Z] [Module K P] [FiniteDimensional K Z] [FiniteDimensional K P]
    (f : Z →ₗ[K] P) : A7GraphRankSplit f where
  rank := finrank K ↥(LinearMap.range f)
  psi7b := finrank K ↥(LinearMap.ker f)
  d0Right := finrank K ↥(a7GraphCodomainComplement f)
  rank_eq := rfl
  domainSplit :=
    (finCongr (LinearMap.finrank_range_add_finrank_ker f).symm).trans
      finSumFinEquiv.symm
  codomainSplit :=
    (finCongr (finrank_codomain_eq_range_add_complement f)).trans
      finSumFinEquiv.symm

/-! ## §5.5 Step 2 — where the graph map `f` comes from

The A₇ graph map `f` is constructed from the original fourth rows before the Lemma A.2 change of
basis (where the `σ(p,u)` dependence survives) in
`NormalForm.BlockCount.exists_A7GraphMap_fromOriginalFourthRows`.  There the lift
`a7Lift` is a section of the Lemma A.2 projection map (`A2Proj (a7Lift w) = w`), so it is determined
by the A₇ rows and not by a choice of complement.

The rank–nullity split `A7GraphRankSplit`/`a7GraphRankSplit` above applies to any
`f : Z →ₗ[K] P`; applied to that `f`, with domain `Span(z_{Ψ₇})` and codomain `Span(p_{Δ₀})`,
it gives the `A₇a`/`A₇b` split. -/

end FinePartition.PQ

end Grassmann.Pseudorandom
