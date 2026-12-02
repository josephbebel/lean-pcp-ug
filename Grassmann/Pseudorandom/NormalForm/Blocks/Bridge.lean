import Grassmann.Pseudorandom.NormalForm.FirstThree
import Grassmann.Pseudorandom.AppendixA.A2.SevenBlockFamilyA1Only
import Grassmann.Pseudorandom.FinePartition.NormalForm

/-!
# Form-(18) variables and the named blocks of TR18-006 §5.3–5.5

This file belongs to §§5.2–5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), the normal form for the four matrices `M₁, …, M₄`. The
§5.2 form-(18) construction (`NormalForm.FirstThree`) combines the first three
row-spaces `M₁, M₂, M₃` of the four-wise tuple into a single variable family

```
Form18FullVariableIndex = α ⊕ ((v ⊕ ((p ⊕ u) ⊕ (q ⊕ w))) ⊕ (Y ⊕ Z))
```

(`NormalForm.FirstThree.CoreTailFullVariableIndex A B C α`) where, in the paper's
notation of (18):

* `α` indexes the `a`-pivots (the complement of `M₃ ∩ (M₁ ⊔ M₂)` inside `M₃`),
* `v` indexes the shared core `M₁ ∩ M₂` coordinates,
* the left `(p, u)` index the mixed/pure form-(18) coordinates of `M₁` outside `M₂`,
* the right `(q, w)` index the mixed/pure form-(18) coordinates of `M₂` outside `M₁`,
* `Y, Z` index the independent `y, z` tails of `M₁, M₂`.

Sections 5.3–5.5 of TR18-006 then classify these coordinates, with respect to
the fourth row-space `W = rowspan(M₄)`, into the named blocks

* `Σ₁..Σ₄`: the `a`-pivot partition (Lemma A.2 of the paper's Appendix A, the `a`/`y`/`z`
  seven-block normal form of `W` modulo `(v,p,u,q,w)`, whose blocks are the families
  `A₁, …, A₇` of basis (19)),
* `Φ₅, Φ₆` / `Ψ₇`: the `y` / `z` tail partition (same Lemma A.2),
* `Δ₀, Δ₁, …, Δ_m, Ω₁, Ω₂`: the `p`/`q`-pivot partition (Lemma A.3,
  the graph/pure-`Q` normal form of `W ∩ Span(p, q)`).

This file transfers the Lemma A.2 seven-block
classification to the form-(18) `a`-core and `Y/Z` tails, and the Lemma A.3
`Δ/Ω` classification to the form-(18) `p, q` tails. It defines the named
block counts and the index relabeling
`Form18FullVariableIndex ≃ (named-block Fin sum)` used in §5.5
(`NormalForm.BlockCount`).

## Main results

* the Lemma A.2 `Σ`-basis of the `a`-projection
  (`NormalForm.BlockBridge.exists_sigmaABasis`) and the `Σ`-partition of the
  `a`-pivot index (`NormalForm.BlockBridge.exists_sigmaPartition`);
* the Lemma A.2 `Φ`/`Ψ`-bases of the `y`/`z`-projections and the corresponding
  `Φ`/`Ψ`-partitions of the `y`/`z`-tail indices, and their matched version
  `NormalForm.BlockBridge.exists_matchedPartition` with common block counts;
* the Lemma A.3 coarse `Δ/Ω` role partition of the `p, q` index
  (`NormalForm.BlockBridge.exists_deltaOmegaPartition`), read off the
  fine-block normal form, which needs no extra hypotheses;
* the named-block relabeling of the whole variable index
  `NormalForm.BlockBridge.namedBlockEquiv` (the `v`/mixed/pure blocks pass through
  unchanged) and the corresponding cardinality identity
  `NormalForm.BlockBridge.namedBlockCard`.

The partition equivalences take the §5.2 form-(18) projection bases as inputs
(the construction's own coordinate bases) and reindex them
against the Appendix block bases via `Module.Basis.indexEquiv`.

Two steps are not in this file: the fine stratification
`Δ₀ | Δ₁ | Δ_{[2:m]}` and `Ω₁ | Ω₂` inside the coarse `Δ/Ω` split is the
Lemma A.3 triangular normal form (`FinePartition.exists_triangularNormalForm`), and the
assembly in §5.5 of these partitions into the index `CleanKAmbientSplitIndex` of
basis (26) (the regrouping by the Step 2 split of `A₇`, the Step 3 split of `A₁₁`, and the
`u_Γ̄` block) is in `NormalForm.BlockCount`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Module

variable {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]

/-! ## The form-(18) component index types -/

/-- The form-(18) `a`-pivot index: the complement of `M₃ ∩ (M₁ ⊔ M₂)` inside
`M₃`, presented as a basis index `α`.  Section 5.3 (Lemma A.2) partitions
this into `Σ₁ ∪ Σ₂ ∪ Σ₃ ∪ Σ₄`. -/
abbrev NormalForm.BlockBridge.AIndex (α : Type*) : Type _ := α

/-- The form-(18) `v` index: the shared core `M₁ ∩ M₂` coordinates.  This block
is passed through unchanged into the named coordinates (the paper's `v`). -/
abbrev NormalForm.BlockBridge.VIndex (A B C : Submodule K E) : Type _ :=
  Basis.ofVectorSpaceIndex K
    ↥(NormalForm.FirstThree.firstInteractiveCore A B C ⊓
      NormalForm.FirstThree.secondInteractiveCore A B C)

/-- The form-(18) left-mixed `p` index (the `M₁`-side graph coordinate of the
mixed complement). -/
abbrev NormalForm.BlockBridge.MixedLeftIndex (A B C : Submodule K E) : Type _ :=
  Basis.ofVectorSpaceIndex K
    (productFstRange
      (ThreeRowNormalForm.mixedComplement (NormalForm.FirstThree.firstInteractiveCore A B C)
        (NormalForm.FirstThree.secondInteractiveCore A B C) C))

/-- The form-(18) left-pure `u` index. -/
abbrev NormalForm.BlockBridge.PureLeftIndex (A B C : Submodule K E) : Type _ :=
  Basis.ofVectorSpaceIndex K
    (productPureLeftCoord
      (quotientByInfThirdPairCoordinates
        (NormalForm.FirstThree.firstInteractiveCore A B C)
        (NormalForm.FirstThree.secondInteractiveCore A B C) C))

/-- The form-(18) right-mixed `q` index (the `M₂`-side graph coordinate of the
mixed complement, matched index with the left mixed block). -/
abbrev NormalForm.BlockBridge.MixedRightIndex (A B C : Submodule K E) : Type _ :=
  Basis.ofVectorSpaceIndex K
    (productFstRange
      (ThreeRowNormalForm.mixedComplement (NormalForm.FirstThree.firstInteractiveCore A B C)
        (NormalForm.FirstThree.secondInteractiveCore A B C) C))

/-- The form-(18) right-pure `w` index. -/
abbrev NormalForm.BlockBridge.PureRightIndex (A B C : Submodule K E) : Type _ :=
  Basis.ofVectorSpaceIndex K
    (productPureRightCoord
      (quotientByInfThirdPairCoordinates
        (NormalForm.FirstThree.firstInteractiveCore A B C)
        (NormalForm.FirstThree.secondInteractiveCore A B C) C))

/-- The form-(18) `y` tail index. -/
abbrev NormalForm.BlockBridge.YIndex (A B C : Submodule K E) : Type _ :=
  NormalForm.FirstThree.FirstTailIndex A B C

/-- The form-(18) `z` tail index. -/
abbrev NormalForm.BlockBridge.ZIndex (A B C : Submodule K E) : Type _ :=
  NormalForm.FirstThree.SecondTailIndex A B C

/-! ## Structural unfolding of the form-(18) full variable index

The form-(18) full variable index unfolds, by definition, into the displayed
seven-component sum. This is a definitional relabeling; the
classification into the named blocks is built on top of it below. -/

/--
The form-(18) full variable index splits, definitionally, into the seven
displayed components `α, v, p_L, u, p_R, w, (Y ⊕ Z)` (here `p_R` is the paper's `q`).

This is a pure rearrangement of sums (`Equiv.refl`, no geometry) that exposes each of the
form-(18) coordinate families as a named summand, so that the Lemma A.2/Lemma A.3
classifications can be applied componentwise.
-/
def NormalForm.BlockBridge.componentEquiv (A B C : Submodule K E) (α : Type*) :
    NormalForm.FirstThree.CoreTailFullVariableIndex A B C α ≃
      α ⊕
        ((NormalForm.BlockBridge.VIndex A B C ⊕
            ((NormalForm.BlockBridge.MixedLeftIndex A B C ⊕
                NormalForm.BlockBridge.PureLeftIndex A B C) ⊕
              (NormalForm.BlockBridge.MixedRightIndex A B C ⊕
                NormalForm.BlockBridge.PureRightIndex A B C))) ⊕
          (NormalForm.BlockBridge.YIndex A B C ⊕ NormalForm.BlockBridge.ZIndex A B C)) :=
  Equiv.refl _

/-! ## Lemma A.2 classification of the `a`-core and `Y/Z` tails → Σ/Φ/Ψ

Paper §5.3 (Lemma 5.2) pretends `v = p = u = q = w = 0` and applies Appendix
Lemma A.2 to the quotiented fourth row-space `W ⊆ A ⊕ Y ⊕ Z`, where `A = Span(a)`
is the `a`-pivot span.  This partitions the `a`-pivots into `Σ₁ ∪ Σ₂ ∪ Σ₃ ∪ Σ₄`,
the `y`-tail into `Φ₁ ∪ Φ₂ ∪ Φ₅ ∪ Φ₆`, and the `z`-tail into
`Ψ₁ ∪ Ψ₃ ∪ Ψ₅ ∪ Ψ₇`. -/

/-! ## The `Ψ₇` z-tail as a submodule (the domain of the §5.5 Step 2 graph map)

The seven-block normal form `AppendixA2.exists_fin_sevenBlockFamily` produces
the vectors `z₇ : Fin n₇ → Z₀` of the family `A₇ = {z_k : k ∈ Ψ₇}`, but the matched partition
keeps only the count `n₇` (the last `Fin n₇` summand of `m.zEquiv`). The §5.5
Step-2 graph-rank split of A₇ needs the `Ψ₇` z-tail as the domain of a graph map
`f : Span(z_{Ψ₇}) → Span(p_{Δ₀})` with `finrank(domain) = |Ψ₇| = n₇`.

The lemma below keeps those `z₇` vectors: it returns, alongside the seven block
counts, the submodule `Z₇ = Span(z₇) ⊆ Z₀` together with the proof
`finrank Z₇ = n₇` (`z₇` is linearly independent as a sub-family of the Lemma A.2
`Z`-family, so its span has dimension equal to the block size). -/

/--
The `Ψ₇` z-tail submodule (the domain of the §5.5 Step 2 graph map).

One application of the Lemma A.2 seven-block normal form gives the `z₇` vectors of the
`A₇` block. This theorem returns their span `Z₇ = Span(z₇) ⊆ Z₀` as a
submodule with `finrank Z₇ = n₇`, so the `Ψ₇` z-tail is available as a space
of the correct dimension, not only as a count: it is the domain on which the §5.5 Step-2
graph map `σ(p_{Δ₀})` is defined.
-/
theorem NormalForm.BlockBridge.exists_psi7ZTailSpace
    {α Y₀ Z₀ : Type*}
    [AddCommGroup α] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K α] [Module K Y₀] [Module K Z₀]
    (W : Submodule K (ThreeWayProduct α Y₀ Z₀)) [Module.Finite K ↥W] :
    ∃ n₇ : ℕ,
      ∃ z₇ : Fin n₇ → Z₀,
        LinearIndependent K z₇ ∧
          Module.finrank K ↥(Submodule.span K (Set.range z₇)) = n₇ := by
  classical
  obtain ⟨_n₁, _n₂, _n₃, _n₄, _n₅, _n₆, n₇, a₁, y₁, z₁, a₂, y₂, a₃, z₃, a₄, σ₄,
    y₅, z₅, y₆, z₇, _hA, _hY, hZ, _hσ, _hspan⟩ :=
    AppendixA2.exists_fin_sevenBlockFamily (K := K) W
  -- Extract `LinearIndependent K z₇` from the Lemma A.2 `Z`-family independence by
  -- composing with the `Sum.inr` embedding of the last block (the family `A₇`).
  have hZ7 : LinearIndependent K z₇ := by
    have hsub := hZ.comp (fun i => Sum.inr i)
      (fun i j hij => Sum.inr.inj hij)
    have hfun :
        AppendixA2.zFamily z₁ z₃ z₅ z₇ ∘ (fun i => Sum.inr i) = z₇ := rfl
    rwa [hfun] at hsub
  refine ⟨n₇, z₇, hZ7, ?_⟩
  rw [finrank_span_of_linearIndependent z₇ hZ7]
  simp

/-! ## Lemma A.3 classification of the `p, q` tails → Δ/Ω

Paper §5.4 (Lemmas 5.3–5.4) further pretends `v = u = w = 0` and applies
Lemma A.3 to `W' = rowspan(M₄) ∩ Span(p, q) ⊆ P ⊕ Q`.  This partitions
the matched index `{1, …, n} = Δ₀ ∪ Δ₁ ∪ ⋯ ∪ Δ_m ∪ Ω₁ ∪ Ω₂` and yields the
displayed `σ`-graph blocks `A₈, A₉ = B₂ ∪ ⋯ ∪ B_m, A₁₀, A₁₁`. -/

/-! ## The named-block `Fin`-sum and the classification of the variable index

The §5.5 construction (`NormalForm.BlockCount`) needs the
form-(18) full variable index relabeled as a sum of `Fin`-blocks, one per
named Σ/Φ/Ψ/Δ/Ω block of paper (18)–(19). We assemble that target here and
state the classification `Equiv`.

The `a`-pivot index `α` splits (Lemma A.2, applied to `W ⊆ A ⊕ Y ⊕ Z`)
into `Σ₁ ⊕ Σ₂ ⊕ Σ₃ ⊕ Σ₄`; the `y`-tail `Y` splits into
`Φ₁ ⊕ Φ₂ ⊕ Φ₅ ⊕ Φ₆`; the `z`-tail `Z` splits into
`Ψ₁ ⊕ Ψ₃ ⊕ Ψ₅ ⊕ Ψ₇`. The `v, p_L, u, p_R, w` blocks pass through unchanged. -/

/--
The named-Σ partition of the form-(18) `a`-pivot index.

It consists of the four `Σᵢ` block counts together with an `Equiv`
`α ≃ Σ₁ ⊕ Σ₂ ⊕ Σ₃ ⊕ Σ₄` placing each `a`-pivot in its Lemma A.2 block. This records
the Lemma A.2 observation that the
`a`-pivots are disjointly covered by the four `Σ`-blocks.
-/
structure NormalForm.BlockBridge.SigmaPartition (α : Type*) where
  /-- `|Σ₁|`. -/
  sigma1 : ℕ
  /-- `|Σ₂|`. -/
  sigma2 : ℕ
  /-- `|Σ₃|`. -/
  sigma3 : ℕ
  /-- `|Σ₄|`. -/
  sigma4 : ℕ
  /-- The Lemma A.2 relabeling of the `a`-pivots into the four `Σ`-blocks. -/
  equiv : α ≃ (((Fin sigma1 ⊕ Fin sigma2) ⊕ Fin sigma3) ⊕ Fin sigma4)

/--
The named-Φ partition of the form-(18) `y`-tail index `Y`, with the four `Φ`
block counts and the Lemma A.2 relabeling `Y ≃ Φ₁ ⊕ Φ₂ ⊕ Φ₅ ⊕ Φ₆`.
-/
structure NormalForm.BlockBridge.PhiPartition (Y : Type*) where
  /-- `|Φ₁|`. -/
  phi1 : ℕ
  /-- `|Φ₂|`. -/
  phi2 : ℕ
  /-- `|Φ₅|`. -/
  phi5 : ℕ
  /-- `|Φ₆|`. -/
  phi6 : ℕ
  /-- The Lemma A.2 relabeling of the `y`-tail into the four `Φ`-blocks. -/
  equiv : Y ≃ (((Fin phi1 ⊕ Fin phi2) ⊕ Fin phi5) ⊕ Fin phi6)

/--
The named-Ψ partition of the form-(18) `z`-tail index `Z`, with the four `Ψ`
block counts and the Lemma A.2 relabeling `Z ≃ Ψ₁ ⊕ Ψ₃ ⊕ Ψ₅ ⊕ Ψ₇`.
-/
structure NormalForm.BlockBridge.PsiPartition (Z : Type*) where
  /-- `|Ψ₁|`. -/
  psi1 : ℕ
  /-- `|Ψ₃|`. -/
  psi3 : ℕ
  /-- `|Ψ₅|`. -/
  psi5 : ℕ
  /-- `|Ψ₇|`. -/
  psi7 : ℕ
  /-- The Lemma A.2 relabeling of the `z`-tail into the four `Ψ`-blocks. -/
  equiv : Z ≃ (((Fin psi1 ⊕ Fin psi3) ⊕ Fin psi5) ⊕ Fin psi7)

/--
Lemma A.2 Σ-basis of the form-(18) `a`-projection (paper §5.3).

The `a`-projection `threeWayAImage W` of the fourth row-space has a
`Module.Basis` indexed by the four-block `Σ`-sum `Σ₁ ⊕ Σ₂ ⊕ Σ₃ ⊕ Σ₄`: the
Lemma A.2 `a`-family `a₁, a₂, a₃, a₄` is linearly independent (by the
seven-block normal form) and spans the `a`-projection (the seven-block family
spans `W`, whose `A`-projection is `Span(a₁..a₄)`).

This is the main step of the `Σ`-classification of the `a`-pivots.
-/
theorem NormalForm.BlockBridge.exists_sigmaABasis
    {α Y₀ Z₀ : Type*}
    [AddCommGroup α] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K α] [Module K Y₀] [Module K Z₀]
    (W : Submodule K (ThreeWayProduct α Y₀ Z₀)) [Module.Finite K ↥W] :
    ∃ n₁ n₂ n₃ n₄ : ℕ,
      Nonempty
        (Module.Basis ((((Fin n₁ ⊕ Fin n₂) ⊕ Fin n₃) ⊕ Fin n₄)) K
          (threeWayAImage W)) := by
  classical
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, a₁, y₁, z₁, a₂, y₂, a₃, z₃, a₄, σ₄,
    y₅, z₅, y₆, z₇, hA, _hY, _hZ, _hσ, hspan⟩ :=
    AppendixA2.exists_fin_sevenBlockFamily (K := K) W
  -- The `a`-family spans the `A`-projection of `W`.
  have hAspan :
      Submodule.span K (Set.range (AppendixA2.aFamily a₁ a₂ a₃ a₄)) =
        threeWayAImage W := by
    have hmap := map_span_AppendixA2.sevenBlockFamily_threeWayA
      (R := K) a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇
    rw [hspan] at hmap
    exact hmap.symm
  exact ⟨n₁, n₂, n₃, n₄,
    ⟨(linearIndependentSpanBasis (AppendixA2.aFamily a₁ a₂ a₃ a₄) hA).map
      (LinearEquiv.ofEq _ _ hAspan)⟩⟩

/--
Lemma A.2 Σ-partition of the form-(18) `a`-pivot index (paper §5.3).

Given the fourth row-space `W` and the `a`-pivot index `ρ` *presented as a basis
of the `a`-projection* `threeWayAImage W` (the §5.2 form-(18) `a`-coordinate
basis, an input rather than a Lemma A.2 output), the Lemma A.2
`a`-family Σ-basis `NormalForm.BlockBridge.exists_sigmaABasis` and the invariant
basis number for `K` give the relabeling `ρ ≃ Σ₁ ⊕ Σ₂ ⊕ Σ₃ ⊕ Σ₄`, i.e. a
`NormalForm.BlockBridge.SigmaPartition` of `ρ`.

This is the `Σ`-classification of the `a`-pivots: the `a`-pivot
basis and the Lemma A.2 Σ-basis are two bases of the same space `threeWayAImage W`,
hence equinumerous block-by-block via `Module.Basis.indexEquiv`.
-/
theorem NormalForm.BlockBridge.exists_sigmaPartition
    {α Y₀ Z₀ : Type w} {ρ : Type w} [Fintype ρ]
    [AddCommGroup α] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K α] [Module K Y₀] [Module K Z₀]
    (W : Submodule K (ThreeWayProduct α Y₀ Z₀)) [Module.Finite K ↥W]
    (aBasis : Module.Basis ρ K (threeWayAImage W)) :
    Nonempty (NormalForm.BlockBridge.SigmaPartition ρ) := by
  classical
  obtain ⟨n₁, n₂, n₃, n₄, ⟨sigmaBasis⟩⟩ :=
    NormalForm.BlockBridge.exists_sigmaABasis (K := K) W
  refine ⟨⟨n₁, n₂, n₃, n₄, ?_⟩⟩
  exact aBasis.indexEquiv sigmaBasis

/--
Lemma A.2 Φ-basis of the form-(18) `y`-projection (paper §5.3).

The `y`-projection `W.map threeWayY` of the fourth row-space has a `Module.Basis`
indexed by the four-block `Φ`-sum `Φ₁ ⊕ Φ₂ ⊕ Φ₅ ⊕ Φ₆`: the Lemma A.2
`y`-family `y₁, y₂, y₅, y₆` is linearly independent and (using the Lemma A.2 condition
`σ₄ i ∈ Span(y₁, y₅)`) spans the `y`-projection.
-/
theorem NormalForm.BlockBridge.exists_phiYBasis
    {α Y₀ Z₀ : Type*}
    [AddCommGroup α] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K α] [Module K Y₀] [Module K Z₀]
    (W : Submodule K (ThreeWayProduct α Y₀ Z₀)) [Module.Finite K ↥W] :
    ∃ n₁ n₂ n₅ n₆ : ℕ,
      Nonempty
        (Module.Basis ((((Fin n₁ ⊕ Fin n₂) ⊕ Fin n₅) ⊕ Fin n₆)) K
          (W.map (threeWayY (R := K) (A := α) (Y := Y₀) (Z := Z₀)))) := by
  classical
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, a₁, y₁, z₁, a₂, y₂, a₃, z₃, a₄, σ₄,
    y₅, z₅, y₆, z₇, _hA, hY, _hZ, hσ, hspan⟩ :=
    AppendixA2.exists_fin_sevenBlockFamily (K := K) W
  have hYspan :
      Submodule.span K (Set.range (AppendixA2.yFamily y₁ y₂ y₅ y₆)) =
        W.map (threeWayY (R := K) (A := α) (Y := Y₀) (Z := Z₀)) := by
    have hmap := map_span_AppendixA2.sevenBlockFamily_threeWayY_of_sigma_mem
      (R := K) a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇ hσ
    rw [hspan] at hmap
    exact hmap.symm
  exact ⟨n₁, n₂, n₅, n₆,
    ⟨(linearIndependentSpanBasis (AppendixA2.yFamily y₁ y₂ y₅ y₆) hY).map
      (LinearEquiv.ofEq _ _ hYspan)⟩⟩

/--
Lemma A.2 Ψ-basis of the form-(18) `z`-projection (paper §5.3).

The `z`-projection `W.map threeWayZ` of the fourth row-space has a `Module.Basis`
indexed by the four-block `Ψ`-sum `Ψ₁ ⊕ Ψ₃ ⊕ Ψ₅ ⊕ Ψ₇`: the Lemma A.2
`z`-family `z₁, z₃, z₅, z₇` is linearly independent and spans the `z`-projection.
-/
theorem NormalForm.BlockBridge.exists_psiZBasis
    {α Y₀ Z₀ : Type*}
    [AddCommGroup α] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K α] [Module K Y₀] [Module K Z₀]
    (W : Submodule K (ThreeWayProduct α Y₀ Z₀)) [Module.Finite K ↥W] :
    ∃ n₁ n₃ n₅ n₇ : ℕ,
      Nonempty
        (Module.Basis ((((Fin n₁ ⊕ Fin n₃) ⊕ Fin n₅) ⊕ Fin n₇)) K
          (W.map (threeWayZ (R := K) (A := α) (Y := Y₀) (Z := Z₀)))) := by
  classical
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, a₁, y₁, z₁, a₂, y₂, a₃, z₃, a₄, σ₄,
    y₅, z₅, y₆, z₇, _hA, _hY, hZ, _hσ, hspan⟩ :=
    AppendixA2.exists_fin_sevenBlockFamily (K := K) W
  have hZspan :
      Submodule.span K (Set.range (AppendixA2.zFamily z₁ z₃ z₅ z₇)) =
        W.map (threeWayZ (R := K) (A := α) (Y := Y₀) (Z := Z₀)) := by
    have hmap := map_span_AppendixA2.sevenBlockFamily_threeWayZ
      (R := K) a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇
    rw [hspan] at hmap
    exact hmap.symm
  exact ⟨n₁, n₃, n₅, n₇,
    ⟨(linearIndependentSpanBasis (AppendixA2.zFamily z₁ z₃ z₅ z₇) hZ).map
      (LinearEquiv.ofEq _ _ hZspan)⟩⟩

/--
Lemma A.2 Φ-partition of the form-(18) `y`-tail index (paper §5.3).

Given the `y`-tail index `ρ` presented as a basis of the `y`-projection
`W.map threeWayY`, the Lemma A.2 Φ-basis gives `ρ ≃ Φ₁ ⊕ Φ₂ ⊕ Φ₅ ⊕ Φ₆`.
-/
theorem NormalForm.BlockBridge.exists_phiPartition
    {α Y₀ Z₀ : Type w} {ρ : Type w} [Fintype ρ]
    [AddCommGroup α] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K α] [Module K Y₀] [Module K Z₀]
    (W : Submodule K (ThreeWayProduct α Y₀ Z₀)) [Module.Finite K ↥W]
    (yBasis :
      Module.Basis ρ K (W.map (threeWayY (R := K) (A := α) (Y := Y₀) (Z := Z₀)))) :
    Nonempty (NormalForm.BlockBridge.PhiPartition ρ) := by
  classical
  obtain ⟨n₁, n₂, n₅, n₆, ⟨phiBasis⟩⟩ :=
    NormalForm.BlockBridge.exists_phiYBasis (K := K) W
  refine ⟨⟨n₁, n₂, n₅, n₆, ?_⟩⟩
  exact yBasis.indexEquiv phiBasis

/--
Lemma A.2 Ψ-partition of the form-(18) `z`-tail index (paper §5.3).

Given the `z`-tail index `ρ` presented as a basis of the `z`-projection
`W.map threeWayZ`, the Lemma A.2 Ψ-basis gives `ρ ≃ Ψ₁ ⊕ Ψ₃ ⊕ Ψ₅ ⊕ Ψ₇`.
-/
theorem NormalForm.BlockBridge.exists_psiPartition
    {α Y₀ Z₀ : Type w} {ρ : Type w} [Fintype ρ]
    [AddCommGroup α] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K α] [Module K Y₀] [Module K Z₀]
    (W : Submodule K (ThreeWayProduct α Y₀ Z₀)) [Module.Finite K ↥W]
    (zBasis :
      Module.Basis ρ K (W.map (threeWayZ (R := K) (A := α) (Y := Y₀) (Z := Z₀)))) :
    Nonempty (NormalForm.BlockBridge.PsiPartition ρ) := by
  classical
  obtain ⟨n₁, n₃, n₅, n₇, ⟨psiBasis⟩⟩ :=
    NormalForm.BlockBridge.exists_psiZBasis (K := K) W
  refine ⟨⟨n₁, n₃, n₅, n₇, ?_⟩⟩
  exact zBasis.indexEquiv psiBasis

/-! ## Matched Σ/Φ/Ψ seven-block partition (shared block counts)

The three partitions `Σ`, `Φ`, `Ψ` above are each obtained from an independent
choice of the Lemma A.2 seven-block normal form, so on their own they give
no relation between the `Σᵢ` block counts and the matched `Φⱼ`/`Ψₖ` tail counts.
The paper's eq. (26) display, however, requires such matchings: each
`a`-pivot block `Σ₁` carries a matched `y₁` (`Φ₁`) and `z₁` (`Ψ₁`) of the same
size, `Σ₂` a matched `y₂` (`Φ₂`), `Σ₃` a matched `z₃` (`Ψ₃`), and the tail blocks
`Φ₅`/`Ψ₅` have equal size as well.

These matchings are geometric, and they are already present inside a
single seven-block normal form `AppendixA2.exists_fin_sevenBlockFamily`: there
the families `a₁, y₁, z₁` are all indexed by one common `Fin n₁`, `a₂, y₂` by
`Fin n₂`, `a₃, z₃` by `Fin n₃`, and `y₅, z₅` by `Fin n₅`. The matched partition
below uses one seven-block normal form for all three `indexEquiv`s, so the
block counts `n₁..n₇` are common to the `Σ`, `Φ`, and `Ψ` relabelings. -/

/--
The matched seven-block Σ/Φ/Ψ partition of the form-(18) `a`/`y`/`z` indices.

It consists of a single block-count vector `n₁..n₇` (from one Lemma A.2
seven-block normal form) together with the `a`-pivot, `y`-tail, and `z`-tail
relabelings expressed against these common counts:

* `aEquiv : α ≃ Σ₁ ⊕ Σ₂ ⊕ Σ₃ ⊕ Σ₄` with `(Σ₁,Σ₂,Σ₃,Σ₄) = (n₁,n₂,n₃,n₄)`,
* `yEquiv : Y ≃ Φ₁ ⊕ Φ₂ ⊕ Φ₅ ⊕ Φ₆` with `(Φ₁,Φ₂,Φ₅,Φ₆) = (n₁,n₂,n₅,n₆)`,
* `zEquiv : Z ≃ Ψ₁ ⊕ Ψ₃ ⊕ Ψ₅ ⊕ Ψ₇` with `(Ψ₁,Ψ₃,Ψ₅,Ψ₇) = (n₁,n₃,n₅,n₇)`.

The y/z-tail size matchings of eq. (26) (`Φ₁ = Σ₁ = Ψ₁`, `Φ₂ = Σ₂`, `Ψ₃ = Σ₃`,
`Φ₅ = Ψ₅`) therefore hold definitionally in this structure: each side reads the
same `nᵢ`.
-/
structure NormalForm.BlockBridge.MatchedPartition (α Y Z : Type*) where
  /-- `|Σ₁| = |Φ₁| = |Ψ₁|` (the matched `a₁/y₁/z₁` block). -/
  n1 : ℕ
  /-- `|Σ₂| = |Φ₂|` (the matched `a₂/y₂` block). -/
  n2 : ℕ
  /-- `|Σ₃| = |Ψ₃|` (the matched `a₃/z₃` block). -/
  n3 : ℕ
  /-- `|Σ₄|` (the pure `a₄` block). -/
  n4 : ℕ
  /-- `|Φ₅| = |Ψ₅|` (the matched `y₅/z₅` tail block). -/
  n5 : ℕ
  /-- `|Φ₆|` (the pure `y₆` tail block). -/
  n6 : ℕ
  /-- `|Ψ₇|` (the pure `z₇` tail block). -/
  n7 : ℕ
  /-- The Σ-relabeling of the `a`-pivots, at the shared counts. -/
  aEquiv : α ≃ (((Fin n1 ⊕ Fin n2) ⊕ Fin n3) ⊕ Fin n4)
  /-- The Φ-relabeling of the `y`-tail, at the shared counts. -/
  yEquiv : Y ≃ (((Fin n1 ⊕ Fin n2) ⊕ Fin n5) ⊕ Fin n6)
  /-- The Ψ-relabeling of the `z`-tail, at the shared counts. -/
  zEquiv : Z ≃ (((Fin n1 ⊕ Fin n3) ⊕ Fin n5) ⊕ Fin n7)

/--
Matched Lemma A.2 Σ/Φ/Ψ bases from one seven-block normal form.

One application of the Lemma A.2 seven-block normal form gives, simultaneously, the
`Σ`-basis of the `a`-projection, the `Φ`-basis of the `y`-projection, and the `Ψ`-basis of
the `z`-projection, all indexed by the same block counts `n₁..n₇`. This is
the matched refinement of `NormalForm.BlockBridge.exists_sigmaABasis`/`_phiYBasis`/
`_psiZBasis` (which each choose an independent seven-block normal form).
-/
theorem NormalForm.BlockBridge.exists_matchedSigmaPhiPsiBases
    {α Y₀ Z₀ : Type*}
    [AddCommGroup α] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K α] [Module K Y₀] [Module K Z₀]
    (W : Submodule K (ThreeWayProduct α Y₀ Z₀)) [Module.Finite K ↥W] :
    ∃ n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ,
      Nonempty
          (Module.Basis ((((Fin n₁ ⊕ Fin n₂) ⊕ Fin n₃) ⊕ Fin n₄)) K
            (threeWayAImage W)) ∧
        Nonempty
          (Module.Basis ((((Fin n₁ ⊕ Fin n₂) ⊕ Fin n₅) ⊕ Fin n₆)) K
            (W.map (threeWayY (R := K) (A := α) (Y := Y₀) (Z := Z₀)))) ∧
        Nonempty
          (Module.Basis ((((Fin n₁ ⊕ Fin n₃) ⊕ Fin n₅) ⊕ Fin n₇)) K
            (W.map (threeWayZ (R := K) (A := α) (Y := Y₀) (Z := Z₀)))) := by
  classical
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, a₁, y₁, z₁, a₂, y₂, a₃, z₃, a₄, σ₄,
    y₅, z₅, y₆, z₇, hA, hY, hZ, hσ, hspan⟩ :=
    AppendixA2.exists_fin_sevenBlockFamily (K := K) W
  refine ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, ?_, ?_, ?_⟩
  · -- Σ-basis of the `a`-projection.
    have hAspan :
        Submodule.span K (Set.range (AppendixA2.aFamily a₁ a₂ a₃ a₄)) =
          threeWayAImage W := by
      have hmap := map_span_AppendixA2.sevenBlockFamily_threeWayA
        (R := K) a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇
      rw [hspan] at hmap
      exact hmap.symm
    exact ⟨(linearIndependentSpanBasis (AppendixA2.aFamily a₁ a₂ a₃ a₄) hA).map
      (LinearEquiv.ofEq _ _ hAspan)⟩
  · -- Φ-basis of the `y`-projection.
    have hYspan :
        Submodule.span K (Set.range (AppendixA2.yFamily y₁ y₂ y₅ y₆)) =
          W.map (threeWayY (R := K) (A := α) (Y := Y₀) (Z := Z₀)) := by
      have hmap := map_span_AppendixA2.sevenBlockFamily_threeWayY_of_sigma_mem
        (R := K) a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇ hσ
      rw [hspan] at hmap
      exact hmap.symm
    exact ⟨(linearIndependentSpanBasis (AppendixA2.yFamily y₁ y₂ y₅ y₆) hY).map
      (LinearEquiv.ofEq _ _ hYspan)⟩
  · -- Ψ-basis of the `z`-projection.
    have hZspan :
        Submodule.span K (Set.range (AppendixA2.zFamily z₁ z₃ z₅ z₇)) =
          W.map (threeWayZ (R := K) (A := α) (Y := Y₀) (Z := Z₀)) := by
      have hmap := map_span_AppendixA2.sevenBlockFamily_threeWayZ
        (R := K) a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇
      rw [hspan] at hmap
      exact hmap.symm
    exact ⟨(linearIndependentSpanBasis (AppendixA2.zFamily z₁ z₃ z₅ z₇) hZ).map
      (LinearEquiv.ofEq _ _ hZspan)⟩

/--
Matched Σ/Φ/Ψ partition of the form-(18) `a`/`y`/`z` indices (paper §5.3,
with the eq. (26) tail matchings).

Given the form-(18) `a`-pivot/`y`-tail/`z`-tail indices presented as bases of the
`a`/`y`/`z`-projections of the fourth row-space `W`, the matched seven-block
normal form reindexes all three against the same block counts `n₁..n₇`,
producing a `NormalForm.BlockBridge.MatchedPartition` in which the eq. (26) tail size
matchings (`Φ₁ = Σ₁ = Ψ₁`, `Φ₂ = Σ₂`, `Ψ₃ = Σ₃`, `Φ₅ = Ψ₅`) are definitional.

This is the geometric fact relating the `Σ`/`Φ`/`Ψ` block
sizes that the displayed copies in eq. (26) and eq. (29) require.
-/
theorem NormalForm.BlockBridge.exists_matchedPartition
    {α Y₀ Z₀ : Type w} {ρₐ ρ_Y ρ_Z : Type w} [Fintype ρₐ] [Fintype ρ_Y] [Fintype ρ_Z]
    [AddCommGroup α] [AddCommGroup Y₀] [AddCommGroup Z₀]
    [Module K α] [Module K Y₀] [Module K Z₀]
    (W : Submodule K (ThreeWayProduct α Y₀ Z₀)) [Module.Finite K ↥W]
    (aBasis : Module.Basis ρₐ K (threeWayAImage W))
    (yBasis :
      Module.Basis ρ_Y K (W.map (threeWayY (R := K) (A := α) (Y := Y₀) (Z := Z₀))))
    (zBasis :
      Module.Basis ρ_Z K (W.map (threeWayZ (R := K) (A := α) (Y := Y₀) (Z := Z₀)))) :
    Nonempty (NormalForm.BlockBridge.MatchedPartition ρₐ ρ_Y ρ_Z) := by
  classical
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, ⟨sigmaBasis⟩, ⟨phiBasis⟩, ⟨psiBasis⟩⟩ :=
    NormalForm.BlockBridge.exists_matchedSigmaPhiPsiBases (K := K) W
  exact ⟨⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇,
    aBasis.indexEquiv sigmaBasis,
    yBasis.indexEquiv phiBasis,
    zBasis.indexEquiv psiBasis⟩⟩

/-- The Σ-partition extracted from a matched partition (counts `n₁,n₂,n₃,n₄`). -/
def NormalForm.BlockBridge.MatchedPartition.toSigma
    {α Y Z : Type*} (m : NormalForm.BlockBridge.MatchedPartition α Y Z) :
    NormalForm.BlockBridge.SigmaPartition α :=
  ⟨m.n1, m.n2, m.n3, m.n4, m.aEquiv⟩

/-- The Φ-partition extracted from a matched partition (counts `n₁,n₂,n₅,n₆`). -/
def NormalForm.BlockBridge.MatchedPartition.toPhi
    {α Y Z : Type*} (m : NormalForm.BlockBridge.MatchedPartition α Y Z) :
    NormalForm.BlockBridge.PhiPartition Y :=
  ⟨m.n1, m.n2, m.n5, m.n6, m.yEquiv⟩

/-- The Ψ-partition extracted from a matched partition (counts `n₁,n₃,n₅,n₇`). -/
def NormalForm.BlockBridge.MatchedPartition.toPsi
    {α Y Z : Type*} (m : NormalForm.BlockBridge.MatchedPartition α Y Z) :
    NormalForm.BlockBridge.PsiPartition Z :=
  ⟨m.n1, m.n3, m.n5, m.n7, m.zEquiv⟩

@[simp] theorem NormalForm.BlockBridge.MatchedPartition.toSigma_sigma1
    {α Y Z : Type*} (m : NormalForm.BlockBridge.MatchedPartition α Y Z) :
    m.toSigma.sigma1 = m.n1 := rfl

@[simp] theorem NormalForm.BlockBridge.MatchedPartition.toSigma_sigma2
    {α Y Z : Type*} (m : NormalForm.BlockBridge.MatchedPartition α Y Z) :
    m.toSigma.sigma2 = m.n2 := rfl

@[simp] theorem NormalForm.BlockBridge.MatchedPartition.toSigma_sigma3
    {α Y Z : Type*} (m : NormalForm.BlockBridge.MatchedPartition α Y Z) :
    m.toSigma.sigma3 = m.n3 := rfl

@[simp] theorem NormalForm.BlockBridge.MatchedPartition.toSigma_sigma4
    {α Y Z : Type*} (m : NormalForm.BlockBridge.MatchedPartition α Y Z) :
    m.toSigma.sigma4 = m.n4 := rfl

@[simp] theorem NormalForm.BlockBridge.MatchedPartition.toPhi_phi1
    {α Y Z : Type*} (m : NormalForm.BlockBridge.MatchedPartition α Y Z) :
    m.toPhi.phi1 = m.n1 := rfl

@[simp] theorem NormalForm.BlockBridge.MatchedPartition.toPhi_phi2
    {α Y Z : Type*} (m : NormalForm.BlockBridge.MatchedPartition α Y Z) :
    m.toPhi.phi2 = m.n2 := rfl

@[simp] theorem NormalForm.BlockBridge.MatchedPartition.toPhi_phi5
    {α Y Z : Type*} (m : NormalForm.BlockBridge.MatchedPartition α Y Z) :
    m.toPhi.phi5 = m.n5 := rfl

@[simp] theorem NormalForm.BlockBridge.MatchedPartition.toPhi_phi6
    {α Y Z : Type*} (m : NormalForm.BlockBridge.MatchedPartition α Y Z) :
    m.toPhi.phi6 = m.n6 := rfl

@[simp] theorem NormalForm.BlockBridge.MatchedPartition.toPsi_psi1
    {α Y Z : Type*} (m : NormalForm.BlockBridge.MatchedPartition α Y Z) :
    m.toPsi.psi1 = m.n1 := rfl

@[simp] theorem NormalForm.BlockBridge.MatchedPartition.toPsi_psi3
    {α Y Z : Type*} (m : NormalForm.BlockBridge.MatchedPartition α Y Z) :
    m.toPsi.psi3 = m.n3 := rfl

@[simp] theorem NormalForm.BlockBridge.MatchedPartition.toPsi_psi5
    {α Y Z : Type*} (m : NormalForm.BlockBridge.MatchedPartition α Y Z) :
    m.toPsi.psi5 = m.n5 := rfl

@[simp] theorem NormalForm.BlockBridge.MatchedPartition.toPsi_psi7
    {α Y Z : Type*} (m : NormalForm.BlockBridge.MatchedPartition α Y Z) :
    m.toPsi.psi7 = m.n7 := rfl

/-! ## Lemma A.3 Δ/Ω partition of the form-(18) `p, q` index -/

/--
The coarse named-Δ/Ω partition of a Lemma A.3 `p, q` basis index.

It consists of the total `Δ`-count (P-fresh coordinates: the paper's
`Δ₀ ∪ Δ₁ ∪ ⋯ ∪ Δ_m`) and the total `Ω`-count (Q-fresh coordinates: `Ω₁ ∪ Ω₂`)
together with an `Equiv` `ν ≃ Δ ⊕ Ω` sorting each index by its
`P`-fresh/`Q`-fresh role (paper §5.4).

The finer stratification `Δ₀ | Δ₁ | Δ_{[2:m]}` and `Ω₁ | Ω₂` is given by
the triangular refinement `FinePartition.exists_triangularNormalForm`. The
coarse split here records only the P-fresh/Q-fresh role partition from the
fine-block normal form `FinePartition.exists_fineBlockNormalForm`, which needs no extra
hypotheses.
-/
structure NormalForm.BlockBridge.DeltaOmegaPartition (ν : Type*) where
  /-- `|Δ| = |Δ₀ ∪ ⋯ ∪ Δ_m|` (the total P-fresh count). -/
  deltaTotal : ℕ
  /-- `|Ω| = |Ω₁ ∪ Ω₂|` (the total Q-fresh count). -/
  omegaTotal : ℕ
  /-- The Lemma A.3 role-relabeling of the matched `p, q` index into
  `Δ ⊕ Ω`. -/
  equiv : ν ≃ (Fin deltaTotal ⊕ Fin omegaTotal)

/--
Lemma A.3 coarse Δ/Ω role partition of a `p, q` basis index
(paper §5.4, Lemma 5.3).

The Lemma A.3 fine-block normal form `FinePartition.exists_fineBlockNormalForm`
gives, for `W' ⊆ P × Q`, a basis indexed by `ι`, each vector tagged `P`-fresh
(`Δ`) or `Q`-fresh (`Ω`) by its block's `role`.  Splitting `ι` along that role and
counting each part yields the coarse Δ/Ω partition of `ι`.
-/
theorem NormalForm.BlockBridge.exists_deltaOmegaPartition
    {P : Type v} {Q : Type w}
    [AddCommGroup P] [AddCommGroup Q] [Module K P] [Module K Q]
    (W' : Submodule K (P × Q)) [Module.Finite K ↥W'] :
    ∃ (ι : Type (max v w)) (_B : Module.Basis ι K W'),
      Nonempty (NormalForm.BlockBridge.DeltaOmegaPartition ι) := by
  classical
  obtain ⟨ι, B, blocks, idx, _hB⟩ :=
    FinePartition.exists_fineBlockNormalForm (K := K) W'
  -- Role of each basis index: `true` = `P`-fresh (Δ), `false` = `Q`-fresh (Ω).
  let role : ι → Prop := fun i => (blocks i).role = true
  have : DecidablePred role := fun i => decEq _ _
  have : Fintype ι := FiniteDimensional.fintypeBasisIndex B
  -- Split `ι` by role and count each part.
  let δ := Fintype.card {i // role i}
  let ω := Fintype.card {i // ¬ role i}
  refine ⟨ι, B, ⟨{ deltaTotal := δ, omegaTotal := ω, equiv := ?_ }⟩⟩
  -- `ι ≃ {role} ⊕ {¬role} ≃ Fin δ ⊕ Fin ω`.
  exact (Equiv.sumCompl role).symm.trans
    (Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _))

/--
Lemma A.3 Δ/Ω index split on the canonical `Fin (finrank)` index.

The coarse Δ/Ω role partition `NormalForm.BlockBridge.exists_deltaOmegaPartition`
splits the `p, q` basis index `ι` of `W'` as `Fin δ ⊕ Fin ω`. Since `ι` is a
basis index of `W'`, `Fintype.card ι = finrank W'`, so the split transfers to
the canonical index `Fin (finrank K W')`: it relabels each fourth-row `p, q`
coordinate by its Lemma A.3 `P`-fresh (`Δ`) / `Q`-fresh (`Ω`) role.

This is the index-level form of the Lemma A.3 partition that the §5.5 assembly
uses for the intersection (`p, q`) blocks; the geometry is the role
tagging proved in `NormalForm.BlockBridge.exists_deltaOmegaPartition`.
-/
theorem NormalForm.BlockBridge.exists_deltaOmegaFinSplit
    {P : Type v} {Q : Type w}
    [AddCommGroup P] [AddCommGroup Q] [Module K P] [Module K Q]
    (W' : Submodule K (P × Q)) [Module.Finite K ↥W'] :
    ∃ δ ω : ℕ,
      Nonempty (Fin (Module.finrank K ↥W') ≃ (Fin δ ⊕ Fin ω)) := by
  classical
  obtain ⟨ι, B, ⟨part⟩⟩ := NormalForm.BlockBridge.exists_deltaOmegaPartition (K := K) W'
  have : Fintype ι := FiniteDimensional.fintypeBasisIndex B
  refine ⟨part.deltaTotal, part.omegaTotal, ⟨?_⟩⟩
  -- `Fin (finrank W') ≃ ι` (canonical basis index) then the role split.
  refine (finCongr ?_).trans ((B.indexEquiv (Module.finBasis K ↥W')).symm.trans part.equiv)
  -- `finrank W' = card ι` via the basis `B`.
  rw [Module.finrank_eq_card_basis B]

/--
Lemma A.3 Δ/Ω split transported through a `P × Q` product presentation.

Suppose a finite-dimensional `K`-space `M` admits a *product presentation*: a
linear equivalence `M ≃ₗ[K] ↥W'` onto a submodule `W'` of a product `P × Q`.
Then `M`'s canonical `Fin (finrank K M)` index splits as `Fin δ ⊕ Fin ω` by the
Lemma A.3 role partition of `W'` (`NormalForm.BlockBridge.exists_deltaOmegaFinSplit`),
transported back along the equivalence's `finrank` preservation.

This is the form the §5.5 assembly uses for the two
intersection (`p, q`) blocks: it reduces "the intersection block splits Δ/Ω" to
the §5.4 statement "the intersection block has a `P × Q` product presentation".
The geometry is entirely in the supplied product equivalence `e`; the split
itself is the Lemma A.3 partition.
-/
theorem NormalForm.BlockBridge.exists_deltaOmegaFinSplit_ofProductPresentation
    {M : Type*} [AddCommGroup M] [Module K M] [Module.Finite K M]
    {P : Type v} {Q : Type w}
    [AddCommGroup P] [AddCommGroup Q] [Module K P] [Module K Q]
    (W' : Submodule K (P × Q)) (e : M ≃ₗ[K] ↥W') :
    ∃ δ ω : ℕ,
      Nonempty (Fin (Module.finrank K M) ≃ (Fin δ ⊕ Fin ω)) := by
  classical
  have : Module.Finite K ↥W' := Module.Finite.equiv e
  obtain ⟨δ, ω, ⟨split⟩⟩ :=
    NormalForm.BlockBridge.exists_deltaOmegaFinSplit (K := K) W'
  refine ⟨δ, ω, ⟨?_⟩⟩
  -- `finrank K M = finrank K W'` via the linear equivalence `e`.
  exact (finCongr (LinearEquiv.finrank_eq e)).trans split

/-! ## Classification of the form-(18) full variable index as a named-block `Fin` sum

Assembling the Σ/Φ/Ψ (Lemma A.2) partitions with the `v, p, u, q, w` blocks gives the
relabeling of the form-(18) full variable index as a sum of named `Fin`-blocks,
matching the index type used in §5.5. The `Equiv` is stated here; the geometry is in the
partitions above. -/

/--
The relabeling of the form-(18) full variable index as the named-block `Fin`-sum.

Given `Σ/Φ/Ψ` partitions of the form-(18) `a`/`Y`/`Z` indices, the full variable index
`NormalForm.FirstThree.CoreTailFullVariableIndex A B C α` is relabeled as the displayed
named-block `Fin`-sum: the `a`-pivots become `Σ₁⊕Σ₂⊕Σ₃⊕Σ₄`, the `v`-core becomes
`Fin |v|`, the `p, u, q, w` mixed/pure blocks become `Fin`-indexed, and the `y, z`
tails become the `Φ`/`Ψ`-sums.

This is a rearrangement of sums assembled from the partition `Equiv`s (no further
geometry); the geometric content is in the given partitions.
-/
def NormalForm.BlockBridge.namedBlockEquiv
    (A B C : Submodule K E) {α : Type*}
    [Fintype (NormalForm.BlockBridge.VIndex A B C)]
    [Fintype (NormalForm.BlockBridge.MixedLeftIndex A B C)]
    [Fintype (NormalForm.BlockBridge.PureLeftIndex A B C)]
    [Fintype (NormalForm.BlockBridge.MixedRightIndex A B C)]
    [Fintype (NormalForm.BlockBridge.PureRightIndex A B C)]
    (σ : NormalForm.BlockBridge.SigmaPartition α)
    (φ : NormalForm.BlockBridge.PhiPartition (NormalForm.BlockBridge.YIndex A B C))
    (ψ : NormalForm.BlockBridge.PsiPartition (NormalForm.BlockBridge.ZIndex A B C)) :
    NormalForm.FirstThree.CoreTailFullVariableIndex A B C α ≃
      ((((Fin σ.sigma1 ⊕ Fin σ.sigma2) ⊕ Fin σ.sigma3) ⊕ Fin σ.sigma4) ⊕
        ((Fin (Fintype.card (NormalForm.BlockBridge.VIndex A B C)) ⊕
            ((Fin (Fintype.card (NormalForm.BlockBridge.MixedLeftIndex A B C)) ⊕
                Fin (Fintype.card (NormalForm.BlockBridge.PureLeftIndex A B C))) ⊕
              (Fin (Fintype.card (NormalForm.BlockBridge.MixedRightIndex A B C)) ⊕
                Fin (Fintype.card (NormalForm.BlockBridge.PureRightIndex A B C))))) ⊕
          ((((Fin φ.phi1 ⊕ Fin φ.phi2) ⊕ Fin φ.phi5) ⊕ Fin φ.phi6) ⊕
            (((Fin ψ.psi1 ⊕ Fin ψ.psi3) ⊕ Fin ψ.psi5) ⊕ Fin ψ.psi7)))) :=
  (NormalForm.BlockBridge.componentEquiv A B C α).trans
    (Equiv.sumCongr σ.equiv
      (Equiv.sumCongr
        (Equiv.sumCongr (Fintype.equivFin _)
          (Equiv.sumCongr
            (Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _))
            (Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _))))
        (Equiv.sumCongr φ.equiv ψ.equiv)))

/--
Named-block cardinality identity for the form-(18) full variable index.

The cardinality of the form-(18) full variable index is the sum of the named
block counts: the four `Σ`-blocks (the `a`-pivots), the `v`-core, the two
mixed/pure `p,u` (left) and `q,w` (right) blocks, the four `Φ`-blocks (the `y`
tail), and the four `Ψ`-blocks (the `z` tail). This is the `Fintype.card`
form of `NormalForm.BlockBridge.namedBlockEquiv`, the dimension count of
form (18).
-/
theorem NormalForm.BlockBridge.namedBlockCard
    (A B C : Submodule K E) {α : Type*} [Fintype α]
    [Fintype (NormalForm.BlockBridge.VIndex A B C)]
    [Fintype (NormalForm.BlockBridge.MixedLeftIndex A B C)]
    [Fintype (NormalForm.BlockBridge.PureLeftIndex A B C)]
    [Fintype (NormalForm.BlockBridge.MixedRightIndex A B C)]
    [Fintype (NormalForm.BlockBridge.PureRightIndex A B C)]
    [Fintype (NormalForm.BlockBridge.YIndex A B C)]
    [Fintype (NormalForm.BlockBridge.ZIndex A B C)]
    [Fintype (NormalForm.FirstThree.CoreTailFullVariableIndex A B C α)]
    (σ : NormalForm.BlockBridge.SigmaPartition α)
    (φ : NormalForm.BlockBridge.PhiPartition (NormalForm.BlockBridge.YIndex A B C))
    (ψ : NormalForm.BlockBridge.PsiPartition (NormalForm.BlockBridge.ZIndex A B C)) :
    Fintype.card (NormalForm.FirstThree.CoreTailFullVariableIndex A B C α) =
      (σ.sigma1 + σ.sigma2 + σ.sigma3 + σ.sigma4) +
        (Fintype.card (NormalForm.BlockBridge.VIndex A B C) +
          (Fintype.card (NormalForm.BlockBridge.MixedLeftIndex A B C) +
            Fintype.card (NormalForm.BlockBridge.PureLeftIndex A B C)) +
          (Fintype.card (NormalForm.BlockBridge.MixedRightIndex A B C) +
            Fintype.card (NormalForm.BlockBridge.PureRightIndex A B C))) +
        (φ.phi1 + φ.phi2 + φ.phi5 + φ.phi6) +
        (ψ.psi1 + ψ.psi3 + ψ.psi5 + ψ.psi7) := by
  classical
  have hcard :=
    Fintype.card_congr (NormalForm.BlockBridge.namedBlockEquiv A B C σ φ ψ)
  rw [hcard]
  simp only [Fintype.card_sum, Fintype.card_fin]
  ring
