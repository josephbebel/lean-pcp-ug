import Grassmann.Pseudorandom.FinePartition.Step3.RetainedBranchIndependence

/-!
# Single-copy `P,Q` index and the eq. (29) replication indices

Index-level bijections for §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006): the single-copy `P,Q` index type
`CleanKPQSingleIndex` (one index per `Δ₀'/Δ₀''/Δ₁` block), its eq. (29) replication into
the displayed `p/q/z` copies, the `A₇a` matched-index identification of §5.5 Step 2, the
Step 3 regrouping `Γ ← Γ ∪ Γ̄₀`, and the assembly of the matched `a/y/z` source blocks into
the displayed eq. (26) copies.  All of these are bijections between finite index types; no
linear algebra happens here.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Module

universe u v w x y z

variable {K : Type u} {Z : Type v} {P : Type w}
variable [Field K]
variable [AddCommGroup Z] [AddCommGroup P]
variable [Module K Z] [Module K P]

variable {ι : Type x} {κ : Type y} {τ : Type z}

namespace Fourier.NormalForm

/--
The single-copy `P,Q` index type: one index per `Δ₀'/Δ₀''/Δ₁` block.
-/
abbrev CleanKPQSingleIndex (psi7a d0Right delta1 : ℕ) :=
  (Fin psi7a ⊕ Fin d0Right) ⊕ Fin delta1

@[simp] theorem card_cleanKPQSingleIndex (psi7a d0Right delta1 : ℕ) :
    Fintype.card (CleanKPQSingleIndex psi7a d0Right delta1) =
      psi7a + d0Right + delta1 := by
  simp [CleanKPQSingleIndex]

/--
The eq. (29) multiplicity of each single-copy `P,Q` block: a `Δ₀' = Ψ7a`
block is replicated `3` times (`p₀, q₀, z₀`), and `Δ₀''`/`Δ₁` twice.
-/
def cleanKPQMultiplicity {psi7a d0Right delta1 : ℕ} :
    CleanKPQSingleIndex psi7a d0Right delta1 → ℕ
  | Sum.inl (Sum.inl _) => 3
  | Sum.inl (Sum.inr _) => 2
  | Sum.inr _ => 2

/--
The target of the eq. (29) `P,Q` replication: each single-copy
block paired with its eq. (29) copy multiplicity, in the same association
as `CleanKPQIndex`.
-/
abbrev CleanKPQReplicatedIndex (psi7a d0Right delta1 : ℕ) :=
  (Fin psi7a × Fin 3 ⊕ Fin d0Right × Fin 2) ⊕ Fin delta1 × Fin 2

/--
**Eq. (29) triple replication of `Δ₀' = Ψ7a`.**

The three `P,Q` copies of a single `Δ₀'` block (`p₀, q₀, z₀`, laid out by
`ThriceIndex psi7a`) are `Fin psi7a` paired with a `Fin 3`
copy tag.  This indexes the matched `p₀/q₀` pair together
with the graph copy `z_{Ψ7a} + p_{Δ0'}`.
-/
def cleanKPQ_psi7aReplicationEquiv (psi7a : ℕ) :
    ThriceIndex psi7a ≃ Fin psi7a × Fin 3 :=
  cleanKAYZ_sigma1ReplicationEquiv psi7a

/--
**Eq. (29) `P,Q` replication bijection.**

The multiplicity index `CleanKPQIndex` is in bijection with the disjoint union,
over the single-copy blocks, of each block paired with its eq. (29)
copy multiplicity: a `Δ₀' = Ψ7a` block has `3` copies (`p₀, q₀, z₀`), and
`Δ₀''`/`Δ₁` have `2`.

This is the replication, in §5.5 Steps 2 and 3, of each single `Δ` pivot into its displayed
`p/q/z` copies; it lets the single-copy `Δ` partition be composed with the replicated
coordinate index.
-/
def cleanKPQReplicationEquiv (psi7a d0Right delta1 : ℕ) :
    CleanKPQIndex psi7a d0Right delta1 ≃
      CleanKPQReplicatedIndex psi7a d0Right delta1 :=
  Equiv.sumCongr
    (Equiv.sumCongr (cleanKPQ_psi7aReplicationEquiv psi7a)
      (cleanKAYZ_twiceReplicationEquiv d0Right))
    (cleanKAYZ_twiceReplicationEquiv delta1)

@[simp] theorem card_cleanKPQReplicatedIndex (psi7a d0Right delta1 : ℕ) :
    Fintype.card (CleanKPQReplicatedIndex psi7a d0Right delta1) =
      cleanKPQDim psi7a d0Right delta1 := by
  simp [CleanKPQReplicatedIndex, cleanKPQDim]
  ring

/-! ## A₇a split: the matched index `|Δ₀'| = |Ψ7a|` (paper §5.5 Step 2) -/

/--
**A₇a matched-index bijection (paper §5.5 Step 2, `|Δ₀'| = |Ψ7a|`).**

In the §5.5 Step 2 split of `A₇` into `A₇a/A₇b`, the displayed `A₇a` block is
`{z_k + p_s ∣ k ∈ Ψ7a, s ∈ Δ₀'}` with `|Δ₀'| = |Ψ7a|`, i.e. `psi7a = d0Left`.
This records that equality as a bijection between
the `Ψ7a` (= `psi7a`) graph index and the `Δ₀'` (= `d0Left`) pivot index, so the
A₇a graph vectors `z_k + p_s` are indexed by a single matched index.
-/
def FinePartition.A11Shear.a7aMatchedIndexEquiv {psi7a d0Left : ℕ}
    (hpsi : psi7a = d0Left) :
    Fin psi7a ≃ Fin d0Left :=
  finCongr hpsi

@[simp] theorem FinePartition.A11Shear.a7aMatchedIndexEquiv_apply
    {psi7a d0Left : ℕ} (hpsi : psi7a = d0Left) (i : Fin psi7a) :
    (FinePartition.A11Shear.a7aMatchedIndexEquiv hpsi i : ℕ) = (i : ℕ) := by
  simp [FinePartition.A11Shear.a7aMatchedIndexEquiv]

/--
**A₇a `z₀` graph-copy selector (paper §5.5 Step 2).**

The graph copy `z_{Ψ7a} + p_{Δ0'}` of the `Δ₀' = Ψ7a` block is the
`Fin psi7a` slice of `Fin psi7a × Fin 3` with copy tag
`(2 : Fin 3)`.  This isolates the A₇a graph coordinates inside the replicated
`P,Q` index.
-/
def cleanKPQ_z0GraphSlice (psi7a : ℕ) :
    Fin psi7a ≃ {x : Fin psi7a × Fin 3 // x.2 = 2} where
  toFun i := ⟨(i, 2), rfl⟩
  invFun x := x.1.1
  left_inv i := rfl
  right_inv := by
    rintro ⟨⟨i, j⟩, hj⟩
    apply Subtype.ext
    show (i, (2 : Fin 3)) = (i, j)
    have hj' : j = 2 := hj
    rw [hj']

/-! ## Step 3: the `u_Γ̄` split and the regrouping `Γ ← Γ ∪ Γ̄₀` (paper §5.5 Step 3)

Paper §5.5 Step 3 splits `Span(A₁₁) = Span({u_i + σ(q_{Ω₂}, v) ∣ i ∈ Γ̄₀}) ⊕
(Span(A₁₁) ∩ Span(q_{Ω₂}, v))`, keeps the latter as the new `A₁₁ ⊆
Span(q_{Ω₂}, v)`, and merges the former `Γ̄₀` part with `A₁₂`,
redefining the new `Γ` as `Γ ∪ Γ̄₀`.  These are the bijections of index sets
realizing that regrouping. -/

/--
**`u_Γ̄` split (paper §5.5 Step 3).**

The `u`-index `Γ̄` partitions as `Γ̄₀ ∪ (Γ̄ ∖ Γ̄₀)`, where `Γ̄₀` is the
part absorbed into `A₁₂` and the remainder stays in `Γ̄`.  At the index level this is the
relabeling `Fin (gammaBar0 + gammaBarRest) ≃ Fin gammaBar0 ⊕ Fin gammaBarRest`.
-/
def FinePartition.A11Shear.uBarGammaSplitEquiv (gammaBar0 gammaBarRest : ℕ) :
    Fin (gammaBar0 + gammaBarRest) ≃ Fin gammaBar0 ⊕ Fin gammaBarRest :=
  finSumFinEquiv.symm

/--
**The regrouping `Γ ← Γ ∪ Γ̄₀` (paper §5.5 Step 3).**

After Step 3, the `A₁₂` pivot index is enlarged from `Γ` by adjoining the
absorbed `Γ̄₀`.  The new `Γ` index is `Γ ⊕ Γ̄₀`, relabeled onto the single
interval `Fin (gamma + gammaBar0)`.
-/
def FinePartition.A11Shear.gammaMergeEquiv (gamma gammaBar0 : ℕ) :
    Fin gamma ⊕ Fin gammaBar0 ≃ Fin (gamma + gammaBar0) :=
  finSumFinEquiv

@[simp] theorem FinePartition.A11Shear.gammaMergeEquiv_card (gamma gammaBar0 : ℕ) :
    Fintype.card (Fin gamma ⊕ Fin gammaBar0) = gamma + gammaBar0 := by
  simp

/-! ## Eq. (29) replicated indices as plain `Fin`-sums

The §5.5 construction combines single-copy blocks with the eq. (29) replicated layout.  The
combinatorial part of that, splitting each replicated block `Fin n × Fin k` into its `k`
displayed copies `Fin n`, is recorded here, built from the replication bijections
`cleanKAYZ_sigma1ReplicationEquiv`/`cleanKAYZ_twiceReplicationEquiv`/
`cleanKAYZ_onceReplicationEquiv`.  The target is then a plain `Fin`-sum, so the only
matching left is that of the source blocks with this sum (the `y/z`-tail and `Δ/Ω` shear
matchings). -/

/--
The eq. (29) `A,Y,Z` replicated index laid out as the disjoint union
of its displayed `Fin` copies: `Σ₁` thrice (`a₁,y₁,z₁`), `Σ₂,Σ₃,Φ₅` twice,
`Σ₄,Φ₆` once.  This is the plain `Fin`-sum form of `CleanKAYZReplicatedIndex`.
-/
abbrev CleanKAYZCopiesIndex (sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ) :=
  (((((((Fin sigma1 ⊕ Fin sigma1) ⊕ Fin sigma1) ⊕ (Fin sigma2 ⊕ Fin sigma2)) ⊕
          (Fin sigma3 ⊕ Fin sigma3)) ⊕
        Fin sigma4) ⊕
      (Fin phi5 ⊕ Fin phi5)) ⊕
    Fin phi6)

/--
**Eq. (29) `A,Y,Z` replicated index ≃ displayed copies.**

Each replicated block `Fin n × Fin k` is split into its `k` displayed copies `Fin n`
via the inverses of the `cleanKAYZ_*ReplicationEquiv` bijections.
-/
def cleanKAYZReplicatedToCopiesEquiv (sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ) :
    CleanKAYZReplicatedIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 ≃
      CleanKAYZCopiesIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 :=
  Equiv.sumCongr
    (Equiv.sumCongr
      (Equiv.sumCongr
        (Equiv.sumCongr
          (Equiv.sumCongr (cleanKAYZ_sigma1ReplicationEquiv sigma1).symm
            (cleanKAYZ_twiceReplicationEquiv sigma2).symm)
          (cleanKAYZ_twiceReplicationEquiv sigma3).symm)
        (cleanKAYZ_onceReplicationEquiv sigma4).symm)
      (cleanKAYZ_twiceReplicationEquiv phi5).symm)
    (cleanKAYZ_onceReplicationEquiv phi6).symm

/--
The eq. (29) `P,Q` replicated index laid out as the disjoint union of
its displayed `Fin` copies: `Δ₀'=Ψ7a` thrice (`p₀,q₀,z₀`), `Δ₀'',Δ₁` twice.
This is the plain `Fin`-sum form of `CleanKPQReplicatedIndex`.
-/
abbrev CleanKPQCopiesIndex (psi7a d0Right delta1 : ℕ) :=
  (((Fin psi7a ⊕ Fin psi7a) ⊕ Fin psi7a) ⊕ (Fin d0Right ⊕ Fin d0Right)) ⊕
    (Fin delta1 ⊕ Fin delta1)

/--
**Eq. (29) `P,Q` replicated index ≃ displayed copies.**

The `P,Q` analogue of `cleanKAYZReplicatedToCopiesEquiv`: each replicated block
is split into its displayed `Fin` copies via the inverses of the replication bijections.
-/
def cleanKPQReplicatedToCopiesEquiv (psi7a d0Right delta1 : ℕ) :
    CleanKPQReplicatedIndex psi7a d0Right delta1 ≃
      CleanKPQCopiesIndex psi7a d0Right delta1 :=
  Equiv.sumCongr
    (Equiv.sumCongr (cleanKPQ_psi7aReplicationEquiv psi7a).symm
      (cleanKAYZ_twiceReplicationEquiv d0Right).symm)
    (cleanKAYZ_twiceReplicationEquiv delta1).symm

/--
**Eq. (29) replication count for `A,Y,Z`.**

The index `CleanKAYZIndex` of the §7 normal form has
`3σ₁ + 2σ₂ + 2σ₃ + σ₄ + 2φ₅ + φ₆` elements: each single-copy block counted with its eq. (29)
replication multiplicity.
-/
theorem cleanKAYZ_replication_card
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ) :
    Fintype.card (CleanKAYZIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6) =
      3 * sigma1 + 2 * sigma2 + 2 * sigma3 + sigma4 + 2 * phi5 + phi6 := by
  rw [Fintype.card_congr
    (cleanKAYZReplicationEquiv sigma1 sigma2 sigma3 sigma4 phi5 phi6)]
  rw [card_cleanKAYZReplicatedIndex]
  rfl

/-- **Eq. (29) replication count for `P,Q`**: `CleanKPQIndex` has
`3 · psi7a + 2 · d0Right + 2 · delta1` elements. -/
theorem cleanKPQ_replication_card (psi7a d0Right delta1 : ℕ) :
    Fintype.card (CleanKPQIndex psi7a d0Right delta1) =
      3 * psi7a + 2 * d0Right + 2 * delta1 := by
  rw [Fintype.card_congr (cleanKPQReplicationEquiv psi7a d0Right delta1)]
  rw [card_cleanKPQReplicatedIndex]
  rfl

/--
The index of the full eq. (29) ambient split
(`CleanKAmbientStaticIndex ⊕ (CleanKAYZReplicatedIndex ⊕ CleanKPQReplicatedIndex)`) with every
replicated `A,Y,Z`/`P,Q` block laid out as its displayed `Fin` copies.  The §5.5 source
matching targets this index before the eq. (29) copy tags are reinstated.
-/
abbrev CleanKAmbientCopiesIndex
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2
      sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :=
  CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
      psi7b ⊕
    (CleanKAYZCopiesIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 ⊕
      CleanKPQCopiesIndex psi7a d0Right delta1)

/--
**Displayed copies ≃ full eq. (29) ambient split.**

Reinstates the eq. (29) copy tags on `CleanKAmbientCopiesIndex`, giving the replicated split
`CleanKAmbientStaticIndex ⊕ (CleanKAYZReplicatedIndex ⊕ CleanKPQReplicatedIndex)`.
It is the identity on the static block and the inverses of
`cleanKAYZReplicatedToCopiesEquiv`/`cleanKPQReplicatedToCopiesEquiv` on the others.
-/
def cleanKAmbientCopiesToSplitEquiv
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2
      sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    CleanKAmbientCopiesIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 ≃
      (CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar
          w psi7b ⊕
        (CleanKAYZReplicatedIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 ⊕
          CleanKPQReplicatedIndex psi7a d0Right delta1)) :=
  Equiv.sumCongr (Equiv.refl _)
    (Equiv.sumCongr
      (cleanKAYZReplicatedToCopiesEquiv sigma1 sigma2 sigma3 sigma4 phi5 phi6).symm
      (cleanKPQReplicatedToCopiesEquiv psi7a d0Right delta1).symm)

/-! ## Matched `a/y/z` source blocks → `CleanKAYZCopiesIndex` (eq. (26) tail matchings)

Given the matched `Σ/Φ/Ψ` seven-block partition (shared block counts
`n₁..n₇`), the displayed eq. (26) `A,Y,Z` copies are assembled directly from the
matched source blocks: each `Σᵢ` `a`-pivot block, together with the matched
`Φ`/`Ψ` `y`/`z`-tail blocks of the same size, supplies the displayed
`a/y/z` copies of `CleanKAYZCopiesIndex`.  The `n₇` (`Ψ₇`) tail block is not part
of the `A,Y,Z` copies: the A₇ shear splits it (`Ψ₇a`/`Ψ₇b`) into the static and `P,Q`
blocks, so it is kept separately.

`cleanKAYZMatchedSourceIndex` is the source side: the matched `a`-block, `y`-tail,
and the `z`-tail with `Ψ₇` removed (`(Fin n₁ ⊕ Fin n₃) ⊕ Fin n₅`). -/

/--
The matched `a/y/z` source-block index: the `Σ`-block `a`-pivots, the full `Φ`
`y`-tail, and the `Ψ`-tail with the `Ψ₇` block removed, all at the shared
seven-block counts.  The eq. (26) `A,Y,Z` displayed copies are assembled from it.
-/
abbrev cleanKAYZMatchedSourceIndex (n1 n2 n3 n4 n5 n6 : ℕ) :=
  ((((Fin n1 ⊕ Fin n2) ⊕ Fin n3) ⊕ Fin n4) ⊕
      (((Fin n1 ⊕ Fin n2) ⊕ Fin n5) ⊕ Fin n6)) ⊕
    ((Fin n1 ⊕ Fin n3) ⊕ Fin n5)

/--
**Matched `a/y/z` source blocks ≃ eq. (26) `A,Y,Z` displayed copies.**

Reassembles the matched `Σ`/`Φ`/`Ψ` source blocks (shared counts `n₁..n₆`, with
`Ψ₇` already split off) into the displayed eq. (26) `A,Y,Z` copies
`CleanKAYZCopiesIndex`: the three `n₁` copies (`a₁,y₁,z₁`), the two `n₂` copies
(`a₂,y₂`), the two `n₃` copies (`a₃,z₃`), the single `n₄` (`a₄`), the two `n₅`
copies (`y₅,z₅`), and the single `n₆` (`y₆`).

This is the eq. (26) tail matching, as a permutation of `Fin`-sum blocks: each block
`Fin nᵢ` is sent to its displayed copy slot.
-/
def cleanKAYZMatchedSourceToCopiesEquiv (n1 n2 n3 n4 n5 n6 : ℕ) :
    cleanKAYZMatchedSourceIndex n1 n2 n3 n4 n5 n6 ≃
      CleanKAYZCopiesIndex n1 n2 n3 n4 n5 n6 :=
  -- Both sides consist of the same blocks: 3·n1, 2·n2, 2·n3, n4, 2·n5, n6.
            { toFun := fun x =>
                match x with
                | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl a)))) =>
                    -- a₁
                    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl a))))))
                | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr a)))) =>
                    -- a₂
                    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl a)))))
                | Sum.inl (Sum.inl (Sum.inl (Sum.inr a))) =>
                    -- a₃
                    Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl a))))
                | Sum.inl (Sum.inl (Sum.inr a)) =>
                    -- a₄
                    Sum.inl (Sum.inl (Sum.inr a))
                | Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl y)))) =>
                    -- y₁
                    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr y))))))
                | Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr y)))) =>
                    -- y₂
                    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr y)))))
                | Sum.inl (Sum.inr (Sum.inl (Sum.inr y))) =>
                    -- y₅
                    Sum.inl (Sum.inr (Sum.inl y))
                | Sum.inl (Sum.inr (Sum.inr y)) =>
                    -- y₆
                    Sum.inr y
                | Sum.inr (Sum.inl (Sum.inl z)) =>
                    -- z₁
                    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr z)))))
                | Sum.inr (Sum.inl (Sum.inr z)) =>
                    -- z₃
                    Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr z))))
                | Sum.inr (Sum.inr z) =>
                    -- z₅
                    Sum.inl (Sum.inr (Sum.inr z))
              invFun := fun x =>
                match x with
                | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl a)))))) =>
                    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl a))))
                | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr y)))))) =>
                    Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl y))))
                | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr z))))) =>
                    Sum.inr (Sum.inl (Sum.inl z))
                | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl a))))) =>
                    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr a))))
                | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr y))))) =>
                    Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr y))))
                | Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl a)))) =>
                    Sum.inl (Sum.inl (Sum.inl (Sum.inr a)))
                | Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr z)))) =>
                    Sum.inr (Sum.inl (Sum.inr z))
                | Sum.inl (Sum.inl (Sum.inr a)) =>
                    Sum.inl (Sum.inl (Sum.inr a))
                | Sum.inl (Sum.inr (Sum.inl y)) =>
                    Sum.inl (Sum.inr (Sum.inl (Sum.inr y)))
                | Sum.inl (Sum.inr (Sum.inr z)) =>
                    Sum.inr (Sum.inr z)
                | Sum.inr y =>
                    Sum.inl (Sum.inr (Sum.inr y))
              left_inv := by rintro (((((a|a)|a)|a)|(((y|y)|y)|y))|((z|z)|z)) <;> rfl
              right_inv := by
                rintro (((((((a|y)|z)|(a|y))|(a|z))|a)|(y|z))|y) <;> rfl }

end Fourier.NormalForm
end Grassmann.Pseudorandom
