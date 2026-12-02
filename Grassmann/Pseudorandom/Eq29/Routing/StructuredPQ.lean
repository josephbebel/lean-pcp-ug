import Grassmann.Pseudorandom.FinePartition.DeltaOmegaRouting

/-!
# The explicit residual equivalence on `P` atoms

Part of the change of variables into the static/live coordinates of §7 of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006), where (29)
is written. The explicit residual equivalence `Eq29.routedResidualAtomEquiv` of the eq. (29)
renaming is defined on the refined residual index, in which the block `D.delta1` of matched
`p` (resp. `q`) indices outside `Δ₀` is split into the four Lemma A.3 sub-blocks
`Δ₁ ⊕ Δ_{[2:m]} ⊕ Ω₁ ⊕ Ω₂` (the shape of `FinePartition.DeltaOmegaRouting.delta1Equiv`) and the
pure-left `u` block into `Γ ⊕ Γ̄`. It sends

* the `p` atoms `Δ₀' → cleanKPQ_P0Index`, `Δ₀'' → cleanKPQ_P0ppIndex`,
  `Δ₁ → cleanKPQ_P1Index` (the live coordinates `p_{Δ₀'}`, `p_{Δ₀''}`, `p_{Δ₁}`);
* the `q` atoms `Δ₀' → cleanKPQ_Q0Index`, `Δ₀'' → cleanKPQ_Q0ppIndex`,
  `Δ₁ → cleanKPQ_Q1Index`;
* the `z_{Ψ₇}` atoms on `Ψ₇a` (indexed like `Δ₀'`, since `|Ψ₇a| = |Δ₀'|`) to
  `cleanKPQ_Z0Index`;
* `Δ_{[2:m]}, Ω₁, Ω₂` of both copies to the corresponding `TwiceIndex` static coordinates of
  `CleanKAmbientStaticIndex`;
* the intersection, core, pure-left and pure-right blocks to their static coordinates.

In contrast, `Eq29.residualAtomEquiv` only asserts that source and target have equal
cardinality, and says nothing about where the `P` atoms go.

This file proves the three `P`-copy values by `rfl` (`routedResidualAtomEquiv_P0`, `_P0pp`,
`_P1`): they are the `cleanKPQ_P*` coordinates fixed by `eq29ClearedK1Target`. It also defines
the equivalence `Eq29.PQRouting.coreP_toRoutedMixedBlock` from the `P`-source core index to the
mixed block of the refined residual index.
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

/-- `routedResidualAtomEquiv` sends the `P`-copy atom `Δ₀'` (`= Ψ₇a`) to `cleanKPQ_P0Index i`. -/
@[simp] theorem Eq29.routedResidualAtomEquiv_P0
    (g rRows v gamma gammaBar w psi7b psi7a d0Right
      delta1 deltaTail omega1 omega2 : ℕ) (i : Fin psi7a) :
    Eq29.routedResidualAtomEquiv
        g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2
        (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))))) =
      Sum.inr (cleanKPQ_P0Index i) := rfl

/-- `routedResidualAtomEquiv` sends the `P`-copy atom `Δ₀''` to `cleanKPQ_P0ppIndex i`. -/
@[simp] theorem Eq29.routedResidualAtomEquiv_P0pp
    (g rRows v gamma gammaBar w psi7b psi7a d0Right
      delta1 deltaTail omega1 omega2 : ℕ) (i : Fin d0Right) :
    Eq29.routedResidualAtomEquiv
        g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2
        (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))))) =
      Sum.inr (cleanKPQ_P0ppIndex i) := rfl

/-- `routedResidualAtomEquiv` sends the `P`-copy atom `Δ₁` to `cleanKPQ_P1Index i`. -/
@[simp] theorem Eq29.routedResidualAtomEquiv_P1
    (g rRows v gamma gammaBar w psi7b psi7a d0Right
      delta1 deltaTail omega1 omega2 : ℕ) (i : Fin delta1) :
    Eq29.routedResidualAtomEquiv
        g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2
        (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl i))))))))) =
      Sum.inr (cleanKPQ_P1Index i) := rfl

/-- The reassociation
`((((a ⊕ b) ⊕ c) ⊕ d) ⊕ (e ⊕ f)) ≃ ((a ⊕ b) ⊕ (((c ⊕ d) ⊕ e) ⊕ f))` of `Fin` blocks, from the
grouping of the target of `FinePartition.DeltaOmegaRouting.mixedIndexEquiv` to the grouping of
the mixed block in each `P`/`Q` copy of `Eq29.RoutedResidualSourceIndex` (the pair
`Δ₀' ⊕ Δ₀''`, then `Δ₁ ⊕ Δ_{[2:m]} ⊕ Ω₁ ⊕ Ω₂`). -/
def Eq29.PQRouting.routedMixedReassoc (a b c d e f : ℕ) :
    ((((Fin a ⊕ Fin b) ⊕ Fin c) ⊕ Fin d) ⊕ (Fin e ⊕ Fin f)) ≃
      ((Fin a ⊕ Fin b) ⊕ (((Fin c ⊕ Fin d) ⊕ Fin e) ⊕ Fin f)) where
  toFun := fun x =>
    match x with
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl a))) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr b))) => Sum.inl (Sum.inr b)
    | Sum.inl (Sum.inl (Sum.inr c)) => Sum.inr (Sum.inl (Sum.inl (Sum.inl c)))
    | Sum.inl (Sum.inr d) => Sum.inr (Sum.inl (Sum.inl (Sum.inr d)))
    | Sum.inr (Sum.inl e) => Sum.inr (Sum.inl (Sum.inr e))
    | Sum.inr (Sum.inr f) => Sum.inr (Sum.inr f)
  invFun := fun y =>
    match y with
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl (Sum.inl (Sum.inl a)))
    | Sum.inl (Sum.inr b) => Sum.inl (Sum.inl (Sum.inl (Sum.inr b)))
    | Sum.inr (Sum.inl (Sum.inl (Sum.inl c))) => Sum.inl (Sum.inl (Sum.inr c))
    | Sum.inr (Sum.inl (Sum.inl (Sum.inr d))) => Sum.inl (Sum.inr d)
    | Sum.inr (Sum.inl (Sum.inr e)) => Sum.inr (Sum.inl e)
    | Sum.inr (Sum.inr f) => Sum.inr (Sum.inr f)
  left_inv := by rintro ((((_ | _) | _) | _) | (_ | _)) <;> rfl
  right_inv := by rintro ((_ | _) | (((_ | _) | _) | _)) <;> rfl

/-- An equivalence from the `P`-source core index `CorePIndex A` (`D.delta0 ⊕ D.delta1`) to the
mixed block `((Δ₀' ⊕ Δ₀'') ⊕ ((Δ₁ ⊕ Δ_{[2:m]}) ⊕ Ω₁) ⊕ Ω₂)`: the composite of
`FinePartition.DeltaOmegaRouting.mixedIndexEquiv` (which splits `Δ₀` by the §5.5 Step 2 rank
split `delta0Split` of `A₇` and `D.delta1` by the Lemma A.3 split `delta1Equiv`) with
`Eq29.PQRouting.routedMixedReassoc`. Its target is the mixed block of both copies of
`Eq29.RoutedResidualSourceIndex`, with `psi7a = R.d0Left`. -/
def Eq29.PQRouting.coreP_toRoutedMixedBlock
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    {Z₇ : Type} [AddCommGroup Z₇] [Module F2 Z₇] [FiniteDimensional F2 Z₇]
    {fZ' : Z₇ →ₗ[F2] (D.delta0 →₀ F2)}
    {hsplit : FinePartition.PQ.A7GraphRankSplit (K := F2) fZ'}
    (R : FinePartition.DeltaOmegaRouting (A := A) (hPairDis := hPairDis) D hsplit) :
    NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A ≃
      ((Fin R.d0Left ⊕ Fin R.d0Right) ⊕
        (((Fin R.delta1 ⊕ Fin R.deltaTail) ⊕ Fin R.omega1) ⊕ Fin R.omega2)) :=
  R.mixedIndexEquiv.trans
    (Eq29.PQRouting.routedMixedReassoc R.d0Left R.d0Right R.delta1 R.deltaTail
      R.omega1 R.omega2)

end

end Grassmann.Pseudorandom
