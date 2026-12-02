import Grassmann.Pseudorandom.Eq29.Routing.ResidualEquiv

/-!
# Copy coordinates under the equation-(29) ambient renaming

The ambient coordinates of §7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), in which (29) is written, consist of *static*
coordinates (`CleanKAmbientStaticIndex`, the inputs `J_s` held fixed), the *`A, Y, Z` copies*
(the `a`, `y`, `z` variables of the Lemma A.2 blocks) and the *`P, Q` copies* (`p` and `q` on
`Δ₀'`, `Δ₀''`, `Δ₁`, and `z_{Ψ₇a}`). This file defines the reassociation `Eq29.staticPqAyzSwap`
of these three summands and records how the last factors of the ambient renaming
`eq29AmbientRenamingOfSplitsWithRouting` act on each kind of coordinate. It ends with
`Eq29.a7RangeFinrank`, which identifies the `Ψ₇` count with the dimension of
`NormalForm.BlockCount.a7Z7InRange`, the span of the `A₇` block (the domain of the map `f` that
splits `A₇` in §5.5 Step 2).
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

/-- The reassociation `(static ⊕ pq) ⊕ ayz ≃ static ⊕ (ayz ⊕ pq)`. -/
def Eq29.staticPqAyzSwap (static pq ayz : Type*) :
    ((static ⊕ pq) ⊕ ayz) ≃ (static ⊕ (ayz ⊕ pq)) where
  toFun := fun x =>
    match x with
    | Sum.inl (Sum.inl s) => Sum.inl s
    | Sum.inl (Sum.inr pq) => Sum.inr (Sum.inr pq)
    | Sum.inr ayz => Sum.inr (Sum.inl ayz)
  invFun := fun x =>
    match x with
    | Sum.inl s => Sum.inl (Sum.inl s)
    | Sum.inr (Sum.inl ayz) => Sum.inr ayz
    | Sum.inr (Sum.inr pq) => Sum.inl (Sum.inr pq)
  left_inv := by rintro ((_ | _) | _) <;> rfl
  right_inv := by rintro (_ | (_ | _)) <;> rfl

/-- If `x ≠ Sum.inl s`, then `staticPqAyzSwap` does not send `Sum.inl x` to the static
coordinate `Sum.inl s`. -/
theorem Eq29.staticPqAyzSwap_inl_ne_static
    {static pq ayz : Type*} (x : static ⊕ pq) (s : static)
    (h : x ≠ Sum.inl s) :
    Eq29.staticPqAyzSwap static pq ayz (Sum.inl x) ≠ Sum.inl s := by
  rcases x with stat | live
  · simpa [Eq29.staticPqAyzSwap] using h
  · simp [Eq29.staticPqAyzSwap]

/-! ### The last factors of the ambient renaming

The ambient renaming `eq29AmbientRenamingOfSplitsWithRouting` is the composite

  `hAYZ.trans ((sumCongr eres refl).trans staticPqAyzSwap)`
    `|>.trans cleanKAmbientCopiesToSplitEquiv`
    `|>.trans (cleanKAmbientSplitIndex_replicatedEquiv …).symm`.

The lemmas below record how each of the last three factors moves the `A, Y, Z` copies
(`Sum.inr (Sum.inl …)`), the `P, Q` copies (`Sum.inr (Sum.inr …)`) and the static
coordinates (`Sum.inl …`), so that a source variable can be followed through the composite
to its coordinate in `CleanKAmbientSplitIndex`. -/

/-- `staticPqAyzSwap` sends the `A, Y, Z` copy `Sum.inr a` to `Sum.inr (Sum.inl a)`. -/
@[simp] theorem Eq29.staticPqAyzSwap_apply_ayz
    (static pq ayz : Type*) (a : ayz) :
    Eq29.staticPqAyzSwap static pq ayz (Sum.inr a) =
      Sum.inr (Sum.inl a) :=
  rfl

/-- `staticPqAyzSwap` sends the `P, Q` copy `Sum.inl (Sum.inr p)` to `Sum.inr (Sum.inr p)`. -/
@[simp] theorem Eq29.staticPqAyzSwap_apply_pq
    (static pq ayz : Type*) (p : pq) :
    Eq29.staticPqAyzSwap static pq ayz (Sum.inl (Sum.inr p)) =
      Sum.inr (Sum.inr p) :=
  rfl

/-- `staticPqAyzSwap` sends the static coordinate `Sum.inl (Sum.inl s)` to `Sum.inl s`. -/
@[simp] theorem Eq29.staticPqAyzSwap_apply_static
    (static pq ayz : Type*) (s : static) :
    Eq29.staticPqAyzSwap static pq ayz (Sum.inl (Sum.inl s)) =
      Sum.inl s :=
  rfl

/-- `cleanKAmbientCopiesToSplitEquiv` sends the `A, Y, Z` copy `Sum.inr (Sum.inl a)` to the
replicated coordinate `(cleanKAYZReplicatedToCopiesEquiv …).symm a`. -/
theorem Eq29.copiesToSplit_apply_ayz
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2
      sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (a : CleanKAYZCopiesIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6) :
    cleanKAmbientCopiesToSplitEquiv g rRows v deltaTail omega1 omega2 gamma gammaBar
        w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
        (Sum.inr (Sum.inl a)) =
      Sum.inr (Sum.inl
        ((cleanKAYZReplicatedToCopiesEquiv sigma1 sigma2 sigma3 sigma4 phi5
            phi6).symm a)) :=
  rfl

/-- `cleanKAmbientCopiesToSplitEquiv` sends the `P, Q` copy `Sum.inr (Sum.inr p)` to the
corresponding replicated coordinate. -/
theorem Eq29.copiesToSplit_apply_pq
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2
      sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (p : CleanKPQCopiesIndex psi7a d0Right delta1) :
    cleanKAmbientCopiesToSplitEquiv g rRows v deltaTail omega1 omega2 gamma gammaBar
        w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
        (Sum.inr (Sum.inr p)) =
      Sum.inr (Sum.inr
        ((cleanKPQReplicatedToCopiesEquiv psi7a d0Right delta1).symm p)) :=
  rfl

/-- `(cleanKAmbientSplitIndex_replicatedEquiv …).symm` on a replicated `A, Y, Z` coordinate
`Sum.inr (Sum.inl r)`. -/
theorem Eq29.replicatedSplit_symm_apply_ayz
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2
      sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (r : CleanKAYZReplicatedIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6) :
    (NormalForm.BlockCount.cleanKAmbientSplitIndex_replicatedEquiv g rRows v deltaTail omega1
        omega2 gamma gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1).symm (Sum.inr (Sum.inl r)) =
      Sum.inr (Sum.inl
        ((cleanKAYZReplicationEquiv sigma1 sigma2 sigma3 sigma4 phi5 phi6).symm r)) :=
  rfl

/-- `(cleanKAmbientSplitIndex_replicatedEquiv …).symm` on a replicated `P, Q` coordinate
`Sum.inr (Sum.inr r)`. -/
theorem Eq29.replicatedSplit_symm_apply_pq
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2
      sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (r : CleanKPQReplicatedIndex psi7a d0Right delta1) :
    (NormalForm.BlockCount.cleanKAmbientSplitIndex_replicatedEquiv g rRows v deltaTail omega1
        omega2 gamma gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1).symm (Sum.inr (Sum.inr r)) =
      Sum.inr (Sum.inr
        ((cleanKPQReplicationEquiv psi7a d0Right delta1).symm r)) :=
  rfl

/-- For the `A, Y, Z` copies, passing to the replicated index and back is the identity. -/
theorem Eq29.ayzReplication_roundtrip
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 : ℕ)
    (a : CleanKAYZCopiesIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6) :
    (cleanKAYZReplicationEquiv sigma1 sigma2 sigma3 sigma4 phi5 phi6).symm
        ((cleanKAYZReplicatedToCopiesEquiv sigma1 sigma2 sigma3 sigma4 phi5
            phi6).symm a) = a := by
  rw [Equiv.symm_apply_eq]
  simp only [cleanKAYZReplicatedToCopiesEquiv, cleanKAYZReplicationEquiv,
    Equiv.sumCongr_symm, Equiv.symm_symm]

/-- For the `P, Q` copies, passing to the replicated index and back is the identity. -/
theorem Eq29.pqReplication_roundtrip
    (psi7a d0Right delta1 : ℕ)
    (p : CleanKPQCopiesIndex psi7a d0Right delta1) :
    (cleanKPQReplicationEquiv psi7a d0Right delta1).symm
        ((cleanKPQReplicatedToCopiesEquiv psi7a d0Right delta1).symm p) = p := by
  rw [Equiv.symm_apply_eq]
  simp only [cleanKPQReplicatedToCopiesEquiv, cleanKPQReplicationEquiv,
    Equiv.sumCongr_symm, Equiv.symm_symm]

/-- The last two factors of the ambient renaming (`cleanKAmbientCopiesToSplitEquiv`, then the
inverse replication equivalence) send the `A, Y, Z` copy `Sum.inr (Sum.inl a)` to itself in
`CleanKAmbientSplitIndex`. -/
theorem Eq29.copiesSplitTail_ayz
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2
      sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (a : CleanKAYZCopiesIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6) :
    (NormalForm.BlockCount.cleanKAmbientSplitIndex_replicatedEquiv g rRows v deltaTail omega1
        omega2 gamma gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1).symm
      (cleanKAmbientCopiesToSplitEquiv g rRows v deltaTail omega1 omega2 gamma gammaBar
        w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
        (Sum.inr (Sum.inl a))) = Sum.inr (Sum.inl a) := by
  rw [Eq29.copiesToSplit_apply_ayz,
    Eq29.replicatedSplit_symm_apply_ayz,
    Eq29.ayzReplication_roundtrip]

/-- The last two factors of the ambient renaming send the `P, Q` copy `Sum.inr (Sum.inr p)` to
itself in `CleanKAmbientSplitIndex`. -/
theorem Eq29.copiesSplitTail_pq
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2
      sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (p : CleanKPQCopiesIndex psi7a d0Right delta1) :
    (NormalForm.BlockCount.cleanKAmbientSplitIndex_replicatedEquiv g rRows v deltaTail omega1
        omega2 gamma gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1).symm
      (cleanKAmbientCopiesToSplitEquiv g rRows v deltaTail omega1 omega2 gamma gammaBar
        w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
        (Sum.inr (Sum.inr p))) = Sum.inr (Sum.inr p) := by
  rw [Eq29.copiesToSplit_apply_pq,
    Eq29.replicatedSplit_symm_apply_pq,
    Eq29.pqReplication_roundtrip]

/-- `cleanKAmbientCopiesToSplitEquiv` fixes the static coordinate `Sum.inl s`. -/
theorem Eq29.copiesToSplit_apply_static
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2
      sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (s : CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar
      w psi7b) :
    cleanKAmbientCopiesToSplitEquiv g rRows v deltaTail omega1 omega2 gamma gammaBar
        w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
        (Sum.inl s) = Sum.inl s :=
  rfl

/-- The inverse replication equivalence fixes the static coordinate `Sum.inl s`. -/
theorem Eq29.replicatedSplit_symm_apply_static
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2
      sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (s : CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar
      w psi7b) :
    (NormalForm.BlockCount.cleanKAmbientSplitIndex_replicatedEquiv g rRows v deltaTail omega1
        omega2 gamma gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1).symm (Sum.inl s) = Sum.inl s :=
  rfl

/-- The last two factors of the ambient renaming send the static coordinate `Sum.inl s` to
itself in `CleanKAmbientSplitIndex`. -/
theorem Eq29.copiesSplitTail_static
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2
      sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (s : CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar
      w psi7b) :
    (NormalForm.BlockCount.cleanKAmbientSplitIndex_replicatedEquiv g rRows v deltaTail omega1
        omega2 gamma gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1).symm
      (cleanKAmbientCopiesToSplitEquiv g rRows v deltaTail omega1 omega2 gamma gammaBar
        w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
        (Sum.inl s)) = Sum.inl s := by
  rw [Eq29.copiesToSplit_apply_static,
    Eq29.replicatedSplit_symm_apply_static]

/-- For a Lemma A.2 seven-block family spanning `generatedFactorFourthA2ThreeWaySubmodule` (the
image of `rowspan(M₄)` in `A × Y × Z` from §5.3, the input of Lemma A.2), with linearly
independent `a`, `y`, `z` subfamilies, a count `N7 = n₇` equals the dimension of
`NormalForm.BlockCount.a7Z7InRange`, the span of the `A₇` block. -/
theorem Eq29.a7RangeFinrank
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ}
    (a₁ : Fin n₁ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (y₁ : Fin n₁ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₁ : Fin n₁ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (a₂ : Fin n₂ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (y₂ : Fin n₂ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (a₃ : Fin n₃ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (z₃ : Fin n₃ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (a₄ : Fin n₄ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (σ₄ : Fin n₄ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (y₅ : Fin n₅ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₅ : Fin n₅ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (y₆ : Fin n₆ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₇ : Fin n₇ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (hspan :
      Submodule.span F2
          (Set.range
            (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
              z₇)) =
        NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis)
    (hA : LinearIndependent F2 (AppendixA2.aFamily a₁ a₂ a₃ a₄))
    (hY : LinearIndependent F2 (AppendixA2.yFamily y₁ y₂ y₅ y₆))
    (hZ : LinearIndependent F2 (AppendixA2.zFamily z₁ z₃ z₅ z₇))
    {N7 : ℕ} (hmn7 : N7 = n₇) :
    N7 = Module.finrank F2
        (NormalForm.BlockCount.a7Z7InRange A hPairDis a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅
          y₆ z₇ hspan) := by
  rw [hmn7,
    NormalForm.BlockCount.a7Z7InRange_finrank A hPairDis a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄
      y₅ z₅ y₆ z₇ hspan hA hY hZ]


end

end Grassmann.Pseudorandom
