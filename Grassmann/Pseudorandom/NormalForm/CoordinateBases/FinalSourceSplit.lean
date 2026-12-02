import Grassmann.Pseudorandom.Eq29.CoefficientMaps.FourthFactorInjectiveMap
import Grassmann.Pseudorandom.FinePartition.Wiring
import Grassmann.Pseudorandom.NormalForm.FourthCoordinate.CompleteA11Shear

/-!
# Final fourth-source split

The final Section 5.5 basis is reorganized into the eight fourth-row blocks
used by equation (29) and the complementary static blocks.  This is the exact
finite reindex needed by the Term2 frequency disintegration in Lemma 7.3.
-/

noncomputable section

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

section

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
variable {removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A)}
variable {htriple : ∀ missing,
  complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥}
variable {complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock)}
variable {hdisjoint : Disjoint
  (completeThreeWiseQuotientRows A removedBlock 0 ⊔
    completeThreeWiseQuotientRows A removedBlock 1)
  complement}
variable (fourth : CompleteFourthNormalForm
  A removedBlock htriple complement hdisjoint)

/-- The eight live fourth-row blocks in equation (29): A1--A6, the A7 range,
and the `Delta1` block. -/
abbrev CompleteFourthNormalForm.ClearedLiveIndex :=
  Fourier.NormalForm.Eq29.ClearedK4Index fourth.n1 fourth.n2 fourth.n3
    fourth.n4 fourth.n5 fourth.n6
    (Module.finrank F2 (LinearMap.range fourth.a7GraphMap))
    (Nat.card fourth.core.partition.delta1)

/-- The final fourth-row blocks which remain static in equation (29). -/
abbrev CompleteFourthNormalForm.ClearedStaticIndex :=
  (((fourth.core.partition.deltaTail ⊕ fourth.core.partition.omega1) ⊕
      fourth.core.partition.omega2) ⊕
    ((((CompleteUImageIndex A removedBlock htriple complement hdisjoint ⊕
          CompleteVWKernelIndex A removedBlock htriple complement hdisjoint) ⊕
        Fin (Module.finrank F2 (LinearMap.ker fourth.a7GraphMap))) ⊕
      fourth.A12ExtensionIndex) ⊕ fourth.FinalA11Index))

/-- Reassociate the six outer Appendix A.2 families into their equation (29)
order. -/
def CompleteFourthNormalForm.outerLiveEquiv :
    fourth.A7OuterIndex ≃
      (((((Fin fourth.n1 ⊕ Fin fourth.n2) ⊕ Fin fourth.n3) ⊕
        Fin fourth.n4) ⊕ Fin fourth.n5) ⊕ Fin fourth.n6) where
  toFun
    | Sum.inl head => Sum.inl (Sum.inl head)
    | Sum.inr (Sum.inl fifth) => Sum.inl (Sum.inr fifth)
    | Sum.inr (Sum.inr sixth) => Sum.inr sixth
  invFun
    | Sum.inl (Sum.inl head) => Sum.inl head
    | Sum.inl (Sum.inr fifth) => Sum.inr (Sum.inl fifth)
    | Sum.inr sixth => Sum.inr (Sum.inr sixth)
  left_inv index := by
    rcases index with head | fifth | sixth <;> rfl
  right_inv index := by
    rcases index with (head | fifth) | sixth <;> rfl

/-- Relabel the semantic `Delta1` family by its equation (29) finite index. -/
def CompleteFourthNormalForm.deltaOneLiveEquiv :
    fourth.core.partition.delta1 ≃
      Fin (Nat.card fourth.core.partition.delta1) :=
  Fintype.equivFinOfCardEq (by simp [Nat.card_eq_fintype_card])

/-- The final Section 5.5 basis index is exactly the disjoint union of the
equation (29) live source and its static complement. -/
def CompleteFourthNormalForm.clearedSourceEquiv :
    fourth.FinalSection5Index ≃
      fourth.ClearedLiveIndex ⊕ fourth.ClearedStaticIndex where
  toFun
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl outer)))) =>
        Sum.inl (Sum.inl (fourth.outerLiveEquiv outer))
    | Sum.inl (Sum.inl
        (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl delta)))))) =>
        Sum.inl (Sum.inr (Sum.inr (fourth.deltaOneLiveEquiv delta)))
    | Sum.inl (Sum.inl
        (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr tail)))))) =>
        Sum.inr (Sum.inl (Sum.inl (Sum.inl tail)))
    | Sum.inl (Sum.inl
        (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl omega)))))) =>
        Sum.inr (Sum.inl (Sum.inl (Sum.inr omega)))
    | Sum.inl (Sum.inl
        (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr omega)))))) =>
        Sum.inr (Sum.inl (Sum.inr omega))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr residual))) =>
        Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl residual))))
    | Sum.inl (Sum.inl (Sum.inr (Sum.inl range))) =>
        Sum.inl (Sum.inr (Sum.inl range))
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr kernel))) =>
        Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr kernel))))
    | Sum.inl (Sum.inr extension) =>
        Sum.inr (Sum.inr (Sum.inl (Sum.inr extension)))
    | Sum.inr finalA11 =>
        Sum.inr (Sum.inr (Sum.inr finalA11))
  invFun
    | Sum.inl (Sum.inl outer) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inl (fourth.outerLiveEquiv.symm outer)))))
    | Sum.inl (Sum.inr (Sum.inl range)) =>
        Sum.inl (Sum.inl (Sum.inr (Sum.inl range)))
    | Sum.inl (Sum.inr (Sum.inr delta)) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inr (Sum.inl (Sum.inl (fourth.deltaOneLiveEquiv.symm delta)))))))
    | Sum.inr (Sum.inl (Sum.inl (Sum.inl tail))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inr (Sum.inl (Sum.inr tail))))))
    | Sum.inr (Sum.inl (Sum.inl (Sum.inr omega))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inr (Sum.inr (Sum.inl omega))))))
    | Sum.inr (Sum.inl (Sum.inr omega)) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inr (Sum.inr (Sum.inr omega))))))
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl residual)))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inr residual)))
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr kernel)))) =>
        Sum.inl (Sum.inl (Sum.inr (Sum.inr kernel)))
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr extension))) =>
        Sum.inl (Sum.inr extension)
    | Sum.inr (Sum.inr (Sum.inr finalA11)) => Sum.inr finalA11
  left_inv index := by
    rcases index with ((rest | extension) | finalA11)
    · rcases rest with (((outer | pref) | residual) | range | kernel)
      · simp
      · rcases pref with (delta | tail) | omega | omega <;> simp
      · rfl
      · rfl
      · rfl
    · simp
    · simp
  right_inv index := by
    rcases index with live | static
    · rcases live with outer | range | delta <;> simp
    · rcases static with ((tail | omega) | omega) |
          (((residual | kernel) | extension) | finalA11) <;> simp

/-- Split a final fourth-row source function into its live and static parts. -/
def CompleteFourthNormalForm.clearedSourceFunctionEquiv {V : Type*} :
    (fourth.FinalSection5Index → V) ≃
      ((fourth.ClearedLiveIndex → V) × (fourth.ClearedStaticIndex → V)) where
  toFun source :=
    (fun index => source (fourth.clearedSourceEquiv.symm (Sum.inl index)),
      fun index => source (fourth.clearedSourceEquiv.symm (Sum.inr index)))
  invFun source index := Sum.elim source.1 source.2 (fourth.clearedSourceEquiv index)
  left_inv source := by
    funext index
    rcases hsplit : fourth.clearedSourceEquiv index with live | static
    · simp only [hsplit, Sum.elim_inl]
      rw [← hsplit, Equiv.symm_apply_apply]
    · simp only [hsplit, Sum.elim_inr]
      rw [← hsplit, Equiv.symm_apply_apply]
  right_inv source := by
    apply Prod.ext <;> funext index <;> simp

/-- Exact finite Fubini for the final M4 source: sum first over the eight live
equation (29) blocks and then over the static complement. -/
theorem CompleteFourthNormalForm.sum_finalSource_eq_live_static
    {V R : Type*} [Fintype V] [AddCommMonoid R]
    [DecidableEq fourth.FinalSection5Index]
    [DecidableEq fourth.ClearedStaticIndex]
    (weight : (fourth.FinalSection5Index → V) → R) :
    (∑ source : fourth.FinalSection5Index → V, weight source) =
      ∑ live : fourth.ClearedLiveIndex → V,
        ∑ static : fourth.ClearedStaticIndex → V,
          weight (fourth.clearedSourceFunctionEquiv.symm (live, static)) := by
  classical
  rw [Fintype.sum_equiv fourth.clearedSourceFunctionEquiv weight
    (fun source => weight (fourth.clearedSourceFunctionEquiv.symm source))
    (fun source => by rw [Equiv.symm_apply_apply])]
  simp [Fintype.sum_prod_type]

end

end Grassmann.Pseudorandom.NormalForm.Generated
