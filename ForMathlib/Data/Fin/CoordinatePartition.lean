import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# Extending an injection of `Fin j` to a permutation

Every injection `Fin j → Fin (j+r)` extends to a permutation of `Fin (j+r)` that agrees with it on
the first `j` coordinates; the remaining `r` coordinates are sent bijectively onto the complement
of its range.
-/

noncomputable section

namespace ForMathlib

/-- Every injection `I : Fin j → Fin (j+r)` is the restriction to the first `j` coordinates of a
permutation of `Fin (j+r)`. -/
theorem exists_coordinate_permutation {j r : ℕ} (I : Fin j → Fin (j+r)) (hI : Function.Injective I) :
    ∃ σ : Equiv.Perm (Fin (j+r)), ∀ q, σ (Fin.castAdd r q)=I q := by
  classical
  let S : Set (Fin (j+r)) := Set.range I
  let e : Fin j ≃ S := Equiv.ofInjective I hI
  have hc : Fintype.card S=j := by simpa only [Fintype.card_fin] using (Fintype.card_congr e).symm
  have hr : Fintype.card (Sᶜ : Set (Fin (j+r)))=r := by
    rw [Fintype.card_compl_set,hc,Fintype.card_fin,Nat.add_sub_cancel_left]
  let c : Fin r ≃ (Sᶜ : Set (Fin (j+r))) := (finCongr hr.symm).trans (Fintype.equivFin _).symm
  let σ : Equiv.Perm (Fin (j+r)) :=
    finSumFinEquiv.symm.trans ((e.sumCongr c).trans (Equiv.Set.sumCompl S))
  refine ⟨σ,?_⟩
  intro q
  simp [σ,e]
  rfl

end ForMathlib
