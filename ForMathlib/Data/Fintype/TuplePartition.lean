import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Symmetric sums over two-colored tuples

For a permutation-invariant `f : (Fin d → α ⊕ β) → ℝ`, the sum over all tuples equals
`∑ₕ C(d,h) ∑ᵤ ∑ᵥ f(u, v)`, where `u : Fin h → α` fills the first `h` coordinates and
`v : Fin (d-h) → β` the rest. The proof partitions tuples by their set of left-colored
coordinates, reindexes each fiber to the ordered head/tail form, and counts the `C(d,h)` sets of
each size. Empty color types are allowed.
-/

open Finset
open scoped BigOperators Classical
noncomputable section

namespace ForMathlib

/-- A tuple `ι → α ⊕ β` is the same as a set `S ⊆ ι` (its left-colored coordinates) together
with an `α`-assignment on `S` and a `β`-assignment on `Sᶜ`. -/
def tupleSumSplitEquiv (ι α β : Type) [Fintype ι] :
    (Σ S : Set ι, (S → α) × ((Sᶜ : Set ι) → β)) ≃ (ι → α ⊕ β) := by
  classical
  let assemble (x : Σ S : Set ι, (S → α) × ((Sᶜ : Set ι) → β)) : ι → α ⊕ β :=
    fun i => if hi : i ∈ x.1 then Sum.inl (x.2.1 ⟨i,hi⟩) else Sum.inr (x.2.2 ⟨i,hi⟩)
  apply Equiv.ofBijective assemble
  constructor
  · rintro ⟨S,u,v⟩ ⟨T,x,y⟩ h
    have hST : S=T := by
      ext i
      have hh := congrArg (fun f => (f i).isLeft) h
      by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all [assemble]
    subst T
    congr 1
    apply Prod.ext
    · funext i
      have hh := congrFun h i.val
      simpa only [assemble,dite_eq_left i.property,Sum.inl.injEq] using hh
    · funext i
      have hh := congrFun h i.val
      simpa only [assemble,dite_eq_right i.property,Sum.inr.injEq] using hh
  · intro f
    let S : Set ι := {i | (f i).isLeft}
    let u : S → α := fun i => (f i.val).getLeft i.property
    let v : (Sᶜ : Set ι) → β := fun i => (f i.val).getRight (by
      have hi := i.property
      simpa only [S,Set.mem_compl_iff,Set.mem_ofPred_eq,Sum.not_isLeft] using hi)
    refine ⟨⟨S,u,v⟩,?_⟩
    funext i
    dsimp only [assemble]
    cases hf : f i with
    | inl a => simp [S,u,hf]
    | inr b => simp [S,v,hf]

@[simp] theorem tupleSumSplitEquiv_apply {ι α β : Type} [Fintype ι]
    (S : Set ι) (u : S → α) (v : (Sᶜ : Set ι) → β) :
    tupleSumSplitEquiv ι α β ⟨S,u,v⟩ =
      fun i => if hi : i∈S then Sum.inl (u ⟨i,hi⟩) else Sum.inr (v ⟨i,hi⟩) := by
  classical
  rfl

/-- The sum of `f` over all tuples `ι → α ⊕ β`, regrouped by the set `S` of left-colored
coordinates (the reindexing `tupleSumSplitEquiv`). -/
theorem sum_tuple_sum_split {ι α β : Type} [DecidableEq ι] [Fintype ι] [Fintype α] [Fintype β]
    (f : (ι → α ⊕ β) → ℝ) :
    (∑ x : ι → α ⊕ β, f x) =
      ∑ S : Set ι, ∑ u : S → α, ∑ v : (Sᶜ : Set ι) → β,
        f (fun i => if hi : i∈S then Sum.inl (u ⟨i,hi⟩) else Sum.inr (v ⟨i,hi⟩)) := by
  classical
  have h := (tupleSumSplitEquiv ι α β).sum_comp f
  simpa only [Fintype.sum_sigma,Fintype.sum_prod_type,tupleSumSplitEquiv_apply] using h.symm

/-- A function of the cardinality summed over all subsets of `Fin d`:
`∑_S g |S| = ∑_{h ≤ d} C(d,h) g h`. -/
theorem sum_set_card {d : ℕ} (g : ℕ → ℝ) :
    (∑ S : Set (Fin d), g (Fintype.card S)) =
      ∑ h ∈ range (d+1), (d.choose h : ℝ)*g h := by
  classical
  simp_rw [← Nat.card_eq_fintype_card]
  rw [← Equiv.sum_comp Fintype.finsetEquivSet (fun S : Set (Fin d) => g (Nat.card S))]
  change (∑ S : Finset (Fin d), g (Nat.card (S : Set (Fin d))))=_
  have hc (S : Finset (Fin d)) : Nat.card (S : Set (Fin d))=S.card :=
    (Nat.card_eq_fintype_card (α := S)).trans (Fintype.card_coe S)
  simp_rw [hc]
  rw [← Finset.powerset_univ,Finset.sum_powerset]
  simp only [card_univ,Fintype.card_fin,Finset.sum_powersetCard,nsmul_eq_mul]

/-- The tuple in `Fin d → α ⊕ β` whose first `h` coordinates are `u` (left color) and whose last
`d - h` coordinates are `v` (right color). -/
def tupleHeadTail {d : ℕ} {α β : Type} (h : Fin (d+1))
    (u : Fin h.val → α) (v : Fin (d-h.val) → β) : Fin d → α ⊕ β :=
  fun i => Fin.append (fun r => Sum.inl (u r)) (fun r => Sum.inr (v r))
    (Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ h.isLt)).symm i)

/-- For permutation-invariant `f` and a coordinate set `S` of size `h`, the sum over tuples whose
left-colored coordinates are exactly `S` equals the sum over head/tail tuples
`tupleHeadTail h u v`. -/
theorem sum_fixed_color_set {d : ℕ} {α β : Type} [Fintype α] [Fintype β]
    (f : (Fin d → α ⊕ β) → ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin d)) (x : Fin d → α ⊕ β), f (fun i => x (σ i))=f x)
    (h : Fin (d+1)) (S : Set (Fin d)) (hh : h.val=Fintype.card S) :
    (∑ u : S → α, ∑ v : (Sᶜ : Set (Fin d)) → β,
      f (fun i => if hi : i∈S then Sum.inl (u ⟨i,hi⟩) else Sum.inr (v ⟨i,hi⟩))) =
        ∑ u : Fin h.val → α, ∑ v : Fin (d-h.val) → β, f (tupleHeadTail h u v) := by
  classical
  let k := d-h.val
  have hd : h.val+k=d := Nat.add_sub_of_le (Nat.le_of_lt_succ h.isLt)
  let eS : Fin h.val ≃ S := (finCongr hh).trans (Fintype.equivFin S).symm
  have hc : Fintype.card (Sᶜ : Set (Fin d))=k := by
    simpa only [Fintype.card_fin,← hh,k] using Fintype.card_compl_set S
  let eT : Fin k ≃ (Sᶜ : Set (Fin d)) := (finCongr hc.symm).trans (Fintype.equivFin _).symm
  let σ : Equiv.Perm (Fin d) := (finCongr hd.symm).trans
    (finSumFinEquiv.symm.trans ((eS.sumCongr eT).trans (Equiv.Set.sumCompl S)))
  have hleft (i : Fin h.val) : σ ((finCongr hd) (Fin.castAdd k i))=(eS i).val := by
    simp [σ]
  have hright (i : Fin k) : σ ((finCongr hd) (Fin.natAdd h.val i))=(eT i).val := by
    simp [σ]
  apply Fintype.sum_equiv (Equiv.arrowCongr eS.symm (Equiv.refl α))
  intro u
  apply Fintype.sum_equiv (Equiv.arrowCongr eT.symm (Equiv.refl β))
  intro v
  have heq : (fun i => (if hi : σ i∈S then Sum.inl (u ⟨σ i,hi⟩) else Sum.inr (v ⟨σ i,hi⟩))) =
      tupleHeadTail h (fun r => u (eS r)) (fun r => v (eT r)) := by
    funext i
    obtain ⟨q,rfl⟩ := (finCongr hd).surjective i
    refine Fin.addCases (fun r => ?_) (fun r => ?_) q
    · rw [hleft]
      simp [tupleHeadTail,(eS r).property]
      change Sum.inl (u (eS r)) = Fin.append (fun r => Sum.inl (u (eS r)))
        (fun r => Sum.inr (v (eT r))) (Fin.castAdd (d-h.val) r)
      rw [Fin.append_left]
    · rw [hright]
      simp [tupleHeadTail]
      exact (eT r).property
  exact (hsym σ _).symm.trans (congrArg f heq)


/-- For permutation-invariant `f`, the sum over all two-colored tuples equals
`∑ₕ C(d,h) ∑ᵤ ∑ᵥ f (tupleHeadTail h u v)`. -/
theorem sum_symmetric_tuple_sum {d : ℕ} {α β : Type} [Fintype α] [Fintype β]
    (f : (Fin d → α ⊕ β) → ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin d)) (x : Fin d → α ⊕ β), f (fun i => x (σ i))=f x) :
    (∑ x : Fin d → α ⊕ β, f x) =
      ∑ h : Fin (d+1), (d.choose h.val : ℝ)*
        ∑ u : Fin h.val → α, ∑ v : Fin (d-h.val) → β, f (tupleHeadTail h u v) := by
  classical
  let g (h : ℕ) : ℝ := if hh : h ≤ d then
    ∑ u : Fin h → α, ∑ v : Fin (d-h) → β, f (tupleHeadTail ⟨h,by omega⟩ u v) else 0
  have hset (S : Set (Fin d)) :
      (∑ u : S → α, ∑ v : (Sᶜ : Set (Fin d)) → β,
        f (fun i => if hi : i∈S then Sum.inl (u ⟨i,hi⟩) else Sum.inr (v ⟨i,hi⟩))) =
          g (Fintype.card S) := by
    let h : Fin (d+1) := ⟨Fintype.card S,by
      have hc := Fintype.card_le_of_injective (fun i : S => i.val) Subtype.val_injective
      simp only [Fintype.card_fin] at hc
      omega⟩
    dsimp only [g]
    rw [dite_eq_left (Nat.le_of_lt_succ h.isLt)]
    exact sum_fixed_color_set f hsym h S rfl
  calc
    _ = ∑ S : Set (Fin d), ∑ u : S → α, ∑ v : (Sᶜ : Set (Fin d)) → β,
        f (fun i => if hi : i∈S then Sum.inl (u ⟨i,hi⟩) else Sum.inr (v ⟨i,hi⟩)) :=
      by
        exact sum_tuple_sum_split f
    _ = ∑ S : Set (Fin d), g (Fintype.card S) := by
      exact sum_congr rfl (fun S hS => hset S)
    _ = ∑ h ∈ range (d+1), (d.choose h : ℝ)*g h := by
      exact sum_set_card g
    _ = ∑ h : Fin (d+1), (d.choose h.val : ℝ)*g h.val :=
      (Fin.sum_univ_eq_sum_range (fun h => (d.choose h : ℝ)*g h) (d+1)).symm
    _ = _ := by
      apply sum_congr rfl
      intro h hh
      simp only [g,dite_eq_left (Nat.le_of_lt_succ h.isLt)]

end ForMathlib
