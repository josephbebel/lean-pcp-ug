import Mathlib.LinearAlgebra.Basis.Prod
import Grassmann.Subspace.DirectSum

/-!
# Bases for sums of disjoint submodules

If two submodules are disjoint, bases of the two pieces combine into a basis of
their sum by the pair-sum equivalence.
-/

noncomputable section

namespace Grassmann

open Module

universe u v x y

variable {K : Type u} {E : Type v} {ι : Type x} {κ : Type y}
variable [DivisionRing K] [AddCommGroup E] [Module K E]

/-- Combine bases of two disjoint submodules into a basis of their sum. -/
def submodulePairSumBasisSup (A B : Submodule K E) (hdis : Disjoint A B)
    (a : Basis ι K A) (b : Basis κ K B) : Basis (ι ⊕ κ) K ↥(A ⊔ B) :=
  (a.prod b).map (submodulePairSumEquivSup A B hdis)

@[simp] theorem submodulePairSumBasisSup_apply_inl (A B : Submodule K E)
    (hdis : Disjoint A B) (a : Basis ι K A) (b : Basis κ K B) (i : ι) :
    ((submodulePairSumBasisSup A B hdis a b (Sum.inl i) : ↥(A ⊔ B)) : E) = a i := by
  simp [submodulePairSumBasisSup]

@[simp] theorem submodulePairSumBasisSup_apply_inr (A B : Submodule K E)
    (hdis : Disjoint A B) (a : Basis ι K A) (b : Basis κ K B) (j : κ) :
    ((submodulePairSumBasisSup A B hdis a b (Sum.inr j) : ↥(A ⊔ B)) : E) = b j := by
  simp [submodulePairSumBasisSup]

/--
Direct-sum shear: if `A` and `B` are disjoint, then a left block in `A`
together with a right block in `B` remains linearly independent after adding
arbitrary `A`-noise to each right-block vector.
-/
theorem submodulePairSum_rightNoise_linearIndependent {A B : Submodule K E}
    (hdis : Disjoint A B) (a : ι → A) (b : κ → B) (noise : κ → A)
    (ha : LinearIndependent K a) (hb : LinearIndependent K b) :
    LinearIndependent K
      (Sum.elim (fun i => ((a i : A) : E))
        (fun j => ((noise j : A) : E) + ((b j : B) : E))) := by
  let left : ι → A × B := fun i => (a i, 0)
  let right : κ → A × B := fun j => (noise j, b j)
  have hleftProj :
      LinearIndependent K ((LinearMap.fst K A B) ∘ left) := by
    have hfun : (LinearMap.fst K A B) ∘ left = a := by
      funext i
      rfl
    rw [hfun]
    exact ha
  have hleft : LinearIndependent K left :=
    LinearIndependent.of_comp (LinearMap.fst K A B) hleftProj
  have hrightProj :
      LinearIndependent K ((LinearMap.snd K A B) ∘ right) := by
    have hfun : (LinearMap.snd K A B) ∘ right = b := by
      funext j
      rfl
    rw [hfun]
    exact hb
  have hright : LinearIndependent K right :=
    LinearIndependent.of_comp (LinearMap.snd K A B) hrightProj
  have hleft_le :
      Submodule.span K (Set.range left) ≤ LinearMap.ker (LinearMap.snd K A B) := by
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    simp [left]
  have hdisProd :
      Disjoint (Submodule.span K (Set.range left)) (Submodule.span K (Set.range right)) :=
    Disjoint.mono_left hleft_le (Submodule.range_ker_disjoint hrightProj).symm
  have hprod : LinearIndependent K (Sum.elim left right) :=
    LinearIndependent.sum_type hleft hright hdisProd
  have hmap :=
    LinearIndependent.map (R := K) (v := Sum.elim left right) hprod
      (f := submodulePairSumMap A B) (by
        rw [ker_submodulePairSumMap_eq_bot hdis]
        exact disjoint_bot_right)
  have hfamily :
      (submodulePairSumMap A B ∘ Sum.elim left right) =
        Sum.elim (fun i => ((a i : A) : E))
          (fun j => ((noise j : A) : E) + ((b j : B) : E)) := by
    funext s
    cases s with
    | inl i =>
        simp [left, submodulePairSumMap]
    | inr j =>
        rfl
  rw [hfamily] at hmap
  exact hmap

/--
Direct-sum shear span: if the left block spans `A` and the right block spans
`B`, then adding arbitrary `A`-noise to the right-block vectors does not change
the ambient span `A ⊔ B`.
-/
theorem submodulePairSum_rightNoise_span {A B : Submodule K E}
    (a : ι → A) (b : κ → B) (noise : κ → A)
    (ha : Submodule.span K (Set.range fun i => ((a i : A) : E)) = A)
    (hb : Submodule.span K (Set.range fun j => ((b j : B) : E)) = B) :
    Submodule.span K
        (Set.range (Sum.elim (fun i => ((a i : A) : E))
          (fun j => ((noise j : A) : E) + ((b j : B) : E)))) =
      A ⊔ B := by
  let family : ι ⊕ κ → E :=
    Sum.elim (fun i => ((a i : A) : E))
      (fun j => ((noise j : A) : E) + ((b j : B) : E))
  let S := Submodule.span K (Set.range family)
  have hA_le : A ≤ S := by
    rw [← ha]
    apply Submodule.span_mono
    rintro x ⟨i, rfl⟩
    exact ⟨Sum.inl i, rfl⟩
  have hB_le : B ≤ S := by
    rw [← hb]
    rw [Submodule.span_le]
    rintro x ⟨j, rfl⟩
    have hnoise : ((noise j : A) : E) ∈ S := hA_le (noise j).2
    have hsum : ((noise j : A) : E) + ((b j : B) : E) ∈ S :=
      Submodule.subset_span ⟨Sum.inr j, rfl⟩
    have hdiff : ((noise j : A) : E) + ((b j : B) : E) - ((noise j : A) : E) ∈ S :=
      S.sub_mem hsum hnoise
    have heq :
        ((noise j : A) : E) + ((b j : B) : E) - ((noise j : A) : E) =
          ((b j : B) : E) := by
      abel
    rwa [heq] at hdiff
  change S = A ⊔ B
  refine le_antisymm ?_ (sup_le hA_le hB_le)
  rw [Submodule.span_le]
  rintro x ⟨s, rfl⟩
  cases s with
  | inl i =>
      exact (show A ≤ A ⊔ B from le_sup_left) (a i).2
  | inr j =>
      exact (A ⊔ B).add_mem
        ((show A ≤ A ⊔ B from le_sup_left) (noise j).2)
        ((show B ≤ A ⊔ B from le_sup_right) (b j).2)

end Grassmann
