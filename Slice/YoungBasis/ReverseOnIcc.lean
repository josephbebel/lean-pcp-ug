import Slice.YoungBasis.Basic
import Slice.YoungBasis.Involution.Basic
import Boolean.Polynomial.Permute
open Finset

namespace Slice
open Boolean

open BigOperators

/-!
# Invariance of `chiAB` under `reverseOnIcc`

If a permutation `σ` fixes every element of `A ∪ B`, then permuting the variables of `χ_{A,B}`
by `σ` leaves it unchanged (`chiAB_permute_eq_self_of_perm_fix_union`). In particular this holds
for the reversal `reverseOnIcc a b` of an interval `[a, b]` disjoint from `A ∪ B`
(`chiAB_permute_reverseOnIcc_eq_self_of_disjoint`).
-/

section FixUnion

variable {n : ℕ} [DecidableEq (Fin n)]

/-- If `σ` fixes every element of `A ∪ B`, the coefficient of `χ_{A,B}` at `σ⁻¹(S)` equals its
coefficient at `S`. -/
lemma chiAB_coeff_image_eq_of_perm_fix_union
    (A B S : Finset (Fin n)) (hcard : A.card = B.card)
    (σ : Equiv.Perm (Fin n))
    (hfix : ∀ x ∈ A ∪ B, σ x = x) :
    YoungBasis.chiAB_coeff (n := n) A B (S.image σ.symm) =
      YoungBasis.chiAB_coeff (n := n) A B S := by
  classical
  -- `σ` fixes all elements of `A ∪ B`, hence also `σ.symm`.
  have hfix_symm : ∀ x ∈ A ∪ B, σ.symm x = x := by
    intro x hx
    have hx' := hfix x hx
    have := congrArg σ.symm hx'
    simpa [eq_comm] using this
  have hmem_union : ∀ x, x ∈ A ∪ B ↔ σ.symm x ∈ A ∪ B := by
    intro x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hxA | hxB
      · have hfixA : σ.symm x = x := hfix_symm x (Finset.mem_union.mpr (Or.inl hxA))
        have hxA' : σ.symm x ∈ A := by
          exact Eq.ndrec hxA hfixA.symm
        exact Finset.mem_union.mpr (Or.inl hxA')
      · have hfixB : σ.symm x = x := hfix_symm x (Finset.mem_union.mpr (Or.inr hxB))
        have hxB' : σ.symm x ∈ B := by
          exact Eq.ndrec hxB hfixB.symm
        exact Finset.mem_union.mpr (Or.inr hxB')
    · intro hx
      rcases Finset.mem_union.mp hx with hxA | hxB
      · have hfixA : σ (σ.symm x) = σ.symm x :=
          hfix _ (Finset.mem_union.mpr (Or.inl hxA))
        have hxEq : x = σ.symm x := by
          calc
            x = σ (σ.symm x) := (Equiv.apply_symm_apply σ x).symm
            _ = σ.symm x := hfixA
        have hxA' : x ∈ A := by
          exact Eq.ndrec hxA hxEq.symm
        exact Finset.mem_union.mpr (Or.inl hxA')
      · have hfixB : σ (σ.symm x) = σ.symm x :=
          hfix _ (Finset.mem_union.mpr (Or.inr hxB))
        have hxEq : x = σ.symm x := by
          calc
            x = σ (σ.symm x) := (Equiv.apply_symm_apply σ x).symm
            _ = σ.symm x := hfixB
        have hxB' : x ∈ B := by
          exact Eq.ndrec hxB hxEq.symm
        exact Finset.mem_union.mpr (Or.inr hxB')
  -- Membership of paired elements is preserved in the image.
  have hmem_left :
      ∀ i : Fin A.card,
        (A.orderEmbOfFin rfl i ∈ S.image σ.symm) ↔
          (A.orderEmbOfFin rfl i ∈ S) := by
    intro i
    have hA : A.orderEmbOfFin rfl i ∈ A := by
      simp [Finset.orderEmbOfFin_mem]
    have hfixA : σ (A.orderEmbOfFin rfl i) = A.orderEmbOfFin rfl i :=
      hfix _ (Finset.mem_union.mpr (Or.inl hA))
    constructor
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨y, hyS, hxy⟩
      have : y = A.orderEmbOfFin rfl i := by
        have := congrArg σ hxy
        simpa [hfixA] using this
      simpa [this] using hyS
    · intro hmem
      refine Finset.mem_image.mpr ?_
      refine ⟨A.orderEmbOfFin rfl i, hmem, ?_⟩
      have hfixA' : σ.symm (A.orderEmbOfFin rfl i) = A.orderEmbOfFin rfl i :=
        hfix_symm _ (Finset.mem_union.mpr (Or.inl hA))
      simp [hfixA']
  have hmem_right :
      ∀ i : Fin A.card,
        (B.orderEmbOfFin hcard.symm i ∈ S.image σ.symm) ↔
          (B.orderEmbOfFin hcard.symm i ∈ S) := by
    intro i
    have hB : B.orderEmbOfFin hcard.symm i ∈ B := by
      simp [Finset.orderEmbOfFin_mem]
    have hfixB : σ (B.orderEmbOfFin hcard.symm i) = B.orderEmbOfFin hcard.symm i :=
      hfix _ (Finset.mem_union.mpr (Or.inr hB))
    constructor
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨y, hyS, hxy⟩
      have : y = B.orderEmbOfFin hcard.symm i := by
        have := congrArg σ hxy
        simpa [hfixB] using this
      simpa [this] using hyS
    · intro hmem
      refine Finset.mem_image.mpr ?_
      refine ⟨B.orderEmbOfFin hcard.symm i, hmem, ?_⟩
      have hfixB' : σ.symm (B.orderEmbOfFin hcard.symm i) = B.orderEmbOfFin hcard.symm i :=
        hfix_symm _ (Finset.mem_union.mpr (Or.inr hB))
      simp [hfixB']
  have hmem_of_fix_left :
      ∀ x ∈ A, (x ∈ S.image σ.symm ↔ x ∈ S) := by
    intro x hxA
    have hfixA : σ x = x := hfix _ (Finset.mem_union.mpr (Or.inl hxA))
    constructor
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨y, hyS, hxy⟩
      have : y = x := by
        have := congrArg σ hxy
        simpa [hfixA] using this
      simpa [this] using hyS
    · intro hmem
      refine Finset.mem_image.mpr ?_
      refine ⟨x, hmem, ?_⟩
      have hfixA' : σ.symm x = x := hfix_symm _ (Finset.mem_union.mpr (Or.inl hxA))
      simp [hfixA']
  -- Subset condition preserved.
  have hsubset :
      (S.image σ.symm ⊆ A ∪ B) ↔ (S ⊆ A ∪ B) := by
    constructor
    · intro hsub x hx
      -- x ∈ S ⇒ σ.symm x ∈ S.image σ.symm, and σ.symm x = x if x ∈ A ∪ B
      have hx' : σ.symm x ∈ S.image σ.symm := by
        refine Finset.mem_image.mpr ?_
        refine ⟨x, hx, rfl⟩
      have hmem := hsub hx'
      exact (hmem_union x).2 hmem
    · intro hsub x hx
      rcases Finset.mem_image.mp hx with ⟨y, hyS, rfl⟩
      have hyAB := hsub hyS
      -- `σ.symm` preserves `A ∪ B`.
      exact (hmem_union y).1 hyAB
  have hcardS : (S.image σ.symm).card = S.card := by
    simpa using
      (Finset.card_image_of_injective (f := σ.symm) (s := S) (σ.symm.injective))
  -- Preserve picksOneOfPair.
  have hpick :
      (∀ i : Fin A.card, YoungBasis.picksOneOfPair (n := n) A B (S.image σ.symm) hcard i = true) ↔
        (∀ i : Fin A.card, YoungBasis.picksOneOfPair (n := n) A B S hcard i = true) := by
    constructor
    · intro h i
      have h' := h i
      have hxor :
          Xor (A.orderEmbOfFin rfl i ∈ S.image σ.symm)
               (B.orderEmbOfFin hcard.symm i ∈ S.image σ.symm) := by
        exact (YoungBasis.picksOneOfPair_eq_true_iff (n := n) A B (S.image σ.symm) hcard i).1 h'
      have hxor' :
          Xor (A.orderEmbOfFin rfl i ∈ S) (B.orderEmbOfFin hcard.symm i ∈ S) := by
        rcases hxor with ⟨hA, hB⟩ | ⟨hB, hA⟩
        · exact Or.inl ⟨(hmem_left i).1 hA, by
            intro hB'
            exact hB ((hmem_right i).2 hB')⟩
        · exact Or.inr ⟨(hmem_right i).1 hB, by
            intro hA'
            exact hA ((hmem_left i).2 hA')⟩
      exact (YoungBasis.picksOneOfPair_eq_true_iff (n := n) A B S hcard i).2 hxor'
    · intro h i
      have h' := h i
      have hxor :
          Xor (A.orderEmbOfFin rfl i ∈ S) (B.orderEmbOfFin hcard.symm i ∈ S) := by
        exact (YoungBasis.picksOneOfPair_eq_true_iff (n := n) A B S hcard i).1 h'
      have hxor' :
          Xor (A.orderEmbOfFin rfl i ∈ S.image σ.symm)
               (B.orderEmbOfFin hcard.symm i ∈ S.image σ.symm) := by
        rcases hxor with ⟨hA, hB⟩ | ⟨hB, hA⟩
        · exact Or.inl ⟨(hmem_left i).2 hA, by
            intro hB'
            exact hB ((hmem_right i).1 hB')⟩
        · exact Or.inr ⟨(hmem_right i).2 hB, by
            intro hA'
            exact hA ((hmem_left i).1 hA')⟩
      exact (YoungBasis.picksOneOfPair_eq_true_iff (n := n) A B (S.image σ.symm) hcard i).2 hxor'
  by_cases hcond :
      Disjoint A B ∧ S ⊆ A ∪ B ∧ S.card = A.card ∧
        (∀ i : Fin A.card, YoungBasis.picksOneOfPair (n := n) A B S hcard i = true)
  · have hcond' :
        Disjoint A B ∧ S.image σ.symm ⊆ A ∪ B ∧ (S.image σ.symm).card = A.card ∧
          (∀ i : Fin A.card, YoungBasis.picksOneOfPair (n := n) A B (S.image σ.symm) hcard i = true) := by
      refine ⟨hcond.1, ?_, ?_, ?_⟩
      · exact (hsubset).2 hcond.2.1
      · simp [hcardS, hcond.2.2.1]
      · exact (hpick).2 hcond.2.2.2
    have himage : S.image σ.symm = S := by
      apply Finset.ext
      intro x
      constructor
      · intro hx
        rcases Finset.mem_image.mp hx with ⟨y, hyS, rfl⟩
        have hyAB := hcond.2.1 hyS
        have hfix' := hfix_symm _ hyAB
        simpa [hfix'] using hyS
      · intro hx
        have hxAB := hcond.2.1 hx
        have hfix' := hfix_symm _ hxAB
        refine Finset.mem_image.mpr ?_
        refine ⟨x, hx, ?_⟩
        simp [hfix']
    have hcondB :
        Disjoint A B ∧ S ⊆ A ∪ B ∧ S.card = B.card ∧
          (∀ i : Fin A.card, YoungBasis.picksOneOfPair (n := n) A B S hcard i = true) := by
      simpa [hcard] using hcond
    have hcondB' :
        Disjoint A B ∧ S.image σ.symm ⊆ A ∪ B ∧ (S.image σ.symm).card = B.card ∧
          (∀ i : Fin A.card, YoungBasis.picksOneOfPair (n := n) A B (S.image σ.symm) hcard i = true) := by
      simpa [hcard] using hcond'
    -- With `S.image σ.symm = S`, the coefficients are identical.
    simp [YoungBasis.chiAB_coeff, hcard, hcondB, himage]
  · have hcond' :
        ¬ (Disjoint A B ∧ S.image σ.symm ⊆ A ∪ B ∧ (S.image σ.symm).card = A.card ∧
          (∀ i : Fin A.card, YoungBasis.picksOneOfPair (n := n) A B (S.image σ.symm) hcard i = true)) := by
      intro h
      apply hcond
      refine ⟨h.1, (hsubset).1 h.2.1, ?_, ?_⟩
      · simpa [hcardS] using h.2.2.1
      · exact (hpick).1 h.2.2.2
    have hcondB :
        ¬ (Disjoint A B ∧ S ⊆ A ∪ B ∧ S.card = B.card ∧
          (∀ i : Fin A.card, YoungBasis.picksOneOfPair (n := n) A B S hcard i = true)) := by
      intro h
      apply hcond
      simpa [hcard] using h
    have hcondB' :
        ¬ (Disjoint A B ∧ S.image σ.symm ⊆ A ∪ B ∧ (S.image σ.symm).card = B.card ∧
          (∀ i : Fin A.card, YoungBasis.picksOneOfPair (n := n) A B (S.image σ.symm) hcard i = true)) := by
      intro h
      apply hcond'
      simpa [hcard] using h
    -- Reduce both sides to 0 by the false conditions.
    have hleft :
        (if Disjoint A B ∧ S.image σ.symm ⊆ A ∪ B ∧ (S.image σ.symm).card = B.card ∧
            (∀ i : Fin A.card,
              YoungBasis.picksOneOfPair (n := n) A B (S.image σ.symm) hcard i = true)
          then (-1 : ℝ) ^ (B.card - (S.image σ.symm ∩ A).card) else 0) = 0 := by
      by_cases hP :
          Disjoint A B ∧ S.image σ.symm ⊆ A ∪ B ∧ (S.image σ.symm).card = B.card ∧
            (∀ i : Fin A.card,
              YoungBasis.picksOneOfPair (n := n) A B (S.image σ.symm) hcard i = true)
      · exact (hcondB' hP).elim
      · simp [hP]
    have hright :
        (if Disjoint A B ∧ S ⊆ A ∪ B ∧ S.card = B.card ∧
            (∀ i : Fin A.card, YoungBasis.picksOneOfPair (n := n) A B S hcard i = true)
          then (-1 : ℝ) ^ (B.card - (S ∩ A).card) else 0) = 0 := by
      by_cases hP :
          Disjoint A B ∧ S ⊆ A ∪ B ∧ S.card = B.card ∧
            (∀ i : Fin A.card, YoungBasis.picksOneOfPair (n := n) A B S hcard i = true)
      · exact (hcondB hP).elim
      · simp [hP]
    have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
      exact Subsingleton.elim _ _
    cases hinst
    have hleft' :
        YoungBasis.chiAB_coeff (n := n) A B (S.image σ.symm) = 0 := by
      simpa [YoungBasis.chiAB_coeff, hcard] using hleft
    have hright' :
        YoungBasis.chiAB_coeff (n := n) A B S = 0 := by
      simpa [YoungBasis.chiAB_coeff, hcard] using hright
    simp [hleft', hright']

/-- If `σ` fixes every element of `A ∪ B`, then permuting `χ_{A,B}` by `σ` leaves it unchanged. -/
lemma chiAB_permute_eq_self_of_perm_fix_union
    (A B : Finset (Fin n)) (hcard : A.card = B.card)
    (σ : Equiv.Perm (Fin n))
    (hfix : ∀ x ∈ A ∪ B, σ x = x) :
    MultilinearPoly.permute σ (YoungBasis.chiAB (n := n) A B) =
      YoungBasis.chiAB (n := n) A B := by
  classical
  ext S
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  cases hinst
  simpa [MultilinearPoly.coeff_permute, YoungBasis.chiAB] using
    chiAB_coeff_image_eq_of_perm_fix_union (n := n) (A := A) (B := B) (S := S)
      hcard (σ := σ) hfix

end FixUnion

section ReverseOnIcc

variable {n : ℕ} [DecidableEq (Fin n)]

/-- If the interval `[a, b]` is disjoint from `A ∪ B`, then `χ_{A,B}` is invariant under the
reversal `reverseOnIcc a b`. -/
lemma chiAB_permute_reverseOnIcc_eq_self_of_disjoint
    (A B : Finset (Fin n)) (hcard : A.card = B.card)
    (a b : Fin n)
    (hdisj : Disjoint (A ∪ B) (Finset.Icc a b)) :
    MultilinearPoly.permute (reverseOnIcc (n := n) a b) (YoungBasis.chiAB (n := n) A B) =
      YoungBasis.chiAB (n := n) A B := by
  classical
  -- `reverseOnIcc` fixes points outside the interval.
  have hfix : ∀ x ∈ A ∪ B, reverseOnIcc (n := n) a b x = x := by
    intro x hx
    have hx' : x ∉ Finset.Icc a b := by
      intro hxI
      exact (Finset.disjoint_left.mp hdisj) hx hxI
    simpa using (reverseOnIcc_eq_of_not_mem (n := n) (a := a) (b := b) (x := x) hx')
  exact chiAB_permute_eq_self_of_perm_fix_union (n := n) (A := A) (B := B) hcard
    (σ := reverseOnIcc (n := n) a b) hfix

end ReverseOnIcc

end Slice
