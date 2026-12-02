import Slice.YoungBasis.Basic
import Slice.Harmonic.Extension.Defs
import Slice.Harmonic.JohnsonEigenvalue
import Slice.Harmonic.FallingFactorialApprox
import Boolean.Cube.L2
import Slice.YoungBasis.Orthogonality.Basic
open Finset

namespace Slice
open Boolean

open BigOperators

/-!
# Sign change of `chiAB` under a paired transposition

Let `A` and `B` be disjoint sets of equal size, and let `a_j`, `b_j` be the `j`-th smallest
elements of `A` and `B`. The Young-basis product `chiAB A B = ∏_i (x_{a_i} - x_{b_i})` changes sign
when the variables `x_{a_j}` and `x_{b_j}` are exchanged. This file proves this at three levels:
the support condition `chiABCond` is invariant under the swap (`chiABCond_swap_pair_iff`), each
coefficient changes sign (`chiAB_coeff_swap_pair_eq_neg`), and hence the polynomial
(`chiAB_permute_swap_pair_eq_neg`) and its restriction to the slice
(`restrictSlice_chiAB_swap_pair_eq_neg`) are negated. These sign-reversing swaps are used in the
involution proofs of orthogonality of the Young basis.
-/

section ChiABSwap

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- Exchanging the `j`-th paired elements `a_j ∈ A`, `b_j ∈ B` maps sets satisfying `chiABCond`
to sets satisfying `chiABCond`. -/
lemma chiABCond_swap_pair {A B S : Finset (Fin n)} (hcard : A.card = B.card)
    (hdisj : Disjoint A B) (j : Fin A.card)
    (hcond : YoungBasis.chiABCond (n := n) A B hcard S) :
    YoungBasis.chiABCond (n := n) A B hcard
      (YoungBasis.swapFinset (n := n) (A.orderEmbOfFin rfl j) (B.orderEmbOfFin hcard.symm j) S) := by
  classical
  -- Normalize the `DecidableEq` instance to avoid definitional equality issues.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  let a : Fin n := A.orderEmbOfFin rfl j
  let b : Fin n := B.orderEmbOfFin hcard.symm j
  have haA : a ∈ A := by simp [a]
  have hbB : b ∈ B := by simp [b]
  rcases hcond with ⟨hdisj', hsub, hcardS, hpick⟩
  -- The swapped set stays inside `A ∪ B`.
  have hsub' :
      YoungBasis.swapFinset (n := n) a b S ⊆ A ∪ B := by
    intro x hx
    have hx' :
        Equiv.swap a b x ∈ S := by
      simpa [YoungBasis.mem_swapFinset_iff, a, b] using hx
    -- Since `S ⊆ A ∪ B`, the swapped element is in `A ∪ B`, hence so is `x`.
    have hxAB : Equiv.swap a b x ∈ A ∪ B := hsub hx'
    -- `A ∪ B` is swap-invariant because both swap points are in `A ∪ B`.
    have hmemA : a ∈ A ∪ B := by
      exact Finset.mem_union.mpr (Or.inl haA)
    have hmemB : b ∈ A ∪ B := by
      exact Finset.mem_union.mpr (Or.inr hbB)
    -- Swap preserves membership in `A ∪ B`.
    have hswapAB :
        Equiv.swap a b x ∈ A ∪ B ↔ x ∈ A ∪ B := by
      -- Case on x = a or x = b; otherwise swap fixes x.
      by_cases hxa : x = a
      · subst hxa
        simp [hmemA, hmemB]
      by_cases hxb : x = b
      · subst hxb
        simp [hmemA, hmemB]
      have hfix :
          Equiv.swap a b x = x := by
        simp [Equiv.swap_apply_def, hxa, hxb]
      simp [hfix]
    exact (hswapAB.mp hxAB)
  -- Cardinality preserved by swap.
  have hcardS' :
      (YoungBasis.swapFinset (n := n) a b S).card =
        B.card := by
    simpa [YoungBasis.swapFinset_card (n := n) (a := a) (b := b) (S := S), a, b] using hcardS
  -- Show `picksOneOfPair` is preserved.
  have hpick' :
      ∀ i : Fin A.card,
        YoungBasis.picksOneOfPair (n := n) A B
            (YoungBasis.swapFinset (n := n) a b S)
            hcard i = true := by
    intro i
    by_cases hij : i = j
    · subst hij
      -- For the swapped pair, membership of `a,b` is toggled, so XOR remains true.
      have hxor :
          Xor (a ∈ S) (b ∈ S) := by
        simpa [a, b] using
          (YoungBasis.picksOneOfPair_eq_true_iff (n := n) A B S hcard i).1 (hpick i)
      have hxor' :
          Xor (a ∈ YoungBasis.swapFinset (n := n) a b S)
              (b ∈ YoungBasis.swapFinset (n := n) a b S) := by
        -- Swapping a and b exchanges their membership.
        have ha :
            (a ∈ YoungBasis.swapFinset (n := n) a b S) ↔ (b ∈ S) := by
          exact YoungBasis.mem_swapFinset_left_iff (n := n) (a := a) (b := b) (S := S)
        have hb :
            (b ∈ YoungBasis.swapFinset (n := n) a b S) ↔ (a ∈ S) := by
          exact YoungBasis.mem_swapFinset_right_iff (n := n) (a := a) (b := b) (S := S)
        rcases hxor with ⟨haS, hbS⟩ | ⟨hbS, haS⟩
        · have haSwap : a ∉ YoungBasis.swapFinset (n := n) a b S := by
            intro haSwap
            exact hbS (ha.mp haSwap)
          have hbSwap : b ∈ YoungBasis.swapFinset (n := n) a b S := hb.mpr haS
          exact Or.inr ⟨hbSwap, haSwap⟩
        · have hbSwap : b ∉ YoungBasis.swapFinset (n := n) a b S := by
            intro hbSwap
            exact haS (hb.mp hbSwap)
          have haSwap : a ∈ YoungBasis.swapFinset (n := n) a b S := ha.mpr hbS
          exact Or.inl ⟨haSwap, hbSwap⟩
      exact (YoungBasis.picksOneOfPair_eq_true_iff (n := n) A B _ hcard i).2 hxor'
    · -- For other pairs, the swap doesn't change membership of their elements.
      have hA_ne : A.orderEmbOfFin rfl i ≠ A.orderEmbOfFin rfl j := by
        intro hEq
        exact hij ((A.orderEmbOfFin rfl).injective hEq)
      have hB_ne : B.orderEmbOfFin hcard.symm i ≠ B.orderEmbOfFin hcard.symm j := by
        intro hEq
        exact hij ((B.orderEmbOfFin hcard.symm).injective hEq)
      have hA_neB : A.orderEmbOfFin rfl i ≠ B.orderEmbOfFin hcard.symm j := by
        intro hEq
        have : A.orderEmbOfFin rfl i ∈ B := by
          rw [hEq]
          simp
        exact (Finset.disjoint_left.mp hdisj) (by simp) this
      have hB_neA : B.orderEmbOfFin hcard.symm i ≠ A.orderEmbOfFin rfl j := by
        intro hEq
        have : B.orderEmbOfFin hcard.symm i ∈ A := by
          rw [hEq]
          simp
        exact (Finset.disjoint_left.mp hdisj) this (by simp)
      -- Membership of the `i`-pair elements is unchanged by the swap.
      have hmemA :
          (A.orderEmbOfFin rfl i ∈
              YoungBasis.swapFinset (n := n) a b S) ↔
            (A.orderEmbOfFin rfl i ∈ S) := by
        simpa using
          (YoungBasis.mem_swapFinset_iff_of_ne (n := n) (a := a)
            (b := b) (x := A.orderEmbOfFin rfl i) (S := S)
            hA_ne hA_neB)
      have hmemB :
          (B.orderEmbOfFin hcard.symm i ∈
              YoungBasis.swapFinset (n := n) a b S) ↔
            (B.orderEmbOfFin hcard.symm i ∈ S) := by
        simpa using
          (YoungBasis.mem_swapFinset_iff_of_ne (n := n) (a := a)
            (b := b) (x := B.orderEmbOfFin hcard.symm i) (S := S)
            hB_neA hB_ne)
      have hxor :
          Xor (A.orderEmbOfFin rfl i ∈ S) (B.orderEmbOfFin hcard.symm i ∈ S) := by
        simpa using (YoungBasis.picksOneOfPair_eq_true_iff (n := n) A B S hcard i).1 (hpick i)
      have hxor' :
          Xor (A.orderEmbOfFin rfl i ∈ YoungBasis.swapFinset (n := n) a b S)
                (B.orderEmbOfFin hcard.symm i ∈ YoungBasis.swapFinset (n := n) a b S) := by
        rcases hxor with ⟨haS, hbS⟩ | ⟨hbS, haS⟩
        · have haSwap : A.orderEmbOfFin rfl i ∈ YoungBasis.swapFinset (n := n) a b S :=
            (hmemA.mpr haS)
          have hbSwap : B.orderEmbOfFin hcard.symm i ∉ YoungBasis.swapFinset (n := n) a b S := by
            intro hbSwap
            exact hbS (hmemB.mp hbSwap)
          exact Or.inl ⟨haSwap, hbSwap⟩
        · have hbSwap : B.orderEmbOfFin hcard.symm i ∈ YoungBasis.swapFinset (n := n) a b S :=
            (hmemB.mpr hbS)
          have haSwap : A.orderEmbOfFin rfl i ∉ YoungBasis.swapFinset (n := n) a b S := by
            intro haSwap
            exact haS (hmemA.mp haSwap)
          exact Or.inr ⟨hbSwap, haSwap⟩
      exact (YoungBasis.picksOneOfPair_eq_true_iff (n := n) A B _ hcard i).2 hxor'
  exact ⟨hdisj', hsub', hcardS', hpick'⟩

end ChiABSwap

section ChiABCoeffSwap

variable {n : ℕ} [DecidableEq (Fin n)]

lemma sub_pred_eq_add_one {a x : ℕ} (hx : x ≤ a) (hxpos : 1 ≤ x) :
    a - (x - 1) = a - x + 1 := by
  have hle' : x - 1 ≤ a := le_trans (Nat.sub_le _ _) hx
  apply (Nat.sub_eq_iff_eq_add hle').2
  calc
    a = (a - x) + x := by
          simpa using (Nat.sub_add_cancel hx).symm
    _ = (a - x) + (1 + (x - 1)) := by
          have hx' : 1 + (x - 1) = x := by
            have hx'' : x - 1 + 1 = x := Nat.sub_add_cancel hxpos
            simpa [Nat.add_comm] using hx''
          simp [hx']
    _ = (a - x + 1) + (x - 1) := by
          simp [Nat.add_assoc, ]

/-- The support condition `chiABCond A B` is invariant under exchanging the `j`-th paired
elements of `A` and `B`. -/
lemma chiABCond_swap_pair_iff {A B S : Finset (Fin n)} (hcard : A.card = B.card)
    (hdisj : Disjoint A B) (j : Fin A.card) :
    YoungBasis.chiABCond (n := n) A B hcard
        (YoungBasis.swapFinset (n := n) (A.orderEmbOfFin rfl j) (B.orderEmbOfFin hcard.symm j) S) ↔
      YoungBasis.chiABCond (n := n) A B hcard S := by
  classical
  -- Normalize the `DecidableEq` instance to avoid definitional equality issues.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  constructor
  · intro hcond
    have hcond' :=
      chiABCond_swap_pair (n := n) (A := A) (B := B) hcard hdisj j hcond
    -- `swapFinset` is an involution, so swap twice gives back `S`.
    have hswap :
        YoungBasis.swapFinset (n := n) (A.orderEmbOfFin rfl j) (B.orderEmbOfFin hcard.symm j)
          (YoungBasis.swapFinset (n := n) (A.orderEmbOfFin rfl j) (B.orderEmbOfFin hcard.symm j) S) = S := by
      ext x
      by_cases hxa : x = A.orderEmbOfFin rfl j
      · subst hxa
        simp []
      by_cases hxb : x = B.orderEmbOfFin hcard.symm j
      · subst hxb
        simp []
      -- swap fixes x when x ≠ a,b.
      have hfix :
          Equiv.swap (A.orderEmbOfFin rfl j) (B.orderEmbOfFin hcard.symm j) x = x := by
        simp [Equiv.swap_apply_def, hxa, hxb]
      simp [YoungBasis.mem_swapFinset_iff, hfix]
    simpa [hswap] using hcond'
  · intro hcond
    exact chiABCond_swap_pair (n := n) (A := A) (B := B) hcard hdisj j hcond

/-- On the support of `chiAB A B`, exchanging the `j`-th paired elements of `A` and `B` negates
the coefficient: exactly one of them lies in `S`, so `|S ∩ A|` changes by one. -/
lemma chiAB_coeff_swap_pair_eq_neg_of_cond {A B S : Finset (Fin n)} (hcard : A.card = B.card)
    (hdisj : Disjoint A B) (j : Fin A.card)
    (hcond : YoungBasis.chiABCond (n := n) A B hcard S) :
    YoungBasis.chiAB_coeff (n := n) A B
        (YoungBasis.swapFinset (n := n) (A.orderEmbOfFin rfl j) (B.orderEmbOfFin hcard.symm j) S) =
      - YoungBasis.chiAB_coeff (n := n) A B S := by
  classical
  -- Normalize the `DecidableEq` instance to avoid definitional equality issues.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  let a : Fin n := A.orderEmbOfFin rfl j
  let b : Fin n := B.orderEmbOfFin hcard.symm j
  have haA : a ∈ A := by simp [a]
  have hbB : b ∈ B := by simp [b]
  have hbA : b ∉ A := by
    exact (Finset.disjoint_right.mp hdisj) hbB
  have haB : a ∉ B := by
    exact (Finset.disjoint_left.mp hdisj) haA
  -- XOR for the paired elements.
  have hxor :
      Xor (a ∈ S) (b ∈ S) := by
    simpa [a, b] using
      (YoungBasis.picksOneOfPair_eq_true_iff (n := n) (A := A) (B := B) (S := S) hcard j).1
        (hcond.2.2.2 j)
  -- `chiABCond` for the swapped set.
  have hcond' :
      YoungBasis.chiABCond (n := n) A B hcard
        (YoungBasis.swapFinset (n := n) a b S) :=
    chiABCond_swap_pair (n := n) (A := A) (B := B) hcard hdisj j hcond
  have hcoeffS :
      YoungBasis.chiAB_coeff (n := n) A B S =
        (-1 : ℝ) ^ (B.card - (S ∩ A).card) :=
    YoungBasis.chiAB_coeff_eq_sign_of_chiABCond (n := n) (A := A) (B := B) (S := S) hcard hcond
  have hcoeffSwap :
      YoungBasis.chiAB_coeff (n := n) A B (YoungBasis.swapFinset (n := n) a b S) =
        (-1 : ℝ) ^ (B.card - ((YoungBasis.swapFinset (n := n) a b S) ∩ A).card) :=
    YoungBasis.chiAB_coeff_eq_sign_of_chiABCond (n := n) (A := A) (B := B)
      (S := YoungBasis.swapFinset (n := n) a b S) hcard hcond'
  -- The exponent `|B| - |S ∩ A|` changes by one, so the sign flips.
  rcases hxor with ⟨haS, hbS⟩ | ⟨hbS, haS⟩
  · -- case `a ∈ S`, `b ∉ S`: then `a ∉ swapFinset` and `swapFinset ∩ A = (S ∩ A).erase a`
    have haSwap : a ∉ YoungBasis.swapFinset (n := n) a b S := by
      -- `a` is in the swapped set iff `b` is in `S`.
      have hmem : a ∈ YoungBasis.swapFinset (n := n) a b S ↔ b ∈ S := by
        exact YoungBasis.mem_swapFinset_left_iff (n := n) (a := a) (b := b) (S := S)
      intro haSwap
      exact hbS (hmem.mp haSwap)
    have hbSwap : b ∈ YoungBasis.swapFinset (n := n) a b S := by
      -- `b` is in the swapped set iff `a` is in `S`.
      have hmem : b ∈ YoungBasis.swapFinset (n := n) a b S ↔ a ∈ S := by
        exact YoungBasis.mem_swapFinset_right_iff (n := n) (a := a) (b := b) (S := S)
      exact hmem.mpr haS
    have hinter :
        (YoungBasis.swapFinset (n := n) a b S ∩ A) = (S ∩ A).erase a := by
      ext x
      by_cases hxa : x = a
      · subst hxa
        simp [haA, haS, haSwap]
      · by_cases hxb : x = b
        · subst hxb
          simp [hbA, hxa]
        · have hmem :
              x ∈ YoungBasis.swapFinset (n := n) a b S ↔ x ∈ S := by
            simpa using
              (YoungBasis.mem_swapFinset_iff_of_ne (n := n) (a := a) (b := b) (x := x) (S := S)
                hxa hxb)
          simp [hmem, hxa]
    -- Card decreases by 1.
    have hcard_inter :
        ((YoungBasis.swapFinset (n := n) a b S) ∩ A).card = (S ∩ A).card - 1 := by
      have ha_inter : a ∈ S ∩ A := by
        exact Finset.mem_inter.mpr ⟨haS, haA⟩
      simpa [hinter] using (Finset.card_erase_of_mem ha_inter)
    -- Exponent increases by 1, hence sign flips.
    have hexp :
        B.card - ((YoungBasis.swapFinset (n := n) a b S) ∩ A).card =
          (B.card - (S ∩ A).card) + 1 := by
      have hle : (S ∩ A).card ≤ B.card := by
        -- `(S ∩ A).card ≤ S.card = B.card` under `chiABCond`.
        have hle' : (S ∩ A).card ≤ S.card :=
          Finset.card_le_card (by intro x hx; exact (Finset.mem_inter.mp hx).1)
        simpa [hcond.2.2.1] using hle'
      have hpos : 1 ≤ (S ∩ A).card := by
        have : 0 < (S ∩ A).card := Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨haS, haA⟩⟩
        exact Nat.succ_le_iff.mpr this
      simpa [hcard_inter] using (sub_pred_eq_add_one (a := B.card) (x := (S ∩ A).card) hle hpos)
    have hpow :
        (-1 : ℝ) ^ (B.card - ((YoungBasis.swapFinset (n := n) a b S) ∩ A).card) =
          - (-1 : ℝ) ^ (B.card - (S ∩ A).card) := by
      simp [hexp, pow_succ, mul_comm, ]
    calc
      YoungBasis.chiAB_coeff (n := n) A B (YoungBasis.swapFinset (n := n) a b S) =
          (-1 : ℝ) ^ (B.card - ((YoungBasis.swapFinset (n := n) a b S) ∩ A).card) := hcoeffSwap
      _ = - (-1 : ℝ) ^ (B.card - (S ∩ A).card) := hpow
      _ = - YoungBasis.chiAB_coeff (n := n) A B S := by
            simp [hcoeffS]
  · -- case `b ∈ S`, `a ∉ S`: then `a ∈ swapFinset` and `swapFinset ∩ A = insert a (S ∩ A)`
    have haSwap : a ∈ YoungBasis.swapFinset (n := n) a b S := by
      have hmem : a ∈ YoungBasis.swapFinset (n := n) a b S ↔ b ∈ S := by
        exact YoungBasis.mem_swapFinset_left_iff (n := n) (a := a) (b := b) (S := S)
      exact hmem.mpr hbS
    have ha_not : a ∉ S ∩ A := by
      intro ha
      exact haS (Finset.mem_inter.mp ha).1
    have hinter :
        (YoungBasis.swapFinset (n := n) a b S ∩ A) = insert a (S ∩ A) := by
      ext x
      by_cases hxa : x = a
      · subst hxa
        simp [haA, haSwap]
      · by_cases hxb : x = b
        · subst hxb
          simp [hbA, hxa]
        · have hmem :
              x ∈ YoungBasis.swapFinset (n := n) a b S ↔ x ∈ S := by
            simpa using
              (YoungBasis.mem_swapFinset_iff_of_ne (n := n) (a := a) (b := b) (x := x) (S := S)
                hxa hxb)
          simp [hmem, hxa]
    -- Card increases by 1.
    have hcard_inter :
        ((YoungBasis.swapFinset (n := n) a b S) ∩ A).card = (S ∩ A).card + 1 := by
      have ha_not' : a ∉ S ∩ A := ha_not
      simpa [hinter] using (Finset.card_insert_of_notMem ha_not')
    -- Exponent decreases by 1, hence sign flips.
    have hexp :
        B.card - ((YoungBasis.swapFinset (n := n) a b S) ∩ A).card =
          (B.card - (S ∩ A).card) - 1 := by
      simpa [hcard_inter, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        (Nat.sub_add_eq (B.card) (S ∩ A).card 1)
    have hkpos : 1 ≤ B.card - (S ∩ A).card := by
      -- `b ∈ S` implies at least one element from `B` is chosen.
      have hsub : S ∩ A ⊆ S := by
        intro x hx
        exact (Finset.mem_inter.mp hx).1
      have hneq : S ∩ A ≠ S := by
        intro hEq
        have : b ∈ S ∩ A := by
          simpa [hEq] using hbS
        exact hbA (Finset.mem_inter.mp this).2
      have hlt : (S ∩ A).card < S.card := by
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneq⟩)
      have hlt' : (S ∩ A).card < B.card := by
        simpa [hcond.2.2.1] using hlt
      have hpos : 0 < B.card - (S ∩ A).card := Nat.sub_pos_of_lt hlt'
      exact Nat.succ_le_iff.mpr hpos
    have hpow :
        (-1 : ℝ) ^ (B.card - ((YoungBasis.swapFinset (n := n) a b S) ∩ A).card) =
          - (-1 : ℝ) ^ (B.card - (S ∩ A).card) := by
      -- `(-1)^(k-1) = - (-1)^k` for `k ≥ 1`.
      have hpow' :
          (-1 : ℝ) ^ (B.card - (S ∩ A).card - 1) = - (-1 : ℝ) ^ (B.card - (S ∩ A).card) := by
        have hk : B.card - (S ∩ A).card = (B.card - (S ∩ A).card - 1) + 1 := by
          simpa using (Nat.sub_add_cancel hkpos).symm
        have hpow'' :
            (-1 : ℝ) ^ (B.card - (S ∩ A).card) =
              (-1 : ℝ) ^ (B.card - (S ∩ A).card - 1) * (-1 : ℝ) := by
          rw [hk, pow_succ]
          simp []
        calc
          (-1 : ℝ) ^ (B.card - (S ∩ A).card - 1)
              = - ((-1 : ℝ) ^ (B.card - (S ∩ A).card - 1) * (-1 : ℝ)) := by
                  simp
          _ = - (-1 : ℝ) ^ (B.card - (S ∩ A).card) := by
                  simp [hpow'']
      simpa [hexp] using hpow'
    calc
      YoungBasis.chiAB_coeff (n := n) A B (YoungBasis.swapFinset (n := n) a b S) =
          (-1 : ℝ) ^ (B.card - ((YoungBasis.swapFinset (n := n) a b S) ∩ A).card) := hcoeffSwap
      _ = - (-1 : ℝ) ^ (B.card - (S ∩ A).card) := hpow
      _ = - YoungBasis.chiAB_coeff (n := n) A B S := by
            simp [hcoeffS]

/-- Exchanging the `j`-th paired elements of `A` and `B` negates every coefficient of
`chiAB A B` (both sides vanish off the support). -/
lemma chiAB_coeff_swap_pair_eq_neg {A B S : Finset (Fin n)} (hcard : A.card = B.card)
    (hdisj : Disjoint A B) (j : Fin A.card) :
    YoungBasis.chiAB_coeff (n := n) A B
        (YoungBasis.swapFinset (n := n) (A.orderEmbOfFin rfl j) (B.orderEmbOfFin hcard.symm j) S) =
      - YoungBasis.chiAB_coeff (n := n) A B S := by
  classical
  by_cases hcond : YoungBasis.chiABCond (n := n) A B hcard S
  · exact chiAB_coeff_swap_pair_eq_neg_of_cond (n := n) (A := A) (B := B) (S := S)
      hcard hdisj j hcond
  · -- If the condition fails, both coefficients are zero.
    have hcond' :
        ¬ YoungBasis.chiABCond (n := n) A B hcard
            (YoungBasis.swapFinset (n := n) (A.orderEmbOfFin rfl j) (B.orderEmbOfFin hcard.symm j) S) := by
      intro h
      have := (chiABCond_swap_pair_iff (n := n) (A := A) (B := B) (S := S) hcard hdisj j).1 h
      exact hcond this
    have hzero :
        YoungBasis.chiAB_coeff (n := n) A B S = 0 :=
      YoungBasis.chiAB_coeff_eq_zero_of_not_chiABCond (n := n) (A := A) (B := B) (S := S)
        hcard hcond
    have hzero' :
        YoungBasis.chiAB_coeff (n := n) A B
          (YoungBasis.swapFinset (n := n) (A.orderEmbOfFin rfl j) (B.orderEmbOfFin hcard.symm j) S) = 0 :=
      YoungBasis.chiAB_coeff_eq_zero_of_not_chiABCond (n := n) (A := A) (B := B)
        (S := YoungBasis.swapFinset (n := n) (A.orderEmbOfFin rfl j) (B.orderEmbOfFin hcard.symm j) S)
        hcard hcond'
    simp [hzero, hzero']

/-- Permuting the variables of `chiAB A B` by the transposition of the `j`-th paired elements
`a_j ∈ A`, `b_j ∈ B` gives `-chiAB A B`. -/
lemma chiAB_permute_swap_pair_eq_neg {A B : Finset (Fin n)} (hcard : A.card = B.card)
    (hdisj : Disjoint A B) (j : Fin A.card) :
    MultilinearPoly.permute
        (Equiv.swap (A.orderEmbOfFin rfl j) (B.orderEmbOfFin hcard.symm j))
        (YoungBasis.chiAB (n := n) A B) =
      - YoungBasis.chiAB (n := n) A B := by
  classical
  -- Normalize the `DecidableEq` instance to avoid definitional equality issues.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  ext S
  -- `swap` is its own inverse, so `image σ.symm` is `swapFinset`.
  have hsymm : (Equiv.swap (A.orderEmbOfFin rfl j) (B.orderEmbOfFin hcard.symm j))⁻¹ =
      Equiv.swap (A.orderEmbOfFin rfl j) (B.orderEmbOfFin hcard.symm j) := by
    ext x
    simp [Equiv.swap_apply_def]
  have hcoeff :
      YoungBasis.chiAB_coeff (n := n) A B
          (YoungBasis.swapFinset (n := n) (A.orderEmbOfFin rfl j) (B.orderEmbOfFin hcard.symm j) S) =
        - YoungBasis.chiAB_coeff (n := n) A B S :=
    chiAB_coeff_swap_pair_eq_neg (n := n) (A := A) (B := B) (S := S) hcard hdisj j
  simpa [MultilinearPoly.coeff_permute, YoungBasis.chiAB, YoungBasis.swapFinset, hsymm] using hcoeff

end ChiABCoeffSwap

section ChiABRestrictSwap

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- The restriction of `chiAB A B` to the slice changes sign when the coordinates of the `j`-th
paired elements of `A` and `B` are exchanged. -/
lemma restrictSlice_chiAB_swap_pair_eq_neg {A B : Finset (Fin n)} (hcard : A.card = B.card)
    (hdisj : Disjoint A B) (j : Fin A.card) (S : Slice n r) :
    restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B)
        (YoungBasis.swapSlice (n := n) (r := r)
          (A.orderEmbOfFin rfl j) (B.orderEmbOfFin hcard.symm j) S) =
      - restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B) S := by
  have hperm :=
    restrictSlice_swapSlice_eq_permute (n := n) (r := r)
      (p := YoungBasis.chiAB (n := n) A B)
      (a := A.orderEmbOfFin rfl j) (b := B.orderEmbOfFin hcard.symm j) S
  have hanti :=
    chiAB_permute_swap_pair_eq_neg (n := n) (A := A) (B := B) hcard hdisj j
  simpa [hanti] using hperm

end ChiABRestrictSwap

end Slice
