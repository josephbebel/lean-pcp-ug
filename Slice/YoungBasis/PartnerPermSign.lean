import Slice.YoungBasis.Basic
import Slice.YoungBasis.Involution.Basic
import Boolean.Polynomial.Permute
import Mathlib.Algebra.Ring.Parity
open Finset

namespace Slice
open Boolean

open BigOperators

/-!
# Partner permutation sign

The partner permutation `partnerPerm` of a matching `(A, B)` with `|A| = |B|` and `A`, `B`
disjoint swaps the `i`-th smallest elements of `A` and `B` for every `i`. It is an involution
(`partnerPerm_involutive`) and maps each monomial `S` in the support of `χ_{A,B}` to its
complement `(A ∪ B) \ S` (`image_partnerPerm_eq_sdiff_of_chiABCond`), which is again in the
support. Consequently permuting `χ_{A,B}` by `partnerPerm` multiplies it by `(-1)^|A|`
(`chiAB_permute_partnerPerm_eq_sign`), and the same holds for its restriction to the slice
(`restrictSlice_chiAB_partnerPerm_eq_sign`).
-/

section PartnerPermSign

variable {n : ℕ}

/-- The partner permutation of `(A, B)` is an involution. -/
lemma partnerPerm_involutive {A B : Finset (Fin n)} (hcard : A.card = B.card)
    (hdisj : Disjoint A B) :
    Function.Involutive (partnerPerm (n := n) (A := A) (B := B) hcard hdisj) := by
  intro x
  -- `partnerPerm` is `partnerAB`, which is an involution.
  simpa [partnerPerm_apply] using
    (partnerAB_involutive (n := n) (A := A) (B := B) hcard hdisj x)

lemma partnerPerm_symm_apply {A B : Finset (Fin n)} (hcard : A.card = B.card)
    (hdisj : Disjoint A B) (x : Fin n) :
    (partnerPerm (n := n) (A := A) (B := B) hcard hdisj).symm x =
      partnerPerm (n := n) (A := A) (B := B) hcard hdisj x := by
  apply (Equiv.symm_apply_eq (e := partnerPerm (n := n) (A := A) (B := B) hcard hdisj)).2
  simpa [eq_comm] using (partnerPerm_involutive (n := n) (A := A) (B := B) hcard hdisj x)

lemma image_partnerPerm_symm {A B S : Finset (Fin n)} (hcard : A.card = B.card)
    (hdisj : Disjoint A B) :
    S.image (partnerPerm (n := n) (A := A) (B := B) hcard hdisj).symm =
      S.image (partnerPerm (n := n) (A := A) (B := B) hcard hdisj) := by
  classical
  apply Finset.ext
  intro x
  constructor <;> intro hx
  · rcases Finset.mem_image.mp hx with ⟨y, hy, hxy⟩
    refine Finset.mem_image.mpr ?_
    refine ⟨y, hy, ?_⟩
    simpa [partnerPerm_symm_apply (n := n) (A := A) (B := B) hcard hdisj] using hxy
  · rcases Finset.mem_image.mp hx with ⟨y, hy, hxy⟩
    refine Finset.mem_image.mpr ?_
    refine ⟨y, hy, ?_⟩
    simpa [partnerPerm_symm_apply (n := n) (A := A) (B := B) hcard hdisj] using hxy

/-- If `S` is in the support of `χ_{A,B}` (`chiABCond`) and `x ∈ A ∪ B`, then the partner of `x`
lies in `S` exactly when `x` does not. -/
lemma partnerAB_mem_iff_not_mem_of_chiABCond
    {A B S : Finset (Fin n)} (hcard : A.card = B.card) (hdisj : Disjoint A B)
    (hcond : YoungBasis.chiABCond (n := n) A B hcard S)
    {x : Fin n} (hx : x ∈ A ∪ B) :
    partnerAB (n := n) A B hcard x ∈ S ↔ x ∉ S := by
  classical
  rcases Finset.mem_union.mp hx with hxA | hxB
  · -- x ∈ A
    let i : Fin A.card := (A.orderIsoOfFin rfl).symm ⟨x, hxA⟩
    have hx_eq : A.orderEmbOfFin rfl i = x := by
      have hsymm := (A.orderIsoOfFin rfl).apply_symm_apply ⟨x, hxA⟩
      have hval := congrArg Subtype.val hsymm
      rw [← Finset.coe_orderIsoOfFin_apply]
      exact hval
    have hpartner : partnerAB (n := n) A B hcard x = B.orderEmbOfFin hcard.symm i := by
      simp [partnerAB, hxA, i]
    have hxor :
        Xor (A.orderEmbOfFin rfl i ∈ S) (B.orderEmbOfFin hcard.symm i ∈ S) := by
      have hpick := hcond.2.2.2 i
      exact (YoungBasis.picksOneOfPair_eq_true_iff (n := n) A B S hcard i).1 hpick
    constructor
    · intro hxS
      have hxB : B.orderEmbOfFin hcard.symm i ∈ S := by simpa [hpartner] using hxS
      rcases hxor with ⟨haS, hbNot⟩ | ⟨hbS, haNot⟩
      · exact (hbNot hxB).elim
      · simpa [hx_eq] using haNot
    · intro hxnot
      have hxA' : A.orderEmbOfFin rfl i ∉ S := by simpa [hx_eq] using hxnot
      rcases hxor with ⟨haS, hbNot⟩ | ⟨hbS, haNot⟩
      · exact (hxA' haS).elim
      · simpa [hpartner] using hbS
  · -- x ∈ B
    let i : Fin A.card := (B.orderIsoOfFin hcard.symm).symm ⟨x, hxB⟩
    have hx_eq : B.orderEmbOfFin hcard.symm i = x := by
      have hsymm := (B.orderIsoOfFin hcard.symm).apply_symm_apply ⟨x, hxB⟩
      have hval := congrArg Subtype.val hsymm
      rw [← Finset.coe_orderIsoOfFin_apply]
      exact hval
    have hxA' : x ∉ A := by
      intro hxA'
      exact (Finset.disjoint_left.mp hdisj) hxA' hxB
    have hpartner : partnerAB (n := n) A B hcard x = A.orderEmbOfFin rfl i := by
      simp [partnerAB, hxA', hxB, i]
    have hxor :
        Xor (A.orderEmbOfFin rfl i ∈ S) (B.orderEmbOfFin hcard.symm i ∈ S) := by
      have hpick := hcond.2.2.2 i
      exact (YoungBasis.picksOneOfPair_eq_true_iff (n := n) A B S hcard i).1 hpick
    constructor
    · intro hxS
      have hxA : A.orderEmbOfFin rfl i ∈ S := by simpa [hpartner] using hxS
      rcases hxor with ⟨haS, hbNot⟩ | ⟨hbS, haNot⟩
      · simpa [hx_eq] using hbNot
      · exact (haNot hxA).elim
    · intro hxnot
      have hxB' : B.orderEmbOfFin hcard.symm i ∉ S := by simpa [hx_eq] using hxnot
      rcases hxor with ⟨haS, hbNot⟩ | ⟨hbS, haNot⟩
      · simpa [hpartner] using haS
      · exact (hxB' hbS).elim

/-- If `S` is in the support of `χ_{A,B}`, its image under the partner permutation is
`(A ∪ B) \ S`. -/
lemma image_partnerPerm_eq_sdiff_of_chiABCond
    {A B S : Finset (Fin n)} (hcard : A.card = B.card) (hdisj : Disjoint A B)
    (hcond : YoungBasis.chiABCond (n := n) A B hcard S) :
    (S.image (partnerPerm (n := n) (A := A) (B := B) hcard hdisj)) = (A ∪ B) \ S := by
  classical
  have hinst : instDecidableEqFin n = (inferInstance : DecidableEq (Fin n)) := by
    exact Subsingleton.elim _ _
  apply Finset.ext
  intro x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨y, hyS, rfl⟩
    have hyAB : y ∈ A ∪ B := by
      simpa [hinst] using hcond.2.1 hyS
    have hxAB : partnerAB (n := n) A B hcard y ∈ A ∪ B :=
      partnerAB_mem_union_of_mem_union (n := n) (A := A) (B := B) hcard hdisj hyAB
    have hxnot : partnerAB (n := n) A B hcard y ∉ S := by
      intro hxS
      have hflip :=
        (partnerAB_mem_iff_not_mem_of_chiABCond (n := n) (A := A) (B := B) (S := S)
          hcard hdisj hcond hyAB)
      exact (hflip.mp hxS) hyS
    exact Finset.mem_sdiff.mpr ⟨hxAB, hxnot⟩
  · intro hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxAB, hxnot⟩
    have hflip :=
      (partnerAB_mem_iff_not_mem_of_chiABCond (n := n) (A := A) (B := B) (S := S)
        hcard hdisj hcond hxAB)
    have hpartner_mem : partnerAB (n := n) A B hcard x ∈ S := hflip.mpr hxnot
    have hback : partnerAB (n := n) A B hcard (partnerAB (n := n) A B hcard x) = x :=
      partnerAB_involutive (n := n) (A := A) (B := B) hcard hdisj x
    refine Finset.mem_image.mpr ?_
    refine ⟨partnerAB (n := n) A B hcard x, hpartner_mem, ?_⟩
    simp [partnerPerm_apply, hback]

/-- The image of a monomial in the support of `χ_{A,B}` under the partner permutation is again in
the support. -/
lemma chiABCond_image_partnerPerm
    {A B S : Finset (Fin n)} (hcard : A.card = B.card) (hdisj : Disjoint A B)
    (hcond : YoungBasis.chiABCond (n := n) A B hcard S) :
    YoungBasis.chiABCond (n := n) A B hcard
      (S.image (partnerPerm (n := n) (A := A) (B := B) hcard hdisj)) := by
  classical
  have hinst : instDecidableEqFin n = (inferInstance : DecidableEq (Fin n)) := by
    exact Subsingleton.elim _ _
  have himage : S.image (partnerPerm (n := n) (A := A) (B := B) hcard hdisj) = (A ∪ B) \ S :=
    image_partnerPerm_eq_sdiff_of_chiABCond (n := n) (A := A) (B := B) (S := S) hcard hdisj hcond
  refine ⟨hdisj, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ (A ∪ B) \ S := by
      simpa [hinst, himage] using hx
    have hxAB : x ∈ A ∪ B := by
      simpa [hinst] using (Finset.mem_sdiff.mp hx').1
    simpa [hinst] using hxAB
  · -- card preserved by permutation
    have hcard' : (S.image (partnerPerm (n := n) (A := A) (B := B) hcard hdisj)).card = S.card := by
      simpa using
        (Finset.card_image_of_injective
          (f := partnerPerm (n := n) (A := A) (B := B) hcard hdisj)
          (s := S)
          (partnerPerm (n := n) (A := A) (B := B) hcard hdisj).injective)
    simpa [hcond.2.2.1] using hcard'
  · intro i
    -- XOR is preserved by taking complements inside each pair.
    have hxor :
        Xor (A.orderEmbOfFin rfl i ∈ S) (B.orderEmbOfFin hcard.symm i ∈ S) := by
      exact (YoungBasis.picksOneOfPair_eq_true_iff (n := n) A B S hcard i).1 (hcond.2.2.2 i)
    have hA : A.orderEmbOfFin rfl i ∈ A ∪ B := by
      exact Finset.mem_union.mpr (Or.inl (Finset.orderEmbOfFin_mem (s := A) (h := rfl) i))
    have hB : B.orderEmbOfFin hcard.symm i ∈ A ∪ B := by
      exact Finset.mem_union.mpr (Or.inr (Finset.orderEmbOfFin_mem (s := B) (h := hcard.symm) i))
    have hA' : A.orderEmbOfFin rfl i ∈ S.image (partnerPerm (n := n) (A := A) (B := B) hcard hdisj) ↔
        A.orderEmbOfFin rfl i ∉ S := by
      simp [himage, hA]
    have hB' : B.orderEmbOfFin hcard.symm i ∈ S.image (partnerPerm (n := n) (A := A) (B := B) hcard hdisj) ↔
        B.orderEmbOfFin hcard.symm i ∉ S := by
      simp [himage, hB]
    rcases hxor with ⟨haS, hbNot⟩ | ⟨hbS, haNot⟩
    · -- A_i ∈ S, B_i ∉ S ⇒ A_i ∉ S', B_i ∈ S'
      have hBin : B.orderEmbOfFin hcard.symm i ∈
          S.image (partnerPerm (n := n) (A := A) (B := B) hcard hdisj) := by
        exact (hB'.mpr hbNot)
      have hAnot : A.orderEmbOfFin rfl i ∉
          S.image (partnerPerm (n := n) (A := A) (B := B) hcard hdisj) := by
        intro hAmem
        exact (hA'.mp hAmem) haS
      exact (YoungBasis.picksOneOfPair_eq_true_iff (n := n) A B _ hcard i).2 (Or.inr ⟨hBin, hAnot⟩)
    · -- B_i ∈ S, A_i ∉ S ⇒ A_i ∈ S', B_i ∉ S'
      have hAin : A.orderEmbOfFin rfl i ∈
          S.image (partnerPerm (n := n) (A := A) (B := B) hcard hdisj) := by
        exact (hA'.mpr haNot)
      have hBnot : B.orderEmbOfFin hcard.symm i ∉
          S.image (partnerPerm (n := n) (A := A) (B := B) hcard hdisj) := by
        intro hBmem
        exact (hB'.mp hBmem) hbS
      exact (YoungBasis.picksOneOfPair_eq_true_iff (n := n) A B _ hcard i).2 (Or.inl ⟨hAin, hBnot⟩)

/-- `(-1)^a · (-1)^(a - k) = (-1)^k` for `k ≤ a`. -/
lemma neg_one_pow_mul_neg_one_pow_eq
    (a k : ℕ) (hk : k ≤ a) :
    (-1 : ℝ) ^ a * (-1 : ℝ) ^ (a - k) = (-1 : ℝ) ^ k := by
  -- Parity of `a + (a - k)` equals parity of `k`.
  have hk' : k ≤ 2 * a := by
    have hle : a ≤ 2 * a := by
      calc
        a = a + 0 := by simp
        _ ≤ a + a := by exact Nat.add_le_add_left (Nat.zero_le a) a
        _ = 2 * a := by
              simpa using (two_mul a).symm
    exact le_trans hk hle
  have hpar' : Even (2 * a - k) ↔ Even k := by
    have h := (Nat.even_sub' (m := 2 * a) (n := k) hk')
    have hOdd : ¬ Odd (2 * a) := by
      exact (Nat.not_odd_iff_even.mpr ⟨a, by simpa using (two_mul a)⟩)
    simpa [hOdd, Nat.not_odd_iff_even] using h
  have hpar : Even (a + (a - k)) ↔ Even k := by
    have hrewrite : a + (a - k) = 2 * a - k := by
      have h := (Nat.add_sub_assoc (m := a) (k := k) hk (n := a))
      calc
        a + (a - k) = a + a - k := by simpa using h.symm
        _ = 2 * a - k := by
              simpa using congrArg (fun t : ℕ => t - k) (two_mul a).symm
    simpa [hrewrite] using hpar'
  have hpow : (-1 : ℝ) ^ (a + (a - k)) = (-1 : ℝ) ^ k :=
    neg_one_pow_congr (R := ℝ) hpar
  calc
    (-1 : ℝ) ^ a * (-1 : ℝ) ^ (a - k) = (-1 : ℝ) ^ (a + (a - k)) := by
      simp [pow_add]
    _ = (-1 : ℝ) ^ k := hpow

/-- The coefficient of `χ_{A,B}` at the image of `S` under the partner permutation is `(-1)^|A|`
times its coefficient at `S`. -/
lemma chiAB_coeff_image_partnerPerm_eq_sign
    {A B S : Finset (Fin n)} (hcard : A.card = B.card) (hdisj : Disjoint A B) :
    YoungBasis.chiAB_coeff (n := n) A B
        (S.image (partnerPerm (n := n) (A := A) (B := B) hcard hdisj)) =
      ((-1 : ℝ) ^ A.card) * YoungBasis.chiAB_coeff (n := n) A B S := by
  classical
  by_cases hcond : YoungBasis.chiABCond (n := n) A B hcard S
  · have hcond' :=
      chiABCond_image_partnerPerm (n := n) (A := A) (B := B) (S := S) hcard hdisj hcond
    have hcoeff :=
      YoungBasis.chiAB_coeff_eq_sign_of_chiABCond (n := n) (A := A) (B := B) (S := S) hcard hcond
    have hcoeff' :=
      YoungBasis.chiAB_coeff_eq_sign_of_chiABCond (n := n) (A := A) (B := B)
        (S := S.image (partnerPerm (n := n) (A := A) (B := B) hcard hdisj)) hcard hcond'
    have himage :
        S.image (partnerPerm (n := n) (A := A) (B := B) hcard hdisj) = (A ∪ B) \ S :=
      image_partnerPerm_eq_sdiff_of_chiABCond (n := n) (A := A) (B := B) (S := S)
        hcard hdisj hcond
    have hinter :
        (S.image (partnerPerm (n := n) (A := A) (B := B) hcard hdisj) ∩ A) = A \ S := by
      calc
        S.image (partnerPerm (n := n) (A := A) (B := B) hcard hdisj) ∩ A
            = ((A ∪ B) \ S) ∩ A := by simp [himage]
        _ = (A ∩ A) \ S := by
              simpa using (Finset.sdiff_inter_right_comm (A ∪ B) S A)
        _ = A \ S := by simp
    have hcardA :
        (A \ S).card = A.card - (S ∩ A).card := by
      have hcard' := Finset.card_sdiff_add_card_inter (s := A) (t := S)
      calc
        (A \ S).card
            = (A \ S).card + (A ∩ S).card - (A ∩ S).card := by
                simpa using (Nat.add_sub_cancel_right (A \ S).card (A ∩ S).card).symm
        _ = A.card - (A ∩ S).card := by
                rw [hcard']
        _ = A.card - (S ∩ A).card := by
                simp [Finset.inter_comm]
    have hcardA' :
        (S.image (partnerPerm (n := n) (A := A) (B := B) hcard hdisj) ∩ A).card =
          A.card - (S ∩ A).card := by
      simpa [hinter] using hcardA
    have hk_le : (S ∩ A).card ≤ A.card := by
      refine Finset.card_le_card ?_
      intro x hx
      exact (Finset.mem_inter.mp hx).2
    calc
      YoungBasis.chiAB_coeff (n := n) A B
          (S.image (partnerPerm (n := n) (A := A) (B := B) hcard hdisj))
          = (-1 : ℝ) ^ (A.card - (S.image (partnerPerm (n := n) (A := A) (B := B) hcard hdisj) ∩ A).card) := by
              simpa [hcard] using hcoeff'
      _ = (-1 : ℝ) ^ (A.card - (A.card - (S ∩ A).card)) := by
              simp [hcardA']
      _ = (-1 : ℝ) ^ (S ∩ A).card := by
              simp [Nat.sub_sub_self hk_le]
      _ = (-1 : ℝ) ^ A.card * (-1 : ℝ) ^ (A.card - (S ∩ A).card) := by
              symm
              exact neg_one_pow_mul_neg_one_pow_eq A.card (S ∩ A).card hk_le
      _ = ((-1 : ℝ) ^ A.card) * (-1 : ℝ) ^ (B.card - (S ∩ A).card) := by
              simp [hcard]
      _ = ((-1 : ℝ) ^ A.card) * YoungBasis.chiAB_coeff (n := n) A B S := by
              have hcoeff' :
                  YoungBasis.chiAB_coeff (n := n) A B S =
                    (-1 : ℝ) ^ (B.card - (S ∩ A).card) := by
                simpa using hcoeff
              rw [hcoeff']
  · -- If not in the support, both coefficients vanish.
    have hcond' :
        ¬ YoungBasis.chiABCond (n := n) A B hcard
            (S.image (partnerPerm (n := n) (A := A) (B := B) hcard hdisj)) := by
      intro hcond'
      -- Apply the involution back to obtain `chiABCond` on `S`.
      have hback :
          S = (S.image (partnerPerm (n := n) (A := A) (B := B) hcard hdisj)).image
                (partnerPerm (n := n) (A := A) (B := B) hcard hdisj) := by
        ext x
        constructor
        · intro hx
          refine Finset.mem_image.mpr ?_
          refine ⟨partnerPerm (n := n) (A := A) (B := B) hcard hdisj x, ?_, ?_⟩
          · exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
          · exact partnerPerm_involutive (n := n) (A := A) (B := B) hcard hdisj x
        · intro hx
          rcases Finset.mem_image.mp hx with ⟨y, hy, hxy⟩
          rcases Finset.mem_image.mp hy with ⟨z, hz, hzy⟩
          have hback := partnerPerm_involutive (n := n) (A := A) (B := B) hcard hdisj z
          have hxz : x = z := by
            simpa [hxy, hzy] using hback
          cases hxz
          simpa using hz
      have hcond'' : YoungBasis.chiABCond (n := n) A B hcard S := by
        have hcond''' :
            YoungBasis.chiABCond (n := n) A B hcard
              ((S.image (partnerPerm (n := n) (A := A) (B := B) hcard hdisj)).image
                (partnerPerm (n := n) (A := A) (B := B) hcard hdisj)) :=
          chiABCond_image_partnerPerm (n := n) (A := A) (B := B)
            (S := S.image (partnerPerm (n := n) (A := A) (B := B) hcard hdisj))
            hcard hdisj hcond'
        rw [hback]
        exact hcond'''
      exact hcond hcond''
    have hzero : YoungBasis.chiAB_coeff (n := n) A B S = 0 :=
      YoungBasis.chiAB_coeff_eq_zero_of_not_chiABCond (n := n) (A := A) (B := B) (S := S)
        hcard hcond
    have hzero' :
        YoungBasis.chiAB_coeff (n := n) A B
            (S.image (partnerPerm (n := n) (A := A) (B := B) hcard hdisj)) = 0 :=
      YoungBasis.chiAB_coeff_eq_zero_of_not_chiABCond (n := n) (A := A) (B := B)
        (S := S.image (partnerPerm (n := n) (A := A) (B := B) hcard hdisj)) hcard hcond'
    calc
      YoungBasis.chiAB_coeff (n := n) A B
          (S.image (partnerPerm (n := n) (A := A) (B := B) hcard hdisj)) = 0 := hzero'
      _ = ((-1 : ℝ) ^ A.card) * 0 := by simp
      _ = ((-1 : ℝ) ^ A.card) * YoungBasis.chiAB_coeff (n := n) A B S := by
        simp [hzero]

/-- Permuting `χ_{A,B}` by the partner permutation of `(A, B)` multiplies it by `(-1)^|A|`. -/
lemma chiAB_permute_partnerPerm_eq_sign {A B : Finset (Fin n)} (hcard : A.card = B.card)
    (hdisj : Disjoint A B) :
    MultilinearPoly.permute
        (partnerPerm (n := n) (A := A) (B := B) hcard hdisj)
        (YoungBasis.chiAB (n := n) A B) =
      ((-1 : ℝ) ^ A.card) • YoungBasis.chiAB (n := n) A B := by
  classical
  ext S
  have himage :
      S.image (partnerPerm (n := n) (A := A) (B := B) hcard hdisj).symm =
        S.image (partnerPerm (n := n) (A := A) (B := B) hcard hdisj) :=
    image_partnerPerm_symm (n := n) (A := A) (B := B) (S := S) hcard hdisj
  have hcoeff :
      YoungBasis.chiAB_coeff (n := n) A B
          (S.image (partnerPerm (n := n) (A := A) (B := B) hcard hdisj)) =
        ((-1 : ℝ) ^ A.card) * YoungBasis.chiAB_coeff (n := n) A B S :=
    chiAB_coeff_image_partnerPerm_eq_sign (n := n) (A := A) (B := B) (S := S) hcard hdisj
  have hcoeff' :
      YoungBasis.chiAB_coeff (n := n) A B
          (S.image (partnerPerm (n := n) (A := A) (B := B) hcard hdisj).symm) =
        ((-1 : ℝ) ^ A.card) * YoungBasis.chiAB_coeff (n := n) A B S := by
    simpa [himage.symm] using hcoeff
  -- Coefficients of `permute` use `image σ.symm`.
  simpa [MultilinearPoly.coeff_permute, YoungBasis.chiAB, smul_eq_mul] using hcoeff'

/-- On the slice, `χ_{A,B}(partnerPerm • S) = (-1)^|A| · χ_{A,B}(S)`, where the permutation acts
by `permOnSlice`. -/
lemma restrictSlice_chiAB_partnerPerm_eq_sign
    {n r : ℕ} (A B : Finset (Fin n)) (hcard : A.card = B.card)
    (hdisj : Disjoint A B) (S : Slice n r) :
    restrictSlice (n := n) (r := r)
        (YoungBasis.chiAB (n := n) A B)
        (permOnSlice (n := n) (r := r)
          (partnerPerm (n := n) (A := A) (B := B) hcard hdisj) S) =
      ((-1 : ℝ) ^ A.card) *
        restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B) S := by
  -- Use equivariance of `restrictSlice` and the partner-permutation sign lemma.
  have hperm :=
    restrictSlice_permute (n := n) (r := r)
      (σ := partnerPerm (n := n) (A := A) (B := B) hcard hdisj)
      (p := YoungBasis.chiAB (n := n) A B)
  have hsign :=
    chiAB_permute_partnerPerm_eq_sign (n := n) (A := A) (B := B) hcard hdisj
  have h := congrArg (fun f => f S) hperm
  have hsymm :
      (partnerPerm (n := n) (A := A) (B := B) hcard hdisj).symm =
        partnerPerm (n := n) (A := A) (B := B) hcard hdisj := by
    refine Equiv.ext ?_
    intro x
    simpa using partnerPerm_symm_apply (n := n) (A := A) (B := B) hcard hdisj x
  have h' :
      ((-1 : ℝ) ^ A.card) * restrictSlice (n := n) (r := r)
        (YoungBasis.chiAB (n := n) A B) S =
        restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B)
          (permOnSlice (n := n) (r := r)
            (partnerPerm (n := n) (A := A) (B := B) hcard hdisj)⁻¹ S) := by
    -- Start from `restrictSlice_permute`, rewrite `permute` using the sign lemma, then pull out the scalar.
    have h1 :
        restrictSlice (n := n) (r := r)
            (MultilinearPoly.permute
              (partnerPerm (n := n) (A := A) (B := B) hcard hdisj)
              (YoungBasis.chiAB (n := n) A B)) S =
          restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B)
            (permOnSlice (n := n) (r := r)
              (partnerPerm (n := n) (A := A) (B := B) hcard hdisj)⁻¹ S) := h
    have h2 :
        restrictSlice (n := n) (r := r)
            (((-1 : ℝ) ^ A.card) • YoungBasis.chiAB (n := n) A B) S =
          restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B)
            (permOnSlice (n := n) (r := r)
              (partnerPerm (n := n) (A := A) (B := B) hcard hdisj)⁻¹ S) := by
      simpa only [hsign] using h1
    -- `restrictSlice` is defined as evaluation on an indicator vector, so scalars pull out.
    simpa [restrictSlice, MultilinearPoly.eval, smul_eq_mul, mul_assoc] using h2
  -- use involutivity of `partnerPerm` to replace `σ⁻¹` by `σ`
  have h'' :
      restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B)
          (permOnSlice (n := n) (r := r)
            (partnerPerm (n := n) (A := A) (B := B) hcard hdisj) S) =
        ((-1 : ℝ) ^ A.card) * restrictSlice (n := n) (r := r)
          (YoungBasis.chiAB (n := n) A B) S := by
    have hσ :
        (partnerPerm (n := n) (A := A) (B := B) hcard hdisj)⁻¹ =
          partnerPerm (n := n) (A := A) (B := B) hcard hdisj := by
      exact hsymm
    simpa [hσ] using h'.symm
  exact h''

end PartnerPermSign

end Slice
