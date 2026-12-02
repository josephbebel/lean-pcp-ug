import Slice.YoungBasis.Basic
open _root_.Finset

/-!
# `chiAB A B` evaluates to `∏ᵢ (x_{aᵢ} - x_{bᵢ})`

`YoungBasis.chiAB A B` is defined through its coefficients: the coefficient of `S` is
`(-1)^{|B| - |S ∩ A|}` when `S` picks exactly one element of each sorted pair `(aᵢ, bᵢ)`, and `0`
otherwise. `chiAB_eval_eq_prod` identifies its evaluation with the product it is meant to encode,
for disjoint `A`, `B` of equal size. The proof expands the product over `Bool`-choices and reindexes
the choices by `ChiABCount.selectSet` through `chiABCondEquiv`.
-/

namespace Invariance.FKMW

namespace YoungBasis
open Slice.YoungBasis

open scoped BigOperators
open ChiABCount

/-- `∏ᵢ (uᵢ - vᵢ)` expanded over the choices `c : Fin d → Bool`. -/
lemma prod_sub_eq_sum_bool_choice {d : ℕ} (u v : Fin d → ℝ) :
    ∏ i, (u i - v i) = ∑ c : Fin d → Bool, ∏ i, (if c i then u i else -v i) := by
  classical
  rw [← Fintype.prod_sum (fun i (b : Bool) => if b then u i else -v i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [sub_eq_add_neg]

/-- The sign of a choice: `∏ᵢ (±1)` is `(-1)` to the number of `false` entries. -/
lemma prod_sign_choice {d : ℕ} (c : Fin d → Bool) :
    ∏ i, (if c i then (1 : ℝ) else -1) =
      (-1 : ℝ) ^ (d - (Finset.univ.filter (fun i => c i = true)).card) := by
  classical
  rw [Finset.prod_ite]
  simp only [Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
    (fun i => c i = true)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

/-- The `A`-part of `selectSet c` is the image of the `true` positions. -/
lemma card_selectSet_inter_left {n : ℕ} [DecidableEq (Fin n)] {A B : Finset (Fin n)}
    (hcard : A.card = B.card) (hdisj : Disjoint A B) (c : Fin A.card → Bool) :
    (selectSet (n := n) A B hcard c ∩ A).card =
      (Finset.univ.filter (fun i => c i = true)).card := by
  classical
  have hEq : selectSet (n := n) A B hcard c ∩ A =
      (Finset.univ.filter (fun i => c i = true)).image (fun i => A.orderEmbOfFin rfl i) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, hxA⟩
      rcases (mem_selectSet_iff (n := n) hcard c x).1 hx with ⟨i, hi⟩
      by_cases hci : c i = true
      · exact ⟨i, hci, by simpa [hci] using hi⟩
      · have hb : B.orderEmbOfFin hcard.symm i = x := by simpa [hci] using hi
        have : x ∈ B := by rw [← hb]; simp
        exact absurd this (Finset.disjoint_left.mp hdisj hxA)
    · rintro ⟨i, hci, rfl⟩
      exact ⟨(mem_selectSet_left_iff (n := n) hcard hdisj c i).2 hci, by simp⟩
  rw [hEq, Finset.card_image_of_injective _ (A.orderEmbOfFin rfl).injective]

/-- `chiAB A B` evaluates to `∏ᵢ (x_{aᵢ} - x_{bᵢ})` (pairs taken in sorted order). -/
theorem chiAB_eval_eq_prod {n : ℕ} (A B : Finset (Fin n)) (hcard : A.card = B.card)
    (hdisj : Disjoint A B) (x : Fin n → ℝ) :
    (chiAB A B).eval x =
      ∏ i : Fin A.card, (x (A.orderEmbOfFin rfl i) - x (B.orderEmbOfFin hcard.symm i)) := by
  classical
  set sel : (Fin A.card → Bool) → Finset (Fin n) := fun c => selectSet (n := n) A B hcard c
    with hsel
  set F : Finset (Fin n) → ℝ := fun S => chiAB_coeff A B S * ∏ i ∈ S, x i with hF
  have hinj : Function.Injective sel := by
    intro c c' h
    apply (chiABCondEquiv (n := n) A B hcard hdisj).injective
    exact Subtype.ext h
  -- the left side as a sum over choices
  have hL : (chiAB A B).eval x = ∑ c : Fin A.card → Bool, F (sel c) := by
    have h1 : (chiAB A B).eval x = ∑ S : Finset (Fin n), F S := rfl
    rw [h1]
    have h2 : ∑ S ∈ (Finset.univ : Finset (Fin A.card → Bool)).image sel, F S =
        ∑ c : Fin A.card → Bool, F (sel c) :=
      Finset.sum_image fun c _ c' _ h => hinj h
    rw [← h2]
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro S _ hS
    have hnot : ¬ chiABCond (n := n) A B hcard S := by
      intro hc
      apply hS
      refine Finset.mem_image.2 ⟨(chiABCondEquiv (n := n) A B hcard hdisj).symm ⟨S, hc⟩,
        Finset.mem_univ _, ?_⟩
      have := (chiABCondEquiv (n := n) A B hcard hdisj).apply_symm_apply ⟨S, hc⟩
      exact congrArg Subtype.val this
    simp [hF, chiAB_coeff_eq_zero_of_not_chiABCond (n := n) hcard hnot]
  rw [hL, prod_sub_eq_sum_bool_choice]
  refine Finset.sum_congr rfl fun c _ => ?_
  -- each choice
  have hcoeff : chiAB_coeff A B (sel c) =
      (-1 : ℝ) ^ (A.card - (Finset.univ.filter (fun i => c i = true)).card) := by
    rw [chiAB_coeff_eq_sign_of_chiABCond A B (sel c) hcard
      (chiABCond_selectSet (n := n) A B hcard hdisj c)]
    rw [hsel]
    simp only
    rw [card_selectSet_inter_left hcard hdisj c, ← hcard]
  have hprod : ∏ i ∈ sel c, x i =
      ∏ i, x (if c i then A.orderEmbOfFin rfl i else B.orderEmbOfFin hcard.symm i) := by
    rw [hsel]
    simp only [selectSet]
    rw [Finset.prod_image fun i _ j _ h => injective_selectFun (n := n) hcard hdisj c h]
  have hterm : ∀ i, (if c i then x (A.orderEmbOfFin rfl i) else -x (B.orderEmbOfFin hcard.symm i)) =
      (if c i then (1 : ℝ) else -1) *
        x (if c i then A.orderEmbOfFin rfl i else B.orderEmbOfFin hcard.symm i) := by
    intro i
    by_cases h : c i = true <;> simp [h]
  rw [hF]
  simp only
  rw [hcoeff, hprod, Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_mul_distrib,
    prod_sign_choice]

end YoungBasis

end Invariance.FKMW
