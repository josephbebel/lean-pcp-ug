import Slice.BKM.Exact.Triangle
import Slice.BKM.Exact.IndependentSets
import Slice.BKM.Exact.N1ExactCover
import UniqueGames.RichGames.Section4.PairPullback
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel

set_option maxHeartbeats 2000000

/-!
# BKM balanced multislice: local triangle trades, padding, and kernel isolation

This file proves Sections 4 and 5 of the BKM exact-theorem notes (see `Slice.BKM.Exact.Basic`):
the two `n = 2` local triangle-trade gadgets, the padding lemma extending them to every `n ≥ 2`,
the discrete-calculus (degree ≤ 1) lemma, kernel isolation (Theorem 4.1: `ker B = L₁` for
`n ≥ 2`), the exact ADFS/Cameron–Ku theorem (Theorem 5.1: the maximum independent sets are the
dictator color classes), and the `n = 1` case.

The two displayed trade identities,
`[P,A,B]+[D,S,E]-[R,A,E]-[D,Q,B] = [P]-[Q]-[R]+[S]` and its different-pair analogue, are, taken
purely as vector identities on the free real vector space spanned by Dirac deltas, algebraic
tautologies: each auxiliary label (`A,B,D,E` resp. `U,V,X,Y`) occurs once with `+` and once
with `−`, so the identity holds by cancellation for any choice of the eight words
involved (`tradeIdentity_samePair` and `tradeIdentity_diffPair` below are proved by `abel`).
The combinatorial content of the local triangle trades is the separate claim that the four
listed triples in each gadget are BKM triangles for the specific words given; that is what is
proved below (`isTriangleSet_samePair_*`, `isTriangleSet_diffPair_*`).
-/

namespace Slice.BKM.Exact

open UniqueGames UniqueGames.RichGames UniqueGames
open scoped BigOperators

noncomputable section

/-! ## Local triangle trades, `n = 2` -/

/-- The word space for the `n = 2` gadgets, `N = 12`. -/
abbrev Gadget2Word := LongCodePoint 3 (wordLen 2)

/-- The Dirac (point-mass) vector at a word, written `[w]` in the trade identities. -/
def dirac {N : ℕ} (w : LongCodePoint 3 N) : LongCodePoint 3 N → ℝ :=
  fun v => if v = w then 1 else 0

/-! ### Same-pair swap trade -/

/-- `P`, the base word of the same-pair swap trade in `V_2`. -/
def wordP_sp : Gadget2Word := ![0,1,0,1,0,0,1,1,2,2,2,2]
/-- `Q`, obtained from `P` by swapping coordinates `0` and `1`. -/
def wordQ_sp : Gadget2Word := ![1,0,0,1,0,0,1,1,2,2,2,2]
/-- `R`, obtained from `P` by swapping coordinates `2` and `3`. -/
def wordR_sp : Gadget2Word := ![0,1,1,0,0,0,1,1,2,2,2,2]
/-- `S`, obtained from `P` by both swaps. -/
def wordS_sp : Gadget2Word := ![1,0,1,0,0,0,1,1,2,2,2,2]
/-- Auxiliary word `A` of the same-pair trade (in the triangles `{P,A,B}` and `{R,A,E}`). -/
def wordA_sp : Gadget2Word := ![1,0,2,2,1,2,2,0,1,0,0,1]
/-- Auxiliary word `B` of the same-pair trade (in the triangles `{P,A,B}` and `{D,Q,B}`). -/
def wordB_sp : Gadget2Word := ![2,2,1,0,2,1,0,2,0,1,1,0]
/-- Auxiliary word `D` of the same-pair trade (in the triangles `{D,S,E}` and `{D,Q,B}`). -/
def wordD_sp : Gadget2Word := ![0,1,2,2,1,2,2,0,1,0,0,1]
/-- Auxiliary word `E` of the same-pair trade (in the triangles `{D,S,E}` and `{R,A,E}`). -/
def wordE_sp : Gadget2Word := ![2,2,0,1,2,1,0,2,0,1,1,0]

/-- The four triples are BKM triangles in `V_2`. -/
theorem isTriangleSet_samePair_PAB : IsTriangleSet 2 {wordP_sp, wordA_sp, wordB_sp} := by
  have hAP : wordA_sp ≠ wordP_sp := by
    intro h
    have h0 := congrFun h (0 : Fin 12)
    norm_num [wordA_sp, wordP_sp] at h0
  have hBP : wordB_sp ≠ wordP_sp := by
    intro h
    have h0 := congrFun h (0 : Fin 12)
    simp [wordB_sp, wordP_sp] at h0
    exact (show (2 : ZMod 3) ≠ 0 by decide) h0
  have hBA : wordB_sp ≠ wordA_sp := by
    intro h
    have h0 := congrFun h (0 : Fin 12)
    simp [wordB_sp, wordA_sp] at h0
    exact (show (2 : ZMod 3) ≠ 1 by decide) h0
  have hPnot : wordP_sp ∉ ({wordA_sp, wordB_sp} : Finset Gadget2Word) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hAP, Ne.symm hBP⟩
  have hAnot : wordA_sp ∉ ({wordB_sp} : Finset Gadget2Word) := by
    simp only [Finset.mem_singleton]
    exact Ne.symm hBA
  have hPAadj : IsBkmAdj wordP_sp wordA_sp := by
    intro a b hab
    fin_cases a
    all_goals fin_cases b
    all_goals try { exact (hab rfl).elim }
    all_goals
      simp [pairCount, wordP_sp, wordA_sp]
      decide
  have hPBadj : IsBkmAdj wordP_sp wordB_sp := by
    intro a b hab
    fin_cases a
    all_goals fin_cases b
    all_goals try { exact (hab rfl).elim }
    all_goals
      simp [pairCount, wordP_sp, wordB_sp]
      decide
  have hABadj : IsBkmAdj wordA_sp wordB_sp := by
    intro a b hab
    fin_cases a
    all_goals fin_cases b
    all_goals try { exact (hab rfl).elim }
    all_goals
      simp [pairCount, wordA_sp, wordB_sp]
      decide
  have hCcard : ({wordP_sp, wordA_sp, wordB_sp} : Finset Gadget2Word).card = 3 := by
    rw [Finset.card_insert_of_notMem hPnot, Finset.card_insert_of_notMem hAnot,
      Finset.card_singleton]
  refine ⟨?_, ?_, ?_⟩
  · exact hCcard
  · intro i
    apply Finset.eq_univ_of_card
    calc
      Finset.card (({wordP_sp, wordA_sp, wordB_sp} : Finset Gadget2Word).image (fun x => x i)) =
          ({wordP_sp, wordA_sp, wordB_sp} : Finset Gadget2Word).card := by
        apply Finset.card_image_of_injOn
        intro x hx y hy hxy
        change x ∈ ({wordP_sp, wordA_sp, wordB_sp} : Finset Gadget2Word) at hx
        change y ∈ ({wordP_sp, wordA_sp, wordB_sp} : Finset Gadget2Word) at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · rfl
        · exact (isBkmAdj_ne_coord hPAadj i hxy).elim
        · exact (isBkmAdj_ne_coord hPBadj i hxy).elim
        · exact (isBkmAdj_ne_coord hPAadj i hxy.symm).elim
        · rfl
        · exact (isBkmAdj_ne_coord hABadj i hxy).elim
        · exact (isBkmAdj_ne_coord hPBadj i hxy.symm).elim
        · exact (isBkmAdj_ne_coord hABadj i hxy.symm).elim
        · rfl
      _ = 3 := hCcard
      _ = Fintype.card (ZMod 3) := by simp [ZMod.card]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hxy
      | exact hPAadj
      | exact hPBadj
      | exact hABadj
      | exact (isBkmAdj_comm.mp hPAadj)
      | exact (isBkmAdj_comm.mp hPBadj)
      | exact (isBkmAdj_comm.mp hABadj)

theorem isTriangleSet_samePair_DSE : IsTriangleSet 2 {wordD_sp, wordS_sp, wordE_sp} := by
  have hSD : wordS_sp ≠ wordD_sp := by
    intro h
    have h0 := congrFun h (0 : Fin 12)
    norm_num [wordS_sp, wordD_sp] at h0
  have hED : wordE_sp ≠ wordD_sp := by
    intro h
    have h0 := congrFun h (0 : Fin 12)
    simp [wordE_sp, wordD_sp] at h0
    exact (show (2 : ZMod 3) ≠ 0 by decide) h0
  have hES : wordE_sp ≠ wordS_sp := by
    intro h
    have h0 := congrFun h (0 : Fin 12)
    simp [wordE_sp, wordS_sp] at h0
    exact (show (2 : ZMod 3) ≠ 1 by decide) h0
  have hDnot : wordD_sp ∉ ({wordS_sp, wordE_sp} : Finset Gadget2Word) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hSD, Ne.symm hED⟩
  have hSnot : wordS_sp ∉ ({wordE_sp} : Finset Gadget2Word) := by
    simp only [Finset.mem_singleton]
    exact Ne.symm hES
  have hDSadj : IsBkmAdj wordD_sp wordS_sp := by
    intro a b hab
    fin_cases a
    all_goals fin_cases b
    all_goals try { exact (hab rfl).elim }
    all_goals
      simp [pairCount, wordD_sp, wordS_sp]
      decide
  have hDEadj : IsBkmAdj wordD_sp wordE_sp := by
    intro a b hab
    fin_cases a
    all_goals fin_cases b
    all_goals try { exact (hab rfl).elim }
    all_goals
      simp [pairCount, wordD_sp, wordE_sp]
      decide
  have hSEadj : IsBkmAdj wordS_sp wordE_sp := by
    intro a b hab
    fin_cases a
    all_goals fin_cases b
    all_goals try { exact (hab rfl).elim }
    all_goals
      simp [pairCount, wordS_sp, wordE_sp]
      decide
  have hCcard : ({wordD_sp, wordS_sp, wordE_sp} : Finset Gadget2Word).card = 3 := by
    rw [Finset.card_insert_of_notMem hDnot, Finset.card_insert_of_notMem hSnot,
      Finset.card_singleton]
  refine ⟨?_, ?_, ?_⟩
  · exact hCcard
  · intro i
    apply Finset.eq_univ_of_card
    calc
      Finset.card (({wordD_sp, wordS_sp, wordE_sp} : Finset Gadget2Word).image (fun x => x i)) =
          ({wordD_sp, wordS_sp, wordE_sp} : Finset Gadget2Word).card := by
        apply Finset.card_image_of_injOn
        intro x hx y hy hxy
        change x ∈ ({wordD_sp, wordS_sp, wordE_sp} : Finset Gadget2Word) at hx
        change y ∈ ({wordD_sp, wordS_sp, wordE_sp} : Finset Gadget2Word) at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · rfl
        · exact (isBkmAdj_ne_coord hDSadj i hxy).elim
        · exact (isBkmAdj_ne_coord hDEadj i hxy).elim
        · exact (isBkmAdj_ne_coord hDSadj i hxy.symm).elim
        · rfl
        · exact (isBkmAdj_ne_coord hSEadj i hxy).elim
        · exact (isBkmAdj_ne_coord hDEadj i hxy.symm).elim
        · exact (isBkmAdj_ne_coord hSEadj i hxy.symm).elim
        · rfl
      _ = 3 := hCcard
      _ = Fintype.card (ZMod 3) := by simp [ZMod.card]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hxy
      | exact hDSadj
      | exact hDEadj
      | exact hSEadj
      | exact (isBkmAdj_comm.mp hDSadj)
      | exact (isBkmAdj_comm.mp hDEadj)
      | exact (isBkmAdj_comm.mp hSEadj)

theorem isTriangleSet_samePair_RAE : IsTriangleSet 2 {wordR_sp, wordA_sp, wordE_sp} := by
  have hAR : wordA_sp ≠ wordR_sp := by
    intro h
    have h0 := congrFun h (0 : Fin 12)
    norm_num [wordA_sp, wordR_sp] at h0
  have hER : wordE_sp ≠ wordR_sp := by
    intro h
    have h0 := congrFun h (0 : Fin 12)
    simp [wordE_sp, wordR_sp] at h0
    exact (show (2 : ZMod 3) ≠ 0 by decide) h0
  have hEA : wordE_sp ≠ wordA_sp := by
    intro h
    have h0 := congrFun h (0 : Fin 12)
    simp [wordE_sp, wordA_sp] at h0
    exact (show (2 : ZMod 3) ≠ 1 by decide) h0
  have hRnot : wordR_sp ∉ ({wordA_sp, wordE_sp} : Finset Gadget2Word) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hAR, Ne.symm hER⟩
  have hAnot : wordA_sp ∉ ({wordE_sp} : Finset Gadget2Word) := by
    simp only [Finset.mem_singleton]
    exact Ne.symm hEA
  have hRAadj : IsBkmAdj wordR_sp wordA_sp := by
    intro a b hab
    fin_cases a
    all_goals fin_cases b
    all_goals try { exact (hab rfl).elim }
    all_goals
      simp [pairCount, wordR_sp, wordA_sp]
      decide
  have hREadj : IsBkmAdj wordR_sp wordE_sp := by
    intro a b hab
    fin_cases a
    all_goals fin_cases b
    all_goals try { exact (hab rfl).elim }
    all_goals
      simp [pairCount, wordR_sp, wordE_sp]
      decide
  have hAEadj : IsBkmAdj wordA_sp wordE_sp := by
    intro a b hab
    fin_cases a
    all_goals fin_cases b
    all_goals try { exact (hab rfl).elim }
    all_goals
      simp [pairCount, wordA_sp, wordE_sp]
      decide
  have hCcard : ({wordR_sp, wordA_sp, wordE_sp} : Finset Gadget2Word).card = 3 := by
    rw [Finset.card_insert_of_notMem hRnot, Finset.card_insert_of_notMem hAnot,
      Finset.card_singleton]
  refine ⟨?_, ?_, ?_⟩
  · exact hCcard
  · intro i
    apply Finset.eq_univ_of_card
    calc
      Finset.card (({wordR_sp, wordA_sp, wordE_sp} : Finset Gadget2Word).image (fun x => x i)) =
          ({wordR_sp, wordA_sp, wordE_sp} : Finset Gadget2Word).card := by
        apply Finset.card_image_of_injOn
        intro x hx y hy hxy
        change x ∈ ({wordR_sp, wordA_sp, wordE_sp} : Finset Gadget2Word) at hx
        change y ∈ ({wordR_sp, wordA_sp, wordE_sp} : Finset Gadget2Word) at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · rfl
        · exact (isBkmAdj_ne_coord hRAadj i hxy).elim
        · exact (isBkmAdj_ne_coord hREadj i hxy).elim
        · exact (isBkmAdj_ne_coord hRAadj i hxy.symm).elim
        · rfl
        · exact (isBkmAdj_ne_coord hAEadj i hxy).elim
        · exact (isBkmAdj_ne_coord hREadj i hxy.symm).elim
        · exact (isBkmAdj_ne_coord hAEadj i hxy.symm).elim
        · rfl
      _ = 3 := hCcard
      _ = Fintype.card (ZMod 3) := by simp [ZMod.card]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hxy
      | exact hRAadj
      | exact hREadj
      | exact hAEadj
      | exact (isBkmAdj_comm.mp hRAadj)
      | exact (isBkmAdj_comm.mp hREadj)
      | exact (isBkmAdj_comm.mp hAEadj)

theorem isTriangleSet_samePair_DQB : IsTriangleSet 2 {wordD_sp, wordQ_sp, wordB_sp} := by
  have hQD : wordQ_sp ≠ wordD_sp := by
    intro h
    have h0 := congrFun h (0 : Fin 12)
    norm_num [wordQ_sp, wordD_sp] at h0
  have hBD : wordB_sp ≠ wordD_sp := by
    intro h
    have h0 := congrFun h (0 : Fin 12)
    simp [wordB_sp, wordD_sp] at h0
    exact (show (2 : ZMod 3) ≠ 0 by decide) h0
  have hBQ : wordB_sp ≠ wordQ_sp := by
    intro h
    have h0 := congrFun h (0 : Fin 12)
    simp [wordB_sp, wordQ_sp] at h0
    exact (show (2 : ZMod 3) ≠ 1 by decide) h0
  have hDnot : wordD_sp ∉ ({wordQ_sp, wordB_sp} : Finset Gadget2Word) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hQD, Ne.symm hBD⟩
  have hQnot : wordQ_sp ∉ ({wordB_sp} : Finset Gadget2Word) := by
    simp only [Finset.mem_singleton]
    exact Ne.symm hBQ
  have hDQadj : IsBkmAdj wordD_sp wordQ_sp := by
    intro a b hab
    fin_cases a
    all_goals fin_cases b
    all_goals try { exact (hab rfl).elim }
    all_goals
      simp [pairCount, wordD_sp, wordQ_sp]
      decide
  have hDBadj : IsBkmAdj wordD_sp wordB_sp := by
    intro a b hab
    fin_cases a
    all_goals fin_cases b
    all_goals try { exact (hab rfl).elim }
    all_goals
      simp [pairCount, wordD_sp, wordB_sp]
      decide
  have hQBadj : IsBkmAdj wordQ_sp wordB_sp := by
    intro a b hab
    fin_cases a
    all_goals fin_cases b
    all_goals try { exact (hab rfl).elim }
    all_goals
      simp [pairCount, wordQ_sp, wordB_sp]
      decide
  have hCcard : ({wordD_sp, wordQ_sp, wordB_sp} : Finset Gadget2Word).card = 3 := by
    rw [Finset.card_insert_of_notMem hDnot, Finset.card_insert_of_notMem hQnot,
      Finset.card_singleton]
  refine ⟨?_, ?_, ?_⟩
  · exact hCcard
  · intro i
    apply Finset.eq_univ_of_card
    calc
      Finset.card (({wordD_sp, wordQ_sp, wordB_sp} : Finset Gadget2Word).image (fun x => x i)) =
          ({wordD_sp, wordQ_sp, wordB_sp} : Finset Gadget2Word).card := by
        apply Finset.card_image_of_injOn
        intro x hx y hy hxy
        change x ∈ ({wordD_sp, wordQ_sp, wordB_sp} : Finset Gadget2Word) at hx
        change y ∈ ({wordD_sp, wordQ_sp, wordB_sp} : Finset Gadget2Word) at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · rfl
        · exact (isBkmAdj_ne_coord hDQadj i hxy).elim
        · exact (isBkmAdj_ne_coord hDBadj i hxy).elim
        · exact (isBkmAdj_ne_coord hDQadj i hxy.symm).elim
        · rfl
        · exact (isBkmAdj_ne_coord hQBadj i hxy).elim
        · exact (isBkmAdj_ne_coord hDBadj i hxy.symm).elim
        · exact (isBkmAdj_ne_coord hQBadj i hxy.symm).elim
        · rfl
      _ = 3 := hCcard
      _ = Fintype.card (ZMod 3) := by simp [ZMod.card]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hxy
      | exact hDQadj
      | exact hDBadj
      | exact hQBadj
      | exact (isBkmAdj_comm.mp hDQadj)
      | exact (isBkmAdj_comm.mp hDBadj)
      | exact (isBkmAdj_comm.mp hQBadj)

/-- **Same-pair swap trade identity.** An unconditional cancellation identity (see the module
docstring): every auxiliary word occurs once with `+` and once with `−`. -/
theorem tradeIdentity_samePair :
    dirac wordP_sp + dirac wordA_sp + dirac wordB_sp
        + (dirac wordD_sp + dirac wordS_sp + dirac wordE_sp)
        - (dirac wordR_sp + dirac wordA_sp + dirac wordE_sp)
        - (dirac wordD_sp + dirac wordQ_sp + dirac wordB_sp)
      = dirac wordP_sp - dirac wordQ_sp - dirac wordR_sp + dirac wordS_sp := by
  abel

/-! ### Different-pair swap trade -/

/-- `P`, the base word of the different-pair swap trade in `V_2`. -/
def wordP_dp : Gadget2Word := ![0,1,0,2,0,0,1,1,1,2,2,2]
/-- `Q`, obtained from `P` by swapping coordinates `0` and `1` (colors `0,1`). -/
def wordQ_dp : Gadget2Word := ![1,0,0,2,0,0,1,1,1,2,2,2]
/-- `R`, obtained from `P` by swapping coordinates `2` and `3` (colors `0,2`). -/
def wordR_dp : Gadget2Word := ![0,1,2,0,0,0,1,1,1,2,2,2]
/-- `S`, obtained from `P` by both swaps. -/
def wordS_dp : Gadget2Word := ![1,0,2,0,0,0,1,1,1,2,2,2]
/-- Auxiliary word `U` of the different-pair trade (in the triangles `{U,S,Y}` and `{U,Q,V}`). -/
def wordU_dp : Gadget2Word := ![0,1,1,1,2,2,0,2,2,0,0,1]
/-- Auxiliary word `V` of the different-pair trade (in the triangles `{P,X,V}` and `{U,Q,V}`). -/
def wordV_dp : Gadget2Word := ![2,2,2,0,1,1,2,0,0,1,1,0]
/-- Auxiliary word `X` of the different-pair trade (in the triangles `{P,X,V}` and `{R,X,Y}`). -/
def wordX_dp : Gadget2Word := ![1,0,1,1,2,2,0,2,2,0,0,1]
/-- Auxiliary word `Y` of the different-pair trade (in the triangles `{U,S,Y}` and `{R,X,Y}`). -/
def wordY_dp : Gadget2Word := ![2,2,0,2,1,1,2,0,0,1,1,0]

/-- The four triples are BKM triangles in `V_2`. -/
theorem isTriangleSet_diffPair_USY : IsTriangleSet 2 {wordU_dp, wordS_dp, wordY_dp} := by
  have hSU : wordS_dp ≠ wordU_dp := by
    intro h
    have h0 := congrFun h (0 : Fin 12)
    norm_num [wordS_dp, wordU_dp] at h0
  have hYU : wordY_dp ≠ wordU_dp := by
    intro h
    have h0 := congrFun h (0 : Fin 12)
    simp [wordY_dp, wordU_dp] at h0
    exact (show (2 : ZMod 3) ≠ 0 by decide) h0
  have hYS : wordY_dp ≠ wordS_dp := by
    intro h
    have h0 := congrFun h (0 : Fin 12)
    simp [wordY_dp, wordS_dp] at h0
    exact (show (2 : ZMod 3) ≠ 1 by decide) h0
  have hUnot : wordU_dp ∉ ({wordS_dp, wordY_dp} : Finset Gadget2Word) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hSU, Ne.symm hYU⟩
  have hSnot : wordS_dp ∉ ({wordY_dp} : Finset Gadget2Word) := by
    simp only [Finset.mem_singleton]
    exact Ne.symm hYS
  have hUSadj : IsBkmAdj wordU_dp wordS_dp := by
    intro a b hab
    fin_cases a
    all_goals fin_cases b
    all_goals try { exact (hab rfl).elim }
    all_goals
      simp [pairCount, wordU_dp, wordS_dp]
      decide
  have hUYadj : IsBkmAdj wordU_dp wordY_dp := by
    intro a b hab
    fin_cases a
    all_goals fin_cases b
    all_goals try { exact (hab rfl).elim }
    all_goals
      simp [pairCount, wordU_dp, wordY_dp]
      decide
  have hSYadj : IsBkmAdj wordS_dp wordY_dp := by
    intro a b hab
    fin_cases a
    all_goals fin_cases b
    all_goals try { exact (hab rfl).elim }
    all_goals
      simp [pairCount, wordS_dp, wordY_dp]
      decide
  have hCcard : ({wordU_dp, wordS_dp, wordY_dp} : Finset Gadget2Word).card = 3 := by
    rw [Finset.card_insert_of_notMem hUnot, Finset.card_insert_of_notMem hSnot,
      Finset.card_singleton]
  refine ⟨?_, ?_, ?_⟩
  · exact hCcard
  · intro i
    apply Finset.eq_univ_of_card
    calc
      Finset.card (({wordU_dp, wordS_dp, wordY_dp} : Finset Gadget2Word).image (fun x => x i)) =
          ({wordU_dp, wordS_dp, wordY_dp} : Finset Gadget2Word).card := by
        apply Finset.card_image_of_injOn
        intro x hx y hy hxy
        change x ∈ ({wordU_dp, wordS_dp, wordY_dp} : Finset Gadget2Word) at hx
        change y ∈ ({wordU_dp, wordS_dp, wordY_dp} : Finset Gadget2Word) at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · rfl
        · exact (isBkmAdj_ne_coord hUSadj i hxy).elim
        · exact (isBkmAdj_ne_coord hUYadj i hxy).elim
        · exact (isBkmAdj_ne_coord hUSadj i hxy.symm).elim
        · rfl
        · exact (isBkmAdj_ne_coord hSYadj i hxy).elim
        · exact (isBkmAdj_ne_coord hUYadj i hxy.symm).elim
        · exact (isBkmAdj_ne_coord hSYadj i hxy.symm).elim
        · rfl
      _ = 3 := hCcard
      _ = Fintype.card (ZMod 3) := by simp [ZMod.card]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hxy
      | exact hUSadj
      | exact hUYadj
      | exact hSYadj
      | exact (isBkmAdj_comm.mp hUSadj)
      | exact (isBkmAdj_comm.mp hUYadj)
      | exact (isBkmAdj_comm.mp hSYadj)

theorem isTriangleSet_diffPair_PXV : IsTriangleSet 2 {wordP_dp, wordX_dp, wordV_dp} := by
  have hXP : wordX_dp ≠ wordP_dp := by
    intro h
    have h0 := congrFun h (0 : Fin 12)
    norm_num [wordX_dp, wordP_dp] at h0
  have hVP : wordV_dp ≠ wordP_dp := by
    intro h
    have h0 := congrFun h (0 : Fin 12)
    simp [wordV_dp, wordP_dp] at h0
    exact (show (2 : ZMod 3) ≠ 0 by decide) h0
  have hVX : wordV_dp ≠ wordX_dp := by
    intro h
    have h0 := congrFun h (0 : Fin 12)
    simp [wordV_dp, wordX_dp] at h0
    exact (show (2 : ZMod 3) ≠ 1 by decide) h0
  have hPnot : wordP_dp ∉ ({wordX_dp, wordV_dp} : Finset Gadget2Word) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hXP, Ne.symm hVP⟩
  have hXnot : wordX_dp ∉ ({wordV_dp} : Finset Gadget2Word) := by
    simp only [Finset.mem_singleton]
    exact Ne.symm hVX
  have hPXadj : IsBkmAdj wordP_dp wordX_dp := by
    intro a b hab
    fin_cases a
    all_goals fin_cases b
    all_goals try { exact (hab rfl).elim }
    all_goals
      simp [pairCount, wordP_dp, wordX_dp]
      decide
  have hPVadj : IsBkmAdj wordP_dp wordV_dp := by
    intro a b hab
    fin_cases a
    all_goals fin_cases b
    all_goals try { exact (hab rfl).elim }
    all_goals
      simp [pairCount, wordP_dp, wordV_dp]
      decide
  have hXVadj : IsBkmAdj wordX_dp wordV_dp := by
    intro a b hab
    fin_cases a
    all_goals fin_cases b
    all_goals try { exact (hab rfl).elim }
    all_goals
      simp [pairCount, wordX_dp, wordV_dp]
      decide
  have hCcard : ({wordP_dp, wordX_dp, wordV_dp} : Finset Gadget2Word).card = 3 := by
    rw [Finset.card_insert_of_notMem hPnot, Finset.card_insert_of_notMem hXnot,
      Finset.card_singleton]
  refine ⟨?_, ?_, ?_⟩
  · exact hCcard
  · intro i
    apply Finset.eq_univ_of_card
    calc
      Finset.card (({wordP_dp, wordX_dp, wordV_dp} : Finset Gadget2Word).image (fun x => x i)) =
          ({wordP_dp, wordX_dp, wordV_dp} : Finset Gadget2Word).card := by
        apply Finset.card_image_of_injOn
        intro x hx y hy hxy
        change x ∈ ({wordP_dp, wordX_dp, wordV_dp} : Finset Gadget2Word) at hx
        change y ∈ ({wordP_dp, wordX_dp, wordV_dp} : Finset Gadget2Word) at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · rfl
        · exact (isBkmAdj_ne_coord hPXadj i hxy).elim
        · exact (isBkmAdj_ne_coord hPVadj i hxy).elim
        · exact (isBkmAdj_ne_coord hPXadj i hxy.symm).elim
        · rfl
        · exact (isBkmAdj_ne_coord hXVadj i hxy).elim
        · exact (isBkmAdj_ne_coord hPVadj i hxy.symm).elim
        · exact (isBkmAdj_ne_coord hXVadj i hxy.symm).elim
        · rfl
      _ = 3 := hCcard
      _ = Fintype.card (ZMod 3) := by simp [ZMod.card]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hxy
      | exact hPXadj
      | exact hPVadj
      | exact hXVadj
      | exact (isBkmAdj_comm.mp hPXadj)
      | exact (isBkmAdj_comm.mp hPVadj)
      | exact (isBkmAdj_comm.mp hXVadj)

theorem isTriangleSet_diffPair_UQV : IsTriangleSet 2 {wordU_dp, wordQ_dp, wordV_dp} := by
  have hQU : wordQ_dp ≠ wordU_dp := by
    intro h
    have h0 := congrFun h (0 : Fin 12)
    norm_num [wordQ_dp, wordU_dp] at h0
  have hVU : wordV_dp ≠ wordU_dp := by
    intro h
    have h0 := congrFun h (0 : Fin 12)
    simp [wordV_dp, wordU_dp] at h0
    exact (show (2 : ZMod 3) ≠ 0 by decide) h0
  have hVQ : wordV_dp ≠ wordQ_dp := by
    intro h
    have h0 := congrFun h (0 : Fin 12)
    simp [wordV_dp, wordQ_dp] at h0
    exact (show (2 : ZMod 3) ≠ 1 by decide) h0
  have hUnot : wordU_dp ∉ ({wordQ_dp, wordV_dp} : Finset Gadget2Word) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hQU, Ne.symm hVU⟩
  have hQnot : wordQ_dp ∉ ({wordV_dp} : Finset Gadget2Word) := by
    simp only [Finset.mem_singleton]
    exact Ne.symm hVQ
  have hUQadj : IsBkmAdj wordU_dp wordQ_dp := by
    intro a b hab
    fin_cases a
    all_goals fin_cases b
    all_goals try { exact (hab rfl).elim }
    all_goals
      simp [pairCount, wordU_dp, wordQ_dp]
      decide
  have hUVadj : IsBkmAdj wordU_dp wordV_dp := by
    intro a b hab
    fin_cases a
    all_goals fin_cases b
    all_goals try { exact (hab rfl).elim }
    all_goals
      simp [pairCount, wordU_dp, wordV_dp]
      decide
  have hQVadj : IsBkmAdj wordQ_dp wordV_dp := by
    intro a b hab
    fin_cases a
    all_goals fin_cases b
    all_goals try { exact (hab rfl).elim }
    all_goals
      simp [pairCount, wordQ_dp, wordV_dp]
      decide
  have hCcard : ({wordU_dp, wordQ_dp, wordV_dp} : Finset Gadget2Word).card = 3 := by
    rw [Finset.card_insert_of_notMem hUnot, Finset.card_insert_of_notMem hQnot,
      Finset.card_singleton]
  refine ⟨?_, ?_, ?_⟩
  · exact hCcard
  · intro i
    apply Finset.eq_univ_of_card
    calc
      Finset.card (({wordU_dp, wordQ_dp, wordV_dp} : Finset Gadget2Word).image (fun x => x i)) =
          ({wordU_dp, wordQ_dp, wordV_dp} : Finset Gadget2Word).card := by
        apply Finset.card_image_of_injOn
        intro x hx y hy hxy
        change x ∈ ({wordU_dp, wordQ_dp, wordV_dp} : Finset Gadget2Word) at hx
        change y ∈ ({wordU_dp, wordQ_dp, wordV_dp} : Finset Gadget2Word) at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · rfl
        · exact (isBkmAdj_ne_coord hUQadj i hxy).elim
        · exact (isBkmAdj_ne_coord hUVadj i hxy).elim
        · exact (isBkmAdj_ne_coord hUQadj i hxy.symm).elim
        · rfl
        · exact (isBkmAdj_ne_coord hQVadj i hxy).elim
        · exact (isBkmAdj_ne_coord hUVadj i hxy.symm).elim
        · exact (isBkmAdj_ne_coord hQVadj i hxy.symm).elim
        · rfl
      _ = 3 := hCcard
      _ = Fintype.card (ZMod 3) := by simp [ZMod.card]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hxy
      | exact hUQadj
      | exact hUVadj
      | exact hQVadj
      | exact (isBkmAdj_comm.mp hUQadj)
      | exact (isBkmAdj_comm.mp hUVadj)
      | exact (isBkmAdj_comm.mp hQVadj)

theorem isTriangleSet_diffPair_RXY : IsTriangleSet 2 {wordR_dp, wordX_dp, wordY_dp} := by
  have hXR : wordX_dp ≠ wordR_dp := by
    intro h
    have h0 := congrFun h (0 : Fin 12)
    norm_num [wordX_dp, wordR_dp] at h0
  have hYR : wordY_dp ≠ wordR_dp := by
    intro h
    have h0 := congrFun h (0 : Fin 12)
    simp [wordY_dp, wordR_dp] at h0
    exact (show (2 : ZMod 3) ≠ 0 by decide) h0
  have hYX : wordY_dp ≠ wordX_dp := by
    intro h
    have h0 := congrFun h (0 : Fin 12)
    simp [wordY_dp, wordX_dp] at h0
    exact (show (2 : ZMod 3) ≠ 1 by decide) h0
  have hRnot : wordR_dp ∉ ({wordX_dp, wordY_dp} : Finset Gadget2Word) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hXR, Ne.symm hYR⟩
  have hXnot : wordX_dp ∉ ({wordY_dp} : Finset Gadget2Word) := by
    simp only [Finset.mem_singleton]
    exact Ne.symm hYX
  have hRXadj : IsBkmAdj wordR_dp wordX_dp := by
    intro a b hab
    fin_cases a
    all_goals fin_cases b
    all_goals try { exact (hab rfl).elim }
    all_goals
      simp [pairCount, wordR_dp, wordX_dp]
      decide
  have hRYadj : IsBkmAdj wordR_dp wordY_dp := by
    intro a b hab
    fin_cases a
    all_goals fin_cases b
    all_goals try { exact (hab rfl).elim }
    all_goals
      simp [pairCount, wordR_dp, wordY_dp]
      decide
  have hXYadj : IsBkmAdj wordX_dp wordY_dp := by
    intro a b hab
    fin_cases a
    all_goals fin_cases b
    all_goals try { exact (hab rfl).elim }
    all_goals
      simp [pairCount, wordX_dp, wordY_dp]
      decide
  have hCcard : ({wordR_dp, wordX_dp, wordY_dp} : Finset Gadget2Word).card = 3 := by
    rw [Finset.card_insert_of_notMem hRnot, Finset.card_insert_of_notMem hXnot,
      Finset.card_singleton]
  refine ⟨?_, ?_, ?_⟩
  · exact hCcard
  · intro i
    apply Finset.eq_univ_of_card
    calc
      Finset.card (({wordR_dp, wordX_dp, wordY_dp} : Finset Gadget2Word).image (fun x => x i)) =
          ({wordR_dp, wordX_dp, wordY_dp} : Finset Gadget2Word).card := by
        apply Finset.card_image_of_injOn
        intro x hx y hy hxy
        change x ∈ ({wordR_dp, wordX_dp, wordY_dp} : Finset Gadget2Word) at hx
        change y ∈ ({wordR_dp, wordX_dp, wordY_dp} : Finset Gadget2Word) at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · rfl
        · exact (isBkmAdj_ne_coord hRXadj i hxy).elim
        · exact (isBkmAdj_ne_coord hRYadj i hxy).elim
        · exact (isBkmAdj_ne_coord hRXadj i hxy.symm).elim
        · rfl
        · exact (isBkmAdj_ne_coord hXYadj i hxy).elim
        · exact (isBkmAdj_ne_coord hRYadj i hxy.symm).elim
        · exact (isBkmAdj_ne_coord hXYadj i hxy.symm).elim
        · rfl
      _ = 3 := hCcard
      _ = Fintype.card (ZMod 3) := by simp [ZMod.card]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hxy
      | exact hRXadj
      | exact hRYadj
      | exact hXYadj
      | exact (isBkmAdj_comm.mp hRXadj)
      | exact (isBkmAdj_comm.mp hRYadj)
      | exact (isBkmAdj_comm.mp hXYadj)

/-- **Different-pair swap trade identity.** Also an unconditional cancellation identity. -/
theorem tradeIdentity_diffPair :
    dirac wordU_dp + dirac wordS_dp + dirac wordY_dp
        + (dirac wordP_dp + dirac wordX_dp + dirac wordV_dp)
        - (dirac wordU_dp + dirac wordQ_dp + dirac wordV_dp)
        - (dirac wordR_dp + dirac wordX_dp + dirac wordY_dp)
      = dirac wordP_dp - dirac wordQ_dp - dirac wordR_dp + dirac wordS_dp := by
  abel

/-! ### Balanced tail words for padding -/

/-- A constant block of one color in the tail of a padded gadget. -/
def padBlock (s : ℕ) (c : ZMod 3) : LongCodePoint 3 s := fun _ => c

/-- Append six equal-length color blocks, with the index cast made explicit because
`wordLen (n + 1)` is definitionally `6 * (n + 1)` rather than a nested sum. -/
def padAppend6 (s : ℕ) (a b c d e f : LongCodePoint 3 s) :
    LongCodePoint 3 (6 * s) :=
  let eq : s + s + s + s + s + s = 6 * s := by omega
  fun i => Fin.append (Fin.append (Fin.append (Fin.append (Fin.append a b) c) d) e) f
    (Fin.cast eq.symm i)

/-- Pair counts of two six-block words are the sum of their six block contributions. -/
lemma padAppend6_pairCount (s : ℕ)
    (a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅ : ZMod 3) (a b : ZMod 3) :
    pairCount
        (padAppend6 s (padBlock s a₀) (padBlock s a₁) (padBlock s a₂) (padBlock s a₃)
          (padBlock s a₄) (padBlock s a₅))
        (padAppend6 s (padBlock s b₀) (padBlock s b₁) (padBlock s b₂) (padBlock s b₃)
          (padBlock s b₄) (padBlock s b₅)) a b =
      (if a₀ = a ∧ b₀ = b then s else 0) +
      (if a₁ = a ∧ b₁ = b then s else 0) +
      (if a₂ = a ∧ b₂ = b then s else 0) +
      (if a₃ = a ∧ b₃ = b then s else 0) +
      (if a₄ = a ∧ b₄ = b then s else 0) +
      (if a₅ = a ∧ b₅ = b then s else 0) := by
  rw [pairCount, Finset.card_filter]
  let m := s + s + s + s + s + s
  have heq : m = 6 * s := by
    dsimp [m]
    omega
  let equiv : Fin m ≃ Fin (6 * s) := Fin.castOrderIso heq
  let t₁ : Fin m → ZMod 3 :=
    Fin.append (Fin.append (Fin.append (Fin.append (Fin.append
      (padBlock s a₀) (padBlock s a₁)) (padBlock s a₂))
      (padBlock s a₃)) (padBlock s a₄)) (padBlock s a₅)
  let t₂ : Fin m → ZMod 3 :=
    Fin.append (Fin.append (Fin.append (Fin.append (Fin.append
      (padBlock s b₀) (padBlock s b₁)) (padBlock s b₂))
      (padBlock s b₃)) (padBlock s b₄)) (padBlock s b₅)
  have hsum :
      (∑ i : Fin m, if t₁ i = a ∧ t₂ i = b then 1 else 0) =
        ∑ i : Fin (6 * s),
          if padAppend6 s (padBlock s a₀) (padBlock s a₁) (padBlock s a₂) (padBlock s a₃)
              (padBlock s a₄) (padBlock s a₅) i = a ∧
            padAppend6 s (padBlock s b₀) (padBlock s b₁) (padBlock s b₂) (padBlock s b₃)
              (padBlock s b₄) (padBlock s b₅) i = b then 1 else 0 := by
    apply Fintype.sum_equiv equiv
    intro i
    simp [equiv, t₁, t₂, padAppend6, Fin.castOrderIso_apply]
  rw [← hsum]
  repeat' rw [Fin.sum_univ_add]
  simp only [t₁, t₂, Fin.append_left, Fin.append_right, padBlock]
  simp [Finset.card_univ]

/-- The filler tail word used by the padding construction: six blocks of length `s` colored
`0,0,1,1,2,2`. -/
def padFiller (s : ℕ) : LongCodePoint 3 (6 * s) :=
  padAppend6 s (padBlock s 0) (padBlock s 0) (padBlock s 1) (padBlock s 1) (padBlock s 2)
    (padBlock s 2)

/-- The split tail word: six blocks colored `1,2,2,0,0,1`, so that each color class of
`padFiller` is split evenly between the other two colors. -/
def padSplit (s : ℕ) : LongCodePoint 3 (6 * s) :=
  padAppend6 s (padBlock s 1) (padBlock s 2) (padBlock s 2) (padBlock s 0) (padBlock s 0)
    (padBlock s 1)

/-- The completion tail word: six blocks colored `2,1,0,2,1,0`, the coordinatewise third color
of `padFiller` and `padSplit`. -/
def padComplete (s : ℕ) : LongCodePoint 3 (6 * s) :=
  padAppend6 s (padBlock s 2) (padBlock s 1) (padBlock s 0) (padBlock s 2) (padBlock s 1)
    (padBlock s 0)

/-- Every distinct ordered color pair occurs once per tail block in each required pair of
filler, split, and completion words. This is the balanced-tail step in the padding lemma. -/
lemma tailPairCount (s : ℕ) (a b : ZMod 3) (hab : a ≠ b) :
    pairCount (padFiller s) (padSplit s) a b = s ∧
    pairCount (padFiller s) (padComplete s) a b = s ∧
    pairCount (padSplit s) (padComplete s) a b = s := by
  have h₁ := padAppend6_pairCount s 0 0 1 1 2 2 1 2 2 0 0 1 a b
  have h₂ := padAppend6_pairCount s 0 0 1 1 2 2 2 1 0 2 1 0 a b
  have h₃ := padAppend6_pairCount s 1 2 2 0 0 1 2 1 0 2 1 0 a b
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by
    fin_cases a
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
  have hb : b = 0 ∨ b = 1 ∨ b = 2 := by
    fin_cases b
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have h02 : (0 : ZMod 3) ≠ 2 := by decide
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  simp only [padFiller, padSplit, padComplete]
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
  all_goals subst a
  all_goals subst b
  all_goals
    try { exact (hab rfl).elim }
  all_goals
    simp [h01, h02, h10, h12, h20, h21] at h₁ h₂ h₃ ⊢
    constructor
    · exact h₁
    constructor
    · exact h₂
    · exact h₃

lemma pairCount_eq_sum {N : ℕ} (x y : LongCodePoint 3 N) (a b : ZMod 3) :
    pairCount x y a b = ∑ i : Fin N, if x i = a ∧ y i = b then 1 else 0 := by
  rw [pairCount, Finset.card_filter]

/-- Append an `n = 2` gadget word to a six-block tail. -/
def paddedWord (s : ℕ) (u : Gadget2Word) (tail : LongCodePoint 3 (6 * s)) :
    LongCodePoint 3 (wordLen (s + 2)) :=
  let eq : wordLen 2 + 6 * s = wordLen (s + 2) := by
    simp [wordLen]
    omega
  fun i => Fin.append u tail (Fin.cast eq.symm i)

lemma paddedWord_pairCount (s : ℕ) (u v : Gadget2Word)
    (tailU tailV : LongCodePoint 3 (6 * s)) (a b : ZMod 3) :
    pairCount (paddedWord s u tailU) (paddedWord s v tailV) a b =
      pairCount u v a b + pairCount tailU tailV a b := by
  rw [pairCount_eq_sum]
  let m := wordLen 2 + 6 * s
  have heq : m = wordLen (s + 2) := by
    dsimp [m]
    simp [wordLen]
    omega
  let equiv : Fin m ≃ Fin (wordLen (s + 2)) := Fin.castOrderIso heq
  let t₁ : Fin m → ZMod 3 := Fin.append u tailU
  let t₂ : Fin m → ZMod 3 := Fin.append v tailV
  have hsum :
      (∑ i : Fin m, if t₁ i = a ∧ t₂ i = b then 1 else 0) =
        ∑ i : Fin (wordLen (s + 2)),
          if paddedWord s u tailU i = a ∧ paddedWord s v tailV i = b then 1 else 0 := by
    apply Fintype.sum_equiv equiv
    intro i
    simp [equiv, t₁, t₂, paddedWord, Fin.castOrderIso_apply]
  rw [← hsum, Fin.sum_univ_add]
  simp only [t₁, t₂, Fin.append_left, Fin.append_right]
  rw [← pairCount_eq_sum, ← pairCount_eq_sum]

lemma pairCount_swap {N : ℕ} (x y : LongCodePoint 3 N) (a b : ZMod 3) :
    pairCount x y a b = pairCount y x b a := by
  rw [pairCount, pairCount]
  congr 1
  ext i
  simp [and_comm]

lemma isBkmAdj_padded (s : ℕ) (u v : Gadget2Word)
    (tailU tailV : LongCodePoint 3 (6 * s)) (huv : IsBkmAdj u v)
    (htail : ∀ a b : ZMod 3, a ≠ b → pairCount tailU tailV a b = s) :
    IsBkmAdj (paddedWord s u tailU) (paddedWord s v tailV) := by
  intro a b hab
  rw [paddedWord_pairCount, huv a b hab, htail a b hab]
  omega

lemma isTriangleSet_padded (s : ℕ) (u v w : Gadget2Word)
    (tailU tailV tailW : LongCodePoint 3 (6 * s))
    (hbase : IsTriangleSet 2 {u, v, w})
    (htailUV : ∀ a b : ZMod 3, a ≠ b → pairCount tailU tailV a b = s)
    (htailUW : ∀ a b : ZMod 3, a ≠ b → pairCount tailU tailW a b = s)
    (htailVW : ∀ a b : ZMod 3, a ≠ b → pairCount tailV tailW a b = s) :
    IsTriangleSet (s + 2)
      {paddedWord s u tailU, paddedWord s v tailV, paddedWord s w tailW} := by
  have huv_ne : u ≠ v := by
    intro huv
    have hcard := hbase.1
    rw [huv] at hcard
    have hcard' : ({v, w} : Finset Gadget2Word).card = 3 := by simpa using hcard
    have hle : ({v, w} : Finset Gadget2Word).card ≤ 2 := Finset.card_le_two
    rw [hcard'] at hle
    omega
  have huw_ne : u ≠ w := by
    intro huw
    have hcard := hbase.1
    rw [huw] at hcard
    have hcard' : ({v, w} : Finset Gadget2Word).card = 3 := by simpa using hcard
    have hle : ({v, w} : Finset Gadget2Word).card ≤ 2 := Finset.card_le_two
    rw [hcard'] at hle
    omega
  have hvw_ne : v ≠ w := by
    intro hvw
    have hcard := hbase.1
    rw [hvw] at hcard
    have hcard' : ({u, w} : Finset Gadget2Word).card = 3 := by simpa using hcard
    have hle : ({u, w} : Finset Gadget2Word).card ≤ 2 := Finset.card_le_two
    rw [hcard'] at hle
    omega
  have huv : IsBkmAdj u v := hbase.2.2 u (by simp) v (by simp) huv_ne
  have huw : IsBkmAdj u w := hbase.2.2 u (by simp) w (by simp) huw_ne
  have hvw : IsBkmAdj v w := hbase.2.2 v (by simp) w (by simp) hvw_ne
  let pU := paddedWord s u tailU
  let pV := paddedWord s v tailV
  let pW := paddedWord s w tailW
  have hpUV : IsBkmAdj pU pV := by
    dsimp [pU, pV]
    exact isBkmAdj_padded s u v tailU tailV huv htailUV
  have hpUW : IsBkmAdj pU pW := by
    dsimp [pU, pW]
    exact isBkmAdj_padded s u w tailU tailW huw htailUW
  have hpVW : IsBkmAdj pV pW := by
    dsimp [pV, pW]
    exact isBkmAdj_padded s v w tailV tailW hvw htailVW
  have hpos : 0 < wordLen (s + 2) := by
    simp [wordLen]
  have i0 : Fin (wordLen (s + 2)) := ⟨0, hpos⟩
  have hpUV_ne : pU ≠ pV := by
    intro h
    exact (isBkmAdj_ne_coord hpUV i0) (congrFun h i0)
  have hpUW_ne : pU ≠ pW := by
    intro h
    exact (isBkmAdj_ne_coord hpUW i0) (congrFun h i0)
  have hpVW_ne : pV ≠ pW := by
    intro h
    exact (isBkmAdj_ne_coord hpVW i0) (congrFun h i0)
  have hpUnot : pU ∉ ({pV, pW} : Finset (LongCodePoint 3 (wordLen (s + 2)))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hpUV_ne, hpUW_ne⟩
  have hpVnot : pV ∉ ({pW} : Finset (LongCodePoint 3 (wordLen (s + 2)))) := by
    simp only [Finset.mem_singleton]
    exact hpVW_ne
  have hcard : ({pU, pV, pW} : Finset (LongCodePoint 3 (wordLen (s + 2)))).card = 3 := by
    rw [Finset.card_insert_of_notMem hpUnot, Finset.card_insert_of_notMem hpVnot,
      Finset.card_singleton]
  change IsTriangleSet (s + 2) {pU, pV, pW}
  refine ⟨hcard, ?_, ?_⟩
  · intro i
    apply Finset.eq_univ_of_card
    calc
      Finset.card (({pU, pV, pW} : Finset (LongCodePoint 3 (wordLen (s + 2)))).image
          (fun x => x i)) =
          ({pU, pV, pW} : Finset (LongCodePoint 3 (wordLen (s + 2)))).card := by
        apply Finset.card_image_of_injOn
        intro x hx y hy hxy
        change x ∈ ({pU, pV, pW} : Finset (LongCodePoint 3 (wordLen (s + 2)))) at hx
        change y ∈ ({pU, pV, pW} : Finset (LongCodePoint 3 (wordLen (s + 2)))) at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · rfl
        · exact (isBkmAdj_ne_coord hpUV i hxy).elim
        · exact (isBkmAdj_ne_coord hpUW i hxy).elim
        · exact (isBkmAdj_ne_coord hpUV i hxy.symm).elim
        · rfl
        · exact (isBkmAdj_ne_coord hpVW i hxy).elim
        · exact (isBkmAdj_ne_coord hpUW i hxy.symm).elim
        · exact (isBkmAdj_ne_coord hpVW i hxy.symm).elim
        · rfl
      _ = 3 := hcard
      _ = Fintype.card (ZMod 3) := by simp [ZMod.card]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hxy
      | exact hpUV
      | exact hpUW
      | exact hpVW
      | exact (isBkmAdj_comm.mp hpUV)
      | exact (isBkmAdj_comm.mp hpUW)
      | exact (isBkmAdj_comm.mp hpVW)

lemma tailPairCount_swap (s : ℕ) (a b : ZMod 3) (hab : a ≠ b) :
    pairCount (padSplit s) (padFiller s) a b = s ∧
    pairCount (padComplete s) (padFiller s) a b = s ∧
    pairCount (padComplete s) (padSplit s) a b = s := by
  have h := tailPairCount s b a hab.symm
  constructor
  · rw [pairCount_swap]
    exact h.1
  constructor
  · rw [pairCount_swap]
    exact h.2.1
  · rw [pairCount_swap]
    exact h.2.2

lemma isTriangleSet_padded_samePair_PAB (s : ℕ) :
    IsTriangleSet (s + 2)
      {paddedWord s wordP_sp (padFiller s), paddedWord s wordA_sp (padSplit s),
        paddedWord s wordB_sp (padComplete s)} := by
  exact isTriangleSet_padded s wordP_sp wordA_sp wordB_sp
    (padFiller s) (padSplit s) (padComplete s) isTriangleSet_samePair_PAB
    (fun a b hab => (tailPairCount s a b hab).1)
    (fun a b hab => (tailPairCount s a b hab).2.1)
    (fun a b hab => (tailPairCount s a b hab).2.2)

lemma isTriangleSet_padded_samePair_DSE (s : ℕ) :
    IsTriangleSet (s + 2)
      {paddedWord s wordD_sp (padSplit s), paddedWord s wordS_sp (padFiller s),
        paddedWord s wordE_sp (padComplete s)} := by
  exact isTriangleSet_padded s wordD_sp wordS_sp wordE_sp
    (padSplit s) (padFiller s) (padComplete s) isTriangleSet_samePair_DSE
    (fun a b hab => (tailPairCount_swap s a b hab).1)
    (fun a b hab => (tailPairCount s a b hab).2.2)
    (fun a b hab => (tailPairCount s a b hab).2.1)

lemma isTriangleSet_padded_samePair_RAE (s : ℕ) :
    IsTriangleSet (s + 2)
      {paddedWord s wordR_sp (padFiller s), paddedWord s wordA_sp (padSplit s),
        paddedWord s wordE_sp (padComplete s)} := by
  exact isTriangleSet_padded s wordR_sp wordA_sp wordE_sp
    (padFiller s) (padSplit s) (padComplete s) isTriangleSet_samePair_RAE
    (fun a b hab => (tailPairCount s a b hab).1)
    (fun a b hab => (tailPairCount s a b hab).2.1)
    (fun a b hab => (tailPairCount s a b hab).2.2)

lemma isTriangleSet_padded_samePair_DQB (s : ℕ) :
    IsTriangleSet (s + 2)
      {paddedWord s wordD_sp (padSplit s), paddedWord s wordQ_sp (padFiller s),
        paddedWord s wordB_sp (padComplete s)} := by
  exact isTriangleSet_padded s wordD_sp wordQ_sp wordB_sp
    (padSplit s) (padFiller s) (padComplete s) isTriangleSet_samePair_DQB
    (fun a b hab => (tailPairCount_swap s a b hab).1)
    (fun a b hab => (tailPairCount s a b hab).2.2)
    (fun a b hab => (tailPairCount s a b hab).2.1)

lemma isTriangleSet_padded_diffPair_USY (s : ℕ) :
    IsTriangleSet (s + 2)
      {paddedWord s wordU_dp (padSplit s), paddedWord s wordS_dp (padFiller s),
        paddedWord s wordY_dp (padComplete s)} := by
  exact isTriangleSet_padded s wordU_dp wordS_dp wordY_dp
    (padSplit s) (padFiller s) (padComplete s) isTriangleSet_diffPair_USY
    (fun a b hab => (tailPairCount_swap s a b hab).1)
    (fun a b hab => (tailPairCount s a b hab).2.2)
    (fun a b hab => (tailPairCount s a b hab).2.1)

lemma isTriangleSet_padded_diffPair_PXV (s : ℕ) :
    IsTriangleSet (s + 2)
      {paddedWord s wordP_dp (padFiller s), paddedWord s wordX_dp (padSplit s),
        paddedWord s wordV_dp (padComplete s)} := by
  exact isTriangleSet_padded s wordP_dp wordX_dp wordV_dp
    (padFiller s) (padSplit s) (padComplete s) isTriangleSet_diffPair_PXV
    (fun a b hab => (tailPairCount s a b hab).1)
    (fun a b hab => (tailPairCount s a b hab).2.1)
    (fun a b hab => (tailPairCount s a b hab).2.2)

lemma isTriangleSet_padded_diffPair_UQV (s : ℕ) :
    IsTriangleSet (s + 2)
      {paddedWord s wordU_dp (padSplit s), paddedWord s wordQ_dp (padFiller s),
        paddedWord s wordV_dp (padComplete s)} := by
  exact isTriangleSet_padded s wordU_dp wordQ_dp wordV_dp
    (padSplit s) (padFiller s) (padComplete s) isTriangleSet_diffPair_UQV
    (fun a b hab => (tailPairCount_swap s a b hab).1)
    (fun a b hab => (tailPairCount s a b hab).2.2)
    (fun a b hab => (tailPairCount s a b hab).2.1)

lemma isTriangleSet_padded_diffPair_RXY (s : ℕ) :
    IsTriangleSet (s + 2)
      {paddedWord s wordR_dp (padFiller s), paddedWord s wordX_dp (padSplit s),
        paddedWord s wordY_dp (padComplete s)} := by
  exact isTriangleSet_padded s wordR_dp wordX_dp wordY_dp
    (padFiller s) (padSplit s) (padComplete s) isTriangleSet_diffPair_RXY
    (fun a b hab => (tailPairCount s a b hab).1)
    (fun a b hab => (tailPairCount s a b hab).2.1)
    (fun a b hab => (tailPairCount s a b hab).2.2)

/-! ## Padding lemma -/

/-- Transport of a word by a coordinate permutation `π` and a color permutation `ρ`:
`(transportWord π ρ z) i = ρ (z (π⁻¹ i))`. -/
def transportWord {N : ℕ} (π : Equiv.Perm (Fin N))
    (ρ : Equiv.Perm (ZMod 3)) (z : LongCodePoint 3 N) : LongCodePoint 3 N :=
  fun i => ρ (z (π.symm i))

lemma transportWord_swap {N : ℕ} (π : Equiv.Perm (Fin N))
    (ρ : Equiv.Perm (ZMod 3)) (a b : Fin N) (z : LongCodePoint 3 N) :
    swapCoords (π a) (π b) (transportWord π ρ z) =
      transportWord π ρ (swapCoords a b z) := by
  funext t
  have hconj : π.symm (Equiv.swap (π a) (π b) t) =
      Equiv.swap a b (π.symm t) := by
    by_cases hta : t = π a
    · subst t
      simp
    · by_cases htb : t = π b
      · subst t
        simp
      · have hta' : π.symm t ≠ a := by
          intro h
          apply hta
          rw [← π.apply_symm_apply t, h]
        have htb' : π.symm t ≠ b := by
          intro h
          apply htb
          rw [← π.apply_symm_apply t, h]
        simp [Equiv.swap_apply_of_ne_of_ne hta htb,
          Equiv.swap_apply_of_ne_of_ne hta' htb']
  simp only [transportWord, swapCoords]
  rw [hconj]

lemma transportWord_comp_refl {N : ℕ} (π : Equiv.Perm (Fin N))
    (ρ : Equiv.Perm (ZMod 3)) (z : LongCodePoint 3 N) :
    transportWord π (Equiv.refl _) (transportWord (Equiv.refl _) ρ z) =
      transportWord π ρ z := by
  rfl

lemma pairCount_transport {N : ℕ} (π : Equiv.Perm (Fin N))
    (ρ : Equiv.Perm (ZMod 3)) (x y : LongCodePoint 3 N) (a b : ZMod 3) :
    pairCount (transportWord π ρ x) (transportWord π ρ y) a b =
      pairCount x y (ρ.symm a) (ρ.symm b) := by
  rw [pairCount, pairCount]
  refine Finset.card_bij' (fun i _ => π.symm i) (fun i _ => π i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    rcases hi.2 with ⟨hxi, hyi⟩
    refine ⟨Finset.mem_univ _, ?_⟩
    constructor
    · exact (ρ.eq_symm_apply).mpr (by simpa [transportWord] using hxi)
    · exact (ρ.eq_symm_apply).mpr (by simpa [transportWord] using hyi)
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    rcases hi.2 with ⟨hxi, hyi⟩
    refine ⟨Finset.mem_univ _, ?_⟩
    constructor
    · apply (ρ.eq_symm_apply).mp
      simpa [transportWord] using hxi
    · apply (ρ.eq_symm_apply).mp
      simpa [transportWord] using hyi
  · intro i _
    simp
  · intro i _
    simp

lemma symbolCount_transport {N : ℕ} (π : Equiv.Perm (Fin N))
    (ρ : Equiv.Perm (ZMod 3)) (x : LongCodePoint 3 N) (a : ZMod 3) :
    symbolCount (transportWord π ρ x) a = symbolCount x (ρ.symm a) := by
  rw [symbolCount, symbolCount]
  refine Finset.card_bij' (fun i _ => π.symm i) (fun i _ => π i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    exact (ρ.eq_symm_apply).mpr (by simpa [transportWord] using hi.2)
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    apply (ρ.eq_symm_apply).mp
    simpa [transportWord] using hi.2
  · intro i _
    simp
  · intro i _
    simp

lemma transportWord_injective {N : ℕ} (π : Equiv.Perm (Fin N))
    (ρ : Equiv.Perm (ZMod 3)) :
    Function.Injective (transportWord π ρ : LongCodePoint 3 N → LongCodePoint 3 N) := by
  intro x y hxy
  funext i
  have hi := congrFun hxy (π i)
  apply ρ.injective
  simpa [transportWord] using hi

lemma isTriangleSet_transport {n : ℕ}
    (π : Equiv.Perm (Fin (wordLen n))) (ρ : Equiv.Perm (ZMod 3))
    (C : Finset (LongCodePoint 3 (wordLen n))) (hC : IsTriangleSet n C) :
    IsTriangleSet n (C.image (transportWord π ρ)) := by
  have hF : Function.Injective
      (transportWord π ρ : LongCodePoint 3 (wordLen n) →
        LongCodePoint 3 (wordLen n)) := transportWord_injective π ρ
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective C hF]
    exact hC.1
  · intro i
    calc
      (C.image (transportWord π ρ)).image (fun z => z i) =
          C.image (fun z => ρ (z (π.symm i))) := by
            rw [Finset.image_image]
            rfl
      _ = (Finset.image ρ (C.image (fun z => z (π.symm i)))) := by
            rw [Finset.image_image]
            rfl
      _ = Finset.image ρ (Finset.univ : Finset (ZMod 3)) := by
            rw [hC.2.1 (π.symm i)]
      _ = Finset.univ := by
            ext a
            constructor
            · intro _
              exact Finset.mem_univ _
            · intro _
              exact Finset.mem_image.mpr ⟨ρ.symm a, Finset.mem_univ _, by simp⟩
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨x₀, hx₀, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨y₀, hy₀, rfl⟩
    have hxy₀ : x₀ ≠ y₀ := by
      intro h
      apply hxy
      simp [h]
    intro a b hab
    rw [pairCount_transport]
    exact hC.2.2 x₀ hx₀ y₀ hy₀ hxy₀ (ρ.symm a) (ρ.symm b) (by
      intro hs
      apply hab
      exact ρ.injective (by simpa using congrArg ρ hs))

lemma exists_colorPerm (a b : ZMod 3) (hab : a ≠ b) :
    ∃ ρ : Equiv.Perm (ZMod 3), ρ 0 = a ∧ ρ 1 = b ∧ ρ 2 = thirdColor a b := by
  let g : Fin 3 → ZMod 3 := fun c =>
    if c = 0 then a else if c = 1 then b else thirdColor a b
  have hca : thirdColor a b ≠ a := thirdColor_ne_left a b hab
  have hcb : thirdColor a b ≠ b := thirdColor_ne_right a b hab
  have hg : Function.Injective g := by
    intro c d hcd
    fin_cases c <;> fin_cases d
    all_goals first
      | rfl
      | (simp [g] at hcd; exact (hca hcd).elim)
      | (simp [g] at hcd; exact (hca hcd.symm).elim)
      | (simp [g] at hcd; exact (hcb hcd).elim)
      | (simp [g] at hcd; exact (hcb hcd.symm).elim)
      | (simp [g] at hcd; exact (hab hcd).elim)
      | (simp [g] at hcd; exact (hab hcd.symm).elim)
  obtain ⟨ρ, hρ⟩ := Equiv.Perm.exists_extending_pair
    (ZMod.finEquiv 3) g (ZMod.finEquiv 3).injective hg
  refine ⟨ρ, ?_, ?_, ?_⟩
  · have h := hρ (0 : Fin 3)
    have h0 : (ZMod.finEquiv 3) (0 : Fin 3) = (0 : ZMod 3) := rfl
    rw [h0] at h
    simpa [g] using h
  · have h := hρ (1 : Fin 3)
    have h1 : (ZMod.finEquiv 3) (1 : Fin 3) = (1 : ZMod 3) := rfl
    rw [h1] at h
    simpa [g] using h
  · have h := hρ (2 : Fin 3)
    have h2 : (ZMod.finEquiv 3) (2 : Fin 3) = (2 : ZMod 3) := rfl
    rw [h2] at h
    simpa [g] using h

lemma fixed_coordinate_transport {N : ℕ} [NeZero N]
    (T : Finset (Fin N)) (τ : Equiv.Perm (Fin N))
    (z x : LongCodePoint 3 N)
    (hT : ∀ a ∈ T, x (τ a) = z a)
    (A : ZMod 3 → ℕ)
    (hz : ∀ c : ZMod 3, symbolCount z c = A c)
    (hx : ∀ c : ZMod 3, symbolCount x c = A c) :
    ∃ π : Equiv.Perm (Fin N),
      (∀ a ∈ T, π a = τ a) ∧ ∀ a, x (π a) = z a := by
  let w : Fin N → ZMod 3 := fun a => x (τ a)
  have htotal : ∀ c : ZMod 3, countOn (Finset.univ : Finset (Fin N)) w c =
      countOn (Finset.univ : Finset (Fin N)) z c := by
    intro c
    rw [countOn_univ_eq_symbolCount, countOn_univ_eq_symbolCount]
    calc
      symbolCount w c = symbolCount x c := by
        have htr := symbolCount_transport τ.symm (Equiv.refl _) x c
        have heq : transportWord τ.symm (Equiv.refl _) x = w := by
          funext a
          simp [transportWord, w]
        rw [heq] at htr
        exact htr
      _ = A c := hx c
      _ = symbolCount z c := (hz c).symm
  have hTcount : ∀ c : ZMod 3, countOn T w c = countOn T z c := by
    intro c
    unfold countOn
    apply congrArg Finset.card
    ext a
    by_cases ha : a ∈ T
    · simp only [Finset.mem_filter, ha, true_and]
      change (x (τ a) = c) ↔ z a = c
      rw [hT a ha]
    · simp [ha]
  have hcomp : ∀ c : ZMod 3, countOn Tᶜ w c = countOn Tᶜ z c := by
    intro c
    have hw := countOn_add_countOn_compl T w c
    have hz' := countOn_add_countOn_compl T z c
    have htw := hTcount c
    have htotal' := htotal c
    omega
  obtain ⟨σ, hσT, hσ⟩ := exists_perm_fixing_of_countOn_compl_eq T
    (fun a ha => hT a ha) hcomp
  refine ⟨σ.symm.trans τ, ?_, ?_⟩
  · intro a ha
    rw [Equiv.trans_apply]
    have hsinv : σ.symm a = a := by
      have h := congrArg σ.symm (hσT a ha)
      simpa using h.symm
    rw [hsinv]
  · intro a
    have h := hσ (σ.symm a)
    rw [Equiv.trans_apply]
    simpa [w] using h.symm

/-- The position in the padded word of length `6(s+2)` of coordinate `r` of the gadget word. -/
def srcPos (s : ℕ) (r : Fin (wordLen 2)) : Fin (wordLen (s + 2)) :=
  let eq : wordLen 2 + 6 * s = wordLen (s + 2) := by
    simp [wordLen]
    omega
  Fin.cast eq (Fin.castAdd (6 * s) r)

lemma paddedWord_apply_srcPos (s : ℕ) (u : Gadget2Word)
    (tail : LongCodePoint 3 (6 * s)) (r : Fin (wordLen 2)) :
    paddedWord s u tail (srcPos s r) = u r := by
  simp [srcPos, paddedWord]

lemma word_eq_swap_of_off {N : ℕ} (a b : Fin N)
    (z w : LongCodePoint 3 N)
    (hleft : w a = z b) (hright : w b = z a)
    (hoff : ∀ t, t ≠ a → t ≠ b → w t = z t) :
    w = swapCoords a b z := by
  funext t
  by_cases hta : t = a
  · subst t
    simpa [swapCoords] using hleft
  · by_cases htb : t = b
    · subst t
      simpa [swapCoords] using hright
    · rw [hoff t hta htb]
      simp [swapCoords, Equiv.swap_apply_of_ne_of_ne hta htb]

lemma paddedWord_eq_off_four (s : ℕ) (u v : Gadget2Word)
    (tail : LongCodePoint 3 (6 * s))
    (hbase : ∀ r : Fin (wordLen 2), 4 ≤ r.1 → u r = v r) :
    ∀ a, a ∉ ({srcPos s 0, srcPos s 1, srcPos s 2,
      srcPos s 3} : Finset (Fin (wordLen (s + 2)))) →
      paddedWord s u tail a = paddedWord s v tail a := by
  intro a ha
  let eq : wordLen 2 + 6 * s = wordLen (s + 2) := by
    simp [wordLen]
    omega
  let S : Finset (Fin (wordLen (s + 2))) :=
    {srcPos s 0, srcPos s 1, srcPos s 2, srcPos s 3}
  refine Fin.addCases
    (motive := fun q => Fin.cast eq q ∉ S →
      Fin.append u tail q = Fin.append v tail q) ?_ ?_ (Fin.cast eq.symm a) ?_
  · intro r hnot
    have hr0 : r ≠ 0 := by
      intro hr
      apply hnot
      have hpos : Fin.cast eq (Fin.castAdd (6 * s) r) = srcPos s 0 := by
        apply Fin.ext
        subst r
        simp [srcPos]
      rw [hpos]
      simp [S]
    have hr1 : r ≠ 1 := by
      intro hr
      apply hnot
      have hpos : Fin.cast eq (Fin.castAdd (6 * s) r) = srcPos s 1 := by
        apply Fin.ext
        subst r
        simp [srcPos]
      rw [hpos]
      simp [S]
    have hr2 : r ≠ 2 := by
      intro hr
      apply hnot
      have hpos : Fin.cast eq (Fin.castAdd (6 * s) r) = srcPos s 2 := by
        apply Fin.ext
        subst r
        simp [srcPos]
      rw [hpos]
      simp [S]
    have hr3 : r ≠ 3 := by
      intro hr
      apply hnot
      have hpos : Fin.cast eq (Fin.castAdd (6 * s) r) = srcPos s 3 := by
        apply Fin.ext
        subst r
        simp [srcPos]
      rw [hpos]
      simp [S]
    have hr0' : r.1 ≠ 0 := by
      intro hr
      apply hr0
      exact Fin.ext hr
    have hr1' : r.1 ≠ 1 := by
      intro hr
      apply hr1
      exact Fin.ext hr
    have hr2' : r.1 ≠ 2 := by
      intro hr
      apply hr2
      exact Fin.ext hr
    have hr3' : r.1 ≠ 3 := by
      intro hr
      apply hr3
      exact Fin.ext hr
    rw [Fin.append_left, Fin.append_left]
    exact hbase r (by omega)
  · intro t _
    rw [Fin.append_right, Fin.append_right]
  · simpa [S] using ha

lemma paddedWord_eq_off_two (s : ℕ) (u v : Gadget2Word)
    (tail : LongCodePoint 3 (6 * s)) (r t : Fin (wordLen 2))
    (hbase : ∀ q : Fin (wordLen 2), q ≠ r → q ≠ t → u q = v q) :
    ∀ a, a ∉ ({srcPos s r, srcPos s t} :
      Finset (Fin (wordLen (s + 2)))) →
      paddedWord s u tail a = paddedWord s v tail a := by
  intro a ha
  let eq : wordLen 2 + 6 * s = wordLen (s + 2) := by
    simp [wordLen]
    omega
  let S : Finset (Fin (wordLen (s + 2))) := {srcPos s r, srcPos s t}
  refine Fin.addCases
    (motive := fun q => Fin.cast eq q ∉ S →
      Fin.append u tail q = Fin.append v tail q) ?_ ?_ (Fin.cast eq.symm a) ?_
  · intro q hnot
    have hqr : q ≠ r := by
      intro hqr
      apply hnot
      have hpos : Fin.cast eq (Fin.castAdd (6 * s) q) = srcPos s r := by
        apply Fin.ext
        rw [hqr]
        simp [srcPos]
      rw [hpos]
      simp [S]
    have hqt : q ≠ t := by
      intro hqt
      apply hnot
      have hpos : Fin.cast eq (Fin.castAdd (6 * s) q) = srcPos s t := by
        apply Fin.ext
        rw [hqt]
        simp [srcPos]
      rw [hpos]
      simp [S]
    rw [Fin.append_left, Fin.append_left]
    exact hbase q hqr hqt
  · intro q _
    rw [Fin.append_right, Fin.append_right]
  · simpa [S] using ha

lemma color_padded_swap (s : ℕ) (ρ : Equiv.Perm (ZMod 3))
    (u v : Gadget2Word) (r t : Fin (wordLen 2))
    (hleft : v r = u t) (hright : v t = u r)
    (hbase : ∀ q : Fin (wordLen 2), q ≠ r → q ≠ t → u q = v q) :
    transportWord (Equiv.refl _) ρ (paddedWord s v (padFiller s)) =
      swapCoords (srcPos s r) (srcPos s t)
        (transportWord (Equiv.refl _) ρ (paddedWord s u (padFiller s))) := by
  apply word_eq_swap_of_off
  · simp [transportWord, paddedWord_apply_srcPos, hleft]
  · simp [transportWord, paddedWord_apply_srcPos, hright]
  · intro q hqr hqt
    have h := paddedWord_eq_off_two s u v (padFiller s) r t hbase q
      (by simp [hqr, hqt])
    simpa [transportWord] using congrArg ρ h.symm

lemma triangle_sum {n : ℕ} (h : LongCodePoint 3 (wordLen n) → ℝ)
    (hh : kerB n h) {u v w : LongCodePoint 3 (wordLen n)}
    (hC : IsTriangleSet n {u, v, w}) : h u + h v + h w = 0 := by
  have huv : u ≠ v := by
    intro huv
    have hcard := hC.1
    rw [huv] at hcard
    have hcard' : ({v, w} : Finset (LongCodePoint 3 (wordLen n))).card = 3 := by
      simpa using hcard
    have hle : ({v, w} : Finset (LongCodePoint 3 (wordLen n))).card ≤ 2 :=
      Finset.card_le_two
    rw [hcard'] at hle
    omega
  have huw : u ≠ w := by
    intro huw
    have hcard := hC.1
    rw [huw] at hcard
    have hcard' : ({v, w} : Finset (LongCodePoint 3 (wordLen n))).card = 3 := by
      simpa using hcard
    have hle : ({v, w} : Finset (LongCodePoint 3 (wordLen n))).card ≤ 2 :=
      Finset.card_le_two
    rw [hcard'] at hle
    omega
  have hvw : v ≠ w := by
    intro hvw
    have hcard := hC.1
    rw [hvw] at hcard
    have hcard' : ({u, w} : Finset (LongCodePoint 3 (wordLen n))).card = 3 := by
      simpa using hcard
    have hle : ({u, w} : Finset (LongCodePoint 3 (wordLen n))).card ≤ 2 :=
      Finset.card_le_two
    rw [hcard'] at hle
    omega
  have hz := hh {u, v, w} (mem_triangleSet.mpr hC)
  simpa [B, huv, huw, hvw, add_assoc] using hz

/-! The quantitative trade keeps the four triangle incidences before applying the square bound. -/

lemma B_three_eq_sum {n : ℕ} (h : LongCodePoint 3 (wordLen n) → ℝ)
    {u v w : LongCodePoint 3 (wordLen n)}
    (hC : IsTriangleSet n {u, v, w}) :
    B n h {u, v, w} = h u + h v + h w := by
  have huv : u ≠ v := by
    intro huv
    have hcard := hC.1
    rw [huv] at hcard
    have hcard' : ({v, w} : Finset (LongCodePoint 3 (wordLen n))).card = 3 := by
      simpa using hcard
    have hle : ({v, w} : Finset (LongCodePoint 3 (wordLen n))).card ≤ 2 :=
      Finset.card_le_two
    rw [hcard'] at hle
    omega
  have huw : u ≠ w := by
    intro huw
    have hcard := hC.1
    rw [huw] at hcard
    have hcard' : ({v, w} : Finset (LongCodePoint 3 (wordLen n))).card = 3 := by
      simpa using hcard
    have hle : ({v, w} : Finset (LongCodePoint 3 (wordLen n))).card ≤ 2 :=
      Finset.card_le_two
    rw [hcard'] at hle
    omega
  have hvw : v ≠ w := by
    intro hvw
    have hcard := hC.1
    rw [hvw] at hcard
    have hcard' : ({u, w} : Finset (LongCodePoint 3 (wordLen n))).card = 3 := by
      simpa using hcard
    have hle : ({u, w} : Finset (LongCodePoint 3 (wordLen n))).card ≤ 2 :=
      Finset.card_le_two
    rw [hcard'] at hle
    omega
  unfold B
  simp [huv, huw, hvw]
  ring

lemma padded_trade_same_aligned (n : ℕ) (hn : 2 ≤ n)
    (h : LongCodePoint 3 (wordLen n) → ℝ) (hh : kerB n h)
    (i j k l : Fin (wordLen n)) (hij : i ≠ j) (hkl : k ≠ l)
    (hdisj : ({i, j} : Finset (Fin (wordLen n))) ∩ {k, l} = ∅)
    (x : LongCodePoint 3 (wordLen n)) (hx : x ∈ multislice n)
    (hxij : x i ≠ x j) (hxkl : x k ≠ x l)
    (hxik : x i = x k) (hxjl : x j = x l) :
    disjointSecondDeriv h i j k l x = 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hcross : i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l := by
    constructor
    · intro hik
      have hi : i ∈ ({i, j} : Finset (Fin (wordLen (s + 2)))) ∩ {k, l} := by simp [hik]
      rw [hdisj] at hi
      simp at hi
    constructor
    · intro hil
      have hi : i ∈ ({i, j} : Finset (Fin (wordLen (s + 2)))) ∩ {k, l} := by simp [hil]
      rw [hdisj] at hi
      simp at hi
    constructor
    · intro hjk
      have hi : j ∈ ({i, j} : Finset (Fin (wordLen (s + 2)))) ∩ {k, l} := by simp [hjk]
      rw [hdisj] at hi
      simp at hi
    · intro hjl
      have hi : j ∈ ({i, j} : Finset (Fin (wordLen (s + 2)))) ∩ {k, l} := by simp [hjl]
      rw [hdisj] at hi
      simp at hi
  let f : Fin 4 → Fin (wordLen (s + 2)) :=
    ![srcPos s 0, srcPos s 1, srcPos s 2, srcPos s 3]
  let g : Fin 4 → Fin (wordLen (s + 2)) := ![i, j, k, l]
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f, srcPos]
  have hg : Function.Injective g := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [g]
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  have hτ0 : τ (srcPos s 0) = i := by
    simpa [f, g] using hτ (0 : Fin 4)
  have hτ1 : τ (srcPos s 1) = j := by
    simpa [f, g] using hτ (1 : Fin 4)
  have hτ2 : τ (srcPos s 2) = k := by
    simpa [f, g] using hτ (2 : Fin 4)
  have hτ3 : τ (srcPos s 3) = l := by
    simpa [f, g] using hτ (3 : Fin 4)
  let T : Finset (Fin (wordLen (s + 2))) :=
    {srcPos s 0, srcPos s 1, srcPos s 2, srcPos s 3}
  obtain ⟨ρ, hρ0, hρ1, hρ2⟩ := exists_colorPerm (x i) (x j) hxij
  let p := paddedWord s wordP_sp (padFiller s)
  let q := paddedWord s wordQ_sp (padFiller s)
  let r := paddedWord s wordR_sp (padFiller s)
  let ss := paddedWord s wordS_sp (padFiller s)
  let a := paddedWord s wordA_sp (padSplit s)
  let b := paddedWord s wordB_sp (padComplete s)
  let d := paddedWord s wordD_sp (padSplit s)
  let e := paddedWord s wordE_sp (padComplete s)
  have hC1 : IsTriangleSet (s + 2) {p, a, b} := by
    simpa [p, a, b] using isTriangleSet_padded_samePair_PAB s
  have hC2 : IsTriangleSet (s + 2) {d, ss, e} := by
    simpa [d, ss, e] using isTriangleSet_padded_samePair_DSE s
  have hC3 : IsTriangleSet (s + 2) {r, a, e} := by
    simpa [r, a, e] using isTriangleSet_padded_samePair_RAE s
  have hC4 : IsTriangleSet (s + 2) {d, q, b} := by
    simpa [d, q, b] using isTriangleSet_padded_samePair_DQB s
  have hpa : p ≠ a := by
    intro hpa
    have hcard := hC1.1
    rw [hpa] at hcard
    have hcard' : ({a, b} : Finset (LongCodePoint 3 (wordLen (s + 2)))).card = 3 := by
      simpa using hcard
    have hle : ({a, b} : Finset (LongCodePoint 3 (wordLen (s + 2)))).card ≤ 2 :=
      Finset.card_le_two
    rw [hcard'] at hle
    omega
  have hpaAdj : IsBkmAdj p a := hC1.2.2 p (by simp) a (by simp) hpa
  have hpbal : ∀ c : ZMod 3, symbolCount p c = 2 * (s + 2) := by
    exact mem_multislice.mp (isBkmAdj_mem_multislice_left hpaAdj)
  let zp := transportWord (Equiv.refl _) ρ p
  have hzbal : ∀ c : ZMod 3, symbolCount zp c = 2 * (s + 2) := by
    intro c
    have htr := symbolCount_transport (Equiv.refl _) ρ p c
    calc
      symbolCount zp c = symbolCount p (ρ.symm c) := by simpa [zp] using htr
      _ = 2 * (s + 2) := hpbal (ρ.symm c)
  have hxbal : ∀ c : ZMod 3, symbolCount x c = 2 * (s + 2) := mem_multislice.mp hx
  have hT : ∀ z ∈ T, x (τ z) = zp z := by
    intro z hz
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rw [hτ0]
      simp [zp, p, transportWord, paddedWord_apply_srcPos, wordP_sp, hρ0]
    · rw [hτ1]
      simp [zp, p, transportWord, paddedWord_apply_srcPos, wordP_sp, hρ1]
    · rw [hτ2, ← hxik]
      simp [zp, p, transportWord, paddedWord_apply_srcPos, wordP_sp, hρ0]
    · rw [hτ3, ← hxjl]
      simp [zp, p, transportWord, paddedWord_apply_srcPos, wordP_sp, hρ1]
  obtain ⟨π, hπT, hπmap⟩ := fixed_coordinate_transport T τ zp x hT
    (fun c => 2 * (s + 2)) hzbal hxbal
  have hπ0 : π (srcPos s 0) = i := by rw [hπT _ (by simp [T]), hτ0]
  have hπ1 : π (srcPos s 1) = j := by rw [hπT _ (by simp [T]), hτ1]
  have hπ2 : π (srcPos s 2) = k := by rw [hπT _ (by simp [T]), hτ2]
  have hπ3 : π (srcPos s 3) = l := by rw [hπT _ (by simp [T]), hτ3]
  let F : LongCodePoint 3 (wordLen (s + 2)) → LongCodePoint 3 (wordLen (s + 2)) :=
    transportWord π ρ
  have hFp : F p = x := by
    funext t
    have hm := hπmap (π.symm t)
    simpa [F, zp, transportWord] using hm.symm
  have hPQbase : ∀ v : Fin (wordLen 2), v ≠ 0 → v ≠ 1 → wordP_sp v = wordQ_sp v := by
    intro v hv0 hv1
    fin_cases v
    · exact (hv0 rfl).elim
    · exact (hv1 rfl).elim
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  have hPRbase : ∀ v : Fin (wordLen 2), v ≠ 2 → v ≠ 3 → wordP_sp v = wordR_sp v := by
    intro v hv2 hv3
    fin_cases v
    · decide
    · decide
    · exact (hv2 rfl).elim
    · exact (hv3 rfl).elim
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  have hRSbase : ∀ v : Fin (wordLen 2), v ≠ 0 → v ≠ 1 → wordR_sp v = wordS_sp v := by
    intro v hv0 hv1
    fin_cases v
    · exact (hv0 rfl).elim
    · exact (hv1 rfl).elim
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  have hPQρ := color_padded_swap s ρ wordP_sp wordQ_sp 0 1 (by
    simp [wordP_sp, wordQ_sp]) (by simp [wordP_sp, wordQ_sp]) hPQbase
  have hPRρ := color_padded_swap s ρ wordP_sp wordR_sp 2 3 (by
    simp [wordP_sp, wordR_sp]) (by simp [wordP_sp, wordR_sp]) hPRbase
  have hRSρ := color_padded_swap s ρ wordR_sp wordS_sp 0 1 (by
    simp [wordR_sp, wordS_sp]) (by simp [wordR_sp, wordS_sp]) hRSbase
  have hFq : F q = swapCoords i j x := by
    have ht := congrArg (fun z => transportWord π (Equiv.refl _) z) hPQρ
    rw [← transportWord_swap π (Equiv.refl _) (srcPos s 0)
      (srcPos s 1)] at ht
    rw [transportWord_comp_refl, transportWord_comp_refl] at ht
    simpa [F, p, q, hπ0, hπ1, hFp] using ht
  have hFr : F r = swapCoords k l x := by
    have ht := congrArg (fun z => transportWord π (Equiv.refl _) z) hPRρ
    rw [← transportWord_swap π (Equiv.refl _) (srcPos s 2)
      (srcPos s 3)] at ht
    rw [transportWord_comp_refl, transportWord_comp_refl] at ht
    simpa [F, p, r, hπ2, hπ3, hFp] using ht
  have hFs : F ss = swapCoords i j (swapCoords k l x) := by
    have ht := congrArg (fun z => transportWord π (Equiv.refl _) z) hRSρ
    rw [← transportWord_swap π (Equiv.refl _) (srcPos s 0)
      (srcPos s 1)] at ht
    rw [transportWord_comp_refl, transportWord_comp_refl] at ht
    simpa [F, r, ss, hπ0, hπ1, hFr] using ht
  have hC1' : IsTriangleSet (s + 2) {F p, F a, F b} := by
    simpa [F] using
      (isTriangleSet_transport π ρ ({p, a, b} : Finset (LongCodePoint 3 (wordLen (s + 2)))) hC1)
  have hC2' : IsTriangleSet (s + 2) {F d, F ss, F e} := by
    simpa [F] using
      (isTriangleSet_transport π ρ ({d, ss, e} : Finset (LongCodePoint 3 (wordLen (s + 2)))) hC2)
  have hC3' : IsTriangleSet (s + 2) {F r, F a, F e} := by
    simpa [F] using
      (isTriangleSet_transport π ρ ({r, a, e} : Finset (LongCodePoint 3 (wordLen (s + 2)))) hC3)
  have hC4' : IsTriangleSet (s + 2) {F d, F q, F b} := by
    simpa [F] using
      (isTriangleSet_transport π ρ ({d, q, b} : Finset (LongCodePoint 3 (wordLen (s + 2)))) hC4)
  have h1 := triangle_sum h hh hC1'
  have h2 := triangle_sum h hh hC2'
  have h3 := triangle_sum h hh hC3'
  have h4 := triangle_sum h hh hC4'
  have htrade : h (F p) - h (F q) - h (F r) + h (F ss) = 0 := by
    linarith [h1, h2, h3, h4]
  rw [hFp, hFq, hFr, hFs] at htrade
  simpa [disjointSecondDeriv] using htrade

lemma transport_padded_trade (s : ℕ)
    (h : LongCodePoint 3 (wordLen (s + 2)) → ℝ)
    (i j k l : Fin (wordLen (s + 2)))
    (x : LongCodePoint 3 (wordLen (s + 2))) (hx : x ∈ multislice (s + 2))
    (τ : Equiv.Perm (Fin (wordLen (s + 2))))
    (hτ0 : τ (srcPos s 0) = i) (hτ1 : τ (srcPos s 1) = j)
    (hτ2 : τ (srcPos s 2) = k) (hτ3 : τ (srcPos s 3) = l)
    (ρ : Equiv.Perm (ZMod 3))
    (p q r ss a b d e : LongCodePoint 3 (wordLen (s + 2)))
    (hP0 : x i = ρ (p (srcPos s 0)))
    (hP1 : x j = ρ (p (srcPos s 1)))
    (hP2 : x k = ρ (p (srcPos s 2)))
    (hP3 : x l = ρ (p (srcPos s 3)))
    (hC1 : IsTriangleSet (s + 2) {p, a, b})
    (hC2 : IsTriangleSet (s + 2) {d, ss, e})
    (hC3 : IsTriangleSet (s + 2) {r, a, e})
    (hC4 : IsTriangleSet (s + 2) {d, q, b})
    (hPQρ : transportWord (Equiv.refl _) ρ q =
      swapCoords (srcPos s 0) (srcPos s 1)
        (transportWord (Equiv.refl _) ρ p))
    (hPRρ : transportWord (Equiv.refl _) ρ r =
      swapCoords (srcPos s 2) (srcPos s 3)
        (transportWord (Equiv.refl _) ρ p))
    (hRSρ : transportWord (Equiv.refl _) ρ ss =
      swapCoords (srcPos s 0) (srcPos s 1)
        (transportWord (Equiv.refl _) ρ r)) :
    ∃ π : Equiv.Perm (Fin (wordLen (s + 2))),
      disjointSecondDeriv h i j k l x =
        B (s + 2) h
            (({p, a, b} : Finset (LongCodePoint 3 (wordLen (s + 2)))).image
              (transportWord π ρ)) +
          B (s + 2) h
            (({d, ss, e} : Finset (LongCodePoint 3 (wordLen (s + 2)))).image
              (transportWord π ρ)) -
          B (s + 2) h
            (({r, a, e} : Finset (LongCodePoint 3 (wordLen (s + 2)))).image
              (transportWord π ρ)) -
          B (s + 2) h
            (({d, q, b} : Finset (LongCodePoint 3 (wordLen (s + 2)))).image
              (transportWord π ρ)) := by
  let T : Finset (Fin (wordLen (s + 2))) :=
    {srcPos s 0, srcPos s 1, srcPos s 2, srcPos s 3}
  have hpa : p ≠ a := by
    intro hpa
    have hcard := hC1.1
    rw [hpa] at hcard
    have hcard' : ({a, b} : Finset (LongCodePoint 3 (wordLen (s + 2)))).card = 3 := by
      simpa using hcard
    have hle : ({a, b} : Finset (LongCodePoint 3 (wordLen (s + 2)))).card ≤ 2 :=
      Finset.card_le_two
    rw [hcard'] at hle
    omega
  have hpaAdj : IsBkmAdj p a := hC1.2.2 p (by simp) a (by simp) hpa
  have hpbal : ∀ c : ZMod 3, symbolCount p c = 2 * (s + 2) := by
    exact mem_multislice.mp (isBkmAdj_mem_multislice_left hpaAdj)
  let zp := transportWord (Equiv.refl _) ρ p
  have hzbal : ∀ c : ZMod 3, symbolCount zp c = 2 * (s + 2) := by
    intro c
    have htr := symbolCount_transport (Equiv.refl _) ρ p c
    calc
      symbolCount zp c = symbolCount p (ρ.symm c) := by simpa [zp] using htr
      _ = 2 * (s + 2) := hpbal (ρ.symm c)
  have hxbal : ∀ c : ZMod 3, symbolCount x c = 2 * (s + 2) := mem_multislice.mp hx
  have hT : ∀ z ∈ T, x (τ z) = zp z := by
    intro z hz
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rw [hτ0]
      simpa [zp, transportWord] using hP0
    · rw [hτ1]
      simpa [zp, transportWord] using hP1
    · rw [hτ2]
      simpa [zp, transportWord] using hP2
    · rw [hτ3]
      simpa [zp, transportWord] using hP3
  obtain ⟨π, hπT, hπmap⟩ := fixed_coordinate_transport T τ zp x hT
    (fun c => 2 * (s + 2)) hzbal hxbal
  refine ⟨π, ?_⟩
  have hπ0 : π (srcPos s 0) = i := by rw [hπT _ (by simp [T]), hτ0]
  have hπ1 : π (srcPos s 1) = j := by rw [hπT _ (by simp [T]), hτ1]
  have hπ2 : π (srcPos s 2) = k := by rw [hπT _ (by simp [T]), hτ2]
  have hπ3 : π (srcPos s 3) = l := by rw [hπT _ (by simp [T]), hτ3]
  let F : LongCodePoint 3 (wordLen (s + 2)) → LongCodePoint 3 (wordLen (s + 2)) :=
    transportWord π ρ
  have hFp : F p = x := by
    funext t
    have hm := hπmap (π.symm t)
    simpa [F, zp, transportWord] using hm.symm
  have hFq : F q = swapCoords i j x := by
    have ht := congrArg (fun z => transportWord π (Equiv.refl _) z) hPQρ
    rw [← transportWord_swap π (Equiv.refl _) (srcPos s 0)
      (srcPos s 1)] at ht
    rw [transportWord_comp_refl, transportWord_comp_refl] at ht
    simpa [F, hπ0, hπ1, hFp] using ht
  have hFr : F r = swapCoords k l x := by
    have ht := congrArg (fun z => transportWord π (Equiv.refl _) z) hPRρ
    rw [← transportWord_swap π (Equiv.refl _) (srcPos s 2)
      (srcPos s 3)] at ht
    rw [transportWord_comp_refl, transportWord_comp_refl] at ht
    simpa [F, hπ2, hπ3, hFp] using ht
  have hFs : F ss = swapCoords i j (swapCoords k l x) := by
    have ht := congrArg (fun z => transportWord π (Equiv.refl _) z) hRSρ
    rw [← transportWord_swap π (Equiv.refl _) (srcPos s 0)
      (srcPos s 1)] at ht
    rw [transportWord_comp_refl, transportWord_comp_refl] at ht
    simpa [F, hπ0, hπ1, hFr] using ht
  have hC1' : IsTriangleSet (s + 2) {F p, F a, F b} := by
    simpa [F] using
      (isTriangleSet_transport π ρ
        ({p, a, b} : Finset (LongCodePoint 3 (wordLen (s + 2)))) hC1)
  have hC2' : IsTriangleSet (s + 2) {F d, F ss, F e} := by
    simpa [F] using
      (isTriangleSet_transport π ρ
        ({d, ss, e} : Finset (LongCodePoint 3 (wordLen (s + 2)))) hC2)
  have hC3' : IsTriangleSet (s + 2) {F r, F a, F e} := by
    simpa [F] using
      (isTriangleSet_transport π ρ
        ({r, a, e} : Finset (LongCodePoint 3 (wordLen (s + 2)))) hC3)
  have hC4' : IsTriangleSet (s + 2) {F d, F q, F b} := by
    simpa [F] using
      (isTriangleSet_transport π ρ
        ({d, q, b} : Finset (LongCodePoint 3 (wordLen (s + 2)))) hC4)
  have htrade :
      h (F p) - h (F q) - h (F r) + h (F ss) =
        B (s + 2) h {F p, F a, F b} +
          B (s + 2) h {F d, F ss, F e} -
          B (s + 2) h {F r, F a, F e} -
          B (s + 2) h {F d, F q, F b} := by
    rw [B_three_eq_sum h hC1', B_three_eq_sum h hC2',
      B_three_eq_sum h hC3', B_three_eq_sum h hC4']
    ring
  have hresult :
      disjointSecondDeriv h i j k l x =
        B (s + 2) h {F p, F a, F b} +
          B (s + 2) h {F d, F ss, F e} -
          B (s + 2) h {F r, F a, F e} -
          B (s + 2) h {F d, F q, F b} := by
    have hderiv :
        disjointSecondDeriv h i j k l x =
          h (F p) - h (F q) - h (F r) + h (F ss) := by
      rw [disjointSecondDeriv, hFp, hFq, hFr, hFs]
    exact hderiv.trans htrade
  simpa [F] using hresult

lemma exists_gadgetPerm (s : ℕ)
    (i j k l : Fin (wordLen (s + 2))) (hij : i ≠ j) (hkl : k ≠ l)
    (hdisj : ({i, j} : Finset (Fin (wordLen (s + 2)))) ∩ {k, l} = ∅) :
    ∃ τ : Equiv.Perm (Fin (wordLen (s + 2))),
      τ (srcPos s 0) = i ∧ τ (srcPos s 1) = j ∧
        τ (srcPos s 2) = k ∧ τ (srcPos s 3) = l := by
  have hcross : i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l := by
    constructor
    · intro hik
      have hi : i ∈ ({i, j} : Finset (Fin (wordLen (s + 2)))) ∩ {k, l} := by simp [hik]
      rw [hdisj] at hi
      simp at hi
    constructor
    · intro hil
      have hi : i ∈ ({i, j} : Finset (Fin (wordLen (s + 2)))) ∩ {k, l} := by simp [hil]
      rw [hdisj] at hi
      simp at hi
    constructor
    · intro hjk
      have hi : j ∈ ({i, j} : Finset (Fin (wordLen (s + 2)))) ∩ {k, l} := by simp [hjk]
      rw [hdisj] at hi
      simp at hi
    · intro hjl
      have hi : j ∈ ({i, j} : Finset (Fin (wordLen (s + 2)))) ∩ {k, l} := by simp [hjl]
      rw [hdisj] at hi
      simp at hi
  let f : Fin 4 → Fin (wordLen (s + 2)) :=
    ![srcPos s 0, srcPos s 1, srcPos s 2, srcPos s 3]
  let g : Fin 4 → Fin (wordLen (s + 2)) := ![i, j, k, l]
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f, srcPos]
  have hg : Function.Injective g := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [g]
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  refine ⟨τ, ?_, ?_, ?_, ?_⟩
  · simpa [f, g] using hτ (0 : Fin 4)
  · simpa [f, g] using hτ (1 : Fin 4)
  · simpa [f, g] using hτ (2 : Fin 4)
  · simpa [f, g] using hτ (3 : Fin 4)

lemma color_pair_cases (a b c d : ZMod 3) (hab : a ≠ b) (hcd : c ≠ d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) ∨
      (a = c ∧ b ≠ d) ∨ (a = d ∧ b ≠ c) ∨
      (b = c ∧ a ≠ d) ∨ (b = d ∧ a ≠ c) := by
  by_cases hac : a = c
  · by_cases hbd : b = d
    · exact Or.inl ⟨hac, hbd⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hac, hbd⟩))
  · by_cases had : a = d
    · by_cases hbc : b = c
      · exact Or.inr (Or.inl ⟨had, hbc⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨had, hbc⟩)))
    · by_cases hbc : b = c
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hbc, had⟩))))
      · have hthird_b : thirdColor a c = b :=
          (thirdColor_eq_iff a c b hac).2 ⟨Ne.symm hab, hbc⟩
        have hthird_d : thirdColor a c = d :=
          (thirdColor_eq_iff a c d hac).2 ⟨Ne.symm had, Ne.symm hcd⟩
        have hbd : b = d := hthird_b.symm.trans hthird_d
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hbd, hac⟩))))

lemma same_gadget_transport (s : ℕ)
    (h : LongCodePoint 3 (wordLen (s + 2)) → ℝ) (hh : kerB (s + 2) h)
    (c₀ c₁ c₂ c₃ : Fin (wordLen (s + 2)))
    (x : LongCodePoint 3 (wordLen (s + 2))) (hx : x ∈ multislice (s + 2))
    (τ : Equiv.Perm (Fin (wordLen (s + 2))))
    (hτ0 : τ (srcPos s 0) = c₀) (hτ1 : τ (srcPos s 1) = c₁)
    (hτ2 : τ (srcPos s 2) = c₂) (hτ3 : τ (srcPos s 3) = c₃)
    (ρ : Equiv.Perm (ZMod 3))
    (h0 : x c₀ = ρ 0) (h1 : x c₁ = ρ 1)
    (h2 : x c₂ = ρ 0) (h3 : x c₃ = ρ 1) :
    disjointSecondDeriv h c₀ c₁ c₂ c₃ x = 0 := by
  let p := paddedWord s wordP_sp (padFiller s)
  let q := paddedWord s wordQ_sp (padFiller s)
  let r := paddedWord s wordR_sp (padFiller s)
  let ss := paddedWord s wordS_sp (padFiller s)
  let a := paddedWord s wordA_sp (padSplit s)
  let b := paddedWord s wordB_sp (padComplete s)
  let d := paddedWord s wordD_sp (padSplit s)
  let e := paddedWord s wordE_sp (padComplete s)
  have hC1 : IsTriangleSet (s + 2) {p, a, b} := by
    simpa [p, a, b] using isTriangleSet_padded_samePair_PAB s
  have hC2 : IsTriangleSet (s + 2) {d, ss, e} := by
    simpa [d, ss, e] using isTriangleSet_padded_samePair_DSE s
  have hC3 : IsTriangleSet (s + 2) {r, a, e} := by
    simpa [r, a, e] using isTriangleSet_padded_samePair_RAE s
  have hC4 : IsTriangleSet (s + 2) {d, q, b} := by
    simpa [d, q, b] using isTriangleSet_padded_samePair_DQB s
  have hP0 : x c₀ = ρ (p (srcPos s 0)) := by
    simpa [p, paddedWord_apply_srcPos, wordP_sp] using h0
  have hP1 : x c₁ = ρ (p (srcPos s 1)) := by
    simpa [p, paddedWord_apply_srcPos, wordP_sp] using h1
  have hP2 : x c₂ = ρ (p (srcPos s 2)) := by
    simpa [p, paddedWord_apply_srcPos, wordP_sp] using h2
  have hP3 : x c₃ = ρ (p (srcPos s 3)) := by
    simpa [p, paddedWord_apply_srcPos, wordP_sp] using h3
  have hPQbase : ∀ v : Fin (wordLen 2), v ≠ 0 → v ≠ 1 → wordP_sp v = wordQ_sp v := by
    intro v hv0 hv1
    fin_cases v
    · exact (hv0 rfl).elim
    · exact (hv1 rfl).elim
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  have hPRbase : ∀ v : Fin (wordLen 2), v ≠ 2 → v ≠ 3 → wordP_sp v = wordR_sp v := by
    intro v hv2 hv3
    fin_cases v
    · decide
    · decide
    · exact (hv2 rfl).elim
    · exact (hv3 rfl).elim
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  have hRSbase : ∀ v : Fin (wordLen 2), v ≠ 0 → v ≠ 1 → wordR_sp v = wordS_sp v := by
    intro v hv0 hv1
    fin_cases v
    · exact (hv0 rfl).elim
    · exact (hv1 rfl).elim
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  have hPQρ := color_padded_swap s ρ wordP_sp wordQ_sp 0 1 (by
    simp [wordP_sp, wordQ_sp]) (by simp [wordP_sp, wordQ_sp]) hPQbase
  have hPRρ := color_padded_swap s ρ wordP_sp wordR_sp 2 3 (by
    simp [wordP_sp, wordR_sp]) (by simp [wordP_sp, wordR_sp]) hPRbase
  have hRSρ := color_padded_swap s ρ wordR_sp wordS_sp 0 1 (by
    simp [wordR_sp, wordS_sp]) (by simp [wordR_sp, wordS_sp]) hRSbase
  obtain ⟨π, htransport⟩ := transport_padded_trade s h c₀ c₁ c₂ c₃ x hx τ
    hτ0 hτ1 hτ2 hτ3 ρ p q r ss a b d e hP0 hP1 hP2 hP3 hC1 hC2 hC3 hC4
    hPQρ hPRρ hRSρ
  have hC1' :
      ({p, a, b} : Finset (LongCodePoint 3 (wordLen (s + 2)))).image
          (transportWord π ρ) ∈ triangleSet (s + 2) :=
    mem_triangleSet.mpr (isTriangleSet_transport π ρ _ hC1)
  have hC2' :
      ({d, ss, e} : Finset (LongCodePoint 3 (wordLen (s + 2)))).image
          (transportWord π ρ) ∈ triangleSet (s + 2) :=
    mem_triangleSet.mpr (isTriangleSet_transport π ρ _ hC2)
  have hC3' :
      ({r, a, e} : Finset (LongCodePoint 3 (wordLen (s + 2)))).image
          (transportWord π ρ) ∈ triangleSet (s + 2) :=
    mem_triangleSet.mpr (isTriangleSet_transport π ρ _ hC3)
  have hC4' :
      ({d, q, b} : Finset (LongCodePoint 3 (wordLen (s + 2)))).image
          (transportWord π ρ) ∈ triangleSet (s + 2) :=
    mem_triangleSet.mpr (isTriangleSet_transport π ρ _ hC4)
  rw [hh _ hC1', hh _ hC2', hh _ hC3', hh _ hC4'] at htransport
  simpa using htransport

lemma diff_gadget_transport (s : ℕ)
    (h : LongCodePoint 3 (wordLen (s + 2)) → ℝ) (hh : kerB (s + 2) h)
    (c₀ c₁ c₂ c₃ : Fin (wordLen (s + 2)))
    (x : LongCodePoint 3 (wordLen (s + 2))) (hx : x ∈ multislice (s + 2))
    (τ : Equiv.Perm (Fin (wordLen (s + 2))))
    (hτ0 : τ (srcPos s 0) = c₀) (hτ1 : τ (srcPos s 1) = c₁)
    (hτ2 : τ (srcPos s 2) = c₂) (hτ3 : τ (srcPos s 3) = c₃)
    (ρ : Equiv.Perm (ZMod 3))
    (h0 : x c₀ = ρ 0) (h1 : x c₁ = ρ 1)
    (h2 : x c₂ = ρ 0) (h3 : x c₃ = ρ 2) :
    disjointSecondDeriv h c₀ c₁ c₂ c₃ x = 0 := by
  let p := paddedWord s wordP_dp (padFiller s)
  let q := paddedWord s wordQ_dp (padFiller s)
  let r := paddedWord s wordR_dp (padFiller s)
  let ss := paddedWord s wordS_dp (padFiller s)
  let a := paddedWord s wordX_dp (padSplit s)
  let b := paddedWord s wordV_dp (padComplete s)
  let d := paddedWord s wordU_dp (padSplit s)
  let e := paddedWord s wordY_dp (padComplete s)
  have hC1 : IsTriangleSet (s + 2) {p, a, b} := by
    simpa [p, a, b] using isTriangleSet_padded_diffPair_PXV s
  have hC2 : IsTriangleSet (s + 2) {d, ss, e} := by
    simpa [d, ss, e] using isTriangleSet_padded_diffPair_USY s
  have hC3 : IsTriangleSet (s + 2) {r, a, e} := by
    simpa [r, a, e] using isTriangleSet_padded_diffPair_RXY s
  have hC4 : IsTriangleSet (s + 2) {d, q, b} := by
    simpa [d, q, b] using isTriangleSet_padded_diffPair_UQV s
  have hP0 : x c₀ = ρ (p (srcPos s 0)) := by
    simpa [p, paddedWord_apply_srcPos, wordP_dp] using h0
  have hP1 : x c₁ = ρ (p (srcPos s 1)) := by
    simpa [p, paddedWord_apply_srcPos, wordP_dp] using h1
  have hP2 : x c₂ = ρ (p (srcPos s 2)) := by
    simpa [p, paddedWord_apply_srcPos, wordP_dp] using h2
  have hP3 : x c₃ = ρ (p (srcPos s 3)) := by
    simpa [p, paddedWord_apply_srcPos, wordP_dp] using h3
  have hPQbase : ∀ v : Fin (wordLen 2), v ≠ 0 → v ≠ 1 → wordP_dp v = wordQ_dp v := by
    intro v hv0 hv1
    fin_cases v
    · exact (hv0 rfl).elim
    · exact (hv1 rfl).elim
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  have hPRbase : ∀ v : Fin (wordLen 2), v ≠ 2 → v ≠ 3 → wordP_dp v = wordR_dp v := by
    intro v hv2 hv3
    fin_cases v
    · decide
    · decide
    · exact (hv2 rfl).elim
    · exact (hv3 rfl).elim
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  have hRSbase : ∀ v : Fin (wordLen 2), v ≠ 0 → v ≠ 1 → wordR_dp v = wordS_dp v := by
    intro v hv0 hv1
    fin_cases v
    · exact (hv0 rfl).elim
    · exact (hv1 rfl).elim
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  have hPQρ := color_padded_swap s ρ wordP_dp wordQ_dp 0 1 (by
    simp [wordP_dp, wordQ_dp]) (by simp [wordP_dp, wordQ_dp]) hPQbase
  have hPRρ := color_padded_swap s ρ wordP_dp wordR_dp 2 3 (by
    simp [wordP_dp, wordR_dp]) (by simp [wordP_dp, wordR_dp]) hPRbase
  have hRSρ := color_padded_swap s ρ wordR_dp wordS_dp 0 1 (by
    simp [wordR_dp, wordS_dp]) (by simp [wordR_dp, wordS_dp]) hRSbase
  obtain ⟨π, htransport⟩ := transport_padded_trade s h c₀ c₁ c₂ c₃ x hx τ
    hτ0 hτ1 hτ2 hτ3 ρ p q r ss a b d e hP0 hP1 hP2 hP3 hC1 hC2 hC3 hC4
    hPQρ hPRρ hRSρ
  have hC1' :
      ({p, a, b} : Finset (LongCodePoint 3 (wordLen (s + 2)))).image
          (transportWord π ρ) ∈ triangleSet (s + 2) :=
    mem_triangleSet.mpr (isTriangleSet_transport π ρ _ hC1)
  have hC2' :
      ({d, ss, e} : Finset (LongCodePoint 3 (wordLen (s + 2)))).image
          (transportWord π ρ) ∈ triangleSet (s + 2) :=
    mem_triangleSet.mpr (isTriangleSet_transport π ρ _ hC2)
  have hC3' :
      ({r, a, e} : Finset (LongCodePoint 3 (wordLen (s + 2)))).image
          (transportWord π ρ) ∈ triangleSet (s + 2) :=
    mem_triangleSet.mpr (isTriangleSet_transport π ρ _ hC3)
  have hC4' :
      ({d, q, b} : Finset (LongCodePoint 3 (wordLen (s + 2)))).image
          (transportWord π ρ) ∈ triangleSet (s + 2) :=
    mem_triangleSet.mpr (isTriangleSet_transport π ρ _ hC4)
  rw [hh _ hC1', hh _ hC2', hh _ hC3', hh _ hC4'] at htransport
  simpa using htransport

lemma swapCoords_comm {N : ℕ} (i j : Fin N) (x : LongCodePoint 3 N) :
    swapCoords i j x = swapCoords j i x := by
  funext t
  change x (Equiv.swap i j t) = x (Equiv.swap j i t)
  rw [Equiv.swap_comm]



/-- **Padding lemma.** For `n ≥ 2`, every `h ∈ ker B` has vanishing disjoint exchange-square
second derivative at every pair of disjoint *genuine* transpositions of a multislice point. The
`n = 2` gadgets above extend to every `n ≥ 2` by appending a common filler word (split evenly
between successor colors on the two auxiliary slots) and transporting by coordinate/color
permutation. -/
theorem padded_tradeIdentity (n : ℕ) (hn : 2 ≤ n)
    (h : LongCodePoint 3 (wordLen n) → ℝ) (hh : kerB n h)
    (i j k l : Fin (wordLen n)) (hij : i ≠ j) (hkl : k ≠ l)
    (hdisj : ({i, j} : Finset (Fin (wordLen n))) ∩ {k, l} = ∅)
    (x : LongCodePoint 3 (wordLen n)) (hx : x ∈ multislice n)
    (hxij : x i ≠ x j) (hxkl : x k ≠ x l) :
    disjointSecondDeriv h i j k l x = 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases color_pair_cases (x i) (x j) (x k) (x l) hxij hxkl with
    hcase | hcase | hcase | hcase | hcase | hcase
  · obtain ⟨τ, hτ0, hτ1, hτ2, hτ3⟩ := exists_gadgetPerm s i j k l hij hkl hdisj
    obtain ⟨ρ, hρ0, hρ1, _⟩ := exists_colorPerm (x i) (x j) hxij
    have h2 : x k = ρ 0 := by
      calc
        x k = x i := hcase.1.symm
        _ = ρ 0 := hρ0.symm
    have h3 : x l = ρ 1 := by
      calc
        x l = x j := hcase.2.symm
        _ = ρ 1 := hρ1.symm
    exact same_gadget_transport s h hh i j k l x hx τ hτ0 hτ1 hτ2 hτ3 ρ
      hρ0.symm hρ1.symm h2 h3
  · have hdisj' : ({i, j} : Finset (Fin (wordLen (s + 2)))) ∩ {l, k} = ∅ := by
      simpa [Finset.pair_comm] using hdisj
    obtain ⟨τ, hτ0, hτ1, hτ2, hτ3⟩ :=
      exists_gadgetPerm s i j l k hij hkl.symm hdisj'
    obtain ⟨ρ, hρ0, hρ1, _⟩ := exists_colorPerm (x i) (x j) hxij
    have h2 : x l = ρ 0 := by
      calc
        x l = x i := hcase.1.symm
        _ = ρ 0 := hρ0.symm
    have h3 : x k = ρ 1 := by
      calc
        x k = x j := hcase.2.symm
        _ = ρ 1 := hρ1.symm
    have hout := same_gadget_transport s h hh i j l k x hx τ hτ0 hτ1 hτ2 hτ3 ρ
      hρ0.symm hρ1.symm h2 h3
    have hswap : ∀ z : LongCodePoint 3 (wordLen (s + 2)),
        swapCoords l k z = swapCoords k l z := fun z => swapCoords_comm l k z
    simp only [disjointSecondDeriv] at hout
    rw [hswap] at hout
    simpa [disjointSecondDeriv] using hout
  · obtain ⟨τ, hτ0, hτ1, hτ2, hτ3⟩ := exists_gadgetPerm s i j k l hij hkl hdisj
    obtain ⟨ρ, hρ0, hρ1, hρ2⟩ := exists_colorPerm (x i) (x j) hxij
    have hli : x l ≠ x i := by
      intro hli
      apply hxkl
      exact hcase.1.symm.trans hli.symm
    have hlj : x l ≠ x j := Ne.symm hcase.2
    have hthird : thirdColor (x i) (x j) = x l :=
      (thirdColor_eq_iff (x i) (x j) (x l) hxij).2 ⟨hli, hlj⟩
    have h2 : x k = ρ 0 := by
      calc
        x k = x i := hcase.1.symm
        _ = ρ 0 := hρ0.symm
    have h3 : x l = ρ 2 := hρ2.trans hthird |>.symm
    exact diff_gadget_transport s h hh i j k l x hx τ hτ0 hτ1 hτ2 hτ3 ρ
      hρ0.symm hρ1.symm h2 h3
  · have hdisj' : ({i, j} : Finset (Fin (wordLen (s + 2)))) ∩ {l, k} = ∅ := by
      simpa [Finset.pair_comm] using hdisj
    obtain ⟨τ, hτ0, hτ1, hτ2, hτ3⟩ :=
      exists_gadgetPerm s i j l k hij hkl.symm hdisj'
    obtain ⟨ρ, hρ0, hρ1, hρ2⟩ := exists_colorPerm (x i) (x j) hxij
    have hki : x k ≠ x i := by
      intro hki
      apply hxkl
      exact hki.trans hcase.1
    have hkj : x k ≠ x j := Ne.symm hcase.2
    have hthird : thirdColor (x i) (x j) = x k :=
      (thirdColor_eq_iff (x i) (x j) (x k) hxij).2 ⟨hki, hkj⟩
    have h2 : x l = ρ 0 := by
      calc
        x l = x i := hcase.1.symm
        _ = ρ 0 := hρ0.symm
    have h3 : x k = ρ 2 := hρ2.trans hthird |>.symm
    have hout := diff_gadget_transport s h hh i j l k x hx τ hτ0 hτ1 hτ2 hτ3 ρ
      hρ0.symm hρ1.symm h2 h3
    have hswap : ∀ z : LongCodePoint 3 (wordLen (s + 2)),
        swapCoords l k z = swapCoords k l z := fun z => swapCoords_comm l k z
    simp only [disjointSecondDeriv] at hout
    rw [hswap] at hout
    simpa [disjointSecondDeriv] using hout
  · have hdisj' : ({j, i} : Finset (Fin (wordLen (s + 2)))) ∩ {k, l} = ∅ := by
      simpa [Finset.pair_comm] using hdisj
    obtain ⟨τ, hτ0, hτ1, hτ2, hτ3⟩ :=
      exists_gadgetPerm s j i k l hij.symm hkl hdisj'
    obtain ⟨ρ, hρ0, hρ1, hρ2⟩ := exists_colorPerm (x j) (x i) hxij.symm
    have hlj : x l ≠ x j := by
      intro hlj
      apply hxkl
      exact hcase.1.symm.trans hlj.symm
    have hli : x l ≠ x i := Ne.symm hcase.2
    have hthird : thirdColor (x j) (x i) = x l :=
      (thirdColor_eq_iff (x j) (x i) (x l) hxij.symm).2 ⟨hlj, hli⟩
    have h2 : x k = ρ 0 := by
      calc
        x k = x j := hcase.1.symm
        _ = ρ 0 := hρ0.symm
    have h3 : x l = ρ 2 := hρ2.trans hthird |>.symm
    have hout := diff_gadget_transport s h hh j i k l x hx τ hτ0 hτ1 hτ2 hτ3 ρ
      hρ0.symm hρ1.symm h2 h3
    have hswap : ∀ z : LongCodePoint 3 (wordLen (s + 2)),
        swapCoords j i z = swapCoords i j z := fun z => swapCoords_comm j i z
    simp only [disjointSecondDeriv] at hout
    simp only [hswap] at hout
    simpa [disjointSecondDeriv] using hout
  · have hdisj' : ({j, i} : Finset (Fin (wordLen (s + 2)))) ∩ {l, k} = ∅ := by
      simpa [Finset.pair_comm] using hdisj
    obtain ⟨τ, hτ0, hτ1, hτ2, hτ3⟩ :=
      exists_gadgetPerm s j i l k hij.symm hkl.symm hdisj'
    obtain ⟨ρ, hρ0, hρ1, hρ2⟩ := exists_colorPerm (x j) (x i) hxij.symm
    have hkj : x k ≠ x j := by
      intro hkj
      apply hxkl
      exact hkj.trans hcase.1
    have hki : x k ≠ x i := Ne.symm hcase.2
    have hthird : thirdColor (x j) (x i) = x k :=
      (thirdColor_eq_iff (x j) (x i) (x k) hxij.symm).2 ⟨hkj, hki⟩
    have h2 : x l = ρ 0 := by
      calc
        x l = x j := hcase.1.symm
        _ = ρ 0 := hρ0.symm
    have h3 : x k = ρ 2 := hρ2.trans hthird |>.symm
    have hout := diff_gadget_transport s h hh j i l k x hx τ hτ0 hτ1 hτ2 hτ3 ρ
      hρ0.symm hρ1.symm h2 h3
    have hswaplk : ∀ z : LongCodePoint 3 (wordLen (s + 2)),
        swapCoords l k z = swapCoords k l z := fun z => swapCoords_comm l k z
    have hswapji : ∀ z : LongCodePoint 3 (wordLen (s + 2)),
        swapCoords j i z = swapCoords i j z := fun z => swapCoords_comm j i z
    simp only [disjointSecondDeriv] at hout
    simp only [hswaplk, hswapji] at hout
    simpa [disjointSecondDeriv] using hout

/-! ## Discrete-calculus lemma -/

/-- The signed first exchange difference used in the discrete-calculus proof. -/
def firstDifference {N : ℕ} (h : LongCodePoint 3 N → ℝ)
    (i j : Fin N) (x : LongCodePoint 3 N) : ℝ :=
  h x - h (swapCoords i j x)

lemma swapCoords_self_of_eq {N : ℕ} (i j : Fin N)
    (x : LongCodePoint 3 N) (hij : x i = x j) : swapCoords i j x = x := by
  funext k
  by_cases hki : k = i
  · subst k
    simp [hij]
  · by_cases hkj : k = j
    · subst k
      simp [hij]
    · simp [swapCoords, Equiv.swap_apply_of_ne_of_ne hki hkj]

lemma mem_multislice_perm {n : ℕ}
    {x : LongCodePoint 3 (wordLen n)} (hx : x ∈ multislice n)
    (π : Equiv.Perm (Fin (wordLen n))) :
    (fun q => x (π q)) ∈ multislice n := by
  rw [mem_multislice]
  intro c
  have htr := symbolCount_transport π.symm (Equiv.refl _) x c
  have heq : transportWord π.symm (Equiv.refl _) x = (fun q => x (π q)) := by
    funext q
    rfl
  rw [heq] at htr
  rw [htr]
  exact (mem_multislice.mp hx) c

lemma firstDifference_swap_of_deriv_zero {n : ℕ}
    (h : LongCodePoint 3 (wordLen n) → ℝ)
    (i j k l : Fin (wordLen n))
    {x : LongCodePoint 3 (wordLen n)}
    (hzero : x k ≠ x l → disjointSecondDeriv h i j k l x = 0) :
    firstDifference h i j x =
      firstDifference h i j (swapCoords k l x) := by
  by_cases hkl : x k = x l
  · rw [swapCoords_self_of_eq k l x hkl]
  · have hEq := hzero hkl
    dsimp [firstDifference, disjointSecondDeriv] at hEq ⊢
    linarith

lemma ofSubtype_swap_eq_swap {N : ℕ} (T : Finset (Fin N))
    (a b : {q : Fin N // q ∉ T}) (hab : a ≠ b) :
    Equiv.Perm.ofSubtype (Equiv.swap a b) = Equiv.swap (a : Fin N) b := by
  ext q
  by_cases hq : q ∉ T
  · rw [Equiv.Perm.ofSubtype_apply_of_mem (Equiv.swap a b) hq]
    simp only [Equiv.swap_apply_def]
    by_cases hqa : q = (a : Fin N)
    · subst q
      simp
    · by_cases hqb : q = (b : Fin N)
      · subst q
        have hba : b ≠ a := Ne.symm hab
        simp [hba, hqa]
      · have hqa' : (⟨q, hq⟩ : {q : Fin N // q ∉ T}) ≠ a := by
          intro h
          exact hqa (congrArg Subtype.val h)
        have hqb' : (⟨q, hq⟩ : {q : Fin N // q ∉ T}) ≠ b := by
          intro h
          exact hqb (congrArg Subtype.val h)
        simp [hqa, hqb, hqa', hqb']
  · rw [Equiv.Perm.ofSubtype_apply_of_not_mem (Equiv.swap a b) hq]
    simp only [Equiv.swap_apply_def]
    by_cases hqa : q = (a : Fin N)
    · have hq' : q ∉ T := by simpa [hqa] using a.property
      exact (hq hq').elim
    · by_cases hqb : q = (b : Fin N)
      · have hq' : q ∉ T := by simpa [hqb] using b.property
        exact (hq hq').elim
      · simp [hqa, hqb]

lemma firstDifference_ofSubtype_perm {n : ℕ}
    (h : LongCodePoint 3 (wordLen n) → ℝ)
    (i j : Fin (wordLen n))
    (hzero : ∀ k l : Fin (wordLen n), k ≠ l →
        ({i, j} : Finset (Fin (wordLen n))) ∩ {k, l} = ∅ →
        ∀ x ∈ multislice n, x i ≠ x j → x k ≠ x l →
          disjointSecondDeriv h i j k l x = 0)
    (σ : Equiv.Perm {q : Fin (wordLen n) // q ∉ ({i, j} : Finset _)})
    {x : LongCodePoint 3 (wordLen n)} (hx : x ∈ multislice n)
    (hijx : x i ≠ x j) :
    firstDifference h i j x =
      firstDifference h i j
        (fun q => x ((Equiv.Perm.ofSubtype σ) q)) := by
  let T : Finset (Fin (wordLen n)) := {i, j}
  let motive : Equiv.Perm {q : Fin (wordLen n) // q ∉ T} → Prop := fun τ =>
    firstDifference h i j x =
      firstDifference h i j
        (fun q => x ((Equiv.Perm.ofSubtype τ) q))
  have hmain : motive σ := by
    induction σ using Equiv.Perm.swap_induction_on' with
    | one =>
        simp [motive]
    | @mul_swap τ a b hab ih =>
        have hdisj : T ∩ ({(a : Fin (wordLen n)), (b : Fin (wordLen n))} :
            Finset (Fin (wordLen n))) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro q hq
          rcases Finset.mem_inter.mp hq with ⟨hqT, hqab⟩
          rcases Finset.mem_insert.mp hqab with hqa | hqb
          · exact a.property (hqa ▸ hqT)
          · exact b.property ((Finset.mem_singleton.mp hqb) ▸ hqT)
        have hstep : firstDifference h i j
              (fun q => x ((Equiv.Perm.ofSubtype τ) q)) =
            firstDifference h i j
              (swapCoords (a : Fin (wordLen n)) (b : Fin (wordLen n))
                (fun q => x ((Equiv.Perm.ofSubtype τ) q))) := by
          have hτi : (Equiv.Perm.ofSubtype τ) i = i := by
            apply Equiv.Perm.ofSubtype_apply_of_not_mem
            simp
          have hτj : (Equiv.Perm.ofSubtype τ) j = j := by
            apply Equiv.Perm.ofSubtype_apply_of_not_mem
            simp
          have hbase : (fun q => x ((Equiv.Perm.ofSubtype τ) q)) i ≠
              (fun q => x ((Equiv.Perm.ofSubtype τ) q)) j := by
            simpa [hτi, hτj] using hijx
          apply firstDifference_swap_of_deriv_zero h i j (a : Fin (wordLen n))
            (b : Fin (wordLen n))
          intro habval
          exact hzero _ _ (by exact Subtype.coe_ne_coe.mpr hab)
            hdisj _ (mem_multislice_perm hx (Equiv.Perm.ofSubtype τ)) hbase habval
        have hfun : (fun q => x ((Equiv.Perm.ofSubtype (τ * Equiv.swap a b)) q)) =
            swapCoords (a : Fin (wordLen n)) (b : Fin (wordLen n))
              (fun q => x ((Equiv.Perm.ofSubtype τ) q)) := by
          funext q
          rw [map_mul, Equiv.Perm.mul_apply, ofSubtype_swap_eq_swap T a b hab]
          rfl
        change firstDifference h i j x =
          firstDifference h i j
            (fun q => x ((Equiv.Perm.ofSubtype (τ * Equiv.swap a b)) q))
        rw [hfun]
        exact ih.trans hstep
  exact hmain

/-- Finite-fiber invariance: if the second derivatives of `h` along `(i,j)` and every swap
disjoint from `{i, j}` vanish on `V_n`, then on `V_n` the signed difference
`h x - h (x^{ij})` depends only on the two colors `x i` and `x j`. -/
lemma firstDifference_fiber_invariant {n : ℕ} (hn : 1 ≤ n)
    (h : LongCodePoint 3 (wordLen n) → ℝ)
    (i j : Fin (wordLen n)) (hij : i ≠ j)
    (hzero : ∀ k l : Fin (wordLen n), k ≠ l →
        ({i, j} : Finset (Fin (wordLen n))) ∩ {k, l} = ∅ →
        ∀ x ∈ multislice n, x i ≠ x j → x k ≠ x l →
          disjointSecondDeriv h i j k l x = 0)
    {x y : LongCodePoint 3 (wordLen n)} (hx : x ∈ multislice n)
    (hy : y ∈ multislice n) (hxi : x i = y i) (hxj : x j = y j) :
    firstDifference h i j x = firstDifference h i j y := by
  let T : Finset (Fin (wordLen n)) := {i, j}
  have hT : ∀ a ∈ T, x a = y a := by
    intro a ha
    rcases (by simpa [T] using ha : a = i ∨ a = j) with rfl | rfl
    · exact hxi
    · exact hxj
  by_cases hsame : x i = x j
  · have hysame : y i = y j := by
      calc
        y i = x i := hxi.symm
        _ = x j := hsame
        _ = y j := hxj
    have hxswap : swapCoords i j x = x := swapCoords_self_of_eq i j x hsame
    have hyswap : swapCoords i j y = y := swapCoords_self_of_eq i j y hysame
    simp [firstDifference, hxswap, hyswap]
  · have hzero_ij : ∀ k l : Fin (wordLen n), k ≠ l →
        ({i, j} : Finset (Fin (wordLen n))) ∩ {k, l} = ∅ →
        ∀ z ∈ multislice n, z i ≠ z j → z k ≠ z l →
          disjointSecondDeriv h i j k l z = 0 := by
      intro k l hkl hdisj
      exact hzero k l hkl hdisj
    have hN : 0 < wordLen n := by
      simp [wordLen]
      omega
    let : NeZero (wordLen n) := ⟨Nat.ne_of_gt hN⟩
    obtain ⟨π, hπT, hπ⟩ := fixed_coordinate_transport T (Equiv.refl _)
      y x hT (fun _ => 2 * n) (fun c => mem_multislice.mp hy c) (fun c => mem_multislice.mp hx c)
    have hπfix : ∀ a, a ∈ T → π a = a := hπT
    let p : Fin (wordLen n) → Prop := fun a => a ∉ T
    have hfix : ∀ a, ¬ p a → π a = a := by
      intro a ha
      exact hπfix a (by simpa [p] using ha)
    let σ : Equiv.Perm {a : Fin (wordLen n) // p a} :=
      (Equiv.Perm.subtypeEquivSubtypePerm p).symm ⟨π, hfix⟩
    have hσπ : Equiv.Perm.ofSubtype σ = π := by
      have hh := (Equiv.Perm.subtypeEquivSubtypePerm p).apply_symm_apply ⟨π, hfix⟩
      exact congrArg Subtype.val hh
    have hact : (fun q => x ((Equiv.Perm.ofSubtype σ) q)) = y := by
      funext q
      rw [hσπ]
      exact hπ q
    rw [← hact]
    exact firstDifference_ofSubtype_perm h i j hzero_ij σ hx hsame

/-- Every signed exchange difference `h x - h (x^{ij})` on `V_n` is a function `d i j (x i) (x j)`
of the ordered coordinate pair and the two exchanged colors, provided all disjoint second
derivatives of `h` vanish. The values of `d` on unrealized fibers are set to zero only to make it
total; the evaluation law is asserted only on `multislice n`. -/
lemma exists_firstDifference_colorKernel {n : ℕ} (hn : 1 ≤ n)
    (h : LongCodePoint 3 (wordLen n) → ℝ)
    (hzero : ∀ i j k l : Fin (wordLen n), i ≠ j → k ≠ l →
        ({i, j} : Finset (Fin (wordLen n))) ∩ {k, l} = ∅ →
        ∀ x ∈ multislice n, x i ≠ x j → x k ≠ x l →
          disjointSecondDeriv h i j k l x = 0) :
    ∃ d : Fin (wordLen n) → Fin (wordLen n) → ZMod 3 → ZMod 3 → ℝ,
      ∀ i j (x : LongCodePoint 3 (wordLen n)), x ∈ multislice n →
        firstDifference h i j x = d i j (x i) (x j) := by
  classical
  let d : Fin (wordLen n) → Fin (wordLen n) → ZMod 3 → ZMod 3 → ℝ := fun i j a b =>
    if hij : i = j then 0 else
      if hpair : ∃ z : LongCodePoint 3 (wordLen n),
          z ∈ multislice n ∧ z i = a ∧ z j = b then
        firstDifference h i j (Classical.choose hpair)
      else 0
  refine ⟨d, ?_⟩
  intro i j x hx
  by_cases hij : i = j
  · subst j
    have hs : swapCoords i i x = x := swapCoords_self_of_eq i i x rfl
    have hdx : firstDifference h i i x = 0 := by
      simp [firstDifference, hs]
    simpa [d] using hdx
  · have hpair : ∃ z : LongCodePoint 3 (wordLen n),
        z ∈ multislice n ∧ z i = x i ∧ z j = x j :=
      ⟨x, hx, rfl, rfl⟩
    have hchoose := Classical.choose_spec hpair
    have hzero_ij : ∀ k l : Fin (wordLen n), k ≠ l →
        ({i, j} : Finset (Fin (wordLen n))) ∩ {k, l} = ∅ →
        ∀ z ∈ multislice n, z i ≠ z j → z k ≠ z l →
          disjointSecondDeriv h i j k l z = 0 := by
      intro k l hkl hdisj
      exact hzero i j k l hij hkl hdisj
    have hfiber := firstDifference_fiber_invariant hn h i j hij hzero_ij
      hchoose.1 hx hchoose.2.1 hchoose.2.2
    have hd : d i j (x i) (x j) = firstDifference h i j (Classical.choose hpair) := by
      simp only [d, dite_eq_right hij]
      rw [dite_eq_left hpair]
    rw [hd]
    exact hfiber.symm

/-- The signed three-swap loop used to integrate the coefficient kernel. -/
lemma firstDifference_colorKernel_three_cycle {n : ℕ}
    (h : LongCodePoint 3 (wordLen n) → ℝ)
    {d : Fin (wordLen n) → Fin (wordLen n) → ZMod 3 → ZMod 3 → ℝ}
    (hd : ∀ i j (x : LongCodePoint 3 (wordLen n)), x ∈ multislice n →
      firstDifference h i j x = d i j (x i) (x j))
    (i j k : Fin (wordLen n))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {x : LongCodePoint 3 (wordLen n)} (hx : x ∈ multislice n)
    (_hxij : x i ≠ x j) (_hxik : x i ≠ x k) (_hxjk : x j ≠ x k) :
    d i j (x i) (x j) + d j k (x i) (x k) +
        d i j (x j) (x k) = d i k (x i) (x k) := by
  let x₁ := swapCoords i j x
  let x₂ := swapCoords j k x₁
  have hx₁ : x₁ ∈ multislice n := by
    change (fun q => x ((Equiv.swap i j) q)) ∈ multislice n
    exact mem_multislice_perm hx (Equiv.swap i j)
  have hx₂ : x₂ ∈ multislice n := by
    change (fun q => x₁ ((Equiv.swap j k) q)) ∈ multislice n
    exact mem_multislice_perm hx₁ (Equiv.swap j k)
  have hki : k ≠ i := Ne.symm hik
  have hkj : k ≠ j := Ne.symm hjk
  have hx1j : x₁ j = x i := by
    simp [x₁]
  have hx1k : x₁ k = x k := by
    unfold x₁
    unfold swapCoords
    rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hx2i : x₂ i = x j := by
    have haux : swapCoords j k (swapCoords i j x) i =
        swapCoords i j x i := by
      unfold swapCoords
      rw [Equiv.swap_apply_of_ne_of_ne hij hik]
    calc
      x₂ i = swapCoords j k x₁ i := rfl
      _ = x₁ i := by simpa [x₁] using haux
      _ = x j := swapCoords_apply_left i j x
  have hx2j : x₂ j = x k := by
    have haux : swapCoords j k (swapCoords i j x) j =
        swapCoords i j x k := by
      unfold swapCoords
      rw [Equiv.swap_apply_left]
    calc
      x₂ j = swapCoords j k x₁ j := rfl
      _ = swapCoords i j x k := by
        dsimp [x₁]
        exact haux
      _ = x k := by
        unfold swapCoords
        rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hperm : Equiv.swap i j * Equiv.swap j k * Equiv.swap i j =
      Equiv.swap i k := by
    simpa [Equiv.swap_comm] using
      (Equiv.swap_mul_swap_mul_swap (x := k) (y := j) (z := i)
        hjk.symm hik.symm)
  have hpath : swapCoords i j x₂ = swapCoords i k x := by
    funext q
    simp only [x₂, x₁, swapCoords]
    change x ((Equiv.swap i j * Equiv.swap j k * Equiv.swap i j) q) =
      x ((Equiv.swap i k) q)
    rw [hperm]
  have hd1 := hd i j x hx
  have hd2 := hd j k x₁ hx₁
  have hd3 := hd i j x₂ hx₂
  have hd4 := hd i k x hx
  have hd2' : firstDifference h j k x₁ = d j k (x i) (x k) := by
    simpa [hx1j, hx1k] using hd2
  have hd3' : firstDifference h i j x₂ = d i j (x j) (x k) := by
    simpa [hx2i, hx2j] using hd3
  have htel : firstDifference h i j x +
      firstDifference h j k x₁ + firstDifference h i j x₂ =
      firstDifference h i k x := by
    change (h x - h x₁) + (h x₁ - h x₂) +
        (h x₂ - h (swapCoords i j x₂)) =
      h x - h (swapCoords i k x)
    rw [hpath]
    ring
  calc
    d i j (x i) (x j) + d j k (x i) (x k) +
        d i j (x j) (x k) =
        firstDifference h i j x + firstDifference h j k x₁ +
          firstDifference h i j x₂ := by
            rw [hd1, hd2', hd3']
    _ = firstDifference h i k x := htel
    _ = d i k (x i) (x k) := hd4

/-- The four-swap loop obtained by closing the three-swap path with its inverse. -/
lemma firstDifference_colorKernel_four_cycle {n : ℕ}
    (h : LongCodePoint 3 (wordLen n) → ℝ)
    {d : Fin (wordLen n) → Fin (wordLen n) → ZMod 3 → ZMod 3 → ℝ}
    (hd : ∀ i j (x : LongCodePoint 3 (wordLen n)), x ∈ multislice n →
      firstDifference h i j x = d i j (x i) (x j))
    (i j k : Fin (wordLen n))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {x : LongCodePoint 3 (wordLen n)} (hx : x ∈ multislice n)
    (hxij : x i ≠ x j) (hxik : x i ≠ x k) (hxjk : x j ≠ x k) :
    d i j (x i) (x j) + d j k (x i) (x k) +
        d i j (x j) (x k) + d i k (x k) (x i) = 0 := by
  have hthree := firstDifference_colorKernel_three_cycle h hd i j k hij hik hjk hx
    hxij hxik hxjk
  let y := swapCoords i k x
  have hy : y ∈ multislice n := by
    change (fun q => x ((Equiv.swap i k) q)) ∈ multislice n
    exact mem_multislice_perm hx (Equiv.swap i k)
  have hyi : y i = x k := by
    simp [y]
  have hyk : y k = x i := by
    simp [y]
  have hdy : firstDifference h i k y = d i k (x k) (x i) := by
    have h := hd i k y hy
    simpa [hyi, hyk] using h
  have hback : swapCoords i k y = x := by
    simpa [y] using swapCoords_swapCoords i k x
  have hneg : firstDifference h i k y = - firstDifference h i k x := by
    change h y - h (swapCoords i k y) =
      -(h x - h (swapCoords i k x))
    rw [hback]
    simp [y]
  have hanti : d i k (x i) (x k) + d i k (x k) (x i) = 0 := by
    calc
      d i k (x i) (x k) + d i k (x k) (x i) =
          firstDifference h i k x + firstDifference h i k y := by
            rw [hd i k x hx, hdy]
      _ = 0 := by rw [hneg]; ring
  calc
    d i j (x i) (x j) + d j k (x i) (x k) +
        d i j (x j) (x k) + d i k (x k) (x i) =
        d i k (x i) (x k) + d i k (x k) (x i) := by
          rw [hthree]
    _ = 0 := hanti

/-- Any three distinct colors can be placed at three prescribed distinct coordinates of a word
of `V_n`. -/
lemma exists_multislice_with_three_coordinate_colors {n : ℕ} (hn : 1 ≤ n)
    (i j k : Fin (wordLen n)) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b c : ZMod 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ x : LongCodePoint 3 (wordLen n), x ∈ multislice n ∧
      x i = a ∧ x j = b ∧ x k = c := by
  classical
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (multislice_card_pos n)
  have hcounta : (Finset.univ.filter fun q : Fin (wordLen n) => z q = a).card = 2 * n := by
    simpa [symbolCount] using (mem_multislice.mp hz a)
  have hcountb : (Finset.univ.filter fun q : Fin (wordLen n) => z q = b).card = 2 * n := by
    simpa [symbolCount] using (mem_multislice.mp hz b)
  have hcountc : (Finset.univ.filter fun q : Fin (wordLen n) => z q = c).card = 2 * n := by
    simpa [symbolCount] using (mem_multislice.mp hz c)
  have hposa : 0 < (Finset.univ.filter fun q : Fin (wordLen n) => z q = a).card := by
    rw [hcounta]
    omega
  have hposb : 0 < (Finset.univ.filter fun q : Fin (wordLen n) => z q = b).card := by
    rw [hcountb]
    omega
  have hposc : 0 < (Finset.univ.filter fun q : Fin (wordLen n) => z q = c).card := by
    rw [hcountc]
    omega
  obtain ⟨pa, hpa⟩ := Finset.card_pos.mp hposa
  obtain ⟨pb, hpb⟩ := Finset.card_pos.mp hposb
  obtain ⟨pc, hpc⟩ := Finset.card_pos.mp hposc
  have hpa_val : z pa = a := (Finset.mem_filter.mp hpa).2
  have hpb_val : z pb = b := (Finset.mem_filter.mp hpb).2
  have hpc_val : z pc = c := (Finset.mem_filter.mp hpc).2
  have hpab : pa ≠ pb := by
    intro heq
    apply hab
    rw [← hpa_val, heq, hpb_val]
  have hpac : pa ≠ pc := by
    intro heq
    apply hac
    rw [← hpa_val, heq, hpc_val]
  have hpbc : pb ≠ pc := by
    intro heq
    apply hbc
    rw [← hpb_val, heq, hpc_val]
  let f : Fin 3 → Fin (wordLen n) := ![pa, pb, pc]
  let g : Fin 3 → Fin (wordLen n) := ![i, j, k]
  have hf : Function.Injective f := by
    intro r s hrs
    fin_cases r <;> fin_cases s <;> simp_all [f]
  have hg : Function.Injective g := by
    intro r s hrs
    fin_cases r <;> fin_cases s <;> simp_all [g]
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  let w : LongCodePoint 3 (wordLen n) := fun q => z (π.symm q)
  have hw : w ∈ multislice n := by
    change (fun q => z (π.symm q)) ∈ multislice n
    exact mem_multislice_perm hz π.symm
  have hπa : π pa = i := by
    simpa [f, g] using hπ (0 : Fin 3)
  have hπb : π pb = j := by
    simpa [f, g] using hπ (1 : Fin 3)
  have hπc : π pc = k := by
    simpa [f, g] using hπ (2 : Fin 3)
  have hwi : w i = a := by
    dsimp [w]
    rw [← hπa, Equiv.symm_apply_apply]
    exact hpa_val
  have hwj : w j = b := by
    dsimp [w]
    rw [← hπb, Equiv.symm_apply_apply]
    exact hpb_val
  have hwk : w k = c := by
    dsimp [w]
    rw [← hπc, Equiv.symm_apply_apply]
    exact hpc_val
  exact ⟨w, hw, hwi, hwj, hwk⟩

/-- Reversing a distinguished swap reverses its signed first difference. -/
lemma firstDifference_colorKernel_reverse {n : ℕ}
    (h : LongCodePoint 3 (wordLen n) → ℝ)
    {d : Fin (wordLen n) → Fin (wordLen n) → ZMod 3 → ZMod 3 → ℝ}
    (hd : ∀ i j (x : LongCodePoint 3 (wordLen n)), x ∈ multislice n →
      firstDifference h i j x = d i j (x i) (x j))
    (i j : Fin (wordLen n)) {x : LongCodePoint 3 (wordLen n)}
    (hx : x ∈ multislice n) :
    d i j (x i) (x j) + d i j (x j) (x i) = 0 := by
  let y := swapCoords i j x
  have hy : y ∈ multislice n := by
    change (fun q => x ((Equiv.swap i j) q)) ∈ multislice n
    exact mem_multislice_perm hx (Equiv.swap i j)
  have hyi : y i = x j := by
    simp [y]
  have hyj : y j = x i := by
    simp [y]
  have hdy := hd i j y hy
  have hback : swapCoords i j y = x := by
    simpa [y] using swapCoords_swapCoords i j x
  have hneg : firstDifference h i j y = - firstDifference h i j x := by
    change h y - h (swapCoords i j y) =
      -(h x - h (swapCoords i j x))
    rw [hback]
    simp [y]
  calc
    d i j (x i) (x j) + d i j (x j) (x i) =
        firstDifference h i j x + firstDifference h i j y := by
          rw [hd i j x hx, hdy]
          simp [hyi, hyj]
    _ = 0 := by rw [hneg]; ring

/-- Reversing the order of the distinguished coordinates preserves the edge difference. -/
lemma firstDifference_colorKernel_coordinate_reverse {n : ℕ}
    (h : LongCodePoint 3 (wordLen n) → ℝ)
    {d : Fin (wordLen n) → Fin (wordLen n) → ZMod 3 → ZMod 3 → ℝ}
    (hd : ∀ i j (x : LongCodePoint 3 (wordLen n)), x ∈ multislice n →
      firstDifference h i j x = d i j (x i) (x j))
    (i j : Fin (wordLen n)) {x : LongCodePoint 3 (wordLen n)}
    (hx : x ∈ multislice n) :
    d i j (x i) (x j) = d j i (x j) (x i) := by
  calc
    d i j (x i) (x j) = firstDifference h i j x := (hd i j x hx).symm
    _ = firstDifference h j i x := by
      unfold firstDifference
      rw [swapCoords_comm]
    _ = d j i (x j) (x i) := hd j i x hx

/-- A six-swap loop compares the oriented three-color cycles of two coordinate pairs. -/
lemma firstDifference_colorKernel_color_cycle_eq {n : ℕ} (hn : 1 ≤ n)
    (h : LongCodePoint 3 (wordLen n) → ℝ)
    {d : Fin (wordLen n) → Fin (wordLen n) → ZMod 3 → ZMod 3 → ℝ}
    (hd : ∀ i j (x : LongCodePoint 3 (wordLen n)), x ∈ multislice n →
      firstDifference h i j x = d i j (x i) (x j))
    (i j k : Fin (wordLen n))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b c : ZMod 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    d i j a b + d i j b c + d i j c a =
      d j k a b + d j k b c + d j k c a := by
  obtain ⟨x, hx, hxi, hxj, hxk⟩ :=
    exists_multislice_with_three_coordinate_colors hn i j k hij hik hjk a b c
      hab hac hbc
  have haway : ∀ (p q r : Fin (wordLen n)) (z : LongCodePoint 3 (wordLen n)),
      r ≠ p → r ≠ q → swapCoords p q z r = z r := by
    intro p q r z hrp hrq
    unfold swapCoords
    rw [Equiv.swap_apply_of_ne_of_ne hrp hrq]
  have hreverse :
      ∀ (p q : Fin (wordLen n)) (z : LongCodePoint 3 (wordLen n)),
        z ∈ multislice n →
          d p q (z p) (z q) + d p q (z q) (z p) = 0 := by
    intro p q z hz
    let y := swapCoords p q z
    have hy : y ∈ multislice n := by
      change (fun r => z ((Equiv.swap p q) r)) ∈ multislice n
      exact mem_multislice_perm hz (Equiv.swap p q)
    have hyp : y p = z q := by
      simp [y]
    have hyq : y q = z p := by
      simp [y]
    have hdy := hd p q y hy
    have hback : swapCoords p q y = z := by
      simpa [y] using swapCoords_swapCoords p q z
    have hneg : firstDifference h p q y = - firstDifference h p q z := by
      change h y - h (swapCoords p q y) =
        -(h z - h (swapCoords p q z))
      rw [hback]
      simp [y]
    calc
      d p q (z p) (z q) + d p q (z q) (z p) =
          firstDifference h p q z + firstDifference h p q y := by
            rw [hd p q z hz, hdy]
            simp [hyp, hyq]
      _ = 0 := by rw [hneg]; ring
  let x₁ := swapCoords i j x
  let x₂ := swapCoords j k x₁
  let x₃ := swapCoords i j x₂
  let x₄ := swapCoords j k x₃
  let x₅ := swapCoords i j x₄
  have hx₁ : x₁ ∈ multislice n := by
    change (fun q => x ((Equiv.swap i j) q)) ∈ multislice n
    exact mem_multislice_perm hx (Equiv.swap i j)
  have hx₂ : x₂ ∈ multislice n := by
    change (fun q => x₁ ((Equiv.swap j k) q)) ∈ multislice n
    exact mem_multislice_perm hx₁ (Equiv.swap j k)
  have hx₃ : x₃ ∈ multislice n := by
    change (fun q => x₂ ((Equiv.swap i j) q)) ∈ multislice n
    exact mem_multislice_perm hx₂ (Equiv.swap i j)
  have hx₄ : x₄ ∈ multislice n := by
    change (fun q => x₃ ((Equiv.swap j k) q)) ∈ multislice n
    exact mem_multislice_perm hx₃ (Equiv.swap j k)
  have hx₅ : x₅ ∈ multislice n := by
    change (fun q => x₄ ((Equiv.swap i j) q)) ∈ multislice n
    exact mem_multislice_perm hx₄ (Equiv.swap i j)
  have hki : k ≠ i := Ne.symm hik
  have hkj : k ≠ j := Ne.symm hjk
  have hx1j : x₁ j = a := by
    simpa [x₁] using swapCoords_apply_right i j x |>.trans hxi
  have hx1k : x₁ k = c := by
    have h := haway i j k x hki hkj
    simpa [x₁, h] using hxk
  have hx2i : x₂ i = b := by
    have h := haway j k i x₁ hij hik
    calc
      x₂ i = x₁ i := by simpa [x₂] using h
      _ = x j := swapCoords_apply_left i j x
      _ = b := hxj
  have hx2j : x₂ j = c := by
    calc
      x₂ j = x₁ k := by simp [x₂]
      _ = c := hx1k
  have hx2k : x₂ k = a := by
    calc
      x₂ k = x₁ j := by simp [x₂]
      _ = a := hx1j
  have hx3i : x₃ i = c := by
    calc
      x₃ i = x₂ j := by simp [x₃]
      _ = c := hx2j
  have hx3j : x₃ j = b := by
    calc
      x₃ j = x₂ i := by simp [x₃]
      _ = b := hx2i
  have hx3k : x₃ k = a := by
    have h := haway i j k x₂ hki hkj
    calc
      x₃ k = x₂ k := by simpa [x₃] using h
      _ = a := hx2k
  have hx4i : x₄ i = c := by
    have h := haway j k i x₃ hij hik
    calc
      x₄ i = x₃ i := by simpa [x₄] using h
      _ = c := hx3i
  have hx4j : x₄ j = a := by
    calc
      x₄ j = x₃ k := by simp [x₄]
      _ = a := hx3k
  have hx4k : x₄ k = b := by
    calc
      x₄ k = x₃ j := by simp [x₄]
      _ = b := hx3j
  have hx5i : x₅ i = a := by
    calc
      x₅ i = x₄ j := by simp [x₅]
      _ = a := hx4j
  have hx5j : x₅ j = c := by
    calc
      x₅ j = x₄ i := by simp [x₅]
      _ = c := hx4i
  have hx5k : x₅ k = b := by
    have h := haway i j k x₄ hki hkj
    calc
      x₅ k = x₄ k := by simpa [x₅] using h
      _ = b := hx4k
  have hAB :
      Equiv.swap i j * Equiv.swap j k * Equiv.swap i j = Equiv.swap i k := by
    simpa [Equiv.swap_comm] using
      (Equiv.swap_mul_swap_mul_swap (x := k) (y := j) (z := i)
        hjk.symm hik.symm)
  have hBA :
      Equiv.swap j k * Equiv.swap i j * Equiv.swap j k = Equiv.swap i k := by
    simpa [Equiv.swap_comm] using
      (Equiv.swap_mul_swap_mul_swap (x := i) (y := j) (z := k)
        hij hik)
  have hperm :
      Equiv.swap i j * Equiv.swap j k * Equiv.swap i j *
          Equiv.swap j k * Equiv.swap i j * Equiv.swap j k = 1 := by
    calc
      Equiv.swap i j * Equiv.swap j k * Equiv.swap i j *
          Equiv.swap j k * Equiv.swap i j * Equiv.swap j k =
          (Equiv.swap i j * Equiv.swap j k * Equiv.swap i j) *
            (Equiv.swap j k * Equiv.swap i j * Equiv.swap j k) := by
              simp only [mul_assoc]
      _ = Equiv.swap i k * Equiv.swap i k := by rw [hAB, hBA]
      _ = 1 := by simp
  have hpath : swapCoords j k x₅ = x := by
    funext q
    simp only [x₅, x₄, x₃, x₂, x₁, swapCoords]
    change x ((Equiv.swap i j * Equiv.swap j k * Equiv.swap i j *
      Equiv.swap j k * Equiv.swap i j * Equiv.swap j k) q) = x q
    rw [hperm]
    rfl
  have hd0 := hd i j x hx
  have hd1 := hd j k x₁ hx₁
  have hd2 := hd i j x₂ hx₂
  have hd3 := hd j k x₃ hx₃
  have hd4 := hd i j x₄ hx₄
  have hd5 := hd j k x₅ hx₅
  have h0 : firstDifference h i j x = d i j a b := by
    simpa [hxi, hxj] using hd0
  have h1 : firstDifference h j k x₁ = d j k a c := by
    simpa [hx1j, hx1k] using hd1
  have h2 : firstDifference h i j x₂ = d i j b c := by
    simpa [hx2i, hx2j] using hd2
  have h3 : firstDifference h j k x₃ = d j k b a := by
    simpa [hx3j, hx3k] using hd3
  have h4 : firstDifference h i j x₄ = d i j c a := by
    simpa [hx4i, hx4j] using hd4
  have h5 : firstDifference h j k x₅ = d j k c b := by
    simpa [hx5j, hx5k] using hd5
  have htel : firstDifference h i j x + firstDifference h j k x₁ +
      firstDifference h i j x₂ + firstDifference h j k x₃ +
      firstDifference h i j x₄ + firstDifference h j k x₅ = 0 := by
    change (h x - h x₁) + (h x₁ - h x₂) + (h x₂ - h x₃) +
        (h x₃ - h x₄) + (h x₄ - h x₅) +
        (h x₅ - h (swapCoords j k x₅)) = 0
    rw [hpath]
    ring
  have hr1 := hreverse j k x₁ hx₁
  have hr3 := hreverse j k x₃ hx₃
  have hr5 := hreverse j k x₅ hx₅
  have hr1' : d j k a c + d j k c a = 0 := by
    simpa [hx1j, hx1k] using hr1
  have hr3' : d j k b a + d j k a b = 0 := by
    simpa [hx3j, hx3k] using hr3
  have hr5' : d j k c b + d j k b c = 0 := by
    simpa [hx5j, hx5k] using hr5
  linarith [htel, h0, h1, h2, h3, h4, h5, hr1', hr3', hr5']

/-- Four distinct coordinates force every oriented color cycle to have zero curl. -/
lemma firstDifference_colorKernel_color_cycle_zero {n : ℕ} (hn : 1 ≤ n)
    (h : LongCodePoint 3 (wordLen n) → ℝ)
    {d : Fin (wordLen n) → Fin (wordLen n) → ZMod 3 → ZMod 3 → ℝ}
    (hd : ∀ i j (x : LongCodePoint 3 (wordLen n)), x ∈ multislice n →
      firstDifference h i j x = d i j (x i) (x j))
    (i j k l : Fin (wordLen n))
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (a b c : ZMod 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    d i j a b + d i j b c + d i j c a = 0 := by
  have hijk := firstDifference_colorKernel_color_cycle_eq hn h hd i j k hij hik hjk
    a b c hab hac hbc
  have hjkl := firstDifference_colorKernel_color_cycle_eq hn h hd j k l hjk hjl hkl
    a b c hab hac hbc
  have hikl := firstDifference_colorKernel_color_cycle_eq hn h hd i k l hik hil hkl
    a b c hab hac hbc
  have hikj := firstDifference_colorKernel_color_cycle_eq hn h hd i k j hik hij hjk.symm
    a b c hab hac hbc
  obtain ⟨zab, hzab, hzab_i, hzab_j, hzab_k⟩ :=
    exists_multislice_with_three_coordinate_colors hn i j k hij hik hjk c b a
      hbc.symm hac.symm hab.symm
  obtain ⟨zbc, hzbc, hzbc_i, hzbc_j, hzbc_k⟩ :=
    exists_multislice_with_three_coordinate_colors hn i j k hij hik hjk a c b
      hac hab hbc.symm
  obtain ⟨zca, hzca, hzca_i, hzca_j, hzca_k⟩ :=
    exists_multislice_with_three_coordinate_colors hn i j k hij hik hjk b a c
      hab.symm hbc hac
  have hkab : d k j a b = -d j k a b := by
    have hcoord := firstDifference_colorKernel_coordinate_reverse h hd k j (x := zab) hzab
    have hrev := firstDifference_colorKernel_reverse h hd j k (x := zab) hzab
    have hcoord' : d k j a b = d j k b a := by
      simpa [hzab_i, hzab_j, hzab_k] using hcoord
    have hrev' : d j k b a + d j k a b = 0 := by
      simpa [hzab_i, hzab_j, hzab_k] using hrev
    linarith
  have hkbc : d k j b c = -d j k b c := by
    have hcoord := firstDifference_colorKernel_coordinate_reverse h hd k j (x := zbc) hzbc
    have hrev := firstDifference_colorKernel_reverse h hd j k (x := zbc) hzbc
    have hcoord' : d k j b c = d j k c b := by
      simpa [hzbc_i, hzbc_j, hzbc_k] using hcoord
    have hrev' : d j k c b + d j k b c = 0 := by
      simpa [hzbc_i, hzbc_j, hzbc_k] using hrev
    linarith
  have hkca : d k j c a = -d j k c a := by
    have hcoord := firstDifference_colorKernel_coordinate_reverse h hd k j (x := zca) hzca
    have hrev := firstDifference_colorKernel_reverse h hd j k (x := zca) hzca
    have hcoord' : d k j c a = d j k a c := by
      simpa [hzca_i, hzca_j, hzca_k] using hcoord
    have hrev' : d j k a c + d j k c a = 0 := by
      simpa [hzca_i, hzca_j, hzca_k] using hrev
    linarith
  have hcycle_reverse :
      d k j a b + d k j b c + d k j c a =
        -(d j k a b + d j k b c + d j k c a) := by
    linarith [hkab, hkbc, hkca]
  linarith [hijk, hjkl, hikl, hikj, hcycle_reverse]

/-- Zero color curl integrates each ordered coordinate pair into a color potential. -/
lemma firstDifference_colorKernel_color_coboundary {n : ℕ} (hn : 1 ≤ n)
    (h : LongCodePoint 3 (wordLen n) → ℝ)
    {d : Fin (wordLen n) → Fin (wordLen n) → ZMod 3 → ZMod 3 → ℝ}
    (hd : ∀ i j (x : LongCodePoint 3 (wordLen n)), x ∈ multislice n →
      firstDifference h i j x = d i j (x i) (x j))
    (i j k l : Fin (wordLen n))
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∃ v : ZMod 3 → ℝ, ∀ a b, a ≠ b → d i j a b = v a - v b := by
  let v : ZMod 3 → ℝ := fun a => if a = 0 then 0 else d i j a 0
  have hreverse0 : ∀ {a : ZMod 3}, a ≠ 0 →
      d i j a 0 + d i j 0 a = 0 := by
    intro a ha
    let c := thirdColor a 0
    have hac : a ≠ c := by
      exact (thirdColor_ne_left a 0 ha).symm
    have h0c : (0 : ZMod 3) ≠ c := by
      exact (thirdColor_ne_right a 0 ha).symm
    obtain ⟨z, hz, hzi, hzj, _hzk⟩ :=
      exists_multislice_with_three_coordinate_colors hn i j k hij hik hjk a 0 c
        ha hac h0c
    have hrev := firstDifference_colorKernel_reverse h hd i j (x := z) hz
    simpa [hzi, hzj] using hrev
  refine ⟨v, ?_⟩
  intro a b hab
  by_cases ha0 : a = 0
  · subst a
    have hb0 : b ≠ 0 := by
      intro hb
      exact hab hb.symm
    have hrev := hreverse0 hb0
    simp [v, hb0]
    linarith [hrev]
  · by_cases hb0 : b = 0
    · simp [v, ha0, hb0]
    · have hcurl := firstDifference_colorKernel_color_cycle_zero hn h hd i j k l
        hij hik hil hjk hjl hkl a b 0 hab ha0 hb0
      have hra := hreverse0 ha0
      have hrb := hreverse0 hb0
      simp only [v, ite_eq_right ha0, ite_eq_right hb0]
      linarith

/-- The zero-color coefficients satisfy the coordinate cocycle. -/
lemma firstDifference_colorKernel_coordinate_cocycle {n : ℕ} (hn : 1 ≤ n)
    (h : LongCodePoint 3 (wordLen n) → ℝ)
    {d : Fin (wordLen n) → Fin (wordLen n) → ZMod 3 → ZMod 3 → ℝ}
    (hd : ∀ i j (x : LongCodePoint 3 (wordLen n)), x ∈ multislice n →
      firstDifference h i j x = d i j (x i) (x j))
    (i j k l : Fin (wordLen n))
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (a : ZMod 3) (ha : a ≠ 0) :
    d i k a 0 = d i j a 0 + d j k a 0 := by
  let b := thirdColor a 0
  have hba : b ≠ a := by
    simpa [b] using thirdColor_ne_left a 0 ha
  have hb0 : b ≠ 0 := by
    simpa [b] using thirdColor_ne_right a 0 ha
  obtain ⟨x, hx, hxi, hxj, hxk⟩ :=
    exists_multislice_with_three_coordinate_colors hn i j k hij hik hjk 0 b a
      hb0.symm ha.symm hba
  have hxij_color : x i ≠ x j := by
    simpa [hxi, hxj] using hb0.symm
  have hxik_color : x i ≠ x k := by
    simpa [hxi, hxk] using ha.symm
  have hxjk_color : x j ≠ x k := by
    simpa [hxj, hxk] using hba
  have hthree := firstDifference_colorKernel_three_cycle h hd i j k hij hik hjk
    (x := x) hx hxij_color hxik_color hxjk_color
  have hthree' :
      d i j 0 b + d j k 0 a + d i j b a = d i k 0 a := by
    simpa [hxi, hxj, hxk] using hthree
  obtain ⟨y, hy, hyi, hyj, hyk⟩ :=
    exists_multislice_with_three_coordinate_colors hn i j k hij hik hjk b 0 a
      hb0 hba ha.symm
  have hA := firstDifference_colorKernel_reverse h hd i j (x := x) hx
  have hA' : d i j 0 b + d i j b 0 = 0 := by
    simpa [hxi, hxj] using hA
  have hB := firstDifference_colorKernel_reverse h hd j k (x := y) hy
  have hB' : d j k 0 a + d j k a 0 = 0 := by
    simpa [hyj, hyk] using hB
  have hC := firstDifference_colorKernel_reverse h hd i k (x := x) hx
  have hC' : d i k 0 a + d i k a 0 = 0 := by
    simpa [hxi, hxk] using hC
  have hcurl := firstDifference_colorKernel_color_cycle_zero hn h hd i j k l
    hij hik hil hjk hjl hkl b a 0 hba hb0 ha
  linarith [hthree', hA', hB', hC', hcurl]

/-- The pairwise color potentials integrate into one potential per coordinate. -/
lemma firstDifference_colorKernel_coordinate_coboundary {n : ℕ} (hn : 1 ≤ n)
    (h : LongCodePoint 3 (wordLen n) → ℝ)
    {d : Fin (wordLen n) → Fin (wordLen n) → ZMod 3 → ZMod 3 → ℝ}
    (hd : ∀ i j (x : LongCodePoint 3 (wordLen n)), x ∈ multislice n →
      firstDifference h i j x = d i j (x i) (x j)) :
    ∃ u : Fin (wordLen n) → ZMod 3 → ℝ,
      ∀ i j, i ≠ j → ∀ a b, a ≠ b →
        d i j a b = u i a + u j b - u i b - u j a := by
  have hN2 : 2 < wordLen n := by
    simp [wordLen]
    omega
  have hN3 : 3 < wordLen n := by
    simp [wordLen]
    omega
  have haway : ∀ S : Finset (Fin (wordLen n)), S.card < wordLen n →
      ∃ q, q ∉ S := by
    intro S hS
    have hS' : S.card < Fintype.card (Fin (wordLen n)) := by
      simpa using hS
    have hne : S ≠ Finset.univ := (Finset.card_lt_iff_ne_univ S).mp hS'
    have hnot : ¬ (Finset.univ : Finset (Fin (wordLen n))) ⊆ S := by
      intro hsub
      exact hne (Finset.Subset.antisymm (Finset.subset_univ S) hsub)
    rcases (Finset.not_subset.mp hnot) with ⟨q, _hq, hqS⟩
    exact ⟨q, hqS⟩
  have hthird : ∀ i j : Fin (wordLen n), i ≠ j →
      ∃ k, k ≠ i ∧ k ≠ j := by
    intro i j hij
    let S : Finset (Fin (wordLen n)) := {i, j}
    have hScard : S.card ≤ 2 := by
      simpa [S] using (Finset.card_le_two (a := i) (b := j))
    obtain ⟨k, hk⟩ := haway S (lt_of_le_of_lt hScard hN2)
    have hk' : k ≠ i ∧ k ≠ j := by
      simpa [S] using hk
    exact ⟨k, hk'.1, hk'.2⟩
  have hfourth : ∀ i j k : Fin (wordLen n), i ≠ j → i ≠ k → j ≠ k →
      ∃ l, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
    intro i j k hij hik hjk
    let S : Finset (Fin (wordLen n)) := {i, j, k}
    have hScard : S.card ≤ 3 := by
      simpa [S] using (Finset.card_le_three (a := i) (b := j) (c := k))
    obtain ⟨l, hl⟩ := haway S (lt_of_le_of_lt hScard hN3)
    have hl' : l ≠ i ∧ l ≠ j ∧ l ≠ k := by
      simpa [S] using hl
    exact ⟨l, hl'.1, hl'.2.1, hl'.2.2⟩
  let r : Fin (wordLen n) := ⟨0, by simp [wordLen]; omega⟩
  let u : Fin (wordLen n) → ZMod 3 → ℝ := fun i a =>
    if i = r then 0 else if a = 0 then 0 else d i r a 0
  have hzero : ∀ i j : Fin (wordLen n), i ≠ j → ∀ a : ZMod 3, a ≠ 0 →
      d i j a 0 = u i a - u j a := by
    intro i j hij a ha
    by_cases hir : i = r
    · subst i
      obtain ⟨k, hkr, hkj⟩ := hthird r j hij
      let b := thirdColor a 0
      have hba : a ≠ b := by
        have hba' : b ≠ a := by
          simpa [b] using thirdColor_ne_left a 0 ha
        exact hba'.symm
      have hb0 : (0 : ZMod 3) ≠ b := by
        have hb0' : b ≠ 0 := by
          simpa [b] using thirdColor_ne_right a 0 ha
        exact hb0'.symm
      obtain ⟨x, hx, hxi, hxj, _hxk⟩ :=
        exists_multislice_with_three_coordinate_colors hn r j k hij hkr.symm hkj.symm
          a 0 b ha hba hb0
      have hrev := firstDifference_colorKernel_reverse h hd j r (x := x) hx
      have hrev' : d j r 0 a + d j r a 0 = 0 := by
        simpa [hxi, hxj] using hrev
      have hcoord := firstDifference_colorKernel_coordinate_reverse h hd r j (x := x) hx
      have hcoord' : d r j a 0 = d j r 0 a := by
        simpa [hxi, hxj] using hcoord
      simp [u, ha, Ne.symm hij]
      linarith [hrev', hcoord']
    · by_cases hjr : j = r
      · subst j
        simp [u, hir, ha]
      · obtain ⟨l, hli, hlj, hlr⟩ := hfourth i j r hij hir hjr
        have hc := firstDifference_colorKernel_coordinate_cocycle hn h hd i j r l
          hij hir hli.symm hjr hlj.symm hlr.symm a ha
        simp [u, hir, hjr, ha]
        linarith [hc]
  have hfull : ∀ i j : Fin (wordLen n), i ≠ j → ∀ a b : ZMod 3, a ≠ b →
      d i j a b = (u i a - u j a) - (u i b - u j b) := by
    intro i j hij a b hab
    obtain ⟨k, hki, hkj⟩ := hthird i j hij
    obtain ⟨l, hli, hlj, hlk⟩ := hfourth i j k hij hki.symm hkj.symm
    obtain ⟨v, hv⟩ := firstDifference_colorKernel_color_coboundary hn h hd i j k l
      hij hki.symm hli.symm hkj.symm hlj.symm hlk.symm
    by_cases ha0 : a = 0
    · subst a
      have hb0 : b ≠ 0 := by
        intro hb
        exact hab hb.symm
      have hvab := hv 0 b hab
      have hvba := hv b 0 hb0
      have hzb := hzero i j hij b hb0
      have hui0 : u i 0 = 0 := by simp [u]
      have huj0 : u j 0 = 0 := by simp [u]
      rw [hui0, huj0]
      linarith [hvab, hvba, hzb]
    · by_cases hb0 : b = 0
      · subst b
        have hva0 := hv a 0 hab
        have hv0a := hv 0 a hab.symm
        have hza := hzero i j hij a ha0
        have hui0 : u i 0 = 0 := by simp [u]
        have huj0 : u j 0 = 0 := by simp [u]
        rw [hui0, huj0]
        linarith [hva0, hv0a, hza]
      · have hvab := hv a b hab
        have hva0 := hv a 0 ha0
        have hvb0 := hv b 0 hb0
        have hza := hzero i j hij a ha0
        have hzb := hzero i j hij b hb0
        linarith [hvab, hva0, hvb0, hza, hzb]
  refine ⟨u, ?_⟩
  intro i j hij a b hab
  have h := hfull i j hij a b hab
  linarith [h]

/-- `h` has multislice degree at most `1`: `h = c + ∑_i u_i(x_i)` on `V_n`. -/
def MultisliceDegreeLeOne {n : ℕ} (h : LongCodePoint 3 (wordLen n) → ℝ) : Prop :=
  ∃ (c : ℝ) (u : Fin (wordLen n) → ZMod 3 → ℝ), ∀ x ∈ multislice n, h x = c + ∑ i, u i (x i)

/-- **Discrete-calculus lemma.** If every disjoint genuine exchange-square second derivative of
`h` vanishes on `V_n`, then `h` has multislice degree at most `1`. -/
theorem degree_le_one_of_disjointSecondDeriv_zero {n : ℕ} (hn : 1 ≤ n)
    (h : LongCodePoint 3 (wordLen n) → ℝ)
    (hzero : ∀ i j k l : Fin (wordLen n), i ≠ j → k ≠ l →
        ({i, j} : Finset (Fin (wordLen n))) ∩ {k, l} = ∅ →
        ∀ x ∈ multislice n, x i ≠ x j → x k ≠ x l →
          disjointSecondDeriv h i j k l x = 0) :
    MultisliceDegreeLeOne h := by
  classical
  obtain ⟨d, hd⟩ := exists_firstDifference_colorKernel hn h hzero
  obtain ⟨u, hu⟩ := firstDifference_colorKernel_coordinate_coboundary hn h hd
  let residual : LongCodePoint 3 (wordLen n) → ℝ := fun x =>
    h x - ∑ i, u i (x i)
  have hsum_swap : ∀ (i j : Fin (wordLen n))
      (x : LongCodePoint 3 (wordLen n)), i ≠ j →
      (∑ q, u q (x q)) - ∑ q, u q ((swapCoords i j x) q) =
        u i (x i) + u j (x j) - u i (x j) - u j (x i) := by
    intro i j x hij
    let S : Finset (Fin (wordLen n)) := (Finset.univ.erase i).erase j
    have hj : j ∈ (Finset.univ : Finset (Fin (wordLen n))).erase i := by
      simp [Ne.symm hij]
    have hcomp :
        (∑ q ∈ S, u q (x q)) =
          ∑ q ∈ S, u q ((swapCoords i j x) q) := by
      apply Finset.sum_congr rfl
      intro q hq
      have hq' : q ∈ (Finset.univ.erase i).erase j := by
        simpa [S] using hq
      rcases Finset.mem_erase.mp hq' with ⟨hqj, hqi_mem⟩
      rcases Finset.mem_erase.mp hqi_mem with ⟨hqi, _⟩
      unfold swapCoords
      rw [Equiv.swap_apply_of_ne_of_ne hqi hqj]
    have hsumx :
        (∑ q, u q (x q)) =
          u i (x i) + u j (x j) + ∑ q ∈ S, u q (x q) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      rw [← Finset.sum_erase_add _ _ hj]
      dsimp [S]
      ring
    have hsumy :
        (∑ q, u q ((swapCoords i j x) q)) =
          u i (x j) + u j (x i) +
            ∑ q ∈ S, u q ((swapCoords i j x) q) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      rw [← Finset.sum_erase_add _ _ hj]
      dsimp [S]
      rw [swapCoords_apply_left, swapCoords_apply_right]
      ring
    rw [hsumx, hsumy, hcomp]
    ring
  have hres_swap : ∀ (i j : Fin (wordLen n))
      (x : LongCodePoint 3 (wordLen n)), x ∈ multislice n →
      residual (swapCoords i j x) = residual x := by
    intro i j x hx
    by_cases hij : i = j
    · subst j
      rw [swapCoords_self_of_eq i i x rfl]
    · by_cases hsame : x i = x j
      · rw [swapCoords_self_of_eq i j x hsame]
      · have hdiff := hd i j x hx
        have hpotential := hu i j hij (x i) (x j) hsame
        have hsum := hsum_swap i j x hij
        have hsum' :
            (∑ q, u q (x q)) - ∑ q, u q ((swapCoords i j x) q) =
              d i j (x i) (x j) := by
          calc
            (∑ q, u q (x q)) - ∑ q, u q ((swapCoords i j x) q) =
                u i (x i) + u j (x j) - u i (x j) - u j (x i) := hsum
            _ = d i j (x i) (x j) := hpotential.symm
        have hdiff' : h x - h (swapCoords i j x) = d i j (x i) (x j) := by
          simpa [firstDifference] using hdiff
        change h (swapCoords i j x) - ∑ q, u q ((swapCoords i j x) q) =
          h x - ∑ q, u q (x q)
        linarith [hdiff', hsum']
  have hres_perm : ∀ (π : Equiv.Perm (Fin (wordLen n)))
      (x : LongCodePoint 3 (wordLen n)), x ∈ multislice n →
      residual (fun q => x (π q)) = residual x := by
    intro π x hx
    let motive : Equiv.Perm (Fin (wordLen n)) → Prop := fun τ =>
      residual (fun q => x (τ q)) = residual x
    have hmain : motive π := by
      induction π using Equiv.Perm.swap_induction_on' with
      | one =>
          simp [motive]
      | @mul_swap τ a b hab ih =>
          have hτ : (fun q => x (τ q)) ∈ multislice n :=
            mem_multislice_perm hx τ
          have hfun :
              (fun q => x ((τ * Equiv.swap a b) q)) =
                swapCoords a b (fun q => x (τ q)) := by
            funext q
            rw [Equiv.Perm.mul_apply]
            rfl
          change residual (fun q => x ((τ * Equiv.swap a b) q)) = residual x
          rw [hfun]
          exact (hres_swap a b (fun q => x (τ q)) hτ).trans ih
    exact hmain
  have hres_eq : ∀ {x y : LongCodePoint 3 (wordLen n)},
      x ∈ multislice n → y ∈ multislice n → residual x = residual y := by
    intro x y hx hy
    have hN : 0 < wordLen n := by
      simp [wordLen]
      omega
    let : NeZero (wordLen n) := ⟨Nat.ne_of_gt hN⟩
    obtain ⟨π, _hπT, hπ⟩ := fixed_coordinate_transport
      (∅ : Finset (Fin (wordLen n))) (Equiv.refl _) y x (by simp)
      (fun _ => 2 * n) (fun c => mem_multislice.mp hy c) (fun c => mem_multislice.mp hx c)
    have hword : (fun q => x (π q)) = y := by
      funext q
      exact hπ q
    have hperm := hres_perm π x hx
    rw [hword] at hperm
    exact hperm.symm
  let p0 : Fin (wordLen n) := ⟨0, by simp [wordLen]; omega⟩
  let p1 : Fin (wordLen n) := ⟨1, by simp [wordLen]; omega⟩
  let p2 : Fin (wordLen n) := ⟨2, by simp [wordLen]; omega⟩
  obtain ⟨x₀, hx₀, _hx₀p0, _hx₀p1, _hx₀p2⟩ :=
    exists_multislice_with_three_coordinate_colors hn p0 p1 p2
      (by simp [p0, p1]) (by simp [p0, p2]) (by simp [p1, p2])
      0 1 2 (by decide) (by decide) (by decide)
  let c : ℝ := residual x₀
  refine ⟨c, u, ?_⟩
  intro x hx
  have hconst := hres_eq hx hx₀
  change h x = residual x₀ + ∑ i, u i (x i)
  dsimp [residual] at hconst
  linarith [hconst]

/-! ## Kernel isolation and the exact theorem -/

/-- **Theorem 4.1** (kernel isolation): for `n ≥ 2`, `ker B = L₁`. -/
theorem kernel_isolation (n : ℕ) (hn : 2 ≤ n) (h : LongCodePoint 3 (wordLen n) → ℝ) :
    kerB n h ↔ ∃ g, g ∈ L1 n ∧ ∀ x ∈ multislice n, h x = g x := by
  classical
  constructor
  · intro hh
    have hderiv : ∀ i j k l : Fin (wordLen n), i ≠ j → k ≠ l →
        ({i, j} : Finset (Fin (wordLen n))) ∩ {k, l} = ∅ →
        ∀ x ∈ multislice n, x i ≠ x j → x k ≠ x l →
          disjointSecondDeriv h i j k l x = 0 := by
      intro i j k l hij hkl hdisj x hx hxij hxkl
      exact padded_tradeIdentity n hn h hh i j k l hij hkl hdisj x hx hxij hxkl
    obtain ⟨c, u, hrepr⟩ := degree_le_one_of_disjointSecondDeriv_zero (by omega) h hderiv
    let g : LongCodePoint 3 (wordLen n) → ℝ :=
      ∑ i : Fin (wordLen n), ∑ a : ZMod 3, u i a • coordIndicator i a
    have hg : g ∈ L1 n := by
      dsimp [g]
      apply Submodule.sum_mem
      intro i hi
      apply Submodule.sum_mem
      intro a ha
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, a), rfl⟩)
    have hcoord_eval : ∀ (i : Fin (wordLen n))
        (x : LongCodePoint 3 (wordLen n)),
        (∑ a : ZMod 3, u i a * coordIndicator i a x) =
          u i (x i) - (1 / 3 : ℝ) * ∑ a : ZMod 3, u i a := by
      intro i x
      unfold coordIndicator
      calc
        (∑ a : ZMod 3, u i a *
            ((if x i = a then (1 : ℝ) else 0) - 1 / 3)) =
            ∑ a : ZMod 3,
              (u i a * (if x i = a then (1 : ℝ) else 0) -
                u i a * (1 / 3 : ℝ)) := by
          apply Finset.sum_congr rfl
          intro a ha
          ring
        _ = (∑ a : ZMod 3, u i a * (if x i = a then (1 : ℝ) else 0)) -
              ∑ a : ZMod 3, u i a * (1 / 3 : ℝ) := by
          rw [Finset.sum_sub_distrib]
        _ = u i (x i) - (1 / 3 : ℝ) * ∑ a : ZMod 3, u i a := by
          have hbool :
              (∑ a : ZMod 3, u i a * (if x i = a then (1 : ℝ) else 0)) =
                u i (x i) := by
            calc
              (∑ a : ZMod 3, u i a * (if x i = a then (1 : ℝ) else 0)) =
                  ∑ a : ZMod 3, (if x i = a then (1 : ℝ) else 0) * u i a := by
                    apply Finset.sum_congr rfl
                    intro a ha
                    ring
              _ = u i (x i) := by
                rw [Finset.sum_boole_mul]
                simp
          rw [hbool, ← Finset.sum_mul]
          ring
    have hgeval : ∀ x : LongCodePoint 3 (wordLen n),
        g x = ∑ i, u i (x i) -
          (1 / 3 : ℝ) * ∑ i, ∑ a : ZMod 3, u i a := by
      intro x
      dsimp [g]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc
        (∑ i, ∑ a : ZMod 3, u i a * coordIndicator i a x) =
            ∑ i, (u i (x i) - (1 / 3 : ℝ) * ∑ a : ZMod 3, u i a) := by
              apply Finset.sum_congr rfl
              intro i hi
              exact hcoord_eval i x
        _ = ∑ i, u i (x i) -
              (1 / 3 : ℝ) * ∑ i, ∑ a : ZMod 3, u i a := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have htri_pos : 0 < (triangleSet n).card := triangle_card_pos (by omega)
    obtain ⟨C, hCmem⟩ := Finset.card_pos.mp htri_pos
    have hC := mem_triangleSet.mp hCmem
    obtain ⟨x₁, x₂, x₃, h12, h13, h23, hCeq⟩ := Finset.card_eq_three.mp hC.1
    rw [hCeq] at hC
    have h12adj := hC.2.2 x₁ (by simp) x₂ (by simp) h12
    have hx₁ : x₁ ∈ multislice n := isBkmAdj_mem_multislice_left h12adj
    have hx₂ : x₂ ∈ multislice n := isBkmAdj_mem_multislice_right h12adj
    have hx₃ : x₃ ∈ multislice n :=
      isBkmAdj_mem_multislice_right (hC.2.2 x₁ (by simp) x₃ (by simp) h13)
    have hcoord_sum : ∀ i : Fin (wordLen n),
        u i (x₁ i) + u i (x₂ i) + u i (x₃ i) = ∑ a : ZMod 3, u i a := by
      intro i
      have himage_card :
          (Finset.image (fun x : LongCodePoint 3 (wordLen n) => x i)
            ({x₁, x₂, x₃} : Finset (LongCodePoint 3 (wordLen n)))).card =
            ({x₁, x₂, x₃} : Finset (LongCodePoint 3 (wordLen n))).card := by
        rw [hC.2.1 i, hC.1]
        simp [ZMod.card]
      have hinj : Set.InjOn (fun x : LongCodePoint 3 (wordLen n) => x i)
          ({x₁, x₂, x₃} : Finset (LongCodePoint 3 (wordLen n))) :=
        Finset.card_image_iff.mp himage_card
      have hsum := Finset.sum_image (s := ({x₁, x₂, x₃} :
          Finset (LongCodePoint 3 (wordLen n))))
          (g := fun x : LongCodePoint 3 (wordLen n) => x i)
          (f := fun a : ZMod 3 => u i a) hinj
      rw [hC.2.1 i] at hsum
      simpa [h12, h13, h23, add_assoc] using hsum.symm
    have hsumrepr :
        h x₁ + h x₂ + h x₃ =
          3 * c + ∑ i, (u i (x₁ i) + u i (x₂ i) + u i (x₃ i)) := by
      rw [hrepr x₁ hx₁, hrepr x₂ hx₂, hrepr x₃ hx₃]
      calc
        (c + ∑ i, u i (x₁ i)) + (c + ∑ i, u i (x₂ i)) +
              (c + ∑ i, u i (x₃ i)) =
            3 * c + ((∑ i, u i (x₁ i)) + (∑ i, u i (x₂ i)) +
              ∑ i, u i (x₃ i)) := by ring
        _ = 3 * c + ∑ i, (u i (x₁ i) + u i (x₂ i) + u i (x₃ i)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hcoord_total :
        ∑ i, (u i (x₁ i) + u i (x₂ i) + u i (x₃ i)) =
          ∑ i, ∑ a : ZMod 3, u i a := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hcoord_sum i
    have hcenter : 3 * c + ∑ i, ∑ a : ZMod 3, u i a = 0 := by
      have htriangle := triangle_sum h hh hC
      linarith [htriangle, hsumrepr, hcoord_total]
    refine ⟨g, hg, ?_⟩
    intro x hx
    rw [hgeval x]
    linarith [hrepr x hx, hcenter]
  · rintro ⟨g, hg, hrestrict⟩
    have hgker := L1_subset_kerB g hg
    intro C hC
    have hCtri := mem_triangleSet.mp hC
    have hsum : (∑ x ∈ C, h x) = ∑ x ∈ C, g x := by
      apply Finset.sum_congr rfl
      intro x hx
      have hcard : 1 < C.card := by
        rw [hCtri.1]
        omega
      obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne hcard x
      have hxy : IsBkmAdj x y := hCtri.2.2 x hx y hy hyx.symm
      exact hrestrict x (isBkmAdj_mem_multislice_left hxy)
    unfold B at hgker ⊢
    rw [hsum]
    exact hgker C hC

/-! ### Centered maximum-independent-set indicator -/

/-- First step of the proof of Theorem 5.1: a maximum independent set has exactly one vertex in
each BKM triangle, so its centered indicator `1_A - 1/3` lies in the triangle kernel. -/
lemma maxIndependentSet_centeredIndicator_kerB (n : ℕ)
    (A : Finset (LongCodePoint 3 (wordLen n)))
    (hsubset : A ⊆ multislice n) (hInd : IsIndependent n A)
    (hmax : measure n A = 1 / 3) :
    kerB n (fun x => (if x ∈ A then (1 : ℝ) else 0) - 1 / 3) := by
  classical
  have hVpos : 0 < ((multislice n).card : ℝ) := by
    exact_mod_cast multislice_card_pos n
  have hVne : ((multislice n).card : ℝ) ≠ 0 := ne_of_gt hVpos
  have hAcard : (3 : ℝ) * A.card = (multislice n).card := by
    unfold measure at hmax
    field_simp [hVne] at hmax
    nlinarith [hmax]
  have hinc_nat := triangle_intersection_incidence_card A hsubset
  have hinc :
      ∑ C ∈ triangleSet n, ((A ∩ C).card : ℝ) =
        (A.card : ℝ) * ((degree n / 2 : ℕ) : ℝ) := by
    exact_mod_cast hinc_nat
  have hnorm := triangle_normalization n
  have hnorm' := hnorm
  rw [← hAcard] at hnorm'
  have hsum :
      ∑ C ∈ triangleSet n, ((A ∩ C).card : ℝ) =
        ((triangleSet n).card : ℝ) := by
    calc
      ∑ C ∈ triangleSet n, ((A ∩ C).card : ℝ) =
          (A.card : ℝ) * ((degree n / 2 : ℕ) : ℝ) := hinc
      _ = ((triangleSet n).card : ℝ) := by nlinarith [hnorm']
  have hdef :
      ∑ C ∈ triangleSet n, ((1 : ℝ) - (A ∩ C).card) = 0 := by
    rw [Finset.sum_sub_distrib, hsum]
    simp
  have hinter : ∀ C ∈ triangleSet n, (A ∩ C).card = 1 := by
    intro C hC
    have hnonneg : ∀ D ∈ triangleSet n, 0 ≤ (1 : ℝ) - (A ∩ D).card := by
      intro D hD
      have hle := card_inter_triangle_le_one A hInd hD
      have hle_real : ((A ∩ D).card : ℝ) ≤ 1 := by exact_mod_cast hle
      linarith
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdef C hC
    have hcast : ((A ∩ C).card : ℝ) = 1 := by linarith
    exact_mod_cast hcast
  intro C hC
  unfold B
  rw [Finset.sum_sub_distrib]
  rw [indicator_sum_on_finset A C]
  rw [Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hCcard := (mem_triangleSet.mp hC).1
  rw [hCcard]
  have hcard := hinter C hC
  rw [hcard]
  norm_num

/-- **Theorem 5.1** (exact ADFS/Cameron–Ku theorem). For `n ≥ 2`, every independent set of the
BKM graph of density `1/3` (the maximum, by `alpha_eq_third`) is a dictator color class. The
Filmus–Ihringer classification of Boolean degree-one functions is assumed, in the specialized
form of the hypothesis `hFI`. -/
theorem exact_max_independent_set (n : ℕ) (hn : 2 ≤ n)
    (A : Finset (LongCodePoint 3 (wordLen n))) (hsubset : A ⊆ multislice n)
    (hA : IsIndependent n A)
    (hmax : measure n A = 1 / 3)
    (hFI :
      ∀ (g : LongCodePoint 3 (wordLen n) → ℝ), g ∈ L1 n →
        (∀ x ∈ multislice n,
          g x + 1 / 3 = 0 ∨ g x + 1 / 3 = 1) →
        (∑ x ∈ multislice n, (g x + 1 / 3)) =
          ((multislice n).card : ℝ) / 3 →
        ∃ i : Fin (wordLen n), ∃ a : ZMod 3,
          ∀ x ∈ multislice n,
            g x + 1 / 3 = if x i = a then (1 : ℝ) else 0) :
    ∃ i : Fin (wordLen n), ∃ a : ZMod 3, A = dictatorClass n i a := by
  classical
  have hker := maxIndependentSet_centeredIndicator_kerB n A hsubset hA hmax
  obtain ⟨g, hg, hrestrict⟩ :=
    (kernel_isolation n hn (fun x => (if x ∈ A then (1 : ℝ) else 0) - 1 / 3)).mp hker
  have hgf : ∀ x ∈ multislice n,
      g x + 1 / 3 = if x ∈ A then (1 : ℝ) else 0 := by
    intro x hx
    have h := hrestrict x hx
    calc
      g x + 1 / 3 =
          ((if x ∈ A then (1 : ℝ) else 0) - 1 / 3) + 1 / 3 := by rw [← h]
      _ = if x ∈ A then (1 : ℝ) else 0 := by ring
  have hbool : ∀ x ∈ multislice n,
      g x + 1 / 3 = 0 ∨ g x + 1 / 3 = 1 := by
    intro x hx
    rw [hgf x hx]
    by_cases hxa : x ∈ A <;> simp [hxa]
  have hAcard : (3 : ℝ) * A.card = (multislice n).card := by
    have hVpos : 0 < ((multislice n).card : ℝ) := by
      exact_mod_cast multislice_card_pos n
    have hVne : ((multislice n).card : ℝ) ≠ 0 := ne_of_gt hVpos
    unfold measure at hmax
    field_simp [hVne] at hmax
    nlinarith [hmax]
  have hsumA :
      ∑ x ∈ multislice n, (if x ∈ A then (1 : ℝ) else 0) = (A.card : ℝ) := by
    have h := indicator_sum_on_finset A (multislice n)
    rw [Finset.inter_eq_left.mpr hsubset] at h
    exact h
  have hmean :
      ∑ x ∈ multislice n, (g x + 1 / 3) =
        ((multislice n).card : ℝ) / 3 := by
    calc
      ∑ x ∈ multislice n, (g x + 1 / 3) =
          ∑ x ∈ multislice n, (if x ∈ A then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl
            intro x hx
            exact hgf x hx
      _ = (A.card : ℝ) := hsumA
      _ = ((multislice n).card : ℝ) / 3 := by nlinarith [hAcard]
  obtain ⟨i, a, hclass⟩ := hFI g hg hbool hmean
  refine ⟨i, a, ?_⟩
  ext x
  by_cases hx : x ∈ multislice n
  · have hindicator :
        (if x ∈ A then (1 : ℝ) else 0) =
          if x i = a then (1 : ℝ) else 0 := by
      calc
        (if x ∈ A then (1 : ℝ) else 0) = g x + 1 / 3 := (hgf x hx).symm
        _ = if x i = a then (1 : ℝ) else 0 := hclass x hx
    have hmem : x ∈ A ↔ x i = a := by
      constructor
      · intro hxa
        by_contra hxi
        have hzero : (1 : ℝ) = 0 := by
          simpa only [hxa, hxi, ite_true, ite_false] using hindicator
        norm_num at hzero
      · intro hxi
        by_contra hxa
        have hzero : (0 : ℝ) = 1 := by
          simpa only [hxa, hxi, ite_true, ite_false] using hindicator
        norm_num at hzero
    simp [dictatorClass, hx, hmem]
  · have hnotA : x ∉ A := fun hxa => hx (hsubset hxa)
    simp [dictatorClass, hx, hnotA]

/-! ## The case `n = 1` -/

/-- For `n = 1`, if the centered indicator `1_A - 1/3` lies in `ker B`, then `A` meets every BKM
triangle in exactly one point. -/
lemma n1_centered_kernel_intersection_card
    (A : Finset (LongCodePoint 3 (wordLen 1)))
    (hker : kerB 1 (fun x => (if x ∈ A then (1 : ℝ) else 0) - 1 / 3))
    {C : Finset (LongCodePoint 3 (wordLen 1))}
    (hC : C ∈ triangleSet 1) :
    (A ∩ C).card = 1 := by
  have hsum := hker C hC
  unfold B at hsum
  rw [Finset.sum_sub_distrib] at hsum
  rw [indicator_sum_on_finset A C] at hsum
  rw [Finset.sum_const] at hsum
  simp only [nsmul_eq_mul] at hsum
  have hCcard := (mem_triangleSet.mp hC).1
  rw [hCcard] at hsum
  have hcast : ((A ∩ C).card : ℝ) = 1 := by
    linarith [hsum]
  exact_mod_cast hcast

lemma n1_dictatorClass_card
    (i : Fin (wordLen 1)) (a : ZMod 3) :
    3 * (dictatorClass 1 i a).card = (multislice 1).card := by
  let s : Finset (Σ a : ZMod 3, LongCodePoint 3 (wordLen 1)) :=
    (Finset.univ : Finset (ZMod 3)).sigma (fun a => dictatorClass 1 i a)
  let t : Finset (LongCodePoint 3 (wordLen 1)) := multislice 1
  have hbij : s.card = t.card := by
    refine Finset.card_bij' (s := s) (t := t)
      (fun p _ => p.2)
      (fun x _ => (⟨x i, x⟩ :
        Σ a : ZMod 3, LongCodePoint 3 (wordLen 1))) ?_ ?_ ?_ ?_
    · intro p hp
      rcases p with ⟨b, x⟩
      have hp' := Finset.mem_sigma.mp hp
      exact (Finset.mem_filter.mp hp'.2).1
    · intro x hx
      apply Finset.mem_sigma.mpr
      exact ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
    · intro p hp
      rcases p with ⟨b, x⟩
      have hp' := Finset.mem_sigma.mp hp
      have hxi := (Finset.mem_filter.mp hp'.2).2
      apply Sigma.ext
      · exact hxi
      · rfl
    · intro x hx
      rfl
  have hsum :
      (∑ b : ZMod 3, (dictatorClass 1 i b).card) = (multislice 1).card := by
    simpa [s, t] using hbij
  have hcard0 : 3 * (dictatorClass 1 i 0).card = (multislice 1).card := by
    calc
      3 * (dictatorClass 1 i 0).card =
          ∑ b : ZMod 3, (dictatorClass 1 i 0).card := by
            simp [Finset.sum_const]
      _ = ∑ b : ZMod 3, (dictatorClass 1 i b).card := by
        apply Finset.sum_congr rfl
        intro b hb
        exact (card_dictatorClass_eq i b 0).symm
      _ = (multislice 1).card := hsum
  calc
    3 * (dictatorClass 1 i a).card =
        3 * (dictatorClass 1 i 0).card := by
          rw [card_dictatorClass_eq i a 0]
    _ = (multislice 1).card := hcard0

lemma n1_dictatorClass_valid (i : Fin (wordLen 1)) (a : ZMod 3) :
    dictatorClass 1 i a ⊆ multislice 1 ∧
      IsIndependent 1 (dictatorClass 1 i a) ∧
      measure 1 (dictatorClass 1 i a) = 1 / 3 := by
  have hcard := n1_dictatorClass_card i a
  have hVpos : 0 < ((multislice 1).card : ℝ) := by
    exact_mod_cast multislice_card_pos 1
  have hcard_real :
      (3 : ℝ) * (dictatorClass 1 i a).card = (multislice 1).card := by
    exact_mod_cast hcard
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact (Finset.mem_filter.mp hx).1
  · intro x hx y hy hxy hadj
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    exact (isBkmAdj_ne_coord hadj i) (hx'.2.trans hy'.2.symm)
  · unfold measure
    apply (div_eq_iff (ne_of_gt hVpos)).2
    nlinarith [hcard_real]

lemma n1_dictatorClass_injective
    {i j : Fin (wordLen 1)} {a b : ZMod 3}
    (hclass : dictatorClass 1 i a = dictatorClass 1 j b) :
    (i, a) = (j, b) := by
  have hmask : n1DictatorMask i a = n1DictatorMask j b := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hp := n1WordCode_decode ⟨k, hk⟩
    have hleft := n1DictatorMask_get i a (n1Decode k)
    have hright := n1DictatorMask_get j b (n1Decode k)
    rw [hp] at hleft hright
    rw [hclass] at hleft
    exact hleft.trans hright.symm
  exact n1DictatorMask_injective hmask

/-- **Theorem 5.1 for `n = 1`.** Every independent set of `G_1` of density `1/3` is a dictator
color class. The spectral kernel-isolation argument fails at `n = 1` (the level-3 family
collides with eigenvalue `-1/2`, so `kernel_isolation` needs `n ≥ 2`); the classification is
instead read off the exact-cover certificate for the `90` vertices and `120` triangles in
`Slice.BKM.Exact.N1ExactCover`. -/
theorem exact_max_independent_set_one
    (A : Finset (LongCodePoint 3 (wordLen 1))) (hsubset : A ⊆ multislice 1)
    (hA : IsIndependent 1 A)
    (hmax : measure 1 A = 1 / 3) :
    ∃ i : Fin (wordLen 1), ∃ a : ZMod 3, A = dictatorClass 1 i a := by
  classical
  have hker := maxIndependentSet_centeredIndicator_kerB 1 A hsubset hA hmax
  have hcover : n1ExactCover (n1IndicatorBits A) = true := by
    apply n1ExactCover_of_exact_one A
    intro t ht
    exact n1_centered_kernel_intersection_card A hker
      (mem_triangleSet.mpr (n1PaperTriangle_isTriangle t ht))
  obtain ⟨i, a, hbits⟩ := n1ExactCover_classification
    (n1IndicatorBits A) (n1IndicatorBits_allowed A hsubset) hcover
  refine ⟨i, a, ?_⟩
  ext x
  by_cases hx : x ∈ multislice 1
  · have hbit := congrArg (fun b => b.getLsbD (n1WordCode x)) hbits
    rw [n1IndicatorBits_get_code A x, n1DictatorMask_get] at hbit
    by_cases hxa : x ∈ A <;> by_cases hxd : x ∈ dictatorClass 1 i a <;>
      simp [hxa, hxd] at hbit ⊢
  · have hnotA : x ∉ A := fun hxa => hx (hsubset hxa)
    simp [dictatorClass, hx, hnotA]

/-- There are exactly `18` maximum independent sets in `G_1`, and (per
`exact_max_independent_set_one`) they are the `18` dictator color classes
(`6` coordinates `×` `3` colors).  Stated via `Nat.card` on a subtype (rather than
`Finset.filter`) since `measure 1 A = 1/3` is a real-number equality with no canonical
`Decidable` instance. -/
theorem card_maxIndependentSets_one :
    Nat.card {A : Finset (LongCodePoint 3 (wordLen 1)) // A ⊆ multislice 1 ∧
      IsIndependent 1 A ∧ measure 1 A = 1 / 3} = 18 := by
  classical
  let f : (Fin (wordLen 1) × ZMod 3) →
      {A : Finset (LongCodePoint 3 (wordLen 1)) //
        A ⊆ multislice 1 ∧ IsIndependent 1 A ∧ measure 1 A = 1 / 3} :=
    fun p => ⟨dictatorClass 1 p.1 p.2, n1_dictatorClass_valid p.1 p.2⟩
  have hf : Function.Injective f := by
    intro p q hpq
    have hclass : dictatorClass 1 p.1 p.2 = dictatorClass 1 q.1 q.2 :=
      congrArg Subtype.val hpq
    have hpairs := n1_dictatorClass_injective hclass
    simpa using hpairs
  have hsurj : Function.Surjective f := by
    intro s
    obtain ⟨i, a, hA⟩ := exact_max_independent_set_one
      s.1 s.2.1 s.2.2.1 s.2.2.2
    refine ⟨(i, a), ?_⟩
    apply Subtype.ext
    simp [f, hA]
  have he :
      {A : Finset (LongCodePoint 3 (wordLen 1)) //
        A ⊆ multislice 1 ∧ IsIndependent 1 A ∧ measure 1 A = 1 / 3} ≃
        (Fin (wordLen 1) × ZMod 3) :=
    (Equiv.ofBijective f ⟨hf, hsurj⟩).symm
  calc
    Nat.card {A : Finset (LongCodePoint 3 (wordLen 1)) //
        A ⊆ multislice 1 ∧ IsIndependent 1 A ∧ measure 1 A = 1 / 3} =
        Nat.card (Fin (wordLen 1) × ZMod 3) := Nat.card_congr he
    _ = Nat.card (Fin (wordLen 1)) * Nat.card (ZMod 3) :=
      Nat.card_prod _ _
    _ = 18 := by simp [wordLen]

end

end Slice.BKM.Exact
