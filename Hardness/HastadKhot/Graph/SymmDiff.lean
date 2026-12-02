import Hardness.HastadKhot.Iterated.Test

/-!
# Iterated symmetric differences of Fourier sets (Håstad–Khot §3.2.2)

Reference: Johan Håstad, Subhash Khot, *Query Efficient PCPs with Perfect Completeness*,
Theory of Computing 1 (2005), §3.2.2.

The decoding strategy of §3.2.2 differs from the one in the proof of Lemma 3.2 (soundness of the
basic test): `P₂`, on `U`, samples `d − 1` extra sets `W_l`, picks Fourier sets `β_l` and answers a
uniformly random element of

`α'' = ⊕_{l = 2}^{d} π₂(β_l)`  (`d` even)   resp.   `α'' ⊕ α`  (`d` odd),

where `⊕` is the symmetric difference.  Two facts about that set make the strategy well defined
and make it succeed:

* it is nonempty, because it has *odd* cardinality — each `π₂(β_l)` has odd cardinality by
  folding (the Fourier support of a folded table consists of odd sets,
  `folded_fhat_eq_zero_of_even`) plus `odd_card_parityImage_iff`, and an iterated symmetric
  difference of an odd number of odd sets is odd;
* on the resonant term of the analysis — `⊕_{l=1}^d π₂(β_l) = ∅` for even `d`, `α = ⊕_l π₂(β_l)`
  for odd `d` — it is exactly `π₂(β_1)`, so the decoded pair of answers agrees under the
  projection.

This file proves these facts about `⊕`, stated for the "odd count" description of an iterated
symmetric difference (`parityUnion`), which composes directly with `PCP.Fourier.parityImage`:
both are `Finset.filter (fun a => Odd …)`.
-/

namespace Hardness.HastadKhot

open scoped BigOperators

noncomputable section

/-! ## Parity in `ZMod 2` -/

/-- `(n : ZMod 2)` is `1` on odd `n` and `0` on even `n`. -/
theorem natCast_zmod_two (n : ℕ) : (n : ZMod 2) = if Odd n then 1 else 0 := by
  rw [← ZMod.natCast_mod n 2]
  rcases Nat.even_or_odd n with h | h
  · simp [Nat.even_iff.mp h, Nat.not_odd_iff_even.mpr h]
  · simp [Nat.odd_iff.mp h, h]

theorem odd_iff_natCast_zmod_two (n : ℕ) : Odd n ↔ (n : ZMod 2) = 1 := by
  rw [natCast_zmod_two]
  by_cases h : Odd n
  · simp [h]
  · simp [h]

/-- **The double-counting parity identity.**  For a nonnegative integer weight `c` on a finite
type, the number of points where `c` is odd has the same parity as the total `∑ c`. -/
theorem odd_card_filter_odd_iff {A : Type*} [Fintype A] [DecidableEq A] (c : A → ℕ) :
    Odd ((Finset.univ.filter fun a : A => Odd (c a)).card) ↔ Odd (∑ a : A, c a) := by
  classical
  have hcast : (((Finset.univ.filter fun a : A => Odd (c a)).card : ℕ) : ZMod 2)
      = ((∑ a : A, c a : ℕ) : ZMod 2) := by
    push_cast
    rw [Finset.sum_congr rfl fun a _ => natCast_zmod_two (c a)]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    simp
  rw [odd_iff_natCast_zmod_two, odd_iff_natCast_zmod_two, hcast]

/-- **A sum of odd numbers has the parity of the number of summands.** -/
theorem odd_sum_of_forall_odd {ι : Type*} [Fintype ι] (c : ι → ℕ) (h : ∀ i, Odd (c i)) :
    Odd (∑ i : ι, c i) ↔ Odd (Fintype.card ι) := by
  classical
  have hcast : ((∑ i : ι, c i : ℕ) : ZMod 2) = ((Fintype.card ι : ℕ) : ZMod 2) := by
    push_cast
    rw [Finset.sum_congr rfl fun i _ => (natCast_zmod_two (c i)).trans (ite_eq_left (h i))]
    simp [Finset.card_univ]
  rw [odd_iff_natCast_zmod_two, odd_iff_natCast_zmod_two, hcast]

/-! ## The parity union -/

section ParityUnion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The number of members of the family `T` containing `a`. -/
def pcount (T : ι → Finset A) (a : A) : ℕ :=
  ∑ i : ι, if a ∈ T i then 1 else 0

/-- **The iterated symmetric difference `⊕_i T_i`**, described by its membership rule: `a` belongs
iff it belongs to an odd number of the `T_i`. -/
def parityUnion (T : ι → Finset A) : Finset A :=
  Finset.univ.filter fun a : A => Odd (pcount T a)

omit [DecidableEq ι] in
@[simp]
theorem mem_parityUnion {T : ι → Finset A} {a : A} :
    a ∈ parityUnion T ↔ Odd (pcount T a) := by
  simp [parityUnion]

omit [DecidableEq ι] in
/-- `∑_a #{i : a ∈ T i} = ∑_i |T i|`. -/
theorem sum_pcount (T : ι → Finset A) : (∑ a : A, pcount T a) = ∑ i : ι, (T i).card := by
  classical
  unfold pcount
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.card_filter]
  congr 1
  ext a
  simp

omit [DecidableEq ι] in
/-- **The cardinality of an iterated symmetric difference has the parity of the total size.** -/
theorem odd_card_parityUnion_iff (T : ι → Finset A) :
    Odd (parityUnion T).card ↔ Odd (∑ i : ι, (T i).card) := by
  unfold parityUnion
  rw [odd_card_filter_odd_iff (fun a => pcount T a), sum_pcount]

end ParityUnion

section ParityUnionCons

variable {A : Type*} [Fintype A] [DecidableEq A]

omit [Fintype A] in
/-- Splitting off the first member of the family. -/
theorem pcount_cons {n : ℕ} (S : Finset A) (T : Fin n → Finset A) (a : A) :
    pcount (Fin.cons S T : Fin (n + 1) → Finset A) a
      = (if a ∈ S then 1 else 0) + pcount T a := by
  classical
  unfold pcount
  rw [Fin.sum_univ_succ]
  simp

/-- **The resonance identity.**  If `α` is the symmetric difference of the *whole* family
`Fin.cons S T`, then replacing the head `S` by `α` recovers `S`:
`α ⊕ (⊕_{l ≥ 2} T_l) = S`.

This makes `P₂`'s answer set equal to `π₂(β_1)` on the resonant terms of the even-`d` and odd-`d`
estimates of §3.2.2: for even `d` the resonance is `⊕_l π₂(β_l) = ∅` and the head is recovered
from `α = ∅`, for odd `d` it is `α = ⊕_l π₂(β_l)`. -/
theorem parityUnion_cons_parityUnion_cons {n : ℕ} (S : Finset A) (T : Fin n → Finset A) :
    parityUnion (Fin.cons (parityUnion (Fin.cons S T : Fin (n + 1) → Finset A)) T
      : Fin (n + 1) → Finset A) = S := by
  classical
  ext a
  simp only [mem_parityUnion, pcount_cons, Nat.odd_iff]
  by_cases hS : a ∈ S <;> simp only [hS, ite_true, ite_false, iff_true, iff_false] <;>
    split_ifs with h <;> omega

end ParityUnionCons

/-! ## The parity image has the parity of its source -/

section ParityImage

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [Fintype B] [DecidableEq B] in

/-- **`|π₂(β)| ≡ |β| (mod 2)`.**  Together with folding of `B_W` (the Fourier support of a folded
table consists of odd sets, `folded_fhat_eq_zero_of_even`) this gives oddness of the parity images
that `P₂`'s decoding of §3.2.2 combines. -/
theorem odd_card_parityImage_iff (π : B → A) (β : Finset B) :
    Odd (PCP.Fourier.parityImage π β).card ↔ Odd β.card := by
  classical
  have h : PCP.Fourier.parityImage π β
      = Finset.univ.filter fun a : A => Odd ((β.filter fun b => π b = a).card) := rfl
  rw [h, odd_card_filter_odd_iff (fun a : A => (β.filter fun b => π b = a).card)]
  congr! 1
  exact (Finset.card_eq_sum_card_fiberwise (fun b hb => Finset.mem_univ (π b))).symm

end ParityImage

end

end Hardness.HastadKhot
