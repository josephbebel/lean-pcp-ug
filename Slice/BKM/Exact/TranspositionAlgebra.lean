import ForMathlib.Data.Finset.FilterTrichotomy
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.Module

/-!
# Squaring the transposition class sum

Splits products of two transpositions into equal, overlapping, and disjoint
supports in the complex group algebra of the symmetric group.
-/

namespace Slice.BKM.Exact

open scoped BigOperators Classical

noncomputable section

/-- The canonical ordered representatives of the transpositions in `S_N`. -/
noncomputable def appendixTranspositionPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2)

/-- The canonical representatives count the unordered pairs of points in `Fin N`. -/
lemma appendixTranspositionPairs_card (N : ℕ) :
    (appendixTranspositionPairs N).card = N * (N - 1) / 2 := by
  unfold appendixTranspositionPairs
  have hD : (Finset.univ : Finset (Fin N)).offDiag.card = N * N - N := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  have hAB :
      (Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2)).card =
        (Finset.univ.filter (fun p : Fin N × Fin N => p.2 < p.1)).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
      exact hp
    · intro p₁ h₁ p₂ h₂ he
      simp only [Prod.mk.injEq] at he
      exact Prod.ext he.2 he.1
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨(p.2, p.1), by simp [hp], by simp⟩
  have hunion :
      Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2) ∪
          Finset.univ.filter (fun p => p.2 < p.1) =
        (Finset.univ : Finset (Fin N)).offDiag := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag]
    constructor
    · rintro (h | h)
      · exact ne_of_lt h
      · exact (ne_of_lt h).symm
    · intro hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl h
      · exact Or.inr h
  have hdisj :
      Disjoint (Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2))
        (Finset.univ.filter (fun p => p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    intro p h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact absurd h₁ (not_lt.mpr (le_of_lt h₂))
  have hcu := Finset.card_union_of_disjoint hdisj
  rw [hunion, hD, ← hAB] at hcu
  have hcu' : N * (N - 1) =
      (Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2)).card +
        (Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2)).card := by
    calc
      N * (N - 1) = N * N - N := by
        rw [Nat.mul_sub_left_distrib]
        simp
      _ = _ := hcu
  omega

/-- The permutation represented by an ordered representative of a transposition. -/
def appendixSwapPair {N : ℕ} (p : Fin N × Fin N) : Equiv.Perm (Fin N) :=
  Equiv.swap p.1 p.2

/-- The corresponding basis element of the symmetric-group algebra. -/
def appendixPairTerm {N : ℕ} (p : Fin N × Fin N) : MonoidAlgebra ℂ (Equiv.Perm (Fin N)) :=
  MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) (appendixSwapPair p)

/-- Two canonical transpositions have disjoint supports. -/
def appendixDisjointPair {N : ℕ} (p q : Fin N × Fin N) : Prop :=
  p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

/-- Two distinct canonical transpositions share one support point. -/
def appendixOverlapPair {N : ℕ} (p q : Fin N × Fin N) : Prop :=
  p ≠ q ∧ ¬ appendixDisjointPair p q

/-- The shared-support sum `∑ τ_p τ_q` over ordered pairs of distinct canonical transpositions
`p, q` that share a support point. -/
noncomputable def appendixOverlapFactorizationSum (N : ℕ) : MonoidAlgebra ℂ (Equiv.Perm (Fin N)) :=
  ∑ p ∈ appendixTranspositionPairs N,
    ∑ q ∈ (appendixTranspositionPairs N).filter (appendixOverlapPair p),
      appendixPairTerm p * appendixPairTerm q

/-- The disjoint-support sum `∑ τ_p τ_q` over ordered pairs of canonical transpositions `p, q` with
disjoint supports. -/
noncomputable def appendixDisjointFactorizationSum (N : ℕ) : MonoidAlgebra ℂ (Equiv.Perm (Fin N)) :=
  ∑ p ∈ appendixTranspositionPairs N,
    ∑ q ∈ (appendixTranspositionPairs N).filter (appendixDisjointPair p),
      appendixPairTerm p * appendixPairTerm q

/-- The diagonal sum `∑_p τ_p τ_p` over the canonical transpositions. -/
noncomputable def appendixDiagonalFactorizationSum (N : ℕ) : MonoidAlgebra ℂ (Equiv.Perm (Fin N)) :=
  ∑ p ∈ appendixTranspositionPairs N, appendixPairTerm p * appendixPairTerm p

/-- The normalized shared-support sum used for the three-cycle class term. -/
noncomputable def appendixThreeCycleFactorizationSum (N : ℕ) : MonoidAlgebra ℂ (Equiv.Perm (Fin N)) :=
  (1 / 3 : ℂ) • appendixOverlapFactorizationSum N

/-- The normalized disjoint-support sum used for the double-transposition class term. -/
noncomputable def appendixDoubleTranspositionFactorizationSum (N : ℕ) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin N)) :=
  (1 / 2 : ℂ) • appendixDisjointFactorizationSum N

lemma appendixPairTerm_mul (N : ℕ) (p q : Fin N × Fin N) :
    appendixPairTerm p * appendixPairTerm q =
      MonoidAlgebra.of ℂ (Equiv.Perm (Fin N))
        (appendixSwapPair p * appendixSwapPair q) := by
  unfold appendixPairTerm
  rw [map_mul]

lemma appendixDiagonalFactorizationSum_eq_card (N : ℕ) :
    appendixDiagonalFactorizationSum N =
      (appendixTranspositionPairs N).card •
        (MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) (1 : Equiv.Perm (Fin N))) := by
  rw [← Finset.sum_const]
  unfold appendixDiagonalFactorizationSum
  apply Finset.sum_congr rfl
  intro p hp
  rw [appendixPairTerm_mul]
  simp [appendixSwapPair, Equiv.swap_mul_self]

lemma appendix_sum_filter_compl {α M : Type*} [AddCommMonoid M] (s : Finset α)
    (p : α → Prop) [DecidablePred p] (f : α → M) :
    (∑ x ∈ s, f x) =
      (∑ x ∈ s.filter p, f x) +
        (∑ x ∈ s.filter (fun x => ¬ p x), f x) := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : p x <;> simp [h]

lemma appendixDisjointPair_ne {N : ℕ} {p q : Fin N × Fin N}
    (h : appendixDisjointPair p q) : p ≠ q := by
  intro hpq
  subst q
  exact h.1 rfl

lemma appendix_partition_inner (N : ℕ) (p : Fin N × Fin N) :
    (∑ q ∈ appendixTranspositionPairs N,
        MonoidAlgebra.of ℂ (Equiv.Perm (Fin N))
          (appendixSwapPair p * appendixSwapPair q)) =
      (∑ q ∈ (appendixTranspositionPairs N).filter (fun q => p = q),
        MonoidAlgebra.of ℂ (Equiv.Perm (Fin N))
          (appendixSwapPair p * appendixSwapPair q)) +
      (∑ q ∈ (appendixTranspositionPairs N).filter (appendixOverlapPair p),
        MonoidAlgebra.of ℂ (Equiv.Perm (Fin N))
          (appendixSwapPair p * appendixSwapPair q)) +
      (∑ q ∈ (appendixTranspositionPairs N).filter (appendixDisjointPair p),
        MonoidAlgebra.of ℂ (Equiv.Perm (Fin N))
          (appendixSwapPair p * appendixSwapPair q)) := by
  have hfirst := appendix_sum_filter_compl (appendixTranspositionPairs N) (fun q => p = q)
    (fun q => MonoidAlgebra.of ℂ (Equiv.Perm (Fin N))
      (appendixSwapPair p * appendixSwapPair q))
  have hsecond := appendix_sum_filter_compl
    ((appendixTranspositionPairs N).filter (fun q => ¬ p = q))
    (appendixDisjointPair p)
    (fun q => MonoidAlgebra.of ℂ (Equiv.Perm (Fin N))
      (appendixSwapPair p * appendixSwapPair q))
  have hdisj : Finset.filter (appendixDisjointPair p)
      ((appendixTranspositionPairs N).filter (fun q => ¬ p = q)) =
      (appendixTranspositionPairs N).filter (appendixDisjointPair p) := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hq, hnq⟩, hd⟩
      exact ⟨hq, hd⟩
    · rintro ⟨hq, hd⟩
      exact ⟨⟨hq, appendixDisjointPair_ne hd⟩, hd⟩
  have hover : Finset.filter (fun q => ¬ appendixDisjointPair p q)
      ((appendixTranspositionPairs N).filter (fun q => ¬ p = q)) =
      (appendixTranspositionPairs N).filter (appendixOverlapPair p) := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hq, hnq⟩, hd⟩
      exact ⟨hq, ⟨hnq, hd⟩⟩
    · rintro ⟨hq, hnq, hd⟩
      exact ⟨⟨hq, hnq⟩, hd⟩
  rw [hfirst, hsecond, hdisj, hover]
  simp only [add_comm, add_left_comm]

set_option maxHeartbeats 1000000 in
lemma appendix_factorization_partition (N : ℕ) :
    (∑ p ∈ appendixTranspositionPairs N,
      ∑ q ∈ appendixTranspositionPairs N,
        MonoidAlgebra.of ℂ (Equiv.Perm (Fin N))
          (appendixSwapPair p * appendixSwapPair q)) =
      appendixDiagonalFactorizationSum N + appendixOverlapFactorizationSum N +
        appendixDisjointFactorizationSum N := by
  calc
    (∑ p ∈ appendixTranspositionPairs N,
      ∑ q ∈ appendixTranspositionPairs N,
        MonoidAlgebra.of ℂ (Equiv.Perm (Fin N))
          (appendixSwapPair p * appendixSwapPair q)) =
        ∑ p ∈ appendixTranspositionPairs N,
          ((∑ q ∈ (appendixTranspositionPairs N).filter (fun q => p = q),
              MonoidAlgebra.of ℂ (Equiv.Perm (Fin N))
                (appendixSwapPair p * appendixSwapPair q)) +
            (∑ q ∈ (appendixTranspositionPairs N).filter (appendixOverlapPair p),
              MonoidAlgebra.of ℂ (Equiv.Perm (Fin N))
                (appendixSwapPair p * appendixSwapPair q)) +
            (∑ q ∈ (appendixTranspositionPairs N).filter (appendixDisjointPair p),
              MonoidAlgebra.of ℂ (Equiv.Perm (Fin N))
                (appendixSwapPair p * appendixSwapPair q))) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [appendix_partition_inner N p]
    _ = (∑ p ∈ appendixTranspositionPairs N,
          appendixPairTerm p * appendixPairTerm p) +
        (∑ p ∈ appendixTranspositionPairs N,
          ∑ q ∈ (appendixTranspositionPairs N).filter (appendixOverlapPair p),
            appendixPairTerm p * appendixPairTerm q) +
        (∑ p ∈ appendixTranspositionPairs N,
          ∑ q ∈ (appendixTranspositionPairs N).filter (appendixDisjointPair p),
            appendixPairTerm p * appendixPairTerm q) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      apply congrArg₂ (fun x y => x + y)
      · apply congrArg₂ (fun x y => x + y)
        · apply Finset.sum_congr rfl
          intro p hp
          have hfilter : (appendixTranspositionPairs N).filter (fun q => p = q) = {p} := by
            ext q
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · intro hq
              exact hq.2.symm
            · intro hq
              have hqp : q = p := hq
              subst q
              exact ⟨hp, rfl⟩
          rw [hfilter]
          simp only [Finset.sum_singleton]
          rw [appendixPairTerm_mul]
        · apply Finset.sum_congr rfl
          intro p hp
          apply Finset.sum_congr rfl
          intro q hq
          rw [appendixPairTerm_mul]
      · apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro q hq
        rw [appendixPairTerm_mul]
    _ = appendixDiagonalFactorizationSum N + appendixOverlapFactorizationSum N +
        appendixDisjointFactorizationSum N := by
      rfl

/-- The sum of all transpositions in the symmetric-group algebra. -/
noncomputable def transpositionClassSum (N : ℕ) : MonoidAlgebra ℂ (Equiv.Perm (Fin N)) :=
  ∑ p ∈ appendixTranspositionPairs N, appendixPairTerm p

lemma appendixTranspositionProduct_expand (N : ℕ) :
    transpositionClassSum N * transpositionClassSum N =
      ∑ p ∈ appendixTranspositionPairs N,
        ∑ q ∈ appendixTranspositionPairs N,
          MonoidAlgebra.of ℂ (Equiv.Perm (Fin N))
            (appendixSwapPair p * appendixSwapPair q) := by
  unfold transpositionClassSum appendixPairTerm
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [map_mul]

set_option maxHeartbeats 1000000 in
/-- The appendix's exact transposition-square decomposition, before the conjugacy-class
identification of the two normalized factorization sums. -/
theorem appendixTranspositionSquare_partition (N : ℕ) :
    transpositionClassSum N ^ 2 =
      (appendixTranspositionPairs N).card •
          (MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) (1 : Equiv.Perm (Fin N))) +
        (3 : ℂ) • appendixThreeCycleFactorizationSum N +
        (2 : ℂ) • appendixDoubleTranspositionFactorizationSum N := by
  rw [pow_two, appendixTranspositionProduct_expand, appendix_factorization_partition,
    appendixDiagonalFactorizationSum_eq_card]
  unfold appendixThreeCycleFactorizationSum appendixDoubleTranspositionFactorizationSum
  module

/-- The permutations of `S_N` with nontrivial cycle type `{3}`. -/
noncomputable def appendixThreeCycleClassSupport (N : ℕ) :
    Finset (Equiv.Perm (Fin N)) :=
  Finset.univ.filter (fun g => g.cycleType = ({3} : Multiset ℕ))

/-- The usual 3-cycle class sum in the symmetric-group algebra. -/
noncomputable def appendixThreeCycleClassSum (N : ℕ) : MonoidAlgebra ℂ (Equiv.Perm (Fin N)) :=
  ∑ g ∈ appendixThreeCycleClassSupport N,
    MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) g

end

end Slice.BKM.Exact
