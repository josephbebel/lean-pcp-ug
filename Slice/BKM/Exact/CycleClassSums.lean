import Slice.BKM.Exact.TranspositionEnergy

/-!
# Class sums of products of transpositions

The product of two distinct transpositions is a three-cycle when their
supports overlap and a double transposition when their supports are disjoint.
An individual three-cycle has three ordered factorizations, and an individual
double transposition has two.
-/

namespace Slice.BKM.Exact

open scoped BigOperators Classical

noncomputable section

/-- The usual double-transposition class sum in the symmetric-group algebra. -/
noncomputable def appendixDoubleTranspositionClassSum (N : ℕ) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin N)) :=
  ∑ g ∈ appendixDoubleTranspositionClassSupport N,
    MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) g

/-- The group-algebra basis element `(a b)(a c)` attached to an ordered triple `(a, b, c)`. -/
def appendixOverlapTripleTerm {N : ℕ}
    (z : Sigma fun _ : Fin N => Sigma fun _ : Fin N => Fin N) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin N)) :=
  MonoidAlgebra.of ℂ (Equiv.Perm (Fin N))
    (Equiv.swap z.1 z.2.1 * Equiv.swap z.1 z.2.2)

lemma appendixOverlapTerm_map {N : ℕ}
    {z : Sigma fun _ : Fin N × Fin N => Fin N × Fin N}
    (hz : z ∈ appendixOverlapSource N) :
    appendixPairTerm z.1 * appendixPairTerm z.2 =
      appendixOverlapTripleTerm (appendixOverlapMap z) := by
  rcases z with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  have hz' := Finset.mem_sigma.mp hz
  have hp : a < b := by
    simpa [appendixTranspositionPairs] using hz'.1
  have hqmem := Finset.mem_filter.mp hz'.2
  have hq : c < d := by
    simpa [appendixTranspositionPairs] using hqmem.1
  have hneq : (a, b) ≠ (c, d) := hqmem.2.1
  have hnotdisj : ¬ appendixDisjointPair (a, b) (c, d) := hqmem.2.2
  have hor : a = c ∨ a = d ∨ b = c ∨ b = d := by
    by_contra h
    push Not at h
    exact hnotdisj ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  rcases hor with hac | had | hbc | hbd
  · subst c
    have hbd' : b ≠ d := by
      intro h
      exact hneq (by simp [h])
    have ht := appendixOverlapTripleOf_ac (a := a) (b := b) (d := d)
    rw [appendixPairTerm_mul]
    rw [show appendixOverlapMap
        (⟨(a, b), (a, d)⟩ :
          Sigma fun _ : Fin N × Fin N => Fin N × Fin N) =
        ⟨a, ⟨b, d⟩⟩ by simp [appendixOverlapMap, ht]]
    simp [appendixOverlapTripleTerm, appendixSwapPair]
  · subst d
    have hca : c ≠ a := by omega
    have hbc' : b ≠ c := by omega
    have ht := appendixOverlapTripleOf_ad (b := b) hca.symm
    rw [appendixPairTerm_mul]
    rw [show appendixOverlapMap
        (⟨(a, b), (c, a)⟩ :
          Sigma fun _ : Fin N × Fin N => Fin N × Fin N) =
        ⟨a, ⟨b, c⟩⟩ by simp [appendixOverlapMap, ht]]
    simp [appendixOverlapTripleTerm, appendixSwapPair, Equiv.swap_comm]
  · subst c
    have hdb : d ≠ b := by omega
    have ht := appendixOverlapTripleOf_bc (a := a) (b := b) (d := d) (ne_of_lt hp)
      (by omega)
    rw [appendixPairTerm_mul]
    rw [show appendixOverlapMap
        (⟨(a, b), (b, d)⟩ :
          Sigma fun _ : Fin N × Fin N => Fin N × Fin N) =
        ⟨b, ⟨a, d⟩⟩ by simp [appendixOverlapMap, ht]]
    simp [appendixOverlapTripleTerm, appendixSwapPair, Equiv.swap_comm]
  · subst d
    have hca : c ≠ a := by
      intro h
      apply hneq
      simp [h]
    have hcb : c ≠ b := by omega
    have ht := appendixOverlapTripleOf_bd hca.symm hcb.symm (ne_of_lt hp)
    rw [appendixPairTerm_mul]
    rw [show appendixOverlapMap
        (⟨(a, b), (c, b)⟩ :
          Sigma fun _ : Fin N × Fin N => Fin N × Fin N) =
        ⟨b, ⟨a, c⟩⟩ by simp [appendixOverlapMap, ht]]
    simp [appendixOverlapTripleTerm, appendixSwapPair, Equiv.swap_comm]

lemma appendixOverlapFactorizationSum_eq_tripleSum (N : ℕ) :
    appendixOverlapFactorizationSum N =
      ∑ z ∈ appendixOverlapTriples N, appendixOverlapTripleTerm z := by
  unfold appendixOverlapFactorizationSum
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun z _ => appendixOverlapMap z)
    (fun z _ => appendixOverlapInv z) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    exact appendixOverlapMap_mem hz
  · intro z hz
    exact appendixOverlapInv_mem hz
  · intro z hz
    simpa using appendixOverlapInv_map hz
  · intro z hz
    simpa using appendixOverlapMap_inv hz
  · intro z hz
    exact appendixOverlapTerm_map hz

lemma appendixOverlapTripleSum_eq_threeCyclePointSum (N : ℕ) :
    (∑ z ∈ appendixOverlapTriples N, appendixOverlapTripleTerm z) =
      ∑ z ∈ appendixThreeCyclePointSet N,
        MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) z.1 := by
  unfold appendixOverlapTriples appendixThreeCyclePointSet
  refine Finset.sum_bij' (fun z _ => appendixThreeCycleMap z)
    (fun z _ => appendixThreeCycleMapInv z) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    exact appendixThreeCycleMap_mem hz
  · intro z hz
    exact appendixThreeCycleMapInv_mem hz
  · intro z hz
    simpa using appendixThreeCycleMap_inv hz
  · intro z hz
    simpa using appendixThreeCycleMapInv_map hz
  · intro z hz
    rfl

lemma appendixOverlapFactorizationSum_eq_threeCycleClassSum (N : ℕ) :
    appendixOverlapFactorizationSum N =
      (3 : ℂ) • appendixThreeCycleClassSum N := by
  rw [appendixOverlapFactorizationSum_eq_tripleSum,
    appendixOverlapTripleSum_eq_threeCyclePointSum,
    appendixThreeCyclePointSum_eq_classSum]

/-- The normalized shared-support factorization sum is exactly the 3-cycle class sum. -/
lemma appendixThreeCycleFactorizationSum_eq_classSum (N : ℕ) :
    appendixThreeCycleFactorizationSum N = appendixThreeCycleClassSum N := by
  unfold appendixThreeCycleFactorizationSum
  rw [appendixOverlapFactorizationSum_eq_threeCycleClassSum]
  module

lemma appendixDoubleTranspositionFactorPointSum_eq_classSum (N : ℕ) :
    (∑ z ∈ appendixDoubleTranspositionFactorSet N,
      MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) z.1) =
        (2 : ℂ) • appendixDoubleTranspositionClassSum N := by
  unfold appendixDoubleTranspositionFactorSet
  rw [Finset.sum_sigma]
  calc
    (∑ g ∈ appendixDoubleTranspositionClassSupport N,
        ∑ p ∈ (appendixTranspositionPairs N).filter
          (fun p => appendixSwapPair p ∈ g.cycleFactorsFinset),
          MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) g) =
      ∑ g ∈ appendixDoubleTranspositionClassSupport N,
        ((appendixTranspositionPairs N).filter
          (fun p => appendixSwapPair p ∈ g.cycleFactorsFinset)).card •
            MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) g := by
        apply Finset.sum_congr rfl
        intro g hg
        rw [Finset.sum_const]
    _ = ∑ g ∈ appendixDoubleTranspositionClassSupport N,
        (2 : ℂ) • MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) g := by
      apply Finset.sum_congr rfl
      intro g hg
      have hg22 : g.cycleType = ({2, 2} : Multiset ℕ) := by
        simpa [appendixDoubleTranspositionClassSupport] using hg
      have hcard := appendixDoubleTranspositionFactorSet_card hg22
      have hcycles := appendixDoubleTranspositionCycleFactors_card hg22
      rw [hcard, hcycles]
      exact (Nat.cast_smul_eq_nsmul ℂ 2
        (MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) g)).symm
    _ = (2 : ℂ) •
        ∑ g ∈ appendixDoubleTranspositionClassSupport N,
          MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) g := by
      rw [Finset.smul_sum]
    _ = (2 : ℂ) • appendixDoubleTranspositionClassSum N := by
      rfl

lemma appendixDisjointFactorizationSum_eq_doubleTranspositionClassSum (N : ℕ) :
    appendixDisjointFactorizationSum N =
      (2 : ℂ) • appendixDoubleTranspositionClassSum N := by
  rw [appendixDisjointFactorizationSum_eq_factorPointSum,
    appendixDoubleTranspositionFactorPointSum_eq_classSum]

/-- The normalized disjoint-support factorization sum is exactly the `(2, 2)` class sum. -/
lemma appendixDoubleTranspositionFactorizationSum_eq_classSum (N : ℕ) :
    appendixDoubleTranspositionFactorizationSum N =
      appendixDoubleTranspositionClassSum N := by
  unfold appendixDoubleTranspositionFactorizationSum
  rw [appendixDisjointFactorizationSum_eq_doubleTranspositionClassSum]
  module

/-- The square of the transposition class sum, grouped by cycle type. -/
theorem transpositionClassSum_sq (N : ℕ) :
    transpositionClassSum N ^ 2 =
      (appendixTranspositionPairs N).card •
          (1 : MonoidAlgebra ℂ (Equiv.Perm (Fin N))) +
        (3 : ℂ) • appendixThreeCycleClassSum N +
        (2 : ℂ) • appendixDoubleTranspositionClassSum N := by
  rw [appendixTranspositionSquare_partition,
    appendixThreeCycleFactorizationSum_eq_classSum,
    appendixDoubleTranspositionFactorizationSum_eq_classSum, map_one]

end

end Slice.BKM.Exact
