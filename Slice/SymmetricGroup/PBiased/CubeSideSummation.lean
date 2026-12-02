import Slice.SymmetricGroup.PBiased.Lift
import Slice.SymmetricGroup.PBiased.AnalyticInfluence

/-!
# Exact level-mass reindexing for analytic influences

A pair of ordered `k`-tuples splits uniquely into a pair of `s`-prefixes and a pair of
`(k - s)`-tails disjoint from them, so the fixed-prefix remainder type
`orderedTuplePairRemainder` is exactly the prefix–tail decomposition of a full ordered tuple pair.
This file proves that bijection (`orderedTuplePairSplitEquiv`) and the resulting level-mass identity
`sum_permAnalyticInfluenceLayer_eq_pow_mul_full_mass`, used in the cube-side summation of the
Keevash–Lifshitz–Long–Minzer (KLLM) fourth-moment argument.
-/

namespace Slice.SymmetricGroup

open UniqueGames.RichGames
open Finset
open scoped BigOperators

noncomputable section

/-! ## Splitting and appending ordered tuples -/

/-- The first `s` entries of an ordered `k`-tuple, for `s ≤ k`. -/
def orderedTuplePrefixPart {s k n : ℕ} (hsk : s ≤ k)
    (S : OrderedTuple k n) : OrderedTuple s n := by
  let h := Nat.add_sub_of_le hsk
  exact ⟨fun i => S.1 (Fin.cast h (Fin.castAdd (k - s) i)),
    S.2.comp ((Fin.cast_injective h).comp (Fin.castAdd_injective s (k - s)))⟩

/-- The last `k - s` entries of an ordered `k`-tuple, for `s ≤ k`. -/
def orderedTupleSuffixPart {s k n : ℕ} (hsk : s ≤ k)
    (S : OrderedTuple k n) : OrderedTuple (k - s) n := by
  let h := Nat.add_sub_of_le hsk
  exact ⟨fun j => S.1 (Fin.cast h (Fin.natAdd s j)),
    S.2.comp ((Fin.cast_injective h).comp (Fin.natAdd_injective (k - s) s))⟩

theorem orderedTuplePrefixSuffix_append {s k n : ℕ} (hsk : s ≤ k)
    (S : OrderedTuple k n) :
    orderedTupleAppendAt (Nat.add_sub_of_le hsk)
        (orderedTuplePrefixPart hsk S) (orderedTupleSuffixPart hsk S)
        (by
          intro i j h
          have hvals :
              S.1 (Fin.cast (Nat.add_sub_of_le hsk) (Fin.castAdd (k - s) i)) =
                S.1 (Fin.cast (Nat.add_sub_of_le hsk) (Fin.natAdd s j)) := by
            simpa [orderedTuplePrefixPart, orderedTupleSuffixPart] using h
          have hidx :
              Fin.cast (Nat.add_sub_of_le hsk) (Fin.castAdd (k - s) i) =
                Fin.cast (Nat.add_sub_of_le hsk) (Fin.natAdd s j) := S.2 hvals
          have hidx' := (Fin.cast_injective (Nat.add_sub_of_le hsk)) hidx
          have hval := congrArg Fin.val hidx'
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
          omega) = S := by
  apply Subtype.ext
  funext x
  let h := Nat.add_sub_of_le hsk
  let y := Fin.cast h.symm x
  have hx : x = Fin.cast h y := by simp [y]
  rw [hx]
  simp only [orderedTupleAppendAt, orderedTupleCast, orderedTupleAppend, Function.comp_apply]
  refine Fin.addCases ?_ ?_ y
  · intro i
    have hcast :
        Fin.cast h.symm (Fin.cast h (Fin.castAdd (k - s) i)) =
          Fin.castAdd (k - s) i := by simp
    rw [hcast, Fin.append_left]
    rfl
  · intro j
    have hcast :
        Fin.cast h.symm (Fin.cast h (Fin.natAdd s j)) =
          Fin.natAdd s j := by simp
    rw [hcast, Fin.append_right]
    rfl

theorem orderedTuplePrefixPart_append {s k n : ℕ} (hsk : s ≤ k)
    (R : OrderedTuple s n) (T : OrderedTuple (k - s) n)
    (hRT : ∀ a b, R.1 a ≠ T.1 b) :
    orderedTuplePrefixPart hsk (orderedTupleAppendAt (Nat.add_sub_of_le hsk) R T hRT) = R := by
  apply Subtype.ext
  funext i
  simp [orderedTuplePrefixPart, orderedTupleAppendAt, orderedTupleCast,
    orderedTupleAppend]

theorem orderedTupleSuffixPart_append {s k n : ℕ} (hsk : s ≤ k)
    (R : OrderedTuple s n) (T : OrderedTuple (k - s) n)
    (hRT : ∀ a b, R.1 a ≠ T.1 b) :
    orderedTupleSuffixPart hsk (orderedTupleAppendAt (Nat.add_sub_of_le hsk) R T hRT) = T := by
  apply Subtype.ext
  funext j
  simp [orderedTupleSuffixPart, orderedTupleAppendAt, orderedTupleCast,
    orderedTupleAppend]

theorem heq_orderedTuplePairSigma_of_values {s m n : ℕ}
    {R₁ R₂ V₁ V₂ : OrderedTuple s n}
    (hR : R₁ = R₂) (hV : V₁ = V₂)
    {IJ₁ : orderedTuplePairRemainder (m := m) R₁ V₁}
    {IJ₂ : orderedTuplePairRemainder (m := m) R₂ V₂}
    (hsource : IJ₁.1.1 = IJ₂.1.1) (htarget : IJ₁.1.2 = IJ₂.1.2) :
    HEq
      (⟨R₁, ⟨V₁, IJ₁⟩⟩ :
        Σ R : OrderedTuple s n, Σ V : OrderedTuple s n,
          orderedTuplePairRemainder (m := m) R V)
      (⟨R₂, ⟨V₂, IJ₂⟩⟩ :
        Σ R : OrderedTuple s n, Σ V : OrderedTuple s n,
          orderedTuplePairRemainder (m := m) R V) := by
  cases hR
  cases hV
  apply heq_of_eq
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Subtype.ext
      apply Prod.ext
      · exact hsource
      · exact htarget

/-- Splitting a pair of ordered `k`-tuples into source/target `s`-prefixes and the disjoint
`(k - s)`-tails is a bijection; the forward map appends the tails to the prefixes. -/
def orderedTuplePairSplitEquiv {s k n : ℕ} (hsk : s ≤ k) :
    (Σ R : OrderedTuple s n, Σ V : OrderedTuple s n,
      orderedTuplePairRemainder (m := k - s) R V) ≃
      (OrderedTuple k n × OrderedTuple k n) where
  toFun x := orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk)
    x.1 x.2.1 x.2.2
  invFun ST :=
    ⟨orderedTuplePrefixPart hsk ST.1,
      orderedTuplePrefixPart hsk ST.2,
      ⟨(orderedTupleSuffixPart hsk ST.1, orderedTupleSuffixPart hsk ST.2), by
        constructor
        · intro i j hij
          have hvals :
              ST.1.1 (Fin.cast (Nat.add_sub_of_le hsk) (Fin.castAdd (k - s) i)) =
                ST.1.1 (Fin.cast (Nat.add_sub_of_le hsk) (Fin.natAdd s j)) := by
            simpa [orderedTuplePrefixPart, orderedTupleSuffixPart] using hij
          have hidx := ST.1.2 hvals
          have hidx' := (Fin.cast_injective (Nat.add_sub_of_le hsk)) hidx
          have hval := congrArg Fin.val hidx'
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
          omega
        · intro i j hij
          have hvals :
              ST.2.1 (Fin.cast (Nat.add_sub_of_le hsk) (Fin.castAdd (k - s) i)) =
                ST.2.1 (Fin.cast (Nat.add_sub_of_le hsk) (Fin.natAdd s j)) := by
            simpa [orderedTuplePrefixPart, orderedTupleSuffixPart] using hij
          have hidx := ST.2.2 hvals
          have hidx' := (Fin.cast_injective (Nat.add_sub_of_le hsk)) hidx
          have hval := congrArg Fin.val hidx'
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
          omega⟩⟩
  left_inv := by
    rintro ⟨R, V, IJ⟩
    have hR := orderedTuplePrefixPart_append hsk R IJ.1.1 IJ.2.1
    have hV := orderedTuplePrefixPart_append hsk V IJ.1.2 IJ.2.2
    have hIR := orderedTupleSuffixPart_append hsk R IJ.1.1 IJ.2.1
    have hIV := orderedTupleSuffixPart_append hsk V IJ.1.2 IJ.2.2
    simp only [orderedTuplePairRemainderAppend]
    apply eq_of_heq
    apply heq_orderedTuplePairSigma_of_values
      (m := k - s)
      (R₁ := orderedTuplePrefixPart hsk
        (orderedTupleAppendAt (Nat.add_sub_of_le hsk) R IJ.1.1 IJ.2.1))
      (R₂ := R)
      (V₁ := orderedTuplePrefixPart hsk
        (orderedTupleAppendAt (Nat.add_sub_of_le hsk) V IJ.1.2 IJ.2.2))
      (V₂ := V) hR hV
    · exact hIR
    · exact hIV
  right_inv := by
    intro ST
    apply Prod.ext
    · exact orderedTuplePrefixSuffix_append hsk ST.1
    · exact orderedTuplePrefixSuffix_append hsk ST.2

/-! ## The exact level-mass identity -/

/-- Summing the degree-`k` analytic-influence layer over all prefix pairs `(R, V)` of length `s`
recovers the full squared coefficient mass up to the factor `n^s · (k!)² / n^k`. -/
theorem sum_permAnalyticInfluenceLayer_eq_pow_mul_full_mass
    {s k n : ℕ} (hsk : s ≤ k) (hn : 2 ≤ n)
    (a : OrderedTuple k n → OrderedTuple k n → ℝ) :
    (∑ R : OrderedTuple s n, ∑ V : OrderedTuple s n,
      permAnalyticInfluenceLayer hsk a R V) =
      (n : ℝ) ^ s * ((Nat.factorial k : ℝ) ^ 2 / (n : ℝ) ^ k) *
        ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n, (a S T) ^ 2 := by
  classical
  let h := Nat.add_sub_of_le hsk
  let φ : OrderedTuple k n × OrderedTuple k n → ℝ := fun ST => (a ST.1 ST.2) ^ 2
  have hsum_reindex :
      (∑ R : OrderedTuple s n, ∑ V : OrderedTuple s n,
        ∑ IJ : orderedTuplePairRemainder (m := k - s) R V,
          φ (orderedTuplePairRemainderAppend h R V IJ)) =
        ∑ ST : OrderedTuple k n × OrderedTuple k n, φ ST := by
    let e := orderedTuplePairSplitEquiv (s := s) (k := k) (n := n) hsk
    have he := Fintype.sum_equiv e
      (fun x => φ (e x)) (fun ST => φ ST) (fun x => rfl)
    calc
      (∑ R : OrderedTuple s n, ∑ V : OrderedTuple s n,
          ∑ IJ : orderedTuplePairRemainder (m := k - s) R V,
            φ (orderedTuplePairRemainderAppend h R V IJ)) =
          ∑ x : (Σ R : OrderedTuple s n, Σ V : OrderedTuple s n,
            orderedTuplePairRemainder (m := k - s) R V), φ (e x) := by
            simp [e, orderedTuplePairSplitEquiv, Fintype.sum_sigma]
      _ = ∑ ST : OrderedTuple k n × OrderedTuple k n, φ ST := he
  unfold permAnalyticInfluenceLayer
  calc
    (∑ R : OrderedTuple s n, ∑ V : OrderedTuple s n,
        (Nat.factorial k : ℝ) ^ 2 / (n : ℝ) ^ (k - s) *
          ∑ IJ : orderedTuplePairRemainder (m := k - s) R V,
            φ (orderedTuplePairRemainderAppend h R V IJ)) =
        (Nat.factorial k : ℝ) ^ 2 / (n : ℝ) ^ (k - s) *
          ∑ R : OrderedTuple s n, ∑ V : OrderedTuple s n,
            ∑ IJ : orderedTuplePairRemainder (m := k - s) R V,
              φ (orderedTuplePairRemainderAppend h R V IJ) := by
          rw [Finset.mul_sum]
          simp_rw [Finset.mul_sum]
    _ = (Nat.factorial k : ℝ) ^ 2 / (n : ℝ) ^ (k - s) *
          ∑ ST : OrderedTuple k n × OrderedTuple k n, φ ST := by
          rw [hsum_reindex]
    _ = (n : ℝ) ^ s * ((Nat.factorial k : ℝ) ^ 2 / (n : ℝ) ^ k) *
          ∑ ST : OrderedTuple k n × OrderedTuple k n, φ ST := by
          have hnzero : (n : ℝ) ^ (k - s) ≠ 0 := by
            have hnR : (0 : ℝ) < n := by positivity
            exact ne_of_gt (pow_pos hnR _)
          have hsplit : (n : ℝ) ^ k = (n : ℝ) ^ s * (n : ℝ) ^ (k - s) := by
            rw [← pow_add, Nat.add_sub_of_le hsk]
          have hnk : (n : ℝ) ^ k ≠ 0 := by
            have hnR : (0 : ℝ) < n := by positivity
            exact ne_of_gt (pow_pos hnR _)
          rw [hsplit]
          field_simp [hnzero, hnk]
    _ = (n : ℝ) ^ s * ((Nat.factorial k : ℝ) ^ 2 / (n : ℝ) ^ k) *
          ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n, φ (S, T) := by
          rw [Fintype.sum_prod_type]
    _ = (n : ℝ) ^ s * ((Nat.factorial k : ℝ) ^ 2 / (n : ℝ) ^ k) *
          ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n, (a S T) ^ 2 := by
          rfl

end
end Slice.SymmetricGroup
