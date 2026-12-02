import Slice.SymmetricGroup.CoefficientRestriction

/-!
# Counting placements of a shared prefix in coefficient sums

For ordered tuples `R V : OrderedTuple s n` and `s ≤ k`, the pairs `(S, T)` of ordered
`k`-tuples whose pair support contains that of `(R, V)` are in bijection with pairs of an
embedding `Fin s ↪ Fin k` (where the prefix sits) and a remainder pair of `(k - s)`-tuples
(`orderedTuplePrefixPairEquiv`). Consequently, for a coordinate-symmetric real coefficient
array `a`, the sum of `a S T` over such pairs is `k.descFactorial s` times the sum over remainder
pairs (`sum_pairSupport_subset_eq_descFactorial_append`), and equals that factor times the sum
of the restricted array `coefficientRestriction a R V`
(`sum_pairSupport_subset_eq_descFactorial_restriction`). The last theorem applies this to two
coefficient pairs at once. These counting identities are used to compare coefficient arrays with
their restrictions in the Gram-matrix estimates for hypercontractivity on `S_n`.
-/

namespace Slice.SymmetricGroup

open Finset
open scoped BigOperators

noncomputable section

/-- The map sending a pair `(S, T)` whose pair support contains that of `(R, V)` to its prefix
embedding and remainder pair is surjective. -/
theorem orderedTuplePrefixPair_map_surjective {s k n : ℕ} (hsk : s≤k)
    (R V : OrderedTuple s n) :
    Function.Surjective (fun ST : orderedTuplePairPrefixFiber (k := k) R V =>
      (orderedTuplePrefixEmbedding R V ST.val ST.property,
        orderedTuplePrefixRemainderPair R V ST.val ST.property)) := by
  rintro ⟨e,IJ⟩
  let σ := orderedTupleEmbeddingExtendPerm hsk e
  let A := orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ
  let S := orderedTupleReindex σ.symm A.1
  let T := orderedTupleReindex σ.symm A.2
  have hpre (i : Fin s) :
      σ (finCongr (Nat.add_sub_of_le hsk) (Fin.castAdd (k-s) i)) = e i := by
    simpa only [σ,Fin.append_left] using
      orderedTupleEmbeddingExtendPerm_apply hsk e (Fin.castAdd (k-s) i)
  have htail (j : Fin (k-s)) :
      σ (finCongr (Nat.add_sub_of_le hsk) (Fin.natAdd s j)) =
        orderedTupleEmbeddingComplement e j := by
    simpa only [σ,Fin.append_right] using
      orderedTupleEmbeddingExtendPerm_apply hsk e (Fin.natAdd s j)
  have hsp (i : Fin s) : S.val (e i) = R.val i := by
    have hinv := congrArg σ.symm (hpre i)
    simp only [σ.symm_apply_apply] at hinv
    dsimp only [S,orderedTupleReindex,Function.comp_apply]
    rw [← hinv]
    simp [A,orderedTuplePairRemainderAppend,orderedTupleAppendAt,orderedTupleCast,orderedTupleAppend]
  have htp (i : Fin s) : T.val (e i) = V.val i := by
    have hinv := congrArg σ.symm (hpre i)
    simp only [σ.symm_apply_apply] at hinv
    dsimp only [T,orderedTupleReindex,Function.comp_apply]
    rw [← hinv]
    simp [A,orderedTuplePairRemainderAppend,orderedTupleAppendAt,orderedTupleCast,orderedTupleAppend]
  have hQ : orderedTuplePairSupport R V ⊆ orderedTuplePairSupport S T := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact mem_image.mpr ⟨e i,mem_univ _,by rw [hsp,htp]⟩
  let ST : orderedTuplePairPrefixFiber (k := k) R V := ⟨(S,T),hQ⟩
  have he : orderedTuplePrefixEmbedding R V ST.val ST.property = e := by
    apply Function.Embedding.ext
    intro i
    apply S.property
    have h := orderedTuplePrefixEmbedding_pair_eq R V ST.val ST.property i
    have hh := congrArg Prod.fst ((finProdFinEquiv (m := n) (n := n)).injective h)
    exact hh.trans (hsp i).symm
  have hrem : orderedTuplePrefixRemainderPair R V ST.val ST.property = IJ := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      funext j
      rw [orderedTuplePrefixRemainderPair_source_apply,he]
      have hinv := congrArg σ.symm (htail j)
      simp only [σ.symm_apply_apply] at hinv
      change S.val (orderedTupleEmbeddingComplement e j) = IJ.val.1.val j
      dsimp only [S,orderedTupleReindex,Function.comp_apply]
      rw [← hinv]
      simp [A,orderedTuplePairRemainderAppend,orderedTupleAppendAt,orderedTupleCast,orderedTupleAppend]
    · apply Subtype.ext
      funext j
      rw [orderedTuplePrefixRemainderPair_target_apply,he]
      have hinv := congrArg σ.symm (htail j)
      simp only [σ.symm_apply_apply] at hinv
      change T.val (orderedTupleEmbeddingComplement e j) = IJ.val.2.val j
      dsimp only [T,orderedTupleReindex,Function.comp_apply]
      rw [← hinv]
      simp [A,orderedTuplePairRemainderAppend,orderedTupleAppendAt,orderedTupleCast,orderedTupleAppend]
  exact ⟨ST,Prod.ext he hrem⟩

/-- For `s ≤ k`, pairs `(S, T)` of ordered `k`-tuples whose pair support contains that of
`(R, V)` are equivalent to an embedding `Fin s ↪ Fin k` (the positions of the prefix) together
with a remainder pair of `(k - s)`-tuples. -/
def orderedTuplePrefixPairEquiv {s k n : ℕ} (hsk : s≤k) (R V : OrderedTuple s n) :
    orderedTuplePairPrefixFiber (k := k) R V ≃
      (Fin s ↪ Fin k) × orderedTuplePairRemainder (m := k-s) R V :=
  Equiv.ofBijective
    (fun ST => (orderedTuplePrefixEmbedding R V ST.val ST.property,
      orderedTuplePrefixRemainderPair R V ST.val ST.property))
    ⟨orderedTuplePrefixPair_map_injective hsk R V,
      orderedTuplePrefixPair_map_surjective hsk R V⟩

/-- For a coordinate-symmetric real coefficient array `a` (no sign assumption), the sum of
`a S T` over pairs whose pair support contains that of `(R, V)` equals `k.descFactorial s` times
the sum of `a` over the pairs obtained by appending a remainder pair to `(R, V)`. -/
theorem sum_pairSupport_subset_eq_descFactorial_append {s k n : ℕ} (hsk : s≤k)
    (a : CoefficientArray k n) (ha : IsCoordinateSymmetric a) (R V : OrderedTuple s n) :
    (∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
      if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport S T then a S T else 0) =
      (k.descFactorial s : ℝ) *
        ∑ IJ : orderedTuplePairRemainder (m := k-s) R V,
          a (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).1
            (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).2 := by
  classical
  let f : orderedTuplePairPrefixFiber (k := k) R V → ℝ := fun ST => a ST.val.1 ST.val.2
  let g : (Fin s ↪ Fin k) × orderedTuplePairRemainder (m := k-s) R V → ℝ := fun y =>
    a (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V y.2).1
      (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V y.2).2
  have hsource :
      (∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
        if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport S T then a S T else 0) =
      ∑ ST : orderedTuplePairPrefixFiber (k := k) R V, f ST := by
    rw [← Fintype.sum_prod_type'
      (fun S T : OrderedTuple k n =>
        if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport S T then a S T else 0)]
    rw [← sum_filter]
    exact sum_subtype
      (p := fun ST : OrderedTuple k n × OrderedTuple k n =>
        orderedTuplePairSupport R V ⊆ orderedTuplePairSupport ST.1 ST.2)
      (univ.filter (fun ST : OrderedTuple k n × OrderedTuple k n =>
        orderedTuplePairSupport R V ⊆ orderedTuplePairSupport ST.1 ST.2))
      (by intro ST; simp) (fun ST => a ST.1 ST.2)
  have hvalue (ST : orderedTuplePairPrefixFiber (k := k) R V) :
      f ST = g (orderedTuplePrefixPairEquiv hsk R V ST) := by
    have hsym := ha
      (orderedTupleEmbeddingExtendPerm hsk (orderedTuplePrefixEmbedding R V ST.val ST.property))
      ST.val.1 ST.val.2
    rw [orderedTuplePrefixRemainderPair_source_canonical hsk R V ST.val ST.property,
      orderedTuplePrefixRemainderPair_target_canonical hsk R V ST.val ST.property] at hsym
    exact hsym.symm
  rw [hsource]
  calc
    _ = ∑ ST : orderedTuplePairPrefixFiber (k := k) R V,
        g (orderedTuplePrefixPairEquiv hsk R V ST) := sum_congr rfl (fun ST _ => hvalue ST)
    _ = ∑ y, g y := (orderedTuplePrefixPairEquiv hsk R V).sum_comp g
    _ = (Fintype.card (Fin s ↪ Fin k) : ℝ) *
        ∑ IJ : orderedTuplePairRemainder (m := k-s) R V,
          a (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).1
            (orderedTuplePairRemainderAppend (Nat.add_sub_of_le hsk) R V IJ).2 := by
      rw [Fintype.sum_prod_type]
      simp only [g,sum_const,card_univ,nsmul_eq_mul]
    _ = _ := by rw [Fintype.card_embedding_eq]; simp only [Fintype.card_fin]

/-- For a coordinate-symmetric real coefficient array `a` on `(s+t)`-tuples, the sum of `a S T`
over pairs whose pair support contains that of `(R, V)` equals `(s+t).descFactorial s` times the
sum of the restricted array `coefficientRestriction a R V` over all pairs of `t`-tuples in
`Fin (n - s)`. -/
theorem sum_pairSupport_subset_eq_descFactorial_restriction {s t n : ℕ}
    (a : CoefficientArray (s+t) n) (ha : IsCoordinateSymmetric a) (R V : OrderedTuple s n) :
    (∑ S : OrderedTuple (s+t) n, ∑ T : OrderedTuple (s+t) n,
      if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport S T then a S T else 0) =
    ((s+t).descFactorial s : ℝ) *
      ∑ I : OrderedTuple t (n-s), ∑ J : OrderedTuple t (n-s), coefficientRestriction a R V I J := by
  classical
  have h := sum_pairSupport_subset_eq_descFactorial_append (Nat.le_add_right s t) a ha R V
  have htransport (m : ℕ) (hm : m=t) (hkm : s+m=s+t) :
      (∑ IJ : orderedTuplePairRemainder (m := m) R V,
        a (orderedTuplePairRemainderAppend hkm R V IJ).1
          (orderedTuplePairRemainderAppend hkm R V IJ).2) =
      ∑ IJ : orderedTuplePairRemainder (m := t) R V,
        a (orderedTuplePairRemainderAppend rfl R V IJ).1
          (orderedTuplePairRemainderAppend rfl R V IJ).2 := by
    subst m
    rfl
  rw [htransport (s+t-s) (Nat.add_sub_cancel_left s t)
    (Nat.add_sub_of_le (Nat.le_add_right s t))] at h
  refine h.trans ?_
  congr 1
  have heq := (coefficientRestrictionRemainderEquiv (t := t) R V).sum_comp
    (fun IJ => a (orderedTuplePairRemainderAppend rfl R V IJ).1
      (orderedTuplePairRemainderAppend rfl R V IJ).2)
  simp only [Fintype.sum_prod_type] at heq
  simp_rw [coefficientRestrictionRemainderEquiv_append] at heq
  exact heq.symm

/-- The restriction identity for two coefficient pairs at once: if `G S T U W` is invariant under
simultaneous reindexing of `(S, T)` and, separately, of `(U, W)`, then the double sum over pairs
whose supports both contain that of `(R, V)` equals `(s+t).descFactorial s * (s+u).descFactorial s`
times the sum over `I J : OrderedTuple t (n-s)` and `U W : OrderedTuple u (n-s)` of `G` at the
restricted tuples `coefficientRestrictionTuple R I`, `coefficientRestrictionTuple V J`,
`coefficientRestrictionTuple R U` and `coefficientRestrictionTuple V W`. -/
theorem sum_pairSupport_joint_prefix_reindex {s t u n : ℕ}
    (G : OrderedTuple (s+t) n → OrderedTuple (s+t) n →
      OrderedTuple (s+u) n → OrderedTuple (s+u) n → ℝ)
    (hleft : ∀ σ S T U W, G (orderedTupleReindex σ S) (orderedTupleReindex σ T) U W = G S T U W)
    (hright : ∀ σ S T U W, G S T (orderedTupleReindex σ U) (orderedTupleReindex σ W) = G S T U W)
    (R V : OrderedTuple s n) :
    (∑ S : OrderedTuple (s+t) n, ∑ T : OrderedTuple (s+t) n,
      if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport S T then
        ∑ U : OrderedTuple (s+u) n, ∑ W : OrderedTuple (s+u) n,
          if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport U W then G S T U W else 0
      else 0) =
    ((s+t).descFactorial s : ℝ) * ((s+u).descFactorial s : ℝ) *
      ∑ I : OrderedTuple t (n-s), ∑ J : OrderedTuple t (n-s),
        ∑ U : OrderedTuple u (n-s), ∑ W : OrderedTuple u (n-s),
          G (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J)
            (coefficientRestrictionTuple R U) (coefficientRestrictionTuple V W) := by
  classical
  let f : CoefficientArray (s+t) n := fun S T =>
    ∑ U : OrderedTuple (s+u) n, ∑ W : OrderedTuple (s+u) n,
      if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport U W then G S T U W else 0
  have hf : IsCoordinateSymmetric f := by
    intro σ S T
    dsimp only [f]
    apply sum_congr rfl
    intro U hU
    apply sum_congr rfl
    intro W hW
    rw [hleft σ S T U W]
  have h := sum_pairSupport_subset_eq_descFactorial_restriction f hf R V
  refine h.trans ?_
  unfold coefficientRestriction
  have hpoint (I J : OrderedTuple t (n-s)) :
      f (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J) =
        ((s+u).descFactorial s : ℝ) *
          ∑ U : OrderedTuple u (n-s), ∑ W : OrderedTuple u (n-s),
            G (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J)
              (coefficientRestrictionTuple R U) (coefficientRestrictionTuple V W) := by
    exact sum_pairSupport_subset_eq_descFactorial_restriction
      (G (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J))
      (fun σ U W => hright σ _ _ U W) R V
  simp_rw [hpoint]
  simp only [mul_sum,mul_assoc]

end
end Slice.SymmetricGroup
