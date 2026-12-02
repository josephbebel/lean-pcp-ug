import Slice.LowDegreeTest.ReverseCombinatorics
import Slice.YoungBasis.TopSetBallot
import Slice.Complement
import Mathlib.Data.Finset.Slice

/-!
# The Anstee–Rónyai–Sali basis of functions on the slice

TR26-152 (Proposition 2.10) uses the monomial basis of Anstee, Rónyai and Sali [ARS02] for
functions on the slice `Slice n k` with values in an abelian group: the monomials indexed by
supports of size at most `min k (n - k)` with the suffix ballot property (`ars02Supports`). The
main result is `ars02EvaluationHom_bijective`: every function on the slice is a unique
combination of these monomials. The proof is a recursion on the first coordinate together with
complementation of the slice.
-/

namespace Slice.LowDegreeTest

open Gaussian
-- Decidability that instance resolution cannot supply (`def`-wrapped predicates, `match`
-- scrutinees, subtypes cut out by equations).  `open scoped Classical` supplies
-- `Classical.propDecidable` at *low* priority (real instances still win) and, being an `open`,
-- it does not escape this file.
open scoped Classical

/-! ### The ARS02 support family

The paper's monomial basis is indexed by supports of bounded size with the
suffix ballot property.  The reverse-coordinate lemmas of `ReverseCombinatorics` turn
that suffix condition into `Slice.ballotCondition`; the lemmas below record the
downward-closed part of the ARS02 statement before the algebraic basis step.
-/

/-- `S ⊆ Fin n` is an ARS02 support for the slice `Slice n k`: it has at most `min k (n - k)`
elements and satisfies the suffix ballot condition `suffixBallotCondition`. -/
def ars02Support {n k : ℕ} (S : Finset (Fin n)) : Prop :=
  S.card ≤ min k (n - k) ∧ suffixBallotCondition S

/-- The finite family of ARS02 supports for `Slice n k` (see `ars02Support`). -/
noncomputable def ars02Supports (n k : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (ars02Support (n := n) (k := k))

/-- The subsets of `Fin n` of size exactly `d` satisfying the suffix ballot condition. -/
noncomputable def ars02SupportsOfCard (n d : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S => S.card = d ∧ suffixBallotCondition S)

@[simp] lemma mem_ars02Supports_iff {n k : ℕ} (S : Finset (Fin n)) :
    S ∈ ars02Supports n k ↔ ars02Support (n := n) (k := k) S := by
  simp [ars02Supports]

lemma ars02Support_param_compl {n k : ℕ} (hkn : k ≤ n) (S : Finset (Fin n)) :
    ars02Support (n := n) (k := n - k) S ↔ ars02Support (n := n) (k := k) S := by
  simp [ars02Support, Nat.sub_sub_self hkn, min_comm]

lemma prefixCount_mono_of_subset {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B)
    (i : ℕ) : prefixCount A i ≤ prefixCount B i := by
  unfold prefixCount
  apply Finset.card_le_card
  intro v hv
  have hv' := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨hAB hv'.1, hv'.2⟩

lemma suffixBallotCondition_mono {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B)
    (hB : suffixBallotCondition B) : suffixBallotCondition A := by
  intro i hi
  have hrev : reverseFinset A ⊆ reverseFinset B := by
    intro v hv
    rw [mem_reverseFinset] at hv ⊢
    exact hAB hv
  have hcount := prefixCount_mono_of_subset hrev i
  have hballot := hB i hi
  exact (Nat.mul_le_mul_left 2 hcount).trans hballot

lemma ars02Support_mono {n k : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B)
    (hB : ars02Support (n := n) (k := k) B) :
    ars02Support (n := n) (k := k) A := by
  constructor
  · exact (Finset.card_le_card hAB).trans hB.1
  · exact suffixBallotCondition_mono hAB hB.2

lemma ars02Supports_downward_closed {n k : ℕ} {A B : Finset (Fin n)}
    (hB : B ∈ ars02Supports n k) (hAB : A ⊆ B) :
    A ∈ ars02Supports n k := by
  rw [mem_ars02Supports_iff] at hB ⊢
  exact ars02Support_mono hAB hB

lemma signed_powerset_sum {α G : Type*} [DecidableEq α] [AddCommGroup G]
    (U : Finset α) (c : G) :
    U.powerset.sum (fun T => if Even T.card then c else -c) =
      if U = ∅ then c else 0 := by
  have hsign : ∀ T : Finset α,
      (if Even T.card then c else -c) = ((-1 : ℤ) ^ T.card) • c := by
    intro T
    by_cases he : Even T.card
    · rw [ite_eq_left he, he.neg_one_pow]
      simp
    · have ho : Odd T.card := Nat.not_even_iff_odd.mp he
      rw [ite_eq_right he, ho.neg_one_pow]
      simp
  calc
    U.powerset.sum (fun T => if Even T.card then c else -c) =
        U.powerset.sum (fun T => ((-1 : ℤ) ^ T.card) • c) := by
      apply Finset.sum_congr rfl
      intro T hT
      exact hsign T
    _ = (U.powerset.sum (fun T => (-1 : ℤ) ^ T.card)) • c := by
      rw [Finset.sum_smul]
    _ = (if U = ∅ then (1 : ℤ) else 0) • c := by
      rw [Finset.sum_powerset_neg_one_pow_card]
    _ = if U = ∅ then c else 0 := by
      by_cases hU : U = ∅ <;> simp [hU]

lemma signed_powerset_disjoint {α G : Type*} [DecidableEq α] [AddCommGroup G]
    (S y : Finset α) (c : G) :
    S.powerset.sum (fun T =>
        if T ⊆ y then (if Even T.card then c else -c) else 0) =
      if Disjoint S y then c else 0 := by
  have hfilter : S.powerset.filter (fun T => T ⊆ y) = (S ∩ y).powerset := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hS, hy⟩ z hz
      exact Finset.mem_inter.mpr ⟨hS hz, hy hz⟩
    · intro h
      exact ⟨Finset.Subset.trans h Finset.inter_subset_left,
        Finset.Subset.trans h Finset.inter_subset_right⟩
  rw [← Finset.sum_filter]
  rw [hfilter]
  rw [signed_powerset_sum]
  simp [Finset.disjoint_iff_inter_eq_empty]

lemma reverseFinset_involutive {n : ℕ} (S : Finset (Fin n)) :
    reverseFinset (reverseFinset S) = S := by
  ext i
  simp

/-- Coordinate reversal `i ↦ n - 1 - i` on subsets of `Fin n`, as an embedding. -/
noncomputable def reverseFinsetEmbedding (n : ℕ) :
    Finset (Fin n) ↪ Finset (Fin n) where
  toFun := reverseFinset
  inj' := by
    intro A B h
    rw [← reverseFinset_involutive A, ← reverseFinset_involutive B, h]

lemma reverseFinsetEmbedding_apply {n : ℕ} (S : Finset (Fin n)) :
    reverseFinsetEmbedding n S = reverseFinset S := rfl

lemma map_ars02SupportsOfCard (n d : ℕ) :
    (ars02SupportsOfCard n d).map (reverseFinsetEmbedding n) =
      Slice.TopSetBallot.ballotSubsets n d := by
  ext B
  rw [Finset.mem_map, Slice.TopSetBallot.mem_ballotSubsets_iff]
  constructor
  · intro h
    obtain ⟨A, hA, hrev⟩ := h
    have hA' : A.card = d ∧ suffixBallotCondition A := by
      simpa [ars02SupportsOfCard] using hA
    rcases hA' with ⟨hcard, hballot⟩
    rw [← hrev]
    rw [reverseFinsetEmbedding_apply]
    exact ⟨by simpa [card_reverseFinset] using hcard, hballot⟩
  · intro hB
    refine ⟨reverseFinset B, ?_, ?_⟩
    · simp only [ars02SupportsOfCard, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · simpa [card_reverseFinset] using hB.1
      · simpa [suffixBallotCondition, reverseFinset_involutive] using hB.2
    · exact reverseFinset_involutive B

lemma card_ars02SupportsOfCard {n d : ℕ} (hdpos : 0 < d) (hd : 2 * d ≤ n) :
    (ars02SupportsOfCard n d).card = Nat.choose n d - Nat.choose n (d - 1) := by
  rw [← Slice.TopSetBallot.card_ballotSubsets_eq_choose_sub_choose hdpos hd]
  rw [← map_ars02SupportsOfCard]
  simp

lemma card_ars02SupportsOfCard_zero (n : ℕ) :
    (ars02SupportsOfCard n 0).card = 1 := by
  have hzero : ars02SupportsOfCard n 0 = {∅} := by
    ext S
    simp [ars02SupportsOfCard]
    intro hS
    subst S
    intro i hi
    simp [reverseFinset, prefixCount]
  rw [hzero]
  simp

lemma sum_card_ars02SupportsOfCard {n m : ℕ} (hm : 2 * m ≤ n) :
    ∑ d ∈ Finset.Iic m, (ars02SupportsOfCard n d).card = Nat.choose n m := by
  rw [← Nat.range_succ_eq_Iic]
  induction m with
  | zero =>
      simp [card_ars02SupportsOfCard_zero]
  | succ m ihm =>
      rw [Finset.sum_range_succ]
      have hm' : 2 * m ≤ n := by omega
      have hlast : 0 < m + 1 := by omega
      have hlast' : 2 * (m + 1) ≤ n := by omega
      rw [card_ars02SupportsOfCard hlast hlast']
      rw [ihm hm']
      have hchoose : Nat.choose n m ≤ Nat.choose n (m + 1) := by
        apply Nat.choose_le_succ_of_lt_half_left
        omega
      have hpred : m + 1 - 1 = m := by omega
      rw [hpred]
      rw [Nat.add_sub_of_le hchoose]

lemma biUnion_ars02SupportsOfCard (n k : ℕ) :
    (Finset.Iic (min k (n - k))).biUnion (ars02SupportsOfCard n) = ars02Supports n k := by
  ext S
  constructor
  · intro hS
    obtain ⟨d, hd, hSd⟩ := Finset.mem_biUnion.mp hS
    have hSd' : S.card = d ∧ suffixBallotCondition S := by
      simpa [ars02SupportsOfCard] using hSd
    rw [mem_ars02Supports_iff]
    exact ⟨by simpa [hSd'.1] using (Finset.mem_Iic.mp hd), hSd'.2⟩
  · intro hS
    rw [mem_ars02Supports_iff] at hS
    refine Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Iic.mpr hS.1, ?_⟩
    simp only [ars02SupportsOfCard, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hS.2

lemma pairwiseDisjoint_ars02SupportsOfCard (n m : ℕ) :
    (Finset.Iic m : Set ℕ).PairwiseDisjoint (ars02SupportsOfCard n) := by
  intro d hd e he hne
  refine Finset.disjoint_left.2 ?_
  intro S hSd hSe
  have hSd' : S.card = d ∧ suffixBallotCondition S := by
    simpa [ars02SupportsOfCard] using hSd
  have hSe' : S.card = e ∧ suffixBallotCondition S := by
    simpa [ars02SupportsOfCard] using hSe
  exact hne (hSd'.1.symm.trans hSe'.1)

lemma card_ars02Supports {n k : ℕ} (hkn : k ≤ n) :
    (ars02Supports n k).card = Nat.choose n (min k (n - k)) := by
  have hm : 2 * min k (n - k) ≤ n := by
    have hm₁ : min k (n - k) ≤ k := min_le_left _ _
    have hm₂ : min k (n - k) ≤ n - k := min_le_right _ _
    omega
  rw [← biUnion_ars02SupportsOfCard]
  rw [Finset.card_biUnion (pairwiseDisjoint_ars02SupportsOfCard n _)]
  exact sum_card_ars02SupportsOfCard hm

lemma card_ars02Supports_eq_slice_card {n k : ℕ} (hkn : k ≤ n) :
    (ars02Supports n k).card = Fintype.card (Slice n k) := by
  rw [card_ars02Supports hkn]
  by_cases h : k ≤ n - k
  · simp [h]
  · have h' : n - k ≤ k := by omega
    simp [min_eq_right h', Nat.choose_symm hkn]

/-! ### First-coordinate transport for the ballot support family

The lower-half ARS02 recursion splits both supports and slice points according
to the first coordinate.  These maps preserve the exact suffix-ballot family;
the additive incidence recursion uses the resulting two fiber
equivalences directly.
-/

/-- Shift a subset of `Fin n` to `Fin (n + 1)` along `Fin.succ`, leaving coordinate `0` free. -/
noncomputable def liftHead {n : ℕ} (S : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  S.map (Fin.succEmb n)

/-- Pull a subset of `Fin (n + 1)` back along `Fin.succ`, forgetting coordinate `0`. -/
noncomputable def dropHead {n : ℕ} (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
  S.preimage (Fin.succEmb n) (by
    intro a ha b hb hab
    exact (Fin.succEmb n).injective hab)

lemma dropHead_liftHead {n : ℕ} (S : Finset (Fin n)) :
    dropHead (liftHead S) = S := by
  ext i
  simp [dropHead, liftHead]

lemma liftHead_dropHead {n : ℕ} {S : Finset (Fin (n + 1))} (h0 : 0 ∉ S) :
    liftHead (dropHead S) = S := by
  ext i
  by_cases hi : i = 0
  · subst i
    constructor
    · intro h
      rcases Finset.mem_map.mp h with ⟨a, ha, hzero⟩
      simp at hzero
    · intro h
      exact (h0 h).elim
  · constructor
    · intro h
      rcases Finset.mem_map.mp h with ⟨a, ha, hai⟩
      have ha' : (Fin.succEmb n) a ∈ S := by
        simpa [dropHead] using ha
      rw [← hai]
      exact ha'
    · intro hiS
      obtain ⟨a, ha⟩ := Fin.exists_succ_eq_of_ne_zero hi
      apply Finset.mem_map.mpr
      refine ⟨a, ?_, ha⟩
      simpa [dropHead, ha] using hiS

/-- A point of `Slice n k`, viewed as a point of `Slice (n + 1) k` with coordinate `0` off. -/
noncomputable def liftSlice {n k : ℕ} (x : Slice n k) :
    Slice (n + 1) k :=
  ⟨liftHead x.1, by simp [liftHead, x.2]⟩

/-- A point of `Slice n k`, viewed as a point of `Slice (n + 1) (k + 1)` with coordinate `0`
on. -/
noncomputable def headSlice {n k : ℕ} (x : Slice n k) :
    Slice (n + 1) (k + 1) :=
  ⟨insert 0 (liftHead x.1), by
    have hzero : (0 : Fin (n + 1)) ∉ liftHead x.1 := by
      intro h
      rcases Finset.mem_map.mp h with ⟨a, ha, hzero⟩
      simp at hzero
    simp [liftHead, x.2]⟩

lemma liftHead_subset_liftHead_iff {n : ℕ} {S T : Finset (Fin n)} :
    liftHead S ⊆ liftHead T ↔ S ⊆ T := by
  simp [liftHead]

lemma liftHead_subset_headSlice_iff {n k : ℕ} {S : Finset (Fin n)}
    (x : Slice n k) :
    liftHead S ⊆ (headSlice x : Finset (Fin (n + 1))) ↔ S ⊆ x.1 := by
  constructor
  · intro h a ha
    have hmem : (Fin.succEmb n) a ∈ insert 0 (liftHead x.1) :=
      h (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
    rw [Finset.mem_insert] at hmem
    rcases hmem with hzero | hmem
    · simp at hzero
    · rcases Finset.mem_map.mp hmem with ⟨b, hb, hba⟩
      have hab : b = a := (Fin.succEmb n).injective hba
      simpa [hab] using hb
  · intro h z hz
    rcases Finset.mem_map.mp hz with ⟨a, ha, hza⟩
    exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨a, h ha, hza⟩)

lemma liftHead_subset_liftSlice_iff {n k : ℕ} {S : Finset (Fin n)}
    (x : Slice n k) :
    liftHead S ⊆ (liftSlice x : Finset (Fin (n + 1))) ↔ S ⊆ x.1 := by
  simp [liftSlice, liftHead]

lemma reverseFinset_liftHead {n : ℕ} (S : Finset (Fin n)) :
    reverseFinset (liftHead S) =
      (reverseFinset S).map (Fin.castSuccEmb) := by
  ext i
  constructor
  · intro hi
    rw [mem_reverseFinset] at hi
    rcases Finset.mem_map.mp hi with ⟨a, ha, hai⟩
    apply Finset.mem_map.mpr
    refine ⟨a.rev, ?_, ?_⟩
    · rw [mem_reverseFinset]
      simpa using ha
    · rw [← Fin.rev_inj]
      simpa [Fin.rev_succ] using congrArg Fin.rev hai
  · intro hi
    rcases Finset.mem_map.mp hi with ⟨a, ha, hai⟩
    rw [mem_reverseFinset]
    apply Finset.mem_map.mpr
    refine ⟨a.rev, ?_, ?_⟩
    · rw [mem_reverseFinset] at ha
      exact ha
    · simpa [Fin.rev_castSucc] using congrArg Fin.rev hai

lemma prefixCount_map_castSucc {n : ℕ} (T : Finset (Fin n)) (i : ℕ) :
    prefixCount (Finset.map Fin.castSuccEmb T) i = prefixCount T i := by
  unfold prefixCount
  have hfilter :
      (Finset.map Fin.castSuccEmb T).filter (fun j => j.val < i) =
        (T.filter (fun j => j.val < i)).map Fin.castSuccEmb := by
    rw [Finset.filter_map]
    congr 1
  simpa using congrArg Finset.card hfilter

lemma ballotCondition_map_castSucc_iff {n : ℕ} (T : Finset (Fin n)) :
    ballotCondition (Finset.map Fin.castSuccEmb T) ↔ ballotCondition T := by
  constructor
  · intro h i hi
    have h' := h i (by omega)
    rw [prefixCount_map_castSucc T i] at h'
    exact h'
  · intro h i hi
    by_cases hin : i ≤ n
    · have h' := h i hin
      rw [prefixCount_map_castSucc T i]
      exact h'
    · have h' := h n (by omega)
      rw [prefixCount_map_castSucc T i]
      have hcard : prefixCount T i = T.card := by
        unfold prefixCount
        rw [Finset.filter_eq_self.2]
        intro j hj
        omega
      have hcardn : prefixCount T n = T.card := by
        simp [prefixCount]
      rw [hcard]
      rw [hcardn] at h'
      omega

/-- The subset `{0} ∪ liftHead T` of `Fin (n + 1)`. -/
noncomputable def headSupport {n : ℕ} (T : Finset (Fin n)) :
    Finset (Fin (n + 1)) :=
  insert 0 (liftHead T)

lemma zero_not_mem_liftHead {n : ℕ} (T : Finset (Fin n)) :
    (0 : Fin (n + 1)) ∉ liftHead T := by
  intro h
  rcases Finset.mem_map.mp h with ⟨a, ha, hzero⟩
  simp at hzero

lemma headSupport_card {n : ℕ} (T : Finset (Fin n)) :
    (headSupport T).card = T.card + 1 := by
  simp [headSupport, liftHead]

lemma headSupport_dropHead {n : ℕ} {S : Finset (Fin (n + 1))} (h0 : 0 ∈ S) :
    headSupport (dropHead S) = S := by
  have hdrop : dropHead S = dropHead (S.erase 0) := by
    ext i
    simp [dropHead]
  calc
    headSupport (dropHead S) = insert 0 (S.erase 0) := by
      rw [headSupport]
      rw [hdrop]
      congr 1
      exact liftHead_dropHead (S := S.erase 0) (by simp)
    _ = S := Finset.insert_erase h0

lemma reverseFinset_insert {n : ℕ} (a : Fin n) (S : Finset (Fin n)) :
    reverseFinset (insert a S) = insert a.rev (reverseFinset S) := by
  simp [reverseFinset]

lemma reverseFinset_headSupport {n : ℕ} (T : Finset (Fin n)) :
    reverseFinset (headSupport T) =
      insert (Fin.last n) ((reverseFinset T).map Fin.castSuccEmb) := by
  rw [headSupport, reverseFinset_insert, Fin.rev_zero, reverseFinset_liftHead]

lemma prefixCount_insert_last_map_castSucc {n : ℕ} (T : Finset (Fin n)) (i : ℕ)
    (hi : i ≤ n) :
    prefixCount (insert (Fin.last n) (Finset.map Fin.castSuccEmb T)) i =
      prefixCount (Finset.map Fin.castSuccEmb T) i := by
  unfold prefixCount
  congr 1
  ext j
  constructor
  · intro hj
    rcases Finset.mem_filter.mp hj with ⟨hjins, hlt⟩
    rcases Finset.mem_insert.mp hjins with hlast | hjmap
    · subst j
      exfalso
      have hlt' : n < i := by simpa using hlt
      omega
    · exact Finset.mem_filter.mpr ⟨hjmap, hlt⟩
  · intro hj
    rcases Finset.mem_filter.mp hj with ⟨hjmap, hlt⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hjmap, hlt⟩

lemma prefixCount_insert_last_map_castSucc_last {n : ℕ} (T : Finset (Fin n)) :
    prefixCount (insert (Fin.last n) (Finset.map Fin.castSuccEmb T)) (n + 1) =
      T.card + 1 := by
  unfold prefixCount
  have hfilter :
      (insert (Fin.last n) (Finset.map Fin.castSuccEmb T)).filter
          (fun j => j.val < n + 1) =
        insert (Fin.last n) (Finset.map Fin.castSuccEmb T) := by
    apply Finset.filter_eq_self.2
    intro j hj
    rcases Finset.mem_insert.mp hj with hlast | hjmap
    · subst j
      simp
    · exact j.isLt
  rw [hfilter]
  have hnot : (Fin.last n) ∉ Finset.map Fin.castSuccEmb T := by
    intro h
    rcases Finset.mem_map.mp h with ⟨a, ha, hlast⟩
    have hne : (Fin.castSuccEmb a : Fin (n + 1)) ≠ Fin.last n := by simp
    exact hne hlast
  rw [Finset.card_insert_of_notMem hnot, Finset.card_map]

lemma ballotCondition_insert_last_map_castSucc_iff {n : ℕ} (T : Finset (Fin n))
    (hcard : 2 * (T.card + 1) ≤ n + 1) :
    ballotCondition
        (insert (Fin.last n) ((Finset.map Fin.castSuccEmb T))) ↔
      ballotCondition T := by
  constructor
  · intro h i hi
    have h' := h i (by omega)
    rw [prefixCount_insert_last_map_castSucc T i (by omega),
      prefixCount_map_castSucc T i] at h'
    exact h'
  · intro h i hi
    by_cases hin : i ≤ n
    · have h' := h i hin
      rw [prefixCount_insert_last_map_castSucc T i hin,
        prefixCount_map_castSucc T i]
      exact h'
    · have hi' : i = n + 1 := by omega
      subst i
      rw [prefixCount_insert_last_map_castSucc_last]
      exact hcard

lemma ars02Support_liftHead_iff {n k : ℕ} (hhalf : 2 * k ≤ n + 1)
    (T : Finset (Fin n)) :
    ars02Support (n := n + 1) (k := k) (liftHead T) ↔
      ars02Support (n := n) (k := k) T := by
  constructor
  · intro h
    rw [ars02Support] at h
    have hballot : ballotCondition (reverseFinset T) := by
      have h' := h.2
      change ballotCondition (reverseFinset (liftHead T)) at h'
      rw [reverseFinset_liftHead] at h'
      exact (ballotCondition_map_castSucc_iff (reverseFinset T)).mp h'
    have hcard : T.card ≤ min k (n + 1 - k) := by
      simpa [liftHead] using h.1
    have hhalfT := Slice.YoungBasis.two_mul_card_le_of_ballotCondition
      (reverseFinset T) hballot
    have hhalfT' : 2 * T.card ≤ n := by
      simpa [card_reverseFinset] using hhalfT
    refine ⟨?_, ?_⟩
    apply le_min
    · exact (le_min_iff.mp hcard).1
    · omega
    · exact hballot
  · intro h
    rw [ars02Support] at h
    have hcardT := h.1
    have hballotT : ballotCondition (reverseFinset T) := h.2
    have hcardT' : T.card ≤ k ∧ T.card ≤ n - k :=
      le_min_iff.mp hcardT
    have hcard : (liftHead T).card ≤ min k (n + 1 - k) := by
      simp only [liftHead, Finset.card_map]
      apply le_min
      · exact hcardT'.1
      · omega
    refine ⟨hcard, ?_⟩
    change ballotCondition (reverseFinset (liftHead T))
    rw [reverseFinset_liftHead]
    exact (ballotCondition_map_castSucc_iff (reverseFinset T)).mpr hballotT

lemma ars02Support_headSupport_iff {n k : ℕ} (hkpos : 0 < k)
    (hhalf : 2 * k ≤ n + 1) (T : Finset (Fin n)) :
    ars02Support (n := n + 1) (k := k) (headSupport T) ↔
      ars02Support (n := n) (k := k - 1) T := by
  constructor
  · intro h
    rw [ars02Support] at h
    have hcard := h.1
    rw [headSupport_card] at hcard
    have hcard' : T.card ≤ min (k - 1) (n - (k - 1)) := by
      apply le_min
      · omega
      · omega
    have hballotHead : ballotCondition (reverseFinset (headSupport T)) := h.2
    have htwo := Slice.YoungBasis.two_mul_card_le_of_ballotCondition
      (reverseFinset (headSupport T)) hballotHead
    have htwo' : 2 * (T.card + 1) ≤ n + 1 := by
      simpa [card_reverseFinset, headSupport_card] using htwo
    have hballotHead' :
        ballotCondition
          (insert (Fin.last n) ((reverseFinset T).map Fin.castSuccEmb)) := by
      simpa [reverseFinset_headSupport] using hballotHead
    refine ⟨hcard', ?_⟩
    change ballotCondition (reverseFinset T)
    have htwoR : 2 * ((reverseFinset T).card + 1) ≤ n + 1 := by
      simpa [card_reverseFinset] using htwo'
    exact (ballotCondition_insert_last_map_castSucc_iff (reverseFinset T) htwoR).mp
      hballotHead'
  · intro h
    rw [ars02Support] at h
    have hcardT : T.card ≤ k - 1 ∧ T.card ≤ n - (k - 1) :=
      le_min_iff.mp h.1
    have hcard : (headSupport T).card ≤ min k ((n + 1) - k) := by
      rw [headSupport_card]
      apply le_min
      · omega
      · omega
    have hballotT : ballotCondition (reverseFinset T) := h.2
    have htwo : 2 * (T.card + 1) ≤ n + 1 := by
      omega
    have hballotHead :
        ballotCondition
          (insert (Fin.last n) ((reverseFinset T).map Fin.castSuccEmb)) :=
      (ballotCondition_insert_last_map_castSucc_iff (reverseFinset T) (by
        simpa [card_reverseFinset] using htwo)).mpr hballotT
    refine ⟨hcard, ?_⟩
    change ballotCondition (reverseFinset (headSupport T))
    simpa [reverseFinset_headSupport] using hballotHead

/-- For `2k ≤ n + 1`, `liftHead` identifies the ARS02 supports for `Slice n k` with the ARS02
supports for `Slice (n + 1) k` that avoid coordinate `0`. -/
noncomputable def noHeadSupportEquiv {n k : ℕ} (hhalf : 2 * k ≤ n + 1) :
    ars02Supports n k ≃ {S : ars02Supports (n + 1) k // 0 ∉ S.1} := by
  classical
  refine
    { toFun := fun S => ⟨⟨liftHead S.1, ?_⟩, zero_not_mem_liftHead S.1⟩
      invFun := fun S => ⟨dropHead S.1, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [mem_ars02Supports_iff]
    exact (ars02Support_liftHead_iff hhalf S.1).mpr
      ((mem_ars02Supports_iff S.1).mp S.2)
  · rw [mem_ars02Supports_iff]
    apply (ars02Support_liftHead_iff hhalf (dropHead S.1)).mp
    rw [liftHead_dropHead S.2]
    exact (mem_ars02Supports_iff (S.1 : Finset (Fin (n + 1)))).mp S.1.property
  · intro S
    apply Subtype.ext
    change dropHead (liftHead S.1) = S.1
    exact dropHead_liftHead S.1
  · intro S
    apply Subtype.ext
    dsimp
    apply Subtype.ext
    change liftHead (dropHead S.1.1) = S.1.1
    exact liftHead_dropHead S.2

/-- For `2(k + 1) ≤ n + 1`, `headSupport` identifies the ARS02 supports for `Slice n k` with the
ARS02 supports for `Slice (n + 1) (k + 1)` that contain coordinate `0`. -/
noncomputable def headSupportEquiv {n k : ℕ} (hhalf : 2 * (k + 1) ≤ n + 1) :
    ars02Supports n k ≃ {S : ars02Supports (n + 1) (k + 1) // 0 ∈ S.1} := by
  classical
  refine
    { toFun := fun S => ⟨⟨headSupport S.1, ?_⟩, by simp [headSupport]⟩
      invFun := fun S => ⟨dropHead S.1, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [mem_ars02Supports_iff]
    exact (ars02Support_headSupport_iff (by omega) hhalf S.1).mpr
      ((mem_ars02Supports_iff S.1).mp S.2)
  · rw [mem_ars02Supports_iff]
    apply (ars02Support_headSupport_iff (by omega) hhalf (dropHead S.1)).mp
    rw [headSupport_dropHead S.2]
    exact (mem_ars02Supports_iff (S.1 : Finset (Fin (n + 1)))).mp S.1.property
  · intro S
    apply Subtype.ext
    change dropHead (headSupport S.1) = S.1
    ext i
    simp [dropHead, headSupport, liftHead]
  · intro S
    apply Subtype.ext
    dsimp
    apply Subtype.ext
    change headSupport (dropHead S.1.1) = S.1.1
    exact headSupport_dropHead S.2

/-- A point of `Slice (n + 1) k` with coordinate `0` off, as a point of `Slice n k`. -/
noncomputable def dropSlice {n k : ℕ} (x : Slice (n + 1) k)
    (h0 : 0 ∉ x.1) : Slice n k :=
  ⟨dropHead x.1, by
    have hcard := congrArg Finset.card (liftHead_dropHead (S := x.1) h0)
    simpa [liftHead, x.2] using hcard⟩

/-- A point of `Slice (n + 1) (k + 1)` with coordinate `0` on, with that coordinate removed, as
a point of `Slice n k`. -/
noncomputable def dropHeadSlice {n k : ℕ} (x : Slice (n + 1) (k + 1))
    (h0 : 0 ∈ x.1) : Slice n k :=
  ⟨dropHead x.1, by
    have hcard := congrArg Finset.card (headSupport_dropHead (S := x.1) h0)
    rw [headSupport_card] at hcard
    omega⟩

lemma dropSlice_liftSlice {n k : ℕ} (x : Slice n k) :
    dropSlice (liftSlice x) (by
      intro h
      rcases Finset.mem_map.mp h with ⟨a, _, hzero⟩
      simp at hzero) = x := by
  apply Subtype.ext
  exact dropHead_liftHead x.1

lemma dropHeadSlice_headSlice {n k : ℕ} (x : Slice n k) :
    dropHeadSlice (headSlice x) (by simp [headSlice]) = x := by
  apply Subtype.ext
  change dropHead (headSupport x.1) = x.1
  ext i
  simp [dropHead, headSupport, liftHead]

lemma dropSlice_mem_iff {n k : ℕ} (x : Slice (n + 1) k)
    (h0 : 0 ∉ x.1) (S : Finset (Fin n)) :
    S ⊆ (dropSlice x h0).1 ↔ liftHead S ⊆ x.1 := by
  change S ⊆ dropHead x.1 ↔ liftHead S ⊆ x.1
  rw [← liftHead_subset_liftHead_iff]
  rw [liftHead_dropHead h0]

lemma dropHeadSlice_mem_iff {n k : ℕ} (x : Slice (n + 1) (k + 1))
    (h0 : 0 ∈ x.1) (S : Finset (Fin n)) :
    S ⊆ (dropHeadSlice x h0).1 ↔ liftHead S ⊆ x.1 := by
  have hiff := liftHead_subset_headSlice_iff (x := dropHeadSlice x h0) (S := S)
  have heq : (headSlice (dropHeadSlice x h0)).1 = x.1 := by
    change headSupport (dropHead x.1) = x.1
    exact headSupport_dropHead h0
  constructor
  · intro h
    have h' := hiff.mpr h
    simpa [heq] using h'
  · intro h
    apply hiff.mp
    simpa [heq] using h

lemma zero_not_mem_liftSlice {n k : ℕ} (x : Slice n k) :
    (0 : Fin (n + 1)) ∉ (liftSlice x).1 := by
  intro h
  rcases Finset.mem_map.mp h with ⟨a, ha, hzero⟩
  simp at hzero

lemma zero_mem_headSlice {n k : ℕ} (x : Slice n k) :
    (0 : Fin (n + 1)) ∈ (headSlice x).1 := by
  simp [headSlice]

/-- `Slice n k` is in bijection with the points of `Slice (n + 1) k` having coordinate `0` off. -/
noncomputable def noHeadSliceEquiv {n k : ℕ} :
    Slice n k ≃ {x : Slice (n + 1) k // 0 ∉ x.1} := by
  classical
  refine
    { toFun := fun x => ⟨liftSlice x, zero_not_mem_liftSlice x⟩
      invFun := fun x => dropSlice x.1 x.2
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    exact dropSlice_liftSlice x
  · intro x
    apply Subtype.ext
    dsimp [liftSlice, dropSlice]
    apply Subtype.ext
    exact liftHead_dropHead x.2

/-- `Slice n k` is in bijection with the points of `Slice (n + 1) (k + 1)` having coordinate `0`
on. -/
noncomputable def headSliceEquiv {n k : ℕ} :
    Slice n k ≃ {x : Slice (n + 1) (k + 1) // 0 ∈ x.1} := by
  classical
  refine
    { toFun := fun x => ⟨headSlice x, zero_mem_headSlice x⟩
      invFun := fun x => dropHeadSlice x.1 x.2
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    exact dropHeadSlice_headSlice x
  · intro x
    apply Subtype.ext
    dsimp [headSlice, dropHeadSlice]
    apply Subtype.ext
    change headSupport (dropHead x.1.1) = x.1.1
    exact headSupport_dropHead x.2

lemma headSupport_subset_headSlice_iff {n k : ℕ} {S : Finset (Fin n)}
    (x : Slice n k) :
    headSupport S ⊆ (headSlice x).1 ↔ S ⊆ x.1 := by
  constructor
  · intro h a ha
    have hmem : (Fin.succEmb n) a ∈ insert 0 (liftHead x.1) :=
      h (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨a, ha, rfl⟩))
    rw [Finset.mem_insert] at hmem
    rcases hmem with hzero | hmem
    · simp at hzero
    · rcases Finset.mem_map.mp hmem with ⟨b, hb, hba⟩
      have hab : b = a := (Fin.succEmb n).injective hba
      simpa [hab] using hb
  · intro h z hz
    rw [headSupport] at hz
    change z ∈ insert 0 (liftHead x.1)
    rcases Finset.mem_insert.mp hz with hz0 | hzmap
    · exact Finset.mem_insert.mpr (Or.inl hz0)
    · rcases Finset.mem_map.mp hzmap with ⟨a, ha, hza⟩
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_map.mpr ⟨a, h ha, hza⟩))

lemma headSupport_subset_dropHeadSlice_iff {n r : ℕ}
    (y : Slice (n + 1) (r + 1)) (h0 : 0 ∈ y.1) (S : Finset (Fin n)) :
    headSupport S ⊆ y.1 ↔ S ⊆ (dropHeadSlice y h0).1 := by
  rw [← headSupport_dropHead h0]
  exact headSupport_subset_headSlice_iff (dropHeadSlice y h0)

lemma ars02IncidenceSum_headFiber {n r : ℕ} {G : Type*} [AddCommGroup G]
    (hhalf : 2 * (r + 1) ≤ n + 1) (a : ars02Supports (n + 1) (r + 1) → G)
    (y : Slice (n + 1) (r + 1)) (h0 : 0 ∈ y.1) :
    (∑ S : ars02Supports (n + 1) (r + 1),
        if 0 ∈ S.1 then (if S.1 ⊆ y.1 then a S else 0) else 0) =
      ∑ S : ars02Supports n r,
        if S.1 ⊆ (dropHeadSlice y h0).1 then
          a (headSupportEquiv hhalf S) else 0 := by
  classical
  let p : ars02Supports (n + 1) (r + 1) → Prop := fun S => 0 ∈ S.1
  let t := Finset.univ.filter p
  let f : ars02Supports (n + 1) (r + 1) → G := fun S =>
    if S.1 ⊆ y.1 then a S else 0
  have ht : ∀ S : ars02Supports (n + 1) (r + 1), S ∈ t ↔ p S := by
    intro S
    simp [t]
  have hsum :
      (∑ S : ars02Supports (n + 1) (r + 1),
        if p S then f S else 0) = Finset.sum t f := by
    rw [Finset.sum_filter]
  have hsubtype :
      Finset.sum t f =
        ∑ S : {S : ars02Supports (n + 1) (r + 1) // p S}, f S.1 := by
    exact Finset.sum_subtype t ht f
  have hequiv :
      (∑ S : ars02Supports n r, f (headSupportEquiv hhalf S)) =
        ∑ S : {S : ars02Supports (n + 1) (r + 1) // p S}, f S.1 := by
    exact Equiv.sum_comp (headSupportEquiv hhalf) (fun S => f S)
  calc
    (∑ S : ars02Supports (n + 1) (r + 1),
        if 0 ∈ S.1 then (if S.1 ⊆ y.1 then a S else 0) else 0) =
        ∑ S : ars02Supports (n + 1) (r + 1), if p S then f S else 0 := by rfl
    _ = Finset.sum t f := hsum
    _ = ∑ S : {S : ars02Supports (n + 1) (r + 1) // p S}, f S.1 := hsubtype
    _ = ∑ S : ars02Supports n r, f (headSupportEquiv hhalf S) := hequiv.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro S hS
      simp only [f]
      change (if headSupport S.1 ⊆ y.1 then a (headSupportEquiv hhalf S) else 0) = _
      simp only [headSupport_subset_dropHeadSlice_iff y h0 S.1]

lemma ars02IncidenceSum_liftHeadFiber {n r : ℕ} {G : Type*} [AddCommGroup G]
    (hhalf : 2 * r ≤ n + 1) (a : ars02Supports (n + 1) r → G)
    (y : Finset (Fin (n + 1))) (x : Finset (Fin n))
    (htransport : ∀ S : Finset (Fin n),
      liftHead S ⊆ y ↔ S ⊆ x) :
    (∑ S : ars02Supports (n + 1) r,
        if 0 ∉ S.1 then (if S.1 ⊆ y then a S else 0) else 0) =
      ∑ S : ars02Supports n r,
        if S.1 ⊆ x then a (noHeadSupportEquiv hhalf S) else 0 := by
  classical
  let p : ars02Supports (n + 1) r → Prop := fun S => 0 ∉ S.1
  let t := Finset.univ.filter p
  let f : ars02Supports (n + 1) r → G := fun S =>
    if S.1 ⊆ y then a S else 0
  have ht : ∀ S : ars02Supports (n + 1) r, S ∈ t ↔ p S := by
    intro S
    simp [t]
  have hsum :
      (∑ S : ars02Supports (n + 1) r, if p S then f S else 0) =
        Finset.sum t f := by
    rw [Finset.sum_filter]
  have hsubtype :
      Finset.sum t f =
        ∑ S : {S : ars02Supports (n + 1) r // p S}, f S.1 := by
    exact Finset.sum_subtype t ht f
  have hequiv :
      (∑ S : ars02Supports n r, f (noHeadSupportEquiv hhalf S)) =
        ∑ S : {S : ars02Supports (n + 1) r // p S}, f S.1 := by
    exact Equiv.sum_comp (noHeadSupportEquiv hhalf) (fun S => f S)
  calc
    (∑ S : ars02Supports (n + 1) r,
        if 0 ∉ S.1 then (if S.1 ⊆ y then a S else 0) else 0) =
        ∑ S : ars02Supports (n + 1) r, if p S then f S else 0 := by rfl
    _ = Finset.sum t f := hsum
    _ = ∑ S : {S : ars02Supports (n + 1) r // p S}, f S.1 := hsubtype
    _ = ∑ S : ars02Supports n r, f (noHeadSupportEquiv hhalf S) := hequiv.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro S hS
      simp only [f]
      change (if liftHead S.1 ⊆ y then a (noHeadSupportEquiv hhalf S) else 0) = _
      simp only [htransport S.1]

/-- Evaluation of a combination of ARS02 monomials: coefficients `a` indexed by the ARS02
supports give the function `x ↦ ∑_{S ⊆ x} a S` on `Slice n k`. -/
noncomputable def ars02EvaluationHom {n k : ℕ} {G : Type*} [AddCommGroup G] :
    (ars02Supports n k → G) →+ (Slice n k → G) where
  toFun a x := ∑ S : ars02Supports n k, if S.1 ⊆ x.1 then a S else 0
  map_zero' := by
    ext x
    simp
  map_add' := by
    intro a b
    ext x
    change
      (∑ S : ars02Supports n k, if S.1 ⊆ x.1 then a S + b S else 0) =
        (∑ S : ars02Supports n k, if S.1 ⊆ x.1 then a S else 0) +
          ∑ S : ars02Supports n k, if S.1 ⊆ x.1 then b S else 0
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S hS
    by_cases h : S.1 ⊆ x.1 <;> simp [h]

lemma ars02EvaluationHom_apply {n k : ℕ} {G : Type*} [AddCommGroup G]
    (a : ars02Supports n k → G) (x : Slice n k) :
    ars02EvaluationHom a x =
      ∑ S : ars02Supports n k, if S.1 ⊆ x.1 then a S else 0 := rfl

/-- Möbius-transformed coefficients for the complementary slice: `T ↦ (-1)^{|T|} ∑_{S ⊇ T} a S`.
By `ars02EvaluationHom_compl_mobius` they represent the function `y ↦ f (complement of y)` on
`Slice n (n - k)`, where `f = ars02EvaluationHom a`. -/
noncomputable def ars02MobiusCoeff {n k : ℕ} {G : Type*} [AddCommGroup G]
    (a : ars02Supports n k → G) :
    ars02Supports n (n - k) → G := fun T =>
  if Even T.1.card then
    ∑ S : ars02Supports n k, if T.1 ⊆ S.1 then a S else 0
  else
    -∑ S : ars02Supports n k, if T.1 ⊆ S.1 then a S else 0

lemma ars02EvaluationHom_compl_mobius {n k : ℕ} {G : Type*} [AddCommGroup G]
    (hkn : k ≤ n) (a : ars02Supports n k → G)
    (y : Slice n (n - k)) :
    ars02EvaluationHom a (Slice.complInv hkn y) =
      ars02EvaluationHom (ars02MobiusCoeff a) y := by
  classical
  rw [ars02EvaluationHom_apply, ars02EvaluationHom_apply]
  simp only [ars02MobiusCoeff]
  simp only [Slice.complInv, Finset.subset_compl_iff_disjoint_right]
  have hsign_sum : ∀ (T : ars02Supports n (n - k)),
      (if T.1 ⊆ y.1 then
          if Even T.1.card then
            ∑ S : ars02Supports n k, if T.1 ⊆ S.1 then a S else 0
          else
            -∑ S : ars02Supports n k, if T.1 ⊆ S.1 then a S else 0
        else 0) =
        ∑ S : ars02Supports n k,
          if T.1 ⊆ S.1 then
            (if T.1 ⊆ y.1 then
                if Even T.1.card then a S else -a S
              else 0)
          else 0 := by
    intro T
    by_cases hTy : T.1 ⊆ y.1
    · simp only [hTy, ↓reduceIte]
      by_cases hEven : Even T.1.card
      · simp only [hEven, ↓reduceIte]
      · simp only [hEven, ↓reduceIte]
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro S hS
        by_cases hTS : T.1 ⊆ S.1 <;> simp [hTS]
    · simp [hTy]
  have hdouble :
      (∑ S : ars02Supports n (n - k),
        if S.1 ⊆ y.1 then
          if Even S.1.card then
            ∑ S_1 : ars02Supports n k, if S.1 ⊆ S_1.1 then a S_1 else 0
          else
            -∑ S_1 : ars02Supports n k, if S.1 ⊆ S_1.1 then a S_1 else 0
        else 0) =
        ∑ S : ars02Supports n (n - k),
          ∑ S_1 : ars02Supports n k,
            if S.1 ⊆ S_1.1 then
              (if S.1 ⊆ y.1 then
                  if Even S.1.card then a S_1 else -a S_1
                else 0)
            else 0 := by
    apply Finset.sum_congr rfl
    intro T hT
    exact hsign_sum T
  rw [hdouble]
  have hswap :
      (∑ T : ars02Supports n (n - k),
          ∑ S : ars02Supports n k,
            if T.1 ⊆ S.1 then
              (if T.1 ⊆ y.1 then
                  if Even T.1.card then a S else -a S
                else 0)
            else 0) =
        ∑ S : ars02Supports n k,
          ∑ T : ars02Supports n (n - k),
            if T.1 ⊆ S.1 then
              (if T.1 ⊆ y.1 then
                  if Even T.1.card then a S else -a S
                else 0)
            else 0 := by
    exact Finset.sum_comm
  rw [hswap]
  have hinner : ∀ S : ars02Supports n k,
      (∑ T : ars02Supports n (n - k),
          if T.1 ⊆ S.1 then
            (if T.1 ⊆ y.1 then
                if Even T.1.card then a S else -a S
              else 0)
          else 0) =
        if Disjoint S.1 y.1 then a S else 0 := by
    intro S
    let p : ars02Supports n (n - k) → Prop := fun T => T.1 ⊆ S.1
    let t := Finset.univ.filter p
    let f : ars02Supports n (n - k) → G := fun T =>
      if T.1 ⊆ y.1 then
        if Even T.1.card then a S else -a S
      else 0
    have ht : ∀ T : ars02Supports n (n - k), T ∈ t ↔ p T := by
      intro T
      simp [t]
    have hsum :
        (∑ T : ars02Supports n (n - k), if p T then f T else 0) =
          t.sum f := by
      rw [Finset.sum_filter]
    have hsubtype :
        t.sum f = ∑ T : {T : ars02Supports n (n - k) // p T}, f T.1 := by
      exact Finset.sum_subtype t ht f
    have hSsupport : ars02Support (n := n) (k := k) S.1 :=
      (mem_ars02Supports_iff S.1).mp S.2
    let e : {T : Finset (Fin n) // T ∈ S.1.powerset} ≃
        {T : ars02Supports n (n - k) // p T} := by
      refine
        { toFun := fun T => ⟨⟨T.1, ?_⟩, ?_⟩
          invFun := fun T => ⟨T.1.1, ?_⟩
          left_inv := ?_
          right_inv := ?_ }
      · rw [mem_ars02Supports_iff]
        apply (ars02Support_param_compl hkn T.1).2
        apply ars02Support_mono (Finset.mem_powerset.mp T.2) hSsupport
      · change T.1 ⊆ S.1
        exact Finset.mem_powerset.mp T.2
      · apply Finset.mem_powerset.mpr
        exact T.2
      · intro T
        rfl
      · intro T
        apply Subtype.ext
        rfl
    have hequiv :
        (∑ T : {T : Finset (Fin n) // T ∈ S.1.powerset},
          f (e T).1) =
          ∑ T : {T : ars02Supports n (n - k) // p T}, f T.1 := by
      exact Equiv.sum_comp e (fun T => f T.1)
    let g : Finset (Fin n) → G := fun T =>
      if T ⊆ y.1 then
        if Even T.card then a S else -a S
      else 0
    calc
      (∑ T : ars02Supports n (n - k),
          if T.1 ⊆ S.1 then
            (if T.1 ⊆ y.1 then
                if Even T.1.card then a S else -a S
              else 0)
          else 0) =
          ∑ T : ars02Supports n (n - k), if p T then f T else 0 := by
            rfl
      _ = t.sum f := hsum
      _ = ∑ T : {T : ars02Supports n (n - k) // p T}, f T.1 := hsubtype
      _ = (∑ T : {T : Finset (Fin n) // T ∈ S.1.powerset}, g T.1) := by
        exact hequiv.symm.trans (by
          apply Finset.sum_congr rfl
          intro T hT
          rfl)
      _ = S.1.powerset.sum g := by
        exact (Finset.sum_subtype S.1.powerset (fun _ => Iff.rfl) g).symm
      _ = if Disjoint S.1 y.1 then a S else 0 :=
        signed_powerset_disjoint S.1 y.1 (a S)
  apply Finset.sum_congr rfl
  intro S hS
  rw [hinner S]

lemma ars02SignedParityAdd {G : Type*} [AddCommGroup G] (r d : ℕ) (c : G) :
    (if Even r then
        if Even (r + d) then c else -c
      else
        -(if Even (r + d) then c else -c)) =
      if Even d then c else -c := by
  by_cases hr : Even r <;> by_cases hd : Even d
  · have hrd : Even (r + d) := hr.add hd
    simp [hr, hd, hrd]
  · have hod : Odd d := Nat.not_even_iff_odd.mp hd
    have hrd : Odd (r + d) := hr.add_odd hod
    simp [hr, hd, hrd]
  · have hor : Odd r := Nat.not_even_iff_odd.mp hr
    have hrd : Odd (r + d) := hor.add_even hd
    have hnotrd : ¬Even (r + d) := Nat.not_even_iff_odd.mpr hrd
    simp [hr, hd, hnotrd]
  · have hor : Odd r := Nat.not_even_iff_odd.mp hr
    have hod : Odd d := Nat.not_even_iff_odd.mp hd
    have hrd : Even (r + d) := hor.add_odd hod
    simp [hr, hd, hrd]

/-- The same transform as `ars02MobiusCoeff` in the opposite direction, from coefficients on
`Slice n (n - k)` back to coefficients on `Slice n k`. -/
noncomputable def ars02MobiusCoeffBack {n k : ℕ} {G : Type*} [AddCommGroup G]
    (b : ars02Supports n (n - k) → G) :
    ars02Supports n k → G := fun R =>
  if Even R.1.card then
    ∑ T : ars02Supports n (n - k), if R.1 ⊆ T.1 then b T else 0
  else
    -∑ T : ars02Supports n (n - k), if R.1 ⊆ T.1 then b T else 0

lemma ars02MobiusCoeffBack_left {n k : ℕ} {G : Type*} [AddCommGroup G]
    (hkn : k ≤ n) (a : ars02Supports n k → G) :
    ars02MobiusCoeffBack (ars02MobiusCoeff a) = a := by
  classical
  funext R
  simp only [ars02MobiusCoeffBack, ars02MobiusCoeff]
  have houter :
      (if Even R.1.card then
          ∑ T : ars02Supports n (n - k),
            if R.1 ⊆ T.1 then
              if Even T.1.card then
                ∑ S : ars02Supports n k, if T.1 ⊆ S.1 then a S else 0
              else
                -∑ S : ars02Supports n k, if T.1 ⊆ S.1 then a S else 0
            else 0
        else
          -∑ T : ars02Supports n (n - k),
            if R.1 ⊆ T.1 then
              if Even T.1.card then
                ∑ S : ars02Supports n k, if T.1 ⊆ S.1 then a S else 0
              else
                -∑ S : ars02Supports n k, if T.1 ⊆ S.1 then a S else 0
            else 0) =
        ∑ T : ars02Supports n (n - k),
          if R.1 ⊆ T.1 then
            (if Even R.1.card then
                if Even T.1.card then
                  ∑ S : ars02Supports n k, if T.1 ⊆ S.1 then a S else 0
                else
                  -∑ S : ars02Supports n k, if T.1 ⊆ S.1 then a S else 0
              else
                -(if Even T.1.card then
                  ∑ S : ars02Supports n k, if T.1 ⊆ S.1 then a S else 0
                else
                  -∑ S : ars02Supports n k, if T.1 ⊆ S.1 then a S else 0))
          else 0 := by
    by_cases hR : Even R.1.card
    · simp only [hR, ↓reduceIte]
    · simp only [hR, ↓reduceIte]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro T hT
      by_cases hRT : R.1 ⊆ T.1 <;> simp [hRT]
  rw [houter]
  have hcoeff : ∀ T : ars02Supports n (n - k),
      (if Even R.1.card then
          if Even T.1.card then
            ∑ S : ars02Supports n k, if T.1 ⊆ S.1 then a S else 0
          else
            -∑ S : ars02Supports n k, if T.1 ⊆ S.1 then a S else 0
        else
          -(if Even T.1.card then
            ∑ S : ars02Supports n k, if T.1 ⊆ S.1 then a S else 0
          else
            -∑ S : ars02Supports n k, if T.1 ⊆ S.1 then a S else 0)) =
        ∑ S : ars02Supports n k, if T.1 ⊆ S.1 then
          (if Even R.1.card then
              if Even T.1.card then a S else -a S
            else
              -(if Even T.1.card then a S else -a S))
          else 0 := by
    intro T
    by_cases hR : Even R.1.card <;> by_cases hT : Even T.1.card
    · simp only [hR, hT, ↓reduceIte]
    · simp only [hR, hT, ↓reduceIte]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro S hS
      by_cases hTS : T.1 ⊆ S.1 <;> simp [hTS]
    · simp only [hR, hT, ↓reduceIte]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro S hS
      by_cases hTS : T.1 ⊆ S.1 <;> simp [hTS]
    · simp only [hR, hT, ↓reduceIte]
      simp only [neg_neg]
  have hdouble :
      (∑ T : ars02Supports n (n - k),
        if R.1 ⊆ T.1 then
          (if Even R.1.card then
              if Even T.1.card then
                ∑ S : ars02Supports n k, if T.1 ⊆ S.1 then a S else 0
              else
                -∑ S : ars02Supports n k, if T.1 ⊆ S.1 then a S else 0
            else
              -(if Even T.1.card then
                ∑ S : ars02Supports n k, if T.1 ⊆ S.1 then a S else 0
              else
                -∑ S : ars02Supports n k, if T.1 ⊆ S.1 then a S else 0))
        else 0) =
      ∑ T : ars02Supports n (n - k),
        ∑ S : ars02Supports n k,
          if R.1 ⊆ T.1 then
            if T.1 ⊆ S.1 then
              (if Even R.1.card then
                  if Even T.1.card then a S else -a S
                else
                  -(if Even T.1.card then a S else -a S))
              else 0
          else 0 := by
    apply Finset.sum_congr rfl
    intro T hT
    by_cases hRT : R.1 ⊆ T.1
    · simpa [hRT] using hcoeff T
    · simp [hRT]
  rw [hdouble]
  have hswap :
      (∑ T : ars02Supports n (n - k),
        ∑ S : ars02Supports n k,
          if R.1 ⊆ T.1 then
            if T.1 ⊆ S.1 then
              (if Even R.1.card then
                  if Even T.1.card then a S else -a S
                else
                  -(if Even T.1.card then a S else -a S))
              else 0
          else 0) =
      ∑ S : ars02Supports n k,
        ∑ T : ars02Supports n (n - k),
          if R.1 ⊆ T.1 then
            if T.1 ⊆ S.1 then
              (if Even R.1.card then
                  if Even T.1.card then a S else -a S
                else
                  -(if Even T.1.card then a S else -a S))
              else 0
          else 0 := by
    exact Finset.sum_comm
  rw [hswap]
  have hsign_card : ∀ (T : ars02Supports n (n - k))
      (hRT : R.1 ⊆ T.1) (c : G),
      (if Even R.1.card then
          if Even T.1.card then c else -c
        else
          -(if Even T.1.card then c else -c)) =
        if Even (T.1 \ R.1).card then c else -c := by
    intro T hRT c
    have hcardRT := Finset.card_le_card hRT
    have hcard : T.1.card = R.1.card + (T.1 \ R.1).card := by
      rw [Finset.card_sdiff_of_subset hRT]
      omega
    rw [hcard]
    exact ars02SignedParityAdd R.1.card (T.1 \ R.1).card c
  have hinner : ∀ S : ars02Supports n k,
      (∑ T : ars02Supports n (n - k),
        if R.1 ⊆ T.1 then
          if T.1 ⊆ S.1 then
            (if Even R.1.card then
                if Even T.1.card then a S else -a S
              else
                -(if Even T.1.card then a S else -a S))
          else 0
        else 0) =
      if S.1 = R.1 then a S else 0 := by
    intro S
    by_cases hRS : R.1 ⊆ S.1
    · let p : ars02Supports n (n - k) → Prop := fun T =>
        R.1 ⊆ T.1 ∧ T.1 ⊆ S.1
      let t := Finset.univ.filter p
      let f : ars02Supports n (n - k) → G := fun T =>
        if Even (T.1 \ R.1).card then a S else -a S
      have ht : ∀ T : ars02Supports n (n - k), T ∈ t ↔ p T := by
        intro T
        simp [t]
      have hsum :
          (∑ T : ars02Supports n (n - k), if p T then f T else 0) =
            t.sum f := by
        rw [Finset.sum_filter]
      have hsubtype :
          t.sum f = ∑ T : {T : ars02Supports n (n - k) // p T}, f T.1 := by
        exact Finset.sum_subtype t ht f
      have hSsupport : ars02Support (n := n) (k := k) S.1 :=
        (mem_ars02Supports_iff S.1).mp S.2
      let e : {U : Finset (Fin n) // U ∈ (S.1 \ R.1).powerset} ≃
          {T : ars02Supports n (n - k) // p T} := by
        refine
          { toFun := fun U => ⟨⟨R.1 ∪ U.1, ?_⟩, ?_⟩
            invFun := fun T => ⟨T.1.1 \ R.1, ?_⟩
            left_inv := ?_
            right_inv := ?_ }
        · rw [mem_ars02Supports_iff]
          apply (ars02Support_param_compl hkn (R.1 ∪ U.1)).2
          apply ars02Support_mono ?_ hSsupport
          intro z hz
          rcases Finset.mem_union.mp hz with hzR | hzU
          · exact hRS hzR
          · exact ((Finset.mem_powerset.mp U.2).trans Finset.sdiff_subset) hzU
        · refine ⟨Finset.subset_union_left, ?_⟩
          intro z hz
          rcases Finset.mem_union.mp hz with hzR | hzU
          · exact hRS hzR
          · exact ((Finset.mem_powerset.mp U.2).trans Finset.sdiff_subset) hzU
        · apply Finset.mem_powerset.mpr
          exact Finset.sdiff_subset_sdiff T.2.2 (by rfl)
        · intro U
          apply Subtype.ext
          exact Finset.union_sdiff_cancel_left (by
            apply Finset.disjoint_left.mpr
            intro z hzR hzU
            exact (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp U.2) hzU)).2 hzR)
        · intro T
          apply Subtype.ext
          dsimp
          apply Subtype.ext
          change R.1 ∪ (T.1.1 \ R.1) = T.1.1
          rw [Finset.union_comm]
          exact Finset.sdiff_union_of_subset T.2.1
      have hequiv :
          (∑ U : {U : Finset (Fin n) // U ∈ (S.1 \ R.1).powerset},
            f (e U).1) =
            ∑ T : {T : ars02Supports n (n - k) // p T}, f T.1 := by
        exact Equiv.sum_comp e (fun T => f T.1)
      have hfeq : ∀ U : {U : Finset (Fin n) // U ∈ (S.1 \ R.1).powerset},
          f (e U).1 = if Even U.1.card then a S else -a S := by
        intro U
        have hdiff : (e U).1.1 \ R.1 = U.1 := by
          exact congrArg Subtype.val (e.left_inv U)
        simp [f, hdiff]
      have hpoint : ∀ T : ars02Supports n (n - k),
          (if R.1 ⊆ T.1 then
              if T.1 ⊆ S.1 then
                (if Even R.1.card then
                    if Even T.1.card then a S else -a S
                  else
                    -(if Even T.1.card then a S else -a S))
              else 0
            else 0) = if p T then f T else 0 := by
        intro T
        by_cases hRT : R.1 ⊆ T.1
        · by_cases hTS : T.1 ⊆ S.1
          · rw [hsign_card T hRT (a S)]
            simp [p, f, hRT, hTS]
          · simp [p, hRT, hTS]
        · simp [p, hRT]
      calc
        (∑ T : ars02Supports n (n - k),
            if R.1 ⊆ T.1 then
              if T.1 ⊆ S.1 then
                (if Even R.1.card then
                    if Even T.1.card then a S else -a S
                  else
                    -(if Even T.1.card then a S else -a S))
              else 0
            else 0) =
            ∑ T : ars02Supports n (n - k), if p T then f T else 0 := by
              apply Finset.sum_congr rfl
              intro T hT
              exact hpoint T
        _ = t.sum f := hsum
        _ = ∑ T : {T : ars02Supports n (n - k) // p T}, f T.1 := hsubtype
        _ = ∑ U : {U : Finset (Fin n) // U ∈ (S.1 \ R.1).powerset},
            f (e U).1 := hequiv.symm
        _ = ∑ U : {U : Finset (Fin n) // U ∈ (S.1 \ R.1).powerset},
            if Even U.1.card then a S else -a S := by
              apply Finset.sum_congr rfl
              intro U hU
              exact hfeq U
        _ = (S.1 \ R.1).powerset.sum
            (fun U => if Even U.card then a S else -a S) := by
              exact (Finset.sum_subtype (S.1 \ R.1).powerset
                (fun _ => Iff.rfl)
                (fun U => if Even U.card then a S else -a S)).symm
        _ = if S.1 \ R.1 = ∅ then a S else 0 :=
          signed_powerset_sum (S.1 \ R.1) (a S)
        _ = if S.1 = R.1 then a S else 0 := by
          by_cases hSR : S.1 = R.1
          · simp [hSR]
          · have hne : S.1 \ R.1 ≠ ∅ := by
              intro h
              have hSRsub : S.1 ⊆ R.1 := by
                intro z hzS
                by_contra hzR
                have hz : z ∈ S.1 \ R.1 := Finset.mem_sdiff.mpr ⟨hzS, hzR⟩
                rw [h] at hz
                simp at hz
              apply hSR
              exact Finset.Subset.antisymm hSRsub hRS
            simp [hne, hSR]
    · have hzero :
          (∑ T : ars02Supports n (n - k),
            if R.1 ⊆ T.1 then
              if T.1 ⊆ S.1 then
                (if Even R.1.card then
                    if Even T.1.card then a S else -a S
                  else
                    -(if Even T.1.card then a S else -a S))
              else 0
            else 0) = 0 := by
        calc
          (∑ T : ars02Supports n (n - k),
              if R.1 ⊆ T.1 then
                if T.1 ⊆ S.1 then
                  (if Even R.1.card then
                      if Even T.1.card then a S else -a S
                    else
                      -(if Even T.1.card then a S else -a S))
                else 0
              else 0) =
              ∑ T : ars02Supports n (n - k), 0 := by
                apply Finset.sum_congr rfl
                intro T hT
                by_cases hRT : R.1 ⊆ T.1
                · have hnotTS : ¬ T.1 ⊆ S.1 := by
                    intro hTS
                    exact hRS (hRT.trans hTS)
                  simp [hRT, hnotTS]
                · simp [hRT]
          _ = 0 := by simp
      have hneSR : S.1 ≠ R.1 := by
        intro hSR
        apply hRS
        simp [hSR]
      rw [hzero]
      simp [hneSR]
  calc
    (∑ S : ars02Supports n k,
        ∑ T : ars02Supports n (n - k),
          if R.1 ⊆ T.1 then
            if T.1 ⊆ S.1 then
              (if Even R.1.card then
                  if Even T.1.card then a S else -a S
                else
                  -(if Even T.1.card then a S else -a S))
              else 0
          else 0) =
        ∑ S : ars02Supports n k, if S.1 = R.1 then a S else 0 := by
          apply Finset.sum_congr rfl
          intro S hS
          exact hinner S
    _ = a R := by
      simp

lemma ars02MobiusCoeff_right {n k : ℕ} {G : Type*} [AddCommGroup G]
    (hkn : k ≤ n) (b : ars02Supports n (n - k) → G) :
    ars02MobiusCoeff (ars02MobiusCoeffBack b) = b := by
  have hcomp : n - k ≤ n := Nat.sub_le _ _
  have h := ars02MobiusCoeffBack_left (n := n) (k := n - k) hcomp b
  funext T
  have hT := congrFun h T
  simp only [ars02MobiusCoeffBack, ars02MobiusCoeff] at hT ⊢
  rw [Nat.sub_sub_self hkn] at hT
  exact hT

lemma ars02EvaluationHom_headSlice {n k : ℕ} {G : Type*} [AddCommGroup G]
    (hhalf : 2 * (k + 1) ≤ n + 1)
    (a : ars02Supports (n + 1) (k + 1) → G) (x : Slice n k) :
    ars02EvaluationHom a (headSlice x) =
      (∑ S : ars02Supports n (k + 1),
        if S.1 ⊆ x.1 then a (noHeadSupportEquiv hhalf S) else 0) +
        ∑ S : ars02Supports n k,
          if S.1 ⊆ x.1 then a (headSupportEquiv hhalf S) else 0 := by
  classical
  have hno := ars02IncidenceSum_liftHeadFiber (r := k + 1) hhalf a
    (headSlice x).1 x.1 (fun S => liftHead_subset_headSlice_iff x)
  have hhead := ars02IncidenceSum_headFiber (r := k) hhalf a (headSlice x)
    (zero_mem_headSlice x)
  have hsplit :
      (∑ S : ars02Supports (n + 1) (k + 1),
          if S.1 ⊆ (headSlice x).1 then a S else 0) =
        (∑ S : ars02Supports (n + 1) (k + 1),
          if 0 ∉ S.1 then (if S.1 ⊆ (headSlice x).1 then a S else 0) else 0) +
          ∑ S : ars02Supports (n + 1) (k + 1),
            if 0 ∈ S.1 then (if S.1 ⊆ (headSlice x).1 then a S else 0) else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S hS
    by_cases h0S : 0 ∈ S.1 <;> simp [h0S]
  rw [ars02EvaluationHom_apply]
  change (∑ S : ars02Supports (n + 1) (k + 1),
      if S.1 ⊆ (headSlice x).1 then a S else 0) = _
  rw [hsplit, hno, hhead]
  have hdrop : (dropHeadSlice (headSlice x) (zero_mem_headSlice x)).1 = x.1 := by
    exact congrArg Subtype.val (dropHeadSlice_headSlice x)
  simp only [hdrop]

/-- The ARS02 combination with coefficients on the supports for `Slice n (k + 1)`, evaluated at a
point of a slice `Slice n r` of arbitrary weight `r`. -/
noncomputable def ars02CrossEvaluation {n k r : ℕ} {G : Type*} [AddCommGroup G]
    (a : ars02Supports n (k + 1) → G) (x : Slice n r) : G :=
  ∑ S : ars02Supports n (k + 1), if S.1 ⊆ x.1 then a S else 0

/-- Coefficients for `Slice (n + 1) (k + 1)` assembled from coefficients `a0` on the supports
avoiding coordinate `0` and `a1` on the supports containing it (through `noHeadSupportEquiv` and
`headSupportEquiv`). -/
noncomputable def ars02AssembleCoeff {n k : ℕ} {G : Type*}
    [AddCommGroup G] (hhalf : 2 * (k + 1) ≤ n + 1)
    (a0 : ars02Supports n (k + 1) → G) (a1 : ars02Supports n k → G) :
    ars02Supports (n + 1) (k + 1) → G := fun S =>
  if h : 0 ∉ S.1 then
    a0 ((noHeadSupportEquiv hhalf).symm ⟨S, h⟩)
  else
    a1 ((headSupportEquiv hhalf).symm ⟨S, by
      simp only [not_not] at h
      exact h⟩)

lemma ars02AssembleCoeff_noHead {n k : ℕ} {G : Type*} [AddCommGroup G]
    (hhalf : 2 * (k + 1) ≤ n + 1)
    (a0 : ars02Supports n (k + 1) → G) (a1 : ars02Supports n k → G)
    (S : ars02Supports n (k + 1)) :
    ars02AssembleCoeff hhalf a0 a1 (noHeadSupportEquiv hhalf S) = a0 S := by
  rw [ars02AssembleCoeff, dite_eq_left (noHeadSupportEquiv hhalf S).2]
  exact congrArg a0 ((noHeadSupportEquiv hhalf).symm_apply_apply S)

lemma ars02AssembleCoeff_head {n k : ℕ} {G : Type*} [AddCommGroup G]
    (hhalf : 2 * (k + 1) ≤ n + 1)
    (a0 : ars02Supports n (k + 1) → G) (a1 : ars02Supports n k → G)
    (S : ars02Supports n k) :
    ars02AssembleCoeff hhalf a0 a1 (headSupportEquiv hhalf S) = a1 S := by
  rw [ars02AssembleCoeff, dite_eq_right (not_not.mpr (headSupportEquiv hhalf S).2)]
  exact congrArg a1 ((headSupportEquiv hhalf).symm_apply_apply S)

lemma ars02EvaluationHom_liftSlice_general {n r : ℕ} {G : Type*}
    [AddCommGroup G] (hhalf : 2 * r ≤ n + 1)
    (a : ars02Supports (n + 1) r → G) (x : Slice n r) :
    ars02EvaluationHom a (liftSlice x) =
      ars02EvaluationHom (fun S => a (noHeadSupportEquiv hhalf S)) x := by
  classical
  have hfiber := ars02IncidenceSum_liftHeadFiber (r := r) hhalf a
    (liftSlice x).1 x.1 (fun S => liftHead_subset_liftSlice_iff x)
  have hsplit :
      (∑ S : ars02Supports (n + 1) r,
        if S.1 ⊆ (liftSlice x).1 then a S else 0) =
        (∑ S : ars02Supports (n + 1) r,
          if 0 ∉ S.1 then
            (if S.1 ⊆ (liftSlice x).1 then a S else 0) else 0) := by
    apply Finset.sum_congr rfl
    intro S hS
    by_cases h0S : 0 ∈ S.1
    · have hnot : ¬ S.1 ⊆ (liftSlice x).1 := by
        intro hsub
        exact zero_not_mem_liftSlice x (hsub h0S)
      simp [h0S, hnot]
    · simp [h0S]
  rw [ars02EvaluationHom_apply]
  change (∑ S : ars02Supports (n + 1) r,
      if S.1 ⊆ (liftSlice x).1 then a S else 0) = _
  rw [hsplit, hfiber]
  rfl

lemma ars02EvaluationHom_assemble_liftSlice {n k : ℕ} {G : Type*}
    [AddCommGroup G] (hhalf : 2 * (k + 1) ≤ n + 1)
    (a0 : ars02Supports n (k + 1) → G) (a1 : ars02Supports n k → G)
    (x : Slice n (k + 1)) :
    ars02EvaluationHom (ars02AssembleCoeff hhalf a0 a1) (liftSlice x) =
      ars02EvaluationHom a0 x := by
  classical
  have htransport : ∀ S : Finset (Fin n),
      liftHead S ⊆ (liftSlice x).1 ↔ S ⊆ x.1 :=
    fun S => liftHead_subset_liftSlice_iff x
  have hfiber := ars02IncidenceSum_liftHeadFiber (r := k + 1) hhalf
    (ars02AssembleCoeff hhalf a0 a1) (liftSlice x).1 x.1 htransport
  have hsplit :
      (∑ S : ars02Supports (n + 1) (k + 1),
        if S.1 ⊆ (liftSlice x).1 then
          ars02AssembleCoeff hhalf a0 a1 S else 0) =
        (∑ S : ars02Supports (n + 1) (k + 1),
          if 0 ∉ S.1 then
            (if S.1 ⊆ (liftSlice x).1 then
              ars02AssembleCoeff hhalf a0 a1 S else 0) else 0) := by
    apply Finset.sum_congr rfl
    intro S hS
    by_cases h0S : 0 ∈ S.1
    · have hnot : ¬ S.1 ⊆ (liftSlice x).1 := by
        intro hsub
        exact zero_not_mem_liftSlice x (hsub h0S)
      simp [h0S, hnot]
    · simp [h0S]
  rw [ars02EvaluationHom_apply]
  change (∑ S : ars02Supports (n + 1) (k + 1),
      if S.1 ⊆ (liftSlice x).1 then
        ars02AssembleCoeff hhalf a0 a1 S else 0) = _
  rw [hsplit, hfiber]
  apply Finset.sum_congr rfl
  intro S hS
  rw [ars02AssembleCoeff_noHead]

lemma ars02EvaluationHom_assemble_headSlice {n k : ℕ} {G : Type*}
    [AddCommGroup G] (hhalf : 2 * (k + 1) ≤ n + 1)
    (a0 : ars02Supports n (k + 1) → G) (a1 : ars02Supports n k → G)
    (x : Slice n k) :
    ars02EvaluationHom (ars02AssembleCoeff hhalf a0 a1) (headSlice x) =
      ars02CrossEvaluation a0 x + ars02EvaluationHom a1 x := by
  classical
  rw [ars02EvaluationHom_headSlice hhalf]
  rw [ars02CrossEvaluation]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro S hS
    rw [ars02AssembleCoeff_noHead]
  · apply Finset.sum_congr rfl
    intro S hS
    rw [ars02AssembleCoeff_head]

lemma liftSlice_dropSlice {n k : ℕ} (x : Slice (n + 1) k) (h0 : 0 ∉ x.1) :
    liftSlice (dropSlice x h0) = x := by
  apply Subtype.ext
  dsimp [liftSlice, dropSlice]
  exact liftHead_dropHead h0

lemma headSlice_dropHeadSlice {n k : ℕ}
    (x : Slice (n + 1) (k + 1)) (h0 : 0 ∈ x.1) :
    headSlice (dropHeadSlice x h0) = x := by
  apply Subtype.ext
  change headSupport (dropHead x.1) = x.1
  exact headSupport_dropHead h0

lemma ars02EvaluationHom_surjective_succ_of {n k : ℕ} {G : Type*}
    [AddCommGroup G] (hhalf : 2 * (k + 1) ≤ n + 1)
    (h0 : Function.Surjective
      (ars02EvaluationHom (n := n) (k := k + 1) (G := G)))
    (h1 : Function.Surjective
      (ars02EvaluationHom (n := n) (k := k) (G := G))) :
    Function.Surjective
      (ars02EvaluationHom (n := n + 1) (k := k + 1) (G := G)) := by
  intro f
  let f0 : Slice n (k + 1) → G := fun x => f (liftSlice x)
  obtain ⟨a0, ha0⟩ := h0 f0
  let g : Slice n k → G := fun x =>
    f (headSlice x) - ars02CrossEvaluation a0 x
  obtain ⟨a1, ha1⟩ := h1 g
  let a := ars02AssembleCoeff hhalf a0 a1
  refine ⟨a, ?_⟩
  funext x
  by_cases hzero : 0 ∉ x.1
  · have hx : liftSlice (dropSlice x hzero) = x := liftSlice_dropSlice x hzero
    rw [← hx, ars02EvaluationHom_assemble_liftSlice]
    exact congrFun ha0 (dropSlice x hzero)
  · have hmem : 0 ∈ x.1 := by
      by_contra hmem
      exact hzero hmem
    have hx : headSlice (dropHeadSlice x hmem) = x :=
      headSlice_dropHeadSlice x hmem
    rw [← hx, ars02EvaluationHom_assemble_headSlice]
    rw [congrFun ha1 (dropHeadSlice x hmem)]
    dsimp [g]
    abel

lemma ars02EvaluationHom_injective_succ_of {n k : ℕ} {G : Type*}
    [AddCommGroup G] (hhalf : 2 * (k + 1) ≤ n + 1)
    (h0 : Function.Injective
      (ars02EvaluationHom (n := n) (k := k + 1) (G := G)))
    (h1 : Function.Injective
      (ars02EvaluationHom (n := n) (k := k) (G := G))) :
    Function.Injective
      (ars02EvaluationHom (n := n + 1) (k := k + 1) (G := G)) := by
  intro a b hab
  let a0 : ars02Supports n (k + 1) → G := fun S =>
    a (noHeadSupportEquiv hhalf S)
  let b0 : ars02Supports n (k + 1) → G := fun S =>
    b (noHeadSupportEquiv hhalf S)
  let a1 : ars02Supports n k → G := fun S =>
    a (headSupportEquiv hhalf S)
  let b1 : ars02Supports n k → G := fun S =>
    b (headSupportEquiv hhalf S)
  have hab0 : a0 = b0 := by
    apply h0
    funext x
    rw [← ars02EvaluationHom_liftSlice_general hhalf a (x := x)]
    rw [← ars02EvaluationHom_liftSlice_general hhalf b (x := x)]
    exact congrFun hab (liftSlice x)
  have hab1 : a1 = b1 := by
    apply h1
    funext x
    have ha := ars02EvaluationHom_headSlice hhalf a x
    have hb := ars02EvaluationHom_headSlice hhalf b x
    have heval := congrFun hab (headSlice x)
    rw [ha, hb] at heval
    change ars02CrossEvaluation a0 x + ars02EvaluationHom a1 x =
      ars02CrossEvaluation b0 x + ars02EvaluationHom b1 x at heval
    rw [hab0] at heval
    exact add_left_cancel heval
  funext S
  by_cases hzero : 0 ∉ S.1
  · have hS : ars02AssembleCoeff hhalf a0 a1 S = a S := by
      simp [ars02AssembleCoeff, hzero, a0]
    have hT : ars02AssembleCoeff hhalf b0 b1 S = b S := by
      simp [ars02AssembleCoeff, hzero, b0]
    rw [← hS, ← hT, hab0, hab1]
  · have hmem : 0 ∈ S.1 := by
      by_contra hmem
      exact hzero hmem
    have hS : ars02AssembleCoeff hhalf a0 a1 S = a S := by
      simp [ars02AssembleCoeff, hmem, a1]
    have hT : ars02AssembleCoeff hhalf b0 b1 S = b S := by
      simp [ars02AssembleCoeff, hmem, b1]
    rw [← hS, ← hT, hab0, hab1]

lemma ars02Support_zero_iff {n : ℕ} (S : Finset (Fin n)) :
    ars02Support (n := n) (k := 0) S ↔ S = ∅ := by
  constructor
  · intro h
    have hcard : S.card ≤ 0 := h.1.trans (min_le_left 0 n)
    exact Finset.card_eq_zero.mp (by omega)
  · intro h
    subst S
    constructor
    · simp
    · intro i hi
      simp [reverseFinset, prefixCount]

lemma ars02Supports_zero_eq_singleton (n : ℕ) :
    ars02Supports n 0 = {∅} := by
  ext S
  rw [mem_ars02Supports_iff, ars02Support_zero_iff]
  simp

lemma ars02EvaluationHom_bijective_zero {n : ℕ} {G : Type*} [AddCommGroup G] :
    Function.Bijective (ars02EvaluationHom (n := n) (k := 0) (G := G)) := by
  classical
  let S0 : ars02Supports n 0 := ⟨∅, by
    rw [mem_ars02Supports_iff, ars02Support_zero_iff]
    ⟩
  let x0 : Slice n 0 := ⟨∅, by simp⟩
  have hS : ∀ S : ars02Supports n 0, S = S0 := by
    intro S
    apply Subtype.ext
    have hempty : S.1 = ∅ :=
      (ars02Support_zero_iff S.1).mp ((mem_ars02Supports_iff S.1).mp S.2)
    simpa [S0] using hempty
  have huniv : (Finset.univ : Finset (ars02Supports n 0)) = {S0} := by
    ext S
    simp [hS S]
  have hx : ∀ x : Slice n 0, x = x0 := by
    intro x
    apply Subtype.ext
    exact Finset.card_eq_zero.mp x.2
  constructor
  · intro a b hab
    funext S
    have hval := congrFun hab x0
    simp only [ars02EvaluationHom_apply] at hval
    rw [huniv] at hval
    have hval' : a S0 = b S0 := by
      simpa [S0] using hval
    calc
      a S = a S0 := congrArg a (hS S)
      _ = b S0 := hval'
      _ = b S := congrArg b (hS S).symm
  · intro f
    let a : ars02Supports n 0 → G := fun _ => f x0
    refine ⟨a, ?_⟩
    funext x
    rw [hx x]
    rw [ars02EvaluationHom_apply]
    rw [huniv]
    simp [a, S0]

lemma ars02EvaluationHom_bijective_compl_of {n k : ℕ} {G : Type*} [AddCommGroup G]
    (hkn : k ≤ n)
    (hcomp : Function.Bijective
      (ars02EvaluationHom (n := n) (k := n - k) (G := G))) :
    Function.Bijective
      (ars02EvaluationHom (n := n) (k := k) (G := G)) := by
  constructor
  · intro a b hab
    have hMaMb : ars02MobiusCoeff a = ars02MobiusCoeff b := by
      apply hcomp.1
      funext y
      rw [← ars02EvaluationHom_compl_mobius hkn a y]
      rw [← ars02EvaluationHom_compl_mobius hkn b y]
      exact congrFun hab (Slice.complInv hkn y)
    calc
      a = ars02MobiusCoeffBack (ars02MobiusCoeff a) :=
        (ars02MobiusCoeffBack_left hkn a).symm
      _ = ars02MobiusCoeffBack (ars02MobiusCoeff b) := congrArg _ hMaMb
      _ = b := ars02MobiusCoeffBack_left hkn b
  · intro f
    let g : Slice n (n - k) → G := fun y =>
      f (Slice.complInv hkn y)
    obtain ⟨b, hb⟩ := hcomp.2 g
    let a : ars02Supports n k → G := ars02MobiusCoeffBack b
    refine ⟨a, ?_⟩
    funext x
    calc
      ars02EvaluationHom a x =
          ars02EvaluationHom a (Slice.complInv hkn (Slice.compl x)) := by
            rw [Slice.complInv_compl]
      _ = ars02EvaluationHom (ars02MobiusCoeff a) (Slice.compl x) :=
        ars02EvaluationHom_compl_mobius hkn a (Slice.compl x)
      _ = ars02EvaluationHom b (Slice.compl x) := by
        rw [ars02MobiusCoeff_right hkn b]
      _ = g (Slice.compl x) := congrFun hb (Slice.compl x)
      _ = f x := by
        simp [g, Slice.complInv_compl]

/-- Anstee–Rónyai–Sali: for `k ≤ n`, every function `Slice n k → G` into an abelian group is a
unique `G`-combination `x ↦ ∑_{S ⊆ x} a S` of the monomials indexed by the ARS02 supports. -/
theorem ars02EvaluationHom_bijective {n k : ℕ} {G : Type*} [AddCommGroup G]
    (hkn : k ≤ n) :
    Function.Bijective (ars02EvaluationHom (n := n) (k := k) (G := G)) := by
  induction n generalizing k with
  | zero =>
      have hk : k = 0 := by omega
      subst k
      exact ars02EvaluationHom_bijective_zero
  | succ n ih =>
      by_cases hk : k = 0
      · subst k
        exact ars02EvaluationHom_bijective_zero
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        by_cases hhalf : 2 * (r + 1) ≤ n + 1
        · have h0 := ih (k := r + 1) (by omega)
          have h1 := ih (k := r) (by omega)
          exact ⟨
            ars02EvaluationHom_injective_succ_of hhalf h0.1 h1.1,
            ars02EvaluationHom_surjective_succ_of hhalf h0.2 h1.2⟩
        · have hcomp : Function.Bijective
              (ars02EvaluationHom (n := n + 1) (k := n - r) (G := G)) := by
            by_cases hm0 : n - r = 0
            · rw [hm0]
              exact ars02EvaluationHom_bijective_zero
            · obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hm0
              have h0 := ih (k := s + 1) (by omega)
              have h1 := ih (k := s) (by omega)
              have hhalf' : 2 * (s + 1) ≤ n + 1 := by omega
              rw [hs]
              exact
                ⟨
                  ars02EvaluationHom_injective_succ_of hhalf' h0.1 h1.1,
                  ars02EvaluationHom_surjective_succ_of hhalf' h0.2 h1.2⟩
          have hparam : n + 1 - (r + 1) = n - r := by omega
          have hcomp' : Function.Bijective
              (ars02EvaluationHom (n := n + 1) (k := n + 1 - (r + 1)) (G := G)) := by
            rw [hparam]
            exact hcomp
          exact ars02EvaluationHom_bijective_compl_of (k := r + 1) (by omega) hcomp'

end Slice.LowDegreeTest
