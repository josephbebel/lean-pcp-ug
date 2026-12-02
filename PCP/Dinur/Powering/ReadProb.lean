import PCP.Dinur.Powering.MultisetSoundness

/-!
# Reading counts and probabilities over occurrence walks

This file defines, for the occurrence-walk model of `PCP.Dinur.Powering.Multiset` (constraint
graphs with multiset edges, walks choosing one of `d` darts at each step), the reading counts and
probabilities used in the first-moment estimate of Dinur's powering lemma. They are the analogues
of `readCount`, `readProb` and `readProbSeated` of `PCP.Dinur.SelfLoop.Eq9Binomial`, and are
built from `walkEnd`, `walkCount`, `ballFinset`, `opinionAt`, `popularCount` and `popularOpinion`
without going through `PoweringData`.

* `readCountOcc t σ̃ k m a` counts the length-`k` dart-choice sequences from `m` whose endpoint's
  opinion assigns `a` to `m`. At `k = ballRadius t` it is `popularCount`, by definition
  (`popularCount_eq_readCountOcc`).
* `readProbOcc … k m a := readCountOcc … / dᵏ` is the corresponding probability; for `d > 0` the
  `|Σ|` values sum to `1` (`sum_readProbOcc_eq_one`).
* `readCountSeatedOcc` additionally requires `m` to lie in the ball of the reading endpoint
  (`m ∈ ballFinset … (walkEnd … m c)`), as in the conjuncts of `hitByEdge`
  (`PCP.Dinur.Powering.MultisetSoundness`). For `k ≤ ballRadius t` this condition always holds
  (`readCountSeatedOcc_eq_readCountOcc`), by reversing the walk, using that the adjacency matrix
  is symmetric.
* `inv_card_le_readProbOcc_popular`: the plurality value's reading probability is at least the
  average `1/|Σ|`.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph
namespace MultisetPowering

open scoped BigOperators Matrix

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-! ## Walk-count symmetry (walk reversal via the symmetric adjacency matrix) -/

omit [Fintype S] [DecidableEq S] in
/-- **Occurrence-walk counts are symmetric.**  `walkCount k u v = walkCount k v u`,
because the walk-count matrix is the `k`-th power of the symmetric adjacency
matrix `adjCountMatrix`, and powers of a symmetric matrix are symmetric. -/
theorem walkCount_symm (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (k : ℕ) (u v : V) :
    walkCount G hreg k u v = walkCount G hreg k v u := by
  have hAsymm : G.adjCountMatrixᵀ = G.adjCountMatrix := G.isSymm_adjCountMatrix
  have ht : (G.adjCountMatrix ^ k)ᵀ = G.adjCountMatrix ^ k := by
    rw [Matrix.transpose_pow, hAsymm]
  have hsym : (G.adjCountMatrix ^ k) u v = (G.adjCountMatrix ^ k) v u := by
    calc (G.adjCountMatrix ^ k) u v
        = (G.adjCountMatrix ^ k)ᵀ v u := (Matrix.transpose_apply _ v u).symm
      _ = (G.adjCountMatrix ^ k) v u := by rw [ht]
  have hR : (walkCount G hreg k u v : ℝ) = (walkCount G hreg k v u : ℝ) := by
    rw [← adjCountMatrix_pow_apply_eq_walkCount G hreg k u v,
        ← adjCountMatrix_pow_apply_eq_walkCount G hreg k v u, hsym]
  exact_mod_cast hR

omit [Fintype S] [DecidableEq S] in
/-- **Reachability is symmetric within the ball radius.**  The endpoint
`w = walkEnd k m c` of a length-`k` occurrence walk from `m` (with
`k ≤ ballRadius t`) seats `m` in its own ball: reversing the walk (via
`walkCount_symm`) yields a length-`k` walk `w → m`, so `m ∈ ballFinset t w`. -/
theorem m_mem_ballFinset_walkEnd (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t k : ℕ) (m : V) (c : Fin k → Fin d)
    (hk : k ≤ ballRadius t) :
    m ∈ ballFinset G hreg t (walkEnd G hreg k m c) := by
  classical
  set w := walkEnd G hreg k m c with hw
  have hpos : 0 < walkCount G hreg k m w := by
    unfold walkCount
    rw [Fintype.card_pos_iff]
    exact ⟨⟨c, hw.symm⟩⟩
  have hpos' : 0 < walkCount G hreg k w m := by
    rw [walkCount_symm]; exact hpos
  unfold walkCount at hpos'
  rw [Fintype.card_pos_iff] at hpos'
  obtain ⟨⟨c', hc'⟩⟩ := hpos'
  rw [mem_ballFinset]
  exact ⟨k, Finset.mem_range.mpr (by omega), c', hc'⟩

/-! ## The reading count and probability -/

/-- **Reading count.** `readCountOcc t σ̃ k m a` is the number of length-`k` dart-choice
sequences `c : Fin k → Fin d` whose walk from `m` ends at a vertex `w = walkEnd k m c` with
`opinionAt … w m = a` (the endpoint's opinion of the start vertex `m` equals `a`). The
occurrence-walk analogue of `PoweringData.readCount`. -/
noncomputable def readCountOcc [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (k : ℕ) (m : V)
    (a : S) : ℕ :=
  ((Finset.univ : Finset (Fin k → Fin d)).filter
    (fun c => opinionAt G hreg t sigmaTilde (walkEnd G hreg k m c) m = a)).card

omit [Fintype V] [Fintype S] in
/-- At the radius `k = ballRadius t`, the reading count is `popularCount`, by definition. -/
theorem popularCount_eq_readCountOcc [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (m : V) (a : S) :
    popularCount G hreg t sigmaTilde m a =
      readCountOcc G hreg t sigmaTilde (ballRadius t) m a := rfl

omit [Fintype V] [Fintype S] in
/-- The reading count never exceeds the number `dᵏ` of length-`k` dart-choice
sequences. -/
theorem readCountOcc_le [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (k : ℕ) (m : V)
    (a : S) :
    readCountOcc G hreg t sigmaTilde k m a ≤ d ^ k := by
  unfold readCountOcc
  calc ((Finset.univ : Finset (Fin k → Fin d)).filter _).card
      ≤ (Finset.univ : Finset (Fin k → Fin d)).card := Finset.card_filter_le _ _
    _ = d ^ k := by rw [Finset.card_univ]; simp

omit [Fintype V] in
/-- **Total reading count `= dᵏ`.**  Every dart-choice sequence reads `m` at
exactly one symbol, so partitioning the `dᵏ` sequences by the read value recovers
the full count. -/
theorem sum_readCountOcc_eq_pow [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (k : ℕ) (m : V) :
    ∑ a : S, readCountOcc G hreg t sigmaTilde k m a = d ^ k := by
  unfold readCountOcc
  rw [← Finset.card_eq_sum_card_fiberwise
    (f := fun c => opinionAt G hreg t sigmaTilde (walkEnd G hreg k m c) m)
    (s := (Finset.univ : Finset (Fin k → Fin d)))
    (t := (Finset.univ : Finset S)) (fun _ _ => Finset.mem_univ _)]
  rw [Finset.card_univ]; simp

/-- **Reading probability** `readProbOcc … k m a := readCountOcc … / dᵏ`. -/
noncomputable def readProbOcc [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (k : ℕ) (m : V)
    (a : S) : ℝ :=
  (readCountOcc G hreg t sigmaTilde k m a : ℝ) / (d : ℝ) ^ k

omit [Fintype V] [Fintype S] in
/-- The reading probability is nonnegative. -/
theorem readProbOcc_nonneg [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (k : ℕ) (m : V)
    (a : S) :
    0 ≤ readProbOcc G hreg t sigmaTilde k m a := by
  unfold readProbOcc
  apply div_nonneg
  · exact_mod_cast Nat.zero_le _
  · positivity

omit [Fintype V] [Fintype S] in
/-- The reading probability is at most `1` (the count is at most `dᵏ`). -/
theorem readProbOcc_le_one [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (k : ℕ) (m : V)
    (a : S) :
    readProbOcc G hreg t sigmaTilde k m a ≤ 1 := by
  unfold readProbOcc
  rcases Nat.eq_zero_or_pos (d ^ k) with h0 | hpos
  · have hcnt : readCountOcc G hreg t sigmaTilde k m a = 0 :=
      Nat.le_zero.mp (le_trans (readCountOcc_le G hreg t sigmaTilde k m a) (le_of_eq h0))
    rw [hcnt]; simp
  · have hposR : (0 : ℝ) < (d : ℝ) ^ k := by
      rw [← Nat.cast_pow]; exact_mod_cast hpos
    rw [div_le_one hposR]
    have := readCountOcc_le G hreg t sigmaTilde k m a
    calc (readCountOcc G hreg t sigmaTilde k m a : ℝ) ≤ ((d ^ k : ℕ) : ℝ) := by
          exact_mod_cast this
      _ = (d : ℝ) ^ k := by rw [Nat.cast_pow]

omit [Fintype V] in
/-- **The `|Σ|` reading probabilities form a distribution** (for `d > 0`):
`∑_a readProbOcc … k m a = 1`. -/
theorem sum_readProbOcc_eq_one [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (hd : 0 < d) (k : ℕ)
    (m : V) :
    ∑ a : S, readProbOcc G hreg t sigmaTilde k m a = 1 := by
  have hdk : (d : ℝ) ^ k ≠ 0 := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    positivity
  unfold readProbOcc
  rw [← Finset.sum_div]
  rw [div_eq_one_iff_eq hdk]
  rw [← Nat.cast_sum, sum_readCountOcc_eq_pow G hreg t sigmaTilde k m, Nat.cast_pow]

/-! ## Ball-seated reading counts and probabilities -/

/-- **Ball-seated reading count.**  As `readCountOcc`, but the reading endpoint
`w = walkEnd k m c` must seat `m` (`m ∈ ballFinset t w`).  The conjunct
pair `(opinion-match ∧ ball-membership)` matches the two conjuncts of `hitByEdge`
(`PCP.Dinur.Powering.MultisetSoundness`), where the reader `w` seats the
read vertex `m` via `m ∈ ballFinset t w`. -/
noncomputable def readCountSeatedOcc [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (k : ℕ) (m : V)
    (a : S) : ℕ :=
  ((Finset.univ : Finset (Fin k → Fin d)).filter
    (fun c => opinionAt G hreg t sigmaTilde (walkEnd G hreg k m c) m = a ∧
      m ∈ ballFinset G hreg t (walkEnd G hreg k m c))).card

omit [Fintype S] in
/-- **The ball condition is automatic for `k ≤ ballRadius t`.** Every length-`k` walk endpoint
`w = walkEnd k m c` has the start `m` in its ball (`m_mem_ballFinset_walkEnd`), so the seated
count equals the plain reading count. -/
theorem readCountSeatedOcc_eq_readCountOcc [Nonempty S] (G : ConstraintGraph V S)
    {d : ℕ} (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (k : ℕ) (m : V)
    (a : S) (hk : k ≤ ballRadius t) :
    readCountSeatedOcc G hreg t sigmaTilde k m a =
      readCountOcc G hreg t sigmaTilde k m a := by
  unfold readCountSeatedOcc readCountOcc
  refine congrArg Finset.card (Finset.filter_congr fun c _ => ?_)
  have hball : m ∈ ballFinset G hreg t (walkEnd G hreg k m c) :=
    m_mem_ballFinset_walkEnd G hreg t k m c hk
  simp only [hball, and_true]

/-- **Ball-seated reading probability** `readProbSeatedOcc … := readCountSeatedOcc … / dᵏ`. -/
noncomputable def readProbSeatedOcc [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (k : ℕ) (m : V)
    (a : S) : ℝ :=
  (readCountSeatedOcc G hreg t sigmaTilde k m a : ℝ) / (d : ℝ) ^ k

omit [Fintype S] in
/-- For `k ≤ ballRadius t`, `readProbSeatedOcc = readProbOcc`. -/
theorem readProbSeatedOcc_eq_readProbOcc [Nonempty S] (G : ConstraintGraph V S)
    {d : ℕ} (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (k : ℕ) (m : V)
    (a : S) (hk : k ≤ ballRadius t) :
    readProbSeatedOcc G hreg t sigmaTilde k m a =
      readProbOcc G hreg t sigmaTilde k m a := by
  unfold readProbSeatedOcc readProbOcc
  rw [readCountSeatedOcc_eq_readCountOcc G hreg t sigmaTilde k m a hk]

/-! ## The plurality value reads with probability at least `1/|Σ|` -/

omit [Fintype V] in
/-- **`popularOpinion` maximises `popularCount`.**  The plurality symbol
`popularOpinion m` has the largest length-`ballRadius t` reading count. -/
theorem popularCount_le_popularOpinion [Nonempty S] (G : ConstraintGraph V S)
    {d : ℕ} (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (m : V) (a : S) :
    popularCount G hreg t sigmaTilde m a ≤
      popularCount G hreg t sigmaTilde m (popularOpinion G hreg t sigmaTilde m) := by
  have hspec := ((Finset.univ : Finset S).exists_max_image
    (popularCount G hreg t sigmaTilde m) Finset.univ_nonempty).choose_spec
  exact hspec.2 a (Finset.mem_univ a)

omit [Fintype V] in
/-- The plurality value's length-`ballRadius t` reading probability is at least `1/|Σ|` (for
`d > 0`): the maximum of a distribution over `|Σ|` values is at least their average. The
occurrence-walk analogue of `inv_card_le_selfLoopPopular`. -/
theorem inv_card_le_readProbOcc_popular [Nonempty S] (G : ConstraintGraph V S)
    {d : ℕ} (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (hd : 0 < d) (m : V) :
    1 / (Fintype.card S : ℝ) ≤
      readProbOcc G hreg t sigmaTilde (ballRadius t) m
        (popularOpinion G hreg t sigmaTilde m) := by
  have hcardS : (0 : ℝ) < (Fintype.card S : ℝ) := by
    have : 0 < Fintype.card S := Fintype.card_pos
    exact_mod_cast this
  have hdkR : (0 : ℝ) < (d : ℝ) ^ (ballRadius t) := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    positivity
  set σm := popularOpinion G hreg t sigmaTilde m with hσm
  -- σm dominates every symbol's reading probability
  have hdom : ∀ a : S, readProbOcc G hreg t sigmaTilde (ballRadius t) m a ≤
      readProbOcc G hreg t sigmaTilde (ballRadius t) m σm := by
    intro a
    unfold readProbOcc
    rw [div_le_div_iff_of_pos_right hdkR]
    have hle : readCountOcc G hreg t sigmaTilde (ballRadius t) m a ≤
        readCountOcc G hreg t sigmaTilde (ballRadius t) m σm := by
      rw [← popularCount_eq_readCountOcc, ← popularCount_eq_readCountOcc, hσm]
      exact popularCount_le_popularOpinion G hreg t sigmaTilde m a
    exact_mod_cast hle
  -- 1 = ∑_a readProbOcc a ≤ ∑_a readProbOcc σm = |Σ| · readProbOcc σm
  have hsum : (1 : ℝ) ≤
      (Fintype.card S : ℝ) * readProbOcc G hreg t sigmaTilde (ballRadius t) m σm := by
    calc (1 : ℝ)
        = ∑ a : S, readProbOcc G hreg t sigmaTilde (ballRadius t) m a :=
          (sum_readProbOcc_eq_one G hreg t sigmaTilde hd (ballRadius t) m).symm
      _ ≤ ∑ _a : S, readProbOcc G hreg t sigmaTilde (ballRadius t) m σm :=
          Finset.sum_le_sum fun a _ => hdom a
      _ = (Fintype.card S : ℝ) *
            readProbOcc G hreg t sigmaTilde (ballRadius t) m σm := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [one_div, inv_le_iff_one_le_mul₀ hcardS, mul_comm]
  exact hsum

end MultisetPowering
end ConstraintGraph
end
end PCP.Dinur
