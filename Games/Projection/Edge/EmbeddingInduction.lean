import Games.Projection.Edge.CoordinateEmbedding

/-!
# Coordinate induction from edge embeddings

Iterates the one-coordinate bound `Pr[win insert j I] ≤ (value(G) + ε) · Pr[win I]` of
`Games.Projection.Edge.CoordinateEmbedding` over a list of coordinates.  If, for every prefix
of won coordinates and every next coordinate, the conditioned coordinate transcript embeds with
error `ε`, then every strategy of the repeated edge-sampled game `G^n` wins with probability at
most `(value(G) + ε)^n` (`parallelRepeat_value_le_pow_of_prefix_embeddings'`); with `ε = δ/2`
and `value(G) ≤ 1 − δ` this is `(1 − δ/2)^n`
(`parallelRepeat_value_le_gap_pow_of_prefix_embeddings`).
-/

namespace Games

noncomputable section

namespace EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A]

/-- The set of coordinates appearing in a list, built by inserting the list's entries one at a
time; it equals `js.toFinset` (`coordinateListSet_eq_toFinset`). -/
def coordinateListSet {n : ℕ} : List (Fin n) → Finset (Fin n)
  | [] => ∅
  | j :: js => insert j (coordinateListSet js)

@[simp]
theorem coordinateListSet_nil {n : ℕ} :
    coordinateListSet ([] : List (Fin n)) = ∅ := rfl

@[simp]
theorem coordinateListSet_cons {n : ℕ} (j : Fin n) (js : List (Fin n)) :
    coordinateListSet (j :: js) = insert j (coordinateListSet js) := rfl

@[simp]
theorem coordinateListSet_eq_toFinset {n : ℕ} (js : List (Fin n)) :
    coordinateListSet js = js.toFinset := by
  induction js with
  | nil =>
      simp
  | cons j js ih =>
      simp [ih]

@[simp]
theorem coordinateListSet_univ_toList {n : ℕ} :
    coordinateListSet (Finset.univ : Finset (Fin n)).toList = Finset.univ := by
  simp

@[simp]
theorem univ_toList_length_fin (n : ℕ) :
    (Finset.univ : Finset (Fin n)).toList.length = n := by
  rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin]

omit [DecidableEq A] in
/-- Iterating the one-step edge-embedding bound over a list `js` of coordinates: if every
prefix event has nonzero probability and every conditioned coordinate-`j` transcript embeds with
error `η j`, then `Pr[win js] ≤ ∏_{j ∈ js} (value(G) + η j)`. -/
theorem rawWinsOnProb_coordinateListSet_le_prod
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B] (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (η : Fin n → ℝ)
    (hη : ∀ j, 0 ≤ η j)
    (js : List (Fin n))
    (hnz : ∀ ks : List (Fin n),
      G.rawWinsOnProbNNReal n σ (coordinateListSet ks) ≠ 0)
    (hemb :
      ∀ (ks : List (Fin n)) (j : Fin n),
        EdgeEmbedding G
          (G.conditionedCoordinateTranscript n σ (coordinateListSet ks) (hnz ks) j)
          (η j)) :
    G.rawWinsOnProb n σ (coordinateListSet js) ≤
      (js.map fun j => G.value + η j).prod := by
  induction js with
  | nil =>
      simp
  | cons j js ih =>
      calc
        G.rawWinsOnProb n σ (coordinateListSet (j :: js))
            ≤ (G.value + η j) *
                G.rawWinsOnProb n σ (coordinateListSet js) := by
              simp only [coordinateListSet_cons]
              exact
                G.rawWinsOnProb_insert_le_value_add_error_mul
                  n σ (coordinateListSet js) (hnz js) j (hemb js j)
        _ ≤ (G.value + η j) * (js.map fun j => G.value + η j).prod := by
              exact mul_le_mul_of_nonneg_left ih
                (add_nonneg G.value_nonneg (hη j))
        _ = ((j :: js).map fun j => G.value + η j).prod := by
              simp

omit [DecidableEq A] in
/-- Constant-error version of `rawWinsOnProb_coordinateListSet_le_prod`:
`Pr[win js] ≤ (value(G) + ε)^(length js)`. -/
theorem rawWinsOnProb_coordinateListSet_le_pow
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B] (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {ε : ℝ} (hε : 0 ≤ ε)
    (js : List (Fin n))
    (hnz : ∀ ks : List (Fin n),
      G.rawWinsOnProbNNReal n σ (coordinateListSet ks) ≠ 0)
    (hemb :
      ∀ (ks : List (Fin n)) (j : Fin n),
        EdgeEmbedding G
          (G.conditionedCoordinateTranscript n σ (coordinateListSet ks) (hnz ks) j)
          ε) :
    G.rawWinsOnProb n σ (coordinateListSet js) ≤
      (G.value + ε) ^ js.length := by
  have hprod :=
    G.rawWinsOnProb_coordinateListSet_le_prod n σ (fun _ => ε) (fun _ => hε)
      js hnz hemb
  have hprod_eq :
      (js.map fun _ => G.value + ε).prod = (G.value + ε) ^ js.length := by
    induction js with
    | nil =>
        simp
    | cons j js ih =>
        simp [pow_succ, mul_comm]
  simpa [hprod_eq] using hprod

omit [DecidableEq A] in
/-- The constant-error coordinate induction over all `n` coordinates: the repeated strategy wins
with probability at most `(value(G) + ε)^n`. -/
theorem rawRepeatWinProb_le_pow_of_prefix_embeddings
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B] (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hnz : ∀ ks : List (Fin n),
      G.rawWinsOnProbNNReal n σ (coordinateListSet ks) ≠ 0)
    (hemb :
      ∀ (ks : List (Fin n)) (j : Fin n),
        EdgeEmbedding G
          (G.conditionedCoordinateTranscript n σ (coordinateListSet ks) (hnz ks) j)
          ε) :
    G.rawRepeatWinProb n σ ≤ (G.value + ε) ^ n := by
  let js := (Finset.univ : Finset (Fin n)).toList
  have hbound :=
    G.rawWinsOnProb_coordinateListSet_le_pow n σ hε js hnz hemb
  calc
    G.rawRepeatWinProb n σ
        = G.rawWinsOnProb n σ Finset.univ := by
          rw [← G.rawWinsOnProb_univ_eq_rawRepeatWinProb n σ]
    _ = G.rawWinsOnProb n σ (coordinateListSet js) := by
          simp [js]
    _ ≤ (G.value + ε) ^ js.length := hbound
    _ = (G.value + ε) ^ n := by
          simp [js]

omit [DecidableEq A] in
/-- `rawRepeatWinProb_le_pow_of_prefix_embeddings` assuming only that the full win event has
nonzero probability; the prefix events then have nonzero probability by monotonicity. -/
theorem rawRepeatWinProb_le_pow_of_prefix_embeddings_of_full_nonzero
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B] (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hfull : G.rawWinsOnProbNNReal n σ Finset.univ ≠ 0)
    (hemb :
      ∀ (ks : List (Fin n)) (j : Fin n),
        EdgeEmbedding G
          (G.conditionedCoordinateTranscript n σ (coordinateListSet ks)
            (G.rawWinsOnProbNNReal_prefix_ne_zero_of_univ n σ (coordinateListSet ks) hfull)
            j)
          ε) :
    G.rawRepeatWinProb n σ ≤ (G.value + ε) ^ n := by
  exact G.rawRepeatWinProb_le_pow_of_prefix_embeddings n σ hε
    (fun ks => G.rawWinsOnProbNNReal_prefix_ne_zero_of_univ n σ (coordinateListSet ks) hfull)
    hemb

omit [DecidableEq A] in
/-- All-coordinate bound with no global nonzero assumption.  If the full event has probability
zero the result is trivial; otherwise prefix nonzero witnesses come from monotonicity. -/
theorem rawRepeatWinProb_le_pow_of_prefix_embeddings'
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B] (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hemb :
      ∀ (hfull : G.rawWinsOnProbNNReal n σ Finset.univ ≠ 0)
        (ks : List (Fin n)) (j : Fin n),
        EdgeEmbedding G
          (G.conditionedCoordinateTranscript n σ (coordinateListSet ks)
            (G.rawWinsOnProbNNReal_prefix_ne_zero_of_univ n σ (coordinateListSet ks) hfull)
            j)
          ε) :
    G.rawRepeatWinProb n σ ≤ (G.value + ε) ^ n := by
  by_cases hfull : G.rawWinsOnProbNNReal n σ Finset.univ ≠ 0
  · exact G.rawRepeatWinProb_le_pow_of_prefix_embeddings_of_full_nonzero n σ hε hfull
      (hemb hfull)
  · have hzero : G.rawWinsOnProbNNReal n σ Finset.univ = 0 := not_not.mp hfull
    have hraw : G.rawRepeatWinProb n σ = 0 := by
      rw [← G.rawWinsOnProb_univ_eq_rawRepeatWinProb n σ]
      unfold rawWinsOnProb
      simp [hzero]
    rw [hraw]
    exact pow_nonneg (add_nonneg G.value_nonneg hε) n

omit [DecidableEq A] in
/-- The win probability of `σ` in `G^n` is at most `(value(G) + ε)^n`, given nonzero prefix
probabilities and `ε`-embeddings of every conditioned coordinate transcript. -/
theorem parallelRepeat_winProb_le_pow_of_prefix_embeddings
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B] (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hnz : ∀ ks : List (Fin n),
      G.rawWinsOnProbNNReal n σ (coordinateListSet ks) ≠ 0)
    (hemb :
      ∀ (ks : List (Fin n)) (j : Fin n),
        EdgeEmbedding G
          (G.conditionedCoordinateTranscript n σ (coordinateListSet ks) (hnz ks) j)
          ε) :
    (G.parallelRepeat n).winProb σ ≤ (G.value + ε) ^ n := by
  rw [G.parallelRepeat_winProb_eq_rawRepeatWinProb n σ]
  exact G.rawRepeatWinProb_le_pow_of_prefix_embeddings n σ hε hnz hemb

omit [DecidableEq A] in
/-- The win probability of `σ` in `G^n` is at most `(value(G) + ε)^n`, given `ε`-embeddings of
the conditioned coordinate transcripts whenever the full win event has nonzero probability. -/
theorem parallelRepeat_winProb_le_pow_of_prefix_embeddings'
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B] (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hemb :
      ∀ (hfull : G.rawWinsOnProbNNReal n σ Finset.univ ≠ 0)
        (ks : List (Fin n)) (j : Fin n),
        EdgeEmbedding G
          (G.conditionedCoordinateTranscript n σ (coordinateListSet ks)
            (G.rawWinsOnProbNNReal_prefix_ne_zero_of_univ n σ (coordinateListSet ks) hfull)
            j)
          ε) :
    (G.parallelRepeat n).winProb σ ≤ (G.value + ε) ^ n := by
  rw [G.parallelRepeat_winProb_eq_rawRepeatWinProb n σ]
  exact G.rawRepeatWinProb_le_pow_of_prefix_embeddings' n σ hε hemb

omit [DecidableEq A] in
/-- `value(G^n) ≤ (value(G) + ε)^n`, given, for every deterministic strategy, nonzero prefix
probabilities and `ε`-embeddings of every conditioned coordinate transcript. -/
theorem parallelRepeat_value_le_pow_of_prefix_embeddings
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B] (n : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hnz :
      ∀ σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B),
        ∀ ks : List (Fin n),
          G.rawWinsOnProbNNReal n σ (coordinateListSet ks) ≠ 0)
    (hemb :
      ∀ (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
        (ks : List (Fin n)) (j : Fin n),
        EdgeEmbedding G
          (G.conditionedCoordinateTranscript n σ (coordinateListSet ks) (hnz σ ks) j)
          ε) :
    (G.parallelRepeat n).value ≤ (G.value + ε) ^ n := by
  exact (G.parallelRepeat n).value_le_of_forall_strategy (by
    intro σ
    exact G.parallelRepeat_winProb_le_pow_of_prefix_embeddings n σ hε (hnz σ) (hemb σ))

omit [DecidableEq A] in
/-- `value(G^n) ≤ (value(G) + ε)^n`, given, for every deterministic strategy whose full win event
has nonzero probability, `ε`-embeddings of every conditioned coordinate transcript. -/
theorem parallelRepeat_value_le_pow_of_prefix_embeddings'
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B] (n : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hemb :
      ∀ (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
        (hfull : G.rawWinsOnProbNNReal n σ Finset.univ ≠ 0)
        (ks : List (Fin n)) (j : Fin n),
        EdgeEmbedding G
          (G.conditionedCoordinateTranscript n σ (coordinateListSet ks)
            (G.rawWinsOnProbNNReal_prefix_ne_zero_of_univ n σ (coordinateListSet ks) hfull)
            j)
          ε) :
    (G.parallelRepeat n).value ≤ (G.value + ε) ^ n := by
  exact (G.parallelRepeat n).value_le_of_forall_strategy (by
    intro σ
    exact G.parallelRepeat_winProb_le_pow_of_prefix_embeddings' n σ hε (hemb σ))

omit [DecidableEq A] in
/-- Gap-form value bound: prefix edge embeddings with error `δ / 2` and base value at most
`1 - δ` imply the repeated value is at most `(1 - δ / 2)^n`. -/
theorem parallelRepeat_value_le_gap_pow_of_prefix_embeddings
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B] (n : ℕ)
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hval : G.value ≤ 1 - δ)
    (hemb :
      ∀ (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
        (hfull : G.rawWinsOnProbNNReal n σ Finset.univ ≠ 0)
        (ks : List (Fin n)) (j : Fin n),
        EdgeEmbedding G
          (G.conditionedCoordinateTranscript n σ (coordinateListSet ks)
            (G.rawWinsOnProbNNReal_prefix_ne_zero_of_univ n σ (coordinateListSet ks) hfull)
            j)
          (δ / 2)) :
    (G.parallelRepeat n).value ≤ (1 - δ / 2) ^ n := by
  have hhalf : 0 ≤ δ / 2 := by linarith
  have hpow :=
    G.parallelRepeat_value_le_pow_of_prefix_embeddings' n hhalf hemb
  have hbase_nonneg : 0 ≤ G.value + δ / 2 :=
    add_nonneg G.value_nonneg hhalf
  have hbase_le : G.value + δ / 2 ≤ 1 - δ / 2 := by
    linarith
  exact le_trans hpow (pow_le_pow_left₀ hbase_nonneg hbase_le n)

end EdgeProjectionGame

end

end Games
