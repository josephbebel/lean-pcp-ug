import PCP.SlidingScale.Conjectures
import Mathlib.Data.Nat.Log

/-!
# Projection PCPs are two-query PCPs: Conjecture 2.2 implies Conjecture 2.1

This module formalizes the observation of §2 of Moshkovitz's column
*Sliding Scale Conjectures in PCP* (2019):

> "Projection PCPs have two queries, and the answer to the first query uniquely determines
> a satisfying answer to the second query, but not vice versa.  The optimization problem
> associated with such PCPs is called Label-Cover. […] The Projection Games Conjecture is
> that the Sliding Scale Conjecture holds even for projection PCP."

Concretely, a projection Label-Cover instance *is* a two-query PCP: the proof is the table
of labels of all vertices (left vertices first, then right vertices), the verifier's
randomness is a uniformly random edge, its two queries are the edge's endpoints, and its
local predicate decodes the two fixed-width answers into labels and checks the edge's
projection constraint.  Answers that decode to nothing (out-of-range codes) are rejected.

* `verifierOfGame` builds the two-query verifier from a `BundledProjectionGame`;
* `accepts_verifierOfGame_iff` characterises acceptance;
* `completeness_verifierOfGame` encodes a perfect labeling as an always-accepted proof;
* `acceptanceProb_verifierOfGame_le` is soundness: an arbitrary proof table decodes to a
  labeling satisfying at least as many edges as the verifier accepts random strings;
* `slidingScaleConjecture_of_projectionGames` assembles these into the column's claim that
  **Conjecture 2.2 implies Conjecture 2.1**.
-/

namespace PCP.SlidingScale

noncomputable section

open PCP

/-! ## Encoding labels as fixed-width answers -/

/-- Decode a `b`-bit answer as a label in `Fin s`, rejecting out-of-range codes. -/
def decodeAnswer (s : ℕ) {b : ℕ} (a : Fin (2 ^ b)) : Option (Fin s) :=
  if h : (a : ℕ) < s then some ⟨a, h⟩ else none

/-- Encode a label in `Fin s` as a `b`-bit answer, given that `b` bits suffice. -/
def encodeAnswer {s : ℕ} (b : ℕ) (h : s ≤ 2 ^ b) (x : Fin s) : Fin (2 ^ b) :=
  ⟨x, lt_of_lt_of_le x.isLt h⟩

/-- Decoding inverts encoding. -/
@[simp] theorem decodeAnswer_encodeAnswer {s : ℕ} (b : ℕ) (h : s ≤ 2 ^ b) (x : Fin s) :
    decodeAnswer s (encodeAnswer b h x) = some x := by
  simp [decodeAnswer, encodeAnswer, x.isLt]

/-- A decoded answer is obtained only from an in-range code. -/
theorem decodeAnswer_eq_some {s b : ℕ} {a : Fin (2 ^ b)} {x : Fin s}
    (h : decodeAnswer s a = some x) : (a : ℕ) = (x : ℕ) := by
  unfold decodeAnswer at h
  split at h
  · cases h; rfl
  · cases h

/-! ## Bit widths

`bitWidth a = ⌈log₂ (a + 1)⌉` bits are enough to encode any label from an alphabet of size
at most `a`, and `2 ^ bitWidth a` is at most `2 * a + 2`, so the answer alphabet is only a
constant factor larger than the Label-Cover alphabet. -/

/-- The answer bit-width used for a Label-Cover alphabet bound `a`. -/
def bitWidth (a : ℕ) : ℕ := Nat.clog 2 (a + 1)

/-- `bitWidth a` bits suffice for any alphabet of size at most `a`. -/
theorem le_two_pow_bitWidth {s a : ℕ} (h : s ≤ a) : s ≤ 2 ^ bitWidth a :=
  h.trans ((Nat.le_succ a).trans (Nat.le_pow_clog one_lt_two _))

/-- The answer alphabet `2 ^ bitWidth a` is at most `2 * a + 2`. -/
theorem two_pow_bitWidth_le (a : ℕ) : 2 ^ bitWidth a ≤ 2 * a + 2 := by
  unfold bitWidth
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · rcases Nat.eq_zero_or_pos (Nat.clog 2 (a + 1)) with h0 | hpos
    · rw [h0]
      omega
    · have h1 : 1 < a + 1 := by omega
      have hlt := Nat.pow_pred_clog_lt_self 2 h1
      simp only [Nat.pred_eq_sub_one] at hlt
      have hsucc : Nat.clog 2 (a + 1) = (Nat.clog 2 (a + 1) - 1) + 1 := by omega
      rw [hsucc, pow_succ]
      omega

/-! ## The verifier of a bundled projection game -/

/--
The two-query PCP verifier of a bundled projection game, at answer bit-width `b`.

The proof positions are the left vertices followed by the right vertices
(`Fin (G.nX + G.nY)`), the random string is a uniformly random edge, the two queries are the
edge's two endpoints, and the local predicate decodes the two answers into labels and checks
the edge's projection constraint.  Out-of-range answers are rejected, because they decode to
`none`.
-/
def verifierOfGame (G : BundledProjectionGame) (b : ℕ) :
    QueryPCPVerifier Unit (G.nX + G.nY) b 2 (Fin G.nE) where
  query := fun _ R => ![Fin.castAdd G.nY (G.game.left R), Fin.natAdd G.nX (G.game.right R)]
  acceptLocal := fun _ R ans =>
    ∃ (a : Fin G.sX) (c : Fin G.sY),
      decodeAnswer G.sX (ans 0) = some a ∧ decodeAnswer G.sY (ans 1) = some c ∧
        G.game.project R a = some c
  validProof := fun _ _ => True

/-- Acceptance of `verifierOfGame` in terms of the decoded endpoint answers. -/
theorem accepts_verifierOfGame_iff (G : BundledProjectionGame) (b : ℕ)
    (π : QueryProof (G.nX + G.nY) b) (R : Fin G.nE) :
    (verifierOfGame G b).accepts () π R ↔
      ∃ (a : Fin G.sX) (c : Fin G.sY),
        decodeAnswer G.sX (π (Fin.castAdd G.nY (G.game.left R))) = some a ∧
          decodeAnswer G.sY (π (Fin.natAdd G.nX (G.game.right R))) = some c ∧
            G.game.project R a = some c :=
  Iff.rfl

/-! ## Completeness -/

/-- The proof table encoding a labeling: labels of left vertices first, then labels of
right vertices, each encoded in `b` bits. -/
def proofOfLabeling (G : BundledProjectionGame) {b : ℕ}
    (hX : G.sX ≤ 2 ^ b) (hY : G.sY ≤ 2 ^ b) (L : G.Labeling) :
    QueryProof (G.nX + G.nY) b :=
  fun i => Fin.addCases (fun x => encodeAnswer b hX (L.1 x))
    (fun y => encodeAnswer b hY (L.2 y)) i

/-- **Completeness**: a perfect labeling encodes to a proof the verifier always accepts. -/
theorem completeness_verifierOfGame (G : BundledProjectionGame) {b : ℕ}
    (hX : G.sX ≤ 2 ^ b) (hY : G.sY ≤ 2 ^ b) (h : G.Perfect) :
    ∃ π : QueryProof (G.nX + G.nY) b,
      ∀ R : Fin G.nE, (verifierOfGame G b).accepts () π R := by
  obtain ⟨L, hL⟩ := h
  refine ⟨proofOfLabeling G hX hY L, fun R => ?_⟩
  rw [accepts_verifierOfGame_iff]
  refine ⟨L.1 (G.game.left R), L.2 (G.game.right R), ?_, ?_, hL R⟩
  · rw [proofOfLabeling, Fin.addCases_left, decodeAnswer_encodeAnswer]
  · rw [proofOfLabeling, Fin.addCases_right, decodeAnswer_encodeAnswer]

/-! ## Soundness -/

/-- Decode an arbitrary proof table into a total labeling, sending out-of-range codes to an
arbitrary (first) label.  This needs both alphabets to be nonempty. -/
def decodeProof (G : BundledProjectionGame) {b : ℕ} (hX : 0 < G.sX) (hY : 0 < G.sY)
    (π : QueryProof (G.nX + G.nY) b) : G.Labeling :=
  (fun x => (decodeAnswer G.sX (π (Fin.castAdd G.nY x))).getD ⟨0, hX⟩,
    fun y => (decodeAnswer G.sY (π (Fin.natAdd G.nX y))).getD ⟨0, hY⟩)

/-- Every random string the verifier accepts is an edge satisfied by the decoded labeling. -/
theorem satisfiesEdge_decodeProof_of_accepts (G : BundledProjectionGame) {b : ℕ}
    (hX : 0 < G.sX) (hY : 0 < G.sY) (π : QueryProof (G.nX + G.nY) b) {R : Fin G.nE}
    (hacc : (verifierOfGame G b).accepts () π R) :
    G.game.SatisfiesEdge (decodeProof G hX hY π) R := by
  obtain ⟨a, c, ha, hc, hproj⟩ := (accepts_verifierOfGame_iff G b π R).mp hacc
  unfold ProjectionLabelCoverMultigraph.SatisfiesEdge decodeProof
  simp only [ha, hc, Option.getD_some]
  exact hproj

/-- The uniform probability that a labeling satisfies a random edge is its satisfied
fraction. -/
theorem eventProb_satisfiesEdge_eq_satFrac (G : BundledProjectionGame) (L : G.Labeling) :
    Probability.eventProb (fun e : Fin G.nE => G.game.SatisfiesEdge L e) = G.satFrac L := by
  classical
  have h := Probability.avg_dite_indicator (α := Fin G.nE)
    (P := fun e => G.game.SatisfiesEdge L e)
  unfold Probability.eventProb BundledProjectionGame.satFrac
    ProjectionLabelCoverMultigraph.satFrac
  convert h using 2
  funext ω
  congr!

/-- **Soundness** (nondegenerate case): if the game has value at most `ε` and both alphabets
are nonempty, every proof table is accepted with probability at most `ε`. -/
theorem acceptanceProb_verifierOfGame_le_of_pos (G : BundledProjectionGame) {b : ℕ} {ε : ℝ}
    (hX : 0 < G.sX) (hY : 0 < G.sY) (hno : G.No ε) (π : QueryProof (G.nX + G.nY) b) :
    (verifierOfGame G b).acceptanceProb () π ≤ ε := by
  have hmono : Probability.eventProb (fun R : Fin G.nE => (verifierOfGame G b).accepts () π R) ≤
      Probability.eventProb
        (fun R : Fin G.nE => G.game.SatisfiesEdge (decodeProof G hX hY π) R) :=
    Probability.eventProb_mono fun R hacc => satisfiesEdge_decodeProof_of_accepts G hX hY π hacc
  calc (verifierOfGame G b).acceptanceProb () π
      ≤ Probability.eventProb
          (fun R : Fin G.nE => G.game.SatisfiesEdge (decodeProof G hX hY π) R) := hmono
    _ = G.satFrac (decodeProof G hX hY π) := eventProb_satisfiesEdge_eq_satFrac G _
    _ ≤ ε := hno _

/-- If either alphabet is empty, the verifier accepts nothing: an accepted random string
would exhibit a decoded label. -/
theorem not_accepts_verifierOfGame_of_degenerate (G : BundledProjectionGame) {b : ℕ}
    (h : G.sX = 0 ∨ G.sY = 0) (π : QueryProof (G.nX + G.nY) b) (R : Fin G.nE) :
    ¬ (verifierOfGame G b).accepts () π R := by
  intro hacc
  obtain ⟨a, c, -, -, -⟩ := (accepts_verifierOfGame_iff G b π R).mp hacc
  rcases h with h | h
  · exact absurd a.pos (by omega)
  · exact absurd c.pos (by omega)

/-- If either alphabet is empty, every proof table is accepted with probability `0 ≤ ε`. -/
theorem acceptanceProb_verifierOfGame_le_of_degenerate (G : BundledProjectionGame)
    {b : ℕ} {ε : ℝ} (h : G.sX = 0 ∨ G.sY = 0) (hε : 0 ≤ ε)
    (π : QueryProof (G.nX + G.nY) b) :
    (verifierOfGame G b).acceptanceProb () π ≤ ε := by
  have h0 : Probability.eventProb (fun R : Fin G.nE => (verifierOfGame G b).accepts () π R) ≤
      Probability.eventProb (fun _ : Fin G.nE => False) :=
    Probability.eventProb_mono fun R hacc =>
      absurd hacc (not_accepts_verifierOfGame_of_degenerate G h π R)
  calc (verifierOfGame G b).acceptanceProb () π
      ≤ Probability.eventProb (fun _ : Fin G.nE => False) := h0
    _ = 0 := Probability.eventProb_false
    _ ≤ ε := hε

/-- **Soundness**: if the game has value at most `ε ≥ 0`, every proof table is accepted with
probability at most `ε` (no alphabet-nonemptiness hypotheses). -/
theorem acceptanceProb_verifierOfGame_le (G : BundledProjectionGame) {b : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (hno : G.No ε) (π : QueryProof (G.nX + G.nY) b) :
    (verifierOfGame G b).acceptanceProb () π ≤ ε := by
  rcases Nat.eq_zero_or_pos G.sX with hX | hX
  · exact acceptanceProb_verifierOfGame_le_of_degenerate G (Or.inl hX) hε π
  rcases Nat.eq_zero_or_pos G.sY with hY | hY
  · exact acceptanceProb_verifierOfGame_le_of_degenerate G (Or.inr hY) hε π
  exact acceptanceProb_verifierOfGame_le_of_pos G hX hY hno π

/-! ## The verifier family of a Label-Cover reduction -/

/--
The two-query PCP verifier family induced by a Label-Cover reduction: on instance `x`, run
`verifierOfGame` on the reduced game, with `bitWidth (alphabetBound n)` answer bits.

This is the formal content of the column's "the Projection Games Conjecture is that the
Sliding Scale Conjecture holds even for projection PCP": a Label-Cover reduction *is* a
two-query PCP verifier family.
-/
def familyOfReduction {P : SizedPromiseProblem} {eps : ℕ → ℝ}
    (R : LabelCoverReduction P eps) (hpos : ∀ n, 0 < eps n) : PCPVerifierFamily P eps where
  queryCount := 2
  answerBits := fun n => bitWidth (R.alphabetBound n)
  proofSize := fun {_} x => (R.reduce x).nX + (R.reduce x).nY
  Rand := fun {_} x => Fin (R.reduce x).nE
  randFintype := fun _ => inferInstance
  randNonempty := fun x => (R.reduce x).game.edge_nonempty
  verifier := fun {n} x => verifierOfGame (R.reduce x) (bitWidth (R.alphabetBound n))
  completeness := fun {n} x hx =>
    completeness_verifierOfGame (R.reduce x)
      (le_two_pow_bitWidth (R.leftAlphabet_le n x))
      (le_two_pow_bitWidth (R.rightAlphabet_le n x))
      (R.completeness n x hx)
  soundness := fun {n} x hx π =>
    acceptanceProb_verifierOfGame_le (R.reduce x) (hpos n).le (R.soundness n x hx) π

/-! ## Parameter bounds of the induced family -/

/-- Arithmetic core of the logarithmic-randomness bound: if `v ≤ a + p·t` with `a, p, t ≥ 0`,
then `v ≤ (a + p + 1)·t + (a + p + 1)`. -/
theorem log_poly_arith {a p t v : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (h : v ≤ a + p * t) : v ≤ (a + p + 1) * t + (a + p + 1) := by
  nlinarith [mul_nonneg ha ht, mul_nonneg hp ht]

/-- For `n ≥ 2`, `logInputSize n` is just `log n / log 2`. -/
theorem logInputSize_eq_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    logInputSize n = Real.log n / Real.log 2 := by
  unfold logInputSize
  have hmax : Nat.max n 2 = n := Nat.max_eq_left hn
  rw [hmax]

/-- `log₂` of a quantity that is polynomially bounded in `n` is `O(log n)`:
if `1 ≤ m ≤ C·n^p`, then `log m / log 2 ≤ C'·logInputSize n + C'` with
`C' = |log C| / log 2 + p + 1`. -/
theorem log_div_log_two_le_of_le_poly {C p : ℝ} (hC : 0 < C) (hp : 0 ≤ p) {m n : ℕ}
    (hn : 2 ≤ n) (hm : 1 ≤ m) (hle : (m : ℝ) ≤ C * (n : ℝ) ^ p) :
    Real.log m / Real.log 2 ≤
      (|Real.log C| / Real.log 2 + p + 1) * logInputSize n +
        (|Real.log C| / Real.log 2 + p + 1) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hlogm : Real.log m ≤ Real.log C + p * Real.log n := by
    calc Real.log m ≤ Real.log (C * (n : ℝ) ^ p) := Real.log_le_log hm0 hle
      _ = Real.log C + Real.log ((n : ℝ) ^ p) :=
          Real.log_mul hC.ne' (by positivity)
      _ = Real.log C + p * Real.log n := by rw [Real.log_rpow hn0]
  have hdiv : Real.log m / Real.log 2 ≤
      Real.log C / Real.log 2 + p * (Real.log n / Real.log 2) := by
    calc Real.log m / Real.log 2
        ≤ (Real.log C + p * Real.log n) / Real.log 2 := by gcongr
      _ = Real.log C / Real.log 2 + p * Real.log n / Real.log 2 := add_div _ _ _
      _ = Real.log C / Real.log 2 + p * (Real.log n / Real.log 2) := by
          rw [mul_div_assoc]
  have habs : Real.log C / Real.log 2 ≤ |Real.log C| / Real.log 2 := by
    gcongr
    exact le_abs_self _
  rw [logInputSize_eq_of_two_le hn]
  exact log_poly_arith hp (by positivity) (by positivity) (hdiv.trans (by linarith))

/-- Linear step of the alphabet bound: `a ≤ C·r` and `r ≥ 1` give
`2·a + 2 ≤ (2·C + 2)·r`. -/
theorem two_mul_add_two_le {a C r : ℝ} (hr : 1 ≤ r) (h : a ≤ C * r) :
    2 * a + 2 ≤ (2 * C + 2) * r := by
  nlinarith

/-- The induced family has polynomially long proofs, from the reduction's size bound. -/
theorem familyOfReduction_hasPolyProofSize {P : SizedPromiseProblem} {eps : ℕ → ℝ}
    (R : LabelCoverReduction P eps) (hpos : ∀ n, 0 < eps n) (hSize : R.HasPolySize) :
    (familyOfReduction R hpos).HasPolyProofSize := by
  obtain ⟨C, p, hC, hp, hb⟩ := hSize
  refine ⟨C, p, hC, hp, fun n x hn => ?_⟩
  show (((R.reduce x).nX + (R.reduce x).nY : ℕ) : ℝ) ≤ C * (n : ℝ) ^ p
  calc (((R.reduce x).nX + (R.reduce x).nY : ℕ) : ℝ)
      ≤ ((R.sizeBound n : ℕ) : ℝ) := by
        have hle : (R.reduce x).nX + (R.reduce x).nY ≤ R.sizeBound n :=
          le_trans (Nat.le_add_right _ _) (R.size_le n x)
        exact_mod_cast hle
    _ ≤ C * (n : ℝ) ^ p := hb n hn

/-- The induced family has logarithmic randomness: the number of edges is polynomially
bounded, so `log₂ nE = O(log n)`. -/
theorem familyOfReduction_hasLogarithmicRandomness {P : SizedPromiseProblem} {eps : ℕ → ℝ}
    (R : LabelCoverReduction P eps) (hpos : ∀ n, 0 < eps n) (hSize : R.HasPolySize) :
    (familyOfReduction R hpos).HasLogarithmicRandomness := by
  obtain ⟨C, p, hC, hp, hb⟩ := hSize
  refine ⟨|Real.log C| / Real.log 2 + p + 1, ?_, fun n x hn => ?_⟩
  · have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  · show Real.log ((Fintype.card (Fin (R.reduce x).nE) : ℕ) : ℝ) / Real.log 2 ≤ _
    rw [Fintype.card_fin]
    refine log_div_log_two_le_of_le_poly hC hp hn (R.reduce x).nE_pos ?_
    calc (((R.reduce x).nE : ℕ) : ℝ)
        ≤ ((R.sizeBound n : ℕ) : ℝ) := by
          have hle : (R.reduce x).nE ≤ R.sizeBound n :=
            le_trans (Nat.le_add_left _ _) (R.size_le n x)
          exact_mod_cast hle
      _ ≤ C * (n : ℝ) ^ p := hb n hn

/-- The induced family has a `poly(1/ε)` alphabet: `2 ^ bitWidth a ≤ 2a + 2` and the
reduction's alphabet bound `a` is `poly(1/ε)`. -/
theorem familyOfReduction_hasPolyAlphabet {P : SizedPromiseProblem} {eps : ℕ → ℝ}
    (R : LabelCoverReduction P eps) (hpos : ∀ n, 0 < eps n) (hAlph : R.HasPolyAlphabet) :
    (familyOfReduction R hpos).HasPolyAlphabet := by
  obtain ⟨C, p, hC, hp, hb⟩ := hAlph
  refine ⟨2 * C + 2, p, by linarith, hp, fun n hn hε hε1 => ?_⟩
  show (2 : ℝ) ^ bitWidth (R.alphabetBound n) ≤ (2 * C + 2) * inverseErrorScale (eps n) ^ p
  have hr : 1 ≤ inverseErrorScale (eps n) ^ p :=
    one_le_inverseErrorScale_rpow hε hε1 hp
  calc (2 : ℝ) ^ bitWidth (R.alphabetBound n)
      = ((2 ^ bitWidth (R.alphabetBound n) : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((2 * R.alphabetBound n + 2 : ℕ) : ℝ) := by
        exact_mod_cast two_pow_bitWidth_le (R.alphabetBound n)
    _ = 2 * ((R.alphabetBound n : ℕ) : ℝ) + 2 := by push_cast; ring
    _ ≤ (2 * C + 2) * inverseErrorScale (eps n) ^ p :=
        two_mul_add_two_le hr (hb n hn hε hε1)

/-! ## Conjecture 2.2 implies Conjecture 2.1 -/

/--
**The Projection Games Conjecture implies the Sliding Scale Conjecture** (§2 of the
column): "The Projection Games Conjecture is that the Sliding Scale Conjecture holds even
for projection PCP" — so, in particular, it yields two-query verifiers witnessing
Conjecture 2.1.
-/
theorem slidingScaleConjecture_of_projectionGames {P : SizedPromiseProblem}
    (h : ProjectionGamesConjecture P) : SlidingScaleConjecture P := by
  obtain ⟨eps0, heps0, hfloor, hmain⟩ := h
  refine ⟨eps0, heps0, hfloor, fun eps hpos hlt hge => ?_⟩
  obtain ⟨R, hAlph, hSize⟩ := hmain eps hpos hlt hge
  exact ⟨familyOfReduction R hpos,
    familyOfReduction_hasLogarithmicRandomness R hpos hSize,
    familyOfReduction_hasPolyAlphabet R hpos hAlph,
    familyOfReduction_hasPolyProofSize R hpos hSize⟩

end

end PCP.SlidingScale
