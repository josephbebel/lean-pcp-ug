import Games.FeigeKilian.Digit.Counting
import Games.General.Edge

/-!
# Feige--Kilian: the straight-repetition digit game

Section 5.3 of Feige--Kilian first uses a constant-answer game that checks one digit coordinate,
then asks all digit coordinates for the same edge.  The counting proof in
`Games.FeigeKilian.Digit.Counting` works with the half-coordinate predicate
`digitOrientationWins`, which is implied by this coordinatewise acceptance relation
(`digitOrientationStraightWins_implies_half`).  This file defines both the one-coordinate game and
its straight repetition, and transfers the value bounds of the counting file to the repeated game,
so that the bounds apply to the construction of the paper and not only to its relaxation.
-/

namespace Games.FeigeKilian

noncomputable section

section
open Probability

open Classical

/-- A one-coordinate answer: at most `k` symbols are allowed in a `q`-ary digit position. -/
def DigitCoordinateAnswer (q k : ℕ) := {a : Finset (Fin q) // a.card ≤ k}

instance digitCoordinateAnswerFintype (q k : ℕ) : Fintype (DigitCoordinateAnswer q k) :=
  inferInstanceAs (Fintype {a : Finset (Fin q) // a.card ≤ k})

instance digitCoordinateAnswerNonempty (q k : ℕ) : Nonempty (DigitCoordinateAnswer q k) :=
  ⟨⟨∅, by simp⟩⟩

/-- The one-coordinate game of Section 5.3.  The verifier samples a dart and a digit coordinate
uniformly and sends each prover one endpoint of the dart; each prover answers a set of at most `k`
symbols, and the verifier accepts when the coordinate's digit of the dart, under the first or the
second endpoint's code, lies in that endpoint's set. -/
def digitOrientationCoordinateGame
    {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [Nonempty H.Dart]
    (q ell k : ℕ) (hell : 0 < ell)
    (codeLeft codeRight : H.Dart → Fin ell → Fin q) :
    EdgeGame V V (DigitCoordinateAnswer q k) (DigitCoordinateAnswer q k)
      (H.Dart × Fin ell) := by
  letI : Nonempty (H.Dart × Fin ell) := by
    exact ⟨(Classical.choice (inferInstance : Nonempty H.Dart), ⟨0, hell⟩)⟩
  exact
    { q := FDist.uniform (H.Dart × Fin ell)
      left := fun p => p.1.fst
      right := fun p => p.1.snd
      accept := fun p a b =>
        codeLeft p.1 p.2 ∈ a.1 ∨ codeRight p.1 p.2 ∈ b.1 }

/-- The straight repetition of `digitOrientationCoordinateGame` in which all `ell` coordinates of
one common dart are asked in parallel. -/
def digitOrientationStraightRepeatGame
    {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [Nonempty H.Dart]
    (q ell k : ℕ) (hell : 0 < ell)
    (codeLeft codeRight : H.Dart → Fin ell → Fin q) :
    EdgeGame (Fin ell → V) (Fin ell → V)
      (Fin ell → DigitCoordinateAnswer q k) (Fin ell → DigitCoordinateAnswer q k)
      H.Dart :=
  (digitOrientationCoordinateGame H q ell k hell codeLeft codeRight).straightRepeat
    ell H.Dart (fun e i => (e, i))

/-- The coordinatewise acceptance relation of the straight repetition, on digit-list answers: in
every coordinate, the dart's digit lies in the first endpoint's list or in the second endpoint's
list. -/
def digitOrientationStraightWins
    {q ell k : ℕ} (codeLeft codeRight : E → Fin ell → Fin q)
    (e : E) (a b : DigitListAnswer q ell k) : Prop :=
  ∀ i, codeLeft e i ∈ a.1 i ∨ codeRight e i ∈ b.1 i

/-- Acceptance on a visible question pair `(x, y)`: `digitOrientationStraightWins` holds for every
dart from `x` to `y`. -/
def digitOrientationStraightPairAccept
    {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    (q ell k : ℕ) (codeLeft codeRight : H.Dart → Fin ell → Fin q)
    (x y : V) (a b : DigitListAnswer q ell k) : Prop :=
  ∀ e : H.Dart, e.fst = x → e.snd = y →
    digitOrientationStraightWins codeLeft codeRight e a b

/-- The straight-repetition game on digit-list answers: a uniform dart, its endpoints as questions,
and `digitOrientationStraightWins` as the acceptance predicate. -/
def digitOrientationStraightGame
    {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [Nonempty H.Dart]
    (q ell k : ℕ) (codeLeft codeRight : H.Dart → Fin ell → Fin q) :
    EdgeGame V V (DigitListAnswer q ell k) (DigitListAnswer q ell k) H.Dart where
  q := FDist.uniform H.Dart
  left := fun e => e.fst
  right := fun e => e.snd
  accept := digitOrientationStraightWins codeLeft codeRight

/-- A digit-list answer viewed as one coordinate answer per digit position. -/
def digitListAnswerToCoordinates
    {q ell k : ℕ} (a : DigitListAnswer q ell k) :
    Fin ell → DigitCoordinateAnswer q k :=
  fun i => ⟨a.1 i, a.2 i⟩

@[simp]
theorem digitOrientationStraightRepeat_accept_on_digitLists_iff
    {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [Nonempty H.Dart]
    (q ell k : ℕ) (hell : 0 < ell)
    (codeLeft codeRight : H.Dart → Fin ell → Fin q)
    (e : H.Dart) (a b : DigitListAnswer q ell k) :
    (digitOrientationStraightRepeatGame H q ell k hell codeLeft codeRight).accept e
        (digitListAnswerToCoordinates a) (digitListAnswerToCoordinates b) ↔
      digitOrientationStraightWins codeLeft codeRight e a b := by
  rfl

/-- The counting step of Section 5.3: if every coordinate is accepted at one of the two endpoints,
then with `ell = 2h` one endpoint agrees with its lists in at least `h` coordinates.  The
coordinatewise relation therefore implies the half-coordinate predicate `digitOrientationWins`. -/
theorem digitOrientationStraightWins_implies_half
    {q ell h k : ℕ} (hhalf : 2 * h = ell)
    (codeLeft codeRight : E → Fin ell → Fin q)
    (e : E) (a b : DigitListAnswer q ell k) :
    digitOrientationStraightWins codeLeft codeRight e a b →
      digitOrientationWins (h := h) codeLeft codeRight e a b := by
  intro hwin
  let leftSet : Finset (Fin ell) :=
    Finset.univ.filter (fun i => codeLeft e i ∈ a.1 i)
  let rightSet : Finset (Fin ell) :=
    Finset.univ.filter (fun i => codeRight e i ∈ b.1 i)
  have hcover : (Finset.univ : Finset (Fin ell)) ⊆ leftSet ∪ rightSet := by
    intro i hi
    rcases hwin i with hleft | hright
    · exact Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleft⟩))
    · exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hright⟩))
  have hcard : ell ≤ leftSet.card + rightSet.card := by
    have huniv : ell ≤ (leftSet ∪ rightSet).card := by
      simpa using (Finset.card_le_card hcover)
    exact huniv.trans (Finset.card_union_le _ _)
  have hcase : h ≤ leftSet.card ∨ h ≤ rightSet.card := by
    omega
  rcases hcase with hleft | hright
  · left
    simpa [digitOrientationWins, digitAnswerGoodAt, leftSet] using hleft
  · right
    simpa [digitOrientationWins, digitAnswerGoodAt, rightSet] using hright

/-- The Lemma 16 value bound for the straight-repetition game: in a `δ`-regular graph with digit
codes injective on each endpoint's darts, the value is at most `2 · 2^ell k^h q^h / δ`. -/
theorem feigeKilian_digit_orientation_straight_value_le
    {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [Nonempty H.Dart]
    (q ell h k δ : ℕ)
    (hhalf : 2 * h = ell) (hreg : H.IsRegularOfDegree δ) (hδ : 0 < δ)
    (codeLeft codeRight : H.Dart → Fin ell → Fin q)
    (hleft_inj : ∀ v e₁ e₂, e₁.fst = v → e₂.fst = v →
      (∀ i, codeLeft e₁ i = codeLeft e₂ i) → e₁ = e₂)
    (hright_inj : ∀ v e₁ e₂, e₁.snd = v → e₂.snd = v →
      (∀ i, codeRight e₁ i = codeRight e₂ i) → e₁ = e₂) :
    (digitOrientationStraightGame H q ell k codeLeft codeRight).value ≤
      ((2 * (2 ^ ell * k ^ h * q ^ h) : ℕ) : ℝ) / δ := by
  let : Nonempty V := by
    rcases (inferInstance : Nonempty H.Dart) with ⟨e⟩
    exact ⟨e.fst⟩
  have hcardDart : Fintype.card H.Dart = δ * Fintype.card V := by
    rw [H.dart_card_eq_sum_degrees]
    simp_rw [hreg.degree_eq]
    simp [mul_comm]
  refine (digitOrientationStraightGame H q ell k codeLeft codeRight).value_le_of_forall_strategy ?_
  intro σ
  let allowLeft : V → Fin ell → Finset (Fin q) := fun v => (σ.1 v).1
  let allowRight : V → Fin ell → Finset (Fin q) := fun v => (σ.2 v).1
  have hallowLeft : ∀ v i, (allowLeft v i).card ≤ k := by
    intro v i
    exact (σ.1 v).2 i
  have hallowRight : ∀ v i, (allowRight v i).card ≤ k := by
    intro v i
    exact (σ.2 v).2 i
  let W : Finset H.Dart :=
    Finset.univ.filter (fun e =>
      digitOrientationStraightWins codeLeft codeRight e (σ.1 e.fst) (σ.2 e.snd))
  have hwin : ∀ e ∈ W,
      digitGoodAt (h := h) allowLeft codeLeft e.fst e ∨
        digitGoodAt (h := h) allowRight codeRight e.snd e := by
    intro e he
    have he' := Finset.mem_filter.mp he
    have hhalfwin := digitOrientationStraightWins_implies_half hhalf
      codeLeft codeRight e (σ.1 e.fst) (σ.2 e.snd) he'.2
    simpa [digitOrientationWins, digitAnswerGoodAt, allowLeft, allowRight,
      digitGoodAt, digitAgreementSet] using hhalfwin
  have hbound := digit_winning_uniform_prob_le
    (V := V) (E := H.Dart) hhalf hδ (Fintype.card_pos) hcardDart
    allowLeft allowRight hallowLeft hallowRight codeLeft codeRight
    (fun e => e.fst) (fun e => e.snd) hleft_inj hright_inj W hwin
  change (FDist.uniform H.Dart).prob (fun e =>
    digitOrientationStraightWins codeLeft codeRight e (σ.1 e.fst) (σ.2 e.snd)) ≤ _
  simpa [W, digitOrientationStraightGame, EdgeGame.winProb] using hbound

/-- The finite `q = 5k` decay bound for the straight-repetition game: with degree `q^ell` and
`ell = 2h`, the value is at most `2 · (4/5)^h`. -/
theorem feigeKilian_digit_orientation_straight_value_le_five_k
    {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [Nonempty H.Dart]
    (q ell h k δ : ℕ)
    (hhalf : 2 * h = ell) (_hh : 0 < h) (hk : 0 < k) (hq : q = 5 * k)
    (hdegree : δ = q ^ ell)
    (hreg : H.IsRegularOfDegree δ)
    (codeLeft codeRight : H.Dart → Fin ell → Fin q)
    (hleft_inj : ∀ v e₁ e₂, e₁.fst = v → e₂.fst = v →
      (∀ i, codeLeft e₁ i = codeLeft e₂ i) → e₁ = e₂)
    (hright_inj : ∀ v e₁ e₂, e₁.snd = v → e₂.snd = v →
      (∀ i, codeRight e₁ i = codeRight e₂ i) → e₁ = e₂) :
    (digitOrientationStraightGame H q ell k codeLeft codeRight).value ≤
      2 * ((4 : ℝ) / 5) ^ h := by
  have hqpos : 0 < q := by omega
  have hδ : 0 < δ := by
    rw [hdegree]
    exact Nat.pow_pos hqpos
  have hbase := feigeKilian_digit_orientation_straight_value_le H q ell h k δ
    hhalf hreg hδ codeLeft codeRight hleft_inj hright_inj
  calc
    (digitOrientationStraightGame H q ell k codeLeft codeRight).value ≤
        ((2 * (2 ^ ell * k ^ h * q ^ h) : ℕ) : ℝ) / δ := hbase
    _ = 2 * ((4 : ℝ) / 5) ^ h :=
      feigeKilian_digit_decay_ratio_eq hk hq hhalf hdegree

/-- The `2 · (4/5)^h` bound for the straight-repetition game, with the digit codes constructed
from the `q^(2h)`-regular graph. -/
theorem feigeKilian_digit_orientation_straight_value_le_five_k_of_regular
    {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [Nonempty H.Dart]
    (q h k : ℕ) (hh : 0 < h) (hk : 0 < k) (hq : q = 5 * k)
    (hreg : H.IsRegularOfDegree (q ^ (2 * h))) :
    ∃ codeLeft codeRight : H.Dart → Fin (2 * h) → Fin q,
      (digitOrientationStraightGame H q (2 * h) k codeLeft codeRight).value ≤
        2 * ((4 : ℝ) / 5) ^ h := by
  obtain ⟨codeLeft, codeRight, hleft_inj, hright_inj⟩ :=
    feigeKilian_exists_digit_codes_of_regular H q (2 * h) hreg
  refine ⟨codeLeft, codeRight, ?_⟩
  exact feigeKilian_digit_orientation_straight_value_le_five_k H q (2 * h) h k
    (q ^ (2 * h)) (by rfl) hh hk hq (by rfl) hreg
    codeLeft codeRight hleft_inj hright_inj

end

end

end Games.FeigeKilian
