import Mathlib
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Games.FeigeKilian.Orientation
import Games.General.Edge

/-!
# Feige--Kilian: the digit-counting step

Section 5.3 of Feige--Kilian encodes every incident edge by a word in a `q`-ary alphabet.  A
prover supplies a small list of allowed symbols in each coordinate, and an edge can be won only
when its word agrees with those lists in at least half of the coordinates.  This file proves that
finite counting argument, its consequence for the edges of a regular graph (the counting step of
Lemma 16), and the resulting value bounds for the digitized orientation game
`digitOrientationGame`, first for fixed parameters and then in the polynomial form
`feigeKilian_digit_orientation_value_le_nat_rpow_of_regular`.

The choice of a graph family and the asymptotic parameter choices are not made here: the theorems
take the graph and its regularity and expansion properties as hypotheses.
-/

namespace Games.FeigeKilian

open scoped BigOperators

noncomputable section

section
open Probability

open Classical

variable {V E : Type*} [Fintype V] [Fintype E]

/-! ## The half-coordinate digit count -/

/--
For an `h`-coordinate box, restrict the word on the selected coordinates to the prover's lists
and leave the complementary coordinates arbitrary.  The restriction map is injective, so the
box has at most `k^h q^(ell-h)` elements.
-/
theorem digit_box_card_le
    {q ell h k : ℕ} (I : Finset (Fin ell)) (hI : I.card = h)
    (allow : Fin ell → Finset (Fin q))
    (hallow : ∀ i, (allow i).card ≤ k) :
    Fintype.card {w : Fin ell → Fin q // ∀ i ∈ I, w i ∈ allow i} ≤
      k ^ h * q ^ (ell - h) := by
  let α := {w : Fin ell → Fin q // ∀ i ∈ I, w i ∈ allow i}
  let β := (i : {j // j ∈ I}) → {a : Fin q // a ∈ allow i.1}
  let γ := {j : Fin ell // j ∉ I} → Fin q
  let f : α → β × γ := fun w =>
    (fun i => ⟨w.1 i.1, w.2 i.1 i.2⟩, fun j => w.1 j.1)
  have hf : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ I
    · have hfirst := congrFun (congrArg Prod.fst huv) ⟨j, hj⟩
      exact congrArg Subtype.val hfirst
    · have hsecond := congrFun (congrArg Prod.snd huv) ⟨j, hj⟩
      exact hsecond
  have hcard : Fintype.card α ≤ Fintype.card (β × γ) :=
    Fintype.card_le_of_injective f hf
  have hβ : Fintype.card β ≤ k ^ I.card := by
    rw [Fintype.card_pi]
    calc
      ∏ i : {j // j ∈ I}, Fintype.card {a : Fin q // a ∈ allow i.1} ≤
          ∏ _i : {j // j ∈ I}, k := by
            apply Finset.prod_le_prod₀
            · intro i hi
              exact Nat.zero_le _
            · intro (i : {j // j ∈ I}) hi
              simpa using hallow i.1
      _ = k ^ Fintype.card {j // j ∈ I} := by simp
      _ = k ^ I.card := by simp
  have hγ : Fintype.card γ = q ^ (ell - I.card) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl]
    simp
  calc
    Fintype.card α ≤ Fintype.card (β × γ) := hcard
    _ = Fintype.card β * Fintype.card γ := Fintype.card_prod ..
    _ ≤ (k ^ I.card) * q ^ (ell - I.card) :=
      Nat.mul_le_mul hβ (le_of_eq hγ)
    _ = k ^ h * q ^ (ell - h) := by rw [hI]

/--
If `ell = 2h`, the number of `q`-ary words agreeing with coordinatewise lists of size at most
`k` in at least `h` coordinates is at most `2^ell k^h q^h`.

This is the paper's finite word-count step.  It is intentionally stated with an even coordinate
count: the paper does not specify how the half-coordinate threshold is rounded.
-/
theorem digit_half_agreement_card_le
    {q ell h k : ℕ} (hhalf : 2 * h = ell)
    (allow : Fin ell → Finset (Fin q))
    (hallow : ∀ i, (allow i).card ≤ k) :
    ((Finset.univ : Finset (Fin ell → Fin q)).filter
        (fun w => h ≤ (Finset.univ.filter (fun i => w i ∈ allow i)).card)).card ≤
      2 ^ ell * k ^ h * q ^ h := by
  let good : Finset (Fin ell → Fin q) :=
    Finset.univ.filter
      (fun w => h ≤ (Finset.univ.filter (fun i => w i ∈ allow i)).card)
  let index : Finset (Finset (Fin ell)) :=
    Finset.powersetCard h (Finset.univ : Finset (Fin ell))
  let box : Finset (Fin ell) → Finset (Fin ell → Fin q) := fun I =>
    Finset.univ.filter (fun w => ∀ i ∈ I, w i ∈ allow i)
  have hbox : ∀ I ∈ index, (box I).card ≤ k ^ h * q ^ h := by
    intro I hI
    have hIcard : I.card = h :=
      (Finset.mem_powersetCard.mp hI).2
    have hbox' :
        Fintype.card {w : Fin ell → Fin q // ∀ i ∈ I, w i ∈ allow i} ≤
          k ^ h * q ^ (ell - h) := by
      exact digit_box_card_le I hIcard allow hallow
    have hell : ell - h = h := by omega
    have hbox'' :
        Fintype.card {w : Fin ell → Fin q // ∀ i ∈ I, w i ∈ allow i} ≤
          k ^ h * q ^ h := by
      calc
        Fintype.card {w : Fin ell → Fin q // ∀ i ∈ I, w i ∈ allow i} ≤
            k ^ h * q ^ (ell - h) := hbox'
        _ = k ^ h * q ^ h := by rw [hell]
    have hboxcard :
        (box I).card =
          Fintype.card {w : Fin ell → Fin q // ∀ i ∈ I, w i ∈ allow i} := by
      simp [box, Fintype.card_subtype]
    rw [hboxcard]
    exact hbox''
  have hcover : good ⊆ index.biUnion box := by
    intro w hw
    have hw' : h ≤ (Finset.univ.filter (fun i => w i ∈ allow i)).card := by
      simpa [good] using hw
    obtain ⟨I, hIsub, hIcard⟩ :=
      Finset.exists_subset_card_eq (s := Finset.univ.filter (fun i => w i ∈ allow i)) hw'
    have hImem : I ∈ index := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hIcard⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨I, hImem, ?_⟩
    simp only [box, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    exact (Finset.mem_filter.mp (hIsub hi)).2
  calc
    ((Finset.univ : Finset (Fin ell → Fin q)).filter
        (fun w => h ≤ (Finset.univ.filter (fun i => w i ∈ allow i)).card)).card =
        good.card := by rfl
    _ ≤ (index.biUnion box).card := Finset.card_le_card hcover
    _ ≤ ∑ I ∈ index, (box I).card := by
      simpa using (Finset.card_biUnion_le (s := index) (t := box))
    _ ≤ ∑ I ∈ index, (k ^ h * q ^ h) := by
      apply Finset.sum_le_sum
      intro I hI
      exact hbox I hI
    _ = index.card * (k ^ h * q ^ h) := by simp
    _ ≤ 2 ^ ell * (k ^ h * q ^ h) := by
      gcongr
      rw [Finset.card_powersetCard]
      simpa using Nat.choose_le_two_pow ell h
    _ = 2 ^ ell * k ^ h * q ^ h := by ring

/-! ## Local digit codes and the winning-edge charge -/

/-! ### Agreement sets and good incident edges -/

/-- The coordinates on which an edge's digit word agrees with the list at a vertex. -/
def digitAgreementSet
    {q ell : ℕ} (allow : V → Fin ell → Finset (Fin q))
    (code : E → Fin ell → Fin q) (v : V) (e : E) : Finset (Fin ell) :=
  Finset.univ.filter (fun i => code e i ∈ allow v i)

/-- Edge `e` is good at vertex `v` when its digit word agrees with the lists `allow v` in at least
`h` coordinates. -/
def digitGoodAt
    {q ell h : ℕ} (allow : V → Fin ell → Finset (Fin q))
    (code : E → Fin ell → Fin q) (v : V) (e : E) : Prop :=
  h ≤ (digitAgreementSet allow code v e).card

omit [Fintype V] in
/-- An injective local digit code turns the word count into a bound on good incident edges. -/
theorem digit_good_at_card_le
    {q ell h k : ℕ} (hhalf : 2 * h = ell)
    (allow : V → Fin ell → Finset (Fin q))
    (hallow : ∀ v i, (allow v i).card ≤ k)
    (code : E → Fin ell → Fin q) (left : E → V) (v : V)
    (hinj : ∀ e₁ e₂, left e₁ = v → left e₂ = v →
      (∀ i, code e₁ i = code e₂ i) → e₁ = e₂) :
    (Finset.univ.filter (fun e => left e = v ∧ digitGoodAt (h := h) allow code v e)).card ≤
      2 ^ ell * k ^ h * q ^ h := by
  let allowV : Fin ell → Finset (Fin q) := allow v
  let goodWords : Finset (Fin ell → Fin q) :=
    Finset.univ.filter
      (fun w => h ≤ (Finset.univ.filter (fun i => w i ∈ allowV i)).card)
  let goodEdges : Finset E :=
    Finset.univ.filter (fun e => left e = v ∧ digitGoodAt (h := h) allow code v e)
  have hword : goodWords.card ≤ 2 ^ ell * k ^ h * q ^ h := by
    exact digit_half_agreement_card_le hhalf allowV (fun i => hallow v i)
  have hmap : ∀ e ∈ goodEdges, code e ∈ goodWords := by
    intro e he
    have he' := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa [goodWords, digitGoodAt,
        digitAgreementSet, allowV] using he'.2.2⟩
  have hinj' : Set.InjOn code (↑goodEdges : Set E) := by
    intro e₁ he₁ e₂ he₂ heq
    have h₁ := Finset.mem_filter.mp he₁
    have h₂ := Finset.mem_filter.mp he₂
    exact hinj e₁ e₂ h₁.2.1 h₂.2.1 (fun i => congrFun heq i)
  have hcard : goodEdges.card ≤ goodWords.card := by
    apply Finset.card_le_card_of_injOn code
    · intro e he
      exact hmap e he
    · intro e he e' he' heq
      exact hinj' he he' heq
  simpa [goodEdges] using hcard.trans hword

/--
If every winning edge is half-coordinate-good at at least one endpoint, and the digit code is
injective on each endpoint fiber, then the set `W` of winning edges has at most `2 |V| p` edges,
where `p = 2^ell k^h q^h`.  This is the finite endpoint-counting step in Lemma 16.
-/
theorem digit_winning_card_le
    {q ell h k : ℕ} (hhalf : 2 * h = ell)
    (allowLeft allowRight : V → Fin ell → Finset (Fin q))
    (hallowLeft : ∀ v i, (allowLeft v i).card ≤ k)
    (hallowRight : ∀ v i, (allowRight v i).card ≤ k)
    (codeLeft codeRight : E → Fin ell → Fin q) (left right : E → V)
    (hleft_inj : ∀ v e₁ e₂, left e₁ = v → left e₂ = v →
      (∀ i, codeLeft e₁ i = codeLeft e₂ i) → e₁ = e₂)
    (hright_inj : ∀ v e₁ e₂, right e₁ = v → right e₂ = v →
      (∀ i, codeRight e₁ i = codeRight e₂ i) → e₁ = e₂)
    (W : Finset E)
    (hwin : ∀ e ∈ W,
      digitGoodAt (h := h) allowLeft codeLeft (left e) e ∨
        digitGoodAt (h := h) allowRight codeRight (right e) e) :
    W.card ≤ 2 * Fintype.card V * (2 ^ ell * k ^ h * q ^ h) := by
  let p : ℕ := 2 ^ ell * k ^ h * q ^ h
  let leftGood : Finset E :=
    Finset.univ.filter (fun e => digitGoodAt (h := h) allowLeft codeLeft (left e) e)
  let rightGood : Finset E :=
    Finset.univ.filter (fun e => digitGoodAt (h := h) allowRight codeRight (right e) e)
  let leftFiber : V → Finset E := fun v =>
    Finset.univ.filter (fun e => left e = v ∧ digitGoodAt (h := h) allowLeft codeLeft v e)
  let rightFiber : V → Finset E := fun v =>
    Finset.univ.filter (fun e => right e = v ∧ digitGoodAt (h := h) allowRight codeRight v e)
  have hleftFiber : ∀ v, (leftFiber v).card ≤ p := by
    intro v
    dsimp [leftFiber, p]
    exact digit_good_at_card_le hhalf allowLeft hallowLeft codeLeft left v (hleft_inj v)
  have hrightFiber : ∀ v, (rightFiber v).card ≤ p := by
    intro v
    dsimp [rightFiber, p]
    exact digit_good_at_card_le hhalf allowRight hallowRight codeRight right v (hright_inj v)
  have hleft_cover : leftGood ⊆ (Finset.univ : Finset V).biUnion leftFiber := by
    intro e he
    have he' := Finset.mem_filter.mp he
    apply Finset.mem_biUnion.mpr
    refine ⟨left e, Finset.mem_univ _, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, he'.2⟩⟩
  have hright_cover : rightGood ⊆ (Finset.univ : Finset V).biUnion rightFiber := by
    intro e he
    have he' := Finset.mem_filter.mp he
    apply Finset.mem_biUnion.mpr
    refine ⟨right e, Finset.mem_univ _, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, he'.2⟩⟩
  have hleft_card : leftGood.card ≤ Fintype.card V * p := by
    calc
      leftGood.card ≤ ((Finset.univ : Finset V).biUnion leftFiber).card :=
        Finset.card_le_card hleft_cover
      _ ≤ ∑ v ∈ (Finset.univ : Finset V), (leftFiber v).card := by
        simpa using (Finset.card_biUnion_le (s := (Finset.univ : Finset V))
          (t := leftFiber))
      _ ≤ ∑ v ∈ (Finset.univ : Finset V), p := by
        apply Finset.sum_le_sum
        intro v hv
        exact hleftFiber v
      _ = Fintype.card V * p := by simp
  have hright_card : rightGood.card ≤ Fintype.card V * p := by
    calc
      rightGood.card ≤ ((Finset.univ : Finset V).biUnion rightFiber).card :=
        Finset.card_le_card hright_cover
      _ ≤ ∑ v ∈ (Finset.univ : Finset V), (rightFiber v).card := by
        simpa using (Finset.card_biUnion_le (s := (Finset.univ : Finset V))
          (t := rightFiber))
      _ ≤ ∑ v ∈ (Finset.univ : Finset V), p := by
        apply Finset.sum_le_sum
        intro v hv
        exact hrightFiber v
      _ = Fintype.card V * p := by simp
  have hW_cover : W ⊆ leftGood ∪ rightGood := by
    intro e he
    rcases hwin e he with hleft | hright
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hleft⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hright⟩))
  calc
    W.card ≤ (leftGood ∪ rightGood).card := Finset.card_le_card hW_cover
    _ ≤ leftGood.card + rightGood.card := Finset.card_union_le _ _
    _ ≤ Fintype.card V * p + Fintype.card V * p :=
      Nat.add_le_add hleft_card hright_card
    _ = 2 * Fintype.card V * p := by ring
    _ = 2 * Fintype.card V * (2 ^ ell * k ^ h * q ^ h) := by rfl

/--
The uniform probability form of the Lemma 16 bound on the winning edges.  The degree/cardinality identity is
the finite version of the paper's regular graph normalization `|E| = degree · |V|`.
-/
theorem digit_winning_uniform_prob_le
    [Nonempty E] [DecidableEq E] {q ell h k d : ℕ} (hhalf : 2 * h = ell)
    (hd : 0 < d) (hV : 0 < Fintype.card V)
    (hcard : Fintype.card E = d * Fintype.card V)
    (allowLeft allowRight : V → Fin ell → Finset (Fin q))
    (hallowLeft : ∀ v i, (allowLeft v i).card ≤ k)
    (hallowRight : ∀ v i, (allowRight v i).card ≤ k)
    (codeLeft codeRight : E → Fin ell → Fin q) (left right : E → V)
    (hleft_inj : ∀ v e₁ e₂, left e₁ = v → left e₂ = v →
      (∀ i, codeLeft e₁ i = codeLeft e₂ i) → e₁ = e₂)
    (hright_inj : ∀ v e₁ e₂, right e₁ = v → right e₂ = v →
      (∀ i, codeRight e₁ i = codeRight e₂ i) → e₁ = e₂)
    (W : Finset E)
    (hwin : ∀ e ∈ W,
      digitGoodAt (h := h) allowLeft codeLeft (left e) e ∨
        digitGoodAt (h := h) allowRight codeRight (right e) e) :
    (FDist.uniform E).prob (fun e => e ∈ W) ≤
      ((2 * (2 ^ ell * k ^ h * q ^ h) : ℕ) : ℝ) / d := by
  have hcardW := digit_winning_card_le hhalf allowLeft allowRight hallowLeft hallowRight
    codeLeft codeRight left right hleft_inj hright_inj W hwin
  have hprob : (FDist.uniform E).prob (fun e => e ∈ W) =
      (W.card : ℝ) / (Fintype.card E : ℝ) := by
    rw [FDist.uniform_prob_eq_average_indicator]
    rw [Finset.sum_boole]
    simp
  rw [hprob, hcard, Nat.cast_mul]
  have hVreal : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have hdreal : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hWreal : (W.card : ℝ) ≤
      2 * (Fintype.card V : ℝ) * (2 ^ ell * k ^ h * q ^ h : ℕ) := by
    exact_mod_cast hcardW
  have hden : 0 < (d : ℝ) * Fintype.card V := mul_pos hdreal hVreal
  calc
    (W.card : ℝ) / (d * Fintype.card V) ≤
        (2 * (Fintype.card V : ℝ) * (2 ^ ell * k ^ h * q ^ h : ℕ)) /
          (d * Fintype.card V) := div_le_div_of_nonneg_right hWreal hden.le
    _ = ((2 * (2 ^ ell * k ^ h * q ^ h) : ℕ) : ℝ) / d := by
      field_simp
      norm_num [Nat.cast_mul]

/-! ## The digitized orientation game -/

/-- A Section 5.3 answer: at most `k` possible symbols in every digit coordinate. -/
def DigitListAnswer (q ell k : ℕ) :=
  {a : Fin ell → Finset (Fin q) // ∀ i, (a i).card ≤ k}

instance digitListAnswerFintype (q ell k : ℕ) : Fintype (DigitListAnswer q ell k) :=
  inferInstanceAs (Fintype {a : Fin ell → Finset (Fin q) // ∀ i, (a i).card ≤ k})

instance digitListAnswerNonempty (q ell k : ℕ) : Nonempty (DigitListAnswer q ell k) :=
  ⟨⟨fun _ => ∅, by intro i; simp⟩⟩

/-- A digit word is good for an answer list when at least `h` coordinates are listed. -/
def digitAnswerGoodAt
    {q ell h k : ℕ} (code : E → Fin ell → Fin q) (e : E)
    (a : DigitListAnswer q ell k) : Prop :=
  h ≤ (Finset.univ.filter (fun i => code e i ∈ a.1 i)).card

/--
The finite acceptance predicate for the modified Section 5.3 game.  The two code maps are
endpoint-local neighbor numberings.  An accepted edge is charged to the endpoint at which its
orientation is outgoing, so the orientation witness is represented by the left/right disjunction.
-/
def digitOrientationWins
    {q ell h k : ℕ} (codeLeft codeRight : E → Fin ell → Fin q)
    (e : E) (a b : DigitListAnswer q ell k) : Prop :=
  digitAnswerGoodAt (h := h) codeLeft e a ∨ digitAnswerGoodAt (h := h) codeRight e b

/--
The Section 5.3 digitized orientation game.  The verifier samples a dart, sends its endpoints,
and accepts when the common dart is compatible with one endpoint's outgoing digit lists.
-/
def digitOrientationGame
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (q ell h k : ℕ) [Nonempty H.Dart]
    (codeLeft codeRight : H.Dart → Fin ell → Fin q) :
    EdgeGame V V (DigitListAnswer q ell k) (DigitListAnswer q ell k) H.Dart where
  q := FDist.uniform H.Dart
  left := fun e => e.fst
  right := fun e => e.snd
  accept := digitOrientationWins (h := h) codeLeft codeRight

/-! ## Transporting an orientation strategy to digit lists -/

/-- The darts directed away from `v` by an orientation, with `v` as their first endpoint. -/
def outgoingDartFinsetLeft
    (H : SimpleGraph V) [DecidableRel H.Adj] [DecidableEq V]
    (o : V → V → Bool) (v : V) : Finset H.Dart :=
  Finset.univ.filter (fun e => e.fst = v ∧ o v e.snd = false)

/-- The darts directed away from `v` by an orientation, with `v` as their second endpoint. -/
def outgoingDartFinsetRight
    (H : SimpleGraph V) [DecidableRel H.Adj] [DecidableEq V]
    (o : V → V → Bool) (v : V) : Finset H.Dart :=
  Finset.univ.filter (fun e => e.snd = v ∧ o v e.fst = false)

omit [Fintype V] in
lemma outgoingDartFinsetLeft_card_le
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    {k : ℕ} (o : V → V → Bool) (v : V)
    (hfeed : orientationFed H k v (o v)) :
    (outgoingDartFinsetLeft H o v).card ≤ k := by
  let W := outgoingDartFinsetLeft H o v
  let target : Finset V :=
    (H.neighborFinset v).filter (fun u => o v u = false)
  let f : {e : H.Dart // e ∈ W} → {u : V // u ∈ target} := fun e => by
    have he : e.1.fst = v ∧ o v e.1.snd = false :=
      (Finset.mem_filter.mp e.2).2
    refine ⟨e.1.snd, ?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_, he.2⟩
    apply (H.mem_neighborFinset v e.1.snd).2
    rw [← he.1]
    exact e.1.adj
  have hf : Function.Injective f := by
    intro e e' heq
    have hsnd : e.1.snd = e'.1.snd := congrArg (fun z => z.1) heq
    have he : e.1.fst = v := (Finset.mem_filter.mp e.2).2.1
    have he' : e'.1.fst = v := (Finset.mem_filter.mp e'.2).2.1
    apply Subtype.ext
    apply SimpleGraph.Dart.ext
    exact Prod.ext (he.trans he'.symm) hsnd
  calc
    (outgoingDartFinsetLeft H o v).card = W.card := by rfl
    _ = Fintype.card {e : H.Dart // e ∈ W} := (Fintype.card_coe W).symm
    _ ≤ Fintype.card {u : V // u ∈ target} := Fintype.card_le_of_injective f hf
    _ = target.card := Fintype.card_coe target
    _ ≤ k := by simpa [target, orientationFed] using hfeed

omit [Fintype V] in
lemma outgoingDartFinsetRight_card_le
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] [DecidableEq V]
    {k : ℕ} (o : V → V → Bool) (v : V)
    (hfeed : orientationFed H k v (o v)) :
    (outgoingDartFinsetRight H o v).card ≤ k := by
  let W := outgoingDartFinsetRight H o v
  let target : Finset V :=
    (H.neighborFinset v).filter (fun u => o v u = false)
  let f : {e : H.Dart // e ∈ W} → {u : V // u ∈ target} := fun e => by
    have he : e.1.snd = v ∧ o v e.1.fst = false :=
      (Finset.mem_filter.mp e.2).2
    refine ⟨e.1.fst, ?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_, he.2⟩
    apply (H.mem_neighborFinset v e.1.fst).2
    rw [← he.1]
    exact e.1.adj.symm
  have hf : Function.Injective f := by
    intro e e' heq
    have hfst : e.1.fst = e'.1.fst := congrArg (fun z => z.1) heq
    have he : e.1.snd = v := (Finset.mem_filter.mp e.2).2.1
    have he' : e'.1.snd = v := (Finset.mem_filter.mp e'.2).2.1
    apply Subtype.ext
    apply SimpleGraph.Dart.ext
    exact Prod.ext hfst (he.trans he'.symm)
  calc
    (outgoingDartFinsetRight H o v).card = W.card := by rfl
    _ = Fintype.card {e : H.Dart // e ∈ W} := (Fintype.card_coe W).symm
    _ ≤ Fintype.card {u : V // u ∈ target} := Fintype.card_le_of_injective f hf
    _ = target.card := Fintype.card_coe target
    _ ≤ k := by simpa [target, orientationFed] using hfeed

/-- The digit-list answer whose lists are all empty. -/
def emptyDigitListAnswer (q ell k : ℕ) : DigitListAnswer q ell k :=
  ⟨fun _ => ∅, by intro i; simp⟩

/-- Lists of endpoint-local codes for the darts directed away from a fed vertex. -/
def leftDigitAnswerOfFedOrientation
    {q ell k : ℕ} (H : SimpleGraph V) [DecidableRel H.Adj]
    [DecidableEq V] (codeLeft : H.Dart → Fin ell → Fin q)
    (o : V → V → Bool) (v : V)
    (hfeed : orientationFed H k v (o v)) : DigitListAnswer q ell k :=
  ⟨fun i => (outgoingDartFinsetLeft H o v).image (fun e => codeLeft e i), by
    intro i
    exact (Finset.card_image_le.trans
      (outgoingDartFinsetLeft_card_le H o v hfeed))⟩

/-- The second-endpoint analogue of `leftDigitAnswerOfFedOrientation`: the lists of codes of the
darts directed away from a fed vertex `v`, with `v` as their second endpoint. -/
def rightDigitAnswerOfFedOrientation
    {q ell k : ℕ} (H : SimpleGraph V) [DecidableRel H.Adj]
    [DecidableEq V] (codeRight : H.Dart → Fin ell → Fin q)
    (o : V → V → Bool) (v : V)
    (hfeed : orientationFed H k v (o v)) : DigitListAnswer q ell k :=
  ⟨fun i => (outgoingDartFinsetRight H o v).image (fun e => codeRight e i), by
    intro i
    exact (Finset.card_image_le.trans
      (outgoingDartFinsetRight_card_le H o v hfeed))⟩

/-- Extend fed-vertex digit lists by the empty answer on vertices outside the fed set. -/
def leftDigitAnswerOfOrientation
    {q ell k : ℕ} (H : SimpleGraph V) [DecidableRel H.Adj]
    [DecidableEq V] (codeLeft : H.Dart → Fin ell → Fin q)
    (o : V → V → Bool) (v : V) : DigitListAnswer q ell k :=
  if hfeed : orientationFed H k v (o v) then
    leftDigitAnswerOfFedOrientation H codeLeft o v hfeed
  else emptyDigitListAnswer q ell k

/-- The second-endpoint analogue of `leftDigitAnswerOfOrientation`: the lists of
`rightDigitAnswerOfFedOrientation` at fed vertices, and the empty answer elsewhere. -/
def rightDigitAnswerOfOrientation
    {q ell k : ℕ} (H : SimpleGraph V) [DecidableRel H.Adj]
    [DecidableEq V] (codeRight : H.Dart → Fin ell → Fin q)
    (o : V → V → Bool) (v : V) : DigitListAnswer q ell k :=
  if hfeed : orientationFed H k v (o v) then
    rightDigitAnswerOfFedOrientation H codeRight o v hfeed
  else emptyDigitListAnswer q ell k

omit [Fintype V] in
/--
The strategy transport of Section 5.3.  In a `δ`-regular graph where every nonempty vertex set
of size at most `m` admits an orientation boundary step, every set `S` of darts with
`2 |S| ≤ m` is won in full by some strategy of the digitized game.  The strategy comes from an
orientation that feeds every endpoint of `S`: each vertex answers with the digit lists of its
outgoing darts.
-/
theorem feigeKilian_digit_orientation_perfect_strategy_on_dart_subset
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [LinearOrder V]
    (δ k m q ell h : ℕ) [Nonempty H.Dart]
    (hreg : H.IsRegularOfDegree δ)
    (hstep : ∀ Q : Finset V, Q.Nonempty → Q.card ≤ m →
      ∃ v, orientationBoundaryStep H δ k Q v)
    (hhalf : 2 * h = ell)
    (S : Finset H.Dart) (hS : 2 * S.card ≤ m)
    (codeLeft codeRight : H.Dart → Fin ell → Fin q) :
    ∃ σ : Strategy V V (DigitListAnswer q ell k) (DigitListAnswer q ell k),
      ∀ e ∈ S,
        (digitOrientationGame H q ell h k codeLeft codeRight).wins e
          (σ.1 e.fst) (σ.2 e.snd) := by
  let Q : Finset V := orientationEndpointCarrier H S
  have hQ : Q.card ≤ m := by
    exact (orientationEndpointCarrier_card_le H S).trans hS
  obtain ⟨o, horient, hfeed⟩ :=
    feigeKilian_exists_orientation_feeding_finset H δ k m hreg hstep Q hQ
  let σ : Strategy V V (DigitListAnswer q ell k) (DigitListAnswer q ell k) :=
    (fun v => leftDigitAnswerOfOrientation H codeLeft o v,
      fun v => rightDigitAnswerOfOrientation H codeRight o v)
  refine ⟨σ, ?_⟩
  intro e he
  have hleftQ : e.fst ∈ Q := by
    dsimp [Q]
    unfold orientationEndpointCarrier
    exact Finset.mem_biUnion.mpr ⟨e, he, by simp⟩
  have hrightQ : e.snd ∈ Q := by
    dsimp [Q]
    unfold orientationEndpointCarrier
    exact Finset.mem_biUnion.mpr ⟨e, he, by simp⟩
  have hleftfeed : orientationFed H k e.fst (o e.fst) := hfeed e.fst hleftQ
  have hrightfeed : orientationFed H k e.snd (o e.snd) := hfeed e.snd hrightQ
  have hleftEq :
      σ.1 e.fst = leftDigitAnswerOfFedOrientation H codeLeft o e.fst hleftfeed := by
    dsimp [σ]
    simp [leftDigitAnswerOfOrientation, hleftfeed]
  have hrightEq :
      σ.2 e.snd = rightDigitAnswerOfFedOrientation H codeRight o e.snd hrightfeed := by
    dsimp [σ]
    simp [rightDigitAnswerOfOrientation, hrightfeed]
  change digitOrientationWins (h := h) codeLeft codeRight e
      (σ.1 e.fst) (σ.2 e.snd)
  by_cases hdir : o e.fst e.snd = false
  · have hleftOut : e ∈ outgoingDartFinsetLeft H o e.fst := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, ⟨rfl, hdir⟩⟩
    have hleftAll : ∀ i, codeLeft e i ∈ (σ.1 e.fst).1 i := by
      intro i
      rw [hleftEq]
      change codeLeft e i ∈
        (outgoingDartFinsetLeft H o e.fst).image (fun e => codeLeft e i)
      exact Finset.mem_image.mpr ⟨e, hleftOut, rfl⟩
    have hgoodLeft : digitAnswerGoodAt (h := h) codeLeft e (σ.1 e.fst) := by
      unfold digitAnswerGoodAt
      have hfilter :
          (Finset.univ : Finset (Fin ell)).filter
              (fun i => codeLeft e i ∈ (σ.1 e.fst).1 i) = Finset.univ := by
        apply Finset.filter_eq_self.mpr
        intro i hi
        exact hleftAll i
      rw [hfilter]
      simpa using (show h ≤ ell by omega)
    exact Or.inl hgoodLeft
  · have hrightDir : o e.snd e.fst = false := by
      by_cases hright : o e.snd e.fst = false
      · exact hright
      · have hleftTrue : o e.fst e.snd = true := Bool.eq_true_of_not_eq_false hdir
        have hrightTrue : o e.snd e.fst = true := Bool.eq_true_of_not_eq_false hright
        have hcons := horient e.adj
        have hcontr : (true : Bool) = Bool.not true := by
            simp [hleftTrue, hrightTrue] at hcons
        simp at hcontr
    have hrightOut : e ∈ outgoingDartFinsetRight H o e.snd := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, ⟨rfl, hrightDir⟩⟩
    have hrightAll : ∀ i, codeRight e i ∈ (σ.2 e.snd).1 i := by
      intro i
      rw [hrightEq]
      change codeRight e i ∈
        (outgoingDartFinsetRight H o e.snd).image (fun e => codeRight e i)
      exact Finset.mem_image.mpr ⟨e, hrightOut, rfl⟩
    have hgoodRight : digitAnswerGoodAt (h := h) codeRight e (σ.2 e.snd) := by
      unfold digitAnswerGoodAt
      have hfilter :
          (Finset.univ : Finset (Fin ell)).filter
              (fun i => codeRight e i ∈ (σ.2 e.snd).1 i) = Finset.univ := by
        apply Finset.filter_eq_self.mpr
        intro i hi
        exact hrightAll i
      rw [hfilter]
      simpa using (show h ≤ ell by omega)
    exact Or.inr hgoodRight

omit [Fintype V] in
theorem feigeKilian_digit_orientation_value_le
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V]
    (q ell h k δ : ℕ) [Nonempty H.Dart]
    (hhalf : 2 * h = ell)
    (hreg : H.IsRegularOfDegree δ) (hδ : 0 < δ)
    (codeLeft codeRight : H.Dart → Fin ell → Fin q)
    (hleft_inj : ∀ v e₁ e₂, e₁.fst = v → e₂.fst = v →
      (∀ i, codeLeft e₁ i = codeLeft e₂ i) → e₁ = e₂)
    (hright_inj : ∀ v e₁ e₂, e₁.snd = v → e₂.snd = v →
      (∀ i, codeRight e₁ i = codeRight e₂ i) → e₁ = e₂) :
    (digitOrientationGame H q ell h k codeLeft codeRight).value ≤
      ((2 * (2 ^ ell * k ^ h * q ^ h) : ℕ) : ℝ) / δ := by
  have hcardDart : Fintype.card H.Dart = δ * Fintype.card V := by
    rw [H.dart_card_eq_sum_degrees]
    simp_rw [hreg.degree_eq]
    simp [mul_comm]
  let : Nonempty V := by
    rcases (inferInstance : Nonempty H.Dart) with ⟨e⟩
    exact ⟨e.fst⟩
  refine (digitOrientationGame H q ell h k codeLeft codeRight).value_le_of_forall_strategy ?_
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
      digitOrientationWins (h := h) codeLeft codeRight e (σ.1 e.fst) (σ.2 e.snd))
  have hwin : ∀ e ∈ W,
      digitGoodAt (h := h) allowLeft codeLeft e.fst e ∨
        digitGoodAt (h := h) allowRight codeRight e.snd e := by
    intro e he
    have he' := Finset.mem_filter.mp he
    simpa [allowLeft, allowRight, digitOrientationWins, digitAnswerGoodAt,
      digitGoodAt, digitAgreementSet] using he'.2
  have hbound := digit_winning_uniform_prob_le
    (V := V) (E := H.Dart) hhalf hδ (Fintype.card_pos) hcardDart
    allowLeft allowRight hallowLeft hallowRight codeLeft codeRight
    (fun e => e.fst) (fun e => e.snd) hleft_inj hright_inj W hwin
  change (FDist.uniform H.Dart).prob (fun e =>
    digitOrientationWins (h := h) codeLeft codeRight e (σ.1 e.fst) (σ.2 e.snd)) ≤ _
  simpa [W, digitOrientationGame, EdgeGame.winProb] using hbound

/-! ## The finite `q = 5k` decay bound -/

lemma feigeKilian_digit_decay_ratio_eq
    {q ell h k d : ℕ} (hk : 0 < k) (hq : q = 5 * k)
    (hhalf : 2 * h = ell) (hdegree : d = q ^ ell) :
    ((2 * (2 ^ ell * k ^ h * q ^ h) : ℕ) : ℝ) / d =
      2 * ((4 : ℝ) / 5) ^ h := by
  subst q
  subst ell
  subst d
  norm_num [Nat.cast_mul, Nat.cast_pow, mul_pow, pow_mul, pow_add]
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  field_simp [hkR]
  have hkpow : ((k : ℝ) ^ h) ^ 2 = ((k : ℝ) ^ 2) ^ h := by
    calc
      ((k : ℝ) ^ h) ^ 2 = (k : ℝ) ^ (h * 2) := (pow_mul (k : ℝ) h 2).symm
      _ = (k : ℝ) ^ (2 * h) := by rw [Nat.mul_comm]
      _ = ((k : ℝ) ^ 2) ^ h := pow_mul (k : ℝ) 2 h
  have hconstL : (4 : ℝ) ^ h * 5 ^ h = 20 ^ h := by
    rw [← mul_pow]
    norm_num
  have hconstR : (25 : ℝ) ^ h * (4 / 5) ^ h = 20 ^ h := by
    rw [← mul_pow]
    norm_num
  calc
    4 ^ h * ((k : ℝ) ^ h) ^ 2 * 5 ^ h =
        (4 ^ h * 5 ^ h) * ((k : ℝ) ^ h) ^ 2 := by ring
    _ = 20 ^ h * ((k : ℝ) ^ 2) ^ h := by rw [hconstL, hkpow]
    _ = (20 * (k : ℝ) ^ 2) ^ h := by rw [mul_pow]
    _ = (25 ^ h * (4 / 5) ^ h) * ((k : ℝ) ^ 2) ^ h := by
      rw [hconstR, mul_pow]
    _ = 25 ^ h * ((k : ℝ) ^ 2) ^ h * (4 / 5) ^ h := by ring

/-! ## Canonical neighbor digit codes -/

/--
The arbitrary neighbor ordering in Section 5.3 can be realized by finite equivalences.  The
first-endpoint dart fiber and the second-endpoint dart fiber both have cardinality `q^ell` in a
`q^ell`-regular graph.  Encoding the resulting index with `finFunctionFinEquiv.symm` gives the
`ell` base-`q` digits used by the digitized orientation game.
-/
theorem feigeKilian_exists_digit_codes_of_regular
    {V : Type*}
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V]
    (q ell : ℕ)
    (hreg : H.IsRegularOfDegree (q ^ ell)) :
    ∃ codeLeft codeRight : H.Dart → Fin ell → Fin q,
      (∀ v e₁ e₂, e₁.fst = v → e₂.fst = v →
        (∀ i, codeLeft e₁ i = codeLeft e₂ i) → e₁ = e₂) ∧
      (∀ v e₁ e₂, e₁.snd = v → e₂.snd = v →
        (∀ i, codeRight e₁ i = codeRight e₂ i) → e₁ = e₂) := by
  let leftFiber : V → Finset H.Dart := fun v => {e | e.fst = v}
  let rightFiber : V → Finset H.Dart := fun v => {e | e.snd = v}
  have hleftCard : ∀ v, (leftFiber v).card = q ^ ell := by
    intro v
    dsimp [leftFiber]
    rw [SimpleGraph.dart_fst_fiber_card_eq_degree]
    exact hreg.degree_eq v
  have hrightCard : ∀ v, (rightFiber v).card = q ^ ell := by
    intro v
    let fiberEquiv :
        {e : H.Dart // e ∈ rightFiber v} ≃ {e : H.Dart // e ∈ leftFiber v} :=
      { toFun := fun e => ⟨e.1.symm, by
          have he := (Finset.mem_filter.mp (show e.1 ∈ rightFiber v from e.2)).2
          dsimp [rightFiber] at he
          have he' : e.1.snd = v := he
          simp only [leftFiber, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, he'⟩⟩
        invFun := fun e => ⟨e.1.symm, by
          have he := (Finset.mem_filter.mp (show e.1 ∈ leftFiber v from e.2)).2
          dsimp [leftFiber] at he
          have he' : e.1.fst = v := he
          simp only [rightFiber, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, he'⟩⟩
        left_inv := by
          intro e
          apply Subtype.ext
          simp
        right_inv := by
          intro e
          apply Subtype.ext
          simp }
    calc
      (rightFiber v).card =
          Fintype.card {e : H.Dart // e ∈ rightFiber v} :=
        (Fintype.card_coe _).symm
      _ = Fintype.card {e : H.Dart // e ∈ leftFiber v} :=
        Fintype.card_congr fiberEquiv
      _ = (leftFiber v).card := Fintype.card_coe _
      _ = q ^ ell := hleftCard v
  let leftIndex : ∀ v, {e : H.Dart // e ∈ leftFiber v} ≃ Fin (q ^ ell) :=
    fun v => Fintype.equivFinOfCardEq
      ((Fintype.card_coe (leftFiber v)).trans (hleftCard v))
  let rightIndex : ∀ v, {e : H.Dart // e ∈ rightFiber v} ≃ Fin (q ^ ell) :=
    fun v => Fintype.equivFinOfCardEq
      ((Fintype.card_coe (rightFiber v)).trans (hrightCard v))
  let codeLeft : H.Dart → Fin ell → Fin q := fun e =>
    (finFunctionFinEquiv.symm
      (leftIndex e.fst ⟨e, by simp [leftFiber]⟩))
  let codeRight : H.Dart → Fin ell → Fin q := fun e =>
    (finFunctionFinEquiv.symm
      (rightIndex e.snd ⟨e, by simp [rightFiber]⟩))
  have hcodeLeftAt : ∀ (v : V) (e : H.Dart) (he : e.fst = v)
      (heMem : e ∈ leftFiber v),
      codeLeft e =
        (finFunctionFinEquiv.symm (leftIndex v ⟨e, heMem⟩)) := by
    intro v e he heMem
    subst v
    rfl
  have hcodeRightAt : ∀ (v : V) (e : H.Dart) (he : e.snd = v)
      (heMem : e ∈ rightFiber v),
      codeRight e =
        (finFunctionFinEquiv.symm (rightIndex v ⟨e, heMem⟩)) := by
    intro v e he heMem
    subst v
    rfl
  refine ⟨codeLeft, codeRight, ?_, ?_⟩
  · intro v e₁ e₂ he₁ he₂ hcode
    have he₁Mem : e₁ ∈ leftFiber v := by simp [leftFiber, he₁]
    have he₂Mem : e₂ ∈ leftFiber v := by simp [leftFiber, he₂]
    have hidx : leftIndex v ⟨e₁, he₁Mem⟩ =
        leftIndex v ⟨e₂, he₂Mem⟩ := by
      apply finFunctionFinEquiv.symm.injective
      funext i
      rw [← hcodeLeftAt v e₁ he₁ he₁Mem, ← hcodeLeftAt v e₂ he₂ he₂Mem]
      exact hcode i
    exact congrArg Subtype.val ((leftIndex v).injective hidx)
  · intro v e₁ e₂ he₁ he₂ hcode
    have he₁Mem : e₁ ∈ rightFiber v := by simp [rightFiber, he₁]
    have he₂Mem : e₂ ∈ rightFiber v := by simp [rightFiber, he₂]
    have hidx : rightIndex v ⟨e₁, he₁Mem⟩ =
        rightIndex v ⟨e₂, he₂Mem⟩ := by
      apply finFunctionFinEquiv.symm.injective
      funext i
      rw [← hcodeRightAt v e₁ he₁ he₁Mem, ← hcodeRightAt v e₂ he₂ he₂Mem]
      exact hcode i
    exact congrArg Subtype.val ((rightIndex v).injective hidx)

omit [Fintype V] in
/-- The finite decay form of the Section 5.3 value bound, before choosing an asymptotic graph
family. -/
theorem feigeKilian_digit_orientation_value_le_five_k
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V]
    (q ell h k δ : ℕ) [Nonempty H.Dart]
    (hhalf : 2 * h = ell) (_hh : 0 < h) (hk : 0 < k) (hq : q = 5 * k)
    (hdegree : δ = q ^ ell)
    (hreg : H.IsRegularOfDegree δ)
    (codeLeft codeRight : H.Dart → Fin ell → Fin q)
    (hleft_inj : ∀ v e₁ e₂, e₁.fst = v → e₂.fst = v →
      (∀ i, codeLeft e₁ i = codeLeft e₂ i) → e₁ = e₂)
    (hright_inj : ∀ v e₁ e₂, e₁.snd = v → e₂.snd = v →
      (∀ i, codeRight e₁ i = codeRight e₂ i) → e₁ = e₂) :
    (digitOrientationGame H q ell h k codeLeft codeRight).value ≤
      2 * ((4 : ℝ) / 5) ^ h := by
  have hqpos : 0 < q := by omega
  have hδ : 0 < δ := by
    rw [hdegree]
    exact Nat.pow_pos hqpos
  have hbase := feigeKilian_digit_orientation_value_le H q ell h k δ hhalf hreg hδ
    codeLeft codeRight hleft_inj hright_inj
  calc
    (digitOrientationGame H q ell h k codeLeft codeRight).value ≤
        ((2 * (2 ^ ell * k ^ h * q ^ h) : ℕ) : ℝ) / δ := hbase
    _ = 2 * ((4 : ℝ) / 5) ^ h := feigeKilian_digit_decay_ratio_eq hk hq hhalf hdegree

/--
The Section 5.3 finite value bound with the neighbor order chosen internally.  The regular graph
itself supplies the two digit code maps, so no ordering is needed as an additional hypothesis.
-/
theorem feigeKilian_digit_orientation_value_le_five_k_of_regular
    {V : Type*}
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [Nonempty H.Dart]
    (q h k : ℕ) (hh : 0 < h) (hk : 0 < k) (hq : q = 5 * k)
    (hreg : H.IsRegularOfDegree (q ^ (2 * h))) :
    ∃ codeLeft codeRight : H.Dart → Fin (2 * h) → Fin q,
      (digitOrientationGame H q (2 * h) h k codeLeft codeRight).value ≤
        2 * ((4 : ℝ) / 5) ^ h := by
  obtain ⟨codeLeft, codeRight, hleft_inj, hright_inj⟩ :=
    feigeKilian_exists_digit_codes_of_regular H q (2 * h) hreg
  refine ⟨codeLeft, codeRight, ?_⟩
  exact feigeKilian_digit_orientation_value_le_five_k H q (2 * h) h k
    (q ^ (2 * h)) (by rfl) hh hk hq (by rfl) hreg
    codeLeft codeRight hleft_inj hright_inj

/-- The eventual constant absorption needed to turn the finite `2 · (4/5)^h` bound into a
polynomial bound.  The threshold `h ≥ 16` is an explicit finite version of the paper's
asymptotic suppression of constant factors. -/
theorem feigeKilian_factor_absorption_of_half {h : ℕ} (hh : 16 ≤ h) :
    2 * ((4 : ℝ) / 5) ^ h ≤ ((4 : ℝ) / 5) ^ ((h : ℝ) / 2) := by
  let ρ : ℝ := 4 / 5
  have hρpos : 0 < ρ := by norm_num [ρ]
  have hρnonneg : 0 ≤ ρ := hρpos.le
  have hhR : (16 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hx : (8 : ℝ) ≤ (h : ℝ) / 2 := by linarith
  have hbase : (1 : ℝ) ≤ (5 / 4 : ℝ) := by norm_num
  have hconst : (2 : ℝ) ≤ (5 / 4 : ℝ) ^ (8 : ℝ) := by
    norm_num
  have hpow : (2 : ℝ) ≤ (5 / 4 : ℝ) ^ ((h : ℝ) / 2) :=
    hconst.trans (Real.rpow_le_rpow_of_exponent_le hbase hx)
  have hpowρ : (2 : ℝ) * ρ ^ ((h : ℝ) / 2) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hpow
      (Real.rpow_nonneg hρnonneg ((h : ℝ) / 2))
    have hmul' : ρ ^ ((h : ℝ) / 2) * 2 ≤
        (5 / 4 : ℝ) ^ ((h : ℝ) / 2) * ρ ^ ((h : ℝ) / 2) := by
      calc
        ρ ^ ((h : ℝ) / 2) * 2 = 2 * ρ ^ ((h : ℝ) / 2) := by ring
        _ ≤ _ := hmul
    calc
      2 * ρ ^ ((h : ℝ) / 2) = ρ ^ ((h : ℝ) / 2) * 2 := by ring
      _ ≤ (5 / 4 : ℝ) ^ ((h : ℝ) / 2) * ρ ^ ((h : ℝ) / 2) := hmul'
      _ = 1 := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5 / 4) hρnonneg]
        norm_num [ρ]
  have hsplit : ρ ^ (h : ℝ) =
      ρ ^ ((h : ℝ) / 2) * ρ ^ ((h : ℝ) / 2) := by
    rw [← Real.rpow_add hρpos]
    congr 1
    ring
  have hmul := mul_le_mul_of_nonneg_right hpowρ
    (Real.rpow_nonneg hρnonneg ((h : ℝ) / 2))
  calc
    2 * ((4 : ℝ) / 5) ^ h =
        (2 * ρ ^ ((h : ℝ) / 2)) * ρ ^ ((h : ℝ) / 2) := by
      rw [← Real.rpow_natCast ρ h, hsplit]
      simp [ρ, mul_assoc]
    _ ≤ 1 * ρ ^ ((h : ℝ) / 2) := hmul
    _ = ((4 : ℝ) / 5) ^ ((h : ℝ) / 2) := by simp [ρ]

/-- The parameterized family form of the Section 5.3 value bound.  If the graph size is
`q^(2*h*t)` and its degree is `q^(2*h)`, then the degree is exactly the size to the power
`1/t`, matching the paper's choice `delta(n) = n^epsilon` with `epsilon = 1/t`.  The theorem
does not assert existence of the required expander family; it takes the graph and code
hypotheses explicitly and supplies the paper's eventual polynomial value bound. -/
theorem feigeKilian_digit_orientation_value_le_nat_rpow
    {V : Type*}
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [Nonempty H.Dart]
    (q k t h : ℕ) (hsize : Fintype.card V = q ^ (2 * h * t))
    (ht : 0 < t) (hh : 16 ≤ h) (hk : 0 < k) (hq : q = 5 * k)
    (hreg : H.IsRegularOfDegree (q ^ (2 * h)))
    (codeLeft codeRight : H.Dart → Fin (2 * h) → Fin q)
    (hleft_inj : ∀ v e₁ e₂, e₁.fst = v → e₂.fst = v →
      (∀ i, codeLeft e₁ i = codeLeft e₂ i) → e₁ = e₂)
    (hright_inj : ∀ v e₁ e₂, e₁.snd = v → e₂.snd = v →
      (∀ i, codeRight e₁ i = codeRight e₂ i) → e₁ = e₂) :
    ∃ c : ℝ, 0 < c ∧
      (digitOrientationGame H q (2 * h) h k codeLeft codeRight).value ≤
        (Fintype.card V : ℝ) ^ (-c) := by
  have hqgt : 1 < q := by omega
  have hfinite := feigeKilian_digit_orientation_value_le_five_k
    H q (2 * h) h k (q ^ (2 * h)) (by rfl) (by omega) hk hq (by rfl) hreg
      codeLeft codeRight hleft_inj hright_inj
  let c : ℝ := Real.log (5 / 4) / (4 * (t : ℝ) * Real.log q)
  refine ⟨c, ?_, ?_⟩
  · have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hqgt
    have hqlog : 0 < Real.log (q : ℝ) := Real.log_pos hqR
    have htR : 0 < (t : ℝ) := by exact_mod_cast ht
    dsimp [c]
    positivity
  · have hsizeR : (Fintype.card V : ℝ) = (q : ℝ) ^ (2 * h * t) := by
      rw [hsize, Nat.cast_pow]
    have hidentity :
        ((Fintype.card V : ℝ) ^ (-c)) =
          ((4 : ℝ) / 5) ^ ((h : ℝ) / 2) := by
      rw [hsizeR]
      dsimp [c]
      have hqR : 0 < (q : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hqgt)
      have hqlog : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hqgt)
      have htR : 0 < (t : ℝ) := by exact_mod_cast ht
      rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (q : ℝ) ^ (2 * h * t))]
      rw [Real.log_pow]
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
      have hlog : Real.log (4 / 5) = -Real.log (5 / 4) := by
        rw [show (4 / 5 : ℝ) = (5 / 4)⁻¹ by norm_num, Real.log_inv]
      rw [hlog]
      congr 1
      field_simp
      norm_num [Nat.cast_mul]
      ring
    calc
      (digitOrientationGame H q (2 * h) h k codeLeft codeRight).value ≤
          2 * ((4 : ℝ) / 5) ^ h := hfinite
      _ ≤ ((4 : ℝ) / 5) ^ ((h : ℝ) / 2) :=
        feigeKilian_factor_absorption_of_half hh
      _ = (Fintype.card V : ℝ) ^ (-c) := hidentity.symm

/--
The Section 5.3 polynomial value bound, with the neighbor digit ordering supplied by the regular
graph.  This is the paper's form: the code maps are chosen by the theorem, while the finite decay
and the cardinality-to-real-power conversion come from the bound above.
-/
theorem feigeKilian_digit_orientation_value_le_nat_rpow_of_regular
    {V : Type*}
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [Nonempty H.Dart]
    (q k t h : ℕ) (hsize : Fintype.card V = q ^ (2 * h * t))
    (ht : 0 < t) (hh : 16 ≤ h) (hk : 0 < k) (hq : q = 5 * k)
    (hreg : H.IsRegularOfDegree (q ^ (2 * h))) :
    ∃ codeLeft codeRight : H.Dart → Fin (2 * h) → Fin q,
      ∃ c : ℝ, 0 < c ∧
        (digitOrientationGame H q (2 * h) h k codeLeft codeRight).value ≤
          (Fintype.card V : ℝ) ^ (-c) := by
  obtain ⟨codeLeft, codeRight, hleft_inj, hright_inj⟩ :=
    feigeKilian_exists_digit_codes_of_regular H q (2 * h) hreg
  obtain ⟨c, hc, hbound⟩ := feigeKilian_digit_orientation_value_le_nat_rpow
    H q k t h hsize ht hh hk hq hreg codeLeft codeRight hleft_inj hright_inj
  exact ⟨codeLeft, codeRight, c, hc, hbound⟩

end

end

end Games.FeigeKilian
