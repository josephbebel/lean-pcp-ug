import PCP.BGHSV05.Spec.ECC
import PCP.BGHSV05.Spec.Proposition72
import PCP.BGHSV05.Circuit.LangInhabited
import PCP.BGHSV05.FieldCSP.Assembly
import PCP.BGHSV05.MainConstruct.SymbolRelabel
import PCP.BGHSV05.Spec.RepeatedInput

namespace PCP.BGHSV05

noncomputable section

open Codes.Spielman Codes.Spielman.VariableLength

/-! ## The hat-frame transport

The verifier produced by Section 5 reads the *hat word* of length `4 * t`.  Its first half is the
ECC frame of the message, which the transported verifier computes from the explicit statement
rather than reading, and its second half is the padded repetition of the complete word.  Only the
query map and the local predicate change; the proof length, query count and random carrier are
untouched, which is what keeps the family's parameters `m`-indexed. -/

/-! ### Reading a hat word off the complete word

Every bit of the hat word is either a bit of the complete word (the second half repeats it) or a
constant determined by the message alone (the ECC frame in the first half, and the `false` padding
after the last full repetition).  `hatRoute` names that case split, and `hatRoute_answer` is its
correctness. -/

/-- A first-half hat position carries the ECC frame, which does not depend on the complete word. -/
theorem bghsv2HatInput_apply_lt (msg : List Bool) (T Kh t : ℕ)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T Kh).length ≤ t)
    (hKh : 0 < Kh) (hKht : Kh ≤ t) (y y' : Fin Kh → Bool) {i : Fin (4 * t)}
    (hi : i.val < 2 * t) :
    bghsv2HatInput msg T Kh t hL hKh hKht y i =
      bghsv2HatInput msg T Kh t hL hKh hKht y' i := by
  have hidx : (⟨i.val, by omega⟩ : Fin (2 * t + 2 * t)) =
      Fin.castAdd (2 * t) (⟨i.val, hi⟩ : Fin (2 * t)) := by
    apply Fin.ext; rfl
  show Fin.append _ (bghsv2RepeatedInput t Kh hKh hKht y) ⟨i.val, by omega⟩ =
    Fin.append _ (bghsv2RepeatedInput t Kh hKh hKht y') ⟨i.val, by omega⟩
  rw [hidx, Fin.append_left, Fin.append_left]

/-- A second-half hat position carries the padded repetition of the complete word. -/
theorem bghsv2HatInput_apply_ge (msg : List Bool) (T Kh t : ℕ)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T Kh).length ≤ t)
    (hKh : 0 < Kh) (hKht : Kh ≤ t) (y : Fin Kh → Bool) {i : Fin (4 * t)}
    (hi : 2 * t ≤ i.val) :
    bghsv2HatInput msg T Kh t hL hKh hKht y i =
      bghsv2RepeatedInput t Kh hKh hKht y ⟨i.val - 2 * t, by have := i.isLt; omega⟩ := by
  have hlt := i.isLt
  have hidx : (⟨i.val, by omega⟩ : Fin (2 * t + 2 * t)) =
      Fin.natAdd (2 * t) (⟨i.val - 2 * t, by omega⟩ : Fin (2 * t)) := by
    apply Fin.ext
    simp
    omega
  show Fin.append _ (bghsv2RepeatedInput t Kh hKh hKht y) ⟨i.val, by omega⟩ = _
  rw [hidx, Fin.append_right]

/-- Where the bit at a hat-word position comes from: either a position of the complete word, or a
constant the local predicate recomputes from the message. -/
def hatRoute (msg : List Bool) (T Kh t : ℕ)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T Kh).length ≤ t)
    (hKh : 0 < Kh) (hKht : Kh ≤ t) (i : Fin (4 * t)) : Fin Kh ⊕ Bool :=
  if 2 * t ≤ i.val ∧ i.val - 2 * t < repeatCount t Kh * Kh then
    Sum.inl ⟨(i.val - 2 * t) % Kh, Nat.mod_lt _ hKh⟩
  else
    Sum.inr (bghsv2HatInput msg T Kh t hL hKh hKht (fun _ => false) i)

theorem hatRoute_answer (msg : List Bool) (T Kh t : ℕ)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T Kh).length ≤ t)
    (hKh : 0 < Kh) (hKht : Kh ≤ t) (y : Fin Kh → Bool) (i : Fin (4 * t)) :
    bghsv2HatInput msg T Kh t hL hKh hKht y i =
      Sum.elim y id (hatRoute msg T Kh t hL hKh hKht i) := by
  have hlt := i.isLt
  unfold hatRoute
  by_cases hi : 2 * t ≤ i.val ∧ i.val - 2 * t < repeatCount t Kh * Kh
  · rw [ite_eq_left hi]
    rw [bghsv2HatInput_apply_ge msg T Kh t hL hKh hKht y hi.1,
      bghsv2RepeatedInput_apply hKh hKht, ite_eq_left hi.2]
    rfl
  · rw [ite_eq_right hi]
    show _ = bghsv2HatInput msg T Kh t hL hKh hKht (fun _ => false) i
    by_cases h2 : 2 * t ≤ i.val
    · have hpad : ¬ i.val - 2 * t < repeatCount t Kh * Kh := fun h => hi ⟨h2, h⟩
      rw [bghsv2HatInput_apply_ge msg T Kh t hL hKh hKht y h2,
        bghsv2HatInput_apply_ge msg T Kh t hL hKh hKht (fun _ => false) h2,
        bghsv2RepeatedInput_apply hKh hKht, bghsv2RepeatedInput_apply hKh hKht,
        ite_eq_right hpad, ite_eq_right hpad]
    · exact bghsv2HatInput_apply_lt msg T Kh t hL hKh hKht y (fun _ => false) (by omega)

/-! ### The transported query verifier

The query map sends a hat position in the second half to the complete-word position it repeats and
every other position to a dummy; the local predicate substitutes, for those dummy positions, the
bit it recomputes from `msg` — legitimate because `acceptLocal` already receives the explicit input
and the random string. -/

/-- The routing of a hat *oracle* position: hat-word positions route through `hatRoute`, proof
positions to themselves. -/
def hatFullRoute (msg : List Bool) (T Kh t p : ℕ)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T Kh).length ≤ t)
    (hKh : 0 < Kh) (hKht : Kh ≤ t) (i : Fin (4 * t + p)) : Fin (Kh + p) ⊕ Bool :=
  if hi : i.val < 4 * t then
    Sum.map (Fin.castAdd p) id (hatRoute msg T Kh t hL hKh hKht ⟨i.val, hi⟩)
  else
    Sum.inl (Fin.natAdd Kh ⟨i.val - 4 * t, by have := i.isLt; omega⟩)

theorem hatFullRoute_answer (msg : List Bool) (T Kh t p : ℕ)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T Kh).length ≤ t)
    (hKh : 0 < Kh) (hKht : Kh ≤ t) (y : Fin Kh → Bool) (π : Fin p → Bool)
    (i : Fin (4 * t + p)) :
    Fin.append (bghsv2HatInput msg T Kh t hL hKh hKht y) π i =
      Sum.elim (Fin.append y π) id (hatFullRoute msg T Kh t p hL hKh hKht i) := by
  have hlt := i.isLt
  unfold hatFullRoute
  by_cases hi : i.val < 4 * t
  · rw [dite_eq_left hi]
    have hidx : i = Fin.castAdd p (⟨i.val, hi⟩ : Fin (4 * t)) := by
      apply Fin.ext; rfl
    conv_lhs => rw [hidx]
    rw [Fin.append_left, hatRoute_answer msg T Kh t hL hKh hKht y]
    cases hatRoute msg T Kh t hL hKh hKht ⟨i.val, hi⟩ with
    | inl j => simp [Fin.append_left]
    | inr b => simp
  · rw [dite_eq_right hi]
    have hidx : i = Fin.natAdd (4 * t) (⟨i.val - 4 * t, by omega⟩ : Fin p) := by
      apply Fin.ext
      simp
      omega
    conv_lhs => rw [hidx]
    rw [Fin.append_right]
    exact (Fin.append_right y π _).symm

/-- The hat word of a complete word, in the `Fin 2` alphabet of the PCPP layer. -/
def hatTransportWord (msg : List Bool) (T Kh t : ℕ)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T Kh).length ≤ t)
    (hKh : 0 < Kh) (hKht : Kh ≤ t) (y : Fin Kh → Fin 2) : Fin (4 * t) → Fin 2 :=
  fun i => PCP.BGHSV04.eccBoolToFinTwo
    (bghsv2HatInput msg T Kh t hL hKh hKht (fun j => PCP.BGHSV04.eccFinTwoToBool (y j)) i)

@[simp] theorem hatTransportWord_decode (msg : List Bool) (T Kh t : ℕ)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T Kh).length ≤ t)
    (hKh : 0 < Kh) (hKht : Kh ≤ t) (y : Fin Kh → Fin 2) (i : Fin (4 * t)) :
    PCP.BGHSV04.eccFinTwoToBool (hatTransportWord msg T Kh t hL hKh hKht y i) =
      bghsv2HatInput msg T Kh t hL hKh hKht (fun j => PCP.BGHSV04.eccFinTwoToBool (y j)) i := by
  simp [hatTransportWord]

/-- The transported query map. -/
def hatTransportQuery (msg : List Bool) (T Kh t p : ℕ)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T Kh).length ≤ t)
    (hKh : 0 < Kh) (hKht : Kh ≤ t) (i : Fin (4 * t + p)) : Fin (Kh + p) :=
  match hatFullRoute msg T Kh t p hL hKh hKht i with
  | Sum.inl j => j
  | Sum.inr _ => ⟨0, by omega⟩

/-- The transported local answer: the queried bit at a routed position, the recomputed bit
elsewhere. -/
def hatTransportAnswer (msg : List Bool) (T Kh t p : ℕ)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T Kh).length ≤ t)
    (hKh : 0 < Kh) (hKht : Kh ≤ t) (i : Fin (4 * t + p)) (a : Fin 2) : Fin 2 :=
  match hatFullRoute msg T Kh t p hL hKh hKht i with
  | Sum.inl _ => a
  | Sum.inr b => PCP.BGHSV04.eccBoolToFinTwo b

theorem eccFinTwoToBool_injective : Function.Injective PCP.BGHSV04.eccFinTwoToBool := by
  intro a b h
  have h' := congrArg PCP.BGHSV04.eccBoolToFinTwo h
  simpa using h'

/-- **The reconstruction identity.**  The transported verifier's substituted local view of the
complete-word oracle is exactly the original verifier's local view of the hat oracle. -/
theorem hatTransportAnswer_combineProof (msg : List Bool) (T Kh t p : ℕ)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T Kh).length ≤ t)
    (hKh : 0 < Kh) (hKht : Kh ≤ t) (y : Fin Kh → Fin 2) (π : Fin p → Fin 2)
    (i : Fin (4 * t + p)) :
    hatTransportAnswer msg T Kh t p hL hKh hKht i
        (Fin.append y π (hatTransportQuery msg T Kh t p hL hKh hKht i)) =
      Fin.append (hatTransportWord msg T Kh t hL hKh hKht y) π i := by
  have hbool := hatFullRoute_answer msg T Kh t p hL hKh hKht
    (fun j => PCP.BGHSV04.eccFinTwoToBool (y j)) (fun j => PCP.BGHSV04.eccFinTwoToBool (π j)) i
  have hright : PCP.BGHSV04.eccFinTwoToBool
      (Fin.append (hatTransportWord msg T Kh t hL hKh hKht y) π i) =
      Fin.append (bghsv2HatInput msg T Kh t hL hKh hKht
        (fun j => PCP.BGHSV04.eccFinTwoToBool (y j))) (fun j => PCP.BGHSV04.eccFinTwoToBool (π j)) i := by
    induction i using Fin.addCases with
    | left j => simp
    | right j => simp
  apply eccFinTwoToBool_injective
  rw [hright, hbool]
  unfold hatTransportAnswer hatTransportQuery
  cases hatFullRoute msg T Kh t p hL hKh hKht i with
  | inl j =>
      induction j using Fin.addCases with
      | left k => simp
      | right k => simp
  | inr b => simp

/-- **The hat-frame transport, with its witness.**  A PCPP for the hat language yields a PCPP for
the complete-word language at four times the proximity parameter, with the same proof length,
query count and random carrier.

The witness `V'` is returned together with two facts about it: `V'.toQueryVerifier.query` is
*literally* `hatTransportQuery` applied to `V`'s query, and `V'.toQueryVerifier.acceptLocal` is
*literally* `V`'s predicate composed with `hatTransportAnswer`, so any accepted view of `V`
already agreeing with the substituted constants at forced positions transports unchanged.
`exists_hatWordPCPPVerifier_transport` is the `Nonempty` projection.

The query-map conjunct is what `RobustSoundnessProb` needs, while `LangInhabited`
(`exists_hatWordPCPPVerifier_transport_langInhabited` below) needs only the accept-iff, being a
property of `acceptLocal` alone.  `RobustSoundnessProb` goes through `localDistToAccept`, hence
through `localView`, hence through the *query* map; the accept-iff pins down `V'.acceptLocal` but
says nothing about `V'.query` (an independent field of `PCPPVerifier`), and nothing beyond
`choose_spec` is known of a `Classical.choose` witness. -/
theorem exists_hatWordPCPPVerifier_transport_witness
    {Rand : Type*} [Fintype Rand] {p q t Kh T : ℕ} {δ s : ℝ}
    (M : MachineSpecMachine Bool) (msg : List Bool)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T Kh).length ≤ t)
    (hKh : 0 < Kh) (hKht : Kh ≤ t)
    (hδη : 2 * δ < bghsv2EccPaddedDistanceConstant)
    {Lhat : PCP.BGHSV04.PairLanguage Unit (4 * t) 1} {Lcw : PCP.BGHSV04.PairLanguage Unit Kh 1}
    (hLhat : ∀ w : Fin (4 * t) → Fin 2,
      Lhat () w ↔ bghsv2HatMachine M [] (400 * t) (4 * t) (fun i => PCP.BGHSV04.eccFinTwoToBool (w i)))
    (hLcw : ∀ y : Fin Kh → Fin 2,
      Lcw () y ↔ M msg T Kh (fun i => PCP.BGHSV04.eccFinTwoToBool (y i)))
    (V : PCP.BGHSV04.PCPPVerifier Unit (4 * t) p 1 q Rand Lhat δ s) :
    ∃ V' : PCP.BGHSV04.PCPPVerifier Unit Kh p 1 q Rand Lcw (4 * δ) s,
      (∀ (R : Rand) (i : Fin q),
        V'.toQueryVerifier.query () R i =
          hatTransportQuery msg T Kh t p hL hKh hKht (V.toQueryVerifier.query () R i)) ∧
      ∀ (R : Rand) (answers : Fin q → Fin 2),
        V'.toQueryVerifier.acceptLocal () R answers ↔
          V.toQueryVerifier.acceptLocal () R
            (fun i => hatTransportAnswer msg T Kh t p hL hKh hKht
              (V.toQueryVerifier.query () R i) (answers i)) := by
  classical
  let Vq : PCP.QueryPCPVerifier Unit (Kh + p) 1 q Rand :=
    { query := fun _ R i =>
        hatTransportQuery msg T Kh t p hL hKh hKht (V.toQueryVerifier.query () R i)
      acceptLocal := fun _ R answers =>
        V.toQueryVerifier.acceptLocal () R
          (fun i => hatTransportAnswer msg T Kh t p hL hKh hKht
            (V.toQueryVerifier.query () R i) (answers i))
      validProof := fun _ _ => True }
  have hlocal : ∀ (y : Fin Kh → Fin 2) (π : Fin p → Fin 2) (R : Rand),
      Vq.accepts () (PCP.BGHSV04.combineProof y π) R ↔
        V.toQueryVerifier.accepts ()
          (PCP.BGHSV04.combineProof (hatTransportWord msg T Kh t hL hKh hKht y) π) R := by
    intro y π R
    have hanswers :
        (fun i => hatTransportAnswer msg T Kh t p hL hKh hKht
            (V.toQueryVerifier.query () R i)
            (Fin.append y π
              (hatTransportQuery msg T Kh t p hL hKh hKht
                (V.toQueryVerifier.query () R i)))) =
          (fun i => Fin.append (hatTransportWord msg T Kh t hL hKh hKht y) π
            (V.toQueryVerifier.query () R i)) := by
      funext i
      exact hatTransportAnswer_combineProof msg T Kh t p hL hKh hKht y π
        (V.toQueryVerifier.query () R i)
    show V.toQueryVerifier.acceptLocal () R
        (fun i => hatTransportAnswer msg T Kh t p hL hKh hKht
          (V.toQueryVerifier.query () R i)
          (Fin.append y π
            (hatTransportQuery msg T Kh t p hL hKh hKht
              (V.toQueryVerifier.query () R i)))) ↔
      V.toQueryVerifier.acceptLocal () R
        (fun i => Fin.append (hatTransportWord msg T Kh t hL hKh hKht y) π
          (V.toQueryVerifier.query () R i))
    rw [hanswers]
  refine ⟨{ toQueryVerifier := Vq, completeness := ?_, soundness := ?_ },
    fun _ _ => rfl, fun _ _ => Iff.rfl⟩
  · intro _ y hy
    have hM : M msg T Kh (fun i => PCP.BGHSV04.eccFinTwoToBool (y i)) := (hLcw y).mp hy
    have hhat : Lhat () (hatTransportWord msg T Kh t hL hKh hKht y) := by
      rw [hLhat]
      have hdec :
          (fun i => PCP.BGHSV04.eccFinTwoToBool (hatTransportWord msg T Kh t hL hKh hKht y i)) =
            bghsv2HatInput msg T Kh t hL hKh hKht
              (fun j => PCP.BGHSV04.eccFinTwoToBool (y j)) := by
        funext i
        simp
      rw [hdec]
      exact (bghsv2HatMachine_accepts_iff_base M msg T Kh t hL hKh hKht _).mpr hM
    obtain ⟨π, hπ⟩ := V.completeness () (hatTransportWord msg T Kh t hL hKh hKht y) hhat
    exact ⟨π, fun R => (hlocal y π R).mpr (hπ R)⟩
  · intro _ y hfar π
    have hfarM : MachineVerifierSpecification.IsFarFromMachine M msg T Kh
        (fun i => PCP.BGHSV04.eccFinTwoToBool (y i)) (4 * δ) := by
      intro y'B hy'B
      have hy' : Lcw () (fun i => PCP.BGHSV04.eccBoolToFinTwo (y'B i)) := by
        rw [hLcw]
        simpa using hy'B
      have hd := hfar _ hy'
      rw [eccRelativeDistance_eq y y'B]
      exact hd
    have hstep := bghsv2HatMachine_isFar_of_isFar hL hKh hKht δ hδη
      (fun i => PCP.BGHSV04.eccFinTwoToBool (y i)) hfarM
    have hfarHat :
        PCP.BGHSV04.IsFarFromLanguage Lhat () (hatTransportWord msg T Kh t hL hKh hKht y) δ := by
      intro w' hw'
      have hd := hstep (fun i => PCP.BGHSV04.eccFinTwoToBool (w' i)) ((hLhat w').mp hw')
      have hrw : PCP.RobustLTC.relativeDistance
          (bghsv2HatInput msg T Kh t hL hKh hKht (fun j => PCP.BGHSV04.eccFinTwoToBool (y j)))
          (fun i => PCP.BGHSV04.eccFinTwoToBool (w' i)) =
            PCP.RobustLTC.relativeDistance
              (hatTransportWord msg T Kh t hL hKh hKht y) w' := by
        have hcast := eccRelativeDistance_eq (hatTransportWord msg T Kh t hL hKh hKht y)
          (fun i => PCP.BGHSV04.eccFinTwoToBool (w' i))
        simpa using hcast
      rw [← hrw]
      exact hd
    have hbound := V.soundness () (hatTransportWord msg T Kh t hL hKh hKht y) hfarHat π
    have hprob : Vq.acceptanceProb () (PCP.BGHSV04.combineProof y π) =
        V.toQueryVerifier.acceptanceProb ()
          (PCP.BGHSV04.combineProof (hatTransportWord msg T Kh t hL hKh hKht y) π) := by
      unfold PCP.QueryPCPVerifier.acceptanceProb
      apply congrArg Probability.eventProb
      funext R
      exact propext (hlocal y π R)
    show Vq.acceptanceProb () (PCP.BGHSV04.combineProof y π) ≤ s
    rw [hprob]
    exact hbound

/-- The hat-frame transport, as a bare `Nonempty` statement: the projection of
`exists_hatWordPCPPVerifier_transport_witness`. -/
theorem exists_hatWordPCPPVerifier_transport
    {Rand : Type*} [Fintype Rand] {p q t Kh T : ℕ} {δ s : ℝ}
    (M : MachineSpecMachine Bool) (msg : List Bool)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T Kh).length ≤ t)
    (hKh : 0 < Kh) (hKht : Kh ≤ t)
    (hδη : 2 * δ < bghsv2EccPaddedDistanceConstant)
    {Lhat : PCP.BGHSV04.PairLanguage Unit (4 * t) 1} {Lcw : PCP.BGHSV04.PairLanguage Unit Kh 1}
    (hLhat : ∀ w : Fin (4 * t) → Fin 2,
      Lhat () w ↔ bghsv2HatMachine M [] (400 * t) (4 * t) (fun i => PCP.BGHSV04.eccFinTwoToBool (w i)))
    (hLcw : ∀ y : Fin Kh → Fin 2,
      Lcw () y ↔ M msg T Kh (fun i => PCP.BGHSV04.eccFinTwoToBool (y i)))
    (V : PCP.BGHSV04.PCPPVerifier Unit (4 * t) p 1 q Rand Lhat δ s) :
    Nonempty (PCP.BGHSV04.PCPPVerifier Unit Kh p 1 q Rand Lcw (4 * δ) s) :=
  ⟨(exists_hatWordPCPPVerifier_transport_witness M msg hL hKh hKht hδη hLhat hLcw V).choose⟩

/-- **Coordinatewise (possibly lossy) maps on `Fin 2`-words are non-expansive for Hamming
distance.**  Unlike the repeated-input transport's query remap, the hat-frame transport's answer
map (`hatTransportAnswer`) is *not* injective at every coordinate: on recomputed and padding
positions it discards the oracle answer and substitutes a fixed bit, so the `localDistToAccept`
*equality* of the repeated-input case does not hold here.  What holds is the weaker (but
sufficient) fact that such a map can only *decrease* Hamming distance, since a forced coordinate is
never a source of disagreement between two transported words. -/
theorem hammingDistance_apply_le {Index : Type*} [Fintype Index] [DecidableEq Index]
    (g : Index → Fin 2 → Fin 2) (x y : Index → Fin 2) :
    PCP.RobustLTC.hammingDistance (fun i => g i (x i)) (fun i => g i (y i)) ≤
      PCP.RobustLTC.hammingDistance x y := by
  unfold PCP.RobustLTC.hammingDistance
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  intro heq
  exact hi (by rw [heq])

/-- The relative-distance form of `hammingDistance_apply_le`. -/
theorem relativeDistance_apply_le {Index : Type*} [Fintype Index] [DecidableEq Index]
    (g : Index → Fin 2 → Fin 2) (x y : Index → Fin 2) :
    PCP.RobustLTC.relativeDistance (fun i => g i (x i)) (fun i => g i (y i)) ≤
      PCP.RobustLTC.relativeDistance x y := by
  unfold PCP.RobustLTC.relativeDistance
  gcongr
  exact_mod_cast hammingDistance_apply_le g x y

/-- **`distanceToCode` only shrinks when pushed through a coordinatewise map, provided the pulled
back code is nonempty.**  This is the general fact behind
`exists_hatWordPCPPVerifier_transport_robustSoundnessProb`'s robustness transport: reusing
`exists_relativeDistance_eq_distanceToCode`'s attained minimizer on the pulled-back code and
`distanceToCode_le`/`relativeDistance_apply_le` on its image gives the chain directly.  The
nonemptiness hypothesis is needed: `distanceToCode` of an empty code is `0` by convention, which
would make the inequality false if the *image* code were nonempty but nothing pulled back to it. -/
theorem distanceToCode_apply_le {Index : Type*} [Fintype Index] [DecidableEq Index]
    (g : Index → Fin 2 → Fin 2) (S : Set (Index → Fin 2)) (v : Index → Fin 2)
    (hne : ∃ c : Index → Fin 2, (fun i => g i (c i)) ∈ S) :
    PCP.RobustLTC.distanceToCode S (fun i => g i (v i)) ≤
      PCP.RobustLTC.distanceToCode {c : Index → Fin 2 | (fun i => g i (c i)) ∈ S} v := by
  have hCne : ({c : Index → Fin 2 | (fun i => g i (c i)) ∈ S} : Set (Index → Fin 2)).Nonempty :=
    hne
  obtain ⟨c, hcC, hceq⟩ := exists_relativeDistance_eq_distanceToCode hCne v
  have hcS : (fun i => g i (c i)) ∈ S := hcC
  calc PCP.RobustLTC.distanceToCode S (fun i => g i (v i))
      ≤ PCP.RobustLTC.relativeDistance (fun i => g i (v i)) (fun i => g i (c i)) :=
        PCP.RobustLTC.distanceToCode_le hcS
    _ ≤ PCP.RobustLTC.relativeDistance v c := relativeDistance_apply_le g v c
    _ = PCP.RobustLTC.distanceToCode {c : Index → Fin 2 | (fun i => g i (c i)) ∈ S} v := hceq

/-- **`RobustSoundnessProb` for the witness of `exists_hatWordPCPPVerifier_transport_witness`.**
Only the proximity parameter scales (`δ ↦ 4δ`, already reflected in the witness's type).

The hat-frame transport is *not* the same shape as the repeated-input transport
(`PCP.BGHSV05.repeatedInputPCPPVerifier_of_complete_robustSoundnessProb`,
`PCP.BGHSV05.Theorem26.RepeatedInputSoundness`).  There, `Vq.acceptLocal` is *literally* `V`'s
predicate, giving an exact `localDistToAccept` equality.  Here, `hatTransportAnswer` is folded
*into* `Vq.acceptLocal` itself, and on recomputed positions it discards the raw answer and
substitutes a fixed bit, so `Vw`'s accepting set is a non-bijective pullback of `V`'s.  The right
relation is the *inequality* `distanceToCode_apply_le` supplies: pushing a `Vw`-side local view
through the coordinatewise answer map can only *decrease* distance to `V`'s accepting set, so
`V.localDistToAccept (transported view) ≤ Vw.localDistToAccept (raw view)`, which is the
direction `RobustSoundnessProb` (a *lower* bound on distance) needs.  `distanceToCode_apply_le`
needs the pulled-back code `{answers | Vw.acceptLocal ... answers}` nonempty for every `R`; this
comes from `Lcw` being inhabited (`hLcw0`) via `Vw.completeness`.

`Vw.localDistToAccept` goes through `Vw.localView`, hence through `Vw.query`, about which the
accept-iff alone says nothing; the witness's query-map conjunct `hspec.1` supplies that link, in
`hviewEq` below. -/
theorem exists_hatWordPCPPVerifier_transport_robustSoundnessProb_witness
    {Rand : Type*} [Fintype Rand] {p q t Kh T : ℕ} {δ s : ℝ}
    (M : MachineSpecMachine Bool) (msg : List Bool)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T Kh).length ≤ t)
    (hKh : 0 < Kh) (hKht : Kh ≤ t)
    (hδη : 2 * δ < bghsv2EccPaddedDistanceConstant)
    {Lhat : PCP.BGHSV04.PairLanguage Unit (4 * t) 1} {Lcw : PCP.BGHSV04.PairLanguage Unit Kh 1}
    (hLhat : ∀ w : Fin (4 * t) → Fin 2,
      Lhat () w ↔ bghsv2HatMachine M [] (400 * t) (4 * t) (fun i => PCP.BGHSV04.eccFinTwoToBool (w i)))
    (hLcw : ∀ y : Fin Kh → Fin 2,
      Lcw () y ↔ M msg T Kh (fun i => PCP.BGHSV04.eccFinTwoToBool (y i)))
    (hLcw0 : ∃ y0 : Fin Kh → Fin 2, Lcw () y0)
    (V : PCP.BGHSV04.PCPPVerifier Unit (4 * t) p 1 q Rand Lhat δ s)
    {ρ ε : ℝ} (hrobust : V.RobustSoundnessProb ρ ε) :
    (exists_hatWordPCPPVerifier_transport_witness M msg hL hKh hKht hδη hLhat hLcw
        V).choose.RobustSoundnessProb ρ ε := by
  classical
  have hspec := (exists_hatWordPCPPVerifier_transport_witness M msg hL hKh hKht hδη hLhat
    hLcw V).choose_spec
  set Vw := (exists_hatWordPCPPVerifier_transport_witness M msg hL hKh hKht hδη hLhat hLcw
    V).choose with hVwdef
  intro _ y hfar π
  -- The "far" transport: purely about `RobustLTC.relativeDistance`, independent of `s` and `Vw`.
  have hfarHat : PCP.BGHSV04.IsFarFromLanguage Lhat () (hatTransportWord msg T Kh t hL hKh hKht y) δ := by
    have hfarM : MachineVerifierSpecification.IsFarFromMachine M msg T Kh
        (fun i => PCP.BGHSV04.eccFinTwoToBool (y i)) (4 * δ) := by
      intro y'B hy'B
      have hy' : Lcw () (fun i => PCP.BGHSV04.eccBoolToFinTwo (y'B i)) := by
        rw [hLcw]
        simpa using hy'B
      have hd := hfar _ hy'
      rw [eccRelativeDistance_eq y y'B]
      exact hd
    have hstep := bghsv2HatMachine_isFar_of_isFar hL hKh hKht δ hδη
      (fun i => PCP.BGHSV04.eccFinTwoToBool (y i)) hfarM
    intro w' hw'
    have hd := hstep (fun i => PCP.BGHSV04.eccFinTwoToBool (w' i)) ((hLhat w').mp hw')
    have hrw : PCP.RobustLTC.relativeDistance
        (bghsv2HatInput msg T Kh t hL hKh hKht (fun j => PCP.BGHSV04.eccFinTwoToBool (y j)))
        (fun i => PCP.BGHSV04.eccFinTwoToBool (w' i)) =
          PCP.RobustLTC.relativeDistance
            (hatTransportWord msg T Kh t hL hKh hKht y) w' := by
      have hcast := eccRelativeDistance_eq (hatTransportWord msg T Kh t hL hKh hKht y)
        (fun i => PCP.BGHSV04.eccFinTwoToBool (w' i))
      simpa using hcast
    rw [← hrw]
    exact hd
  have hbound := hrobust () (hatTransportWord msg T Kh t hL hKh hKht y) hfarHat π
  -- The pulled-back accepting set is nonempty at every `R`, from `Lcw`'s inhabitant `y0` via
  -- `Vw.completeness`.
  obtain ⟨y0, hy0⟩ := hLcw0
  obtain ⟨π0, hπ0⟩ := Vw.completeness () y0 hy0
  have hne : ∀ R : Rand, ∃ c : Fin q → Fin 2,
      (fun i => hatTransportAnswer msg T Kh t p hL hKh hKht
        (V.toQueryVerifier.query () R i) (c i)) ∈
        {w' | V.toQueryVerifier.acceptLocal () R w'} := by
    intro R
    exact ⟨Vw.toQueryVerifier.localView () (PCP.BGHSV04.combineProof y0 π0) R,
      (hspec.2 R _).1 (hπ0 R)⟩
  -- The main inequality, per `R`: pushing `Vw`'s raw local view through the answer map can only
  -- shrink distance to `V`'s accepting set.
  have hkey : ∀ R : Rand,
      V.localDistToAccept ()
          (PCP.BGHSV04.combineProof (hatTransportWord msg T Kh t hL hKh hKht y) π) R ≤
        Vw.localDistToAccept () (PCP.BGHSV04.combineProof y π) R := by
    intro R
    have hsetEq : {w : Fin q → Fin 2 | Vw.toQueryVerifier.acceptLocal () R w} =
        {c : Fin q → Fin 2 | (fun i => hatTransportAnswer msg T Kh t p hL hKh hKht
          (V.toQueryVerifier.query () R i) (c i)) ∈
          {w' : Fin q → Fin 2 | V.toQueryVerifier.acceptLocal () R w'}} := by
      ext w
      exact hspec.2 R w
    have hpush := distanceToCode_apply_le
      (fun i (a : Fin 2) => hatTransportAnswer msg T Kh t p hL hKh hKht
        (V.toQueryVerifier.query () R i) a)
      {w' | V.toQueryVerifier.acceptLocal () R w'}
      (Vw.toQueryVerifier.localView () (PCP.BGHSV04.combineProof y π) R) (hne R)
    have hviewEq :
        (fun i => hatTransportAnswer msg T Kh t p hL hKh hKht
            (V.toQueryVerifier.query () R i)
            (Vw.toQueryVerifier.localView () (PCP.BGHSV04.combineProof y π) R i)) =
          V.toQueryVerifier.localView ()
            (PCP.BGHSV04.combineProof (hatTransportWord msg T Kh t hL hKh hKht y) π) R := by
      funext i
      show hatTransportAnswer msg T Kh t p hL hKh hKht
          (V.toQueryVerifier.query () R i)
          (PCP.BGHSV04.combineProof y π (Vw.toQueryVerifier.query () R i)) =
        PCP.BGHSV04.combineProof (hatTransportWord msg T Kh t hL hKh hKht y) π
          (V.toQueryVerifier.query () R i)
      rw [hspec.1 R i]
      exact hatTransportAnswer_combineProof msg T Kh t p hL hKh hKht y π
        (V.toQueryVerifier.query () R i)
    rw [hviewEq] at hpush
    have hVwDist : Vw.localDistToAccept () (PCP.BGHSV04.combineProof y π) R =
        PCP.RobustLTC.distanceToCode
          {c : Fin q → Fin 2 | (fun i => hatTransportAnswer msg T Kh t p hL hKh hKht
            (V.toQueryVerifier.query () R i) (c i)) ∈ {w' | V.toQueryVerifier.acceptLocal () R w'}}
          (Vw.toQueryVerifier.localView () (PCP.BGHSV04.combineProof y π) R) :=
      congrArg (fun S => PCP.RobustLTC.distanceToCode S
        (Vw.toQueryVerifier.localView () (PCP.BGHSV04.combineProof y π) R)) hsetEq
    rw [hVwDist]
    exact hpush
  refine Probability.eventProb_mono ?_ |>.trans hbound
  intro R hR
  exact le_trans (hkey R) hR

/-- `RobustSoundnessProb` for the hat-frame transport, without naming the witness: the projection
of `exists_hatWordPCPPVerifier_transport_robustSoundnessProb_witness`. -/
theorem exists_hatWordPCPPVerifier_transport_robustSoundnessProb
    {Rand : Type*} [Fintype Rand] {p q t Kh T : ℕ} {δ s : ℝ}
    (M : MachineSpecMachine Bool) (msg : List Bool)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T Kh).length ≤ t)
    (hKh : 0 < Kh) (hKht : Kh ≤ t)
    (hδη : 2 * δ < bghsv2EccPaddedDistanceConstant)
    {Lhat : PCP.BGHSV04.PairLanguage Unit (4 * t) 1} {Lcw : PCP.BGHSV04.PairLanguage Unit Kh 1}
    (hLhat : ∀ w : Fin (4 * t) → Fin 2,
      Lhat () w ↔ bghsv2HatMachine M [] (400 * t) (4 * t) (fun i => PCP.BGHSV04.eccFinTwoToBool (w i)))
    (hLcw : ∀ y : Fin Kh → Fin 2,
      Lcw () y ↔ M msg T Kh (fun i => PCP.BGHSV04.eccFinTwoToBool (y i)))
    (hLcw0 : ∃ y0 : Fin Kh → Fin 2, Lcw () y0)
    (V : PCP.BGHSV04.PCPPVerifier Unit (4 * t) p 1 q Rand Lhat δ s)
    {ρ ε : ℝ} (hrobust : V.RobustSoundnessProb ρ ε) :
    ∃ V' : PCP.BGHSV04.PCPPVerifier Unit Kh p 1 q Rand Lcw (4 * δ) s, V'.RobustSoundnessProb ρ ε :=
  ⟨_, exists_hatWordPCPPVerifier_transport_robustSoundnessProb_witness M msg hL hKh hKht hδη
    hLhat hLcw hLcw0 V hrobust⟩

/-! ## The hat-frame transport and `LangInhabitedRel`

The forced hat-word positions, the ones `hatFullRoute` routes to `Sum.inr`, whose value
`hatTransportAnswer` substitutes regardless of the raw answer supplied, are exactly the query
positions where `LangInhabited` needs the extra `PCP.BGHSV05.LangInhabitedRel` invariant to survive
the transport. -/

/-- The forced (`Sum.inr`) hat-word oracle positions, as a `Set` in `LangInhabitedRel`'s domain. -/
def hatForcedSet (msg : List Bool) (T Kh t p : ℕ)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T Kh).length ≤ t)
    (hKh : 0 < Kh) (hKht : Kh ≤ t) : Set (Fin (4 * t + p)) :=
  {i | ∃ b, hatFullRoute msg T Kh t p hL hKh hKht i = Sum.inr b}

/-- The recomputed constant at a forced position (`0` off the forced set, where
`LangInhabitedRel` never reads it). -/
def hatForcedTarget (msg : List Bool) (T Kh t p : ℕ)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T Kh).length ≤ t)
    (hKh : 0 < Kh) (hKht : Kh ≤ t) : Fin (4 * t + p) → Fin 2 :=
  fun i => match hatFullRoute msg T Kh t p hL hKh hKht i with
    | Sum.inl _ => 0
    | Sum.inr b => PCP.BGHSV04.eccBoolToFinTwo b

/-- **The hat-frame's transported query verifier inherits an accepted local view from
`LangInhabitedRel` at the forced set, for *any* random string.**

Stated at the `QueryPCPVerifier` level so that it applies to every `PCPPVerifier` wrapping of the
transport (`exists_hatWordPCPPVerifier_transport`, `..._robustSoundnessProb`): all of them share the
formula `Vq.acceptLocal := fun _ R answers => V.acceptLocal () R
(fun i => hatTransportAnswer ... (V.query () R i) (answers i))`, so this is what
`langInhabited_compositionInnerLang_iff` needs of any of them.

Proof: take the local view `w` that `LangInhabitedRel` supplies.  At a real query position
(`hatFullRoute` gives `Sum.inl _`), `hatTransportAnswer` passes `w i` through unchanged.  At a
forced position (`Sum.inr b`), `hatTransportAnswer` substitutes `eccBoolToFinTwo b`, but
`LangInhabitedRel` at this set already forces `w i = hatForcedTarget … i = eccBoolToFinTwo b`.
Either way `(fun i => hatTransportAnswer … (V.query () R i) (w i)) = w`, so the transported
predicate at this view is *literally* `V.acceptLocal () R w`, which holds. -/
theorem hatTransportQueryVerifier_acceptLocal_of_langInhabitedRel
    {Rand : Type} [Fintype Rand] {p q t Kh T : ℕ} {δ s : ℝ}
    (msg : List Bool)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T Kh).length ≤ t)
    (hKh : 0 < Kh) (hKht : Kh ≤ t)
    {Lhat : PCP.BGHSV04.PairLanguage Unit (4 * t) 1}
    (V : PCP.BGHSV04.PCPPVerifier Unit (4 * t) p 1 q Rand Lhat δ s)
    (hV : PCP.BGHSV05.LangInhabitedRel (answerBits := 1) V (hatForcedSet msg T Kh t p hL hKh hKht)
      (hatForcedTarget msg T Kh t p hL hKh hKht)) (R : Rand) :
    ∃ w : Fin q → Fin 2,
      V.toQueryVerifier.acceptLocal () R
        (fun i => hatTransportAnswer msg T Kh t p hL hKh hKht (V.toQueryVerifier.query () R i)
          (w i)) := by
  obtain ⟨w, hw, hcons⟩ := hV () R
  refine ⟨w, ?_⟩
  have heq : (fun i => hatTransportAnswer msg T Kh t p hL hKh hKht
      (V.toQueryVerifier.query () R i) (w i)) = w := by
    funext i
    unfold hatTransportAnswer hatForcedTarget hatForcedSet at *
    rcases hroute : hatFullRoute msg T Kh t p hL hKh hKht (V.toQueryVerifier.query () R i) with
      j | b
    · simp
    · have : V.toQueryVerifier.query () R i ∈
          {i | ∃ b, hatFullRoute msg T Kh t p hL hKh hKht i = Sum.inr b} := ⟨b, hroute⟩
      have hwi := hcons i this
      simp only [hroute] at hwi
      simp [hwi]
  rw [heq]
  exact hw

/-- **Every forced hat-word position is a first-half hat-word position**: `hatFullRoute`'s `else`
branch (`i.val ≥ 4 * t`) always answers `Sum.inl`, so a `Sum.inr` answer forces `i.val < 4 * t`. -/
theorem hatForcedSet_val_lt (msg : List Bool) (T Kh t p : ℕ)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T Kh).length ≤ t)
    (hKh : 0 < Kh) (hKht : Kh ≤ t)
    (i : Fin (4 * t + p)) (hi : i ∈ hatForcedSet msg T Kh t p hL hKh hKht) :
    i.val < 4 * t := by
  obtain ⟨b, hb⟩ := hi
  unfold hatFullRoute at hb
  by_cases h : i.val < 4 * t
  · exact h
  · rw [dite_eq_right h] at hb
    exact absurd hb (by simp)

/-- **The forced set is exactly the image, under `Fin.castAdd p`, of its own preimage**, i.e. every
forced position comes from a first-half (`Fin (4 * t)`) position.  This is the form in which
`binaryPCPPVerifier_of_mixed_langInhabitedRel`'s `Fin.castAdd _ '' SI` conclusion matches
`hatForcedSet` exactly. -/
theorem hatForcedSet_eq_castAdd_image (msg : List Bool) (T Kh t p : ℕ)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T Kh).length ≤ t)
    (hKh : 0 < Kh) (hKht : Kh ≤ t) :
    hatForcedSet msg T Kh t p hL hKh hKht =
      Fin.castAdd p '' {kk : Fin (4 * t) | Fin.castAdd p kk ∈ hatForcedSet msg T Kh t p hL hKh hKht} := by
  apply Set.Subset.antisymm
  · intro i hi
    have hlt := hatForcedSet_val_lt msg T Kh t p hL hKh hKht i hi
    have heq : Fin.castAdd p (⟨i.val, hlt⟩ : Fin (4 * t)) = i := Fin.ext rfl
    refine ⟨⟨i.val, hlt⟩, ?_, heq⟩
    show Fin.castAdd p (⟨i.val, hlt⟩ : Fin (4 * t)) ∈ hatForcedSet msg T Kh t p hL hKh hKht
    rw [heq]
    exact hi
  · rintro i ⟨kk, hkk, rfl⟩
    exact hkk

/-- **All forced positions are sent to the same dummy slot.**  Every forced position
(`hatForcedSet`) is routed by `hatFullRoute` to `Sum.inr _`, and `hatTransportQuery`'s `Sum.inr`
branch always answers the slot `0`.  So distinct forced positions carrying *different* recomputed
target bits (which occurs: the ECC frame and the tail padding are not constant) collide at one
oracle position of `Vq`'s domain `Fin (Kh + p)`, and no target function there can record both.
This is why `hatTransportQueryVerifier_acceptLocal_of_langInhabitedRel` above concludes a bare
`∃ w, …` rather than a further `LangInhabitedRel`, and why the next transport in the chain
(`PCP.BGHSV05.repeatedInputPCPPVerifier_of_complete_langInhabitedRel`) can only be given the
*empty* target set: the position-aware information is used up by the hat-frame transport. -/
theorem hatTransportQuery_forced_val_eq_zero (msg : List Bool) (T Kh t p : ℕ)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T Kh).length ≤ t)
    (hKh : 0 < Kh) (hKht : Kh ≤ t)
    (i : Fin (4 * t + p)) (hi : i ∈ hatForcedSet msg T Kh t p hL hKh hKht) :
    (hatTransportQuery msg T Kh t p hL hKh hKht i).val = 0 := by
  obtain ⟨b, hb⟩ := hi
  unfold hatTransportQuery
  rw [hb]

/-- **The binary-lift step for the forced hat-word positions**, with `SI` the forced positions and
`targetI` the bits `hatRoute` recomputes (relabelled through the binary lift's `eccBoolToFinTwo`).
Given a target-aware witness at the FieldCSP/mixed level for exactly this `SI`/`targetI`, the binary
lift's companion (`PCP.BGHSV05.binaryPCPPVerifier_of_mixed_langInhabitedRel`) produces
`LangInhabitedRel` at the binary-lifted level in the *literal* `hatForcedSet`/`hatForcedTarget`
shape that `hatTransportQueryVerifier_acceptLocal_of_langInhabitedRel` above needs.  It uses
`hatForcedSet_eq_castAdd_image` to match `binaryPCPPVerifier_of_mixed_langInhabitedRel`'s
`Fin.castAdd _ '' SI` conclusion to `hatForcedSet`, and `eccBoolToFinTwo_finTwoToBool` for the
round trip through `Bool`. -/
theorem binaryPCPPVerifier_of_mixed_langInhabitedRel_hatForced
    {X : Type} {t proofLen a queryCount : ℕ} {Rand : Type} [Fintype Rand]
    {L : PCP.BGHSV04.BinaryPairLanguage X (4 * t)} {δ s : ℝ}
    (VFull : PCP.BGHSV04.MixedPCPPVerifier X (4 * t) proofLen a queryCount Rand L δ s) (hA : 0 < a)
    (msg : List Bool) (T Kh : ℕ)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T Kh).length ≤ t)
    (hKh : 0 < Kh) (hKht : Kh ≤ t)
    (h : PCP.BGHSV05.MixedLangInhabitedRel VFull.toQueryVerifier
      {kk : Fin (4 * t) | Fin.castAdd (PCP.BGHSV04.binaryProofLength a proofLen) kk ∈
        hatForcedSet msg T Kh t (PCP.BGHSV04.binaryProofLength a proofLen) hL hKh hKht}
      (fun kk => PCP.BGHSV04.eccFinTwoToBool (hatForcedTarget msg T Kh t
        (PCP.BGHSV04.binaryProofLength a proofLen) hL hKh hKht
        (Fin.castAdd (PCP.BGHSV04.binaryProofLength a proofLen) kk)))) :
    PCP.BGHSV05.LangInhabitedRel (PCP.BGHSV05.binaryPCPPVerifier_of_mixed VFull hA)
      (hatForcedSet msg T Kh t (PCP.BGHSV04.binaryProofLength a proofLen) hL hKh hKht)
      (hatForcedTarget msg T Kh t (PCP.BGHSV04.binaryProofLength a proofLen) hL hKh hKht) := by
  set p := PCP.BGHSV04.binaryProofLength a proofLen with hpdef
  set SI : Set (Fin (4 * t)) := {kk : Fin (4 * t) | Fin.castAdd p kk ∈
      hatForcedSet msg T Kh t p hL hKh hKht} with hSIdef
  set targetI : Fin (4 * t) → Bool :=
      fun kk => PCP.BGHSV04.eccFinTwoToBool (hatForcedTarget msg T Kh t p hL hKh hKht
        (Fin.castAdd p kk)) with htargetIdef
  have htarget : ∀ kk ∈ SI,
      hatForcedTarget msg T Kh t p hL hKh hKht (Fin.castAdd p kk) =
        PCP.BGHSV04.eccBoolToFinTwo (targetI kk) := by
    intro kk _
    rw [htargetIdef]
    simp
  have key := PCP.BGHSV05.binaryPCPPVerifier_of_mixed_langInhabitedRel VFull hA SI targetI
    (hatForcedTarget msg T Kh t p hL hKh hKht) htarget h
  rwa [hatForcedSet_eq_castAdd_image msg T Kh t p hL hKh hKht]

/-- **`LangInhabitedRel` of the binary-lifted verifier at the forced hat-word positions, from a
mixed verifier.**  Takes a `MixedLangInhabitedRel` package with deferred hypotheses (as
`mixedPCPPVerifier_of_children_sharedRandom_langInhabitedRel` returns it, with `K` specialized to
the hat frame's `4 * t'`) and the split extract facts `hsomeTrue`, `hsomeFalse`, `hnone` (the
hypotheses of `fullFieldInputCondition_satisfiable_target`), and discharges the deferred
`hsome`/`hnone`/`hinTarget` at exactly the `SI`/`targetI` that
`binaryPCPPVerifier_of_mixed_langInhabitedRel_hatForced` needs, ending at `LangInhabitedRel` of the
binary-lifted verifier in the literal `hatForcedSet`/`hatForcedTarget` shape.  It does not mention
the RS-PCPP child or random-carrier data (`VA, VB, randA, …`): a caller supplies only the
`MixedPCPPVerifier` package, `P`, `hK`, `hKpos` and `inputPoint`, so the lemma applies to any source
of that package. -/
theorem exists_binaryPCPPVerifier_langInhabitedRel_hatForced_of_mixed
    {X : Type} {t d : ℕ} (P : UniAlgCSP t d) {t' : ℕ} (hK : 4 * t' ≤ 2 ^ t) (hKpos : 0 < 4 * t')
    {proofLen0 answerBits qCount : ℕ} {Rand : Type} [Fintype Rand]
    (inputPoint : Rand → P.fieldCarrier)
    {L : PCP.BGHSV04.BinaryPairLanguage X (4 * t')} {δ s : ℝ}
    (hMixed : ∃ V : PCP.BGHSV04.MixedPCPPVerifier X (4 * t') proofLen0 answerBits qCount Rand L δ s,
      ∀ (SI : Set (Fin (4 * t'))) (targetI : Fin (4 * t') → Bool),
        (∃ (v : P.𝔽) (b : Bool), P.extract v = some b) →
        (∃ v : P.𝔽, P.extract v = none) →
        (∀ r : Rand, PCP.BGHSV05.FieldCSP.fullFieldInputIndex P hK hKpos (inputPoint r) ∈ SI →
          ∃ val : P.𝔽, PCP.BGHSV05.FieldCSP.fullFieldInputCondition P hK (inputPoint r) val
            (targetI (PCP.BGHSV05.FieldCSP.fullFieldInputIndex P hK hKpos (inputPoint r)))) →
        PCP.BGHSV05.MixedLangInhabitedRel V.toQueryVerifier SI targetI)
    (hsomeTrue : ∃ v : P.𝔽, P.extract v = some true)
    (hsomeFalse : ∃ v : P.𝔽, P.extract v = some false)
    (hnone : ∃ v : P.𝔽, P.extract v = none)
    (hApos : 0 < answerBits)
    (msg : List Bool) (T Kh : ℕ)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T Kh).length ≤ t')
    (hKh : 0 < Kh) (hKht : Kh ≤ t') :
    ∃ V : PCP.BGHSV04.MixedPCPPVerifier X (4 * t') proofLen0 answerBits qCount Rand L δ s,
      PCP.BGHSV05.LangInhabitedRel (PCP.BGHSV05.binaryPCPPVerifier_of_mixed V hApos)
        (hatForcedSet msg T Kh t' (PCP.BGHSV04.binaryProofLength answerBits proofLen0) hL hKh hKht)
        (hatForcedTarget msg T Kh t' (PCP.BGHSV04.binaryProofLength answerBits proofLen0) hL hKh hKht) := by
  classical
  obtain ⟨V, hV⟩ := hMixed
  refine ⟨V, ?_⟩
  apply binaryPCPPVerifier_of_mixed_langInhabitedRel_hatForced V hApos msg T Kh hL hKh hKht
  apply hV
  · obtain ⟨v, hv⟩ := hsomeTrue
    exact ⟨v, true, hv⟩
  · exact hnone
  · intro r _
    exact PCP.BGHSV05.FieldCSP.fullFieldInputCondition_satisfiable_target P hK hKpos hsomeTrue hsomeFalse hnone
      (fun kk => PCP.BGHSV04.eccFinTwoToBool (hatForcedTarget msg T Kh t'
        (PCP.BGHSV04.binaryProofLength answerBits proofLen0) hL hKh hKht
        (Fin.castAdd (PCP.BGHSV04.binaryProofLength answerBits proofLen0) kk)))
      (inputPoint r)

/-- **The accepted local view of the hat-frame transport, from a mixed verifier, after
`hitterRepeat` amplification.**  `hitterRepeat_langInhabitedRel` carries the previous lemma's
`LangInhabitedRel` through amplification unchanged (same `S` and `target`; `hitterRepeat` changes
only the query count and the random carrier), and
`hatTransportQueryVerifier_acceptLocal_of_langInhabitedRel` turns it into an accepted local view of
the hat-frame transport at every random string of the *amplified* carrier `Sample`.  This is the
hypothesis `hraw` of `exists_hatWordPCPPVerifier_transport_langInhabited_witness`. -/
theorem exists_hatTransportAccept_of_mixed
    {t d : ℕ} (P : UniAlgCSP t d) {t' : ℕ} (hK : 4 * t' ≤ 2 ^ t) (hKpos : 0 < 4 * t')
    {proofLen0 answerBits qCount : ℕ} {Rand : Type} [Fintype Rand]
    (inputPoint : Rand → P.fieldCarrier)
    {L : PCP.BGHSV04.BinaryPairLanguage Unit (4 * t')} {δ s : ℝ}
    (hMixed : ∃ V : PCP.BGHSV04.MixedPCPPVerifier Unit (4 * t') proofLen0 answerBits qCount Rand L δ s,
      ∀ (SI : Set (Fin (4 * t'))) (targetI : Fin (4 * t') → Bool),
        (∃ (v : P.𝔽) (b : Bool), P.extract v = some b) →
        (∃ v : P.𝔽, P.extract v = none) →
        (∀ r : Rand, PCP.BGHSV05.FieldCSP.fullFieldInputIndex P hK hKpos (inputPoint r) ∈ SI →
          ∃ val : P.𝔽, PCP.BGHSV05.FieldCSP.fullFieldInputCondition P hK (inputPoint r) val
            (targetI (PCP.BGHSV05.FieldCSP.fullFieldInputIndex P hK hKpos (inputPoint r)))) →
        PCP.BGHSV05.MixedLangInhabitedRel V.toQueryVerifier SI targetI)
    (hsomeTrue : ∃ v : P.𝔽, P.extract v = some true)
    (hsomeFalse : ∃ v : P.𝔽, P.extract v = some false)
    (hnone : ∃ v : P.𝔽, P.extract v = none)
    (hApos : 0 < answerBits)
    (msg : List Bool) (T Kh : ℕ)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T Kh).length ≤ t')
    (hKh : 0 < Kh) (hKht : Kh ≤ t')
    {Sample : Type} [Fintype Sample] {kAmp : ℕ} {εAmp : ℝ}
    (H : PCP.HitterSampler Rand Sample kAmp s εAmp) :
    ∃ V : PCP.BGHSV04.MixedPCPPVerifier Unit (4 * t') proofLen0 answerBits qCount Rand L δ s,
      ∀ R : Sample,
      ∃ w : Fin (kAmp * PCP.BGHSV04.binaryQueryCount answerBits qCount) → Fin 2,
      let Vamp := PCP.BGHSV04.PCPPVerifier.hitterRepeat
        (PCP.BGHSV05.binaryPCPPVerifier_of_mixed V hApos) H
      Vamp.toQueryVerifier.acceptLocal () R
        (fun i => hatTransportAnswer msg T Kh t'
          (PCP.BGHSV04.binaryProofLength answerBits proofLen0) hL hKh hKht
          (Vamp.toQueryVerifier.query () R i)
          (w i)) := by
  obtain ⟨V, hV⟩ := exists_binaryPCPPVerifier_langInhabitedRel_hatForced_of_mixed P hK hKpos
    inputPoint hMixed hsomeTrue hsomeFalse hnone hApos msg T Kh hL hKh hKht
  refine ⟨V, fun R => ?_⟩
  exact hatTransportQueryVerifier_acceptLocal_of_langInhabitedRel msg hL hKh hKht
    (PCP.BGHSV04.PCPPVerifier.hitterRepeat (PCP.BGHSV05.binaryPCPPVerifier_of_mixed V hApos) H)
    (PCP.BGHSV05.hitterRepeat_langInhabitedRel (PCP.BGHSV05.binaryPCPPVerifier_of_mixed V hApos) H
      _ _ hV) R

/-- **`LangInhabited` for the witness of `exists_hatWordPCPPVerifier_transport_witness`**, from an
accepted local view of the transported predicate at every random string (`hraw`).  The witness is
the same term `exists_hatWordPCPPVerifier_transport_robustSoundnessProb_witness` treats, so a
caller gets `RobustSoundnessProb` and `LangInhabited` of the *same* verifier (as the merged
composition in `PCP.BGHSV05.Theorem26.ProximityComposition` uses).

The hypothesis `hraw` is the conclusion of
`hatTransportQueryVerifier_acceptLocal_of_langInhabitedRel`,
supplied at the concrete amplified FieldCSP verifier by `exists_hatTransportAccept_of_mixed`. -/
theorem exists_hatWordPCPPVerifier_transport_langInhabited_witness
    {Rand : Type} [Fintype Rand] {p q t Kh T : ℕ} {δ s : ℝ}
    (M : MachineSpecMachine Bool) (msg : List Bool)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T Kh).length ≤ t)
    (hKh : 0 < Kh) (hKht : Kh ≤ t)
    (hδη : 2 * δ < bghsv2EccPaddedDistanceConstant)
    {Lhat : PCP.BGHSV04.PairLanguage Unit (4 * t) 1} {Lcw : PCP.BGHSV04.PairLanguage Unit Kh 1}
    (hLhat : ∀ w : Fin (4 * t) → Fin 2,
      Lhat () w ↔ bghsv2HatMachine M [] (400 * t) (4 * t) (fun i => PCP.BGHSV04.eccFinTwoToBool (w i)))
    (hLcw : ∀ y : Fin Kh → Fin 2,
      Lcw () y ↔ M msg T Kh (fun i => PCP.BGHSV04.eccFinTwoToBool (y i)))
    (V : PCP.BGHSV04.PCPPVerifier Unit (4 * t) p 1 q Rand Lhat δ s)
    (hraw : ∀ R : Rand, ∃ w : Fin q → Fin 2,
      V.toQueryVerifier.acceptLocal () R
        (fun i => hatTransportAnswer msg T Kh t p hL hKh hKht
          (V.toQueryVerifier.query () R i) (w i))) :
    LangInhabited (PCP.BGHSV04.compositionInnerLang
      (exists_hatWordPCPPVerifier_transport_witness M msg hL hKh hKht hδη hLhat hLcw
        V).choose) := by
  have hspec := (exists_hatWordPCPPVerifier_transport_witness M msg hL hKh hKht hδη hLhat
    hLcw V).choose_spec
  rw [langInhabited_compositionInnerLang_iff]
  intro _x R
  obtain ⟨w, hw⟩ := hraw R
  exact ⟨w, (hspec.2 R w).2 hw⟩

/-- `LangInhabited` for the hat-frame transport, without naming the witness: the projection of
`exists_hatWordPCPPVerifier_transport_langInhabited_witness`. -/
theorem exists_hatWordPCPPVerifier_transport_langInhabited
    {Rand : Type} [Fintype Rand] {p q t Kh T : ℕ} {δ s : ℝ}
    (M : MachineSpecMachine Bool) (msg : List Bool)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T Kh).length ≤ t)
    (hKh : 0 < Kh) (hKht : Kh ≤ t)
    (hδη : 2 * δ < bghsv2EccPaddedDistanceConstant)
    {Lhat : PCP.BGHSV04.PairLanguage Unit (4 * t) 1} {Lcw : PCP.BGHSV04.PairLanguage Unit Kh 1}
    (hLhat : ∀ w : Fin (4 * t) → Fin 2,
      Lhat () w ↔ bghsv2HatMachine M [] (400 * t) (4 * t) (fun i => PCP.BGHSV04.eccFinTwoToBool (w i)))
    (hLcw : ∀ y : Fin Kh → Fin 2,
      Lcw () y ↔ M msg T Kh (fun i => PCP.BGHSV04.eccFinTwoToBool (y i)))
    (V : PCP.BGHSV04.PCPPVerifier Unit (4 * t) p 1 q Rand Lhat δ s)
    (hraw : ∀ R : Rand, ∃ w : Fin q → Fin 2,
      V.toQueryVerifier.acceptLocal () R
        (fun i => hatTransportAnswer msg T Kh t p hL hKh hKht
          (V.toQueryVerifier.query () R i) (w i))) :
    ∃ V' : PCP.BGHSV04.PCPPVerifier Unit Kh p 1 q Rand Lcw (4 * δ) s,
      LangInhabited (PCP.BGHSV04.compositionInnerLang V') :=
  ⟨_, exists_hatWordPCPPVerifier_transport_langInhabited_witness M msg hL hKh hKht hδη
    hLhat hLcw V hraw⟩

/-- **Repeated-input transport of `LangInhabited`, at the empty target set.**  Once `LangInhabited`
holds for the hat frame's output `V` (`exists_hatWordPCPPVerifier_transport_langInhabited`), the
collapse in `hatTransportQuery_forced_val_eq_zero` means no nontrivial target set survives past the
hat-frame stage, so the target set here is the *empty* one, at which
`PCP.BGHSV05.repeatedInputPCPPVerifier_of_complete_langInhabitedRel` reduces to a bare
`LangInhabited` transport (`langInhabitedRel_empty_iff`).  The result is at the explicit-input width
`K` of `repeatedInputPCPPVerifier_of_complete`, the small caller-chosen width, not FieldCSP's
`4 * t`. -/
theorem exists_repeatedInputPCPPVerifier_langInhabited_of_hatWordTransport
    {Rand : Type} [Fintype Rand] {p q : ℕ} {δ s : ℝ}
    (M₀ : NondeterministicMachine Bool) (x : List Bool)
    (T K t : ℕ) (ht : 0 < t) (hK : 0 < K) (hTle : T ≤ t * K)
    {Lsource : PCP.BGHSV04.PairLanguage Unit K 1}
    {Lcomplete : PCP.BGHSV04.PairLanguage Unit (t * K + T) 1}
    (hSource : ∀ y : Fin K → Fin 2,
      Lsource () y ↔ ∃ z : Fin T → Bool,
        M₀ x T K (fun i => PCP.BGHSV04.eccFinTwoToBool (y i)) z)
    (hComplete : ∀ w : Fin (t * K + T) → Fin 2,
      Lcomplete () w ↔ repeatedInputAccepts M₀ x T K t ht
        (fun i => PCP.BGHSV04.eccFinTwoToBool (w i)))
    (V : PCP.BGHSV04.PCPPVerifier Unit (t * K + T) p 1 q Rand Lcomplete δ s)
    (hV : LangInhabited (PCP.BGHSV04.compositionInnerLang V)) :
    ∃ V' : PCP.BGHSV04.PCPPVerifier Unit K (T + p) 1 q Rand Lsource (2 * δ) s,
      LangInhabited (PCP.BGHSV04.compositionInnerLang V') := by
  classical
  refine ⟨repeatedInputPCPPVerifier_of_complete M₀ x T K t ht hK hTle hSource hComplete V, ?_⟩
  have hempty : (repeatedInputTransportFullMap (t := t) (K := K) (T := T) (p := p)) ⁻¹'
      (∅ : Set (Fin (K + (T + p)))) = ∅ := by
    ext i
    simp
  have h := repeatedInputPCPPVerifier_of_complete_langInhabitedRel M₀ x T K t ht hK hTle hSource
    hComplete V (∅ : Set (Fin (K + (T + p)))) (fun _ => 0)
    (by rw [hempty]; exact (langInhabitedRel_empty_iff V (fun _ => 0)).2 hV)
  exact (langInhabitedRel_empty_iff _ _).1 h

end

end PCP.BGHSV05
