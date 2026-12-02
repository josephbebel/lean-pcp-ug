import PCP.BGHSV05.Circuit.Presentation
import PCP.BGHSV05.Spec.Proposition72
import PCP.BGHSV04.Transform.ProofRepetition

/-!
# A witness-carrying strengthening of `LangInhabited`

`PCP.BGHSV05.LangInhabited L := ∀ x, ∃ y, L x y` is a bare existential: unfolded at a verifier's
own decision language (`langInhabited_compositionInnerLang_iff : LangInhabited
(compositionInnerLang V) ↔ ∀ x R, ∃ w, V.acceptLocal x R w`), it does not say *which* accepted
local view `w` exists. This file defines a stronger predicate `LangInhabitedRel V S target`: at
every explicit input and random string there is an accepted local view that agrees with `target`
at every query landing in the set `S` of oracle positions. At `S = ∅` it is exactly
`LangInhabited` (`langInhabitedRel_empty_iff`).

The stronger form is what the hat-frame transport `exists_hatWordPCPPVerifier_transport`, used in
the proof of Theorem 2.6 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Short PCPs
Verifiable in Polylogarithmic Time*, needs of its input verifier: an accepted local view that
already carries, at every query landing on a forced hat-word coordinate, the constant the
transport substitutes there. The file proves that `LangInhabitedRel` is preserved by
`hitterRepeat`, by proof-side repetition, by any transformation that only remaps query positions,
by the repeated-input transport, and by the binary lift (via the mixed-verifier analogue
`MixedLangInhabitedRel`).

The predicate does not ask for a globally consistent oracle `(y, π)` whose local views are
accepted. The base witness of
`PCP.BGHSV05.FieldCSP.fieldCSPAcceptLocal_queryCompatible_nonempty` lives at a *rejecting*
explicit input, where no such oracle need exist (`queryCompatible` constrains the shape of the
answers only, not consistency across indices). `LangInhabitedRel` only constrains the local view at
queries landing in `S` and is free elsewhere. With `S` the whole oracle it would fail for that
witness; the hat-frame transport uses for `S` only the forced ECC-frame and padding positions.
-/

namespace PCP.BGHSV05
section

open PCP.BGHSV04

noncomputable section

variable {X : Type} {K proofLen answerBits queryCount : ℕ} {Rand : Type} [Fintype Rand]
  {L : PCP.BGHSV04.PairLanguage X K answerBits} {δ s : ℝ}

/-- At every explicit input `x` and random string `R` there is a local view accepted by `V` that
agrees with `target` at every query position lying in `S`. -/
def LangInhabitedRel (V : PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (S : Set (Fin (K + proofLen))) (target : Fin (K + proofLen) → Fin (2 ^ answerBits)) : Prop :=
  ∀ (x : X) (R : Rand), ∃ w : Fin queryCount → Fin (2 ^ answerBits),
    V.toQueryVerifier.acceptLocal x R w ∧
      ∀ i, V.toQueryVerifier.query x R i ∈ S → w i = target (V.toQueryVerifier.query x R i)

/-- At `S = ∅` the extra clause is vacuous, so `LangInhabitedRel V ∅ target` is equivalent to
`LangInhabited` of the verifier's decision language. -/
theorem langInhabitedRel_empty_iff
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (target : Fin (K + proofLen) → Fin (2 ^ answerBits)) :
    LangInhabitedRel V ∅ target ↔ LangInhabited (PCP.BGHSV04.compositionInnerLang V) := by
  rw [langInhabited_compositionInnerLang_iff]
  constructor
  · intro h x R
    obtain ⟨w, hw, -⟩ := h x R
    exact ⟨w, hw⟩
  · intro h x R
    obtain ⟨w, hw⟩ := h x R
    exact ⟨w, hw, fun i hi => absurd hi (Set.notMem_empty _)⟩

/-- Monotonicity in `S`: a smaller target set is a weaker constraint. -/
theorem langInhabitedRel_mono
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    {S S' : Set (Fin (K + proofLen))} (hS : S' ⊆ S)
    (target : Fin (K + proofLen) → Fin (2 ^ answerBits)) (h : LangInhabitedRel V S target) :
    LangInhabitedRel V S' target := by
  intro x R
  obtain ⟨w, hw, hcons⟩ := h x R
  exact ⟨w, hw, fun i hi => hcons i (hS hi)⟩

/-- `LangInhabitedRel` implies `LangInhabited` of the verifier's decision language. -/
theorem langInhabited_of_langInhabitedRel
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (S : Set (Fin (K + proofLen))) (target : Fin (K + proofLen) → Fin (2 ^ answerBits))
    (h : LangInhabitedRel V S target) :
    LangInhabited (PCP.BGHSV04.compositionInnerLang V) :=
  (langInhabitedRel_empty_iff V target).1 (langInhabitedRel_mono V (Set.empty_subset S) target h)

/-! ## Transport through `hitterRepeat`

`PCP.BGHSV04.PCPPVerifier.hitterRepeat` leaves the oracle domain `Fin (K + proofLen)` and the
language `L` unchanged; only the random carrier and the query count grow, by sampling `t` base
random strings and reading `V`'s own query map at each. So a witness respecting `S` and `target`
for each base random string repeats block by block into one for the amplified verifier, as
`PCP.BGHSV05.hitterRepeat_langInhabited` does for a bare accepted view. -/
theorem hitterRepeat_langInhabitedRel
    {Sample : Type} [Fintype Sample] {ε : ℝ} {t : ℕ}
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (H : PCP.HitterSampler Rand Sample t s ε)
    (S : Set (Fin (K + proofLen))) (target : Fin (K + proofLen) → Fin (2 ^ answerBits))
    (h : LangInhabitedRel V S target) :
    LangInhabitedRel (PCP.BGHSV04.PCPPVerifier.hitterRepeat V H) S target := by
  intro x ω
  choose w hw hcons using h x
  refine ⟨fun i => w (H.queries ω (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2, ?_, ?_⟩
  · show ∀ j : Fin t, V.toQueryVerifier.acceptLocal x (H.queries ω j)
        (fun k => w (H.queries ω (finProdFinEquiv.symm (finProdFinEquiv (j, k))).1)
          (finProdFinEquiv.symm (finProdFinEquiv (j, k))).2)
    intro j
    have hblock : (fun k : Fin queryCount =>
        w (H.queries ω (finProdFinEquiv.symm (finProdFinEquiv (j, k))).1)
          (finProdFinEquiv.symm (finProdFinEquiv (j, k))).2) = w (H.queries ω j) := by
      funext k
      rw [finProdFinEquiv.symm_apply_apply]
    rw [hblock]
    exact hw (H.queries ω j)
  · intro i hi
    exact hcons (H.queries ω (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2 hi

/-! ## Transport through proof-side repetition

`PCP.BGHSV04.ProofRepetition.repPCPPVerifier` replaces every *proof* position by a block of `k`
copies and leaves *input* positions untouched, independently of the copy: `repOracle_left` gives
`repOracle K proofLen b (Fin.castAdd proofLen i) = Fin.castAdd (k*proofLen) i` for every copy `b`.
So `LangInhabitedRel` with a target set consisting of input positions transports unchanged, up to
re-embedding via `Fin.castAdd`. Input positions suffice for the hat-frame transport: its forced
positions are part of the explicit input, never of the proof. -/
theorem repPCPPVerifier_langInhabitedRel
    {k : ℕ} (V : PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (hq : 0 < queryCount) (hpl : 0 < proofLen) (hk : 0 < k)
    (SI : Set (Fin K)) (targetI : Fin K → Fin (2 ^ answerBits))
    (targetV : Fin (K + proofLen) → Fin (2 ^ answerBits))
    (htargetV : ∀ kk ∈ SI, targetV (Fin.castAdd proofLen kk) = targetI kk)
    (targetRep : Fin (K + k * proofLen) → Fin (2 ^ answerBits))
    (htargetRep : ∀ kk ∈ SI, targetRep (Fin.castAdd (k * proofLen) kk) = targetI kk)
    (h : LangInhabitedRel V (Fin.castAdd proofLen '' SI) targetV) :
    LangInhabitedRel (PCP.BGHSV04.ProofRepetition.repPCPPVerifier V hq hpl hk)
      (Fin.castAdd (k * proofLen) '' SI) targetRep := by
  intro x R
  obtain ⟨a, ha, hcons⟩ := h x R
  refine ⟨fun i => a (PCP.BGHSV04.ProofRepetition.viewBlock hq k i), ⟨a, ha, fun _ => rfl⟩, ?_⟩
  rintro i ⟨kk, hkkS, hkkeq⟩
  set j := PCP.BGHSV04.ProofRepetition.viewBlock hq k i with hjdef
  set b := PCP.BGHSV04.ProofRepetition.viewCopy hq i with hbdef
  have hkkeq2 : Fin.castAdd (k * proofLen) kk =
      PCP.BGHSV04.ProofRepetition.repOracle K proofLen b (V.toQueryVerifier.query x R j) := hkkeq
  show a j = targetRep (PCP.BGHSV04.ProofRepetition.repOracle K proofLen b
    (V.toQueryVerifier.query x R j))
  set v := V.toQueryVerifier.query x R j with hvdef
  clear_value v
  induction v using Fin.addCases with
  | left kk' =>
      rw [PCP.BGHSV04.ProofRepetition.repOracle_left] at hkkeq2
      have hkkeq' : kk' = kk := by
        have hval := congrArg Fin.val hkkeq2
        simp only [Fin.val_castAdd] at hval
        exact Fin.ext hval.symm
      subst hkkeq'
      rw [PCP.BGHSV04.ProofRepetition.repOracle_left, htargetRep kk' hkkS, ← htargetV kk' hkkS, hvdef]
      exact hcons j ⟨kk', hkkS, hvdef⟩
  | right t =>
      exfalso
      rw [PCP.BGHSV04.ProofRepetition.repOracle_right] at hkkeq2
      have := congrArg Fin.val hkkeq2
      simp [Fin.natAdd, Fin.castAdd] at this
      omega

/-! ## Pullback along a remapping of query positions

When a new verifier has the same `acceptLocal` as the old one and remaps query positions by a
fixed function of the position (not of the answer), `LangInhabitedRel` pulls back along that
function. No injectivity of the map is needed. -/
theorem langInhabitedRel_of_query_pullback
    {K' proofLen' : ℕ} {L' : PCP.BGHSV04.PairLanguage X K' answerBits} {δ' s' : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (Vq : PCP.BGHSV04.PCPPVerifier X K' proofLen' answerBits queryCount Rand L' δ' s')
    (hacc : ∀ (x : X) (R : Rand) (w : Fin queryCount → Fin (2 ^ answerBits)),
      Vq.toQueryVerifier.acceptLocal x R w ↔ V.toQueryVerifier.acceptLocal x R w)
    (map : Fin (K + proofLen) → Fin (K' + proofLen'))
    (hquery : ∀ (x : X) (R : Rand) (i : Fin queryCount),
      Vq.toQueryVerifier.query x R i = map (V.toQueryVerifier.query x R i))
    (S : Set (Fin (K' + proofLen'))) (target : Fin (K' + proofLen') → Fin (2 ^ answerBits))
    (h : LangInhabitedRel V (map ⁻¹' S) (target ∘ map)) :
    LangInhabitedRel Vq S target := by
  intro x R
  obtain ⟨w, hw, hcons⟩ := h x R
  refine ⟨w, (hacc x R w).2 hw, fun i hi => ?_⟩
  rw [hquery x R i] at hi ⊢
  exact hcons i hi

/-! ## Transport through the repeated-input transport

`repeatedInputPCPPVerifier_of_complete` keeps `acceptLocal` unchanged (with the same local-view
type `Fin q → Fin 2`) and remaps query positions through the fixed map
`repeatedInputTransportFullMap`, so `langInhabitedRel_of_query_pullback` applies. The same
pullback gives `repeatedInputPCPPVerifier_of_complete_langInhabited` for bare `LangInhabited`. -/
theorem repeatedInputPCPPVerifier_of_complete_langInhabitedRel
    {Rand : Type} [Fintype Rand] {p q : ℕ} {δ s : ℝ}
    (M₀ : NondeterministicMachine Bool) (x : List Bool)
    (T K t : ℕ) (ht : 0 < t) (hK : 0 < K) (hTle : T ≤ t * K)
    {Lsource : PCP.BGHSV04.PairLanguage Unit K 1}
    {Lcomplete : PCP.BGHSV04.PairLanguage Unit (t * K + T) 1}
    (hSource : ∀ y : Fin K → Fin 2,
      Lsource () y ↔ ∃ z : Fin T → Bool,
        M₀ x T K (fun i => eccFinTwoToBool (y i)) z)
    (hComplete : ∀ w : Fin (t * K + T) → Fin 2,
      Lcomplete () w ↔ repeatedInputAccepts M₀ x T K t ht
        (fun i => eccFinTwoToBool (w i)))
    (V : PCP.BGHSV04.PCPPVerifier Unit (t * K + T) p 1 q Rand Lcomplete δ s)
    (S : Set (Fin (K + (T + p)))) (target : Fin (K + (T + p)) → Fin (2 ^ 1))
    (h : LangInhabitedRel V
      ((repeatedInputTransportFullMap (t := t) (K := K) (T := T) (p := p)) ⁻¹' S)
      (target ∘ repeatedInputTransportFullMap)) :
    LangInhabitedRel
      (repeatedInputPCPPVerifier_of_complete M₀ x T K t ht hK hTle hSource hComplete V)
      S target :=
  langInhabitedRel_of_query_pullback V
    (repeatedInputPCPPVerifier_of_complete M₀ x T K t ht hK hTle hSource hComplete V)
    (fun _ _ _ => Iff.rfl) repeatedInputTransportFullMap (fun _ _ _ => rfl) S target h

/-! ## Transport through the binary lift

The binary lift acts on a `MixedQueryPCPVerifier`, whose query map lands in the sum type
`MixedQueryTarget K proofLen := Fin K ⊕ Fin proofLen` rather than in `Fin (K + proofLen)`. The
predicate `MixedLangInhabitedRel` is the analogue of `LangInhabitedRel` at that level, restricted to
explicit-input (`Sum.inl`) query positions. This is the form in which the witness of
`PCP.BGHSV05.FieldCSP.fieldCSPAcceptLocal_queryCompatible_nonempty` can be strengthened (a single
input-probe slot per random string). -/
/-- At every explicit input `x` and random string `R` there is a local view of the mixed verifier
`V` that is accepted and query-compatible and that answers `Sum.inl (targetI kk)` at every query
to an input position `kk ∈ SI`. -/
def MixedLangInhabitedRel {X : Type} {K proofLen a queryCount : ℕ} {Rand : Type} [Fintype Rand]
    (V : PCP.BGHSV04.MixedQueryPCPVerifier X K proofLen a queryCount Rand)
    (SI : Set (Fin K)) (targetI : Fin K → Bool) : Prop :=
  ∀ (x : X) (R : Rand), ∃ w : Fin queryCount → PCP.BGHSV04.MixedQueryAnswer a,
    V.acceptLocal x R w ∧ V.queryCompatible x R w ∧
      ∀ j kk, V.query x R j = Sum.inl kk → kk ∈ SI → w j = Sum.inl (targetI kk)

/-- **The binary lift turns `MixedLangInhabitedRel` into `LangInhabitedRel` at input positions.**

The input case of `binaryQueryPosition` (`Sum.inl k => Fin.castAdd (binaryProofLength a
proofLen) k`) sends every one of the `a + eccBlockLength a` binary sub-queries of a mixed input
query to the same position `k`, so the target set pulls forward along `Fin.castAdd`, as for
proof-side repetition. There the value of `binaryLiftMixedView` is `eccBoolToFinTwo b` for the
mixed view's answer `Sum.inl b` (the ECC block expansion only touches proof queries, `Sum.inr`),
a fixed relabelling `Bool ≃ Fin 2`. -/
theorem binaryPCPPVerifier_of_mixed_langInhabitedRel
    {X : Type} {K proofLen a queryCount : ℕ} {Rand : Type} [Fintype Rand]
    {L : PCP.BGHSV04.BinaryPairLanguage X K} {δ s : ℝ}
    (VFull : PCP.BGHSV04.MixedPCPPVerifier X K proofLen a queryCount Rand L δ s) (hA : 0 < a)
    (SI : Set (Fin K)) (targetI : Fin K → Bool)
    (target : Fin (K + PCP.BGHSV04.binaryProofLength a proofLen) → Fin 2)
    (htarget : ∀ kk ∈ SI,
      target (Fin.castAdd (PCP.BGHSV04.binaryProofLength a proofLen) kk) =
        PCP.BGHSV04.eccBoolToFinTwo (targetI kk))
    (h : MixedLangInhabitedRel VFull.toQueryVerifier SI targetI) :
    LangInhabitedRel (binaryPCPPVerifier_of_mixed VFull hA)
      (Fin.castAdd (PCP.BGHSV04.binaryProofLength a proofLen) '' SI) target := by
  intro x R
  obtain ⟨w, haccept, hcompat, hcons⟩ := h x R
  refine ⟨PCP.BGHSV04.binaryLiftMixedView VFull.toQueryVerifier x R w,
    PCP.BGHSV04.binaryAcceptLocal_liftMixedView VFull.toQueryVerifier hA x R w hcompat haccept, ?_⟩
  rintro p ⟨kk, hkkS, hkkeq⟩
  rcases hjs : finProdFinEquiv.symm p with ⟨j, sVal⟩
  have hp : p = finProdFinEquiv (j, sVal) := finProdFinEquiv.symm_apply_eq.mp hjs
  subst hp
  simp only [binaryPCPPVerifier_of_mixed, PCP.BGHSV04.binaryProofQueryVerifier,
    PCP.BGHSV04.binaryQueryPosition, PCP.BGHSV04.binaryLiftMixedView,
    finProdFinEquiv.symm_apply_apply] at hkkeq ⊢
  rcases hq : VFull.toQueryVerifier.query x R j with kk' | i
  · rw [hq] at hkkeq
    have hkkeq' : kk' = kk := by
      have hval := congrArg Fin.val hkkeq
      simp only [Fin.val_castAdd] at hval
      exact Fin.ext hval.symm
    subst hkkeq'
    have hwj : w j = Sum.inl (targetI kk') := hcons j kk' hq hkkS
    rw [hwj]
    exact (htarget kk' hkkS).symm
  · exfalso
    rw [hq] at hkkeq
    have := congrArg Fin.val hkkeq
    simp [Fin.natAdd, Fin.castAdd] at this
    omega

end

end
end PCP.BGHSV05
