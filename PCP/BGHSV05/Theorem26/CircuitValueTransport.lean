import PCP.BGHSV05.Circuit.Pad
import PCP.BGHSV05.Theorem26.ChainCore

/-!
# Reading a Circuit-Value PCPP back as a PCPP for the presented language

Part of the proof of Theorem 2.6 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Short PCPs
Verifiable in Polylogarithmic Time*. The module `PCP.BGHSV05.Circuit.Presentation` turns a
linearly circuit-presented pair language `L'` on `K` implicit bits into a Circuit Value instance on
`gates` bits, and `isFarFromLanguage_toCircuitValueInput_div` shows the presentation costs only the
constant factor `1/cIn` of proximity. That is only half of what `PCP.BGHSV05.RobustInnerFamily`
needs: the Main Construct applied to the presented instance is a verifier whose *implicit input*
is the `gates`-bit padded word, whereas `RobustInnerFamily` asks for a verifier whose implicit
input is the original `K`-bit word.

This module supplies the other half, at no cost: the `gates - K` padding coordinates are not
constrained by the language, so they can be moved into the **proof**. Formally, for
`gates = K + pad` the combined oracle `Fin ((K + pad) + proofLen)` and the restricted verifier's
combined oracle `Fin (K + (pad + proofLen))` are the same tuple up to `Fin.cast`
(`Fin.append_assoc`), so the local view, the acceptance probability and the local distance to
acceptance are unchanged. In particular the robustness parameter is the same for both verifiers;
unlike the proximity parameter, which loses `1/cIn`, it loses nothing.

## Main results

* `restrictQueryVerifier` and `restrictPCPPVerifier`: the restricted verifier, for an arbitrary
  pair language on the prefix, under the two hypotheses that make it correct (completeness under
  padding and a proximity transfer).
* `restrictPCPPVerifier_robustSoundnessProb`: robustness holds with the same `ρ`.
* `restrict_decisionPresented`: the restricted verifier's decision predicate is the original one
  read at a relabelled explicit input, so a circuit for the one is a circuit for the other.
* `exists_restrict_presentedRobustVerifierSpec`: the two combined at a circuit presentation: a
  robust PCPP for Circuit Value at proximity `δ₂/cIn`, with a decision circuit, becomes a
  `PresentedRobustVerifierSpec` for `L'` at proximity `δ₂` with the *same* robustness, query count
  and randomness space.
* `exists_canonicalPad`: the presentation normalized to exactly `cIn·K` gates, using the dummy-gate
  padding of `PCP.BGHSV05.Circuit.Pad`. Without it the Main Construct would be run at an instance
  size that is only *bounded* by `cIn·K`, and its proof length, query count and randomness space
  would not be functions of `K` alone.
-/

namespace PCP.BGHSV05
section

noncomputable section

/-! ## Splitting a proof for the restricted verifier -/

variable {X X' : Type} {K pad proofLen answerBits queryCount : ℕ}

/-- The `pad` coordinates of a restricted-verifier proof that stand for the padded implicit-input
positions of the original verifier. -/
def proofPad (π : Fin (pad + proofLen) → Fin (2 ^ answerBits)) :
    Fin pad → Fin (2 ^ answerBits) :=
  fun j => π (Fin.castAdd proofLen j)

/-- The remaining coordinates of a restricted-verifier proof: the original verifier's own proof. -/
def proofTail (π : Fin (pad + proofLen) → Fin (2 ^ answerBits)) :
    Fin proofLen → Fin (2 ^ answerBits) :=
  fun j => π (Fin.natAdd pad j)

@[simp] theorem proofPad_append (t : Fin pad → Fin (2 ^ answerBits))
    (π : Fin proofLen → Fin (2 ^ answerBits)) : proofPad (Fin.append t π) = t := by
  funext j; simp [proofPad]

@[simp] theorem proofTail_append (t : Fin pad → Fin (2 ^ answerBits))
    (π : Fin proofLen → Fin (2 ^ answerBits)) : proofTail (Fin.append t π) = π := by
  funext j; simp [proofTail]

@[simp] theorem append_proofPad_proofTail (π : Fin (pad + proofLen) → Fin (2 ^ answerBits)) :
    Fin.append (proofPad π) (proofTail π) = π := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun r => ?_) i <;> simp [proofPad, proofTail]

/-- **The two combined oracles are the same tuple.** Splitting off the padding block of the
restricted verifier's proof and appending it to the implicit input reproduces the original
verifier's combined oracle, up to the associativity recast of the index type. -/
theorem combineProof_append (y : PCP.BGHSV04.ImplicitInput K answerBits)
    (π : Fin (pad + proofLen) → Fin (2 ^ answerBits)) :
    PCP.BGHSV04.combineProof (Fin.append y (proofPad π)) (proofTail π) =
      PCP.BGHSV04.combineProof y π ∘ Fin.cast (Nat.add_assoc K pad proofLen) := by
  unfold PCP.BGHSV04.combineProof
  rw [Fin.append_assoc, append_proofPad_proofTail]

/-! ## The restricted verifier -/

variable {Rand : Type} [Fintype Rand]

/-- The query verifier obtained by declaring the first `K` of the original verifier's `K + pad`
implicit-input coordinates to be the implicit input, and the rest to be part of the proof. The
query map is unchanged; only the index type is recast. -/
def restrictQueryVerifier
    (V : PCP.QueryPCPVerifier X (K + pad + proofLen) answerBits queryCount Rand)
    (f : X' → X) :
    PCP.QueryPCPVerifier X' (K + (pad + proofLen)) answerBits queryCount Rand where
  query := fun x' R i => Fin.cast (Nat.add_assoc K pad proofLen) (V.query (f x') R i)
  acceptLocal := fun x' R w => V.acceptLocal (f x') R w
  validProof := fun _ _ => True

/-- The restricted verifier's local view is the original verifier's local view. -/
theorem restrictQueryVerifier_localView
    (V : PCP.QueryPCPVerifier X (K + pad + proofLen) answerBits queryCount Rand)
    (f : X' → X) (x' : X') (y : PCP.BGHSV04.ImplicitInput K answerBits)
    (π : Fin (pad + proofLen) → Fin (2 ^ answerBits)) (R : Rand) :
    (restrictQueryVerifier V f).localView x' (PCP.BGHSV04.combineProof y π) R =
      V.localView (f x') (PCP.BGHSV04.combineProof (Fin.append y (proofPad π)) (proofTail π)) R := by
  funext i
  simp only [PCP.QueryPCPVerifier.localView, restrictQueryVerifier, combineProof_append,
    Function.comp_apply]

/-- Acceptance is unchanged by the restriction. -/
theorem restrictQueryVerifier_accepts
    (V : PCP.QueryPCPVerifier X (K + pad + proofLen) answerBits queryCount Rand)
    (f : X' → X) (x' : X') (y : PCP.BGHSV04.ImplicitInput K answerBits)
    (π : Fin (pad + proofLen) → Fin (2 ^ answerBits)) (R : Rand) :
    (restrictQueryVerifier V f).accepts x' (PCP.BGHSV04.combineProof y π) R ↔
      V.accepts (f x') (PCP.BGHSV04.combineProof (Fin.append y (proofPad π)) (proofTail π)) R := by
  unfold PCP.QueryPCPVerifier.accepts
  rw [restrictQueryVerifier_localView]
  exact Iff.rfl

/-- Acceptance *probability* is unchanged by the restriction. -/
theorem restrictQueryVerifier_acceptanceProb
    (V : PCP.QueryPCPVerifier X (K + pad + proofLen) answerBits queryCount Rand)
    (f : X' → X) (x' : X') (y : PCP.BGHSV04.ImplicitInput K answerBits)
    (π : Fin (pad + proofLen) → Fin (2 ^ answerBits)) :
    (restrictQueryVerifier V f).acceptanceProb x' (PCP.BGHSV04.combineProof y π) =
      V.acceptanceProb (f x') (PCP.BGHSV04.combineProof (Fin.append y (proofPad π)) (proofTail π)) := by
  unfold PCP.QueryPCPVerifier.acceptanceProb
  exact le_antisymm
    (Probability.eventProb_mono fun R h => (restrictQueryVerifier_accepts V f x' y π R).1 h)
    (Probability.eventProb_mono fun R h => (restrictQueryVerifier_accepts V f x' y π R).2 h)

/-- **The restriction of a PCPP to its implicit-input prefix.**

`hcomp` is the completeness half (a member of `L'` extends to a member of the big language) and
`hfar` is the proximity half (a `δ'`-far prefix stays `δ`-far however the padding is filled in).
For a circuit presentation both are supplied by `circuitPresentation_pad_mem` and
`circuitPresentation_pad_far`; see `exists_restrict_presentedRobustVerifierSpec`. -/
def restrictPCPPVerifier {Lbig : PCP.BGHSV04.PairLanguage X (K + pad) answerBits} {δ s δ' : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X (K + pad) proofLen answerBits queryCount Rand Lbig δ s)
    (f : X' → X) (L' : PCP.BGHSV04.PairLanguage X' K answerBits)
    (hcomp : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K answerBits), L' x' y →
      ∃ t : Fin pad → Fin (2 ^ answerBits), Lbig (f x') (Fin.append y t))
    (hfar : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K answerBits)
      (t : Fin pad → Fin (2 ^ answerBits)), PCP.BGHSV04.IsFarFromLanguage L' x' y δ' →
        PCP.BGHSV04.IsFarFromLanguage Lbig (f x') (Fin.append y t) δ) :
    PCP.BGHSV04.PCPPVerifier X' K (pad + proofLen) answerBits queryCount Rand L' δ' s where
  toQueryVerifier := restrictQueryVerifier V.toQueryVerifier f
  completeness := by
    intro x' y hy
    obtain ⟨t, ht⟩ := hcomp x' y hy
    obtain ⟨π, hπ⟩ := V.completeness (f x') _ ht
    refine ⟨Fin.append t π, fun R => ?_⟩
    refine (restrictQueryVerifier_accepts V.toQueryVerifier f x' y _ R).2 ?_
    simpa using hπ R
  soundness := by
    intro x' y hy π
    rw [restrictQueryVerifier_acceptanceProb]
    exact V.soundness (f x') _ (hfar x' y (proofPad π) hy) _

/-- The restricted verifier's local distance to acceptance is the original one. -/
theorem restrictPCPPVerifier_localDistToAccept
    {Lbig : PCP.BGHSV04.PairLanguage X (K + pad) answerBits} {δ s δ' : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X (K + pad) proofLen answerBits queryCount Rand Lbig δ s)
    (f : X' → X) (L' : PCP.BGHSV04.PairLanguage X' K answerBits)
    (hcomp : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K answerBits), L' x' y →
      ∃ t : Fin pad → Fin (2 ^ answerBits), Lbig (f x') (Fin.append y t))
    (hfar : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K answerBits)
      (t : Fin pad → Fin (2 ^ answerBits)), PCP.BGHSV04.IsFarFromLanguage L' x' y δ' →
        PCP.BGHSV04.IsFarFromLanguage Lbig (f x') (Fin.append y t) δ)
    (x' : X') (y : PCP.BGHSV04.ImplicitInput K answerBits)
    (π : Fin (pad + proofLen) → Fin (2 ^ answerBits)) (R : Rand) :
    (restrictPCPPVerifier V f L' hcomp hfar).localDistToAccept x' (PCP.BGHSV04.combineProof y π) R =
      V.localDistToAccept (f x')
        (PCP.BGHSV04.combineProof (Fin.append y (proofPad π)) (proofTail π)) R := by
  unfold PCP.BGHSV04.PCPPVerifier.localDistToAccept
  rw [show (restrictPCPPVerifier V f L' hcomp hfar).toQueryVerifier =
    restrictQueryVerifier V.toQueryVerifier f from rfl, restrictQueryVerifier_localView]
  rfl

/-- **Robustness transports through the restriction with the same parameter.** The local view is
unchanged, so the local distance to acceptance is unchanged; only the proximity parameter moved. -/
theorem restrictPCPPVerifier_robustSoundnessProb
    {Lbig : PCP.BGHSV04.PairLanguage X (K + pad) answerBits} {δ s δ' ρ s' : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X (K + pad) proofLen answerBits queryCount Rand Lbig δ s)
    (f : X' → X) (L' : PCP.BGHSV04.PairLanguage X' K answerBits)
    (hcomp : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K answerBits), L' x' y →
      ∃ t : Fin pad → Fin (2 ^ answerBits), Lbig (f x') (Fin.append y t))
    (hfar : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K answerBits)
      (t : Fin pad → Fin (2 ^ answerBits)), PCP.BGHSV04.IsFarFromLanguage L' x' y δ' →
        PCP.BGHSV04.IsFarFromLanguage Lbig (f x') (Fin.append y t) δ)
    (hV : V.RobustSoundnessProb ρ s') :
    (restrictPCPPVerifier V f L' hcomp hfar).RobustSoundnessProb ρ s' := by
  intro x' y hy π
  have hcongr : ∀ R : Rand,
      (restrictPCPPVerifier V f L' hcomp hfar).localDistToAccept x' (PCP.BGHSV04.combineProof y π) R ≤ ρ →
        V.localDistToAccept (f x')
          (PCP.BGHSV04.combineProof (Fin.append y (proofPad π)) (proofTail π)) R ≤ ρ := by
    intro R hR
    rwa [restrictPCPPVerifier_localDistToAccept] at hR
  exact (Probability.eventProb_mono hcongr).trans (hV (f x') _ (hfar x' y (proofPad π) hy) _)

/-- The restricted verifier's decision predicate is the original verifier's, read at a relabelled
explicit input — so a circuit presentation of the one is a circuit presentation of the other. -/
theorem restrict_decisionPresented {c : ℕ}
    {Lbig : PCP.BGHSV04.PairLanguage X (K + pad) 1} {δ s δ' : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X (K + pad) proofLen 1 queryCount Rand Lbig δ s)
    (f : X' → X) (L' : PCP.BGHSV04.PairLanguage X' K 1)
    (hcomp : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K 1), L' x' y →
      ∃ t : Fin pad → Fin (2 ^ 1), Lbig (f x') (Fin.append y t))
    (hfar : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K 1) (t : Fin pad → Fin (2 ^ 1)),
      PCP.BGHSV04.IsFarFromLanguage L' x' y δ' →
        PCP.BGHSV04.IsFarFromLanguage Lbig (f x') (Fin.append y t) δ)
    (h : DecisionPresented c V) :
    DecisionPresented c (restrictPCPPVerifier V f L' hcomp hfar) :=
  h.comp fun p : X' × Rand => (f p.1, p.2)

/-! ## The specialization to a circuit presentation -/

variable {cIn : ℕ}

/-- Reading a padded word on its first `K` coordinates returns the prefix. -/
theorem append_castLE_self {A : Type*} (y : Fin K → A) (t : Fin pad → A) (i : Fin K) :
    Fin.append y t (Fin.castLE (Nat.le_add_right K pad) i) = y i := by
  have h : Fin.castLE (Nat.le_add_right K pad) i = Fin.castAdd pad i := rfl
  rw [h, Fin.append_left]

/-- Any padding of a member of `L'` is a member of the presented Circuit Value instance. -/
theorem circuitPresentation_pad_mem {L' : PCP.BGHSV04.PairLanguage X' K 1}
    (P : CircuitPresentation X' K (K + pad) L') (x' : X') (y : PCP.BGHSV04.ImplicitInput K 1)
    (t : Fin pad → Fin (2 ^ 1)) (hy : L' x' y) :
    PCP.BGHSV04.circuitValueLanguage (K + pad)
      (P.toCircuitValueInput (Nat.le_add_right K pad) x') (Fin.append y t) := by
  refine (circuitValueLanguage_toCircuitValueInput P (Nat.le_add_right K pad) x'
    (Fin.append y t)).2 ?_
  simpa [append_castLE_self] using hy

/-- Any padding of a `δ₂`-far word is `δ₂/cIn`-far from the presented Circuit Value instance. -/
theorem circuitPresentation_pad_far {L' : PCP.BGHSV04.PairLanguage X' K 1}
    (P : CircuitPresentation X' K (K + pad) L') (hK : 0 < K) (hgc : K + pad ≤ cIn * K)
    (x' : X') (y : PCP.BGHSV04.ImplicitInput K 1) (t : Fin pad → Fin (2 ^ 1)) {δ₂ : ℝ} (hδ₂ : 0 ≤ δ₂)
    (hy : PCP.BGHSV04.IsFarFromLanguage L' x' y δ₂) :
    PCP.BGHSV04.IsFarFromLanguage (PCP.BGHSV04.circuitValueLanguage (K + pad))
      (P.toCircuitValueInput (Nat.le_add_right K pad) x') (Fin.append y t) (δ₂ / cIn) := by
  refine isFarFromLanguage_toCircuitValueInput_div P hK (Nat.le_add_right K pad) hgc x'
    (Fin.append y t) hδ₂ ?_
  simpa [append_castLE_self] using hy

/-- **A robust Circuit-Value PCPP at the presented instance is a robust PCPP for the presented
language**, at proximity `δ₂` instead of `δ₂/cIn`, with the *same* robustness, query count and
randomness space, and with the same decision circuit.

Together with `isFarFromLanguage_toCircuitValueInput_div`, which says a linear presentation costs
only the constant factor `1/cIn` of proximity, this says the resulting Circuit-Value verifier is a
verifier for the original `K`-bit language at no further cost, because the `pad` padding
coordinates are unconstrained by the language and can be moved into the proof. -/
theorem exists_restrict_presentedRobustVerifierSpec {L' : PCP.BGHSV04.PairLanguage X' K 1}
    (P : CircuitPresentation X' K (K + pad) L') (hK : 0 < K) (hgc : K + pad ≤ cIn * K)
    {δ₂ s ρ : ℝ} (hδ₂ : 0 ≤ δ₂)
    (V : PCP.BGHSV04.PCPPVerifier (PCP.BGHSV04.CircuitValueInput (K + pad)) (K + pad) proofLen 1 queryCount
      Rand (PCP.BGHSV04.circuitValueLanguage (K + pad)) (δ₂ / cIn) s)
    (hrob : V.RobustSoundnessProb ρ s) (hdec : DecisionPresented cIn V) :
    Nonempty (PresentedRobustVerifierSpec cIn X' K (pad + proofLen) queryCount Rand L'
      δ₂ s ρ 1 1) := by
  have hcomp : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K 1), L' x' y →
      ∃ t : Fin pad → Fin (2 ^ 1),
        PCP.BGHSV04.circuitValueLanguage (K + pad)
          (P.toCircuitValueInput (Nat.le_add_right K pad) x') (Fin.append y t) :=
    fun x' y hy => ⟨fun _ => 0, circuitPresentation_pad_mem P x' y _ hy⟩
  have hfarH : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K 1) (t : Fin pad → Fin (2 ^ 1)),
      PCP.BGHSV04.IsFarFromLanguage L' x' y δ₂ →
        PCP.BGHSV04.IsFarFromLanguage (PCP.BGHSV04.circuitValueLanguage (K + pad))
          (P.toCircuitValueInput (Nat.le_add_right K pad) x') (Fin.append y t) (δ₂ / cIn) :=
    fun x' y t hy => circuitPresentation_pad_far P hK hgc x' y t hδ₂ hy
  exact ⟨⟨⟨⟨restrictPCPPVerifier V _ L' hcomp hfarH⟩,
    restrictPCPPVerifier_robustSoundnessProb V _ L' hcomp hfarH hrob⟩,
    (restrict_decisionPresented V _ L' hcomp hfarH hdec).toDecisionComplexity⟩⟩

/-- A linear circuit presentation has `gates = K + pad` for some `pad` with `K + pad ≤ cIn * K`. -/
theorem exists_pad_of_linearCircuitPresented {L' : PCP.BGHSV04.PairLanguage X' K 1}
    (h : LinearCircuitPresented cIn X' K L') :
    ∃ pad : ℕ, K + pad ≤ cIn * K ∧ Nonempty (CircuitPresentation X' K (K + pad) L') := by
  obtain ⟨gates, hKg, hgc, ⟨P⟩⟩ := h
  refine ⟨gates - K, ?_, ?_⟩
  · rwa [Nat.add_sub_cancel' hKg]
  · rw [Nat.add_sub_cancel' hKg]; exact ⟨P⟩

/-- **The canonical gate count.** A linearly circuit-presented language has a presentation with
exactly `cIn·K` gates.

`exists_pad_of_linearCircuitPresented` leaves `pad` at whatever the given presentation has, so the
Main Construct would be run at an instance size that is only *bounded* by `cIn·K`. Padding the
circuit with dummy gates (module `PCP.BGHSV05.Circuit.Pad`) normalizes it to the single value
`cIn·K`, which lets the proof length, query count and randomness of the resulting verifier depend on
`K` alone, the uniformity that `PCP.BGHSV05.RobustInnerFamily` requires. -/
theorem exists_canonicalPad {L' : PCP.BGHSV04.PairLanguage X' K 1} (hK : 0 < K)
    (h : LinearCircuitPresented cIn X' K L') :
    ∃ pad : ℕ, K + pad = cIn * K ∧ Nonempty (CircuitPresentation X' K (K + pad) L') := by
  obtain ⟨gates, hKg, hgc, ⟨P⟩⟩ := h
  have hcK : K ≤ cIn * K := le_trans hKg hgc
  refine ⟨cIn * K - K, by omega, ?_⟩
  exact ⟨P.padGates hK (by omega)⟩

end

end
end PCP.BGHSV05
