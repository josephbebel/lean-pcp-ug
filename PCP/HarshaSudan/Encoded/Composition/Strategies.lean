import PCP.HarshaSudan.Encoded.Composition.Decision

/-!
# Two answer decoders give the same composed verifier

`composedMIPVerifier` (the `p + 3`-prover verifier of Arora–Sudan Lemma 31) takes the decoder of
answer words as a parameter, with default `decodeComposedAnswerExact`. This file compares it with
the decoder `primeComposedAnswerDecode` over `ZMod q`, at the same answer width. Re-encoding each
prover's answers translates strategies in both directions with the same acceptance event on every
random tape (`primeComposedMIP_fromExact`, `primeComposedMIP_toExact`), so the two verifiers have
the same set of acceptance probabilities (`primeComposedMIP_probabilityRange`) and the same
completeness and soundness (`primeComposedMIP_completeness_iff`,
`primeComposedMIP_soundness_iff`). The translations are maps on strategies, not programs.
-/

namespace PCP.HarshaSudan
open UniqueGames.DKKMS AroraSudan AroraSafra
open scoped Classical

noncomputable section

theorem primeComposedAnswerEncode_ofFn {q : ℕ} [Fact q.Prime] {d D : ℕ}
    (answer : ComposedAnswerAlphabet (ZMod q) d D) :
    List.ofFn (fun i : Fin (composedAnswerBitBudget (Nat.clog 2 q) d D) =>
      (primeComposedAnswerEncode answer).getD i.val false) = primeComposedAnswerEncode answer := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,primeComposedAnswerEncode_length]
  · intro i hi hi'
    simp only [List.getElem_ofFn,List.getD, List.getElem?_eq_getElem hi',Option.getD_some]

variable {q : ℕ} [Fact q.Prime] {OrigStmt CircuitStmt Q : Type} [Fintype Q]
  {m r r₂ p a₂ r' d D : ℕ}

-- The `Fintype` instance on composed questions is built summand by summand, since instance
-- search at a symbolic `q` fails on the nested sum.
local instance {k : ℕ} : Fintype (ComposedQuestion (ZMod q) Q m r k) := by
  unfold ComposedQuestion
  refine @instFintypeSum _ _ ?_ ?_
  · infer_instance
  · refine @instFintypeSum _ _ ?_ ?_
    · infer_instance
    · infer_instance

theorem primeComposedMIP_accept_flatten
    (V₂ : CircuitVerifier (ZMod q) CircuitStmt m a₂ r₂)
    (ρ : BlockProjection (ZMod q) m p)
    (question : OrigStmt → RandTape r → Fin p → Q)
    (circuit : OrigStmt → RandTape r → CircuitStmt)
    (samp : RandTape r' → ComposedSample (ZMod q) m r r₂ p a₂)
    (φ : OrigStmt) (R : RandTape r')
    (answers : Fin (p+3) → Answer (composedAnswerBitBudget (Nat.clog 2 q) d D)) :
    let bits := (List.ofFn (fun i => List.ofFn (answers i))).flatten
    (composedMIPVerifier V₂ ρ question circuit (Nat.clog 2 q) d D samp
      (fun answer => primeComposedAnswerDecode d D (List.ofFn answer))).accept φ R answers = true ↔
      composedAccept V₂ ρ (question φ) (circuit φ)
        (constComposedProvers (ZMod q) d D (fun i : Fin (p+3) =>
          primeComposedAnswerDecode d D (primeAnswerAt q d D bits i.val))) (samp R) := by
  have hslice (i : Fin (p+3)) := primeAnswerAt_flatten d D
    (fun j => List.ofFn (answers j)) (fun _ => List.length_ofFn) i
  dsimp only
  simp only [composedMIPVerifier,hslice,decide_eq_true_eq]

theorem primeComposedMIP_fromExact
    (V₂ : CircuitVerifier (ZMod q) CircuitStmt m a₂ r₂)
    (ρ : BlockProjection (ZMod q) m p)
    (question : OrigStmt → RandTape r → Fin p → Q)
    (circuit : OrigStmt → RandTape r → CircuitStmt)
    (samp : RandTape r' → ComposedSample (ZMod q) m r r₂ p a₂)
    (strat : MIPVerifier.Provers (p+3) (ComposedQuestion (ZMod q) Q m r (a₂+p))
      (composedAnswerBitBudget (Nat.clog 2 q) d D)) (φ : OrigStmt) (R : RandTape r') :
    let native : MIPVerifier.Provers (p+3) (ComposedQuestion (ZMod q) Q m r (a₂+p))
        (composedAnswerBitBudget (Nat.clog 2 q) d D) := fun i query j =>
      (primeComposedAnswerEncode
        (decodeComposedAnswerExact (ZMod q) (Nat.clog 2 q) d D (strat i query))).getD j.val false
    (composedMIPVerifier V₂ ρ question circuit (Nat.clog 2 q) d D samp
      (fun bits => primeComposedAnswerDecode d D (List.ofFn bits))).accepts φ native R ↔
      (composedMIPVerifier V₂ ρ question circuit (Nat.clog 2 q) d D samp).accepts φ strat R := by
  dsimp only
  simp only [MIPVerifier.accepts,composedMIPVerifier,primeComposedAnswerEncode_ofFn,
    primeComposedAnswerDecode_encode]

theorem primeComposedMIP_toExact
    (V₂ : CircuitVerifier (ZMod q) CircuitStmt m a₂ r₂)
    (ρ : BlockProjection (ZMod q) m p)
    (question : OrigStmt → RandTape r → Fin p → Q)
    (circuit : OrigStmt → RandTape r → CircuitStmt)
    (samp : RandTape r' → ComposedSample (ZMod q) m r r₂ p a₂)
    (strat : MIPVerifier.Provers (p+3) (ComposedQuestion (ZMod q) Q m r (a₂+p))
      (composedAnswerBitBudget (Nat.clog 2 q) d D)) (φ : OrigStmt) (R : RandTape r') :
    let hfield : Fintype.card (ZMod q) ≤ 2^(Nat.clog 2 q) := by
      rw [ZMod.card]
      exact Nat.le_pow_clog (by decide) q
    let old : MIPVerifier.Provers (p+3) (ComposedQuestion (ZMod q) Q m r (a₂+p))
        (composedAnswerBitBudget (Nat.clog 2 q) d D) := fun i query =>
      encodeComposedAnswerExact hfield (primeComposedAnswerDecode d D (List.ofFn (strat i query)))
    (composedMIPVerifier V₂ ρ question circuit (Nat.clog 2 q) d D samp).accepts φ old R ↔
      (composedMIPVerifier V₂ ρ question circuit (Nat.clog 2 q) d D samp
        (fun bits => primeComposedAnswerDecode d D (List.ofFn bits))).accepts φ strat R := by
  dsimp only
  simp only [MIPVerifier.accepts,composedMIPVerifier,decodeComposedAnswerExact_encode]

/-- With the decoder `primeComposedAnswerDecode` and with the default decoder, the composed MIP
verifier has the same set of acceptance probabilities on every statement `φ`. -/
theorem primeComposedMIP_probabilityRange
    (V₂ : CircuitVerifier (ZMod q) CircuitStmt m a₂ r₂)
    (ρ : BlockProjection (ZMod q) m p)
    (question : OrigStmt → RandTape r → Fin p → Q)
    (circuit : OrigStmt → RandTape r → CircuitStmt)
    (samp : RandTape r' → ComposedSample (ZMod q) m r r₂ p a₂) (φ : OrigStmt) :
    Set.range ((composedMIPVerifier V₂ ρ question circuit (Nat.clog 2 q) d D samp
      (fun bits => primeComposedAnswerDecode d D (List.ofFn bits))).acceptanceProb φ) =
      Set.range ((composedMIPVerifier V₂ ρ question circuit (Nat.clog 2 q) d D samp).acceptanceProb φ) := by
  ext value
  constructor
  · rintro ⟨strat,rfl⟩
    have hfield : Fintype.card (ZMod q) ≤ 2^(Nat.clog 2 q) := by
      rw [ZMod.card]
      exact Nat.le_pow_clog (by decide) q
    refine ⟨fun i query => encodeComposedAnswerExact hfield
      (primeComposedAnswerDecode d D (List.ofFn (strat i query))),?_⟩
    apply congrArg Probability.eventProb
    funext R
    exact propext (primeComposedMIP_toExact V₂ ρ question circuit samp strat φ R)
  · rintro ⟨strat,rfl⟩
    refine ⟨fun i query j => (primeComposedAnswerEncode
      (decodeComposedAnswerExact (ZMod q) (Nat.clog 2 q) d D (strat i query))).getD j.val false,?_⟩
    apply congrArg Probability.eventProb
    funext R
    exact propext (primeComposedMIP_fromExact V₂ ρ question circuit samp strat φ R)

/-- The composed MIP verifier has completeness at least `c` with the decoder
`primeComposedAnswerDecode` exactly when it does with the default decoder. -/
theorem primeComposedMIP_completeness_iff
    (V₂ : CircuitVerifier (ZMod q) CircuitStmt m a₂ r₂)
    (ρ : BlockProjection (ZMod q) m p)
    (question : OrigStmt → RandTape r → Fin p → Q)
    (circuit : OrigStmt → RandTape r → CircuitStmt)
    (samp : RandTape r' → ComposedSample (ZMod q) m r r₂ p a₂)
    (Lang : OrigStmt → Prop) (c : ℝ) :
    (composedMIPVerifier V₂ ρ question circuit (Nat.clog 2 q) d D samp
      (fun bits => primeComposedAnswerDecode d D (List.ofFn bits))).CompletenessAtLeast c Lang ↔
      (composedMIPVerifier V₂ ρ question circuit (Nat.clog 2 q) d D samp).CompletenessAtLeast c Lang := by
  have hrange (φ : OrigStmt) := primeComposedMIP_probabilityRange (d := d) (D := D)
    V₂ ρ question circuit samp φ
  constructor
  · intro h φ hφ
    obtain ⟨strat,hs⟩ := h φ hφ
    obtain ⟨other,ho⟩ := Set.mem_range.mp ((Set.ext_iff.mp (hrange φ) _).mp ⟨strat,rfl⟩)
    exact ⟨other,ho.symm ▸ hs⟩
  · intro h φ hφ
    obtain ⟨strat,hs⟩ := h φ hφ
    obtain ⟨other,ho⟩ := Set.mem_range.mp ((Set.ext_iff.mp (hrange φ) _).mpr ⟨strat,rfl⟩)
    exact ⟨other,ho.symm ▸ hs⟩

/-- The composed MIP verifier has soundness below `s` with the decoder
`primeComposedAnswerDecode` exactly when it does with the default decoder. -/
theorem primeComposedMIP_soundness_iff
    (V₂ : CircuitVerifier (ZMod q) CircuitStmt m a₂ r₂)
    (ρ : BlockProjection (ZMod q) m p)
    (question : OrigStmt → RandTape r → Fin p → Q)
    (circuit : OrigStmt → RandTape r → CircuitStmt)
    (samp : RandTape r' → ComposedSample (ZMod q) m r r₂ p a₂)
    (Lang : OrigStmt → Prop) (s : ℝ) :
    (composedMIPVerifier V₂ ρ question circuit (Nat.clog 2 q) d D samp
      (fun bits => primeComposedAnswerDecode d D (List.ofFn bits))).SoundnessBelow s Lang ↔
      (composedMIPVerifier V₂ ρ question circuit (Nat.clog 2 q) d D samp).SoundnessBelow s Lang := by
  have hrange (φ : OrigStmt) := primeComposedMIP_probabilityRange (d := d) (D := D)
    V₂ ρ question circuit samp φ
  constructor
  · intro h φ hφ strat
    obtain ⟨other,ho⟩ := Set.mem_range.mp ((Set.ext_iff.mp (hrange φ) _).mpr ⟨strat,rfl⟩)
    exact ho ▸ h φ hφ other
  · intro h φ hφ strat
    obtain ⟨other,ho⟩ := Set.mem_range.mp ((Set.ext_iff.mp (hrange φ) _).mp ⟨strat,rfl⟩)
    exact ho ▸ h φ hφ other

end
end PCP.HarshaSudan
