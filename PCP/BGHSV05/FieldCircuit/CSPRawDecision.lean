import PCP.BGHSV05.FieldCircuit.CSPBasisDecision
import PCP.BGHSV05.FieldCircuit.RawAnswerBatch

/-!
# The field CSP decision on raw answer words

The local predicate consumes each answer slot. It rejects an unused field
symbol in any slot. Valid raw answers are converted to the basis layout,
then passed to the existing combined decision circuit. The gate bound
accounts explicitly for one finite lookup table per slot.
-/

namespace PCP.BGHSV05

open Codes.Spielman Codes.Spielman.SharedBinaryEncoderCircuit
open PCP.BGHSV04 PCP.BGHSV05.FieldCSP

noncomputable section

theorem FieldCSPDecisionPositions.covers (qA qB d : ℕ) (j : Fin (fieldCSPQueryCount qA qB d)) :
    let p := fieldCSPDecisionPositions qA qB d
    (∃ i, p.childA i = j) ∨ (∃ i, p.childB i = j) ∨ p.assignment = j ∨ p.constraint = j ∨
      (∃ i, p.neighbors i = j) ∨ p.inputValue = j ∨ p.inputBit = j := by
  refine Fin.addCases (fun i => Or.inl ⟨i, rfl⟩) (fun i => ?_) j
  refine Fin.addCases (fun a => Or.inr (Or.inl ⟨a, rfl⟩)) (fun a => ?_) i
  refine Fin.addCases (fun x : Fin 1 => ?_) (fun x => ?_) a
  · rw [Fin.eq_zero x]
    exact Or.inr (Or.inr (Or.inl rfl))
  refine Fin.addCases (fun y : Fin 1 => ?_) (fun y => ?_) x
  · rw [Fin.eq_zero y]
    exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  refine Fin.addCases (fun z => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z, rfl⟩))))) (fun z => ?_) y
  refine Fin.addCases (fun w : Fin 1 => ?_) (fun w : Fin 1 => ?_) z
  · rw [Fin.eq_zero w]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · rw [Fin.eq_zero w]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

theorem reencodeFieldCSPAnswer_of_decodeRawMixedAnswer
    {F : Type} [Fintype F] {b : ℕ} (hcard : Fintype.card F ≤ 2 ^ b)
    {a : MixedQueryAnswer b} {v : Bool ⊕ F} (h : decodeRawMixedAnswer a = some v) :
    reencodeFieldCSPAnswer hcard v = a := by
  cases a with
  | inl bit =>
      have hv : Sum.inl bit = v := Option.some.inj h
      rw [← hv]
      rfl
  | inr word =>
      cases hd : fieldSymbolDecode (F := F) (Fin.ofBits word) with
      | none => simp [decodeRawMixedAnswer, hd] at h
      | some x =>
          have hx : Sum.inr x = v := by
            simpa only [decodeRawMixedAnswer, hd, Option.map_some, Option.some.injEq] using h
          rw [← hx]
          change Sum.inr (symbolBits (fieldSymbolEncode hcard x)) = Sum.inr word
          rw [fieldSymbolEncode_decode_of_some hcard hd, symbolBits_ofBits]

variable {b f qA qB d : ℕ}

/-- Every answer in an accepting raw view is valid, including the last
slot, which must contain a Boolean input bit. -/
theorem fieldCSPAcceptLocal_raw_valid
    {t : ℕ} {Rand RA RB : Type*} (P : UniAlgCSP t d)
    (randA : Rand → RA) (randB : Rand → RB)
    (inputCondition : Rand → P.𝔽 → Bool → Prop) (sampleValue : Rand → P.𝔽)
    (acceptA : RA → (Fin qA → P.𝔽) → Prop) (acceptB : RB → (Fin qB → P.𝔽) → Prop) (r : Rand)
    (answers : Fin (fieldCSPQueryCount qA qB d) → MixedQueryAnswer b)
    (h : fieldCSPAcceptLocal P randA randB inputCondition sampleValue acceptA acceptB r answers) :
    ∀ i, ∃ v : Bool ⊕ P.𝔽, decodeRawMixedAnswer (answers i) = some v := by
  let p := fieldCSPDecisionPositions qA qB d
  rcases h with ⟨⟨x, hx, _⟩, ⟨y, hy, _⟩, a₀, b₀, a, v, ha₀, hb₀, ha, hv, _, hin⟩
  change (match decodeMixedInputAnswer (answers p.inputBit) with
    | some bit => inputCondition r v bit
    | none => False) at hin
  intro i
  rcases FieldCSPDecisionPositions.covers qA qB d i with ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl |
    ⟨j, rfl⟩ | rfl | rfl
  · exact ⟨.inr (x j), (decodeRawMixedAnswer_inr_iff _ _).2 (hx j)⟩
  · exact ⟨.inr (y j), (decodeRawMixedAnswer_inr_iff _ _).2 (hy j)⟩
  · exact ⟨.inr a₀, (decodeRawMixedAnswer_inr_iff _ _).2 ha₀⟩
  · exact ⟨.inr b₀, (decodeRawMixedAnswer_inr_iff _ _).2 hb₀⟩
  · exact ⟨.inr (a j), (decodeRawMixedAnswer_inr_iff _ _).2 (ha j)⟩
  · exact ⟨.inr v, (decodeRawMixedAnswer_inr_iff _ _).2 hv⟩
  · cases hbit : answers p.inputBit with
    | inl bit => exact ⟨.inl bit, rfl⟩
    | inr word => simp [hbit, decodeMixedInputAnswer] at hin

variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]

/-- Convert the raw blocks and run the combined local decision. -/
def fieldCSPRawSharedCircuit
    (hcard : Fintype.card F ≤ 2 ^ b) (basis : Module.Basis (Fin f) (ZMod 2) F)
    (A : SharedBinaryEncoderCircuit (qA * f) 1) (B : SharedBinaryEncoderCircuit (qB * f) 1)
    (tail : SharedBinaryEncoderCircuit ((d + 1) * f) 1) (input : SharedBinaryEncoderCircuit (f + 1) 1) :
    SharedBinaryEncoderCircuit (fieldCSPQueryCount qA qB d * (b + 2)) 1 :=
  rawMixedDecisionCircuit hcard basis id (fieldCSPBasisSharedCircuit A B tail input)

theorem fieldCSPRawSharedCircuit_size_le
    (hcard : Fintype.card F ≤ 2 ^ b) (basis : Module.Basis (Fin f) (ZMod 2) F)
    (A : SharedBinaryEncoderCircuit (qA * f) 1) (B : SharedBinaryEncoderCircuit (qB * f) 1)
    (tail : SharedBinaryEncoderCircuit ((d + 1) * f) 1) (input : SharedBinaryEncoderCircuit (f + 1) 1) :
    (fieldCSPRawSharedCircuit hcard basis A B tail input).size ≤
      fieldCSPQueryCount qA qB d * (Fintype.card F * (2 * b + f + 2) + 3 * (f + 3) + 1) +
        A.size + B.size + tail.size + input.size + qA + qB + d + 16 := by
  have h := rawMixedDecisionCircuit_size_le hcard basis id (fieldCSPBasisSharedCircuit A B tail input)
  have hs := fieldCSPBasisSharedCircuit_size_le A B tail input
  unfold fieldCSPRawSharedCircuit
  omega

/-- Correctness on every raw view, including words outside the field alphabet. -/
theorem fieldCSPRawSharedCircuit_eval {t : ℕ} {Rand RA RB : Type*}
    (P : UniAlgCSP t d) [Algebra (ZMod 2) P.𝔽]
    (basis : Module.Basis (Fin f) (ZMod 2) P.𝔽) (hcard : Fintype.card P.𝔽 ≤ 2 ^ b)
    (randA : Rand → RA) (randB : Rand → RB)
    (inputCondition : Rand → P.𝔽 → Bool → Prop) (sampleValue : Rand → P.𝔽)
    (acceptA : RA → (Fin qA → P.𝔽) → Prop) (acceptB : RB → (Fin qB → P.𝔽) → Prop) (r : Rand)
    (A : SharedBinaryEncoderCircuit (qA * f) 1) (B : SharedBinaryEncoderCircuit (qB * f) 1)
    (tail : SharedBinaryEncoderCircuit ((d + 1) * f) 1) (input : SharedBinaryEncoderCircuit (f + 1) 1)
    (hA : ∀ x, A.evalOutputs (fun i => fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm i).1)
      (finProdFinEquiv.symm i).2) 0 = true ↔ acceptA (randA r) x)
    (hB : ∀ x, B.evalOutputs (fun i => fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm i).1)
      (finProdFinEquiv.symm i).2) 0 = true ↔ acceptB (randB r) x)
    (hTail : ∀ x : Fin (d + 1) → P.𝔽,
      tail.evalOutputs (fun i => fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm i).1)
        (finProdFinEquiv.symm i).2) 0 = true ↔
      x 0 = MvPolynomial.eval (Fin.cons (sampleValue r) (Fin.tail x)) P.C.poly)
    (hInput : ∀ v bit, input.evalOutputs (Fin.snoc (fieldBasisBitsEquiv basis v) bit)
      0 = true ↔ inputCondition r v bit)
    (answers : Fin (fieldCSPQueryCount qA qB d) → MixedQueryAnswer b) :
    (fieldCSPRawSharedCircuit hcard basis A B tail input).evalOutputs (rawMixedWord answers) 0 = true ↔
      fieldCSPAcceptLocal P randA randB inputCondition sampleValue acceptA acceptB r answers := by
  rw [fieldCSPRawSharedCircuit, rawMixedDecisionCircuit_eval_iff]
  have hdec := fieldCSPBasisSharedCircuit_eval P basis hcard randA randB inputCondition sampleValue
    acceptA acceptB r A B tail input hA hB hTail hInput
  have hword (values : Fin (fieldCSPQueryCount qA qB d) → Bool ⊕ P.𝔽)
      (h : ∀ i, decodeRawMixedAnswer (answers i) = some (values i)) :
      (fun i => reencodeFieldCSPAnswer hcard (values i)) = answers :=
    funext (fun i => reencodeFieldCSPAnswer_of_decodeRawMixedAnswer hcard (h i))
  constructor
  · rintro ⟨values, hvalues, haccept⟩
    have hp := (hdec values).1 haccept
    rwa [hword values hvalues] at hp
  · intro h
    have hvalid := fieldCSPAcceptLocal_raw_valid P randA randB inputCondition sampleValue
      acceptA acceptB r answers h
    choose values hvalues using hvalid
    refine ⟨values, hvalues, (hdec values).2 ?_⟩
    rwa [hword values hvalues]

end

end PCP.BGHSV05
