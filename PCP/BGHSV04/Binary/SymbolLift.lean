import PCP.BGHSV04.Binary.SymbolBits
import PCP.BGHSV04.Binary.ECC

/-!
# Lifting a symbol-valued verifier to the mixed alphabet

The PCPP query verifier `QueryPCPVerifier` stores every answer as an element of `Fin (2^a)`,
while the binary alphabet reduction of Section 8.3 (`binaryProofQueryVerifier`) expects Boolean
input answers and `a`-bit proof symbols. `symbolQueryLift` turns a verifier of the first kind,
reading an oracle of `K` input and `proofLen` proof positions, into a `MixedQueryPCPVerifier`. It
keeps the query count and query positions: only the answer alphabet and the split into input and
proof positions change. `symbolQueryLift_accepts_iff` shows that it accepts exactly when the
original verifier accepts the oracle whose input bits are encoded as `0`/`1` symbols.
-/

namespace PCP.BGHSV04
section

open PCP

noncomputable section

/-- The binary symbol used for a Boolean input coordinate in an `a`-bit symbol alphabet. -/
def boolSymbol {a : ℕ} (hbits : 2 ≤ 2 ^ a) (b : Bool) : Fin (2 ^ a) :=
  Fin.castLE hbits (if b then 1 else 0)

@[simp] theorem symbolBits_boolSymbol_zero {a : ℕ} (ha : 0 < a)
    (hbits : 2 ≤ 2 ^ a) (b : Bool) :
    symbolBits (boolSymbol hbits b) ⟨0, ha⟩ = b := by
  cases b <;> simp [symbolBits, boolSymbol]

/-- Decode one mixed answer into the original symbol alphabet. -/
def mixedSymbolAnswer {a : ℕ} (hbits : 2 ≤ 2 ^ a) :
    MixedQueryAnswer a → Fin (2 ^ a)
  | Sum.inl b => boolSymbol hbits b
  | Sum.inr bits => Fin.ofBits bits

/-- A mixed answer is compatible with a query target when it has the matching kind: a bit for an
input position, an `a`-bit symbol for a proof position. -/

def mixedAnswerCompatible {K proofLen a : ℕ} :
    MixedQueryTarget K proofLen → MixedQueryAnswer a → Prop
  | Sum.inl _, Sum.inl _ => True
  | Sum.inl _, Sum.inr _ => False
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr _, Sum.inr _ => True

theorem mixedSymbolAnswer_injective_of_compatible
    {K proofLen a : ℕ} (hbits : 2 ≤ 2 ^ a)
    {target : MixedQueryTarget K proofLen}
    {u v : MixedQueryAnswer a}
    (hu : mixedAnswerCompatible target u)
    (hv : mixedAnswerCompatible target v)
    (h : mixedSymbolAnswer hbits u = mixedSymbolAnswer hbits v) :
    u = v := by
  cases target with
  | inl k =>
      cases u with
      | inl b =>
          cases v with
          | inl b' =>
              cases b <;> cases b' <;> simp [mixedSymbolAnswer, boolSymbol] at h ⊢
          | inr bits => simp [mixedAnswerCompatible] at hv
      | inr bits => simp [mixedAnswerCompatible] at hu
  | inr i =>
      cases u with
      | inl b => simp [mixedAnswerCompatible] at hu
      | inr bits =>
          cases v with
          | inl b => simp [mixedAnswerCompatible] at hv
          | inr bits' =>
              apply congrArg Sum.inr
              calc
                bits = symbolBits (Fin.ofBits bits) := (symbolBits_ofBits bits).symm
                _ = symbolBits (Fin.ofBits bits') := by
                  simpa [mixedSymbolAnswer] using congrArg symbolBits h
                _ = bits' := symbolBits_ofBits bits'

/-- Split a combined input/proof query into the heterogeneous target expected by the ECC layer. -/
def symbolQueryTarget {K proofLen : ℕ} (q : Fin (K + proofLen)) :
    MixedQueryTarget K proofLen :=
  Fin.addCases Sum.inl Sum.inr q

/-- Lift a symbol-valued query verifier to the mixed alphabet used by the ECC transformation. -/
def symbolQueryLift
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : QueryPCPVerifier X (K + proofLen) a queryCount Rand)
    (hbits : 2 ≤ 2 ^ a) :
    MixedQueryPCPVerifier X K proofLen a queryCount Rand where
  query := fun x R j => symbolQueryTarget (V.query x R j)
  acceptLocal := fun x R answers =>
    (∀ j, mixedAnswerCompatible (symbolQueryTarget (V.query x R j)) (answers j)) ∧
      V.acceptLocal x R (fun j => mixedSymbolAnswer hbits (answers j))

theorem symbolQueryLift_localView_eq
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : QueryPCPVerifier X (K + proofLen) a queryCount Rand)
    (hbits : 2 ≤ 2 ^ a) (x : X) (y : Fin K → Bool)
    (π : Fin proofLen → Fin a → Bool) (R : Rand) :
    (fun j => mixedSymbolAnswer hbits
      ((symbolQueryLift V hbits).localView x y π R j)) =
      V.localView x
        (Fin.append (fun i => boolSymbol hbits (y i))
          (fun i => Fin.ofBits (π i))) R := by
  funext j
  change mixedSymbolAnswer hbits
      (Sum.elim (Sum.inl ∘ y) (Sum.inr ∘ π)
        (symbolQueryTarget (V.query x R j))) =
    (Fin.append (fun i => boolSymbol hbits (y i))
      (fun i => Fin.ofBits (π i))) (V.query x R j)
  unfold symbolQueryTarget mixedSymbolAnswer
  refine Fin.addCases ?_ ?_ (V.query x R j)
  · intro i
    simp [boolSymbol]
  · intro i
    simp

theorem symbolQueryLift_localView_compatible
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : QueryPCPVerifier X (K + proofLen) a queryCount Rand)
    (hbits : 2 ≤ 2 ^ a) (x : X) (y : Fin K → Bool)
    (π : Fin proofLen → Fin a → Bool) (R : Rand) :
    ∀ j, mixedAnswerCompatible
      (symbolQueryTarget (V.query x R j))
      ((symbolQueryLift V hbits).localView x y π R j) := by
  intro j
  change mixedAnswerCompatible
      (symbolQueryTarget (V.query x R j))
      (Sum.elim (Sum.inl ∘ y) (Sum.inr ∘ π)
        (symbolQueryTarget (V.query x R j)))
  unfold symbolQueryTarget mixedAnswerCompatible
  refine Fin.addCases ?_ ?_ (V.query x R j)
  · intro i
    simp
  · intro i
    simp

/-- The lifted verifier accepts `(y, π)` exactly when the original verifier accepts the oracle
whose input part encodes each bit of `y` by `boolSymbol` and whose proof part is `π` read as
symbols. -/
theorem symbolQueryLift_accepts_iff
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : QueryPCPVerifier X (K + proofLen) a queryCount Rand)
    (hbits : 2 ≤ 2 ^ a) (x : X) (y : Fin K → Bool)
  (π : Fin proofLen → Fin a → Bool) (R : Rand) :
    (symbolQueryLift V hbits).accepts x y π R ↔
      V.accepts x
        (Fin.append (fun i => boolSymbol hbits (y i))
          (fun i => Fin.ofBits (π i))) R := by
  unfold MixedQueryPCPVerifier.accepts
  change ((∀ j, mixedAnswerCompatible
      (symbolQueryTarget (V.query x R j))
      ((symbolQueryLift V hbits).localView x y π R j)) ∧
    V.acceptLocal x R (fun j => mixedSymbolAnswer hbits
      ((symbolQueryLift V hbits).localView x y π R j))) ↔
    V.acceptLocal x R (V.localView x
      (Fin.append (fun i => boolSymbol hbits (y i))
        (fun i => Fin.ofBits (π i))) R)
  constructor
  · rintro ⟨_, haccept⟩
    rwa [symbolQueryLift_localView_eq] at haccept
  · intro haccept
    refine ⟨symbolQueryLift_localView_compatible V hbits x y π R, ?_⟩
    rwa [symbolQueryLift_localView_eq]

end

end
end PCP.BGHSV04
