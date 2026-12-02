import PCP.BGHSV04.Verifier.CarrierAssembly
import PCP.BGHSV04.Binary.SymbolLift

/-!
# Local distance under the lift to the mixed alphabet

Section 8.3 compares the local code of the original symbol-valued verifier with that of its lift
`symbolQueryLift` to the mixed alphabet. An accepting mixed candidate that is compatible with the
queries decodes, through `mixedSymbolAnswer`, to an accepting original candidate, and since
`mixedSymbolAnswer` is injective on compatible answers, the Hamming disagreement set is preserved.
`symbolQueryLift_localDistToAccept_ge` proves the resulting comparison of distances to acceptance
for one fixed explicit input and random string; the nonemptiness of the mixed accepting set is a
hypothesis there. The file also classifies the query positions of the short algebraic verifier
(`shortQueryPositionOfRandom`) into input and proof positions.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.RobustLTC
open MixedQueryPCPVerifier

noncomputable section

/-- For any algebraic-test view `aView` and proximity view `pView`, the mixed answer that writes
the algebraic-test and proximity proof slots as `a`-bit symbols and the proximity input slots as
bits is compatible with the slot's query target under `symbolQueryTarget`. -/
theorem shortQueryPosition_mixedAnswerCompatible
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {H K l n answerBits proofLen' : ℕ}
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (hl : 0 < l)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin H → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (r : AlgebraicTestRandom F Y l n H pivot)
    (hlen : K + proofOracleLength F l (n + 1) ≤ K + proofLen')
    (q : shortQuerySlotOfRandom assignmentPoint direction pivot r)
    (aView : algebraicQuerySlot F l n H → Fin (2 ^ answerBits))
    (pView : proximityQuerySlot direction pivot r.lowLine assignmentPoint →
      Fin (2 ^ answerBits)) :
    mixedAnswerCompatible
      (symbolQueryTarget
        (Fin.castLE hlen
          (shortQueryPositionOfRandom hl assignmentPoint direction pivot
            nodes nextLayer gamma₀ gamma₁ r q)))
      (match q with
       | Sum.inl s => Sum.inr (symbolBits (aView s))
       | Sum.inr s =>
           match s with
           | Sum.inl t => Sum.inr (symbolBits (pView (Sum.inl t)))
           | Sum.inr _ => Sum.inl false) := by
  have htail : proofOracleLength F l (n + 1) ≤ proofLen' := by
    omega
  have hcastAdd (i : Fin K) :
      Fin.castLE hlen (Fin.castAdd (proofOracleLength F l (n + 1)) i) =
        Fin.castAdd proofLen' i := by
    apply Fin.ext
    simp
  have hnatAdd (i : Fin (proofOracleLength F l (n + 1))) :
      Fin.castLE hlen (Fin.natAdd K i) =
        Fin.natAdd K (Fin.castLE htail i) := by
    apply Fin.ext
    simp
  cases q with
  | inl q =>
      simp [shortQueryPositionOfRandom, algebraicTestQueryPosition,
        symbolQueryTarget, mixedAnswerCompatible,  hnatAdd]
  | inr q =>
      cases q with
      | inl t =>
          simp [shortQueryPositionOfRandom, proximityQueryPosition,
            symbolQueryTarget, mixedAnswerCompatible,  hnatAdd]
      | inr _ =>
          simp [shortQueryPositionOfRandom, proximityQueryPosition,
            symbolQueryTarget, mixedAnswerCompatible, hcastAdd]

/-- Classification of the short verifier's query positions: after `Fin.castLE` into a longer
oracle, a query slot targets the proof part exactly when it is an algebraic-test slot or a
proximity proof slot, and the input part exactly when it is a proximity input slot. The statement
is at the level of one local position, before the factorial repetition of the common verifier, so
it keeps apart the two proof fibres and the line-dependent input fibre. -/
theorem shortQueryPosition_symbolQueryTarget_isProof
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {H K l n proofLen' : ℕ}
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (hl : 0 < l)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin H → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (r : AlgebraicTestRandom F Y l n H pivot)
    (hlen : K + proofOracleLength F l (n + 1) ≤ K + proofLen')
    (q : shortQuerySlotOfRandom assignmentPoint direction pivot r) :
    (match symbolQueryTarget
      (Fin.castLE hlen
        (shortQueryPositionOfRandom hl assignmentPoint direction pivot
          nodes nextLayer gamma₀ gamma₁ r q)) with
      | Sum.inl _ => False
      | Sum.inr _ => True) ↔
      (match q with
       | Sum.inl _ => True
       | Sum.inr s =>
           match s with
           | Sum.inl _ => True
           | Sum.inr _ => False) := by
  have htail : proofOracleLength F l (n + 1) ≤ proofLen' := by
    omega
  have hcastAdd (i : Fin K) :
      Fin.castLE hlen (Fin.castAdd (proofOracleLength F l (n + 1)) i) =
        Fin.castAdd proofLen' i := by
    apply Fin.ext
    simp
  have hnatAdd (i : Fin (proofOracleLength F l (n + 1))) :
      Fin.castLE hlen (Fin.natAdd K i) =
        Fin.natAdd K (Fin.castLE htail i) := by
    apply Fin.ext
    simp
  cases q with
  | inl q =>
      simp [shortQueryPositionOfRandom, algebraicTestQueryPosition,
        symbolQueryTarget, hnatAdd]
  | inr q =>
      cases q with
      | inl t =>
          simp [shortQueryPositionOfRandom, proximityQueryPosition,
            symbolQueryTarget, hnatAdd]
      | inr i =>
          simp [shortQueryPositionOfRandom, proximityQueryPosition,
            symbolQueryTarget, hcastAdd]

/-- Enlarging the code can only shrink the distance to it.

Used to reconcile `symbolQueryLift_localDistToAccept_ge` — which measures distance to the
plain accepting set `{w | acceptLocal}` — with `MixedQueryPCPVerifier.localDistToAccept`, whose
code is the smaller compatible set `{w | acceptLocal ∧ queryCompatible}`. -/
theorem distanceToCode_mono_of_subset
    {Index Alphabet : Type*} [Fintype Index] [Fintype Alphabet]
    [DecidableEq Index] [DecidableEq Alphabet]
    {C C' : Set (Word Index Alphabet)} (hsub : C ⊆ C') (hC : C.Nonempty)
    (r : Word Index Alphabet) :
    distanceToCode C' r ≤ distanceToCode C r := by
  obtain ⟨c, hc, heq⟩ := Proximity.exists_closest_word (C := C) (r := r) hC
  rw [heq]
  exact distanceToCode_le (hsub hc)

/-- The distance of the original verifier's local view to its accepting set is at most the
distance of the lifted verifier's local view to the lifted accepting set, for a fixed explicit
input `x` and random string `R`, provided the lifted accepting set is nonempty. -/
theorem symbolQueryLift_localDistToAccept_ge
    {X Rand : Type*} {K proofLen a queryCount : ℕ} [Fintype Rand]
    (V : QueryPCPVerifier X (K + proofLen) a queryCount Rand)
    (hbits : 2 ≤ 2 ^ a) (x : X) (y : Fin K → Bool)
    (π : Fin proofLen → Fin a → Bool) (R : Rand)
    (hC : Set.Nonempty
      {w : Fin queryCount → MixedQueryAnswer a |
        (symbolQueryLift V hbits).acceptLocal x R w}) :
    distanceToCode
        {w : (Fin queryCount → Fin (2 ^ a)) |
          V.acceptLocal x R w}
        (V.localView x
          (Fin.append (fun i => boolSymbol hbits (y i))
            (fun i => Fin.ofBits (π i))) R) ≤
      distanceToCode
        {w : Fin queryCount → MixedQueryAnswer a |
          (symbolQueryLift V hbits).acceptLocal x R w}
        ((symbolQueryLift V hbits).localView x y π R) := by
  let C : Set (Fin queryCount → MixedQueryAnswer a) :=
    {w | (symbolQueryLift V hbits).acceptLocal x R w}
  let D : Set (Fin queryCount → Fin (2 ^ a)) :=
    {w | V.acceptLocal x R w}
  let mixedView := (symbolQueryLift V hbits).localView x y π R
  let originalView := V.localView x
    (Fin.append (fun i => boolSymbol hbits (y i))
      (fun i => Fin.ofBits (π i))) R
  have hC' : C.Nonempty := by
    simpa [C] using hC
  have hpoint :
      ∀ c ∈ C, ∃ d ∈ D,
        (1 : ℝ) * relativeDistance originalView d ≤
          relativeDistance mixedView c := by
    intro c hc
    have hc' : (symbolQueryLift V hbits).acceptLocal x R c := by
      simpa [C] using hc
    change (∀ j, mixedAnswerCompatible
        (symbolQueryTarget (V.query x R j)) (c j)) ∧
      V.acceptLocal x R (fun j => mixedSymbolAnswer hbits (c j)) at hc'
    refine ⟨fun j => mixedSymbolAnswer hbits (c j), ?_, ?_⟩
    · change V.acceptLocal x R
        (fun j => mixedSymbolAnswer hbits (c j))
      exact hc'.2
    · have hcompatC : ∀ j,
          mixedAnswerCompatible (symbolQueryTarget (V.query x R j)) (c j) :=
        hc'.1
      have hcompatView := symbolQueryLift_localView_compatible V hbits x y π R
      have hEq (j : Fin queryCount) :
          originalView j =
            mixedSymbolAnswer hbits (mixedView j) := by
        simpa [originalView, mixedView] using
          (congrFun (symbolQueryLift_localView_eq V hbits x y π R) j).symm
      have hsame (j : Fin queryCount) :
          originalView j = mixedSymbolAnswer hbits (c j) ↔
            mixedView j = c j := by
        constructor
        · intro h
          apply mixedSymbolAnswer_injective_of_compatible hbits
            (hcompatView j) (hcompatC j)
          calc
            mixedSymbolAnswer hbits (mixedView j) = originalView j := (hEq j).symm
            _ = mixedSymbolAnswer hbits (c j) := h
        · intro h
          calc
            originalView j = mixedSymbolAnswer hbits (mixedView j) := hEq j
            _ = mixedSymbolAnswer hbits (c j) := by rw [h]
      have hham :
          hammingDistance originalView
              (fun j => mixedSymbolAnswer hbits (c j)) =
            hammingDistance mixedView c := by
        unfold hammingDistance
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact not_congr (hsame j)
      rw [relativeDistance, relativeDistance, hham]
      norm_num
  obtain ⟨c, hc, hclosest⟩ := PCP.RobustLTC.Proximity.exists_closest_word hC'
  obtain ⟨d, hd, hdist⟩ := hpoint c hc
  calc
    distanceToCode D originalView ≤ relativeDistance originalView d :=
      distanceToCode_le hd
    _ ≤ relativeDistance mixedView c := by simpa using hdist
    _ = distanceToCode C mixedView := hclosest.symm

end

end
end PCP.BGHSV04
