import PCP.BGHSV04.LowDegree.FarAlternative
import PCP.BGHSV04.LowDegree.BinaryDistance
import PCP.BGHSV04.Common.RepeatedDistance

/-!
# Averaged distance bounds for the short verifier at `m = 1`

For the short (`m = 1`) verifier, the local distance of the proof's view to the accepting code is
stated over the explicit carrier `algebraicQuerySlot ⊕ proximityQuerySlot`
(`explicitShortQueryDistance`) and averaged over a random string that is projected to the
algebraic test randomness. Two cases are covered: if some proof symbol does not decode to a field
element, every local view is at distance at least the inverse carrier size; if the proof encodes
valid field tables and one of them is `8ε`-far from low degree, the averaged distance is at least
`|F| · 8ε` divided by the carrier size
(`lowDegreeAlternative_valid_shortQueryDistance_avg_ge_explicit`).
The abbreviation `shortQuerySlotOfRandom` is used only to state query positions.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC

noncomputable section

theorem combineProof_split_fullWord
    {K proofLen answerBits : ℕ}
    (word : Fin (K + proofLen) → Fin (2 ^ answerBits)) :
    combineProof (fun i => word (Fin.castAdd proofLen i))
        (fun j => word (Fin.natAdd K j)) = word := by
  funext p
  induction p using Fin.addCases with
  | left i => simp [combineProof]
  | right j => simp [combineProof]

theorem canonicalLinePoint_surjective_dim_one
    {F Y : Type*} [Field F]
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot)
    (hdir : direction line.1 (pivot line.1) ≠ 0) :
    Function.Surjective (canonicalLinePoint direction pivot line) := by
  intro x
  have hpivot : pivot line.1 = 0 := Fin.eq_zero _
  have hbase : line.2.1 0 = 0 := by
    simpa [hpivot] using line.2.2
  have hdir0 : direction line.1 0 ≠ 0 := by
    simpa [hpivot] using hdir
  let t : F := x 0 / direction line.1 0
  refine ⟨t, ?_⟩
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  simp [canonicalLinePoint, Pi.smul_apply, hbase, t, hdir0]

set_option maxHeartbeats 8000000 in
theorem exists_shortQueryAlgebraic_invalid_of_proofPosition
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {l H K answerBits : ℕ}
    (assignmentPoint : Fin K → (Fin 1 → F))
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hl : 0 < l)
    (nodes : Fin H → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 H pivot)
    (input : Fin K → Fin (2 ^ answerBits))
    (proofLocal : Fin (proofOracleLength F l 1) → Fin (2 ^ answerBits))
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (p : Fin (proofOracleLength F l 1))
    (hbad : fieldSymbolDecode (F := F) (proofLocal p) = none) :
    ∃ q : algebraicQuerySlot F l 0 H,
      fieldSymbolDecode (F := F)
          (combineProof input proofLocal
            (shortQueryPositionOfRandom (F := F) (Y := Y) (H := H) (K := K)
              (l := l) (n := 0)
              hl assignmentPoint direction pivot nodes nextLayer
              gamma₀ gamma₁ r
              (Sum.inl q : shortQuerySlotOfRandom assignmentPoint direction pivot r))) =
        none := by
  let e := Fintype.equivFin ((Fin 1 → F) × proofOracleSlot l 1)
  let z := e.symm p
  have hp : e z = p := by
    exact e.apply_symm_apply p
  rcases z with ⟨x, s⟩
  have hline := canonicalLinePoint_surjective_dim_one direction pivot r.lowLine (hdir r.lowLine)
  rcases hline x with ⟨t, ht⟩
  cases s with
  | inl i =>
      refine ⟨Sum.inl (Sum.inl (i, t)), ?_⟩
      have hpos : proofOraclePosition x (assignmentSlot i) = p := by
        simpa [e, proofOraclePosition, assignmentSlot] using hp
      simpa [shortQueryPositionOfRandom, algebraicTestQueryPosition,
        canonicalLowDegreeQueryPosition, lowDegreeQueryPosition, combineProof, ht, hpos]
        using hbad
  | inr s =>
      rcases s with ⟨i, j, b⟩
      refine ⟨Sum.inl (Sum.inr (i, j, b, t)), ?_⟩
      have hpos : proofOraclePosition x (constraintSlot i j b) = p := by
        simpa [e, proofOraclePosition, constraintSlot] using hp
      simpa [shortQueryPositionOfRandom, algebraicTestQueryPosition,
        canonicalLowDegreeQueryPosition, lowDegreeQueryPosition, combineProof, ht, hpos]
        using hbad

/-- The distance, relative to the explicit carrier
`algebraicQuerySlot F l 0 H ⊕ proximityQuerySlot …`, from the view of `input` and `proofLocal`
at randomness `r` to the set of views accepted by `shortQueryAccepts`. -/
noncomputable def explicitShortQueryDistance
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {l H K f answerBits : ℕ} {assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (hl : 0 < l)
    (nodes : Fin H → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 H pivot)
    (input : Fin K → Fin (2 ^ answerBits))
    (proofLocal : Fin (proofOracleLength F l 1) → Fin (2 ^ answerBits)) : ℝ := by
  letI : Fintype (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
    shortProximityQueryFintype direction pivot r.lowLine assignmentPoint hinj
  letI : DecidableEq (algebraicQuerySlot F l 0 H) := shortAlgebraicQueryDecidableEq
  letI : DecidableEq (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
    shortProximityQueryDecidableEq direction pivot r.lowLine assignmentPoint
  letI : Fintype (algebraicQuerySlot F l 0 H ⊕
    proximityQuerySlot direction pivot r.lowLine assignmentPoint) := inferInstance
  letI : DecidableEq (algebraicQuerySlot F l 0 H ⊕
    proximityQuerySlot direction pivot r.lowLine assignmentPoint) := inferInstance
  letI : Nonempty (algebraicQuerySlot F l 0 H) :=
    ⟨Sum.inl (Sum.inl (⟨0, hl⟩, 0))⟩
  letI : Nonempty (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
    ⟨Sum.inl 0⟩
  exact distanceToCode
    {view : algebraicQuerySlot F l 0 H ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint →
        Fin (2 ^ answerBits) |
      shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
        degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r view}
    (fun q => combineProof input proofLocal
      (shortQueryPositionOfRandom hl assignmentPoint direction pivot nodes nextLayer
        gamma₀ gamma₁ r q))

set_option maxHeartbeats 8000000 in
theorem explicitShortQueryDistance_ge_inv_card_of_invalid
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {l H K f answerBits : ℕ} {assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (hl : 0 < l)
    (nodes : Fin H → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 H pivot)
    (input : Fin K → Fin (2 ^ answerBits))
    (proofLocal : Fin (proofOracleLength F l 1) → Fin (2 ^ answerBits))
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (haccepted : ∃ localView : (algebraicQuerySlot F l 0 H ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint) → Fin (2 ^ answerBits),
      shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
        degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r localView)
    (p : Fin (proofOracleLength F l 1))
    (hbad : fieldSymbolDecode (F := F) (proofLocal p) = none) :
    letI : Fintype (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
      shortProximityQueryFintype direction pivot r.lowLine assignmentPoint hinj
    letI : DecidableEq (algebraicQuerySlot F l 0 H) := shortAlgebraicQueryDecidableEq
    letI : DecidableEq (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
      shortProximityQueryDecidableEq direction pivot r.lowLine assignmentPoint
    letI : Fintype (algebraicQuerySlot F l 0 H ⊕
      proximityQuerySlot direction pivot r.lowLine assignmentPoint) := inferInstance
    letI : DecidableEq (algebraicQuerySlot F l 0 H ⊕
      proximityQuerySlot direction pivot r.lowLine assignmentPoint) := inferInstance
    1 / (Fintype.card (algebraicQuerySlot F l 0 H ⊕
      proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) ≤
      explicitShortQueryDistance (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 assignmentPoint hinj hbits direction pivot edgeRule₀ edgeRule₁ hl nodes
        nextLayer gamma₀ gamma₁ r input proofLocal := by
  let : Fintype (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
    shortProximityQueryFintype direction pivot r.lowLine assignmentPoint hinj
  let : DecidableEq (algebraicQuerySlot F l 0 H) := shortAlgebraicQueryDecidableEq
  let : DecidableEq (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
    shortProximityQueryDecidableEq direction pivot r.lowLine assignmentPoint
  let : Fintype (algebraicQuerySlot F l 0 H ⊕
    proximityQuerySlot direction pivot r.lowLine assignmentPoint) := inferInstance
  let : DecidableEq (algebraicQuerySlot F l 0 H ⊕
    proximityQuerySlot direction pivot r.lowLine assignmentPoint) := inferInstance
  let : Nonempty (algebraicQuerySlot F l 0 H) :=
    ⟨Sum.inl (Sum.inl (⟨0, hl⟩, 0))⟩
  let : Nonempty (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
    ⟨Sum.inl 0⟩
  rcases exists_shortQueryAlgebraic_invalid_of_proofPosition
      assignmentPoint direction pivot hl nodes nextLayer gamma₀ gamma₁ r input proofLocal hdir
      p hbad with ⟨q, hq⟩
  let localWord : (algebraicQuerySlot F l 0 H ⊕
      proximityQuerySlot direction pivot r.lowLine assignmentPoint) → Fin (2 ^ answerBits) :=
    fun q => combineProof input proofLocal
      (shortQueryPositionOfRandom hl assignmentPoint direction pivot nodes nextLayer
        gamma₀ gamma₁ r q)
  have hq' : fieldSymbolDecode (F := F) (localWord (Sum.inl q)) = none := by
    simpa [localWord] using hq
  have hdist := shortQueryDistanceToAccept_ge_inv_card_of_invalid
    basis hh4 assignmentPoint hbits assignmentDegree constraintDegree degreeBound nodes direction pivot
      edgeRule₀ edgeRule₁ r
      localWord haccepted q hq'
  simpa [explicitShortQueryDistance, localWord] using hdist

set_option maxHeartbeats 8000000 in
theorem explicitShortQueryDistance_ge_inv_carrier_of_invalid
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {l H K f answerBits : ℕ} {assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (hl : 0 < l)
    (nodes : Fin H → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 H pivot)
    (input : Fin K → Fin (2 ^ answerBits))
    (proofLocal : Fin (proofOracleLength F l 1) → Fin (2 ^ answerBits))
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (p : Fin (proofOracleLength F l 1))
    (hbad : fieldSymbolDecode (F := F) (proofLocal p) = none) :
    (Fintype.card (algebraicQuerySlot F l 0 H) + 2 * Fintype.card F : ℝ)⁻¹ ≤
      explicitShortQueryDistance (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 assignmentPoint hinj hbits direction pivot edgeRule₀ edgeRule₁ hl nodes
        nextLayer gamma₀ gamma₁ r input proofLocal := by
  let : Fintype (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
    shortProximityQueryFintype direction pivot r.lowLine assignmentPoint hinj
  let : DecidableEq (algebraicQuerySlot F l 0 H) := shortAlgebraicQueryDecidableEq
  let : DecidableEq (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
    shortProximityQueryDecidableEq direction pivot r.lowLine assignmentPoint
  let : Fintype (algebraicQuerySlot F l 0 H ⊕
    proximityQuerySlot direction pivot r.lowLine assignmentPoint) := inferInstance
  let : DecidableEq (algebraicQuerySlot F l 0 H ⊕
    proximityQuerySlot direction pivot r.lowLine assignmentPoint) := inferInstance
  let hacc := shortQueryAccepts_nonempty basis hh4 assignmentPoint hbits
    assignmentDegree constraintDegree degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r hcard
  have hacc' : ∃ localView : (algebraicQuerySlot F l 0 H ⊕
      proximityQuerySlot direction pivot r.lowLine assignmentPoint) → Fin (2 ^ answerBits),
      shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
        degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r localView := by
    rcases hacc with ⟨localView, hlocal, _⟩
    exact ⟨localView, hlocal⟩
  have hdist := explicitShortQueryDistance_ge_inv_card_of_invalid
    basis hh4 assignmentPoint hinj hbits direction pivot edgeRule₀ edgeRule₁ hl nodes nextLayer
    gamma₀ gamma₁ r input proofLocal hdir hacc' p hbad
  have hcard_le := shortQuerySlotOfRandom_card_le assignmentPoint hinj direction pivot r
  have hprox_le :
      Fintype.card (proximityQuerySlot direction pivot r.lowLine assignmentPoint) ≤
        2 * Fintype.card F := by
    simpa [shortQuerySlotOfRandom, shortQuerySlot, Nat.card_eq_fintype_card] using hcard_le
  have hsum_le :
      Fintype.card (algebraicQuerySlot F l 0 H) +
          Fintype.card (proximityQuerySlot direction pivot r.lowLine assignmentPoint) ≤
        Fintype.card (algebraicQuerySlot F l 0 H) + 2 * Fintype.card F :=
    Nat.add_le_add_left hprox_le _
  have hcard_le' :
      (Fintype.card (algebraicQuerySlot F l 0 H ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) ≤
      (Fintype.card (algebraicQuerySlot F l 0 H) + 2 * Fintype.card F : ℕ) := by
    simpa only [Fintype.card_sum] using (show
      ((Fintype.card (algebraicQuerySlot F l 0 H) +
        Fintype.card (proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℕ) : ℝ) ≤
        (Fintype.card (algebraicQuerySlot F l 0 H) + 2 * Fintype.card F : ℕ) by
      exact_mod_cast hsum_le)
  have hden_pos :
      0 < (Fintype.card (algebraicQuerySlot F l 0 H ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) := by
    exact_mod_cast (Fintype.card_pos :
      0 < Fintype.card (algebraicQuerySlot F l 0 H ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint))
  have hbound_pos : 0 <
      (Fintype.card (algebraicQuerySlot F l 0 H) + 2 * Fintype.card F : ℝ) := by
    positivity
  have hinv :
      (Fintype.card (algebraicQuerySlot F l 0 H) + 2 * Fintype.card F : ℝ)⁻¹ ≤
        1 / (Fintype.card (algebraicQuerySlot F l 0 H ⊕
          proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) := by
    have hfrac :
        (1 : ℝ) /
            ((Fintype.card (algebraicQuerySlot F l 0 H) : ℝ) +
              2 * Fintype.card F) ≤
          1 / (Fintype.card (algebraicQuerySlot F l 0 H ⊕
            proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) := by
      apply (div_le_div_iff₀ hbound_pos hden_pos).2
      simpa using hcard_le'
    simpa [Nat.cast_add, Nat.cast_mul, div_eq_mul_inv] using hfrac
  exact hinv.trans (by simpa using hdist)

set_option maxHeartbeats 8000000 in
theorem explicitShortQueryDistance_avg_ge_inv_carrier_of_invalid
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {l H K f answerBits : ℕ} {assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (hl : 0 < l)
    (nodes : Fin H → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r₀ : AlgebraicTestRandom F Y l 0 H pivot)
    (input : Fin K → Fin (2 ^ answerBits))
    (proofLocal : Fin (proofOracleLength F l 1) → Fin (2 ^ answerBits))
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (p : Fin (proofOracleLength F l 1))
    (hbad : fieldSymbolDecode (F := F) (proofLocal p) = none) :
    (Fintype.card (algebraicQuerySlot F l 0 H) + 2 * Fintype.card F : ℝ)⁻¹ ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y l 0 H pivot =>
        explicitShortQueryDistance (assignmentDegree := assignmentDegree)
          (constraintDegree := constraintDegree) (degreeBound := degreeBound)
          basis hh4 assignmentPoint hinj hbits direction pivot edgeRule₀ edgeRule₁ hl nodes
          nextLayer gamma₀ gamma₁ r input proofLocal) := by
  let : Nonempty (AlgebraicTestRandom F Y l 0 H pivot) := ⟨r₀⟩
  let carrierBound : ℝ :=
    (Fintype.card (algebraicQuerySlot F l 0 H) + 2 * Fintype.card F : ℕ)⁻¹
  have hpoint : ∀ r : AlgebraicTestRandom F Y l 0 H pivot,
      carrierBound ≤ explicitShortQueryDistance (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 assignmentPoint hinj hbits direction pivot edgeRule₀ edgeRule₁ hl nodes
        nextLayer gamma₀ gamma₁ r input proofLocal := by
    intro r
    simpa [carrierBound] using
      (explicitShortQueryDistance_ge_inv_carrier_of_invalid
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 assignmentPoint hinj hbits direction pivot
        edgeRule₀ edgeRule₁ hl nodes nextLayer gamma₀ gamma₁ r input proofLocal hcard hdir p hbad)
  calc
    (Fintype.card (algebraicQuerySlot F l 0 H) + 2 * Fintype.card F : ℝ)⁻¹ =
        Probability.avg (fun _ : AlgebraicTestRandom F Y l 0 H pivot => carrierBound) := by
      rw [Probability.avg_const]
      simp [carrierBound, Nat.cast_add, Nat.cast_mul]
    _ ≤ Probability.avg (fun r : AlgebraicTestRandom F Y l 0 H pivot =>
        explicitShortQueryDistance (assignmentDegree := assignmentDegree)
          (constraintDegree := constraintDegree) (degreeBound := degreeBound)
          basis hh4 assignmentPoint hinj hbits direction pivot edgeRule₀ edgeRule₁ hl nodes
          nextLayer gamma₀ gamma₁ r input proofLocal) :=
      Probability.avg_le_avg hpoint

set_option maxHeartbeats 8000000 in
theorem explicitShortQueryDistance_avg_ge_inv_carrier_of_invalid_projected
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    {L l Hout Hin K f answerBits : ℕ}
    {assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (hl : 0 < l)
    (nodes : Fin Hin → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r₀ : AlgebraicTestRandom F Y L 0 Hout pivot)
    (project : AlgebraicTestRandom F Y L 0 Hout pivot →
      AlgebraicTestRandom F Y l 0 Hin pivot)
    (input : Fin K → Fin (2 ^ answerBits))
    (proofLocal : Fin (proofOracleLength F l 1) → Fin (2 ^ answerBits))
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (p : Fin (proofOracleLength F l 1))
    (hbad : fieldSymbolDecode (F := F) (proofLocal p) = none) :
    (Fintype.card (algebraicQuerySlot F l 0 Hin) + 2 * Fintype.card F : ℝ)⁻¹ ≤
      Probability.avg (fun R : AlgebraicTestRandom F Y L 0 Hout pivot =>
        explicitShortQueryDistance (assignmentDegree := assignmentDegree)
          (constraintDegree := constraintDegree) (degreeBound := degreeBound)
          basis hh4 assignmentPoint hinj hbits direction pivot edgeRule₀ edgeRule₁ hl nodes
          nextLayer gamma₀ gamma₁ (project R) input proofLocal) := by
  let : Nonempty (AlgebraicTestRandom F Y L 0 Hout pivot) := ⟨r₀⟩
  let carrierBound : ℝ :=
    (Fintype.card (algebraicQuerySlot F l 0 Hin) + 2 * Fintype.card F : ℕ)⁻¹
  have hpoint : ∀ R : AlgebraicTestRandom F Y L 0 Hout pivot,
      carrierBound ≤ explicitShortQueryDistance (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 assignmentPoint hinj hbits direction pivot edgeRule₀ edgeRule₁ hl nodes
        nextLayer gamma₀ gamma₁ (project R) input proofLocal := by
    intro R
    simpa [carrierBound] using
      (explicitShortQueryDistance_ge_inv_carrier_of_invalid
        (H := Hin) (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 assignmentPoint hinj hbits direction pivot
        edgeRule₀ edgeRule₁ hl nodes nextLayer gamma₀ gamma₁ (project R) input proofLocal hcard
        hdir p hbad)
  calc
    (Fintype.card (algebraicQuerySlot F l 0 Hin) + 2 * Fintype.card F : ℝ)⁻¹ =
        Probability.avg (fun _ : AlgebraicTestRandom F Y L 0 Hout pivot => carrierBound) := by
      rw [Probability.avg_const]
      simp [carrierBound, Nat.cast_add, Nat.cast_mul]
    _ ≤ Probability.avg (fun R : AlgebraicTestRandom F Y L 0 Hout pivot =>
        explicitShortQueryDistance (assignmentDegree := assignmentDegree)
          (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 assignmentPoint hinj hbits direction pivot edgeRule₀ edgeRule₁ hl nodes
        nextLayer gamma₀ gamma₁ (project R) input proofLocal) :=
      Probability.avg_le_avg hpoint

/-- The weighted sum of the distances of the two parts of the local view: the algebraic part to the
`algebraicTestBinaryAccepts` code and the Proximity part to the `structuredProximityAccepts` code,
each weighted by its share of the carrier. `explicitShortQueryDistance_eq_weighted` identifies it
with `explicitShortQueryDistance`. -/
noncomputable def explicitShortQueryWeightedDistance
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {l H K f answerBits : ℕ} {assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (hl : 0 < l)
    (nodes : Fin H → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 H pivot)
    (input : Fin K → Fin (2 ^ answerBits))
    (proofLocal : Fin (proofOracleLength F l 1) → Fin (2 ^ answerBits)) : ℝ := by
  letI : Fintype (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
    shortProximityQueryFintype direction pivot r.lowLine assignmentPoint hinj
  letI : DecidableEq (algebraicQuerySlot F l 0 H) := shortAlgebraicQueryDecidableEq
  letI : DecidableEq (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
    shortProximityQueryDecidableEq direction pivot r.lowLine assignmentPoint
  letI : Fintype (algebraicQuerySlot F l 0 H ⊕
    proximityQuerySlot direction pivot r.lowLine assignmentPoint) := inferInstance
  letI : DecidableEq (algebraicQuerySlot F l 0 H ⊕
    proximityQuerySlot direction pivot r.lowLine assignmentPoint) := inferInstance
  letI : Nonempty (algebraicQuerySlot F l 0 H) :=
    ⟨Sum.inl (Sum.inl (⟨0, hl⟩, 0))⟩
  letI : Nonempty (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
    ⟨Sum.inl 0⟩
  let localWord : (algebraicQuerySlot F l 0 H ⊕
      proximityQuerySlot direction pivot r.lowLine assignmentPoint) → Fin (2 ^ answerBits) :=
    fun q => combineProof input proofLocal
      (shortQueryPositionOfRandom hl assignmentPoint direction pivot nodes nextLayer
        gamma₀ gamma₁ r q)
  exact (Fintype.card (algebraicQuerySlot F l 0 H) : ℝ) /
      (Fintype.card (algebraicQuerySlot F l 0 H ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
    distanceToCode
      {view : algebraicQuerySlot F l 0 H → Fin (2 ^ answerBits) |
        algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree
          nodes edgeRule₀ edgeRule₁ r view}
      (fun q => localWord (Sum.inl q)) +
    (Fintype.card (proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) /
      (Fintype.card (algebraicQuerySlot F l 0 H ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
    distanceToCode
      {view : proximityQuerySlot direction pivot r.lowLine assignmentPoint →
          Fin (2 ^ answerBits) |
        structuredProximityAccepts basis hh4 assignmentPoint hbits degreeBound
          direction pivot r.lowLine view}
        (fun q => localWord (Sum.inr q))

theorem explicitShortQueryWeightedDistance_eq_of_fullWord
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {l H K f answerBits : ℕ} {assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (hl : 0 < l)
    (nodes : Fin H → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 H pivot)
    (word : Fin (K + proofOracleLength F l 1) → Fin (2 ^ answerBits)) :
    letI : Fintype (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
      shortProximityQueryFintype direction pivot r.lowLine assignmentPoint hinj
    letI : DecidableEq (algebraicQuerySlot F l 0 H) := shortAlgebraicQueryDecidableEq
    letI : DecidableEq (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
      shortProximityQueryDecidableEq direction pivot r.lowLine assignmentPoint
    letI : Fintype (algebraicQuerySlot F l 0 H ⊕
      proximityQuerySlot direction pivot r.lowLine assignmentPoint) := inferInstance
    letI : DecidableEq (algebraicQuerySlot F l 0 H ⊕
      proximityQuerySlot direction pivot r.lowLine assignmentPoint) := inferInstance
    explicitShortQueryWeightedDistance (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 assignmentPoint hinj hbits direction pivot edgeRule₀ edgeRule₁ hl nodes
        nextLayer gamma₀ gamma₁ r
        (fun i => word (Fin.castAdd (proofOracleLength F l 1) i))
        (fun j => word (Fin.natAdd K j)) =
      (Fintype.card (algebraicQuerySlot F l 0 H) : ℝ) /
          (Fintype.card (algebraicQuerySlot F l 0 H ⊕
            proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
        distanceToCode
          {view : algebraicQuerySlot F l 0 H → Fin (2 ^ answerBits) |
            algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree
              nodes edgeRule₀ edgeRule₁ r view}
          (fun q => word (shortQueryPositionOfRandom hl assignmentPoint direction pivot
            nodes nextLayer gamma₀ gamma₁ r (Sum.inl q))) +
      (Fintype.card (proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) /
          (Fintype.card (algebraicQuerySlot F l 0 H ⊕
            proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
        distanceToCode
          {view : proximityQuerySlot direction pivot r.lowLine assignmentPoint →
              Fin (2 ^ answerBits) |
            structuredProximityAccepts basis hh4 assignmentPoint hbits degreeBound
              direction pivot r.lowLine view}
          (fun q => word (shortQueryPositionOfRandom (n := 0) hl assignmentPoint
            direction pivot nodes nextLayer gamma₀ gamma₁ r
            (Sum.inr q : algebraicQuerySlot F l 0 H ⊕
              proximityQuerySlot direction pivot r.lowLine assignmentPoint))) := by
  let : Fintype (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
    shortProximityQueryFintype direction pivot r.lowLine assignmentPoint hinj
  let : DecidableEq (algebraicQuerySlot F l 0 H) := shortAlgebraicQueryDecidableEq
  let : DecidableEq (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
    shortProximityQueryDecidableEq direction pivot r.lowLine assignmentPoint
  let : Fintype (algebraicQuerySlot F l 0 H ⊕
    proximityQuerySlot direction pivot r.lowLine assignmentPoint) := inferInstance
  let : DecidableEq (algebraicQuerySlot F l 0 H ⊕
    proximityQuerySlot direction pivot r.lowLine assignmentPoint) := inferInstance
  let : Nonempty (algebraicQuerySlot F l 0 H) :=
    ⟨Sum.inl (Sum.inl (⟨0, hl⟩, 0))⟩
  let : Nonempty (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
    ⟨Sum.inl 0⟩
  have hsplit := combineProof_split_fullWord word
  simp [explicitShortQueryWeightedDistance, hsplit]

theorem explicitShortQueryDistance_eq_weighted
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {l H K f answerBits : ℕ} {assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (hl : 0 < l)
    (nodes : Fin H → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 H pivot)
    (input : Fin K → Fin (2 ^ answerBits))
    (proofLocal : Fin (proofOracleLength F l 1) → Fin (2 ^ answerBits))
    (hcard : Fintype.card F ≤ 2 ^ answerBits) :
    explicitShortQueryDistance (H := H) (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 assignmentPoint hinj hbits direction pivot edgeRule₀ edgeRule₁ hl nodes
        nextLayer gamma₀ gamma₁ r input proofLocal =
      explicitShortQueryWeightedDistance (H := H) (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 assignmentPoint hinj hbits direction pivot edgeRule₀ edgeRule₁ hl nodes
        nextLayer gamma₀ gamma₁ r input proofLocal := by
  let : Fintype (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
    shortProximityQueryFintype direction pivot r.lowLine assignmentPoint hinj
  let : DecidableEq (algebraicQuerySlot F l 0 H) := shortAlgebraicQueryDecidableEq
  let : DecidableEq (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
    shortProximityQueryDecidableEq direction pivot r.lowLine assignmentPoint
  let : Fintype (algebraicQuerySlot F l 0 H ⊕
    proximityQuerySlot direction pivot r.lowLine assignmentPoint) := inferInstance
  let : DecidableEq (algebraicQuerySlot F l 0 H ⊕
    proximityQuerySlot direction pivot r.lowLine assignmentPoint) := inferInstance
  let : Nonempty (algebraicQuerySlot F l 0 H) :=
    ⟨Sum.inl (Sum.inl (⟨0, hl⟩, 0))⟩
  let : Nonempty (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
    ⟨Sum.inl 0⟩
  simpa [explicitShortQueryDistance, explicitShortQueryWeightedDistance] using
    (shortQueryDistanceToAccept_eq_weighted
      (r := r) (basis := basis) (hh4 := hh4)
      (assignmentPoint := assignmentPoint) (hbits := hbits)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) (direction := direction) (pivot := pivot)
      (edgeRule₀ := edgeRule₀) (edgeRule₁ := edgeRule₁)
      (proof := fun q => combineProof input proofLocal
        (shortQueryPositionOfRandom hl assignmentPoint direction pivot nodes nextLayer
          gamma₀ gamma₁ r q))
      (haccepted := by
        rcases shortQueryAccepts_nonempty basis hh4 assignmentPoint hbits assignmentDegree
            constraintDegree degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r hcard with
          ⟨localView, hlocal, _⟩
        exact ⟨localView, hlocal⟩))

set_option maxHeartbeats 8000000 in
/-- If the proof encodes valid field tables (`hencode`) and some assignment or constraint table
is `8ε`-far from degree-bounded polynomials, then `|F| · 8ε` is at most the carrier size times
the average of `explicitShortQueryDistance` over the projected randomness. -/
theorem lowDegreeAlternative_valid_shortQueryDistance_avg_ge_explicit
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    [Algebra (ZMod 2) F]
    {L l Hout Hin K f answerBits : ℕ} {assignmentDegree constraintDegree degreeBound : ℕ}
    {ε : ℝ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (hL : 0 < L)
    (hl : 0 < l)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (nodes : Fin Hin → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r₀ : AlgebraicTestRandom F Y l 0 Hin pivot)
    (project : AlgebraicTestRandom F Y L 0 Hout pivot →
      AlgebraicTestRandom F Y l 0 Hin pivot)
    (hproject : ∀ R, (project R).lowLine = R.lowLine)
    (input : Fin K → Fin (2 ^ answerBits))
    (proofLocal : Fin (proofOracleLength F l 1) → Fin (2 ^ answerBits))
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hencode : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        proofLocal (proofOraclePosition x s))
    (hbranch :
      (∃ i,
        (8 * ε : ℝ) ≤
          distanceToCode
            {v : (Fin 1 → F) → F |
              ∃ Q : MvPolynomial (Fin 1) F,
                Q.totalDegree ≤ assignmentDegree ∧
                  v = fun x => MvPolynomial.eval x Q} (assignment i)) ∨
      (∃ i j b,
        (8 * ε : ℝ) ≤
          distanceToCode
            {v : (Fin 1 → F) → F |
              ∃ Q : MvPolynomial (Fin 1) F,
                Q.totalDegree ≤ constraintDegree ∧
                  v = fun x => MvPolynomial.eval x Q} (constraint i j b))) :
    (Fintype.card F : ℝ) * (8 * ε) ≤
      ((Fintype.card (algebraicQuerySlot F l 0 Hin) + 2 * Fintype.card F : ℕ) : ℝ) *
        Probability.avg (fun R : AlgebraicTestRandom F Y L 0 Hout pivot => explicitShortQueryDistance
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 assignmentPoint hinj hbits direction pivot
          edgeRule₀ edgeRule₁ hl nodes nextLayer gamma₀ gamma₁ (project R)
          input proofLocal) := by
  classical
  let lowDistance : AlgebraicTestRandom F Y L 0 Hout pivot → ℝ := fun R =>
    distanceToCode
      {view : lowDegreeQuerySlot F l 1 → F |
        algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
      (fun q : lowDegreeQuerySlot F l 1 =>
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ (project R) (Sum.inl q))
  have hlow : (Fintype.card F : ℝ) * (8 * ε) ≤
      (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) * Probability.avg lowDistance := by
    simpa [lowDistance] using
      (lowDegreeAlternative_projected_lowDegreeFieldDistance_avg_ge
        hL hl direction pivot hdir assignment constraint nodes nextLayer gamma₀ gamma₁ r₀
          project hproject hbranch)
  let shortDistance : AlgebraicTestRandom F Y L 0 Hout pivot → ℝ := fun R =>
    explicitShortQueryDistance (assignmentDegree := assignmentDegree)
      (constraintDegree := constraintDegree) (degreeBound := degreeBound) basis hh4
      assignmentPoint hinj hbits direction pivot edgeRule₀ edgeRule₁ hl nodes nextLayer gamma₀
      gamma₁ (project R) input proofLocal
  have hpoint : ∀ R : AlgebraicTestRandom F Y L 0 Hout pivot,
      (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) * lowDistance R ≤
        ((Fintype.card (algebraicQuerySlot F l 0 Hin) + 2 * Fintype.card F : ℕ) : ℝ) *
          shortDistance R := by
    intro R
    let r' := project R
    let : Fintype (proximityQuerySlot direction pivot r'.lowLine assignmentPoint) :=
      shortProximityQueryFintype direction pivot r'.lowLine assignmentPoint hinj
    let : DecidableEq (algebraicQuerySlot F l 0 Hin) := shortAlgebraicQueryDecidableEq
    let : DecidableEq (proximityQuerySlot direction pivot r'.lowLine assignmentPoint) :=
      shortProximityQueryDecidableEq direction pivot r'.lowLine assignmentPoint
    let : Fintype (algebraicQuerySlot F l 0 Hin ⊕
      proximityQuerySlot direction pivot r'.lowLine assignmentPoint) := inferInstance
    let : DecidableEq (algebraicQuerySlot F l 0 Hin ⊕
      proximityQuerySlot direction pivot r'.lowLine assignmentPoint) := inferInstance
    let : Nonempty (algebraicQuerySlot F l 0 Hin) :=
      ⟨Sum.inl (Sum.inl (⟨0, hl⟩, 0))⟩
    let : Nonempty (proximityQuerySlot direction pivot r'.lowLine assignmentPoint) :=
      ⟨Sum.inl 0⟩
    let fieldView : algebraicQuerySlot F l 0 Hin → F := fun q =>
      algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
        gamma₀ gamma₁ r' q
    let localWord : (algebraicQuerySlot F l 0 Hin ⊕
        proximityQuerySlot direction pivot r'.lowLine assignmentPoint) →
        Fin (2 ^ answerBits) := fun q =>
      combineProof input proofLocal
        (shortQueryPositionOfRandom hl assignmentPoint direction pivot nodes nextLayer
          gamma₀ gamma₁ r' q)
    have hdecode : ∀ q, fieldSymbolDecode (F := F) (localWord (Sum.inl q)) =
        some (fieldView q) := by
      intro q
      have hcanonical := shortQueryCanonicalReadback_algebraic_of_unbundled
        hcard hl assignmentPoint direction pivot nodes nextLayer gamma₀ gamma₁
          assignment constraint input proofLocal hencode r' q
      simpa [localWord, fieldView, combineProof, shortQueryPositionOfRandom] using hcanonical
    have hlocal := lowDegreeMass_le_carrier_mul_shortDistance_of_valid
        (H := Hin) (l := l) (K := K) (f := f) (answerBits := answerBits)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 assignmentPoint hinj hbits direction pivot
        edgeRule₀ edgeRule₁ hl nodes r' fieldView
        localWord hcard hdecode
    simpa [shortDistance, explicitShortQueryDistance, lowDistance, r', fieldView, localWord,
      combineProof, shortQueryPositionOfRandom] using hlocal
  have havg : (Fintype.card F : ℝ) * (8 * ε) ≤
      ((Fintype.card (algebraicQuerySlot F l 0 Hin) + 2 * Fintype.card F : ℕ) : ℝ) *
        Probability.avg shortDistance := by
    calc
      (Fintype.card F : ℝ) * (8 * ε) ≤
          (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) * Probability.avg lowDistance := hlow
      _ = Probability.avg (fun R =>
          (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) * lowDistance R) := by
        rw [Probability.avg_mul_left]
      _ ≤ Probability.avg (fun R =>
          ((Fintype.card (algebraicQuerySlot F l 0 Hin) + 2 * Fintype.card F : ℕ) : ℝ) *
            shortDistance R) := Probability.avg_le_avg hpoint
      _ = ((Fintype.card (algebraicQuerySlot F l 0 Hin) + 2 * Fintype.card F : ℕ) : ℝ) *
          Probability.avg shortDistance := by
        rw [Probability.avg_mul_left]
  simpa [shortDistance] using havg

set_option maxHeartbeats 8000000 in
/-- `lowDegreeAlternative_valid_shortQueryDistance_avg_ge_explicit` for the weighted distance
`explicitShortQueryWeightedDistance`. -/
theorem lowDegreeAlternative_valid_shortQueryWeightedDistance_avg_ge_explicit
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    [Algebra (ZMod 2) F]
    {L l Hout Hin K f answerBits : ℕ} {assignmentDegree constraintDegree degreeBound : ℕ}
    {ε : ℝ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (hL : 0 < L)
    (hl : 0 < l)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (nodes : Fin Hin → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r₀ : AlgebraicTestRandom F Y l 0 Hin pivot)
    (project : AlgebraicTestRandom F Y L 0 Hout pivot →
      AlgebraicTestRandom F Y l 0 Hin pivot)
    (hproject : ∀ R, (project R).lowLine = R.lowLine)
    (input : Fin K → Fin (2 ^ answerBits))
    (proofLocal : Fin (proofOracleLength F l 1) → Fin (2 ^ answerBits))
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hencode : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        proofLocal (proofOraclePosition x s))
    (hbranch :
      (∃ i,
        (8 * ε : ℝ) ≤
          distanceToCode
            {v : (Fin 1 → F) → F |
              ∃ Q : MvPolynomial (Fin 1) F,
                Q.totalDegree ≤ assignmentDegree ∧
                  v = fun x => MvPolynomial.eval x Q} (assignment i)) ∨
      (∃ i j b,
        (8 * ε : ℝ) ≤
          distanceToCode
            {v : (Fin 1 → F) → F |
              ∃ Q : MvPolynomial (Fin 1) F,
                Q.totalDegree ≤ constraintDegree ∧
                  v = fun x => MvPolynomial.eval x Q} (constraint i j b))) :
    (Fintype.card F : ℝ) * (8 * ε) ≤
      ((Fintype.card (algebraicQuerySlot F l 0 Hin) + 2 * Fintype.card F : ℕ) : ℝ) *
        Probability.avg (fun R : AlgebraicTestRandom F Y L 0 Hout pivot => explicitShortQueryWeightedDistance
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 assignmentPoint hinj hbits direction pivot
          edgeRule₀ edgeRule₁ hl nodes nextLayer gamma₀ gamma₁ (project R)
          input proofLocal) := by
  have hfull := lowDegreeAlternative_valid_shortQueryDistance_avg_ge_explicit
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 assignmentPoint hinj hbits direction pivot
    edgeRule₀ edgeRule₁ hL hl hdir assignment constraint nodes nextLayer gamma₀ gamma₁ r₀ project
    hproject input proofLocal hcard hencode hbranch
  have hrewrite :
      Probability.avg (fun R => explicitShortQueryDistance
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 assignmentPoint hinj hbits direction pivot
        edgeRule₀ edgeRule₁ hl nodes nextLayer gamma₀ gamma₁ (project R)
        input proofLocal) =
        Probability.avg (fun R => explicitShortQueryWeightedDistance
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 assignmentPoint hinj hbits direction pivot
          edgeRule₀ edgeRule₁ hl nodes nextLayer gamma₀ gamma₁ (project R)
          input proofLocal) := by
    apply Probability.avg_eq_of_const
    intro R
    exact explicitShortQueryDistance_eq_weighted
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 assignmentPoint hinj hbits direction pivot
      edgeRule₀ edgeRule₁ hl nodes nextLayer gamma₀ gamma₁ (project R)
      input proofLocal hcard
  calc
    (Fintype.card F : ℝ) * (8 * ε) ≤
        ((Fintype.card (algebraicQuerySlot F l 0 Hin) + 2 * Fintype.card F : ℕ) : ℝ) *
          Probability.avg (fun R => explicitShortQueryDistance
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 assignmentPoint hinj hbits direction pivot
            edgeRule₀ edgeRule₁ hl nodes nextLayer gamma₀ gamma₁ (project R)
            input proofLocal) := hfull
    _ = ((Fintype.card (algebraicQuerySlot F l 0 Hin) + 2 * Fintype.card F : ℕ) : ℝ) *
          Probability.avg (fun R => explicitShortQueryWeightedDistance
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 assignmentPoint hinj hbits direction pivot
            edgeRule₀ edgeRule₁ hl nodes nextLayer gamma₀ gamma₁ (project R)
            input proofLocal) := by
      rw [hrewrite]

end

end
end PCP.BGHSV04
