import PCP.ABSSW.Algorithm8.Corrected.Queries

/-!
# Whole-tape binary proof queries of corrected Algorithm 8

This leaf lifts ZERO's derived Line-4 and Line-5 words back to the two
received degree-three coordinates used by their self-correctors.
-/

namespace PCP.ABSSW

noncomputable section

variable {F : Type*} [Field F]

/-- The literal proof positions needed for one validity ZERO coordinate. -/
noncomputable def algorithm8ValidityTraceLift {m m1 c t : ℕ}
    [Algebra (ZMod 2) F] (basis : Module.Basis (Fin t) (ZMod 2) F)
    (R : DegreeHadamardQuery t 3) (q : ZeroGridQueryCoordinate (F := F) m m1 c t 1) :
    Finset (Algorithm8CorrectedProofIndex (F := F) m m1 c t) := by
  letI : DecidableEq (Algorithm8CorrectedProofIndex (F := F) m m1 c t) :=
    Classical.decEq _
  exact match q with
    | Sum.inl q =>
        {Sum.inl (q.1, algorithm8ValidityLiftQuery basis q.2 + R), Sum.inl (q.1, R)}
    | Sum.inr (Sum.inl q) => {Sum.inr (Sum.inr (Sum.inl q))}
    | Sum.inr (Sum.inr q) => {Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))}

/-- The underlying binary proof positions read by Algorithm 8's validity
ZERO call, after expanding every Line-4 self-correction into two received
colour-table reads. -/
noncomputable def algorithm8CorrectedValidityProofTrace {m m1 c t : ℕ}
    [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (R : DegreeHadamardQuery t 3)
    (a : Fin m → F) (L : HomogeneousHadamardQuery t)
    (s : WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :
    Finset (Algorithm8CorrectedProofIndex (F := F) m m1 c t) := by
  letI : DecidableEq (Algorithm8CorrectedProofIndex (F := F) m m1 c t) :=
    Classical.decEq _
  exact (zeroGridQueryTrace (zeroGridVanishingEvaluationMap H) basis zeta (by omega)
    a L s).biUnion (algorithm8ValidityTraceLift basis R)

/-- The validity ZERO call reads at most `12*c + 46` actual proof bits. -/
theorem algorithm8CorrectedValidityProofTrace_card_le {m m1 c t : ℕ}
    [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (R : DegreeHadamardQuery t 3)
    (a : Fin m → F) (L : HomogeneousHadamardQuery t)
    (s : WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :
    (algorithm8CorrectedValidityProofTrace H basis zeta R a L s).card ≤ 12 * c + 46 := by
  let : DecidableEq (Algorithm8CorrectedProofIndex (F := F) m m1 c t) :=
    Classical.decEq _
  let rawTrace := zeroGridQueryTrace (zeroGridVanishingEvaluationMap H) basis zeta (by omega)
    a L s
  change (rawTrace.biUnion (algorithm8ValidityTraceLift basis R)).card ≤ 12 * c + 46
  have hraw : rawTrace.card ≤ 6 * c + 23 := by
    dsimp [rawTrace]
    exact (zeroGridQueryTrace_card_le (zeroGridVanishingEvaluationMap H)
      basis zeta (by omega) a L s).trans (by omega)
  calc
    (rawTrace.biUnion (algorithm8ValidityTraceLift basis R)).card ≤
        ∑ q ∈ rawTrace, (algorithm8ValidityTraceLift basis R q).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ rawTrace, 2 := by
      gcongr with q hq
      cases q with
      | inl q => exact Finset.card_insert_le _ _ |>.trans (by simp)
      | inr q =>
        cases q with
        | inl q => simp [algorithm8ValidityTraceLift]
        | inr q => simp [algorithm8ValidityTraceLift]
    _ = 2 * rawTrace.card := by simp [Nat.mul_comm]
    _ ≤ 2 * (6 * c + 23) := Nat.mul_le_mul_left _ hraw
    _ = 12 * c + 46 := by omega

/-- The literal proof positions needed for one properness ZERO coordinate. -/
noncomputable def algorithm8PropernessTraceLift {m m1 c t : ℕ}
    [Algebra (ZMod 2) F] (basis : Module.Basis (Fin t) (ZMod 2) F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F) (R : DegreeHadamardQuery t 3)
    (q : ZeroGridQueryCoordinate (F := F) (m + m) m1 c t 1) :
    Finset (Algorithm8CorrectedProofIndex (F := F) m m1 c t) := by
  letI : DecidableEq (Algorithm8CorrectedProofIndex (F := F) m m1 c t) :=
    Classical.decEq _
  exact match q with
    | Sum.inl q =>
        {Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
            (q.1, algorithm8PropernessAffineLiftQuery basis edgeIndicator q.1 q.2 + R))))),
          Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q.1, R)))))}
    | Sum.inr (Sum.inl q) =>
        {Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))))}
    | Sum.inr (Sum.inr q) =>
        {Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q))))))}

/-- The underlying binary proof positions read by Algorithm 8's properness
ZERO call, after expanding every Line-5 self-correction into two received
colour-difference reads. -/
noncomputable def algorithm8CorrectedPropernessProofTrace {m m1 c t : ℕ}
    [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (R : DegreeHadamardQuery t 3)
    (a : Fin (m + m) → F) (L : HomogeneousHadamardQuery t)
    (s : WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :
    Finset (Algorithm8CorrectedProofIndex (F := F) m m1 c t) := by
  letI : DecidableEq (Algorithm8CorrectedProofIndex (F := F) m m1 c t) :=
    Classical.decEq _
  exact (zeroGridQueryTrace (zeroGridVanishingEvaluationMap H) basis zeta (by omega)
    a L s).biUnion (algorithm8PropernessTraceLift basis edgeIndicator R)

/-- The properness ZERO call reads at most `12*c + 46` actual proof bits. -/
theorem algorithm8CorrectedPropernessProofTrace_card_le {m m1 c t : ℕ}
    [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (R : DegreeHadamardQuery t 3)
    (a : Fin (m + m) → F) (L : HomogeneousHadamardQuery t)
    (s : WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :
    (algorithm8CorrectedPropernessProofTrace H basis zeta edgeIndicator R a L s).card ≤
      12 * c + 46 := by
  let : DecidableEq (Algorithm8CorrectedProofIndex (F := F) m m1 c t) :=
    Classical.decEq _
  let rawTrace := zeroGridQueryTrace (zeroGridVanishingEvaluationMap H) basis zeta (by omega)
    a L s
  let lift := algorithm8PropernessTraceLift (m1 := m1) (c := c) basis edgeIndicator R
  change (rawTrace.biUnion lift).card ≤ 12 * c + 46
  have hraw : rawTrace.card ≤ 6 * c + 23 := by
    dsimp [rawTrace]
    exact (zeroGridQueryTrace_card_le (zeroGridVanishingEvaluationMap H)
      basis zeta (by omega) a L s).trans (by omega)
  calc
    (rawTrace.biUnion lift).card ≤ ∑ q ∈ rawTrace, (lift q).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ rawTrace, 2 := by
      gcongr with q hq
      cases q with
      | inl q => exact Finset.card_insert_le _ _ |>.trans (by simp)
      | inr q =>
        cases q with
        | inl q => simp [lift, algorithm8PropernessTraceLift]
        | inr q => simp [lift, algorithm8PropernessTraceLift]
    _ = 2 * rawTrace.card := by simp [Nat.mul_comm]
    _ ≤ 2 * (6 * c + 23) := Nat.mul_le_mul_left _ hraw
    _ = 12 * c + 46 := by omega

end

end PCP.ABSSW
