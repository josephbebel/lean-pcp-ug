import PCP.ABSSW.Algorithm8.Corrected.Queries

/-!
# Symbolic ZERO accesses of the literal corrected verifier

The symbolic carrier avoids elaborating membership in a nested disjoint-union
proof index.  Its evaluation map is the literal binary proof coordinate read
by the verifier.
-/

namespace PCP.ABSSW

noncomputable section

variable {F : Type*} [Field F]

/-- One elementary binary-proof access made while executing Algorithm 8's
first ZERO call. -/
inductive Algorithm8CorrectedValidityAccess (m m1 c t : ℕ) where
  | shift : (Fin m → F) × DegreeHadamardQuery t 1 → Algorithm8CorrectedValidityAccess m m1 c t
  | residual : (Fin m → F) × DegreeHadamardQuery t 1 → Algorithm8CorrectedValidityAccess m m1 c t
  | certificate : (Fin (m + m) → F) × DegreeHadamardQuery t 1 →
      Algorithm8CorrectedValidityAccess m m1 c t
  | certificateLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) ×
      ((Fin c × Fin m1 → F) × DegreeHadamardQuery t 1) →
      Algorithm8CorrectedValidityAccess m m1 c t

/-- The actual binary coordinate selected by a symbolic validity access. -/
def Algorithm8CorrectedValidityAccess.eval {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) :
    Algorithm8CorrectedValidityAccess (F := F) m m1 c t → DegreeHadamardQuery t 3 →
      Algorithm8CorrectedProofIndex (F := F) m m1 c t
  | .shift q => fun R => Sum.inl (q.1, algorithm8ValidityLiftQuery basis q.2 + R)
  | .residual q => fun R => Sum.inl (q.1, R)
  | .certificate q => fun _ => Sum.inr (Sum.inr (Sum.inl q))
  | .certificateLines q => fun _ => Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))

/-- The symbolic accesses performed by the first ZERO call on one fixed
sample.  A derived Line-4 query contributes its shift and residual accesses
as two separate constructors. -/
noncomputable def algorithm8CorrectedValidityAccessTrace {m m1 c t : ℕ}
    [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (a : Fin m → F) (L : HomogeneousHadamardQuery t)
    (s : WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :
    Finset (Algorithm8CorrectedValidityAccess (F := F) m m1 c t) := by
  classical
  exact (zeroGridQueryTrace (zeroGridVanishingEvaluationMap H) basis zeta (by omega)
    a L s).biUnion fun q =>
      match q with
      | Sum.inl q =>
          {Algorithm8CorrectedValidityAccess.shift q,
            Algorithm8CorrectedValidityAccess.residual q}
      | Sum.inr (Sum.inl q) => {Algorithm8CorrectedValidityAccess.certificate q}
      | Sum.inr (Sum.inr q) => {Algorithm8CorrectedValidityAccess.certificateLines q}

/-- Each raw ZERO coordinate produces at most two symbolic accesses. -/
theorem algorithm8CorrectedValidityAccessTrace_card_le {m m1 c t : ℕ}
    [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (a : Fin m → F) (L : HomogeneousHadamardQuery t)
    (s : WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :
    (algorithm8CorrectedValidityAccessTrace H basis zeta a L s).card ≤ 12 * c + 46 := by
  classical
  let rawTrace := zeroGridQueryTrace (zeroGridVanishingEvaluationMap H) basis zeta (by omega)
    a L s
  let lift : ZeroGridQueryCoordinate (F := F) m m1 c t 1 →
      Finset (Algorithm8CorrectedValidityAccess (F := F) m m1 c t) := fun q =>
    match q with
    | Sum.inl q => {Algorithm8CorrectedValidityAccess.shift q,
        Algorithm8CorrectedValidityAccess.residual q}
    | Sum.inr (Sum.inl q) => {Algorithm8CorrectedValidityAccess.certificate q}
    | Sum.inr (Sum.inr q) => {Algorithm8CorrectedValidityAccess.certificateLines q}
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
        | inl q => simp [lift]
        | inr q => simp [lift]
    _ = 2 * rawTrace.card := by simp [Nat.mul_comm]
    _ ≤ 2 * (6 * c + 23) := Nat.mul_le_mul_left _ hraw
    _ = 12 * c + 46 := by omega

end

end PCP.ABSSW
