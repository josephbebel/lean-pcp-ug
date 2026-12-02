import PCP.ABSSW.Algorithm8.Corrected.Basic

/-!
# Corrected Algorithm 8, Line 8

Line 8 of Algorithm 8 (Section 7 of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *A simple
algebraic proof of the PCP theorem*, ECCC TR26-134) checks `χ'(a, b) = χ(a) - χ(b)` at a random
homogeneous query `L`; it is the same in the printed and the corrected verifier. This file shows
that its failure probability over its own sample `(a, b, L)` is at most the rejection probability
of the corrected Algorithm 8 on its whole random tape, and that restricting a query error from
degree-one queries to homogeneous ones at most doubles it.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- For an event `E` on pairs of a point and a degree-three query, the probability of `E` over
homogeneous queries is at most twice its probability over degree-one queries (both lifted to
degree three), the point being uniform and independent in both. -/
theorem eventProb_homogeneousDegreeOneSlice_le_two_mul
    {A : Type*} [Fintype A] [Nonempty A] {t : ℕ}
    (E : A × DegreeHadamardQuery t 3 → Prop) :
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
    Probability.eventProb (fun p : A × HomogeneousHadamardQuery t =>
      E (p.1, homogeneousHadamardDegreeQuery (show 1 ≤ 3 by omega) p.2)) ≤
      2 * Probability.eventProb (fun p : A × DegreeHadamardQuery t 1 =>
        E (p.1, degreeHadamardQueryLift (show 1 ≤ 3 by omega) p.2)) := by
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  rw [Probability.eventProb_prod_eq_avg_right]
  calc
    Probability.avg (fun a : A => Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
        E (a, homogeneousHadamardDegreeQuery (show 1 ≤ 3 by omega) L))) ≤
        Probability.avg (fun a : A => 2 * Probability.eventProb (fun Q : DegreeHadamardQuery t 1 =>
          E (a, degreeHadamardQueryLift (show 1 ≤ 3 by omega) Q))) := by
      apply Probability.avg_le_avg
      intro a
      exact homogeneousHadamardDegreeQueryLift_eventProb_le_two_mul
        (show 1 ≤ 3 by omega) (fun Q => E (a, Q))
    _ = 2 * Probability.eventProb (fun p : A × DegreeHadamardQuery t 1 =>
        E (p.1, degreeHadamardQueryLift (show 1 ≤ 3 by omega) p.2)) := by
      rw [Probability.avg_mul_left, Probability.eventProb_prod_eq_avg_right]

/-- The coordinates of Algorithm 8's random tape other than Line 8's sample `(a, b, L)`. -/
abbrev Algorithm8Line8Residual (m m1 c t : ℕ) : Type _ :=
  DegreeHadamardQuery t 3 ×
    (zeroGridSample (F := F) m m1 c t 1 ×
      (NewLDTTestSample (F := F) m m1 c t 3 ×
        (NewLDTTestSample (F := F) (m + m) m1 c t 1 ×
          (NewLDTTestSample (F := F) (m + m) m1 c t 3 ×
            (NewLDTTestSample (F := F) ((m + m) + (m + m)) m1 c t 1 ×
              zeroGridSample (F := F) (m + m) m1 c t 1)))))

/-- The reordering of Algorithm 8's random tape that puts Line 8's sample `(a, b, L)` first. -/
noncomputable def algorithm8Line8Reindex (m m1 c t : ℕ) :
    Algorithm8Sample (F := F) m m1 c t ≃
      (((Fin m → F) × (Fin m → F)) × HomogeneousHadamardQuery t) ×
        Algorithm8Line8Residual (F := F) m m1 c t where
  toFun := fun s =>
    (((s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.1), s.2.2.2.2.2.2.2.2.1),
      (s.1, (s.2.1, (s.2.2.1, (s.2.2.2.1,
        (s.2.2.2.2.1, (s.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2)))))))
  invFun := fun p =>
    (p.2.1, (p.2.2.1, (p.2.2.2.1, (p.2.2.2.2.1,
      (p.2.2.2.2.2.1, (p.2.2.2.2.2.2.1,
        (p.1.1.1, (p.1.1.2, (p.1.2, p.2.2.2.2.2.2.2)))))))))
  left_inv := by
    intro s
    rcases s with ⟨R, validitySample, chiSample, valSample, colorSample,
      properSample, a, b, L, zeroSample⟩
    rfl
  right_inv := by
    intro p
    rcases p with ⟨⟨⟨a, b⟩, L⟩, R, validitySample, chiSample, valSample,
      colorSample, properSample, zeroSample⟩
    rfl

/-- The event, on Algorithm 8's random tape, that the Line 8 check
`χ'(a, b) = χ(a) - χ(b)` fails at the homogeneous query `L`. -/
def algorithm8Line8RejectComponent {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (colorDifference : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (s : Algorithm8Sample (F := F) m m1 c t) : Prop :=
  colorDifference (Fin.addCases s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.1)
      (homogeneousHadamardDegreeQuery (by omega) s.2.2.2.2.2.2.2.2.1) ≠
    receivedChi s.2.2.2.2.2.2.1
        (homogeneousHadamardDegreeQuery (by omega) s.2.2.2.2.2.2.2.2.1) -
      receivedChi s.2.2.2.2.2.2.2.1
        (homogeneousHadamardDegreeQuery (by omega) s.2.2.2.2.2.2.2.2.1)

/-- The probability of the Line 8 failure on the whole random tape equals its probability over the
sample `(a, b, L)` alone. -/
theorem algorithm8Line8RejectComponent_eventProb_eq
    {m m1 c t : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    [Fintype (Algorithm8Sample (F := F) m m1 c t)]
    [Fintype (HomogeneousHadamardQuery t)]
    [Fintype (Algorithm8Line8Residual (F := F) m m1 c t)]
    [Nonempty (Algorithm8Line8Residual (F := F) m m1 c t)]
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (colorDifference : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2) :
    Probability.eventProb (algorithm8Line8RejectComponent (m1 := m1) (c := c)
      receivedChi colorDifference) =
      Probability.eventProb (fun p : ((Fin m → F) × (Fin m → F)) ×
        HomogeneousHadamardQuery t =>
        colorDifference (Fin.addCases p.1.1 p.1.2)
            (homogeneousHadamardDegreeQuery (by omega) p.2) ≠
          receivedChi p.1.1 (homogeneousHadamardDegreeQuery (by omega) p.2) -
            receivedChi p.1.2 (homogeneousHadamardDegreeQuery (by omega) p.2)) := by
  let E : ((Fin m → F) × (Fin m → F)) × HomogeneousHadamardQuery t → Prop := fun p =>
    colorDifference (Fin.addCases p.1.1 p.1.2)
        (homogeneousHadamardDegreeQuery (by omega) p.2) ≠
      receivedChi p.1.1 (homogeneousHadamardDegreeQuery (by omega) p.2) -
        receivedChi p.1.2 (homogeneousHadamardDegreeQuery (by omega) p.2)
  change Probability.eventProb (fun s : Algorithm8Sample (F := F) m m1 c t =>
    E (algorithm8Line8Reindex m m1 c t s).1) = Probability.eventProb E
  calc
    Probability.eventProb (fun s : Algorithm8Sample (F := F) m m1 c t =>
        E (algorithm8Line8Reindex m m1 c t s).1) =
        Probability.eventProb (fun p : (((Fin m → F) × (Fin m → F)) ×
          HomogeneousHadamardQuery t) × Algorithm8Line8Residual (F := F) m m1 c t =>
          E p.1) := by
      exact PCP.DFKRS.DHK.eventProb_comp_equiv (algorithm8Line8Reindex m m1 c t)
        (fun p => E p.1)
    _ = Probability.eventProb E := PCP.DFKRS.DHK.eventProb_fst E

/-- The failure probability of the Line 8 check over `(a, b, L)` is at most the rejection
probability of the corrected Algorithm 8. -/
theorem algorithm8Line8_eventProb_le_correctedGlobal
    {m m1 c t : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    [Fintype (Algorithm8Sample (F := F) m m1 c t)]
    [Fintype (HomogeneousHadamardQuery t)]
    [Fintype (Algorithm8Line8Residual (F := F) m m1 c t)]
    [Nonempty (Algorithm8Line8Residual (F := F) m m1 c t)]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (chiLines : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (valCertificate : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (valCertificateLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (colorDifference : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (colorDifferenceLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (propernessCertificate :
      (Fin ((m + m) + (m + m)) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (propernessCertificateLines :
      ((Fin ((m + m) + (m + m)) → F) × (Fin ((m + m) + (m + m)) → F)) →
        (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (properness : DegreeHadamardQuery t 3 →
      (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2) :
    Probability.eventProb (fun p : ((Fin m → F) × (Fin m → F)) ×
      HomogeneousHadamardQuery t =>
      colorDifference (Fin.addCases p.1.1 p.1.2)
          (homogeneousHadamardDegreeQuery (by omega) p.2) ≠
        receivedChi p.1.1 (homogeneousHadamardDegreeQuery (by omega) p.2) -
          receivedChi p.1.2 (homogeneousHadamardDegreeQuery (by omega) p.2)) ≤
      Probability.eventProb (algorithm8CorrectedGlobalRejectEvent H basis zeta receivedChi chiLines
        valCertificate valCertificateLines colorDifference colorDifferenceLines
        propernessCertificate propernessCertificateLines properness) := by
  rw [← algorithm8Line8RejectComponent_eventProb_eq (m1 := m1) (c := c)
    receivedChi colorDifference]
  apply Probability.eventProb_mono
  intro s hs
  unfold algorithm8CorrectedGlobalRejectEvent
  exact Or.inr (Or.inr (Or.inl (by
    simpa [algorithm8Line8RejectComponent] using hs)))

end

end
end PCP.ABSSW
