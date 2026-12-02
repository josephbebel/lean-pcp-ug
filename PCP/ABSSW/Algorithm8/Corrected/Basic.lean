import PCP.ABSSW.Algorithm8.PropernessGlobal

/-!
# Corrected Algorithm 8: the rejection event and its components

Algorithm 8 is the PCP verifier of Section 7 of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard
(*A simple algebraic proof of the PCP theorem*, ECCC TR26-134); the printed version is in
`PCP.ABSSW.Algorithm8.Basic`. This file defines the corrected rejection event
`algorithm8CorrectedGlobalRejectEvent`, in which the four Line 6 calls of Algorithm 5 (NewLDT) use
the barycentric syntactic test instead of the root-of-unity test (`ERRATA.md` E139) and Lines
7–9 are as printed. It shows that each of the four Line 6 rejection probabilities, and the
average rejection probabilities of the two ZERO calls (Lines 7 and 9), are at most the rejection
probability of the corrected verifier on its whole random tape `Algorithm8Sample`. It also
defines an explicit error term `newLDTTheorem41Budget` for the soundness bound of Theorem 4.1
and proves the elementary facts used to choose the rejection rate small.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- An explicit error term `M(R)`, as a function of the rejection rate `R` (with parameters `c`
and `rho`), in the formal soundness bound of Theorem 4.1, where the paper writes `O_c(R)`.
Algorithm 8 applies Theorem 4.1 to each of its four Line 6 calls. -/
noncomputable def newLDTTheorem41Budget (c : ℕ) (rho R : ℝ) : ℝ :=
  2 * (3 * R + R / (1 / 20 : ℝ)) + R +
    (c + 1 : ℝ) *
      (2 * rho *
        (2 * (R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))))) +
        rho * (2 * (R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))))) /
          (1 / 100000 : ℝ)) +
      (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))

/-- The error term of Theorem 4.1 vanishes at rejection rate zero. -/
theorem newLDTTheorem41Budget_zero (c : ℕ) (rho : ℝ) :
    newLDTTheorem41Budget c rho 0 = 0 := by
  unfold newLDTTheorem41Budget
  ring

/-- For `0 ≤ rho` and `0 < e` there is `gamma > 0` such that `4 · M(R) ≤ e` for every rejection
rate `0 ≤ R ≤ gamma`; the error term `M(R)` of Theorem 4.1 is linear in `R`. -/
theorem exists_pos_newLDTTheorem41Budget_small (c : ℕ) {rho e : ℝ}
    (hrho : 0 ≤ rho) (he : 0 < e) :
    ∃ gamma : ℝ, 0 < gamma ∧ ∀ R : ℝ, 0 ≤ R → R ≤ gamma →
      4 * newLDTTheorem41Budget c rho R ≤ e := by
  let K := newLDTTheorem41Budget c rho 1
  have hK : 0 ≤ K := by
    dsimp [K, newLDTTheorem41Budget]
    positivity
  have hform (R : ℝ) : newLDTTheorem41Budget c rho R = R * K := by
    dsimp [K, newLDTTheorem41Budget]
    ring
  let gamma := e / (4 * K + 1)
  have hden : 0 < 4 * K + 1 := by linarith
  refine ⟨gamma, div_pos he hden, ?_⟩
  intro R hR hRgamma
  rw [hform]
  have hmul : 4 * R * K ≤ 4 * gamma * K := by
    gcongr
  calc
    4 * (R * K) = 4 * R * K := by ring
    _ ≤ 4 * gamma * K := hmul
    _ = e * (4 * K / (4 * K + 1)) := by
      dsimp [gamma]
      ring
    _ ≤ e * 1 := by
      gcongr
      exact (div_le_one₀ hden).mpr (by linarith)
    _ = e := by ring

/-- If `0 ≤ a` and `b < endpoint`, there is `gamma > 0` with `a * x + b < endpoint` for all
`0 ≤ x ≤ gamma`. This is how the rejection rate is chosen small enough in the soundness
proof. -/
theorem exists_pos_affine_lt_of_zero_lt {a b endpoint : ℝ}
    (ha : 0 ≤ a) (hzero : b < endpoint) :
    ∃ gamma : ℝ, 0 < gamma ∧ ∀ x : ℝ, 0 ≤ x → x ≤ gamma →
      a * x + b < endpoint := by
  let slack := endpoint - b
  have hslack : 0 < slack := by dsimp [slack]; linarith
  let gamma := slack / (a + 1)
  have hden : 0 < a + 1 := by linarith
  refine ⟨gamma, div_pos hslack hden, ?_⟩
  intro x hx hxgamma
  have hax : a * x ≤ a * gamma := by gcongr
  have hgamma : a * gamma < slack := by
    calc
      a * gamma = slack * (a / (a + 1)) := by
        dsimp [gamma]
        ring
      _ < slack * 1 := by
        gcongr
        exact (div_lt_one hden).mpr (by linarith)
      _ = slack := by ring
  dsimp [slack] at hgamma
  linarith

/-- The error term of Theorem 4.1 is monotone in the rejection rate (for `0 ≤ rho`). -/
theorem newLDTTheorem41Budget_mono (c : ℕ) {rho R S : ℝ}
    (hrho : 0 ≤ rho) (hRS : R ≤ S) :
    newLDTTheorem41Budget c rho R ≤ newLDTTheorem41Budget c rho S := by
  unfold newLDTTheorem41Budget
  gcongr

/-- The coordinates of Algorithm 8's random tape after the first Line 6 sample: the other three
NewLDT samples, the vertices `a, b` and query `L` of the Line 8 consistency check, and the Line 9
ZERO sample. -/
abbrev Algorithm8ChiLDTTail (m m1 c t : ℕ) : Type _ :=
  NewLDTTestSample (F := F) (m + m) m1 c t 1 ×
    (NewLDTTestSample (F := F) (m + m) m1 c t 3 ×
      (NewLDTTestSample (F := F) ((m + m) + (m + m)) m1 c t 1 ×
        ((Fin m → F) × ((Fin m → F) ×
          (HomogeneousHadamardQuery t × zeroGridSample (F := F) (m + m) m1 c t 1)))))

/-- The coordinates of Algorithm 8's random tape other than the first Line 6 sample (for the
degree-three `χ` table): the self-correction shift, the Line 7 ZERO sample and
`Algorithm8ChiLDTTail`. -/
abbrev Algorithm8ChiLDTResidual (m m1 c t : ℕ) : Type _ :=
  DegreeHadamardQuery t 3 ×
    (zeroGridSample (F := F) m m1 c t 1 × Algorithm8ChiLDTTail (F := F) m m1 c t)

/-- The reordering of Algorithm 8's random tape that puts the first Line 6 sample first. -/
noncomputable def algorithm8ChiLDTReindex (m m1 c t : ℕ) :
    Algorithm8Sample (F := F) m m1 c t ≃
      NewLDTTestSample (F := F) m m1 c t 3 ×
        Algorithm8ChiLDTResidual (F := F) m m1 c t where
  toFun := fun s => (s.2.2.1, (s.1, (s.2.1, s.2.2.2)))
  invFun := fun p => (p.2.1, (p.2.2.1, (p.1, p.2.2.2)))
  left_inv := by
    intro s
    rcases s with ⟨R, validitySample, chiSample, tail⟩
    rfl
  right_inv := by
    intro p
    rcases p with ⟨chiSample, R, validitySample, tail⟩
    rfl

/-- The rejection event, on Algorithm 8's random tape, of the corrected Line 6 low-degree test
on the degree-three `χ` table and its line table. -/
def algorithm8CorrectedChiLine6Component {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (chiLines : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (s : Algorithm8Sample (F := F) m m1 c t) : Prop :=
  weightedNewLDTReject basis zeta (by omega) receivedChi chiLines s.2.2.1

/-- The rejection event of the corrected Algorithm 8 on its random tape: the corrected Line 6
low-degree tests (`algorithm8CorrectedLine6Reject`), the Line 7 ZERO call on the self-corrected
validity word, the Line 8 consistency check `χ'(a, b) = χ(a) - χ(b)`, or the Line 9 ZERO call on
the word `properness` evaluated at the self-correction shift. Lines 7–9 are as printed. -/
def algorithm8CorrectedGlobalRejectEvent {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F)
    (zeta : F)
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
      (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (s : Algorithm8Sample (F := F) m m1 c t) : Prop :=
  algorithm8CorrectedLine6Reject basis zeta (by omega) le_rfl
      receivedChi chiLines valCertificate valCertificateLines colorDifference
      colorDifferenceLines propernessCertificate propernessCertificateLines
      s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 ∨
    zeroGridReject (zeroGridVanishingEvaluationMap H) basis zeta le_rfl
      (algorithm8ValidityReceivedOracle basis receivedChi s.1)
      valCertificate valCertificateLines s.2.1.1 s.2.1.2.1 s.2.1.2.2 ∨
    colorDifference (Fin.addCases s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.1)
      (homogeneousHadamardDegreeQuery (by omega) s.2.2.2.2.2.2.2.2.1) ≠
      receivedChi s.2.2.2.2.2.2.1
        (homogeneousHadamardDegreeQuery (by omega) s.2.2.2.2.2.2.2.2.1) -
        receivedChi s.2.2.2.2.2.2.2.1
          (homogeneousHadamardDegreeQuery (by omega) s.2.2.2.2.2.2.2.2.1) ∨
    zeroGridReject (zeroGridVanishingEvaluationMap H) basis zeta le_rfl
      (properness s.1) propernessCertificate propernessCertificateLines
      s.2.2.2.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.2.2.2.2

/-- The first corrected Line 6 event (for the `χ` table) implies the corrected Algorithm 8
rejection event. -/
theorem algorithm8CorrectedChiLine6Component_subset_globalReject
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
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
      (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (s : Algorithm8Sample (F := F) m m1 c t) :
    algorithm8CorrectedChiLine6Component basis zeta receivedChi chiLines s →
      algorithm8CorrectedGlobalRejectEvent H basis zeta receivedChi chiLines
        valCertificate valCertificateLines colorDifference colorDifferenceLines
        propernessCertificate propernessCertificateLines properness s := by
  intro h
  unfold algorithm8CorrectedGlobalRejectEvent algorithm8CorrectedLine6Reject
  exact Or.inl (Or.inl h)

/-- The rejection probability of the corrected NewLDT test on the `χ` table, over its own sample,
equals the probability of `algorithm8CorrectedChiLine6Component` over Algorithm 8's random
tape. -/
theorem algorithm8CorrectedChiLine6Component_eventProb_eq
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    [Fintype (Algorithm8Sample (F := F) m m1 c t)]
    [Fintype (NewLDTTestSample (F := F) m m1 c t 3)]
    [Fintype (Algorithm8ChiLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ChiLDTResidual (F := F) m m1 c t)]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (chiLines : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2) :
    Probability.eventProb (algorithm8CorrectedChiLine6Component basis zeta receivedChi chiLines) =
      Probability.eventProb (weightedNewLDTReject basis zeta (by omega) receivedChi chiLines) := by
  let E : NewLDTTestSample (F := F) m m1 c t 3 → Prop :=
    weightedNewLDTReject basis zeta (by omega) receivedChi chiLines
  change Probability.eventProb (fun s : Algorithm8Sample (F := F) m m1 c t =>
      E s.2.2.1) = Probability.eventProb E
  calc
    Probability.eventProb (fun s : Algorithm8Sample (F := F) m m1 c t => E s.2.2.1) =
        Probability.eventProb (fun p : NewLDTTestSample (F := F) m m1 c t 3 ×
          Algorithm8ChiLDTResidual (F := F) m m1 c t => E p.1) := by
      change Probability.eventProb (fun s => E (algorithm8ChiLDTReindex m m1 c t s).1) = _
      exact PCP.DFKRS.DHK.eventProb_comp_equiv (algorithm8ChiLDTReindex m m1 c t)
        (fun p => E p.1)
    _ = Probability.eventProb E := PCP.DFKRS.DHK.eventProb_fst E

/-- The rejection probability of the corrected NewLDT test on the `χ` table is at most the
rejection probability of the corrected Algorithm 8. -/
theorem algorithm8CorrectedChiLine6_eventProb_le_globalReject
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    [Fintype (Algorithm8Sample (F := F) m m1 c t)]
    [Fintype (NewLDTTestSample (F := F) m m1 c t 3)]
    [Fintype (Algorithm8ChiLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ChiLDTResidual (F := F) m m1 c t)]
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
    Probability.eventProb (weightedNewLDTReject basis zeta (by omega) receivedChi chiLines) ≤
      Probability.eventProb (algorithm8CorrectedGlobalRejectEvent H basis zeta receivedChi chiLines
        valCertificate valCertificateLines colorDifference colorDifferenceLines
        propernessCertificate propernessCertificateLines properness) := by
  rw [← algorithm8CorrectedChiLine6Component_eventProb_eq basis zeta receivedChi chiLines]
  apply Probability.eventProb_mono
  intro s hs
  exact algorithm8CorrectedChiLine6Component_subset_globalReject H basis zeta receivedChi
    chiLines valCertificate valCertificateLines colorDifference colorDifferenceLines
    propernessCertificate propernessCertificateLines properness s hs

/-- The coordinates of Algorithm 8's random tape after the second Line 6 sample (for the
degree-one certificate `M_Val`). -/
abbrev Algorithm8ValLDTTail (m m1 c t : ℕ) : Type _ :=
  NewLDTTestSample (F := F) m m1 c t 3 ×
    (NewLDTTestSample (F := F) (m + m) m1 c t 3 ×
      (NewLDTTestSample (F := F) ((m + m) + (m + m)) m1 c t 1 ×
        ((Fin m → F) × ((Fin m → F) ×
          (HomogeneousHadamardQuery t × zeroGridSample (F := F) (m + m) m1 c t 1)))))

/-- The coordinates of Algorithm 8's random tape other than the Line 6 sample for `M_Val`. -/
abbrev Algorithm8ValLDTResidual (m m1 c t : ℕ) : Type _ :=
  DegreeHadamardQuery t 3 ×
    (zeroGridSample (F := F) m m1 c t 1 × Algorithm8ValLDTTail (F := F) m m1 c t)

/-- The reordering of Algorithm 8's random tape that puts the Line 6 sample for `M_Val` first. -/
noncomputable def algorithm8ValLDTReindex (m m1 c t : ℕ) :
    Algorithm8Sample (F := F) m m1 c t ≃
      NewLDTTestSample (F := F) (m + m) m1 c t 1 ×
        Algorithm8ValLDTResidual (F := F) m m1 c t where
  toFun := fun s => (s.2.2.2.1, (s.1, (s.2.1, (s.2.2.1, s.2.2.2.2))))
  invFun := fun p => (p.2.1, (p.2.2.1, (p.2.2.2.1, (p.1, p.2.2.2.2))))
  left_inv := by
    intro s
    rcases s with ⟨R, validitySample, chiSample, valSample, tail⟩
    rfl
  right_inv := by
    intro p
    rcases p with ⟨valSample, R, validitySample, chiSample, tail⟩
    rfl

/-- The rejection event, on Algorithm 8's random tape, of the corrected Line 6 low-degree test
on the degree-one certificate table `M_Val` and its line table. -/
def algorithm8CorrectedValLine6Component {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (valCertificate : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (valCertificateLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (s : Algorithm8Sample (F := F) m m1 c t) : Prop :=
  weightedNewLDTReject basis zeta le_rfl valCertificate valCertificateLines s.2.2.2.1

/-- The corrected Line 6 event for `M_Val` implies the corrected Algorithm 8 rejection event. -/
theorem algorithm8CorrectedValLine6Component_subset_globalReject
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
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
      (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (s : Algorithm8Sample (F := F) m m1 c t) :
    algorithm8CorrectedValLine6Component basis zeta valCertificate valCertificateLines s →
      algorithm8CorrectedGlobalRejectEvent H basis zeta receivedChi chiLines
        valCertificate valCertificateLines colorDifference colorDifferenceLines
        propernessCertificate propernessCertificateLines properness s := by
  intro h
  unfold algorithm8CorrectedGlobalRejectEvent algorithm8CorrectedLine6Reject
  exact Or.inl (Or.inr (Or.inl h))

/-- The rejection probability of the corrected NewLDT test on `M_Val`, over its own sample, equals
the probability of `algorithm8CorrectedValLine6Component` over Algorithm 8's random tape. -/
theorem algorithm8CorrectedValLine6Component_eventProb_eq
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    [Fintype (Algorithm8Sample (F := F) m m1 c t)]
    [Fintype (NewLDTTestSample (F := F) (m + m) m1 c t 1)]
    [Fintype (Algorithm8ValLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ValLDTResidual (F := F) m m1 c t)]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (valCertificate : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (valCertificateLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2) :
    Probability.eventProb (algorithm8CorrectedValLine6Component basis zeta
      valCertificate valCertificateLines) =
      Probability.eventProb (weightedNewLDTReject basis zeta le_rfl
        valCertificate valCertificateLines) := by
  let E : NewLDTTestSample (F := F) (m + m) m1 c t 1 → Prop :=
    weightedNewLDTReject basis zeta le_rfl valCertificate valCertificateLines
  change Probability.eventProb (fun s : Algorithm8Sample (F := F) m m1 c t =>
      E s.2.2.2.1) = Probability.eventProb E
  calc
    Probability.eventProb (fun s : Algorithm8Sample (F := F) m m1 c t => E s.2.2.2.1) =
        Probability.eventProb (fun p : NewLDTTestSample (F := F) (m + m) m1 c t 1 ×
          Algorithm8ValLDTResidual (F := F) m m1 c t => E p.1) := by
      change Probability.eventProb (fun s => E (algorithm8ValLDTReindex m m1 c t s).1) = _
      exact PCP.DFKRS.DHK.eventProb_comp_equiv (algorithm8ValLDTReindex m m1 c t)
        (fun p => E p.1)
    _ = Probability.eventProb E := PCP.DFKRS.DHK.eventProb_fst E

/-- The rejection probability of the corrected NewLDT test on `M_Val` is at most the rejection
probability of the corrected Algorithm 8. -/
theorem algorithm8CorrectedValLine6_eventProb_le_globalReject
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    [Fintype (Algorithm8Sample (F := F) m m1 c t)]
    [Fintype (NewLDTTestSample (F := F) (m + m) m1 c t 1)]
    [Fintype (Algorithm8ValLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ValLDTResidual (F := F) m m1 c t)]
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
    Probability.eventProb (weightedNewLDTReject basis zeta le_rfl
      valCertificate valCertificateLines) ≤
      Probability.eventProb (algorithm8CorrectedGlobalRejectEvent H basis zeta receivedChi chiLines
        valCertificate valCertificateLines colorDifference colorDifferenceLines
        propernessCertificate propernessCertificateLines properness) := by
  rw [← algorithm8CorrectedValLine6Component_eventProb_eq basis zeta
    valCertificate valCertificateLines]
  apply Probability.eventProb_mono
  intro s hs
  exact algorithm8CorrectedValLine6Component_subset_globalReject H basis zeta receivedChi
    chiLines valCertificate valCertificateLines colorDifference colorDifferenceLines
    propernessCertificate propernessCertificateLines properness s hs

/-- The coordinates of Algorithm 8's random tape other than the Line 6 sample for the
degree-three colour-difference table `χ'`. -/
abbrev Algorithm8ColorLDTResidual (m m1 c t : ℕ) : Type _ :=
  DegreeHadamardQuery t 3 ×
    (zeroGridSample (F := F) m m1 c t 1 ×
      (NewLDTTestSample (F := F) m m1 c t 3 ×
        (NewLDTTestSample (F := F) (m + m) m1 c t 1 ×
          (NewLDTTestSample (F := F) ((m + m) + (m + m)) m1 c t 1 ×
            ((Fin m → F) × ((Fin m → F) ×
              (HomogeneousHadamardQuery t × zeroGridSample (F := F) (m + m) m1 c t 1)))))))

/-- The reordering of Algorithm 8's random tape that puts the Line 6 sample for `χ'` first. -/
noncomputable def algorithm8ColorLDTReindex (m m1 c t : ℕ) :
    Algorithm8Sample (F := F) m m1 c t ≃
      NewLDTTestSample (F := F) (m + m) m1 c t 3 ×
        Algorithm8ColorLDTResidual (F := F) m m1 c t where
  toFun := fun s => (s.2.2.2.2.1,
    (s.1, (s.2.1, (s.2.2.1, (s.2.2.2.1, (s.2.2.2.2.2.1, s.2.2.2.2.2.2))))))
  invFun := fun p => (p.2.1,
    (p.2.2.1, (p.2.2.2.1, (p.2.2.2.2.1,
      (p.1, (p.2.2.2.2.2.1, p.2.2.2.2.2.2))))))
  left_inv := by
    intro s
    rcases s with ⟨R, validitySample, chiSample, valSample, colorSample, tail⟩
    rfl
  right_inv := by
    intro p
    rcases p with ⟨colorSample, R, validitySample, chiSample, valSample, properSample, tail⟩
    rfl

/-- The rejection probability of the corrected NewLDT test on the colour-difference table `χ'` is
at most the rejection probability of the corrected Algorithm 8. -/
theorem algorithm8CorrectedColorLine6_eventProb_le_globalReject
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    [Fintype (Algorithm8Sample (F := F) m m1 c t)]
    [Fintype (NewLDTTestSample (F := F) (m + m) m1 c t 3)]
    [Fintype (Algorithm8ColorLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ColorLDTResidual (F := F) m m1 c t)]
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
    Probability.eventProb (weightedNewLDTReject basis zeta (by omega)
      colorDifference colorDifferenceLines) ≤
      Probability.eventProb (algorithm8CorrectedGlobalRejectEvent H basis zeta receivedChi chiLines
        valCertificate valCertificateLines colorDifference colorDifferenceLines
        propernessCertificate propernessCertificateLines properness) := by
  let E : NewLDTTestSample (F := F) (m + m) m1 c t 3 → Prop :=
    weightedNewLDTReject basis zeta (by omega) colorDifference colorDifferenceLines
  have hmarginal : Probability.eventProb (fun s : Algorithm8Sample (F := F) m m1 c t =>
      E s.2.2.2.2.1) = Probability.eventProb E := by
    calc
      Probability.eventProb (fun s : Algorithm8Sample (F := F) m m1 c t => E s.2.2.2.2.1) =
          Probability.eventProb (fun p : NewLDTTestSample (F := F) (m + m) m1 c t 3 ×
            Algorithm8ColorLDTResidual (F := F) m m1 c t => E p.1) := by
        change Probability.eventProb (fun s => E (algorithm8ColorLDTReindex m m1 c t s).1) = _
        exact PCP.DFKRS.DHK.eventProb_comp_equiv (algorithm8ColorLDTReindex m m1 c t)
          (fun p => E p.1)
      _ = Probability.eventProb E := PCP.DFKRS.DHK.eventProb_fst E
  rw [← hmarginal]
  apply Probability.eventProb_mono
  intro s hs
  unfold algorithm8CorrectedGlobalRejectEvent algorithm8CorrectedLine6Reject
  exact Or.inl (Or.inr (Or.inr (Or.inl hs)))

/-- The coordinates of Algorithm 8's random tape other than the last Line 6 sample (for the
degree-one certificate `M_Prop`). -/
abbrev Algorithm8ProperLDTResidual (m m1 c t : ℕ) : Type _ :=
  DegreeHadamardQuery t 3 ×
    (zeroGridSample (F := F) m m1 c t 1 ×
      (NewLDTTestSample (F := F) m m1 c t 3 ×
        (NewLDTTestSample (F := F) (m + m) m1 c t 1 ×
          (NewLDTTestSample (F := F) (m + m) m1 c t 3 ×
            ((Fin m → F) × ((Fin m → F) ×
              (HomogeneousHadamardQuery t × zeroGridSample (F := F) (m + m) m1 c t 1)))))))

/-- The reordering of Algorithm 8's random tape that puts the Line 6 sample for `M_Prop` first. -/
noncomputable def algorithm8ProperLDTReindex (m m1 c t : ℕ) :
    Algorithm8Sample (F := F) m m1 c t ≃
      NewLDTTestSample (F := F) ((m + m) + (m + m)) m1 c t 1 ×
        Algorithm8ProperLDTResidual (F := F) m m1 c t where
  toFun := fun s => (s.2.2.2.2.2.1,
    (s.1, (s.2.1, (s.2.2.1, (s.2.2.2.1, (s.2.2.2.2.1,
      (s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2)))))))
  invFun := fun p => (p.2.1,
    (p.2.2.1, (p.2.2.2.1, (p.2.2.2.2.1, (p.2.2.2.2.2.1,
      (p.1, (p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2)))))))
  left_inv := by
    intro s
    rcases s with ⟨R, validitySample, chiSample, valSample, colorSample, properSample, tail⟩
    rfl
  right_inv := by
    intro p
    rcases p with ⟨properSample, R, validitySample, chiSample, valSample, colorSample, a, b, L, zeroSample⟩
    rfl

/-- The rejection probability of the corrected NewLDT test on `M_Prop` is at most the rejection
probability of the corrected Algorithm 8. -/
theorem algorithm8CorrectedProperLine6_eventProb_le_globalReject
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    [Fintype (Algorithm8Sample (F := F) m m1 c t)]
    [Fintype (NewLDTTestSample (F := F) ((m + m) + (m + m)) m1 c t 1)]
    [Fintype (Algorithm8ProperLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ProperLDTResidual (F := F) m m1 c t)]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (chiLines : ((Fin m → F) × (Fin m → F)) → (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (valCertificate : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (valCertificateLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) → (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (colorDifference : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (colorDifferenceLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) → (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (propernessCertificate : (Fin ((m + m) + (m + m)) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (propernessCertificateLines : ((Fin ((m + m) + (m + m)) → F) × (Fin ((m + m) + (m + m)) → F)) → (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (properness : DegreeHadamardQuery t 3 → (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2) :
    Probability.eventProb (weightedNewLDTReject basis zeta le_rfl propernessCertificate propernessCertificateLines) ≤
      Probability.eventProb (algorithm8CorrectedGlobalRejectEvent H basis zeta receivedChi chiLines valCertificate valCertificateLines colorDifference colorDifferenceLines propernessCertificate propernessCertificateLines properness) := by
  let E : NewLDTTestSample (F := F) ((m + m) + (m + m)) m1 c t 1 → Prop :=
    weightedNewLDTReject basis zeta le_rfl propernessCertificate propernessCertificateLines
  have hmarginal : Probability.eventProb (fun s : Algorithm8Sample (F := F) m m1 c t => E s.2.2.2.2.2.1) = Probability.eventProb E := by
    calc
      Probability.eventProb (fun s : Algorithm8Sample (F := F) m m1 c t => E s.2.2.2.2.2.1) = Probability.eventProb (fun p : NewLDTTestSample (F := F) ((m + m) + (m + m)) m1 c t 1 × Algorithm8ProperLDTResidual (F := F) m m1 c t => E p.1) := by
        change Probability.eventProb (fun s => E (algorithm8ProperLDTReindex m m1 c t s).1) = _
        exact PCP.DFKRS.DHK.eventProb_comp_equiv (algorithm8ProperLDTReindex m m1 c t) (fun p => E p.1)
      _ = Probability.eventProb E := PCP.DFKRS.DHK.eventProb_fst E
  rw [← hmarginal]
  apply Probability.eventProb_mono
  intro s hs
  unfold algorithm8CorrectedGlobalRejectEvent algorithm8CorrectedLine6Reject
  exact Or.inl (Or.inr (Or.inr (Or.inr hs)))

/-- The rejection event of the Line 7 ZERO call implies the corrected Algorithm 8 rejection
event; Line 7 is not affected by the correction of Line 6. -/
theorem algorithm8ValidityRejectComponent_subset_correctedGlobal
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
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
      (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (s : Algorithm8Sample (F := F) m m1 c t) :
    algorithm8ValidityRejectComponent H basis zeta receivedChi
      valCertificate valCertificateLines s →
    algorithm8CorrectedGlobalRejectEvent H basis zeta receivedChi chiLines
      valCertificate valCertificateLines colorDifference colorDifferenceLines
      propernessCertificate propernessCertificateLines properness s := by
  intro h
  unfold algorithm8CorrectedGlobalRejectEvent
  exact Or.inr (Or.inl h)

/-- The proposition that the average over the self-correction shift `R` of the rejection
probability of the Line 7 ZERO call (on Line 4's self-corrected validity word) is at most the
rejection probability of the corrected Algorithm 8. The `Fintype` instances on the sample spaces
are fixed inside the definition; the definition is irreducible so that the statement is not
unfolded where it is used. It is proved in
`algorithm8ValidityZeroRejectMass_avg_le_correctedGlobal`. -/
@[irreducible] def algorithm8ValidityZeroRejectMassAvgBound
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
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
      (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2) : Prop :=
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype Fˣ := Fintype.ofFinite _
  letI : Fintype (Algorithm8OtherSample (F := F) m m1 c t) :=
    algorithm8OtherSampleFintype m m1 c t
  letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) m m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  letI : Fintype (WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :=
    weightedNewLCTestSampleFintype ((m + m) + (m + m)) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) (m + m) m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  Probability.avg (algorithm8ValidityZeroRejectMass H basis zeta receivedChi ·
    valCertificate valCertificateLines) ≤
    Probability.eventProb (algorithm8CorrectedGlobalRejectEvent H basis zeta receivedChi
      chiLines valCertificate valCertificateLines colorDifference
      colorDifferenceLines propernessCertificate propernessCertificateLines
      properness)

/-- If `c + 1 < |F|`, the averaged Line 7 ZERO rejection probability is at most the rejection
probability of the corrected Algorithm 8 (`algorithm8ValidityZeroRejectMassAvgBound`). -/
theorem algorithm8ValidityZeroRejectMass_avg_le_correctedGlobal
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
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
    algorithm8ValidityZeroRejectMassAvgBound H basis zeta receivedChi chiLines
      valCertificate valCertificateLines colorDifference colorDifferenceLines
      propernessCertificate propernessCertificateLines properness := by
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype Fˣ := Fintype.ofFinite _
  letI : Fintype (Algorithm8OtherSample (F := F) m m1 c t) :=
    algorithm8OtherSampleFintype m m1 c t
  letI : Nonempty (Algorithm8OtherSample (F := F) m m1 c t) :=
    algorithm8OtherSample_nonempty hroom
  letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) m m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  letI : Fintype (WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :=
    weightedNewLCTestSampleFintype ((m + m) + (m + m)) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) (m + m) m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  unfold algorithm8ValidityZeroRejectMassAvgBound
  calc
    Probability.avg (algorithm8ValidityZeroRejectMass H basis zeta receivedChi ·
        valCertificate valCertificateLines) =
        Probability.eventProb (algorithm8ValidityRejectComponent H basis zeta receivedChi
          valCertificate valCertificateLines) :=
      (algorithm8ValidityRejectComponent_eventProb_eq_avg_mass hroom H basis zeta
        receivedChi valCertificate valCertificateLines).symm
    _ ≤ _ := by
      apply Probability.eventProb_mono
      intro s hs
      exact algorithm8ValidityRejectComponent_subset_correctedGlobal H basis zeta receivedChi
        chiLines valCertificate valCertificateLines colorDifference colorDifferenceLines
        propernessCertificate propernessCertificateLines properness s hs

/-- The rejection event of the Line 9 ZERO call implies the corrected Algorithm 8 rejection
event. -/
theorem algorithm8PropernessRejectComponent_subset_correctedGlobal
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (chiLines : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (valCertificate : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (valCertificateLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (receivedChiPrime : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (colorDifferenceLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (propernessCertificate :
      (Fin ((m + m) + (m + m)) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (propernessCertificateLines :
      ((Fin ((m + m) + (m + m)) → F) × (Fin ((m + m) + (m + m)) → F)) →
        (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (s : Algorithm8Sample (F := F) m m1 c t) :
    algorithm8PropernessRejectComponent H basis zeta edgeIndicator receivedChiPrime
      propernessCertificate propernessCertificateLines s →
      algorithm8CorrectedGlobalRejectEvent H basis zeta receivedChi chiLines valCertificate
        valCertificateLines receivedChiPrime colorDifferenceLines propernessCertificate
        propernessCertificateLines
        (fun R => algorithm8PropernessReceivedOracle basis edgeIndicator receivedChiPrime R) s := by
  intro h
  unfold algorithm8CorrectedGlobalRejectEvent
  exact Or.inr (Or.inr (Or.inr h))

/-- The proposition that the average over the self-correction shift `R` of the rejection
probability of the Line 9 ZERO call (on Line 5's self-corrected properness word) is at most the
rejection probability of the corrected Algorithm 8. As for
`algorithm8ValidityZeroRejectMassAvgBound`, the sample-space instances are fixed inside the
irreducible definition. It is proved in
`algorithm8PropernessZeroRejectMass_avg_le_correctedGlobal`. -/
@[irreducible] def algorithm8PropernessZeroRejectMassAvgBound
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (chiLines : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (valCertificate : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (valCertificateLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (receivedChiPrime : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (colorDifferenceLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (propernessCertificate :
      (Fin ((m + m) + (m + m)) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (propernessCertificateLines :
      ((Fin ((m + m) + (m + m)) → F) × (Fin ((m + m) + (m + m)) → F)) →
        (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2) : Prop :=
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype Fˣ := Fintype.ofFinite _
  letI : Fintype (Algorithm8OtherSample (F := F) m m1 c t) :=
    algorithm8OtherSampleFintype m m1 c t
  letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) m m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  letI : Fintype (WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :=
    weightedNewLCTestSampleFintype ((m + m) + (m + m)) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) (m + m) m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  Probability.avg (algorithm8PropernessZeroRejectMass H basis zeta edgeIndicator
    receivedChiPrime · propernessCertificate propernessCertificateLines) ≤
    Probability.eventProb (algorithm8CorrectedGlobalRejectEvent H basis zeta receivedChi
      chiLines valCertificate valCertificateLines receivedChiPrime
      colorDifferenceLines propernessCertificate propernessCertificateLines
      (fun R => algorithm8PropernessReceivedOracle basis edgeIndicator
        receivedChiPrime R))

/-- If `c + 1 < |F|`, the averaged Line 9 ZERO rejection probability is at most the rejection
probability of the corrected Algorithm 8 (`algorithm8PropernessZeroRejectMassAvgBound`). -/
theorem algorithm8PropernessZeroRejectMass_avg_le_correctedGlobal
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (receivedChi : (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (chiLines : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (valCertificate : (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (valCertificateLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (receivedChiPrime : (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (colorDifferenceLines : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2)
    (propernessCertificate :
      (Fin ((m + m) + (m + m)) → F) → DegreeHadamardQuery t 1 → ZMod 2)
    (propernessCertificateLines :
      ((Fin ((m + m) + (m + m)) → F) × (Fin ((m + m) + (m + m)) → F)) →
        (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2) :
    algorithm8PropernessZeroRejectMassAvgBound H basis zeta receivedChi chiLines
      valCertificate valCertificateLines edgeIndicator receivedChiPrime
      colorDifferenceLines propernessCertificate propernessCertificateLines := by
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype Fˣ := Fintype.ofFinite _
  letI : Fintype (Algorithm8OtherSample (F := F) m m1 c t) :=
    algorithm8OtherSampleFintype m m1 c t
  letI : Fintype (WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :=
    weightedNewLCTestSampleFintype (m + m) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) m m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  letI : Fintype (WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :=
    weightedNewLCTestSampleFintype ((m + m) + (m + m)) m1 c t 1
  letI : Fintype (zeroGridSample (F := F) (m + m) m1 c t 1) := by
    dsimp [zeroGridSample]
    infer_instance
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  unfold algorithm8PropernessZeroRejectMassAvgBound
  calc
    Probability.avg (algorithm8PropernessZeroRejectMass H basis zeta edgeIndicator
        receivedChiPrime · propernessCertificate propernessCertificateLines) =
        Probability.eventProb (algorithm8PropernessRejectComponent H basis zeta edgeIndicator
          receivedChiPrime propernessCertificate propernessCertificateLines) :=
      (algorithm8PropernessRejectComponent_eventProb_eq_avg_mass hroom H basis zeta
        edgeIndicator receivedChiPrime propernessCertificate propernessCertificateLines).symm
    _ ≤ _ := by
      apply Probability.eventProb_mono
      intro s hs
      exact algorithm8PropernessRejectComponent_subset_correctedGlobal H basis zeta
        receivedChi chiLines valCertificate valCertificateLines edgeIndicator
        receivedChiPrime colorDifferenceLines propernessCertificate
        propernessCertificateLines s hs

end

end
end PCP.ABSSW
