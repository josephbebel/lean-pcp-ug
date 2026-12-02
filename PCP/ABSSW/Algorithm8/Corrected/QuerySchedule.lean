import PCP.ABSSW.Algorithm8.Corrected.Proof

/-!
# Query schedules of the corrected Algorithm 8

A query schedule lists the reads of a test as the constructors of a finite inductive type, with an
evaluation map sending each read to the table position it reads on a given sample. Unlike the
query sets of `PCP.ABSSW.Algorithm8.Corrected.Queries`, a schedule counts repeated reads, so its
cardinality is a fixed number. This file builds the schedules of the degree-Hadamard test
(Algorithm 3), the corrected NewLDT (Algorithm 5) and NewLC (Algorithm 6), ZERO, and the whole
corrected Algorithm 8 of Section 7 of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard (*A simple
algebraic proof of the PCP theorem*, ECCC TR26-134). For each, it proves that the decision depends
only on the values read and computes the number of reads; Algorithm 8 makes `20c + 131` reads of
its binary proof (`card_algorithm8CorrectedGlobalAccess`).
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- The reads of one degree-Hadamard test (Algorithm 3): six fixed reads (`sum`, `base`, `shift`,
`one`, `lineShift`, `line`) and two reads (`mul j`, `point j`) for each of the `r - 1`
multiplication checks. -/
inductive DegreeHadamardTestAccess (t r : ℕ) where
  | sum
  | base
  | shift
  | one
  | lineShift
  | line
  | mul (j : Fin (r - 1))
  | point (j : Fin (r - 1))
  deriving Fintype

/-- The degree-Hadamard query read by each read of Algorithm 3 on the sample `s`. -/
def DegreeHadamardTestAccess.eval {t r : ℕ} (hr : 1 ≤ r)
    (s : DegreeHadamardTestSample t r) :
    DegreeHadamardTestAccess t r → DegreeHadamardQuery t r
  | .sum => s.1 + s.2.1
  | .base => s.1
  | .shift => s.2.1
  | .one => degreeHadamardOneQuery t r + s.1
  | .lineShift => degreeHadamardTestSampleL hr s + s.1
  | .line => degreeHadamardTestSampleL hr s
  | .mul j => degreeHadamardQueryMul (degreeHadamardTestSampleL hr s)
      (degreeHadamardTestSampleP hr s j)
      (degreeHadamardTestSample_mul_degree_le hr s j) + s.1
  | .point j => degreeHadamardTestSampleP hr s j + s.1

/-- If two words agree at every query read by Algorithm 3 on `s`, the test makes the same decision
on both. -/
theorem degreeHadamardTestAccept_eq_of_schedule {t r : ℕ} (hr : 1 ≤ r)
    (f g : DegreeHadamardQuery t r → ZMod 2)
    (s : DegreeHadamardTestSample t r)
    (hfg : ∀ q : DegreeHadamardTestAccess t r,
      f (q.eval hr s) = g (q.eval hr s)) :
    degreeHadamardTestAccept hr f s ↔ degreeHadamardTestAccept hr g s := by
  have hsum : f (s.1 + s.2.1) = g (s.1 + s.2.1) := by
    simpa [DegreeHadamardTestAccess.eval] using hfg .sum
  have hbase : f s.1 = g s.1 := by
    simpa [DegreeHadamardTestAccess.eval] using hfg .base
  have hshift : f s.2.1 = g s.2.1 := by
    simpa [DegreeHadamardTestAccess.eval] using hfg .shift
  have hone : f (degreeHadamardOneQuery t r + s.1) =
      g (degreeHadamardOneQuery t r + s.1) := by
    simpa [DegreeHadamardTestAccess.eval] using hfg .one
  have hlineShift : f (degreeHadamardTestSampleL hr s + s.1) =
      g (degreeHadamardTestSampleL hr s + s.1) := by
    simpa [DegreeHadamardTestAccess.eval] using hfg .lineShift
  have hline : f (degreeHadamardTestSampleL hr s) =
      g (degreeHadamardTestSampleL hr s) := by
    simpa [DegreeHadamardTestAccess.eval] using hfg .line
  constructor <;> intro haccept
  · constructor
    · rw [← hsum, ← hbase, ← hshift]
      exact haccept.1
    constructor
    · rw [← hone, ← hbase]
      exact haccept.2.1
    constructor
    · rw [← hlineShift, ← hbase, ← hline]
      exact haccept.2.2.1
    intro j
    have hmul : f (degreeHadamardQueryMul (degreeHadamardTestSampleL hr s)
        (degreeHadamardTestSampleP hr s j)
        (degreeHadamardTestSample_mul_degree_le hr s j) + s.1) =
        g (degreeHadamardQueryMul (degreeHadamardTestSampleL hr s)
          (degreeHadamardTestSampleP hr s j)
          (degreeHadamardTestSample_mul_degree_le hr s j) + s.1) := by
      simpa [DegreeHadamardTestAccess.eval] using hfg (.mul j)
    have hpoint : f (degreeHadamardTestSampleP hr s j + s.1) =
        g (degreeHadamardTestSampleP hr s j + s.1) := by
      simpa [DegreeHadamardTestAccess.eval] using hfg (.point j)
    rw [← hmul, ← hbase, ← hlineShift, ← hpoint]
    exact haccept.2.2.2 j
  · constructor
    · rw [hsum, hbase, hshift]
      exact haccept.1
    constructor
    · rw [hone, hbase]
      exact haccept.2.1
    constructor
    · rw [hlineShift, hbase, hline]
      exact haccept.2.2.1
    intro j
    have hmul : f (degreeHadamardQueryMul (degreeHadamardTestSampleL hr s)
        (degreeHadamardTestSampleP hr s j)
        (degreeHadamardTestSample_mul_degree_le hr s j) + s.1) =
        g (degreeHadamardQueryMul (degreeHadamardTestSampleL hr s)
          (degreeHadamardTestSampleP hr s j)
          (degreeHadamardTestSample_mul_degree_le hr s j) + s.1) := by
      simpa [DegreeHadamardTestAccess.eval] using hfg (.mul j)
    have hpoint : f (degreeHadamardTestSampleP hr s j + s.1) =
        g (degreeHadamardTestSampleP hr s j + s.1) := by
      simpa [DegreeHadamardTestAccess.eval] using hfg (.point j)
    rw [hmul, hbase, hlineShift, hpoint]
    exact haccept.2.2.2 j

/-- Algorithm 3 makes `6 + 2(r - 1)` reads. -/
theorem card_degreeHadamardTestAccess (t r : ℕ) :
    Fintype.card (DegreeHadamardTestAccess t r) = 6 + 2 * (r - 1) := by
  let e : DegreeHadamardTestAccess t r ≃
      Fin 6 ⊕ (Fin (r - 1) ⊕ Fin (r - 1)) :=
    {
    toFun
      | .sum => Sum.inl 0
      | .base => Sum.inl 1
      | .shift => Sum.inl 2
      | .one => Sum.inl 3
      | .lineShift => Sum.inl 4
      | .line => Sum.inl 5
      | .mul j => Sum.inr (Sum.inl j)
      | .point j => Sum.inr (Sum.inr j)
    invFun
      | Sum.inl i =>
        match i.1 with
        | 0 => .sum
        | 1 => .base
        | 2 => .shift
        | 3 => .one
        | 4 => .lineShift
        | _ => .line
      | Sum.inr (Sum.inl j) => .mul j
      | Sum.inr (Sum.inr j) => .point j
    left_inv := by
      intro q
      cases q <;> rfl
    right_inv := by
      intro q
      cases q with
      | inl i => fin_cases i <;> rfl
      | inr q => cases q <;> rfl
    }
  rw [Fintype.card_congr e]
  simp [Nat.mul_comm] <;> omega

/-- The reads of one call of the corrected NewLDT (Algorithm 5): the degree-Hadamard tests on the
point table (`baseHad`) and on the line table (`lineHad`), the `c + 2` reads of the barycentric
syntactic check, the `c + 1` reads of the local correction, and the final read of the point
table at `a + λb`. -/
inductive WeightedNewLDTAccess (c t r : ℕ) where
  | baseHad (q : DegreeHadamardTestAccess t r)
  | lineHad (q : DegreeHadamardTestAccess t r)
  | syntax (i : Fin (c + 2))
  | correction (i : Fin (c + 1))
  | final
  deriving Fintype

/-- The position, in the point table or the line table, read by each read of the corrected NewLDT on
the sample `s`. -/
def WeightedNewLDTAccess.eval {m m1 c t r : ℕ}
    [Algebra (ZMod 2) F] (basis : Module.Basis (Fin t) (ZMod 2) F)
    (zeta : F) (hr : 1 ≤ r)
    (s : NewLDTTestSample (F := F) m m1 c t r) :
    WeightedNewLDTAccess c t r →
      ((Fin m → F) × DegreeHadamardQuery t r) ⊕
        (((Fin m → F) × (Fin m → F)) ×
          ((Fin c × Fin m1 → F) × DegreeHadamardQuery t r))
  | .baseHad q => Sum.inl (s.a, q.eval hr s.baseHadamardSample)
  | .lineHad q => Sum.inr ((s.a, s.b), (s.u, q.eval hr s.lineHadamardSample))
  | .syntax i => Sum.inr ((s.a, s.b),
      (fun j => s.u j + s.alpha i * s.v j,
        homogeneousHadamardDegreeQuery hr
          (homogeneousHadamardQueryFieldMul basis
            (weightedBarycentricCoefficient s.alpha i) s.L)))
  | .correction i => Sum.inr ((s.a, s.b),
      (fun j => setMultilinearPoint m1 c (s.lambda : F) j + zeta ^ (i.1 + 1) * s.v j,
        homogeneousHadamardDegreeQuery hr s.L))
  | .final => Sum.inl (fun j => s.a j + s.lambda * s.b j,
      homogeneousHadamardDegreeQuery hr s.L)

/-- If two pairs of tables agree at every position read by the corrected NewLDT on `s`, it makes the
same decision on both. -/
theorem weightedNewLDTReject_eq_of_schedule {m m1 c t r : ℕ}
    [Algebra (ZMod 2) F] (basis : Module.Basis (Fin t) (ZMod 2) F)
    (zeta : F) (hr : 1 ≤ r)
    (f₁ f₂ : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g₁ g₂ : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (s : NewLDTTestSample (F := F) m m1 c t r)
    (hagree : ∀ q : WeightedNewLDTAccess c t r,
      match q.eval basis zeta hr s with
      | Sum.inl q => f₁ q.1 q.2 = f₂ q.1 q.2
      | Sum.inr q => g₁ q.1 q.2.1 q.2.2 = g₂ q.1 q.2.1 q.2.2) :
    weightedNewLDTReject basis zeta hr f₁ g₁ s ↔
      weightedNewLDTReject basis zeta hr f₂ g₂ s := by
  have hbase : ∀ q : DegreeHadamardTestAccess t r,
      f₁ s.a (q.eval hr s.baseHadamardSample) =
        f₂ s.a (q.eval hr s.baseHadamardSample) := by
    intro q
    simpa [WeightedNewLDTAccess.eval] using hagree (.baseHad q)
  have hline : ∀ q : DegreeHadamardTestAccess t r,
      g₁ (s.a, s.b) s.u (q.eval hr s.lineHadamardSample) =
        g₂ (s.a, s.b) s.u (q.eval hr s.lineHadamardSample) := by
    intro q
    simpa [WeightedNewLDTAccess.eval] using hagree (.lineHad q)
  have hsyntax : ∀ i : Fin (c + 2),
      g₁ (s.a, s.b) (fun j => s.u j + s.alpha i * s.v j)
        (homogeneousHadamardDegreeQuery hr
          (homogeneousHadamardQueryFieldMul basis
            (weightedBarycentricCoefficient s.alpha i) s.L)) =
      g₂ (s.a, s.b) (fun j => s.u j + s.alpha i * s.v j)
        (homogeneousHadamardDegreeQuery hr
          (homogeneousHadamardQueryFieldMul basis
            (weightedBarycentricCoefficient s.alpha i) s.L)) := by
    intro i
    simpa [WeightedNewLDTAccess.eval] using hagree (.syntax i)
  have hcorrection : ∀ i : Fin (c + 1),
      g₁ (s.a, s.b)
        (fun j => setMultilinearPoint m1 c (s.lambda : F) j + zeta ^ (i.1 + 1) * s.v j)
        (homogeneousHadamardDegreeQuery hr s.L) =
      g₂ (s.a, s.b)
        (fun j => setMultilinearPoint m1 c (s.lambda : F) j + zeta ^ (i.1 + 1) * s.v j)
        (homogeneousHadamardDegreeQuery hr s.L) := by
    intro i
    simpa [WeightedNewLDTAccess.eval] using hagree (.correction i)
  have hfinal : f₁ (fun j => s.a j + s.lambda * s.b j)
      (homogeneousHadamardDegreeQuery hr s.L) =
      f₂ (fun j => s.a j + s.lambda * s.b j)
        (homogeneousHadamardDegreeQuery hr s.L) := by
    simpa [WeightedNewLDTAccess.eval] using hagree .final
  have hbaseAccept := degreeHadamardTestAccept_eq_of_schedule hr
    (f₁ s.a) (f₂ s.a) s.baseHadamardSample hbase
  have hlineAccept := degreeHadamardTestAccept_eq_of_schedule hr
    (g₁ (s.a, s.b) s.u) (g₂ (s.a, s.b) s.u) s.lineHadamardSample hline
  have hsyntaxValue : weightedLowDegreeBinaryTestValue basis hr s.alpha
      (fun w Q => g₁ (s.a, s.b) w Q) s.u s.v s.L =
      weightedLowDegreeBinaryTestValue basis hr s.alpha
        (fun w Q => g₂ (s.a, s.b) w Q) s.u s.v s.L := by
    unfold weightedLowDegreeBinaryTestValue
    apply Finset.sum_congr rfl
    intro i _
    exact hsyntax i
  have hcorrectionValue : standardLocalCorrectionValue (c := c) zeta
      (fun w => g₁ (s.a, s.b) w (homogeneousHadamardDegreeQuery hr s.L))
      (setMultilinearPoint m1 c (s.lambda : F)) s.v =
      standardLocalCorrectionValue (c := c) zeta
        (fun w => g₂ (s.a, s.b) w (homogeneousHadamardDegreeQuery hr s.L))
        (setMultilinearPoint m1 c (s.lambda : F)) s.v := by
    unfold standardLocalCorrectionValue
    apply Finset.sum_congr rfl
    intro i hi
    exact hcorrection ⟨i, Finset.mem_range.mp hi⟩
  unfold weightedNewLDTReject
  rw [hbaseAccept, hlineAccept, hsyntaxValue, hcorrectionValue, hfinal]

/-- The corrected NewLDT makes `4r + 2c + 12` reads. -/
theorem card_weightedNewLDTAccess (c t r : ℕ) (hr : 1 ≤ r) :
    Fintype.card (WeightedNewLDTAccess c t r) = 4 * r + 2 * c + 12 := by
  let e : WeightedNewLDTAccess c t r ≃
      DegreeHadamardTestAccess t r ⊕
        (DegreeHadamardTestAccess t r ⊕
          (Fin (c + 2) ⊕ (Fin (c + 1) ⊕ PUnit.{1}))) :=
    {
    toFun
      | .baseHad q => Sum.inl q
      | .lineHad q => Sum.inr (Sum.inl q)
      | .syntax i => Sum.inr (Sum.inr (Sum.inl i))
      | .correction i => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
      | .final => Sum.inr (Sum.inr (Sum.inr (Sum.inr PUnit.unit)))
    invFun
      | Sum.inl q => .baseHad q
      | Sum.inr (Sum.inl q) => .lineHad q
      | Sum.inr (Sum.inr (Sum.inl i)) => .syntax i
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => .correction i
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => .final
    left_inv := by
      intro q
      cases q <;> rfl
    right_inv := by
      intro q
      rcases q with q | ⟨q | ⟨q | ⟨q | q⟩⟩⟩ <;> rfl
    }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_punit]
  rw [card_degreeHadamardTestAccess]
  omega

/-- The reads of one call of the corrected NewLC (Algorithm 6): the degree-Hadamard test on the line
table, the `c + 2` reads of the barycentric syntactic check, the `c + 1` reads of each of the two
local corrections (`correction` at `λ`, `value` at `0`), and the final read of the point table. -/
inductive WeightedNewLCAccess (c t r : ℕ) where
  | lineHad (q : DegreeHadamardTestAccess t r)
  | syntax (i : Fin (c + 2))
  | correction (i : Fin (c + 1))
  | value (i : Fin (c + 1))
  | final
  deriving Fintype

/-- The position, in the point table or the line table, read by each read of the corrected NewLC on
the sample `s`, for the base point `a` and homogeneous query `L`. -/
def WeightedNewLCAccess.eval {m m1 c t r : ℕ}
    [Algebra (ZMod 2) F] (basis : Module.Basis (Fin t) (ZMod 2) F)
    (zeta : F) (hr : 1 ≤ r) (a : Fin m → F) (L : HomogeneousHadamardQuery t)
    (s : WeightedNewLCTestSample (F := F) m m1 c t r) :
    WeightedNewLCAccess c t r →
      ((Fin m → F) × DegreeHadamardQuery t r) ⊕
        (((Fin m → F) × (Fin m → F)) ×
          ((Fin c × Fin m1 → F) × DegreeHadamardQuery t r))
  | .lineHad q => Sum.inr ((a, s.b), (s.u, q.eval hr s.lineHadamardSample))
  | .syntax i => Sum.inr ((a, s.b),
      (fun j => s.u j + s.alpha i * s.v j,
        homogeneousHadamardDegreeQuery hr
          (homogeneousHadamardQueryFieldMul basis
            (weightedBarycentricCoefficient s.alpha i) L)))
  | .correction i => Sum.inr ((a, s.b),
      (fun j => setMultilinearPoint m1 c (s.lambda : F) j +
          zeta ^ (i.1 + 1) * s.v j,
        homogeneousHadamardDegreeQuery hr L))
  | .value i => Sum.inr ((a, s.b),
      (fun j => setMultilinearPoint m1 c 0 j + zeta ^ (i.1 + 1) * s.v j,
        homogeneousHadamardDegreeQuery hr L))
  | .final => Sum.inl (fun j => a j + s.lambda * s.b j,
      homogeneousHadamardDegreeQuery hr L)

/-- If two pairs of tables agree at every position read by the corrected NewLC on `s`, it makes the
same decision and returns the same local-correction value on both. -/
theorem weightedNewLCReject_and_value_eq_of_schedule {m m1 c t r : ℕ}
    [Algebra (ZMod 2) F] (basis : Module.Basis (Fin t) (ZMod 2) F)
    (zeta : F) (hr : 1 ≤ r)
    (f₁ f₂ : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g₁ g₂ : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) (L : HomogeneousHadamardQuery t)
    (s : WeightedNewLCTestSample (F := F) m m1 c t r)
    (hagree : ∀ q : WeightedNewLCAccess c t r,
      match q.eval basis zeta hr a L s with
      | Sum.inl q => f₁ q.1 q.2 = f₂ q.1 q.2
      | Sum.inr q => g₁ q.1 q.2.1 q.2.2 = g₂ q.1 q.2.1 q.2.2) :
    (weightedNewLCReject basis zeta hr f₁ g₁ a L s ↔
      weightedNewLCReject basis zeta hr f₂ g₂ a L s) ∧
    weightedNewLCValue (c := c) zeta hr g₁ a L s =
      weightedNewLCValue (c := c) zeta hr g₂ a L s := by
  have hline : ∀ q : DegreeHadamardTestAccess t r,
      g₁ (a, s.b) s.u (q.eval hr s.lineHadamardSample) =
        g₂ (a, s.b) s.u (q.eval hr s.lineHadamardSample) := by
    intro q
    simpa [WeightedNewLCAccess.eval] using hagree (.lineHad q)
  have hsyntax : ∀ i : Fin (c + 2),
      g₁ (a, s.b) (fun j => s.u j + s.alpha i * s.v j)
        (homogeneousHadamardDegreeQuery hr
          (homogeneousHadamardQueryFieldMul basis
            (weightedBarycentricCoefficient s.alpha i) L)) =
      g₂ (a, s.b) (fun j => s.u j + s.alpha i * s.v j)
        (homogeneousHadamardDegreeQuery hr
          (homogeneousHadamardQueryFieldMul basis
            (weightedBarycentricCoefficient s.alpha i) L)) := by
    intro i
    simpa [WeightedNewLCAccess.eval] using hagree (.syntax i)
  have hcorrection : ∀ i : Fin (c + 1),
      g₁ (a, s.b)
        (fun j => setMultilinearPoint m1 c (s.lambda : F) j +
          zeta ^ (i.1 + 1) * s.v j)
        (homogeneousHadamardDegreeQuery hr L) =
      g₂ (a, s.b)
        (fun j => setMultilinearPoint m1 c (s.lambda : F) j +
          zeta ^ (i.1 + 1) * s.v j)
        (homogeneousHadamardDegreeQuery hr L) := by
    intro i
    simpa [WeightedNewLCAccess.eval] using hagree (.correction i)
  have hvalue : ∀ i : Fin (c + 1),
      g₁ (a, s.b) (fun j => setMultilinearPoint m1 c 0 j +
        zeta ^ (i.1 + 1) * s.v j) (homogeneousHadamardDegreeQuery hr L) =
      g₂ (a, s.b) (fun j => setMultilinearPoint m1 c 0 j +
        zeta ^ (i.1 + 1) * s.v j) (homogeneousHadamardDegreeQuery hr L) := by
    intro i
    simpa [WeightedNewLCAccess.eval] using hagree (.value i)
  have hfinal : f₁ (fun j => a j + s.lambda * s.b j)
      (homogeneousHadamardDegreeQuery hr L) =
      f₂ (fun j => a j + s.lambda * s.b j)
        (homogeneousHadamardDegreeQuery hr L) := by
    simpa [WeightedNewLCAccess.eval] using hagree .final
  have hlineAccept := degreeHadamardTestAccept_eq_of_schedule hr
    (g₁ (a, s.b) s.u) (g₂ (a, s.b) s.u) s.lineHadamardSample hline
  have hsyntaxValue : weightedLowDegreeBinaryTestValue basis hr s.alpha
      (fun w Q => g₁ (a, s.b) w Q) s.u s.v L =
      weightedLowDegreeBinaryTestValue basis hr s.alpha
        (fun w Q => g₂ (a, s.b) w Q) s.u s.v L := by
    unfold weightedLowDegreeBinaryTestValue
    apply Finset.sum_congr rfl
    intro i _
    exact hsyntax i
  have hcorrectionValue : standardLocalCorrectionValue (c := c) zeta
      (fun w => g₁ (a, s.b) w (homogeneousHadamardDegreeQuery hr L))
      (setMultilinearPoint m1 c (s.lambda : F)) s.v =
      standardLocalCorrectionValue (c := c) zeta
        (fun w => g₂ (a, s.b) w (homogeneousHadamardDegreeQuery hr L))
        (setMultilinearPoint m1 c (s.lambda : F)) s.v := by
    unfold standardLocalCorrectionValue
    apply Finset.sum_congr rfl
    intro i hi
    exact hcorrection ⟨i, Finset.mem_range.mp hi⟩
  have hvalueCorrection : standardLocalCorrectionValue (c := c) zeta
      (fun w => g₁ (a, s.b) w (homogeneousHadamardDegreeQuery hr L))
      (setMultilinearPoint m1 c 0) s.v =
      standardLocalCorrectionValue (c := c) zeta
        (fun w => g₂ (a, s.b) w (homogeneousHadamardDegreeQuery hr L))
        (setMultilinearPoint m1 c 0) s.v := by
    unfold standardLocalCorrectionValue
    apply Finset.sum_congr rfl
    intro i hi
    exact hvalue ⟨i, Finset.mem_range.mp hi⟩
  constructor
  · unfold weightedNewLCReject
    rw [hlineAccept, hsyntaxValue, hcorrectionValue, hfinal]
  · unfold weightedNewLCValue
    exact hvalueCorrection

/-- The corrected NewLC makes `2r + 3c + 9` reads. -/
theorem card_weightedNewLCAccess (c t r : ℕ) (hr : 1 ≤ r) :
    Fintype.card (WeightedNewLCAccess c t r) = 2 * r + 3 * c + 9 := by
  let e : WeightedNewLCAccess c t r ≃
      DegreeHadamardTestAccess t r ⊕
        (Fin (c + 2) ⊕ (Fin (c + 1) ⊕ (Fin (c + 1) ⊕ PUnit.{1}))) :=
    {
    toFun
      | .lineHad q => Sum.inl q
      | .syntax i => Sum.inr (Sum.inl i)
      | .correction i => Sum.inr (Sum.inr (Sum.inl i))
      | .value i => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
      | .final => Sum.inr (Sum.inr (Sum.inr (Sum.inr PUnit.unit)))
    invFun
      | Sum.inl q => .lineHad q
      | Sum.inr (Sum.inl i) => .syntax i
      | Sum.inr (Sum.inr (Sum.inl i)) => .correction i
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => .value i
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => .final
    left_inv := by
      intro q
      cases q <;> rfl
    right_inv := by
      intro q
      rcases q with q | ⟨q | ⟨q | ⟨q | q⟩⟩⟩ <;> rfl
    }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_punit]
  rw [card_degreeHadamardTestAccess]
  omega

/-- The reads of one ZERO call: the reads of NewLC at the origin point (`origin`) and at the graph
point of the vanishing polynomials (`graph`), and the read of the source word (`final`). -/
inductive ZeroGridAccess (c t r : ℕ) where
  | origin (q : WeightedNewLCAccess c t r)
  | graph (q : WeightedNewLCAccess c t r)
  | final
  deriving Fintype

/-- The position, in the source word, the certificate table or its line table, read by each read of
ZERO on the sample `s`. -/
def ZeroGridAccess.eval {m m1 c t r : ℕ} [Algebra (ZMod 2) F]
    (Z : (Fin m → F) → Fin m → F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (a : Fin m → F) (L : HomogeneousHadamardQuery t)
    (s : WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :
    ZeroGridAccess c t r →
      ((Fin m → F) × DegreeHadamardQuery t r) ⊕
        (((Fin (m + m) → F) × DegreeHadamardQuery t r) ⊕
          (((Fin (m + m) → F) × (Fin (m + m) → F)) ×
            ((Fin c × Fin m1 → F) × DegreeHadamardQuery t r)))
  | .origin q =>
    match q.eval basis zeta hr (zeroGridOrigin a) L s with
    | Sum.inl q => Sum.inr (Sum.inl q)
    | Sum.inr q => Sum.inr (Sum.inr q)
  | .graph q =>
    match q.eval basis zeta hr (zeroGridGraphPoint Z a) L s with
    | Sum.inl q => Sum.inr (Sum.inl q)
    | Sum.inr q => Sum.inr (Sum.inr q)
  | .final => Sum.inl (a, homogeneousHadamardDegreeQuery hr L)

/-- If two triples of tables agree at every position read by ZERO on `s`, it makes the same decision
on both. -/
theorem zeroGridReject_eq_of_schedule {m m1 c t r : ℕ}
    [Algebra (ZMod 2) F]
    (Z : (Fin m → F) → Fin m → F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f₁ f₂ : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (pi₁ pi₂ : (Fin (m + m) → F) → DegreeHadamardQuery t r → ZMod 2)
    (piLines₁ piLines₂ : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) (L : HomogeneousHadamardQuery t)
    (s : WeightedNewLCTestSample (F := F) (m + m) m1 c t r)
    (hagree : ∀ q : ZeroGridAccess c t r,
      match q.eval Z basis zeta hr a L s with
      | Sum.inl q => f₁ q.1 q.2 = f₂ q.1 q.2
      | Sum.inr (Sum.inl q) => pi₁ q.1 q.2 = pi₂ q.1 q.2
      | Sum.inr (Sum.inr q) => piLines₁ q.1 q.2.1 q.2.2 = piLines₂ q.1 q.2.1 q.2.2) :
    zeroGridReject Z basis zeta hr f₁ pi₁ piLines₁ a L s ↔
      zeroGridReject Z basis zeta hr f₂ pi₂ piLines₂ a L s := by
  have horigin :
      (weightedNewLCReject basis zeta hr pi₁ piLines₁ (zeroGridOrigin a) L s ↔
        weightedNewLCReject basis zeta hr pi₂ piLines₂ (zeroGridOrigin a) L s) ∧
      weightedNewLCValue (c := c) zeta hr piLines₁ (zeroGridOrigin a) L s =
        weightedNewLCValue (c := c) zeta hr piLines₂ (zeroGridOrigin a) L s := by
    apply weightedNewLCReject_and_value_eq_of_schedule
    intro q
    cases hq : q.eval basis zeta hr (zeroGridOrigin a) L s with
    | inl q' =>
      change pi₁ q'.1 q'.2 = pi₂ q'.1 q'.2
      simpa [ZeroGridAccess.eval, hq] using hagree (.origin q)
    | inr q' =>
      change piLines₁ q'.1 q'.2.1 q'.2.2 = piLines₂ q'.1 q'.2.1 q'.2.2
      simpa [ZeroGridAccess.eval, hq] using hagree (.origin q)
  have hgraph :
      (weightedNewLCReject basis zeta hr pi₁ piLines₁ (zeroGridGraphPoint Z a) L s ↔
        weightedNewLCReject basis zeta hr pi₂ piLines₂ (zeroGridGraphPoint Z a) L s) ∧
      weightedNewLCValue (c := c) zeta hr piLines₁ (zeroGridGraphPoint Z a) L s =
        weightedNewLCValue (c := c) zeta hr piLines₂ (zeroGridGraphPoint Z a) L s := by
    apply weightedNewLCReject_and_value_eq_of_schedule
    intro q
    cases hq : q.eval basis zeta hr (zeroGridGraphPoint Z a) L s with
    | inl q' =>
      change pi₁ q'.1 q'.2 = pi₂ q'.1 q'.2
      simpa [ZeroGridAccess.eval, hq] using hagree (.graph q)
    | inr q' =>
      change piLines₁ q'.1 q'.2.1 q'.2.2 = piLines₂ q'.1 q'.2.1 q'.2.2
      simpa [ZeroGridAccess.eval, hq] using hagree (.graph q)
  have hfinal : f₁ a (homogeneousHadamardDegreeQuery hr L) =
      f₂ a (homogeneousHadamardDegreeQuery hr L) := by
    simpa [ZeroGridAccess.eval] using hagree .final
  unfold zeroGridReject
  rw [horigin.1, horigin.2, hgraph.1, hgraph.2, hfinal]

/-- ZERO makes `4r + 6c + 19` reads: two NewLC calls and one read of the source word. -/
theorem card_zeroGridAccess (c t r : ℕ) (hr : 1 ≤ r) :
    Fintype.card (ZeroGridAccess c t r) = 4 * r + 6 * c + 19 := by
  let e : ZeroGridAccess c t r ≃
      WeightedNewLCAccess c t r ⊕ (WeightedNewLCAccess c t r ⊕ Fin 1) :=
    {
    toFun
      | .origin q => Sum.inl q
      | .graph q => Sum.inr (Sum.inl q)
      | .final => Sum.inr (Sum.inr 0)
    invFun
      | Sum.inl q => .origin q
      | Sum.inr (Sum.inl q) => .graph q
      | Sum.inr (Sum.inr _) => .final
    left_inv := by
      intro q
      cases q <;> rfl
    right_inv := by
      intro q
      rcases q with q | ⟨q | q⟩
      · rfl
      · rfl
      · fin_cases q
        rfl
    }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_fin]
  rw [card_weightedNewLCAccess c t r hr]
  omega

/-- The reads of Algorithm 8's first ZERO call (Line 7) in the binary proof. Its source word is
Line 4's self-corrected validity word, so the final read becomes two reads of the `χ` table, at
the shifted query (`finalShift`) and at the shift `R` (`finalResidual`). -/
inductive Algorithm8ValidityZeroAccess (c t : ℕ) where
  | origin (q : WeightedNewLCAccess c t 1)
  | graph (q : WeightedNewLCAccess c t 1)
  | finalShift
  | finalResidual
  deriving Fintype

/-- The first ZERO call makes `6c + 24` reads: two degree-one NewLC calls and two reads for the
self-corrected source word. -/
theorem card_algorithm8ValidityZeroAccess (c t : ℕ) :
    Fintype.card (Algorithm8ValidityZeroAccess c t) = 6 * c + 24 := by
  let e : Algorithm8ValidityZeroAccess c t ≃
      WeightedNewLCAccess c t 1 ⊕ (WeightedNewLCAccess c t 1 ⊕ Fin 2) :=
    {
    toFun
      | .origin q => Sum.inl q
      | .graph q => Sum.inr (Sum.inl q)
      | .finalShift => Sum.inr (Sum.inr 0)
      | .finalResidual => Sum.inr (Sum.inr 1)
    invFun
      | Sum.inl q => .origin q
      | Sum.inr (Sum.inl q) => .graph q
      | Sum.inr (Sum.inr i) => if i = 0 then .finalShift else .finalResidual
    left_inv := by
      intro q
      cases q <;> rfl
    right_inv := by
      intro q
      rcases q with q | ⟨q | i⟩
      · rfl
      · rfl
      · fin_cases i <;> rfl
    }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_fin]
  rw [card_weightedNewLCAccess c t 1 (by omega)]
  omega

/-- The proof position read by each read of the first ZERO call, for the shift `R`, the point `a`,
the query `L` and the sample `s`. -/
def Algorithm8ValidityZeroAccess.eval {m m1 c t : ℕ}
    [Algebra (ZMod 2) F]
    (Z : (Fin m → F) → Fin m → F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (R : DegreeHadamardQuery t 3) (a : Fin m → F) (L : HomogeneousHadamardQuery t)
    (s : WeightedNewLCTestSample (F := F) (m + m) m1 c t 1) :
    Algorithm8ValidityZeroAccess c t → Algorithm8CorrectedProofIndex (F := F) m m1 c t
  | .origin q =>
    match q.eval basis zeta (by omega) (zeroGridOrigin a) L s with
    | Sum.inl q => Sum.inr (Sum.inr (Sum.inl q))
    | Sum.inr q => Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))
  | .graph q =>
    match q.eval basis zeta (by omega) (zeroGridGraphPoint Z a) L s with
    | Sum.inl q => Sum.inr (Sum.inr (Sum.inl q))
    | Sum.inr q => Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))
  | .finalShift => Sum.inl (a,
      algorithm8ValidityLiftQuery basis (homogeneousHadamardDegreeQuery (by omega) L) + R)
  | .finalResidual => Sum.inl (a, R)

/-- If two binary proofs agree at every position read by the first ZERO call, the call makes the
same decision on both. -/
theorem algorithm8ValidityZeroReject_eq_of_schedule {m m1 c t : ℕ}
    [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (proof₁ proof₂ : Algorithm8CorrectedProof (F := F) m m1 c t)
    (R : DegreeHadamardQuery t 3)
    (a : Fin m → F) (L : HomogeneousHadamardQuery t)
    (s : WeightedNewLCTestSample (F := F) (m + m) m1 c t 1)
    (hagree : ∀ q : Algorithm8ValidityZeroAccess c t,
      proof₁ (q.eval (zeroGridVanishingEvaluationMap (m := m) H) basis zeta R a L s) =
        proof₂ (q.eval (zeroGridVanishingEvaluationMap (m := m) H) basis zeta R a L s)) :
    zeroGridReject (zeroGridVanishingEvaluationMap (m := m) H) basis zeta (by omega)
      (algorithm8ValidityReceivedOracle basis (algorithm8CorrectedReceivedChiOfProof proof₁) R)
      (algorithm8CorrectedValCertificateOfProof proof₁)
      (algorithm8CorrectedValCertificateLinesOfProof proof₁) a L s ↔
    zeroGridReject (zeroGridVanishingEvaluationMap (m := m) H) basis zeta (by omega)
      (algorithm8ValidityReceivedOracle basis (algorithm8CorrectedReceivedChiOfProof proof₂) R)
      (algorithm8CorrectedValCertificateOfProof proof₂)
      (algorithm8CorrectedValCertificateLinesOfProof proof₂) a L s := by
  let Z : (Fin m → F) → Fin m → F := zeroGridVanishingEvaluationMap H
  apply zeroGridReject_eq_of_schedule
  intro q
  cases q with
  | origin q =>
    cases hq : q.eval basis zeta (by omega) (zeroGridOrigin a) L s with
    | inl q' =>
      simp only [ZeroGridAccess.eval, Z, hq]
      change proof₁ (Sum.inr (Sum.inr (Sum.inl q'))) =
        proof₂ (Sum.inr (Sum.inr (Sum.inl q')))
      simpa [Algorithm8ValidityZeroAccess.eval, Z, hq] using hagree (.origin q)
    | inr q' =>
      simp only [ZeroGridAccess.eval, Z, hq]
      change proof₁ (Sum.inr (Sum.inr (Sum.inr (Sum.inl q')))) =
        proof₂ (Sum.inr (Sum.inr (Sum.inr (Sum.inl q'))))
      simpa [Algorithm8ValidityZeroAccess.eval, Z, hq] using hagree (.origin q)
  | graph q =>
    cases hq : q.eval basis zeta (by omega) (zeroGridGraphPoint Z a) L s with
    | inl q' =>
      simp only [ZeroGridAccess.eval, Z, hq]
      change proof₁ (Sum.inr (Sum.inr (Sum.inl q'))) =
        proof₂ (Sum.inr (Sum.inr (Sum.inl q')))
      simpa [Algorithm8ValidityZeroAccess.eval, Z, hq] using hagree (.graph q)
    | inr q' =>
      simp only [ZeroGridAccess.eval, Z, hq]
      change proof₁ (Sum.inr (Sum.inr (Sum.inr (Sum.inl q')))) =
        proof₂ (Sum.inr (Sum.inr (Sum.inr (Sum.inl q'))))
      simpa [Algorithm8ValidityZeroAccess.eval, Z, hq] using hagree (.graph q)
  | final =>
    unfold algorithm8ValidityReceivedOracle degreeHadamardSelfCorrect
      algorithm8CorrectedReceivedChiOfProof
    change proof₁ (Sum.inl (a,
        algorithm8ValidityLiftQuery basis (homogeneousHadamardDegreeQuery (by omega) L) + R)) -
      proof₁ (Sum.inl (a, R)) =
      proof₂ (Sum.inl (a,
        algorithm8ValidityLiftQuery basis (homogeneousHadamardDegreeQuery (by omega) L) + R)) -
      proof₂ (Sum.inl (a, R))
    rw [show proof₁ (Sum.inl (a,
          algorithm8ValidityLiftQuery basis (homogeneousHadamardDegreeQuery (by omega) L) + R)) =
        proof₂ (Sum.inl (a,
          algorithm8ValidityLiftQuery basis (homogeneousHadamardDegreeQuery (by omega) L) + R)) by
          simpa [Algorithm8ValidityZeroAccess.eval, Z] using hagree .finalShift,
      show proof₁ (Sum.inl (a, R)) = proof₂ (Sum.inl (a, R)) by
          simpa [Algorithm8ValidityZeroAccess.eval, Z] using hagree .finalResidual]

/-- The reads of Algorithm 8's second ZERO call (Line 9) in the binary proof. As for the first, the
final read becomes two reads of the colour-difference table, at the shifted query and at the
shift `R`. -/
inductive Algorithm8PropernessZeroAccess (c t : ℕ) where
  | origin (q : WeightedNewLCAccess c t 1)
  | graph (q : WeightedNewLCAccess c t 1)
  | finalShift
  | finalResidual
  deriving Fintype

/-- The second ZERO call makes `6c + 24` reads. -/
theorem card_algorithm8PropernessZeroAccess (c t : ℕ) :
    Fintype.card (Algorithm8PropernessZeroAccess c t) = 6 * c + 24 := by
  let e : Algorithm8PropernessZeroAccess c t ≃
      WeightedNewLCAccess c t 1 ⊕ (WeightedNewLCAccess c t 1 ⊕ Fin 2) :=
    {
    toFun
      | .origin q => Sum.inl q
      | .graph q => Sum.inr (Sum.inl q)
      | .finalShift => Sum.inr (Sum.inr 0)
      | .finalResidual => Sum.inr (Sum.inr 1)
    invFun
      | Sum.inl q => .origin q
      | Sum.inr (Sum.inl q) => .graph q
      | Sum.inr (Sum.inr i) => if i = 0 then .finalShift else .finalResidual
    left_inv := by
      intro q
      cases q <;> rfl
    right_inv := by
      intro q
      rcases q with q | ⟨q | i⟩
      · rfl
      · rfl
      · fin_cases i <;> rfl
    }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_fin]
  rw [card_weightedNewLCAccess c t 1 (by omega)]
  omega

/-- The proof position read by each read of the second ZERO call. -/
def Algorithm8PropernessZeroAccess.eval {m m1 c t : ℕ}
    [Algebra (ZMod 2) F]
    (Z : (Fin (m + m) → F) → Fin (m + m) → F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (R : DegreeHadamardQuery t 3) (a : Fin (m + m) → F)
    (L : HomogeneousHadamardQuery t)
    (s : WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1) :
    Algorithm8PropernessZeroAccess c t → Algorithm8CorrectedProofIndex (F := F) m m1 c t
  | .origin q =>
    match q.eval basis zeta (by omega) (zeroGridOrigin a) L s with
    | Sum.inl q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))))
    | Sum.inr q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q))))))
  | .graph q =>
    match q.eval basis zeta (by omega) (zeroGridGraphPoint Z a) L s with
    | Sum.inl q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))))
    | Sum.inr q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q))))))
  | .finalShift => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (a,
      algorithm8PropernessAffineLiftQuery basis edgeIndicator a
        (homogeneousHadamardDegreeQuery (by omega) L) + R)))))
  | .finalResidual => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (a, R)))))

/-- If two binary proofs agree at every position read by the second ZERO call, the call makes the
same decision on both. -/
theorem algorithm8PropernessZeroReject_eq_of_schedule {m m1 c t : ℕ}
    [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (proof₁ proof₂ : Algorithm8CorrectedProof (F := F) m m1 c t)
    (R : DegreeHadamardQuery t 3)
    (a : Fin (m + m) → F) (L : HomogeneousHadamardQuery t)
    (s : WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1)
    (hagree : ∀ q : Algorithm8PropernessZeroAccess c t,
      proof₁ (q.eval (zeroGridVanishingEvaluationMap (m := m + m) H) basis zeta
        edgeIndicator R a L s) =
      proof₂ (q.eval (zeroGridVanishingEvaluationMap (m := m + m) H) basis zeta
        edgeIndicator R a L s)) :
    zeroGridReject (zeroGridVanishingEvaluationMap (m := m + m) H) basis zeta (by omega)
      (algorithm8PropernessReceivedOracle basis edgeIndicator
        (algorithm8CorrectedColorDifferenceOfProof proof₁) R)
      (algorithm8CorrectedPropernessCertificateOfProof proof₁)
      (algorithm8CorrectedPropernessCertificateLinesOfProof proof₁) a L s ↔
    zeroGridReject (zeroGridVanishingEvaluationMap (m := m + m) H) basis zeta (by omega)
      (algorithm8PropernessReceivedOracle basis edgeIndicator
        (algorithm8CorrectedColorDifferenceOfProof proof₂) R)
      (algorithm8CorrectedPropernessCertificateOfProof proof₂)
      (algorithm8CorrectedPropernessCertificateLinesOfProof proof₂) a L s := by
  let Z : (Fin (m + m) → F) → Fin (m + m) → F := zeroGridVanishingEvaluationMap H
  apply zeroGridReject_eq_of_schedule
  intro q
  cases q with
  | origin q =>
    cases hq : q.eval basis zeta (by omega) (zeroGridOrigin a) L s with
    | inl q' =>
      simp only [ZeroGridAccess.eval, Z, hq]
      change proof₁ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q'))))))) =
        proof₂ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q')))))))
      simpa [Algorithm8PropernessZeroAccess.eval, Z, hq] using hagree (.origin q)
    | inr q' =>
      simp only [ZeroGridAccess.eval, Z, hq]
      change proof₁ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q'))))))) =
        proof₂ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q')))))))
      simpa [Algorithm8PropernessZeroAccess.eval, Z, hq] using hagree (.origin q)
  | graph q =>
    cases hq : q.eval basis zeta (by omega) (zeroGridGraphPoint Z a) L s with
    | inl q' =>
      simp only [ZeroGridAccess.eval, Z, hq]
      change proof₁ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q'))))))) =
        proof₂ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q')))))))
      simpa [Algorithm8PropernessZeroAccess.eval, Z, hq] using hagree (.graph q)
    | inr q' =>
      simp only [ZeroGridAccess.eval, Z, hq]
      change proof₁ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q'))))))) =
        proof₂ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q')))))))
      simpa [Algorithm8PropernessZeroAccess.eval, Z, hq] using hagree (.graph q)
  | final =>
    simp only [ZeroGridAccess.eval]
    let Q : DegreeHadamardQuery t 1 := homogeneousHadamardDegreeQuery (by omega) L
    let shiftIndex : Algorithm8CorrectedProofIndex (F := F) m m1 c t :=
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
        (a, algorithm8PropernessAffineLiftQuery basis edgeIndicator a Q + R)))))
    let residualIndex : Algorithm8CorrectedProofIndex (F := F) m m1 c t :=
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (a, R)))))
    have hshift : proof₁ shiftIndex = proof₂ shiftIndex := by
      simpa [Algorithm8PropernessZeroAccess.eval, Z, Q, shiftIndex] using hagree .finalShift
    have hresidual : proof₁ residualIndex = proof₂ residualIndex := by
      simpa [Algorithm8PropernessZeroAccess.eval, Z, residualIndex] using hagree .finalResidual
    have hdiff : proof₁ shiftIndex - proof₁ residualIndex =
        proof₂ shiftIndex - proof₂ residualIndex := by
      rw [hshift, hresidual]
    simpa [algorithm8PropernessReceivedOracle, degreeHadamardSelfCorrect,
      algorithm8CorrectedColorDifferenceOfProof, Q, shiftIndex, residualIndex] using hdiff

/-- The reads of the corrected Algorithm 8: the reads of the four Line 6 NewLDT calls, of the two
ZERO calls, and the three reads of the Line 8 check (`χ'(a, b)`, `χ(a)` and `χ(b)`). -/
inductive Algorithm8CorrectedGlobalAccess (c t : ℕ) where
  | chiLDT (q : WeightedNewLDTAccess c t 3)
  | validityCertificateLDT (q : WeightedNewLDTAccess c t 1)
  | colorDifferenceLDT (q : WeightedNewLDTAccess c t 3)
  | propernessCertificateLDT (q : WeightedNewLDTAccess c t 1)
  | validityZero (q : Algorithm8ValidityZeroAccess c t)
  | propernessZero (q : Algorithm8PropernessZeroAccess c t)
  | line8ColorDifference
  | line8FirstColour
  | line8SecondColour
  deriving Fintype

/-- The corrected Algorithm 8 makes `20c + 131` reads of its binary proof. Two reads may hit the
same position, so this also bounds the number of distinct positions read. -/
theorem card_algorithm8CorrectedGlobalAccess (c t : ℕ) :
    Fintype.card (Algorithm8CorrectedGlobalAccess c t) = 20 * c + 131 := by
  let e : Algorithm8CorrectedGlobalAccess c t ≃
      WeightedNewLDTAccess c t 3 ⊕
        (WeightedNewLDTAccess c t 1 ⊕
          (WeightedNewLDTAccess c t 3 ⊕
            (WeightedNewLDTAccess c t 1 ⊕
              (Algorithm8ValidityZeroAccess c t ⊕
                (Algorithm8PropernessZeroAccess c t ⊕ Fin 3))))) :=
    {
    toFun
      | .chiLDT q => Sum.inl q
      | .validityCertificateLDT q => Sum.inr (Sum.inl q)
      | .colorDifferenceLDT q => Sum.inr (Sum.inr (Sum.inl q))
      | .propernessCertificateLDT q => Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))
      | .validityZero q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))
      | .propernessZero q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))))
      | .line8ColorDifference => Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr 0)))))
      | .line8FirstColour => Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr 1)))))
      | .line8SecondColour => Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr 2)))))
    invFun
      | Sum.inl q => .chiLDT q
      | Sum.inr (Sum.inl q) => .validityCertificateLDT q
      | Sum.inr (Sum.inr (Sum.inl q)) => .colorDifferenceLDT q
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl q))) => .propernessCertificateLDT q
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))) => .validityZero q
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))) => .propernessZero q
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) =>
        match i.1 with
        | 0 => .line8ColorDifference
        | 1 => .line8FirstColour
        | _ => .line8SecondColour
    left_inv := by
      intro q
      cases q <;> rfl
    right_inv := by
      intro q
      rcases q with q | ⟨q | ⟨q | ⟨q | ⟨q | ⟨q | q⟩⟩⟩⟩⟩
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · fin_cases q <;> rfl
    }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_fin]
  rw [card_weightedNewLDTAccess c t 3 (by omega),
    card_weightedNewLDTAccess c t 1 (by omega),
    card_algorithm8ValidityZeroAccess, card_algorithm8PropernessZeroAccess]
  omega

/-- The proof position read by each read of the corrected Algorithm 8 on the random tape `s`. -/
def Algorithm8CorrectedGlobalAccess.eval {m m1 c t : ℕ}
    [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (s : Algorithm8Sample (F := F) m m1 c t) :
    Algorithm8CorrectedGlobalAccess c t → Algorithm8CorrectedProofIndex (F := F) m m1 c t
  | .chiLDT q =>
    match q.eval basis zeta (by omega) s.2.2.1 with
    | Sum.inl q => Sum.inl q
    | Sum.inr q => Sum.inr (Sum.inl q)
  | .validityCertificateLDT q =>
    match q.eval basis zeta (by omega) s.2.2.2.1 with
    | Sum.inl q => Sum.inr (Sum.inr (Sum.inl q))
    | Sum.inr q => Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))
  | .colorDifferenceLDT q =>
    match q.eval basis zeta (by omega) s.2.2.2.2.1 with
    | Sum.inl q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))
    | Sum.inr q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))))
  | .propernessCertificateLDT q =>
    match q.eval basis zeta (by omega) s.2.2.2.2.2.1 with
    | Sum.inl q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))))
    | Sum.inr q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q))))))
  | .validityZero q => q.eval (zeroGridVanishingEvaluationMap H) basis zeta s.1
      s.2.1.1 s.2.1.2.1 s.2.1.2.2
  | .propernessZero q => q.eval (zeroGridVanishingEvaluationMap (m := m + m) H)
      basis zeta edgeIndicator s.1
      s.2.2.2.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.2.2.2.2
  | .line8ColorDifference => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
      (Fin.addCases s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.1,
        homogeneousHadamardDegreeQuery (by omega) s.2.2.2.2.2.2.2.2.1)))))
  | .line8FirstColour => Sum.inl (s.2.2.2.2.2.2.1,
      homogeneousHadamardDegreeQuery (by omega) s.2.2.2.2.2.2.2.2.1)
  | .line8SecondColour => Sum.inl (s.2.2.2.2.2.2.2.1,
      homogeneousHadamardDegreeQuery (by omega) s.2.2.2.2.2.2.2.2.1)

/-- If two binary proofs agree at every position read by the corrected Algorithm 8 on `s`, it makes
the same decision on both. -/
theorem algorithm8CorrectedGlobalRejectOfProof_eq_of_schedule
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (proof₁ proof₂ : Algorithm8CorrectedProof (F := F) m m1 c t)
    (s : Algorithm8Sample (F := F) m m1 c t)
    (hagree : ∀ q : Algorithm8CorrectedGlobalAccess c t,
      proof₁ (q.eval H basis zeta edgeIndicator s) =
        proof₂ (q.eval H basis zeta edgeIndicator s)) :
    algorithm8CorrectedGlobalRejectOfProof H basis zeta edgeIndicator proof₁ s ↔
      algorithm8CorrectedGlobalRejectOfProof H basis zeta edgeIndicator proof₂ s := by
  have hchi := weightedNewLDTReject_eq_of_schedule basis zeta (by omega)
    (algorithm8CorrectedReceivedChiOfProof proof₁)
    (algorithm8CorrectedReceivedChiOfProof proof₂)
    (algorithm8CorrectedChiLinesOfProof proof₁)
    (algorithm8CorrectedChiLinesOfProof proof₂) s.2.2.1 (by
      intro q
      cases hq : q.eval basis zeta (by omega) s.2.2.1 with
      | inl q' =>
        change proof₁ (Sum.inl q') = proof₂ (Sum.inl q')
        simpa [Algorithm8CorrectedGlobalAccess.eval, hq] using hagree (.chiLDT q)
      | inr q' =>
        change proof₁ (Sum.inr (Sum.inl q')) = proof₂ (Sum.inr (Sum.inl q'))
        simpa [Algorithm8CorrectedGlobalAccess.eval, hq] using hagree (.chiLDT q))
  have hval := weightedNewLDTReject_eq_of_schedule basis zeta (by omega)
    (algorithm8CorrectedValCertificateOfProof proof₁)
    (algorithm8CorrectedValCertificateOfProof proof₂)
    (algorithm8CorrectedValCertificateLinesOfProof proof₁)
    (algorithm8CorrectedValCertificateLinesOfProof proof₂) s.2.2.2.1 (by
      intro q
      cases hq : q.eval basis zeta (by omega) s.2.2.2.1 with
      | inl q' =>
        change proof₁ (Sum.inr (Sum.inr (Sum.inl q'))) =
          proof₂ (Sum.inr (Sum.inr (Sum.inl q')))
        simpa [Algorithm8CorrectedGlobalAccess.eval, hq] using hagree (.validityCertificateLDT q)
      | inr q' =>
        change proof₁ (Sum.inr (Sum.inr (Sum.inr (Sum.inl q')))) =
          proof₂ (Sum.inr (Sum.inr (Sum.inr (Sum.inl q'))))
        simpa [Algorithm8CorrectedGlobalAccess.eval, hq] using hagree (.validityCertificateLDT q))
  have hcolor := weightedNewLDTReject_eq_of_schedule basis zeta (by omega)
    (algorithm8CorrectedColorDifferenceOfProof proof₁)
    (algorithm8CorrectedColorDifferenceOfProof proof₂)
    (algorithm8CorrectedColorDifferenceLinesOfProof proof₁)
    (algorithm8CorrectedColorDifferenceLinesOfProof proof₂) s.2.2.2.2.1 (by
      intro q
      cases hq : q.eval basis zeta (by omega) s.2.2.2.2.1 with
      | inl q' =>
        change proof₁ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q'))))) =
          proof₂ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q')))))
        simpa [Algorithm8CorrectedGlobalAccess.eval, hq] using hagree (.colorDifferenceLDT q)
      | inr q' =>
        change proof₁ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q')))))) =
          proof₂ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q'))))))
        simpa [Algorithm8CorrectedGlobalAccess.eval, hq] using hagree (.colorDifferenceLDT q))
  have hproper := weightedNewLDTReject_eq_of_schedule basis zeta (by omega)
    (algorithm8CorrectedPropernessCertificateOfProof proof₁)
    (algorithm8CorrectedPropernessCertificateOfProof proof₂)
    (algorithm8CorrectedPropernessCertificateLinesOfProof proof₁)
    (algorithm8CorrectedPropernessCertificateLinesOfProof proof₂) s.2.2.2.2.2.1 (by
      intro q
      cases hq : q.eval basis zeta (by omega) s.2.2.2.2.2.1 with
      | inl q' =>
        change proof₁ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q'))))))) =
          proof₂ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q')))))))
        simpa [Algorithm8CorrectedGlobalAccess.eval, hq] using hagree (.propernessCertificateLDT q)
      | inr q' =>
        change proof₁ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q'))))))) =
          proof₂ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q')))))))
        simpa [Algorithm8CorrectedGlobalAccess.eval, hq] using hagree (.propernessCertificateLDT q))
  have hvalidity := algorithm8ValidityZeroReject_eq_of_schedule H basis zeta proof₁ proof₂ s.1
    s.2.1.1 s.2.1.2.1 s.2.1.2.2 (by
      intro q
      simpa [Algorithm8CorrectedGlobalAccess.eval] using hagree (.validityZero q))
  have hproperness := algorithm8PropernessZeroReject_eq_of_schedule H basis zeta edgeIndicator
    proof₁ proof₂ s.1 s.2.2.2.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.2.2.2.1
    s.2.2.2.2.2.2.2.2.2.2.2 (by
      intro q
      simpa [Algorithm8CorrectedGlobalAccess.eval] using hagree (.propernessZero q))
  have hline8Color : algorithm8CorrectedColorDifferenceOfProof proof₁
      (Fin.addCases s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.1)
      (homogeneousHadamardDegreeQuery (by omega) s.2.2.2.2.2.2.2.2.1) =
      algorithm8CorrectedColorDifferenceOfProof proof₂
        (Fin.addCases s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.1)
        (homogeneousHadamardDegreeQuery (by omega) s.2.2.2.2.2.2.2.2.1) := by
    simpa [algorithm8CorrectedColorDifferenceOfProof,
      Algorithm8CorrectedGlobalAccess.eval] using hagree .line8ColorDifference
  have hline8First : algorithm8CorrectedReceivedChiOfProof proof₁ s.2.2.2.2.2.2.1
      (homogeneousHadamardDegreeQuery (by omega) s.2.2.2.2.2.2.2.2.1) =
      algorithm8CorrectedReceivedChiOfProof proof₂ s.2.2.2.2.2.2.1
        (homogeneousHadamardDegreeQuery (by omega) s.2.2.2.2.2.2.2.2.1) := by
    simpa [algorithm8CorrectedReceivedChiOfProof,
      Algorithm8CorrectedGlobalAccess.eval] using hagree .line8FirstColour
  have hline8Second : algorithm8CorrectedReceivedChiOfProof proof₁ s.2.2.2.2.2.2.2.1
      (homogeneousHadamardDegreeQuery (by omega) s.2.2.2.2.2.2.2.2.1) =
      algorithm8CorrectedReceivedChiOfProof proof₂ s.2.2.2.2.2.2.2.1
        (homogeneousHadamardDegreeQuery (by omega) s.2.2.2.2.2.2.2.2.1) := by
    simpa [algorithm8CorrectedReceivedChiOfProof,
      Algorithm8CorrectedGlobalAccess.eval] using hagree .line8SecondColour
  unfold algorithm8CorrectedGlobalRejectOfProof algorithm8CorrectedGlobalRejectEvent
  unfold algorithm8CorrectedLine6Reject
  rw [hchi, hval, hcolor, hproper, hvalidity, hline8Color, hline8First, hline8Second,
    hproperness]

end

end
end PCP.ABSSW
