import PCP.ABSSW.Algorithm8.Corrected.Proof

/-!
# Query sets of the subroutines of the corrected Algorithm 8

For each subroutine of the corrected Algorithm 8 (Section 7 of
Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *A simple algebraic proof of the PCP theorem*,
ECCC TR26-134), this file defines the finite set of table positions it reads on a given sample,
proves that its decision depends only on the table values at those positions, and bounds the
number of positions. The subroutines are the degree-Hadamard test (Algorithm 3, at most
`2r + 4` reads), the barycentric syntactic check (`c + 2` reads), local correction along
`u + ζ^i v` (`c + 1` reads), the corrected low-degree test NewLDT (Algorithm 5, at most
`4r + 2c + 12` reads), the corrected local-correction test NewLC (Algorithm 6, at most
`2r + 3c + 9` reads) and ZERO (at most `4r + 6c + 19` reads).
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- The positions of the degree-Hadamard table read by the degree-Hadamard test (Algorithm 3) on
one sample. -/
def degreeHadamardTestQueryTrace {t r : ℕ} (hr : 1 ≤ r)
    (s : DegreeHadamardTestSample t r) : Finset (DegreeHadamardQuery t r) :=
  ({s.1 + s.2.1, s.1, s.2.1,
      degreeHadamardOneQuery t r + s.1,
      degreeHadamardTestSampleL hr s + s.1,
      degreeHadamardTestSampleL hr s} : Finset (DegreeHadamardQuery t r)) ∪
    (Finset.univ.biUnion fun j : Fin (r - 1) =>
      {degreeHadamardQueryMul (degreeHadamardTestSampleL hr s)
          (degreeHadamardTestSampleP hr s j)
          (degreeHadamardTestSample_mul_degree_le hr s j) + s.1,
        degreeHadamardTestSampleP hr s j + s.1})

/-- If two words agree on the positions read by Algorithm 3 on a sample, the test makes the same
decision on both. -/
theorem degreeHadamardTestAccept_eq_of_eqOn {t r : ℕ} (hr : 1 ≤ r)
    (f g : DegreeHadamardQuery t r → ZMod 2)
    (s : DegreeHadamardTestSample t r)
    (hfg : ∀ q ∈ degreeHadamardTestQueryTrace hr s, f q = g q) :
    degreeHadamardTestAccept hr f s ↔ degreeHadamardTestAccept hr g s := by
  have hsum : f (s.1 + s.2.1) = g (s.1 + s.2.1) := by
    apply hfg
    simp [degreeHadamardTestQueryTrace]
  have hbase : f s.1 = g s.1 := by
    apply hfg
    simp [degreeHadamardTestQueryTrace]
  have hshift : f s.2.1 = g s.2.1 := by
    apply hfg
    simp [degreeHadamardTestQueryTrace]
  have hone : f (degreeHadamardOneQuery t r + s.1) =
      g (degreeHadamardOneQuery t r + s.1) := by
    apply hfg
    simp [degreeHadamardTestQueryTrace]
  have hlineShift : f (degreeHadamardTestSampleL hr s + s.1) =
      g (degreeHadamardTestSampleL hr s + s.1) := by
    apply hfg
    simp [degreeHadamardTestQueryTrace]
  have hline : f (degreeHadamardTestSampleL hr s) =
      g (degreeHadamardTestSampleL hr s) := by
    apply hfg
    simp [degreeHadamardTestQueryTrace]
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
      apply hfg
      simp only [degreeHadamardTestQueryTrace, Finset.mem_union,
        Finset.mem_biUnion]
      right
      exact ⟨j, Finset.mem_univ _, by simp⟩
    have hpoint : f (degreeHadamardTestSampleP hr s j + s.1) =
        g (degreeHadamardTestSampleP hr s j + s.1) := by
      apply hfg
      simp only [degreeHadamardTestQueryTrace, Finset.mem_union,
        Finset.mem_biUnion]
      right
      exact ⟨j, Finset.mem_univ _, by simp⟩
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
      apply hfg
      simp only [degreeHadamardTestQueryTrace, Finset.mem_union,
        Finset.mem_biUnion]
      right
      exact ⟨j, Finset.mem_univ _, by simp⟩
    have hpoint : f (degreeHadamardTestSampleP hr s j + s.1) =
        g (degreeHadamardTestSampleP hr s j + s.1) := by
      apply hfg
      simp only [degreeHadamardTestQueryTrace, Finset.mem_union,
        Finset.mem_biUnion]
      right
      exact ⟨j, Finset.mem_univ _, by simp⟩
    rw [hmul, hbase, hlineShift, hpoint]
    exact haccept.2.2.2 j

/-- Algorithm 3 reads at most `2*r + 4` coordinates of its input word. -/
theorem degreeHadamardTestQueryTrace_card_le {t r : ℕ} (hr : 1 ≤ r)
    (s : DegreeHadamardTestSample t r) :
    (degreeHadamardTestQueryTrace hr s).card ≤ 2 * r + 4 := by
  classical
  let fixed : Finset (DegreeHadamardQuery t r) :=
    {s.1 + s.2.1, s.1, s.2.1,
      degreeHadamardOneQuery t r + s.1,
      degreeHadamardTestSampleL hr s + s.1,
      degreeHadamardTestSampleL hr s}
  let tail : Finset (DegreeHadamardQuery t r) :=
    Finset.univ.biUnion fun j : Fin (r - 1) =>
      {degreeHadamardQueryMul (degreeHadamardTestSampleL hr s)
          (degreeHadamardTestSampleP hr s j)
          (degreeHadamardTestSample_mul_degree_le hr s j) + s.1,
        degreeHadamardTestSampleP hr s j + s.1}
  change (fixed ∪ tail).card ≤ 2 * r + 4
  have hfixed : fixed.card ≤ 6 := by
    dsimp [fixed]
    calc
      ({s.1 + s.2.1, s.1, s.2.1,
        degreeHadamardOneQuery t r + s.1,
        degreeHadamardTestSampleL hr s + s.1,
        degreeHadamardTestSampleL hr s} : Finset (DegreeHadamardQuery t r)).card ≤
          ({s.1, s.2.1, degreeHadamardOneQuery t r + s.1,
            degreeHadamardTestSampleL hr s + s.1,
            degreeHadamardTestSampleL hr s} : Finset (DegreeHadamardQuery t r)).card + 1 :=
            Finset.card_insert_le _ _
      _ ≤ (({s.2.1, degreeHadamardOneQuery t r + s.1,
          degreeHadamardTestSampleL hr s + s.1,
          degreeHadamardTestSampleL hr s} : Finset (DegreeHadamardQuery t r)).card + 1) + 1 :=
            Nat.succ_le_succ (Finset.card_insert_le _ _)
      _ ≤ ((({degreeHadamardOneQuery t r + s.1,
          degreeHadamardTestSampleL hr s + s.1,
          degreeHadamardTestSampleL hr s} : Finset (DegreeHadamardQuery t r)).card + 1) + 1) + 1 :=
            Nat.succ_le_succ (Nat.succ_le_succ (Finset.card_insert_le _ _))
      _ ≤ (((( ({degreeHadamardTestSampleL hr s + s.1,
          degreeHadamardTestSampleL hr s} : Finset (DegreeHadamardQuery t r)).card + 1) + 1) + 1) + 1) :=
            Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Finset.card_insert_le _ _)))
      _ ≤ ((((( ({degreeHadamardTestSampleL hr s} : Finset (DegreeHadamardQuery t r)).card + 1) + 1) + 1) + 1) + 1) :=
            Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
              (Nat.succ_le_succ (Finset.card_insert_le _ _))))
      _ = 6 := by simp
  have htail : tail.card ≤ 2 * (r - 1) := by
    dsimp [tail]
    calc
      (Finset.univ.biUnion fun j : Fin (r - 1) =>
        {degreeHadamardQueryMul (degreeHadamardTestSampleL hr s)
            (degreeHadamardTestSampleP hr s j)
            (degreeHadamardTestSample_mul_degree_le hr s j) + s.1,
          degreeHadamardTestSampleP hr s j + s.1}).card ≤
          ∑ j ∈ (Finset.univ : Finset (Fin (r - 1))),
            ({degreeHadamardQueryMul (degreeHadamardTestSampleL hr s)
                (degreeHadamardTestSampleP hr s j)
                (degreeHadamardTestSample_mul_degree_le hr s j) + s.1,
              degreeHadamardTestSampleP hr s j + s.1} : Finset (DegreeHadamardQuery t r)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin (r - 1))), 2 := by
        gcongr with j hj
        exact Finset.card_insert_le _ _ |>.trans (by simp)
      _ = 2 * (r - 1) := by simp [Nat.mul_comm]
  calc
    (fixed ∪ tail).card ≤ fixed.card + tail.card := Finset.card_union_le _ _
    _ ≤ 6 + 2 * (r - 1) := Nat.add_le_add hfixed htail
    _ ≤ 2 * r + 4 := by omega

/-- The `c + 2` positions read by the barycentric syntactic check: for each `i`, the point
`u + α_i v` together with the homogeneous query `L` scaled by the barycentric coefficient of
`α_i`. -/
noncomputable def weightedLowDegreeBinaryQueryTrace {ι : Type*} {c t r : ℕ}
    [Algebra (ZMod 2) F] (basis : Module.Basis (Fin t) (ZMod 2) F)
    (hr : 1 ≤ r) (alpha : Fin (c + 2) ↪ F)
    (u v : ι → F) (L : HomogeneousHadamardQuery t) :
    Finset ((ι → F) × DegreeHadamardQuery t r) := by
  classical
  exact Finset.univ.image fun i : Fin (c + 2) =>
    (fun j => u j + alpha i * v j,
      homogeneousHadamardDegreeQuery hr
        (homogeneousHadamardQueryFieldMul basis
          (weightedBarycentricCoefficient alpha i) L))

/-- If two tables agree on the positions of `weightedLowDegreeBinaryQueryTrace`, the barycentric
syntactic check computes the same value on both. -/
theorem weightedLowDegreeBinaryTestValue_eq_of_eqOn
    {ι : Type*} {c t r : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (alpha : Fin (c + 2) ↪ F)
    (f g : (ι → F) → DegreeHadamardQuery t r → ZMod 2)
    (u v : ι → F) (L : HomogeneousHadamardQuery t)
    (hfg : ∀ q ∈ weightedLowDegreeBinaryQueryTrace basis hr alpha u v L,
      f q.1 q.2 = g q.1 q.2) :
    weightedLowDegreeBinaryTestValue basis hr alpha f u v L =
      weightedLowDegreeBinaryTestValue basis hr alpha g u v L := by
  classical
  unfold weightedLowDegreeBinaryTestValue
  apply Finset.sum_congr rfl
  intro i _
  exact hfg _ (by
    unfold weightedLowDegreeBinaryQueryTrace
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

/-- A barycentric syntax check makes at most `c + 2` table reads. -/
theorem weightedLowDegreeBinaryQueryTrace_card_le {ι : Type*} {c t r : ℕ}
    [Algebra (ZMod 2) F] (basis : Module.Basis (Fin t) (ZMod 2) F)
    (hr : 1 ≤ r) (alpha : Fin (c + 2) ↪ F)
    (u v : ι → F) (L : HomogeneousHadamardQuery t) :
    (weightedLowDegreeBinaryQueryTrace basis hr alpha u v L).card ≤ c + 2 := by
  classical
  unfold weightedLowDegreeBinaryQueryTrace
  simpa using (Finset.card_image_le :
    (Finset.univ.image fun i : Fin (c + 2) =>
      (fun j => u j + alpha i * v j,
        homogeneousHadamardDegreeQuery hr
          (homogeneousHadamardQueryFieldMul basis
            (weightedBarycentricCoefficient alpha i) L))).card ≤
      (Finset.univ : Finset (Fin (c + 2))).card)

/-- The `c + 1` points `u + ζ^i v`, `1 ≤ i ≤ c + 1`, read by one local correction. -/
noncomputable def standardLocalCorrectionQueryTrace {ι : Type*} {c : ℕ}
    (zeta : F) (u v : ι → F) : Finset (ι → F) := by
  classical
  exact (Finset.range (c + 1)).image fun i =>
    fun j => u j + zeta ^ (i + 1) * v j

/-- If two functions agree on the points `u + ζ^i v`, local correction gives the same value on
both. -/
theorem standardLocalCorrectionValue_eq_of_eqOn
    {ι : Type*} {c : ℕ} (zeta : F)
    (f g : (ι → F) → ZMod 2) (u v : ι → F)
    (hfg : ∀ w ∈ standardLocalCorrectionQueryTrace (c := c) zeta u v,
      f w = g w) :
    standardLocalCorrectionValue (c := c) zeta f u v =
      standardLocalCorrectionValue (c := c) zeta g u v := by
  classical
  unfold standardLocalCorrectionValue
  apply Finset.sum_congr rfl
  intro i hi
  exact hfg _ (by
    unfold standardLocalCorrectionQueryTrace
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩)

/-- Local correction reads at most `c + 1` points. -/
theorem standardLocalCorrectionQueryTrace_card_le {ι : Type*} {c : ℕ}
    (zeta : F) (u v : ι → F) :
    (standardLocalCorrectionQueryTrace (c := c) zeta u v).card ≤ c + 1 := by
  classical
  unfold standardLocalCorrectionQueryTrace
  calc
    ((Finset.range (c + 1)).image fun i =>
        fun j => u j + zeta ^ (i + 1) * v j).card ≤
        (Finset.range (c + 1)).card := Finset.card_image_le
    _ = c + 1 := Finset.card_range _

/-- The positions read by one NewLDT call (Algorithm 5): positions of the point table (a point of
`F^m` and a query) or of the line table (a pair of points, a point of `F^(c × m1)` and a
query). -/
abbrev WeightedNewLDTQueryCoordinate (m m1 c t r : ℕ) : Type _ :=
  ((Fin m → F) × DegreeHadamardQuery t r) ⊕
    (((Fin m → F) × (Fin m → F)) ×
      ((Fin c × Fin m1 → F) × DegreeHadamardQuery t r))

/-- The positions read by one call of the corrected NewLDT (Algorithm 5) on a sample: the two
degree-Hadamard tests, the barycentric syntactic check, the local correction and the final
point-table read at `a + λb`. -/
noncomputable def weightedNewLDTQueryTrace {m m1 c t r : ℕ}
    [Algebra (ZMod 2) F] (basis : Module.Basis (Fin t) (ZMod 2) F)
    (zeta : F) (hr : 1 ≤ r)
    (s : NewLDTTestSample (F := F) m m1 c t r) :
    Finset (WeightedNewLDTQueryCoordinate (F := F) m m1 c t r) := by
  classical
  exact
    ((degreeHadamardTestQueryTrace hr s.baseHadamardSample).image fun q =>
      Sum.inl (s.a, q)) ∪
    ((degreeHadamardTestQueryTrace hr s.lineHadamardSample).image fun q =>
      Sum.inr ((s.a, s.b), (s.u, q))) ∪
    ((weightedLowDegreeBinaryQueryTrace basis hr s.alpha s.u s.v s.L).image fun q =>
      Sum.inr ((s.a, s.b), q)) ∪
    ((standardLocalCorrectionQueryTrace (c := c) zeta
      (setMultilinearPoint m1 c s.lambda) s.v).image fun w =>
      Sum.inr ((s.a, s.b), (w, homogeneousHadamardDegreeQuery hr s.L))) ∪
    {Sum.inl (fun i => s.a i + s.lambda * s.b i,
      homogeneousHadamardDegreeQuery hr s.L)}

/-- If two pairs of tables agree on `weightedNewLDTQueryTrace`, the corrected NewLDT makes the same
decision on both. -/
theorem weightedNewLDTReject_eq_of_eqOn {m m1 c t r : ℕ}
    [Algebra (ZMod 2) F] (basis : Module.Basis (Fin t) (ZMod 2) F)
    (zeta : F) (hr : 1 ≤ r)
    (f₁ f₂ : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g₁ g₂ : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (s : NewLDTTestSample (F := F) m m1 c t r)
    (hagree : ∀ q ∈ weightedNewLDTQueryTrace basis zeta hr s,
      match q with
      | Sum.inl q => f₁ q.1 q.2 = f₂ q.1 q.2
      | Sum.inr q => g₁ q.1 q.2.1 q.2.2 = g₂ q.1 q.2.1 q.2.2) :
    weightedNewLDTReject basis zeta hr f₁ g₁ s ↔
      weightedNewLDTReject basis zeta hr f₂ g₂ s := by
  classical
  have hbase : ∀ q ∈ degreeHadamardTestQueryTrace hr s.baseHadamardSample,
      f₁ s.a q = f₂ s.a q := by
    intro q hq
    exact hagree (Sum.inl (s.a, q)) (by
      simp [weightedNewLDTQueryTrace, hq])
  have hline : ∀ q ∈ degreeHadamardTestQueryTrace hr s.lineHadamardSample,
      g₁ (s.a, s.b) s.u q = g₂ (s.a, s.b) s.u q := by
    intro q hq
    exact hagree (Sum.inr ((s.a, s.b), (s.u, q))) (by
      simp [weightedNewLDTQueryTrace, hq])
  have hsyntax : ∀ q ∈ weightedLowDegreeBinaryQueryTrace basis hr s.alpha s.u s.v s.L,
      g₁ (s.a, s.b) q.1 q.2 = g₂ (s.a, s.b) q.1 q.2 := by
    intro q hq
    exact hagree (Sum.inr ((s.a, s.b), q)) (by
      simp [weightedNewLDTQueryTrace, hq])
  have hcorrection : ∀ w ∈ standardLocalCorrectionQueryTrace (c := c) zeta
      (setMultilinearPoint m1 c s.lambda) s.v,
      g₁ (s.a, s.b) w (homogeneousHadamardDegreeQuery hr s.L) =
        g₂ (s.a, s.b) w (homogeneousHadamardDegreeQuery hr s.L) := by
    intro w hw
    exact hagree (Sum.inr ((s.a, s.b),
      (w, homogeneousHadamardDegreeQuery hr s.L))) (by
        simp [weightedNewLDTQueryTrace, hw])
  have hfinal : f₁ (fun i => s.a i + s.lambda * s.b i)
      (homogeneousHadamardDegreeQuery hr s.L) =
      f₂ (fun i => s.a i + s.lambda * s.b i)
        (homogeneousHadamardDegreeQuery hr s.L) := by
    exact hagree (Sum.inl (fun i => s.a i + s.lambda * s.b i,
      homogeneousHadamardDegreeQuery hr s.L)) (by
        simp [weightedNewLDTQueryTrace])
  have hbaseAccept := degreeHadamardTestAccept_eq_of_eqOn hr
    (f₁ s.a) (f₂ s.a) s.baseHadamardSample hbase
  have hlineAccept := degreeHadamardTestAccept_eq_of_eqOn hr
    (g₁ (s.a, s.b) s.u) (g₂ (s.a, s.b) s.u) s.lineHadamardSample hline
  have hsyntaxValue := weightedLowDegreeBinaryTestValue_eq_of_eqOn basis hr s.alpha
    (g₁ (s.a, s.b)) (g₂ (s.a, s.b)) s.u s.v s.L hsyntax
  have hcorrectionValue := standardLocalCorrectionValue_eq_of_eqOn (c := c) zeta
    (fun w => g₁ (s.a, s.b) w (homogeneousHadamardDegreeQuery hr s.L))
    (fun w => g₂ (s.a, s.b) w (homogeneousHadamardDegreeQuery hr s.L))
    (setMultilinearPoint m1 c s.lambda) s.v hcorrection
  unfold weightedNewLDTReject
  rw [hbaseAccept, hlineAccept, hsyntaxValue, hcorrectionValue, hfinal]

/-- One call of the corrected NewLDT (Algorithm 5) reads at most `4r + 2c + 12` positions. -/
theorem weightedNewLDTQueryTrace_card_le {m m1 c t r : ℕ}
    [Algebra (ZMod 2) F] (basis : Module.Basis (Fin t) (ZMod 2) F)
    (zeta : F) (hr : 1 ≤ r)
    (s : NewLDTTestSample (F := F) m m1 c t r) :
    (weightedNewLDTQueryTrace basis zeta hr s).card ≤ 4 * r + 2 * c + 12 := by
  classical
  let qBase : Finset (WeightedNewLDTQueryCoordinate (F := F) m m1 c t r) :=
    (degreeHadamardTestQueryTrace hr s.baseHadamardSample).image fun q =>
      Sum.inl (s.a, q)
  let qLine : Finset (WeightedNewLDTQueryCoordinate (F := F) m m1 c t r) :=
    (degreeHadamardTestQueryTrace hr s.lineHadamardSample).image fun q =>
      Sum.inr ((s.a, s.b), (s.u, q))
  let qSyntax : Finset (WeightedNewLDTQueryCoordinate (F := F) m m1 c t r) :=
    (weightedLowDegreeBinaryQueryTrace basis hr s.alpha s.u s.v s.L).image fun q =>
      Sum.inr ((s.a, s.b), q)
  let qCorrection : Finset (WeightedNewLDTQueryCoordinate (F := F) m m1 c t r) :=
    (standardLocalCorrectionQueryTrace (c := c) zeta
      (setMultilinearPoint m1 c s.lambda) s.v).image fun w =>
      Sum.inr ((s.a, s.b), (w, homogeneousHadamardDegreeQuery hr s.L))
  let qFinal : Finset (WeightedNewLDTQueryCoordinate (F := F) m m1 c t r) :=
    {Sum.inl (fun i => s.a i + s.lambda * s.b i,
      homogeneousHadamardDegreeQuery hr s.L)}
  change ((((qBase ∪ qLine) ∪ qSyntax) ∪ qCorrection) ∪ qFinal).card ≤
    4 * r + 2 * c + 12
  have hBase : qBase.card ≤ 2 * r + 4 := by
    dsimp [qBase]
    exact Finset.card_image_le.trans
      (degreeHadamardTestQueryTrace_card_le hr s.baseHadamardSample)
  have hLine : qLine.card ≤ 2 * r + 4 := by
    dsimp [qLine]
    exact Finset.card_image_le.trans
      (degreeHadamardTestQueryTrace_card_le hr s.lineHadamardSample)
  have hSyntax : qSyntax.card ≤ c + 2 := by
    dsimp [qSyntax]
    exact Finset.card_image_le.trans
      (weightedLowDegreeBinaryQueryTrace_card_le basis hr s.alpha s.u s.v s.L)
  have hCorrection : qCorrection.card ≤ c + 1 := by
    dsimp [qCorrection]
    exact Finset.card_image_le.trans
      (standardLocalCorrectionQueryTrace_card_le zeta
        (setMultilinearPoint m1 c s.lambda) s.v)
  have hFinal : qFinal.card ≤ 1 := by
    dsimp [qFinal]
    simp
  calc
    ((((qBase ∪ qLine) ∪ qSyntax) ∪ qCorrection) ∪ qFinal).card ≤
        (((qBase ∪ qLine) ∪ qSyntax) ∪ qCorrection).card + qFinal.card :=
      Finset.card_union_le _ _
    _ ≤ ((qBase ∪ qLine) ∪ qSyntax).card + qCorrection.card + qFinal.card := by
      gcongr
      exact Finset.card_union_le _ _
    _ ≤ (qBase ∪ qLine).card + qSyntax.card + qCorrection.card + qFinal.card := by
      gcongr
      exact Finset.card_union_le _ _
    _ ≤ qBase.card + qLine.card + qSyntax.card + qCorrection.card + qFinal.card := by
      gcongr
      exact Finset.card_union_le _ _
    _ ≤ (2 * r + 4) + (2 * r + 4) + (c + 2) + (c + 1) + 1 := by
      gcongr
    _ = 4 * r + 2 * c + 12 := by omega

/-- The positions read by one call of the corrected NewLC (Algorithm 6) on a sample, with the base
point `a` and the homogeneous query `L` fixed. -/
noncomputable def weightedNewLCQueryTrace {m m1 c t r : ℕ}
    [Algebra (ZMod 2) F] (basis : Module.Basis (Fin t) (ZMod 2) F)
    (zeta : F) (hr : 1 ≤ r) (a : Fin m → F) (L : HomogeneousHadamardQuery t)
    (s : WeightedNewLCTestSample (F := F) m m1 c t r) :
    Finset (WeightedNewLDTQueryCoordinate (F := F) m m1 c t r) := by
  classical
  exact
    ((degreeHadamardTestQueryTrace hr s.lineHadamardSample).image fun q =>
      Sum.inr ((a, s.b), (s.u, q))) ∪
    ((weightedLowDegreeBinaryQueryTrace basis hr s.alpha s.u s.v L).image fun q =>
      Sum.inr ((a, s.b), q)) ∪
    ((standardLocalCorrectionQueryTrace (c := c) zeta
      (setMultilinearPoint m1 c s.lambda) s.v).image fun w =>
      Sum.inr ((a, s.b), (w, homogeneousHadamardDegreeQuery hr L))) ∪
    ((standardLocalCorrectionQueryTrace (c := c) zeta
      (setMultilinearPoint m1 c 0) s.v).image fun w =>
      Sum.inr ((a, s.b), (w, homogeneousHadamardDegreeQuery hr L))) ∪
    {Sum.inl (fun i => a i + s.lambda * s.b i,
      homogeneousHadamardDegreeQuery hr L)}

/-- If two pairs of tables agree on `weightedNewLCQueryTrace`, the corrected NewLC makes the same
decision and returns the same local-correction value on both. -/
theorem weightedNewLCReject_and_value_eq_of_eqOn {m m1 c t r : ℕ}
    [Algebra (ZMod 2) F] (basis : Module.Basis (Fin t) (ZMod 2) F)
    (zeta : F) (hr : 1 ≤ r)
    (f₁ f₂ : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g₁ g₂ : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) (L : HomogeneousHadamardQuery t)
    (s : WeightedNewLCTestSample (F := F) m m1 c t r)
    (hagree : ∀ q ∈ weightedNewLCQueryTrace basis zeta hr a L s,
      match q with
      | Sum.inl q => f₁ q.1 q.2 = f₂ q.1 q.2
      | Sum.inr q => g₁ q.1 q.2.1 q.2.2 = g₂ q.1 q.2.1 q.2.2) :
    (weightedNewLCReject basis zeta hr f₁ g₁ a L s ↔
      weightedNewLCReject basis zeta hr f₂ g₂ a L s) ∧
    weightedNewLCValue (c := c) zeta hr g₁ a L s =
      weightedNewLCValue (c := c) zeta hr g₂ a L s := by
  classical
  have hline : ∀ q ∈ degreeHadamardTestQueryTrace hr s.lineHadamardSample,
      g₁ (a, s.b) s.u q = g₂ (a, s.b) s.u q := by
    intro q hq
    exact hagree (Sum.inr ((a, s.b), (s.u, q))) (by
      simp [weightedNewLCQueryTrace, hq])
  have hsyntax : ∀ q ∈ weightedLowDegreeBinaryQueryTrace basis hr s.alpha s.u s.v L,
      g₁ (a, s.b) q.1 q.2 = g₂ (a, s.b) q.1 q.2 := by
    intro q hq
    exact hagree (Sum.inr ((a, s.b), q)) (by
      simp [weightedNewLCQueryTrace, hq])
  have hcorrection : ∀ w ∈ standardLocalCorrectionQueryTrace (c := c) zeta
      (setMultilinearPoint m1 c s.lambda) s.v,
      g₁ (a, s.b) w (homogeneousHadamardDegreeQuery hr L) =
        g₂ (a, s.b) w (homogeneousHadamardDegreeQuery hr L) := by
    intro w hw
    exact hagree (Sum.inr ((a, s.b),
      (w, homogeneousHadamardDegreeQuery hr L))) (by
        simp [weightedNewLCQueryTrace, hw])
  have hfinal : f₁ (fun i => a i + s.lambda * s.b i)
      (homogeneousHadamardDegreeQuery hr L) =
      f₂ (fun i => a i + s.lambda * s.b i)
        (homogeneousHadamardDegreeQuery hr L) := by
    exact hagree (Sum.inl (fun i => a i + s.lambda * s.b i,
      homogeneousHadamardDegreeQuery hr L)) (by
        simp [weightedNewLCQueryTrace])
  have hvalueCorrection : ∀ w ∈ standardLocalCorrectionQueryTrace (c := c) zeta
      (setMultilinearPoint m1 c 0) s.v,
      g₁ (a, s.b) w (homogeneousHadamardDegreeQuery hr L) =
        g₂ (a, s.b) w (homogeneousHadamardDegreeQuery hr L) := by
    intro w hw
    exact hagree (Sum.inr ((a, s.b),
      (w, homogeneousHadamardDegreeQuery hr L))) (by
        simp [weightedNewLCQueryTrace, hw])
  have hlineAccept := degreeHadamardTestAccept_eq_of_eqOn hr
    (g₁ (a, s.b) s.u) (g₂ (a, s.b) s.u) s.lineHadamardSample hline
  have hsyntaxValue := weightedLowDegreeBinaryTestValue_eq_of_eqOn basis hr s.alpha
    (g₁ (a, s.b)) (g₂ (a, s.b)) s.u s.v L hsyntax
  have hcorrectionValue := standardLocalCorrectionValue_eq_of_eqOn (c := c) zeta
    (fun w => g₁ (a, s.b) w (homogeneousHadamardDegreeQuery hr L))
    (fun w => g₂ (a, s.b) w (homogeneousHadamardDegreeQuery hr L))
    (setMultilinearPoint m1 c s.lambda) s.v hcorrection
  constructor
  · unfold weightedNewLCReject
    rw [hlineAccept, hsyntaxValue, hcorrectionValue, hfinal]
  · unfold weightedNewLCValue
    apply standardLocalCorrectionValue_eq_of_eqOn
    exact hvalueCorrection

/-- One call of the corrected NewLC (Algorithm 6) reads at most `2r + 3c + 9` positions. -/
theorem weightedNewLCQueryTrace_card_le {m m1 c t r : ℕ}
    [Algebra (ZMod 2) F] (basis : Module.Basis (Fin t) (ZMod 2) F)
    (zeta : F) (hr : 1 ≤ r) (a : Fin m → F) (L : HomogeneousHadamardQuery t)
    (s : WeightedNewLCTestSample (F := F) m m1 c t r) :
    (weightedNewLCQueryTrace basis zeta hr a L s).card ≤ 2 * r + 3 * c + 9 := by
  classical
  let qLine : Finset (WeightedNewLDTQueryCoordinate (F := F) m m1 c t r) :=
    (degreeHadamardTestQueryTrace hr s.lineHadamardSample).image fun q =>
      Sum.inr ((a, s.b), (s.u, q))
  let qSyntax : Finset (WeightedNewLDTQueryCoordinate (F := F) m m1 c t r) :=
    (weightedLowDegreeBinaryQueryTrace basis hr s.alpha s.u s.v L).image fun q =>
      Sum.inr ((a, s.b), q)
  let qCorrection : Finset (WeightedNewLDTQueryCoordinate (F := F) m m1 c t r) :=
    (standardLocalCorrectionQueryTrace (c := c) zeta
      (setMultilinearPoint m1 c s.lambda) s.v).image fun w =>
      Sum.inr ((a, s.b), (w, homogeneousHadamardDegreeQuery hr L))
  let qValue : Finset (WeightedNewLDTQueryCoordinate (F := F) m m1 c t r) :=
    (standardLocalCorrectionQueryTrace (c := c) zeta
      (setMultilinearPoint m1 c 0) s.v).image fun w =>
      Sum.inr ((a, s.b), (w, homogeneousHadamardDegreeQuery hr L))
  let qFinal : Finset (WeightedNewLDTQueryCoordinate (F := F) m m1 c t r) :=
    {Sum.inl (fun i => a i + s.lambda * s.b i,
      homogeneousHadamardDegreeQuery hr L)}
  change ((((qLine ∪ qSyntax) ∪ qCorrection) ∪ qValue) ∪ qFinal).card ≤
    2 * r + 3 * c + 9
  have hLine : qLine.card ≤ 2 * r + 4 := by
    dsimp [qLine]
    exact Finset.card_image_le.trans
      (degreeHadamardTestQueryTrace_card_le hr s.lineHadamardSample)
  have hSyntax : qSyntax.card ≤ c + 2 := by
    dsimp [qSyntax]
    exact Finset.card_image_le.trans
      (weightedLowDegreeBinaryQueryTrace_card_le basis hr s.alpha s.u s.v L)
  have hCorrection : qCorrection.card ≤ c + 1 := by
    dsimp [qCorrection]
    exact Finset.card_image_le.trans
      (standardLocalCorrectionQueryTrace_card_le zeta
        (setMultilinearPoint m1 c s.lambda) s.v)
  have hFinal : qFinal.card ≤ 1 := by
    dsimp [qFinal]
    simp
  have hValue : qValue.card ≤ c + 1 := by
    dsimp [qValue]
    exact Finset.card_image_le.trans
      (standardLocalCorrectionQueryTrace_card_le zeta
        (setMultilinearPoint m1 c 0) s.v)
  calc
    ((((qLine ∪ qSyntax) ∪ qCorrection) ∪ qValue) ∪ qFinal).card ≤
        (((qLine ∪ qSyntax) ∪ qCorrection) ∪ qValue).card + qFinal.card :=
      Finset.card_union_le _ _
    _ ≤ ((qLine ∪ qSyntax) ∪ qCorrection).card + qValue.card + qFinal.card := by
      gcongr
      exact Finset.card_union_le _ _
    _ ≤ (qLine ∪ qSyntax).card + qCorrection.card + qValue.card + qFinal.card := by
      gcongr
      exact Finset.card_union_le _ _
    _ ≤ qLine.card + qSyntax.card + qCorrection.card + qValue.card + qFinal.card := by
      gcongr
      exact Finset.card_union_le _ _
    _ ≤ (2 * r + 4) + (c + 2) + (c + 1) + (c + 1) + 1 := by
      gcongr
    _ = 2 * r + 3 * c + 9 := by omega

/-- The positions read by one ZERO call: positions of the source word on `F^m`, of the certificate
table on `F^(2m)`, or of the certificate's line table. -/
abbrev ZeroGridQueryCoordinate (m m1 c t r : ℕ) : Type _ :=
  ((Fin m → F) × DegreeHadamardQuery t r) ⊕
    (((Fin (m + m) → F) × DegreeHadamardQuery t r) ⊕
      (((Fin (m + m) → F) × (Fin (m + m) → F)) ×
        ((Fin c × Fin m1 → F) × DegreeHadamardQuery t r)))

/-- The positions read by one ZERO call on a sample: the two NewLC calls, at the origin point and at
the graph point, and the source word at `(a, L)`. -/
noncomputable def zeroGridQueryTrace {m m1 c t r : ℕ}
    [Algebra (ZMod 2) F]
    (Z : (Fin m → F) → Fin m → F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (a : Fin m → F) (L : HomogeneousHadamardQuery t)
    (s : WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :
    Finset (ZeroGridQueryCoordinate (F := F) m m1 c t r) := by
  classical
  let liftLC : WeightedNewLDTQueryCoordinate (F := F) (m + m) m1 c t r →
      ZeroGridQueryCoordinate (F := F) m m1 c t r := fun q =>
    match q with
    | Sum.inl q => Sum.inr (Sum.inl q)
    | Sum.inr q => Sum.inr (Sum.inr q)
  exact
    (weightedNewLCQueryTrace basis zeta hr (zeroGridOrigin a) L s).image liftLC ∪
    (weightedNewLCQueryTrace basis zeta hr (zeroGridGraphPoint Z a) L s).image liftLC ∪
    {Sum.inl (a, homogeneousHadamardDegreeQuery hr L)}

/-- If two triples of tables agree on `zeroGridQueryTrace`, ZERO makes the same decision on
both. -/
theorem zeroGridReject_eq_of_eqOn {m m1 c t r : ℕ}
    [Algebra (ZMod 2) F]
    (Z : (Fin m → F) → Fin m → F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f₁ f₂ : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (pi₁ pi₂ : (Fin (m + m) → F) → DegreeHadamardQuery t r → ZMod 2)
    (piLines₁ piLines₂ : ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) (L : HomogeneousHadamardQuery t)
    (s : WeightedNewLCTestSample (F := F) (m + m) m1 c t r)
    (hagree : ∀ q ∈ zeroGridQueryTrace Z basis zeta hr a L s,
      match q with
      | Sum.inl q => f₁ q.1 q.2 = f₂ q.1 q.2
      | Sum.inr (Sum.inl q) => pi₁ q.1 q.2 = pi₂ q.1 q.2
      | Sum.inr (Sum.inr q) => piLines₁ q.1 q.2.1 q.2.2 =
          piLines₂ q.1 q.2.1 q.2.2) :
    zeroGridReject Z basis zeta hr f₁ pi₁ piLines₁ a L s ↔
      zeroGridReject Z basis zeta hr f₂ pi₂ piLines₂ a L s := by
  classical
  let liftLC : WeightedNewLDTQueryCoordinate (F := F) (m + m) m1 c t r →
      ZeroGridQueryCoordinate (F := F) m m1 c t r := fun q =>
    match q with
    | Sum.inl q => Sum.inr (Sum.inl q)
    | Sum.inr q => Sum.inr (Sum.inr q)
  have horiginAgree : ∀ q ∈ weightedNewLCQueryTrace basis zeta hr
      (zeroGridOrigin a) L s,
      match q with
      | Sum.inl q => pi₁ q.1 q.2 = pi₂ q.1 q.2
      | Sum.inr q => piLines₁ q.1 q.2.1 q.2.2 = piLines₂ q.1 q.2.1 q.2.2 := by
    intro q hq
    have h := hagree (liftLC q) (by
      unfold zeroGridQueryTrace
      simp only [Finset.mem_union]
      left
      left
      exact Finset.mem_image.mpr ⟨q, hq, rfl⟩)
    cases q with
    | inl q => exact h
    | inr q => exact h
  have hgraphAgree : ∀ q ∈ weightedNewLCQueryTrace basis zeta hr
      (zeroGridGraphPoint Z a) L s,
      match q with
      | Sum.inl q => pi₁ q.1 q.2 = pi₂ q.1 q.2
      | Sum.inr q => piLines₁ q.1 q.2.1 q.2.2 = piLines₂ q.1 q.2.1 q.2.2 := by
    intro q hq
    have h := hagree (liftLC q) (by
      unfold zeroGridQueryTrace
      simp only [Finset.mem_union]
      left
      right
      exact Finset.mem_image.mpr ⟨q, hq, rfl⟩)
    cases q with
    | inl q => exact h
    | inr q => exact h
  have horigin :
      (weightedNewLCReject basis zeta hr pi₁ piLines₁ (zeroGridOrigin a) L s ↔
        weightedNewLCReject basis zeta hr pi₂ piLines₂ (zeroGridOrigin a) L s) ∧
      weightedNewLCValue (c := c) zeta hr piLines₁ (zeroGridOrigin a) L s =
        weightedNewLCValue (c := c) zeta hr piLines₂ (zeroGridOrigin a) L s := by
    apply weightedNewLCReject_and_value_eq_of_eqOn
    intro q hq
    cases q with
    | inl q => exact horiginAgree (Sum.inl q) hq
    | inr q => exact horiginAgree (Sum.inr q) hq
  have hgraph :
      (weightedNewLCReject basis zeta hr pi₁ piLines₁ (zeroGridGraphPoint Z a) L s ↔
        weightedNewLCReject basis zeta hr pi₂ piLines₂ (zeroGridGraphPoint Z a) L s) ∧
      weightedNewLCValue (c := c) zeta hr piLines₁ (zeroGridGraphPoint Z a) L s =
        weightedNewLCValue (c := c) zeta hr piLines₂ (zeroGridGraphPoint Z a) L s := by
    apply weightedNewLCReject_and_value_eq_of_eqOn
    intro q hq
    cases q with
    | inl q => exact hgraphAgree (Sum.inl q) hq
    | inr q => exact hgraphAgree (Sum.inr q) hq
  have hfinal : f₁ a (homogeneousHadamardDegreeQuery hr L) =
      f₂ a (homogeneousHadamardDegreeQuery hr L) := by
    exact hagree (Sum.inl (a, homogeneousHadamardDegreeQuery hr L)) (by
      simp [zeroGridQueryTrace])
  unfold zeroGridReject
  rw [horigin.1, horigin.2, hgraph.1, hgraph.2, hfinal]

/-- One ZERO call reads at most `4r + 6c + 19` positions. -/
theorem zeroGridQueryTrace_card_le {m m1 c t r : ℕ}
    [Algebra (ZMod 2) F]
    (Z : (Fin m → F) → Fin m → F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (a : Fin m → F) (L : HomogeneousHadamardQuery t)
    (s : WeightedNewLCTestSample (F := F) (m + m) m1 c t r) :
    (zeroGridQueryTrace Z basis zeta hr a L s).card ≤ 4 * r + 6 * c + 19 := by
  classical
  let liftLC : WeightedNewLDTQueryCoordinate (F := F) (m + m) m1 c t r →
      ZeroGridQueryCoordinate (F := F) m m1 c t r := fun q =>
    match q with
    | Sum.inl q => Sum.inr (Sum.inl q)
    | Sum.inr q => Sum.inr (Sum.inr q)
  let qOrigin : Finset (ZeroGridQueryCoordinate (F := F) m m1 c t r) :=
    (weightedNewLCQueryTrace basis zeta hr (zeroGridOrigin a) L s).image liftLC
  let qGraph : Finset (ZeroGridQueryCoordinate (F := F) m m1 c t r) :=
    (weightedNewLCQueryTrace basis zeta hr (zeroGridGraphPoint Z a) L s).image liftLC
  let qFinal : Finset (ZeroGridQueryCoordinate (F := F) m m1 c t r) :=
    {Sum.inl (a, homogeneousHadamardDegreeQuery hr L)}
  change ((qOrigin ∪ qGraph) ∪ qFinal).card ≤ 4 * r + 6 * c + 19
  have hOrigin : qOrigin.card ≤ 2 * r + 3 * c + 9 := by
    dsimp [qOrigin]
    exact Finset.card_image_le.trans
      (weightedNewLCQueryTrace_card_le basis zeta hr (zeroGridOrigin a) L s)
  have hGraph : qGraph.card ≤ 2 * r + 3 * c + 9 := by
    dsimp [qGraph]
    exact Finset.card_image_le.trans
      (weightedNewLCQueryTrace_card_le basis zeta hr (zeroGridGraphPoint Z a) L s)
  have hFinal : qFinal.card ≤ 1 := by
    dsimp [qFinal]
    simp
  calc
    ((qOrigin ∪ qGraph) ∪ qFinal).card ≤ (qOrigin ∪ qGraph).card + qFinal.card :=
      Finset.card_union_le _ _
    _ ≤ qOrigin.card + qGraph.card + qFinal.card := by
      gcongr
      exact Finset.card_union_le _ _
    _ ≤ (2 * r + 3 * c + 9) + (2 * r + 3 * c + 9) + 1 := by
      gcongr
    _ = 4 * r + 6 * c + 19 := by omega

end

end
end PCP.ABSSW
