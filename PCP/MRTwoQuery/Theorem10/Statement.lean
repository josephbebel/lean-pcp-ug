import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Pi
import PCP.Verifier.AsymptoticScale
import PCP.EncodedLabelCover.Projection
import PCP.Verifier.ThreeSAT
import PCP.QueryReduction.Basic
import PCP.Verifier.Query
import Codes.ListDecoding.Code
import PCP.MRTwoQuery.LDRC
import PCP.MRTwoQuery.SwitchingSides
import PCP.MRTwoQuery.PointListDecoding
import PCP.MRTwoQuery.Section16
import PCP.MRTwoQuery.Section18
import PCP.MRTwoQuery.TreePath
import PCP.MRTwoQuery.LowDegreeTest.Theorem18
import PCP.MRTwoQuery.BipartiteExpanders
import PCP.MRTwoQuery.RightDegreeReduction
import PCP.MRTwoQuery.Section18.RMHadDomain
import PCP.MRTwoQuery.Section18.InnerRMHad
import PCP.MRTwoQuery.Section18.SigmaReconstruction
import PCP.MRTwoQuery.Section8Realizations
import PCP.MRTwoQuery.PowerReductionDomain
import PCP.MRTwoQuery.Lemma83Assembly
import PCP.MRTwoQuery.Section9.OuterTreeReader
import PCP.MRTwoQuery.Section9.OuterSwitchBundle
import PCP.MRTwoQuery.Section9.OuterRMRRBundle
import PCP.MRTwoQuery.Section9.InnerTreeReader
import PCP.MRTwoQuery.Section9.InnerSwitchBundle
import PCP.MRTwoQuery.Section9.CompositionGeometry
import PCP.MRTwoQuery.Section9.Lemma95ProductBounds
import PCP.MRTwoQuery.Section9.SizeBound
import PCP.MRTwoQuery.Section9.Lemma95DeltaBounds
import PCP.MRTwoQuery.Section10.PathInterpolationBridge
import PCP.DHK.Filler.CoordinateSize
import PCP.MRTwoQuery.Theorem14.FiniteFieldTower

/-!
# Statements of the main results of Moshkovitz–Raz

Definitions and statements for the formalization of Moshkovitz and Raz, "Two Query PCP with
Sub-Constant Error" (MR): the stabilized error scales, the Theorem 7 low-error PCP family, the
Theorem 10 Label-Cover reduction and its assembly data, the Theorem 14 LDRC (locally
decode/reject code) construction and its parameter range, Theorem 15 (soundness of the query
reduction), and the constructions of Lemmas 8.1–8.3.

Theorem 10 itself, `theorem10_labelCover_reduction`, is proved in
`PCP.MRTwoQuery.Theorem10.Assembly`.
-/

namespace PCP.MRTwoQuery
section

noncomputable section

instance instFactPrimeEleven_pTwoProverStatements : Fact (Nat.Prime 11) := ⟨by norm_num⟩

instance instFactPrimeSixtySeven_pTwoProverStatements : Fact (Nat.Prime 67) := ⟨by norm_num⟩

instance instFactPrimeTwo_pTwoProverStatements : Fact (Nat.Prime 2) := ⟨by norm_num⟩

/-- Stabilized logarithmic error scale for right-alphabet bounds.

The paper writes the right alphabet as `poly(1 / ε)`, hence logarithmic size
`O(log(1 / ε))`.  For finite-parameter theorem statements with only `ε < 1`,
the unstabilized `log(1 / ε)` can be arbitrarily close to zero while the
construction still needs a fixed minimum field size.  This stabilized scale is
asymptotically equivalent as `ε → 0` and keeps the finite statement true. -/
def errorLogScale (ε : ℝ) : ℝ :=
  Real.log (PCP.inverseErrorScale ε + 2)

/--
Stabilized polynomial error scale for finite Theorem-14 degree bounds.

The paper writes `poly(1 / ε)` asymptotically. The finite construction also imposes fixed lower
bounds, such as a minimum `Δ`, so a bare `(1 / ε)^C` bound is false as `ε` approaches `1`.
Adding `2` keeps the asymptotic content as `ε → 0` and makes the finite bound true.
-/
def errorPolyScale (ε : ℝ) : ℝ :=
  PCP.inverseErrorScale ε + 2

/-- Stabilized `log log n` scale for Theorem 7's randomness bound (Theorem 7 item 1 of the paper:
`log n + O(loglog n) + O(log(1/η))` random bits). The `+2` inside the outer `log` plays the same
role as in `errorLogScale`: it keeps the finite statement true at small `n`, not only
asymptotically. -/
def theorem7LogLogScale (n : ℕ) : ℝ :=
  Real.log (PCP.logInputSize n + 2)

/--
The data of Theorem 7, item 1, of the paper: a low-error PCP for 3SAT with `O(log(1/η))`
queries,

  `3SAT ∈ PCP_{1,η(n)}[log n + O(loglog n) + O(log(1/η(n))), O(log(1/η(n)))]`.

Only the first item (not the two-query item, not the full equivalence theorem) is recorded here,
since the high-error case of Theorem 10 in Corollary 16 needs only this one. (A verifier with `7`
queries and `O((log n)^(1-α))`-symbol answers would make the composed Label-Cover arity too large
for Theorem 14's parameter range once bit-flattened.) The construction `theorem7_main` is in
`PCP.MRTwoQuery.Theorem67Prerequisites`, so this file does not import the constructions it uses
(Dinur's short PCP and Goldreich's expander-walk hitter).
-/
structure Theorem7LowErrorPCPFamily (η : ℕ → ℝ) where
  η_pos : ∀ n : ℕ, 0 < η n
  η_lt_one : ∀ n : ℕ, η n < 1
  proofSize : ℕ → ℕ
  answerBits : ℕ → ℕ
  queryCount : ℕ → ℕ
  Rand : ℕ → Type*
  randFintype : ∀ n : ℕ, Fintype (Rand n)
  verifier :
    ∀ n : ℕ,
      @PCP.QueryPCPVerifier (PCP.SizedThreeSAT n)
        (proofSize n) (answerBits n) (queryCount n) (Rand n) (randFintype n)
  proofSize_pos : ∀ n : ℕ, 0 < proofSize n
  validProof_iff_satisfiable :
    ∀ (n : ℕ) (φ : PCP.SizedThreeSAT n),
      @PCP.QueryPCPVerifier.HasValidProof (PCP.SizedThreeSAT n) (Rand n)
        (proofSize n) (answerBits n) (queryCount n) (randFintype n) (verifier n) φ ↔
        PCP.sizedThreeSATSatisfiable φ
  completeness :
    ∀ n : ℕ,
      @PCP.QueryPCPVerifier.CompletenessOne (PCP.SizedThreeSAT n) (Rand n)
        (proofSize n) (answerBits n) (queryCount n) (randFintype n) (verifier n)
  soundness :
    ∀ n : ℕ,
      @PCP.QueryPCPVerifier.Soundness (PCP.SizedThreeSAT n) (Rand n)
        (proofSize n) (answerBits n) (queryCount n) (randFintype n) (verifier n) (η n)
  randomBits_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 2 ≤ n →
        Real.log ((Fintype.card (Rand n) : ℝ)) / Real.log 2 ≤
          PCP.logInputSize n + C * theorem7LogLogScale n + C * errorLogScale (η n)
  proofSize_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 2 ≤ n →
        (proofSize n : ℝ) ≤
          (n : ℝ) * Real.rpow 2 (C * theorem7LogLogScale n + C * errorLogScale (η n))
  answerBits_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (answerBits n : ℝ) ≤ C
  queryCount_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 2 ≤ n → (queryCount n : ℝ) ≤ C * errorLogScale (η n)
  /-- The randomness space is nonempty, so the Label-Cover instance built from the verifier has a
  nonempty tuple collection. -/
  randCard_pos : ∀ n : ℕ, 0 < Fintype.card (Rand n)
  answerBits_pos : ∀ n : ℕ, 0 < answerBits n
  queryCount_pos : ∀ n : ℕ, 0 < queryCount n
  /-- The composed LDRC input size `proofSize n * answerBits n` is at least the original instance
  size `n`. This compares Theorem 14's polylogarithmic error floor at the composed LDRC size with
  the target `ε n` at the original size. -/
  ldrcInputSize_lower : ∀ n : ℕ, n ≤ proofSize n * answerBits n

/--
The Label-Cover instance of Theorem 10 for a single 3SAT instance `φ` at input size `n`, with its
own carrier types: a regular bipartite projection Label-Cover multigraph that is completely
satisfiable when `φ` is satisfiable and has value at most `ε` otherwise.

The data is per `φ`, not per `n`: the base PCP verifier's query pattern `Q(φ, R, i)` depends on
the specific statement, not just its size. If the carrier types `A`/`B`/`Edge`/`SigmaA`/`SigmaB`
depended only on `n`, the Label-Cover instance would be `φ`-oblivious, which would force a
query-obliviousness hypothesis on any composition with a base verifier. Here the composed
instance's `graph`, and hence its types, may vary with `φ`, as in the paper's construction. -/
structure Theorem10LabelCoverInstanceData.{u} {n : ℕ} (φ : PCP.SizedThreeSAT n) (ε : ℝ) where
  A : Type u
  B : Type u
  Edge : Type u
  SigmaA : Type u
  SigmaB : Type u
  fintypeA : Fintype A
  fintypeB : Fintype B
  fintypeEdge : Fintype Edge
  fintypeSigmaA : Fintype SigmaA
  fintypeSigmaB : Fintype SigmaB
  decEqA : DecidableEq A
  decEqB : DecidableEq B
  decEqSigmaB : DecidableEq SigmaB
  leftDegree : ℕ
  rightDegree : ℕ
  leftDegree_pos : 0 < leftDegree
  rightDegree_pos : 0 < rightDegree
  graph : PCP.ProjectionLabelCoverMultigraph A B Edge SigmaA SigmaB
  left_regular :
    @PCP.ProjectionLabelCoverMultigraph.LeftRegular A B Edge SigmaA SigmaB
      fintypeEdge decEqA graph leftDegree
  right_regular :
    @PCP.ProjectionLabelCoverMultigraph.RightRegular A B Edge SigmaA SigmaB
      fintypeEdge decEqB graph rightDegree
  completeness : PCP.sizedThreeSATSatisfiable φ → graph.CompletelySatisfiable
  soundness :
    ¬ PCP.sizedThreeSATSatisfiable φ →
      @PCP.ProjectionLabelCoverMultigraph.ValueAtMost A B Edge SigmaA SigmaB
        fintypeEdge decEqSigmaB graph ε

/--
The data of Theorem 10 of the paper.

For a target soundness function `ε`, `output` produces a `Theorem10LabelCoverInstanceData` (a
partial-projection Label-Cover reduction over a regular bipartite multigraph) for every 3SAT
instance `φ`.  The `overhead` field is the `o(log n)` exponent in the almost-linear factor
`2^overhead n`.
-/
structure Theorem10LabelCoverReduction (ε : ℕ → ℝ) where
  output : ∀ (n : ℕ) (φ : PCP.SizedThreeSAT n), Theorem10LabelCoverInstanceData φ (ε n)
  overhead : ℕ → ℝ
  overhead_nonneg : ∀ n : ℕ, 0 ≤ overhead n
  overhead_sublog :
    ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      overhead n ≤ c * PCP.logInputSize n
  size_bound :
    ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ (n : ℕ) (φ : PCP.SizedThreeSAT n), 2 ≤ n →
        ((@PCP.ProjectionLabelCoverMultigraph.vertexSize
            (output n φ).A (output n φ).B (output n φ).Edge (output n φ).SigmaA
            (output n φ).SigmaB (output n φ).fintypeA (output n φ).fintypeB
            (output n φ).graph : ℕ) : ℝ) ≤
          C * (n : ℝ) * Real.rpow 2 (overhead n) *
            Real.rpow (PCP.inverseErrorScale (ε n)) p
  leftAlphabet_bound :
    ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ (n : ℕ) (φ : PCP.SizedThreeSAT n), 2 ≤ n →
        PCP.logNatSize
            (@Fintype.card (output n φ).SigmaA (output n φ).fintypeSigmaA) ≤
          C * Real.rpow (PCP.inverseErrorScale (ε n)) p
  rightAlphabet_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (φ : PCP.SizedThreeSAT n), 2 ≤ n →
        PCP.logNatSize
            (@Fintype.card (output n φ).SigmaB (output n φ).fintypeSigmaB) ≤
          C * errorLogScale (ε n)

/--
Theorem 10 data with explicit constants: the per-instance Label-Cover data together with named
constants for the size and alphabet bounds. `toReduction` turns it into a
`Theorem10LabelCoverReduction` by forming the existentials.
-/
structure Theorem10AssemblyData (ε : ℕ → ℝ) where
  output : ∀ (n : ℕ) (φ : PCP.SizedThreeSAT n), Theorem10LabelCoverInstanceData φ (ε n)
  overhead : ℕ → ℝ
  overhead_nonneg : ∀ n : ℕ, 0 ≤ overhead n
  overhead_sublog :
    ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      overhead n ≤ c * PCP.logInputSize n
  size_C : ℝ
  size_p : ℝ
  size_C_pos : 0 < size_C
  size_p_nonneg : 0 ≤ size_p
  size_bound :
    ∀ (n : ℕ) (φ : PCP.SizedThreeSAT n), 2 ≤ n →
      ((@PCP.ProjectionLabelCoverMultigraph.vertexSize
          (output n φ).A (output n φ).B (output n φ).Edge (output n φ).SigmaA
          (output n φ).SigmaB (output n φ).fintypeA (output n φ).fintypeB
          (output n φ).graph : ℕ) : ℝ) ≤
        size_C * (n : ℝ) * Real.rpow 2 (overhead n) *
          Real.rpow (PCP.inverseErrorScale (ε n)) size_p
  leftAlphabet_C : ℝ
  leftAlphabet_p : ℝ
  leftAlphabet_C_pos : 0 < leftAlphabet_C
  leftAlphabet_p_nonneg : 0 ≤ leftAlphabet_p
  leftAlphabet_bound :
    ∀ (n : ℕ) (φ : PCP.SizedThreeSAT n), 2 ≤ n →
      PCP.logNatSize (@Fintype.card (output n φ).SigmaA (output n φ).fintypeSigmaA) ≤
        leftAlphabet_C * Real.rpow (PCP.inverseErrorScale (ε n)) leftAlphabet_p
  rightAlphabet_C : ℝ
  rightAlphabet_C_pos : 0 < rightAlphabet_C
  rightAlphabet_bound :
    ∀ (n : ℕ) (φ : PCP.SizedThreeSAT n), 2 ≤ n →
      PCP.logNatSize (@Fintype.card (output n φ).SigmaB (output n φ).fintypeSigmaB) ≤
        rightAlphabet_C * errorLogScale (ε n)

namespace Theorem10AssemblyData

/-- The `Theorem10LabelCoverReduction` obtained from `Theorem10AssemblyData` by existentially
quantifying its constants. -/
def toReduction {ε : ℕ → ℝ}
    (data : Theorem10AssemblyData ε) :
    Theorem10LabelCoverReduction ε where
  output := data.output
  overhead := data.overhead
  overhead_nonneg := data.overhead_nonneg
  overhead_sublog := data.overhead_sublog
  size_bound :=
    ⟨data.size_C, data.size_p, data.size_C_pos, data.size_p_nonneg, data.size_bound⟩
  leftAlphabet_bound :=
    ⟨data.leftAlphabet_C, data.leftAlphabet_p, data.leftAlphabet_C_pos,
      data.leftAlphabet_p_nonneg, data.leftAlphabet_bound⟩
  rightAlphabet_bound :=
    ⟨data.rightAlphabet_C, data.rightAlphabet_C_pos, data.rightAlphabet_bound⟩

end Theorem10AssemblyData

-- Theorem 10 of the paper (`theorem10_labelCover_reduction`), in the Label-Cover form stated
-- in the paper, is proved in `PCP.MRTwoQuery.Theorem10.Assembly`: it composes
-- `theorem14_bipartiteLDRC_construction` with the high-error construction of `Theorem10/`,
-- both of which import this file.

/-- The tuple-arity threshold `(log n)^α` from Theorem 14. -/
def theorem14TupleScale (α : ℝ) (n : ℕ) : ℝ :=
  Real.rpow (PCP.logInputSize n) α

/-- The lower error threshold `1 / (log n)^α` from Theorem 14. -/
def theorem14ErrorLowerBound (α : ℝ) (n : ℕ) : ℝ :=
  1 / theorem14TupleScale α n

/-- The parameter range of Theorem 14 of the paper: `n ≥ 2`, `1 ≤ k ≤ (log n)^α` and
`1 / (log n)^α ≤ ε < 1`. -/
def theorem14ParameterRange (α : ℝ) (n k : ℕ) (ε : ℝ) : Prop :=
  2 ≤ n ∧
    1 ≤ k ∧
      (k : ℝ) ≤ theorem14TupleScale α n ∧
        0 < ε ∧ theorem14ErrorLowerBound α n ≤ ε ∧ ε < 1

/--
`theorem14ParameterRange` agrees with `section96ParameterRange`, the copy of the Theorem 14 range
used by the §9.6 selector (which is defined in a module that this file imports). The two are
definitionally equal. -/
theorem theorem14ParameterRange_iff_section96ParameterRange
    (α : ℝ) (n k : ℕ) (ε : ℝ) :
    theorem14ParameterRange α n k ε ↔ section96ParameterRange α n k ε := by
  rfl

-- Constructor injectivity is unused and costly for these dependent fields.
set_option genInjectivity false in
/--
Theorem 14 of the paper, as a structure: the existence of binary bipartite LDRCs for every
hard-wired tuple collection in the parameter range.

The fields express `δ_min = ε`, `l_max(δ) = δ^{-O(1)}`, soundness
`≤ O(δ)` with a uniform construction constant, size `(N+n) * n^o(1)`,
left alphabet `k * poly(1/ε)`, right alphabet `O(log(1/ε))`, left degree
`2^(k * poly(1/ε))`, and right degree `(1/ε)^O(1)`.
-/
structure Theorem14BipartiteLDRCConstruction where
  α : ℝ
  α_pos : 0 < α
  α_lt_half : α < 1 / 2
  overhead : ℕ → ℝ
  overhead_nonneg : ∀ n : ℕ, 0 ≤ overhead n
  overhead_subconstant :
    ∀ c : ℝ, 0 < c → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → overhead n ≤ c
  /-- The regime threshold: the instance family is provided for `n ≥ regime_n₀` (the paper's
  implicit "for sufficiently large `n`" in Theorem 14). It is instantiated with the concrete
  `theorem14AlignedN0` (a `max 65536 ⌈exp(…)⌉` of explicit family constants). -/
  regime_n₀ : ℕ
  instanceOf :
    ∀ {n k N : ℕ} (tuple : Fin N → Fin k → Fin n) {ε : ℝ},
      theorem14ParameterRange α n k ε →
      regime_n₀ ≤ n →
      BinaryBipartiteLDRC n k N tuple
  deltaMin_eq :
    ∀ {n k N : ℕ} (tuple : Fin N → Fin k → Fin n) {ε : ℝ}
      (h : theorem14ParameterRange α n k ε) (hn : regime_n₀ ≤ n),
        (instanceOf (n := n) (k := k) (N := N) tuple h hn).quality.deltaMin = ε
  listMax_polynomial :
    ∀ {n k N : ℕ} (tuple : Fin N → Fin k → Fin n) {ε : ℝ}
      (h : theorem14ParameterRange α n k ε) (hn : regime_n₀ ≤ n),
        PolynomialListBoundWitness
          (instanceOf (n := n) (k := k) (N := N) tuple h hn).quality.listMax.bound
  /-- Uniform (tuple-independent) list-size polynomial constant, like
  `soundnessConstant`/`soundnessConstant_bound`: unlike `listMax_polynomial` above (a per-tuple
  existential witness), `listMax_C`/`listMax_p` are fixed once and bound every tuple's list-size
  curve, which is what a composition uniform in `φ` (as in Theorem 10) needs. -/
  listMax_C : ℝ
  listMax_p : ℝ
  listMax_C_pos : 0 < listMax_C
  listMax_p_nonneg : 0 ≤ listMax_p
  listMax_bound :
    ∀ {n k N : ℕ} (tuple : Fin N → Fin k → Fin n) {ε : ℝ}
      (h : theorem14ParameterRange α n k ε) (hn : regime_n₀ ≤ n) (δ : ℝ), 0 < δ → δ < 1 →
        (instanceOf (n := n) (k := k) (N := N) tuple h hn).quality.listMax.bound δ ≤
          listMax_C * Real.rpow (PCP.inverseErrorScale δ) listMax_p
  soundnessConstant : ℝ
  soundnessConstant_pos : 0 < soundnessConstant
  soundnessConstant_bound :
    ∀ {n k N : ℕ} (tuple : Fin N → Fin k → Fin n) {ε : ℝ}
      (h : theorem14ParameterRange α n k ε) (hn : regime_n₀ ≤ n),
        (instanceOf (n := n) (k := k) (N := N) tuple h hn).soundnessConstant ≤ soundnessConstant
  size_bound :
    ∃ C : ℝ, ∃ n₀ : ℕ, 0 < C ∧
      ∀ {n k N : ℕ} (tuple : Fin N → Fin k → Fin n) {ε : ℝ}
        (h : theorem14ParameterRange α n k ε) (hn : regime_n₀ ≤ n),
          n₀ ≤ n →
            ((BinaryBipartiteLDRC.graphSize
              (instanceOf (n := n) (k := k) (N := N) tuple h hn) : ℕ) : ℝ) ≤
              C * (((N + n : ℕ) : ℝ)) *
                Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) (overhead n)
  leftAlphabet_bound :
    ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ {n k N : ℕ} (tuple : Fin N → Fin k → Fin n) {ε : ℝ}
        (h : theorem14ParameterRange α n k ε) (hn : regime_n₀ ≤ n),
          let Cldr := instanceOf (n := n) (k := k) (N := N) tuple h hn
          PCP.logNatSize (@Fintype.card Cldr.SigmaA Cldr.fintypeSigmaA) ≤
            C * (k : ℝ) * Real.rpow (PCP.inverseErrorScale ε) p
  rightAlphabet_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n k N : ℕ} (tuple : Fin N → Fin k → Fin n) {ε : ℝ}
        (h : theorem14ParameterRange α n k ε) (hn : regime_n₀ ≤ n),
          let Cldr := instanceOf (n := n) (k := k) (N := N) tuple h hn
          PCP.logNatSize (@Fintype.card Cldr.SigmaB Cldr.fintypeSigmaB) ≤
            C * errorLogScale ε
  leftDegree_bound :
    ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ {n k N : ℕ} (tuple : Fin N → Fin k → Fin n) {ε : ℝ}
        (h : theorem14ParameterRange α n k ε) (hn : regime_n₀ ≤ n),
          let Cldr := instanceOf (n := n) (k := k) (N := N) tuple h hn
          ((Cldr.leftDegree : ℕ) : ℝ) ≤
            Real.rpow (2 : ℝ) (C * (k : ℝ) * Real.rpow (errorPolyScale ε) p)
  rightDegree_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n k N : ℕ} (tuple : Fin N → Fin k → Fin n) {ε : ℝ}
        (h : theorem14ParameterRange α n k ε) (hn : regime_n₀ ≤ n),
          let Cldr := instanceOf (n := n) (k := k) (N := N) tuple h hn
          ((Cldr.rightDegree : ℕ) : ℝ) ≤
            Real.rpow (errorPolyScale ε) C

/--
The data of one Theorem 14 instance: a binary bipartite LDRC for the tuple collection `tuple` at
error `ε`, with `δ_min = ε` and the size, alphabet, degree, soundness and list-size bounds at the
constants given as parameters.

The constants are parameters, rather than existentials, so that `Theorem14AssemblyData` can fix
them once for all instances.
-/
structure Theorem14InstanceData
    (α : ℝ) (overhead : ℕ → ℝ) (soundnessConstant size_C leftAlphabet_C
      leftAlphabet_p rightAlphabet_C leftDegree_C leftDegree_p rightDegree_C
      listMax_C listMax_p : ℝ)
    (size_n₀ : ℕ)
    {n k N : ℕ} (tuple : Fin N → Fin k → Fin n) (ε : ℝ) where
  binary : BinaryBipartiteLDRC n k N tuple
  deltaMin_eq : binary.quality.deltaMin = ε
  listMax_polynomial : PolynomialListBoundWitness binary.quality.listMax.bound
  /-- Uniform (tuple-independent) list-size bound: see
  `Theorem14BipartiteLDRCConstruction.listMax_bound`. -/
  listMax_bound :
    ∀ δ : ℝ, 0 < δ → δ < 1 →
      binary.quality.listMax.bound δ ≤ listMax_C * Real.rpow (PCP.inverseErrorScale δ) listMax_p
  soundnessConstant_bound : binary.soundnessConstant ≤ soundnessConstant
  size_bound :
    size_n₀ ≤ n →
      ((BinaryBipartiteLDRC.graphSize binary : ℕ) : ℝ) ≤
        size_C * (((N + n : ℕ) : ℝ)) *
          Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) (overhead n)
  leftAlphabet_bound :
    PCP.logNatSize (@Fintype.card binary.SigmaA binary.fintypeSigmaA) ≤
      leftAlphabet_C * (k : ℝ) * Real.rpow (PCP.inverseErrorScale ε) leftAlphabet_p
  rightAlphabet_bound :
    PCP.logNatSize (@Fintype.card binary.SigmaB binary.fintypeSigmaB) ≤
      rightAlphabet_C * errorLogScale ε
  leftDegree_bound :
    ((binary.leftDegree : ℕ) : ℝ) ≤
      Real.rpow (2 : ℝ)
        (leftDegree_C * (k : ℝ) * Real.rpow (errorPolyScale ε) leftDegree_p)
  rightDegree_bound :
    ((binary.rightDegree : ℕ) : ℝ) ≤
      Real.rpow (errorPolyScale ε) rightDegree_C

/--
Theorem 14 data with explicit constants: one choice of `α`, one subconstant overhead function,
uniform constants for all finite estimates, and a binary LDRC instance for every hard-wired tuple
collection in the Theorem 14 parameter range with `n ≥ regime_n₀`. This is what the construction
of Sections 9 and 18 provides (`theorem14AssemblyData`).
-/
structure Theorem14AssemblyData where
  α : ℝ
  α_pos : 0 < α
  α_lt_half : α < 1 / 2
  overhead : ℕ → ℝ
  overhead_nonneg : ∀ n : ℕ, 0 ≤ overhead n
  overhead_subconstant :
    ∀ c : ℝ, 0 < c → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → overhead n ≤ c
  soundnessConstant : ℝ
  soundnessConstant_pos : 0 < soundnessConstant
  size_C : ℝ
  size_C_pos : 0 < size_C
  size_n₀ : ℕ
  leftAlphabet_C : ℝ
  leftAlphabet_p : ℝ
  leftAlphabet_C_pos : 0 < leftAlphabet_C
  leftAlphabet_p_nonneg : 0 ≤ leftAlphabet_p
  rightAlphabet_C : ℝ
  rightAlphabet_C_pos : 0 < rightAlphabet_C
  leftDegree_C : ℝ
  leftDegree_p : ℝ
  leftDegree_C_pos : 0 < leftDegree_C
  leftDegree_p_nonneg : 0 ≤ leftDegree_p
  rightDegree_C : ℝ
  rightDegree_C_pos : 0 < rightDegree_C
  /-- Uniform (tuple-independent) list-size polynomial constant and exponent: see
  `Theorem14BipartiteLDRCConstruction.listMax_C`/`listMax_p`. -/
  listMax_C : ℝ
  listMax_p : ℝ
  listMax_C_pos : 0 < listMax_C
  listMax_p_nonneg : 0 ≤ listMax_p
  /-- The regime threshold gating the instance family (see
  `Theorem14BipartiteLDRCConstruction.regime_n₀`). -/
  regime_n₀ : ℕ
  instanceData :
    ∀ {n k N : ℕ} (tuple : Fin N → Fin k → Fin n) {ε : ℝ}
      (_ : theorem14ParameterRange α n k ε), regime_n₀ ≤ n →
      Theorem14InstanceData α overhead soundnessConstant size_C leftAlphabet_C
        leftAlphabet_p rightAlphabet_C leftDegree_C leftDegree_p rightDegree_C
        listMax_C listMax_p size_n₀ tuple ε

namespace Theorem14AssemblyData

/-- The `Theorem14BipartiteLDRCConstruction` obtained from `Theorem14AssemblyData` by
existentially quantifying its constants. -/
def toConstruction (data : Theorem14AssemblyData) :
    Theorem14BipartiteLDRCConstruction where
  α := data.α
  α_pos := data.α_pos
  α_lt_half := data.α_lt_half
  overhead := data.overhead
  overhead_nonneg := data.overhead_nonneg
  overhead_subconstant := data.overhead_subconstant
  regime_n₀ := data.regime_n₀
  instanceOf := fun {n k N} tuple {ε} h hn => (data.instanceData tuple h hn).binary
  deltaMin_eq := fun {n k N} tuple {ε} h hn => (data.instanceData tuple h hn).deltaMin_eq
  listMax_polynomial :=
    fun {n k N} tuple {ε} h hn => (data.instanceData tuple h hn).listMax_polynomial
  listMax_C := data.listMax_C
  listMax_p := data.listMax_p
  listMax_C_pos := data.listMax_C_pos
  listMax_p_nonneg := data.listMax_p_nonneg
  listMax_bound :=
    fun {n k N} tuple {ε} h hn δ hδ0 hδ1 =>
      (data.instanceData tuple h hn).listMax_bound δ hδ0 hδ1
  soundnessConstant := data.soundnessConstant
  soundnessConstant_pos := data.soundnessConstant_pos
  soundnessConstant_bound :=
    fun {n k N} tuple {ε} h hn => (data.instanceData tuple h hn).soundnessConstant_bound
  size_bound := by
    refine ⟨data.size_C, data.size_n₀, data.size_C_pos, ?_⟩
    intro n k N tuple ε h hn hn₀
    exact (data.instanceData tuple h hn).size_bound hn₀
  leftAlphabet_bound := by
    refine ⟨data.leftAlphabet_C, data.leftAlphabet_p, data.leftAlphabet_C_pos,
      data.leftAlphabet_p_nonneg, ?_⟩
    intro n k N tuple ε h hn
    exact (data.instanceData tuple h hn).leftAlphabet_bound
  rightAlphabet_bound := by
    refine ⟨data.rightAlphabet_C, data.rightAlphabet_C_pos, ?_⟩
    intro n k N tuple ε h hn
    exact (data.instanceData tuple h hn).rightAlphabet_bound
  leftDegree_bound := by
    refine ⟨data.leftDegree_C, data.leftDegree_p, data.leftDegree_C_pos,
      data.leftDegree_p_nonneg, ?_⟩
    intro n k N tuple ε h hn
    exact (data.instanceData tuple h hn).leftDegree_bound
  rightDegree_bound := by
    refine ⟨data.rightDegree_C, data.rightDegree_C_pos, ?_⟩
    intro n k N tuple ε h hn
    exact (data.instanceData tuple h hn).rightDegree_bound

end Theorem14AssemblyData

/--
Theorem 15 of the paper: if a PCP verifier `V` has perfect completeness and soundness `εBase`,
and a bipartite LDRC `C` is complete and has soundness `εLDRC` against `V`, then the composed
verifier `C.toPCP V` has perfect completeness and soundness `εFinal`, whenever
`εLDRC + |Candidate| · εBase ≤ εFinal`. This restates the generic
`PCP.QueryReduction.BipartiteLDRC.queryReduction_from_LDRC`; the concrete LDRC is constructed in
Sections 6–18.
-/
theorem theorem15_queryReduction_soundness_boundary
    {Stmt Proof NewProof BaseRand CheckRand Candidate : Type*}
    [Fintype BaseRand] [Fintype CheckRand] [Fintype Candidate]
    [Nonempty NewProof] [Nonempty CheckRand]
    (V : PCP.PCPVerifier Stmt Proof BaseRand)
    (C : PCP.QueryReduction.BipartiteLDRC
      Stmt Proof NewProof BaseRand CheckRand Candidate)
    {εBase εLDRC εFinal : ℝ}
    (hVcomplete : V.CompletenessOne)
    (hVsound : V.Soundness εBase)
    (hCcomplete : C.CompletenessOneAgainst V)
    (hCsound : C.SoundnessAgainst V εLDRC)
    (hbudget : εLDRC + (Fintype.card Candidate : ℝ) * εBase ≤ εFinal) :
    (C.toPCP V).CompletenessOne ∧ (C.toPCP V).Soundness εFinal :=
  C.queryReduction_from_LDRC V hVcomplete hVsound hCcomplete hCsound hbudget

/--
Lemma 8.1 of the paper: the manifold-vs-point construction of Reed-Muller left+point readers,
with the displayed `δ_min` formula and `l_max(δ) = 2 / δ`.

The proof is the Section 10 construction from balancing curves; the low-degree-test
list-decoding input is the argument `ldData`.
-/
theorem lemma81_rmLeftPointReader_construction
    (input : Lemma81RMLPRConstructionInput)
    (realization : Lemma81RMLPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData input realization) :
    Nonempty (Lemma81RMLPRConstructionOutput input) := by
  classical
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  -- Assemble the §10 manifold-vs-point RM-LPR output (`section10_lemma81Output`).
  -- The per-tuple low-degree-test list decoding (`Section10ListDecodingData`, which relies on
  -- Theorem 18, `theorem18_exists_candidates_for_all_oracles`) is supplied by the `ldData`
  -- argument.
  exact ⟨section10_lemma81Output (F := realization.F) input
    realization.fieldCard_eq realization.sourceDomain_eq
    ldData.scalars ldData.scalars_injective
    ldData.soundnessConstant ldData.soundnessConstant_pos
    ldData.tupleCount_pos ldData.listDecodingData⟩

/--
Lemma 8.1 of the paper, with the list-decoding data built from the regime hypotheses of the
low-degree test (Theorem 21 of the paper, through Theorem 18).

The caller supplies only the Theorem 18 regime conditions, interpolation nodes, and a witness that
the tuple family is nonempty; the mismatch constant and soundness slack are fixed by
`lemma81RMLPRListDecodingData_of_exactMR21`.
-/
theorem lemma81_rmLeftPointReader_construction_of_exactMR21
    (input : Lemma81RMLPRConstructionInput)
    (realization : Lemma81RMLPRDomainRealization input)
    (mr21Data : Lemma81RMLPRExactMR21Data input realization) :
    Nonempty (Lemma81RMLPRConstructionOutput input) :=
  lemma81_rmLeftPointReader_construction input realization
    (lemma81RMLPRListDecodingData_of_exactMR21 input realization mr21Data)

/-- The §8.1 RM-LPR (Reed–Muller left+point reader) output with geometry data, the §8.1
analogue of `Lemma82RMLROutputWithData`: the plain `Lemma81RMLPRConstructionOutput` of
`section10_lemma81Output` together with two definitional §10 geometry equations, used by the
§9.2 inner construction for its field-value data:

* `targetDomain_eq`: the B-side target alphabet is the one-point field-value domain
  (`section10Target = fieldValueFunctionDomain F`), and
* `sigmaAFixed_eq`: the A-side fixed alphabet is the §10 reduced Reed-Muller domain
  `Σ_A = section10SigmaA = reedMullerFunctionDomain F 4 ((k+1)·d) d'`.

Both hold by `rfl` because `section10_lemma81Output.algorithm = section10RMLPRAlgorithm …`
copies `targetDomain := section10Target`, `.uniform.sigmaA := section10SigmaA`. Recording them
keeps the field-value geometry available after the output is extracted from a `Nonempty`. -/
structure Lemma81RMLPROutputWithData
    (input : Lemma81RMLPRConstructionInput)
    (realization : Lemma81RMLPRDomainRealization input) where
  base : Lemma81RMLPRConstructionOutput input
  targetDomain_eq :
    let _ := realization.fieldF; letI := realization.fintypeF; letI := realization.decEqF
    base.algorithm.targetDomain = fieldValueFunctionDomain realization.F
  sigmaAFixed_eq :
    let _ := realization.fieldF; letI := realization.fintypeF; letI := realization.decEqF
    base.algorithm.uniform.sigmaA =
      reedMullerFunctionDomain realization.F 4
        ((input.tupleArity + 1) * input.source.encodingDegree) input.source.decodingDegree
        input.decodingDegree_condition

/-- The §8.1 construction with the two §10 geometry equations discharged by `rfl`. -/
noncomputable def lemma81Output_withData
    (input : Lemma81RMLPRConstructionInput)
    (realization : Lemma81RMLPRDomainRealization input)
    (ldData : Lemma81RMLPRListDecodingData input realization) :
    Lemma81RMLPROutputWithData input realization := by
  classical
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  exact
    { base := section10_lemma81Output (F := realization.F) input
        realization.fieldCard_eq realization.sourceDomain_eq
        ldData.scalars ldData.scalars_injective
        ldData.soundnessConstant ldData.soundnessConstant_pos
        ldData.tupleCount_pos ldData.listDecodingData
      targetDomain_eq := rfl
      sigmaAFixed_eq := rfl }

/--
Lemma 8.2 of the paper: the small-size manifold-vs-point construction of Reed-Muller left readers
using a subfield sampler, with the displayed `δ_min` formula and `l_max(δ) = 2 / δ`.

The proof is the Section 10 RM-LR construction; the low-degree-test list-decoding input is the
argument `ldData`.
-/
theorem lemma82_rmLeftReader_construction
    (input : Lemma82RMLRConstructionInput)
    (realization : Lemma82RMLRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData input realization) :
    Nonempty (Lemma82RMLRConstructionOutput input) := by
  classical
  let _ := realization.fieldK
  let _ := realization.fieldF
  let _ := realization.algebraKF
  let _ := realization.fintypeK
  let _ := realization.fintypeF
  let _ := realization.decEqF
  -- The subfield is smaller than the base field (`algebraMap K F` is injective).
  have hsub_le : input.subfieldCard ≤ input.source.fieldCard := by
    have hinj : Fintype.card realization.K ≤ Fintype.card realization.F :=
      Fintype.card_le_of_injective (algebraMap realization.K realization.F)
        (algebraMap realization.K realization.F).injective
    rw [realization.subfieldCard_eq, realization.fieldCard_eq] at hinj
    exact hinj
  -- Assemble the §10 RM-LR output (`section10_lemma82Output`): the §10 RM-LPR
  -- construction forgotten to a left target reader at the displayed RM-LR threshold,
  -- with the subfield-sampler `|K|^{2m}` size/degree factors absorbed. The per-tuple
  -- `listDecoding` clause comes from `ldData` (it relies on Theorem 18,
  -- `theorem18_exists_candidates_for_all_oracles`).
  exact ⟨section10_lemma82Output (F := realization.F) input (K := realization.K)
    realization.subfieldCard_eq realization.fieldCard_eq realization.sourceDomain_eq
    hsub_le ldData.scalars ldData.scalars_injective
    ldData.soundnessConstant ldData.soundnessConstant_pos
    ldData.tupleCount_pos ldData.listDecodingData⟩

/--
Lemma 8.2 of the paper, exact-reader variant, with the list-decoding data built from the regime
hypotheses of the low-degree test (Theorem 21, through Theorem 18). This is the non-balanced
`K = F` §10 construction; the balanced max-degree version of Construction 2 is
`lemma82_rmLeftReader_balancedMaxDegree_construction_of_mr21Regime`.
-/
theorem lemma82_rmLeftReader_construction_of_exactMR21
    (input : Lemma82RMLRConstructionInput)
    (realization : Lemma82RMLRDomainRealization input)
    (mr21Data : Lemma82RMLRExactMR21Data input realization) :
    Nonempty (Lemma82RMLRConstructionOutput input) :=
  lemma82_rmLeftReader_construction input realization
    (lemma82RMLRListDecodingData_of_exactMR21 input realization mr21Data)

/--
Lemma 8.2 of the paper, balanced-curve max-degree RM-LR (Reed–Muller left reader) construction.

This gives Construction 2's tuple-dependent right degree together with the tuple-uniform balanced
edge carrier needed by the max-degree Lemma 8.4 and the Section 13 right-degree regularization.
Unlike the exact §10 RM-LR construction, the balanced version takes the `K,F` low-degree-test
regime conditions and the balancing-error absorption hypotheses directly through
`Section10BalancedListDecodingData`.
-/
theorem lemma82_rmLeftReader_balancedMaxDegree_construction
    (input : Lemma82RMLRConstructionInput)
    (realization : Lemma82RMLRDomainRealization input)
    (scalars : Fin (input.tupleArity + 1) → realization.F)
    (scalars_injective : Function.Injective scalars)
    (soundnessConstant : ℝ) (soundnessConstant_pos : 0 < soundnessConstant)
    (tupleCount_pos : 0 < input.tupleCount)
    {C : ℕ} (hC_pos : 0 < C)
    (hNC :
      letI := realization.fintypeF
      input.tupleCount * C ≤
        input.tupleCount + Fintype.card realization.F ^ (input.source.dimension + 2))
    {ε : ℝ}
    (balancedData :
      letI := realization.fieldK
      letI := realization.fieldF
      letI := realization.algebraKF
      letI := realization.fintypeK
      letI := realization.fintypeF
      letI := realization.decEqF
      Section10BalancedListDecodingData
        (K := realization.K) (F := realization.F)
        (m := input.source.dimension) (k := input.tupleArity)
        input.source.encodingDegree input.source.decodingDegree
        input.decodingDegree_condition scalars scalars_injective input.source
        soundnessConstant ε)
    (choice : @Section10BalancedCurveChoice realization.F realization.fieldF
      realization.fintypeF realization.decEqF input.source.dimension input.tupleArity
      input.tupleCount C scalars ε) :
    Nonempty (Σ out : Lemma82MaxDegreeRMLRConstructionOutput input,
      MaxDegreeRMLeftReaderConstructionAlgorithm.UniformEdgeStructure out.algorithm) := by
  classical
  let _ := realization.fieldK
  let _ := realization.fieldF
  let _ := realization.algebraKF
  let _ := realization.fintypeK
  let _ := realization.fintypeF
  let _ := realization.decEqF
  exact ⟨section10_lemma82BalancedMaxDegreeOutput (F := realization.F) input
    (K := realization.K)
    realization.subfieldCard_eq realization.fieldCard_eq realization.sourceDomain_eq
    scalars scalars_injective soundnessConstant soundnessConstant_pos
    tupleCount_pos hC_pos hNC (ldData := balancedData) (choice := choice)⟩

/--
Lemma 8.2 of the paper, balanced max-degree Construction 2, with the list-decoding data built
from the regime hypotheses of the low-degree test (Theorem 21).

The remaining inputs are interpolation nodes, tuple nonemptiness, the Theorem 18 regime
conditions over `K ⊆ F`, the balanced-error absorption, and Lemma 10.1's curve-count inequality
for the chosen curve count.
-/
theorem lemma82_rmLeftReader_balancedMaxDegree_construction_of_mr21Regime
    (input : Lemma82RMLRConstructionInput)
    (realization : Lemma82RMLRDomainRealization input)
    (mr21Data : Lemma82BalancedMaxDegreeMR21Data input realization) :
    Nonempty (Σ out : Lemma82MaxDegreeRMLRConstructionOutput input,
      MaxDegreeRMLeftReaderConstructionAlgorithm.UniformEdgeStructure out.algorithm) :=
  lemma82BalancedMaxDegreeOutput_of_mr21Regime input realization mr21Data

/--
The §8.2 RM-LR output with geometry data: the plain `Lemma82RMLRConstructionOutput` of
`section10_lemma82Output` together with two definitional §10 geometry equations, used by the
§9.1 construction for its field-value data:

* `targetDomain_eq`: the B-side target alphabet is the one-point field-value domain
  (`section10Target = fieldValueFunctionDomain F`), and
* `sigmaAFixed_eq`: the A-side fixed alphabet is the §10 reduced Reed-Muller domain
  `Σ_A = section10SigmaA = reedMullerFunctionDomain F 4 ((k+1)·d) d'`.

Both hold by `rfl` because `section10_lemma82Output.algorithm = pointAlg.toLeftReader …`
and `toLeftReader` copies `targetDomain := A.targetDomain`, `sigmaAFixed := A.uniform.sigmaA`
from the §10 RM-LPR algorithm (`section10RMLPRAlgorithm.targetDomain = section10Target`,
`.uniform.sigmaA = section10SigmaA`). Recording them keeps the field-value geometry available
after the output is extracted from a `Nonempty`. -/
structure Lemma82RMLROutputWithData
    (input : Lemma82RMLRConstructionInput)
    (realization : Lemma82RMLRDomainRealization input) where
  base : Lemma82RMLRConstructionOutput input
  targetDomain_eq :
    let _ := realization.fieldF; letI := realization.fintypeF; letI := realization.decEqF
    base.algorithm.targetDomain = fieldValueFunctionDomain realization.F
  sigmaAFixed_eq :
    let _ := realization.fieldF; letI := realization.fintypeF; letI := realization.decEqF
    base.algorithm.sigmaAFixed =
      reedMullerFunctionDomain realization.F 4
        ((input.tupleArity + 1) * input.source.encodingDegree) input.source.decodingDegree
        input.decodingDegree_condition

/-- The §8.2 construction with the two §10 geometry equations discharged by `rfl`. -/
noncomputable def lemma82Output_withData
    (input : Lemma82RMLRConstructionInput)
    (realization : Lemma82RMLRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData input realization) :
    Lemma82RMLROutputWithData input realization := by
  classical
  let _ := realization.fieldK
  let _ := realization.fieldF
  let _ := realization.algebraKF
  let _ := realization.fintypeK
  let _ := realization.fintypeF
  let _ := realization.decEqF
  have hsub_le : input.subfieldCard ≤ input.source.fieldCard := by
    have hinj : Fintype.card realization.K ≤ Fintype.card realization.F :=
      Fintype.card_le_of_injective (algebraMap realization.K realization.F)
        (algebraMap realization.K realization.F).injective
    rw [realization.subfieldCard_eq, realization.fieldCard_eq] at hinj
    exact hinj
  exact
    { base := section10_lemma82Output (F := realization.F) input (K := realization.K)
        realization.subfieldCard_eq realization.fieldCard_eq realization.sourceDomain_eq
        hsub_le ldData.scalars ldData.scalars_injective
        ldData.soundnessConstant ldData.soundnessConstant_pos
        ldData.tupleCount_pos ldData.listDecodingData
      targetDomain_eq := rfl
      sigmaAFixed_eq := rfl }

/--
The §8.2 Construction 2 output (`lemma82Output_withData`) uses the §10 Definition 7.5(5)
projection encoder `fieldValueDecoded`. This starts the §9.1 identification of leaf tables: §8.4
power reduction and §13 right-degree reduction both copy `leftProjEncode`, so the switched RM-RR
leaf table can be identified with evaluation of the selected graph projection at `pointSpec`.
-/
theorem lemma82Output_withData_leftProjEncode_heq
    (input : Lemma82RMLRConstructionInput)
    (realization : Lemma82RMLRDomainRealization input)
    (ldData : Lemma82RMLRListDecodingData input realization) :
    ∀ tuple :
      Fin (lemma82Output_withData input realization ldData).base.algorithm.tupleCount →
        Fin (lemma82Output_withData input realization ldData).base.algorithm.tupleArity →
          (lemma82Output_withData input realization ldData).base.algorithm.sourceDomain.Point,
      HEq ((lemma82Output_withData input realization ldData).base.algorithm.leftProjEncode tuple)
        (letI := realization.fintypeF
         letI := realization.decEqF
         fun v : realization.F => fieldValueDecoded v) := by
  classical
  let _ := realization.fieldK
  let _ := realization.fieldF
  let _ := realization.algebraKF
  let _ := realization.fintypeK
  let _ := realization.fintypeF
  let _ := realization.decEqF
  intro tuple
  rfl

/-- The normalized-direction carrier `point` field is injective: two
coordinate directions with the same ambient vector are equal, because the
vector determines the first nonzero coordinate (and hence the `first` index). -/
theorem coordinateDirection_point_injective
    {F : Type} [Field F] {m : ℕ} :
    Function.Injective
      (fun d : DHK.HadLintest.CoordinateDirection F m => d.point) := by
  intro d₁ d₂ hpt
  have hfirst : d₁.first = d₂.first := by
    rcases lt_trichotomy d₁.first d₂.first with hlt | heq | hgt
    · exfalso
      have h0 : d₂.point d₁.first = 0 := d₂.zero_of_lt_first d₁.first hlt
      have h1 : d₁.point d₁.first = 1 := d₁.first_eq_one
      rw [show d₁.point = d₂.point from hpt] at h1
      rw [h0] at h1
      exact (one_ne_zero h1.symm)
    · exact heq
    · exfalso
      have h0 : d₁.point d₂.first = 0 := d₁.zero_of_lt_first d₂.first hgt
      have h1 : d₂.point d₂.first = 1 := d₂.first_eq_one
      rw [← show d₁.point = d₂.point from hpt] at h1
      rw [h0] at h1
      exact (one_ne_zero h1.symm)
  cases d₁; cases d₂; cases hfirst; cases hpt; rfl

/-- The number of normalized coordinate directions is at most `|F|^m`,
since `point` embeds them into the ambient space `Fin m → F`. -/
theorem card_coordinateDirection_le
    {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ} :
    Fintype.card (DHK.HadLintest.CoordinateDirection F m) ≤ Fintype.card F ^ m := by
  have hinj := coordinateDirection_point_injective (F := F) (m := m)
  have hle := Fintype.card_le_of_injective _ hinj
  have hcard : Fintype.card (DHK.HadLintest.HadAmbient F m) = Fintype.card F ^ m := by
    simp [DHK.HadLintest.HadAmbient, Fintype.card_fin]
  rw [hcard] at hle
  exact hle

/--
Lemma 8.3 of the paper: the Hadamard left-reader construction
from Section 11, including uniform tuple association, uniform right-side
encoding/list decoding, the displayed
`δ_min = 2 * (1 / |F|)^(1/6)`, and `l_max(δ) = 2 / δ^3`.

The proof builds the Section 11 uniform Hadamard left reader (`section11HadLRAlgorithm`) over the
first-nonzero-coordinate orbit section, using the random-filler budget for dimension `≥ 4`; the
structural bounds are the `section11HadLRAlgorithm_*_bound` lemmas.
-/
theorem lemma83_hadLeftReader_construction
    (input : Lemma83HadLRConstructionInput)
    (realization : Lemma83HadLRDomainRealization input) :
    Nonempty (Lemma83HadLRConstructionOutput input) := by
  classical
  let _ := realization.fieldF
  let _ := realization.fintypeF
  let _ := realization.decEqF
  let F := realization.F
  let m := input.source.dimension
  -- Instances needed by `section11HadLRAlgorithm`.
  have : Nonempty (Fin input.tupleCount) := ⟨⟨0, input.tupleCount_pos⟩⟩
  have : Nonempty (DHK.HadLintest.HadAmbient F m) := ⟨fun _ => 0⟩
  have : Fintype (DHK.HadLintest.HadAmbient F m →ₗ[F] F) :=
    Fintype.ofInjective
      (fun (g : DHK.HadLintest.HadAmbient F m →ₗ[F] F) =>
        (g : DHK.HadLintest.HadAmbient F m → F))
      DFunLike.coe_injective
  have : DecidableEq (DHK.HadLintest.HadAmbient F m →ₗ[F] F) := Classical.decEq _
  have : Fintype Fˣ := inferInstance
  -- The orbit section and budget hypothesis.
  let S := DHK.HadLintest.coordinateHomogeneousOrbitSection (F := F) (m := m)
  have hm : 0 < m := by have := input.four_le_dimension; omega
  have hDir :
      (m : ℝ) * (Fintype.card F : ℝ) * Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (DHK.HadLintest.CoordinateDirection F m) : ℝ) :=
    DHK.HadLintest.coordinateDirection_budget_of_dimension_ge_four
      (F := F) (m := m) input.four_le_dimension
  have hcard : Fintype.card F = input.source.fieldCard := realization.fieldCard_eq
  -- The algorithm.
  let algorithm :=
    section11HadLRAlgorithm (k := input.tupleArity) (N := input.tupleCount)
      S input.source hcard hm hDir input.deltaMin_lt_one
  -- The structural bounds.
  have hDirCard :
      Fintype.card (DHK.HadLintest.CoordinateDirection F m) ≤ Fintype.card F ^ m :=
    card_coordinateDirection_le (F := F) (m := m)
  refine ⟨{
    algorithm := algorithm
    sourceDomain_eq := by
      show (hadamardFunctionDomain F m) = input.sourceDomain
      rw [realization.sourceDomain_eq]
    source_eq := rfl
    tupleArity_eq := rfl
    tupleCount_eq := rfl
    deltaMin_eq := rfl
    listMax_eq := fun δ => rfl
    rightAlphabet_card_eq := by
      dsimp [algorithm, section11HadLRAlgorithm, section11UniformStructure]
      exact (fieldValueFunctionDomain_decoded_card F).trans hcard
    leftAlphabet_logNatSize_le := by
      have hleft :=
        section11LeftAlphabet_logNatSize_le_two_block (F := F) input.tupleArity
      calc
        PCP.logNatSize
            (@Fintype.card algorithm.uniformStructure.SigmaA.Decoded inferInstance)
            ≤ 2 * ((input.tupleArity + 1 : ℕ) : ℝ) *
                PCP.logNatSize input.source.fieldCard := by
              simpa [algorithm, section11HadLRAlgorithm, section11UniformStructure, hcard]
                using hleft
        _ = (algorithm.params.block : ℝ) *
              (2 * PCP.logNatSize input.source.fieldCard) := by
            simp [algorithm, section11HadLRAlgorithm, section11HadLRParams]
            ring
    size_bound :=
      section11HadLRAlgorithm_size_bound (k := input.tupleArity) (N := input.tupleCount)
        S input.source hcard hm hDir input.deltaMin_lt_one hDirCard
    size_bound_cap :=
      section11HadLRAlgorithm_size_bound_capped (k := input.tupleArity) (N := input.tupleCount)
        S input.source hcard hm hDir input.deltaMin_lt_one hDirCard
    block_bound :=
      section11HadLRAlgorithm_block_bound (k := input.tupleArity) (N := input.tupleCount)
        S input.source hcard hm hDir input.deltaMin_lt_one
    block_eq := rfl
    degLeft_bound :=
      section11HadLRAlgorithm_degLeft_bound (k := input.tupleArity) (N := input.tupleCount)
        S input.source hcard hm hDir input.deltaMin_lt_one
    degLeft_le_field_pow_add_two :=
      section11HadLRAlgorithm_degLeft_le_field_pow_add_two
        (k := input.tupleArity) (N := input.tupleCount)
        S input.source hcard hm hDir input.deltaMin_lt_one
    degRight_bound :=
      section11HadLRAlgorithm_degRight_bound (k := input.tupleArity) (N := input.tupleCount)
        S input.source hcard hm hDir input.deltaMin_lt_one
    soundnessConstant_eq := rfl
    rightDegree_tupleIndependent := by
      intro t₁ t₂ b
      rw [algorithm.output_rightDegree_profile t₁ b,
          algorithm.output_rightDegree_profile t₂ b] }⟩


end

end
end PCP.MRTwoQuery
