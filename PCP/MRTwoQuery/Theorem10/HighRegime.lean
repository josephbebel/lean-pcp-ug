import PCP.MRTwoQuery.Theorem10.LabelCoverHelpers
import PCP.MRTwoQuery.Statements.Core

/-!
# Theorem 10 of Moshkovitz–Raz in the high-error regime: the composed Label-Cover instances

This file carries out the composition behind the high-error case of Theorem 10 of Moshkovitz and
Raz (MR), "Two Query PCP with Sub-Constant Error" (Corollary 16 of the paper). It composes a
low-error PCP family `T7 : Theorem7LowErrorPCPFamily η` (item 1 of Theorem 7, constructed by
`theorem7_main`) with a Theorem 14 LDRC (locally decode/reject code) construction
`T14 : Theorem14BipartiteLDRCConstruction` (constructed by `theorem14_bipartiteLDRC_construction`),
and filters the resulting projection Label-Cover instance by the base verifier, as in
`PCP.MRTwoQuery.Theorem10.Theorem15LabelCover`.

The family `Theorem7LowErrorPCPFamily` makes `O(log(1/η))` queries, so in the high-error regime
`η ≥ 1/(log n)^β` the bit-flattened LDRC arity is `O(log log n)`, inside Theorem 14's parameter
range. (A verifier with a fixed number of queries and `O((log n)^(1-α))`-bit answers would give an
arity outside that range.)

The LDRC error `δ : ℕ → ℝ` is a free parameter, subject to the admissibility conditions collected
in `Theorem10HighRegimeCompositionHypotheses`.

## Main definitions

* `theorem10hrEps`: the error schedule of the composed instances, uniform in the formula `φ`.
* `theorem10hrBundle`: the Label-Cover instance data at `(n, φ)` with value bound
  `theorem10hrEps n` (the composed instance above the threshold `H.N₁`, a trivial instance below).

The choice of `δ` and `η` for a target error `ε` is in `PCP.MRTwoQuery.Theorem10.ParameterChoice`
(`theorem10hrChoiceDelta`, `theorem10hrChoiceEta`, `theorem10hrChoice_eps_le_of_polylog_floor`),
and the resulting `Theorem10AssemblyData` is `theorem10hrChoiceAssemblyData`. Generic Label-Cover
facts are in `PCP.MRTwoQuery.Theorem10.LabelCoverHelpers`.
-/

namespace PCP.MRTwoQuery
section

open DHK Section15QueryAlignment

noncomputable section

variable {η : ℕ → ℝ}
variable (T7 : Theorem7LowErrorPCPFamily η) (T14 : Theorem14BipartiteLDRCConstruction)

/- The LDRC error parameter `δ n` given to Theorem 14 (for instance `theorem10hrChoiceDelta`). It is
a free variable rather than Theorem 14's own polylog floor at the composed size: choosing `η` needs
a concrete `δ`, while `T7` exists only once `η` is fixed. The admissibility condition
`theorem14ErrorLowerBound ... ≤ δ n` is part of `H.hrange`; `theorem10hrFloorOf` is that lower
bound. -/
variable (δ : ℕ → ℝ)

/-- The `Fintype` instance on the base verifier's random strings, given by the field
`T7.randFintype`. -/
noncomputable instance theorem10hrRandFintype (n : ℕ) : Fintype (T7.Rand n) := T7.randFintype n

/-- Classical decidable equality on the base verifier's random strings. -/
noncomputable instance theorem10hrRandDecEq (n : ℕ) : DecidableEq (T7.Rand n) :=
  Classical.decEq _

/-- The LDRC tuple domain size for the composed instance at input size `n`: the base verifier's
proof positions, flattened against its answer bits. -/
def theorem10hrNLDRC (n : ℕ) : ℕ := T7.proofSize n * T7.answerBits n

/-- The LDRC tuple arity: the base verifier's `T7.queryCount n` queries, each grouped with
`answerBits n` bits. -/
def theorem10hrKLDRC (n : ℕ) : ℕ := T7.queryCount n * T7.answerBits n

/-- The LDRC tuple collection size: one tuple per base-verifier random string. -/
def theorem10hrNTuples (n : ℕ) : ℕ := Fintype.card (T7.Rand n)

/-- Theorem 14's own polylog error floor at the composed instance size `theorem10hrNLDRC T7 n`,
the lower bound that the LDRC error parameter `δ n` must clear. -/
def theorem10hrFloorOf (n : ℕ) : ℝ :=
  theorem14ErrorLowerBound T14.α (theorem10hrNLDRC T7 n)

/-- Theorem 14's polylog error floor `theorem10hrFloorOf` is nonnegative. -/
theorem theorem10hrFloorOf_nonneg (n : ℕ) : 0 ≤ theorem10hrFloorOf T7 T14 n := by
  unfold theorem10hrFloorOf theorem14ErrorLowerBound theorem14TupleScale
  have h1 : (0 : ℝ) ≤ Real.log (((Nat.max (theorem10hrNLDRC T7 n) 2 : ℕ) : ℝ)) :=
    Real.log_nonneg (by
      have : (2 : ℝ) ≤ ((Nat.max (theorem10hrNLDRC T7 n) 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_max_right (theorem10hrNLDRC T7 n) 2
      linarith)
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : (0 : ℝ) ≤ PCP.logInputSize (theorem10hrNLDRC T7 n) := div_nonneg h1 h2.le
  exact div_nonneg zero_le_one (Real.rpow_nonneg h3 T14.α)

/--
The compatibility conditions for composing `T7 : Theorem7LowErrorPCPFamily η` with
`T14 : Theorem14BipartiteLDRCConstruction` at LDRC error `δ`: for every `n ≥ N₁`, the composed
LDRC size `theorem10hrNLDRC T7 n` is at least Theorem 14's starting size `T14.regime_n₀` (`hn₀`),
and the composed parameters with error `δ n` lie in `theorem14ParameterRange` (`hrange`), which in
particular requires `δ n` to be at least the floor `theorem10hrFloorOf`.
-/
structure Theorem10HighRegimeCompositionHypotheses where
  /-- The input size from which the composition is admissible. -/
  N₁ : ℕ
  hn₀ : ∀ n : ℕ, N₁ ≤ n → T14.regime_n₀ ≤ theorem10hrNLDRC T7 n
  hrange :
    ∀ n : ℕ, N₁ ≤ n →
      theorem14ParameterRange T14.α (theorem10hrNLDRC T7 n) (theorem10hrKLDRC T7 n) (δ n)

variable (H : Theorem10HighRegimeCompositionHypotheses T7 T14 δ)

/-- The canonical equivalence aligning the LDRC's `N` tuples with the base verifier's random
strings. -/
def theorem10hrTupleRandEquiv (n : ℕ) : Fin (theorem10hrNTuples T7 n) ≃ T7.Rand n :=
  (Fintype.equivFin (T7.Rand n)).symm

/-- The canonical equivalence grouping the LDRC's `k = queryCount * answerBits` positions into
`queryCount` query blocks. -/
def theorem10hrGroupEquiv (n : ℕ) :
    Fin (theorem10hrKLDRC T7 n) ≃ Fin (T7.queryCount n) × Fin (T7.answerBits n) :=
  finProdFinEquiv.symm

/-- The canonical equivalence flattening `(proof position, bit)` pairs into the LDRC's flat
tuple-domain coordinate. -/
def theorem10hrPosEquiv (n : ℕ) :
    Fin (T7.proofSize n) × Fin (T7.answerBits n) ≃ Fin (theorem10hrNLDRC T7 n) :=
  finProdFinEquiv

/-- The canonical tuple collection at a fixed statement `φ`: read directly off the base
verifier's own `φ`-dependent query function `(T7.verifier n).query φ`, matching the paper's
`Q(φ, R, i)`. Different statements may query different proof positions, so this tuple, and
hence the LDRC instance built from it below, varies with `φ`. -/
def theorem10hrTuple (n : ℕ) (φ : PCP.SizedThreeSAT n) :
    Fin (theorem10hrNTuples T7 n) → Fin (theorem10hrKLDRC T7 n) → Fin (theorem10hrNLDRC T7 n) :=
  fun i j =>
    theorem10hrPosEquiv T7 n
      ((T7.verifier n).query φ (theorem10hrTupleRandEquiv T7 n i)
          (theorem10hrGroupEquiv T7 n j).1,
        (theorem10hrGroupEquiv T7 n j).2)

/-- The Theorem-14 binary bipartite LDRC instance for the composed tuple collection at `(n, φ)`,
whenever `n` clears the composition threshold `H.N₁`. -/
def theorem10hrCinst (n : ℕ) (φ : PCP.SizedThreeSAT n) (hn : H.N₁ ≤ n) :
    BinaryBipartiteLDRC (theorem10hrNLDRC T7 n) (theorem10hrKLDRC T7 n) (theorem10hrNTuples T7 n)
      (theorem10hrTuple T7 n φ) :=
  T14.instanceOf (theorem10hrTuple T7 n φ) (H.hrange n hn) (H.hn₀ n hn)

/-- The query alignment between the base verifier `T7.verifier n` at `φ` and the LDRC instance
`theorem10hrCinst`: tuples correspond to random strings and tuple positions to query bits. Its
`tuple_eq` holds by unfolding `theorem10hrTuple`. -/
def theorem10hrAlign (n : ℕ) (φ : PCP.SizedThreeSAT n) (hn : H.N₁ ≤ n) :
    Section15QueryAlignment (T7.verifier n) φ (theorem10hrCinst T7 T14 δ H n φ hn) where
  tupleRand := theorem10hrTupleRandEquiv T7 n
  groupEquiv := theorem10hrGroupEquiv T7 n
  posEquiv := theorem10hrPosEquiv T7 n
  tuple_eq := by
    intro i q β
    show theorem10hrTuple T7 n φ i ((theorem10hrGroupEquiv T7 n).symm (q, β)) = _
    simp only [theorem10hrTuple, Equiv.apply_symm_apply]

/-- The composed, base-verifier-filtered Label-Cover instance at `(n, φ)`, whenever `n` clears
the composition threshold. -/
def theorem10hrFilteredInstance (n : ℕ) (φ : PCP.SizedThreeSAT n) (hn : H.N₁ ≤ n) :
    PCP.ProjectionLabelCoverMultigraph
      (theorem10hrCinst T7 T14 δ H n φ hn).A (theorem10hrCinst T7 T14 δ H n φ hn).B
      (theorem10hrCinst T7 T14 δ H n φ hn).Edge (theorem10hrCinst T7 T14 δ H n φ hn).SigmaA
      (theorem10hrCinst T7 T14 δ H n φ hn).SigmaB :=
  filteredMultigraph (theorem10hrAlign T7 T14 δ H n φ hn) (T7.randCard_pos n)

/-!
## A uniform list-max envelope

The fields `listMax_C`, `listMax_p` and `listMax_bound` of `Theorem14BipartiteLDRCConstruction`
give a polynomial bound on the list size `listMax.bound`, uniform in the tuple collection, so the
list size of the composed instance is bounded independently of `φ`. -/

/-- The `φ`-independent bound `T14.listMax_C · (1/δ n)^T14.listMax_p` on the list size of the
composed instance at error `δ n`. It is taken at the chosen error `δ n` rather than at Theorem 14's
floor `theorem10hrFloorOf`: for a constant target error the floor would make the composed size and
alphabet polylogarithmic in `n` instead of polynomial in `1/ε`. -/
def theorem10hrListMaxEnvelope (n : ℕ) : ℝ :=
  T14.listMax_C * Real.rpow (PCP.inverseErrorScale (δ n)) T14.listMax_p

theorem theorem10hrListMaxEnvelope_nonneg (n : ℕ) (hδ : 0 ≤ δ n) :
    0 ≤ theorem10hrListMaxEnvelope T14 δ n := by
  unfold theorem10hrListMaxEnvelope
  have hinv : 0 ≤ PCP.inverseErrorScale (δ n) := by
    unfold PCP.inverseErrorScale
    exact div_nonneg zero_le_one hδ
  exact mul_nonneg T14.listMax_C_pos.le (Real.rpow_nonneg hinv _)

/-- The list-size bound of the composed instance `theorem10hrCinst` at error `δ n` is at most
`theorem10hrListMaxEnvelope`, by `T14.listMax_bound`. -/
theorem theorem10hrCinst_listMax_le_envelope
    (n : ℕ) (φ : PCP.SizedThreeSAT n) (hn : H.N₁ ≤ n) :
    (theorem10hrCinst T7 T14 δ H n φ hn).quality.listMax.bound (δ n) ≤
      theorem10hrListMaxEnvelope T14 δ n :=
  T14.listMax_bound (theorem10hrTuple T7 n φ) (H.hrange n hn) (H.hn₀ n hn)
    (δ n) (H.hrange n hn).2.2.2.1 (H.hrange n hn).2.2.2.2.2

/-- The error schedule of the composition: for `n ≥ H.N₁` it is
`T14.soundnessConstant · δ n + theorem10hrListMaxEnvelope n · η n` (Theorem 14's soundness constant
against `δ`, plus the list size against the base verifier's error `η`), and `1` for `n < H.N₁`,
where the trivial instance is used. It does not depend on `φ`, as `Theorem10LabelCoverReduction`
requires. -/
def theorem10hrEps (n : ℕ) : ℝ :=
  if H.N₁ ≤ n then
    T14.soundnessConstant * δ n +
      theorem10hrListMaxEnvelope T14 δ n * η n
  else
    1

/-!
## The Label-Cover data at a fixed `(n, φ)`

All data at a fixed `(n, φ)` (the types, the projection instance, and its regularity, completeness
and soundness proofs) is built by a single `dite` on `H.N₁ ≤ n`, so the fields are consistent
without casts between separate case splits. -/

/-- The Label-Cover instance data at `(n, φ)` with value bound `theorem10hrEps n`: for
`n ≥ H.N₁`, the filtered composed instance `theorem10hrFilteredInstance`; below it, the trivial
single-edge instance `theorem10TrivialFallback`. -/
def theorem10hrBundle (n : ℕ) (φ : PCP.SizedThreeSAT n) :
    Theorem10LabelCoverInstanceData φ (theorem10hrEps T7 T14 δ H n) :=
  if h : H.N₁ ≤ n then
    { A := (theorem10hrCinst T7 T14 δ H n φ h).A
      B := (theorem10hrCinst T7 T14 δ H n φ h).B
      Edge := (theorem10hrCinst T7 T14 δ H n φ h).Edge
      SigmaA := (theorem10hrCinst T7 T14 δ H n φ h).SigmaA
      SigmaB := (theorem10hrCinst T7 T14 δ H n φ h).SigmaB
      fintypeA := (theorem10hrCinst T7 T14 δ H n φ h).fintypeA
      fintypeB := (theorem10hrCinst T7 T14 δ H n φ h).fintypeB
      fintypeEdge := (theorem10hrCinst T7 T14 δ H n φ h).fintypeEdge
      fintypeSigmaA := (theorem10hrCinst T7 T14 δ H n φ h).fintypeSigmaA
      fintypeSigmaB := (theorem10hrCinst T7 T14 δ H n φ h).fintypeSigmaB
      decEqA := (theorem10hrCinst T7 T14 δ H n φ h).decEqA
      decEqB := (theorem10hrCinst T7 T14 δ H n φ h).decEqB
      decEqSigmaB := Classical.typeDecidableEq _
      leftDegree := (theorem10hrCinst T7 T14 δ H n φ h).leftDegree
      rightDegree := (theorem10hrCinst T7 T14 δ H n φ h).rightDegree
      leftDegree_pos := binaryBipartiteLDRC_leftDegree_pos _ (T7.randCard_pos n)
      rightDegree_pos := binaryBipartiteLDRC_rightDegree_pos _ (T7.randCard_pos n)
      graph := theorem10hrFilteredInstance T7 T14 δ H n φ h
      left_regular :=
        filteredMultigraph_leftRegular (theorem10hrAlign T7 T14 δ H n φ h) (T7.randCard_pos n)
      right_regular :=
        filteredMultigraph_rightRegular (theorem10hrAlign T7 T14 δ H n φ h) (T7.randCard_pos n)
      completeness := fun hsat =>
        filteredMultigraph_completelySatisfiable (theorem10hrAlign T7 T14 δ H n φ h)
          (T7.randCard_pos n) (T7.completeness n φ ((T7.validProof_iff_satisfiable n φ).mpr hsat))
      soundness := fun hunsat => by
        let := (theorem10hrCinst T7 T14 δ H n φ h).fintypeEdge
        let := Classical.typeDecidableEq (theorem10hrCinst T7 T14 δ H n φ h).SigmaB
        have hbound :=
          filteredMultigraph_valueAtMost (theorem10hrAlign T7 T14 δ H n φ h) (T7.randCard_pos n)
            (fun hv => hunsat ((T7.validProof_iff_satisfiable n φ).mp hv))
            (T7.η_pos n).le (T7.soundness n)
            (T14.deltaMin_eq (theorem10hrTuple T7 n φ) (H.hrange n h) (H.hn₀ n h)).le
            (H.hrange n h).2.2.2.2.2
        refine valueAtMost_mono hbound ?_
        show (theorem10hrCinst T7 T14 δ H n φ h).soundnessConstant * δ n +
            (theorem10hrCinst T7 T14 δ H n φ h).quality.listMax.bound
                (δ n) * η n ≤
            theorem10hrEps T7 T14 δ H n
        unfold theorem10hrEps
        rw [ite_eq_left h]
        have h1 : (theorem10hrCinst T7 T14 δ H n φ h).soundnessConstant ≤ T14.soundnessConstant :=
          T14.soundnessConstant_bound (theorem10hrTuple T7 n φ) (H.hrange n h) (H.hn₀ n h)
        have h2 := theorem10hrCinst_listMax_le_envelope T7 T14 δ H n φ h
        have hδnn : 0 ≤ δ n := (H.hrange n h).2.2.2.1.le
        have h3 : 0 ≤ η n := (T7.η_pos n).le
        exact add_le_add (mul_le_mul_of_nonneg_right h1 hδnn) (mul_le_mul_of_nonneg_right h2 h3) }
  else
    { A := PUnit, B := PUnit, Edge := PUnit, SigmaA := PUnit, SigmaB := PUnit
      fintypeA := inferInstance, fintypeB := inferInstance, fintypeEdge := inferInstance
      fintypeSigmaA := inferInstance, fintypeSigmaB := inferInstance
      decEqA := inferInstance, decEqB := inferInstance, decEqSigmaB := inferInstance
      leftDegree := 1, rightDegree := 1, leftDegree_pos := one_pos, rightDegree_pos := one_pos
      graph := theorem10TrivialFallback
      left_regular := fun _ => rfl
      right_regular := fun _ => rfl
      completeness := fun _ => ⟨(fun _ => PUnit.unit, fun _ => PUnit.unit),
        fun e => theorem10TrivialFallback_satisfiesEdge _ e⟩
      soundness := fun _ =>
        valueAtMost_mono theorem10TrivialFallback_valueAtMost (by
          show (1 : ℝ) ≤ theorem10hrEps T7 T14 δ H n
          unfold theorem10hrEps
          rw [ite_eq_right h]) }

/-!
## A sublogarithmic overhead
-/

/-- For every `c > 0` there is `N` (namely `0`) with `0 ≤ c · logInputSize n` for all `n ≥ N`:
the zero overhead satisfies the sublogarithmic-growth condition of the `overhead_sublog` field of
`Theorem10AssemblyData`. -/
theorem theorem10hrOverhead_sublog (c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (0 : ℝ) ≤ c * PCP.logInputSize n := ⟨0, fun n _ => by
  have h1 : (0 : ℝ) ≤ Real.log (((Nat.max n 2 : ℕ) : ℝ)) :=
    Real.log_nonneg (by
      have : (2 : ℝ) ≤ ((Nat.max n 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_max_right n 2
      linarith)
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : (0 : ℝ) ≤ PCP.logInputSize n := div_nonneg h1 h2.le
  nlinarith⟩


end

end
end PCP.MRTwoQuery
