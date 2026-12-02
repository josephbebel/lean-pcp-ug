import PCP.BGHSV04.Bundle.Physical.EdgePartition
import PCP.BGHSV04.Verifier.BinaryPredicate
import PCP.Verifier.Query

/-!
# The bundled physical algebraic-test verifier

This file defines the verifier of the algebraic tests of §8.2 after bundling.  Its query carrier
contains ambient points, not component/point pairs: a Low-Degree line point, a point on one of the
two physical Edge lines, a Zero-Propagation line or node point, or an Identity fiber point.  A
queried answer is one whole `proofOracleSlot`-indexed symbol.  Components are projected out only
when the logical field view is built for the four algebraic predicates.
-/

namespace PCP.BGHSV04
section



noncomputable section

/-- Physical query occurrences for the four bundled algebraic tests.

The first summand is one point on the Low-Degree line.  The Edge summand is the paper's two-line
carrier of §8.2: the Robust Edge-Consistency Test queries `Π` only along the lines `L` and
`S^{-1}(L)`, so a flag in `Fin 2` selects the line and a field element selects the point on it.
The Zero-Propagation summand has one point for each line parameter and interpolation node, and the
final summand is one Identity fiber point.  None of these summands contains a proof component
index — that is exactly what makes each test's read set a constant fraction of the whole local
view (and hence the proof-side robustness `Ω(1)` rather than `Ω(1/l)`).
-/
abbrev bundledPhysicalAlgebraicQuerySlot (F : Type*) (h : ℕ) :=
  F ⊕ ((Fin 2 × F) ⊕ ((F ⊕ Fin h) ⊕ F))

/-- The number of physical algebraic query occurrences. -/
abbrev bundledPhysicalAlgebraicQueryCount (F : Type*) [Fintype F] (h : ℕ) :=
  Fintype.card (bundledPhysicalAlgebraicQuerySlot F h)

/-- The `2|F|` ambient points used by the Robust Edge-Consistency Test: the fiber line `L` of
`AlgebraicTestRandom.edgeFiber` (flag `0`) and its preimage `S^{-1}(L)` (flag `1`).

By `lastCoordinateFiberPoint_eq_axisLinePoint` the fiber line is literally the `axisLinePoint`
line at the coordinate `Fin.last n`, so this is `bundledPhysicalEdgeLinePoint` for that line. -/
def bundledPhysicalAlgebraicEdgePoint
    {F : Type*} [Field F] {n : ℕ}
    (fiberIndex : partitionRandom F n) (q : Fin 2 × F) : Fin (n + 1) → F :=
  bundledPhysicalEdgeLinePoint (Fin.last n) (partitionAxisBase fiberIndex) q

/-- The ambient point represented by a physical algebraic query occurrence. -/
def bundledPhysicalAlgebraicPoint
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ} (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (q : bundledPhysicalAlgebraicQuerySlot F h) : Fin (n + 1) → F :=
  match q with
  | Sum.inl t => canonicalLinePoint direction pivot r.lowLine t
  | Sum.inr (Sum.inl q) => bundledPhysicalAlgebraicEdgePoint r.edgeFiber q
  | Sum.inr (Sum.inr (Sum.inl q)) =>
      match q with
      | Sum.inl t => axisLinePoint r.zeroLine.1 r.zeroLine.2.2.2 t
      | Sum.inr k => axisLinePoint r.zeroLine.1 r.zeroLine.2.2.2 (nodes k)
  | Sum.inr (Sum.inr (Sum.inr t)) =>
      lastCoordinateFiberPoint r.identityFiber t

/-- The proof-table position of a physical algebraic query occurrence. -/
def bundledPhysicalAlgebraicQueryPosition
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ} (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (q : bundledPhysicalAlgebraicQuerySlot F h) :
    Fin (bundledProofLength F (n + 1)) :=
  bundledProofPosition
    (bundledPhysicalAlgebraicPoint direction pivot nodes r q)

/-- The bundle coordinate selected by one of the five Edge positions. -/
def bundledPhysicalAlgebraicEdgeSlot
    {l n : ℕ}
    (nextLayer : Fin l → Fin l) (i : Fin l) (k : Fin 5) :
    proofOracleSlot l (n + 1) :=
  ![ constraintSlot i (0 : Fin (n + 2)) 0,
     constraintSlot i (0 : Fin (n + 2)) 1,
     assignmentSlot i,
     assignmentSlot (nextLayer i),
     assignmentSlot (nextLayer i) ] k

/-- Project the logical algebraic query view from whole physical bundle answers. -/
def bundledPhysicalAlgebraicFieldView
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (view : bundledPhysicalAlgebraicQuerySlot F h →
      bundledProofAlphabet F l (n + 1))
    (q : algebraicQuerySlot F l n h) : F :=
  match q with
  | Sum.inl q =>
      match q with
      | Sum.inl ⟨i, t⟩ => view (Sum.inl t) (assignmentSlot i)
      | Sum.inr ⟨i, j, b, t⟩ => view (Sum.inl t) (constraintSlot i j b)
  | Sum.inr (Sum.inl ⟨i, k, t⟩) =>
      view (Sum.inr (Sum.inl (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge i t k)))
        (bundledPhysicalAlgebraicEdgeSlot nextLayer i k)
  | Sum.inr (Sum.inr (Sum.inl q)) =>
      match q with
      | Sum.inl ⟨side, t⟩ =>
          let stage : Fin (n + 2) :=
            if side = 0 then r.zeroLine.1.succ else r.zeroLine.1.castSucc
          view (Sum.inr (Sum.inr (Sum.inl (Sum.inl t))))
            (constraintSlot r.zeroLine.2.1 stage r.zeroLine.2.2.1)
      | Sum.inr k =>
          view (Sum.inr (Sum.inr (Sum.inl (Sum.inr k))))
            (constraintSlot r.zeroLine.2.1 r.zeroLine.1.castSucc r.zeroLine.2.2.1)
  | Sum.inr (Sum.inr (Sum.inr ⟨i, b, t⟩)) =>
      view (Sum.inr (Sum.inr (Sum.inr t)))
        (constraintSlot i (Fin.last (n + 1)) b)

/-- The field view obtained from the canonical bundled proof oracle. -/
def bundledPhysicalAlgebraicCanonicalFieldView
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (r : AlgebraicTestRandom F Y l n h pivot) :
    algebraicQuerySlot F l n h → F :=
  bundledPhysicalAlgebraicFieldView pivot nextLayer edgeFlag edgeNudge r
    (fun q => bundledPhysicalFieldOracle (n + 1) assignment constraint
      (bundledPhysicalAlgebraicPoint direction pivot nodes r q))

/-- The §8.2 Robust Zero Propagation Test on the collapsed physical carrier.

§8.2 of the paper runs the zero-propagation check *for every* component `i = 0, …, l-1` and bit
`b ∈ {0,1}` on the same line; only the line itself is random.  Every value it needs is a coordinate
of a bundle symbol the verifier already reads at the zero-propagation points, so quantifying over
all `(i, b)` costs no extra physical query — and it is exactly what keeps the zero branch's
certified mass `Θ(1)` instead of `Θ(1/l)`: the logical zero view reconstructed by
`bundledPhysicalAlgebraicFieldView` only sees the sampled component `r.zeroLine.2.1` and bit
`r.zeroLine.2.2.1`, so the bad `(i, b)` would otherwise be hit with probability only `1/(2l)`.

The layer index `j = r.zeroLine.1` stays random: at ambient dimension `m` the queried line's free
axis is `j`, so a fixed line only carries one layer's check. -/
def bundledPhysicalAlgebraicZeroPropagationAccepts
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (constraintDegree : ℕ)
    (nodes : Fin h → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (view : (F ⊕ Fin h) → bundledProofAlphabet F l (n + 1)) : Prop :=
  ∀ (i : Fin l) (b : Fin 2),
    zeroPropagationQueryAccepts constraintDegree nodes
      (fun t : F => view (Sum.inl t)
        (constraintSlot i r.zeroLine.1.castSucc b))
      (fun t : F => view (Sum.inl t)
        (constraintSlot i r.zeroLine.1.succ b))
      (fun k : Fin h => view (Sum.inr k)
        (constraintSlot i r.zeroLine.1.castSucc b))

/-- The decoded bundled local predicate for the physical carrier.

Besides the four algebraic tests read off the reconstructed logical view, this conjoins the
all-component zero-propagation check of `bundledPhysicalAlgebraicZeroPropagationAccepts`, which is
the paper's Robust Zero Propagation Test.  Adding it preserves perfect completeness (the honest
bundled oracle satisfies Equation (7) for every `i, b`) and is what removes the `1/(2l)` sampling
loss from the zero branch. -/
def bundledPhysicalAlgebraicBinaryAccepts
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h bundleBits : ℕ}
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (answers : bundledPhysicalAlgebraicQuerySlot F h →
      Fin (2 ^ bundleBits)) : Prop :=
  ∃ bundleView : bundledPhysicalAlgebraicQuerySlot F h →
      bundledProofAlphabet F l (n + 1),
    (∀ q, fieldSymbolDecode (F := bundledProofAlphabet F l (n + 1)) (answers q) =
      some (bundleView q)) ∧
    (algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
      edgeRule₀ edgeRule₁ r
      (bundledPhysicalAlgebraicFieldView pivot nextLayer edgeFlag edgeNudge r bundleView) ∧
      bundledPhysicalAlgebraicZeroPropagationAccepts pivot constraintDegree nodes r
        (fun q => bundleView (Sum.inr (Sum.inr (Sum.inl q)))))

/-- Canonical whole-symbol answers satisfy the physical binary predicate whenever the decoded
field view satisfies the four algebraic tests and the all-component zero-propagation check. -/
theorem bundledPhysicalAlgebraicBinaryAccepts_canonical
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (hfield : algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
      edgeRule₀ edgeRule₁ r
      (bundledPhysicalAlgebraicCanonicalFieldView direction pivot nodes nextLayer
        edgeFlag edgeNudge assignment constraint r))
    (hzero : bundledPhysicalAlgebraicZeroPropagationAccepts pivot constraintDegree nodes r
      (fun q => bundledPhysicalFieldOracle (n + 1) assignment constraint
        (bundledPhysicalAlgebraicPoint direction pivot nodes r
          (Sum.inr (Sum.inr (Sum.inl q)))))) :
    bundledPhysicalAlgebraicBinaryAccepts pivot assignmentDegree constraintDegree nodes
      nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r
      (fun q => fieldSymbolEncode hcard
        (bundledPhysicalFieldOracle (n + 1) assignment constraint
          (bundledPhysicalAlgebraicPoint direction pivot nodes r q))) := by
  refine ⟨_, ?_, hfield, hzero⟩
  intro q
  exact fieldSymbolDecode_encode hcard _

/-- Readback of one physical query from the canonical bundled binary proof. -/
theorem bundledPhysicalBinaryProof_algebraicQuery_readback
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (q : bundledPhysicalAlgebraicQuerySlot F h) :
    bundledPhysicalBinaryProof hcard (n + 1) assignment constraint
        (bundledPhysicalAlgebraicQueryPosition direction pivot nodes r q) =
      fieldSymbolEncode hcard
        (bundledPhysicalFieldOracle (n + 1) assignment constraint
          (bundledPhysicalAlgebraicPoint direction pivot nodes r q)) := by
  exact bundledPhysicalBinaryProof_at hcard (n + 1) assignment constraint
    (bundledPhysicalAlgebraicPoint direction pivot nodes r q)

/-- The bundled algebraic-test verifier as a single `QueryPCPVerifier`: on random string `r` it
reads the proof positions of the physical query occurrences (numbered by `Fintype.equivFin`) and
accepts when the answers satisfy `bundledPhysicalAlgebraicBinaryAccepts`.  Its only valid proof is
the binary encoding `bundledPhysicalBinaryProof` of the bundled oracle of `assignment` and
`constraint`. -/
def bundledPhysicalAlgebraicVerifier
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F) :
    PCP.QueryPCPVerifier Unit
      (bundledProofLength F (n + 1)) bundleBits
      (bundledPhysicalAlgebraicQueryCount F h)
      (AlgebraicTestRandom F Y l n h pivot) where
  query := fun _ r q =>
    bundledPhysicalAlgebraicQueryPosition direction pivot nodes r
      ((Fintype.equivFin (bundledPhysicalAlgebraicQuerySlot F h)).symm q)
  acceptLocal := fun _ r answers =>
    bundledPhysicalAlgebraicBinaryAccepts pivot assignmentDegree constraintDegree
      nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r
      (fun q => answers (Fintype.equivFin
        (bundledPhysicalAlgebraicQuerySlot F h) q))
  validProof := fun _ proof =>
    proof = bundledPhysicalBinaryProof hcard (n + 1) assignment constraint

end

end
end PCP.BGHSV04
