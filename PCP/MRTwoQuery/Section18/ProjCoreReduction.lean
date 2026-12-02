import PCP.MRTwoQuery.Section15.Encoder
import Codes.Hadamard.Basic
import Codes.ReedMuller.Distance
import PCP.MRTwoQuery.Section18
import PCP.MRTwoQuery.TreePath
import PCP.MRTwoQuery.Section18.SigmaReconstruction

/-!
# The projection core of the §18 σ-reconstruction

A standalone concrete treatment of the two halves of `SigmaReconProjCore`
(`PCP.MRTwoQuery.Section18.SigmaReconstruction`), used in the proof of Proposition 18.4 of
Moshkovitz–Raz:

* **(A) Structural**: the Def 7.5(3) projection law `proj(a, σ, ξ) = σ(ξ)` on the concrete
  RM-RR left function space `Σ_{A,dec} = {f | Ω → 𝒟̃_dec}` (Definition 7.5).  On this
  construction the projection core is a single per-leaf equation, and the law is `Iff.rfl`.

* **(B) Leaf value / Tree-Path**: the step "an explained edge has a path answer consistent
  with some `na` in the list" (proof of Proposition 18.4), which is de Morgan over
  `TreePathGame.unexplainedBy`.  The per-depth readout `na (nodeAt leaf h) = P leaf h` is
  then `TreePathGame.pathConsistent` applied at `h`.  These are the core of the §17 list
  extraction that supplies the reconstructed leaf value.

The RM⋄Had codeword arithmetic of the leaf value itself (`σ(h) = f_ξ(P(h))` and
`φ(t)(y) = hadamard t y` in the proof of Proposition 18.4, and the vectors `vec_e` of §15)
is expressed through `RMHadEncoder.{hadEncode, rmEncode}` and
`Codes.Hadamard.{hadamard, hadamard_basisVector}`, and proved as the symbol identities
`hadEncode_eq_hadamard` and `hadEncode_basis_eq` (codeword-coordinate readout).

These statements are instantiated over the §9.3/§9.4 geometry in the R2 (geometry) data of
Lemma 9.5, in `PCP.MRTwoQuery.Section18.R2Geometry`.
-/

namespace PCP.MRTwoQuery
section

noncomputable section



/-! ## Tree-Path step: de Morgan over `unexplainedBy` -/

namespace TreePathGame

variable (G : TreePathGame) (P : PathStrategy G)
  (assignments : List (NodeAssignment G)) (leaf : G.Leaf)

/-- **de Morgan**: `¬ unexplainedBy ↔ explainedBy`.  `unexplainedBy` says "no list
assignment is path-consistent"; its negation is "some list assignment is path-consistent",
which is exactly `explainedBy` (proof of Proposition 18.4: an explained edge is consistent
with some `σ_{j,ι}` in the extracted list). -/
theorem not_unexplainedBy_iff_explainedBy :
    ¬ G.unexplainedBy P assignments leaf ↔ G.explainedBy P assignments leaf := by
  unfold unexplainedBy explainedBy
  constructor
  · intro hcon
    by_contra hno
    apply hcon
    intro sigma hmem hpc
    exact hno ⟨sigma, hmem, hpc⟩
  · rintro ⟨sigma, hmem, hpc⟩ hall
    exact hall sigma hmem hpc

/-- **The "explained ⟹ pathConsistent with some `na`" lemma** (the Tree-Path
step of half (B), proof of Proposition 18.4).  On an explained edge (`unexplainedBy` is
false) the path answer is consistent with some extracted list assignment `na`. -/
theorem exists_pathConsistent_of_not_unexplained
    (hexp : ¬ G.unexplainedBy P assignments leaf) :
    ∃ na ∈ assignments, G.pathConsistent P leaf na :=
  (G.not_unexplainedBy_iff_explainedBy P assignments leaf).mp hexp

/--
The indexed assignment family used by the §18 target reconstruction: index `j` returns the
`j`-th assignment of the extracted list when `j < assignments.length`, and `default`
otherwise.  This turns the paper's finite list `σ_{a,j}` into a total function
`ℕ → NodeAssignment G`.
-/
def assignmentAtOrDefault (default : NodeAssignment G)
    (j : ℕ) : NodeAssignment G :=
  if h : j < assignments.length then assignments.get ⟨j, h⟩ else default

theorem assignmentAtOrDefault_of_lt (default : NodeAssignment G)
    {j : ℕ} (hj : j < assignments.length) :
    G.assignmentAtOrDefault assignments default j = assignments.get ⟨j, hj⟩ := by
  unfold assignmentAtOrDefault
  simp [hj]

/--
Indexed form of `exists_pathConsistent_of_not_unexplained`.  If a leaf is not unexplained by
the extracted list, then some entry `assignments.get j`, `j : Fin assignments.length`, is
path-consistent with the path prover's answer.  The §18 proof uses this finite index to
flatten the per-vertex extraction lists into the global `j0` index.
-/
theorem exists_index_pathConsistent_of_not_unexplained
    (hexp : ¬ G.unexplainedBy P assignments leaf) :
    ∃ j : Fin assignments.length, G.pathConsistent P leaf (assignments.get j) := by
  have hmem : ∃ na ∈ assignments, G.pathConsistent P leaf na :=
    G.exists_pathConsistent_of_not_unexplained P assignments leaf hexp
  simpa [List.exists_mem_iff_get] using hmem

/--
Bounded natural-index form of `exists_pathConsistent_of_not_unexplained`.  If the extracted
list has length at most `L`, then a leaf that is not unexplained has a natural index
`j0 ∈ List.range L` at which `assignmentAtOrDefault` is path-consistent.  This is the
Tree-Path part of the paper's `j0 ∈ [l_in^*]` extraction.
-/
theorem exists_bounded_index_pathConsistent_of_not_unexplained
    (default : NodeAssignment G) {L : ℕ}
    (hLen : assignments.length ≤ L)
    (hexp : ¬ G.unexplainedBy P assignments leaf) :
    ∃ j0 ∈ List.range L,
      G.pathConsistent P leaf (G.assignmentAtOrDefault assignments default j0) := by
  obtain ⟨j, hpc⟩ :=
    G.exists_index_pathConsistent_of_not_unexplained P assignments leaf hexp
  refine ⟨j.1, List.mem_range.mpr (lt_of_lt_of_le j.2 hLen), ?_⟩
  rw [assignmentAtOrDefault_of_lt (G := G) (assignments := assignments)
    (default := default) j.2]
  exact hpc

/-- **Per-depth readout**: a path-consistent assignment
reads `na (nodeAt leaf h) = P leaf h` at every depth `h` (`σ(h) = f_ξ(P(h))` in the proof of
Proposition 18.4, the RM evaluation along the path). -/
theorem pathConsistent_value {G : TreePathGame} {P : PathStrategy G}
    {leaf : G.Leaf} {na : NodeAssignment G}
    (hpc : G.pathConsistent P leaf na) (h : Fin (G.depth + 1)) :
    na (G.nodeAt leaf h) = P leaf h :=
  hpc h

/--
Per-depth readout for the bounded index, used in the §15 RM-Hadamard readout: outside
the unexplained event, the selected indexed reconstruction assignment reads exactly the path
prover's symbol at every depth.
-/
theorem exists_bounded_index_value_of_not_unexplained
    (default : NodeAssignment G) {L : ℕ}
    (hLen : assignments.length ≤ L)
    (hexp : ¬ G.unexplainedBy P assignments leaf) :
    ∃ j0 ∈ List.range L,
      ∀ h : Fin (G.depth + 1),
        G.assignmentAtOrDefault assignments default j0 (G.nodeAt leaf h) = P leaf h := by
  obtain ⟨j0, hj0, hpc⟩ :=
    G.exists_bounded_index_pathConsistent_of_not_unexplained P assignments leaf default hLen hexp
  exact ⟨j0, hj0, fun h => G.pathConsistent_value hpc h⟩

end TreePathGame

/-! ## §18 target-index extraction -/

/--
The §17 list extraction in the indexed form required by the §18 target reconstruction.  For a
fixed outer-left vertex, `δ ∈ (0, 1)` such that the Hadamard game's `deltaMin` is at most
`section18InnerThreshold' input δ`, and concrete Tree/Path strategies, there is a list of
assignments of length at most the §18 list bound `l_in^*` whose unexplained acceptance probability is below `section18InnerThreshold'`;
and at every leaf outside the Tree-Path unexplained event, the default-extended assignment
family has a target index `j0 ∈ [l_in^*]` that reads the path prover's symbol at every depth.

The R2 step of Lemma 9.5 connects this to the strategies induced by the composed verifier
assignments.
-/
theorem section18_satisfactionStep_targetIndexedReadout
    (input : Section18CompositionInput)
    (tuple : Fin input.outer.tupleCount → Fin input.outer.tupleArity →
      input.outer.sourceDomain.Point)
    (a : (input.outer.instanceOf tuple).evalGraph.graph.A)
    (K V : Type) [Field K] [Fintype K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [Fintype V] [Nonempty V] [Fintype (V →ₗ[K] K)]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδT :
      (input.hadamardGameAt tuple a K V).deltaMin
        ≤ section18InnerThreshold' input δ)
    (T : (input.hadamardGameAt tuple a K V).TreeStrategy)
    (P : (input.hadamardGameAt tuple a K V).PathStrategy)
    (default : (input.hadamardGameAt tuple a K V).NodeAssignment) :
    ∃ assignments : List (input.hadamardGameAt tuple a K V).NodeAssignment,
      assignments.length ≤ section18TargetOuterListLen input δ ∧
        (input.hadamardGameAt tuple a K V).unexplainedAcceptProbability
          T P assignments < section18InnerThreshold' input δ ∧
        ∀ leaf : (input.hadamardGameAt tuple a K V).Leaf,
          ¬ (input.hadamardGameAt tuple a K V).unexplainedBy P assignments leaf →
            ∃ j0 ∈ List.range (section18TargetOuterListLen input δ),
              ∀ h : Fin ((input.hadamardGameAt tuple a K V).depth + 1),
                (input.hadamardGameAt tuple a K V).assignmentAtOrDefault
                    assignments default j0
                    ((input.hadamardGameAt tuple a K V).nodeAt leaf h) =
                  P leaf h := by
  obtain ⟨assignments, hLen, hUnexplained⟩ :=
    section18_satisfactionStep_targetBounded input tuple a K V hδ0 hδ1 hδT T P
  refine ⟨assignments, hLen, hUnexplained, ?_⟩
  intro leaf hExplained
  exact TreePathGame.exists_bounded_index_value_of_not_unexplained
    (G := input.hadamardGameAt tuple a K V) (P := P)
    (assignments := assignments) (leaf := leaf) default hLen hExplained

/-! ## The concrete Def 7.5(3) projection law -/

namespace ProjCoreConcrete

open PCP.MRTwoQuery.RMHadEncoder Codes.Hadamard Codes.Hadamard

variable {Target : FunctionDomain} {Omega : Type}

/-- **The concrete RM-RR left decoded alphabet** `Σ_{A,dec} = {f | Ω → 𝒟̃_dec}`
(Definition 7.5).  A decoded left assignment is a function from labels `Ω` to decoded
target messages. -/
abbrev SigmaADecoded (Target : FunctionDomain) (Omega : Type) : Type :=
  Omega → Target.Decoded

/-- **The concrete Def 7.5(3) projection** `proj(a, σ, ξ) = σ(ξ)`.  On
the function-space left alphabet this is leaf evaluation: it discards `a` and
evaluates `σ` at `ξ`. -/
def projConcrete (a : Type) (_a₀ : a) (σ : SigmaADecoded Target Omega) (ξ : Omega) :
    Target.Decoded :=
  σ ξ

/-- **Def 7.5(3) structural law, by `Iff.rfl`**: on the concrete
function-space construction, `projConcrete a σ ξ = target ↔ σ ξ = target`.  This is the
whole concrete content of half (A). -/
theorem projConcrete_eq_iff {a : Type} (a₀ : a) (σ : SigmaADecoded Target Omega)
    (ξ : Omega) (target : Target.Decoded) :
    projConcrete a a₀ σ ξ = target ↔ σ ξ = target := by
  unfold projConcrete
  rfl

/-- A concrete reconstructed leaf-assignment model: given a per-leaf readout
`readAt : Ω → 𝒟̃_dec` (the §17-extracted leaf value `σ_{a_out,j,ι}(·)`), the reconstructed
σ is `readAt` itself.  This makes the proj-core collapse to the single leaf equation. -/
def reconstructModel (readAt : SigmaADecoded Target Omega) : SigmaADecoded Target Omega :=
  readAt

/-- **The projection core is one leaf equation** on the concrete construction:
given the leaf readout `readAt ξ = target` (the §17 explained-edge value), the concrete
identity `projConcrete a (reconstructModel readAt) ξ = target` holds.  No codeword
evaluation is involved; it is the label-readout identity. -/
theorem projCore_concrete {a : Type} (a₀ : a) (readAt : SigmaADecoded Target Omega)
    (ξ : Omega) (target : Target.Decoded) (hleaf : readAt ξ = target) :
    projConcrete a a₀ (reconstructModel readAt) ξ = target := by
  unfold projConcrete reconstructModel
  exact hleaf

/-! ### RM⋄Had codeword-symbol arithmetic of the leaf value

The leaf value `f_{ξ_out}(P_{a_out,ξ_out}(h))` (`σ(h) = f_ξ(P(h))` in the proof of
Proposition 18.4) is an RM⋄Had codeword evaluation.  We record the `φ` symbol identity
`φ(t)(y) = hadamard t y` (`hadEncode`, the code item of that proof) and the coordinate
readout `φ(t)(e_i) = t_i` (the `vec_e` bijection of §15). -/

/-- **The φ symbol identity** (proof of Proposition 18.4): the 𝕃-Hadamard encoder
`hadEncode` is the symbol `φ(t)(y) = ∑ i, y_i t_i = hadamard t y`.  Definitional. -/
theorem hadEncode_eq_hadamard {ι K : Type*} [Fintype ι] [Semiring K]
    (t : ι → K) (y : ι → K) :
    hadEncode t y = hadamard t y := rfl

/-- **The `vec_e` coordinate readout** (§15): the φ codeword of `t` read at the
standard basis vector `e_i` recovers the coordinate `t_i`.  This is the RM⋄Had
codeword-coordinate bijection that makes the leaf value concrete.  Delegates to
`hadamard_basisVector`. -/
theorem hadEncode_basis_eq {ι K : Type*} [Fintype ι] [DecidableEq ι] [Semiring K]
    (t : ι → K) (i : ι) :
    hadEncode t (basisVector (K := K) i) = t i := by
  rw [hadEncode_eq_hadamard]
  exact hadamard_basisVector t i

/-- **RM base-layer codeword readout** (§15: the RM evaluation table `x ↦ P(x)` of
the message polynomial `P`).  `rmEncode P x = MvPolynomial.eval x P`, the RM codeword
value at evaluation point `x`: the `f_ξ(P(h))` of the proof of Proposition 18.4 before the
𝕃-Hadamard layer.  Definitional. -/
theorem rmEncode_eval {K : Type*} [CommSemiring K] {n : ℕ}
    (P : MvPolynomial (Fin n) K) (x : Fin n → K) :
    rmEncode (n := n) P x = MvPolynomial.eval x P := rfl

end ProjCoreConcrete

/-- The leaf-value split used by the concrete §15/RM-Hadamard readout: if the
reconstructed leaf readout agrees with the extracted node assignment at `ξ`, and that
node assignment has the target value there, then the reconstructed leaf has the target
value. -/
theorem reconstruct_leaf_eq_of_split {Leaf Target : Type*}
    (leafEvalRecon na : Leaf → Target) (innerMsgToOuterTarget : Target) (ξ : Leaf)
    (hRecon : leafEvalRecon ξ = na ξ)
    (hReadout : na ξ = innerMsgToOuterTarget) :
    leafEvalRecon ξ = innerMsgToOuterTarget := by
  rw [hRecon, hReadout]

end

end
end PCP.MRTwoQuery
