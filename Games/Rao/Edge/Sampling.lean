import Games.Projection.Edge.CorrelatedSamplingKernel
import Games.Rao.Edge.Variables

/-!
# Endpoint-indexed Rao auxiliary sample laws

This file defines, for the edge-sampled form of the parallel repetition argument of Anup Rao,
*Parallel Repetition in Projection Games and a Concentration Bound*, the finite family of
auxiliary-sample distributions used in the correlated-sampling step at a target coordinate `j`.
Alice's law `edgeRaoSampleGivenLeftCoord` conditions the hidden edge vector on Alice's question
`x` in coordinate `j`; Bob's law conditions on Bob's question `y`; the true law
`edgeRaoTrueReferenceLaw` conditions on the whole hidden edge `e`. Each also draws an independent
side-revealing mask. The same laws are defined for Rao's variable `(A, R_{-i})` alone (the
`ARMinus` declarations), where the two players correlated-sample `(A, R_{-i})` and then complete
their repeated question views locally.

The file proves the data-processing bounds comparing the endpoint laws with the true law, the
same-sample identities expressing each ideal error as a total variation (TV) distance, and the
identity for the correlated-sampling mismatch sum. It then turns a correlated-sampling protocol
on these laws into edge-view embeddings (`EdgeViewEmbedding`) of the conditioned coordinate views
with the explicit error `edgeRaoErrorLeft` (resp. `edgeRaoARMinusErrorLeft`) and its Bob
counterpart.
-/

namespace Games.Rao

noncomputable section

section
open Probability Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]

/-- Rao auxiliary sample law seen from Alice's endpoint in the target coordinate `j`.  It samples
the conditioned hidden edge vector from Alice's endpoint fiber (Alice's question in coordinate `j`
is `x`) and an independent fair side mask, and returns the resulting `EdgeRaoSample`: the public
Rao variable, Alice's answers on `I`, and the repeated question views. -/
def _root_.Games.EdgeProjectionGame.edgeRaoSampleGivenLeftCoord
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (x : X) :
    FDist (EdgeRaoSample G n) :=
  ((G.conditionedRawEdgesGivenLeftCoord n σ I hI j x).prod
      (FDist.iid edgeRaoFairBool n)).map fun ev =>
    G.edgeRaoSample n σ I j ev.1 ev.2

/-- Rao auxiliary sample law seen from Bob's target-coordinate endpoint. -/
def _root_.Games.EdgeProjectionGame.edgeRaoSampleGivenRightCoord
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (y : Y) :
    FDist (EdgeRaoSample G n) :=
  ((G.conditionedRawEdgesGivenRightCoord n σ I hI j y).prod
      (FDist.iid edgeRaoFairBool n)).map fun ev =>
    G.edgeRaoSample n σ I j ev.1 ev.2

/-- The finite family of endpoint-local Rao auxiliary sample laws for one target coordinate. -/
def _root_.Games.EdgeProjectionGame.edgeRaoReferenceDistributions
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : Finset (FDist (EdgeRaoSample G n)) := by
  classical
  exact
    (Finset.univ.image fun x : X => G.edgeRaoSampleGivenLeftCoord n σ I hI j x) ∪
      (Finset.univ.image fun y : Y => G.edgeRaoSampleGivenRightCoord n σ I hI j y)

/-- Alice's endpoint-indexed Rao auxiliary sample law as a member of the finite reference family. -/
def _root_.Games.EdgeProjectionGame.edgeRaoReferenceDA
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (x : X) :
    {D : FDist (EdgeRaoSample G n) // D ∈ G.edgeRaoReferenceDistributions n σ I hI j} := by
  classical
  refine ⟨G.edgeRaoSampleGivenLeftCoord n σ I hI j x, ?_⟩
  simp [edgeRaoReferenceDistributions]

/-- Bob's endpoint-indexed Rao auxiliary sample law as a member of the finite reference family. -/
def _root_.Games.EdgeProjectionGame.edgeRaoReferenceDB
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (y : Y) :
    {D : FDist (EdgeRaoSample G n) // D ∈ G.edgeRaoReferenceDistributions n σ I hI j} := by
  classical
  refine ⟨G.edgeRaoSampleGivenRightCoord n σ I hI j y, ?_⟩
  simp [edgeRaoReferenceDistributions]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The projection of an auxiliary sample to Rao's variable `(A, R_{-i})`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusOfSample
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (ω : EdgeRaoSample G n) : (Fin n → Option A) × EdgeRaoR G n :=
  (ω.a, ω.r)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Alice's endpoint law for Rao's variable `(A, R_{-i})`: the image of
`edgeRaoSampleGivenLeftCoord` under `edgeRaoARMinusOfSample`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusGivenLeftCoord
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (x : X) :
    FDist ((Fin n → Option A) × EdgeRaoR G n) :=
  (G.edgeRaoSampleGivenLeftCoord n σ I hI j x).map (G.edgeRaoARMinusOfSample n)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Bob's endpoint law for Rao's variable `(A, R_{-i})`: the image of
`edgeRaoSampleGivenRightCoord` under `edgeRaoARMinusOfSample`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusGivenRightCoord
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (y : Y) :
    FDist ((Fin n → Option A) × EdgeRaoR G n) :=
  (G.edgeRaoSampleGivenRightCoord n σ I hI j y).map (G.edgeRaoARMinusOfSample n)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The finite family of endpoint-local `(A, R_{-i})` laws for one target coordinate. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusReferenceDistributions
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : Finset (FDist ((Fin n → Option A) × EdgeRaoR G n)) := by
  classical
  exact
    (Finset.univ.image fun x : X => G.edgeRaoARMinusGivenLeftCoord n σ I hI j x) ∪
      (Finset.univ.image fun y : Y => G.edgeRaoARMinusGivenRightCoord n σ I hI j y)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Alice's endpoint-indexed `(A, R_{-i})` law as a member of the finite family
`edgeRaoARMinusReferenceDistributions`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusReferenceDA
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (x : X) :
    {D : FDist ((Fin n → Option A) × EdgeRaoR G n) //
      D ∈ G.edgeRaoARMinusReferenceDistributions n σ I hI j} := by
  classical
  refine ⟨G.edgeRaoARMinusGivenLeftCoord n σ I hI j x, ?_⟩
  simp [edgeRaoARMinusReferenceDistributions]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Bob's endpoint-indexed `(A, R_{-i})` law as a member of the finite family
`edgeRaoARMinusReferenceDistributions`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusReferenceDB
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (y : Y) :
    {D : FDist ((Fin n → Option A) × EdgeRaoR G n) //
      D ∈ G.edgeRaoARMinusReferenceDistributions n σ I hI j} := by
  classical
  refine ⟨G.edgeRaoARMinusGivenRightCoord n σ I hI j y, ?_⟩
  simp [edgeRaoARMinusReferenceDistributions]

/-- Alice's local view postprocessor for the endpoint-local Rao auxiliary laws: overwrite
coordinate `j` of the stored Alice view with her own question `x` (`edgeRaoPhi`). -/
def _root_.Games.EdgeProjectionGame.edgeRaoReferencePhi
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (j : Fin n) (x : X) (ω : EdgeRaoSample G n) : Fin n → X :=
  G.edgeRaoPhi n j x ω

/-- Bob's local view postprocessor for the endpoint-local Rao auxiliary laws: overwrite
coordinate `j` of the stored Bob view with his own question `y` (`edgeRaoPsi`). -/
def _root_.Games.EdgeProjectionGame.edgeRaoReferencePsi
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (j : Fin n) (y : Y) (ω : EdgeRaoSample G n) : Fin n → Y :=
  G.edgeRaoPsi n j y ω

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Alice-reference same-sample kernels for the Rao auxiliary laws are exactly the kernel obtained
by sampling Alice's endpoint-indexed auxiliary law and postprocessing the two views with the base
edge endpoints. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoSameSampleKernel_reference_eq_left
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (e : E) :
    G.edgeSameSampleKernel
        (G.edgeRaoReferenceDA n σ I hI j)
        (G.edgeRaoReferencePhi n j)
        (G.edgeRaoReferencePsi n j) e =
      (G.edgeRaoSampleGivenLeftCoord n σ I hI j (G.left e)).map fun ω =>
        (e, (G.edgeRaoPhi n j (G.left e) ω, G.edgeRaoPsi n j (G.right e) ω)) := by
  rfl

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Bob-reference same-sample kernels for the Rao auxiliary laws are exactly the kernel obtained
by sampling Bob's endpoint-indexed auxiliary law and postprocessing the two views with the base
edge endpoints. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoSameSampleKernel_reference_eq_right
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (e : E) :
    G.edgeSameSampleKernelRight
        (G.edgeRaoReferenceDB n σ I hI j)
        (G.edgeRaoReferencePhi n j)
        (G.edgeRaoReferencePsi n j) e =
      (G.edgeRaoSampleGivenRightCoord n σ I hI j (G.right e)).map fun ω =>
        (e, (G.edgeRaoPhi n j (G.left e) ω, G.edgeRaoPsi n j (G.right e) ω)) := by
  rfl

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Output-level Alice-reference form of `edgeRaoSameSampleKernel_reference_eq_left`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoSameSampleOutput_reference_eq_left
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (Pe : FDist E) :
    Pe.bind
        (G.edgeSameSampleKernel
          (G.edgeRaoReferenceDA n σ I hI j)
          (G.edgeRaoReferencePhi n j)
          (G.edgeRaoReferencePsi n j)) =
      Pe.bind fun e =>
        (G.edgeRaoSampleGivenLeftCoord n σ I hI j (G.left e)).map fun ω =>
          (e, (G.edgeRaoPhi n j (G.left e) ω, G.edgeRaoPsi n j (G.right e) ω)) := by
  rfl

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Output-level Bob-reference form of `edgeRaoSameSampleKernel_reference_eq_right`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoSameSampleOutput_reference_eq_right
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (Pe : FDist E) :
    Pe.bind
        (G.edgeSameSampleKernelRight
          (G.edgeRaoReferenceDB n σ I hI j)
          (G.edgeRaoReferencePhi n j)
          (G.edgeRaoReferencePsi n j)) =
      Pe.bind fun e =>
        (G.edgeRaoSampleGivenRightCoord n σ I hI j (G.right e)).map fun ω =>
          (e, (G.edgeRaoPhi n j (G.left e) ω, G.edgeRaoPsi n j (G.right e) ω)) := by
  rfl

/-- The conditioned raw edge vector, paired with the full hidden edge in coordinate `j`.

This is the common hidden-edge fiber to which the endpoint Rao reference laws are compared in the
averaged analytic estimate. -/
def _root_.Games.EdgeProjectionGame.conditionedRawEdgesWithEdgeCoord
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : FDist (E × (Fin n → E)) :=
  (G.conditionedEdgesOnWins n σ I hI).map fun es => (es j, es)

/-- Conditional law of the raw edge vector given the full hidden edge in coordinate `j`. -/
def _root_.Games.EdgeProjectionGame.conditionedRawEdgesGivenEdgeCoord
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : E → FDist (Fin n → E) := by
  classical
  have hEdges : Nonempty (Fin n → E) :=
    FDist.nonempty_of_fdist (G.conditionedEdgesOnWins n σ I hI)
  letI : Nonempty (Fin n → E) := hEdges
  exact fun e => (G.conditionedRawEdgesWithEdgeCoord n σ I hI j).condFst e

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
theorem _root_.Games.EdgeProjectionGame.conditionedRawEdgesWithEdgeCoord_map_coord
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    (G.conditionedRawEdgesWithEdgeCoord n σ I hI j).map Prod.fst =
      G.conditionedCoordinateEdgeMarginal n σ I hI j := by
  classical
  unfold conditionedRawEdgesWithEdgeCoord conditionedCoordinateEdgeMarginal
  rw [FDist.map_map]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Disintegration of the conditioned raw edge vector over the full hidden coordinate edge. -/
theorem _root_.Games.EdgeProjectionGame.conditionedRawEdgesWithEdgeCoord_bind_kernel
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    (G.conditionedCoordinateEdgeMarginal n σ I hI j).bind
        (fun e =>
          (G.conditionedRawEdgesGivenEdgeCoord n σ I hI j e).map fun es => (e, es)) =
      G.conditionedRawEdgesWithEdgeCoord n σ I hI j := by
  classical
  have hEdges : Nonempty (Fin n → E) :=
    FDist.nonempty_of_fdist (G.conditionedEdgesOnWins n σ I hI)
  let : Nonempty (Fin n → E) := hEdges
  rw [← G.conditionedRawEdgesWithEdgeCoord_map_coord n σ I hI j]
  unfold conditionedRawEdgesGivenEdgeCoord
  exact FDist.bind_fst_condFst (G.conditionedRawEdgesWithEdgeCoord n σ I hI j)

/-- The true Rao auxiliary reference law conditioned on the full hidden coordinate edge.

Unlike the endpoint laws `edgeRaoSampleGivenLeftCoord` and `edgeRaoSampleGivenRightCoord`, this
law conditions on the hidden edge `e` itself, then samples Rao's independent side mask. -/
def _root_.Games.EdgeProjectionGame.edgeRaoTrueReferenceLaw
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (e : E) :
    FDist (EdgeRaoSample G n) :=
  ((G.conditionedRawEdgesGivenEdgeCoord n σ I hI j e).prod
      (FDist.iid edgeRaoFairBool n)).map fun ev =>
    G.edgeRaoSample n σ I j ev.1 ev.2

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The true law of Rao's variable `(A, R_{-i})` given the full hidden edge `e` in coordinate `j`:
the image of `edgeRaoTrueReferenceLaw` under `edgeRaoARMinusOfSample`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusTrueReferenceLaw
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (e : E) :
    FDist ((Fin n → Option A) × EdgeRaoR G n) :=
  (G.edgeRaoTrueReferenceLaw n σ I hI j e).map (G.edgeRaoARMinusOfSample n)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The TV distance between Alice's endpoint sample law and the true sample law given the edge `e`
is at most the TV distance between the underlying conditioned raw-edge fibers (data processing:
the independent mask and the map to `EdgeRaoSample` cannot increase it). -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoSampleGivenLeftCoord_trueReferenceLaw_tv_le_rawFiber
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (e : E) :
    FDist.tv
        (G.edgeRaoSampleGivenLeftCoord n σ I hI j (G.left e))
        (G.edgeRaoTrueReferenceLaw n σ I hI j e)
      ≤
    FDist.tv
        (G.conditionedRawEdgesGivenLeftCoord n σ I hI j (G.left e))
        (G.conditionedRawEdgesGivenEdgeCoord n σ I hI j e) := by
  unfold edgeRaoSampleGivenLeftCoord edgeRaoTrueReferenceLaw
  exact le_trans
    (FDist.tv_map_le
      ((G.conditionedRawEdgesGivenLeftCoord n σ I hI j (G.left e)).prod
        (FDist.iid edgeRaoFairBool n))
      ((G.conditionedRawEdgesGivenEdgeCoord n σ I hI j e).prod
        (FDist.iid edgeRaoFairBool n))
      (fun ev => G.edgeRaoSample n σ I j ev.1 ev.2))
    (FDist.tv_prod_right_le
      (G.conditionedRawEdgesGivenLeftCoord n σ I hI j (G.left e))
      (G.conditionedRawEdgesGivenEdgeCoord n σ I hI j e)
      (FDist.iid edgeRaoFairBool n))

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The TV distance between Bob's endpoint sample law and the true sample law given the edge `e`
is at most the TV distance between the underlying conditioned raw-edge fibers (data processing:
the independent mask and the map to `EdgeRaoSample` cannot increase it). -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoSampleGivenRightCoord_trueReferenceLaw_tv_le_rawFiber
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (e : E) :
    FDist.tv
        (G.edgeRaoSampleGivenRightCoord n σ I hI j (G.right e))
        (G.edgeRaoTrueReferenceLaw n σ I hI j e)
      ≤
    FDist.tv
        (G.conditionedRawEdgesGivenRightCoord n σ I hI j (G.right e))
        (G.conditionedRawEdgesGivenEdgeCoord n σ I hI j e) := by
  unfold edgeRaoSampleGivenRightCoord edgeRaoTrueReferenceLaw
  exact le_trans
    (FDist.tv_map_le
      ((G.conditionedRawEdgesGivenRightCoord n σ I hI j (G.right e)).prod
        (FDist.iid edgeRaoFairBool n))
      ((G.conditionedRawEdgesGivenEdgeCoord n σ I hI j e).prod
        (FDist.iid edgeRaoFairBool n))
      (fun ev => G.edgeRaoSample n σ I j ev.1 ev.2))
    (FDist.tv_prod_right_le
      (G.conditionedRawEdgesGivenRightCoord n σ I hI j (G.right e))
      (G.conditionedRawEdgesGivenEdgeCoord n σ I hI j e)
      (FDist.iid edgeRaoFairBool n))

/-- The exact same-sample completion kernel obtained from the true hidden-edge fiber. -/
def _root_.Games.EdgeProjectionGame.conditionedTrueEdgeSameSampleKernel
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (e : E) :
    FDist (E × ((Fin n → X) × (Fin n → Y))) :=
  (G.conditionedRawEdgesGivenEdgeCoord n σ I hI j e).map fun es =>
    (e, ((G.parallelRepeat n).left es, (G.parallelRepeat n).right es))

/-- The common same-sample output postprocessor applied to a Rao auxiliary sample once the true
target hidden edge is known. -/
def _root_.Games.EdgeProjectionGame.edgeRaoSameSampleOutputMap
    (G : EdgeProjectionGame X Y A B E) (n : ℕ) (j : Fin n) (e : E) :
    EdgeRaoSample G n → E × ((Fin n → X) × (Fin n → Y)) :=
  fun ω => (e, (G.edgeRaoPhi n j (G.left e) ω, G.edgeRaoPsi n j (G.right e) ω))

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- A positive full-edge coordinate fiber is supported on raw edge vectors whose target coordinate
is the conditioned edge. -/
theorem _root_.Games.EdgeProjectionGame.conditionedRawEdgesGivenEdgeCoord_apply_eq_zero_of_coord_ne
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (e : E)
    (hPe : (G.conditionedCoordinateEdgeMarginal n σ I hI j).p e ≠ 0)
    {es : Fin n → E} (hes : es j ≠ e) :
    (G.conditionedRawEdgesGivenEdgeCoord n σ I hI j e).p es = 0 := by
  classical
  have hEdges : Nonempty (Fin n → E) :=
    FDist.nonempty_of_fdist (G.conditionedEdgesOnWins n σ I hI)
  let : Nonempty (Fin n → E) := hEdges
  unfold conditionedRawEdgesGivenEdgeCoord
  have hMarg : ((G.conditionedRawEdgesWithEdgeCoord n σ I hI j).map Prod.fst).p e ≠ 0 := by
    rw [G.conditionedRawEdgesWithEdgeCoord_map_coord n σ I hI j]
    exact hPe
  rw [FDist.condFst_apply_of_marginal_ne_zero _ e hMarg es]
  have hjoint : (G.conditionedRawEdgesWithEdgeCoord n σ I hI j).p (e, es) = 0 := by
    unfold conditionedRawEdgesWithEdgeCoord
    rw [FDist.map_apply]
    unfold FDist.probNNReal
    rw [Finset.sum_eq_zero]
    intro es' _hes'
    by_cases h : (es' j, es') = (e, es)
    · have hcoord : es j = e := by
        have h1 : es' j = e := (Prod.ext_iff.mp h).1
        have h2 : es' = es := (Prod.ext_iff.mp h).2
        rw [← h2]
        exact h1
      exact False.elim (hes hcoord)
    · simp [h]
  rw [hjoint]
  simp

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- On a positive full-edge coordinate fiber, mapping the true Rao reference law through the
same-sample output postprocessor gives the exact true hidden-edge completion kernel. -/
theorem _root_.Games.EdgeProjectionGame.conditionedTrueEdgeSameSampleKernel_eq_trueReferenceLaw_map_of_edge_pos
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (e : E)
    (hPe : (G.conditionedCoordinateEdgeMarginal n σ I hI j).p e ≠ 0) :
    G.conditionedTrueEdgeSameSampleKernel n σ I hI j e =
      (G.edgeRaoTrueReferenceLaw n σ I hI j e).map
        (G.edgeRaoSameSampleOutputMap n j e) := by
  classical
  let μ := G.conditionedRawEdgesGivenEdgeCoord n σ I hI j e
  let m := FDist.iid edgeRaoFairBool n
  let sample : (Fin n → E) × (Fin n → Bool) → EdgeRaoSample G n :=
    fun ev => G.edgeRaoSample n σ I j ev.1 ev.2
  let out : EdgeRaoSample G n → E × ((Fin n → X) × (Fin n → Y)) :=
    G.edgeRaoSameSampleOutputMap n j e
  let rawOut : (Fin n → E) → E × ((Fin n → X) × (Fin n → Y)) :=
    fun es => (e, ((G.parallelRepeat n).left es, (G.parallelRepeat n).right es))
  change μ.map rawOut = ((μ.prod m).map sample).map out
  rw [FDist.map_map (μ.prod m) sample out]
  calc
    μ.map rawOut = ((μ.prod m).map Prod.fst).map rawOut := by
      rw [FDist.prod_map_fst]
    _ = (μ.prod m).map (fun ev => rawOut ev.1) := by
      rw [FDist.map_map]
    _ = (μ.prod m).map (fun ev => out (sample ev)) := by
      apply FDist.ext
      intro z
      rw [FDist.map_apply (μ := μ.prod m) (f := fun ev => rawOut ev.1) (b := z)]
      rw [FDist.map_apply (μ := μ.prod m) (f := fun ev => out (sample ev)) (b := z)]
      unfold FDist.probNNReal
      refine Finset.sum_congr rfl ?_
      intro ev _hev
      by_cases hmass : ((μ.prod m).p ev) = 0
      · simp [hmass]
      · have hcond_ne : μ.p ev.1 ≠ 0 := by
          intro hzero
          apply hmass
          rw [FDist.prod_apply, hzero]
          simp
        have hcoord : ev.1 j = e := by
          by_contra hne
          have hz := G.conditionedRawEdgesGivenEdgeCoord_apply_eq_zero_of_coord_ne
            n σ I hI j e hPe hne
          exact hcond_ne hz
        have hleft : G.left e = G.left (ev.1 j) := by rw [hcoord]
        have hright : G.right e = G.right (ev.1 j) := by rw [hcoord]
        have hmapeq : out (sample ev) = rawOut ev.1 := by
          dsimp [out, sample, rawOut, edgeRaoSameSampleOutputMap]
          rw [hleft, hright]
          rw [G.edgeRaoPhi_sample_left, G.edgeRaoPsi_sample_right]
          simp [EdgeProjectionGame.parallelRepeat_left_apply,
            EdgeProjectionGame.parallelRepeat_right_apply]
        simp [hmapeq]

/-- Output distribution of the exact true hidden-edge completion kernel. -/
def _root_.Games.EdgeProjectionGame.conditionedTrueEdgeSameSampleOutput
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    FDist (E × ((Fin n → X) × (Fin n → Y))) :=
  (G.conditionedCoordinateEdgeMarginal n σ I hI j).bind
    (G.conditionedTrueEdgeSameSampleKernel n σ I hI j)

/-- Alice-reference same-sample output for the endpoint-local Rao auxiliary law. -/
def _root_.Games.EdgeProjectionGame.edgeRaoAliceReferenceSameSampleOutput
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    FDist (E × ((Fin n → X) × (Fin n → Y))) :=
  (G.conditionedCoordinateEdgeMarginal n σ I hI j).bind fun e =>
    (G.edgeRaoSampleGivenLeftCoord n σ I hI j (G.left e)).map fun ω =>
      (e, (G.edgeRaoPhi n j (G.left e) ω, G.edgeRaoPsi n j (G.right e) ω))

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
theorem _root_.Games.EdgeProjectionGame.edgeRaoAliceReferenceSameSampleOutput_eq_bind_map
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    G.edgeRaoAliceReferenceSameSampleOutput n σ I hI j =
      (G.conditionedCoordinateEdgeMarginal n σ I hI j).bind fun e =>
        (G.edgeRaoSampleGivenLeftCoord n σ I hI j (G.left e)).map
          (G.edgeRaoSameSampleOutputMap n j e) := by
  rfl

/-- Bob-reference same-sample output for the endpoint-local Rao auxiliary law. -/
def _root_.Games.EdgeProjectionGame.edgeRaoBobReferenceSameSampleOutput
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    FDist (E × ((Fin n → X) × (Fin n → Y))) :=
  (G.conditionedCoordinateEdgeMarginal n σ I hI j).bind fun e =>
    (G.edgeRaoSampleGivenRightCoord n σ I hI j (G.right e)).map fun ω =>
      (e, (G.edgeRaoPhi n j (G.left e) ω, G.edgeRaoPsi n j (G.right e) ω))

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
theorem _root_.Games.EdgeProjectionGame.edgeRaoBobReferenceSameSampleOutput_eq_bind_map
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    G.edgeRaoBobReferenceSameSampleOutput n σ I hI j =
      (G.conditionedCoordinateEdgeMarginal n σ I hI j).bind fun e =>
        (G.edgeRaoSampleGivenRightCoord n σ I hI j (G.right e)).map
          (G.edgeRaoSameSampleOutputMap n j e) := by
  rfl

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The Alice-reference same-sample output is controlled by the sample-law distance to the true
Rao reference law, averaged over the conditioned hidden target edge. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoAliceReferenceSameSampleOutput_trueCompletion_tv_le_sample
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    FDist.tv
        (G.edgeRaoAliceReferenceSameSampleOutput n σ I hI j)
        (G.conditionedTrueEdgeSameSampleOutput n σ I hI j)
      ≤
    ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ I hI j).p e : ℝ) *
      FDist.tv
        (G.edgeRaoSampleGivenLeftCoord n σ I hI j (G.left e))
        (G.edgeRaoTrueReferenceLaw n σ I hI j e) := by
  classical
  let Pe := G.conditionedCoordinateEdgeMarginal n σ I hI j
  let Kleft : E → FDist (E × ((Fin n → X) × (Fin n → Y))) := fun e =>
    (G.edgeRaoSampleGivenLeftCoord n σ I hI j (G.left e)).map
      (G.edgeRaoSameSampleOutputMap n j e)
  let Ktrue : E → FDist (E × ((Fin n → X) × (Fin n → Y))) := fun e =>
    G.conditionedTrueEdgeSameSampleKernel n σ I hI j e
  have hbind :
      FDist.tv (Pe.bind Kleft) (Pe.bind Ktrue) ≤
        ∑ e, (Pe.p e : ℝ) * FDist.tv (Kleft e) (Ktrue e) :=
    FDist.tv_bind_kernels_le_sum_tv Pe Kleft Ktrue
  have htarget :
      FDist.tv
          (G.edgeRaoAliceReferenceSameSampleOutput n σ I hI j)
          (G.conditionedTrueEdgeSameSampleOutput n σ I hI j) ≤
        ∑ e, (Pe.p e : ℝ) * FDist.tv (Kleft e) (Ktrue e) := by
    rw [G.edgeRaoAliceReferenceSameSampleOutput_eq_bind_map n σ I hI j]
    exact hbind
  exact le_trans htarget (by
    refine Finset.sum_le_sum ?_
    intro e _he
    by_cases hPe : Pe.p e = 0
    · simp [Pe, Kleft, Ktrue, hPe]
    · have hker := G.conditionedTrueEdgeSameSampleKernel_eq_trueReferenceLaw_map_of_edge_pos
        n σ I hI j e hPe
      dsimp [Kleft, Ktrue]
      rw [hker]
      exact mul_le_mul_of_nonneg_left
        (FDist.tv_map_le
          (G.edgeRaoSampleGivenLeftCoord n σ I hI j (G.left e))
          (G.edgeRaoTrueReferenceLaw n σ I hI j e)
          (G.edgeRaoSameSampleOutputMap n j e))
        (NNReal.coe_nonneg _))

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The Bob-reference same-sample output is controlled by the sample-law distance to the true
Rao reference law, averaged over the conditioned hidden target edge. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoBobReferenceSameSampleOutput_trueCompletion_tv_le_sample
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    FDist.tv
        (G.edgeRaoBobReferenceSameSampleOutput n σ I hI j)
        (G.conditionedTrueEdgeSameSampleOutput n σ I hI j)
      ≤
    ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ I hI j).p e : ℝ) *
      FDist.tv
        (G.edgeRaoTrueReferenceLaw n σ I hI j e)
        (G.edgeRaoSampleGivenRightCoord n σ I hI j (G.right e)) := by
  classical
  let Pe := G.conditionedCoordinateEdgeMarginal n σ I hI j
  let Kright : E → FDist (E × ((Fin n → X) × (Fin n → Y))) := fun e =>
    (G.edgeRaoSampleGivenRightCoord n σ I hI j (G.right e)).map
      (G.edgeRaoSameSampleOutputMap n j e)
  let Ktrue : E → FDist (E × ((Fin n → X) × (Fin n → Y))) := fun e =>
    G.conditionedTrueEdgeSameSampleKernel n σ I hI j e
  have hbind :
      FDist.tv (Pe.bind Kright) (Pe.bind Ktrue) ≤
        ∑ e, (Pe.p e : ℝ) * FDist.tv (Kright e) (Ktrue e) :=
    FDist.tv_bind_kernels_le_sum_tv Pe Kright Ktrue
  have htarget :
      FDist.tv
          (G.edgeRaoBobReferenceSameSampleOutput n σ I hI j)
          (G.conditionedTrueEdgeSameSampleOutput n σ I hI j) ≤
        ∑ e, (Pe.p e : ℝ) * FDist.tv (Kright e) (Ktrue e) := by
    rw [G.edgeRaoBobReferenceSameSampleOutput_eq_bind_map n σ I hI j]
    exact hbind
  exact le_trans htarget (by
    refine Finset.sum_le_sum ?_
    intro e _he
    by_cases hPe : Pe.p e = 0
    · simp [Pe, Kright, Ktrue, hPe]
    · have hker := G.conditionedTrueEdgeSameSampleKernel_eq_trueReferenceLaw_map_of_edge_pos
        n σ I hI j e hPe
      dsimp [Kright, Ktrue]
      rw [hker]
      have hmap :=
        FDist.tv_map_le
          (G.edgeRaoSampleGivenRightCoord n σ I hI j (G.right e))
          (G.edgeRaoTrueReferenceLaw n σ I hI j e)
          (G.edgeRaoSameSampleOutputMap n j e)
      rw [FDist.tv_comm
        (G.edgeRaoSampleGivenRightCoord n σ I hI j (G.right e))
        (G.edgeRaoTrueReferenceLaw n σ I hI j e)] at hmap
      exact mul_le_mul_of_nonneg_left
        hmap
        (NNReal.coe_nonneg _))

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The true hidden-edge completion kernel reconstructs the conditioned coordinate-view law. -/
theorem _root_.Games.EdgeProjectionGame.conditionedTrueEdgeSameSampleOutput_eq_views
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    G.conditionedTrueEdgeSameSampleOutput n σ I hI j =
      G.conditionedCoordinateViews n σ I hI j := by
  classical
  let F : E × (Fin n → E) → E × ((Fin n → X) × (Fin n → Y)) := fun z =>
    (z.1, ((G.parallelRepeat n).left z.2, (G.parallelRepeat n).right z.2))
  calc
    G.conditionedTrueEdgeSameSampleOutput n σ I hI j =
        ((G.conditionedCoordinateEdgeMarginal n σ I hI j).bind
          (fun e =>
            (G.conditionedRawEdgesGivenEdgeCoord n σ I hI j e).map
              fun es => (e, es))).map F := by
          unfold conditionedTrueEdgeSameSampleOutput conditionedTrueEdgeSameSampleKernel
          rw [FDist.map_bind]
          congr
          funext e
          rw [FDist.map_map]
    _ = (G.conditionedRawEdgesWithEdgeCoord n σ I hI j).map F := by
          rw [G.conditionedRawEdgesWithEdgeCoord_bind_kernel n σ I hI j]
    _ = G.conditionedCoordinateViews n σ I hI j := by
          unfold conditionedRawEdgesWithEdgeCoord conditionedCoordinateViews F
          rw [FDist.map_map]

/-- The endpoint-local TV term that correlated sampling must pay at coordinate `j`, averaged over
the conditioned hidden edge in that coordinate. -/
def _root_.Games.EdgeProjectionGame.edgeRaoReferenceTvError
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : ℝ :=
  ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ I hI j).p e : ℝ) *
    FDist.tv
      (G.edgeRaoReferenceDA n σ I hI j (G.left e)).val
      (G.edgeRaoReferenceDB n σ I hI j (G.right e)).val

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The endpoint-local TV term for the `(A, R_{-i})` reference laws: the TV distance between
Alice's and Bob's endpoint laws, averaged over the conditioned hidden edge in coordinate `j`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusReferenceTvError
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : ℝ :=
  ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ I hI j).p e : ℝ) *
    FDist.tv
      (G.edgeRaoARMinusReferenceDA n σ I hI j (G.left e)).val
      (G.edgeRaoARMinusReferenceDB n σ I hI j (G.right e)).val

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
theorem _root_.Games.EdgeProjectionGame.edgeRaoReferenceTvError_nonneg
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    0 ≤ G.edgeRaoReferenceTvError n σ I hI j := by
  unfold edgeRaoReferenceTvError
  exact Finset.sum_nonneg (by
    intro e _he
    exact mul_nonneg (NNReal.coe_nonneg _)
      (FDist.tv_nonneg
        (G.edgeRaoReferenceDA n σ I hI j (G.left e)).val
        (G.edgeRaoReferenceDB n σ I hI j (G.right e)).val))

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusReferenceTvError_nonneg
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    0 ≤ G.edgeRaoARMinusReferenceTvError n σ I hI j := by
  unfold edgeRaoARMinusReferenceTvError
  exact Finset.sum_nonneg (by
    intro e _he
    exact mul_nonneg (NNReal.coe_nonneg _)
      (FDist.tv_nonneg
        (G.edgeRaoARMinusReferenceDA n σ I hI j (G.left e)).val
        (G.edgeRaoARMinusReferenceDB n σ I hI j (G.right e)).val))

/-- Alice's local completion kernel after the value `ζ` of `(A, R_{-i})` has been
correlated-sampled: the conditional law, given `ζ`, of Alice's completed repeated question view
under Alice's endpoint auxiliary law. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusLeftViewKernel
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (x : X)
    (ζ : (Fin n → Option A) × EdgeRaoR G n) : FDist (Fin n → X) := by
  classical
  let sample := G.edgeRaoSampleGivenLeftCoord n σ I hI j x
  letI : Nonempty (Fin n → X) :=
    FDist.nonempty_of_fdist (sample.map fun ω => G.edgeRaoPhi n j x ω)
  exact
    (sample.map fun ω => (G.edgeRaoARMinusOfSample n ω, G.edgeRaoPhi n j x ω)).condFst ζ

/-- Bob's local completion kernel after the value `ζ` of `(A, R_{-i})` has been
correlated-sampled: the conditional law, given `ζ`, of Bob's completed repeated question view
under Bob's endpoint auxiliary law. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusRightViewKernel
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (y : Y)
    (ζ : (Fin n → Option A) × EdgeRaoR G n) : FDist (Fin n → Y) := by
  classical
  let sample := G.edgeRaoSampleGivenRightCoord n σ I hI j y
  letI : Nonempty (Fin n → Y) :=
    FDist.nonempty_of_fdist (sample.map fun ω => G.edgeRaoPsi n j y ω)
  exact
    (sample.map fun ω => (G.edgeRaoARMinusOfSample n ω, G.edgeRaoPsi n j y ω)).condFst ζ

/-- Alice-reference same-sample output for the `(A, R_{-i})` law followed by the local
completion kernels. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusAliceCompletionSameSampleOutput
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    FDist (E × ((Fin n → X) × (Fin n → Y))) :=
  (G.conditionedCoordinateEdgeMarginal n σ I hI j).bind
    (G.edgeSameSampleKernelWithKernels
      (G.edgeRaoARMinusReferenceDA n σ I hI j)
      (G.edgeRaoARMinusLeftViewKernel n σ I hI j)
      (G.edgeRaoARMinusRightViewKernel n σ I hI j))

/-- Bob-reference same-sample output for the `(A, R_{-i})` law followed by the local
completion kernels. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusBobCompletionSameSampleOutput
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    FDist (E × ((Fin n → X) × (Fin n → Y))) :=
  (G.conditionedCoordinateEdgeMarginal n σ I hI j).bind
    (G.edgeSameSampleKernelWithKernelsRight
      (G.edgeRaoARMinusReferenceDB n σ I hI j)
      (G.edgeRaoARMinusLeftViewKernel n σ I hI j)
      (G.edgeRaoARMinusRightViewKernel n σ I hI j))

/-- The true full-edge `(A, R_{-i})` law followed by the same local completion kernels
`edgeRaoARMinusLeftViewKernel` and `edgeRaoARMinusRightViewKernel`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusTrueCompletionSameSampleOutput
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    FDist (E × ((Fin n → X) × (Fin n → Y))) :=
  (G.conditionedCoordinateEdgeMarginal n σ I hI j).bind fun e =>
    (G.edgeRaoARMinusTrueReferenceLaw n σ I hI j e).bind fun ζ =>
      ((G.edgeRaoARMinusLeftViewKernel n σ I hI j (G.left e) ζ).prod
        (G.edgeRaoARMinusRightViewKernel n σ I hI j (G.right e) ζ)).map fun st =>
          (e, st)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Replacing Alice's endpoint `(A, R_{-i})` law by the true full-edge law before the local
completion kernels changes the output by at most the averaged TV distance between the two
`(A, R_{-i})` laws. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusAliceCompletion_trueCompletion_tv_le_arMinus
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    FDist.tv
        (G.edgeRaoARMinusAliceCompletionSameSampleOutput n σ I hI j)
        (G.edgeRaoARMinusTrueCompletionSameSampleOutput n σ I hI j)
      ≤
    ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ I hI j).p e : ℝ) *
      FDist.tv
        (G.edgeRaoARMinusReferenceDA n σ I hI j (G.left e)).val
        (G.edgeRaoARMinusTrueReferenceLaw n σ I hI j e) := by
  classical
  let Pe := G.conditionedCoordinateEdgeMarginal n σ I hI j
  let H : E → ((Fin n → Option A) × EdgeRaoR G n) →
      FDist (E × ((Fin n → X) × (Fin n → Y))) := fun e ζ =>
    ((G.edgeRaoARMinusLeftViewKernel n σ I hI j (G.left e) ζ).prod
      (G.edgeRaoARMinusRightViewKernel n σ I hI j (G.right e) ζ)).map fun st =>
        (e, st)
  let Kleft : E → FDist (E × ((Fin n → X) × (Fin n → Y))) := fun e =>
    (G.edgeRaoARMinusReferenceDA n σ I hI j (G.left e)).val.bind (H e)
  let Ktrue : E → FDist (E × ((Fin n → X) × (Fin n → Y))) := fun e =>
    (G.edgeRaoARMinusTrueReferenceLaw n σ I hI j e).bind (H e)
  have hbind :
      FDist.tv (Pe.bind Kleft) (Pe.bind Ktrue) ≤
        ∑ e, (Pe.p e : ℝ) * FDist.tv (Kleft e) (Ktrue e) :=
    FDist.tv_bind_kernels_le_sum_tv Pe Kleft Ktrue
  have hsum :
      (∑ e, (Pe.p e : ℝ) * FDist.tv (Kleft e) (Ktrue e)) ≤
      ∑ e, (Pe.p e : ℝ) *
        FDist.tv
          (G.edgeRaoARMinusReferenceDA n σ I hI j (G.left e)).val
          (G.edgeRaoARMinusTrueReferenceLaw n σ I hI j e) := by
    refine Finset.sum_le_sum ?_
    intro e _he
    exact mul_le_mul_of_nonneg_left
      (FDist.tv_bind_le
        (G.edgeRaoARMinusReferenceDA n σ I hI j (G.left e)).val
        (G.edgeRaoARMinusTrueReferenceLaw n σ I hI j e)
        (H e))
      (NNReal.coe_nonneg _)
  change FDist.tv (Pe.bind Kleft) (Pe.bind Ktrue) ≤
    ∑ e, (Pe.p e : ℝ) *
      FDist.tv
        (G.edgeRaoARMinusReferenceDA n σ I hI j (G.left e)).val
        (G.edgeRaoARMinusTrueReferenceLaw n σ I hI j e)
  exact le_trans hbind hsum

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Replacing Bob's endpoint `(A, R_{-i})` law by the true full-edge law before the local
completion kernels changes the output by at most the averaged TV distance between the two
`(A, R_{-i})` laws. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusBobCompletion_trueCompletion_tv_le_arMinus
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    FDist.tv
        (G.edgeRaoARMinusBobCompletionSameSampleOutput n σ I hI j)
        (G.edgeRaoARMinusTrueCompletionSameSampleOutput n σ I hI j)
      ≤
    ∑ e, ((G.conditionedCoordinateEdgeMarginal n σ I hI j).p e : ℝ) *
      FDist.tv
        (G.edgeRaoARMinusTrueReferenceLaw n σ I hI j e)
        (G.edgeRaoARMinusReferenceDB n σ I hI j (G.right e)).val := by
  classical
  let Pe := G.conditionedCoordinateEdgeMarginal n σ I hI j
  let H : E → ((Fin n → Option A) × EdgeRaoR G n) →
      FDist (E × ((Fin n → X) × (Fin n → Y))) := fun e ζ =>
    ((G.edgeRaoARMinusLeftViewKernel n σ I hI j (G.left e) ζ).prod
      (G.edgeRaoARMinusRightViewKernel n σ I hI j (G.right e) ζ)).map fun st =>
        (e, st)
  let Kright : E → FDist (E × ((Fin n → X) × (Fin n → Y))) := fun e =>
    (G.edgeRaoARMinusReferenceDB n σ I hI j (G.right e)).val.bind (H e)
  let Ktrue : E → FDist (E × ((Fin n → X) × (Fin n → Y))) := fun e =>
    (G.edgeRaoARMinusTrueReferenceLaw n σ I hI j e).bind (H e)
  have hbind :
      FDist.tv (Pe.bind Kright) (Pe.bind Ktrue) ≤
        ∑ e, (Pe.p e : ℝ) * FDist.tv (Kright e) (Ktrue e) :=
    FDist.tv_bind_kernels_le_sum_tv Pe Kright Ktrue
  have hsum :
      (∑ e, (Pe.p e : ℝ) * FDist.tv (Kright e) (Ktrue e)) ≤
      ∑ e, (Pe.p e : ℝ) *
        FDist.tv
          (G.edgeRaoARMinusTrueReferenceLaw n σ I hI j e)
          (G.edgeRaoARMinusReferenceDB n σ I hI j (G.right e)).val := by
    refine Finset.sum_le_sum ?_
    intro e _he
    have htv :=
      FDist.tv_bind_le
        (G.edgeRaoARMinusReferenceDB n σ I hI j (G.right e)).val
        (G.edgeRaoARMinusTrueReferenceLaw n σ I hI j e)
        (H e)
    rw [FDist.tv_comm
      (G.edgeRaoARMinusReferenceDB n σ I hI j (G.right e)).val
      (G.edgeRaoARMinusTrueReferenceLaw n σ I hI j e)] at htv
    exact mul_le_mul_of_nonneg_left htv (NNReal.coe_nonneg _)
  change FDist.tv (Pe.bind Kright) (Pe.bind Ktrue) ≤
    ∑ e, (Pe.p e : ℝ) *
      FDist.tv
        (G.edgeRaoARMinusTrueReferenceLaw n σ I hI j e)
        (G.edgeRaoARMinusReferenceDB n σ I hI j (G.right e)).val
  exact le_trans hbind hsum

/-- Alice-reference ideal error for the two-stage `(A, R_{-i})` scheme: the TV distance from
`edgeRaoARMinusAliceCompletionSameSampleOutput` to the conditioned coordinate views. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusIdealErrorLeft
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : ℝ :=
  FDist.tv
    (G.edgeRaoARMinusAliceCompletionSameSampleOutput n σ I hI j)
    (G.conditionedCoordinateViews n σ I hI j)

/-- Bob-reference ideal error for the two-stage `(A, R_{-i})` scheme: the TV distance from
`edgeRaoARMinusBobCompletionSameSampleOutput` to the conditioned coordinate views. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusIdealErrorRight
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : ℝ :=
  FDist.tv
    (G.edgeRaoARMinusBobCompletionSameSampleOutput n σ I hI j)
    (G.conditionedCoordinateViews n σ I hI j)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusIdealErrorLeft_nonneg
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    0 ≤ G.edgeRaoARMinusIdealErrorLeft n σ I hI j := by
  unfold edgeRaoARMinusIdealErrorLeft
  exact FDist.tv_nonneg _ _

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusIdealErrorRight_nonneg
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    0 ≤ G.edgeRaoARMinusIdealErrorRight n σ I hI j := by
  unfold edgeRaoARMinusIdealErrorRight
  exact FDist.tv_nonneg _ _

/-- Alice-reference ideal error for the Rao auxiliary sample laws: the TV distance from the
same-sample output with Alice's endpoint law to the conditioned coordinate views. -/
def _root_.Games.EdgeProjectionGame.edgeRaoIdealErrorLeft
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : ℝ :=
  FDist.tv
    ((G.conditionedCoordinateEdgeMarginal n σ I hI j).bind
      (G.edgeSameSampleKernel
        (G.edgeRaoReferenceDA n σ I hI j)
        (G.edgeRaoReferencePhi n j)
        (G.edgeRaoReferencePsi n j)))
    (G.conditionedCoordinateViews n σ I hI j)

/-- Bob-reference ideal error for the Rao auxiliary sample laws: the TV distance from the
same-sample output with Bob's endpoint law to the conditioned coordinate views. -/
def _root_.Games.EdgeProjectionGame.edgeRaoIdealErrorRight
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : ℝ :=
  FDist.tv
    ((G.conditionedCoordinateEdgeMarginal n σ I hI j).bind
      (G.edgeSameSampleKernelRight
        (G.edgeRaoReferenceDB n σ I hI j)
        (G.edgeRaoReferencePhi n j)
      (G.edgeRaoReferencePsi n j)))
    (G.conditionedCoordinateViews n σ I hI j)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Alice's Rao ideal error is the TV distance from the Alice endpoint same-sample output to the
exact true hidden-edge completion output. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoIdealErrorLeft_eq_trueSameSampleTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    G.edgeRaoIdealErrorLeft n σ I hI j =
      FDist.tv
        (G.edgeRaoAliceReferenceSameSampleOutput n σ I hI j)
        (G.conditionedTrueEdgeSameSampleOutput n σ I hI j) := by
  unfold edgeRaoIdealErrorLeft edgeRaoAliceReferenceSameSampleOutput
  rw [G.edgeRaoSameSampleOutput_reference_eq_left n σ I hI j
    (G.conditionedCoordinateEdgeMarginal n σ I hI j)]
  rw [G.conditionedTrueEdgeSameSampleOutput_eq_views n σ I hI j]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Bob's Rao ideal error is the TV distance from the Bob endpoint same-sample output to the exact
true hidden-edge completion output. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoIdealErrorRight_eq_trueSameSampleTv
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    G.edgeRaoIdealErrorRight n σ I hI j =
      FDist.tv
        (G.edgeRaoBobReferenceSameSampleOutput n σ I hI j)
        (G.conditionedTrueEdgeSameSampleOutput n σ I hI j) := by
  unfold edgeRaoIdealErrorRight edgeRaoBobReferenceSameSampleOutput
  rw [G.edgeRaoSameSampleOutput_reference_eq_right n σ I hI j
    (G.conditionedCoordinateEdgeMarginal n σ I hI j)]
  rw [G.conditionedTrueEdgeSameSampleOutput_eq_views n σ I hI j]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
theorem _root_.Games.EdgeProjectionGame.edgeRaoIdealErrorLeft_nonneg
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    0 ≤ G.edgeRaoIdealErrorLeft n σ I hI j := by
  unfold edgeRaoIdealErrorLeft
  exact FDist.tv_nonneg _ _

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
theorem _root_.Games.EdgeProjectionGame.edgeRaoIdealErrorRight_nonneg
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    0 ≤ G.edgeRaoIdealErrorRight n σ I hI j := by
  unfold edgeRaoIdealErrorRight
  exact FDist.tv_nonneg _ _

/-- The total Alice-reference error at coordinate `j`: the TV distance from the conditioned edge
marginal to `G.q`, plus twice `edgeRaoReferenceTvError`, plus the protocol error `β`, plus
`edgeRaoIdealErrorLeft`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoErrorLeft
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (β : ℝ) (j : Fin n) : ℝ :=
  FDist.tv (G.conditionedCoordinateEdgeMarginal n σ I hI j) G.q +
    2 * G.edgeRaoReferenceTvError n σ I hI j +
    β +
    G.edgeRaoIdealErrorLeft n σ I hI j

/-- The total Bob-reference error at coordinate `j`: the TV distance from the conditioned edge
marginal to `G.q`, plus twice `edgeRaoReferenceTvError`, plus the protocol error `β`, plus
`edgeRaoIdealErrorRight`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoErrorRight
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (β : ℝ) (j : Fin n) : ℝ :=
  FDist.tv (G.conditionedCoordinateEdgeMarginal n σ I hI j) G.q +
    2 * G.edgeRaoReferenceTvError n σ I hI j +
    β +
    G.edgeRaoIdealErrorRight n σ I hI j

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
theorem _root_.Games.EdgeProjectionGame.edgeRaoErrorLeft_nonneg
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    {β : ℝ} (hβ : 0 ≤ β) (j : Fin n) :
    0 ≤ G.edgeRaoErrorLeft n σ I hI β j := by
  unfold edgeRaoErrorLeft
  nlinarith [
    FDist.tv_nonneg (G.conditionedCoordinateEdgeMarginal n σ I hI j) G.q,
    G.edgeRaoReferenceTvError_nonneg n σ I hI j,
    G.edgeRaoIdealErrorLeft_nonneg n σ I hI j]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
theorem _root_.Games.EdgeProjectionGame.edgeRaoErrorRight_nonneg
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    {β : ℝ} (hβ : 0 ≤ β) (j : Fin n) :
    0 ≤ G.edgeRaoErrorRight n σ I hI β j := by
  unfold edgeRaoErrorRight
  nlinarith [
    FDist.tv_nonneg (G.conditionedCoordinateEdgeMarginal n σ I hI j) G.q,
    G.edgeRaoReferenceTvError_nonneg n σ I hI j,
    G.edgeRaoIdealErrorRight_nonneg n σ I hI j]

/-- The total Alice-reference error at coordinate `j` for the two-stage `(A, R_{-i})` scheme: the
TV distance from the conditioned edge marginal to `G.q`, plus twice
`edgeRaoARMinusReferenceTvError`, plus `β`, plus `edgeRaoARMinusIdealErrorLeft`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusErrorLeft
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (β : ℝ) (j : Fin n) : ℝ :=
  FDist.tv (G.conditionedCoordinateEdgeMarginal n σ I hI j) G.q +
    2 * G.edgeRaoARMinusReferenceTvError n σ I hI j +
    β +
    G.edgeRaoARMinusIdealErrorLeft n σ I hI j

/-- The total Bob-reference error at coordinate `j` for the two-stage `(A, R_{-i})` scheme: the
TV distance from the conditioned edge marginal to `G.q`, plus twice
`edgeRaoARMinusReferenceTvError`, plus `β`, plus `edgeRaoARMinusIdealErrorRight`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusErrorRight
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (β : ℝ) (j : Fin n) : ℝ :=
  FDist.tv (G.conditionedCoordinateEdgeMarginal n σ I hI j) G.q +
    2 * G.edgeRaoARMinusReferenceTvError n σ I hI j +
    β +
    G.edgeRaoARMinusIdealErrorRight n σ I hI j

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusErrorLeft_nonneg
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    {β : ℝ} (hβ : 0 ≤ β) (j : Fin n) :
    0 ≤ G.edgeRaoARMinusErrorLeft n σ I hI β j := by
  unfold edgeRaoARMinusErrorLeft
  nlinarith [
    FDist.tv_nonneg (G.conditionedCoordinateEdgeMarginal n σ I hI j) G.q,
    G.edgeRaoARMinusReferenceTvError_nonneg n σ I hI j,
    G.edgeRaoARMinusIdealErrorLeft_nonneg n σ I hI j]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusErrorRight_nonneg
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    {β : ℝ} (hβ : 0 ≤ β) (j : Fin n) :
    0 ≤ G.edgeRaoARMinusErrorRight n σ I hI β j := by
  unfold edgeRaoARMinusErrorRight
  nlinarith [
    FDist.tv_nonneg (G.conditionedCoordinateEdgeMarginal n σ I hI j) G.q,
    G.edgeRaoARMinusReferenceTvError_nonneg n σ I hI j,
    G.edgeRaoARMinusIdealErrorRight_nonneg n σ I hI j]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The correlated-sampling mismatch sum for the Rao auxiliary laws is exactly twice the
reference-TV error plus the protocol additive error. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoMismatchSum_eq
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (η : ℝ) :
    (∑ e, ((G.conditionedCoordinateEdgeMarginal n σ I hI j).p e : ℝ) *
      (2 *
          FDist.tv
            (G.edgeRaoReferenceDA n σ I hI j (G.left e)).val
            (G.edgeRaoReferenceDB n σ I hI j (G.right e)).val +
        η)) =
      2 * G.edgeRaoReferenceTvError n σ I hI j + η := by
  let Pe := G.conditionedCoordinateEdgeMarginal n σ I hI j
  let tvRef : E → ℝ := fun e =>
    FDist.tv
      (G.edgeRaoReferenceDA n σ I hI j (G.left e)).val
      (G.edgeRaoReferenceDB n σ I hI j (G.right e)).val
  have hmass : (∑ e, (Pe.p e : ℝ)) = 1 := by
    exact_mod_cast Pe.mass_one
  unfold edgeRaoReferenceTvError
  change (∑ e, (Pe.p e : ℝ) * (2 * tvRef e + η)) =
    2 * (∑ e, (Pe.p e : ℝ) * tvRef e) + η
  calc
    (∑ e, (Pe.p e : ℝ) * (2 * tvRef e + η))
        = ∑ e, (2 * ((Pe.p e : ℝ) * tvRef e) + η * (Pe.p e : ℝ)) := by
          refine Finset.sum_congr rfl ?_
          intro e _he
          ring
    _ = (∑ e, 2 * ((Pe.p e : ℝ) * tvRef e)) +
          ∑ e, η * (Pe.p e : ℝ) := by
          rw [Finset.sum_add_distrib]
    _ = 2 * (∑ e, (Pe.p e : ℝ) * tvRef e) + η * (∑ e, (Pe.p e : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
    _ = 2 * (∑ e, (Pe.p e : ℝ) * tvRef e) + η := by
          rw [hmass, mul_one]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- The correlated-sampling mismatch sum for the `(A, R_{-i})` laws is exactly twice the
`(A, R_{-i})` reference-TV error plus the protocol additive error. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusMismatchSum_eq
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (η : ℝ) :
    (∑ e, ((G.conditionedCoordinateEdgeMarginal n σ I hI j).p e : ℝ) *
      (2 *
          FDist.tv
            (G.edgeRaoARMinusReferenceDA n σ I hI j (G.left e)).val
            (G.edgeRaoARMinusReferenceDB n σ I hI j (G.right e)).val +
        η)) =
      2 * G.edgeRaoARMinusReferenceTvError n σ I hI j + η := by
  let Pe := G.conditionedCoordinateEdgeMarginal n σ I hI j
  let tvRef : E → ℝ := fun e =>
    FDist.tv
      (G.edgeRaoARMinusReferenceDA n σ I hI j (G.left e)).val
      (G.edgeRaoARMinusReferenceDB n σ I hI j (G.right e)).val
  have hmass : (∑ e, (Pe.p e : ℝ)) = 1 := by
    exact_mod_cast Pe.mass_one
  unfold edgeRaoARMinusReferenceTvError
  change (∑ e, (Pe.p e : ℝ) * (2 * tvRef e + η)) =
    2 * (∑ e, (Pe.p e : ℝ) * tvRef e) + η
  calc
    (∑ e, (Pe.p e : ℝ) * (2 * tvRef e + η))
        = ∑ e, (2 * ((Pe.p e : ℝ) * tvRef e) + η * (Pe.p e : ℝ)) := by
          refine Finset.sum_congr rfl ?_
          intro e _he
          ring
    _ = (∑ e, 2 * ((Pe.p e : ℝ) * tvRef e)) +
          ∑ e, η * (Pe.p e : ℝ) := by
          rw [Finset.sum_add_distrib]
    _ = 2 * (∑ e, (Pe.p e : ℝ) * tvRef e) + η * (∑ e, (Pe.p e : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
    _ = 2 * (∑ e, (Pe.p e : ℝ) * tvRef e) + η := by
          rw [hmass, mul_one]

/-- Alice-reference `EdgeCorrLocalEmbeddingData` built from a correlated-sampling protocol on the
Rao auxiliary sample laws, given bounds `δ` on the mismatch sum and `ideal` on the ideal error
with `δ + ideal ≤ ε`. -/
def _root_.Games.EdgeProjectionGame.edgeCorrLocalEmbeddingData_of_raoProtocol
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n)
    {η δ ideal ε : ℝ}
    (P :
      FDist.CorrProtocolApprox.{_, _} (EdgeRaoSample G n)
        (G.edgeRaoReferenceDistributions n σ I hI j) η)
    (hmismatch :
      (∑ e, ((G.conditionedCoordinateEdgeMarginal n σ I hI j).p e : ℝ) *
        (2 *
            FDist.tv
              (G.edgeRaoReferenceDA n σ I hI j (G.left e)).val
              (G.edgeRaoReferenceDB n σ I hI j (G.right e)).val +
          η)) ≤ δ)
    (hideal : G.edgeRaoIdealErrorLeft n σ I hI j ≤ ideal)
    (htotal : δ + ideal ≤ ε) :
    EdgeCorrLocalEmbeddingData G n
      (G.conditionedCoordinateEdgeMarginal n σ I hI j)
      (G.conditionedCoordinateViews n σ I hI j) ε where
  Ω := EdgeRaoSample G n
  Ds := G.edgeRaoReferenceDistributions n σ I hI j
  η := η
  P := P
  DA := G.edgeRaoReferenceDA n σ I hI j
  DB := G.edgeRaoReferenceDB n σ I hI j
  φ := G.edgeRaoReferencePhi n j
  ψ := G.edgeRaoReferencePsi n j
  delta := δ
  ideal := ideal
  mismatch_le := hmismatch
  ideal_le := by
    unfold edgeRaoIdealErrorLeft at hideal
    exact hideal
  total_le := htotal

/-- A correlated-sampling protocol with error `β` on Rao's auxiliary laws gives an Alice-reference
edge-view embedding of the conditioned views from the conditioned edge marginal, with error
`2 * edgeRaoReferenceTvError + β + edgeRaoIdealErrorLeft`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoSourceEmbeddingLeft_of_protocol
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n)
    {β : ℝ}
    (P :
      FDist.CorrProtocolApprox.{_, _} (EdgeRaoSample G n)
        (G.edgeRaoReferenceDistributions n σ I hI j) β) :
    EdgeViewSourceEmbedding G n
      (G.conditionedCoordinateEdgeMarginal n σ I hI j)
      (G.conditionedCoordinateViews n σ I hI j)
      (2 * G.edgeRaoReferenceTvError n σ I hI j + β +
        G.edgeRaoIdealErrorLeft n σ I hI j) := by
  exact
    (G.edgeCorrLocalEmbeddingData_of_raoProtocol n σ I hI j P
      (by
        rw [G.edgeRaoMismatchSum_eq n σ I hI j β])
      (le_refl _)
      (le_refl _)).toEmbedding

/-- A correlated-sampling protocol with error `β` on Rao's auxiliary laws gives an Alice-reference
edge-view embedding of the conditioned views from the base edge distribution `G.q`, with error
`edgeRaoErrorLeft`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoViewEmbeddingLeft_of_protocol
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n)
    {β : ℝ}
    (P :
      FDist.CorrProtocolApprox.{_, _} (EdgeRaoSample G n)
        (G.edgeRaoReferenceDistributions n σ I hI j) β) :
    EdgeViewEmbedding G n (G.conditionedCoordinateViews n σ I hI j)
      (G.edgeRaoErrorLeft n σ I hI β j) := by
  let hsrc := G.conditionedCoordinateViews_embedding_changeSource n σ I hI j
    (G.edgeRaoSourceEmbeddingLeft_of_protocol n σ I hI j P)
  exact hsrc.weaken (by
    unfold edgeRaoErrorLeft
    ring_nf
    exact le_rfl)

/-- Bob-reference version of `edgeCorrLocalEmbeddingData_of_raoProtocol`. -/
def _root_.Games.EdgeProjectionGame.edgeCorrLocalEmbeddingDataRight_of_raoProtocol
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n)
    {η δ ideal ε : ℝ}
    (P :
      FDist.CorrProtocolApprox.{_, _} (EdgeRaoSample G n)
        (G.edgeRaoReferenceDistributions n σ I hI j) η)
    (hmismatch :
      (∑ e, ((G.conditionedCoordinateEdgeMarginal n σ I hI j).p e : ℝ) *
        (2 *
            FDist.tv
              (G.edgeRaoReferenceDA n σ I hI j (G.left e)).val
              (G.edgeRaoReferenceDB n σ I hI j (G.right e)).val +
          η)) ≤ δ)
    (hideal : G.edgeRaoIdealErrorRight n σ I hI j ≤ ideal)
    (htotal : δ + ideal ≤ ε) :
    EdgeCorrLocalEmbeddingDataRight G n
      (G.conditionedCoordinateEdgeMarginal n σ I hI j)
      (G.conditionedCoordinateViews n σ I hI j) ε where
  Ω := EdgeRaoSample G n
  Ds := G.edgeRaoReferenceDistributions n σ I hI j
  η := η
  P := P
  DA := G.edgeRaoReferenceDA n σ I hI j
  DB := G.edgeRaoReferenceDB n σ I hI j
  φ := G.edgeRaoReferencePhi n j
  ψ := G.edgeRaoReferencePsi n j
  delta := δ
  ideal := ideal
  mismatch_le := hmismatch
  ideal_le := by
    unfold edgeRaoIdealErrorRight at hideal
    exact hideal
  total_le := htotal

/-- Bob-reference version of `edgeRaoSourceEmbeddingLeft_of_protocol`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoSourceEmbeddingRight_of_protocol
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n)
    {β : ℝ}
    (P :
      FDist.CorrProtocolApprox.{_, _} (EdgeRaoSample G n)
        (G.edgeRaoReferenceDistributions n σ I hI j) β) :
    EdgeViewSourceEmbedding G n
      (G.conditionedCoordinateEdgeMarginal n σ I hI j)
      (G.conditionedCoordinateViews n σ I hI j)
      (2 * G.edgeRaoReferenceTvError n σ I hI j + β +
        G.edgeRaoIdealErrorRight n σ I hI j) := by
  exact
    (G.edgeCorrLocalEmbeddingDataRight_of_raoProtocol n σ I hI j P
      (by
        rw [G.edgeRaoMismatchSum_eq n σ I hI j β])
      (le_refl _)
      (le_refl _)).toEmbedding

/-- Bob-reference version of `edgeRaoViewEmbeddingLeft_of_protocol`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoViewEmbeddingRight_of_protocol
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n)
    {β : ℝ}
    (P :
      FDist.CorrProtocolApprox.{_, _} (EdgeRaoSample G n)
        (G.edgeRaoReferenceDistributions n σ I hI j) β) :
    EdgeViewEmbedding G n (G.conditionedCoordinateViews n σ I hI j)
      (G.edgeRaoErrorRight n σ I hI β j) := by
  let hsrc := G.conditionedCoordinateViews_embedding_changeSource n σ I hI j
    (G.edgeRaoSourceEmbeddingRight_of_protocol n σ I hI j P)
  exact hsrc.weaken (by
    unfold edgeRaoErrorRight
    ring_nf
    exact le_rfl)

/-- A correlated-sampling protocol on the `(A, R_{-i})` laws, followed by the local completion
kernels, gives an Alice-reference edge-view embedding of the conditioned views from the
conditioned edge marginal. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusSourceEmbeddingLeft_of_protocol
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n)
    {β : ℝ}
    (P :
      FDist.CorrProtocolApprox.{_, _} ((Fin n → Option A) × EdgeRaoR G n)
        (G.edgeRaoARMinusReferenceDistributions n σ I hI j) β) :
    EdgeViewSourceEmbedding G n
      (G.conditionedCoordinateEdgeMarginal n σ I hI j)
      (G.conditionedCoordinateViews n σ I hI j)
      (2 * G.edgeRaoARMinusReferenceTvError n σ I hI j + β +
        G.edgeRaoARMinusIdealErrorLeft n σ I hI j) := by
  exact
    EdgeViewSourceEmbedding.ofCorrProtocolKernels_sameSample
      G n
      (G.conditionedCoordinateEdgeMarginal n σ I hI j)
      P
      (G.edgeRaoARMinusReferenceDA n σ I hI j)
      (G.edgeRaoARMinusReferenceDB n σ I hI j)
      (G.edgeRaoARMinusLeftViewKernel n σ I hI j)
      (G.edgeRaoARMinusRightViewKernel n σ I hI j)
      (G.conditionedCoordinateViews n σ I hI j)
      (by rw [G.edgeRaoARMinusMismatchSum_eq n σ I hI j β])
      (by
        unfold edgeRaoARMinusIdealErrorLeft edgeRaoARMinusAliceCompletionSameSampleOutput
        exact le_refl _)

/-- Alice-reference edge-view embedding of the conditioned views from the base edge distribution
`G.q`, obtained from the two-stage `(A, R_{-i})` scheme, with error `edgeRaoARMinusErrorLeft`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusViewEmbeddingLeft_of_protocol
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n)
    {β : ℝ}
    (P :
      FDist.CorrProtocolApprox.{_, _} ((Fin n → Option A) × EdgeRaoR G n)
        (G.edgeRaoARMinusReferenceDistributions n σ I hI j) β) :
    EdgeViewEmbedding G n (G.conditionedCoordinateViews n σ I hI j)
      (G.edgeRaoARMinusErrorLeft n σ I hI β j) := by
  let hsrc := G.conditionedCoordinateViews_embedding_changeSource n σ I hI j
    (G.edgeRaoARMinusSourceEmbeddingLeft_of_protocol n σ I hI j P)
  exact hsrc.weaken (by
    unfold edgeRaoARMinusErrorLeft
    ring_nf
    exact le_rfl)

/-- Bob-reference version of `edgeRaoARMinusSourceEmbeddingLeft_of_protocol`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusSourceEmbeddingRight_of_protocol
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n)
    {β : ℝ}
    (P :
      FDist.CorrProtocolApprox.{_, _} ((Fin n → Option A) × EdgeRaoR G n)
        (G.edgeRaoARMinusReferenceDistributions n σ I hI j) β) :
    EdgeViewSourceEmbedding G n
      (G.conditionedCoordinateEdgeMarginal n σ I hI j)
      (G.conditionedCoordinateViews n σ I hI j)
      (2 * G.edgeRaoARMinusReferenceTvError n σ I hI j + β +
        G.edgeRaoARMinusIdealErrorRight n σ I hI j) := by
  exact
    EdgeViewSourceEmbedding.ofCorrProtocolKernels_sameSampleRight
      G n
      (G.conditionedCoordinateEdgeMarginal n σ I hI j)
      P
      (G.edgeRaoARMinusReferenceDA n σ I hI j)
      (G.edgeRaoARMinusReferenceDB n σ I hI j)
      (G.edgeRaoARMinusLeftViewKernel n σ I hI j)
      (G.edgeRaoARMinusRightViewKernel n σ I hI j)
      (G.conditionedCoordinateViews n σ I hI j)
      (by rw [G.edgeRaoARMinusMismatchSum_eq n σ I hI j β])
      (by
        unfold edgeRaoARMinusIdealErrorRight edgeRaoARMinusBobCompletionSameSampleOutput
        exact le_refl _)

/-- Bob-reference edge-view embedding of the conditioned views from the base edge distribution
`G.q`, obtained from the two-stage `(A, R_{-i})` scheme, with error `edgeRaoARMinusErrorRight`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusViewEmbeddingRight_of_protocol
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n)
    {β : ℝ}
    (P :
      FDist.CorrProtocolApprox.{_, _} ((Fin n → Option A) × EdgeRaoR G n)
        (G.edgeRaoARMinusReferenceDistributions n σ I hI j) β) :
    EdgeViewEmbedding G n (G.conditionedCoordinateViews n σ I hI j)
      (G.edgeRaoARMinusErrorRight n σ I hI β j) := by
  let hsrc := G.conditionedCoordinateViews_embedding_changeSource n σ I hI j
    (G.edgeRaoARMinusSourceEmbeddingRight_of_protocol n σ I hI j P)
  exact hsrc.weaken (by
    unfold edgeRaoARMinusErrorRight
    ring_nf
    exact le_rfl)

end

end

end Games.Rao
