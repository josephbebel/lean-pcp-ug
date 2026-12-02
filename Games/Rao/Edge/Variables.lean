import Probability.FDist.Uniform
import Probability.FDist.Pi.Basic
import Games.Projection.Edge.RawRepetition

/-!
# Rao auxiliary variables for edge-sampled games

This file defines the auxiliary variables of Anup Rao, *Parallel Repetition in Projection Games
and a Concentration Bound*, for an edge-sampled projection game repeated `n` times, with a set
`S` of coordinates conditioned to be won and a target coordinate `i`. The public variable
`EdgeRaoR` (Rao's `R_{-i}`) records the hidden edges in the coordinates of `S` and, in every other
coordinate except `i`, one endpoint of the hidden edge, Alice's or Bob's according to an
independent fair coin. `EdgeRaoSample` adds Alice's answers on `S` (Rao's `A`) and the two repeated
question views. The file also proves that winning on `S` is equivalent to Alice's answers on `S`
being the projections of Bob's answers along the stored edges
(`rawWinsOn_iff_edgeRaoA_eq_projection`).
-/

namespace Games.Rao

noncomputable section

section
open Games.EdgeProjectionGame Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- Rao's public auxiliary information `R_{-i}` for a selected set and target coordinate: the
side mask `mask`, the hidden edge `edge j` for `j` in the selected set (`none` elsewhere), and the
revealed endpoint `side j` for the remaining coordinates other than the target (`none` on the
selected set and the target). -/
structure _root_.Games.EdgeProjectionGame.EdgeRaoR (G : EdgeProjectionGame X Y A B E) (n : ℕ) where
  mask : Fin n → Bool
  edge : Fin n → Option E
  side : Fin n → Option (X ⊕ Y)
deriving Fintype, DecidableEq

/-- Build the Rao public variable from a hidden edge vector and an independent side mask. -/
def _root_.Games.EdgeProjectionGame.edgeRaoR
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ) (S : Finset (Fin n)) (i : Fin n)
    (es : Fin n → E) (v : Fin n → Bool) :
    EdgeRaoR G n where
  mask := v
  edge := fun j => if j ∈ S then some (es j) else none
  side := fun j =>
    if j ∈ S then none
    else if j = i then none
    else if v j then some (Sum.inl (G.left (es j)))
    else some (Sum.inr (G.right (es j)))

/-- Alice's answer tuple on the coordinates already conditioned to be won. -/
def _root_.Games.EdgeProjectionGame.edgeRaoA
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (es : Fin n → E) : Fin n → Option A :=
  fun j =>
    if j ∈ S then
      some (σ.1 ((G.parallelRepeat n).left es) j)
    else
      none

/-- Bob's answer tuple on the coordinates already conditioned to be won. -/
def _root_.Games.EdgeProjectionGame.edgeRaoB
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (es : Fin n → E) : Fin n → Option B :=
  fun j =>
    if j ∈ S then
      some (σ.2 ((G.parallelRepeat n).right es) j)
    else
      none

/-- The coordinatewise projection of Bob's stored answers on the selected set, using the hidden
edges stored in `R`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoProjectionOnS
    (G : EdgeProjectionGame X Y A B E)
    (S : Finset (Fin n))
    (r : EdgeRaoR G n)
    (b : Fin n → Option B) : Fin n → Option A :=
  fun j =>
    if j ∈ S then
      match r.edge j, b j with
      | some e, some bj => some (G.proj e bj)
      | _, _ => none
    else
      none

/-- The finite fair coin distribution used for Rao's side-revealing mask. -/
def _root_.Games.EdgeProjectionGame.edgeRaoFairBool : FDist Bool :=
  FDist.uniform Bool

/-- The unconditioned random source for Rao's public variable: a hidden edge vector together with
an independent side-revealing mask. -/
def _root_.Games.EdgeProjectionGame.edgeRaoSource
    (G : EdgeProjectionGame X Y A B E) (n : ℕ) :
    FDist ((Fin n → E) × (Fin n → Bool)) :=
  (FDist.iid G.q n).prod (FDist.iid edgeRaoFairBool n)

/-- Pointwise mass formula for Rao's independent hidden-edge/mask source. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoSource_apply_pointwise
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (rv : (Fin n → E) × (Fin n → Bool)) :
    (G.edgeRaoSource n).p rv =
      (∏ i, G.q.p (rv.1 i)) * (∏ i, edgeRaoFairBool.p (rv.2 i)) := by
  classical
  unfold edgeRaoSource
  rw [FDist.prod_apply]
  rw [FDist.iid_apply_pointwise]
  rw [FDist.iid_apply_pointwise]

/-- Rao's independent edge/mask source is the coordinatewise product of one-coordinate
edge/mask pairs, repacked as a pair of vectors. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoSource_eq_pi_pair
    (G : EdgeProjectionGame X Y A B E) (n : ℕ) :
    G.edgeRaoSource n =
      (FDist.pi (fun _ : Fin n => G.q.prod edgeRaoFairBool)).map
        (fun z : Fin n → E × Bool => (fun i => (z i).1, fun i => (z i).2)) := by
  classical
  apply FDist.ext
  intro rv
  rw [G.edgeRaoSource_apply_pointwise]
  rw [FDist.map_apply]
  unfold FDist.probNNReal
  rw [Finset.sum_eq_single (fun i : Fin n => (rv.1 i, rv.2 i))]
  · rw [FDist.pi_apply]
    simp_rw [FDist.prod_apply]
    rw [Finset.prod_mul_distrib]
    simp
  · intro z _hz hz
    have hneq : (fun i => (z i).1, fun i => (z i).2) ≠ rv := by
      intro hp
      apply hz
      funext i
      exact Prod.ext (congrFun (Prod.ext_iff.mp hp).1 i) (congrFun (Prod.ext_iff.mp hp).2 i)
    simp [hneq]
  · intro hmem
    simp at hmem

/-- The hidden-edge type of an edge-sampled game is nonempty, since it carries the probability
distribution `G.q`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoEdgeNonempty
    (G : EdgeProjectionGame X Y A B E) : Nonempty E := by
  classical
  by_contra h
  have huniv : (Finset.univ : Finset E) = ∅ := by
    ext e
    simp [h ⟨e⟩]
  have hsum : (∑ e, G.q.p e) = 0 := by
    simp [huniv]
  rw [G.q.mass_one] at hsum
  norm_num at hsum

/-- A fixed hidden edge used to fill the target coordinate of the stored views in
`edgeRaoSample`. That coordinate is overwritten by `edgeRaoPhi`/`edgeRaoPsi`, so the stored views
carry no information about the sampled target edge. -/
def _root_.Games.EdgeProjectionGame.edgeRaoDefaultEdge
    (G : EdgeProjectionGame X Y A B E) : E :=
  Classical.choice (G.edgeRaoEdgeNonempty)

/-- The auxiliary sample used in Rao's correlated-sampling argument: the public variable `r`
(`R_{-i}`), Alice's answers `a` on the conditioned coordinates (Rao's `A`, `none` elsewhere), and
a pair of repeated question views. -/
structure _root_.Games.EdgeProjectionGame.EdgeRaoSample (G : EdgeProjectionGame X Y A B E) (n : ℕ) where
  r : EdgeRaoR G n
  a : Fin n → Option A
  views : (Fin n → X) × (Fin n → Y)
deriving Fintype, DecidableEq

/-- Build the Rao auxiliary sample from a hidden edge vector and side mask. -/
def _root_.Games.EdgeProjectionGame.edgeRaoSample
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (es : Fin n → E) (v : Fin n → Bool) :
    EdgeRaoSample G n where
  r := G.edgeRaoR n S i es v
  a := G.edgeRaoA n σ S es
  views :=
    (Function.update ((G.parallelRepeat n).left es) i (G.left G.edgeRaoDefaultEdge),
      Function.update ((G.parallelRepeat n).right es) i (G.right G.edgeRaoDefaultEdge))

/-- The unconditioned law of Rao auxiliary samples: the image of `edgeRaoSource` under
`edgeRaoSample`. The correlated-sampling step conditions and postprocesses this law. -/
def _root_.Games.EdgeProjectionGame.edgeRaoSampleLaw
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n) :
    FDist (EdgeRaoSample G n) :=
  (G.edgeRaoSource n).map fun rv => G.edgeRaoSample n σ S i rv.1 rv.2

/-- Alice's local postprocessor for a Rao auxiliary sample.  The base edge supplies the target
coordinate, so the stored view is overwritten at `i`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoPhi
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (i : Fin n) (x : X) (ω : EdgeRaoSample G n) : Fin n → X :=
  Function.update ω.views.1 i x

/-- Bob's local postprocessor for a Rao auxiliary sample.  The base edge supplies the target
coordinate, so the stored view is overwritten at `i`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoPsi
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (i : Fin n) (y : Y) (ω : EdgeRaoSample G n) : Fin n → Y :=
  Function.update ω.views.2 i y

@[simp]
theorem _root_.Games.EdgeProjectionGame.edgeRaoPhi_apply_self
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (i : Fin n) (x : X) (ω : EdgeRaoSample G n) :
    G.edgeRaoPhi n i x ω i = x := by
  simp [edgeRaoPhi]

@[simp]
theorem _root_.Games.EdgeProjectionGame.edgeRaoPsi_apply_self
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (i : Fin n) (y : Y) (ω : EdgeRaoSample G n) :
    G.edgeRaoPsi n i y ω i = y := by
  simp [edgeRaoPsi]

theorem _root_.Games.EdgeProjectionGame.edgeRaoPhi_apply_ne
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    {i j : Fin n} (hji : j ≠ i) (x : X) (ω : EdgeRaoSample G n) :
    G.edgeRaoPhi n i x ω j = ω.views.1 j := by
  simp [edgeRaoPhi, hji]

theorem _root_.Games.EdgeProjectionGame.edgeRaoPsi_apply_ne
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    {i j : Fin n} (hji : j ≠ i) (y : Y) (ω : EdgeRaoSample G n) :
    G.edgeRaoPsi n i y ω j = ω.views.2 j := by
  simp [edgeRaoPsi, hji]

/-- If the overwritten coordinate comes from the same hidden edge vector that produced the sample,
Alice's postprocessed view is exactly the repeated Alice view. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoPhi_sample_left
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (es : Fin n → E) (v : Fin n → Bool) :
    G.edgeRaoPhi n i (G.left (es i)) (G.edgeRaoSample n σ S i es v) =
      (G.parallelRepeat n).left es := by
  funext j
  by_cases hji : j = i
  · subst j
    rw [G.edgeRaoPhi_apply_self]
    rfl
  · rw [G.edgeRaoPhi_apply_ne n hji]
    simp only [edgeRaoSample]
    rw [Function.update_of_ne hji]

/-- If the overwritten coordinate comes from the same hidden edge vector that produced the sample,
Bob's postprocessed view is exactly the repeated Bob view. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoPsi_sample_right
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (es : Fin n → E) (v : Fin n → Bool) :
    G.edgeRaoPsi n i (G.right (es i)) (G.edgeRaoSample n σ S i es v) =
      (G.parallelRepeat n).right es := by
  funext j
  by_cases hji : j = i
  · subst j
    rw [G.edgeRaoPsi_apply_self]
    rfl
  · rw [G.edgeRaoPsi_apply_ne n hji]
    simp only [edgeRaoSample]
    rw [Function.update_of_ne hji]

/-- Winning on `S` forces Alice's selected answer tuple to be the projection of Bob's selected
answer tuple through the hidden edges stored in Rao's public variable. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsOn_implies_edgeRaoA_eq_projection
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (i : Fin n)
    (es : Fin n → E) (v : Fin n → Bool)
    (hW : G.rawWinsOn n σ S es) :
    G.edgeRaoA n σ S es =
      G.edgeRaoProjectionOnS S (G.edgeRaoR n S i es v) (G.edgeRaoB n σ S es) := by
  funext j
  by_cases hj : j ∈ S
  · have hcoord := hW j hj
    unfold rawCoordinateWins wins at hcoord
    simp [edgeRaoA, edgeRaoB, edgeRaoProjectionOnS, edgeRaoR, hj]
    simpa using hcoord
  · simp [edgeRaoA, edgeRaoProjectionOnS, hj]

/-- Winning on `S` is equivalent to Alice's selected answer tuple being the projection of Bob's
selected answer tuple through the hidden edges stored in Rao's public variable. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsOn_iff_edgeRaoA_eq_projection
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (i : Fin n)
    (es : Fin n → E) (v : Fin n → Bool) :
    G.rawWinsOn n σ S es ↔
      G.edgeRaoA n σ S es =
        G.edgeRaoProjectionOnS S (G.edgeRaoR n S i es v) (G.edgeRaoB n σ S es) := by
  constructor
  · exact G.rawWinsOn_implies_edgeRaoA_eq_projection n σ S i es v
  · intro h j hj
    have hj_eq := congrFun h j
    unfold rawCoordinateWins wins
    simp [edgeRaoA, edgeRaoB, edgeRaoProjectionOnS, edgeRaoR, hj] at hj_eq
    exact hj_eq

end

end

end Games.Rao
