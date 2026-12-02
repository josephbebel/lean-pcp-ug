import Expanders.ZigZag.Base.Graph

/-!
# Abstract RVW base-graph iteration (RVW §5.1)

This file builds the iteration of Reingold, Vadhan and Wigderson (RVW, "Entropy waves, the
zig-zag graph product, and new constant-degree expanders", §5.1) that turns any
small-eigenvalue seed graph into an `RVWBaseGraph`, independently of the affine-plane
construction.  The seed and its spectral bound are taken as hypotheses.

The RVW §5.1 iteration, in the form mirroring the family recursion `zigzag (sq ·) H`
(the `sq` of the first factor is what propagates connectivity and self-loops), is
`apIterate S 0 = S ⊗ S`,  `apIterate S (i+1) = zigzag (sq (apIterate S i)) S`.

Starting from a seed `S` that is a `(q⁴, q, μ)`-graph (i.e. a
`RotationGraph (Fin ((q*q)*(q*q))) q` with `lambda2 S ≤ μ`, connected and lazy, that is, with
a self-loop at every vertex), we take the second iterate, square it once more to obtain
self-loops, and transport it to `Fin (D⁴)`, producing an `RVWBaseGraph D` with `D := q⁴`
(`rvwBaseOfSeed`).

The seed's vertex type is `Fin ((q*q)*(q*q)) = Fin (degree of sq (apIterate S i))`, which is
why the zig-zag's second factor `S` lines up.  (This is the same reason the family's base
graph `H` lives on `Fin (D⁴)`.)

## Degrees and vertex counts (with `D := q⁴ = (q*q)*(q*q)`)

* `apIterate S 0 = S ⊗ S`                    : degree `q*q`, vertices `(q⁴)² = q⁸`.
* `apIterate S (i+1) = zigzag (sq ·) S`      : degree `(deg S)² = q*q`, vertices `× q⁴`.
* `apIterate S 2`                            : degree `q*q`, vertices `q⁸ · q⁴ · q⁴ = q¹⁶`.
* `baseGraphPre = sq (apIterate S 2)`        : degree `(q*q)² = q⁴ = D`, vertices `q¹⁶ = D⁴`.

So `baseGraphPre` has degree `D = q⁴` and `D⁴ = q¹⁶` vertices — the exact shape of
`RVWBaseGraph D` — once its nested-product vertex type is transported to `Fin (D⁴)` via
`reindex`.  Being a square it has the self-loops `RVWBaseGraph` requires.

## Eigenvalue bounds (seed `lambda2 S ≤ μ`, using `λ(sq G) ≤ λ(G)² ≤ λ(G)` for `λ ≤ 1`)

* `λ(apIterate S 0) = λ(S⊗S)  ≤ max μ μ = μ`                  (`lambda2_tensorGraph_le`);
* `λ(apIterate S (i+1))       ≤ λ(sq ·) + μ + μ² ≤ λ(·) + μ + μ²` (`zigzag_lambda2_bound`);
  giving the linear bound `λ(apIterate S i) ≤ (i+1)μ + iμ²`.
* `λ(apIterate S 2)           ≤ 3μ + 2μ²`;
* `λ(baseGraphPre) = λ(sq (apIterate S 2)) ≤ (3μ + 2μ²)²`        (`lambda2_sq_le`).

Threshold `μ ≤ 1/20`:  `3μ + 2μ² ≤ 3/20 + 2/400 = 31/200`, and `(31/200)² ≤ 1/5`.

## The vertex transport `reindex`

`reindex e G` transports a rotation graph along a vertex equivalence `e : V ≃ W`,
preserving degree, `lambda2`, `HasSelfLoops` and irreducibility.  The `lambda2`
invariance uses the conjugation `normalizedOp (reindex e G) = U ∘ M_G ∘ U⁻¹` with the
`PiLp`-reindexing isometry `U = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e`.
-/

open scoped BigOperators

namespace Expanders.ZigZag

open PCP.Dinur PCP.Dinur.ConstraintGraph

/-! ## Vertex transport of a rotation graph -/

section Reindex

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {D : ℕ}

/-- **Vertex transport of a rotation graph.**  Relabel the vertices of `G` along a
vertex equivalence `e : V ≃ W`: a dart `(w, i)` of `reindex e G` runs the `G`-dart
`(e.symm w, i)` and maps its head back through `e`.  The degree `D` is unchanged. -/
noncomputable def reindex (e : V ≃ W) (G : RotationGraph V D) : RotationGraph W D where
  rot := fun p =>
    let q := G.rot (e.symm p.1, p.2)
    (e q.1, q.2)
  rot_involutive := by
    intro p
    obtain ⟨w, i⟩ := p
    obtain ⟨u, j, hq⟩ : ∃ u j, G.rot (e.symm w, i) = (u, j) := ⟨_, _, rfl⟩
    have hinv : G.rot (u, j) = (e.symm w, i) := by
      have := G.rot_involutive (e.symm w, i); rwa [hq] at this
    show (e (G.rot (e.symm (e (G.rot (e.symm w, i)).1), (G.rot (e.symm w, i)).2)).1,
      (G.rot (e.symm (e (G.rot (e.symm w, i)).1), (G.rot (e.symm w, i)).2)).2) = (w, i)
    rw [hq]
    simp only [Equiv.symm_apply_apply, hinv]
    simp [Equiv.apply_symm_apply]

@[simp] lemma reindex_rot_fst (e : V ≃ W) (G : RotationGraph V D) (w : W) (i : Fin D) :
    ((reindex e G).rot (w, i)).1 = e (G.rot (e.symm w, i)).1 := rfl

/-- The `PiLp`-reindexing isometry `U : EuclideanSpace ℝ V ≃ₗᵢ[ℝ] EuclideanSpace ℝ W`
along `e : V ≃ W`.  Its action is precomposition with `e.symm`:
`(U g) w = g (e.symm w)`. -/
noncomputable def reindexIsom (e : V ≃ W) :
    EuclideanSpace ℝ V ≃ₗᵢ[ℝ] EuclideanSpace ℝ W :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e

omit [DecidableEq V] [DecidableEq W] in
lemma reindexIsom_apply (e : V ≃ W) (g : EuclideanSpace ℝ V) (w : W) :
    reindexIsom e g w = g (e.symm w) := by
  show (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e g) w = g (e.symm w)
  have h := LinearIsometryEquiv.piLpCongrLeft_apply (p := 2) (𝕜 := ℝ) (E := ℝ) e g
  have : ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e) g).ofLp w
      = (Equiv.piCongrLeft' (fun _ => ℝ) e g.ofLp) w := by rw [h]
  rw [show ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e) g) w
      = ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e) g).ofLp w from rfl, this]
  simp [Equiv.piCongrLeft']

omit [DecidableEq V] [DecidableEq W] in
/-- `U` maps the all-ones vector to the all-ones vector. -/
lemma reindexIsom_allOnes (e : V ≃ W) :
    reindexIsom e (allOnes V) = allOnes W := by
  ext w
  rw [reindexIsom_apply, allOnes_apply, allOnes_apply]

/-- **The conjugation identity**: `M_{reindex e G} ∘ U = U ∘ M_G`, i.e. the reindexed
operator is the conjugate of `M_G` by the reindexing isometry. -/
lemma normalizedOp_reindex_comp (e : V ≃ W) (G : RotationGraph V D) (g : EuclideanSpace ℝ V) :
    normalizedOp (reindex e G) (reindexIsom e g) = reindexIsom e (normalizedOp G g) := by
  ext w
  rw [normalizedOp_apply, reindexIsom_apply, normalizedOp_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [reindex_rot_fst, reindexIsom_apply, Equiv.symm_apply_apply]

/-- The Rayleigh quotient is preserved by `reindex`:
`rayleigh (reindex e G) (U g) = rayleigh G g`. -/
lemma rayleigh_reindex (e : V ≃ W) (G : RotationGraph V D) (g : EuclideanSpace ℝ V) :
    rayleigh (reindex e G) (reindexIsom e g) = rayleigh G g := by
  unfold rayleigh
  rw [normalizedOp_reindex_comp]
  rw [(reindexIsom e).inner_map_map]
  rw [(reindexIsom e).norm_map]

/-- The all-ones-orthogonal Rayleigh sets correspond under `U`, so `lambda2` is
invariant under vertex transport. -/
lemma lambda2_reindex (e : V ≃ W) (G : RotationGraph V D) :
    lambda2 (reindex e G) = lambda2 G := by
  have hset : {r : ℝ | ∃ x : EuclideanSpace ℝ W,
        x ≠ 0 ∧ (inner ℝ x (allOnes W) : ℝ) = 0 ∧ r = rayleigh (reindex e G) x}
      = {r : ℝ | ∃ g : EuclideanSpace ℝ V,
        g ≠ 0 ∧ (inner ℝ g (allOnes V) : ℝ) = 0 ∧ r = rayleigh G g} := by
    ext r
    constructor
    · rintro ⟨x, hx0, hxperp, rfl⟩
      refine ⟨(reindexIsom e).symm x, ?_, ?_, ?_⟩
      · intro h; apply hx0; rw [← (reindexIsom e).apply_symm_apply x, h, map_zero]
      · have hU : reindexIsom e ((reindexIsom e).symm x) = x :=
          (reindexIsom e).apply_symm_apply x
        rw [← (reindexIsom e).inner_map_map ((reindexIsom e).symm x) (allOnes V),
          hU, reindexIsom_allOnes]
        exact hxperp
      · rw [← rayleigh_reindex e G ((reindexIsom e).symm x),
          (reindexIsom e).apply_symm_apply]
    · rintro ⟨g, hg0, hgperp, rfl⟩
      refine ⟨reindexIsom e g, ?_, ?_, ?_⟩
      · intro h; apply hg0
        have := congrArg (reindexIsom e).symm h
        rwa [(reindexIsom e).symm_apply_apply, map_zero] at this
      · rw [show (allOnes W : EuclideanSpace ℝ W) = reindexIsom e (allOnes V) from
          (reindexIsom_allOnes e).symm, (reindexIsom e).inner_map_map]
        exact hgperp
      · rw [rayleigh_reindex]
  unfold lambda2
  rw [hset]

/-! ### Combinatorial invariants of `reindex` -/

/-- Dart-adjacency transports along `reindex`:
`DartAdj (reindex e G) (e a) (e b) ↔ DartAdj G a b`. -/
lemma dartAdj_reindex_iff (e : V ≃ W) (G : RotationGraph V D) (a b : V) :
    DartAdj (reindex e G) (e a) (e b) ↔ DartAdj G a b := by
  unfold DartAdj
  constructor
  · rintro ⟨k, hk⟩
    rw [reindex_rot_fst, Equiv.symm_apply_apply] at hk
    exact ⟨k, e.injective hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [reindex_rot_fst, Equiv.symm_apply_apply, hk]⟩

/-- `reindex` preserves the self-loop property. -/
lemma hasSelfLoops_reindex (e : V ≃ W) (G : RotationGraph V D)
    (h : HasSelfLoops G) : HasSelfLoops (reindex e G) := by
  intro w
  have hb := h (e.symm w)
  rw [← dartAdj_reindex_iff e G (e.symm w) (e.symm w)] at hb
  rwa [Equiv.apply_symm_apply] at hb

/-- Dart-reachability transports along `reindex`. -/
lemma dartReaches_reindex_of (e : V ≃ W) (G : RotationGraph V D) {a b : V}
    (h : DartReaches G a b) : DartReaches (reindex e G) (e a) (e b) := by
  induction h with
  | single hab => exact Relation.TransGen.single ((dartAdj_reindex_iff e G _ _).mpr hab)
  | tail _ hlast ih =>
    exact Relation.TransGen.tail ih ((dartAdj_reindex_iff e G _ _).mpr hlast)

/-- `reindex` preserves irreducibility (strong dart-connectivity). -/
lemma isIrreducible_reindex (e : V ≃ W) (G : RotationGraph V D)
    (h : (toConstraintGraph G).adjCountMatrix.IsIrreducible) :
    (toConstraintGraph (reindex e G)).adjCountMatrix.IsIrreducible := by
  rw [isIrreducible_iff_dartReaches] at h ⊢
  intro w₁ w₂
  have := dartReaches_reindex_of e G (h (e.symm w₁) (e.symm w₂))
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this

end Reindex

/-! ## Self-loops and connectivity for tensor and zig-zag products -/

section TensorSelfLoops

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- **Tensor self-loops.**  If both factors have self-loops, so does `G ⊗ H`: loop in
each coordinate independently. -/
lemma hasSelfLoops_tensorGraph {Dg Dh : ℕ}
    (G : RotationGraph V Dg) (H : RotationGraph W Dh)
    (hG : HasSelfLoops G) (hH : HasSelfLoops H) :
    HasSelfLoops (tensorGraph G H) := by
  rintro ⟨v, w⟩
  obtain ⟨i, hi⟩ := hG v
  obtain ⟨j, hj⟩ := hH w
  refine ⟨finProdFinEquiv (i, j), ?_⟩
  rw [tensorGraph_rot_fst]
  simp only [Equiv.symm_apply_apply]
  rw [Prod.ext_iff]
  exact ⟨hi, hj⟩

end TensorSelfLoops

section TensorConnectivity

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- **Tensor cross step (first coordinate).**  A `G`-dart `v → v'` plus an `H`-self-loop
at `w` gives a tensor dart `(v, w) → (v', w)`. -/
lemma dartAdj_tensorGraph_left {Dg Dh : ℕ}
    (G : RotationGraph V Dg) (H : RotationGraph W Dh) (hH : HasSelfLoops H)
    {v v' : V} (w : W) (h : DartAdj G v v') :
    DartAdj (tensorGraph G H) (v, w) (v', w) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := hH w
  refine ⟨finProdFinEquiv (i, j), ?_⟩
  rw [tensorGraph_rot_fst]
  simp only [Equiv.symm_apply_apply]
  rw [Prod.ext_iff]
  exact ⟨hi, hj⟩

/-- **Tensor cross step (second coordinate).**  A `G`-self-loop at `v` plus an `H`-dart
`w → w'` gives a tensor dart `(v, w) → (v, w')`. -/
lemma dartAdj_tensorGraph_right {Dg Dh : ℕ}
    (G : RotationGraph V Dg) (H : RotationGraph W Dh) (hG : HasSelfLoops G)
    (v : V) {w w' : W} (h : DartAdj H w w') :
    DartAdj (tensorGraph G H) (v, w) (v, w') := by
  obtain ⟨i, hi⟩ := hG v
  obtain ⟨j, hj⟩ := h
  refine ⟨finProdFinEquiv (i, j), ?_⟩
  rw [tensorGraph_rot_fst]
  simp only [Equiv.symm_apply_apply]
  rw [Prod.ext_iff]
  exact ⟨hi, hj⟩

/-- First-coordinate reachability in the tensor product (using `H`-self-loops). -/
lemma dartReaches_tensorGraph_left {Dg Dh : ℕ}
    (G : RotationGraph V Dg) (H : RotationGraph W Dh) (hH : HasSelfLoops H)
    {v v' : V} (w : W) (h : DartReaches G v v') :
    DartReaches (tensorGraph G H) (v, w) (v', w) := by
  induction h with
  | single hvv' =>
    exact Relation.TransGen.single (dartAdj_tensorGraph_left G H hH w hvv')
  | tail _ hlast ih =>
    exact Relation.TransGen.tail ih (dartAdj_tensorGraph_left G H hH w hlast)

/-- Second-coordinate reachability in the tensor product (using `G`-self-loops). -/
lemma dartReaches_tensorGraph_right {Dg Dh : ℕ}
    (G : RotationGraph V Dg) (H : RotationGraph W Dh) (hG : HasSelfLoops G)
    (v : V) {w w' : W} (h : DartReaches H w w') :
    DartReaches (tensorGraph G H) (v, w) (v, w') := by
  induction h with
  | single hww' =>
    exact Relation.TransGen.single (dartAdj_tensorGraph_right G H hG v hww')
  | tail _ hlast ih =>
    exact Relation.TransGen.tail ih (dartAdj_tensorGraph_right G H hG v hlast)

/-- **Tensor connectivity.**  If both factors are connected and have self-loops,
then `G ⊗ H` is connected: move the first coordinate (holding `w` fixed via `H`-loops),
then the second coordinate (holding `v'` fixed via `G`-loops). -/
lemma dartReaches_tensorGraph_of_forall {Dg Dh : ℕ}
    (G : RotationGraph V Dg) (H : RotationGraph W Dh)
    (hG : HasSelfLoops G) (hH : HasSelfLoops H)
    (h₁ : ∀ a b : V, DartReaches G a b) (h₂ : ∀ a b : W, DartReaches H a b)
    (a b : V × W) : DartReaches (tensorGraph G H) a b := by
  obtain ⟨v, w⟩ := a
  obtain ⟨v', w'⟩ := b
  have step1 : DartReaches (tensorGraph G H) (v, w) (v', w) :=
    dartReaches_tensorGraph_left G H hH w (h₁ v v')
  have step2 : DartReaches (tensorGraph G H) (v', w) (v', w') :=
    dartReaches_tensorGraph_right G H hG v' (h₂ w w')
  exact Relation.TransGen.trans step1 step2

/-- **Tensor irreducibility** from connected factors with self-loops. -/
lemma isIrreducible_tensorGraph {Dg Dh : ℕ}
    (G : RotationGraph V Dg) (H : RotationGraph W Dh)
    (hG : HasSelfLoops G) (hH : HasSelfLoops H)
    (h₁ : (toConstraintGraph G).adjCountMatrix.IsIrreducible)
    (h₂ : (toConstraintGraph H).adjCountMatrix.IsIrreducible) :
    (toConstraintGraph (tensorGraph G H)).adjCountMatrix.IsIrreducible := by
  rw [isIrreducible_iff_dartReaches] at h₁ h₂ ⊢
  exact dartReaches_tensorGraph_of_forall G H hG hH h₁ h₂

end TensorConnectivity

/-! ## The abstract RVW iterate (RVW §5.1)

The seed `S : RotationGraph (Fin ((q*q)*(q*q))) q` is a `(q⁴, q, μ)`-graph (so its vertex
type `Fin ((q*q)*(q*q))` matches `Fin (degree of sq (·))` along the recursion).  Following
RVW §5.1 (and mirroring the family recursion `zigzag (sq ·) H`), the iterate is

* `apIterate S 0      = S ⊗ S`;
* `apIterate S (i+1)  = zigzag (sq (apIterate S i)) S`.

Every iterate is `(q*q)`-regular: `S ⊗ S` has degree `q*q`, and each
`zigzag (sq (apIterate S i)) S` has degree `(deg S)² = q*q`.  The squared first factor
`sq (apIterate S i)` has degree `(q*q)*(q*q)`, matching the seed's vertex type
`Fin ((q*q)*(q*q))`, so the zig-zag types line up; being a square it has self-loops, which is
the hypothesis `sqConnPreserved_zigzag` needs to propagate connectivity. -/

section Iterate

variable {q : ℕ}

/-- The vertex type of the `i`-th abstract RVW iterate `apIterate S i`. -/
abbrev apVtype (q : ℕ) : ℕ → Type
  | 0 => Fin ((q * q) * (q * q)) × Fin ((q * q) * (q * q))
  | (i + 1) => apVtype q i × Fin ((q * q) * (q * q))

instance apVtype_fintype (q : ℕ) : ∀ i, Fintype (apVtype q i)
  | 0 => by dsimp [apVtype]; infer_instance
  | (i + 1) => by dsimp [apVtype]; have := apVtype_fintype q i; infer_instance

instance apVtype_decEq (q : ℕ) : ∀ i, DecidableEq (apVtype q i)
  | 0 => by dsimp [apVtype]; infer_instance
  | (i + 1) => by dsimp [apVtype]; have := apVtype_decEq q i; infer_instance

/-- **The abstract RVW iterate** built from the seed `S` (degree `q`, on
`Fin ((q*q)*(q*q))`).  `apIterate S 0 = S ⊗ S` and
`apIterate S (i+1) = zigzag (sq (apIterate S i)) S`.  Each iterate is `(q*q)`-regular. -/
noncomputable def apIterate (S : RotationGraph (Fin ((q * q) * (q * q))) q) :
    ∀ i, RotationGraph (apVtype q i) (q * q)
  | 0 => tensorGraph S S
  | (i + 1) => zigzag (sq (apIterate S i)) S

@[simp] lemma apIterate_zero (S : RotationGraph (Fin ((q * q) * (q * q))) q) :
    apIterate S 0 = tensorGraph S S := rfl

@[simp] lemma apIterate_succ (S : RotationGraph (Fin ((q * q) * (q * q))) q) (i : ℕ) :
    apIterate S (i + 1) = zigzag (sq (apIterate S i)) S := rfl

/-- The number of vertices of `apIterate S i` is `((q*q)*(q*q))^{i+2}`. -/
lemma card_apVtype (q : ℕ) : ∀ i, Fintype.card (apVtype q i) = ((q * q) * (q * q)) ^ (i + 2)
  | 0 => by
    show Fintype.card (Fin ((q * q) * (q * q)) × Fin ((q * q) * (q * q)))
      = ((q * q) * (q * q)) ^ (0 + 2)
    rw [Fintype.card_prod, Fintype.card_fin]
    ring
  | (i + 1) => by
    show Fintype.card (apVtype q i × Fin ((q * q) * (q * q)))
      = ((q * q) * (q * q)) ^ (i + 1 + 2)
    rw [Fintype.card_prod, Fintype.card_fin, card_apVtype q i]
    ring

/-! ### Eigenvalue bound for the iterate -/

/-- **Spectral bound of the iterate.**  With seed bound `lambda2 S ≤ μ`, `0 < q` and
`0 ≤ μ ≤ 1`, `lambda2 (apIterate S i) ≤ (i+1)·μ + i·μ²`.  (Squaring only decreases the
bound, `λ(sq G) ≤ λ(G)²`; the proof uses only the weaker `λ(sq G) ≤ λ(G)`, which gives a bound
linear in `i`.) -/
lemma lambda2_apIterate_le (hq : 0 < q) (S : RotationGraph (Fin ((q * q) * (q * q))) q)
    {μ : ℝ} (hμ : lambda2 S ≤ μ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    ∀ i, lambda2 (apIterate S i) ≤ (i + 1 : ℝ) * μ + (i : ℝ) * μ ^ 2
  | 0 => by
    have : Nonempty (Fin ((q * q) * (q * q))) :=
      ⟨⟨0, Nat.mul_pos (Nat.mul_pos hq hq) (Nat.mul_pos hq hq)⟩⟩
    have hbase : lambda2 (tensorGraph S S) ≤ max (lambda2 S) (lambda2 S) :=
      lambda2_tensorGraph_le hq hq S S
    rw [max_self] at hbase
    have : lambda2 (apIterate S 0) ≤ μ := le_trans hbase hμ
    simpa using this
  | (i + 1) => by
    have hqq : 0 < q * q := Nat.mul_pos hq hq
    have hqqqq : 0 < (q * q) * (q * q) := Nat.mul_pos hqq hqq
    have ih := lambda2_apIterate_le hq S hμ hμ0 hμ1 i
    -- λ(sq (apIterate S i)) ≤ λ(apIterate S i)² ≤ λ(apIterate S i) (since λ ≤ 1).
    have hsq : lambda2 (sq (apIterate S i)) ≤ lambda2 (apIterate S i) ^ 2 :=
      lambda2_sq_le hqq (apIterate S i)
    have hsqle : lambda2 (sq (apIterate S i)) ≤ (i + 1 : ℝ) * μ + (i : ℝ) * μ ^ 2 := by
      have hnn : 0 ≤ lambda2 (apIterate S i) := lambda2_nonneg _
      have hle1 : lambda2 (apIterate S i) ≤ 1 := lambda2_le_one hqq (apIterate S i)
      have h1 : lambda2 (apIterate S i) ≤ (i + 1 : ℝ) * μ + (i : ℝ) * μ ^ 2 := ih
      -- λ(sq) ≤ λ² ≤ λ ≤ bound  (using 0 ≤ λ ≤ 1).
      nlinarith [hsq, hnn, hle1, h1]
    -- λ(zigzag (sq (apIterate S i)) S) ≤ λ(sq (apIterate S i)) + μ + μ².
    have hzz : lambda2 (apIterate S (i + 1))
        ≤ ((i + 1 : ℝ) * μ + (i : ℝ) * μ ^ 2) + μ + μ ^ 2 := by
      rw [apIterate_succ]
      exact zigzag_lambda2_bound hqqqq hq (sq (apIterate S i)) S hsqle hμ
    have hpush : ((i + 1 : ℝ) * μ + (i : ℝ) * μ ^ 2) + μ + μ ^ 2
        = ((i + 1 : ℕ) + 1 : ℝ) * μ + ((i + 1 : ℕ) : ℝ) * μ ^ 2 := by push_cast; ring
    rw [hpush] at hzz
    exact hzz

/-! ### Connectivity of the iterate -/

/-- **Joint connectivity + parity invariant for the iterate** (mirroring
`isIrreducible_and_sqConnPreserved_Gfam`).  If the seed `S` is connected and has self-loops,
then every iterate `apIterate S i` is connected **and** satisfies `SqConnPreserved`.

* `apIterate S 0 = S ⊗ S` is connected (`isIrreducible_tensorGraph`) and has self-loops
  (`hasSelfLoops_tensorGraph`), hence `SqConnPreserved` (`sqConnPreserved_of_hasSelfLoops`).
* `apIterate S (i+1) = zigzag (sq (apIterate S i)) S`: the first factor `sq (apIterate S i)`
  is connected (`isIrreducible_sq_of_isIrreducible`, using `SqConnPreserved` of the previous
  iterate) and has self-loops (`hasSelfLoops_sq`); so the zig-zag is connected
  (`isIrreducible_zigzag_of_isIrreducible`) and `SqConnPreserved` (`sqConnPreserved_zigzag`,
  the self-loops of its first factor supplying the odd loops). -/
lemma isIrreducible_and_sqConnPreserved_apIterate (hq : 0 < q)
    (S : RotationGraph (Fin ((q * q) * (q * q))) q)
    (hSself : HasSelfLoops S)
    (hSirr : (toConstraintGraph S).adjCountMatrix.IsIrreducible) :
    ∀ i, (toConstraintGraph (apIterate S i)).adjCountMatrix.IsIrreducible ∧
      SqConnPreserved (apIterate S i)
  | 0 => by
    rw [apIterate_zero]
    have hself : HasSelfLoops (tensorGraph S S) := hasSelfLoops_tensorGraph S S hSself hSself
    exact ⟨isIrreducible_tensorGraph S S hSself hSself hSirr hSirr,
      sqConnPreserved_of_hasSelfLoops (tensorGraph S S) hself⟩
  | (i + 1) => by
    have hqq : 0 < q * q := Nat.mul_pos hq hq
    have hqqqq : 0 < (q * q) * (q * q) := Nat.mul_pos hqq hqq
    obtain ⟨hirr_i, hsqcp_i⟩ := isIrreducible_and_sqConnPreserved_apIterate hq S hSself hSirr i
    -- `sq (apIterate S i)` is connected (by `SqConnPreserved` of `apIterate S i`) and has
    -- self-loops.
    have hsq_irr : (toConstraintGraph (sq (apIterate S i))).adjCountMatrix.IsIrreducible :=
      isIrreducible_sq_of_isIrreducible (apIterate S i) hsqcp_i hirr_i
    have hsq_self : HasSelfLoops (sq (apIterate S i)) := hasSelfLoops_sq hqq (apIterate S i)
    rw [apIterate_succ]
    refine ⟨?_, ?_⟩
    · exact isIrreducible_zigzag_of_isIrreducible hq (sq (apIterate S i)) S hSself hsq_irr hSirr
    · exact sqConnPreserved_zigzag hq (sq (apIterate S i)) S hsq_self hSself hSirr

/-- **Irreducibility of the iterate** (the first half of the joint invariant). -/
lemma isIrreducible_apIterate (hq : 0 < q) (S : RotationGraph (Fin ((q * q) * (q * q))) q)
    (hSself : HasSelfLoops S)
    (hSirr : (toConstraintGraph S).adjCountMatrix.IsIrreducible) (i : ℕ) :
    (toConstraintGraph (apIterate S i)).adjCountMatrix.IsIrreducible :=
  (isIrreducible_and_sqConnPreserved_apIterate hq S hSself hSirr i).1

/-- **`SqConnPreserved` of the iterate** (the second half of the joint invariant). -/
lemma sqConnPreserved_apIterate (hq : 0 < q) (S : RotationGraph (Fin ((q * q) * (q * q))) q)
    (hSself : HasSelfLoops S)
    (hSirr : (toConstraintGraph S).adjCountMatrix.IsIrreducible) (i : ℕ) :
    SqConnPreserved (apIterate S i) :=
  (isIrreducible_and_sqConnPreserved_apIterate hq S hSself hSirr i).2

end Iterate

/-! ## The abstract base-graph construction

Take `D := (q*q)*(q*q) = q⁴`.  The square `sq (apIterate S 2)` has

* degree `(q*q)*(q*q) = D` (squaring the `(q*q)`-regular iterate);
* `Fintype.card (apVtype q 2) = ((q*q)*(q*q))^4 = D⁴` vertices;
* `lambda2 ≤ (lambda2 (apIterate S 2))² ≤ 1/5` (with `μ ≤ 1/20`);
* self-loops at every vertex (squaring always produces them);
* irreducibility (squaring the connected iterate, using its `SqConnPreserved` property).

Transported onto `Fin (D⁴)` via `reindex`, this is exactly an `RVWBaseGraph D`. -/

section BaseConstruction

variable {q : ℕ}

/-- The degree `D := (q*q)*(q*q) = q⁴` of the base graph. -/
abbrev Dval (q : ℕ) : ℕ := (q * q) * (q * q)

/-- The pre-transport base graph `sq (apIterate S 2)`: `(q⁴)`-regular on `apVtype q 2`,
which has `(q⁴)⁴` vertices. -/
noncomputable def baseGraphPre (S : RotationGraph (Fin ((q * q) * (q * q))) q) :
    RotationGraph (apVtype q 2) (Dval q) :=
  sq (apIterate S 2)

/-- The pre-transport base graph has `Dval q ^ 4 = ((q*q)*(q*q))^4` vertices. -/
lemma card_baseGraphPre_vtype (q : ℕ) :
    Fintype.card (apVtype q 2) = (Dval q) ^ 4 :=
  (card_apVtype q 2).trans (by show ((q * q) * (q * q)) ^ (2 + 2) = ((q * q) * (q * q)) ^ 4; norm_num)

/-- The vertex equivalence transporting `apVtype q 2` onto
`Fin ((Dval q * Dval q) * (Dval q * Dval q))` (`= Fin ((Dval q)⁴)`), the vertex type
demanded by `RVWBaseGraph (Dval q)`. -/
noncomputable def baseVtypeEquiv (q : ℕ) :
    apVtype q 2 ≃ Fin ((Dval q * Dval q) * (Dval q * Dval q)) :=
  (Fintype.equivFin (apVtype q 2)).trans
    (finCongr (by
      rw [card_baseGraphPre_vtype]; ring))

/-- **The transported base graph** `RotationGraph (Fin ((D*D)*(D*D))) D` with `D = q⁴`. -/
noncomputable def baseGraph (S : RotationGraph (Fin ((q * q) * (q * q))) q) :
    RotationGraph (Fin ((Dval q * Dval q) * (Dval q * Dval q))) (Dval q) :=
  reindex (baseVtypeEquiv q) (baseGraphPre S)

/-! ### Spectral bound, self-loops and connectivity of `baseGraphPre` -/

/-- The numerical step: if `0 ≤ a ≤ 3μ + 2μ²` and `0 ≤ μ ≤ 1/20`, then `a² ≤ 1/5`. -/
lemma sq_iterate_bound_le {a μ : ℝ} (ha : a ≤ 3 * μ + 2 * μ ^ 2) (ha0 : 0 ≤ a)
    (hμ0 : 0 ≤ μ) (hμ20 : μ ≤ 1 / 20) : a ^ 2 ≤ 1 / 5 := by
  -- `3μ + 2μ² ≤ 3/20 + 2/400 = 31/200`, and `(31/200)² = 961/40000 ≤ 1/5 = 8000/40000`.
  have hμsq : μ ^ 2 ≤ 1 / 400 := by nlinarith [hμ0, hμ20]
  have hlin : a ≤ 31 / 200 := by nlinarith [ha, hμ20, hμsq]
  nlinarith [hlin, ha0]

/-- **Spectral bound of the squared iterate.**  `lambda2 (sq (apIterate S 2)) ≤ 1/5`
when `0 < q` and the seed satisfies `lambda2 S ≤ μ` with `0 ≤ μ ≤ 1/20`. -/
lemma lambda2_baseGraphPre_le (hq : 0 < q) (S : RotationGraph (Fin ((q * q) * (q * q))) q)
    {μ : ℝ} (hμ : lambda2 S ≤ μ) (hμ0 : 0 ≤ μ) (hμ20 : μ ≤ 1 / 20) :
    lambda2 (baseGraphPre S) ≤ 1 / 5 := by
  have hqq : 0 < q * q := Nat.mul_pos hq hq
  have hμ1 : μ ≤ 1 := le_trans hμ20 (by norm_num)
  -- λ(apIterate S 2) ≤ 3μ + 2μ².
  have hit : lambda2 (apIterate S 2) ≤ 3 * μ + 2 * μ ^ 2 := by
    have h := lambda2_apIterate_le hq S hμ hμ0 hμ1 2
    have : ((2 : ℕ) + 1 : ℝ) * μ + ((2 : ℕ) : ℝ) * μ ^ 2 = 3 * μ + 2 * μ ^ 2 := by
      push_cast; ring
    rw [this] at h; exact h
  have hsq : lambda2 (baseGraphPre S) ≤ (lambda2 (apIterate S 2)) ^ 2 :=
    lambda2_sq_le hqq (apIterate S 2)
  have hnn : 0 ≤ lambda2 (apIterate S 2) := lambda2_nonneg _
  exact le_trans hsq (sq_iterate_bound_le hit hnn hμ0 hμ20)

/-- `baseGraphPre S` has self-loops (it is a square). -/
lemma hasSelfLoops_baseGraphPre (hq : 0 < q) (S : RotationGraph (Fin ((q * q) * (q * q))) q) :
    HasSelfLoops (baseGraphPre S) :=
  hasSelfLoops_sq (Nat.mul_pos hq hq) (apIterate S 2)

/-- `baseGraphPre S` is irreducible: it is the square of the connected iterate
`apIterate S 2`, which satisfies `SqConnPreserved` (`sqConnPreserved_apIterate`). -/
lemma isIrreducible_baseGraphPre (hq : 0 < q) (S : RotationGraph (Fin ((q * q) * (q * q))) q)
    (hSself : HasSelfLoops S)
    (hSirr : (toConstraintGraph S).adjCountMatrix.IsIrreducible) :
    (toConstraintGraph (baseGraphPre S)).adjCountMatrix.IsIrreducible :=
  isIrreducible_sq_of_isIrreducible (apIterate S 2)
    (sqConnPreserved_apIterate hq S hSself hSirr 2)
    (isIrreducible_apIterate hq S hSself hSirr 2)

/-! ### The properties transferred to `baseGraph` -/

/-- **Spectral bound of the reindexed base graph:** `lambda2 (baseGraph S) ≤ 1/5` when `0 < q`
and `lambda2 S ≤ μ` with `0 ≤ μ ≤ 1/20`. -/
lemma lambda2_baseGraph_le (hq : 0 < q) (S : RotationGraph (Fin ((q * q) * (q * q))) q)
    {μ : ℝ} (hμ : lambda2 S ≤ μ) (hμ0 : 0 ≤ μ) (hμ20 : μ ≤ 1 / 20) :
    lambda2 (baseGraph S) ≤ 1 / 5 := by
  rw [baseGraph, lambda2_reindex]
  exact lambda2_baseGraphPre_le hq S hμ hμ0 hμ20

/-- The reindexed base graph `baseGraph S` has a self-loop at every vertex. -/
lemma hasSelfLoops_baseGraph (hq : 0 < q) (S : RotationGraph (Fin ((q * q) * (q * q))) q) :
    HasSelfLoops (baseGraph S) :=
  hasSelfLoops_reindex (baseVtypeEquiv q) (baseGraphPre S) (hasSelfLoops_baseGraphPre hq S)

/-- The reindexed base graph `baseGraph S` is irreducible, for a connected seed with
self-loops. -/
lemma isIrreducible_baseGraph (hq : 0 < q) (S : RotationGraph (Fin ((q * q) * (q * q))) q)
    (hSself : HasSelfLoops S)
    (hSirr : (toConstraintGraph S).adjCountMatrix.IsIrreducible) :
    (toConstraintGraph (baseGraph S)).adjCountMatrix.IsIrreducible :=
  isIrreducible_reindex (baseVtypeEquiv q) (baseGraphPre S)
    (isIrreducible_baseGraphPre hq S hSself hSirr)

/-! ### An `RVWBaseGraph` from any small-eigenvalue seed -/

/-- **The abstract RVW base graph from a seed.**  Given a seed `S` that is a `(q⁴, q, μ)`
rotation graph (vertex type `Fin ((q*q)*(q*q))`, degree `q`) which is connected
(`hSirr`), has self-loops (`hSself`), and has spectral bound `lambda2 S ≤ μ ≤ 1/20` (with
`0 ≤ μ`), with `0 < q`, the two-step zig-zag iterate squared and transported onto `Fin (D⁴)`
(`D := q⁴`) is an `RVWBaseGraph D`.

Iteration count: `apIterate S 2 = zigzag (sq (zigzag (sq (S⊗S)) S)) S`, then one
final `sq` for self-loops (so two zig-zags, one tensor and three squares in total).
Threshold `μ ≤ 1/20` gives `λ(apIterate S 2) ≤ 3μ + 2μ² ≤ 31/200` and
`λ(base) ≤ (31/200)² < 1/5`. -/
noncomputable def rvwBaseOfSeed (hq : 0 < q) (S : RotationGraph (Fin ((q * q) * (q * q))) q)
    {μ : ℝ} (hμ : lambda2 S ≤ μ) (hμ0 : 0 ≤ μ) (hμ20 : μ ≤ 1 / 20)
    (hSself : HasSelfLoops S)
    (hSirr : (toConstraintGraph S).adjCountMatrix.IsIrreducible) :
    RVWBaseGraph (Dval q) where
  graph := baseGraph S
  lambda2_le := lambda2_baseGraph_le hq S hμ hμ0 hμ20
  hasSelfLoops := hasSelfLoops_baseGraph hq S
  isIrreducible := isIrreducible_baseGraph hq S hSself hSirr

end BaseConstruction

end Expanders.ZigZag
