import Mathlib

/-!
# Rotation-map model of regular graphs (Reingold–Vadhan–Wigderson)

This file formalizes the foundational layer of the paper of Reingold, Vadhan and Wigderson
(RVW), "Entropy waves, the zig-zag graph product, and new constant-degree
expanders" (§2.1–2.2).

A `D`-regular undirected (multi)graph on a finite vertex set `V` is encoded
by its **rotation map** `Rot : V × Fin D → V × Fin D`, which is required to be
an **involution**.  The meaning of `Rot (v, i) = (w, j)` is: the `i`-th edge
leaving `v` leads to `w`, and that very edge is the `j`-th edge leaving `w`.
Involutivity is exactly the statement that the graph is undirected.

We define the **normalized adjacency operator** `normalizedOp G` acting on
`EuclideanSpace ℝ V` by
`(normalizedOp G f) v = (1/D) · ∑ i, f ((Rot (v,i)).1)`,
and prove its basic spectral properties:

* `normalizedOp_allOnes`     : the all-ones vector is an eigenvector of eigenvalue 1;
* `normalizedOp_selfAdjoint` / `normalizedOp_isSymmetric` : `M` is self-adjoint
  (proved by reindexing the double sum through the involution);
* `normalizedOp_norm_le`     : `‖M f‖ ≤ ‖f‖`, i.e. `‖M‖ ≤ 1`;
* `lambda2`                  : the variational second-largest eigenvalue
  (Definition 2.3), with `lambda2_le_one`;
* `normalizedOp_norm_le_lambda2` : `‖M x‖ ≤ lambda2 G · ‖x‖` for `x ⟂ 𝟙`, the operator-norm
  form of `lambda2` used in the zig-zag eigenvalue bound.

The predicate `IsNDLgraph G N λ` records that `G` is an `(N, D, λ)`-graph.
-/

open scoped BigOperators

namespace Expanders.ZigZag

/-- A `D`-regular undirected (multi)graph on the finite vertex type `V`,
encoded by an involutive rotation map `Rot : V × Fin D → V × Fin D`. -/
structure RotationGraph (V : Type*) [Fintype V] [DecidableEq V] (D : ℕ) where
  /-- The rotation map: `rot (v, i) = (w, j)` means the `i`-th edge of `v`
  leads to `w` and is the `j`-th edge of `w`. -/
  rot : V × Fin D → V × Fin D
  /-- The rotation map is an involution; this is equivalent to the graph being
  undirected. -/
  rot_involutive : Function.Involutive rot

/-- The normalized adjacency operator `M_G` of a rotation graph, acting on
`EuclideanSpace ℝ V` by `(M f) v = (1/D) · ∑ i, f ((Rot (v, i)).1)`.

This is the transition operator of the simple random walk on `G`. -/
noncomputable def normalizedOp {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (G : RotationGraph V D) : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V where
  toFun f := WithLp.toLp 2 (fun v => (1 / (D : ℝ)) * ∑ i, f ((G.rot (v, i)).1))
  map_add' f g := by
    ext v
    simp only [PiLp.add_apply]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1; ext i; ring
  map_smul' c f := by
    ext v
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1; ext i; ring

@[simp] lemma normalizedOp_apply {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (G : RotationGraph V D) (f : EuclideanSpace ℝ V) (v : V) :
    (normalizedOp G f) v = (1 / (D : ℝ)) * ∑ i, f ((G.rot (v, i)).1) := rfl

/-- The involution `rot` packaged as an equivalence (permutation) of
`V × Fin D`.  Used to reindex sums in spectral computations. -/
noncomputable def rotEquiv {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (G : RotationGraph V D) : (V × Fin D) ≃ (V × Fin D) :=
  Function.Involutive.toPerm G.rot G.rot_involutive

/-- **Self-adjointness of the normalized adjacency operator.**
`⟪M x, y⟫ = ⟪x, M y⟫`.  This follows from the involutivity of the rotation map:
both sides expand to `(1/D) ∑_{(v,i)} (…)` and one is obtained from the other by
reindexing the double sum through the involution `rotEquiv`. -/
lemma normalizedOp_selfAdjoint {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (G : RotationGraph V D) (x y : EuclideanSpace ℝ V) :
    (inner ℝ (normalizedOp G x) y : ℝ) = (inner ℝ x (normalizedOp G y) : ℝ) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, normalizedOp_apply]
  -- Convert each side to `(1/D) * (double sum over V × Fin D)`.
  have hL : ∑ v, y.ofLp v * (1 / (D:ℝ) * ∑ i, x.ofLp ((G.rot (v, i)).1))
      = (1/(D:ℝ)) * ∑ p : V × Fin D, y.ofLp p.1 * x.ofLp ((G.rot p).1) := by
    rw [Finset.mul_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  have hR : ∑ v, (1 / (D:ℝ) * ∑ i, y.ofLp ((G.rot (v, i)).1)) * x.ofLp v
      = (1/(D:ℝ)) * ∑ p : V × Fin D, y.ofLp ((G.rot p).1) * x.ofLp p.1 := by
    rw [Finset.mul_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hL, hR]
  congr 1
  -- Reindex the sum by the involution `rotEquiv`.
  rw [← Equiv.sum_comp (rotEquiv G) (fun p => y.ofLp ((G.rot p).1) * x.ofLp p.1)]
  apply Finset.sum_congr rfl
  intro p _
  simp only [rotEquiv, Function.Involutive.coe_toPerm, G.rot_involutive p, mul_comm]

/-- The all-ones vector in `EuclideanSpace ℝ V`. -/
noncomputable def allOnes (V : Type*) [Fintype V] : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (fun _ => (1:ℝ))

@[simp] lemma allOnes_apply {V : Type*} [Fintype V] (v : V) :
    (allOnes V) v = 1 := rfl

/-- **The all-ones vector is an eigenvector of `M` with eigenvalue 1.**
Each row of the (normalized) adjacency matrix sums to `1`. -/
lemma normalizedOp_allOnes {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (hD : 0 < D) (G : RotationGraph V D) :
    normalizedOp G (allOnes V) = allOnes V := by
  ext v
  rw [normalizedOp_apply]
  simp only [allOnes_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  rw [one_div, inv_mul_cancel₀]
  exact_mod_cast hD.ne'

/-- `normalizedOp G` is symmetric in the sense of `LinearMap.IsSymmetric`. -/
lemma normalizedOp_isSymmetric {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (G : RotationGraph V D) : (normalizedOp G).IsSymmetric :=
  fun x y => normalizedOp_selfAdjoint G x y

/-- The Rayleigh quotient `|⟪x, M x⟫| / ‖x‖²` of `M = normalizedOp G` at `x`. -/
noncomputable def rayleigh {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (G : RotationGraph V D) (x : EuclideanSpace ℝ V) : ℝ :=
  |(inner ℝ x (normalizedOp G x) : ℝ)| / ‖x‖ ^ 2

/-- **The variational second-largest (in absolute value) eigenvalue**
`λ(G)` (RVW Definition 2.3): the supremum of the Rayleigh quotient over nonzero
vectors orthogonal to the all-ones vector. -/
noncomputable def lambda2 {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (G : RotationGraph V D) : ℝ :=
  sSup {r : ℝ | ∃ x : EuclideanSpace ℝ V,
    x ≠ 0 ∧ (inner ℝ x (allOnes V) : ℝ) = 0 ∧ r = rayleigh G x}

/-- `G` is an `(N, D, λ)`-graph: it has `N` vertices and second eigenvalue
`≤ λ` (RVW §2.2).  The degree `D` is recorded in the type of `G`. -/
def IsNDLgraph {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (G : RotationGraph V D) (N : ℕ) (lam : ℝ) : Prop :=
  Fintype.card V = N ∧ lambda2 G ≤ lam

/-- Per-coordinate Jensen/Cauchy–Schwarz bound:
`(M x)(v)² ≤ (1/D) ∑_i x((Rot (v,i)).1)²`. -/
lemma normalizedOp_sq_apply_le {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (hD : 0 < D) (G : RotationGraph V D) (x : EuclideanSpace ℝ V) (v : V) :
    (normalizedOp G x v) ^ 2 ≤ (1 / (D:ℝ)) * ∑ i, (x ((G.rot (v, i)).1)) ^ 2 := by
  rw [normalizedOp_apply, mul_pow]
  have hcard : (Finset.univ : Finset (Fin D)).card = D := by simp
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin D)))
    (f := fun i => x ((G.rot (v, i)).1))
  rw [hcard] at hcs
  have hDpos : (0:ℝ) < D := by exact_mod_cast hD
  rw [div_pow, one_pow]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hrhs : (1 / (D:ℝ) * ∑ i, x ((G.rot (v, i)).1) ^ 2) * (D:ℝ) ^ 2
      = (D:ℝ) * ∑ i, x ((G.rot (v, i)).1) ^ 2 := by
    field_simp
  rw [hrhs, one_mul]
  exact hcs

/-- Reindexing through the involution: `∑_{(v,i)} x((Rot (v,i)).1)² = D · ∑_v x(v)²`. -/
lemma sum_sq_rot_eq {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (G : RotationGraph V D) (x : EuclideanSpace ℝ V) :
    ∑ p : V × Fin D, (x ((G.rot p).1)) ^ 2 = (D:ℝ) * ∑ v, (x v) ^ 2 := by
  rw [show (∑ p : V × Fin D, (x ((G.rot p).1)) ^ 2)
      = ∑ p : V × Fin D, (fun q : V × Fin D => (x (q.1)) ^ 2) (rotEquiv G p) from rfl,
    Equiv.sum_comp (rotEquiv G) (fun q : V × Fin D => (x (q.1)) ^ 2)]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.mul_sum]

/-- **`‖M x‖² ≤ ‖x‖²`.** -/
lemma normalizedOp_norm_sq_le {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (hD : 0 < D) (G : RotationGraph V D) (x : EuclideanSpace ℝ V) :
    ‖normalizedOp G x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have hDpos : (0:ℝ) < D := by exact_mod_cast hD
  have hstep : ∑ v, (normalizedOp G x v) ^ 2
      ≤ ∑ v, (1 / (D:ℝ)) * ∑ i, (x ((G.rot (v, i)).1)) ^ 2 := by
    apply Finset.sum_le_sum
    intro v _
    exact normalizedOp_sq_apply_le hD G x v
  refine le_trans hstep ?_
  rw [← Finset.mul_sum]
  rw [show (∑ v, ∑ i, (x ((G.rot (v, i)).1)) ^ 2)
      = ∑ p : V × Fin D, (x ((G.rot p).1)) ^ 2 from
      (Fintype.sum_prod_type (fun p : V × Fin D => (x ((G.rot p).1)) ^ 2)).symm]
  rw [sum_sq_rot_eq G x, ← mul_assoc, one_div, inv_mul_cancel₀ hDpos.ne', one_mul]

/-- **`‖M‖ ≤ 1`**: `‖normalizedOp G x‖ ≤ ‖x‖`. -/
lemma normalizedOp_norm_le {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (hD : 0 < D) (G : RotationGraph V D) (x : EuclideanSpace ℝ V) :
    ‖normalizedOp G x‖ ≤ ‖x‖ := by
  have h := normalizedOp_norm_sq_le hD G x
  have h1 : (0:ℝ) ≤ ‖normalizedOp G x‖ := norm_nonneg _
  have h2 : (0:ℝ) ≤ ‖x‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖normalizedOp G x‖ - ‖x‖), sq_nonneg (‖normalizedOp G x‖ + ‖x‖)]

/-- Each Rayleigh quotient is `≤ 1` (since `‖M‖ ≤ 1`). -/
lemma rayleigh_le_one {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (hD : 0 < D) (G : RotationGraph V D) (x : EuclideanSpace ℝ V) :
    rayleigh G x ≤ 1 := by
  unfold rayleigh
  rcases eq_or_ne x 0 with hx | hx
  · subst hx; simp
  · have hxpos : (0:ℝ) < ‖x‖ ^ 2 := by positivity
    rw [div_le_one hxpos]
    calc |(inner ℝ x (normalizedOp G x) : ℝ)|
        ≤ ‖x‖ * ‖normalizedOp G x‖ := abs_real_inner_le_norm x (normalizedOp G x)
      _ ≤ ‖x‖ * ‖x‖ := by
          apply mul_le_mul_of_nonneg_left (normalizedOp_norm_le hD G x) (norm_nonneg _)
      _ = ‖x‖ ^ 2 := by ring

/-- Each Rayleigh quotient is nonnegative. -/
lemma rayleigh_nonneg {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (G : RotationGraph V D) (x : EuclideanSpace ℝ V) : 0 ≤ rayleigh G x := by
  unfold rayleigh
  positivity

/-- **`λ(G) ≤ 1`** (RVW §2.2): the second eigenvalue is at most `1`. -/
lemma lambda2_le_one {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (hD : 0 < D) (G : RotationGraph V D) : lambda2 G ≤ 1 := by
  apply Real.sSup_le _ (by norm_num)
  rintro r ⟨x, _, _, rfl⟩
  exact rayleigh_le_one hD G x

/-! ### The operator-norm bound on `𝟙^⊥`

These lemmas turn the variational `lambda2` into the operator-norm bound on the
all-ones orthocomplement that the zig-zag analysis (RVW §4) uses. -/

/-- **`M` preserves `𝟙^⊥`:** if `x ⟂ 𝟙` then `M x ⟂ 𝟙`.  Uses self-adjointness
`⟪M x, 𝟙⟫ = ⟪x, M 𝟙⟫` together with `M 𝟙 = 𝟙`. -/
lemma normalizedOp_perp_allOnes {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (hD : 0 < D) (G : RotationGraph V D) (x : EuclideanSpace ℝ V)
    (hx : (inner ℝ x (allOnes V) : ℝ) = 0) :
    (inner ℝ (normalizedOp G x) (allOnes V) : ℝ) = 0 := by
  rw [normalizedOp_selfAdjoint G x (allOnes V), normalizedOp_allOnes hD G]
  exact hx

/-- The `lambda2` value set is bounded above by `1`. -/
lemma bddAbove_lambda2_set {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (hD : 0 < D) (G : RotationGraph V D) :
    BddAbove {r : ℝ | ∃ x : EuclideanSpace ℝ V,
      x ≠ 0 ∧ (inner ℝ x (allOnes V) : ℝ) = 0 ∧ r = rayleigh G x} := by
  refine ⟨1, ?_⟩
  rintro r ⟨y, _, _, rfl⟩
  exact rayleigh_le_one hD G y

/-- The Rayleigh quotient at any nonzero `x ⟂ 𝟙` is `≤ lambda2 G`. -/
lemma rayleigh_le_lambda2 {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (hD : 0 < D) (G : RotationGraph V D) (x : EuclideanSpace ℝ V)
    (hx0 : x ≠ 0) (hx : (inner ℝ x (allOnes V) : ℝ) = 0) :
    rayleigh G x ≤ lambda2 G :=
  le_csSup (bddAbove_lambda2_set hD G) ⟨x, hx0, hx, rfl⟩

/-- **The Rayleigh bound:** for `x ⟂ 𝟙`, `|⟪x, M x⟫| ≤ lambda2 G · ‖x‖²` (including
`x = 0`). -/
lemma abs_inner_le_lambda2_mul_norm_sq {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (hD : 0 < D) (G : RotationGraph V D) (x : EuclideanSpace ℝ V)
    (hx : (inner ℝ x (allOnes V) : ℝ) = 0) :
    |(inner ℝ x (normalizedOp G x) : ℝ)| ≤ lambda2 G * ‖x‖ ^ 2 := by
  rcases eq_or_ne x 0 with hx0 | hx0
  · subst hx0; simp
  · have hnpos : (0:ℝ) < ‖x‖ ^ 2 := by positivity
    have hray : rayleigh G x ≤ lambda2 G := rayleigh_le_lambda2 hD G x hx0 hx
    have : |(inner ℝ x (normalizedOp G x) : ℝ)| / ‖x‖ ^ 2 ≤ lambda2 G := hray
    rw [div_le_iff₀ hnpos] at this
    exact this

/-- `lambda2 G ≥ 0`: the supremum of nonnegative Rayleigh quotients is nonnegative
(`Real.sSup_nonneg`, which also covers an empty set of quotients, where `sSup ∅ = 0`). -/
lemma lambda2_nonneg {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (G : RotationGraph V D) :
    0 ≤ lambda2 G := by
  apply Real.sSup_nonneg
  rintro r ⟨x, _, _, rfl⟩
  exact rayleigh_nonneg G x

/-- **Rayleigh of an eigenvector equals the absolute value of its eigenvalue.**
If `M v = ν • v` and `v ≠ 0`, then `rayleigh G v = |ν|`. -/
lemma rayleigh_eigenvector {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (G : RotationGraph V D) (v : EuclideanSpace ℝ V) (ν : ℝ)
    (hv : normalizedOp G v = ν • v) (hv0 : v ≠ 0) :
    rayleigh G v = |ν| := by
  unfold rayleigh
  have hnpos : (0:ℝ) < ‖v‖ ^ 2 := by positivity
  have hinner : (inner ℝ v (normalizedOp G v) : ℝ) = ν * ‖v‖ ^ 2 := by
    rw [hv, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hinner, abs_mul, abs_of_pos hnpos, mul_div_assoc, div_self hnpos.ne', mul_one]

/-- **An eigenvalue of an eigenvector orthogonal to `𝟙` is bounded by `lambda2`.**
If `M v = ν • v`, `v ≠ 0`, and `v ⟂ 𝟙`, then `|ν| ≤ lambda2 G`. -/
lemma abs_eigenvalue_le_lambda2 {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (hD : 0 < D) (G : RotationGraph V D) (v : EuclideanSpace ℝ V) (ν : ℝ)
    (hv : normalizedOp G v = ν • v) (hv0 : v ≠ 0)
    (hperp : (inner ℝ v (allOnes V) : ℝ) = 0) :
    |ν| ≤ lambda2 G := by
  have hray : rayleigh G v ≤ lambda2 G := rayleigh_le_lambda2 hD G v hv0 hperp
  rwa [rayleigh_eigenvector G v ν hv hv0] at hray

/-- `⟪𝟙, 𝟙⟫ = card V` as a real number. -/
lemma inner_allOnes_self {V : Type*} [Fintype V] [DecidableEq V] :
    (inner ℝ (allOnes V) (allOnes V) : ℝ) = (Fintype.card V : ℝ) := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, allOnes_apply, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]

/-- **An eigenvector not orthogonal to `𝟙` has eigenvalue `1`.**
If `M v = ν • v` and `⟪v, 𝟙⟫ ≠ 0`, then `ν = 1`. -/
lemma eigenvalue_eq_one_of_not_perp {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (hD : 0 < D) (G : RotationGraph V D) (v : EuclideanSpace ℝ V) (ν : ℝ)
    (hv : normalizedOp G v = ν • v)
    (hnp : (inner ℝ v (allOnes V) : ℝ) ≠ 0) :
    ν = 1 := by
  have key : ν * (inner ℝ v (allOnes V) : ℝ) = (inner ℝ v (allOnes V) : ℝ) := by
    have h1 : (inner ℝ (normalizedOp G v) (allOnes V) : ℝ)
        = ν * (inner ℝ v (allOnes V) : ℝ) := by
      rw [hv, real_inner_smul_left]
    have h2 : (inner ℝ (normalizedOp G v) (allOnes V) : ℝ)
        = (inner ℝ v (allOnes V) : ℝ) := by
      rw [normalizedOp_selfAdjoint G v (allOnes V), normalizedOp_allOnes hD G]
    rw [← h1, h2]
  have hz : (ν - 1) * (inner ℝ v (allOnes V) : ℝ) = 0 := by
    have : (ν - 1) * (inner ℝ v (allOnes V) : ℝ)
        = ν * (inner ℝ v (allOnes V) : ℝ) - (inner ℝ v (allOnes V) : ℝ) := by ring
    rw [this, key, sub_self]
  rcases mul_eq_zero.mp hz with h | h
  · linarith
  · exact absurd h hnp

/-- **A `1`-eigenvector projected off `𝟙` is again a `1`-eigenvector.**
For `v` with `M v = v`, the vector `w := v - s • 𝟙` (with `s = ⟪v,𝟙⟫/⟪𝟙,𝟙⟫`)
satisfies `M w = w`. -/
lemma normalizedOp_projOff_allOnes {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (hD : 0 < D) (G : RotationGraph V D) (v : EuclideanSpace ℝ V) (s : ℝ)
    (hv : normalizedOp G v = v) :
    normalizedOp G (v - s • allOnes V) = v - s • allOnes V := by
  rw [map_sub, map_smul, hv, normalizedOp_allOnes hD G]

/-- `w := v - s • 𝟙` with `s = ⟪v,𝟙⟫/⟪𝟙,𝟙⟫` is orthogonal to `𝟙`. -/
lemma projOff_allOnes_perp {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] :
    ∀ v : EuclideanSpace ℝ V,
      (inner ℝ (v - ((inner ℝ v (allOnes V) : ℝ) / (Fintype.card V : ℝ)) • allOnes V)
        (allOnes V) : ℝ) = 0 := by
  intro v
  have hcard : (0:ℝ) < (Fintype.card V : ℝ) := by
    have : 0 < Fintype.card V := Fintype.card_pos
    exact_mod_cast this
  have hcard' : (Fintype.card V : ℝ) ≠ 0 := hcard.ne'
  rw [inner_sub_left, real_inner_smul_left, inner_allOnes_self,
    div_mul_cancel₀ _ hcard', sub_self]

/-- **If `lambda2 G < 1`, a `1`-eigenvector is parallel to `𝟙`, so its inner product with
any `x ⟂ 𝟙` vanishes.**  If `M v = v`, `v ≠ 0`, `lambda2 G < 1`, and `x ⟂ 𝟙`, then
`⟪v, x⟫ = 0`. -/
lemma inner_eigenvector_one_eq_zero {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (hD : 0 < D) (G : RotationGraph V D) (v x : EuclideanSpace ℝ V)
    (hv : normalizedOp G v = v) (hlt : lambda2 G < 1)
    (hx : (inner ℝ x (allOnes V) : ℝ) = 0) :
    (inner ℝ v x : ℝ) = 0 := by
  -- If `V` is empty then every vector is `0` and the inner product is `0`.
  rcases isEmpty_or_nonempty V with hV | hV
  · have : v = 0 := by ext w; exact (IsEmpty.false w).elim
    rw [this, inner_zero_left]
  · have : Nonempty V := hV
    -- Set `s := ⟪v,𝟙⟫/card V` and `w := v - s • 𝟙`, the projection of `v` off `𝟙`.
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (inner ℝ v (allOnes V) : ℝ) / (Fintype.card V : ℝ) :=
      ⟨_, rfl⟩
    -- `w` is orthogonal to `𝟙` and a `1`-eigenvector of `M`.
    have hwperp : (inner ℝ (v - s • allOnes V) (allOnes V) : ℝ) = 0 := by
      rw [hs]; exact projOff_allOnes_perp v
    have hwfix : normalizedOp G (v - s • allOnes V) = v - s • allOnes V :=
      normalizedOp_projOff_allOnes hD G v s hv
    -- `w = 0`, else it would be a `1`-eigenvector ⟂ 𝟙, forcing `1 ≤ lambda2 G`.
    have hw0 : v - s • allOnes V = 0 := by
      by_contra hne
      have hmv : normalizedOp G (v - s • allOnes V) = (1:ℝ) • (v - s • allOnes V) := by
        rw [hwfix, one_smul]
      have hle : |(1:ℝ)| ≤ lambda2 G :=
        abs_eigenvalue_le_lambda2 hD G (v - s • allOnes V) 1 hmv hne hwperp
      rw [abs_one] at hle
      linarith
    -- Hence `v = s • 𝟙`, so `⟪v, x⟫ = s * ⟪𝟙, x⟫ = 0`.
    have hveq : v = s • allOnes V := by rwa [sub_eq_zero] at hw0
    rw [hveq, real_inner_smul_left, real_inner_comm, hx, mul_zero]

/-- If `μ² ≤ lam²` then `μ² · a² ≤ lam² · a²`. -/
lemma sq_mul_sq_le_of_sq_le {a μ lam : ℝ} (h : μ ^ 2 ≤ lam ^ 2) :
    μ ^ 2 * a ^ 2 ≤ lam ^ 2 * a ^ 2 := by
  apply mul_le_mul_of_nonneg_right h (sq_nonneg a)

/-- If `|μ| ≤ lam` then `μ² ≤ lam²`. -/
lemma sq_le_sq_of_abs_le {μ lam : ℝ} (h : |μ| ≤ lam) : μ ^ 2 ≤ lam ^ 2 := by
  have h0 : 0 ≤ |μ| := abs_nonneg μ
  have hsq : μ ^ 2 = |μ| ^ 2 := (sq_abs μ).symm
  nlinarith [hsq, h, h0]

/-- **The termwise spectral bound.**  For the eigenbasis `b`, eigenvalues `μ`, and a
vector `x ⟂ 𝟙`, the `i`-th term satisfies
`(μ i)² · ⟪b i, x⟫² ≤ (lambda2 G)² · ⟪b i, x⟫²`. -/
lemma termwise_spectral_bound {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (hD : 0 < D) (G : RotationGraph V D) (x : EuclideanSpace ℝ V)
    (hx : (inner ℝ x (allOnes V) : ℝ) = 0)
    (v : EuclideanSpace ℝ V) (ν : ℝ)
    (hv : normalizedOp G v = ν • v) (hv0 : v ≠ 0) :
    ν ^ 2 * (inner ℝ v x : ℝ) ^ 2 ≤ (lambda2 G) ^ 2 * (inner ℝ v x : ℝ) ^ 2 := by
  by_cases hperp : (inner ℝ v (allOnes V) : ℝ) = 0
  · -- Case A: `v ⟂ 𝟙`.
    have habs : |ν| ≤ lambda2 G := abs_eigenvalue_le_lambda2 hD G v ν hv hv0 hperp
    exact sq_mul_sq_le_of_sq_le (sq_le_sq_of_abs_le habs)
  · -- Case B: `v` not ⟂ 𝟙`, so `ν = 1`.
    have hν1 : ν = 1 := eigenvalue_eq_one_of_not_perp hD G v ν hv hperp
    by_cases hlam : 1 ≤ lambda2 G
    · -- `(ν)² = 1 ≤ (lambda2)²`.
      have : ν ^ 2 ≤ lambda2 G ^ 2 := by
        rw [hν1]; nlinarith [lambda2_nonneg G, hlam]
      exact sq_mul_sq_le_of_sq_le this
    · -- `lambda2 < 1` forces `⟪v, x⟫ = 0`.
      rw [not_le] at hlam
      have hvfix : normalizedOp G v = v := by rw [hv, hν1, one_smul]
      have hcz : (inner ℝ v x : ℝ) = 0 :=
        inner_eigenvector_one_eq_zero hD G v x hvfix hlam hx
      rw [hcz]; simp

/-- **Real Parseval identity for an orthonormal basis.**
`‖x‖² = ∑ i, ⟪b i, x⟫²`. -/
lemma orthonormalBasis_real_parseval {V : Type*} [Fintype V] {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ V)) (x : EuclideanSpace ℝ V) :
    ‖x‖ ^ 2 = ∑ i, (inner ℝ (b i) x : ℝ) ^ 2 := by
  rw [← b.sum_sq_norm_inner_right x]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.norm_eq_abs, sq_abs]

/-- **The `M`-image coordinate in the eigenbasis.**
`⟪b i, M x⟫ = μ i · ⟪b i, x⟫`, where `M (b i) = μ i • b i`. -/
lemma inner_eigenbasis_normalizedOp {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (G : RotationGraph V D) (x v : EuclideanSpace ℝ V) (ν : ℝ)
    (hv : normalizedOp G v = ν • v) :
    (inner ℝ v (normalizedOp G x) : ℝ) = ν * (inner ℝ v x : ℝ) := by
  rw [← normalizedOp_selfAdjoint G v x, hv, real_inner_smul_left]

/-- **The squared operator-norm bound on `𝟙^⊥`:** for `x ⟂ 𝟙`,
`‖M_G x‖² ≤ (lambda2 G)² · ‖x‖²`. -/
lemma normalizedOp_norm_sq_le_lambda2_sq {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (hD : 0 < D) (G : RotationGraph V D) (x : EuclideanSpace ℝ V)
    (hx : (inner ℝ x (allOnes V) : ℝ) = 0) :
    ‖normalizedOp G x‖ ^ 2 ≤ (lambda2 G) ^ 2 * ‖x‖ ^ 2 := by
  classical
  set n := Fintype.card V
  have hn : Module.finrank ℝ (EuclideanSpace ℝ V) = n := finrank_euclideanSpace
  let hT := normalizedOp_isSymmetric G
  let b := hT.eigenvectorBasis hn
  let μ := hT.eigenvalues hn
  -- Eigenequation and nonzeroness of the basis vectors.
  have heig : ∀ i, normalizedOp G (b i) = μ i • b i := fun i => by
    have h := hT.apply_eigenvectorBasis hn i
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using h
  have hb0 : ∀ i, b i ≠ 0 := fun i => by
    have hbi : ‖b i‖ = 1 := b.norm_eq_one i
    intro h; rw [h, norm_zero] at hbi; exact one_ne_zero hbi.symm
  -- Parseval for `‖x‖²` and `‖M x‖²`.
  have hxsq : ‖x‖ ^ 2 = ∑ i, (inner ℝ (b i) x : ℝ) ^ 2 :=
    orthonormalBasis_real_parseval b x
  have hMxsq : ‖normalizedOp G x‖ ^ 2
      = ∑ i, (μ i) ^ 2 * (inner ℝ (b i) x : ℝ) ^ 2 := by
    rw [orthonormalBasis_real_parseval b (normalizedOp G x)]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_eigenbasis_normalizedOp G x (b i) (μ i) (heig i), mul_pow]
  -- Termwise bound, summed.
  rw [hMxsq, hxsq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact termwise_spectral_bound hD G x hx (b i) (μ i) (heig i) (hb0 i)

/-- **The operator-norm bound on `𝟙^⊥`:** for `x ⟂ 𝟙` and `0 < D`,
`‖M_G x‖ ≤ lambda2 G · ‖x‖`.

This is the operator-norm characterization of `lambda2` for the self-adjoint operator `M_G`
on the all-ones orthocomplement, and the main spectral input to the zig-zag eigenvalue bound
(RVW §4).  It follows from the squared bound `normalizedOp_norm_sq_le_lambda2_sq`, which
expands `x` in an eigenbasis of `M_G` (`LinearMap.IsSymmetric.eigenvectorBasis`) and bounds
each coordinate by `termwise_spectral_bound`. -/
lemma normalizedOp_norm_le_lambda2 {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (hD : 0 < D) (G : RotationGraph V D) (x : EuclideanSpace ℝ V)
    (hx : (inner ℝ x (allOnes V) : ℝ) = 0) :
    ‖normalizedOp G x‖ ≤ lambda2 G * ‖x‖ := by
  have hsq : ‖normalizedOp G x‖ ^ 2 ≤ (lambda2 G) ^ 2 * ‖x‖ ^ 2 :=
    normalizedOp_norm_sq_le_lambda2_sq hD G x hx
  have hlam : 0 ≤ lambda2 G := lambda2_nonneg G
  have hnx : 0 ≤ ‖x‖ := norm_nonneg x
  have hMx : 0 ≤ ‖normalizedOp G x‖ := norm_nonneg _
  have hrhs : 0 ≤ lambda2 G * ‖x‖ := mul_nonneg hlam hnx
  nlinarith [hsq, hMx, hrhs, sq_nonneg (‖normalizedOp G x‖ - lambda2 G * ‖x‖),
    sq_nonneg (‖normalizedOp G x‖ + lambda2 G * ‖x‖)]

end Expanders.ZigZag
