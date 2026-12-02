import UniqueGames.AKKSTV.Coordinates

/-!
# Unique games on expanding constraint graphs

Source: Arora, Khot, Kolla, Steurer, Tulsiani, Vishnoi, *Unique Games on
Expanding Constraint Graphs are Easy* (STOC 2008).

This module defines the unique-game instance, integral value, vector-relaxation
defect, and expansion hypotheses used by the rounding argument. From relaxation
value `1 − η` and spectral gap `λ`, the paper obtains a labeling of value
`1 − O((η/λ) log(λ/η))`. This formalization gives the existence statement;
polynomial-time computation is not modeled.

`UniqueGames.AKKSTV.Coordinates` supplies the tensor-power coordinate model,
`UniqueGames.AKKSTV.Section2.Matching` extends partial matchings, and
`UniqueGames.AKKSTV.Section2.Lemma22` proves the tensoring estimate.
`UniqueGames.AKKSTV.Section2.Main` develops rounding, derandomization, and Corollary 2.3;
`UniqueGames.AKKSTV.Section2.Lemma21` gives Lemma 2.1 and Theorem 2.4.
-/

namespace UniqueGames.AKKSTV

open SDP
open scoped BigOperators InnerProductSpace
open Probability

noncomputable section

variable {V Lab H : Type*}
variable [Fintype V] [Fintype Lab] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **A unique game instance**: an edge distribution on ordered pairs of vertices together with
a constraint permutation per edge.  A labeling `Λ` satisfies the edge `(u, v)` when
`π_{uv}(Λ u) = Λ v`. -/
structure UGInstance (V Lab : Type*) [Fintype V] [Fintype Lab] where
  /-- The verifier's edge distribution. -/
  edges : FDist (V × V)
  /-- The constraint permutation of each ordered pair. -/
  perm : V → V → Equiv.Perm Lab

namespace UGInstance

variable [DecidableEq Lab] (U : UGInstance V Lab)

/-- The fraction of constraints satisfied by a labeling: the probability, over the edge
distribution, that `π_{uv}(Λ u) = Λ v`.

The event is decided by the `DecidableEq Lab` instance rather than classically, so it matches
syntactically any event written with the same instance. -/
def value (Λ : V → Lab) : ℝ :=
  U.edges.prob fun e => U.perm e.1 e.2 (Λ e.1) = Λ e.2

theorem value_nonneg (Λ : V → Lab) : 0 ≤ U.value Λ :=
  U.edges.prob_nonneg _

theorem value_le_one (Λ : V → Lab) : U.value Λ ≤ 1 :=
  U.edges.prob_le_one _

/-- The optimum of the game: the maximum of `value` over all labelings. -/
def opt [Nonempty Lab] : ℝ := by
  classical
  exact ((Finset.univ : Finset (V → Lab)).image U.value).max'
    (by rw [Finset.image_nonempty]; exact Finset.univ_nonempty)

theorem value_le_opt [Nonempty Lab] (Λ : V → Lab) : U.value Λ ≤ U.opt := by
  classical
  unfold opt
  exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨Λ, Finset.mem_univ Λ, rfl⟩)

/-! ## The relaxation's defect on edges -/

variable (L : VectorLabeling V Lab H)

/-- The defect of a vector labeling on a single edge:
`η_e = ½ ∑ᵢ ‖uᵢ − v_{π_e(i)}‖² = 1 − corr(u, v, π_e)`. -/
def edgeDefect (e : V × V) : ℝ :=
  1 - L.corr e.1 e.2 (U.perm e.1 e.2)

/-- **`η`**: the relaxation's total defect, `1 − (SDP value)`.  Averaging `edgeDefect` over the
edge distribution. -/
def sdpDefect : ℝ :=
  ∑ e : V × V, (U.edges.p e : ℝ) * U.edgeDefect L e

omit [DecidableEq Lab] in
theorem edgeDefect_nonneg (e : V × V) : 0 ≤ U.edgeDefect L e := by
  have := L.corr_le_one e.1 e.2 (U.perm e.1 e.2)
  unfold edgeDefect
  linarith

omit [DecidableEq Lab] in
theorem sdpDefect_nonneg : 0 ≤ U.sdpDefect L :=
  Finset.sum_nonneg fun e _ => mul_nonneg (by positivity) (U.edgeDefect_nonneg L e)

/-! ## Correlation distances -/

variable [Nonempty Lab]

/-- The average of the correlation distance `ρ(u, v)` over the *edge* distribution. -/
def edgeRho : ℝ := ∑ e : V × V, (U.edges.p e : ℝ) * L.rho e.1 e.2


omit [Nonempty Lab] in
/-- **`ρ(u,v) ≤ η_e` on every edge, hence on average.**

This is the short computation in the paper immediately after Lemma 2.1: the maximum-weight
matching `σ_{uv}` does at least as well as the constraint permutation `π_{uv}`.  It is the only
step relating the relaxation's defect to the correlation distance. -/
theorem edgeRho_le_sdpDefect : U.edgeRho L ≤ U.sdpDefect L := by
  refine Finset.sum_le_sum fun e _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact L.rho_le_defect e.1 e.2 (U.perm e.1 e.2)

end UGInstance

/-- The average of `ρ` over a *uniform independent pair* of vertices — the quantity the paper
calls `E_{u,v ∈ V}[ρ(u,v)]`.  It depends only on the vector labeling, not on the instance. -/
def globalRho [DecidableEq Lab] [Nonempty Lab] [Nonempty V]
    (L : VectorLabeling V Lab H) : ℝ :=
  (∑ u : V, ∑ v : V, L.rho u v) / ((Fintype.card V : ℝ) * (Fintype.card V : ℝ))

/-! ## The expansion hypothesis

AKKSTV equation (7) characterizes the spectral gap `λ` of a regular graph variationally:

`λ = min_{z} E_{(u,v) ∈ E} ‖z_u − z_v‖² / E_{u,v ∈ V} ‖z_u − z_v‖²`.

Only the `≤` direction is used, so that is what is recorded, as a property of the instance
rather than as a theorem about eigenvalues.

The minimum in (7) is over profiles valued in an arbitrary inner-product space, but both sides
decompose coordinatewise, so it is attained at *scalar* profiles.  Two forms are therefore
recorded:

* `HasSpectralGap` — profiles valued in the space `H` carrying the SDP solution;
* `HasScalarSpectralGap` — profiles valued in `ℝ`, the textbook Rayleigh quotient.

The rounding argument uses neither directly: it applies the hypothesis to the *tensored* profile
`V_u`, which lives in a coordinate space of its own, of dimension unrelated to `H`.  That form is
derived from the scalar one in `HasScalarSpectralGap.coords`, so the scalar version is what
`corollary_2_3` and `theorem_2_4` assume.  This makes them stronger, the scalar hypothesis being
the weaker of the two (`HasSpectralGap.scalar` derives it from the `H`-valued one whenever `H`
contains a unit vector). -/

/-- **`λ`-expansion, in the variational form used by the rounding argument** (AKKSTV eq. (7)):
the edge-average of any squared-distance profile dominates `λ` times its global average. -/
def HasSpectralGap [Nonempty V] (U : UGInstance V Lab) (lam : ℝ) : Prop :=
  ∀ z : V → H,
    lam * ((∑ u : V, ∑ v : V, ‖z u - z v‖ ^ 2) /
        ((Fintype.card V : ℝ) * (Fintype.card V : ℝ))) ≤
      ∑ e : V × V, (U.edges.p e : ℝ) * ‖z e.1 - z e.2‖ ^ 2

/-- **`λ`-expansion for scalar profiles** — the Rayleigh-quotient characterization of the
spectral gap, and the weakest form of AKKSTV eq. (7). -/
def HasScalarSpectralGap [Nonempty V] (U : UGInstance V Lab) (lam : ℝ) : Prop :=
  ∀ z : V → ℝ,
    lam * ((∑ u : V, ∑ v : V, (z u - z v) ^ 2) /
        ((Fintype.card V : ℝ) * (Fintype.card V : ℝ))) ≤
      ∑ e : V × V, (U.edges.p e : ℝ) * (z e.1 - z e.2) ^ 2

/-- The scalar form follows from the `H`-valued form as soon as `H` has a unit vector: apply the
latter to `z u • e`. -/
theorem HasSpectralGap.scalar [Nonempty V] {U : UGInstance V Lab} {lam : ℝ}
    (h : HasSpectralGap (H := H) U lam) {e : H} (he : ‖e‖ = 1) :
    HasScalarSpectralGap U lam := by
  intro z
  have h1 := h (fun u => z u • e)
  have h2 : ∀ u v : V, ‖z u • e - z v • e‖ ^ 2 = (z u - z v) ^ 2 := by
    intro u v
    rw [← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  simpa only [h2] using h1

/-- **The form of AKKSTV eq. (7) used by the rounding argument**, derived from the scalar one by
summing over coordinates: for every coordinate profile `z : V → Φ → ℝ`, `λ` times the global
average of `sqd (z u) (z v)` is at most its edge average.  The tensored profile `V_u` lives in such
a coordinate space, not in the space `H` carrying the SDP solution. -/
theorem HasScalarSpectralGap.coords [Nonempty V] {U : UGInstance V Lab} {lam : ℝ}
    (h : HasScalarSpectralGap U lam) {Φ : Type*} [Fintype Φ] (z : V → Φ → ℝ) :
    lam * ((∑ u : V, ∑ v : V, sqd (z u) (z v)) /
        ((Fintype.card V : ℝ) * (Fintype.card V : ℝ))) ≤
      ∑ e : V × V, (U.edges.p e : ℝ) * sqd (z e.1) (z e.2) := by
  have hglob : (∑ u : V, ∑ v : V, sqd (z u) (z v)) =
      ∑ φ : Φ, ∑ u : V, ∑ v : V, (z u φ - z v φ) ^ 2 := by
    unfold sqd
    have h1 : ∀ u : V,
        (∑ v : V, ∑ φ : Φ, (z u φ - z v φ) ^ 2) = ∑ φ : Φ, ∑ v : V, (z u φ - z v φ) ^ 2 :=
      fun _ => Finset.sum_comm
    rw [Finset.sum_congr rfl (fun u _ => h1 u), Finset.sum_comm]
  have hedge : (∑ e : V × V, (U.edges.p e : ℝ) * sqd (z e.1) (z e.2)) =
      ∑ φ : Φ, ∑ e : V × V, (U.edges.p e : ℝ) * (z e.1 φ - z e.2 φ) ^ 2 := by
    unfold sqd
    rw [Finset.sum_congr rfl (fun e _ => Finset.mul_sum _ _ _), Finset.sum_comm]
  rw [hglob, hedge, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_le_sum fun φ _ => h (fun u => z u φ)

end

end UniqueGames.AKKSTV
