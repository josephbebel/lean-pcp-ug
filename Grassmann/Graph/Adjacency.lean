import Grassmann.Graph.Vertex

/-!
# The Grassmann graph and its neighbour chart

Definition 1.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006): two `ell`-dimensional subspaces of an `𝔽₂`-space are adjacent in the
Grassmann graph when they meet in dimension `ell - 1` (`GrVertex.Adjacent`).

Neighbours of a vertex `L` are described by an explicit chart.  For a nonzero functional
`b : L →ₗ 𝔽₂` and a point `y ∉ L`, the subspace

```
L'(b, y) = range (fun v : L => (v : V) + b v • y)
```

is `ell`-dimensional and meets `L` exactly in `ker b` (`inf_grNeighborSubmodule_eq_ker`), so it
is a neighbour of `L` (`adjacent_grNeighborVertex`).  This matches the paper's sampler: pick a
random hyperplane `T ⊆ L` and a random point `x ∉ L`, and let `L' = T ⊕ Span(x)`.
-/

noncomputable section

namespace Grassmann

open Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

/-! ## Finiteness of the dual of a subspace -/

instance instFiniteLinearDual [Finite V] (L : Submodule F2 V) : Finite (L →ₗ[F2] F2) :=
  Finite.of_injective (fun f => (f : L → F2)) DFunLike.coe_injective

instance instFintypeLinearDual [Finite V] (L : Submodule F2 V) : Fintype (L →ₗ[F2] F2) :=
  Fintype.ofFinite _

namespace GrVertex

/-- **Definition 1.5 of KMS (TR18-006).**  Two vertices of the Grassmann graph are adjacent
when their intersection has dimension `ell - 1`. -/
def Adjacent (L L' : GrVertex ell V) : Prop :=
  Module.finrank F2
    (((L : Submodule F2 V) ⊓ (L' : Submodule F2 V) : Submodule F2 V)) = ell - 1

instance instDecidableAdjacent : DecidableRel (Adjacent (V := V) (ell := ell)) := fun _ _ =>
  inferInstanceAs (Decidable (_ = _))

theorem adjacent_comm {L L' : GrVertex ell V} : Adjacent L L' ↔ Adjacent L' L := by
  unfold Adjacent
  rw [inf_comm]

/-- The Grassmann graph has no self-loops (for `ell ≥ 1`). -/
theorem not_adjacent_self [Finite V] (hell : 0 < ell) (L : GrVertex ell V) :
    ¬ Adjacent L L := by
  intro h
  rw [Adjacent, inf_idem, L.2] at h
  omega

end GrVertex

/-! ## The neighbour chart -/

/-- The graph map `v ↦ v + b v • y` of a functional `b` on `L`, along the direction
`y`.  Its range is the neighbour `L'(b, y)` of `L`. -/
def grNeighborMap (L : Submodule F2 V) (b : L →ₗ[F2] F2) (y : V) : L →ₗ[F2] V :=
  L.subtype + (LinearMap.toSpanSingleton F2 V y).comp b

@[simp] theorem grNeighborMap_apply (L : Submodule F2 V) (b : L →ₗ[F2] F2) (y : V) (v : L) :
    grNeighborMap L b y v = (v : V) + b v • y :=
  rfl

/-- The neighbour `L'(b, y) = { v + b v • y | v ∈ L }` of `L`. -/
def grNeighborSubmodule (L : Submodule F2 V) (b : L →ₗ[F2] F2) (y : V) : Submodule F2 V :=
  LinearMap.range (grNeighborMap L b y)

theorem mem_grNeighborSubmodule_iff {L : Submodule F2 V} {b : L →ₗ[F2] F2} {y : V} {w : V} :
    w ∈ grNeighborSubmodule L b y ↔ ∃ v : L, (v : V) + b v • y = w :=
  Iff.rfl

/-- A nonzero `F₂`-functional takes the value `1` somewhere. -/
theorem exists_apply_eq_one_of_ne_zero {L : Submodule F2 V} {b : L →ₗ[F2] F2} (hb : b ≠ 0) :
    ∃ v : L, b v = 1 := by
  obtain ⟨v, hv⟩ : ∃ v, b v ≠ 0 := by
    by_contra hcon
    exact hb (LinearMap.ext fun v => by
      simpa using not_not.1 (not_exists.1 hcon v))
  rcases f2_eq_zero_or_one (b v) with h | h
  · exact absurd h hv
  · exact ⟨v, h⟩

/-- The kernel of a nonzero functional is a hyperplane. -/
theorem finrank_ker_add_one [Finite V] {L : Submodule F2 V} {b : L →ₗ[F2] F2} (hb : b ≠ 0) :
    Module.finrank F2 (LinearMap.ker b) + 1 = Module.finrank F2 L := by
  have hrange : LinearMap.range b = ⊤ := by
    obtain ⟨v, hv⟩ := exists_apply_eq_one_of_ne_zero hb
    have h1 : (1 : F2) ∈ LinearMap.range b := ⟨v, hv⟩
    rw [Submodule.eq_top_iff']
    intro c
    simpa using Submodule.smul_mem (LinearMap.range b) c h1
  have hrk := LinearMap.finrank_range_add_finrank_ker b
  rw [hrange, finrank_top, Module.finrank_self] at hrk
  omega

/-- The chart map is injective as soon as the direction `y` leaves `L`. -/
theorem injective_grNeighborMap {L : Submodule F2 V} (b : L →ₗ[F2] F2) {y : V} (hy : y ∉ L) :
    Function.Injective (grNeighborMap L b y) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker, grNeighborMap_apply] at hv
  rcases f2_eq_zero_or_one (b v) with h | h
  · rw [h, zero_smul, add_zero] at hv
    exact Subtype.ext hv
  · refine absurd ?_ hy
    rw [h, one_smul] at hv
    have hyv : y = -(v : V) := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact hv
    rw [hyv]
    exact Submodule.neg_mem _ v.2

/-- The neighbour has the same dimension as `L`. -/
theorem finrank_grNeighborSubmodule [Finite V] {L : Submodule F2 V} (b : L →ₗ[F2] F2) {y : V}
    (hy : y ∉ L) :
    Module.finrank F2 (grNeighborSubmodule L b y) = Module.finrank F2 L :=
  LinearMap.finrank_range_of_inj (injective_grNeighborMap b hy)

/-- The neighbour of a Grassmann vertex, as a Grassmann vertex. -/
def grNeighborVertex [Finite V] (L : GrVertex ell V)
    (b : (L : Submodule F2 V) →ₗ[F2] F2) {y : V} (hy : y ∉ (L : Submodule F2 V)) :
    GrVertex ell V :=
  ⟨grNeighborSubmodule (L : Submodule F2 V) b y, by
    rw [finrank_grNeighborSubmodule b hy, L.2]⟩

@[simp] theorem grNeighborVertex_coe [Finite V] (L : GrVertex ell V)
    (b : (L : Submodule F2 V) →ₗ[F2] F2) {y : V} (hy : y ∉ (L : Submodule F2 V)) :
    ((grNeighborVertex L b hy : GrVertex ell V) : Submodule F2 V) =
      grNeighborSubmodule (L : Submodule F2 V) b y :=
  rfl

/-- **The intersection of `L` with its neighbour is the kernel of `b`.**  This is the
identification `T = ker b` between the paper's random hyperplane and the chart. -/
theorem inf_grNeighborSubmodule_eq_ker {L : Submodule F2 V} (b : L →ₗ[F2] F2) {y : V}
    (hy : y ∉ L) :
    L ⊓ grNeighborSubmodule L b y = Submodule.map L.subtype (LinearMap.ker b) := by
  ext w
  rw [Submodule.mem_inf, Submodule.mem_map]
  constructor
  · rintro ⟨hwL, v, rfl⟩
    rw [grNeighborMap_apply] at hwL
    have hbv : b v = 0 := by
      rcases f2_eq_zero_or_one (b v) with h | h
      · exact h
      · refine absurd ?_ hy
        rw [h, one_smul] at hwL
        have : y = ((v : V) + y) - (v : V) := by abel
        rw [this]
        exact Submodule.sub_mem _ hwL v.2
    exact ⟨v, LinearMap.mem_ker.2 hbv, by simp [hbv]⟩
  · rintro ⟨v, hv, rfl⟩
    have hbv : b v = 0 := LinearMap.mem_ker.1 hv
    exact ⟨v.2, ⟨v, by simp [hbv]⟩⟩

/-- A nonzero functional produces an edge of the Grassmann graph. -/
theorem adjacent_grNeighborVertex [Finite V] (L : GrVertex ell V)
    {b : (L : Submodule F2 V) →ₗ[F2] F2} (hb : b ≠ 0) {y : V} (hy : y ∉ (L : Submodule F2 V)) :
    GrVertex.Adjacent L (grNeighborVertex L b hy) := by
  have hk := finrank_ker_add_one hb
  rw [L.2] at hk
  show Module.finrank F2 _ = ell - 1
  rw [grNeighborVertex_coe, inf_grNeighborSubmodule_eq_ker b hy,
    Submodule.finrank_map_subtype_eq]
  omega

/-! ## Interval membership through the chart

These are the two conditions of the paper's Definition 1.6 sampler: `A ⊆ L'` is
governed by the hyperplane, `L' ⊆ B` by the point.
-/

/-- For `A ≤ L`, the neighbour contains `A` exactly when `b` annihilates `A`. -/
theorem le_grNeighborSubmodule_iff {L : Submodule F2 V} (b : L →ₗ[F2] F2) {y : V}
    (hy : y ∉ L) {A : Submodule F2 V} (hA : A ≤ L) :
    A ≤ grNeighborSubmodule L b y ↔ A ≤ Submodule.map L.subtype (LinearMap.ker b) := by
  rw [← inf_grNeighborSubmodule_eq_ker b hy, le_inf_iff]
  exact ⟨fun h => ⟨hA, h⟩, fun h => h.2⟩

/-- For `L ≤ B` and `b ≠ 0`, the neighbour sits inside `B` exactly when `y ∈ B`. -/
theorem grNeighborSubmodule_le_iff {L : Submodule F2 V} {b : L →ₗ[F2] F2} (hb : b ≠ 0) {y : V}
    {B : Submodule F2 V} (hB : L ≤ B) :
    grNeighborSubmodule L b y ≤ B ↔ y ∈ B := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := exists_apply_eq_one_of_ne_zero hb
    have hmem : (v : V) + b v • y ∈ grNeighborSubmodule L b y := ⟨v, rfl⟩
    rw [hv, one_smul] at hmem
    have h1 : (v : V) + y ∈ B := h hmem
    have h2 : (v : V) ∈ B := hB v.2
    have hsub : y = ((v : V) + y) - (v : V) := by abel
    rw [hsub]
    exact Submodule.sub_mem _ h1 h2
  · intro hyB
    rintro w ⟨v, rfl⟩
    exact Submodule.add_mem _ (hB v.2) (Submodule.smul_mem _ _ hyB)

end Grassmann
