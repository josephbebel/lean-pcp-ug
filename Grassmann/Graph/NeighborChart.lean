import Grassmann.Graph.Hyperplane

/-!
# The neighbour chart of a Grassmann vertex

Khot, Minzer and Safra (*Pseudorandom sets in Grassmann graph have near-perfect expansion*, ECCC
TR18-006, Definition 1.5) sample a neighbour of `L ∈ Gr_{k,ℓ}` by choosing a uniformly random
hyperplane `T ⊆ L` and a uniformly random point `x ∈ F₂^k \ L`, and setting
`L' = T ⊕ Span(x)`.  Here this is the chart `GrChart L`: pairs `(b, y)` with `b` a nonzero
functional on `L` and `y ∉ L`, producing `grNeighborSubmodule L b y = ker b ⊕ Span(y)`.

The chart is a uniform cover of the neighbourhood: every neighbour of `L` is hit, and each is hit
by exactly `2 ^ (ell - 1)` pairs (`card_filter_grChart_eq`), namely the unique nonzero `b` with
`ker b = L ⊓ L'` together with each of the `2 ^ ell - 2 ^ (ell - 1)` points of `(v₀ + L') \ L`.
Hence the pushforward of the uniform measure on charts is the uniform measure on neighbours
(`sum_grChart_eq`, `sum_hyperplane_point_eq`), which is the sampler the paper uses.
-/

noncomputable section

namespace Grassmann

open Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

section Chart

variable [Finite V]

/-- A chart for the neighbourhood of `L`: a nonzero functional on `L` together with a
point outside `L`.  These are the paper's pairs `(T, x)`. -/
def GrChart (L : GrVertex ell V) : Type u :=
  { p : ((L : Submodule F2 V) →ₗ[F2] F2) × V //
      p.1 ≠ 0 ∧ p.2 ∉ (L : Submodule F2 V) }

namespace GrChart

variable {L : GrVertex ell V}

instance instFinite : Finite (GrChart L) := by
  unfold GrChart
  infer_instance

instance instFintype : Fintype (GrChart L) := Fintype.ofFinite _

instance instDecidableEq : DecidableEq (GrChart L) := by
  classical
  exact fun _ _ => inferInstance

/-- The functional part of a chart. -/
def beta (p : GrChart L) : (L : Submodule F2 V) →ₗ[F2] F2 := p.1.1

/-- The point part of a chart. -/
def point (p : GrChart L) : V := p.1.2

omit [Finite V] in
theorem beta_ne_zero (p : GrChart L) : p.beta ≠ 0 := p.2.1

omit [Finite V] in
theorem point_notMem (p : GrChart L) : p.point ∉ (L : Submodule F2 V) := p.2.2

/-- The neighbour of `L` determined by a chart. -/
def vertex (p : GrChart L) : GrVertex ell V :=
  grNeighborVertex L p.beta p.point_notMem

theorem adjacent_vertex (p : GrChart L) : GrVertex.Adjacent L p.vertex :=
  adjacent_grNeighborVertex L p.beta_ne_zero p.point_notMem

end GrChart

end Chart

section Counting

variable [Fintype V] [DecidableEq V]

/-! ## Surjectivity and the fibre count -/

omit [DecidableEq V] in
/-- A neighbour is not contained in `L`, so it supplies a point outside `L`. -/
theorem exists_mem_notMem_of_adjacent {L L' : GrVertex ell V} (hell : 0 < ell)
    (h : GrVertex.Adjacent L L') :
    ∃ x, x ∈ (L' : Submodule F2 V) ∧ x ∉ (L : Submodule F2 V) := by
  by_contra hcon
  have hle : (L' : Submodule F2 V) ≤ (L : Submodule F2 V) := fun x hx => by
    by_contra hx'
    exact hcon ⟨x, hx, hx'⟩
  have heq : (L' : Submodule F2 V) = (L : Submodule F2 V) :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [L.2, L'.2])
  rw [GrVertex.Adjacent, heq, inf_idem, L.2] at h
  omega

omit [Fintype V] [DecidableEq V] in
/-- The restriction of `L ⊓ L'` to `L` is a hyperplane of `L`. -/
theorem finrank_comap_inf_add_one {L L' : GrVertex ell V} (hell : 0 < ell)
    (h : GrVertex.Adjacent L L') :
    Module.finrank F2
        (((L : Submodule F2 V) ⊓ (L' : Submodule F2 V)).comap
          (L : Submodule F2 V).subtype) + 1 =
      Module.finrank F2 (L : Submodule F2 V) := by
  rw [LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe
    (inf_le_left : (L : Submodule F2 V) ⊓ (L' : Submodule F2 V) ≤ (L : Submodule F2 V))), L.2]
  rw [GrVertex.Adjacent] at h
  omega

omit [DecidableEq V] in
/-- **Every neighbour is charted.**  Given an edge `(L, L')`, the unique nonzero `b`
with `ker b = L ⊓ L'` together with a suitable point outside `L` produces `L'`. -/
theorem exists_grChart_of_adjacent {L L' : GrVertex ell V} (hell : 0 < ell)
    (h : GrVertex.Adjacent L L') : ∃ p : GrChart L, p.vertex = L' := by
  obtain ⟨b, hb, hbker⟩ :=
    exists_ker_eq_of_finrank_add_one (finrank_comap_inf_add_one hell h)
  obtain ⟨v0, hv0⟩ := exists_apply_eq_one_of_ne_zero hb
  obtain ⟨x, hxL', hxL⟩ := exists_mem_notMem_of_adjacent hell h
  have hshift : ∀ w : V, (v0 : V) + ((v0 : V) + w) = w := fun w => by
    rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
  have hy : (v0 : V) + x ∉ (L : Submodule F2 V) := by
    intro hmem
    exact hxL (by
      rw [← hshift x]
      exact Submodule.add_mem _ v0.2 hmem)
  refine ⟨⟨(b, (v0 : V) + x), hb, hy⟩, GrVertex.ext ?_⟩
  show grNeighborSubmodule (L : Submodule F2 V) b ((v0 : V) + x) = (L' : Submodule F2 V)
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [grNeighborSubmodule_eq_ker_sup_span b hv0]
    refine sup_le ?_ ?_
    · rw [hbker, Submodule.map_comap_subtype]
      exact le_trans inf_le_right inf_le_right
    · rw [Submodule.span_le, Set.singleton_subset_iff, hshift]
      exact hxL'
  · rw [finrank_grNeighborSubmodule b hy, L.2, L'.2]

omit [DecidableEq V] in
/-- **The functional is determined by the neighbour.** -/
theorem grChart_beta_unique {L : GrVertex ell V} {p q : GrChart L}
    (h : p.vertex = q.vertex) : p.beta = q.beta := by
  refine eq_of_ker_eq_ker p.beta_ne_zero ?_
  refine Submodule.map_injective_of_injective
    (Submodule.injective_subtype (L : Submodule F2 V)) ?_
  rw [← inf_grNeighborSubmodule_eq_ker p.beta p.point_notMem,
    ← inf_grNeighborSubmodule_eq_ker q.beta q.point_notMem]
  exact congrArg (fun M : GrVertex ell V => (L : Submodule F2 V) ⊓ (M : Submodule F2 V)) h

/-! ### Counting points of a submodule -/

open Boolean
omit [DecidableEq V] in
open Classical in
/-- A subspace of `V` has `2 ^ finrank` points. -/
theorem card_filter_mem_submodule (M : Submodule F2 V) :
    (Finset.univ.filter fun w : V => w ∈ M).card = 2 ^ Module.finrank F2 M := by
  rw [← card_eq_two_pow_finrank (W := M), Nat.card_eq_fintype_card, Fintype.card_subtype]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- The points of `M` outside `N` number `2 ^ dim M - 2 ^ dim (M ⊓ N)`. -/
theorem card_filter_mem_notMem (M N : Submodule F2 V) :
    (Finset.univ.filter fun w : V => w ∈ M ∧ w ∉ N).card =
      2 ^ Module.finrank F2 M - 2 ^ Module.finrank F2 ((M ⊓ N : Submodule F2 V)) := by
  have hsplit :
      ((Finset.univ.filter fun w : V => w ∈ M).filter fun w : V => w ∈ N).card +
        ((Finset.univ.filter fun w : V => w ∈ M).filter fun w : V => w ∉ N).card =
        (Finset.univ.filter fun w : V => w ∈ M).card :=
    Finset.card_filter_add_card_filter_not _
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have hinf : (Finset.univ.filter fun w : V => w ∈ M ∧ w ∈ N) =
      Finset.univ.filter fun w : V => w ∈ (M ⊓ N : Submodule F2 V) := by
    apply Finset.filter_congr
    intro w _
    simp [Submodule.mem_inf]
  rw [hinf, card_filter_mem_submodule, card_filter_mem_submodule] at hsplit
  omega

/-! ### The point fibre over a fixed neighbour -/

omit [DecidableEq V] in
/-- With `b v₀ = 1`, the chart `(b, y)` produces `L'` exactly when `v₀ + y ∈ L'`. -/
theorem grNeighborVertex_eq_iff {L L' : GrVertex ell V}
    {b : (L : Submodule F2 V) →ₗ[F2] F2}
    (hker : Submodule.map (L : Submodule F2 V).subtype (LinearMap.ker b) =
      ((L : Submodule F2 V) ⊓ (L' : Submodule F2 V) : Submodule F2 V))
    {v0 : (L : Submodule F2 V)} (hv0 : b v0 = 1) {y : V} (hy : y ∉ (L : Submodule F2 V)) :
    grNeighborVertex L b hy = L' ↔ (v0 : V) + y ∈ (L' : Submodule F2 V) := by
  constructor
  · intro heq
    have hmem : (v0 : V) + y ∈ grNeighborSubmodule (L : Submodule F2 V) b y := by
      rw [grNeighborSubmodule_eq_ker_sup_span b hv0]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    rw [show grNeighborSubmodule (L : Submodule F2 V) b y =
      ((grNeighborVertex L b hy : GrVertex ell V) : Submodule F2 V) from rfl, heq] at hmem
    exact hmem
  · intro hmem
    refine GrVertex.ext (Submodule.eq_of_le_of_finrank_eq ?_ ?_)
    · rw [grNeighborVertex_coe, grNeighborSubmodule_eq_ker_sup_span b hv0]
      refine sup_le ?_ ?_
      · rw [hker]
        exact inf_le_right
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact hmem
    · rw [grNeighborVertex_coe, finrank_grNeighborSubmodule b hy, L.2, L'.2]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- The set of points that, paired with a *fixed* nonzero `b`, produce a given neighbour
is a coset of `L'` minus `L`.  Its size is `2 ^ ell - 2 ^ (ell - 1)`. -/
theorem card_point_fiber_eq {L L' : GrVertex ell V}
    (h : GrVertex.Adjacent L L') {b : (L : Submodule F2 V) →ₗ[F2] F2} (hb : b ≠ 0)
    (hker : Submodule.map (L : Submodule F2 V).subtype (LinearMap.ker b) =
      ((L : Submodule F2 V) ⊓ (L' : Submodule F2 V) : Submodule F2 V)) :
    (Finset.univ.filter fun y : V =>
        ∃ hy : y ∉ (L : Submodule F2 V), grNeighborVertex L b hy = L').card =
      2 ^ ell - 2 ^ (ell - 1) := by
  obtain ⟨v0, hv0⟩ := exists_apply_eq_one_of_ne_zero hb
  have hshift : ∀ w : V, (v0 : V) + ((v0 : V) + w) = w := fun w => by
    rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
  have hnotMem : ∀ w : V, ((v0 : V) + w ∉ (L : Submodule F2 V)) ↔ w ∉ (L : Submodule F2 V) := by
    intro w
    refine not_congr ⟨fun hw => ?_, fun hw => ?_⟩
    · rw [← hshift w]
      exact Submodule.add_mem _ v0.2 hw
    · exact Submodule.add_mem _ v0.2 hw
  -- Rewrite the fibre as `{y | y ∉ L ∧ v₀ + y ∈ L'}`.
  have hfilter : (Finset.univ.filter fun y : V =>
      ∃ hy : y ∉ (L : Submodule F2 V), grNeighborVertex L b hy = L') =
      Finset.univ.filter fun y : V =>
        y ∉ (L : Submodule F2 V) ∧ (v0 : V) + y ∈ (L' : Submodule F2 V) := by
    apply Finset.filter_congr
    intro y _
    constructor
    · rintro ⟨hy, heq⟩
      exact ⟨hy, (grNeighborVertex_eq_iff hker hv0 hy).1 heq⟩
    · rintro ⟨hy, hmem⟩
      exact ⟨hy, (grNeighborVertex_eq_iff hker hv0 hy).2 hmem⟩
  -- Translate by `v₀` to land on `{w | w ∈ L' ∧ w ∉ L}`.
  have htrans : (Finset.univ.filter fun y : V =>
      y ∉ (L : Submodule F2 V) ∧ (v0 : V) + y ∈ (L' : Submodule F2 V)).card =
      (Finset.univ.filter fun w : V =>
        w ∈ (L' : Submodule F2 V) ∧ w ∉ (L : Submodule F2 V)).card := by
    refine Finset.card_nbij' (fun y => (v0 : V) + y) (fun w => (v0 : V) + w) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨hy.2, (hnotMem y).2 hy.1⟩
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      refine ⟨(hnotMem w).2 hw.2, ?_⟩
      rw [hshift]
      exact hw.1
    · intro y _
      exact hshift y
    · intro w _
      exact hshift w
  have hinf : Module.finrank F2
      (((L' : Submodule F2 V) ⊓ (L : Submodule F2 V) : Submodule F2 V)) = ell - 1 := by
    rw [inf_comm]
    exact h
  rw [hfilter, htrans, card_filter_mem_notMem, hinf, L'.2]

open Boolean
open Classical in
omit [DecidableEq V] in
/-- **The chart is a uniform `2 ^ (ell - 1)`-fold cover of the neighbourhood.** -/
theorem card_filter_grChart_eq {L L' : GrVertex ell V}
    (hell : 0 < ell) (h : GrVertex.Adjacent L L') :
    (Finset.univ.filter fun p : GrChart L => p.vertex = L').card = 2 ^ (ell - 1) := by
  obtain ⟨p0, hp0⟩ := exists_grChart_of_adjacent hell h
  have hker : Submodule.map (L : Submodule F2 V).subtype (LinearMap.ker p0.beta) =
      ((L : Submodule F2 V) ⊓ (L' : Submodule F2 V) : Submodule F2 V) := by
    rw [← inf_grNeighborSubmodule_eq_ker p0.beta p0.point_notMem]
    exact congrArg (fun M : GrVertex ell V => (L : Submodule F2 V) ⊓ (M : Submodule F2 V)) hp0
  have hcount := card_point_fiber_eq h p0.beta_ne_zero hker
  have hpow : 2 ^ ell - 2 ^ (ell - 1) = 2 ^ (ell - 1) := by
    obtain ⟨t, rfl⟩ : ∃ t, ell = t + 1 := ⟨ell - 1, by omega⟩
    have hst : (t + 1) - 1 = t := by omega
    rw [hst, pow_succ]
    omega
  rw [hpow] at hcount
  rw [← hcount]
  refine Finset.card_bij (fun p _ => p.point) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp
    have hbeta : p.beta = p0.beta := grChart_beta_unique (hp.2.trans hp0.symm)
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, p.point_notMem, ?_⟩
    rw [← hbeta]
    exact hp.2
  · intro p hp q hq hpq
    rw [Finset.mem_filter] at hp hq
    have hbeta : p.beta = q.beta := grChart_beta_unique (hp.2.trans hq.2.symm)
    exact Subtype.ext (Prod.ext hbeta hpq)
  · intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨hyL, hyeq⟩ := hy.2
    exact ⟨⟨(p0.beta, y), p0.beta_ne_zero, hyL⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hyeq⟩, rfl⟩

/-! ## Sampler uniformity -/

omit [DecidableEq V] in
/-- **The sampler is uniform on neighbours.**  Summing any weight over the charts of `L`
is `2 ^ (ell - 1)` times the sum over the neighbours of `L`. -/
theorem sum_grChart_eq (hell : 0 < ell) (L : GrVertex ell V)
    (f : GrVertex ell V → ℝ) :
    ∑ p : GrChart L, f p.vertex =
      (2 : ℝ) ^ (ell - 1) *
        ∑ L' ∈ Finset.univ.filter (GrVertex.Adjacent L), f L' := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun p : GrChart L => p.vertex)
    (t := Finset.univ.filter (GrVertex.Adjacent L))
    (f := fun p : GrChart L => f p.vertex)
    (fun p _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, p.adjacent_vertex⟩),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun L' hL' => ?_
  have hadj : GrVertex.Adjacent L L' := (Finset.mem_filter.1 hL').2
  rw [Finset.sum_congr rfl fun p hp => congrArg f (Finset.mem_filter.1 hp).2,
    Finset.sum_const, card_filter_grChart_eq hell hadj, nsmul_eq_mul, Nat.cast_pow]
  norm_num

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **TR18-006 Definition 1.5, in the paper's form.**  Summing a weight over the
hyperplanes `T = ker b` of `L` and the points `x = y` outside `L` (the paper's
`L' = T ⊕ Span(x)` sampler) gives `2 ^ (ell - 1)` times the sum over the neighbours. -/
theorem sum_hyperplane_point_eq (hell : 0 < ell)
    (L : GrVertex ell V) (g : Submodule F2 V → ℝ) :
    ∑ b : (L : Submodule F2 V) →ₗ[F2] F2, ∑ y : V,
        (if b ≠ 0 ∧ y ∉ (L : Submodule F2 V) then
          g (grNeighborSubmodule (L : Submodule F2 V) b y) else 0) =
      (2 : ℝ) ^ (ell - 1) *
        ∑ L' ∈ Finset.univ.filter (GrVertex.Adjacent L), g (L' : Submodule F2 V) := by
  classical
  have hprod : ∑ q : ((L : Submodule F2 V) →ₗ[F2] F2) × V,
      (if q.1 ≠ 0 ∧ q.2 ∉ (L : Submodule F2 V) then
        g (grNeighborSubmodule (L : Submodule F2 V) q.1 q.2) else 0) =
      ∑ b : (L : Submodule F2 V) →ₗ[F2] F2, ∑ y : V,
        (if b ≠ 0 ∧ y ∉ (L : Submodule F2 V) then
          g (grNeighborSubmodule (L : Submodule F2 V) b y) else 0) :=
    Fintype.sum_prod_type _
  rw [← sum_grChart_eq hell L (fun L' => g (L' : Submodule F2 V)), ← hprod,
    ← Finset.sum_filter,
    Finset.sum_subtype
      (p := fun q : ((L : Submodule F2 V) →ₗ[F2] F2) × V =>
        q.1 ≠ 0 ∧ q.2 ∉ (L : Submodule F2 V))
      _ (fun q => by simp)
      (fun q => g (grNeighborSubmodule (L : Submodule F2 V) q.1 q.2))]
  rfl

end Counting

end Grassmann
