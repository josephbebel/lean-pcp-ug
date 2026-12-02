import PCP.MRLowDegree.Section4.AffineFlatAlgebra
import PCP.MRLowDegree.DimensionInduction.HyperplaneRestriction
import PCP.MRLowDegree.Section4.DirectionMeet

/-!
# Moshkovitz–Raz §4: frames, carriers and the uniformity propositions

This file develops the incidence geometry of represented affine flats used by the §4
uniformity propositions (Propositions 4.1, 4.2, 4.3, 4.6) of Moshkovitz–Raz, *Sub-constant
error low degree test of almost-linear size*.  The represented flat `SubfieldAffineFlat` is
defined in `PCP.MRLowDegree.Section4.Flats`; its `K`-linear direction submodule
`directionSubmodule` in `PCP.MRLowDegree.DimensionInduction.HyperplaneRestriction`.

## Frames and carriers

A represented flat is a *frame* `(base, direction)`; the geometric object is its
`carrier` (point set).  Distinct frames can represent the same carrier (the §4
multiplicity `T(k)`).  Two facts drive the file:

* A carrier is `base + directionCarrier`, where `directionCarrier` is the
  `F`-span of the `k` embedded direction vectors
  (`carrier_eq_base_add_directionFSubmodule`).
* The `F`-direction submodule is the scalar extension of the `K`-linear
  `directionSubmodule` (`directionFSubmodule_eq_span_image_directionSubmodule`).

## Main results

* `relative_surjective`, `relativeEquiv`: Proposition 4.3, the relative-representation
  bijection between coordinate flats in `F^k` and represented `k'`-flats contained in `s`.
* `exists_frameMultiplicity_const`: Proposition 4.1, every `k`-flat has the same number of
  frames.
* `exists_subflatCount_const`: Proposition 4.2, every `k`-flat contains the same number of
  `k'`-frames.
* `exists_intersection_flat`: Proposition 4.6, a nonempty intersection of two represented flats
  is the carrier of a represented flat.
* `exists_frameMultiplicity_le_average`: the elementary bound `|P| · (|V| / |P|) ≤ |V|`.

Proposition 4.4 is proved in `PCP.MRLowDegree.Section4.SuperFlatCount`.
-/

namespace PCP.MRLowDegree
section

open scoped BigOperators

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace SubfieldAffineFlat

variable {k k' m : ℕ}

/-! ## The `F`-direction submodule and the carrier↔frame correspondence

These lemmas identify `directionCarrier` (the set `Set.range directionVector`)
with an `F`-submodule, and show the carrier is its translate by the base point.
-/

/-- The `F`-linear span of the embedded direction frame. -/
def directionFSubmodule (s : SubfieldAffineFlat K F k m) : Submodule F (Fin m → F) :=
  Submodule.span F (Set.range fun i : Fin k =>
    embeddedSubfieldVector (K := K) (F := F) (s.direction i))

/-- A direction vector of the flat is the `F`-coordinate combination of the
embedded direction frame. -/
theorem directionVector_eq_sum (s : SubfieldAffineFlat K F k m) (a : Fin k → F) :
    s.directionVector a =
      ∑ i : Fin k, a i • embeddedSubfieldVector (K := K) (F := F) (s.direction i) := by
  ext j
  simp [directionVector, subfieldCoordinateCombination, embeddedSubfieldVector,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The `F`-direction carrier is exactly the underlying set of the `F`-direction
submodule. -/
theorem directionCarrier_eq_coe_directionFSubmodule
    (s : SubfieldAffineFlat K F k m) :
    s.directionCarrier = (s.directionFSubmodule : Set (Fin m → F)) := by
  ext v
  constructor
  · rintro ⟨a, rfl⟩
    rw [directionVector_eq_sum]
    refine Submodule.sum_mem _ ?_
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro hv
    -- membership in the span: rewrite via the `Fintype` span representation
    rw [SetLike.mem_coe, directionFSubmodule,
      Submodule.mem_span_range_iff_exists_fun] at hv
    rcases hv with ⟨a, ha⟩
    exact ⟨a, by rw [directionVector_eq_sum]; exact ha⟩

/-- The carrier of a represented flat is the translate of its `F`-direction
submodule by the base point. -/
theorem carrier_eq_base_add_directionFSubmodule
    (s : SubfieldAffineFlat K F k m) :
    s.carrier = (fun v => s.base + v) '' (s.directionFSubmodule : Set (Fin m → F)) := by
  rw [carrier_eq_base_add_directionCarrier, directionCarrier_eq_coe_directionFSubmodule]

/-- The underlying set of the `F`-direction submodule is the image of the
coordinate space under `directionVector` (i.e. the direction carrier presented
as a `directionVector`-image). -/
theorem coe_directionFSubmodule_eq_range_directionVector
    (s : SubfieldAffineFlat K F k m) :
    (s.directionFSubmodule : Set (Fin m → F)) =
      s.directionVector '' (Set.univ : Set (Fin k → F)) := by
  ext v
  rw [← directionCarrier_eq_coe_directionFSubmodule]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, Set.mem_univ _, rfl⟩
  · rintro ⟨a, _, rfl⟩; exact ⟨a, rfl⟩

/-! ## Embedding the `K`-direction submodule into the `F`-direction submodule

The `K`-linear `embeddedSubfieldVector` map sends the `K`-direction submodule
`directionSubmodule s` (a `K`-submodule of `Fin m → K`) onto a spanning set of
the `F`-direction submodule `directionFSubmodule s`.  This lets us phrase the
intersection-flat argument (Prop 4.6) over `K`-submodules and pass back to the
`F`-carrier.
-/

/-- The coordinatewise embedding `K^m → F^m` as a `K`-linear map (with `F`
viewed as a `K`-module along the algebra structure). -/
def embeddedSubfieldVectorₗ (K F : Type*) [Field K] [Field F] [Algebra K F] (m : ℕ) :
    (Fin m → K) →ₗ[K] (Fin m → F) where
  toFun := embeddedSubfieldVector (K := K) (F := F)
  map_add' := embeddedSubfieldVector_add (K := K) (F := F)
  map_smul' c x := by
    ext j
    simp [embeddedSubfieldVector, Algebra.smul_def]

@[simp]
theorem embeddedSubfieldVectorₗ_apply (x : Fin m → K) :
    embeddedSubfieldVectorₗ K F m x = embeddedSubfieldVector (K := K) (F := F) x :=
  rfl

/-- The `F`-direction submodule is the `F`-span of the image of the `K`-direction
submodule under the coordinate embedding. -/
theorem directionFSubmodule_eq_span_image_directionSubmodule
    (s : SubfieldAffineFlat K F k m) :
    s.directionFSubmodule =
      Submodule.span F
        (embeddedSubfieldVector (K := K) (F := F) '' (s.directionSubmodule : Set (Fin m → K))) := by
  apply le_antisymm
  · -- `directionFSubmodule = span_F (range (embed ∘ direction))`; each generator
    -- `embed (direction i)` lies in the image because `direction i ∈ directionSubmodule`.
    rw [directionFSubmodule, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    exact ⟨s.direction i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  · -- The image of `directionSubmodule` lands in `directionFSubmodule`.
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe]
    -- `u ∈ span_K (range direction)`; transport membership through the embedding by
    -- `K`-span induction: every generator `direction i` embeds into `directionFSubmodule`.
    rw [directionSubmodule] at hu
    induction hu using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => rw [embeddedSubfieldVector_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
        rw [embeddedSubfieldVector_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha =>
        rw [embeddedSubfieldVector_smul]
        exact Submodule.smul_mem _ (algebraMap K F c) ha

/-! ## Carrier-equality criterion

Two frames represent the same carrier iff their direction `F`-submodules agree
and their base points lie in the same coset.  This is the structural skeleton
behind Prop 4.1 (frame multiplicity).
-/

/-- Two frames of the same dimension `k` that represent the same carrier have the same
`F`-direction submodule. -/
theorem directionFSubmodule_eq_of_carrier_eq
    (s t : SubfieldAffineFlat K F k m) (h : s.carrier = t.carrier) :
    s.directionFSubmodule = t.directionFSubmodule := by
  apply le_antisymm
  · intro v hv
    rw [← SetLike.mem_coe, ← directionCarrier_eq_coe_directionFSubmodule] at hv ⊢
    rcases hv with ⟨a, rfl⟩
    -- s.point a and s.base lie in s.carrier = t.carrier
    have hpa : s.point a ∈ t.carrier := by rw [← h]; exact s.point_mem_carrier a
    have hpb : s.base ∈ t.carrier := by rw [← h]; exact s.base_mem_carrier
    have := t.sub_mem_directionCarrier_of_mem_carrier hpa hpb
    rwa [s.point_sub_base] at this
  · intro v hv
    rw [← SetLike.mem_coe, ← directionCarrier_eq_coe_directionFSubmodule] at hv ⊢
    rcases hv with ⟨a, rfl⟩
    have hpa : t.point a ∈ s.carrier := by rw [h]; exact t.point_mem_carrier a
    have hpb : t.base ∈ s.carrier := by rw [h]; exact t.base_mem_carrier
    have := s.sub_mem_directionCarrier_of_mem_carrier hpa hpb
    rwa [t.point_sub_base] at this

/-! ## Prop 4.3 — the relative-representation map

The central fact of §4 (Prop 4.3) is the *relative
representation* bijection: for `s = affine(z; y₁…y_k)` and `k' ≤ k` (here the
ambient-dimension constraint is encoded by the coordinate flat living over
`F^k`), the map `r ↦ relative s r` is a bijection from coordinate flats
`SubfieldAffineFlat K F k' k` onto represented `k'`-flats `r'` with
`affine(r') ⊆ s`.  Injectivity is `K`-linear independence of the `y_i`
(`relativeDirection_injective`); surjectivity is the coordinate-recovery +
`K`-rationality argument.
-/

/-- The relative direction frame as a `K`-linear combination of the ambient
direction frame: `relativeDirection s r i = ∑ t, r.direction i t • s.direction t`. -/
theorem relativeDirection_eq_sum
    (s : SubfieldAffineFlat K F k m) (r : SubfieldAffineFlat K F k' k) (i : Fin k') :
    relativeDirection s r i = ∑ t : Fin k, r.direction i t • s.direction t := by
  ext j
  simp [relativeDirection, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Since the ambient direction frame `s.direction` is `K`-linearly independent,
the relative direction frame determines the coordinate-flat direction frame.
This is the injectivity step for the relative-representation map. -/
theorem relativeDirection_injective
    (s : SubfieldAffineFlat K F k m) (r₁ r₂ : SubfieldAffineFlat K F k' k)
    (h : relativeDirection s r₁ = relativeDirection s r₂) : r₁.direction = r₂.direction := by
  have hli := s.direction_linearIndependent
  rw [Fintype.linearIndependent_iff] at hli
  funext i t
  have hi : (∑ t : Fin k, r₁.direction i t • s.direction t)
      = ∑ t : Fin k, r₂.direction i t • s.direction t := by
    have hci := congrFun h i
    rwa [relativeDirection_eq_sum, relativeDirection_eq_sum] at hci
  have hzero : ∑ t : Fin k, (r₁.direction i t - r₂.direction i t) • s.direction t = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]; rw [hi]; abel
  exact sub_eq_zero.mp (hli (fun t => r₁.direction i t - r₂.direction i t) hzero t)

/-- The relative-representation map `r ↦ relative s r` is injective on coordinate
flats.  Distinct coordinate flats give distinct represented flats:
base injectivity comes from `point_injective`, direction injectivity from
`relativeDirection_injective`. -/
theorem relative_injective (s : SubfieldAffineFlat K F k m) :
    Function.Injective (fun r : SubfieldAffineFlat K F k' k => relative s r) := by
  intro r₁ r₂ h
  have hbase : s.point r₁.base = s.point r₂.base := congrArg SubfieldAffineFlat.base h
  have hdir : relativeDirection s r₁ = relativeDirection s r₂ :=
    congrArg SubfieldAffineFlat.direction h
  have hbase' : r₁.base = r₂.base := s.point_injective hbase
  have hdir' : r₁.direction = r₂.direction := relativeDirection_injective s r₁ r₂ hdir
  cases r₁; cases r₂
  simp only at hbase' hdir'
  subst hbase'; subst hdir'; rfl

/-- Each embedded direction vector of a flat lies in its own direction carrier:
`embeddedSubfieldVector (r.direction i) = r.directionVector (Pi.single i 1)`. -/
theorem embeddedSubfieldVector_direction_mem_directionCarrier
    (r : SubfieldAffineFlat K F k' m) (i : Fin k') :
    embeddedSubfieldVector (K := K) (F := F) (r.direction i) ∈ r.directionCarrier := by
  classical
  refine ⟨Pi.single i (1 : F), ?_⟩
  rw [directionVector_eq_sum]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Step 2 (membership).**  For a sub-flat `r'` of `s`, each embedded direction
vector `embeddedSubfieldVector (r'.direction i)` lies in `s.directionCarrier`.
The two carrier points `r'.point (Pi.single i 1)` and `r'.base` both lie in
`r'.carrier ⊆ s.carrier`, and their difference is the embedded direction. -/
theorem embeddedSubfieldVector_direction_mem_ambient_directionCarrier
    (s : SubfieldAffineFlat K F k m) (r' : SubfieldAffineFlat K F k' m)
    (hr' : r'.carrier ⊆ s.carrier) (i : Fin k') :
    embeddedSubfieldVector (K := K) (F := F) (r'.direction i) ∈ s.directionCarrier := by
  have hmem : embeddedSubfieldVector (K := K) (F := F) (r'.direction i) ∈ r'.directionCarrier :=
    embeddedSubfieldVector_direction_mem_directionCarrier r' i
  rcases hmem with ⟨a, ha⟩
  -- `embeddedSubfieldVector (r'.direction i) = r'.point a - r'.base`
  have hsub : embeddedSubfieldVector (K := K) (F := F) (r'.direction i) =
      r'.point a - r'.base := by rw [r'.point_sub_base]; exact ha.symm
  rw [hsub]
  exact s.sub_mem_directionCarrier_of_mem_carrier
    (hr' (r'.point_mem_carrier a)) (hr' r'.base_mem_carrier)

/-- **Step 3 (K-rationality).**  If an embedded subfield vector lies in the
direction carrier of `s`, then its `s`-coordinates are `K`-rational: there is a
`K`-coordinate vector `c` with `embeddedSubfieldVector w = s.directionVector
(algebraMap ∘ c)`.  This restates the base-change closure
`subfieldDirectionCoordinatesClosed`. -/
theorem exists_subfield_coords_of_embedded_mem_directionCarrier
    (s : SubfieldAffineFlat K F k m) {w : Fin m → K}
    (hw : embeddedSubfieldVector (K := K) (F := F) w ∈ s.directionCarrier) :
    ∃ c : Fin k → K, embeddedSubfieldVector (K := K) (F := F) w =
      s.directionVector (fun t => algebraMap K F (c t)) := by
  rcases hw with ⟨a, ha⟩
  obtain ⟨c, hc⟩ := s.subfieldDirectionCoordinatesClosed ha.symm
  refine ⟨c, ?_⟩
  rw [← ha, hc]

/-- Two represented flats with equal base and equal direction frame are equal
(the `independent` field is a `Prop`, so proof-irrelevant). -/
theorem eq_of_base_eq_direction_eq {s t : SubfieldAffineFlat K F k m}
    (hb : s.base = t.base) (hd : s.direction = t.direction) : s = t := by
  cases s; cases t
  simp only at hb hd
  subst hb; subst hd; rfl

/-- `s.directionVector` is `F`-homogeneous in its coordinate argument. -/
theorem directionVector_smul (s : SubfieldAffineFlat K F k m) (γ : F) (a : Fin k → F) :
    s.directionVector (γ • a) = γ • s.directionVector a := by
  ext j
  simp only [directionVector, subfieldCoordinateCombination, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- The coordinate vector `fun t => algebraMap (γ * c t)` is `algebraMap γ` scaled. -/
theorem embeddedCoords_mul_eq_smul (γ : K) (c : Fin k → K) :
    (fun t => algebraMap K F (γ * c t)) =
      algebraMap K F γ • (fun t => algebraMap K F (c t)) := by
  funext t
  simp [Pi.smul_apply, smul_eq_mul, map_mul]

/-- A finite sum of `directionVector`s of `K`-coordinate vectors that sum (in
`K`-coordinates) to a vanishing combination is zero. -/
theorem sum_directionVector_eq_zero_of_coords_sum_zero
    (s : SubfieldAffineFlat K F k m) {c : Fin k' → Fin k → K} {d : Fin k' → K}
    (hd : ∑ i : Fin k', d i • c i = 0) :
    ∑ i : Fin k', s.directionVector (fun t => algebraMap K F (d i * c i t)) = 0 := by
  have hsum_eq : ∑ i : Fin k', s.directionVector (fun t => algebraMap K F (d i * c i t)) =
      s.directionVector (fun t => ∑ i : Fin k', algebraMap K F (d i * c i t)) := by
    ext j
    simp only [directionVector, subfieldCoordinateCombination, Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hsum_eq]
  have hzero : (fun t => ∑ i : Fin k', algebraMap K F (d i * c i t)) = (0 : Fin k → F) := by
    funext t
    have hdt : ∑ i : Fin k', d i * c i t = 0 := by
      have := congrFun hd t
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    calc ∑ i : Fin k', algebraMap K F (d i * c i t)
        = algebraMap K F (∑ i : Fin k', d i * c i t) := by rw [map_sum]
      _ = algebraMap K F 0 := by rw [hdt]
      _ = 0 := by simp
  rw [hzero]
  simp

/-- **Step 4a (`K`-independence transfer).**  If for each `i` the embedded sub-flat
direction `embeddedSubfieldVector (w i)` equals the `s`-direction vector of the
embedded `K`-coordinates `c i`, and the embedded `w` are `F`-linearly independent,
then `c` is `K`-linearly independent. -/
theorem linearIndependent_K_of_recovered_coords
    (s : SubfieldAffineFlat K F k m) {w : Fin k' → Fin m → K} {c : Fin k' → Fin k → K}
    (hw : ∀ i, embeddedSubfieldVector (K := K) (F := F) (w i) =
      s.directionVector (fun t => algebraMap K F (c i t)))
    (hindep : LinearIndependent F (fun i : Fin k' =>
      embeddedSubfieldVector (K := K) (F := F) (w i))) :
    LinearIndependent K c := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro d hd
  -- From the `K`-relation `∑ i, d i • c i = 0`, build the embedded `F`-relation.
  rw [Fintype.linearIndependent_iff] at hindep
  have hFrel : ∑ i : Fin k', algebraMap K F (d i) •
      embeddedSubfieldVector (K := K) (F := F) (w i) = 0 := by
    -- Each term is the `directionVector` of the scaled `K`-coordinates.
    have hstep : ∀ i : Fin k', algebraMap K F (d i) •
        embeddedSubfieldVector (K := K) (F := F) (w i) =
        s.directionVector (fun t => algebraMap K F (d i * c i t)) := by
      intro i
      have harg : (fun t => algebraMap K F (d i * c i t)) =
          algebraMap K F (d i) • (fun t => algebraMap K F (c i t)) :=
        embeddedCoords_mul_eq_smul (d i) (c i)
      rw [hw i, harg, directionVector_smul]
    calc ∑ i : Fin k', algebraMap K F (d i) •
            embeddedSubfieldVector (K := K) (F := F) (w i)
        = ∑ i : Fin k', s.directionVector (fun t => algebraMap K F (d i * c i t)) :=
          Finset.sum_congr rfl (fun i _ => hstep i)
      _ = 0 := sum_directionVector_eq_zero_of_coords_sum_zero s hd
  intro i
  have hz : algebraMap K F (d i) = 0 := hindep (fun i => algebraMap K F (d i)) hFrel i
  have : algebraMap K F (d i) = algebraMap K F 0 := by rw [hz]; simp
  exact (algebraMap K F).injective this

/-- **Prop 4.3 surjectivity.**  Every represented `k'`-flat `r'`
whose carrier is contained in `s` is the relative image `relative s r` of a
unique coordinate flat `r : SubfieldAffineFlat K F k' k`.

This is the coordinate-recovery + `K`-rationality half of Prop 4.3:
a point `x ∈ r'.carrier ⊆ s.carrier` has unique `s`-coordinates,
and since the directions of `r'` lie in `H^m` and the `y_i` are `K`-rational, the
recovered coordinate directions land in `K^k`, giving a coordinate flat `r` with
`relative s r = r'`.  The Lean statement asserts existence. -/
theorem relative_surjective (s : SubfieldAffineFlat K F k m)
    (r' : SubfieldAffineFlat K F k' m) (hr' : r'.carrier ⊆ s.carrier) :
    ∃ r : SubfieldAffineFlat K F k' k, relative s r = r' := by
  classical
  -- Step 1: recover the base coordinates `a` of `r'.base` inside `s`.
  obtain ⟨a, ha⟩ := hr' r'.base_mem_carrier
  -- Steps 2+3: for each direction `i`, the embedded direction lands in
  -- `s.directionCarrier`, hence has `K`-rational `s`-coordinates `c i`.
  have hcoord : ∀ i : Fin k', ∃ c : Fin k → K,
      embeddedSubfieldVector (K := K) (F := F) (r'.direction i) =
        s.directionVector (fun t => algebraMap K F (c t)) := by
    intro i
    exact exists_subfield_coords_of_embedded_mem_directionCarrier s
      (embeddedSubfieldVector_direction_mem_ambient_directionCarrier s r' hr' i)
  choose c hc using hcoord
  -- Step 4a: `c` is `K`-linearly independent (transfer from `r'.independent`).
  have hindepK : LinearIndependent K c :=
    linearIndependent_K_of_recovered_coords s hc r'.independent
  -- Step 4: assemble the coordinate flat `r`.
  refine ⟨SubfieldAffineFlat.ofKIndependent a c hindepK, ?_⟩
  -- The recovered relative directions match `r'.direction`.
  have hdir : relativeDirection s (SubfieldAffineFlat.ofKIndependent a c hindepK) =
      r'.direction := by
    funext i
    apply embeddedSubfieldVector_injective (K := K) (F := F)
    rw [embeddedSubfieldVector_relativeDirection]
    exact (hc i).symm
  -- Assemble: `relative s r = r'` via base and direction equalities.
  apply eq_of_base_eq_direction_eq
  · show s.point a = r'.base
    exact ha
  · show relativeDirection s (SubfieldAffineFlat.ofKIndependent a c hindepK) = r'.direction
    exact hdir

/-- **Prop 4.3 (the relative-representation bijection).**  For `k' ≤ k`
the map `r ↦ relative s r` is a bijection from coordinate flats
`SubfieldAffineFlat K F k' k` onto the represented `k'`-flats contained in `s`.
Injectivity is `relative_injective`; surjectivity is `relative_surjective`. -/
noncomputable def relativeEquiv (s : SubfieldAffineFlat K F k m) :
    SubfieldAffineFlat K F k' k ≃ {r' : SubfieldAffineFlat K F k' m // r'.carrier ⊆ s.carrier} :=
  Equiv.ofBijective
    (fun r => ⟨relative s r, relative_carrier_subset s r⟩)
    ⟨fun r₁ r₂ h => relative_injective s (Subtype.ext_iff.mp h),
     fun ⟨r', hr'⟩ => by
       obtain ⟨r, hr⟩ := relative_surjective s r' hr'
       exact ⟨r, Subtype.ext hr⟩⟩

/-! ## Prop 4.1 — frame multiplicity uniformity

For every `k`, every flat is represented by the same number `T(k)` of frames:
there is `T(k)` with `∀ s, card {r // r.carrier = s.carrier} = T(k)`.  The value
is independent of `s` by the `k' = k` case of the relative-representation
bijection (Prop 4.3).
-/

variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]

/-- Set of frames representing a given flat's carrier, as a subtype with the
fintype inherited from `fintypeOfFiniteFields`. -/
@[reducible]
def frameRepresentationsFintype (s : SubfieldAffineFlat K F k m) :
    Fintype {r : SubfieldAffineFlat K F k m // r.carrier = s.carrier} := by
  letI := fintypeOfFiniteFields (K := K) (F := F) (k := k) (m := m)
  classical
  exact Subtype.fintype _

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- A coordinate flat `r : SubfieldAffineFlat K F k k` has relative carrier equal
to all of `s` exactly when `r` is full (`r.carrier = univ`).  This is the
`k' = k` case of the relative-representation bijection, identifying the
carrier-equal frames of `s` with the full coordinate frames. -/
theorem relative_carrier_eq_iff_univ (s : SubfieldAffineFlat K F k m)
    (r : SubfieldAffineFlat K F k k) :
    (relative s r).carrier = s.carrier ↔ r.carrier = Set.univ := by
  rw [relative_carrier_eq_image]
  constructor
  · intro h
    apply Set.eq_univ_of_forall
    intro a
    have : s.point a ∈ s.point '' r.carrier := by
      rw [h]; exact s.point_mem_carrier a
    rcases this with ⟨b, hb, hab⟩
    rw [s.point_injective hab] at hb
    exact hb
  · intro h
    rw [h, Set.image_univ]
    rfl

omit [DecidableEq F] [Fintype Fˣ] in
/--
**Prop 4.1 (frame multiplicity uniformity).**  There is a constant `T(k)` such
that every flat `s ∈ S^m_k` is represented by exactly `T(k)` frames.

Proved via the `k' = k` case of the relative-representation bijection: the
carrier-equal frames of `s` correspond (through `relativeEquiv`, restricted by
`relative_carrier_eq_iff_univ`) to the *full* coordinate frames of `F^k`, whose
number is independent of `s`. -/
theorem exists_frameMultiplicity_const (k m : ℕ) :
    ∃ T : ℕ, ∀ s : SubfieldAffineFlat K F k m,
      @Fintype.card {r : SubfieldAffineFlat K F k m // r.carrier = s.carrier}
        (frameRepresentationsFintype s) = T := by
  classical
  let : Fintype (SubfieldAffineFlat K F k k) := fintypeOfFiniteFields
  refine ⟨Fintype.card {r : SubfieldAffineFlat K F k k // r.carrier = Set.univ}, fun s => ?_⟩
  let := frameRepresentationsFintype (K := K) (F := F) (k := k) (m := m) s
  -- The map `ρ ↦ relative s ρ` restricts to a bijection from the *full*
  -- coordinate frames of `F^k` onto the carrier-equal frames of `s`.
  refine (Fintype.card_congr (Equiv.ofBijective
    (fun ρ : {ρ : SubfieldAffineFlat K F k k // ρ.carrier = Set.univ} =>
      (⟨relative s ρ.1, (relative_carrier_eq_iff_univ s ρ.1).mpr ρ.2⟩ :
        {r : SubfieldAffineFlat K F k m // r.carrier = s.carrier})) ?_)).symm
  refine ⟨?_, ?_⟩
  · rintro ⟨ρ₁, _⟩ ⟨ρ₂, _⟩ h
    exact Subtype.ext (relative_injective s (Subtype.ext_iff.mp h))
  · rintro ⟨r, hr⟩
    obtain ⟨ρ, hρ⟩ := relative_surjective s r (hr ▸ le_refl _)
    refine ⟨⟨ρ, (relative_carrier_eq_iff_univ s ρ).mp (by rw [hρ]; exact hr)⟩, ?_⟩
    exact Subtype.ext hρ

/-! ## Prop 4.2 — sub-flat count uniformity downwards

Every flat `s ∈ S^m_k` contains the same number of `k'`-dimensional frames.  By the
relative-representation bijection `relativeEquiv` (Prop 4.3), the `k'`-frames contained in `s`
correspond to the coordinate frames `SubfieldAffineFlat K F k' k`, independently of `s`.
-/

/-- Set of dimension-`k'` sub-flats contained in a flat `s`, with its inherited
fintype. -/
@[reducible]
def subflatsFintype (s : SubfieldAffineFlat K F k m) :
    Fintype {s' : SubfieldAffineFlat K F k' m // s'.carrier ⊆ s.carrier} := by
  letI := fintypeOfFiniteFields (K := K) (F := F) (k := k') (m := m)
  classical
  exact Subtype.fintype _

omit [DecidableEq F] [Fintype Fˣ] in
/--
**Prop 4.2 (uniformity downwards).**  There is a constant `T` such that every flat
`s ∈ S^m_k` contains exactly `T` represented `k'`-flats (frames `s'` with
`s'.carrier ⊆ s.carrier`).

The constant is the number of coordinate frames `SubfieldAffineFlat K F k' k`: the
relative-representation map `r ↦ relative s r` is a bijection onto the `k'`-frames
contained in `s` (`relativeEquiv`, Prop 4.3).  No hypothesis `k' ≤ k` is needed; for
`k' > k` both sides are empty.
-/
theorem exists_subflatCount_const (k k' m : ℕ) :
    ∃ T : ℕ, ∀ s : SubfieldAffineFlat K F k m,
      @Fintype.card {s' : SubfieldAffineFlat K F k' m // s'.carrier ⊆ s.carrier}
        (subflatsFintype s) = T := by
  -- Prop 4.3: the relative-representation
  -- bijection `relativeEquiv s` identifies the sub-flats of `s` with the
  -- coordinate flats `SubfieldAffineFlat K F k' k`, independent of `s`.  The
  -- constant is the count of coordinate flats over the chart `F^k`.
  classical
  let : Fintype (SubfieldAffineFlat K F k' k) := fintypeOfFiniteFields
  refine ⟨Fintype.card (SubfieldAffineFlat K F k' k), fun s => ?_⟩
  let := subflatsFintype (K := K) (F := F) (k := k) (k' := k') (m := m) s
  exact (Fintype.card_congr (relativeEquiv (k := k) (k' := k') (m := m) s)).symm

/-! ## Prop 4.4 — containing-flat count uniformity upwards

Every flat `s ∈ S^m_k` is contained in the same number of flats of dimension `k'`.  This
section only provides the `Fintype` instance on the super-flats of `s`; the count itself is
`PCP.MRLowDegree.SubfieldAffineFlat.exists_superflatCount_const` in
`PCP.MRLowDegree.Section4.SuperFlatCount`, which reduces it to the number of `k'`-dimensional
`K`-subspaces containing `directionSubmodule s`.
-/

/-- Set of dimension-`k'` super-flats containing a flat `s`, with its fintype. -/
@[reducible]
def superflatsFintype (s : SubfieldAffineFlat K F k m) :
    Fintype {s' : SubfieldAffineFlat K F k' m // s.carrier ⊆ s'.carrier} := by
  letI := fintypeOfFiniteFields (K := K) (F := F) (k := k') (m := m)
  classical
  exact Subtype.fintype _

/-! ## Prop 4.6 — closure under intersection

If two represented flats meet, their intersection is again a represented flat.
The carrier of the intersection (through a chosen common point `z`) is
`z + (D₁ ⊓ D₂)` where `D_i` are the `F`-direction submodules.  To realize it as
a `SubfieldAffineFlat` one needs a *subfield-rational* frame for the intersection
direction, i.e. a `K`-basis of `directionSubmodule s₁ ⊓ directionSubmodule s₂`
together with the dual-representation fact (Prop 4.5) that its `F`-span equals
`D₁ ⊓ D₂`.
-/

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
The carrier intersection of two represented flats, through a common point `z`,
is exactly the translate of the meet of their `F`-direction submodules by `z`.
This is the affine-intersection identity (the geometric content of Prop 4.6 that
needs no `K`-rationality); it reduces "intersection is a flat" to "produce a
subfield frame for `D₁ ⊓ D₂`". -/
theorem inter_carrier_eq_translate_inf {k₁ k₂ : ℕ}
    (s₁ : SubfieldAffineFlat K F k₁ m) (s₂ : SubfieldAffineFlat K F k₂ m)
    {z : Fin m → F} (hz₁ : z ∈ s₁.carrier) (hz₂ : z ∈ s₂.carrier) :
    s₁.carrier ∩ s₂.carrier =
      (fun v => z + v) ''
        ((s₁.directionFSubmodule ⊓ s₂.directionFSubmodule :
            Submodule F (Fin m → F)) : Set (Fin m → F)) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_image, SetLike.mem_coe, Submodule.mem_inf]
  constructor
  · rintro ⟨hx₁, hx₂⟩
    refine ⟨x - z, ⟨?_, ?_⟩, by ring⟩
    · rw [← SetLike.mem_coe, ← directionCarrier_eq_coe_directionFSubmodule]
      exact s₁.sub_mem_directionCarrier_of_mem_carrier hx₁ hz₁
    · rw [← SetLike.mem_coe, ← directionCarrier_eq_coe_directionFSubmodule]
      exact s₂.sub_mem_directionCarrier_of_mem_carrier hx₂ hz₂
  · rintro ⟨v, ⟨hv₁, hv₂⟩, rfl⟩
    rw [← SetLike.mem_coe, ← directionCarrier_eq_coe_directionFSubmodule] at hv₁ hv₂
    refine ⟨?_, ?_⟩
    · exact s₁.add_directionCarrier_mem_carrier hz₁ hv₁
    · exact s₂.add_directionCarrier_mem_carrier hz₂ hv₂

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
**Prop 4.5 dual-representation content (`F`-direction-submodule meet).**  The
`F`-direction submodule of the intersection equals the `F`-span of the embedded
`K`-direction-submodule meet.  Equivalently, scalar extension along `K → F`
commutes with the meet of the two direction submodules.

This is the substantial step of Prop 4.6: it is the dual/orthogonal
representation fact (`F` is flat over `K`, so base change preserves the
intersection of the two `K`-rational direction spaces). -/
theorem directionFSubmodule_inf_eq_span_image_directionSubmodule_inf
    {k₁ k₂ : ℕ} (s₁ : SubfieldAffineFlat K F k₁ m) (s₂ : SubfieldAffineFlat K F k₂ m) :
    s₁.directionFSubmodule ⊓ s₂.directionFSubmodule =
      Submodule.span F
        (embeddedSubfieldVector (K := K) (F := F) ''
          ((s₁.directionSubmodule ⊓ s₂.directionSubmodule :
              Submodule K (Fin m → K)) : Set (Fin m → K))) := by
  -- The `⊇` inclusion is elementary: the embedded meet lands in both `F`-direction
  -- submodules.  The `⊆` inclusion is the flatness/Prop-4.5 content.
  apply le_antisymm
  · -- Prop 4.5: base change along `K → F` commutes with the intersection of the two
    -- `K`-rational direction spaces (`baseChangeSpan_inf_le`), after identifying each
    -- `directionFSubmodule` with the base change of its `directionSubmodule`.
    rw [directionFSubmodule_eq_span_image_directionSubmodule,
      directionFSubmodule_eq_span_image_directionSubmodule]
    exact baseChangeSpan_inf_le (F := F) s₁.directionSubmodule s₂.directionSubmodule
  · rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_inf] at hu
    rw [SetLike.mem_coe, Submodule.mem_inf]
    obtain ⟨hu₁, hu₂⟩ := hu
    refine ⟨?_, ?_⟩
    · rw [directionFSubmodule_eq_span_image_directionSubmodule]
      exact Submodule.subset_span ⟨u, hu₁, rfl⟩
    · rw [directionFSubmodule_eq_span_image_directionSubmodule]
      exact Submodule.subset_span ⟨u, hu₂, rfl⟩

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The `F`-span of the embedded image of a `K`-basis of a `K`-submodule `W`
equals the `F`-span of the embedded image of `W` itself (since the basis spans
`W`).  Used to identify `s₃.directionFSubmodule` with the embedded meet. -/
theorem span_image_embedded_basis_eq_span_image
    {n : ℕ} {W : Submodule K (Fin m → K)} (b : Fin n → Fin m → K)
    (hspan : Submodule.span K (Set.range b) = W) :
    Submodule.span F
        (Set.range fun i : Fin n => embeddedSubfieldVector (K := K) (F := F) (b i)) =
      Submodule.span F (embeddedSubfieldVector (K := K) (F := F) '' (W : Set (Fin m → K))) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    exact ⟨b i, hspan ▸ Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, ← hspan] at hu
    rw [SetLike.mem_coe]
    induction hu using Submodule.span_induction with
    | mem v hv =>
        rcases hv with ⟨i, rfl⟩
        exact Submodule.subset_span ⟨i, rfl⟩
    | zero => rw [embeddedSubfieldVector_zero]; exact Submodule.zero_mem _
    | add a c _ _ ha hc =>
        rw [embeddedSubfieldVector_add]; exact Submodule.add_mem _ ha hc
    | smul d a _ ha =>
        rw [embeddedSubfieldVector_smul]
        exact Submodule.smul_mem _ (algebraMap K F d) ha

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
**Prop 4.6 (closure under intersection).**  If `s₁ ∈ S^m_{k₁}` and
`s₂ ∈ S^m_{k₂}` meet (`s₁.carrier ∩ s₂.carrier ≠ ∅`), then their intersection is
the carrier of a represented flat of some dimension `k₃`.

This is an *existence* statement (no uniformity constant).  The
dimension `k₃ = finrank_K (directionSubmodule s₁ ⊓ directionSubmodule s₂)` and
the witnessing frame are obtained from a `K`-basis of that `K`-submodule (whose
embedded vectors are `F`-independent by
`linearIndependent_embeddedSubfieldVector_of_linearIndependent`), based at any
common point; the carrier identity is the Prop 4.5 dual-equation argument.
-/
theorem exists_intersection_flat {k₁ k₂ : ℕ}
    (s₁ : SubfieldAffineFlat K F k₁ m) (s₂ : SubfieldAffineFlat K F k₂ m)
    (hne : (s₁.carrier ∩ s₂.carrier).Nonempty) :
    ∃ (k₃ : ℕ) (s₃ : SubfieldAffineFlat K F k₃ m),
      s₃.carrier = s₁.carrier ∩ s₂.carrier := by
  classical
  -- A common point `z` from `hne`, and the `K`-direction-submodule meet `W`.
  obtain ⟨z, hz₁, hz₂⟩ := hne
  set W : Submodule K (Fin m → K) := s₁.directionSubmodule ⊓ s₂.directionSubmodule with hW
  set k₃ : ℕ := Module.finrank K W with hk₃
  -- A `K`-basis of `W`, presented as `k₃` ambient vectors.
  let bW : Module.Basis (Fin k₃) K W := Module.finBasis K W
  let b : Fin k₃ → Fin m → K := fun i => (bW i : Fin m → K)
  have hb_indep : LinearIndependent K b :=
    (bW.linearIndependent).map' W.subtype (by simp [Submodule.ker_subtype])
  have hb_span : Submodule.span K (Set.range b) = W := by
    have : Submodule.span K (Set.range b) = Submodule.map W.subtype (Submodule.span K (Set.range bW)) := by
      rw [Submodule.map_span]
      congr 1
      ext x
      simp only [Set.mem_range, Set.mem_image, b]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨bW i, ⟨i, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
    rw [this, bW.span_eq, Submodule.map_subtype_top]
  -- The witnessing flat: base `z`, direction frame `b`.
  refine ⟨k₃, SubfieldAffineFlat.ofKIndependent z b hb_indep, ?_⟩
  -- Its carrier is `z + embed(W)`; rewrite the goal through the geometric meet
  -- identity and the embedded-submodule identifications.
  rw [carrier_eq_base_add_directionFSubmodule,
    inter_carrier_eq_translate_inf s₁ s₂ hz₁ hz₂]
  -- The base point of `ofKIndependent` is `z`, so the two translates match once
  -- the underlying submodules agree.
  congr 1
  -- `s₃.directionFSubmodule = D₁_F ⊓ D₂_F`.
  have hdir : (SubfieldAffineFlat.ofKIndependent (K := K) (F := F) z b hb_indep).directionFSubmodule
      = Submodule.span F
          (embeddedSubfieldVector (K := K) (F := F) '' (W : Set (Fin m → K))) := by
    rw [directionFSubmodule]
    exact span_image_embedded_basis_eq_span_image b hb_span
  rw [hdir,
    directionFSubmodule_inf_eq_span_image_directionSubmodule_inf s₁ s₂, hW]

end SubfieldAffineFlat

/-! ## Averaged frame multiplicity

An elementary counting bound of the shape used by
`pointMarginalDomination_of_card_fiber_le_expected`: for finite types `V` and `P` there is
`N` with `|P| · N ≤ |V|`, namely `N = |V| / |P|` (`Nat.mul_div_le`).
-/

variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]

/--
**Averaged frame multiplicity.**  For finite types `V` (frames) and `P` (pair fibers) there is
`N` with `|P| · N ≤ |V|`; the witness is the floor `N = |V| / |P|`.  An exact factorization
`|V| = |P| · N` need not hold.
-/
theorem exists_frameMultiplicity_le_average
    (V P : Type*) [Fintype V] [Fintype P] :
    ∃ N : ℕ, Fintype.card P * N ≤ Fintype.card V :=
  ⟨Fintype.card V / Fintype.card P, Nat.mul_div_le _ _⟩

end

end
end PCP.MRLowDegree
