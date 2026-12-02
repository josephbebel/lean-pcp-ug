import PCP.MRLowDegree.Section7.Hyperplane.Geometry
import PCP.MRLowDegree.Section4.DirectionIncidence
import PCP.MRLowDegree.Section4.SuperFlatCount
import PCP.DHK.Hadamard.VerifierBridge

/-!
# Direction probabilities for represented hyperplane frames

This file proves Proposition 3.2 of Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size*, for the represented hyperplanes used in §7–8.

The statement: for a fixed nonzero subfield vector `u`, a uniformly sampled ordered
independent subfield frame spans `u` (over `F`) with probability at most `1 / |K|`. This is
`eventProb_directionCarrier_contains_fixed_nonzero_le_inv_card` for
`PlowDimRepresentedHyperplaneFrame`, and
`eventProb_plowDimRepresentedHyperplaneIndex_contains_fixed_nonzero_le_inv_card` for a
uniformly random represented hyperplane index. The proof is a double count: the bound for
a fixed frame and a random vector, plus invariance of the fixed-vector probability under
`K`-linear automorphisms of `K^(k+1)`.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Probability PCP.MRLowDegree.ReedMuller Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F]
variable {k : ℕ}

namespace PlowDimRepresentedHyperplaneFrame

/-- The large-field direction carrier of an ordered represented hyperplane frame. -/
def directionCarrier (frame : PlowDimRepresentedHyperplaneFrame K F k) :
    Set (ManifoldAmbient F (k + 1)) :=
  Set.range fun a : Fin k → F =>
    subfieldCoordinateCombination (K := K) (F := F) frame.1 a

omit [Fintype K] [Fintype F] in
/-- The represented hyperplane frame viewed as a based subfield affine flat. -/
def toSubfieldAffineFlat (frame : PlowDimRepresentedHyperplaneFrame K F k) :
    SubfieldAffineFlat K F k (k + 1) where
  base := 0
  direction := frame.1
  independent := frame.2

omit [Fintype K] [Fintype F] in
/--
The frame direction carrier agrees with the direction carrier of the frame viewed as a
subfield affine flat (`toSubfieldAffineFlat`).
-/
@[simp]
theorem directionCarrier_toSubfieldAffineFlat
    (frame : PlowDimRepresentedHyperplaneFrame K F k) :
    (frame.toSubfieldAffineFlat (K := K) (F := F)).directionCarrier =
      frame.directionCarrier (K := K) (F := F) := by
  rfl

omit [Fintype F] in
/--
For a fixed represented hyperplane frame, a uniformly random subfield vector
lands in the frame's large-field direction carrier with the exact density
`|K|^k / |K|^(k+1)`.

This is the fixed-frame side of the Proposition 3.2 double count; the
fixed-vector side is `eventProb_directionCarrier_contains_fixed_nonzero_le_inv_card`.
-/
theorem eventProb_randomSubfieldVector_mem_directionCarrier_eq
    (frame : PlowDimRepresentedHyperplaneFrame K F k) :
    eventProb (fun u : Fin (k + 1) → K =>
      embeddedSubfieldVector (K := K) (F := F) u ∈
        frame.directionCarrier (K := K) (F := F)) =
      (Fintype.card K : ℝ) ^ k / (Fintype.card K : ℝ) ^ (k + 1) := by
  simpa using
    SubfieldAffineFlat.eventProb_embeddedSubfieldVector_mem_directionCarrier
      (K := K) (F := F) (s := frame.toSubfieldAffineFlat (K := K) (F := F))

omit [Fintype F] in
/--
For a fixed frame, a uniformly random subfield vector lies in the frame's direction
carrier with probability at most `1 / |K|`.

This is not Proposition 3.2 itself, which fixes the vector and samples the frame; it is
the counting input for the double-counting proof of that statement below.
-/
theorem eventProb_randomSubfieldVector_mem_directionCarrier_le_inv_card
    (frame : PlowDimRepresentedHyperplaneFrame K F k) :
    eventProb (fun u : Fin (k + 1) → K =>
      embeddedSubfieldVector (K := K) (F := F) u ∈
        frame.directionCarrier (K := K) (F := F)) ≤
      1 / (Fintype.card K : ℝ) := by
  simpa using
    SubfieldAffineFlat.eventProb_embeddedSubfieldVector_mem_directionCarrier_le_inv_card
      (K := K) (F := F) (s := frame.toSubfieldAffineFlat (K := K) (F := F))
      (by omega : k + 1 ≤ k + 1)

omit [Fintype K] [Fintype F] in
/-- There is always at least one represented hyperplane frame: the first `k`
standard axes in `K^(k+1)`. -/
instance instNonempty : Nonempty (PlowDimRepresentedHyperplaneFrame K F k) := by
  exact
    ⟨⟨fun i : Fin k => Pi.single (Fin.castSucc i) (1 : K),
      by
        exact linearIndependent_embeddedSubfieldVector_single_one_comp
          (K := K) (F := F)
          (fun i : Fin k => Fin.castSucc i) (Fin.castSucc_injective k)⟩⟩

omit [Fintype F] in
/--
If both the ordered frame and the subfield vector are sampled uniformly, the incidence
event has probability at most `1 / |K|` (averaging the fixed-frame bound over frames).

Proposition 3.2 follows by replacing the random vector by a fixed nonzero vector; this is
done in `eventProb_directionCarrier_contains_fixed_nonzero_le_inv_card`, using
`eventProb_directionCarrier_contains_fixed_eq_of_nonzero`.
-/
theorem eventProb_frame_randomSubfieldVector_mem_directionCarrier_le_inv_card :
    eventProb (fun sample :
        PlowDimRepresentedHyperplaneFrame K F k × (Fin (k + 1) → K) =>
      embeddedSubfieldVector (K := K) (F := F) sample.2 ∈
        sample.1.directionCarrier (K := K) (F := F)) ≤
      1 / (Fintype.card K : ℝ) := by
  exact
    eventProb_prod_le_of_right_fiber_bound
      (A := PlowDimRepresentedHyperplaneFrame K F k)
      (B := Fin (k + 1) → K)
      (fun sample =>
        embeddedSubfieldVector (K := K) (F := F) sample.2 ∈
          sample.1.directionCarrier (K := K) (F := F))
      (fun frame =>
        frame.eventProb_randomSubfieldVector_mem_directionCarrier_le_inv_card
          (K := K) (F := F))

omit [Fintype K] [Fintype F] in
@[simp]
theorem directionCarrier_toRepresentedHyperplane
    (frame : PlowDimRepresentedHyperplaneFrame K F k)
    (base : ManifoldAmbient F (k + 1)) :
    (frame.toRepresentedHyperplane (K := K) (F := F) base).directionCarrier =
      frame.directionCarrier (K := K) (F := F) := by
  rfl

omit [Fintype K] [Fintype F] in
/--
An embedded subfield vector lies in the large-field direction carrier of a frame iff it is
a `K`-linear combination of the frame vectors.
-/
theorem mem_directionCarrier_iff_exists_subfieldDirectionVector
    (frame : PlowDimRepresentedHyperplaneFrame K F k) (u : Fin (k + 1) → K) :
    embeddedSubfieldVector (K := K) (F := F) u ∈
        frame.directionCarrier (K := K) (F := F) ↔
      ∃ c : Fin k → K,
        u = (frame.toSubfieldAffineFlat (K := K) (F := F)).subfieldDirectionVector c := by
  let s := frame.toSubfieldAffineFlat (K := K) (F := F)
  constructor
  · intro h
    have hflat :
        embeddedSubfieldVector (K := K) (F := F) u ∈ s.directionCarrier := h
    have hiff := s.embeddedSubfieldVector_mem_directionCarrier_iff u
    have hsub := hiff.1 hflat
    rcases hsub with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    apply SubfieldAffineFlat.embeddedSubfieldVector_injective (K := K) (F := F)
    rw [SubfieldAffineFlat.embeddedSubfieldVector_subfieldDirectionVector]
    exact hc.symm
  · rintro ⟨c, rfl⟩
    change
      embeddedSubfieldVector (K := K) (F := F)
          (s.subfieldDirectionVector c) ∈ s.directionCarrier
    rw [SubfieldAffineFlat.embeddedSubfieldVector_subfieldDirectionVector]
    exact s.subfieldDirectionCarrier_subset_directionCarrier ⟨c, rfl⟩

omit [Fintype K] [Fintype F] in
theorem zero_mem_directionCarrier (frame : PlowDimRepresentedHyperplaneFrame K F k) :
    embeddedSubfieldVector (K := K) (F := F) (0 : Fin (k + 1) → K) ∈
      frame.directionCarrier (K := K) (F := F) := by
  rw [mem_directionCarrier_iff_exists_subfieldDirectionVector]
  refine ⟨0, ?_⟩
  ext j
  simp [SubfieldAffineFlat.subfieldDirectionVector]

omit [Fintype K] [Fintype F] in
/-- Membership in a represented frame direction carrier is unchanged by
nonzero subfield scalar multiplication of the queried vector. -/
theorem mem_directionCarrier_smul_iff
    (frame : PlowDimRepresentedHyperplaneFrame K F k) {a : K} (ha : a ≠ 0)
    (u : Fin (k + 1) → K) :
    embeddedSubfieldVector (K := K) (F := F) (a • u) ∈
        frame.directionCarrier (K := K) (F := F) ↔
      embeddedSubfieldVector (K := K) (F := F) u ∈
        frame.directionCarrier (K := K) (F := F) := by
  rw [mem_directionCarrier_iff_exists_subfieldDirectionVector,
    mem_directionCarrier_iff_exists_subfieldDirectionVector]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun i => a⁻¹ * c i, ?_⟩
    calc
      u = a⁻¹ • (a • u) := by
        ext j
        simp [ha]
      _ = a⁻¹ •
            ((frame.toSubfieldAffineFlat (K := K) (F := F)).subfieldDirectionVector c) := by
        rw [hc]
      _ = (frame.toSubfieldAffineFlat (K := K) (F := F)).subfieldDirectionVector
            (fun i => a⁻¹ * c i) := by
        ext j
        simp [SubfieldAffineFlat.subfieldDirectionVector, Finset.mul_sum, mul_assoc,
          mul_left_comm, mul_comm]
  · rintro ⟨c, hc⟩
    refine ⟨fun i => a * c i, ?_⟩
    calc
      a • u =
          a • ((frame.toSubfieldAffineFlat (K := K) (F := F)).subfieldDirectionVector c) := by
        rw [hc]
      _ = (frame.toSubfieldAffineFlat (K := K) (F := F)).subfieldDirectionVector
            (fun i => a * c i) := by
        ext j
        simp [SubfieldAffineFlat.subfieldDirectionVector, Finset.mul_sum, mul_assoc]

omit [Fintype K] [Fintype F] in
/--
The action of a `K`-linear ambient automorphism on ordered represented frames.
The frame stores an `F`-independence proof, so the construction passes through
the base-change equivalence between `K`- and `F`-independence.
-/
def mapLinearEquiv
    (φ : (Fin (k + 1) → K) ≃ₗ[K] (Fin (k + 1) → K)) :
    PlowDimRepresentedHyperplaneFrame K F k ≃ PlowDimRepresentedHyperplaneFrame K F k where
  toFun frame :=
    ⟨fun i : Fin k => φ (frame.1 i), by
      have hlinK : LinearIndependent K frame.1 :=
        linearIndependent_of_linearIndependent_embeddedSubfieldVector
          (K := K) (F := F) (y := frame.1) frame.2
      have hmapK : LinearIndependent K (fun i : Fin k => φ (frame.1 i)) := by
        simpa [Function.comp_def] using
          hlinK.map' (φ : (Fin (k + 1) → K) →ₗ[K] (Fin (k + 1) → K)) (by simp)
      exact linearIndependent_embeddedSubfieldVector_of_linearIndependent
        (K := K) (F := F) hmapK⟩
  invFun frame :=
    ⟨fun i : Fin k => φ.symm (frame.1 i), by
      have hlinK : LinearIndependent K frame.1 :=
        linearIndependent_of_linearIndependent_embeddedSubfieldVector
          (K := K) (F := F) (y := frame.1) frame.2
      have hmapK : LinearIndependent K (fun i : Fin k => φ.symm (frame.1 i)) := by
        simpa [Function.comp_def] using
          hlinK.map'
            (φ.symm : (Fin (k + 1) → K) →ₗ[K] (Fin (k + 1) → K)) (by simp)
      exact linearIndependent_embeddedSubfieldVector_of_linearIndependent
        (K := K) (F := F) hmapK⟩
  left_inv frame := by
    apply Subtype.ext
    funext i
    simp
  right_inv frame := by
    apply Subtype.ext
    funext i
    simp

omit [Fintype K] [Fintype F] in
theorem mapLinearEquiv_subfieldDirectionVector
    (φ : (Fin (k + 1) → K) ≃ₗ[K] (Fin (k + 1) → K))
    (frame : PlowDimRepresentedHyperplaneFrame K F k) (c : Fin k → K) :
    φ ((frame.toSubfieldAffineFlat (K := K) (F := F)).subfieldDirectionVector c) =
      (((mapLinearEquiv (K := K) (F := F) (k := k) φ) frame).toSubfieldAffineFlat
        (K := K) (F := F)).subfieldDirectionVector c := by
  let s := frame.toSubfieldAffineFlat (K := K) (F := F)
  let mapped := (mapLinearEquiv (K := K) (F := F) (k := k) φ) frame
  have hsum : s.subfieldDirectionVector c = ∑ i : Fin k, c i • frame.1 i := by
    ext j
    simp [s, toSubfieldAffineFlat, SubfieldAffineFlat.subfieldDirectionVector]
  have hsum_mapped :
      mapped.toSubfieldAffineFlat (K := K) (F := F).subfieldDirectionVector c =
        ∑ i : Fin k, c i • φ (frame.1 i) := by
    ext j
    simp [mapped, mapLinearEquiv, toSubfieldAffineFlat,
      SubfieldAffineFlat.subfieldDirectionVector]
  calc
    φ (s.subfieldDirectionVector c) = φ (∑ i : Fin k, c i • frame.1 i) := by
      rw [hsum]
    _ = ∑ i : Fin k, c i • φ (frame.1 i) := by
      simp
    _ = mapped.toSubfieldAffineFlat (K := K) (F := F).subfieldDirectionVector c :=
      hsum_mapped.symm

omit [Fintype K] [Fintype F] in
theorem mem_directionCarrier_mapLinearEquiv_iff
    (φ : (Fin (k + 1) → K) ≃ₗ[K] (Fin (k + 1) → K))
    (frame : PlowDimRepresentedHyperplaneFrame K F k) (u : Fin (k + 1) → K) :
    embeddedSubfieldVector (K := K) (F := F) u ∈
        frame.directionCarrier (K := K) (F := F) ↔
      embeddedSubfieldVector (K := K) (F := F) (φ u) ∈
        (((mapLinearEquiv (K := K) (F := F) (k := k) φ) frame).directionCarrier
          (K := K) (F := F)) := by
  rw [mem_directionCarrier_iff_exists_subfieldDirectionVector,
    mem_directionCarrier_iff_exists_subfieldDirectionVector]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [hc]
    exact mapLinearEquiv_subfieldDirectionVector (K := K) (F := F) (k := k) φ frame c
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    apply φ.injective
    rw [mapLinearEquiv_subfieldDirectionVector]
    exact hc

omit [Fintype F] in
/-- The fixed-vector frame-hit probability is invariant under ambient
`K`-linear automorphisms. -/
theorem eventProb_directionCarrier_contains_fixed_eq_linearEquiv
    (φ : (Fin (k + 1) → K) ≃ₗ[K] (Fin (k + 1) → K)) (u : Fin (k + 1) → K) :
    eventProb (fun frame : PlowDimRepresentedHyperplaneFrame K F k =>
      embeddedSubfieldVector (K := K) (F := F) u ∈
        frame.directionCarrier (K := K) (F := F)) =
    eventProb (fun frame : PlowDimRepresentedHyperplaneFrame K F k =>
      embeddedSubfieldVector (K := K) (F := F) (φ u) ∈
        frame.directionCarrier (K := K) (F := F)) := by
  refine eventProb_equiv
    (mapLinearEquiv (K := K) (F := F) (k := k) φ) _ _ ?_
  intro frame
  exact mem_directionCarrier_mapLinearEquiv_iff (K := K) (F := F) (k := k) φ frame u

omit [Fintype F] in
theorem eventProb_directionCarrier_contains_smul_eq
    {a : K} (ha : a ≠ 0) (u : Fin (k + 1) → K) :
    eventProb (fun frame : PlowDimRepresentedHyperplaneFrame K F k =>
      embeddedSubfieldVector (K := K) (F := F) (a • u) ∈
        frame.directionCarrier (K := K) (F := F)) =
    eventProb (fun frame : PlowDimRepresentedHyperplaneFrame K F k =>
      embeddedSubfieldVector (K := K) (F := F) u ∈
        frame.directionCarrier (K := K) (F := F)) := by
  apply congrArg eventProb
  funext frame
  exact propext (frame.mem_directionCarrier_smul_iff (K := K) (F := F) ha u)

omit [Fintype F] in
/--
All nonzero subfield vectors have the same probability of lying in the direction carrier of
a random represented frame (the `GL(K^(k+1))` transitivity step of Proposition 3.2). The
automorphism sending `u` to `v` comes from the transitivity lemma in
`PCP.MRLowDegree.Section4.SuperFlatCount`.
-/
theorem eventProb_directionCarrier_contains_fixed_eq_of_nonzero
    (u v : Fin (k + 1) → K) (hu : u ≠ 0) (hv : v ≠ 0) :
    eventProb (fun frame : PlowDimRepresentedHyperplaneFrame K F k =>
      embeddedSubfieldVector (K := K) (F := F) u ∈
        frame.directionCarrier (K := K) (F := F)) =
    eventProb (fun frame : PlowDimRepresentedHyperplaneFrame K F k =>
      embeddedSubfieldVector (K := K) (F := F) v ∈
        frame.directionCarrier (K := K) (F := F)) := by
  have hfinrank :
      Module.finrank K (K ∙ u : Submodule K (Fin (k + 1) → K)) =
        Module.finrank K (K ∙ v : Submodule K (Fin (k + 1) → K)) := by
    rw [finrank_span_singleton hu, finrank_span_singleton hv]
  obtain ⟨φ, hφ⟩ := exists_linearEquiv_map_eq
    (K := K) (V := Fin (k + 1) → K) (K ∙ u) (K ∙ v) hfinrank
  have hu_mem : u ∈ (K ∙ u : Submodule K (Fin (k + 1) → K)) :=
    Submodule.mem_span_singleton_self u
  have hmem_map : φ u ∈ Submodule.map
      (φ : (Fin (k + 1) → K) →ₗ[K] (Fin (k + 1) → K))
      (K ∙ u : Submodule K (Fin (k + 1) → K)) := by
    exact ⟨u, hu_mem, rfl⟩
  have hmem : φ u ∈ (K ∙ v : Submodule K (Fin (k + 1) → K)) := by
    simpa [hφ] using hmem_map
  rcases (Submodule.mem_span_singleton.mp hmem) with ⟨a, ha⟩
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hφu_zero : φ u = 0 := by
      rw [← ha, ha0, zero_smul]
    have hu_zero : u = 0 := by
      apply φ.injective
      simpa using hφu_zero
    exact hu hu_zero
  calc
    eventProb (fun frame : PlowDimRepresentedHyperplaneFrame K F k =>
      embeddedSubfieldVector (K := K) (F := F) u ∈
        frame.directionCarrier (K := K) (F := F))
        = eventProb (fun frame : PlowDimRepresentedHyperplaneFrame K F k =>
          embeddedSubfieldVector (K := K) (F := F) (φ u) ∈
            frame.directionCarrier (K := K) (F := F)) :=
          eventProb_directionCarrier_contains_fixed_eq_linearEquiv
            (K := K) (F := F) (k := k) φ u
    _ = eventProb (fun frame : PlowDimRepresentedHyperplaneFrame K F k =>
          embeddedSubfieldVector (K := K) (F := F) (a • v) ∈
            frame.directionCarrier (K := K) (F := F)) := by
          rw [ha]
    _ = eventProb (fun frame : PlowDimRepresentedHyperplaneFrame K F k =>
          embeddedSubfieldVector (K := K) (F := F) v ∈
            frame.directionCarrier (K := K) (F := F)) :=
          eventProb_directionCarrier_contains_smul_eq
            (K := K) (F := F) (k := k) ha_ne v

omit [Fintype F] in
/--
Proposition 3.2 of Moshkovitz–Raz, represented-frame form.

Fix `u ≠ 0` in `K^(k+1)`.
Sampling an ordered frame `y₁, ..., y_k ∈ K^(k+1)` uniformly among the frames whose
embeddings are `F`-linearly independent, the probability that the large-field span of the
frame contains the embedded vector `u` is at most `1 / |K|`.

The proof is a double count: the random-frame / random-vector probability is
`≤ 1 / |K|`; ambient `K`-linear automorphisms make the fixed-vector probability the same
for all nonzero vectors; the zero vector has probability one; averaging over all vectors
then bounds the common nonzero probability. This replaces the paper's projective
normal-vector argument by the same symmetry.
-/
theorem eventProb_directionCarrier_contains_fixed_nonzero_le_inv_card
    (u : Fin (k + 1) → K) (hu : u ≠ 0) :
    eventProb (fun frame : PlowDimRepresentedHyperplaneFrame K F k =>
      embeddedSubfieldVector (K := K) (F := F) u ∈
        frame.directionCarrier (K := K) (F := F)) ≤
      1 / (Fintype.card K : ℝ) := by
  classical
  let V := Fin (k + 1) → K
  let p : ℝ := eventProb (fun frame : PlowDimRepresentedHyperplaneFrame K F k =>
    embeddedSubfieldVector (K := K) (F := F) u ∈
      frame.directionCarrier (K := K) (F := F))
  have hzeroFiber :
      eventProb (fun frame : PlowDimRepresentedHyperplaneFrame K F k =>
        embeddedSubfieldVector (K := K) (F := F) (0 : V) ∈
          frame.directionCarrier (K := K) (F := F)) = 1 := by
    rw [show (fun frame : PlowDimRepresentedHyperplaneFrame K F k =>
        embeddedSubfieldVector (K := K) (F := F) (0 : V) ∈
          frame.directionCarrier (K := K) (F := F)) = fun _ => True by
      funext frame
      exact propext
        ⟨fun _ => True.intro,
          fun _ => zero_mem_directionCarrier (K := K) (F := F) frame⟩]
    exact DHK.HadLintest.eventProb_true
  have hfiber : ∀ v : V,
      eventProb (fun frame : PlowDimRepresentedHyperplaneFrame K F k =>
        embeddedSubfieldVector (K := K) (F := F) v ∈
          frame.directionCarrier (K := K) (F := F)) = if v = 0 then 1 else p := by
    intro v
    by_cases hv : v = 0
    · subst v
      simpa [V, embeddedSubfieldVector] using hzeroFiber
    · have hconst := eventProb_directionCarrier_contains_fixed_eq_of_nonzero
        (K := K) (F := F) (k := k) v u hv hu
      simp [hv, p, hconst]
  have hsum :
      (∑ v : V,
        eventProb (fun frame : PlowDimRepresentedHyperplaneFrame K F k =>
          embeddedSubfieldVector (K := K) (F := F) v ∈
            frame.directionCarrier (K := K) (F := F))) =
        1 + ((Fintype.card V - 1 : ℕ) : ℝ) * p := by
    calc
      (∑ v : V,
        eventProb (fun frame : PlowDimRepresentedHyperplaneFrame K F k =>
          embeddedSubfieldVector (K := K) (F := F) v ∈
            frame.directionCarrier (K := K) (F := F)))
          = ∑ v : V, if v = 0 then (1 : ℝ) else p := by
            exact Finset.sum_congr rfl (fun v _ => hfiber v)
      _ = 1 + ((Fintype.card V - 1 : ℕ) : ℝ) * p := by
            rw [Finset.sum_ite]
            simp only [Finset.sum_const, nsmul_eq_mul]
            have hzero_card :
                (Finset.univ.filter (fun v : V => v = 0)).card = 1 := by
              rw [Finset.card_eq_one]
              exact ⟨0, by ext v; simp⟩
            have hnzero_card :
                (Finset.univ.filter (fun v : V => ¬v = 0)).card =
                  Fintype.card V - 1 := by
              have hsum :=
                Finset.card_filter_add_card_filter_not
                  (s := (Finset.univ : Finset V)) (p := fun v : V => v = 0)
              rw [hzero_card] at hsum
              have hsum' :
                  1 + (Finset.univ.filter (fun v : V => ¬v = 0)).card =
                    Fintype.card V := by
                simpa using hsum
              omega
            rw [hzero_card, hnzero_card]
            ring
  have hprod_formula :
      eventProb (fun sample : PlowDimRepresentedHyperplaneFrame K F k × V =>
        embeddedSubfieldVector (K := K) (F := F) sample.2 ∈
          sample.1.directionCarrier (K := K) (F := F)) =
        (1 + ((Fintype.card V - 1 : ℕ) : ℝ) * p) / (Fintype.card V : ℝ) := by
    rw [eventProb_prod_eq_avg_left]
    unfold Probability.avg
    exact congrArg (fun x : ℝ => x / (Fintype.card V : ℝ)) hsum
  have hprod_le :
      eventProb (fun sample : PlowDimRepresentedHyperplaneFrame K F k × V =>
        embeddedSubfieldVector (K := K) (F := F) sample.2 ∈
          sample.1.directionCarrier (K := K) (F := F)) ≤
        1 / (Fintype.card K : ℝ) := by
    simpa [V] using
      eventProb_frame_randomSubfieldVector_mem_directionCarrier_le_inv_card
        (K := K) (F := F) (k := k)
  let N : ℝ := Fintype.card V
  let q : ℝ := Fintype.card K
  have hcardV_pos_nat : 1 ≤ Fintype.card V := Fintype.card_pos
  have hcard_sub : (((Fintype.card V - 1 : ℕ) : ℝ) = N - 1) := by
    dsimp [N]
    rw [Nat.cast_sub hcardV_pos_nat]
    norm_num
  have hineq : (1 + (N - 1) * p) / N ≤ 1 / q := by
    dsimp [N, q]
    rw [← hcard_sub]
    rw [← hprod_formula]
    exact hprod_le
  have hq_pos : 0 < q := by
    dsimp [q]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hq_one : 1 ≤ q := by
    dsimp [q]
    exact_mod_cast (le_of_lt (Fintype.one_lt_card (α := K)))
  have hcardV_gt_one_nat : 1 < Fintype.card V := by
    dsimp [V]
    rw [Fintype.card_fun, Fintype.card_fin]
    exact one_lt_pow₀ (Fintype.one_lt_card (α := K)) (Nat.succ_ne_zero k)
  have hNgt1 : 1 < N := by
    dsimp [N]
    exact_mod_cast hcardV_gt_one_nat
  have hNpos : 0 < N := by linarith
  have hNm1pos : 0 < N - 1 := by linarith
  have hmul : 1 + (N - 1) * p ≤ N / q := by
    have hmul_q : (1 + (N - 1) * p) * q ≤ N := by
      have h := mul_le_mul_of_nonneg_right hineq hNpos.le
      field_simp [hNpos.ne'] at h
      exact h
    rw [le_div_iff₀ hq_pos]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmul_q
  have htarget_num : (N - 1) * p ≤ (N - 1) / q := by
    have hstep : (N - 1) * p ≤ N / q - 1 := by linarith
    have hstep2 : N / q - 1 ≤ (N - 1) / q := by
      field_simp [hq_pos.ne']
      linarith
    linarith
  have htarget_mul : (N - 1) * p ≤ (N - 1) * (1 / q) := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using htarget_num
  have hp : p ≤ 1 / q :=
    le_of_mul_le_mul_left htarget_mul hNm1pos
  simpa [p, q] using hp

end PlowDimRepresentedHyperplaneFrame

/-- Proposition 3.2 for a uniformly random represented hyperplane index: for `u ≠ 0`, the
probability that the direction carrier of the hyperplane contains the embedded vector `u`
is at most `1 / |K|`. The base point does not affect the direction, so this reduces to
`PlowDimRepresentedHyperplaneFrame.eventProb_directionCarrier_contains_fixed_nonzero_le_inv_card`. -/
theorem eventProb_plowDimRepresentedHyperplaneIndex_contains_fixed_nonzero_le_inv_card
    (u : Fin (k + 1) → K) (hu : u ≠ 0) :
    eventProb (fun h : PlowDimRepresentedHyperplaneIndex K F k =>
      embeddedSubfieldVector (K := K) (F := F) u ∈
        (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h).directionCarrier) ≤
      1 / (Fintype.card K : ℝ) := by
  classical
  have hbase :
      eventProb (fun data :
          PlowDimRepresentedHyperplaneFrame K F k × ManifoldAmbient F (k + 1) =>
        embeddedSubfieldVector (K := K) (F := F) u ∈
          (data.1.toRepresentedHyperplane (K := K) (F := F) data.2).directionCarrier) =
        eventProb (fun frame : PlowDimRepresentedHyperplaneFrame K F k =>
          embeddedSubfieldVector (K := K) (F := F) u ∈
            frame.directionCarrier (K := K) (F := F)) := by
    calc
      eventProb (fun data :
          PlowDimRepresentedHyperplaneFrame K F k × ManifoldAmbient F (k + 1) =>
        embeddedSubfieldVector (K := K) (F := F) u ∈
          (data.1.toRepresentedHyperplane (K := K) (F := F) data.2).directionCarrier)
          =
          eventProb (fun data :
              PlowDimRepresentedHyperplaneFrame K F k × ManifoldAmbient F (k + 1) =>
            embeddedSubfieldVector (K := K) (F := F) u ∈
              data.1.directionCarrier (K := K) (F := F)) := by
            rfl
      _ =
          eventProb (fun frame : PlowDimRepresentedHyperplaneFrame K F k =>
            embeddedSubfieldVector (K := K) (F := F) u ∈
              frame.directionCarrier (K := K) (F := F)) :=
            eventProb_prod_fst_eq
              (A := PlowDimRepresentedHyperplaneFrame K F k)
              (B := ManifoldAmbient F (k + 1))
              (fun frame : PlowDimRepresentedHyperplaneFrame K F k =>
                embeddedSubfieldVector (K := K) (F := F) u ∈
                  frame.directionCarrier (K := K) (F := F))
  calc
    eventProb (fun h : PlowDimRepresentedHyperplaneIndex K F k =>
      embeddedSubfieldVector (K := K) (F := F) u ∈
        (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h).directionCarrier)
        =
          eventProb (fun data :
              PlowDimRepresentedHyperplaneFrame K F k × ManifoldAmbient F (k + 1) =>
            embeddedSubfieldVector (K := K) (F := F) u ∈
              (data.1.toRepresentedHyperplane (K := K) (F := F) data.2).directionCarrier) := by
          refine
            eventProb_equiv
              (plowDimRepresentedHyperplaneIndexEquivFrameBase (K := K) (F := F) (k := k))
              _ _ ?_
          intro h
          rfl
    _ =
          eventProb (fun frame : PlowDimRepresentedHyperplaneFrame K F k =>
            embeddedSubfieldVector (K := K) (F := F) u ∈
              frame.directionCarrier (K := K) (F := F)) := hbase
    _ ≤ 1 / (Fintype.card K : ℝ) :=
          PlowDimRepresentedHyperplaneFrame.eventProb_directionCarrier_contains_fixed_nonzero_le_inv_card
            (K := K) (F := F) (k := k) u hu

end

end
end PCP.MRLowDegree
