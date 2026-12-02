import PCP.MRLowDegree.DimensionInduction.GoingUp.Geometry
import PCP.MRLowDegree.Section4.Flats
import Probability.Events.ProductConditioning

/-!
# Hyperplane restrictions of the fixed-core surface

The hyperplane-restriction part of Claim 9.1.2 in the proof of Lemma 9.1 of Moshkovitz–Raz (MR),
*Sub-constant error low degree test of almost-linear size*, for the fixed-core surface. A
represented ambient hyperplane is a `SubfieldAffineFlat K F k (k+1)`. The lower-dimensional
surface on a hyperplane is defined by lifting each `k`-dimensional represented plane sample
into the ambient fixed-core plane-point sampler, rather than as the surface of another
deterministic space-point oracle in dimension `k`.

The file proves:

* local directions and plane samples lift through the represented chart, injectively, and
  the lift preserves degenerate direction pairs;
* for `k ≥ 2`, the number of represented hyperplanes supporting an ambient sample with
  independent directions is the same for all such samples
  (`plowDimRepresentedHyperplaneSupportCount_constant_on_nonbad`);
* the product sampler (a uniform hyperplane, then a uniform sample in its chart) is not the
  ambient sampler (`not_forall_eventProb_plowDimRepresentedHyperplaneProductLift_eq_planePoint`):
  it gives degenerate direction pairs more weight (a zero first direction has probability
  `|K|^-k` instead of `|K|^-(k+1)`). Still, the ambient fixed-core consistency is at most the
  average of the restricted consistencies
  (`plowDimFixedCoreHyperplane_consistency_le_average_restrictedConsistency`);
* accepted and explained restricted samples force point agreement in the hyperplane chart,
  so the restricted accepted-and-explained mass is at most the restricted point agreement;
* the line samplers and success predicates of Section 8 for these restrictions.

The flat geometry of each restricted hyperplane (the induction hypothesis of Claim 9.1.2) is a
hypothesis of `plowDimFixedCoreHyperplaneRestrictionGeometry_of_restrictedPlaneOracleFlatGeometry`.
-/

namespace PCP.MRLowDegree
section
open DHK PCP.MRLowDegree.Section9

open PCP.Graph

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller Codes.ReedMuller Probability PCP.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {k d0 : ℕ}

namespace SubfieldAffineFlat

variable {m : ℕ}

/-- The `Fintype` instance on represented subfield affine flats over finite fields, transported
from the pairs (base, independent direction frame). -/
@[reducible]
def fintypeOfFiniteFields : Fintype (SubfieldAffineFlat K F k m) := by
  classical
  let model := {bd : (Fin m → F) × (Fin k → Fin m → K) //
    LinearIndependent F (fun i : Fin k =>
      embeddedSubfieldVector (K := K) (F := F) (bd.2 i))}
  let e : SubfieldAffineFlat K F k m ≃ model :=
    { toFun := fun s => ⟨(s.base, s.direction), s.independent⟩
      invFun := fun bd =>
        { base := bd.1.1
          direction := bd.1.2
          independent := bd.2 }
      left_inv := by
        intro s
        cases s
        rfl
      right_inv := by
        intro bd
        cases bd
        rfl }
  exact Fintype.ofEquiv model e.symm

/-- The subfield direction in the ambient chart induced by coordinate direction `u`. -/
def liftDirection (s : SubfieldAffineFlat K F k m) (u : ManifoldDirection K k) :
    ManifoldDirection K m :=
  fun j => ∑ i : Fin k, u i * s.direction i j

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem embeddedSubfieldVector_liftDirection
    (s : SubfieldAffineFlat K F k m) (u : ManifoldDirection K k) :
    embeddedSubfieldVector (K := K) (F := F) (s.liftDirection u) =
      s.directionVector (fun i => algebraMap K F (u i)) := by
  ext j
  simp [liftDirection, embeddedSubfieldVector, directionVector,
    subfieldCoordinateCombination, map_sum, map_mul]

/-- Lift a represented plane sample from the chart of `s` to the ambient space. -/
def liftPlanePointSample
    (s : SubfieldAffineFlat K F k m)
    (sample : PlowDimPlanePointSample K F k) :
    PlowDimPlanePointSample K F m :=
  (s.point sample.1, s.liftDirection sample.2.1, s.liftDirection sample.2.2)

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem liftPlanePointSample_base
    (s : SubfieldAffineFlat K F k m)
    (sample : PlowDimPlanePointSample K F k) :
    (s.liftPlanePointSample sample).1 = s.point sample.1 :=
  rfl

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem liftPlanePointSample_dir_one
    (s : SubfieldAffineFlat K F k m)
    (sample : PlowDimPlanePointSample K F k) :
    (s.liftPlanePointSample sample).2.1 = s.liftDirection sample.2.1 :=
  rfl

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem liftPlanePointSample_dir_two
    (s : SubfieldAffineFlat K F k m)
    (sample : PlowDimPlanePointSample K F k) :
    (s.liftPlanePointSample sample).2.2 = s.liftDirection sample.2.2 :=
  rfl

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem liftDirection_zero (s : SubfieldAffineFlat K F k m) :
    s.liftDirection 0 = 0 := by
  ext j
  simp [liftDirection]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem liftDirection_smul
    (s : SubfieldAffineFlat K F k m) (a : K) (u : ManifoldDirection K k) :
    s.liftDirection (a • u) = a • s.liftDirection u := by
  ext j
  simp [liftDirection, Finset.mul_sum, mul_assoc]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The represented chart embeds subfield directions injectively. -/
theorem liftDirection_injective (s : SubfieldAffineFlat K F k m) :
    Function.Injective s.liftDirection := by
  intro u v huv
  have hemb :
      s.directionVector (fun i => algebraMap K F (u i)) =
        s.directionVector (fun i => algebraMap K F (v i)) := by
    rw [← embeddedSubfieldVector_liftDirection s u,
      ← embeddedSubfieldVector_liftDirection s v, huv]
  have hcoeff :=
    (s.directionVector_eq_iff
      (fun i => algebraMap K F (u i))
      (fun i => algebraMap K F (v i))).1 hemb
  funext i
  exact (RingHom.injective (algebraMap K F)) (congrFun hcoeff i)

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Lifting a represented plane sample into a represented affine flat preserves the
degenerate-direction predicate `manifoldDirectionPairBad`.
-/
theorem manifoldDirectionPairBad_liftPlanePointSample_iff
    (s : SubfieldAffineFlat K F k m)
    (sample : PlowDimPlanePointSample K F k) :
    manifoldDirectionPairBad (K := K) (F := F) (m := m)
        (s.liftPlanePointSample sample) ↔
      manifoldDirectionPairBad (K := K) (F := F) (m := k) sample := by
  classical
  constructor
  · intro hbad
    rcases hbad with hzero | hspan
    · left
      apply s.liftDirection_injective
      simpa [liftPlanePointSample] using hzero
    · right
      rw [Submodule.mem_span_singleton] at hspan ⊢
      rcases hspan with ⟨a, ha⟩
      refine ⟨a, ?_⟩
      apply s.liftDirection_injective
      rw [liftDirection_smul]
      simpa [liftPlanePointSample] using ha
  · intro hbad
    rcases hbad with hzero | hspan
    · left
      simp [liftPlanePointSample, hzero]
    · right
      rw [Submodule.mem_span_singleton] at hspan ⊢
      rcases hspan with ⟨a, ha⟩
      refine ⟨a, ?_⟩
      simpa [liftPlanePointSample, liftDirection_smul] using congrArg s.liftDirection ha

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Lifting a represented plane sample through a fixed flat is injective. -/
theorem liftPlanePointSample_injective (s : SubfieldAffineFlat K F k m) :
    Function.Injective s.liftPlanePointSample := by
  intro sample sample' hsample
  apply Prod.ext
  · exact s.point_injective (congrArg Prod.fst hsample)
  · apply Prod.ext
    · exact s.liftDirection_injective
        (congrArg (fun sample : PlowDimPlanePointSample K F m => sample.2.1) hsample)
    · exact s.liftDirection_injective
        (congrArg (fun sample : PlowDimPlanePointSample K F m => sample.2.2) hsample)

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
An ambient represented plane sample is supported by a represented flat when
its base point lies in the affine carrier and both subfield directions lie in
the flat's subfield direction carrier.
-/
def SupportsPlanePointSample
    (s : SubfieldAffineFlat K F k m)
    (sample : PlowDimPlanePointSample K F m) : Prop :=
  sample.1 ∈ s.carrier ∧
    embeddedSubfieldVector (K := K) (F := F) sample.2.1 ∈ s.subfieldDirectionCarrier ∧
      embeddedSubfieldVector (K := K) (F := F) sample.2.2 ∈ s.subfieldDirectionCarrier

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Support is exactly existence of coordinates in the represented hyperplane
chart that lift to the ambient plane sample.
-/
theorem supportsPlanePointSample_iff_exists_lift
    (s : SubfieldAffineFlat K F k m)
    (sample : PlowDimPlanePointSample K F m) :
    s.SupportsPlanePointSample sample ↔
      ∃ sample' : PlowDimPlanePointSample K F k, s.liftPlanePointSample sample' = sample := by
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨⟨u, hu⟩, ⟨v, hv⟩⟩⟩
    refine ⟨(x, u, v), ?_⟩
    apply Prod.ext
    · exact hx
    · apply Prod.ext
      · apply embeddedSubfieldVector_injective (K := K) (F := F)
        change embeddedSubfieldVector (K := K) (F := F) (s.liftDirection u) =
          embeddedSubfieldVector (K := K) (F := F) sample.2.1
        rw [SubfieldAffineFlat.embeddedSubfieldVector_liftDirection]
        simpa using hu
      · apply embeddedSubfieldVector_injective (K := K) (F := F)
        change embeddedSubfieldVector (K := K) (F := F) (s.liftDirection v) =
          embeddedSubfieldVector (K := K) (F := F) sample.2.2
        rw [SubfieldAffineFlat.embeddedSubfieldVector_liftDirection]
        simpa using hv
  · rintro ⟨sample', hsample'⟩
    rw [← hsample']
    refine ⟨s.point_mem_carrier sample'.1, ?_, ?_⟩
    · refine ⟨sample'.2.1, ?_⟩
      exact (SubfieldAffineFlat.embeddedSubfieldVector_liftDirection
        (K := K) (F := F) s sample'.2.1).symm
    · refine ⟨sample'.2.2, ?_⟩
      exact (SubfieldAffineFlat.embeddedSubfieldVector_liftDirection
        (K := K) (F := F) s sample'.2.2).symm

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
For a fixed represented flat and ambient sample, the lifting coordinates are
unique whenever they exist.
-/
theorem existsUnique_liftPlanePointSample_of_supports
    (s : SubfieldAffineFlat K F k m)
    (sample : PlowDimPlanePointSample K F m)
    (hsupport : s.SupportsPlanePointSample sample) :
    ∃! sample' : PlowDimPlanePointSample K F k, s.liftPlanePointSample sample' = sample := by
  rcases (s.supportsPlanePointSample_iff_exists_lift sample).1 hsupport with
    ⟨sample', hsample'⟩
  refine ⟨sample', hsample', ?_⟩
  intro sample'' hsample''
  exact s.liftPlanePointSample_injective (hsample''.trans hsample'.symm)

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Fixed-core base recovery commutes with a represented hyperplane chart, up to
the unavoidable scaling of the affine base by the nonzero core coordinate.
-/
theorem planePointBasePointFromQuery_lift
    (s : SubfieldAffineFlat K F k m)
    (x : ManifoldAmbient F k)
    (c : PlanePointFixedCore F)
    (u v : ManifoldDirection K k) :
    planePointBasePointFromQuery (K := K) (F := F) (m := m)
        (s.point x) c (s.liftDirection u) (s.liftDirection v) =
      ((c.1 : F)⁻¹) • s.base +
        s.directionVector
          (planePointBasePointFromQuery (K := K) (F := F) (m := k) x c u v) := by
  ext j
  simp [planePointBasePointFromQuery, point, directionVector,
    subfieldCoordinateCombination, liftDirection, embeddedDirection,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.mul_sum, mul_assoc]
  have hsum :
      (∑ i : Fin k,
          (↑c.1)⁻¹ *
            ((x i - c.2.1 * algebraMap K F (u i) -
                  c.2.2 * algebraMap K F (v i)) *
                algebraMap K F (s.direction i j))) =
        (↑c.1)⁻¹ *
          ((∑ i : Fin k, x i * algebraMap K F (s.direction i j)) -
            (∑ i : Fin k,
              c.2.1 * (algebraMap K F (u i) * algebraMap K F (s.direction i j))) -
            (∑ i : Fin k,
              c.2.2 * (algebraMap K F (v i) * algebraMap K F (s.direction i j)))) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  rw [hsum]
  ring

end SubfieldAffineFlat

omit [Field F] [Algebra K F] [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The `K`-span generated by a pair of subfield directions. -/
def plowDimDirectionPairSpan {m : ℕ}
    (u v : ManifoldDirection K m) : Submodule K (ManifoldDirection K m) :=
  Submodule.span K ({u, v} : Set (ManifoldDirection K m))

omit [Field F] [Algebra K F] [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
On the nonbad locus, the two sampled `K`-directions span a two-dimensional
subspace.  This is the finite-geometric form of the sampler's
nondegeneracy predicate.
-/
theorem plowDimDirectionPairSpan_finrank_eq_two_of_not_bad {m : ℕ}
    {u v : ManifoldDirection K m}
    (hnotbad : ¬ (u = 0 ∨ v ∈ (K ∙ u))) :
    Module.finrank K (plowDimDirectionPairSpan (K := K) u v) = 2 := by
  classical
  have hu_ne : u ≠ 0 := by
    intro hu
    exact hnotbad (Or.inl hu)
  have hv_not_mem : v ∉ (K ∙ u) := by
    intro hv
    exact hnotbad (Or.inr hv)
  have huv_ne : u ≠ v := by
    intro huv
    apply hv_not_mem
    rw [← huv]
    exact Submodule.mem_span_singleton_self u
  have hli :
      LinearIndepOn K (id : ManifoldDirection K m → ManifoldDirection K m)
        ({u, v} : Set (ManifoldDirection K m)) := by
    rw [linearIndepOn_pair_iff
      (v := (id : ManifoldDirection K m → ManifoldDirection K m)) huv_ne hu_ne]
    intro c hc
    apply hv_not_mem
    exact (Submodule.mem_span_singleton).2 ⟨c, hc⟩
  calc
    Module.finrank K (plowDimDirectionPairSpan (K := K) u v)
        = ({u, v} : Set (ManifoldDirection K m)).toFinset.card := by
          exact finrank_span_set_eq_card hli
    _ = 2 := by
      simp [Set.toFinset_insert, Set.toFinset_singleton, huv_ne]

namespace SubfieldAffineFlat

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The `K`-linear direction submodule generated by a represented subfield flat. -/
def directionSubmodule (s : SubfieldAffineFlat K F k m) : Submodule K (Fin m → K) :=
  Submodule.span K (Set.range s.direction)

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The represented directions are already linearly independent over the subfield. -/
theorem direction_linearIndependent (s : SubfieldAffineFlat K F k m) :
    LinearIndependent K s.direction :=
  linearIndependent_of_linearIndependent_embeddedSubfieldVector
    (K := K) (F := F) (y := s.direction) s.independent

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The direction submodule of a represented `k`-flat has `K`-dimension `k`. -/
theorem directionSubmodule_finrank (s : SubfieldAffineFlat K F k m) :
    Module.finrank K s.directionSubmodule = k := by
  classical
  rw [directionSubmodule]
  calc
    Module.finrank K ↥(Submodule.span K (Set.range s.direction))
        = Fintype.card (Fin k) := finrank_span_eq_card s.direction_linearIndependent
    _ = k := Fintype.card_fin k

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Subfield-direction carrier membership is exactly membership in the `K`-span
of the flat's direction frame.
-/
theorem mem_directionSubmodule_iff_embedded_mem_subfieldDirectionCarrier
    (s : SubfieldAffineFlat K F k m) (u : Fin m → K) :
    u ∈ s.directionSubmodule ↔
      embeddedSubfieldVector (K := K) (F := F) u ∈ s.subfieldDirectionCarrier := by
  classical
  constructor
  · intro hu
    rw [directionSubmodule] at hu
    rw [Submodule.mem_span] at hu
    let p : Submodule K (Fin m → K) :=
      { carrier := {u | embeddedSubfieldVector (K := K) (F := F) u ∈
          s.subfieldDirectionCarrier}
        zero_mem' := by
          change embeddedSubfieldVector (K := K) (F := F) (0 : Fin m → K) ∈
            s.subfieldDirectionCarrier
          refine ⟨0, ?_⟩
          ext j
          simp [SubfieldAffineFlat.directionVector, subfieldCoordinateCombination]
        add_mem' := by
          intro a b ha hb
          rcases ha with ⟨ca, hca⟩
          rcases hb with ⟨cb, hcb⟩
          refine ⟨ca + cb, ?_⟩
          rw [embeddedSubfieldVector_add]
          rw [← hca, ← hcb]
          ext j
          simp [SubfieldAffineFlat.directionVector, subfieldCoordinateCombination, add_mul,
            Finset.sum_add_distrib]
        smul_mem' := by
          intro c a ha
          rcases ha with ⟨ca, hca⟩
          refine ⟨c • ca, ?_⟩
          rw [embeddedSubfieldVector_smul]
          rw [← hca]
          ext j
          simp [SubfieldAffineFlat.directionVector, subfieldCoordinateCombination,
            Finset.mul_sum, mul_assoc] }
    have hrange : Set.range s.direction ⊆ (p : Set (Fin m → K)) := by
      rintro _ ⟨i, rfl⟩
      change embeddedSubfieldVector (K := K) (F := F) (s.direction i) ∈
        s.subfieldDirectionCarrier
      refine ⟨Pi.single i 1, ?_⟩
      change subfieldCoordinateCombination (K := K) (F := F) s.direction
          (fun t => algebraMap K F ((Pi.single i 1 : Fin k → K) t)) =
        embeddedSubfieldVector (K := K) (F := F) (s.direction i)
      rw [subfieldCoordinateCombination_algebraMap_coeff]
      apply congrArg (embeddedSubfieldVector (K := K) (F := F))
      ext j
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _hx hxi
        simp [Pi.single_eq_of_ne hxi]
      · intro hi
        simp at hi
    exact hu p hrange
  · rintro ⟨c, hc⟩
    rw [directionSubmodule]
    change s.directionVector (fun i => algebraMap K F (c i)) =
      embeddedSubfieldVector (K := K) (F := F) u at hc
    have hcomb :
        s.directionVector (fun i => algebraMap K F (c i)) =
          embeddedSubfieldVector (K := K) (F := F)
            (∑ i : Fin k, c i • s.direction i) := by
      simpa [SubfieldAffineFlat.directionVector] using
        subfieldCoordinateCombination_algebraMap_coeff (K := K) (F := F) s.direction c
    have hu_eq : u = ∑ i : Fin k, c i • s.direction i := by
      apply embeddedSubfieldVector_injective (K := K) (F := F)
      rw [← hc, hcomb]
    rw [hu_eq]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, rfl⟩))

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- A pair span lies in a flat's direction module iff both generators do. -/
theorem pairSpan_le_directionSubmodule_iff
    (s : SubfieldAffineFlat K F k m) (u v : ManifoldDirection K m) :
    plowDimDirectionPairSpan (K := K) u v ≤ s.directionSubmodule ↔
      u ∈ s.directionSubmodule ∧ v ∈ s.directionSubmodule := by
  constructor
  · intro hle
    exact ⟨hle (Submodule.subset_span (by simp)), hle (Submodule.subset_span (by simp))⟩
  · rintro ⟨hu, hv⟩
    rw [plowDimDirectionPairSpan]
    refine Submodule.span_le.mpr ?_
    intro z hz
    rcases hz with rfl | rfl
    · exact hu
    · exact hv

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Support of an ambient plane-point sample by a represented flat is exactly:
the base point is in the affine carrier and the `K`-span of the two sampled
directions lies in the flat's direction submodule.
-/
theorem supportsPlanePointSample_iff_mem_carrier_and_pairSpan_le
    (s : SubfieldAffineFlat K F k m)
    (sample : PlowDimPlanePointSample K F m) :
    s.SupportsPlanePointSample sample ↔
      sample.1 ∈ s.carrier ∧
        plowDimDirectionPairSpan (K := K) sample.2.1 sample.2.2 ≤
          s.directionSubmodule := by
  rw [SupportsPlanePointSample, pairSpan_le_directionSubmodule_iff]
  constructor
  · rintro ⟨hx, hu, hv⟩
    exact ⟨hx,
      (s.mem_directionSubmodule_iff_embedded_mem_subfieldDirectionCarrier sample.2.1).2 hu,
      (s.mem_directionSubmodule_iff_embedded_mem_subfieldDirectionCarrier sample.2.2).2 hv⟩
  · rintro ⟨hx, hu, hv⟩
    exact ⟨hx,
      (s.mem_directionSubmodule_iff_embedded_mem_subfieldDirectionCarrier sample.2.1).1 hu,
      (s.mem_directionSubmodule_iff_embedded_mem_subfieldDirectionCarrier sample.2.2).1 hv⟩

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Translate the affine base of a represented flat without changing its directions. -/
def translateBase (s : SubfieldAffineFlat K F k m) (t : Fin m → F) :
    SubfieldAffineFlat K F k m where
  base := s.base + t
  direction := s.direction
  independent := s.independent

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem translateBase_direction (s : SubfieldAffineFlat K F k m) (t : Fin m → F) :
    (s.translateBase t).direction = s.direction :=
  rfl

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem translateBase_directionSubmodule
    (s : SubfieldAffineFlat K F k m) (t : Fin m → F) :
    (s.translateBase t).directionSubmodule = s.directionSubmodule :=
  rfl

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem translateBase_point
    (s : SubfieldAffineFlat K F k m) (t : Fin m → F) (a : Fin k → F) :
    (s.translateBase t).point a = s.point a + t := by
  cases s
  ext j
  simp [translateBase, point, directionVector, Pi.add_apply, add_assoc, add_comm]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem translateBase_zero (s : SubfieldAffineFlat K F k m) :
    s.translateBase 0 = s := by
  cases s
  simp [translateBase]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Translating the base by `t` translates the affine carrier by `t`. -/
theorem mem_translateBase_carrier_iff
    (s : SubfieldAffineFlat K F k m) (t x : Fin m → F) :
    x ∈ (s.translateBase t).carrier ↔ x - t ∈ s.carrier := by
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    rw [translateBase_point]
    ext j
    simp [Pi.add_apply, Pi.sub_apply]
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [translateBase_point, ha]
    ext j
    simp [Pi.add_apply, Pi.sub_apply]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Translating represented flats by a fixed vector is a finite equivalence. -/
def translateBaseEquiv (t : Fin m → F) :
    SubfieldAffineFlat K F k m ≃ SubfieldAffineFlat K F k m where
  toFun s := s.translateBase t
  invFun s := s.translateBase (-t)
  left_inv s := by
    cases s
    simp [translateBase]
  right_inv s := by
    cases s
    simp [translateBase]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
The affine translate of a represented hyperplane that makes fixed-core base
recovery commute with the hyperplane chart.

The translate is forced by `planePointBasePointFromQuery_lift`: fixing the
nonzero core scales the ambient hyperplane base by `c.1⁻¹`, while preserving
the represented directions.
-/
def fixedCorePullbackFlat
    (s : SubfieldAffineFlat K F k m) (c : PlanePointFixedCore F) :
    SubfieldAffineFlat K F k m :=
  s.translateBase (((c.1 : F)⁻¹ • s.base) - s.base)

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Fixed-core base recovery commutes with a represented hyperplane chart after
translating the hyperplane base by the forced core-dependent affine shift.
-/
theorem planePointBasePointFromQuery_lift_fixedCorePullbackFlat
    (s : SubfieldAffineFlat K F k m)
    (x : ManifoldAmbient F k)
    (c : PlanePointFixedCore F)
    (u v : ManifoldDirection K k) :
    planePointBasePointFromQuery (K := K) (F := F) (m := m)
        (s.point x) c (s.liftDirection u) (s.liftDirection v) =
      (s.fixedCorePullbackFlat c).point
        (planePointBasePointFromQuery (K := K) (F := F) (m := k) x c u v) := by
  rw [planePointBasePointFromQuery_lift]
  ext j
  simp [fixedCorePullbackFlat, translateBase, point, directionVector, Pi.add_apply,
    Pi.smul_apply]

end SubfieldAffineFlat

namespace PlowDimPlanePointOracle

variable {m : ℕ}

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Pull an ambient represented plane oracle back to the coordinate chart of a flat. -/
def pullbackSubfieldAffineFlat
    (s : SubfieldAffineFlat K F k m)
    (A : PlowDimPlanePointOracle K F m d0) :
    PlowDimPlanePointOracle K F k d0 where
  poly sample := A (s.liftPlanePointSample sample)
  degree_le sample := A.degree_le (s.liftPlanePointSample sample)

end PlowDimPlanePointOracle

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Pulling a plane oracle back along a represented flat preserves the
plane-vs-point acceptance event exactly.
-/
theorem plowDimPlanePointAccepts_pullbackSubfieldAffineFlat
    {m : ℕ}
    (s : SubfieldAffineFlat K F k m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (sample : PlowDimPlanePointSample K F k) :
    plowDimPlanePointAccepts (K := K) (F := F) (m := k)
        (fun x : ManifoldAmbient F k => B (s.point x))
        (PlowDimPlanePointOracle.pullbackSubfieldAffineFlat
          (K := K) (F := F) (d0 := d0) s A)
        sample ↔
      plowDimPlanePointAccepts (K := K) (F := F) (m := m) B A
        (s.liftPlanePointSample sample) := by
  classical
  unfold plowDimPlanePointAccepts
  simp [PlowDimPlanePointOracle.pullbackSubfieldAffineFlat,
    SubfieldAffineFlat.manifoldDirectionPairBad_liftPlanePointSample_iff]

/-- Represented `k`-dimensional affine hyperplanes in `F^(k+1)`. -/
abbrev PlowDimRepresentedHyperplane (K F : Type*) [Field K] [Field F] [Algebra K F]
    (k : ℕ) :=
  SubfieldAffineFlat K F k (k + 1)

/-- Finite type of represented ambient hyperplanes. -/
@[reducible]
def plowDimRepresentedHyperplaneFintype :
    Fintype (PlowDimRepresentedHyperplane K F k) :=
  SubfieldAffineFlat.fintypeOfFiniteFields (K := K) (F := F) (k := k) (m := k + 1)

/--
A finite index type `Fin N` for represented hyperplanes, where `N` is their number.

`PlowDimFixedCoreHyperplaneRestrictionSamplerEquivalence` takes `Hyperplane : Type`, so
hyperplanes are indexed by this type and decoded through `plowDimRepresentedHyperplaneEquivIndex`.
-/
abbrev PlowDimRepresentedHyperplaneIndex
    (K F : Type*) [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F]
    (k : ℕ) :=
  Fin (@Fintype.card (PlowDimRepresentedHyperplane K F k)
    (plowDimRepresentedHyperplaneFintype (K := K) (F := F) (k := k)))

/-- Equivalence between represented hyperplanes and their small finite index type. -/
def plowDimRepresentedHyperplaneEquivIndex :
    PlowDimRepresentedHyperplane K F k ≃ PlowDimRepresentedHyperplaneIndex K F k := by
  classical
  letI := plowDimRepresentedHyperplaneFintype (K := K) (F := F) (k := k)
  exact Fintype.equivFin _

/-- Decode a small hyperplane index to its represented affine hyperplane. -/
def plowDimRepresentedHyperplaneOfIndex
    (i : PlowDimRepresentedHyperplaneIndex K F k) :
    PlowDimRepresentedHyperplane K F k :=
  (plowDimRepresentedHyperplaneEquivIndex (K := K) (F := F) (k := k)).symm i

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The coordinate hyperplane spanned by the first `k` standard axes in `F^(k+1)`. -/
def plowDimStandardRepresentedHyperplane :
    PlowDimRepresentedHyperplane K F k where
  base := 0
  direction := fun i : Fin k => Pi.single (Fin.castSucc i) (1 : K)
  independent := by
    change LinearIndependent F
      ((fun i : Fin (k + 1) =>
          embeddedSubfieldVector (K := K) (F := F) (Pi.single i (1 : K))) ∘
        fun i : Fin k => Fin.castSucc i)
    exact (linearIndependent_embeddedSubfieldVector_single_one (K := K) (F := F) (k + 1)).comp
      (fun i : Fin k => Fin.castSucc i) (Fin.castSucc_injective k)

omit [DecidableEq F] [Fintype Fˣ] in
/-- The finite represented-hyperplane index is nonempty. -/
theorem plowDimRepresentedHyperplaneIndex_nonempty :
    Nonempty (PlowDimRepresentedHyperplaneIndex K F k) := by
  exact
    ⟨(plowDimRepresentedHyperplaneEquivIndex (K := K) (F := F) (k := k))
      (plowDimStandardRepresentedHyperplane (K := K) (F := F) (k := k))⟩

omit [DecidableEq F] [Fintype Fˣ] in
/-- Uniform averages over the finite hyperplane index are averages over the represented flats. -/
theorem avg_plowDimRepresentedHyperplaneIndex_eq
    (φ : PlowDimRepresentedHyperplane K F k → ℝ) :
    Probability.avg (fun i : PlowDimRepresentedHyperplaneIndex K F k =>
      φ (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i)) =
      @Probability.avg (PlowDimRepresentedHyperplane K F k)
        (plowDimRepresentedHyperplaneFintype (K := K) (F := F) (k := k)) φ := by
  classical
  simpa [plowDimRepresentedHyperplaneOfIndex] using
    @spacePointUniformAvg_equiv
      (PlowDimRepresentedHyperplaneIndex K F k)
      (PlowDimRepresentedHyperplane K F k)
      inferInstance
      (plowDimRepresentedHyperplaneFintype (K := K) (F := F) (k := k))
      (plowDimRepresentedHyperplaneEquivIndex (K := K) (F := F) (k := k)).symm
      φ

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
The point-projection incidence for represented hyperplanes is a product:
choosing a represented hyperplane and a chart point is equivalent to choosing
the ambient point first, together with the translated hyperplane through the
origin.  This is the finite geometric symmetry behind the Section 8 uniformity
calculation.
-/
def plowDimRepresentedHyperplanePointProjectionEquiv :
    (PlowDimRepresentedHyperplane K F k × ManifoldAmbient F k) ≃
      ManifoldAmbient F (k + 1) ×
        {h : PlowDimRepresentedHyperplane K F k //
          (0 : ManifoldAmbient F (k + 1)) ∈ h.carrier} where
  toFun sample :=
    let z : ManifoldAmbient F (k + 1) := sample.1.point sample.2
    (z, ⟨sample.1.translateBase (-z), by
      refine ⟨sample.2, ?_⟩
      rw [SubfieldAffineFlat.translateBase_point]
      ext j
      simp [z]⟩)
  invFun sample :=
    let a : ManifoldAmbient F k :=
      Classical.choose
        (SubfieldAffineFlat.existsUnique_coordinate_of_mem_carrier
          (K := K) (F := F) sample.2.1 sample.2.2)
    (sample.2.1.translateBase sample.1, a)
  left_inv := by
    intro sample
    rcases sample with ⟨h, a⟩
    apply Prod.ext
    · change (h.translateBase (-(h.point a))).translateBase (h.point a) = h
      cases h
      simp [SubfieldAffineFlat.translateBase]
    · let h0 : PlowDimRepresentedHyperplane K F k := h.translateBase (-(h.point a))
      let a0 : ManifoldAmbient F k :=
        Classical.choose
          (SubfieldAffineFlat.existsUnique_coordinate_of_mem_carrier
            (K := K) (F := F) h0
            (show (0 : ManifoldAmbient F (k + 1)) ∈ h0.carrier by
              refine ⟨a, ?_⟩
              change h0.point a = 0
              simp [h0]))
      change a0 = a
      have ha0 :
          h0.point a0 = (0 : ManifoldAmbient F (k + 1)) :=
        (Classical.choose_spec
          (SubfieldAffineFlat.existsUnique_coordinate_of_mem_carrier
            (K := K) (F := F) h0
            (show (0 : ManifoldAmbient F (k + 1)) ∈ h0.carrier by
              refine ⟨a, ?_⟩
              change h0.point a = 0
              simp [h0]))).1
      have ha :
          h0.point a = (0 : ManifoldAmbient F (k + 1)) := by
        simp [h0]
      exact h0.point_injective (ha0.trans ha.symm)
  right_inv := by
    intro sample
    rcases sample with ⟨z, h0⟩
    apply Prod.ext
    · let a0 : ManifoldAmbient F k :=
        Classical.choose
          (SubfieldAffineFlat.existsUnique_coordinate_of_mem_carrier
            (K := K) (F := F) h0.1 h0.2)
      change (h0.1.translateBase z).point a0 = z
      have ha0 :
          h0.1.point a0 = (0 : ManifoldAmbient F (k + 1)) :=
        (Classical.choose_spec
          (SubfieldAffineFlat.existsUnique_coordinate_of_mem_carrier
            (K := K) (F := F) h0.1 h0.2)).1
      rw [SubfieldAffineFlat.translateBase_point, ha0]
      ext j
      simp
    · apply Subtype.ext
      let a0 : ManifoldAmbient F k :=
        Classical.choose
          (SubfieldAffineFlat.existsUnique_coordinate_of_mem_carrier
            (K := K) (F := F) h0.1 h0.2)
      have hz :
          (h0.1.translateBase z).point a0 = z := by
        have ha0 :
            h0.1.point a0 = (0 : ManifoldAmbient F (k + 1)) :=
          (Classical.choose_spec
            (SubfieldAffineFlat.existsUnique_coordinate_of_mem_carrier
              (K := K) (F := F) h0.1 h0.2)).1
        rw [SubfieldAffineFlat.translateBase_point, ha0]
        ext j
        simp
      change (h0.1.translateBase z).translateBase
          (-((h0.1.translateBase z).point a0)) = h0.1
      rw [hz]
      cases h0.1
      simp [SubfieldAffineFlat.translateBase]

omit [DecidableEq F] [Fintype Fˣ] in
/--
The `Surface` of a point word `B` and an arbitrary represented plane-point oracle `A`.

Restricting the fixed-core surface to a represented hyperplane gives a surface of this form,
with a lower-dimensional point word and a pulled-back plane oracle that need not come from a
`DeterministicSpacePointOracle`.
-/
def plowDimPlanePointOracleSurface {m : ℕ}
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0) :
    Surface F m where
  consistency :=
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
      plowDimPlanePointAccepts (K := K) (F := F) (m := m) B A sample)
  pointAgreement := lowDegreeAgreementProb B
  pointAgreement_nonneg := fun _P => eventProb_nonneg _
  planeExplainedMass := fun P =>
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
      A sample = plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := m) P sample)
  acceptExplainedMass := fun P =>
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
      plowDimPlanePointAccepts (K := K) (F := F) (m := m) B A sample ∧
        A sample = plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := m) P sample)

omit [DecidableEq F] [Fintype Fˣ] in
/--
The fixed-core patched surface is the plane-oracle surface for the patched
fixed-core plane oracle.
-/
theorem plowDimLemma9FixedCorePatchedSurface_eq_planePointOracleSurface {m : ℕ}
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F) :
    plowDimLemma9FixedCorePatchedSurface
        (K := K) (F := F) (m := m) (d0 := d0) B A c =
      plowDimPlanePointOracleSurface
        (K := K) (F := F) (m := m) (d0 := d0) B
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := m) (d0 := d0) B A c) := by
  simp [plowDimLemma9FixedCorePatchedSurface, plowDimPlanePointOracleSurface,
    plowDimLemma9FixedCorePatchedConsistency]
  constructor

/-- The lifted fixed-core acceptance mass inside a represented hyperplane. -/
def plowDimFixedCoreHyperplaneRestrictedConsistency
    (h : PlowDimRepresentedHyperplane K F k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F) : ℝ :=
  eventProb (fun sample : PlowDimPlanePointSample K F k =>
    plowDimPlanePointAccepts (K := K) (F := F) (m := k + 1) B
      (deterministicPlanePointOracleOfSpacePointAtCorePatched
        (K := K) (F := F) (m := k + 1) (d0 := d0) B A c)
      (h.liftPlanePointSample sample))

omit [DecidableEq F] [Fintype Fˣ] in
/--
Restricted consistency is the coordinate plane-vs-point consistency of the
ambient fixed-core plane oracle pulled back through the hyperplane chart.
-/
theorem plowDimFixedCoreHyperplaneRestrictedConsistency_eq_pullback
    (h : PlowDimRepresentedHyperplane K F k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F) :
    plowDimFixedCoreHyperplaneRestrictedConsistency
        (K := K) (F := F) (d0 := d0) h B A c =
      eventProb (fun sample : PlowDimPlanePointSample K F k =>
        plowDimPlanePointAccepts (K := K) (F := F) (m := k)
          (fun x : ManifoldAmbient F k => B (h.point x))
          (PlowDimPlanePointOracle.pullbackSubfieldAffineFlat
            (K := K) (F := F) (d0 := d0) h
            (deterministicPlanePointOracleOfSpacePointAtCorePatched
              (K := K) (F := F) (m := k + 1) (d0 := d0) B A c))
          sample) := by
  classical
  unfold plowDimFixedCoreHyperplaneRestrictedConsistency eventProb
  apply congrArg Probability.avg
  funext sample
  have hiff :=
    plowDimPlanePointAccepts_pullbackSubfieldAffineFlat
      (K := K) (F := F) (d0 := d0) h B
      (deterministicPlanePointOracleOfSpacePointAtCorePatched
        (K := K) (F := F) (m := k + 1) (d0 := d0) B A c)
      sample
  by_cases hpull :
      plowDimPlanePointAccepts (K := K) (F := F) (m := k)
        (fun x : ManifoldAmbient F k => B (h.point x))
        (PlowDimPlanePointOracle.pullbackSubfieldAffineFlat
          (K := K) (F := F) (d0 := d0) h
          (deterministicPlanePointOracleOfSpacePointAtCorePatched
            (K := K) (F := F) (m := k + 1) (d0 := d0) B A c))
        sample
  · have hamb := hiff.1 hpull
    simp [hpull, hamb]
  · have hamb :
        ¬ plowDimPlanePointAccepts (K := K) (F := F) (m := k + 1) B
          (deterministicPlanePointOracleOfSpacePointAtCorePatched
            (K := K) (F := F) (m := k + 1) (d0 := d0) B A c)
          (h.liftPlanePointSample sample) := by
      intro hamb
      exact hpull (hiff.2 hamb)
    simp [hpull, hamb]

/-- Point agreement in the coordinate chart of a represented hyperplane. -/
def plowDimFixedCoreHyperplaneRestrictedPointAgreement
    (h : PlowDimRepresentedHyperplane K F k)
    (B : ManifoldAmbient F (k + 1) → F)
    (P : MvPolynomial (Fin k) F) : ℝ :=
  eventProb (fun x : ManifoldAmbient F k => B (h.point x) = MvPolynomial.eval x P)

/--
A coordinate polynomial explains a lifted ambient fixed-core plane sample when
the ambient patched plane answer is exactly the represented restriction of
that coordinate polynomial.
-/
def plowDimFixedCoreHyperplaneExplains
    (h : PlowDimRepresentedHyperplane K F k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin k) F)
    (sample : PlowDimPlanePointSample K F k) : Prop :=
  deterministicPlanePointOracleOfSpacePointAtCorePatched
      (K := K) (F := F) (m := k + 1) (d0 := d0) B A c
      (h.liftPlanePointSample sample) =
    plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := k) P sample

/-- Lifted local explanation mass inside a represented hyperplane. -/
def plowDimFixedCoreHyperplaneRestrictedPlaneExplainedMass
    (h : PlowDimRepresentedHyperplane K F k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin k) F) : ℝ :=
  eventProb (fun sample : PlowDimPlanePointSample K F k =>
    plowDimFixedCoreHyperplaneExplains
      (K := K) (F := F) (d0 := d0) h B A c P sample)

/-- Lifted accepted-and-explained mass inside a represented hyperplane. -/
def plowDimFixedCoreHyperplaneRestrictedAcceptExplainedMass
    (h : PlowDimRepresentedHyperplane K F k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin k) F) : ℝ :=
  eventProb (fun sample : PlowDimPlanePointSample K F k =>
    plowDimPlanePointAccepts (K := K) (F := F) (m := k + 1) B
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := k + 1) (d0 := d0) B A c)
        (h.liftPlanePointSample sample) ∧
      plowDimFixedCoreHyperplaneExplains
        (K := K) (F := F) (d0 := d0) h B A c P sample)

omit [DecidableEq F] [Fintype Fˣ] in
/--
The lower-dimensional plane oracle obtained by pulling the ambient patched
fixed-core plane oracle back through a represented hyperplane chart.
-/
def plowDimFixedCoreHyperplaneRestrictedPlaneOracle
    (h : PlowDimRepresentedHyperplane K F k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F) :
    PlowDimPlanePointOracle K F k d0 :=
  PlowDimPlanePointOracle.pullbackSubfieldAffineFlat
    (K := K) (F := F) (d0 := d0) h
    (deterministicPlanePointOracleOfSpacePointAtCorePatched
      (K := K) (F := F) (m := k + 1) (d0 := d0) B A c)

omit [DecidableEq F] [Fintype Fˣ] in
/--
The lower-dimensional plane-oracle surface obtained by restricting the
fixed-core sampler to one represented hyperplane.
-/
def plowDimFixedCoreHyperplaneRestrictedPlaneOracleSurface
    (h : PlowDimRepresentedHyperplane K F k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F) :
    Surface F k :=
  plowDimPlanePointOracleSurface
    (K := K) (F := F) (m := k) (d0 := d0)
    (fun x : ManifoldAmbient F k => B (h.point x))
    (plowDimFixedCoreHyperplaneRestrictedPlaneOracle
      (K := K) (F := F) (d0 := d0) h B A c)

/--
The lower-dimensional surface obtained by restricting the ambient
fixed-core sampler to a represented hyperplane.
-/
def plowDimFixedCoreHyperplaneRestrictedSurface
    (h : PlowDimRepresentedHyperplane K F k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F) :
    Surface F k where
  consistency :=
    plowDimFixedCoreHyperplaneRestrictedConsistency
      (K := K) (F := F) (d0 := d0) h B A c
  pointAgreement :=
    plowDimFixedCoreHyperplaneRestrictedPointAgreement (K := K) (F := F) h B
  pointAgreement_nonneg := fun _P => eventProb_nonneg _
  planeExplainedMass :=
    plowDimFixedCoreHyperplaneRestrictedPlaneExplainedMass
      (K := K) (F := F) (d0 := d0) h B A c
  acceptExplainedMass :=
    plowDimFixedCoreHyperplaneRestrictedAcceptExplainedMass
      (K := K) (F := F) (d0 := d0) h B A c

omit [DecidableEq F] [Fintype Fˣ] in
/-- Restricted consistency is exactly the consistency of the pulled-back plane oracle. -/
theorem plowDimFixedCoreHyperplaneRestrictedConsistency_eq_restrictedPlaneOracle
    (h : PlowDimRepresentedHyperplane K F k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F) :
    plowDimFixedCoreHyperplaneRestrictedConsistency
        (K := K) (F := F) (d0 := d0) h B A c =
      eventProb (fun sample : PlowDimPlanePointSample K F k =>
        plowDimPlanePointAccepts (K := K) (F := F) (m := k)
          (fun x : ManifoldAmbient F k => B (h.point x))
          (plowDimFixedCoreHyperplaneRestrictedPlaneOracle
            (K := K) (F := F) (d0 := d0) h B A c)
          sample) := by
  simpa [plowDimFixedCoreHyperplaneRestrictedPlaneOracle] using
    plowDimFixedCoreHyperplaneRestrictedConsistency_eq_pullback
      (K := K) (F := F) (d0 := d0) h B A c

omit [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- Restricted point agreement is ordinary low-degree agreement in chart coordinates. -/
theorem plowDimFixedCoreHyperplaneRestrictedPointAgreement_eq_lowDegreeAgreementProb
    (h : PlowDimRepresentedHyperplane K F k)
    (B : ManifoldAmbient F (k + 1) → F)
    (P : MvPolynomial (Fin k) F) :
    plowDimFixedCoreHyperplaneRestrictedPointAgreement (K := K) (F := F) h B P =
      lowDegreeAgreementProb (fun x : ManifoldAmbient F k => B (h.point x)) P := by
  rfl

omit [DecidableEq F] [Fintype Fˣ] in
/-- Restricted explanation mass is explanation by the pulled-back plane oracle. -/
theorem plowDimFixedCoreHyperplaneRestrictedPlaneExplainedMass_eq_restrictedPlaneOracle
    (h : PlowDimRepresentedHyperplane K F k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin k) F) :
    plowDimFixedCoreHyperplaneRestrictedPlaneExplainedMass
        (K := K) (F := F) (d0 := d0) h B A c P =
      eventProb (fun sample : PlowDimPlanePointSample K F k =>
        plowDimFixedCoreHyperplaneRestrictedPlaneOracle
            (K := K) (F := F) (d0 := d0) h B A c sample =
          plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := k) P sample) := by
  rfl

omit [DecidableEq F] [Fintype Fˣ] in
/--
Restricted accepted-and-explained mass is the pulled-back plane-oracle
acceptance event together with pulled-back explanation.
-/
theorem plowDimFixedCoreHyperplaneRestrictedAcceptExplainedMass_eq_restrictedPlaneOracle
    (h : PlowDimRepresentedHyperplane K F k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin k) F) :
    plowDimFixedCoreHyperplaneRestrictedAcceptExplainedMass
        (K := K) (F := F) (d0 := d0) h B A c P =
      eventProb (fun sample : PlowDimPlanePointSample K F k =>
        plowDimPlanePointAccepts (K := K) (F := F) (m := k)
            (fun x : ManifoldAmbient F k => B (h.point x))
            (plowDimFixedCoreHyperplaneRestrictedPlaneOracle
              (K := K) (F := F) (d0 := d0) h B A c)
            sample ∧
          plowDimFixedCoreHyperplaneRestrictedPlaneOracle
              (K := K) (F := F) (d0 := d0) h B A c sample =
            plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := k) P sample) := by
  classical
  unfold plowDimFixedCoreHyperplaneRestrictedAcceptExplainedMass
    plowDimFixedCoreHyperplaneExplains
    eventProb
  apply congrArg Probability.avg
  funext sample
  have hiff :=
    plowDimPlanePointAccepts_pullbackSubfieldAffineFlat
      (K := K) (F := F) (d0 := d0) h B
      (deterministicPlanePointOracleOfSpacePointAtCorePatched
        (K := K) (F := F) (m := k + 1) (d0 := d0) B A c)
      sample
  by_cases hpull :
      plowDimPlanePointAccepts (K := K) (F := F) (m := k)
        (fun x : ManifoldAmbient F k => B (h.point x))
        (PlowDimPlanePointOracle.pullbackSubfieldAffineFlat
          (K := K) (F := F) (d0 := d0) h
          (deterministicPlanePointOracleOfSpacePointAtCorePatched
            (K := K) (F := F) (m := k + 1) (d0 := d0) B A c))
        sample
  · have hamb := hiff.1 hpull
    have hpull_lit :
        plowDimPlanePointAccepts (K := K) (F := F) (m := k)
          (fun x : ManifoldAmbient F k => B (h.point x))
          { poly := fun sample =>
              deterministicPlanePointOracleOfSpacePointAtCorePatched
                (K := K) (F := F) (m := k + 1) (d0 := d0) B A c
                (h.liftPlanePointSample sample)
            degree_le := by
              intro sample
              exact
                (PlowDimPlanePointOracle.pullbackSubfieldAffineFlat
                  (K := K) (F := F) (d0 := d0) h
                  (deterministicPlanePointOracleOfSpacePointAtCorePatched
                    (K := K) (F := F) (m := k + 1) (d0 := d0) B A c)).degree_le sample }
          sample := by
      simpa [PlowDimPlanePointOracle.pullbackSubfieldAffineFlat] using hpull
    by_cases heq :
        deterministicPlanePointOracleOfSpacePointAtCorePatched
            (K := K) (F := F) (m := k + 1) (d0 := d0) B A c
            (h.liftPlanePointSample sample) =
          plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := k) P sample
    · simp [hamb, hpull_lit, heq, plowDimFixedCoreHyperplaneRestrictedPlaneOracle,
        PlowDimPlanePointOracle.pullbackSubfieldAffineFlat]
    · simp [hamb, hpull_lit, heq, plowDimFixedCoreHyperplaneRestrictedPlaneOracle,
        PlowDimPlanePointOracle.pullbackSubfieldAffineFlat]
  · have hamb :
        ¬ plowDimPlanePointAccepts (K := K) (F := F) (m := k + 1) B
          (deterministicPlanePointOracleOfSpacePointAtCorePatched
            (K := K) (F := F) (m := k + 1) (d0 := d0) B A c)
          (h.liftPlanePointSample sample) := by
      intro hamb
      exact hpull (hiff.2 hamb)
    have hpull_lit :
        ¬ plowDimPlanePointAccepts (K := K) (F := F) (m := k)
          (fun x : ManifoldAmbient F k => B (h.point x))
          { poly := fun sample =>
              deterministicPlanePointOracleOfSpacePointAtCorePatched
                (K := K) (F := F) (m := k + 1) (d0 := d0) B A c
                (h.liftPlanePointSample sample)
            degree_le := by
              intro sample
              exact
                (PlowDimPlanePointOracle.pullbackSubfieldAffineFlat
                  (K := K) (F := F) (d0 := d0) h
                  (deterministicPlanePointOracleOfSpacePointAtCorePatched
                    (K := K) (F := F) (m := k + 1) (d0 := d0) B A c)).degree_le sample }
          sample := by
      simpa [PlowDimPlanePointOracle.pullbackSubfieldAffineFlat] using hpull
    by_cases heq :
        deterministicPlanePointOracleOfSpacePointAtCorePatched
            (K := K) (F := F) (m := k + 1) (d0 := d0) B A c
            (h.liftPlanePointSample sample) =
          plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := k) P sample
    · simp [hamb, hpull_lit, heq, plowDimFixedCoreHyperplaneRestrictedPlaneOracle,
        PlowDimPlanePointOracle.pullbackSubfieldAffineFlat]
    · simp [hamb, hpull_lit, heq, plowDimFixedCoreHyperplaneRestrictedPlaneOracle,
        PlowDimPlanePointOracle.pullbackSubfieldAffineFlat]

omit [DecidableEq F] [Fintype Fˣ] in
/--
The restriction of the fixed-core surface to a represented hyperplane equals the plane-oracle
surface of the pulled-back plane oracle, so the lower-dimensional surface has the same form
as the ambient one.
-/
theorem plowDimFixedCoreHyperplaneRestrictedSurface_eq_planePointOracleSurface
    (h : PlowDimRepresentedHyperplane K F k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F) :
    plowDimFixedCoreHyperplaneRestrictedSurface
        (K := K) (F := F) (d0 := d0) h B A c =
      plowDimFixedCoreHyperplaneRestrictedPlaneOracleSurface
        (K := K) (F := F) (d0 := d0) h B A c := by
  simp [plowDimFixedCoreHyperplaneRestrictedSurface,
    plowDimFixedCoreHyperplaneRestrictedPlaneOracleSurface,
    plowDimPlanePointOracleSurface]
  congr 1
  · exact
      plowDimFixedCoreHyperplaneRestrictedConsistency_eq_restrictedPlaneOracle
        (K := K) (F := F) (d0 := d0) h B A c
  · funext P
    exact
      plowDimFixedCoreHyperplaneRestrictedAcceptExplainedMass_eq_restrictedPlaneOracle
        (K := K) (F := F) (d0 := d0) h B A c P

omit [Fintype Fˣ] in
/--
Transport recursive flat geometry from the lower-dimensional pulled-back
plane-oracle surface to the represented-hyperplane restricted surface.
-/
theorem plowDimFixedCoreHyperplaneRestricted_flatGeometry_of_planePointOracleSurface
    (h : PlowDimRepresentedHyperplane K F k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F)
    (hflat :
      FlatGeometry K F d0 k
        (plowDimFixedCoreHyperplaneRestrictedPlaneOracleSurface
          (K := K) (F := F) (d0 := d0) h B A c)) :
    FlatGeometry K F d0 k
      (plowDimFixedCoreHyperplaneRestrictedSurface
        (K := K) (F := F) (d0 := d0) h B A c) := by
  rw [plowDimFixedCoreHyperplaneRestrictedSurface_eq_planePointOracleSurface]
  exact hflat

/--
The product randomness used in Claim 9.1.2: first choose a represented
ambient hyperplane, then choose a represented plane-point sample in its
coordinate chart.
-/
abbrev PlowDimRepresentedHyperplaneProductSample
    (K F : Type*) [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F]
    (k : ℕ) :=
  PlowDimRepresentedHyperplaneIndex K F k × PlowDimPlanePointSample K F k

/--
Push a represented hyperplane product sample forward to the ambient
`(k+1)`-dimensional represented plane-point sampler by lifting through the
chosen hyperplane chart.
-/
def plowDimRepresentedHyperplaneProductLift
    (sample : PlowDimRepresentedHyperplaneProductSample K F k) :
    PlowDimPlanePointSample K F (k + 1) :=
  (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) sample.1)
    |>.liftPlanePointSample sample.2

omit [DecidableEq F] [Fintype Fˣ] in
/--
The represented hyperplane indices whose chart supports a fixed ambient
plane-point sample.

By `SubfieldAffineFlat.existsUnique_liftPlanePointSample_of_supports`, each
index in this fiber contributes exactly one lower-dimensional coordinate
sample to the product-lift preimage.
-/
@[reducible] def plowDimRepresentedHyperplaneSupportFiber
    (sample : PlowDimPlanePointSample K F (k + 1)) :=
  {i : PlowDimRepresentedHyperplaneIndex K F k //
    (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i)
      |>.SupportsPlanePointSample sample}

omit [DecidableEq F] [Fintype Fˣ] in
/--
The number of represented hyperplane indices whose chart supports an ambient plane-point
sample. `plowDimRepresentedHyperplaneSupportCount_constant_on_nonbad` shows it is constant on
samples with independent direction pairs.
-/
def plowDimRepresentedHyperplaneSupportCount
    (sample : PlowDimPlanePointSample K F (k + 1)) : ℕ := by
  classical
  exact ((Finset.univ : Finset (PlowDimRepresentedHyperplaneIndex K F k)).filter
    (fun i =>
      (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i)
        |>.SupportsPlanePointSample sample)).card

omit [DecidableEq F] [Fintype Fˣ] in
/--
The fiber of the represented-hyperplane product lift over a fixed ambient sample.
-/
def PlowDimRepresentedHyperplaneProductLiftFiber
    (sample : PlowDimPlanePointSample K F (k + 1)) :=
  {prodSample : PlowDimRepresentedHyperplaneProductSample K F k //
    plowDimRepresentedHyperplaneProductLift (K := K) (F := F) prodSample = sample}

omit [DecidableEq F] [Fintype Fˣ] in
@[reducible] instance plowDimRepresentedHyperplaneSupportFiberFintype
    (sample : PlowDimPlanePointSample K F (k + 1)) :
    Fintype (plowDimRepresentedHyperplaneSupportFiber (K := K) (F := F) (k := k)
      sample) := by
  classical
  unfold plowDimRepresentedHyperplaneSupportFiber
  infer_instance

omit [DecidableEq F] [Fintype Fˣ] in
instance plowDimRepresentedHyperplaneProductLiftFiberFintype
    (sample : PlowDimPlanePointSample K F (k + 1)) :
    Fintype (PlowDimRepresentedHyperplaneProductLiftFiber (K := K) (F := F) (k := k)
      sample) := by
  classical
  unfold PlowDimRepresentedHyperplaneProductLiftFiber
  infer_instance

omit [DecidableEq F] [Fintype Fˣ] in
/-- The support-count definition is the cardinality of the support fiber. -/
theorem plowDimRepresentedHyperplaneSupportFiber_card_eq_supportCount
    (sample : PlowDimPlanePointSample K F (k + 1)) :
    Fintype.card (plowDimRepresentedHyperplaneSupportFiber (K := K) (F := F) (k := k)
      sample) =
      plowDimRepresentedHyperplaneSupportCount (K := K) (F := F) (k := k) sample := by
  classical
  unfold plowDimRepresentedHyperplaneSupportFiber plowDimRepresentedHyperplaneSupportCount
  rw [Fintype.card_subtype]

omit [DecidableEq F] [Fintype Fˣ] in
/--
The product-lift fiber over an ambient sample is equivalent to the represented
hyperplane support fiber.  Each supporting hyperplane contributes exactly one
coordinate plane-point sample, by lift uniqueness.
-/
def plowDimRepresentedHyperplaneProductLiftFiberEquivSupportFiber
    (sample : PlowDimPlanePointSample K F (k + 1)) :
    PlowDimRepresentedHyperplaneProductLiftFiber (K := K) (F := F) (k := k) sample ≃
      plowDimRepresentedHyperplaneSupportFiber (K := K) (F := F) (k := k) sample where
  toFun prod := by
    refine ⟨prod.1.1, ?_⟩
    rw [SubfieldAffineFlat.supportsPlanePointSample_iff_exists_lift]
    exact ⟨prod.1.2, by simpa [plowDimRepresentedHyperplaneProductLift] using prod.2⟩
  invFun idx := by
    let h := plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) idx.1
    have hexists :
        ∃ sample' : PlowDimPlanePointSample K F k, h.liftPlanePointSample sample' = sample :=
      (SubfieldAffineFlat.supportsPlanePointSample_iff_exists_lift h sample).1 idx.2
    exact ⟨(idx.1, Classical.choose hexists), by
      dsimp [plowDimRepresentedHyperplaneProductLift, h]
      exact Classical.choose_spec hexists⟩
  left_inv prod := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · dsimp
      let h := plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) prod.1.1
      have hsupport : h.SupportsPlanePointSample sample := by
        rw [SubfieldAffineFlat.supportsPlanePointSample_iff_exists_lift]
        exact ⟨prod.1.2, by simpa [plowDimRepresentedHyperplaneProductLift, h] using prod.2⟩
      have hexists :
          ∃ sample' : PlowDimPlanePointSample K F k, h.liftPlanePointSample sample' = sample :=
        (SubfieldAffineFlat.supportsPlanePointSample_iff_exists_lift h sample).1 hsupport
      apply h.liftPlanePointSample_injective
      exact (Classical.choose_spec hexists).trans (by
        simpa [plowDimRepresentedHyperplaneProductLift, h] using prod.2.symm)
  right_inv idx := by
    apply Subtype.ext
    rfl

omit [Fintype Fˣ] in
/--
The number of product-lift preimages of an ambient sample is exactly the
represented hyperplane support count for that sample.
-/
theorem plowDimRepresentedHyperplaneProductLiftFiber_card_eq_supportCount
    (sample : PlowDimPlanePointSample K F (k + 1)) :
    Fintype.card (PlowDimRepresentedHyperplaneProductLiftFiber (K := K) (F := F) (k := k)
      sample) =
      plowDimRepresentedHyperplaneSupportCount (K := K) (F := F) (k := k) sample := by
  rw [Fintype.card_congr
    (plowDimRepresentedHyperplaneProductLiftFiberEquivSupportFiber
      (K := K) (F := F) (k := k) sample)]
  exact plowDimRepresentedHyperplaneSupportFiber_card_eq_supportCount
    (K := K) (F := F) (k := k) sample

omit [DecidableEq F] [Fintype Fˣ] in
/--
Support count restated geometrically: count represented hyperplanes whose
affine carrier contains the base point and whose `K`-direction module contains
the span of the two sampled directions.
-/
def plowDimRepresentedHyperplaneGeometricSupportCount
    (sample : PlowDimPlanePointSample K F (k + 1)) : ℕ := by
  classical
  exact ((Finset.univ : Finset (PlowDimRepresentedHyperplaneIndex K F k)).filter
    (fun i =>
      let h := plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i
      sample.1 ∈ h.carrier ∧
        plowDimDirectionPairSpan (K := K) sample.2.1 sample.2.2 ≤ h.directionSubmodule)).card

omit [DecidableEq F] [Fintype Fˣ] in
/-- `plowDimRepresentedHyperplaneSupportCount` equals the geometric count
`plowDimRepresentedHyperplaneGeometricSupportCount`. -/
theorem plowDimRepresentedHyperplaneSupportCount_eq_geometricSupportCount
    (sample : PlowDimPlanePointSample K F (k + 1)) :
    plowDimRepresentedHyperplaneSupportCount (K := K) (F := F) (k := k) sample =
      plowDimRepresentedHyperplaneGeometricSupportCount
        (K := K) (F := F) (k := k) sample := by
  classical
  unfold plowDimRepresentedHyperplaneSupportCount
    plowDimRepresentedHyperplaneGeometricSupportCount
  congr 1
  apply Finset.filter_congr
  intro i _hi
  exact SubfieldAffineFlat.supportsPlanePointSample_iff_mem_carrier_and_pairSpan_le
    (K := K) (F := F)
    (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i) sample

omit [DecidableEq F] [Fintype Fˣ] in
/--
The geometric support count depends on the two sampled directions only through
their `K`-span.
-/
theorem plowDimRepresentedHyperplaneGeometricSupportCount_eq_of_base_eq_directionPairSpan_eq
    {sample sample' : PlowDimPlanePointSample K F (k + 1)}
    (hbase : sample.1 = sample'.1)
    (hspan :
      plowDimDirectionPairSpan (K := K) sample.2.1 sample.2.2 =
        plowDimDirectionPairSpan (K := K) sample'.2.1 sample'.2.2) :
    plowDimRepresentedHyperplaneGeometricSupportCount
        (K := K) (F := F) (k := k) sample =
      plowDimRepresentedHyperplaneGeometricSupportCount
        (K := K) (F := F) (k := k) sample' := by
  classical
  unfold plowDimRepresentedHyperplaneGeometricSupportCount
  congr 1
  apply Finset.filter_congr
  intro i _hi
  simp [hbase, hspan]

omit [DecidableEq F] [Fintype Fˣ] in
/--
The represented support count depends on the base point and the `K`-span of
the sampled direction pair, not on the chosen ordered generators of that span.
-/
theorem plowDimRepresentedHyperplaneSupportCount_eq_of_base_eq_directionPairSpan_eq
    {sample sample' : PlowDimPlanePointSample K F (k + 1)}
    (hbase : sample.1 = sample'.1)
    (hspan :
      plowDimDirectionPairSpan (K := K) sample.2.1 sample.2.2 =
        plowDimDirectionPairSpan (K := K) sample'.2.1 sample'.2.2) :
    plowDimRepresentedHyperplaneSupportCount
        (K := K) (F := F) (k := k) sample =
      plowDimRepresentedHyperplaneSupportCount
        (K := K) (F := F) (k := k) sample' := by
  rw [plowDimRepresentedHyperplaneSupportCount_eq_geometricSupportCount
    (K := K) (F := F) (k := k) sample]
  rw [plowDimRepresentedHyperplaneSupportCount_eq_geometricSupportCount
    (K := K) (F := F) (k := k) sample']
  exact plowDimRepresentedHyperplaneGeometricSupportCount_eq_of_base_eq_directionPairSpan_eq
    (K := K) (F := F) (k := k) hbase hspan

omit [DecidableEq F] [Fintype Fˣ] in
/--
The geometric support count for an explicit base point and an explicit
`K`-direction subspace.  This is the finite Grassmann counting object behind
the sample-level support count.
-/
def plowDimRepresentedHyperplanePointDirectionSupportCount
    (x : ManifoldAmbient F (k + 1))
    (U : Submodule K (ManifoldDirection K (k + 1))) : ℕ := by
  classical
  letI := plowDimRepresentedHyperplaneFintype (K := K) (F := F) (k := k)
  exact ((Finset.univ : Finset (PlowDimRepresentedHyperplane K F k)).filter
    (fun h => x ∈ h.carrier ∧ U ≤ h.directionSubmodule)).card

omit [DecidableEq F] [Fintype Fˣ] in
/--
The sample-level geometric support count is exactly the point-plus-direction
support count for the sampled base point and sampled direction span.
-/
theorem plowDimRepresentedHyperplaneGeometricSupportCount_eq_pointDirectionSupportCount
    (sample : PlowDimPlanePointSample K F (k + 1)) :
    plowDimRepresentedHyperplaneGeometricSupportCount
        (K := K) (F := F) (k := k) sample =
      plowDimRepresentedHyperplanePointDirectionSupportCount
        (K := K) (F := F) (k := k) sample.1
        (plowDimDirectionPairSpan (K := K) sample.2.1 sample.2.2) := by
  classical
  let := plowDimRepresentedHyperplaneFintype (K := K) (F := F) (k := k)
  unfold plowDimRepresentedHyperplaneGeometricSupportCount
    plowDimRepresentedHyperplanePointDirectionSupportCount
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  let e : PlowDimRepresentedHyperplaneIndex K F k ≃
      PlowDimRepresentedHyperplane K F k :=
    (plowDimRepresentedHyperplaneEquivIndex (K := K) (F := F) (k := k)).symm
  refine Fintype.card_congr ?_
  refine
    { toFun := fun i => ⟨e i.1, by
        simpa [e, plowDimRepresentedHyperplaneOfIndex] using i.2⟩
      invFun := fun h => ⟨e.symm h.1, by
        simpa [e, plowDimRepresentedHyperplaneOfIndex] using h.2⟩
      left_inv := by
        intro i
        apply Subtype.ext
        simp [e]
      right_inv := by
        intro h
        apply Subtype.ext
        simp [e] }

omit [DecidableEq F] [Fintype Fˣ] in
/-- The point-plus-direction support count is independent of the base point. -/
theorem plowDimRepresentedHyperplanePointDirectionSupportCount_eq_of_base
    (x x' : ManifoldAmbient F (k + 1))
    (U : Submodule K (ManifoldDirection K (k + 1))) :
    plowDimRepresentedHyperplanePointDirectionSupportCount
        (K := K) (F := F) (k := k) x U =
      plowDimRepresentedHyperplanePointDirectionSupportCount
        (K := K) (F := F) (k := k) x' U := by
  classical
  let := plowDimRepresentedHyperplaneFintype (K := K) (F := F) (k := k)
  unfold plowDimRepresentedHyperplanePointDirectionSupportCount
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  let t : ManifoldAmbient F (k + 1) := x' - x
  let e : PlowDimRepresentedHyperplane K F k ≃
      PlowDimRepresentedHyperplane K F k :=
    SubfieldAffineFlat.translateBaseEquiv (K := K) (F := F) (k := k)
      (m := k + 1) t
  refine Fintype.card_congr ?_
  refine
    { toFun := fun h => ⟨e h.1, ?_⟩
      invFun := fun h => ⟨e.symm h.1, ?_⟩
      left_inv := by
        intro h
        apply Subtype.ext
        simp [e]
      right_inv := by
        intro h
        apply Subtype.ext
        simp [e] }
  · constructor
    · change x' ∈ (h.1.translateBase t).carrier
      apply (SubfieldAffineFlat.mem_translateBase_carrier_iff
        (K := K) (F := F) h.1 t x').2
      convert h.2.1 using 1
      ext j
      simp [t, Pi.sub_apply]
    · change U ≤ (h.1.translateBase t).directionSubmodule
      simpa using h.2.2
  · constructor
    · change x ∈ (h.1.translateBase (-t)).carrier
      apply (SubfieldAffineFlat.mem_translateBase_carrier_iff
        (K := K) (F := F) h.1 (-t) x).2
      convert h.2.1 using 1
      ext j
      simp [t, Pi.sub_apply]
    · change U ≤ (h.1.translateBase (-t)).directionSubmodule
      simpa using h.2.2

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Apply a `K`-linear ambient automorphism to the direction frame of a represented
flat through the origin, choosing the new affine base so the same coordinate
vector still represents the origin.
-/
def SubfieldAffineFlat.mapDirectionLinearEquivThroughOrigin {m : ℕ}
    (s : SubfieldAffineFlat K F k m)
    (e : (Fin m → K) ≃ₗ[K] (Fin m → K))
    (a : Fin k → F) : SubfieldAffineFlat K F k m :=
  SubfieldAffineFlat.ofKIndependent
    (K := K) (F := F)
    (-(subfieldCoordinateCombination (K := K) (F := F)
      (fun i : Fin k => e (s.direction i)) a))
    (fun i : Fin k => e (s.direction i))
    (s.direction_linearIndependent.map' e.toLinearMap e.ker)

namespace SubfieldAffineFlat

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem mapDirectionLinearEquivThroughOrigin_direction {m : ℕ}
    (s : SubfieldAffineFlat K F k m)
    (e : (Fin m → K) ≃ₗ[K] (Fin m → K))
    (a : Fin k → F) :
    (s.mapDirectionLinearEquivThroughOrigin (K := K) (F := F) e a).direction =
      fun i : Fin k => e (s.direction i) :=
  rfl

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
theorem mapDirectionLinearEquivThroughOrigin_point_coord_zero {m : ℕ}
    (s : SubfieldAffineFlat K F k m)
    (e : (Fin m → K) ≃ₗ[K] (Fin m → K))
    (a : Fin k → F) :
    (s.mapDirectionLinearEquivThroughOrigin (K := K) (F := F) e a).point a = 0 := by
  ext j
  simp [mapDirectionLinearEquivThroughOrigin, ofKIndependent, point, directionVector]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
theorem mapDirectionLinearEquivThroughOrigin_mem_carrier_zero {m : ℕ}
    (s : SubfieldAffineFlat K F k m)
    (e : (Fin m → K) ≃ₗ[K] (Fin m → K))
    (a : Fin k → F) :
    (0 : Fin m → F) ∈
      (s.mapDirectionLinearEquivThroughOrigin (K := K) (F := F) e a).carrier :=
  ⟨a, by
    rw [mapDirectionLinearEquivThroughOrigin_point_coord_zero]⟩

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
theorem directionSubmodule_mapDirectionLinearEquivThroughOrigin {m : ℕ}
    (s : SubfieldAffineFlat K F k m)
    (e : (Fin m → K) ≃ₗ[K] (Fin m → K))
    (a : Fin k → F) :
    (s.mapDirectionLinearEquivThroughOrigin (K := K) (F := F) e a).directionSubmodule =
      Submodule.map e.toLinearMap s.directionSubmodule := by
  classical
  unfold mapDirectionLinearEquivThroughOrigin directionSubmodule
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨s.direction i, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
theorem directionSubmodule_le_mapDirectionLinearEquivThroughOrigin_of_map_eq {m : ℕ}
    (s : SubfieldAffineFlat K F k m)
    (e : (Fin m → K) ≃ₗ[K] (Fin m → K))
    (a : Fin k → F)
    {U U' : Submodule K (Fin m → K)}
    (hmap : Submodule.map e.toLinearMap U = U')
    (hU : U ≤ s.directionSubmodule) :
    U' ≤ (s.mapDirectionLinearEquivThroughOrigin (K := K) (F := F) e a).directionSubmodule := by
  intro x hx
  rw [← hmap] at hx
  rcases hx with ⟨y, hy, rfl⟩
  rw [directionSubmodule_mapDirectionLinearEquivThroughOrigin]
  exact Submodule.mem_map_of_mem (hU hy)

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
theorem mapDirectionLinearEquivThroughOrigin_symm_eq_of_origin_coord {m : ℕ}
    (s : SubfieldAffineFlat K F k m)
    (e : (Fin m → K) ≃ₗ[K] (Fin m → K))
    {a b : Fin k → F}
    (ha : s.point a = 0)
    (hb :
      (s.mapDirectionLinearEquivThroughOrigin (K := K) (F := F) e a).point b = 0) :
    ((s.mapDirectionLinearEquivThroughOrigin (K := K) (F := F) e a)
        |>.mapDirectionLinearEquivThroughOrigin (K := K) (F := F) e.symm b) = s := by
  have hb_eq_a : b = a := by
    apply
      (s.mapDirectionLinearEquivThroughOrigin (K := K) (F := F) e a).point_injective
    rw [hb, mapDirectionLinearEquivThroughOrigin_point_coord_zero]
  subst hb_eq_a
  cases s with
  | mk base direction independent =>
    simp [mapDirectionLinearEquivThroughOrigin, ofKIndependent, point, directionVector] at ha ⊢
    ext j
    change -(subfieldCoordinateCombination (K := K) (F := F) direction b j) =
      base j
    rw [neg_eq_iff_add_eq_zero]
    simpa [add_comm] using congrFun ha j

end SubfieldAffineFlat

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Any two subspaces of the same finite dimension are related by an ambient automorphism. -/
theorem exists_linearEquiv_map_submodule_of_finrank_eq {m r : ℕ}
    {U U' : Submodule K (Fin m → K)}
    (hU : Module.finrank K U = r)
    (hU' : Module.finrank K U' = r) :
    ∃ e : (Fin m → K) ≃ₗ[K] (Fin m → K),
      Submodule.map e.toLinearMap U = U' := by
  let f : U ≃ₗ[K] U' := LinearEquiv.ofFinrankEq U U' (by rw [hU, hU'])
  rcases Submodule.exists_linearEquiv_restrict_eq f with ⟨e, he⟩
  refine ⟨e, ?_⟩
  apply le_antisymm
  · rintro x ⟨y, hy, rfl⟩
    have hfy : (f ⟨y, hy⟩ : Fin m → K) = e y := by
      exact he ⟨y, hy⟩
    simpa [hfy] using (f ⟨y, hy⟩).2
  · intro x hx
    let y : U := f.symm ⟨x, hx⟩
    refine ⟨y, y.2, ?_⟩
    have hy : f y = ⟨x, hx⟩ := LinearEquiv.apply_symm_apply f ⟨x, hx⟩
    have heq : (f y : Fin m → K) = x := congrArg Subtype.val hy
    exact (he y).symm.trans heq

omit [DecidableEq F] [Fintype Fˣ] in
/--
Origin support counts are invariant under any ambient automorphism that sends
one two-plane to another.
-/
theorem plowDimRepresentedHyperplaneOriginSupportCount_eq_of_linearEquiv_map
    {U U' : Submodule K (ManifoldDirection K (k + 1))}
    (e : ManifoldDirection K (k + 1) ≃ₗ[K] ManifoldDirection K (k + 1))
    (hmap : Submodule.map e.toLinearMap U = U') :
    plowDimRepresentedHyperplanePointDirectionSupportCount
        (K := K) (F := F) (k := k) 0 U =
      plowDimRepresentedHyperplanePointDirectionSupportCount
        (K := K) (F := F) (k := k) 0 U' := by
  classical
  let := plowDimRepresentedHyperplaneFintype (K := K) (F := F) (k := k)
  unfold plowDimRepresentedHyperplanePointDirectionSupportCount
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun h =>
        let a : Fin k → F := Classical.choose h.2.1
        ⟨h.1.mapDirectionLinearEquivThroughOrigin (K := K) (F := F) e a, ?_⟩
      invFun := fun h =>
        let a : Fin k → F := Classical.choose h.2.1
        ⟨h.1.mapDirectionLinearEquivThroughOrigin (K := K) (F := F) e.symm a, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · constructor
    · exact SubfieldAffineFlat.mapDirectionLinearEquivThroughOrigin_mem_carrier_zero
        (K := K) (F := F) h.1 e (Classical.choose h.2.1)
    · exact
        SubfieldAffineFlat.directionSubmodule_le_mapDirectionLinearEquivThroughOrigin_of_map_eq
          (K := K) (F := F) h.1 e (Classical.choose h.2.1) hmap h.2.2
  · constructor
    · exact SubfieldAffineFlat.mapDirectionLinearEquivThroughOrigin_mem_carrier_zero
        (K := K) (F := F) h.1 e.symm (Classical.choose h.2.1)
    · have hmap_symm :
          Submodule.map e.symm.toLinearMap U' = U := by
        rw [← hmap]
        ext x
        constructor
        · rintro ⟨y, ⟨z, hz, hyz⟩, hxy⟩
          rw [← hxy, ← hyz]
          simp
          exact hz
        · intro hx
          refine ⟨e x, ?_, by simp⟩
          exact ⟨x, hx, rfl⟩
      exact
        SubfieldAffineFlat.directionSubmodule_le_mapDirectionLinearEquivThroughOrigin_of_map_eq
          (K := K) (F := F) h.1 e.symm (Classical.choose h.2.1) hmap_symm h.2.2
  · intro h
    apply Subtype.ext
    exact
      SubfieldAffineFlat.mapDirectionLinearEquivThroughOrigin_symm_eq_of_origin_coord
        (K := K) (F := F) h.1 e
        (Classical.choose_spec h.2.1)
        (Classical.choose_spec
          (show (0 : ManifoldAmbient F (k + 1)) ∈
            (h.1.mapDirectionLinearEquivThroughOrigin (K := K) (F := F) e
              (Classical.choose h.2.1)).carrier from
              SubfieldAffineFlat.mapDirectionLinearEquivThroughOrigin_mem_carrier_zero
                (K := K) (F := F) h.1 e (Classical.choose h.2.1)))
  · intro h
    apply Subtype.ext
    exact
      SubfieldAffineFlat.mapDirectionLinearEquivThroughOrigin_symm_eq_of_origin_coord
        (K := K) (F := F) h.1 e.symm
        (Classical.choose_spec h.2.1)
        (Classical.choose_spec
          (show (0 : ManifoldAmbient F (k + 1)) ∈
            (h.1.mapDirectionLinearEquivThroughOrigin (K := K) (F := F) e.symm
              (Classical.choose h.2.1)).carrier from
              SubfieldAffineFlat.mapDirectionLinearEquivThroughOrigin_mem_carrier_zero
                (K := K) (F := F) h.1 e.symm (Classical.choose h.2.1)))

omit [DecidableEq F] [Fintype Fˣ] in
/--
Finite Grassmann counting theorem at the origin.

For `2 ≤ k`, the number of represented affine hyperplanes through the origin
whose represented `K`-direction contains a fixed two-dimensional `K`-subspace
of `K^(k+1)` is independent of that two-plane.  This is the finite-counting
input from the paper's hyperplane geometry.
-/
theorem plowDimRepresentedHyperplaneOriginTwoPlaneSupportCount_constant
    (hk : 2 ≤ k) :
    ∃ N : ℕ,
      ∀ U : Submodule K (ManifoldDirection K (k + 1)),
        Module.finrank K U = 2 →
          plowDimRepresentedHyperplanePointDirectionSupportCount
            (K := K) (F := F) (k := k) 0 U = N := by
  classical
  let U₀ : Submodule K (ManifoldDirection K (k + 1)) :=
    Submodule.span K
      ({Pi.single (0 : Fin (k + 1)) (1 : K),
        Pi.single ⟨1, by omega⟩ (1 : K)} :
        Set (ManifoldDirection K (k + 1)))
  let N :=
    plowDimRepresentedHyperplanePointDirectionSupportCount
      (K := K) (F := F) (k := k) 0 U₀
  refine ⟨N, ?_⟩
  intro U hU
  have hU₀ : Module.finrank K U₀ = 2 := by
    have hne :
        (Pi.single (0 : Fin (k + 1)) (1 : K) :
            ManifoldDirection K (k + 1)) ≠
          Pi.single ⟨1, by omega⟩ (1 : K) := by
      intro h
      have hcoord := congrFun h (0 : Fin (k + 1))
      simp at hcoord
    have hzero :
        (Pi.single (0 : Fin (k + 1)) (1 : K) :
            ManifoldDirection K (k + 1)) ≠ 0 := by
      intro h
      have hcoord := congrFun h (0 : Fin (k + 1))
      simp at hcoord
    have hli :
        LinearIndepOn K
          (id : ManifoldDirection K (k + 1) → ManifoldDirection K (k + 1))
          ({Pi.single (0 : Fin (k + 1)) (1 : K),
            Pi.single ⟨1, by omega⟩ (1 : K)} :
            Set (ManifoldDirection K (k + 1))) := by
      rw [linearIndepOn_pair_iff
        (v := (id : ManifoldDirection K (k + 1) → ManifoldDirection K (k + 1)))
        hne hzero]
      intro c hc
      have hcoord := congrFun hc ⟨1, by omega⟩
      simp [Pi.single_eq_of_ne, Fin.ext_iff] at hcoord
    calc
      Module.finrank K U₀ =
          ({Pi.single (0 : Fin (k + 1)) (1 : K),
            Pi.single ⟨1, by omega⟩ (1 : K)} :
            Set (ManifoldDirection K (k + 1))).toFinset.card := by
            exact finrank_span_set_eq_card hli
      _ = 2 := by
        simp [Set.toFinset_insert, Set.toFinset_singleton, hne]
  rcases exists_linearEquiv_map_submodule_of_finrank_eq
      (K := K) (m := k + 1) (r := 2) hU₀ hU with
    ⟨e, hmap⟩
  change
    plowDimRepresentedHyperplanePointDirectionSupportCount
        (K := K) (F := F) (k := k) 0 U =
      plowDimRepresentedHyperplanePointDirectionSupportCount
        (K := K) (F := F) (k := k) 0 U₀
  exact
    (plowDimRepresentedHyperplaneOriginSupportCount_eq_of_linearEquiv_map
      (K := K) (F := F) (k := k) e hmap).symm

omit [DecidableEq F] [Fintype Fˣ] in
/--
Point-plus-two-plane support counts are constant on all base points and all
two-dimensional direction subspaces.
-/
theorem plowDimRepresentedHyperplanePointTwoPlaneSupportCount_constant
    (hk : 2 ≤ k) :
    ∃ N : ℕ,
      ∀ (x : ManifoldAmbient F (k + 1))
        (U : Submodule K (ManifoldDirection K (k + 1))),
        Module.finrank K U = 2 →
          plowDimRepresentedHyperplanePointDirectionSupportCount
            (K := K) (F := F) (k := k) x U = N := by
  rcases plowDimRepresentedHyperplaneOriginTwoPlaneSupportCount_constant
      (K := K) (F := F) (k := k) hk with
    ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro x U hU
  rw [plowDimRepresentedHyperplanePointDirectionSupportCount_eq_of_base
    (K := K) (F := F) (k := k) x 0 U]
  exact hN U hU

omit [DecidableEq F] [Fintype Fˣ] in
/--
Under the represented-hyperplane product sampler, the first lifted ambient direction is zero
with probability `|K|^-k`: for each represented hyperplane the lift is injective on the
`K^k` coordinate directions, so this is the probability that the chart direction is zero.
Compare `eventProb_plowDimPlanePointSample_firstDir_zero_succ`.
-/
theorem eventProb_plowDimRepresentedHyperplaneProductLift_firstDir_zero :
    eventProb (fun sample : PlowDimRepresentedHyperplaneProductSample K F k =>
      (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample).2.1 = 0) =
      1 / (Fintype.card K : ℝ) ^ k := by
  classical
  let : Nonempty (PlowDimRepresentedHyperplaneIndex K F k) :=
    plowDimRepresentedHyperplaneIndex_nonempty (K := K) (F := F) (k := k)
  have hpoint :
      eventProb (fun sample : PlowDimRepresentedHyperplaneProductSample K F k =>
        (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample).2.1 = 0) =
        eventProb (fun sample : PlowDimRepresentedHyperplaneProductSample K F k =>
          sample.2.2.1 = 0) := by
    unfold eventProb
    apply congrArg Probability.avg
    funext sample
    have hiff :
        (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample).2.1 = 0 ↔
          sample.2.2.1 = 0 := by
      constructor
      · intro hzero
        apply
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) sample.1)
            |>.liftDirection_injective
        simpa [plowDimRepresentedHyperplaneProductLift,
          SubfieldAffineFlat.liftPlanePointSample] using hzero
      · intro hzero
        simp [plowDimRepresentedHyperplaneProductLift,
          SubfieldAffineFlat.liftPlanePointSample, hzero]
    by_cases hzero : sample.2.2.1 = 0
    · have hlift :
          (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample).2.1 = 0 :=
        hiff.2 hzero
      simp [hzero, hlift]
    · have hlift :
          (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample).2.1 ≠ 0 := by
        intro hlift
        exact hzero (hiff.1 hlift)
      simp [hzero, hlift]
  rw [hpoint]
  rw [eventProb_prod_snd_eq
    (A := PlowDimRepresentedHyperplaneIndex K F k)
    (B := PlowDimPlanePointSample K F k)
    (E := fun sample : PlowDimPlanePointSample K F k => sample.2.1 = 0)]
  rw [eventProb_prod_snd_eq
    (A := ManifoldAmbient F k)
    (B := ManifoldDirection K k × ManifoldDirection K k)
    (E := fun dirs : ManifoldDirection K k × ManifoldDirection K k => dirs.1 = 0)]
  rw [eventProb_prod_fst_eq
    (A := ManifoldDirection K k)
    (B := ManifoldDirection K k)
    (E := fun u : ManifoldDirection K k => u = 0)]
  have hsingle :
      eventProb (fun u : ManifoldDirection K k => u = 0) =
        1 / (Fintype.card (ManifoldDirection K k) : ℝ) :=
    Probability.eventProb_singleton_eq_inv_card 0
  simpa [ManifoldDirection, Fintype.card_fin] using hsingle

omit [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/-- Under the ambient represented plane-point sampler, the first direction is zero with
probability `|K|^-(k+1)`. -/
theorem eventProb_plowDimPlanePointSample_firstDir_zero_succ :
    eventProb (fun sample : PlowDimPlanePointSample K F (k + 1) => sample.2.1 = 0) =
      1 / (Fintype.card K : ℝ) ^ (k + 1) := by
  classical
  rw [eventProb_prod_snd_eq
    (A := ManifoldAmbient F (k + 1))
    (B := ManifoldDirection K (k + 1) × ManifoldDirection K (k + 1))
    (E := fun dirs : ManifoldDirection K (k + 1) × ManifoldDirection K (k + 1) =>
      dirs.1 = 0)]
  rw [eventProb_prod_fst_eq
    (A := ManifoldDirection K (k + 1))
    (B := ManifoldDirection K (k + 1))
    (E := fun u : ManifoldDirection K (k + 1) => u = 0)]
  have hsingle :
      eventProb (fun u : ManifoldDirection K (k + 1) => u = 0) =
        1 / (Fintype.card (ManifoldDirection K (k + 1)) : ℝ) :=
    Probability.eventProb_singleton_eq_inv_card 0
  simpa [ManifoldDirection, Fintype.card_fin] using hsingle

omit [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- `1 / |K|^k ≠ 1 / |K|^(k+1)` for a finite field `K`. -/
theorem one_div_card_pow_ne_one_div_card_pow_succ :
    (1 / (Fintype.card K : ℝ) ^ k) ≠ 1 / (Fintype.card K : ℝ) ^ (k + 1) := by
  let q : ℝ := Fintype.card K
  have hq_pos : 0 < q := by
    change (0 : ℝ) < (Fintype.card K : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hq_gt : 1 < q := by
    change (1 : ℝ) < (Fintype.card K : ℝ)
    exact_mod_cast (Fintype.one_lt_card (α := K))
  have hlt : q ^ k < q ^ (k + 1) := by
    rw [pow_succ]
    exact lt_mul_of_one_lt_right (pow_pos hq_pos k) hq_gt
  have hne_den : q ^ k ≠ q ^ (k + 1) := ne_of_lt hlt
  intro h
  apply hne_den
  apply inv_injective
  simpa [q, one_div] using h

omit [DecidableEq F] [Fintype Fˣ] in
/--
The represented hyperplane product sampler and the `k`-dimensional plane-point sampler give the
same probability to degenerate direction pairs, since lifting preserves
`manifoldDirectionPairBad`.
-/
theorem eventProb_plowDimRepresentedHyperplaneProductLift_directionPairBad_eq :
    eventProb (fun sample : PlowDimRepresentedHyperplaneProductSample K F k =>
      manifoldDirectionPairBad (K := K) (F := F) (m := k + 1)
        (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample)) =
      eventProb (fun sample : PlowDimPlanePointSample K F k =>
        manifoldDirectionPairBad (K := K) (F := F) (m := k) sample) := by
  classical
  let : Nonempty (PlowDimRepresentedHyperplaneIndex K F k) :=
    plowDimRepresentedHyperplaneIndex_nonempty (K := K) (F := F) (k := k)
  have hpoint :
      eventProb (fun sample : PlowDimRepresentedHyperplaneProductSample K F k =>
        manifoldDirectionPairBad (K := K) (F := F) (m := k + 1)
          (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample)) =
        eventProb (fun sample : PlowDimRepresentedHyperplaneProductSample K F k =>
          manifoldDirectionPairBad (K := K) (F := F) (m := k) sample.2) := by
    unfold eventProb
    apply congrArg Probability.avg
    funext sample
    have hiff :
        manifoldDirectionPairBad (K := K) (F := F) (m := k + 1)
            (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample) ↔
          manifoldDirectionPairBad (K := K) (F := F) (m := k) sample.2 :=
      (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) sample.1)
        |>.manifoldDirectionPairBad_liftPlanePointSample_iff sample.2
    by_cases hbad : manifoldDirectionPairBad (K := K) (F := F) (m := k) sample.2
    · have hlift := hiff.2 hbad
      simp [hbad, hlift]
    · have hlift :
        ¬ manifoldDirectionPairBad (K := K) (F := F) (m := k + 1)
            (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample) := by
          intro hlift
          exact hbad (hiff.1 hlift)
      simp [hbad, hlift]
  rw [hpoint]
  exact eventProb_prod_snd_eq
    (A := PlowDimRepresentedHyperplaneIndex K F k)
    (B := PlowDimPlanePointSample K F k)
    (E := fun sample : PlowDimPlanePointSample K F k =>
      manifoldDirectionPairBad (K := K) (F := F) (m := k) sample)

omit [DecidableEq F] [Fintype Fˣ] in
/--
Under the represented hyperplane product lift, a degenerate direction pair has probability at
most `2|K| / |K|^k`. This is the loss term in the comparison of the product sampler with the
ambient sampler on independent direction pairs; the two samplers do not agree on all events
(`not_forall_eventProb_plowDimRepresentedHyperplaneProductLift_eq_planePoint`).
-/
theorem eventProb_plowDimRepresentedHyperplaneProductLift_directionPairBad_le_two_mul :
    eventProb (fun sample : PlowDimRepresentedHyperplaneProductSample K F k =>
      manifoldDirectionPairBad (K := K) (F := F) (m := k + 1)
        (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample)) ≤
      2 * (Fintype.card K : ℝ) / (Fintype.card K : ℝ) ^ k := by
  classical
  rw [eventProb_plowDimRepresentedHyperplaneProductLift_directionPairBad_eq]
  change eventProb (fun sample : ManifoldAmbient F k ×
      (ManifoldDirection K k × ManifoldDirection K k) =>
        sample.2.1 = 0 ∨ sample.2.2 ∈ (K ∙ sample.2.1)) ≤
    2 * (Fintype.card K : ℝ) / (Fintype.card K : ℝ) ^ k
  rw [eventProb_prod_snd_eq
    (A := ManifoldAmbient F k)
    (B := ManifoldDirection K k × ManifoldDirection K k)
    (E := fun dirs : ManifoldDirection K k × ManifoldDirection K k =>
      dirs.1 = 0 ∨ dirs.2 ∈ (K ∙ dirs.1))]
  simpa [manifoldDirectionPairBad, ManifoldDegenerateSpanSample, ManifoldDirection]
    using eventProb_pair_first_zero_or_second_mem_span_first_le_two_mul (K := K) k

omit [Algebra K F] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Split a successor-dimensional direction pair into its `k` prefix coordinates
and the two last coordinates.
-/
def manifoldDirectionPairSuccEquiv :
    (ManifoldDirection K (k + 1) × ManifoldDirection K (k + 1)) ≃
      (ManifoldDirection K k × ManifoldDirection K k) × (K × K) where
  toFun yy := ((Fin.init yy.1, Fin.init yy.2),
    (yy.1 (Fin.last k), yy.2 (Fin.last k)))
  invFun p := (Fin.snoc p.1.1 p.2.1, Fin.snoc p.1.2 p.2.2)
  left_inv := by
    intro yy
    apply Prod.ext
    · exact Fin.snoc_init_self yy.1
    · exact Fin.snoc_init_self yy.2
  right_inv := by
    intro p
    rcases p with ⟨⟨u, v⟩, a, b⟩
    apply Prod.ext
    · apply Prod.ext
      · exact Fin.init_snoc (α := fun _ : Fin (k + 1) => K) a u
      · exact Fin.init_snoc (α := fun _ : Fin (k + 1) => K) b v
    · apply Prod.ext
      · exact Fin.snoc_last (α := fun _ : Fin (k + 1) => K) a u
      · exact Fin.snoc_last (α := fun _ : Fin (k + 1) => K) b v

omit [Algebra K F] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Adding two independent last coordinates does not change a prefix-pair event. -/
theorem eventProb_directionPairSucc_prefix_eq
    (E : ManifoldDirection K k × ManifoldDirection K k → Prop) :
    eventProb (fun yy : ManifoldDirection K (k + 1) × ManifoldDirection K (k + 1) =>
      E (Fin.init yy.1, Fin.init yy.2)) = eventProb E := by
  classical
  rw [eventProb_equiv
    (manifoldDirectionPairSuccEquiv (K := K) (k := k))
    (fun yy : ManifoldDirection K (k + 1) × ManifoldDirection K (k + 1) =>
      E (Fin.init yy.1, Fin.init yy.2))
    (fun yy : (ManifoldDirection K k × ManifoldDirection K k) × (K × K) =>
      E yy.1)
    (by intro yy; rfl)]
  exact eventProb_prod_fst_eq
    (A := ManifoldDirection K k × ManifoldDirection K k) (B := K × K) E

omit [Algebra K F] [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Projecting away the last coordinate preserves two-direction degeneracy. -/
theorem directionPairBad_prefix_of_succ
    {yy : ManifoldDirection K (k + 1) × ManifoldDirection K (k + 1)}
    (hbad : yy.1 = 0 ∨ yy.2 ∈ (K ∙ yy.1)) :
    Fin.init yy.1 = 0 ∨ Fin.init yy.2 ∈ (K ∙ Fin.init yy.1) := by
  classical
  rcases hbad with hzero | hspan
  · left
    funext i
    exact congrFun hzero (Fin.castSucc i)
  · right
    rw [Submodule.mem_span_singleton] at hspan ⊢
    rcases hspan with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    funext i
    exact congrFun ha (Fin.castSucc i)

omit [Algebra K F] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
The elementary two-direction degeneracy probability is monotone decreasing
when one more independent coordinate is added.
-/
theorem eventProb_directionPairBad_succ_le_directionPairBad :
    eventProb (fun yy : ManifoldDirection K (k + 1) × ManifoldDirection K (k + 1) =>
        yy.1 = 0 ∨ yy.2 ∈ (K ∙ yy.1)) ≤
      eventProb (fun yy : ManifoldDirection K k × ManifoldDirection K k =>
        yy.1 = 0 ∨ yy.2 ∈ (K ∙ yy.1)) := by
  classical
  calc
    eventProb (fun yy : ManifoldDirection K (k + 1) × ManifoldDirection K (k + 1) =>
        yy.1 = 0 ∨ yy.2 ∈ (K ∙ yy.1))
        ≤ eventProb
            (fun yy : ManifoldDirection K (k + 1) × ManifoldDirection K (k + 1) =>
              Fin.init yy.1 = 0 ∨ Fin.init yy.2 ∈ (K ∙ Fin.init yy.1)) := by
            apply eventProb_mono
            intro yy hbad
            exact directionPairBad_prefix_of_succ (K := K) (k := k) hbad
    _ = eventProb (fun yy : ManifoldDirection K k × ManifoldDirection K k =>
          yy.1 = 0 ∨ yy.2 ∈ (K ∙ yy.1)) :=
        eventProb_directionPairSucc_prefix_eq (K := K) (k := k)
          (fun yy : ManifoldDirection K k × ManifoldDirection K k =>
            yy.1 = 0 ∨ yy.2 ∈ (K ∙ yy.1))

omit [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/-- The base coordinate is irrelevant to the plane-point bad-direction event. -/
theorem eventProb_plowDimPlanePointSample_directionPairBad_eq
    {m : ℕ} :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
      manifoldDirectionPairBad (K := K) (F := F) (m := m) sample) =
      eventProb (fun yy : ManifoldDirection K m × ManifoldDirection K m =>
        yy.1 = 0 ∨ yy.2 ∈ (K ∙ yy.1)) := by
  classical
  change eventProb (fun sample :
      ManifoldAmbient F m × (ManifoldDirection K m × ManifoldDirection K m) =>
        sample.2.1 = 0 ∨ sample.2.2 ∈ (K ∙ sample.2.1)) =
    eventProb (fun yy : ManifoldDirection K m × ManifoldDirection K m =>
      yy.1 = 0 ∨ yy.2 ∈ (K ∙ yy.1))
  rw [eventProb_prod_snd_eq
    (A := ManifoldAmbient F m)
    (B := ManifoldDirection K m × ManifoldDirection K m)
    (E := fun yy : ManifoldDirection K m × ManifoldDirection K m =>
      yy.1 = 0 ∨ yy.2 ∈ (K ∙ yy.1))]

omit [DecidableEq F] [Fintype Fˣ] in
/--
The represented hyperplane product sampler gives degenerate direction pairs at least the
probability that the ambient sampler gives them. Since degenerate pairs are accepted
automatically, this is the direction needed in the consistency comparison of Claim 9.1.2.
-/
theorem eventProb_plowDimPlanePointSample_directionPairBad_succ_le_productLift :
    eventProb (fun sample : PlowDimPlanePointSample K F (k + 1) =>
      manifoldDirectionPairBad (K := K) (F := F) (m := k + 1) sample) ≤
      eventProb (fun sample : PlowDimRepresentedHyperplaneProductSample K F k =>
        manifoldDirectionPairBad (K := K) (F := F) (m := k + 1)
          (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample)) := by
  classical
  calc
    eventProb (fun sample : PlowDimPlanePointSample K F (k + 1) =>
      manifoldDirectionPairBad (K := K) (F := F) (m := k + 1) sample)
        = eventProb (fun yy : ManifoldDirection K (k + 1) × ManifoldDirection K (k + 1) =>
            yy.1 = 0 ∨ yy.2 ∈ (K ∙ yy.1)) :=
          eventProb_plowDimPlanePointSample_directionPairBad_eq (K := K) (F := F)
            (m := k + 1)
    _ ≤ eventProb (fun yy : ManifoldDirection K k × ManifoldDirection K k =>
            yy.1 = 0 ∨ yy.2 ∈ (K ∙ yy.1)) :=
          eventProb_directionPairBad_succ_le_directionPairBad (K := K) (k := k)
    _ = eventProb (fun sample : PlowDimPlanePointSample K F k =>
            manifoldDirectionPairBad (K := K) (F := F) (m := k) sample) :=
          (eventProb_plowDimPlanePointSample_directionPairBad_eq (K := K) (F := F)
            (m := k)).symm
    _ = eventProb (fun sample : PlowDimRepresentedHyperplaneProductSample K F k =>
          manifoldDirectionPairBad (K := K) (F := F) (m := k + 1)
            (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample)) :=
          (eventProb_plowDimRepresentedHyperplaneProductLift_directionPairBad_eq
            (K := K) (F := F) (k := k)).symm

omit [DecidableEq F] [Fintype Fˣ] in
/--
The average of restricted consistencies is the product-sampler mass obtained
by first choosing a represented hyperplane index and then a represented
plane-point sample in its coordinate chart.
-/
theorem eventProb_hyperplaneIndex_liftPlanePointAccepts_eq_avg_restrictedConsistency
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F) :
    eventProb
        (fun sample : PlowDimRepresentedHyperplaneProductSample K F k =>
          plowDimPlanePointAccepts (K := K) (F := F) (m := k + 1) B
            (deterministicPlanePointOracleOfSpacePointAtCorePatched
              (K := K) (F := F) (m := k + 1) (d0 := d0) B A c)
            (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample)) =
      Probability.avg (fun i : PlowDimRepresentedHyperplaneIndex K F k =>
        plowDimFixedCoreHyperplaneRestrictedConsistency
          (K := K) (F := F) (d0 := d0)
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i)
          B A c) := by
  classical
  rw [eventProb_prod_eq_avg_right]
  rfl

omit [DecidableEq F] [Fintype Fˣ] in
/--
The raw all-events pushforward identity for the represented-hyperplane
product sampler is false.

The counterexample is the event that the first lifted ambient direction is
zero: the product sampler chooses a `k`-dimensional chart direction, so this
event has mass `|K|^-k`, while the ambient `(k+1)`-dimensional represented
plane-point sampler gives it mass `|K|^-(k+1)`.
-/
theorem not_forall_eventProb_plowDimRepresentedHyperplaneProductLift_eq_planePoint :
    ¬ (∀ E : PlowDimPlanePointSample K F (k + 1) → Prop,
      eventProb (fun sample : PlowDimRepresentedHyperplaneProductSample K F k =>
        E (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample)) =
        eventProb E) := by
  intro hpush
  have hzero := hpush (fun sample : PlowDimPlanePointSample K F (k + 1) =>
    sample.2.1 = 0)
  rw [eventProb_plowDimRepresentedHyperplaneProductLift_firstDir_zero] at hzero
  rw [eventProb_plowDimPlanePointSample_firstDir_zero_succ] at hzero
  exact one_div_card_pow_ne_one_div_card_pow_succ (K := K) (k := k) hzero

/-- Product-sampler fixed-core consistency used in the Claim 9.1.2 comparison. -/
def plowDimFixedCoreHyperplaneProductConsistency
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F) : ℝ :=
  eventProb
    (fun sample : PlowDimRepresentedHyperplaneProductSample K F k =>
      plowDimPlanePointAccepts (K := K) (F := F) (m := k + 1) B
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := k + 1) (d0 := d0) B A c)
        (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample))

omit [DecidableEq F] [Fintype Fˣ] in
/-- Ambient fixed-core consistency restricted to nondegenerate direction pairs. -/
def plowDimFixedCorePatchedNondegenerateConsistency
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F) : ℝ :=
  eventProb (fun sample : PlowDimPlanePointSample K F (k + 1) =>
    plowDimPlanePointAccepts (K := K) (F := F) (m := k + 1) B
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) sample ∧
      ¬ manifoldDirectionPairBad (K := K) (F := F) (m := k + 1) sample)

omit [DecidableEq F] [Fintype Fˣ] in
/-- Product-sampler fixed-core consistency restricted to nondegenerate lifted pairs. -/
def plowDimFixedCoreHyperplaneProductNondegenerateConsistency
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F) : ℝ :=
  eventProb (fun sample : PlowDimRepresentedHyperplaneProductSample K F k =>
    plowDimPlanePointAccepts (K := K) (F := F) (m := k + 1) B
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := k + 1) (d0 := d0) B A c)
        (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample) ∧
      ¬ manifoldDirectionPairBad (K := K) (F := F) (m := k + 1)
        (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample))

omit [DecidableEq F] [Fintype Fˣ] in
/--
If `Bad ω` implies `E ω`, then `Pr[E] = Pr[Bad] + Pr[E ∧ ¬ Bad]`.
-/
theorem eventProb_eq_bad_add_good_of_bad_imp
    {Ω : Type*} [Fintype Ω] (E Bad : Ω → Prop)
    (hbad : ∀ ω, Bad ω → E ω) :
    eventProb E = eventProb Bad + eventProb (fun ω => E ω ∧ ¬ Bad ω) := by
  classical
  unfold eventProb Probability.avg
  have hpoint :
      ∀ ω : Ω,
        (if E ω then (1 : ℝ) else 0) =
          (if Bad ω then (1 : ℝ) else 0) +
            if (fun ω : Ω => E ω ∧ ¬ Bad ω) ω then (1 : ℝ) else 0 := by
    intro ω
    by_cases hB : Bad ω
    · have hE : E ω := hbad ω hB
      simp [hB, hE]
    · by_cases hE : E ω <;> simp [hB, hE]
  have hnum :
      (∑ ω : Ω, (if E ω then (1 : ℝ) else 0)) =
        (∑ ω : Ω, if Bad ω then (1 : ℝ) else 0) +
          ∑ ω : Ω, if (fun ω => E ω ∧ ¬ Bad ω) ω then (1 : ℝ) else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ω _hω
    exact hpoint ω
  rw [hnum, add_div]
  congr 1
  apply congrArg (fun x => x / (Fintype.card Ω : ℝ))
  apply Finset.sum_congr rfl
  intro ω _hω
  by_cases hgood : E ω ∧ ¬ Bad ω <;> simp [hgood]

omit [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F] [DecidableEq F]
    [Fintype Fˣ] in
/-- A finite event probability is the cardinality of the event subtype divided by the space size. -/
theorem eventProb_eq_card_subtype_div {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (E : Ω → Prop) [DecidablePred E] :
    eventProb E = (Fintype.card {ω : Ω // E ω} : ℝ) / (Fintype.card Ω : ℝ) := by
  classical
  unfold eventProb
  have hpoint :
      (fun ω : Ω => @ite ℝ (E ω) (Classical.propDecidable (E ω)) 1 0) =
        (fun ω : Ω => if E ω then (1 : ℝ) else 0) := by
    funext ω
    by_cases hω : E ω <;> simp [hω]
  rw [hpoint]
  rw [Probability.avg_dite_indicator (P := E), ← Fintype.card_subtype]

omit [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F] [DecidableEq F]
    [Fintype Fˣ] in
/-- The certain event has probability one on a nonempty finite space. -/
theorem eventProb_true {Ω : Type*} [Fintype Ω] [Nonempty Ω] :
    eventProb (fun _ : Ω => True) = 1 := by
  classical
  unfold eventProb Probability.avg
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Ω ≠ 0)
  simp [Finset.sum_const, nsmul_eq_mul, hcard]

omit [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F] [DecidableEq F]
    [Fintype Fˣ] in
/--
The preimage of an event under a finite map decomposes as a sigma type over
target fibers.
-/
def preimageSubtypeEquivSigma {Ω Ω' : Type*}
    (φ : Ω' → Ω) (E : Ω → Prop) :
    {ω' : Ω' // E (φ ω')} ≃
      Sigma (fun ω : {ω : Ω // E ω} => {ω' : Ω' // φ ω' = ω.1}) where
  toFun ω' := ⟨⟨φ ω'.1, ω'.2⟩, ⟨ω'.1, rfl⟩⟩
  invFun fiber := ⟨fiber.2.1, by
    rw [fiber.2.2]
    exact fiber.1.2⟩
  left_inv ω' := by
    rfl
  right_inv fiber := by
    rcases fiber with ⟨⟨ω, hω⟩, ⟨ω', hfiber⟩⟩
    cases hfiber
    rfl

omit [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F] [DecidableEq F]
    [Fintype Fˣ] in
/-- Cardinal form of the finite fiber decomposition for event preimages. -/
theorem card_preimageSubtype_eq_sum_fiber_cards {Ω Ω' : Type*}
    [Fintype Ω] [Fintype Ω'] [DecidableEq Ω]
    (φ : Ω' → Ω) (E : Ω → Prop) [DecidablePred E] :
    Fintype.card {ω' : Ω' // E (φ ω')} =
      ∑ ω : {ω : Ω // E ω}, Fintype.card {ω' : Ω' // φ ω' = ω.1} := by
  classical
  rw [Fintype.card_congr (preimageSubtypeEquivSigma φ E), Fintype.card_sigma]

omit [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F] [DecidableEq F]
    [Fintype Fˣ] in
/--
If every good target point has the same number of preimages, then the
pushforward sampler agrees with the uniform target sampler after conditioning
on the good event, stated in cross-multiplied form to avoid division by a
possibly empty good locus.
-/
theorem eventProb_pushforward_good_cross_eq_of_constant_fiber {Ω Ω' : Type*}
    [Fintype Ω] [Fintype Ω'] [DecidableEq Ω] [DecidableEq Ω']
    (φ : Ω' → Ω) (E Good : Ω → Prop) (N : ℕ)
    (hfiber :
      ∀ ω : Ω, Good ω → Fintype.card {ω' : Ω' // φ ω' = ω} = N) :
    eventProb (fun ω' : Ω' => E (φ ω') ∧ Good (φ ω')) *
        eventProb Good =
      eventProb (fun ω : Ω => E ω ∧ Good ω) *
        eventProb (fun ω' : Ω' => Good (φ ω')) := by
  classical
  have hpre_event :
      Fintype.card {ω' : Ω' // E (φ ω') ∧ Good (φ ω')} =
        Fintype.card {ω : Ω // E ω ∧ Good ω} * N := by
    calc
      Fintype.card {ω' : Ω' // E (φ ω') ∧ Good (φ ω')} =
          ∑ ω : {ω : Ω // E ω ∧ Good ω},
            Fintype.card {ω' : Ω' // φ ω' = ω.1} := by
            rw [card_preimageSubtype_eq_sum_fiber_cards
              (φ := φ) (E := fun ω : Ω => E ω ∧ Good ω)]
      _ = ∑ _ω : {ω : Ω // E ω ∧ Good ω}, N := by
            apply Finset.sum_congr rfl
            intro ω _hω
            exact hfiber ω.1 ω.2.2
      _ = Fintype.card {ω : Ω // E ω ∧ Good ω} * N := by
            simp [Finset.sum_const]
  have hpre_good :
      Fintype.card {ω' : Ω' // Good (φ ω')} =
        Fintype.card {ω : Ω // Good ω} * N := by
    calc
      Fintype.card {ω' : Ω' // Good (φ ω')} =
          ∑ ω : {ω : Ω // Good ω}, Fintype.card {ω' : Ω' // φ ω' = ω.1} := by
            rw [card_preimageSubtype_eq_sum_fiber_cards
              (φ := φ) (E := Good)]
      _ = ∑ _ω : {ω : Ω // Good ω}, N := by
            apply Finset.sum_congr rfl
            intro ω _hω
            exact hfiber ω.1 ω.2
      _ = Fintype.card {ω : Ω // Good ω} * N := by
            simp [Finset.sum_const]
  have hpre_event_real :
      (Fintype.card {ω' : Ω' // E (φ ω') ∧ Good (φ ω')} : ℝ) =
        (Fintype.card {ω : Ω // E ω ∧ Good ω} : ℝ) * (N : ℝ) := by
    exact_mod_cast hpre_event
  have hpre_good_real :
      (Fintype.card {ω' : Ω' // Good (φ ω')} : ℝ) =
        (Fintype.card {ω : Ω // Good ω} : ℝ) * (N : ℝ) := by
    exact_mod_cast hpre_good
  rw [eventProb_eq_card_subtype_div
        (fun ω' : Ω' => E (φ ω') ∧ Good (φ ω'))]
  rw [eventProb_eq_card_subtype_div Good]
  rw [eventProb_eq_card_subtype_div (fun ω : Ω => E ω ∧ Good ω)]
  rw [eventProb_eq_card_subtype_div (fun ω' : Ω' => Good (φ ω'))]
  rw [hpre_event_real, hpre_good_real]
  ring

omit [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F] [DecidableEq F]
    [Fintype Fˣ] in
/--
Let `φ : Ω' → Ω`. If the pushforward of the uniform measure and the uniform measure on `Ω`
agree on events conditioned on `¬ Bad` (in cross-multiplied form) and the pushforward gives
`Bad` at least its uniform probability, then
`Pr[E ∧ ¬ Bad] ≤ Pr'[E ∧ ¬ Bad] + (Pr'[Bad] − Pr[Bad])`, where `Pr'` is the pushforward.
-/
theorem eventProb_nonbad_le_pushforward_nonbad_add_badGap_of_conditional_cross
    {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [Nonempty Ω] [Nonempty Ω']
    (φ : Ω' → Ω) (E Bad : Ω → Prop)
    (hcond :
      eventProb (fun ω' : Ω' => E (φ ω') ∧ ¬ Bad (φ ω')) *
          eventProb (fun ω : Ω => ¬ Bad ω) =
        eventProb (fun ω : Ω => E ω ∧ ¬ Bad ω) *
          eventProb (fun ω' : Ω' => ¬ Bad (φ ω')))
    (hbad_le : eventProb Bad ≤ eventProb (fun ω' : Ω' => Bad (φ ω'))) :
    eventProb (fun ω : Ω => E ω ∧ ¬ Bad ω) ≤
      eventProb (fun ω' : Ω' => E (φ ω') ∧ ¬ Bad (φ ω')) +
        (eventProb (fun ω' : Ω' => Bad (φ ω')) - eventProb Bad) := by
  classical
  let ambientGood : ℝ := eventProb (fun ω : Ω => ¬ Bad ω)
  let productGood : ℝ := eventProb (fun ω' : Ω' => ¬ Bad (φ ω'))
  let ambientEventGood : ℝ := eventProb (fun ω : Ω => E ω ∧ ¬ Bad ω)
  let productEventGood : ℝ :=
    eventProb (fun ω' : Ω' => E (φ ω') ∧ ¬ Bad (φ ω'))
  have hambient_split :
      (1 : ℝ) = eventProb Bad + ambientGood := by
    calc
      (1 : ℝ) = eventProb (fun _ : Ω => True) :=
        (eventProb_true (Ω := Ω)).symm
      _ = eventProb Bad + eventProb (fun ω : Ω => True ∧ ¬ Bad ω) :=
        eventProb_eq_bad_add_good_of_bad_imp
          (E := fun _ : Ω => True) (Bad := Bad)
          (by intro _ω _hbad; trivial)
      _ = eventProb Bad + ambientGood := by
        simp [ambientGood]
  have hproduct_split :
      (1 : ℝ) = eventProb (fun ω' : Ω' => Bad (φ ω')) + productGood := by
    calc
      (1 : ℝ) = eventProb (fun _ : Ω' => True) :=
        (eventProb_true (Ω := Ω')).symm
      _ = eventProb (fun ω' : Ω' => Bad (φ ω')) +
            eventProb (fun ω' : Ω' => True ∧ ¬ Bad (φ ω')) :=
        eventProb_eq_bad_add_good_of_bad_imp
          (E := fun _ : Ω' => True)
          (Bad := fun ω' : Ω' => Bad (φ ω'))
          (by intro _ω _hbad; trivial)
      _ = eventProb (fun ω' : Ω' => Bad (φ ω')) + productGood := by
        simp [productGood]
  have hproductGood_le : productGood ≤ ambientGood := by
    nlinarith
  have hgap :
      ambientGood - productGood =
        eventProb (fun ω' : Ω' => Bad (φ ω')) - eventProb Bad := by
    nlinarith
  have hambientEventGood_le_good : ambientEventGood ≤ ambientGood := by
    exact eventProb_mono (fun ω hω => hω.2)
  have hdiff_nonneg : 0 ≤ ambientGood - productGood := by
    nlinarith
  have hcond' :
      productEventGood * ambientGood = ambientEventGood * productGood := by
    simpa [ambientGood, productGood, ambientEventGood, productEventGood] using hcond
  have hmain :
      ambientEventGood ≤ productEventGood + (ambientGood - productGood) := by
    by_cases hgood_zero : ambientGood = 0
    · have hnonneg := eventProb_nonneg (fun ω : Ω => E ω ∧ ¬ Bad ω)
      have hambientEventGood_zero : ambientEventGood = 0 := by
        apply le_antisymm
        · simpa [ambientGood, hgood_zero] using hambientEventGood_le_good
        · simpa [ambientEventGood] using hnonneg
      have hprod_nonneg :=
        eventProb_nonneg (fun ω' : Ω' => E (φ ω') ∧ ¬ Bad (φ ω'))
      nlinarith
    · have hgood_pos : 0 < ambientGood := by
        exact lt_of_le_of_ne (eventProb_nonneg (fun ω : Ω => ¬ Bad ω))
          (Ne.symm hgood_zero)
      have hmul :
          ambientEventGood * ambientGood ≤
            (productEventGood + (ambientGood - productGood)) * ambientGood := by
        have hmul_le :
            ambientEventGood * (ambientGood - productGood) ≤
              ambientGood * (ambientGood - productGood) :=
          mul_le_mul_of_nonneg_right hambientEventGood_le_good hdiff_nonneg
        nlinarith
      nlinarith
  change ambientEventGood ≤
    productEventGood + (eventProb (fun ω' : Ω' => Bad (φ ω')) - eventProb Bad)
  rw [← hgap]
  exact hmain

omit [DecidableEq F] [Fintype Fˣ] in
/-- Ambient bad-direction mass in the hyperplane-product comparison. -/
def plowDimFixedCorePatchedBadDirectionMass : ℝ :=
  eventProb (fun sample : PlowDimPlanePointSample K F (k + 1) =>
    manifoldDirectionPairBad (K := K) (F := F) (m := k + 1) sample)

omit [DecidableEq F] [Fintype Fˣ] in
/-- Product-sampler bad-direction mass in the hyperplane-product comparison. -/
def plowDimFixedCoreHyperplaneProductBadDirectionMass : ℝ :=
  eventProb (fun sample : PlowDimRepresentedHyperplaneProductSample K F k =>
    manifoldDirectionPairBad (K := K) (F := F) (m := k + 1)
      (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample))

omit [DecidableEq F] [Fintype Fˣ] in
/--
Finite-geometric counting theorem for represented hyperplanes.

On the nonbad locus, the sampled directions span a two-dimensional
`K`-subspace of `K^(k+1)`.  The support-count geometry above reduces the
product-lift fiber over an ambient sample to the number of represented
hyperplanes whose affine carrier contains the sampled base point and whose
direction module contains that two-plane.  For `2 ≤ k`, this number is
constant over all nonbad ambient samples.
-/
theorem plowDimRepresentedHyperplaneSupportCount_constant_on_nonbad
    (hk : 2 ≤ k) :
    ∃ N : ℕ, ∀ sample : PlowDimPlanePointSample K F (k + 1),
      ¬ manifoldDirectionPairBad (K := K) (F := F) (m := k + 1) sample →
        plowDimRepresentedHyperplaneSupportCount
          (K := K) (F := F) (k := k) sample = N := by
  rcases plowDimRepresentedHyperplanePointTwoPlaneSupportCount_constant
      (K := K) (F := F) (k := k) hk with
    ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro sample hnotbad
  rw [plowDimRepresentedHyperplaneSupportCount_eq_geometricSupportCount
    (K := K) (F := F) (k := k) sample]
  rw [plowDimRepresentedHyperplaneGeometricSupportCount_eq_pointDirectionSupportCount
    (K := K) (F := F) (k := k) sample]
  apply hN
  exact plowDimDirectionPairSpan_finrank_eq_two_of_not_bad
    (K := K) (m := k + 1) (by
      simpa [manifoldDirectionPairBad] using hnotbad)

omit [DecidableEq F] [Fintype Fˣ] in
/--
Conditional pushforward identity on the nonbad locus for the represented
hyperplane product lift, stated in cross-multiplied form.
-/
theorem eventProb_plowDimRepresentedHyperplaneProductLift_nonbad_cross_eq
    (hk : 2 ≤ k)
    (E : PlowDimPlanePointSample K F (k + 1) → Prop) :
    eventProb (fun sample : PlowDimRepresentedHyperplaneProductSample K F k =>
        E (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample) ∧
          ¬ manifoldDirectionPairBad (K := K) (F := F) (m := k + 1)
            (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample)) *
      eventProb (fun sample : PlowDimPlanePointSample K F (k + 1) =>
        ¬ manifoldDirectionPairBad (K := K) (F := F) (m := k + 1) sample) =
    eventProb (fun sample : PlowDimPlanePointSample K F (k + 1) =>
        E sample ∧
          ¬ manifoldDirectionPairBad (K := K) (F := F) (m := k + 1) sample) *
      eventProb (fun sample : PlowDimRepresentedHyperplaneProductSample K F k =>
        ¬ manifoldDirectionPairBad (K := K) (F := F) (m := k + 1)
          (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample)) := by
  classical
  rcases plowDimRepresentedHyperplaneSupportCount_constant_on_nonbad
      (K := K) (F := F) (k := k) hk with
    ⟨N, hN⟩
  refine
    eventProb_pushforward_good_cross_eq_of_constant_fiber
      (φ := plowDimRepresentedHyperplaneProductLift (K := K) (F := F) (k := k))
      (E := E)
      (Good := fun sample : PlowDimPlanePointSample K F (k + 1) =>
        ¬ manifoldDirectionPairBad (K := K) (F := F) (m := k + 1) sample)
      N ?_
  intro sample hnotbad
  change
    Fintype.card
        (PlowDimRepresentedHyperplaneProductLiftFiber
          (K := K) (F := F) (k := k) sample) = N
  rw [plowDimRepresentedHyperplaneProductLiftFiber_card_eq_supportCount,
    hN sample hnotbad]

omit [DecidableEq F] [Fintype Fˣ] in
/--
Nondegenerate sampler comparison for Claim 9.1.2 of the paper.

The unnormalized equality between ambient and represented-product
nondegenerate masses is false: the represented product sampler overweights
degenerate direction pairs, so it correspondingly underweights the
nondegenerate locus.  The statement needed by the induction is that the
loss on any nondegenerate acceptance event is bounded by exactly the surplus
bad-direction mass.

The geometric input is the finite support-count theorem
`plowDimRepresentedHyperplaneSupportCount_constant_on_nonbad`; from that
constant fiber count, the conditional nondegenerate pushforward
and the displayed bad-gap compensation follow.
-/
theorem plowDimFixedCorePatchedNondegenerateConsistency_le_representedHyperplaneProduct_add_badGap
    (hk : 2 ≤ k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F) :
    plowDimFixedCorePatchedNondegenerateConsistency
        (K := K) (F := F) (d0 := d0) B A c ≤
      plowDimFixedCoreHyperplaneProductNondegenerateConsistency
        (K := K) (F := F) (d0 := d0) B A c +
        (plowDimFixedCoreHyperplaneProductBadDirectionMass (K := K) (F := F) (k := k) -
          plowDimFixedCorePatchedBadDirectionMass (K := K) (F := F) (k := k)) := by
  classical
  let : Nonempty (PlowDimRepresentedHyperplaneIndex K F k) :=
    plowDimRepresentedHyperplaneIndex_nonempty (K := K) (F := F) (k := k)
  let Event : PlowDimPlanePointSample K F (k + 1) → Prop :=
    fun sample =>
      plowDimPlanePointAccepts (K := K) (F := F) (m := k + 1) B
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := k + 1) (d0 := d0) B A c)
        sample
  let Bad : PlowDimPlanePointSample K F (k + 1) → Prop :=
    fun sample =>
      manifoldDirectionPairBad (K := K) (F := F) (m := k + 1) sample
  have hcond :
      eventProb (fun sample : PlowDimRepresentedHyperplaneProductSample K F k =>
          Event (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample) ∧
            ¬ Bad (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample)) *
        eventProb (fun sample : PlowDimPlanePointSample K F (k + 1) =>
          ¬ Bad sample) =
      eventProb (fun sample : PlowDimPlanePointSample K F (k + 1) =>
          Event sample ∧ ¬ Bad sample) *
        eventProb (fun sample : PlowDimRepresentedHyperplaneProductSample K F k =>
          ¬ Bad (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample)) := by
    simpa [Event, Bad] using
      eventProb_plowDimRepresentedHyperplaneProductLift_nonbad_cross_eq
        (K := K) (F := F) (k := k) hk Event
  have hbad_le :
      eventProb Bad ≤
        eventProb (fun sample : PlowDimRepresentedHyperplaneProductSample K F k =>
          Bad (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample)) := by
    simpa [Bad] using
      eventProb_plowDimPlanePointSample_directionPairBad_succ_le_productLift
        (K := K) (F := F) (k := k)
  have hgap :=
    eventProb_nonbad_le_pushforward_nonbad_add_badGap_of_conditional_cross
      (φ := plowDimRepresentedHyperplaneProductLift (K := K) (F := F) (k := k))
      (E := Event) (Bad := Bad) hcond hbad_le
  simpa [Event, Bad, plowDimFixedCorePatchedNondegenerateConsistency,
    plowDimFixedCoreHyperplaneProductNondegenerateConsistency,
    plowDimFixedCoreHyperplaneProductBadDirectionMass,
    plowDimFixedCorePatchedBadDirectionMass] using hgap

omit [DecidableEq F] [Fintype Fˣ] in
/--
Sampler theorem for Claim 9.1.2 of the paper, for the fixed-core represented sampler.

The all-events pushforward identity is false for represented samples because
degenerate direction pairs are overweighted.  The Claim 9.1.2 induction step
only needs a lower bound for the acceptance/consistency event.  Degenerate
direction pairs are automatically accepting in `plowDimPlanePointAccepts`; on
the nondegenerate locus, the finite-geometric argument uses the
paper's uniform represented-plane counting theorem.  Thus the represented
hyperplane product consistency dominates the ambient fixed-core consistency.

The proof combines the conditional nondegenerate pushforward bound with the
degenerate overweight comparison and splits each consistency probability into
its degenerate and nondegenerate contributions.
-/
theorem plowDimFixedCorePatchedConsistency_le_representedHyperplaneProductConsistency
    (hk : 2 ≤ k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F) :
    plowDimLemma9FixedCorePatchedConsistency
        (K := K) (F := F) (m := k + 1) (d0 := d0) B A c ≤
      plowDimFixedCoreHyperplaneProductConsistency
        (K := K) (F := F) (d0 := d0) B A c := by
  classical
  have hambient_split :
      plowDimLemma9FixedCorePatchedConsistency
          (K := K) (F := F) (m := k + 1) (d0 := d0) B A c =
        plowDimFixedCorePatchedBadDirectionMass (K := K) (F := F) (k := k) +
        plowDimFixedCorePatchedNondegenerateConsistency
          (K := K) (F := F) (d0 := d0) B A c := by
    unfold plowDimLemma9FixedCorePatchedConsistency
      plowDimFixedCorePatchedNondegenerateConsistency
      plowDimFixedCorePatchedBadDirectionMass
    exact eventProb_eq_bad_add_good_of_bad_imp
      (E := fun sample : PlowDimPlanePointSample K F (k + 1) =>
        plowDimPlanePointAccepts (K := K) (F := F) (m := k + 1) B
          (deterministicPlanePointOracleOfSpacePointAtCorePatched
            (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) sample)
      (Bad := fun sample : PlowDimPlanePointSample K F (k + 1) =>
        manifoldDirectionPairBad (K := K) (F := F) (m := k + 1) sample)
      (by intro sample hbad; exact Or.inl hbad)
  have hproduct_split :
      plowDimFixedCoreHyperplaneProductConsistency
          (K := K) (F := F) (d0 := d0) B A c =
        plowDimFixedCoreHyperplaneProductBadDirectionMass (K := K) (F := F) (k := k) +
        plowDimFixedCoreHyperplaneProductNondegenerateConsistency
          (K := K) (F := F) (d0 := d0) B A c := by
    unfold plowDimFixedCoreHyperplaneProductConsistency
      plowDimFixedCoreHyperplaneProductNondegenerateConsistency
      plowDimFixedCoreHyperplaneProductBadDirectionMass
    exact eventProb_eq_bad_add_good_of_bad_imp
      (E := fun sample : PlowDimRepresentedHyperplaneProductSample K F k =>
        plowDimPlanePointAccepts (K := K) (F := F) (m := k + 1) B
          (deterministicPlanePointOracleOfSpacePointAtCorePatched
            (K := K) (F := F) (m := k + 1) (d0 := d0) B A c)
          (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample))
      (Bad := fun sample : PlowDimRepresentedHyperplaneProductSample K F k =>
        manifoldDirectionPairBad (K := K) (F := F) (m := k + 1)
          (plowDimRepresentedHyperplaneProductLift (K := K) (F := F) sample))
      (by intro sample hbad; exact Or.inl hbad)
  rw [hambient_split, hproduct_split]
  have hgood :=
    plowDimFixedCorePatchedNondegenerateConsistency_le_representedHyperplaneProduct_add_badGap
      (K := K) (F := F) (d0 := d0) hk B A c
  linarith

omit [DecidableEq F] [Fintype Fˣ] in
theorem eventProb_hyperplanePlanePoint_baseAgreement_eq_restrictedPointAgreement
    (h : PlowDimRepresentedHyperplane K F k)
    (B : ManifoldAmbient F (k + 1) → F)
    (P : MvPolynomial (Fin k) F) :
    eventProb (fun sample : PlowDimPlanePointSample K F k =>
      B (h.point sample.1) = MvPolynomial.eval sample.1 P) =
        plowDimFixedCoreHyperplaneRestrictedPointAgreement
          (K := K) (F := F) h B P := by
  exact eventProb_plowDimPlanePoint_base_eq
    (K := K) (F := F) (m := k)
    (fun x : ManifoldAmbient F k => B (h.point x) = MvPolynomial.eval x P)

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Local explanation plus lifted fixed-core acceptance forces point agreement in
the hyperplane coordinate chart.
-/
theorem plowDimFixedCoreHyperplaneExplains_accepts_imp_baseAgreement
    (h : PlowDimRepresentedHyperplane K F k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin k) F)
    (sample : PlowDimPlanePointSample K F k)
    (hexpl :
      plowDimFixedCoreHyperplaneExplains
        (K := K) (F := F) (d0 := d0) h B A c P sample)
    (haccept :
      plowDimPlanePointAccepts (K := K) (F := F) (m := k + 1) B
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := k + 1) (d0 := d0) B A c)
        (h.liftPlanePointSample sample)) :
    B (h.point sample.1) = MvPolynomial.eval sample.1 P := by
  classical
  unfold plowDimPlanePointAccepts at haccept
  rcases haccept with hbad | hvalue
  · have hdep :
        spacePointDependent (K := K) (F := F)
          (planePointBasePointFromQuery (K := K) (F := F)
            (h.point sample.1) c (h.liftDirection sample.2.1) (h.liftDirection sample.2.2))
          (h.liftDirection sample.2.1) (h.liftDirection sample.2.2) := by
      exact manifoldDirectionPairBad_imp_spacePointDependent
        (K := K) (F := F) (m := k + 1)
        (planePointBasePointFromQuery (K := K) (F := F)
            (h.point sample.1) c (h.liftDirection sample.2.1)
            (h.liftDirection sample.2.2),
          h.liftDirection sample.2.1, h.liftDirection sample.2.2)
        (by simpa [SubfieldAffineFlat.liftPlanePointSample, manifoldDirectionPairBad] using hbad)
    have hlocal :
        deterministicPlanePointOracleOfSpacePointAtCorePatched
            (K := K) (F := F) (m := k + 1) (d0 := d0) B A c
            (h.liftPlanePointSample sample) =
          MvPolynomial.C (B (h.point sample.1)) := by
      simp [deterministicPlanePointOracleOfSpacePointAtCorePatched,
        SubfieldAffineFlat.liftPlanePointSample, hdep]
    calc
      B (h.point sample.1)
          = MvPolynomial.eval (plowDimPlanePointParam F)
              (deterministicPlanePointOracleOfSpacePointAtCorePatched
                (K := K) (F := F) (m := k + 1) (d0 := d0) B A c
                (h.liftPlanePointSample sample)) := by
              rw [hlocal]
              simp
      _ = MvPolynomial.eval (plowDimPlanePointParam F)
              (plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := k)
                P sample) := by
              rw [plowDimFixedCoreHyperplaneExplains] at hexpl
              rw [hexpl]
      _ = MvPolynomial.eval sample.1 P :=
              eval_plowDimPlanePointGlobalRestriction_base
                (K := K) (F := F) (m := k) P sample
  · rw [plowDimFixedCoreHyperplaneExplains] at hexpl
    calc
      B (h.point sample.1)
          = MvPolynomial.eval (plowDimPlanePointParam F)
              (deterministicPlanePointOracleOfSpacePointAtCorePatched
                (K := K) (F := F) (m := k + 1) (d0 := d0) B A c
                (h.liftPlanePointSample sample)) := hvalue.symm
      _ = MvPolynomial.eval (plowDimPlanePointParam F)
              (plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := k)
                P sample) := by
              rw [hexpl]
      _ = MvPolynomial.eval sample.1 P :=
              eval_plowDimPlanePointGlobalRestriction_base
                (K := K) (F := F) (m := k) P sample

omit [DecidableEq F] [Fintype Fˣ] in
/--
The restricted accepted-and-explained mass is bounded by restricted point
agreement, the fixed-core analogue of the finite selection fact used in
Claim 9.1.1.
-/
theorem plowDimFixedCoreHyperplaneRestrictedAcceptExplainedMass_le_pointAgreement
    (h : PlowDimRepresentedHyperplane K F k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin k) F) :
    plowDimFixedCoreHyperplaneRestrictedAcceptExplainedMass
        (K := K) (F := F) (d0 := d0) h B A c P ≤
      plowDimFixedCoreHyperplaneRestrictedPointAgreement
        (K := K) (F := F) h B P := by
  calc
    plowDimFixedCoreHyperplaneRestrictedAcceptExplainedMass
        (K := K) (F := F) (d0 := d0) h B A c P
        ≤ eventProb (fun sample : PlowDimPlanePointSample K F k =>
            B (h.point sample.1) = MvPolynomial.eval sample.1 P) := by
            apply eventProb_mono
            intro sample hsample
            exact plowDimFixedCoreHyperplaneExplains_accepts_imp_baseAgreement
              (K := K) (F := F) (d0 := d0) h B A c P sample hsample.2 hsample.1
    _ = plowDimFixedCoreHyperplaneRestrictedPointAgreement
          (K := K) (F := F) h B P :=
            eventProb_hyperplanePlanePoint_baseAgreement_eq_restrictedPointAgreement
              (K := K) (F := F) h B P

omit [DecidableEq F] [Fintype Fˣ] in
/--
Uniformity theorem for Claim 9.1.2 of the paper.

This is the counting/self-similarity statement needed by Claim
9.1.2: averaging the lifted restricted plane-vs-point consistency over
represented ambient hyperplanes dominates the original fixed-core
plane-vs-point consistency.

The stronger equality is false for the raw represented sampler, because it
overweights degenerate direction pairs.  The lower-bound form is enough for
the Claim 2(k) `→` Claim 1(k+1) induction step.
-/
theorem plowDimFixedCoreHyperplane_consistency_le_average_restrictedConsistency
    (hk : 2 ≤ k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F) :
    plowDimLemma9FixedCorePatchedConsistency
        (K := K) (F := F) (m := k + 1) (d0 := d0) B A c ≤
      Probability.avg (fun i : PlowDimRepresentedHyperplaneIndex K F k =>
        plowDimFixedCoreHyperplaneRestrictedConsistency
          (K := K) (F := F) (d0 := d0)
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i)
          B A c) := by
  have hproduct :=
    plowDimFixedCorePatchedConsistency_le_representedHyperplaneProductConsistency
      (K := K) (F := F) (d0 := d0) hk B A c
  rw [plowDimFixedCoreHyperplaneProductConsistency] at hproduct
  rw [eventProb_hyperplaneIndex_liftPlanePointAccepts_eq_avg_restrictedConsistency
    (K := K) (F := F) (d0 := d0) B A c] at hproduct
  exact hproduct

/-- The sampler-equivalence data for the restrictions of the fixed-core surface to represented
hyperplanes, indexed by `PlowDimRepresentedHyperplaneIndex`; `consistency_le_average` is
`plowDimFixedCoreHyperplane_consistency_le_average_restrictedConsistency`. -/
def plowDimFixedCoreHyperplaneRestrictionSamplerEquivalence
    (hk : 2 ≤ k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F) :
    PlowDimFixedCoreHyperplaneRestrictionSamplerEquivalence
      (K := K) (F := F) (d0 := d0) hk B A c where
  Hyperplane := PlowDimRepresentedHyperplaneIndex K F k
  hyperplaneFintype := inferInstance
  restrictedSurface := fun i =>
    plowDimFixedCoreHyperplaneRestrictedSurface
      (K := K) (F := F) (d0 := d0)
      (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i)
      B A c
  consistency_le_average := by
    change plowDimLemma9FixedCorePatchedConsistency (K := K) (F := F) (m := k + 1) (d0 := d0)
        B A c
      ≤
      Probability.avg (fun i : PlowDimRepresentedHyperplaneIndex K F k =>
          plowDimFixedCoreHyperplaneRestrictedConsistency
            (K := K) (F := F) (d0 := d0)
            (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i)
            B A c)
    exact plowDimFixedCoreHyperplane_consistency_le_average_restrictedConsistency
      (K := K) (F := F) (d0 := d0) hk B A c

/-- The hyperplane restrictions `HyperplaneRestrictions` of the fixed-core patched surface given
by `plowDimFixedCoreHyperplaneRestrictionSamplerEquivalence`. -/
def plowDimFixedCoreHyperplaneRestrictionData
    (hk : 2 ≤ k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F) :
    HyperplaneRestrictions F
      (plowDimLemma9FixedCorePatchedSurface
        (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) d0 :=
  PlowDimFixedCoreHyperplaneRestrictionSamplerEquivalence.toHyperplaneRestrictions
    (K := K) (F := F) (d0 := d0)
    (plowDimFixedCoreHyperplaneRestrictionSamplerEquivalence
      (K := K) (F := F) (d0 := d0) hk B A c)

/-- Independent ambient subfield-line direction carried by the Section 8 line samples. -/
abbrev PlowDimFixedCoreSection8LineCore (K : Type*) (k : ℕ) :=
  ManifoldDirection K (k + 1)

/-- Fixed-core Section 8 line-sampler sample: line direction, chart point, and hyperplane pair. -/
abbrev PlowDimFixedCoreSection8LineSample
    (K F : Type*) [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F]
    (k : ℕ) :=
  (PlowDimFixedCoreSection8LineCore K k × ManifoldAmbient F k) ×
    (PlowDimRepresentedHyperplaneIndex K F k ×
      PlowDimRepresentedHyperplaneIndex K F k)

/--
The Section 8 one-hyperplane success predicate for a family of local coordinate decoders on
the represented hyperplane restrictions.
-/
def plowDimFixedCoreSection8PointSuccess
    (B : ManifoldAmbient F (k + 1) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (_core : Unit) (i : PlowDimRepresentedHyperplaneIndex K F k)
    (x : ManifoldAmbient F k) : Prop :=
  B ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i).point x) =
    MvPolynomial.eval x (localPolynomial i)

omit [DecidableEq F] [Fintype Fˣ] in
/--
Section 8 one-hyperplane success predicate for the line-sampler
version.  The independent ambient line direction is sampled for the density
test and is intentionally ignored by the local hyperplane success check.
-/
def plowDimFixedCoreSection8LinePointSuccess
    (B : ManifoldAmbient F (k + 1) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (_line : PlowDimFixedCoreSection8LineCore K k)
    (i : PlowDimRepresentedHyperplaneIndex K F k)
    (x : ManifoldAmbient F k) : Prop :=
  B ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i).point x) =
    MvPolynomial.eval x (localPolynomial i)

omit [DecidableEq F] [Fintype Fˣ] in
/--
A global ambient polynomial explains one represented hyperplane local decoder
when its restriction to the hyperplane chart agrees pointwise with the local
polynomial.
-/
def plowDimFixedCoreSection8PairExplains
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (P : MvPolynomial (Fin (k + 1)) F)
    (i : PlowDimRepresentedHyperplaneIndex K F k) : Prop :=
  ∀ x : ManifoldAmbient F k,
    MvPolynomial.eval x (localPolynomial i) =
      MvPolynomial.eval
        ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i).point x) P

omit [DecidableEq F] [Fintype Fˣ] in
/-- The ambient point sampled from the left represented hyperplane in Section 8. -/
def plowDimFixedCoreSection8LeftPoint
    (sample :
      (Unit × ManifoldAmbient F k) ×
        (PlowDimRepresentedHyperplaneIndex K F k ×
          PlowDimRepresentedHyperplaneIndex K F k)) :
    ManifoldAmbient F (k + 1) :=
  (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) sample.2.1).point
    sample.1.2

omit [DecidableEq F] [Fintype Fˣ] in
/-- The ambient point sampled from the right represented hyperplane in Section 8. -/
def plowDimFixedCoreSection8RightPoint
    (sample :
      (Unit × ManifoldAmbient F k) ×
        (PlowDimRepresentedHyperplaneIndex K F k ×
          PlowDimRepresentedHyperplaneIndex K F k)) :
    ManifoldAmbient F (k + 1) :=
  (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) sample.2.2).point
    sample.1.2

omit [DecidableEq F] [Fintype Fˣ] in
/-- Global agreement at the left ambient point sampled in Section 8. -/
def plowDimFixedCoreSection8LeftGlobalAgreement
    (B : ManifoldAmbient F (k + 1) → F)
    (P : MvPolynomial (Fin (k + 1)) F)
    (sample :
      (Unit × ManifoldAmbient F k) ×
        (PlowDimRepresentedHyperplaneIndex K F k ×
          PlowDimRepresentedHyperplaneIndex K F k)) : Prop :=
  B (plowDimFixedCoreSection8LeftPoint (K := K) (F := F) sample) =
    MvPolynomial.eval (plowDimFixedCoreSection8LeftPoint (K := K) (F := F) sample) P

omit [DecidableEq F] [Fintype Fˣ] in
/-- Global agreement at the right ambient point sampled in Section 8. -/
def plowDimFixedCoreSection8RightGlobalAgreement
    (B : ManifoldAmbient F (k + 1) → F)
    (P : MvPolynomial (Fin (k + 1)) F)
    (sample :
      (Unit × ManifoldAmbient F k) ×
        (PlowDimRepresentedHyperplaneIndex K F k ×
          PlowDimRepresentedHyperplaneIndex K F k)) : Prop :=
  B (plowDimFixedCoreSection8RightPoint (K := K) (F := F) sample) =
    MvPolynomial.eval (plowDimFixedCoreSection8RightPoint (K := K) (F := F) sample) P

omit [DecidableEq F] [Fintype Fˣ] in
/--
If the left hyperplane succeeds and a global polynomial explains both local
decoders, then the point sampled from the left hyperplane is a global
agreement point.
-/
theorem plowDimFixedCoreSection8_leftGlobalAgreement_of_success_of_pairExplains
    (B : ManifoldAmbient F (k + 1) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (P : MvPolynomial (Fin (k + 1)) F)
    (sample :
      (Unit × ManifoldAmbient F k) ×
        (PlowDimRepresentedHyperplaneIndex K F k ×
          PlowDimRepresentedHyperplaneIndex K F k))
    (hsuccess :
      twoHyperplaneSuccessEvent
        (plowDimFixedCoreSection8PointSuccess
          (K := K) (F := F) (k := k) B localPolynomial) sample)
    (hexplains :
      pairSampleExplains
        (Core := Unit) (Point := ManifoldAmbient F k)
        (plowDimFixedCoreSection8PairExplains
          (K := K) (F := F) (k := k) localPolynomial) P sample) :
    plowDimFixedCoreSection8LeftGlobalAgreement
      (K := K) (F := F) (k := k) B P sample := by
  exact hsuccess.1.trans (hexplains.1 sample.1.2)

omit [DecidableEq F] [Fintype Fˣ] in
/--
If the right hyperplane succeeds and a global polynomial explains both local
decoders, then the point sampled from the right hyperplane is a global
agreement point.
-/
theorem plowDimFixedCoreSection8_rightGlobalAgreement_of_success_of_pairExplains
    (B : ManifoldAmbient F (k + 1) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (P : MvPolynomial (Fin (k + 1)) F)
    (sample :
      (Unit × ManifoldAmbient F k) ×
        (PlowDimRepresentedHyperplaneIndex K F k ×
          PlowDimRepresentedHyperplaneIndex K F k))
    (hsuccess :
      twoHyperplaneSuccessEvent
        (plowDimFixedCoreSection8PointSuccess
          (K := K) (F := F) (k := k) B localPolynomial) sample)
    (hexplains :
      pairSampleExplains
        (Core := Unit) (Point := ManifoldAmbient F k)
        (plowDimFixedCoreSection8PairExplains
          (K := K) (F := F) (k := k) localPolynomial) P sample) :
    plowDimFixedCoreSection8RightGlobalAgreement
      (K := K) (F := F) (k := k) B P sample := by
  exact hsuccess.2.trans (hexplains.2 sample.1.2)

omit [DecidableEq F] [Fintype Fˣ] in
/--
Subfield-line density through the left ambient point of a Section 8
represented-hyperplane pair sample.
-/
def plowDimFixedCoreSection8LeftLineDensity
    (B : ManifoldAmbient F (k + 1) → F)
    (P : MvPolynomial (Fin (k + 1)) F)
    (sample : PlowDimFixedCoreSection8LineSample K F k) : ℝ :=
  subfieldLineEventDensity (K := K) (F := F)
    (fun x : ManifoldAmbient F (k + 1) => B x = MvPolynomial.eval x P)
    (sample.1.1,
      (plowDimRepresentedHyperplaneOfIndex
        (K := K) (F := F) (k := k) sample.2.1).point sample.1.2)

omit [DecidableEq F] [Fintype Fˣ] in
/--
Uniformity of the represented-hyperplane point projection: a uniformly chosen represented
ambient hyperplane and a uniformly chosen chart point on it project to a uniform ambient point.
-/
theorem uniformAvg_plowDimRepresentedHyperplanePointProjection_eq
    (f : ManifoldAmbient F (k + 1) → ℝ) :
    Probability.avg (fun sample :
        PlowDimRepresentedHyperplaneIndex K F k × ManifoldAmbient F k =>
      f ((plowDimRepresentedHyperplaneOfIndex
        (K := K) (F := F) (k := k) sample.1).point sample.2)) =
      Probability.avg f := by
  classical
  let := plowDimRepresentedHyperplaneFintype (K := K) (F := F) (k := k)
  let :
      Nonempty
        {h : PlowDimRepresentedHyperplane K F k //
          (0 : ManifoldAmbient F (k + 1)) ∈ h.carrier} :=
    ⟨⟨plowDimStandardRepresentedHyperplane (K := K) (F := F) (k := k), by
      simpa [plowDimStandardRepresentedHyperplane] using
        (SubfieldAffineFlat.base_mem_carrier
          (plowDimStandardRepresentedHyperplane (K := K) (F := F) (k := k)))⟩⟩
  rw [avg_prod_eq_avg_right]
  change Probability.avg (fun i : PlowDimRepresentedHyperplaneIndex K F k =>
      Probability.avg (fun x : ManifoldAmbient F k =>
        f ((plowDimRepresentedHyperplaneOfIndex
          (K := K) (F := F) (k := k) i).point x))) =
    Probability.avg f
  calc
    Probability.avg (fun i : PlowDimRepresentedHyperplaneIndex K F k =>
        Probability.avg (fun x : ManifoldAmbient F k =>
          f ((plowDimRepresentedHyperplaneOfIndex
            (K := K) (F := F) (k := k) i).point x)))
        =
      Probability.avg (fun h : PlowDimRepresentedHyperplane K F k =>
        Probability.avg (fun x : ManifoldAmbient F k => f (h.point x)))
        := by
          exact avg_plowDimRepresentedHyperplaneIndex_eq
            (K := K) (F := F) (k := k)
            (fun h : PlowDimRepresentedHyperplane K F k =>
              Probability.avg (fun x : ManifoldAmbient F k => f (h.point x)))
    _ = Probability.avg (fun sample :
            PlowDimRepresentedHyperplane K F k × ManifoldAmbient F k =>
          f (sample.1.point sample.2)) := by
          exact (avg_prod_eq_avg_right
            (fun sample : PlowDimRepresentedHyperplane K F k × ManifoldAmbient F k =>
              f (sample.1.point sample.2))).symm
    _ = Probability.avg (fun sample :
          ManifoldAmbient F (k + 1) ×
            {h : PlowDimRepresentedHyperplane K F k //
              (0 : ManifoldAmbient F (k + 1)) ∈ h.carrier} =>
        f sample.1) := by
          exact uniformAvg_equiv
            (plowDimRepresentedHyperplanePointProjectionEquiv
              (K := K) (F := F) (k := k))
            (fun sample :
              ManifoldAmbient F (k + 1) ×
                {h : PlowDimRepresentedHyperplane K F k //
                  (0 : ManifoldAmbient F (k + 1)) ∈ h.carrier} =>
              f sample.1)
    _ = Probability.avg f := by
          exact uniformAvg_prod_fst_eq f

omit [DecidableEq F] [Fintype Fˣ] in
/--
Adding an independent ambient line direction preserves the represented
hyperplane point-projection uniformity.
-/
theorem uniformAvg_plowDimRepresentedHyperplaneLinePointProjection_eq
    (f : (ManifoldDirection K (k + 1) × ManifoldAmbient F (k + 1)) → ℝ) :
    Probability.avg (fun sample :
        PlowDimFixedCoreSection8LineCore K k ×
          (PlowDimRepresentedHyperplaneIndex K F k × ManifoldAmbient F k) =>
      f (sample.1,
        (plowDimRepresentedHyperplaneOfIndex
          (K := K) (F := F) (k := k) sample.2.1).point sample.2.2)) =
      Probability.avg f := by
  rw [avg_prod_eq_avg_right]
  rw [avg_prod_eq_avg_right]
  apply Probability.avg_eq_of_const
  intro y
  exact
    uniformAvg_plowDimRepresentedHyperplanePointProjection_eq
      (K := K) (F := F) (k := k)
      (fun x : ManifoldAmbient F (k + 1) => f (y, x))

omit [DecidableEq F] [Fintype Fˣ] in
/--
The projection from the fixed-core Section 8 line-sampler sample to the ambient subfield-line
sample `(direction, point)` of Corollary 5.6.
-/
def plowDimFixedCoreSection8LineProjection
    (sample : PlowDimFixedCoreSection8LineSample K F k) :
    ManifoldDirection K (k + 1) × ManifoldAmbient F (k + 1) :=
  (sample.1.1,
    (plowDimRepresentedHyperplaneOfIndex
      (K := K) (F := F) (k := k) sample.2.1).point sample.1.2)

omit [DecidableEq F] [Fintype Fˣ] in
/--
Uniformity of the Section 8 line projection: choosing an ambient line direction, a represented
hyperplane, a chart point on that hyperplane and an independent second hyperplane projects to a
uniform `(direction, ambient point)`. This lets the subfield-line variance theorem be applied.
-/
theorem uniformAvg_plowDimFixedCoreSection8LineProjection_eq
    (f : (ManifoldDirection K (k + 1) × ManifoldAmbient F (k + 1)) → ℝ) :
    Probability.avg (fun sample : PlowDimFixedCoreSection8LineSample K F k =>
      f (plowDimFixedCoreSection8LineProjection
        (K := K) (F := F) (k := k) sample)) =
      Probability.avg f := by
  classical
  let e : PlowDimFixedCoreSection8LineSample K F k ≃
      (PlowDimFixedCoreSection8LineCore K k ×
          (PlowDimRepresentedHyperplaneIndex K F k × ManifoldAmbient F k)) ×
        PlowDimRepresentedHyperplaneIndex K F k :=
    { toFun := fun sample => ((sample.1.1, (sample.2.1, sample.1.2)), sample.2.2)
      invFun := fun sample => ((sample.1.1, sample.1.2.2), (sample.1.2.1, sample.2))
      left_inv := by
        intro sample
        rcases sample with ⟨⟨y, x⟩, ⟨i, j⟩⟩
        rfl
      right_inv := by
        intro sample
        rcases sample with ⟨⟨y, i, x⟩, j⟩
        rfl }
  let g :
      PlowDimFixedCoreSection8LineCore K k ×
        (PlowDimRepresentedHyperplaneIndex K F k × ManifoldAmbient F k) → ℝ :=
    fun sample =>
      f (sample.1,
        (plowDimRepresentedHyperplaneOfIndex
          (K := K) (F := F) (k := k) sample.2.1).point sample.2.2)
  let : Nonempty (PlowDimRepresentedHyperplaneIndex K F k) :=
    plowDimRepresentedHyperplaneIndex_nonempty (K := K) (F := F) (k := k)
  calc
    Probability.avg (fun sample : PlowDimFixedCoreSection8LineSample K F k =>
      f (plowDimFixedCoreSection8LineProjection
        (K := K) (F := F) (k := k) sample))
        = Probability.avg (fun sample :
            (PlowDimFixedCoreSection8LineCore K k ×
                (PlowDimRepresentedHyperplaneIndex K F k × ManifoldAmbient F k)) ×
              PlowDimRepresentedHyperplaneIndex K F k =>
            g sample.1) := by
          exact uniformAvg_equiv e
            (fun sample :
              (PlowDimFixedCoreSection8LineCore K k ×
                  (PlowDimRepresentedHyperplaneIndex K F k × ManifoldAmbient F k)) ×
                PlowDimRepresentedHyperplaneIndex K F k =>
              g sample.1)
    _ = Probability.avg g := by
          exact uniformAvg_prod_fst_eq g
    _ = Probability.avg f := by
          exact uniformAvg_plowDimRepresentedHyperplaneLinePointProjection_eq
            (K := K) (F := F) (k := k) f

omit [DecidableEq F] [Fintype Fˣ] in
/--
The left Section 8 line-density sampler sees at least the base-point mass
whenever both sampled hyperplanes succeed and a global polynomial explains
their local decoders.
-/
theorem plowDimFixedCoreSection8LeftLineDensity_ge_inv_card_of_success_of_pairExplains
    (B : ManifoldAmbient F (k + 1) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (P : MvPolynomial (Fin (k + 1)) F)
    (sample : PlowDimFixedCoreSection8LineSample K F k)
    (hsuccess :
      twoHyperplaneSuccessEvent
        (plowDimFixedCoreSection8LinePointSuccess
          (K := K) (F := F) (k := k) B localPolynomial) sample)
    (hexplains :
      pairSampleExplains
        (Core := PlowDimFixedCoreSection8LineCore K k) (Point := ManifoldAmbient F k)
        (plowDimFixedCoreSection8PairExplains
          (K := K) (F := F) (k := k) localPolynomial) P sample) :
    1 / (Fintype.card F : ℝ) ≤
      plowDimFixedCoreSection8LeftLineDensity
        (K := K) (F := F) (k := k) B P sample := by
  let E : ManifoldAmbient F (k + 1) → Prop :=
    fun x => B x = MvPolynomial.eval x P
  have hbase :
      E ((plowDimRepresentedHyperplaneOfIndex
          (K := K) (F := F) (k := k) sample.2.1).point sample.1.2) := by
    exact hsuccess.1.trans (hexplains.1 sample.1.2)
  simpa [plowDimFixedCoreSection8LeftLineDensity, E] using
    subfieldLineEventDensity_ge_inv_card_of_base
      (K := K) (F := F) E
      sample.1.1
      ((plowDimRepresentedHyperplaneOfIndex
        (K := K) (F := F) (k := k) sample.2.1).point sample.1.2)
      hbase

omit [Fintype Fˣ] in
/--
The variance of the left Section 8 line density around the global agreement is at most
`1 / |K|`.

After projecting the sample to a uniform ambient subfield line, this is the finite variance
estimate of Corollary 5.6, together with the bound that the global agreement density is at
most one.
-/
theorem plowDimFixedCoreSection8LeftLineDensity_variance_le_inv_card
    (B : ManifoldAmbient F (k + 1) → F)
    (P : MvPolynomial (Fin (k + 1)) F) :
    Probability.avg (fun sample : PlowDimFixedCoreSection8LineSample K F k =>
      (plowDimFixedCoreSection8LeftLineDensity
          (K := K) (F := F) (k := k) B P sample -
        lowDegreeAgreementProb B P) ^ (2 : ℕ)) ≤
      1 / (Fintype.card K : ℝ) := by
  classical
  let E : ManifoldAmbient F (k + 1) → Prop :=
    fun x => B x = MvPolynomial.eval x P
  have havg :
      Probability.avg (fun sample : PlowDimFixedCoreSection8LineSample K F k =>
        (plowDimFixedCoreSection8LeftLineDensity
            (K := K) (F := F) (k := k) B P sample -
          lowDegreeAgreementProb B P) ^ (2 : ℕ)) =
        Probability.avg (fun sample :
            ManifoldDirection K (k + 1) × ManifoldAmbient F (k + 1) =>
          (subfieldLineEventDensity (K := K) (F := F) E sample -
            eventProb E) ^ (2 : ℕ)) := by
    simpa [plowDimFixedCoreSection8LeftLineDensity,
      plowDimFixedCoreSection8LineProjection, E, lowDegreeAgreementProb] using
      uniformAvg_plowDimFixedCoreSection8LineProjection_eq
        (K := K) (F := F) (k := k)
        (fun sample : ManifoldDirection K (k + 1) × ManifoldAmbient F (k + 1) =>
          (subfieldLineEventDensity (K := K) (F := F) E sample -
            eventProb E) ^ (2 : ℕ))
  rw [havg]
  have hvariance :=
    subfieldLineEventDensity_variance_le_eventProb_div_card
      (K := K) (F := F) (m := k + 1) E
  have hprob : eventProb E ≤ 1 := eventProb_le_one E
  exact hvariance.trans
    (div_le_div_of_nonneg_right hprob (Nat.cast_nonneg _))

omit [DecidableEq F] [Fintype Fˣ] in
/--
For `k ≥ 2`, the probability of the one-hyperplane success event
`plowDimFixedCoreSection8PointSuccess` equals the average restricted point agreement of the
local decoder family.
-/
theorem eventProb_plowDimFixedCoreSection8PointSuccess_eq_localAgreementAvg
    (hk : 2 ≤ k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F) :
    eventProb (oneHyperplaneSuccessEvent
      (Core := Unit)
      (Hyper := PlowDimRepresentedHyperplaneIndex K F k)
      (Point := ManifoldAmbient F k)
      (plowDimFixedCoreSection8PointSuccess
        (K := K) (F := F) (k := k) B localPolynomial)) =
      mrLemma9Section8LocalAgreementAvg
        (F := F) (k := k) (d := d0)
        (plowDimFixedCoreHyperplaneRestrictionData
          (K := K) (F := F) (d0 := d0) hk B A c)
        localPolynomial := by
  classical
  rw [eventProb_prod_eq_avg_left]
  apply congrArg Probability.avg
  funext i
  simp [oneHyperplaneSuccessEvent, plowDimFixedCoreSection8PointSuccess,
    plowDimFixedCoreHyperplaneRestrictionData,
    PlowDimFixedCoreHyperplaneRestrictionSamplerEquivalence.toHyperplaneRestrictions,
    plowDimFixedCoreHyperplaneRestrictionSamplerEquivalence,
    plowDimFixedCoreHyperplaneRestrictedSurface,
    plowDimFixedCoreHyperplaneRestrictedPointAgreement]
  exact eventProb_prod_snd_eq (A := Unit) (B := ManifoldAmbient F k)
    (fun x : ManifoldAmbient F k =>
      B ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i).point x) =
        MvPolynomial.eval x (localPolynomial i))

omit [DecidableEq F] [Fintype Fˣ] in
/--
The Section 8 line-sampler success event carries an independent line direction,
but success itself ignores that direction.  Therefore its one-hyperplane mass
is still exactly the average restricted point agreement.
-/
theorem eventProb_plowDimFixedCoreSection8LinePointSuccess_eq_localAgreementAvg
    (hk : 2 ≤ k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F) :
    eventProb (oneHyperplaneSuccessEvent
      (Core := PlowDimFixedCoreSection8LineCore K k)
      (Hyper := PlowDimRepresentedHyperplaneIndex K F k)
      (Point := ManifoldAmbient F k)
      (plowDimFixedCoreSection8LinePointSuccess
        (K := K) (F := F) (k := k) B localPolynomial)) =
      mrLemma9Section8LocalAgreementAvg
        (F := F) (k := k) (d := d0)
        (plowDimFixedCoreHyperplaneRestrictionData
          (K := K) (F := F) (d0 := d0) hk B A c)
        localPolynomial := by
  classical
  rw [eventProb_prod_eq_avg_left]
  apply congrArg Probability.avg
  funext i
  simp [oneHyperplaneSuccessEvent, plowDimFixedCoreSection8LinePointSuccess,
    plowDimFixedCoreHyperplaneRestrictionData,
    PlowDimFixedCoreHyperplaneRestrictionSamplerEquivalence.toHyperplaneRestrictions,
    plowDimFixedCoreHyperplaneRestrictionSamplerEquivalence,
    plowDimFixedCoreHyperplaneRestrictedSurface,
    plowDimFixedCoreHyperplaneRestrictedPointAgreement]
  exact eventProb_prod_snd_eq
    (A := PlowDimFixedCoreSection8LineCore K k)
    (B := ManifoldAmbient F k)
    (fun x : ManifoldAmbient F k =>
      B ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i).point x) =
        MvPolynomial.eval x (localPolynomial i))

/--
The hyperplane restriction geometry `PlowDimFixedCoreHyperplaneRestrictionGeometry` of the
fixed-core surface, given flat geometry for each of the pulled-back lower-dimensional
plane-oracle surfaces.

The sampler equivalence and the comparison of consistency with the average restricted
consistency are proved in this file. The flat geometry of the restrictions is the induction
hypothesis, which the paper's argument in Sections 8–10 applies to the pulled-back surface in
each represented hyperplane chart; here it is a hypothesis.
-/
def plowDimFixedCoreHyperplaneRestrictionGeometry_of_restrictedPlaneOracleFlatGeometry
    (hk : 2 ≤ k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F)
    (hflat :
      ∀ i : PlowDimRepresentedHyperplaneIndex K F k,
        FlatGeometry K F d0 k
          (plowDimFixedCoreHyperplaneRestrictedPlaneOracleSurface
            (K := K) (F := F) (d0 := d0)
            (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i)
            B A c)) :
    PlowDimFixedCoreHyperplaneRestrictionGeometry
      (K := K) (F := F) (d0 := d0) hk B A c where
  toPlowDimFixedCoreHyperplaneRestrictionSamplerEquivalence :=
    plowDimFixedCoreHyperplaneRestrictionSamplerEquivalence
      (K := K) (F := F) (d0 := d0) hk B A c
  restricted_flatGeometry := by
    intro i
    exact
      plowDimFixedCoreHyperplaneRestricted_flatGeometry_of_planePointOracleSurface
        (K := K) (F := F) (d0 := d0)
        (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i)
        B A c (hflat i)

end

end
end PCP.MRLowDegree
