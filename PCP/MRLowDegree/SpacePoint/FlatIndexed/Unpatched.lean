import PCP.MRLowDegree.SpacePoint.FlatIndexed.BaseConcrete

/-!
# Two-flat stability of the unpatched fixed-core plane oracle

This file proves the two-flat stability statement used in the proof of Lemma 9.1 of
Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*, in the form
needed for Lemma 10.1 of that paper.

The plane oracle here is the *unpatched* oracle
`deterministicPlanePointOracleOfSpacePointAtCore`, which never reads the point function `B`;
triples whose recovered chart is dependent are charged to the error at the level of the
distribution, not patched into the oracle's polynomial.  The patched oracle
`deterministicPlanePointOracleOfSpacePointAtCorePatched` returns `MvPolynomial.C (B sample.1)`
whenever the recovered subspace-vs-point ("SpacePoint") chart `(z, y₁, y₂)` is `F`-linearly
dependent.  On the base-`0` two-flat `coordIdentity` this happens on every nondegenerate sample,
so stability of the patched oracle would force the restriction of `B` to the flat to have
degree at most `d0`, which fails for general `B`.

For every two-flat `t`, the file builds the dimension-two base witness for the unpatched oracle:
the oracle's polynomial on the recovered subspace, pulled back to the coordinate plane.

The main geometric step is `spacePointTwoFlatChart_recoveredSubspace_eq`: for every sample on
`t` whose direction pair is not bad, the recovered subspace equals the subspace of the
canonical chart of `t`.  This holds whether or not that chart is linearly independent: when the
base point is degenerate (e.g. `coordIdentity`, base `0`) both subspaces reduce to the
direction plane of `t`, which is the same for all nondegenerate samples.  Hence the unpatched
oracle answers a single bivariate polynomial on every such sample, whatever `B` is.  The main
result is `fixedCoreUnpatchedCoordIdentityStable`.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The identity coordinate flat is a left identity for relative flats.  This is the statement of
`SubfieldAffineFlat.coordIdentity_relative` (in `PCP.MRLowDegree.Section9.FlatIndexedTransport`,
which this file does not import). -/
theorem SubfieldAffineFlat.coordIdentity_relative_mono
    {k : ℕ} (t : SubfieldAffineFlat K F k m) :
    (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := m)).relative t = t := by
  have hpoint :
      ∀ a : Fin m → F,
        (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := m)).point a = a := by
    intro a
    ext j
    change (0 : Fin m → F) j +
        subfieldCoordinateCombination (K := K) (F := F)
          (fun i : Fin m => Pi.single i (1 : K)) a j = a j
    simp only [Pi.zero_apply, zero_add, subfieldCoordinateCombination]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne (Ne.symm hb)]
  rw [SubfieldAffineFlat.mk.injEq]
  refine ⟨?_, ?_⟩
  · change (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := m)).point t.base = t.base
    exact hpoint t.base
  · funext i j
    change
      (∑ x : Fin m, t.direction i x *
        ((SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := m)).direction x j)) =
        t.direction i j
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp [SubfieldAffineFlat.coordIdentity]
    · intro b _ hb
      simp [SubfieldAffineFlat.coordIdentity, Pi.single_eq_of_ne (Ne.symm hb)]

/--
The canonical SpacePoint chart `(z, y₁, y₂)` of a represented two-flat `t` for a
fixed nonzero core `c`.  The directions are the two flat directions; the base
point `z` is solved so that the fixed-core coordinate plane reparametrizes `t`.
-/
def spacePointTwoFlatChart
    (s : SubfieldAffineFlat K F 2 m) (c : PlanePointFixedCore F) :
    ManifoldAmbient F m × ManifoldDirection K m × ManifoldDirection K m :=
  ((c.1 : F)⁻¹ •
      (s.base - c.2.1 • embeddedDirection (F := F) (s.direction 0) -
        c.2.2 • embeddedDirection (F := F) (s.direction 1)),
    s.direction 0, s.direction 1)

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The two chart directions of `t` embed to an `F`-independent pair. -/
theorem spacePointTwoFlatChart_directionPair_independent
    (s : SubfieldAffineFlat K F 2 m) (c : PlanePointFixedCore F) :
    LinearIndependent F
      (fun i : Fin 2 =>
        if i = 0 then embeddedDirection (F := F) (spacePointTwoFlatChart (K := K) (F := F) s c).2.1
        else embeddedDirection (F := F) (spacePointTwoFlatChart (K := K) (F := F) s c).2.2) := by
  classical
  have hbase := s.independent
  rw [Fintype.linearIndependent_iff] at hbase ⊢
  intro coeff hsum i
  have hsum' :
      ∑ j : Fin 2, coeff j •
          embeddedSubfieldVector (K := K) (F := F) (s.direction j) = 0 := by
    rw [Fin.sum_univ_two] at hsum ⊢
    change coeff 0 • embeddedDirection (F := F) (s.direction 0) +
        coeff 1 • embeddedDirection (F := F) (s.direction 1) = 0
    exact hsum
  exact hbase coeff hsum' i

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The canonical chart of `t` reparametrizes `t` through the fixed-core coordinate plane. -/
theorem spacePointTwoFlatChart_hflat
    (s : SubfieldAffineFlat K F 2 m) (c : PlanePointFixedCore F) :
    ∀ u : Fin 2 → F,
      s.point u =
        spacePointLinearCombination (K := K) (F := F)
          (spacePointTwoFlatChart (K := K) (F := F) s c).1
          (spacePointTwoFlatChart (K := K) (F := F) s c).2.1
          (spacePointTwoFlatChart (K := K) (F := F) s c).2.2
          (spacePointCoordinatePlaneParam (F := F)
            (planePointCoreParam (F := F) c)
            (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) u) := by
  intro u
  have hparam0 :
      spacePointCoordinatePlaneParam (F := F)
        (planePointCoreParam (F := F) c)
        (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) u 0 = (c.1 : F) := by
    simp [spacePointCoordinatePlaneParam, planePointCoreParam,
      spacePointPlaneDirOne, spacePointPlaneDirTwo]
  have hparam1 :
      spacePointCoordinatePlaneParam (F := F)
        (planePointCoreParam (F := F) c)
        (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) u 1 = c.2.1 + u 0 := by
    simp [spacePointCoordinatePlaneParam, planePointCoreParam,
      spacePointPlaneDirOne, spacePointPlaneDirTwo]
  have hparam2 :
      spacePointCoordinatePlaneParam (F := F)
        (planePointCoreParam (F := F) c)
        (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) u 2 = c.2.2 + u 1 := by
    simp [spacePointCoordinatePlaneParam, planePointCoreParam,
      spacePointPlaneDirOne, spacePointPlaneDirTwo]
  ext j
  simp only [spacePointTwoFlatChart, spacePointLinearCombination,
    SubfieldAffineFlat.point, SubfieldAffineFlat.directionVector,
    subfieldCoordinateCombination, embeddedDirection,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    hparam0, hparam1, hparam2]
  rw [Fin.sum_univ_two]
  field_simp [c.1.ne_zero]
  ring

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
For a sample whose direction pair is not bad, the lifted directions span the same `F`-plane as
the canonical chart directions of `t`.  Unlike `fixedCoreSpacePointTwoFlat_liftedDirectionSpan_eq`,
this needs only the independence of the chart's direction pair (which holds for every two-flat),
not `spacePointIndependent`.
-/
theorem spacePointTwoFlatChart_liftedDirectionSpan_eq
    (s : SubfieldAffineFlat K F 2 m) (c : PlanePointFixedCore F)
    (sample : PlowDimPlanePointSample K F 2)
    (hgood : ¬ manifoldDirectionPairBad (K := K) (F := F) (m := 2) sample) :
    Submodule.span F (Set.range
        (fun i : Fin 2 => if i = 0 then
          embeddedDirection (F := F) (s.liftDirection sample.2.1)
        else embeddedDirection (F := F) (s.liftDirection sample.2.2))) =
      Submodule.span F (Set.range
        (fun i : Fin 2 => if i = 0 then
          embeddedDirection (F := F) (spacePointTwoFlatChart (K := K) (F := F) s c).2.1
        else embeddedDirection (F := F) (spacePointTwoFlatChart (K := K) (F := F) s c).2.2)) := by
  classical
  set z := (spacePointTwoFlatChart (K := K) (F := F) s c).1 with hz
  set y₁ := (spacePointTwoFlatChart (K := K) (F := F) s c).2.1 with hy₁
  set y₂ := (spacePointTwoFlatChart (K := K) (F := F) s c).2.2 with hy₂
  have hflat := spacePointTwoFlatChart_hflat (K := K) (F := F) s c
  let liftDirs : Fin 2 → ManifoldAmbient F m := fun i => if i = 0 then
    embeddedDirection (F := F) (s.liftDirection sample.2.1)
  else embeddedDirection (F := F) (s.liftDirection sample.2.2)
  let stableDirs : Fin 2 → ManifoldAmbient F m := fun i => if i = 0 then
    embeddedDirection (F := F) y₁
  else embeddedDirection (F := F) y₂
  have hgood_lift :
      ¬ manifoldDirectionPairBad (K := K) (F := F) (m := m)
        (s.liftPlanePointSample sample) := by
    intro hbad
    exact hgood ((SubfieldAffineFlat.manifoldDirectionPairBad_liftPlanePointSample_iff
      (K := K) (F := F) s sample).1 hbad)
  have hLiftK : LinearIndependent K
      (fun i : Fin 2 => if i = 0 then
        (s.liftPlanePointSample sample).2.1
      else (s.liftPlanePointSample sample).2.2) :=
    linearIndependent_pair_of_not_manifoldDirectionPairBad
      (K := K) (F := F) (m := m) (s.liftPlanePointSample sample) hgood_lift
  have hLiftF : LinearIndependent F liftDirs := by
    have h := linearIndependent_embeddedSubfieldVector_of_linearIndependent
      (K := K) (F := F)
      (y := fun i : Fin 2 => if i = 0 then
        (s.liftPlanePointSample sample).2.1
      else (s.liftPlanePointSample sample).2.2) hLiftK
    convert h using 1
    funext i j
    by_cases hi : i = 0 <;>
      simp [liftDirs, hi, embeddedDirection, embeddedSubfieldVector]
  have hStableF : LinearIndependent F stableDirs := by
    have h := spacePointTwoFlatChart_directionPair_independent
      (K := K) (F := F) s c
    simpa [stableDirs] using h
  have hle : Submodule.span F (Set.range liftDirs) ≤
      Submodule.span F (Set.range stableDirs) := by
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    fin_cases i
    · have hy₁_mem : embeddedDirection (F := F) y₁ ∈
          Submodule.span F (Set.range stableDirs) :=
        Submodule.subset_span ⟨0, by simp [stableDirs]⟩
      have hy₂_mem : embeddedDirection (F := F) y₂ ∈
          Submodule.span F (Set.range stableDirs) :=
        Submodule.subset_span ⟨1, by simp [stableDirs]⟩
      change embeddedDirection (F := F) (s.liftDirection sample.2.1) ∈
        Submodule.span F (Set.range stableDirs)
      rw [fixedCoreSpacePointTwoFlat_liftDirection_eq
        (K := K) (F := F) s c z y₁ y₂ hflat sample.2.1]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ hy₁_mem)
        (Submodule.smul_mem _ _ hy₂_mem)
    · have hy₁_mem : embeddedDirection (F := F) y₁ ∈
          Submodule.span F (Set.range stableDirs) :=
        Submodule.subset_span ⟨0, by simp [stableDirs]⟩
      have hy₂_mem : embeddedDirection (F := F) y₂ ∈
          Submodule.span F (Set.range stableDirs) :=
        Submodule.subset_span ⟨1, by simp [stableDirs]⟩
      change embeddedDirection (F := F) (s.liftDirection sample.2.2) ∈
        Submodule.span F (Set.range stableDirs)
      rw [fixedCoreSpacePointTwoFlat_liftDirection_eq
        (K := K) (F := F) s c z y₁ y₂ hflat sample.2.2]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ hy₁_mem)
        (Submodule.smul_mem _ _ hy₂_mem)
  have hfin : Module.finrank F (Submodule.span F (Set.range liftDirs)) =
      Module.finrank F (Submodule.span F (Set.range stableDirs)) := by
    rw [finrank_span_eq_card hLiftF, finrank_span_eq_card hStableF]
  have heq := Submodule.eq_of_le_of_finrank_eq hle hfin
  simpa [liftDirs, stableDirs] using heq

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
For every sample on the two-flat `s` whose direction pair is not bad, the recovered subspace
equals the subspace of the canonical chart of `s`.  No nondegeneracy hypothesis on the chart is
needed: when the base point is degenerate, both subspaces reduce to the direction plane of `s`.
-/
theorem spacePointTwoFlatChart_recoveredSubspace_eq
    (s : SubfieldAffineFlat K F 2 m) (c : PlanePointFixedCore F)
    (sample : PlowDimPlanePointSample K F 2)
    (hgood : ¬ manifoldDirectionPairBad (K := K) (F := F) (m := 2) sample) :
    spacePointSubspaceOfView (K := K) (F := F) (m := m)
        (plowDimSection6FixedCoreRecoveredView
          (K := K) (F := F) (m := m) c (s.liftPlanePointSample sample)) =
      spacePointSubspaceOfView (K := K) (F := F) (m := m)
        (spacePointTwoFlatChart (K := K) (F := F) s c) := by
  classical
  set z := (spacePointTwoFlatChart (K := K) (F := F) s c).1 with hz
  set y₁ := (spacePointTwoFlatChart (K := K) (F := F) s c).2.1 with hy₁
  set y₂ := (spacePointTwoFlatChart (K := K) (F := F) s c).2.2 with hy₂
  have hflat := spacePointTwoFlatChart_hflat (K := K) (F := F) s c
  let lifted := s.liftPlanePointSample sample
  let recView :=
    plowDimSection6FixedCoreRecoveredView (K := K) (F := F) (m := m) c lifted
  let stableView : ManifoldLDTView K F m := (z, y₁, y₂)
  let liftDirs : Fin 2 → ManifoldAmbient F m := fun i => if i = 0 then
    embeddedDirection (F := F) lifted.2.1
  else embeddedDirection (F := F) lifted.2.2
  let stableDirs : Fin 2 → ManifoldAmbient F m := fun i => if i = 0 then
    embeddedDirection (F := F) y₁
  else embeddedDirection (F := F) y₂
  have hdirSpan : Submodule.span F (Set.range liftDirs) =
      Submodule.span F (Set.range stableDirs) := by
    have h := spacePointTwoFlatChart_liftedDirectionSpan_eq
      (K := K) (F := F) (m := m) s c sample hgood
    simpa [liftDirs, stableDirs, lifted] using h
  have hLiftSpan_le_rec : Submodule.span F (Set.range liftDirs) ≤
      spacePointSpanOfView (K := K) (F := F) (m := m) recView := by
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    fin_cases i
    · change embeddedDirection (F := F) lifted.2.1 ∈
        spacePointSpanOfVectors (K := K) (F := F) recView.1 recView.2.1 recView.2.2
      unfold spacePointSpanOfVectors
      exact Submodule.subset_span (by simp [recView, plowDimSection6FixedCoreRecoveredView])
    · change embeddedDirection (F := F) lifted.2.2 ∈
        spacePointSpanOfVectors (K := K) (F := F) recView.1 recView.2.1 recView.2.2
      unfold spacePointSpanOfVectors
      exact Submodule.subset_span (by simp [recView, plowDimSection6FixedCoreRecoveredView])
  have hStableSpan_le_stable : Submodule.span F (Set.range stableDirs) ≤
      spacePointSpanOfView (K := K) (F := F) (m := m) stableView := by
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    fin_cases i
    · change embeddedDirection (F := F) y₁ ∈
        spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂
      unfold spacePointSpanOfVectors
      exact Submodule.subset_span (by simp)
    · change embeddedDirection (F := F) y₂ ∈
        spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂
      unfold spacePointSpanOfVectors
      exact Submodule.subset_span (by simp)
  have hLiftSpan_le_stable : Submodule.span F (Set.range liftDirs) ≤
      spacePointSpanOfView (K := K) (F := F) (m := m) stableView := by
    rw [hdirSpan]
    exact hStableSpan_le_stable
  have hy₁_rec : embeddedDirection (F := F) y₁ ∈
      spacePointSpanOfView (K := K) (F := F) (m := m) recView := by
    apply hLiftSpan_le_rec
    rw [hdirSpan]
    exact Submodule.subset_span ⟨0, by simp [stableDirs]⟩
  have hy₂_rec : embeddedDirection (F := F) y₂ ∈
      spacePointSpanOfView (K := K) (F := F) (m := m) recView := by
    apply hLiftSpan_le_rec
    rw [hdirSpan]
    exact Submodule.subset_span ⟨1, by simp [stableDirs]⟩
  have hlift₁_stable : embeddedDirection (F := F) lifted.2.1 ∈
      spacePointSpanOfView (K := K) (F := F) (m := m) stableView := by
    apply hLiftSpan_le_stable
    exact Submodule.subset_span ⟨0, by simp [liftDirs]⟩
  have hlift₂_stable : embeddedDirection (F := F) lifted.2.2 ∈
      spacePointSpanOfView (K := K) (F := F) (m := m) stableView := by
    apply hLiftSpan_le_stable
    exact Submodule.subset_span ⟨1, by simp [liftDirs]⟩
  have hx_stable :
      lifted.1 ∈ spacePointSpanOfView (K := K) (F := F) (m := m) stableView := by
    change s.point sample.1 ∈ spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂
    rw [hflat sample.1]
    exact spacePointLinearCombination_mem_span (K := K) (F := F) z y₁ y₂ _
  have hrecBase_stable :
      recView.1 ∈ spacePointSpanOfView (K := K) (F := F) (m := m) stableView := by
    change planePointBasePointFromQuery (K := K) (F := F)
        lifted.1 c lifted.2.1 lifted.2.2 ∈
      spacePointSpanOfView (K := K) (F := F) (m := m) stableView
    unfold planePointBasePointFromQuery
    exact Submodule.smul_mem _ _
      (Submodule.sub_mem _
        (Submodule.sub_mem _ hx_stable (Submodule.smul_mem _ _ hlift₁_stable))
        (Submodule.smul_mem _ _ hlift₂_stable))
  have hrec_le_stable :
      spacePointSpanOfView (K := K) (F := F) (m := m) recView ≤
        spacePointSpanOfView (K := K) (F := F) (m := m) stableView := by
    change spacePointSpanOfVectors (K := K) (F := F) recView.1 recView.2.1 recView.2.2 ≤
      spacePointSpanOfView (K := K) (F := F) (m := m) stableView
    unfold spacePointSpanOfVectors
    rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hrecBase_stable
    · exact hlift₁_stable
    · exact hlift₂_stable
  have hx_rec : lifted.1 ∈ spacePointSpanOfView (K := K) (F := F) (m := m) recView := by
    rw [← spacePointLinearCombination_planePointBasePointFromQuery
      (K := K) (F := F) (m := m) lifted.1 c lifted.2.1 lifted.2.2]
    exact spacePointLinearCombination_mem_span (K := K) (F := F)
      recView.1 recView.2.1 recView.2.2 (planePointCoreParam (F := F) c)
  have hc0z_eq : (c.1 : F) • z =
      lifted.1 - ((c.2.1 + sample.1 0) • embeddedDirection (F := F) y₁ +
        (c.2.2 + sample.1 1) • embeddedDirection (F := F) y₂) := by
    change (c.1 : F) • z =
      s.point sample.1 - ((c.2.1 + sample.1 0) • embeddedDirection (F := F) y₁ +
        (c.2.2 + sample.1 1) • embeddedDirection (F := F) y₂)
    have hparam0 :
        spacePointCoordinatePlaneParam (F := F)
          (planePointCoreParam (F := F) c)
          (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) sample.1 0 = (c.1 : F) := by
      simp [spacePointCoordinatePlaneParam, planePointCoreParam,
        spacePointPlaneDirOne, spacePointPlaneDirTwo]
    have hparam1 :
        spacePointCoordinatePlaneParam (F := F)
          (planePointCoreParam (F := F) c)
          (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) sample.1 1 = c.2.1 + sample.1 0 := by
      simp [spacePointCoordinatePlaneParam, planePointCoreParam,
        spacePointPlaneDirOne, spacePointPlaneDirTwo]
    have hparam2 :
        spacePointCoordinatePlaneParam (F := F)
          (planePointCoreParam (F := F) c)
          (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) sample.1 2 = c.2.2 + sample.1 1 := by
      simp [spacePointCoordinatePlaneParam, planePointCoreParam,
        spacePointPlaneDirOne, spacePointPlaneDirTwo]
    rw [hflat sample.1]
    ext j
    simp only [spacePointLinearCombination, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hz, hy₁, hy₂, hparam0, hparam1, hparam2]
    ring
  have hc0z_rec :
      (c.1 : F) • z ∈ spacePointSpanOfView (K := K) (F := F) (m := m) recView := by
    rw [hc0z_eq]
    exact Submodule.sub_mem _ hx_rec
      (Submodule.add_mem _
        (Submodule.smul_mem _ _ hy₁_rec)
        (Submodule.smul_mem _ _ hy₂_rec))
  have hz_rec : z ∈ spacePointSpanOfView (K := K) (F := F) (m := m) recView := by
    have hscaled := Submodule.smul_mem
      (spacePointSpanOfView (K := K) (F := F) (m := m) recView)
      ((c.1 : F)⁻¹) hc0z_rec
    simpa [smul_smul, c.1.ne_zero] using hscaled
  have hstable_le_rec :
      spacePointSpanOfView (K := K) (F := F) (m := m) stableView ≤
        spacePointSpanOfView (K := K) (F := F) (m := m) recView := by
    change spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂ ≤
      spacePointSpanOfView (K := K) (F := F) (m := m) recView
    unfold spacePointSpanOfVectors
    rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hz_rec
    · exact hy₁_rec
    · exact hy₂_rec
  have hspan : spacePointSpanOfView (K := K) (F := F) (m := m) recView =
      spacePointSpanOfView (K := K) (F := F) (m := m) stableView :=
    le_antisymm hrec_le_stable hstable_le_rec
  have hsub : spacePointSubspaceOfView (K := K) (F := F) (m := m) recView =
      spacePointSubspaceOfView (K := K) (F := F) (m := m) stableView :=
    spacePointSubspaceOfView_eq_of_span_eq (K := K) (F := F) (m := m) hspan
  simpa [recView, stableView, lifted, hz, hy₁, hy₂] using hsub

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
For every sample on the two-flat `s` whose direction pair is not bad, the unpatched fixed-core
plane oracle, pulled back to `s`, agrees at every point `u` with the restriction of the
canonical chart witness.  This is the unpatched analogue of
`PlowDimFixedCorePatchedTwoFlatBaseModel.local_eval`, and follows from
`spacePointTwoFlatChart_recoveredSubspace_eq`.
-/
theorem deterministicPlanePointOracleOfSpacePointAtCore_local_eval
    (s : SubfieldAffineFlat K F 2 m)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (sample : PlowDimPlanePointSample K F 2)
    (hgood : ¬ manifoldDirectionPairBad (K := K) (F := F) (m := 2) sample)
    (u : Fin 2 → F) :
    MvPolynomial.eval u
        (deterministicPlanePointOracleOfSpacePointAtCore
          (K := K) (F := F) (m := m) (d0 := d0) A c
          (s.liftPlanePointSample sample)) =
      MvPolynomial.eval u
        (plowDimPlanePointGlobalRestriction
          (K := K) (F := F) (m := 2)
          (fixedCoreSpacePointTwoFlatWitness
            (K := K) (F := F) (m := m) (d0 := d0) A c
            (spacePointTwoFlatChart (K := K) (F := F) s c).1
            (spacePointTwoFlatChart (K := K) (F := F) s c).2.1
            (spacePointTwoFlatChart (K := K) (F := F) s c).2.2)
          sample) := by
  classical
  set z := (spacePointTwoFlatChart (K := K) (F := F) s c).1 with hz
  set y₁ := (spacePointTwoFlatChart (K := K) (F := F) s c).2.1 with hy₁
  set y₂ := (spacePointTwoFlatChart (K := K) (F := F) s c).2.2 with hy₂
  have hflat := spacePointTwoFlatChart_hflat (K := K) (F := F) s c
  rw [← hz, ← hy₁, ← hy₂] at hflat
  let lifted := s.liftPlanePointSample sample
  have hsub :
      spacePointSubspaceOfView (K := K) (F := F) (m := m)
          (plowDimSection6FixedCoreRecoveredView
            (K := K) (F := F) (m := m) c lifted) =
        spacePointSubspaceOfView (K := K) (F := F) (m := m) (z, y₁, y₂) := by
    have h := spacePointTwoFlatChart_recoveredSubspace_eq
      (K := K) (F := F) (m := m) s c sample hgood
    simpa [lifted, hz, hy₁, hy₂] using h
  -- The shared query point of both charts, `s.point (query sample u)`.
  have hcore_query :
      spacePointLinearCombination (K := K) (F := F)
          (plowDimSection6FixedCoreRecoveredBase
            (K := K) (F := F) (m := m) c lifted)
          lifted.2.1 lifted.2.2
          (spacePointCoordinatePlaneParam (F := F)
            (planePointCoreParam (F := F) c)
            (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) u) =
        s.point (plowDimPlanePointQuery
          (K := K) (F := F) (m := 2) sample u) := by
    calc
      spacePointLinearCombination (K := K) (F := F)
          (plowDimSection6FixedCoreRecoveredBase
            (K := K) (F := F) (m := m) c lifted)
          lifted.2.1 lifted.2.2
          (spacePointCoordinatePlaneParam (F := F)
            (planePointCoreParam (F := F) c)
            (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) u) =
        plowDimSection6FixedCorePlanePoint
          (K := K) (F := F) (m := m) c
          (plowDimSection6FixedCoreRecoveredBase
            (K := K) (F := F) (m := m) c lifted)
          lifted.2.1 lifted.2.2
          (plowDimSection6FixedCoreShiftCoord (F := F) c u) := by
          rw [plowDimSection6FixedCorePlanePoint_shift_eq_corePlanePoint]
      _ = plowDimPlanePointQuery (K := K) (F := F) (m := m) lifted u := by
          rw [plowDimSection6FixedCorePlanePoint_shift_eq_samplePlanePoint]
          rfl
      _ = s.point (plowDimPlanePointQuery
            (K := K) (F := F) (m := 2) sample u) := by
          rw [← SubfieldAffineFlat.point_plowDimPlanePointQuery_liftPlanePointSample]
  have hpoint :
      spacePointLinearCombination (K := K) (F := F) z y₁ y₂
          (spacePointCoordinatePlaneParam (F := F)
            (planePointCoreParam (F := F) c)
            (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F)
            (plowDimPlanePointQuery
              (K := K) (F := F) (m := 2) sample u)) =
        s.point (plowDimPlanePointQuery
          (K := K) (F := F) (m := 2) sample u) :=
    (hflat (plowDimPlanePointQuery (K := K) (F := F) (m := 2) sample u)).symm
  have hleft :
      MvPolynomial.eval u
          (deterministicPlanePointOracleOfSpacePointAtCore
            (K := K) (F := F) (m := m) (d0 := d0) A c lifted) =
        A.value
          (spacePointSubspaceOfView (K := K) (F := F) (m := m)
            (plowDimSection6FixedCoreRecoveredView
              (K := K) (F := F) (m := m) c lifted))
          ⟨spacePointLinearCombination (K := K) (F := F)
              (plowDimSection6FixedCoreRecoveredBase
                (K := K) (F := F) (m := m) c lifted)
              lifted.2.1 lifted.2.2
              (spacePointCoordinatePlaneParam (F := F)
                (planePointCoreParam (F := F) c)
                (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) u),
            spacePointLinearCombination_mem_span (K := K) (F := F)
              (plowDimSection6FixedCoreRecoveredBase
                (K := K) (F := F) (m := m) c lifted)
              lifted.2.1 lifted.2.2
              (spacePointCoordinatePlaneParam (F := F)
                (planePointCoreParam (F := F) c)
                (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) u)⟩ :=
    deterministicPlanePointOracleOfSpacePointAtCore_eval
      (K := K) (F := F) (m := m) (d0 := d0) A c lifted u
  have hright :
      MvPolynomial.eval u
          (plowDimPlanePointGlobalRestriction
            (K := K) (F := F) (m := 2)
            (fixedCoreSpacePointTwoFlatWitness
              (K := K) (F := F) (m := m) (d0 := d0) A c z y₁ y₂) sample) =
        A.value (spacePointSubspaceOfView (K := K) (F := F) (m := m) (z, y₁, y₂))
          ⟨spacePointLinearCombination (K := K) (F := F) z y₁ y₂
              (spacePointCoordinatePlaneParam (F := F)
                (planePointCoreParam (F := F) c)
                (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F)
                (plowDimPlanePointQuery
                  (K := K) (F := F) (m := 2) sample u)),
            spacePointLinearCombination_mem_span (K := K) (F := F) z y₁ y₂
              (spacePointCoordinatePlaneParam (F := F)
                (planePointCoreParam (F := F) c)
                (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F)
                (plowDimPlanePointQuery
                  (K := K) (F := F) (m := 2) sample u))⟩ := by
    rw [eval_plowDimPlanePointGlobalRestriction_at]
    rw [fixedCoreSpacePointTwoFlatWitness]
    rw [DeterministicSpacePointOracle.eval_coordinatePlanePullback]
  rw [hleft, hright]
  have hxRecovered :
      s.point (plowDimPlanePointQuery
          (K := K) (F := F) (m := 2) sample u) ∈
        (spacePointSubspaceOfView (K := K) (F := F) (m := m)
          (plowDimSection6FixedCoreRecoveredView
            (K := K) (F := F) (m := m) c lifted)).1 := by
    rw [← hcore_query]
    exact spacePointLinearCombination_mem_span (K := K) (F := F)
      (plowDimSection6FixedCoreRecoveredBase
        (K := K) (F := F) (m := m) c lifted)
      lifted.2.1 lifted.2.2
      (spacePointCoordinatePlaneParam (F := F)
        (planePointCoreParam (F := F) c)
        (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) u)
  have hxStable :
      s.point (plowDimPlanePointQuery
          (K := K) (F := F) (m := 2) sample u) ∈
        (spacePointSubspaceOfView (K := K) (F := F) (m := m) (z, y₁, y₂)).1 := by
    rw [← hpoint]
    exact spacePointLinearCombination_mem_span (K := K) (F := F) z y₁ y₂
      (spacePointCoordinatePlaneParam (F := F)
        (planePointCoreParam (F := F) c)
        (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F)
        (plowDimPlanePointQuery
          (K := K) (F := F) (m := 2) sample u))
  have hvalue :=
    DeterministicSpacePointOracle.value_eq_of_subspace_eq
      (K := K) (F := F) (m := m) (d0 := d0) A
      (S := spacePointSubspaceOfView (K := K) (F := F) (m := m)
        (plowDimSection6FixedCoreRecoveredView
          (K := K) (F := F) (m := m) c lifted))
      (T := spacePointSubspaceOfView (K := K) (F := F) (m := m) (z, y₁, y₂))
      hsub hxRecovered hxStable
  simpa [hcore_query, hpoint] using hvalue

omit [Fintype K] [Fintype Fˣ] in
/--
The dimension-two base witness of the unpatched fixed-core plane oracle on any two-flat `s`,
assuming `d0 < |F|`.  No condition on the point function `B` is needed, since the unpatched
oracle does not depend on it.
-/
def deterministicPlanePointOracleOfSpacePointAtCore_flatIndexedBaseWitness
    (s : SubfieldAffineFlat K F 2 m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (hfield : ((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1) :
    PlowDimPlaneOracleFlatIndexedBaseWitness (K := K) (F := F) s B
      (deterministicPlanePointOracleOfSpacePointAtCore
        (K := K) (F := F) (m := m) (d0 := d0) A c) where
  witness :=
    fixedCoreSpacePointTwoFlatWitness
      (K := K) (F := F) (m := m) (d0 := d0) A c
      (spacePointTwoFlatChart (K := K) (F := F) s c).1
      (spacePointTwoFlatChart (K := K) (F := F) s c).2.1
      (spacePointTwoFlatChart (K := K) (F := F) s c).2.2
  degree_le :=
    fixedCoreSpacePointTwoFlatWitness_totalDegree_le
      (K := K) (F := F) (m := m) (d0 := d0) A c _ _ _
  local_eq := by
    intro sample hgood
    change
      deterministicPlanePointOracleOfSpacePointAtCore
          (K := K) (F := F) (m := m) (d0 := d0) A c
          (s.liftPlanePointSample sample) =
        plowDimPlanePointGlobalRestriction
          (K := K) (F := F) (m := 2) _ sample
    have hleftdeg :
        (deterministicPlanePointOracleOfSpacePointAtCore
          (K := K) (F := F) (m := m) (d0 := d0) A c
          (s.liftPlanePointSample sample)).totalDegree ≤ d0 :=
      (deterministicPlanePointOracleOfSpacePointAtCore
        (K := K) (F := F) (m := m) (d0 := d0) A c).degree_le
        (s.liftPlanePointSample sample)
    have hrightdeg :
        (plowDimPlanePointGlobalRestriction
          (K := K) (F := F) (m := 2)
          (fixedCoreSpacePointTwoFlatWitness
            (K := K) (F := F) (m := m) (d0 := d0) A c
            (spacePointTwoFlatChart (K := K) (F := F) s c).1
            (spacePointTwoFlatChart (K := K) (F := F) s c).2.1
            (spacePointTwoFlatChart (K := K) (F := F) s c).2.2) sample).totalDegree ≤ d0 :=
      (plowDimPlanePointGlobalRestriction_totalDegree_le
        (K := K) (F := F) (m := 2) _ sample).trans
        (fixedCoreSpacePointTwoFlatWitness_totalDegree_le
          (K := K) (F := F) (m := m) (d0 := d0) A c _ _ _)
    exact
      bivariatePolynomial_eq_of_forall_eval_eq_of_totalDegree_le
        (F := F) (D := d0) hfield hleftdeg hrightdeg
        (deterministicPlanePointOracleOfSpacePointAtCore_local_eval
          (K := K) (F := F) (m := m) (d0 := d0) s A c sample hgood)

omit [Fintype K] [Fintype Fˣ] in
/--
Two-flat stability of the unpatched fixed-core oracle on the coordinate identity flat, as used
in the proof of MR Lemma 10.1: if `d0 < |F|`, every two-flat below
`SubfieldAffineFlat.coordIdentity` has a dimension-two base witness for
`deterministicPlanePointOracleOfSpacePointAtCore A c`, whatever the point function `B`.

This includes the base-`0` flats on which the patched oracle would return `C (B ·)`; the witness
comes from `spacePointTwoFlatChart_recoveredSubspace_eq`.  The hypothesis `hfield` is the
`field_size` condition of `PlowDimFixedCorePatchedTwoFlatBaseModel`; it follows from
`1048576 * m * d0 ≤ |F|` when `m ≥ 1`.
-/
theorem fixedCoreUnpatchedCoordIdentityStable
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (hfield : ((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1) :
    PlowDimPlaneOracleStableOnTwoFlatRestrictions
      (K := K) (F := F) (d0 := d0)
      (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := m)) B
      (deterministicPlanePointOracleOfSpacePointAtCore
        (K := K) (F := F) (m := m) (d0 := d0) A c) := by
  intro t
  refine ⟨?_⟩
  refine PlowDimPlaneOracleFlatIndexedBaseWitness.transport
    (K := K) (F := F) (d0 := d0)
    (SubfieldAffineFlat.coordIdentity_relative_mono (K := K) (F := F) t).symm ?_
  exact
    deterministicPlanePointOracleOfSpacePointAtCore_flatIndexedBaseWitness
      (K := K) (F := F) (m := m) (d0 := d0) t B A c hfield

end

end
end PCP.MRLowDegree
