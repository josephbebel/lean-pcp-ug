import PCP.MRLowDegree.Section8.FixedCore
import PCP.MRLowDegree.Section7.ListDecoding.DegreeEndpoint
import PCP.MRLowDegree.Section7.Propagation.QuotientTargetExtractor

/-!
# Large-clique candidates for represented hyperplanes

This module specializes the degree-retaining large-clique component
theorem to the represented-hyperplane vertex set of the fixed-core
Section 8 data (Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*).
The concrete geometry (the decomposition of represented
hyperplanes into large-clique direction/slice coordinates, the pairwise cut
models, and the polynomial transport back to ambient `Fin (k+1)` variables) is
taken as hypotheses; the finite graph/list part of the argument is proved here.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph
open PCP.MRLowDegree.Section8.FixedCore.FlatIndexed Probability

noncomputable section

namespace ComponentLargeClique

variable {K F Ambient Direction Slice Rest : Type*}
variable [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F]
variable {k d0 polyDeg : ℕ}

/-- Pull an ordered graph relation on represented hyperplanes across a finite decomposition. -/
def representedHyperplaneProductGraph
    (vertexEquiv :
      PlowDimRepresentedHyperplaneIndex K F k ≃ Direction × Slice)
    (E :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → Prop)
    (u v : Direction × Slice) : Prop :=
  E (vertexEquiv.symm u) (vertexEquiv.symm v)

theorem graphAdj_representedHyperplaneProductGraph_iff
    (vertexEquiv :
      PlowDimRepresentedHyperplaneIndex K F k ≃ Direction × Slice)
    (E :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → Prop)
    (u v : Direction × Slice) :
    graphAdj (representedHyperplaneProductGraph (K := K) (F := F) (k := k) vertexEquiv E) u v ↔
      graphAdj E (vertexEquiv.symm u) (vertexEquiv.symm v) := by
  rfl

theorem graphReach_representedHyperplaneProductGraph_to_original
    (vertexEquiv :
      PlowDimRepresentedHyperplaneIndex K F k ≃ Direction × Slice)
    (E :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → Prop)
    {u v : Direction × Slice}
    (hreach :
      graphReach
        (representedHyperplaneProductGraph (K := K) (F := F) (k := k) vertexEquiv E) u v) :
    graphReach E (vertexEquiv.symm u) (vertexEquiv.symm v) := by
  induction hreach with
  | refl =>
      exact graphReach_refl E (vertexEquiv.symm u)
  | tail hpath hadj ih =>
      exact graphReach_tail ih
        ((graphAdj_representedHyperplaneProductGraph_iff
          (K := K) (F := F) (k := k) vertexEquiv E _ _).1 hadj)

theorem graphReach_representedHyperplaneProductGraph_of_original
    (vertexEquiv :
      PlowDimRepresentedHyperplaneIndex K F k ≃ Direction × Slice)
    (E :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → Prop)
    {u v : PlowDimRepresentedHyperplaneIndex K F k}
    (hreach : graphReach E u v) :
    graphReach
      (representedHyperplaneProductGraph (K := K) (F := F) (k := k) vertexEquiv E)
      (vertexEquiv u) (vertexEquiv v) := by
  induction hreach with
  | refl =>
      exact graphReach_refl
        (representedHyperplaneProductGraph (K := K) (F := F) (k := k) vertexEquiv E)
        (vertexEquiv u)
  | tail hpath hadj ih =>
      exact graphReach_tail ih
        ((graphAdj_representedHyperplaneProductGraph_iff
          (K := K) (F := F) (k := k) vertexEquiv E _ _).2 (by
            simpa using hadj))

theorem graphComponentPart_representedHyperplaneProductGraph
    [Fintype Direction] [Fintype Slice]
    [DecidableEq Direction] [DecidableEq Slice]
    (vertexEquiv :
      PlowDimRepresentedHyperplaneIndex K F k ≃ Direction × Slice)
    (E :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → Prop)
    (h : PlowDimRepresentedHyperplaneIndex K F k) :
    graphComponentPart
        (representedHyperplaneProductGraph (K := K) (F := F) (k := k) vertexEquiv E)
        (vertexEquiv h) =
      (graphComponentPart E h).image vertexEquiv.toEmbedding := by
  classical
  apply Finset.ext
  intro y
  change
    y ∈ graphComponentFinset
        (representedHyperplaneProductGraph (K := K) (F := F) (k := k) vertexEquiv E)
        (vertexEquiv h) ↔
      y ∈ (graphComponentFinset E h).image vertexEquiv.toEmbedding
  rw [mem_graphComponentFinset_iff]
  constructor
  · intro hy
    refine Finset.mem_image.mpr ⟨vertexEquiv.symm y, ?_, ?_⟩
    · rw [mem_graphComponentFinset_iff]
      simpa using
        graphReach_representedHyperplaneProductGraph_to_original
          (K := K) (F := F) (k := k) vertexEquiv E hy
    · simp
  · intro hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, hxy⟩
    subst hxy
    rw [mem_graphComponentFinset_iff] at hx
    simpa using
      graphReach_representedHyperplaneProductGraph_of_original
        (K := K) (F := F) (k := k) vertexEquiv E hx

theorem finset_image_vertexEquiv_eq_iff
    [DecidableEq (PlowDimRepresentedHyperplaneIndex K F k)]
    [DecidableEq Direction] [DecidableEq Slice]
    {vertexEquiv :
      PlowDimRepresentedHyperplaneIndex K F k ≃ Direction × Slice}
    {s t : Finset (PlowDimRepresentedHyperplaneIndex K F k)}
    (h :
      s.image vertexEquiv.toEmbedding =
        t.image vertexEquiv.toEmbedding) :
    s = t := by
  classical
  apply Finset.ext
  intro x
  constructor
  · intro hx
    have hx_image : vertexEquiv x ∈ s.image vertexEquiv.toEmbedding :=
      Finset.mem_image.mpr ⟨x, hx, rfl⟩
    rw [h] at hx_image
    rcases Finset.mem_image.mp hx_image with ⟨y, hy, hyx⟩
    have hxy : y = x := vertexEquiv.injective hyx
    rwa [hxy] at hy
  · intro hx
    have hx_image : vertexEquiv x ∈ t.image vertexEquiv.toEmbedding :=
      Finset.mem_image.mpr ⟨x, hx, rfl⟩
    rw [← h] at hx_image
    rcases Finset.mem_image.mp hx_image with ⟨y, hy, hyx⟩
    have hxy : y = x := vertexEquiv.injective hyx
    rwa [hxy] at hy

theorem graphComponentPart_representedHyperplaneProductGraph_eq_image_iff
    [Fintype Direction] [Fintype Slice]
    [DecidableEq Direction] [DecidableEq Slice]
    [DecidableEq (PlowDimRepresentedHyperplaneIndex K F k)]
    (vertexEquiv :
      PlowDimRepresentedHyperplaneIndex K F k ≃ Direction × Slice)
    (E :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → Prop)
    (h : PlowDimRepresentedHyperplaneIndex K F k)
    (i : Finset (PlowDimRepresentedHyperplaneIndex K F k)) :
    graphComponentPart
        (representedHyperplaneProductGraph (K := K) (F := F) (k := k) vertexEquiv E)
        (vertexEquiv h) =
      i.image vertexEquiv.toEmbedding ↔
        graphComponentPart E h = i := by
  constructor
  · intro hcomp
    apply finset_image_vertexEquiv_eq_iff (K := K) (F := F) (k := k)
      (vertexEquiv := vertexEquiv)
    rw [← hcomp]
    exact (graphComponentPart_representedHyperplaneProductGraph
      (K := K) (F := F) (k := k) vertexEquiv E h).symm
  · intro hcomp
    rw [graphComponentPart_representedHyperplaneProductGraph
      (K := K) (F := F) (k := k) vertexEquiv E h, hcomp]

theorem partMass_representedHyperplaneProductGraph_image
    [Fintype Direction] [Fintype Slice]
    [DecidableEq Direction] [DecidableEq Slice]
    [DecidableEq (PlowDimRepresentedHyperplaneIndex K F k)]
    (vertexEquiv :
      PlowDimRepresentedHyperplaneIndex K F k ≃ Direction × Slice)
    (E :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → Prop)
    (i : Finset (PlowDimRepresentedHyperplaneIndex K F k)) :
    partMass
        (graphComponentPart
          (representedHyperplaneProductGraph (K := K) (F := F) (k := k) vertexEquiv E))
        (i.image vertexEquiv.toEmbedding) =
      partMass (graphComponentPart E) i := by
  classical
  unfold partMass
  exact
    (eventProb_equiv vertexEquiv
      (fun h : PlowDimRepresentedHyperplaneIndex K F k =>
        graphComponentPart E h = i)
      (fun v : Direction × Slice =>
        graphComponentPart
            (representedHyperplaneProductGraph (K := K) (F := F) (k := k) vertexEquiv E) v =
          i.image vertexEquiv.toEmbedding)
      (by
        intro h
        exact
          (graphComponentPart_representedHyperplaneProductGraph_eq_image_iff
            (K := K) (F := F) (k := k) vertexEquiv E h i).symm)).symm

theorem mem_largePartFinset_representedHyperplaneProductGraph_image
    [Fintype Direction] [Fintype Slice]
    [DecidableEq Direction] [DecidableEq Slice]
    [DecidableEq (PlowDimRepresentedHyperplaneIndex K F k)]
    (vertexEquiv :
      PlowDimRepresentedHyperplaneIndex K F k ≃ Direction × Slice)
    (E :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → Prop)
    {θ : ℝ} {i : Finset (PlowDimRepresentedHyperplaneIndex K F k)}
    (hi : i ∈ largePartFinset (graphComponentPart E) θ) :
    i.image vertexEquiv.toEmbedding ∈
      largePartFinset
        (graphComponentPart
          (representedHyperplaneProductGraph (K := K) (F := F) (k := k) vertexEquiv E))
        θ := by
  classical
  rw [largePartFinset] at hi ⊢
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [partMass_representedHyperplaneProductGraph_image
    (K := K) (F := F) (k := k) vertexEquiv E]
  exact hi.2

/--
One large represented-hyperplane component has a degree-bounded ambient
candidate, after decomposing represented hyperplanes into the large-clique
direction/slice coordinates.
-/
theorem exists_representedHyperplane_largeCliqueCandidate_of_largePart_with_degree
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    [DecidableEq (PlowDimRepresentedHyperplaneIndex K F k)]
    [AddCommGroup Ambient] [Module F Ambient] [FiniteDimensional F Ambient]
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    [DecidableEq Rest]
    (vertexEquiv :
      PlowDimRepresentedHyperplaneIndex K F k ≃ Direction × Slice)
    (dir : Direction → Submodule F Ambient)
    {Efinal :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → Prop}
    {i : Finset (PlowDimRepresentedHyperplaneIndex K F k)}
    {δPair : ℝ}
    (hi : i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4))
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F)
    (toAmbient :
      MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F →
        MvPolynomial (Fin (k + 1)) F)
    (degree_toAmbient :
      ∀ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F,
        Q.totalDegree ≤ 2 * polyDeg →
          CandidateDegreeBound
            (F := F) k d0 (toAmbient Q))
    (explains_toPairExplains :
      ∀ (Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F)
        (h : PlowDimRepresentedHyperplaneIndex K F k),
        largeCliquePolynomialExplains (Rest := Rest) targetPoly Q (vertexEquiv h) →
          plowDimFixedCoreSection8PairExplains
            (K := K) (F := F) (k := k) localPolynomial (toAmbient Q) h)
    (Consistent :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → Prop)
    (hsymmConsistent :
      ∀ u v : PlowDimRepresentedHyperplaneIndex K F k,
        Consistent u v → Consistent v u)
    (hlargeCliqueThreshold :
      ((2 * polyDeg : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card Direction : ℝ) < δPair / 4)
    (hdata :
      (∀ u v : Direction × Slice,
        u ∈ i.image vertexEquiv.toEmbedding →
          v ∈ i.image vertexEquiv.toEmbedding →
            u ≠ v → Consistent (vertexEquiv.symm u) (vertexEquiv.symm v)) →
        Nonempty (SelectedRichTransverseFamilies.CoordinateAgreementSource
          (K := F) (V := Ambient) (Rest := Rest) dir
          (i.image vertexEquiv.toEmbedding) polyDeg targetPoly))
    (R :
      ComponentGraphPartitionResult
        (offDiagonalRelation Consistent) Efinal α) :
    ∃ P : MvPolynomial (Fin (k + 1)) F,
      CandidateDegreeBound
        (F := F) k d0 P ∧
        ∀ h : PlowDimRepresentedHyperplaneIndex K F k,
          graphComponentPart Efinal h = i →
            plowDimFixedCoreSection8PairExplains
              (K := K) (F := F) (k := k) localPolynomial P h := by
  classical
  let EfinalProd :
      Direction × Slice → Direction × Slice → Prop :=
    representedHyperplaneProductGraph (K := K) (F := F) (k := k) vertexEquiv Efinal
  let ConsistentProd : Direction × Slice → Direction × Slice → Prop :=
    representedHyperplaneProductGraph (K := K) (F := F) (k := k) vertexEquiv Consistent
  have hiProd :
      i.image vertexEquiv.toEmbedding ∈
        largePartFinset (graphComponentPart EfinalProd) (δPair / 4) := by
    simpa [EfinalProd] using
      mem_largePartFinset_representedHyperplaneProductGraph_image
        (K := K) (F := F) (k := k) vertexEquiv Efinal hi
  have hsymmProd :
      ∀ u v : Direction × Slice, ConsistentProd u v → ConsistentProd v u := by
    intro u v huv
    exact hsymmConsistent (vertexEquiv.symm u) (vertexEquiv.symm v) huv
  have hcliqueProd :
      ∀ u v : Direction × Slice,
        graphComponentPart EfinalProd u = i.image vertexEquiv.toEmbedding →
          graphComponentPart EfinalProd v = i.image vertexEquiv.toEmbedding →
            v ≠ u → graphAdj (offDiagonalRelation ConsistentProd) u v := by
    intro u v hu hv hne
    have hreachProd : graphReach EfinalProd u v := by
      exact (graphComponentPart_eq_iff_reachable
        (E := EfinalProd) (u := u) (v := v)).1 (hu.trans hv.symm)
    have hreachOrig :
        graphReach Efinal (vertexEquiv.symm u) (vertexEquiv.symm v) :=
      graphReach_representedHyperplaneProductGraph_to_original
        (K := K) (F := F) (k := k) vertexEquiv Efinal hreachProd
    have hsameOrig :
        graphComponentPart Efinal (vertexEquiv.symm u) =
          graphComponentPart Efinal (vertexEquiv.symm v) :=
      (graphComponentPart_eq_iff_reachable
        (E := Efinal) (u := vertexEquiv.symm u) (v := vertexEquiv.symm v)).2 hreachOrig
    have hneOrig : vertexEquiv.symm v ≠ vertexEquiv.symm u := by
      intro hsame
      apply hne
      simpa using congrArg vertexEquiv hsame
    have hadjOrig :
        graphAdj (offDiagonalRelation Consistent) (vertexEquiv.symm u) (vertexEquiv.symm v) :=
      R.clique (vertexEquiv.symm u) (vertexEquiv.symm v) hsameOrig hneOrig
    rcases hadjOrig with huv | hvu
    · exact Or.inl ⟨hne.symm, by
        simpa [ConsistentProd, representedHyperplaneProductGraph] using huv.2⟩
    · exact Or.inr ⟨hne, by
        simpa [ConsistentProd, representedHyperplaneProductGraph] using hvu.2⟩
  rcases
      exists_largeCliquePolynomialCandidate_for_component_from_offDiagonalClique_with_degree
        (K := F) (V := Ambient) (Direction := Direction) (Slice := Slice)
        (Rest := Rest) dir
        (Efinal := EfinalProd) (i := i.image vertexEquiv.toEmbedding)
        (d := polyDeg) (δ := δPair)
        hlargeCliqueThreshold hiProd targetPoly ConsistentProd hsymmProd
        (fun hraw =>
          hdata (fun u v hu hv hne => by
            simpa [ConsistentProd, representedHyperplaneProductGraph] using
              hraw u v hu hv hne))
        hcliqueProd with
    ⟨Q, hQdeg, hQexplains⟩
  refine ⟨toAmbient Q, degree_toAmbient Q hQdeg, ?_⟩
  intro h hh
  exact explains_toPairExplains Q h
    (hQexplains (vertexEquiv h) (by
      rw [graphComponentPart_representedHyperplaneProductGraph_eq_image_iff
        (K := K) (F := F) (k := k) vertexEquiv Efinal h i]
      exact hh))

/--
Every large final represented-hyperplane component receives a
degree-bounded ambient candidate explaining all of its hyperplanes. This is the form of the
`hlarge` hypothesis of the fixed-core Section 8 constructions.
-/
theorem representedHyperplane_largeCliqueCandidateProvider_with_degree
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    [DecidableEq (PlowDimRepresentedHyperplaneIndex K F k)]
    [AddCommGroup Ambient] [Module F Ambient] [FiniteDimensional F Ambient]
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    [DecidableEq Rest]
    (vertexEquiv :
      PlowDimRepresentedHyperplaneIndex K F k ≃ Direction × Slice)
    (dir : Direction → Submodule F Ambient)
    {Efinal :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → Prop}
    {δPair : ℝ}
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F)
    (toAmbient :
      MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F →
        MvPolynomial (Fin (k + 1)) F)
    (degree_toAmbient :
      ∀ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F,
        Q.totalDegree ≤ 2 * polyDeg →
          CandidateDegreeBound
            (F := F) k d0 (toAmbient Q))
    (explains_toPairExplains :
      ∀ (Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F)
        (h : PlowDimRepresentedHyperplaneIndex K F k),
        largeCliquePolynomialExplains (Rest := Rest) targetPoly Q (vertexEquiv h) →
          plowDimFixedCoreSection8PairExplains
            (K := K) (F := F) (k := k) localPolynomial (toAmbient Q) h)
    (Consistent :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → Prop)
    (hsymmConsistent :
      ∀ u v : PlowDimRepresentedHyperplaneIndex K F k,
        Consistent u v → Consistent v u)
    (hlargeCliqueThreshold :
      ((2 * polyDeg : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card Direction : ℝ) < δPair / 4)
    (hdata :
      ∀ i : Finset (PlowDimRepresentedHyperplaneIndex K F k),
        i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
          (∀ u v : Direction × Slice,
            u ∈ i.image vertexEquiv.toEmbedding →
              v ∈ i.image vertexEquiv.toEmbedding →
                u ≠ v → Consistent (vertexEquiv.symm u) (vertexEquiv.symm v)) →
            Nonempty (SelectedRichTransverseFamilies.CoordinateAgreementSource
              (K := F) (V := Ambient) (Rest := Rest) dir
              (i.image vertexEquiv.toEmbedding) polyDeg targetPoly))
    (R :
      ComponentGraphPartitionResult
        (offDiagonalRelation Consistent) Efinal α) :
    ∀ i : Finset (PlowDimRepresentedHyperplaneIndex K F k),
      i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
        ∃ P : MvPolynomial (Fin (k + 1)) F,
          CandidateDegreeBound
            (F := F) k d0 P ∧
            ∀ h : PlowDimRepresentedHyperplaneIndex K F k,
              graphComponentPart Efinal h = i →
                plowDimFixedCoreSection8PairExplains
                  (K := K) (F := F) (k := k) localPolynomial P h := by
  intro i hi
  exact
    exists_representedHyperplane_largeCliqueCandidate_of_largePart_with_degree
      (K := K) (F := F) (Ambient := Ambient) (Direction := Direction)
      (Slice := Slice) (Rest := Rest) (k := k) (d0 := d0) (polyDeg := polyDeg)
      vertexEquiv dir hi localPolynomial targetPoly
      toAmbient degree_toAmbient explains_toPairExplains Consistent hsymmConsistent
      hlargeCliqueThreshold (hdata i hi) R

/--
Per-large-part candidate theorem through the chosen-chart form of Lemma 7.3, as in the paper.

The same product-graph argument as
`exists_representedHyperplane_largeCliqueCandidate_of_largePart_with_degree`, but
the per-part candidate is produced through the chosen-chart quotient-target
models (`CliqueLemma73QuotientModel`) instead of `CoordinateAgreementSource`, whose
`target_cuts` field asks for full-coordinate agreement with a selected family, more
than the paper's construction provides. The directions `dir D` must have codimension one
(`hdir_codim`) and `dir` must be injective (`hdir_inj`).
-/
theorem exists_representedHyperplane_largeCliqueCandidate_of_largePart_with_degree_lemma73
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    [DecidableEq (PlowDimRepresentedHyperplaneIndex K F k)]
    [AddCommGroup Ambient] [Module F Ambient] [FiniteDimensional F Ambient]
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    [DecidableEq Rest]
    (vertexEquiv :
      PlowDimRepresentedHyperplaneIndex K F k ≃ Direction × Slice)
    (dir : Direction → Submodule F Ambient)
    (hdir_codim : ∀ D : Direction, Module.finrank F (Ambient ⧸ dir D) = 1)
    (hdir_inj : Function.Injective dir)
    {Efinal :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → Prop}
    {i : Finset (PlowDimRepresentedHyperplaneIndex K F k)}
    {δPair : ℝ}
    (hi : i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4))
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (rep : Direction → Slice → Ambient)
    (targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F)
    (toAmbient :
      MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F →
        MvPolynomial (Fin (k + 1)) F)
    (degree_toAmbient :
      ∀ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F,
        Q.totalDegree ≤ 2 * polyDeg →
          CandidateDegreeBound
            (F := F) k d0 (toAmbient Q))
    (explains_toPairExplains :
      ∀ (Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F)
        (h : PlowDimRepresentedHyperplaneIndex K F k),
        largeCliquePolynomialExplains (Rest := Rest) targetPoly Q (vertexEquiv h) →
          plowDimFixedCoreSection8PairExplains
            (K := K) (F := F) (k := k) localPolynomial (toAmbient Q) h)
    (Consistent :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → Prop)
    (hsymmConsistent :
      ∀ u v : PlowDimRepresentedHyperplaneIndex K F k,
        Consistent u v → Consistent v u)
    (hlargeCliqueThreshold :
      ((2 * polyDeg : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card Direction : ℝ) < δPair / 4)
    (models :
      ∀ F' : SelectedRichTransverseFamilies
        (K := F) (V := Ambient) dir (i.image vertexEquiv.toEmbedding) (2 * polyDeg),
        SelectedRichTransverseFamilies.CliqueLemma73QuotientModel
          (K := F) (V := Ambient) (Rest := Rest) F' rep targetPoly
          (representedHyperplaneProductGraph (K := K) (F := F) (k := k)
            vertexEquiv Consistent))
    (R :
      ComponentGraphPartitionResult
        (offDiagonalRelation Consistent) Efinal α) :
    ∃ P : MvPolynomial (Fin (k + 1)) F,
      CandidateDegreeBound
        (F := F) k d0 P ∧
        ∀ h : PlowDimRepresentedHyperplaneIndex K F k,
          graphComponentPart Efinal h = i →
            plowDimFixedCoreSection8PairExplains
              (K := K) (F := F) (k := k) localPolynomial P h := by
  classical
  let EfinalProd :
      Direction × Slice → Direction × Slice → Prop :=
    representedHyperplaneProductGraph (K := K) (F := F) (k := k) vertexEquiv Efinal
  let ConsistentProd : Direction × Slice → Direction × Slice → Prop :=
    representedHyperplaneProductGraph (K := K) (F := F) (k := k) vertexEquiv Consistent
  have hiProd :
      i.image vertexEquiv.toEmbedding ∈
        largePartFinset (graphComponentPart EfinalProd) (δPair / 4) := by
    simpa [EfinalProd] using
      mem_largePartFinset_representedHyperplaneProductGraph_image
        (K := K) (F := F) (k := k) vertexEquiv Efinal hi
  have hsymmProd :
      ∀ u v : Direction × Slice, ConsistentProd u v → ConsistentProd v u := by
    intro u v huv
    exact hsymmConsistent (vertexEquiv.symm u) (vertexEquiv.symm v) huv
  have hcliqueProd :
      ∀ u v : Direction × Slice,
        graphComponentPart EfinalProd u = i.image vertexEquiv.toEmbedding →
          graphComponentPart EfinalProd v = i.image vertexEquiv.toEmbedding →
            v ≠ u → graphAdj (offDiagonalRelation ConsistentProd) u v := by
    intro u v hu hv hne
    have hreachProd : graphReach EfinalProd u v := by
      exact (graphComponentPart_eq_iff_reachable
        (E := EfinalProd) (u := u) (v := v)).1 (hu.trans hv.symm)
    have hreachOrig :
        graphReach Efinal (vertexEquiv.symm u) (vertexEquiv.symm v) :=
      graphReach_representedHyperplaneProductGraph_to_original
        (K := K) (F := F) (k := k) vertexEquiv Efinal hreachProd
    have hsameOrig :
        graphComponentPart Efinal (vertexEquiv.symm u) =
          graphComponentPart Efinal (vertexEquiv.symm v) :=
      (graphComponentPart_eq_iff_reachable
        (E := Efinal) (u := vertexEquiv.symm u) (v := vertexEquiv.symm v)).2 hreachOrig
    have hneOrig : vertexEquiv.symm v ≠ vertexEquiv.symm u := by
      intro hsame
      apply hne
      simpa using congrArg vertexEquiv hsame
    have hadjOrig :
        graphAdj (offDiagonalRelation Consistent) (vertexEquiv.symm u) (vertexEquiv.symm v) :=
      R.clique (vertexEquiv.symm u) (vertexEquiv.symm v) hsameOrig hneOrig
    rcases hadjOrig with huv | hvu
    · exact Or.inl ⟨hne.symm, by
        simpa [ConsistentProd, representedHyperplaneProductGraph] using huv.2⟩
    · exact Or.inr ⟨hne, by
        simpa [ConsistentProd, representedHyperplaneProductGraph] using hvu.2⟩
  rcases
      exists_largeCliquePolynomialCandidate_for_component_from_lemma73QuotientModels_with_degree
        (K := F) (V := Ambient) (Direction := Direction) (Slice := Slice)
        (Rest := Rest) dir hdir_codim hdir_inj
        (Efinal := EfinalProd) (i := i.image vertexEquiv.toEmbedding)
        (d := polyDeg) (δ := δPair)
        hlargeCliqueThreshold hiProd rep targetPoly ConsistentProd hsymmProd
        models hcliqueProd with
    ⟨Q, hQdeg, hQexplains⟩
  refine ⟨toAmbient Q, degree_toAmbient Q hQdeg, ?_⟩
  intro h hh
  exact explains_toPairExplains Q h
    (hQexplains (vertexEquiv h) (by
      rw [graphComponentPart_representedHyperplaneProductGraph_eq_image_iff
        (K := K) (F := F) (k := k) vertexEquiv Efinal h i]
      exact hh))

/--
Chosen-chart form of `representedHyperplane_largeCliqueCandidateProvider_with_degree`: every
large final component receives a degree-bounded explaining ambient candidate, produced through
the Lemma 7.3 chosen-chart quotient-target models rather than
`CoordinateAgreementSource`.
-/
theorem representedHyperplane_largeCliqueCandidateProvider_with_degree_lemma73
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    [DecidableEq (PlowDimRepresentedHyperplaneIndex K F k)]
    [AddCommGroup Ambient] [Module F Ambient] [FiniteDimensional F Ambient]
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    [DecidableEq Rest]
    (vertexEquiv :
      PlowDimRepresentedHyperplaneIndex K F k ≃ Direction × Slice)
    (dir : Direction → Submodule F Ambient)
    (hdir_codim : ∀ D : Direction, Module.finrank F (Ambient ⧸ dir D) = 1)
    (hdir_inj : Function.Injective dir)
    {Efinal :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → Prop}
    {δPair : ℝ}
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (rep : Direction → Slice → Ambient)
    (targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F)
    (toAmbient :
      MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F →
        MvPolynomial (Fin (k + 1)) F)
    (degree_toAmbient :
      ∀ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F,
        Q.totalDegree ≤ 2 * polyDeg →
          CandidateDegreeBound
            (F := F) k d0 (toAmbient Q))
    (explains_toPairExplains :
      ∀ (Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F)
        (h : PlowDimRepresentedHyperplaneIndex K F k),
        largeCliquePolynomialExplains (Rest := Rest) targetPoly Q (vertexEquiv h) →
          plowDimFixedCoreSection8PairExplains
            (K := K) (F := F) (k := k) localPolynomial (toAmbient Q) h)
    (Consistent :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → Prop)
    (hsymmConsistent :
      ∀ u v : PlowDimRepresentedHyperplaneIndex K F k,
        Consistent u v → Consistent v u)
    (hlargeCliqueThreshold :
      ((2 * polyDeg : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card Direction : ℝ) < δPair / 4)
    (models :
      ∀ i : Finset (PlowDimRepresentedHyperplaneIndex K F k),
        i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
          ∀ F' : SelectedRichTransverseFamilies
            (K := F) (V := Ambient) dir (i.image vertexEquiv.toEmbedding) (2 * polyDeg),
            SelectedRichTransverseFamilies.CliqueLemma73QuotientModel
              (K := F) (V := Ambient) (Rest := Rest) F' rep targetPoly
              (representedHyperplaneProductGraph (K := K) (F := F) (k := k)
                vertexEquiv Consistent))
    (R :
      ComponentGraphPartitionResult
        (offDiagonalRelation Consistent) Efinal α) :
    ∀ i : Finset (PlowDimRepresentedHyperplaneIndex K F k),
      i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
        ∃ P : MvPolynomial (Fin (k + 1)) F,
          CandidateDegreeBound
            (F := F) k d0 P ∧
            ∀ h : PlowDimRepresentedHyperplaneIndex K F k,
              graphComponentPart Efinal h = i →
                plowDimFixedCoreSection8PairExplains
                  (K := K) (F := F) (k := k) localPolynomial P h := by
  intro i hi
  exact
    exists_representedHyperplane_largeCliqueCandidate_of_largePart_with_degree_lemma73
      (K := K) (F := F) (Ambient := Ambient) (Direction := Direction)
      (Slice := Slice) (Rest := Rest) (k := k) (d0 := d0) (polyDeg := polyDeg)
      vertexEquiv dir hdir_codim hdir_inj hi localPolynomial rep targetPoly
      toAmbient degree_toAmbient explains_toPairExplains Consistent hsymmConsistent
      hlargeCliqueThreshold (models i hi) R

end ComponentLargeClique

end

end
end PCP.MRLowDegree
