import PCP.RazSafra.LowDegreeTest

/-!
# Raz–Safra Lemma 4 at density `(2r+1)/|F|`: direction counting

The finite-geometry direction-counting part of the large-clique interpolation proof of RS97
(Raz–Safra) Lemma 4 in `d = 3`, following the proof in Prahladh Harsha's TIFR lecture notes
(Lecture 8). The normalized stack construction and the final degree reduction are in
`PCP.RazSafra.LowDegreeTest`
(`rs97_lemma4_largePlaneSetClique_interpolant_twoR_of_normalized_stacks`). This file shows
that a clique of density above `(2r+1)/|F|` has a pool of plane directions of density above
`2r/|F|`, as the Schwartz–Zippel step needs
(`RS97PlaneSet.cliqueDirections_prob_gt_twoR_of_density_twoR`), transports tables through
linear changes of coordinates, and concludes Lemma 4 at that density: every
pairwise-consistent clique of density above `(2r+1)/|F|` has a unique global degree-`≤ r`
encoding (`rs97_lemma4_largePlaneSetClique_of_density_twoR`).
-/

namespace PCP.RazSafra
section

open scoped BigOperators
open Probability (eventProb)

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Pull an ambient polynomial back along a linear map of `F³`. -/
noncomputable def rs97LinearPullbackPolynomial
    (L : (Fin 3 → F) →ₗ[F] (Fin 3 → F))
    (P : MvPolynomial (Fin 3) F) : MvPolynomial (Fin 3) F :=
  MvPolynomial.aeval
    (fun i : Fin 3 => affineLinearFormPoly (((LinearMap.proj i).comp L)) 0) P

omit [Fintype F] [DecidableEq F] in
/-- Evaluation of the ambient linear pullback. -/
theorem eval_rs97LinearPullbackPolynomial
    (L : (Fin 3 → F) →ₗ[F] (Fin 3 → F))
    (P : MvPolynomial (Fin 3) F) (x : Fin 3 → F) :
    MvPolynomial.eval x (rs97LinearPullbackPolynomial L P) =
      MvPolynomial.eval (L x) P := by
  unfold rs97LinearPullbackPolynomial
  rw [show MvPolynomial.eval x
      (MvPolynomial.aeval
        (fun i : Fin 3 => affineLinearFormPoly (((LinearMap.proj i).comp L)) 0) P) =
      MvPolynomial.eval
        (fun i : Fin 3 =>
          MvPolynomial.eval x (affineLinearFormPoly (((LinearMap.proj i).comp L)) 0)) P by
        rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left (MvPolynomial.eval x)]
        congr 1
        ext i
        simp]
  apply congrArg (fun point : Fin 3 → F => MvPolynomial.eval point P)
  funext i
  rw [affineLinearFormPoly_eval]
  simp

omit [Fintype F] [DecidableEq F] in
/-- Linear pullback does not increase total degree. -/
theorem rs97LinearPullbackPolynomial_totalDegree_le
    (L : (Fin 3 → F) →ₗ[F] (Fin 3 → F))
    (P : MvPolynomial (Fin 3) F) :
    (rs97LinearPullbackPolynomial L P).totalDegree ≤ P.totalDegree := by
  unfold rs97LinearPullbackPolynomial
  refine mvPolynomial_totalDegree_aeval_le_of_totalDegree_le_one P
    (fun i : Fin 3 => affineLinearFormPoly (((LinearMap.proj i).comp L)) 0) ?_
  intro i
  exact affineLinearFormPoly_totalDegree_le_one (((LinearMap.proj i).comp L)) 0

/-- Transport a geometric plane-set table through an ambient linear equivalence. -/
noncomputable def RS97PlaneSet.linearTransportTable
    (T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (φ : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F))
    (Q : RS97PlaneSet F 3) : MvPolynomial (Fin 2) F :=
  restrictToPlanePolynomial
    (rs97LinearPullbackPolynomial (φ.symm : (Fin 3 → F) →ₗ[F] (Fin 3 → F))
      ((rs97PlaneSetLocalExtension T r hTdeg
        ((RS97PlaneSet.mapLinearEquivEquiv (F := F) φ).symm Q) : RS97Encoding F 3 r) :
          MvPolynomial (Fin 3) F))
    (Q.chart : AffPlane F 3)

/-- The transported table remains degree-`≤ r`. -/
theorem RS97PlaneSet.linearTransportTable_degreeLE
    (T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (φ : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) :
    RS97PlaneSetTableDegreeLE
      (RS97PlaneSet.linearTransportTable T r hTdeg φ) r := by
  intro Q
  unfold RS97PlaneSet.linearTransportTable
  exact (restrictToPlanePolynomial_totalDegree_le
    (rs97LinearPullbackPolynomial (φ.symm : (Fin 3 → F) →ₗ[F] (Fin 3 → F))
      ((rs97PlaneSetLocalExtension T r hTdeg
        ((RS97PlaneSet.mapLinearEquivEquiv (F := F) φ).symm Q) : RS97Encoding F 3 r) :
          MvPolynomial (Fin 3) F))
    (Q.chart : AffPlane F 3)).trans
      ((rs97LinearPullbackPolynomial_totalDegree_le
        (φ.symm : (Fin 3 → F) →ₗ[F] (Fin 3 → F))
        ((rs97PlaneSetLocalExtension T r hTdeg
          ((RS97PlaneSet.mapLinearEquivEquiv (F := F) φ).symm Q) : RS97Encoding F 3 r) :
            MvPolynomial (Fin 3) F)).trans
          (rs97PlaneSetLocalExtension T r hTdeg
            ((RS97PlaneSet.mapLinearEquivEquiv (F := F) φ).symm Q)).property)

theorem RS97PlaneSet.planesAgreeOnInter_linearTransportTable_mapLinearEquiv
    (Y : Finset (RS97PlaneSet F 3))
    (T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (hclique : ∀ P ∈ Y, ∀ Q ∈ Y, rs97PlaneSetGraphEdge T P Q)
    (φ : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F))
    {P Q : RS97PlaneSet F 3} (hP : P ∈ Y) (hQ : Q ∈ Y) :
    planesAgreeOnInter
      (RS97PlaneSet.linearTransportTable T r hTdeg φ (RS97PlaneSet.mapLinearEquiv P φ))
      (RS97PlaneSet.linearTransportTable T r hTdeg φ (RS97PlaneSet.mapLinearEquiv Q φ))
      ((RS97PlaneSet.mapLinearEquiv P φ).chart : AffPlane F 3)
      ((RS97PlaneSet.mapLinearEquiv Q φ).chart : AffPlane F 3) := by
  classical
  intro x st su hst hsu
  let GP : MvPolynomial (Fin 3) F :=
    ((rs97PlaneSetLocalExtension T r hTdeg P : RS97Encoding F 3 r) :
      MvPolynomial (Fin 3) F)
  let GQ : MvPolynomial (Fin 3) F :=
    ((rs97PlaneSetLocalExtension T r hTdeg Q : RS97Encoding F 3 r) :
      MvPolynomial (Fin 3) F)
  have hGPrestrict :
      restrictsToPlane GP (P.chart : AffPlane F 3) (T P) := by
    simpa [GP, RS97PlaneSet.restrictsTo] using
      rs97PlaneSetLocalExtension_restrictsTo T r hTdeg P
  have hGQrestrict :
      restrictsToPlane GQ (Q.chart : AffPlane F 3) (T Q) := by
    simpa [GQ, RS97PlaneSet.restrictsTo] using
      rs97PlaneSetLocalExtension_restrictsTo T r hTdeg Q
  have hx_mapP : x ∈ (RS97PlaneSet.mapLinearEquiv P φ).1 := by
    rw [← RS97PlaneSet.chart_points (RS97PlaneSet.mapLinearEquiv P φ)]
    exact (AffPlane.mem_points
      ((RS97PlaneSet.mapLinearEquiv P φ).chart : AffPlane F 3) x).mpr
        ⟨st, hst⟩
  have hx_mapQ : x ∈ (RS97PlaneSet.mapLinearEquiv Q φ).1 := by
    rw [← RS97PlaneSet.chart_points (RS97PlaneSet.mapLinearEquiv Q φ)]
    exact (AffPlane.mem_points
      ((RS97PlaneSet.mapLinearEquiv Q φ).chart : AffPlane F 3) x).mpr
        ⟨su, hsu⟩
  have hxP : φ.symm x ∈ P.1 := by
    have hiff := RS97PlaneSet.mem_mapLinearEquiv_iff P φ (φ.symm x)
    rw [LinearEquiv.apply_symm_apply] at hiff
    exact hiff.mp hx_mapP
  have hxQ : φ.symm x ∈ Q.1 := by
    have hiff := RS97PlaneSet.mem_mapLinearEquiv_iff Q φ (φ.symm x)
    rw [LinearEquiv.apply_symm_apply] at hiff
    exact hiff.mp hx_mapQ
  rcases (AffPlane.mem_points (P.chart : AffPlane F 3) (φ.symm x)).mp
      (by simpa [RS97PlaneSet.chart_points P] using hxP) with ⟨stP, hstP⟩
  rcases (AffPlane.mem_points (Q.chart : AffPlane F 3) (φ.symm x)).mp
      (by simpa [RS97PlaneSet.chart_points Q] using hxQ) with ⟨suQ, hsuQ⟩
  have hagree :
      MvPolynomial.eval stP (T P) = MvPolynomial.eval suQ (T Q) :=
    planesAgreeOnInter_of_rs97PlaneSetGraphEdge (hclique P hP Q hQ)
      (φ.symm x) stP suQ hstP hsuQ
  have hleft :
      MvPolynomial.eval st
        (RS97PlaneSet.linearTransportTable T r hTdeg φ
          (RS97PlaneSet.mapLinearEquiv P φ)) =
        MvPolynomial.eval stP (T P) := by
    unfold RS97PlaneSet.linearTransportTable
    rw [eval_restrictToPlanePolynomial]
    rw [eval_rs97LinearPullbackPolynomial]
    have hpre :
        (RS97PlaneSet.mapLinearEquivEquiv (F := F) φ).symm
            (RS97PlaneSet.mapLinearEquiv P φ) = P := by
      exact (RS97PlaneSet.mapLinearEquivEquiv (F := F) φ).left_inv P
    rw [hpre]
    change MvPolynomial.eval
        (φ.symm (((RS97PlaneSet.mapLinearEquiv P φ).chart : AffPlane F 3).pointAt st))
        GP = MvPolynomial.eval stP (T P)
    calc
      MvPolynomial.eval
          (φ.symm (((RS97PlaneSet.mapLinearEquiv P φ).chart : AffPlane F 3).pointAt st))
          GP
          = MvPolynomial.eval (φ.symm x) GP := by rw [hst]
      _ = MvPolynomial.eval ((P.chart : AffPlane F 3).pointAt stP) GP := by
            rw [hstP]
      _ = MvPolynomial.eval stP (T P) := hGPrestrict stP
  have hright :
      MvPolynomial.eval su
        (RS97PlaneSet.linearTransportTable T r hTdeg φ
          (RS97PlaneSet.mapLinearEquiv Q φ)) =
        MvPolynomial.eval suQ (T Q) := by
    unfold RS97PlaneSet.linearTransportTable
    rw [eval_restrictToPlanePolynomial]
    rw [eval_rs97LinearPullbackPolynomial]
    have hpre :
        (RS97PlaneSet.mapLinearEquivEquiv (F := F) φ).symm
            (RS97PlaneSet.mapLinearEquiv Q φ) = Q := by
      exact (RS97PlaneSet.mapLinearEquivEquiv (F := F) φ).left_inv Q
    rw [hpre]
    change MvPolynomial.eval
        (φ.symm (((RS97PlaneSet.mapLinearEquiv Q φ).chart : AffPlane F 3).pointAt su))
        GQ = MvPolynomial.eval suQ (T Q)
    calc
      MvPolynomial.eval
          (φ.symm (((RS97PlaneSet.mapLinearEquiv Q φ).chart : AffPlane F 3).pointAt su))
          GQ
          = MvPolynomial.eval (φ.symm x) GQ := by rw [hsu]
      _ = MvPolynomial.eval ((Q.chart : AffPlane F 3).pointAt suQ) GQ := by
            rw [hsuQ]
      _ = MvPolynomial.eval suQ (T Q) := hGQrestrict suQ
  rw [hleft, hright]
  exact hagree

theorem RS97PlaneSet.linearTransportTable_clique
    (Y : Finset (RS97PlaneSet F 3))
    (T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (hclique : ∀ P ∈ Y, ∀ Q ∈ Y, rs97PlaneSetGraphEdge T P Q)
    (φ : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) :
    ∀ P ∈ RS97PlaneSet.mapLinearEquivFinset Y φ,
      ∀ Q ∈ RS97PlaneSet.mapLinearEquivFinset Y φ,
        rs97PlaneSetGraphEdge
          (RS97PlaneSet.linearTransportTable T r hTdeg φ) P Q := by
  classical
  intro P hP Q hQ
  rcases RS97PlaneSet.mem_mapLinearEquivFinset.mp hP with ⟨P₀, hP₀, rfl⟩
  rcases RS97PlaneSet.mem_mapLinearEquivFinset.mp hQ with ⟨Q₀, hQ₀, rfl⟩
  by_cases heq : RS97PlaneSet.mapLinearEquiv P₀ φ = RS97PlaneSet.mapLinearEquiv Q₀ φ
  · exact Or.inl heq
  · by_cases hinter :
        ((RS97PlaneSet.mapLinearEquiv P₀ φ).chart : AffPlane F 3).intersectByLine
          ((RS97PlaneSet.mapLinearEquiv Q₀ φ).chart : AffPlane F 3)
    · rcases hinter with ⟨ℓ, hℓ⟩
      exact Or.inr (Or.inr ⟨ℓ, hℓ,
        RS97PlaneSet.planesAgreeOnInter_linearTransportTable_mapLinearEquiv
          Y T r hTdeg hclique φ hP₀ hQ₀⟩)
    · exact Or.inr (Or.inl hinter)

/-- Uniform probability of membership in a finite set, written as a cardinality ratio. -/
theorem eventProb_mem_finset_eq_card_div {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : Finset Ω) :
    eventProb (fun x : Ω => x ∈ S) = (S.card : ℝ) / (Fintype.card Ω : ℝ) := by
  classical
  unfold eventProb Probability.avg
  have h_eq :
      (fun x : Ω => @ite ℝ (x ∈ S) (Classical.propDecidable (x ∈ S)) 1 0) =
        (fun x : Ω => @ite ℝ (x ∈ S) (inferInstance) 1 0) := by
    funext x
    congr 1
  rw [h_eq, Finset.sum_boole]
  simp

/-- Chosen-chart direction pool of a geometric `S₂` plane family. -/
noncomputable def RS97PlaneSet.chartCliqueDirections
    (Y : Finset (RS97PlaneSet F 3)) : Finset (Fin 3 → F) :=
  cliqueDirections (Y.image fun P : RS97PlaneSet F 3 => (P.chart : AffPlane F 3))

/-- Density of a geometric plane family inside the full `S₂` sampler. -/
def RS97PlaneSet.familyDensity (Y : Finset (RS97PlaneSet F 3)) : ℝ :=
  (Y.card : ℝ) / (Fintype.card (RS97PlaneSet F 3) : ℝ)

/-- The strong large-clique density threshold `(2*r+1)/|F|`. -/
def RS97PlaneSet.densityTwoRThreshold (r : ℕ) : ℝ :=
  ((2 * r + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)

/-- The direction-pool threshold `2*r/|F|` used by degree reduction. -/
def RS97PlaneSet.directionTwoRThreshold (r : ℕ) : ℝ :=
  ((2 * r : ℕ) : ℝ) / (Fintype.card F : ℝ)

/-- Membership in the chart-image direction pool is membership in some selected
geometric plane's direction span. -/
theorem RS97PlaneSet.mem_chartCliqueDirections_iff
    (Y : Finset (RS97PlaneSet F 3)) (v : Fin 3 → F) :
    v ∈ RS97PlaneSet.chartCliqueDirections (F := F) Y ↔
      ∃ P ∈ Y, v ∈ (P.chart : AffPlane F 3).dirSpan := by
  classical
  rw [RS97PlaneSet.chartCliqueDirections, cliqueDirections, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hv⟩
    rcases Finset.mem_image.mp hp with ⟨P, hP, rfl⟩
    exact ⟨P, hP, ((P.chart : AffPlane F 3).mem_affPlaneDirections_iff_mem_dirSpan v).mp hv⟩
  · rintro ⟨P, hP, hv⟩
    refine ⟨(P.chart : AffPlane F 3), Finset.mem_image.mpr ⟨P, hP, rfl⟩, ?_⟩
    exact ((P.chart : AffPlane F 3).mem_affPlaneDirections_iff_mem_dirSpan v).mpr hv

/-- Cardinality form of the fixed-direction incidence bound, restricted to an
arbitrary selected family of geometric planes. -/
theorem RS97PlaneSet.directionFiber_card_le_total_div_card
    (Y : Finset (RS97PlaneSet F 3)) {v : Fin 3 → F} (hv : v ≠ 0) :
    ((Y.filter fun P => v ∈ (P.chart : AffPlane F 3).dirSpan).card : ℝ) ≤
      (Fintype.card (RS97PlaneSet F 3) : ℝ) / (Fintype.card F : ℝ) := by
  classical
  let N := Fintype.card (RS97PlaneSet F 3)
  let q := Fintype.card F
  let c := ((Finset.univ : Finset (RS97PlaneSet F 3)).filter
    (fun P => v ∈ (P.chart : AffPlane F 3).dirSpan)).card
  have hYle : (Y.filter fun P => v ∈ (P.chart : AffPlane F 3).dirSpan).card ≤ c := by
    exact Finset.card_le_card (by
      intro P hP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
      exact hP.2)
  have hprob_card :
      eventProb (fun W : RS97PlaneSet F 3 => v ∈ (W.chart : AffPlane F 3).dirSpan) =
        (c : ℝ) / (N : ℝ) := by
    unfold eventProb Probability.avg
    have h_eq :
        (fun P : RS97PlaneSet F 3 =>
          @ite ℝ (v ∈ (P.chart : AffPlane F 3).dirSpan)
            (Classical.propDecidable (v ∈ (P.chart : AffPlane F 3).dirSpan)) 1 0) =
          (fun P : RS97PlaneSet F 3 =>
            @ite ℝ (v ∈ (P.chart : AffPlane F 3).dirSpan) (inferInstance) 1 0) := by
      funext P
      congr 1
    rw [h_eq, Finset.sum_boole]
  have hprob := eventProb_RS97PlaneSet_dir_mem_dirSpan_le_inv_card (F := F) hv
  rw [hprob_card] at hprob
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance : 0 < Fintype.card F)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast
      (Fintype.card_pos_iff.mpr inferInstance : 0 < Fintype.card (RS97PlaneSet F 3))
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hc_le : (c : ℝ) ≤ (N : ℝ) / (q : ℝ) := by
    field_simp [hN_ne, hq_ne] at hprob ⊢
    linarith
  have hYle_real :
      ((Y.filter fun P => v ∈ (P.chart : AffPlane F 3).dirSpan).card : ℝ) ≤
        (c : ℝ) := by
    exact_mod_cast hYle
  exact hYle_real.trans (by simpa [N, q] using hc_le)

/-- Direction-incidence double count for an arbitrary selected family of
geometric planes. -/
theorem RS97PlaneSet.sum_family_dirSpanMultiplicities_eq
    (Y : Finset (RS97PlaneSet F 3)) :
    (∑ v : Fin 3 → F,
        (Y.filter fun P => v ∈ (P.chart : AffPlane F 3).dirSpan).card) =
      Y.card * Fintype.card F ^ 2 := by
  classical
  calc
    (∑ v : Fin 3 → F,
        (Y.filter fun P => v ∈ (P.chart : AffPlane F 3).dirSpan).card)
        = ∑ v : Fin 3 → F, ∑ P ∈ Y,
            if v ∈ (P.chart : AffPlane F 3).dirSpan then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro v _hv
          rw [Finset.card_filter]
    _ = ∑ P ∈ Y, ∑ v : Fin 3 → F,
          if v ∈ (P.chart : AffPlane F 3).dirSpan then 1 else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ P ∈ Y, Fintype.card F ^ 2 := by
          apply Finset.sum_congr rfl
          intro P _hP
          rw [← Finset.card_filter,
            RS97PlaneSet.chart_dirSpan_filter_card_dim3 (F := F) P]
    _ = Y.card * Fintype.card F ^ 2 := by
          simp [Finset.sum_const]

/-- If a vector is outside the chart direction pool, no selected plane has that
vector in its direction span. -/
theorem RS97PlaneSet.directionFiber_card_eq_zero_of_not_mem_chartCliqueDirections
    (Y : Finset (RS97PlaneSet F 3)) {v : Fin 3 → F}
    (hnot : v ∉ RS97PlaneSet.chartCliqueDirections (F := F) Y) :
    (Y.filter fun P => v ∈ (P.chart : AffPlane F 3).dirSpan).card = 0 := by
  classical
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro P hP
  rw [Finset.mem_filter] at hP
  exact hnot ((RS97PlaneSet.mem_chartCliqueDirections_iff (F := F) Y v).mpr
    ⟨P, hP.1, hP.2⟩)

/-- Nonzero direction-incidence mass of a selected family.  The zero vector
contributes exactly once for each plane, so removing it subtracts `|Y|`. -/
theorem RS97PlaneSet.sum_family_nonzero_dirSpanMultiplicities_eq
    (Y : Finset (RS97PlaneSet F 3)) :
    (∑ v ∈ (Finset.univ : Finset (Fin 3 → F)).erase 0,
        ((Y.filter fun P => v ∈ (P.chart : AffPlane F 3).dirSpan).card : ℝ)) =
      (Y.card : ℝ) * ((Fintype.card F : ℝ) ^ 2 - 1) := by
  classical
  let aNat : (Fin 3 → F) → ℕ := fun v =>
    (Y.filter fun P => v ∈ (P.chart : AffPlane F 3).dirSpan).card
  let aReal : (Fin 3 → F) → ℝ := fun v => (aNat v : ℝ)
  have hzero : aNat 0 = Y.card := by
    simp [aNat]
  have htotal_nat := RS97PlaneSet.sum_family_dirSpanMultiplicities_eq (F := F) Y
  have htotal_real_cast : ((∑ v : Fin 3 → F, aNat v : ℕ) : ℝ) =
      ((Y.card * Fintype.card F ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast htotal_nat
  have htotal_real : (∑ v : Fin 3 → F, aReal v) =
      (Y.card : ℝ) * (Fintype.card F : ℝ) ^ 2 := by
    simpa [aReal, aNat, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using htotal_real_cast
  have hsplit : (∑ v : Fin 3 → F, aReal v) =
      (Y.card : ℝ) +
        ∑ v ∈ (Finset.univ : Finset (Fin 3 → F)).erase 0, aReal v := by
    rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin 3 → F)) aReal
      (Finset.mem_univ 0)]
    simp [aReal, hzero]
  have hsum : (Y.card : ℝ) +
        ∑ v ∈ (Finset.univ : Finset (Fin 3 → F)).erase 0, aReal v =
      (Y.card : ℝ) * (Fintype.card F : ℝ) ^ 2 := by
    rw [← hsplit, htotal_real]
  have hres : ∑ v ∈ (Finset.univ : Finset (Fin 3 → F)).erase 0, aReal v =
      (Y.card : ℝ) * ((Fintype.card F : ℝ) ^ 2 - 1) := by
    nlinarith
  simpa [aReal, aNat] using hres

/-- The nonzero direction-incidence mass is supported on the nonzero chart
direction pool, and every nonzero fiber is bounded by the sampler incidence
count. -/
theorem RS97PlaneSet.sum_family_nonzero_dirSpanMultiplicities_le_support_mul
    (Y : Finset (RS97PlaneSet F 3)) :
    (∑ v ∈ (Finset.univ : Finset (Fin 3 → F)).erase 0,
        ((Y.filter fun P => v ∈ (P.chart : AffPlane F 3).dirSpan).card : ℝ)) ≤
      (((RS97PlaneSet.chartCliqueDirections (F := F) Y).erase 0).card : ℝ) *
        ((Fintype.card (RS97PlaneSet F 3) : ℝ) / (Fintype.card F : ℝ)) := by
  classical
  let C := RS97PlaneSet.chartCliqueDirections (F := F) Y
  let U := (Finset.univ : Finset (Fin 3 → F)).erase 0
  let N := Fintype.card (RS97PlaneSet F 3)
  let q := Fintype.card F
  let a : (Fin 3 → F) → ℝ := fun v =>
    ((Y.filter fun P => v ∈ (P.chart : AffPlane F 3).dirSpan).card : ℝ)
  have hsubset : C.erase 0 ⊆ U := by
    intro v hv
    rw [Finset.mem_erase] at hv ⊢
    exact ⟨hv.1, Finset.mem_univ v⟩
  have hsupport : (∑ v ∈ C.erase 0, a v) = ∑ v ∈ U, a v := by
    refine Finset.sum_subset hsubset ?_
    intro v hvU hvC
    have hnotC : v ∉ C := by
      intro hv
      exact hvC (by
        rw [Finset.mem_erase]
        rw [Finset.mem_erase] at hvU
        exact ⟨hvU.1, hv⟩)
    have hzero :=
      RS97PlaneSet.directionFiber_card_eq_zero_of_not_mem_chartCliqueDirections
        (F := F) Y hnotC
    simp [a, hzero]
  rw [← hsupport]
  calc
    (∑ v ∈ C.erase 0, a v) ≤ ∑ v ∈ C.erase 0, ((N : ℝ) / (q : ℝ)) := by
      apply Finset.sum_le_sum
      intro v hv
      rw [Finset.mem_erase] at hv
      exact RS97PlaneSet.directionFiber_card_le_total_div_card (F := F) Y hv.1
    _ = (((C.erase 0).card : ℝ) * ((N : ℝ) / (q : ℝ))) := by
      rw [Finset.sum_const]
      simp [nsmul_eq_mul]

/-- Arithmetic core of the density-to-direction-pool implication. -/
theorem RS97PlaneSet.directionDensityArithmetic
    {q N y c c0 : ℝ} {r : ℕ}
    (hq_pos : 0 < q) (hN_pos : 0 < N)
    (hdense : (((2 * r + 1 : ℕ) : ℝ) / q) < y / N)
    (hy_le_N : y ≤ N)
    (hmass : y * (q ^ 2 - 1) ≤ c0 * (N / q))
    (hc0_le_c : c0 ≤ c) :
    (((2 * r : ℕ) : ℝ) / q) < c / q ^ 3 := by
  have hq_ne : q ≠ 0 := ne_of_gt hq_pos
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  have hdensity_le_one : y / N ≤ 1 := by
    field_simp [hN_ne]
    linarith
  have htwor1_lt_q : (((2 * r + 1 : ℕ) : ℝ)) < q := by
    have hlt : (((2 * r + 1 : ℕ) : ℝ) / q) < 1 := hdense.trans_le hdensity_le_one
    field_simp [hq_ne] at hlt
    linarith
  have htwor1_ge_one : (1 : ℝ) ≤ (((2 * r + 1 : ℕ) : ℝ)) := by
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le (2 * r)))
  have hq_gt_one : (1 : ℝ) < q := by
    linarith
  have hq2m_pos : 0 < q ^ 2 - 1 := by
    nlinarith
  have hmass_scaled : (y / N) * q * (q ^ 2 - 1) ≤ c0 := by
    field_simp [hN_ne, hq_ne] at hmass ⊢
    nlinarith [hq_pos, hN_pos]
  have hlower : (((2 * r + 1 : ℕ) : ℝ)) * (q ^ 2 - 1) < c0 := by
    have hscaled_lt : (((2 * r + 1 : ℕ) : ℝ) / q) * q * (q ^ 2 - 1) <
        (y / N) * q * (q ^ 2 - 1) := by
      gcongr
    have hsimp : (((2 * r + 1 : ℕ) : ℝ) / q) * q * (q ^ 2 - 1) =
        (((2 * r + 1 : ℕ) : ℝ)) * (q ^ 2 - 1) := by
      field_simp [hq_ne]
    rw [hsimp] at hscaled_lt
    exact hscaled_lt.trans_le hmass_scaled
  have hthreshold_gap : (((2 * r : ℕ) : ℝ)) * q ^ 2 <
      (((2 * r + 1 : ℕ) : ℝ)) * (q ^ 2 - 1) := by
    have hcast : (((2 * r + 1 : ℕ) : ℝ)) = (((2 * r : ℕ) : ℝ)) + 1 := by
      norm_num
    rw [hcast]
    nlinarith
  have hc_lower : (((2 * r : ℕ) : ℝ)) * q ^ 2 < c := by
    exact (hthreshold_gap.trans hlower).trans_le hc0_le_c
  field_simp [hq_ne]
  nlinarith

/--
A family of planes of density above `(2*r+1)/|F|` has a chart direction pool of density above
`2*r/|F|`, which is what the final Schwartz–Zippel degree-reduction step needs.
-/
theorem RS97PlaneSet.cliqueDirections_prob_gt_twoR_of_density_twoR
    (Y : Finset (RS97PlaneSet F 3)) (r : ℕ)
    (hdense :
      RS97PlaneSet.densityTwoRThreshold (F := F) r <
        RS97PlaneSet.familyDensity (F := F) Y) :
    RS97PlaneSet.directionTwoRThreshold (F := F) r <
      eventProb (fun v : Fin 3 → F =>
        v ∈ RS97PlaneSet.chartCliqueDirections (F := F) Y) := by
  classical
  let C := RS97PlaneSet.chartCliqueDirections (F := F) Y
  let q := Fintype.card F
  let N := Fintype.card (RS97PlaneSet F 3)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance : 0 < Fintype.card F)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast
      (Fintype.card_pos_iff.mpr inferInstance : 0 < Fintype.card (RS97PlaneSet F 3))
  have hy_le_N : (Y.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.card_le_univ Y : Y.card ≤ Fintype.card (RS97PlaneSet F 3))
  have hmass_eq := RS97PlaneSet.sum_family_nonzero_dirSpanMultiplicities_eq (F := F) Y
  have hmass_le :=
    RS97PlaneSet.sum_family_nonzero_dirSpanMultiplicities_le_support_mul (F := F) Y
  have hmass : (Y.card : ℝ) * ((q : ℝ) ^ 2 - 1) ≤
      (((C.erase 0).card : ℝ) * ((N : ℝ) / (q : ℝ))) := by
    rw [← hmass_eq]
    simpa [C, q, N] using hmass_le
  have hc0_le_c : (((C.erase 0).card : ℝ)) ≤ (C.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card (Finset.erase_subset 0 C))
  have hdense' : (((2 * r + 1 : ℕ) : ℝ) / (q : ℝ)) <
      (Y.card : ℝ) / (N : ℝ) := by
    simpa [RS97PlaneSet.densityTwoRThreshold, RS97PlaneSet.familyDensity, q, N] using
      hdense
  have harith := RS97PlaneSet.directionDensityArithmetic (r := r)
    (q := (q : ℝ)) (N := (N : ℝ)) (y := (Y.card : ℝ))
    (c := (C.card : ℝ)) (c0 := ((C.erase 0).card : ℝ))
    hq_pos hN_pos hdense' hy_le_N hmass hc0_le_c
  have hprob : eventProb (fun v : Fin 3 → F => v ∈ C) =
      (C.card : ℝ) / (q : ℝ) ^ 3 := by
    have hprob' := eventProb_mem_finset_eq_card_div (Ω := Fin 3 → F) C
    rw [hprob']
    simp [q]
  rw [RS97PlaneSet.directionTwoRThreshold]
  change (((2 * r : ℕ) : ℝ) / (Fintype.card F : ℝ)) <
    eventProb (fun v : Fin 3 → F => v ∈ C)
  rw [hprob]
  simpa [q] using harith

/-!
### Lemma 4 at density `(2r+1)/|F|`

The statement at the paper's threshold, `rs97_lemma4_largePlaneSetClique_exists` in
`PCP.RazSafra.LowDegreeTest`, assumes density above `alphaPlus = r/|F| + 1/|F|` and is a
`sorry`. The lecture-note proof needs density above `(2*r+1)/|F|`, which together with
normalized rich stacks gives the direction-pool mass needed for the final Schwartz–Zippel
degree reduction. The theorems below prove Lemma 4 under that hypothesis.
-/

/--
**RS97 Lemma 4 at density `(2r+1)/|F|`, normalized-stack case.**

If a pairwise-consistent clique of geometric `S₂` planes contains rich direction stacks along
the normalized directions `xStackDirection`, `yStackDirection` and has density above
`(2*r+1)/|F|`, then the clique is explained by a single degree-`≤ r` encoding.
-/
theorem rs97_lemma4_largePlaneSetClique_exists_of_density_twoR_normalizedStacks
    (Y : Finset (RS97PlaneSet F 3))
    (T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (hclique : ∀ P ∈ Y, ∀ Q ∈ Y, rs97PlaneSetGraphEdge T P Q)
    (S : RS97PlaneSet.RichDirectionStacks Y (r + 1) (2 * r + 1))
    (hDx : S.Dx = RS97PlaneSet.xStackDirection (F := F))
    (hDy : S.Dy = RS97PlaneSet.yStackDirection (F := F))
    (hdense :
      RS97PlaneSet.densityTwoRThreshold (F := F) r <
        RS97PlaneSet.familyDensity (F := F) Y) :
    ∃ g : RS97Encoding F 3 r, ∀ P ∈ Y, P.restrictsTo T g := by
  refine rs97_lemma4_largePlaneSetClique_exists_of_normalized_stacks
    Y T r hTdeg hclique S hDx hDy ?_
  simpa [RS97PlaneSet.directionTwoRThreshold, RS97PlaneSet.chartCliqueDirections] using
    RS97PlaneSet.cliqueDirections_prob_gt_twoR_of_density_twoR (F := F) Y r hdense

/--
**RS97 Lemma 4, existence at density `(2r+1)/|F|`.**

Every pairwise-consistent clique of density above `(2*r+1)/|F|` is explained by a single
degree-`≤ r` global encoding. The paper states Lemma 4 at the lower threshold `alphaPlus`
and omits the interpolation construction. The proof
selects two rich direction stacks, normalizes them by an ambient linear change
of coordinates, applies the normalized stack interpolation, and transports the
resulting encoding back.
-/
theorem rs97_lemma4_largePlaneSetClique_exists_of_density_twoR
    (Y : Finset (RS97PlaneSet F 3))
    (T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (hclique : ∀ P ∈ Y, ∀ Q ∈ Y, rs97PlaneSetGraphEdge T P Q)
    (hdense :
      RS97PlaneSet.densityTwoRThreshold (F := F) r <
        RS97PlaneSet.familyDensity (F := F) Y) :
    ∃ g : RS97Encoding F 3 r, ∀ P ∈ Y, P.restrictsTo T g := by
  classical
  obtain ⟨φ, S, hDx, hDy⟩ :=
    RS97PlaneSet.exists_normalized_richDirectionStacks_of_density_twoR
      (F := F) Y r (by
        simpa [RS97PlaneSet.densityTwoRThreshold, RS97PlaneSet.familyDensity] using hdense)
  let Yφ : Finset (RS97PlaneSet F 3) := RS97PlaneSet.mapLinearEquivFinset Y φ
  let Tφ : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F :=
    RS97PlaneSet.linearTransportTable T r hTdeg φ
  have hTφdeg : RS97PlaneSetTableDegreeLE Tφ r :=
    RS97PlaneSet.linearTransportTable_degreeLE T r hTdeg φ
  have hcliqueφ : ∀ P ∈ Yφ, ∀ Q ∈ Yφ, rs97PlaneSetGraphEdge Tφ P Q := by
    simpa [Yφ, Tφ] using
      RS97PlaneSet.linearTransportTable_clique Y T r hTdeg hclique φ
  have hdenseφ :
      RS97PlaneSet.densityTwoRThreshold (F := F) r <
        RS97PlaneSet.familyDensity (F := F) Yφ := by
    simpa [Yφ, RS97PlaneSet.familyDensity] using hdense
  have hdirφ :
      (((2 * r : ℕ) : ℝ) / (Fintype.card F : ℝ)) <
        eventProb (fun v : Fin 3 → F =>
          v ∈ cliqueDirections
            (Yφ.image fun P : RS97PlaneSet F 3 => (P.chart : AffPlane F 3))) := by
    have hdir :=
      RS97PlaneSet.cliqueDirections_prob_gt_twoR_of_density_twoR
        (F := F) Yφ r hdenseφ
    simpa [RS97PlaneSet.directionTwoRThreshold, RS97PlaneSet.chartCliqueDirections, Yφ] using hdir
  obtain ⟨gφ, hgφ⟩ :=
    rs97_lemma4_largePlaneSetClique_exists_of_normalized_stacks
      Yφ Tφ r hTφdeg hcliqueφ S hDx hDy hdirφ
  let g : MvPolynomial (Fin 3) F :=
    rs97LinearPullbackPolynomial (φ : (Fin 3 → F) →ₗ[F] (Fin 3 → F))
      (gφ : MvPolynomial (Fin 3) F)
  have hgdeg : g.totalDegree ≤ r := by
    exact (rs97LinearPullbackPolynomial_totalDegree_le
      (φ : (Fin 3 → F) →ₗ[F] (Fin 3 → F))
      (gφ : MvPolynomial (Fin 3) F)).trans gφ.property
  let G : RS97Encoding F 3 r := ⟨g, hgdeg⟩
  refine ⟨G, ?_⟩
  intro P hP st
  have hQmem : RS97PlaneSet.mapLinearEquiv P φ ∈ Yφ :=
    RS97PlaneSet.mem_mapLinearEquivFinset.mpr ⟨P, hP, rfl⟩
  have hGφ :=
    hgφ (RS97PlaneSet.mapLinearEquiv P φ) hQmem
  have hx_map :
      φ ((P.chart : AffPlane F 3).pointAt st) ∈ (RS97PlaneSet.mapLinearEquiv P φ).1 := by
    have hxP : (P.chart : AffPlane F 3).pointAt st ∈ P.1 := by
      rw [← RS97PlaneSet.chart_points P]
      exact (AffPlane.mem_points (P.chart : AffPlane F 3)
        ((P.chart : AffPlane F 3).pointAt st)).mpr ⟨st, rfl⟩
    exact (RS97PlaneSet.mem_mapLinearEquiv_iff P φ ((P.chart : AffPlane F 3).pointAt st)).mpr hxP
  rcases (AffPlane.mem_points
      ((RS97PlaneSet.mapLinearEquiv P φ).chart : AffPlane F 3)
      (φ ((P.chart : AffPlane F 3).pointAt st))).mp
      (by simpa [RS97PlaneSet.chart_points (RS97PlaneSet.mapLinearEquiv P φ)] using hx_map) with
    ⟨stφ, hstφ⟩
  have hPrestrict :
      restrictsToPlane
        ((rs97PlaneSetLocalExtension T r hTdeg P : RS97Encoding F 3 r) :
          MvPolynomial (Fin 3) F)
        (P.chart : AffPlane F 3) (T P) := by
    simpa [RS97PlaneSet.restrictsTo] using
      rs97PlaneSetLocalExtension_restrictsTo T r hTdeg P
  change MvPolynomial.eval ((P.chart : AffPlane F 3).pointAt st) g =
    MvPolynomial.eval st (T P)
  calc
    MvPolynomial.eval ((P.chart : AffPlane F 3).pointAt st) g
        = MvPolynomial.eval
            ((φ : (Fin 3 → F) →ₗ[F] (Fin 3 → F)) ((P.chart : AffPlane F 3).pointAt st))
            (gφ : MvPolynomial (Fin 3) F) := by
          change MvPolynomial.eval ((P.chart : AffPlane F 3).pointAt st)
            (rs97LinearPullbackPolynomial
              (φ : (Fin 3 → F) →ₗ[F] (Fin 3 → F))
              (gφ : MvPolynomial (Fin 3) F)) =
                MvPolynomial.eval
                  ((φ : (Fin 3 → F) →ₗ[F] (Fin 3 → F))
                    ((P.chart : AffPlane F 3).pointAt st))
                  (gφ : MvPolynomial (Fin 3) F)
          rw [eval_rs97LinearPullbackPolynomial]
    _ = MvPolynomial.eval
          (((RS97PlaneSet.mapLinearEquiv P φ).chart : AffPlane F 3).pointAt stφ)
          (gφ : MvPolynomial (Fin 3) F) := by
          change MvPolynomial.eval (φ ((P.chart : AffPlane F 3).pointAt st))
              (gφ : MvPolynomial (Fin 3) F) =
            MvPolynomial.eval
              (((RS97PlaneSet.mapLinearEquiv P φ).chart : AffPlane F 3).pointAt stφ)
              (gφ : MvPolynomial (Fin 3) F)
          rw [hstφ]
    _ = MvPolynomial.eval stφ (Tφ (RS97PlaneSet.mapLinearEquiv P φ)) := hGφ stφ
    _ = MvPolynomial.eval
          (((RS97PlaneSet.mapLinearEquiv P φ).chart : AffPlane F 3).pointAt stφ)
          (rs97LinearPullbackPolynomial
            (φ.symm : (Fin 3 → F) →ₗ[F] (Fin 3 → F))
            ((rs97PlaneSetLocalExtension T r hTdeg P : RS97Encoding F 3 r) :
              MvPolynomial (Fin 3) F)) := by
          unfold Tφ RS97PlaneSet.linearTransportTable
          rw [eval_restrictToPlanePolynomial]
          have hpre :
              (RS97PlaneSet.mapLinearEquivEquiv (F := F) φ).symm
                  (RS97PlaneSet.mapLinearEquiv P φ) = P := by
            exact (RS97PlaneSet.mapLinearEquivEquiv (F := F) φ).left_inv P
          rw [hpre]
    _ = MvPolynomial.eval
          ((φ.symm : (Fin 3 → F) →ₗ[F] (Fin 3 → F))
            (((RS97PlaneSet.mapLinearEquiv P φ).chart : AffPlane F 3).pointAt stφ))
          ((rs97PlaneSetLocalExtension T r hTdeg P : RS97Encoding F 3 r) :
              MvPolynomial (Fin 3) F) := by
          rw [eval_rs97LinearPullbackPolynomial]
    _ = MvPolynomial.eval ((P.chart : AffPlane F 3).pointAt st)
          ((rs97PlaneSetLocalExtension T r hTdeg P : RS97Encoding F 3 r) :
              MvPolynomial (Fin 3) F) := by
          rw [hstφ]
          simp
    _ = MvPolynomial.eval st (T P) := hPrestrict st

/-- The strong `(2*r+1)/|F|` clique-density threshold dominates the paper's
`alphaPlus = (r+1)/|F|` density hypothesis. -/
lemma RS97PlaneSet.alphaPlus_lt_of_densityTwoRThreshold_lt
    {Y : Finset (RS97PlaneSet F 3)} {r : ℕ}
    (h : RS97PlaneSet.densityTwoRThreshold (F := F) r <
      RS97PlaneSet.familyDensity (F := F) Y) :
    alphaPlus (F := F) r <
      (Y.card : ℝ) / (Fintype.card (RS97PlaneSet F 3) : ℝ) := by
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hle : alphaPlus (F := F) r ≤ RS97PlaneSet.densityTwoRThreshold (F := F) r := by
    unfold alphaPlus RS97PlaneSet.densityTwoRThreshold
    rw [← add_div]
    gcongr
    push_cast
    have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith
  exact lt_of_le_of_lt hle (by
    simpa [RS97PlaneSet.familyDensity] using h)

/--
**RS97 Lemma 4 (Interpolation), large-clique `S₂` theorem, `(2*r+1)/|F|` threshold.**

Every pairwise-consistent clique of geometric `S₂` planes with density above `(2*r+1)/|F|`
has a unique global degree-`≤ r` encoding explaining all its planes. The statement at the
paper's `alphaPlus` threshold, `rs97_lemma4_largePlaneSetClique_exists` in
`PCP.RazSafra.LowDegreeTest`, is a `sorry`.
-/
theorem rs97_lemma4_largePlaneSetClique_of_density_twoR
    (Y : Finset (RS97PlaneSet F 3))
    (T : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (hclique : ∀ P ∈ Y, ∀ Q ∈ Y, rs97PlaneSetGraphEdge T P Q)
    (hdense :
      RS97PlaneSet.densityTwoRThreshold (F := F) r <
        RS97PlaneSet.familyDensity (F := F) Y) :
    ∃! g : RS97Encoding F 3 r, ∀ P ∈ Y, P.restrictsTo T g := by
  classical
  have hdense' :
      alphaPlus (F := F) r <
        (Y.card : ℝ) / (Fintype.card (RS97PlaneSet F 3) : ℝ) :=
    RS97PlaneSet.alphaPlus_lt_of_densityTwoRThreshold_lt hdense
  let Traw : AffPlane F 3 → MvPolynomial (Fin 2) F := rs97PlaneSetTableAsRaw T
  let Yraw : Finset (AffPlane F 3) :=
    Y.image fun P : RS97PlaneSet F 3 => (P.chart : AffPlane F 3)
  have hcover :
      (r : ℝ) / (Fintype.card F : ℝ) < planeCoverFraction Yraw :=
    RS97PlaneSet.density_imp_planeCoverFraction_chartImage_dim3 Y r hdense'
  obtain ⟨g, hgY⟩ :=
    rs97_lemma4_largePlaneSetClique_exists_of_density_twoR Y T r hTdeg hclique hdense
  refine ⟨g, hgY, ?_⟩
  intro g' hg'
  apply Subtype.ext
  apply rs97_lemma4_unique Yraw Traw r hcover g'.property g.property
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨P, hP, rfl⟩
    have hgp := hg' P hP
    simpa [Yraw, Traw, RS97PlaneSet.restrictsTo, RS97Encoding.restrictsTo,
      rs97PlaneSetTableAsRaw_apply] using hgp
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨P, hP, rfl⟩
    have hgp := hgY P hP
    simpa [Yraw, Traw, RS97PlaneSet.restrictsTo, RS97Encoding.restrictsTo,
      rs97PlaneSetTableAsRaw_apply] using hgp

end

end
end PCP.RazSafra
