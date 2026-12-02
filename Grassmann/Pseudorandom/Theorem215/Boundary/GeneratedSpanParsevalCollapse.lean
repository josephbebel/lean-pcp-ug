import Grassmann.Pseudorandom.Theorem215.Boundary.Fin4ProductZoomLevel

/-!
# Parseval identities for pair-square masses

Fourier identities for the pair-square masses in the proof of Theorem 2.15 of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006). The
pair-square mass of factors `s, t` is the average of `(factor_s · factor_t)²`, where `factor_s(x)`
is the zoom-level table of `F` at level `i` (the paper's `f_{=i}`) evaluated at `M_s x`; the
final Cauchy–Schwarz step of (30) produces these masses for the pairs `(M₁, M₃)` and
`(M₄, M₂)`.

* when the two coefficient maps have complementary projections, the pair-square mass is the
  square of the zoom-table `L²` mass;
* Cauchy–Schwarz bounds a pair-square mass by the two fourth moments;
* common-ambient pair-square masses are invariant under relabeling and under linear changes of
  basis of the ambient coordinates, in particular under the change to the coordinates of
  `termOneCreprFin` (the coefficient maps of `M₁, …, M₄` in the ambient basis indexed by the
  variables of form (18), the §5.2 presentation `rowspan(M₁) = Span(v,p,u,y)`,
  `rowspan(M₂) = Span(v,q,w,z)`, `rowspan(M₃) = Span(a, p+q, u, w)`);
* Parseval identities for one row of `termOneCreprFin`, after the coordinates are split into
  static and live blocks (the live coordinates are the variables `K_s` of the §7 split
  `(J_s, K_s)` of the inputs of (26), with the `σ(·)` terms cleared; the static ones are the rest).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/--
If the coefficient maps of the factors `s` and `t` have complementary projections `L`, `R`, the
generated-coordinate pair-square mass equals `(E[(zoom table)²])²`.
-/
theorem MainTheorem.Boundary.generatedSpanPairSqMass_eq_zoomLevel_sq_avg_sq_of_projections
    {l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) (s t : Fin 4)
    (L : (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) →ₗ[F2] (Fin idx.1 → F2))
    (R : (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) →ₗ[F2] (Fin idx.1 → F2))
    (hLA : L.comp (MainTheorem.Boundary.generatedSpanCoeffMap A s) = LinearMap.id)
    (hLC : L.comp (MainTheorem.Boundary.generatedSpanCoeffMap A t) = 0)
    (hRA : R.comp (MainTheorem.Boundary.generatedSpanCoeffMap A s) = 0)
    (hRC : R.comp (MainTheorem.Boundary.generatedSpanCoeffMap A t) = LinearMap.id) :
    MainTheorem.Boundary.generatedSpanPairSqMass F idx A s t =
      (Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2)) ^ 2 := by
  unfold MainTheorem.Boundary.generatedSpanPairSqMass MainTheorem.Boundary.generatedSpanFactor
  change
    Probability.avg (fun y : HVertex (Fin (FullRowRankMap.fourRowSpaceDim A)) V =>
      (theorem213ZoomLevelTable F idx
          (tupleLinearMapAction (MainTheorem.Boundary.generatedSpanCoeffMap A s) y) *
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction (MainTheorem.Boundary.generatedSpanCoeffMap A t) y)) ^ 2) =
      (Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2)) ^ 2
  rw [avg_mul_tupleLinearMapAction_sq_eq_avg_sq_mul_avg_sq_of_projections
    B hB
    (MainTheorem.Boundary.generatedSpanCoeffMap A s)
    (MainTheorem.Boundary.generatedSpanCoeffMap A t)
    L R
    (theorem213ZoomLevelTable F idx) (theorem213ZoomLevelTable F idx)
    hLA hLC hRA hRC]
  ring

/--
Cauchy-Schwarz for a generated-coordinate pair-square mass: the square of the
pair mass is bounded by the product of the two single-factor fourth moments.
-/
theorem MainTheorem.Boundary.generatedSpanPairSqMass_sq_le_fourth_moments
    {l : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) (s t : Fin 4) :
    (MainTheorem.Boundary.generatedSpanPairSqMass F idx A s t) ^ 2 ≤
      MainTheorem.Boundary.generatedSpanFourthMomentProduct F idx A s t := by
  let f : HVertex (Fin (FullRowRankMap.fourRowSpaceDim A)) V → ℝ :=
    fun y => (MainTheorem.Boundary.generatedSpanFactor F idx A s y) ^ 2
  let g : HVertex (Fin (FullRowRankMap.fourRowSpaceDim A)) V → ℝ :=
    fun y => (MainTheorem.Boundary.generatedSpanFactor F idx A t y) ^ 2
  have hcs := avg_mul_sq_le_avg_sq_mul_avg_sq f g
  have hpair :
      Probability.avg (fun y : HVertex (Fin (FullRowRankMap.fourRowSpaceDim A)) V =>
          f y * g y) =
        MainTheorem.Boundary.generatedSpanPairSqMass F idx A s t := by
    unfold MainTheorem.Boundary.generatedSpanPairSqMass
    apply Probability.avg_eq_of_const
    intro y
    dsimp [f, g]
    ring
  have hsf :
      Probability.avg (fun y : HVertex (Fin (FullRowRankMap.fourRowSpaceDim A)) V =>
          f y ^ 2) =
        MainTheorem.Boundary.generatedSpanFourthMoment F idx A s := by
    apply Probability.avg_eq_of_const
    intro y
    dsimp [f]
    ring
  have htg :
      Probability.avg (fun y : HVertex (Fin (FullRowRankMap.fourRowSpaceDim A)) V =>
          g y ^ 2) =
        MainTheorem.Boundary.generatedSpanFourthMoment F idx A t := by
    apply Probability.avg_eq_of_const
    intro y
    dsimp [g]
    ring
  rw [hpair, hsf, htg] at hcs
  exact hcs

/--
A generated-coordinate pair-square mass is at most the square root of the product of the two
fourth moments.
-/
theorem MainTheorem.Boundary.generatedSpanPairSqMass_le_sqrt_fourth_moments
    {l : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) (s t : Fin 4) :
    MainTheorem.Boundary.generatedSpanPairSqMass F idx A s t ≤
      Real.sqrt (MainTheorem.Boundary.generatedSpanFourthMomentProduct F idx A s t) := by
  exact Real.le_sqrt_of_sq_le
    (MainTheorem.Boundary.generatedSpanPairSqMass_sq_le_fourth_moments F idx A s t)

/--
Common-ambient pair-square masses are invariant under relabeling the ambient coordinates by an
equivalence `e : Fin d ≃ Fin d'`.
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_eq_codomainEquivAction
    {l d d' : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4)
    (e : Fin d ≃ Fin d') :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t =
      MainTheorem.Boundary.commonAmbientPairSqMass F idx
        (fun u => FullRowRankMap.codomainEquivAction e (C u)) s t := by
  unfold MainTheorem.Boundary.commonAmbientPairSqMass CommonAmbient.Factor.commonAmbientFactor
  rw [← avg_comp_equiv (Equiv.arrowCongr e (Equiv.refl V))
    (fun y : HVertex (Fin d') V =>
      (theorem213ZoomLevelTable F idx
            (tupleLinearMapAction
              ((FullRowRankMap.codomainEquivAction e (C s) :
                  FullRowRankMap (Fin idx.1) (Fin d')) :
                (Fin idx.1 → F2) →ₗ[F2] (Fin d' → F2)) y) *
          theorem213ZoomLevelTable F idx
            (tupleLinearMapAction
              ((FullRowRankMap.codomainEquivAction e (C t) :
                  FullRowRankMap (Fin idx.1) (Fin d')) :
                (Fin idx.1 → F2) →ₗ[F2] (Fin d' → F2)) y)) ^ 2)]
  apply Probability.avg_eq_of_const
  intro x
  rw [FullRowRankMap.tupleLinearMapAction_codomainEquivAction]
  rw [FullRowRankMap.tupleLinearMapAction_codomainEquivAction]

/--
Common-ambient pair-square masses are invariant under an `F₂`-linear change of basis `E` of the
ambient coordinate space. Unlike
`MainTheorem.Boundary.commonAmbientPairSqMass_eq_codomainEquivAction`, which only relabels the
ambient index, `E` is an arbitrary linear equivalence, such as the change of basis
`form18Basis.repr` of Section 5.5. The proof combines `tupleLinearMapAction_codomainLinEquivAction`
with `avg_tupleLinEquivAction`.
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_eq_codomainLinEquivAction
    {l d d' : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4)
    (E : (Fin d → F2) ≃ₗ[F2] (Fin d' → F2)) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t =
      MainTheorem.Boundary.commonAmbientPairSqMass F idx
        (fun u => FullRowRankMap.codomainLinEquivAction E (C u)) s t := by
  unfold MainTheorem.Boundary.commonAmbientPairSqMass CommonAmbient.Factor.commonAmbientFactor
  rw [← avg_tupleLinEquivAction E
    (fun y : HVertex (Fin d) V =>
      (theorem213ZoomLevelTable F idx
            (tupleLinearMapAction
              ((C s : FullRowRankMap (Fin idx.1) (Fin d)) :
                (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) y) *
          theorem213ZoomLevelTable F idx
            (tupleLinearMapAction
              ((C t : FullRowRankMap (Fin idx.1) (Fin d)) :
                (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) y)) ^ 2)]
  apply Probability.avg_eq_of_const
  intro x
  rw [FullRowRankMap.tupleLinearMapAction_codomainLinEquivAction]
  rw [FullRowRankMap.tupleLinearMapAction_codomainLinEquivAction]

/--
The pair-square mass of the normal-form maps `data.HN.normalForm.C` equals that of
`termOneCreprFin data`, obtained from them by the form-(18) change of basis followed by the
relabeling of `data.form18BasisIndex` as `Fin (card data.form18BasisIndex)`.
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_eq_termOneCreprFin
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (F : HVertex (Fin l) V → ℝ) (s t : Fin 4) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx data.HN.normalForm.C s t =
      MainTheorem.Boundary.commonAmbientPairSqMass F idx (termOneCreprFin data) s t := by
  classical
  rw [MainTheorem.Boundary.commonAmbientPairSqMass_eq_codomainLinEquivAction F idx
    data.HN.normalForm.C s t
    ((data.form18Basis.repr.trans
        (Finsupp.linearEquivFunOnFinite F2 F2 data.form18BasisIndex)).trans
      (LinearEquiv.funCongrLeft F2 F2 (termOneReprAmbientEquiv data).symm))]
  congr 1

open Boolean
/--
Parseval for one row of `termOneCreprFin`: the average of the squared zoom table along the row
equals the average of the squared zoom table. The individual `K`-block projections need not
preserve the uniform distribution, but the whole map `termOneCreprFin data s` is full-row-rank,
so its tuple action pushes the uniform distribution on the ambient space to the uniform
distribution on `V^idx`.
-/
theorem MainTheorem.Boundary.termOneCreprFin_avgSq_eq_zoomAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] (F : HVertex (Fin l) V → ℝ) (s : Fin 4) :
    Probability.avg
        (fun y : HVertex (Fin (Fintype.card data.form18BasisIndex)) V =>
          (theorem213ZoomLevelTable F idx
            (tupleLinearMapAction
              ((termOneCreprFin data s :
                  FullRowRankMap (Fin idx.1) (Fin (Fintype.card data.form18BasisIndex))) :
                (Fin idx.1 → F2) →ₗ[F2]
                  (Fin (Fintype.card data.form18BasisIndex) → F2)) y)) ^ 2) =
      Probability.avg
        (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2) := by
  exact FullRowRankMap.avg_tupleLinearMapAction (termOneCreprFin data s)
    (fun z : HVertex (Fin idx.1) V => (theorem213ZoomLevelTable F idx z) ^ 2)

open Boolean
/--
Fixed-static Parseval for one row of `termOneCreprFin`, with the coordinates split into static
and live blocks: summing over live frequencies the average over static
assignments of the squared live Fourier coefficient gives the average of the squared zoom table.
The last step uses that the whole map `termOneCreprFin data s` is full-row-rank.
-/
theorem MainTheorem.Boundary.termOneCreprFin_fixedStaticParseval_eq_zoomAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (s : Fin 4) :
    (∑ liveFreq :
        CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
          data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1 → V,
      Probability.avg
        (fun static :
            HVertex
              (CleanKAmbientStaticIndex data.HN.carriers.g data.HN.carriers.rRows
                data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
                data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
                data.HN.carriers.w data.HN.carriers.psi7b) V =>
          (fourierCoeff B
            (fun live :
                HVertex
                  (CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
                    data.HN.carriers.sigma3 data.HN.carriers.sigma4
                    data.HN.carriers.phi5 data.HN.carriers.phi6
                    data.HN.carriers.psi7a data.HN.carriers.d0Right
                    data.HN.carriers.delta1) V =>
              theorem213ZoomLevelTable F idx
                (tupleLinearMapAction
                  ((termOneCreprFin data s :
                      FullRowRankMap (Fin idx.1)
                        (Fin (Fintype.card data.form18BasisIndex))) :
                    (Fin idx.1 → F2) →ₗ[F2]
                      (Fin (Fintype.card data.form18BasisIndex) → F2))
                  (fun j => Sum.elim static live (termOneReprSplit data j))))
            liveFreq) ^ 2)) =
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
  classical
  let G :
      HVertex
        (CleanKAmbientSplitIndex data.HN.carriers.g data.HN.carriers.rRows
          data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
          data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
          data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
          data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
          data.HN.carriers.d0Right data.HN.carriers.delta1) V → ℝ :=
    fun y =>
      theorem213ZoomLevelTable F idx
        (tupleLinearMapAction
          ((termOneCreprFin data s :
              FullRowRankMap (Fin idx.1) (Fin (Fintype.card data.form18BasisIndex))) :
            (Fin idx.1 → F2) →ₗ[F2]
              (Fin (Fintype.card data.form18BasisIndex) → F2))
          (fun j => y (termOneReprSplit data j)))
  calc
    (∑ liveFreq :
        CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
          data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1 → V,
      Probability.avg
        (fun static :
            HVertex
              (CleanKAmbientStaticIndex data.HN.carriers.g data.HN.carriers.rRows
                data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
                data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
                data.HN.carriers.w data.HN.carriers.psi7b) V =>
          (fourierCoeff B
            (fun live :
                HVertex
                  (CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
                    data.HN.carriers.sigma3 data.HN.carriers.sigma4
                    data.HN.carriers.phi5 data.HN.carriers.phi6
                    data.HN.carriers.psi7a data.HN.carriers.d0Right
                    data.HN.carriers.delta1) V =>
              theorem213ZoomLevelTable F idx
                (tupleLinearMapAction
                  ((termOneCreprFin data s :
                      FullRowRankMap (Fin idx.1)
                        (Fin (Fintype.card data.form18BasisIndex))) :
                    (Fin idx.1 → F2) →ₗ[F2]
                      (Fin (Fintype.card data.form18BasisIndex) → F2))
                  (fun j => Sum.elim static live (termOneReprSplit data j))))
            liveFreq) ^ 2))
        = ∑ liveFreq :
            CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
              data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
              data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
              data.HN.carriers.delta1 → V,
          Probability.avg
            (fun static :
                HVertex
                  (CleanKAmbientStaticIndex data.HN.carriers.g data.HN.carriers.rRows
                    data.HN.carriers.v data.HN.carriers.deltaTail
                    data.HN.carriers.omega1 data.HN.carriers.omega2
                    data.HN.carriers.gamma data.HN.carriers.gammaBar
                    data.HN.carriers.w data.HN.carriers.psi7b) V =>
              (fourierCoeff B
                (fun live :
                    HVertex
                      (CleanKVariableIndex data.HN.carriers.sigma1
                        data.HN.carriers.sigma2 data.HN.carriers.sigma3
                        data.HN.carriers.sigma4 data.HN.carriers.phi5
                        data.HN.carriers.phi6 data.HN.carriers.psi7a
                        data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
                  G (Sum.elim static live))
                liveFreq) ^ 2) := by
          rfl
    _ = Probability.avg
          (fun y :
              HVertex
                (CleanKAmbientSplitIndex data.HN.carriers.g data.HN.carriers.rRows
                  data.HN.carriers.v data.HN.carriers.deltaTail
                  data.HN.carriers.omega1 data.HN.carriers.omega2
                  data.HN.carriers.gamma data.HN.carriers.gammaBar
                  data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
                  data.HN.carriers.sigma2 data.HN.carriers.sigma3
                  data.HN.carriers.sigma4 data.HN.carriers.phi5 data.HN.carriers.phi6
                  data.HN.carriers.psi7a data.HN.carriers.d0Right
                  data.HN.carriers.delta1) V =>
            G y ^ 2) := by
          exact sum_avg_fourierCoeff_restrict_fixedStatic_sum_sq_eq_avg_sq B hB G
    _ = Probability.avg
          (fun y : HVertex (Fin (Fintype.card data.form18BasisIndex)) V =>
            (theorem213ZoomLevelTable F idx
              (tupleLinearMapAction
                ((termOneCreprFin data s :
                    FullRowRankMap (Fin idx.1)
                      (Fin (Fintype.card data.form18BasisIndex))) :
                  (Fin idx.1 → F2) →ₗ[F2]
                    (Fin (Fintype.card data.form18BasisIndex) → F2))
                y)) ^ 2) := by
          rw [← avg_comp_equiv
            (Equiv.arrowCongr (termOneReprSplit data) (Equiv.refl V))
            (fun y :
                HVertex
                  (CleanKAmbientSplitIndex data.HN.carriers.g data.HN.carriers.rRows
                    data.HN.carriers.v data.HN.carriers.deltaTail
                    data.HN.carriers.omega1 data.HN.carriers.omega2
                    data.HN.carriers.gamma data.HN.carriers.gammaBar
                    data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
                    data.HN.carriers.sigma2 data.HN.carriers.sigma3
                    data.HN.carriers.sigma4 data.HN.carriers.phi5
                    data.HN.carriers.phi6 data.HN.carriers.psi7a
                    data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
              G y ^ 2)]
          apply Probability.avg_eq_of_const
          intro y
          simp [G, Equiv.arrowCongr_apply]
    _ = Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2) := by
          exact MainTheorem.Boundary.termOneCreprFin_avgSq_eq_zoomAvgSq data F s

open Boolean
/--
Regrouping of a source-frequency pair sum for one row of `termOneCreprFin`. The sum over
`T₂, T₄` of the products of zoom-table coefficients, restricted to
`dual (termOneCreprFin data s) (T₂ + T₄)` equal to the shift `(staticShift, liveShift)`, equals
the fixed-static shifted autocorrelation of the pulled-back row `G`: the sum over live
frequencies `L` of the average over static points `x` of
`χ_staticShift(x) · Ĝ(x, ·)(L) · Ĝ(x, ·)(L + liveShift)`, where `Ĝ(x, ·)` is the live Fourier
coefficient of `G` with the static coordinates fixed to `x`.

It connects the source-side diagonal of Lemma 7.2 with
`MainTheorem.Boundary.termOneCreprFin_fixedStaticParseval_eq_zoomAvgSq`.
-/
theorem MainTheorem.Boundary.termOneCreprFin_sourcePair_shift_eq_fixedStaticShifted
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (s : Fin 4)
    (staticShift :
      CleanKAmbientStaticIndex data.HN.carriers.g data.HN.carriers.rRows
        data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
        data.HN.carriers.w data.HN.carriers.psi7b → V)
    (liveShift :
      CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1 → V) :
    (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
      fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
        fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
        (if dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) s)
              (fun k => T2 k + T4 k) =
            fun j => Sum.elim staticShift liveShift (termOneReprSplit data j) then
          1 else 0)) =
      ∑ liveFreq :
        CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
          data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1 → V,
      Probability.avg
        (fun static :
            HVertex
              (CleanKAmbientStaticIndex data.HN.carriers.g data.HN.carriers.rRows
                data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
                data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
                data.HN.carriers.w data.HN.carriers.psi7b) V =>
          hCharacter B staticShift static *
            fourierCoeff B
              (fun live :
                  HVertex
                    (CleanKVariableIndex data.HN.carriers.sigma1
                      data.HN.carriers.sigma2 data.HN.carriers.sigma3
                      data.HN.carriers.sigma4 data.HN.carriers.phi5
                      data.HN.carriers.phi6 data.HN.carriers.psi7a
                      data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
                theorem213ZoomLevelTable F idx
                  (tupleLinearMapAction
                    ((termOneCreprFin data s :
                        FullRowRankMap (Fin idx.1)
                          (Fin (Fintype.card data.form18BasisIndex))) :
                      (Fin idx.1 → F2) →ₗ[F2]
                        (Fin (Fintype.card data.form18BasisIndex) → F2))
                    (fun j => Sum.elim static live (termOneReprSplit data j))))
              liveFreq *
            fourierCoeff B
              (fun live :
                  HVertex
                    (CleanKVariableIndex data.HN.carriers.sigma1
                      data.HN.carriers.sigma2 data.HN.carriers.sigma3
                      data.HN.carriers.sigma4 data.HN.carriers.phi5
                      data.HN.carriers.phi6 data.HN.carriers.psi7a
                      data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
                theorem213ZoomLevelTable F idx
                  (tupleLinearMapAction
                    ((termOneCreprFin data s :
                        FullRowRankMap (Fin idx.1)
                          (Fin (Fintype.card data.form18BasisIndex))) :
                      (Fin idx.1 → F2) →ₗ[F2]
                        (Fin (Fintype.card data.form18BasisIndex) → F2))
                    (fun j => Sum.elim static live (termOneReprSplit data j))))
              (fun k => liveFreq k + liveShift k)) := by
  classical
  let rowMap :
      (Fin idx.1 → F2) →ₗ[F2] (Fin (Fintype.card data.form18BasisIndex) → F2) :=
    ((termOneCreprFin data s :
        FullRowRankMap (Fin idx.1) (Fin (Fintype.card data.form18BasisIndex))) :
      (Fin idx.1 → F2) →ₗ[F2] (Fin (Fintype.card data.form18BasisIndex) → F2))
  let Gsplit :
      HVertex
        (CleanKAmbientSplitIndex data.HN.carriers.g data.HN.carriers.rRows
          data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
          data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
          data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
          data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
          data.HN.carriers.d0Right data.HN.carriers.delta1) V → ℝ :=
    fun y =>
      theorem213ZoomLevelTable F idx
        (tupleLinearMapAction rowMap (fun j => y (termOneReprSplit data j)))
  have hsource :=
    (sum_pair_fourierCoeff_tupleLinearMapAction_split_shift_eq_sum_source_pair_if
      B hB rowMap (termOneReprSplit data) (theorem213ZoomLevelTable F idx)
      staticShift liveShift).symm
  have hstatic :=
    sum_pair_fourierCoeff_split_shift_eq_sum_avg_fourierCoeff_restrict_fixedStatic_sum_shifted_mul
      B hB Gsplit staticShift liveShift
  convert hsource.trans hstatic using 1
  simp only [rowMap, MainTheorem.Boundary.commonAmbientCoeffMap]
  apply Finset.sum_congr rfl
  intro T2 hT2
  apply Finset.sum_congr rfl
  intro T4 hT4
  split <;> simp_all


end Grassmann.Pseudorandom
