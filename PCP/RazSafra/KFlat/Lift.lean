import PCP.RazSafra.KFlat.Chart
import PCP.RazSafra.ThreeFlat.Lift

/-!
# Ambient lifts and restrictions of slice encodings on `k`-flats

The `k`-flat version of `PCP.RazSafra.ThreeFlat.Lift`, for the Raz–Safra low-degree test
(RS97). For a `k`-flat `U ⊆ F^d` it fixes a linear retraction of `F^d` onto the flat's
coordinates and the degree-`≤ 1` coordinate polynomials in both directions, and defines

* `liftEncoding`: a degree-`r` polynomial on `F^k` pulled back to `F^d`;
* `restrictEncodingToFlat`: a degree-`r` polynomial on `F^d` read in the flat's coordinates.

The main results are `liftEncoding_restrictsTo` and `restrictsTo_rechart_of_global` (a slice
label and an ambient label explain the same plane entries, after recharting) and the round
trip `restrictEncodingToFlat_liftEncoding`. They are used when consolidating labels on
hyperplane slices into one ambient label in the general-dimension case of Theorem 10. The
proofs are the same as for `k = 3`.
-/

namespace PCP.RazSafra
section

open scoped BigOperators
open Grassmann.Affine

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {d k : ℕ}

namespace RS97KFlat


/-- A chosen linear complement of the direction of a k-flat. -/
noncomputable def dirComplement (U : RS97KFlat F d k) : Submodule F (Fin d → F) :=
  Classical.choose (Submodule.exists_isCompl U.dir.carrier)

theorem isCompl_dirComplement (U : RS97KFlat F d k) :
    IsCompl U.dir.carrier (dirComplement U) :=
  Classical.choose_spec (Submodule.exists_isCompl U.dir.carrier)

/--
A chosen linear retraction of the ambient space onto the k-flat
coordinates: project along the chosen complement, then read coordinates
through `coordLinearEquiv`.
-/
noncomputable def coordRetraction (U : RS97KFlat F d k) :
    (Fin d → F) →ₗ[F] (Fin k → F) :=
  ((coordLinearEquiv U).symm.toLinearMap).comp
    (Submodule.projectionOnto U.dir.carrier (dirComplement U)
      (isCompl_dirComplement U))

/-- The retraction splits the coordinate chart. -/
@[simp]
theorem coordRetraction_coordLinearEquiv (U : RS97KFlat F d k) (a : Fin k → F) :
    coordRetraction U (coordLinearEquiv U a : Fin d → F) = a := by
  unfold coordRetraction
  have hproj :
      Submodule.projectionOnto U.dir.carrier (dirComplement U)
          (isCompl_dirComplement U) ((coordLinearEquiv U a : Fin d → F)) =
        coordLinearEquiv U a :=
    Submodule.projectionOnto_apply_left (isCompl_dirComplement U)
      (coordLinearEquiv U a)
  rw [LinearMap.comp_apply, hproj]
  exact (coordLinearEquiv U).symm_apply_apply a

/-- The retraction recovers the coordinate of a k-flat point. -/
@[simp]
theorem coordRetraction_pointAt_sub_rep (U : RS97KFlat F d k) (a : Fin k → F) :
    coordRetraction U (pointAt U a - CarrierAffFlat.rep U) = a := by
  have hsub : pointAt U a - CarrierAffFlat.rep U =
      (coordLinearEquiv U a : Fin d → F) := by
    unfold pointAt
    abel
  rw [hsub, coordRetraction_coordLinearEquiv]

/-- Degree-`≤ 1` ambient polynomial computing the `j`-th k-flat coordinate. -/
noncomputable def ambientCoordPoly (U : RS97KFlat F d k) (j : Fin k) :
    MvPolynomial (Fin d) F :=
  affineLinearFormPoly ((LinearMap.proj j).comp (coordRetraction U))
    (CarrierAffFlat.rep U)

theorem ambientCoordPoly_totalDegree_le_one (U : RS97KFlat F d k) (j : Fin k) :
    (ambientCoordPoly U j).totalDegree ≤ 1 :=
  affineLinearFormPoly_totalDegree_le_one _ _

theorem eval_ambientCoordPoly (U : RS97KFlat F d k) (j : Fin k) (x : Fin d → F) :
    MvPolynomial.eval x (ambientCoordPoly U j) =
      coordRetraction U (x - CarrierAffFlat.rep U) j := by
  unfold ambientCoordPoly
  rw [affineLinearFormPoly_eval]
  rfl

@[simp]
theorem eval_ambientCoordPoly_pointAt (U : RS97KFlat F d k) (j : Fin k)
    (a : Fin k → F) :
    MvPolynomial.eval (pointAt U a) (ambientCoordPoly U j) = a j := by
  rw [eval_ambientCoordPoly, coordRetraction_pointAt_sub_rep]

/--
Lift a slice encoding on `F^k` to an ambient encoding on `F^d` through the
k-flat coordinate polynomials.
-/
noncomputable def liftEncoding (U : RS97KFlat F d k) {r : ℕ}
    (g : RS97Encoding F k r) : RS97Encoding F d r :=
  ⟨MvPolynomial.aeval (fun j : Fin k => ambientCoordPoly U j)
      (g : MvPolynomial (Fin k) F),
    (mvPolynomial_totalDegree_aeval_le_of_totalDegree_le_one
      (g : MvPolynomial (Fin k) F) _
      (fun j => ambientCoordPoly_totalDegree_le_one U j)).trans g.property⟩

theorem eval_liftEncoding (U : RS97KFlat F d k) {r : ℕ}
    (g : RS97Encoding F k r) (x : Fin d → F) :
    MvPolynomial.eval x ((liftEncoding U g : RS97Encoding F d r) :
        MvPolynomial (Fin d) F) =
      MvPolynomial.eval (coordRetraction U (x - CarrierAffFlat.rep U))
        (g : MvPolynomial (Fin k) F) := by
  change MvPolynomial.eval x
      (MvPolynomial.aeval (fun j : Fin k => ambientCoordPoly U j)
        (g : MvPolynomial (Fin k) F)) = _
  rw [show MvPolynomial.eval x
      (MvPolynomial.aeval (fun j : Fin k => ambientCoordPoly U j)
        (g : MvPolynomial (Fin k) F)) =
      MvPolynomial.eval
        (fun j : Fin k => MvPolynomial.eval x (ambientCoordPoly U j))
        (g : MvPolynomial (Fin k) F) by
        rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left (MvPolynomial.eval x)]
        congr 1
        ext j
        simp]
  apply congrArg (fun point : Fin k → F =>
    MvPolynomial.eval point (g : MvPolynomial (Fin k) F))
  funext j
  rw [eval_ambientCoordPoly]

/-- The ambient lift agrees with the slice encoding at k-flat points. -/
@[simp]
theorem eval_liftEncoding_pointAt (U : RS97KFlat F d k) {r : ℕ}
    (g : RS97Encoding F k r) (a : Fin k → F) :
    MvPolynomial.eval (pointAt U a) ((liftEncoding U g : RS97Encoding F d r) :
        MvPolynomial (Fin d) F) =
      MvPolynomial.eval a (g : MvPolynomial (Fin k) F) := by
  rw [eval_liftEncoding, coordRetraction_pointAt_sub_rep]

/-- The ambient lift agrees with the slice encoding at every carrier point. -/
theorem eval_liftEncoding_of_mem_carrier (U : RS97KFlat F d k) {r : ℕ}
    (g : RS97Encoding F k r) {x : Fin d → F} (hx : x ∈ U.carrier) :
    MvPolynomial.eval x ((liftEncoding U g : RS97Encoding F d r) :
        MvPolynomial (Fin d) F) =
      MvPolynomial.eval (pointCoord U x hx) (g : MvPolynomial (Fin k) F) := by
  conv_lhs => rw [← pointAt_pointCoord U hx]
  exact eval_liftEncoding_pointAt U g (pointCoord U x hx)

/--
**Lifted slice labels restrict to the original ambient table.**

If a slice encoding explains the recharted slice table entry of a contained
plane, its ambient lift explains the original ambient table entry of that
plane. This converts labels produced by the `d = 3` theorem on a slice into
labels for the ambient table `T`.
-/
theorem liftEncoding_restrictsTo (U : RS97KFlat F d k)
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) (P : ContainedPlaneSet U)
    {g : RS97Encoding F k r}
    (hg : (containedLocalPlane U P).restrictsTo
      (rechartTableToKFlat U T r hTdeg) g) :
    P.1.restrictsTo T (liftEncoding U g) := by
  intro st
  set Q : RS97PlaneSet F k := containedLocalPlane U P with hQ
  have hxP : (P.1.chart : AffPlane F d).pointAt st ∈ P.1.1 :=
    chart_pointAt_mem_plane P.1 st
  have hxU : (P.1.chart : AffPlane F d).pointAt st ∈ U.carrier := P.2 _ hxP
  set x : Fin d → F := (P.1.chart : AffPlane F d).pointAt st with hx
  set a : Fin k → F := pointCoord U x hxU with ha
  have hax : pointAt U a = x := pointAt_pointCoord U hxU
  have haQ : a ∈ Q.1 := by
    have hpoints := localPlaneSet_points_eq_pullback U P.1 P.2
    rw [hQ]
    change a ∈ (localPlaneSet U P.1 P.2).1
    rw [hpoints]
    simp only [pullbackPlanePoints, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hax]
    exact hxP
  obtain ⟨su, hsu⟩ : ∃ su : Fin 2 → F, (Q.chart : AffPlane F k).pointAt su = a := by
    have hmem : a ∈ (Q.chart : AffPlane F k).points := by
      rw [Q.chart_points]
      exact haQ
    exact (AffPlane.mem_points _ a).mp hmem
  have hPP : pushforwardPlaneSet U Q = P.1 := by
    rw [hQ]
    exact pushforwardPlaneSet_localPlaneSet U P.1 P.2
  set G : RS97Encoding F d r :=
    ambientPlaneSetLocalExtension hTdeg (pushforwardPlaneSet U Q) with hG
  have hrechart :
      MvPolynomial.eval su (rechartTableToKFlat U T r hTdeg Q) =
        MvPolynomial.eval (pointAt U ((Q.chart : AffPlane F k).pointAt su))
          (G : MvPolynomial (Fin d) F) := by
    unfold rechartTableToKFlat
    rw [eval_restrictToPlanePolynomial, pushforwardChart_pointAt]
  have hgsu := hg su
  have hGrestrict : P.1.restrictsTo T G := by
    rw [hG, ← hPP] at *
    exact hPP ▸ ambientPlaneSetLocalExtension_restrictsTo hTdeg (pushforwardPlaneSet U Q)
  calc
    MvPolynomial.eval x ((liftEncoding U g : RS97Encoding F d r) :
        MvPolynomial (Fin d) F) =
        MvPolynomial.eval a (g : MvPolynomial (Fin k) F) := by
          rw [← hax]
          exact eval_liftEncoding_pointAt U g a
    _ = MvPolynomial.eval ((Q.chart : AffPlane F k).pointAt su)
          (g : MvPolynomial (Fin k) F) := by rw [hsu]
    _ = MvPolynomial.eval su (rechartTableToKFlat U T r hTdeg Q) := hgsu
    _ = MvPolynomial.eval (pointAt U ((Q.chart : AffPlane F k).pointAt su))
          (G : MvPolynomial (Fin d) F) := hrechart
    _ = MvPolynomial.eval x (G : MvPolynomial (Fin d) F) := by rw [hsu, hax]
    _ = MvPolynomial.eval st (T P.1) := hGrestrict st

/-!
### Canonical restriction of ambient encodings to a k-flat

The reverse direction of the lift: read an ambient encoding in the chosen
k-flat coordinates.  This is what lets the `d = 3` slice theorems
apply to slice shadows of candidate global labels.
-/

/-- The ambient inclusion of k-flat coordinates, as a linear map. -/
noncomputable def coordInclusion (U : RS97KFlat F d k) :
    (Fin k → F) →ₗ[F] (Fin d → F) :=
  (U.dir.carrier.subtype).comp (coordLinearEquiv U).toLinearMap

@[simp]
theorem coordInclusion_apply (U : RS97KFlat F d k) (a : Fin k → F) :
    coordInclusion U a = (coordLinearEquiv U a : Fin d → F) :=
  rfl

/-- Degree-`≤ 1` local polynomial computing the `i`-th ambient coordinate of a
k-flat point. -/
noncomputable def pointAtCoordPoly (U : RS97KFlat F d k) (i : Fin d) :
    MvPolynomial (Fin k) F :=
  MvPolynomial.C (CarrierAffFlat.rep U i) +
    affineLinearFormPoly ((LinearMap.proj i).comp (coordInclusion U)) 0

theorem pointAtCoordPoly_totalDegree_le_one (U : RS97KFlat F d k) (i : Fin d) :
    (pointAtCoordPoly U i).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le _
  · exact affineLinearFormPoly_totalDegree_le_one _ _

@[simp]
theorem eval_pointAtCoordPoly (U : RS97KFlat F d k) (i : Fin d) (a : Fin k → F) :
    MvPolynomial.eval a (pointAtCoordPoly U i) = pointAt U a i := by
  unfold pointAtCoordPoly
  rw [map_add, MvPolynomial.eval_C, affineLinearFormPoly_eval, sub_zero]
  rfl

/-- Restrict an ambient encoding to the k-flat coordinates. -/
noncomputable def restrictEncodingToFlat (U : RS97KFlat F d k) {r : ℕ}
    (G : RS97Encoding F d r) : RS97Encoding F k r :=
  ⟨MvPolynomial.aeval (fun i : Fin d => pointAtCoordPoly U i)
      (G : MvPolynomial (Fin d) F),
    (mvPolynomial_totalDegree_aeval_le_of_totalDegree_le_one
      (G : MvPolynomial (Fin d) F) _
      (fun i => pointAtCoordPoly_totalDegree_le_one U i)).trans G.property⟩

theorem eval_restrictEncodingToFlat (U : RS97KFlat F d k) {r : ℕ}
    (G : RS97Encoding F d r) (a : Fin k → F) :
    MvPolynomial.eval a ((restrictEncodingToFlat U G : RS97Encoding F k r) :
        MvPolynomial (Fin k) F) =
      MvPolynomial.eval (pointAt U a) (G : MvPolynomial (Fin d) F) := by
  change MvPolynomial.eval a
      (MvPolynomial.aeval (fun i : Fin d => pointAtCoordPoly U i)
        (G : MvPolynomial (Fin d) F)) = _
  rw [show MvPolynomial.eval a
      (MvPolynomial.aeval (fun i : Fin d => pointAtCoordPoly U i)
        (G : MvPolynomial (Fin d) F)) =
      MvPolynomial.eval
        (fun i : Fin d => MvPolynomial.eval a (pointAtCoordPoly U i))
        (G : MvPolynomial (Fin d) F) by
        rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left (MvPolynomial.eval a)]
        congr 1
        ext i
        simp]
  apply congrArg (fun point : Fin d → F =>
    MvPolynomial.eval point (G : MvPolynomial (Fin d) F))
  funext i
  rw [eval_pointAtCoordPoly]

omit [Fintype F] [DecidableEq F] in
/-- A linear functional is recovered from its coordinate values. -/
lemma linearMap_apply_eq_sum_coords {n : ℕ}
    (L : (Fin n → F) →ₗ[F] F) (x : Fin n → F) :
    L x = ∑ i : Fin n, x i * L (Pi.single i 1) := by
  calc
    L x = L (∑ i : Fin n, Pi.single i (x i)) := by
      rw [Finset.univ_sum_single]
    _ = ∑ i : Fin n, L (Pi.single i (x i)) := by
      rw [map_sum]
    _ = ∑ i : Fin n, x i * L (Pi.single i 1) := by
      refine Finset.sum_congr rfl ?_
      intro i _hi
      have hsingle : Pi.single i (x i) = x i • Pi.single i (1 : F) := by
        ext j
        by_cases hji : j = i <;> simp [hji]
      rw [hsingle, map_smul]
      simp [smul_eq_mul]

omit [Fintype F] [DecidableEq F] in
/-- Substituting polynomials into an affine linear-form polynomial. -/
lemma aeval_affineLinearFormPoly {n : ℕ} {σ : Type*}
    (L : (Fin n → F) →ₗ[F] F) (base : Fin n → F)
    (f : Fin n → MvPolynomial σ F) :
    MvPolynomial.aeval f (affineLinearFormPoly L base) =
      MvPolynomial.C (-(L base)) +
        ∑ i : Fin n, MvPolynomial.C (L (Pi.single i 1)) * f i := by
  unfold affineLinearFormPoly
  rw [map_add, map_sum]
  congr 1
  · rw [MvPolynomial.aeval_C]
    rfl
  · refine Finset.sum_congr rfl ?_
    intro i _hi
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    rfl

/-- The coordinate polynomials of the lift and the restriction compose to the
identity substitution. -/
theorem aeval_pointAtCoordPoly_ambientCoordPoly (U : RS97KFlat F d k) (j : Fin k) :
    MvPolynomial.aeval (fun i : Fin d => pointAtCoordPoly U i)
        (ambientCoordPoly U j) =
      (MvPolynomial.X j : MvPolynomial (Fin k) F) := by
  classical
  set L : (Fin d → F) →ₗ[F] F := (LinearMap.proj j).comp (coordRetraction U) with hL
  rw [ambientCoordPoly, aeval_affineLinearFormPoly]
  have hpoint : ∀ i : Fin d,
      pointAtCoordPoly U i =
        MvPolynomial.C (CarrierAffFlat.rep U i) +
          ∑ w : Fin k,
            MvPolynomial.C ((coordLinearEquiv U (Pi.single w 1) : Fin d → F) i) *
              MvPolynomial.X w := by
    intro i
    unfold pointAtCoordPoly
    congr 1
    rw [show affineLinearFormPoly ((LinearMap.proj i).comp (coordInclusion U)) 0 =
        MvPolynomial.aeval (fun w : Fin k => (MvPolynomial.X w : MvPolynomial (Fin k) F))
          (affineLinearFormPoly ((LinearMap.proj i).comp (coordInclusion U)) 0) by
      rw [show (fun w : Fin k => (MvPolynomial.X w : MvPolynomial (Fin k) F)) =
          MvPolynomial.X from rfl]
      rw [MvPolynomial.aeval_X_left]
      rfl]
    rw [aeval_affineLinearFormPoly]
    rw [show ((LinearMap.proj i).comp (coordInclusion U)) (0 : Fin k → F) = 0 by
      simp]
    simp only [neg_zero, MvPolynomial.C_0, zero_add]
    rfl
  calc
    MvPolynomial.C (-(L (CarrierAffFlat.rep U))) +
        ∑ i : Fin d, MvPolynomial.C (L (Pi.single i 1)) * pointAtCoordPoly U i =
        MvPolynomial.C (-(L (CarrierAffFlat.rep U))) +
          (∑ i : Fin d, MvPolynomial.C (L (Pi.single i 1) * CarrierAffFlat.rep U i) +
            ∑ w : Fin k,
              MvPolynomial.C
                (∑ i : Fin d,
                  L (Pi.single i 1) *
                    (coordLinearEquiv U (Pi.single w 1) : Fin d → F) i) *
                MvPolynomial.X w) := by
          congr 1
          rw [show (∑ i : Fin d, MvPolynomial.C (L (Pi.single i 1)) * pointAtCoordPoly U i) =
              ∑ i : Fin d,
                (MvPolynomial.C (L (Pi.single i 1) * CarrierAffFlat.rep U i) +
                  ∑ w : Fin k,
                    MvPolynomial.C
                      (L (Pi.single i 1) *
                        (coordLinearEquiv U (Pi.single w 1) : Fin d → F) i) *
                      MvPolynomial.X w) from
            Finset.sum_congr rfl (fun i _hi => by
              rw [hpoint i, mul_add, Finset.mul_sum, MvPolynomial.C_mul]
              congr 1
              refine Finset.sum_congr rfl (fun w _hk => by
                rw [← mul_assoc, MvPolynomial.C_mul]))]
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun w _hk => ?_)
          rw [← Finset.sum_mul, ← map_sum]
    _ = (MvPolynomial.X j : MvPolynomial (Fin k) F) := by
          have hconst :
              -(L (CarrierAffFlat.rep U)) +
                  ∑ i : Fin d, L (Pi.single i 1) * CarrierAffFlat.rep U i = 0 := by
            have hcoords := linearMap_apply_eq_sum_coords L (CarrierAffFlat.rep U)
            have hswap :
                (∑ i : Fin d, L (Pi.single i 1) * CarrierAffFlat.rep U i) =
                  ∑ i : Fin d, CarrierAffFlat.rep U i * L (Pi.single i 1) :=
              Finset.sum_congr rfl (fun i _hi => mul_comm _ _)
            rw [hswap, ← hcoords]
            ring
          have hlin : ∀ w : Fin k,
              (∑ i : Fin d,
                L (Pi.single i 1) *
                  (coordLinearEquiv U (Pi.single w 1) : Fin d → F) i) =
                if w = j then 1 else 0 := by
            intro w
            have hcoords :=
              linearMap_apply_eq_sum_coords L
                ((coordLinearEquiv U (Pi.single w 1) : Fin d → F))
            have hswap :
                (∑ i : Fin d,
                    L (Pi.single i 1) *
                      (coordLinearEquiv U (Pi.single w 1) : Fin d → F) i) =
                  ∑ i : Fin d,
                    (coordLinearEquiv U (Pi.single w 1) : Fin d → F) i *
                      L (Pi.single i 1) :=
              Finset.sum_congr rfl (fun i _hi => mul_comm _ _)
            rw [hswap, ← hcoords, hL]
            have hretr :
                coordRetraction U ((coordLinearEquiv U (Pi.single w 1) : Fin d → F)) =
                  Pi.single w 1 :=
              coordRetraction_coordLinearEquiv U (Pi.single w 1)
            rw [LinearMap.comp_apply, hretr]
            by_cases hkj : w = j <;> simp [hkj, LinearMap.proj_apply]
          rw [← map_sum, ← add_assoc, ← MvPolynomial.C_add, hconst,
            MvPolynomial.C_0, zero_add]
          rw [show (∑ w : Fin k,
              MvPolynomial.C
                (∑ i : Fin d,
                  L (Pi.single i 1) *
                    (coordLinearEquiv U (Pi.single w 1) : Fin d → F) i) *
                MvPolynomial.X w) =
              ∑ w : Fin k,
                MvPolynomial.C (if w = j then (1 : F) else 0) * MvPolynomial.X w from
            Finset.sum_congr rfl (fun w _hk => by rw [hlin w])]
          rw [Finset.sum_eq_single j]
          · simp
          · intro w _hk hkj
            simp [hkj]
          · intro hj
            exact absurd (Finset.mem_univ j) hj

/-- **Round-trip: restricting the lift recovers the slice encoding.** -/
theorem restrictEncodingToFlat_liftEncoding (U : RS97KFlat F d k) {r : ℕ}
    (g : RS97Encoding F k r) :
    restrictEncodingToFlat U (liftEncoding U g) = g := by
  apply Subtype.ext
  change MvPolynomial.aeval (fun i : Fin d => pointAtCoordPoly U i)
      (MvPolynomial.aeval (fun j : Fin k => ambientCoordPoly U j)
        (g : MvPolynomial (Fin k) F)) =
    (g : MvPolynomial (Fin k) F)
  rw [MvPolynomial.comp_aeval_apply]
  rw [show (fun j : Fin k =>
      MvPolynomial.aeval (fun i : Fin d => pointAtCoordPoly U i)
        (ambientCoordPoly U j)) = MvPolynomial.X from
    funext (fun j => aeval_pointAtCoordPoly_ambientCoordPoly U j)]
  rw [MvPolynomial.aeval_X_left]
  rfl

/-- Two encodings explaining the same table entry agree at every plane point. -/
theorem eval_eq_on_plane_of_restrictsTo
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    {P : RS97PlaneSet F d} {G G' : RS97Encoding F d r}
    (hG : P.restrictsTo T G) (hG' : P.restrictsTo T G')
    {x : Fin d → F} (hx : x ∈ P.1) :
    MvPolynomial.eval x (G : MvPolynomial (Fin d) F) =
      MvPolynomial.eval x (G' : MvPolynomial (Fin d) F) := by
  rw [← P.chart_points] at hx
  obtain ⟨st, rfl⟩ := (AffPlane.mem_points _ x).mp hx
  rw [hG st, hG' st]

/--
**Global labels restrict to recharted slice labels.**

If an ambient encoding explains the ambient table entry of a contained plane,
its k-flat restriction explains the corresponding recharted slice table
entry.  This lets the `d = 3` theorems apply to the slice shadows of
candidate global labels.
-/
theorem restrictsTo_rechart_of_global (U : RS97KFlat F d k)
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) (P : ContainedPlaneSet U)
    {G : RS97Encoding F d r}
    (hG : P.1.restrictsTo T G) :
    (containedLocalPlane U P).restrictsTo
      (rechartTableToKFlat U T r hTdeg) (restrictEncodingToFlat U G) := by
  intro su
  set Q : RS97PlaneSet F k := containedLocalPlane U P with hQ
  set a : Fin k → F := (Q.chart : AffPlane F k).pointAt su with ha
  have haQ : a ∈ Q.1 := by
    rw [← Q.chart_points]
    exact (AffPlane.mem_points _ a).mpr ⟨su, rfl⟩
  have hxP : pointAt U a ∈ P.1.1 := by
    have hpoints := localPlaneSet_points_eq_pullback U P.1 P.2
    have haQ' : a ∈ (localPlaneSet U P.1 P.2).1 := haQ
    rw [hpoints] at haQ'
    simpa [pullbackPlanePoints] using haQ'
  have hPP : pushforwardPlaneSet U Q = P.1 := by
    rw [hQ]
    exact pushforwardPlaneSet_localPlaneSet U P.1 P.2
  set Gc : RS97Encoding F d r :=
    ambientPlaneSetLocalExtension hTdeg (pushforwardPlaneSet U Q) with hGc
  have hGcrestrict : P.1.restrictsTo T Gc := by
    rw [hGc, ← hPP] at *
    exact hPP ▸ ambientPlaneSetLocalExtension_restrictsTo hTdeg (pushforwardPlaneSet U Q)
  have hrechart :
      MvPolynomial.eval su (rechartTableToKFlat U T r hTdeg Q) =
        MvPolynomial.eval (pointAt U a) (Gc : MvPolynomial (Fin d) F) := by
    unfold rechartTableToKFlat
    rw [eval_restrictToPlanePolynomial, pushforwardChart_pointAt]
  calc
    MvPolynomial.eval a ((restrictEncodingToFlat U G : RS97Encoding F k r) :
        MvPolynomial (Fin k) F) =
        MvPolynomial.eval (pointAt U a) (G : MvPolynomial (Fin d) F) :=
      eval_restrictEncodingToFlat U G a
    _ = MvPolynomial.eval (pointAt U a) (Gc : MvPolynomial (Fin d) F) :=
      eval_eq_on_plane_of_restrictsTo hG hGcrestrict hxP
    _ = MvPolynomial.eval su (rechartTableToKFlat U T r hTdeg Q) :=
      hrechart.symm


end RS97KFlat

end

end
end PCP.RazSafra
