import PCP.RazSafra.ThreeFlat.Bootstrap

/-!
# Ambient lifts of slice encodings along three-flat coordinates

Part of the formalization of Raz–Safra (RS97), "A Sub-Constant Error-Probability Low-Degree
Test, and a Sub-Constant Error-Probability PCP Characterization of NP". To pass from the
`d = 3` case of Theorem 10 to general `d`, local degree-`≤ r` encodings on `F^3`, obtained by
applying the `d = 3` theorem on a three-flat `U` of `F^d`, are converted into degree-`≤ r`
encodings on `F^d` that explain the original table entries. This file provides that
conversion and its inverse:

* `coordRetraction U`: a chosen linear retraction of `F^d` onto the three-flat
  coordinates, splitting `coordLinearEquiv U`;
* `ambientCoordPoly U j`: the degree-`≤ 1` polynomial on `F^d` computing the `j`-th
  three-flat coordinate of `x - rep U`;
* `liftEncoding U g`: the lift of a slice encoding to `F^d`, agreeing with `g` at every point
  of `U.carrier`;
* `liftEncoding_restrictsTo`: if a slice encoding explains the recharted slice table entry of
  a contained plane, its lift explains the original table entry;
* `restrictEncodingToFlat U G`: an encoding on `F^d` read in the three-flat coordinates, with
  `restrictEncodingToFlat_liftEncoding` (restricting a lift gives back the slice encoding) and
  `restrictsTo_rechart_of_global` (restrictions of global labels explain the recharted slice
  table).

The lift depends on the chosen retraction away from `U`; only its values on `U.carrier` are
canonical. In particular, lifts from different three-flats cannot be compared through
equality on `F^d` off their flats.
-/

namespace PCP.RazSafra
section

open scoped BigOperators
open Grassmann.Affine

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {d : ℕ}

namespace RS97ThreeFlat

/-- A chosen linear complement of the direction of a three-flat. -/
noncomputable def dirComplement (U : RS97ThreeFlat F d) : Submodule F (Fin d → F) :=
  Classical.choose (Submodule.exists_isCompl U.dir.carrier)

theorem isCompl_dirComplement (U : RS97ThreeFlat F d) :
    IsCompl U.dir.carrier (dirComplement U) :=
  Classical.choose_spec (Submodule.exists_isCompl U.dir.carrier)

/--
A chosen linear retraction of the ambient space onto the three-flat
coordinates: project along the chosen complement, then read coordinates
through `coordLinearEquiv`.
-/
noncomputable def coordRetraction (U : RS97ThreeFlat F d) :
    (Fin d → F) →ₗ[F] (Fin 3 → F) :=
  ((coordLinearEquiv U).symm.toLinearMap).comp
    (Submodule.projectionOnto U.dir.carrier (dirComplement U)
      (isCompl_dirComplement U))

/-- The retraction splits the coordinate chart. -/
@[simp]
theorem coordRetraction_coordLinearEquiv (U : RS97ThreeFlat F d) (a : Fin 3 → F) :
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

/-- The retraction recovers the coordinate of a three-flat point. -/
@[simp]
theorem coordRetraction_pointAt_sub_rep (U : RS97ThreeFlat F d) (a : Fin 3 → F) :
    coordRetraction U (pointAt U a - CarrierAffFlat.rep U) = a := by
  have hsub : pointAt U a - CarrierAffFlat.rep U =
      (coordLinearEquiv U a : Fin d → F) := by
    unfold pointAt
    abel
  rw [hsub, coordRetraction_coordLinearEquiv]

/-- Degree-`≤ 1` ambient polynomial computing the `j`-th three-flat coordinate. -/
noncomputable def ambientCoordPoly (U : RS97ThreeFlat F d) (j : Fin 3) :
    MvPolynomial (Fin d) F :=
  affineLinearFormPoly ((LinearMap.proj j).comp (coordRetraction U))
    (CarrierAffFlat.rep U)

theorem ambientCoordPoly_totalDegree_le_one (U : RS97ThreeFlat F d) (j : Fin 3) :
    (ambientCoordPoly U j).totalDegree ≤ 1 :=
  affineLinearFormPoly_totalDegree_le_one _ _

theorem eval_ambientCoordPoly (U : RS97ThreeFlat F d) (j : Fin 3) (x : Fin d → F) :
    MvPolynomial.eval x (ambientCoordPoly U j) =
      coordRetraction U (x - CarrierAffFlat.rep U) j := by
  unfold ambientCoordPoly
  rw [affineLinearFormPoly_eval]
  rfl

@[simp]
theorem eval_ambientCoordPoly_pointAt (U : RS97ThreeFlat F d) (j : Fin 3)
    (a : Fin 3 → F) :
    MvPolynomial.eval (pointAt U a) (ambientCoordPoly U j) = a j := by
  rw [eval_ambientCoordPoly, coordRetraction_pointAt_sub_rep]

/--
Lift a slice encoding on `F^3` to an ambient encoding on `F^d` through the
three-flat coordinate polynomials.
-/
noncomputable def liftEncoding (U : RS97ThreeFlat F d) {r : ℕ}
    (g : RS97Encoding F 3 r) : RS97Encoding F d r :=
  ⟨MvPolynomial.aeval (fun j : Fin 3 => ambientCoordPoly U j)
      (g : MvPolynomial (Fin 3) F),
    (mvPolynomial_totalDegree_aeval_le_of_totalDegree_le_one
      (g : MvPolynomial (Fin 3) F) _
      (fun j => ambientCoordPoly_totalDegree_le_one U j)).trans g.property⟩

theorem eval_liftEncoding (U : RS97ThreeFlat F d) {r : ℕ}
    (g : RS97Encoding F 3 r) (x : Fin d → F) :
    MvPolynomial.eval x ((liftEncoding U g : RS97Encoding F d r) :
        MvPolynomial (Fin d) F) =
      MvPolynomial.eval (coordRetraction U (x - CarrierAffFlat.rep U))
        (g : MvPolynomial (Fin 3) F) := by
  change MvPolynomial.eval x
      (MvPolynomial.aeval (fun j : Fin 3 => ambientCoordPoly U j)
        (g : MvPolynomial (Fin 3) F)) = _
  rw [show MvPolynomial.eval x
      (MvPolynomial.aeval (fun j : Fin 3 => ambientCoordPoly U j)
        (g : MvPolynomial (Fin 3) F)) =
      MvPolynomial.eval
        (fun j : Fin 3 => MvPolynomial.eval x (ambientCoordPoly U j))
        (g : MvPolynomial (Fin 3) F) by
        rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left (MvPolynomial.eval x)]
        congr 1
        ext j
        simp]
  apply congrArg (fun point : Fin 3 → F =>
    MvPolynomial.eval point (g : MvPolynomial (Fin 3) F))
  funext j
  rw [eval_ambientCoordPoly]

/-- The ambient lift agrees with the slice encoding at three-flat points. -/
@[simp]
theorem eval_liftEncoding_pointAt (U : RS97ThreeFlat F d) {r : ℕ}
    (g : RS97Encoding F 3 r) (a : Fin 3 → F) :
    MvPolynomial.eval (pointAt U a) ((liftEncoding U g : RS97Encoding F d r) :
        MvPolynomial (Fin d) F) =
      MvPolynomial.eval a (g : MvPolynomial (Fin 3) F) := by
  rw [eval_liftEncoding, coordRetraction_pointAt_sub_rep]

/-- The ambient lift agrees with the slice encoding at every carrier point. -/
theorem eval_liftEncoding_of_mem_carrier (U : RS97ThreeFlat F d) {r : ℕ}
    (g : RS97Encoding F 3 r) {x : Fin d → F} (hx : x ∈ U.carrier) :
    MvPolynomial.eval x ((liftEncoding U g : RS97Encoding F d r) :
        MvPolynomial (Fin d) F) =
      MvPolynomial.eval (pointCoord U x hx) (g : MvPolynomial (Fin 3) F) := by
  conv_lhs => rw [← pointAt_pointCoord U hx]
  exact eval_liftEncoding_pointAt U g (pointCoord U x hx)

/--
**Lifted slice labels restrict to the original table.**

If a slice encoding explains the recharted slice table entry of a contained plane, its lift
explains the original table entry `T P` of that plane. This converts the output of the `d = 3`
theorem on a slice into labels of the table on `F^d`.
-/
theorem liftEncoding_restrictsTo (U : RS97ThreeFlat F d)
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) (P : ContainedPlaneSet U)
    {g : RS97Encoding F 3 r}
    (hg : (containedLocalPlane U P).restrictsTo
      (rechartTableToThreeFlat U T r hTdeg) g) :
    P.1.restrictsTo T (liftEncoding U g) := by
  intro st
  set Q : RS97PlaneSet F 3 := containedLocalPlane U P with hQ
  have hxP : (P.1.chart : AffPlane F d).pointAt st ∈ P.1.1 :=
    chart_pointAt_mem_plane P.1 st
  have hxU : (P.1.chart : AffPlane F d).pointAt st ∈ U.carrier := P.2 _ hxP
  set x : Fin d → F := (P.1.chart : AffPlane F d).pointAt st with hx
  set a : Fin 3 → F := pointCoord U x hxU with ha
  have hax : pointAt U a = x := pointAt_pointCoord U hxU
  have haQ : a ∈ Q.1 := by
    have hpoints := localPlaneSet_points_eq_pullback U P.1 P.2
    rw [hQ]
    change a ∈ (localPlaneSet U P.1 P.2).1
    rw [hpoints]
    simp only [pullbackPlanePoints, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hax]
    exact hxP
  obtain ⟨su, hsu⟩ : ∃ su : Fin 2 → F, (Q.chart : AffPlane F 3).pointAt su = a := by
    have hmem : a ∈ (Q.chart : AffPlane F 3).points := by
      rw [Q.chart_points]
      exact haQ
    exact (AffPlane.mem_points _ a).mp hmem
  have hPP : pushforwardPlaneSet U Q = P.1 := by
    rw [hQ]
    exact pushforwardPlaneSet_localPlaneSet U P.1 P.2
  set G : RS97Encoding F d r :=
    ambientPlaneSetLocalExtension hTdeg (pushforwardPlaneSet U Q) with hG
  have hrechart :
      MvPolynomial.eval su (rechartTableToThreeFlat U T r hTdeg Q) =
        MvPolynomial.eval (pointAt U ((Q.chart : AffPlane F 3).pointAt su))
          (G : MvPolynomial (Fin d) F) := by
    unfold rechartTableToThreeFlat
    rw [eval_restrictToPlanePolynomial, pushforwardChart_pointAt]
  have hgsu := hg su
  have hGrestrict : P.1.restrictsTo T G := by
    rw [hG, ← hPP] at *
    exact hPP ▸ ambientPlaneSetLocalExtension_restrictsTo hTdeg (pushforwardPlaneSet U Q)
  calc
    MvPolynomial.eval x ((liftEncoding U g : RS97Encoding F d r) :
        MvPolynomial (Fin d) F) =
        MvPolynomial.eval a (g : MvPolynomial (Fin 3) F) := by
          rw [← hax]
          exact eval_liftEncoding_pointAt U g a
    _ = MvPolynomial.eval ((Q.chart : AffPlane F 3).pointAt su)
          (g : MvPolynomial (Fin 3) F) := by rw [hsu]
    _ = MvPolynomial.eval su (rechartTableToThreeFlat U T r hTdeg Q) := hgsu
    _ = MvPolynomial.eval (pointAt U ((Q.chart : AffPlane F 3).pointAt su))
          (G : MvPolynomial (Fin d) F) := hrechart
    _ = MvPolynomial.eval x (G : MvPolynomial (Fin d) F) := by rw [hsu, hax]
    _ = MvPolynomial.eval st (T P.1) := hGrestrict st

/-!
### Canonical restriction of ambient encodings to a three-flat

The reverse direction of the lift: read an encoding on `F^d` in the chosen three-flat
coordinates. This lets the `d = 3` theorems apply to the restrictions of candidate global
labels to a three-flat.
-/

/-- The ambient inclusion of three-flat coordinates, as a linear map. -/
noncomputable def coordInclusion (U : RS97ThreeFlat F d) :
    (Fin 3 → F) →ₗ[F] (Fin d → F) :=
  (U.dir.carrier.subtype).comp (coordLinearEquiv U).toLinearMap

@[simp]
theorem coordInclusion_apply (U : RS97ThreeFlat F d) (a : Fin 3 → F) :
    coordInclusion U a = (coordLinearEquiv U a : Fin d → F) :=
  rfl

/-- Degree-`≤ 1` local polynomial computing the `i`-th ambient coordinate of a
three-flat point. -/
noncomputable def pointAtCoordPoly (U : RS97ThreeFlat F d) (i : Fin d) :
    MvPolynomial (Fin 3) F :=
  MvPolynomial.C (CarrierAffFlat.rep U i) +
    affineLinearFormPoly ((LinearMap.proj i).comp (coordInclusion U)) 0

theorem pointAtCoordPoly_totalDegree_le_one (U : RS97ThreeFlat F d) (i : Fin d) :
    (pointAtCoordPoly U i).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le _
  · exact affineLinearFormPoly_totalDegree_le_one _ _

@[simp]
theorem eval_pointAtCoordPoly (U : RS97ThreeFlat F d) (i : Fin d) (a : Fin 3 → F) :
    MvPolynomial.eval a (pointAtCoordPoly U i) = pointAt U a i := by
  unfold pointAtCoordPoly
  rw [map_add, MvPolynomial.eval_C, affineLinearFormPoly_eval, sub_zero]
  rfl

/-- Restrict an ambient encoding to the three-flat coordinates. -/
noncomputable def restrictEncodingToFlat (U : RS97ThreeFlat F d) {r : ℕ}
    (G : RS97Encoding F d r) : RS97Encoding F 3 r :=
  ⟨MvPolynomial.aeval (fun i : Fin d => pointAtCoordPoly U i)
      (G : MvPolynomial (Fin d) F),
    (mvPolynomial_totalDegree_aeval_le_of_totalDegree_le_one
      (G : MvPolynomial (Fin d) F) _
      (fun i => pointAtCoordPoly_totalDegree_le_one U i)).trans G.property⟩

theorem eval_restrictEncodingToFlat (U : RS97ThreeFlat F d) {r : ℕ}
    (G : RS97Encoding F d r) (a : Fin 3 → F) :
    MvPolynomial.eval a ((restrictEncodingToFlat U G : RS97Encoding F 3 r) :
        MvPolynomial (Fin 3) F) =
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
theorem aeval_pointAtCoordPoly_ambientCoordPoly (U : RS97ThreeFlat F d) (j : Fin 3) :
    MvPolynomial.aeval (fun i : Fin d => pointAtCoordPoly U i)
        (ambientCoordPoly U j) =
      (MvPolynomial.X j : MvPolynomial (Fin 3) F) := by
  classical
  set L : (Fin d → F) →ₗ[F] F := (LinearMap.proj j).comp (coordRetraction U) with hL
  rw [ambientCoordPoly, aeval_affineLinearFormPoly]
  have hpoint : ∀ i : Fin d,
      pointAtCoordPoly U i =
        MvPolynomial.C (CarrierAffFlat.rep U i) +
          ∑ k : Fin 3,
            MvPolynomial.C ((coordLinearEquiv U (Pi.single k 1) : Fin d → F) i) *
              MvPolynomial.X k := by
    intro i
    unfold pointAtCoordPoly
    congr 1
    rw [show affineLinearFormPoly ((LinearMap.proj i).comp (coordInclusion U)) 0 =
        MvPolynomial.aeval (fun k : Fin 3 => (MvPolynomial.X k : MvPolynomial (Fin 3) F))
          (affineLinearFormPoly ((LinearMap.proj i).comp (coordInclusion U)) 0) by
      rw [show (fun k : Fin 3 => (MvPolynomial.X k : MvPolynomial (Fin 3) F)) =
          MvPolynomial.X from rfl]
      rw [MvPolynomial.aeval_X_left]
      rfl]
    rw [aeval_affineLinearFormPoly]
    rw [show ((LinearMap.proj i).comp (coordInclusion U)) (0 : Fin 3 → F) = 0 by
      simp]
    simp only [neg_zero, MvPolynomial.C_0, zero_add]
    rfl
  calc
    MvPolynomial.C (-(L (CarrierAffFlat.rep U))) +
        ∑ i : Fin d, MvPolynomial.C (L (Pi.single i 1)) * pointAtCoordPoly U i =
        MvPolynomial.C (-(L (CarrierAffFlat.rep U))) +
          (∑ i : Fin d, MvPolynomial.C (L (Pi.single i 1) * CarrierAffFlat.rep U i) +
            ∑ k : Fin 3,
              MvPolynomial.C
                (∑ i : Fin d,
                  L (Pi.single i 1) *
                    (coordLinearEquiv U (Pi.single k 1) : Fin d → F) i) *
                MvPolynomial.X k) := by
          congr 1
          rw [show (∑ i : Fin d, MvPolynomial.C (L (Pi.single i 1)) * pointAtCoordPoly U i) =
              ∑ i : Fin d,
                (MvPolynomial.C (L (Pi.single i 1) * CarrierAffFlat.rep U i) +
                  ∑ k : Fin 3,
                    MvPolynomial.C
                      (L (Pi.single i 1) *
                        (coordLinearEquiv U (Pi.single k 1) : Fin d → F) i) *
                      MvPolynomial.X k) from
            Finset.sum_congr rfl (fun i _hi => by
              rw [hpoint i, mul_add, Finset.mul_sum, MvPolynomial.C_mul]
              congr 1
              refine Finset.sum_congr rfl (fun k _hk => by
                rw [← mul_assoc, MvPolynomial.C_mul]))]
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun k _hk => ?_)
          rw [← Finset.sum_mul, ← map_sum]
    _ = (MvPolynomial.X j : MvPolynomial (Fin 3) F) := by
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
          have hlin : ∀ k : Fin 3,
              (∑ i : Fin d,
                L (Pi.single i 1) *
                  (coordLinearEquiv U (Pi.single k 1) : Fin d → F) i) =
                if k = j then 1 else 0 := by
            intro k
            have hcoords :=
              linearMap_apply_eq_sum_coords L
                ((coordLinearEquiv U (Pi.single k 1) : Fin d → F))
            have hswap :
                (∑ i : Fin d,
                    L (Pi.single i 1) *
                      (coordLinearEquiv U (Pi.single k 1) : Fin d → F) i) =
                  ∑ i : Fin d,
                    (coordLinearEquiv U (Pi.single k 1) : Fin d → F) i *
                      L (Pi.single i 1) :=
              Finset.sum_congr rfl (fun i _hi => mul_comm _ _)
            rw [hswap, ← hcoords, hL]
            have hretr :
                coordRetraction U ((coordLinearEquiv U (Pi.single k 1) : Fin d → F)) =
                  Pi.single k 1 :=
              coordRetraction_coordLinearEquiv U (Pi.single k 1)
            rw [LinearMap.comp_apply, hretr]
            by_cases hkj : k = j <;> simp [hkj, LinearMap.proj_apply]
          rw [← map_sum, ← add_assoc, ← MvPolynomial.C_add, hconst,
            MvPolynomial.C_0, zero_add]
          rw [show (∑ k : Fin 3,
              MvPolynomial.C
                (∑ i : Fin d,
                  L (Pi.single i 1) *
                    (coordLinearEquiv U (Pi.single k 1) : Fin d → F) i) *
                MvPolynomial.X k) =
              ∑ k : Fin 3,
                MvPolynomial.C (if k = j then (1 : F) else 0) * MvPolynomial.X k from
            Finset.sum_congr rfl (fun k _hk => by rw [hlin k])]
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _hk hkj
            simp [hkj]
          · intro hj
            exact absurd (Finset.mem_univ j) hj

/-- **Round-trip: restricting the lift recovers the slice encoding.** -/
theorem restrictEncodingToFlat_liftEncoding (U : RS97ThreeFlat F d) {r : ℕ}
    (g : RS97Encoding F 3 r) :
    restrictEncodingToFlat U (liftEncoding U g) = g := by
  apply Subtype.ext
  change MvPolynomial.aeval (fun i : Fin d => pointAtCoordPoly U i)
      (MvPolynomial.aeval (fun j : Fin 3 => ambientCoordPoly U j)
        (g : MvPolynomial (Fin 3) F)) =
    (g : MvPolynomial (Fin 3) F)
  rw [MvPolynomial.comp_aeval_apply]
  rw [show (fun j : Fin 3 =>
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

If an encoding on `F^d` explains the table entry of a contained plane, its three-flat
restriction explains the corresponding recharted slice table entry. This lets the `d = 3`
theorems apply to the restrictions of candidate global labels.
-/
theorem restrictsTo_rechart_of_global (U : RS97ThreeFlat F d)
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) (P : ContainedPlaneSet U)
    {G : RS97Encoding F d r}
    (hG : P.1.restrictsTo T G) :
    (containedLocalPlane U P).restrictsTo
      (rechartTableToThreeFlat U T r hTdeg) (restrictEncodingToFlat U G) := by
  intro su
  set Q : RS97PlaneSet F 3 := containedLocalPlane U P with hQ
  set a : Fin 3 → F := (Q.chart : AffPlane F 3).pointAt su with ha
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
      MvPolynomial.eval su (rechartTableToThreeFlat U T r hTdeg Q) =
        MvPolynomial.eval (pointAt U a) (Gc : MvPolynomial (Fin d) F) := by
    unfold rechartTableToThreeFlat
    rw [eval_restrictToPlanePolynomial, pushforwardChart_pointAt]
  calc
    MvPolynomial.eval a ((restrictEncodingToFlat U G : RS97Encoding F 3 r) :
        MvPolynomial (Fin 3) F) =
        MvPolynomial.eval (pointAt U a) (G : MvPolynomial (Fin d) F) :=
      eval_restrictEncodingToFlat U G a
    _ = MvPolynomial.eval (pointAt U a) (Gc : MvPolynomial (Fin d) F) :=
      eval_eq_on_plane_of_restrictsTo hG hGcrestrict hxP
    _ = MvPolynomial.eval su (rechartTableToThreeFlat U T r hTdeg Q) :=
      hrechart.symm

end RS97ThreeFlat

end

end
end PCP.RazSafra
