import PCP.MRLowDegree.Section8.Carrier.PolynomialView
import PCP.MRLowDegree.DimensionInduction.GoingUp.Conversion
import PCP.MRLowDegree.Degree.LinearSubstitution
import PCP.MRLowDegree.Section4.Uniformity

/-!
# Chart changes between equal-carrier hyperplanes, and the per-carrier going-up decoder

In Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*, the
going-up decoder is attached to affine hyperplanes, not to their coordinate charts: Claim 9.1.2
produces, for each affine hyperplane `s` in `S^k_{k+1}`, one polynomial that agrees with the
ambient point function `A` on `s`, and `A'(s)` depends only on `s` (its *carrier*, the point
set), never on the chart used to address it.

In the formalization a local decoder of a represented index (`Claim2.localDecoder` of a
represented restriction) lives in the chart of one representation `i`, so two representations
of the same carrier give different chart polynomials. This module builds the per-carrier
object of the paper: for each carrier vertex `V` we choose one representative `r`, take its
degree-`≤ d` decoder `decoderOf V`, and express that single decoder in every chart of the same
carrier by the affine *chart change* between equal-carrier frames. The resulting
`PolynomialView` is same-carrier consistent by
`sameCarrierConsistent_representedLocalPolynomial`.

## Main results

* `carrierChartChange_nonempty`: two represented hyperplanes with the same affine carrier are
  related by an affine change of coordinates `x ↦ coord_r (point_t x)`, whose coordinate
  functions have degree `≤ 1`.
* `SubfieldAffineFlat.lowDegreeAgreementProb_pull_eq`, `agreement_pull_relative_eq`: the chart
  change preserves low-degree agreement with the ambient word.
* `SubfieldAffineFlat.ambientLift`: the lift of a chart polynomial to an ambient polynomial of no
  larger degree.
* `goingUpCarrierLocalPolynomial` and
  `goingUpCarrierLocalPolynomial_sameCarrierConsistent`: the per-carrier decoder family and its
  same-carrier consistency.
-/

namespace PCP.MRLowDegree
open Probability
section
open DHK
open PlowDimFixedCoreSection8CarrierVertex

noncomputable section

variable {K F : Type*} [Fintype K] [Field K] [Field F] [Algebra K F]
variable [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {k : ℕ}

/--
Affine chart change between two represented `k`-flats with equal affine carrier.

`poly j` is a polynomial of total degree `≤ 1` computing the `r`-coordinate `j` of the carrier
point that chart `t` addresses at coordinate `x`.
-/
structure CarrierChartChange
    (r t : SubfieldAffineFlat K F k (k + 1)) (hcarr : r.carrier = t.carrier) where
  poly : Fin k → MvPolynomial (Fin k) F
  poly_degree_le : ∀ j, (poly j).totalDegree ≤ 1
  poly_eval : ∀ (x : Fin k → F) (j : Fin k),
    MvPolynomial.eval x (poly j) =
      r.coordinateEquivCarrier.symm
        ⟨t.point x, by rw [hcarr]; exact t.point_mem_carrier x⟩ j

namespace CarrierChartChange

variable {r t : SubfieldAffineFlat K F k (k + 1)} {hcarr : r.carrier = t.carrier}

/-- Pull a decoder on flat `r` to the chart of `t` by the affine chart change. -/
def pull (cc : CarrierChartChange r t hcarr) (decoder : MvPolynomial (Fin k) F) :
    MvPolynomial (Fin k) F :=
  MvPolynomial.aeval cc.poly decoder

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Affine chart change does not increase the total degree of a decoder. -/
theorem pull_totalDegree_le (cc : CarrierChartChange r t hcarr)
    (decoder : MvPolynomial (Fin k) F) {d : ℕ} (hdec : decoder.totalDegree ≤ d) :
    (cc.pull decoder).totalDegree ≤ d :=
  le_trans
    (totalDegree_aeval_le_of_totalDegree_le_one cc.poly cc.poly_degree_le decoder) hdec

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The chart-`t` realization evaluates the decoder at the `r`-coordinate of the
shared carrier point. -/
theorem pull_eval (cc : CarrierChartChange r t hcarr)
    (decoder : MvPolynomial (Fin k) F) (x : Fin k → F) :
    MvPolynomial.eval x (cc.pull decoder) =
      MvPolynomial.eval
        (r.coordinateEquivCarrier.symm
          ⟨t.point x, by rw [hcarr]; exact t.point_mem_carrier x⟩)
        decoder := by
  unfold pull
  rw [show MvPolynomial.eval x (MvPolynomial.aeval cc.poly decoder)
        = MvPolynomial.eval (fun j => MvPolynomial.eval x (cc.poly j)) decoder by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left (MvPolynomial.eval x)]
      congr 1; ext1 a; simp]
  have hcoord :
      (fun j => MvPolynomial.eval x (cc.poly j))
        = (r.coordinateEquivCarrier.symm
            ⟨t.point x, by rw [hcarr]; exact t.point_mem_carrier x⟩ : Fin k → F) := by
    funext j; exact cc.poly_eval x j
  rw [hcoord]

end CarrierChartChange

/-! ## Affine chart change between equal-carrier frames

The geometric content of the per-carrier going-up decoder: two represented
frames `r`, `t` of one affine carrier are related by an invertible affine
recoordinatization of `F^k`.  We build the coordinate map
`chartMap r t : x ↦ coord_r (t.point x)` explicitly from the `r`-direction
coordinates of the base shift and of `t`'s direction frame, prove it is affine
(its `r`-direction equals the carrier displacement `(t.base - r.base) + Dₜ x`),
and read off its degree-`≤ 1` coordinate polynomials.  These lemmas are general
in the ambient dimension `m`. -/

namespace SubfieldAffineFlat

open MvPolynomial Probability

variable {m : ℕ}

/-- The `r`-direction coordinate vector of a vector lying in `r`'s direction
carrier (unique by `directionVector_eq_iff`). -/
def dirCoord (r : SubfieldAffineFlat K F k m) {v : Fin m → F}
    (hv : v ∈ r.directionCarrier) : Fin k → F := Classical.choose hv

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
theorem dirCoord_spec (r : SubfieldAffineFlat K F k m) {v : Fin m → F}
    (hv : v ∈ r.directionCarrier) : r.directionVector (dirCoord r hv) = v :=
  Classical.choose_spec hv

/-- `directionVector` packaged as an `F`-linear map (for `map_sum`/`map_smul`). -/
def dirVecₗ (s : SubfieldAffineFlat K F k m) : (Fin k → F) →ₗ[F] (Fin m → F) where
  toFun := s.directionVector
  map_add' := s.directionVector_add
  map_smul' c a := by simpa using s.directionVector_smul c a

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
@[simp] theorem dirVecₗ_apply (s : SubfieldAffineFlat K F k m) (a : Fin k → F) :
    dirVecₗ s a = s.directionVector a := rfl

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The base shift between two equal-carrier frames lies in `r`'s direction
carrier. -/
theorem baseShift_mem (r t : SubfieldAffineFlat K F k m) (hcarr : r.carrier = t.carrier) :
    t.base - r.base ∈ r.directionCarrier :=
  r.sub_mem_directionCarrier_of_mem_carrier
    (by rw [hcarr]; exact t.base_mem_carrier) r.base_mem_carrier

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Each `t`-direction basis vector lies in `r`'s direction carrier when the two
carriers agree (equal carriers ⟹ equal direction submodules). -/
theorem tdir_mem (r t : SubfieldAffineFlat K F k m) (hcarr : r.carrier = t.carrier)
    (j' : Fin k) : t.directionVector (Pi.single j' 1) ∈ r.directionCarrier := by
  have hdirF : r.directionFSubmodule = t.directionFSubmodule :=
    directionFSubmodule_eq_of_carrier_eq r t hcarr
  have hmem : t.directionVector (Pi.single j' (1 : F)) ∈ t.directionCarrier := ⟨_, rfl⟩
  rw [directionCarrier_eq_coe_directionFSubmodule] at hmem ⊢
  rw [hdirF]; exact hmem

/-- The affine chart-change coordinate map `x ↦ coord_r (t.point x)` built from
the `r`-direction coordinates of the base shift and of `t`'s direction frame. -/
def chartMap (r t : SubfieldAffineFlat K F k m) (hcarr : r.carrier = t.carrier)
    (x : Fin k → F) : Fin k → F :=
  dirCoord r (baseShift_mem r t hcarr) +
    ∑ j' : Fin k, x j' • dirCoord r (tdir_mem r t hcarr j')

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Standard-basis decomposition of a coordinate vector. -/
theorem coords_eq_sum_single (x : Fin k → F) :
    x = ∑ j', x j' • (Pi.single j' (1 : F)) := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j' _ hj'; rw [Pi.single_eq_of_ne (Ne.symm hj')]; ring
  · intro h; exact absurd (Finset.mem_univ i) h

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The chart map is affine: its `r`-direction is the carrier displacement of
`t.point x`. -/
theorem chartMap_dir (r t : SubfieldAffineFlat K F k m) (hcarr : r.carrier = t.carrier)
    (x : Fin k → F) :
    r.directionVector (chartMap r t hcarr x) = (t.base - r.base) + t.directionVector x := by
  unfold chartMap
  rw [directionVector_add]
  congr 1
  · exact dirCoord_spec r _
  · have hsum : r.directionVector (∑ j' : Fin k, x j' • dirCoord r (tdir_mem r t hcarr j'))
        = ∑ j' : Fin k, x j' • t.directionVector (Pi.single j' (1 : F)) := by
      rw [show r.directionVector (∑ j' : Fin k, x j' • dirCoord r (tdir_mem r t hcarr j'))
            = dirVecₗ r (∑ j' : Fin k, x j' • dirCoord r (tdir_mem r t hcarr j')) from rfl,
          map_sum]
      exact Finset.sum_congr rfl
        (fun j' _ => by rw [map_smul, dirVecₗ_apply, dirCoord_spec r])
    rw [hsum]
    have hx : t.directionVector x = ∑ j' : Fin k, x j' • t.directionVector (Pi.single j' (1 : F)) := by
      conv_lhs => rw [coords_eq_sum_single x]
      rw [show t.directionVector (∑ j', x j' • Pi.single j' (1 : F))
            = dirVecₗ t (∑ j', x j' • Pi.single j' (1 : F)) from rfl, map_sum]
      exact Finset.sum_congr rfl (fun j' _ => by rw [map_smul, dirVecₗ_apply])
    rw [hx]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The chart map computes the `r`-coordinate of the carrier point `t.point x`. -/
theorem chartMap_eq_coord (r t : SubfieldAffineFlat K F k m) (hcarr : r.carrier = t.carrier)
    (x : Fin k → F) :
    chartMap r t hcarr x =
      r.coordinateEquivCarrier.symm ⟨t.point x, by rw [hcarr]; exact t.point_mem_carrier x⟩ := by
  apply r.point_injective
  have hrhs : r.point (r.coordinateEquivCarrier.symm
      ⟨t.point x, by rw [hcarr]; exact t.point_mem_carrier x⟩) = t.point x :=
    congrArg Subtype.val (r.coordinateEquivCarrier.apply_symm_apply
      ⟨t.point x, by rw [hcarr]; exact t.point_mem_carrier x⟩)
  rw [hrhs]
  have hkey : r.point (chartMap r t hcarr x) - r.base = t.point x - r.base := by
    rw [point_sub_base, chartMap_dir]; rw [point]; abel
  linear_combination (norm := abel) hkey

/-- The degree-`≤ 1` coordinate polynomials of the affine chart change
`x ↦ coord_r (t.point x)`. -/
def chartChangePoly (r t : SubfieldAffineFlat K F k m) (hcarr : r.carrier = t.carrier)
    (j : Fin k) : MvPolynomial (Fin k) F :=
  C (dirCoord r (baseShift_mem r t hcarr) j) +
    ∑ j' : Fin k, C (dirCoord r (tdir_mem r t hcarr j') j) * X j'

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
theorem chartChangePoly_degree_le (r t : SubfieldAffineFlat K F k m)
    (hcarr : r.carrier = t.carrier) (j : Fin k) :
    (chartChangePoly r t hcarr j).totalDegree ≤ 1 := by
  unfold chartChangePoly
  apply le_trans (totalDegree_add _ _)
  apply max_le
  · simp
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro j' _
    apply le_trans (totalDegree_mul _ _); simp

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
theorem chartChangePoly_eval (r t : SubfieldAffineFlat K F k m)
    (hcarr : r.carrier = t.carrier) (x : Fin k → F) (j : Fin k) :
    MvPolynomial.eval x (chartChangePoly r t hcarr j) =
      r.coordinateEquivCarrier.symm
        ⟨t.point x, by rw [hcarr]; exact t.point_mem_carrier x⟩ j := by
  rw [← chartMap_eq_coord r t hcarr x]
  unfold chartChangePoly chartMap
  simp only [map_add, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_mul, MvPolynomial.eval_X]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j' _; ring

/-! ### Reparametrization invariance of point agreement

The chart map `chartMap r t : x ↦ coord_r (t.point x)` is a bijection of `F^k`
(its inverse is `chartMap t r`), and `r.point (chartMap r t x) = t.point x`.
Hence the affine chart change is *measure preserving*: the low-degree agreement
of a decoder is the same whether read in frame `r` or pulled to frame `t`.  This
is the §7.1 geometry: both agreement probabilities are the uniform
agreement of `B` and the carrier value over the shared finite carrier. -/

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The chart map carries chart-`t` coordinates to the chart-`r` coordinate of
the same carrier point. -/
theorem point_chartMap (r t : SubfieldAffineFlat K F k m) (hcarr : r.carrier = t.carrier)
    (x : Fin k → F) : r.point (chartMap r t hcarr x) = t.point x := by
  rw [chartMap_eq_coord r t hcarr x]
  exact congrArg Subtype.val (r.coordinateEquivCarrier.apply_symm_apply _)

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The opposite chart map inverts the chart map: `chartMap t r ∘ chartMap r t = id`. -/
theorem chartMap_chartMap (r t : SubfieldAffineFlat K F k m) (hcarr : r.carrier = t.carrier)
    (x : Fin k → F) : chartMap t r hcarr.symm (chartMap r t hcarr x) = x := by
  apply t.point_injective
  rw [point_chartMap t r hcarr.symm (chartMap r t hcarr x), point_chartMap r t hcarr x]

/-- The affine chart change as an equivalence of coordinate spaces `F^k ≃ F^k`. -/
def chartEquiv (r t : SubfieldAffineFlat K F k m) (hcarr : r.carrier = t.carrier) :
    (Fin k → F) ≃ (Fin k → F) where
  toFun := chartMap r t hcarr
  invFun := chartMap t r hcarr.symm
  left_inv x := chartMap_chartMap r t hcarr x
  right_inv y := chartMap_chartMap t r hcarr.symm y

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Evaluating the affine pullback `aeval chartChange decoder` at `x` is
`decoder` evaluated at the chart-changed point `chartMap r t x`. -/
theorem eval_aeval_chartChangePoly (r t : SubfieldAffineFlat K F k m)
    (hcarr : r.carrier = t.carrier) (decoder : MvPolynomial (Fin k) F) (x : Fin k → F) :
    MvPolynomial.eval x (MvPolynomial.aeval (chartChangePoly r t hcarr) decoder) =
      MvPolynomial.eval (chartMap r t hcarr x) decoder := by
  rw [show MvPolynomial.eval x (MvPolynomial.aeval (chartChangePoly r t hcarr) decoder)
        = MvPolynomial.eval (fun j => MvPolynomial.eval x (chartChangePoly r t hcarr j)) decoder by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left (MvPolynomial.eval x)]
      congr 1; ext1 a; simp]
  apply congrArg (fun pt : Fin k → F => MvPolynomial.eval pt decoder)
  funext j
  rw [chartChangePoly_eval r t hcarr x j, ← chartMap_eq_coord r t hcarr x]

omit [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- Chart invariance of low-degree agreement.  Pulling a
decoder from frame `r` to frame `t` of the same carrier preserves its
agreement probability with the ambient word `B`: both sides are the uniform
agreement over the shared finite carrier. -/
theorem lowDegreeAgreementProb_pull_eq (r t : SubfieldAffineFlat K F k m)
    (hcarr : r.carrier = t.carrier) (B : (Fin m → F) → F) (decoder : MvPolynomial (Fin k) F) :
    Codes.ReedMuller.lowDegreeAgreementProb (fun x : Fin k → F => B (t.point x))
        (MvPolynomial.aeval (chartChangePoly r t hcarr) decoder) =
      Codes.ReedMuller.lowDegreeAgreementProb (fun y : Fin k → F => B (r.point y)) decoder := by
  unfold Codes.ReedMuller.lowDegreeAgreementProb
  refine (eventProb_equiv (chartEquiv r t hcarr).symm _ _ ?_).symm
  intro y
  show (B (r.point y) = MvPolynomial.eval y decoder) ↔
    (B (t.point ((chartEquiv r t hcarr).symm y)) =
      MvPolynomial.eval ((chartEquiv r t hcarr).symm y)
        (MvPolynomial.aeval (chartChangePoly r t hcarr) decoder))
  have hx : ((chartEquiv r t hcarr).symm y) = chartMap t r hcarr.symm y := rfl
  rw [hx, eval_aeval_chartChangePoly r t hcarr decoder (chartMap t r hcarr.symm y),
    chartMap_chartMap t r hcarr.symm y, point_chartMap t r hcarr.symm y]

/-! ### Coordinate-faithfulness of `relative`

The affine embedding `s.relative · : x ↦ s.point (·.point x)` is injective, so
the chart change between two equal-carrier sub-frames `r`, `t` of `s` is the
*same* coordinate map whether computed for `r, t` themselves or for their images
`s.relative r`, `s.relative t`.  This lets the `(k+1)`-frame chart change of the
per-carrier decoder be read as the ambient `m`-frame chart change used by the
restricted-flat point agreement. -/

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Equal sub-frame carriers give equal images under `s.relative`. -/
theorem relative_carrier_eq_of_carrier_eq {k' : ℕ} (s : SubfieldAffineFlat K F k m)
    (r t : SubfieldAffineFlat K F k' k) (hcarr : r.carrier = t.carrier) :
    (s.relative r).carrier = (s.relative t).carrier := by
  rw [SubfieldAffineFlat.relative_carrier_eq_image,
    SubfieldAffineFlat.relative_carrier_eq_image, hcarr]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The chart change of the images `s.relative r`, `s.relative t` is the chart
change of `r`, `t`. -/
theorem chartMap_relative {k' : ℕ} (s : SubfieldAffineFlat K F k m)
    (r t : SubfieldAffineFlat K F k' k) (hcarr : r.carrier = t.carrier) (x : Fin k' → F) :
    chartMap (s.relative r) (s.relative t)
        (relative_carrier_eq_of_carrier_eq s r t hcarr) x = chartMap r t hcarr x := by
  apply (s.relative r).point_injective
  rw [point_chartMap (s.relative r) (s.relative t) _ x,
    SubfieldAffineFlat.relative_point, SubfieldAffineFlat.relative_point]
  congr 1
  rw [point_chartMap r t hcarr x]

/-! ### Subfield direction-frame change between equal-carrier flats

Two equal-carrier represented frames have the same `F`-direction submodule, so
each `K`-direction of `t` lies in `r`'s `F`-direction span; by the
scalar-extension closure (`exists_subfield_coords_of_embedded_mem_directionCarrier`)
its `r`-coordinates are `K`-rational.  This gives a `K`-direction frame change
`dirChange r t`, an equivalence of `K`-directions with
`r.liftDirection (dirChange r t u) = t.liftDirection u`. -/

omit [Fintype K] [DecidableEq F] [Fintype Fˣ] [Fintype F] in
/-- Each `t`-`K`-direction lifts into `r`'s `F`-direction carrier (equal
carriers ⟹ equal direction submodules). -/
theorem liftDir_mem_directionCarrier {m : ℕ} (r t : SubfieldAffineFlat K F k m)
    (hcarr : r.carrier = t.carrier) (u : PCP.MRLowDegree.ReedMuller.ManifoldDirection K k) :
    embeddedSubfieldVector (K := K) (F := F) (t.liftDirection u) ∈ r.directionCarrier := by
  rw [embeddedSubfieldVector_liftDirection]
  have hdirF : r.directionFSubmodule = t.directionFSubmodule :=
    directionFSubmodule_eq_of_carrier_eq r t hcarr
  have hmem : t.directionVector (fun i => algebraMap K F (u i)) ∈ t.directionCarrier := ⟨_, rfl⟩
  rw [directionCarrier_eq_coe_directionFSubmodule] at hmem ⊢
  rw [hdirF]; exact hmem

omit [Fintype K] [DecidableEq F] [Fintype Fˣ] [Fintype F] in
/-- `K`-rationality of the direction-frame change: there is a `K`-direction whose
`r`-lift equals the `t`-lift of `u`. -/
theorem exists_liftDir_eq {m : ℕ} (r t : SubfieldAffineFlat K F k m)
    (hcarr : r.carrier = t.carrier) (u : PCP.MRLowDegree.ReedMuller.ManifoldDirection K k) :
    ∃ u' : PCP.MRLowDegree.ReedMuller.ManifoldDirection K k, r.liftDirection u' = t.liftDirection u := by
  obtain ⟨c, hc⟩ := r.exists_subfield_coords_of_embedded_mem_directionCarrier
    (liftDir_mem_directionCarrier r t hcarr u)
  exact ⟨c, (embeddedSubfieldVector_injective (K := K) (F := F)) (by
    rw [embeddedSubfieldVector_liftDirection r c, ← hc, embeddedSubfieldVector_liftDirection t u])⟩

/-- The `K`-direction frame change between two equal-carrier flats. -/
def dirChange {m : ℕ} (r t : SubfieldAffineFlat K F k m) (hcarr : r.carrier = t.carrier)
    (u : PCP.MRLowDegree.ReedMuller.ManifoldDirection K k) : PCP.MRLowDegree.ReedMuller.ManifoldDirection K k :=
  Classical.choose (exists_liftDir_eq r t hcarr u)

omit [Fintype K] [DecidableEq F] [Fintype Fˣ] [Fintype F] in
theorem dirChange_spec {m : ℕ} (r t : SubfieldAffineFlat K F k m) (hcarr : r.carrier = t.carrier)
    (u : PCP.MRLowDegree.ReedMuller.ManifoldDirection K k) :
    r.liftDirection (dirChange r t hcarr u) = t.liftDirection u :=
  Classical.choose_spec (exists_liftDir_eq r t hcarr u)

omit [Fintype K] [DecidableEq F] [Fintype Fˣ] [Fintype F] in
theorem dirChange_dirChange {m : ℕ} (r t : SubfieldAffineFlat K F k m)
    (hcarr : r.carrier = t.carrier) (u : PCP.MRLowDegree.ReedMuller.ManifoldDirection K k) :
    dirChange t r hcarr.symm (dirChange r t hcarr u) = u := by
  apply t.liftDirection_injective
  rw [dirChange_spec t r hcarr.symm (dirChange r t hcarr u), dirChange_spec r t hcarr u]

/-- The `K`-direction frame change as an equivalence. -/
def dirChangeEquiv {m : ℕ} (r t : SubfieldAffineFlat K F k m) (hcarr : r.carrier = t.carrier) :
    PCP.MRLowDegree.ReedMuller.ManifoldDirection K k ≃ PCP.MRLowDegree.ReedMuller.ManifoldDirection K k where
  toFun := dirChange r t hcarr
  invFun := dirChange t r hcarr.symm
  left_inv u := dirChange_dirChange r t hcarr u
  right_inv u := dirChange_dirChange t r hcarr.symm u

/-! ### Ambient lift of a chart polynomial (§7.3 chart-to-ambient retraction)

The chart embedding `point : F^k → F^m` of a represented flat is an injective
affine map, so its direction map `directionVector` (`F`-linear, injective by
`directionVector_eq_iff`) has an `F`-linear left inverse `dirRetract`
(`LinearMap.exists_leftInverse_of_injective`).  From it we read off, for each
chart coordinate `j`, a degree-`≤ 1` *ambient* polynomial `ambientCoordPoly s j`
computing that chart coordinate from the ambient point, and lift any chart
decoder `P` to an ambient polynomial `ambientLift s P` of no larger degree with
`eval (point x) (ambientLift s P) = eval x P`.  This is the chart-to-ambient
inverse of `plowDimRepresentedHyperplanePullbackPolynomial`, the
interpolation lift the §7.3 frame extraction requires (Prop 3.2 transverse frame
+ Lagrange interpolation). -/

/-- An `F`-linear left inverse of `directionVector` (exists since `directionVector`
is `F`-linear and injective). -/
noncomputable def dirRetract (s : SubfieldAffineFlat K F k m) :
    (Fin m → F) →ₗ[F] (Fin k → F) :=
  Classical.choose (LinearMap.exists_leftInverse_of_injective (dirVecₗ s) (by
    rw [LinearMap.ker_eq_bot]; intro a b h; exact (s.directionVector_eq_iff a b).1 h))

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- `dirRetract` is a left inverse of `directionVector`. -/
theorem dirRetract_directionVector (s : SubfieldAffineFlat K F k m) (a : Fin k → F) :
    dirRetract s (s.directionVector a) = a := by
  have hspec := Classical.choose_spec (LinearMap.exists_leftInverse_of_injective (dirVecₗ s) (by
    rw [LinearMap.ker_eq_bot]; intro a b h; exact (s.directionVector_eq_iff a b).1 h))
  have := LinearMap.congr_fun hspec a
  simpa [dirRetract, dirVecₗ] using this

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Pointwise standard-basis expansion of the linear retract. -/
theorem dirRetract_apply (s : SubfieldAffineFlat K F k m) (y : Fin m → F) (j : Fin k) :
    dirRetract s y j = ∑ a : Fin m, dirRetract s (Pi.single a 1) j * y a := by
  conv_lhs => rw [show y = ∑ a : Fin m, y a • (Pi.single a (1:F)) from coords_eq_sum_single y]
  rw [map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl; intro a _; ring

/-- Degree-`≤ 1` ambient polynomial computing chart coordinate `j` from the
ambient point. -/
noncomputable def ambientCoordPoly (s : SubfieldAffineFlat K F k m) (j : Fin k) :
    MvPolynomial (Fin m) F :=
  (∑ a : Fin m, C (dirRetract s (Pi.single a 1) j) * X a) - C (dirRetract s s.base j)

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
theorem ambientCoordPoly_degree_le (s : SubfieldAffineFlat K F k m) (j : Fin k) :
    (ambientCoordPoly s j).totalDegree ≤ 1 := by
  unfold ambientCoordPoly
  apply le_trans (MvPolynomial.totalDegree_sub _ _)
  apply max_le
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro a _; apply le_trans (totalDegree_mul _ _)
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The ambient coordinate polynomial reads off the chart coordinate at every
chart point. -/
theorem ambientCoordPoly_eval (s : SubfieldAffineFlat K F k m) (x : Fin k → F) (j : Fin k) :
    MvPolynomial.eval (s.point x) (ambientCoordPoly s j) = x j := by
  unfold ambientCoordPoly
  simp only [map_sub, map_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [← dirRetract_apply s (s.point x) j]
  rw [point, map_add, Pi.add_apply, dirRetract_directionVector]
  ring

/-- The ambient lift of a chart polynomial, substituting each chart variable by
its degree-`≤ 1` ambient retraction polynomial. -/
noncomputable def ambientLift (s : SubfieldAffineFlat K F k m) (P : MvPolynomial (Fin k) F) :
    MvPolynomial (Fin m) F :=
  MvPolynomial.aeval (ambientCoordPoly s) P

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
theorem ambientLift_totalDegree_le (s : SubfieldAffineFlat K F k m)
    (P : MvPolynomial (Fin k) F) : (ambientLift s P).totalDegree ≤ P.totalDegree :=
  totalDegree_aeval_le_of_totalDegree_le_one (ambientCoordPoly s)
    (ambientCoordPoly_degree_le s) P

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Evaluating the ambient lift at a chart point reproduces the chart polynomial:
`eval (point x) (ambientLift s P) = eval x P`. -/
theorem ambientLift_eval_point (s : SubfieldAffineFlat K F k m)
    (P : MvPolynomial (Fin k) F) (x : Fin k → F) :
    MvPolynomial.eval (s.point x) (ambientLift s P) = MvPolynomial.eval x P := by
  unfold ambientLift
  rw [show MvPolynomial.eval (s.point x) (MvPolynomial.aeval (ambientCoordPoly s) P)
        = MvPolynomial.eval (fun j => MvPolynomial.eval (s.point x) (ambientCoordPoly s j)) P by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left (MvPolynomial.eval (s.point x))]
      congr 1; ext1 a; simp]
  apply congrArg (fun pt : Fin k → F => MvPolynomial.eval pt P)
  funext j; exact ambientCoordPoly_eval s x j

end SubfieldAffineFlat

/-! ## Plane-point sample reparametrization between equal-carrier flats

The base chart change `chartEquiv` and the two direction changes `dirChangeEquiv`
assemble into a measure-preserving bijection of plane-point samples that lifts
identically into the ambient space, so the pulled-back plane-vs-point acceptance
masses of two equal-carrier frames coincide. -/

/-- Plane-point sample reparametrization between two equal-carrier flats. -/
def sampleChangeEquiv {m : ℕ} (r t : SubfieldAffineFlat K F k m) (hcarr : r.carrier = t.carrier) :
    PlowDimPlanePointSample K F k ≃ PlowDimPlanePointSample K F k :=
  (SubfieldAffineFlat.chartEquiv r t hcarr).prodCongr
    ((SubfieldAffineFlat.dirChangeEquiv r t hcarr).prodCongr
      (SubfieldAffineFlat.dirChangeEquiv r t hcarr))

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The sample reparametrization lifts identically into the ambient space:
`r.liftPlanePointSample (sampleChangeEquiv r t sample) = t.liftPlanePointSample sample`. -/
theorem liftPlanePointSample_sampleChange {m : ℕ} (r t : SubfieldAffineFlat K F k m)
    (hcarr : r.carrier = t.carrier) (sample : PlowDimPlanePointSample K F k) :
    r.liftPlanePointSample (sampleChangeEquiv r t hcarr sample) =
      t.liftPlanePointSample sample := by
  obtain ⟨x, u, v⟩ := sample
  simp only [SubfieldAffineFlat.liftPlanePointSample, sampleChangeEquiv,
    Equiv.prodCongr_apply, Prod.map]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact SubfieldAffineFlat.point_chartMap r t hcarr x
  · exact SubfieldAffineFlat.dirChange_spec r t hcarr u
  · exact SubfieldAffineFlat.dirChange_spec r t hcarr v

omit [DecidableEq F] [Fintype Fˣ] in
/--
Equal-carrier chart change: two represented hyperplanes with the same affine carrier are related
by an affine chart change.

For equal-carrier frames `r`, `t`, the maps `r.point` and `t.point` are two affine
parametrizations of the same finite affine subspace, so the composite
`x ↦ coord_r (t.point x)` is an invertible affine map `F^k → F^k`, whose coordinate functions
are polynomials of degree `≤ 1` (`SubfieldAffineFlat.chartChangePoly`).
-/
theorem carrierChartChange_nonempty
    (i j : PlowDimRepresentedHyperplaneIndex K F k)
    (hcarr :
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier =
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).carrier) :
    Nonempty
      (CarrierChartChange
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i)
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j) hcarr) := by
  exact ⟨{
    poly := SubfieldAffineFlat.chartChangePoly _ _ hcarr
    poly_degree_le := SubfieldAffineFlat.chartChangePoly_degree_le _ _ hcarr
    poly_eval := SubfieldAffineFlat.chartChangePoly_eval _ _ hcarr }⟩

/-- The chosen affine chart change from a carrier vertex's representative to one
of its charts `i`. -/
def carrierChartChangeToIndex
    (V : PlowDimFixedCoreSection8CarrierVertex K F k)
    (i : PlowDimRepresentedHyperplaneIndex K F k)
    (hi : (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier = V.1) :
    CarrierChartChange
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
        (representative (K := K) (F := F) (k := k) V))
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i)
      (by rw [carrier_representative, hi]) :=
  Classical.choice
    (carrierChartChange_nonempty _ _ (by rw [carrier_representative, hi]))

/-! ## Agreement invariance of a pulled decoder

The pulled decoder `cc.pull decoder` (frame `t`) and the original `decoder`
(frame `r`) have the same low-degree agreement with any composed ambient word
`B ∘ s.point`: the chart change `chartEquiv r t` is a measure-preserving
bijection of `F^k` with `r.point (chartMap r t x) = t.point x`, so the agreement
event is carried bijectively.  This is the plane-table invariance of the paper
(§9.1, Claim 9.1.2): the going-up oracle value `A'(s)` depends only on
the carrier, never on the chart used to address it. -/

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Evaluating the pulled decoder at `x` is `decoder` at the chart-changed point
`chartMap r t x`. -/
theorem eval_pull_eq_chartMap {r t : SubfieldAffineFlat K F k (k + 1)}
    {hcarr : r.carrier = t.carrier} (cc : CarrierChartChange r t hcarr)
    (decoder : MvPolynomial (Fin k) F) (x : Fin k → F) :
    MvPolynomial.eval x (cc.pull decoder) =
      MvPolynomial.eval (SubfieldAffineFlat.chartMap r t hcarr x) decoder := by
  rw [cc.pull_eval decoder x, ← SubfieldAffineFlat.chartMap_eq_coord r t hcarr x]

omit [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- Agreement invariance of the pulled decoder.  Pulling
`decoder` from frame `r` to frame `t` of the same carrier preserves the
low-degree agreement with any ambient word composed through `s.point`. -/
theorem agreement_pull_relative_eq {m : ℕ} (s : SubfieldAffineFlat K F (k + 1) m)
    {r t : SubfieldAffineFlat K F k (k + 1)} {hcarr : r.carrier = t.carrier}
    (cc : CarrierChartChange r t hcarr) (B : (Fin m → F) → F)
    (decoder : MvPolynomial (Fin k) F) :
    Codes.ReedMuller.lowDegreeAgreementProb
        (fun x : Fin k → F => B (s.point (t.point x))) (cc.pull decoder) =
      Codes.ReedMuller.lowDegreeAgreementProb
        (fun y : Fin k → F => B (s.point (r.point y))) decoder := by
  unfold Codes.ReedMuller.lowDegreeAgreementProb
  refine (eventProb_equiv (SubfieldAffineFlat.chartEquiv r t hcarr).symm _ _ ?_).symm
  intro y
  show (B (s.point (r.point y)) = MvPolynomial.eval y decoder) ↔
    (B (s.point (t.point ((SubfieldAffineFlat.chartEquiv r t hcarr).symm y))) =
      MvPolynomial.eval ((SubfieldAffineFlat.chartEquiv r t hcarr).symm y) (cc.pull decoder))
  have hx : ((SubfieldAffineFlat.chartEquiv r t hcarr).symm y) =
      SubfieldAffineFlat.chartMap t r hcarr.symm y := rfl
  rw [hx, eval_pull_eq_chartMap cc decoder (SubfieldAffineFlat.chartMap t r hcarr.symm y),
    SubfieldAffineFlat.chartMap_chartMap t r hcarr.symm y,
    SubfieldAffineFlat.point_chartMap t r hcarr.symm y]

open PCP.MRLowDegree.ReedMuller
open Classical in
/--
The per-carrier value of a family of representative decoders: at a point `z` of the carrier of
`V`, the decoder `decoderOf V` evaluated at the coordinates of `z` in the representative chart;
`0` off the carrier.
-/
def representativeAmbientValue
    (decoderOf : PlowDimFixedCoreSection8CarrierVertex K F k → MvPolynomial (Fin k) F)
    (V : PlowDimFixedCoreSection8CarrierVertex K F k)
    (z : ManifoldAmbient F (k + 1)) : F :=
  let r := representative (K := K) (F := F) (k := k) V
  if hz : z ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) r).carrier then
    MvPolynomial.eval
      ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) r).coordinateEquivCarrier.symm
        ⟨z, hz⟩)
      (decoderOf V)
  else 0

/--
The per-carrier ambient `PolynomialView` of a representative-decoder family.

For each carrier vertex `V`, the single representative decoder `decoderOf V` is
expressed in every chart of `V` by the affine chart change; the carrier value is
its representative-chart reading.  By construction the resulting represented
family is same-carrier consistent.
-/
def goingUpCarrierView
    (d : ℕ)
    (decoderOf : PlowDimFixedCoreSection8CarrierVertex K F k → MvPolynomial (Fin k) F)
    (hdeg : ∀ V, (decoderOf V).totalDegree ≤ d)
    (V : PlowDimFixedCoreSection8CarrierVertex K F k) :
    PlowDimFixedCoreSection8CarrierVertex.PolynomialView (K := K) (F := F) (k := k) V d where
  value := representativeAmbientValue (K := K) (F := F) (k := k) decoderOf V
  polynomial i hi := (carrierChartChangeToIndex (K := K) (F := F) (k := k) V i hi).pull (decoderOf V)
  totalDegree_le i hi :=
    (carrierChartChangeToIndex V i hi).pull_totalDegree_le (decoderOf V) (hdeg V)
  eval_polynomial i hi x := by
    rw [CarrierChartChange.pull_eval]
    show MvPolynomial.eval _ (decoderOf V) =
      representativeAmbientValue (K := K) (F := F) (k := k) decoderOf V _
    have hmem :
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).point x ∈
          (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
            (representative (K := K) (F := F) (k := k) V)).carrier := by
      rw [carrier_representative, ← hi]
      exact (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).point_mem_carrier x
    rw [representativeAmbientValue, dite_eq_left hmem]

/-- The represented-index decoder family induced by the per-carrier ambient view. -/
def goingUpCarrierLocalPolynomial
    (d : ℕ)
    (decoderOf : PlowDimFixedCoreSection8CarrierVertex K F k → MvPolynomial (Fin k) F)
    (hdeg : ∀ V, (decoderOf V).totalDegree ≤ d) :
    PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F :=
  PlowDimFixedCoreSection8CarrierVertex.representedLocalPolynomial
    (K := K) (F := F) (k := k) d
    (goingUpCarrierView (K := K) (F := F) (k := k) d decoderOf hdeg)

omit [DecidableEq F] [Fintype Fˣ] in
/-- Every polynomial of the per-carrier going-up decoder family has total degree at most `d`. -/
theorem goingUpCarrierLocalPolynomial_totalDegree_le
    (d : ℕ)
    (decoderOf : PlowDimFixedCoreSection8CarrierVertex K F k → MvPolynomial (Fin k) F)
    (hdeg : ∀ V, (decoderOf V).totalDegree ≤ d)
    (i : PlowDimRepresentedHyperplaneIndex K F k) :
    (goingUpCarrierLocalPolynomial (K := K) (F := F) (k := k) d decoderOf hdeg i).totalDegree ≤ d :=
  PlowDimFixedCoreSection8CarrierVertex.representedLocalPolynomial_totalDegree_le
    (K := K) (F := F) (k := k) d _ i

omit [DecidableEq F] [Fintype Fˣ] in
/--
The per-carrier going-up decoder family is same-carrier consistent.

The family is the represented form of polynomial views indexed by carriers, so consistency is
`sameCarrierConsistent_representedLocalPolynomial`; no separate well-definedness argument is
needed.
-/
theorem goingUpCarrierLocalPolynomial_sameCarrierConsistent
    (d : ℕ)
    (decoderOf : PlowDimFixedCoreSection8CarrierVertex K F k → MvPolynomial (Fin k) F)
    (hdeg : ∀ V, (decoderOf V).totalDegree ≤ d) :
    Section8.DistinctNonedge.sameCarrierConsistent
      (K := K) (F := F) (k := k)
      (goingUpCarrierLocalPolynomial (K := K) (F := F) (k := k) d decoderOf hdeg) :=
  PlowDimFixedCoreSection8CarrierVertex.sameCarrierConsistent_representedLocalPolynomial
    (K := K) (F := F) (k := k) d
    (goingUpCarrierView (K := K) (F := F) (k := k) d decoderOf hdeg)

end

end
end PCP.MRLowDegree
