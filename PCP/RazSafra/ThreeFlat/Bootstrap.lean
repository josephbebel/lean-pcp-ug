import PCP.RazSafra.Theorem10Strong
import PCP.RazSafra.PlaneSetPlanePoint
import Grassmann.Affine.Flat.Carrier
import Probability.Average.Lemmas

/-!
# Three-flat geometry for the general-dimension case of RS97 Theorem 10

Raz–Safra (RS97, "A Sub-Constant Error-Probability Low-Degree Test, and a Sub-Constant
Error-Probability PCP Characterization of NP") obtain Theorem 10 in all dimensions from the
`d = 3` analysis: restrict the plane table on `F^d` to affine three-flats, apply the `d = 3`
theorem on each three-flat, and then stitch the local encodings together. This file supplies
the three-flat side of that argument.

* A three-flat `U` (`RS97ThreeFlat F d`, an affine flat with a unique representation as a
  direction and a coset) gets a chosen linear coordinate equivalence `coordLinearEquiv U` from
  `F^3` to its direction and a point map `pointAt U : F^3 → F^d`.
* Every plane of `F^d` (an `RS97PlaneSet F d`, a plane given by its point set) contained in
  `U` pulls back to a plane `localPlaneSet U P` of `F^3`, and planes of `F^3` push forward
  to planes in `U`; the two maps are inverse (`containedPlaneEquivLocal`).
* Two planes meeting in a line span a unique three-flat
  (`spanOfPlaneSetLineIntersection_eq_of_containsPlane`), so the sampler of line-intersecting
  plane pairs of `F^d` is a disjoint union over three-flats of copies of the `F^3` sampler
  (`globalLinePairEquivThreeFlatAmbientContained`), and the acceptance probability is the
  average over three-flats of the acceptance probabilities inside them
  (`rs97PlaneSetPairAcceptProb_eq_avg_containedAmbientPairAcceptProb`).
* The table is restricted to a three-flat either keeping the original chart polynomials
  (`restrictTableToThreeFlat`) or re-expressed in the local charts
  (`rechartTableToThreeFlat`), and the `d = 3` Theorem 10 is applied on each slice. The final
  result `exists_good_containedRechartSlice_of_global_accept_dimGe3` finds a three-flat whose
  local labeling has same-label probability at least `gamma - 8 * sqrt (alphaPlus r)`.
-/

namespace PCP.RazSafra
section

open scoped BigOperators
open Probability (eventProb)
open Grassmann.Affine Probability

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {d : ℕ}

/-- Affine three-flats of `F^d`, each represented uniquely as a three-dimensional direction
subspace together with a coset of it (`CarrierAffFlat`). -/
abbrev RS97ThreeFlat (F : Type*) [Field F] [Fintype F] [DecidableEq F] (d : ℕ) :=
  CarrierAffFlat F (Fin d → F) 3

/-! ### Geometry of the 3-flat spanned by a sampled plane pair -/

/--
If two independent affine planes intersect exactly in a line, their direction
spans are distinct.  Otherwise their point sets would agree, making the
intersection a whole plane rather than a line.
-/
theorem AffPlane.dirSpan_ne_of_lineIntersection_of_indep
    {p q : AffPlane F d} {ℓ : AffLine F d}
    (hp : p.Indep) (hline : p.lineIntersection q ℓ) :
    p.dirSpan ≠ q.dirSpan := by
  intro hspan
  have hpoints : p.points = q.points :=
    AffPlane.points_eq_of_lineIntersection_of_dirSpan_eq hline hspan
  have hq_iff_hp : ∀ x : Fin d → F, q.mem x ↔ p.mem x := by
    intro x
    constructor
    · intro hxq
      have hxq_points : x ∈ q.points := (AffPlane.mem_points q x).mpr hxq
      have hxp_points : x ∈ p.points := by
        rwa [hpoints]
      exact (AffPlane.mem_points p x).mp hxp_points
    · intro hxp
      have hxp_points : x ∈ p.points := (AffPlane.mem_points p x).mpr hxp
      have hxq_points : x ∈ q.points := by
        rwa [hpoints] at hxp_points
      exact (AffPlane.mem_points q x).mp hxq_points
  have hself : p.lineIntersection p ℓ := by
    refine ⟨hline.1, ?_⟩
    intro x
    constructor
    · intro hx
      exact ⟨(hline.2 x).mp hx |>.1, (hline.2 x).mp hx |>.1⟩
    · intro hx
      exact (hline.2 x).mpr ⟨hx.1, (hq_iff_hp x).mpr hx.2⟩
  exact AffPlane.not_intersectByLine_self_of_indep hp ⟨ℓ, hself⟩

/-- The direction of a line-intersection spans a rank-one subspace of both endpoint directions. -/
theorem AffPlane.finrank_inf_dirSpan_eq_one_of_lineIntersection_of_indep
    {p q : AffPlane F d} {ℓ : AffLine F d}
    (hp : p.Indep) (hq : q.Indep) (hline : p.lineIntersection q ℓ) :
    Module.finrank F (p.dirSpan ⊓ q.dirSpan : Submodule F (Fin d → F)) = 1 := by
  let s : Submodule F (Fin d → F) := p.dirSpan
  let t : Submodule F (Fin d → F) := q.dirSpan
  have hs : Module.finrank F s = 2 := p.dirSpan_finrank_eq_of_indep hp
  have ht : Module.finrank F t = 2 := q.dirSpan_finrank_eq_of_indep hq
  have hne : s ≠ t := AffPlane.dirSpan_ne_of_lineIntersection_of_indep hp hline
  have hdir_nonzero : ℓ.dir ≠ 0 := by
    intro hzero
    rcases hline.1 with ⟨i, hi⟩
    exact hi (congrFun hzero i)
  have hdir_inf : ℓ.dir ∈ (s ⊓ t : Submodule F (Fin d → F)) :=
    ⟨AffPlane.lineIntersection_line_dir_mem_left hline,
      AffPlane.lineIntersection_line_dir_mem_right hline⟩
  have hspan_le_inf : F ∙ ℓ.dir ≤ (s ⊓ t : Submodule F (Fin d → F)) := by
    exact Submodule.span_le.mpr (by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact hdir_inf)
  have hpos : 1 ≤ Module.finrank F (s ⊓ t : Submodule F (Fin d → F)) := by
    have hmono := Submodule.finrank_mono hspan_le_inf
    rw [finrank_span_singleton hdir_nonzero] at hmono
    exact hmono
  have hle_two : Module.finrank F (s ⊓ t : Submodule F (Fin d → F)) ≤ 2 := by
    have hmono := Submodule.finrank_mono (inf_le_left : s ⊓ t ≤ s)
    rwa [hs] at hmono
  have hne_two : Module.finrank F (s ⊓ t : Submodule F (Fin d → F)) ≠ 2 := by
    intro htwo
    have hinf_eq_s : (s ⊓ t : Submodule F (Fin d → F)) = s :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [htwo, hs])
    have hinf_eq_t : (s ⊓ t : Submodule F (Fin d → F)) = t :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [htwo, ht])
    exact hne (hinf_eq_s.symm.trans hinf_eq_t)
  let n : ℕ := Module.finrank F (s ⊓ t : Submodule F (Fin d → F))
  have hnpos : 1 ≤ n := hpos
  have hnle : n ≤ 2 := hle_two
  have hnne : n ≠ 2 := hne_two
  have hnlt : n < 2 := Nat.lt_of_le_of_ne hnle hnne
  have hn : n = 1 := by omega
  exact hn

/--
The direction spans of two independent planes that intersect exactly in a line
generate a three-dimensional direction subspace.
-/
theorem AffPlane.finrank_sup_dirSpan_eq_three_of_lineIntersection_of_indep
    {p q : AffPlane F d} {ℓ : AffLine F d}
    (hp : p.Indep) (hq : q.Indep) (hline : p.lineIntersection q ℓ) :
    Module.finrank F (p.dirSpan ⊔ q.dirSpan : Submodule F (Fin d → F)) = 3 := by
  let s : Submodule F (Fin d → F) := p.dirSpan
  let t : Submodule F (Fin d → F) := q.dirSpan
  have hs : Module.finrank F s = 2 := p.dirSpan_finrank_eq_of_indep hp
  have ht : Module.finrank F t = 2 := q.dirSpan_finrank_eq_of_indep hq
  have hinf : Module.finrank F (s ⊓ t : Submodule F (Fin d → F)) = 1 :=
    AffPlane.finrank_inf_dirSpan_eq_one_of_lineIntersection_of_indep hp hq hline
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (s := s) (t := t)
  have hsum :
      Module.finrank F (s ⊔ t : Submodule F (Fin d → F)) + 1 = 4 := by
    simpa [hs, ht, hinf] using hmod
  change Module.finrank F (s ⊔ t : Submodule F (Fin d → F)) = 3
  exact Nat.succ.inj (by simpa [Nat.succ_eq_add_one] using hsum)

omit [Fintype F] [DecidableEq F] in
/-- A plane's direction span lies in any submodule containing both chart directions. -/
theorem AffPlane.dirSpan_le_of_dir_mem {p : AffPlane F d}
    {W : Submodule F (Fin d → F)}
    (hdir1 : p.dir1 ∈ W) (hdir2 : p.dir2 ∈ W) :
    p.dirSpan ≤ W := by
  rw [AffPlane.dirSpan]
  exact Submodule.span_le.mpr (by
    intro v hv
    simp at hv
    rcases hv with rfl | rfl
    · exact hdir1
    · exact hdir2)

namespace RS97ThreeFlat

/-- A chosen linear coordinate chart from `F^3` to the direction of a three-flat. -/
noncomputable def coordLinearEquiv (U : RS97ThreeFlat F d) :
    (Fin 3 → F) ≃ₗ[F] U.dir.carrier :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_fin_fun, U.dir.finrank_eq])

/-- The ambient point of a three-flat with local coordinate `a : F^3`. -/
def pointAt (U : RS97ThreeFlat F d) (a : Fin 3 → F) : Fin d → F :=
  CarrierAffFlat.rep U + (coordLinearEquiv U a : Fin d → F)

/-- The coordinate point map lands in the carrier of the three-flat. -/
theorem pointAt_mem_carrier (U : RS97ThreeFlat F d) (a : Fin 3 → F) :
    pointAt U a ∈ U.carrier :=
  CarrierAffFlat.add_dir_mem_carrier (CarrierAffFlat.mk_rep U) (coordLinearEquiv U a).2

/-- The coordinate point map is injective. -/
theorem pointAt_injective (U : RS97ThreeFlat F d) :
    Function.Injective (pointAt U) := by
  intro a b hab
  have hcoord :
      (coordLinearEquiv U a : Fin d → F) = (coordLinearEquiv U b : Fin d → F) := by
    ext i
    have hi := congrFun hab i
    simp [pointAt, Pi.add_apply] at hi
    linear_combination hi
  apply (coordLinearEquiv U).injective
  exact Subtype.ext hcoord

/-- Local coordinate of an ambient point known to lie in the three-flat. -/
def pointCoord (U : RS97ThreeFlat F d) (x : Fin d → F) (hx : x ∈ U.carrier) :
    Fin 3 → F :=
  (coordLinearEquiv U).symm ((CarrierAffFlat.dirEquivPointSet U).symm ⟨x, hx⟩)

/-- The coordinate of a carrier point evaluates back to that point. -/
theorem pointAt_pointCoord (U : RS97ThreeFlat F d) {x : Fin d → F}
    (hx : x ∈ U.carrier) :
    pointAt U (pointCoord U x hx) = x := by
  have hpoint :=
    congrArg Subtype.val
      ((CarrierAffFlat.dirEquivPointSet U).apply_symm_apply ⟨x, hx⟩)
  change
    CarrierAffFlat.rep U +
        ((coordLinearEquiv U)
          ((coordLinearEquiv U).symm ((CarrierAffFlat.dirEquivPointSet U).symm ⟨x, hx⟩)) :
            Fin d → F) =
      x
  rw [LinearEquiv.apply_symm_apply]
  exact hpoint

/-- Local coordinate of an ambient direction vector known to lie in the direction. -/
def directionCoord (U : RS97ThreeFlat F d) (v : Fin d → F)
    (hv : v ∈ U.dir.carrier) : Fin 3 → F :=
  (coordLinearEquiv U).symm ⟨v, hv⟩

@[simp]
theorem coordLinearEquiv_directionCoord (U : RS97ThreeFlat F d)
    {v : Fin d → F} (hv : v ∈ U.dir.carrier) :
    (coordLinearEquiv U (directionCoord U v hv) : Fin d → F) = v := by
  change ((coordLinearEquiv U) ((coordLinearEquiv U).symm ⟨v, hv⟩) : Fin d → F) = v
  rw [LinearEquiv.apply_symm_apply]

/-- The plane `P` of `F^d` is contained in the three-flat `U`: every point of `P` lies in
`U.carrier`. -/
def ContainsPlane (U : RS97ThreeFlat F d) (P : RS97PlaneSet F d) : Prop :=
  ∀ x ∈ P.1, x ∈ U.carrier

theorem chart_pointAt_mem_plane (P : RS97PlaneSet F d) (st : Fin 2 → F) :
    (P.chart : AffPlane F d).pointAt st ∈ P.1 := by
  rw [← P.chart_points, AffPlane.mem_points]
  exact ⟨st, rfl⟩

theorem chart_base_mem_plane (P : RS97PlaneSet F d) :
    (P.chart : AffPlane F d).base ∈ P.1 := by
  rw [← P.chart_points, AffPlane.mem_points]
  refine ⟨0, ?_⟩
  ext i
  simp [AffPlane.pointAt]

/--
The affine three-flat spanned by two independent affine planes whose
intersection is exactly a line.  Its direction is the linear span
`p.dirSpan ⊔ q.dirSpan`, and the coset is represented by `p.base`.
-/
noncomputable def spanOfLineIntersection (p q : AffPlane F d) (ℓ : AffLine F d)
    (hp : p.Indep) (hq : q.Indep) (hline : p.lineIntersection q ℓ) :
    RS97ThreeFlat F d :=
  ⟨{
    carrier := p.dirSpan ⊔ q.dirSpan
    finrank_eq := AffPlane.finrank_sup_dirSpan_eq_three_of_lineIntersection_of_indep
      hp hq hline
  }, Submodule.Quotient.mk p.base⟩

/-- The left endpoint plane lies in the three-flat spanned by a line-intersecting pair. -/
theorem mem_spanOfLineIntersection_left (p q : AffPlane F d) (ℓ : AffLine F d)
    (hp : p.Indep) (hq : q.Indep) (hline : p.lineIntersection q ℓ)
    {x : Fin d → F} (hx : p.mem x) :
    x ∈ (spanOfLineIntersection p q ℓ hp hq hline).carrier := by
  change
    Submodule.Quotient.mk (p := p.dirSpan ⊔ q.dirSpan) x =
      Submodule.Quotient.mk (p := p.dirSpan ⊔ q.dirSpan) p.base
  rw [Submodule.Quotient.eq]
  exact (show p.dirSpan ≤ p.dirSpan ⊔ q.dirSpan from le_sup_left)
    (p.sub_mem_dirSpan_of_mem p.base_mem hx)

/-- The right endpoint plane lies in the three-flat spanned by a line-intersecting pair. -/
theorem mem_spanOfLineIntersection_right (p q : AffPlane F d) (ℓ : AffLine F d)
    (hp : p.Indep) (hq : q.Indep) (hline : p.lineIntersection q ℓ)
    {x : Fin d → F} (hx : q.mem x) :
    x ∈ (spanOfLineIntersection p q ℓ hp hq hline).carrier := by
  let y : Fin d → F := ℓ.pointAt 0
  have hyline : ℓ.mem y := ⟨0, rfl⟩
  have hyp : p.mem y := ((hline.2 y).mp hyline).1
  have hyq : q.mem y := ((hline.2 y).mp hyline).2
  have hq_base_sub : q.base - p.base ∈ p.dirSpan ⊔ q.dirSpan := by
    have hqpart : q.base - y ∈ q.dirSpan :=
      q.sub_mem_dirSpan_of_mem hyq q.base_mem
    have hppart : y - p.base ∈ p.dirSpan :=
      p.sub_mem_dirSpan_of_mem p.base_mem hyp
    have hsum :
        (q.base - y) + (y - p.base) ∈ p.dirSpan ⊔ q.dirSpan :=
      (p.dirSpan ⊔ q.dirSpan).add_mem
        ((show q.dirSpan ≤ p.dirSpan ⊔ q.dirSpan from le_sup_right) hqpart)
        ((show p.dirSpan ≤ p.dirSpan ⊔ q.dirSpan from le_sup_left) hppart)
    convert hsum using 1
    ext i
    simp [Pi.sub_apply, Pi.add_apply]
  have hx_q_sub : x - q.base ∈ q.dirSpan :=
    q.sub_mem_dirSpan_of_mem q.base_mem hx
  have hx_sup : (x - q.base) + (q.base - p.base) ∈ p.dirSpan ⊔ q.dirSpan :=
    (p.dirSpan ⊔ q.dirSpan).add_mem
      ((show q.dirSpan ≤ p.dirSpan ⊔ q.dirSpan from le_sup_right) hx_q_sub)
      hq_base_sub
  change
    Submodule.Quotient.mk (p := p.dirSpan ⊔ q.dirSpan) x =
      Submodule.Quotient.mk (p := p.dirSpan ⊔ q.dirSpan) p.base
  rw [Submodule.Quotient.eq]
  convert hx_sup using 1
  ext i
  simp [Pi.sub_apply, Pi.add_apply]

/-- The three-flat spanned by a line-intersecting pair of geometric planes. -/
noncomputable def spanOfPlaneSetLineIntersection
    (P Q : RS97PlaneSet F d) (ℓ : AffLine F d)
    (hline : (P.chart : AffPlane F d).lineIntersection (Q.chart : AffPlane F d) ℓ) :
    RS97ThreeFlat F d :=
  spanOfLineIntersection (P.chart : AffPlane F d) (Q.chart : AffPlane F d) ℓ
    P.chart.property Q.chart.property hline

/-- The left plane is contained in its line-intersection span three-flat. -/
theorem containsPlane_left_spanOfPlaneSetLineIntersection
    (P Q : RS97PlaneSet F d) (ℓ : AffLine F d)
    (hline : (P.chart : AffPlane F d).lineIntersection (Q.chart : AffPlane F d) ℓ) :
    ContainsPlane (spanOfPlaneSetLineIntersection P Q ℓ hline) P := by
  intro x hx
  have hxmem : (P.chart : AffPlane F d).mem x := by
    have hxpoints : x ∈ (P.chart : AffPlane F d).points := by
      rwa [P.chart_points]
    exact (AffPlane.mem_points (P.chart : AffPlane F d) x).mp hxpoints
  exact mem_spanOfLineIntersection_left
    (P.chart : AffPlane F d) (Q.chart : AffPlane F d) ℓ
    P.chart.property Q.chart.property hline hxmem

/-- The right plane is contained in its line-intersection span three-flat. -/
theorem containsPlane_right_spanOfPlaneSetLineIntersection
    (P Q : RS97PlaneSet F d) (ℓ : AffLine F d)
    (hline : (P.chart : AffPlane F d).lineIntersection (Q.chart : AffPlane F d) ℓ) :
    ContainsPlane (spanOfPlaneSetLineIntersection P Q ℓ hline) Q := by
  intro x hx
  have hxmem : (Q.chart : AffPlane F d).mem x := by
    have hxpoints : x ∈ (Q.chart : AffPlane F d).points := by
      rwa [Q.chart_points]
    exact (AffPlane.mem_points (Q.chart : AffPlane F d) x).mp hxpoints
  exact mem_spanOfLineIntersection_right
    (P.chart : AffPlane F d) (Q.chart : AffPlane F d) ℓ
    P.chart.property Q.chart.property hline hxmem

/--
Every sampled plane pair has a carrier-level affine three-flat
containing both endpoint planes.  This is the existence half of the
three-flat sampler decomposition.
-/
theorem exists_threeFlat_contains_lineIntersecting_planePair
    {P Q : RS97PlaneSet F d}
    (hinter : (P.chart : AffPlane F d).intersectByLine (Q.chart : AffPlane F d)) :
    ∃ U : RS97ThreeFlat F d, ContainsPlane U P ∧ ContainsPlane U Q := by
  rcases hinter with ⟨ℓ, hline⟩
  refine ⟨spanOfPlaneSetLineIntersection P Q ℓ hline, ?_, ?_⟩
  · exact containsPlane_left_spanOfPlaneSetLineIntersection P Q ℓ hline
  · exact containsPlane_right_spanOfPlaneSetLineIntersection P Q ℓ hline

theorem chart_dir1_mem_of_containsPlane {U : RS97ThreeFlat F d}
    {P : RS97PlaneSet F d} (hUP : ContainsPlane U P) :
    (P.chart : AffPlane F d).dir1 ∈ U.dir.carrier := by
  let p : AffPlane F d := P.chart
  have hbase : p.base ∈ U.carrier := hUP p.base (chart_base_mem_plane P)
  let st : Fin 2 → F := ![1, 0]
  have hpointPlane : p.pointAt st ∈ P.1 := chart_pointAt_mem_plane P st
  have hpoint : p.pointAt st ∈ U.carrier := hUP (p.pointAt st) hpointPlane
  have hquot :
      Submodule.Quotient.mk (p := U.dir.carrier) (p.pointAt st) =
        Submodule.Quotient.mk (p := U.dir.carrier) p.base :=
    hpoint.trans hbase.symm
  have hdiff := (Submodule.Quotient.eq (p := U.dir.carrier)).mp hquot
  have hsub : p.pointAt st - p.base = p.dir1 := by
    ext i
    simp [p, st, AffPlane.pointAt, Pi.sub_apply]
  rwa [hsub] at hdiff

theorem chart_dir2_mem_of_containsPlane {U : RS97ThreeFlat F d}
    {P : RS97PlaneSet F d} (hUP : ContainsPlane U P) :
    (P.chart : AffPlane F d).dir2 ∈ U.dir.carrier := by
  let p : AffPlane F d := P.chart
  have hbase : p.base ∈ U.carrier := hUP p.base (chart_base_mem_plane P)
  let st : Fin 2 → F := ![0, 1]
  have hpointPlane : p.pointAt st ∈ P.1 := chart_pointAt_mem_plane P st
  have hpoint : p.pointAt st ∈ U.carrier := hUP (p.pointAt st) hpointPlane
  have hquot :
      Submodule.Quotient.mk (p := U.dir.carrier) (p.pointAt st) =
        Submodule.Quotient.mk (p := U.dir.carrier) p.base :=
    hpoint.trans hbase.symm
  have hdiff := (Submodule.Quotient.eq (p := U.dir.carrier)).mp hquot
  have hsub : p.pointAt st - p.base = p.dir2 := by
    ext i
    simp [p, st, AffPlane.pointAt, Pi.sub_apply]
  rwa [hsub] at hdiff

theorem chart_base_mem_threeFlat {U : RS97ThreeFlat F d}
    {P : RS97PlaneSet F d} (hUP : ContainsPlane U P) :
    (P.chart : AffPlane F d).base ∈ U.carrier :=
  hUP (P.chart : AffPlane F d).base (chart_base_mem_plane P)

/-- If a three-flat contains a plane, it contains the direction span of the plane's chart. -/
theorem chart_dirSpan_le_threeFlat_of_containsPlane {U : RS97ThreeFlat F d}
    {P : RS97PlaneSet F d} (hUP : ContainsPlane U P) :
    (P.chart : AffPlane F d).dirSpan ≤ U.dir.carrier :=
  AffPlane.dirSpan_le_of_dir_mem (chart_dir1_mem_of_containsPlane hUP)
    (chart_dir2_mem_of_containsPlane hUP)

/--
The direction of any three-flat containing both endpoints of a line-intersecting
plane pair is exactly the direction span generated by the two planes.  This is
the uniqueness-on-directions part of the RS97 three-flat sampler decomposition.
-/
theorem lineIntersection_sup_dirSpan_eq_threeFlat_dir_of_containsPlane
    {U : RS97ThreeFlat F d} {P Q : RS97PlaneSet F d} {ℓ : AffLine F d}
    (hUP : ContainsPlane U P) (hUQ : ContainsPlane U Q)
    (hline : (P.chart : AffPlane F d).lineIntersection (Q.chart : AffPlane F d) ℓ) :
    (P.chart : AffPlane F d).dirSpan ⊔ (Q.chart : AffPlane F d).dirSpan =
      U.dir.carrier := by
  let p : AffPlane F d := P.chart
  let q : AffPlane F d := Q.chart
  change p.dirSpan ⊔ q.dirSpan = U.dir.carrier
  have hp_le : p.dirSpan ≤ U.dir.carrier :=
    chart_dirSpan_le_threeFlat_of_containsPlane hUP
  have hq_le : q.dirSpan ≤ U.dir.carrier :=
    chart_dirSpan_le_threeFlat_of_containsPlane hUQ
  have hsup_le : p.dirSpan ⊔ q.dirSpan ≤ U.dir.carrier :=
    sup_le hp_le hq_le
  have hsup_fin :
      Module.finrank F (p.dirSpan ⊔ q.dirSpan : Submodule F (Fin d → F)) = 3 :=
    AffPlane.finrank_sup_dirSpan_eq_three_of_lineIntersection_of_indep
      P.chart.property Q.chart.property hline
  have hU_fin : Module.finrank F U.dir.carrier = 3 := U.dir.finrank_eq
  exact Submodule.eq_of_le_of_finrank_eq hsup_le (by rw [hsup_fin, hU_fin])

/--
Any three-flat containing both endpoint planes contains the constructed
line-intersection span carrier.  Quotient-wise, every point in the span differs
from the left base point by a vector in the common three-flat direction.
-/
theorem spanOfPlaneSetLineIntersection_carrier_subset_of_containsPlane
    {U : RS97ThreeFlat F d} {P Q : RS97PlaneSet F d} {ℓ : AffLine F d}
    (hUP : ContainsPlane U P) (hUQ : ContainsPlane U Q)
    (hline : (P.chart : AffPlane F d).lineIntersection (Q.chart : AffPlane F d) ℓ) :
    (spanOfPlaneSetLineIntersection P Q ℓ hline).carrier ⊆ U.carrier := by
  intro x hx
  let p : AffPlane F d := P.chart
  let q : AffPlane F d := Q.chart
  have hdir :
      p.dirSpan ⊔ q.dirSpan = U.dir.carrier :=
    lineIntersection_sup_dirSpan_eq_threeFlat_dir_of_containsPlane hUP hUQ hline
  have hbaseU : p.base ∈ U.carrier := chart_base_mem_threeFlat hUP
  have hxquot :
      Submodule.Quotient.mk (p := p.dirSpan ⊔ q.dirSpan) x =
        Submodule.Quotient.mk (p := p.dirSpan ⊔ q.dirSpan) p.base := by
    change
      Submodule.Quotient.mk (p := p.dirSpan ⊔ q.dirSpan) x =
        Submodule.Quotient.mk (p := p.dirSpan ⊔ q.dirSpan) p.base at hx
    exact hx
  have hsub_span : x - p.base ∈ p.dirSpan ⊔ q.dirSpan :=
    (Submodule.Quotient.eq (p := p.dirSpan ⊔ q.dirSpan)).mp hxquot
  have hsubU : x - p.base ∈ U.dir.carrier := by
    rw [hdir] at hsub_span
    exact hsub_span
  have hxU : p.base + (x - p.base) ∈ U.carrier :=
    CarrierAffFlat.add_dir_mem_carrier hbaseU hsubU
  have hpoint : p.base + (x - p.base) = x := by
    ext i
    simp [Pi.add_apply, Pi.sub_apply]
  rw [← hpoint]
  exact hxU

/--
Conversely, a containing three-flat has no extra carrier points beyond the
constructed line-intersection span, because their directions have the same
rank-three span and both pass through the left plane's base point.
-/
theorem spanOfPlaneSetLineIntersection_carrier_superset_of_containsPlane
    {U : RS97ThreeFlat F d} {P Q : RS97PlaneSet F d} {ℓ : AffLine F d}
    (hUP : ContainsPlane U P) (hUQ : ContainsPlane U Q)
    (hline : (P.chart : AffPlane F d).lineIntersection (Q.chart : AffPlane F d) ℓ) :
    U.carrier ⊆ (spanOfPlaneSetLineIntersection P Q ℓ hline).carrier := by
  intro x hxU
  let p : AffPlane F d := P.chart
  let q : AffPlane F d := Q.chart
  have hdir :
      p.dirSpan ⊔ q.dirSpan = U.dir.carrier :=
    lineIntersection_sup_dirSpan_eq_threeFlat_dir_of_containsPlane hUP hUQ hline
  have hbaseU : p.base ∈ U.carrier := chart_base_mem_threeFlat hUP
  have hxquot :
      Submodule.Quotient.mk (p := U.dir.carrier) x =
        Submodule.Quotient.mk (p := U.dir.carrier) p.base :=
    hxU.trans hbaseU.symm
  have hsubU : x - p.base ∈ U.dir.carrier :=
    (Submodule.Quotient.eq (p := U.dir.carrier)).mp hxquot
  have hsub_span : x - p.base ∈ p.dirSpan ⊔ q.dirSpan := by
    rw [hdir]
    exact hsubU
  change
    Submodule.Quotient.mk (p := p.dirSpan ⊔ q.dirSpan) x =
      Submodule.Quotient.mk (p := p.dirSpan ⊔ q.dirSpan) p.base
  rw [Submodule.Quotient.eq]
  exact hsub_span

/--
A sampled line-intersecting pair determines a unique three-flat carrier: every
ambient three-flat containing both endpoint planes has exactly the carrier of
the span constructed from the sampled intersection line.
-/
theorem spanOfPlaneSetLineIntersection_carrier_eq_of_containsPlane
    {U : RS97ThreeFlat F d} {P Q : RS97PlaneSet F d} {ℓ : AffLine F d}
    (hUP : ContainsPlane U P) (hUQ : ContainsPlane U Q)
    (hline : (P.chart : AffPlane F d).lineIntersection (Q.chart : AffPlane F d) ℓ) :
    (spanOfPlaneSetLineIntersection P Q ℓ hline).carrier = U.carrier := by
  ext x
  constructor
  · intro hx
    exact spanOfPlaneSetLineIntersection_carrier_subset_of_containsPlane hUP hUQ hline hx
  · intro hx
    exact spanOfPlaneSetLineIntersection_carrier_superset_of_containsPlane hUP hUQ hline hx

/--
Two carrier-level affine flats with the same direction and a common point are
equal.  This turns the carrier uniqueness statement
`spanOfPlaneSetLineIntersection_carrier_eq_of_containsPlane` into uniqueness of the
three-flat as an object.
-/
theorem eq_of_dir_eq_of_common_point {U V : RS97ThreeFlat F d}
    (hdir : U.dir = V.dir) {x : Fin d → F}
    (hxU : x ∈ U.carrier) (hxV : x ∈ V.carrier) :
    U = V := by
  cases U with
  | mk WU cU =>
  cases V with
  | mk WV cV =>
    dsimp [CarrierAffFlat.dir] at hdir
    subst WV
    dsimp [CarrierAffFlat.carrier, CarrierAffFlat.coset, CarrierAffFlat.dir] at hxU hxV ⊢
    have hcoset : cU = cV := hxU.symm.trans hxV
    rw [hcoset]

/--
A sampled line-intersecting pair determines the containing carrier three-flat
as an object, not only as a point set.  This is the uniqueness half of the
finite sampler disintegration over random three-flats.
-/
theorem spanOfPlaneSetLineIntersection_eq_of_containsPlane
    {U : RS97ThreeFlat F d} {P Q : RS97PlaneSet F d} {ℓ : AffLine F d}
    (hUP : ContainsPlane U P) (hUQ : ContainsPlane U Q)
    (hline : (P.chart : AffPlane F d).lineIntersection (Q.chart : AffPlane F d) ℓ) :
    spanOfPlaneSetLineIntersection P Q ℓ hline = U := by
  let S : RS97ThreeFlat F d := spanOfPlaneSetLineIntersection P Q ℓ hline
  let p : AffPlane F d := P.chart
  let q : AffPlane F d := Q.chart
  have hdirCarrier : p.dirSpan ⊔ q.dirSpan = U.dir.carrier :=
    lineIntersection_sup_dirSpan_eq_threeFlat_dir_of_containsPlane hUP hUQ hline
  have hdir : S.dir = U.dir := by
    apply LinFlat.ext
    change p.dirSpan ⊔ q.dirSpan = U.dir.carrier
    exact hdirCarrier
  have hbaseS : p.base ∈ S.carrier := by
    exact containsPlane_left_spanOfPlaneSetLineIntersection P Q ℓ hline
      p.base (chart_base_mem_plane P)
  have hbaseU : p.base ∈ U.carrier := chart_base_mem_threeFlat hUP
  exact eq_of_dir_eq_of_common_point hdir hbaseS hbaseU

/--
The chart on `F^3` obtained by pulling the chart of a contained plane of `F^d`
back through the three-flat coordinates.
-/
noncomputable def localChart (U : RS97ThreeFlat F d) (P : RS97PlaneSet F d)
    (hUP : ContainsPlane U P) : RS97Plane F 3 :=
  let p : AffPlane F d := P.chart
  let hbase : p.base ∈ U.carrier := chart_base_mem_threeFlat hUP
  let hdir1 : p.dir1 ∈ U.dir.carrier := chart_dir1_mem_of_containsPlane hUP
  let hdir2 : p.dir2 ∈ U.dir.carrier := chart_dir2_mem_of_containsPlane hUP
  ⟨{ base := pointCoord U p.base hbase
     dir1 := directionCoord U p.dir1 hdir1
     dir2 := directionCoord U p.dir2 hdir2 }, by
    intro a b hcomb
    have hlocal :
        a • directionCoord U p.dir1 hdir1 + b • directionCoord U p.dir2 hdir2 = 0 := by
      ext j
      have hj := hcomb j
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hj
    have hambientVec :
        a • p.dir1 + b • p.dir2 = (0 : Fin d → F) := by
      have hmap :=
        congrArg (fun z : Fin 3 → F => (coordLinearEquiv U z : Fin d → F)) hlocal
      simpa [map_add, map_smul, Pi.add_apply, Pi.smul_apply] using hmap
    have hambient : ∀ i : Fin d, a * p.dir1 i + b * p.dir2 i = 0 := by
      intro i
      have hi := congrFun hambientVec i
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hi
    exact P.chart.property a b hambient⟩

@[simp]
theorem localChart_base (U : RS97ThreeFlat F d) (P : RS97PlaneSet F d)
    (hUP : ContainsPlane U P) :
    (localChart U P hUP : AffPlane F 3).base =
      pointCoord U (P.chart : AffPlane F d).base (chart_base_mem_threeFlat hUP) := by
  rfl

@[simp]
theorem localChart_dir1 (U : RS97ThreeFlat F d) (P : RS97PlaneSet F d)
    (hUP : ContainsPlane U P) :
    (localChart U P hUP : AffPlane F 3).dir1 =
      directionCoord U (P.chart : AffPlane F d).dir1
        (chart_dir1_mem_of_containsPlane hUP) := by
  rfl

@[simp]
theorem localChart_dir2 (U : RS97ThreeFlat F d) (P : RS97PlaneSet F d)
    (hUP : ContainsPlane U P) :
    (localChart U P hUP : AffPlane F 3).dir2 =
      directionCoord U (P.chart : AffPlane F d).dir2
        (chart_dir2_mem_of_containsPlane hUP) := by
  rfl

/-- The pulled-back chart maps to the original ambient chart pointwise. -/
theorem pointAt_localChart (U : RS97ThreeFlat F d) (P : RS97PlaneSet F d)
    (hUP : ContainsPlane U P) (st : Fin 2 → F) :
    pointAt U ((localChart U P hUP : AffPlane F 3).pointAt st) =
      (P.chart : AffPlane F d).pointAt st := by
  let p : AffPlane F d := P.chart
  let hbase : p.base ∈ U.carrier := chart_base_mem_threeFlat hUP
  let hdir1 : p.dir1 ∈ U.dir.carrier := chart_dir1_mem_of_containsPlane hUP
  let hdir2 : p.dir2 ∈ U.dir.carrier := chart_dir2_mem_of_containsPlane hUP
  have hbase_eval : pointAt U (pointCoord U p.base hbase) = p.base :=
    pointAt_pointCoord U hbase
  have hlocalPoint :
      (localChart U P hUP : AffPlane F 3).pointAt st =
        pointCoord U p.base hbase + st 0 • directionCoord U p.dir1 hdir1 +
          st 1 • directionCoord U p.dir2 hdir2 := by
    ext j
    simp [p, AffPlane.pointAt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hcoord :
      (coordLinearEquiv U ((localChart U P hUP : AffPlane F 3).pointAt st) :
          Fin d → F) =
        (coordLinearEquiv U (pointCoord U p.base hbase) : Fin d → F) +
          st 0 • p.dir1 + st 1 • p.dir2 := by
    have hsub :
        coordLinearEquiv U ((localChart U P hUP : AffPlane F 3).pointAt st) =
          coordLinearEquiv U (pointCoord U p.base hbase) +
            st 0 • coordLinearEquiv U (directionCoord U p.dir1 hdir1) +
              st 1 • coordLinearEquiv U (directionCoord U p.dir2 hdir2) := by
      rw [hlocalPoint]
      rw [map_add, map_add, map_smul, map_smul]
    have hambient := congrArg Subtype.val hsub
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hambient
  ext i
  have hbase_i := congrFun hbase_eval i
  have hcoord_i := congrFun hcoord i
  calc
    pointAt U ((localChart U P hUP : AffPlane F 3).pointAt st) i =
        CarrierAffFlat.rep U i +
          (coordLinearEquiv U ((localChart U P hUP : AffPlane F 3).pointAt st) :
            Fin d → F) i := rfl
    _ = CarrierAffFlat.rep U i +
        ((coordLinearEquiv U (pointCoord U p.base hbase) : Fin d → F) +
          st 0 • p.dir1 + st 1 • p.dir2) i := by
          rw [hcoord_i]
    _ = (P.chart : AffPlane F d).pointAt st i := by
          simp [pointAt, p, AffPlane.pointAt, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hbase_i ⊢
          linear_combination hbase_i

/-- Membership in the pulled-back local chart is equivalent to ambient chart membership. -/
theorem localChart_mem_iff (U : RS97ThreeFlat F d) (P : RS97PlaneSet F d)
    (hUP : ContainsPlane U P) (a : Fin 3 → F) :
    (localChart U P hUP : AffPlane F 3).mem a ↔
      (P.chart : AffPlane F d).mem (pointAt U a) := by
  constructor
  · rintro ⟨st, hst⟩
    refine ⟨st, ?_⟩
    rw [← hst, pointAt_localChart U P hUP st]
  · rintro ⟨st, hst⟩
    refine ⟨st, ?_⟩
    apply pointAt_injective U
    rw [pointAt_localChart U P hUP st, hst]

/-- Pull back a contained ambient plane point-set to the local coordinates of a three-flat. -/
def pullbackPlanePoints (U : RS97ThreeFlat F d) (P : RS97PlaneSet F d) :
    Finset (Fin 3 → F) :=
  Finset.univ.filter (fun a : Fin 3 → F => pointAt U a ∈ P.1)

/-- A plane of `F^d` contained in a three-flat, viewed as a plane of `F^3` through the
three-flat coordinates. -/
noncomputable def localPlaneSet (U : RS97ThreeFlat F d) (P : RS97PlaneSet F d)
    (hUP : ContainsPlane U P) : RS97PlaneSet F 3 :=
  ⟨(localChart U P hUP : AffPlane F 3).points, ⟨localChart U P hUP, rfl⟩⟩

/--
The local plane set has exactly the points whose three-flat coordinates map
into the original plane of `F^d`.
-/
theorem localPlaneSet_points_eq_pullback (U : RS97ThreeFlat F d)
    (P : RS97PlaneSet F d) (hUP : ContainsPlane U P) :
    (localPlaneSet U P hUP).1 = pullbackPlanePoints U P := by
  classical
  ext a
  change a ∈ (localChart U P hUP : AffPlane F 3).points ↔
    a ∈ Finset.univ.filter (fun a : Fin 3 → F => pointAt U a ∈ P.1)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro ha
    rw [AffPlane.mem_points] at ha
    rcases ha with ⟨st, hst⟩
    rw [← hst, pointAt_localChart U P hUP st]
    exact chart_pointAt_mem_plane P st
  · intro ha
    rw [← P.chart_points, AffPlane.mem_points] at ha
    rcases ha with ⟨st, hst⟩
    rw [AffPlane.mem_points]
    refine ⟨st, ?_⟩
    apply pointAt_injective U
    rw [pointAt_localChart U P hUP st, hst]

/-! ### Pushing local planes forward to ambient planes -/

/-- Push a plane chart of `F^3` forward to a plane chart of `F^d` inside `U`. -/
noncomputable def pushforwardChart (U : RS97ThreeFlat F d) (q : RS97Plane F 3) :
    RS97Plane F d :=
  ⟨{ base := pointAt U (q : AffPlane F 3).base
     dir1 := (coordLinearEquiv U (q : AffPlane F 3).dir1 : Fin d → F)
     dir2 := (coordLinearEquiv U (q : AffPlane F 3).dir2 : Fin d → F) }, by
    intro a b hcomb
    have hambient :
        a • (coordLinearEquiv U (q : AffPlane F 3).dir1) +
            b • (coordLinearEquiv U (q : AffPlane F 3).dir2) = 0 := by
      apply Subtype.ext
      ext i
      have hi := hcomb i
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hi
    have hlocalSub :=
      congrArg (fun w : U.dir.carrier => (coordLinearEquiv U).symm w) hambient
    have hlocalVec :
        a • (q : AffPlane F 3).dir1 + b • (q : AffPlane F 3).dir2 =
          (0 : Fin 3 → F) := by
      simpa [map_add, map_smul] using hlocalSub
    have hlocal : ∀ i : Fin 3,
        a * (q : AffPlane F 3).dir1 i + b * (q : AffPlane F 3).dir2 i = 0 := by
      intro i
      have hi := congrFun hlocalVec i
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hi
    exact q.property a b hlocal⟩

@[simp]
theorem pushforwardChart_base (U : RS97ThreeFlat F d) (q : RS97Plane F 3) :
    (pushforwardChart U q : AffPlane F d).base =
      pointAt U (q : AffPlane F 3).base := by
  rfl

@[simp]
theorem pushforwardChart_dir1 (U : RS97ThreeFlat F d) (q : RS97Plane F 3) :
    (pushforwardChart U q : AffPlane F d).dir1 =
      (coordLinearEquiv U (q : AffPlane F 3).dir1 : Fin d → F) := by
  rfl

@[simp]
theorem pushforwardChart_dir2 (U : RS97ThreeFlat F d) (q : RS97Plane F 3) :
    (pushforwardChart U q : AffPlane F d).dir2 =
      (coordLinearEquiv U (q : AffPlane F 3).dir2 : Fin d → F) := by
  rfl

/-- Pushing a local chart forward commutes with point evaluation. -/
theorem pushforwardChart_pointAt (U : RS97ThreeFlat F d) (q : RS97Plane F 3)
    (st : Fin 2 → F) :
    (pushforwardChart U q : AffPlane F d).pointAt st =
      pointAt U ((q : AffPlane F 3).pointAt st) := by
  have hlocal :
      (q : AffPlane F 3).pointAt st =
        (q : AffPlane F 3).base + st 0 • (q : AffPlane F 3).dir1 +
          st 1 • (q : AffPlane F 3).dir2 := by
    ext j
    simp [AffPlane.pointAt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hcoord :
      (coordLinearEquiv U ((q : AffPlane F 3).pointAt st) : Fin d → F) =
        (coordLinearEquiv U (q : AffPlane F 3).base : Fin d → F) +
          st 0 • (coordLinearEquiv U (q : AffPlane F 3).dir1 : Fin d → F) +
            st 1 • (coordLinearEquiv U (q : AffPlane F 3).dir2 : Fin d → F) := by
    have hsub :
        coordLinearEquiv U ((q : AffPlane F 3).pointAt st) =
          coordLinearEquiv U (q : AffPlane F 3).base +
            st 0 • coordLinearEquiv U (q : AffPlane F 3).dir1 +
              st 1 • coordLinearEquiv U (q : AffPlane F 3).dir2 := by
      rw [hlocal]
      rw [map_add, map_add, map_smul, map_smul]
    exact congrArg Subtype.val hsub
  ext i
  have hcoord_i := congrFun hcoord i
  simp [pushforwardChart, pointAt, AffPlane.pointAt, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hcoord_i ⊢
  rw [hcoord_i]
  ring

/-- Push a local affine line in `F^3` forward to an ambient affine line inside `U`. -/
def pushforwardLine (U : RS97ThreeFlat F d) (ℓ : AffLine F 3) : AffLine F d where
  base := pointAt U ℓ.base
  dir := (coordLinearEquiv U ℓ.dir : Fin d → F)

/-- Pushing a local line forward commutes with point evaluation. -/
theorem pushforwardLine_pointAt (U : RS97ThreeFlat F d) (ℓ : AffLine F 3) (t : F) :
    (pushforwardLine U ℓ).pointAt t = pointAt U (ℓ.pointAt t) := by
  have hlocal : ℓ.pointAt t = ℓ.base + t • ℓ.dir := by
    ext j
    simp [AffLine.pointAt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hcoord :
      (coordLinearEquiv U (ℓ.pointAt t) : Fin d → F) =
        (coordLinearEquiv U ℓ.base : Fin d → F) +
          t • (coordLinearEquiv U ℓ.dir : Fin d → F) := by
    have hsub :
        coordLinearEquiv U (ℓ.pointAt t) =
          coordLinearEquiv U ℓ.base + t • coordLinearEquiv U ℓ.dir := by
      rw [hlocal]
      rw [map_add, map_smul]
    exact congrArg Subtype.val hsub
  ext i
  have hcoord_i := congrFun hcoord i
  simp [pushforwardLine, pointAt, AffLine.pointAt, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hcoord_i ⊢
  rw [hcoord_i]
  ring

/-- Nondegenerate local lines push forward to nondegenerate ambient lines. -/
theorem pushforwardLine_nondegenerate (U : RS97ThreeFlat F d) {ℓ : AffLine F 3}
    (hℓ : ℓ.Nondegenerate) :
    (pushforwardLine U ℓ).Nondegenerate := by
  by_contra hdeg
  rw [AffLine.Nondegenerate] at hℓ hdeg
  push Not at hdeg
  rcases hℓ with ⟨j, hj⟩
  have himageZero : (coordLinearEquiv U ℓ.dir : Fin d → F) = 0 := by
    ext i
    exact hdeg i
  have hsub : coordLinearEquiv U ℓ.dir = 0 := by
    apply Subtype.ext
    exact himageZero
  have hlocalZero : ℓ.dir = 0 := by
    apply (coordLinearEquiv U).injective
    simp [map_zero] at hsub ⊢
    exact hsub
  exact hj (congrFun hlocalZero j)

/-- Local line intersections push forward to ambient line intersections. -/
theorem lineIntersection_pushforwardChart (U : RS97ThreeFlat F d)
    {p q : RS97Plane F 3} {ℓ : AffLine F 3}
    (hline : (p : AffPlane F 3).lineIntersection (q : AffPlane F 3) ℓ) :
    (pushforwardChart U p : AffPlane F d).lineIntersection
      (pushforwardChart U q : AffPlane F d) (pushforwardLine U ℓ) := by
  refine ⟨pushforwardLine_nondegenerate U hline.1, ?_⟩
  intro x
  constructor
  · intro hx
    rcases hx with ⟨t, ht⟩
    have hlocalLine : ℓ.mem (ℓ.pointAt t) := ⟨t, rfl⟩
    have hlocalBoth := (hline.2 (ℓ.pointAt t)).mp hlocalLine
    constructor
    · rcases hlocalBoth.1 with ⟨st, hst⟩
      refine ⟨st, ?_⟩
      rw [pushforwardChart_pointAt, hst, ← pushforwardLine_pointAt, ht]
    · rcases hlocalBoth.2 with ⟨su, hsu⟩
      refine ⟨su, ?_⟩
      rw [pushforwardChart_pointAt, hsu, ← pushforwardLine_pointAt, ht]
  · intro hx
    rcases hx with ⟨hp, hq⟩
    rcases hp with ⟨st, hst⟩
    rcases hq with ⟨su, hsu⟩
    rw [pushforwardChart_pointAt] at hst hsu
    have hlocalEq : (p : AffPlane F 3).pointAt st = (q : AffPlane F 3).pointAt su :=
      pointAt_injective U (hst.trans hsu.symm)
    have hpLocal : (p : AffPlane F 3).mem ((p : AffPlane F 3).pointAt st) :=
      ⟨st, rfl⟩
    have hqLocal : (q : AffPlane F 3).mem ((p : AffPlane F 3).pointAt st) :=
      ⟨su, hlocalEq.symm⟩
    have hlineLocal := (hline.2 ((p : AffPlane F 3).pointAt st)).mpr
      ⟨hpLocal, hqLocal⟩
    rcases hlineLocal with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [pushforwardLine_pointAt, ht]
    exact hst

/-- Local line-intersecting plane pairs push forward to ambient line-intersecting pairs. -/
theorem intersectByLine_pushforwardChart (U : RS97ThreeFlat F d)
    {p q : RS97Plane F 3}
    (hinter : (p : AffPlane F 3).intersectByLine (q : AffPlane F 3)) :
    (pushforwardChart U p : AffPlane F d).intersectByLine
      (pushforwardChart U q : AffPlane F d) := by
  rcases hinter with ⟨ℓ, hℓ⟩
  exact ⟨pushforwardLine U ℓ, lineIntersection_pushforwardChart U hℓ⟩

/-- Agreement on local intersections pushes forward to agreement on ambient intersections. -/
theorem planesAgreeOnInter_pushforwardChart (U : RS97ThreeFlat F d)
    {p q : RS97Plane F 3} {Tp Tq : MvPolynomial (Fin 2) F}
    (hagree : planesAgreeOnInter Tp Tq (p : AffPlane F 3) (q : AffPlane F 3)) :
    planesAgreeOnInter Tp Tq
      (pushforwardChart U p : AffPlane F d) (pushforwardChart U q : AffPlane F d) := by
  intro x st su hst hsu
  rw [pushforwardChart_pointAt] at hst hsu
  have hlocalEq : (p : AffPlane F 3).pointAt st = (q : AffPlane F 3).pointAt su :=
    pointAt_injective U (hst.trans hsu.symm)
  exact hagree ((p : AffPlane F 3).pointAt st) st su rfl hlocalEq.symm

/-- Agreement on pushed-forward ambient charts pulls back to local charts. -/
theorem planesAgreeOnInter_of_pushforwardChart (U : RS97ThreeFlat F d)
    {p q : RS97Plane F 3} {Tp Tq : MvPolynomial (Fin 2) F}
    (hagree :
      planesAgreeOnInter Tp Tq
        (pushforwardChart U p : AffPlane F d) (pushforwardChart U q : AffPlane F d)) :
    planesAgreeOnInter Tp Tq (p : AffPlane F 3) (q : AffPlane F 3) := by
  intro x st su hst hsu
  exact hagree (pointAt U x) st su
    (by rw [pushforwardChart_pointAt, hst])
    (by rw [pushforwardChart_pointAt, hsu])

/-- Push a plane of `F^3` forward to a plane of `F^d` inside the three-flat `U`. -/
noncomputable def pushforwardPlaneSet (U : RS97ThreeFlat F d) (Q : RS97PlaneSet F 3) :
    RS97PlaneSet F d :=
  ⟨(pushforwardChart U Q.chart : AffPlane F d).points, ⟨pushforwardChart U Q.chart, rfl⟩⟩

/--
Local plane-pair acceptance in a three-flat pushes forward to a raw ambient
line-intersection witness for the pushed charts.  The statement is about raw
charts: `RS97PlaneSet.chart` is chosen from the point-set witness, so the ambient
`rs97PlaneSetPairAccepts` needs a separate chart-invariance (recharting) argument.
-/
theorem planePairAccepts_pushforwardChart (U : RS97ThreeFlat F d)
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F}
    {P Q : RS97PlaneSet F 3}
    (haccept : rs97PlaneSetPairAccepts (fun R => T (pushforwardPlaneSet U R)) (P, Q)) :
    ∃ ℓ : AffLine F d,
      (pushforwardChart U P.chart : AffPlane F d).lineIntersection
        (pushforwardChart U Q.chart : AffPlane F d) ℓ ∧
        planesAgreeOnInter (T (pushforwardPlaneSet U P)) (T (pushforwardPlaneSet U Q))
          (pushforwardChart U P.chart : AffPlane F d)
          (pushforwardChart U Q.chart : AffPlane F d) := by
  rcases haccept with ⟨ℓ, hline, hagree⟩
  exact ⟨pushforwardLine U ℓ, lineIntersection_pushforwardChart U hline,
    planesAgreeOnInter_pushforwardChart U hagree⟩

/-- Pull an ambient line contained in a three-flat back to local `F^3` coordinates. -/
def pullbackLine (U : RS97ThreeFlat F d) (ℓ : AffLine F d)
    (hbase : ℓ.pointAt 0 ∈ U.carrier) (hdir : ℓ.dir ∈ U.dir.carrier) :
    AffLine F 3 where
  base := pointCoord U (ℓ.pointAt 0) hbase
  dir := directionCoord U ℓ.dir hdir

/-- The pulled-back line maps pointwise to the original ambient line. -/
theorem pullbackLine_pointAt (U : RS97ThreeFlat F d) (ℓ : AffLine F d)
    (hbase : ℓ.pointAt 0 ∈ U.carrier) (hdir : ℓ.dir ∈ U.dir.carrier) (t : F) :
    pointAt U ((pullbackLine U ℓ hbase hdir).pointAt t) = ℓ.pointAt t := by
  have hbase_eval : pointAt U (pointCoord U (ℓ.pointAt 0) hbase) = ℓ.pointAt 0 :=
    pointAt_pointCoord U hbase
  have hlocal :
      (pullbackLine U ℓ hbase hdir).pointAt t =
        pointCoord U (ℓ.pointAt 0) hbase + t • directionCoord U ℓ.dir hdir := by
    ext j
    simp [pullbackLine, AffLine.pointAt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hcoord :
      (coordLinearEquiv U ((pullbackLine U ℓ hbase hdir).pointAt t) : Fin d → F) =
        (coordLinearEquiv U (pointCoord U (ℓ.pointAt 0) hbase) : Fin d → F) +
          t • ℓ.dir := by
    have hmap :
        coordLinearEquiv U ((pullbackLine U ℓ hbase hdir).pointAt t) =
          coordLinearEquiv U (pointCoord U (ℓ.pointAt 0) hbase) +
            t • coordLinearEquiv U (directionCoord U ℓ.dir hdir) := by
      rw [hlocal]
      rw [map_add, map_smul]
    have hambient := congrArg Subtype.val hmap
    simpa [Pi.add_apply, Pi.smul_apply] using hambient
  ext i
  have hbase_i := congrFun hbase_eval i
  have hcoord_i := congrFun hcoord i
  simp [pointAt, AffLine.pointAt, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hbase_i hcoord_i ⊢
  rw [hcoord_i]
  linear_combination hbase_i

/-- Two points of a line inside a three-flat put its direction in the three-flat direction. -/
theorem line_dir_mem_threeFlat_of_pointAt_zero_one (U : RS97ThreeFlat F d)
    (ℓ : AffLine F d) (hzero : ℓ.pointAt 0 ∈ U.carrier)
    (hone : ℓ.pointAt 1 ∈ U.carrier) :
    ℓ.dir ∈ U.dir.carrier := by
  have hquot :
      Submodule.Quotient.mk (p := U.dir.carrier) (ℓ.pointAt 1) =
        Submodule.Quotient.mk (p := U.dir.carrier) (ℓ.pointAt 0) :=
    hone.trans hzero.symm
  have hdiff := (Submodule.Quotient.eq (p := U.dir.carrier)).mp hquot
  convert hdiff using 1
  ext i
  simp [AffLine.pointAt, Pi.sub_apply]

/-- Nondegenerate ambient lines pull back to nondegenerate local lines. -/
theorem pullbackLine_nondegenerate (U : RS97ThreeFlat F d) {ℓ : AffLine F d}
    (hbase : ℓ.pointAt 0 ∈ U.carrier) (hdir : ℓ.dir ∈ U.dir.carrier)
    (hℓ : ℓ.Nondegenerate) :
    (pullbackLine U ℓ hbase hdir).Nondegenerate := by
  by_contra hdeg
  rw [AffLine.Nondegenerate] at hℓ hdeg
  push Not at hdeg
  have hlocalZero : directionCoord U ℓ.dir hdir = 0 := by
    ext j
    exact hdeg j
  have hambientZero : ℓ.dir = 0 := by
    have hmap :=
      congrArg (fun z : Fin 3 → F => (coordLinearEquiv U z : Fin d → F)) hlocalZero
    simpa using hmap
  rcases hℓ with ⟨i, hi⟩
  exact hi (congrFun hambientZero i)

/-- A point on an ambient intersection line lies in the containing three-flat. -/
theorem line_point_mem_threeFlat_of_left_containsPlane
    {U : RS97ThreeFlat F d} {P Q : RS97PlaneSet F d}
    (hUP : ContainsPlane U P) {ℓ : AffLine F d}
    (hline : (P.chart : AffPlane F d).lineIntersection (Q.chart : AffPlane F d) ℓ)
    (t : F) :
    ℓ.pointAt t ∈ U.carrier := by
  have hℓmem : ℓ.mem (ℓ.pointAt t) := ⟨t, rfl⟩
  have hp : (P.chart : AffPlane F d).mem (ℓ.pointAt t) :=
    ((hline.2 (ℓ.pointAt t)).mp hℓmem).1
  have hpSet : ℓ.pointAt t ∈ P.1 := by
    rw [← P.chart_points, AffPlane.mem_points]
    exact hp
  exact hUP (ℓ.pointAt t) hpSet

/-- Ambient line intersections of contained planes pull back to local line intersections. -/
theorem lineIntersection_localChart_of_containsPlane
    {U : RS97ThreeFlat F d} {P Q : RS97PlaneSet F d}
    (hUP : ContainsPlane U P) (hUQ : ContainsPlane U Q) {ℓ : AffLine F d}
    (hline : (P.chart : AffPlane F d).lineIntersection (Q.chart : AffPlane F d) ℓ) :
    (localChart U P hUP : AffPlane F 3).lineIntersection
      (localChart U Q hUQ : AffPlane F 3)
      (pullbackLine U ℓ
        (line_point_mem_threeFlat_of_left_containsPlane hUP hline 0)
        (line_dir_mem_threeFlat_of_pointAt_zero_one U ℓ
          (line_point_mem_threeFlat_of_left_containsPlane hUP hline 0)
          (line_point_mem_threeFlat_of_left_containsPlane hUP hline 1))) := by
  let hzero : ℓ.pointAt 0 ∈ U.carrier :=
    line_point_mem_threeFlat_of_left_containsPlane hUP hline 0
  let hdir : ℓ.dir ∈ U.dir.carrier :=
    line_dir_mem_threeFlat_of_pointAt_zero_one U ℓ hzero
      (line_point_mem_threeFlat_of_left_containsPlane hUP hline 1)
  let m : AffLine F 3 := pullbackLine U ℓ hzero hdir
  change (localChart U P hUP : AffPlane F 3).lineIntersection
      (localChart U Q hUQ : AffPlane F 3) m
  refine ⟨pullbackLine_nondegenerate U hzero hdir hline.1, ?_⟩
  intro a
  constructor
  · intro ha
    rcases ha with ⟨t, ht⟩
    have hamb : pointAt U a = ℓ.pointAt t := by
      rw [← ht]
      exact pullbackLine_pointAt U ℓ hzero hdir t
    have hℓmem : ℓ.mem (pointAt U a) := ⟨t, hamb.symm⟩
    have hpq := (hline.2 (pointAt U a)).mp hℓmem
    exact ⟨(localChart_mem_iff U P hUP a).mpr hpq.1,
      (localChart_mem_iff U Q hUQ a).mpr hpq.2⟩
  · intro hpq
    have hp : (P.chart : AffPlane F d).mem (pointAt U a) :=
      (localChart_mem_iff U P hUP a).mp hpq.1
    have hq : (Q.chart : AffPlane F d).mem (pointAt U a) :=
      (localChart_mem_iff U Q hUQ a).mp hpq.2
    rcases (hline.2 (pointAt U a)).mpr ⟨hp, hq⟩ with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    apply pointAt_injective U
    rw [pullbackLine_pointAt U ℓ hzero hdir t, ht]

/-- Plane-chart membership is invariant under equality of finite point sets. -/
theorem AffPlane.mem_iff_of_points_eq {p q : AffPlane F d}
    (hpts : p.points = q.points) (x : Fin d → F) :
    p.mem x ↔ q.mem x := by
  rw [← AffPlane.mem_points p x, hpts, AffPlane.mem_points q x]

/-- Line-intersection witnesses are invariant under replacing plane charts with equal point sets. -/
theorem AffPlane.lineIntersection_of_points_eq
    {p p' q q' : AffPlane F d} {ℓ : AffLine F d}
    (hp : p'.points = p.points) (hq : q'.points = q.points)
    (hline : p.lineIntersection q ℓ) :
    p'.lineIntersection q' ℓ := by
  refine ⟨hline.1, ?_⟩
  intro x
  rw [hline.2 x]
  constructor
  · intro hpq
    exact ⟨(AffPlane.mem_iff_of_points_eq hp x).mpr hpq.1,
      (AffPlane.mem_iff_of_points_eq hq x).mpr hpq.2⟩
  · intro hpq
    exact ⟨(AffPlane.mem_iff_of_points_eq hp x).mp hpq.1,
      (AffPlane.mem_iff_of_points_eq hq x).mp hpq.2⟩

/-- Agreement on an ambient contained-plane intersection pulls back to local coordinates. -/
theorem planesAgreeOnInter_localChart_of_containsPlane
    {U : RS97ThreeFlat F d} {P Q : RS97PlaneSet F d}
    (hUP : ContainsPlane U P) (hUQ : ContainsPlane U Q)
    {TP TQ : MvPolynomial (Fin 2) F}
    (hagree :
      planesAgreeOnInter TP TQ (P.chart : AffPlane F d) (Q.chart : AffPlane F d)) :
    planesAgreeOnInter TP TQ
      (localChart U P hUP : AffPlane F 3) (localChart U Q hUQ : AffPlane F 3) := by
  intro a st su hst hsu
  have hp :
      (P.chart : AffPlane F d).pointAt st = pointAt U a := by
    rw [← pointAt_localChart U P hUP st, hst]
  have hq :
      (Q.chart : AffPlane F d).pointAt su = pointAt U a := by
    rw [← pointAt_localChart U Q hUQ su, hsu]
  exact hagree (pointAt U a) st su hp hq

/--
Pair acceptance in `F^d` for two planes contained in a three-flat pulls back to acceptance for
the explicit local charts `localChart U P` and `localChart U Q`. Acceptance for the charts
`RS97PlaneSet.chart` of the local planes is a separate recharting argument
(`pairAccepts_rechartTableToThreeFlat_of_ambientPairAccepts`).
-/
theorem localChartPairAccepts_of_ambientPairAccepts
    {U : RS97ThreeFlat F d} {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F}
    {P Q : RS97PlaneSet F d} (hUP : ContainsPlane U P) (hUQ : ContainsPlane U Q)
    (haccept : rs97PlaneSetPairAccepts T (P, Q)) :
    ∃ ℓlocal : AffLine F 3,
      (localChart U P hUP : AffPlane F 3).lineIntersection
        (localChart U Q hUQ : AffPlane F 3) ℓlocal ∧
      planesAgreeOnInter (T P) (T Q)
        (localChart U P hUP : AffPlane F 3) (localChart U Q hUQ : AffPlane F 3) := by
  rcases haccept with ⟨ℓ, hline, hagree⟩
  refine ⟨pullbackLine U ℓ
      (line_point_mem_threeFlat_of_left_containsPlane hUP hline 0)
      (line_dir_mem_threeFlat_of_pointAt_zero_one U ℓ
        (line_point_mem_threeFlat_of_left_containsPlane hUP hline 0)
        (line_point_mem_threeFlat_of_left_containsPlane hUP hline 1)), ?_, ?_⟩
  · exact lineIntersection_localChart_of_containsPlane hUP hUQ hline
  · exact planesAgreeOnInter_localChart_of_containsPlane hUP hUQ hagree

/-- Every pushed-forward local plane is contained in its ambient three-flat. -/
theorem containsPlane_pushforwardPlaneSet (U : RS97ThreeFlat F d) (Q : RS97PlaneSet F 3) :
    ContainsPlane U (pushforwardPlaneSet U Q) := by
  intro x hx
  rw [pushforwardPlaneSet, AffPlane.mem_points] at hx
  rcases hx with ⟨st, rfl⟩
  rw [pushforwardChart_pointAt]
  exact pointAt_mem_carrier U ((Q.chart : AffPlane F 3).pointAt st)

/-- Pulling back a pushed-forward local plane recovers its original local point set. -/
theorem pullbackPlanePoints_pushforwardPlaneSet (U : RS97ThreeFlat F d)
    (Q : RS97PlaneSet F 3) :
    pullbackPlanePoints U (pushforwardPlaneSet U Q) = Q.1 := by
  classical
  ext a
  change a ∈ Finset.univ.filter
      (fun a : Fin 3 → F => pointAt U a ∈ (pushforwardPlaneSet U Q).1) ↔
    a ∈ Q.1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro ha
    rw [pushforwardPlaneSet, AffPlane.mem_points] at ha
    rcases ha with ⟨st, hst⟩
    rw [pushforwardChart_pointAt] at hst
    have hlocal : (Q.chart : AffPlane F 3).pointAt st = a :=
      pointAt_injective U hst
    rw [← Q.chart_points, AffPlane.mem_points]
    exact ⟨st, hlocal⟩
  · intro ha
    rw [← Q.chart_points, AffPlane.mem_points] at ha
    rcases ha with ⟨st, hst⟩
    rw [pushforwardPlaneSet, AffPlane.mem_points]
    refine ⟨st, ?_⟩
    rw [pushforwardChart_pointAt, hst]

/--
If a local plane has exactly the coordinate pullback of a contained ambient
plane, then pushing that local plane forward recovers the ambient plane.
-/
theorem pushforwardPlaneSet_eq_of_pullbackPlanePoints_eq (U : RS97ThreeFlat F d)
    (Q : RS97PlaneSet F 3) (P : RS97PlaneSet F d) (hUP : ContainsPlane U P)
    (hQ : Q.1 = pullbackPlanePoints U P) :
    pushforwardPlaneSet U Q = P := by
  classical
  apply Subtype.ext
  ext x
  constructor
  · intro hx
    rw [pushforwardPlaneSet, AffPlane.mem_points] at hx
    rcases hx with ⟨st, hst⟩
    rw [pushforwardChart_pointAt] at hst
    have hQpoint : (Q.chart : AffPlane F 3).pointAt st ∈ Q.1 :=
      chart_pointAt_mem_plane Q st
    have hpull : (Q.chart : AffPlane F 3).pointAt st ∈ pullbackPlanePoints U P := by
      rwa [← hQ]
    rw [pullbackPlanePoints, Finset.mem_filter] at hpull
    exact hst ▸ hpull.2
  · intro hx
    have hxU : x ∈ U.carrier := hUP x hx
    let a : Fin 3 → F := pointCoord U x hxU
    have haQ : a ∈ Q.1 := by
      rw [hQ, pullbackPlanePoints, Finset.mem_filter]
      exact ⟨Finset.mem_univ a, by
        rw [pointAt_pointCoord U hxU]
        exact hx⟩
    have haChart : a ∈ (Q.chart : AffPlane F 3).points := by
      rw [Q.chart_points]
      exact haQ
    rw [AffPlane.mem_points] at haChart
    rcases haChart with ⟨st, hst⟩
    rw [pushforwardPlaneSet, AffPlane.mem_points]
    refine ⟨st, ?_⟩
    rw [pushforwardChart_pointAt, hst, pointAt_pointCoord U hxU]

/-- Pulling a contained plane of `F^d` back to `F^3` and pushing it forward again gives `P`. -/
theorem pushforwardPlaneSet_localPlaneSet (U : RS97ThreeFlat F d)
    (P : RS97PlaneSet F d) (hUP : ContainsPlane U P) :
    pushforwardPlaneSet U (localPlaneSet U P hUP) = P :=
  pushforwardPlaneSet_eq_of_pullbackPlanePoints_eq U (localPlaneSet U P hUP) P hUP
    (localPlaneSet_points_eq_pullback U P hUP)

/-- Pushing a plane of `F^3` forward into `U` and pulling it back again gives `Q`. -/
theorem localPlaneSet_pushforwardPlaneSet (U : RS97ThreeFlat F d)
    (Q : RS97PlaneSet F 3) :
    localPlaneSet U (pushforwardPlaneSet U Q) (containsPlane_pushforwardPlaneSet U Q) = Q := by
  apply Subtype.ext
  rw [localPlaneSet_points_eq_pullback, pullbackPlanePoints_pushforwardPlaneSet]

/-- Planes of `F^d` contained in a fixed three-flat. -/
def ContainedPlaneSet (U : RS97ThreeFlat F d) : Type _ :=
  {P : RS97PlaneSet F d // ContainsPlane U P}

instance containedPlaneSetFintype (U : RS97ThreeFlat F d) : Fintype (ContainedPlaneSet U) := by
  classical
  unfold ContainedPlaneSet
  infer_instance

/--
Paper planes contained in a fixed ambient three-flat are equivalent to paper
planes in the three-flat's local `F^3` coordinates.
-/
noncomputable def containedPlaneEquivLocal (U : RS97ThreeFlat F d) :
    ContainedPlaneSet U ≃ RS97PlaneSet F 3 where
  toFun P := localPlaneSet U P.1 P.2
  invFun Q := ⟨pushforwardPlaneSet U Q, containsPlane_pushforwardPlaneSet U Q⟩
  left_inv P := by
    apply Subtype.ext
    exact pushforwardPlaneSet_localPlaneSet U P.1 P.2
  right_inv Q := localPlaneSet_pushforwardPlaneSet U Q

/-- Uniform averages over contained ambient planes are local `F^3` averages. -/
theorem avg_containedPlane_eq_local (U : RS97ThreeFlat F d)
    (f : ContainedPlaneSet U → ℝ) :
    Probability.avg f =
      Probability.avg (fun Q : RS97PlaneSet F 3 =>
        f ⟨pushforwardPlaneSet U Q, containsPlane_pushforwardPlaneSet U Q⟩) := by
  classical
  unfold Probability.avg
  rw [Fintype.card_congr (containedPlaneEquivLocal U)]
  congr 1
  calc
    ∑ x : ContainedPlaneSet U, f x =
        ∑ Q : RS97PlaneSet F 3, f ((containedPlaneEquivLocal U).symm Q) := by
          rw [← Equiv.sum_comp (containedPlaneEquivLocal U).symm f]
    _ = ∑ Q : RS97PlaneSet F 3,
        f ⟨pushforwardPlaneSet U Q, containsPlane_pushforwardPlaneSet U Q⟩ := by
          apply Finset.sum_congr rfl
          intro Q _hQ
          rfl

/-- Ordered pairs of planes of `F^d` contained in a fixed three-flat. -/
abbrev ContainedPlanePair (U : RS97ThreeFlat F d) : Type _ :=
  ContainedPlaneSet U × ContainedPlaneSet U

/--
Ordered contained-plane pairs in a fixed ambient three-flat are equivalent to
ordered local plane pairs in `F^3`.
-/
noncomputable def containedPlanePairEquivLocal (U : RS97ThreeFlat F d) :
    ContainedPlanePair U ≃ (RS97PlaneSet F 3 × RS97PlaneSet F 3) :=
  Equiv.prodCongr (containedPlaneEquivLocal U) (containedPlaneEquivLocal U)

/-- Uniform averages over contained ambient plane pairs are local `F^3` pair averages. -/
theorem avg_containedPlanePair_eq_local (U : RS97ThreeFlat F d)
    (f : ContainedPlanePair U → ℝ) :
    Probability.avg f =
      Probability.avg (fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
        f (⟨pushforwardPlaneSet U pq.1, containsPlane_pushforwardPlaneSet U pq.1⟩,
          ⟨pushforwardPlaneSet U pq.2, containsPlane_pushforwardPlaneSet U pq.2⟩)) := by
  classical
  unfold Probability.avg
  rw [Fintype.card_congr (containedPlanePairEquivLocal U)]
  congr 1
  calc
    ∑ x : ContainedPlanePair U, f x =
        ∑ pq : RS97PlaneSet F 3 × RS97PlaneSet F 3,
          f ((containedPlanePairEquivLocal U).symm pq) := by
          rw [← Equiv.sum_comp (containedPlanePairEquivLocal U).symm f]
    _ = ∑ pq : RS97PlaneSet F 3 × RS97PlaneSet F 3,
        f (⟨pushforwardPlaneSet U pq.1, containsPlane_pushforwardPlaneSet U pq.1⟩,
          ⟨pushforwardPlaneSet U pq.2, containsPlane_pushforwardPlaneSet U pq.2⟩) := by
          apply Finset.sum_congr rfl
          intro pq _hpq
          cases pq
          rfl

/-- Event probabilities over contained ambient plane pairs are local pair probabilities. -/
theorem eventProb_containedPlanePair_eq_local (U : RS97ThreeFlat F d)
    (E : ContainedPlanePair U → Prop) :
    eventProb E =
      eventProb (fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
        E (⟨pushforwardPlaneSet U pq.1, containsPlane_pushforwardPlaneSet U pq.1⟩,
          ⟨pushforwardPlaneSet U pq.2, containsPlane_pushforwardPlaneSet U pq.2⟩)) := by
  classical
  unfold eventProb
  exact avg_containedPlanePair_eq_local U
    (fun pq : ContainedPlanePair U => if E pq then (1 : ℝ) else 0)

/-- Conditional finite probability is invariant under reindexing by an equivalence. -/
theorem conditionalEventProb_equiv_symm {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (e : Ω ≃ Ω') (space event : Ω → Prop) :
    conditionalEventProb space event =
      conditionalEventProb
        (fun ω' : Ω' => space (e.symm ω'))
        (fun ω' : Ω' => event (e.symm ω')) := by
  classical
  unfold conditionalEventProb
  have hnum :
      (Finset.univ.filter (fun x : Ω => space x ∧ event x)).card =
        (Finset.univ.filter
          (fun y : Ω' => space (e.symm y) ∧ event (e.symm y))).card := by
    rw [← Fintype.card_subtype (fun x : Ω => space x ∧ event x)]
    rw [← Fintype.card_subtype
      (fun y : Ω' => space (e.symm y) ∧ event (e.symm y))]
    apply Fintype.card_congr
    exact {
      toFun := fun x => ⟨e x.1, by simpa using x.2⟩
      invFun := fun y => ⟨e.symm y.1, y.2⟩
      left_inv := by
        intro x
        apply Subtype.ext
        simp
      right_inv := by
        intro y
        apply Subtype.ext
        simp
    }
  have hden :
      (Finset.univ.filter (fun x : Ω => space x)).card =
        (Finset.univ.filter (fun y : Ω' => space (e.symm y))).card := by
    rw [← Fintype.card_subtype (fun x : Ω => space x)]
    rw [← Fintype.card_subtype (fun y : Ω' => space (e.symm y))]
    apply Fintype.card_congr
    exact {
      toFun := fun x => ⟨e x.1, by simpa using x.2⟩
      invFun := fun y => ⟨e.symm y.1, y.2⟩
      left_inv := by
        intro x
        apply Subtype.ext
        simp
      right_inv := by
        intro y
        apply Subtype.ext
        simp
    }
  rw [hnum, hden]

/--
Conditional probability over a predicate space is uniform probability over the
corresponding finite subtype.  Unlike `eventProb_subtype_eq_conditionalEventProb`, this
version does not require the ambient type to be nonempty; the empty-space case
is handled by the shared division-by-zero convention in the finite definitions.
-/
theorem eventProb_subtype_eq_conditionalEventProb_noNonempty
    {Ω : Type*} [Fintype Ω] (space event : Ω → Prop) [DecidablePred space] :
    Probability.eventProb (fun x : {x : Ω // space x} => event x.1) =
      conditionalEventProb space event := by
  classical
  let A : Finset Ω := Finset.univ.filter (fun x : Ω => space x ∧ event x)
  let Asub : Finset {x : Ω // space x} :=
    Finset.univ.filter (fun x : {x : Ω // space x} => event x.1)
  let S : Finset Ω := Finset.univ.filter space
  have hSubprob : Probability.eventProb (fun x : {x : Ω // space x} => event x.1) =
      (Asub.card : ℝ) / (Fintype.card {x : Ω // space x} : ℝ) := by
    have heq : (fun x : {x : Ω // space x} => event x.1) =
        fun x : {x : Ω // space x} => x ∈ Asub := by
      funext x
      simp [Asub]
    rw [heq]
    exact Probability.eventProb_mem_finset Asub
  have hcardA : A.card = Asub.card := by
    unfold A Asub
    rw [← Fintype.card_subtype (fun x : Ω => space x ∧ event x)]
    rw [← Fintype.card_subtype (fun x : {x : Ω // space x} => event x.1)]
    apply Fintype.card_congr
    exact
      { toFun := fun x => ⟨⟨x.1, x.2.1⟩, by simpa using x.2.2⟩
        invFun := fun x => ⟨x.1.1, by exact ⟨x.1.2, x.2⟩⟩
        left_inv := by intro x; cases x; rfl
        right_inv := by intro x; cases x; rfl }
  have hcardS : S.card = Fintype.card {x : Ω // space x} := by
    unfold S
    rw [Fintype.card_subtype]
  rw [hSubprob]
  unfold conditionalEventProb
  have hcardAR : (A.card : ℝ) = (Asub.card : ℝ) := by exact_mod_cast hcardA
  have hcardSR : (S.card : ℝ) = (Fintype.card {x : Ω // space x} : ℝ) := by
    exact_mod_cast hcardS
  have hnum :
      ((Finset.univ.filter (fun x : Ω => space x ∧ event x)).card : ℝ) =
        (Asub.card : ℝ) := by
    simpa [A] using hcardAR
  have hden :
      ((Finset.univ.filter space).card : ℝ) =
        (Fintype.card {x : Ω // space x} : ℝ) := by
    simpa [S] using hcardSR
  rw [← hnum, ← hden]
  congr 1
  · exact_mod_cast congrArg Finset.card (by
      ext x
      constructor <;> intro hx <;>
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hx)
  · exact_mod_cast congrArg Finset.card (by
      ext x
      constructor <;> intro hx <;>
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hx)

/-- Conditional probability is monotone in the event under a fixed conditioning space. -/
theorem conditionalEventProb_mono_event {Ω : Type*} [Fintype Ω]
    {space event event' : Ω → Prop}
    (hmono : ∀ x : Ω, space x → event x → event' x) :
    conditionalEventProb space event ≤ conditionalEventProb space event' := by
  classical
  unfold conditionalEventProb
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx.1, hmono x hx.1 hx.2⟩)

/--
Conditional probabilities over ordered contained-plane pairs are exactly local
conditional probabilities in the three-flat coordinates.
-/
theorem conditionalEventProb_containedPlanePair_eq_local (U : RS97ThreeFlat F d)
    (space event : ContainedPlanePair U → Prop) :
    conditionalEventProb space event =
      conditionalEventProb
        (fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
          space ((containedPlanePairEquivLocal U).symm pq))
        (fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
          event ((containedPlanePairEquivLocal U).symm pq)) :=
  conditionalEventProb_equiv_symm (containedPlanePairEquivLocal U) space event

/-- Restrict an ambient RS97 plane table to the coordinate copy of `F^3` inside a three-flat. -/
def restrictTableToThreeFlat (U : RS97ThreeFlat F d)
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) :
    RS97PlaneSet F 3 → MvPolynomial (Fin 2) F :=
  fun Q => T (pushforwardPlaneSet U Q)

/--
A chosen degree-`≤ r` encoding on `F^d` that restricts to the table entry `T P` on the plane
`P`. It is used to re-express a table entry in another chart of the same plane.
-/
noncomputable def ambientPlaneSetLocalExtension
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) (P : RS97PlaneSet F d) :
    RS97Encoding F d r :=
  Classical.choose (RS97PlaneSet.exists_restrictsTo hTdeg P)

theorem ambientPlaneSetLocalExtension_restrictsTo
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) (P : RS97PlaneSet F d) :
    P.restrictsTo T (ambientPlaneSetLocalExtension hTdeg P) :=
  Classical.choose_spec (RS97PlaneSet.exists_restrictsTo hTdeg P)

/--
Restrict an ambient plane table to a three-flat, re-expressing each pushed
ambient plane entry in the pushforward of the chart `Q.chart` of the corresponding plane `Q`
of `F^3`.

This is the restriction used for comparing samplers. The simpler `restrictTableToThreeFlat`
keeps the original chart polynomial, which suffices for point-set labels but does not transport
the acceptance event through arbitrary chart representatives `RS97PlaneSet.chart`.
-/
noncomputable def rechartTableToThreeFlat (U : RS97ThreeFlat F d)
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RS97PlaneSetTableDegreeLE T r) :
    RS97PlaneSet F 3 → MvPolynomial (Fin 2) F :=
  fun Q =>
    restrictToPlanePolynomial
      ((ambientPlaneSetLocalExtension hTdeg (pushforwardPlaneSet U Q) :
          RS97Encoding F d r) : MvPolynomial (Fin d) F)
      (pushforwardChart U Q.chart : AffPlane F d)

/-- The recharted three-flat restriction preserves the plane-degree bound. -/
theorem rechartTableToThreeFlat_degreeLE (U : RS97ThreeFlat F d)
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) :
    RS97PlaneSetTableDegreeLE (rechartTableToThreeFlat U T r hTdeg) r := by
  intro Q
  exact (restrictToPlanePolynomial_totalDegree_le
    ((ambientPlaneSetLocalExtension hTdeg (pushforwardPlaneSet U Q) :
        RS97Encoding F d r) : MvPolynomial (Fin d) F)
    (pushforwardChart U Q.chart : AffPlane F d)).trans
      (ambientPlaneSetLocalExtension hTdeg (pushforwardPlaneSet U Q)).property

/-- The local coordinate plane represented by a contained ambient plane. -/
noncomputable def containedLocalPlane (U : RS97ThreeFlat F d)
    (P : ContainedPlaneSet U) : RS97PlaneSet F 3 :=
  localPlaneSet U P.1 P.2

/-- The coordinate line-intersection sampler on plane pairs contained in `U`. -/
def containedCoordinatePairSpace (U : RS97ThreeFlat F d)
    (pq : ContainedPlanePair U) : Prop :=
  ((containedLocalPlane U pq.1).chart : AffPlane F 3).intersectByLine
    ((containedLocalPlane U pq.2).chart : AffPlane F 3)

instance containedCoordinateLinePairFintype (U : RS97ThreeFlat F d) :
    Fintype {pq : ContainedPlanePair U // containedCoordinatePairSpace U pq} := by
  classical
  infer_instance

/-- Coordinate plane-pair acceptance for contained ambient planes. -/
def containedCoordinatePairAccepts (U : RS97ThreeFlat F d)
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (pq : ContainedPlanePair U) : Prop :=
  rs97PlaneSetPairAccepts (restrictTableToThreeFlat U T)
    (containedLocalPlane U pq.1, containedLocalPlane U pq.2)

/-- Ambient line-intersection of contained planes implies local coordinate line-intersection. -/
theorem containedCoordinatePairSpace_of_ambient_intersectByLine
    {U : RS97ThreeFlat F d} {P Q : ContainedPlaneSet U}
    (hinter : (P.1.chart : AffPlane F d).intersectByLine (Q.1.chart : AffPlane F d)) :
    containedCoordinatePairSpace U (P, Q) := by
  rcases hinter with ⟨ℓ, hline⟩
  let ℓlocal : AffLine F 3 := pullbackLine U ℓ
      (line_point_mem_threeFlat_of_left_containsPlane P.2 hline 0)
      (line_dir_mem_threeFlat_of_pointAt_zero_one U ℓ
        (line_point_mem_threeFlat_of_left_containsPlane P.2 hline 0)
        (line_point_mem_threeFlat_of_left_containsPlane P.2 hline 1))
  have hlocal :
      (localChart U P.1 P.2 : AffPlane F 3).lineIntersection
        (localChart U Q.1 Q.2 : AffPlane F 3) ℓlocal :=
    lineIntersection_localChart_of_containsPlane P.2 Q.2 hline
  refine ⟨ℓlocal, ?_⟩
  refine AffPlane.lineIntersection_of_points_eq
    (p := (localChart U P.1 P.2 : AffPlane F 3))
    (p' := ((containedLocalPlane U P).chart : AffPlane F 3))
    (q := (localChart U Q.1 Q.2 : AffPlane F 3))
    (q' := ((containedLocalPlane U Q).chart : AffPlane F 3)) ?_ ?_ hlocal
  · rw [RS97PlaneSet.chart_points]
    rfl
  · rw [RS97PlaneSet.chart_points]
    rfl

/-- The pushed-forward chart of a contained local plane has the original ambient point set. -/
theorem pushforwardChart_containedLocalPlane_points_eq
    (U : RS97ThreeFlat F d) (P : ContainedPlaneSet U) :
    (pushforwardChart U (containedLocalPlane U P).chart : AffPlane F d).points = P.1.1 := by
  have hpush := congrArg Subtype.val (pushforwardPlaneSet_localPlaneSet U P.1 P.2)
  exact hpush

/--
Local coordinate line-intersection of two contained planes pushes forward to
line-intersection in `F^d` of the original planes.
-/
theorem ambient_intersectByLine_of_containedCoordinatePairSpace
    {U : RS97ThreeFlat F d} {P Q : ContainedPlaneSet U}
    (hspace : containedCoordinatePairSpace U (P, Q)) :
    (P.1.chart : AffPlane F d).intersectByLine (Q.1.chart : AffPlane F d) := by
  rcases hspace with ⟨ℓlocal, hlineLocal⟩
  rcases intersectByLine_pushforwardChart U ⟨ℓlocal, hlineLocal⟩ with
    ⟨ℓambient, hlineAmbient⟩
  refine ⟨ℓambient, ?_⟩
  refine AffPlane.lineIntersection_of_points_eq
    (p := (pushforwardChart U (containedLocalPlane U P).chart : AffPlane F d))
    (p' := (P.1.chart : AffPlane F d))
    (q := (pushforwardChart U (containedLocalPlane U Q).chart : AffPlane F d))
    (q' := (Q.1.chart : AffPlane F d)) ?_ ?_ hlineAmbient
  · rw [RS97PlaneSet.chart_points]
    exact (pushforwardChart_containedLocalPlane_points_eq U P).symm
  · rw [RS97PlaneSet.chart_points]
    exact (pushforwardChart_containedLocalPlane_points_eq U Q).symm

/--
For plane pairs already contained in a fixed three-flat, the coordinate
line-intersection sampler is exactly the ambient RS97 line-intersection sampler.
-/
theorem containedCoordinatePairSpace_iff_ambient_intersectByLine
    (U : RS97ThreeFlat F d) (P Q : ContainedPlaneSet U) :
    containedCoordinatePairSpace U (P, Q) ↔
      (P.1.chart : AffPlane F d).intersectByLine (Q.1.chart : AffPlane F d) := by
  constructor
  · exact ambient_intersectByLine_of_containedCoordinatePairSpace
  · exact containedCoordinatePairSpace_of_ambient_intersectByLine

/-! ### Reindexing the sampled pair space by its unique three-flat -/

/-- The global RS97 line-intersection sampler space, as a finite subtype. -/
def GlobalLineIntersectingPlanePair (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) : Type _ :=
  {pq : RS97PlaneSet F d × RS97PlaneSet F d //
    (pq.1.chart : AffPlane F d).intersectByLine (pq.2.chart : AffPlane F d)}

instance globalLineIntersectingPlanePairFintype :
    Fintype (GlobalLineIntersectingPlanePair F d) := by
  classical
  unfold GlobalLineIntersectingPlanePair
  infer_instance

/--
The sampler of line-intersecting plane pairs of `F^(n+1)` is nonempty when `n + 1 ≥ 3`. The
witness: take a coordinate line and two distinct planes from the one-parameter family of planes
through it; distinct planes through a common line intersect exactly in that line.
-/
theorem globalLineIntersectingPlanePair_nonempty_dimGe3 {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (GlobalLineIntersectingPlanePair F (n + 1)) := by
  classical
  let L : RS97LineSet F (n + 1) := RS97LineSet.coordinateLineSucc (F := F) n
  let ℓ : AffLine F (n + 1) := L.chart
  rcases (L.chart : RS97Line F (n + 1)).property with ⟨pivot, hpivot⟩
  let P0 : RS97PlaneSet F (n + 1) :=
    RS97PlaneSet.lineThroughPlaneSetGe3 (F := F) hn ℓ pivot hpivot 0
  let P1 : RS97PlaneSet F (n + 1) :=
    RS97PlaneSet.lineThroughPlaneSetGe3 (F := F) hn ℓ pivot hpivot 1
  have hP0L : RS97PlaneSet.ContainsLine (F := F) P0 L := by
    simpa [P0, ℓ] using
      RS97PlaneSet.lineThroughPlaneSetGe3_containsLine (F := F) hn L pivot hpivot 0
  have hP1L : RS97PlaneSet.ContainsLine (F := F) P1 L := by
    simpa [P1, ℓ] using
      RS97PlaneSet.lineThroughPlaneSetGe3_containsLine (F := F) hn L pivot hpivot 1
  have hne : P0 ≠ P1 := by
    intro h
    have h01 : (0 : F) = 1 :=
      RS97PlaneSet.lineThroughPlaneSetGe3_injective (F := F) hn ℓ pivot hpivot h
    exact zero_ne_one h01
  have hline :
      (P0.chart : AffPlane F (n + 1)).intersectByLine
        (P1.chart : AffPlane F (n + 1)) := by
    exact ⟨L.chart, RS97PlaneSet.lineIntersection_of_containsLine_of_ne
      (F := F) hP0L hP1L hne⟩
  exact ⟨⟨(P0, P1), hline⟩⟩

/-- The dimension-three global line-intersection sampler is nonempty. -/
theorem globalLineIntersectingPlanePair_nonempty_dim3 :
    Nonempty (GlobalLineIntersectingPlanePair F 3) := by
  simpa using globalLineIntersectingPlanePair_nonempty_dimGe3 (F := F) (n := 2) (by norm_num)

/--
Ordered pairs of planes of `F^d` that are both contained in the three-flat `U` and intersect
in a line.
-/
def AmbientContainedLinePair (U : RS97ThreeFlat F d) : Type _ :=
  {pq : RS97PlaneSet F d × RS97PlaneSet F d //
    ContainsPlane U pq.1 ∧ ContainsPlane U pq.2 ∧
      (pq.1.chart : AffPlane F d).intersectByLine (pq.2.chart : AffPlane F d)}

instance ambientContainedLinePairFintype (U : RS97ThreeFlat F d) :
    Fintype (AmbientContainedLinePair U) := by
  classical
  unfold AmbientContainedLinePair
  infer_instance

/--
The sampler space in sigma form: a three-flat `U` together with a line-intersecting plane pair
contained in `U`.
-/
def ThreeFlatAmbientContainedLinePair (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) : Type _ :=
  Sigma (fun U : RS97ThreeFlat F d => AmbientContainedLinePair U)

instance threeFlatAmbientContainedLinePairFintype :
    Fintype (ThreeFlatAmbientContainedLinePair F d) := by
  classical
  unfold ThreeFlatAmbientContainedLinePair
  infer_instance

/-- The canonical span three-flat attached to a global sampled plane pair. -/
noncomputable def globalLinePairSpan
    (g : GlobalLineIntersectingPlanePair F d) : RS97ThreeFlat F d :=
  spanOfPlaneSetLineIntersection g.1.1 g.1.2 (Classical.choose g.2)
    (Classical.choose_spec g.2)

/--
There is a three-flat in `F^(n+1)` when `n + 1 ≥ 3`: the span of any line-intersecting plane
pair.
-/
theorem rs97ThreeFlat_nonempty_dimGe3 {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (RS97ThreeFlat F (n + 1)) := by
  rcases globalLineIntersectingPlanePair_nonempty_dimGe3 (F := F) hn with ⟨g⟩
  exact ⟨globalLinePairSpan g⟩

/-- A global sampled pair, reindexed by its canonical containing three-flat. -/
noncomputable def globalLinePairToThreeFlatAmbientContained
    (g : GlobalLineIntersectingPlanePair F d) : ThreeFlatAmbientContainedLinePair F d :=
  let U : RS97ThreeFlat F d := globalLinePairSpan g
  ⟨U, ⟨g.1,
    containsPlane_left_spanOfPlaneSetLineIntersection g.1.1 g.1.2
      (Classical.choose g.2) (Classical.choose_spec g.2),
    containsPlane_right_spanOfPlaneSetLineIntersection g.1.1 g.1.2
      (Classical.choose g.2) (Classical.choose_spec g.2),
    g.2⟩⟩

/-- Forget the containing three-flat from a sigma-form contained sampled pair. -/
def threeFlatAmbientContainedToGlobalLinePair
    (s : ThreeFlatAmbientContainedLinePair F d) : GlobalLineIntersectingPlanePair F d :=
  ⟨s.2.1, s.2.2.2.2⟩

@[simp]
theorem threeFlatAmbientContainedToGlobalLinePair_globalLinePairToThreeFlatAmbientContained
    (g : GlobalLineIntersectingPlanePair F d) :
    threeFlatAmbientContainedToGlobalLinePair
      (globalLinePairToThreeFlatAmbientContained g) = g := by
  apply Subtype.ext
  rfl

@[simp]
theorem globalLinePairSpan_eq_of_containsPlane
    (g : GlobalLineIntersectingPlanePair F d) {U : RS97ThreeFlat F d}
    (hUP : ContainsPlane U g.1.1) (hUQ : ContainsPlane U g.1.2) :
    globalLinePairSpan g = U :=
  spanOfPlaneSetLineIntersection_eq_of_containsPlane hUP hUQ (Classical.choose_spec g.2)

/--
Reindexing by the canonical span and then forgetting the span is also inverse
on sigma-form sampled pairs.  The input is the three-flat uniqueness for
line-intersecting plane pairs.
-/
theorem globalLinePairToThreeFlatAmbientContained_threeFlatAmbientContainedToGlobalLinePair
    (s : ThreeFlatAmbientContainedLinePair F d) :
    globalLinePairToThreeFlatAmbientContained
      (threeFlatAmbientContainedToGlobalLinePair s) = s := by
  rcases s with ⟨U, sU⟩
  let g : GlobalLineIntersectingPlanePair F d :=
    threeFlatAmbientContainedToGlobalLinePair ⟨U, sU⟩
  have hspan : globalLinePairSpan g = U :=
    globalLinePairSpan_eq_of_containsPlane g sU.2.1 sU.2.2.1
  change globalLinePairToThreeFlatAmbientContained g = ⟨U, sU⟩
  unfold globalLinePairToThreeFlatAmbientContained
  dsimp only
  apply Sigma.ext hspan
  apply (Subtype.heq_iff_coe_eq
    (α := RS97PlaneSet F d × RS97PlaneSet F d)
    (p := fun pq =>
      ContainsPlane (globalLinePairSpan g) pq.1 ∧
        ContainsPlane (globalLinePairSpan g) pq.2 ∧
          (pq.1.chart : AffPlane F d).intersectByLine (pq.2.chart : AffPlane F d))
    (q := fun pq =>
      ContainsPlane U pq.1 ∧ ContainsPlane U pq.2 ∧
        (pq.1.chart : AffPlane F d).intersectByLine (pq.2.chart : AffPlane F d))
    (fun pq => by
      rw [hspan])).2
  rfl

/--
The global line-intersection sampler space is equivalent to the sigma space of
contained line-intersecting pairs over their unique carrier three-flat.
-/
noncomputable def globalLinePairEquivThreeFlatAmbientContained :
    GlobalLineIntersectingPlanePair F d ≃ ThreeFlatAmbientContainedLinePair F d where
  toFun := globalLinePairToThreeFlatAmbientContained
  invFun := threeFlatAmbientContainedToGlobalLinePair
  left_inv := threeFlatAmbientContainedToGlobalLinePair_globalLinePairToThreeFlatAmbientContained
  right_inv := globalLinePairToThreeFlatAmbientContained_threeFlatAmbientContainedToGlobalLinePair

/--
For a fixed three-flat `U`, the line-intersecting plane pairs of `F^d` contained in `U` are
equivalent to the support of the contained coordinate sampler `containedCoordinatePairSpace U`.
-/
noncomputable def ambientContainedLinePairEquivContainedCoordinateLinePair
    (U : RS97ThreeFlat F d) :
    AmbientContainedLinePair U ≃ {pq : ContainedPlanePair U // containedCoordinatePairSpace U pq}
    where
  toFun pq :=
    ⟨(⟨pq.1.1, pq.2.1⟩, ⟨pq.1.2, pq.2.2.1⟩),
      containedCoordinatePairSpace_of_ambient_intersectByLine pq.2.2.2⟩
  invFun pq :=
    ⟨(pq.1.1.1, pq.1.2.1), pq.1.1.2, pq.1.2.2,
      (containedCoordinatePairSpace_iff_ambient_intersectByLine U pq.1.1 pq.1.2).mp
        pq.2⟩
  left_inv pq := by
    apply Subtype.ext
    rfl
  right_inv pq := by
    apply Subtype.ext
    rfl

/-- Cardinality decomposition of the global sampled-pair space over three-flats. -/
theorem card_globalLineIntersectingPlanePair_eq_sum_ambientContainedLinePair :
    Fintype.card (GlobalLineIntersectingPlanePair F d) =
      ∑ U : RS97ThreeFlat F d, Fintype.card (AmbientContainedLinePair U) := by
  classical
  calc
    Fintype.card (GlobalLineIntersectingPlanePair F d) =
        Fintype.card (ThreeFlatAmbientContainedLinePair F d) := by
          exact Fintype.card_congr globalLinePairEquivThreeFlatAmbientContained
    _ = ∑ U : RS97ThreeFlat F d, Fintype.card (AmbientContainedLinePair U) := by
          unfold ThreeFlatAmbientContainedLinePair
          change
            Fintype.card (Sigma (fun U : RS97ThreeFlat F d => AmbientContainedLinePair U)) =
              ∑ U : RS97ThreeFlat F d, Fintype.card (AmbientContainedLinePair U)
          rw [Fintype.card_sigma]

/--
Cardinality decomposition of the global sampled-pair space as a sum, over three-flats `U`, of
the sizes of the supports of `containedCoordinatePairSpace U`.
-/
theorem card_globalLineIntersectingPlanePair_eq_sum_containedCoordinateLinePair :
    Fintype.card (GlobalLineIntersectingPlanePair F d) =
      ∑ U : RS97ThreeFlat F d,
        Fintype.card {pq : ContainedPlanePair U // containedCoordinatePairSpace U pq} := by
  classical
  rw [card_globalLineIntersectingPlanePair_eq_sum_ambientContainedLinePair]
  apply Finset.sum_congr rfl
  intro U _hU
  exact Fintype.card_congr (ambientContainedLinePairEquivContainedCoordinateLinePair U)

/-- Reindex a sum over the global sampled-pair space by the unique containing three-flat. -/
theorem sum_globalLineIntersectingPlanePair_eq_sum_ambientContainedLinePair
    (f : GlobalLineIntersectingPlanePair F d → ℝ) :
    ∑ g : GlobalLineIntersectingPlanePair F d, f g =
      ∑ U : RS97ThreeFlat F d, ∑ sU : AmbientContainedLinePair U,
        f (threeFlatAmbientContainedToGlobalLinePair ⟨U, sU⟩) := by
  classical
  calc
    ∑ g : GlobalLineIntersectingPlanePair F d, f g =
        ∑ s : ThreeFlatAmbientContainedLinePair F d,
          f ((globalLinePairEquivThreeFlatAmbientContained (F := F) (d := d)).symm s) := by
          rw [← Equiv.sum_comp
            (globalLinePairEquivThreeFlatAmbientContained (F := F) (d := d)).symm f]
    _ = ∑ U : RS97ThreeFlat F d, ∑ sU : AmbientContainedLinePair U,
          f (threeFlatAmbientContainedToGlobalLinePair ⟨U, sU⟩) := by
          unfold ThreeFlatAmbientContainedLinePair
          change
            (∑ s : Sigma (fun U : RS97ThreeFlat F d => AmbientContainedLinePair U),
                f (threeFlatAmbientContainedToGlobalLinePair ⟨s.1, s.2⟩)) =
              ∑ U : RS97ThreeFlat F d, ∑ sU : AmbientContainedLinePair U,
                f (threeFlatAmbientContainedToGlobalLinePair ⟨U, sU⟩)
          rw [Fintype.sum_sigma]

/--
The accepting numerator of the global RS97 line-intersection sampler decomposes
as the sum of accepting numerators of the contained three-flat samplers.
-/
theorem sum_globalLineIntersectingPlanePair_accept_indicator_eq_sum_containedAmbient
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) :
    (∑ g : GlobalLineIntersectingPlanePair F d,
        Probability.propIndicator (rs97PlaneSetPairAccepts T g.1)) =
      ∑ U : RS97ThreeFlat F d,
        ∑ pq : {pq : ContainedPlanePair U // containedCoordinatePairSpace U pq},
          Probability.propIndicator (rs97PlaneSetPairAccepts T (pq.1.1.1, pq.1.2.1)) := by
  classical
  rw [sum_globalLineIntersectingPlanePair_eq_sum_ambientContainedLinePair]
  apply Finset.sum_congr rfl
  intro U _hU
  let e := ambientContainedLinePairEquivContainedCoordinateLinePair (F := F) (d := d) U
  calc
    (∑ sU : AmbientContainedLinePair U,
        Probability.propIndicator
          (rs97PlaneSetPairAccepts T
            (threeFlatAmbientContainedToGlobalLinePair ⟨U, sU⟩).1)) =
        ∑ pq : {pq : ContainedPlanePair U // containedCoordinatePairSpace U pq},
          Probability.propIndicator
            (rs97PlaneSetPairAccepts T
              (threeFlatAmbientContainedToGlobalLinePair ⟨U, e.symm pq⟩).1) := by
          rw [← Equiv.sum_comp e.symm
            (fun sU : AmbientContainedLinePair U =>
              Probability.propIndicator
                (rs97PlaneSetPairAccepts T
                  (threeFlatAmbientContainedToGlobalLinePair ⟨U, sU⟩).1))]
    _ = ∑ pq : {pq : ContainedPlanePair U // containedCoordinatePairSpace U pq},
          Probability.propIndicator (rs97PlaneSetPairAccepts T (pq.1.1.1, pq.1.2.1)) := by
          apply Finset.sum_congr rfl
          intro pq _hpq
          have hpq : e (e.symm pq) = pq := e.apply_symm_apply pq
          rw [← hpq]
          rfl

/--
For every three-flat `U` of `F^d`, the support of the contained coordinate sampler is
equivalent to the sampler space `GlobalLineIntersectingPlanePair F 3` of `F^3`.
-/
noncomputable def containedCoordinateLinePairEquivGlobalLinePairDim3
    (U : RS97ThreeFlat F d) :
    {pq : ContainedPlanePair U // containedCoordinatePairSpace U pq} ≃
      GlobalLineIntersectingPlanePair F 3 where
  toFun pq := ⟨(containedLocalPlane U pq.1.1, containedLocalPlane U pq.1.2), pq.2⟩
  invFun g :=
    ⟨(⟨pushforwardPlaneSet U g.1.1, containsPlane_pushforwardPlaneSet U g.1.1⟩,
      ⟨pushforwardPlaneSet U g.1.2, containsPlane_pushforwardPlaneSet U g.1.2⟩),
      by
        simpa [containedCoordinatePairSpace, containedLocalPlane,
          localPlaneSet_pushforwardPlaneSet] using g.2⟩
  left_inv pq := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      simpa [containedLocalPlane] using pushforwardPlaneSet_localPlaneSet U pq.1.1.1 pq.1.1.2
    · apply Subtype.ext
      simpa [containedLocalPlane] using pushforwardPlaneSet_localPlaneSet U pq.1.2.1 pq.1.2.2
  right_inv g := by
    apply Subtype.ext
    apply Prod.ext
    · simpa [containedLocalPlane] using localPlaneSet_pushforwardPlaneSet U g.1.1
    · simpa [containedLocalPlane] using localPlaneSet_pushforwardPlaneSet U g.1.2

/-- Each three-flat fiber of the sampled-pair decomposition has the `d = 3` sampler cardinality. -/
theorem card_containedCoordinateLinePair_eq_globalLinePairDim3
    (U : RS97ThreeFlat F d) :
    Fintype.card {pq : ContainedPlanePair U // containedCoordinatePairSpace U pq} =
      Fintype.card (GlobalLineIntersectingPlanePair F 3) :=
  Fintype.card_congr (containedCoordinateLinePairEquivGlobalLinePairDim3 U)

/-- The global sampled-pair denominator is a constant fiber count over all three-flats. -/
theorem card_globalLineIntersectingPlanePair_eq_threeFlat_mul_dim3Sampler :
    Fintype.card (GlobalLineIntersectingPlanePair F d) =
      Fintype.card (RS97ThreeFlat F d) * Fintype.card (GlobalLineIntersectingPlanePair F 3) := by
  classical
  rw [card_globalLineIntersectingPlanePair_eq_sum_containedCoordinateLinePair]
  calc
    (∑ U : RS97ThreeFlat F d,
        Fintype.card {pq : ContainedPlanePair U // containedCoordinatePairSpace U pq}) =
        ∑ _U : RS97ThreeFlat F d, Fintype.card (GlobalLineIntersectingPlanePair F 3) := by
          apply Finset.sum_congr rfl
          intro U _hU
          exact card_containedCoordinateLinePair_eq_globalLinePairDim3 U
    _ = Fintype.card (RS97ThreeFlat F d) * Fintype.card (GlobalLineIntersectingPlanePair F 3) := by
          simp [Finset.sum_const, Finset.card_univ]

/--
If the pushed-forward ambient pair accepts, then the corresponding local pair
accepts for the recharted three-flat table.
-/
theorem pairAccepts_rechartTableToThreeFlat_of_ambientPairAccepts
    (U : RS97ThreeFlat F d)
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) {P Q : RS97PlaneSet F 3}
    (haccept : rs97PlaneSetPairAccepts T (pushforwardPlaneSet U P, pushforwardPlaneSet U Q)) :
    rs97PlaneSetPairAccepts (rechartTableToThreeFlat U T r hTdeg) (P, Q) := by
  rcases haccept with ⟨ℓ, hline, hagree⟩
  let Pamb : RS97PlaneSet F d := pushforwardPlaneSet U P
  let Qamb : RS97PlaneSet F d := pushforwardPlaneSet U Q
  let CP : ContainedPlaneSet U := ⟨Pamb, containsPlane_pushforwardPlaneSet U P⟩
  let CQ : ContainedPlaneSet U := ⟨Qamb, containsPlane_pushforwardPlaneSet U Q⟩
  have hspace : containedCoordinatePairSpace U (CP, CQ) :=
    containedCoordinatePairSpace_of_ambient_intersectByLine ⟨ℓ, hline⟩
  have hlocalInter :
      (P.chart : AffPlane F 3).intersectByLine (Q.chart : AffPlane F 3) := by
    simpa [CP, CQ, Pamb, Qamb, containedCoordinatePairSpace, containedLocalPlane,
      localPlaneSet_pushforwardPlaneSet] using hspace
  rcases hlocalInter with ⟨ℓlocal, hlineLocal⟩
  refine ⟨ℓlocal, hlineLocal, ?_⟩
  have hPrest :
      restrictsToPlane
        ((ambientPlaneSetLocalExtension hTdeg Pamb : RS97Encoding F d r) :
          MvPolynomial (Fin d) F)
        (Pamb.chart : AffPlane F d) (T Pamb) := by
    simpa [Pamb, RS97PlaneSet.restrictsTo] using
      ambientPlaneSetLocalExtension_restrictsTo hTdeg Pamb
  have hQrest :
      restrictsToPlane
        ((ambientPlaneSetLocalExtension hTdeg Qamb : RS97Encoding F d r) :
          MvPolynomial (Fin d) F)
        (Qamb.chart : AffPlane F d) (T Qamb) := by
    simpa [Qamb, RS97PlaneSet.restrictsTo] using
      ambientPlaneSetLocalExtension_restrictsTo hTdeg Qamb
  have hPpoints :
      (pushforwardChart U P.chart : AffPlane F d).points =
        (Pamb.chart : AffPlane F d).points := by
    rw [RS97PlaneSet.chart_points]
    rfl
  have hQpoints :
      (pushforwardChart U Q.chart : AffPlane F d).points =
        (Qamb.chart : AffPlane F d).points := by
    rw [RS97PlaneSet.chart_points]
    rfl
  have hambientAgree :
      planesAgreeOnInter
        (restrictToPlanePolynomial
          ((ambientPlaneSetLocalExtension hTdeg Pamb : RS97Encoding F d r) :
            MvPolynomial (Fin d) F)
          (pushforwardChart U P.chart : AffPlane F d))
        (restrictToPlanePolynomial
          ((ambientPlaneSetLocalExtension hTdeg Qamb : RS97Encoding F d r) :
            MvPolynomial (Fin d) F)
          (pushforwardChart U Q.chart : AffPlane F d))
        (pushforwardChart U P.chart : AffPlane F d)
        (pushforwardChart U Q.chart : AffPlane F d) :=
    planesAgreeOnInter_restrictToPlanePolynomial_of_restrictsToPlane
      hPrest hQrest hagree hPpoints hQpoints
  have hlocalAgree :
      planesAgreeOnInter
        (restrictToPlanePolynomial
          ((ambientPlaneSetLocalExtension hTdeg Pamb : RS97Encoding F d r) :
            MvPolynomial (Fin d) F)
          (pushforwardChart U P.chart : AffPlane F d))
        (restrictToPlanePolynomial
          ((ambientPlaneSetLocalExtension hTdeg Qamb : RS97Encoding F d r) :
            MvPolynomial (Fin d) F)
          (pushforwardChart U Q.chart : AffPlane F d))
        (P.chart : AffPlane F 3) (Q.chart : AffPlane F 3) :=
    planesAgreeOnInter_of_pushforwardChart U hambientAgree
  simpa [rechartTableToThreeFlat, Pamb, Qamb] using hlocalAgree

/--
Ambient acceptance of a contained plane pair pulls back to local acceptance for
the recharted three-flat table.
-/
theorem containedPairAccepts_rechartTableToThreeFlat_of_ambientPairAccepts
    (U : RS97ThreeFlat F d)
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) (P Q : ContainedPlaneSet U)
    (haccept : rs97PlaneSetPairAccepts T (P.1, Q.1)) :
    rs97PlaneSetPairAccepts (rechartTableToThreeFlat U T r hTdeg)
      (containedLocalPlane U P, containedLocalPlane U Q) := by
  have haccept' :
      rs97PlaneSetPairAccepts T
        (pushforwardPlaneSet U (containedLocalPlane U P),
          pushforwardPlaneSet U (containedLocalPlane U Q)) := by
    have hPpush : pushforwardPlaneSet U (containedLocalPlane U P) = P.1 := by
      simpa [containedLocalPlane] using pushforwardPlaneSet_localPlaneSet U P.1 P.2
    have hQpush : pushforwardPlaneSet U (containedLocalPlane U Q) = Q.1 := by
      simpa [containedLocalPlane] using pushforwardPlaneSet_localPlaneSet U Q.1 Q.2
    rw [hPpush, hQpush]
    exact haccept
  exact pairAccepts_rechartTableToThreeFlat_of_ambientPairAccepts U hTdeg haccept'

/-- Ambient acceptance event, restricted to ordered plane pairs contained in `U`. -/
def containedAmbientPairAccepts (U : RS97ThreeFlat F d)
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (pq : ContainedPlanePair U) : Prop :=
  rs97PlaneSetPairAccepts T (pq.1.1, pq.2.1)

/-- Acceptance event for the recharted local table `rechartTableToThreeFlat U T r hTdeg`. -/
def containedRechartCoordinatePairAccepts (U : RS97ThreeFlat F d)
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (pq : ContainedPlanePair U) : Prop :=
  rs97PlaneSetPairAccepts (rechartTableToThreeFlat U T r hTdeg)
    (containedLocalPlane U pq.1, containedLocalPlane U pq.2)

/--
Contained ambient acceptance probability, conditioned on the same
line-intersection space as the local coordinate sampler.
-/
def containedAmbientPairAcceptProb (U : RS97ThreeFlat F d)
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) : ℝ :=
  conditionalEventProb (containedCoordinatePairSpace U) (containedAmbientPairAccepts U T)

/-- The global RS97 conditional plane-pair probability as a uniform subtype average. -/
theorem rs97PlaneSetPairAcceptProb_eq_globalLineIntersectingPlanePair_eventProb
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) :
    rs97PlaneSetPairAcceptProb T =
      Probability.eventProb
        (fun g : GlobalLineIntersectingPlanePair F d => rs97PlaneSetPairAccepts T g.1) := by
  classical
  unfold rs97PlaneSetPairAcceptProb GlobalLineIntersectingPlanePair
  exact (eventProb_subtype_eq_conditionalEventProb_noNonempty
    (space := fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
      (pq.1.chart : AffPlane F d).intersectByLine (pq.2.chart : AffPlane F d))
    (event := rs97PlaneSetPairAccepts T)).symm

/-- A contained three-flat conditional probability as a uniform subtype average. -/
theorem containedAmbientPairAcceptProb_eq_containedCoordinateLinePair_eventProb
    (U : RS97ThreeFlat F d) (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) :
    containedAmbientPairAcceptProb U T =
      Probability.eventProb
        (fun pq : {pq : ContainedPlanePair U // containedCoordinatePairSpace U pq} =>
          containedAmbientPairAccepts U T pq.1) := by
  classical
  unfold containedAmbientPairAcceptProb
  exact (eventProb_subtype_eq_conditionalEventProb_noNonempty
    (space := containedCoordinatePairSpace U)
    (event := containedAmbientPairAccepts U T)).symm

/-- Accepting numerator for the ambient table restricted to one three-flat fiber. -/
def containedAmbientAcceptNumerator (U : RS97ThreeFlat F d)
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) : ℝ :=
  ∑ pq : {pq : ContainedPlanePair U // containedCoordinatePairSpace U pq},
    Probability.propIndicator (rs97PlaneSetPairAccepts T (pq.1.1.1, pq.1.2.1))

/-- The contained ambient acceptance probability is its accepting count divided by the
constant `d = 3` fiber size. -/
theorem containedAmbientPairAcceptProb_eq_numerator_div_dim3Sampler
    [Nonempty (GlobalLineIntersectingPlanePair F 3)]
    (U : RS97ThreeFlat F d) (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) :
    containedAmbientPairAcceptProb U T =
      containedAmbientAcceptNumerator U T /
        (Fintype.card (GlobalLineIntersectingPlanePair F 3) : ℝ) := by
  classical
  rw [containedAmbientPairAcceptProb_eq_containedCoordinateLinePair_eventProb]
  unfold Probability.eventProb Probability.avg containedAmbientAcceptNumerator
  rw [card_containedCoordinateLinePair_eq_globalLinePairDim3]
  congr 1

/--
**Sampler decomposition.** The RS97 plane-pair acceptance probability of `T` on `F^d` is the
uniform average over three-flats `U` of the acceptance probability of `T` on the
line-intersecting plane pairs contained in `U`.
-/
theorem rs97PlaneSetPairAcceptProb_eq_avg_containedAmbientPairAcceptProb
    [Nonempty (RS97ThreeFlat F d)] [Nonempty (GlobalLineIntersectingPlanePair F 3)]
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) :
    rs97PlaneSetPairAcceptProb T =
      Probability.avg (fun U : RS97ThreeFlat F d => containedAmbientPairAcceptProb U T) := by
  classical
  let cU : ℝ := Fintype.card (RS97ThreeFlat F d)
  let c3 : ℝ := Fintype.card (GlobalLineIntersectingPlanePair F 3)
  let localNum : RS97ThreeFlat F d → ℝ := fun U => containedAmbientAcceptNumerator U T
  have hcU_ne : cU ≠ 0 := by
    have hpos : 0 < Fintype.card (RS97ThreeFlat F d) :=
      Fintype.card_pos_iff.mpr inferInstance
    unfold cU
    exact_mod_cast (ne_of_gt hpos)
  have hc3_ne : c3 ≠ 0 := by
    have hpos : 0 < Fintype.card (GlobalLineIntersectingPlanePair F 3) :=
      Fintype.card_pos_iff.mpr inferInstance
    unfold c3
    exact_mod_cast (ne_of_gt hpos)
  have hglobal :
      rs97PlaneSetPairAcceptProb T =
        (∑ U : RS97ThreeFlat F d, localNum U) / (cU * c3) := by
    rw [rs97PlaneSetPairAcceptProb_eq_globalLineIntersectingPlanePair_eventProb]
    unfold Probability.eventProb Probability.avg localNum containedAmbientAcceptNumerator cU c3
    change
      (∑ g : GlobalLineIntersectingPlanePair F d,
          Probability.propIndicator (rs97PlaneSetPairAccepts T g.1)) /
          (Fintype.card (GlobalLineIntersectingPlanePair F d) : ℝ) =
        (∑ U : RS97ThreeFlat F d,
          ∑ pq : {pq : ContainedPlanePair U // containedCoordinatePairSpace U pq},
            Probability.propIndicator (rs97PlaneSetPairAccepts T (pq.1.1.1, pq.1.2.1))) /
          ((Fintype.card (RS97ThreeFlat F d) : ℝ) *
            (Fintype.card (GlobalLineIntersectingPlanePair F 3) : ℝ))
    rw [sum_globalLineIntersectingPlanePair_accept_indicator_eq_sum_containedAmbient T]
    rw [card_globalLineIntersectingPlanePair_eq_threeFlat_mul_dim3Sampler]
    rw [Nat.cast_mul]
  have havg :
      Probability.avg (fun U : RS97ThreeFlat F d => containedAmbientPairAcceptProb U T) =
        (∑ U : RS97ThreeFlat F d, localNum U) / (c3 * cU) := by
    unfold Probability.avg
    have hsum :
        (∑ U : RS97ThreeFlat F d, containedAmbientPairAcceptProb U T) =
          (∑ U : RS97ThreeFlat F d, localNum U) / c3 := by
      calc
        (∑ U : RS97ThreeFlat F d, containedAmbientPairAcceptProb U T) =
            ∑ U : RS97ThreeFlat F d, localNum U / c3 := by
              apply Finset.sum_congr rfl
              intro U _hU
              simpa [localNum, c3] using
                containedAmbientPairAcceptProb_eq_numerator_div_dim3Sampler U T
        _ = (∑ U : RS97ThreeFlat F d, localNum U) / c3 := by
              rw [Finset.sum_div]
    rw [hsum]
    unfold cU
    field_simp [hc3_ne]
  rw [hglobal, havg]
  ring

/--
The sampler decomposition `rs97PlaneSetPairAcceptProb_eq_avg_containedAmbientPairAcceptProb`
in dimension `n + 1 ≥ 3`, where both nonemptiness hypotheses hold
(`rs97ThreeFlat_nonempty_dimGe3`, `globalLineIntersectingPlanePair_nonempty_dim3`).
-/
theorem rs97PlaneSetPairAcceptProb_eq_avg_containedAmbientPairAcceptProb_dimGe3
    {n : ℕ} (hn : 2 ≤ n)
    (T : RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F) :
    rs97PlaneSetPairAcceptProb T =
      Probability.avg (fun U : RS97ThreeFlat F (n + 1) => containedAmbientPairAcceptProb U T) := by
  have : Nonempty (RS97ThreeFlat F (n + 1)) :=
    rs97ThreeFlat_nonempty_dimGe3 (F := F) hn
  have : Nonempty (GlobalLineIntersectingPlanePair F 3) :=
    globalLineIntersectingPlanePair_nonempty_dim3 (F := F)
  exact rs97PlaneSetPairAcceptProb_eq_avg_containedAmbientPairAcceptProb (F := F) T

/-- Acceptance probability of the recharted local table in `U`. -/
def containedRechartCoordinatePairAcceptProb (U : RS97ThreeFlat F d)
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RS97PlaneSetTableDegreeLE T r) : ℝ :=
  conditionalEventProb (containedCoordinatePairSpace U)
    (containedRechartCoordinatePairAccepts U T r hTdeg)

/--
On a fixed three-flat, every ambient accepting contained pair is accepted by the
recharted local table.
-/
theorem containedAmbientPairAcceptProb_le_rechartCoordinatePairAcceptProb
    (U : RS97ThreeFlat F d)
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) :
    containedAmbientPairAcceptProb U T ≤
      containedRechartCoordinatePairAcceptProb U T r hTdeg := by
  unfold containedAmbientPairAcceptProb containedRechartCoordinatePairAcceptProb
  exact conditionalEventProb_mono_event (fun pq _hspace haccept =>
    containedPairAccepts_rechartTableToThreeFlat_of_ambientPairAccepts
      U hTdeg pq.1 pq.2 haccept)

/-- Acceptance probability of the coordinate sampler on contained plane pairs. -/
def containedCoordinatePairAcceptProb (U : RS97ThreeFlat F d)
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) : ℝ :=
  conditionalEventProb (containedCoordinatePairSpace U) (containedCoordinatePairAccepts U T)

/-- Same-label probability for a slice-local labeling of contained plane pairs. -/
def containedSliceSameLabelProb {r : ℕ} (U : RS97ThreeFlat F d)
    (A : ContainedPlaneSet U → RS97Encoding F 3 r) : ℝ :=
  conditionalEventProb (containedCoordinatePairSpace U)
    (fun pq : ContainedPlanePair U => A pq.1 = A pq.2)

/-- The contained-coordinate plane sampler is exactly the local `F^3` sampler. -/
theorem containedCoordinatePairAcceptProb_eq_local (U : RS97ThreeFlat F d)
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) :
    containedCoordinatePairAcceptProb U T =
      rs97PlaneSetPairAcceptProb (restrictTableToThreeFlat U T) := by
  classical
  unfold containedCoordinatePairAcceptProb rs97PlaneSetPairAcceptProb
  rw [conditionalEventProb_containedPlanePair_eq_local U]
  congr 1
  · ext pq
    cases pq with
    | mk P Q =>
      have hP :
          containedLocalPlane U ((containedPlaneEquivLocal U).symm P) = P :=
        (containedPlaneEquivLocal U).apply_symm_apply P
      have hQ :
          containedLocalPlane U ((containedPlaneEquivLocal U).symm Q) = Q :=
        (containedPlaneEquivLocal U).apply_symm_apply Q
      change
        ((containedLocalPlane U ((containedPlaneEquivLocal U).symm P)).chart :
            AffPlane F 3).intersectByLine
          ((containedLocalPlane U ((containedPlaneEquivLocal U).symm Q)).chart :
            AffPlane F 3) ↔
          (P.chart : AffPlane F 3).intersectByLine (Q.chart : AffPlane F 3)
      rw [hP, hQ]
  · ext pq
    cases pq with
    | mk P Q =>
      have hP :
          containedLocalPlane U ((containedPlaneEquivLocal U).symm P) = P :=
        (containedPlaneEquivLocal U).apply_symm_apply P
      have hQ :
          containedLocalPlane U ((containedPlaneEquivLocal U).symm Q) = Q :=
        (containedPlaneEquivLocal U).apply_symm_apply Q
      change
        rs97PlaneSetPairAccepts (restrictTableToThreeFlat U T)
            (containedLocalPlane U ((containedPlaneEquivLocal U).symm P),
              containedLocalPlane U ((containedPlaneEquivLocal U).symm Q)) ↔
          rs97PlaneSetPairAccepts (restrictTableToThreeFlat U T) (P, Q)
      rw [hP, hQ]

/-- The recharted contained-coordinate sampler is exactly the local `F^3` sampler. -/
theorem containedRechartCoordinatePairAcceptProb_eq_local (U : RS97ThreeFlat F d)
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RS97PlaneSetTableDegreeLE T r) :
    containedRechartCoordinatePairAcceptProb U T r hTdeg =
      rs97PlaneSetPairAcceptProb (rechartTableToThreeFlat U T r hTdeg) := by
  classical
  unfold containedRechartCoordinatePairAcceptProb rs97PlaneSetPairAcceptProb
  rw [conditionalEventProb_containedPlanePair_eq_local U]
  congr 1
  · ext pq
    cases pq with
    | mk P Q =>
      have hP :
          containedLocalPlane U ((containedPlaneEquivLocal U).symm P) = P :=
        (containedPlaneEquivLocal U).apply_symm_apply P
      have hQ :
          containedLocalPlane U ((containedPlaneEquivLocal U).symm Q) = Q :=
        (containedPlaneEquivLocal U).apply_symm_apply Q
      change
        ((containedLocalPlane U ((containedPlaneEquivLocal U).symm P)).chart :
            AffPlane F 3).intersectByLine
          ((containedLocalPlane U ((containedPlaneEquivLocal U).symm Q)).chart :
            AffPlane F 3) ↔
          (P.chart : AffPlane F 3).intersectByLine (Q.chart : AffPlane F 3)
      rw [hP, hQ]
  · ext pq
    cases pq with
    | mk P Q =>
      have hP :
          containedLocalPlane U ((containedPlaneEquivLocal U).symm P) = P :=
        (containedPlaneEquivLocal U).apply_symm_apply P
      have hQ :
          containedLocalPlane U ((containedPlaneEquivLocal U).symm Q) = Q :=
        (containedPlaneEquivLocal U).apply_symm_apply Q
      change
        rs97PlaneSetPairAccepts (rechartTableToThreeFlat U T r hTdeg)
            (containedLocalPlane U ((containedPlaneEquivLocal U).symm P),
              containedLocalPlane U ((containedPlaneEquivLocal U).symm Q)) ↔
          rs97PlaneSetPairAccepts (rechartTableToThreeFlat U T r hTdeg) (P, Q)
      rw [hP, hQ]

/-- Reindexing a slice-local labeling preserves its same-label probability. -/
theorem containedSliceSameLabelProb_eq_local {r : ℕ} (U : RS97ThreeFlat F d)
    (A : RS97PlaneSet F 3 → RS97Encoding F 3 r) :
    containedSliceSameLabelProb U (fun P => A (containedLocalPlane U P)) =
      rs97PlaneSetExtensionSameLabelProb A := by
  classical
  unfold containedSliceSameLabelProb rs97PlaneSetExtensionSameLabelProb
  rw [conditionalEventProb_containedPlanePair_eq_local U]
  congr 1
  · ext pq
    cases pq with
    | mk P Q =>
      have hP :
          containedLocalPlane U ((containedPlaneEquivLocal U).symm P) = P :=
        (containedPlaneEquivLocal U).apply_symm_apply P
      have hQ :
          containedLocalPlane U ((containedPlaneEquivLocal U).symm Q) = Q :=
        (containedPlaneEquivLocal U).apply_symm_apply Q
      change
        ((containedLocalPlane U ((containedPlaneEquivLocal U).symm P)).chart :
            AffPlane F 3).intersectByLine
          ((containedLocalPlane U ((containedPlaneEquivLocal U).symm Q)).chart :
            AffPlane F 3) ↔
          (P.chart : AffPlane F 3).intersectByLine (Q.chart : AffPlane F 3)
      rw [hP, hQ]
  · ext pq
    cases pq with
    | mk P Q =>
      have hP :
          containedLocalPlane U ((containedPlaneEquivLocal U).symm P) = P :=
        (containedPlaneEquivLocal U).apply_symm_apply P
      have hQ :
          containedLocalPlane U ((containedPlaneEquivLocal U).symm Q) = Q :=
        (containedPlaneEquivLocal U).apply_symm_apply Q
      change
        A (containedLocalPlane U ((containedPlaneEquivLocal U).symm P)) =
            A (containedLocalPlane U ((containedPlaneEquivLocal U).symm Q)) ↔
          A P = A Q
      rw [hP, hQ]

/--
If the slice labeling `A` restricts the recharted table on `U`, its same-label probability is
at most the acceptance probability of the recharted table on `U`. Hence a lower bound on the
same-label probability of such a labeling is also a lower bound on the recharted slice
acceptance probability.
-/
theorem containedSliceSameLabelProb_le_rechartCoordinatePairAcceptProb
    (U : RS97ThreeFlat F d)
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (A : ContainedPlaneSet U → RS97Encoding F 3 r)
    (hA : ∀ P : ContainedPlaneSet U,
      (containedLocalPlane U P).restrictsTo (rechartTableToThreeFlat U T r hTdeg) (A P)) :
    containedSliceSameLabelProb U A ≤
      containedRechartCoordinatePairAcceptProb U T r hTdeg := by
  unfold containedSliceSameLabelProb containedRechartCoordinatePairAcceptProb
  refine conditionalEventProb_mono_event ?_
  intro pq hspace hsame
  unfold containedRechartCoordinatePairAccepts
  refine rs97PlaneSetPairAccepts_of_common_encoding (g := A pq.1) hspace (hA pq.1) ?_
  rw [hsame]
  exact hA pq.2

/-- Low-degree bounds are preserved by restricting the plane table to a three-flat. -/
theorem restrictTableToThreeFlat_degreeLE (U : RS97ThreeFlat F d)
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) :
    RS97PlaneSetTableDegreeLE (restrictTableToThreeFlat U T) r := by
  intro Q
  exact hTdeg (pushforwardPlaneSet U Q)

/--
The `d = 3` RS97 Theorem 10 (`rs97_theorem10_dim3_strong_explicit`) applied to the table
`restrictTableToThreeFlat U T` on a three-flat `U`: if its plane-pair acceptance probability is
at least `gamma`, it is globally consistent at level `gamma - 8 * sqrt (alphaPlus r)`.
-/
theorem theorem10_on_threeFlat (U : RS97ThreeFlat F d)
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ} {gamma : ℝ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (hpw : gamma ≤ rs97PlaneSetPairAcceptProb (restrictTableToThreeFlat U T)) :
    rs97PlaneSetGloballyConsistentAtLeast (r := r) (restrictTableToThreeFlat U T)
      (gamma - 8 * Real.sqrt (alphaPlus (F := F) r)) :=
  rs97_theorem10_dim3_strong_explicit
    (restrictTableToThreeFlat U T) r (restrictTableToThreeFlat_degreeLE U hTdeg) hpw

/--
The `d = 3` Theorem 10 applied to the recharted slice table `rechartTableToThreeFlat U T r
hTdeg`: acceptance probability at least `gamma` gives global consistency at level
`gamma - 8 * sqrt (alphaPlus r)`.
-/
theorem theorem10_on_threeFlat_rechart (U : RS97ThreeFlat F d)
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ} {gamma : ℝ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (hpw : gamma ≤ rs97PlaneSetPairAcceptProb (rechartTableToThreeFlat U T r hTdeg)) :
    rs97PlaneSetGloballyConsistentAtLeast (r := r) (rechartTableToThreeFlat U T r hTdeg)
      (gamma - 8 * Real.sqrt (alphaPlus (F := F) r)) :=
  rs97_theorem10_dim3_strong_explicit
    (rechartTableToThreeFlat U T r hTdeg) r
    (rechartTableToThreeFlat_degreeLE U hTdeg) hpw

/--
The `d = 3` conclusion as a labeling of the planes of `F^d` contained in `U`: if the contained
coordinate acceptance probability is at least `gamma`, some labeling `A` of the contained
planes by encodings on `F^3` restricts the table `restrictTableToThreeFlat U T` and has
same-label probability at least `gamma - 8 * sqrt (alphaPlus r)`.
-/
theorem containedSliceConsistentAtLeast_of_threeFlat
    (U : RS97ThreeFlat F d)
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ} {gamma : ℝ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (hpw : gamma ≤ containedCoordinatePairAcceptProb U T) :
    ∃ A : ContainedPlaneSet U → RS97Encoding F 3 r,
      (∀ P : ContainedPlaneSet U,
        (containedLocalPlane U P).restrictsTo (restrictTableToThreeFlat U T) (A P)) ∧
      gamma - 8 * Real.sqrt (alphaPlus (F := F) r) ≤
        containedSliceSameLabelProb U A := by
  rw [containedCoordinatePairAcceptProb_eq_local U T] at hpw
  rcases theorem10_on_threeFlat U hTdeg hpw with ⟨A, hA, hmass⟩
  refine ⟨fun P => A (containedLocalPlane U P), ?_, ?_⟩
  · intro P
    exact hA (containedLocalPlane U P)
  · rw [containedSliceSameLabelProb_eq_local U A]
    exact hmass

/--
The recharted form of `containedSliceConsistentAtLeast_of_threeFlat`: acceptance probability
at least `gamma` for the recharted table gives a labeling of the contained planes that
restricts the recharted table and has same-label probability at least
`gamma - 8 * sqrt (alphaPlus r)`.
-/
theorem containedRechartSliceConsistentAtLeast_of_threeFlat
    (U : RS97ThreeFlat F d)
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ} {gamma : ℝ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (hpw : gamma ≤ containedRechartCoordinatePairAcceptProb U T r hTdeg) :
    ∃ A : ContainedPlaneSet U → RS97Encoding F 3 r,
      (∀ P : ContainedPlaneSet U,
        (containedLocalPlane U P).restrictsTo
          (rechartTableToThreeFlat U T r hTdeg) (A P)) ∧
      gamma - 8 * Real.sqrt (alphaPlus (F := F) r) ≤
        containedSliceSameLabelProb U A := by
  rw [containedRechartCoordinatePairAcceptProb_eq_local U T r hTdeg] at hpw
  rcases theorem10_on_threeFlat_rechart U hTdeg hpw with ⟨A, hA, hmass⟩
  refine ⟨fun P => A (containedLocalPlane U P), ?_, ?_⟩
  · intro P
    exact hA (containedLocalPlane U P)
  · rw [containedSliceSameLabelProb_eq_local U A]
    exact hmass

/--
The conclusion of `containedRechartSliceConsistentAtLeast_of_threeFlat` from the hypothesis
that `T` itself accepts contained pairs of `U` with probability at least `gamma`.
-/
theorem containedRechartSliceConsistentAtLeast_of_ambient_threeFlat
    (U : RS97ThreeFlat F d)
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ} {gamma : ℝ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (hpw : gamma ≤ containedAmbientPairAcceptProb U T) :
    ∃ A : ContainedPlaneSet U → RS97Encoding F 3 r,
      (∀ P : ContainedPlaneSet U,
        (containedLocalPlane U P).restrictsTo
          (rechartTableToThreeFlat U T r hTdeg) (A P)) ∧
      gamma - 8 * Real.sqrt (alphaPlus (F := F) r) ≤
        containedSliceSameLabelProb U A := by
  exact containedRechartSliceConsistentAtLeast_of_threeFlat U hTdeg
    (hpw.trans (containedAmbientPairAcceptProb_le_rechartCoordinatePairAcceptProb U hTdeg))

/--
A labeling family on all three-flats at once: there are labelings `A U` of the planes contained
in each `U`, restricting `restrictTableToThreeFlat U T`, whose same-label probability on `U` is
at least the contained coordinate acceptance probability on `U` minus `8 * sqrt (alphaPlus r)`.

The labels have type `RS97Encoding F 3 r` and are attached to planes of `F^d` only together
with the three-flat containing them. The general-dimension Theorem 10 further requires
combining these families across overlapping three-flats into labels of type
`RS97Encoding F d r`.
-/
theorem exists_containedSliceLabelFamily_of_threeFlat
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) :
    ∃ A : ∀ U : RS97ThreeFlat F d, ContainedPlaneSet U → RS97Encoding F 3 r,
      ∀ U : RS97ThreeFlat F d,
        (∀ P : ContainedPlaneSet U,
          (containedLocalPlane U P).restrictsTo (restrictTableToThreeFlat U T) (A U P)) ∧
        containedCoordinatePairAcceptProb U T - 8 * Real.sqrt (alphaPlus (F := F) r) ≤
          containedSliceSameLabelProb U (A U) := by
  classical
  choose A hA using fun U : RS97ThreeFlat F d =>
    containedSliceConsistentAtLeast_of_threeFlat U hTdeg (le_rfl :
      containedCoordinatePairAcceptProb U T ≤ containedCoordinatePairAcceptProb U T)
  exact ⟨A, hA⟩

/--
The recharted labeling family on all three-flats at once: labelings `A U` restricting the
recharted table on each `U`, with same-label probability on `U` at least the acceptance
probability of `T` on contained pairs of `U` minus `8 * sqrt (alphaPlus r)`.
-/
theorem exists_containedRechartSliceLabelFamily_of_ambient_threeFlat
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) :
    ∃ A : ∀ U : RS97ThreeFlat F d, ContainedPlaneSet U → RS97Encoding F 3 r,
      ∀ U : RS97ThreeFlat F d,
        (∀ P : ContainedPlaneSet U,
          (containedLocalPlane U P).restrictsTo
            (rechartTableToThreeFlat U T r hTdeg) (A U P)) ∧
        containedAmbientPairAcceptProb U T - 8 * Real.sqrt (alphaPlus (F := F) r) ≤
          containedSliceSameLabelProb U (A U) := by
  classical
  choose A hA using fun U : RS97ThreeFlat F d =>
    containedRechartSliceConsistentAtLeast_of_ambient_threeFlat U hTdeg (le_rfl :
      containedAmbientPairAcceptProb U T ≤ containedAmbientPairAcceptProb U T)
  exact ⟨A, hA⟩

/--
Averaged form of `exists_containedSliceLabelFamily_of_threeFlat`: the average over three-flats
of the same-label probability of the family is at least the average contained coordinate
acceptance probability minus `8 * sqrt (alphaPlus r)`.
-/
theorem exists_containedSliceLabelFamily_avg_sameLabel_ge
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) :
    ∃ A : ∀ U : RS97ThreeFlat F d, ContainedPlaneSet U → RS97Encoding F 3 r,
      (∀ U : RS97ThreeFlat F d, ∀ P : ContainedPlaneSet U,
        (containedLocalPlane U P).restrictsTo (restrictTableToThreeFlat U T) (A U P)) ∧
      Probability.avg (fun U : RS97ThreeFlat F d => containedCoordinatePairAcceptProb U T) -
          8 * Real.sqrt (alphaPlus (F := F) r) ≤
        Probability.avg (fun U : RS97ThreeFlat F d => containedSliceSameLabelProb U (A U)) := by
  classical
  rcases exists_containedSliceLabelFamily_of_threeFlat hTdeg with ⟨A, hA⟩
  let loss : ℝ := 8 * Real.sqrt (alphaPlus (F := F) r)
  have hloss_nonneg : 0 ≤ loss := by
    exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  refine ⟨A, ?_, ?_⟩
  · intro U P
    exact (hA U).1 P
  · by_cases hslice : Nonempty (RS97ThreeFlat F d)
    · have : Nonempty (RS97ThreeFlat F d) := hslice
      have hpoint :
          ∀ U : RS97ThreeFlat F d,
            containedCoordinatePairAcceptProb U T - loss ≤
              containedSliceSameLabelProb U (A U) := by
        intro U
        exact (hA U).2
      have havg :
          Probability.avg (fun U : RS97ThreeFlat F d =>
              containedCoordinatePairAcceptProb U T - loss) ≤
            Probability.avg (fun U : RS97ThreeFlat F d => containedSliceSameLabelProb U (A U)) :=
        Probability.avg_le_avg hpoint
      have hsub :
          Probability.avg (fun U : RS97ThreeFlat F d =>
              containedCoordinatePairAcceptProb U T - loss) =
            Probability.avg (fun U : RS97ThreeFlat F d => containedCoordinatePairAcceptProb U T) -
              loss := by
        rw [Probability.avg_sub, Probability.avg_const]
      rw [hsub] at havg
      simpa [loss] using havg
    · have : IsEmpty (RS97ThreeFlat F d) := ⟨fun U => hslice ⟨U⟩⟩
      simp [Probability.avg]

/--
Averaged form of `exists_containedRechartSliceLabelFamily_of_ambient_threeFlat`: the average
over three-flats of the same-label probability of the recharted family is at least the average
contained acceptance probability of `T` minus `8 * sqrt (alphaPlus r)`.
-/
theorem exists_containedRechartSliceLabelFamily_avg_sameLabel_ge
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) :
    ∃ A : ∀ U : RS97ThreeFlat F d, ContainedPlaneSet U → RS97Encoding F 3 r,
      (∀ U : RS97ThreeFlat F d, ∀ P : ContainedPlaneSet U,
        (containedLocalPlane U P).restrictsTo
          (rechartTableToThreeFlat U T r hTdeg) (A U P)) ∧
      Probability.avg (fun U : RS97ThreeFlat F d => containedAmbientPairAcceptProb U T) -
          8 * Real.sqrt (alphaPlus (F := F) r) ≤
        Probability.avg (fun U : RS97ThreeFlat F d => containedSliceSameLabelProb U (A U)) := by
  classical
  rcases exists_containedRechartSliceLabelFamily_of_ambient_threeFlat hTdeg with ⟨A, hA⟩
  let loss : ℝ := 8 * Real.sqrt (alphaPlus (F := F) r)
  refine ⟨A, ?_, ?_⟩
  · intro U P
    exact (hA U).1 P
  · by_cases hslice : Nonempty (RS97ThreeFlat F d)
    · have : Nonempty (RS97ThreeFlat F d) := hslice
      have hpoint :
          ∀ U : RS97ThreeFlat F d,
            containedAmbientPairAcceptProb U T - loss ≤
              containedSliceSameLabelProb U (A U) := by
        intro U
        exact (hA U).2
      have havg :
          Probability.avg (fun U : RS97ThreeFlat F d =>
              containedAmbientPairAcceptProb U T - loss) ≤
            Probability.avg (fun U : RS97ThreeFlat F d => containedSliceSameLabelProb U (A U)) :=
        Probability.avg_le_avg hpoint
      have hsub :
          Probability.avg (fun U : RS97ThreeFlat F d =>
              containedAmbientPairAcceptProb U T - loss) =
            Probability.avg (fun U : RS97ThreeFlat F d => containedAmbientPairAcceptProb U T) -
              loss := by
        rw [Probability.avg_sub, Probability.avg_const]
      rw [hsub] at havg
      simpa [loss] using havg
    · have : IsEmpty (RS97ThreeFlat F d) := ⟨fun U => hslice ⟨U⟩⟩
      simp [Probability.avg]

/--
If the average contained coordinate acceptance probability is at least `gamma`, there is a
labeling family restricting `restrictTableToThreeFlat U T` on every `U` whose average
same-label probability is at least `gamma - 8 * sqrt (alphaPlus r)`.
-/
theorem exists_containedSliceLabelFamily_avg_sameLabel_ge_of_avg_accept
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ} {gamma : ℝ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (havg :
      gamma ≤
        Probability.avg (fun U : RS97ThreeFlat F d => containedCoordinatePairAcceptProb U T)) :
    ∃ A : ∀ U : RS97ThreeFlat F d, ContainedPlaneSet U → RS97Encoding F 3 r,
      (∀ U : RS97ThreeFlat F d, ∀ P : ContainedPlaneSet U,
        (containedLocalPlane U P).restrictsTo (restrictTableToThreeFlat U T) (A U P)) ∧
      gamma - 8 * Real.sqrt (alphaPlus (F := F) r) ≤
        Probability.avg (fun U : RS97ThreeFlat F d => containedSliceSameLabelProb U (A U)) := by
  rcases exists_containedSliceLabelFamily_avg_sameLabel_ge (F := F) hTdeg with ⟨A, hA, hmass⟩
  refine ⟨A, hA, ?_⟩
  linarith

/--
If the average acceptance probability of `T` on contained pairs is at least `gamma`, there is a
recharted labeling family whose average same-label probability is at least
`gamma - 8 * sqrt (alphaPlus r)`.
-/
theorem exists_containedRechartSliceLabelFamily_avg_sameLabel_ge_of_avg_ambient_accept
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ} {gamma : ℝ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (havg :
      gamma ≤
        Probability.avg (fun U : RS97ThreeFlat F d => containedAmbientPairAcceptProb U T)) :
    ∃ A : ∀ U : RS97ThreeFlat F d, ContainedPlaneSet U → RS97Encoding F 3 r,
      (∀ U : RS97ThreeFlat F d, ∀ P : ContainedPlaneSet U,
        (containedLocalPlane U P).restrictsTo
          (rechartTableToThreeFlat U T r hTdeg) (A U P)) ∧
      gamma - 8 * Real.sqrt (alphaPlus (F := F) r) ≤
        Probability.avg (fun U : RS97ThreeFlat F d => containedSliceSameLabelProb U (A U)) := by
  rcases exists_containedRechartSliceLabelFamily_avg_sameLabel_ge (F := F) hTdeg with
    ⟨A, hA, hmass⟩
  refine ⟨A, hA, ?_⟩
  linarith

/--
If the RS97 plane-pair acceptance probability of `T` is at least `gamma`, there is a recharted
labeling family on all three-flats whose average same-label probability is at least
`gamma - 8 * sqrt (alphaPlus r)`. The sampler decomposition turns the hypothesis into the
averaged one of `exists_containedRechartSliceLabelFamily_avg_sameLabel_ge_of_avg_ambient_accept`.
-/
theorem exists_containedRechartSliceLabelFamily_avg_sameLabel_ge_of_global_accept
    [Nonempty (RS97ThreeFlat F d)] [Nonempty (GlobalLineIntersectingPlanePair F 3)]
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ} {gamma : ℝ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (hpw : gamma ≤ rs97PlaneSetPairAcceptProb T) :
    ∃ A : ∀ U : RS97ThreeFlat F d, ContainedPlaneSet U → RS97Encoding F 3 r,
      (∀ U : RS97ThreeFlat F d, ∀ P : ContainedPlaneSet U,
        (containedLocalPlane U P).restrictsTo
          (rechartTableToThreeFlat U T r hTdeg) (A U P)) ∧
      gamma - 8 * Real.sqrt (alphaPlus (F := F) r) ≤
        Probability.avg (fun U : RS97ThreeFlat F d => containedSliceSameLabelProb U (A U)) := by
  refine exists_containedRechartSliceLabelFamily_avg_sameLabel_ge_of_avg_ambient_accept
    (F := F) hTdeg ?_
  rwa [← rs97PlaneSetPairAcceptProb_eq_avg_containedAmbientPairAcceptProb T]

/--
`exists_containedRechartSliceLabelFamily_avg_sameLabel_ge_of_global_accept` in dimension
`n + 1 ≥ 3`, where the nonemptiness hypotheses hold.
-/
theorem exists_containedRechartSliceLabelFamily_avg_sameLabel_ge_of_global_accept_dimGe3
    {n : ℕ} (hn : 2 ≤ n)
    {T : RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F} {r : ℕ} {gamma : ℝ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (hpw : gamma ≤ rs97PlaneSetPairAcceptProb T) :
    ∃ A : ∀ U : RS97ThreeFlat F (n + 1), ContainedPlaneSet U → RS97Encoding F 3 r,
      (∀ U : RS97ThreeFlat F (n + 1), ∀ P : ContainedPlaneSet U,
        (containedLocalPlane U P).restrictsTo
          (rechartTableToThreeFlat U T r hTdeg) (A U P)) ∧
      gamma - 8 * Real.sqrt (alphaPlus (F := F) r) ≤
        Probability.avg (fun U : RS97ThreeFlat F (n + 1) =>
          containedSliceSameLabelProb U (A U)) := by
  have : Nonempty (RS97ThreeFlat F (n + 1)) :=
    rs97ThreeFlat_nonempty_dimGe3 (F := F) hn
  have : Nonempty (GlobalLineIntersectingPlanePair F 3) :=
    globalLineIntersectingPlanePair_nonempty_dim3 (F := F)
  exact exists_containedRechartSliceLabelFamily_avg_sameLabel_ge_of_global_accept
    (F := F) hTdeg hpw

/-- If a finite average is at least `a`, some point is at least `a`. -/
lemma exists_ge_of_le_ust_avg {α : Type*} [Fintype α] [Nonempty α]
    {f : α → ℝ} {a : ℝ} (havg : a ≤ Probability.avg f) :
    ∃ x : α, a ≤ f x := by
  classical
  by_contra hnone
  have hall_lt : ∀ x : α, f x < a := by
    intro x
    exact lt_of_not_ge (by
      intro hx
      exact hnone ⟨x, hx⟩)
  have hsum_lt : (∑ x : α, f x) < ∑ _x : α, a := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact @Finset.univ_nonempty α _ inferInstance
    · intro x _
      exact hall_lt x
  have hcard_pos_nat : 0 < Fintype.card α :=
    Fintype.card_pos_iff.mpr inferInstance
  have hcard_pos : (0 : ℝ) < Fintype.card α := by
    exact_mod_cast hcard_pos_nat
  have havg_lt : Probability.avg f < a := by
    have hsum_lt' :
        (∑ x : α, f x) < (Fintype.card α : ℝ) * a := by
      simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum_lt
    unfold Probability.avg
    rw [div_lt_iff₀ hcard_pos]
    nlinarith
  exact (not_lt_of_ge havg) havg_lt

/--
**A good three-flat.**

If the RS97 plane-pair test on `F^(n+1)`, `n + 1 ≥ 3`, accepts `T` with probability at least
`gamma`, then some three-flat `U` carries a labeling of its contained planes by encodings on
`F^3` that restricts the recharted table on `U` and has same-label probability at least
`gamma - 8 * sqrt (alphaPlus r)`. The general-dimension Theorem 10 further requires stitching
such local labels across overlapping three-flats into one family of degree-`≤ r` encodings on
`F^(n+1)`.
-/
theorem exists_good_containedRechartSlice_of_global_accept_dimGe3
    {n : ℕ} (hn : 2 ≤ n)
    {T : RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F} {r : ℕ} {gamma : ℝ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (hpw : gamma ≤ rs97PlaneSetPairAcceptProb T) :
    ∃ U : RS97ThreeFlat F (n + 1),
      ∃ A : ContainedPlaneSet U → RS97Encoding F 3 r,
        (∀ P : ContainedPlaneSet U,
          (containedLocalPlane U P).restrictsTo
            (rechartTableToThreeFlat U T r hTdeg) (A P)) ∧
        gamma - 8 * Real.sqrt (alphaPlus (F := F) r) ≤
          containedSliceSameLabelProb U A := by
  have : Nonempty (RS97ThreeFlat F (n + 1)) :=
    rs97ThreeFlat_nonempty_dimGe3 (F := F) hn
  rcases exists_containedRechartSliceLabelFamily_avg_sameLabel_ge_of_global_accept_dimGe3
      (F := F) hn hTdeg hpw with
    ⟨A, hA, hmass⟩
  rcases exists_ge_of_le_ust_avg
      (f := fun U : RS97ThreeFlat F (n + 1) => containedSliceSameLabelProb U (A U))
      hmass with
    ⟨U, hU⟩
  exact ⟨U, A U, hA U, hU⟩

end RS97ThreeFlat

end

end
end PCP.RazSafra
