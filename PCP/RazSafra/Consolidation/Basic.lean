import PCP.RazSafra.KFlat.Chart
import PCP.RazSafra.KFlat.Sampler
import PCP.RazSafra.KFlat.Transport
import PCP.RazSafra.KFlat.Lift
import PCP.RazSafra.Consolidation.SliceVanishing
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Flat intersections, vanishing hyperplane flats and the stitching count

Definitions and counting facts for combining encodings on `k`-flats into one encoding of the
whole space, the step that the general-dimension proof of Theorem 10 of Raz–Safra (RS97),
*A Sub-Constant Error-Probability Low-Degree Test*, needs on top of the case `d = 3`.  The file
contains:

* averaged conditional probabilities over `k`-flats equal event probabilities on the
  sampled-pair incidence space (`avg_conditional_eq_eventProb_sigma`);
* slice values of flat labels and the agreement relation `NodeAgree` between labels on two
  flats, with shadows `restrictEncodingToFlat` of an ambient encoding;
* intersections of non-parallel hyperplanes and of transversal flats, and pullbacks of
  subflats to flat coordinates;
* a bound on the number of hyperplane flats on which a polynomial vanishes identically
  (`card_vanishing_hyperplaneFlats_le`), and divisibility by the cut polynomial of a hyperplane
  flat (`flatCutPoly_dvd_of_vanishing`), giving `eq_of_eval_eq_on_flats`;
* the stitching bound `stitchClaim3_transversal_card_le`.
-/

namespace PCP.RazSafra
section

open scoped BigOperators
open Grassmann.Affine

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {d k : ℕ}

/--
The average of fiberwise event probabilities over a constant-fiber sigma
type is the event probability on the sigma type.
-/
lemma avg_eventProb_eq_eventProb_sigma {α : Type*} [Fintype α] [Nonempty α]
    {β : α → Type*} [∀ a, Fintype (β a)] {c : ℕ}
    (hc : ∀ a, Fintype.card (β a) = c) (hc0 : 0 < c)
    (E : ∀ a, β a → Prop) :
    Probability.avg (fun a => Probability.eventProb (E a)) =
      Probability.eventProb (fun s : Σ a, β a => E s.1 s.2) := by
  classical
  have hcard : Fintype.card (Σ a, β a) = Fintype.card α * c := by
    rw [Fintype.card_sigma]
    rw [Finset.sum_congr rfl (fun a _ => hc a)]
    simp [Finset.sum_const, Finset.card_univ, mul_comm]
  have hα_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc0
  unfold Probability.avg Probability.eventProb Probability.avg
  rw [hcard]
  rw [show (∑ ω : Σ a, β a,
      if (fun s : Σ a, β a => E s.1 s.2) ω then (1 : ℝ) else 0) =
      ∑ a : α, ∑ b : β a, if E a b then (1 : ℝ) else 0 from by
    rw [Fintype.sum_sigma]]
  rw [Finset.sum_congr rfl (fun a _ => by rw [hc a])]
  rw [← Finset.sum_div]
  push_cast
  field_simp

namespace RS97KFlat

/--
Averaged contained conditional probabilities over all `k`-flats equal the
event probability on the sampled-pair incidence space, for any
flat-dependent pair event.
-/
theorem avg_conditional_eq_eventProb_sigma
    [Nonempty (RS97KFlat F d k)]
    [Nonempty (RS97ThreeFlat.GlobalLineIntersectingPlanePair F k)]
    (E : ∀ H : RS97KFlat F d k, ContainedPlanePair H → Prop) :
    Probability.avg (fun H : RS97KFlat F d k =>
        conditionalEventProb (containedCoordinatePairSpace H) (E H)) =
      Probability.eventProb (fun s : Σ H : RS97KFlat F d k,
          {pq : ContainedPlanePair H // containedCoordinatePairSpace H pq} =>
        E s.1 s.2.1) := by
  classical
  have hper : ∀ H : RS97KFlat F d k,
      conditionalEventProb (containedCoordinatePairSpace H) (E H) =
        Probability.eventProb
          (fun pq : {pq : ContainedPlanePair H // containedCoordinatePairSpace H pq} =>
            E H pq.1) := by
    intro H
    exact (eventProb_subtype_eq_conditionalEventProb_noNonempty
      (space := containedCoordinatePairSpace H) (event := E H)).symm
  rw [show (fun H : RS97KFlat F d k =>
      conditionalEventProb (containedCoordinatePairSpace H) (E H)) =
      (fun H : RS97KFlat F d k =>
        Probability.eventProb
          (fun pq : {pq : ContainedPlanePair H // containedCoordinatePairSpace H pq} =>
            E H pq.1)) from funext hper]
  refine avg_eventProb_eq_eventProb_sigma
    (c := Fintype.card (RS97ThreeFlat.GlobalLineIntersectingPlanePair F k))
    (fun H => card_containedCoordinateLinePair_eq_globalLinePair H)
    (Fintype.card_pos_iff.mpr inferInstance) _

/-! ### Slice values and agreement of flat labels -/

/-- The value of a `k`-flat slice label at an ambient point of its flat. -/
noncomputable def sliceValueAt (H : RS97KFlat F d k) {r : ℕ}
    (g : RS97Encoding F k r) {x : Fin d → F} (hx : x ∈ H.carrier) : F :=
  MvPolynomial.eval (pointCoord H x hx) (g : MvPolynomial (Fin k) F)

/--
Two flat labels agree as functions on the overlap of their flats.  For
parallel flats this is vacuous; for equal flats it is value equality.
-/
def NodeAgree (H₁ H₂ : RS97KFlat F d k) {r : ℕ}
    (g₁ g₂ : RS97Encoding F k r) : Prop :=
  ∀ x : Fin d → F, ∀ hx₁ : x ∈ H₁.carrier, ∀ hx₂ : x ∈ H₂.carrier,
    sliceValueAt H₁ g₁ hx₁ = sliceValueAt H₂ g₂ hx₂

/-- The slice value of a shadow is the ambient value. -/
theorem sliceValueAt_restrictEncodingToFlat (H : RS97KFlat F d k) {r : ℕ}
    (G : RS97Encoding F d r) {x : Fin d → F} (hx : x ∈ H.carrier) :
    sliceValueAt H (restrictEncodingToFlat H G) hx =
      MvPolynomial.eval x (G : MvPolynomial (Fin d) F) := by
  unfold sliceValueAt
  rw [eval_restrictEncodingToFlat, pointAt_pointCoord]

/-- Two shadows of one ambient encoding agree on the overlap. -/
theorem nodeAgree_of_shadows {H₁ H₂ : RS97KFlat F d k} {r : ℕ}
    {g₁ g₂ : RS97Encoding F k r} {G : RS97Encoding F d r}
    (h₁ : restrictEncodingToFlat H₁ G = g₁)
    (h₂ : restrictEncodingToFlat H₂ G = g₂) :
    NodeAgree H₁ H₂ g₁ g₂ := by
  intro x hx₁ hx₂
  rw [← h₁, ← h₂, sliceValueAt_restrictEncodingToFlat,
    sliceValueAt_restrictEncodingToFlat]

/-- The ambient lift is injective (it has a left inverse). -/
theorem liftEncoding_injective (U : RS97KFlat F d k) {r : ℕ} :
    Function.Injective (liftEncoding (r := r) U) :=
  Function.LeftInverse.injective (restrictEncodingToFlat_liftEncoding U)

/--
**Shadows of table labels explain the table.**  If an ambient encoding's
shadow on a flat equals a slice label that explains the recharted entry of a
contained plane, then the ambient encoding explains the original table entry
of that plane.
-/
theorem restrictsTo_of_shadow (H : RS97KFlat F d k)
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) (P : ContainedPlaneSet H)
    {G : RS97Encoding F d r} {g : RS97Encoding F k r}
    (hg : (containedLocalPlane H P).restrictsTo
      (rechartTableToKFlat H T r hTdeg) g)
    (hshadow : restrictEncodingToFlat H G = g) :
    P.1.restrictsTo T G := by
  have hlift := liftEncoding_restrictsTo H hTdeg P hg
  intro st
  have hxP : (P.1.chart : AffPlane F d).pointAt st ∈ P.1.1 :=
    chart_pointAt_mem_plane P.1 st
  have hxH : (P.1.chart : AffPlane F d).pointAt st ∈ H.carrier := P.2 _ hxP
  calc
    MvPolynomial.eval ((P.1.chart : AffPlane F d).pointAt st)
        (G : MvPolynomial (Fin d) F) =
        sliceValueAt H (restrictEncodingToFlat H G) hxH :=
      (sliceValueAt_restrictEncodingToFlat H G hxH).symm
    _ = MvPolynomial.eval (pointCoord H _ hxH) (g : MvPolynomial (Fin k) F) := by
      rw [hshadow]
      rfl
    _ = MvPolynomial.eval ((P.1.chart : AffPlane F d).pointAt st)
          ((liftEncoding H g : RS97Encoding F d r) : MvPolynomial (Fin d) F) :=
      (eval_liftEncoding_of_mem_carrier H g hxH).symm
    _ = MvPolynomial.eval st (T P.1) := hlift st

/-! ### Intersection of non-parallel hyperplanes

Two hyperplanes with distinct directions intersect in a `(d - 2)`-flat —
the comparison locus of the node agreement relation.
-/

/-- Distinct hyperplane directions span everything. -/
theorem hyperplane_dir_sup_eq_top {H₁ H₂ : RS97KFlat F d (d - 1)}
    (hd2 : 2 ≤ d) (hne : H₁.dir.carrier ≠ H₂.dir.carrier) :
    H₁.dir.carrier ⊔ H₂.dir.carrier = ⊤ := by
  have hfin : Module.finrank F (Fin d → F) = d := Module.finrank_fin_fun F
  have h1 : Module.finrank F H₁.dir.carrier = d - 1 := H₁.dir.finrank_eq
  have h2 : Module.finrank F H₂.dir.carrier = d - 1 := H₂.dir.finrank_eq
  have hnle : ¬ H₂.dir.carrier ≤ H₁.dir.carrier := by
    intro hle
    refine hne (Submodule.eq_of_le_of_finrank_le hle ?_).symm
    exact le_of_eq (h1.trans h2.symm)
  have hlt : H₁.dir.carrier < H₁.dir.carrier ⊔ H₂.dir.carrier := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro heq
    apply hnle
    exact heq ▸ (le_sup_right :
      H₂.dir.carrier ≤ H₁.dir.carrier ⊔ H₂.dir.carrier)
  have hrank_lt : d - 1 <
      Module.finrank F
        (H₁.dir.carrier ⊔ H₂.dir.carrier : Submodule F (Fin d → F)) :=
    lt_of_eq_of_lt h1.symm (Submodule.finrank_lt_finrank_of_lt hlt)
  have hle : Module.finrank F
      (H₁.dir.carrier ⊔ H₂.dir.carrier : Submodule F (Fin d → F)) ≤ d :=
    le_trans (Submodule.finrank_le _) (le_of_eq hfin)
  apply Submodule.eq_top_of_finrank_eq
  rw [hfin]
  omega

/-- The intersection of distinct hyperplane directions has corank two. -/
theorem hyperplane_dir_inf_finrank {H₁ H₂ : RS97KFlat F d (d - 1)}
    (hd2 : 2 ≤ d) (hne : H₁.dir.carrier ≠ H₂.dir.carrier) :
    Module.finrank F
      (H₁.dir.carrier ⊓ H₂.dir.carrier : Submodule F (Fin d → F)) = d - 2 := by
  have hfin : Module.finrank F (Fin d → F) = d := Module.finrank_fin_fun F
  have h1 : Module.finrank F H₁.dir.carrier = d - 1 := H₁.dir.finrank_eq
  have h2 : Module.finrank F H₂.dir.carrier = d - 1 := H₂.dir.finrank_eq
  have hsum :=
    Submodule.finrank_sup_add_finrank_inf_eq H₁.dir.carrier H₂.dir.carrier
  have hsup_rank : Module.finrank F
      (H₁.dir.carrier ⊔ H₂.dir.carrier : Submodule F (Fin d → F)) = d := by
    rw [hyperplane_dir_sup_eq_top hd2 hne, finrank_top, hfin]
  omega

/-- A common point of two non-parallel hyperplanes. -/
theorem exists_mem_inter_of_dir_ne {H₁ H₂ : RS97KFlat F d (d - 1)}
    (hd2 : 2 ≤ d) (hne : H₁.dir.carrier ≠ H₂.dir.carrier) :
    ∃ x : Fin d → F, x ∈ H₁.carrier ∧ x ∈ H₂.carrier := by
  have hsup := hyperplane_dir_sup_eq_top hd2 hne
  have hmem : CarrierAffFlat.rep H₂ - CarrierAffFlat.rep H₁ ∈
      H₁.dir.carrier ⊔ H₂.dir.carrier := by
    rw [hsup]
    exact Submodule.mem_top
  obtain ⟨v₁, hv₁, v₂, hv₂, hsum⟩ := Submodule.mem_sup.mp hmem
  refine ⟨CarrierAffFlat.rep H₁ + v₁, ?_, ?_⟩
  · exact CarrierAffFlat.add_dir_mem_carrier (CarrierAffFlat.mk_rep H₁) hv₁
  · have hx : CarrierAffFlat.rep H₁ + v₁ = CarrierAffFlat.rep H₂ + (-v₂) := by
      linear_combination hsum
    rw [hx]
    exact CarrierAffFlat.add_dir_mem_carrier (CarrierAffFlat.mk_rep H₂)
      (H₂.dir.carrier.neg_mem hv₂)

/-- The `(d - 2)`-flat in which two non-parallel hyperplanes intersect. -/
noncomputable def hyperplaneInterFlat {H₁ H₂ : RS97KFlat F d (d - 1)}
    (hd2 : 2 ≤ d) (hne : H₁.dir.carrier ≠ H₂.dir.carrier) :
    RS97KFlat F d (d - 2) :=
  ⟨⟨H₁.dir.carrier ⊓ H₂.dir.carrier, hyperplane_dir_inf_finrank hd2 hne⟩,
    Submodule.Quotient.mk (Classical.choose (exists_mem_inter_of_dir_ne hd2 hne))⟩

/-- The intersection flat's carrier is exactly the carrier intersection. -/
theorem mem_hyperplaneInterFlat_iff {H₁ H₂ : RS97KFlat F d (d - 1)}
    (hd2 : 2 ≤ d) (hne : H₁.dir.carrier ≠ H₂.dir.carrier) (y : Fin d → F) :
    y ∈ (hyperplaneInterFlat hd2 hne).carrier ↔
      y ∈ H₁.carrier ∧ y ∈ H₂.carrier := by
  obtain ⟨hx₁, hx₂⟩ := Classical.choose_spec (exists_mem_inter_of_dir_ne hd2 hne)
  set x : Fin d → F := Classical.choose (exists_mem_inter_of_dir_ne hd2 hne)
  constructor
  · intro hy
    have hquot :
        Submodule.Quotient.mk
            (p := H₁.dir.carrier ⊓ H₂.dir.carrier) y =
          Submodule.Quotient.mk
            (p := H₁.dir.carrier ⊓ H₂.dir.carrier) x := hy
    have hsub := (Submodule.Quotient.eq
      (p := H₁.dir.carrier ⊓ H₂.dir.carrier)).mp hquot
    constructor
    · have hmem := CarrierAffFlat.add_dir_mem_carrier hx₁ hsub.1
      have hyx : x + (y - x) = y := by abel
      rwa [hyx] at hmem
    · have hmem := CarrierAffFlat.add_dir_mem_carrier hx₂ hsub.2
      have hyx : x + (y - x) = y := by abel
      rwa [hyx] at hmem
  · rintro ⟨hy₁, hy₂⟩
    have hsub₁ : y - x ∈ H₁.dir.carrier := by
      have hquot := hy₁.trans hx₁.symm
      exact (Submodule.Quotient.eq (p := H₁.dir.carrier)).mp hquot
    have hsub₂ : y - x ∈ H₂.dir.carrier := by
      have hquot := hy₂.trans hx₂.symm
      exact (Submodule.Quotient.eq (p := H₂.dir.carrier)).mp hquot
    change Submodule.Quotient.mk (p := H₁.dir.carrier ⊓ H₂.dir.carrier) y =
      Submodule.Quotient.mk (p := H₁.dir.carrier ⊓ H₂.dir.carrier) x
    rw [Submodule.Quotient.eq]
    exact ⟨hsub₁, hsub₂⟩

/-- Two `k`-flats with the same direction and a common point are equal. -/
theorem eq_of_dir_eq_of_common_point {U V : RS97KFlat F d k}
    (hdir : U.dir = V.dir) {x : Fin d → F}
    (hxU : x ∈ U.carrier) (hxV : x ∈ V.carrier) :
    U = V := by
  cases U with
  | mk WU cU =>
  cases V with
  | mk WV cV =>
    dsimp [CarrierAffFlat.dir] at hdir
    subst WV
    dsimp [CarrierAffFlat.carrier, CarrierAffFlat.coset, CarrierAffFlat.dir]
      at hxU hxV ⊢
    have hcoset : cU = cV := hxU.symm.trans hxV
    rw [hcoset]

/-! ### Transversal intersections of flats

Flats whose directions span everything intersect in a flat of the expected
dimension.  This generalizes the hyperplane intersection above and provides
the `H₃ ∩ W` fibers of the exact stitching count at the end of this file.
-/

section Transversal

variable {k₁ k₂ m : ℕ} {U₁ : RS97KFlat F d k₁} {U₂ : RS97KFlat F d k₂}

/-- Transversal flats have an intersection direction of the expected rank. -/
theorem dir_inf_finrank_of_sup_eq_top
    (hsup : U₁.dir.carrier ⊔ U₂.dir.carrier = ⊤) (hm : k₁ + k₂ = d + m) :
    Module.finrank F
      (U₁.dir.carrier ⊓ U₂.dir.carrier : Submodule F (Fin d → F)) = m := by
  have hfin : Module.finrank F (Fin d → F) = d := Module.finrank_fin_fun F
  have h1 : Module.finrank F U₁.dir.carrier = k₁ := U₁.dir.finrank_eq
  have h2 : Module.finrank F U₂.dir.carrier = k₂ := U₂.dir.finrank_eq
  have hsum :=
    Submodule.finrank_sup_add_finrank_inf_eq U₁.dir.carrier U₂.dir.carrier
  have hsup_rank : Module.finrank F
      (U₁.dir.carrier ⊔ U₂.dir.carrier : Submodule F (Fin d → F)) = d := by
    rw [hsup, finrank_top, hfin]
  omega

set_option linter.unusedSectionVars false in
/-- Transversal flats share a point. -/
theorem exists_mem_inter_of_sup_eq_top
    (hsup : U₁.dir.carrier ⊔ U₂.dir.carrier = ⊤) :
    ∃ x : Fin d → F, x ∈ U₁.carrier ∧ x ∈ U₂.carrier := by
  classical
  have hmem : CarrierAffFlat.rep U₂ - CarrierAffFlat.rep U₁ ∈
      U₁.dir.carrier ⊔ U₂.dir.carrier := by
    rw [hsup]
    exact Submodule.mem_top
  obtain ⟨v₁, hv₁, v₂, hv₂, hsum⟩ := Submodule.mem_sup.mp hmem
  refine ⟨CarrierAffFlat.rep U₁ + v₁, ?_, ?_⟩
  · exact CarrierAffFlat.add_dir_mem_carrier (CarrierAffFlat.mk_rep U₁) hv₁
  · have hx : CarrierAffFlat.rep U₁ + v₁ = CarrierAffFlat.rep U₂ + (-v₂) := by
      linear_combination hsum
    rw [hx]
    exact CarrierAffFlat.add_dir_mem_carrier (CarrierAffFlat.mk_rep U₂)
      (U₂.dir.carrier.neg_mem hv₂)

/-- The `m`-flat in which two transversal flats intersect. -/
noncomputable def transversalInterFlat
    (hsup : U₁.dir.carrier ⊔ U₂.dir.carrier = ⊤) (hm : k₁ + k₂ = d + m) :
    RS97KFlat F d m :=
  ⟨⟨U₁.dir.carrier ⊓ U₂.dir.carrier, dir_inf_finrank_of_sup_eq_top hsup hm⟩,
    Submodule.Quotient.mk (Classical.choose (exists_mem_inter_of_sup_eq_top hsup))⟩

/-- The transversal intersection flat's carrier is the carrier intersection. -/
theorem mem_transversalInterFlat_iff
    (hsup : U₁.dir.carrier ⊔ U₂.dir.carrier = ⊤) (hm : k₁ + k₂ = d + m)
    (y : Fin d → F) :
    y ∈ (transversalInterFlat hsup hm).carrier ↔
      y ∈ U₁.carrier ∧ y ∈ U₂.carrier := by
  obtain ⟨hx₁, hx₂⟩ := Classical.choose_spec (exists_mem_inter_of_sup_eq_top hsup)
  set x : Fin d → F := Classical.choose (exists_mem_inter_of_sup_eq_top hsup)
  constructor
  · intro hy
    have hquot :
        Submodule.Quotient.mk
            (p := U₁.dir.carrier ⊓ U₂.dir.carrier) y =
          Submodule.Quotient.mk
            (p := U₁.dir.carrier ⊓ U₂.dir.carrier) x := hy
    have hsub := (Submodule.Quotient.eq
      (p := U₁.dir.carrier ⊓ U₂.dir.carrier)).mp hquot
    constructor
    · have hmem := CarrierAffFlat.add_dir_mem_carrier hx₁ hsub.1
      have hyx : x + (y - x) = y := by abel
      rwa [hyx] at hmem
    · have hmem := CarrierAffFlat.add_dir_mem_carrier hx₂ hsub.2
      have hyx : x + (y - x) = y := by abel
      rwa [hyx] at hmem
  · rintro ⟨hy₁, hy₂⟩
    have hsub₁ : y - x ∈ U₁.dir.carrier := by
      have hquot := hy₁.trans hx₁.symm
      exact (Submodule.Quotient.eq (p := U₁.dir.carrier)).mp hquot
    have hsub₂ : y - x ∈ U₂.dir.carrier := by
      have hquot := hy₂.trans hx₂.symm
      exact (Submodule.Quotient.eq (p := U₂.dir.carrier)).mp hquot
    change Submodule.Quotient.mk (p := U₁.dir.carrier ⊓ U₂.dir.carrier) y =
      Submodule.Quotient.mk (p := U₁.dir.carrier ⊓ U₂.dir.carrier) x
    rw [Submodule.Quotient.eq]
    exact ⟨hsub₁, hsub₂⟩

end Transversal

/-! ### Pulling a subflat back through flat coordinates -/

section Pullback

variable {m t : ℕ} (W : RS97KFlat F d m) (V : RS97KFlat F d t)

/-- The coordinate direction of a subflat contained in a host flat. -/
noncomputable def pullbackSubflatDir :
    Submodule F (Fin m → F) :=
  Submodule.map
    (((coordLinearEquiv W).symm : W.dir.carrier ≃ₗ[F] (Fin m → F)) :
      W.dir.carrier →ₗ[F] (Fin m → F))
    (Submodule.comap W.dir.carrier.subtype V.dir.carrier)

theorem mem_pullbackSubflatDir_iff (a : Fin m → F) :
    a ∈ pullbackSubflatDir W V ↔
      ((coordLinearEquiv W a : Fin d → F) ∈ V.dir.carrier) := by
  unfold pullbackSubflatDir
  rw [Submodule.mem_map_equiv]
  simp [Submodule.mem_comap]

theorem pullbackSubflatDir_finrank (hVW : V.carrier ⊆ W.carrier) :
    Module.finrank F (pullbackSubflatDir W V) = t := by
  unfold pullbackSubflatDir
  have hle : V.dir.carrier ≤ W.dir.carrier :=
    CarrierAffFlat.dir_le_of_contains hVW
  have h1 : Module.finrank F
      (Submodule.map
        (((coordLinearEquiv W).symm : W.dir.carrier ≃ₗ[F] (Fin m → F)) :
          W.dir.carrier →ₗ[F] (Fin m → F))
        (Submodule.comap W.dir.carrier.subtype V.dir.carrier)) =
      Module.finrank F (Submodule.comap W.dir.carrier.subtype V.dir.carrier) :=
    LinearEquiv.finrank_map_eq _ _
  have h2 : Module.finrank F
      (Submodule.comap W.dir.carrier.subtype V.dir.carrier) =
      Module.finrank F V.dir.carrier :=
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  rw [h1, h2, V.dir.finrank_eq]

/-- The coordinate pullback of a subflat contained in a host flat. -/
noncomputable def pullbackSubflat (hVW : V.carrier ⊆ W.carrier) :
    RS97KFlat F m t :=
  ⟨⟨pullbackSubflatDir W V, pullbackSubflatDir_finrank W V hVW⟩,
    Submodule.Quotient.mk
      (pointCoord W (CarrierAffFlat.rep V) (hVW (CarrierAffFlat.mk_rep V)))⟩

/-- Membership in the pullback is membership of the chart image. -/
theorem mem_pullbackSubflat_iff (hVW : V.carrier ⊆ W.carrier)
    (a : Fin m → F) :
    a ∈ (pullbackSubflat W V hVW).carrier ↔ pointAt W a ∈ V.carrier := by
  set b : Fin m → F :=
    pointCoord W (CarrierAffFlat.rep V) (hVW (CarrierAffFlat.mk_rep V)) with hb
  have hbV : pointAt W b = CarrierAffFlat.rep V :=
    pointAt_pointCoord W (hVW (CarrierAffFlat.mk_rep V))
  have hkey : ∀ a : Fin m → F,
      pointAt W a - CarrierAffFlat.rep V =
        (coordLinearEquiv W (a - b) : Fin d → F) := by
    intro a
    rw [← hbV]
    unfold pointAt
    rw [map_sub]
    ext i
    simp [Pi.add_apply, Pi.sub_apply]
  constructor
  · intro ha
    have hquot :
        Submodule.Quotient.mk (p := pullbackSubflatDir W V) a =
          Submodule.Quotient.mk (p := pullbackSubflatDir W V) b := ha
    have hsub := (Submodule.Quotient.eq
      (p := pullbackSubflatDir W V)).mp hquot
    have hdir : (coordLinearEquiv W (a - b) : Fin d → F) ∈ V.dir.carrier :=
      (mem_pullbackSubflatDir_iff W V (a - b)).mp hsub
    have hsub' : pointAt W a - CarrierAffFlat.rep V ∈ V.dir.carrier := by
      rw [hkey a]
      exact hdir
    have hmem := CarrierAffFlat.add_dir_mem_carrier
      (CarrierAffFlat.mk_rep V) hsub'
    have hax : CarrierAffFlat.rep V + (pointAt W a - CarrierAffFlat.rep V) =
        pointAt W a := by abel
    rwa [hax] at hmem
  · intro ha
    have hsub' : pointAt W a - CarrierAffFlat.rep V ∈ V.dir.carrier := by
      have hquot := ha.trans (CarrierAffFlat.mk_rep V).symm
      exact (Submodule.Quotient.eq (p := V.dir.carrier)).mp hquot
    have hdir : (coordLinearEquiv W (a - b) : Fin d → F) ∈ V.dir.carrier := by
      rw [← hkey a]
      exact hsub'
    change Submodule.Quotient.mk (p := pullbackSubflatDir W V) a =
      Submodule.Quotient.mk (p := pullbackSubflatDir W V) b
    rw [Submodule.Quotient.eq]
    exact (mem_pullbackSubflatDir_iff W V (a - b)).mpr hdir

end Pullback

/-! ### Counting fully-vanishing hyperplane flats

The flat-level form of `card_vanishing_offsets_le`: in each parallel class,
a polynomial that is nonzero somewhere vanishes identically on at most `totalDegree`
hyperplane flats, hence in total on at most `totalDegree * #directions`.
-/

omit [Fintype F] [DecidableEq F] in
/-- A linear functional cutting out a given corank-one direction. -/
theorem exists_linearForm_ker_eq {m : ℕ} (hm : 1 ≤ m)
    (W' : LinFlat F (Fin m → F) (m - 1)) :
    ∃ L : (Fin m → F) →ₗ[F] F, L ≠ 0 ∧
      ∀ a : Fin m → F, (L a = 0 ↔ a ∈ W'.carrier) := by
  have hfin : Module.finrank F (Fin m → F) = m := Module.finrank_fin_fun F
  have hquot : Module.finrank F ((Fin m → F) ⧸ W'.carrier) = 1 := by
    have hsum :=
      Submodule.finrank_quotient_add_finrank (R := F) (M := Fin m → F) W'.carrier
    rw [W'.finrank_eq, hfin] at hsum
    omega
  have hF : Module.finrank F F = 1 := Module.finrank_self F
  let e : ((Fin m → F) ⧸ W'.carrier) ≃ₗ[F] F :=
    LinearEquiv.ofFinrankEq _ _ (hquot.trans hF.symm)
  refine ⟨(e : ((Fin m → F) ⧸ W'.carrier) →ₗ[F] F).comp W'.carrier.mkQ, ?_, ?_⟩
  · intro hzero
    obtain ⟨z, hz⟩ := e.surjective 1
    obtain ⟨a, ha⟩ := W'.carrier.mkQ_surjective z
    have hone : ((e : ((Fin m → F) ⧸ W'.carrier) →ₗ[F] F).comp W'.carrier.mkQ) a = 1 := by
      simp [LinearMap.comp_apply, ha, hz]
    rw [hzero] at hone
    simp at hone
  · intro a
    constructor
    · intro hL
      have hmk : W'.carrier.mkQ a = 0 := by
        apply e.injective
        rw [map_zero]
        simpa [LinearMap.comp_apply] using hL
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmk
    · intro ha
      have hmk : W'.carrier.mkQ a = 0 := by
        rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      simp [LinearMap.comp_apply, hmk]

open scoped Classical in
/--
In each parallel class, a polynomial that is nonzero somewhere vanishes identically on at
most `totalDegree` hyperplane flats.
-/
theorem card_vanishing_flats_fixedDir_le {m : ℕ} (hm : 1 ≤ m)
    {f : MvPolynomial (Fin m) F} {x₀ : Fin m → F}
    (hx₀ : MvPolynomial.eval x₀ f ≠ 0)
    (W' : LinFlat F (Fin m → F) (m - 1)) :
    ((Finset.univ : Finset (RS97KFlat F m (m - 1))).filter
        (fun V : RS97KFlat F m (m - 1) => V.dir = W' ∧
          ∀ a : Fin m → F, a ∈ V.carrier → MvPolynomial.eval a f = 0)).card ≤
      f.totalDegree := by
  classical
  obtain ⟨L, hL, hker⟩ := exists_linearForm_ker_eq hm W'
  have hcarrier : ∀ V : RS97KFlat F m (m - 1), V.dir = W' →
      ∀ a : Fin m → F,
        (a ∈ V.carrier ↔ L a = L (CarrierAffFlat.rep V)) := by
    intro V hdir a
    have hrep : CarrierAffFlat.rep V ∈ V.carrier := CarrierAffFlat.mk_rep V
    have hWcar : V.dir.carrier = W'.carrier := by rw [hdir]
    constructor
    · intro ha
      have hsub : a - CarrierAffFlat.rep V ∈ V.dir.carrier := by
        have hquot := ha.trans hrep.symm
        exact (Submodule.Quotient.eq (p := V.dir.carrier)).mp hquot
      have hsub' : a - CarrierAffFlat.rep V ∈ W'.carrier := hWcar ▸ hsub
      have hzero : L (a - CarrierAffFlat.rep V) = 0 := (hker _).mpr hsub'
      have hmap : L a - L (CarrierAffFlat.rep V) = 0 := by
        rw [← map_sub]
        exact hzero
      exact sub_eq_zero.mp hmap
    · intro ha
      have hzero : L (a - CarrierAffFlat.rep V) = 0 := by
        rw [map_sub, ha, sub_self]
      have hsub' : a - CarrierAffFlat.rep V ∈ W'.carrier := (hker _).mp hzero
      have hsub : a - CarrierAffFlat.rep V ∈ V.dir.carrier := hWcar ▸ hsub'
      have hmem := CarrierAffFlat.add_dir_mem_carrier hrep hsub
      have hax : CarrierAffFlat.rep V + (a - CarrierAffFlat.rep V) = a := by abel
      rwa [hax] at hmem
  refine le_trans (Finset.card_le_card_of_injOn
    (fun V => L (CarrierAffFlat.rep V)) ?_ ?_)
    (card_vanishing_offsets_le_of_ne_zero hx₀ hL)
  · intro V hV
    simp only [Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hV ⊢
    intro a ha
    exact hV.2 a ((hcarrier V hV.1 a).mpr ha)
  · intro V₁ h₁ V₂ h₂ heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at h₁ h₂
    have hdir : V₁.dir = V₂.dir := h₁.1.trans h₂.1.symm
    have hrep₁V₂ : CarrierAffFlat.rep V₁ ∈ V₂.carrier := by
      refine (hcarrier V₂ h₂.1 _).mpr ?_
      simpa using heq
    exact eq_of_dir_eq_of_common_point hdir
      (CarrierAffFlat.mk_rep V₁) hrep₁V₂

open scoped Classical in
/--
**Vanishing-flat count.**  A polynomial that is nonzero somewhere vanishes
identically on at most `totalDegree * #directions` hyperplane flats.
-/
theorem card_vanishing_hyperplaneFlats_le {m : ℕ} (hm : 1 ≤ m)
    {f : MvPolynomial (Fin m) F} {x₀ : Fin m → F}
    (hx₀ : MvPolynomial.eval x₀ f ≠ 0) :
    ((Finset.univ : Finset (RS97KFlat F m (m - 1))).filter
        (fun V : RS97KFlat F m (m - 1) => ∀ a : Fin m → F, a ∈ V.carrier →
          MvPolynomial.eval a f = 0)).card ≤
      f.totalDegree * Fintype.card (LinFlat F (Fin m → F) (m - 1)) := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun V : RS97KFlat F m (m - 1) => V.dir)
    (t := (Finset.univ : Finset (LinFlat F (Fin m → F) (m - 1))))
    (fun V _ => Finset.mem_univ _)]
  calc
    (∑ W' : LinFlat F (Fin m → F) (m - 1),
        (((Finset.univ : Finset (RS97KFlat F m (m - 1))).filter
          (fun V : RS97KFlat F m (m - 1) => ∀ a : Fin m → F, a ∈ V.carrier →
            MvPolynomial.eval a f = 0)).filter
          (fun V : RS97KFlat F m (m - 1) => V.dir = W')).card) ≤
        ∑ _W' : LinFlat F (Fin m → F) (m - 1), f.totalDegree := by
          refine Finset.sum_le_sum ?_
          intro W' _hW'
          refine le_trans (le_of_eq ?_) (card_vanishing_flats_fixedDir_le hm hx₀ W')
          congr 1
          ext V
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
    _ = f.totalDegree * Fintype.card (LinFlat F (Fin m → F) (m - 1)) := by
          simp [Finset.sum_const, Finset.card_univ, mul_comm]

/-! ### Hyperplane-flat divisibility

A polynomial of degree below the field size that vanishes identically on a
hyperplane flat is divisible by the flat's affine cut polynomial.  The proof projects the space
onto the flat along a transversal vector `v`: the projected polynomial vanishes as a function,
hence formally (its degree is below the field size), and its difference from the original is
divisible by the cut polynomial through the one-parameter deformation `X ↦ X - t v`.
-/

section FlatDivisibility

variable {m : ℕ}

/-- A chosen linear functional whose kernel is the direction of a hyperplane
flat. -/
noncomputable def flatForm (hm : 1 ≤ m) (V : RS97KFlat F m (m - 1)) :
    (Fin m → F) →ₗ[F] F :=
  Classical.choose (exists_linearForm_ker_eq hm V.dir)

theorem flatForm_ne_zero (hm : 1 ≤ m) (V : RS97KFlat F m (m - 1)) :
    flatForm hm V ≠ 0 :=
  (Classical.choose_spec (exists_linearForm_ker_eq hm V.dir)).1

theorem flatForm_ker (hm : 1 ≤ m) (V : RS97KFlat F m (m - 1))
    (a : Fin m → F) :
    flatForm hm V a = 0 ↔ a ∈ V.dir.carrier :=
  (Classical.choose_spec (exists_linearForm_ker_eq hm V.dir)).2 a

/-- Membership in a hyperplane flat through its chosen linear form. -/
theorem mem_carrier_iff_flatForm (hm : 1 ≤ m) (V : RS97KFlat F m (m - 1))
    (a : Fin m → F) :
    a ∈ V.carrier ↔
      flatForm hm V a = flatForm hm V (CarrierAffFlat.rep V) := by
  have hrep : CarrierAffFlat.rep V ∈ V.carrier := CarrierAffFlat.mk_rep V
  constructor
  · intro ha
    have hsub : a - CarrierAffFlat.rep V ∈ V.dir.carrier := by
      have hquot := ha.trans hrep.symm
      exact (Submodule.Quotient.eq (p := V.dir.carrier)).mp hquot
    have hzero : flatForm hm V (a - CarrierAffFlat.rep V) = 0 :=
      (flatForm_ker hm V _).mpr hsub
    have hmap : flatForm hm V a - flatForm hm V (CarrierAffFlat.rep V) = 0 := by
      rw [← map_sub]
      exact hzero
    exact sub_eq_zero.mp hmap
  · intro ha
    have hzero : flatForm hm V (a - CarrierAffFlat.rep V) = 0 := by
      rw [map_sub, ha, sub_self]
    have hsub : a - CarrierAffFlat.rep V ∈ V.dir.carrier :=
      (flatForm_ker hm V _).mp hzero
    have hmem := CarrierAffFlat.add_dir_mem_carrier hrep hsub
    have hax : CarrierAffFlat.rep V + (a - CarrierAffFlat.rep V) = a := by abel
    rwa [hax] at hmem

/-- The affine cut polynomial of a hyperplane flat. -/
noncomputable def flatCutPoly (hm : 1 ≤ m) (V : RS97KFlat F m (m - 1)) :
    MvPolynomial (Fin m) F :=
  affineLinearFormPoly (flatForm hm V) 0 -
    MvPolynomial.C (flatForm hm V (CarrierAffFlat.rep V))

theorem eval_flatCutPoly (hm : 1 ≤ m) (V : RS97KFlat F m (m - 1))
    (x : Fin m → F) :
    MvPolynomial.eval x (flatCutPoly hm V) =
      flatForm hm V x - flatForm hm V (CarrierAffFlat.rep V) := by
  unfold flatCutPoly
  rw [map_sub, affineLinearFormPoly_eval, MvPolynomial.eval_C, sub_zero]

theorem eval_flatCutPoly_eq_zero_iff (hm : 1 ≤ m) (V : RS97KFlat F m (m - 1))
    (x : Fin m → F) :
    MvPolynomial.eval x (flatCutPoly hm V) = 0 ↔ x ∈ V.carrier := by
  rw [eval_flatCutPoly, sub_eq_zero]
  exact (mem_carrier_iff_flatForm hm V x).symm

theorem flatCutPoly_totalDegree_le_one (hm : 1 ≤ m)
    (V : RS97KFlat F m (m - 1)) :
    (flatCutPoly hm V).totalDegree ≤ 1 := by
  unfold flatCutPoly
  rw [sub_eq_add_neg]
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · exact affineLinearFormPoly_totalDegree_le_one _ _
  · rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C]
    exact Nat.zero_le _

/-- A transversal vector for the chosen flat form. -/
theorem exists_flatForm_eq_one (hm : 1 ≤ m) (V : RS97KFlat F m (m - 1)) :
    ∃ v : Fin m → F, flatForm hm V v = 1 := by
  have hne := flatForm_ne_zero hm V
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin m → F, flatForm hm V v₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (LinearMap.ext fun v => by simp [hcon v])
  refine ⟨(flatForm hm V v₀)⁻¹ • v₀, ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv₀]

theorem flatCutPoly_ne_zero (hm : 1 ≤ m) (V : RS97KFlat F m (m - 1)) :
    flatCutPoly hm V ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_flatForm_eq_one hm V
  intro hzero
  have h1 := eval_flatCutPoly hm V (CarrierAffFlat.rep V + v)
  rw [hzero] at h1
  simp only [map_zero] at h1
  rw [map_add, hv] at h1
  have hone : (1 : F) = 0 := by linear_combination -h1
  exact one_ne_zero hone

/--
**Hyperplane-flat divisibility.**  A polynomial of total degree below the
field size vanishing identically on a hyperplane flat is divisible by the
flat's cut polynomial.
-/
theorem flatCutPoly_dvd_of_vanishing (hm : 1 ≤ m)
    (V : RS97KFlat F m (m - 1)) {f : MvPolynomial (Fin m) F}
    (hdeg : f.totalDegree < Fintype.card F)
    (hvan : ∀ a : Fin m → F, a ∈ V.carrier → MvPolynomial.eval a f = 0) :
    flatCutPoly hm V ∣ f := by
  classical
  obtain ⟨v, hv⟩ := exists_flatForm_eq_one hm V
  set L : (Fin m → F) →ₗ[F] F := flatForm hm V with hL
  set c : F := L (CarrierAffFlat.rep V) with hc
  set ℓ : MvPolynomial (Fin m) F := flatCutPoly hm V with hℓ
  -- the one-parameter deformation along `v`
  set τ : Fin m → Polynomial (MvPolynomial (Fin m) F) :=
    fun i => Polynomial.C (MvPolynomial.X i) -
      Polynomial.C (MvPolynomial.C (v i)) * Polynomial.X with hτ
  set g : Polynomial (MvPolynomial (Fin m) F) := MvPolynomial.aeval τ f with hg
  -- specialization at an arbitrary parameter
  have hspec : ∀ t : MvPolynomial (Fin m) F,
      Polynomial.aeval t g =
        MvPolynomial.aeval
          (fun i => MvPolynomial.X i - MvPolynomial.C (v i) * t) f := by
    intro t
    rw [hg]
    rw [show Polynomial.aeval t (MvPolynomial.aeval τ f) =
        ((Polynomial.aeval t).restrictScalars F).comp (MvPolynomial.aeval τ) f
      from rfl]
    rw [MvPolynomial.comp_aeval]
    exact congrArg (fun gs => MvPolynomial.aeval gs f)
      (funext fun i => by simp [hτ])
  -- at parameter zero the deformation is the identity
  have hg0 : Polynomial.aeval (0 : MvPolynomial (Fin m) F) g = f := by
    rw [hspec 0]
    rw [show (fun i => MvPolynomial.X i -
        MvPolynomial.C (v i) * (0 : MvPolynomial (Fin m) F)) =
      MvPolynomial.X from funext (fun i => by ring)]
    exact MvPolynomial.aeval_X_left_apply f
  -- at the cut polynomial the deformation projects onto the flat
  set fproj : MvPolynomial (Fin m) F := Polynomial.aeval ℓ g with hfproj
  have hproj_eval : ∀ y : Fin m → F,
      MvPolynomial.eval y fproj =
        MvPolynomial.eval (fun i => y i - v i * MvPolynomial.eval y ℓ) f := by
    intro y
    rw [hfproj, hspec ℓ]
    rw [show MvPolynomial.eval y
        (MvPolynomial.aeval
          (fun i => MvPolynomial.X i - MvPolynomial.C (v i) * ℓ) f) =
        MvPolynomial.eval
          (fun i => MvPolynomial.eval y
            (MvPolynomial.X i - MvPolynomial.C (v i) * ℓ)) f by
      rw [MvPolynomial.aeval_def,
        MvPolynomial.eval₂_comp_left (MvPolynomial.eval y)]
      congr 1
      ext i
      simp]
    exact congrArg (fun point : Fin m → F => MvPolynomial.eval point f)
      (funext fun i => by simp)
  -- the projected point lies on the flat
  have hproj_mem : ∀ y : Fin m → F,
      (fun i => y i - v i * MvPolynomial.eval y ℓ) ∈ V.carrier := by
    intro y
    rw [mem_carrier_iff_flatForm hm V]
    have hlin : L (fun i => y i - v i * MvPolynomial.eval y ℓ) =
        L y - MvPolynomial.eval y ℓ := by
      have hsplit : (fun i => y i - v i * MvPolynomial.eval y ℓ) =
          y - (MvPolynomial.eval y ℓ) • v := by
        funext i
        simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsplit, map_sub, map_smul, hv, smul_eq_mul, mul_one]
    rw [hlin, eval_flatCutPoly]
    rw [show flatForm hm V y = L y from rfl,
      show flatForm hm V (CarrierAffFlat.rep V) = c from rfl]
    ring
  -- hence the projection vanishes as a function, and formally
  have hall : ∀ y : Fin m → F, MvPolynomial.eval y fproj = 0 := by
    intro y
    rw [hproj_eval y]
    exact hvan _ (hproj_mem y)
  have hdegp : fproj.totalDegree < Fintype.card F := by
    refine lt_of_le_of_lt ?_ hdeg
    rw [hfproj, hspec ℓ]
    refine mvPolynomial_totalDegree_aeval_le_of_totalDegree_le_one _ _ ?_
    intro i
    rw [sub_eq_add_neg]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact le_of_eq (MvPolynomial.totalDegree_X i)
    · rw [MvPolynomial.totalDegree_neg]
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact flatCutPoly_totalDegree_le_one hm V
  have hproj_zero : fproj = 0 := by
    by_contra hne
    have hprob :=
      PCP.mvPolynomial_zero_eventProb_le_totalDegree_div_card fproj hne
    have hone :
        Probability.eventProb
          (fun y : Fin m → F => MvPolynomial.eval y fproj = 0) = 1 := by
      rw [show (fun y : Fin m → F => MvPolynomial.eval y fproj = 0) =
          (fun y : Fin m → F => y ∈ (Finset.univ : Finset (Fin m → F))) from
        funext fun y => by simp [hall y]]
      rw [Probability.eventProb_mem_finset, Finset.card_univ]
      have hcard_pos : (0 : ℝ) < (Fintype.card (Fin m → F) : ℝ) := by
        exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
      field_simp
    rw [hone] at hprob
    have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
    have hlt : (fproj.totalDegree : ℝ) / (Fintype.card F : ℝ) < 1 := by
      rw [div_lt_one hq_pos]
      exact_mod_cast hdegp
    linarith
  -- the deformation difference is divisible by the parameter
  have hXdvd : Polynomial.X ∣ g - Polynomial.C f := by
    rw [Polynomial.X_dvd_iff]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_zero]
    rw [Polynomial.coeff_zero_eq_eval_zero]
    rw [show Polynomial.eval (0 : MvPolynomial (Fin m) F) g =
        Polynomial.aeval (0 : MvPolynomial (Fin m) F) g from
      (congrFun (Polynomial.coe_aeval_eq_eval
        (0 : MvPolynomial (Fin m) F)) g).symm]
    rw [hg0, sub_self]
  -- push the divisibility through specialization at the cut polynomial
  have hdvd := map_dvd (Polynomial.aeval ℓ) hXdvd
  rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hdvd
  rw [show (algebraMap (MvPolynomial (Fin m) F)
      (MvPolynomial (Fin m) F)) f = f from rfl] at hdvd
  rw [show Polynomial.aeval ℓ g = fproj from rfl, hproj_zero, zero_sub] at hdvd
  exact (dvd_neg).mp hdvd

/-- A nodup multiset with at most one satisfier has `countP ≤ 1`. -/
lemma multiset_countP_le_one_of_unique {α : Type*} {s : Multiset α}
    (hs : s.Nodup) {p : α → Prop} [DecidablePred p]
    (h : ∀ a ∈ s, ∀ b ∈ s, p a → p b → a = b) : s.countP p ≤ 1 := by
  classical
  rw [Multiset.countP_eq_card_filter]
  by_contra hcon
  push Not at hcon
  have hnodup : (s.filter p).Nodup := hs.filter p
  have hcard : 1 < (s.filter p).toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup hnodup]
    exact hcon
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hcard
  have ha' := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp ha)
  have hb' := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hb)
  exact hab (h a ha'.1 b hb'.1 ha'.2 hb'.2)

/-- Membership in the direction through any carrier point. -/
theorem mem_dir_iff_add_mem {t : ℕ} {V : RS97KFlat F m t}
    {y : Fin m → F} (hy : y ∈ V.carrier) (a : Fin m → F) :
    a ∈ V.dir.carrier ↔ y + a ∈ V.carrier := by
  constructor
  · intro ha
    exact CarrierAffFlat.add_dir_mem_carrier hy ha
  · intro ha
    have hquot := ha.trans hy.symm
    have hsub := (Submodule.Quotient.eq (p := V.dir.carrier)).mp hquot
    have hya : y + a - y = a := by abel
    rwa [hya] at hsub

/-- Flats are determined by their carriers. -/
theorem eq_of_carrier_eq {t : ℕ} {V V' : RS97KFlat F m t}
    (h : V.carrier = V'.carrier) : V = V' := by
  have hrep : CarrierAffFlat.rep V ∈ V'.carrier := by
    rw [← h]
    exact CarrierAffFlat.mk_rep V
  have hdir : V.dir = V'.dir := by
    apply LinFlat.ext
    ext a
    rw [mem_dir_iff_add_mem (CarrierAffFlat.mk_rep V) a,
      mem_dir_iff_add_mem hrep a, h]
  exact eq_of_dir_eq_of_common_point hdir (CarrierAffFlat.mk_rep V) hrep

/-- The cut polynomial has total degree exactly one. -/
theorem flatCutPoly_totalDegree_eq_one (hm : 1 ≤ m)
    (V : RS97KFlat F m (m - 1)) :
    (flatCutPoly hm V).totalDegree = 1 := by
  refine le_antisymm (flatCutPoly_totalDegree_le_one hm V) ?_
  by_contra hcon
  push Not at hcon
  have hzero : (flatCutPoly hm V).totalDegree = 0 := by omega
  have ha := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hzero
  obtain ⟨v, hv⟩ := exists_flatForm_eq_one hm V
  have h1 := eval_flatCutPoly hm V (CarrierAffFlat.rep V)
  have h2 := eval_flatCutPoly hm V (CarrierAffFlat.rep V + v)
  rw [ha] at h1 h2
  simp only [MvPolynomial.eval_C] at h1 h2
  rw [map_add, hv] at h2
  have hone : (1 : F) = 0 := by linear_combination h1 - h2
  exact one_ne_zero hone

omit [Fintype F] [DecidableEq F] in
/-- Units of the multivariate polynomial ring have degree zero. -/
theorem totalDegree_eq_zero_of_isUnit {p : MvPolynomial (Fin m) F}
    (hp : IsUnit p) : p.totalDegree = 0 := by
  obtain ⟨u, rfl⟩ := hp
  have hdvd : (u : MvPolynomial (Fin m) F) ∣ 1 := ⟨((u⁻¹ : _) : _), by simp⟩
  have hle := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdvd one_ne_zero
  rw [MvPolynomial.totalDegree_one] at hle
  omega

/-- The cut polynomial is prime. -/
theorem flatCutPoly_prime (hm : 1 ≤ m) (V : RS97KFlat F m (m - 1)) :
    Prime (flatCutPoly hm V) := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  constructor
  · intro hunit
    have hdeg0 := totalDegree_eq_zero_of_isUnit hunit
    rw [flatCutPoly_totalDegree_eq_one hm V] at hdeg0
    exact one_ne_zero hdeg0
  · intro a b hab
    have hane : a ≠ 0 := by
      intro h0
      apply flatCutPoly_ne_zero hm V
      rw [hab, h0, zero_mul]
    have hbne : b ≠ 0 := by
      intro h0
      apply flatCutPoly_ne_zero hm V
      rw [hab, h0, mul_zero]
    have hdeg : a.totalDegree + b.totalDegree = 1 := by
      rw [← MvPolynomial.totalDegree_mul_of_isDomain hane hbne, ← hab]
      exact flatCutPoly_totalDegree_eq_one hm V
    rcases Nat.eq_zero_or_pos a.totalDegree with ha0 | hapos
    · left
      have hca := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ha0
      have hcane : a.coeff 0 ≠ 0 := by
        intro h0
        apply hane
        rw [hca, h0, map_zero]
      rw [hca]
      exact (isUnit_iff_ne_zero.mpr hcane).map
        (MvPolynomial.C : F →+* MvPolynomial (Fin m) F)
    · right
      have hb0 : b.totalDegree = 0 := by omega
      have hcb := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hb0
      have hcbne : b.coeff 0 ≠ 0 := by
        intro h0
        apply hbne
        rw [hcb, h0, map_zero]
      rw [hcb]
      exact (isUnit_iff_ne_zero.mpr hcbne).map
        (MvPolynomial.C : F →+* MvPolynomial (Fin m) F)

/-- Distinct flats have non-associated cut polynomials. -/
theorem not_associated_flatCutPoly (hm : 1 ≤ m)
    {V V' : RS97KFlat F m (m - 1)} (hne : V ≠ V') :
    ¬ Associated (flatCutPoly hm V) (flatCutPoly hm V') := by
  intro hassoc
  apply hne
  apply eq_of_carrier_eq
  obtain ⟨u, hu⟩ := hassoc
  have hudeg := totalDegree_eq_zero_of_isUnit u.isUnit
  have hcu := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hudeg
  have hcune : (u : MvPolynomial (Fin m) F).coeff 0 ≠ 0 := by
    intro h0
    have hune : (u : MvPolynomial (Fin m) F) ≠ 0 := u.isUnit.ne_zero
    apply hune
    rw [hcu, h0, map_zero]
  ext x
  rw [← eval_flatCutPoly_eq_zero_iff hm V x,
    ← eval_flatCutPoly_eq_zero_iff hm V' x]
  rw [← hu, map_mul, hcu, MvPolynomial.eval_C]
  constructor
  · intro h
    exact mul_eq_zero_of_left h _
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · exact h
    · exact absurd h hcune

omit [Fintype F] [DecidableEq F] in
/-- Total degree of a product of nonzero polynomials. -/
theorem totalDegree_multiset_prod_eq
    {s : Multiset (MvPolynomial (Fin m) F)}
    (h0 : (0 : MvPolynomial (Fin m) F) ∉ s) :
    s.prod.totalDegree = (s.map MvPolynomial.totalDegree).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
      have hane : a ≠ 0 := by
        intro h
        exact h0 (h ▸ Multiset.mem_cons_self a t)
      have ht0 : (0 : MvPolynomial (Fin m) F) ∉ t := by
        intro h
        exact h0 (Multiset.mem_cons_of_mem h)
      have htne : t.prod ≠ 0 := Multiset.prod_ne_zero ht0
      rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
        MvPolynomial.totalDegree_mul_of_isDomain hane htne, ih ht0]

/--
**Agreement on more than `totalDegree` distinct hyperplane flats forces
equality.**  Two polynomials of total degree `≤ r < q` agreeing as functions
on more than `r` distinct hyperplane flats are equal.
-/
theorem eq_of_eval_eq_on_flats (hm : 1 ≤ m)
    {G G' : MvPolynomial (Fin m) F} {r : ℕ}
    (hG : G.totalDegree ≤ r) (hG' : G'.totalDegree ≤ r)
    (hq : r < Fintype.card F)
    (S : Finset (RS97KFlat F m (m - 1)))
    (hcard : r < S.card)
    (hagree : ∀ V ∈ S, ∀ x : Fin m → F, x ∈ V.carrier →
      MvPolynomial.eval x G = MvPolynomial.eval x G') :
    G = G' := by
  classical
  by_contra hne
  set f : MvPolynomial (Fin m) F := G - G' with hf
  have hfne : f ≠ 0 := sub_ne_zero_of_ne hne
  have hfdeg : f.totalDegree ≤ r := by
    rw [hf, sub_eq_add_neg]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le hG ?_)
    rw [MvPolynomial.totalDegree_neg]
    exact hG'
  have hdvd : ∀ V ∈ S, flatCutPoly hm V ∣ f := by
    intro V hV
    refine flatCutPoly_dvd_of_vanishing hm V (lt_of_le_of_lt hfdeg hq) ?_
    intro x hx
    rw [hf, map_sub, hagree V hV x hx, sub_self]
  set cuts : Multiset (MvPolynomial (Fin m) F) :=
    S.val.map (flatCutPoly hm) with hcuts
  have hprodvd : cuts.prod ∣ f := by
    refine Multiset.prod_primes_dvd f ?_ ?_ ?_
    · intro p hp
      obtain ⟨V, _hV, rfl⟩ := Multiset.mem_map.mp hp
      exact flatCutPoly_prime hm V
    · intro p hp
      obtain ⟨V, hV, rfl⟩ := Multiset.mem_map.mp hp
      exact hdvd V hV
    · intro p
      have hinj_nodup : cuts.Nodup := by
        rw [hcuts]
        refine Multiset.Nodup.map_on ?_ S.nodup
        intro V hV V' hV' heq
        by_contra hVne
        exact not_associated_flatCutPoly hm hVne (heq ▸ Associated.refl _)
      refine multiset_countP_le_one_of_unique hinj_nodup ?_
      intro a ha b hb hpa hpb
      obtain ⟨V, _hV, rfl⟩ := Multiset.mem_map.mp ha
      obtain ⟨V', _hV', rfl⟩ := Multiset.mem_map.mp hb
      by_contra hab
      have hVV' : V ≠ V' := by
        intro h
        exact hab (by rw [h])
      exact not_associated_flatCutPoly hm hVV' (hpa.symm.trans hpb)
  have hzero_notmem : (0 : MvPolynomial (Fin m) F) ∉ cuts := by
    intro h0
    obtain ⟨V, _hV, hVeq⟩ := Multiset.mem_map.mp h0
    exact flatCutPoly_ne_zero hm V hVeq
  have hproddeg : cuts.prod.totalDegree = S.card := by
    rw [totalDegree_multiset_prod_eq hzero_notmem, hcuts]
    rw [Multiset.map_map]
    rw [show S.val.map (MvPolynomial.totalDegree ∘ flatCutPoly hm) =
        S.val.map (fun _ => 1) from Multiset.map_congr rfl
      (fun V _ => flatCutPoly_totalDegree_eq_one hm V)]
    rw [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one]
    rfl
  have hle := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hprodvd hfne
  rw [hproddeg] at hle
  omega

end FlatDivisibility


/-! ### Stitching count

For two non-parallel hyperplane labels disagreeing somewhere on their overlap `W`, the
hyperplanes transversal to `W` on which the two labels fully agree are counted through their
traces on `W`, which are hyperplane flats of `W` on which the difference vanishes; each trace
is shared by at most the number of hyperplanes containing a fixed `(d - 3)`-flat.
-/

/-- A hyperplane whose direction misses part of another flat's direction is
transversal to it. -/
theorem sup_eq_top_of_not_le_hyperplane {k₂ : ℕ}
    {H : RS97KFlat F d (d - 1)} {U : RS97KFlat F d k₂}
    (hd1 : 1 ≤ d)
    (hnle : ¬ U.dir.carrier ≤ H.dir.carrier) :
    H.dir.carrier ⊔ U.dir.carrier = ⊤ := by
  have hfin : Module.finrank F (Fin d → F) = d := Module.finrank_fin_fun F
  have h1 : Module.finrank F H.dir.carrier = d - 1 := H.dir.finrank_eq
  have hlt : H.dir.carrier < H.dir.carrier ⊔ U.dir.carrier := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro heq
    apply hnle
    rw [heq]
    exact le_sup_right
  have hrank_lt : d - 1 <
      Module.finrank F
        (H.dir.carrier ⊔ U.dir.carrier : Submodule F (Fin d → F)) :=
    lt_of_eq_of_lt h1.symm (Submodule.finrank_lt_finrank_of_lt hlt)
  have hle : Module.finrank F
      (H.dir.carrier ⊔ U.dir.carrier : Submodule F (Fin d → F)) ≤ d :=
    le_trans (Submodule.finrank_le _) (le_of_eq hfin)
  apply Submodule.eq_top_of_finrank_eq
  rw [hfin]
  omega

section StitchClaim3

variable {r : ℕ} {H₁ H₂ : RS97KFlat F d (d - 1)}
variable {g₁ g₂ : RS97Encoding F (d - 1) r}

/-- The ambient difference of two lifted hyperplane labels. -/
noncomputable def nodeDiffEncoding (H₁ H₂ : RS97KFlat F d (d - 1))
    (g₁ g₂ : RS97Encoding F (d - 1) r) : RS97Encoding F d r :=
  ⟨((liftEncoding H₁ g₁ : RS97Encoding F d r) : MvPolynomial (Fin d) F) -
      ((liftEncoding H₂ g₂ : RS97Encoding F d r) : MvPolynomial (Fin d) F), by
    rw [sub_eq_add_neg]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact (liftEncoding H₁ g₁ : RS97Encoding F d r).property
    · rw [MvPolynomial.totalDegree_neg]
      exact (liftEncoding H₂ g₂ : RS97Encoding F d r).property⟩

/-- The difference encoding computes the slice-value difference. -/
theorem eval_nodeDiffEncoding {x : Fin d → F}
    (hx₁ : x ∈ H₁.carrier) (hx₂ : x ∈ H₂.carrier) :
    MvPolynomial.eval x
        ((nodeDiffEncoding H₁ H₂ g₁ g₂ : RS97Encoding F d r) :
          MvPolynomial (Fin d) F) =
      sliceValueAt H₁ g₁ hx₁ - sliceValueAt H₂ g₂ hx₂ := by
  unfold nodeDiffEncoding
  rw [show ((⟨((liftEncoding H₁ g₁ : RS97Encoding F d r) : MvPolynomial (Fin d) F) -
      ((liftEncoding H₂ g₂ : RS97Encoding F d r) : MvPolynomial (Fin d) F), by
    rw [sub_eq_add_neg]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact (liftEncoding H₁ g₁ : RS97Encoding F d r).property
    · rw [MvPolynomial.totalDegree_neg]
      exact (liftEncoding H₂ g₂ : RS97Encoding F d r).property⟩ :
      RS97Encoding F d r) : MvPolynomial (Fin d) F) =
      ((liftEncoding H₁ g₁ : RS97Encoding F d r) : MvPolynomial (Fin d) F) -
        ((liftEncoding H₂ g₂ : RS97Encoding F d r) : MvPolynomial (Fin d) F)
    from rfl]
  rw [map_sub]
  rw [eval_liftEncoding_of_mem_carrier H₁ g₁ hx₁,
    eval_liftEncoding_of_mem_carrier H₂ g₂ hx₂]
  rfl

open scoped Classical in
/--
**Stitching count for transversal hyperplanes.**  Let `d ≥ 4` and let `g₁`, `g₂` be labels on
non-parallel hyperplanes `H₁`, `H₂` that disagree somewhere on their overlap
`W = H₁ ∩ H₂`.  Then the number of hyperplanes `H₃` whose direction does not contain that of
`W` and on which the two labels agree at every common point is at most
`r * #((d - 3)-dimensional directions in F^(d-2)) * #(hyperplanes containing V₀)`, for any
`(d - 3)`-flat `V₀`.
-/
theorem stitchClaim3_transversal_card_le
    (hd : 4 ≤ d)
    (hne : H₁.dir.carrier ≠ H₂.dir.carrier)
    (hdis : ¬ NodeAgree H₁ H₂ g₁ g₂)
    (V₀ : RS97KFlat F d ((d - 2) - 1)) :
    ((Finset.univ : Finset (RS97KFlat F d (d - 1))).filter
        (fun H₃ : RS97KFlat F d (d - 1) =>
          ¬ (hyperplaneInterFlat (by omega : 2 ≤ d) hne).dir.carrier ≤
              H₃.dir.carrier ∧
          ∀ x : Fin d → F, x ∈ H₃.carrier →
            ∀ hx₁ : x ∈ H₁.carrier, ∀ hx₂ : x ∈ H₂.carrier,
              sliceValueAt H₁ g₁ hx₁ = sliceValueAt H₂ g₂ hx₂)).card ≤
      r * Fintype.card (LinFlat F (Fin (d - 2) → F) ((d - 2) - 1)) *
        Fintype.card (CarrierAffFlat.Containing V₀ (d - 1)) := by
  classical
  set W : RS97KFlat F d (d - 2) := hyperplaneInterFlat (by omega : 2 ≤ d) hne
    with hW
  set D : RS97Encoding F d r := nodeDiffEncoding H₁ H₂ g₁ g₂ with hD
  set h : RS97Encoding F (d - 2) r := restrictEncodingToFlat W D with hh
  -- a point of nonvanishing for the recharted difference
  obtain ⟨x₀, hx₁₀, hx₂₀, hval⟩ : ∃ x : Fin d → F,
      ∃ hx₁ : x ∈ H₁.carrier, ∃ hx₂ : x ∈ H₂.carrier,
        sliceValueAt H₁ g₁ hx₁ ≠ sliceValueAt H₂ g₂ hx₂ := by
    by_contra hcon
    push Not at hcon
    exact hdis (fun x hx₁ hx₂ => hcon x hx₁ hx₂)
  have hx₀W : x₀ ∈ W.carrier :=
    (mem_hyperplaneInterFlat_iff (by omega : 2 ≤ d) hne x₀).mpr ⟨hx₁₀, hx₂₀⟩
  have hh_ne :
      MvPolynomial.eval (pointCoord W x₀ hx₀W)
        ((h : RS97Encoding F (d - 2) r) : MvPolynomial (Fin (d - 2)) F) ≠ 0 := by
    rw [hh]
    rw [show MvPolynomial.eval (pointCoord W x₀ hx₀W)
        ((restrictEncodingToFlat W D : RS97Encoding F (d - 2) r) :
          MvPolynomial (Fin (d - 2)) F) =
        MvPolynomial.eval (pointAt W (pointCoord W x₀ hx₀W))
          ((D : RS97Encoding F d r) : MvPolynomial (Fin d) F) from
      eval_restrictEncodingToFlat W D _]
    rw [pointAt_pointCoord W hx₀W, hD, eval_nodeDiffEncoding hx₁₀ hx₂₀]
    exact sub_ne_zero_of_ne hval
  have : Nonempty (RS97KFlat F (d - 2) ((d - 2) - 1)) :=
    rs97KFlat_nonempty (by omega)
  have hdm : (d - 1) + (d - 2) = d + ((d - 2) - 1) := by omega
  -- the W-trace map of a transversal hyperplane
  set traceFlat : RS97KFlat F d (d - 1) → RS97KFlat F (d - 2) ((d - 2) - 1) :=
    fun H₃ =>
      if hsup : H₃.dir.carrier ⊔ W.dir.carrier = ⊤ then
        pullbackSubflat W (transversalInterFlat hsup hdm)
          (fun y hy =>
            ((mem_transversalInterFlat_iff hsup hdm y).mp hy).2)
      else
        Classical.arbitrary _
    with htraceFlat
  set badSet : Finset (RS97KFlat F d (d - 1)) :=
    (Finset.univ : Finset (RS97KFlat F d (d - 1))).filter
      (fun H₃ : RS97KFlat F d (d - 1) =>
        ¬ W.dir.carrier ≤ H₃.dir.carrier ∧
        ∀ x : Fin d → F, x ∈ H₃.carrier →
          ∀ hx₁ : x ∈ H₁.carrier, ∀ hx₂ : x ∈ H₂.carrier,
            sliceValueAt H₁ g₁ hx₁ = sliceValueAt H₂ g₂ hx₂) with hbadSet
  have hsup_of_mem : ∀ H₃ ∈ badSet, H₃.dir.carrier ⊔ W.dir.carrier = ⊤ := by
    intro H₃ hH₃
    simp only [hbadSet, Finset.mem_filter, Finset.mem_univ, true_and] at hH₃
    exact sup_eq_top_of_not_le_hyperplane (by omega) hH₃.1
  -- the trace of a bad hyperplane is a fully-vanishing hyperplane flat of W
  have htrace_vanishing : ∀ H₃ ∈ badSet,
      ∀ a : Fin (d - 2) → F, a ∈ (traceFlat H₃).carrier →
        MvPolynomial.eval a
          ((h : RS97Encoding F (d - 2) r) : MvPolynomial (Fin (d - 2)) F) = 0 := by
    intro H₃ hH₃ a ha
    have hsup := hsup_of_mem H₃ hH₃
    have hagree : ∀ x : Fin d → F, x ∈ H₃.carrier →
        ∀ hx₁ : x ∈ H₁.carrier, ∀ hx₂ : x ∈ H₂.carrier,
          sliceValueAt H₁ g₁ hx₁ = sliceValueAt H₂ g₂ hx₂ := by
      have := hH₃
      simp only [hbadSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this.2
    rw [htraceFlat] at ha
    simp only [dite_eq_left hsup] at ha
    have hxV : pointAt W a ∈ (transversalInterFlat hsup hdm).carrier :=
      (mem_pullbackSubflat_iff W _ _ a).mp ha
    have hx3W := (mem_transversalInterFlat_iff hsup hdm (pointAt W a)).mp hxV
    have hxW : pointAt W a ∈ W.carrier := hx3W.2
    have hx12 := (mem_hyperplaneInterFlat_iff (by omega : 2 ≤ d) hne
      (pointAt W a)).mp hxW
    have hzero : MvPolynomial.eval (pointAt W a)
        ((D : RS97Encoding F d r) : MvPolynomial (Fin d) F) = 0 := by
      rw [hD, eval_nodeDiffEncoding hx12.1 hx12.2]
      rw [hagree (pointAt W a) hx3W.1 hx12.1 hx12.2]
      exact sub_self _
    rw [hh]
    rw [show MvPolynomial.eval a
        ((restrictEncodingToFlat W D : RS97Encoding F (d - 2) r) :
          MvPolynomial (Fin (d - 2)) F) =
        MvPolynomial.eval (pointAt W a)
          ((D : RS97Encoding F d r) : MvPolynomial (Fin d) F) from
      eval_restrictEncodingToFlat W D a]
    exact hzero
  -- fiber bound: hyperplanes with a common trace contain a common (d-3)-flat
  have hfiber : ∀ Vt ∈ badSet.image traceFlat,
      (badSet.filter (fun H₃ => traceFlat H₃ = Vt)).card ≤
        Fintype.card (CarrierAffFlat.Containing V₀ (d - 1)) := by
    intro Vt hVt
    obtain ⟨H₀, hH₀mem, hH₀tr⟩ := Finset.mem_image.mp hVt
    have hsup₀ := hsup_of_mem H₀ hH₀mem
    set Vam : RS97KFlat F d ((d - 2) - 1) := transversalInterFlat hsup₀ hdm
      with hVam
    have hcontains : ∀ H₃ ∈ badSet.filter (fun H₃ => traceFlat H₃ = Vt),
        CarrierAffFlat.Contains Vam H₃ := by
      intro H₃ hH₃f
      obtain ⟨hH₃mem, hH₃tr⟩ := Finset.mem_filter.mp hH₃f
      have hsup₃ := hsup_of_mem H₃ hH₃mem
      intro y hy
      have hyW : y ∈ W.carrier :=
        ((mem_transversalInterFlat_iff hsup₀ hdm y).mp hy).2
      set a : Fin (d - 2) → F := pointCoord W y hyW with ha
      have hya : pointAt W a = y := pointAt_pointCoord W hyW
      have haVt : a ∈ Vt.carrier := by
        rw [← hH₀tr, htraceFlat]
        simp only [dite_eq_left hsup₀]
        refine (mem_pullbackSubflat_iff W _ _ a).mpr ?_
        rw [hya]
        exact hy
      have haH₃ : a ∈ (traceFlat H₃).carrier := by
        rw [hH₃tr]
        exact haVt
      rw [htraceFlat] at haH₃
      simp only [dite_eq_left hsup₃] at haH₃
      have hyV₃ : pointAt W a ∈ (transversalInterFlat hsup₃ hdm).carrier :=
        (mem_pullbackSubflat_iff W _ _ a).mp haH₃
      have := ((mem_transversalInterFlat_iff hsup₃ hdm (pointAt W a)).mp hyV₃).1
      rwa [hya] at this
    have hk : (d - 2) - 1 ≤ d - 1 := by omega
    calc
      (badSet.filter (fun H₃ => traceFlat H₃ = Vt)).card ≤
          ((Finset.univ : Finset (RS97KFlat F d (d - 1))).filter
            (fun H₃ => CarrierAffFlat.Contains Vam H₃)).card := by
            refine Finset.card_le_card ?_
            intro H₃ hH₃f
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hcontains H₃ hH₃f
      _ = Fintype.card (CarrierAffFlat.Containing Vam (d - 1)) := by
            unfold CarrierAffFlat.Containing CarrierAffFlat.Contains
            exact (Fintype.card_subtype _).symm
      _ = Fintype.card (CarrierAffFlat.Containing V₀ (d - 1)) :=
            CarrierAffFlat.card_containing_eq_card_containing hk Vam V₀
  -- assemble: count through the image and the vanishing-flat bound
  have hmain := Finset.card_le_mul_card_image_of_maps_to
    (f := traceFlat) (s := badSet)
    (t := (Finset.univ : Finset (RS97KFlat F (d - 2) ((d - 2) - 1))).filter
      (fun V : RS97KFlat F (d - 2) ((d - 2) - 1) =>
        ∀ a : Fin (d - 2) → F, a ∈ V.carrier →
          MvPolynomial.eval a
            ((h : RS97Encoding F (d - 2) r) :
              MvPolynomial (Fin (d - 2)) F) = 0))
    (fun H₃ hH₃ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact htrace_vanishing H₃ hH₃)
    (n := Fintype.card (CarrierAffFlat.Containing V₀ (d - 1)))
    (fun Vt _hVt => by
      by_cases hVt : Vt ∈ badSet.image traceFlat
      · exact hfiber Vt hVt
      · have : badSet.filter (fun H₃ => traceFlat H₃ = Vt) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro H₃ hH₃ heq
          exact hVt (Finset.mem_image.mpr ⟨H₃, hH₃, heq⟩)
        rw [this]
        simp)
  have hvancount :
      (((Finset.univ : Finset (RS97KFlat F (d - 2) ((d - 2) - 1))).filter
        (fun V : RS97KFlat F (d - 2) ((d - 2) - 1) =>
          ∀ a : Fin (d - 2) → F, a ∈ V.carrier →
            MvPolynomial.eval a
              ((h : RS97Encoding F (d - 2) r) :
                MvPolynomial (Fin (d - 2)) F) = 0)).card) ≤
        r * Fintype.card (LinFlat F (Fin (d - 2) → F) ((d - 2) - 1)) := by
    have hcount := card_vanishing_hyperplaneFlats_le (m := d - 2)
      (by omega : 1 ≤ d - 2) hh_ne
    refine le_trans hcount ?_
    exact Nat.mul_le_mul_right _ ((h : RS97Encoding F (d - 2) r).property)
  calc
    badSet.card ≤
        Fintype.card (CarrierAffFlat.Containing V₀ (d - 1)) *
          (((Finset.univ : Finset (RS97KFlat F (d - 2) ((d - 2) - 1))).filter
            (fun V : RS97KFlat F (d - 2) ((d - 2) - 1) =>
              ∀ a : Fin (d - 2) → F, a ∈ V.carrier →
                MvPolynomial.eval a
                  ((h : RS97Encoding F (d - 2) r) :
                    MvPolynomial (Fin (d - 2)) F) = 0)).card) := hmain
    _ ≤ Fintype.card (CarrierAffFlat.Containing V₀ (d - 1)) *
          (r * Fintype.card (LinFlat F (Fin (d - 2) → F) ((d - 2) - 1))) :=
        Nat.mul_le_mul_left _ hvancount
    _ = r * Fintype.card (LinFlat F (Fin (d - 2) → F) ((d - 2) - 1)) *
          Fintype.card (CarrierAffFlat.Containing V₀ (d - 1)) := by ring

end StitchClaim3

end RS97KFlat

end

end
end PCP.RazSafra
