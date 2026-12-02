import Grassmann.BilinearForms.Fano.DirectionCoherence

/-!
# Classification of conditional profiles of crosses

This file is part of the Fano-plane localization for three row coordinates.  It applies the
conditional laws to each constructor of `Cross` (row sketch, column sketch, mixed cross).  Relative
to any nonzero row direction `x`, a cross either has `x` as its row direction `rowDirection?`, or
has constant conditional profile, or has an affine-Walsh profile in its nonzero column direction
`columnDirection?`.  Since a cross has at most one row direction, at least two of the three points
of every Fano plane, and at least two thirds of all Fano incidences, are not row-aligned.
-/

noncomputable section

namespace Grassmann.BilinearForms
section



namespace Cross

/-- The distinguished nonzero row direction carried by a row or mixed cross,
when it exists. -/
def rowDirection? {p q : ℕ} : Cross p q → Option (NonzeroVector p)
  | rowSketch u _ => if hu : u ≠ 0 then some ⟨u, hu⟩ else none
  | columnSketch _ _ => none
  | mixedCross u _ hu _ _ _ _ => some ⟨u, hu⟩

/-- The distinguished nonzero column direction carried by a column or mixed
cross, when it exists. -/
def columnDirection? {p q : ℕ} : Cross p q → Option (NonzeroVector q)
  | rowSketch _ _ => none
  | columnSketch v _ => if hv : v ≠ 0 then some ⟨v, hv⟩ else none
  | mixedCross _ v _ hv _ _ _ => some ⟨v, hv⟩

/-- Points of a Fano plane aligned with the distinguished row direction of a
cross. -/
def fanoRowAlignedPoints {q : ℕ} (G : Cross 3 q) (n : NonzeroVector 3) :
    Finset (FanoPlanePoint n) :=
  Finset.univ.filter (fun x ↦ G.rowDirection? = some x.1)

/-- Points of a Fano plane not aligned with the distinguished row direction
of a cross. -/
def fanoNonRowAlignedPoints {q : ℕ} (G : Cross 3 q) (n : NonzeroVector 3) :
    Finset (FanoPlanePoint n) :=
  Finset.univ.filter (fun x ↦ G.rowDirection? ≠ some x.1)

/-- A cross has at most one exceptional row-aligned point in a Fano plane. -/
theorem card_fanoRowAlignedPoints_le_one {q : ℕ} (G : Cross 3 q)
    (n : NonzeroVector 3) :
    (G.fanoRowAlignedPoints n).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  have hxAligned : G.rowDirection? = some x.1 := by
    simpa [fanoRowAlignedPoints] using hx
  have hyAligned : G.rowDirection? = some y.1 := by
    simpa [fanoRowAlignedPoints] using hy
  have hxy : x.1 = y.1 := Option.some.inj (hxAligned.symm.trans hyAligned)
  exact Subtype.ext hxy

/-- At least two of the three points in every Fano plane are not row-aligned for a given cross.
-/
theorem two_le_card_fanoNonRowAlignedPoints {q : ℕ} (G : Cross 3 q)
    (n : NonzeroVector 3) :
    2 ≤ (G.fanoNonRowAlignedPoints n).card := by
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (FanoPlanePoint n)))
    (p := fun x ↦ G.rowDirection? = some x.1)
  have htotal : (Finset.univ : Finset (FanoPlanePoint n)).card = 3 := by
    exact card_fanoPlanePoint n
  have haligned := card_fanoRowAlignedPoints_le_one G n
  have hnonaligned :
      (Finset.univ.filter (fun x : FanoPlanePoint n ↦
        ¬G.rowDirection? = some x.1)).card =
        (G.fanoNonRowAlignedPoints n).card := by
    rfl
  change (Finset.univ.filter (fun x : FanoPlanePoint n ↦
    G.rowDirection? = some x.1)).card ≤ 1 at haligned
  rw [hnonaligned] at hpartition
  rw [htotal] at hpartition
  omega

/-- Uniform fraction of local plane-point incidences not aligned with the
distinguished row direction of their local cross. -/
def fanoNonRowAlignedIncidenceRate {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q) : ℝ :=
  Probability.avg (fun n : NonzeroVector 3 ↦
    Probability.avg (fun x : FanoPlanePoint n ↦
      if (localCross n).rowDirection? ≠ some x.1 then 1 else 0))

/-- At least two thirds of all twenty-one Fano incidences are non-row-aligned
and therefore fall into the constant-or-column profile classification. -/
theorem two_thirds_le_fanoNonRowAlignedIncidenceRate {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q) :
    (2 : ℝ) / 3 ≤ fanoNonRowAlignedIncidenceRate localCross := by
  rw [← Probability.avg_const (α := NonzeroVector 3) ((2 : ℝ) / 3)]
  unfold fanoNonRowAlignedIncidenceRate
  apply Probability.avg_le_avg
  intro n
  unfold Probability.avg
  rw [card_fanoPlanePoint]
  rw [Finset.sum_boole]
  have hcard := two_le_card_fanoNonRowAlignedPoints (localCross n) n
  change 2 ≤ (Finset.univ.filter (fun x : FanoPlanePoint n ↦
    (localCross n).rowDirection? ≠ some x.1)).card at hcard
  have hcardReal : (2 : ℝ) ≤
      ((Finset.univ.filter (fun x : FanoPlanePoint n ↦
        (localCross n).rowDirection? ≠ some x.1)).card : ℝ) := by
    exact_mod_cast hcard
  exact div_le_div_of_nonneg_right hcardReal (by norm_num)

end Cross

/-- A constant function remains constant after conditioning on a nonzero row
readout. -/
theorem conditionalRowAverage_const {p q : ℕ} (x : NonzeroVector p)
    (a : ℝ) (z : Fin q → F2) :
    conditionalRowAverage x.1 (fun _T : MatrixSpace p q ↦ a) z = a := by
  let T₀ : MatrixSpace p q :=
    Classical.choose (rowReadoutLinear_surjective (q := q) x.2 z)
  have hT₀ : rowReadout x.1 T₀ = z :=
    Classical.choose_spec (rowReadoutLinear_surjective (q := q) x.2 z)
  let fiberPoint : {T : MatrixSpace p q // rowReadout x.1 T = z} := ⟨T₀, hT₀⟩
  let : Nonempty {T : MatrixSpace p q // rowReadout x.1 T = z} := ⟨fiberPoint⟩
  unfold conditionalRowAverage
  exact Probability.avg_const a

/-- Classification of the conditional profile of a cross along a nonzero row direction `x`:
either `x` is the row direction of the cross, or the conditional profile is constant, or it is
affine Walsh `a + β · χ_v` in the nonzero column direction `v` of the cross. -/
theorem Cross.conditionalProfile_classification {p q : ℕ} (G : Cross p q)
    (x : NonzeroVector p) :
    G.rowDirection? = some x ∨
      (∃ a : ℝ, ∀ z : Fin q → F2,
        conditionalRowAverage x.1 (fun T ↦ ((G T : Sign) : ℝ)) z = a) ∨
      ∃ v : NonzeroVector q, ∃ a beta : ℝ,
        G.columnDirection? = some v ∧
          ∀ z : Fin q → F2,
            conditionalRowAverage x.1 (fun T ↦ ((G T : Sign) : ℝ)) z =
              a + beta * f2Sign (dotProduct v.1 z) := by
  cases G with
  | rowSketch u phi =>
      by_cases hu : u = 0
      · right
        left
        refine ⟨(phi 0 : ℝ), ?_⟩
        intro z
        have hconstant : (fun T : MatrixSpace p q ↦
            ((Cross.rowSketch u phi T : Sign) : ℝ)) =
            fun _T ↦ (phi 0 : ℝ) := by
          funext T
          apply congrArg (fun s : Sign ↦ (s : ℝ))
          apply congrArg phi
          funext j
          simp [hu, rowReadout_apply]
        rw [hconstant]
        exact conditionalRowAverage_const x (phi 0 : ℝ) z
      · let u' : NonzeroVector p := ⟨u, hu⟩
        by_cases hxu : x.1 = u
        · left
          change (if h : u ≠ 0 then some (⟨u, h⟩ : NonzeroVector p) else none) =
            some x
          rw [dite_eq_left hu]
          congr 1
          exact Subtype.ext hxu.symm
        · right
          left
          refine ⟨Probability.avg (fun z ↦ (phi z : ℝ)), ?_⟩
          intro z
          exact conditionalRowAverage_comp_rowReadout_eq_avg_of_ne x u' hxu
            (fun y ↦ (phi y : ℝ)) z
  | columnSketch v psi =>
      by_cases hv : v = 0
      · right
        left
        refine ⟨(psi 0 : ℝ), ?_⟩
        intro z
        have hconstant : (fun T : MatrixSpace p q ↦
            ((Cross.columnSketch v psi T : Sign) : ℝ)) =
            fun _T ↦ (psi 0 : ℝ) := by
          funext T
          apply congrArg (fun s : Sign ↦ (s : ℝ))
          apply congrArg psi
          funext i
          simp [hv, columnReadout_apply]
        rw [hconstant]
        exact conditionalRowAverage_const x (psi 0 : ℝ) z
      · let v' : NonzeroVector q := ⟨v, hv⟩
        right
        right
        obtain ⟨a, beta, hprofile⟩ :=
          exists_affine_walsh_conditionalRowAverage_columnSketch x v'
            (fun c ↦ (psi c : ℝ))
        refine ⟨v', a, beta, ?_, ?_⟩
        · change (if h : v ≠ 0 then some (⟨v, h⟩ : NonzeroVector q) else none) =
            some v'
          rw [dite_eq_left hv]
        · exact hprofile
  | mixedCross u v hu hv sigma phi psi =>
      let u' : NonzeroVector p := ⟨u, hu⟩
      let v' : NonzeroVector q := ⟨v, hv⟩
      by_cases hxu : x.1 = u
      · left
        change some u' = some x
        congr 1
        exact Subtype.ext hxu.symm
      · right
        right
        obtain ⟨a, beta, hprofile⟩ :=
          exists_affine_walsh_conditionalRowAverage_mixedCross_of_ne
            x u' v' hxu sigma phi psi
        refine ⟨v', a, beta, rfl, hprofile⟩

/-- If `x` is not the row direction of the cross, the conditional profile along `x` is constant
or affine Walsh in the column direction of the cross. -/
theorem Cross.conditionalProfile_constant_or_affine_of_not_rowAligned
    {p q : ℕ} (G : Cross p q) (x : NonzeroVector p)
    (hnotAligned : G.rowDirection? ≠ some x) :
    (∃ a : ℝ, ∀ z : Fin q → F2,
      conditionalRowAverage x.1 (fun T ↦ ((G T : Sign) : ℝ)) z = a) ∨
      ∃ v : NonzeroVector q, ∃ a beta : ℝ,
        G.columnDirection? = some v ∧
          ∀ z : Fin q → F2,
            conditionalRowAverage x.1 (fun T ↦ ((G T : Sign) : ℝ)) z =
              a + beta * f2Sign (dotProduct v.1 z) := by
  rcases G.conditionalProfile_classification x with haligned | hconstant | haffine
  · exact False.elim (hnotAligned haligned)
  · exact Or.inl hconstant
  · exact Or.inr haffine

end
end Grassmann.BilinearForms
