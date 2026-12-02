import Grassmann.BilinearForms.Fano.SemanticNormalization
import Grassmann.BilinearForms.Fano.Affine.PlaneCrossStructure
import Grassmann.BilinearForms.JointRowReadout

/-!
# Separation of semantically active affine lines

A cross is rowless when it carries no row direction (`rowDirection? = none`). If the restriction
of a cross to an active affine row line is constant, or is a function of one nonzero column
parity, then the sign function of the cross also has a rowless presentation
(`IsRowlessPresentationOf`): the row label is then constant, or a function of a single parity,
on the whole fiber where it is used. Consequently, for the semantic row normal form
`semanticRowNormalize G`, which carries a row direction only when no rowless presentation
exists, the restriction to an active line is neither constant nor a column parity.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

namespace Cross

/-- If `profile` is nonconstant and `z ↦ profile ⟨z, w⟩` is constant on one affine fiber
`{⟨v, z⟩ = c}` of the nonzero functional `v`, then `v = w`. -/
theorem nonzeroVector_eq_of_nonconstantProfile_constant_on_dotFiber
    {q : ℕ} (v w : NonzeroVector q) (profile : F2 → Sign)
    (hprofile : profile 0 ≠ profile 1) (c : F2)
    (hconstant : ∀ z z' : Fin q → F2,
      dotProduct v.1 z = c → dotProduct v.1 z' = c →
        profile (dotProduct z w.1) = profile (dotProduct z' w.1)) :
    v = w := by
  by_contra hvw
  have hvwValue : v.1 ≠ w.1 := by
    intro heq
    exact hvw (Subtype.ext heq)
  obtain ⟨r, s, hvr, hwr, hvs, hws⟩ :=
    exists_dualVectors_of_ne v.2 w.2 hvwValue
  let a : Fin q → F2 := if c = 0 then 0 else r
  have hva : dotProduct v.1 a = c := by
    by_cases hc : c = 0
    · simp [a, hc]
    · have hcOne : c = 1 := by
        rcases f2_eq_zero_or_one c with hzero | hone
        · exact False.elim (hc hzero)
        · exact hone
      simp [a, hvr, hcOne]
  have hvaAdd : dotProduct v.1 (a + s) = c := by
    rw [dotProduct_add, hva, hvs, add_zero]
  have hprofiles := hconstant a (a + s) hva hvaAdd
  have hprofileInjective : Function.Injective profile := by
    intro b b' hbb'
    rcases f2_eq_zero_or_one b with rfl | rfl <;>
      rcases f2_eq_zero_or_one b' with rfl | rfl
    · rfl
    · exact False.elim (hprofile hbb')
    · exact False.elim (hprofile hbb'.symm)
    · rfl
  have hdots := hprofileInjective hprofiles
  rw [dotProduct_comm (a + s) w.1, dotProduct_add,
    dotProduct_comm w.1 a, hws] at hdots
  have hzeroOne := congrArg (fun b : F2 ↦ dotProduct a w.1 + b) hdots
  rw [f2_add_self, ← add_assoc, f2_add_self, zero_add] at hzeroOne
  exact zero_ne_one hzeroOne

/-- If the restriction of `G` to an active affine row line is constant, the sign function of `G`
has a rowless presentation. -/
theorem exists_rowlessPresentation_of_affineRowLineActive_of_constant
    {p q : ℕ} (G : Cross p q) (X : MatrixSpace p q) (d : NonzeroVector p)
    (hactive : G.AffineRowLineActive d)
    (hconstant : IsConstantRowSketch (G.affineRowLineRestriction X d)) :
    ∃ H : Cross p q, IsRowlessPresentationOf G H := by
  rcases hconstant with ⟨value, hvalue⟩
  cases G with
  | rowSketch u phi =>
      rcases hactive with ⟨w, hw, hpair⟩
      simp only [rowDirection?] at hw
      split at hw
      next hu =>
        have hwu : w.1 = u := by
          exact congrArg Subtype.val (Option.some.inj hw).symm
        rw [hwu] at hpair
        let H : Cross p q := columnSketch 0 (fun _ ↦ value)
        refine ⟨H, ?_, ?_⟩
        · simp [H, rowDirection?]
        · intro T
          have hline := hvalue (rowReadout u X + rowReadout u T)
          have hreadout :
              rowReadout u
                  (X + outerProduct d.1 (rowReadout u X + rowReadout u T)) =
                rowReadout u T := by
            rw [rowReadout_add, rowReadout_outerProduct, hpair]
            ext j
            change rowReadout u X j +
              1 * (rowReadout u X j + rowReadout u T j) = rowReadout u T j
            rw [one_mul]
            rw [← add_assoc, f2_add_self, zero_add]
          change phi (rowReadout u
            (X + outerProduct d.1 (rowReadout u X + rowReadout u T))) = value at hline
          rw [hreadout] at hline
          simpa [H] using hline.symm
      next hu =>
        cases hw
  | columnSketch v psi =>
      rcases hactive with ⟨w, hw, _hpair⟩
      simp [rowDirection?] at hw
  | mixedCross u v hu hv sigma phi psi =>
      rcases hactive with ⟨w, hw, hpair⟩
      have hwu : w.1 = u := by
        exact congrArg Subtype.val (Option.some.inj hw).symm
      rw [hwu] at hpair
      let replacement : (Fin p → F2) → Sign := fun y ↦
        if dotProduct u y = sigma then value else psi y
      let H : Cross p q := columnSketch v replacement
      refine ⟨H, ?_, ?_⟩
      · simp [H, rowDirection?]
      · intro T
        have hcompat := dotProduct_rowReadout_eq_dotProduct_columnReadout u v T
        by_cases hbranch : dotProduct v (rowReadout u T) = sigma
        · have hcolumn : dotProduct u (columnReadout T v) = sigma := by
            exact hcompat.symm.trans hbranch
          rw [mixedCross_apply_of_branch_eq _ _ _ _ _ _ _ _ hbranch]
          simp only [H, replacement, columnSketch_apply, hcolumn, ite_true]
          have hline := hvalue (rowReadout u X + rowReadout u T)
          have hreadout :
              rowReadout u
                  (X + outerProduct d.1 (rowReadout u X + rowReadout u T)) =
                rowReadout u T := by
            rw [rowReadout_add, rowReadout_outerProduct, hpair]
            ext j
            change rowReadout u X j +
              1 * (rowReadout u X j + rowReadout u T j) = rowReadout u T j
            rw [one_mul]
            rw [← add_assoc, f2_add_self, zero_add]
          have hlineBranch :
              dotProduct v
                  (rowReadout u
                    (X + outerProduct d.1
                      (rowReadout u X + rowReadout u T))) = sigma := by
            rw [hreadout]
            exact hbranch
          rw [affineRowLineRestriction,
            mixedCross_apply_of_branch_eq _ _ _ _ _ _ _ _ hlineBranch] at hline
          rw [hreadout] at hline
          exact hline.symm
        · have hcolumn : dotProduct u (columnReadout T v) ≠ sigma := by
            intro hcolumn
            apply hbranch
            exact hcompat.trans hcolumn
          rw [mixedCross_apply_of_branch_ne _ _ _ _ _ _ _ _ hbranch]
          simp [H, replacement, hcolumn]

/-- If the restriction of `G` to an active affine row line is a function of one nonzero column
parity, the sign function of `G` has a rowless presentation. -/
theorem exists_rowlessPresentation_of_affineRowLineActive_of_columnParity
    {p q : ℕ} (G : Cross p q) (X : MatrixSpace p q) (d : NonzeroVector p)
    (hactive : G.AffineRowLineActive d)
    (hparity : IsColumnParityRowSketch (G.affineRowLineRestriction X d)) :
    ∃ H : Cross p q, IsRowlessPresentationOf G H := by
  obtain ⟨w, profile, hprofile⟩ := hparity
  by_cases hprofileNonconstant : profile 0 ≠ profile 1
  · cases G with
    | rowSketch u phi =>
        rcases hactive with ⟨r, hr, hpair⟩
        simp only [rowDirection?] at hr
        split at hr
        next hu =>
          have hru : r.1 = u := by
            exact congrArg Subtype.val (Option.some.inj hr).symm
          rw [hru] at hpair
          let replacement : (Fin p → F2) → Sign := fun y ↦
            profile (dotProduct (rowReadout u X) w.1 + dotProduct u y)
          let H : Cross p q := columnSketch w.1 replacement
          refine ⟨H, ?_, ?_⟩
          · simp [H, rowDirection?]
          · intro T
            have hreadout :
                rowReadout u
                    (X + outerProduct d.1 (rowReadout u X + rowReadout u T)) =
                  rowReadout u T := by
              rw [rowReadout_add, rowReadout_outerProduct, hpair]
              ext j
              change rowReadout u X j +
                1 * (rowReadout u X j + rowReadout u T j) = rowReadout u T j
              rw [one_mul, ← add_assoc, f2_add_self, zero_add]
            have hline := hprofile (rowReadout u X + rowReadout u T)
            change phi (rowReadout u
              (X + outerProduct d.1 (rowReadout u X + rowReadout u T))) = _ at hline
            rw [hreadout] at hline
            change replacement (columnReadout T w.1) = phi (rowReadout u T)
            rw [hline]
            unfold replacement
            rw [← dotProduct_rowReadout_eq_dotProduct_columnReadout u w.1 T]
            rw [dotProduct_comm w.1 (rowReadout u T)]
            congr 1
            rw [dotProduct_comm (rowReadout u X + rowReadout u T) w.1,
              dotProduct_add, dotProduct_comm w.1 (rowReadout u X),
              dotProduct_comm w.1 (rowReadout u T)]
        next hu =>
          cases hr
    | columnSketch v psi =>
        rcases hactive with ⟨r, hr, _hpair⟩
        simp [rowDirection?] at hr
    | mixedCross u v hu hv sigma phi psi =>
        rcases hactive with ⟨r, hr, hpair⟩
        have hru : r.1 = u := by
          exact congrArg Subtype.val (Option.some.inj hr).symm
        rw [hru] at hpair
        let c := sigma + dotProduct v (rowReadout u X) + 1
        have hconstantFiber : ∀ z z' : Fin q → F2,
            dotProduct v z = c → dotProduct v z' = c →
              profile (dotProduct z w.1) = profile (dotProduct z' w.1) := by
          intro z z' hz hz'
          have hzBranch :
              dotProduct v (rowReadout u (X + outerProduct d.1 z)) ≠ sigma := by
            apply (f2_eq_add_one_iff_ne _ _).mp
            rw [rowReadout_add, rowReadout_outerProduct, hpair]
            simp only [one_mul]
            rw [dotProduct_add, hz]
            unfold c
            calc
              dotProduct v (rowReadout u X) +
                    (sigma + dotProduct v (rowReadout u X) + 1) =
                  (dotProduct v (rowReadout u X) +
                    dotProduct v (rowReadout u X)) + (sigma + 1) := by
                abel
              _ = sigma + 1 := by rw [f2_add_self, zero_add]
          have hz'Branch :
              dotProduct v (rowReadout u (X + outerProduct d.1 z')) ≠ sigma := by
            apply (f2_eq_add_one_iff_ne _ _).mp
            rw [rowReadout_add, rowReadout_outerProduct, hpair]
            simp only [one_mul]
            rw [dotProduct_add, hz']
            unfold c
            calc
              dotProduct v (rowReadout u X) +
                    (sigma + dotProduct v (rowReadout u X) + 1) =
                  (dotProduct v (rowReadout u X) +
                    dotProduct v (rowReadout u X)) + (sigma + 1) := by
                abel
              _ = sigma + 1 := by rw [f2_add_self, zero_add]
          calc
            profile (dotProduct z w.1) =
                mixedCross u v hu hv sigma phi psi
                  (X + outerProduct d.1 z) := (hprofile z).symm
            _ = psi (columnReadout X v + fun i ↦ c * d.1 i) := by
              rw [mixedCross_apply_of_branch_ne _ _ _ _ _ _ _ _ hzBranch]
              rw [columnReadout_add, columnReadout_outerProduct,
                dotProduct_comm z v, hz]
            _ = mixedCross u v hu hv sigma phi psi
                  (X + outerProduct d.1 z') := by
              rw [mixedCross_apply_of_branch_ne _ _ _ _ _ _ _ _ hz'Branch]
              rw [columnReadout_add, columnReadout_outerProduct,
                dotProduct_comm z' v, hz']
            _ = profile (dotProduct z' w.1) := hprofile z'
        have hwv : w = ⟨v, hv⟩ :=
          (nonzeroVector_eq_of_nonconstantProfile_constant_on_dotFiber
            ⟨v, hv⟩ w profile hprofileNonconstant c hconstantFiber).symm
        subst w
        let replacement : (Fin p → F2) → Sign := fun y ↦
          if dotProduct u y = sigma then
            profile (dotProduct (rowReadout u X) v + dotProduct u y)
          else psi y
        let H : Cross p q := columnSketch v replacement
        refine ⟨H, ?_, ?_⟩
        · simp [H, rowDirection?]
        · intro T
          have hcompat := dotProduct_rowReadout_eq_dotProduct_columnReadout u v T
          by_cases hbranch : dotProduct v (rowReadout u T) = sigma
          · have hcolumn : dotProduct u (columnReadout T v) = sigma := by
              exact hcompat.symm.trans hbranch
            rw [mixedCross_apply_of_branch_eq _ _ _ _ _ _ _ _ hbranch]
            simp only [H, replacement, columnSketch_apply, hcolumn, ite_true]
            have hreadout :
                rowReadout u
                    (X + outerProduct d.1 (rowReadout u X + rowReadout u T)) =
                  rowReadout u T := by
              rw [rowReadout_add, rowReadout_outerProduct, hpair]
              ext j
              change rowReadout u X j +
                1 * (rowReadout u X j + rowReadout u T j) = rowReadout u T j
              rw [one_mul, ← add_assoc, f2_add_self, zero_add]
            have hline := hprofile (rowReadout u X + rowReadout u T)
            have hlineBranch :
                dotProduct v
                    (rowReadout u
                      (X + outerProduct d.1
                        (rowReadout u X + rowReadout u T))) = sigma := by
              rw [hreadout]
              exact hbranch
            rw [affineRowLineRestriction,
              mixedCross_apply_of_branch_eq _ _ _ _ _ _ _ _ hlineBranch] at hline
            rw [hreadout] at hline
            rw [hline]
            congr 1
            rw [dotProduct_comm (rowReadout u X + rowReadout u T) v,
              dotProduct_add, dotProduct_comm v (rowReadout u X),
              hbranch]
          · have hcolumn : dotProduct u (columnReadout T v) ≠ sigma := by
              intro hcolumn
              apply hbranch
              exact hcompat.trans hcolumn
            rw [mixedCross_apply_of_branch_ne _ _ _ _ _ _ _ _ hbranch]
            simp [H, replacement, hcolumn]
  · apply exists_rowlessPresentation_of_affineRowLineActive_of_constant
      G X d hactive
    refine ⟨profile 0, ?_⟩
    intro z
    rw [hprofile z]
    rcases f2_eq_zero_or_one (dotProduct z w.1) with hzero | hone
    · rw [hzero]
    · rw [hone, not_ne_iff.mp hprofileNonconstant]

/-- The restriction of the semantic row normal form to an active affine row line is not
constant. -/
theorem not_constant_affineRowLineRestriction_of_semanticRowNormalize_active
    {p q : ℕ} (G : Cross p q) (X : MatrixSpace p q) (d : NonzeroVector p)
    (hactive : G.semanticRowNormalize.AffineRowLineActive d) :
    ¬IsConstantRowSketch
      (G.semanticRowNormalize.affineRowLineRestriction X d) := by
  intro hconstant
  rcases hactive with ⟨u, hrow, hpair⟩
  have hessential :=
    not_exists_rowlessPresentation_of_semanticRowDirection G u hrow
  obtain ⟨H, hHrowless, hHeval⟩ :=
    exists_rowlessPresentation_of_affineRowLineActive_of_constant
      G.semanticRowNormalize X d ⟨u, hrow, hpair⟩ hconstant
  apply hessential
  refine ⟨H, hHrowless, ?_⟩
  intro T
  exact (hHeval T).trans (semanticRowNormalize_apply G T)

/-- The restriction of the semantic row normal form to an active affine row line is not a
function of one nonzero column parity. -/
theorem not_columnParity_affineRowLineRestriction_of_semanticRowNormalize_active
    {p q : ℕ} (G : Cross p q) (X : MatrixSpace p q) (d : NonzeroVector p)
    (hactive : G.semanticRowNormalize.AffineRowLineActive d) :
    ¬IsColumnParityRowSketch
      (G.semanticRowNormalize.affineRowLineRestriction X d) := by
  intro hparity
  rcases hactive with ⟨u, hrow, hpair⟩
  have hessential :=
    not_exists_rowlessPresentation_of_semanticRowDirection G u hrow
  obtain ⟨H, hHrowless, hHeval⟩ :=
    exists_rowlessPresentation_of_affineRowLineActive_of_columnParity
      G.semanticRowNormalize X d ⟨u, hrow, hpair⟩ hparity
  apply hessential
  refine ⟨H, hHrowless, ?_⟩
  intro T
  exact (hHeval T).trans (semanticRowNormalize_apply G T)

end Cross

end
end Grassmann.BilinearForms
