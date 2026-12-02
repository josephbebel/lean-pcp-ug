import Grassmann.DegreeOne.Polar.SectionClassification

/-!
# Constant and hyperplane sections of reduced functions
-/

namespace Grassmann.DegreeOne.Polar

open Grassmann.Affine

noncomputable section

open scoped Classical BigOperators

universe u

variable {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]

/-- If neither reduction applies to `f`, every restriction of `f` to a maximal flat is constant,
`π⁺` or `1 - π⁺`: a point or `p⁺ ∨ π⁺` restriction would make one of the reductions
applicable. -/
theorem polar_reduced_maximal_section_is_constant_or_hyperplane [Fintype V] {n k : ℕ}
    (hClassify : BinaryGrassmannClassification.{u} n k)
    (Q : QuadraticForm (ZMod 2) V)
    (f : IsotropicSpace Q k → ℝ)
    (hf : IsBooleanDegreeOne
      (fun q : LinFlat (ZMod 2) V 1 =>
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator (k := k) q ∘ toLinFlat (Q := Q) (k := k)) f)
    (hpositive : ¬polarPositiveSectionAvailable (n := n) f)
    (hnegative : ¬polarNegativeSectionAvailable (n := n) f)
    (A : LinFlat (ZMod 2) V n) (hA : IsIsotropicSubmodule Q A.carrier) :
    restrictToMaximal A hA f = (fun _ => (1 : ℝ)) ∨
      restrictToMaximal A hA f = (fun _ => (0 : ℝ)) ∨
      ∃ π : LinFlat (ZMod 2) A.carrier (n - 1),
        restrictToMaximal A hA f = Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator π ∨
        restrictToMaximal A hA f = (fun L => 1 - Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator π L) := by
  classical
  have hloc := maximal_restriction_isTrivial hClassify A hA f hf
  have htriv : Grassmann.DegreeOne.GrassmannGraph.IsTrivial (show Module.finrank (ZMod 2) A.carrier = n by
      exact A.finrank_eq) (restrictToMaximal A hA f) := by
    rcases hloc with hloc | hloc
    · exact hloc
    · simpa using Grassmann.DegreeOne.GrassmannGraph.isTrivial_complement A.finrank_eq hloc
  let e := LinFlat.belowEquivSubspace A (t := 1)
  have hpoint_available : ∀ (g : IsotropicSpace Q k → ℝ)
      (q : LinFlat (ZMod 2) A.carrier 1),
      restrictToMaximal A hA g = Grassmann.DegreeOne.GrassmannGraph.pointIndicator q →
      polarPositiveSectionAvailable (n := n) g := by
    intro g q hq
    let p : LinFlat (ZMod 2) V 1 := (e.symm q).1
    have hpA : p.carrier ≤ A.carrier := (e.symm q).2
    let A' : MaximalIsotropicThroughPoint Q p n := ⟨A, hA, hpA⟩
    have heq : e (show A.Below 1 from ⟨p, hpA⟩) = q := by
      have hsub : (show A.Below 1 from ⟨p, hpA⟩) = e.symm q := by
        apply Subtype.ext
        rfl
      rw [hsub]
      exact e.apply_symm_apply q
    refine ⟨p, A', ?_⟩
    left
    rw [hq, heq]
  have hmixed_available : ∀ (g : IsotropicSpace Q k → ℝ)
      (q : LinFlat (ZMod 2) A.carrier 1)
      (π : LinFlat (ZMod 2) A.carrier (n - 1)),
      ¬q.carrier ≤ π.carrier →
      restrictToMaximal A hA g = Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q π →
      polarPositiveSectionAvailable (n := n) g := by
    intro g q π hqπ hmix
    let p : LinFlat (ZMod 2) V 1 := (e.symm q).1
    have hpA : p.carrier ≤ A.carrier := (e.symm q).2
    let A' : MaximalIsotropicThroughPoint Q p n := ⟨A, hA, hpA⟩
    have heq : e (show A.Below 1 from ⟨p, hpA⟩) = q := by
      have hsub : (show A.Below 1 from ⟨p, hpA⟩) = e.symm q := by
        apply Subtype.ext
        rfl
      rw [hsub]
      exact e.apply_symm_apply q
    refine ⟨p, A', ?_⟩
    exact Or.inr ⟨π, by rw [heq]; exact hqπ, by rw [hmix, heq]⟩
  rcases htriv with h1 | h0 | hpoint | hhyper | hmixed
  · exact Or.inl h1
  · exact Or.inr (Or.inl h0)
  · rcases hpoint with ⟨q, hq | hq⟩
    · exact False.elim (hpositive (hpoint_available f q hq))
    · have hq' : restrictToMaximal A hA (fun S => 1 - f S) =
          Grassmann.DegreeOne.GrassmannGraph.pointIndicator q := by
        funext L
        change 1 - restrictToMaximal A hA f L = Grassmann.DegreeOne.GrassmannGraph.pointIndicator q L
        rw [congrFun hq L]
        ring
      have hneg := hpoint_available (fun S => 1 - f S) q hq'
      exact False.elim (hnegative hneg)
  · exact Or.inr (Or.inr hhyper)
  · rcases hmixed with ⟨q, π, hqπ, hmix | hmix⟩
    · exact False.elim (hpositive (hmixed_available f q π hqπ hmix))
    · have hmix' : restrictToMaximal A hA (fun S => 1 - f S) =
          Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q π := by
        funext L
        change 1 - restrictToMaximal A hA f L =
          Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q π L
        rw [congrFun hmix L]
        ring
      have hneg := hmixed_available (fun S => 1 - f S) q π hqπ hmix'
      exact False.elim (hnegative hneg)

/-- If neither reduction applies, a section `π⁺` with `p ∉ π` on one maximal flat through `p`
propagates to every maximal flat through `p`; reducedness excludes the constant
neighbours. -/
theorem polar_reduced_hyperplane_trans [Fintype V] {n k : ℕ}
    (hClassify : BinaryGrassmannClassification.{u} n k)
    (hV : Module.finrank (ZMod 2) V = 2 * n)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    (Q : QuadraticForm (ZMod 2) V) (hQ : IsPlusType Q n)
    (p : LinFlat (ZMod 2) V 1)
    (A B : MaximalIsotropicThroughPoint Q p n)
    (f : IsotropicSpace Q k → ℝ)
    (hf : IsBooleanDegreeOne
      (fun q : LinFlat (ZMod 2) V 1 =>
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator (k := k) q ∘ toLinFlat (Q := Q) (k := k)) f)
    (hpositive : ¬polarPositiveSectionAvailable (n := n) f)
    (hnegative : ¬polarNegativeSectionAvailable (n := n) f)
    (hAhyper : ∃ π : LinFlat (ZMod 2) A.1.carrier (n - 1),
      ¬((LinFlat.belowEquivSubspace A.1 (t := 1))
          (show A.1.Below 1 from ⟨p, A.2.2⟩)).carrier ≤ π.carrier ∧
      restrictToMaximal A.1 A.2.1 f = Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator π) :
    ∃ π : LinFlat (ZMod 2) B.1.carrier (n - 1),
      ¬((LinFlat.belowEquivSubspace B.1 (t := 1))
          (show B.1.Below 1 from ⟨p, B.2.2⟩)).carrier ≤ π.carrier ∧
      restrictToMaximal B.1 B.2.1 f = Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator π := by
  have hwalk := maximal_isotropic_through_point_walk_connected hV Q hQ p A B
  let P : MaximalIsotropicThroughPoint Q p n → Prop := fun X =>
    ∃ π : LinFlat (ZMod 2) X.1.carrier (n - 1),
      ¬((LinFlat.belowEquivSubspace X.1 (t := 1))
          (show X.1.Below 1 from ⟨p, X.2.2⟩)).carrier ≤ π.carrier ∧
      restrictToMaximal X.1 X.2.1 f = Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator π
  have hprop : ∀ {X Y : MaximalIsotropicThroughPoint Q p n},
      FiniteGraph.Walk
        (fun U W : MaximalIsotropicThroughPoint Q p n => LinFlat.Adjacent U.1 W.1) X Y →
      P X → P Y := by
    intro X Y w
    induction w with
    | nil X => exact id
    | cons hXY rest ih =>
        rename_i X Y Z
        intro hX
        apply ih
        rcases hX with ⟨πX, hpXπ, hXeq⟩
        let H : LinFlat (ZMod 2) V (n - 1) :=
          LinFlat.infPredFlat X.1 Y.1 hXY
        have hXH : H.carrier ≤ X.1.carrier :=
          LinFlat.infPredFlat_le_left X.1 Y.1 hXY
        have hYH : H.carrier ≤ Y.1.carrier :=
          LinFlat.infPredFlat_le_right X.1 Y.1 hXY
        let eX₁ := LinFlat.belowEquivSubspace X.1 (t := 1)
        let eXₖ := LinFlat.belowEquivSubspace X.1 (t := k)
        let eXτ := LinFlat.belowEquivSubspace X.1 (t := n - 1)
        let pX := eX₁ (show X.1.Below 1 from ⟨p, X.2.2⟩)
        let π' : LinFlat (ZMod 2) V (n - 1) := (eXτ.symm πX).1
        have hpXback := eX₁.symm_apply_apply
          (show X.1.Below 1 from ⟨p, X.2.2⟩)
        have hpXcar : (eX₁.symm pX).1.carrier = p.carrier := by
          exact congrArg (fun T : LinFlat (ZMod 2) V 1 => T.carrier)
            (congrArg Subtype.val hpXback)
        have hπcar : (eXτ.symm πX).1.carrier = π'.carrier := rfl
        have hπX : π'.carrier ≤ X.1.carrier := (eXτ.symm πX).2
        have hpπ' : ¬p.carrier ≤ π'.carrier := by
          intro hpπ'
          have hInd := belowHyperplaneIndicator πX p
            (show p.carrier ≤ X.1.carrier from X.2.2)
          simp only [Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator] at hInd
          have hleft : (eX₁.symm pX).1.carrier ≤
              (eXτ.symm πX).1.carrier := by
            rw [hpXcar, hπcar]
            exact hpπ'
          have htarget : pX.carrier ≤ πX.carrier := by
            by_contra htarget
            have hInd' := hInd
            change (if pX.carrier ≤ πX.carrier then (1 : ℝ) else 0) =
              (if p.carrier ≤ π'.carrier then 1 else 0) at hInd'
            rw [ite_eq_right htarget, ite_eq_left hpπ'] at hInd'
            norm_num at hInd'
          exact hpXπ htarget
        have hpH : p.carrier ≤ H.carrier := by
          change p.carrier ≤ X.1.carrier ⊓ Y.1.carrier
          exact le_inf X.2.2 Y.2.2
        have hHπ : ¬H.carrier ≤ π'.carrier := by
          intro hHπ
          exact hpπ' (le_trans hpH hHπ)
        obtain ⟨ρ, hρeq⟩ :=
          exists_adjacent_hyperplane_intersection H X.1 π' hXH hπX hHπ
        have hρH : ρ.carrier ≤ H.carrier := by
          rw [hρeq]
          exact inf_le_left
        have hpρ : ¬p.carrier ≤ ρ.carrier := by
          intro hpρ
          exact hpπ' (le_trans hpρ (by rw [hρeq]; exact inf_le_right))
        have hrestrict : ∀ (R : LinFlat (ZMod 2) V k) (hRH : R.carrier ≤ H.carrier),
            restrictToMaximal Y.1 Y.2.1 f
              ((LinFlat.belowEquivSubspace Y.1 (t := k))
                (show Y.1.Below k from ⟨R, le_trans hRH hYH⟩)) =
              Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator ρ R := by
          intro R hRH
          have hagree := maximal_restrictions_agree_on_common_subflat
            X.1 Y.1 X.2.1 Y.2.1 R (le_trans hRH hXH) (le_trans hRH hYH) f
          have hXeval := congrFun hXeq
            (eXₖ (show X.1.Below k from ⟨R, le_trans hRH hXH⟩))
          have hInd := belowHyperplaneIndicator πX R
            (le_trans hRH hXH)
          have hρπ : R.carrier ≤ ρ.carrier ↔ R.carrier ≤ π'.carrier := by
            rw [hρeq]
            constructor
            · exact fun h => le_trans h inf_le_right
            · exact fun h => le_inf hRH h
          have hsource :
              Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator πX
                  (eXₖ (show X.1.Below k from ⟨R, le_trans hRH hXH⟩)) =
                Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator ρ R := by
            rw [hInd]
            simp only [Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator]
            rw [hπcar]
            simp [hρπ]
          rw [← hagree, hXeval, hsource]
        have hclass := polar_reduced_maximal_section_is_constant_or_hyperplane
          hClassify Q f hf hpositive hnegative Y.1 Y.2.1
        rcases hclass with hOne | hZero | hHyper
        · exact (adjacent_hyperplane_constant_impossible H Y.1 hYH ρ hρH hk hkn
            (restrictToMaximal Y.1 Y.2.1 f) (Or.inl hOne) hrestrict).elim
        · exact (adjacent_hyperplane_constant_impossible H Y.1 hYH ρ hρH hk hkn
            (restrictToMaximal Y.1 Y.2.1 f) (Or.inr hZero) hrestrict).elim
        · rcases hHyper with ⟨τY, hτY | hτY⟩
          · rcases adjacent_hyperplane_overlap_preserves_nonincidence H Y.1 hYH ρ hρH p
              hpH hpρ hk hkn (restrictToMaximal Y.1 Y.2.1 f)
              ⟨τY, Or.inl hτY⟩ hrestrict with ⟨τY, hpYambient, hYeq⟩
            have hpYlocal : ¬((LinFlat.belowEquivSubspace Y.1 (t := 1))
                (show Y.1.Below 1 from ⟨p, Y.2.2⟩)).carrier ≤ τY.carrier := by
              intro hpYlocal
              have hInd := belowHyperplaneIndicator τY p
                (show p.carrier ≤ Y.1.carrier from Y.2.2)
              have hleft : ((LinFlat.belowEquivSubspace Y.1 (t := 1))
                  (show Y.1.Below 1 from ⟨p, Y.2.2⟩)).carrier ≤ τY.carrier := hpYlocal
              simp only [Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator] at hInd
              rw [ite_eq_left hleft, ite_eq_right hpYambient] at hInd
              norm_num at hInd
            exact ⟨τY, hpYlocal, hYeq⟩
          · rcases adjacent_hyperplane_overlap_preserves_nonincidence H Y.1 hYH ρ hρH p
              hpH hpρ hk hkn (restrictToMaximal Y.1 Y.2.1 f)
              ⟨τY, Or.inr hτY⟩ hrestrict with ⟨τY, hpYambient, hYeq⟩
            have hpYlocal : ¬((LinFlat.belowEquivSubspace Y.1 (t := 1))
                (show Y.1.Below 1 from ⟨p, Y.2.2⟩)).carrier ≤ τY.carrier := by
              intro hpYlocal
              have hInd := belowHyperplaneIndicator τY p
                (show p.carrier ≤ Y.1.carrier from Y.2.2)
              have hleft : ((LinFlat.belowEquivSubspace Y.1 (t := 1))
                  (show Y.1.Below 1 from ⟨p, Y.2.2⟩)).carrier ≤ τY.carrier := hpYlocal
              simp only [Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator] at hInd
              rw [ite_eq_left hleft, ite_eq_right hpYambient] at hInd
              norm_num at hInd
            exact ⟨τY, hpYlocal, hYeq⟩
  exact hprop hwalk hAhyper

/-- The complemented form of `polar_reduced_hyperplane_trans`, applied to `1 - f`; the two
reducedness hypotheses exchange roles under complementation. -/
theorem polar_reduced_hyperplane_compl_trans [Fintype V] {n k : ℕ}
    (hClassify : BinaryGrassmannClassification.{u} n k)
    (hV : Module.finrank (ZMod 2) V = 2 * n)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    (Q : QuadraticForm (ZMod 2) V) (hQ : IsPlusType Q n)
    (p : LinFlat (ZMod 2) V 1)
    (A B : MaximalIsotropicThroughPoint Q p n)
    (f : IsotropicSpace Q k → ℝ)
    (hf : IsBooleanDegreeOne
      (fun q : LinFlat (ZMod 2) V 1 =>
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator (k := k) q ∘ toLinFlat (Q := Q) (k := k)) f)
    (hpositive : ¬polarPositiveSectionAvailable (n := n) f)
    (hnegative : ¬polarNegativeSectionAvailable (n := n) f)
    (hAhyper : ∃ π : LinFlat (ZMod 2) A.1.carrier (n - 1),
      ¬((LinFlat.belowEquivSubspace A.1 (t := 1))
          (show A.1.Below 1 from ⟨p, A.2.2⟩)).carrier ≤ π.carrier ∧
      restrictToMaximal A.1 A.2.1 (fun S => 1 - f S) =
        Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator π) :
    ∃ π : LinFlat (ZMod 2) B.1.carrier (n - 1),
      ¬((LinFlat.belowEquivSubspace B.1 (t := 1))
          (show B.1.Below 1 from ⟨p, B.2.2⟩)).carrier ≤ π.carrier ∧
      restrictToMaximal B.1 B.2.1 (fun S => 1 - f S) =
        Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator π := by
  have hfcomp := isBooleanDegreeOne_compl hf
  have hcompPositive : ¬polarPositiveSectionAvailable (n := n) (fun S => 1 - f S) :=
    hnegative
  have hcompNegative : ¬polarNegativeSectionAvailable (n := n) (fun S => 1 - f S) := by
    simpa [polarNegativeSectionAvailable] using hpositive
  exact polar_reduced_hyperplane_trans (hClassify := hClassify) hV hk hkn Q hQ p A B (fun S => 1 - f S)
    hfcomp hcompPositive hcompNegative hAhyper

end

end Grassmann.DegreeOne.Polar
