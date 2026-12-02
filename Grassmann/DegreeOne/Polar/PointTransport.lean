import Grassmann.DegreeOne.Polar.SectionClassification

/-!
# Propagation of point and mixed polar sections
-/

namespace Grassmann.DegreeOne.Polar

open Grassmann.Affine

noncomputable section

open scoped Classical BigOperators

universe u

variable {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]

/-- Part (a) of Lemma 5.4: if the restriction of `f` to one maximal isotropic flat through `p` is
`p⁺`, then so is its restriction to every maximal isotropic flat through `p`.  The point form is
propagated across each adjacent pair and then along the connected graph of maximal flats
through `p`. -/
theorem polar_pt_trans_point [Fintype V] {n k : ℕ}
    (hClassify : BinaryGrassmannClassification.{u} n k)
    (hV : Module.finrank (ZMod 2) V = 2 * n)
    (Q : QuadraticForm (ZMod 2) V) (hQ : IsPlusType Q n)
    (p : LinFlat (ZMod 2) V 1)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    (A B : MaximalIsotropicThroughPoint Q p n)
    (f : IsotropicSpace Q k → ℝ)
    (hf : IsBooleanDegreeOne
      (fun q : LinFlat (ZMod 2) V 1 =>
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator (k := k) q ∘ toLinFlat (Q := Q) (k := k)) f)
    (hApoint : restrictToMaximal A.1 A.2.1 f =
      Grassmann.DegreeOne.GrassmannGraph.pointIndicator
        ((LinFlat.belowEquivSubspace A.1 (t := 1))
          (show A.1.Below 1 from ⟨p, A.2.2⟩))) :
    restrictToMaximal B.1 B.2.1 f =
      Grassmann.DegreeOne.GrassmannGraph.pointIndicator
        ((LinFlat.belowEquivSubspace B.1 (t := 1))
          (show B.1.Below 1 from ⟨p, B.2.2⟩)) := by
  have hwalk := maximal_isotropic_through_point_walk_connected hV Q hQ p A B
  let P : MaximalIsotropicThroughPoint Q p n → Prop := fun X =>
    restrictToMaximal X.1 X.2.1 f =
      Grassmann.DegreeOne.GrassmannGraph.pointIndicator
        ((LinFlat.belowEquivSubspace X.1 (t := 1))
          (show X.1.Below 1 from ⟨p, X.2.2⟩))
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
        let H : LinFlat (ZMod 2) V (n - 1) :=
          LinFlat.infPredFlat X.1 Y.1 hXY
        have hXH : H.carrier ≤ X.1.carrier :=
          LinFlat.infPredFlat_le_left X.1 Y.1 hXY
        have hYH : H.carrier ≤ Y.1.carrier :=
          LinFlat.infPredFlat_le_right X.1 Y.1 hXY
        have hrestrict : ∀ (R : LinFlat (ZMod 2) V k) (hRH : R.carrier ≤ H.carrier),
            restrictToMaximal Y.1 Y.2.1 f
              ((LinFlat.belowEquivSubspace Y.1 (t := k))
                (show Y.1.Below k from ⟨R, le_trans hRH hYH⟩)) =
              Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R := by
          intro R hRH
          have hagree := maximal_restrictions_agree_on_common_subflat
            X.1 Y.1 X.2.1 Y.2.1 R (le_trans hRH hXH) (le_trans hRH hYH) f
          have hXeval := congrFun hX
            ((LinFlat.belowEquivSubspace X.1 (t := k))
              (show X.1.Below k from ⟨R, le_trans hRH hXH⟩))
          have hptrans :
              Grassmann.DegreeOne.GrassmannGraph.pointIndicator
                  ((LinFlat.belowEquivSubspace X.1 (t := 1))
                    (show X.1.Below 1 from ⟨p, X.2.2⟩))
                  ((LinFlat.belowEquivSubspace X.1 (t := k))
                    (show X.1.Below k from ⟨R, le_trans hRH hXH⟩)) =
                Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R := by
            let e₁ := LinFlat.belowEquivSubspace X.1 (t := 1)
            let eₖ := LinFlat.belowEquivSubspace X.1 (t := k)
            let pX := e₁ (show X.1.Below 1 from ⟨p, X.2.2⟩)
            let RX : X.1.Below k := ⟨R, le_trans hRH hXH⟩
            have hInd := belowPointIndicator (A := X.1) (eₖ RX) pX
            simp only [Grassmann.DegreeOne.GrassmannGraph.pointIndicator] at hInd ⊢
            have hRXback := eₖ.symm_apply_apply RX
            have hRXcar := congrArg (fun T : LinFlat (ZMod 2) V k => T.carrier)
              (congrArg Subtype.val hRXback)
            have hpXback := e₁.symm_apply_apply
              (show X.1.Below 1 from ⟨p, X.2.2⟩)
            have hpXcar := congrArg (fun T : LinFlat (ZMod 2) V 1 => T.carrier)
              (congrArg Subtype.val hpXback)
            rw [hRXcar, hpXcar] at hInd
            exact hInd.symm
          rw [← hagree, hXeval, hptrans]
        have htrivY : Grassmann.DegreeOne.GrassmannGraph.IsTrivial
            (show Module.finrank (ZMod 2) Y.1.carrier = n by exact Y.1.finrank_eq)
            (restrictToMaximal Y.1 Y.2.1 f) := by
          rcases maximal_restriction_isTrivial hClassify Y.1 Y.2.1 f hf with hYtriv | hYcomp
          · exact hYtriv
          · have hc := Grassmann.DegreeOne.GrassmannGraph.isTrivial_complement Y.1.finrank_eq hYcomp
            have hdouble :
                (fun L => 1 - (1 - restrictToMaximal Y.1 Y.2.1 f L)) =
                  restrictToMaximal Y.1 Y.2.1 f := by
              funext L
              ring
            rw [hdouble] at hc
            exact hc
        have hpH : p.carrier ≤ H.carrier := by
          change p.carrier ≤ X.1.carrier ⊓ Y.1.carrier
          exact le_inf X.2.2 Y.2.2
        exact adjacent_point_overlap H Y.1 hYH p
          hpH hk hkn
          (restrictToMaximal Y.1 Y.2.1 f)
          htrivY hrestrict
  exact hprop hwalk hApoint

theorem polar_pt_trans_mixed [Fintype V] {n k : ℕ}
    (hClassify : BinaryGrassmannClassification.{u} n k)
    (hV : Module.finrank (ZMod 2) V = 2 * n)
    (Q : QuadraticForm (ZMod 2) V) (hQ : IsPlusType Q n)
    (p : LinFlat (ZMod 2) V 1)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    (A B : MaximalIsotropicThroughPoint Q p n)
    (f : IsotropicSpace Q k → ℝ)
    (hf : IsBooleanDegreeOne
      (fun q : LinFlat (ZMod 2) V 1 =>
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator (k := k) q ∘ toLinFlat (Q := Q) (k := k)) f)
    (hAmixed : ∃ π : LinFlat (ZMod 2) A.1.carrier (n - 1),
      ¬((LinFlat.belowEquivSubspace A.1 (t := 1))
          (show A.1.Below 1 from ⟨p, A.2.2⟩)).carrier ≤ π.carrier ∧
      restrictToMaximal A.1 A.2.1 f =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator
          ((LinFlat.belowEquivSubspace A.1 (t := 1))
            (show A.1.Below 1 from ⟨p, A.2.2⟩)) π) :
    ∃ π : LinFlat (ZMod 2) B.1.carrier (n - 1),
      ¬((LinFlat.belowEquivSubspace B.1 (t := 1))
          (show B.1.Below 1 from ⟨p, B.2.2⟩)).carrier ≤ π.carrier ∧
      restrictToMaximal B.1 B.2.1 f =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator
          ((LinFlat.belowEquivSubspace B.1 (t := 1))
            (show B.1.Below 1 from ⟨p, B.2.2⟩)) π := by
  have hwalk := maximal_isotropic_through_point_walk_connected hV Q hQ p A B
  let P : MaximalIsotropicThroughPoint Q p n → Prop := fun X =>
    ∃ π : LinFlat (ZMod 2) X.1.carrier (n - 1),
      ¬((LinFlat.belowEquivSubspace X.1 (t := 1))
          (show X.1.Below 1 from ⟨p, X.2.2⟩)).carrier ≤ π.carrier ∧
      restrictToMaximal X.1 X.2.1 f =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator
          ((LinFlat.belowEquivSubspace X.1 (t := 1))
            (show X.1.Below 1 from ⟨p, X.2.2⟩)) π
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
          apply hpXπ
          have hInd := belowPointIndicator (A := X.1) πX pX
          simp only [Grassmann.DegreeOne.GrassmannGraph.pointIndicator] at hInd
          have hleft : (eX₁.symm pX).1.carrier ≤ (eXτ.symm πX).1.carrier := by
            rw [hpXcar, hπcar]
            exact hpπ'
          have htarget : pX.carrier ≤ πX.carrier := by
            by_contra htarget
            simp [htarget] at hInd
            exact hInd hleft
          exact htarget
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
              Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p ρ R := by
          intro R hRH
          have hagree := maximal_restrictions_agree_on_common_subflat
            X.1 Y.1 X.2.1 Y.2.1 R (le_trans hRH hXH) (le_trans hRH hYH) f
          have hXeval := congrFun hXeq
            (eXₖ (show X.1.Below k from ⟨R, le_trans hRH hXH⟩))
          have hInd := belowPointOrHyperplaneIndicator pX πX R
            (le_trans hRH hXH)
          have hρπ : R.carrier ≤ ρ.carrier ↔ R.carrier ≤ π'.carrier := by
            rw [hρeq]
            constructor
            · exact fun h => le_trans h inf_le_right
            · exact fun h => le_inf hRH h
          have hsource :
              Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator pX πX
                  (eXₖ (show X.1.Below k from ⟨R, le_trans hRH hXH⟩)) =
                Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p ρ R := by
            rw [hInd]
            simp only [Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator]
            rw [hpXcar, hπcar]
            simp [hρπ]
          rw [← hagree, hXeval, hsource]
        have htrivY : Grassmann.DegreeOne.GrassmannGraph.IsTrivial
            (show Module.finrank (ZMod 2) Y.1.carrier = n by exact Y.1.finrank_eq)
            (restrictToMaximal Y.1 Y.2.1 f) := by
          rcases maximal_restriction_isTrivial hClassify Y.1 Y.2.1 f hf with hYtriv | hYcomp
          · exact hYtriv
          · have hc := Grassmann.DegreeOne.GrassmannGraph.isTrivial_complement Y.1.finrank_eq hYcomp
            have hdouble :
                (fun L => 1 - (1 - restrictToMaximal Y.1 Y.2.1 f L)) =
                  restrictToMaximal Y.1 Y.2.1 f := by
              funext L
              ring
            rw [hdouble] at hc
            exact hc
        rcases adjacent_mixed_overlap H Y.1 hYH p
            hpH ρ hρH hpρ hk hkn
            (restrictToMaximal Y.1 Y.2.1 f) htrivY hrestrict with
          ⟨τY, hpYτY, hYeq⟩
        exact ⟨τY, hpYτY, hYeq⟩
  exact hprop hwalk hAmixed

/-- If the restriction of `f` to a maximal flat through `p` is `p⁺` or `p⁺ ∨ π⁺`, then `f = 1` on
every isotropic `k`-space containing `p`.  Extend such a space `S` to a maximal flat through `p`
(`exists_maximal_isotropic_containing`), propagate the section by Lemma 5.4, and evaluate at
`S`. -/
theorem polar_positive_section_implies_global_one [Fintype V] {n k : ℕ}
    (hClassify : BinaryGrassmannClassification.{u} n k)
    (hV : Module.finrank (ZMod 2) V = 2 * n)
    (Q : QuadraticForm (ZMod 2) V) (hQ : IsPlusType Q n)
    (p : LinFlat (ZMod 2) V 1)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    (A : MaximalIsotropicThroughPoint Q p n)
    (f : IsotropicSpace Q k → ℝ)
    (hf : IsBooleanDegreeOne
      (fun q : LinFlat (ZMod 2) V 1 =>
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator (k := k) q ∘ toLinFlat (Q := Q) (k := k)) f)
    (hsource :
      restrictToMaximal A.1 A.2.1 f =
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator
          ((LinFlat.belowEquivSubspace A.1 (t := 1))
            (show A.1.Below 1 from ⟨p, A.2.2⟩)) ∨
      ∃ π : LinFlat (ZMod 2) A.1.carrier (n - 1),
        ¬((LinFlat.belowEquivSubspace A.1 (t := 1))
            (show A.1.Below 1 from ⟨p, A.2.2⟩)).carrier ≤ π.carrier ∧
        restrictToMaximal A.1 A.2.1 f =
          Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator
            ((LinFlat.belowEquivSubspace A.1 (t := 1))
              (show A.1.Below 1 from ⟨p, A.2.2⟩)) π) :
    ∀ S : IsotropicSpace Q k,
      p.carrier ≤ (toLinFlat (Q := Q) (k := k) S).carrier → f S = 1 := by
  intro S hpS
  obtain ⟨Bflat, hBiso, hSB⟩ :=
    exists_maximal_isotropic_containing hV Q hQ S.1 S.2
  have hpB : p.carrier ≤ Bflat.carrier := le_trans hpS hSB
  let B : MaximalIsotropicThroughPoint Q p n := ⟨Bflat, hBiso, hpB⟩
  rcases hsource with hpoint | hmixed
  · have hBpoint := polar_pt_trans_point (hClassify := hClassify) hV Q hQ p hk hkn A B f hf hpoint
    have hEval := congrFun hBpoint
      ((LinFlat.belowEquivSubspace B.1 (t := k))
        (show B.1.Below k from ⟨S.1, hSB⟩))
    have htransport :
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator
            ((LinFlat.belowEquivSubspace B.1 (t := 1))
              (show B.1.Below 1 from ⟨p, B.2.2⟩))
            ((LinFlat.belowEquivSubspace B.1 (t := k))
              (show B.1.Below k from ⟨S.1, hSB⟩)) =
          Grassmann.DegreeOne.GrassmannGraph.pointIndicator p S.1 := by
      let e₁ := LinFlat.belowEquivSubspace B.1 (t := 1)
      let eₖ := LinFlat.belowEquivSubspace B.1 (t := k)
      let pB := e₁ (show B.1.Below 1 from ⟨p, B.2.2⟩)
      let SB : B.1.Below k := ⟨S.1, hSB⟩
      have hInd := belowPointIndicator (A := B.1) (eₖ SB) pB
      simp only [Grassmann.DegreeOne.GrassmannGraph.pointIndicator] at hInd ⊢
      have hSBback := eₖ.symm_apply_apply SB
      have hSBcar := congrArg (fun z : B.1.Below k => z.1.carrier) hSBback
      have hpBback := e₁.symm_apply_apply
        (show B.1.Below 1 from ⟨p, B.2.2⟩)
      have hpBcar := congrArg (fun z : B.1.Below 1 => z.1.carrier) hpBback
      rw [hSBcar, hpBcar] at hInd
      exact hInd.symm
    have hrestrict :
        restrictToMaximal B.1 B.2.1 f
          ((LinFlat.belowEquivSubspace B.1 (t := k))
            (show B.1.Below k from ⟨S.1, hSB⟩)) = f S := by
      dsimp [restrictToMaximal, maximalFlatRestriction]
      apply congrArg f
      apply Subtype.ext
      apply LinFlat.ext
      let e := LinFlat.belowEquivSubspace B.1 (t := k)
      change (e.symm (e ⟨S.1, hSB⟩)).1.carrier = S.1.carrier
      have hback := e.symm_apply_apply (show B.1.Below k from ⟨S.1, hSB⟩)
      exact congrArg (fun z : B.1.Below k => z.1.carrier) hback
    rw [← hrestrict, hEval, htransport]
    have hpS' : p.carrier ≤ S.1.carrier := by
      simpa [toLinFlat] using hpS
    simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hpS']
  · have hBmixed := polar_pt_trans_mixed (hClassify := hClassify) hV Q hQ p hk hkn A B f hf hmixed
    obtain ⟨π, _hpπ, hBmix⟩ := hBmixed
    have hEval := congrFun hBmix
      ((LinFlat.belowEquivSubspace B.1 (t := k))
        (show B.1.Below k from ⟨S.1, hSB⟩))
    have htransport :
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator
            ((LinFlat.belowEquivSubspace B.1 (t := 1))
              (show B.1.Below 1 from ⟨p, B.2.2⟩)) π
            ((LinFlat.belowEquivSubspace B.1 (t := k))
              (show B.1.Below k from ⟨S.1, hSB⟩)) =
          1 := by
      simp only [Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator]
      have hpointB :
          ((LinFlat.belowEquivSubspace B.1 (t := 1))
            (show B.1.Below 1 from ⟨p, B.2.2⟩)).carrier ≤
          ((LinFlat.belowEquivSubspace B.1 (t := k))
            (show B.1.Below k from ⟨S.1, hSB⟩)).carrier := by
        let e₁ := LinFlat.belowEquivSubspace B.1 (t := 1)
        let eₖ := LinFlat.belowEquivSubspace B.1 (t := k)
        let pB := e₁ (show B.1.Below 1 from ⟨p, B.2.2⟩)
        let SB : B.1.Below k := ⟨S.1, hSB⟩
        have hpt : Grassmann.DegreeOne.GrassmannGraph.pointIndicator pB (eₖ SB) =
            Grassmann.DegreeOne.GrassmannGraph.pointIndicator p S.1 := by
          have hInd := belowPointIndicator (A := B.1) (eₖ SB) pB
          simp only [Grassmann.DegreeOne.GrassmannGraph.pointIndicator] at hInd ⊢
          have hSBback := eₖ.symm_apply_apply SB
          have hSBcar := congrArg (fun z : B.1.Below k => z.1.carrier) hSBback
          have hpBback := e₁.symm_apply_apply
            (show B.1.Below 1 from ⟨p, B.2.2⟩)
          have hpBcar := congrArg (fun z : B.1.Below 1 => z.1.carrier) hpBback
          rw [hSBcar, hpBcar] at hInd
          exact hInd.symm
        have hInd : Grassmann.DegreeOne.GrassmannGraph.pointIndicator pB (eₖ SB) = 1 := by
          rw [hpt]
          have hpS' : p.carrier ≤ S.1.carrier := by
            simpa [toLinFlat] using hpS
          simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hpS']
        by_contra hnot
        change ¬pB.carrier ≤ (eₖ SB).carrier at hnot
        have hzero : Grassmann.DegreeOne.GrassmannGraph.pointIndicator pB (eₖ SB) = 0 := by
          simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hnot]
        rw [hzero] at hInd
        norm_num at hInd
      simp [hpointB]
    have hrestrict :
        restrictToMaximal B.1 B.2.1 f
          ((LinFlat.belowEquivSubspace B.1 (t := k))
            (show B.1.Below k from ⟨S.1, hSB⟩)) = f S := by
      dsimp [restrictToMaximal, maximalFlatRestriction]
      apply congrArg f
      apply Subtype.ext
      apply LinFlat.ext
      let e := LinFlat.belowEquivSubspace B.1 (t := k)
      change (e.symm (e ⟨S.1, hSB⟩)).1.carrier = S.1.carrier
      have hback := e.symm_apply_apply (show B.1.Below k from ⟨S.1, hSB⟩)
      exact congrArg (fun z : B.1.Below k => z.1.carrier) hback
    rw [← hrestrict, hEval, htransport]

/-- The complemented form of `polar_positive_section_implies_global_one`, obtained by applying it
to `1 - f`: if a restriction of `1 - f` through `p` is `p⁺` or `p⁺ ∨ π⁺`, then `f = 0` on every
isotropic `k`-space containing `p`. -/
theorem polar_negative_section_implies_global_zero [Fintype V] {n k : ℕ}
    (hClassify : BinaryGrassmannClassification.{u} n k)
    (hV : Module.finrank (ZMod 2) V = 2 * n)
    (Q : QuadraticForm (ZMod 2) V) (hQ : IsPlusType Q n)
    (p : LinFlat (ZMod 2) V 1)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    (A : MaximalIsotropicThroughPoint Q p n)
    (f : IsotropicSpace Q k → ℝ)
    (hf : IsBooleanDegreeOne
      (fun q : LinFlat (ZMod 2) V 1 =>
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator (k := k) q ∘ toLinFlat (Q := Q) (k := k)) f)
    (hsource :
      restrictToMaximal A.1 A.2.1 (fun S => 1 - f S) =
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator
          ((LinFlat.belowEquivSubspace A.1 (t := 1))
            (show A.1.Below 1 from ⟨p, A.2.2⟩)) ∨
      ∃ π : LinFlat (ZMod 2) A.1.carrier (n - 1),
        ¬((LinFlat.belowEquivSubspace A.1 (t := 1))
            (show A.1.Below 1 from ⟨p, A.2.2⟩)).carrier ≤ π.carrier ∧
        restrictToMaximal A.1 A.2.1 (fun S => 1 - f S) =
          Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator
            ((LinFlat.belowEquivSubspace A.1 (t := 1))
              (show A.1.Below 1 from ⟨p, A.2.2⟩)) π) :
    ∀ S : IsotropicSpace Q k,
      p.carrier ≤ (toLinFlat (Q := Q) (k := k) S).carrier → f S = 0 := by
  intro S hpS
  have hfc := isBooleanDegreeOne_compl hf
  have hone := polar_positive_section_implies_global_one (hClassify := hClassify)
    hV Q hQ p hk hkn A (fun S => 1 - f S) hfc hsource S hpS
  linarith

end

end Grassmann.DegreeOne.Polar
