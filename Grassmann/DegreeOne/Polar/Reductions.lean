import Grassmann.DegreeOne.Polar.PointReductionOverlap
import Grassmann.DegreeOne.Polar.MixedReductionOverlap
import Mathlib.Logic.Relation

/-!
# Finite polar point reductions
-/

namespace Grassmann.DegreeOne.Polar

open Grassmann.Affine

noncomputable section

open scoped Classical BigOperators

universe u

variable {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]

/-- Subtract the point indicator witnessed by a positive maximal section. -/
def PositiveReduction {n k : ℕ} {Q : QuadraticForm (ZMod 2) V}
    (f g : IsotropicSpace Q k → ℝ) : Prop :=
  ∃ (p : LinFlat (ZMod 2) V 1) (A : MaximalIsotropicThroughPoint Q p n),
    HasPositivePointSection A f ∧
      g = fun S ↦ f S - GrassmannGraph.pointIndicator p (toLinFlat S)

/-- Add the point indicator witnessed by a positive section of the complement. -/
def NegativeReduction {n k : ℕ} {Q : QuadraticForm (ZMod 2) V}
    (f g : IsotropicSpace Q k → ℝ) : Prop :=
  ∃ (p : LinFlat (ZMod 2) V 1) (A : MaximalIsotropicThroughPoint Q p n),
    HasPositivePointSection A (fun S ↦ 1 - f S) ∧
      g = fun S ↦ f S + GrassmannGraph.pointIndicator p (toLinFlat S)

/-- Repeating the first reduction terminates in a Boolean degree-1 function to which it no
longer applies, since each step strictly lowers the size of the one-set. -/
theorem exists_polar_positive_reduced [Fintype V] {n k : ℕ}
    (hClassify : BinaryGrassmannClassification.{u} n k)
    (hV : Module.finrank (ZMod 2) V = 2 * n)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    (Q : QuadraticForm (ZMod 2) V) (hQ : IsPlusType Q n)
    (f : IsotropicSpace Q k → ℝ)
    (hf : IsBooleanDegreeOne
      (fun q : LinFlat (ZMod 2) V 1 =>
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator (k := k) q ∘ toLinFlat (Q := Q) (k := k)) f) :
    ∃ g : IsotropicSpace Q k → ℝ,
      Relation.ReflTransGen (PositiveReduction (n := n)) f g ∧
      IsBooleanDegreeOne
        (fun q : LinFlat (ZMod 2) V 1 =>
          Grassmann.DegreeOne.GrassmannGraph.pointIndicator (k := k) q ∘ toLinFlat (Q := Q) (k := k)) g ∧
      ¬polarPositiveSectionAvailable (n := n) g := by
  classical
  let P : ℕ → Prop := fun m =>
    ∀ g : IsotropicSpace Q k → ℝ,
      (polarOneSupport g).card = m →
      IsBooleanDegreeOne
        (fun q : LinFlat (ZMod 2) V 1 =>
          Grassmann.DegreeOne.GrassmannGraph.pointIndicator (k := k) q ∘ toLinFlat (Q := Q) (k := k)) g →
      ∃ h : IsotropicSpace Q k → ℝ,
        Relation.ReflTransGen (PositiveReduction (n := n)) g h ∧
        IsBooleanDegreeOne
          (fun q : LinFlat (ZMod 2) V 1 =>
            Grassmann.DegreeOne.GrassmannGraph.pointIndicator (k := k) q ∘ toLinFlat (Q := Q) (k := k)) h ∧
        ¬polarPositiveSectionAvailable (n := n) h
  have hP : P (polarOneSupport f).card := by
    apply Nat.strong_induction_on
    intro m ih g hcard hg
    by_cases havail : polarPositiveSectionAvailable (n := n) g
    · rcases havail with ⟨p, A, hsource⟩
      have hp := polar_positive_section_implies_global_one (hClassify := hClassify)
        hV Q hQ p hk hkn A g hg hsource
      let g' : IsotropicSpace Q k → ℝ := fun S =>
        g S - Grassmann.DegreeOne.GrassmannGraph.pointIndicator p (toLinFlat (Q := Q) (k := k) S)
      have hg' := isBooleanDegreeOne_polar_and_point_compl g hg p hp
      have hlt := polar_and_point_compl_support_lt p A hk hkn g hp
      have hltm : (polarOneSupport g').card < m := by
        rw [← hcard]
        exact hlt
      obtain ⟨h, hsteps, hh, hstop⟩ := ih _ hltm g' rfl hg'
      exact ⟨h, hsteps.head ⟨p, A, hsource, rfl⟩, hh, hstop⟩
    · exact ⟨g, .refl, hg, havail⟩
  exact hP f rfl hf

/-- Repeating the second reduction terminates in a Boolean degree-1 function to which it no
longer applies, since each step strictly lowers the size of the zero-set. -/
theorem exists_polar_negative_reduced [Fintype V] {n k : ℕ}
    (hClassify : BinaryGrassmannClassification.{u} n k)
    (hV : Module.finrank (ZMod 2) V = 2 * n)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    (Q : QuadraticForm (ZMod 2) V) (hQ : IsPlusType Q n)
    (f : IsotropicSpace Q k → ℝ)
    (hf : IsBooleanDegreeOne
      (fun q : LinFlat (ZMod 2) V 1 =>
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator (k := k) q ∘ toLinFlat (Q := Q) (k := k)) f) :
    ∃ g : IsotropicSpace Q k → ℝ,
      Relation.ReflTransGen (NegativeReduction (n := n)) f g ∧
      IsBooleanDegreeOne
        (fun q : LinFlat (ZMod 2) V 1 =>
          Grassmann.DegreeOne.GrassmannGraph.pointIndicator (k := k) q ∘ toLinFlat (Q := Q) (k := k)) g ∧
      ¬polarNegativeSectionAvailable (n := n) g := by
  classical
  let P : ℕ → Prop := fun m =>
    ∀ g : IsotropicSpace Q k → ℝ,
      (polarZeroSupport g).card = m →
      IsBooleanDegreeOne
        (fun q : LinFlat (ZMod 2) V 1 =>
          Grassmann.DegreeOne.GrassmannGraph.pointIndicator (k := k) q ∘ toLinFlat (Q := Q) (k := k)) g →
      ∃ h : IsotropicSpace Q k → ℝ,
        Relation.ReflTransGen (NegativeReduction (n := n)) g h ∧
        IsBooleanDegreeOne
          (fun q : LinFlat (ZMod 2) V 1 =>
            Grassmann.DegreeOne.GrassmannGraph.pointIndicator (k := k) q ∘ toLinFlat (Q := Q) (k := k)) h ∧
        ¬polarNegativeSectionAvailable (n := n) h
  have hP : P (polarZeroSupport f).card := by
    apply Nat.strong_induction_on
    intro m ih g hcard hg
    by_cases havail : polarNegativeSectionAvailable (n := n) g
    · rcases havail with ⟨p, A, hsource⟩
      have hp := polar_negative_section_implies_global_zero (hClassify := hClassify)
        hV Q hQ p hk hkn A g hg hsource
      let g' : IsotropicSpace Q k → ℝ := fun S =>
        g S + Grassmann.DegreeOne.GrassmannGraph.pointIndicator p (toLinFlat (Q := Q) (k := k) S)
      have hg' := isBooleanDegreeOne_polar_or_point g hg p hp
      have hlt := polar_or_point_zero_support_lt p A hk hkn g hp
      have hltm : (polarZeroSupport g').card < m := by
        rw [← hcard]
        exact hlt
      obtain ⟨h, hsteps, hh, hstop⟩ := ih _ hltm g' rfl hg'
      exact ⟨h, hsteps.head ⟨p, A, hsource, rfl⟩, hh, hstop⟩
    · exact ⟨g, .refl, hg, havail⟩
  exact hP f rfl hf

/-- The second reduction does not make the first one applicable again: if the first reduction
does not apply to `f` and `1 - f` restricts to `p⁺` or `p⁺ ∨ π⁺` on a maximal flat through `p`,
then it does not apply to `f + p⁺` either.  On a maximal flat not containing `p` the added
indicator vanishes and reducedness of `f` applies; on one containing `p` the four preceding
obstruction lemmas apply. -/
theorem polar_or_point_preserves_no_positive [Fintype V] {n k : ℕ}
    (hClassify : BinaryGrassmannClassification.{u} n k)
    (hV : Module.finrank (ZMod 2) V = 2 * n)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    (Q : QuadraticForm (ZMod 2) V) (hQ : IsPlusType Q n)
    (p : LinFlat (ZMod 2) V 1)
    (A : MaximalIsotropicThroughPoint Q p n)
    (f : IsotropicSpace Q k → ℝ)
    (hf : IsBooleanDegreeOne
      (fun q : LinFlat (ZMod 2) V 1 =>
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator (k := k) q ∘ toLinFlat (Q := Q) (k := k)) f)
    (hpositive : ¬polarPositiveSectionAvailable (n := n) f)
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
    ¬polarPositiveSectionAvailable (n := n)
      (fun S => f S + Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
        (toLinFlat (Q := Q) (k := k) S)) := by
  classical
  intro hnew
  rcases hnew with ⟨q, B, hB⟩
  by_cases hpB : p.carrier ≤ B.1.carrier
  · let Bp : MaximalIsotropicThroughPoint Q p n := ⟨B.1, B.2.1, hpB⟩
    let e₁ := LinFlat.belowEquivSubspace B.1 (t := 1)
    let pB := e₁ (show B.1.Below 1 from ⟨p, hpB⟩)
    let qB := e₁ (show B.1.Below 1 from ⟨q, B.2.2⟩)
    rcases hB with hBpoint | ⟨τ, hqτ, hBmix⟩
    · by_cases hqp : q = p
      · subst q
        rcases hsource with hApoint | hAmixed
        · have hBpoint' : restrictToMaximal Bp.1 Bp.2.1
              (fun S => f S + Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
                (toLinFlat (Q := Q) (k := k) S)) =
              Grassmann.DegreeOne.GrassmannGraph.pointIndicator pB := by
            simpa [Bp, pB, qB, e₁] using hBpoint
          exact (polar_or_point_same_point_not_point (hClassify := hClassify) hV hk hkn Q hQ p A f hf
            hApoint ⟨Bp, hBpoint'⟩).elim
        · have hBpoint' : restrictToMaximal Bp.1 Bp.2.1
              (fun S => f S + Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
                (toLinFlat (Q := Q) (k := k) S)) =
              Grassmann.DegreeOne.GrassmannGraph.pointIndicator pB := by
            simpa [Bp, pB, qB, e₁] using hBpoint
          exact (polar_or_point_same_point_not_point_mixed (hClassify := hClassify) hV hk hkn Q hQ p A f hf
            hAmixed ⟨Bp, hBpoint'⟩).elim
      · have hqBne : qB ≠ pB := by
          intro hEq
          apply hqp
          have hsub : (show B.1.Below 1 from ⟨q, B.2.2⟩) =
              (show B.1.Below 1 from ⟨p, hpB⟩) := e₁.injective hEq
          exact LinFlat.ext (congrArg (fun z : B.1.Below 1 => z.1.carrier) hsub)
        have hBpoint' : restrictToMaximal Bp.1 Bp.2.1
            (fun S => f S + Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
              (toLinFlat (Q := Q) (k := k) S)) =
            Grassmann.DegreeOne.GrassmannGraph.pointIndicator qB := by
          simpa [Bp, pB, qB, e₁] using hBpoint
        exact (polar_or_point_distinct_not_point hk hkn Q p f hf Bp
          ⟨qB, hqBne, hBpoint'⟩).elim
    · rcases hsource with hApoint | hAmixed
      · have hBmix' : restrictToMaximal Bp.1 Bp.2.1
            (fun S => f S + Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
              (toLinFlat (Q := Q) (k := k) S)) =
            Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator qB τ := by
          simpa [Bp, qB, e₁] using hBmix
        exact (polar_or_point_not_mixed_point_source (hClassify := hClassify) hV hk hkn Q hQ p A f hf
          hApoint ⟨Bp, qB, τ, hqτ, hBmix'⟩).elim
      · have hBmix' : restrictToMaximal Bp.1 Bp.2.1
            (fun S => f S + Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
              (toLinFlat (Q := Q) (k := k) S)) =
            Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator qB τ := by
          simpa [Bp, qB, e₁] using hBmix
        exact (polar_or_point_not_mixed_mixed_source (hClassify := hClassify) hV hk hkn Q hQ p A f hf
          hAmixed ⟨Bp, qB, τ, hqτ, hBmix'⟩).elim
  · apply hpositive
    have hBsame : restrictToMaximal B.1 B.2.1
        (fun S => f S + Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
          (toLinFlat (Q := Q) (k := k) S)) =
        restrictToMaximal B.1 B.2.1 f := by
      funext L
      have hSle : (toLinFlat (Q := Q) (k := k)
          (maximalFlatRestriction B.1 B.2.1 L)).carrier ≤ B.1.carrier := by
        exact (LinFlat.belowEquivSubspace B.1 (t := k)).symm L |>.2
      have hpS : ¬p.carrier ≤ (toLinFlat (Q := Q) (k := k)
          (maximalFlatRestriction B.1 B.2.1 L)).carrier := by
        intro hpS
        exact hpB (le_trans hpS hSle)
      change f (maximalFlatRestriction B.1 B.2.1 L) +
          Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
            (toLinFlat (Q := Q) (k := k)
              (maximalFlatRestriction B.1 B.2.1 L)) =
        f (maximalFlatRestriction B.1 B.2.1 L)
      simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hpS]
    rcases hB with hBpoint | ⟨τ, hqτ, hBmix⟩
    · exact ⟨q, B, Or.inl (hBsame.symm.trans hBpoint)⟩
    · exact ⟨q, B, Or.inr ⟨τ, hqτ, hBsame.symm.trans hBmix⟩⟩

/-- Repeating the second reduction, starting from a function to which the first reduction does
not apply, terminates in a function to which neither applies.  The size of the zero-set
decreases at every step, and `polar_or_point_preserves_no_positive` keeps the first reduction
inapplicable. -/
theorem exists_polar_negative_reduced_preserving_positive [Fintype V] {n k : ℕ}
    (hClassify : BinaryGrassmannClassification.{u} n k)
    (hV : Module.finrank (ZMod 2) V = 2 * n)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    (Q : QuadraticForm (ZMod 2) V) (hQ : IsPlusType Q n)
    (f : IsotropicSpace Q k → ℝ)
    (hf : IsBooleanDegreeOne
      (fun q : LinFlat (ZMod 2) V 1 =>
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator (k := k) q ∘ toLinFlat (Q := Q) (k := k)) f)
    (hpositive : ¬polarPositiveSectionAvailable (n := n) f) :
    ∃ g : IsotropicSpace Q k → ℝ,
      Relation.ReflTransGen (NegativeReduction (n := n)) f g ∧
      IsBooleanDegreeOne
        (fun q : LinFlat (ZMod 2) V 1 =>
          Grassmann.DegreeOne.GrassmannGraph.pointIndicator (k := k) q ∘ toLinFlat (Q := Q) (k := k)) g ∧
      ¬polarPositiveSectionAvailable (n := n) g ∧
      ¬polarNegativeSectionAvailable (n := n) g := by
  classical
  let P : ℕ → Prop := fun m =>
    ∀ g : IsotropicSpace Q k → ℝ,
      (polarZeroSupport g).card = m →
      IsBooleanDegreeOne
        (fun q : LinFlat (ZMod 2) V 1 =>
          Grassmann.DegreeOne.GrassmannGraph.pointIndicator (k := k) q ∘ toLinFlat (Q := Q) (k := k)) g →
      ¬polarPositiveSectionAvailable (n := n) g →
      ∃ h : IsotropicSpace Q k → ℝ,
        Relation.ReflTransGen (NegativeReduction (n := n)) g h ∧
        IsBooleanDegreeOne
          (fun q : LinFlat (ZMod 2) V 1 =>
            Grassmann.DegreeOne.GrassmannGraph.pointIndicator (k := k) q ∘ toLinFlat (Q := Q) (k := k)) h ∧
        ¬polarPositiveSectionAvailable (n := n) h ∧
        ¬polarNegativeSectionAvailable (n := n) h
  have hP : P (polarZeroSupport f).card := by
    apply Nat.strong_induction_on
    intro m ih g hcard hg hpos
    by_cases havail : polarNegativeSectionAvailable (n := n) g
    · rcases havail with ⟨p, A, hsource⟩
      have hp := polar_negative_section_implies_global_zero (hClassify := hClassify)
        hV Q hQ p hk hkn A g hg hsource
      let g' : IsotropicSpace Q k → ℝ := fun S =>
        g S + Grassmann.DegreeOne.GrassmannGraph.pointIndicator p (toLinFlat (Q := Q) (k := k) S)
      have hg' := isBooleanDegreeOne_polar_or_point g hg p hp
      have hpos' := polar_or_point_preserves_no_positive (hClassify := hClassify)
        hV hk hkn Q hQ p A g hg hpos hsource
      have hlt := polar_or_point_zero_support_lt p A hk hkn g hp
      have hltm : (polarZeroSupport g').card < m := by
        rw [← hcard]
        exact hlt
      obtain ⟨h, hsteps, hh, hposStop, hnegStop⟩ := ih _ hltm g' rfl hg' hpos'
      exact ⟨h, hsteps.head ⟨p, A, hsource, rfl⟩, hh, hposStop, hnegStop⟩
    · exact ⟨g, .refl, hg, hpos, havail⟩
  exact hP f rfl hf hpositive

/-- Both reductions, in the paper's order: every Boolean degree-1 function reduces to one to
which neither reduction applies.  The first reduction is repeated until it no longer applies,
then the second while `exists_polar_negative_reduced_preserving_positive` keeps the first
inapplicable. -/
theorem exists_polar_both_reduced [Fintype V] {n k : ℕ}
    (hClassify : BinaryGrassmannClassification.{u} n k)
    (hV : Module.finrank (ZMod 2) V = 2 * n)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    (Q : QuadraticForm (ZMod 2) V) (hQ : IsPlusType Q n)
    (f : IsotropicSpace Q k → ℝ)
    (hf : IsBooleanDegreeOne
      (fun q : LinFlat (ZMod 2) V 1 =>
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator (k := k) q ∘ toLinFlat (Q := Q) (k := k)) f) :
    ∃ f₁ g : IsotropicSpace Q k → ℝ,
      Relation.ReflTransGen (PositiveReduction (n := n)) f f₁ ∧
      ¬polarPositiveSectionAvailable (n := n) f₁ ∧
      Relation.ReflTransGen (NegativeReduction (n := n)) f₁ g ∧
      IsBooleanDegreeOne
        (fun q : LinFlat (ZMod 2) V 1 =>
          Grassmann.DegreeOne.GrassmannGraph.pointIndicator (k := k) q ∘ toLinFlat (Q := Q) (k := k)) g ∧
      ¬polarPositiveSectionAvailable (n := n) g ∧
      ¬polarNegativeSectionAvailable (n := n) g := by
  obtain ⟨f₁, hsteps₁, hf₁, hpositive₁⟩ := exists_polar_positive_reduced (hClassify := hClassify)
    hV hk hkn Q hQ f hf
  obtain ⟨g, hsteps₂, hg, hpositive, hnegative⟩ :=
    exists_polar_negative_reduced_preserving_positive (hClassify := hClassify)
    hV hk hkn Q hQ f₁ hf₁ hpositive₁
  exact ⟨f₁, g, hsteps₁, hpositive₁, hsteps₂, hg, hpositive, hnegative⟩

end

end Grassmann.DegreeOne.Polar
