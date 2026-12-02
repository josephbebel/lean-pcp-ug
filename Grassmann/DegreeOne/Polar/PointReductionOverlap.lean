import Grassmann.DegreeOne.Polar.PointTransport

/-!
# Point-section comparisons under addition of a point indicator
-/

namespace Grassmann.DegreeOne.Polar

open Grassmann.Affine

noncomputable section

open scoped Classical BigOperators

universe u

variable {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]

/-- After the second reduction at `p` (adding back `p⁺` where `1 - f` restricts to `p⁺`), no
maximal flat through `p` carries the section `p⁺`. -/
theorem polar_or_point_same_point_not_point [Fintype V] {n k : ℕ}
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
    (hApoint : restrictToMaximal A.1 A.2.1 (fun S => 1 - f S) =
      Grassmann.DegreeOne.GrassmannGraph.pointIndicator
        ((LinFlat.belowEquivSubspace A.1 (t := 1))
          (show A.1.Below 1 from ⟨p, A.2.2⟩))) :
    ¬ (∃ B : MaximalIsotropicThroughPoint Q p n,
      restrictToMaximal B.1 B.2.1
          (fun S => f S + Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
            (toLinFlat (Q := Q) (k := k) S)) =
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator
          ((LinFlat.belowEquivSubspace B.1 (t := 1))
            (show B.1.Below 1 from ⟨p, B.2.2⟩))) := by
  classical
  intro hnew
  rcases hnew with ⟨B, hBpoint⟩
  have hfc := isBooleanDegreeOne_compl hf
  have hBcomp := polar_pt_trans_point (hClassify := hClassify) hV Q hQ p hk hkn A B
    (fun S => 1 - f S) hfc hApoint
  let e₁ := LinFlat.belowEquivSubspace B.1 (t := 1)
  let eₖ := LinFlat.belowEquivSubspace B.1 (t := k)
  let pB := e₁ (show B.1.Below 1 from ⟨p, B.2.2⟩)
  have hBnotp : ¬B.1.carrier ≤ p.carrier := by
    intro hBp
    have hdim := Submodule.finrank_mono hBp
    rw [B.1.finrank_eq, p.finrank_eq] at hdim
    omega
  have hklt : k < n := by
    have hk_le_n : k ≤ n := by omega
    omega
  obtain ⟨R, hRB, hpR⟩ :=
    exists_subflat_below_avoiding_point B.1 p B.2.2 hklt
  let LR : B.1.Below k := ⟨R, hRB⟩
  have hcompEval := congrFun hBcomp (eₖ LR)
  have hptrans := belowPointIndicator (A := B.1) (eₖ LR) pB
  simp only [Grassmann.DegreeOne.GrassmannGraph.pointIndicator] at hptrans
  have hRback := eₖ.symm_apply_apply LR
  have hRcar := congrArg (fun T : LinFlat (ZMod 2) V k => T.carrier)
    (congrArg Subtype.val hRback)
  have hpBcar : (e₁.symm pB).1.carrier = p.carrier := by
    change (e₁.symm (e₁ (show B.1.Below 1 from ⟨p, B.2.2⟩))).1.carrier = p.carrier
    have hpBback := e₁.symm_apply_apply
      (show B.1.Below 1 from ⟨p, B.2.2⟩)
    exact congrArg (fun T : LinFlat (ZMod 2) V 1 => T.carrier)
      (congrArg Subtype.val hpBback)
  rw [hRcar, hpBcar] at hptrans
  change 1 - restrictToMaximal B.1 B.2.1 f (eₖ LR) =
    Grassmann.DegreeOne.GrassmannGraph.pointIndicator pB (eₖ LR) at hcompEval
  have hpointzero : Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R = 0 := by
    simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hpR]
  have hpBzero : Grassmann.DegreeOne.GrassmannGraph.pointIndicator pB (eₖ LR) = 0 := by
    have hif : (if pB.carrier ≤ (eₖ LR).carrier then (1 : ℝ) else 0) = 0 := by
      rw [← hptrans]
      have hpLR : ¬p.carrier ≤ LR.1.carrier := by simpa [LR] using hpR
      simp [hpLR]
    simpa [Grassmann.DegreeOne.GrassmannGraph.pointIndicator] using hif
  have hfgone : restrictToMaximal B.1 B.2.1 f (eₖ LR) = 1 := by
    rw [hpBzero] at hcompEval
    linarith
  have hnewone := congrFun hBpoint (eₖ LR)
  let SR : IsotropicSpace Q k :=
    ⟨R, isIsotropicSubmodule_mono B.2.1 hRB⟩
  have hRrestrict : maximalFlatRestriction B.1 B.2.1 (eₖ LR) = SR := by
    apply Subtype.ext
    apply LinFlat.ext
    change (eₖ.symm (eₖ LR)).1.carrier = R.carrier
    simpa [LR] using hRcar
  have hpointzero' : Grassmann.DegreeOne.GrassmannGraph.pointIndicator p (toLinFlat SR) = 0 := by
    change Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R = 0
    exact hpointzero
  change f (maximalFlatRestriction B.1 B.2.1 (eₖ LR)) +
      Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
        (toLinFlat (Q := Q) (k := k)
          (maximalFlatRestriction B.1 B.2.1 (eₖ LR))) =
      Grassmann.DegreeOne.GrassmannGraph.pointIndicator pB (eₖ LR) at hnewone
  rw [hRrestrict] at hnewone
  rw [hpointzero'] at hnewone
  rw [hpBzero] at hnewone
  have hfgone' : f SR = 1 := by
    rw [← hRrestrict]
    exact hfgone
  rw [hfgone'] at hnewone
  norm_num at hnewone

/-- The same as `polar_or_point_same_point_not_point` when `1 - f` restricts to `p⁺ ∨ π⁺`; the
proof uses a common flat outside the transported point and hyperplane. -/
theorem polar_or_point_same_point_not_point_mixed [Fintype V] {n k : ℕ}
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
    (hAmixed : ∃ π : LinFlat (ZMod 2) A.1.carrier (n - 1),
      ¬((LinFlat.belowEquivSubspace A.1 (t := 1))
          (show A.1.Below 1 from ⟨p, A.2.2⟩)).carrier ≤ π.carrier ∧
      restrictToMaximal A.1 A.2.1 (fun S => 1 - f S) =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator
          ((LinFlat.belowEquivSubspace A.1 (t := 1))
            (show A.1.Below 1 from ⟨p, A.2.2⟩)) π) :
    ¬ (∃ B : MaximalIsotropicThroughPoint Q p n,
      restrictToMaximal B.1 B.2.1
          (fun S => f S + Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
            (toLinFlat (Q := Q) (k := k) S)) =
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator
          ((LinFlat.belowEquivSubspace B.1 (t := 1))
            (show B.1.Below 1 from ⟨p, B.2.2⟩))) := by
  classical
  intro hnew
  rcases hnew with ⟨B, hBpoint⟩
  have hfc := isBooleanDegreeOne_compl hf
  obtain ⟨πA, hpAπ, hAcomp⟩ := hAmixed
  have hBcomp := polar_pt_trans_mixed (hClassify := hClassify) hV Q hQ p hk hkn A B
    (fun S => 1 - f S) hfc ⟨πA, hpAπ, hAcomp⟩
  obtain ⟨πB, hpBπ, hBcomp⟩ := hBcomp
  let e₁ := LinFlat.belowEquivSubspace B.1 (t := 1)
  let eₖ := LinFlat.belowEquivSubspace B.1 (t := k)
  let eπ := LinFlat.belowEquivSubspace B.1 (t := n - 1)
  let pB := e₁ (show B.1.Below 1 from ⟨p, B.2.2⟩)
  let ρ : LinFlat (ZMod 2) V (n - 1) := (eπ.symm πB).1
  have hρB : ρ.carrier ≤ B.1.carrier := eπ.symm πB |>.2
  have hBnotp : ¬B.1.carrier ≤ p.carrier := by
    intro hBp
    have hdim := Submodule.finrank_mono hBp
    rw [B.1.finrank_eq, p.finrank_eq] at hdim
    omega
  have hBnotρ : ¬B.1.carrier ≤ ρ.carrier := by
    intro hBρ
    have hdim := Submodule.finrank_mono hBρ
    rw [B.1.finrank_eq, ρ.finrank_eq] at hdim
    omega
  obtain ⟨z, hzB, hzp, hzρ⟩ :=
    exists_vector_below_outside_two B.1 p.carrier ρ.carrier hBnotp hBnotρ
  have hz0 : z ≠ 0 := by
    intro hz
    apply hzp
    rw [hz]
    exact p.carrier.zero_mem
  let r : LinFlat (ZMod 2) V 1 := {
    carrier := Submodule.span (ZMod 2) ({z} : Set V)
    finrank_eq := by rw [finrank_span_singleton hz0]
  }
  have hrB : r.carrier ≤ B.1.carrier :=
    (Submodule.span_singleton_le_iff_mem z B.1.carrier).2 hzB
  have hpnebot : p.carrier ≠ (⊥ : Submodule (ZMod 2) V) := by
    intro hpbot
    have hdim := p.finrank_eq
    rw [hpbot, finrank_bot] at hdim
    omega
  obtain ⟨v, hvp, hv0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (p := p.carrier) hpnebot
  have hvr : v ∉ r.carrier := by
    intro hvr
    have hpSpan : p.carrier = Submodule.span (ZMod 2) ({v} : Set V) := by
      symm
      apply Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem v p.carrier).2 hvp)
      rw [finrank_span_singleton hv0, p.finrank_eq]
    have hpr : p.carrier ≤ r.carrier := by
      rw [hpSpan]
      exact (Submodule.span_singleton_le_iff_mem v r.carrier).2 hvr
    have hpr_eq : p.carrier = r.carrier := by
      apply Submodule.eq_of_le_of_finrank_eq hpr
      rw [p.finrank_eq, r.finrank_eq]
    apply hzp
    rw [hpr_eq]
    exact Submodule.subset_span (Set.mem_singleton z)
  obtain ⟨R, hZR, hRBtop, hvR⟩ := Grassmann.DegreeOne.GrassmannGraph.exists_flat_between_avoiding_vector
    (K := ZMod 2) (V := V) (r := 1) (k := k) (s := n)
    B.1 r hrB v (B.2.2 hvp) hvr (by omega) (by omega)
  have hRB : R.carrier ≤ B.1.carrier := hRBtop
  have hpR : ¬p.carrier ≤ R.carrier := by
    intro hpR'
    exact hvR (hpR' hvp)
  have hRρ : ¬R.carrier ≤ ρ.carrier := by
    intro hRρ'
    exact hzρ (hRρ' (hZR (Submodule.subset_span (Set.mem_singleton z))))
  let LR : B.1.Below k := ⟨R, hRB⟩
  have hcompEval := congrFun hBcomp (eₖ LR)
  have hptrans := belowPointIndicator (A := B.1) (eₖ LR) pB
  simp only [Grassmann.DegreeOne.GrassmannGraph.pointIndicator] at hptrans
  have hRback := eₖ.symm_apply_apply LR
  have hRcar := congrArg (fun T : LinFlat (ZMod 2) V k => T.carrier)
    (congrArg Subtype.val hRback)
  have hpBcar : (e₁.symm pB).1.carrier = p.carrier := by
    change (e₁.symm (e₁ (show B.1.Below 1 from ⟨p, B.2.2⟩))).1.carrier = p.carrier
    have hpBback := e₁.symm_apply_apply
      (show B.1.Below 1 from ⟨p, B.2.2⟩)
    exact congrArg (fun T : LinFlat (ZMod 2) V 1 => T.carrier)
      (congrArg Subtype.val hpBback)
  rw [hRcar, hpBcar] at hptrans
  have hτtrans := belowHyperplaneIndicator πB R hRB
  simp only [Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator] at hτtrans
  change (if (eₖ LR).carrier ≤ πB.carrier then (1 : ℝ) else 0) =
    (if R.carrier ≤ ρ.carrier then 1 else 0) at hτtrans
  change 1 - restrictToMaximal B.1 B.2.1 f (eₖ LR) =
    Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator pB πB (eₖ LR) at hcompEval
  have hpointzero : Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R = 0 := by
    simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hpR]
  have hpBzero : Grassmann.DegreeOne.GrassmannGraph.pointIndicator pB (eₖ LR) = 0 := by
    have hif : (if pB.carrier ≤ (eₖ LR).carrier then (1 : ℝ) else 0) = 0 := by
      rw [← hptrans]
      have hpLR : ¬p.carrier ≤ LR.1.carrier := by simpa [LR] using hpR
      simp [hpLR]
    simpa [Grassmann.DegreeOne.GrassmannGraph.pointIndicator] using hif
  have hτzero : Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator πB (eₖ LR) = 0 := by
    have hif : (if (eₖ LR).carrier ≤ πB.carrier then (1 : ℝ) else 0) = 0 := by
      calc
        (if (eₖ LR).carrier ≤ πB.carrier then (1 : ℝ) else 0) =
            (if R.carrier ≤ ρ.carrier then 1 else 0) := hτtrans
        _ = 0 := by simp [hRρ]
    simpa [Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator] using hif
  have hmixzero : Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator pB πB (eₖ LR) = 0 := by
    have hpBnot : ¬pB.carrier ≤ (eₖ LR).carrier := by
      simpa [Grassmann.DegreeOne.GrassmannGraph.pointIndicator] using hpBzero
    have hτnot : ¬(eₖ LR).carrier ≤ πB.carrier := by
      simpa [Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator] using hτzero
    simp [Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, hpBnot, hτnot]
  have hfgone : restrictToMaximal B.1 B.2.1 f (eₖ LR) = 1 := by
    rw [hmixzero] at hcompEval
    linarith
  have hnewone := congrFun hBpoint (eₖ LR)
  let SR : IsotropicSpace Q k :=
    ⟨R, isIsotropicSubmodule_mono B.2.1 hRB⟩
  have hRrestrict : maximalFlatRestriction B.1 B.2.1 (eₖ LR) = SR := by
    apply Subtype.ext
    apply LinFlat.ext
    change (eₖ.symm (eₖ LR)).1.carrier = R.carrier
    simpa [LR] using hRcar
  have hpointzero' : Grassmann.DegreeOne.GrassmannGraph.pointIndicator p (toLinFlat SR) = 0 := by
    change Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R = 0
    exact hpointzero
  change f (maximalFlatRestriction B.1 B.2.1 (eₖ LR)) +
      Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
        (toLinFlat (Q := Q) (k := k)
          (maximalFlatRestriction B.1 B.2.1 (eₖ LR))) =
      Grassmann.DegreeOne.GrassmannGraph.pointIndicator pB (eₖ LR) at hnewone
  rw [hRrestrict] at hnewone
  rw [hpointzero'] at hnewone
  rw [hpBzero] at hnewone
  have hfgone' : f SR = 1 := by
    rw [← hRrestrict]
    exact hfgone
  rw [hfgone'] at hnewone
  norm_num at hnewone

end

end Grassmann.DegreeOne.Polar
