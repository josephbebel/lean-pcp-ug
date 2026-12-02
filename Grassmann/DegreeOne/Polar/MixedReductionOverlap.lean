import Grassmann.DegreeOne.Polar.PointTransport

/-!
# Mixed-section comparisons under addition of a point indicator
-/

namespace Grassmann.DegreeOne.Polar

open Grassmann.Affine

noncomputable section

open scoped Classical BigOperators

universe u

variable {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]

theorem polar_or_point_not_mixed_point_source [Fintype V] {n k : ℕ}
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
      ∃ q : LinFlat (ZMod 2) B.1.carrier 1,
      ∃ τ : LinFlat (ZMod 2) B.1.carrier (n - 1),
        ¬q.carrier ≤ τ.carrier ∧
        restrictToMaximal B.1 B.2.1
            (fun S => f S + Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
              (toLinFlat (Q := Q) (k := k) S)) =
          Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ) := by
  classical
  intro htarget
  rcases htarget with ⟨B, q, τ, hqτ, hBeq⟩
  have hfc := isBooleanDegreeOne_compl hf
  have hBcomp := polar_pt_trans_point (hClassify := hClassify) hV Q hQ p hk hkn A B
    (fun S => 1 - f S) hfc hApoint
  let e₁ := LinFlat.belowEquivSubspace B.1 (t := 1)
  let eₖ := LinFlat.belowEquivSubspace B.1 (t := k)
  let eτ := LinFlat.belowEquivSubspace B.1 (t := n - 1)
  let pB := e₁ (show B.1.Below 1 from ⟨p, B.2.2⟩)
  let q' : LinFlat (ZMod 2) V 1 := (e₁.symm q).1
  let τ' : LinFlat (ZMod 2) V (n - 1) := (eτ.symm τ).1
  have hq'B : q'.carrier ≤ B.1.carrier := (e₁.symm q).2
  have hτ'B : τ'.carrier ≤ B.1.carrier := (eτ.symm τ).2
  have hpB : p.carrier ≤ B.1.carrier := B.2.2
  have hBτ : ¬B.1.carrier ≤ τ'.carrier := by
    intro hBτ
    have hdim := Submodule.finrank_mono hBτ
    rw [B.1.finrank_eq, τ'.finrank_eq] at hdim
    omega
  have hqτ' : ¬q'.carrier ≤ τ'.carrier := by
    intro hqτ'
    apply hqτ
    have hInd := belowPointIndicator (A := B.1) τ q
    simp only [Grassmann.DegreeOne.GrassmannGraph.pointIndicator] at hInd
    change (if q'.carrier ≤ τ'.carrier then (1 : ℝ) else 0) =
      (if q.carrier ≤ τ.carrier then 1 else 0) at hInd
    rw [ite_eq_left hqτ'] at hInd
    by_contra hnot
    simp [hnot] at hInd
  have htargettrans : ∀ (R : LinFlat (ZMod 2) V k) (hRB : R.carrier ≤ B.1.carrier),
      Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ
          (eₖ (show B.1.Below k from ⟨R, hRB⟩)) =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q' τ' R := by
    intro R hRB
    exact belowPointOrHyperplaneIndicator q τ R hRB
  have hptrans : ∀ (R : LinFlat (ZMod 2) V k) (hRB : R.carrier ≤ B.1.carrier),
      Grassmann.DegreeOne.GrassmannGraph.pointIndicator pB
          (eₖ (show B.1.Below k from ⟨R, hRB⟩)) =
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R := by
    intro R hRB
    let LR : B.1.Below k := ⟨R, hRB⟩
    have hInd := belowPointIndicator (A := B.1) (eₖ LR) pB
    simp only [Grassmann.DegreeOne.GrassmannGraph.pointIndicator] at hInd ⊢
    have hRback := eₖ.symm_apply_apply LR
    have hRcar := congrArg (fun T : LinFlat (ZMod 2) V k => T.carrier)
      (congrArg Subtype.val hRback)
    have hpBback := e₁.symm_apply_apply
      (show B.1.Below 1 from ⟨p, B.2.2⟩)
    have hpBcar := congrArg (fun T : LinFlat (ZMod 2) V 1 => T.carrier)
      (congrArg Subtype.val hpBback)
    rw [hRcar, hpBcar] at hInd
    exact hInd.symm
  by_cases hqp : q' = p
  · obtain ⟨R, hRB, hpR, hRτ, _hRτ⟩ :=
      exists_subflat_below_avoiding_point_and_two_hyperplanes B.1 p τ' τ'
        hpB hτ'B hτ'B (by simpa [hqp] using hqτ')
          (by
            have hk_le_n : k ≤ n := by
              by_contra h
              have hnk : n ≤ k := Nat.le_of_not_ge h
              have hzero : n - k = 0 := Nat.sub_eq_zero_of_le hnk
              omega
            have htwo : 2 + k ≤ n := (Nat.le_sub_iff_add_le hk_le_n).mp hkn
            omega)
          (by exact Nat.le_trans (by norm_num) hk)
          (by
            have hk_le_n : k ≤ n := by
              by_contra h
              have hnk : n ≤ k := Nat.le_of_not_ge h
              have hzero : n - k = 0 := Nat.sub_eq_zero_of_le hnk
              omega
            have htwo : 2 + k ≤ n := (Nat.le_sub_iff_add_le hk_le_n).mp hkn
            omega)
    let LR : B.1.Below k := ⟨R, hRB⟩
    have hcompEval := congrFun hBcomp (eₖ LR)
    have hnewEval := congrFun hBeq (eₖ LR)
    have hptzero : Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R = 0 := by
      simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hpR]
    have hmixzero : Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q' τ' R = 0 := by
      simp [Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, hqp, hpR, hRτ]
    let SR : IsotropicSpace Q k :=
      ⟨R, isIsotropicSubmodule_mono B.2.1 hRB⟩
    have hRrestrict : maximalFlatRestriction B.1 B.2.1 (eₖ LR) = SR := by
      apply Subtype.ext
      apply LinFlat.ext
      change (eₖ.symm (eₖ LR)).1.carrier = R.carrier
      have hRback := eₖ.symm_apply_apply LR
      have hRcar := congrArg (fun T : LinFlat (ZMod 2) V k => T.carrier)
        (congrArg Subtype.val hRback)
      simpa [LR] using hRcar
    change 1 - f (maximalFlatRestriction B.1 B.2.1 (eₖ LR)) =
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator pB (eₖ LR) at hcompEval
    change f (maximalFlatRestriction B.1 B.2.1 (eₖ LR)) +
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
          (toLinFlat (Q := Q) (k := k)
            (maximalFlatRestriction B.1 B.2.1 (eₖ LR))) =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ (eₖ LR) at hnewEval
    rw [hptrans R hRB] at hcompEval
    rw [htargettrans R hRB] at hnewEval
    rw [hptzero] at hcompEval
    rw [hRrestrict] at hnewEval
    have hpointambient : Grassmann.DegreeOne.GrassmannGraph.pointIndicator p (toLinFlat SR) = 0 := by
      change Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R = 0
      exact hptzero
    rw [hpointambient, hmixzero] at hnewEval
    have hsource : f SR = 1 := by
      rw [← hRrestrict]
      linarith
    linarith
  · let U : LinFlat (ZMod 2) V 2 := {
      carrier := p.carrier ⊔ q'.carrier
      finrank_eq := by
        have hinter : p.carrier ⊓ q'.carrier = (⊥ : Submodule (ZMod 2) V) :=
          Grassmann.DegreeOne.GrassmannGraph.pointCarrier_inf_eq_bot_of_ne (Ne.symm hqp)
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq p.carrier q'.carrier
        rw [hinter, finrank_bot, p.finrank_eq, q'.finrank_eq] at hsum
        omega
    }
    have hUπ : ¬B.1.carrier ≤ U.carrier := by
      intro hBU
      have hdim := Submodule.finrank_mono hBU
      rw [B.1.finrank_eq, U.finrank_eq] at hdim
      omega
    obtain ⟨z, hzB, hzU, hzτ⟩ :=
      exists_vector_below_outside_two B.1 U.carrier τ'.carrier hUπ hBτ
    have hz0 : z ≠ 0 := by
      intro hz
      apply hzU
      rw [hz]
      exact U.carrier.zero_mem
    let r : LinFlat (ZMod 2) V 1 := {
      carrier := Submodule.span (ZMod 2) ({z} : Set V)
      finrank_eq := by rw [finrank_span_singleton hz0]
    }
    have hrB : r.carrier ≤ B.1.carrier :=
      (Submodule.span_singleton_le_iff_mem z B.1.carrier).2 hzB
    have hrp : r ≠ p := by
      intro hrp
      apply hzU
      have hzR : z ∈ r.carrier := Submodule.subset_span (Set.mem_singleton z)
      rw [hrp] at hzR
      exact (show p.carrier ≤ U.carrier from le_sup_left) hzR
    let U₀ : LinFlat (ZMod 2) V 2 := {
      carrier := p.carrier ⊔ r.carrier
      finrank_eq := by
        have hinter : p.carrier ⊓ r.carrier = (⊥ : Submodule (ZMod 2) V) :=
          Grassmann.DegreeOne.GrassmannGraph.pointCarrier_inf_eq_bot_of_ne (Ne.symm hrp)
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq p.carrier r.carrier
        rw [hinter, finrank_bot, p.finrank_eq, r.finrank_eq] at hsum
        omega
    }
    have hU₀B : U₀.carrier ≤ B.1.carrier := sup_le hpB hrB
    have hqU₀ : ¬q'.carrier ≤ U₀.carrier := by
      intro hqU₀
      have hUle : U.carrier ≤ U₀.carrier := sup_le le_sup_left hqU₀
      have hEq : U.carrier = U₀.carrier := by
        apply Submodule.eq_of_le_of_finrank_eq hUle
        rw [U.finrank_eq, U₀.finrank_eq]
      have hzU₀ : z ∈ U₀.carrier :=
        (show r.carrier ≤ U₀.carrier from le_sup_right)
          (Submodule.subset_span (Set.mem_singleton z))
      exact hzU (hEq.symm ▸ hzU₀)
    have hqnebot : q'.carrier ≠ (⊥ : Submodule (ZMod 2) V) := by
      intro hqbot
      have hdim := q'.finrank_eq
      rw [hqbot, finrank_bot] at hdim
      omega
    obtain ⟨v, hvq, hv0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (p := q'.carrier) hqnebot
    have hqspan : q'.carrier = Submodule.span (ZMod 2) ({v} : Set V) := by
      have hEq : Submodule.span (ZMod 2) ({v} : Set V) = q'.carrier := by
        apply Submodule.eq_of_le_of_finrank_eq
          ((Submodule.span_singleton_le_iff_mem v q'.carrier).2 hvq)
        rw [finrank_span_singleton hv0, q'.finrank_eq]
      exact hEq.symm
    have hvU₀ : v ∉ U₀.carrier := by
      intro hvU₀
      apply hqU₀
      rw [hqspan]
      exact (Submodule.span_singleton_le_iff_mem v U₀.carrier).2 hvU₀
    obtain ⟨R, hU₀R, hRB, hvR⟩ :=
      Grassmann.DegreeOne.GrassmannGraph.exists_flat_between_avoiding_vector (r := 2) (k := k) (s := n)
        B.1 U₀ hU₀B v (hq'B hvq) hvU₀ hk (by omega)
    have hpR : p.carrier ≤ R.carrier := le_trans le_sup_left hU₀R
    have hqR : ¬q'.carrier ≤ R.carrier := by
      intro hqR
      exact hvR (hqR hvq)
    have hRτ : ¬R.carrier ≤ τ'.carrier := by
      intro hRτ
      apply hzτ
      have hzR : z ∈ R.carrier :=
        hU₀R ((show r.carrier ≤ U₀.carrier from le_sup_right)
          (Submodule.subset_span (Set.mem_singleton z)))
      exact hRτ hzR
    let LR : B.1.Below k := ⟨R, hRB⟩
    have hcompEval := congrFun hBcomp (eₖ LR)
    have hnewEval := congrFun hBeq (eₖ LR)
    have hptone : Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R = 1 := by
      simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hpR]
    have hqzero : Grassmann.DegreeOne.GrassmannGraph.pointIndicator q' R = 0 := by
      simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hqR]
    have hτzero : Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ' R = 0 := by
      simp [Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator, hRτ]
    have hmixzero : Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q' τ' R = 0 := by
      simp [Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, hqR, hRτ]
    let SR : IsotropicSpace Q k :=
      ⟨R, isIsotropicSubmodule_mono B.2.1 hRB⟩
    have hRrestrict : maximalFlatRestriction B.1 B.2.1 (eₖ LR) = SR := by
      apply Subtype.ext
      apply LinFlat.ext
      change (eₖ.symm (eₖ LR)).1.carrier = R.carrier
      have hRback := eₖ.symm_apply_apply LR
      have hRcar := congrArg (fun T : LinFlat (ZMod 2) V k => T.carrier)
        (congrArg Subtype.val hRback)
      simpa [LR] using hRcar
    change 1 - f (maximalFlatRestriction B.1 B.2.1 (eₖ LR)) =
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator pB (eₖ LR) at hcompEval
    change f (maximalFlatRestriction B.1 B.2.1 (eₖ LR)) +
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
          (toLinFlat (Q := Q) (k := k)
            (maximalFlatRestriction B.1 B.2.1 (eₖ LR))) =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ (eₖ LR) at hnewEval
    rw [hptrans R hRB] at hcompEval
    rw [htargettrans R hRB] at hnewEval
    rw [hptone] at hcompEval
    rw [hRrestrict] at hnewEval
    have hpointambient : Grassmann.DegreeOne.GrassmannGraph.pointIndicator p (toLinFlat SR) = 1 := by
      change Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R = 1
      exact hptone
    rw [hpointambient, hmixzero] at hnewEval
    have hsource : f SR = 0 := by
      rw [← hRrestrict]
      linarith
    linarith

theorem polar_or_point_not_mixed_mixed_source [Fintype V] {n k : ℕ}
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
      ∃ q : LinFlat (ZMod 2) B.1.carrier 1,
      ∃ τ : LinFlat (ZMod 2) B.1.carrier (n - 1),
        ¬q.carrier ≤ τ.carrier ∧
        restrictToMaximal B.1 B.2.1
            (fun S => f S + Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
              (toLinFlat (Q := Q) (k := k) S)) =
          Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ) := by
  classical
  intro htarget
  rcases htarget with ⟨B, q, τ, hqτ, hBeq⟩
  obtain ⟨πA, hpAπ, hAcomp⟩ := hAmixed
  have hfc := isBooleanDegreeOne_compl hf
  have hBcomp := polar_pt_trans_mixed (hClassify := hClassify) hV Q hQ p hk hkn A B
    (fun S => 1 - f S) hfc ⟨πA, hpAπ, hAcomp⟩
  obtain ⟨πB, hpBπ, hBcomp⟩ := hBcomp
  let e₁ := LinFlat.belowEquivSubspace B.1 (t := 1)
  let eₖ := LinFlat.belowEquivSubspace B.1 (t := k)
  let eτ := LinFlat.belowEquivSubspace B.1 (t := n - 1)
  let pB := e₁ (show B.1.Below 1 from ⟨p, B.2.2⟩)
  let q' : LinFlat (ZMod 2) V 1 := (e₁.symm q).1
  let τ' : LinFlat (ZMod 2) V (n - 1) := (eτ.symm τ).1
  let π' : LinFlat (ZMod 2) V (n - 1) :=
    (eτ.symm πB).1
  have hq'B : q'.carrier ≤ B.1.carrier := (e₁.symm q).2
  have hτ'B : τ'.carrier ≤ B.1.carrier := (eτ.symm τ).2
  have hπ'B : π'.carrier ≤ B.1.carrier := (eτ.symm πB).2
  have hpB : p.carrier ≤ B.1.carrier := B.2.2
  have hBτ : ¬B.1.carrier ≤ τ'.carrier := by
    intro hBτ
    have hdim := Submodule.finrank_mono hBτ
    rw [B.1.finrank_eq, τ'.finrank_eq] at hdim
    omega
  have hqτ' : ¬q'.carrier ≤ τ'.carrier := by
    intro hqτ'
    apply hqτ
    have hInd := belowPointIndicator (A := B.1) τ q
    simp only [Grassmann.DegreeOne.GrassmannGraph.pointIndicator] at hInd
    change (if q'.carrier ≤ τ'.carrier then (1 : ℝ) else 0) =
      (if q.carrier ≤ τ.carrier then 1 else 0) at hInd
    rw [ite_eq_left hqτ'] at hInd
    by_contra hnot
    simp [hnot] at hInd
  have hpπ' : ¬p.carrier ≤ π'.carrier := by
    intro hpπ'
    apply hpBπ
    have hInd := belowPointIndicator (A := B.1) πB pB
    simp only [Grassmann.DegreeOne.GrassmannGraph.pointIndicator] at hInd
    have hpBback := e₁.symm_apply_apply
      (show B.1.Below 1 from ⟨p, B.2.2⟩)
    have hpBcar := congrArg (fun T : LinFlat (ZMod 2) V 1 => T.carrier)
      (congrArg Subtype.val hpBback)
    have hπcar : (eτ.symm πB).1.carrier = π'.carrier := rfl
    rw [hpBcar, hπcar] at hInd
    rw [ite_eq_left hpπ'] at hInd
    by_contra hnot
    rw [ite_eq_right hnot] at hInd
    norm_num at hInd
  have htargettrans : ∀ (R : LinFlat (ZMod 2) V k) (hRB : R.carrier ≤ B.1.carrier),
      Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ
          (eₖ (show B.1.Below k from ⟨R, hRB⟩)) =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q' τ' R := by
    intro R hRB
    exact belowPointOrHyperplaneIndicator q τ R hRB
  have hsourceTrans : ∀ (R : LinFlat (ZMod 2) V k) (hRB : R.carrier ≤ B.1.carrier),
      Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator pB πB
          (eₖ (show B.1.Below k from ⟨R, hRB⟩)) =
      Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π' R := by
    intro R hRB
    have hInd := belowPointOrHyperplaneIndicator pB πB R hRB
    have hpBback := e₁.symm_apply_apply
      (show B.1.Below 1 from ⟨p, B.2.2⟩)
    have hpBcar := congrArg (fun T : LinFlat (ZMod 2) V 1 => T.carrier)
      (congrArg Subtype.val hpBback)
    have hpbackflat : (e₁.symm pB).1 = p := by
      apply LinFlat.ext
      exact hpBcar
    have hπbackflat : (eτ.symm πB).1 = π' := by
      rfl
    rw [hpbackflat, hπbackflat] at hInd
    exact hInd
  have hptrans : ∀ (R : LinFlat (ZMod 2) V k) (hRB : R.carrier ≤ B.1.carrier),
      Grassmann.DegreeOne.GrassmannGraph.pointIndicator pB
          (eₖ (show B.1.Below k from ⟨R, hRB⟩)) =
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R := by
    intro R hRB
    let LR : B.1.Below k := ⟨R, hRB⟩
    have hInd := belowPointIndicator (A := B.1) (eₖ LR) pB
    simp only [Grassmann.DegreeOne.GrassmannGraph.pointIndicator] at hInd ⊢
    have hRback := eₖ.symm_apply_apply LR
    have hRcar := congrArg (fun T : LinFlat (ZMod 2) V k => T.carrier)
      (congrArg Subtype.val hRback)
    have hpBback := e₁.symm_apply_apply
      (show B.1.Below 1 from ⟨p, B.2.2⟩)
    have hpBcar := congrArg (fun T : LinFlat (ZMod 2) V 1 => T.carrier)
      (congrArg Subtype.val hpBback)
    rw [hRcar, hpBcar] at hInd
    exact hInd.symm
  by_cases hqp : q' = p
  · obtain ⟨R, hRB, hpR, hRπ, hRτ⟩ :=
      exists_subflat_below_avoiding_point_and_two_hyperplanes B.1 p π' τ'
        hpB hπ'B hτ'B hpπ'
          (by
            have hk_le_n : k ≤ n := by
              by_contra h
              have hnk : n ≤ k := Nat.le_of_not_ge h
              have hzero : n - k = 0 := Nat.sub_eq_zero_of_le hnk
              omega
            have htwo : 2 + k ≤ n := (Nat.le_sub_iff_add_le hk_le_n).mp hkn
            omega)
          (by exact Nat.le_trans (by norm_num) hk)
          (by
            have hk_le_n : k ≤ n := by
              by_contra h
              have hnk : n ≤ k := Nat.le_of_not_ge h
              have hzero : n - k = 0 := Nat.sub_eq_zero_of_le hnk
              omega
            have htwo : 2 + k ≤ n := (Nat.le_sub_iff_add_le hk_le_n).mp hkn
            omega)
    let LR : B.1.Below k := ⟨R, hRB⟩
    have hcompEval := congrFun hBcomp (eₖ LR)
    have hnewEval := congrFun hBeq (eₖ LR)
    have hsourcezero : Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π' R = 0 := by
      simp [Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, hpR, hRπ]
    have hptzero : Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R = 0 := by
      simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hpR]
    have hmixzero : Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q' τ' R = 0 := by
      simp [Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, hqp, hpR, hRτ]
    let SR : IsotropicSpace Q k :=
      ⟨R, isIsotropicSubmodule_mono B.2.1 hRB⟩
    have hRrestrict : maximalFlatRestriction B.1 B.2.1 (eₖ LR) = SR := by
      apply Subtype.ext
      apply LinFlat.ext
      change (eₖ.symm (eₖ LR)).1.carrier = R.carrier
      have hRback := eₖ.symm_apply_apply LR
      have hRcar := congrArg (fun T : LinFlat (ZMod 2) V k => T.carrier)
        (congrArg Subtype.val hRback)
      simpa [LR] using hRcar
    change 1 - f (maximalFlatRestriction B.1 B.2.1 (eₖ LR)) =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator pB πB (eₖ LR) at hcompEval
    change f (maximalFlatRestriction B.1 B.2.1 (eₖ LR)) +
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
          (toLinFlat (Q := Q) (k := k)
            (maximalFlatRestriction B.1 B.2.1 (eₖ LR))) =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ (eₖ LR) at hnewEval
    rw [hsourceTrans R hRB] at hcompEval
    rw [htargettrans R hRB] at hnewEval
    rw [hsourcezero] at hcompEval
    rw [hRrestrict] at hnewEval
    have hpointambient : Grassmann.DegreeOne.GrassmannGraph.pointIndicator p (toLinFlat SR) = 0 := by
      change Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R = 0
      exact hptzero
    rw [hpointambient, hmixzero] at hnewEval
    have hsource : f SR = 1 := by
      rw [← hRrestrict]
      linarith
    linarith
  · let U : LinFlat (ZMod 2) V 2 := {
      carrier := p.carrier ⊔ q'.carrier
      finrank_eq := by
        have hinter : p.carrier ⊓ q'.carrier = (⊥ : Submodule (ZMod 2) V) :=
          Grassmann.DegreeOne.GrassmannGraph.pointCarrier_inf_eq_bot_of_ne (Ne.symm hqp)
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq p.carrier q'.carrier
        rw [hinter, finrank_bot, p.finrank_eq, q'.finrank_eq] at hsum
        omega
    }
    have hUπ : ¬B.1.carrier ≤ U.carrier := by
      intro hBU
      have hdim := Submodule.finrank_mono hBU
      rw [B.1.finrank_eq, U.finrank_eq] at hdim
      omega
    obtain ⟨z, hzB, hzU, hzτ⟩ :=
      exists_vector_below_outside_two B.1 U.carrier τ'.carrier hUπ hBτ
    have hz0 : z ≠ 0 := by
      intro hz
      apply hzU
      rw [hz]
      exact U.carrier.zero_mem
    let r : LinFlat (ZMod 2) V 1 := {
      carrier := Submodule.span (ZMod 2) ({z} : Set V)
      finrank_eq := by rw [finrank_span_singleton hz0]
    }
    have hrB : r.carrier ≤ B.1.carrier :=
      (Submodule.span_singleton_le_iff_mem z B.1.carrier).2 hzB
    have hrp : r ≠ p := by
      intro hrp
      apply hzU
      have hzR : z ∈ r.carrier := Submodule.subset_span (Set.mem_singleton z)
      rw [hrp] at hzR
      exact (show p.carrier ≤ U.carrier from le_sup_left) hzR
    let U₀ : LinFlat (ZMod 2) V 2 := {
      carrier := p.carrier ⊔ r.carrier
      finrank_eq := by
        have hinter : p.carrier ⊓ r.carrier = (⊥ : Submodule (ZMod 2) V) :=
          Grassmann.DegreeOne.GrassmannGraph.pointCarrier_inf_eq_bot_of_ne (Ne.symm hrp)
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq p.carrier r.carrier
        rw [hinter, finrank_bot, p.finrank_eq, r.finrank_eq] at hsum
        omega
    }
    have hU₀B : U₀.carrier ≤ B.1.carrier := sup_le hpB hrB
    have hqU₀ : ¬q'.carrier ≤ U₀.carrier := by
      intro hqU₀
      have hUle : U.carrier ≤ U₀.carrier := sup_le le_sup_left hqU₀
      have hEq : U.carrier = U₀.carrier := by
        apply Submodule.eq_of_le_of_finrank_eq hUle
        rw [U.finrank_eq, U₀.finrank_eq]
      have hzU₀ : z ∈ U₀.carrier :=
        (show r.carrier ≤ U₀.carrier from le_sup_right)
          (Submodule.subset_span (Set.mem_singleton z))
      exact hzU (hEq.symm ▸ hzU₀)
    have hqnebot : q'.carrier ≠ (⊥ : Submodule (ZMod 2) V) := by
      intro hqbot
      have hdim := q'.finrank_eq
      rw [hqbot, finrank_bot] at hdim
      omega
    obtain ⟨v, hvq, hv0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (p := q'.carrier) hqnebot
    have hqspan : q'.carrier = Submodule.span (ZMod 2) ({v} : Set V) := by
      have hEq : Submodule.span (ZMod 2) ({v} : Set V) = q'.carrier := by
        apply Submodule.eq_of_le_of_finrank_eq
          ((Submodule.span_singleton_le_iff_mem v q'.carrier).2 hvq)
        rw [finrank_span_singleton hv0, q'.finrank_eq]
      exact hEq.symm
    have hvU₀ : v ∉ U₀.carrier := by
      intro hvU₀
      apply hqU₀
      rw [hqspan]
      exact (Submodule.span_singleton_le_iff_mem v U₀.carrier).2 hvU₀
    obtain ⟨R, hU₀R, hRB, hvR⟩ :=
      Grassmann.DegreeOne.GrassmannGraph.exists_flat_between_avoiding_vector (r := 2) (k := k) (s := n)
        B.1 U₀ hU₀B v (hq'B hvq) hvU₀ hk (by omega)
    have hpR : p.carrier ≤ R.carrier := le_trans le_sup_left hU₀R
    have hqR : ¬q'.carrier ≤ R.carrier := by
      intro hqR
      exact hvR (hqR hvq)
    have hRτ : ¬R.carrier ≤ τ'.carrier := by
      intro hRτ
      apply hzτ
      have hzR : z ∈ R.carrier :=
        hU₀R ((show r.carrier ≤ U₀.carrier from le_sup_right)
          (Submodule.subset_span (Set.mem_singleton z)))
      exact hRτ hzR
    let LR : B.1.Below k := ⟨R, hRB⟩
    have hcompEval := congrFun hBcomp (eₖ LR)
    have hnewEval := congrFun hBeq (eₖ LR)
    have hsourceone : Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator p π' R = 1 := by
      simp [Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, hpR]
    have hptone : Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R = 1 := by
      simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hpR]
    have hqzero : Grassmann.DegreeOne.GrassmannGraph.pointIndicator q' R = 0 := by
      simp [Grassmann.DegreeOne.GrassmannGraph.pointIndicator, hqR]
    have hτzero : Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator τ' R = 0 := by
      simp [Grassmann.DegreeOne.GrassmannGraph.hyperplaneIndicator, hRτ]
    have hmixzero : Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q' τ' R = 0 := by
      simp [Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator, hqR, hRτ]
    let SR : IsotropicSpace Q k :=
      ⟨R, isIsotropicSubmodule_mono B.2.1 hRB⟩
    have hRrestrict : maximalFlatRestriction B.1 B.2.1 (eₖ LR) = SR := by
      apply Subtype.ext
      apply LinFlat.ext
      change (eₖ.symm (eₖ LR)).1.carrier = R.carrier
      have hRback := eₖ.symm_apply_apply LR
      have hRcar := congrArg (fun T : LinFlat (ZMod 2) V k => T.carrier)
        (congrArg Subtype.val hRback)
      simpa [LR] using hRcar
    change 1 - f (maximalFlatRestriction B.1 B.2.1 (eₖ LR)) =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator pB πB (eₖ LR) at hcompEval
    change f (maximalFlatRestriction B.1 B.2.1 (eₖ LR)) +
        Grassmann.DegreeOne.GrassmannGraph.pointIndicator p
          (toLinFlat (Q := Q) (k := k)
            (maximalFlatRestriction B.1 B.2.1 (eₖ LR))) =
        Grassmann.DegreeOne.GrassmannGraph.pointOrHyperplaneIndicator q τ (eₖ LR) at hnewEval
    rw [hsourceTrans R hRB] at hcompEval
    rw [htargettrans R hRB] at hnewEval
    rw [hsourceone] at hcompEval
    rw [hRrestrict] at hnewEval
    have hpointambient : Grassmann.DegreeOne.GrassmannGraph.pointIndicator p (toLinFlat SR) = 1 := by
      change Grassmann.DegreeOne.GrassmannGraph.pointIndicator p R = 1
      exact hptone
    rw [hpointambient, hmixzero] at hnewEval
    have hsource : f SR = 0 := by
      rw [← hRrestrict]
      linarith
    linarith

end

end Grassmann.DegreeOne.Polar
