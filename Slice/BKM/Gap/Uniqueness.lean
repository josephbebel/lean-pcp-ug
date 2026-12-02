import Slice.BKM.Gap.Triangle
import Grassmann.DegreeOne.MultisliceCoordinates

/-!
# Uniqueness of maximum independent sets in the balanced multislice

The triangle incidence kernel puts the centered indicator of a
maximum independent set in degree one. Balanced color counts then
force dependence on one coordinate, and the one-third measure fixes
one color.
-/

noncomputable section

namespace Slice.BKM.Gap

open scoped BigOperators

/-- At size `n ≥ 2`, every independent set of measure one third is a dictator class. -/
theorem eq_dictator_of_isIndependent_of_measure_eq_third_of_two
    (n : ℕ) (hn : 2 ≤ n) (A : Finset (MultiSlice n)) (hA : isIndependent n A)
    (hmeas : measure n A = 1 / 3) :
    ∃ (i : Fin (6 * n)) (a : Fin 3), A = dictator n i a := by
  classical
  have hker : ∀ C : Triangle n,
      triangleIncidence n (fun x => indicatorFn n A x - (1 / 3 : ℝ)) C = 0 := by
    intro C
    have hone := triangleCount_eq_one_of_isIndependent_of_measure_eq_third
      n (by omega) A hA hmeas C
    have hcount :
        (∑ x ∈ C.1, if x ∈ A then (1 : ℝ) else 0) =
          (triangleCount n A C : ℝ) := by
      simp [triangleCount, Finset.inter_comm]
    unfold triangleIncidence
    simp only [indicatorFn]
    rw [Finset.sum_sub_distrib, hcount]
    norm_num [C.2.1, hone]
  have hcenter_mem :
      (fun x => indicatorFn n A x - (1 / 3 : ℝ)) ∈ degreeOneSpace n := by
    have hmem : (fun x => indicatorFn n A x - (1 / 3 : ℝ)) ∈
        {h : MultiSlice n → ℝ | ∀ C : Triangle n, triangleIncidence n h C = 0} := by
      change ∀ C : Triangle n, triangleIncidence n
        (fun x => indicatorFn n A x - (1 / 3 : ℝ)) C = 0
      exact hker
    rw [kernel_triangleIncidence_eq_degreeOneSpace n hn] at hmem
    exact hmem
  let K : Fin 3 → ℕ := fun _ => 2 * n
  have hsum : ∑ c : Fin 3, K c = 6 * n := by
    simp [K]
    ring
  let ec : Fin (∑ c : Fin 3, K c) ≃ Fin (6 * n) := finCongr hsum
  let e : MultiSlice n ≃ Grassmann.DegreeOne.Multislice K := by
    refine {
      toFun := fun x => ⟨fun q => x.1 (ec q), ?_⟩
      invFun := fun u => ⟨fun i => u.1 (ec.symm i), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
    · intro a
      have hcard := Finset.card_bij
        (s := Finset.univ.filter (fun q : Fin (∑ c : Fin 3, K c) => x.1 (ec q) = a))
        (t := Finset.univ.filter (fun i : Fin (6 * n) => x.1 i = a))
        (fun q _ => ec q) ?_ ?_ ?_
      · simpa [K] using hcard.trans (x.2 a)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact hq
      · intro q hq r hr hqr
        exact ec.injective hqr
      · intro i hi
        refine ⟨ec.symm i, ?_, ec.apply_symm_apply i⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
    · intro a
      have hcard := Finset.card_bij
        (s := Finset.univ.filter (fun i : Fin (6 * n) => u.1 (ec.symm i) = a))
        (t := Finset.univ.filter (fun q : Fin (∑ c : Fin 3, K c) => u.1 q = a))
        (fun i _ => ec.symm i) ?_ ?_ ?_
      · simpa [K] using hcard.trans (by
          have := u.2 a
          exact this)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
      · intro i hi r hr hir
        exact ec.symm.injective hir
      · intro q hq
        refine ⟨ec q, ?_, ec.symm_apply_apply q⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact hq
    · intro x
      apply Subtype.ext
      funext i
      simp [ec]
    · intro u
      apply Subtype.ext
      funext q
      simp [ec]
  let f : Grassmann.DegreeOne.Multislice K → ℝ :=
    fun u => indicatorFn n A (e.symm u)
  have hcenter_bd :
      ∃ (c0 : ℝ) (coeff : (Fin (∑ c : Fin 3, K c) × Fin 3) → ℝ),
        ∀ u, indicatorFn n A (e.symm u) - (1 / 3 : ℝ) =
          c0 + ∑ p, coeff p * Grassmann.DegreeOne.MultisliceTheory.colorIndicator p u := by
    refine Submodule.span_induction
      (p := fun g _ => ∃ (c0 : ℝ)
        (coeff : (Fin (∑ c : Fin 3, K c) × Fin 3) → ℝ),
        ∀ u, g (e.symm u) =
          c0 + ∑ p, coeff p * Grassmann.DegreeOne.MultisliceTheory.colorIndicator p u)
      ?_ ?_ ?_ ?_ hcenter_mem
    · rintro g ⟨p, rfl⟩
      rcases p with ⟨i, a⟩
      let q : Fin (∑ c : Fin 3, K c) := ec.symm i
      refine ⟨-1 / 3, (fun p => if p = (q, a) then 1 else 0), ?_⟩
      intro u
      have hqi : (e.symm u).1 i = u.1 q := by
        change u.1 (ec.symm i) = u.1 q
        rfl
      simp only [coordIndicator, Grassmann.DegreeOne.MultisliceTheory.colorIndicator]
      rw [hqi]
      have hdelta :
          (∑ x : Fin (∑ c : Fin 3, K c) × Fin 3,
            (if x = (q, a) then (1 : ℝ) else 0) *
              if u.1 x.1 = x.2 then 1 else 0) =
            if u.1 q = a then (1 : ℝ) else 0 := by
        rw [Finset.sum_eq_single (q, a)]
        · simp
        · intro x hx hneq
          simp [hneq]
        · simp
      rw [hdelta]
      ring
    · refine ⟨0, fun _ => 0, ?_⟩
      intro u
      simp
    · intro g h hg hh hG hH
      rcases hG with ⟨c₀, coeff, hcoeff⟩
      rcases hH with ⟨d₀, coeff', hcoeff'⟩
      refine ⟨c₀ + d₀, fun p => coeff p + coeff' p, ?_⟩
      intro u
      change g (e.symm u) + h (e.symm u) = _
      rw [hcoeff u, hcoeff' u]
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib]
      ring
    · intro r g hg hG
      rcases hG with ⟨c₀, coeff, hcoeff⟩
      refine ⟨r * c₀, fun p => r * coeff p, ?_⟩
      intro u
      change r * g (e.symm u) = _
      rw [hcoeff u, mul_add, Finset.mul_sum]
      apply congrArg (fun z => r * c₀ + z)
      apply Finset.sum_congr rfl
      intro p hp
      dsimp
      ring
  have hbool : Grassmann.DegreeOne.IsBoolean f := by
    intro u
    by_cases hu : e.symm u ∈ A <;> simp [f, indicatorFn, hu]
  have hbd : Grassmann.DegreeOne.IsBooleanDegreeOne
      (Grassmann.DegreeOne.MultisliceTheory.colorIndicator (k := K)) f := by
    rcases hcenter_bd with ⟨c₀, coeff, hcoeff⟩
    refine ⟨hbool, 1 / 3 + c₀, coeff, ?_⟩
    intro u
    have hu := hcoeff u
    dsimp [f] at hu ⊢
    linarith
  obtain ⟨q, S, hcolor⟩ :=
    Grassmann.DegreeOne.MultisliceTheory.exists_eq_colorSetIndicator_of_isBooleanDegreeOne
      (m := 3) (k := K) (by omega) (by intro c; simp [K]; omega) f hbd
  let j : Fin (6 * n) := ec q
  have hsupport : ∀ x : MultiSlice n,
      indicatorFn n A x = if x.1 j ∈ S then (1 : ℝ) else 0 := by
    intro x
    have hx := hcolor (e x)
    change indicatorFn n A (e.symm (e x)) = (if x.1 j ∈ S then (1 : ℝ) else 0) at hx
    rwa [Equiv.symm_apply_apply] at hx
  have hAiff (x : MultiSlice n) : x ∈ A ↔ x.1 j ∈ S := by
    have hx := hsupport x
    by_cases hxa : x ∈ A <;> by_cases hxj : x.1 j ∈ S <;>
      simp [indicatorFn, hxa, hxj] at hx ⊢
  let B : Finset (MultiSlice n) :=
    Finset.univ.filter (fun x => x.1 j ∈ S)
  have hAB : A = B := by
    ext x
    simp [B, hAiff]
  let sigma : Finset (Σ a : Fin 3, MultiSlice n) :=
    S.sigma (fun a => dictator n j a)
  have hsigma : sigma.card = B.card := by
    apply Finset.card_bij (s := sigma) (t := B)
      (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      rcases p with ⟨a, x⟩
      have hp' := Finset.mem_sigma.mp hp
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [(Finset.mem_filter.mp hp'.2).2]
      exact hp'.1
    · intro p hp q hq hxy
      rcases p with ⟨a, x⟩
      rcases q with ⟨b, y⟩
      have hp' := Finset.mem_sigma.mp hp
      have hq' := Finset.mem_sigma.mp hq
      have hxy' : x = y := hxy
      subst y
      have hxa := (Finset.mem_filter.mp hp'.2).2
      have hxb := (Finset.mem_filter.mp hq'.2).2
      have hab : a = b := hxa.symm.trans hxb
      subst b
      rfl
    · intro x hx
      have hxS : x.1 j ∈ S := (Finset.mem_filter.mp hx).2
      refine ⟨⟨x.1 j, x⟩, ?_, rfl⟩
      apply Finset.mem_sigma.mpr
      refine ⟨hxS, ?_⟩
      simp [dictator]
  have hcardB : B.card = S.card * (dictator n j (0 : Fin 3)).card := by
    calc
      B.card = sigma.card := hsigma.symm
      _ = ∑ a ∈ S, (dictator n j a).card := by
        exact Finset.card_sigma S (fun a => dictator n j a)
      _ = ∑ a ∈ S, (dictator n j (0 : Fin 3)).card := by
        apply Finset.sum_congr rfl
        intro a ha
        exact card_dictator_eq n j a 0
      _ = S.card * (dictator n j (0 : Fin 3)).card := by simp
  have hcard_eq :
      (A.card : ℝ) = (dictator n j (0 : Fin 3)).card := by
    have hA' := hmeas
    have hD' := measure_dictator_eq_third n (by omega) j 0
    unfold measure at hA' hD'
    have hVpos : 0 < (Fintype.card (MultiSlice n) : ℝ) := by
      exact_mod_cast (Fintype.card_pos_iff.mpr
        ⟨balancedWord n (by omega)⟩)
    field_simp [ne_of_gt hVpos] at hA' hD'
    linarith
  have hDpos : 0 < ((dictator n j (0 : Fin 3)).card : ℝ) := by
    let w : MultiSlice n := balancedWord n (by omega)
    have hw : w ∈ dictator n j (w.1 j) := by
      simp [dictator]
    have hwpos : 0 < (dictator n j (w.1 j)).card :=
      Finset.card_pos.mpr ⟨w, hw⟩
    have hcardpos : 0 < (dictator n j (0 : Fin 3)).card := by
      rw [← card_dictator_eq n j (w.1 j) 0]
      exact hwpos
    exact_mod_cast hcardpos
  have hScard_real : (S.card : ℝ) = 1 := by
    have hcardB' : (B.card : ℝ) =
        (S.card : ℝ) * (dictator n j (0 : Fin 3)).card := by
      rw [hcardB]
      norm_num [Nat.cast_mul]
    have heq :
        (S.card : ℝ) * (dictator n j (0 : Fin 3)).card =
          (dictator n j (0 : Fin 3)).card := by
      calc
        (S.card : ℝ) * (dictator n j (0 : Fin 3)).card = (B.card : ℝ) := hcardB'.symm
        _ = (A.card : ℝ) := by rw [hAB]
        _ = (dictator n j (0 : Fin 3)).card := hcard_eq
    nlinarith
  have hScard : S.card = 1 := by exact_mod_cast hScard_real
  obtain ⟨a, hSa⟩ := Finset.card_eq_one.mp hScard
  refine ⟨j, a, ?_⟩
  calc
    A = B := hAB
    _ = dictator n j a := by
      ext x
      simp [B, hSa, dictator]

/-- Every independent set of measure one third is a dictator class.
The case `n = 1` uses the exact-cover certificate on the 90-vertex graph. -/
theorem eq_dictator_of_isIndependent_of_measure_eq_third (n : ℕ) (hn : 1 ≤ n)
    (A : Finset (MultiSlice n)) (hA : isIndependent n A) (hmeas : measure n A = 1 / 3) :
    ∃ (i : Fin (6 * n)) (a : Fin 3), A = dictator n i a := by
  by_cases hn1 : n = 1
  · subst n
    exact eq_dictator_of_isIndependent_of_measure_eq_third_one A hA hmeas
  · have hn2 : 2 ≤ n := by omega
    exact eq_dictator_of_isIndependent_of_measure_eq_third_of_two n hn2 A hA hmeas

end Slice.BKM.Gap
