import Invariance.FKMW.Applications.HarmonicProjection.TailBound

/-!
# The tail lower bound for juntas, uniform in the density

For `p ∈ [p₀, 1/2]` the constants `N, c` of `degree_gt_k_tail_lower_bound` can be chosen depending
only on `p₀` (`degree_gt_k_tail_lower_bound_uniform`). This is needed in the proof of Theorem 8.5
of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*, where the density of the
slice varies with `n` (`ERRATA.md` E132).

The only non-explicit `p`-dependence is the finite-family constant `w₀(p)` of
`cube_junta_highMass_lower_bound`.  It is made uniform in two steps:

* `highCoeff_transfer`: "all Fourier coefficients above level `k` vanish" does not depend on `p`
  (the function is then a multilinear polynomial of degree `≤ k`);
* the mass of each fixed Boolean function on the canonical cube is continuous in `p`, hence has a
  positive minimum on the compact `[p₀, 1/2]` once it is positive somewhere.
-/

open Finset

namespace Invariance.FKMW

section

namespace Applications
open Boolean

open scoped BigOperators

noncomputable section

section Transfer

variable {m : ℕ}

/-- The monomial expansion of a cube character. -/
lemma cubeCharacter_eq_sum_monomials (p : ℝ) (A : Finset (Fin m)) (x : Fin m → Bool) :
    Boolean.MultilinearPoly.cubeCharacter m p A x =
      ∑ T ∈ A.powerset, ((-p) ^ (A \ T).card / Real.sqrt (p * (1 - p)) ^ A.card) *
        ∏ i ∈ T, (if x i then (1 : ℝ) else 0) := by
  classical
  unfold Boolean.MultilinearPoly.cubeCharacter
  set c := Real.sqrt (p * (1 - p))
  have h1 : ∏ i ∈ A, ((if x i then (1 : ℝ) else 0) - p) / c =
      (∏ i ∈ A, ((if x i then (1 : ℝ) else 0) + (-p))) / c ^ A.card := by
    rw [Finset.prod_div_distrib, Finset.prod_const]
    simp [sub_eq_add_neg]
  rw [h1, Finset.prod_add, Finset.sum_div]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.prod_const]
  ring

/-- A cube function whose Fourier coefficients above level `k` vanish at `p` is a multilinear
polynomial of degree at most `k`. -/
lemma exists_poly_of_highCoeff_zero {k : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (G : (Fin m → Bool) → ℝ)
    (h : ∀ A : Finset (Fin m), k < A.card → Boolean.MultilinearPoly.cubeFourierCoeff m p G A = 0) :
    ∃ P : MultilinearPoly m, MultilinearPoly.hasDegreeAtMost P k ∧
      ∀ x : Fin m → Bool, G x = P.eval (fun i => if x i then 1 else 0) := by
  classical
  set c := Real.sqrt (p * (1 - p))
  let ĝ := Boolean.MultilinearPoly.cubeFourierCoeff m p G
  let w : Finset (Fin m) → Finset (Fin m) → ℝ := fun A T =>
    if A.card ≤ k ∧ T ⊆ A then ĝ A * ((-p) ^ (A \ T).card / c ^ A.card) else 0
  refine ⟨⟨fun T => ∑ A : Finset (Fin m), w A T⟩, ?_, ?_⟩
  · intro T hT
    show ∑ A : Finset (Fin m), w A T = 0
    refine Finset.sum_eq_zero fun A _ => ?_
    simp only [w]
    rw [if_neg]
    rintro ⟨hAk, hTA⟩
    have := Finset.card_le_card hTA
    omega
  · intro x
    have hinv := Invariance.FKMW.MultilinearPoly.cubeFourierInversion_powerset_of_dependsOnCoords hp0 hp1
      (Finset.univ : Finset (Fin m)) G (fun x y hxy => by
        have : x = y := funext fun i => hxy i (Finset.mem_univ i)
        rw [this]) x
    rw [Finset.powerset_univ] at hinv
    rw [hinv]
    unfold MultilinearPoly.eval
    simp only
    -- exchange the two sums
    have hsw : ∑ T : Finset (Fin m), (∑ A : Finset (Fin m), w A T) *
          ∏ i ∈ T, (if x i then (1 : ℝ) else 0) =
        ∑ A : Finset (Fin m), ∑ T : Finset (Fin m), w A T *
          ∏ i ∈ T, (if x i then (1 : ℝ) else 0) := by
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    rw [hsw]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hAk : A.card ≤ k
    · rw [cubeCharacter_eq_sum_monomials, Finset.mul_sum]
      have : ∑ T : Finset (Fin m), w A T * ∏ i ∈ T, (if x i then (1 : ℝ) else 0) =
          ∑ T ∈ A.powerset, w A T * ∏ i ∈ T, (if x i then (1 : ℝ) else 0) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun T _ hT => ?_
        simp only [w]
        rw [if_neg]
        · simp
        · rintro ⟨-, hTA⟩
          exact hT (Finset.mem_powerset.2 hTA)
      rw [this]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hTA : T ⊆ A := Finset.mem_powerset.1 hT
      simp only [w]
      rw [if_pos ⟨hAk, hTA⟩]
      ring
    · have hz : Boolean.MultilinearPoly.cubeFourierCoeff m p G A = 0 := h A (by omega)
      rw [hz, zero_mul]
      refine (Finset.sum_eq_zero fun T _ => ?_).symm
      simp only [w]
      rw [if_neg (fun hh => hAk hh.1)]
      simp

/-- If all `μ_p`-Fourier coefficients of `G` above level `k` vanish for one `p ∈ (0,1)`, they
vanish for every `p' ∈ (0,1)`. -/
lemma highCoeff_transfer {k : ℕ} {p p' : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < p')
    (hq1 : p' < 1) (G : (Fin m → Bool) → ℝ)
    (h : ∀ A : Finset (Fin m), k < A.card → Boolean.MultilinearPoly.cubeFourierCoeff m p G A = 0) :
    ∀ A : Finset (Fin m), k < A.card → Boolean.MultilinearPoly.cubeFourierCoeff m p' G A = 0 := by
  obtain ⟨P, hP, hG⟩ := exists_poly_of_highCoeff_zero hp0 hp1 G h
  have : G = fun x => P.eval (fun i => if x i then 1 else 0) := funext hG
  intro A hA
  rw [this]
  exact cubeFourierCoeff_eval_ind_eq_zero P k hP p' hq0 hq1 A hA

end Transfer

section Mass

/-- Positivity of the canonical mass is independent of `p`. -/
lemma juntaMass_pos_transfer {k m : ℕ} {p p' : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < p')
    (hq1 : p' < 1) {Hb : (Fin m → Bool) → Bool} (h : 0 < juntaMass p k m Hb) :
    0 < juntaMass p' k m Hb := by
  classical
  by_contra hcon
  push Not at hcon
  have hnn : ∀ B ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun B => k < B.card),
      0 ≤ (Boolean.MultilinearPoly.cubeFourierCoeff m p' (fun y => if Hb y then 1 else -1) B) ^ 2 :=
    fun _ _ => sq_nonneg _
  have hz : ∀ B ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun B => k < B.card),
      (Boolean.MultilinearPoly.cubeFourierCoeff m p' (fun y => if Hb y then 1 else -1) B) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hcon (Finset.sum_nonneg hnn))
  have hz' : ∀ B : Finset (Fin m), k < B.card →
      Boolean.MultilinearPoly.cubeFourierCoeff m p' (fun y => if Hb y then 1 else -1) B = 0 := by
    intro B hB
    have := hz B (Finset.mem_filter.2 ⟨Finset.mem_univ _, hB⟩)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have hz'' := highCoeff_transfer hq0 hq1 hp0 hp1 _ hz'
  have : juntaMass p k m Hb = 0 := by
    unfold juntaMass
    exact Finset.sum_eq_zero fun B hB => by
      rw [hz'' B (Finset.mem_filter.1 hB).2]; simp
  linarith

/-- Continuity of a Fourier coefficient in the density, away from `0` and `1`. -/
lemma continuousOn_cubeFourierCoeff {m : ℕ} {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    (f : (Fin m → Bool) → ℝ) (B : Finset (Fin m)) :
    ContinuousOn (fun p : ℝ => Boolean.MultilinearPoly.cubeFourierCoeff m p f B) (Set.Icc a b) := by
  classical
  have hden : ∀ p ∈ Set.Icc a b, Real.sqrt (p * (1 - p)) ≠ 0 := by
    intro p hp
    have h1 : 0 < p := lt_of_lt_of_le ha hp.1
    have h2 : 0 < 1 - p := by linarith [hp.2]
    exact (Real.sqrt_pos.2 (mul_pos h1 h2)).ne'
  unfold Boolean.MultilinearPoly.cubeFourierCoeff Boolean.MultilinearPoly.cubeInner
    Boolean.MultilinearPoly.cubeCharacter Boolean.MultilinearPoly.cubeWeight
  refine continuousOn_finsetSum _ fun x _ => ?_
  refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) ?_
  · refine continuousOn_finsetProd _ fun i _ => ?_
    have hnum : ContinuousOn (fun p : ℝ => (if x i then (1 : ℝ) else 0) - p)
        (Set.Icc a b) := continuousOn_const.sub continuousOn_id
    have hprod : ContinuousOn (fun p : ℝ => p * (1 - p)) (Set.Icc a b) :=
      continuousOn_id.mul (continuousOn_const.sub continuousOn_id)
    exact hnum.div (Real.continuous_sqrt.comp_continuousOn hprod) hden
  · refine continuousOn_finsetProd
      (f := fun i : Fin m => fun p : ℝ => if x i then p else 1 - p) Finset.univ ?_
    intro i _
    cases hxi : x i
    · simp only [hxi, Bool.false_eq_true, if_false]
      exact continuousOn_const.sub continuousOn_id
    · simp only [hxi, if_true]
      exact continuousOn_id

lemma continuousOn_juntaMass {m : ℕ} {a b : ℝ} (ha : 0 < a) (hb : b < 1) (k : ℕ)
    (Hb : (Fin m → Bool) → Bool) :
    ContinuousOn (fun p : ℝ => juntaMass p k m Hb) (Set.Icc a b) := by
  unfold juntaMass
  exact continuousOn_finsetSum _ fun B _ =>
    (continuousOn_cubeFourierCoeff ha hb _ B).pow 2

end Mass

section Uniform

/-- `cube_junta_highMass_lower_bound` with `w₀` uniform in `p ∈ [p₀, 1/2]`: a `±1` cube function
that depends only on the coordinates in `J`, `|J| ≤ M`, and has a nonzero `μ_p`-Fourier
coefficient above level `k`, has `μ_p`-mass at least `w₀` on the levels above `k`. -/
theorem cube_junta_highMass_lower_bound_uniform (p₀ : ℝ) (hp₀ : 0 < p₀) (hp₀h : p₀ ≤ 1 / 2)
    (k M : ℕ) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ p : ℝ, p₀ ≤ p → p ≤ 1 / 2 →
      ∀ (n : ℕ) (J : Finset (Fin n)), J.card ≤ M →
      ∀ G : (Fin n → Bool) → ℝ, (∀ x, G x = 1 ∨ G x = -1) →
      (∀ x y : Fin n → Bool, (∀ i ∈ J, x i = y i) → G x = G y) →
      (∃ A : Finset (Fin n), k < A.card ∧ Boolean.MultilinearPoly.cubeFourierCoeff n p G A ≠ 0) →
      w₀ ≤ ∑ A ∈ J.powerset.filter (fun A => k < A.card),
        (Boolean.MultilinearPoly.cubeFourierCoeff n p G A) ^ 2 := by
  classical
  have hp₀1 : p₀ < 1 := by linarith
  let Fam := Σ m : Fin (M + 1), (Fin m.1 → Bool) → Bool
  let mass : ℝ → Fam → ℝ := fun p q => juntaMass p k q.1.1 q.2
  let P : Finset Fam := (Finset.univ : Finset Fam).filter (fun q => 0 < mass p₀ q)
  -- a positive lower bound on `[p₀, 1/2]` for every member of `P`
  have hex_c : ∀ q : Fam, ∃ c : ℝ, 0 < c ∧
      (q ∈ P → ∀ p : ℝ, p₀ ≤ p → p ≤ 1 / 2 → c ≤ mass p q) := by
    intro q
    by_cases hq : q ∈ P
    · have hqpos : 0 < mass p₀ q := (Finset.mem_filter.1 hq).2
      have hcont : ContinuousOn (fun p : ℝ => mass p q) (Set.Icc p₀ (1 / 2)) :=
        continuousOn_juntaMass hp₀ (by norm_num) k q.2
      obtain ⟨p1, hp1, hmin⟩ := (isCompact_Icc : IsCompact (Set.Icc p₀ (1 / 2 : ℝ))).exists_isMinOn
        ⟨p₀, Set.left_mem_Icc.2 hp₀h⟩ hcont
      have hp1pos : 0 < p1 := lt_of_lt_of_le hp₀ hp1.1
      have hp1lt : p1 < 1 := by linarith [hp1.2]
      refine ⟨mass p1 q, juntaMass_pos_transfer hp₀ hp₀1 hp1pos hp1lt hqpos, ?_⟩
      intro _ p hp hp'
      exact isMinOn_iff.1 hmin p ⟨hp, hp'⟩
    · exact ⟨1, one_pos, fun h => absurd h hq⟩
  choose c hc0 hcq using hex_c
  refine ⟨if h : P.Nonempty then P.inf' h c else 1, ?_, ?_⟩
  · split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr (fun q _ => hc0 q)
    · exact one_pos
  · intro p hlo hhi n J hJ G hGb hGdep hex
    have hp_pos : 0 < p := lt_of_lt_of_le hp₀ hlo
    have hp_lt_one : p < 1 := by linarith
    set m := J.card with hm
    let e : Fin m ↪o Fin n := J.orderEmbOfFin rfl
    let e' : Fin m ↪ Fin n := e.toEmbedding
    have hrange : ∀ i ∈ J, ∃ j : Fin m, e' j = i := by
      intro i hi
      have : i ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact hi
      exact this
    have hmemJ : ∀ j : Fin m, e' j ∈ J := fun j => Finset.orderEmbOfFin_mem J rfl j
    let Hb : (Fin m → Bool) → Bool := fun y =>
      decide (G (Function.extend e' y (fun _ => false)) = 1)
    let Hf : (Fin m → Bool) → ℝ := fun y => if Hb y then 1 else -1
    have hGeq : ∀ x, G x = Hf (fun j => x (e' j)) := by
      intro x
      have h1 : G x = G (Function.extend e' (fun j => x (e' j)) (fun _ => false)) := by
        apply hGdep
        intro i hi
        obtain ⟨j, rfl⟩ := hrange i hi
        rw [e'.injective.extend_apply]
      rw [h1]
      simp only [Hf, Hb, decide_eq_true_eq]
      rcases hGb (Function.extend e' (fun j => x (e' j)) (fun _ => false)) with h | h
      · simp [h]
      · have : ¬ ((-1 : ℝ) = 1) := by norm_num
        simp [h, this]
    have hcoeff : ∀ B : Finset (Fin m), Boolean.MultilinearPoly.cubeFourierCoeff n p G (B.map e') =
        Boolean.MultilinearPoly.cubeFourierCoeff m p Hf B :=
      cubeFourierCoeff_map_embedding p hp_pos hp_lt_one e' Hf G hGeq
    let q : Fam := ⟨⟨m, Nat.lt_succ_of_le hJ⟩, Hb⟩
    have hmass_le : mass p q ≤ ∑ A ∈ J.powerset.filter (fun A => k < A.card),
        (Boolean.MultilinearPoly.cubeFourierCoeff n p G A) ^ 2 := by
      show juntaMass p k m Hb ≤ _
      unfold juntaMass
      have hinj : Function.Injective (fun B : Finset (Fin m) => B.map e') :=
        fun B B' h => Finset.map_injective e' h
      calc ∑ B ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun B => k < B.card),
            (Boolean.MultilinearPoly.cubeFourierCoeff m p (fun y => if Hb y then 1 else -1) B) ^ 2
          = ∑ B ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun B => k < B.card),
            (Boolean.MultilinearPoly.cubeFourierCoeff n p G (B.map e')) ^ 2 := by
            refine Finset.sum_congr rfl fun B _ => ?_
            rw [hcoeff B]
        _ = ∑ A ∈ ((Finset.univ : Finset (Finset (Fin m))).filter (fun B => k < B.card)).image
              (fun B => B.map e'), (Boolean.MultilinearPoly.cubeFourierCoeff n p G A) ^ 2 := by
            rw [Finset.sum_image (fun B _ B' _ h => hinj h)]
        _ ≤ _ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
            intro A hA
            obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
            simp only [Finset.mem_filter, Finset.mem_powerset, Finset.card_map]
            refine ⟨?_, hB⟩
            intro a ha
            obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ha
            exact hmemJ j
    -- positivity of the canonical mass
    obtain ⟨A, hAk, hA0⟩ := hex
    have hAJ : A ⊆ J := by
      by_contra hnot
      exact hA0 (Invariance.FKMW.MultilinearPoly.cubeFourierCoeff_eq_zero_of_dependsOnCoords J G hGdep A hnot
        hp_pos hp_lt_one)
    let B₀ : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter (fun j => e' j ∈ A)
    have hB₀ : B₀.map e' = A := by
      ext a
      simp only [Finset.mem_map, B₀, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro ha
        obtain ⟨j, rfl⟩ := hrange a (hAJ ha)
        exact ⟨j, ha, rfl⟩
    have hB₀card : k < B₀.card := by
      have : (B₀.map e').card = B₀.card := Finset.card_map _
      rw [hB₀] at this; omega
    have hpos : 0 < mass p q := by
      show 0 < juntaMass p k m Hb
      unfold juntaMass
      have hterm : 0 < (Boolean.MultilinearPoly.cubeFourierCoeff m p Hf B₀) ^ 2 := by
        have : Boolean.MultilinearPoly.cubeFourierCoeff m p Hf B₀ ≠ 0 := by
          rw [← hcoeff B₀, hB₀]; exact hA0
        positivity
      refine lt_of_lt_of_le hterm ?_
      exact Finset.single_le_sum (f := fun B => (Boolean.MultilinearPoly.cubeFourierCoeff m p
        (fun y => if Hb y then 1 else -1) B) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB₀card⟩)
    have hqP : q ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      juntaMass_pos_transfer hp_pos hp_lt_one hp₀ hp₀1 hpos⟩
    have hne : P.Nonempty := ⟨q, hqP⟩
    simp only [hne, ↓reduceDIte]
    exact le_trans (le_trans (Finset.inf'_le c hqP) (hcq q hqP p hlo hhi)) hmass_le

end Uniform

section TailUniform

/-- `degree_gt_k_tail_lower_bound` with `N` and `c` uniform in the density: for `0 < p₀ ≤ 1/2`
there are `N` and `c > 0` such that on every slice with `n ≥ N` and `p₀ ≤ r/n ≤ 1/2`, a
`±1` function that depends only on `S ∩ J`, `|J| ≤ M`, and does not have degree at most `k`
satisfies `c ≤ ‖h^{>k}‖²`. -/
theorem degree_gt_k_tail_lower_bound_uniform (p₀ : ℝ) (hp₀ : 0 < p₀) (hp₀h : p₀ ≤ 1 / 2)
    (k M : ℕ) :
    ∃ N : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ {n r : ℕ}, N ≤ n → r ≤ n → p₀ ≤ (r : ℝ) / n →
      (r : ℝ) / n ≤ 1 / 2 →
      ∀ (J : Finset (Fin n)), J.card ≤ M → ∀ h : Slice n r → ℝ, IsPlusMinusOne h →
      DependsOnInter J h → ¬ HasDegreeAtMost k h → c ≤ sliceNormSq (highPart k h) := by
  classical
  have hp₀1 : p₀ < 1 := by linarith
  have hp₀1p : 0 < p₀ * (1 - p₀) := mul_pos hp₀ (by linarith)
  obtain ⟨w₀, hw₀, hcube⟩ := cube_junta_highMass_lower_bound_uniform p₀ hp₀ hp₀h k M
  set B : ℝ := 128 * ((M : ℝ) ^ 2 * 2 ^ M) / (p₀ * (1 - p₀)) + ((M : ℝ) + k + 2) / p₀ +
    2 * ((M : ℝ) + k) + 2 with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨⌈B⌉₊, w₀ / 8, by positivity, ?_⟩
  intro n r hNn hrn hlo hhi J hJ h hpm hdep hnot
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (r : ℝ) / n := ⟨_, rfl⟩
  rw [← hp] at hlo hhi
  have hp_pos : 0 < p := lt_of_lt_of_le hp₀ hlo
  have hp_half : p ≤ 1 / 2 := hhi
  have hp_lt_one : p < 1 := by linarith
  have hp1p : 0 < p * (1 - p) := mul_pos hp_pos (by linarith)
  have hmono : p₀ * (1 - p₀) ≤ p * (1 - p) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hlo) (by linarith : (0 : ℝ) ≤ 1 - p - p₀)]
  have hnB : B ≤ n := le_trans (Nat.le_ceil B) (by exact_mod_cast hNn)
  have hn_posR : (0 : ℝ) < n := by
    have : (0 : ℝ) < B := by
      have : (0 : ℝ) < 2 := by norm_num
      positivity
    linarith
  have hn_pos : 0 < n := by exact_mod_cast hn_posR
  have hr_eq : (r : ℝ) = p * n := by rw [hp]; field_simp
  have hA1 : 128 * ((M : ℝ) ^ 2 * 2 ^ M) / (p * (1 - p)) ≤
      128 * ((M : ℝ) ^ 2 * 2 ^ M) / (p₀ * (1 - p₀)) :=
    div_le_div_of_nonneg_left (by positivity) hp₀1p hmono
  have hA2 : ((M : ℝ) + k + 2) / p ≤ ((M : ℝ) + k + 2) / p₀ :=
    div_le_div_of_nonneg_left (by positivity) hp₀ hlo
  have hP1 : 0 ≤ 128 * ((M : ℝ) ^ 2 * 2 ^ M) / (p₀ * (1 - p₀)) := by positivity
  have hP2 : 0 ≤ ((M : ℝ) + k + 2) / p₀ := by positivity
  have hP3 : 0 ≤ 2 * ((M : ℝ) + k) := by positivity
  have hQ1 : 0 ≤ 128 * ((M : ℝ) ^ 2 * 2 ^ M) / (p * (1 - p)) := by positivity
  have hQ2 : 0 ≤ ((M : ℝ) + k + 2) / p := by positivity
  have h1 : 128 * ((M : ℝ) ^ 2 * 2 ^ M) / (p * (1 - p)) ≤ n := by linarith
  have h2 : ((M : ℝ) + k + 2) / p ≤ n := by linarith
  have h3 : 2 * ((M : ℝ) + k) + 2 ≤ n := by linarith
  have h2' : (M : ℝ) + k + 2 ≤ p * n := by
    rw [div_le_iff₀ hp_pos] at h2; linarith
  have hr_ge : (M : ℝ) + k + 2 ≤ r := by rw [hr_eq]; exact h2'
  have hr_le : (r : ℝ) ≤ n / 2 := by rw [hr_eq]; nlinarith
  have hMr : M ≤ r := by
    have : (M : ℝ) ≤ r := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact_mod_cast this
  have hkr : k ≤ r := by
    have : (k : ℝ) ≤ r := by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    exact_mod_cast this
  have hr_pos : 0 < r := by
    have : (0 : ℝ) < r := by
      linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact_mod_cast this
  have hrn' : r < n := by
    have : (r : ℝ) < n := by linarith
    exact_mod_cast this
  have hnr : ((n - r : ℕ) : ℝ) = n - r := Nat.cast_sub hrn
  have hMnr : M ≤ n - r := by
    have : (M : ℝ) ≤ ((n - r : ℕ) : ℝ) := by rw [hnr]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact_mod_cast this
  have hknr : k ≤ n - r := by
    have : (k : ℝ) ≤ ((n - r : ℕ) : ℝ) := by rw [hnr]; linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    exact_mod_cast this
  obtain ⟨G, hGb, hGdep, hhG⟩ := exists_cube_of_dependsOnInter J h hpm hdep
  -- a nonzero high coefficient exists
  have hex : ∃ A : Finset (Fin n), k < A.card ∧ Boolean.MultilinearPoly.cubeFourierCoeff n p G A ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hnot
    have hexp : ∀ x, G x = ∑ A ∈ J.powerset.filter (fun A => ¬ k < A.card),
        Boolean.MultilinearPoly.cubeFourierCoeff n p G A * Boolean.MultilinearPoly.cubeCharacter n p A x := by
      intro x
      rw [Invariance.FKMW.MultilinearPoly.cubeFourierInversion_powerset_of_dependsOnCoords hp_pos hp_lt_one J G
        hGdep x, ← Finset.sum_filter_add_sum_filter_not J.powerset (fun A => k < A.card)]
      have : ∑ A ∈ J.powerset.filter (fun A => k < A.card),
          Boolean.MultilinearPoly.cubeFourierCoeff n p G A * Boolean.MultilinearPoly.cubeCharacter n p A x = 0 :=
        Finset.sum_eq_zero fun A hA => by
          rw [hcon A (Finset.mem_filter.mp hA).2]; simp
      rw [this, zero_add]
    have : h = sliceOfCube (r := r) (fun x => ∑ A ∈ J.powerset.filter (fun A => ¬ k < A.card),
        Boolean.MultilinearPoly.cubeFourierCoeff n p G A * Boolean.MultilinearPoly.cubeCharacter n p A x) := by
      rw [hhG]; funext T; simp only [sliceOfCube]; exact hexp _
    rw [this]
    refine hasDegreeAtMost_sliceOfCube_sum hr_pos hrn' p hp _ _ k ?_
    intro A hA
    have := (Finset.mem_filter.mp hA).2
    omega
  have hw := hcube p hlo hhi n J hJ G hGb hGdep hex
  have hn1 : (n : ℝ) ≥ 128 * ((M : ℝ) ^ 2 * 2 ^ M) / (p * (1 - p)) := h1
  have := tail_lower_of_cube (r := r) hr_pos hrn' hp hp_pos hp_half J hJ hMr hMnr hkr hknr hn1 G
    hGdep h hhG
  linarith

end TailUniform

end

end Applications

end

end Invariance.FKMW
