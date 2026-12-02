import Slice.SymmetricGroup.Representation
import Slice.SymmetricGroup.PBiased.CubeSideSummation

/-!
# Summing the weighted generalized influences of the `p`-biased lift

This file bounds the right-hand side `∑_Q w^{|Q|} m_Q(g)²` of the noised fourth-moment bound of
Keevash–Lifshitz–Long–Minzer (KLLM, Theorem 3.4) for the `p`-biased lift
`g = symmetricGroupPBiasedLift p a` of a degree-`k` coefficient array. Only sets `Q` contained in
some pair support `orderedTuplePairSupport S T` contribute
(`exists_orderedTuplePairSupport_superset_of_cubeGeneralizedInfluence_ne_zero`); such a `Q` is
the pair support of a prefix pair `(R, V)`, so the sum is bounded level by level in the prefix
length
(`sum_weighted_cubeGeneralizedInfluence_sq_le_orderedTupleSupport_levels`).
At `p = 1/n`, squaring the pointwise bound of each `m_{(R,V)}` by the layer influence and summing
with the prefix–tail reindexing of `Slice.SymmetricGroup.PBiased.CubeSideSummation` bounds each
level by `(w/n)^s E` times the layer energy (`sum_weighted_cubeGeneralizedInfluence_support_sq_le`).
The main result, `cubeMeanP_pow_four_symmetricGroupPBiasedLift_le_of_layer_global`, is the
resulting fourth-moment bound for the lift of an analytically global layer. The argument stays on
the cube; it does not compare the lift with functions on the symmetric group.
-/

namespace Slice.SymmetricGroup

open UniqueGames.RichGames
open Finset
open Gaussian
open scoped BigOperators
open Boolean

noncomputable section

/-- The generalized influence of the lift at `Q` vanishes when `Q` is contained in no pair support
`orderedTuplePairSupport S T` of degree `k`. -/
theorem cubeGeneralizedInfluence_symmetricGroupPBiasedLift_eq_zero_of_no_pairSupport_superset
    {k n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (a : OrderedTuple k n → OrderedTuple k n → ℝ)
    (Q : Finset (Fin (n * n)))
    (hQ : ∀ S T : OrderedTuple k n,
      ¬ Q ⊆ orderedTuplePairSupport S T) :
    cubeGeneralizedInfluence p (symmetricGroupPBiasedLift p a) Q = 0 := by
  unfold cubeGeneralizedInfluence
  apply Finset.sum_eq_zero
  intro U hU
  by_cases hQU : Q ⊆ U
  · have hcoeff : Boolean.MultilinearPoly.cubeFourierCoeff (n * n) p
        (symmetricGroupPBiasedLift p a) U = 0 := by
      rw [cubeFourierCoeff_symmetricGroupPBiasedLift p hp0 hp1 a U]
      apply Finset.sum_eq_zero
      intro S hS
      apply Finset.sum_eq_zero
      intro T hT
      by_cases hsupport : orderedTuplePairSupport S T = U
      · exfalso
        apply hQ S T
        rw [hsupport]
        exact hQU
      · simp [hsupport]
    simp [hQU, hcoeff]
  · simp [hQU]

theorem exists_orderedTuplePairSupport_superset_of_cubeGeneralizedInfluence_ne_zero
    {k n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (a : OrderedTuple k n → OrderedTuple k n → ℝ)
    (Q : Finset (Fin (n * n)))
    (hQ : cubeGeneralizedInfluence p
        (symmetricGroupPBiasedLift p a) Q ≠ 0) :
    ∃ S T : OrderedTuple k n, Q ⊆ orderedTuplePairSupport S T := by
  by_contra hno
  apply hQ
  apply cubeGeneralizedInfluence_symmetricGroupPBiasedLift_eq_zero_of_no_pairSupport_superset
    hp0 hp1 a Q
  intro S T hST
  exact hno ⟨S, T, hST⟩

theorem weighted_cubeGeneralizedInfluence_sq_le_orderedTupleSupport_sum
    {k n : ℕ} {p w : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hw : 0 ≤ w)
    (a : OrderedTuple k n → OrderedTuple k n → ℝ)
    (Q : Finset (Fin (n * n))) :
    w ^ Q.card * cubeGeneralizedInfluence p
        (symmetricGroupPBiasedLift p a) Q ^ 2 ≤
      ∑ R : OrderedTuple Q.card n, ∑ V : OrderedTuple Q.card n,
        if orderedTuplePairSupport R V = Q then
          w ^ Q.card * cubeGeneralizedInfluence p
            (symmetricGroupPBiasedLift p a) Q ^ 2
        else 0 := by
  classical
  let c : ℝ := w ^ Q.card * cubeGeneralizedInfluence p
    (symmetricGroupPBiasedLift p a) Q ^ 2
  have hc : 0 ≤ c := by
    dsimp [c]
    exact mul_nonneg (pow_nonneg hw _) (sq_nonneg _)
  by_cases hzero : cubeGeneralizedInfluence p
      (symmetricGroupPBiasedLift p a) Q = 0
  · simp [hzero]
  · obtain ⟨S, T, hST⟩ :=
      exists_orderedTuplePairSupport_superset_of_cubeGeneralizedInfluence_ne_zero
        hp0 hp1 a Q hzero
    obtain ⟨R, V, hRV⟩ := exists_orderedTuplePairSupport_eq_of_subset S T Q hST
    have hVnonneg : ∀ V' : OrderedTuple Q.card n, V' ∈ (Finset.univ : Finset (OrderedTuple Q.card n)) →
        0 ≤ if orderedTuplePairSupport R V' = Q then c else 0 := by
      intro V' hV'
      split
      · exact hc
      · positivity
    have hVsingle := Finset.single_le_sum
      (f := fun V' : OrderedTuple Q.card n =>
        if orderedTuplePairSupport R V' = Q then c else 0)
      hVnonneg (Finset.mem_univ V)
    have hinner : c ≤ ∑ V' : OrderedTuple Q.card n,
        if orderedTuplePairSupport R V' = Q then c else 0 := by
      calc
        c = (if orderedTuplePairSupport R V = Q then c else 0) := by simp [hRV]
        _ ≤ ∑ V' : OrderedTuple Q.card n,
            if orderedTuplePairSupport R V' = Q then c else 0 := hVsingle
    have hRnonneg : ∀ R' : OrderedTuple Q.card n, R' ∈ (Finset.univ : Finset (OrderedTuple Q.card n)) →
        0 ≤ ∑ V' : OrderedTuple Q.card n,
          if orderedTuplePairSupport R' V' = Q then c else 0 := by
      intro R' hR'
      exact Finset.sum_nonneg (fun V' _ => by
        by_cases h : orderedTuplePairSupport R' V' = Q
        · simp [h, hc]
        · simp [h])
    have houter := Finset.single_le_sum
      (f := fun R' : OrderedTuple Q.card n =>
        ∑ V' : OrderedTuple Q.card n,
          if orderedTuplePairSupport R' V' = Q then c else 0)
      hRnonneg (Finset.mem_univ R)
    change c ≤ ∑ R' : OrderedTuple Q.card n, ∑ V' : OrderedTuple Q.card n,
      if orderedTuplePairSupport R' V' = Q then c else 0
    exact hinner.trans houter

theorem sum_card_weighted_cubeGeneralizedInfluence_sq_le_orderedTupleSupport_sum
    {s k n : ℕ} {p w : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hw : 0 ≤ w)
    (a : OrderedTuple k n → OrderedTuple k n → ℝ) :
    (∑ Q : Finset (Fin (n * n)),
      if Q.card = s then
        w ^ s * cubeGeneralizedInfluence p
          (symmetricGroupPBiasedLift p a) Q ^ 2
      else 0) ≤
      ∑ R : OrderedTuple s n, ∑ V : OrderedTuple s n,
        w ^ s * cubeGeneralizedInfluence p
          (symmetricGroupPBiasedLift p a)
          (orderedTuplePairSupport R V) ^ 2 := by
  classical
  have hpoint : ∀ Q : Finset (Fin (n * n)),
      (if Q.card = s then
          w ^ s * cubeGeneralizedInfluence p
            (symmetricGroupPBiasedLift p a) Q ^ 2
        else 0) ≤
        ∑ R : OrderedTuple s n, ∑ V : OrderedTuple s n,
          if Q.card = s then
            if orderedTuplePairSupport R V = Q then
              w ^ s * cubeGeneralizedInfluence p
                (symmetricGroupPBiasedLift p a) Q ^ 2
            else 0
          else 0 := by
    intro Q
    by_cases hcard : Q.card = s
    · subst s
      simpa using (weighted_cubeGeneralizedInfluence_sq_le_orderedTupleSupport_sum
        hp0 hp1 hw a Q)
    · rw [ite_eq_right hcard]
      simp [hcard]
  calc
    (∑ Q : Finset (Fin (n * n)),
        if Q.card = s then
          w ^ s * cubeGeneralizedInfluence p
            (symmetricGroupPBiasedLift p a) Q ^ 2
        else 0) ≤
        ∑ Q : Finset (Fin (n * n)),
          ∑ R : OrderedTuple s n, ∑ V : OrderedTuple s n,
            if Q.card = s then
              if orderedTuplePairSupport R V = Q then
                w ^ s * cubeGeneralizedInfluence p
                  (symmetricGroupPBiasedLift p a) Q ^ 2
              else 0
            else 0 := by
      exact Finset.sum_le_sum fun Q _ => hpoint Q
    _ = ∑ R : OrderedTuple s n, ∑ V : OrderedTuple s n,
        ∑ Q : Finset (Fin (n * n)),
          if Q.card = s then
            if orderedTuplePairSupport R V = Q then
              w ^ s * cubeGeneralizedInfluence p
                (symmetricGroupPBiasedLift p a) Q ^ 2
            else 0
          else 0 := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Finset (Fin (n * n)))))
        (t := (Finset.univ : Finset (OrderedTuple s n)))]
      apply Finset.sum_congr rfl
      intro R hR
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Finset (Fin (n * n)))))
        (t := (Finset.univ : Finset (OrderedTuple s n)))]
    _ = ∑ R : OrderedTuple s n, ∑ V : OrderedTuple s n,
        w ^ s * cubeGeneralizedInfluence p
          (symmetricGroupPBiasedLift p a)
          (orderedTuplePairSupport R V) ^ 2 := by
      apply Finset.sum_congr rfl
      intro R hR
      apply Finset.sum_congr rfl
      intro V hV
      let P := orderedTuplePairSupport R V
      have hPcard : P.card = s := by
        dsimp [P]
        exact orderedTuplePairSupport_card R V
      have hsingle := Finset.sum_eq_single
        (s := (Finset.univ : Finset (Finset (Fin (n * n)))))
        (f := fun Q : Finset (Fin (n * n)) =>
          if Q.card = s then
            if orderedTuplePairSupport R V = Q then
              w ^ s * cubeGeneralizedInfluence p
                (symmetricGroupPBiasedLift p a) Q ^ 2
            else 0
          else 0) P
        (fun Q hQ hne => by
          by_cases hcard : Q.card = s
          · have hne' : orderedTuplePairSupport R V ≠ Q := by
              intro h
              exact hne h.symm
            rw [ite_eq_left hcard, ite_eq_right hne']
          · rw [ite_eq_right hcard])
        (by simp)
      rw [hsingle]
      simp [P, hPcard]

/-- The weighted sum `∑_Q w^{|Q|} m_Q(g)²` for the lift `g` of a degree-`k` array is at most the sum
over prefix lengths `s ≤ k` and prefix pairs `(R, V)` of length `s` of
`w^s m_{supp(R,V)}(g)²`. -/
theorem sum_weighted_cubeGeneralizedInfluence_sq_le_orderedTupleSupport_levels
    {k n : ℕ} {p w : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hw : 0 ≤ w)
    (a : OrderedTuple k n → OrderedTuple k n → ℝ) :
    (∑ Q : Finset (Fin (n * n)),
      w ^ Q.card * cubeGeneralizedInfluence p
        (symmetricGroupPBiasedLift p a) Q ^ 2) ≤
      ∑ s ∈ Finset.range (k + 1),
        ∑ R : OrderedTuple s n, ∑ V : OrderedTuple s n,
          w ^ s * cubeGeneralizedInfluence p
            (symmetricGroupPBiasedLift p a)
            (orderedTuplePairSupport R V) ^ 2 := by
  classical
  let g : Finset (Fin (n * n)) → ℝ := fun Q =>
    cubeGeneralizedInfluence p (symmetricGroupPBiasedLift p a) Q
  let f : Finset (Fin (n * n)) → ℝ := fun Q => w ^ Q.card * g Q ^ 2
  change (∑ Q : Finset (Fin (n * n)), f Q) ≤
      ∑ s ∈ Finset.range (k + 1),
        ∑ R : OrderedTuple s n, ∑ V : OrderedTuple s n,
          w ^ s * g (orderedTuplePairSupport R V) ^ 2
  have hhom : IsCubeHomogeneous p k (symmetricGroupPBiasedLift p a) :=
    isCubeHomogeneous_symmetricGroupPBiasedLift p hp0 hp1 a
  have htruncate :
      (∑ Q : Finset (Fin (n * n)), f Q) =
        ∑ Q : Finset (Fin (n * n)),
          if Q.card ≤ k then f Q else 0 := by
    apply Finset.sum_congr rfl
    intro Q hQ
    by_cases hcard : Q.card ≤ k
    · simp [hcard]
    · have hkQ : k < Q.card := Nat.lt_of_not_ge hcard
      have hz := cubeGeneralizedInfluence_eq_zero_of_isCubeHomogeneous hhom hkQ
      simp [f, g, hcard, hz]
  have hpartition :
      (∑ Q : Finset (Fin (n * n)),
          if Q.card ≤ k then f Q else 0) =
        ∑ s ∈ Finset.range (k + 1),
          ∑ Q : Finset (Fin (n * n)),
            if Q.card = s then f Q else 0 := by
    let A : Finset (Finset (Fin (n * n))) :=
      (Finset.univ : Finset (Finset (Fin (n * n)))).filter (fun Q => Q.card ≤ k)
    have hfilter :
        (∑ Q : Finset (Fin (n * n)), if Q.card ≤ k then f Q else 0) =
          ∑ Q ∈ A, f Q := by
      simp [A, Finset.sum_filter]
    have hmap : ∀ Q ∈ A, Q.card ∈ Finset.range (k + 1) := by
      intro Q hQA
      have hQAk : Q.card ≤ k := (Finset.mem_filter.mp hQA).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hQAk)
    have hfiber := Finset.sum_fiberwise_of_maps_to hmap f
    rw [hfilter, ← hfiber]
    apply Finset.sum_congr rfl
    intro s hs
    have hsk : s ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
    have hAfilter :
        A.filter (fun Q => Q.card = s) =
          (Finset.univ : Finset (Finset (Fin (n * n)))).filter
            (fun Q => Q.card = s) := by
      ext Q
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        exact h.2
      · intro h
        exact ⟨by omega, h⟩
    rw [hAfilter, Finset.sum_filter]
  have hlevel : ∀ s ∈ Finset.range (k + 1),
      (∑ Q : Finset (Fin (n * n)), if Q.card = s then f Q else 0) ≤
        ∑ R : OrderedTuple s n, ∑ V : OrderedTuple s n,
          w ^ s * g (orderedTuplePairSupport R V) ^ 2 := by
    intro s hs
    have hrewrite :
        (∑ Q : Finset (Fin (n * n)), if Q.card = s then f Q else 0) =
          ∑ Q : Finset (Fin (n * n)),
            if Q.card = s then w ^ s * g Q ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro Q hQ
      by_cases hcard : Q.card = s
      · simp [f, hcard]
      · simp [hcard]
    rw [hrewrite]
    simpa [g] using
      (sum_card_weighted_cubeGeneralizedInfluence_sq_le_orderedTupleSupport_sum
        hp0 hp1 hw a (s := s))
  rw [htruncate, hpartition]
  exact Finset.sum_le_sum fun s hs => hlevel s hs

/-- If every layer influence of `a` at prefix pairs of length `s` is at most `E`, the sum of their
squares over all such pairs is at most `E · n^s · (k!)²/n^k · ∑ a_{S,T}²`. -/
theorem sum_permAnalyticInfluenceLayer_sq_le_mul_full_mass
    {s k n : ℕ} (hsk : s ≤ k) (hn : 2 ≤ n)
    (a : OrderedTuple k n → OrderedTuple k n → ℝ) (E : ℝ)
    (hE : ∀ R V : OrderedTuple s n,
      permAnalyticInfluenceLayer hsk a R V ≤ E) :
    (∑ R : OrderedTuple s n, ∑ V : OrderedTuple s n,
      permAnalyticInfluenceLayer hsk a R V ^ 2) ≤
      E * ((n : ℝ) ^ s * ((Nat.factorial k : ℝ) ^ 2 / (n : ℝ) ^ k) *
        ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n, (a S T) ^ 2) := by
  have hpoint : ∀ R V : OrderedTuple s n,
      permAnalyticInfluenceLayer hsk a R V ^ 2 ≤
        E * permAnalyticInfluenceLayer hsk a R V := by
    intro R V
    have hnonneg := permAnalyticInfluenceLayer_nonneg hsk a R V
    have hmul := mul_le_mul_of_nonneg_right (hE R V) hnonneg
    simpa [pow_two, mul_comm] using hmul
  calc
    (∑ R : OrderedTuple s n, ∑ V : OrderedTuple s n,
        permAnalyticInfluenceLayer hsk a R V ^ 2) ≤
        ∑ R : OrderedTuple s n, ∑ V : OrderedTuple s n,
          E * permAnalyticInfluenceLayer hsk a R V := by
      apply Finset.sum_le_sum
      intro R hR
      apply Finset.sum_le_sum
      intro V hV
      exact hpoint R V
    _ = E * (∑ R : OrderedTuple s n, ∑ V : OrderedTuple s n,
        permAnalyticInfluenceLayer hsk a R V) := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
    _ = E * ((n : ℝ) ^ s * ((Nat.factorial k : ℝ) ^ 2 / (n : ℝ) ^ k) *
        ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n, (a S T) ^ 2) := by
      rw [sum_permAnalyticInfluenceLayer_eq_pow_mul_full_mass hsk hn a]

/-- At `p = 1/n`, for a coordinate-symmetric degree-`k` array `a` whose layer influences at prefix
pairs of length `s` are at most `E`, and `w ≥ 0`, the level-`s` part of the weighted influence
sum of the lift is at most `(w/n)^s · E · (k!)²/n^k · ∑ a_{S,T}²`. -/
theorem sum_weighted_cubeGeneralizedInfluence_support_sq_le
    {s k n : ℕ} (hsk : s ≤ k) (hn : 2 ≤ n)
    (a : OrderedTuple k n → OrderedTuple k n → ℝ)
    (ha : IsCoordinateSymmetric a) (E w : ℝ)
    (hE : ∀ R V : OrderedTuple s n,
      permAnalyticInfluenceLayer hsk a R V ≤ E) (hw : 0 ≤ w) :
    (∑ R : OrderedTuple s n, ∑ V : OrderedTuple s n,
      w ^ s *
        cubeGeneralizedInfluence (1 / (n : ℝ))
          (symmetricGroupPBiasedLift (1 / (n : ℝ)) a)
          (orderedTuplePairSupport R V) ^ 2) ≤
      (w / (n : ℝ)) ^ s * E *
        ((Nat.factorial k : ℝ) ^ 2 / (n : ℝ) ^ k) *
          ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n, (a S T) ^ 2 := by
  have hnpos : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num) hn)
  have hmass := sum_permAnalyticInfluenceLayer_sq_le_mul_full_mass
    hsk hn a E hE
  have hpoint : ∀ R V : OrderedTuple s n,
      w ^ s *
          cubeGeneralizedInfluence (1 / (n : ℝ))
            (symmetricGroupPBiasedLift (1 / (n : ℝ)) a)
            (orderedTuplePairSupport R V) ^ 2 ≤
        w ^ s * ((1 / (n : ℝ)) ^ s *
          permAnalyticInfluenceLayer hsk a R V) ^ 2 := by
    intro R V
    have hbound := cubeGeneralizedInfluence_le_analyticInfluenceLayer_div
      hsk hn a ha R V
    have hcube : 0 ≤ cubeGeneralizedInfluence (1 / (n : ℝ))
        (symmetricGroupPBiasedLift (1 / (n : ℝ)) a)
        (orderedTuplePairSupport R V) := by
      unfold cubeGeneralizedInfluence
      exact Finset.sum_nonneg fun U _ => by
        split <;> positivity
    have hscaled : 0 ≤ (1 / (n : ℝ)) ^ s *
        permAnalyticInfluenceLayer hsk a R V := by
      exact mul_nonneg (by positivity)
        (permAnalyticInfluenceLayer_nonneg hsk a R V)
    have hsq := (sq_le_sq₀ hcube hscaled).2 hbound
    exact mul_le_mul_of_nonneg_left hsq (pow_nonneg hw s)
  calc
    (∑ R : OrderedTuple s n, ∑ V : OrderedTuple s n,
        w ^ s *
          cubeGeneralizedInfluence (1 / (n : ℝ))
            (symmetricGroupPBiasedLift (1 / (n : ℝ)) a)
            (orderedTuplePairSupport R V) ^ 2) ≤
        ∑ R : OrderedTuple s n, ∑ V : OrderedTuple s n,
          w ^ s * ((1 / (n : ℝ)) ^ s *
            permAnalyticInfluenceLayer hsk a R V) ^ 2 := by
      apply Finset.sum_le_sum
      intro R hR
      apply Finset.sum_le_sum
      intro V hV
      exact hpoint R V
    _ = w ^ s * (1 / (n : ℝ)) ^ (2 * s) *
        ∑ R : OrderedTuple s n, ∑ V : OrderedTuple s n,
          permAnalyticInfluenceLayer hsk a R V ^ 2 := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro R hR
      apply Finset.sum_congr rfl
      intro V hV
      rw [mul_pow]
      ring
    _ ≤ w ^ s * (1 / (n : ℝ)) ^ (2 * s) *
        (E * ((n : ℝ) ^ s * ((Nat.factorial k : ℝ) ^ 2 / (n : ℝ) ^ k) *
          ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n, (a S T) ^ 2)) := by
      exact mul_le_mul_of_nonneg_left hmass
        (mul_nonneg (pow_nonneg hw s) (by positivity))
    _ = (w / (n : ℝ)) ^ s * E *
        ((Nat.factorial k : ℝ) ^ 2 / (n : ℝ) ^ k) *
          ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n, (a S T) ^ 2 := by
      have hcancel : (n : ℝ) ^ s * (1 / (n : ℝ)) ^ (2 * s) =
          (1 / (n : ℝ)) ^ s := by
        rw [one_div, inv_pow, inv_pow]
        field_simp [ne_of_gt (pow_pos hnpos s)]
        ring
      have hdiv : (w / (n : ℝ)) ^ s = w ^ s * (1 / (n : ℝ)) ^ s := by
        rw [div_eq_mul_inv, mul_pow]
        simp [one_div]
      calc
        w ^ s * (1 / (n : ℝ)) ^ (2 * s) *
            (E * ((n : ℝ) ^ s * ((Nat.factorial k : ℝ) ^ 2 / (n : ℝ) ^ k) *
              ∑ x, ∑ x_1, a x x_1 ^ 2)) =
          w ^ s * ((n : ℝ) ^ s * (1 / (n : ℝ)) ^ (2 * s)) * E *
            ((Nat.factorial k : ℝ) ^ 2 / (n : ℝ) ^ k) *
              ∑ x, ∑ x_1, a x x_1 ^ 2 := by ring
        _ = w ^ s * (1 / (n : ℝ)) ^ s * E *
            ((Nat.factorial k : ℝ) ^ 2 / (n : ℝ) ^ k) *
              ∑ x, ∑ x_1, a x x_1 ^ 2 := by rw [hcancel]
        _ = (w / (n : ℝ)) ^ s * E *
            ((Nat.factorial k : ℝ) ^ 2 / (n : ℝ) ^ k) *
              ∑ x, ∑ x_1, a x x_1 ^ 2 := by rw [hdiv]

/-! ### The `p`-biased fourth-moment bound after summation on the cube -/

/-- For `n ≥ 2` and a coordinate-symmetric degree-`k` array `a` all of whose layer influences
`permAnalyticInfluenceLayer` are at most `E` (with `E ≥ 0`), the `1/n`-biased lift satisfies
`E[g⁴] ≤ (128/125) · 256^k · E · (k!)²/n^k · ∑ a_{S,T}²`. The proof applies
`cubeMeanP_pow_four_symmetricGroupPBiasedLift_le` at `ρ = 1/4`, bounds `λ_{1/n} ≤ 2n`, and sums the
levels with `sum_weighted_cubeGeneralizedInfluence_support_sq_le`. -/
theorem cubeMeanP_pow_four_symmetricGroupPBiasedLift_le_of_layer_global
    {k n : ℕ} (hn : 2 ≤ n)
    (a : OrderedTuple k n → OrderedTuple k n → ℝ)
    (ha : IsCoordinateSymmetric a) (E : ℝ) (hE : 0 ≤ E)
    (hglobal : ∀ (s : ℕ) (hsk : s ≤ k) (R V : OrderedTuple s n),
      permAnalyticInfluenceLayer hsk a R V ≤ E) :
    cubeMeanP (n * n) (1 / (n : ℝ))
        (fun x => symmetricGroupPBiasedLift (1 / (n : ℝ)) a x ^ (4 : ℕ)) ≤
      (128 / 125 : ℝ) * 256 ^ k * E *
        ((Nat.factorial k : ℝ) ^ 2 / (n : ℝ) ^ k) *
          ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n, (a S T) ^ 2 := by
  have hnpos : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num) hn)
  have hn1pos : (1 : ℝ) < n := by
    exact_mod_cast lt_of_lt_of_le (by norm_num) hn
  have hp0 : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hp1 : 1 / (n : ℝ) < 1 := by
    apply (div_lt_iff₀ hnpos).2
    nlinarith
  have hLambda : kllmLambda (1 / (n : ℝ)) ≤ 2 * (n : ℝ) := by
    have hbound := kllmLambda_le_inv_variance hp0 hp1
    have hinv :
        ((1 / (n : ℝ)) * (1 - 1 / (n : ℝ)))⁻¹ =
          (n : ℝ) ^ 2 / ((n : ℝ) - 1) := by
      field_simp [ne_of_gt hnpos, ne_of_gt hn1pos]
    rw [hinv] at hbound
    calc
      kllmLambda (1 / (n : ℝ)) ≤ (n : ℝ) ^ 2 / ((n : ℝ) - 1) := hbound
      _ ≤ 2 * (n : ℝ) := by
        apply (div_le_iff₀ (sub_pos.mpr hn1pos)).2
        have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
        have hprod : 0 ≤ (n : ℝ) * ((n : ℝ) - 2) :=
          mul_nonneg (le_of_lt hnpos) (sub_nonneg.mpr hnreal)
        nlinarith
  let w : ℝ := 3 * kllmLambda (1 / (n : ℝ)) * (1 / 4 : ℝ) ^ (4 : ℕ)
  let r : ℝ := w / (n : ℝ)
  let M : ℝ := (Nat.factorial k : ℝ) ^ 2 / (n : ℝ) ^ k *
    ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n, (a S T) ^ 2
  have hw : 0 ≤ w := by
    dsimp [w]
    have hLambdanonneg := kllmLambda_nonneg hp0 hp1
    positivity
  have hr : 0 ≤ r := by
    dsimp [r]
    positivity
  have hwr : r ≤ (3 : ℝ) / 128 := by
    have hwle : w ≤ 3 * (2 * (n : ℝ)) * (1 / 4 : ℝ) ^ (4 : ℕ) := by
      dsimp [w]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hLambda (by norm_num)) (by norm_num)
    apply (div_le_iff₀ hnpos).2
    calc
      w ≤ 3 * (2 * (n : ℝ)) * (1 / 4 : ℝ) ^ (4 : ℕ) := hwle
      _ = (3 / 128 : ℝ) * (n : ℝ) := by ring
  have hrlt : r < 1 := lt_of_le_of_lt hwr (by norm_num)
  have hgeom :
      (∑ s ∈ Finset.range (k + 1), r ^ s) ≤ (128 : ℝ) / 125 := by
    have hsummable : Summable (fun s : ℕ => r ^ s) :=
      summable_geometric_of_lt_one hr hrlt
    have hfinite := Summable.sum_le_tsum
      (Finset.range (k + 1)) (fun s hs => pow_nonneg hr s) hsummable
    rw [tsum_geometric_of_lt_one hr hrlt] at hfinite
    have hden_lower : (125 : ℝ) / 128 ≤ 1 - r := by
      nlinarith
    have hconst := one_div_le_one_div_of_le
      (by norm_num : (0 : ℝ) < 125 / 128) hden_lower
    have hconst' : (1 - r)⁻¹ ≤ (128 : ℝ) / 125 := by
      simpa [one_div] using hconst
    exact hfinite.trans hconst'
  have hM : 0 ≤ M := by
    dsimp [M]
    positivity
  have hbase := Slice.SymmetricGroup.cubeMeanP_pow_four_symmetricGroupPBiasedLift_le
    (p := 1 / (n : ℝ)) (ρ := (1 / 4 : ℝ)) hp0 hp1 (by norm_num)
      (by norm_num) a
  have hlevels :=
    sum_weighted_cubeGeneralizedInfluence_sq_le_orderedTupleSupport_levels
      (k := k) (n := n) (p := 1 / (n : ℝ)) (w := w) hp0 hp1 hw a
  have hsupport : ∀ s : ℕ, s ∈ Finset.range (k + 1) →
      (∑ R : OrderedTuple s n, ∑ V : OrderedTuple s n,
        w ^ s * cubeGeneralizedInfluence (1 / (n : ℝ))
          (symmetricGroupPBiasedLift (1 / (n : ℝ)) a)
          (orderedTuplePairSupport R V) ^ 2) ≤
        r ^ s * E * M := by
    intro s hs
    have hsk : s ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
    have hlevel := sum_weighted_cubeGeneralizedInfluence_support_sq_le
      hsk hn a ha E w (fun R V => hglobal s hsk R V) hw
    simpa [r, M, mul_assoc] using hlevel
  have hsupport_sum :
      (∑ s ∈ Finset.range (k + 1),
        ∑ R : OrderedTuple s n, ∑ V : OrderedTuple s n,
          w ^ s * cubeGeneralizedInfluence (1 / (n : ℝ))
            (symmetricGroupPBiasedLift (1 / (n : ℝ)) a)
            (orderedTuplePairSupport R V) ^ 2) ≤
        ∑ s ∈ Finset.range (k + 1), r ^ s * E * M := by
    apply Finset.sum_le_sum
    intro s hs
    exact hsupport s hs
  have hscale : 0 ≤ (1 / 4 : ℝ)⁻¹ ^ (4 * k) := by positivity
  have hscale_eq : (1 / 4 : ℝ)⁻¹ ^ (4 * k) = (256 : ℝ) ^ k := by
    rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num, pow_mul]
    norm_num
  calc
    cubeMeanP (n * n) (1 / (n : ℝ))
        (fun x => symmetricGroupPBiasedLift (1 / (n : ℝ)) a x ^ (4 : ℕ)) ≤
        (1 / 4 : ℝ)⁻¹ ^ (4 * k) *
          ∑ Q : Finset (Fin (n * n)),
            (3 * kllmLambda (1 / (n : ℝ)) * (1 / 4 : ℝ) ^ (4 : ℕ)) ^ Q.card *
              cubeGeneralizedInfluence (1 / (n : ℝ))
                (symmetricGroupPBiasedLift (1 / (n : ℝ)) a) Q ^ 2 := hbase
    _ ≤ (1 / 4 : ℝ)⁻¹ ^ (4 * k) *
          (∑ s ∈ Finset.range (k + 1),
            ∑ R : OrderedTuple s n, ∑ V : OrderedTuple s n,
              w ^ s * cubeGeneralizedInfluence (1 / (n : ℝ))
                (symmetricGroupPBiasedLift (1 / (n : ℝ)) a)
                (orderedTuplePairSupport R V) ^ 2) := by
      apply mul_le_mul_of_nonneg_left hlevels hscale
    _ ≤ (1 / 4 : ℝ)⁻¹ ^ (4 * k) *
          (∑ s ∈ Finset.range (k + 1), r ^ s * E * M) := by
      exact mul_le_mul_of_nonneg_left hsupport_sum hscale
    _ = (1 / 4 : ℝ)⁻¹ ^ (4 * k) *
          ((∑ s ∈ Finset.range (k + 1), r ^ s) * E * M) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ (1 / 4 : ℝ)⁻¹ ^ (4 * k) * ((128 : ℝ) / 125) * E * M := by
      have hgeom_mul :
          (∑ s ∈ Finset.range (k + 1), r ^ s) * E * M ≤
            (128 / 125 : ℝ) * E * M := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hgeom hE) hM
      have hscaled := mul_le_mul_of_nonneg_left hgeom_mul hscale
      simpa [mul_assoc] using hscaled
    _ = (128 / 125 : ℝ) * 256 ^ k * E * M := by
      rw [hscale_eq]
      ring
    _ = (128 / 125 : ℝ) * 256 ^ k * E *
        ((Nat.factorial k : ℝ) ^ 2 / (n : ℝ) ^ k) *
          ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n, (a S T) ^ 2 := by
      simp [M, mul_assoc]

end
end Slice.SymmetricGroup
