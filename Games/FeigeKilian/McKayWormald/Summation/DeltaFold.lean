import Games.FeigeKilian.McKayWormald.Forward.EndpointPositivity
import Games.FeigeKilian.McKayWormald.Summation.SignedDeltaAggregate
import Games.FeigeKilian.McKayWormald.Summation.SignedDeltaClassAggregate
import Games.FeigeKilian.McKayWormald.Summation.TripleLinkFold
import Games.FeigeKilian.McKayWormald.Reverse.Y234UpperEndpoint
import Games.FeigeKilian.McKayWormald.Reverse.PaperScaleLowerEndpoint

/-!
# McKay--Wormald: the outer `delta` consolidation

In the proof of Lemma 5.1 of McKay--Wormald, the class masses `|C_(ell, delta, t)|` over a
rectangle of loop, double-link and triple-link counts are summed relative to `|C_(0,0,0)|`.  The
bounds of Equation (4) are proved for each fixed double-link count `delta`, relative to
`|C_(0, delta, 0)|`.  This file restores the common denominator `|C_(0,0,0)|`, bounds the outer
sum over `delta` of `|C_(0, delta, 0)| / |C_(0,0,0)|` by sums of products of consecutive-ratio
endpoints (the finite product bounds behind Equation (5)), lifts these bounds to the cutoff
rectangle `ell ≤ N₁`, `delta ≤ N₂`, `t ≤ N₃` for large `n`, and combines the inner and outer
bounds into a two-sided estimate.  The signed `delta` dependence of the endpoints is kept
throughout; no absolute rectangle envelope is introduced.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open scoped BigOperators

/-- Over the fixed rectangle, the sum of `|C_(ell, delta, t)| / |C_(0,0,0)|` factors as the sum over
`delta` of the inner sum of `|C_(ell, delta, t)| / |C_(0, delta, 0)|` times
`|C_(0, delta, 0)| / |C_(0,0,0)|`. -/
theorem mckayWormald_fixedRectangle_delta_factorization
    {n d L D T : ℕ}
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hcard : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT a b c))) :
    (∑ delta ∈ Finset.range (D + 1),
      ∑ ell ∈ Finset.range (L + 1),
        ∑ t ∈ Finset.range (T + 1),
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)) =
      ∑ delta ∈ Finset.range (D + 1),
        ((∑ ell ∈ Finset.range (L + 1),
          ∑ t ∈ Finset.range (T + 1),
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ)) *
          ((Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ))) := by
  apply Finset.sum_congr rfl
  intro delta hdelta_mem
  have hdelta : delta ≤ D := by
    have hlt := Finset.mem_range.mp hdelta_mem
    omega
  let card : ℕ → ℕ → ℕ → ℝ := fun ell delta t =>
    (Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ)
  have hmid : 0 < card 0 delta 0 := by
    dsimp [card]
    exact_mod_cast hcard 0 (by omega) delta hdelta 0 (by omega)
  have hmid_ne : card 0 delta 0 ≠ 0 := ne_of_gt hmid
  have hinner : ∀ ell ≤ L,
      (∑ t ∈ Finset.range (T + 1), card ell delta t / card 0 0 0) =
        (∑ t ∈ Finset.range (T + 1), card ell delta t / card 0 delta 0) *
          (card 0 delta 0 / card 0 0 0) := by
    intro ell hell
    calc
      (∑ t ∈ Finset.range (T + 1), card ell delta t / card 0 0 0) =
          ∑ t ∈ Finset.range (T + 1),
            (card ell delta t / card 0 delta 0) *
              (card 0 delta 0 / card 0 0 0) := by
        apply Finset.sum_congr rfl
        intro t ht
        exact (div_mul_div_cancel₀ (a := card ell delta t)
          (b := card 0 delta 0) (c := card 0 0 0) hmid_ne).symm
      _ = (∑ t ∈ Finset.range (T + 1),
          card ell delta t / card 0 delta 0) *
            (card 0 delta 0 / card 0 0 0) := by
        rw [Finset.sum_mul]
  calc
    (∑ ell ∈ Finset.range (L + 1),
        ∑ t ∈ Finset.range (T + 1), card ell delta t / card 0 0 0) =
        ∑ ell ∈ Finset.range (L + 1),
          ((∑ t ∈ Finset.range (T + 1),
            card ell delta t / card 0 delta 0) *
            (card 0 delta 0 / card 0 0 0)) := by
      apply Finset.sum_congr rfl
      intro ell hell
      exact hinner ell (by
        have hlt := Finset.mem_range.mp hell
        omega)
    _ = (∑ ell ∈ Finset.range (L + 1),
        ∑ t ∈ Finset.range (T + 1), card ell delta t / card 0 delta 0) *
          (card 0 delta 0 / card 0 0 0) := by
      rw [Finset.sum_mul]
    _ = _ := by rfl

/-- If each consecutive ratio `|C_(0, j+1, 0)| / |C_(0, j, 0)|` is at most `upper j`, then the sum
over `m ≤ D` of `|C_(0, m, 0)| / |C_(0,0,0)|` is at most the sum of the prefix products
`∏_{j < m} upper j`.  The endpoint is an arbitrary function, so the bound applies to any
pointwise ratio estimate. -/
theorem mckayWormald_fixedRectangle_class_ratio_sum_upper_of_pointwise
    {n d L D T : ℕ}
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hcard : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT a b c)))
    (upper : ℕ → ℝ)
    (hupper : ∀ j < D,
      (Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT 0 (j + 1) 0)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 j 0)) : ℝ) ≤
        upper j) :
    (∑ m ∈ Finset.range (D + 1),
      (Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT 0 m 0)) : ℝ) /
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)) ≤
      ∑ m ∈ Finset.range (D + 1),
        ∏ j ∈ Finset.range m, upper j := by
  let idx : ℕ → mckayWormaldClassIndex n d := fun j =>
    mckayWormaldFixedRectangleClassIndex hL hD hT 0 j 0
  let classMass : ℕ → ℝ := fun j =>
    (Fintype.card (mckayWormaldConfigurationClass (idx j)) : ℝ)
  have hcard' : ∀ j ≤ D, 0 < classMass j := by
    intro j hj
    dsimp [classMass, idx]
    exact_mod_cast hcard 0 (by omega) j hj 0 (by omega)
  have hupper' : ∀ j < D,
      classMass (j + 1) / classMass j ≤ upper j := by
    intro j hj
    change
      (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0 (j + 1) 0)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 j 0)) : ℝ) ≤
        upper j
    exact hupper j hj
  have hupper_nonneg : ∀ j < D, 0 ≤ upper j := by
    intro j hj
    have hratio : 0 < classMass (j + 1) / classMass j :=
      div_pos (hcard' (j + 1) (by omega)) (hcard' j (by omega))
    exact (le_of_lt hratio).trans (hupper' j hj)
  have hchain : ∀ m ≤ D,
      classMass m / classMass 0 ≤
        ∏ j ∈ Finset.range m, upper j := by
    intro m hm
    have hchain' :=
      mckayWormaldLSwitching_class_ratio_chain_bounds
        (ell := m) classMass (fun _ => 0) upper
        (fun j hj => hcard' j (by omega))
        (fun j hj => by
          have hratio : 0 ≤ classMass (j + 1) / classMass j :=
            le_of_lt (div_pos (hcard' (j + 1) (by omega))
              (hcard' j (by omega)))
          exact hratio)
        (fun j hj => hupper' j (by omega))
        (fun _ _ => by norm_num)
        (fun j hj => hupper_nonneg j (by omega))
    exact hchain'.2
  apply Finset.sum_le_sum
  intro m hm
  have hmle : m ≤ D := by
    have hmem := Finset.mem_range.mp hm
    omega
  exact hchain m hmle

/-- `mckayWormald_fixedRectangle_class_ratio_sum_upper_of_pointwise` for the signed
`Y₂ ∪ Y₃ ∪ Y₄` ratio endpoint `mckayWormaldDSwitching_cleanReverseY234RatioEndpoint`. -/
theorem mckayWormald_fixedRectangle_signedY234Endpoint_class_ratio_sum_upper
    {n d L D T : ℕ}
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hcard : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT a b c)))
    (hupper : ∀ j < D,
      (Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT 0 (j + 1) 0)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 j 0)) : ℝ) ≤
        mckayWormaldDSwitching_cleanReverseY234RatioEndpoint
          (mckayWormaldFixedRectangleClassIndex hL hD hT 0 (j + 1) 0)) :
    (∑ m ∈ Finset.range (D + 1),
      (Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT 0 m 0)) : ℝ) /
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)) ≤
      ∑ m ∈ Finset.range (D + 1),
        ∏ j ∈ Finset.range m,
          mckayWormaldDSwitching_cleanReverseY234RatioEndpoint
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0 (j + 1) 0) := by
  exact mckayWormald_fixedRectangle_class_ratio_sum_upper_of_pointwise
    hL hD hT hcard
      (fun j => mckayWormaldDSwitching_cleanReverseY234RatioEndpoint
        (mckayWormaldFixedRectangleClassIndex hL hD hT 0 (j + 1) 0))
      hupper

set_option maxHeartbeats 2400000 in
/-- For `4 ≤ d` and `10240 (D + d + 2) ≤ n`, the sum over `m ≤ D` of the products of the signed
reverse endpoints `mckayWormaldDSwitching_cleanReverseEndpointSigned n d (j + 1)`, `j < m`, is a
lower bound for the sum over `delta ≤ D` of `|C_(0, delta, 0)| / |C_(0,0,0)|`.  The endpoints keep
their signed dependence on `delta`. -/
theorem mckayWormald_fixedRectangle_signedEndpoint_class_ratio_sum_lower
    {n d L D T : ℕ}
    (hd : 4 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hcard : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT a b c)))
    (hscale : 10240 * (D + d + 2) ≤ n) :
    (∑ m ∈ Finset.range (D + 1),
      ∏ j ∈ Finset.range m,
        mckayWormaldDSwitching_cleanReverseEndpointSigned n d (j + 1)) ≤
      ∑ delta ∈ Finset.range (D + 1),
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ) := by
  let idx : ℕ → mckayWormaldClassIndex n d := fun j =>
    mckayWormaldFixedRectangleClassIndex hL hD hT 0 j 0
  have hdoublepred : ∀ j < D,
      mckayWormaldClassIndexDoublePred (idx (j + 1)) = idx j := by
    intro j hj
    have hjle : j ≤ D := by omega
    have hj1le : j + 1 ≤ D := by omega
    dsimp [idx]
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldClassIndexDoublePred,
        mckayWormaldFixedRectangleClassIndex, hjle, hj1le]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldClassIndexDoublePred,
          mckayWormaldFixedRectangleClassIndex, hjle, hj1le]
      · apply Fin.ext
        simp [mckayWormaldClassIndexDoublePred,
          mckayWormaldFixedRectangleClassIndex, hjle, hj1le]
  have hdelta_pos : ∀ j < D, 0 < (idx (j + 1)).2.1.1 := by
    intro j hj
    dsimp [idx]
    simp [mckayWormaldFixedRectangleClassIndex,
      Nat.min_eq_left (show j + 1 ≤ D by omega)]
  have hloop : ∀ j ≤ D, (idx j).1.1 = 0 := by
    intro j hj
    simp [idx, mckayWormaldFixedRectangleClassIndex]
  have htriple : ∀ j ≤ D, (idx j).2.2.1 = 0 := by
    intro j hj
    simp [idx, mckayWormaldFixedRectangleClassIndex]
  have hcard' : ∀ j ≤ D,
      0 < Fintype.card (mckayWormaldConfigurationClass (idx j)) := by
    intro j hj
    simpa [idx] using hcard 0 (by omega) j hj 0 (by omega)
  have hforward : ∀ j < D,
      0 < 4 * (idx (j + 1)).2.1.1 *
        (n * d - 4 * (idx (j + 1)).2.1.1) ^ 2 := by
    intro j hj
    have hdelta_n : 4 * (j + 1) < n := by omega
    have hnd : n ≤ n * d := Nat.le_mul_of_pos_right n (by omega)
    have hres : 4 * (j + 1) < n * d := lt_of_lt_of_le hdelta_n hnd
    have hdiff : 0 < n * d - 4 * (j + 1) := by omega
    dsimp [idx]
    simp [mckayWormaldFixedRectangleClassIndex,
      Nat.min_eq_left (show j + 1 ≤ D by omega)]
    positivity
  have hres : ∀ j < D, 4 * (idx (j + 1)).2.1.1 < n * d := by
    intro j hj
    have hdelta_n : 4 * (j + 1) < n := by omega
    have hnd : n ≤ n * d := Nat.le_mul_of_pos_right n (by omega)
    have hres' : 4 * (j + 1) < n * d := lt_of_lt_of_le hdelta_n hnd
    simpa [idx, mckayWormaldFixedRectangleClassIndex,
      Nat.min_eq_left (show j + 1 ≤ D by omega)] using hres'
  have hnum : ∀ j < D,
      (n * d * (d - 1) : ℕ) ^ 2 ≥
        n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          3 * (n * d * (d - 1)) * d ^ 3 +
          2 * (4 * ((idx (j + 1)).2.1.1 - 1)) * d *
            (n * d * (d - 1)) +
          16 * ((idx (j + 1)).2.1.1 - 1) * (d - 2) *
            (n * d * (d - 1)) := by
    intro j hj
    have h :=
      mckayWormald_cleanAdjacentClass_ratio_hnum_of_selector_budget
        hd hscale (show j + 1 ≤ D by omega)
    simpa [idx, mckayWormaldFixedRectangleClassIndex,
      Nat.min_eq_left (show j + 1 ≤ D by omega)] using h
  have h :=
    mckayWormaldDSwitching_signedEndpoint_class_ratio_sum_lower
      (idx := idx) hdoublepred hdelta_pos hloop htriple hcard'
      hforward hres hnum
  have hleft :
      (∑ m ∈ Finset.range (D + 1),
        ∏ j ∈ Finset.range m,
          mckayWormaldDSwitching_cleanReverseEndpointSigned n d
            (idx (j + 1)).2.1.1) =
      ∑ m ∈ Finset.range (D + 1),
        ∏ j ∈ Finset.range m,
          mckayWormaldDSwitching_cleanReverseEndpointSigned n d (j + 1) := by
    apply Finset.sum_congr rfl
    intro m hm
    have hmle : m ≤ D := by
      have hlt := Finset.mem_range.mp hm
      omega
    apply Finset.prod_congr rfl
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have hjD : j + 1 ≤ D := by omega
    simp [idx, mckayWormaldFixedRectangleClassIndex,
      Nat.min_eq_left hjD]
  have hright :
      (∑ m ∈ Finset.range (D + 1),
        (Fintype.card
          (mckayWormaldConfigurationClass (idx m)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass (idx 0)) : ℝ)) =
      ∑ delta ∈ Finset.range (D + 1),
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ) := by
    apply Finset.sum_congr rfl
    intro m hm
    have hmle : m ≤ D := by
      have hlt := Finset.mem_range.mp hm
      omega
    simp [idx, mckayWormaldFixedRectangleClassIndex,
      Nat.min_eq_left hmle]
  rw [hleft, hright] at h
  exact h

set_option maxHeartbeats 2400000 in
/-- The same lower bound as
`mckayWormald_fixedRectangle_signedEndpoint_class_ratio_sum_lower`, with the paper-scale reverse
endpoint `mckayWormaldDSwitching_cleanReversePaperScaleEndpoint` in place of the signed one.  Its
nonnegativity follows from the same condition `10240 (D + d + 2) ≤ n`. -/
theorem mckayWormald_fixedRectangle_paperScaleEndpoint_class_ratio_sum_lower
    {n d L D T : ℕ}
    (hd : 4 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hcard : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT a b c)))
    (hscale : 10240 * (D + d + 2) ≤ n) :
    (∑ m ∈ Finset.range (D + 1),
      ∏ j ∈ Finset.range m,
        mckayWormaldDSwitching_cleanReversePaperScaleEndpoint
          (mckayWormaldFixedRectangleClassIndex hL hD hT 0 (j + 1) 0)) ≤
      ∑ delta ∈ Finset.range (D + 1),
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ) := by
  have hn : 0 < n := by omega
  let idx : ℕ → mckayWormaldClassIndex n d := fun j =>
    mckayWormaldFixedRectangleClassIndex hL hD hT 0 j 0
  let classMass : ℕ → ℝ := fun j =>
    (Fintype.card (mckayWormaldConfigurationClass (idx j)) : ℝ)
  let lower : ℕ → ℝ := fun j =>
    mckayWormaldDSwitching_cleanReversePaperScaleEndpoint (idx (j + 1))
  let upper : ℕ → ℝ := fun j => classMass (j + 1) / classMass j
  have hdoublepred : ∀ j < D,
      mckayWormaldClassIndexDoublePred (idx (j + 1)) = idx j := by
    intro j hj
    have hjle : j ≤ D := by omega
    have hj1le : j + 1 ≤ D := by omega
    dsimp [idx]
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldClassIndexDoublePred,
        mckayWormaldFixedRectangleClassIndex, hjle, hj1le]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldClassIndexDoublePred,
          mckayWormaldFixedRectangleClassIndex, hjle, hj1le]
      · apply Fin.ext
        simp [mckayWormaldClassIndexDoublePred,
          mckayWormaldFixedRectangleClassIndex, hjle, hj1le]
  have hdelta_pos : ∀ j < D, 0 < (idx (j + 1)).2.1.1 := by
    intro j hj
    dsimp [idx]
    simp [mckayWormaldFixedRectangleClassIndex,
      Nat.min_eq_left (show j + 1 ≤ D by omega)]
  have hloop : ∀ j ≤ D, (idx j).1.1 = 0 := by
    intro j hj
    simp [idx, mckayWormaldFixedRectangleClassIndex]
  have htriple : ∀ j ≤ D, (idx j).2.2.1 = 0 := by
    intro j hj
    simp [idx, mckayWormaldFixedRectangleClassIndex]
  have hcard' : ∀ j ≤ D,
      0 < classMass j := by
    intro j hj
    dsimp [classMass, idx]
    exact_mod_cast hcard 0 (by omega) j hj 0 (by omega)
  have hforward : ∀ j < D,
      0 < 4 * (idx (j + 1)).2.1.1 *
        (n * d - 4 * (idx (j + 1)).2.1.1) ^ 2 := by
    intro j hj
    have hdelta_n : 4 * (j + 1) < n := by omega
    have hnd : n ≤ n * d := Nat.le_mul_of_pos_right n (by omega)
    have hres : 4 * (j + 1) < n * d := lt_of_lt_of_le hdelta_n hnd
    have hdiff : 0 < n * d - 4 * (j + 1) := by omega
    dsimp [idx]
    simp [mckayWormaldFixedRectangleClassIndex,
      Nat.min_eq_left (show j + 1 ≤ D by omega)]
    positivity
  have hres : ∀ j < D, 4 * (idx (j + 1)).2.1.1 < n * d := by
    intro j hj
    have hdelta_n : 4 * (j + 1) < n := by omega
    have hnd : n ≤ n * d := Nat.le_mul_of_pos_right n (by omega)
    have hres' : 4 * (j + 1) < n * d := lt_of_lt_of_le hdelta_n hnd
    simpa [idx, mckayWormaldFixedRectangleClassIndex,
      Nat.min_eq_left (show j + 1 ≤ D by omega)] using hres'
  have hlower : ∀ j < D,
      lower j ≤ classMass (j + 1) / classMass j := by
    intro j hj
    have hstep :=
      mckayWormaldDSwitching_cleanAdjacentClass_ratio_ge_paperScale
        (idx (j + 1)) hn (by omega) (hdelta_pos j hj)
        (hloop (j + 1) (by omega)) (htriple (j + 1) (by omega))
        (by
          rw [hdoublepred j hj]
          exact_mod_cast hcard 0 (by omega) j (by omega) 0 (by omega))
        (hforward j hj) (hres j hj)
    rw [hdoublepred j hj] at hstep
    dsimp [lower, classMass]
    exact hstep
  have hlower_nonneg : ∀ j < D, 0 ≤ lower j := by
    intro j hj
    have hscale_j :
        10240 * ((idx (j + 1)).2.1.1 + d + 2) ≤ n := by
      dsimp [idx]
      simp [mckayWormaldFixedRectangleClassIndex,
        Nat.min_eq_left (show j + 1 ≤ D by omega)]
      omega
    have hstep :=
      mckayWormaldDSwitching_cleanReversePaperScaleEndpoint_nonneg_of_budget
        (idx (j + 1)) hd (hdelta_pos j hj) hscale_j (hres j hj)
    dsimp [lower]
    exact hstep
  have hupper : ∀ j < D,
      classMass (j + 1) / classMass j ≤ upper j := by
    intro j hj
    rfl
  have hupper_nonneg : ∀ j < D, 0 ≤ upper j := by
    intro j hj
    dsimp [upper]
    exact le_of_lt (div_pos (hcard' (j + 1) (by omega))
      (hcard' j (by omega)))
  have hchain : ∀ m ≤ D,
      (∏ j ∈ Finset.range m, lower j) ≤
        classMass m / classMass 0 := by
    intro m hm
    have hchain' :=
      mckayWormaldLSwitching_class_ratio_chain_bounds
        (ell := m) classMass lower upper
        (fun j hj => hcard' j (by omega))
        (fun j hj => by
          exact hlower j (by omega))
        (fun j hj => hupper j (by omega))
        (fun j hj => hlower_nonneg j (by omega))
        (fun j hj => hupper_nonneg j (by omega))
    exact hchain'.1
  have hleft :
      (∑ m ∈ Finset.range (D + 1),
        ∏ j ∈ Finset.range m, lower j) =
      ∑ m ∈ Finset.range (D + 1),
        ∏ j ∈ Finset.range m,
          mckayWormaldDSwitching_cleanReversePaperScaleEndpoint
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0 (j + 1) 0) := by
    apply Finset.sum_congr rfl
    intro m hm
    have hmle : m ≤ D := by
      have hlt := Finset.mem_range.mp hm
      omega
    apply Finset.prod_congr rfl
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have hjD : j + 1 ≤ D := by omega
    simp [lower, idx, mckayWormaldFixedRectangleClassIndex,
      Nat.min_eq_left hjD]
  have hright :
      (∑ m ∈ Finset.range (D + 1),
        classMass m / classMass 0) =
      ∑ delta ∈ Finset.range (D + 1),
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ) := by
    apply Finset.sum_congr rfl
    intro m hm
    have hmle : m ≤ D := by
      have hlt := Finset.mem_range.mp hm
      omega
    simp [classMass, idx, mckayWormaldFixedRectangleClassIndex,
      Nat.min_eq_left hmle]
  have hchain_sum :
      (∑ m ∈ Finset.range (D + 1),
        ∏ j ∈ Finset.range m, lower j) ≤
      ∑ m ∈ Finset.range (D + 1),
        classMass m / classMass 0 := by
    apply Finset.sum_le_sum
    intro m hm
    have hmle : m ≤ D := by
      have hlt := Finset.mem_range.mp hm
      omega
    exact hchain m hmle
  rw [← hleft, ← hright]
  exact hchain_sum

set_option maxHeartbeats 2400000 in
/-- The finite product bound of Equation (5): if each consecutive ratio
`|C_(0, j+1, 0)| / |C_(0, j, 0)|` is at most the quotient `U / D` of the upper `Y₄` endpoint by the
lower factorial endpoint, then the sum over `m ≤ D` of `|C_(0, m, 0)| / |C_(0,0,0)|` is at most the
sum of the prefix products of these quotients. -/
theorem mckayWormald_fixedRectangle_signedUpperEndpoint_class_ratio_sum_upper
    {n d L D T : ℕ}
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hcard : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT a b c)))
    (hupper : ∀ j < D,
      (Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT 0 (j + 1) 0)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 j 0)) : ℝ) ≤
        mckayWormaldDSwitching_cleanUpperY4Endpoint
          (mckayWormaldFixedRectangleClassIndex hL hD hT 0 (j + 1) 0) /
          mckayWormaldDSwitching_cleanLowerFactorialEndpoint
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0 (j + 1) 0)) :
    (∑ m ∈ Finset.range (D + 1),
      (Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT 0 m 0)) : ℝ) /
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)) ≤
      ∑ m ∈ Finset.range (D + 1),
        ∏ j ∈ Finset.range m,
          mckayWormaldDSwitching_cleanUpperY4Endpoint
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0 (j + 1) 0) /
          mckayWormaldDSwitching_cleanLowerFactorialEndpoint
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0 (j + 1) 0) := by
  let idx : ℕ → mckayWormaldClassIndex n d := fun j =>
    mckayWormaldFixedRectangleClassIndex hL hD hT 0 j 0
  let classMass : ℕ → ℝ := fun j =>
    (Fintype.card (mckayWormaldConfigurationClass (idx j)) : ℝ)
  let upper : ℕ → ℝ := fun j =>
    mckayWormaldDSwitching_cleanUpperY4Endpoint (idx (j + 1)) /
      mckayWormaldDSwitching_cleanLowerFactorialEndpoint (idx (j + 1))
  have hcard' : ∀ j ≤ D, 0 < classMass j := by
    intro j hj
    dsimp [classMass, idx]
    exact_mod_cast hcard 0 (by omega) j hj 0 (by omega)
  have hupper' : ∀ j < D,
      classMass (j + 1) / classMass j ≤ upper j := by
    intro j hj
    simpa [classMass, upper, idx] using hupper j hj
  have hupper_nonneg : ∀ j < D, 0 ≤ upper j := by
    intro j hj
    have hratio : 0 < classMass (j + 1) / classMass j :=
      div_pos (hcard' (j + 1) (by omega)) (hcard' j (by omega))
    exact (le_of_lt hratio).trans (hupper' j hj)
  have hchain : ∀ m ≤ D,
      classMass m / classMass 0 ≤
        ∏ j ∈ Finset.range m, upper j := by
    intro m hm
    have hchain' :=
      mckayWormaldLSwitching_class_ratio_chain_bounds
        (ell := m) classMass (fun _ => 0) upper
        (fun j hj => hcard' j (by omega))
        (fun j hj => by
          have hratio : 0 ≤ classMass (j + 1) / classMass j :=
            le_of_lt (div_pos (hcard' (j + 1) (by omega))
              (hcard' j (by omega)))
          exact hratio)
        (fun j hj => hupper' j (by omega))
        (fun _ _ => by norm_num)
        (fun j hj => hupper_nonneg j (by omega))
    exact hchain'.2
  apply Finset.sum_le_sum
  intro m hm
  have hmle : m ≤ D := by
    have hmem := Finset.mem_range.mp hm
    omega
  exact hchain m hmle

set_option maxHeartbeats 2400000 in
/-- The product of the first `m` quotients `U / D` (upper `Y₄` endpoint over lower factorial
endpoint), along a chain of loop-free classes with `delta = j + 1` at step `j`, equals the factorial
main term `((d - 1)² / 4)^m / m!` times the product of the normalized signed corrections
`(1 + c_U / (nd(d-1))²) / (1 + c_D / (4 (j + 1) (nd)²))`. -/
theorem mckayWormaldDSwitching_cleanUpperEndpoint_prefix_product_eq_factorial_mul_normalizedCorrection
    {n d m : ℕ} (hd : 4 ≤ d)
    (idx : ℕ → mckayWormaldClassIndex n d)
    (hcoord : ∀ j < m, (idx (j + 1)).2.1.1 = j + 1)
    (hloop : ∀ j < m, (idx (j + 1)).1.1 = 0)
    (hdelta : ∀ j < m, 0 < (idx (j + 1)).2.1.1)
    (hres : ∀ j < m, 4 * (idx (j + 1)).2.1.1 ≤ n * d)
    (hD : ∀ j < m,
      0 < mckayWormaldDSwitching_cleanLowerFactorialEndpoint
        (idx (j + 1))) :
    (∏ j ∈ Finset.range m,
      mckayWormaldDSwitching_cleanUpperY4Endpoint (idx (j + 1)) /
        mckayWormaldDSwitching_cleanLowerFactorialEndpoint (idx (j + 1))) =
      (((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ) *
        (∏ j ∈ Finset.range m,
          (1 + mckayWormaldDSwitching_cleanUpperY4FixedDeltaCorrection
              (idx (j + 1)) /
              ((((n * d : ℕ) : ℝ) * ((d : ℝ) - 1)) ^ 2)) /
            (1 + mckayWormaldDSwitching_cleanLowerFactorialFixedDeltaCorrection
              (idx (j + 1)) /
              (4 * ((j + 1 : ℕ) : ℝ) *
                (((n * d : ℕ) : ℝ)) ^ 2))) := by
  let a : ℝ := ((d : ℝ) - 1) ^ 2 / 4
  let f : ℕ → ℝ := fun j =>
    (1 + mckayWormaldDSwitching_cleanUpperY4FixedDeltaCorrection
        (idx (j + 1)) /
        ((((n * d : ℕ) : ℝ) * ((d : ℝ) - 1)) ^ 2)) /
      (1 + mckayWormaldDSwitching_cleanLowerFactorialFixedDeltaCorrection
        (idx (j + 1)) /
        (4 * ((j + 1 : ℕ) : ℝ) *
          (((n * d : ℕ) : ℝ)) ^ 2))
  have hfactor :
      (∏ j ∈ Finset.range m, a / ((j + 1 : ℕ) : ℝ) * f j) =
        a ^ m / (Nat.factorial m : ℝ) *
          ∏ j ∈ Finset.range m, f j :=
    mckayWormald_prod_const_div_succ_mul a f m
  have hpoint : ∀ j ∈ Finset.range m,
      mckayWormaldDSwitching_cleanUpperY4Endpoint (idx (j + 1)) /
          mckayWormaldDSwitching_cleanLowerFactorialEndpoint (idx (j + 1)) =
        a / ((j + 1 : ℕ) : ℝ) * f j := by
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have hnorm :=
      mckayWormaldDSwitching_cleanEndpoint_ratio_normalized_fixedDelta
        (idx (j + 1)) hd (hdelta j hjm) (hloop j hjm)
          (hres j hjm) (hD j hjm)
    have hcoordR : ((idx (j + 1)).2.1.1 : ℝ) =
        ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcoord j hjm
    have hnorm' :
        mckayWormaldDSwitching_cleanUpperY4Endpoint (idx (j + 1)) /
            mckayWormaldDSwitching_cleanLowerFactorialEndpoint (idx (j + 1)) *
            (4 * ((j + 1 : ℕ) : ℝ)) / ((d : ℝ) - 1) ^ 2 =
          f j := by
      simpa [f, hcoordR] using hnorm
    change mckayWormaldDSwitching_cleanUpperY4Endpoint (idx (j + 1)) /
          mckayWormaldDSwitching_cleanLowerFactorialEndpoint (idx (j + 1)) =
        a / ((j + 1 : ℕ) : ℝ) * f j
    rw [← hnorm']
    dsimp [a]
    field_simp [ne_of_gt (show (0 : ℝ) < ((d : ℝ) - 1) by
      have hd1 : (1 : ℝ) < (d : ℝ) := by
        exact_mod_cast (show 1 < d by omega)
      linarith),
      ne_of_gt (show (0 : ℝ) < ((j + 1 : ℕ) : ℝ) by positivity)]
  calc
    (∏ j ∈ Finset.range m,
        mckayWormaldDSwitching_cleanUpperY4Endpoint (idx (j + 1)) /
          mckayWormaldDSwitching_cleanLowerFactorialEndpoint (idx (j + 1))) =
        ∏ j ∈ Finset.range m, a / ((j + 1 : ℕ) : ℝ) * f j := by
      apply Finset.prod_congr rfl
      intro j hj
      exact hpoint j hj
    _ = a ^ m / (Nat.factorial m : ℝ) *
          ∏ j ∈ Finset.range m, f j := hfactor
    _ = _ := by rfl

set_option maxHeartbeats 2400000 in
/-- For degrees with `4 ≤ d`, `nd` even and `d = o(√n)`, eventually in `n` the classes of the
cutoff rectangle (`ell ≤ N₁`, `delta ≤ N₂`, `t ≤ N₃`) are nonempty and the upper bound of
`mckayWormald_fixedRectangle_signedUpperEndpoint_class_ratio_sum_upper` holds there: the sum over
`m ≤ N₂` of `|C_(0, m, 0)| / |C_(0,0,0)|` is at most the sum of the prefix products of the
quotients `U / D`. -/
theorem mckayWormaldSelectors_eventually_fixedRectangle_signedUpperEndpoint_class_ratio_sum_upper
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∃ hL : mckayWormaldN1 n (d n) <
          Fintype.card (Fin n × Fin (d n)) + 1,
      ∃ hD : mckayWormaldN2 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
      ∃ hT : mckayWormaldN3 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
        (∀ a ≤ mckayWormaldN1 n (d n),
          ∀ b ≤ mckayWormaldN2 n (d n),
          ∀ c ≤ mckayWormaldN3 n (d n),
            0 < Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT a b c))) ∧
        ((∑ m ∈ Finset.range (mckayWormaldN2 n (d n) + 1),
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT 0 m 0)) : ℝ) /
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)) ≤
          ∑ m ∈ Finset.range (mckayWormaldN2 n (d n) + 1),
            ∏ j ∈ Finset.range m,
              mckayWormaldDSwitching_cleanUpperY4Endpoint
                (mckayWormaldFixedRectangleClassIndex hL hD hT 0 (j + 1) 0) /
              mckayWormaldDSwitching_cleanLowerFactorialEndpoint
                (mckayWormaldFixedRectangleClassIndex hL hD hT 0 (j + 1) 0)) := by
  have hrect :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  have hpoint :=
    mckayWormaldSelectors_eventually_cleanAdjacentClass_ratio_le_lowerFactorialEndpoint_sharpY4_signed
      d hd hpar hdegree
  filter_upwards [hrect, hpoint] with n hrect hpoint
  rcases hrect with ⟨hL, hD, hT, hclasses⟩
  refine ⟨hL, hD, hT, hclasses, ?_⟩
  apply mckayWormald_fixedRectangle_signedUpperEndpoint_class_ratio_sum_upper
    hL hD hT hclasses
  intro j hj
  let i : mckayWormaldClassIndex n (d n) :=
    mckayWormaldFixedRectangleClassIndex hL hD hT 0 (j + 1) 0
  have hi : (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) := by
    dsimp [i, mckayWormaldFixedRectangleClassIndex]
    exact Nat.min_le_right _ _
  have hpos : 0 < (i.2.1.1 : ℕ) := by
    dsimp [i, mckayWormaldFixedRectangleClassIndex]
    rw [Nat.min_eq_left (by omega)]
    omega
  have hiell : (i.1.1 : ℕ) = 0 := by
    dsimp [i]
    simp [mckayWormaldFixedRectangleClassIndex]
  have hit : (i.2.2.1 : ℕ) = 0 := by
    dsimp [i]
    simp [mckayWormaldFixedRectangleClassIndex]
  have hpoint_i := hpoint i hi hpos hiell hit
  dsimp only at hpoint_i
  have hdoublepred :
      mckayWormaldClassIndexDoublePred i =
        mckayWormaldFixedRectangleClassIndex hL hD hT 0 j 0 := by
    apply Prod.ext
    · apply Fin.ext
      simp [i, mckayWormaldClassIndexDoublePred,
        mckayWormaldFixedRectangleClassIndex,
        Nat.min_eq_left (show j + 1 ≤ mckayWormaldN2 n (d n) by omega),
        Nat.min_eq_left (show j ≤ mckayWormaldN2 n (d n) by omega)]
    · apply Prod.ext
      · apply Fin.ext
        simp [i, mckayWormaldClassIndexDoublePred,
          mckayWormaldFixedRectangleClassIndex,
          Nat.min_eq_left (show j + 1 ≤ mckayWormaldN2 n (d n) by omega),
          Nat.min_eq_left (show j ≤ mckayWormaldN2 n (d n) by omega)]
      · apply Fin.ext
        simp [i, mckayWormaldClassIndexDoublePred,
          mckayWormaldFixedRectangleClassIndex,
          Nat.min_eq_left (show j + 1 ≤ mckayWormaldN2 n (d n) by omega),
          Nat.min_eq_left (show j ≤ mckayWormaldN2 n (d n) by omega)]
  rw [hdoublepred] at hpoint_i
  simpa [i] using hpoint_i

/-- Under the same degree conditions, eventually in `n` the classes of the cutoff rectangle are
nonempty and the sum over `m ≤ N₂` of `|C_(0, m, 0)| / |C_(0,0,0)|` is at most the sum of the prefix
products of the signed `Y₂ ∪ Y₃ ∪ Y₄` ratio endpoints. -/
theorem mckayWormaldSelectors_eventually_fixedRectangle_signedY234Endpoint_class_ratio_sum_upper
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∃ hL : mckayWormaldN1 n (d n) <
          Fintype.card (Fin n × Fin (d n)) + 1,
      ∃ hD : mckayWormaldN2 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
      ∃ hT : mckayWormaldN3 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
        (∀ a ≤ mckayWormaldN1 n (d n),
          ∀ b ≤ mckayWormaldN2 n (d n),
          ∀ c ≤ mckayWormaldN3 n (d n),
            0 < Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT a b c))) ∧
        ((∑ m ∈ Finset.range (mckayWormaldN2 n (d n) + 1),
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT 0 m 0)) : ℝ) /
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)) ≤
          ∑ m ∈ Finset.range (mckayWormaldN2 n (d n) + 1),
            ∏ j ∈ Finset.range m,
              mckayWormaldDSwitching_cleanReverseY234RatioEndpoint
                (mckayWormaldFixedRectangleClassIndex hL hD hT 0 (j + 1) 0)) := by
  have hrect :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  have hpoint :=
    mckayWormaldSelectors_eventually_cleanAdjacentClass_ratio_le_reverseY234_signedEndpoint
      d hd hpar hdegree
  filter_upwards [hrect, hpoint] with n hrect hpoint
  rcases hrect with ⟨hL, hD, hT, hclasses⟩
  refine ⟨hL, hD, hT, hclasses, ?_⟩
  apply mckayWormald_fixedRectangle_signedY234Endpoint_class_ratio_sum_upper
    hL hD hT hclasses
  intro j hj
  let i : mckayWormaldClassIndex n (d n) :=
    mckayWormaldFixedRectangleClassIndex hL hD hT 0 (j + 1) 0
  have hi : (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) := by
    dsimp [i, mckayWormaldFixedRectangleClassIndex]
    exact Nat.min_le_right _ _
  have hpos : 0 < (i.2.1.1 : ℕ) := by
    dsimp [i, mckayWormaldFixedRectangleClassIndex]
    rw [Nat.min_eq_left (by omega)]
    omega
  have hiell : (i.1.1 : ℕ) = 0 := by
    dsimp [i]
    simp [mckayWormaldFixedRectangleClassIndex]
  have hit : (i.2.2.1 : ℕ) = 0 := by
    dsimp [i]
    simp [mckayWormaldFixedRectangleClassIndex]
  have hpoint_i := hpoint i hi hpos hiell hit
  dsimp only at hpoint_i
  have hdoublepred :
      mckayWormaldClassIndexDoublePred i =
        mckayWormaldFixedRectangleClassIndex hL hD hT 0 j 0 := by
    apply Prod.ext
    · apply Fin.ext
      simp [i, mckayWormaldClassIndexDoublePred,
        mckayWormaldFixedRectangleClassIndex,
        Nat.min_eq_left (show j + 1 ≤ mckayWormaldN2 n (d n) by omega),
        Nat.min_eq_left (show j ≤ mckayWormaldN2 n (d n) by omega)]
    · apply Prod.ext
      · apply Fin.ext
        simp [i, mckayWormaldClassIndexDoublePred,
          mckayWormaldFixedRectangleClassIndex,
          Nat.min_eq_left (show j + 1 ≤ mckayWormaldN2 n (d n) by omega),
          Nat.min_eq_left (show j ≤ mckayWormaldN2 n (d n) by omega)]
      · apply Fin.ext
        simp [i, mckayWormaldClassIndexDoublePred,
          mckayWormaldFixedRectangleClassIndex,
          Nat.min_eq_left (show j + 1 ≤ mckayWormaldN2 n (d n) by omega),
          Nat.min_eq_left (show j ≤ mckayWormaldN2 n (d n) by omega)]
  rw [hdoublepred] at hpoint_i
  change
    (Fintype.card
      (mckayWormaldConfigurationClass i) : ℝ) /
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0 j 0)) : ℝ) ≤
      mckayWormaldDSwitching_cleanReverseY234RatioEndpoint i at hpoint_i
  simpa only [i] using hpoint_i

set_option maxHeartbeats 2400000 in
/-- Under the same degree conditions, eventually in `n` the classes of the cutoff rectangle are
nonempty and the lower bound of `mckayWormald_fixedRectangle_signedEndpoint_class_ratio_sum_lower`
holds there; its condition `10240 (N₂ + d + 2) ≤ n` holds eventually by
`mckayWormaldSelectors_eventually_full_budget_scale`. -/
theorem mckayWormaldSelectors_eventually_fixedRectangle_signedEndpoint_class_ratio_sum_lower
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∃ hL : mckayWormaldN1 n (d n) <
          Fintype.card (Fin n × Fin (d n)) + 1,
      ∃ hD : mckayWormaldN2 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
      ∃ hT : mckayWormaldN3 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
        (∀ a ≤ mckayWormaldN1 n (d n),
          ∀ b ≤ mckayWormaldN2 n (d n),
          ∀ c ≤ mckayWormaldN3 n (d n),
            0 < Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT a b c))) ∧
        ((∑ m ∈ Finset.range (mckayWormaldN2 n (d n) + 1),
            ∏ j ∈ Finset.range m,
              mckayWormaldDSwitching_cleanReverseEndpointSigned n (d n) (j + 1)) ≤
          ∑ delta ∈ Finset.range (mckayWormaldN2 n (d n) + 1),
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ) /
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)) := by
  have hrect :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  have hscale :=
    mckayWormaldSelectors_eventually_full_budget_scale d hd hdegree
  filter_upwards [hrect, hscale, hd] with n hrect hscale hdn
  rcases hrect with ⟨hL, hD, hT, hclasses⟩
  refine ⟨hL, hD, hT, hclasses, ?_⟩
  exact mckayWormald_fixedRectangle_signedEndpoint_class_ratio_sum_lower
    hdn hL hD hT hclasses hscale

set_option maxHeartbeats 2400000 in
/-- Under the same degree conditions, eventually in `n` the classes of the cutoff rectangle are
nonempty and the lower bound of
`mckayWormald_fixedRectangle_paperScaleEndpoint_class_ratio_sum_lower` holds there.  This is the
outer `delta` lower bound used for Equation (5), with the normalized reverse bracket of Lemma 4.4
as the endpoint. -/
theorem mckayWormaldSelectors_eventually_fixedRectangle_paperScaleEndpoint_class_ratio_sum_lower
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∃ hL : mckayWormaldN1 n (d n) <
          Fintype.card (Fin n × Fin (d n)) + 1,
      ∃ hD : mckayWormaldN2 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
      ∃ hT : mckayWormaldN3 n (d n) <
          Fintype.card (Fin n × Fin n) + 1,
        (∀ a ≤ mckayWormaldN1 n (d n),
          ∀ b ≤ mckayWormaldN2 n (d n),
          ∀ c ≤ mckayWormaldN3 n (d n),
            0 < Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT a b c))) ∧
        ((∑ m ∈ Finset.range (mckayWormaldN2 n (d n) + 1),
            ∏ j ∈ Finset.range m,
              mckayWormaldDSwitching_cleanReversePaperScaleEndpoint
                (mckayWormaldFixedRectangleClassIndex hL hD hT 0 (j + 1) 0)) ≤
          ∑ delta ∈ Finset.range (mckayWormaldN2 n (d n) + 1),
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ) /
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)) := by
  have hrect :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  have hscale :=
    mckayWormaldSelectors_eventually_full_budget_scale d hd hdegree
  filter_upwards [hrect, hscale, hd] with n hrect hscale hdn
  rcases hrect with ⟨hL, hD, hT, hclasses⟩
  refine ⟨hL, hD, hT, hclasses, ?_⟩
  exact mckayWormald_fixedRectangle_paperScaleEndpoint_class_ratio_sum_lower
    hdn hL hD hT hclasses hscale

set_option maxHeartbeats 2400000 in
/-- Two-sided estimate for the whole rectangle: if for every `delta ≤ D` the inner sum of
`|C_(ell, delta, t)| / |C_(0, delta, 0)|` lies in `[lower, upper]` (the Equation (4) bounds, with
`0 ≤ lower, upper`), and the outer sum of `|C_(0, delta, 0)| / |C_(0,0,0)|` lies in
`[deltaLower, deltaUpper]`, then the total sum of `|C_(ell, delta, t)| / |C_(0,0,0)|` lies in
`[lower · deltaLower, upper · deltaUpper]`. -/
theorem mckayWormald_fixedRectangle_class_ratio_sum_sandwich
    {n d L D T : ℕ}
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hcard : ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT a b c)))
    (lower upper deltaLower deltaUpper : ℝ)
    (hlower_nonneg : 0 ≤ lower)
    (hupper_nonneg : 0 ≤ upper)
    (hinner_lower : ∀ delta ≤ D,
      lower ≤
        ∑ ell ∈ Finset.range (L + 1),
          ∑ t ∈ Finset.range (T + 1),
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ))
    (hinner_upper : ∀ delta ≤ D,
        (∑ ell ∈ Finset.range (L + 1),
          ∑ t ∈ Finset.range (T + 1),
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ)) ≤ upper)
    (hdelta_lower : deltaLower ≤
      ∑ delta ∈ Finset.range (D + 1),
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ))
    (hdelta_upper :
      (∑ delta ∈ Finset.range (D + 1),
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldFixedRectangleClassIndex hL hD hT 0 delta 0)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)) ≤ deltaUpper) :
    lower * deltaLower ≤
        (∑ delta ∈ Finset.range (D + 1),
          ∑ ell ∈ Finset.range (L + 1),
            ∑ t ∈ Finset.range (T + 1),
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
                (Fintype.card
                  (mckayWormaldConfigurationClass
                    (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)) ∧
      (∑ delta ∈ Finset.range (D + 1),
          ∑ ell ∈ Finset.range (L + 1),
            ∑ t ∈ Finset.range (T + 1),
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ) /
                (Fintype.card
                  (mckayWormaldConfigurationClass
                    (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)) : ℝ)) ≤
        upper * deltaUpper := by
  let card : ℕ → ℕ → ℕ → ℝ := fun ell delta t =>
    (Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta t)) : ℝ)
  let inner : ℕ → ℝ := fun delta =>
    ∑ ell ∈ Finset.range (L + 1),
      ∑ t ∈ Finset.range (T + 1), card ell delta t / card 0 delta 0
  let deltaMass : ℕ → ℝ := fun delta => card 0 delta 0 / card 0 0 0
  let total : ℝ :=
    ∑ delta ∈ Finset.range (D + 1),
      ∑ ell ∈ Finset.range (L + 1),
        ∑ t ∈ Finset.range (T + 1), card ell delta t / card 0 0 0
  have hfactor : total =
      ∑ delta ∈ Finset.range (D + 1), inner delta * deltaMass delta := by
    dsimp [total, inner, deltaMass, card]
    exact mckayWormald_fixedRectangle_delta_factorization hL hD hT hcard
  have hdeltaMass_nonneg : ∀ delta ≤ D, 0 ≤ deltaMass delta := by
    intro delta hdelta
    dsimp [deltaMass]
    exact div_nonneg (by positivity) (by positivity)
  have hdelta_lower' : deltaLower ≤
      ∑ delta ∈ Finset.range (D + 1), deltaMass delta := by
    exact hdelta_lower
  have hdelta_upper' :
      (∑ delta ∈ Finset.range (D + 1), deltaMass delta) ≤ deltaUpper := by
    exact hdelta_upper
  have htotal_lower : lower * deltaLower ≤ total := by
    rw [hfactor]
    calc
      lower * deltaLower ≤
          lower * (∑ delta ∈ Finset.range (D + 1), deltaMass delta) :=
        mul_le_mul_of_nonneg_left hdelta_lower' hlower_nonneg
      _ = ∑ delta ∈ Finset.range (D + 1), lower * deltaMass delta := by
        rw [Finset.mul_sum]
      _ ≤ ∑ delta ∈ Finset.range (D + 1), inner delta * deltaMass delta := by
        apply Finset.sum_le_sum
        intro delta hdelta_mem
        have hdelta_le : delta ≤ D := by
          have hdelta_lt := Finset.mem_range.mp hdelta_mem
          omega
        exact mul_le_mul_of_nonneg_right
          (hinner_lower delta hdelta_le) (hdeltaMass_nonneg delta hdelta_le)
  have htotal_upper : total ≤ upper * deltaUpper := by
    rw [hfactor]
    calc
      (∑ delta ∈ Finset.range (D + 1), inner delta * deltaMass delta) ≤
          ∑ delta ∈ Finset.range (D + 1), upper * deltaMass delta := by
        apply Finset.sum_le_sum
        intro delta hdelta_mem
        have hdelta_le : delta ≤ D := by
          have hdelta_lt := Finset.mem_range.mp hdelta_mem
          omega
        exact mul_le_mul_of_nonneg_right
          (hinner_upper delta hdelta_le) (hdeltaMass_nonneg delta hdelta_le)
      _ = upper * (∑ delta ∈ Finset.range (D + 1), deltaMass delta) := by
        rw [Finset.mul_sum]
      _ ≤ upper * deltaUpper :=
        mul_le_mul_of_nonneg_left hdelta_upper' hupper_nonneg
  constructor
  · exact htotal_lower
  · exact htotal_upper

end
end
end Games.FeigeKilian
