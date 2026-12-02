import UniqueGames.LongCode.OuterLabels

/-!
# Averaging from global to local long-code acceptance

Elementary averaging lemmas for the long-code composition theorem. For `0 ≤ ρ ≤ 1` every cloud
acceptance is at most `1` (`longCodeCloudAcceptance_le_one`); so if `B < 1`, `δ ≥ 0` and the
average cloud acceptance over left vertices exceeds `B + 2 * δ`, then at least a `δ / (1 - B)`
fraction of left vertices have local acceptance above `B + δ`
(`good_cloud_set_large_of_verifierAcceptance_gt`).
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

theorem longCodeCoordKernel_nonneg_of_unitInterval
    {q : ℕ} [NeZero q] {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (x y : LongCodeValue q) :
    0 ≤ longCodeCoordKernel (q := q) ρ x y := by
  rcases hρ with ⟨hρ0, hρ1⟩
  by_cases hxy : y = x
  · have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
    have hrest : 0 ≤ (1 - ρ) / (q : ℝ) := by
      exact div_nonneg (sub_nonneg.mpr hρ1) (le_of_lt hq)
    simp [longCodeCoordKernel, hxy]
    linarith
  · have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
    simp [longCodeCoordKernel, hxy]
    exact div_nonneg (sub_nonneg.mpr hρ1) (le_of_lt hq)

theorem longCodeKernel_nonneg_of_unitInterval
    {q R : ℕ} [NeZero q] {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (x y : LongCodePoint q R) :
    0 ≤ longCodeKernel (q := q) (R := R) ρ x y := by
  unfold longCodeKernel
  refine Finset.prod_nonneg ?_
  intro i hi
  exact longCodeCoordKernel_nonneg_of_unitInterval hρ (x i) (y i)

/-- The local cloud acceptance at a left vertex `u`: the sum over values `a` of the noise
stability `⟨1_{F_u = a}, T_ρ 1_{F_u = a}⟩` of the fiber indicators of the cloud of `u`. -/
def longCodeCloudAcceptance
    {q R D : ℕ} [NeZero q] (G : LongCodeOuter R D)
    (ρ : ℝ) (F : LongCodeProofFamily (q := q) G) (u : G.U) : ℝ :=
  ∑ a : LongCodeValue q,
    longCodeInner (q := q) (R := R)
      (longCodeCloudFiber (q := q) G F u a)
      (longCodeNoise (q := q) (R := R) ρ
        (longCodeCloudFiber (q := q) G F u a))

theorem longCodeCloudFiber_le_one
    {q R D : ℕ} [NeZero q] [NeZero D] (G : LongCodeOuter R D)
    (F : LongCodeProofFamily (q := q) G)
    (u : G.U) (a : LongCodeValue q) (x : LongCodePoint q R) :
    longCodeCloudFiber (q := q) G F u a x ≤ 1 := by
  have hle :
      longCodeCloudFiber (q := q) G F u a x
        ≤
      ∑ b : LongCodeValue q, longCodeCloudFiber (q := q) G F u b x := by
    exact Finset.single_le_sum
      (fun b hb => longCodeCloudFiber_nonneg (q := q) (G := G) (F := F) (u := u) (a := b) x)
      (Finset.mem_univ a)
  rw [sum_longCodeCloudFiber_eq_one (q := q) (G := G) (F := F) (u := u) (x := x)] at hle
  exact hle

theorem sum_longCodeCloudFiber_mul_le_one
    {q R D : ℕ} [NeZero q] [NeZero D] (G : LongCodeOuter R D)
    (F : LongCodeProofFamily (q := q) G)
    (u : G.U) (x y : LongCodePoint q R) :
    ∑ a : LongCodeValue q,
      longCodeCloudFiber (q := q) G F u a x * longCodeCloudFiber (q := q) G F u a y
      ≤
    1 := by
  calc
    ∑ a : LongCodeValue q,
        longCodeCloudFiber (q := q) G F u a x * longCodeCloudFiber (q := q) G F u a y
      ≤
    ∑ a : LongCodeValue q,
        longCodeCloudFiber (q := q) G F u a x * 1 := by
          refine Finset.sum_le_sum ?_
          intro a ha
          exact mul_le_mul_of_nonneg_left
            (longCodeCloudFiber_le_one (q := q) (G := G) (F := F) (u := u) (a := a) y)
            (longCodeCloudFiber_nonneg (q := q) (G := G) (F := F) (u := u) (a := a) x)
    _ = 1 := by
          simp [sum_longCodeCloudFiber_eq_one (q := q) (G := G) (F := F) (u := u) (x := x)]

theorem longCodeCloudAcceptance_le_one
    {q R D : ℕ} [NeZero q] [NeZero D] (G : LongCodeOuter R D)
    (ρ : ℝ) (F : LongCodeProofFamily (q := q) G) (u : G.U)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    longCodeCloudAcceptance (q := q) G ρ F u ≤ 1 := by
  unfold longCodeCloudAcceptance longCodeNoise
  calc
    ∑ a : LongCodeValue q,
        longCodeInner (q := q) (R := R)
          (longCodeCloudFiber (q := q) G F u a)
          (fun x =>
            ∑ y : LongCodePoint q R,
              longCodeKernel (q := q) (R := R) ρ x y *
                longCodeCloudFiber (q := q) G F u a y)
      =
    Probability.avg (fun x : LongCodePoint q R =>
      ∑ a : LongCodeValue q,
        longCodeCloudFiber (q := q) G F u a x *
          ∑ y : LongCodePoint q R,
            longCodeKernel (q := q) (R := R) ρ x y *
              longCodeCloudFiber (q := q) G F u a y) := by
        simpa [longCodeInner] using
          (sum_avg_eq_avg_sum
            (f := fun a (x : LongCodePoint q R) =>
              longCodeCloudFiber (q := q) G F u a x *
                ∑ y : LongCodePoint q R,
                  longCodeKernel (q := q) (R := R) ρ x y *
                    longCodeCloudFiber (q := q) G F u a y))
    _ =
      Probability.avg (fun x : LongCodePoint q R =>
        ∑ y : LongCodePoint q R,
          longCodeKernel (q := q) (R := R) ρ x y *
            ∑ a : LongCodeValue q,
              longCodeCloudFiber (q := q) G F u a x *
                longCodeCloudFiber (q := q) G F u a y) := by
          apply avg_congr
          intro x
          have hswap :
              ∑ a : LongCodeValue q,
                  longCodeCloudFiber (q := q) G F u a x *
                    ∑ y : LongCodePoint q R,
                      longCodeKernel (q := q) (R := R) ρ x y *
                        longCodeCloudFiber (q := q) G F u a y
                =
              ∑ y : LongCodePoint q R,
                longCodeKernel (q := q) (R := R) ρ x y *
                  ∑ a : LongCodeValue q,
                    longCodeCloudFiber (q := q) G F u a x *
                      longCodeCloudFiber (q := q) G F u a y := by
                calc
                  ∑ a : LongCodeValue q,
                      longCodeCloudFiber (q := q) G F u a x *
                        ∑ y : LongCodePoint q R,
                          longCodeKernel (q := q) (R := R) ρ x y *
                            longCodeCloudFiber (q := q) G F u a y
                    =
                  ∑ a : LongCodeValue q,
                      ∑ y : LongCodePoint q R,
                        longCodeCloudFiber (q := q) G F u a x *
                          (longCodeKernel (q := q) (R := R) ρ x y *
                            longCodeCloudFiber (q := q) G F u a y) := by
                          refine Finset.sum_congr rfl ?_
                          intro a ha
                          rw [Finset.mul_sum]
                  _ =
                    ∑ a : LongCodeValue q,
                        ∑ y : LongCodePoint q R,
                          longCodeKernel (q := q) (R := R) ρ x y *
                            (longCodeCloudFiber (q := q) G F u a x *
                              longCodeCloudFiber (q := q) G F u a y) := by
                            refine Finset.sum_congr rfl ?_
                            intro a ha
                            refine Finset.sum_congr rfl ?_
                            intro y hy
                            ring
                  _ =
                    ∑ y : LongCodePoint q R,
                      ∑ a : LongCodeValue q,
                        longCodeKernel (q := q) (R := R) ρ x y *
                          (longCodeCloudFiber (q := q) G F u a x *
                            longCodeCloudFiber (q := q) G F u a y) := by
                            rw [Finset.sum_comm]
                  _ =
                    ∑ y : LongCodePoint q R,
                      longCodeKernel (q := q) (R := R) ρ x y *
                        ∑ a : LongCodeValue q,
                          longCodeCloudFiber (q := q) G F u a x *
                            longCodeCloudFiber (q := q) G F u a y := by
                            refine Finset.sum_congr rfl ?_
                            intro y hy
                            rw [← Finset.mul_sum]
          exact hswap
    _ ≤ Probability.avg (fun x : LongCodePoint q R =>
      ∑ y : LongCodePoint q R,
        longCodeKernel (q := q) (R := R) ρ x y * 1) := by
          unfold Probability.avg
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          refine Finset.sum_le_sum ?_
          intro x hx
          refine Finset.sum_le_sum ?_
          intro y hy
          exact mul_le_mul_of_nonneg_left
            (sum_longCodeCloudFiber_mul_le_one (q := q) (G := G) (F := F) (u := u) x y)
            (longCodeKernel_nonneg_of_unitInterval hρ x y)
    _ = 1 := by
          calc
            Probability.avg (fun x : LongCodePoint q R =>
              ∑ y : LongCodePoint q R, longCodeKernel (q := q) (R := R) ρ x y * 1)
                = Probability.avg (fun _ : LongCodePoint q R => (1 : ℝ)) := by
                    apply avg_congr
                    intro x
                    simp [sum_longCodeKernel_eq_one]
            _ = 1 := by
                    simpa using (avg_const (α := LongCodePoint q R) (c := (1 : ℝ)))

/-- Markov-type averaging: if `A ≤ 1` pointwise and `avg A > B + 2 * δ` with `B < 1`, `δ ≥ 0`,
then the set `{x | A x > B + δ}` has density at least `δ / (1 - B)`. -/
theorem avg_gt_baseline_add_two_delta_imp_good_set_large
    {α : Type*} [Fintype α] [Nonempty α] (A : α → ℝ) (B δ : ℝ)
    (hB : B < 1) (hδ : 0 ≤ δ) (hA_le : ∀ x, A x ≤ 1)
    (hacc : B + 2 * δ < Probability.avg A) :
    δ / (1 - B)
      ≤
    Probability.avg (fun x : α => if B + δ < A x then (1 : ℝ) else 0) := by
  let good : α → Prop := fun x => B + δ < A x
  let μ : ℝ := Probability.avg (fun x : α => if good x then (1 : ℝ) else 0)
  have hupper_pointwise :
      ∀ x : α, A x ≤ (B + δ) + (1 - (B + δ)) * (if good x then (1 : ℝ) else 0) := by
    intro x
    by_cases hx : good x
    · simp [good, hx]
      exact hA_le x
    · have hAx : A x ≤ B + δ := by
        simp [good, not_lt] at hx
        exact hx
      simp [hx]
      exact hAx
  have hupper :
      Probability.avg A ≤ (B + δ) + (1 - (B + δ)) * μ := by
    calc
      Probability.avg A
          ≤ Probability.avg (fun x : α => (B + δ) + (1 - (B + δ)) * (if good x then (1 : ℝ) else 0)) := by
            unfold Probability.avg
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            refine Finset.sum_le_sum ?_
            intro x hx
            exact hupper_pointwise x
      _ = (B + δ) + (1 - (B + δ)) * μ := by
            unfold μ
            calc
              Probability.avg (fun x : α => (B + δ) + (1 - (B + δ)) * (if good x then (1 : ℝ) else 0))
                  =
                Probability.avg (fun _ : α => (B + δ : ℝ)) +
                  Probability.avg (fun x : α => (1 - (B + δ)) * (if good x then (1 : ℝ) else 0)) := by
                    unfold Probability.avg
                    rw [Finset.sum_add_distrib]
                    ring
              _ = (B + δ) +
                  Probability.avg (fun x : α => (1 - (B + δ)) * (if good x then (1 : ℝ) else 0)) := by
                    simpa using congrArg
                      (fun t => t + Probability.avg (fun x : α => (1 - (B + δ)) * (if good x then (1 : ℝ) else 0)))
                      (avg_const (α := α) (c := (B + δ : ℝ)))
              _ = (B + δ) + (1 - (B + δ)) * μ := by
                    unfold μ Probability.avg
                    have hsum :
                        ∑ x : α, (1 - (B + δ)) * (if good x then (1 : ℝ) else 0)
                          =
                        (1 - (B + δ)) *
                          ∑ x : α, (if good x then (1 : ℝ) else 0) := by
                            simpa using
                              (Finset.mul_sum
                                (s := Finset.univ)
                                (f := fun x : α => if good x then (1 : ℝ) else 0)
                                (a := 1 - (B + δ))).symm
                    rw [hsum]
                    ring
  have hden : 0 < 1 - B := by linarith
  by_contra hμ
  have hμ_lt : μ < δ / (1 - B) := by
    linarith
  have hμ_nonneg : 0 ≤ μ := by
    exact Probability.avg_nonneg (fun x => by split_ifs <;> positivity)
  have hfactor_le : 1 - (B + δ) ≤ 1 - B := by linarith
  have hstrict : (1 - B) * μ < δ := by
    have hmul := mul_lt_mul_of_pos_left hμ_lt hden
    have hcancel : (1 - B) * (δ / (1 - B)) = δ := by
      field_simp [ne_of_gt hden]
    linarith
  have hstep : (1 - (B + δ)) * μ < δ := by
    have hle : (1 - (B + δ)) * μ ≤ (1 - B) * μ := by
      exact mul_le_mul_of_nonneg_right hfactor_le hμ_nonneg
    linarith
  have hfinal : Probability.avg A < B + 2 * δ := by
    calc
      Probability.avg A ≤ (B + δ) + (1 - (B + δ)) * μ := hupper
      _ < (B + δ) + δ := by linarith
      _ = B + 2 * δ := by ring
  linarith

/-- If the long-code verifier accepts with probability above `B + 2 * δ` (with `0 ≤ ρ ≤ 1`,
`B < 1`, `δ ≥ 0`), then at least a `δ / (1 - B)` fraction of left vertices `u` have cloud
acceptance above `B + δ`. -/
theorem good_cloud_set_large_of_verifierAcceptance_gt
    {q R D : ℕ} [NeZero q] [NeZero D] (G : LongCodeOuter R D) [Nonempty G.U]
    (ρ : ℝ) (F : LongCodeProofFamily (q := q) G) (B δ : ℝ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hB : B < 1) (hδ : 0 ≤ δ)
    (hacc :
      B + 2 * δ < longCodeVerifierAcceptance (q := q) G ρ F) :
    δ / (1 - B)
      ≤
    Probability.avg (fun u : G.U =>
      if B + δ < longCodeCloudAcceptance (q := q) G ρ F u then (1 : ℝ) else 0) := by
  have hacc' :
      B + 2 * δ < Probability.avg (longCodeCloudAcceptance (q := q) G ρ F) := by
    change B + 2 * δ <
      Probability.avg (fun u : G.U =>
        ∑ a : LongCodeValue q,
          longCodeInner (q := q) (R := R)
            (longCodeCloudFiber (q := q) G F u a)
            (longCodeNoise (q := q) (R := R) ρ
              (longCodeCloudFiber (q := q) G F u a)))
    rw [← longCodeVerifierAcceptance_eq_cloud (q := q) (G := G) (ρ := ρ) (F := F)]
    exact hacc
  exact avg_gt_baseline_add_two_delta_imp_good_set_large
    (A := longCodeCloudAcceptance (q := q) G ρ F)
    (B := B) (δ := δ) hB hδ
    (hA_le := fun u =>
      longCodeCloudAcceptance_le_one (q := q) (G := G) (ρ := ρ) (F := F) (u := u) hρ)
    hacc'

end

end
end UniqueGames
