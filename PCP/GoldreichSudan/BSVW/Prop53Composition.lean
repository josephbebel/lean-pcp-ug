import PCP.GoldreichSudan.BSVW.BinaryCategorywise
import PCP.GoldreichSudan.InnerVerifier.QuantitativeProp53
import PCP.GoldreichSudan.InnerVerifier.BalancedProp53

/-!
# Proposition 5.3 composition for the binary BSVW code

This file composes the binary augmented low-degree code of Ben-Sasson, Sudan, Vadhan and Wigderson
(BSVW03, Theorem 5.2) with a linear inner verifier, following Proposition 5.3 of Goldreich–Sudan,
and proves that the composed tester rejects every word with probability at least
`(γ / B) · distance to the code`, with no additive loss (`composedTester_rejectsFar`). The distance
of a word is split into its distance on the pseudorandom-line coordinates and on the origin-line
coordinates, and the query distribution of the BSVW tester bounds the inner-proof part by the two.
`balancedTester_rejectsFar` is the same statement after the replication balancing of
Goldreich–Sudan footnote 13.
-/

namespace PCP.GoldreichSudan
section

noncomputable section

open scoped BigOperators
open DHK.HadLintest

namespace BSVWConstruction

attribute [instance] instFintypeY instNonemptyY
open Prop53

local instance scratchExtFieldFintype {C n : ℕ} {D : BSVWConstruction C n} :
    Fintype D.ExtField := Fintype.ofFinite D.ExtField

local instance scratchExtFieldDecidableEq {C n : ℕ} {D : BSVWConstruction C n} :
    DecidableEq D.ExtField := Classical.decEq D.ExtField

/-- The relative distance of two words on the augmented coordinate set is at most the sum of
their relative distances on the pseudorandom-line coordinates and on the origin-line coordinates. -/
theorem finiteAugmentedDistance_le_categoryDistances
    {F Y A : Type} [Field F] [Fintype F] [Fintype Y] [Nonempty Y] [Fintype A]
    [DecidableEq F] [DecidableEq A]
    {n : ℕ} (pivot : Y → Fin (n + 1))
    (x y : Fin (Fintype.card (BSVWAugmentedCarrier F Y n pivot)) → A) :
    PCP.RobustLTC.relativeDistance x y ≤
      PCP.RobustLTC.relativeDistance
          (fun line => x (bsvwAugmentedIdx F Y n pivot (Sum.inl line)))
          (fun line => y (bsvwAugmentedIdx F Y n pivot (Sum.inl line))) +
        PCP.RobustLTC.relativeDistance
          (fun dir => x (bsvwAugmentedIdx F Y n pivot (Sum.inr dir)))
          (fun dir => y (bsvwAugmentedIdx F Y n pivot (Sum.inr dir))) := by
  classical
  letI : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨0, by simp⟩⟩⟩
  letI : Nonempty (CoordinateDirection F (n + 1)) :=
    coordinateDirection_nonempty_of_pos (Nat.zero_lt_succ n)
  let idx := bsvwAugmentedIdx F Y n pivot
  have hreindex := IVComp.relativeDistance_congr_equiv idx x y
  rw [← hreindex]
  rw [IVComp.relativeDistance_sum_eq_weighted]
  let lineWeight : ℝ :=
    (Fintype.card (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) : ℝ) /
      (Fintype.card (BSVWAugmentedCarrier F Y n pivot) : ℝ)
  let originWeight : ℝ :=
    (Fintype.card (CoordinateDirection F (n + 1)) : ℝ) /
      (Fintype.card (BSVWAugmentedCarrier F Y n pivot) : ℝ)
  have hlineWeight : lineWeight ≤ 1 := by
    dsimp [lineWeight]
    rw [div_le_one]
    · rw [Fintype.card_sum]
      norm_cast
      omega
    · positivity
  have horiginWeight : originWeight ≤ 1 := by
    dsimp [originWeight]
    rw [div_le_one]
    · rw [Fintype.card_sum]
      norm_cast
      omega
    · positivity
  have hlineNonneg := PCP.RobustLTC.relativeDistance_nonneg
    (fun line => x (idx (Sum.inl line))) (fun line => y (idx (Sum.inl line)))
  have horiginNonneg := PCP.RobustLTC.relativeDistance_nonneg
    (fun dir => x (idx (Sum.inr dir))) (fun dir => y (idx (Sum.inr dir)))
  change lineWeight * _ + originWeight * _ ≤ _
  nlinarith

/-- The average over the tester's coins of the distance between the inner proofs of `y` and `c`
is at most twice their distance on the line coordinates plus their distance on the origin-line
coordinates. -/
theorem binaryTester_proofShift_le
    {C n p a : ℕ} {δ γ : ℝ} (hC : 6 ≤ C) (D : BSVWConstruction C n)
    (V : LinearInnerVerifier (ZMod 2) 2
      ((bsvwDegree (n + 1) + 1) * bsvwFieldExponent C (n + 1)) p a δ γ)
    (y c : Fin (Fintype.card (BSVWAugmentedCarrier D.ExtField D.Y n D.pivot)) →
      Sym (ZMod 2) ((bsvwDegree (n + 1) + 1) * bsvwFieldExponent C (n + 1))) :
    Probability.avg (fun omega : BSVWAugmentedRand D.ExtField D.Y n =>
        PCP.RobustLTC.relativeDistance
          (V.P ((D.binaryTester hC).cond omega)
            (fun t => y ((D.binaryTester hC).query omega t)))
          (V.P ((D.binaryTester hC).cond omega)
            (fun t => c ((D.binaryTester hC).query omega t)))) ≤
      2 * PCP.RobustLTC.relativeDistance
          (fun line => y (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inl line)))
          (fun line => c (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inl line))) +
        PCP.RobustLTC.relativeDistance
          (fun dir => y (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inr dir)))
          (fun dir => c (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inr dir))) := by
  classical
  let T := D.binaryTester hC
  let f : Fin (Fintype.card (BSVWAugmentedCarrier D.ExtField D.Y n D.pivot)) → ℝ :=
    fun i => if y i = c i then 0 else 1
  have hf (i : Fin (Fintype.card (BSVWAugmentedCarrier D.ExtField D.Y n D.pivot))) :
      0 ≤ f i := by
    unfold f
    split <;> norm_num
  have hpoint (omega : BSVWAugmentedRand D.ExtField D.Y n) :
      PCP.RobustLTC.relativeDistance
          (V.P (T.cond omega) (fun t => y (T.query omega t)))
          (V.P (T.cond omega) (fun t => c (T.query omega t))) ≤
        f (T.query omega 0) + f (T.query omega 1) := by
    by_cases hbad : y (T.query omega 0) ≠ c (T.query omega 0) ∨
        y (T.query omega 1) ≠ c (T.query omega 1)
    · have hone : (1 : ℝ) ≤ f (T.query omega 0) + f (T.query omega 1) := by
        rcases hbad with hzero | hone
        · rw [show f (T.query omega 0) = 1 by simp [f, hzero]]
          linarith [hf (T.query omega 1)]
        · rw [show f (T.query omega 1) = 1 by simp [f, hone]]
          linarith [hf (T.query omega 0)]
      exact (IVComp.relativeDistance_le_one _ _).trans hone
    · push Not at hbad
      have htuple : (fun t => y (T.query omega t)) =
          fun t => c (T.query omega t) := by
        funext t
        fin_cases t
        · exact hbad.1
        · exact hbad.2
      rw [htuple]
      have hnonneg := add_nonneg (hf (T.query omega 0)) (hf (T.query omega 1))
      simpa [PCP.RobustLTC.relativeDistance] using hnonneg
  have hreg := bsvwAugmentedTester_aggregate_query_regularity
    (bsvwDegree (n + 1)) D.direction D.pivot D.pivot_ne_zero f hf
  have hregBinary :
      Probability.avg (fun omega : BSVWAugmentedRand D.ExtField D.Y n =>
          f (T.query omega 0) + f (T.query omega 1)) ≤
        2 * Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := D.ExtField) D.pivot =>
            f (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inl line))) +
          Probability.avg (fun dir : CoordinateDirection D.ExtField (n + 1) =>
            f (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inr dir))) := by
    simpa [T, binaryTester, fieldTester, binaryLinearCodewordTester] using hreg
  calc
    _ ≤ Probability.avg (fun omega : BSVWAugmentedRand D.ExtField D.Y n =>
        f (T.query omega 0) + f (T.query omega 1)) := Probability.avg_le_avg hpoint
    _ ≤ _ := hregBinary
    _ = _ := by
      rw [show Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier
          (F := D.ExtField) D.pivot =>
            f (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inl line))) =
          PCP.RobustLTC.relativeDistance
            (fun line => y (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inl line)))
            (fun line => c (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inl line))) by
        simpa [f] using IVComp.avg_ite_eq_relativeDistance
          (fun line => y (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inl line)))
          (fun line => c (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inl line)))]
      rw [show Probability.avg (fun dir : CoordinateDirection D.ExtField (n + 1) =>
            f (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inr dir))) =
          PCP.RobustLTC.relativeDistance
            (fun dir => y (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inr dir)))
            (fun dir => c (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inr dir))) by
        simpa [f] using IVComp.avg_ite_eq_relativeDistance
          (fun dir => y (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inr dir)))
          (fun dir => c (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inr dir)))]

set_option maxHeartbeats 5000000 in
/-- For every word `w` of the composed tester there is a message `z` such that both the
data part and the proof part of `w` are close to the corresponding parts of the encoding of `z`,
with explicit bounds linear in the rejection probability of `w` divided by `γ` and `γδ/2`. -/
theorem exists_composed_categorywise_close
    {C n p a : ℕ} {δ γ : ℝ} (hC : 6 ≤ C) (D : BSVWConstruction C n)
    (V : LinearInnerVerifier (ZMod 2) 2
      ((bsvwDegree (n + 1) + 1) * bsvwFieldExponent C (n + 1)) p a δ γ)
    (w : Fin (Fintype.card (BSVWAugmentedCarrier D.ExtField D.Y n D.pivot) * V.n +
      Fintype.card (BSVWAugmentedRand D.ExtField D.Y n) * V.N) → Sym (ZMod 2) a) :
    ∃ z : Fin (bsvwMessageBits C (n + 1)) → ZMod 2,
      Probability.avg (fun i : Fin (Fintype.card
          (BSVWAugmentedCarrier D.ExtField D.Y n D.pivot)) =>
        PCP.RobustLTC.relativeDistance
          (fun j : Fin V.n => rawWord V w (Sum.inl (i, j)))
          (V.E ((D.binaryCode hC).encode z i))) ≤
        8 * ((tester (D.binaryTester hC) V).rejProb w / γ +
          (tester (D.binaryTester hC) V).rejProb w / (γ * (δ / 2))) +
        4 * (2 ^ 44 : ℝ) *
          ((tester (D.binaryTester hC) V).rejProb w / (γ * (δ / 2))) ∧
      Probability.avg (fun omega : BSVWAugmentedRand D.ExtField D.Y n =>
        PCP.RobustLTC.relativeDistance
          (fun j : Fin V.N => rawWord V w (Sum.inr (omega, j)))
          (V.P ((D.binaryTester hC).cond omega)
            (fun t => (D.binaryCode hC).encode z
              ((D.binaryTester hC).query omega t)))) ≤
        ((tester (D.binaryTester hC) V).rejProb w / γ +
          (tester (D.binaryTester hC) V).rejProb w / (γ * (δ / 2))) +
        6 * (2 ^ 44 : ℝ) *
          ((tester (D.binaryTester hC) V).rejProb w / (γ * (δ / 2))) := by
  classical
  let T := D.binaryTester hC
  let C₀ := D.binaryCode hC
  let r := (tester T V).rejProb w
  let A := r / γ + r / (γ * (δ / 2))
  let threshold := r / (γ * (δ / 2))
  have hCoverage : ∀
      (f : Fin (Fintype.card (BSVWAugmentedCarrier D.ExtField D.Y n D.pivot)) → ℝ),
      (∀ i, 0 ≤ f i) →
        Probability.avg f ≤ 4 * Probability.avg (fun omega : BSVWAugmentedRand D.ExtField D.Y n =>
          f (T.query omega 0) + f (T.query omega 1)) := by
    intro f hf
    simpa [T, binaryTester, fieldTester, binaryLinearCodewordTester] using
      bsvwAugmentedTester_aggregate_query_coverage
        (bsvwDegree (n + 1)) D.direction D.pivot D.pivot_ne_zero f hf
  obtain ⟨y, hyRej, hE, hP⟩ :=
    Prop53.exists_categorywise_correction_of_aggregate_coverage
      T V 4 (by norm_num) hCoverage w
  obtain ⟨codeword, hcodeword, hline, horigin⟩ :=
    binaryTester_exists_categorywise_close hC D y
  obtain ⟨z, rfl⟩ := hcodeword
  have hyRej' : T.rejProb y ≤ 2 * threshold := by
    simpa [T, r, threshold] using hyRej
  have hline' :
      PCP.RobustLTC.relativeDistance
          (fun line => y (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inl line)))
          (fun line => C₀.encode z
            (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inl line))) ≤
        (2 ^ 44 : ℝ) * T.rejProb y := by
    simpa [T, C₀] using hline
  have horigin' :
      PCP.RobustLTC.relativeDistance
          (fun dir => y (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inr dir)))
          (fun dir => C₀.encode z
            (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inr dir))) ≤
        (2 ^ 44 : ℝ) * T.rejProb y := by
    simpa [T, C₀] using horigin
  have houterShift : PCP.RobustLTC.relativeDistance y (C₀.encode z) ≤
      4 * (2 ^ 44 : ℝ) * threshold := by
    have hsplit := finiteAugmentedDistance_le_categoryDistances
      D.pivot y (C₀.encode z)
    have hpow : (0 : ℝ) ≤ 2 ^ 44 := by positivity
    nlinarith
  have hEfinal :
      Probability.avg (fun i : Fin (Fintype.card
          (BSVWAugmentedCarrier D.ExtField D.Y n D.pivot)) =>
        PCP.RobustLTC.relativeDistance
          (fun j : Fin V.n => rawWord V w (Sum.inl (i, j)))
          (V.E (C₀.encode z i))) ≤
        8 * A + 4 * (2 ^ 44 : ℝ) * threshold := by
    have hpoint (i : Fin (Fintype.card
        (BSVWAugmentedCarrier D.ExtField D.Y n D.pivot))) :
        PCP.RobustLTC.relativeDistance
            (fun j : Fin V.n => rawWord V w (Sum.inl (i, j)))
            (V.E (C₀.encode z i)) ≤
          PCP.RobustLTC.relativeDistance
              (fun j : Fin V.n => rawWord V w (Sum.inl (i, j))) (V.E (y i)) +
            (if y i = C₀.encode z i then (0 : ℝ) else 1) := by
      calc
        _ ≤ PCP.RobustLTC.relativeDistance
              (fun j : Fin V.n => rawWord V w (Sum.inl (i, j))) (V.E (y i)) +
            PCP.RobustLTC.relativeDistance (V.E (y i)) (V.E (C₀.encode z i)) :=
          PCP.RobustLTC.relativeDistance_triangle _ _ _
        _ ≤ _ := by
          have hcode : PCP.RobustLTC.relativeDistance
              (V.E (y i)) (V.E (C₀.encode z i)) ≤
              (if y i = C₀.encode z i then (0 : ℝ) else 1) := by
            by_cases heq : y i = C₀.encode z i
            · simp [heq, PCP.RobustLTC.relativeDistance]
            · simpa [heq] using IVComp.relativeDistance_le_one
                (V.E (y i)) (V.E (C₀.encode z i))
          linarith
    calc
      _ ≤ Probability.avg (fun i =>
          PCP.RobustLTC.relativeDistance
              (fun j : Fin V.n => rawWord V w (Sum.inl (i, j))) (V.E (y i)) +
            (if y i = C₀.encode z i then (0 : ℝ) else 1)) := Probability.avg_le_avg hpoint
      _ = Probability.avg (fun i => PCP.RobustLTC.relativeDistance
            (fun j : Fin V.n => rawWord V w (Sum.inl (i, j))) (V.E (y i))) +
          PCP.RobustLTC.relativeDistance y (C₀.encode z) := by
        rw [Probability.avg_add, IVComp.avg_ite_eq_relativeDistance]
      _ ≤ 8 * A + 4 * (2 ^ 44 : ℝ) * threshold := by
        have hE' := hE
        dsimp [r, A] at hE' ⊢
        nlinarith
  have hPshift :
      Probability.avg (fun omega : BSVWAugmentedRand D.ExtField D.Y n =>
        PCP.RobustLTC.relativeDistance
          (V.P (T.cond omega) (fun t => y (T.query omega t)))
          (V.P (T.cond omega) (fun t => C₀.encode z (T.query omega t)))) ≤
        6 * (2 ^ 44 : ℝ) * threshold := by
    have hshift := binaryTester_proofShift_le hC D V y (C₀.encode z)
    have hpow : (0 : ℝ) ≤ 2 ^ 44 := by positivity
    nlinarith [hshift, hline', horigin', hyRej']
  have hPfinal :
      Probability.avg (fun omega : BSVWAugmentedRand D.ExtField D.Y n =>
        PCP.RobustLTC.relativeDistance
          (fun j : Fin V.N => rawWord V w (Sum.inr (omega, j)))
          (V.P (T.cond omega) (fun t => C₀.encode z (T.query omega t)))) ≤
        A + 6 * (2 ^ 44 : ℝ) * threshold := by
    calc
      _ ≤ Probability.avg (fun omega : BSVWAugmentedRand D.ExtField D.Y n =>
          PCP.RobustLTC.relativeDistance
              (fun j : Fin V.N => rawWord V w (Sum.inr (omega, j)))
              (V.P (T.cond omega) (fun t => y (T.query omega t))) +
            PCP.RobustLTC.relativeDistance
              (V.P (T.cond omega) (fun t => y (T.query omega t)))
              (V.P (T.cond omega) (fun t => C₀.encode z (T.query omega t)))) := by
        apply Probability.avg_le_avg
        intro omega
        exact PCP.RobustLTC.relativeDistance_triangle _ _ _
      _ = Probability.avg (fun omega : BSVWAugmentedRand D.ExtField D.Y n =>
            PCP.RobustLTC.relativeDistance
              (fun j : Fin V.N => rawWord V w (Sum.inr (omega, j)))
              (V.P (T.cond omega) (fun t => y (T.query omega t)))) +
          Probability.avg (fun omega : BSVWAugmentedRand D.ExtField D.Y n =>
            PCP.RobustLTC.relativeDistance
              (V.P (T.cond omega) (fun t => y (T.query omega t)))
              (V.P (T.cond omega) (fun t => C₀.encode z (T.query omega t)))) := by
        rw [Probability.avg_add]
      _ ≤ A + 6 * (2 ^ 44 : ℝ) * threshold := by
        have hP' := hP
        dsimp [r, A] at hP' ⊢
        exact add_le_add hP' hPshift
  refine ⟨z, ?_, ?_⟩
  · simpa [T, C₀, r, A, threshold] using hEfinal
  · simpa [T, C₀, r, A, threshold] using hPfinal

/-- The arithmetic of the final bound: a distance bounded by
`9 (r/γ + r/(γδ/2)) + 10 · 2^44 · r/(γδ/2)` is at most `(9 + 18/δ + 20 · 2^44/δ) r/γ`. -/
theorem bsvwComposition_endpoint
    (δ γ r distance : ℝ) (hδ : 0 < δ) (hγ : 0 < γ)
    (hdistance : distance ≤
      9 * (r / γ + r / (γ * (δ / 2))) +
        10 * (2 ^ 44 : ℝ) * (r / (γ * (δ / 2)))) :
    distance ≤ (9 + 18 / δ + 20 * (2 ^ 44 : ℝ) / δ) * r / γ := by
  have hhalf : r / (γ * (δ / 2)) = 2 * r / (γ * δ) := by
    field_simp [hγ.ne', hδ.ne']
  rw [hhalf] at hdistance
  calc
    distance ≤ 9 * (r / γ + 2 * r / (γ * δ)) +
        10 * (2 ^ 44 : ℝ) * (2 * r / (γ * δ)) := hdistance
    _ = (9 + 18 / δ + 20 * (2 ^ 44 : ℝ) / δ) * r / γ := by
      field_simp [hγ.ne', hδ.ne']
      ring

set_option maxHeartbeats 2000000 in
/-- Proposition 5.3 for the binary BSVW code: the composed tester rejects every word with
probability at least `γ / B` times its distance to the code, `B = 9 + 18/δ + 20 · 2^44/δ`, with no
additive loss. -/
theorem composedTester_rejectsFar
    {C n p a : ℕ} {δ γ : ℝ} (hC : 6 ≤ C) (D : BSVWConstruction C n)
    (V : LinearInnerVerifier (ZMod 2) 2
      ((bsvwDegree (n + 1) + 1) * bsvwFieldExponent C (n + 1)) p a δ γ) :
    let B : ℝ := 9 + 18 / δ + 20 * (2 ^ 44 : ℝ) / δ
    (tester (D.binaryTester hC) V).RejectsFar
      (Set.range (Prop53.encode (D.binaryCode hC) (D.binaryTester hC) V)) (γ / B) 0 := by
  classical
  letI : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := D.ExtField) D.pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty D.Y)
    exact ⟨⟨y, ⟨0, by simp⟩⟩⟩
  letI : Nonempty (CoordinateDirection D.ExtField (n + 1)) :=
    coordinateDirection_nonempty_of_pos (Nat.zero_lt_succ n)
  let T := D.binaryTester hC
  let C₀ := D.binaryCode hC
  let Nout := Fintype.card (BSVWAugmentedCarrier D.ExtField D.Y n D.pivot)
  let B : ℝ := 9 + 18 / δ + 20 * (2 ^ 44 : ℝ) / δ
  change (tester T V).RejectsFar (Set.range (Prop53.encode C₀ T V)) (γ / B) 0
  intro w
  simp only [sub_zero]
  let r := (tester T V).rejProb w
  let A := r / γ + r / (γ * (δ / 2))
  let threshold := r / (γ * (δ / 2))
  have hCoverage : ∀
      (f : Fin (Fintype.card (BSVWAugmentedCarrier D.ExtField D.Y n D.pivot)) → ℝ),
      (∀ i, 0 ≤ f i) →
        Probability.avg f ≤ 4 * Probability.avg (fun omega : BSVWAugmentedRand D.ExtField D.Y n =>
          f (T.query omega 0) + f (T.query omega 1)) := by
    intro f hf
    simpa [T, binaryTester, fieldTester, binaryLinearCodewordTester] using
      bsvwAugmentedTester_aggregate_query_coverage
        (bsvwDegree (n + 1)) D.direction D.pivot D.pivot_ne_zero f hf
  obtain ⟨y, hyRej, hE, hP⟩ :=
    Prop53.exists_categorywise_correction_of_aggregate_coverage
      T V 4 (by norm_num) hCoverage w
  obtain ⟨codeword, hcodeword, hline, horigin⟩ :=
    binaryTester_exists_categorywise_close hC D y
  obtain ⟨z, rfl⟩ := hcodeword
  have hyRej' : T.rejProb y ≤ 2 * threshold := by
    simpa [T, r, threshold] using hyRej
  have hline' :
      PCP.RobustLTC.relativeDistance
          (fun line => y (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inl line)))
          (fun line => C₀.encode z
            (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inl line))) ≤
        (2 ^ 44 : ℝ) * T.rejProb y := by
    simpa [T, C₀] using hline
  have horigin' :
      PCP.RobustLTC.relativeDistance
          (fun dir => y (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inr dir)))
          (fun dir => C₀.encode z
            (bsvwAugmentedIdx D.ExtField D.Y n D.pivot (Sum.inr dir))) ≤
        (2 ^ 44 : ℝ) * T.rejProb y := by
    simpa [T, C₀] using horigin
  have houterShift : PCP.RobustLTC.relativeDistance y (C₀.encode z) ≤
      4 * (2 ^ 44 : ℝ) * threshold := by
    have hsplit := finiteAugmentedDistance_le_categoryDistances
      D.pivot y (C₀.encode z)
    have hpow : (0 : ℝ) ≤ 2 ^ 44 := by positivity
    nlinarith
  have hEfinal :
      Probability.avg (fun i : Fin (Fintype.card
          (BSVWAugmentedCarrier D.ExtField D.Y n D.pivot)) =>
        PCP.RobustLTC.relativeDistance
          (fun j : Fin V.n => rawWord V w (Sum.inl (i, j)))
          (V.E (C₀.encode z i))) ≤
        8 * A + 4 * (2 ^ 44 : ℝ) * threshold := by
    have hpoint (i : Fin (Fintype.card
        (BSVWAugmentedCarrier D.ExtField D.Y n D.pivot))) :
        PCP.RobustLTC.relativeDistance
            (fun j : Fin V.n => rawWord V w (Sum.inl (i, j)))
            (V.E (C₀.encode z i)) ≤
          PCP.RobustLTC.relativeDistance
              (fun j : Fin V.n => rawWord V w (Sum.inl (i, j))) (V.E (y i)) +
            (if y i = C₀.encode z i then (0 : ℝ) else 1) := by
      calc
        _ ≤ PCP.RobustLTC.relativeDistance
              (fun j : Fin V.n => rawWord V w (Sum.inl (i, j))) (V.E (y i)) +
            PCP.RobustLTC.relativeDistance (V.E (y i)) (V.E (C₀.encode z i)) :=
          PCP.RobustLTC.relativeDistance_triangle _ _ _
        _ ≤ _ := by
          have hcode : PCP.RobustLTC.relativeDistance
              (V.E (y i)) (V.E (C₀.encode z i)) ≤
              (if y i = C₀.encode z i then (0 : ℝ) else 1) := by
            by_cases heq : y i = C₀.encode z i
            · simp [heq, PCP.RobustLTC.relativeDistance]
            · simpa [heq] using IVComp.relativeDistance_le_one
                (V.E (y i)) (V.E (C₀.encode z i))
          linarith
    calc
      _ ≤ Probability.avg (fun i =>
          PCP.RobustLTC.relativeDistance
              (fun j : Fin V.n => rawWord V w (Sum.inl (i, j))) (V.E (y i)) +
            (if y i = C₀.encode z i then (0 : ℝ) else 1)) := Probability.avg_le_avg hpoint
      _ = Probability.avg (fun i => PCP.RobustLTC.relativeDistance
            (fun j : Fin V.n => rawWord V w (Sum.inl (i, j))) (V.E (y i))) +
          PCP.RobustLTC.relativeDistance y (C₀.encode z) := by
        rw [Probability.avg_add, IVComp.avg_ite_eq_relativeDistance]
      _ ≤ 8 * A + 4 * (2 ^ 44 : ℝ) * threshold := by
        have hE' := hE
        dsimp [r, A] at hE' ⊢
        nlinarith
  have hPshift :
      Probability.avg (fun omega : BSVWAugmentedRand D.ExtField D.Y n =>
        PCP.RobustLTC.relativeDistance
          (V.P (T.cond omega) (fun t => y (T.query omega t)))
          (V.P (T.cond omega) (fun t => C₀.encode z (T.query omega t)))) ≤
        6 * (2 ^ 44 : ℝ) * threshold := by
    have hshift := binaryTester_proofShift_le hC D V y (C₀.encode z)
    have hpow : (0 : ℝ) ≤ 2 ^ 44 := by positivity
    nlinarith [hshift, hline', horigin', hyRej']
  have hPfinal :
      Probability.avg (fun omega : BSVWAugmentedRand D.ExtField D.Y n =>
        PCP.RobustLTC.relativeDistance
          (fun j : Fin V.N => rawWord V w (Sum.inr (omega, j)))
          (V.P (T.cond omega) (fun t => C₀.encode z (T.query omega t)))) ≤
        A + 6 * (2 ^ 44 : ℝ) * threshold := by
    calc
      _ ≤ Probability.avg (fun omega : BSVWAugmentedRand D.ExtField D.Y n =>
          PCP.RobustLTC.relativeDistance
              (fun j : Fin V.N => rawWord V w (Sum.inr (omega, j)))
              (V.P (T.cond omega) (fun t => y (T.query omega t))) +
            PCP.RobustLTC.relativeDistance
              (V.P (T.cond omega) (fun t => y (T.query omega t)))
              (V.P (T.cond omega) (fun t => C₀.encode z (T.query omega t)))) := by
        apply Probability.avg_le_avg
        intro omega
        exact PCP.RobustLTC.relativeDistance_triangle _ _ _
      _ = Probability.avg (fun omega : BSVWAugmentedRand D.ExtField D.Y n =>
            PCP.RobustLTC.relativeDistance
              (fun j : Fin V.N => rawWord V w (Sum.inr (omega, j)))
              (V.P (T.cond omega) (fun t => y (T.query omega t)))) +
          Probability.avg (fun omega : BSVWAugmentedRand D.ExtField D.Y n =>
            PCP.RobustLTC.relativeDistance
              (V.P (T.cond omega) (fun t => y (T.query omega t)))
              (V.P (T.cond omega) (fun t => C₀.encode z (T.query omega t)))) := by
        rw [Probability.avg_add]
      _ ≤ A + 6 * (2 ^ 44 : ℝ) * threshold := by
        have hP' := hP
        dsimp [r, A] at hP' ⊢
        exact add_le_add hP' hPshift
  have hreindex :
      PCP.RobustLTC.relativeDistance w (Prop53.encode C₀ T V z) =
        PCP.RobustLTC.relativeDistance (rawWord V w) (raw C₀ T V z) := by
    have h := IVComp.relativeDistance_congr_equiv
      (composedIdxEquiv Nout V.n (BSVWAugmentedRand D.ExtField D.Y n) V.N)
      w (Prop53.encode C₀ T V z)
    have hw : (fun i => w (composedIdxEquiv Nout V.n
        (BSVWAugmentedRand D.ExtField D.Y n) V.N i)) = rawWord V w := rfl
    have henc : (fun i => Prop53.encode C₀ T V z (composedIdxEquiv Nout V.n
        (BSVWAugmentedRand D.ExtField D.Y n) V.N i)) = raw C₀ T V z := by
      funext i
      exact encode_apply_equiv C₀ T V z i
    rw [hw, henc] at h
    exact h.symm
  have hleft :
      PCP.RobustLTC.relativeDistance
          (fun q : Fin Nout × Fin V.n => rawWord V w (Sum.inl q))
          (fun q : Fin Nout × Fin V.n => raw C₀ T V z (Sum.inl q)) ≤
        8 * A + 4 * (2 ^ 44 : ℝ) * threshold := by
    rw [PCP.RobustLTC.relativeDistance_prod_eq_avg_block]
    simpa [raw, C₀, Nout] using hEfinal
  have hright :
      PCP.RobustLTC.relativeDistance
          (fun q : BSVWAugmentedRand D.ExtField D.Y n × Fin V.N =>
            rawWord V w (Sum.inr q))
          (fun q : BSVWAugmentedRand D.ExtField D.Y n × Fin V.N =>
            raw C₀ T V z (Sum.inr q)) ≤
        A + 6 * (2 ^ 44 : ℝ) * threshold := by
    rw [PCP.RobustLTC.relativeDistance_prod_eq_avg_block]
    simpa [raw] using hPfinal
  have htotalCard : 0 < Fintype.card
      ((Fin Nout × Fin V.n) ⊕
        (BSVWAugmentedRand D.ExtField D.Y n × Fin V.N)) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hNout : 0 < Nout := by
      dsimp [Nout]
      positivity
    have : 0 < Nout * V.n := Nat.mul_pos hNout V.n_pos
    omega
  let cE : ℝ := (Fintype.card (Fin Nout × Fin V.n) : ℝ) /
    (Fintype.card ((Fin Nout × Fin V.n) ⊕
      (BSVWAugmentedRand D.ExtField D.Y n × Fin V.N)) : ℝ)
  let cP : ℝ :=
    (Fintype.card (BSVWAugmentedRand D.ExtField D.Y n × Fin V.N) : ℝ) /
      (Fintype.card ((Fin Nout × Fin V.n) ⊕
        (BSVWAugmentedRand D.ExtField D.Y n × Fin V.N)) : ℝ)
  have hden : 0 < (Fintype.card ((Fin Nout × Fin V.n) ⊕
      (BSVWAugmentedRand D.ExtField D.Y n × Fin V.N)) : ℝ) := by
    exact_mod_cast htotalCard
  have hcE1 : cE ≤ 1 := by
    rw [div_le_one hden]
    simp only [Fintype.card_sum]
    exact_mod_cast Nat.le_add_right (Fintype.card (Fin Nout × Fin V.n))
      (Fintype.card (BSVWAugmentedRand D.ExtField D.Y n × Fin V.N))
  have hcP1 : cP ≤ 1 := by
    rw [div_le_one hden]
    simp only [Fintype.card_sum]
    exact_mod_cast Nat.le_add_left
      (Fintype.card (BSVWAugmentedRand D.ExtField D.Y n × Fin V.N))
      (Fintype.card (Fin Nout × Fin V.n))
  have hglobal :
      PCP.RobustLTC.relativeDistance w (Prop53.encode C₀ T V z) ≤
        9 * A + 10 * (2 ^ 44 : ℝ) * threshold := by
    rw [hreindex, IVComp.relativeDistance_sum_eq_weighted]
    change cE * _ + cP * _ ≤ _
    have hl0 := PCP.RobustLTC.relativeDistance_nonneg
      (fun q : Fin Nout × Fin V.n => rawWord V w (Sum.inl q))
      (fun q : Fin Nout × Fin V.n => raw C₀ T V z (Sum.inl q))
    have hp0 := PCP.RobustLTC.relativeDistance_nonneg
      (fun q : BSVWAugmentedRand D.ExtField D.Y n × Fin V.N => rawWord V w (Sum.inr q))
      (fun q : BSVWAugmentedRand D.ExtField D.Y n × Fin V.N => raw C₀ T V z (Sum.inr q))
    have hcl := mul_le_of_le_one_left hl0 hcE1
    have hcp := mul_le_of_le_one_left hp0 hcP1
    linarith
  have hdistance :
      PCP.RobustLTC.distanceToCode (Set.range (Prop53.encode C₀ T V)) w ≤
        9 * A + 10 * (2 ^ 44 : ℝ) * threshold := by
    exact (PCP.RobustLTC.distanceToCode_le
      (C := Set.range (Prop53.encode C₀ T V)) (r := w)
      (c := Prop53.encode C₀ T V z) ⟨z, rfl⟩).trans hglobal
  have hr : 0 ≤ r := Probability.eventProb_nonneg _
  have hcoarse : PCP.RobustLTC.distanceToCode (Set.range (Prop53.encode C₀ T V)) w ≤
      B * r / γ := by
    have hdistance' :
        PCP.RobustLTC.distanceToCode (Set.range (Prop53.encode C₀ T V)) w ≤
          9 * (r / γ + r / (γ * (δ / 2))) +
            10 * (2 ^ 44 : ℝ) * (r / (γ * (δ / 2))) := by
      simpa [A, threshold] using hdistance
    simpa [B] using bsvwComposition_endpoint
      δ γ r _ V.δ_pos V.γ_pos hdistance'
  have hB : 0 < B := by
    have h18 : 0 < (18 : ℝ) / δ := div_pos (by norm_num) V.δ_pos
    have h20 : 0 < 20 * (2 ^ 44 : ℝ) / δ :=
      div_pos (mul_pos (by norm_num) (pow_pos (by norm_num) 44)) V.δ_pos
    dsimp [B]
    linarith
  calc
    γ / B * PCP.RobustLTC.distanceToCode (Set.range (Prop53.encode C₀ T V)) w ≤
        γ / B * (B * r / γ) :=
      mul_le_mul_of_nonneg_left hcoarse (div_nonneg V.γ_pos.le hB.le)
    _ = r := by field_simp [hB.ne', V.γ_pos.ne']

set_option maxHeartbeats 3000000 in
/-- `composedTester_rejectsFar` after the replication balancing of Goldreich–Sudan footnote 13:
the balanced tester rejects every word with probability at least `γ / B` times its distance to the
balanced code, `B = 4γ + 36 + 72/δ + 80 · 2^44/δ`. -/
theorem balancedTester_rejectsFar
    {C n p a : ℕ} {δ γ : ℝ} (hC : 6 ≤ C) (D : BSVWConstruction C n)
    (V : LinearInnerVerifier (ZMod 2) 2
      ((bsvwDegree (n + 1) + 1) * bsvwFieldExponent C (n + 1)) p a δ γ)
    (replicas : ℕ) (hreplicas : 0 < replicas)
    (t₁ t₂ : Fin p) (ht : t₁ ≠ t₂) :
    let B : ℝ := 4 * γ + 36 + 72 / δ + 80 * (2 ^ 44 : ℝ) / δ
    (Prop53.balancedTester (D.binaryTester hC) V replicas t₁ t₂).RejectsFar
      (Set.range (Prop53.balancedEncode
        (D.binaryCode hC) (D.binaryTester hC) V replicas)) (γ / B) 0 := by
  classical
  letI : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := D.ExtField) D.pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty D.Y)
    exact ⟨⟨y, ⟨0, by simp⟩⟩⟩
  letI : Nonempty (CoordinateDirection D.ExtField (n + 1)) :=
    coordinateDirection_nonempty_of_pos (Nat.zero_lt_succ n)
  let T := D.binaryTester hC
  let C₀ := D.binaryCode hC
  let Nout := Fintype.card (BSVWAugmentedCarrier D.ExtField D.Y n D.pivot)
  let B : ℝ := 4 * γ + 36 + 72 / δ + 80 * (2 ^ 44 : ℝ) / δ
  change (Prop53.balancedTester T V replicas t₁ t₂).RejectsFar
    (Set.range (Prop53.balancedEncode C₀ T V replicas)) (γ / B) 0
  intro w
  simp only [sub_zero]
  letI : Nonempty (Fin replicas) := ⟨⟨0, hreplicas⟩⟩
  have hNout : 0 < Nout := by
    dsimp [Nout]
    positivity
  let r := (Prop53.balancedTester T V replicas t₁ t₂).rejProb w
  obtain ⟨js, hcost⟩ := Prop53.exists_balancedReplica_cost_le_rej
    T V replicas hreplicas hNout t₁ t₂ ht w
  let selected := Prop53.selectedReplicaWord V replicas w js
  let r₀ := (tester T V).rejProb selected
  let pair := Probability.avg (fun j : Fin replicas => PCP.RobustLTC.relativeDistance
    (Prop53.balancedReplicaBlock V replicas w js)
    (Prop53.balancedReplicaBlock V replicas w j))
  have hcost' : r₀ + pair ≤ 4 * r := by
    simpa [r₀, pair, r, selected] using hcost
  have hr₀_nonneg : 0 ≤ r₀ := Probability.eventProb_nonneg _
  have hpair_nonneg : 0 ≤ pair := by
    dsimp [pair]
    exact Probability.avg_nonneg fun _ => PCP.RobustLTC.relativeDistance_nonneg _ _
  have hr_nonneg : 0 ≤ r := Probability.eventProb_nonneg _
  have hr₀_le : r₀ ≤ 4 * r := by linarith
  have hpair_le : pair ≤ 4 * r := by linarith
  obtain ⟨z, hdata₀, hproof₀⟩ :=
    exists_composed_categorywise_close hC D V selected
  let A₀ := r₀ / γ + r₀ / (γ * (δ / 2))
  let threshold₀ := r₀ / (γ * (δ / 2))
  have hdata : PCP.RobustLTC.relativeDistance
      (Prop53.balancedReplicaBlock V replicas w js)
      (fun u : Fin Nout × Fin V.n => V.E (C₀.encode z u.1) u.2) ≤
        8 * A₀ + 4 * (2 ^ 44 : ℝ) * threshold₀ := by
    change PCP.RobustLTC.relativeDistance
      (fun u : Fin Nout × Fin V.n =>
        Prop53.balancedRawWord V replicas w (Sum.inl (js, u)))
      (fun u : Fin Nout × Fin V.n => V.E (C₀.encode z u.1) u.2) ≤ _
    rw [PCP.RobustLTC.relativeDistance_prod_eq_avg_block]
    simpa [selected, r₀, A₀, threshold₀, Nout, C₀, T,
      Prop53.rawWord_selectedReplicaWord, Prop53.balanceRemap] using hdata₀
  have hproof : PCP.RobustLTC.relativeDistance
      (fun u : BSVWAugmentedRand D.ExtField D.Y n × Fin V.N =>
        Prop53.balancedRawWord V replicas w (Sum.inr u))
      (fun u : BSVWAugmentedRand D.ExtField D.Y n × Fin V.N =>
        V.P (T.cond u.1) (fun t => C₀.encode z (T.query u.1 t)) u.2) ≤
        A₀ + 6 * (2 ^ 44 : ℝ) * threshold₀ := by
    rw [PCP.RobustLTC.relativeDistance_prod_eq_avg_block]
    simpa [selected, r₀, A₀, threshold₀, C₀, T,
      Prop53.rawWord_selectedReplicaWord, Prop53.balanceRemap] using hproof₀
  have hglobal : PCP.RobustLTC.relativeDistance w
      (Prop53.balancedEncode C₀ T V replicas z) ≤
        pair + (8 * A₀ + 4 * (2 ^ 44 : ℝ) * threshold₀) +
          (A₀ + 6 * (2 ^ 44 : ℝ) * threshold₀) := by
    exact Prop53.balanced_relativeDistance_le_selectedReplica
      C₀ T V replicas hreplicas hNout w js z pair
      (8 * A₀ + 4 * (2 ^ 44 : ℝ) * threshold₀)
      (A₀ + 6 * (2 ^ 44 : ℝ) * threshold₀) le_rfl hdata hproof
  have hdistance : PCP.RobustLTC.distanceToCode
      (Set.range (Prop53.balancedEncode C₀ T V replicas)) w ≤
        pair + (8 * A₀ + 4 * (2 ^ 44 : ℝ) * threshold₀) +
          (A₀ + 6 * (2 ^ 44 : ℝ) * threshold₀) := by
    exact (PCP.RobustLTC.distanceToCode_le
      (C := Set.range (Prop53.balancedEncode C₀ T V replicas))
      (r := w) (c := Prop53.balancedEncode C₀ T V replicas z) ⟨z, rfl⟩).trans hglobal
  have hr₀_gamma : r₀ / γ ≤ 4 * r / γ :=
    (div_le_div_iff_of_pos_right V.γ_pos).2 hr₀_le
  have hden : 0 < γ * (δ / 2) := mul_pos V.γ_pos (half_pos V.δ_pos)
  have hr₀_half : r₀ / (γ * (δ / 2)) ≤ 4 * r / (γ * (δ / 2)) :=
    (div_le_div_iff_of_pos_right hden).2 hr₀_le
  have hcoarse : PCP.RobustLTC.distanceToCode
      (Set.range (Prop53.balancedEncode C₀ T V replicas)) w ≤ B * r / γ := by
    have hA : r₀ / γ + r₀ / (γ * (δ / 2)) ≤
        4 * (r / γ + r / (γ * (δ / 2))) := by
      calc
        r₀ / γ + r₀ / (γ * (δ / 2)) ≤
            4 * r / γ + 4 * r / (γ * (δ / 2)) :=
          add_le_add hr₀_gamma hr₀_half
        _ = 4 * (r / γ + r / (γ * (δ / 2))) := by ring
    have hK : 10 * (2 ^ 44 : ℝ) * (r₀ / (γ * (δ / 2))) ≤
        40 * (2 ^ 44 : ℝ) * (r / (γ * (δ / 2))) := by
      calc
        _ ≤ 10 * (2 ^ 44 : ℝ) * (4 * r / (γ * (δ / 2))) :=
          mul_le_mul_of_nonneg_left hr₀_half (by positivity)
        _ = _ := by ring
    have hbound : PCP.RobustLTC.distanceToCode
        (Set.range (Prop53.balancedEncode C₀ T V replicas)) w ≤
          4 * r + 36 * (r / γ + r / (γ * (δ / 2))) +
            40 * (2 ^ 44 : ℝ) * (r / (γ * (δ / 2))) := by
      dsimp [A₀, threshold₀] at hdistance ⊢
      nlinarith [hpair_le, hA, hK]
    calc
      _ ≤ 4 * r + 36 * (r / γ + r / (γ * (δ / 2))) +
          40 * (2 ^ 44 : ℝ) * (r / (γ * (δ / 2))) := hbound
      _ = B * r / γ := by
        dsimp [B]
        field_simp [V.γ_pos.ne', V.δ_pos.ne']
        ring
  have hB : 0 < B := by
    have h72 : 0 < (72 : ℝ) / δ := div_pos (by norm_num) V.δ_pos
    have h80 : 0 < 80 * (2 ^ 44 : ℝ) / δ :=
      div_pos (mul_pos (by norm_num) (pow_pos (by norm_num) 44)) V.δ_pos
    dsimp [B]
    nlinarith [V.γ_pos]
  calc
    γ / B * PCP.RobustLTC.distanceToCode
        (Set.range (Prop53.balancedEncode C₀ T V replicas)) w ≤
      γ / B * (B * r / γ) :=
        mul_le_mul_of_nonneg_left hcoarse (div_nonneg V.γ_pos.le hB.le)
    _ = r := by field_simp [hB.ne', V.γ_pos.ne']

end BSVWConstruction

end

end
end PCP.GoldreichSudan
