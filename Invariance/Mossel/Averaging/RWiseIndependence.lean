import Invariance.Mossel.Averaging.Perturbation

/-!
# Finite r-wise independence for the relaxed averaging lemma

This file proves the exact finite fiber identity used in Lemma 6.7 of Mossel, *Gaussian bounds
for noise correlation of functions*. The perturbative part of the lemma is in
`Invariance.Mossel.Averaging.Perturbation`; the exact step proved here is that, on a coordinate
whose active factors are r-wise independent, averaging that coordinate turns the product of the
active fiber factors into the product of their coordinate averages.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

/-- Pointwise product indexed by an arbitrary finite type. -/
def indexedPointwiseProduct {J Ω : Type*} [Fintype J]
    (F : J → Ω → ℝ) : Ω → ℝ :=
  fun ω : Ω => ∏ j : J, F j ω

/-- Pointwise product perturbation for `[0,1]`-valued finite families. -/
theorem abs_indexedPointwiseProduct_sub_le_sum_abs_of_mem_Icc
    {J Ω : Type*} [Fintype J] [DecidableEq J] (A B : J → Ω → ℝ)
    (hA : ∀ j : J, ∀ ω : Ω, 0 ≤ A j ω ∧ A j ω ≤ 1)
    (hB : ∀ j : J, ∀ ω : Ω, 0 ≤ B j ω ∧ B j ω ≤ 1)
    (ω : Ω) :
    |indexedPointwiseProduct A ω - indexedPointwiseProduct B ω|
      ≤ ∑ j : J, |A j ω - B j ω| := by
  exact abs_finset_prod_sub_prod_le_sum_abs_sub_of_mem_Icc
    (s := (Finset.univ : Finset J))
    (u := fun j : J => A j ω)
    (v := fun j : J => B j ω)
    (fun j _hj => hA j ω)
    (fun j _hj => hB j ω)

namespace FiniteProbabilityMass

variable {J A Ω : Type*} [Fintype J] [Fintype A] [DecidableEq J]

/--
Expected product perturbation for an arbitrary finite index type, controlled by
coordinate `L2` errors.
-/
theorem abs_avg_indexedPointwiseProduct_sub_le_sum_sqrt_secondMoment_of_mem_Icc
    [Fintype Ω] (P : FiniteProbabilityMass Ω)
    (A B : J → Ω → ℝ)
    (hA : ∀ j : J, ∀ ω : Ω, 0 ≤ A j ω ∧ A j ω ≤ 1)
    (hB : ∀ j : J, ∀ ω : Ω, 0 ≤ B j ω ∧ B j ω ≤ 1) :
    |P.avg (indexedPointwiseProduct A) -
        P.avg (indexedPointwiseProduct B)|
      ≤ ∑ j : J,
        Real.sqrt (P.secondMoment fun ω : Ω => A j ω - B j ω) := by
  rw [← avg_sub]
  exact (abs_avg_le_avg_abs P
      (fun ω : Ω => indexedPointwiseProduct A ω -
        indexedPointwiseProduct B ω)).trans
    ((P.avg_le_of_pointwise fun ω =>
      abs_indexedPointwiseProduct_sub_le_sum_abs_of_mem_Icc A B hA hB ω).trans
      ((avg_finset_sum P (Finset.univ : Finset J)
        (fun ω : Ω => fun j : J => |A j ω - B j ω|)).le.trans
        (Finset.sum_le_sum fun j _hj =>
          avg_abs_le_sqrt_secondMoment P (fun ω : Ω => A j ω - B j ω))))

/-- Coordinate expectation of a one-coordinate observable under a joint law. -/
def coordinateAvg (P : FiniteProbabilityMass (J → A))
    (j : J) (f : A → ℝ) : ℝ :=
  P.avg fun x : J → A => f (x j)

/-- Product probability mass on a finite function space. -/
def piProductMass (P : J → FiniteProbabilityMass A) :
    FiniteProbabilityMass (J → A) where
  weight x := ∏ j : J, (P j).weight (x j)
  nonneg x := Finset.prod_nonneg fun j _hj => (P j).nonneg (x j)
  total := by
    calc
      (∑ x : J → A, ∏ j : J, (P j).weight (x j))
          =
        ∑ x ∈ Fintype.piFinset (fun _j : J => (Finset.univ : Finset A)),
          ∏ j : J, (P j).weight (x j) := by
          simp
      _ = ∏ j : J, ∑ a ∈ (Finset.univ : Finset A), (P j).weight a := by
          rw [Finset.sum_prod_piFinset]
      _ = ∏ _j : J, (1 : ℝ) := by
          refine Finset.prod_congr rfl ?_
          intro j _hj
          simp [FiniteProbabilityMass.total]
      _ = 1 := by
          simp

/-- The coordinate marginal of the product mass is the corresponding factor. -/
theorem coordinateAvg_piProductMass
    (P : J → FiniteProbabilityMass A) (j : J) (f : A → ℝ) :
    coordinateAvg (piProductMass P) j f = (P j).avg f := by
  unfold coordinateAvg piProductMass FiniteProbabilityMass.avg
  calc
    (∑ x : J → A, (∏ i : J, (P i).weight (x i)) * f (x j))
        =
      ∑ x : J → A,
        ∏ i : J,
          if i = j then (P i).weight (x i) * f (x i) else (P i).weight (x i) := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        calc
          (∏ i : J, (P i).weight (x i)) * f (x j)
              =
            (∏ i : J, (P i).weight (x i)) *
              (∏ i : J, if i = j then f (x i) else 1) := by
              rw [Finset.prod_ite_eq']
              simp
          _ =
            ∏ i : J, (P i).weight (x i) * (if i = j then f (x i) else 1) := by
              rw [Finset.prod_mul_distrib]
          _ =
            ∏ i : J,
              if i = j then (P i).weight (x i) * f (x i) else (P i).weight (x i) := by
              refine Finset.prod_congr rfl ?_
              intro i _hi
              by_cases hij : i = j
              · simp [hij]
              · simp [hij]
    _ =
      ∑ x ∈ Fintype.piFinset (fun _j : J => (Finset.univ : Finset A)),
        ∏ i : J,
          if i = j then (P i).weight (x i) * f (x i) else (P i).weight (x i) := by
        simp
    _ =
      ∏ i : J, ∑ a ∈ (Finset.univ : Finset A),
        if i = j then (P i).weight a * f a else (P i).weight a := by
        rw [Finset.sum_prod_piFinset (s := (Finset.univ : Finset A))
          (g := fun i a =>
            if i = j then (P i).weight a * f a else (P i).weight a)]
    _ = ∏ i : J, if i = j then (P j).avg f else 1 := by
        refine Finset.prod_congr rfl ?_
        intro i _hi
        by_cases hij : i = j
        · subst hij
          simp [FiniteProbabilityMass.avg]
        · simp [hij, FiniteProbabilityMass.total]
    _ = (P j).avg f := by
        rw [Finset.prod_ite_eq']
        simp

/--
Functional form of r-wise independence for a finite joint law on `J → A`.

For every set of at most `r` coordinates, the expectation of a product of
one-coordinate test functions factorizes into the product of coordinate
expectations.
-/
def rWiseIndependentUpTo (P : FiniteProbabilityMass (J → A)) (r : ℕ) : Prop :=
  ∀ s : Finset J, s.card ≤ r →
    ∀ F : J → A → ℝ,
      P.avg (fun x : J → A => ∏ j ∈ s, F j (x j)) =
        ∏ j ∈ s, coordinateAvg P j (F j)

/-- Product probability masses are r-wise independent for every `r`. -/
theorem rWiseIndependentUpTo_piProductMass
    (P : J → FiniteProbabilityMass A) (r : ℕ) :
    rWiseIndependentUpTo (piProductMass P) r := by
  intro s _hs F
  calc
    (piProductMass P).avg (fun x : J → A => ∏ j ∈ s, F j (x j))
        = ∏ j ∈ s, (P j).avg (F j) := by
        unfold piProductMass FiniteProbabilityMass.avg
        calc
          (∑ x : J → A,
              (∏ i : J, (P i).weight (x i)) * ∏ j ∈ s, F j (x j))
              =
            ∑ x : J → A,
              ∏ i : J,
                if i ∈ s then (P i).weight (x i) * F i (x i)
                  else (P i).weight (x i) := by
              refine Finset.sum_congr rfl ?_
              intro x _hx
              calc
                (∏ i : J, (P i).weight (x i)) * ∏ j ∈ s, F j (x j)
                    =
                  (∏ i : J, (P i).weight (x i)) *
                    (∏ i : J, if i ∈ s then F i (x i) else 1) := by
                    rw [Finset.prod_ite_mem]
                    simp
                _ =
                  ∏ i : J, (P i).weight (x i) *
                    (if i ∈ s then F i (x i) else 1) := by
                    rw [Finset.prod_mul_distrib]
                _ =
                  ∏ i : J,
                    if i ∈ s then (P i).weight (x i) * F i (x i)
                      else (P i).weight (x i) := by
                    refine Finset.prod_congr rfl ?_
                    intro i _hi
                    by_cases his : i ∈ s
                    · simp [his]
                    · simp [his]
          _ =
            ∑ x ∈ Fintype.piFinset (fun _j : J => (Finset.univ : Finset A)),
              ∏ i : J,
                if i ∈ s then (P i).weight (x i) * F i (x i)
                  else (P i).weight (x i) := by
              simp
          _ =
            ∏ i : J, ∑ a ∈ (Finset.univ : Finset A),
              if i ∈ s then (P i).weight a * F i a else (P i).weight a := by
              rw [Finset.sum_prod_piFinset (s := (Finset.univ : Finset A))
                (g := fun i a =>
                  if i ∈ s then (P i).weight a * F i a else (P i).weight a)]
          _ = ∏ i : J, if i ∈ s then (P i).avg (F i) else 1 := by
              refine Finset.prod_congr rfl ?_
              intro i _hi
              by_cases his : i ∈ s
              · simp [his, FiniteProbabilityMass.avg]
              · simp [his, FiniteProbabilityMass.total]
          _ = ∏ j ∈ s, (P j).avg (F j) := by
              rw [Finset.prod_ite_mem]
              simp
    _ = ∏ j ∈ s, coordinateAvg (piProductMass P) j (F j) := by
        refine Finset.prod_congr rfl ?_
        intro j _hj
        rw [coordinateAvg_piProductMass]

/--
Active fiber product before averaging one coordinate.  Coordinates in `s`
are the factors that still depend on the current fiber; the other factors have
already been averaged and are represented by constants `C`.
-/
def activeFiberProduct (s : Finset J) (F : J → A → ℝ) (C : J → ℝ)
    (x : J → A) : ℝ :=
  (∏ j ∈ s, F j (x j)) * ∏ j ∈ sᶜ, C j

/-- The product obtained after averaging the active fiber factors. -/
def averagedActiveFiberProduct (P : FiniteProbabilityMass (J → A))
    (s : Finset J) (F : J → A → ℝ) (C : J → ℝ) : ℝ :=
  (∏ j ∈ s, coordinateAvg P j (F j)) * ∏ j ∈ sᶜ, C j

/--
The intermediate factors in the proof of Mossel's Lemma 6.7: active factors are one-coordinate
observables, inactive factors are constants.
-/
def activeFiberApprox (s : Finset J) (F : J → A → ℝ) (C : J → ℝ)
    (j : J) (x : J → A) : ℝ :=
  if j ∈ s then F j (x j) else C j

/-- Coordinate `L2` error from an arbitrary factor to the active-fiber approximation. -/
def activeFiberApproxErrorMoment (P : FiniteProbabilityMass (J → A))
    (s : Finset J) (G : J → (J → A) → ℝ) (F : J → A → ℝ) (C : J → ℝ)
    (j : J) : ℝ :=
  P.secondMoment fun x : J → A => G j x - activeFiberApprox s F C j x

omit [Fintype A] in
/--
The active-fiber product is the finite product of active fiber factors and inactive constants.
-/
theorem indexedPointwiseProduct_activeFiberFactors
    (s : Finset J) (F : J → A → ℝ) (C : J → ℝ) (x : J → A) :
    indexedPointwiseProduct (fun j : J => fun x : J → A =>
        if j ∈ s then F j (x j) else C j) x =
      activeFiberProduct s F C x := by
  calc
    indexedPointwiseProduct (fun j : J => fun x : J → A =>
        if j ∈ s then F j (x j) else C j) x
        =
      ∏ j : J, if j ∈ s then F j (x j) else C j := by
        rfl
    _ =
      ∏ j : J,
        ((if j ∈ s then F j (x j) else 1) *
          (if j ∈ sᶜ then C j else 1)) := by
        refine Finset.prod_congr rfl ?_
        intro j _hj
        by_cases hjs : j ∈ s
        · simp [hjs]
        · have hjc : j ∈ sᶜ := by
            simp [hjs]
          simp [hjs, hjc]
    _ =
      (∏ j : J, if j ∈ s then F j (x j) else 1) *
        (∏ j : J, if j ∈ sᶜ then C j else 1) := by
        rw [Finset.prod_mul_distrib]
    _ = activeFiberProduct s F C x := by
        rw [Finset.prod_ite_mem, Finset.prod_ite_mem]
        simp [activeFiberProduct]

/--
Exact one-coordinate r-wise-independence identity underlying
Mossel's Lemma 6.7.

If the active set has size at most `r`, then the expectation of the active
fiber product is exactly the product where every active factor is replaced by
its coordinate average.
-/
theorem avg_activeFiberProduct_eq_of_rWiseIndependent
    (P : FiniteProbabilityMass (J → A)) {r : ℕ}
    (hP : rWiseIndependentUpTo P r)
    {s : Finset J} (hs : s.card ≤ r)
    (F : J → A → ℝ) (C : J → ℝ) :
    P.avg (activeFiberProduct s F C) =
      averagedActiveFiberProduct P s F C := by
  let c : ℝ := ∏ j ∈ sᶜ, C j
  have hscale :
      P.avg (fun x : J → A => (∏ j ∈ s, F j (x j)) * c) =
        (P.avg fun x : J → A => ∏ j ∈ s, F j (x j)) * c := by
    calc
      P.avg (fun x : J → A => (∏ j ∈ s, F j (x j)) * c)
          =
        P.avg (fun x : J → A => c * ∏ j ∈ s, F j (x j)) := by
          refine congrArg P.avg ?_
          funext x
          ring
      _ = c * P.avg (fun x : J → A => ∏ j ∈ s, F j (x j)) := by
          exact avg_const_mul P c (fun x : J → A => ∏ j ∈ s, F j (x j))
      _ = (P.avg fun x : J → A => ∏ j ∈ s, F j (x j)) * c := by
          ring
  have hfactor := hP s hs F
  calc
    P.avg (activeFiberProduct s F C)
        =
      P.avg (fun x : J → A => (∏ j ∈ s, F j (x j)) * c) := by
        refine congrArg P.avg ?_
        funext x
        simp [activeFiberProduct, c]
    _ = (P.avg fun x : J → A => ∏ j ∈ s, F j (x j)) * c := hscale
    _ = (∏ j ∈ s, coordinateAvg P j (F j)) * c := by
        rw [hfactor]
    _ = averagedActiveFiberProduct P s F C := by
        simp [averagedActiveFiberProduct, c]

/--
One-coordinate form of Mossel's Lemma 6.7.

An arbitrary bounded product is first perturbed to the product whose active
factors are one-coordinate observables and whose inactive factors are constants.
If the active set has size at most `r`, r-wise independence evaluates that
target product exactly.
-/
theorem abs_avg_indexedPointwiseProduct_sub_averagedActiveFiberProduct_le
    (P : FiniteProbabilityMass (J → A)) {r : ℕ}
    (hP : rWiseIndependentUpTo P r)
    {s : Finset J} (hs : s.card ≤ r)
    (G : J → (J → A) → ℝ) (F : J → A → ℝ) (C : J → ℝ)
    (hG : ∀ j : J, ∀ x : J → A, 0 ≤ G j x ∧ G j x ≤ 1)
    (hF : ∀ j : J, ∀ a : A, 0 ≤ F j a ∧ F j a ≤ 1)
    (hC : ∀ j : J, 0 ≤ C j ∧ C j ≤ 1) :
    |P.avg (indexedPointwiseProduct G) -
        averagedActiveFiberProduct P s F C|
      ≤ ∑ j : J,
        Real.sqrt (activeFiberApproxErrorMoment P s G F C j) := by
  let B : J → (J → A) → ℝ :=
    fun j x => activeFiberApprox s F C j x
  have hB : ∀ j : J, ∀ x : J → A, 0 ≤ B j x ∧ B j x ≤ 1 := by
    intro j x
    by_cases hj : j ∈ s
    · simp [B, activeFiberApprox, hj, hF j (x j)]
    · simp [B, activeFiberApprox, hj, hC j]
  have hpert :=
    abs_avg_indexedPointwiseProduct_sub_le_sum_sqrt_secondMoment_of_mem_Icc
      (P := P) G B hG hB
  have hexact :
      P.avg (indexedPointwiseProduct B) =
        averagedActiveFiberProduct P s F C := by
    calc
      P.avg (indexedPointwiseProduct B)
          =
        P.avg (activeFiberProduct s F C) := by
          refine congrArg P.avg ?_
          funext x
          exact indexedPointwiseProduct_activeFiberFactors s F C x
      _ = averagedActiveFiberProduct P s F C :=
          avg_activeFiberProduct_eq_of_rWiseIndependent P hP hs F C
  rw [hexact] at hpert
  simpa [B, activeFiberApproxErrorMoment] using hpert

/--
Active coordinates pay no perturbation in the proof of Mossel's Lemma 6.7 when
the original factor already is the corresponding one-coordinate observable.
-/
theorem activeFiberApproxErrorMoment_eq_zero_of_active
    (P : FiniteProbabilityMass (J → A))
    {s : Finset J} {G : J → (J → A) → ℝ} {F : J → A → ℝ}
    {C : J → ℝ}
    (hactive : ∀ j : J, j ∈ s → ∀ x : J → A, G j x = F j (x j))
    {j : J} (hj : j ∈ s) :
    activeFiberApproxErrorMoment P s G F C j = 0 := by
  unfold activeFiberApproxErrorMoment activeFiberApprox
  have hzero :
      (fun x : J → A => G j x - if j ∈ s then F j (x j) else C j)
        =
      fun _x : J → A => 0 := by
    funext x
    simp [hj, hactive j hj x]
  rw [hzero]
  unfold Probability.FiniteProbabilityMass.secondMoment
  rw [Probability.FiniteProbabilityMass.avg_const]
  norm_num

/--
Inactive coordinates are charged by the supplied second-moment perturbation
budget in Mossel's Lemma 6.7.
-/
theorem activeFiberApproxErrorMoment_le_of_inactive
    (P : FiniteProbabilityMass (J → A))
    {s : Finset J} {G : J → (J → A) → ℝ} {F : J → A → ℝ}
    {C : J → ℝ} {η : ℝ}
    (hinactive : ∀ j : J, j ∈ sᶜ →
      P.secondMoment (fun x : J → A => G j x - C j) ≤ η)
    {j : J} (hj : j ∈ sᶜ) :
    activeFiberApproxErrorMoment P s G F C j ≤ η := by
  unfold activeFiberApproxErrorMoment activeFiberApprox
  have hj_not : ¬ j ∈ s := by
    simpa using hj
  simpa [hj_not] using hinactive j hj

/--
Quantitative one-coordinate form of Mossel's Lemma 6.7 with the paper's inactive-only loss:
active factors are exact and the remaining factors each have `L2` error at most `η`.
-/
theorem abs_avg_indexedPointwiseProduct_sub_averagedActiveFiberProduct_le_inactive
    (P : FiniteProbabilityMass (J → A)) {r : ℕ}
    (hP : rWiseIndependentUpTo P r)
    {s : Finset J} (hs : s.card ≤ r)
    (G : J → (J → A) → ℝ) (F : J → A → ℝ) (C : J → ℝ)
    (hG : ∀ j : J, ∀ x : J → A, 0 ≤ G j x ∧ G j x ≤ 1)
    (hF : ∀ j : J, ∀ a : A, 0 ≤ F j a ∧ F j a ≤ 1)
    (hC : ∀ j : J, 0 ≤ C j ∧ C j ≤ 1)
    (hactive : ∀ j : J, j ∈ s → ∀ x : J → A, G j x = F j (x j))
    {η : ℝ}
    (hinactive : ∀ j : J, j ∈ sᶜ →
      P.secondMoment (fun x : J → A => G j x - C j) ≤ η) :
    |P.avg (indexedPointwiseProduct G) -
        averagedActiveFiberProduct P s F C|
      ≤ ((sᶜ.card : ℕ) : ℝ) * Real.sqrt η := by
  have hbase :=
    abs_avg_indexedPointwiseProduct_sub_averagedActiveFiberProduct_le
      P hP hs G F C hG hF hC
  have hsum :
      (∑ j : J, Real.sqrt (activeFiberApproxErrorMoment P s G F C j))
        ≤ ((sᶜ.card : ℕ) : ℝ) * Real.sqrt η := by
    calc
      (∑ j : J, Real.sqrt (activeFiberApproxErrorMoment P s G F C j))
          =
        ∑ j : J,
          if j ∈ s then 0 else Real.sqrt (activeFiberApproxErrorMoment P s G F C j) := by
          refine Finset.sum_congr rfl ?_
          intro j _hj
          by_cases hjs : j ∈ s
          · rw [ite_eq_left hjs]
            rw [activeFiberApproxErrorMoment_eq_zero_of_active P hactive hjs]
            simp
          · rw [ite_eq_right hjs]
      _ =
        ∑ j ∈ sᶜ, Real.sqrt (activeFiberApproxErrorMoment P s G F C j) := by
          rw [show sᶜ = (Finset.univ : Finset J).filter (fun j : J => j ∉ s) by
            ext j
            simp]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl ?_
          intro j _hj
          by_cases hjs : j ∈ s
          · simp [hjs]
          · simp [hjs]
      _ ≤ ∑ _j ∈ sᶜ, Real.sqrt η := by
          refine Finset.sum_le_sum ?_
          intro j hj
          exact Real.sqrt_le_sqrt
            (activeFiberApproxErrorMoment_le_of_inactive P hinactive hj)
      _ = ((sᶜ.card : ℕ) : ℝ) * Real.sqrt η := by
          simp [Finset.sum_const, nsmul_eq_mul]
  exact hbase.trans hsum

end FiniteProbabilityMass

end

end Invariance.Mossel
