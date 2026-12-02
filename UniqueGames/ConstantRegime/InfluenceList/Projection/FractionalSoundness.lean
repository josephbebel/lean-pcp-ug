import UniqueGames.InfluenceList.Projection.LabelCoverProduct

/-!
# Fractional soundness for projection Label Cover

This file formalizes the ordinary-soundness fractional edge-local projection
route.  The key point is that ordinary projection soundness controls fractional
compatible mass after edge-local block evidence is aggregated into vertex
weights.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/-- Complete a subprobability vector of total mass at most `Z` to a probability vector. -/
def completeFiniteWeights {α : Type*} [Fintype α] [DecidableEq α]
    (default : α) (Z : ℝ) (w : α → ℝ) : α → ℝ :=
  fun a =>
    w a / Z + if a = default then (1 - ∑ b : α, w b / Z) else 0

theorem completeFiniteWeights_sum_eq_one
    {α : Type*} [Fintype α] [DecidableEq α]
    (default : α) (Z : ℝ) (w : α → ℝ) :
    (∑ a : α, completeFiniteWeights default Z w a) = 1 := by
  classical
  unfold completeFiniteWeights
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' _ default]
  simp

theorem completeFiniteWeights_nonneg
    {α : Type*} [Fintype α] [DecidableEq α]
    (default : α) {Z : ℝ} (hZ : 0 < Z)
    {w : α → ℝ} (hw_nonneg : ∀ a, 0 ≤ w a)
    (hw_sum : (∑ a : α, w a) ≤ Z) (a : α) :
    0 ≤ completeFiniteWeights default Z w a := by
  classical
  unfold completeFiniteWeights
  by_cases ha : a = default
  · rw [ite_eq_left ha]
    have hsum_div : (∑ b : α, w b / Z) ≤ 1 := by
      rw [← Finset.sum_div]
      exact (div_le_one hZ).mpr hw_sum
    have hwa : 0 ≤ w a / Z := div_nonneg (hw_nonneg a) (le_of_lt hZ)
    nlinarith
  · rw [ite_eq_right ha]
    simp
    exact div_nonneg (hw_nonneg a) (le_of_lt hZ)

theorem scaledWeight_le_completeFiniteWeights
    {α : Type*} [Fintype α] [DecidableEq α]
    (default : α) {Z : ℝ} (hZ : 0 < Z)
    {w : α → ℝ} (hw_sum : (∑ b : α, w b) ≤ Z) (a : α) :
    w a / Z ≤ completeFiniteWeights default Z w a := by
  classical
  unfold completeFiniteWeights
  by_cases ha : a = default
  · rw [ite_eq_left ha]
    have hmissing : 0 ≤ 1 - ∑ b : α, w b / Z := by
      rw [← Finset.sum_div]
      exact sub_nonneg.mpr ((div_le_one hZ).mpr hw_sum)
    nlinarith
  · rw [ite_eq_right ha]
    simp

section
open UniqueGames.ProjectionOuter

variable {RL RR D : ℕ} (G : ProjectionOuter RL RR D)

/-- Explicit finite set of all left labelings, avoiding fragile function-type `Fintype` inference. -/
def _root_.UniqueGames.ProjectionOuter.leftLabelings : Finset (G.U → Fin RL) :=
  by
    classical
    exact Fintype.piFinset fun _u : G.U => (Finset.univ : Finset (Fin RL))

/-- Explicit finite set of all right labelings, avoiding fragile function-type `Fintype` inference. -/
def _root_.UniqueGames.ProjectionOuter.rightLabelings : Finset (G.V → Fin RR) :=
  by
    classical
    exact Fintype.piFinset fun _v : G.V => (Finset.univ : Finset (Fin RR))

/-- Explicit finite set of edges sourced at `u`. -/
def _root_.UniqueGames.ProjectionOuter.sourceEdges (u : G.U) : Finset G.E :=
  by
    classical
    exact Finset.univ.filter fun e : G.E => G.source e = u

/-- Explicit finite set of edges targeted at `v`. -/
def _root_.UniqueGames.ProjectionOuter.targetEdges (v : G.V) : Finset G.E :=
  by
    classical
    exact Finset.univ.filter fun e : G.E => G.target e = v

@[simp]
theorem _root_.UniqueGames.ProjectionOuter.mem_leftLabelings (labU : G.U → Fin RL) :
    labU ∈ G.leftLabelings := by
  classical
  simp [leftLabelings]

@[simp]
theorem _root_.UniqueGames.ProjectionOuter.mem_rightLabelings (labV : G.V → Fin RR) :
    labV ∈ G.rightLabelings := by
  classical
  simp [rightLabelings]

/-- Ordinary deterministic projection value. -/
def _root_.UniqueGames.ProjectionOuter.ordinaryValue (labU : G.U → Fin RL) (labV : G.V → Fin RR) : ℝ :=
  Probability.avg fun e : G.E =>
    if labV (G.target e) = G.proj e (labU (G.source e)) then 1 else 0

/-- Ordinary soundness of the projection outer at value `s`. -/
def _root_.UniqueGames.ProjectionOuter.OrdinarySound (s : ℝ) : Prop :=
  ∀ labU labV, G.ordinaryValue labU labV ≤ s

/-- Fractional compatible projection mass for vertex probability distributions. -/
def _root_.UniqueGames.ProjectionOuter.fracVal
    (μ : G.U → Fin RL → ℝ) (ν : G.V → Fin RR → ℝ) : ℝ :=
  Probability.avg fun e : G.E =>
    ∑ i : Fin RL, μ (G.source e) i * ν (G.target e) (G.proj e i)

/-- Weighted compatible projection mass for non-normalized vertex weights. -/
def _root_.UniqueGames.ProjectionOuter.weightedFracVal
    (wU : G.U → Fin RL → ℝ) (wV : G.V → Fin RR → ℝ) : ℝ :=
  Probability.avg fun e : G.E =>
    ∑ i : Fin RL, wU (G.source e) i * wV (G.target e) (G.proj e i)

/-- Product weight of a deterministic left labeling under independent vertex marginals. -/
def _root_.UniqueGames.ProjectionOuter.leftLabelWeight (μ : G.U → Fin RL → ℝ) (labU : G.U → Fin RL) : ℝ :=
  ∏ u : G.U, μ u (labU u)

/-- Product weight of a deterministic right labeling under independent vertex marginals. -/
def _root_.UniqueGames.ProjectionOuter.rightLabelWeight (ν : G.V → Fin RR → ℝ) (labV : G.V → Fin RR) : ℝ :=
  ∏ v : G.V, ν v (labV v)

/-- Expected deterministic value under independent vertex-label distributions. -/
def _root_.UniqueGames.ProjectionOuter.randomizedOrdinaryValue
    (μ : G.U → Fin RL → ℝ) (ν : G.V → Fin RR → ℝ) : ℝ :=
  ∑ labU ∈ G.leftLabelings, ∑ labV ∈ G.rightLabelings,
    G.leftLabelWeight μ labU * G.rightLabelWeight ν labV *
      G.ordinaryValue labU labV

theorem _root_.UniqueGames.ProjectionOuter.leftLabelWeight_nonneg
    {μ : G.U → Fin RL → ℝ} (hμ_nonneg : ∀ u i, 0 ≤ μ u i)
    (labU : G.U → Fin RL) :
    0 ≤ G.leftLabelWeight μ labU := by
  unfold leftLabelWeight
  exact Finset.prod_nonneg fun u _hu => hμ_nonneg u (labU u)

theorem _root_.UniqueGames.ProjectionOuter.rightLabelWeight_nonneg
    {ν : G.V → Fin RR → ℝ} (hν_nonneg : ∀ v j, 0 ≤ ν v j)
    (labV : G.V → Fin RR) :
    0 ≤ G.rightLabelWeight ν labV := by
  unfold rightLabelWeight
  exact Finset.prod_nonneg fun v _hv => hν_nonneg v (labV v)

theorem _root_.UniqueGames.ProjectionOuter.sum_leftLabelWeight_eq_one
    {μ : G.U → Fin RL → ℝ} (hμ_sum : ∀ u, ∑ i : Fin RL, μ u i = 1) :
    (∑ labU ∈ G.leftLabelings, G.leftLabelWeight μ labU) = 1 := by
  classical
  have hprod :
      (∏ u : G.U, ∑ i ∈ (Finset.univ : Finset (Fin RL)), μ u i)
        =
      ∑ labU ∈ G.leftLabelings,
        ∏ u : G.U, μ u (labU u) := by
    simpa [leftLabelings] using
      (Finset.prod_univ_sum
      (t := fun _u : G.U => (Finset.univ : Finset (Fin RL)))
      (f := fun u i => μ u i))
  have hleft : (∏ u : G.U, ∑ i : Fin RL, μ u i) = 1 := by
    simp [hμ_sum]
  have hright :
      (∑ labU ∈ G.leftLabelings,
        ∏ u : G.U, μ u (labU u))
        =
      ∑ labU ∈ G.leftLabelings, G.leftLabelWeight μ labU := by
    simp [leftLabelWeight]
  rw [hleft] at hprod
  rw [hright] at hprod
  exact hprod.symm

theorem _root_.UniqueGames.ProjectionOuter.sum_rightLabelWeight_eq_one
    {ν : G.V → Fin RR → ℝ} (hν_sum : ∀ v, ∑ j : Fin RR, ν v j = 1) :
    (∑ labV ∈ G.rightLabelings, G.rightLabelWeight ν labV) = 1 := by
  classical
  have hprod :
      (∏ v : G.V, ∑ j ∈ (Finset.univ : Finset (Fin RR)), ν v j)
        =
      ∑ labV ∈ G.rightLabelings,
        ∏ v : G.V, ν v (labV v) := by
    simpa [rightLabelings] using
      (Finset.prod_univ_sum
      (t := fun _v : G.V => (Finset.univ : Finset (Fin RR)))
      (f := fun v j => ν v j))
  have hleft : (∏ v : G.V, ∑ j : Fin RR, ν v j) = 1 := by
    simp [hν_sum]
  have hright :
      (∑ labV ∈ G.rightLabelings,
        ∏ v : G.V, ν v (labV v))
        =
      ∑ labV ∈ G.rightLabelings, G.rightLabelWeight ν labV := by
    simp [rightLabelWeight]
  rw [hleft] at hprod
  rw [hright] at hprod
  exact hprod.symm

/-- A marginal of the independent left-label product distribution. -/
theorem _root_.UniqueGames.ProjectionOuter.sum_leftLabelWeight_indicator_eq
    {μ : G.U → Fin RL → ℝ} (hμ_sum : ∀ u, ∑ i : Fin RL, μ u i = 1)
    (u₀ : G.U) (i₀ : Fin RL) :
    (∑ labU ∈ G.leftLabelings,
      G.leftLabelWeight μ labU *
        (if labU u₀ = i₀ then (1 : ℝ) else 0))
      =
    μ u₀ i₀ := by
  classical
  let factor : G.U → Fin RL → ℝ :=
    fun u i => μ u i * if u = u₀ then (if i = i₀ then (1 : ℝ) else 0) else 1
  have hprod :
      (∏ u : G.U, ∑ i ∈ (Finset.univ : Finset (Fin RL)), factor u i)
        =
      ∑ labU ∈ G.leftLabelings,
        ∏ u : G.U, factor u (labU u) := by
    simpa [leftLabelings] using
      (Finset.prod_univ_sum
      (t := fun _u : G.U => (Finset.univ : Finset (Fin RL)))
      (f := factor))
  have hleft :
      (∏ u : G.U, ∑ i : Fin RL, factor u i) = μ u₀ i₀ := by
    rw [Finset.prod_eq_single u₀]
    · simp [factor]
    · intro u _hu hu_ne
      simp [factor, hu_ne, hμ_sum u]
    · intro hu_abs
      exact (hu_abs (Finset.mem_univ u₀)).elim
  have hright :
      (∑ labU ∈ G.leftLabelings,
        ∏ u : G.U, factor u (labU u))
        =
      ∑ labU ∈ G.leftLabelings,
        G.leftLabelWeight μ labU *
          (if labU u₀ = i₀ then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl ?_
    intro labU _hlabU
    by_cases h : labU u₀ = i₀
    · rw [ite_eq_left h]
      rw [mul_one]
      change (∏ u : G.U, factor u (labU u)) = ∏ u : G.U, μ u (labU u)
      refine Finset.prod_congr rfl ?_
      intro u _hu
      by_cases hu : u = u₀
      · subst u
        simp [factor, h]
      · simp [factor, hu]
    · rw [ite_eq_right h]
      have hzero : (∏ u : G.U, factor u (labU u)) = 0 := by
        exact Finset.prod_eq_zero (s := Finset.univ) (i := u₀)
          (Finset.mem_univ u₀) (by simp [factor, h])
      simp [hzero]
  rw [hleft] at hprod
  rw [hright] at hprod
  exact hprod.symm

/-- A marginal of the independent right-label product distribution. -/
theorem _root_.UniqueGames.ProjectionOuter.sum_rightLabelWeight_indicator_eq
    {ν : G.V → Fin RR → ℝ} (hν_sum : ∀ v, ∑ j : Fin RR, ν v j = 1)
    (v₀ : G.V) (j₀ : Fin RR) :
    (∑ labV ∈ G.rightLabelings,
      G.rightLabelWeight ν labV *
        (if labV v₀ = j₀ then (1 : ℝ) else 0))
      =
    ν v₀ j₀ := by
  classical
  let factor : G.V → Fin RR → ℝ :=
    fun v j => ν v j * if v = v₀ then (if j = j₀ then (1 : ℝ) else 0) else 1
  have hprod :
      (∏ v : G.V, ∑ j ∈ (Finset.univ : Finset (Fin RR)), factor v j)
        =
      ∑ labV ∈ G.rightLabelings,
        ∏ v : G.V, factor v (labV v) := by
    simpa [rightLabelings] using
      (Finset.prod_univ_sum
      (t := fun _v : G.V => (Finset.univ : Finset (Fin RR)))
      (f := factor))
  have hleft :
      (∏ v : G.V, ∑ j : Fin RR, factor v j) = ν v₀ j₀ := by
    rw [Finset.prod_eq_single v₀]
    · simp [factor]
    · intro v _hv hv_ne
      simp [factor, hv_ne, hν_sum v]
    · intro hv_abs
      exact (hv_abs (Finset.mem_univ v₀)).elim
  have hright :
      (∑ labV ∈ G.rightLabelings,
        ∏ v : G.V, factor v (labV v))
        =
      ∑ labV ∈ G.rightLabelings,
        G.rightLabelWeight ν labV *
          (if labV v₀ = j₀ then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl ?_
    intro labV _hlabV
    by_cases h : labV v₀ = j₀
    · rw [ite_eq_left h]
      rw [mul_one]
      change (∏ v : G.V, factor v (labV v)) = ∏ v : G.V, ν v (labV v)
      refine Finset.prod_congr rfl ?_
      intro v _hv
      by_cases hv : v = v₀
      · subst v
        simp [factor, h]
      · simp [factor, hv]
    · rw [ite_eq_right h]
      have hzero : (∏ v : G.V, factor v (labV v)) = 0 := by
        exact Finset.prod_eq_zero (s := Finset.univ) (i := v₀)
          (Finset.mem_univ v₀) (by simp [factor, h])
      simp [hzero]
  rw [hleft] at hprod
  rw [hright] at hprod
  exact hprod.symm

theorem _root_.UniqueGames.ProjectionOuter.randomizedOrdinaryValue_le_of_ordinarySound
    {s : ℝ} {μ : G.U → Fin RL → ℝ} {ν : G.V → Fin RR → ℝ}
    (hsound : G.OrdinarySound s)
    (hμ_nonneg : ∀ u i, 0 ≤ μ u i)
    (hν_nonneg : ∀ v j, 0 ≤ ν v j)
    (hμ_sum : ∀ u, ∑ i : Fin RL, μ u i = 1)
    (hν_sum : ∀ v, ∑ j : Fin RR, ν v j = 1) :
    G.randomizedOrdinaryValue μ ν ≤ s := by
  classical
  have hsumU := G.sum_leftLabelWeight_eq_one hμ_sum
  have hsumV := G.sum_rightLabelWeight_eq_one hν_sum
  unfold randomizedOrdinaryValue
  calc
    (∑ labU ∈ G.leftLabelings, ∑ labV ∈ G.rightLabelings,
      G.leftLabelWeight μ labU * G.rightLabelWeight ν labV *
        G.ordinaryValue labU labV)
        ≤
      ∑ labU ∈ G.leftLabelings, ∑ labV ∈ G.rightLabelings,
        G.leftLabelWeight μ labU * G.rightLabelWeight ν labV * s := by
        refine Finset.sum_le_sum ?_
        intro labU _hU
        refine Finset.sum_le_sum ?_
        intro labV _hV
        exact mul_le_mul_of_nonneg_left
          (hsound labU labV)
          (mul_nonneg
            (G.leftLabelWeight_nonneg hμ_nonneg labU)
            (G.rightLabelWeight_nonneg hν_nonneg labV))
    _ = s := by
        calc
          (∑ labU ∈ G.leftLabelings, ∑ labV ∈ G.rightLabelings,
            G.leftLabelWeight μ labU * G.rightLabelWeight ν labV * s)
              =
            (∑ labU ∈ G.leftLabelings, G.leftLabelWeight μ labU) *
              (∑ labV ∈ G.rightLabelings, G.rightLabelWeight ν labV) * s := by
              rw [Finset.sum_comm]
              simp [Finset.mul_sum, mul_comm]
          _ = s := by
              rw [hsumU, hsumV]
              ring

/-- For probability marginals, fractional value is the randomized deterministic value. -/
theorem _root_.UniqueGames.ProjectionOuter.fracVal_eq_randomizedOrdinaryValue
    {μ : G.U → Fin RL → ℝ} {ν : G.V → Fin RR → ℝ}
    (hμ_sum : ∀ u, ∑ i : Fin RL, μ u i = 1)
    (hν_sum : ∀ v, ∑ j : Fin RR, ν v j = 1) :
    G.fracVal μ ν = G.randomizedOrdinaryValue μ ν := by
  classical
  unfold fracVal randomizedOrdinaryValue ordinaryValue
  unfold Probability.avg
  have hsum :
      ∑ e : G.E, ∑ i : Fin RL, μ (G.source e) i * ν (G.target e) (G.proj e i)
        =
      ∑ labU ∈ G.leftLabelings, ∑ labV ∈ G.rightLabelings,
        G.leftLabelWeight μ labU * G.rightLabelWeight ν labV *
          ∑ e : G.E,
            (if labV (G.target e) = G.proj e (labU (G.source e))
              then (1 : ℝ) else 0) := by
    calc
      ∑ e : G.E, ∑ i : Fin RL, μ (G.source e) i * ν (G.target e) (G.proj e i)
          =
        ∑ e : G.E,
          ∑ labU ∈ G.leftLabelings, ∑ labV ∈ G.rightLabelings,
            G.leftLabelWeight μ labU * G.rightLabelWeight ν labV *
              (if labV (G.target e) = G.proj e (labU (G.source e))
                then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl ?_
          intro e _he
          calc
            ∑ i : Fin RL, μ (G.source e) i * ν (G.target e) (G.proj e i)
                =
              ∑ i : Fin RL,
                (∑ labU ∈ G.leftLabelings,
                  G.leftLabelWeight μ labU *
                    (if labU (G.source e) = i then (1 : ℝ) else 0)) *
                (∑ labV ∈ G.rightLabelings,
                  G.rightLabelWeight ν labV *
                    (if labV (G.target e) = G.proj e i then (1 : ℝ) else 0)) := by
                refine Finset.sum_congr rfl ?_
                intro i _hi
                rw [G.sum_leftLabelWeight_indicator_eq hμ_sum (G.source e) i]
                rw [G.sum_rightLabelWeight_indicator_eq hν_sum (G.target e) (G.proj e i)]
            _ =
              ∑ i : Fin RL,
                ∑ labU ∈ G.leftLabelings, ∑ labV ∈ G.rightLabelings,
                  (G.leftLabelWeight μ labU *
                    (if labU (G.source e) = i then (1 : ℝ) else 0)) *
                  (G.rightLabelWeight ν labV *
                    (if labV (G.target e) = G.proj e i then (1 : ℝ) else 0)) := by
                refine Finset.sum_congr rfl ?_
                intro i _hi
                rw [Finset.sum_mul_sum]
            _ =
              ∑ labU ∈ G.leftLabelings, ∑ labV ∈ G.rightLabelings,
                G.leftLabelWeight μ labU * G.rightLabelWeight ν labV *
                  (if labV (G.target e) = G.proj e (labU (G.source e))
                    then (1 : ℝ) else 0) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl ?_
                intro labU _hU
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl ?_
                intro labV _hV
                by_cases hsat :
                    labV (G.target e) = G.proj e (labU (G.source e))
                · have honly :
                      ∑ i : Fin RL,
                        (G.leftLabelWeight μ labU *
                          (if labU (G.source e) = i then (1 : ℝ) else 0)) *
                        (G.rightLabelWeight ν labV *
                          (if labV (G.target e) = G.proj e i then (1 : ℝ) else 0))
                        =
                      G.leftLabelWeight μ labU * G.rightLabelWeight ν labV := by
                    rw [Finset.sum_eq_single (labU (G.source e))]
                    · simp [hsat, mul_comm]
                    · intro i _hi hi_ne
                      simp [hi_ne.symm]
                    · intro hmem
                      exact (hmem (Finset.mem_univ _)).elim
                  simpa [hsat, mul_assoc, mul_left_comm, mul_comm] using honly
                · have hzero :
                      ∑ i : Fin RL,
                        (G.leftLabelWeight μ labU *
                          (if labU (G.source e) = i then (1 : ℝ) else 0)) *
                        (G.rightLabelWeight ν labV *
                          (if labV (G.target e) = G.proj e i then (1 : ℝ) else 0))
                        = 0 := by
                    rw [Finset.sum_eq_zero]
                    intro i _hi
                    by_cases hi : labU (G.source e) = i
                    · subst i
                      simp [hsat]
                    · simp [hi]
                  simpa [hsat, mul_assoc, mul_left_comm, mul_comm] using hzero
      _ =
        ∑ labU ∈ G.leftLabelings, ∑ labV ∈ G.rightLabelings,
          G.leftLabelWeight μ labU * G.rightLabelWeight ν labV *
            ∑ e : G.E,
              (if labV (G.target e) = G.proj e (labU (G.source e))
                then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro labU _hU
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro labV _hV
          rw [Finset.mul_sum]
  rw [hsum]
  simp [div_eq_mul_inv, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

/-- Ordinary soundness controls fractional compatible mass. -/
theorem _root_.UniqueGames.ProjectionOuter.fracVal_le_of_ordinarySound
    {s : ℝ} {μ : G.U → Fin RL → ℝ} {ν : G.V → Fin RR → ℝ}
    (hsound : G.OrdinarySound s)
    (hμ_nonneg : ∀ u i, 0 ≤ μ u i)
    (hν_nonneg : ∀ v j, 0 ≤ ν v j)
    (hμ_sum : ∀ u, ∑ i : Fin RL, μ u i = 1)
    (hν_sum : ∀ v, ∑ j : Fin RR, ν v j = 1) :
    G.fracVal μ ν ≤ s := by
  rw [G.fracVal_eq_randomizedOrdinaryValue hμ_sum hν_sum]
  exact G.randomizedOrdinaryValue_le_of_ordinarySound
    hsound hμ_nonneg hν_nonneg hμ_sum hν_sum

/--
Weighted fractional soundness for strictly positive vertex-mass budgets.
Subprobability weights are completed to probability distributions at fixed
default labels, then ordinary soundness controls the completed fractional mass.
-/
theorem _root_.UniqueGames.ProjectionOuter.weightedFracVal_le_of_ordinarySound
    {s ZU ZV : ℝ} (defaultU : Fin RL) (defaultV : Fin RR)
    {wU : G.U → Fin RL → ℝ} {wV : G.V → Fin RR → ℝ}
    (hsound : G.OrdinarySound s)
    (hZU : 0 < ZU) (hZV : 0 < ZV)
    (hwU_nonneg : ∀ u i, 0 ≤ wU u i)
    (hwV_nonneg : ∀ v j, 0 ≤ wV v j)
    (hwU_sum : ∀ u, (∑ i : Fin RL, wU u i) ≤ ZU)
    (hwV_sum : ∀ v, (∑ j : Fin RR, wV v j) ≤ ZV) :
    G.weightedFracVal wU wV ≤ ZU * ZV * s := by
  classical
  let μ : G.U → Fin RL → ℝ :=
    fun u => completeFiniteWeights defaultU ZU (wU u)
  let ν : G.V → Fin RR → ℝ :=
    fun v => completeFiniteWeights defaultV ZV (wV v)
  have hμ_nonneg : ∀ u i, 0 ≤ μ u i := by
    intro u i
    exact completeFiniteWeights_nonneg defaultU hZU (hwU_nonneg u) (hwU_sum u) i
  have hν_nonneg : ∀ v j, 0 ≤ ν v j := by
    intro v j
    exact completeFiniteWeights_nonneg defaultV hZV (hwV_nonneg v) (hwV_sum v) j
  have hμ_sum : ∀ u, ∑ i : Fin RL, μ u i = 1 := by
    intro u
    exact completeFiniteWeights_sum_eq_one defaultU ZU (wU u)
  have hν_sum : ∀ v, ∑ j : Fin RR, ν v j = 1 := by
    intro v
    exact completeFiniteWeights_sum_eq_one defaultV ZV (wV v)
  have hfrac : G.fracVal μ ν ≤ s :=
    G.fracVal_le_of_ordinarySound hsound hμ_nonneg hν_nonneg hμ_sum hν_sum
  have hpoint :
      ∀ e : G.E,
        (∑ i : Fin RL, wU (G.source e) i * wV (G.target e) (G.proj e i))
          ≤
        (ZU * ZV) *
          ∑ i : Fin RL, μ (G.source e) i * ν (G.target e) (G.proj e i) := by
    intro e
    calc
      (∑ i : Fin RL, wU (G.source e) i * wV (G.target e) (G.proj e i))
          ≤
        ∑ i : Fin RL,
          (ZU * μ (G.source e) i) * (ZV * ν (G.target e) (G.proj e i)) := by
          refine Finset.sum_le_sum ?_
          intro i _hi
          have hUi_scaled :
              wU (G.source e) i / ZU ≤ μ (G.source e) i :=
            scaledWeight_le_completeFiniteWeights defaultU hZU
              (hwU_sum (G.source e)) i
          have hVj_scaled :
              wV (G.target e) (G.proj e i) / ZV
                ≤ ν (G.target e) (G.proj e i) :=
            scaledWeight_le_completeFiniteWeights defaultV hZV
              (hwV_sum (G.target e)) (G.proj e i)
          have hUi_le : wU (G.source e) i ≤ ZU * μ (G.source e) i := by
            have hmul := mul_le_mul_of_nonneg_left hUi_scaled (le_of_lt hZU)
            field_simp [ne_of_gt hZU] at hmul
            simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
          have hVj_le :
              wV (G.target e) (G.proj e i)
                ≤ ZV * ν (G.target e) (G.proj e i) := by
            have hmul := mul_le_mul_of_nonneg_left hVj_scaled (le_of_lt hZV)
            field_simp [ne_of_gt hZV] at hmul
            simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
          exact mul_le_mul hUi_le hVj_le
            (hwV_nonneg (G.target e) (G.proj e i))
            (mul_nonneg (le_of_lt hZU) (hμ_nonneg (G.source e) i))
      _ =
        (ZU * ZV) *
          ∑ i : Fin RL, μ (G.source e) i * ν (G.target e) (G.proj e i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i _hi
          ring
  have hweighted_frac :
      G.weightedFracVal wU wV ≤ (ZU * ZV) * G.fracVal μ ν := by
    unfold weightedFracVal fracVal Probability.avg
    calc
      (∑ e : G.E, ∑ i : Fin RL, wU (G.source e) i * wV (G.target e) (G.proj e i)) /
          (Fintype.card G.E : ℝ)
          ≤
        (∑ e : G.E,
          (ZU * ZV) *
            ∑ i : Fin RL, μ (G.source e) i * ν (G.target e) (G.proj e i)) /
          (Fintype.card G.E : ℝ) := by
          exact div_le_div_of_nonneg_right
            (Finset.sum_le_sum fun e _he => hpoint e)
            (by positivity)
      _ =
        (ZU * ZV) *
          ((∑ e : G.E, ∑ i : Fin RL,
            μ (G.source e) i * ν (G.target e) (G.proj e i)) /
            (Fintype.card G.E : ℝ)) := by
          rw [← Finset.mul_sum]
          ring
  have hscale_nonneg : 0 ≤ ZU * ZV := mul_nonneg (le_of_lt hZU) (le_of_lt hZV)
  calc
    G.weightedFracVal wU wV ≤ (ZU * ZV) * G.fracVal μ ν := hweighted_frac
    _ ≤ (ZU * ZV) * s := mul_le_mul_of_nonneg_left hfrac hscale_nonneg
    _ = ZU * ZV * s := by ring

/--
Weighted fractional soundness with nonnegative budgets.  The zero-budget cases
are discharged directly; the positive case completes subprobabilities to
probabilities at fixed default labels.
-/
theorem _root_.UniqueGames.ProjectionOuter.weightedFracVal_le_of_ordinarySound_nonneg
    {s ZU ZV : ℝ} (defaultU : Fin RL) (defaultV : Fin RR)
    {wU : G.U → Fin RL → ℝ} {wV : G.V → Fin RR → ℝ}
    (hsound : G.OrdinarySound s)
    (hZU_nonneg : 0 ≤ ZU) (hZV_nonneg : 0 ≤ ZV)
    (hwU_nonneg : ∀ u i, 0 ≤ wU u i)
    (hwV_nonneg : ∀ v j, 0 ≤ wV v j)
    (hwU_sum : ∀ u, (∑ i : Fin RL, wU u i) ≤ ZU)
    (hwV_sum : ∀ v, (∑ j : Fin RR, wV v j) ≤ ZV) :
    G.weightedFracVal wU wV ≤ ZU * ZV * s := by
  classical
  by_cases hZU : 0 < ZU
  · by_cases hZV : 0 < ZV
    · exact G.weightedFracVal_le_of_ordinarySound
        defaultU defaultV hsound hZU hZV
        hwU_nonneg hwV_nonneg hwU_sum hwV_sum
    · have hZV_zero : ZV = 0 := le_antisymm (le_of_not_gt hZV) hZV_nonneg
      have hwV_zero : ∀ v j, wV v j = 0 := by
        intro v j
        have hsingle :
            wV v j ≤ ∑ k : Fin RR, wV v k := by
          exact Finset.single_le_sum
            (fun k _hk => hwV_nonneg v k) (Finset.mem_univ j)
        have hsum_nonpos : (∑ k : Fin RR, wV v k) ≤ 0 := by
          simpa [hZV_zero] using hwV_sum v
        exact le_antisymm (le_trans hsingle hsum_nonpos) (hwV_nonneg v j)
      have hweighted_zero : G.weightedFracVal wU wV = 0 := by
        unfold weightedFracVal Probability.avg
        simp [hwV_zero]
      rw [hweighted_zero, hZV_zero]
      ring_nf
      norm_num
  · have hZU_zero : ZU = 0 := le_antisymm (le_of_not_gt hZU) hZU_nonneg
    have hwU_zero : ∀ u i, wU u i = 0 := by
      intro u i
      have hsingle :
          wU u i ≤ ∑ k : Fin RL, wU u k := by
        exact Finset.single_le_sum
          (fun k _hk => hwU_nonneg u k) (Finset.mem_univ i)
      have hsum_nonpos : (∑ k : Fin RL, wU u k) ≤ 0 := by
        simpa [hZU_zero] using hwU_sum u
      exact le_antisymm (le_trans hsingle hsum_nonpos) (hwU_nonneg u i)
    have hweighted_zero : G.weightedFracVal wU wV = 0 := by
      unfold weightedFracVal Probability.avg
      simp [hwU_zero]
    rw [hweighted_zero, hZU_zero]
    ring_nf
    norm_num

/-- Left vertex weights obtained by aggregating edge-local right-block scores. -/
def _root_.UniqueGames.ProjectionOuter.edgeLocalLeftWeights (A : G.E → Fin RR → ℝ) (u : G.U) (i : Fin RL) : ℝ :=
  by
    classical
    exact ∑ e ∈ G.sourceEdges u, A e (G.proj e i)

/-- Right vertex weights obtained by aggregating edge-local right-block scores. -/
def _root_.UniqueGames.ProjectionOuter.edgeLocalRightWeights (B : G.E → Fin RR → ℝ) (v : G.V) (j : Fin RR) : ℝ :=
  by
    classical
    exact ∑ e ∈ G.targetEdges v, B e j

/-- Edge-local block product overlap. -/
def _root_.UniqueGames.ProjectionOuter.edgeLocalProductOverlap (A B : G.E → Fin RR → ℝ) (e : G.E) : ℝ :=
  ∑ j : Fin RR, A e j * B e j

theorem _root_.UniqueGames.ProjectionOuter.sum_score_le_sum_comp_projection_of_empty_zero
    (π : Fin RL → Fin RR) (score : Fin RR → ℝ)
    (hscore_nonneg : ∀ j, 0 ≤ score j)
    (hempty :
      ∀ j : Fin RR,
        (Finset.univ.filter fun i : Fin RL => π i = j).card = 0 → score j = 0) :
    (∑ j : Fin RR, score j) ≤ ∑ i : Fin RL, score (π i) := by
  classical
  have hfiber :
      (∑ i : Fin RL, score (π i))
        =
      ∑ j : Fin RR,
        (Finset.univ.filter (fun i : Fin RL => π i = j)).sum (fun _ => score j) := by
    simpa using
      (Finset.sum_fiberwise' (s := (Finset.univ : Finset (Fin RL)))
        (g := π) (f := score)).symm
  have hpoint :
      ∀ j : Fin RR,
        score j ≤
          (Finset.univ.filter (fun i : Fin RL => π i = j)).sum (fun _ => score j) := by
    intro j
    rw [Finset.sum_const, nsmul_eq_mul]
    by_cases hcard : (Finset.univ.filter fun i : Fin RL => π i = j).card = 0
    · simp [hempty j hcard]
    · have hcard_ge : (1 : ℝ) ≤
          ((Finset.univ.filter fun i : Fin RL => π i = j).card : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hcard)
      have hmul := mul_le_mul_of_nonneg_right hcard_ge (hscore_nonneg j)
      simpa [one_mul, mul_comm] using hmul
  calc
    (∑ j : Fin RR, score j)
        ≤
      ∑ j : Fin RR,
        (Finset.univ.filter (fun i : Fin RL => π i = j)).sum (fun _ => score j) := by
        exact Finset.sum_le_sum fun j _hj => hpoint j
    _ = ∑ i : Fin RL, score (π i) := hfiber.symm

/--
Edge-local product overlap is dominated by the compatible mass of the aggregated
vertex weights.  The empty-fiber assumption is the structural correction that
prevents a right block with no projection preimage from contributing to the
left-side evidence.
-/
theorem _root_.UniqueGames.ProjectionOuter.edgeLocalProductOverlap_le_weightedFracEdge
    {A B : G.E → Fin RR → ℝ}
    (hA_nonneg : ∀ e j, 0 ≤ A e j)
    (hB_nonneg : ∀ e j, 0 ≤ B e j)
    (hA_empty :
      ∀ e j,
        (Finset.univ.filter fun i : Fin RL => G.proj e i = j).card = 0 →
          A e j = 0)
    (e : G.E) :
    G.edgeLocalProductOverlap A B e
      ≤
    ∑ i : Fin RL,
      G.edgeLocalLeftWeights A (G.source e) i *
        G.edgeLocalRightWeights B (G.target e) (G.proj e i) := by
  classical
  let score : Fin RR → ℝ := fun j => A e j * B e j
  have hscore_nonneg : ∀ j, 0 ≤ score j := by
    intro j
    exact mul_nonneg (hA_nonneg e j) (hB_nonneg e j)
  have hempty_score :
      ∀ j : Fin RR,
        (Finset.univ.filter fun i : Fin RL => G.proj e i = j).card = 0 → score j = 0 := by
    intro j hj
    simp [score, hA_empty e j hj]
  have hregroup :
      (∑ j : Fin RR, score j) ≤ ∑ i : Fin RL, score (G.proj e i) :=
    sum_score_le_sum_comp_projection_of_empty_zero
      (RL := RL) (RR := RR) (π := G.proj e) score hscore_nonneg hempty_score
  have hpoint :
      ∀ i : Fin RL,
        score (G.proj e i)
          ≤
        G.edgeLocalLeftWeights A (G.source e) i *
          G.edgeLocalRightWeights B (G.target e) (G.proj e i) := by
    intro i
    have hA_le :
        A e (G.proj e i) ≤ G.edgeLocalLeftWeights A (G.source e) i := by
      unfold edgeLocalLeftWeights
      exact Finset.single_le_sum
        (fun e' _he' => hA_nonneg e' (G.proj e' i))
        (by simp [sourceEdges])
    have hB_le :
        B e (G.proj e i) ≤ G.edgeLocalRightWeights B (G.target e) (G.proj e i) := by
      unfold edgeLocalRightWeights
      exact Finset.single_le_sum
        (fun e' _he' => hB_nonneg e' (G.proj e i))
        (by simp [targetEdges])
    have hright_nonneg :
        0 ≤ G.edgeLocalRightWeights B (G.target e) (G.proj e i) := by
      unfold edgeLocalRightWeights
      exact Finset.sum_nonneg fun e' _he' => hB_nonneg e' (G.proj e i)
    exact mul_le_mul hA_le hB_le (hB_nonneg e (G.proj e i))
      (by
        unfold edgeLocalLeftWeights
        exact Finset.sum_nonneg fun e' _he' => hA_nonneg e' (G.proj e' i))
  calc
    G.edgeLocalProductOverlap A B e = ∑ j : Fin RR, score j := by
      rfl
    _ ≤ ∑ i : Fin RL, score (G.proj e i) := hregroup
    _ ≤
      ∑ i : Fin RL,
        G.edgeLocalLeftWeights A (G.source e) i *
          G.edgeLocalRightWeights B (G.target e) (G.proj e i) := by
        exact Finset.sum_le_sum fun i _hi => hpoint i

theorem _root_.UniqueGames.ProjectionOuter.edgeLocalLeftWeights_budget
    {A : G.E → Fin RR → ℝ} {ΔU : ℕ} {BL : ℝ}
    (hA_nonneg : ∀ e j, 0 ≤ A e j)
    (hA_budget : ∀ e, (∑ j : Fin RR, A e j) ≤ BL)
    (hBL_nonneg : 0 ≤ BL)
    (hSourceDegree : ∀ u : G.U, (G.sourceEdges u).card ≤ ΔU)
    (u : G.U) :
    (∑ i : Fin RL, G.edgeLocalLeftWeights A u i) ≤ (ΔU : ℝ) * (D : ℝ) * BL := by
  classical
  let Eu : Finset G.E := G.sourceEdges u
  have hswap :
      (∑ i : Fin RL, G.edgeLocalLeftWeights A u i)
        =
      ∑ e ∈ Eu, ∑ i : Fin RL, A e (G.proj e i) := by
    unfold edgeLocalLeftWeights
    simp [Eu]
    rw [Finset.sum_comm]
  have hedge :
      ∀ e ∈ Eu, (∑ i : Fin RL, A e (G.proj e i)) ≤ (D : ℝ) * BL := by
    intro e _he
    have hcomp :
        (∑ i : Fin RL, A e (G.proj e i)) ≤ (D : ℝ) * ∑ j : Fin RR, A e j :=
      sum_comp_projectionLR_le_multiplicity_mul_sum
        (RL := RL) (RR := RR) (D := D) (G.proj e) (G.multiplicity e)
        (A e) (hA_nonneg e)
    exact le_trans hcomp
      (mul_le_mul_of_nonneg_left (hA_budget e) (by positivity))
  calc
    (∑ i : Fin RL, G.edgeLocalLeftWeights A u i)
        =
      ∑ e ∈ Eu, ∑ i : Fin RL, A e (G.proj e i) := hswap
    _ ≤ ∑ e ∈ Eu, (D : ℝ) * BL := by
      exact Finset.sum_le_sum fun e he => hedge e he
    _ = (Eu.card : ℝ) * ((D : ℝ) * BL) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (ΔU : ℝ) * ((D : ℝ) * BL) := by
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast hSourceDegree u) (mul_nonneg (by positivity) hBL_nonneg)
    _ = (ΔU : ℝ) * (D : ℝ) * BL := by ring

theorem _root_.UniqueGames.ProjectionOuter.edgeLocalRightWeights_budget
    {B : G.E → Fin RR → ℝ} {ΔV : ℕ} {BR : ℝ}
    (hB_budget : ∀ e, (∑ j : Fin RR, B e j) ≤ BR)
    (hBR_nonneg : 0 ≤ BR)
    (hTargetDegree : ∀ v : G.V, (G.targetEdges v).card ≤ ΔV)
    (v : G.V) :
    (∑ j : Fin RR, G.edgeLocalRightWeights B v j) ≤ (ΔV : ℝ) * BR := by
  classical
  let Ev : Finset G.E := G.targetEdges v
  have hswap :
      (∑ j : Fin RR, G.edgeLocalRightWeights B v j)
        =
      ∑ e ∈ Ev, ∑ j : Fin RR, B e j := by
    unfold edgeLocalRightWeights
    simp [Ev]
    rw [Finset.sum_comm]
  calc
    (∑ j : Fin RR, G.edgeLocalRightWeights B v j)
        =
      ∑ e ∈ Ev, ∑ j : Fin RR, B e j := hswap
    _ ≤ ∑ e ∈ Ev, BR := by
      exact Finset.sum_le_sum fun e _he => hB_budget e
    _ = (Ev.card : ℝ) * BR := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (ΔV : ℝ) * BR := by
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast hTargetDegree v) hBR_nonneg

theorem _root_.UniqueGames.ProjectionOuter.avg_edgeLocalProductOverlap_le_of_ordinarySound
    {s BL BR : ℝ} {ΔU ΔV : ℕ} (defaultU : Fin RL) (defaultV : Fin RR)
    {A B : G.E → Fin RR → ℝ}
    (hsound : G.OrdinarySound s)
    (hA_nonneg : ∀ e j, 0 ≤ A e j)
    (hB_nonneg : ∀ e j, 0 ≤ B e j)
    (hA_empty :
      ∀ e j,
        (Finset.univ.filter fun i : Fin RL => G.proj e i = j).card = 0 →
          A e j = 0)
    (hA_budget : ∀ e, (∑ j : Fin RR, A e j) ≤ BL)
    (hB_budget : ∀ e, (∑ j : Fin RR, B e j) ≤ BR)
    (hBL_nonneg : 0 ≤ BL) (hBR_nonneg : 0 ≤ BR)
    (hSourceDegree : ∀ u : G.U, (G.sourceEdges u).card ≤ ΔU)
    (hTargetDegree : ∀ v : G.V, (G.targetEdges v).card ≤ ΔV) :
    Probability.avg (fun e : G.E => G.edgeLocalProductOverlap A B e)
      ≤
    ((ΔU : ℝ) * (D : ℝ) * BL) * ((ΔV : ℝ) * BR) * s := by
  classical
  let wU : G.U → Fin RL → ℝ := G.edgeLocalLeftWeights A
  let wV : G.V → Fin RR → ℝ := G.edgeLocalRightWeights B
  have hwU_nonneg : ∀ u i, 0 ≤ wU u i := by
    intro u i
    unfold wU edgeLocalLeftWeights
    exact Finset.sum_nonneg fun e _he => hA_nonneg e (G.proj e i)
  have hwV_nonneg : ∀ v j, 0 ≤ wV v j := by
    intro v j
    unfold wV edgeLocalRightWeights
    exact Finset.sum_nonneg fun e _he => hB_nonneg e j
  have hwU_budget :
      ∀ u, (∑ i : Fin RL, wU u i) ≤ (ΔU : ℝ) * (D : ℝ) * BL := by
    intro u
    exact G.edgeLocalLeftWeights_budget hA_nonneg hA_budget hBL_nonneg hSourceDegree u
  have hwV_budget :
      ∀ v, (∑ j : Fin RR, wV v j) ≤ (ΔV : ℝ) * BR := by
    intro v
    exact G.edgeLocalRightWeights_budget hB_budget hBR_nonneg hTargetDegree v
  have hproduct_avg :
      Probability.avg (fun e : G.E => G.edgeLocalProductOverlap A B e)
        ≤ G.weightedFracVal wU wV := by
    unfold weightedFracVal Probability.avg
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun e _he =>
        G.edgeLocalProductOverlap_le_weightedFracEdge hA_nonneg hB_nonneg hA_empty e)
      (by positivity)
  have hZU_nonneg : 0 ≤ (ΔU : ℝ) * (D : ℝ) * BL :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg ΔU) (Nat.cast_nonneg D)) hBL_nonneg
  have hZV_nonneg : 0 ≤ (ΔV : ℝ) * BR :=
    mul_nonneg (Nat.cast_nonneg ΔV) hBR_nonneg
  exact le_trans hproduct_avg
    (G.weightedFracVal_le_of_ordinarySound_nonneg
      defaultU defaultV hsound hZU_nonneg hZV_nonneg
      hwU_nonneg hwV_nonneg hwU_budget hwV_budget)

theorem _root_.UniqueGames.ProjectionOuter.softLocalBound_of_productThreshold
    {P Acc σ κ : ℝ}
    (hAcc_le_one : Acc ≤ 1)
    (hP_nonneg : 0 ≤ P)
    (hσ_le_one : σ ≤ 1)
    (hκ : 0 < κ)
    (hlocal : P ≤ κ → Acc ≤ σ) :
    Acc ≤ σ + (1 - σ) * (P / κ) := by
  by_cases hP : P ≤ κ
  · have hnonneg : 0 ≤ (1 - σ) * (P / κ) := by
      exact mul_nonneg (sub_nonneg.mpr hσ_le_one) (div_nonneg hP_nonneg (le_of_lt hκ))
    nlinarith [hlocal hP]
  · have hκ_le_P : κ ≤ P := le_of_not_ge hP
    have hratio : 1 ≤ P / κ := by
      exact (one_le_div hκ).mpr hκ_le_P
    have hright : 1 ≤ σ + (1 - σ) * (P / κ) := by
      nlinarith
    nlinarith

/-- Averaged version of the soft product-threshold inequality. -/
theorem _root_.UniqueGames.ProjectionOuter.avg_le_sigma_add_productAvg_div_of_localThreshold
    {α : Type*} [Fintype α] [Nonempty α]
    {P Acc : α → ℝ} {σ κ : ℝ}
    (hAcc_le_one : ∀ x, Acc x ≤ 1)
    (hP_nonneg : ∀ x, 0 ≤ P x)
    (hσ_le_one : σ ≤ 1)
    (hκ : 0 < κ)
    (hlocal : ∀ x, P x ≤ κ → Acc x ≤ σ) :
    Probability.avg Acc ≤ σ + (1 - σ) * (Probability.avg P / κ) := by
  have hpoint :
      ∀ x, Acc x ≤ σ + (1 - σ) * (P x / κ) := by
    intro x
    exact softLocalBound_of_productThreshold
      (hAcc_le_one x) (hP_nonneg x) hσ_le_one hκ (hlocal x)
  calc
    Probability.avg Acc
        ≤ Probability.avg (fun x : α => σ + (1 - σ) * (P x / κ)) :=
          influenceListAvg_le_avg_of_mono hpoint
    _ = σ + (1 - σ) * (Probability.avg P / κ) := by
        have hdiv_avg :
            Probability.avg (fun x : α => P x / κ) = Probability.avg P / κ := by
          unfold Probability.avg
          rw [← Finset.sum_div]
          ring
        rw [influenceListAvg_const_add_mul, hdiv_avg]

/--
Fractional projection inner-soundness endpoint.  Here `Acc e` is the edgewise
inner acceptance probability and `edgeLocalProductOverlap A B e` is the local
product-overlap certificate controlled by the fractional outer soundness route.
-/
theorem _root_.UniqueGames.ProjectionOuter.projectionInnerValue_le_of_fractionalSoundness
    {s BL BR σ κ : ℝ} {ΔU ΔV : ℕ} (defaultU : Fin RL) (defaultV : Fin RR)
    {A B : G.E → Fin RR → ℝ} {Acc : G.E → ℝ}
    (hsound : G.OrdinarySound s)
    (hA_nonneg : ∀ e j, 0 ≤ A e j)
    (hB_nonneg : ∀ e j, 0 ≤ B e j)
    (hA_empty :
      ∀ e j,
        (Finset.univ.filter fun i : Fin RL => G.proj e i = j).card = 0 →
          A e j = 0)
    (hA_budget : ∀ e, (∑ j : Fin RR, A e j) ≤ BL)
    (hB_budget : ∀ e, (∑ j : Fin RR, B e j) ≤ BR)
    (hBL_nonneg : 0 ≤ BL) (hBR_nonneg : 0 ≤ BR)
    (hSourceDegree : ∀ u : G.U, (G.sourceEdges u).card ≤ ΔU)
    (hTargetDegree : ∀ v : G.V, (G.targetEdges v).card ≤ ΔV)
    (hAcc_le_one : ∀ e, Acc e ≤ 1)
    (hσ_le_one : σ ≤ 1)
    (hκ : 0 < κ)
    (hlocal :
      ∀ e, G.edgeLocalProductOverlap A B e ≤ κ → Acc e ≤ σ) :
    Probability.avg Acc
      ≤
    σ + (1 - σ) *
      ((((ΔU : ℝ) * (D : ℝ) * BL) * ((ΔV : ℝ) * BR) * s) / κ) := by
  let P : G.E → ℝ := fun e => G.edgeLocalProductOverlap A B e
  have hP_nonneg : ∀ e, 0 ≤ P e := by
    intro e
    unfold P edgeLocalProductOverlap
    exact Finset.sum_nonneg fun j _hj => mul_nonneg (hA_nonneg e j) (hB_nonneg e j)
  have hsoft :
      Probability.avg Acc ≤ σ + (1 - σ) * (Probability.avg P / κ) :=
    avg_le_sigma_add_productAvg_div_of_localThreshold
      hAcc_le_one hP_nonneg hσ_le_one hκ hlocal
  have hproduct :
      Probability.avg P
        ≤ ((ΔU : ℝ) * (D : ℝ) * BL) * ((ΔV : ℝ) * BR) * s := by
    exact G.avg_edgeLocalProductOverlap_le_of_ordinarySound
      defaultU defaultV hsound hA_nonneg hB_nonneg hA_empty
      hA_budget hB_budget hBL_nonneg hBR_nonneg hSourceDegree hTargetDegree
  have hscaled :
      (1 - σ) * (Probability.avg P / κ)
        ≤
      (1 - σ) *
        ((((ΔU : ℝ) * (D : ℝ) * BL) * ((ΔV : ℝ) * BR) * s) / κ) := by
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hproduct (le_of_lt hκ))
      (sub_nonneg.mpr hσ_le_one)
  nlinarith

theorem _root_.UniqueGames.ProjectionOuter.productThreshold_of_noCommonThreshold
    {ι : Type*} [Fintype ι] {A B : ι → ℝ} {Θ : ℝ}
    (hA_nonneg : ∀ i, 0 ≤ A i)
    (hB_nonneg : ∀ i, 0 ≤ B i)
    (hΘ : 0 ≤ Θ)
    (hprod : (∑ i : ι, A i * B i) ≤ Θ ^ (2 : ℕ)) :
    ∀ i : ι, min (A i) (B i) ≤ Θ := by
  classical
  intro i
  by_contra hmin
  have hAgt : Θ < A i := lt_of_not_ge (fun h => hmin (min_le_iff.mpr (Or.inl h)))
  have hBgt : Θ < B i := lt_of_not_ge (fun h => hmin (min_le_iff.mpr (Or.inr h)))
  have hterm_gt : Θ ^ (2 : ℕ) < A i * B i := by
    nlinarith
  have hterm_le_sum : A i * B i ≤ ∑ k : ι, A k * B k := by
    exact Finset.single_le_sum
      (fun k _hk => mul_nonneg (hA_nonneg k) (hB_nonneg k))
      (Finset.mem_univ i)
  nlinarith

/-- A no-common local theorem implies a product-overlap threshold theorem. -/
theorem _root_.UniqueGames.ProjectionOuter.noCommonLocalSoundness_to_productOverlapThreshold
    {ι : Type*} [Fintype ι] {A B : ι → ℝ} {Θ Acc σ : ℝ}
    (hA_nonneg : ∀ i, 0 ≤ A i)
    (hB_nonneg : ∀ i, 0 ≤ B i)
    (hΘ : 0 ≤ Θ)
    (hlocalNoCommon : (∀ i : ι, min (A i) (B i) ≤ Θ) → Acc ≤ σ)
    (hprod : (∑ i : ι, A i * B i) ≤ Θ ^ (2 : ℕ)) :
    Acc ≤ σ := by
  exact hlocalNoCommon
    (productThreshold_of_noCommonThreshold hA_nonneg hB_nonneg hΘ hprod)

/--
Fractional projection endpoint when the local theorem is stated in no-common
form.  This is the `κ = Θ^2` specialization of
`projectionInnerValue_le_of_fractionalSoundness`.
-/
theorem _root_.UniqueGames.ProjectionOuter.projectionInnerValue_le_of_fractionalNoCommonSoundness
    {s BL BR σ Θ : ℝ} {ΔU ΔV : ℕ} (defaultU : Fin RL) (defaultV : Fin RR)
    {A B : G.E → Fin RR → ℝ} {Acc : G.E → ℝ}
    (hsound : G.OrdinarySound s)
    (hA_nonneg : ∀ e j, 0 ≤ A e j)
    (hB_nonneg : ∀ e j, 0 ≤ B e j)
    (hA_empty :
      ∀ e j,
        (Finset.univ.filter fun i : Fin RL => G.proj e i = j).card = 0 →
          A e j = 0)
    (hA_budget : ∀ e, (∑ j : Fin RR, A e j) ≤ BL)
    (hB_budget : ∀ e, (∑ j : Fin RR, B e j) ≤ BR)
    (hBL_nonneg : 0 ≤ BL) (hBR_nonneg : 0 ≤ BR)
    (hSourceDegree : ∀ u : G.U, (G.sourceEdges u).card ≤ ΔU)
    (hTargetDegree : ∀ v : G.V, (G.targetEdges v).card ≤ ΔV)
    (hAcc_le_one : ∀ e, Acc e ≤ 1)
    (hσ_le_one : σ ≤ 1)
    (hΘ : 0 < Θ)
    (hlocalNoCommon :
      ∀ e, (∀ j : Fin RR, min (A e j) (B e j) ≤ Θ) → Acc e ≤ σ) :
    Probability.avg Acc
      ≤
    σ + (1 - σ) *
      ((((ΔU : ℝ) * (D : ℝ) * BL) * ((ΔV : ℝ) * BR) * s) / Θ ^ (2 : ℕ)) := by
  have hΘsq : 0 < Θ ^ (2 : ℕ) := by
    nlinarith [sq_pos_of_pos hΘ]
  exact G.projectionInnerValue_le_of_fractionalSoundness
    defaultU defaultV hsound hA_nonneg hB_nonneg hA_empty
    hA_budget hB_budget hBL_nonneg hBR_nonneg hSourceDegree hTargetDegree
    hAcc_le_one hσ_le_one hΘsq
    (by
      intro e hprod
      exact hlocalNoCommon e
        (productThreshold_of_noCommonThreshold
          (fun j => hA_nonneg e j) (fun j => hB_nonneg e j) (le_of_lt hΘ) hprod))

end

end

end UniqueGames.ConstantRegime
