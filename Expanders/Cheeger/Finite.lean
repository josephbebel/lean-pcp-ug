import Mathlib.Data.Finset.Sort
import Probability.FiniteMass.Basic

/-!
# Finite reversible kernels and Cheeger's inequality

This file develops finite reversible Markov kernels as used for the Cheeger lemma in Mossel's
"Gaussian bounds for noise correlation of functions": finite kernels, their stationary edge
measure, Dirichlet form, conductance, and the Poincaré and spectral-gap inequalities used in the
maximal-correlation argument. The main result is
`ReversibleKernel.cheegerInequalityAt_of_conductanceAtLeast`: conductance at least `Φ` implies a
Poincaré inequality with constant `Φ^2/2`.

The proof is the standard one. Split `f` at a weighted median `m` into the nonnegative pieces
`upperPart f m` and `lowerPart f m`, each supported on a set of mass at most `1/2`. For each piece
`h`, write `h^2` as a nonnegative combination of indicators of its superlevel sets (a finite
layer-cake decomposition) and apply the conductance bound to each level set; this gives the coarea
bound `quadraticCoareaLowerBound`. Cauchy–Schwarz then converts it into a lower bound on the
Dirichlet form of `h`.
-/

namespace Expanders.Cheeger

open scoped BigOperators
open Probability

noncomputable section

theorem finiteProbabilityMass_avg_fintype_sum
    {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (P : FiniteProbabilityMass Ω) (F : ι → Ω → ℝ) :
    P.avg (fun ω : Ω => ∑ i : ι, F i ω)
      =
    ∑ i : ι, P.avg (F i) := by
  unfold FiniteProbabilityMass.avg
  calc
    (∑ ω : Ω, P.weight ω * ∑ i : ι, F i ω)
        = ∑ ω : Ω, ∑ i : ι, P.weight ω * F i ω := by
        refine Finset.sum_congr rfl ?_
        intro ω _hω
        rw [Finset.mul_sum]
    _ = ∑ i : ι, ∑ ω : Ω, P.weight ω * F i ω := by
        rw [Finset.sum_comm]

theorem finiteProbabilityMass_avg_fintype_weighted_sum
    {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (P : FiniteProbabilityMass Ω) (a : ι → ℝ) (F : ι → Ω → ℝ) :
    P.avg (fun ω : Ω => ∑ i : ι, a i * F i ω)
      =
    ∑ i : ι, a i * P.avg (F i) := by
  rw [finiteProbabilityMass_avg_fintype_sum P (fun i ω => a i * F i ω)]
  unfold FiniteProbabilityMass.avg
  refine Finset.sum_congr rfl ?_
  intro i _hi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro ω _hω
  ring

/-- The successive differences of a sequence: `v 0` at `i = 0` and `v i - v (i - 1)` after, so
that the first `j + 1` terms sum to `v j`. -/
def firstGapPrefix (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then v 0 else v i - v (i - 1)

theorem sum_firstGapPrefix_range_succ (v : ℕ → ℝ) (j : ℕ) :
    (∑ i ∈ Finset.range (j + 1), firstGapPrefix v i) = v j := by
  induction j with
  | zero =>
      simp [firstGapPrefix]
  | succ j ih =>
      rw [Finset.sum_range_succ]
      have hlast : firstGapPrefix v (j + 1) = v (j + 1) - v j := by
        unfold firstGapPrefix
        simp
      have hprefix :
          (∑ i ∈ Finset.range (j + 1), firstGapPrefix v i) = v j := ih
      rw [hprefix, hlast]
      ring

theorem firstGapPrefix_nonneg_of_monotone
    (v : ℕ → ℝ) (hv0 : 0 ≤ v 0)
    (hmono : ∀ i : ℕ, v i ≤ v (i + 1)) (i : ℕ) :
    0 ≤ firstGapPrefix v i := by
  unfold firstGapPrefix
  by_cases hi : i = 0
  · simp [hi, hv0]
  · have hpos : 0 < i := Nat.pos_of_ne_zero hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    simp
    exact hmono j

/-- The indicator `𝟙[t ≤ a]` that the value `a` lies at or above the level `t`. -/
def levelIndicator (t a : ℝ) : ℝ :=
  if t ≤ a then 1 else 0

theorem levelIndicator_nonneg (t a : ℝ) :
    0 ≤ levelIndicator t a := by
  unfold levelIndicator
  split <;> norm_num

theorem levelIndicator_zero_of_pos {t : ℝ} (ht : 0 < t) :
    levelIndicator t 0 = 0 := by
  unfold levelIndicator
  have hnot : ¬t ≤ 0 := not_le_of_gt ht
  simp [hnot]

theorem levelIndicator_abs_sub_eq_sub_of_le {a b t : ℝ} (hab : a ≤ b) :
    |levelIndicator t a - levelIndicator t b|
      = levelIndicator t b - levelIndicator t a := by
  unfold levelIndicator
  by_cases hta : t ≤ a
  · have htb : t ≤ b := hta.trans hab
    simp [hta, htb]
  · by_cases htb : t ≤ b
    · simp [hta, htb]
    · simp [hta, htb]

theorem sum_weighted_levelIndicator_abs_sub_eq_abs
    {ι : Type*} [Fintype ι] (level width : ι → ℝ)
    {a b : ℝ} (ha :
      a = ∑ i : ι, width i * levelIndicator (level i) a)
    (hb :
      b = ∑ i : ι, width i * levelIndicator (level i) b) :
    |a - b|
      =
    ∑ i : ι,
      width i * |levelIndicator (level i) a - levelIndicator (level i) b| := by
  by_cases hab : a ≤ b
  · have hpoint : ∀ i : ι,
        width i * |levelIndicator (level i) a - levelIndicator (level i) b|
          =
        width i * (levelIndicator (level i) b - levelIndicator (level i) a) := by
      intro i
      rw [levelIndicator_abs_sub_eq_sub_of_le (t := level i) hab]
    calc
      |a - b| = b - a := by
        rw [abs_of_nonpos (sub_nonpos.mpr hab)]
        ring
      _ =
        (∑ i : ι, width i * levelIndicator (level i) b) -
          (∑ i : ι, width i * levelIndicator (level i) a) := by
          rw [hb.symm, ha.symm]
      _ =
        ∑ i : ι,
          width i *
            (levelIndicator (level i) b - levelIndicator (level i) a) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl ?_
          intro i _hi
          ring
      _ =
        ∑ i : ι,
          width i * |levelIndicator (level i) a - levelIndicator (level i) b| := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          exact (hpoint i).symm
  · have hba : b ≤ a := le_of_lt (lt_of_not_ge hab)
    have hpoint : ∀ i : ι,
        width i * |levelIndicator (level i) a - levelIndicator (level i) b|
          =
        width i * (levelIndicator (level i) a - levelIndicator (level i) b) := by
      intro i
      rw [abs_sub_comm]
      rw [levelIndicator_abs_sub_eq_sub_of_le (t := level i) hba]
    calc
      |a - b| = a - b := by rw [abs_of_nonneg (sub_nonneg.mpr hba)]
      _ =
        (∑ i : ι, width i * levelIndicator (level i) a) -
          (∑ i : ι, width i * levelIndicator (level i) b) := by
          rw [ha.symm, hb.symm]
      _ =
        ∑ i : ι,
          width i *
            (levelIndicator (level i) a - levelIndicator (level i) b) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl ?_
          intro i _hi
          ring
      _ =
        ∑ i : ι,
          width i * |levelIndicator (level i) a - levelIndicator (level i) b| := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          exact (hpoint i).symm

/-- A finite reversible Markov kernel with stationary measure `π`. -/
structure ReversibleKernel (V : Type*) [Fintype V] where
  π : FiniteProbabilityMass V
  K : V → V → ℝ
  nonneg : ∀ x y : V, 0 ≤ K x y
  row_sum : ∀ x : V, (∑ y : V, K x y) = 1
  reversible : ∀ x y : V, π.weight x * K x y = π.weight y * K y x

namespace ReversibleKernel

variable {V : Type*} [Fintype V]

/-- Positive part of a real number. -/
def posPartReal (t : ℝ) : ℝ :=
  max t 0

/-- Negative part of a real number, as a nonnegative number. -/
def negPartReal (t : ℝ) : ℝ :=
  max (-t) 0

theorem real_eq_posPart_sub_negPart (t : ℝ) :
    t = posPartReal t - negPartReal t := by
  unfold posPartReal negPartReal
  by_cases ht : 0 ≤ t
  · have hneg : -t ≤ 0 := by linarith
    simp [max_eq_left ht, max_eq_right hneg]
  · have htle : t ≤ 0 := le_of_lt (lt_of_not_ge ht)
    have hneg : 0 ≤ -t := by linarith
    simp [max_eq_right htle, max_eq_left hneg]

theorem sq_eq_posPart_sq_add_negPart_sq (t : ℝ) :
    t ^ (2 : ℕ) = posPartReal t ^ (2 : ℕ) + negPartReal t ^ (2 : ℕ) := by
  unfold posPartReal negPartReal
  by_cases ht : 0 ≤ t
  · have hneg : -t ≤ 0 := by linarith
    simp [max_eq_left ht, max_eq_right hneg]
  · have htle : t ≤ 0 := le_of_lt (lt_of_not_ge ht)
    have hneg : 0 ≤ -t := by linarith
    simp [max_eq_right htle, max_eq_left hneg]

theorem posPart_diff_sq_add_negPart_diff_sq_le (s t : ℝ) :
    (posPartReal s - posPartReal t) ^ (2 : ℕ) +
        (negPartReal s - negPartReal t) ^ (2 : ℕ)
      ≤ (s - t) ^ (2 : ℕ) := by
  unfold posPartReal negPartReal
  by_cases hs : 0 ≤ s
  · have hnegs : -s ≤ 0 := by linarith
    by_cases ht : 0 ≤ t
    · have hnegt : -t ≤ 0 := by linarith
      simp [max_eq_left hs, max_eq_right hnegs, max_eq_left ht, max_eq_right hnegt]
    · have htle : t ≤ 0 := le_of_lt (lt_of_not_ge ht)
      have hnegt : 0 ≤ -t := by linarith
      simp [max_eq_left hs, max_eq_right hnegs, max_eq_right htle, max_eq_left hnegt]
      nlinarith [mul_nonneg hs hnegt]
  · have hsle : s ≤ 0 := le_of_lt (lt_of_not_ge hs)
    have hnegs : 0 ≤ -s := by linarith
    by_cases ht : 0 ≤ t
    · have hnegt : -t ≤ 0 := by linarith
      simp [max_eq_right hsle, max_eq_left hnegs, max_eq_left ht, max_eq_right hnegt]
      nlinarith [mul_nonneg hnegs ht]
    · have htle : t ≤ 0 := le_of_lt (lt_of_not_ge ht)
      have hnegt : 0 ≤ -t := by linarith
      simp [max_eq_right hsle, max_eq_left hnegs, max_eq_right htle, max_eq_left hnegt]
      ring_nf
      rfl

/-- Positive part of `f - m`. -/
def upperPart (f : V → ℝ) (m : ℝ) (x : V) : ℝ :=
  posPartReal (f x - m)

/-- Negative part of `f - m`, as a nonnegative function. -/
def lowerPart (f : V → ℝ) (m : ℝ) (x : V) : ℝ :=
  negPartReal (f x - m)

omit [Fintype V] in
theorem upperPart_nonneg (f : V → ℝ) (m : ℝ) (x : V) :
    0 ≤ upperPart f m x := by
  unfold upperPart posPartReal
  exact le_max_right (f x - m) 0

omit [Fintype V] in
theorem lowerPart_nonneg (f : V → ℝ) (m : ℝ) (x : V) :
    0 ≤ lowerPart f m x := by
  unfold lowerPart negPartReal
  exact le_max_right (-(f x - m)) 0

omit [Fintype V] in
theorem upperPart_pos_iff (f : V → ℝ) (m : ℝ) (x : V) :
    0 < upperPart f m x ↔ m < f x := by
  unfold upperPart posPartReal
  rw [lt_max_iff]
  constructor
  · intro h
    cases h with
    | inl hpos => linarith
    | inr hzero => linarith
  · intro h
    exact Or.inl (by linarith)

omit [Fintype V] in
theorem lowerPart_pos_iff (f : V → ℝ) (m : ℝ) (x : V) :
    0 < lowerPart f m x ↔ f x < m := by
  unfold lowerPart negPartReal
  rw [lt_max_iff]
  constructor
  · intro h
    cases h with
    | inl hpos => linarith
    | inr hzero => linarith
  · intro h
    exact Or.inl (by linarith)

/-- Stationary directed edge mass `π(x) K(x,y)`. -/
def edgeMass (M : ReversibleKernel V) (x y : V) : ℝ :=
  M.π.weight x * M.K x y

/-- Weighted mass of a finite set. -/
def setMass (M : ReversibleKernel V) (S : Finset V) : ℝ :=
  S.sum fun x : V => M.π.weight x

/-- Positive support of a real observable. -/
def positiveSupport (h : V → ℝ) : Finset V :=
  Finset.univ.filter fun x : V => 0 < h x

/-- Superlevel set of the squared observable, used in the finite layer-cake proof. -/
def quadraticSuperlevel (h : V → ℝ) (t : ℝ) : Finset V :=
  Finset.univ.filter fun x : V => t ≤ h x ^ (2 : ℕ)

/-- Positive values taken by `h^2`; these are the thresholds used by layer-cake. -/
def positiveQuadraticValues (h : V → ℝ) : Finset ℝ :=
  (Finset.univ.image fun x : V => h x ^ (2 : ℕ)).filter fun t : ℝ => 0 < t

/-- The `i`-th smallest positive value of `h^2`. -/
def positiveQuadraticValueAt
    (h : V → ℝ) (i : Fin (positiveQuadraticValues h).card) : ℝ :=
  (positiveQuadraticValues h).orderEmbOfFin rfl i

/-- The positive values of `h^2` in increasing order, extended by `0` beyond the number of such
values. -/
def positiveQuadraticValueSeq (h : V → ℝ) (n : ℕ) : ℝ :=
  if hn : n < (positiveQuadraticValues h).card then
    positiveQuadraticValueAt h ⟨n, hn⟩
  else
    0

/-- The gap between the `i`-th smallest positive value of `h^2` and the previous one (the smallest
value itself for `i = 0`); these are the layer widths of the layer-cake decomposition. -/
def positiveQuadraticGap
    (h : V → ℝ) (i : Fin (positiveQuadraticValues h).card) : ℝ :=
  firstGapPrefix (positiveQuadraticValueSeq h) i.1

/-- Boundary flow from `S` to its complement. -/
def boundaryMass [DecidableEq V] (M : ReversibleKernel V) (S : Finset V) : ℝ :=
  S.sum fun x : V =>
    (Finset.univ.filter fun y : V => y ∉ S).sum fun y : V => M.edgeMass x y

/-- Indicator of a finite set, as a real-valued observable. -/
def setIndicator [DecidableEq V] (S : Finset V) (x : V) : ℝ :=
  if x ∈ S then 1 else 0

/-- Dirichlet form `1/2 ∑ π(x)K(x,y)(f x - f y)^2`. -/
def dirichlet (M : ReversibleKernel V) (f : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, M.edgeMass x y * (f x - f y) ^ (2 : ℕ)

/-- Mean under the stationary measure. -/
def mean (M : ReversibleKernel V) (f : V → ℝ) : ℝ :=
  M.π.avg f

/-- Variance under the stationary measure. -/
def variance (M : ReversibleKernel V) (f : V → ℝ) : ℝ :=
  M.π.avg fun x : V => (f x - M.mean f) ^ (2 : ℕ)

/-- The Markov operator associated to the kernel. -/
def apply (M : ReversibleKernel V) (f : V → ℝ) (x : V) : ℝ :=
  ∑ y : V, M.K x y * f y

/-- Stationary weighted inner product. -/
def inner (M : ReversibleKernel V) (f g : V → ℝ) : ℝ :=
  M.π.avg fun x : V => f x * g x

/-- Conductance lower bound `Φ` for all sets of stationary mass at most `1/2`. -/
def conductanceAtLeast [DecidableEq V] (M : ReversibleKernel V) (Φ : ℝ) : Prop :=
  ∀ S : Finset V, 0 < M.setMass S → M.setMass S ≤ (1 / 2 : ℝ) →
    Φ * M.setMass S ≤ M.boundaryMass S

/-- Poincare inequality with constant `γ`. -/
def poincareAtLeast (M : ReversibleKernel V) (γ : ℝ) : Prop :=
  ∀ f : V → ℝ, γ * M.variance f ≤ M.dirichlet f

/-- Spectral-gap/Rayleigh inequality on mean-zero functions. -/
def spectralGapAtLeast (M : ReversibleKernel V) (γ : ℝ) : Prop :=
  ∀ f : V → ℝ, M.mean f = 0 → γ * M.π.secondMoment f ≤ M.dirichlet f

/--
The Poincaré inequality with constant `Φ^2/2`, which Cheeger's inequality derives from
conductance at least `Φ`.
-/
def cheegerInequalityAt (M : ReversibleKernel V) (Φ : ℝ) : Prop :=
  ∀ f : V → ℝ, (Φ ^ (2 : ℕ) / 2) * M.variance f ≤ M.dirichlet f

theorem edgeMass_nonneg (M : ReversibleKernel V) (x y : V) :
    0 ≤ M.edgeMass x y := by
  exact mul_nonneg (M.π.nonneg x) (M.nonneg x y)

theorem edgeMass_swap (M : ReversibleKernel V) (x y : V) :
    M.edgeMass x y = M.edgeMass y x := by
  exact M.reversible x y

theorem setMass_nonneg (M : ReversibleKernel V) (S : Finset V) :
    0 ≤ M.setMass S := by
  unfold setMass
  exact Finset.sum_nonneg fun x _hx => M.π.nonneg x

theorem boundaryMass_nonneg [DecidableEq V] (M : ReversibleKernel V) (S : Finset V) :
    0 ≤ M.boundaryMass S := by
  classical
  unfold boundaryMass
  exact Finset.sum_nonneg fun x _hx =>
    Finset.sum_nonneg fun y _hy => M.edgeMass_nonneg x y

theorem conductanceAtLeast.boundaryMass_ge [DecidableEq V]
    (M : ReversibleKernel V) {Φ : ℝ} (hcond : M.conductanceAtLeast Φ) (S : Finset V)
    (hSle : M.setMass S ≤ (1 / 2 : ℝ)) :
    Φ * M.setMass S ≤ M.boundaryMass S := by
  by_cases hSpos : 0 < M.setMass S
  · exact hcond S hSpos hSle
  · have hSnonneg : 0 ≤ M.setMass S := M.setMass_nonneg S
    have hSzero : M.setMass S = 0 := by
      exact le_antisymm (not_lt.mp hSpos) hSnonneg
    rw [hSzero, mul_zero]
    exact M.boundaryMass_nonneg S

theorem outgoing_edgeMass_sum (M : ReversibleKernel V) (x : V) :
    (∑ y : V, M.edgeMass x y) = M.π.weight x := by
  unfold edgeMass
  calc
    (∑ y : V, M.π.weight x * M.K x y)
        = M.π.weight x * ∑ y : V, M.K x y := by
        rw [Finset.mul_sum]
    _ = M.π.weight x := by
        rw [M.row_sum x]
        ring

theorem incoming_edgeMass_sum (M : ReversibleKernel V) (y : V) :
    (∑ x : V, M.edgeMass x y) = M.π.weight y := by
  calc
    (∑ x : V, M.edgeMass x y)
        = ∑ x : V, M.edgeMass y x := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        exact M.edgeMass_swap x y
    _ = M.π.weight y := by
        exact M.outgoing_edgeMass_sum y

/-- The directed stationary edge mass is a probability mass on `V × V`. -/
def edgeProbability (M : ReversibleKernel V) : FiniteProbabilityMass (V × V) where
  weight e := M.edgeMass e.1 e.2
  nonneg e := M.edgeMass_nonneg e.1 e.2
  total := by
    classical
    calc
      (∑ e : V × V, M.edgeMass e.1 e.2)
          = ∑ x : V, ∑ y : V, M.edgeMass x y := by
          have h :=
            Finset.sum_product'
              (s := (Finset.univ : Finset V))
              (t := (Finset.univ : Finset V))
              (f := fun x y => M.edgeMass x y)
          simpa using h
      _ = ∑ x : V, M.π.weight x := by
          refine Finset.sum_congr rfl ?_
          intro x _hx
          exact M.outgoing_edgeMass_sum x
      _ = 1 := M.π.total

theorem edgeProbability_avg (M : ReversibleKernel V) (F : V → V → ℝ) :
    (M.edgeProbability).avg (fun e : V × V => F e.1 e.2)
      = ∑ x : V, ∑ y : V, M.edgeMass x y * F x y := by
  classical
  unfold edgeProbability FiniteProbabilityMass.avg
  calc
    (∑ e : V × V, M.edgeMass e.1 e.2 * F e.1 e.2)
        = ∑ x : V, ∑ y : V, M.edgeMass x y * F x y := by
        have h :=
          Finset.sum_product'
            (s := (Finset.univ : Finset V))
            (t := (Finset.univ : Finset V))
            (f := fun x y => M.edgeMass x y * F x y)
        simpa using h

theorem secondMoment_setIndicator [DecidableEq V]
    (M : ReversibleKernel V) (S : Finset V) :
    M.π.secondMoment (setIndicator S) = M.setMass S := by
  classical
  unfold FiniteProbabilityMass.secondMoment FiniteProbabilityMass.avg setMass setIndicator
  calc
    (∑ x : V, M.π.weight x * (if x ∈ S then 1 else 0) ^ (2 : ℕ))
        = ∑ x : V, if x ∈ S then M.π.weight x else 0 := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        by_cases hxS : x ∈ S
        · simp [hxS]
        · simp [hxS]
    _ = ∑ x ∈ S, M.π.weight x := by
        rw [← Finset.sum_filter]
        simp

theorem avg_setIndicator [DecidableEq V]
    (M : ReversibleKernel V) (S : Finset V) :
    M.π.avg (setIndicator S) = M.setMass S := by
  classical
  unfold FiniteProbabilityMass.avg setMass setIndicator
  calc
    (∑ x : V, M.π.weight x * if x ∈ S then 1 else 0)
        = ∑ x : V, if x ∈ S then M.π.weight x else 0 := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        by_cases hxS : x ∈ S
        · simp [hxS]
        · simp [hxS]
    _ = ∑ x ∈ S, M.π.weight x := by
        rw [← Finset.sum_filter]
        simp

theorem setMass_univ (M : ReversibleKernel V) :
    M.setMass Finset.univ = 1 := by
  unfold setMass
  exact M.π.total

theorem setMass_mono [DecidableEq V]
    (M : ReversibleKernel V) {S T : Finset V} (hST : S ⊆ T) :
    M.setMass S ≤ M.setMass T := by
  rw [← M.avg_setIndicator S, ← M.avg_setIndicator T]
  exact M.π.avg_le_of_pointwise fun x : V => by
    by_cases hxS : x ∈ S
    · have hxT : x ∈ T := hST hxS
      simp [setIndicator, hxS, hxT]
    · by_cases hxT : x ∈ T
      · simp [setIndicator, hxS, hxT]
      · simp [setIndicator, hxS, hxT]

theorem setMass_le_one [DecidableEq V] (M : ReversibleKernel V) (S : Finset V) :
    M.setMass S ≤ 1 := by
  calc
    M.setMass S ≤ M.setMass (Finset.univ : Finset V) := by
      exact M.setMass_mono (fun _x _hx => Finset.mem_univ _)
    _ = 1 := M.setMass_univ

theorem setMass_filter_add_filter_not
    (M : ReversibleKernel V) (p : V → Prop) [DecidablePred p] :
    M.setMass (Finset.univ.filter p) +
      M.setMass (Finset.univ.filter fun x : V => ¬p x) = 1 := by
  unfold setMass
  rw [Finset.sum_filter, Finset.sum_filter]
  calc
    (∑ x ∈ Finset.univ, if p x then M.π.weight x else 0) +
        (∑ x ∈ Finset.univ, if ¬p x then M.π.weight x else 0)
        =
      ∑ x ∈ Finset.univ,
        ((if p x then M.π.weight x else 0) +
          (if ¬p x then M.π.weight x else 0)) := by
        rw [← Finset.sum_add_distrib]
    _ = ∑ x ∈ Finset.univ, M.π.weight x := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        by_cases hx : p x
        · simp [hx]
        · simp [hx]
    _ = 1 := by
        simpa using M.π.total

theorem setMass_filter_not_eq_one_sub
    (M : ReversibleKernel V) (p : V → Prop) [DecidablePred p] :
    M.setMass (Finset.univ.filter fun x : V => ¬p x)
      =
    1 - M.setMass (Finset.univ.filter p) := by
  have hsum := M.setMass_filter_add_filter_not p
  linarith

theorem positiveSupport_upperPart_subset_gt (f : V → ℝ) (m : ℝ) :
    positiveSupport (upperPart f m) ⊆
      Finset.univ.filter (fun x : V => m < f x) := by
  intro x hx
  unfold positiveSupport at hx
  rw [Finset.mem_filter] at hx
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ x, (upperPart_pos_iff f m x).mp hx.2⟩

theorem positiveSupport_lowerPart_subset_lt (f : V → ℝ) (m : ℝ) :
    positiveSupport (lowerPart f m) ⊆
      Finset.univ.filter (fun x : V => f x < m) := by
  intro x hx
  unfold positiveSupport at hx
  rw [Finset.mem_filter] at hx
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ x, (lowerPart_pos_iff f m x).mp hx.2⟩

theorem quadraticSuperlevel_subset_positiveSupport
    {h : V → ℝ} {t : ℝ} (hnonneg : ∀ x : V, 0 ≤ h x) (ht : 0 < t) :
    quadraticSuperlevel h t ⊆ positiveSupport h := by
  intro x hx
  unfold quadraticSuperlevel at hx
  unfold positiveSupport
  rw [Finset.mem_filter] at hx ⊢
  have hsquare_pos : 0 < h x ^ (2 : ℕ) := lt_of_lt_of_le ht hx.2
  have hx_ne : h x ≠ 0 := by
    intro hzero
    rw [hzero] at hsquare_pos
    norm_num at hsquare_pos
  exact ⟨Finset.mem_univ x, lt_of_le_of_ne (hnonneg x) (Ne.symm hx_ne)⟩

theorem setMass_quadraticSuperlevel_le_of_support [DecidableEq V]
    (M : ReversibleKernel V) {h : V → ℝ} {t : ℝ}
    (hnonneg : ∀ x : V, 0 ≤ h x) (ht : 0 < t)
    (hsupport : M.setMass (positiveSupport h) ≤ (1 / 2 : ℝ)) :
    M.setMass (quadraticSuperlevel h t) ≤ (1 / 2 : ℝ) := by
  calc
    M.setMass (quadraticSuperlevel h t)
        ≤ M.setMass (positiveSupport h) :=
        M.setMass_mono (quadraticSuperlevel_subset_positiveSupport hnonneg ht)
    _ ≤ (1 / 2 : ℝ) := hsupport

theorem mem_positiveQuadraticValues_pos {h : V → ℝ} {t : ℝ}
    (ht : t ∈ positiveQuadraticValues h) :
    0 < t := by
  unfold positiveQuadraticValues at ht
  exact (Finset.mem_filter.mp ht).2

theorem positiveQuadraticValueAt_mem
    (h : V → ℝ) (i : Fin (positiveQuadraticValues h).card) :
    positiveQuadraticValueAt h i ∈ positiveQuadraticValues h := by
  unfold positiveQuadraticValueAt
  exact (positiveQuadraticValues h).orderEmbOfFin_mem rfl i

theorem positiveQuadraticValueAt_pos
    (h : V → ℝ) (i : Fin (positiveQuadraticValues h).card) :
    0 < positiveQuadraticValueAt h i :=
  mem_positiveQuadraticValues_pos (positiveQuadraticValueAt_mem h i)

theorem positiveQuadraticValueAt_le_iff
    (h : V → ℝ) (i j : Fin (positiveQuadraticValues h).card) :
    positiveQuadraticValueAt h i ≤ positiveQuadraticValueAt h j ↔ i ≤ j := by
  unfold positiveQuadraticValueAt
  exact ((positiveQuadraticValues h).orderEmbOfFin rfl).le_iff_le

theorem levelIndicator_positiveQuadraticValueAt
    (h : V → ℝ) (i j : Fin (positiveQuadraticValues h).card) :
    levelIndicator (positiveQuadraticValueAt h i) (positiveQuadraticValueAt h j)
      = if i ≤ j then 1 else 0 := by
  by_cases hij : i ≤ j
  · have hlevel :
        positiveQuadraticValueAt h i ≤ positiveQuadraticValueAt h j :=
      (positiveQuadraticValueAt_le_iff h i j).2 hij
    simp [levelIndicator, hlevel, hij]
  · have hlevel :
        ¬positiveQuadraticValueAt h i ≤ positiveQuadraticValueAt h j := by
      intro hle
      exact hij ((positiveQuadraticValueAt_le_iff h i j).1 hle)
    simp [levelIndicator, hlevel, hij]

theorem positiveQuadraticGap_nonneg
    (h : V → ℝ) (i : Fin (positiveQuadraticValues h).card) :
    0 ≤ positiveQuadraticGap h i := by
  rcases i with ⟨i, hi⟩
  unfold positiveQuadraticGap firstGapPrefix positiveQuadraticValueSeq
  by_cases hi0 : i = 0
  · subst i
    have hpos : 0 < positiveQuadraticValueAt h ⟨0, hi⟩ :=
      positiveQuadraticValueAt_pos h ⟨0, hi⟩
    simp [hi, le_of_lt hpos]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    have hjlt : j < (positiveQuadraticValues h).card :=
      Nat.lt_trans (Nat.lt_succ_self j) hi
    have hle :
        positiveQuadraticValueAt h ⟨j, hjlt⟩
          ≤ positiveQuadraticValueAt h ⟨j + 1, hi⟩ := by
      unfold positiveQuadraticValueAt
      exact ((positiveQuadraticValues h).orderEmbOfFin rfl).monotone (by simp)
    simpa [hjlt, hi] using hle

theorem sum_firstGapPrefix_positiveQuadraticValueSeq
    (h : V → ℝ) (j : Fin (positiveQuadraticValues h).card) :
    (∑ k ∈ Finset.range (j.1 + 1),
        firstGapPrefix (positiveQuadraticValueSeq h) k)
      =
    positiveQuadraticValueAt h j := by
  have hsum := sum_firstGapPrefix_range_succ (positiveQuadraticValueSeq h) j.1
  simpa [positiveQuadraticValueSeq, j.2] using hsum

/-- Every positive value `a` of `h^2` is the sum of the gaps `positiveQuadraticGap h i` over the
levels `positiveQuadraticValueAt h i ≤ a`. -/
def positiveQuadraticPrefixReconstructs (h : V → ℝ) : Prop :=
  ∀ a : ℝ, a ∈ positiveQuadraticValues h →
    a =
      ∑ i : Fin (positiveQuadraticValues h).card,
        positiveQuadraticGap h i * levelIndicator (positiveQuadraticValueAt h i) a

/-- `positiveQuadraticPrefixReconstructs h` holds for every `h : V → ℝ` (proved in
`positiveQuadraticPrefixReconstructsAvailable_finite`). -/
def positiveQuadraticPrefixReconstructsAvailable : Prop :=
  ∀ h : V → ℝ, positiveQuadraticPrefixReconstructs h

theorem sum_positiveQuadraticGap_levelIndicator_valueAt_eq_Iic
    (h : V → ℝ) (j : Fin (positiveQuadraticValues h).card) :
    (∑ i : Fin (positiveQuadraticValues h).card,
        positiveQuadraticGap h i *
          levelIndicator (positiveQuadraticValueAt h i) (positiveQuadraticValueAt h j))
      =
    ∑ i ∈ Finset.Iic j, positiveQuadraticGap h i := by
  classical
  calc
    (∑ i : Fin (positiveQuadraticValues h).card,
        positiveQuadraticGap h i *
          levelIndicator (positiveQuadraticValueAt h i) (positiveQuadraticValueAt h j))
        =
      ∑ i : Fin (positiveQuadraticValues h).card,
        positiveQuadraticGap h i * (if i ≤ j then 1 else 0) := by
        refine Finset.sum_congr rfl ?_
        intro i _hi
        rw [levelIndicator_positiveQuadraticValueAt]
    _ =
      ∑ i : Fin (positiveQuadraticValues h).card,
        if i ≤ j then positiveQuadraticGap h i else 0 := by
        refine Finset.sum_congr rfl ?_
        intro i _hi
        by_cases hij : i ≤ j
        · simp [hij]
        · simp [hij]
    _ =
      ∑ i ∈ (Finset.univ.filter fun i : Fin (positiveQuadraticValues h).card => i ≤ j),
        positiveQuadraticGap h i := by
        rw [Finset.sum_filter]
    _ =
      ∑ i ∈ Finset.Iic j, positiveQuadraticGap h i := by
        rw [Finset.filter_ge_eq_Iic]

theorem image_val_Iic_positiveQuadratic
    (h : V → ℝ) (j : Fin (positiveQuadraticValues h).card) :
    (Finset.Iic j).image (fun i : Fin (positiveQuadraticValues h).card => i.1)
      =
    Finset.range (j.1 + 1) := by
  ext k
  constructor
  · intro hk
    rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
    rw [Finset.mem_range_succ_iff]
    simpa using (Finset.mem_Iic.mp hi : i ≤ j)
  · intro hk
    have hk_le : k ≤ j.1 := Finset.mem_range_succ_iff.mp hk
    have hk_lt : k < (positiveQuadraticValues h).card :=
      Nat.lt_of_le_of_lt hk_le j.2
    refine Finset.mem_image.mpr ⟨⟨k, hk_lt⟩, ?_, rfl⟩
    rw [Finset.mem_Iic]
    exact hk_le

theorem sum_positiveQuadraticGap_Iic
    (h : V → ℝ) (j : Fin (positiveQuadraticValues h).card) :
    (∑ i ∈ Finset.Iic j, positiveQuadraticGap h i)
      =
    positiveQuadraticValueAt h j := by
  have hinj :
      Set.InjOn
        (fun i : Fin (positiveQuadraticValues h).card => i.1)
        (Finset.Iic j) := by
    intro i _hi k _hk hik
    exact Fin.ext hik
  calc
    (∑ i ∈ Finset.Iic j, positiveQuadraticGap h i)
        =
      ∑ i ∈ Finset.Iic j, firstGapPrefix (positiveQuadraticValueSeq h) i.1 := by
        rfl
    _ =
      ∑ k ∈ (Finset.Iic j).image
          (fun i : Fin (positiveQuadraticValues h).card => i.1),
        firstGapPrefix (positiveQuadraticValueSeq h) k := by
        rw [Finset.sum_image hinj]
    _ =
      ∑ k ∈ Finset.range (j.1 + 1),
        firstGapPrefix (positiveQuadraticValueSeq h) k := by
        rw [image_val_Iic_positiveQuadratic h j]
    _ =
      positiveQuadraticValueAt h j :=
        sum_firstGapPrefix_positiveQuadraticValueSeq h j

theorem positiveQuadraticPrefixReconstructs_finite
    (h : V → ℝ) :
    positiveQuadraticPrefixReconstructs h := by
  intro a ha
  have harange :
      a ∈ Set.range ((positiveQuadraticValues h).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact ha
  rcases harange with ⟨j, rfl⟩
  calc
    positiveQuadraticValueAt h j
        =
      ∑ i : Fin (positiveQuadraticValues h).card,
        positiveQuadraticGap h i *
          levelIndicator (positiveQuadraticValueAt h i)
            (positiveQuadraticValueAt h j) := by
        rw [sum_positiveQuadraticGap_levelIndicator_valueAt_eq_Iic]
        exact (sum_positiveQuadraticGap_Iic h j).symm

theorem positiveQuadraticPrefixReconstructsAvailable_finite :
    positiveQuadraticPrefixReconstructsAvailable (V := V) := by
  intro h
  exact positiveQuadraticPrefixReconstructs_finite h

theorem square_mem_positiveQuadraticValues_of_ne_zero
    {h : V → ℝ} {x : V} (hx : h x ≠ 0) :
    h x ^ (2 : ℕ) ∈ positiveQuadraticValues h := by
  unfold positiveQuadraticValues
  rw [Finset.mem_filter]
  refine ⟨by simp, ?_⟩
  exact sq_pos_of_ne_zero hx

theorem square_mem_positiveQuadraticValues_of_pos
    {h : V → ℝ} {x : V} (hx : 0 < h x) :
    h x ^ (2 : ℕ) ∈ positiveQuadraticValues h :=
  square_mem_positiveQuadraticValues_of_ne_zero (ne_of_gt hx)

theorem square_eq_zero_of_not_mem_positiveQuadraticValues
    {h : V → ℝ} {x : V}
    (hx : h x ^ (2 : ℕ) ∉ positiveQuadraticValues h) :
    h x ^ (2 : ℕ) = 0 := by
  unfold positiveQuadraticValues at hx
  rw [Finset.mem_filter] at hx
  have himage :
      h x ^ (2 : ℕ) ∈ Finset.univ.image (fun y : V => h y ^ (2 : ℕ)) := by
    simp
  have hnotpos : ¬0 < h x ^ (2 : ℕ) := by
    intro hpos
    exact hx ⟨himage, hpos⟩
  exact le_antisymm (not_lt.mp hnotpos) (sq_nonneg (h x))

/-- A weighted median has at most half the mass strictly below and strictly above it. -/
def balancedMedian (M : ReversibleKernel V) (f : V → ℝ) (m : ℝ) : Prop :=
  M.setMass (Finset.univ.filter fun x : V => f x < m) ≤ (1 / 2 : ℝ) ∧
    M.setMass (Finset.univ.filter fun x : V => m < f x) ≤ (1 / 2 : ℝ)

/-- Every observable has a balanced weighted median (proved in
`balancedMedianAvailable_finite`). -/
def balancedMedianAvailable (M : ReversibleKernel V) : Prop :=
  ∀ f : V → ℝ, ∃ m : ℝ, M.balancedMedian f m

theorem univ_nonempty (M : ReversibleKernel V) :
    (Finset.univ : Finset V).Nonempty := by
  classical
  by_contra hne
  have hempty : (Finset.univ : Finset V) = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp hne
  have hbad : (0 : ℝ) = 1 := by
    simpa [hempty] using M.π.total
  norm_num at hbad

theorem balancedMedianAvailable_finite [DecidableEq V]
    (M : ReversibleKernel V) :
    M.balancedMedianAvailable := by
  classical
  intro f
  let lowerClosed : ℝ → Finset V := fun t : ℝ =>
    Finset.univ.filter fun x : V => f x ≤ t
  let vals : Finset ℝ := Finset.univ.image f
  let good : Finset ℝ :=
    vals.filter fun t : ℝ => (1 / 2 : ℝ) ≤ M.setMass (lowerClosed t)
  have hgood_nonempty : good.Nonempty := by
    obtain ⟨xmax, hxmax_mem, hxmax⟩ :=
      Finset.exists_max_image (s := (Finset.univ : Finset V)) f M.univ_nonempty
    refine ⟨f xmax, ?_⟩
    have hclosed_univ : lowerClosed (f xmax) = Finset.univ := by
      ext x
      simp [lowerClosed, hxmax x (Finset.mem_univ x)]
    have hmass : (1 / 2 : ℝ) ≤ M.setMass (lowerClosed (f xmax)) := by
      rw [hclosed_univ, M.setMass_univ]
      norm_num
    unfold good vals
    rw [Finset.mem_filter]
    exact ⟨by simp, hmass⟩
  let m : ℝ := good.min' hgood_nonempty
  refine ⟨m, ?_⟩
  have hm_good : m ∈ good := Finset.min'_mem good hgood_nonempty
  have hm_vals : m ∈ vals := (Finset.mem_filter.mp hm_good).1
  have hm_lowerClosed : (1 / 2 : ℝ) ≤ M.setMass (lowerClosed m) :=
    (Finset.mem_filter.mp hm_good).2
  constructor
  · by_contra hlower_not
    have hlower_gt :
        (1 / 2 : ℝ) <
          M.setMass (Finset.univ.filter fun x : V => f x < m) :=
      lt_of_not_ge hlower_not
    let belowVals : Finset ℝ := vals.filter fun t : ℝ => t < m
    have hbelow_nonempty : belowVals.Nonempty := by
      by_contra hbelow_empty
      have hstrict_empty :
          (Finset.univ.filter fun x : V => f x < m) = ∅ := by
        ext x
        constructor
        · intro hx
          rw [Finset.mem_filter] at hx
          have hfx_below : f x ∈ belowVals := by
            unfold belowVals vals
            rw [Finset.mem_filter]
            exact ⟨by simp, hx.2⟩
          exact False.elim (hbelow_empty ⟨f x, hfx_below⟩)
        · intro hx
          simp at hx
      have hmass0 :
          M.setMass (Finset.univ.filter fun x : V => f x < m) = 0 := by
        rw [hstrict_empty]
        rfl
      rw [hmass0] at hlower_gt
      norm_num at hlower_gt
    let t : ℝ := belowVals.max' hbelow_nonempty
    have ht_below : t ∈ belowVals := Finset.max'_mem belowVals hbelow_nonempty
    have ht_vals : t ∈ vals := (Finset.mem_filter.mp ht_below).1
    have ht_lt_m : t < m := (Finset.mem_filter.mp ht_below).2
    have hstrict_subset_closed :
        (Finset.univ.filter fun x : V => f x < m) ⊆ lowerClosed t := by
      intro x hx
      rw [Finset.mem_filter] at hx
      unfold lowerClosed
      rw [Finset.mem_filter]
      have hfx_below : f x ∈ belowVals := by
        unfold belowVals vals
        rw [Finset.mem_filter]
        exact ⟨by simp, hx.2⟩
      exact ⟨Finset.mem_univ x, Finset.le_max' belowVals (f x) hfx_below⟩
    have ht_lowerClosed : (1 / 2 : ℝ) ≤ M.setMass (lowerClosed t) := by
      have hmono := M.setMass_mono hstrict_subset_closed
      linarith
    have ht_good : t ∈ good := by
      unfold good
      rw [Finset.mem_filter]
      exact ⟨ht_vals, ht_lowerClosed⟩
    have hm_le_t : m ≤ t := Finset.min'_le good t ht_good
    linarith
  · have hupper_eq :
        M.setMass (Finset.univ.filter fun x : V => m < f x)
          =
        M.setMass (Finset.univ.filter fun x : V => ¬f x ≤ m) := by
      congr 1
      ext x
      simp [not_le]
    have hnot :=
      M.setMass_filter_not_eq_one_sub (fun x : V => f x ≤ m)
    rw [← hupper_eq] at hnot
    have hupper_nonneg :
        0 ≤ M.setMass (Finset.univ.filter fun x : V => m < f x) :=
      M.setMass_nonneg _
    linarith

theorem positiveSupport_upperPart_setMass_le_of_balancedMedian [DecidableEq V]
    (M : ReversibleKernel V) {f : V → ℝ} {m : ℝ}
    (hmed : M.balancedMedian f m) :
    M.setMass (positiveSupport (upperPart f m)) ≤ (1 / 2 : ℝ) := by
  calc
    M.setMass (positiveSupport (upperPart f m))
        ≤ M.setMass (Finset.univ.filter fun x : V => m < f x) :=
        M.setMass_mono (positiveSupport_upperPart_subset_gt f m)
    _ ≤ (1 / 2 : ℝ) := hmed.2

theorem positiveSupport_lowerPart_setMass_le_of_balancedMedian [DecidableEq V]
    (M : ReversibleKernel V) {f : V → ℝ} {m : ℝ}
    (hmed : M.balancedMedian f m) :
    M.setMass (positiveSupport (lowerPart f m)) ≤ (1 / 2 : ℝ) := by
  calc
    M.setMass (positiveSupport (lowerPart f m))
        ≤ M.setMass (Finset.univ.filter fun x : V => f x < m) :=
        M.setMass_mono (positiveSupport_lowerPart_subset_lt f m)
    _ ≤ (1 / 2 : ℝ) := hmed.1

theorem edgeProbability_abs_setIndicator_diff_avg [DecidableEq V]
    (M : ReversibleKernel V) (S : Finset V) :
    (M.edgeProbability).avg
        (fun e : V × V => |setIndicator S e.1 - setIndicator S e.2|)
      =
    2 * M.boundaryMass S := by
  classical
  rw [M.edgeProbability_avg
    (fun x y : V => |setIndicator S x - setIndicator S y|)]
  let T : Finset V := Finset.univ.filter fun x : V => x ∉ S
  have hinner : ∀ x : V,
      (∑ y : V, M.edgeMass x y * |setIndicator S x - setIndicator S y|)
        =
      if x ∈ S then
        (Finset.univ.filter fun y : V => y ∉ S).sum fun y : V => M.edgeMass x y
      else
        S.sum fun y : V => M.edgeMass x y := by
    intro x
    by_cases hxS : x ∈ S
    · calc
        (∑ y : V, M.edgeMass x y * |setIndicator S x - setIndicator S y|)
            = ∑ y : V, if y ∈ S then 0 else M.edgeMass x y := by
            refine Finset.sum_congr rfl ?_
            intro y _hy
            by_cases hyS : y ∈ S
            · simp [setIndicator, hxS, hyS]
            · simp [setIndicator, hxS, hyS]
        _ = (Finset.univ.filter fun y : V => y ∉ S).sum
              fun y : V => M.edgeMass x y := by
            calc
              (∑ y : V, if y ∈ S then 0 else M.edgeMass x y)
                  = ∑ y : V, if y ∉ S then M.edgeMass x y else 0 := by
                  refine Finset.sum_congr rfl ?_
                  intro y _hy
                  by_cases hyS : y ∈ S
                  · simp [hyS]
                  · simp [hyS]
              _ = (Finset.univ.filter fun y : V => y ∉ S).sum
                    fun y : V => M.edgeMass x y := by
                  rw [← Finset.sum_filter]
        _ = if x ∈ S then
              (Finset.univ.filter fun y : V => y ∉ S).sum
                fun y : V => M.edgeMass x y
            else
              S.sum fun y : V => M.edgeMass x y := by
            simp [hxS]
    · calc
        (∑ y : V, M.edgeMass x y * |setIndicator S x - setIndicator S y|)
            = ∑ y : V, if y ∈ S then M.edgeMass x y else 0 := by
            refine Finset.sum_congr rfl ?_
            intro y _hy
            by_cases hyS : y ∈ S
            · simp [setIndicator, hxS, hyS]
            · simp [setIndicator, hxS, hyS]
        _ = S.sum fun y : V => M.edgeMass x y := by
            rw [← Finset.sum_filter]
            simp
        _ = if x ∈ S then
              (Finset.univ.filter fun y : V => y ∉ S).sum
                fun y : V => M.edgeMass x y
            else
              S.sum fun y : V => M.edgeMass x y := by
            simp [hxS]
  have hsplit :
      (∑ x : V, ∑ y : V,
          M.edgeMass x y * |setIndicator S x - setIndicator S y|)
        =
      M.boundaryMass S +
        T.sum fun x : V => S.sum fun y : V => M.edgeMass x y := by
    unfold boundaryMass
    calc
      (∑ x : V, ∑ y : V,
          M.edgeMass x y * |setIndicator S x - setIndicator S y|)
          =
        ∑ x : V,
          if x ∈ S then
            (Finset.univ.filter fun y : V => y ∉ S).sum fun y : V => M.edgeMass x y
          else
            S.sum fun y : V => M.edgeMass x y := by
          refine Finset.sum_congr rfl ?_
          intro x _hx
          exact hinner x
      _ =
        S.sum (fun x : V =>
          (Finset.univ.filter fun y : V => y ∉ S).sum fun y : V => M.edgeMass x y) +
          T.sum fun x : V => S.sum fun y : V => M.edgeMass x y := by
          let A : V → ℝ := fun x : V =>
            (Finset.univ.filter fun y : V => y ∉ S).sum fun y : V => M.edgeMass x y
          let B : V → ℝ := fun x : V => S.sum fun y : V => M.edgeMass x y
          have hdecomp :
              (∑ x : V, if x ∈ S then A x else B x)
                =
              (∑ x : V, if x ∈ S then A x else 0) +
                (∑ x : V, if x ∈ S then 0 else B x) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl ?_
            intro x _hx
            by_cases hxS : x ∈ S
            · simp [hxS]
            · simp [hxS]
          have hleft :
              (∑ x : V, if x ∈ S then A x else 0) = S.sum A := by
            rw [← Finset.sum_filter]
            simp
          have hright :
              (∑ x : V, if x ∈ S then 0 else B x) = T.sum B := by
            unfold T
            calc
              (∑ x : V, if x ∈ S then 0 else B x)
                  = ∑ x : V, if x ∉ S then B x else 0 := by
                  refine Finset.sum_congr rfl ?_
                  intro x _hx
                  by_cases hxS : x ∈ S
                  · simp [hxS]
                  · simp [hxS]
              _ = (Finset.univ.filter fun x : V => x ∉ S).sum B := by
                  rw [← Finset.sum_filter]
          simpa [A, B] using hdecomp.trans (by rw [hleft, hright])
  have hswap :
      T.sum (fun x : V => S.sum fun y : V => M.edgeMass x y)
        =
      M.boundaryMass S := by
    unfold boundaryMass T
    calc
      (Finset.univ.filter fun x : V => x ∉ S).sum
          (fun x : V => S.sum fun y : V => M.edgeMass x y)
          =
        S.sum fun y : V =>
          (Finset.univ.filter fun x : V => x ∉ S).sum fun x : V => M.edgeMass x y := by
          rw [Finset.sum_comm]
      _ =
        S.sum fun y : V =>
          (Finset.univ.filter fun x : V => x ∉ S).sum fun x : V => M.edgeMass y x := by
          refine Finset.sum_congr rfl ?_
          intro y _hy
          refine Finset.sum_congr rfl ?_
          intro x _hx
          exact M.edgeMass_swap x y
  calc
    (∑ x : V, ∑ y : V,
        M.edgeMass x y * |setIndicator S x - setIndicator S y|)
        = M.boundaryMass S +
          T.sum (fun x : V => S.sum fun y : V => M.edgeMass x y) := hsplit
    _ = M.boundaryMass S + M.boundaryMass S := by rw [hswap]
    _ = 2 * M.boundaryMass S := by ring

theorem edgeProbability_left_avg (M : ReversibleKernel V) (f : V → ℝ) :
    (M.edgeProbability).avg (fun e : V × V => f e.1) = M.π.avg f := by
  classical
  rw [show (M.edgeProbability).avg (fun e : V × V => f e.1)
      = ∑ x : V, ∑ y : V, M.edgeMass x y * f x from
    M.edgeProbability_avg (fun x _y => f x)]
  unfold FiniteProbabilityMass.avg
  calc
    (∑ x : V, ∑ y : V, M.edgeMass x y * f x)
        = ∑ x : V, (∑ y : V, M.edgeMass x y) * f x := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        rw [Finset.sum_mul]
    _ = ∑ x : V, M.π.weight x * f x := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        rw [M.outgoing_edgeMass_sum x]

theorem edgeProbability_right_avg (M : ReversibleKernel V) (f : V → ℝ) :
    (M.edgeProbability).avg (fun e : V × V => f e.2) = M.π.avg f := by
  classical
  rw [show (M.edgeProbability).avg (fun e : V × V => f e.2)
      = ∑ x : V, ∑ y : V, M.edgeMass x y * f y from
    M.edgeProbability_avg (fun _x y => f y)]
  unfold FiniteProbabilityMass.avg
  calc
    (∑ x : V, ∑ y : V, M.edgeMass x y * f y)
        = ∑ y : V, ∑ x : V, M.edgeMass x y * f y := by
        rw [Finset.sum_comm]
    _ = ∑ y : V, (∑ x : V, M.edgeMass x y) * f y := by
        refine Finset.sum_congr rfl ?_
        intro y _hy
        rw [Finset.sum_mul]
    _ = ∑ y : V, M.π.weight y * f y := by
        refine Finset.sum_congr rfl ?_
        intro y _hy
        rw [M.incoming_edgeMass_sum y]

theorem dirichlet_nonneg (M : ReversibleKernel V) (f : V → ℝ) :
    0 ≤ M.dirichlet f := by
  unfold dirichlet
  refine mul_nonneg ?_ ?_
  · norm_num
  · exact Finset.sum_nonneg fun x _hx =>
      Finset.sum_nonneg fun y _hy =>
        mul_nonneg (M.edgeMass_nonneg x y) (sq_nonneg (f x - f y))

theorem dirichlet_const (M : ReversibleKernel V) (c : ℝ) :
    M.dirichlet (fun _ : V => c) = 0 := by
  unfold dirichlet
  simp

theorem edgeMass_le_boundaryMass_of_mem_notMem [DecidableEq V]
    (M : ReversibleKernel V) (S : Finset V) {u v : V}
    (hu : u ∈ S) (hv : v ∉ S) :
    M.edgeMass u v ≤ M.boundaryMass S := by
  classical
  unfold boundaryMass
  let inner : V → ℝ := fun x : V =>
    (Finset.univ.filter fun y : V => y ∉ S).sum fun y : V => M.edgeMass x y
  have hinner_nonneg : ∀ x : V, 0 ≤ inner x := by
    intro x
    unfold inner
    exact Finset.sum_nonneg fun y _hy => M.edgeMass_nonneg x y
  have hv_filter : v ∈ Finset.univ.filter (fun y : V => y ∉ S) := by
    simp [hv]
  have hedge_inner : M.edgeMass u v ≤ inner u := by
    unfold inner
    exact Finset.single_le_sum
      (fun y _hy => M.edgeMass_nonneg u y) hv_filter
  have hinner_boundary : inner u ≤ S.sum inner :=
    Finset.single_le_sum (fun x _hx => hinner_nonneg x) hu
  exact hedge_inner.trans hinner_boundary

theorem dirichlet_add_const (M : ReversibleKernel V) (f : V → ℝ) (c : ℝ) :
    M.dirichlet (fun x : V => f x + c) = M.dirichlet f := by
  unfold dirichlet
  refine congrArg ((fun t : ℝ => (1 / 2 : ℝ) * t)) ?_
  refine Finset.sum_congr rfl ?_
  intro x _hx
  refine Finset.sum_congr rfl ?_
  intro y _hy
  ring

theorem dirichlet_add_le_of_pointwise_diff_sq
    (M : ReversibleKernel V) (f g h : V → ℝ)
    (hpoint : ∀ x y : V,
      (g x - g y) ^ (2 : ℕ) + (h x - h y) ^ (2 : ℕ)
        ≤ (f x - f y) ^ (2 : ℕ)) :
    M.dirichlet g + M.dirichlet h ≤ M.dirichlet f := by
  let Sg : ℝ :=
    ∑ x : V, ∑ y : V, M.edgeMass x y * (g x - g y) ^ (2 : ℕ)
  let Sh : ℝ :=
    ∑ x : V, ∑ y : V, M.edgeMass x y * (h x - h y) ^ (2 : ℕ)
  let Sf : ℝ :=
    ∑ x : V, ∑ y : V, M.edgeMass x y * (f x - f y) ^ (2 : ℕ)
  have hsum : Sg + Sh ≤ Sf := by
    calc
      Sg + Sh
          =
        ∑ x : V, ∑ y : V,
          (M.edgeMass x y * (g x - g y) ^ (2 : ℕ) +
            M.edgeMass x y * (h x - h y) ^ (2 : ℕ)) := by
          unfold Sg Sh
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          intro x _hx
          rw [← Finset.sum_add_distrib]
      _ ≤ Sf := by
          unfold Sf
          refine Finset.sum_le_sum ?_
          intro x _hx
          refine Finset.sum_le_sum ?_
          intro y _hy
          have hedge : 0 ≤ M.edgeMass x y := M.edgeMass_nonneg x y
          have hp := hpoint x y
          nlinarith
  unfold dirichlet
  change (1 / 2 : ℝ) * Sg + (1 / 2 : ℝ) * Sh ≤ (1 / 2 : ℝ) * Sf
  calc
    (1 / 2 : ℝ) * Sg + (1 / 2 : ℝ) * Sh
        = (1 / 2 : ℝ) * (Sg + Sh) := by ring
    _ ≤ (1 / 2 : ℝ) * Sf :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)

theorem dirichlet_upperPart_add_lowerPart_le
    (M : ReversibleKernel V) (f : V → ℝ) (m : ℝ) :
    M.dirichlet (upperPart f m) + M.dirichlet (lowerPart f m) ≤ M.dirichlet f := by
  refine M.dirichlet_add_le_of_pointwise_diff_sq f (upperPart f m) (lowerPart f m) ?_
  intro x y
  unfold upperPart lowerPart
  have h :=
    posPart_diff_sq_add_negPart_diff_sq_le (f x - m) (f y - m)
  have hdiff : (f x - m) - (f y - m) = f x - f y := by ring
  rwa [hdiff] at h

theorem apply_preserves_mean (M : ReversibleKernel V) (f : V → ℝ) :
    M.π.avg (M.apply f) = M.π.avg f := by
  classical
  unfold apply FiniteProbabilityMass.avg
  calc
    (∑ x : V, M.π.weight x * ∑ y : V, M.K x y * f y)
        = ∑ x : V, ∑ y : V, M.edgeMass x y * f y := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro y _hy
        unfold edgeMass
        ring
    _ = ∑ y : V, ∑ x : V, M.edgeMass x y * f y := by
        rw [Finset.sum_comm]
    _ = ∑ y : V, M.π.weight y * f y := by
        refine Finset.sum_congr rfl ?_
        intro y _hy
        calc
          (∑ x : V, M.edgeMass x y * f y)
              = (∑ x : V, M.edgeMass x y) * f y := by
              rw [Finset.sum_mul]
          _ = M.π.weight y * f y := by
              rw [M.incoming_edgeMass_sum y]

theorem inner_apply_eq_edgeProbability_avg
    (M : ReversibleKernel V) (f g : V → ℝ) :
    M.inner f (M.apply g)
      =
    (M.edgeProbability).avg (fun e : V × V => f e.1 * g e.2) := by
  classical
  rw [show (M.edgeProbability).avg (fun e : V × V => f e.1 * g e.2)
      = ∑ x : V, ∑ y : V, M.edgeMass x y * (f x * g y) from
    M.edgeProbability_avg (fun x y => f x * g y)]
  unfold inner apply FiniteProbabilityMass.avg
  calc
    (∑ x : V, M.π.weight x * (f x * (∑ y : V, M.K x y * g y)))
        =
      ∑ x : V, ∑ y : V, M.edgeMass x y * (f x * g y) := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        calc
          M.π.weight x * (f x * (∑ y : V, M.K x y * g y))
              =
            M.π.weight x * (∑ y : V, f x * (M.K x y * g y)) := by
              congr 1
              rw [Finset.mul_sum]
          _ = ∑ y : V, M.π.weight x * (f x * (M.K x y * g y)) := by
              rw [Finset.mul_sum]
          _ = ∑ y : V, M.edgeMass x y * (f x * g y) := by
              refine Finset.sum_congr rfl ?_
              intro y _hy
              unfold edgeMass
              ring
    _ = ∑ x : V, ∑ y : V, M.edgeMass x y * (f x * g y) := rfl

theorem edgeProbability_mul_left_right_sum
    (M : ReversibleKernel V) (f g : V → ℝ) :
    (M.edgeProbability).avg (fun e : V × V => f e.1 * g e.2)
      =
    ∑ x : V, ∑ y : V, M.edgeMass x y * (f x * g y) := by
  exact M.edgeProbability_avg (fun x y => f x * g y)

theorem dirichlet_eq_secondMoment_sub_inner_apply
    (M : ReversibleKernel V) (f : V → ℝ) :
    M.dirichlet f = M.π.secondMoment f - M.inner f (M.apply f) := by
  classical
  have hleft :
      (∑ x : V, ∑ y : V, M.edgeMass x y * f x ^ (2 : ℕ))
        = M.π.secondMoment f := by
    unfold FiniteProbabilityMass.secondMoment FiniteProbabilityMass.avg
    calc
      (∑ x : V, ∑ y : V, M.edgeMass x y * f x ^ (2 : ℕ))
          = ∑ x : V, (∑ y : V, M.edgeMass x y) * f x ^ (2 : ℕ) := by
          refine Finset.sum_congr rfl ?_
          intro x _hx
          rw [Finset.sum_mul]
      _ = ∑ x : V, M.π.weight x * f x ^ (2 : ℕ) := by
          refine Finset.sum_congr rfl ?_
          intro x _hx
          rw [M.outgoing_edgeMass_sum x]
  have hright :
      (∑ x : V, ∑ y : V, M.edgeMass x y * f y ^ (2 : ℕ))
        = M.π.secondMoment f := by
    unfold FiniteProbabilityMass.secondMoment FiniteProbabilityMass.avg
    calc
      (∑ x : V, ∑ y : V, M.edgeMass x y * f y ^ (2 : ℕ))
          = ∑ y : V, ∑ x : V, M.edgeMass x y * f y ^ (2 : ℕ) := by
          rw [Finset.sum_comm]
      _ = ∑ y : V, (∑ x : V, M.edgeMass x y) * f y ^ (2 : ℕ) := by
          refine Finset.sum_congr rfl ?_
          intro y _hy
          rw [Finset.sum_mul]
      _ = ∑ y : V, M.π.weight y * f y ^ (2 : ℕ) := by
          refine Finset.sum_congr rfl ?_
          intro y _hy
          rw [M.incoming_edgeMass_sum y]
  have hinner :
      M.inner f (M.apply f)
        = ∑ x : V, ∑ y : V, M.edgeMass x y * (f x * f y) := by
    calc
      M.inner f (M.apply f)
          = (M.edgeProbability).avg (fun e : V × V => f e.1 * f e.2) := by
          exact M.inner_apply_eq_edgeProbability_avg f f
      _ = ∑ x : V, ∑ y : V, M.edgeMass x y * (f x * f y) := by
          exact M.edgeProbability_mul_left_right_sum f f
  unfold dirichlet
  rw [hinner]
  calc
    (1 / 2 : ℝ) *
        (∑ x : V, ∑ y : V, M.edgeMass x y * (f x - f y) ^ (2 : ℕ))
        =
      (1 / 2 : ℝ) *
        ((∑ x : V, ∑ y : V, M.edgeMass x y * f x ^ (2 : ℕ)) +
          (∑ x : V, ∑ y : V, M.edgeMass x y * f y ^ (2 : ℕ)) -
          2 * (∑ x : V, ∑ y : V, M.edgeMass x y * (f x * f y))) := by
        congr 1
        calc
          (∑ x : V, ∑ y : V, M.edgeMass x y * (f x - f y) ^ (2 : ℕ))
              =
            ∑ x : V, ∑ y : V,
              (M.edgeMass x y * f x ^ (2 : ℕ) +
                M.edgeMass x y * f y ^ (2 : ℕ) -
                2 * (M.edgeMass x y * (f x * f y))) := by
              refine Finset.sum_congr rfl ?_
              intro x _hx
              refine Finset.sum_congr rfl ?_
              intro y _hy
              ring
          _ =
            (∑ x : V, ∑ y : V, M.edgeMass x y * f x ^ (2 : ℕ)) +
              (∑ x : V, ∑ y : V, M.edgeMass x y * f y ^ (2 : ℕ)) -
              2 * (∑ x : V, ∑ y : V, M.edgeMass x y * (f x * f y)) := by
              simp_rw [sub_eq_add_neg, Finset.sum_add_distrib,
                Finset.sum_neg_distrib, Finset.mul_sum]
    _ = M.π.secondMoment f - ∑ x : V, ∑ y : V, M.edgeMass x y * (f x * f y) := by
        rw [hleft, hright]
        ring

theorem inner_apply_le_of_spectralGapAtLeast
    (M : ReversibleKernel V) {γ : ℝ} (hgap : M.spectralGapAtLeast γ)
    (f : V → ℝ) (hf : M.mean f = 0) :
    M.inner f (M.apply f) ≤ (1 - γ) * M.π.secondMoment f := by
  have hgapf := hgap f hf
  rw [M.dirichlet_eq_secondMoment_sub_inner_apply f] at hgapf
  linarith

theorem variance_nonneg (M : ReversibleKernel V) (f : V → ℝ) :
    0 ≤ M.variance f := by
  unfold variance
  exact M.π.avg_nonneg fun x : V => sq_nonneg (f x - M.mean f)

theorem variance_eq_secondMoment_of_mean_zero
    (M : ReversibleKernel V) (f : V → ℝ) (hf : M.mean f = 0) :
    M.variance f = M.π.secondMoment f := by
  have hf' : M.π.avg f = 0 := by
    exact hf
  unfold variance mean FiniteProbabilityMass.secondMoment
  rw [hf']
  simp

theorem avg_const_mul (M : ReversibleKernel V) (a : ℝ) (f : V → ℝ) :
    M.π.avg (fun x : V => a * f x) = a * M.π.avg f := by
  unfold FiniteProbabilityMass.avg
  calc
    (∑ x : V, M.π.weight x * (a * f x))
        = ∑ x : V, a * (M.π.weight x * f x) := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        ring
    _ = a * ∑ x : V, M.π.weight x * f x := by
        rw [Finset.mul_sum]

theorem avg_centered_eq_zero (M : ReversibleKernel V) (f : V → ℝ) :
    M.π.avg (fun x : V => f x - M.mean f) = 0 := by
  rw [M.π.avg_sub_const f (M.mean f)]
  unfold mean
  ring

theorem centeredSecondMoment_eq_variance_add_sq
    (M : ReversibleKernel V) (f : V → ℝ) (c : ℝ) :
    M.π.avg (fun x : V => (f x - c) ^ (2 : ℕ))
      =
    M.variance f + (M.mean f - c) ^ (2 : ℕ) := by
  let μ := M.mean f
  have hcenter : M.π.avg (fun x : V => f x - μ) = 0 := by
    unfold μ
    exact M.avg_centered_eq_zero f
  calc
    M.π.avg (fun x : V => (f x - c) ^ (2 : ℕ))
        =
      M.π.avg
        (fun x : V =>
          (f x - μ) ^ (2 : ℕ) +
            (2 * (μ - c)) * (f x - μ) +
            (μ - c) ^ (2 : ℕ)) := by
        refine congrArg (M.π.avg) ?_
        funext x
        ring
    _ =
      M.π.avg (fun x : V => (f x - μ) ^ (2 : ℕ)) +
        M.π.avg (fun x : V => (2 * (μ - c)) * (f x - μ)) +
        M.π.avg (fun _x : V => (μ - c) ^ (2 : ℕ)) := by
        rw [M.π.avg_add]
        rw [M.π.avg_add]
    _ =
      M.π.avg (fun x : V => (f x - μ) ^ (2 : ℕ)) +
        (2 * (μ - c)) * M.π.avg (fun x : V => f x - μ) +
        (μ - c) ^ (2 : ℕ) := by
        rw [M.avg_const_mul]
        rw [M.π.avg_const]
    _ = M.variance f + (M.mean f - c) ^ (2 : ℕ) := by
        rw [hcenter]
        unfold variance μ
        ring

theorem variance_le_centeredSecondMoment
    (M : ReversibleKernel V) (f : V → ℝ) (c : ℝ) :
    M.variance f ≤ M.π.avg (fun x : V => (f x - c) ^ (2 : ℕ)) := by
  rw [M.centeredSecondMoment_eq_variance_add_sq f c]
  exact le_add_of_nonneg_right (sq_nonneg (M.mean f - c))

theorem centeredSecondMoment_eq_upper_add_lower
    (M : ReversibleKernel V) (f : V → ℝ) (m : ℝ) :
    M.π.avg (fun x : V => (f x - m) ^ (2 : ℕ))
      =
    M.π.secondMoment (upperPart f m) +
      M.π.secondMoment (lowerPart f m) := by
  unfold FiniteProbabilityMass.secondMoment upperPart lowerPart
  rw [← M.π.avg_add]
  refine congrArg (M.π.avg) ?_
  funext x
  exact sq_eq_posPart_sq_add_negPart_sq (f x - m)

theorem spectralGapAtLeast_of_poincareAtLeast
    (M : ReversibleKernel V) {γ : ℝ} (hM : M.poincareAtLeast γ) :
    M.spectralGapAtLeast γ := by
  intro f hf
  have hvar := M.variance_eq_secondMoment_of_mean_zero f hf
  rw [← hvar]
  exact hM f

theorem cheegerInequalityAt.poincareAtLeast
    (M : ReversibleKernel V) {Φ : ℝ} (hM : M.cheegerInequalityAt Φ) :
    M.poincareAtLeast (Φ ^ (2 : ℕ) / 2) := by
  exact hM

theorem cheegerInequalityAt.spectralGapAtLeast
    (M : ReversibleKernel V) {Φ : ℝ} (hM : M.cheegerInequalityAt Φ) :
    M.spectralGapAtLeast (Φ ^ (2 : ℕ) / 2) :=
  M.spectralGapAtLeast_of_poincareAtLeast hM.poincareAtLeast

/--
The quadratic coarea lower bound used in the standard proof of Cheeger's inequality:
`2 Φ 𝔼_π[h^2] ≤ 𝔼_{(x,y)}|h(x)^2 - h(y)^2|`, the expectation on the right over the stationary edge
distribution `edgeProbability`. For a nonnegative `h` supported on mass at most `1/2` it follows by
integrating the conductance bound over the superlevel sets of `h^2`.
-/
def quadraticCoareaLowerBound (M : ReversibleKernel V) (Φ : ℝ) (h : V → ℝ) : Prop :=
  2 * Φ * M.π.secondMoment h ≤
    (M.edgeProbability).avg
      (fun e : V × V => |h e.1 ^ (2 : ℕ) - h e.2 ^ (2 : ℕ)|)

theorem edgeProbability_abs_setIndicator_sq_diff_avg [DecidableEq V]
    (M : ReversibleKernel V) (S : Finset V) :
    (M.edgeProbability).avg
        (fun e : V × V =>
          |setIndicator S e.1 ^ (2 : ℕ) - setIndicator S e.2 ^ (2 : ℕ)|)
      =
    2 * M.boundaryMass S := by
  classical
  calc
    (M.edgeProbability).avg
        (fun e : V × V =>
          |setIndicator S e.1 ^ (2 : ℕ) - setIndicator S e.2 ^ (2 : ℕ)|)
        =
      (M.edgeProbability).avg
        (fun e : V × V => |setIndicator S e.1 - setIndicator S e.2|) := by
        unfold FiniteProbabilityMass.avg
        refine Finset.sum_congr rfl ?_
        intro e _he
        by_cases hx : e.1 ∈ S
        · by_cases hy : e.2 ∈ S
          · simp [setIndicator, hx, hy]
          · simp [setIndicator, hx, hy]
        · by_cases hy : e.2 ∈ S
          · simp [setIndicator, hx, hy]
          · simp [setIndicator, hx, hy]
    _ = 2 * M.boundaryMass S :=
        M.edgeProbability_abs_setIndicator_diff_avg S

theorem quadraticCoareaLowerBound_setIndicator [DecidableEq V]
    (M : ReversibleKernel V) {Φ : ℝ} (hcond : M.conductanceAtLeast Φ)
    (S : Finset V) (hSle : M.setMass S ≤ (1 / 2 : ℝ)) :
    M.quadraticCoareaLowerBound Φ (setIndicator S) := by
  unfold quadraticCoareaLowerBound
  rw [M.secondMoment_setIndicator S,
    M.edgeProbability_abs_setIndicator_sq_diff_avg S]
  have hboundary :
      Φ * M.setMass S ≤ M.boundaryMass S :=
    conductanceAtLeast.boundaryMass_ge M hcond S hSle
  nlinarith

/--
Finite layer-cake data for a nonnegative median piece.

It is built from the finitely many superlevel sets of `h^2`.
The fields record exactly the two coarea identities needed in Cheeger's proof:
the second moment as a weighted sum of level-set masses, and the directed
edge variation as twice the weighted sum of their boundary masses.  Each layer
set is already required to have stationary mass at most `1/2`, so conductance
can be applied layer by layer.
-/
structure QuadraticLayerCake [DecidableEq V]
    (M : ReversibleKernel V) (h : V → ℝ) where
  ι : Type
  fintype : Fintype ι
  width : ι → ℝ
  set : ι → Finset V
  width_nonneg : ∀ i : ι, 0 ≤ width i
  setMass_le_half : ∀ i : ι, M.setMass (set i) ≤ (1 / 2 : ℝ)
  secondMoment_eq :
    letI := fintype
    M.π.secondMoment h = ∑ i : ι, width i * M.setMass (set i)
  edgeAbs_eq :
    letI := fintype
    (M.edgeProbability).avg
        (fun e : V × V => |h e.1 ^ (2 : ℕ) - h e.2 ^ (2 : ℕ)|)
      =
    2 * ∑ i : ι, width i * M.boundaryMass (set i)

/--
Pointwise finite layer-cake data: `h^2` is a nonnegative linear combination of nested cut
indicators, and every edge difference of `h^2` is the corresponding sum of cut crossing
indicators.  The sorted superlevel decomposition produces it
(`QuadraticLevelDecomposition.toPointwiseQuadraticLayerCake`).
-/
structure PointwiseQuadraticLayerCake [DecidableEq V]
    (M : ReversibleKernel V) (h : V → ℝ) where
  ι : Type
  fintype : Fintype ι
  width : ι → ℝ
  set : ι → Finset V
  width_nonneg : ∀ i : ι, 0 ≤ width i
  setMass_le_half : ∀ i : ι, M.setMass (set i) ≤ (1 / 2 : ℝ)
  secondMoment_pointwise :
    letI := fintype
    ∀ x : V,
      h x ^ (2 : ℕ) = ∑ i : ι, width i * setIndicator (set i) x
  edgeAbs_pointwise :
    letI := fintype
    ∀ x y : V,
      |h x ^ (2 : ℕ) - h y ^ (2 : ℕ)|
        =
      ∑ i : ι,
        width i * |setIndicator (set i) x - setIndicator (set i) y|

/--
A finite level decomposition of the values of `h^2`: positive levels and nonnegative widths such
that `0` and every positive value `a` of `h^2` satisfy `a = ∑ᵢ widthᵢ · 𝟙[levelᵢ ≤ a]`.
`sortedGapQuadraticLevelDecomposition` builds one from the increasing enumeration of
`positiveQuadraticValues h` and the adjacent gaps.
-/
structure QuadraticLevelDecomposition
    (h : V → ℝ) where
  ι : Type
  fintype : Fintype ι
  level : ι → ℝ
  width : ι → ℝ
  width_nonneg : ∀ i : ι, 0 ≤ width i
  level_pos : ∀ i : ι, 0 < level i
  reconstruct :
    letI := fintype
    ∀ a : ℝ, a = 0 ∨ a ∈ positiveQuadraticValues h →
      a = ∑ i : ι, width i * levelIndicator (level i) a

/-- The empty level decomposition, for an `h` with no positive values of `h^2` (so `h = 0`). -/
def emptyQuadraticLevelDecomposition
    (h : V → ℝ) (hempty : positiveQuadraticValues h = ∅) :
    QuadraticLevelDecomposition h where
  ι := PEmpty
  fintype := inferInstance
  level e := PEmpty.elim e
  width e := PEmpty.elim e
  width_nonneg e := PEmpty.elim e
  level_pos e := PEmpty.elim e
  reconstruct := by
    intro a ha
    cases ha with
    | inl hzero =>
        rw [hzero]
        simp
    | inr ha_mem =>
        rw [hempty] at ha_mem
        simp at ha_mem

/-- Every `h : V → ℝ` has a level decomposition of `h^2` (proved in
`quadraticLevelDecompositionAvailable_finite`). -/
def quadraticLevelDecompositionAvailable : Prop :=
  ∀ h : V → ℝ, Nonempty (QuadraticLevelDecomposition h)

/-- The level decomposition of `h^2` with levels the sorted positive values of `h^2` and widths
their successive gaps. -/
def sortedGapQuadraticLevelDecomposition
    (h : V → ℝ) (hprefix : positiveQuadraticPrefixReconstructs h) :
    QuadraticLevelDecomposition h where
  ι := Fin (positiveQuadraticValues h).card
  fintype := inferInstance
  level := positiveQuadraticValueAt h
  width := positiveQuadraticGap h
  width_nonneg := positiveQuadraticGap_nonneg h
  level_pos := positiveQuadraticValueAt_pos h
  reconstruct := by
    intro a ha
    cases ha with
    | inl hzero =>
        rw [hzero]
        refine Eq.symm ?_
        exact Finset.sum_eq_zero fun i _hi => by
          rw [levelIndicator_zero_of_pos (positiveQuadraticValueAt_pos h i)]
          ring
    | inr ha_mem =>
        exact hprefix a ha_mem

theorem quadraticLevelDecompositionAvailable_of_prefix
    (hprefix : positiveQuadraticPrefixReconstructsAvailable (V := V)) :
    quadraticLevelDecompositionAvailable (V := V) := by
  intro h
  exact ⟨sortedGapQuadraticLevelDecomposition h (hprefix h)⟩

theorem quadraticLevelDecompositionAvailable_finite :
    quadraticLevelDecompositionAvailable (V := V) := by
  exact quadraticLevelDecompositionAvailable_of_prefix
    (positiveQuadraticPrefixReconstructsAvailable_finite (V := V))

/-- A level decomposition of `h^2` gives pointwise layer-cake data with layers the superlevel sets
of `h^2`, when `h` is nonnegative with positive support of mass at most `1/2`. -/
def QuadraticLevelDecomposition.toPointwiseQuadraticLayerCake [DecidableEq V]
    (M : ReversibleKernel V) (h : V → ℝ)
    (hnonneg : ∀ x : V, 0 ≤ h x)
    (hsupport : M.setMass (positiveSupport h) ≤ (1 / 2 : ℝ))
    (D : QuadraticLevelDecomposition h) :
    PointwiseQuadraticLayerCake M h where
  ι := D.ι
  fintype := D.fintype
  width := D.width
  set i := quadraticSuperlevel h (D.level i)
  width_nonneg := D.width_nonneg
  setMass_le_half := by
    intro i
    exact M.setMass_quadraticSuperlevel_le_of_support hnonneg (D.level_pos i) hsupport
  secondMoment_pointwise := by
    classical
    let := D.fintype
    intro x
    have hx_reconstruct :
        h x ^ (2 : ℕ)
          =
        ∑ i : D.ι, D.width i * levelIndicator (D.level i) (h x ^ (2 : ℕ)) := by
      by_cases hx : h x ^ (2 : ℕ) ∈ positiveQuadraticValues h
      · exact D.reconstruct (h x ^ (2 : ℕ)) (Or.inr hx)
      · exact D.reconstruct (h x ^ (2 : ℕ))
          (Or.inl (square_eq_zero_of_not_mem_positiveQuadraticValues hx))
    calc
      h x ^ (2 : ℕ)
          =
        ∑ i : D.ι, D.width i * levelIndicator (D.level i) (h x ^ (2 : ℕ)) :=
        hx_reconstruct
      _ =
        ∑ i : D.ι, D.width i * setIndicator (quadraticSuperlevel h (D.level i)) x := by
        refine Finset.sum_congr rfl ?_
        intro i _hi
        congr 1
        simp [levelIndicator, setIndicator, quadraticSuperlevel]
  edgeAbs_pointwise := by
    classical
    let := D.fintype
    intro x y
    have hx_reconstruct :
        h x ^ (2 : ℕ)
          =
        ∑ i : D.ι, D.width i * levelIndicator (D.level i) (h x ^ (2 : ℕ)) := by
      by_cases hx : h x ^ (2 : ℕ) ∈ positiveQuadraticValues h
      · exact D.reconstruct (h x ^ (2 : ℕ)) (Or.inr hx)
      · exact D.reconstruct (h x ^ (2 : ℕ))
          (Or.inl (square_eq_zero_of_not_mem_positiveQuadraticValues hx))
    have hy_reconstruct :
        h y ^ (2 : ℕ)
          =
        ∑ i : D.ι, D.width i * levelIndicator (D.level i) (h y ^ (2 : ℕ)) := by
      by_cases hy : h y ^ (2 : ℕ) ∈ positiveQuadraticValues h
      · exact D.reconstruct (h y ^ (2 : ℕ)) (Or.inr hy)
      · exact D.reconstruct (h y ^ (2 : ℕ))
          (Or.inl (square_eq_zero_of_not_mem_positiveQuadraticValues hy))
    calc
      |h x ^ (2 : ℕ) - h y ^ (2 : ℕ)|
          =
        ∑ i : D.ι,
          D.width i *
            |levelIndicator (D.level i) (h x ^ (2 : ℕ)) -
              levelIndicator (D.level i) (h y ^ (2 : ℕ))| := by
          exact sum_weighted_levelIndicator_abs_sub_eq_abs
            D.level D.width hx_reconstruct hy_reconstruct
      _ =
        ∑ i : D.ι,
          D.width i *
            |setIndicator (quadraticSuperlevel h (D.level i)) x -
              setIndicator (quadraticSuperlevel h (D.level i)) y| := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          simp [levelIndicator, setIndicator, quadraticSuperlevel]

/-- Pointwise layer-cake data yields the two averaged identities of `QuadraticLayerCake`, by
averaging over `π` and over the stationary edge distribution. -/
def PointwiseQuadraticLayerCake.toQuadraticLayerCake [DecidableEq V]
    (M : ReversibleKernel V) (h : V → ℝ)
    (W : PointwiseQuadraticLayerCake M h) :
    QuadraticLayerCake M h where
  ι := W.ι
  fintype := W.fintype
  width := W.width
  set := W.set
  width_nonneg := W.width_nonneg
  setMass_le_half := W.setMass_le_half
  secondMoment_eq := by
    classical
    let := W.fintype
    calc
      M.π.secondMoment h
          =
        M.π.avg
          (fun x : V => ∑ i : W.ι, W.width i * setIndicator (W.set i) x) := by
          unfold FiniteProbabilityMass.secondMoment
          refine congrArg M.π.avg ?_
          funext x
          exact W.secondMoment_pointwise x
      _ =
        ∑ i : W.ι, W.width i * M.π.avg (setIndicator (W.set i)) := by
          exact finiteProbabilityMass_avg_fintype_weighted_sum
            M.π W.width (fun i x => setIndicator (W.set i) x)
      _ = ∑ i : W.ι, W.width i * M.setMass (W.set i) := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          rw [M.avg_setIndicator]
  edgeAbs_eq := by
    classical
    let := W.fintype
    calc
      (M.edgeProbability).avg
          (fun e : V × V => |h e.1 ^ (2 : ℕ) - h e.2 ^ (2 : ℕ)|)
          =
        (M.edgeProbability).avg
          (fun e : V × V =>
            ∑ i : W.ι,
              W.width i *
                |setIndicator (W.set i) e.1 - setIndicator (W.set i) e.2|) := by
          refine congrArg (M.edgeProbability).avg ?_
          funext e
          exact W.edgeAbs_pointwise e.1 e.2
      _ =
        ∑ i : W.ι,
          W.width i *
            (M.edgeProbability).avg
              (fun e : V × V =>
                |setIndicator (W.set i) e.1 - setIndicator (W.set i) e.2|) := by
          exact finiteProbabilityMass_avg_fintype_weighted_sum
            (M.edgeProbability) W.width
            (fun i e =>
              |setIndicator (W.set i) e.1 - setIndicator (W.set i) e.2|)
      _ = ∑ i : W.ι, W.width i * (2 * M.boundaryMass (W.set i)) := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          rw [M.edgeProbability_abs_setIndicator_diff_avg]
      _ = 2 * ∑ i : W.ι, W.width i * M.boundaryMass (W.set i) := by
          calc
            (∑ i : W.ι, W.width i * (2 * M.boundaryMass (W.set i)))
                = ∑ i : W.ι, 2 * (W.width i * M.boundaryMass (W.set i)) := by
                refine Finset.sum_congr rfl ?_
                intro i _hi
                ring
            _ = 2 * ∑ i : W.ι, W.width i * M.boundaryMass (W.set i) := by
                rw [Finset.mul_sum]

/-- The one-layer layer-cake data of the indicator of a set of mass at most `1/2`. -/
def setIndicatorQuadraticLayerCake [DecidableEq V]
    (M : ReversibleKernel V) (S : Finset V)
    (hSle : M.setMass S ≤ (1 / 2 : ℝ)) :
    QuadraticLayerCake M (setIndicator S) where
  ι := PUnit
  fintype := inferInstance
  width _ := 1
  set _ := S
  width_nonneg _ := by norm_num
  setMass_le_half _ := hSle
  secondMoment_eq := by
    rw [M.secondMoment_setIndicator S]
    simp
  edgeAbs_eq := by
    rw [M.edgeProbability_abs_setIndicator_sq_diff_avg S]
    simp

theorem quadraticCoareaLowerBound_of_conductanceAtLeast_layerCake
    [DecidableEq V] (M : ReversibleKernel V) {Φ : ℝ}
    (hcond : M.conductanceAtLeast Φ) (h : V → ℝ)
    (W : QuadraticLayerCake M h) :
    M.quadraticCoareaLowerBound Φ h := by
  classical
  let := W.fintype
  have hlayer :
      ∀ i : W.ι,
        Φ * (W.width i * M.setMass (W.set i))
          ≤ W.width i * M.boundaryMass (W.set i) := by
    intro i
    have hboundary :
        Φ * M.setMass (W.set i) ≤ M.boundaryMass (W.set i) :=
      conductanceAtLeast.boundaryMass_ge M hcond (W.set i)
        (W.setMass_le_half i)
    have hwidth : 0 ≤ W.width i := W.width_nonneg i
    calc
      Φ * (W.width i * M.setMass (W.set i))
          = W.width i * (Φ * M.setMass (W.set i)) := by ring
      _ ≤ W.width i * M.boundaryMass (W.set i) :=
          mul_le_mul_of_nonneg_left hboundary hwidth
  have hsum :
      Φ * (∑ i : W.ι, W.width i * M.setMass (W.set i))
        ≤ ∑ i : W.ι, W.width i * M.boundaryMass (W.set i) := by
    calc
      Φ * (∑ i : W.ι, W.width i * M.setMass (W.set i))
          = ∑ i : W.ι, Φ * (W.width i * M.setMass (W.set i)) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ i : W.ι, W.width i * M.boundaryMass (W.set i) := by
          exact Finset.sum_le_sum fun i _hi => hlayer i
  unfold quadraticCoareaLowerBound
  rw [W.secondMoment_eq, W.edgeAbs_eq]
  nlinarith

theorem edgeProbability_diff_secondMoment
    (M : ReversibleKernel V) (h : V → ℝ) :
    (M.edgeProbability).secondMoment (fun e : V × V => h e.1 - h e.2)
      = 2 * M.dirichlet h := by
  rw [show (M.edgeProbability).secondMoment (fun e : V × V => h e.1 - h e.2)
      = ∑ x : V, ∑ y : V,
          M.edgeMass x y * (h x - h y) ^ (2 : ℕ) from
    M.edgeProbability_avg (fun x y => (h x - h y) ^ (2 : ℕ))]
  unfold dirichlet
  ring

theorem edgeProbability_abs_diff_secondMoment
    (M : ReversibleKernel V) (h : V → ℝ) :
    (M.edgeProbability).secondMoment
        (fun e : V × V => |h e.1 - h e.2|)
      =
    (M.edgeProbability).secondMoment
        (fun e : V × V => h e.1 - h e.2) := by
  unfold FiniteProbabilityMass.secondMoment FiniteProbabilityMass.avg
  refine Finset.sum_congr rfl ?_
  intro e _he
  simp [sq_abs]

theorem edgeProbability_abs_sum_secondMoment
    (M : ReversibleKernel V) (h : V → ℝ) :
    (M.edgeProbability).secondMoment
        (fun e : V × V => |h e.1 + h e.2|)
      =
    (M.edgeProbability).secondMoment
        (fun e : V × V => h e.1 + h e.2) := by
  unfold FiniteProbabilityMass.secondMoment FiniteProbabilityMass.avg
  refine Finset.sum_congr rfl ?_
  intro e _he
  simp [sq_abs]

theorem sq_add_le_two_sq_add_two_sq (a b : ℝ) :
    (a + b) ^ (2 : ℕ) ≤ 2 * a ^ (2 : ℕ) + 2 * b ^ (2 : ℕ) := by
  nlinarith [sq_nonneg (a - b)]

theorem edgeProbability_sum_secondMoment_le_four
    (M : ReversibleKernel V) (h : V → ℝ) :
    (M.edgeProbability).secondMoment (fun e : V × V => h e.1 + h e.2)
      ≤ 4 * M.π.secondMoment h := by
  have hpoint : ∀ e : V × V,
      (h e.1 + h e.2) ^ (2 : ℕ)
        ≤ 2 * h e.1 ^ (2 : ℕ) + 2 * h e.2 ^ (2 : ℕ) := by
    intro e
    exact sq_add_le_two_sq_add_two_sq (h e.1) (h e.2)
  calc
    (M.edgeProbability).secondMoment (fun e : V × V => h e.1 + h e.2)
        ≤
      (M.edgeProbability).avg
        (fun e : V × V =>
          2 * h e.1 ^ (2 : ℕ) + 2 * h e.2 ^ (2 : ℕ)) := by
        unfold FiniteProbabilityMass.secondMoment
        exact (M.edgeProbability).avg_le_of_pointwise hpoint
    _ = 4 * M.π.secondMoment h := by
        have hleft :=
          M.edgeProbability_left_avg (fun x : V => h x ^ (2 : ℕ))
        have hright :=
          M.edgeProbability_right_avg (fun x : V => h x ^ (2 : ℕ))
        unfold FiniteProbabilityMass.avg at hleft hright
        unfold FiniteProbabilityMass.avg FiniteProbabilityMass.secondMoment
        calc
          (∑ e : V × V,
              (M.edgeProbability).weight e *
                (2 * h e.1 ^ (2 : ℕ) + 2 * h e.2 ^ (2 : ℕ)))
              =
            2 * (∑ e : V × V,
              (M.edgeProbability).weight e * h e.1 ^ (2 : ℕ)) +
            2 * (∑ e : V × V,
              (M.edgeProbability).weight e * h e.2 ^ (2 : ℕ)) := by
              calc
                (∑ e : V × V,
                    (M.edgeProbability).weight e *
                      (2 * h e.1 ^ (2 : ℕ) + 2 * h e.2 ^ (2 : ℕ)))
                    =
                  ∑ e : V × V,
                    (2 * ((M.edgeProbability).weight e * h e.1 ^ (2 : ℕ)) +
                      2 * ((M.edgeProbability).weight e * h e.2 ^ (2 : ℕ))) := by
                    refine Finset.sum_congr rfl ?_
                    intro e _he
                    ring
                _ =
                  (∑ e : V × V,
                    2 * ((M.edgeProbability).weight e * h e.1 ^ (2 : ℕ))) +
                  (∑ e : V × V,
                    2 * ((M.edgeProbability).weight e * h e.2 ^ (2 : ℕ))) := by
                    rw [Finset.sum_add_distrib]
                _ =
                  2 * (∑ e : V × V,
                    (M.edgeProbability).weight e * h e.1 ^ (2 : ℕ)) +
                  2 * (∑ e : V × V,
                    (M.edgeProbability).weight e * h e.2 ^ (2 : ℕ)) := by
                    rw [← Finset.mul_sum, ← Finset.mul_sum]
          _ = 2 * (∑ x : V, M.π.weight x * h x ^ (2 : ℕ)) +
              2 * (∑ x : V, M.π.weight x * h x ^ (2 : ℕ)) := by
              rw [hleft, hright]
          _ = 4 * (∑ x : V, M.π.weight x * h x ^ (2 : ℕ)) := by
              ring

theorem cheeger_quadratic_arithmetic
    {Φ S D : ℝ} (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hsq : (2 * Φ * S) ^ (2 : ℕ) ≤ (2 * D) * (4 * S)) :
    (Φ ^ (2 : ℕ) / 2) * S ≤ D := by
  by_cases hzero : S = 0
  · rw [hzero]
    simpa using hD
  · have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hzero)
    nlinarith [hsq, hSpos]

/--
The Cauchy–Schwarz step of the finite Cheeger proof: if `h` satisfies the quadratic coarea bound
with `Φ ≥ 0`, then `(Φ^2/2) 𝔼_π[h^2] ≤ dirichlet h`.
-/
theorem dirichlet_lower_bound_of_quadraticCoareaLowerBound
    (M : ReversibleKernel V) {Φ : ℝ} (hΦ : 0 ≤ Φ) (h : V → ℝ)
    (hcoarea : M.quadraticCoareaLowerBound Φ h) :
    (Φ ^ (2 : ℕ) / 2) * M.π.secondMoment h ≤ M.dirichlet h := by
  let E := M.edgeProbability
  let A : ℝ :=
    E.avg (fun e : V × V => |h e.1 ^ (2 : ℕ) - h e.2 ^ (2 : ℕ)|)
  let D : ℝ := M.dirichlet h
  let B : ℝ := E.secondMoment (fun e : V × V => h e.1 + h e.2)
  let S : ℝ := M.π.secondMoment h
  have hS_nonneg : 0 ≤ S := by
    exact M.π.secondMoment_nonneg h
  have hD_nonneg : 0 ≤ D := by
    exact M.dirichlet_nonneg h
  have hA_factor :
      A =
        E.avg
          (fun e : V × V => |h e.1 - h e.2| * |h e.1 + h e.2|) := by
    unfold A E
    unfold FiniteProbabilityMass.avg
    refine Finset.sum_congr rfl ?_
    intro e _he
    congr 1
    calc
      |h e.1 ^ (2 : ℕ) - h e.2 ^ (2 : ℕ)|
          = |(h e.1 - h e.2) * (h e.1 + h e.2)| := by
          congr 1
          ring
      _ = |h e.1 - h e.2| * |h e.1 + h e.2| := by
          rw [abs_mul]
  have hcs :
      A ≤
        Real.sqrt (E.secondMoment (fun e : V × V => |h e.1 - h e.2|)) *
          Real.sqrt (E.secondMoment (fun e : V × V => |h e.1 + h e.2|)) := by
    rw [hA_factor]
    exact E.avg_mul_le_sqrt_secondMoment_mul_sqrt_secondMoment
      (fun e : V × V => |h e.1 - h e.2|)
      (fun e : V × V => |h e.1 + h e.2|)
  have hdiff :
      E.secondMoment (fun e : V × V => |h e.1 - h e.2|) = 2 * D := by
    unfold E D
    rw [M.edgeProbability_abs_diff_secondMoment]
    exact M.edgeProbability_diff_secondMoment h
  have hsum :
      E.secondMoment (fun e : V × V => |h e.1 + h e.2|) = B := by
    unfold E B
    rw [M.edgeProbability_abs_sum_secondMoment]
  have hB_le : B ≤ 4 * S := by
    unfold B S E
    exact M.edgeProbability_sum_secondMoment_le_four h
  have hco :
      2 * Φ * S ≤ A := by
    unfold quadraticCoareaLowerBound at hcoarea
    unfold S A E
    exact hcoarea
  have hA_bound :
      A ≤ Real.sqrt (2 * D) * Real.sqrt B := by
    calc
      A ≤
          Real.sqrt (E.secondMoment (fun e : V × V => |h e.1 - h e.2|)) *
            Real.sqrt (E.secondMoment (fun e : V × V => |h e.1 + h e.2|)) := hcs
      _ = Real.sqrt (2 * D) * Real.sqrt B := by
          rw [hdiff, hsum]
  have hsqrtB :
      Real.sqrt B ≤ Real.sqrt (4 * S) := by
    exact Real.sqrt_le_sqrt hB_le
  have hleft_nonneg : 0 ≤ 2 * Φ * S := by
    exact mul_nonneg (mul_nonneg (by norm_num) hΦ) hS_nonneg
  have hcombined :
      2 * Φ * S ≤ Real.sqrt (2 * D) * Real.sqrt (4 * S) := by
    calc
      2 * Φ * S ≤ A := hco
      _ ≤ Real.sqrt (2 * D) * Real.sqrt B := hA_bound
      _ ≤ Real.sqrt (2 * D) * Real.sqrt (4 * S) := by
          exact mul_le_mul_of_nonneg_left hsqrtB (Real.sqrt_nonneg _)
  have hsq :
      (2 * Φ * S) ^ (2 : ℕ)
        ≤ (Real.sqrt (2 * D) * Real.sqrt (4 * S)) ^ (2 : ℕ) := by
    exact pow_le_pow_left₀ hleft_nonneg hcombined 2
  have hsq' :
      (2 * Φ * S) ^ (2 : ℕ) ≤ (2 * D) * (4 * S) := by
    calc
      (2 * Φ * S) ^ (2 : ℕ)
          ≤ (Real.sqrt (2 * D) * Real.sqrt (4 * S)) ^ (2 : ℕ) := hsq
      _ = (2 * D) * (4 * S) := by
          rw [mul_pow]
          have h2D : 0 ≤ 2 * D := by
            exact mul_nonneg (by norm_num) hD_nonneg
          have h4S : 0 ≤ 4 * S := by
            exact mul_nonneg (by norm_num) hS_nonneg
          rw [Real.sq_sqrt h2D, Real.sq_sqrt h4S]
  exact cheeger_quadratic_arithmetic hS_nonneg hD_nonneg hsq'

/--
For every observable `f` there is a threshold `m` such that both pieces `upperPart f m` and
`lowerPart f m` satisfy the quadratic coarea lower bound with constant `Φ`.
-/
def medianPieceCoareaAvailable (M : ReversibleKernel V) (Φ : ℝ) : Prop :=
  ∀ f : V → ℝ, ∃ m : ℝ,
    M.quadraticCoareaLowerBound Φ (upperPart f m) ∧
      M.quadraticCoareaLowerBound Φ (lowerPart f m)

/--
For every observable `f` there is a threshold `m` such that both pieces `upperPart f m` and
`lowerPart f m` admit layer-cake data (`QuadraticLayerCake`) with layers of mass at most `1/2`.
Taking `m` a balanced median, this follows from `halfSupportLayerCakeAvailable`.
-/
def medianLayerCakeAvailable [DecidableEq V] (M : ReversibleKernel V) : Prop :=
  ∀ f : V → ℝ, ∃ m : ℝ,
    Nonempty (QuadraticLayerCake M (upperPart f m)) ∧
      Nonempty (QuadraticLayerCake M (lowerPart f m))

/--
Every nonnegative observable whose positive support has stationary mass at most `1/2` admits
layer-cake data (`QuadraticLayerCake`).
-/
def halfSupportLayerCakeAvailable [DecidableEq V] (M : ReversibleKernel V) : Prop :=
  ∀ h : V → ℝ, (∀ x : V, 0 ≤ h x) →
    M.setMass (positiveSupport h) ≤ (1 / 2 : ℝ) →
      Nonempty (QuadraticLayerCake M h)

/-- Every nonnegative observable whose positive support has stationary mass at most `1/2` admits
pointwise layer-cake data (`PointwiseQuadraticLayerCake`). -/
def halfSupportPointwiseLayerCakeAvailable [DecidableEq V]
    (M : ReversibleKernel V) : Prop :=
  ∀ h : V → ℝ, (∀ x : V, 0 ≤ h x) →
    M.setMass (positiveSupport h) ≤ (1 / 2 : ℝ) →
      Nonempty (PointwiseQuadraticLayerCake M h)

theorem halfSupportPointwiseLayerCakeAvailable_of_levelDecomposition
    [DecidableEq V] (M : ReversibleKernel V)
    (hlevels : quadraticLevelDecompositionAvailable (V := V)) :
    M.halfSupportPointwiseLayerCakeAvailable := by
  intro h hnonneg hsupport
  rcases hlevels h with ⟨D⟩
  exact ⟨D.toPointwiseQuadraticLayerCake M h hnonneg hsupport⟩

theorem halfSupportLayerCakeAvailable_of_pointwise [DecidableEq V]
    (M : ReversibleKernel V)
    (hlayer : M.halfSupportPointwiseLayerCakeAvailable) :
    M.halfSupportLayerCakeAvailable := by
  intro h hnonneg hsupport
  rcases hlayer h hnonneg hsupport with ⟨W⟩
  exact ⟨W.toQuadraticLayerCake M h⟩

theorem medianLayerCakeAvailable_of_balancedMedian_halfSupportLayerCake
    [DecidableEq V] (M : ReversibleKernel V)
    (hmedian : M.balancedMedianAvailable)
    (hlayer : M.halfSupportLayerCakeAvailable) :
    M.medianLayerCakeAvailable := by
  intro f
  rcases hmedian f with ⟨m, hmed⟩
  refine ⟨m, ?_, ?_⟩
  · exact hlayer (upperPart f m)
      (upperPart_nonneg f m)
      (M.positiveSupport_upperPart_setMass_le_of_balancedMedian hmed)
  · exact hlayer (lowerPart f m)
      (lowerPart_nonneg f m)
      (M.positiveSupport_lowerPart_setMass_le_of_balancedMedian hmed)

theorem medianLayerCakeAvailable_of_halfSupportLayerCake
    [DecidableEq V] (M : ReversibleKernel V)
    (hlayer : M.halfSupportLayerCakeAvailable) :
    M.medianLayerCakeAvailable := by
  exact M.medianLayerCakeAvailable_of_balancedMedian_halfSupportLayerCake
    M.balancedMedianAvailable_finite hlayer

theorem medianPieceCoareaAvailable_of_conductanceAtLeast_medianLayerCake
    [DecidableEq V] (M : ReversibleKernel V) {Φ : ℝ}
    (hcond : M.conductanceAtLeast Φ)
    (hlayer : M.medianLayerCakeAvailable) :
    M.medianPieceCoareaAvailable Φ := by
  intro f
  rcases hlayer f with ⟨m, hupper, hlower⟩
  rcases hupper with ⟨Wupper⟩
  rcases hlower with ⟨Wlower⟩
  refine ⟨m, ?_, ?_⟩
  · exact quadraticCoareaLowerBound_of_conductanceAtLeast_layerCake
      M hcond (upperPart f m) Wupper
  · exact quadraticCoareaLowerBound_of_conductanceAtLeast_layerCake
      M hcond (lowerPart f m) Wlower

/--
Cheeger's inequality from the coarea bounds: if `Φ ≥ 0` and every `f` has a threshold `m` at
which both pieces `upperPart f m` and `lowerPart f m` satisfy the quadratic coarea bound, then
`M` satisfies the Poincaré inequality with constant `Φ^2/2`. The proof splits `f` into its two
pieces, bounds the Dirichlet form of `f` below by the sum of theirs, applies the Cauchy–Schwarz
step to each, and bounds the variance by the second moment about `m`.
-/
theorem cheegerInequalityAt_of_medianPieceCoareaAvailable
    (M : ReversibleKernel V) {Φ : ℝ} (hΦ : 0 ≤ Φ)
    (hcoarea : M.medianPieceCoareaAvailable Φ) :
    M.cheegerInequalityAt Φ := by
  intro f
  rcases hcoarea f with ⟨m, hupper, hlower⟩
  let C : ℝ := Φ ^ (2 : ℕ) / 2
  let U : V → ℝ := upperPart f m
  let L : V → ℝ := lowerPart f m
  have hC_nonneg : 0 ≤ C := by
    unfold C
    exact div_nonneg (sq_nonneg Φ) (by norm_num)
  have hU := M.dirichlet_lower_bound_of_quadraticCoareaLowerBound hΦ U hupper
  have hL := M.dirichlet_lower_bound_of_quadraticCoareaLowerBound hΦ L hlower
  have hparts_dir :
      C * (M.π.secondMoment U + M.π.secondMoment L)
        ≤ M.dirichlet U + M.dirichlet L := by
    unfold C at hU hL ⊢
    nlinarith
  have hvar_parts :
      M.variance f ≤ M.π.secondMoment U + M.π.secondMoment L := by
    calc
      M.variance f
          ≤ M.π.avg (fun x : V => (f x - m) ^ (2 : ℕ)) :=
          M.variance_le_centeredSecondMoment f m
      _ = M.π.secondMoment U + M.π.secondMoment L := by
          unfold U L
          exact M.centeredSecondMoment_eq_upper_add_lower f m
  have hscaled :
      C * M.variance f
        ≤ C * (M.π.secondMoment U + M.π.secondMoment L) :=
    mul_le_mul_of_nonneg_left hvar_parts hC_nonneg
  have hdir :
      M.dirichlet U + M.dirichlet L ≤ M.dirichlet f := by
    unfold U L
    exact M.dirichlet_upperPart_add_lowerPart_le f m
  calc
    (Φ ^ (2 : ℕ) / 2) * M.variance f
        = C * M.variance f := by rfl
    _ ≤ C * (M.π.secondMoment U + M.π.secondMoment L) := hscaled
    _ ≤ M.dirichlet U + M.dirichlet L := hparts_dir
    _ ≤ M.dirichlet f := hdir

theorem cheegerInequalityAt_of_conductanceAtLeast_medianLayerCake
    [DecidableEq V] (M : ReversibleKernel V) {Φ : ℝ} (hΦ : 0 ≤ Φ)
    (hcond : M.conductanceAtLeast Φ)
    (hlayer : M.medianLayerCakeAvailable) :
    M.cheegerInequalityAt Φ := by
  exact M.cheegerInequalityAt_of_medianPieceCoareaAvailable hΦ
    (M.medianPieceCoareaAvailable_of_conductanceAtLeast_medianLayerCake
      hcond hlayer)

theorem cheegerInequalityAt_of_conductanceAtLeast_balancedMedian_halfSupportLayerCake
    [DecidableEq V] (M : ReversibleKernel V) {Φ : ℝ} (hΦ : 0 ≤ Φ)
    (hcond : M.conductanceAtLeast Φ)
    (hmedian : M.balancedMedianAvailable)
    (hlayer : M.halfSupportLayerCakeAvailable) :
    M.cheegerInequalityAt Φ := by
  exact M.cheegerInequalityAt_of_conductanceAtLeast_medianLayerCake hΦ hcond
    (M.medianLayerCakeAvailable_of_balancedMedian_halfSupportLayerCake
      hmedian hlayer)

theorem cheegerInequalityAt_of_conductanceAtLeast_halfSupportLayerCake
    [DecidableEq V] (M : ReversibleKernel V) {Φ : ℝ} (hΦ : 0 ≤ Φ)
    (hcond : M.conductanceAtLeast Φ)
    (hlayer : M.halfSupportLayerCakeAvailable) :
    M.cheegerInequalityAt Φ := by
  exact M.cheegerInequalityAt_of_conductanceAtLeast_balancedMedian_halfSupportLayerCake
    hΦ hcond M.balancedMedianAvailable_finite hlayer

theorem cheegerInequalityAt_of_conductanceAtLeast_halfSupportPointwiseLayerCake
    [DecidableEq V] (M : ReversibleKernel V) {Φ : ℝ} (hΦ : 0 ≤ Φ)
    (hcond : M.conductanceAtLeast Φ)
    (hlayer : M.halfSupportPointwiseLayerCakeAvailable) :
    M.cheegerInequalityAt Φ := by
  exact M.cheegerInequalityAt_of_conductanceAtLeast_halfSupportLayerCake
    hΦ hcond (M.halfSupportLayerCakeAvailable_of_pointwise hlayer)

theorem cheegerInequalityAt_of_conductanceAtLeast_levelDecomposition
    [DecidableEq V] (M : ReversibleKernel V) {Φ : ℝ} (hΦ : 0 ≤ Φ)
    (hcond : M.conductanceAtLeast Φ)
    (hlevels : quadraticLevelDecompositionAvailable (V := V)) :
    M.cheegerInequalityAt Φ := by
  exact M.cheegerInequalityAt_of_conductanceAtLeast_halfSupportPointwiseLayerCake
    hΦ hcond (M.halfSupportPointwiseLayerCakeAvailable_of_levelDecomposition hlevels)

theorem cheegerInequalityAt_of_conductanceAtLeast_positiveQuadraticPrefix
    [DecidableEq V] (M : ReversibleKernel V) {Φ : ℝ} (hΦ : 0 ≤ Φ)
    (hcond : M.conductanceAtLeast Φ)
    (hprefix : positiveQuadraticPrefixReconstructsAvailable (V := V)) :
    M.cheegerInequalityAt Φ := by
  exact M.cheegerInequalityAt_of_conductanceAtLeast_levelDecomposition hΦ hcond
    (quadraticLevelDecompositionAvailable_of_prefix hprefix)

/--
The finite Cheeger inequality (the Cheeger lemma of Mossel's maximal-correlation argument): a
finite reversible kernel with conductance at least `Φ` satisfies the Poincaré lower bound with
constant `Φ^2/2`.

The proof uses the finite weighted median, the sorted superlevel decomposition of `h^2`, and the
coarea bound and Cauchy–Schwarz step above.
-/
theorem cheegerInequalityAt_of_conductanceAtLeast
    [DecidableEq V] (M : ReversibleKernel V) {Φ : ℝ} (hΦ : 0 ≤ Φ)
    (hcond : M.conductanceAtLeast Φ) :
    M.cheegerInequalityAt Φ := by
  exact M.cheegerInequalityAt_of_conductanceAtLeast_levelDecomposition hΦ hcond
    (quadraticLevelDecompositionAvailable_finite (V := V))

end ReversibleKernel

end

end Expanders.Cheeger
