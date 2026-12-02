import UniqueGames.AKKSTV.FeigeLovasz.Duality
import Games.Unique.Basic

/-!
# The Feige–Lovász relaxation of a bipartite unique game (Figure 3 of AKKSTV)

The semidefinite relaxation of Feige and Lovász, as presented in Figure 3 of
Arora–Khot–Kolla–Steurer–Tulsiani–Vishnoi (AKKSTV), *Unique Games on Expanding Constraint Graphs
are Easy*: the feasibility predicate `FeasibleFL`, the objective `flObj`, the value `sigmaBar`,
the dual certificate `IsDual`, weak duality against deterministic strategies
(`winProb_le_of_isDual`), and the tensor power of a dual certificate (`IsDual.parallelRepeat`).
Together with strong duality (`UniqueGames.AKKSTV.FeigeLovasz.StrongDuality`) these give
`value(G^n) ≤ σ̄(G)^n` in `UniqueGames.AKKSTV.FeigeLovasz.Repetition`.
-/

namespace UniqueGames.AKKSTV.FL

open Games
open scoped BigOperators InnerProductSpace
open Probability

set_option linter.unusedSectionVars false
set_option linter.deprecated false

noncomputable section

section Defs

variable {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S] [DecidableEq S]

/-- Euclidean space of dimension `d`. -/
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Feasible points of the Feige–Lovász SDP, normalized so the Gram bounds (15), (16) equal `1`:
all cross inner products `⟪b x i, c y j⟫` are nonnegative, `∑ᵢ ∑ᵢ' |⟪b x i, b x' i'⟫| ≤ 1` for
all `x, x'`, and `∑ⱼ ∑ⱼ' |⟪c y j, c y' j'⟫| ≤ 1` for all `y, y'`. -/
def FeasibleFL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : X → S → H) (c : Y → S → H) : Prop :=
  (∀ x y i j, 0 ≤ ⟪b x i, c y j⟫_ℝ) ∧
  (∀ x x', ∑ i, ∑ i', |⟪b x i, b x' i'⟫_ℝ| ≤ 1) ∧
  (∀ y y', ∑ j, ∑ j', |⟪c y j, c y' j'⟫_ℝ| ≤ 1)

/-- The objective of the SDP: the expected correlation `∑ⱼ ⟪b x (π_{xy} j), c y j⟫` along the
constraint permutations, over the question distribution. -/
def flObj (G : UniqueGame X Y S) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : X → S → H) (c : Y → S → H) : ℝ :=
  ∑ x, ∑ y, (G.q.p (x, y) : ℝ) * ∑ j, ⟪b x (G.perm x y j), c y j⟫_ℝ

/-- The value `σ̄(G)` of the Feige–Lovász SDP: the supremum of the objective over feasible
vector solutions in Euclidean spaces of finite dimension. -/
def sigmaBar (G : UniqueGame X Y S) : ℝ :=
  sSup {r : ℝ | ∃ (d : ℕ) (b : X → S → Vec d) (c : Y → S → Vec d),
    FeasibleFL b c ∧ flObj G b c = r}

/-- A dual certificate for the Feige–Lovász SDP: vectors `α x i`, `β y j` and nonnegative bounds
`λ x x'`, `μ y y'` with `|⟪α x i, α x' i'⟫| ≤ λ x x'`, `|⟪β y j, β y' j'⟫| ≤ μ y y'`, and
`⟪α x i, β y j⟫` at least the question mass `q(x, y)` when `i = π_{xy} j` and at least `0`
otherwise.  Its value bound is `√(∑ λ) · √(∑ μ)` (`winProb_le_of_isDual`). -/
def IsDual (G : UniqueGame X Y S) {ι : Type} [Fintype ι]
    (α : X → S → EuclideanSpace ℝ ι) (β : Y → S → EuclideanSpace ℝ ι)
    (lam : X → X → ℝ) (mu : Y → Y → ℝ) : Prop :=
  (∀ x x', 0 ≤ lam x x') ∧ (∀ y y', 0 ≤ mu y y') ∧
  (∀ x x' i i', |⟪α x i, α x' i'⟫_ℝ| ≤ lam x x') ∧
  (∀ y y' j j', |⟪β y j, β y' j'⟫_ℝ| ≤ mu y y') ∧
  (∀ x y i j, (if i = G.perm x y j then (G.q.p (x, y) : ℝ) else 0) ≤ ⟪α x i, β y j⟫_ℝ)

/-- Win probability of a deterministic strategy, as an explicit finite sum. -/
theorem winProb_eq (G : UniqueGame X Y S) (σ : Strategy X Y S S) :
    G.toProjectionGame.winProb σ =
      ∑ x, ∑ y, if σ.1 x = G.perm x y (σ.2 y) then (G.q.p (x, y) : ℝ) else 0 := by
  classical
  unfold ProjectionGame.winProb FDist.prob FDist.probNNReal
  rw [NNReal.coe_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [ProjectionGame.wins, UniqueGame.toProjectionGame]
  by_cases h : σ.1 x = G.perm x y (σ.2 y) <;> simp [h]

/-- **Weak duality** against deterministic strategies: a dual certificate bounds the winning
probability of every strategy by `√(∑ₓ,ₓ' λ x x') · √(∑_{y,y'} μ y y')`. -/
theorem winProb_le_of_isDual (G : UniqueGame X Y S) {ι : Type} [Fintype ι]
    {α : X → S → EuclideanSpace ℝ ι} {β : Y → S → EuclideanSpace ℝ ι}
    {lam : X → X → ℝ} {mu : Y → Y → ℝ} (h : IsDual G α β lam mu)
    (σ : Strategy X Y S S) :
    G.toProjectionGame.winProb σ ≤
      Real.sqrt (∑ x, ∑ x', lam x x') * Real.sqrt (∑ y, ∑ y', mu y y') := by
  obtain ⟨hl, hm, ha, hb, hc⟩ := h
  rw [winProb_eq]
  set u : EuclideanSpace ℝ ι := ∑ x, α x (σ.1 x)
  set v : EuclideanSpace ℝ ι := ∑ y, β y (σ.2 y)
  have huv : ⟪u, v⟫_ℝ = ∑ x, ∑ y, ⟪α x (σ.1 x), β y (σ.2 y)⟫_ℝ := by
    simp only [u, v, sum_inner, inner_sum]; exact Finset.sum_comm
  have huu : ⟪u, u⟫_ℝ = ∑ x, ∑ x', ⟪α x (σ.1 x), α x' (σ.1 x')⟫_ℝ := by
    simp only [u, sum_inner, inner_sum]; exact Finset.sum_comm
  have hvv : ⟪v, v⟫_ℝ = ∑ y, ∑ y', ⟪β y (σ.2 y), β y' (σ.2 y')⟫_ℝ := by
    simp only [v, sum_inner, inner_sum]; exact Finset.sum_comm
  have h1 : (∑ x, ∑ y, if σ.1 x = G.perm x y (σ.2 y) then (G.q.p (x, y) : ℝ) else 0) ≤
      ⟪u, v⟫_ℝ := by
    rw [huv]
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hc x y _ _
  have hu2 : ‖u‖ ^ 2 ≤ ∑ x, ∑ x', lam x x' := by
    rw [← real_inner_self_eq_norm_sq, huu]
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ =>
      (le_abs_self _).trans (ha _ _ _ _)
  have hv2 : ‖v‖ ^ 2 ≤ ∑ y, ∑ y', mu y y' := by
    rw [← real_inner_self_eq_norm_sq, hvv]
    exact Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ =>
      (le_abs_self _).trans (hb _ _ _ _)
  have hu : ‖u‖ ≤ Real.sqrt (∑ x, ∑ x', lam x x') :=
    Real.le_sqrt_of_sq_le hu2
  have hv : ‖v‖ ≤ Real.sqrt (∑ y, ∑ y', mu y y') :=
    Real.le_sqrt_of_sq_le hv2
  calc _ ≤ ⟪u, v⟫_ℝ := h1
    _ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
    _ ≤ _ := mul_le_mul hu hv (norm_nonneg _) (Real.sqrt_nonneg _)

end Defs

section Tensor

/-- The tensor product `a₁ ⊗ ⋯ ⊗ aₙ` of a family of `n` coordinate vectors, with coordinates
`φ ↦ ∏ₜ aₜ (φ t)`. -/
def tpow {ι : Type} [Fintype ι] {n : ℕ} (as : Fin n → EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ (Fin n → ι) := WithLp.toLp 2 (fun φ => ∏ t, as t (φ t))

theorem inner_tpow {ι : Type} [Fintype ι] {n : ℕ} (as bs : Fin n → EuclideanSpace ℝ ι) :
    ⟪tpow as, tpow bs⟫_ℝ = ∏ t, ⟪as t, bs t⟫_ℝ := by
  simp only [tpow, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset ι))
    (fun t i => bs t i * as t i)
  rw [Fintype.piFinset_univ] at this
  have h2 : ∀ φ : Fin n → ι,
      (∏ t, bs t (φ t)) * (∏ t, as t (φ t)) = ∏ t, bs t (φ t) * as t (φ t) := by
    intro φ; rw [Finset.prod_mul_distrib]
  simp only [h2]
  rw [← this]

theorem sum_prod_pairs {X : Type*} [Fintype X] (f : X → X → ℝ) (n : ℕ) :
    ∑ xs : Fin n → X, ∑ xs' : Fin n → X, ∏ t, f (xs t) (xs' t) =
      (∑ x, ∑ x', f x x') ^ n := by
  classical
  have h1 : ∀ xs : Fin n → X, ∑ xs' : Fin n → X, ∏ t, f (xs t) (xs' t) =
      ∏ t, ∑ x', f (xs t) x' := by
    intro xs
    have := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset X))
      (fun t x' => f (xs t) x')
    rw [Fintype.piFinset_univ] at this
    exact this.symm
  simp only [h1]
  have := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset X))
      (fun t x => ∑ x', f x x')
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  simp

variable {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S] [DecidableEq S]

/-- Pointwise masses of the repeated question distribution. -/
theorem parallelRepeat_q_p (G : UniqueGame X Y S) (n : ℕ) (xs : Fin n → X) (ys : Fin n → Y) :
    (((G.parallelRepeat n).q.p (xs, ys) : NNReal) : ℝ) = ∏ t, (G.q.p (xs t, ys t) : ℝ) := by
  classical
  have h : (G.parallelRepeat n).q.p (xs, ys) = (FDist.iid G.q n).p (fun t => (xs t, ys t)) := by
    change ((FDist.iid G.q n).map fun q => (ProjectionGame.qx q, ProjectionGame.qy q)).p
      (xs, ys) = _
    rw [FDist.map_apply]
    unfold FDist.probNNReal
    rw [Finset.sum_eq_single (fun t => (xs t, ys t))]
    · exact if_pos rfl
    · intro a _ hne
      rw [if_neg]
      intro heq
      apply hne
      funext t
      have h1 := congrFun (congrArg Prod.fst heq) t
      have h2 := congrFun (congrArg Prod.snd heq) t
      exact Prod.ext h1 h2
    · simp
  rw [h, FDist.iid_apply_pointwise, NNReal.coe_prod]

/-- Tensor power of a dual certificate: a dual certificate of the repeated game. -/
theorem IsDual.parallelRepeat {G : UniqueGame X Y S} {ι : Type} [Fintype ι]
    {α : X → S → EuclideanSpace ℝ ι} {β : Y → S → EuclideanSpace ℝ ι}
    {lam : X → X → ℝ} {mu : Y → Y → ℝ} (h : IsDual G α β lam mu) (n : ℕ) :
    IsDual (G.parallelRepeat n) (ι := Fin n → ι)
      (fun xs is => tpow fun t => α (xs t) (is t))
      (fun ys js => tpow fun t => β (ys t) (js t))
      (fun xs xs' => ∏ t, lam (xs t) (xs' t))
      (fun ys ys' => ∏ t, mu (ys t) (ys' t)) := by
  obtain ⟨hl, hm, ha, hb, hc⟩ := h
  refine ⟨fun xs xs' => Finset.prod_nonneg fun t _ => hl _ _,
    fun ys ys' => Finset.prod_nonneg fun t _ => hm _ _, ?_, ?_, ?_⟩
  · intro xs xs' is is'
    rw [inner_tpow, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun t _ => abs_nonneg _) fun t _ => ha _ _ _ _
  · intro ys ys' js js'
    rw [inner_tpow, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun t _ => abs_nonneg _) fun t _ => hb _ _ _ _
  · intro xs ys is js
    rw [inner_tpow]
    have hnn : ∀ t, 0 ≤ ⟪α (xs t) (is t), β (ys t) (js t)⟫_ℝ := fun t =>
      le_trans (by split_ifs <;> simp) (hc (xs t) (ys t) (is t) (js t))
    by_cases heq : is = (G.parallelRepeat n).perm xs ys js
    · rw [if_pos heq, parallelRepeat_q_p]
      refine Finset.prod_le_prod₀ (fun t _ => by positivity) fun t _ => ?_
      have := hc (xs t) (ys t) (is t) (js t)
      have hi : is t = G.perm (xs t) (ys t) (js t) := congrFun heq t
      rwa [if_pos hi] at this
    · rw [if_neg heq]
      exact Finset.prod_nonneg fun t _ => hnn t

end Tensor

end

end UniqueGames.AKKSTV.FL
