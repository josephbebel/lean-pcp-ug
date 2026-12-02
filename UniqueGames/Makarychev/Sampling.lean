import UniqueGames.Makarychev.Grid
import UniqueGames.Makarychev.Rounding
import UniqueGames.AKKSTV.Section2.Lemma21

/-!
# The ball-cutting rounding as a finite random experiment

Reference: arXiv:0903.0367, §2 ("Algorithm"): Lemmas 2.4, 2.5, 2.7, 2.8 and 2.9 and
Corollary 2.6, assembled into the bound `Rounder.rounding_bound` for one run of the rounding.

The paper's rounding makes four random choices: an initial vertex `u` (uniform), an initial label
`i` (with probability `‖uᵢ‖²`), a threshold `t` uniform on `[0, ‖uᵢ‖²]` and a radius `r` uniform on
`[R, 2R]`.

## A deviation from the paper: the two continuous choices are discretized

`t` and `r` are **replaced by uniform choices from arithmetic grids** of `M` points,

`t ∈ {(j+1)·‖uᵢ‖²/M : j < M}`,  `r ∈ {R + (l+1)·R/M : l < M}`,

so that the whole experiment is a *finite* weighted sum and no measure-theoretic layer is needed.
This deviates from the paper's argument, and it costs something: every estimate
acquires an additive error of order `k/M` (`Rounder.err`), where `k = |Lab|`. Nothing else
changes: the constants in Lemmas 2.5, 2.7 and 2.9 are the paper's.

The errors are removed at the very end, in `UniqueGames.Makarychev.main_theorem`: its conclusion
is an *existence* statement about a labeling, there are only finitely many labelings, and `M` may
be chosen freely, so a labeling of value `≥ 1 − C·ε/h − Φ(M)` for **every** `M` yields one of
value `≥ 1 − C·ε/h`. The discretized bound therefore gives the paper's `1 − C·ε/h` exactly.

Justification for discretizing at all: the rounding's guarantee here is existential (polynomial
time is not modelled; see the module docstring of `UniqueGames.Makarychev.Main`), so the algorithm
never has to sample `t` or `r`; only the *counting* has to be right.

## The sample space

`Rounder.Choice = V × Lab × Fin M × Fin M`, weighted by `Rounder.wt`, which is
`‖uᵢ‖²/(|V|·M²)`: the product of `1/|V|`, of `‖uᵢ‖²`, and of the two uniform grid weights. Its
total mass is `1` (`Rounder.expect_one`).
-/

namespace UniqueGames.Makarychev

open SDP AKKSTV Finset
open scoped BigOperators InnerProductSpace
open Probability

noncomputable section

variable {V Lab H K : Type*}
variable [Fintype V] [Fintype Lab] [DecidableEq V] [DecidableEq Lab]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-! ## Indicators -/

/-- The `{0,1}`-indicator of a proposition. -/
def ind (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

@[simp] theorem ind_nonneg (P : Prop) [Decidable P] : 0 ≤ ind P := by
  unfold ind; split <;> norm_num

@[simp] theorem ind_le_one (P : Prop) [Decidable P] : ind P ≤ 1 := by
  unfold ind; split <;> norm_num

theorem ind_eq_one_of {P : Prop} [Decidable P] (h : P) : ind P = 1 := by simp [ind, h]

theorem ind_eq_zero_of {P : Prop} [Decidable P] (h : ¬ P) : ind P = 0 := by simp [ind, h]

theorem ind_le_ind {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) : ind P ≤ ind Q := by
  unfold ind
  split
  · rw [ite_eq_left (h ‹_›)]
  · split <;> norm_num

theorem sum_ind {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    ∑ i, ind (P i) = (((univ : Finset ι).filter P).card : ℝ) := by
  simp [ind, Finset.sum_boole]

/-- A nonnegative family whose support has at most one point sums to at most its sup bound. -/
theorem sum_le_of_subsingleton_support {ι : Type*} [Fintype ι] {g : ι → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hle : ∀ i, g i ≤ b)
    (hsub : ∀ i i', g i ≠ 0 → g i' ≠ 0 → i = i') : ∑ i, g i ≤ b := by
  classical
  by_cases hall : ∀ i, g i = 0
  · simp [hall, hb]
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hzero : ∀ i ∈ (univ : Finset ι), i ≠ i₀ → g i = 0 := by
      intro i _ hi
      by_contra h
      exact hi (hsub i i₀ h hi₀)
    rw [Finset.sum_eq_single i₀ hzero (by simp)]
    exact hle i₀

/-! ## The rounder -/

/-- **All the data the ball-cutting rounding runs on**: an SDP solution `L`, feasible for the two
extra `ℓ₂²` constraints; its CMM normalization `N`; the paper's radius scale `R`, here with
`0 < R ≤ 1/8`; and the number `M` of grid points used for the two discretized choices.

This is data, not a hypothesis: `UniqueGames.Makarychev.main_theorem` constructs a `Rounder` from
its own inputs, using `exists_normalization` for the `N` field. -/
structure Rounder (V Lab H K : Type*) [Fintype V] [Fintype Lab]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] where
  /-- The SDP solution being rounded. -/
  L : VectorLabeling V Lab H
  /-- Its CMM normalization. -/
  N : NormalizedLabeling V Lab K
  /-- `N` is a normalization of `L` (Lemma 2.1(2) and (5)). -/
  isNorm : IsNormalizationOf N L
  /-- `L` satisfies the two extra `ℓ₂²` constraints of the Makarychev–Makarychev SDP. -/
  feasible : SDPFeasible L
  /-- The paper's radius scale. -/
  R : ℝ
  /-- `R` is positive. -/
  Rpos : 0 < R
  /-- `R ≤ 1/8`, which gives both `8R < 2` (used by Corollary 2.3) and `R ≤ 1/4`. -/
  Rle : R ≤ 1 / 8
  /-- The number of grid points for each of the two discretized choices. -/
  M : ℕ
  /-- At least one grid point. -/
  Mpos : 0 < M

namespace Rounder

variable (A : Rounder V Lab H K)

/-- `‖v_p‖²`, the SDP mass of a (vertex, label) pair — the label `p` of the initial vertex is
drawn with this probability, and `t` is drawn below it. -/
def sq (v : V) (p : Lab) : ℝ := ‖A.L.vec v p‖ ^ 2

omit [DecidableEq V] [DecidableEq Lab] in
theorem sq_nonneg (v : V) (p : Lab) : 0 ≤ A.sq v p := by unfold sq; positivity

omit [DecidableEq V] [DecidableEq Lab] in
theorem sum_sq (v : V) : ∑ p, A.sq v p = 1 := A.L.unit v

omit [DecidableEq V] [DecidableEq Lab] in
theorem sq_le_one (v : V) (p : Lab) : A.sq v p ≤ 1 := by
  rw [← A.sum_sq v]
  exact Finset.single_le_sum (fun q _ => A.sq_nonneg v q) (Finset.mem_univ p)

omit [DecidableEq V] [DecidableEq Lab] in
theorem Mcast : (0 : ℝ) < A.M := by exact_mod_cast A.Mpos

omit [DecidableEq V] [DecidableEq Lab] in
theorem R8 : 8 * A.R < 2 := by have := A.Rle; linarith

omit [DecidableEq V] [DecidableEq Lab] in
theorem R4 : A.R ≤ 1 / 4 := by have := A.Rle; linarith

omit [DecidableEq V] [DecidableEq Lab] in
theorem R1 : A.R ≤ 1 := by have := A.Rle; linarith

/-- The finite space of random choices: initial vertex, initial label, threshold index, radius
index. -/
abbrev Choice (A : Rounder V Lab H K) : Type _ := V × Lab × Fin A.M × Fin A.M

/-- The threshold `t` at grid index `j`: the `j`-th of `M` equally spaced points of
`(0, ‖uᵢ‖²]`. -/
def thr (u : V) (i : Lab) (j : Fin A.M) : ℝ := ((j : ℝ) + 1) * (A.sq u i / A.M)

/-- The radius `r` at grid index `l`: the `l`-th of `M` equally spaced points of `(R, 2R]`. -/
def rad (l : Fin A.M) : ℝ := A.R + ((l : ℝ) + 1) * (A.R / A.M)

omit [DecidableEq V] [DecidableEq Lab] in
theorem thr_nonneg (u : V) (i : Lab) (j : Fin A.M) : 0 ≤ A.thr u i j := by
  unfold thr
  have := A.sq_nonneg u i
  have := A.Mcast
  positivity

omit [DecidableEq V] [DecidableEq Lab] in
theorem thr_pos {u : V} {i : Lab} (h : 0 < A.sq u i) (j : Fin A.M) : 0 < A.thr u i j := by
  unfold thr
  have hM := A.Mcast
  have h1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  positivity

omit [DecidableEq V] [DecidableEq Lab] in
theorem thr_le (u : V) (i : Lab) (j : Fin A.M) : A.thr u i j ≤ A.sq u i := by
  unfold thr
  have hM := A.Mcast
  have hj : ((j : ℝ) + 1) ≤ A.M := by
    have : ((j : ℕ) + 1 : ℝ) ≤ (A.M : ℝ) := by exact_mod_cast j.2
    linarith
  have hs : 0 ≤ A.sq u i / A.M := by have := A.sq_nonneg u i; positivity
  calc ((j : ℝ) + 1) * (A.sq u i / A.M) ≤ (A.M : ℝ) * (A.sq u i / A.M) :=
        mul_le_mul_of_nonneg_right hj hs
    _ = A.sq u i := by field_simp

omit [DecidableEq V] [DecidableEq Lab] in
theorem rad_gt (l : Fin A.M) : A.R < A.rad l := by
  unfold rad
  have hM := A.Mcast
  have hR := A.Rpos
  have h1 : (0 : ℝ) < ((l : ℝ) + 1) * (A.R / A.M) := by positivity
  linarith

omit [DecidableEq V] [DecidableEq Lab] in
theorem rad_le (l : Fin A.M) : A.rad l ≤ 2 * A.R := by
  unfold rad
  have hM := A.Mcast
  have hl : ((l : ℝ) + 1) ≤ A.M := by
    have : ((l : ℕ) + 1 : ℝ) ≤ (A.M : ℝ) := by exact_mod_cast l.2
    linarith
  have hs : 0 ≤ A.R / A.M := by have := A.Rpos; positivity
  have : ((l : ℝ) + 1) * (A.R / A.M) ≤ (A.M : ℝ) * (A.R / A.M) :=
    mul_le_mul_of_nonneg_right hl hs
  have heq : (A.M : ℝ) * (A.R / A.M) = A.R := by field_simp
  linarith [heq ▸ this]

/-! ## The ball `S_v`, the set `X`, and the labeling -/

/-- **`S_v`** at a given choice: the labels of `v` that are heavy enough and close enough to the
initial pair.  This is `NormalizedLabeling.ballSet` as a `Finset`. -/
def ball (ω : A.Choice) (v : V) : Finset Lab :=
  (univ : Finset Lab).filter
    (fun p => A.thr ω.1 ω.2.1 ω.2.2.1 ≤ A.sq v p ∧ A.N.dist2 (v, p) (ω.1, ω.2.1) ≤ A.rad ω.2.2.2)

omit [DecidableEq V] [DecidableEq Lab] in
theorem mem_ball {ω : A.Choice} {v : V} {p : Lab} :
    p ∈ A.ball ω v ↔
      A.thr ω.1 ω.2.1 ω.2.2.1 ≤ A.sq v p ∧ A.N.dist2 (v, p) (ω.1, ω.2.1) ≤ A.rad ω.2.2.2 := by
  simp [ball]

omit [DecidableEq V] [DecidableEq Lab] in
theorem mem_ballSet_of_mem_ball {ω : A.Choice} {v : V} {p : Lab} (h : p ∈ A.ball ω v) :
    p ∈ NormalizedLabeling.ballSet A.N A.L ω.1 ω.2.1 (A.thr ω.1 ω.2.1 ω.2.2.1)
      (A.rad ω.2.2.2) v := by
  rw [A.mem_ball] at h
  exact ⟨h.1, h.2⟩

/-- **`X`**: the vertices that receive a label.  By Corollary 2.3 the ball is a singleton
whenever it is nonempty (`ball_subsingleton`), so this is the paper's `X`. -/
def Xset (ω : A.Choice) : Finset V :=
  (univ : Finset V).filter (fun v => (A.ball ω v).Nonempty)

omit [DecidableEq V] [DecidableEq Lab] in
theorem mem_Xset {ω : A.Choice} {v : V} : v ∈ A.Xset ω ↔ (A.ball ω v).Nonempty := by
  simp [Xset]

/-- **The labeling the rounding outputs**: the unique element of `S_v` when there is one, and an
arbitrary label otherwise. -/
def lab [Nonempty Lab] (ω : A.Choice) (v : V) : Lab :=
  if h : (A.ball ω v).Nonempty then h.choose else Classical.arbitrary Lab

omit [DecidableEq V] [DecidableEq Lab] in
theorem lab_mem [Nonempty Lab] {ω : A.Choice} {v : V} (h : v ∈ A.Xset ω) :
    A.lab ω v ∈ A.ball ω v := by
  rw [A.mem_Xset] at h
  rw [lab, dite_eq_left h]
  exact h.choose_spec

/-! ## Nondegeneracy of a choice, and Corollary 2.3 -/

omit [DecidableEq V] [DecidableEq Lab] in
/-- The normalized vector of a label in a ball does not vanish (`ne_zero_of_mem_ballSet`): the
threshold is positive as soon as the initial label carries positive mass. -/
theorem ne_zero_of_mem_ball {ω : A.Choice} (hpos : 0 < A.sq ω.1 ω.2.1) {v : V} {p : Lab}
    (hp : p ∈ A.ball ω v) : A.N.vec v p ≠ 0 :=
  A.N.ne_zero_of_mem_ballSet A.isNorm (A.thr_pos hpos _) (A.mem_ballSet_of_mem_ball hp)

omit [DecidableEq V] [DecidableEq Lab] in
/-- Two labels in balls at (possibly different) vertices are within `4R` of each other. -/
theorem dist2_le_of_mem_ball {ω : A.Choice} {v w : V} {p q : Lab}
    (hp : p ∈ A.ball ω v) (hq : q ∈ A.ball ω w) :
    A.N.dist2 (v, p) (w, q) ≤ 4 * A.R :=
  A.N.dist2_le_of_mem_ballSet (L := A.L) (A.rad_le _) (A.mem_ballSet_of_mem_ball hp)
    (A.mem_ballSet_of_mem_ball hq)

omit [DecidableEq V] [DecidableEq Lab] in
/-- **Corollary 2.3**: a ball never holds two labels. -/
theorem ball_subsingleton {ω : A.Choice} (hpos : 0 < A.sq ω.1 ω.2.1) (v : V) :
    (A.ball ω v).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  exact A.N.eq_of_dist2_le A.R8 (A.ne_zero_of_mem_ball hpos ha) (A.ne_zero_of_mem_ball hpos hb)
    (A.dist2_le_of_mem_ball ha ha) (A.dist2_le_of_mem_ball ha hb)

/-- The indicator form of Corollary 2.3, in the shape the averaging uses: summing the
indicators of `p ∈ S_v` over `p` never exceeds the indicator of `v ∈ X`. -/
theorem sum_ind_mem_ball_le {ω : A.Choice} (hpos : 0 < A.sq ω.1 ω.2.1) (v : V) :
    ∑ p, ind (p ∈ A.ball ω v) ≤ ind (v ∈ A.Xset ω) := by
  classical
  rw [sum_ind]
  have hcard : ((univ : Finset Lab).filter (fun p => p ∈ A.ball ω v)) = A.ball ω v := by
    ext p; simp
  rw [hcard]
  by_cases hne : (A.ball ω v).Nonempty
  · rw [ind_eq_one_of (A.mem_Xset.mpr hne)]
    exact_mod_cast A.ball_subsingleton hpos v
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp

/-! ## The weighted average over the random choices -/

/-- The probability of a single choice: `1/|V|` for the initial vertex, `‖uᵢ‖²` for the initial
label, and `1/M` for each of the two grids. -/
def wt (ω : A.Choice) : ℝ := A.sq ω.1 ω.2.1 / ((Fintype.card V : ℝ) * A.M * A.M)

omit [DecidableEq V] [DecidableEq Lab] in
theorem wt_nonneg (ω : A.Choice) : 0 ≤ A.wt ω := by
  unfold wt
  have := A.sq_nonneg ω.1 ω.2.1
  have := A.Mcast
  positivity

/-- The expectation of a function of the random choices. -/
def expect (f : A.Choice → ℝ) : ℝ := ∑ ω, A.wt ω * f ω

/-- The expectation conditional on the initial vertex `u` — the form in which the paper states
Lemma 2.4, Lemma 2.5, Lemma 2.7 and Lemma 2.9 ("for every choice of the initial
vertex"). -/
def condExpect (u : V) (f : A.Choice → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ l, (A.sq u i / ((A.M : ℝ) * A.M)) * f (u, i, j, l)

omit [DecidableEq V] [DecidableEq Lab] in
theorem expect_eq [Nonempty V] (f : A.Choice → ℝ) :
    A.expect f = (∑ u, A.condExpect u f) / (Fintype.card V : ℝ) := by
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold expect condExpect wt
  rw [Finset.sum_div]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp

omit [DecidableEq V] [DecidableEq Lab] in
theorem condExpect_mono {u : V} {f g : A.Choice → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    A.condExpect u f ≤ A.condExpect u g := by
  unfold condExpect
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
  have hw : 0 ≤ A.sq u i / ((A.M : ℝ) * A.M) := by
    have := A.sq_nonneg u i; have := A.Mcast; positivity
  exact mul_le_mul_of_nonneg_left (h _) hw

omit [DecidableEq V] [DecidableEq Lab] in
/-- Monotonicity of the conditional expectation only needs the pointwise inequality at the
choices of **positive weight** — those whose initial label carries positive SDP mass. -/
theorem condExpect_mono' {u : V} {f g : A.Choice → ℝ}
    (h : ∀ ω : A.Choice, 0 < A.sq ω.1 ω.2.1 → f ω ≤ g ω) :
    A.condExpect u f ≤ A.condExpect u g := by
  unfold condExpect
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
  rcases eq_or_lt_of_le (A.sq_nonneg u i) with h0 | hpos
  · rw [← h0]
    simp
  · have hw : 0 ≤ A.sq u i / ((A.M : ℝ) * A.M) := by have := A.Mcast; positivity
    exact mul_le_mul_of_nonneg_left (h (u, i, j, l) hpos) hw

omit [DecidableEq V] [DecidableEq Lab] in
theorem condExpect_const (u : V) (c : ℝ) : A.condExpect u (fun _ => c) = c := by
  unfold condExpect
  have hM : (0 : ℝ) < A.M := A.Mcast
  have h1 : ∀ i : Lab, (∑ _j : Fin A.M, ∑ _l : Fin A.M,
      (A.sq u i / ((A.M : ℝ) * A.M)) * c) = A.sq u i * c := by
    intro i
    rw [Finset.sum_const, Finset.sum_const]
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [Finset.sum_congr rfl (fun i _ => h1 i), ← Finset.sum_mul, A.sum_sq u, one_mul]

omit [DecidableEq V] [DecidableEq Lab] in
theorem condExpect_nonneg {u : V} {f : A.Choice → ℝ} (h : ∀ ω, 0 ≤ f ω) :
    0 ≤ A.condExpect u f := by
  have h2 := A.condExpect_mono (u := u) (f := fun _ => (0 : ℝ)) (g := f) h
  rwa [A.condExpect_const u 0] at h2

omit [DecidableEq V] [DecidableEq Lab] in
theorem condExpect_le_const {u : V} {f : A.Choice → ℝ} {c : ℝ} (h : ∀ ω, f ω ≤ c) :
    A.condExpect u f ≤ c := by
  have := A.condExpect_mono (u := u) (f := f) (g := fun _ => c) h
  rwa [A.condExpect_const u c] at this

omit [DecidableEq V] [DecidableEq Lab] in
theorem condExpect_add {u : V} (f g : A.Choice → ℝ) :
    A.condExpect u (fun ω => f ω + g ω) = A.condExpect u f + A.condExpect u g := by
  unfold condExpect
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

omit [DecidableEq V] [DecidableEq Lab] in
theorem condExpect_sum {u : V} {ι : Type*} [Fintype ι] (f : ι → A.Choice → ℝ) :
    A.condExpect u (fun ω => ∑ p, f p ω) = ∑ p, A.condExpect u (f p) := by
  unfold condExpect
  calc (∑ i, ∑ j, ∑ l, (A.sq u i / ((A.M : ℝ) * A.M)) * ∑ p, f p (u, i, j, l))
      = ∑ i, ∑ j, ∑ l, ∑ p, (A.sq u i / ((A.M : ℝ) * A.M)) * f p (u, i, j, l) := by
        simp only [Finset.mul_sum]
    _ = ∑ i, ∑ j, ∑ p, ∑ l, (A.sq u i / ((A.M : ℝ) * A.M)) * f p (u, i, j, l) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i, ∑ p, ∑ j, ∑ l, (A.sq u i / ((A.M : ℝ) * A.M)) * f p (u, i, j, l) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ p, ∑ i, ∑ j, ∑ l, (A.sq u i / ((A.M : ℝ) * A.M)) * f p (u, i, j, l) := Finset.sum_comm

/-! ## Lemma 2.4 -/

omit [DecidableEq V] [DecidableEq Lab] in
/-- The initial label is determined by any label in a ball: two initial labels both admitting the
same `p ∈ S_v` would be orthogonal unit vectors within `4R` of each other. -/
theorem initial_label_unique {u v : V} {p : Lab} {i i' : Lab} {j j' l l' : Fin A.M}
    (hpos : 0 < A.sq u i) (hpos' : 0 < A.sq u i')
    (h : p ∈ A.ball (u, i, j, l) v) (h' : p ∈ A.ball (u, i', j', l') v) : i = i' := by
  have hi : A.N.vec u i ≠ 0 := by
    refine fun hz => absurd ((A.isNorm.eq_zero_iff u i).mp hz) ?_
    intro h0
    rw [sq, h0] at hpos
    simp at hpos
  have hi' : A.N.vec u i' ≠ 0 := by
    refine fun hz => absurd ((A.isNorm.eq_zero_iff u i').mp hz) ?_
    intro h0
    rw [sq, h0] at hpos'
    simp at hpos'
  have hd : A.N.dist2 (v, p) (u, i) ≤ 4 * A.R := by
    have := (A.mem_ball.mp h).2
    have := A.rad_le l
    have hR := A.Rpos
    simp only at *
    linarith
  have hd' : A.N.dist2 (v, p) (u, i') ≤ 4 * A.R := by
    have := (A.mem_ball.mp h').2
    have := A.rad_le l'
    have hR := A.Rpos
    simp only at *
    linarith
  exact A.N.eq_of_dist2_le A.R8 hi hi' hd hd'

omit [DecidableEq V] in
/-- **Lemma 2.4.**  For every choice of the initial vertex, the probability that `p` lands in
`S_v` is at most `‖v_p‖²`.

The initial label is forced to be the one matched to `p` (`initial_label_unique`), so only one
term of the sum over initial labels survives; and the threshold test contributes
`min(‖v_p‖², ‖uᵢ‖²)/‖uᵢ‖²`. -/
theorem probui (u v : V) (p : Lab) :
    A.condExpect u (fun ω => ind (p ∈ A.ball ω v)) ≤ A.sq v p := by
  classical
  unfold condExpect
  refine sum_le_of_subsingleton_support (A.sq_nonneg v p) ?_ ?_
  · -- each initial label contributes at most `min (‖v_p‖²) (‖u_i‖²)`
    intro i
    rcases eq_or_lt_of_le (A.sq_nonneg u i) with h0 | hpos
    · rw [← h0]
      simp only [zero_div, zero_mul, Finset.sum_const_zero]
      exact A.sq_nonneg v p
    · have hs : 0 < A.sq u i / A.M := by have := A.Mcast; positivity
      -- drop the radius test and sum it out
      have hstep : (∑ j : Fin A.M, ∑ l : Fin A.M,
            (A.sq u i / ((A.M : ℝ) * A.M)) * ind (p ∈ A.ball (u, i, j, l) v)) ≤
          (A.sq u i / A.M) * ∑ j : Fin A.M, ind (A.thr u i j ≤ A.sq v p) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hle : ∀ l : Fin A.M,
            (A.sq u i / ((A.M : ℝ) * A.M)) * ind (p ∈ A.ball (u, i, j, l) v) ≤
              (A.sq u i / ((A.M : ℝ) * A.M)) * ind (A.thr u i j ≤ A.sq v p) := by
          intro l
          refine mul_le_mul_of_nonneg_left (ind_le_ind ?_) (by have := A.Mcast; positivity)
          intro hmem
          exact (A.mem_ball.mp hmem).1
        refine le_trans (Finset.sum_le_sum fun l _ => hle l) ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hM : (0 : ℝ) < A.M := A.Mcast
        field_simp
        exact le_rfl
      refine le_trans hstep ?_
      rw [sum_ind]
      have hgrid := grid_card_le_of_le (M := A.M) (s := A.sq u i / A.M) (y := A.sq v p)
        hs (A.sq_nonneg v p) (P := fun j : Fin A.M => A.thr u i j ≤ A.sq v p)
        (fun j hj => hj)
      exact le_trans hgrid (min_le_left _ _)
  · -- only one initial label can contribute
    intro i i' hi hi'
    have hex : ∀ i₀ : Lab, (∑ j : Fin A.M, ∑ l : Fin A.M,
        (A.sq u i₀ / ((A.M : ℝ) * A.M)) * ind (p ∈ A.ball (u, i₀, j, l) v)) ≠ 0 →
        0 < A.sq u i₀ ∧ ∃ j l, p ∈ A.ball (u, i₀, j, l) v := by
      intro i₀ hne
      constructor
      · rcases eq_or_lt_of_le (A.sq_nonneg u i₀) with h0 | hpos
        · exact absurd (by rw [← h0]; simp) hne
        · exact hpos
      · by_contra hno
        push Not at hno
        refine hne ?_
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
        rw [ind_eq_zero_of (hno j l), mul_zero]
    obtain ⟨hp, j, l, hjl⟩ := hex i hi
    obtain ⟨hp', j', l', hjl'⟩ := hex i' hi'
    exact A.initial_label_unique hp hp' hjl hjl'


/-! ## Lemma 2.5

The expected size of `X` is at least `|V|/4`. The two displayed inequalities of the paper's proof
are `UniqueGames.Makarychev.dist2_le_of_close` and `UniqueGames.Makarychev.half_normSq_le_min`,
both in `UniqueGames.Makarychev.Rounding`; what is added here is the averaging. -/

/-- The `O(k/M)` price of discretizing, `k = |Lab|`. Every estimate below is the paper's up to
this additive term, and `UniqueGames.Makarychev.main_theorem` sends it to `0` by taking `M` large.
-/
def err : ℝ := (Fintype.card Lab : ℝ) / A.M

omit [DecidableEq V] [DecidableEq Lab] in
theorem err_nonneg : 0 ≤ A.err := by
  unfold err
  have := A.Mcast
  positivity

omit [DecidableEq V] [DecidableEq Lab] in
theorem one_div_le_err [Nonempty Lab] : 1 / (A.M : ℝ) ≤ A.err := by
  unfold err
  have hM := A.Mcast
  have hk : (1 : ℝ) ≤ (Fintype.card Lab : ℝ) := by
    have : 1 ≤ Fintype.card Lab := Fintype.card_pos
    exact_mod_cast this
  gcongr

omit [DecidableEq V] in
/-- **Lemma 2.5, the per-label lower bound.**  If some label `q` of the initial vertex is close
to `v_p` in the original solution, then `p` joins `S_v` with probability at least `‖v_p‖²/2`, up
to the discretization error: the initial label is `q` with probability `‖u_q‖²`, the threshold
test then passes with probability `min(‖v_p‖², ‖u_q‖²)/‖u_q‖²`, and the radius test passes with
probability one because `‖ṽ_p − ũ_q‖² ≤ R < r`. -/
theorem quart_lower (u v : V) (q p : Lab)
    (hclose : ‖A.L.vec v p - A.L.vec u q‖ ^ 2 ≤ A.sq v p * A.R / 2) :
    A.sq v p / 2 - 1 / (A.M : ℝ) ≤ A.condExpect u (fun ω => ind (p ∈ A.ball ω v)) := by
  classical
  have hM := A.Mcast
  rcases eq_or_lt_of_le (A.sq_nonneg v p) with h0 | hvp
  · have hnn : 0 ≤ A.condExpect u (fun ω => ind (p ∈ A.ball ω v)) :=
      A.condExpect_nonneg fun ω => ind_nonneg _
    have : (0 : ℝ) < 1 / (A.M : ℝ) := by positivity
    rw [← h0]
    linarith
  · -- the SDP constraint (5) forces the initial label to be heavy too
    have hmin : A.sq v p / 2 ≤ min (A.sq v p) (A.sq u q) :=
      half_normSq_le_min A.feasible A.R1 hclose
    have huq : 0 < A.sq u q := lt_of_lt_of_le (by linarith) (le_trans hmin (min_le_right _ _))
    have hp0 : A.L.vec v p ≠ 0 := by
      intro h0
      rw [sq, h0] at hvp
      simp at hvp
    have hdist : A.N.dist2 (v, p) (u, q) ≤ A.R :=
      dist2_le_of_close A.isNorm A.Rpos.le hp0 hclose
    have hs : 0 < A.sq u q / A.M := by positivity
    -- keep only the `i = q` term
    have hterm : (∑ j : Fin A.M, ∑ l : Fin A.M,
        (A.sq u q / ((A.M : ℝ) * A.M)) * ind (p ∈ A.ball (u, q, j, l) v)) ≤
          A.condExpect u (fun ω => ind (p ∈ A.ball ω v)) := by
      unfold condExpect
      refine Finset.single_le_sum (f := fun i => ∑ j : Fin A.M, ∑ l : Fin A.M,
        (A.sq u i / ((A.M : ℝ) * A.M)) * ind (p ∈ A.ball (u, i, j, l) v)) ?_ (Finset.mem_univ q)
      intro i _
      refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => ?_
      have : 0 ≤ A.sq u i / ((A.M : ℝ) * A.M) := by have := A.sq_nonneg u i; positivity
      exact mul_nonneg this (ind_nonneg _)
    refine le_trans ?_ hterm
    -- the radius test always passes, so the `l`-sum contributes a factor `M`
    have hrow : ∀ j : Fin A.M,
        (A.sq u q / A.M) * ind (A.thr u q j ≤ A.sq v p) ≤
          ∑ l : Fin A.M, (A.sq u q / ((A.M : ℝ) * A.M)) * ind (p ∈ A.ball (u, q, j, l) v) := by
      intro j
      have hle : ∀ l : Fin A.M,
          (A.sq u q / ((A.M : ℝ) * A.M)) * ind (A.thr u q j ≤ A.sq v p) ≤
            (A.sq u q / ((A.M : ℝ) * A.M)) * ind (p ∈ A.ball (u, q, j, l) v) := by
        intro l
        refine mul_le_mul_of_nonneg_left (ind_le_ind ?_) (by positivity)
        intro hthr
        rw [A.mem_ball]
        exact ⟨hthr, le_trans hdist (A.rad_gt l).le⟩
      refine le_trans ?_ (Finset.sum_le_sum fun l _ => hle l)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      exact le_rfl
    refine le_trans ?_ (Finset.sum_le_sum fun j _ => hrow j)
    rw [← Finset.mul_sum, sum_ind]
    have hgrid := le_grid_card (M := A.M) (s := A.sq u q / A.M) (y := A.sq v p) hs
      (P := fun j : Fin A.M => A.thr u q j ≤ A.sq v p) (fun j hj => hj)
    have hsM : (A.sq u q / A.M) * (A.M : ℝ) = A.sq u q := by field_simp
    rw [hsM] at hgrid
    have h2 : A.sq v p / 2 - A.sq u q / A.M ≤ min (A.sq v p) (A.sq u q) - A.sq u q / A.M := by
      linarith
    have h3 : A.sq u q / A.M ≤ 1 / (A.M : ℝ) := by
      rw [div_le_div_iff_of_pos_right hM]
      exact A.sq_le_one u q
    linarith

/-- **Lemma 2.5.**  For every initial vertex `u` and every vertex `v`, the probability that `v`
receives a label is at least `1/2 − Δ(u,v)/R`, up to the discretization error, where
`Δ(u,v) = ∑ₚ ‖v_p − u_{σ(p)}‖²` is measured along any relabelling `σ`.

The labels `p` for which no `u_q` is close carry little SDP mass — that is the paper's
`∑_{bad p} ‖v_p‖² ≤ (2/R)·Δ(u,v)` — and every *good* `p` joins `S_v` with probability at least
`‖v_p‖²/2` by `quart_lower`, the events being disjoint by Corollary 2.3. -/
theorem quart (u v : V) (σ : Equiv.Perm Lab) :
    1 / 2 - (∑ p, ‖A.L.vec v p - A.L.vec u (σ p)‖ ^ 2) / A.R - A.err
      ≤ A.condExpect u (fun ω => ind (v ∈ A.Xset ω)) := by
  classical
  have hM := A.Mcast
  have hR := A.Rpos
  set D := ∑ p, ‖A.L.vec v p - A.L.vec u (σ p)‖ ^ 2 with hDdef
  set P : Lab → Prop := fun p => ‖A.L.vec v p - A.L.vec u (σ p)‖ ^ 2 ≤ A.sq v p * A.R / 2 with hPdef
  -- the balls at `v` are disjoint over labels, so their probabilities add up inside `X`
  have h1 : ∑ p, A.condExpect u (fun ω => ind (p ∈ A.ball ω v)) ≤
      A.condExpect u (fun ω => ind (v ∈ A.Xset ω)) := by
    rw [← A.condExpect_sum (fun p ω => ind (p ∈ A.ball ω v))]
    exact A.condExpect_mono' fun ω hpos => A.sum_ind_mem_ball_le hpos v
  -- the good labels
  have h2 : ∑ p ∈ univ.filter P, (A.sq v p / 2 - 1 / (A.M : ℝ)) ≤
      ∑ p, A.condExpect u (fun ω => ind (p ∈ A.ball ω v)) := by
    refine le_trans (Finset.sum_le_sum ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_)
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact A.quart_lower u v (σ p) p hp.2
    · intro p _ _
      exact A.condExpect_nonneg fun ω => ind_nonneg _
  -- the bad labels carry little mass
  have hsplit : (∑ p ∈ univ.filter P, A.sq v p) + (∑ p ∈ univ.filter (fun p => ¬ P p), A.sq v p)
      = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not]
    exact A.sum_sq v
  have hbad : (∑ p ∈ univ.filter (fun p => ¬ P p), A.sq v p) ≤ 2 * D / A.R := by
    have hstep : ∀ p ∈ univ.filter (fun p => ¬ P p),
        A.sq v p ≤ 2 * ‖A.L.vec v p - A.L.vec u (σ p)‖ ^ 2 / A.R := by
      intro p hp
      rw [Finset.mem_filter, hPdef] at hp
      have := hp.2
      push Not at this
      rw [le_div_iff₀ hR]
      linarith
    refine le_trans (Finset.sum_le_sum hstep) ?_
    have hsub : (∑ p ∈ univ.filter (fun p => ¬ P p),
        2 * ‖A.L.vec v p - A.L.vec u (σ p)‖ ^ 2 / A.R) ≤
        ∑ p, 2 * ‖A.L.vec v p - A.L.vec u (σ p)‖ ^ 2 / A.R := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
      intro p _ _
      positivity
    refine le_trans hsub ?_
    rw [hDdef, ← Finset.sum_div, ← Finset.mul_sum]
  -- and there are at most `k` good labels
  have hcard : ((univ.filter P).card : ℝ) ≤ (Fintype.card Lab : ℝ) := by
    have : (univ.filter P).card ≤ Fintype.card Lab := by
      simpa using Finset.card_filter_le (univ : Finset Lab) P
    exact_mod_cast this
  have hsum : ∑ p ∈ univ.filter P, (A.sq v p / 2 - 1 / (A.M : ℝ)) =
      (∑ p ∈ univ.filter P, A.sq v p) / 2 - ((univ.filter P).card : ℝ) / A.M := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.sum_div]
    simp [nsmul_eq_mul]
    ring
  rw [hsum] at h2
  have herr : ((univ.filter P).card : ℝ) / A.M ≤ A.err := by
    unfold err
    gcongr
  have hgood : 1 - 2 * D / A.R ≤ ∑ p ∈ univ.filter P, A.sq v p := by linarith
  have h2D : (2 : ℝ) * D / A.R = 2 * (D / A.R) := by ring
  have hhalf : 1 / 2 - D / A.R ≤ (∑ p ∈ univ.filter P, A.sq v p) / 2 := by linarith
  linarith

/-! ## Lemma 2.7

The expected size of the cut between `X` and `V∖X` is `O(ε/R)`.  An edge `(v,w)` with `v ∈ X` and
`w ∉ X` carries a label `p ∈ S_v` whose partner `π(p)` failed one of the two tests defining `S_w`:
either the threshold moved between `‖w_{π(p)}‖²` and `‖v_p‖²`, or the radius moved between
`‖ũᵢ − ṽ_p‖²` and `‖ũᵢ − w̃_{π(p)}‖²`.  Both are estimated by the grid counts. -/

theorem ind_and (P Q : Prop) [Decidable P] [Decidable Q] : ind (P ∧ Q) = ind P * ind Q := by
  unfold ind
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

omit [DecidableEq V] [DecidableEq Lab] in
/-- `‖v_p‖²·‖ṽ_p − w̃_q‖² ≤ 2‖v_p − w_q‖²` — Lemma 2.1(5) with the denominator cleared. -/
theorem sq_mul_dist2_le (v w : V) (p q : Lab) :
    A.sq v p * A.N.dist2 (v, p) (w, q) ≤ 2 * ‖A.L.vec v p - A.L.vec w q‖ ^ 2 := by
  have hd := A.isNorm.dist_le w v q p
  have hmax : A.sq v p ≤ max (‖A.L.vec w q‖ ^ 2) (‖A.L.vec v p‖ ^ 2) := le_max_right _ _
  have hnn : 0 ≤ max (‖A.L.vec w q‖ ^ 2) (‖A.L.vec v p‖ ^ 2) := le_max_of_le_left (by positivity)
  have hdist : A.N.dist2 (v, p) (w, q) = ‖A.N.vec v p - A.N.vec w q‖ ^ 2 := rfl
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · -- both vectors vanish, so `‖v_p‖² = 0`
    have hz : A.sq v p = 0 := le_antisymm (by rw [sq]; rw [← h0] at hmax; exact hmax)
      (A.sq_nonneg v p)
    rw [hz, zero_mul]
    positivity
  · have hle : A.N.dist2 (v, p) (w, q) ≤
        2 * ‖A.L.vec v p - A.L.vec w q‖ ^ 2 / max (‖A.L.vec w q‖ ^ 2) (‖A.L.vec v p‖ ^ 2) := by
      rw [hdist]
      have hsub : ‖A.N.vec v p - A.N.vec w q‖ ^ 2 = ‖A.N.vec v p - A.N.vec w q‖ ^ 2 := rfl
      have := hd
      rw [show ‖A.N.vec v p - A.N.vec w q‖ ^ 2 = ‖A.N.vec v p - A.N.vec w q‖ ^ 2 from rfl]
      exact this
    have hdn : 0 ≤ A.N.dist2 (v, p) (w, q) := A.N.dist2_nonneg _ _
    calc A.sq v p * A.N.dist2 (v, p) (w, q)
        ≤ max (‖A.L.vec w q‖ ^ 2) (‖A.L.vec v p‖ ^ 2) *
            (2 * ‖A.L.vec v p - A.L.vec w q‖ ^ 2 /
              max (‖A.L.vec w q‖ ^ 2) (‖A.L.vec v p‖ ^ 2)) := by
          exact mul_le_mul hmax hle hdn hnn
      _ = 2 * ‖A.L.vec v p - A.L.vec w q‖ ^ 2 := by field_simp

omit [DecidableEq V] in
/-- **The threshold half of Lemma 2.7.**  The probability that `p` lands in `S_v` while the
threshold has already passed `‖w_q‖²` is at most `‖v_p‖² − ‖w_q‖²`, up to one grid step. -/
theorem expcut_threshold (u v w : V) (p q : Lab) :
    A.condExpect u
        (fun ω => ind (p ∈ A.ball ω v ∧ A.sq w q < A.thr ω.1 ω.2.1 ω.2.2.1)) ≤
      max 0 (A.sq v p - A.sq w q) + 1 / (A.M : ℝ) := by
  classical
  have hM := A.Mcast
  have hb : (0 : ℝ) ≤ max 0 (A.sq v p - A.sq w q) + 1 / (A.M : ℝ) := by
    have : (0 : ℝ) ≤ max 0 (A.sq v p - A.sq w q) := le_max_left _ _
    positivity
  unfold condExpect
  refine sum_le_of_subsingleton_support hb ?_ ?_
  · intro i
    rcases eq_or_lt_of_le (A.sq_nonneg u i) with h0 | hpos
    · rw [← h0]
      simp only [zero_div, zero_mul, Finset.sum_const_zero]
      exact hb
    · have hs : 0 < A.sq u i / A.M := by positivity
      have hstep : (∑ j : Fin A.M, ∑ l : Fin A.M,
            (A.sq u i / ((A.M : ℝ) * A.M)) *
              ind (p ∈ A.ball (u, i, j, l) v ∧ A.sq w q < A.thr u i j)) ≤
          (A.sq u i / A.M) *
            ∑ j : Fin A.M, ind (A.sq w q < A.thr u i j ∧ A.thr u i j ≤ A.sq v p) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hle : ∀ l : Fin A.M,
            (A.sq u i / ((A.M : ℝ) * A.M)) *
                ind (p ∈ A.ball (u, i, j, l) v ∧ A.sq w q < A.thr u i j) ≤
              (A.sq u i / ((A.M : ℝ) * A.M)) *
                ind (A.sq w q < A.thr u i j ∧ A.thr u i j ≤ A.sq v p) := by
          intro l
          refine mul_le_mul_of_nonneg_left (ind_le_ind ?_) (by positivity)
          rintro ⟨hmem, hlt⟩
          exact ⟨hlt, (A.mem_ball.mp hmem).1⟩
        refine le_trans (Finset.sum_le_sum fun l _ => hle l) ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        exact le_rfl
      refine le_trans hstep ?_
      rw [sum_ind]
      have hgrid := grid_card_le (M := A.M) (s := A.sq u i / A.M) (x := A.sq w q)
        (y := A.sq v p) hs (A.sq_nonneg w q)
        (P := fun j : Fin A.M => A.sq w q < A.thr u i j ∧ A.thr u i j ≤ A.sq v p)
        (fun j hj => ⟨hj.1.le, hj.2⟩)
      have hsm : A.sq u i / A.M ≤ 1 / (A.M : ℝ) := by
        rw [div_le_div_iff_of_pos_right hM]
        exact A.sq_le_one u i
      linarith
  · intro i i' hi hi'
    have hex : ∀ i₀ : Lab, (∑ j : Fin A.M, ∑ l : Fin A.M,
        (A.sq u i₀ / ((A.M : ℝ) * A.M)) *
          ind (p ∈ A.ball (u, i₀, j, l) v ∧ A.sq w q < A.thr u i₀ j)) ≠ 0 →
        0 < A.sq u i₀ ∧ ∃ j l, p ∈ A.ball (u, i₀, j, l) v := by
      intro i₀ hne
      constructor
      · rcases eq_or_lt_of_le (A.sq_nonneg u i₀) with h0 | hpos
        · exact absurd (by rw [← h0]; simp) hne
        · exact hpos
      · by_contra hno
        push Not at hno
        refine hne ?_
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
        rw [ind_eq_zero_of (fun hc => hno j l hc.1), mul_zero]
    obtain ⟨hp, j, l, hjl⟩ := hex i hi
    obtain ⟨hp', j', l', hjl'⟩ := hex i' hi'
    exact A.initial_label_unique hp hp' hjl hjl'

/-- The arithmetic of `expcut_radius`: `a·b ≤ c + s·t` from `a ≤ s`, `b ≤ d + t` and `s·d ≤ c`. -/
theorem radius_arith {a b c d s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : a ≤ s) (h2 : b ≤ d + t) (h3 : s * d ≤ c) : a * b ≤ c + s * t := by
  nlinarith [h1, h2, h3, ha, hb]

omit [DecidableEq V] in
/-- **The radius half of Lemma 2.7.**  The probability that `p` lands in `S_v` while the radius
falls short of `‖ũᵢ − w̃_q‖²` is at most `2‖v_p − w_q‖²/R`, up to one grid step. -/
theorem expcut_radius (u v w : V) (p q : Lab) :
    A.condExpect u
        (fun ω => ind (p ∈ A.ball ω v ∧ A.rad ω.2.2.2 < A.N.dist2 (w, q) (ω.1, ω.2.1))) ≤
      2 * ‖A.L.vec v p - A.L.vec w q‖ ^ 2 / A.R + A.sq v p / A.M := by
  classical
  have hM := A.Mcast
  have hR := A.Rpos
  have hb : (0 : ℝ) ≤ 2 * ‖A.L.vec v p - A.L.vec w q‖ ^ 2 / A.R + A.sq v p / A.M := by
    have := A.sq_nonneg v p
    positivity
  unfold condExpect
  refine sum_le_of_subsingleton_support hb ?_ ?_
  · intro i
    rcases eq_or_lt_of_le (A.sq_nonneg u i) with h0 | hpos
    · rw [← h0]
      simp only [zero_div, zero_mul, Finset.sum_const_zero]
      exact hb
    · have hs : 0 < A.sq u i / A.M := by positivity
      have hsr : 0 < A.R / A.M := by positivity
      -- split the event into a threshold test and a radius test
      have hsplit : ∀ (j l : Fin A.M),
          ind (p ∈ A.ball (u, i, j, l) v ∧ A.rad l < A.N.dist2 (w, q) (u, i)) ≤
            ind (A.thr u i j ≤ A.sq v p) *
              ind (A.N.dist2 (v, p) (u, i) ≤ A.rad l ∧ A.rad l < A.N.dist2 (w, q) (u, i)) := by
        intro j l
        rw [← ind_and]
        refine ind_le_ind ?_
        rintro ⟨hmem, hlt⟩
        exact ⟨(A.mem_ball.mp hmem).1, (A.mem_ball.mp hmem).2, hlt⟩
      have hprod : (∑ j : Fin A.M, ∑ l : Fin A.M,
            (A.sq u i / ((A.M : ℝ) * A.M)) *
              ind (p ∈ A.ball (u, i, j, l) v ∧ A.rad l < A.N.dist2 (w, q) (u, i))) ≤
          ((A.sq u i / A.M) * ∑ j : Fin A.M, ind (A.thr u i j ≤ A.sq v p)) *
            ((∑ l : Fin A.M,
              ind (A.N.dist2 (v, p) (u, i) ≤ A.rad l ∧
                A.rad l < A.N.dist2 (w, q) (u, i))) / A.M) := by
        have hrow : ∀ j : Fin A.M, (∑ l : Fin A.M,
              (A.sq u i / ((A.M : ℝ) * A.M)) *
                ind (p ∈ A.ball (u, i, j, l) v ∧ A.rad l < A.N.dist2 (w, q) (u, i))) ≤
            (A.sq u i / ((A.M : ℝ) * A.M)) * ind (A.thr u i j ≤ A.sq v p) *
              (∑ l : Fin A.M, ind (A.N.dist2 (v, p) (u, i) ≤ A.rad l ∧
                A.rad l < A.N.dist2 (w, q) (u, i))) := by
          intro j
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun l _ => ?_
          have := hsplit j l
          have hw : (0 : ℝ) ≤ A.sq u i / ((A.M : ℝ) * A.M) := by positivity
          calc (A.sq u i / ((A.M : ℝ) * A.M)) *
                ind (p ∈ A.ball (u, i, j, l) v ∧ A.rad l < A.N.dist2 (w, q) (u, i))
              ≤ (A.sq u i / ((A.M : ℝ) * A.M)) *
                (ind (A.thr u i j ≤ A.sq v p) *
                  ind (A.N.dist2 (v, p) (u, i) ≤ A.rad l ∧
                    A.rad l < A.N.dist2 (w, q) (u, i))) := mul_le_mul_of_nonneg_left this hw
            _ = (A.sq u i / ((A.M : ℝ) * A.M)) * ind (A.thr u i j ≤ A.sq v p) *
                  ind (A.N.dist2 (v, p) (u, i) ≤ A.rad l ∧
                    A.rad l < A.N.dist2 (w, q) (u, i)) := by ring
        refine le_trans (Finset.sum_le_sum fun j _ => hrow j) ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        have hMne : (A.M : ℝ) ≠ 0 := ne_of_gt hM
        field_simp
        ring_nf
        exact le_rfl
      refine le_trans hprod ?_
      -- the threshold factor
      rw [sum_ind, sum_ind]
      have hthr := grid_card_le_of_le (M := A.M) (s := A.sq u i / A.M) (y := A.sq v p)
        hs (A.sq_nonneg v p) (P := fun j : Fin A.M => A.thr u i j ≤ A.sq v p) (fun j hj => hj)
      have hthr' : (A.sq u i / A.M) *
          (((univ : Finset (Fin A.M)).filter (fun j : Fin A.M => A.thr u i j ≤ A.sq v p)).card : ℝ)
            ≤ A.sq v p := le_trans hthr (min_le_left _ _)
      -- the radius factor
      have hrad := grid_card_le (M := A.M) (s := A.R / A.M)
        (x := max 0 (A.N.dist2 (v, p) (u, i) - A.R)) (y := A.N.dist2 (w, q) (u, i) - A.R)
        hsr (le_max_left _ _)
        (P := fun l : Fin A.M => A.N.dist2 (v, p) (u, i) ≤ A.rad l ∧
          A.rad l < A.N.dist2 (w, q) (u, i))
        (by
          intro l hl
          have h1 : A.rad l = A.R + ((l : ℝ) + 1) * (A.R / A.M) := rfl
          constructor
          · refine max_le ?_ ?_
            · have := A.rad_gt l
              rw [h1] at this
              linarith
            · have := hl.1
              rw [h1] at this
              linarith
          · have := hl.2
            rw [h1] at this
            linarith)
      have hcl : (((univ : Finset (Fin A.M)).filter
            (fun l : Fin A.M => A.N.dist2 (v, p) (u, i) ≤ A.rad l ∧
              A.rad l < A.N.dist2 (w, q) (u, i))).card : ℝ) / A.M ≤
          A.N.dist2 (v, p) (w, q) / A.R + 1 / (A.M : ℝ) := by
        have htri : A.N.dist2 (w, q) (u, i) - A.N.dist2 (v, p) (u, i) ≤
            A.N.dist2 (v, p) (w, q) := by
          have h := A.N.dist2_triangle (w, q) (v, p) (u, i)
          have hc := A.N.dist2_comm (w, q) (v, p)
          linarith [hc ▸ h]
        have hmax : max 0 (A.N.dist2 (w, q) (u, i) - A.R -
            max 0 (A.N.dist2 (v, p) (u, i) - A.R)) ≤ A.N.dist2 (v, p) (w, q) := by
          refine max_le (A.N.dist2_nonneg _ _) ?_
          have h1 : A.N.dist2 (v, p) (u, i) - A.R ≤ max 0 (A.N.dist2 (v, p) (u, i) - A.R) :=
            le_max_right _ _
          linarith
        have hstep : (A.R / A.M) * (((univ : Finset (Fin A.M)).filter
              (fun l : Fin A.M => A.N.dist2 (v, p) (u, i) ≤ A.rad l ∧
                A.rad l < A.N.dist2 (w, q) (u, i))).card : ℝ) ≤
            A.N.dist2 (v, p) (w, q) + A.R / A.M := by linarith
        have heq1 : (((univ : Finset (Fin A.M)).filter
              (fun l : Fin A.M => A.N.dist2 (v, p) (u, i) ≤ A.rad l ∧
                A.rad l < A.N.dist2 (w, q) (u, i))).card : ℝ) / A.M =
            ((A.R / A.M) * (((univ : Finset (Fin A.M)).filter
              (fun l : Fin A.M => A.N.dist2 (v, p) (u, i) ≤ A.rad l ∧
                A.rad l < A.N.dist2 (w, q) (u, i))).card : ℝ)) / A.R := by
          field_simp
        have heq2 : A.N.dist2 (v, p) (w, q) / A.R + 1 / (A.M : ℝ) =
            (A.N.dist2 (v, p) (w, q) + A.R / A.M) / A.R := by
          field_simp
        rw [heq1, heq2]
        exact div_le_div_of_nonneg_right hstep A.Rpos.le
      have hclnn : (0 : ℝ) ≤ (((univ : Finset (Fin A.M)).filter
          (fun l : Fin A.M => A.N.dist2 (v, p) (u, i) ≤ A.rad l ∧
            A.rad l < A.N.dist2 (w, q) (u, i))).card : ℝ) / A.M := by positivity
      have hthr_nn : (0 : ℝ) ≤ (A.sq u i / A.M) *
          (((univ : Finset (Fin A.M)).filter
            (fun j : Fin A.M => A.thr u i j ≤ A.sq v p)).card : ℝ) := by positivity
      have hkey : A.sq v p * (A.N.dist2 (v, p) (w, q) / A.R) ≤
          2 * ‖A.L.vec v p - A.L.vec w q‖ ^ 2 / A.R := by
        have hmul := A.sq_mul_dist2_le v w p q
        have : (A.sq v p * A.N.dist2 (v, p) (w, q)) / A.R ≤
            (2 * ‖A.L.vec v p - A.L.vec w q‖ ^ 2) / A.R :=
          div_le_div_of_nonneg_right hmul A.Rpos.le
        calc A.sq v p * (A.N.dist2 (v, p) (w, q) / A.R)
            = (A.sq v p * A.N.dist2 (v, p) (w, q)) / A.R := by ring
          _ ≤ (2 * ‖A.L.vec v p - A.L.vec w q‖ ^ 2) / A.R := this
          _ = 2 * ‖A.L.vec v p - A.L.vec w q‖ ^ 2 / A.R := by ring
      have hfin : A.sq v p / A.M = A.sq v p * (1 / (A.M : ℝ)) := by ring
      rw [hfin]
      exact radius_arith hthr_nn hclnn hthr' hcl hkey
  · intro i i' hi hi'
    have hex : ∀ i₀ : Lab, (∑ j : Fin A.M, ∑ l : Fin A.M,
        (A.sq u i₀ / ((A.M : ℝ) * A.M)) *
          ind (p ∈ A.ball (u, i₀, j, l) v ∧
            A.rad l < A.N.dist2 (w, q) (u, i₀))) ≠ 0 →
        0 < A.sq u i₀ ∧ ∃ j l, p ∈ A.ball (u, i₀, j, l) v := by
      intro i₀ hne
      constructor
      · rcases eq_or_lt_of_le (A.sq_nonneg u i₀) with h0 | hpos
        · exact absurd (by rw [← h0]; simp) hne
        · exact hpos
      · by_contra hno
        push Not at hno
        refine hne ?_
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
        rw [ind_eq_zero_of (fun hc => hno j l hc.1), mul_zero]
    obtain ⟨hp, j, l, hjl⟩ := hex i hi
    obtain ⟨hp', j', l', hjl'⟩ := hex i' hi'
    exact A.initial_label_unique hp hp' hjl hjl'

omit [DecidableEq V] [DecidableEq Lab] in
theorem condExpect_smul {u : V} (c : ℝ) (f : A.Choice → ℝ) :
    A.condExpect u (fun ω => c * f ω) = c * A.condExpect u f := by
  unfold condExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- **The pointwise decomposition behind Lemma 2.7.**  If `v` gets a label but `w` does not,
then `S_w` is empty, so the partner `π(p)` of `v`'s label failed either the threshold test or the
radius test. -/
theorem ind_cut_le [Nonempty Lab] (ω : A.Choice) (v w : V) (π : Equiv.Perm Lab) :
    ind (v ∈ A.Xset ω ∧ w ∉ A.Xset ω) ≤
      ∑ p, (ind (p ∈ A.ball ω v ∧ A.sq w (π p) < A.thr ω.1 ω.2.1 ω.2.2.1) +
        ind (p ∈ A.ball ω v ∧ A.rad ω.2.2.2 < A.N.dist2 (w, π p) (ω.1, ω.2.1))) := by
  classical
  by_cases hcase : v ∈ A.Xset ω ∧ w ∉ A.Xset ω
  · rw [ind_eq_one_of hcase]
    have hp₀ : A.lab ω v ∈ A.ball ω v := A.lab_mem hcase.1
    have hnot : π (A.lab ω v) ∉ A.ball ω w := by
      intro hmem
      exact hcase.2 (A.mem_Xset.mpr ⟨_, hmem⟩)
    have hdis : A.sq w (π (A.lab ω v)) < A.thr ω.1 ω.2.1 ω.2.2.1 ∨
        A.rad ω.2.2.2 < A.N.dist2 (w, π (A.lab ω v)) (ω.1, ω.2.1) := by
      by_contra hc
      push Not at hc
      exact hnot (A.mem_ball.mpr ⟨hc.1, hc.2⟩)
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun p => ind (p ∈ A.ball ω v ∧ A.sq w (π p) < A.thr ω.1 ω.2.1 ω.2.2.1) +
        ind (p ∈ A.ball ω v ∧ A.rad ω.2.2.2 < A.N.dist2 (w, π p) (ω.1, ω.2.1)))
      (fun p _ => add_nonneg (ind_nonneg _) (ind_nonneg _)) (Finset.mem_univ (A.lab ω v)))
    rcases hdis with h | h
    · rw [ind_eq_one_of (show A.lab ω v ∈ A.ball ω v ∧
        A.sq w (π (A.lab ω v)) < A.thr ω.1 ω.2.1 ω.2.2.1 from ⟨hp₀, h⟩)]
      have := ind_nonneg (A.lab ω v ∈ A.ball ω v ∧
        A.rad ω.2.2.2 < A.N.dist2 (w, π (A.lab ω v)) (ω.1, ω.2.1))
      linarith
    · rw [ind_eq_one_of (show A.lab ω v ∈ A.ball ω v ∧
        A.rad ω.2.2.2 < A.N.dist2 (w, π (A.lab ω v)) (ω.1, ω.2.1) from ⟨hp₀, h⟩)]
      have := ind_nonneg (A.lab ω v ∈ A.ball ω v ∧
        A.sq w (π (A.lab ω v)) < A.thr ω.1 ω.2.1 ω.2.2.1)
      linarith
  · rw [ind_eq_zero_of hcase]
    exact Finset.sum_nonneg fun p _ => add_nonneg (ind_nonneg _) (ind_nonneg _)

/-- **Lemma 2.7.**  For every initial vertex, the probability that an edge `(v,w)` is cut by
`X` is at most `6·ε_{vw}/R`, up to the discretization error — the paper's bound, with
`ε_{vw} = ½∑ₚ‖v_p − w_{π(p)}‖²`. -/
theorem expcut [Nonempty Lab] (u v w : V) (π : Equiv.Perm Lab) :
    A.condExpect u (fun ω => ind (v ∈ A.Xset ω ∧ w ∉ A.Xset ω)) ≤
      3 * (∑ p, ‖A.L.vec v p - A.L.vec w (π p)‖ ^ 2) / A.R + 2 * A.err := by
  classical
  have hM := A.Mcast
  have hR := A.Rpos
  set E := ∑ p, ‖A.L.vec v p - A.L.vec w (π p)‖ ^ 2 with hE
  have hEnn : 0 ≤ E := Finset.sum_nonneg fun p _ => by positivity
  -- pointwise decomposition, then linearity
  have h1 : A.condExpect u (fun ω => ind (v ∈ A.Xset ω ∧ w ∉ A.Xset ω)) ≤
      A.condExpect u (fun ω => ∑ p,
        (ind (p ∈ A.ball ω v ∧ A.sq w (π p) < A.thr ω.1 ω.2.1 ω.2.2.1) +
          ind (p ∈ A.ball ω v ∧ A.rad ω.2.2.2 < A.N.dist2 (w, π p) (ω.1, ω.2.1)))) :=
    A.condExpect_mono fun ω => A.ind_cut_le ω v w π
  have h2 : A.condExpect u (fun ω => ∑ p,
        (ind (p ∈ A.ball ω v ∧ A.sq w (π p) < A.thr ω.1 ω.2.1 ω.2.2.1) +
          ind (p ∈ A.ball ω v ∧ A.rad ω.2.2.2 < A.N.dist2 (w, π p) (ω.1, ω.2.1)))) =
      ∑ p, (A.condExpect u
          (fun ω => ind (p ∈ A.ball ω v ∧ A.sq w (π p) < A.thr ω.1 ω.2.1 ω.2.2.1)) +
        A.condExpect u
          (fun ω => ind (p ∈ A.ball ω v ∧ A.rad ω.2.2.2 < A.N.dist2 (w, π p) (ω.1, ω.2.1)))) := by
    rw [A.condExpect_sum (fun p ω =>
      ind (p ∈ A.ball ω v ∧ A.sq w (π p) < A.thr ω.1 ω.2.1 ω.2.2.1) +
        ind (p ∈ A.ball ω v ∧ A.rad ω.2.2.2 < A.N.dist2 (w, π p) (ω.1, ω.2.1)))]
    exact Finset.sum_congr rfl fun p _ => A.condExpect_add _ _
  -- the two halves, label by label
  have h3 : ∀ p : Lab,
      A.condExpect u (fun ω => ind (p ∈ A.ball ω v ∧ A.sq w (π p) < A.thr ω.1 ω.2.1 ω.2.2.1)) +
        A.condExpect u
          (fun ω => ind (p ∈ A.ball ω v ∧ A.rad ω.2.2.2 < A.N.dist2 (w, π p) (ω.1, ω.2.1))) ≤
      ‖A.L.vec v p - A.L.vec w (π p)‖ ^ 2 + 1 / (A.M : ℝ) +
        (2 * ‖A.L.vec v p - A.L.vec w (π p)‖ ^ 2 / A.R + A.sq v p / A.M) := by
    intro p
    have ha := A.expcut_threshold u v w p (π p)
    have hb := A.expcut_radius u v w p (π p)
    have hmax : max 0 (A.sq v p - A.sq w (π p)) ≤ ‖A.L.vec v p - A.L.vec w (π p)‖ ^ 2 := by
      refine max_le (by positivity) ?_
      have := A.feasible.normSq_le v w p (π p)
      unfold sq
      linarith
    linarith
  have h4 : ∑ p, (‖A.L.vec v p - A.L.vec w (π p)‖ ^ 2 + 1 / (A.M : ℝ) +
        (2 * ‖A.L.vec v p - A.L.vec w (π p)‖ ^ 2 / A.R + A.sq v p / A.M)) =
      E + (Fintype.card Lab : ℝ) / A.M + (2 * E / A.R + 1 / (A.M : ℝ)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have e1 : (∑ _p : Lab, 1 / (A.M : ℝ)) = (Fintype.card Lab : ℝ) / A.M := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
    have e2 : (∑ p : Lab, 2 * ‖A.L.vec v p - A.L.vec w (π p)‖ ^ 2 / A.R) = 2 * E / A.R := by
      rw [hE, Finset.mul_sum, Finset.sum_div]
    have e3 : (∑ p : Lab, A.sq v p / A.M) = 1 / (A.M : ℝ) := by
      rw [← Finset.sum_div, A.sum_sq v]
    rw [e1, e2, e3, ← hE]
  have hkey : ∑ p, (A.condExpect u
        (fun ω => ind (p ∈ A.ball ω v ∧ A.sq w (π p) < A.thr ω.1 ω.2.1 ω.2.2.1)) +
      A.condExpect u
        (fun ω => ind (p ∈ A.ball ω v ∧ A.rad ω.2.2.2 < A.N.dist2 (w, π p) (ω.1, ω.2.1)))) ≤
      E + (Fintype.card Lab : ℝ) / A.M + (2 * E / A.R + 1 / (A.M : ℝ)) := by
    rw [← h4]
    exact Finset.sum_le_sum fun p _ => h3 p
  rw [h2] at h1
  have hEle : E ≤ E / A.R := by
    rw [le_div_iff₀ hR]
    nlinarith [A.R1, hEnn]
  have herr1 : (Fintype.card Lab : ℝ) / A.M = A.err := rfl
  have herr2 : 1 / (A.M : ℝ) ≤ A.err := A.one_div_le_err
  have h3E : 3 * E / A.R = E / A.R + 2 * E / A.R := by ring
  linarith

/-! ## Lemma 2.9 -/

/-- **Lemma 2.9.**  For every initial vertex, the probability that the constraint on `(v,w)` is
violated *while both endpoints receive labels* is at most `4·ε_{vw}`.

A violated constraint between two labelled endpoints means the matched label `σ_{vw}(p)` differs
from `π_{vw}(p)`, and then Lemma 2.1(5) makes `p` expensive: `‖v_p − w_{π(p)}‖² ≥ ‖v_p‖²/2`
(`normSq_sub_half_le_of_ne`).  Lemma 2.4 converts that into the bound. -/
theorem epsuv [Nonempty Lab] (u v w : V) (π : Equiv.Perm Lab) :
    A.condExpect u
        (fun ω => ind (v ∈ A.Xset ω ∧ w ∈ A.Xset ω ∧ π (A.lab ω v) ≠ A.lab ω w)) ≤
      2 * ∑ p, ‖A.L.vec v p - A.L.vec w (π p)‖ ^ 2 := by
  classical
  -- pointwise: a violated constraint exhibits an expensive label in `S_v`
  have hpt : ∀ ω : A.Choice, 0 < A.sq ω.1 ω.2.1 →
      ind (v ∈ A.Xset ω ∧ w ∈ A.Xset ω ∧ π (A.lab ω v) ≠ A.lab ω w) ≤
        ∑ p, ind (A.sq v p ≤ 2 * ‖A.L.vec v p - A.L.vec w (π p)‖ ^ 2) *
          ind (p ∈ A.ball ω v) := by
    intro ω hpos
    by_cases hcase : v ∈ A.Xset ω ∧ w ∈ A.Xset ω ∧ π (A.lab ω v) ≠ A.lab ω w
    · rw [ind_eq_one_of hcase]
      obtain ⟨hv, hw, hne⟩ := hcase
      have hp : A.lab ω v ∈ A.ball ω v := A.lab_mem hv
      have hq : A.lab ω w ∈ A.ball ω w := A.lab_mem hw
      have hq0 : A.N.vec w (A.lab ω w) ≠ 0 := A.ne_zero_of_mem_ball hpos hq
      have hd : A.N.dist2 (v, A.lab ω v) (w, A.lab ω w) ≤ 4 * A.R :=
        A.dist2_le_of_mem_ball hp hq
      have hexp : A.sq v (A.lab ω v) ≤
          2 * ‖A.L.vec v (A.lab ω v) - A.L.vec w (π (A.lab ω v))‖ ^ 2 := by
        have := normSq_sub_half_le_of_ne A.isNorm A.R4 hne hq0 hd
        unfold sq
        linarith
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun p => ind (A.sq v p ≤ 2 * ‖A.L.vec v p - A.L.vec w (π p)‖ ^ 2) *
          ind (p ∈ A.ball ω v))
        (fun p _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)) (Finset.mem_univ (A.lab ω v)))
      rw [ind_eq_one_of hexp, ind_eq_one_of hp]
      norm_num
    · rw [ind_eq_zero_of hcase]
      exact Finset.sum_nonneg fun p _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)
  refine le_trans (A.condExpect_mono' hpt) ?_
  rw [A.condExpect_sum (fun p ω =>
    ind (A.sq v p ≤ 2 * ‖A.L.vec v p - A.L.vec w (π p)‖ ^ 2) * ind (p ∈ A.ball ω v))]
  have hterm : ∀ p : Lab,
      A.condExpect u (fun ω => ind (A.sq v p ≤ 2 * ‖A.L.vec v p - A.L.vec w (π p)‖ ^ 2) *
          ind (p ∈ A.ball ω v)) ≤ 2 * ‖A.L.vec v p - A.L.vec w (π p)‖ ^ 2 := by
    intro p
    rw [A.condExpect_smul]
    by_cases hc : A.sq v p ≤ 2 * ‖A.L.vec v p - A.L.vec w (π p)‖ ^ 2
    · rw [ind_eq_one_of hc, one_mul]
      exact le_trans (A.probui u v p) hc
    · rw [ind_eq_zero_of hc, zero_mul]
      positivity
  refine le_trans (Finset.sum_le_sum fun p _ => hterm p) ?_
  rw [Finset.mul_sum]

/-! ## Averaging over the initial vertex -/

section Global

variable [Nonempty V] [Nonempty Lab]

omit [DecidableEq V] [DecidableEq Lab] [Nonempty V] [Nonempty Lab] in
theorem expect_mono {f g : A.Choice → ℝ} (h : ∀ ω, f ω ≤ g ω) : A.expect f ≤ A.expect g := by
  unfold expect
  exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (A.wt_nonneg ω)

omit [DecidableEq V] [DecidableEq Lab] [Nonempty V] [Nonempty Lab] in
theorem expect_nonneg {f : A.Choice → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ A.expect f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (A.wt_nonneg ω) (h ω)

omit [DecidableEq V] [DecidableEq Lab] [Nonempty V] [Nonempty Lab] in
theorem expect_add (f g : A.Choice → ℝ) :
    A.expect (fun ω => f ω + g ω) = A.expect f + A.expect g := by
  unfold expect
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

omit [DecidableEq V] [DecidableEq Lab] [Nonempty V] [Nonempty Lab] in
theorem expect_smul (c : ℝ) (f : A.Choice → ℝ) :
    A.expect (fun ω => c * f ω) = c * A.expect f := by
  unfold expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by ring

omit [DecidableEq V] [DecidableEq Lab] [Nonempty V] [Nonempty Lab] in
theorem expect_sum {ι : Type*} [Fintype ι] (f : ι → A.Choice → ℝ) :
    A.expect (fun ω => ∑ p, f p ω) = ∑ p, A.expect (f p) := by
  unfold expect
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

omit [DecidableEq V] [DecidableEq Lab] [Nonempty Lab] in
theorem expect_one : A.expect (fun _ => (1 : ℝ)) = 1 := by
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [A.expect_eq]
  have h1 : ∀ u : V, A.condExpect u (fun _ => (1 : ℝ)) = 1 := fun u => A.condExpect_const u 1
  rw [Finset.sum_congr rfl (fun u _ => h1 u), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

omit [DecidableEq V] [DecidableEq Lab] [Nonempty Lab] in
theorem expect_const (c : ℝ) : A.expect (fun _ => c) = c := by
  have hfun : (fun _ : A.Choice => c) = (fun _ : A.Choice => c * 1) := by funext ω; ring
  rw [hfun, A.expect_smul, A.expect_one, mul_one]

omit [DecidableEq V] [DecidableEq Lab] [Nonempty Lab] in
theorem expect_le_of_condExpect_le {f : A.Choice → ℝ} {c : ℝ} (h : ∀ u, A.condExpect u f ≤ c) :
    A.expect f ≤ c := by
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [A.expect_eq, div_le_iff₀ hn]
  calc (∑ u, A.condExpect u f) ≤ ∑ _u : V, c := Finset.sum_le_sum fun u _ => h u
    _ = c * (Fintype.card V : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

omit [DecidableEq V] [DecidableEq Lab] [Nonempty Lab] in
/-- The averaged form of a family of conditional bounds, one per initial vertex. -/
theorem le_expect_of_le_condExpect {f : A.Choice → ℝ} {g : V → ℝ}
    (h : ∀ u, g u ≤ A.condExpect u f) :
    (∑ u, g u) / (Fintype.card V : ℝ) ≤ A.expect f := by
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [A.expect_eq]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => h u) hn.le

omit [DecidableEq V] [Nonempty V] [Nonempty Lab] in
/-- `∑ₚ ‖v_p − u_{σ(p)}‖² = 2ρ(v,u)` when `σ` is the maximum-weight matching. -/
theorem sum_dist_bestPerm (v u : V) :
    ∑ p, ‖A.L.vec v p - A.L.vec u (A.L.bestPerm v u p)‖ ^ 2 = 2 * A.L.rho v u := by
  have h := A.L.half_sum_dist_sq v u (A.L.bestPerm v u)
  rw [A.L.corr_bestPerm v u] at h
  unfold SDP.VectorLabeling.rho
  linarith

omit [DecidableEq V] [DecidableEq Lab] [Nonempty V] [Nonempty Lab] in
/-- `∑ₚ ‖v_p − w_{π(p)}‖² = 2ε_{vw}`. -/
theorem sum_dist_perm (v w : V) (π : Equiv.Perm Lab) :
    ∑ p, ‖A.L.vec v p - A.L.vec w (π p)‖ ^ 2 = 2 * (1 - A.L.corr v w π) := by
  have h := A.L.half_sum_dist_sq v w π
  linarith

/-- **Lemma 2.5, averaged over the initial vertex.**  The expected fraction of vertices that
receive a label is at least `1/2 − 2·E[ρ]/R`, up to the discretization error.  With the
Arora et al. input `E[ρ] ≤ R/8` this is the paper's `E|X| ≥ |V|/4`. -/
theorem expect_X_ge :
    1 / 2 - 2 * globalRho A.L / A.R - A.err ≤
      A.expect (fun ω => ((A.Xset ω).card : ℝ) / (Fintype.card V : ℝ)) := by
  classical
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hR := A.Rpos
  have hcard : ∀ ω : A.Choice, ((A.Xset ω).card : ℝ) = ∑ v, ind (v ∈ A.Xset ω) := by
    intro ω
    have hfilter : (univ : Finset V).filter (fun v => v ∈ A.Xset ω) = A.Xset ω := by
      ext v; simp
    rw [sum_ind, hfilter]
  have hrw : A.expect (fun ω => ((A.Xset ω).card : ℝ) / (Fintype.card V : ℝ)) =
      (∑ v, A.expect (fun ω => ind (v ∈ A.Xset ω))) / (Fintype.card V : ℝ) := by
    have hfun : (fun ω : A.Choice => ((A.Xset ω).card : ℝ) / (Fintype.card V : ℝ)) =
        (fun ω : A.Choice => (1 / (Fintype.card V : ℝ)) * ∑ v, ind (v ∈ A.Xset ω)) := by
      funext ω
      rw [← hcard ω]
      ring
    rw [hfun, A.expect_smul, A.expect_sum]
    ring
  rw [hrw, le_div_iff₀ hn]
  -- per vertex: average Lemma 2.5 over the initial vertex
  have hper : ∀ v : V,
      (1 / 2 - A.err) - 2 * (∑ u, A.L.rho v u) / (A.R * (Fintype.card V : ℝ)) ≤
        A.expect (fun ω => ind (v ∈ A.Xset ω)) := by
    intro v
    have h1 : ∀ u : V,
        1 / 2 - 2 * A.L.rho v u / A.R - A.err ≤
          A.condExpect u (fun ω => ind (v ∈ A.Xset ω)) := by
      intro u
      have hq := A.quart u v (A.L.bestPerm v u)
      rwa [A.sum_dist_bestPerm v u] at hq
    have h2 := A.le_expect_of_le_condExpect h1
    refine le_trans (le_of_eq ?_) h2
    have hid : (∑ u : V, (1 / 2 - 2 * A.L.rho v u / A.R - A.err)) =
        (Fintype.card V : ℝ) * (1 / 2 - A.err) - 2 * (∑ u, A.L.rho v u) / A.R := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
      have : (∑ u : V, 2 * A.L.rho v u / A.R) = 2 * (∑ u, A.L.rho v u) / A.R := by
        rw [Finset.mul_sum, Finset.sum_div]
      rw [this]
      ring
    rw [hid]
    field_simp
  -- sum over the vertices
  have hsum : (1 / 2 - 2 * globalRho A.L / A.R - A.err) * (Fintype.card V : ℝ) =
      ∑ v : V, ((1 / 2 - A.err) - 2 * (∑ u, A.L.rho v u) / (A.R * (Fintype.card V : ℝ))) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h1 : (∑ v : V, 2 * (∑ u, A.L.rho v u) / (A.R * (Fintype.card V : ℝ))) =
        2 * (∑ v : V, ∑ u : V, A.L.rho v u) / (A.R * (Fintype.card V : ℝ)) := by
      rw [Finset.mul_sum, Finset.sum_div]
    rw [h1]
    unfold globalRho
    field_simp
    ring
  rw [hsum]
  exact Finset.sum_le_sum fun v _ => hper v

/-! ## The cut, the violated constraints, and the value -/

theorem prob_eq_sum {α : Type*} [Fintype α] (μ : FDist α) (E : α → Prop) [DecidablePred E] :
    μ.prob E = ∑ a, (μ.p a : ℝ) * ind (E a) := by
  unfold FDist.prob FDist.probNNReal
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : E a <;> simp [h, ind]

omit [DecidableEq Lab] [Nonempty V] [Nonempty Lab] in
theorem cutMass_eq (U : UGInstance V Lab) (S : Finset V) :
    cutMass U S = ∑ e : V × V, (U.edges.p e : ℝ) * ind (e.1 ∈ S ∧ e.2 ∉ S) := by
  classical
  unfold cutMass
  rw [prob_eq_sum]

/-- **Lemma 2.7, averaged.**  The expected cut mass between `X` and `V∖X` is at most `6ε/R`,
up to the discretization error. -/
theorem expect_cut_le (U : UGInstance V Lab) :
    A.expect (fun ω => cutMass U (A.Xset ω)) ≤ 6 * U.sdpDefect A.L / A.R + 2 * A.err := by
  classical
  have hR := A.Rpos
  have hrw : A.expect (fun ω => cutMass U (A.Xset ω)) =
      ∑ e : V × V, (U.edges.p e : ℝ) *
        A.expect (fun ω => ind (e.1 ∈ A.Xset ω ∧ e.2 ∉ A.Xset ω)) := by
    have hfun : (fun ω : A.Choice => cutMass U (A.Xset ω)) =
        (fun ω : A.Choice => ∑ e : V × V,
          (U.edges.p e : ℝ) * ind (e.1 ∈ A.Xset ω ∧ e.2 ∉ A.Xset ω)) := by
      funext ω
      exact cutMass_eq U (A.Xset ω)
    rw [hfun, A.expect_sum]
    exact Finset.sum_congr rfl fun e _ => A.expect_smul _ _
  rw [hrw]
  have hedge : ∀ e : V × V,
      (U.edges.p e : ℝ) * A.expect (fun ω => ind (e.1 ∈ A.Xset ω ∧ e.2 ∉ A.Xset ω)) ≤
        (U.edges.p e : ℝ) * (6 * U.edgeDefect A.L e / A.R + 2 * A.err) := by
    intro e
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine A.expect_le_of_condExpect_le fun u => ?_
    have hx := A.expcut u e.1 e.2 (U.perm e.1 e.2)
    rw [A.sum_dist_perm e.1 e.2 (U.perm e.1 e.2)] at hx
    have hdef : U.edgeDefect A.L e = 1 - A.L.corr e.1 e.2 (U.perm e.1 e.2) := rfl
    rw [hdef]
    calc A.condExpect u (fun ω => ind (e.1 ∈ A.Xset ω ∧ e.2 ∉ A.Xset ω))
        ≤ 3 * (2 * (1 - A.L.corr e.1 e.2 (U.perm e.1 e.2))) / A.R + 2 * A.err := hx
      _ = 6 * (1 - A.L.corr e.1 e.2 (U.perm e.1 e.2)) / A.R + 2 * A.err := by ring
  refine le_trans (Finset.sum_le_sum fun e _ => hedge e) ?_
  have hexpand : (∑ e : V × V, (U.edges.p e : ℝ) * (6 * U.edgeDefect A.L e / A.R + 2 * A.err)) =
      6 * (∑ e : V × V, (U.edges.p e : ℝ) * U.edgeDefect A.L e) / A.R +
        2 * A.err * ∑ e : V × V, (U.edges.p e : ℝ) := by
    have h1 : ∀ e : V × V, (U.edges.p e : ℝ) * (6 * U.edgeDefect A.L e / A.R + 2 * A.err) =
        6 * ((U.edges.p e : ℝ) * U.edgeDefect A.L e) / A.R +
          2 * A.err * (U.edges.p e : ℝ) := by
      intro e; ring
    rw [Finset.sum_congr rfl (fun e _ => h1 e), Finset.sum_add_distrib, ← Finset.sum_div,
      ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hexpand]
  have hmass : (∑ e : V × V, (U.edges.p e : ℝ)) = 1 := by
    have := U.edges.mass_one
    exact_mod_cast congrArg (fun x : NNReal => (x : ℝ)) this
  rw [hmass, mul_one]
  have hdef : (∑ e : V × V, (U.edges.p e : ℝ) * U.edgeDefect A.L e) = U.sdpDefect A.L := rfl
  rw [hdef]

/-- The fraction of constraints that are violated **between two labelled endpoints**. -/
def badEdges (U : UGInstance V Lab) (ω : A.Choice) : ℝ :=
  ∑ e : V × V, (U.edges.p e : ℝ) *
    ind (e.1 ∈ A.Xset ω ∧ e.2 ∈ A.Xset ω ∧ U.perm e.1 e.2 (A.lab ω e.1) ≠ A.lab ω e.2)

omit [Nonempty V] in
theorem badEdges_nonneg (U : UGInstance V Lab) (ω : A.Choice) : 0 ≤ A.badEdges U ω :=
  Finset.sum_nonneg fun e _ => mul_nonneg (by positivity) (ind_nonneg _)

/-- **Lemma 2.9, averaged.**  The expected fraction of constraints violated between two
labelled endpoints is at most `4ε`. -/
theorem expect_badEdges_le (U : UGInstance V Lab) :
    A.expect (A.badEdges U) ≤ 4 * U.sdpDefect A.L := by
  classical
  have hrw : A.expect (A.badEdges U) =
      ∑ e : V × V, (U.edges.p e : ℝ) *
        A.expect (fun ω => ind (e.1 ∈ A.Xset ω ∧ e.2 ∈ A.Xset ω ∧
          U.perm e.1 e.2 (A.lab ω e.1) ≠ A.lab ω e.2)) := by
    unfold badEdges
    rw [A.expect_sum]
    exact Finset.sum_congr rfl fun e _ => A.expect_smul _ _
  rw [hrw]
  have hedge : ∀ e : V × V,
      (U.edges.p e : ℝ) * A.expect (fun ω => ind (e.1 ∈ A.Xset ω ∧ e.2 ∈ A.Xset ω ∧
          U.perm e.1 e.2 (A.lab ω e.1) ≠ A.lab ω e.2)) ≤
        (U.edges.p e : ℝ) * (4 * U.edgeDefect A.L e) := by
    intro e
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine A.expect_le_of_condExpect_le fun u => ?_
    have hx := A.epsuv u e.1 e.2 (U.perm e.1 e.2)
    rw [A.sum_dist_perm e.1 e.2 (U.perm e.1 e.2)] at hx
    have hdef : U.edgeDefect A.L e = 1 - A.L.corr e.1 e.2 (U.perm e.1 e.2) := rfl
    rw [hdef]
    calc A.condExpect u (fun ω => ind (e.1 ∈ A.Xset ω ∧ e.2 ∈ A.Xset ω ∧
            U.perm e.1 e.2 (A.lab ω e.1) ≠ A.lab ω e.2))
        ≤ 2 * (2 * (1 - A.L.corr e.1 e.2 (U.perm e.1 e.2))) := hx
      _ = 4 * (1 - A.L.corr e.1 e.2 (U.perm e.1 e.2)) := by ring
  refine le_trans (Finset.sum_le_sum fun e _ => hedge e) ?_
  have hexpand : (∑ e : V × V, (U.edges.p e : ℝ) * (4 * U.edgeDefect A.L e)) =
      4 * ∑ e : V × V, (U.edges.p e : ℝ) * U.edgeDefect A.L e := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [hexpand]
  have hdef : (∑ e : V × V, (U.edges.p e : ℝ) * U.edgeDefect A.L e) = U.sdpDefect A.L := rfl
  rw [hdef]

/-- **The value of the labeling the rounding outputs.**  Every violated constraint either has an
endpoint outside `X` — and regularity turns that into `|V∖X|/|V|` — or is one of the constraints
counted by `badEdges`. -/
theorem value_lab_ge (U : UGInstance V Lab) (hreg : HasUniformVertexMarginals U)
    (ω : A.Choice) :
    1 - 2 * (((A.Xset ω)ᶜ).card : ℝ) / (Fintype.card V : ℝ) - A.badEdges U ω ≤
      U.value (A.lab ω) := by
  classical
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hval : U.value (A.lab ω) =
      ∑ e : V × V, (U.edges.p e : ℝ) *
        ind (U.perm e.1 e.2 (A.lab ω e.1) = A.lab ω e.2) := by
    unfold UGInstance.value
    rw [prob_eq_sum]
  have hmass : (∑ e : V × V, (U.edges.p e : ℝ)) = 1 := by
    have := U.edges.mass_one
    exact_mod_cast congrArg (fun x : NNReal => (x : ℝ)) this
  -- pointwise: a violated constraint is explained
  have hpt : ∀ e : V × V,
      (1 : ℝ) - ind (e.1 ∉ A.Xset ω) - ind (e.2 ∉ A.Xset ω) -
          ind (e.1 ∈ A.Xset ω ∧ e.2 ∈ A.Xset ω ∧
            U.perm e.1 e.2 (A.lab ω e.1) ≠ A.lab ω e.2) ≤
        ind (U.perm e.1 e.2 (A.lab ω e.1) = A.lab ω e.2) := by
    intro e
    by_cases hsat : U.perm e.1 e.2 (A.lab ω e.1) = A.lab ω e.2
    · rw [ind_eq_one_of hsat]
      have h1 := ind_nonneg (e.1 ∉ A.Xset ω)
      have h2 := ind_nonneg (e.2 ∉ A.Xset ω)
      have h3 := ind_nonneg (e.1 ∈ A.Xset ω ∧ e.2 ∈ A.Xset ω ∧
        U.perm e.1 e.2 (A.lab ω e.1) ≠ A.lab ω e.2)
      have h4 := ind_le_one (e.1 ∉ A.Xset ω)
      have h5 := ind_le_one (e.2 ∉ A.Xset ω)
      have h6 := ind_le_one (e.1 ∈ A.Xset ω ∧ e.2 ∈ A.Xset ω ∧
        U.perm e.1 e.2 (A.lab ω e.1) ≠ A.lab ω e.2)
      linarith
    · rw [ind_eq_zero_of hsat]
      by_cases h1 : e.1 ∈ A.Xset ω
      · by_cases h2 : e.2 ∈ A.Xset ω
        · have e1 : ind (e.1 ∉ A.Xset ω) = 0 := ind_eq_zero_of (not_not_intro h1)
          have e2 : ind (e.2 ∉ A.Xset ω) = 0 := ind_eq_zero_of (not_not_intro h2)
          have e3 : ind (e.1 ∈ A.Xset ω ∧ e.2 ∈ A.Xset ω ∧
              U.perm e.1 e.2 (A.lab ω e.1) ≠ A.lab ω e.2) = 1 := ind_eq_one_of ⟨h1, h2, hsat⟩
          rw [e1, e2, e3]
          norm_num
        · rw [ind_eq_one_of h2]
          have h3 := ind_nonneg (e.1 ∉ A.Xset ω)
          have h4 := ind_nonneg (e.1 ∈ A.Xset ω ∧ e.2 ∈ A.Xset ω ∧
            U.perm e.1 e.2 (A.lab ω e.1) ≠ A.lab ω e.2)
          linarith
      · rw [ind_eq_one_of h1]
        have h3 := ind_nonneg (e.2 ∉ A.Xset ω)
        have h4 := ind_nonneg (e.1 ∈ A.Xset ω ∧ e.2 ∈ A.Xset ω ∧
          U.perm e.1 e.2 (A.lab ω e.1) ≠ A.lab ω e.2)
        linarith
  rw [hval]
  have hle : ∑ e : V × V, (U.edges.p e : ℝ) *
        ((1 : ℝ) - ind (e.1 ∉ A.Xset ω) - ind (e.2 ∉ A.Xset ω) -
          ind (e.1 ∈ A.Xset ω ∧ e.2 ∈ A.Xset ω ∧
            U.perm e.1 e.2 (A.lab ω e.1) ≠ A.lab ω e.2)) ≤
      ∑ e : V × V, (U.edges.p e : ℝ) *
        ind (U.perm e.1 e.2 (A.lab ω e.1) = A.lab ω e.2) :=
    Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hpt e) (by positivity)
  refine le_trans (le_of_eq ?_) hle
  -- expand the left-hand side using regularity
  have hcompl : ∀ z : V, ind (z ∉ A.Xset ω) = ind (z ∈ ((A.Xset ω)ᶜ : Finset V)) := by
    intro z
    congr 1
    simp
  have hsumcompl : (∑ z : V, ind (z ∈ ((A.Xset ω)ᶜ : Finset V))) =
      (((A.Xset ω)ᶜ).card : ℝ) := by
    have hfilter : (univ : Finset V).filter (fun z => z ∈ ((A.Xset ω)ᶜ : Finset V)) =
        ((A.Xset ω)ᶜ : Finset V) := by
      ext z; simp
    rw [sum_ind, hfilter]
  have hleft := hreg.left (fun z => ind (z ∉ A.Xset ω))
  have hright := hreg.right (fun z => ind (z ∉ A.Xset ω))
  rw [Finset.sum_congr rfl (fun z (_ : z ∈ (univ : Finset V)) => hcompl z), hsumcompl] at hleft
  rw [Finset.sum_congr rfl (fun z (_ : z ∈ (univ : Finset V)) => hcompl z), hsumcompl] at hright
  have hexpand : ∑ e : V × V, (U.edges.p e : ℝ) *
        ((1 : ℝ) - ind (e.1 ∉ A.Xset ω) - ind (e.2 ∉ A.Xset ω) -
          ind (e.1 ∈ A.Xset ω ∧ e.2 ∈ A.Xset ω ∧
            U.perm e.1 e.2 (A.lab ω e.1) ≠ A.lab ω e.2)) =
      (∑ e : V × V, (U.edges.p e : ℝ)) -
        (∑ e : V × V, (U.edges.p e : ℝ) * ind (e.1 ∉ A.Xset ω)) -
        (∑ e : V × V, (U.edges.p e : ℝ) * ind (e.2 ∉ A.Xset ω)) -
        A.badEdges U ω := by
    unfold badEdges
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [hexpand, hmass, hleft, hright]
  ring

/-! ## Lemma 2.8 and the choice of a good run

Markov's inequality, the reverse Markov inequality behind Corollary 2.6, and the selection of a
single run of the algorithm that is simultaneously successful and cheap.  All three are finite
weighted sums, so they are elementary here. -/

omit [DecidableEq V] [DecidableEq Lab] [Nonempty V] [Nonempty Lab] in
/-- **Markov's inequality.** -/
theorem markov {f : A.Choice → ℝ} (hf : ∀ ω, 0 ≤ f ω) {c : ℝ} (hc : 0 < c) :
    A.expect (fun ω => ind (c < f ω)) ≤ A.expect f / c := by
  rw [le_div_iff₀ hc, mul_comm, ← A.expect_smul]
  refine A.expect_mono fun ω => ?_
  by_cases h : c < f ω
  · rw [ind_eq_one_of h]
    linarith
  · rw [ind_eq_zero_of h]
    have := hf ω
    linarith

omit [DecidableEq V] [DecidableEq Lab] [Nonempty Lab] in
/-- **The reverse Markov inequality**, which is how Corollary 2.6 turns `E|X| ≥ |V|/4` into
"`|X| > |V|/8` with probability at least `1/8`". -/
theorem reverse_markov {f : A.Choice → ℝ} (hf : ∀ ω, f ω ≤ 1) {c : ℝ} (hc : 0 ≤ c) :
    A.expect f - c ≤ A.expect (fun ω => ind (c < f ω)) := by
  have hstep : ∀ ω, f ω - c ≤ ind (c < f ω) := by
    intro ω
    by_cases h : c < f ω
    · rw [ind_eq_one_of h]
      have := hf ω
      linarith
    · rw [ind_eq_zero_of h]
      push Not at h
      linarith
  have := A.expect_mono hstep
  rw [show (fun ω => f ω - c) = (fun ω => f ω + (-1) * c) from funext fun ω => by ring] at this
  rw [A.expect_add, A.expect_smul, A.expect_const] at this
  linarith

omit [DecidableEq V] [DecidableEq Lab] [Nonempty V] [Nonempty Lab] in
/-- Two events both of large probability meet. -/
theorem expect_and_ge {P Q : A.Choice → Prop} [DecidablePred P] [DecidablePred Q] :
    A.expect (fun ω => ind (P ω)) - A.expect (fun ω => ind (¬ Q ω)) ≤
      A.expect (fun ω => ind (P ω ∧ Q ω)) := by
  have hstep : ∀ ω, ind (P ω) - ind (¬ Q ω) ≤ ind (P ω ∧ Q ω) := by
    intro ω
    by_cases hq : Q ω
    · rw [ind_eq_zero_of (not_not_intro hq)]
      by_cases hp : P ω
      · rw [ind_eq_one_of hp, ind_eq_one_of ⟨hp, hq⟩]
        norm_num
      · rw [ind_eq_zero_of hp]
        have := ind_nonneg (P ω ∧ Q ω)
        linarith
    · rw [ind_eq_one_of hq]
      have h1 := ind_le_one (P ω)
      have h2 := ind_nonneg (P ω ∧ Q ω)
      linarith
  have := A.expect_mono hstep
  rw [show (fun ω => ind (P ω) - ind (¬ Q ω)) =
    (fun ω => ind (P ω) + (-1) * ind (¬ Q ω)) from funext fun ω => by ring] at this
  rw [A.expect_add, A.expect_smul] at this
  linarith

omit [DecidableEq V] [DecidableEq Lab] [Nonempty V] [Nonempty Lab] in
/-- **Selection.**  If an event has probability at least `q > 0` and a nonnegative random variable
has expectation at most `b`, then some run in the event has value at most `b/q`.  This is the
paper's conditioning step, "the expected number of violated constraints between vertices in `X`
divided by `Prob[success]`". -/
theorem exists_of_expect_le {P : A.Choice → Prop} [DecidablePred P] {Z : A.Choice → ℝ}
    {b q : ℝ} (hq : 0 < q) (hb : 0 ≤ b) (hZ : ∀ ω, 0 ≤ Z ω)
    (hP : q ≤ A.expect (fun ω => ind (P ω))) (hZb : A.expect Z ≤ b) :
    ∃ ω, P ω ∧ Z ω ≤ b / q := by
  classical
  by_contra hcon
  push Not at hcon
  set T : Finset A.Choice := univ.filter (fun ω => P ω ∧ A.wt ω ≠ 0) with hT
  -- the event has positive mass, so `T` is nonempty
  have hmass : A.expect (fun ω => ind (P ω)) = ∑ ω ∈ T, A.wt ω := by
    unfold expect
    rw [hT, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hp : P ω
    · by_cases hw : A.wt ω = 0
      · simp [ind, hp, hw]
      · simp [ind, hp, hw]
    · simp [ind, hp]
  have hTne : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty, Finset.sum_empty] at hmass
    linarith
  -- but then the expectation of `Z` is too large
  have hlt : ∑ ω ∈ T, A.wt ω * (b / q) < ∑ ω ∈ T, A.wt ω * Z ω := by
    refine Finset.sum_lt_sum_of_nonempty hTne fun ω hω => ?_
    rw [hT, Finset.mem_filter] at hω
    have hwpos : 0 < A.wt ω := lt_of_le_of_ne (A.wt_nonneg ω) (Ne.symm hω.2.2)
    exact mul_lt_mul_of_pos_left (hcon ω hω.2.1) hwpos
  have hsplit : ∑ ω ∈ T, A.wt ω * Z ω ≤ A.expect Z := by
    unfold expect
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) ?_
    intro ω _ _
    exact mul_nonneg (A.wt_nonneg ω) (hZ ω)
  have hlow : b ≤ ∑ ω ∈ T, A.wt ω * (b / q) := by
    rw [← Finset.sum_mul]
    rw [← hmass] at *
    have hbq : 0 ≤ b / q := by positivity
    have : b / q * q ≤ b / q * A.expect (fun ω => ind (P ω)) :=
      mul_le_mul_of_nonneg_left hP hbq
    calc b = b / q * q := by field_simp
      _ ≤ b / q * A.expect (fun ω => ind (P ω)) := this
      _ = A.expect (fun ω => ind (P ω)) * (b / q) := by ring
  linarith

/-! ## The rounding bound

Everything above is assembled into a single labeling, exactly as in the paper's final theorem. -/

omit [DecidableEq Lab] [Nonempty Lab] in
/-- **Edge expansion is at most `1` on a regular graph with at least two vertices.**

The paper's final step converts its bound `100ε/(h_G R) + 64ε` into `C·ε/h_G`, which needs
`h_G ≤ 1`; on a `d`-regular graph the cut across `S` is at most `min(|S|, |Sᶜ|)/|V|` of the edge
mass, so `h_G ≤ 1` holds.  Without `1 < |V|` this fails, and so does the main theorem —
see `UniqueGames.Makarychev.Counterexample.main_theorem_false_without_nontrivial`. -/
theorem _root_.UniqueGames.Makarychev.HasEdgeExpansion.le_one {U : UGInstance V Lab} {h : ℝ}
    (hreg : HasUniformVertexMarginals U) (hnt : 1 < Fintype.card V)
    (hexp : HasEdgeExpansion U h) : h ≤ 1 := by
  classical
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨v₀⟩ := ‹Nonempty V›
  set S : Finset V := {v₀} with hS
  have hcard : (S.card : ℝ) = 1 := by simp [hS]
  have hcompl : ((Sᶜ).card : ℝ) = (Fintype.card V : ℝ) - 1 := by
    have : S.card + (Sᶜ).card = Fintype.card V := Finset.card_add_card_compl S
    have h1 : S.card = 1 := by simp [hS]
    have : (Sᶜ).card = Fintype.card V - 1 := by omega
    rw [this]
    have : 1 ≤ Fintype.card V := by omega
    push_cast [Nat.cast_sub this]
    ring
  have hmin : min (S.card : ℝ) ((Sᶜ).card : ℝ) = 1 := by
    rw [hcard, hcompl]
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hnt
    exact min_eq_left (by linarith)
  -- the cut is at most the mass of the left endpoint being in `S`
  have hcut : cutMass U S ≤ 1 / (Fintype.card V : ℝ) := by
    rw [cutMass_eq]
    have hle : ∀ e : V × V, (U.edges.p e : ℝ) * ind (e.1 ∈ S ∧ e.2 ∉ S) ≤
        (U.edges.p e : ℝ) * ind (e.1 ∈ S) :=
      fun e => mul_le_mul_of_nonneg_left (ind_le_ind (fun hc => hc.1)) (by positivity)
    refine le_trans (Finset.sum_le_sum fun e _ => hle e) ?_
    have := hreg.left (fun z => ind (z ∈ S))
    rw [this]
    have hsum : (∑ z : V, ind (z ∈ S)) = 1 := by
      rw [sum_ind]
      have : (univ : Finset V).filter (fun z => z ∈ S) = S := by ext z; simp
      rw [this, hcard]
    rw [hsum]
  have hexpS := hexp S
  rw [hmin] at hexpS
  have hle : h * (1 / (Fintype.card V : ℝ)) ≤ 1 / (Fintype.card V : ℝ) := le_trans hexpS hcut
  have hinv : (0 : ℝ) < 1 / (Fintype.card V : ℝ) := by positivity
  by_contra hcon
  push Not at hcon
  nlinarith [hle, hinv, hcon]

/-- The arithmetic behind Markov's inequality in `rounding_bound`. -/
theorem markov_arith {a b R : ℝ} (hb : 0 ≤ b) :
    (6 * a / R + 2 * b) * 100 ≤ 6 * (100 * (a / R + b)) := by
  have h6 : 6 * a / R = 6 * (a / R) := by ring
  rw [h6]
  linarith

/-- **The paper's final estimate for one run of the discretized rounding.**

Given the Arora et al. input `E[ρ] ≤ R/8` (equation (6) of the paper, `E[Δ] ≤ R/4`), a regular
constraint graph of edge expansion `h ≤ 1`, and a fine enough grid, the rounding outputs a
labeling of value at least `1 − (800/R + 64)·ε/h`, up to the discretization error `800·err/h`.

The proof is the paper's: Lemmas 2.5 and 2.7 bound `E|X|` from below and `E|δ(X,V∖X)|`
from above; the expansion turns the latter into a bound on `E min(|X|,|V∖X|)`; Markov and
Corollary 2.6 show that with probability at least `1/16` the set `V∖X` is small; and Lemma 2.9,
conditioned on that event, bounds the constraints violated inside `X`. -/
theorem rounding_bound (U : UGInstance V Lab) (hreg : HasUniformVertexMarginals U)
    {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hexp : HasEdgeExpansion U h)
    (hrho : globalRho A.L ≤ A.R / 8) (herr : A.err ≤ 1 / 400) :
    ∃ Λ : V → Lab,
      1 - (800 / A.R + 64) * U.sdpDefect A.L / h - 800 * A.err / h ≤ U.value Λ := by
  classical
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hR := A.Rpos
  set ε := U.sdpDefect A.L with hε
  have hεnn : 0 ≤ ε := U.sdpDefect_nonneg A.L
  set er := A.err with her
  have hernn : 0 ≤ er := A.err_nonneg
  have herpos : 0 < er := by
    rw [her]
    unfold Rounder.err
    have hk : (0 : ℝ) < (Fintype.card Lab : ℝ) := by exact_mod_cast Fintype.card_pos
    have := A.Mcast
    positivity
  set K := 100 * (ε / A.R + er) / h with hK
  have hKpos : 0 < K := by
    rw [hK]
    have : 0 < ε / A.R + er := by positivity
    positivity
  by_cases hcase : 1 / 8 ≤ K
  · -- the bound is vacuous: `ε` is already large compared with `h`
    refine ⟨fun _ => Classical.arbitrary Lab, ?_⟩
    have hval : 0 ≤ U.value (fun _ => Classical.arbitrary Lab) := U.value_nonneg _
    have hbig : h ≤ 800 * (ε / A.R + er) := by
      rw [hK, le_div_iff₀ hh] at hcase
      linarith
    have h1 : 1 ≤ 800 * ε / (A.R * h) + 800 * er / h := by
      have heq : 800 * ε / (A.R * h) + 800 * er / h = (800 * (ε / A.R + er)) / h := by
        field_simp
      rw [heq, le_div_iff₀ hh, one_mul]
      exact hbig
    have h2 : 800 * ε / (A.R * h) ≤ (800 / A.R + 64) * ε / h := by
      have heq : (800 / A.R + 64) * ε / h = 800 * ε / (A.R * h) + 64 * ε / h := by
        field_simp
      rw [heq]
      have h64 : 0 ≤ 64 * ε / h := by positivity
      linarith
    linarith
  · push Not at hcase
    -- the fraction of labelled vertices
    set X : A.Choice → ℝ := fun ω => ((A.Xset ω).card : ℝ) / (Fintype.card V : ℝ) with hX
    set Y : A.Choice → ℝ :=
      fun ω => min ((A.Xset ω).card : ℝ) (((A.Xset ω)ᶜ).card : ℝ) / (Fintype.card V : ℝ) with hY
    have hXle : ∀ ω, X ω ≤ 1 := by
      intro ω
      rw [hX, div_le_one hn]
      exact_mod_cast Finset.card_le_univ _
    have hYnn : ∀ ω, 0 ≤ Y ω := by
      intro ω
      rw [hY]
      have : (0 : ℝ) ≤ min ((A.Xset ω).card : ℝ) (((A.Xset ω)ᶜ).card : ℝ) :=
        le_min (by positivity) (by positivity)
      positivity
    -- Lemma 2.5 and Corollary 2.6: `E|X|/|V| ≥ 1/4`, so `|X| > |V|/8` with probability about `1/8`
    have hXexp : 1 / 4 - er ≤ A.expect X := by
      have := A.expect_X_ge
      have hr2 : 2 * globalRho A.L / A.R ≤ 1 / 4 := by
        rw [div_le_iff₀ hR]
        nlinarith [hrho, hR]
      rw [← hX] at this
      linarith
    have hbig : 1 / 8 - er ≤ A.expect (fun ω => ind (1 / 8 < X ω)) := by
      have := A.reverse_markov (f := X) hXle (c := 1 / 8) (by norm_num)
      linarith
    -- Lemma 2.7 and the expansion
    have hYexp : A.expect Y ≤ (6 * ε / A.R + 2 * er) / h := by
      have hpt : ∀ ω, h * Y ω ≤ cutMass U (A.Xset ω) := fun ω => hexp (A.Xset ω)
      have h1 : A.expect (fun ω => h * Y ω) ≤ A.expect (fun ω => cutMass U (A.Xset ω)) :=
        A.expect_mono hpt
      rw [A.expect_smul] at h1
      have h2 := A.expect_cut_le U
      rw [← hε, ← her] at h2
      rw [le_div_iff₀ hh, mul_comm]
      linarith
    have hmark : A.expect (fun ω => ind (K < Y ω)) ≤ 6 / 100 := by
      have h1 := A.markov (f := Y) hYnn hKpos
      have h2 : A.expect Y / K ≤ 6 / 100 := by
        rw [div_le_div_iff₀ hKpos (by norm_num), hK]
        have h3 : A.expect Y ≤ (6 * ε / A.R + 2 * er) / h := hYexp
        have h4 : (6 * ε / A.R + 2 * er) / h * 100 ≤ 6 * (100 * (ε / A.R + er) / h) := by
          have hXX : (6 * ε / A.R + 2 * er) / h * 100 = ((6 * ε / A.R + 2 * er) * 100) / h := by
            ring
          have hYY : 6 * (100 * (ε / A.R + er) / h) = (6 * (100 * (ε / A.R + er))) / h := by ring
          rw [hXX, hYY]
          exact div_le_div_of_nonneg_right (markov_arith hernn) hh.le
        linarith [h3, h4]
      linarith
    -- the success event
    have hconv : ∀ ω, ind (¬ (Y ω ≤ K)) = ind (K < Y ω) := by
      intro ω
      by_cases hc : K < Y ω
      · rw [ind_eq_one_of (not_le.mpr hc), ind_eq_one_of hc]
      · rw [ind_eq_zero_of (not_not_intro (not_lt.mp hc)), ind_eq_zero_of hc]
    have hsucc : 1 / 16 ≤ A.expect (fun ω => ind (1 / 8 < X ω ∧ Y ω ≤ K)) := by
      have hand := A.expect_and_ge (P := fun ω => 1 / 8 < X ω) (Q := fun ω => Y ω ≤ K)
      rw [show (fun ω => ind (¬ (Y ω ≤ K))) = (fun ω => ind (K < Y ω)) from funext hconv] at hand
      linarith
    -- select a good run
    obtain ⟨ω, hω, hbad⟩ := A.exists_of_expect_le (P := fun ω => 1 / 8 < X ω ∧ Y ω ≤ K)
      (Z := A.badEdges U) (b := 4 * ε) (q := 1 / 16) (by norm_num) (by positivity)
      (A.badEdges_nonneg U) hsucc (by rw [hε]; exact A.expect_badEdges_le U)
    refine ⟨A.lab ω, ?_⟩
    -- on that run, `V∖X` is small
    have hcompl : (((A.Xset ω)ᶜ).card : ℝ) / (Fintype.card V : ℝ) ≤ K := by
      have hYω : Y ω = min ((A.Xset ω).card : ℝ) (((A.Xset ω)ᶜ).card : ℝ) /
          (Fintype.card V : ℝ) := rfl
      have hXω : X ω = ((A.Xset ω).card : ℝ) / (Fintype.card V : ℝ) := rfl
      rcases min_cases ((A.Xset ω).card : ℝ) (((A.Xset ω)ᶜ).card : ℝ) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · exfalso
        have h1 : X ω ≤ K := by
          have h2 := hω.2
          rw [hYω, hmin] at h2
          rw [hXω]
          exact h2
        have := hω.1
        linarith
      · have h2 := hω.2
        rw [hYω, hmin] at h2
        exact h2
    have hvalue := A.value_lab_ge U hreg ω
    have hb64 : A.badEdges U ω ≤ 64 * ε := by
      have : (4 : ℝ) * ε / (1 / 16) = 64 * ε := by ring
      linarith [hbad, this ▸ hbad]
    -- and the final arithmetic
    have hfinal : 1 - (800 / A.R + 64) * ε / h - 800 * er / h ≤
        1 - 2 * ((((A.Xset ω)ᶜ).card : ℝ) / (Fintype.card V : ℝ)) - A.badEdges U ω := by
      have h2K : 2 * ((((A.Xset ω)ᶜ).card : ℝ) / (Fintype.card V : ℝ)) ≤ 2 * K := by linarith
      have hKval : 2 * K = 200 * ε / (A.R * h) + 200 * er / h := by
        rw [hK]
        field_simp
        ring
      have hsplit : (800 / A.R + 64) * ε / h = 800 * ε / (A.R * h) + 64 * ε / h := by
        field_simp
      have h64 : 64 * ε ≤ 64 * ε / h := by
        rw [le_div_iff₀ hh]
        nlinarith [hεnn, hh1, hh]
      have h200 : 200 * ε / (A.R * h) ≤ 800 * ε / (A.R * h) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith [hεnn]
      have h200' : 200 * er / h ≤ 800 * er / h := by
        apply div_le_div_of_nonneg_right _ hh.le
        nlinarith [hernn]
      linarith
    have hvv : 1 - 2 * ((((A.Xset ω)ᶜ).card : ℝ) / (Fintype.card V : ℝ)) - A.badEdges U ω ≤
        U.value (A.lab ω) := by
      have := hvalue
      have heq : 2 * (((A.Xset ω)ᶜ).card : ℝ) / (Fintype.card V : ℝ) =
          2 * ((((A.Xset ω)ᶜ).card : ℝ) / (Fintype.card V : ℝ)) := by ring
      rw [heq] at this
      exact this
    linarith

end Global

end Rounder

end

end UniqueGames.Makarychev
