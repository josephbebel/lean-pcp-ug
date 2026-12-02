import Hardness.HastadKhot.Basic.Gap

/-!
# The iterated tests of Håstad–Khot §3.2

Reference: Johan Håstad, Subhash Khot, *Query Efficient PCPs with Perfect Completeness*,
Theory of Computing 1 (2005), §3.2 "Iterated tests".

The paper iterates the basic test of §3 as follows.  The verifier picks one set `U` and then
`k` sets `W_1, …, W_k`, each drawn (independently) from the conditional distribution of `W` given
`U` in `2PP(u)`.  It picks `2k` functions `f_i, f'_j` on `U` and, for each `l`, a pair `g_l, g'_l`
on `W_l`, and it runs the basic test on a prescribed set of triples `(i, j, l)`.

Two choices of triple set are analysed in the paper:

* the **almost disjoint sets PCP**, `Z₀ = {(i,j,l) : i + j + l ≡ 0 (mod k)}`
  (`Hardness.HastadKhot.AlmostDisjoint.Test`);
* the **complete bipartite graph PCP**, `{(i,i,l) : 1 ≤ i, l ≤ k}`
  (`Hardness.HastadKhot.Graph.Test`).

Both have `k²` triples, and the part of the analysis that does not depend on the triple set — the
question distribution, perfect completeness, and the expansion

`∏_{t ∈ Z} (1 + Acc t)/2 = 2^{-|Z|} ∑_{S ⊆ Z} ∏_{t ∈ S} Acc t`

of §3.2.1, which turns "soundness `2^{-k²} + η`" into "every nonempty `S` has `|T_S| ≤ η`" — is
common to them.  This file proves that part, for an arbitrary `Finset` of triples.

## Main results

* `sum_iterQ_eq_one`, `sum_iterQ_marginal`: the joint question distribution `iterQ` is a
  probability distribution whose `(U, W_l)` marginal is the question distribution of `2PP(u)`.
* `iterAcceptProb_dictator_eq_one`: the honest long-code proof is accepted with probability `1`.
* `iterAcceptProb_eq`: the expansion of the acceptance probability into the terms `T_S`.
* `iterAcceptProb_le_of_TS_le`: the resulting soundness reduction.

The per-`S` estimate on `|T_S|` is the paper's Fourier analysis, proved separately for each of the
two tests.
-/

namespace Hardness.HastadKhot

open PCP Games

open scoped BigOperators

noncomputable section

/-! ## Uniform averages over an arbitrary finite type

`Boolean.Cube.avg` averages over `ι → Bool` for a single index type `ι`.  The iterated test
averages over a `4k`-tuple of query functions, which is not of that shape, so we use the plain
uniform average over a finite type. -/

/-- The uniform average of `F` over a finite type. -/
def uavg {γ : Type*} [Fintype γ] (F : γ → ℝ) : ℝ :=
  (∑ z, F z) / (Fintype.card γ : ℝ)

section UAvg

variable {γ : Type*} [Fintype γ]

theorem uavg_const [Nonempty γ] (c : ℝ) : uavg (fun _ : γ => c) = c := by
  have hc : (Fintype.card γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold uavg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem uavg_congr {F G : γ → ℝ} (h : ∀ z, F z = G z) : uavg F = uavg G := by
  unfold uavg; rw [Finset.sum_congr rfl fun z _ => h z]

theorem uavg_le_uavg {F G : γ → ℝ} (h : ∀ z, F z ≤ G z) : uavg F ≤ uavg G := by
  unfold uavg
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun z _ => h z) (by positivity)

theorem uavg_nonneg {F : γ → ℝ} (h : ∀ z, 0 ≤ F z) : 0 ≤ uavg F := by
  unfold uavg
  have hs : (0:ℝ) ≤ ∑ z, F z := Finset.sum_nonneg fun z _ => h z
  positivity

theorem abs_uavg_le_uavg_abs (F : γ → ℝ) : |uavg F| ≤ uavg (fun z => |F z|) := by
  unfold uavg
  rw [abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ (Fintype.card γ : ℝ)),
    div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

theorem uavg_le_of_le [Nonempty γ] {F : γ → ℝ} {c : ℝ} (h : ∀ z, F z ≤ c) : uavg F ≤ c :=
  (uavg_le_uavg h).trans_eq (uavg_const c)

theorem uavg_finset_sum {κ : Type*} (s : Finset κ) (F : κ → γ → ℝ) :
    uavg (fun z => ∑ i ∈ s, F i z) = ∑ i ∈ s, uavg (F i) := by
  unfold uavg
  rw [Finset.sum_comm, Finset.sum_div]

theorem uavg_div_const (F : γ → ℝ) (c : ℝ) : uavg (fun z => F z / c) = uavg F / c := by
  unfold uavg
  rw [← Finset.sum_div]
  ring

end UAvg

/-! ### Splitting the average, and "fix so as not to decrease it"

Both analyses of §3.2 begin by splitting the uniform choice of the `4k` query functions into a part
that is kept random and a part that is *fixed*: §3.2.1 fixes `f_i (i ≠ k)`, `f'_j (j ≠ k)` and
`(g_l, g'_l) (l ≠ k)` "in such a way that the conditional expectation of `Π_S` remains at least
`T_S`", and the Samorodnitsky–Trevisan reduction of §3.2.2 splits off `X = (f_1, f'_1)`.  The
lemmas below are that step for an abstract product; transport along an `Equiv` (`uavg_equiv`)
brings a splitting of `IterQueries` into the product form `uavg_prod` applies to. -/

section UAvgSplit

variable {γ δ : Type*} [Fintype γ] [Fintype δ]

/-- A uniform average is invariant under reindexing by an equivalence. -/
theorem uavg_equiv (e : γ ≃ δ) (F : δ → ℝ) : uavg (fun z : γ => F (e z)) = uavg F := by
  unfold uavg
  rw [Equiv.sum_comp e F, Fintype.card_congr e]

/-- **Splitting a uniform average over a product**: average first over the second factor, then over
the first.  No nonemptiness is needed — with the `0/0 = 0` convention both sides vanish when either
factor is empty. -/
theorem uavg_prod (F : γ → δ → ℝ) :
    uavg (fun z : γ × δ => F z.1 z.2) = uavg (fun a : γ => uavg (fun b : δ => F a b)) := by
  unfold uavg
  rw [Fintype.sum_prod_type, Fintype.card_prod, ← Finset.sum_div, div_div, Nat.cast_mul,
    mul_comm ((Fintype.card γ : ℝ)) ((Fintype.card δ : ℝ))]

/-- **"Fix the other coordinates so as not to decrease the expectation."**  Some value of the first
coordinate makes the conditional average at least as large in absolute value as the full average.

This is the step Håstad–Khot §3.2.1 states as "let us fix the values of `f_i`, `i ≠ k`, … in such
a way that the conditional expectation of `Π_S` remains at least `T_S`".  What is fixed is an
element of `γ`; when the fixing has to depend on the question `U` of `P₂`, one takes `γ` to be a
function space over the questions, which is why `exists_derived_left_table_TS_sq_le` produces a
`U`-indexed family of tables. -/
theorem exists_fix_abs_uavg_le [Nonempty γ] (F : γ → δ → ℝ) :
    ∃ a : γ, |uavg (fun z : γ × δ => F z.1 z.2)| ≤ |uavg (fun b : δ => F a b)| := by
  classical
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image (Finset.univ : Finset γ)
    (fun a => |uavg (fun b : δ => F a b)|) Finset.univ_nonempty
  refine ⟨a, ?_⟩
  rw [uavg_prod]
  exact le_trans (abs_uavg_le_uavg_abs _) (uavg_le_of_le fun a' => ha a' (Finset.mem_univ a'))

/-- The squared form of `exists_fix_abs_uavg_le`, which is how the §3.2.1 chain uses it: the fixed
conditional average has square at least that of the full average. -/
theorem exists_fix_sq_uavg_le [Nonempty γ] (F : γ → δ → ℝ) :
    ∃ a : γ, uavg (fun z : γ × δ => F z.1 z.2) ^ 2 ≤ uavg (fun b : δ => F a b) ^ 2 := by
  obtain ⟨a, ha⟩ := exists_fix_abs_uavg_le F
  refine ⟨a, ?_⟩
  rw [← sq_abs (uavg (fun z : γ × δ => F z.1 z.2)), ← sq_abs (uavg (fun b : δ => F a b))]
  exact pow_le_pow_left₀ (abs_nonneg _) ha 2

end UAvgSplit

/-- **Jensen for a probability weight**: `(∑ w f)² ≤ ∑ w f²` when `w ≥ 0` sums to `1`.

This is the paper's `E[X²] ≥ E[X]²` in the only form §3.2 uses it — the outer average is against
`iterQ`, resp. `G.q`, which are probability weights, not uniform ones. -/
theorem sq_weighted_sum_le {ι : Type*} [Fintype ι] (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : (∑ i, w i) = 1) : (∑ i, w i * f i) ^ 2 ≤ ∑ i, w i * f i ^ 2 := by
  classical
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * f i)
  have hrw : ∀ i : ι, Real.sqrt (w i) * (Real.sqrt (w i) * f i) = w i * f i := by
    intro i
    have h : Real.sqrt (w i) * Real.sqrt (w i) = w i := Real.mul_self_sqrt (hw i)
    calc Real.sqrt (w i) * (Real.sqrt (w i) * f i)
        = Real.sqrt (w i) * Real.sqrt (w i) * f i := by ring
      _ = w i * f i := by rw [h]
  have hsq1 : ∀ i : ι, Real.sqrt (w i) ^ 2 = w i := fun i => Real.sq_sqrt (hw i)
  have hsq2 : ∀ i : ι, (Real.sqrt (w i) * f i) ^ 2 = w i * f i ^ 2 := by
    intro i
    rw [mul_pow, hsq1 i]
  rw [Finset.sum_congr rfl fun i _ => hrw i, Finset.sum_congr rfl fun i _ => hsq1 i,
    Finset.sum_congr rfl fun i _ => hsq2 i, hsum, one_mul] at hcs
  exact hcs

/-! ## The question distribution of the iterated test -/

section Dist

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

/-- The marginal of the question distribution on `X` — the paper's choice of `U`. -/
def qMargin (G : ProjectionGame X Y A B) (x : X) : ℝ := ∑ y : Y, (G.q.p (x, y) : ℝ)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
theorem qMargin_nonneg (G : ProjectionGame X Y A B) (x : X) : 0 ≤ qMargin G x :=
  Finset.sum_nonneg fun y _ => (G.q.p (x, y)).coe_nonneg

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
theorem sum_qMargin (G : ProjectionGame X Y A B) : (∑ x : X, qMargin G x) = 1 :=
  calc (∑ x : X, qMargin G x) = ∑ xy : X × Y, (G.q.p xy : ℝ) :=
        (Fintype.sum_prod_type (fun xy : X × Y => (G.q.p xy : ℝ))).symm
    _ = 1 := sum_q_eq_one G

/-- **The joint question distribution of the iterated test**: `U` is drawn from its marginal and
then the `k` sets `W_1, …, W_k` are drawn independently from the conditional distribution of `W`
given `U`.  Written without naming a conditional distribution, as `q_X(U) ∏_l q(U, W_l)/q_X(U)`;
the convention `0/0 = 0` makes this correct also at the `U` of probability `0`. -/
def iterQ (G : ProjectionGame X Y A B) {k : ℕ} (x : X) (yv : Fin k → Y) : ℝ :=
  qMargin G x * ∏ l : Fin k, ((G.q.p (x, yv l) : ℝ) / qMargin G x)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
theorem iterQ_nonneg (G : ProjectionGame X Y A B) {k : ℕ} (x : X) (yv : Fin k → Y) :
    0 ≤ iterQ G x yv := by
  unfold iterQ
  refine mul_nonneg (qMargin_nonneg G x) (Finset.prod_nonneg fun l _ => ?_)
  exact div_nonneg (G.q.p (x, yv l)).coe_nonneg (qMargin_nonneg G x)

omit [DecidableEq Y] in
/-- Summing a product of coordinatewise factors over all `k`-tuples factorises. -/
theorem sum_pi_prod' {k : ℕ} (F : Fin k → Y → ℝ) :
    (∑ yv : Fin k → Y, ∏ l : Fin k, F l (yv l)) = ∏ l : Fin k, (∑ y : Y, F l y) := by
  classical
  have h := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset Y)) F
  simp only [Fintype.piFinset_univ] at h
  rw [← h]

omit [DecidableEq Y] in
/-- Summing a product over all `k`-tuples factorises. -/
theorem sum_pi_prod {k : ℕ} (F : Y → ℝ) :
    (∑ yv : Fin k → Y, ∏ l : Fin k, F (yv l)) = (∑ y : Y, F y) ^ k := by
  rw [sum_pi_prod' (fun _ : Fin k => F), Finset.prod_const, Finset.card_univ, Fintype.card_fin]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
/-- A product weight against a test function of the `l`-th coordinate collapses to the one-variable
average, when the weight is a probability vector. -/
theorem sum_prod_single {k : ℕ} (l : Fin k) (c F : Y → ℝ) (hc : (∑ y : Y, c y) = 1) :
    (∑ yv : Fin k → Y, (∏ m : Fin k, c (yv m)) * F (yv l)) = ∑ y : Y, c y * F y := by
  classical
  have hrw : ∀ yv : Fin k → Y, (∏ m : Fin k, c (yv m)) * F (yv l)
      = ∏ m : Fin k, (c (yv m) * (if m = l then F (yv m) else 1)) := by
    intro yv
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ l (fun m => F (yv m))]
    simp
  rw [Finset.sum_congr rfl fun yv _ => hrw yv,
    sum_pi_prod' (fun m y => c y * (if m = l then F y else 1))]
  have hfac : ∀ m : Fin k, (∑ y : Y, c y * (if m = l then F y else 1))
      = if m = l then (∑ y : Y, c y * F y) else 1 := by
    intro m
    by_cases hm : m = l
    · simp [hm]
    · simp [hm, hc]
  rw [Finset.prod_congr rfl fun m _ => hfac m,
    Finset.prod_ite_eq' Finset.univ l (fun _ => ∑ y : Y, c y * F y)]
  simp

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
/-- The iterated question distribution has total mass `1`. -/
theorem sum_iterQ_eq_one (G : ProjectionGame X Y A B) (k : ℕ) :
    (∑ x : X, ∑ yv : Fin k → Y, iterQ G x yv) = 1 := by
  classical
  have hx : ∀ x : X, (∑ yv : Fin k → Y, iterQ G x yv) = qMargin G x := by
    intro x
    unfold iterQ
    rw [← Finset.mul_sum, sum_pi_prod (fun y => (G.q.p (x, y) : ℝ) / qMargin G x),
      ← Finset.sum_div]
    by_cases hq : qMargin G x = 0
    · rw [hq]; simp
    · rw [show (∑ y : Y, (G.q.p (x, y) : ℝ)) = qMargin G x from rfl, div_self hq, one_pow, mul_one]
  rw [Finset.sum_congr rfl fun x _ => hx x]
  exact sum_qMargin G

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
/-- **The paper's requirement on the iterated question distribution**, Håstad–Khot §3.2:
"each `W_l` is chosen with the distribution induced by `2PP(u)`, i.e. the distribution of the pair
`U, W_l` is the same as the distribution of `U, W` in `2PP(u)`".

Read against an arbitrary test function `F` of `(U, W_l)`: the `l`-th marginal of `iterQ` is
exactly `G.q`.  This is the correctness statement for the definition of `iterQ`. -/
theorem sum_iterQ_marginal (G : ProjectionGame X Y A B) {k : ℕ} (l : Fin k) (F : X → Y → ℝ) :
    (∑ x : X, ∑ yv : Fin k → Y, iterQ G x yv * F x (yv l))
      = ∑ xy : X × Y, (G.q.p xy : ℝ) * F xy.1 xy.2 := by
  classical
  have hx : ∀ x : X, (∑ yv : Fin k → Y, iterQ G x yv * F x (yv l))
      = ∑ y : Y, (G.q.p (x, y) : ℝ) * F x y := by
    intro x
    by_cases hq : qMargin G x = 0
    · have hzero : ∀ y : Y, (G.q.p (x, y) : ℝ) = 0 := by
        intro y
        have hle := Finset.single_le_sum (f := fun y : Y => (G.q.p (x, y) : ℝ))
          (fun y _ => (G.q.p (x, y)).coe_nonneg) (Finset.mem_univ y)
        rw [show (∑ y : Y, (G.q.p (x, y) : ℝ)) = qMargin G x from rfl, hq] at hle
        have h0 := (G.q.p (x, y)).coe_nonneg
        linarith
      have hL : ∀ yv : Fin k → Y, iterQ G x yv * F x (yv l) = 0 := by
        intro yv; unfold iterQ; rw [hq]; ring
      rw [Finset.sum_congr rfl fun yv _ => hL yv, Finset.sum_const_zero]
      refine (Finset.sum_eq_zero fun y _ => ?_).symm
      rw [hzero y, zero_mul]
    · have hcsum : (∑ y : Y, (G.q.p (x, y) : ℝ) / qMargin G x) = 1 := by
        rw [← Finset.sum_div]
        exact div_self hq
      have hstep := sum_prod_single (Y := Y) (k := k) l
        (fun y => (G.q.p (x, y) : ℝ) / qMargin G x) (fun y => F x y) hcsum
      have hL : ∀ yv : Fin k → Y, iterQ G x yv * F x (yv l)
          = qMargin G x *
            ((∏ m : Fin k, (G.q.p (x, yv m) : ℝ) / qMargin G x) * F x (yv l)) := by
        intro yv; unfold iterQ; ring
      rw [Finset.sum_congr rfl fun yv _ => hL yv, ← Finset.mul_sum, hstep, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      field_simp
  rw [Finset.sum_congr rfl fun x _ => hx x, Fintype.sum_prod_type]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
/-- Only question pairs in the support of `G.q` occur in the iterated test. -/
theorem q_ne_zero_of_iterQ_ne_zero (G : ProjectionGame X Y A B) {k : ℕ} {x : X}
    {yv : Fin k → Y} (h : iterQ G x yv ≠ 0) (l : Fin k) : G.q.p (x, yv l) ≠ 0 := by
  intro hzero
  apply h
  unfold iterQ
  have hp : ∏ m : Fin k, ((G.q.p (x, yv m) : ℝ) / qMargin G x) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ l) (by rw [hzero]; simp)
  rw [hp, mul_zero]

end Dist

/-! ## The test

A *test pattern* is a finite set `Z` of triples `(i, j, l)`; the verifier runs the basic test with
the quadruple `(f_i, f'_j, g_l, g'_l)` for every `(i,j,l) ∈ Z`, and accepts iff all of them
accept. -/

/-- The `4k` query functions of the iterated test: `(f_i)`, `(f'_j)`, `(g_l)`, `(g'_l)`. -/
abbrev IterQueries (k : ℕ) (A B : Type*) : Type _ :=
  (Fin k → BoolCube A) × (Fin k → BoolCube A) × (Fin k → BoolCube B) × (Fin k → BoolCube B)

section Test

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

/-- **The acceptance predicate of the iterated test** with triple set `Z`, at the question
`(x, yv)` and query functions `w`: the basic test with the quadruple `(f_i, f'_j, g_l, g'_l)`
accepts for every `(i, j, l) ∈ Z`. -/
def IterAccepts (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) {k : ℕ}
    (Z : Finset (Fin k × Fin k × Fin k)) (x : X) (yv : Fin k → Y)
    (w : IterQueries k A B) : Prop :=
  ∀ t ∈ Z, BasicTestAccepts (G.proj x (yv t.2.2)) (P.left x) (P.right (yv t.2.2))
    (w.1 t.1) (w.2.1 t.2.1) (w.2.2.1 t.2.2) (w.2.2.2 t.2.2)

instance instDecidableIterAccepts (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    {k : ℕ} (Z : Finset (Fin k × Fin k × Fin k)) (x : X) (yv : Fin k → Y)
    (w : IterQueries k A B) : Decidable (IterAccepts G P Z x yv w) := by
  unfold IterAccepts; infer_instance

/-- **The acceptance probability of the iterated test** with triple set `Z`: the average of the
acceptance indicator over the questions (weighted by `iterQ`) and over the `4k` query functions
(uniformly). -/
def iterAcceptProb (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) {k : ℕ}
    (Z : Finset (Fin k × Fin k × Fin k)) : ℝ :=
  ∑ x : X, ∑ yv : Fin k → Y, iterQ G x yv *
    uavg (fun w : IterQueries k A B => if IterAccepts G P Z x yv w then (1 : ℝ) else 0)

/-- The `±1` value `Acc(i,j,l)` of Håstad–Khot §3.2.1: `1` if the basic test with the quadruple
`(f_i, f'_j, g_l, g'_l)` accepts and `−1` otherwise. -/
def accSign (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) {k : ℕ}
    (x : X) (yv : Fin k → Y) (w : IterQueries k A B) (t : Fin k × Fin k × Fin k) : ℝ :=
  testProduct (G.proj x (yv t.2.2)) (P.left x) (P.right (yv t.2.2))
    (w.1 t.1) (w.2.1 t.2.1) (w.2.2.1 t.2.2) (w.2.2.2 t.2.2)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
theorem accSign_eq_one_or (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) {k : ℕ}
    (x : X) (yv : Fin k → Y) (w : IterQueries k A B) (t : Fin k × Fin k × Fin k) :
    accSign G P x yv w t = 1 ∨ accSign G P x yv w t = -1 :=
  testProduct_eq_one_or_neg_one _ _ _ _ _ _ _

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
theorem abs_accSign (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) {k : ℕ}
    (x : X) (yv : Fin k → Y) (w : IterQueries k A B) (t : Fin k × Fin k × Fin k) :
    |accSign G P x yv w t| = 1 := by
  rcases accSign_eq_one_or G P x yv w t with h | h <;> rw [h] <;> norm_num

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
theorem accepts_iff_accSign (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) {k : ℕ}
    (Z : Finset (Fin k × Fin k × Fin k)) (x : X) (yv : Fin k → Y) (w : IterQueries k A B) :
    IterAccepts G P Z x yv w ↔ ∀ t ∈ Z, accSign G P x yv w t = 1 := by
  unfold IterAccepts accSign
  exact forall_congr' fun t => forall_congr' fun _ =>
    basicTestAccepts_iff_testProduct _ _ _ _ _ _ _

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
/-- **The acceptance indicator as a product** `∏_{t ∈ Z} (1 + Acc t)/2`, the left-hand side of the
expansion of §3.2.1. -/
theorem indicator_eq_prod (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) {k : ℕ}
    (Z : Finset (Fin k × Fin k × Fin k)) (x : X) (yv : Fin k → Y) (w : IterQueries k A B) :
    (if IterAccepts G P Z x yv w then (1 : ℝ) else 0)
      = ∏ t ∈ Z, (1 + accSign G P x yv w t) / 2 := by
  by_cases hacc : IterAccepts G P Z x yv w
  · rw [ite_eq_left hacc]
    refine (Finset.prod_eq_one fun t ht => ?_).symm
    rw [(accepts_iff_accSign G P Z x yv w).mp hacc t ht]; norm_num
  · rw [ite_eq_right hacc]
    rw [accepts_iff_accSign] at hacc
    push Not at hacc
    obtain ⟨t, ht, hne⟩ := hacc
    refine (Finset.prod_eq_zero ht ?_).symm
    rcases accSign_eq_one_or G P x yv w t with h | h
    · exact absurd h hne
    · rw [h]; norm_num

end Test

/-- **The expansion of Håstad–Khot §3.2.1**,
`∏_{t ∈ Z} (1 + a t)/2 = 2^{-|Z|} ∑_{S ⊆ Z} ∏_{t ∈ S} a t`: expanding a product of `|Z|`
acceptance indicators over the subsets of `Z`. -/
theorem prod_half_add_eq {τ : Type*} [DecidableEq τ] (Z : Finset τ) (a : τ → ℝ) :
    (∏ t ∈ Z, (1 + a t) / 2) = (∑ S ∈ Z.powerset, ∏ t ∈ S, a t) / 2 ^ Z.card := by
  have h : (∏ t ∈ Z, (1 + a t)) = ∑ S ∈ Z.powerset, ∏ t ∈ S, a t := by
    have hpa := Finset.prod_add (fun t => a t) (fun _ => (1 : ℝ)) Z
    simp only [Finset.prod_const_one, mul_one] at hpa
    rw [← hpa]
    exact Finset.prod_congr rfl fun t _ => by ring
  rw [Finset.prod_div_distrib, h, Finset.prod_const]

/-! ## The terms `T_S` -/

section TS

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

/-- **The paper's `T_S`**: the expectation of `Π_S = ∏_{(i,j,l) ∈ S} Acc(i,j,l)`, over the
questions and all `4k` query functions. -/
def TS (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) {k : ℕ}
    (S : Finset (Fin k × Fin k × Fin k)) : ℝ :=
  ∑ x : X, ∑ yv : Fin k → Y, iterQ G x yv *
    uavg (fun w : IterQueries k A B => ∏ t ∈ S, accSign G P x yv w t)

omit [DecidableEq X] [DecidableEq Y] in
/-- The `S = ∅` term of the expansion is `1`. -/
theorem TS_empty (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) (k : ℕ) :
    TS G P (∅ : Finset (Fin k × Fin k × Fin k)) = 1 := by
  unfold TS
  simp only [Finset.prod_empty]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun yv _ => by
    rw [uavg_const, mul_one]]
  exact sum_iterQ_eq_one G k

omit [DecidableEq X] [DecidableEq Y] in
/-- Every `T_S` is at most `1` in absolute value: `Π_S` is a `±1` quantity. -/
theorem abs_TS_le_one (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) {k : ℕ}
    (S : Finset (Fin k × Fin k × Fin k)) : |TS G P S| ≤ 1 := by
  classical
  have hpt : ∀ (x : X) (yv : Fin k → Y),
      |uavg (fun w : IterQueries k A B => ∏ t ∈ S, accSign G P x yv w t)| ≤ 1 := by
    intro x yv
    refine (abs_uavg_le_uavg_abs _).trans (uavg_le_of_le fun w => ?_)
    rw [Finset.abs_prod]
    exact le_of_eq (Finset.prod_eq_one fun t _ => abs_accSign G P x yv w t)
  calc |TS G P S| ≤ ∑ x : X, |∑ yv : Fin k → Y, iterQ G x yv *
          uavg (fun w : IterQueries k A B => ∏ t ∈ S, accSign G P x yv w t)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : X, ∑ yv : Fin k → Y, iterQ G x yv := by
        refine Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun yv _ => ?_
        rw [abs_mul, abs_of_nonneg (iterQ_nonneg G x yv)]
        exact mul_le_of_le_one_right (iterQ_nonneg G x yv) (hpt x yv)
    _ = 1 := sum_iterQ_eq_one G k

omit [DecidableEq X] [DecidableEq Y] in
/-- **The expansion of the acceptance probability**: `iterAcceptProb G P Z` is
`2^{-|Z|} ∑_{S ⊆ Z} T_S`. -/
theorem iterAcceptProb_eq (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) {k : ℕ}
    (Z : Finset (Fin k × Fin k × Fin k)) :
    iterAcceptProb G P Z = (∑ S ∈ Z.powerset, TS G P S) / 2 ^ Z.card := by
  classical
  have hstep : ∀ (x : X) (yv : Fin k → Y),
      iterQ G x yv *
          uavg (fun w : IterQueries k A B => if IterAccepts G P Z x yv w then (1 : ℝ) else 0)
        = (∑ S ∈ Z.powerset, iterQ G x yv *
            uavg (fun w : IterQueries k A B => ∏ t ∈ S, accSign G P x yv w t)) / 2 ^ Z.card := by
    intro x yv
    rw [uavg_congr (fun w : IterQueries k A B => by
        rw [indicator_eq_prod G P Z x yv w, prod_half_add_eq Z (accSign G P x yv w)]),
      uavg_div_const, uavg_finset_sum, ← Finset.mul_sum]
    ring
  unfold iterAcceptProb
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun yv _ => hstep x yv]
  simp only [← Finset.sum_div]
  congr 1
  unfold TS
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm]
  exact Finset.sum_comm

omit [DecidableEq X] [DecidableEq Y] in
/-- **The soundness reduction for an iterated test.**  If every nonempty `S ⊆ Z` has
`|T_S| ≤ η`, the test accepts with probability at most `2^{-|Z|} + η`. -/
theorem iterAcceptProb_le_of_TS_le (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    {k : ℕ} (Z : Finset (Fin k × Fin k × Fin k)) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ S ∈ Z.powerset, S.Nonempty → |TS G P S| ≤ η) :
    iterAcceptProb G P Z ≤ (1 / 2 : ℝ) ^ Z.card + η := by
  classical
  have hpow : (0:ℝ) < 2 ^ Z.card := by positivity
  have hsum : (∑ S ∈ Z.powerset, TS G P S) ≤ 1 + ((2:ℝ) ^ Z.card - 1) * η := by
    have hsplit : (∑ S ∈ Z.powerset, TS G P S)
        = TS G P (∅ : Finset (Fin k × Fin k × Fin k))
          + ∑ S ∈ Z.powerset.erase ∅, TS G P S := by
      rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset Z)]
    have hcard : (Z.powerset.erase ∅).card = 2 ^ Z.card - 1 := by
      rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset Z), Finset.card_powerset]
    have hcardR : (((Z.powerset.erase ∅).card : ℕ) : ℝ) = (2:ℝ) ^ Z.card - 1 := by
      have h1 : 1 ≤ 2 ^ Z.card := Nat.one_le_two_pow
      rw [hcard]
      push_cast [h1]
      ring
    have hstep1 : (∑ S ∈ Z.powerset.erase ∅, TS G P S) ≤ ∑ S ∈ Z.powerset.erase ∅, η := by
      refine Finset.sum_le_sum fun S hS => ?_
      have hSne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
      have hmem : S ∈ Z.powerset := (Finset.mem_erase.mp hS).2
      exact (le_abs_self _).trans (h S hmem (Finset.nonempty_iff_ne_empty.mpr hSne))
    have hstep2 : (∑ _S ∈ Z.powerset.erase ∅, η) = ((2:ℝ) ^ Z.card - 1) * η := by
      rw [Finset.sum_const, nsmul_eq_mul, hcardR]
    rw [hsplit, TS_empty]
    linarith
  rw [iterAcceptProb_eq]
  rw [div_le_iff₀ hpow]
  have hone : (1 / 2 : ℝ) ^ Z.card = 1 / 2 ^ Z.card := by
    rw [div_pow, one_pow]
  rw [hone]
  have : (1 / 2 ^ Z.card + η) * 2 ^ Z.card = 1 + η * 2 ^ Z.card := by
    field_simp
  rw [this]
  refine hsum.trans ?_
  nlinarith [hη, hpow]

end TS

/-! ## Perfect completeness -/

section Complete

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

omit [DecidableEq X] [DecidableEq Y] in
/-- **Perfect completeness of every iterated test.**  If the two table families are the honest long
codes of a strategy that wins at every question pair in the support, then *every* basic test in the
family accepts, for every choice of the `4k` query functions; so the iterated test accepts with
probability exactly `1`.

This is the paper's "The completeness follows from that of the basic test". -/
theorem iterAcceptProb_dictator_eq_one (G : ProjectionGame X Y A B) (σ : Strategy X Y A B)
    {k : ℕ} (Z : Finset (Fin k × Fin k × Fin k))
    (hwin : ∀ x y, G.q.p (x, y) ≠ 0 → σ.1 x = G.proj x y (σ.2 y)) :
    iterAcceptProb G (PCP.Hastad.InnerProof.dictator G σ) Z = 1 := by
  classical
  unfold iterAcceptProb
  have hterm : ∀ (x : X) (yv : Fin k → Y),
      iterQ G x yv * uavg (fun w : IterQueries k A B =>
          if IterAccepts G (PCP.Hastad.InnerProof.dictator G σ) Z x yv w then (1 : ℝ) else 0)
        = iterQ G x yv := by
    intro x yv
    by_cases hq : iterQ G x yv = 0
    · rw [hq, zero_mul]
    · have hacc : ∀ w : IterQueries k A B,
          IterAccepts G (PCP.Hastad.InnerProof.dictator G σ) Z x yv w := by
        intro w t _
        have hwl : σ.1 x = G.proj x (yv t.2.2) (σ.2 (yv t.2.2)) :=
          hwin x (yv t.2.2) (q_ne_zero_of_iterQ_ne_zero G hq t.2.2)
        have hcomp := basicTest_complete (G.proj x (yv t.2.2)) (σ.2 (yv t.2.2))
          (w.1 t.1) (w.2.1 t.2.1) (w.2.2.1 t.2.2) (w.2.2.2 t.2.2)
        rw [← hwl] at hcomp
        exact hcomp
      rw [uavg_congr (fun w => by rw [ite_eq_left (hacc w)]), uavg_const, mul_one]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun yv _ => hterm x yv]
  exact sum_iterQ_eq_one G k

end Complete

end

end Hardness.HastadKhot
