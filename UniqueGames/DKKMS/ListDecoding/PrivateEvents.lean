import UniqueGames.DKKMS.Reduction.Weight
import Probability.Average.Basic

/-!
# Private events: the inclusion–exclusion step of the DKKMS list size bound

The main counting step of the proof of the list-decoding lemma (Lemma "List size bound", §3.4)
of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof of the 2-to-1 Games Conjecture?*,
has nothing to do with the Grassmannian.  There are `m` events `E_i` (in the paper: "the random
pair `L, L'` is contained in the sunflower petal `W_i`"), each carrying a sub-event `S_i ⊆ E_i`
("and moreover `F` agrees with `g_i` on both").  The `S_i` overlap, so `Pr[⋁ S_i]` is not
`∑ Pr[S_i]`.

The proof *privatizes*: it replaces `S_i` by `S_i ∩ P_i` where

    P_i  =  E_i \ ⋃_{j ≠ i} E_j

is the part of `E_i` no other `E_j` sees.  The `P_i` are pairwise disjoint by construction, so
the union's probability is the sum; and privatizing costs at most `∑_{j ≠ i} Pr[E_i ∩ E_j]`,
which the sunflower's genericity makes small.  That is the only place the sunflower structure
enters, and no inclusion–exclusion beyond the first two terms is needed.

The results here are stated for an arbitrary nonnegative weight on an arbitrary index set.  The
specialization used in the list size bound (all `Pr[E_i] = ε`, all `Pr[E_i ∩ E_j] ≤ ε²`, all
`Pr[S_i] ≥ τ²ε`) is `prob_biUnion_private_ge_const`, which yields

    Pr[⋁ (S_i ∧ P_i)]  ≥  m · (τ² - (m-1)ε) · ε ,

the paper's first key inequality `Pr[⋁ᵢ (Sᵢ ∧ Pᵢ)] = ∑ᵢ Pr[Sᵢ ∧ Pᵢ] ≥ τ⁴/4`.

The other input to that inequality is `sq_avgOn_le_avgOn_sq` below: the paper's

    Pr[S_i] = Pr[E_i] · E_R[p(R)²]  ≥  Pr[E_i] · (E_R[p(R)])²  ≥  τ² · Pr[E_i]

is Jensen for the uniform average over the `R ⊆ W_i`, applied to the agreement fraction `p(R)`.
The file also picks an index carrying the average mass (`exists_index_of_prob_biUnion`) and
splits an event by a conjunction (`exists_side_of_filter`).
-/

noncomputable section

namespace UniqueGames.DKKMS

open scoped BigOperators

variable {Ω ι : Type*} [DecidableEq Ω] [DecidableEq ι]

/-- The `w`-mass of an event.  With `w` a probability weight this is `Pr[A]`. -/
def prob (w : Ω → ℝ) (A : Finset Ω) : ℝ := ∑ x ∈ A, w x

omit [DecidableEq Ω] in
theorem prob_nonneg {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (A : Finset Ω) : 0 ≤ prob w A :=
  Finset.sum_nonneg fun x _ => hw x

omit [DecidableEq Ω] in
theorem prob_mono {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) {A B : Finset Ω} (h : A ⊆ B) :
    prob w A ≤ prob w B :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ => hw x

/-- Mass is subadditive over a union: the overlap is only counted once on the left. -/
theorem prob_union_le {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (A B : Finset Ω) :
    prob w (A ∪ B) ≤ prob w A + prob w B := by
  classical
  have hun : A ∪ B = A ∪ (B \ A) := Finset.union_sdiff_self_eq_union.symm
  have hdis : Disjoint A (B \ A) := Finset.disjoint_sdiff
  calc prob w (A ∪ B) = prob w A + prob w (B \ A) := by
        rw [hun, prob, prob, prob, Finset.sum_union hdis]
    _ ≤ prob w A + prob w B := by
        have := prob_mono hw (Finset.sdiff_subset : B \ A ⊆ B)
        linarith

/-- Mass is subadditive over a `biUnion`. -/
theorem prob_biUnion_le {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (I : Finset ι) (A : ι → Finset Ω) :
    prob w (I.biUnion A) ≤ ∑ i ∈ I, prob w (A i) := by
  classical
  induction I using Finset.induction with
  | empty => simp [prob]
  | insert i I hi ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hi]
      exact le_trans (prob_union_le hw _ _) (by linarith)

/-! ## Privatization -/

/-- The part of `E i` that no other `E j`, `j ∈ I`, contains. -/
def privatePart (I : Finset ι) (E : ι → Finset Ω) (i : ι) : Finset Ω :=
  E i \ (I.erase i).biUnion E

/-- **The private parts are pairwise disjoint.**  This turns `Pr[⋁ …]` into `∑ Pr[…]` with no
error term. -/
theorem privatePart_disjoint (I : Finset ι) (E : ι → Finset Ω) {i j : ι}
    (hi : i ∈ I) (_hj : j ∈ I) (hij : i ≠ j) :
    Disjoint (privatePart I E i) (privatePart I E j) := by
  classical
  refine Finset.disjoint_left.2 fun x hx hx' => ?_
  -- `x ∈ E i` and `i ∈ I.erase j`, so `x` is excluded from `privatePart I E j`
  exact (Finset.mem_sdiff.1 hx').2
    (Finset.mem_biUnion.2 ⟨i, Finset.mem_erase.2 ⟨hij, hi⟩, (Finset.mem_sdiff.1 hx).1⟩)

/-- **Privatizing costs at most the pairwise overlaps.**  If `S i ⊆ E i` then removing from
`S i` everything another `E j` sees loses at most `∑_{j ≠ i} Pr[E i ∩ E j]`. -/
theorem prob_inter_privatePart_ge {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (I : Finset ι)
    (E S : ι → Finset Ω) {i : ι} (hSE : S i ⊆ E i) :
    prob w (S i) - ∑ j ∈ I.erase i, prob w (E i ∩ E j)
      ≤ prob w (S i ∩ privatePart I E i) := by
  classical
  -- what privatization discards is covered by the pairwise intersections
  have hcover : S i \ privatePart I E i ⊆ (I.erase i).biUnion fun j => E i ∩ E j := by
    intro x hx
    obtain ⟨hxS, hxP⟩ := Finset.mem_sdiff.1 hx
    have hxE : x ∈ E i := hSE hxS
    have : x ∈ (I.erase i).biUnion E := by
      by_contra hcon
      exact hxP (Finset.mem_sdiff.2 ⟨hxE, hcon⟩)
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.1 this
    exact Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_inter.2 ⟨hxE, hxj⟩⟩
  have hsplit : prob w (S i) = prob w (S i ∩ privatePart I E i)
      + prob w (S i \ privatePart I E i) := by
    rw [prob, prob, prob, add_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter _ _),
      Finset.sdiff_union_inter]
  have hloss : prob w (S i \ privatePart I E i) ≤ ∑ j ∈ I.erase i, prob w (E i ∩ E j) :=
    le_trans (prob_mono hw hcover) (prob_biUnion_le hw _ _)
  linarith

/-- **The first key inequality, in general form.**  The privatized events are disjoint, so their
masses add, and each is within the pairwise-overlap error of `Pr[S i]`. -/
theorem prob_biUnion_private_ge {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (I : Finset ι)
    (E S : ι → Finset Ω) (hSE : ∀ i ∈ I, S i ⊆ E i) :
    ∑ i ∈ I, (prob w (S i) - ∑ j ∈ I.erase i, prob w (E i ∩ E j))
      ≤ prob w (I.biUnion fun i => S i ∩ privatePart I E i) := by
  classical
  have hdisj : (I : Set ι).PairwiseDisjoint fun i => S i ∩ privatePart I E i := by
    intro i hi j hj hij
    exact Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right
        (privatePart_disjoint I E hi hj hij))
  rw [prob, Finset.sum_biUnion hdisj]
  exact Finset.sum_le_sum fun i hi => prob_inter_privatePart_ge hw I E S (hSE i hi)

/-- **The parameter form used in the list size bound.**  With `Pr[S i] ≥ c` for every `i` and
`Pr[E i ∩ E j] ≤ d` for every `i ≠ j`, the privatized union has mass at least
`|I| · (c - (|I| - 1) · d)`.

In the paper `c = τ²ε`, `d = ε²` and `|I| = m = (τ²/2)/ε`, giving `m · (τ²/2) · ε = τ⁴/4`. -/
theorem prob_biUnion_private_ge_const {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (I : Finset ι)
    (E S : ι → Finset Ω) (hSE : ∀ i ∈ I, S i ⊆ E i) {c d : ℝ}
    (hS : ∀ i ∈ I, c ≤ prob w (S i))
    (hE : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → prob w (E i ∩ E j) ≤ d) :
    I.card * (c - (I.card - 1) * d)
      ≤ prob w (I.biUnion fun i => S i ∩ privatePart I E i) := by
  classical
  refine le_trans ?_ (prob_biUnion_private_ge hw I E S hSE)
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (f := fun i => c - (I.card - 1) * d)
    (g := fun i => prob w (S i) - ∑ j ∈ I.erase i, prob w (E i ∩ E j)) ?_)
  · rw [Finset.sum_const, nsmul_eq_mul]
  · intro i hi
    have hterm : ∑ j ∈ I.erase i, prob w (E i ∩ E j) ≤ (I.card - 1 : ℝ) * d := by
      have hle : ∑ j ∈ I.erase i, prob w (E i ∩ E j)
          ≤ ∑ _j ∈ I.erase i, d :=
        Finset.sum_le_sum fun j hj =>
          hE i hi j (Finset.mem_of_mem_erase hj) (Ne.symm (Finset.ne_of_mem_erase hj))
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi] at hle
      have hcard : ((I.card - 1 : ℕ) : ℝ) = (I.card : ℝ) - 1 := by
        have : 1 ≤ I.card := Finset.card_pos.2 ⟨i, hi⟩
        push_cast [Nat.cast_sub this]
        ring
      rwa [hcard] at hle
    have := hS i hi
    linarith

/-! ## Picking a good index

The privatized events are disjoint, so the good event's mass is the *sum* of theirs and some
single index carries at least the average.  This is the paper's step from `∑ᵢ Pr[…]` to "there is
an `i` such that …".
-/

omit [DecidableEq ι] in
open Classical in
/-- **Some index carries at least the average.** -/
theorem exists_index_of_prob_biUnion {w : Ω → ℝ} (_hw : ∀ x, 0 ≤ w x) (I : Finset ι)
    (A : ι → Finset Ω) (hdisj : (I : Set ι).PairwiseDisjoint A) {X : ℝ}
    (hI : I.Nonempty) (hX : X ≤ prob w (I.biUnion A)) :
    ∃ i ∈ I, X / I.card ≤ prob w (A i) := by
  classical
  by_contra hcon
  push Not at hcon
  have hsum : prob w (I.biUnion A) = ∑ i ∈ I, prob w (A i) := by
    rw [prob, Finset.sum_biUnion hdisj]
    rfl
  have hIcard : (0 : ℝ) < (I.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hI
  have hlt : ∑ i ∈ I, prob w (A i) < ∑ _i ∈ I, X / I.card :=
    Finset.sum_lt_sum_of_nonempty hI fun i hi => hcon i hi
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  rw [hsum] at hX
  have hcancel : (I.card : ℝ) * (X / I.card) = X := by field_simp
  linarith

/-! ## Splitting an event by a conjunction

The second key inequality bounds the part of the good event where two conditions hold
*together*; the argument then needs one of the two to fail on a constant fraction.  Since the
good event is symmetric in the two tops either side will do, so no symmetry of the measure has to
be proved: a union bound suffices, at the cost of a factor two.
-/

open Classical in
/-- **One of two conditions fails often.**  If `G` has mass at least `δ` and the part of it where
both `p` and `q` hold has mass at most `η`, then `p` fails on mass `(δ-η)/2`, or `q` does. -/
theorem exists_side_of_filter {Ω : Type*} [DecidableEq Ω] {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (G : Finset Ω) (p q : Ω → Prop) {δ η : ℝ}
    (hδ : δ ≤ prob w G) (hη : prob w (G.filter fun t => p t ∧ q t) ≤ η) :
    (δ - η) / 2 ≤ prob w (G.filter fun t => ¬ p t) ∨
      (δ - η) / 2 ≤ prob w (G.filter fun t => ¬ q t) := by
  classical
  have hsplit : prob w (G.filter fun t => p t ∧ q t)
      + prob w (G.filter fun t => ¬ (p t ∧ q t)) = prob w G :=
    Finset.sum_filter_add_sum_filter_not G _ w
  have hsub : (G.filter fun t => ¬ (p t ∧ q t))
      ⊆ (G.filter fun t => ¬ p t) ∪ (G.filter fun t => ¬ q t) := by
    intro x hx
    obtain ⟨hxG, hxnot⟩ := Finset.mem_filter.1 hx
    by_cases hp : p x
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hxG, fun hq => hxnot ⟨hp, hq⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hxG, hp⟩)
  have hle : prob w (G.filter fun t => ¬ (p t ∧ q t))
      ≤ prob w (G.filter fun t => ¬ p t) + prob w (G.filter fun t => ¬ q t) :=
    le_trans (prob_mono hw hsub) (prob_union_le hw _ _)
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  linarith

/-! ## The uniform weight

The events of the first key inequality are estimated as `Probability.avgOn` of indicators, but
the privatization lemmas above speak of `prob`.  For the uniform weight on a finite set the two
agree. -/

open Classical in
/-- **`Pr[A] = E_S[1_A]` for the uniform weight on `S`.** -/
theorem prob_uniform_eq_avgOn {α : Type*} [DecidableEq α] (S A : Finset α) :
    prob (fun x => if x ∈ S then (1 : ℝ) / S.card else 0) A
      = Probability.avgOn S (fun x => if x ∈ A then (1 : ℝ) else 0) := by
  classical
  unfold prob Probability.avgOn
  by_cases hc : S.card = 0
  · rw [dite_eq_left hc]
    have hS : S = ∅ := Finset.card_eq_zero.1 hc
    subst hS
    simp
  · rw [dite_eq_right hc, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.inter_comm S A]
    ring

omit [DecidableEq ι] in
/-- The uniform weight is nonnegative. -/
theorem uniform_weight_nonneg {α : Type*} [DecidableEq α] (S : Finset α) (x : α) :
    0 ≤ (if x ∈ S then (1 : ℝ) / S.card else 0) := by
  by_cases h : x ∈ S <;> simp [h]

/-! ## Jensen for a uniform average

`Pr[S_i] ≥ τ²·Pr[E_i]` in the first key inequality is `E[p²] ≥ (E[p])²` for the agreement
fraction `p(R)`.  `Probability.Average.L2` has this for `Probability.avg` over a nonempty
`Fintype`; the list size bound averages over a `Finset` of subspaces, so the `avgOn` form is
needed.  No nonemptiness hypothesis is required: on the empty set both sides are `0`.
-/

/-- Uniform averages are homogeneous. -/
theorem avgOn_const_mul {α : Type*} [DecidableEq α] (s : Finset α) (c : ℝ) (f : α → ℝ) :
    Probability.avgOn s (fun x => c * f x) = c * Probability.avgOn s f := by
  classical
  by_cases hc : s.card = 0
  · simp only [Probability.avgOn, dite_eq_left hc, mul_zero]
  · simp only [Probability.avgOn, dite_eq_right hc, ← Finset.mul_sum]
    ring

/-- **Cauchy–Schwarz against the support.**  If `f` vanishes off `T`, then
`(E[f])² ≤ E[f²]·Pr[T]`.

This is the form the first key inequality needs: Jensen alone gives `Pr[S_i] ≥ (E[q_i])²`, which
is short of the paper's bound by `2^{sb}`; dividing by an upper bound on `Pr[L'' ⊆ W_i]`, the
support's mass, recovers it.  It is Jensen conditioned on the support, without conditional
measures. -/
theorem sq_avgOn_le_mul_avgOn_indicator {α : Type*} [DecidableEq α] (s T : Finset α) (f : α → ℝ)
    (hoff : ∀ x ∈ s, x ∉ T → f x = 0) :
    (Probability.avgOn s f) ^ 2
      ≤ Probability.avgOn s (fun x => f x ^ 2)
        * Probability.avgOn s (fun x => if x ∈ T then (1 : ℝ) else 0) := by
  classical
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq s f (fun x => if x ∈ T then (1 : ℝ) else 0)
  have hrw : ∑ x ∈ s, f x * (if x ∈ T then (1 : ℝ) else 0) = ∑ x ∈ s, f x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    by_cases hxT : x ∈ T
    · rw [ite_eq_left hxT, mul_one]
    · rw [ite_eq_right hxT, mul_zero, hoff x hx hxT]
  have hsq : ∀ x, (if x ∈ T then (1 : ℝ) else 0) ^ 2 = (if x ∈ T then (1 : ℝ) else 0) := by
    intro x
    by_cases hxT : x ∈ T <;> simp [hxT]
  rw [hrw] at hCS
  simp only [hsq] at hCS
  unfold Probability.avgOn
  by_cases hc : s.card = 0
  · rw [dite_eq_left hc, dite_eq_left hc, dite_eq_left hc]
    norm_num
  · rw [dite_eq_right hc, dite_eq_right hc, dite_eq_right hc, div_pow, div_mul_div_comm, sq (s.card : ℝ)]
    have hcard : (0 : ℝ) < (s.card : ℝ) := by
      have : 0 < s.card := Nat.pos_of_ne_zero hc
      exact_mod_cast this
    exact div_le_div_of_nonneg_right hCS (by positivity) |>.trans_eq rfl

/-- **Jensen/Cauchy–Schwarz for `Probability.avgOn`**: the square of the mean is at most the mean of
the squares.  Besides the first key inequality, it is used in the proof of the Claim
`agr(F_U) ≥ p(U)² - O(√β k^{1/4} 2^ℓ)` of DKKMS §5.2 (`Soundness.sq_pAvg_le_qAvg`). -/
theorem sq_avgOn_le_avgOn_sq {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ) :
    (Probability.avgOn s f) ^ 2 ≤ Probability.avgOn s (fun a => f a ^ 2) := by
  classical
  unfold Probability.avgOn
  by_cases hc : s.card = 0
  · rw [dite_eq_left hc, dite_eq_left hc]
    norm_num
  · rw [dite_eq_right hc, dite_eq_right hc]
    have hcard : (0 : ℝ) < (s.card : ℝ) := by
      have : 0 < s.card := Nat.pos_of_ne_zero hc
      exact_mod_cast this
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq s f (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hCS
    rw [div_pow, div_le_div_iff₀ (by positivity) hcard]
    nlinarith [hCS, hcard]

end UniqueGames.DKKMS
