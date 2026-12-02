import UniqueGames.DKKMS.AgreementTest.Occurrence
import UniqueGames.DKKMS.Reduction.Alphabet
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Counting bounds for randomized tables

Counting lemmas for the agreement-test part of Dinur–Khot–Kindler–Minzer–Safra (DKKMS),
*Towards a proof of the 2-to-1 Games Conjecture?*. Filling the uncontrolled part of a table at
random is used by the `Q`-relative list bound `card_qList_le` (module
`UniqueGames.DKKMS.AgreementTest.QListBound`) and by the Section 3.2 counterexample (module
`UniqueGames.DKKMS.AgreementTest.Counterexamples`). The list bound erases the table off one
restriction class instead of using the paper's shift; `card_qList_le` explains why.

## Main results

* `exists_avoiding`: a point outside finitely many bad sets exists when their cardinality bounds
  sum to less than the size of the space.
* `card_agree_ge_mul_le`: the tuples matching a fixed target in at least `k` coordinates of `S`
  form at most a `C(|S|,k) · N^{-k}` fraction of all tuples. The proof counts tuples with
  prescribed values on a `k`-subset and takes a union bound.
* `exists_good_table`, `exists_good_table_family`, `exists_good_table_of_lt`: some table on the
  Grassmann vertices matches no target from a small family on `k` or more members of a window.
* `choose_div_add_one_le`: `C(N, ⌊N/d⌋ + 1) ≤ (3d)^{⌊N/d⌋+1}`.

The statements use finite cardinalities, cleared of division, matching how `Finset` and
`Probability.avgOn` appear where they are applied. Each prescribed coordinate of an alphabet of
size `N` reduces the count by a factor of `N`.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann


/-! ## The union bound -/

/-- **Fixing one good draw.**  If finitely many bad sets are each of size at most `b`, and
`|I|·b` is smaller than the whole space, some point avoids every bad set. -/
theorem exists_avoiding {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*}
    (I : Finset ι) (bad : ι → Finset α) (b : ℕ)
    (h : ∀ i ∈ I, (bad i).card ≤ b)
    (hlt : I.card * b < Fintype.card α) :
    ∃ a : α, ∀ i ∈ I, a ∉ bad i := by
  classical
  have hcard : (I.biUnion bad).card ≤ I.card * b := by
    refine le_trans Finset.card_biUnion_le ?_
    calc ∑ i ∈ I, (bad i).card ≤ ∑ i ∈ I, b := Finset.sum_le_sum h
      _ = I.card * b := by rw [Finset.sum_const, smul_eq_mul]
  have hcompl : ((I.biUnion bad)ᶜ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl]
    omega
  obtain ⟨a, ha⟩ := hcompl
  exact ⟨a, fun i hi hmem => (Finset.mem_compl.1 ha) (Finset.mem_biUnion.2 ⟨i, hi, hmem⟩)⟩

/-! ## The tail bound

Stated for an arbitrary finite product type, so that the same lemma applies to each kind of
random object below.
-/

open Classical in
/-- The tuples agreeing with `t` on all of `K`. -/
def prescribedOn {ι : Type*} [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [Fintype ι] (t : ∀ i, A i) (K : Finset ι) :
    Finset (∀ i, A i) :=
  Finset.univ.filter fun f : (∀ i, A i) => ∀ i ∈ K, f i = t i

open Classical in
/-- Prescribing one more coordinate. -/
theorem prescribedOn_insert {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (t : ∀ i, A i) {a : ι} {K : Finset ι} :
    prescribedOn t (insert a K) = (prescribedOn t K).filter fun f => f a = t a := by
  classical
  ext f
  simp only [prescribedOn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro h
    exact ⟨fun i hi => h i (Or.inr hi), h a (Or.inl rfl)⟩
  · rintro ⟨hK, ha⟩ i (rfl | hi)
    · exact ha
    · exact hK i hi

open Classical in
/-- **Each prescribed coordinate cuts the count by `N`.**  The `N` classes are in bijection via
`Function.update`. -/
theorem card_prescribedOn_insert {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (N : ℕ) (hN : ∀ i, Fintype.card (A i) = N)
    (t : ∀ i, A i) {a : ι} {K : Finset ι} (ha : a ∉ K) :
    (prescribedOn t (insert a K)).card * N = (prescribedOn t K).card := by
  classical
  -- split the smaller set by the value at `a`
  have hpart : (prescribedOn t K).card
      = ∑ v ∈ (Finset.univ : Finset (A a)),
          ((prescribedOn t K).filter fun f => f a = v).card :=
    Finset.card_eq_sum_card_fiberwise fun f _ => Finset.mem_univ (f a)
  -- every class has the size of the prescribed one
  have hfib : ∀ v : A a, ((prescribedOn t K).filter fun f => f a = v).card
      = (prescribedOn t (insert a K)).card := by
    intro v
    rw [prescribedOn_insert]
    refine Finset.card_bij' (fun f _ => Function.update f a (t a))
      (fun f _ => Function.update f a v) ?_ ?_ ?_ ?_
    · intro f hf
      obtain ⟨hfK, -⟩ := Finset.mem_filter.1 hf
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro i hi
        rw [Function.update_of_ne (by rintro rfl; exact ha hi)]
        exact (Finset.mem_filter.1 hfK).2 i hi
      · rw [Function.update_self]
    · intro f hf
      obtain ⟨hfK, -⟩ := Finset.mem_filter.1 hf
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro i hi
        rw [Function.update_of_ne (by rintro rfl; exact ha hi)]
        exact (Finset.mem_filter.1 hfK).2 i hi
      · rw [Function.update_self]
    · intro f hf
      obtain ⟨-, hfa⟩ := Finset.mem_filter.1 hf
      rw [Function.update_idem, ← hfa, Function.update_eq_self]
    · intro f hf
      obtain ⟨-, hfa⟩ := Finset.mem_filter.1 hf
      rw [Function.update_idem, ← hfa, Function.update_eq_self]
  rw [hpart, Finset.sum_congr rfl fun v _ => hfib v, Finset.sum_const, smul_eq_mul,
    Finset.card_univ, hN a]
  ring

open Classical in
/-- **Prescribing `|K|` coordinates cuts the count by `N^{|K|}`.** -/
theorem card_prescribedOn_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (N : ℕ) (hN : ∀ i, Fintype.card (A i) = N)
    (t : ∀ i, A i) (K : Finset ι) :
    (prescribedOn t K).card * N ^ K.card = Fintype.card (∀ i, A i) := by
  classical
  induction K using Finset.induction with
  | empty =>
      have : prescribedOn t (∅ : Finset ι) = Finset.univ := by
        ext f; simp [prescribedOn]
      rw [this]
      simp
  | insert a K ha ih =>
      rw [Finset.card_insert_of_notMem ha, pow_succ]
      calc (prescribedOn t (insert a K)).card * (N ^ K.card * N)
          = (prescribedOn t (insert a K)).card * N * N ^ K.card := by ring
        _ = (prescribedOn t K).card * N ^ K.card := by
            rw [card_prescribedOn_insert N hN t ha]
        _ = Fintype.card (∀ i, A i) := ih

open Boolean
open Classical in
/-- **The binomial tail.**  For a fixed target `t`, the tuples agreeing with it on `k` or more
coordinates of `S` number at most a `C(|S|,k)·N^{-k}` fraction of all tuples.

Stated without division: `|bad| · N^k ≤ C(|S|,k) · |all|`. -/
theorem card_agree_ge_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (N : ℕ) (hN : ∀ i, Fintype.card (A i) = N)
    (S : Finset ι) (t : ∀ i, A i) (k : ℕ) :
    (Finset.univ.filter fun f : (∀ i, A i) =>
        k ≤ (S.filter fun i => f i = t i).card).card * N ^ k
      ≤ S.card.choose k * Fintype.card (∀ i, A i) := by
  classical
  -- a tuple agreeing on `≥ k` coordinates of `S` agrees on some `k`-subset of `S`
  have hsub : (Finset.univ.filter fun f : (∀ i, A i) =>
        k ≤ (S.filter fun i => f i = t i).card)
      ⊆ (S.powersetCard k).biUnion fun K => prescribedOn t K := by
    intro f hf
    obtain ⟨-, hk⟩ := Finset.mem_filter.1 hf
    obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hk
    refine Finset.mem_biUnion.2 ⟨K, Finset.mem_powersetCard.2
      ⟨le_trans hKsub (Finset.filter_subset _ _), hKcard⟩, ?_⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      fun i hi => (Finset.mem_filter.1 (hKsub hi)).2⟩
  -- each `k`-subset contributes `|all| / N^k`
  have hterm : ∀ K ∈ S.powersetCard k,
      (prescribedOn t K).card * N ^ k = Fintype.card (∀ i, A i) := by
    intro K hK
    have hKcard : K.card = k := (Finset.mem_powersetCard.1 hK).2
    rw [← hKcard]
    exact card_prescribedOn_mul N hN t K
  calc (Finset.univ.filter fun f : (∀ i, A i) =>
        k ≤ (S.filter fun i => f i = t i).card).card * N ^ k
      ≤ ((S.powersetCard k).biUnion fun K => prescribedOn t K).card * N ^ k :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ K ∈ S.powersetCard k, (prescribedOn t K).card) * N ^ k :=
        Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ K ∈ S.powersetCard k, (prescribedOn t K).card * N ^ k := by
        rw [Finset.sum_mul]
    _ = ∑ K ∈ S.powersetCard k, Fintype.card (∀ i, A i) := Finset.sum_congr rfl hterm
    _ = S.card.choose k * Fintype.card (∀ i, A i) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]

/-! ## Specialized to tables

A random `Assignment ell' W` is a random point of the product type `∀ N, VertexFun N`, each factor
of size `2^{ell'}` (`natCard_localFun`), so the tail bound above applies directly.

The statements are over the product type rather than over `Assignment`, so that the `Fintype`
instance is `Pi.instFintype`, the one `Finset.univ` and `Fintype.card` use. A separate instance
for `Assignment` would give two `Fintype` instances on the same type.
-/

section Tables

universe u

variable {W : Type u} [AddCommGroup W] [Module F2 W] [Finite W] [Module.Finite F2 W]

open Grassmann
open Classical in
/-- **A fixed target is rarely matched often by a random table.**  The tables `D` agreeing with
`t` on at least `k` members of `S` satisfy `|bad| · (2^{ell'})^k ≤ C(|S|,k) · |all tables|`. -/
theorem card_agree_ge_assignment_le {ell' : ℕ} (S : Finset (GrVertex ell' W))
    (t : ∀ N : GrVertex ell' W, VertexFun N) (k : ℕ) :
    ((Finset.univ.filter fun D : (∀ N : GrVertex ell' W, VertexFun N) =>
          k ≤ (S.filter fun N => D N = t N).card).card) * (2 ^ ell') ^ k
      ≤ S.card.choose k * Fintype.card (∀ N : GrVertex ell' W, VertexFun N) := by
  classical
  refine card_agree_ge_mul_le (2 ^ ell') ?_ S t k
  intro N
  rw [← Nat.card_eq_fintype_card, natCard_localFun, N.2]

open Grassmann Boolean
open Classical in
/-- **A good table exists.**  If `|T| · C(|S|,k) < (2^{ℓ'})^k`, some table agrees with the
restriction of every `g ∈ T` on fewer than `k` members of `S`.

The union bound is run directly against the multiplied-out tail rather than through
`exists_avoiding`, because extracting a per-target bound `b` from `|bad|·2^{ℓ'k} ≤ C·|all|` would
need an integer division. -/
theorem exists_good_table {ell' : ℕ} (S : Finset (GrVertex ell' W)) (k : ℕ)
    (T : Finset (W →ₗ[F2] F2)) (hlt : T.card * S.card.choose k < (2 ^ ell') ^ k) :
    ∃ D : ∀ N : GrVertex ell' W, VertexFun N, ∀ g ∈ T,
      (S.filter fun N => D N = globalRes g (N : Submodule F2 W)).card < k := by
  classical
  set Tot := Fintype.card (∀ N : GrVertex ell' W, VertexFun N) with hTot
  have hTotpos : 0 < Tot := Fintype.card_pos_iff.2 ⟨fun _ => 0⟩
  set bad : (W →ₗ[F2] F2) → Finset (∀ N : GrVertex ell' W, VertexFun N) :=
    fun g => Finset.univ.filter fun D =>
      k ≤ (S.filter fun N => D N = globalRes g (N : Submodule F2 W)).card with hbad
  have hb : ∀ g : W →ₗ[F2] F2, (bad g).card * (2 ^ ell') ^ k ≤ S.card.choose k * Tot :=
    fun g => card_agree_ge_assignment_le S (fun N => globalRes g (N : Submodule F2 W)) k
  have hsum : (∑ g ∈ T, (bad g).card) * (2 ^ ell') ^ k ≤ (T.card * S.card.choose k) * Tot := by
    rw [Finset.sum_mul]
    calc ∑ g ∈ T, (bad g).card * (2 ^ ell') ^ k
        ≤ ∑ _g ∈ T, S.card.choose k * Tot := Finset.sum_le_sum fun g _ => hb g
      _ = (T.card * S.card.choose k) * Tot := by
          rw [Finset.sum_const, smul_eq_mul, mul_assoc]
  have hstrict : (∑ g ∈ T, (bad g).card) * (2 ^ ell') ^ k < Tot * (2 ^ ell') ^ k := by
    calc (∑ g ∈ T, (bad g).card) * (2 ^ ell') ^ k ≤ (T.card * S.card.choose k) * Tot := hsum
      _ < (2 ^ ell') ^ k * Tot := by
          exact Nat.mul_lt_mul_of_lt_of_le hlt (le_refl Tot) hTotpos
      _ = Tot * (2 ^ ell') ^ k := by ring
  have hlt2 : (∑ g ∈ T, (bad g).card) < Tot := Nat.lt_of_mul_lt_mul_right hstrict
  have hcard : (T.biUnion bad).card ≤ ∑ g ∈ T, (bad g).card := Finset.card_biUnion_le
  have hne : ((T.biUnion bad)ᶜ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, ← hTot]
    omega
  obtain ⟨D, hD⟩ := hne
  refine ⟨D, fun g hg => ?_⟩
  by_contra hcon
  push Not at hcon
  exact (Finset.mem_compl.1 hD)
    (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcon⟩⟩)

open Grassmann
open Classical in
/-- **One random table controls a finite family of windows and targets.**  The binomial-tail
costs may vary with the window; if their sum is smaller than the alphabet factor
`(2^ell')^k`, a union bound fixes one table with fewer than `k` matches in every member of the
family. -/
theorem exists_good_table_family {ell' : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset (GrVertex ell' W))
    (t : ι → ∀ N : GrVertex ell' W, VertexFun N) (k : ℕ)
    (hlt : (∑ i : ι, (S i).card.choose k) < (2 ^ ell') ^ k) :
    ∃ D : ∀ N : GrVertex ell' W, VertexFun N, ∀ i : ι,
      ((S i).filter fun N => D N = t i N).card < k := by
  classical
  set Tot := Fintype.card (∀ N : GrVertex ell' W, VertexFun N) with hTot
  have hTotpos : 0 < Tot := Fintype.card_pos_iff.2 ⟨fun _ => 0⟩
  set bad : ι → Finset (∀ N : GrVertex ell' W, VertexFun N) := fun i =>
    Finset.univ.filter fun D => k ≤ ((S i).filter fun N => D N = t i N).card with hbad
  have hb : ∀ i : ι, (bad i).card * (2 ^ ell') ^ k ≤ (S i).card.choose k * Tot :=
    fun i => card_agree_ge_assignment_le (S i) (t i) k
  have hsum : (∑ i : ι, (bad i).card) * (2 ^ ell') ^ k ≤
      (∑ i : ι, (S i).card.choose k) * Tot := by
    calc
      (∑ i : ι, (bad i).card) * (2 ^ ell') ^ k =
          ∑ i : ι, (bad i).card * (2 ^ ell') ^ k := by rw [Finset.sum_mul]
      _ ≤ ∑ i : ι, (S i).card.choose k * Tot :=
        Finset.sum_le_sum fun i _ => hb i
      _ = (∑ i : ι, (S i).card.choose k) * Tot := by rw [Finset.sum_mul]
  have hstrict : (∑ i : ι, (bad i).card) * (2 ^ ell') ^ k <
      Tot * (2 ^ ell') ^ k := by
    calc
      (∑ i : ι, (bad i).card) * (2 ^ ell') ^ k
          ≤ (∑ i : ι, (S i).card.choose k) * Tot := hsum
      _ < (2 ^ ell') ^ k * Tot :=
        Nat.mul_lt_mul_of_lt_of_le hlt (le_refl Tot) hTotpos
      _ = Tot * (2 ^ ell') ^ k := by ring
  have hltTot : (∑ i : ι, (bad i).card) < Tot := Nat.lt_of_mul_lt_mul_right hstrict
  have hcard : (Finset.univ.biUnion bad).card ≤ ∑ i : ι, (bad i).card :=
    Finset.card_biUnion_le
  have hne : ((Finset.univ.biUnion bad)ᶜ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, ← hTot]
    omega
  obtain ⟨D, hD⟩ := hne
  refine ⟨D, fun i => ?_⟩
  by_contra hcon
  push Not at hcon
  exact (Finset.mem_compl.1 hD)
    (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hcon⟩⟩)

/-! ## The numeric check

`exists_good_table` needs `|T|·C(|S|,k) < 2^{ℓ'k}`.  The crude bound `C(m,k) ≤ 2^m`
(`choose_le_two_pow`) turns this into the linear condition `d + |S| < ℓ'·k`, where `2^d` bounds the
number of targets (`exists_good_table_of_lt`). `choose_div_add_one_le` is the sharper estimate
used with `exists_good_table_family`.

With the crude bound the extra-agreement fraction is `k/|S| ≈ 1/ℓ'`, not the exponentially
small `2^{1-ℓ'}`. It is still `o(1)` in `ℓ`, which is all the application needs, since `ℓ₀` is
chosen after `r` and `τ_r`. An exponentially small fraction is out of reach of the elementary
estimate `C(m,k) ≤ (em/k)^k`: with `k/m = 2^{1-ℓ'}` it needs `k/m · 2^{ℓ'} > e ≈ 2.718`, while
`2^{1-ℓ'}·2^{ℓ'} = 2`.
-/

/-- A binomial tail at the reciprocal-`d` threshold has cost at most `(3d)^k`, where
`k = ⌊N/d⌋ + 1`.  The constant `3` is the elementary `e < 3` loss in Stirling's lower
bound for `k!`. -/
theorem choose_div_add_one_le (N d : ℕ) (hd : 1 ≤ d) :
    N.choose (N / d + 1) ≤ (3 * d) ^ (N / d + 1) := by
  let k := N / d + 1
  have hkpos : (0 : ℝ) < k := by
    dsimp only [k]
    positivity
  have hNk : N < d * k := by
    dsimp only [k]
    exact Nat.lt_mul_div_succ N (by omega)
  have hNkR : (N : ℝ) ≤ d * k := by exact_mod_cast hNk.le
  have hfact : ((k : ℝ) / 3) ^ k ≤ (k.factorial : ℝ) := by
    have hk : k ≠ 0 := Nat.ne_of_gt (by dsimp only [k]; positivity)
    have hkone : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
    have hexp : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hbase : (k : ℝ) / 3 ≤ (k : ℝ) / Real.exp 1 := by
      exact div_le_div_of_nonneg_left hkpos.le hexp (Real.exp_one_lt_three.le)
    calc
      ((k : ℝ) / 3) ^ k ≤ ((k : ℝ) / Real.exp 1) ^ k :=
        pow_le_pow_left₀ (by positivity) hbase k
      _ ≤ Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k := by
        apply le_mul_of_one_le_left (by positivity)
        rw [Real.one_le_sqrt]
        nlinarith [Real.two_le_pi]
      _ ≤ (k.factorial : ℝ) := Stirling.le_factorial_stirling k
  have hbase : (N : ℝ) / ((k : ℝ) / 3) ≤ 3 * d := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hr : (N.choose k : ℝ) ≤ (3 * (d : ℝ)) ^ k := by
    calc
      (N.choose k : ℝ) ≤ (N : ℝ) ^ k / (k.factorial : ℝ) :=
        Nat.choose_le_pow_div k N
      _ ≤ (N : ℝ) ^ k / ((k : ℝ) / 3) ^ k :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hfact
      _ = ((N : ℝ) / ((k : ℝ) / 3)) ^ k :=
        (div_pow (N : ℝ) ((k : ℝ) / 3) k).symm
      _ ≤ (3 * (d : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) hbase k
  exact_mod_cast hr

theorem choose_le_two_pow (m k : ℕ) : m.choose k ≤ 2 ^ m := by
  rcases le_or_gt k m with h | h
  · calc m.choose k ≤ ∑ i ∈ Finset.range (m + 1), m.choose i :=
          Finset.single_le_sum (f := fun i => m.choose i) (fun i _ => Nat.zero_le _)
            (Finset.mem_range.2 (by omega))
      _ = 2 ^ m := Nat.sum_range_choose m
  · rw [Nat.choose_eq_zero_of_lt h]
    positivity

open Grassmann Boolean
open Classical in
/-- **A good table exists**, with the hypothesis in linear exponent form: if `|T| ≤ 2^d` and
`d + |S| < ℓ'·k`, some table agrees with the restriction of every `g ∈ T` on fewer than `k`
members of `S`. -/
theorem exists_good_table_of_lt {ell' : ℕ} (S : Finset (GrVertex ell' W)) (k d : ℕ)
    (T : Finset (W →ₗ[F2] F2)) (hT : T.card ≤ 2 ^ d) (hlt : d + S.card < ell' * k) :
    ∃ D : ∀ N : GrVertex ell' W, VertexFun N, ∀ g ∈ T,
      (S.filter fun N => D N = globalRes g (N : Submodule F2 W)).card < k := by
  classical
  refine exists_good_table S k T ?_
  calc T.card * S.card.choose k ≤ 2 ^ d * 2 ^ S.card :=
        Nat.mul_le_mul hT (choose_le_two_pow _ _)
    _ = 2 ^ (d + S.card) := by rw [pow_add]
    _ < 2 ^ (ell' * k) := Nat.pow_lt_pow_right (by norm_num) hlt
    _ = (2 ^ ell') ^ k := by rw [pow_mul]

end Tables

end UniqueGames.DKKMS
