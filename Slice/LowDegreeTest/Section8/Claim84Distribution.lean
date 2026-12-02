import Probability.Average.Basic
import ForMathlib.Data.Nat.ChooseDescFactorial
import PCP.Composition.Soundness
import Probability.Events.Averaging
import Probability.Events.ProductConditioning
import Probability.Average.Sigma

/-!
# Claim 8.4 of TR26-152: a two-stage distribution on `k`-subsets

For Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *Low-Degree Testing Over Boolean Slices*
(ECCC TR26-152). Let `D ⊆ U` with `|U| = 2k`, `|D| = 2d` and `4d ≤ k`. Claim 8.4 compares the
two-stage distribution (a uniform `i`-subset `S` of `U \ D`, then a uniform `k`-subset of
`S ∪ D`) with the uniform distribution on `k`-subsets of `U`: every event has probability at
most `9^d` times its uniform probability (`claim84_two_stage_eventProb_le`). The proof
stratifies the `k`-subsets of `U` by their intersection with `D` and counts each stratum.
-/

namespace Slice.LowDegreeTest

open scoped BigOperators

noncomputable section

/-- For `D' ⊆ D ⊆ U` with `|D'| ≤ k`, the `k`-subsets `X` of `U` with `X ∩ D = D'` correspond
to the `(k - |D'|)`-subsets of `U \ D`, so their number is `choose |U \ D| (k - |D'|)`. This is the counting step behind the
comparison of distributions in Claim 8.4 of TR26-152. -/
lemma claim84_stratum_card
    {α : Type*} [DecidableEq α]
    (U D D' : Finset α) (hDU : D ⊆ U) (hD'D : D' ⊆ D)
    (k : ℕ) (hD'k : D'.card ≤ k) :
    ((U.powersetCard k).filter (fun X => X ∩ D = D')).card =
      (U \ D).card.choose (k - D'.card) := by
  have hcard :
      ((U.powersetCard k).filter (fun X => X ∩ D = D')).card =
        ((U \ D).powersetCard (k - D'.card)).card := by
    apply Finset.card_bij (i := fun X _ => X \ D)
    · intro X hX
      rw [Finset.mem_powersetCard]
      have hXmem := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX).1
      have hXeq := (Finset.mem_filter.mp hX).2
      have hXsub : X ⊆ U := hXmem.1
      have hXcard : X.card = k := hXmem.2
      have hXdiffsub : X \ D ⊆ U \ D := by
        intro x hx
        exact Finset.mem_sdiff.mpr
          ⟨hXsub (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
      refine ⟨hXdiffsub, ?_⟩
      rw [Finset.card_sdiff, hXcard]
      have hinter : (D ∩ X).card = D'.card := by
        rw [Finset.inter_comm, hXeq]
      rw [hinter]
    · intro X₁ hX₁ X₂ hX₂ hEq
      have hX₁D : X₁ ∩ D = D' := (Finset.mem_filter.mp hX₁).2
      have hX₂D : X₂ ∩ D = D' := (Finset.mem_filter.mp hX₂).2
      have hX₁reconstruct : D' ∪ (X₁ \ D) = X₁ := by
        calc
          D' ∪ (X₁ \ D) = X₁ ∩ D ∪ (X₁ \ D) := by rw [hX₁D]
          _ = X₁ \ D ∪ X₁ ∩ D := Finset.union_comm _ _
          _ = X₁ := Finset.sdiff_union_inter X₁ D
      have hX₂reconstruct : D' ∪ (X₂ \ D) = X₂ := by
        calc
          D' ∪ (X₂ \ D) = X₂ ∩ D ∪ (X₂ \ D) := by rw [hX₂D]
          _ = X₂ \ D ∪ X₂ ∩ D := Finset.union_comm _ _
          _ = X₂ := Finset.sdiff_union_inter X₂ D
      rw [← hX₁reconstruct, ← hX₂reconstruct, hEq]
    · intro Y hY
      have hYmem := Finset.mem_powersetCard.mp hY
      have hYsub : Y ⊆ U \ D := hYmem.1
      have hYcard : Y.card = k - D'.card := hYmem.2
      have hD'Y : Disjoint D' Y := by
        rw [Finset.disjoint_left]
        intro x hxD' hxY
        exact (Finset.mem_sdiff.mp (hYsub hxY)).2 (hD'D hxD')
      have hXsub : D' ∪ Y ⊆ U := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxD' | hxY
        · exact hDU (hD'D hxD')
        · exact (Finset.mem_sdiff.mp (hYsub hxY)).1
      have hXcard : (D' ∪ Y).card = k := by
        rw [Finset.card_union_of_disjoint hD'Y, hYcard]
        omega
      have hXmem : D' ∪ Y ∈ U.powersetCard k := by
        exact Finset.mem_powersetCard.mpr ⟨hXsub, hXcard⟩
      have hXinter : (D' ∪ Y) ∩ D = D' := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · intro hx
          rcases hx.1 with hxD' | hxY
          · exact hxD'
          · exact (Finset.mem_sdiff.mp (hYsub hxY)).2.elim hx.2
        · intro hx
          exact ⟨Or.inl hx, hD'D hx⟩
      refine ⟨D' ∪ Y, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨hXmem, hXinter⟩
      · ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · intro hx
          rcases hx.1 with hxD' | hxY
          · exact (hx.2 (hD'D hxD')).elim
          · exact hxY
        · intro hx
          exact ⟨Or.inr hx, (Finset.mem_sdiff.mp (hYsub hx)).2⟩
  simpa [Finset.card_powersetCard] using hcard

/-- For `|U| = 2k`, `|D| = 2d` and `k ≥ 4d`, the `k`-subsets of `U` avoiding `D` form at
least a `3^(-2d)` fraction of all `k`-subsets of `U`. The proof is the paper's
falling-factorial product estimate, with each of the `2d` factors bounded below by `1/3`. -/
lemma claim84_avoid_slack_card_lower
    {α : Type*} [DecidableEq α]
    (U D : Finset α) (hDU : D ⊆ U)
    (k d : ℕ) (hU : U.card = 2 * k) (hD : D.card = 2 * d)
    (hdk : 4 * d ≤ k) :
    U.card.choose k ≤ 3 ^ (2 * d) * (U \ D).card.choose k := by
  have h2d_k : 2 * d ≤ k := by omega
  have hk2 : k ≤ 2 * k := by omega
  have hk_sub : k ≤ 2 * k - 2 * d := by omega
  have hcard_diff : (U \ D).card = 2 * k - 2 * d := by
    rw [Finset.card_sdiff_of_subset hDU, hU, hD]
  have hprod :
      (1 / 3 : ℝ) ^ (2 * d) ≤
        ∏ i ∈ Finset.range (2 * d),
          ((k - i : ℕ) : ℝ) / (((2 * k : ℕ) : ℝ) - i) := by
    calc
      (1 / 3 : ℝ) ^ (2 * d) =
          ∏ _i ∈ Finset.range (2 * d), (1 / 3 : ℝ) := by simp
      _ ≤ ∏ i ∈ Finset.range (2 * d),
          ((k - i : ℕ) : ℝ) / (((2 * k : ℕ) : ℝ) - i) := by
        apply Finset.prod_le_prod₀
        · intro i hi
          positivity
        · intro i hi
          have hi' : i < 2 * d := Finset.mem_range.mp hi
          have hi_le : i ≤ 2 * d - 1 := by omega
          have hi2 : 2 * i ≤ 4 * d - 2 := by omega
          have hi2' : 2 * i ≤ k := by omega
          have hik : i ≤ k := by omega
          have hi2k : i < 2 * k := by omega
          have hi2kR : (i : ℝ) < (2 * k : ℕ) := by exact_mod_cast hi2k
          have hden : (0 : ℝ) < ((2 * k : ℕ) : ℝ) - i := by
            exact sub_pos.mpr hi2kR
          apply (le_div_iff₀ hden).2
          norm_num [Nat.cast_sub hik]
          have hi2R : (2 : ℝ) * i ≤ k := by exact_mod_cast hi2'
          nlinarith
  have hratio :=
    ForMathlib.slice_prob_eq_prod (n := 2 * k) (r := k) (J := 2 * d)
      h2d_k hk2
  have hsymm :
      Nat.choose (2 * k - 2 * d) (k - 2 * d) =
        Nat.choose (2 * k - 2 * d) k := by
    have harg : (2 * k - 2 * d) - k = k - 2 * d := by omega
    simpa [harg] using (Nat.choose_symm hk_sub)
  rw [hsymm] at hratio
  have hratio' :
      ((U \ D).card.choose k : ℝ) / (U.card.choose k : ℝ) =
        ∏ i ∈ Finset.range (2 * d),
          ((k - i : ℕ) : ℝ) / (((2 * k : ℕ) : ℝ) - i) := by
    rw [hcard_diff, hU]
    exact hratio
  have hratio'' :
      (1 / 3 : ℝ) ^ (2 * d) ≤
        (U \ D).card.choose k / (U.card.choose k : ℝ) := by
    rw [hratio']
    exact hprod
  have hdenpos : (0 : ℝ) < (U.card.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hcross :
      (1 / 3 : ℝ) ^ (2 * d) * (U.card.choose k : ℝ) ≤
        (U \ D).card.choose k :=
    (le_div_iff₀ hdenpos).mp hratio''
  have hpowpos : (0 : ℝ) < (3 : ℝ) ^ (2 * d) := by positivity
  have hpow :
      (1 / 3 : ℝ) ^ (2 * d) * (3 : ℝ) ^ (2 * d) = 1 := by
    rw [← mul_pow]
    norm_num
  have hreal :
      (U.card.choose k : ℝ) ≤
        (3 : ℝ) ^ (2 * d) * ((U \ D).card.choose k : ℝ) := by
    have hcross' := mul_le_mul_of_nonneg_right hcross (le_of_lt hpowpos)
    calc
      (U.card.choose k : ℝ) =
          1 * (U.card.choose k : ℝ) := by ring
      _ = ((1 / 3 : ℝ) ^ (2 * d) * (3 : ℝ) ^ (2 * d)) *
          (U.card.choose k : ℝ) := by rw [hpow]
      _ = (1 / 3 : ℝ) ^ (2 * d) * (U.card.choose k : ℝ) *
          (3 : ℝ) ^ (2 * d) := by ring
      _ ≤ (U \ D).card.choose k * (3 : ℝ) ^ (2 * d) := hcross'
      _ = (3 : ℝ) ^ (2 * d) * (U \ D).card.choose k := by ring
  exact_mod_cast hreal

/-- Binomial coefficients are nondecreasing up to the middle layer:
`a ≤ b ≤ m / 2` implies `m.choose a ≤ m.choose b`.
Combined with binomial symmetry, this gives the feasible-stratum comparison in
`claim84_stratum_choose_lower` below. -/
lemma claim84_choose_mono_half {m a b : ℕ} (hab : a ≤ b) (hb : b ≤ m / 2) :
    m.choose a ≤ m.choose b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
      have ih' : m.choose a ≤ m.choose n := ih (by omega)
      exact ih'.trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma claim84_stratum_choose_lower {k d j : ℕ} (hdk : 4 * d ≤ k) (hj : j ≤ 2 * d) :
    (2 * k - 2 * d).choose k ≤ (2 * k - 2 * d).choose (k - j) := by
  have h2d : 2 * d ≤ k := by omega
  have hmk : k ≤ 2 * k - 2 * d := by omega
  have hlow : (2 * k - 2 * d) - k ≤ k - j := by omega
  have hupp : k - j ≤ k := by omega
  by_cases hc : k - j ≤ (2 * k - 2 * d) / 2
  · have hmono := claim84_choose_mono_half hlow hc
    calc
      (2 * k - 2 * d).choose k =
          (2 * k - 2 * d).choose ((2 * k - 2 * d) - k) :=
        (Nat.choose_symm hmk).symm
      _ ≤ (2 * k - 2 * d).choose (k - j) := hmono
  · have hc' : (2 * k - 2 * d) / 2 < k - j := by omega
    have hmono :
        (2 * k - 2 * d).choose ((2 * k - 2 * d) - k) ≤
          (2 * k - 2 * d).choose ((2 * k - 2 * d) - (k - j)) :=
      claim84_choose_mono_half (by omega) (by omega)
    calc
      (2 * k - 2 * d).choose k =
          (2 * k - 2 * d).choose ((2 * k - 2 * d) - k) :=
        (Nat.choose_symm hmk).symm
      _ ≤ (2 * k - 2 * d).choose ((2 * k - 2 * d) - (k - j)) := hmono
      _ = (2 * k - 2 * d).choose (k - j) := by
        rw [Nat.choose_symm (by omega)]

/-- Under the hypotheses of Claim 8.4, for every `D' ⊆ D` the `k`-subsets `X` of `U` with
`X ∩ D = D'` form at least a `3^(-2d)` fraction of all `k`-subsets of `U`.

The proof combines the bound for `D' = ∅` (`claim84_avoid_slack_card_lower`) with binomial
monotonicity. -/
lemma claim84_stratum_total_card_lower
    {α : Type*} [DecidableEq α]
    (U D D' : Finset α) (hDU : D ⊆ U) (hD'D : D' ⊆ D)
    (k d : ℕ) (hU : U.card = 2 * k) (hD : D.card = 2 * d)
    (hdk : 4 * d ≤ k) (hD'k : D'.card ≤ k) :
    U.card.choose k ≤
      3 ^ (2 * d) * ((U.powersetCard k).filter
        (fun X => X ∩ D = D')).card := by
  have hD'2d : D'.card ≤ 2 * d := by
    calc
      D'.card ≤ D.card := Finset.card_le_card hD'D
      _ = 2 * d := hD
  have havoid := claim84_avoid_slack_card_lower U D hDU k d hU hD hdk
  have hmono := claim84_stratum_choose_lower hdk hD'2d
  have hdiff : (U \ D).card = 2 * k - 2 * d := by
    rw [Finset.card_sdiff_of_subset hDU, hU, hD]
  have hstratum := claim84_stratum_card U D D' hDU hD'D k hD'k
  rw [hstratum]
  rw [← hdiff] at hmono
  calc
    U.card.choose k ≤
        3 ^ (2 * d) * (U \ D).card.choose k := havoid
    _ ≤ 3 ^ (2 * d) * (U \ D).card.choose (k - D'.card) := by
      exact Nat.mul_le_mul_left _ hmono

/-- The number of `i`-subsets `S` of `U \ D` with `X ⊆ S ∪ D`, for a fixed `X ⊆ U`.

For `S ⊆ U \ D` the condition `X ⊆ S ∪ D` is equivalent to `X \ D ⊆ S`, so the count is
`choose (|U \ D| - |X \ D|) (i - |X \ D|)`. -/
lemma claim84_outer_carrier_count
    {α : Type*} [DecidableEq α]
    (U D X : Finset α) (hXU : X ⊆ U)
    (i : ℕ) (hRi : (X \ D).card ≤ i) :
    (((U \ D).powersetCard i).filter (fun S => X ⊆ S ∪ D)).card =
      ((U \ D).card - (X \ D).card).choose (i - (X \ D).card) := by
  have hRD : X \ D ⊆ U \ D := by
    intro x hx
    exact Finset.mem_sdiff.mpr
      ⟨hXU (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
  have hfilter :
      ((U \ D).powersetCard i).filter (fun S => X ⊆ S ∪ D) =
        ((U \ D).powersetCard i).filter (fun S => X \ D ⊆ S) := by
    ext S
    constructor
    · intro hS
      have hS' := (Finset.mem_filter.mp hS).2
      apply Finset.mem_filter.mpr
      refine ⟨(Finset.mem_filter.mp hS).1, ?_⟩
      intro x hx
      have hxX : x ∈ X := (Finset.mem_sdiff.mp hx).1
      have hxD : x ∉ D := (Finset.mem_sdiff.mp hx).2
      have hxunion : x ∈ S ∪ D := hS' hxX
      rcases Finset.mem_union.mp hxunion with hxS | hxD'
      · exact hxS
      · exact (hxD hxD').elim
    · intro hS
      have hS' := (Finset.mem_filter.mp hS).2
      apply Finset.mem_filter.mpr
      refine ⟨(Finset.mem_filter.mp hS).1, ?_⟩
      intro x hxX
      by_cases hxD : x ∈ D
      · exact Finset.mem_union.mpr (Or.inr hxD)
      · exact Finset.mem_union.mpr
          (Or.inl (hS' (Finset.mem_sdiff.mpr ⟨hxX, hxD⟩)))
  rw [hfilter]
  exact Finset.card_filter_powersetCard_subset (X \ D) (U \ D) i hRD hRi

/-- When `S` is an `i`-subset disjoint from `D`, the second stage of the distribution in
Claim 8.4 draws from `choose (i + |D|) k` subsets, independently of `S`. -/
lemma claim84_inner_carrier_card
    {α : Type*} [DecidableEq α]
    (D S : Finset α) (i k : ℕ) (hS : S.card = i)
    (hSD : Disjoint S D) :
    ((S ∪ D).powersetCard k).card = (i + D.card).choose k := by
  rw [Finset.card_powersetCard, Finset.card_union_of_disjoint hSD, hS]

/-- The probability of an event under the two-stage distribution is the average over the
first-stage set `S` of its probability under the uniform distribution on `k`-subsets of
`S ∪ D`. -/
lemma claim84_two_stage_eventProb_eq_avg
    {α : Type*} [DecidableEq α]
    (U D : Finset α) (i k : ℕ)
    (houter : i ≤ (U \ D).card)
    (hinner : k ≤ i + D.card)
    (bad : Finset α → Prop) :
    Probability.eventProb
        (fun z : Sigma (fun S : (U \ D).powersetCard i =>
          (S.1 ∪ D).powersetCard k) => bad z.2.1) =
      Probability.avg (fun S : (U \ D).powersetCard i =>
        Probability.eventProb (fun X : (S.1 ∪ D).powersetCard k => bad X.1)) := by
  classical
  let outer := (U \ D).powersetCard i
  let inner : outer → Type _ :=
    fun S => (S.1 ∪ D).powersetCard k
  have houterpos : 0 < Fintype.card outer := by
    dsimp [outer]
    rw [Fintype.card_coe, Finset.card_powersetCard]
    exact Nat.choose_pos houter
  have houterNonempty : Nonempty outer := Fintype.card_pos_iff.mp houterpos
  have hinnercard : ∀ S : outer,
      Fintype.card (inner S) = (i + D.card).choose k := by
    intro S
    dsimp [inner]
    rw [Fintype.card_coe]
    apply claim84_inner_carrier_card D S.1 i k
    · exact (Finset.mem_powersetCard.mp S.2).2
    · rw [Finset.disjoint_left]
      intro x hxS hxD
      exact (Finset.mem_sdiff.mp
        ((Finset.mem_powersetCard.mp S.2).1 hxS)).2 hxD
  have hinnerpos : 0 < (i + D.card).choose k := Nat.choose_pos hinner
  have hinnerNonempty : ∀ S : outer, Nonempty (inner S) := fun S =>
    Fintype.card_pos_iff.mp (by rw [hinnercard S]; exact hinnerpos)
  exact @Probability.avg_sigma_eq_avg_avg_of_card_eq outer _ houterNonempty inner _
    ((i + D.card).choose k) hinnercard hinnerpos
    (fun S X => if bad X.1 then (1 : ℝ) else 0)

/-- Conditioned on `X ∩ D = D'`, the two-stage distribution is uniform on the `k`-subsets `X`
of `U` with `X ∩ D = D'`.

For fixed `X`, the first-stage sets `S` that can produce `X` are those containing `X \ D`, and
their number (`claim84_outer_carrier_count`) does not depend on `X` within the stratum. -/
lemma claim84_stratum_conditional_uniform
    {α : Type*} [DecidableEq α]
    (U D D' : Finset α) (hDU : D ⊆ U)
    (i k : ℕ)
    (houter : i ≤ (U \ D).card)
    (hres : k - D'.card ≤ i)
    (bad : Finset α → Prop) :
    Probability.eventProb
        (fun z : {z : Sigma (fun S : (U \ D).powersetCard i =>
          (S.1 ∪ D).powersetCard k) // z.2.1 ∩ D = D'} =>
            bad z.1.2.1) =
      Probability.eventProb
        (fun X : {X : U.powersetCard k // X.1 ∩ D = D'} => bad X.1) := by
  classical
  let outer := (U \ D).powersetCard i
  let inner : outer → Type _ :=
    fun S => (S.1 ∪ D).powersetCard k
  let Ω := {z : Sigma inner // z.2.1 ∩ D = D'}
  let β := {X : U.powersetCard k // X.1 ∩ D = D'}
  let f : Ω → β := fun z => by
    have hSsub : z.1.1.1 ⊆ U \ D :=
      (Finset.mem_powersetCard.mp z.1.1.2).1
    have hXmem := Finset.mem_powersetCard.mp z.1.2.2
    have hXsub : z.1.2.1 ⊆ z.1.1.1 ∪ D := hXmem.1
    have hXU : z.1.2.1 ⊆ U := by
      intro x hx
      rcases Finset.mem_union.mp (hXsub hx) with hxS | hxD
      · exact (Finset.mem_sdiff.mp (hSsub hxS)).1
      · exact hDU hxD
    have hXUmem : z.1.2.1 ∈ U.powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨hXU, hXmem.2⟩
    exact ⟨⟨z.1.2.1, hXUmem⟩, z.2⟩
  have hXdiffcard :
      ∀ X : β, (X.1.1 \ D).card = k - D'.card := by
    intro X
    have hXcard : X.1.1.card = k :=
      (Finset.mem_powersetCard.mp X.1.2).2
    have hinter : (D ∩ X.1.1).card = D'.card := by
      rw [Finset.inter_comm, X.2]
    rw [Finset.card_sdiff, hXcard, hinter]
  have hfiber :
      ∀ X : β,
        Fintype.card {z : Ω // f z = X} =
          ((U \ D).card - (k - D'.card)).choose (i - (k - D'.card)) := by
    intro X
    let carriers :=
      ((U \ D).powersetCard i).filter (fun S => X.1.1 ⊆ S ∪ D)
    let C := carriers
    let e : {z : Ω // f z = X} ≃ C :=
      { toFun := fun z =>
          ⟨z.1.1.1, by
            apply Finset.mem_filter.mpr
            constructor
            · exact z.1.1.1.2
            · have hEq : z.1.1.2.1 = X.1.1 := by
                simpa [f] using congrArg (fun Y : β => Y.1.1) z.2
              simpa [hEq] using
                (Finset.mem_powersetCard.mp z.1.1.2.2).1⟩
        invFun := fun S =>
          let Souter : outer := ⟨S.1, (Finset.mem_filter.mp S.2).1⟩
          let hXmem : X.1.1 ∈ (S.1 ∪ D).powersetCard k :=
            Finset.mem_powersetCard.mpr
              ⟨(Finset.mem_filter.mp S.2).2,
                (Finset.mem_powersetCard.mp X.1.2).2⟩
          let z0 : Sigma inner :=
            Sigma.mk Souter ⟨X.1.1, hXmem⟩
          ⟨⟨z0, X.2⟩, by
            apply Subtype.ext
            apply Subtype.ext
            rfl⟩
        left_inv := by
          rintro ⟨⟨⟨S, X0⟩, hΩ⟩, hzx⟩
          cases hzx
          rfl
        right_inv := by
          intro S
          apply Subtype.ext
          rfl }
    rw [Fintype.card_congr e]
    change Fintype.card C =
      ((U \ D).card - (k - D'.card)).choose (i - (k - D'.card))
    change Fintype.card carriers = _
    rw [Fintype.card_coe]
    have hcount := claim84_outer_carrier_count U D X.1.1
      (Finset.mem_powersetCard.mp X.1.2).1 i
      (by rw [hXdiffcard X]; exact hres)
    rw [hXdiffcard X] at hcount
    simpa [carriers] using hcount
  have harg :
      i - (k - D'.card) ≤ (U \ D).card - (k - D'.card) := by
    omega
  have hpush :=
    Probability.eventProb_comp_eq_of_fiber_card_const_pos
      (Ω := Ω) (β := β) f (fun X : β => bad X.1)
      (Nat.choose_pos harg) hfiber
  simpa [Ω, β, f, inner] using hpush

/-- On a stratum `{X : X ∩ D = D'}` with `D' ⊆ D`, the uniform probability of an event is at
most `3^(2d)` times its uniform probability on all `k`-subsets of `U`.

Restricting to the stratum can only decrease the number of favourable sets, and
`claim84_stratum_total_card_lower` bounds the size of the stratum from below. -/
lemma claim84_uniform_stratum_eventProb_le
    {α : Type*} [DecidableEq α]
    (U D D' : Finset α) (k d : ℕ)
    (hDU : D ⊆ U) (hD'D : D' ⊆ D)
    (hU : U.card = 2 * k) (hD : D.card = 2 * d)
    (hdk : 4 * d ≤ k) (hD'k : D'.card ≤ k)
    (houter : k - D'.card ≤ (U \ D).card)
    (bad : Finset α → Prop) :
    Probability.eventProb
        (fun X : {X : U.powersetCard k // X.1 ∩ D = D'} => bad X.1) ≤
      (3 : ℝ) ^ (2 * d) *
        Probability.eventProb (fun X : U.powersetCard k => bad X.1) := by
  classical
  have hstrcard :
      Fintype.card {X : U.powersetCard k // X.1 ∩ D = D'} =
        ((U.powersetCard k).filter (fun X => X ∩ D = D')).card := by
    rw [Fintype.card_subtype]
    apply Finset.card_bij (i := fun X _ => X.1)
    · intro X hX
      have hXmem := Finset.mem_filter.mp hX
      exact Finset.mem_filter.mpr ⟨X.2, hXmem.2⟩
    · intro X₁ hX₁ X₂ hX₂ hEq
      exact Subtype.ext hEq
    · intro Y hY
      have hYmem := Finset.mem_filter.mp hY
      refine ⟨⟨Y, hYmem.1⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hYmem.2⟩
      · rfl
  let Str := {X : U.powersetCard k // X.1 ∩ D = D'}
  let BadStr := {X : Str // bad X.1.1}
  let BadAll := {X : U.powersetCard k // bad X.1}
  have hbadcard : Fintype.card BadStr ≤ Fintype.card BadAll := by
    let eBad : BadStr ≃ {X : BadAll // X.1.1 ∩ D = D'} :=
      { toFun := fun X => ⟨⟨X.1.1, X.2⟩, X.1.2⟩
        invFun := fun X => ⟨⟨X.1.1, X.2⟩, X.1.2⟩
        left_inv := by
          intro X
          rfl
        right_inv := by
          intro X
          rfl }
    rw [Fintype.card_congr eBad]
    exact Fintype.card_subtype_le _
  have hdenNat :
      Fintype.card (U.powersetCard k) ≤
        3 ^ (2 * d) * Fintype.card Str := by
    rw [Fintype.card_coe, Finset.card_powersetCard, hstrcard]
    exact claim84_stratum_total_card_lower U D D' hDU hD'D k d hU hD hdk hD'k
  have hstrpos : 0 < Fintype.card Str := by
    rw [hstrcard, claim84_stratum_card U D D' hDU hD'D k hD'k]
    exact Nat.choose_pos houter
  have hallpos : 0 < Fintype.card (U.powersetCard k) := by
    rw [Fintype.card_coe, Finset.card_powersetCard]
    exact Nat.choose_pos (by omega)
  have hbadcardR :
      (Fintype.card BadStr : ℝ) ≤ Fintype.card BadAll := by
    exact_mod_cast hbadcard
  have hdenR :
      (Fintype.card (U.powersetCard k) : ℝ) ≤
        (3 : ℝ) ^ (2 * d) * Fintype.card Str := by
    exact_mod_cast hdenNat
  have hbadstr_def :
      Fintype.card BadStr =
        ((Finset.univ : Finset Str).filter
          (fun X : Str => bad X.1.1)).card := by
    rw [Fintype.card_subtype]
  have hbadall_def :
      Fintype.card BadAll =
        ((Finset.univ : Finset (U.powersetCard k)).filter
          (fun X : U.powersetCard k => bad X.1)).card := by
    rw [Fintype.card_subtype]
  have hstrprob :
      Probability.eventProb
          (fun X : Str => bad X.1.1) =
        (Fintype.card BadStr : ℝ) / Fintype.card Str := by
    rw [Probability.eventProb_eq_filter_card_div, ← hbadstr_def]
  have hallprob :
      Probability.eventProb (fun X : U.powersetCard k => bad X.1) =
        (Fintype.card BadAll : ℝ) / Fintype.card (U.powersetCard k) := by
    rw [Probability.eventProb_eq_filter_card_div, ← hbadall_def]
  rw [hstrprob, hallprob]
  have hstrposR : (0 : ℝ) < Fintype.card Str := by
    exact_mod_cast hstrpos
  have hallposR : (0 : ℝ) < Fintype.card (U.powersetCard k) := by
    exact_mod_cast hallpos
  have hbadnonneg : (0 : ℝ) ≤ Fintype.card BadAll := by positivity
  have hbadfrac :
      (Fintype.card BadStr : ℝ) / Fintype.card Str ≤
        (Fintype.card BadAll : ℝ) / Fintype.card Str := by
    exact div_le_div_of_nonneg_right hbadcardR (le_of_lt hstrposR)
  have hdenfrac :
      (Fintype.card BadAll : ℝ) / Fintype.card Str ≤
        (3 : ℝ) ^ (2 * d) *
          ((Fintype.card BadAll : ℝ) / Fintype.card (U.powersetCard k)) := by
    have hmul := mul_le_mul_of_nonneg_left hdenR
      (div_nonneg hbadnonneg (le_of_lt hallposR))
    have hcancel :
        (Fintype.card BadAll : ℝ) =
          (Fintype.card BadAll : ℝ) /
            Fintype.card (U.powersetCard k) *
            Fintype.card (U.powersetCard k) := by
      field_simp
    apply (div_le_iff₀ hstrposR).2
    calc
      (Fintype.card BadAll : ℝ) =
          (Fintype.card BadAll : ℝ) /
            Fintype.card (U.powersetCard k) *
            Fintype.card (U.powersetCard k) := hcancel
      _ ≤ (Fintype.card BadAll : ℝ) /
            Fintype.card (U.powersetCard k) *
            ((3 : ℝ) ^ (2 * d) * Fintype.card Str) := hmul
      _ = (3 : ℝ) ^ (2 * d) *
          ((Fintype.card BadAll : ℝ) /
            Fintype.card (U.powersetCard k)) *
            Fintype.card Str := by ring
  exact hbadfrac.trans hdenfrac

/-- Claim 8.4 of TR26-152: for `D ⊆ U`, `|U| = 2k`, `|D| = 2d`, `4d ≤ k`, `i ≤ |U \ D|` and
`k ≤ i + |D|`, every event has probability under the two-stage distribution at most `9^d` times
its probability under the uniform distribution on `k`-subsets of `U`.

The proof averages over the first-stage set, then partitions by `D' = X ∩ D`. Conditional
uniformity (`claim84_stratum_conditional_uniform`) identifies each part with the corresponding
uniform stratum, and the two `3^(2d)` bounds above control the size of the stratum and the
probability of the event on it. -/
lemma claim84_two_stage_eventProb_le
    {α : Type*} [DecidableEq α]
    (U D : Finset α) (i k d : ℕ)
    (hDU : D ⊆ U)
    (hU : U.card = 2 * k)
    (hD : D.card = 2 * d)
    (hdk : 4 * d ≤ k)
    (houter : i ≤ (U \ D).card)
    (hinner : k ≤ i + D.card)
    (bad : Finset α → Prop) :
    Probability.eventProb
        (fun z : Sigma (fun S : (U \ D).powersetCard i =>
          (S.1 ∪ D).powersetCard k) => bad z.2.1) ≤
      (9 : ℝ) ^ d *
        Probability.eventProb (fun X : U.powersetCard k => bad X.1) := by
  rw [claim84_two_stage_eventProb_eq_avg U D i k houter hinner bad]
  classical
  let outer := (U \ D).powersetCard i
  let inner : outer → Type _ := fun S => (S.1 ∪ D).powersetCard k
  let Ω := Sigma inner
  let β := D.powerset
  let stratum : Ω → β := fun z =>
    ⟨z.2.1 ∩ D, Finset.mem_powerset.mpr (Finset.inter_subset_right)⟩
  let p : ℝ := Probability.eventProb
    (fun X : U.powersetCard k => bad X.1)
  let δ : ℝ := (3 : ℝ) ^ (2 * d) * p
  have hδ : 0 ≤ δ := by
    dsimp [δ, p]
    exact mul_nonneg (by positivity) (Probability.eventProb_nonneg _)
  have hmain :
      Probability.eventProb (fun z : Ω => bad z.2.1) ≤ δ := by
    refine Probability.eventProb_le_of_fiber_card_bound stratum
      (fun z : Ω => bad z.2.1) hδ ?_
    intro b
    let PairFiber := {z : Ω // stratum z = b}
    let PairStratum := {z : Ω // z.2.1 ∩ D = b.1}
    let PairBad := {z : Ω // stratum z = b ∧ bad z.2.1}
    let PairBadSub := {z : PairFiber // bad z.1.2.1}
    change (Fintype.card PairBad : ℝ) ≤
      δ * (Fintype.card PairFiber : ℝ)
    have hbadEq : Fintype.card PairBad = Fintype.card PairBadSub := by
      let eBad : PairBad ≃ PairBadSub :=
        { toFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
          invFun := fun z => ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
          left_inv := by
            intro z
            rfl
          right_inv := by
            intro z
            rfl }
      exact Fintype.card_congr eBad
    by_cases hzero : Fintype.card PairFiber = 0
    · have hEmpty : IsEmpty PairFiber := Fintype.card_eq_zero_iff.mp hzero
      have hbadsubzero : Fintype.card PairBadSub = 0 := by
        apply Fintype.card_eq_zero_iff.mpr
        exact ⟨fun z => hEmpty.false z.1⟩
      rw [hbadEq, hbadsubzero]
      simp
    · have hpos : 0 < Fintype.card PairFiber := Nat.pos_of_ne_zero hzero
      have hnonempty : Nonempty PairFiber := Fintype.card_pos_iff.mp hpos
      let z : PairFiber := Classical.choice hnonempty
      have hz : stratum z.1 = b := z.2
      have hEq : z.1.2.1 ∩ D = b.1 := by
        simpa [stratum] using congrArg Subtype.val hz
      have hXcard : z.1.2.1.card = k :=
        (Finset.mem_powersetCard.mp z.1.2.2).2
      have hbsub : b.1 ⊆ D := Finset.mem_powerset.mp b.2
      have hbcard : b.1.card ≤ k := by
        calc
          b.1.card = (z.1.2.1 ∩ D).card := by rw [hEq]
          _ ≤ z.1.2.1.card := Finset.card_le_card Finset.inter_subset_left
          _ = k := hXcard
      have hXsub : z.1.2.1 ⊆ z.1.1.1 ∪ D :=
        (Finset.mem_powersetCard.mp z.1.2.2).1
      have hRsub : z.1.2.1 \ D ⊆ z.1.1.1 := by
        intro x hx
        have hxX := (Finset.mem_sdiff.mp hx).1
        have hxD := (Finset.mem_sdiff.mp hx).2
        rcases Finset.mem_union.mp (hXsub hxX) with hxS | hxD'
        · exact hxS
        · exact (hxD hxD').elim
      have hRcard : (z.1.2.1 \ D).card ≤ i := by
        calc
          (z.1.2.1 \ D).card ≤ z.1.1.1.card :=
            Finset.card_le_card hRsub
          _ = i := (Finset.mem_powersetCard.mp z.1.1.2).2
      have hXdiffcard : (z.1.2.1 \ D).card = k - b.1.card := by
        rw [Finset.card_sdiff, hXcard]
        have hinter : (D ∩ z.1.2.1).card = b.1.card := by
          rw [Finset.inter_comm, hEq]
        rw [hinter]
      rw [hXdiffcard] at hRcard
      have hres : k - b.1.card ≤ i := hRcard
      have houter' : k - b.1.card ≤ (U \ D).card := hres.trans houter
      have hunif :=
        claim84_uniform_stratum_eventProb_le U D b.1 k d hDU hbsub
          hU hD hdk hbcard houter' bad
      let ePair : PairFiber ≃ PairStratum :=
        { toFun := fun z => ⟨z.1, congrArg Subtype.val z.2⟩
          invFun := fun z =>
            ⟨z.1, by
              apply Subtype.ext
              exact z.2⟩
          left_inv := by
            intro z
            rfl
          right_inv := by
            intro z
            rfl }
      have hpairprob :
          Probability.eventProb (fun z : PairFiber => bad z.1.2.1) =
            Probability.eventProb (fun z : PairStratum => bad z.1.2.1) := by
        apply Probability.eventProb_equiv ePair
        intro z
        rfl
      have hcond :=
        claim84_stratum_conditional_uniform U D b.1 hDU i k houter hres bad
      have hcond' :
          Probability.eventProb (fun z : PairStratum => bad z.1.2.1) ≤
            Probability.eventProb
              (fun X : {X : U.powersetCard k // X.1 ∩ D = b.1} =>
                bad X.1) := by
        have hcond'' :
            Probability.eventProb (fun z : PairStratum => bad z.1.2.1) =
              Probability.eventProb
                (fun X : {X : U.powersetCard k // X.1 ∩ D = b.1} =>
                  bad X.1) := by
          simpa [PairStratum, Ω, inner] using hcond
        exact hcond''.le
      have hcondBound :
          Probability.eventProb (fun z : PairStratum => bad z.1.2.1) ≤ δ := by
        calc
          _ ≤ Probability.eventProb
              (fun X : {X : U.powersetCard k // X.1 ∩ D = b.1} =>
                bad X.1) := hcond'
          _ ≤ (3 : ℝ) ^ (2 * d) * p := hunif
          _ = δ := by rfl
      have hpaircard :
          Probability.eventProb (fun z : PairFiber => bad z.1.2.1) =
            (Fintype.card PairBadSub : ℝ) / Fintype.card PairFiber := by
        have hdef :
            Fintype.card PairBadSub =
              ((Finset.univ : Finset PairFiber).filter
                (fun z : PairFiber => bad z.1.2.1)).card := by
          rw [Fintype.card_subtype]
        rw [Probability.eventProb_eq_filter_card_div, ← hdef]
      have hratio :
          (Fintype.card PairBadSub : ℝ) / Fintype.card PairFiber ≤ δ := by
        calc
          _ = Probability.eventProb (fun z : PairFiber => bad z.1.2.1) :=
            hpaircard.symm
          _ = Probability.eventProb (fun z : PairStratum => bad z.1.2.1) :=
            hpairprob
          _ ≤ δ := hcondBound
      have hposR : (0 : ℝ) < Fintype.card PairFiber := by
        exact_mod_cast hpos
      have hraw :
          (Fintype.card PairBadSub : ℝ) ≤
            δ * (Fintype.card PairFiber : ℝ) :=
        (div_le_iff₀ hposR).mp hratio
      rw [hbadEq]
      exact hraw
  have hmain' :
      Probability.eventProb
          (fun z : Sigma (fun S : (U \ D).powersetCard i =>
            (S.1 ∪ D).powersetCard k) => bad z.2.1) ≤ δ := by
    simpa [Ω, inner] using hmain
  have htwo := claim84_two_stage_eventProb_eq_avg U D i k houter hinner bad
  rw [htwo] at hmain'
  have hpow : (3 : ℝ) ^ (2 * d) = 9 ^ d := by
    rw [pow_mul]
    norm_num
  calc
    _ ≤ δ := hmain'
    _ = (9 : ℝ) ^ d * p := by
      dsimp [δ]
      rw [hpow]
    _ = (9 : ℝ) ^ d *
        Probability.eventProb (fun X : U.powersetCard k => bad X.1) := by
      rfl

end
end Slice.LowDegreeTest
