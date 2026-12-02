import Mathlib.Tactic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Basic
import Slice.Basic
import Probability.Average.Basic
import Slice.Probability
import Probability.Average.OnFinset
open Finset

/-!
# Plurality decoding for the one-coordinate agreement test on the slice

A local ensemble `f : Slice n r → Fin n → Label` assigns to every `r`-subset `S` of `Fin n` a
labeling of all coordinates. This file proves that plurality decoding turns high agreement of
`f` into a global labeling `g : Fin n → Label` that is close to `f S` on a typical `S`.

## Test distribution

For a coordinate `i : Fin n`, sample `S, T : Slice n r` independently and uniformly among the
`r`-subsets containing `i`, and accept if `f S i = f T i`. The acceptance probability is
`coordAgree f i`, and `agr1 f` is its average over `i`. This is the slice analogue of the
one-coordinate direct-product test; the two views are independent conditionally on containing `i`.

## Main result

`expected_setError_plurality_le_one_minus_agr1`: for `0 < r ≤ n`, the plurality-decoded
labeling `g = pluralityDecode f` satisfies `E_S[setError f g S] ≤ 1 - agr1 f`, where
`setError f g S` is the fraction of `i ∈ S` with `f S i ≠ g i`. So average agreement `≥ 1 - ε`
gives expected per-set disagreement `≤ ε`.

The proof writes `coordAgree f i = ∑_a p_a²` for the marginals `p_a` of `f · i`
(`coordAgree_eq_sum_sq_marginal`), uses `1 - p_max ≤ 1 - ∑_a p_a²`, and double counts the
incidences `i ∈ S` (`avg_coordError_eq_avg_setError`). The constant is `ε`, not `ε/2`.
-/

namespace Slice
section
open Probability

open BigOperators Real
open scoped BigOperators

noncomputable section

section

variable {n r : ℕ} {Label : Type*}
variable [Fintype Label] [DecidableEq Label] [Nonempty Label]

/-! ## Conditioning on `i ∈ S` -/

/-- The finset of `r`-slices containing a given coordinate `i`. -/
def _root_.Slice.UniqueTester.slicesContaining (n r : ℕ) (i : Fin n) : Finset (Slice n r) :=
  (Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1)
open Slice.UniqueTester

@[simp] lemma _root_.Slice.UniqueTester.mem_slicesContaining {i : Fin n} {S : Slice n r} :
    S ∈ slicesContaining n r i ↔ i ∈ S.1 := by
  simp [slicesContaining]

/-- For `0 < r ≤ n`, some `r`-subset contains the coordinate `i`. -/
lemma _root_.Slice.UniqueTester.slicesContaining_nonempty (hr : 0 < r) (hrn : r ≤ n) (i : Fin n) :
    (slicesContaining n r i).Nonempty := by
  classical
  -- Start from the canonical slice `{0,1,...,r-1}` (embedded into `Fin n`),
  -- then swap coordinate `0` with `i` to force membership of `i`.
  have hn_pos : 0 < n := lt_of_lt_of_le hr hrn
  let i0n : Fin n := ⟨0, hn_pos⟩
  let i0r : Fin r := ⟨0, hr⟩
  let base : Finset (Fin n) := (Finset.univ : Finset (Fin r)).image (Fin.castLE hrn)
  have hbase_card : base.card = r := by
    classical
    simp [base, Finset.card_image_of_injective, Fin.castLE_injective]
  have h0_mem_base : i0n ∈ base := by
    classical
    have : i0r ∈ (Finset.univ : Finset (Fin r)) := by simp [i0r]
    simpa [base, i0n, i0r] using Finset.mem_image_of_mem (Fin.castLE hrn) this
  let σ : Equiv.Perm (Fin n) := Equiv.swap i0n i
  let S0 : Slice n r := ⟨base.image σ, by
    classical
    simpa [base, σ, hbase_card] using
      (Finset.card_image_of_injective base σ.injective)⟩
  have hi_mem : i ∈ (S0 : Finset (Fin n)) := by
    classical
    -- since `σ i0n = i` and `i0n ∈ base`, we get `i ∈ image σ base`
    have hσ : σ i0n = i := by simp [σ]
    have hmem : σ i0n ∈ base.image σ := Finset.mem_image_of_mem σ h0_mem_base
    have : i ∈ base.image σ := by simpa [hσ] using hmem
    simpa [S0] using this
  refine ⟨S0, ?_⟩
  simp [slicesContaining, hi_mem]

lemma _root_.Slice.UniqueTester.slicesContaining_card_ne_zero (hr : 0 < r) (hrn : r ≤ n) (i : Fin n) :
    (slicesContaining n r i).card ≠ 0 := by
  classical
  exact Nat.ne_of_gt (Finset.card_pos.mpr (slicesContaining_nonempty (n := n) (r := r) hr hrn i))


/-! ## Local ensemble, marginals, and the coordinate agreement test -/

/-- A local ensemble on the slice: each queried set `S` returns a labeling on coordinates. -/
abbrev _root_.Slice.UniqueTester.LocalEnsemble (n r : ℕ) (Label : Type*) : Type _ :=
  Slice n r → Fin n → Label

/-- The marginal distribution of `f` at coordinate `i`, under a uniform random slice containing
`i`. -/
def _root_.Slice.UniqueTester.marginal (f : LocalEnsemble n r Label) (i : Fin n) (a : Label) : ℝ :=
  avgOn (slicesContaining n r i) (fun S => if f S i = a then (1 : ℝ) else 0)

/-- Agreement probability at coordinate `i` under two *independent* conditional samples. -/
def _root_.Slice.UniqueTester.coordAgree (f : LocalEnsemble n r Label) (i : Fin n) : ℝ :=
  avgOn ((slicesContaining n r i).product (slicesContaining n r i))
    (fun ST => if f ST.1 i = f ST.2 i then (1 : ℝ) else 0)

/-- Average one-coordinate agreement over `i : Fin n`. -/
def _root_.Slice.UniqueTester.agr1 (f : LocalEnsemble n r Label) : ℝ :=
  avg (fun i : Fin n => coordAgree (n := n) (r := r) f i)

/-! ## Plurality decoder -/

/-- Plurality decoder at each coordinate `i`: pick `a` maximizing `marginal f i a`. -/
noncomputable def _root_.Slice.UniqueTester.pluralityDecode (f : LocalEnsemble n r Label) : Fin n → Label :=
  fun i =>
    Classical.choose <|
      Finset.exists_max_image
        (s := (Finset.univ : Finset Label))
        (f := fun a => marginal (n := n) (r := r) f i a)
        (by simp)

lemma _root_.Slice.UniqueTester.marginal_le_marginal_pluralityDecode
    (f : LocalEnsemble n r Label) (i : Fin n) (a : Label) :
    marginal (n := n) (r := r) f i a
      ≤ marginal (n := n) (r := r) f i (pluralityDecode (n := n) (r := r) f i) := by
  classical
  obtain ⟨_ha_mem, hmax⟩ :=
    Classical.choose_spec <|
      Finset.exists_max_image
        (s := (Finset.univ : Finset Label))
        (f := fun a => marginal (n := n) (r := r) f i a)
        (by simp)
  have ha : a ∈ (Finset.univ : Finset Label) := by simp
  exact hmax a ha

/-! ## The marginals sum to one -/

omit [Nonempty Label] in
/-- For `0 < r ≤ n`, the marginals `marginal f i a` sum to `1` over `a`. -/
lemma _root_.Slice.UniqueTester.sum_marginal_eq_one
    (hr : 0 < r) (hrn : r ≤ n)
    (f : LocalEnsemble n r Label) (i : Fin n) :
    (∑ a : Label, marginal (n := n) (r := r) f i a) = 1 := by
  classical
  -- Unfold the marginal, then swap sums. The inner sum over `a` is identically 1.
  let s : Finset (Slice n r) := slicesContaining n r i
  have hs : s.card ≠ 0 := slicesContaining_card_ne_zero (n := n) (r := r) hr hrn i
  have h_inner : ∀ S : Slice n r,
      (∑ a : Label, (if f S i = a then (1 : ℝ) else 0)) = 1 := by
    intro S
    -- convert the sum to a filter cardinality and simplify
    have :
        (∑ a : Label, (if f S i = a then (1 : ℝ) else 0))
          = (Finset.card ((Finset.univ : Finset Label).filter (fun a => f S i = a)) : ℝ) := by
      simpa using
        (Finset.sum_boole (s := (Finset.univ : Finset Label)) (p := fun a : Label => f S i = a))
    -- the filter is `{f S i}`
    have hfilter :
        (Finset.univ.filter (fun a : Label => f S i = a)) = ({f S i} : Finset Label) := by
      ext a
      by_cases h : f S i = a <;> simp [h, eq_comm]
    simp [this, hfilter]
  -- Express each marginal as `sum/card`.
  have hmarg : ∀ a : Label,
      marginal (n := n) (r := r) f i a
        = (s.sum (fun S => if f S i = a then (1 : ℝ) else 0)) / (s.card : ℝ) := by
    intro a
    dsimp [marginal, s]
    simp [avgOn_eq_sum_div (s := slicesContaining n r i)
      (f := fun S => if f S i = a then (1 : ℝ) else 0) hs]
  have hs' : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs
  calc
    (∑ a : Label, marginal (n := n) (r := r) f i a)
        = (∑ a : Label, s.sum (fun S => if f S i = a then (1 : ℝ) else 0)) / (s.card : ℝ) := by
            simp [hmarg, div_eq_mul_inv, Finset.sum_mul]
    _ = (s.sum (fun S => ∑ a : Label, (if f S i = a then (1 : ℝ) else 0))) / (s.card : ℝ) := by
            -- exchange the sums over labels and sets
            have hswap :
                (∑ a : Label, s.sum (fun S => if f S i = a then (1 : ℝ) else 0))
                  =
                s.sum (fun S => ∑ a : Label, (if f S i = a then (1 : ℝ) else 0)) := by
              simpa using
                (Finset.sum_comm (s := (Finset.univ : Finset Label)) (t := s)
                  (f := fun a S => (if f S i = a then (1 : ℝ) else 0)))
            exact congrArg (fun x => x / (s.card : ℝ)) hswap
    _ = (s.sum (fun _S => (1 : ℝ))) / (s.card : ℝ) := by
            apply congrArg (fun x => x / (s.card : ℝ))
            apply Finset.sum_congr rfl
            intro S _hS
            simp
    _ = 1 := by
            simp [hs']

/-! ## Agreement as a collision probability -/

omit [Nonempty Label] in
/-- For `0 < r ≤ n`, the agreement probability at `i` is the collision probability of the
marginals: `coordAgree f i = ∑_a (marginal f i a)²`. -/
lemma _root_.Slice.UniqueTester.coordAgree_eq_sum_sq_marginal
    (hr : 0 < r) (hrn : r ≤ n)
    (f : LocalEnsemble n r Label) (i : Fin n) :
    coordAgree (n := n) (r := r) f i
      = ∑ a : Label, (marginal (n := n) (r := r) f i a) ^ 2 := by
  classical
  let s : Finset (Slice n r) := slicesContaining n r i
  have hs : s.card ≠ 0 := slicesContaining_card_ne_zero (n := n) (r := r) hr hrn i
  let sp : Finset (Slice n r × Slice n r) := s.product s
  have hsp : sp.card ≠ 0 := by
    simp [sp, Finset.card_product, hs]
  have hsp' : (sp.card : ℝ) ≠ 0 := by exact_mod_cast hsp

  -- A pointwise identity: equality indicator equals sum over labels of product indicators.
  have hEqSum :
      ∀ x y : Label,
        (if x = y then (1 : ℝ) else 0)
          =
        ∑ a : Label,
          (if x = a then (1 : ℝ) else 0) * (if y = a then (1 : ℝ) else 0) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      -- Only the term `a = x` contributes.
      have hfilter :
          (Finset.univ.filter (fun a : Label => x = a)) = ({x} : Finset Label) := by
        ext a
        by_cases hxa : x = a <;> simp [hxa, eq_comm]
      have hsum :
          (∑ a : Label, (if x = a then (1 : ℝ) else 0) * (if x = a then (1 : ℝ) else 0))
            = 1 := by
        -- `(if ... then 1 else 0)` is idempotent under multiplication.
        have hsq : ∀ a : Label,
            (if x = a then (1 : ℝ) else 0) * (if x = a then (1 : ℝ) else 0)
              =
            (if x = a then (1 : ℝ) else 0) := by
          intro a; by_cases hxa : x = a <;> simp [hxa]
        have :
            (∑ a : Label, (if x = a then (1 : ℝ) else 0))
              =
            (Finset.card ((Finset.univ : Finset Label).filter (fun a : Label => x = a)) : ℝ) := by
          simpa using
            (Finset.sum_boole (s := (Finset.univ : Finset Label)) (p := fun a : Label => x = a))
        simp [hsq, this, hfilter]
      simp
    · -- If `x ≠ y`, no label can equal both.
      have hterm : ∀ a : Label,
          (if x = a then (1 : ℝ) else 0) * (if y = a then (1 : ℝ) else 0) = 0 := by
        intro a
        by_cases hxa : x = a
        · subst hxa
          have : y ≠ x := by simpa [eq_comm] using hxy
          simp [this]
        · simp [hxa]
      simp [hxy, hterm]

  -- Compute `coordAgree` by linearity on the product space.
  have hsR : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs
  have hspR : (sp.card : ℝ) = (s.card : ℝ) * (s.card : ℝ) := by
    simp [sp, Finset.card_product]

  -- Rewrite the equality indicator pointwise as a sum over labels.
  have hpoint :
      ∀ ST : Slice n r × Slice n r,
        (if f ST.1 i = f ST.2 i then (1 : ℝ) else 0)
          =
        ∑ a : Label,
          (if f ST.1 i = a then (1 : ℝ) else 0) * (if f ST.2 i = a then (1 : ℝ) else 0) := by
    intro ST
    simp

  -- Swap the order of summation between `ST ∈ sp` and `a ∈ Label`.
  have hswap :
      sp.sum (fun ST =>
        ∑ a : Label,
          (if f ST.1 i = a then (1 : ℝ) else 0) * (if f ST.2 i = a then (1 : ℝ) else 0))
        =
      ∑ a : Label,
        sp.sum (fun ST =>
          (if f ST.1 i = a then (1 : ℝ) else 0) * (if f ST.2 i = a then (1 : ℝ) else 0)) := by
    simpa using
      (Finset.sum_comm (s := sp) (t := (Finset.univ : Finset Label))
        (f := fun ST a =>
          (if f ST.1 i = a then (1 : ℝ) else 0) * (if f ST.2 i = a then (1 : ℝ) else 0)))

  -- Evaluate each `a`-summand as a product of single-set sums.
  have hfactor :
      ∀ a : Label,
        sp.sum (fun ST =>
          (if f ST.1 i = a then (1 : ℝ) else 0) * (if f ST.2 i = a then (1 : ℝ) else 0))
          =
        (s.sum (fun S => if f S i = a then (1 : ℝ) else 0)) ^ 2 := by
    intro a
    -- Sum over `sp = s ×ˢ s` factorizes:
    -- `∑_{(S,T)} I(S=a) I(T=a) = (∑_S I(S=a)) * (∑_T I(T=a))`.
    let I : Slice n r → ℝ := fun S => if f S i = a then (1 : ℝ) else 0
    have hspSum :
        sp.sum (fun ST => I ST.1 * I ST.2) = s.sum (fun S => s.sum (fun T => I S * I T)) := by
      simp [sp, Finset.sum_product, I]
    have hmulSum :
        (s.sum I) * (s.sum I) = s.sum (fun S => s.sum (fun T => I S * I T)) := by
      have h :=
        (Finset.sum_mul_sum (s := s) (t := s) (f := I) (g := I))
      simpa [Finset.sum_mul_sum, I] using h
    have hprod :
        sp.sum (fun ST => I ST.1 * I ST.2) = (s.sum I) * (s.sum I) := by
      simpa [hspSum] using hmulSum.symm
    simpa [I, pow_two, mul_assoc, mul_left_comm, mul_comm] using hprod

  -- Normalize by `|sp| = |s|²`
  have hcard_sp : (sp.card : ℝ) = (s.card : ℝ) * (s.card : ℝ) := hspR
  have hcard_sp_ne : (sp.card : ℝ) ≠ 0 := by
    simpa [hcard_sp] using mul_ne_zero hsR hsR
  have hnum :
      sp.sum (fun ST => if f ST.1 i = f ST.2 i then (1 : ℝ) else 0)
        =
      ∑ a : Label, (s.sum (fun S => if f S i = a then (1 : ℝ) else 0)) ^ 2 := by
    calc
      sp.sum (fun ST => if f ST.1 i = f ST.2 i then (1 : ℝ) else 0)
          = sp.sum (fun ST =>
              ∑ a : Label,
                (if f ST.1 i = a then (1 : ℝ) else 0) * (if f ST.2 i = a then (1 : ℝ) else 0)) := by
              refine Finset.sum_congr rfl ?_
              intro ST _hST
              simp
      _ = ∑ a : Label,
            sp.sum (fun ST =>
              (if f ST.1 i = a then (1 : ℝ) else 0) * (if f ST.2 i = a then (1 : ℝ) else 0)) := hswap
      _ = ∑ a : Label, (s.sum (fun S => if f S i = a then (1 : ℝ) else 0)) ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro a _ha
            simpa using hfactor a

  have hcoord :
      coordAgree (n := n) (r := r) f i
        =
      sp.sum (fun ST => if f ST.1 i = f ST.2 i then (1 : ℝ) else 0) / (sp.card : ℝ) := by
    have : coordAgree (n := n) (r := r) f i =
        avgOn sp (fun ST => if f ST.1 i = f ST.2 i then (1 : ℝ) else 0) := by
      simp [coordAgree, sp, s]
    calc
      coordAgree (n := n) (r := r) f i
          = avgOn sp (fun ST => if f ST.1 i = f ST.2 i then (1 : ℝ) else 0) := this
      _ = sp.sum (fun ST => if f ST.1 i = f ST.2 i then (1 : ℝ) else 0) / (sp.card : ℝ) := by
          rw [avgOn_eq_sum_div (s := sp)
            (f := fun ST => if f ST.1 i = f ST.2 i then (1 : ℝ) else 0) hsp]

  have hmarg :
      ∀ a : Label,
        marginal (n := n) (r := r) f i a
          =
        (s.sum (fun S => if f S i = a then (1 : ℝ) else 0)) / (s.card : ℝ) := by
    intro a
    have : marginal (n := n) (r := r) f i a =
        avgOn s (fun S => if f S i = a then (1 : ℝ) else 0) := by
      simp [marginal, s]
    calc
      marginal (n := n) (r := r) f i a
          = avgOn s (fun S => if f S i = a then (1 : ℝ) else 0) := this
      _ = s.sum (fun S => if f S i = a then (1 : ℝ) else 0) / (s.card : ℝ) := by
          rw [avgOn_eq_sum_div (s := s) (f := fun S => if f S i = a then (1 : ℝ) else 0) hs]

  -- Common denominator `|s|²`
  calc
    coordAgree (n := n) (r := r) f i
        = (∑ a : Label, (s.sum (fun S => if f S i = a then (1 : ℝ) else 0)) ^ 2) / (sp.card : ℝ) := by
            simp [hcoord, hnum]
    _ = (∑ a : Label, (s.sum (fun S => if f S i = a then (1 : ℝ) else 0)) ^ 2)
          / ((s.card : ℝ) * (s.card : ℝ)) := by
            simp [hcard_sp]
    _ = ∑ a : Label,
          ((s.sum (fun S => if f S i = a then (1 : ℝ) else 0)) / (s.card : ℝ)) ^ 2 := by
            classical
            simp [div_eq_mul_inv, pow_two, mul_assoc, mul_left_comm, mul_comm, Finset.mul_sum]
    _ = ∑ a : Label, (marginal (n := n) (r := r) f i a) ^ 2 := by
            classical
            simp [hmarg]

/-! ## Plurality bound: decoding error ≤ coordinate disagreement -/

omit [Fintype Label] [Nonempty Label] in
lemma _root_.Slice.UniqueTester.marginal_nonneg
    (f : LocalEnsemble n r Label) (i : Fin n) (a : Label) :
    0 ≤ marginal (n := n) (r := r) f i a := by
  classical
  dsimp [marginal]
  refine avgOn_nonneg_of_nonneg (s := slicesContaining n r i)
    (f := fun S => if f S i = a then (1 : ℝ) else 0) ?_
  intro S _hS
  by_cases h : f S i = a <;> simp [h]

/-- For `0 < r ≤ n`, the plurality decoding error at `i` is at most the disagreement probability:
`1 - marginal f i (pluralityDecode f i) ≤ 1 - coordAgree f i`. -/
lemma _root_.Slice.UniqueTester.plurality_error_le_coordDisagree
    (hr : 0 < r) (hrn : r ≤ n)
    (f : LocalEnsemble n r Label) (i : Fin n) :
    1 - marginal (n := n) (r := r) f i (pluralityDecode (n := n) (r := r) f i)
      ≤
    1 - coordAgree (n := n) (r := r) f i := by
  classical
  -- It suffices to show `coordAgree ≤ p_max`, then subtract from `1`.
  have hcoord_le :
      coordAgree (n := n) (r := r) f i
        ≤ marginal (n := n) (r := r) f i (pluralityDecode (n := n) (r := r) f i) := by
    -- `coordAgree = ∑ p_a² ≤ p_max · ∑ p_a = p_max`
    rw [coordAgree_eq_sum_sq_marginal (n := n) (r := r) (Label := Label) hr hrn f i]
    have hsum_one :
        (∑ a : Label, marginal (n := n) (r := r) f i a) = 1 :=
      sum_marginal_eq_one (n := n) (r := r) (Label := Label) hr hrn f i
    -- Pointwise: `p_a^2 ≤ p_a * p_max`.
    have hterm :
        ∀ a : Label,
          (marginal (n := n) (r := r) f i a) ^ 2
            ≤ marginal (n := n) (r := r) f i a
              * marginal (n := n) (r := r) f i (pluralityDecode (n := n) (r := r) f i) := by
      intro a
      have hle :=
        marginal_le_marginal_pluralityDecode (n := n) (r := r) (Label := Label) f i a
      have hnonneg := marginal_nonneg (n := n) (r := r) (Label := Label) f i a
      -- Multiply the inequality `p_a ≤ p_max` by `p_a ≥ 0`.
      have hmul : (marginal (n := n) (r := r) f i a) * (marginal (n := n) (r := r) f i a)
          ≤ (marginal (n := n) (r := r) f i a)
              * marginal (n := n) (r := r) f i (pluralityDecode (n := n) (r := r) f i) :=
        mul_le_mul_of_nonneg_left hle hnonneg
      simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hmul
    have hsum_le :
        (∑ a : Label, (marginal (n := n) (r := r) f i a) ^ 2)
          ≤
        ∑ a : Label,
          marginal (n := n) (r := r) f i a
            * marginal (n := n) (r := r) f i (pluralityDecode (n := n) (r := r) f i) := by
      simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset Label)) (f := fun a =>
        (marginal (n := n) (r := r) f i a) ^ 2)
        (g := fun a =>
          marginal (n := n) (r := r) f i a
            * marginal (n := n) (r := r) f i (pluralityDecode (n := n) (r := r) f i))
        (by
          intro a _ha
          simpa using hterm a))
    -- Pull out `p_max` and use `∑ p_a = 1`.
    have hfactor :
        (∑ a : Label,
            marginal (n := n) (r := r) f i a
              * marginal (n := n) (r := r) f i (pluralityDecode (n := n) (r := r) f i))
          =
        (∑ a : Label, marginal (n := n) (r := r) f i a)
          * marginal (n := n) (r := r) f i (pluralityDecode (n := n) (r := r) f i) := by
      simpa using
        (Finset.sum_mul (s := (Finset.univ : Finset Label))
          (f := fun a : Label => marginal (n := n) (r := r) f i a)
          (marginal (n := n) (r := r) f i (pluralityDecode (n := n) (r := r) f i))).symm
    calc
      (∑ a : Label, (marginal (n := n) (r := r) f i a) ^ 2)
          ≤
        (∑ a : Label,
            marginal (n := n) (r := r) f i a
              * marginal (n := n) (r := r) f i (pluralityDecode (n := n) (r := r) f i)) := hsum_le
      _ = (∑ a : Label, marginal (n := n) (r := r) f i a)
            * marginal (n := n) (r := r) f i (pluralityDecode (n := n) (r := r) f i) := hfactor
      _ = marginal (n := n) (r := r) f i (pluralityDecode (n := n) (r := r) f i) := by
            simp [hsum_one]
  exact sub_le_sub_left hcoord_le 1

/-! ## Averaging: expected decoding error ≤ `1 - agr1` -/

/-- Averaged over coordinates, the plurality decoding error is at most `1 - agr1 f`. -/
lemma _root_.Slice.UniqueTester.expected_set_distance_le_disagree
    (hr : 0 < r) (hrn : r ≤ n)
    (f : LocalEnsemble n r Label) :
    avg (fun i : Fin n =>
      1 - marginal (n := n) (r := r) f i (pluralityDecode (n := n) (r := r) f i))
      ≤
    1 - agr1 (n := n) (r := r) f := by
  classical
  -- Pointwise bound from `plurality_error_le_coordDisagree`
  have hpoint :
      ∀ i : Fin n,
        (1 - marginal (n := n) (r := r) f i (pluralityDecode (n := n) (r := r) f i))
          ≤
        (1 - coordAgree (n := n) (r := r) f i) := by
    intro i
    exact plurality_error_le_coordDisagree (n := n) (r := r) (Label := Label) hr hrn f i
  have havg_le :
      avg (fun i : Fin n =>
        1 - marginal (n := n) (r := r) f i (pluralityDecode (n := n) (r := r) f i))
        ≤
      avg (fun i : Fin n =>
        1 - coordAgree (n := n) (r := r) f i) := by
    unfold Probability.avg
    have hsum :
        (Finset.univ.sum (fun i : Fin n =>
            1 - marginal (n := n) (r := r) f i (pluralityDecode (n := n) (r := r) f i)))
          ≤
        (Finset.univ.sum (fun i : Fin n =>
            1 - coordAgree (n := n) (r := r) f i)) := by
      refine Finset.sum_le_sum ?_
      intro i _hi
      exact hpoint i
    have hcard_nonneg : 0 ≤ (Fintype.card (Fin n) : ℝ) := by exact Nat.cast_nonneg _
    exact div_le_div_of_nonneg_right hsum hcard_nonneg
  -- `avg (1 - coordAgree) = 1 - agr1`
  have havg_one_minus :
      avg (fun i : Fin n => 1 - coordAgree (n := n) (r := r) f i)
        =
      1 - agr1 (n := n) (r := r) f := by
    have hn : (n : ℝ) ≠ 0 := by
      have : 0 < n := lt_of_lt_of_le hr hrn
      exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt this))
    simp [Probability.avg, agr1, div_eq_mul_inv, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_const, Fintype.card_fin]
    field_simp [hn]
  exact le_trans havg_le (by simp [havg_one_minus])

/-! ## From coordinate-conditioned error to per-slice Hamming distance -/

/-- Coordinate-conditioned error for a proposed global labeling `g`. -/
def _root_.Slice.UniqueTester.coordError (f : LocalEnsemble n r Label) (g : Fin n → Label) (i : Fin n) : ℝ :=
  avgOn (slicesContaining n r i) (fun S => if f S i = g i then (0 : ℝ) else 1)

/-- Per-slice relative Hamming distance between `f S` and `g|_S`. -/
def _root_.Slice.UniqueTester.setError (f : LocalEnsemble n r Label) (g : Fin n → Label) (S : Slice n r) : ℝ :=
  avgOn S.1 (fun i => if f S i = g i then (0 : ℝ) else 1)

omit [Fintype Label] [Nonempty Label] in
/-- For `0 < r ≤ n`, the coordinate-conditioned error of `g` at `i` is `1 - marginal f i (g i)`. -/
lemma _root_.Slice.UniqueTester.coordError_eq_one_sub_marginal
    (hr : 0 < r) (hrn : r ≤ n)
    (f : LocalEnsemble n r Label) (g : Fin n → Label) (i : Fin n) :
    coordError (n := n) (r := r) f g i
      =
    1 - marginal (n := n) (r := r) f i (g i) := by
  classical
  let s : Finset (Slice n r) := slicesContaining n r i
  have hs : s.card ≠ 0 := slicesContaining_card_ne_zero (n := n) (r := r) hr hrn i
  have hsR : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs
  -- Unfold both sides to sums over `s`.
  have hmarg :
      marginal (n := n) (r := r) f i (g i)
        =
      (∑ S ∈ s, if f S i = g i then (1 : ℝ) else 0) / (s.card : ℝ) := by
    dsimp [marginal, s]
    simp [avgOn_eq_sum_div (s := slicesContaining n r i)
      (f := fun S => if f S i = g i then (1 : ℝ) else 0) hs]
  have hcoord :
      coordError (n := n) (r := r) f g i
        =
      (∑ S ∈ s, if f S i = g i then (0 : ℝ) else 1) / (s.card : ℝ) := by
    dsimp [coordError, s]
    simp [avgOn_eq_sum_div (s := slicesContaining n r i)
      (f := fun S => if f S i = g i then (0 : ℝ) else 1) hs]
  -- Relate the numerators by the pointwise identity `mismatch = 1 - match`.
  have hnum :
      (∑ S ∈ s, if f S i = g i then (0 : ℝ) else 1)
        =
      (s.card : ℝ) - (∑ S ∈ s, if f S i = g i then (1 : ℝ) else 0) := by
    calc
      (∑ S ∈ s, if f S i = g i then (0 : ℝ) else 1)
          = s.sum (fun S => if f S i = g i then (0 : ℝ) else 1) := by
              simp
      _ = s.sum (fun S => (1 : ℝ) - (if f S i = g i then (1 : ℝ) else 0)) := by
              refine Finset.sum_congr rfl ?_
              intro S _hS
              by_cases h : f S i = g i <;> simp [h]
      _ = (s.sum (fun _S : Slice n r => (1 : ℝ)))
            - (s.sum (fun S : Slice n r => if f S i = g i then (1 : ℝ) else 0)) := by
              simp
      _ = (s.card : ℝ) - (∑ S ∈ s, if f S i = g i then (1 : ℝ) else 0) := by
              simp [Finset.sum_const]
  rw [hcoord, hmarg, hnum]
  have : ((s.card : ℝ) - (∑ S ∈ s, if f S i = g i then (1 : ℝ) else 0)) / (s.card : ℝ)
      = 1 - (∑ S ∈ s, if f S i = g i then (1 : ℝ) else 0) / (s.card : ℝ) := by
    field_simp [hsR]
  simpa [sub_eq_add_neg] using this

/-- Double counting of incidences: `|{S : i ∈ S}| · n = |Slice n r| · r`. -/
lemma _root_.Slice.UniqueTester.slicesContaining_card_mul_n_eq_sliceCard_mul_r
    (hr : 0 < r) (hrn : r ≤ n) (i : Fin n) :
    ((slicesContaining n r i).card : ℝ) * n
      =
    (Fintype.card (Slice n r) : ℝ) * r := by
  classical
  -- `avg 1_{i ∈ S} = |{S : i ∈ S}| / |Ω|`, which equals `r / n` by `prob_coord_present`
  have h_avg_card :
      avg (fun S : Slice n r => if i ∈ S.val then (1 : ℝ) else 0)
        =
      ((slicesContaining n r i).card : ℝ) / (Fintype.card (Slice n r) : ℝ) := by
    simp [Probability.avg, slicesContaining]
  have h_prob := prob_coord_present (n := n) (r := r) hr hrn i
  have h_eq :
      ((slicesContaining n r i).card : ℝ) / (Fintype.card (Slice n r) : ℝ) = (r : ℝ) / n := by
    simpa [h_avg_card] using h_prob
  have hn : (n : ℝ) ≠ 0 := by
    have : 0 < n := lt_of_lt_of_le hr hrn
    exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt this))
  have hΩ : (Fintype.card (Slice n r) : ℝ) ≠ 0 := by
    have hΩnat : 0 < Fintype.card (Slice n r) := by
      -- `|Ω| = choose n r > 0` since `r ≤ n`
      simpa [slice_card_eq_choose] using Nat.choose_pos hrn
    exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hΩnat))
  field_simp [hn, hΩ] at h_eq
  simpa [mul_assoc, mul_left_comm, mul_comm] using h_eq

omit [Fintype Label] [Nonempty Label] in
/-- Double counting: the average over coordinates of `coordError f g i` equals the average over
sets of `setError f g S`. -/
lemma _root_.Slice.UniqueTester.avg_coordError_eq_avg_setError
    (hr : 0 < r) (hrn : r ≤ n)
    (f : LocalEnsemble n r Label) (g : Fin n → Label) :
    avg (fun i : Fin n => coordError (n := n) (r := r) f g i)
      =
    avg (fun S : Slice n r => setError (n := n) (r := r) f g S) := by
  classical
  -- Write both sides as the same double-counted sum over incidences `{(S,i) : i ∈ S}`.
  let mism : Slice n r → Fin n → ℝ := fun S i => if f S i = g i then (0 : ℝ) else 1
  have hcard :
      (Fintype.card (Slice n r) : ℝ) = (n.choose r : ℝ) := by
    exact_mod_cast (slice_card_eq_choose (n := n) (r := r))
  have hn : n ≠ 0 := by
    have : 0 < n := lt_of_lt_of_le hr hrn
    exact Nat.ne_of_gt this
  have hr0 : r ≠ 0 := Nat.ne_of_gt hr
  have hden :
      ∀ i : Fin n, ((slicesContaining n r i).card : ℝ) * n
        =
      (Fintype.card (Slice n r) : ℝ) * r := by
    intro i
    simpa using slicesContaining_card_mul_n_eq_sliceCard_mul_r (n := n) (r := r) hr hrn i

  unfold Probability.avg
  simp [coordError, setError, Fintype.card_fin]
  -- Both sides have the common denominator `|Ω| · r`
  have hs : ∀ i : Fin n, (slicesContaining n r i).card ≠ 0 := by
    intro i
    exact slicesContaining_card_ne_zero (n := n) (r := r) hr hrn i
  have hL :
      (∑ i : Fin n,
          avgOn (slicesContaining n r i) (fun S => mism S i) / (n : ℝ))
        =
      (∑ i : Fin n, ∑ S ∈ slicesContaining n r i, mism S i) / ((Fintype.card (Slice n r) : ℝ) * r) := by
    simp [avgOn_eq_sum_div, hs, div_div, hden, Finset.sum_div]
  have hR :
      (∑ S : Slice n r, avgOn S.1 (fun i => mism S i) / (Fintype.card (Slice n r) : ℝ))
        =
      (∑ S : Slice n r, ∑ i ∈ S.1, mism S i) / ((Fintype.card (Slice n r) : ℝ) * r) := by
    simp [avgOn_eq_sum_div, hr0, mism, div_div, mul_comm, Finset.sum_div]
  -- The numerators agree by exchanging the sums over `i` and `S ∋ i`
  have hswap :
      (∑ i : Fin n, ∑ S ∈ slicesContaining n r i, mism S i)
        =
      (∑ S : Slice n r, ∑ i ∈ S.1, mism S i) := by
    simp [slicesContaining, mism, Finset.sum_filter, Finset.sum_comm]
  have hL' :
      (∑ i : Fin n,
          avgOn (slicesContaining n r i) (fun S => mism S i) / (n : ℝ))
        =
      (∑ i : Fin n, ∑ S ∈ slicesContaining n r i, mism S i) / ((n.choose r : ℝ) * r) := by
    simpa [hcard] using hL
  have hR' :
      (∑ S : Slice n r, avgOn S.1 (fun i => mism S i) / (n.choose r : ℝ))
        =
      (∑ S : Slice n r, ∑ i ∈ S.1, mism S i) / ((n.choose r : ℝ) * r) := by
    simpa [hcard] using hR
  let A : Fin n → ℝ := fun i => avgOn (slicesContaining n r i) (fun S => mism S i)
  let B : Slice n r → ℝ := fun S => avgOn S.1 (fun i => mism S i)
  have hdistL : (∑ i : Fin n, A i) / (n : ℝ) = ∑ i : Fin n, A i / (n : ℝ) := by
    simpa [A, div_eq_mul_inv] using
      (Finset.sum_mul (s := (Finset.univ : Finset (Fin n))) (f := A) ((n : ℝ)⁻¹))
  have hdistR : (∑ S : Slice n r, B S) / (n.choose r : ℝ) = ∑ S : Slice n r, B S / (n.choose r : ℝ) := by
    simpa [B, div_eq_mul_inv] using
      (Finset.sum_mul (s := (Finset.univ : Finset (Slice n r))) (f := B) ((n.choose r : ℝ)⁻¹))
  calc
    (∑ i : Fin n, A i) / (n : ℝ)
        = ∑ i : Fin n, A i / (n : ℝ) := hdistL
    _ = (∑ i : Fin n, ∑ S ∈ slicesContaining n r i, mism S i) / ((n.choose r : ℝ) * r) := by
          simpa [A] using hL'
    _ = (∑ S : Slice n r, ∑ i ∈ S.1, mism S i) / ((n.choose r : ℝ) * r) := by
          simp [hswap]
    _ = ∑ S : Slice n r, B S / (n.choose r : ℝ) := by
          simpa [B] using hR'.symm
    _ = (∑ S : Slice n r, B S) / (n.choose r : ℝ) := by
          simpa using hdistR.symm

/-- **Plurality decoding.** For `0 < r ≤ n`, the plurality-decoded labeling satisfies
`E_S[setError f (pluralityDecode f) S] ≤ 1 - agr1 f`. -/
lemma _root_.Slice.UniqueTester.expected_setError_plurality_le_one_minus_agr1
    (hr : 0 < r) (hrn : r ≤ n)
    (f : LocalEnsemble n r Label) :
    avg (fun S : Slice n r =>
      setError (n := n) (r := r) f (pluralityDecode (n := n) (r := r) f) S)
      ≤
    1 - agr1 (n := n) (r := r) f := by
  classical
  -- The averaged coordinate-conditioned bound,
  have h :=
    expected_set_distance_le_disagree (n := n) (r := r) (Label := Label) hr hrn f
  -- with the left side rewritten as `avg_i coordError`,
  have h1 :
      avg (fun i : Fin n =>
        1 - marginal (n := n) (r := r) f i (pluralityDecode (n := n) (r := r) f i))
        =
      avg (fun i : Fin n =>
        coordError (n := n) (r := r) f (pluralityDecode (n := n) (r := r) f) i) := by
    unfold Probability.avg
    refine congrArg (fun x => x / (Fintype.card (Fin n) : ℝ)) ?_
    refine Finset.sum_congr rfl ?_
    intro i _hi
    symm
    simp [coordError_eq_one_sub_marginal (n := n) (r := r) (Label := Label) hr hrn f
      (pluralityDecode (n := n) (r := r) f) i]
  -- and double counted to `avg_S setError`
  have h2 :
      avg (fun i : Fin n =>
        coordError (n := n) (r := r) f (pluralityDecode (n := n) (r := r) f) i)
        =
      avg (fun S : Slice n r =>
        setError (n := n) (r := r) f (pluralityDecode (n := n) (r := r) f) S) := by
    simpa using
      (avg_coordError_eq_avg_setError (n := n) (r := r) (Label := Label) hr hrn f
        (pluralityDecode (n := n) (r := r) f))
  simpa [h1, h2] using h

end
end
end
end Slice
