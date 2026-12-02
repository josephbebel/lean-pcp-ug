import Slice.Agreement.Plurality
import Slice.Agreement.Acceptance
import Games.Unique.ConstraintList
open Finset

/-!
# Agreement and decoding for Unique Games constraints on the slice

This file connects the agreement and decoding lemmas of `Slice.Agreement.Plurality` with Unique
Games constraints (`Games.Unique.ConstraintList`). It does not model a full verifier
distribution; it proves a local inequality.

If a global labeling `g` does *not* satisfy a constraint `c = (u → v, π)`, then any pair
`(S, T)` passing the constraint check `π(A(S)(u)) = A(T)(v)` must incur a decoding error at `u`
or at `v`. Averaging over independent uniform slices `S ∋ u` and `T ∋ v` gives

`acceptProb(c) ≤ coordError(u) + coordError(v)`.

This endpoint union bound turns small decoding error into a statement about satisfied
constraints once the verifier distribution is specified.
-/

namespace Slice
section
open Slice.UniqueTester
open Probability

open BigOperators Real
open scoped BigOperators

noncomputable section

section

variable {n r : ℕ} {Label : Type*}
variable [DecidableEq Label]

/-! ## Averaging helpers on product finsets -/

lemma _root_.Slice.UniqueTester.avgOn_const {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card ≠ 0) (c : ℝ) :
    avgOn s (fun _ => c) = c := by
  classical
  simp [avgOn_eq_sum_div (s := s) (f := fun _ => c) hs, Finset.sum_const, hs]

lemma _root_.Slice.UniqueTester.avgOn_product_left {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : Finset β} (hs : s.card ≠ 0) (ht : t.card ≠ 0) (f : α → ℝ) :
    avgOn (s.product t) (fun p : α × β => f p.1) = avgOn s f := by
  classical
  have hst : (s.product t).card ≠ 0 := by
    simpa [Finset.card_product] using Nat.mul_ne_zero hs ht
  have hsR : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs
  have htR : (t.card : ℝ) ≠ 0 := by exact_mod_cast ht
  rw [avgOn_eq_sum_div (s := s.product t) (f := fun p : α × β => f p.1) hst,
    avgOn_eq_sum_div (s := s) (f := f) hs]
  -- The numerator is `t.card * ∑ a ∈ s, f a`.
  have hsum :
      (s.product t).sum (fun p : α × β => f p.1)
        = (t.card : ℝ) * s.sum f := by
    calc
      (s.product t).sum (fun p : α × β => f p.1)
          = s.sum (fun a => t.sum (fun _b => f a)) := by
              simp [Finset.sum_product]
      _ = s.sum (fun a => (t.card : ℝ) * f a) := by
            refine Finset.sum_congr rfl ?_
            intro a ha
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = (t.card : ℝ) * s.sum f := by
            simp [Finset.mul_sum]
  rw [hsum]
  simp [Finset.card_product, Nat.cast_mul]
  field_simp [hsR, htR]

lemma _root_.Slice.UniqueTester.avgOn_product_right {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : Finset β} (hs : s.card ≠ 0) (ht : t.card ≠ 0) (f : β → ℝ) :
    avgOn (s.product t) (fun p : α × β => f p.2) = avgOn t f := by
  classical
  have hst : (s.product t).card ≠ 0 := by
    simpa [Finset.card_product] using Nat.mul_ne_zero hs ht
  have hsR : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs
  have htR : (t.card : ℝ) ≠ 0 := by exact_mod_cast ht
  rw [avgOn_eq_sum_div (s := s.product t) (f := fun p : α × β => f p.2) hst,
    avgOn_eq_sum_div (s := t) (f := f) ht]
  have hsum :
      (s.product t).sum (fun p : α × β => f p.2) = (s.card : ℝ) * t.sum f := by
    calc
      (s.product t).sum (fun p : α × β => f p.2)
          = s.sum (fun _a => t.sum (fun b => f b)) := by
              simp [Finset.sum_product]
      _ = s.sum (fun _a => t.sum f) := by simp
      _ = (s.card : ℝ) * t.sum f := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum]
  simp [Finset.card_product, Nat.cast_mul]
  field_simp [hsR, htR]

/-! ## A local constraint-acceptance probability and its consequence -/

/-- The local test on constraint `c` accepts the pair `(S, T)` when the labelings `A S` and `A T`
agree on `S ∩ T` and `c.π (A S c.u) = A T c.v`. -/
def _root_.Slice.UniqueTester.ugLocalAccept
    (A : Labeling n r Label) (c : Games.Unique.Constraint (Fin n) Label)
    (S T : Slice n r) : Prop :=
  agreesOnIntersection A S T ∧ c.π (A S c.u) = A T c.v

instance _root_.Slice.UniqueTester.ugLocalAccept_decidable
    (A : Labeling n r Label) (c : Games.Unique.Constraint (Fin n) Label)
    (S T : Slice n r) : Decidable (ugLocalAccept (n := n) (r := r) A c S T) := by
  classical
  dsimp [ugLocalAccept]
  infer_instance

/-- Acceptance probability of the local test on `c`, over independent uniform `r`-subsets
`S ∋ c.u` and `T ∋ c.v`. -/
def _root_.Slice.UniqueTester.ugConstraintAcceptProb
    (A : Labeling n r Label) (c : Games.Unique.Constraint (Fin n) Label) : ℝ :=
  avgOn ((slicesContaining n r c.u).product (slicesContaining n r c.v))
    (fun p : Slice n r × Slice n r =>
      if ugLocalAccept (n := n) (r := r) A c p.1 p.2 then (1 : ℝ) else 0)

/-- Endpoint union bound: if `g` does not satisfy `c`, the acceptance probability on `c` is at
most the decoding error of `g` at `c.u` plus that at `c.v`. -/
lemma _root_.Slice.UniqueTester.ugConstraintAcceptProb_le_coordError_add_of_not_satisfied
    (hr : 0 < r) (hrn : r ≤ n)
    (A : Labeling n r Label) (g : Fin n → Label) (c : Games.Unique.Constraint (Fin n) Label)
    (hns : ¬ Games.Unique.satisfied g c) :
    ugConstraintAcceptProb (n := n) (r := r) (Label := Label) A c
      ≤
    coordError (n := n) (r := r) (Label := Label) A g c.u
      +
    coordError (n := n) (r := r) (Label := Label) A g c.v := by
  classical
  let sU : Finset (Slice n r) := slicesContaining n r c.u
  let sV : Finset (Slice n r) := slicesContaining n r c.v
  let sp : Finset (Slice n r × Slice n r) := sU.product sV
  have hsU : sU.card ≠ 0 := slicesContaining_card_ne_zero (n := n) (r := r) hr hrn c.u
  have hsV : sV.card ≠ 0 := slicesContaining_card_ne_zero (n := n) (r := r) hr hrn c.v
  have hsp : sp.card ≠ 0 := by
    simpa [sp, Finset.card_product] using Nat.mul_ne_zero hsU hsV

  -- Pointwise: if `g` does not satisfy `c`, then passing the constraint check forces
  -- an endpoint mismatch against `g`.
  have hpoint :
      ∀ p ∈ sp,
        (if ugLocalAccept (n := n) (r := r) A c p.1 p.2 then (1 : ℝ) else 0)
          ≤
        (if A p.1 c.u = g c.u then (0 : ℝ) else 1)
          + (if A p.2 c.v = g c.v then (0 : ℝ) else 1) := by
    intro p _hp
    by_cases hacc : ugLocalAccept (n := n) (r := r) A c p.1 p.2
    · have hforces :
          A p.1 c.u ≠ g c.u ∨ A p.2 c.v ≠ g c.v := by
        by_contra h
        push Not at h
        have hsat : Games.Unique.satisfied g c := by
          dsimp [Games.Unique.satisfied]
          have hπ : c.π (A p.1 c.u) = A p.2 c.v := hacc.2
          simpa [h.1, h.2] using hπ
        exact hns hsat
      cases hforces with
      | inl hu =>
          have hnonneg : 0 ≤ (if A p.2 c.v = g c.v then (0 : ℝ) else 1) := by
            by_cases h' : A p.2 c.v = g c.v <;> simp [h']
          have : (1 : ℝ) ≤
              (if A p.1 c.u = g c.u then (0 : ℝ) else 1)
                + (if A p.2 c.v = g c.v then (0 : ℝ) else 1) := by
            have : (if A p.1 c.u = g c.u then (0 : ℝ) else 1) = 1 := by simp [hu]
            linarith
          simpa [hacc] using this
      | inr hv =>
          have hnonneg : 0 ≤ (if A p.1 c.u = g c.u then (0 : ℝ) else 1) := by
            by_cases h' : A p.1 c.u = g c.u <;> simp [h']
          have : (1 : ℝ) ≤
              (if A p.1 c.u = g c.u then (0 : ℝ) else 1)
                + (if A p.2 c.v = g c.v then (0 : ℝ) else 1) := by
            have : (if A p.2 c.v = g c.v then (0 : ℝ) else 1) = 1 := by simp [hv]
            linarith
          simpa [hacc] using this
    ·
      have h1 : 0 ≤ (if A p.1 c.u = g c.u then (0 : ℝ) else 1) := by
        by_cases h' : A p.1 c.u = g c.u <;> simp [h']
      have h2 : 0 ≤ (if A p.2 c.v = g c.v then (0 : ℝ) else 1) := by
        by_cases h' : A p.2 c.v = g c.v <;> simp [h']
      have h0 :
          (0 : ℝ) ≤
            (if A p.1 c.u = g c.u then (0 : ℝ) else 1)
              + (if A p.2 c.v = g c.v then (0 : ℝ) else 1) := by
        linarith
      simpa [hacc] using h0

  -- Average the pointwise inequality over `sp`.
  have hsum :
      sp.sum (fun p : Slice n r × Slice n r =>
        if ugLocalAccept (n := n) (r := r) A c p.1 p.2 then (1 : ℝ) else 0)
        ≤
      sp.sum (fun p : Slice n r × Slice n r =>
        (if A p.1 c.u = g c.u then (0 : ℝ) else 1)
          + (if A p.2 c.v = g c.v then (0 : ℝ) else 1)) := by
    refine Finset.sum_le_sum ?_
    intro p hp
    exact hpoint p hp

  have hspR : (sp.card : ℝ) ≠ 0 := by exact_mod_cast hsp
  have hdiv :
      sp.sum (fun p : Slice n r × Slice n r =>
        if ugLocalAccept (n := n) (r := r) A c p.1 p.2 then (1 : ℝ) else 0) / (sp.card : ℝ)
        ≤
      sp.sum (fun p : Slice n r × Slice n r =>
        (if A p.1 c.u = g c.u then (0 : ℝ) else 1)
          + (if A p.2 c.v = g c.v then (0 : ℝ) else 1)) / (sp.card : ℝ) := by
    have hsp_nonneg : 0 ≤ (sp.card : ℝ) := by exact Nat.cast_nonneg _
    exact div_le_div_of_nonneg_right hsum hsp_nonneg

  -- Identify each term as an `avgOn`, then project to `coordError`.
  have hprob :
      ugConstraintAcceptProb (n := n) (r := r) (Label := Label) A c
        =
      sp.sum (fun p : Slice n r × Slice n r =>
        if ugLocalAccept (n := n) (r := r) A c p.1 p.2 then (1 : ℝ) else 0) / (sp.card : ℝ) := by
    unfold ugConstraintAcceptProb
    have :
        avgOn sp (fun p : Slice n r × Slice n r =>
          if ugLocalAccept (n := n) (r := r) A c p.1 p.2 then (1 : ℝ) else 0)
          =
        sp.sum (fun p : Slice n r × Slice n r =>
          if ugLocalAccept (n := n) (r := r) A c p.1 p.2 then (1 : ℝ) else 0) / (sp.card : ℝ) :=
      avgOn_eq_sum_div (s := sp) (f := fun p : Slice n r × Slice n r =>
        if ugLocalAccept (n := n) (r := r) A c p.1 p.2 then (1 : ℝ) else 0) hsp
    simpa [sp, sU, sV] using this

  have hprojU :
      avgOn sp (fun p : Slice n r × Slice n r => if A p.1 c.u = g c.u then (0 : ℝ) else 1)
        =
      coordError (n := n) (r := r) (Label := Label) A g c.u := by
    -- Project the product average to the left factor.
    have := avgOn_product_left (s := sU) (t := sV) hsU hsV
      (fun S : Slice n r => if A S c.u = g c.u then (0 : ℝ) else 1)
    simpa [sp, sU, sV, coordError] using this

  have hprojV :
      avgOn sp (fun p : Slice n r × Slice n r => if A p.2 c.v = g c.v then (0 : ℝ) else 1)
        =
      coordError (n := n) (r := r) (Label := Label) A g c.v := by
    -- Project the product average to the right factor.
    have := avgOn_product_right (s := sU) (t := sV) hsU hsV
      (fun T : Slice n r => if A T c.v = g c.v then (0 : ℝ) else 1)
    simpa [sp, sU, sV, coordError] using this

  rw [hprob]
  have hsum_add :
      sp.sum (fun p : Slice n r × Slice n r =>
        (if A p.1 c.u = g c.u then (0 : ℝ) else 1)
          + (if A p.2 c.v = g c.v then (0 : ℝ) else 1))
        =
      sp.sum (fun p : Slice n r × Slice n r => if A p.1 c.u = g c.u then (0 : ℝ) else 1)
        +
      sp.sum (fun p : Slice n r × Slice n r => if A p.2 c.v = g c.v then (0 : ℝ) else 1) := by
    simp [Finset.sum_add_distrib]
  have hR :
      sp.sum (fun p : Slice n r × Slice n r =>
        (if A p.1 c.u = g c.u then (0 : ℝ) else 1)
          + (if A p.2 c.v = g c.v then (0 : ℝ) else 1)) / (sp.card : ℝ)
        =
      avgOn sp (fun p : Slice n r × Slice n r =>
        (if A p.1 c.u = g c.u then (0 : ℝ) else 1)
          + (if A p.2 c.v = g c.v then (0 : ℝ) else 1)) := by
    simp [avgOn_eq_sum_div (s := sp) (f := fun p : Slice n r × Slice n r =>
      (if A p.1 c.u = g c.u then (0 : ℝ) else 1)
        + (if A p.2 c.v = g c.v then (0 : ℝ) else 1)) hsp]
  have :
      sp.sum (fun p : Slice n r × Slice n r =>
        (if A p.1 c.u = g c.u then (0 : ℝ) else 1)
          + (if A p.2 c.v = g c.v then (0 : ℝ) else 1)) / (sp.card : ℝ)
        =
      coordError (n := n) (r := r) (Label := Label) A g c.u
        +
      coordError (n := n) (r := r) (Label := Label) A g c.v := by
    have hsplit :
        sp.sum (fun p : Slice n r × Slice n r =>
          (if A p.1 c.u = g c.u then (0 : ℝ) else 1)
            + (if A p.2 c.v = g c.v then (0 : ℝ) else 1))
          =
        sp.sum (fun p : Slice n r × Slice n r =>
          if A p.1 c.u = g c.u then (0 : ℝ) else 1)
          +
        sp.sum (fun p : Slice n r × Slice n r =>
          if A p.2 c.v = g c.v then (0 : ℝ) else 1) := by
      simp [Finset.sum_add_distrib]
    have hsp_nonneg : 0 ≤ (sp.card : ℝ) := by exact Nat.cast_nonneg _
    calc
      sp.sum (fun p : Slice n r × Slice n r =>
          (if A p.1 c.u = g c.u then (0 : ℝ) else 1)
            + (if A p.2 c.v = g c.v then (0 : ℝ) else 1)) / (sp.card : ℝ)
          =
        (sp.sum (fun p : Slice n r × Slice n r =>
          if A p.1 c.u = g c.u then (0 : ℝ) else 1)) / (sp.card : ℝ)
          +
        (sp.sum (fun p : Slice n r × Slice n r =>
          if A p.2 c.v = g c.v then (0 : ℝ) else 1)) / (sp.card : ℝ) := by
            simp [hsplit, add_div]
      _ = coordError (n := n) (r := r) (Label := Label) A g c.u
            + coordError (n := n) (r := r) (Label := Label) A g c.v := by
            have hU' :
                (sp.sum (fun p : Slice n r × Slice n r =>
                  if A p.1 c.u = g c.u then (0 : ℝ) else 1)) / (sp.card : ℝ)
                  = coordError (n := n) (r := r) (Label := Label) A g c.u := by
              calc
                (sp.sum (fun p : Slice n r × Slice n r =>
                    if A p.1 c.u = g c.u then (0 : ℝ) else 1)) / (sp.card : ℝ)
                    =
                  avgOn sp (fun p : Slice n r × Slice n r =>
                    if A p.1 c.u = g c.u then (0 : ℝ) else 1) := by
                      simpa using
                        (avgOn_eq_sum_div (s := sp) (f := fun p : Slice n r × Slice n r =>
                          if A p.1 c.u = g c.u then (0 : ℝ) else 1) hsp).symm
                _ = coordError (n := n) (r := r) (Label := Label) A g c.u := hprojU
            have hV' :
                (sp.sum (fun p : Slice n r × Slice n r =>
                  if A p.2 c.v = g c.v then (0 : ℝ) else 1)) / (sp.card : ℝ)
                  = coordError (n := n) (r := r) (Label := Label) A g c.v := by
              calc
                (sp.sum (fun p : Slice n r × Slice n r =>
                    if A p.2 c.v = g c.v then (0 : ℝ) else 1)) / (sp.card : ℝ)
                    =
                  avgOn sp (fun p : Slice n r × Slice n r =>
                    if A p.2 c.v = g c.v then (0 : ℝ) else 1) := by
                      simpa using
                        (avgOn_eq_sum_div (s := sp) (f := fun p : Slice n r × Slice n r =>
                          if A p.2 c.v = g c.v then (0 : ℝ) else 1) hsp).symm
                _ = coordError (n := n) (r := r) (Label := Label) A g c.v := hprojV
            simp [hU', hV']
  have := le_trans hdiv (le_of_eq this)
  simpa using this

/-- If the acceptance probability on `c` exceeds the sum of the endpoint decoding errors of `g`,
then `g` satisfies `c`. -/
lemma _root_.Slice.UniqueTester.satisfied_of_acceptProb_gt_coordErrors
    (hr : 0 < r) (hrn : r ≤ n)
    (A : Labeling n r Label) (g : Fin n → Label) (c : Games.Unique.Constraint (Fin n) Label)
    (h : ugConstraintAcceptProb (n := n) (r := r) (Label := Label) A c
          > coordError (n := n) (r := r) (Label := Label) A g c.u
              + coordError (n := n) (r := r) (Label := Label) A g c.v) :
    Games.Unique.satisfied g c := by
  classical
  by_contra hns
  have hle :=
    ugConstraintAcceptProb_le_coordError_add_of_not_satisfied (n := n) (r := r) (Label := Label)
      hr hrn A g c hns
  exact (not_lt_of_ge hle) h

end
end
end
end Slice
