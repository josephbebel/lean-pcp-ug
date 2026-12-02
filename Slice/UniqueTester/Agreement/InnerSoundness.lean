import Slice.Agreement.Acceptance
import Slice.Agreement.Plurality
open Finset

/-!
# Inner soundness via agreement + plurality decoding (uniform-pair sampler)

This file connects the existing (uniform-pair) UST acceptance formalization in
`Slice/Agreement/Acceptance.lean` to the plurality-decoding agreement lemma proved in
`Slice/Agreement/Plurality.lean`.

Key point: under the sampling used in `Slice/Agreement/Acceptance.lean` (uniform `S,T`),
conditioning on a coordinate `c ∈ S ∩ T` makes `S` and `T` independent uniform
samples from the finset of slices containing `c`. This is exactly the setting of
the one-coordinate agreement test `agr1` used for plurality decoding.

As a result, high acceptance (agreement on all of `S ∩ T`) implies large `agr1`,
and hence a global decoding `pluralityDecode` whose average per-slice error is
small. This bypasses the `SB ⇒ quadratic bump` bottleneck.
-/

namespace Slice.UniqueTester
open Probability

open BigOperators Real
open scoped BigOperators

noncomputable section

section

variable {n r : ℕ}
variable {Label : Type*} [Fintype Label] [DecidableEq Label] [Nonempty Label]

/-! ## Bridging `USTAcceptance` disagreement to `AgreementPlurality` agreement -/

omit [Fintype Label] [Nonempty Label] in
lemma coordDisagreementProb_eq_one_sub_coordAgree
    (hr : 0 < r) (hrn : r ≤ n)
    (A : Labeling n r Label) (c : Fin n) :
    coordDisagreementProb (n := n) (r := r) A c
      =
    1 - coordAgree (n := n) (r := r) (Label := Label) A c := by
  /- The earlier proof attempt is preserved verbatim in
  docs/comment-cleanup/proposed-archives/AgreementInnerSoundness-43-232.txt.
  See the active declarations and mathematical diagnosis in this module. -/
  classical
  let s : Finset (Slice n r) := slicesContaining n r c
  let t : Finset (Slice n r × Slice n r) := s.product s
  have hs : s.card ≠ 0 := slicesContaining_card_ne_zero (n := n) (r := r) hr hrn c
  have ht : t.card ≠ 0 := by
    simpa [t, Finset.card_product] using Nat.mul_ne_zero hs hs
  have htR : (t.card : ℝ) ≠ 0 := by exact_mod_cast ht

  have hpairs :
      (Finset.univ.filter (fun p : Slice n r × Slice n r => c ∈ (p.1.val ∩ p.2.val)))
        = t := by
    ext p
    rcases p with ⟨S, T⟩
    simp [slicesContaining, s, t, Finset.mem_inter]
  have hpairs_card_ne :
      (Finset.univ.filter (fun p : Slice n r × Slice n r => c ∈ (p.1.val ∩ p.2.val))).card ≠ 0 := by
    have hcard :
        (Finset.univ.filter (fun p : Slice n r × Slice n r => c ∈ (p.1.val ∩ p.2.val))).card = t.card := by
      simpa [hpairs] using congrArg Finset.card hpairs
    intro h0
    apply ht
    -- rewrite `t.card = 0` using the card equality
    have : t.card = 0 := by
      calc
        t.card =
            (Finset.univ.filter (fun p : Slice n r × Slice n r => c ∈ (p.1.val ∩ p.2.val))).card := by
              simpa using hcard.symm
        _ = 0 := h0
    exact this

  -- Rewrite the disagreement probability as a `{0,1}` average on `t`.
  have hsum_ne :
      (∑ p ∈ t, if A p.1 c ≠ A p.2 c then (1 : ℝ) else 0)
        =
      ((t.filter (fun p => A p.1 c ≠ A p.2 c)).card : ℝ) := by
    simpa using
      (Finset.sum_boole (s := t) (p := fun p : Slice n r × Slice n r => A p.1 c ≠ A p.2 c))

  have hDis :
      coordDisagreementProb (n := n) (r := r) A c
        =
      (∑ p ∈ t, if A p.1 c ≠ A p.2 c then (1 : ℝ) else 0) / (t.card : ℝ) := by
    have hcond :
        ¬ (∀ (a : Finset (Fin n)), a.card = r →
            ∀ (a₁ : Finset (Fin n)), a₁.card = r → c ∈ a → c ∉ a₁) := by
      obtain ⟨S, hS⟩ := slicesContaining_nonempty (n := n) (r := r) hr hrn c
      have hc : c ∈ (S : Finset (Fin n)) := mem_slicesContaining.mp hS
      intro hall
      have h := hall (S : Finset (Fin n)) S.property
        (S : Finset (Fin n)) S.property hc
      exact h hc
    unfold coordDisagreementProb
    -- Reduce to the `else` branch using `hcond`, then identify the conditioned pair finset as `t`.
    have hpairs2 :
      (Finset.univ.filter (fun p : Slice n r × Slice n r => c ∈ p.1.val ∧ c ∈ p.2.val)) = t := by
      ext p
      rcases p with ⟨S, T⟩
      simp [slicesContaining, s, t]
    -- After the `if` is simplified, it remains to rewrite the `card` numerator as a sum.
    simp [hcond] at *
    -- Rewrite the sampling set to `t` in numerator and denominator.
    rw [hpairs2]
    -- Rewrite the RHS sum to the `≠`-indicator and the LHS card to the same sum via `sum_boole`.
    have hsum_ite :
        (∑ x ∈ t, if A x.1 c = A x.2 c then (0 : ℝ) else 1)
          =
        ∑ x ∈ t, if A x.1 c ≠ A x.2 c then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro x _hx
      by_cases h : A x.1 c = A x.2 c <;> simp [h]
    have hcard_eq_sum :
        (({x ∈ t | A x.1 c ≠ A x.2 c}.card : ℕ) : ℝ)
          =
        ∑ x ∈ t, if A x.1 c ≠ A x.2 c then (1 : ℝ) else 0 := by
      symm
      simpa using
        (Finset.sum_boole (s := t) (p := fun x : Slice n r × Slice n r => A x.1 c ≠ A x.2 c))
    -- Close by rewriting both sides to the same `sum/card` form.
    simp [hsum_ite, hcard_eq_sum]

  have hAgree :
      coordAgree (n := n) (r := r) (Label := Label) A c
        =
      (∑ p ∈ t, if A p.1 c = A p.2 c then (1 : ℝ) else 0) / (t.card : ℝ) := by
    unfold coordAgree
    -- Rewrite `avgOn` as `sum/card` using `t.card ≠ 0`.
    rw [avgOn_eq_sum_div (s := t) (hs := ht)]

  -- For each pair, exactly one of `=` / `≠` holds.
  have hsum_eq_add_ne :
      (∑ p ∈ t, if A p.1 c = A p.2 c then (1 : ℝ) else 0)
        +
      (∑ p ∈ t, if A p.1 c ≠ A p.2 c then (1 : ℝ) else 0)
        =
      (t.card : ℝ) := by
    calc
      (∑ p ∈ t, if A p.1 c = A p.2 c then (1 : ℝ) else 0)
          +
        (∑ p ∈ t, if A p.1 c ≠ A p.2 c then (1 : ℝ) else 0)
          =
        ∑ p ∈ t,
          ((if A p.1 c = A p.2 c then (1 : ℝ) else 0)
            + (if A p.1 c ≠ A p.2 c then (1 : ℝ) else 0)) := by
              simp [Finset.sum_add_distrib]
      _ = ∑ _p ∈ t, (1 : ℝ) := by
            refine Finset.sum_congr rfl ?_
            intro p _hp
            by_cases h : A p.1 c = A p.2 c <;> simp [h]
      _ = (t.card : ℝ) := by
            simp [Finset.sum_const]

  -- Conclude: disagreement = 1 - agreement at coordinate `c`.
  have hcard_one : (t.card : ℝ) / (t.card : ℝ) = 1 := by simp [htR]
  have hne_div :
      (∑ p ∈ t, if A p.1 c ≠ A p.2 c then (1 : ℝ) else 0) / (t.card : ℝ)
        =
      1 - (∑ p ∈ t, if A p.1 c = A p.2 c then (1 : ℝ) else 0) / (t.card : ℝ) := by
    -- Rearrange `hsum_eq_add_ne` to isolate the disagreement sum, then divide by `t.card`.
    have hsum_ne' :
        (∑ p ∈ t, if A p.1 c ≠ A p.2 c then (1 : ℝ) else 0)
          =
        (t.card : ℝ) - (∑ p ∈ t, if A p.1 c = A p.2 c then (1 : ℝ) else 0) := by
      linarith [hsum_eq_add_ne]
    calc
      (∑ p ∈ t, if A p.1 c ≠ A p.2 c then (1 : ℝ) else 0) / (t.card : ℝ)
          =
        ((t.card : ℝ) - (∑ p ∈ t, if A p.1 c = A p.2 c then (1 : ℝ) else 0)) / (t.card : ℝ) := by
            rw [hsum_ne']
      _ =
        (t.card : ℝ) / (t.card : ℝ)
          - (∑ p ∈ t, if A p.1 c = A p.2 c then (1 : ℝ) else 0) / (t.card : ℝ) := by
            simp [sub_div]
      _ =
        1 - (∑ p ∈ t, if A p.1 c = A p.2 c then (1 : ℝ) else 0) / (t.card : ℝ) := by
            simp [htR]

  -- Put everything together.
  calc
    coordDisagreementProb (n := n) (r := r) A c
        = (∑ p ∈ t, if A p.1 c ≠ A p.2 c then (1 : ℝ) else 0) / (t.card : ℝ) := hDis
    _ = 1 - (∑ p ∈ t, if A p.1 c = A p.2 c then (1 : ℝ) else 0) / (t.card : ℝ) := by
          simpa using hne_div
    _ = 1 - coordAgree (n := n) (r := r) (Label := Label) A c := by
          simp [hAgree]

omit [Fintype Label] [Nonempty Label] in
lemma totalDisagreement_eq_one_sub_agr1
    (hr : 0 < r) (hrn : r ≤ n)
    (A : Labeling n r Label) :
    totalDisagreement (n := n) (r := r) A = 1 - agr1 (n := n) (r := r) (Label := Label) A := by
  classical
  have hn' : (n : ℝ) ≠ 0 := by
    have hn_nat : 0 < n := lt_of_lt_of_le hr hrn
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_nat)
  -- Expand `totalDisagreement` and `agr1`, and reduce to a sum identity.
  unfold totalDisagreement agr1
  -- `agr1` is an `avg` over `Fin n`, hence division by `n`.
  simp [Probability.avg, Fintype.card_fin]
  -- Now rewrite each `coordDisagreementProb` using the coordinate bridge lemma and simplify.
  have hsum :
      (∑ c : Fin n, coordDisagreementProb (n := n) (r := r) A c)
        =
      ∑ c : Fin n, (1 - coordAgree (n := n) (r := r) (Label := Label) A c) := by
    refine Finset.sum_congr rfl ?_
    intro c _hc
    simp [coordDisagreementProb_eq_one_sub_coordAgree (n := n) (r := r) (Label := Label) hr hrn A c]
  -- Use `∑ (1 - x) = n - ∑ x`, then finish by ring.
  have hsum1 : (∑ _c : Fin n, (1 : ℝ)) = (n : ℝ) := by
    simp [Finset.sum_const, Fintype.card_fin]
  calc
    (∑ c : Fin n, coordDisagreementProb (n := n) (r := r) A c) / (n : ℝ)
        =
      (∑ c : Fin n, (1 - coordAgree (n := n) (r := r) (Label := Label) A c)) / (n : ℝ) := by
        simp [hsum]
    _ =
      ((n : ℝ) - (∑ c : Fin n, coordAgree (n := n) (r := r) (Label := Label) A c)) / (n : ℝ) := by
        simp [Finset.sum_sub_distrib, hsum1]
    _ = 1 - (∑ c : Fin n, coordAgree (n := n) (r := r) (Label := Label) A c) / (n : ℝ) := by
        ring_nf
        simp [hn']

/-! ## Main consequence: acceptance implies small average decoding error -/

theorem expected_setError_plurality_le_n_over_r_mul_reject
    (hr : 0 < r) (hrn : r ≤ n)
    (A : Labeling n r Label) :
    avg (fun S : Slice n r =>
      setError (n := n) (r := r) (Label := Label) A
        (pluralityDecode (n := n) (r := r) (Label := Label) A) S)
      ≤
    (n : ℝ) / (r : ℝ) * (1 - ustAcceptanceProb (n := n) (r := r)
      (standardUSTVerifier n r Label) A) := by
  classical
  -- From plurality decoding: expected set error ≤ 1 - agr1.
  have h1 :=
    expected_setError_plurality_le_one_minus_agr1 (n := n) (r := r) (Label := Label) hr hrn A
  -- Rewrite `1 - agr1` as `totalDisagreement`, then apply the existing scaled disagreement bound.
  have hTD :
      1 - agr1 (n := n) (r := r) (Label := Label) A = totalDisagreement (n := n) (r := r) A := by
    symm
    simpa using totalDisagreement_eq_one_sub_agr1 (n := n) (r := r) (Label := Label) hr hrn A
  have h2 :
      totalDisagreement (n := n) (r := r) A
        ≤ (n : ℝ) / (r : ℝ) * (1 - ustAcceptanceProb (n := n) (r := r)
          (standardUSTVerifier n r Label) A) := by
    -- This is already proved in `USTAcceptance.lean`.
    have h_pos : Fintype.card (Slice n r × Slice n r) > 0 := by
      have hs_pos : 0 < Fintype.card (Slice n r) := by
        simpa [Slice.card] using Nat.choose_pos hrn
      simpa [Fintype.card_prod] using Nat.mul_pos hs_pos hs_pos
    simpa using
      (disagreement_le_scaled_one_minus_accept (n := n) (r := r) (Label := Label) hr A h_pos)
  -- Combine.
  calc
    avg (fun S : Slice n r =>
      setError (n := n) (r := r) (Label := Label) A
        (pluralityDecode (n := n) (r := r) (Label := Label) A) S)
        ≤ 1 - agr1 (n := n) (r := r) (Label := Label) A := h1
    _ = totalDisagreement (n := n) (r := r) A := by simp [hTD]
    _ ≤ (n : ℝ) / (r : ℝ) * (1 - ustAcceptanceProb (n := n) (r := r)
          (standardUSTVerifier n r Label) A) := h2

theorem expected_setError_plurality_of_accept_ge
    (hr : 0 < r) (hrn : r ≤ n)
    (A : Labeling n r Label) (ε : ℝ)
    (h_accept : ustAcceptanceProb (n := n) (r := r) (standardUSTVerifier n r Label) A ≥ 1 - ε) :
    avg (fun S : Slice n r =>
      setError (n := n) (r := r) (Label := Label) A
        (pluralityDecode (n := n) (r := r) (Label := Label) A) S)
      ≤
    (n : ℝ) / (r : ℝ) * ε := by
  have hmain :=
    expected_setError_plurality_le_n_over_r_mul_reject (n := n) (r := r) (Label := Label) hr hrn A
  have hrej :
      1 - ustAcceptanceProb (n := n) (r := r) (standardUSTVerifier n r Label) A ≤ ε := by
    linarith
  have hnr_nonneg : 0 ≤ (n : ℝ) / (r : ℝ) := by
    have hn_nat : 0 ≤ n := Nat.zero_le _
    have hr_nat : 0 < r := hr
    have hrR : 0 < (r : ℝ) := by exact_mod_cast hr_nat
    have hnR : 0 ≤ (n : ℝ) := by exact_mod_cast hn_nat
    exact div_nonneg hnR (le_of_lt hrR)
  calc
    avg (fun S : Slice n r =>
      setError (n := n) (r := r) (Label := Label) A
        (pluralityDecode (n := n) (r := r) (Label := Label) A) S)
        ≤ (n : ℝ) / (r : ℝ) * (1 - ustAcceptanceProb (n := n) (r := r)
          (standardUSTVerifier n r Label) A) := hmain
    _ ≤ (n : ℝ) / (r : ℝ) * ε := by
          exact mul_le_mul_of_nonneg_left hrej hnr_nonneg

end

end

end Slice.UniqueTester
