import UniqueGames.ConstantRegime.Decoding.CosetFourier
import UniqueGames.ConstantRegime.Pinning.Near1.ConditionalD4
import UniqueGames.Walk.DictatorSubspaces
import UniqueGames.LongCode.FoldingContraction
import Mathlib.Tactic.Linarith

/-!
# ConstantRegime: constant-regime list decoding (wiring lemma)

This file formalizes the "constant regime list decoding" wiring theorem from
`ConstantRegime/constantregime.md`:

* powering gives Fourier mass on near-`1` eigenvalues,
* the current near-`1` pinning inputs + pigeonhole put mass on one dictator subspace,
* coset rounding produces a decoder on the quotient by the corresponding orthogonal subgroup.

This file imports `Near1PinningAxiom` (now a theorem-status file, despite the historical name) and
is intentionally **not** imported by
`UniqueGames.ConstantRegime.All`.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

section

variable {G S : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module F2 G]
variable [Fintype S] [DecidableEq S]

variable (R : AddSubgroup G) (F : G → S)

local notation "Q" => G ⧸ R

/-- Agreement probability `Pr_x[F(x) = g(x mod R)]`. -/
noncomputable def cosetAgreeProb (g : Q → S) : ℝ :=
  avg (fun x : G => if F x = g (QuotientAddGroup.mk x) then (1 : ℝ) else 0)

omit [DecidableEq G] [Module F2 G] [Fintype S] in
lemma cosetAgreeProb_eq_one_sub_cosetDisagreeProb (g : Q → S) :
    cosetAgreeProb (R := R) (F := F) g =
      1 - cosetDisagreeProb (R := R) (F := F) g := by
  classical
  unfold cosetAgreeProb cosetDisagreeProb Boolean.avg Probability.avg
  have hcard0 : (Fintype.card G : ℝ) ≠ 0 := by
    have : Fintype.card G ≠ 0 := Fintype.card_ne_zero (α := G)
    exact_mod_cast this
  -- Pointwise: `ite .. 1 0 = 1 - ite .. 0 1`.
  have hpoint : (fun x : G => (if F x = g (QuotientAddGroup.mk x) then (1 : ℝ) else 0)) =
      fun x : G => (1 : ℝ) - (if F x = g (QuotientAddGroup.mk x) then (0 : ℝ) else 1) := by
    funext x
    by_cases h : F x = g (QuotientAddGroup.mk x) <;> simp [h]
  -- Convert average of `(1 - ind)` to `1 - average ind`.
  simp [hpoint, Finset.sum_sub_distrib, sub_div, hcard0, Finset.sum_const]

end

/-!
## Abstract decoder theorem and inactive concrete specialization

`exists_coset_decoder_of_powered_acceptance` derives a quotient decoder with agreement
at least `δ / (2 * K)` from powered acceptance, the spectral bounds, flipped-pairing
nondegeneracy, the power budget `(1 - τ)^L ≤ δ / 2`, and a cover of near-`1`
frequencies by `K` sets contained in the corresponding annihilators, under the
stated positivity assumptions.

The inactive tensor-model specialization for the lazy mixed walk is archived at the path below.
Its recorded blocker is typeclass elaboration for the concrete pairing; it is not an
active specialization of the abstract theorem.
-/

/- Inactive implementation archived at
   docs/comment-cleanup/proposed-archives/ListDecoding-inactive.txt. -/

section AbstractListDecoding

variable {G S : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module F2 G]
variable [Fintype S] [DecidableEq S] [Nonempty S]

variable (B : Pairing G)

omit [DecidableEq G] [Nonempty S] in
theorem fiberFourierMass_mono {P Q : G → Prop} [DecidablePred P] [DecidablePred Q]
    (F : G → S) (hPQ : ∀ r : G, P r → Q r) :
    fiberFourierMass (B := B) (F := F) P ≤ fiberFourierMass (B := B) (F := F) Q := by
  classical
  let m : S → G → ℝ := fun a r => (fourierCoeff (B := B) (fiberIndicator F a) r) ^ 2
  have hm_nonneg : ∀ a : S, ∀ r : G, 0 ≤ m a r := by
    intro a r
    exact sq_nonneg _
  unfold fiberFourierMass
  refine Finset.sum_le_sum ?_
  intro a _ha
  have hpoint : ∀ r : G,
      (if P r then m a r else 0) ≤ (if Q r then m a r else 0) := by
    intro r
    by_cases hPr : P r
    · have hQr : Q r := hPQ r hPr
      simp [hPr, hQr]
    · by_cases hQr : Q r <;> simp [hPr, hQr, hm_nonneg a r]
  have hsum :
      (∑ r : G, if P r then m a r else 0) ≤ (∑ r : G, if Q r then m a r else 0) := by
    simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset G)) (fun r _hr => hpoint r))
  have hL :
      (∑ r : G, if P r then m a r else 0) = (∑ r ∈ (Finset.univ : Finset G) with P r, m a r) := by
    simpa using (Finset.sum_filter (s := (Finset.univ : Finset G)) (p := P) (f := m a)).symm
  have hR :
      (∑ r : G, if Q r then m a r else 0) = (∑ r ∈ (Finset.univ : Finset G) with Q r, m a r) := by
    simpa using (Finset.sum_filter (s := (Finset.univ : Finset G)) (p := Q) (f := m a)).symm
  simpa [hL, hR, m] using hsum

theorem exists_coset_decoder_of_powered_acceptance
    (μ : G → NNReal)
    (hB : B.flip.Nondegenerate)
    {τ δ : ℝ} {K L : ℕ}
    (hK : 0 < K)
    (hL : 0 < L)
    (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hb : (1 - τ) ^ L ≤ δ / 2)
    (hEig : ∀ r : G, 0 ≤ cayleyEigenvalue (B := B) (μ := μ) r ∧
      cayleyEigenvalue (B := B) (μ := μ) r ≤ 1)
    (F : G → S)
    (hAcc : δ ≤ equalityAcceptance (μ := convPow (G := G) μ L) F)
    (Λ : Fin K → G → Prop) [∀ t : Fin K, DecidablePred (Λ t)]
    (Rsub : Fin K → AddSubgroup G)
    (hcover : ∀ r : G, Good (B := B) (μ := μ) τ r → ∃ t : Fin K, Λ t r)
    (hΛann : ∀ t : Fin K, ∀ r : G, Λ t r → ann (B := B) (R := Rsub t) r) :
    ∃ t : Fin K,
      ∃ g : (G ⧸ Rsub t) → S,
        cosetAgreeProb (R := Rsub t) (F := F) g ≥ δ / (2 * (K : ℝ)) := by
  classical
  have : DecidablePred (Good (B := B) (μ := μ) τ) := Classical.decPred _
  have hmass_good_frac :
      fiberFourierMass (B := B) (F := F) (Good (B := B) (μ := μ) τ)
        ≥
      (δ - (1 - τ) ^ L) / (1 - (1 - τ) ^ L) := by
    simpa [fiberFourierMass] using
      (powering_mass_on_good (B := B) (μ := μ) hB L τ δ (F := F)
        (hτ0 := hτ0) (hτ1 := hτ1) (hL := hL) (hEig := hEig) (hAcc := hAcc))
  have hmass_good :
      fiberFourierMass (B := B) (F := F) (Good (B := B) (μ := μ) τ) ≥ δ / 2 := by
    let b : ℝ := (1 - τ) ^ L
    have hb0 : 0 ≤ b := by
      have h0 : 0 ≤ (1 - τ) := sub_nonneg.2 (le_of_lt hτ1)
      simpa [b] using (pow_nonneg h0 L)
    have hb1 : b < 1 := by
      have h0 : 0 ≤ (1 - τ) := sub_nonneg.2 (le_of_lt hτ1)
      have h1 : (1 - τ) < 1 := sub_lt_self 1 hτ0
      simpa [b] using (pow_lt_one₀ h0 h1 (Nat.ne_of_gt hL))
    have hdenpos : 0 < (1 - b) := sub_pos.2 hb1
    have hdenle : 1 - b ≤ (1 : ℝ) := by linarith [hb0]
    have hδb_nonneg : 0 ≤ δ - b := by
      have : b ≤ δ := by linarith [hb]
      linarith
    have hhalf_le_δb : δ / 2 ≤ δ - b := by
      linarith [hb]
    have hδb_le_div : δ - b ≤ (δ - b) / (1 - b) := by
      have hmul : (δ - b) * (1 - b) ≤ (δ - b) := by
        have := mul_le_mul_of_nonneg_left hdenle hδb_nonneg
        simpa [mul_one] using this
      exact (le_div_iff₀ hdenpos).2 hmul
    have hhalf_le_frac : δ / 2 ≤ (δ - b) / (1 - b) := le_trans hhalf_le_δb hδb_le_div
    exact le_trans (by simpa [b] using hhalf_le_frac) hmass_good_frac

  rcases exists_fiberFourierMass_ge_div_of_cover (B := B) (F := F) (K := K) (hK := hK)
      (P := Good (B := B) (μ := μ) τ) (Λ := Λ) hcover with ⟨t, ht_mass⟩
  have ht_mass' :
      fiberFourierMass (B := B) (F := F) (Λ t) ≥ (δ / 2) / (K : ℝ) := by
    have : fiberFourierMass (B := B) (F := F) (Good (B := B) (μ := μ) τ) / (K : ℝ) ≥ (δ / 2) / (K : ℝ) := by
      have hK0 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
      have hinv_nonneg : 0 ≤ (K : ℝ)⁻¹ := le_of_lt (inv_pos.2 hK0)
      have hmul := mul_le_mul_of_nonneg_right hmass_good hinv_nonneg
      -- rewrite `a * K⁻¹` as `a / K`
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmul
    exact le_trans this ht_mass

  have hmass_ann :
      fiberFourierMass (B := B) (F := F) (ann (B := B) (R := Rsub t))
        ≥
      fiberFourierMass (B := B) (F := F) (Λ t) := by
    have hmono :
        fiberFourierMass (B := B) (F := F) (Λ t) ≤
          fiberFourierMass (B := B) (F := F) (ann (B := B) (R := Rsub t)) := by
      exact fiberFourierMass_mono (B := B) (P := Λ t)
        (Q := ann (B := B) (R := Rsub t)) (F := F) (by intro r hr; exact hΛann t r hr)
    simpa using hmono
  have hmass_ann_lb :
      fiberFourierMass (B := B) (F := F) (ann (B := B) (R := Rsub t))
        ≥
      (δ / 2) / (K : ℝ) := le_trans ht_mass' hmass_ann

  rcases exists_coset_rounding (R := Rsub t) (F := F) with ⟨g, hg_disagree⟩
  refine ⟨t, g, ?_⟩

  have hErr :
      (∑ a : S, l2sq (fun x : G =>
        fiberIndicator F a x - P_R (R := Rsub t) (fiberIndicator F a) x))
        =
      1 - fiberFourierMass (B := B) (F := F) (ann (B := B) (R := Rsub t)) := by
    simpa using
      (sum_l2sq_fiberIndicator_sub_P_R_eq_one_sub_fiberFourierMass (B := B) (R := Rsub t) (F := F) hB)

  have hdisagree_le : cosetDisagreeProb (R := Rsub t) (F := F) g ≤ 1 - (δ / (2 * (K : ℝ))) := by
    have hbound :
        (1 - fiberFourierMass (B := B) (F := F) (ann (B := B) (R := Rsub t)))
          ≤
        1 - (δ / (2 * (K : ℝ))) := by
      -- Rearranged from `fiberFourierMass(Ann) ≥ (δ/2)/K`.
      have hmass_le : (δ / 2) / (K : ℝ) ≤ fiberFourierMass (B := B) (F := F) (ann (B := B) (R := Rsub t)) :=
        hmass_ann_lb
      have h := sub_le_sub_left hmass_le 1
      -- `1 - (δ/2)/K = 1 - δ/(2*K)`.
      simpa [div_div, mul_assoc, mul_left_comm, mul_comm] using h
    have : cosetDisagreeProb (R := Rsub t) (F := F) g ≤
        (∑ a : S, l2sq (fun x : G =>
          fiberIndicator F a x - P_R (R := Rsub t) (fiberIndicator F a) x)) := hg_disagree
    exact le_trans this (by simpa [hErr] using hbound)

  have hagree :
      cosetAgreeProb (R := Rsub t) (F := F) g ≥ δ / (2 * (K : ℝ)) := by
    have hagree_eq :
        cosetAgreeProb (R := Rsub t) (F := F) g =
          1 - cosetDisagreeProb (R := Rsub t) (F := F) g :=
      cosetAgreeProb_eq_one_sub_cosetDisagreeProb (R := Rsub t) (F := F) g
    linarith [hdisagree_le, hagree_eq]
  simpa using hagree

end AbstractListDecoding

end

end UniqueGames.ConstantRegime
