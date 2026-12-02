import PCP.BGHSV04.General.FullCarrier.Basic
import PCP.BGHSV04.General.FullCarrier.InputSlotShares

/-!
# The repetition count of the general-`m` window verifier and its query width

This file belongs to the formalization of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan (BGHSV),
*Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*. The general-`m` window
verifier repeats its input-oracle queries `rep` times. Its query count is recorded as
`bundledPhysicalGeneralFullQueryCountRep rep F h = (7|F| + h) + rep·|F|`, while the soundness
argument measures its shares against `baseGeneralQueryCardDen rep K h F = (7|F| + h) + rep·K`,
where `K = Nat.card (proximityInputSlot …)` is the number of *input* locations on the sampled
canonical line. We call `baseGeneralQueryCardDen rep K h F` the *honest width*: the number of
positions the verifier reads. The two numbers are the same expression at two different
values of `K` (`bundledPhysicalGeneralFullQueryCountRep_eq_baseGeneralQueryCardDen`): the recorded
count takes `K := |F|`, the whole line, instead of the line's input-slot size. This substitution
is the source of an `m^{Θ(m)}` factor in the recorded count. The file separates the two effects.

* **The repetition count is forced by the input share.** `inputShare_forces_rep_ge`: the
  `1 - γ/6` input share of `bundledPhysicalGeneralWindowWeightedRobustThreshold` forces
  `rep ≥ (6 - γ)·C/(γ·K)` with `C = 7|F| + h`. At `K ≈ inputN/|F|^{m-1}` this is
  `Θ(|F|^m/(γ·inputN)) = Θ(2^{fieldExp·m}/γ)`, independent of `n`; the weighting of §8.4 of the
  paper ("we give weight `(1 - γ/3)` to the input oracle") needs as many repetitions.

* **The honest width is `O(|F|/γ)`.** `baseGeneralQueryCardDen_le_of_proofShare`: the
  complementary `γ/12` proof share, which `exists_rep_baseShares` and
  `exists_rep_shares_of_slotBounds` also deliver, bounds the whole honest width by `12·C/γ`, for
  every admissible `rep` and with no reference to `K`. So `rep·K ≤ 12·C/γ = O(|F|/γ)`: the factor
  `1/K` in `rep` cancels against the `K` positions read, as the paper says ("these repeated
  queries may increase the query and decision complexity by a factor of at most `O(1/γ)`").

* **The gap between the two counts is the dilution `|F|/K`.** `packaged_ge_dilution_mul_honest`:
  the recorded count is at least `|F|/(2K)` times the honest width, and `field_slot_dilution_eq`
  identifies `|F|/K` as `|F|^m/inputN` at the Sampling-window slot size.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-! ### The forced repetition count -/

/-- Clearing the `1 - γ/6` input share forces the repeated input weight `w = rep·K` above
`(6/γ - 1)·C`: `(6 - γ)·C ≤ γ·w`. -/
theorem inputShare_forces_repMul {C w γ : ℝ} (hC : 0 < C) (hw : 0 ≤ w)
    (hshare : 1 - γ / 6 ≤ w / (C + w)) :
    (6 - γ) * C ≤ γ * w := by
  have hden : (0 : ℝ) < C + w := by linarith
  rw [le_div_iff₀ hden] at hshare
  nlinarith [hshare]

/-- The `1 - γ/6` input share forces `rep ≥ (6 - γ)·C/(γ·K)`.  With `C = 7|F| + h` and `K` the
Sampling window's slot size `≈ inputN/|F|^{m-1}`, this is `Θ(|F|^m/(γ·inputN))`, i.e.
`Θ(2^{fieldExp·m}/γ)`. -/
theorem inputShare_forces_rep_ge {C K rep γ : ℝ} (hC : 0 < C) (hK : 0 < K) (hγ0 : 0 < γ)
    (hrep : 0 ≤ rep) (hshare : 1 - γ / 6 ≤ rep * K / (C + rep * K)) :
    (6 - γ) * C / (γ * K) ≤ rep := by
  have h := inputShare_forces_repMul (w := rep * K) hC (by positivity) hshare
  rw [div_le_iff₀ (by positivity)]
  nlinarith [h]

/-! ### The proof share bounds the honest width -/

/-- The `γ/12` proof share bounds the whole local view `W`: `γ·W ≤ 12·C`.  No hypothesis about the
input slot size enters. -/
theorem proofShare_bounds_width {C W γ : ℝ} (hW : 0 < W) (hproof : γ / 12 ≤ C / W) :
    γ * W ≤ 12 * C := by
  rw [le_div_iff₀ hW] at hproof
  linarith

/-- `proofShare_bounds_width` solved for `W`. -/
theorem width_le_of_proofShare {C W γ : ℝ} (hW : 0 < W) (hγ0 : 0 < γ)
    (hproof : γ / 12 ≤ C / W) :
    W ≤ 12 * C / γ := by
  have h := proofShare_bounds_width hW hproof
  rw [le_div_iff₀ hγ0]
  linarith [mul_comm γ W]

/-- Once the input share is cleared, the proof side `C` is at most the repeated input weight `w`,
so the honest width `C + w` is at most `2w`. -/
theorem honest_le_two_mul_repMul {C w γ : ℝ} (hC : 0 < C) (hw : 0 ≤ w) (hγ0 : 0 < γ)
    (hγ1 : γ < 1 / 2) (hshare : 1 - γ / 6 ≤ w / (C + w)) :
    C + w ≤ 2 * w := by
  have h := inputShare_forces_repMul hC hw hshare
  nlinarith [h]

/-! ### The two counts are the same expression at two different slot sizes -/

/-- **The two counts differ only in the slot size.**  The recorded general-`m` query count is
definitionally the soundness argument's denominator `baseGeneralQueryCardDen` at `K := |F|`, the
whole canonical line, instead of at the line's input-slot size. -/
theorem bundledPhysicalGeneralFullQueryCountRep_eq_baseGeneralQueryCardDen
    (rep h : ℕ) (F : Type) [Field F] [Fintype F] :
    ((bundledPhysicalGeneralFullQueryCountRep rep F h : ℕ) : ℝ) =
      baseGeneralQueryCardDen rep (Fintype.card F) h F := rfl

/-- The honest width is positive. -/
theorem baseGeneralQueryCardDen_pos (rep K h : ℕ) (F : Type) [Field F] [Fintype F] :
    (0 : ℝ) < baseGeneralQueryCardDen rep K h F := by
  have hpos : 0 < bundledPhysicalGeneralQueryCount F h + Fintype.card F + rep * K :=
    Nat.lt_of_lt_of_le (bundledPhysicalGeneralQueryCount_add_card_pos F h) (Nat.le_add_right _ _)
  exact_mod_cast hpos

/-! ### The honest width is `O(|F|/γ)`, for every admissible `rep` -/

/-- **The honest width bound.**  Every `rep` that clears the `γ/12` proof share of
`bundledPhysicalGeneralWindowWeightedRobustThreshold` (the share `exists_rep_baseShares` and
`exists_rep_shares_of_slotBounds` deliver together with the input share) has honest width
`7|F| + h + rep·K` at most `12·(7|F| + h)/γ`.  The slot size `K` does not appear: the `1/K` factor
in `rep` cancels against the `K` positions the verifier reads. -/
theorem baseGeneralQueryCardDen_le_of_proofShare (rep K h : ℕ) (F : Type) [Field F] [Fintype F]
    {γ : ℝ} (hγ0 : 0 < γ)
    (hproof : γ / 12 ≤ baseGeneralProofCardDen h F / baseGeneralQueryCardDen rep K h F) :
    baseGeneralQueryCardDen rep K h F ≤ 12 * baseGeneralProofCardDen h F / γ :=
  width_le_of_proofShare (baseGeneralQueryCardDen_pos rep K h F) hγ0 hproof

/-- `baseGeneralQueryCardDen_le_of_proofShare` in terms of the field size: when `h ≤ |F|`, the
honest width of the general-`m` window verifier is at most `96·|F|/γ`, with no `m^{Θ(m)}` factor
and no dependence on the slot size. -/
theorem baseGeneralQueryCardDen_le_field_of_proofShare (rep K h : ℕ)
    (F : Type) [Field F] [Fintype F] (hh : h ≤ Fintype.card F) {γ : ℝ} (hγ0 : 0 < γ)
    (hproof : γ / 12 ≤ baseGeneralProofCardDen h F / baseGeneralQueryCardDen rep K h F) :
    baseGeneralQueryCardDen rep K h F ≤ 96 * (Fintype.card F : ℝ) / γ := by
  refine le_trans (baseGeneralQueryCardDen_le_of_proofShare rep K h F hγ0 hproof) ?_
  have h8 := baseGeneralProofCardDen_le_eight h F hh
  rw [div_le_div_iff_of_pos_right hγ0]
  linarith

/-! ### The gap between the two counts is exactly the dilution -/

/-- The arithmetic step of `packaged_ge_dilution_mul_honest`: if `C + rep·K ≤ 2·rep·K`, then
replacing `K` by `Fc` multiplies `C + rep·K` by at least `Fc/(2K)`. -/
theorem dilution_step {K Fc C rep : ℝ} (hK : 0 < K) (hFc : 0 < Fc) (hC : 0 ≤ C)
    (htwo : C + rep * K ≤ 2 * (rep * K)) :
    Fc / (2 * K) * (C + rep * K) ≤ C + rep * Fc := by
  have h1 : Fc / (2 * K) * (C + rep * K) ≤ Fc / (2 * K) * (2 * (rep * K)) :=
    mul_le_mul_of_nonneg_left htwo (by positivity)
  have h2 : Fc / (2 * K) * (2 * (rep * K)) = rep * Fc := by
    field_simp
  linarith [h1, h2, hC]

/-- **The recorded count is at least `|F|/(2K)` times the honest width.**  Only the input share
is assumed. -/
theorem packaged_ge_dilution_mul_honest (rep K h : ℕ) (F : Type) [Field F] [Fintype F]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hK : 0 < K)
    (hshare : 1 - γ / 6 ≤ ((rep * K : ℕ) : ℝ) / baseGeneralQueryCardDen rep K h F) :
    (Fintype.card F : ℝ) / (2 * K) * baseGeneralQueryCardDen rep K h F ≤
      ((bundledPhysicalGeneralFullQueryCountRep rep F h : ℕ) : ℝ) := by
  have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hFr : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hCr : (0 : ℝ) < baseGeneralProofCardDen h F := by
    exact_mod_cast bundledPhysicalGeneralQueryCount_add_card_pos F h
  have hsplit := baseGeneralQueryCardDen_eq rep K h F
  have hcast : ((rep * K : ℕ) : ℝ) = (rep : ℝ) * (K : ℝ) := by push_cast; ring
  rw [hcast, hsplit] at hshare
  have htwo := honest_le_two_mul_repMul (C := baseGeneralProofCardDen h F)
    (w := (rep : ℝ) * (K : ℝ)) hCr (by positivity) hγ0 hγ1 hshare
  rw [bundledPhysicalGeneralFullQueryCountRep_eq_baseGeneralQueryCardDen,
    baseGeneralQueryCardDen_eq rep (Fintype.card F) h F, hsplit]
  exact dilution_step hKr hFr hCr.le htwo

/-- The dilution factor `|F|/K` at the Sampling window's slot size `K ≈ inputN/|F|^{m-1}` is
`|F|^m/inputN` — the reciprocal of the grid density in `F^m`, `2^{fieldExp·m}` at the window
field. -/
theorem field_slot_dilution_eq (F : Type) [Field F] [Fintype F] (inputN n : ℕ)
    (hN : 0 < inputN) :
    (Fintype.card F : ℝ) / ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n) =
      (Fintype.card F : ℝ) ^ (n + 1) / (inputN : ℝ) := by
  have hFr : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hNr : (0 : ℝ) < (inputN : ℝ) := by exact_mod_cast hN
  field_simp
  ring

/-! ### The width bound together with the two shares -/

/-- `exists_rep_baseShares` with the width bound: the repetition count it picks clears both shares
and keeps the honest width below `12·C/γ`, independently of the input-slot size `K`.  The first two
conjuncts are those of `exists_rep_baseShares`. -/
theorem exists_rep_baseShares_width {C K : ℕ} (hC : 0 < C) (hK : 0 < K) (hKC : K ≤ C)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    ∃ rep : ℕ, 0 < rep ∧
      1 - γ / 6 ≤ ((rep : ℝ) * (K : ℝ)) / ((C : ℝ) + (rep : ℝ) * (K : ℝ)) ∧
      γ / 12 ≤ (C : ℝ) / ((C : ℝ) + (rep : ℝ) * (K : ℝ)) ∧
      (C : ℝ) + (rep : ℝ) * (K : ℝ) ≤ 12 * (C : ℝ) / γ := by
  obtain ⟨rep, hrep, hin, hpf⟩ := exists_rep_baseShares hC hK hKC hγ0 hγ1
  have hCr : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  exact ⟨rep, hrep, hin, hpf, width_le_of_proofShare (by positivity) hγ0 hpf⟩

/-- **The general-`m` window verifier's honest width is `O(|F|/γ)`.**

There is `rep > 0` (the one picked by `exists_rep_baseShares` at `γ/4`) that clears the input share
`1 - γ/24` and the proof share `γ/48` and whose honest width, with the input slot counted at its
size `slotUpper` rather than at the whole line, is at most `384·|F|/γ`.  By
`packaged_ge_dilution_mul_honest`, the recorded count `bundledPhysicalGeneralFullQueryCountRep` is
at least `|F|/(2·slotUpper) = Θ(2^{fieldExp·m})` times this. -/
theorem exists_rep_generalWindow_honestWidth (slotUpper h : ℕ)
    (F : Type) [Field F] [Fintype F] (hh : h ≤ Fintype.card F) (hKu : 0 < slotUpper)
    (hKuC : slotUpper ≤ bundledPhysicalGeneralQueryCount F h + Fintype.card F)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    ∃ rep : ℕ, 0 < rep ∧
      1 - γ / 24 ≤ ((rep : ℝ) * (slotUpper : ℝ)) / baseGeneralQueryCardDen rep slotUpper h F ∧
      γ / 48 ≤ baseGeneralProofCardDen h F / baseGeneralQueryCardDen rep slotUpper h F ∧
      baseGeneralQueryCardDen rep slotUpper h F ≤ 384 * (Fintype.card F : ℝ) / γ := by
  obtain ⟨rep, hrep, hin, hpf, -⟩ :=
    exists_rep_baseShares_width (C := bundledPhysicalGeneralQueryCount F h + Fintype.card F)
      (K := slotUpper) (bundledPhysicalGeneralQueryCount_add_card_pos F h) hKu hKuC
      (γ := γ / 4) (by linarith) (by linarith)
  have hsplit := baseGeneralQueryCardDen_eq rep slotUpper h F
  refine ⟨rep, hrep, ?_, ?_, ?_⟩
  · rw [hsplit]; linarith [hin]
  · rw [hsplit]; linarith [hpf]
  · refine le_trans (baseGeneralQueryCardDen_le_field_of_proofShare rep slotUpper h F hh
      (γ := γ / 4) (by linarith) (by rw [hsplit]; linarith [hpf])) ?_
    rw [div_le_div_iff₀ (by linarith) hγ0]
    have hFr : (0 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.cast_nonneg _
    nlinarith [hFr, hγ0]

end

end
end PCP.BGHSV04
