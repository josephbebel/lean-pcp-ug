import PCP.HarshaSudan.Inner.Fourier
import PCP.Hastad.Fourier
import Probability.Average.Fubini

/-!
# Harsha–Sudan §4: the Fourier bound (4) on the inner verifier

This file states the Fourier-analytic upper bound (4) of §4 / Appendix D of

> Harsha, Sudan, *Small PCPs with low query complexity* (ECCC TR00-061).

The proof of Claim 13 starts from the ACC identity
(`PCP.HarshaSudan.Inner.acceptanceProb_eq_expect_acc`) and asserts that `𝔼_ρ[ACC]` "can be
shown by standard Fourier analysis techniques to be at most" (restated as (4) in Appendix D)

> `1/4 + (1/4) ∑_β B̂_β²
>   ( ∏_i |Â_{i,parityImage(π_i,β)}| (1+γ_β)²/2^{|β|}
>     + (1/4)(1+γ_β)⁴/4^{|β|} )`,

with `γ_β = ∑_{β' ⊆ β} |B̂_{β'}|`.  The paper prints the ordinary image `π_i(β)`, but the
character of `∏_{x∈β} f_i(π_i x)` uses the mod-2/parity image when projection fibers collide.
The two coincide for the singleton `β` used by Claim 13. See `PCP/HarshaSudan/ERRATA.md` E172.
The corrected expression is `fourierBound` below.

## Main definitions

* `betaTerm` — the summand of (4) attached to a single `β`.
* `fourierBound` — the right-hand side of (4).

## Main results

* `acceptanceProb_eq_fourierKernel` — the exact spectral ACC identity before absolute values.
* `acceptanceProb_le_fourierBound` — the bound (4), via the exact shared-`f`
  autocorrelation diagonal, parity-image `A` factors, and the Boolean-AND kernel estimate.
* `tail_weight_le` / `tail_weight_sqrt_le` — the `|β| ≥ 5` weights are dominated by their
  `|β| = 5` values `25/32` and `5⁴/4⁶ = 625/4096` (Appendix D).
* `betaTerm_eq_zero_of_even`, `sum_betaTerm_card_ge_five_le`, `betaTerm_card_one_le`,
  `betaTerm_card_three_le` — the cardinality decomposition of the `β`-sum of (4) that
  Appendix D's reduction uses.
-/

namespace PCP.HarshaSudan
section
namespace Inner

open PCP.HarshaSudan Boolean.CubeFourier

open scoped BigOperators

noncomputable section

/-! ## The tail weights (Appendix D)

Both `|β| ≥ 5` weights `(1+γ_β)²/2^{|β|}` and `(1/4)(1+γ_β)⁴/4^{|β|}` are decreasing in `|β|`
once `γ_β ≤ 2^{(|β|-1)/2}`, so they are maximized at `|β| = 5`, giving `25/32` and `5⁴/4⁶`.
We isolate the two real-arithmetic facts. -/

/-- With `m ≥ 4` and `2m² ≤ T`, the square weight is at most its `m = 4` value `25/32`.
(`(1+m)²/(2m²) = 25/32` exactly at `m = 4` and decreases thereafter.) -/
theorem tail_weight_sq_le {m T : ℝ} (hm : 4 ≤ m) (hT : 2 * m ^ 2 ≤ T) :
    (1 + m) ^ 2 / T ≤ 25 / 32 := by
  have hTpos : (0 : ℝ) < T := by nlinarith
  rw [div_le_iff₀ hTpos]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m - 4) (by linarith : (0 : ℝ) ≤ 9 * m + 4)]

/-- With `m ≥ 4` and `2m² ≤ T`, the quartic weight is at most its `m = 4` value `5⁴/4⁶`.
(`(1+m)⁴/(16m⁴) = 625/4096` exactly at `m = 4`.) -/
theorem tail_weight_quart_le {m T : ℝ} (hm : 4 ≤ m) (hT : 2 * m ^ 2 ≤ T) :
    (1 / 4) * (1 + m) ^ 4 / T ^ 2 ≤ 625 / 4096 := by
  have hTpos : (0 : ℝ) < T := by nlinarith
  have hT2 : (0 : ℝ) < T ^ 2 := by positivity
  have hquart : (4 * (1 + m)) ^ 4 ≤ (5 * m) ^ 4 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 4
  have hm4 : 4 * m ^ 4 ≤ T ^ 2 := by nlinarith
  rw [div_le_iff₀ hT2]
  nlinarith [hquart, hm4, pow_nonneg (by linarith : (0:ℝ) ≤ 1 + m) 4]

/-- `4 ≤ 2^{(k-1)/2}` for `k ≥ 5` (integer halving). -/
theorem four_le_two_pow_half {k : ℕ} (hk : 5 ≤ k) : (4 : ℝ) ≤ 2 ^ ((k - 1) / 2) := by
  have hj : 2 ≤ (k - 1) / 2 := by omega
  calc (4 : ℝ) = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ ((k - 1) / 2) := pow_le_pow_right₀ (by norm_num) hj

/-- `2·(2^{(k-1)/2})² ≤ 2^k` (integer halving loses at most a factor `2` at even `k`). -/
theorem two_mul_sq_two_pow_half_le {k : ℕ} (hk : 1 ≤ k) :
    2 * ((2 : ℝ) ^ ((k - 1) / 2)) ^ 2 ≤ 2 ^ k := by
  have hexp : 2 * ((k - 1) / 2) + 1 ≤ k := by omega
  calc 2 * ((2 : ℝ) ^ ((k - 1) / 2)) ^ 2 = 2 ^ (2 * ((k - 1) / 2) + 1) := by
        rw [pow_succ, ← pow_mul, Nat.mul_comm]
        ring
    _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hexp

/-- The `|β| ≥ 5` coefficients are dominated by their `|β| = 5` values (Appendix D:
the constants `25/32` and `5⁴/4⁶`), in the paper's integer-halving phrasing. -/
theorem tail_weight_le (k : ℕ) (hk : 5 ≤ k) :
    (1 + 2 ^ ((k - 1) / 2) : ℝ) ^ 2 / 2 ^ k ≤ 25 / 32 ∧
      (1 / 4) * (1 + 2 ^ ((k - 1) / 2) : ℝ) ^ 4 / 4 ^ k ≤ 625 / 4096 := by
  have hm : (4 : ℝ) ≤ 2 ^ ((k - 1) / 2) := four_le_two_pow_half hk
  have hT : 2 * ((2 : ℝ) ^ ((k - 1) / 2)) ^ 2 ≤ 2 ^ k :=
    two_mul_sq_two_pow_half_le (by omega)
  have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  refine ⟨tail_weight_sq_le hm hT, ?_⟩
  rw [h4]
  exact tail_weight_quart_le hm hT

/-- The sharp form of `tail_weight_le`: `γ_β ≤ √(2^{|β|-1})` is the correct general `γ_β` estimate
(see the note in `PCP.HarshaSudan.Inner.gammaCoef_card_ge_five_le`), and it still yields the paper's
constants `25/32` and `5⁴/4⁶` for `|β| ≥ 5`, with equality at `|β| = 5`. -/
theorem tail_weight_sqrt_le (k : ℕ) (hk : 5 ≤ k) :
    (1 + Real.sqrt (2 ^ (k - 1))) ^ 2 / 2 ^ k ≤ 25 / 32 ∧
      (1 / 4) * (1 + Real.sqrt (2 ^ (k - 1))) ^ 4 / 4 ^ k ≤ 625 / 4096 := by
  have hnn : (0 : ℝ) ≤ 2 ^ (k - 1) := by positivity
  have hsq : Real.sqrt ((2 : ℝ) ^ (k - 1)) ^ 2 = 2 ^ (k - 1) := Real.sq_sqrt hnn
  have hm : (4 : ℝ) ≤ Real.sqrt (2 ^ (k - 1)) := by
    have h16 : (16 : ℝ) ≤ 2 ^ (k - 1) := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc (4 : ℝ) = Real.sqrt 16 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (2 ^ (k - 1)) := Real.sqrt_le_sqrt h16
  have hT : 2 * Real.sqrt ((2 : ℝ) ^ (k - 1)) ^ 2 ≤ 2 ^ k := by
    rw [hsq]
    have : (2 : ℝ) * 2 ^ (k - 1) = 2 ^ (k - 1 + 1) := by rw [pow_succ]; ring
    rw [this, show k - 1 + 1 = k by omega]
  have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  refine ⟨tail_weight_sq_le hm hT, ?_⟩
  rw [h4]
  exact tail_weight_quart_le hm hT

/-! ## The bound (4) -/

section Bound

variable {p : ℕ} {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜] {C : (Fin p → 𝒜) → Bool}

/-! ### The Boolean-AND character kernel

The next lemmas are the finite-sum calculation used by the paper's equation (4).  They keep
the Fourier modes intact until the shared `f` average has produced the `Bcoef` diagonal. -/

theorem avg_pi_prod {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X]
    (f : ι → X → ℝ) :
    Probability.avg (fun x : ι → X => ∏ i, f i (x i)) = ∏ i, Probability.avg (f i) := by
  classical
  simp only [Probability.avg, Fintype.card_pi, Nat.cast_prod]
  rw [← Fintype.piFinset_univ]
  have hsum := Finset.sum_prod_piFinset (s := (Finset.univ : Finset X)) f
  rw [hsum]
  rw [← Finset.prod_div_distrib]

theorem pow_ratio_of_card_filter {n k l : ℕ} (hkl : k + l = n) (hk : k ≤ n) :
    ((2 : ℝ) ^ k * 4 ^ l) / ((2 : ℝ) ^ n * (2 : ℝ) ^ n) = 1 / 2 ^ k := by
  have hl : l = n - k := by omega
  subst hl
  have h4 : (4 : ℝ) ^ (n - k) = (2 : ℝ) ^ (2 * (n - k)) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [h4]
  have hexp : k + 2 * (n - k) = 2 * n - k := by omega
  have hden : (2 : ℝ) ^ n * 2 ^ n = 2 ^ (2 * n) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hden, ← pow_add, hexp]
  field_simp
  rw [← pow_add]
  congr 1
  omega

theorem chiB_eq_prod_univ (S : Finset 𝒜) (s : 𝒜 → Bool) :
    chiB S s = ∏ i : 𝒜, (if i ∈ S then signOf (s i) else 1) := by
  classical
  rw [chiB_apply, ← Finset.prod_filter]
  simp

theorem andChar_local_sum {I : Type*} [Fintype I] [DecidableEq I]
    (β α δ : Finset I) (i : I) :
    (∑ z : Bool × Bool,
      (if i ∈ β then signOf (z.1 && z.2) else 1) *
        (if i ∈ α then signOf z.1 else 1) *
        (if i ∈ δ then signOf z.2 else 1)) =
      if i ∈ β then (if i ∈ α ∧ i ∈ δ then (-2 : ℝ) else 2)
      else if i ∈ α ∨ i ∈ δ then 0 else 4 := by
  classical
  by_cases hb : i ∈ β <;> by_cases ha : i ∈ α <;> by_cases hd : i ∈ δ <;>
    simp [hb, ha, hd, signOf, Fintype.sum_prod_type] <;> norm_num

theorem andChar_sum_reindex {I : Type*} [Fintype I] [DecidableEq I]
    (β α δ : Finset I) :
    (∑ z : (I → Bool) × (I → Bool),
      chiB β (fun i => z.1 i && z.2 i) * chiB α z.1 * chiB δ z.2) =
      ∑ t : I → Bool × Bool,
        ∏ i : I,
          (if i ∈ β then signOf ((t i).1 && (t i).2) else 1) *
          (if i ∈ α then signOf (t i).1 else 1) *
          (if i ∈ δ then signOf (t i).2 else 1) := by
  classical
  let e := (Equiv.arrowProdEquivProdArrow I (fun _ => Bool) (fun _ => Bool)).symm
  have h := Fintype.sum_equiv e
    (fun z : (I → Bool) × (I → Bool) =>
      chiB β (fun i => z.1 i && z.2 i) * chiB α z.1 * chiB δ z.2)
    (fun t : I → Bool × Bool =>
      ∏ i : I,
        (if i ∈ β then signOf ((t i).1 && (t i).2) else 1) *
        (if i ∈ α then signOf (t i).1 else 1) *
        (if i ∈ δ then signOf (t i).2 else 1)) ?_
  · exact h
  intro z
  rw [chiB_eq_prod_univ, chiB_eq_prod_univ, chiB_eq_prod_univ]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rfl

theorem andCharAvg_single {I : Type*} [Fintype I] [DecidableEq I]
    (β α : Finset I) :
    Probability.avg (fun z : (I → Bool) × (I → Bool) =>
      chiB β (fun i => z.1 i && z.2 i) * chiB α z.1) =
      if α ⊆ β then 1 / 2 ^ β.card else 0 := by
  classical
  have hrewrite :
      (fun z : (I → Bool) × (I → Bool) =>
        chiB β (fun i => z.1 i && z.2 i) * chiB α z.1) =
      (fun z : (I → Bool) × (I → Bool) =>
        chiB β (fun i => z.1 i && z.2 i) * chiB α z.1 * chiB (∅ : Finset I) z.2) := by
    funext z
    simp
  rw [hrewrite]
  unfold Probability.avg
  rw [andChar_sum_reindex β α ∅]
  rw [← Fintype.piFinset_univ]
  have hsum := Finset.sum_prod_piFinset
    (s := (Finset.univ : Finset (Bool × Bool)))
    (fun i : I => fun t : Bool × Bool =>
      (if i ∈ β then signOf (t.1 && t.2) else 1) *
      (if i ∈ α then signOf t.1 else 1) *
      (if i ∈ (∅ : Finset I) then signOf t.2 else 1))
  rw [hsum]
  simp only [Fintype.card_prod, Nat.cast_mul, card_cube]
  by_cases hα : α ⊆ β
  · rw [ite_eq_left hα]
    have hpoint : ∀ i : I,
        (if i ∈ β then (2 : ℝ) else if i ∈ α then 0 else 4) =
          (if i ∈ β then (2 : ℝ) else 4) := by
      intro j
      by_cases hj : j ∈ β
      · simp [hj]
      · have hjα : j ∉ α := fun hja => hj (hα hja)
        simp [hj, hjα]
    have hprod :
        (∏ i : I,
          ∑ z : Bool × Bool,
            (if i ∈ β then signOf (z.1 && z.2) else 1) *
              (if i ∈ α then signOf z.1 else 1) *
              (if i ∈ (∅ : Finset I) then signOf z.2 else 1)) =
          (2 : ℝ) ^ β.card *
            4 ^ ((Finset.univ.filter (fun j : I => ¬ j ∈ β)).card) := by
      calc
        _ = ∏ i : I, if i ∈ β then (2 : ℝ) else 4 := by
          apply Finset.prod_congr rfl
          intro i hi
          rw [andChar_local_sum β α ∅ i]
          simpa using hpoint i
        _ = _ := by
          rw [Finset.prod_ite]
          have hfilter : (Finset.univ.filter (fun j : I => j ∈ β)) = β := by
            ext j
            simp
          rw [hfilter]
          simp only [Finset.prod_const]
    rw [hprod]
    have hcard0 :=
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset I))
        (fun j : I => j ∈ β)
    have hfilter : (Finset.univ.filter (fun j : I => j ∈ β)) = β := by
      ext j
      simp
    rw [hfilter] at hcard0
    have hcard :
        β.card + (Finset.univ.filter (fun j : I => ¬ j ∈ β)).card = Fintype.card I := by
      simpa using hcard0
    have hle : β.card ≤ Fintype.card I := by omega
    rw [pow_ratio_of_card_filter hcard hle]
  · rw [ite_eq_right hα]
    obtain ⟨j, hjα, hjβ⟩ := Finset.not_subset.mp hα
    have hprod :
        (∏ i : I,
          ∑ z : Bool × Bool,
            (if i ∈ β then signOf (z.1 && z.2) else 1) *
              (if i ∈ α then signOf z.1 else 1) *
              (if i ∈ (∅ : Finset I) then signOf z.2 else 1)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      rw [andChar_local_sum]
      simp [hjβ, hjα]
    rw [hprod]
    simp

theorem andCharAvg_double_abs_le {I : Type*} [Fintype I] [DecidableEq I]
    (β α δ : Finset I) :
    |Probability.avg (fun z : (I → Bool) × (I → Bool) =>
      chiB β (fun i => z.1 i && z.2 i) * chiB α z.1 * chiB δ z.2)| ≤
      1 / 2 ^ β.card := by
  classical
  unfold Probability.avg
  rw [andChar_sum_reindex β α δ]
  rw [← Fintype.piFinset_univ]
  have hsum := Finset.sum_prod_piFinset
    (s := (Finset.univ : Finset (Bool × Bool)))
    (fun i : I => fun t : Bool × Bool =>
      (if i ∈ β then signOf (t.1 && t.2) else 1) *
      (if i ∈ α then signOf t.1 else 1) *
      (if i ∈ δ then signOf t.2 else 1))
  rw [hsum]
  simp only [Fintype.card_prod, Nat.cast_mul, card_cube]
  by_cases hα : α ⊆ β
  · by_cases hδ : δ ⊆ β
    · have hpoint : ∀ i : I,
          |if i ∈ β then (if i ∈ α ∧ i ∈ δ then (-2 : ℝ) else 2)
            else if i ∈ α ∨ i ∈ δ then 0 else 4| =
            (if i ∈ β then (2 : ℝ) else 4) := by
        intro i
        by_cases hi : i ∈ β
        · by_cases hia : i ∈ α <;> by_cases hid : i ∈ δ <;>
            simp [hi, hia, hid]
        · have hia : i ∉ α := fun hia => hi (hα hia)
          have hid : i ∉ δ := fun hid => hi (hδ hid)
          simp [hi, hia, hid]
      have habsprod :
          |∏ i : I,
            ∑ z : Bool × Bool,
              (if i ∈ β then signOf (z.1 && z.2) else 1) *
                (if i ∈ α then signOf z.1 else 1) *
                (if i ∈ δ then signOf z.2 else 1)| =
            (2 : ℝ) ^ β.card *
              4 ^ ((Finset.univ.filter (fun j : I => ¬ j ∈ β)).card) := by
        calc
          _ = ∏ i : I, |∑ z : Bool × Bool,
              (if i ∈ β then signOf (z.1 && z.2) else 1) *
                (if i ∈ α then signOf z.1 else 1) *
                (if i ∈ δ then signOf z.2 else 1)| := by
            induction (Finset.univ : Finset I) using Finset.induction with
            | empty => simp
            | @insert a s ha ih =>
                simp only [Finset.prod_insert ha, abs_mul, ih]
          _ = ∏ i : I, if i ∈ β then (2 : ℝ) else 4 := by
            apply Finset.prod_congr rfl
            intro i hi
            rw [andChar_local_sum β α δ i]
            simpa using hpoint i
          _ = _ := by
            rw [Finset.prod_ite]
            have hfilter : (Finset.univ.filter (fun j : I => j ∈ β)) = β := by
              ext j
              simp
            rw [hfilter]
            simp only [Finset.prod_const]
      rw [abs_div, habsprod]
      have hcard0 :=
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset I))
          (fun j : I => j ∈ β)
      have hfilter : (Finset.univ.filter (fun j : I => j ∈ β)) = β := by
        ext j
        simp
      rw [hfilter] at hcard0
      have hcard :
          β.card + (Finset.univ.filter (fun j : I => ¬ j ∈ β)).card = Fintype.card I := by
        simpa using hcard0
      have hle : β.card ≤ Fintype.card I := by omega
      have hden : 0 ≤ (2 : ℝ) ^ Fintype.card I * 2 ^ Fintype.card I := by positivity
      rw [abs_of_nonneg hden, pow_ratio_of_card_filter hcard hle]
    · obtain ⟨j, hjδ, hjβ⟩ := Finset.not_subset.mp hδ
      have hprod :
          (∏ i : I,
            ∑ z : Bool × Bool,
              (if i ∈ β then signOf (z.1 && z.2) else 1) *
                (if i ∈ α then signOf z.1 else 1) *
                (if i ∈ δ then signOf z.2 else 1)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        rw [andChar_local_sum]
        simp [hjβ, hjδ]
      rw [hprod]
      simp
  · obtain ⟨j, hjα, hjβ⟩ := Finset.not_subset.mp hα
    have hprod :
        (∏ i : I,
          ∑ z : Bool × Bool,
            (if i ∈ β then signOf (z.1 && z.2) else 1) *
              (if i ∈ α then signOf z.1 else 1) *
              (if i ∈ δ then signOf z.2 else 1)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      rw [andChar_local_sum]
      simp [hjβ, hjα]
    rw [hprod]
    simp

/-! ### The pointwise-AND character expansion and the kernel of `B` -/

/-- The single-coordinate Fourier expansion of Boolean AND in the paper's sign convention. -/
theorem signOf_and_eq (a b : Bool) :
    signOf (a && b) =
      (1 + signOf a + signOf b - signOf a * signOf b) / 2 := by
  cases a <;> cases b <;> norm_num [signOf]

/-- Exact Fourier expansion of the pointwise-AND character.  This is the source of the
`2 ^ (-|β|)` factor and the two powerset sums in equation (4). -/
theorem chiB_pointwiseAnd_expand {I : Type*} [Fintype I] [DecidableEq I]
    (β : Finset I) (g h : I → Bool) :
    chiB β (fun i => g i && h i) =
      (1 / 2 : ℝ) ^ β.card *
        ∑ α ∈ β.powerset, ∑ δ ∈ β.powerset,
          (-1 : ℝ) ^ (α ∩ δ).card * chiB α g * chiB δ h := by
  classical
  induction β using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [chiB_apply, Finset.prod_insert ha, signOf_and_eq]
      change ((1 + signOf (g a) + signOf (h a) - signOf (g a) * signOf (h a)) / 2) *
        chiB s (fun i => g i && h i) = _
      rw [ih, Finset.card_insert_of_notMem ha, pow_succ]
      rw [Finset.powerset_insert s a]
      let P := s.powerset
      let S0 := ∑ u ∈ P, ∑ v ∈ P,
        (-1 : ℝ) ^ (u ∩ v).card * chiB u g * chiB v h
      have hnot : ∀ {u : Finset I}, u ∈ P → a ∉ u := by
        intro u hu hau
        exact ha (Finset.mem_powerset.mp hu hau)
      have hd : Disjoint P (P.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro t ht ht'
        obtain ⟨u, hu, hut⟩ := Finset.mem_image.mp ht'
        subst t
        exact hnot ht (Finset.mem_insert_self a u)
      have hinj : Set.InjOn (insert a) (P : Set (Finset I)) := by
        intro u hu v hv huv
        have he := congrArg (fun t : Finset I => t.erase a) huv
        simpa [Finset.erase_insert (hnot hu), Finset.erase_insert (hnot hv)] using he
      have hchi_g : ∀ {u : Finset I}, u ∈ P →
          chiB (insert a u) g = signOf (g a) * chiB u g := by
        intro u hu
        rw [chiB_apply, Finset.prod_insert (hnot hu)]
        rfl
      have hchi_h : ∀ {u : Finset I}, u ∈ P →
          chiB (insert a u) h = signOf (h a) * chiB u h := by
        intro u hu
        rw [chiB_apply, Finset.prod_insert (hnot hu)]
        rfl
      have hinter_right : ∀ {u v : Finset I}, u ∈ P → v ∈ P →
          u ∩ insert a v = u ∩ v := by
        intro u v hu hv
        ext z
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · intro hz
          exact ⟨hz.1, hz.2.resolve_left (fun hza => hnot hu (hza ▸ hz.1))⟩
        · intro hz
          exact ⟨hz.1, Or.inr hz.2⟩
      have hinter_left : ∀ {u v : Finset I}, u ∈ P → v ∈ P →
          insert a u ∩ v = u ∩ v := by
        intro u v hu hv
        ext z
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · intro hz
          exact ⟨hz.1.resolve_left (fun hza => hnot hv (hza ▸ hz.2)), hz.2⟩
        · intro hz
          exact ⟨Or.inr hz.1, hz.2⟩
      have hinter_both : ∀ {u v : Finset I}, u ∈ P → v ∈ P →
          insert a u ∩ insert a v = insert a (u ∩ v) := by
        intro u v hu hv
        ext z
        simp only [Finset.mem_inter, Finset.mem_insert]
        aesop
      have h01 :
          (∑ u ∈ P, ∑ v ∈ P,
            (-1 : ℝ) ^ (u ∩ insert a v).card * chiB u g * chiB (insert a v) h) =
            signOf (h a) * S0 := by
        calc
          _ = ∑ u ∈ P, ∑ v ∈ P,
              signOf (h a) * ((-1 : ℝ) ^ (u ∩ v).card * chiB u g * chiB v h) := by
                apply Finset.sum_congr rfl
                intro u hu
                apply Finset.sum_congr rfl
                intro v hv
                rw [hinter_right hu hv, hchi_h hv]
                ring
          _ = signOf (h a) * S0 := by
                unfold S0
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro u hu
                exact (Finset.mul_sum P
                  (fun v => (-1 : ℝ) ^ (u ∩ v).card * chiB u g * chiB v h)
                  (signOf (h a))).symm
      have h10 :
          (∑ u ∈ P, ∑ v ∈ P,
            (-1 : ℝ) ^ (insert a u ∩ v).card * chiB (insert a u) g * chiB v h) =
            signOf (g a) * S0 := by
        calc
          _ = ∑ u ∈ P, ∑ v ∈ P,
              signOf (g a) * ((-1 : ℝ) ^ (u ∩ v).card * chiB u g * chiB v h) := by
                apply Finset.sum_congr rfl
                intro u hu
                apply Finset.sum_congr rfl
                intro v hv
                rw [hinter_left hu hv, hchi_g hu]
                ring
          _ = signOf (g a) * S0 := by
                unfold S0
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro u hu
                exact (Finset.mul_sum P
                  (fun v => (-1 : ℝ) ^ (u ∩ v).card * chiB u g * chiB v h)
                  (signOf (g a))).symm
      have h11 :
          (∑ u ∈ P, ∑ v ∈ P,
            (-1 : ℝ) ^ (insert a u ∩ insert a v).card *
              chiB (insert a u) g * chiB (insert a v) h) =
            -(signOf (g a) * signOf (h a)) * S0 := by
        calc
          _ = ∑ u ∈ P, ∑ v ∈ P,
              (-(signOf (g a) * signOf (h a))) *
                ((-1 : ℝ) ^ (u ∩ v).card * chiB u g * chiB v h) := by
                apply Finset.sum_congr rfl
                intro u hu
                apply Finset.sum_congr rfl
                intro v hv
                rw [hinter_both hu hv,
                  Finset.card_insert_of_notMem (fun hau => hnot hu (Finset.mem_inter.mp hau).1),
                  pow_succ, hchi_g hu, hchi_h hv]
                ring
          _ = -(signOf (g a) * signOf (h a)) * S0 := by
                unfold S0
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro u hu
                exact (Finset.mul_sum P
                  (fun v => (-1 : ℝ) ^ (u ∩ v).card * chiB u g * chiB v h)
                  (-(signOf (g a) * signOf (h a)))).symm
      simp only [show s.powerset = P from rfl]
      simp only [Finset.sum_union hd, Finset.sum_image hinj, Finset.sum_add_distrib]
      rw [show
        (∑ u ∈ P, ∑ v ∈ P,
          (-1 : ℝ) ^ (u ∩ v).card * chiB u g * chiB v h) = S0 from rfl,
        h01, h10, h11]
      ring

/-- The exact bilinear Fourier identity for the pointwise-AND character.  This is equation (4)'s
single `(g₁,g₂)` kernel before specializing `F,G` to the oracle `B`. -/
def andCorrelation {I : Type*} [Fintype I] [DecidableEq I]
    (F G : (I → Bool) → ℝ) (β : Finset I) : ℝ :=
  expect (fun g => expect (fun h =>
    F g * G h * chiB β (fun i => g i && h i)))

theorem andCorrelation_eq {I : Type*} [Fintype I] [DecidableEq I]
    (F G : (I → Bool) → ℝ) (β : Finset I) :
    andCorrelation F G β =
      (1 / 2 : ℝ) ^ β.card *
        ∑ α ∈ β.powerset, ∑ δ ∈ β.powerset,
          (-1 : ℝ) ^ (α ∩ δ).card * fourierCoeff F α * fourierCoeff G δ := by
  classical
  unfold andCorrelation
  have hpoint : (fun g => expect (fun h =>
      F g * G h * chiB β (fun i => g i && h i))) =
      (fun g => expect (fun h =>
        ∑ α ∈ β.powerset, ∑ δ ∈ β.powerset,
          ((1 / 2 : ℝ) ^ β.card * (-1 : ℝ) ^ (α ∩ δ).card) *
            (F g * chiB α g) * (G h * chiB δ h))) := by
    funext g
    congr 1
    funext h
    rw [chiB_pointwiseAnd_expand]
    simp only [Finset.mul_sum]
    ring_nf
  rw [hpoint]
  have hinner : ∀ g,
      expect (fun h =>
        ∑ α ∈ β.powerset, ∑ δ ∈ β.powerset,
          ((1 / 2 : ℝ) ^ β.card * (-1 : ℝ) ^ (α ∩ δ).card) *
            (F g * chiB α g) * (G h * chiB δ h)) =
        ∑ α ∈ β.powerset, ∑ δ ∈ β.powerset,
          ((1 / 2 : ℝ) ^ β.card * (-1 : ℝ) ^ (α ∩ δ).card) *
            (F g * chiB α g) * fourierCoeff G δ := by
    intro g
    rw [expect_sum]
    apply Finset.sum_congr rfl
    intro α hα
    rw [expect_sum]
    apply Finset.sum_congr rfl
    intro δ hδ
    rw [show
      (fun h =>
        ((1 / 2 : ℝ) ^ β.card * (-1 : ℝ) ^ (α ∩ δ).card) *
          (F g * chiB α g) * (G h * chiB δ h)) =
        (fun h =>
          (((1 / 2 : ℝ) ^ β.card * (-1 : ℝ) ^ (α ∩ δ).card) *
            (F g * chiB α g)) * (G h * chiB δ h)) by
          funext h
          ring,
      expect_const_mul]
    rfl
  simp_rw [hinner]
  rw [expect_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α hα
  rw [expect_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro δ hδ
  rw [show
    (fun g =>
      ((1 / 2 : ℝ) ^ β.card * (-1 : ℝ) ^ (α ∩ δ).card) *
        (F g * chiB α g) * fourierCoeff G δ) =
      (fun g =>
        (((1 / 2 : ℝ) ^ β.card * (-1 : ℝ) ^ (α ∩ δ).card) *
          fourierCoeff G δ) * (F g * chiB α g)) by
        funext g
        ring,
    expect_const_mul]
  unfold fourierCoeff
  ring

/-- The `(g₁,g₂)` kernel of the oracle `B` in the first linear term of ACC. -/
def andKernel (O : Oracles C) (β : Finset (SatSet C)) : ℝ :=
  expect (fun g₁ => expect (fun g₂ =>
    signOf (O.B g₁ && O.B g₂) * chiB β (fun x => g₁ x && g₂ x)))

theorem andKernel_eq (O : Oracles C) (β : Finset (SatSet C)) :
    andKernel O β = (1 / 2) *
      (andCorrelation (fun _ => 1) (fun _ => 1) β +
        andCorrelation (fun g => signOf (O.B g)) (fun _ => 1) β +
        andCorrelation (fun _ => 1) (fun g => signOf (O.B g)) β -
        andCorrelation (fun g => signOf (O.B g)) (fun g => signOf (O.B g)) β) := by
  classical
  have eadd (F G : (SatSet C → Bool) → ℝ) :
      expect (fun x => F x + G x) = expect F + expect G := by
    unfold expect
    rw [Finset.sum_add_distrib]
    ring
  have esub (F G : (SatSet C → Bool) → ℝ) :
      expect (fun x => F x - G x) = expect F - expect G := by
    unfold expect
    rw [Finset.sum_sub_distrib]
    ring
  have emul (c : ℝ) (F : (SatSet C → Bool) → ℝ) :
      expect (fun x => c * F x) = c * expect F := expect_const_mul c F
  have expect₂_four (F₀ F₁ F₂ F₃ :
      (SatSet C → Bool) → (SatSet C → Bool) → ℝ) :
      expect (fun g₁ => expect (fun g₂ =>
        (1 / 2) * (F₀ g₁ g₂ + F₁ g₁ g₂ + F₂ g₁ g₂ - F₃ g₁ g₂))) =
        (1 / 2) *
          (expect (fun g₁ => expect (fun g₂ => F₀ g₁ g₂)) +
            expect (fun g₁ => expect (fun g₂ => F₁ g₁ g₂)) +
            expect (fun g₁ => expect (fun g₂ => F₂ g₁ g₂)) -
            expect (fun g₁ => expect (fun g₂ => F₃ g₁ g₂))) := by
    have hinner : ∀ g₁,
        expect (fun g₂ =>
          (1 / 2) * (F₀ g₁ g₂ + F₁ g₁ g₂ + F₂ g₁ g₂ - F₃ g₁ g₂)) =
          (1 / 2) *
            (expect (fun g₂ => F₀ g₁ g₂) + expect (fun g₂ => F₁ g₁ g₂) +
              expect (fun g₂ => F₂ g₁ g₂) - expect (fun g₂ => F₃ g₁ g₂)) := by
      intro g₁
      rw [emul, esub, eadd, eadd]
    simp_rw [hinner]
    rw [emul, esub, eadd, eadd]
  unfold andKernel
  calc
    expect (fun g₁ => expect (fun g₂ =>
      signOf (O.B g₁ && O.B g₂) * chiB β (fun x => g₁ x && g₂ x))) =
        expect (fun g₁ => expect (fun g₂ => (1 / 2) *
          (chiB β (fun x => g₁ x && g₂ x) +
            signOf (O.B g₁) * chiB β (fun x => g₁ x && g₂ x) +
            signOf (O.B g₂) * chiB β (fun x => g₁ x && g₂ x) -
            signOf (O.B g₁) * signOf (O.B g₂) *
              chiB β (fun x => g₁ x && g₂ x)))) := by
      congr 1
      funext g₁
      congr 1
      funext g₂
      rw [signOf_and_eq]
      ring
    _ = _ := by
      rw [expect₂_four]
      simp [andCorrelation]

/-- Equation (4)'s Boolean-AND kernel estimate.  The four Fourier pieces of `signOf (B g₁ &&
B g₂)` contribute respectively `1`, `γ_β`, `γ_β`, and `γ_β²`. -/
theorem abs_andKernel_le (O : Oracles C) (β : Finset (SatSet C)) :
    |andKernel O β| ≤ (1 + gammaCoef O β) ^ 2 / (2 * 2 ^ β.card) := by
  classical
  let one : (SatSet C → Bool) → ℝ := fun _ => 1
  let b : (SatSet C → Bool) → ℝ := fun g => signOf (O.B g)
  let P := β.powerset
  let q : ℝ := (1 / 2) ^ β.card
  have hcorr : ∀ F G : (SatSet C → Bool) → ℝ,
      |andCorrelation F G β| ≤
        q * (∑ α ∈ P, |fourierCoeff F α|) * (∑ δ ∈ P, |fourierCoeff G δ|) := by
    intro F G
    rw [andCorrelation_eq]
    have hq : |(1 / 2 : ℝ) ^ β.card| = q := by
      unfold q
      rw [abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [abs_mul, hq]
    simp only [show β.powerset = P from rfl]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ q)
    calc
      |∑ α ∈ P, ∑ δ ∈ P,
          (-1 : ℝ) ^ (α ∩ δ).card * fourierCoeff F α * fourierCoeff G δ| ≤
          ∑ α ∈ P, |∑ δ ∈ P,
            (-1 : ℝ) ^ (α ∩ δ).card * fourierCoeff F α * fourierCoeff G δ| :=
        Finset.abs_sum_le_sum_abs _ P
      _ ≤ ∑ α ∈ P, ∑ δ ∈ P,
          |(-1 : ℝ) ^ (α ∩ δ).card * fourierCoeff F α * fourierCoeff G δ| := by
        apply Finset.sum_le_sum
        intro α hα
        exact Finset.abs_sum_le_sum_abs _ P
      _ = (∑ α ∈ P, |fourierCoeff F α|) *
          (∑ δ ∈ P, |fourierCoeff G δ|) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro α hα
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro δ hδ
        rw [abs_mul, abs_mul, abs_neg_one_pow, one_mul]
  have honeCoeff : ∀ α : Finset (SatSet C),
      fourierCoeff one α = if α = ∅ then 1 else 0 := by
    intro α
    have hone : one = chiB (∅ : Finset (SatSet C)) := by
      funext g
      simp [one]
    rw [hone, fourierCoeff_chiB]
    by_cases hα : α = ∅
    · subst α
      simp
    · simp [hα, Ne.symm hα]
  have honeSum : (∑ α ∈ P, |fourierCoeff one α|) = 1 := by
    rw [Finset.sum_eq_single ∅]
    · simp [honeCoeff]
    · intro α hα hne
      simp [honeCoeff, hne]
    · intro hempty
      exact (hempty (Finset.mem_powerset.mpr (Finset.empty_subset _))).elim
  have hbSum : (∑ α ∈ P, |fourierCoeff b α|) = gammaCoef O β := by
    rfl
  have h00 := hcorr one one
  have hb0 := hcorr b one
  have h0b := hcorr one b
  have hbb := hcorr b b
  rw [honeSum] at h00 hb0 h0b
  rw [hbSum] at hb0 h0b hbb
  have h00' : |andCorrelation one one β| ≤ q := by simpa using h00
  have hb0' : |andCorrelation b one β| ≤ q * gammaCoef O β := by simpa using hb0
  have h0b' : |andCorrelation one b β| ≤ q * gammaCoef O β := by simpa using h0b
  have hq0 : 0 ≤ q := by positivity
  have hγ0 : 0 ≤ gammaCoef O β := gammaCoef_nonneg O β
  have htri :
      |andCorrelation one one β + andCorrelation b one β + andCorrelation one b β -
          andCorrelation b b β| ≤
        |andCorrelation one one β| + |andCorrelation b one β| +
          |andCorrelation one b β| + |andCorrelation b b β| := by
    calc
      |andCorrelation one one β + andCorrelation b one β + andCorrelation one b β -
          andCorrelation b b β| ≤
          |andCorrelation one one β + andCorrelation b one β + andCorrelation one b β| +
            |andCorrelation b b β| := abs_sub _ _
      _ ≤ (|andCorrelation one one β + andCorrelation b one β| +
            |andCorrelation one b β|) + |andCorrelation b b β| := by
        gcongr
        exact abs_add_le _ _
      _ ≤ |andCorrelation one one β| + |andCorrelation b one β| +
            |andCorrelation one b β| + |andCorrelation b b β| := by
        gcongr
        exact abs_add_le _ _
  rw [andKernel_eq]
  change |(1 / 2) *
      (andCorrelation one one β + andCorrelation b one β + andCorrelation one b β -
        andCorrelation b b β)| ≤ _
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    (1 / 2) * |andCorrelation one one β + andCorrelation b one β +
        andCorrelation one b β - andCorrelation b b β| ≤
        (1 / 2) * (|andCorrelation one one β| + |andCorrelation b one β| +
          |andCorrelation one b β| + |andCorrelation b b β|) := by
      gcongr
    _ ≤ (1 / 2) *
        (q + q * gammaCoef O β + q * gammaCoef O β +
          q * gammaCoef O β * gammaCoef O β) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      linarith [h00', hb0', h0b', hbb]
    _ = (1 + gammaCoef O β) ^ 2 / (2 * 2 ^ β.card) := by
      unfold q
      rw [one_div_pow]
      field_simp
      ring

/-! ### The two exact Fourier collapses in equation (4) -/

/-- Averaging two translates of the same Boolean-cube function over their shared uniform input
produces the Fourier autocorrelation diagonal.  This is the first irreversible step in the
derivation of equation (4). -/
theorem avg_signAutocorrelation_eq {I : Type*} [Fintype I] [DecidableEq I]
    (b : (I → Bool) → ℝ) (q : I → Bool) :
    expect (fun f => b f * b (fun x => Bool.xor (f x) (q x))) =
      ∑ β : Finset I, fourierCoeff b β ^ 2 * chiB β q := by
  have hchiXor (β : Finset I) (f q : I → Bool) :
      chiB β (fun x => Bool.xor (f x) (q x)) = chiB β f * chiB β q := by
    rw [chiB_apply, chiB_apply, chiB_apply, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro x _hx
    exact signOf_xor _ _
  have hinv : ∀ f : I → Bool,
      b (fun x => Bool.xor (f x) (q x)) =
        ∑ β : Finset I, fourierCoeff b β *
          chiB β (fun x => Bool.xor (f x) (q x)) := by
    intro f
    exact (fourier_inversion b _).symm
  simp_rw [hinv]
  have hrearr : (fun f : I → Bool =>
      b f * ∑ β : Finset I, fourierCoeff b β *
        chiB β (fun x => Bool.xor (f x) (q x))) =
      fun f => ∑ β : Finset I,
        (fourierCoeff b β * chiB β q) * (b f * chiB β f) := by
    funext f
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro β _hβ
    rw [hchiXor]
    ring
  rw [hrearr]
  rw [expect_sum (I := I) (Finset.univ : Finset (Finset I))
    (fun β f => (fourierCoeff b β * chiB β q) * (b f * chiB β f))]
  apply Finset.sum_congr rfl
  intro β _hβ
  rw [expect_const_mul]
  change (fourierCoeff b β * chiB β q) * fourierCoeff b β =
    fourierCoeff b β ^ 2 * chiB β q
  ring

/-- The two-translate form of the Fourier autocorrelation diagonal. The cross term of `ACC`
uses this with the shifts of its two linear factors; their common projected query then cancels
characterwise. -/
theorem avg_signTwoTranslates_eq {I : Type*} [Fintype I] [DecidableEq I]
    (b : (I → Bool) → ℝ) (q₁ q₂ : I → Bool) :
    expect (fun f => b (fun x => Bool.xor (f x) (q₁ x)) *
      b (fun x => Bool.xor (f x) (q₂ x))) =
      ∑ β : Finset I, fourierCoeff b β ^ 2 * chiB β q₁ * chiB β q₂ := by
  let e : (I → Bool) ≃ (I → Bool) :=
    { toFun := fun f x => Bool.xor (f x) (q₁ x)
      invFun := fun f x => Bool.xor (f x) (q₁ x)
      left_inv := by intro f; funext x; simp
      right_inv := by intro f; funext x; simp }
  let q : I → Bool := fun x => Bool.xor (q₁ x) (q₂ x)
  have he := Probability.avg_equiv e (fun f : I → Bool =>
    b f * b (fun x => Bool.xor (f x) (q x)))
  have hleft : (fun f : I → Bool =>
      b (e f) * b (fun x => Bool.xor ((e f) x) (q x))) =
      fun f => b (fun x => Bool.xor (f x) (q₁ x)) *
        b (fun x => Bool.xor (f x) (q₂ x)) := by
    funext f
    congr 2
    funext x
    dsimp [e, q]
    cases f x <;> cases q₁ x <;> cases q₂ x <;> rfl
  rw [hleft] at he
  change Probability.avg _ = _
  rw [he]
  change expect (fun f => b f * b (fun x => Bool.xor (f x) (q x))) = _
  rw [avg_signAutocorrelation_eq]
  apply Finset.sum_congr rfl
  intro β _hβ
  have hchi : chiB β q = chiB β q₁ * chiB β q₂ := by
    rw [chiB_apply, chiB_apply, chiB_apply, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro x _hx
    exact signOf_xor _ _
  rw [hchi]
  ring

/-- Averaging the verifier's `p` independent `A` queries against the character exposed by a
fixed `B` frequency factors into the product of the `A` coefficients at the parity images of
that frequency. -/
theorem avg_ySign_mul_projCharacter (O : Oracles C) (β : Finset (SatSet C)) :
    Probability.avg (fun fs : Fin p → 𝒜 → Bool =>
      (∏ i : Fin p, signOf (O.A i (fs i))) * chiB β (projProduct C fs)) =
      ∏ i : Fin p, Acoef O i (PCP.Fourier.parityImage (proj C i) β) := by
  have hproj (fs : Fin p → 𝒜 → Bool) :
      chiB β (projProduct C fs) =
        ∏ i : Fin p, chiB (PCP.Fourier.parityImage (proj C i) β) (fs i) := by
    rw [chiB_apply]
    simp_rw [signOf_projProduct]
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro i _hi
    rw [← chiB_apply]
    change Boolean.Cube.χ β (BoolCube.pullback (proj C i) (fs i)) =
      Boolean.Cube.χ (PCP.Fourier.parityImage (proj C i) β) (fs i)
    exact PCP.Hastad.Fourier.chi_pullback_parityImage (proj C i) β (fs i)
  simp_rw [hproj]
  simp_rw [← Finset.prod_mul_distrib]
  rw [avg_pi_prod (f := fun i (fi : 𝒜 → Bool) =>
    signOf (O.A i fi) * chiB (PCP.Fourier.parityImage (proj C i) β) fi)]
  apply Finset.prod_congr rfl
  intro i _hi
  rfl

/-- The expectation of the first linear term in `ACC`: shared-`f` autocorrelation gives the
`Bcoef²` diagonal, while the independent `fs` and `(g₁,g₂)` averages give respectively the
projected `A` product and the AND kernel. -/
theorem avg_firstAccBranch_eq (O : Oracles C) :
    Probability.avg (fun ρ : InnerRand C =>
      wSign O ρ * uSign O ρ * z₁Sign O ρ * ySign O ρ) =
      ∑ β : Finset (SatSet C), Bcoef O β ^ 2 *
        (∏ i : Fin p, Acoef O i (PCP.Fourier.parityImage (proj C i) β)) *
        andKernel O β := by
  let Fs := Fin p → 𝒜 → Bool
  let Q := SatSet C → Bool
  let X : Fs → Q → Q → Q → ℝ := fun fs f g₁ g₂ =>
    signOf (O.B f) * signOf (O.B g₁ && O.B g₂) *
      signOf (O.B (fun x => Bool.xor (f x)
        (Bool.xor (g₁ x && g₂ x) (projProduct C fs x)))) *
      (∏ i : Fin p, signOf (O.A i (fs i)))
  have hreindex :
      Probability.avg (fun ρ : InnerRand C =>
        wSign O ρ * uSign O ρ * z₁Sign O ρ * ySign O ρ) =
      Probability.avg (fun fs : Fs => Probability.avg (fun f : Q => Probability.avg (fun g₁ : Q =>
        Probability.avg (fun g₂ : Q => X fs f g₁ g₂)))) := by
    rw [← Probability.avg_equiv (innerRandEquivProd C).symm]
    change Probability.avg (fun t : Fs × Q × Q × Q × Q × Q =>
        X t.1 t.2.1 t.2.2.1 t.2.2.2.1) =
      Probability.avg (fun fs => Probability.avg (fun f => Probability.avg (fun g₁ => Probability.avg (fun g₂ =>
        X fs f g₁ g₂))))
    calc
      _ = Probability.avg (fun fs : Fs => Probability.avg (fun r : Q × Q × Q × Q × Q =>
          X fs r.1 r.2.1 r.2.2.1)) := by
        simpa using Probability.avg_prod_eq_avg_avg (fun (fs : Fs) (r : Q × Q × Q × Q × Q) =>
          X fs r.1 r.2.1 r.2.2.1)
      _ = Probability.avg (fun fs : Fs => Probability.avg (fun f : Q =>
          Probability.avg (fun r : Q × Q × Q × Q => X fs f r.1 r.2.1))) := by
        apply congrArg Probability.avg
        funext fs
        simpa using Probability.avg_prod_eq_avg_avg
          (fun (f : Q) (r : Q × Q × Q × Q) => X fs f r.1 r.2.1)
      _ = Probability.avg (fun fs : Fs => Probability.avg (fun f : Q => Probability.avg (fun g₁ : Q =>
          Probability.avg (fun r : Q × Q × Q => X fs f g₁ r.1)))) := by
        apply congrArg Probability.avg
        funext fs
        apply congrArg Probability.avg
        funext f
        simpa using Probability.avg_prod_eq_avg_avg
          (fun (g₁ : Q) (r : Q × Q × Q) => X fs f g₁ r.1)
      _ = Probability.avg (fun fs : Fs => Probability.avg (fun f : Q => Probability.avg (fun g₁ : Q =>
          Probability.avg (fun g₂ : Q => Probability.avg (fun _r : Q × Q => X fs f g₁ g₂))))) := by
        apply congrArg Probability.avg
        funext fs
        apply congrArg Probability.avg
        funext f
        apply congrArg Probability.avg
        funext g₁
        simpa using Probability.avg_prod_eq_avg_avg
          (fun (g₂ : Q) (_r : Q × Q) => X fs f g₁ g₂)
      _ = _ := by simp only [Probability.avg_const]
  rw [hreindex]
  have hcomm (fs : Fs) :
      Probability.avg (fun f : Q => Probability.avg (fun g₁ : Q =>
        Probability.avg (fun g₂ : Q => X fs f g₁ g₂))) =
      Probability.avg (fun g₁ : Q => Probability.avg (fun g₂ : Q =>
        Probability.avg (fun f : Q => X fs f g₁ g₂))) := by
    calc
      _ = Probability.avg (fun g₁ : Q => Probability.avg (fun f : Q =>
          Probability.avg (fun g₂ : Q => X fs f g₁ g₂))) :=
        Probability.avg_avg_comm (fun f g₁ => Probability.avg (fun g₂ : Q => X fs f g₁ g₂))
      _ = _ := by
        apply congrArg Probability.avg
        funext g₁
        exact Probability.avg_avg_comm (fun f g₂ => X fs f g₁ g₂)
  simp_rw [hcomm]
  have hfavg (fs : Fs) (g₁ g₂ : Q) :
      Probability.avg (fun f : Q => X fs f g₁ g₂) =
      signOf (O.B g₁ && O.B g₂) *
        (∏ i : Fin p, signOf (O.A i (fs i))) *
        ∑ β : Finset (SatSet C), Bcoef O β ^ 2 *
          chiB β (fun x => Bool.xor (g₁ x && g₂ x) (projProduct C fs x)) := by
    let c : ℝ := signOf (O.B g₁ && O.B g₂) *
      (∏ i : Fin p, signOf (O.A i (fs i)))
    let q : Q := fun x => Bool.xor (g₁ x && g₂ x) (projProduct C fs x)
    calc
      Probability.avg (fun f : Q => X fs f g₁ g₂) =
          Probability.avg (fun f : Q => c *
            (signOf (O.B f) * signOf (O.B (fun x => Bool.xor (f x) (q x))))) := by
        apply congrArg Probability.avg
        funext f
        dsimp [X, c, q]
        ring
      _ = c * expect (fun f : Q =>
          signOf (O.B f) * signOf (O.B (fun x => Bool.xor (f x) (q x)))) :=
        Probability.avg_mul_left _ _
      _ = _ := by
        rw [avg_signAutocorrelation_eq]
        rfl
  simp_rw [hfavg]
  have hchiXor (β : Finset (SatSet C)) (f q : Q) :
      chiB β (fun x => Bool.xor (f x) (q x)) = chiB β f * chiB β q := by
    rw [chiB_apply, chiB_apply, chiB_apply, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro x _hx
    exact signOf_xor _ _
  have hrearr (fs : Fs) (g₁ g₂ : Q) :
      signOf (O.B g₁ && O.B g₂) *
          (∏ i : Fin p, signOf (O.A i (fs i))) *
          ∑ β : Finset (SatSet C), Bcoef O β ^ 2 *
            chiB β (fun x => Bool.xor (g₁ x && g₂ x) (projProduct C fs x)) =
      ∑ β : Finset (SatSet C),
        Bcoef O β ^ 2 *
          ((∏ i : Fin p, signOf (O.A i (fs i))) * chiB β (projProduct C fs)) *
          (signOf (O.B g₁ && O.B g₂) * chiB β (fun x => g₁ x && g₂ x)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro β _hβ
    rw [hchiXor]
    ring
  simp_rw [hrearr, Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro β _hβ
  simp_rw [Probability.avg_mul_left]
  change Probability.avg (fun fs : Fs =>
      Bcoef O β ^ 2 *
        ((∏ i : Fin p, signOf (O.A i (fs i))) * chiB β (projProduct C fs)) *
        andKernel O β) = _
  have hfun : (fun fs : Fs =>
      Bcoef O β ^ 2 *
        ((∏ i : Fin p, signOf (O.A i (fs i))) * chiB β (projProduct C fs)) *
        andKernel O β) =
      fun fs => (Bcoef O β ^ 2 * andKernel O β) *
        ((∏ i : Fin p, signOf (O.A i (fs i))) * chiB β (projProduct C fs)) := by
    funext fs
    ring
  rw [hfun, Probability.avg_mul_left, avg_ySign_mul_projCharacter]
  ring

/-- The second linear term in `ACC` has the same Fourier expectation as the first, by the
measure-preserving swap `(g₁,g₂) ↔ (h₁,h₂)`. -/
theorem avg_secondAccBranch_eq (O : Oracles C) :
    Probability.avg (fun ρ : InnerRand C =>
      wSign O ρ * vSign O ρ * z₂Sign O ρ * ySign O ρ) =
      ∑ β : Finset (SatSet C), Bcoef O β ^ 2 *
        (∏ i : Fin p, Acoef O i (PCP.Fourier.parityImage (proj C i) β)) *
        andKernel O β := by
  let e : InnerRand C ≃ InnerRand C :=
    { toFun := fun ρ : InnerRand C =>
        InnerRand.mk ρ.fs ρ.f ρ.h₁ ρ.h₂ ρ.g₁ ρ.g₂
      invFun := fun ρ : InnerRand C =>
        InnerRand.mk ρ.fs ρ.f ρ.h₁ ρ.h₂ ρ.g₁ ρ.g₂
      left_inv := by intro ρ; cases ρ; rfl
      right_inv := by intro ρ; cases ρ; rfl }
  calc
    _ = Probability.avg (fun ρ : InnerRand C =>
        wSign O (e ρ) * uSign O (e ρ) * z₁Sign O (e ρ) * ySign O (e ρ)) := by
      apply congrArg Probability.avg
      funext ρ
      rfl
    _ = Probability.avg (fun ρ : InnerRand C =>
        wSign O ρ * uSign O ρ * z₁Sign O ρ * ySign O ρ) :=
      Probability.avg_equiv e (fun ρ : InnerRand C =>
        wSign O ρ * uSign O ρ * z₁Sign O ρ * ySign O ρ)
    _ = _ := avg_firstAccBranch_eq O

/-- The quadratic `ACC` term. The shared `f` average gives the same `Bcoef²` diagonal, the
common projected character cancels between the two linear factors, and the remaining independent
`(g₁,g₂)` and `(h₁,h₂)` averages form `andKernel²`. -/
theorem avg_crossAccBranch_eq (O : Oracles C) :
    Probability.avg (fun ρ : InnerRand C =>
      (wSign O ρ * uSign O ρ * z₁Sign O ρ * ySign O ρ) *
      (wSign O ρ * vSign O ρ * z₂Sign O ρ * ySign O ρ)) =
      ∑ β : Finset (SatSet C), Bcoef O β ^ 2 * andKernel O β ^ 2 := by
  let Fs := Fin p → 𝒜 → Bool
  let Q := SatSet C → Bool
  let R := Q × Q × Q × Q
  let X : Fs → Q → R → ℝ := fun fs f r =>
    (signOf (O.B f) * signOf (O.B r.1 && O.B r.2.1) *
      signOf (O.B (fun x => Bool.xor (f x)
        (Bool.xor (r.1 x && r.2.1 x) (projProduct C fs x)))) *
      (∏ i : Fin p, signOf (O.A i (fs i)))) *
    (signOf (O.B f) * signOf (O.B r.2.2.1 && O.B r.2.2.2) *
      signOf (O.B (fun x => Bool.xor (f x)
        (Bool.xor (r.2.2.1 x && r.2.2.2 x) (projProduct C fs x)))) *
      (∏ i : Fin p, signOf (O.A i (fs i))))
  have hreindex :
      Probability.avg (fun ρ : InnerRand C =>
        (wSign O ρ * uSign O ρ * z₁Sign O ρ * ySign O ρ) *
        (wSign O ρ * vSign O ρ * z₂Sign O ρ * ySign O ρ)) =
      Probability.avg (fun fs : Fs => Probability.avg (fun f : Q => Probability.avg (fun r : R =>
        X fs f r))) := by
    rw [← Probability.avg_equiv (innerRandEquivProd C).symm]
    change Probability.avg (fun t : Fs × Q × R => X t.1 t.2.1 t.2.2) =
      Probability.avg (fun fs => Probability.avg (fun f => Probability.avg (fun r => X fs f r)))
    calc
      _ = Probability.avg (fun fs : Fs => Probability.avg (fun r : Q × R => X fs r.1 r.2)) := by
        simpa using Probability.avg_prod_eq_avg_avg
          (fun (fs : Fs) (r : Q × R) => X fs r.1 r.2)
      _ = _ := by
        apply congrArg Probability.avg
        funext fs
        simpa using Probability.avg_prod_eq_avg_avg
          (fun (f : Q) (r : R) => X fs f r)
  rw [hreindex]
  have hcomm (fs : Fs) :
      Probability.avg (fun f : Q => Probability.avg (fun r : R => X fs f r)) =
      Probability.avg (fun r : R => Probability.avg (fun f : Q => X fs f r)) :=
    Probability.avg_avg_comm _
  simp_rw [hcomm]
  have hfavg (fs : Fs) (r : R) :
      Probability.avg (fun f : Q => X fs f r) =
      signOf (O.B r.1 && O.B r.2.1) *
        signOf (O.B r.2.2.1 && O.B r.2.2.2) *
        ∑ β : Finset (SatSet C), Bcoef O β ^ 2 *
          chiB β (fun x => Bool.xor (r.1 x && r.2.1 x) (projProduct C fs x)) *
          chiB β (fun x => Bool.xor (r.2.2.1 x && r.2.2.2 x)
            (projProduct C fs x)) := by
    let c : ℝ := signOf (O.B r.1 && O.B r.2.1) *
      signOf (O.B r.2.2.1 && O.B r.2.2.2)
    let q₁ : Q := fun x => Bool.xor (r.1 x && r.2.1 x) (projProduct C fs x)
    let q₂ : Q := fun x => Bool.xor (r.2.2.1 x && r.2.2.2 x) (projProduct C fs x)
    calc
      Probability.avg (fun f : Q => X fs f r) =
          Probability.avg (fun f : Q => c *
            (signOf (O.B (fun x => Bool.xor (f x) (q₁ x))) *
              signOf (O.B (fun x => Bool.xor (f x) (q₂ x))))) := by
        apply congrArg Probability.avg
        funext f
        let w := signOf (O.B f)
        let y := ∏ i : Fin p, signOf (O.A i (fs i))
        have hw : w * w = 1 := signOf_sq _
        have hy : y * y = 1 := by
          dsimp [y]
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_eq_one
          intro i _hi
          exact signOf_sq _
        change (w * signOf (O.B r.1 && O.B r.2.1) *
            signOf (O.B (fun x => Bool.xor (f x) (q₁ x))) * y) *
            (w * signOf (O.B r.2.2.1 && O.B r.2.2.2) *
            signOf (O.B (fun x => Bool.xor (f x) (q₂ x))) * y) =
          c * (signOf (O.B (fun x => Bool.xor (f x) (q₁ x))) *
            signOf (O.B (fun x => Bool.xor (f x) (q₂ x))))
        calc
          _ = (w * w) * (y * y) * c *
              (signOf (O.B (fun x => Bool.xor (f x) (q₁ x))) *
                signOf (O.B (fun x => Bool.xor (f x) (q₂ x)))) := by ring
          _ = _ := by rw [hw, hy]; ring
      _ = c * expect (fun f : Q =>
          signOf (O.B (fun x => Bool.xor (f x) (q₁ x))) *
            signOf (O.B (fun x => Bool.xor (f x) (q₂ x)))) :=
        Probability.avg_mul_left _ _
      _ = _ := by
        rw [avg_signTwoTranslates_eq
          (b := fun s => signOf (O.B s)) (q₁ := q₁) (q₂ := q₂)]
        rfl
  simp_rw [hfavg]
  have hchiXor (β : Finset (SatSet C)) (f q : Q) :
      chiB β (fun x => Bool.xor (f x) (q x)) = chiB β f * chiB β q := by
    rw [chiB_apply, chiB_apply, chiB_apply, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro x _hx
    exact signOf_xor _ _
  have hchiCancel (β : Finset (SatSet C)) (fs : Fs) (r : R) :
      chiB β (fun x => Bool.xor (r.1 x && r.2.1 x) (projProduct C fs x)) *
        chiB β (fun x => Bool.xor (r.2.2.1 x && r.2.2.2 x)
          (projProduct C fs x)) =
      chiB β (fun x => r.1 x && r.2.1 x) *
        chiB β (fun x => r.2.2.1 x && r.2.2.2 x) := by
    rw [hchiXor, hchiXor]
    have hp : chiB β (projProduct C fs) * chiB β (projProduct C fs) = 1 := by
      rw [chiB_apply, ← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro x _hx
      exact signOf_sq _
    calc
      _ = (chiB β (projProduct C fs) * chiB β (projProduct C fs)) *
          (chiB β (fun x => r.1 x && r.2.1 x) *
            chiB β (fun x => r.2.2.1 x && r.2.2.2 x)) := by ring
      _ = _ := by rw [hp]; ring
  have hrearr (fs : Fs) (r : R) :
      signOf (O.B r.1 && O.B r.2.1) *
          signOf (O.B r.2.2.1 && O.B r.2.2.2) *
          ∑ β : Finset (SatSet C), Bcoef O β ^ 2 *
            chiB β (fun x => Bool.xor (r.1 x && r.2.1 x) (projProduct C fs x)) *
            chiB β (fun x => Bool.xor (r.2.2.1 x && r.2.2.2 x)
              (projProduct C fs x)) =
      ∑ β : Finset (SatSet C), Bcoef O β ^ 2 *
        (signOf (O.B r.1 && O.B r.2.1) * chiB β (fun x => r.1 x && r.2.1 x)) *
        (signOf (O.B r.2.2.1 && O.B r.2.2.2) *
          chiB β (fun x => r.2.2.1 x && r.2.2.2 x)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro β _hβ
    have hc := hchiCancel β fs r
    calc
      _ = Bcoef O β ^ 2 *
          (signOf (O.B r.1 && O.B r.2.1) *
            signOf (O.B r.2.2.1 && O.B r.2.2.2)) *
          (chiB β (fun x => Bool.xor (r.1 x && r.2.1 x) (projProduct C fs x)) *
            chiB β (fun x => Bool.xor (r.2.2.1 x && r.2.2.2 x)
              (projProduct C fs x))) := by ring
      _ = _ := by rw [hc]; ring
  simp_rw [hrearr, Probability.avg_sum_comm, Probability.avg_const]
  apply Finset.sum_congr rfl
  intro β _hβ
  let K : Q → Q → ℝ := fun g₁ g₂ =>
    signOf (O.B g₁ && O.B g₂) * chiB β (fun x => g₁ x && g₂ x)
  change Probability.avg (fun r : Q × Q × Q × Q =>
    Bcoef O β ^ 2 * K r.1 r.2.1 * K r.2.2.1 r.2.2.2) =
      Bcoef O β ^ 2 * andKernel O β ^ 2
  calc
    _ = Probability.avg (fun g₁ : Q => Probability.avg (fun r : Q × Q × Q =>
        Bcoef O β ^ 2 * K g₁ r.1 * K r.2.1 r.2.2)) := by
      simpa using Probability.avg_prod_eq_avg_avg
        (fun (g₁ : Q) (r : Q × Q × Q) =>
          Bcoef O β ^ 2 * K g₁ r.1 * K r.2.1 r.2.2)
    _ = Probability.avg (fun g₁ : Q => Probability.avg (fun g₂ : Q =>
        Probability.avg (fun r : Q × Q =>
          Bcoef O β ^ 2 * K g₁ g₂ * K r.1 r.2))) := by
      apply congrArg Probability.avg
      funext g₁
      simpa using Probability.avg_prod_eq_avg_avg
        (fun (g₂ : Q) (r : Q × Q) =>
          Bcoef O β ^ 2 * K g₁ g₂ * K r.1 r.2)
    _ = Probability.avg (fun g₁ : Q => Probability.avg (fun g₂ : Q =>
        Probability.avg (fun h₁ : Q => Probability.avg (fun h₂ : Q =>
          Bcoef O β ^ 2 * K g₁ g₂ * K h₁ h₂)))) := by
      apply congrArg Probability.avg
      funext g₁
      apply congrArg Probability.avg
      funext g₂
      simpa using Probability.avg_prod_eq_avg_avg
        (fun (h₁ : Q) (h₂ : Q) => Bcoef O β ^ 2 * K g₁ g₂ * K h₁ h₂)
    _ = _ := by
      simp_rw [Probability.avg_mul_left]
      change Probability.avg (fun g₁ : Q => Probability.avg (fun g₂ : Q =>
        Bcoef O β ^ 2 * K g₁ g₂ * andKernel O β)) = _
      have hfun : (fun g₁ : Q => Probability.avg (fun g₂ : Q =>
          Bcoef O β ^ 2 * K g₁ g₂ * andKernel O β)) =
          fun g₁ => (Bcoef O β ^ 2 * andKernel O β) *
            Probability.avg (fun g₂ : Q => K g₁ g₂) := by
        funext g₁
        rw [show (fun g₂ : Q => Bcoef O β ^ 2 * K g₁ g₂ * andKernel O β) =
          fun g₂ => (Bcoef O β ^ 2 * andKernel O β) * K g₁ g₂ by
            funext g₂
            ring]
        rw [Probability.avg_mul_left]
      rw [hfun, Probability.avg_mul_left]
      change (Bcoef O β ^ 2 * andKernel O β) * andKernel O β =
        Bcoef O β ^ 2 * andKernel O β ^ 2
      ring

/-- The exact spectral form of `ACC` before taking absolute values.  This is the equality-level
content behind equation (4); the subsequent bound is termwise. -/
theorem acceptanceProb_eq_fourierKernel (O : Oracles C) :
    acceptanceProb O =
      1 / 4 + (1 / 4) * ∑ β : Finset (SatSet C), Bcoef O β ^ 2 *
        (2 * (∏ i : Fin p, Acoef O i (PCP.Fourier.parityImage (proj C i) β)) *
          andKernel O β + andKernel O β ^ 2) := by
  let X := fun ρ : InnerRand C =>
    wSign O ρ * uSign O ρ * z₁Sign O ρ * ySign O ρ
  let Y := fun ρ : InnerRand C =>
    wSign O ρ * vSign O ρ * z₂Sign O ρ * ySign O ρ
  rw [acceptanceProb_eq_expect_acc]
  have hpoint : (fun ρ : InnerRand C =>
      (1 / 4) * (1 + X ρ) * (1 + Y ρ)) =
      fun ρ => (1 / 4) * (1 + X ρ + Y ρ + X ρ * Y ρ) := by
    funext ρ
    ring
  change Probability.avg (fun ρ : InnerRand C =>
    (1 / 4) * (1 + X ρ) * (1 + Y ρ)) = _
  rw [hpoint, Probability.avg_mul_left]
  have havg :
      Probability.avg (fun ρ : InnerRand C => 1 + X ρ + Y ρ + X ρ * Y ρ) =
        1 + Probability.avg X + Probability.avg Y + Probability.avg (fun ρ => X ρ * Y ρ) := by
    rw [show (fun ρ : InnerRand C => 1 + X ρ + Y ρ + X ρ * Y ρ) =
      fun ρ => ((fun _ : InnerRand C => 1) ρ + X ρ) +
        (Y ρ + X ρ * Y ρ) by
          funext ρ
          ring]
    rw [Probability.avg_add, Probability.avg_add, Probability.avg_add, Probability.avg_const]
    ring
  rw [havg]
  change (1 / 4) * (1 +
      Probability.avg (fun ρ : InnerRand C =>
        wSign O ρ * uSign O ρ * z₁Sign O ρ * ySign O ρ) +
      Probability.avg (fun ρ : InnerRand C =>
        wSign O ρ * vSign O ρ * z₂Sign O ρ * ySign O ρ) +
      Probability.avg (fun ρ : InnerRand C =>
        (wSign O ρ * uSign O ρ * z₁Sign O ρ * ySign O ρ) *
        (wSign O ρ * vSign O ρ * z₂Sign O ρ * ySign O ρ))) = _
  rw [avg_firstAccBranch_eq, avg_secondAccBranch_eq, avg_crossAccBranch_eq]
  let S := ∑ β : Finset (SatSet C), Bcoef O β ^ 2 *
    (∏ i : Fin p, Acoef O i (PCP.Fourier.parityImage (proj C i) β)) * andKernel O β
  let T := ∑ β : Finset (SatSet C), Bcoef O β ^ 2 * andKernel O β ^ 2
  change (1 / 4) * (1 + S + S + T) = _
  rw [show 1 + S + S + T = 1 + (S + S + T) by ring]
  dsimp [S, T]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [show 1 / 4 + (1 / 4) *
      ∑ β : Finset (SatSet C), Bcoef O β ^ 2 *
        (2 * (∏ i : Fin p, Acoef O i (PCP.Fourier.parityImage (proj C i) β)) *
          andKernel O β + andKernel O β ^ 2) =
      (1 / 4) * (1 + ∑ β : Finset (SatSet C), Bcoef O β ^ 2 *
        (2 * (∏ i : Fin p, Acoef O i (PCP.Fourier.parityImage (proj C i) β)) *
          andKernel O β + andKernel O β ^ 2)) by ring]
  apply congrArg (fun z : ℝ => (1 / 4) * (1 + z))
  apply Finset.sum_congr rfl
  intro β _hβ
  ring

/-- The `β`-summand of the paper's bound (4) (proof of Claim 13 and Appendix D). -/
def betaTerm (O : Oracles C) (β : Finset (SatSet C)) : ℝ :=
  Bcoef O β ^ 2 *
    ((∏ i : Fin p, |Acoef O i (PCP.Fourier.parityImage (proj C i) β)|) *
        (1 + gammaCoef O β) ^ 2 / 2 ^ β.card
      + (1 / 4) * (1 + gammaCoef O β) ^ 4 / 4 ^ β.card)

/-- The right-hand side of the paper's bound (4) (proof of Claim 13 and Appendix D). -/
def fourierBound (O : Oracles C) : ℝ :=
  1 / 4 + (1 / 4) * ∑ β : Finset (SatSet C), betaTerm O β

theorem fourierBound_eq (O : Oracles C) :
    fourierBound O =
      1 / 4 + (1 / 4) * ∑ β : Finset (SatSet C),
        Bcoef O β ^ 2 *
          ((∏ i : Fin p, |Acoef O i (PCP.Fourier.parityImage (proj C i) β)|) *
              (1 + gammaCoef O β) ^ 2 / 2 ^ β.card
            + (1 / 4) * (1 + gammaCoef O β) ^ 4 / 4 ^ β.card) := rfl

/-- **The Fourier bound (4)** (the proof of Claim 13). -/
theorem acceptanceProb_le_fourierBound (O : Oracles C) :
    acceptanceProb O ≤ fourierBound O := by
  rw [acceptanceProb_eq_fourierKernel]
  unfold fourierBound betaTerm
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left
  · apply Finset.sum_le_sum
    intro β _hβ
    apply mul_le_mul_of_nonneg_left
    · let P : ℝ := ∏ i : Fin p,
        Acoef O i (PCP.Fourier.parityImage (proj C i) β)
      let Q : ℝ := ∏ i : Fin p,
        |Acoef O i (PCP.Fourier.parityImage (proj C i) β)|
      let K : ℝ := andKernel O β
      let L : ℝ := (1 + gammaCoef O β) ^ 2 / (2 * 2 ^ β.card)
      have hK : |K| ≤ L := abs_andKernel_le O β
      have hL : 0 ≤ L := by dsimp [L]; positivity
      have hQ : 0 ≤ Q := by dsimp [Q]; positivity
      have hPQ : |P| = Q := by
        dsimp [P, Q]
        exact Finset.abs_prod (Finset.univ : Finset (Fin p))
          (fun i => Acoef O i (PCP.Fourier.parityImage (proj C i) β))
      have hPK : P * K ≤ Q * L := by
        calc
          P * K ≤ |P * K| := le_abs_self _
          _ = |P| * |K| := abs_mul _ _
          _ ≤ Q * L := by
            rw [hPQ]
            exact mul_le_mul_of_nonneg_left hK hQ
      have hlinear : 2 * P * K ≤ 2 * Q * L := by nlinarith
      have hsquare : K ^ 2 ≤ L ^ 2 := by
        rw [← sq_abs]
        exact (sq_le_sq₀ (abs_nonneg K) hL).2 hK
      have hlinear' :
          2 * Q * L = Q * (1 + gammaCoef O β) ^ 2 / 2 ^ β.card := by
        dsimp [L]
        field_simp
      have hfour : (4 : ℝ) ^ β.card = ((2 : ℝ) ^ β.card) ^ 2 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul]
        norm_num
      have hsquare' :
          L ^ 2 = (1 / 4) * (1 + gammaCoef O β) ^ 4 / 4 ^ β.card := by
        dsimp [L]
        rw [hfour]
        field_simp
        ring
      change 2 * P * K + K ^ 2 ≤
        Q * (1 + gammaCoef O β) ^ 2 / 2 ^ β.card +
          (1 / 4) * (1 + gammaCoef O β) ^ 4 / 4 ^ β.card
      rw [← hlinear', ← hsquare']
      linarith
    · positivity
  · norm_num

/-! ## The cardinality decomposition of the `β`-sum (Appendix D)

These are the four pieces Appendix D's reduction uses: even `|β|` contributes nothing,
`|β| = 1` and `|β| = 3` carry the `γ_β` estimates of `PCP.HarshaSudan.Inner.Fourier`, and
`|β| ≥ 5` is uniformly dominated by the tail constants `25/32` and `5⁴/4⁶`. -/

theorem prod_abs_Acoef_nonneg (O : Oracles C) (β : Finset (SatSet C)) :
    0 ≤ ∏ i : Fin p, |Acoef O i (PCP.Fourier.parityImage (proj C i) β)| :=
  Finset.prod_nonneg (fun _ _ => abs_nonneg _)

theorem prod_abs_Acoef_le_one (O : Oracles C) (β : Finset (SatSet C)) :
    (∏ i : Fin p, |Acoef O i (PCP.Fourier.parityImage (proj C i) β)|) ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => abs_Acoef_le_one O i _)

/-- The generic monotone bound on a single `β`-summand: replace the `A`-product by any upper
bound `P ≥ 0` and `γ_β` by any upper bound `M`. -/
theorem betaTerm_le (O : Oracles C) (β : Finset (SatSet C)) {P M : ℝ}
    (hP : (∏ i : Fin p, |Acoef O i (PCP.Fourier.parityImage (proj C i) β)|) ≤ P)
    (hM : gammaCoef O β ≤ M) :
    betaTerm O β
      ≤ Bcoef O β ^ 2 * (P * (1 + M) ^ 2 / 2 ^ β.card + (1 / 4) * (1 + M) ^ 4 / 4 ^ β.card) := by
  have hγ : 0 ≤ gammaCoef O β := gammaCoef_nonneg O β
  have hM0 : (0 : ℝ) ≤ M := le_trans hγ hM
  unfold betaTerm
  gcongr
  exact le_trans (prod_abs_Acoef_nonneg O β) hP

/-- Even `|β|` contributes nothing to the `β`-sum of (4) (folding, §4). -/
theorem betaTerm_eq_zero_of_even (O : Oracles C) (hB : PCP.BoolCube.Folded O.B)
    {β : Finset (SatSet C)} (hβ : Even β.card) : betaTerm O β = 0 := by
  unfold betaTerm
  rw [Bcoef_eq_zero_of_even O hB hβ]
  ring

/-- The `|β| = 1` summand (Appendix D, the paper's `2η₁δ` and `η₁(1+√η₁)⁴/16` terms).
`hδ` is Claim 13's restated contrapositive assumption (from its proof), an input to the
soundness argument, not a result of it. -/
theorem betaTerm_card_one_le (O : Oracles C) (hB : PCP.BoolCube.Folded O.B)
    {β : Finset (SatSet C)} (hβ : β.card = 1) {δ : ℝ}
    (hδ : (∏ i : Fin p,
      |Acoef O i (PCP.Fourier.parityImage (proj C i) β)|) ≤ δ) :
    betaTerm O β
      ≤ Bcoef O β ^ 2
          * (δ * (1 + Real.sqrt (eta O 1)) ^ 2 / 2
              + (1 / 4) * (1 + Real.sqrt (eta O 1)) ^ 4 / 4) := by
  have h := betaTerm_le O β hδ (gammaCoef_card_one_le O hB hβ)
  rwa [hβ, pow_one, pow_one] at h

/-- The `|β| = 3` summand (Appendix D, the paper's
`η₃(1+√(1-η₁)+√(3η₁))²/8` and `η₃(1+√(1-η₁)+√(3η₁))⁴/256` terms; we keep `√η₃` in place of the
paper's cruder `√(1-η₁)`). -/
theorem betaTerm_card_three_le (O : Oracles C) (hB : PCP.BoolCube.Folded O.B)
    {β : Finset (SatSet C)} (hβ : β.card = 3) :
    betaTerm O β
      ≤ Bcoef O β ^ 2
          * ((1 + (Real.sqrt (eta O 3) + Real.sqrt (3 * eta O 1))) ^ 2 / 8
              + (1 / 4) * (1 + (Real.sqrt (eta O 3) + Real.sqrt (3 * eta O 1))) ^ 4 / 64) := by
  have h := betaTerm_le O β (prod_abs_Acoef_le_one O β) (gammaCoef_card_three_le O hB hβ)
  rw [hβ] at h
  norm_num at h ⊢
  linarith [h]

/-- The `|β| ≥ 5` summand is dominated by the tail constants `25/32` and `5⁴/4⁶ = 625/4096`
(Appendix D). -/
theorem betaTerm_card_ge_five_le (O : Oracles C) (hB : PCP.BoolCube.Folded O.B)
    {β : Finset (SatSet C)} (hβ : 5 ≤ β.card) :
    betaTerm O β ≤ Bcoef O β ^ 2 * (25 / 32 + 625 / 4096) := by
  have h := betaTerm_le O β (prod_abs_Acoef_le_one O β) (gammaCoef_card_ge_five_le O hB hβ)
  refine h.trans ?_
  obtain ⟨h1, h2⟩ := tail_weight_sqrt_le β.card hβ
  have hone : (1 : ℝ) * (1 + Real.sqrt (2 ^ (β.card - 1))) ^ 2 / 2 ^ β.card
      = (1 + Real.sqrt (2 ^ (β.card - 1))) ^ 2 / 2 ^ β.card := by ring
  rw [hone]
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

/-- The `|β| ≥ 5` part of the `β`-sum of (4), in terms of `η₅` (Appendix D). -/
theorem sum_betaTerm_card_ge_five_le (O : Oracles C) (hB : PCP.BoolCube.Folded O.B) :
    (∑ β ∈ Finset.univ.filter (fun β : Finset (SatSet C) => 5 ≤ β.card), betaTerm O β)
      ≤ (25 / 32 + 625 / 4096) * etaGe O 5 := by
  classical
  unfold etaGe
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun β hβ => ?_)
  have h5 : 5 ≤ β.card := (Finset.mem_filter.mp hβ).2
  have := betaTerm_card_ge_five_le O hB h5
  linarith [this]

end Bound

end

end Inner
end
end PCP.HarshaSudan
