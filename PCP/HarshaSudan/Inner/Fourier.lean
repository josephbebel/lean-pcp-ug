import PCP.HarshaSudan.Inner.Acc
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Choose.Sum

/-!
# Harsha–Sudan §4: Fourier coefficients of the inner verifier's oracles

This file defines the Fourier coefficients and weights used in §4 of

> Harsha, Sudan, *Small PCPs with low query complexity* (ECCC TR00-061), §4 and Appendix D.

The oracles `A₁,…,A_p : (𝒜 → Bool) → Bool` and `B : (ℬ → Bool) → Bool` of
`PCP.HarshaSudan.Inner.Oracles` are `±1`-valued tables on the Boolean cubes `{±1}^𝒜` and
`{±1}^ℬ`, and §4 expands them in the parity basis `χ_α(f) = ∏_{a ∈ α} f(a)`.  The Fourier
analysis is that of the module `Boolean.FKN.CubeFourier`, which is general in the coordinate
index type, used at `I := 𝒜` (for the `Aᵢ`) and at `I := SatSet C` (for `B`).

## Main definitions

* `Acoef O i α = Â_{i,α}`, `Bcoef O β = B̂_β` (§4).
* `gammaCoef O β = γ_β = ∑_{β' ⊆ β} |B̂_{β'}|` (§4).
* `eta O k = η_k = ∑_{|β| = k} B̂_β²` and `etaGe O k = ∑_{|β| ≥ k} B̂_β²` (Appendix D).

## Main results

* `fourierCoeff_eq_zero_of_folded_even` — folded tables have vanishing even-degree Fourier
  coefficients (§4); this is the general-index form of
  `PCP.Dinur.LongCode.Acoeff_eq_zero_of_foldedTrue_even`.
* `sum_Acoef_sq`, `sum_Bcoef_sq` — Parseval on `±1` tables.
* `eta_sum_eq_one` — `η₁ + η₃ + η₅ = 1`; folding kills every even `|β|`,
  including `β = ∅`.
* `gammaCoef_card_one_le`, `gammaCoef_card_three_le`, `gammaCoef_card_ge_five_le` — the `γ_β`
  estimates feeding Appendix D.

## A defect in the paper's `|β| ≥ 5` bound

Appendix D uses the constants `25/32` and `5⁴/4⁶` for the `|β| ≥ 5` tail,
which correspond to the bound `γ_β ≤ 2^{(|β|-1)/2}`.  With *integer* halving this is not what the
Cauchy–Schwarz argument gives for even `|β|`: for `|β| = 6` it gives `√(2⁵) = 5.65…`, larger than
`4 = 2^{(6-1)/2}`.  The bound proved here is `γ_β ≤ √(2^{|β|-1})` (`gammaCoef_card_ge_five_le`),
which agrees with the paper's value when `|β|` is odd (`gammaCoef_le_two_pow_of_odd`), and only
odd `|β|` contributes to bound (4), since `B̂_β = 0` for even `|β|` by folding.  The tail
constants are unaffected: see `PCP.HarshaSudan.Inner.tail_weight_le`.
-/

namespace PCP.HarshaSudan
section
namespace Inner

open PCP.HarshaSudan Boolean.CubeFourier

open scoped BigOperators

noncomputable section

/-! ## Folding kills even-degree coefficients, for a general index type

`PCP.Dinur.LongCode.Acoeff_eq_zero_of_foldedTrue_even` proves this for the index type
`I = Fin s → Bool`.  §4 needs it at `I = 𝒜` and at `I = SatSet C`, so it is proved here for a
general finite index type. -/

section Folding

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
/-- `PCP.BoolCube.neg` is an involution on the cube. -/
theorem neg_involutive : Function.Involutive (PCP.BoolCube.neg (α := I)) := by
  intro x
  funext a
  simp [PCP.BoolCube.neg]

omit [Fintype I] [DecidableEq I] in
/-- `χ_α(−x) = (−1)^{|α|} χ_α(x)`: the general-index form of
`PCP.Dinur.LongCode.chi_negInput`. -/
theorem chiB_neg (α : Finset I) (x : I → Bool) :
    chiB α (PCP.BoolCube.neg x) = (-1) ^ α.card * chiB α x := by
  classical
  rw [chiB_apply, chiB_apply]
  rw [show (∏ i ∈ α, signOf (PCP.BoolCube.neg x i)) = ∏ i ∈ α, ((-1) * signOf (x i)) from
    Finset.prod_congr rfl (fun i _ => by
      simp only [PCP.BoolCube.neg_apply]
      cases x i <;> simp [signOf])]
  rw [Finset.prod_mul_distrib, Finset.prod_const]

/-- If `T` is an involution of the cube under which the Fourier summand `A(x)·χ_α(x)` is negated,
then `Â_α = 0`.  General-index form of
`PCP.Dinur.LongCode.Acoeff_eq_zero_of_summand_neg`. -/
theorem fourierCoeff_eq_zero_of_summand_neg (A : (I → Bool) → ℝ) (α : Finset I)
    (T : (I → Bool) → (I → Bool)) (hT : Function.Involutive T)
    (hflip : ∀ x, A (T x) * chiB α (T x) = - (A x * chiB α x)) :
    fourierCoeff A α = 0 := by
  classical
  unfold fourierCoeff expect
  have hsum : (∑ x : I → Bool, A x * chiB α x) = 0 := by
    have hreindex : (∑ x : I → Bool, A (T x) * chiB α (T x))
        = ∑ x : I → Bool, A x * chiB α x := by
      apply Finset.sum_bijective T hT.bijective
      · intro x; simp
      · intro x _; rfl
    have hneg : (∑ x : I → Bool, A (T x) * chiB α (T x))
        = - ∑ x : I → Bool, A x * chiB α x := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun x _ => hflip x)
    rw [hreindex] at hneg
    linarith [hneg]
  rw [hsum]
  simp

/-- Folded tables have vanishing even-degree Fourier coefficients (§4).
General-index form of `PCP.Dinur.LongCode.Acoeff_eq_zero_of_foldedTrue_even`. -/
theorem fourierCoeff_eq_zero_of_folded_even {T : (I → Bool) → Bool}
    (hT : PCP.BoolCube.Folded T) {α : Finset I} (hα : Even α.card) :
    fourierCoeff (fun f => signOf (T f)) α = 0 := by
  refine fourierCoeff_eq_zero_of_summand_neg _ α PCP.BoolCube.neg neg_involutive ?_
  intro x
  have hsign : signOf (T (PCP.BoolCube.neg x)) = - signOf (T x) := by
    rw [hT x]
    cases T x <;> simp [signOf]
  have hchi : chiB α (PCP.BoolCube.neg x) = chiB α x := by
    rw [chiB_neg, hα.neg_one_pow, one_mul]
  simp only [hsign, hchi]
  ring

/-- **Parseval on a `±1` table**: `∑_α T̂_α² = 1`. -/
theorem sum_fourierCoeff_signOf_sq (T : (I → Bool) → Bool) :
    (∑ α : Finset I, fourierCoeff (fun f => signOf (T f)) α ^ 2) = 1 := by
  rw [parseval]
  have hone : (fun s : I → Bool => (signOf (T s)) ^ 2) = fun _ => (1 : ℝ) := by
    funext s
    cases T s <;> norm_num [signOf]
  rw [hone, expect_const]

end Folding

/-! ## A Cauchy–Schwarz helper -/

/-- Cauchy–Schwarz in the form used for the `γ_β` estimates: if the squares sum to at most `E`,
then the absolute values sum to at most `√(|s|·E)`. -/
theorem sum_abs_le_sqrt {ι : Type*} (s : Finset ι) (f : ι → ℝ) (E : ℝ)
    (h : ∑ i ∈ s, f i ^ 2 ≤ E) :
    ∑ i ∈ s, |f i| ≤ Real.sqrt (s.card * E) := by
  have hnn : (0 : ℝ) ≤ ∑ i ∈ s, |f i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hcs : (∑ i ∈ s, |f i|) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, |f i| ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have habs : (∑ i ∈ s, |f i| ^ 2) = ∑ i ∈ s, f i ^ 2 :=
    Finset.sum_congr rfl (fun i _ => sq_abs (f i))
  rw [habs] at hcs
  have hle : (∑ i ∈ s, |f i|) ^ 2 ≤ (s.card : ℝ) * E := by
    refine hcs.trans ?_
    exact mul_le_mul_of_nonneg_left h (by positivity)
  calc ∑ i ∈ s, |f i| = Real.sqrt ((∑ i ∈ s, |f i|) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt ((s.card : ℝ) * E) := Real.sqrt_le_sqrt hle

/-! ## Counting odd-cardinality subsets -/

/-- Exactly half of the subsets of a nonempty `β` have odd cardinality.  Proved from
`Finset.sum_powerset_neg_one_pow_card_of_nonempty` (the even/odd counts have equal difference `0`)
together with `Finset.card_powerset`. -/
theorem card_filter_not_even_powerset {ι : Type*} [DecidableEq ι] {β : Finset ι}
    (hβ : β.Nonempty) :
    (β.powerset.filter (fun γ => ¬ Even γ.card)).card = 2 ^ (β.card - 1) := by
  classical
  set E := β.powerset.filter (fun γ => Even γ.card) with hE
  set O := β.powerset.filter (fun γ => ¬ Even γ.card) with hO
  have hsplit : E.card + O.card = 2 ^ β.card := by
    rw [hE, hO, Finset.card_filter_add_card_filter_not, Finset.card_powerset]
  have hzero : (∑ γ ∈ β.powerset, (-1 : ℤ) ^ γ.card) = 0 :=
    Finset.sum_powerset_neg_one_pow_card_of_nonempty hβ
  have hsplit2 : (∑ γ ∈ E, (-1 : ℤ) ^ γ.card) + (∑ γ ∈ O, (-1 : ℤ) ^ γ.card)
      = ∑ γ ∈ β.powerset, (-1 : ℤ) ^ γ.card := by
    rw [hE, hO]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hEsum : (∑ γ ∈ E, (-1 : ℤ) ^ γ.card) = E.card := by
    rw [Finset.sum_congr rfl (fun γ hγ => ?_), Finset.sum_const, nsmul_eq_mul, mul_one]
    exact ((Finset.mem_filter.mp hγ).2).neg_one_pow
  have hOsum : (∑ γ ∈ O, (-1 : ℤ) ^ γ.card) = -(O.card : ℤ) := by
    rw [Finset.sum_congr rfl (fun γ hγ => ?_), Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one]
    exact (Nat.not_even_iff_odd.mp ((Finset.mem_filter.mp hγ).2)).neg_one_pow
  rw [hEsum, hOsum, hzero] at hsplit2
  have hEO : E.card = O.card := by
    have : (E.card : ℤ) = (O.card : ℤ) := by linarith
    exact_mod_cast this
  have hpos : 1 ≤ β.card := Finset.card_pos.mpr hβ
  have hcard : 2 ^ β.card = 2 * 2 ^ (β.card - 1) := by
    obtain ⟨n, hn⟩ : ∃ n, β.card = n + 1 := ⟨β.card - 1, by omega⟩
    rw [hn, Nat.add_sub_cancel, pow_succ, Nat.mul_comm]
  omega

end

/-! ## The Fourier coefficients of the inner verifier's oracles -/

section Coefficients

variable {p : ℕ} {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜] {C : (Fin p → 𝒜) → Bool}

noncomputable section

/-- `Â_{i,α}`, the `α`-th Fourier coefficient of the table `Aᵢ` (§4). -/
def Acoef (O : Oracles C) (i : Fin p) (α : Finset 𝒜) : ℝ :=
  fourierCoeff (fun f => signOf (O.A i f)) α

/-- `B̂_β`, the `β`-th Fourier coefficient of the table `B` (§4). -/
def Bcoef (O : Oracles C) (β : Finset (SatSet C)) : ℝ :=
  fourierCoeff (fun g => signOf (O.B g)) β

/-- `γ_β = ∑_{β' ⊆ β} |B̂_{β'}|` (§4). -/
def gammaCoef (O : Oracles C) (β : Finset (SatSet C)) : ℝ :=
  ∑ β' ∈ β.powerset, |Bcoef O β'|

theorem gammaCoef_nonneg (O : Oracles C) (β : Finset (SatSet C)) : 0 ≤ gammaCoef O β :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

/-- Parseval for `B` (§4): the table is `±1`-valued. -/
theorem sum_Bcoef_sq (O : Oracles C) : (∑ β : Finset (SatSet C), Bcoef O β ^ 2) = 1 :=
  sum_fourierCoeff_signOf_sq O.B

/-- Parseval for `Aᵢ` (§4). -/
theorem sum_Acoef_sq (O : Oracles C) (i : Fin p) : (∑ α : Finset 𝒜, Acoef O i α ^ 2) = 1 :=
  sum_fourierCoeff_signOf_sq (O.A i)

theorem abs_Acoef_le_one (O : Oracles C) (i : Fin p) (α : Finset 𝒜) : |Acoef O i α| ≤ 1 := by
  classical
  have hle : Acoef O i α ^ 2 ≤ ∑ α' : Finset 𝒜, Acoef O i α' ^ 2 :=
    Finset.single_le_sum (f := fun α' => Acoef O i α' ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ α)
  rw [sum_Acoef_sq] at hle
  nlinarith [abs_nonneg (Acoef O i α), sq_abs (Acoef O i α)]

theorem abs_Bcoef_le_one (O : Oracles C) (β : Finset (SatSet C)) : |Bcoef O β| ≤ 1 := by
  classical
  have hle : Bcoef O β ^ 2 ≤ ∑ β' : Finset (SatSet C), Bcoef O β' ^ 2 :=
    Finset.single_le_sum (f := fun β' => Bcoef O β' ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ β)
  rw [sum_Bcoef_sq] at hle
  nlinarith [abs_nonneg (Bcoef O β), sq_abs (Bcoef O β)]

/-- Folding kills every even-degree coefficient of `B` (§4). -/
theorem Bcoef_eq_zero_of_even (O : Oracles C) (hB : PCP.BoolCube.Folded O.B)
    {β : Finset (SatSet C)} (hβ : Even β.card) : Bcoef O β = 0 :=
  fourierCoeff_eq_zero_of_folded_even hB hβ

/-! ## The weights `η₁, η₃, η₅` (Appendix D) -/

/-- `η_k = ∑_{|β| = k} B̂_β²` (Appendix D). -/
def eta (O : Oracles C) (k : ℕ) : ℝ :=
  ∑ β ∈ Finset.univ.filter (fun β : Finset (SatSet C) => β.card = k), Bcoef O β ^ 2

/-- `η_{≥k} = ∑_{|β| ≥ k} B̂_β²` (Appendix D, the paper's `η₅`). -/
def etaGe (O : Oracles C) (k : ℕ) : ℝ :=
  ∑ β ∈ Finset.univ.filter (fun β : Finset (SatSet C) => k ≤ β.card), Bcoef O β ^ 2

theorem eta_nonneg (O : Oracles C) (k : ℕ) : 0 ≤ eta O k :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem etaGe_nonneg (O : Oracles C) (k : ℕ) : 0 ≤ etaGe O k :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- `η₁ + η₃ + η₅ = 1` (Appendix D): folding kills every even `|β|` — including `β = ∅` —
and the remaining cardinalities `1`, `3`, `≥ 5` exhaust the rest. -/
theorem eta_sum_eq_one (O : Oracles C) (hB : PCP.BoolCube.Folded O.B) :
    eta O 1 + eta O 3 + etaGe O 5 = 1 := by
  classical
  set S₁ := Finset.univ.filter (fun β : Finset (SatSet C) => β.card = 1) with hS₁
  set S₃ := Finset.univ.filter (fun β : Finset (SatSet C) => β.card = 3) with hS₃
  set S₅ := Finset.univ.filter (fun β : Finset (SatSet C) => 5 ≤ β.card) with hS₅
  have hd13 : Disjoint S₁ S₃ := by
    rw [Finset.disjoint_left]
    intro γ h1 h3
    rw [hS₁, Finset.mem_filter] at h1
    rw [hS₃, Finset.mem_filter] at h3
    omega
  have hd5 : Disjoint (S₁ ∪ S₃) S₅ := by
    rw [Finset.disjoint_left]
    intro γ h13 h5
    rw [hS₅, Finset.mem_filter] at h5
    rcases Finset.mem_union.mp h13 with h | h
    · rw [hS₁, Finset.mem_filter] at h; omega
    · rw [hS₃, Finset.mem_filter] at h; omega
  have he1 : eta O 1 = ∑ γ ∈ S₁, Bcoef O γ ^ 2 := rfl
  have he3 : eta O 3 = ∑ γ ∈ S₃, Bcoef O γ ^ 2 := rfl
  have he5 : etaGe O 5 = ∑ γ ∈ S₅, Bcoef O γ ^ 2 := rfl
  have hsum : eta O 1 + eta O 3 + etaGe O 5
      = ∑ β ∈ (S₁ ∪ S₃) ∪ S₅, Bcoef O β ^ 2 := by
    rw [Finset.sum_union hd5, Finset.sum_union hd13, he1, he3, he5]
  rw [hsum, ← sum_Bcoef_sq O]
  refine Finset.sum_subset (Finset.subset_univ ((S₁ ∪ S₃) ∪ S₅)) ?_
  intro γ _ hγ
  have hcard : Even γ.card := by
    have h1 : γ.card ≠ 1 := by
      intro h; exact hγ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
    have h3 : γ.card ≠ 3 := by
      intro h; exact hγ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
    have h5 : ¬ (5 ≤ γ.card) := by
      intro h; exact hγ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    rw [Nat.even_iff]
    omega
  rw [Bcoef_eq_zero_of_even O hB hcard]
  ring

theorem eta_le_one (O : Oracles C) (k : ℕ) : eta O k ≤ 1 := by
  classical
  have := sum_Bcoef_sq O
  have hle : eta O k ≤ ∑ β : Finset (SatSet C), Bcoef O β ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [this] at hle
  exact hle

theorem etaGe_le_one (O : Oracles C) (k : ℕ) : etaGe O k ≤ 1 := by
  classical
  have hs := sum_Bcoef_sq O
  have hle : etaGe O k ≤ ∑ β : Finset (SatSet C), Bcoef O β ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [hs] at hle
  exact hle

/-! ## The `γ_β` estimates (Appendix D)

We split `β.powerset` by cardinality; the even levels vanish by folding, and each odd level is
bounded by Cauchy–Schwarz against Parseval. -/

/-- `γ_β` split into cardinality levels. -/
theorem gammaCoef_eq_sum_levels (O : Oracles C) (β : Finset (SatSet C)) :
    gammaCoef O β
      = ∑ k ∈ Finset.range (β.card + 1), ∑ γ ∈ Finset.powersetCard k β, |Bcoef O γ| := by
  classical
  unfold gammaCoef
  have key : (∑ k ∈ Finset.range (β.card + 1), ∑ γ ∈ β.powerset with γ.card = k, |Bcoef O γ|)
      = ∑ γ ∈ β.powerset, |Bcoef O γ| := by
    refine Finset.sum_fiberwise_of_maps_to ?_ _
    intro γ hγ
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Finset.card_le_card (Finset.mem_powerset.mp hγ)
  rw [← key]
  exact Finset.sum_congr rfl (fun k _ => by rw [Finset.powersetCard_eq_filter])

/-- An even level of `γ_β` vanishes (folding, §4). -/
theorem sum_abs_Bcoef_powersetCard_even (O : Oracles C) (hB : PCP.BoolCube.Folded O.B)
    (β : Finset (SatSet C)) {k : ℕ} (hk : Even k) :
    (∑ γ ∈ Finset.powersetCard k β, |Bcoef O γ|) = 0 := by
  classical
  refine Finset.sum_eq_zero (fun γ hγ => ?_)
  have hcard : γ.card = k := (Finset.mem_powersetCard.mp hγ).2
  rw [Bcoef_eq_zero_of_even O hB (hcard ▸ hk), abs_zero]

/-- Cauchy–Schwarz on the level-`k` part of `γ_β`: at most `√(C(|β|,k)·η_k)`. -/
theorem sum_abs_Bcoef_powersetCard_le (O : Oracles C) (β : Finset (SatSet C)) (k : ℕ) :
    (∑ γ ∈ Finset.powersetCard k β, |Bcoef O γ|)
      ≤ Real.sqrt ((β.card.choose k : ℝ) * eta O k) := by
  classical
  have hsub : Finset.powersetCard k β
      ⊆ Finset.univ.filter (fun γ : Finset (SatSet C) => γ.card = k) := by
    intro γ hγ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_powersetCard.mp hγ).2⟩
  have hE : (∑ γ ∈ Finset.powersetCard k β, Bcoef O γ ^ 2) ≤ eta O k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  have h := sum_abs_le_sqrt (Finset.powersetCard k β) (fun γ => Bcoef O γ) (eta O k) hE
  rwa [Finset.card_powersetCard] at h

/-- `|β| = 1`: `γ_β ≤ √η₁` (Appendix D). -/
theorem gammaCoef_card_one_le (O : Oracles C) (hB : PCP.BoolCube.Folded O.B)
    {β : Finset (SatSet C)} (hβ : β.card = 1) :
    gammaCoef O β ≤ Real.sqrt (eta O 1) := by
  classical
  rw [gammaCoef_eq_sum_levels, hβ]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  rw [sum_abs_Bcoef_powersetCard_even O hB β (by decide : Even 0), zero_add]
  have h := sum_abs_Bcoef_powersetCard_le O β 1
  rw [hβ] at h
  simpa using h

/-- `|β| = 3`: `γ_β ≤ √η₃ + √(3η₁)` (Appendix D). -/
theorem gammaCoef_card_three_le (O : Oracles C) (hB : PCP.BoolCube.Folded O.B)
    {β : Finset (SatSet C)} (hβ : β.card = 3) :
    gammaCoef O β ≤ Real.sqrt (eta O 3) + Real.sqrt (3 * eta O 1) := by
  classical
  rw [gammaCoef_eq_sum_levels, hβ]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [sum_abs_Bcoef_powersetCard_even O hB β (by decide : Even 0),
    sum_abs_Bcoef_powersetCard_even O hB β (by decide : Even 2)]
  have h1 := sum_abs_Bcoef_powersetCard_le O β 1
  have h3 := sum_abs_Bcoef_powersetCard_le O β 3
  rw [hβ] at h1 h3
  norm_num at h1 h3 ⊢
  linarith [h1, h3]

/-- `γ_β ≤ √(2^{|β|-1})`: Cauchy–Schwarz over the odd-cardinality subsets of `β` (the even ones
vanish by folding), against Parseval `∑ B̂² = 1`. -/
theorem gammaCoef_le_sqrt_two_pow (O : Oracles C) (hB : PCP.BoolCube.Folded O.B)
    {β : Finset (SatSet C)} (hβ : β.Nonempty) :
    gammaCoef O β ≤ Real.sqrt (2 ^ (β.card - 1)) := by
  classical
  set Odd' := β.powerset.filter (fun γ => ¬ Even γ.card) with hOdd
  have hsplit : gammaCoef O β = ∑ γ ∈ Odd', |Bcoef O γ| := by
    unfold gammaCoef
    rw [← Finset.sum_filter_add_sum_filter_not β.powerset (fun γ => Even γ.card)]
    rw [Finset.sum_eq_zero (fun γ hγ => ?_), zero_add]
    rw [Bcoef_eq_zero_of_even O hB (Finset.mem_filter.mp hγ).2, abs_zero]
  have hE : (∑ γ ∈ Odd', Bcoef O γ ^ 2) ≤ 1 := by
    rw [← sum_Bcoef_sq O]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have h := sum_abs_le_sqrt Odd' (fun γ => Bcoef O γ) 1 hE
  rw [hOdd, card_filter_not_even_powerset hβ] at h
  rw [hsplit, hOdd]
  simpa using h

/-- `|β| ≥ 5`: `γ_β ≤ √(2^{|β|-1})` (Appendix D).

The paper writes the tail bound as `2^{(|β|-1)/2}`.  With integer halving that is smaller than
`√(2^{|β|-1})` for even `|β|` (at `|β| = 6`: `4 < √(2⁵) = 5.65…`); the two coincide for odd `|β|`
(`gammaCoef_le_two_pow_of_odd`), and only odd `|β|` matters for bound (4), since `B̂_β = 0` for
even `|β|`. -/
theorem gammaCoef_card_ge_five_le (O : Oracles C) (hB : PCP.BoolCube.Folded O.B)
    {β : Finset (SatSet C)} (hβ : 5 ≤ β.card) :
    gammaCoef O β ≤ Real.sqrt (2 ^ (β.card - 1)) := by
  refine gammaCoef_le_sqrt_two_pow O hB ?_
  rw [← Finset.card_pos]
  omega

/-- For odd `|β|` the bound of `gammaCoef_le_sqrt_two_pow` is exactly the paper's
`2^{(|β|-1)/2}` (Appendix D). -/
theorem gammaCoef_le_two_pow_of_odd (O : Oracles C) (hB : PCP.BoolCube.Folded O.B)
    {β : Finset (SatSet C)} (hβ : β.Nonempty) (hodd : Odd β.card) :
    gammaCoef O β ≤ (2 : ℝ) ^ ((β.card - 1) / 2) := by
  refine (gammaCoef_le_sqrt_two_pow O hB hβ).trans (le_of_eq ?_)
  obtain ⟨n, hn⟩ := hodd
  have hcard : β.card - 1 = 2 * n := by omega
  rw [hcard, show (2 * n) / 2 = n by omega,
    show ((2 : ℝ) ^ (2 * n)) = ((2 : ℝ) ^ n) ^ 2 by rw [← pow_mul, Nat.mul_comm]]
  exact Real.sqrt_sq (by positivity)

end

end Coefficients

end Inner
end
end PCP.HarshaSudan
