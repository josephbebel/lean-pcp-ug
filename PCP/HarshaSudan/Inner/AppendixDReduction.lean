import PCP.HarshaSudan.Inner.AppendixDPolynomial
import PCP.HarshaSudan.Inner.FourierBound

/-!
# Harsha–Sudan, Appendix D: reducing bound (4) to `λ₁(η₁) + η₃λ₂(η₁) + Cη₅`

This file proves the Fourier-analytic part of Appendix D of

> Harsha, Sudan, *Small PCPs with low query complexity* (ECCC TR00-061).

The module `PCP.HarshaSudan.Inner.AppendixDPolynomial` proves the real-analysis part, the vertex
argument on the simplex `η₁ + η₃ + η₅ = 1` ending in
`PCP.HarshaSudan.AppendixD.appendixD_endpoint`.  This file proves the other step: the `β`-sum of
bound (4)

> `1/4 + (1/4) ∑_β B̂_β² ( ∏_i |Â_{i,π_i(β)}| (1+γ_β)²/2^{|β|} + (1/4)(1+γ_β)⁴/4^{|β|} )`

"can be shown to be less than"

> `1/4 + (1/4)[2η₁δ + η₃(1+√(1-η₁)+√(3η₁))²/8 + (25/32)η₅]`
> `    + (1/4)[η₁(1+√η₁)⁴/16 + η₃(1+√(1-η₁)+√(3η₁))⁴/256 + (5⁴/4⁶)η₅]`.

The proof partitions the `β`-sum by `|β| ∈ {even} ∪ {1} ∪ {3} ∪ {≥ 5}`: the even levels
vanish by folding (`betaTerm_eq_zero_of_even`), and the other three levels are bounded by the
per-cardinality lemmas of the module `PCP.HarshaSudan.Inner.FourierBound`.

The `|β| = 1` level is the only place Claim 13's *negated* hypothesis enters
(§4): for `β = {x}` a singleton,
`β.image (π_i) = {π_i x}`, so a single index `i` with `|Â_{i,{π_i x}}| < δ` already forces
`∏_i |Â_{i,π_i(β)}| ≤ δ`, the remaining factors being bounded by `1` (`abs_Acoef_le_one`).
That is `prod_abs_Acoef_singleton_le`.

## Main results

* `prod_abs_Acoef_singleton_le` — the `|β| = 1` product bound from a single small coefficient.
* `sum_betaTerm_eq_three_parts` — the `|β| ∈ {1, 3, ≥5}` partition of the `β`-sum of (4).
* `fourierBound_le_etaExpression` — bound (4) `≤ 1/4 + (1/4)(2η₁δ + η₁(1+√η₁)⁴/16
  + η₃λ₂(η₁) + Cη₅)`.
* `fourierBound_le_half_add_half_delta` — **Appendix D's conclusion**:
  bound (4) is at most `1/2 + δ/2`.
-/

namespace PCP.HarshaSudan
section
namespace Inner

open PCP.HarshaSudan Boolean.CubeFourier

open scoped BigOperators

noncomputable section

/-! ## Two real-arithmetic steps of Appendix D

The paper's displayed bound replaces the `|β| = 1` weight `(1+√η₁)²/2` by the constant `2`
(legitimate because `√η₁ ≤ 1`), and the `|β| = 3` weight `√η₃` by the cruder `√(1-η₁)`
(legitimate because `η₃ ≤ 1 - η₁` on the simplex).  Both are one-variable inequalities. -/

/-- `√η ≤ 1` for `0 ≤ η ≤ 1`. -/
theorem sqrt_le_one_of_le_one {η : ℝ} (h1 : η ≤ 1) : Real.sqrt η ≤ 1 := by
  simpa using Real.sqrt_le_sqrt h1

/-- The `|β| = 1` coefficient step (Appendix D): `(1+√η₁)²/2 ≤ 2`, so the level-`1`
contribution is at most the paper's `2η₁δ + η₁(1+√η₁)⁴/16`. -/
theorem card_one_coeff_le (η δ : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (hδ : 0 ≤ δ) :
    η * (δ * (1 + Real.sqrt η) ^ 2 / 2 + (1 / 4) * (1 + Real.sqrt η) ^ 4 / 4)
      ≤ 2 * η * δ + η * (1 + Real.sqrt η) ^ 4 / 16 := by
  have ht0 : 0 ≤ Real.sqrt η := Real.sqrt_nonneg η
  have ht1 : Real.sqrt η ≤ 1 := sqrt_le_one_of_le_one h1
  have hsq : (1 + Real.sqrt η) ^ 2 ≤ 4 := by nlinarith
  have hprod : 0 ≤ η * δ := mul_nonneg h0 hδ
  nlinarith [mul_nonneg hprod (by linarith : (0 : ℝ) ≤ 4 - (1 + Real.sqrt η) ^ 2)]

/-- The `|β| = 3` coefficient step (Appendix D): on the simplex `η₃ ≤ 1 - η₁`, so
`√η₃ ≤ √(1-η₁)` and the level-`3` weight is at most the paper's `λ₂(η₁)`. -/
theorem card_three_coeff_le (η₁ η₃ : ℝ) (hle : η₃ ≤ 1 - η₁) :
    (1 + (Real.sqrt η₃ + Real.sqrt (3 * η₁))) ^ 2 / 8
        + (1 / 4) * (1 + (Real.sqrt η₃ + Real.sqrt (3 * η₁))) ^ 4 / 64
      ≤ PCP.HarshaSudan.AppendixD.lam2 η₁ := by
  have h3 : (0 : ℝ) ≤ Real.sqrt η₃ := Real.sqrt_nonneg _
  have h31 : (0 : ℝ) ≤ Real.sqrt (3 * η₁) := Real.sqrt_nonneg _
  have ha0 : (0 : ℝ) ≤ 1 + (Real.sqrt η₃ + Real.sqrt (3 * η₁)) := by linarith
  have hab : 1 + (Real.sqrt η₃ + Real.sqrt (3 * η₁))
      ≤ 1 + Real.sqrt (1 - η₁) + Real.sqrt (3 * η₁) := by
    have := Real.sqrt_le_sqrt hle
    linarith
  have hmono := PCP.HarshaSudan.AppendixD.quartic_mono ha0 hab
  unfold PCP.HarshaSudan.AppendixD.lam2
  linarith

/-! ## The reduction of bound (4) -/

section Reduction

variable {p : ℕ} {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜] {C : (Fin p → 𝒜) → Bool}

/-- A single small Fourier coefficient at a singleton `β = {x}` already caps the whole product:
`∏_i |Â_{i,parityImage(π_i,{x})}| ≤ δ` as soon as *some* `i₀` has
`|Â_{i₀,{π_{i₀}(x)}}| ≤ δ`
(§4).  The remaining factors are bounded by `1` (`abs_Acoef_le_one`). -/
theorem prod_abs_Acoef_singleton_le (O : Oracles C) {δ : ℝ} (x : SatSet C) {i₀ : Fin p}
    (hi₀ : |Acoef O i₀ {proj C i₀ x}| ≤ δ) :
    (∏ i : Fin p,
      |Acoef O i (PCP.Fourier.parityImage (proj C i) ({x} : Finset (SatSet C)))|) ≤ δ := by
  classical
  have himg : ∀ i : Fin p,
      PCP.Fourier.parityImage (proj C i) ({x} : Finset (SatSet C)) = {proj C i x} := by
    intro i
    ext a
    rw [PCP.Fourier.mem_parityImage_iff]
    by_cases h : a = proj C i x
    · subst a
      have hf : ({x} : Finset (SatSet C)).filter (fun b => proj C i b = proj C i x) = {x} := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · intro hb
          exact hb.1
        · intro hb
          have hb' : b = x := by simpa using hb
          subst b
          simp
      simp [hf, Odd]
    · have hf : ({x} : Finset (SatSet C)).filter (fun b => proj C i b = a) = ∅ := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        intro hb
        have hb' : b = x := hb.1
        subst b
        exact h hb.2.symm
      simp [hf, h, Odd]
  simp only [himg]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
  have hrest : (∏ i ∈ (Finset.univ : Finset (Fin p)).erase i₀, |Acoef O i {proj C i x}|) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => abs_Acoef_le_one O i _)
  have hrest0 : (0 : ℝ) ≤ ∏ i ∈ (Finset.univ : Finset (Fin p)).erase i₀,
      |Acoef O i {proj C i x}| :=
    Finset.prod_nonneg (fun _ _ => abs_nonneg _)
  have h0 : (0 : ℝ) ≤ |Acoef O i₀ {proj C i₀ x}| := abs_nonneg _
  nlinarith

/-- The `|β| = 1` summand under Claim 13's negated hypothesis (§4, Appendix D): if every
`x` has some `i` with `|Â_{i,{π_i x}}| < δ`, then for `|β| = 1`,
`betaTerm O β ≤ B̂_β² (δ(1+√η₁)²/2 + (1/4)(1+√η₁)⁴/4)`. -/
theorem betaTerm_card_one_le_of_small (O : Oracles C) (hB : PCP.BoolCube.Folded O.B)
    {β : Finset (SatSet C)} (hβ : β.card = 1) {δ : ℝ}
    (hsmall : ∀ x : SatSet C, ∃ i : Fin p, |Acoef O i {proj C i x}| < δ) :
    betaTerm O β
      ≤ Bcoef O β ^ 2
          * (δ * (1 + Real.sqrt (eta O 1)) ^ 2 / 2
              + (1 / 4) * (1 + Real.sqrt (eta O 1)) ^ 4 / 4) := by
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hβ
  obtain ⟨i₀, hi₀⟩ := hsmall x
  exact betaTerm_card_one_le O hB hβ (prod_abs_Acoef_singleton_le O x hi₀.le)

/-- Pull a constant out of `η_k` (Appendix D). -/
theorem eta_mul_eq_sum (O : Oracles C) (k : ℕ) (K : ℝ) :
    eta O k * K
      = ∑ β ∈ Finset.univ.filter (fun β : Finset (SatSet C) => β.card = k),
          Bcoef O β ^ 2 * K := by
  unfold eta
  rw [Finset.sum_mul]

/-- The `|β| = 1` part of the `β`-sum of (4), in terms of `η₁` (Appendix D). -/
theorem sum_betaTerm_card_one_le (O : Oracles C) (hB : PCP.BoolCube.Folded O.B) {δ : ℝ}
    (hsmall : ∀ x : SatSet C, ∃ i : Fin p, |Acoef O i {proj C i x}| < δ) :
    (∑ β ∈ Finset.univ.filter (fun β : Finset (SatSet C) => β.card = 1), betaTerm O β)
      ≤ eta O 1 * (δ * (1 + Real.sqrt (eta O 1)) ^ 2 / 2
          + (1 / 4) * (1 + Real.sqrt (eta O 1)) ^ 4 / 4) := by
  classical
  rw [eta_mul_eq_sum]
  refine Finset.sum_le_sum (fun β hβ => ?_)
  exact betaTerm_card_one_le_of_small O hB (Finset.mem_filter.mp hβ).2 hsmall

/-- The `|β| = 3` part of the `β`-sum of (4), in terms of `η₁` and `η₃` (Appendix D). -/
theorem sum_betaTerm_card_three_le (O : Oracles C) (hB : PCP.BoolCube.Folded O.B) :
    (∑ β ∈ Finset.univ.filter (fun β : Finset (SatSet C) => β.card = 3), betaTerm O β)
      ≤ eta O 3 * ((1 + (Real.sqrt (eta O 3) + Real.sqrt (3 * eta O 1))) ^ 2 / 8
          + (1 / 4) * (1 + (Real.sqrt (eta O 3) + Real.sqrt (3 * eta O 1))) ^ 4 / 64) := by
  classical
  rw [eta_mul_eq_sum]
  refine Finset.sum_le_sum (fun β hβ => ?_)
  exact betaTerm_card_three_le O hB (Finset.mem_filter.mp hβ).2

/-- The `β`-sum of (4) splits into its `|β| ∈ {1, 3, ≥ 5}` parts: every other cardinality is even
and contributes nothing (`betaTerm_eq_zero_of_even`, folding in §4). -/
theorem sum_betaTerm_eq_three_parts (O : Oracles C) (hB : PCP.BoolCube.Folded O.B) :
    (∑ β : Finset (SatSet C), betaTerm O β)
      = (∑ β ∈ Finset.univ.filter (fun β : Finset (SatSet C) => β.card = 1), betaTerm O β)
        + (∑ β ∈ Finset.univ.filter (fun β : Finset (SatSet C) => β.card = 3), betaTerm O β)
        + (∑ β ∈ Finset.univ.filter (fun β : Finset (SatSet C) => 5 ≤ β.card), betaTerm O β) := by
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
  have hsum : (∑ β ∈ (S₁ ∪ S₃) ∪ S₅, betaTerm O β)
      = (∑ β ∈ S₁, betaTerm O β) + (∑ β ∈ S₃, betaTerm O β) + ∑ β ∈ S₅, betaTerm O β := by
    rw [Finset.sum_union hd5, Finset.sum_union hd13]
  rw [← hsum]
  refine (Finset.sum_subset (Finset.subset_univ ((S₁ ∪ S₃) ∪ S₅)) ?_).symm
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
  exact betaTerm_eq_zero_of_even O hB hcard

/-- The reduction of bound (4) to `λ₁(η₁) + η₃λ₂(η₁) + Cη₅` (Appendix D): for folded `B`,
`δ > 0` and Claim 13's negated hypothesis `hsmall` (§4),
`fourierBound O ≤ 1/4 + (1/4)(2η₁δ + η₁(1+√η₁)⁴/16 + η₃·λ₂(η₁) + C·η_{≥5})`. -/
theorem fourierBound_le_etaExpression (O : Oracles C) (δ : ℝ) (hδ : 0 < δ)
    (hB : PCP.BoolCube.Folded O.B)
    (hsmall : ∀ x : SatSet C, ∃ i : Fin p, |Acoef O i {proj C i x}| < δ) :
    fourierBound O ≤
      1 / 4 + (1 / 4) * (2 * eta O 1 * δ + eta O 1 * (1 + Real.sqrt (eta O 1)) ^ 4 / 16
        + eta O 3 * PCP.HarshaSudan.AppendixD.lam2 (eta O 1)
        + PCP.HarshaSudan.AppendixD.bigC * etaGe O 5) := by
  classical
  have hsimplex := eta_sum_eq_one O hB
  have h1nn := eta_nonneg O 1
  have h3nn := eta_nonneg O 3
  have h5nn := etaGe_nonneg O 5
  have h1le : eta O 1 ≤ 1 := by linarith
  have h3le : eta O 3 ≤ 1 - eta O 1 := by linarith
  -- the three levels
  have hs1 := sum_betaTerm_card_one_le O hB hsmall
  have hs3 := sum_betaTerm_card_three_le O hB
  have hs5 := sum_betaTerm_card_ge_five_le O hB
  -- and the two coefficient steps
  have hc1 := card_one_coeff_le (eta O 1) δ h1nn h1le hδ.le
  have hc3 : eta O 3 * ((1 + (Real.sqrt (eta O 3) + Real.sqrt (3 * eta O 1))) ^ 2 / 8
      + (1 / 4) * (1 + (Real.sqrt (eta O 3) + Real.sqrt (3 * eta O 1))) ^ 4 / 64)
      ≤ eta O 3 * PCP.HarshaSudan.AppendixD.lam2 (eta O 1) :=
    mul_le_mul_of_nonneg_left (card_three_coeff_le (eta O 1) (eta O 3) h3le) h3nn
  have hc5 : (25 / 32 + 625 / 4096 : ℝ) * etaGe O 5
      = PCP.HarshaSudan.AppendixD.bigC * etaGe O 5 := by
    unfold PCP.HarshaSudan.AppendixD.bigC
    ring
  rw [fourierBound, sum_betaTerm_eq_three_parts O hB]
  rw [hc5] at hs5
  linarith

/-- **Appendix D's conclusion**: bound (4) is at most `1/2 + δ/2`.

This is `fourierBound_le_etaExpression` chained with the vertex argument
`PCP.HarshaSudan.AppendixD.appendixD_endpoint` at `η₁ := eta O 1`, `η₃ := eta O 3`,
`η₅ := etaGe O 5`, whose simplex constraint is `eta_sum_eq_one`. -/
theorem fourierBound_le_half_add_half_delta (O : Oracles C) (δ : ℝ) (hδ : 0 < δ)
    (hB : PCP.BoolCube.Folded O.B)
    (hsmall : ∀ x : SatSet C, ∃ i : Fin p, |Acoef O i {proj C i x}| < δ) :
    fourierBound O ≤ 1 / 2 + δ / 2 :=
  (fourierBound_le_etaExpression O δ hδ hB hsmall).trans
    (PCP.HarshaSudan.AppendixD.appendixD_endpoint (eta O 1) (eta O 3) (etaGe O 5) δ
      (eta_nonneg O 1) (eta_nonneg O 3) (etaGe_nonneg O 5) (eta_sum_eq_one O hB) hδ.le)

end Reduction

end

end Inner
end
end PCP.HarshaSudan
