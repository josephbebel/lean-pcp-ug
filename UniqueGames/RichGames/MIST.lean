import UniqueGames.RichGames.MISTSource
import Invariance.Mossel.GaussianThreshold.Defs
import Gaussian.Borell.J.BaselineBound

/-!
# Theorem 2.6 (Majority is Stablest) in the `Z_m` long-code setting

Reference: M. Braverman, S. Khot and D. Minzer, *On Rich 2-to-1 Games*, ECCC TR19-141,
Theorem 2.6, and §5.2's "one needs to take `m` sufficiently large".

The soundness analysis of §5.2 (module `UniqueGames.RichGames.LongCodeReduction`) needs, at one
point, the Majority is Stablest theorem in the form

> `E[f] = E[g] = 1/m`, `f, g : [m]^N → [0,1]`, all influences below `δ`
> ⟹ `⟨f, T_ρ g⟩ ≤ Γ_ρ(1/m) + (small)`,

together with the choice of the alphabet size `m` that makes the right-hand side smaller than
the `β/2 = ε/(2m)` that §5.2's averaging argument produces. This file proves the two parts
separately.

* The choice of `m` is `exists_alphabet_gamma_le` below. It uses the quantitative Borell bound
  `Γ_ρ(1/q) ≤ (1/q) · q^{-(1-ρ)/(1+ρ)}` (`Gaussian.q_mul_borelGamma_one_div_q_le`), which says
  that for a fixed `ρ < 1` the benchmark is `o(1/q)`.  This is the only property of `Γ` the paper
  uses, and it is where `ρ < 1` is needed: at `ρ = 1` one has `Γ_1(θ) = θ` and no `m` works
  (`ugTest_rho_one_diag_wins` exhibits the resulting winning strategy).

* Theorem 2.6 itself is `mist_longCode_stability`, stated with the long-code definitions
  `UniqueGames.longCodeInner`, `longCodeNoise` and `UniqueGames.RichGames.longCodeInfluence`.  It
  is `mist_longCode_stability_core` of `UniqueGames.RichGames.MISTSource`, which instantiates the
  Majority is Stablest theorem of Mossel, *Gaussian bounds for noise correlation of functions*
  (formalized under `Invariance.Mossel.MIST`), at the one-coordinate projection block.

`exists_alphabet_influence_bound_aux` combines the two; it is the statement of
`UniqueGames.RichGames.exists_alphabet_influence_bound`.
-/

namespace UniqueGames.RichGames
open Gaussian


open scoped BigOperators

noncomputable section

/-! ## The Gaussian benchmark `Γ_ρ(1/q)` is `o(1/q)` for fixed `ρ < 1` -/

/-- A positive power of a large enough natural number beats any prescribed bound:
`(k + 2)^(-a) ≤ c` for some `k`, given `a, c > 0`.

It is stated with the alphabet shape `k + 2` (so `2 ≤ q` is built in and `NeZero q` is found by
instance search), the form used in `exists_alphabet_gamma_le`. -/
theorem exists_nat_rpow_neg_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-a) ≤ c := by
  set M : ℝ := (1 / c) ^ (1 / a) with hM
  have hMnonneg : 0 ≤ M := Real.rpow_nonneg (by positivity) _
  refine ⟨⌈M⌉₊, ?_⟩
  set q : ℝ := ((⌈M⌉₊ + 2 : ℕ) : ℝ) with hq
  have hqpos : 0 < q := by
    have : (0 : ℝ) < ((⌈M⌉₊ + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos (⌈M⌉₊ + 1)
    simpa [hq] using this
  have hMq : M ≤ q := by
    have h1 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
    have h2 : ((⌈M⌉₊ : ℕ) : ℝ) ≤ ((⌈M⌉₊ + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right ⌈M⌉₊ 2
    exact le_trans h1 (by rw [hq]; exact h2)
  -- `M ^ a = 1 / c`
  have hMa : M ^ a = 1 / c := by
    rw [hM, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / c)]
    rw [show (1 / a) * a = 1 by field_simp]
    simp
  have hpow : 1 / c ≤ q ^ a := by
    rw [← hMa]
    exact Real.rpow_le_rpow hMnonneg hMq ha.le
  have hqa_pos : 0 < q ^ a := Real.rpow_pos_of_pos hqpos a
  have hinv : (q ^ a)⁻¹ ≤ (1 / c)⁻¹ := by
    exact inv_anti₀ (by positivity) hpow
  calc q ^ (-a) = (q ^ a)⁻¹ := Real.rpow_neg hqpos.le a
    _ ≤ (1 / c)⁻¹ := hinv
    _ = c := by field_simp

/-- **§5.2's choice of the alphabet size.**

For a fixed correlation `0 < ρ < 1` and any target `c > 0` there is an alphabet size `q = k + 2`
with

`q · Γ_ρ(1/q) ≤ c`,

i.e. the Gaussian benchmark at mean `1/q` is at most `c/q`.  This is the only property of
`Γ` that §5.2 of TR19-141 uses, and it is where `ρ < 1` is needed. -/
theorem exists_alphabet_gamma_le {ρ c : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc : 0 < c) :
    ∃ k : ℕ, ((k + 2 : ℕ) : ℝ) *
        Invariance.Mossel.stabThrMax₂ ρ (1 / ((k + 2 : ℕ) : ℝ)) (1 / ((k + 2 : ℕ) : ℝ)) ≤ c := by
  have ha : 0 < (1 - ρ) / (1 + ρ) := div_pos (by linarith) (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_rpow_neg_le (a := (1 - ρ) / (1 + ρ)) ha hc
  refine ⟨k, ?_⟩
  have hbase := Gaussian.q_mul_borelGamma_one_div_q_le (q := k + 2) (ρ := ρ)
    (by omega) ⟨hρ0, hρ1⟩
  have hexp : -(1 - ρ) / (1 + ρ) = -((1 - ρ) / (1 + ρ)) := by ring
  rw [hexp] at hbase
  have hΓ : Invariance.Mossel.stabThrMax₂ ρ (1 / ((k + 2 : ℕ) : ℝ)) (1 / ((k + 2 : ℕ) : ℝ))
      = borelGamma ρ (1 / ((k + 2 : ℕ) : ℝ)) := rfl
  rw [hΓ]
  exact le_trans hbase hk

/-! ## Theorem 2.6 itself -/

/-- **Theorem 2.6 of TR19-141 (Majority is Stablest), in the `Z_m` long-code setting.**

For every alphabet size `q`, correlation `0 ≤ ρ < 1`, parameter `ρ'` with `√ρ ≤ ρ' < 1`, and
error `ε > 0`, there is an influence threshold `τ > 0` such that any two `[0,1]`-valued
functions on `[q]^N` all of whose influences are at most `τ` satisfy

`⟨f, T_ρ g⟩ ≤ Γ_{ρ'}(E[f], E[g]) + ε`.

Here `√ρ` bounds the maximal correlation of the `q`-ary `ρ`-noise pair.

The two-function form is needed: `Strategy` lets the two provers of `ugTest` answer with
different functions, so the quantity §5.2 controls is `⟨h_v^1, T_ρ h_v^2⟩`, and symmetrising it
would need `T_ρ` to be positive semidefinite.  It is also the form in which Mossel's theorem is
stated in `Invariance.Mossel`.

It is `mist_longCode_stability_core` of `UniqueGames.RichGames.MISTSource`: the
instantiation of the Majority is Stablest theorem
`mossel_thm_MIST_paper_orderedHybrid_finiteAtom_nonneg_uniformPrefix` at the one-coordinate
projection block `projectionBlockJointMass q 1 ρ`. -/
theorem mist_longCode_stability (q : ℕ) [NeZero q] {ρ ρ' ε : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hcorr : Real.sqrt ρ ≤ ρ') (hρ'1 : ρ' < 1) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ (N : ℕ) (f g : LongCodeRealFunc q N),
        (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) → (∀ z, g z ∈ Set.Icc (0 : ℝ) 1) →
        (∀ j : Fin N, longCodeInfluence (q := q) f j ≤ τ) →
        (∀ j : Fin N, longCodeInfluence (q := q) g j ≤ τ) →
        longCodeInner (q := q) f (longCodeNoise (q := q) ρ g)
          ≤ Invariance.Mossel.stabThrMax₂ ρ' (Probability.avg f) (Probability.avg g) + ε :=
  mist_longCode_stability_core q hρ0 hρ1 hcorr hρ'1 hε

/-! ## The two combined: `TR19-141` Theorem 2.6 with §5.2's choice of the alphabet size -/

/-- `√ρ < 1` for `0 ≤ ρ < 1`. -/
theorem sqrt_lt_one_of_lt_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) : Real.sqrt ρ < 1 := by
  have h : Real.sqrt ρ < Real.sqrt 1 := Real.sqrt_lt_sqrt hρ0 hρ1
  simpa using h

/-- **Theorem 2.6 of TR19-141 together with §5.2's choice of the alphabet size.**

For `ε > 0` and `0 ≤ ρ < 1` there are an alphabet size `q = k + 2` and a threshold `δ > 0` such
that: if `f, g : [q]^N → [0,1]` both have mean `1/q` and `⟨f, T_ρ g⟩ ≥ ε / (2q)`, then `f` or `g`
has a coordinate of influence at least `δ`.

This is the statement of `UniqueGames.RichGames.exists_alphabet_influence_bound`, proved here
from `mist_longCode_stability` (Theorem 2.6, at `ρ' = max(√ρ, 1/2)`) and
`exists_alphabet_gamma_le` (the choice of `m`). -/
theorem exists_alphabet_influence_bound_aux (ε ρ : ℝ) (hε : 0 < ε) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ k : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∀ f g : LongCodeRealFunc (k + 2) N,
        (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) → (∀ z, g z ∈ Set.Icc (0 : ℝ) 1) →
        Probability.avg f = 1 / ((k + 2 : ℕ) : ℝ) → Probability.avg g = 1 / ((k + 2 : ℕ) : ℝ) →
        ε / (2 * ((k + 2 : ℕ) : ℝ))
            ≤ longCodeInner (q := k + 2) f (longCodeNoise (q := k + 2) ρ g) →
        (∃ j : Fin N, δ ≤ longCodeInfluence (q := k + 2) f j) ∨
          (∃ j : Fin N, δ ≤ longCodeInfluence (q := k + 2) g j) := by
  classical
  -- the correlation at which the Gaussian benchmark is evaluated
  set ρ' : ℝ := max (Real.sqrt ρ) (1 / 2) with hρ'def
  have hρ'0 : 0 < ρ' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hρ'1 : ρ' < 1 := max_lt (sqrt_lt_one_of_lt_one hρ0 hρ1) (by norm_num)
  have hcorr : Real.sqrt ρ ≤ ρ' := le_max_left _ _
  -- §5.2's choice of the alphabet size
  obtain ⟨k, hΓ⟩ := exists_alphabet_gamma_le (ρ := ρ') (c := ε / 8) hρ'0 hρ'1 (by positivity)
  have hqpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by
    have : (0 : ℕ) < k + 2 := by omega
    exact_mod_cast this
  -- Theorem 2.6 at that alphabet size, with error `ε / (8 q)`
  obtain ⟨τ, hτ, hstab⟩ := mist_longCode_stability (k + 2) (ρ := ρ) (ρ' := ρ')
    (ε := ε / (8 * ((k + 2 : ℕ) : ℝ))) hρ0 hρ1 hcorr hρ'1 (by positivity)
  refine ⟨k, τ, hτ, ?_⟩
  intro N f g hf hg havgf havgg hinner
  by_contra hcon
  push Not at hcon
  obtain ⟨hcf, hcg⟩ := hcon
  have hb := hstab N f g hf hg (fun j => (hcf j).le) (fun j => (hcg j).le)
  rw [havgf, havgg] at hb
  -- `Γ_{ρ'}(1/q) ≤ ε / (8 q)`
  have hΓ' : Invariance.Mossel.stabThrMax₂ ρ' (1 / ((k + 2 : ℕ) : ℝ)) (1 / ((k + 2 : ℕ) : ℝ))
      ≤ ε / (8 * ((k + 2 : ℕ) : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hΓ]
  -- so the stability is below `ε / (2 q)`, contradicting the hypothesis
  have hlt : longCodeInner (q := k + 2) f (longCodeNoise (q := k + 2) ρ g)
      < ε / (2 * ((k + 2 : ℕ) : ℝ)) := by
    have h1 : longCodeInner (q := k + 2) f (longCodeNoise (q := k + 2) ρ g)
        ≤ ε / (8 * ((k + 2 : ℕ) : ℝ)) + ε / (8 * ((k + 2 : ℕ) : ℝ)) := by linarith
    have h2 : ε / (8 * ((k + 2 : ℕ) : ℝ)) + ε / (8 * ((k + 2 : ℕ) : ℝ))
        < ε / (2 * ((k + 2 : ℕ) : ℝ)) := by
      have hne : ((k + 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt hqpos
      have hpos : 0 < ε / (4 * ((k + 2 : ℕ) : ℝ)) := by positivity
      have key : ε / (2 * ((k + 2 : ℕ) : ℝ))
          - (ε / (8 * ((k + 2 : ℕ) : ℝ)) + ε / (8 * ((k + 2 : ℕ) : ℝ)))
          = ε / (4 * ((k + 2 : ℕ) : ℝ)) := by
        field_simp
        ring
      linarith
    linarith
  linarith

end

end UniqueGames.RichGames
