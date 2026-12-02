import PCP.DFKRS.Sumcheck
import PCP.DFKRS.CRConstructor
import Probability.Events.FiniteField
import PCP.LinearAlgebra.AffineFunctionalCounting
import PCP.HPS.BiasedSet
import PCP.DFKRS.SourcePackaging

/-!
# DFKRS Section 3: the main reduction steps

This file proves, at the level of `RestrictedEqSystem`, the steps of the Section 3 reduction of
Dinur–Fischer–Kindler–Raz–Safra that come after the sum-check and reader constructions:

* Lemma 3.1 (sum-check) is in `PCP.DFKRS.Sumcheck`: it transforms an `n`-variable quadratic
  system into a restricted equation system `Ψ_sc` with constant core dependency.
* Lemma 3.3 (the CR LDF-reader, from the composition-recursion construction of Section 4) is
  constructed in `PCP.DFKRS.CRConstructor`.
* Claim 3.4 (plugging in LDF-readers): replacing the domain variables of `Ψ_sc` with
  LDF-reader outputs yields `Ψ_sc'`, whose value is at most `|F|^{-α}` whenever the input `Ψ`
  is not `2/|F|`-satisfiable. This file gives the plugged systems, their completeness, and the
  finite averaging, union-bound and random-reassignment steps of the soundness proof, together
  with the product-check instance and its numerical thresholds.
* Claim 3.6 (gap amplification): taking ordered `N`-tuples of conjunctions of `Ψ_sc'` yields
  `Ψ_sc''` with soundness `1/|F|` (`ampSystem`).
* Proposition 3.7 (conjunction replacement): replacing conjunctions of equations by their
  linear combinations loses at most `1/|F|` (`fullCoeffVvSystem`), or `1/p + ε` with an
  `ε`-biased set of coefficients (`vvSystem`, `prop37System`).
* The finite averaging step of Proposition 5.4, which uses Proposition 3.7 in reverse.

The main theorem is assembled in `PCP.DFKRS.MainTheorem`.
-/

namespace PCP.DFKRS
section
open PCP.HPS

open scoped BigOperators

noncomputable section

/-! ### Reduction output bundles -/

/-- The output of a reduction: a restricted equation system `Sys₀` together with the `Fintype`
instance on its equation index needed to state its `satFrac`. Soundness and completeness are
separate theorems about the system `Sys₀`. -/
structure ConjOut (F : Type*) [Field F] [Fintype F] [DecidableEq F] where
  Sys₀ : RestrictedEqSystem F
  eqIdxFintype : Fintype Sys₀.EqIdx

/-! ### Proposition 3.7 (conjunction replacement via ε-biased linear combinations)

Built from `combinedSatFrac_le_of_not_fullySat` (the Håstad–Phillips–Safra
gap amplification in `PCP.HPS.GapAmplification`) at the `RestrictedEqSystem` level.
The output system is nonempty, and its soundness is derived from the input
conjunction gap. -/

section Prop37Genuine

variable {p n s : ℕ} [Fact p.Prime] {ε : ℝ}

/-- The output `RestrictedEqSystem (ZMod p)` of Prop 3.7: equations indexed by
`(conjunction χ) × (coefficient c ∈ B.A)`, read as the combined polynomial of
conjunction `χ` at coefficient `c`. No active LDFs are used (the `QS_p`
polynomials are in the core variables). -/
def prop37System (Φ : QSystem.ConjSystem p n s) (B : BiasedSet p s ε) :
    RestrictedEqSystem (ZMod p) where
  ActIdx := Empty
  activeDomain := fun e => Empty.elim e
  CoreIdx := Fin n
  EqIdx := Φ.ConjIdx × {c : Fin s → ZMod p // c ∈ B.A}
  evalEq := fun e _active core =>
    MvPolynomial.eval core ((Φ.conj e.1).combinedPoly e.2.val)
  activeDep := fun _ => 0
  coreDep := fun _ => n

instance prop37System_eqIdxFintype (Φ : QSystem.ConjSystem p n s)
    (B : BiasedSet p s ε) : Fintype (prop37System Φ B).EqIdx :=
  inferInstanceAs (Fintype (Φ.ConjIdx × {c : Fin s → ZMod p // c ∈ B.A}))

/-- The `satFrac` of the output system equals the conjunction-averaged
`combinedSatFrac`. -/
theorem prop37System_satFrac_eq (Φ : QSystem.ConjSystem p n s)
    (B : BiasedSet p s ε) (a : (prop37System Φ B).Assignment) :
    a.satFrac = Φ.combinedSatFrac B a.core := by
  classical
  unfold RestrictedEqSystem.Assignment.satFrac QSystem.ConjSystem.combinedSatFrac
  have hBpos : 0 < B.A.card := Finset.card_pos.mpr B.Anonempty
  have hNpos : 0 < Fintype.card Φ.ConjIdx := Fintype.card_pos
  -- card of EqIdx
  have hcardEq : Fintype.card (prop37System Φ B).EqIdx
      = Fintype.card Φ.ConjIdx * B.A.card := by
    show Fintype.card (Φ.ConjIdx × {c : Fin s → ZMod p // c ∈ B.A})
      = Fintype.card Φ.ConjIdx * B.A.card
    rw [Fintype.card_prod, Fintype.card_coe]
  have hne : Fintype.card (prop37System Φ B).EqIdx ≠ 0 := by
    rw [hcardEq]; positivity
  rw [dite_eq_right hne, hcardEq]
  -- numerator: count over the product equals sum over χ of per-conjunction count
  have hnum : (((Finset.univ : Finset (prop37System Φ B).EqIdx).filter
        (fun e => (prop37System Φ B).evalEq e a.active a.core = 0)).card : ℝ)
      = ∑ χ : Φ.ConjIdx,
          ((B.A.filter (fun c => (Φ.conj χ).combinedSat c a.core)).card : ℝ) := by
    classical
    rw [Finset.card_filter]
    push_cast
    rw [show (∑ x : (prop37System Φ B).EqIdx,
        (if (prop37System Φ B).evalEq x a.active a.core = 0 then (1:ℝ) else 0))
      = ∑ x : Φ.ConjIdx × {c : Fin s → ZMod p // c ∈ B.A},
        (if (prop37System Φ B).evalEq x a.active a.core = 0 then (1:ℝ) else 0) from rfl]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    rw [Finset.card_filter]
    push_cast
    rw [← Finset.sum_coe_sort B.A
      (fun c => if (Φ.conj χ).combinedSat c a.core then (1:ℝ) else 0)]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    split <;> simp_all [prop37System, QSystem.combinedSat]
  rw [hnum]
  -- RHS: rewrite each combinedSatFrac
  have hcsf : ∀ χ : Φ.ConjIdx, (Φ.conj χ).combinedSatFrac B a.core
      = ((B.A.filter (fun c => (Φ.conj χ).combinedSat c a.core)).card : ℝ) / (B.A.card : ℝ) := by
    intro χ
    unfold QSystem.combinedSatFrac
    congr
  rw [Finset.sum_congr rfl (fun χ _ => hcsf χ)]
  rw [← Finset.sum_div]
  push_cast
  rw [div_div]
  congr 1
  ring

/-- **Prop 3.7 soundness (RestrictedEqSystem level).** If every
assignment satisfies at most a `γ` fraction of conjunctions (the input gap of
`Sys''`), then every assignment of the output `prop37System` satisfies at most a
`γ + (1/p + ε)` fraction of equations. This is the conjunction-to-linear-
combination soundness loss of DFKRS Proposition 3.7, derived from the input
gap. -/
theorem prop37System_soundness (Φ : QSystem.ConjSystem p n s) (B : BiasedSet p s ε)
    (γ : ℝ) (hb : 0 ≤ 1 / (p : ℝ) + ε)
    (hγ : ∀ a : (prop37System Φ B).Assignment, Φ.satFrac a.core ≤ γ)
    (a : (prop37System Φ B).Assignment) :
    a.satFrac ≤ γ + (1 / p + ε) := by
  rw [prop37System_satFrac_eq Φ B a]
  calc Φ.combinedSatFrac B a.core
      ≤ Φ.satFrac a.core + (1 / p + ε) := Φ.combinedSatFrac_le B a.core hb
    _ ≤ γ + (1 / p + ε) := by linarith [hγ a]

/-- **Prop 3.7 completeness (RestrictedEqSystem level).** If `a.core`
fully satisfies every conjunction, then every equation of `prop37System` is
satisfied (`satFrac = 1`). -/
theorem prop37System_complete (Φ : QSystem.ConjSystem p n s) (B : BiasedSet p s ε)
    (a : (prop37System Φ B).Assignment) (ha : Φ.fullySat a.core) :
    a.satFrac = 1 := by
  rw [prop37System_satFrac_eq Φ B a]
  exact Φ.combinedSatFrac_eq_one_of_fullySat B a.core ha

end Prop37Genuine

/-! ### Claim 3.6 (gap amplification by ordered `N`-tuples)

DFKRS §3.3. From a system `Sys` of conjunctions with input gap
`satFrac ≤ |F|^{-α}`, the amplified system takes the conjunction of every
*ordered `N`-tuple* of conjunctions from `Sys`:

  `Ψ'' = { ⋀_{i=1}^N χ_i : ∀ i, χ_i ∈ Ψ' }`,  `N = ⌈1/α⌉`.

An ordered `N`-tuple is *satisfied* iff all `N` of its components are. The main
identity is multiplicative: `satFrac(Ψ'') = (satFrac(Ψ'))^N` exactly, because
the satisfied-set of the `N`-tuple system is the `N`-fold pi-product of the
satisfied-set of `Ψ'`. Then `(|F|^{-α})^N = |F|^{-Nα} ≤ |F|^{-1} = 1/|F|` since
`N·α ≥ 1`. The output is nonempty when the input is, and its soundness is derived
from the input gap. -/

section Claim36Genuine

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The amplified system (`N`-tuple conjunction).** Shares the active domains
and core variables with the input `Sys`; one equation per ordered `N`-tuple of
input equations. The equation value is the `0/1` indicator of "all `N`
components satisfied" (satisfied iff every component is). -/
def ampSystem (Sys : RestrictedEqSystem F) (N : ℕ) : RestrictedEqSystem F where
  ActIdx := Sys.ActIdx
  activeDomain := Sys.activeDomain
  CoreIdx := Sys.CoreIdx
  EqIdx := Fin N → Sys.EqIdx
  evalEq := fun e active core =>
    if (∀ i : Fin N, Sys.evalEq (e i) active core = 0) then 0 else 1
  activeDep := fun e => ∑ i : Fin N, Sys.activeDep (e i)
  coreDep := fun e => ∑ i : Fin N, Sys.coreDep (e i)

instance ampSystem_eqIdxFintype (Sys : RestrictedEqSystem F) [Fintype Sys.EqIdx]
    (N : ℕ) : Fintype (ampSystem Sys N).EqIdx :=
  inferInstanceAs (Fintype (Fin N → Sys.EqIdx))

omit [Fintype F] in
/-- Amplification multiplies a uniform active-dependency bound by the tuple
length. This is the dependency-accounting part of Claim 3.6. -/
theorem ampSystem_activeDep_le (Sys : RestrictedEqSystem F) (N : ℕ)
    {B : ℕ} (hB : ∀ e : Sys.EqIdx, Sys.activeDep e ≤ B)
    (e : (ampSystem Sys N).EqIdx) :
    (ampSystem Sys N).activeDep e ≤ N * B := by
  calc
    ∑ i : Fin N, Sys.activeDep (e i) ≤ ∑ _i : Fin N, B := by
      exact Finset.sum_le_sum (fun i _hi => hB (e i))
    _ = N * B := by
      simp

omit [Fintype F] in
/-- Amplification multiplies a uniform core-dependency bound by the tuple
length. This is the dependency-accounting part of Claim 3.6. -/
theorem ampSystem_coreDep_le (Sys : RestrictedEqSystem F) (N : ℕ)
    {B : ℕ} (hB : ∀ e : Sys.EqIdx, Sys.coreDep e ≤ B)
    (e : (ampSystem Sys N).EqIdx) :
    (ampSystem Sys N).coreDep e ≤ N * B := by
  calc
    ∑ i : Fin N, Sys.coreDep (e i) ≤ ∑ _i : Fin N, B := by
      exact Finset.sum_le_sum (fun i _hi => hB (e i))
    _ = N * B := by
      simp

/-- The active domains of `ampSystem` agree with those of the input, so an
assignment of `ampSystem` is the same data as an assignment of `Sys`; this is that
(definitional) transport. -/
def ampSystem.toInputAssignment {Sys : RestrictedEqSystem F} {N : ℕ}
    (a : (ampSystem Sys N).Assignment) : Sys.Assignment where
  active := a.active
  core := a.core

omit [Fintype F] in
@[simp] theorem ampSystem.toInputAssignment_active {Sys : RestrictedEqSystem F}
    {N : ℕ} (a : (ampSystem Sys N).Assignment) :
    (ampSystem.toInputAssignment a).active = a.active := rfl

omit [Fintype F] in
@[simp] theorem ampSystem.toInputAssignment_core {Sys : RestrictedEqSystem F}
    {N : ℕ} (a : (ampSystem Sys N).Assignment) :
    (ampSystem.toInputAssignment a).core = a.core := rfl

omit [Fintype F] in
/-- The number of satisfied `N`-tuples equals the `N`-th power of the number of
satisfied single equations. The satisfied-set of the `N`-tuple system is the
`N`-fold pi-product of the input satisfied-set. -/
theorem ampSystem_filter_card (Sys : RestrictedEqSystem F) [Fintype Sys.EqIdx]
    (N : ℕ) (a : (ampSystem Sys N).Assignment) :
    ((Finset.univ : Finset (ampSystem Sys N).EqIdx).filter
        (fun e => (ampSystem Sys N).evalEq e a.active a.core = 0)).card
      = (((Finset.univ : Finset Sys.EqIdx).filter
          (fun d => Sys.evalEq d a.active a.core = 0)).card) ^ N := by
  classical
  have hset :
      ((Finset.univ : Finset (ampSystem Sys N).EqIdx).filter
        (fun e => (ampSystem Sys N).evalEq e a.active a.core = 0))
      = Fintype.piFinset (fun _ : Fin N =>
          (Finset.univ : Finset Sys.EqIdx).filter
            (fun d => Sys.evalEq d a.active a.core = 0)) := by
    ext e
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro he
      refine Fintype.mem_piFinset.mpr (fun i => ?_)
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hcontra
      -- if some component is unsatisfied then the indicator is `1 ≠ 0`
      have hone : (ampSystem Sys N).evalEq e a.active a.core = 1 := by
        show (if (∀ j : Fin N, Sys.evalEq (e j) a.active a.core = 0) then (0:F) else 1) = 1
        rw [ite_eq_right]
        intro hall
        exact hcontra (hall i)
      rw [hone] at he
      exact one_ne_zero he
    · intro he
      show (if (∀ j : Fin N, Sys.evalEq (e j) a.active a.core = 0) then (0:F) else 1) = 0
      rw [ite_eq_left]
      intro j
      exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp he j)).2
  rw [hset]
  have h2 := Fintype.card_piFinset (fun _ : Fin N =>
    (Finset.univ : Finset Sys.EqIdx).filter (fun d => Sys.evalEq d a.active a.core = 0))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
  exact h2

omit [Fintype F] in
/-- `card (ampSystem Sys N).EqIdx = (card Sys.EqIdx)^N`. -/
theorem ampSystem_card_eqIdx (Sys : RestrictedEqSystem F) [Fintype Sys.EqIdx]
    (N : ℕ) :
    Fintype.card (ampSystem Sys N).EqIdx = (Fintype.card Sys.EqIdx) ^ N := by
  show Fintype.card (Fin N → Sys.EqIdx) = (Fintype.card Sys.EqIdx) ^ N
  rw [Fintype.card_fun, Fintype.card_fin]

omit [Fintype F] in
/-- **The multiplicative identity (DFKRS §3.3).** The satisfiable fraction
of the `N`-tuple amplified system equals the `N`-th power of the input system's
satisfiable fraction. -/
theorem ampSystem_satFrac_eq (Sys : RestrictedEqSystem F) [Fintype Sys.EqIdx]
    (N : ℕ) (a : (ampSystem Sys N).Assignment) :
    a.satFrac = (ampSystem.toInputAssignment a).satFrac ^ N := by
  classical
  by_cases hN : N = 0
  · -- `N = 0`: the only `0`-tuple is the empty function, trivially satisfied,
    -- so `satFrac = 1 = x^0`.
    subst hN
    rw [pow_zero]
    unfold RestrictedEqSystem.Assignment.satFrac
    have hcard : Fintype.card (ampSystem Sys 0).EqIdx = 1 := by
      rw [ampSystem_card_eqIdx, pow_zero]
    rw [dite_eq_right (by rw [hcard]; norm_num)]
    rw [hcard]
    have hfilter : ((Finset.univ : Finset (ampSystem Sys 0).EqIdx).filter
        (fun e => (ampSystem Sys 0).evalEq e a.active a.core = 0)).card = 1 := by
      rw [ampSystem_filter_card, pow_zero]
    rw [hfilter]
    norm_num
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    by_cases he : Fintype.card Sys.EqIdx = 0
    · -- input system empty: both sides `0`.
      have hampe : Fintype.card (ampSystem Sys N).EqIdx = 0 := by
        rw [ampSystem_card_eqIdx, he, zero_pow hN]
      unfold RestrictedEqSystem.Assignment.satFrac
      rw [dite_eq_left hampe, dite_eq_left he, zero_pow hN]
    · -- general case: ratio of `N`-th powers.
      unfold RestrictedEqSystem.Assignment.satFrac
      have hampe : Fintype.card (ampSystem Sys N).EqIdx ≠ 0 := by
        rw [ampSystem_card_eqIdx]; exact pow_ne_zero _ he
      rw [dite_eq_right hampe, dite_eq_right he]
      rw [ampSystem_filter_card, ampSystem_card_eqIdx]
      rw [show ((ampSystem.toInputAssignment a).active) = a.active from rfl,
          show ((ampSystem.toInputAssignment a).core) = a.core from rfl]
      push_cast
      rw [div_pow]

/-! ### The amplification exponent `N = ⌈1/α⌉` and the rpow bound -/

/-- `(c^{-α})^N ≤ c^{-1} = 1/c` when `c ≥ 1`, `α > 0`, and `N·α ≥ 1`. The chain
`(c^{-α})^N = c^{-αN} ≤ c^{-1}` uses `rpow` antitonicity in the exponent. -/
theorem rpow_neg_pow_le_inv (c : ℝ) (hc : 1 ≤ c) (α : ℝ) (N : ℕ)
    (hNα : 1 ≤ (N : ℝ) * α) :
    (c ^ (-α)) ^ N ≤ 1 / c := by
  have hcpos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  -- `(c^{-α})^N = c^{-α·N}`
  have hpow : (c ^ (-α)) ^ N = c ^ (-(α * N)) := by
    rw [← Real.rpow_natCast (c ^ (-α)) N, ← Real.rpow_mul (le_of_lt hcpos)]
    rw [neg_mul, mul_comm]
  rw [hpow]
  -- `c^{-α·N} ≤ c^{-1}` since `-α·N ≤ -1` and `c ≥ 1`
  have hexp : -(α * (N : ℝ)) ≤ -1 := by
    rw [neg_le_neg_iff]
    rw [mul_comm]; exact hNα
  calc c ^ (-(α * (N : ℝ))) ≤ c ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hc hexp
    _ = 1 / c := by rw [Real.rpow_neg_one, one_div]

/-- The amplification exponent `N = ⌈1/α⌉` satisfies `N·α ≥ 1` when `α > 0`. -/
theorem ampExponent_spec (α : ℝ) (hα : 0 < α) :
    (1 : ℝ) ≤ (⌈1 / α⌉₊ : ℝ) * α := by
  have h1 : 1 / α ≤ (⌈1 / α⌉₊ : ℝ) := Nat.le_ceil _
  -- multiply both sides of `1/α ≤ ⌈1/α⌉` by `α > 0`
  have := mul_le_mul_of_nonneg_right h1 (le_of_lt hα)
  rwa [div_mul_cancel₀ 1 (ne_of_gt hα)] at this

/-! ### Claim 3.6 soundness -/

/-- **Claim 3.6 soundness (RestrictedEqSystem level).** If the input
system `Sys` has gap `satFrac ≤ |F|^{-α}` (the Claim 3.4 output gap), then the
`N`-tuple amplified system with `N = ⌈1/α⌉` has gap `satFrac ≤ 1/|F|`. The bound
is derived from the input gap via the multiplicative identity
`satFrac(amp) = (satFrac input)^N` and `(|F|^{-α})^N ≤ 1/|F|`. -/
theorem ampSystem_soundness (Sys : RestrictedEqSystem F) [Fintype Sys.EqIdx]
    (α : ℝ) (hα : 0 < α)
    (hgap : ∀ a : Sys.Assignment, a.satFrac ≤ (Fintype.card F : ℝ) ^ (-α))
    (a : (ampSystem Sys ⌈1 / α⌉₊).Assignment) :
    a.satFrac ≤ 1 / (Fintype.card F : ℝ) := by
  rw [ampSystem_satFrac_eq Sys ⌈1 / α⌉₊ a]
  have hs_nonneg : 0 ≤ (ampSystem.toInputAssignment a).satFrac :=
    (ampSystem.toInputAssignment a).satFrac_nonneg
  have hs_le : (ampSystem.toInputAssignment a).satFrac ≤ (Fintype.card F : ℝ) ^ (-α) :=
    hgap _
  have hcard1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
    have : 1 ≤ Fintype.card F := Fintype.card_pos
    exact_mod_cast this
  -- `s^N ≤ (|F|^{-α})^N`
  have hmono : (ampSystem.toInputAssignment a).satFrac ^ ⌈1 / α⌉₊
      ≤ ((Fintype.card F : ℝ) ^ (-α)) ^ ⌈1 / α⌉₊ :=
    pow_le_pow_left₀ hs_nonneg hs_le _
  -- `(|F|^{-α})^N ≤ 1/|F|`
  have hbound : ((Fintype.card F : ℝ) ^ (-α)) ^ ⌈1 / α⌉₊ ≤ 1 / (Fintype.card F : ℝ) :=
    rpow_neg_pow_le_inv _ hcard1 α ⌈1 / α⌉₊ (ampExponent_spec α hα)
  exact le_trans hmono hbound

/-! ### Claim 3.6 completeness -/

omit [Fintype F] in
/-- **Claim 3.6 completeness.** If the underlying assignment satisfies every
equation of the (non-empty) input `Sys`, then `ampSystem`'s assignment has
`satFrac = 1`: every `N`-tuple is fully satisfied. -/
theorem ampSystem_complete (Sys : RestrictedEqSystem F) [Fintype Sys.EqIdx]
    (N : ℕ) (hne : Fintype.card Sys.EqIdx ≠ 0) (a : (ampSystem Sys N).Assignment)
    (hfull : ∀ e : Sys.EqIdx, Sys.evalEq e a.active a.core = 0) :
    a.satFrac = 1 := by
  classical
  rw [ampSystem_satFrac_eq Sys N a]
  have hinner : (ampSystem.toInputAssignment a).satFrac = 1 := by
    unfold RestrictedEqSystem.Assignment.satFrac
    rw [dite_eq_right hne]
    have hall : ((Finset.univ : Finset Sys.EqIdx).filter
        (fun e => Sys.evalEq e (ampSystem.toInputAssignment a).active
          (ampSystem.toInputAssignment a).core = 0))
        = Finset.univ := by
      apply Finset.filter_true_of_mem
      intro e _
      exact hfull e
    rw [hall, Finset.card_univ, div_self (by exact_mod_cast hne)]
  rw [hinner, one_pow]

omit [Fintype F] in
/-- From `satFrac = 1` we recover that the equation set is non-empty and every
equation is satisfied (the converse of `ampSystem_complete`'s hypotheses). -/
theorem satFrac_eq_one_elim {Sys : RestrictedEqSystem F} [Fintype Sys.EqIdx]
    (a : Sys.Assignment) (h : a.satFrac = 1) :
    Fintype.card Sys.EqIdx ≠ 0 ∧
      (∀ e : Sys.EqIdx, Sys.evalEq e a.active a.core = 0) := by
  classical
  unfold RestrictedEqSystem.Assignment.satFrac at h
  split_ifs at h with hc
  · exact absurd h (by norm_num)
  · refine ⟨hc, ?_⟩
    have hcardℝ : (0 : ℝ) < (Fintype.card Sys.EqIdx : ℝ) := by
      have : 0 < Fintype.card Sys.EqIdx := Nat.pos_of_ne_zero hc
      exact_mod_cast this
    rw [div_eq_one_iff_eq (ne_of_gt hcardℝ)] at h
    have hcardeq : ((Finset.univ : Finset Sys.EqIdx).filter
        (fun e => Sys.evalEq e a.active a.core = 0)).card = Fintype.card Sys.EqIdx := by
      exact_mod_cast h
    rw [Finset.card_univ.symm] at hcardeq
    have hfilter : (Finset.univ : Finset Sys.EqIdx).filter
        (fun e => Sys.evalEq e a.active a.core = 0) = Finset.univ :=
      Finset.eq_univ_of_card _ hcardeq
    intro e
    have he : e ∈ (Finset.univ : Finset Sys.EqIdx).filter
        (fun e => Sys.evalEq e a.active a.core = 0) := by
      rw [hfilter]; exact Finset.mem_univ e
    exact (Finset.mem_filter.mp he).2

end Claim36Genuine

/-! ### Value-vector Proposition 3.7

The DFKRS Proposition 3.7 soundness is about the *value vector* of a
conjunction, not about polynomial structure. For an `N`-tuple conjunction
`e : Fin N → Sys.EqIdx` of `ampSystem Sys N`, the value vector at `(active, core)` is
`t(e) := fun i => Sys.evalEq (e i) active core : Fin N → ZMod p`; the tuple is
satisfied (`ampSystem.evalEq e = 0`) iff `t(e) = 0`. The conjunction-replacement
output `vvSystem` combines the equation values *linearly* over `ZMod p`: its equations
are indexed by `(tuple e) × (coeff vector c ∈ B.A)` and `evalEq (e,c) = ∑ᵢ cᵢ · t(e)ᵢ
= c · t(e)`. Soundness is one step from `B.bias` applied to `t(e)` (no QuadEq /
MvPolynomial machinery): if `t(e) ≠ 0`, at most `(1/p+ε)·|A|` of `c` give `c·t(e)=0`.

Unlike `prop37System`, this does not require a QuadEq/ConjSystem polynomial input: it
applies to any `RestrictedEqSystem (ZMod p)`. -/

section ValueVecProp37

variable {p N : ℕ} [Fact p.Prime] {ε : ℝ}

/-- **The generic value-vector conjunction-replacement system.** Built on any
`RestrictedEqSystem (ZMod p)` `Sys`, the tuple count `N`, and an `ε`-biased set
`B : BiasedSet p N ε`. One equation per `(N-tuple e) × (coeff c ∈ B.A)`; its value is
the linear combination `∑ᵢ cᵢ · Sys.evalEq (e i) active core = c · t(e)` over `ZMod p`.
Shares active/core domains with `Sys`. -/
def vvSystem (Sys : RestrictedEqSystem (ZMod p)) (N : ℕ) (B : BiasedSet p N ε) :
    RestrictedEqSystem (ZMod p) where
  ActIdx := Sys.ActIdx
  activeDomain := Sys.activeDomain
  CoreIdx := Sys.CoreIdx
  EqIdx := (Fin N → Sys.EqIdx) × {c : Fin N → ZMod p // c ∈ B.A}
  evalEq := fun ec active core =>
    ∑ i : Fin N, ec.2.val i * Sys.evalEq (ec.1 i) active core
  activeDep := fun ec => ∑ i : Fin N, Sys.activeDep (ec.1 i)
  coreDep := fun ec => ∑ i : Fin N, Sys.coreDep (ec.1 i)

instance vvSystem_eqIdxFintype (Sys : RestrictedEqSystem (ZMod p)) [Fintype Sys.EqIdx]
    (N : ℕ) (B : BiasedSet p N ε) : Fintype (vvSystem Sys N B).EqIdx :=
  inferInstanceAs (Fintype ((Fin N → Sys.EqIdx) × {c : Fin N → ZMod p // c ∈ B.A}))

/-- The value vector `t(e)` of a tuple `e` at an assignment: its `i`-th entry is
`Sys.evalEq (e i) active core`. The conjunction (`ampSystem` tuple) is satisfied iff
this vector is zero. -/
def tupleValueVec (Sys : RestrictedEqSystem (ZMod p)) (N : ℕ)
    (active : ∀ i : Sys.ActIdx, LDF (ZMod p) (Sys.activeDomain i).dim (Sys.activeDomain i).upperDeg)
    (core : Sys.CoreIdx → ZMod p) (e : Fin N → Sys.EqIdx) : Fin N → ZMod p :=
  fun i => Sys.evalEq (e i) active core

/-- `ampSystem`'s tuple `e` is satisfied (`evalEq e = 0`) iff its value vector is `0`. -/
theorem ampSystem_evalEq_eq_zero_iff (Sys : RestrictedEqSystem (ZMod p)) (N : ℕ)
    (active : ∀ i : Sys.ActIdx, LDF (ZMod p) (Sys.activeDomain i).dim (Sys.activeDomain i).upperDeg)
    (core : Sys.CoreIdx → ZMod p) (e : Fin N → Sys.EqIdx) :
    (ampSystem Sys N).evalEq e active core = 0 ↔ tupleValueVec Sys N active core e = 0 := by
  classical
  show (if (∀ i : Fin N, Sys.evalEq (e i) active core = 0) then (0:ZMod p) else 1) = 0 ↔ _
  unfold tupleValueVec
  constructor
  · intro h
    by_cases hall : ∀ i : Fin N, Sys.evalEq (e i) active core = 0
    · funext i; exact hall i
    · rw [ite_eq_right hall] at h; exact absurd h one_ne_zero
  · intro h
    have hall : ∀ i : Fin N, Sys.evalEq (e i) active core = 0 := fun i => congrFun h i
    rw [ite_eq_left hall]

/-- `vvSystem`'s equation `(e,c)` is satisfied iff `∑ᵢ cᵢ · t(e)ᵢ = 0` — exactly the
hyperplane condition of `B.bias` on the value vector `t(e)`. -/
theorem vvSystem_evalEq_eq_zero_iff (Sys : RestrictedEqSystem (ZMod p)) (N : ℕ)
    (B : BiasedSet p N ε)
    (active : ∀ i : Sys.ActIdx, LDF (ZMod p) (Sys.activeDomain i).dim (Sys.activeDomain i).upperDeg)
    (core : Sys.CoreIdx → ZMod p) (e : Fin N → Sys.EqIdx)
    (c : {c : Fin N → ZMod p // c ∈ B.A}) :
    (vvSystem Sys N B).evalEq (e, c) active core = 0 ↔
      ∑ i, c.val i * tupleValueVec Sys N active core e i = 0 := by
  rfl

/-- **Per-tuple count bound (the `B.bias` step).** For a fixed tuple `e`, the number of
coefficient vectors `c ∈ B.A` with `c · t(e) = 0` is at most `B.A.card` if the
conjunction is satisfied (`t(e) = 0`), and at most `(1/p+ε)·B.A.card` otherwise,
directly from `B.bias` applied to the value vector `t(e)`. -/
theorem vvSystem_per_tuple_count_le (Sys : RestrictedEqSystem (ZMod p)) (N : ℕ)
    (B : BiasedSet p N ε)
    (active : ∀ i : Sys.ActIdx, LDF (ZMod p) (Sys.activeDomain i).dim (Sys.activeDomain i).upperDeg)
    (core : Sys.CoreIdx → ZMod p) (e : Fin N → Sys.EqIdx) :
    ((B.A.filter (fun c => ∑ i, c i * tupleValueVec Sys N active core e i = 0)).card : ℝ)
      ≤ (if tupleValueVec Sys N active core e = 0 then (1 : ℝ) else 0) * B.A.card
        + (if tupleValueVec Sys N active core e = 0 then (0 : ℝ) else 1 / p + ε) * B.A.card := by
  by_cases h : tupleValueVec Sys N active core e = 0
  · simp only [h, ite_true]
    rw [one_mul, zero_mul, add_zero]
    exact_mod_cast Finset.card_filter_le _ _
  · simp only [h, ite_false]
    rw [zero_mul, zero_add]
    exact B.bias (tupleValueVec Sys N active core e) h

/-- **Numerator decomposition.** The number of satisfied equations of `vvSystem`
(pairs `(e,c)` with `c · t(e) = 0`) is the sum over tuples `e` of the per-tuple
coefficient counts. -/
theorem vvSystem_numerator_eq (Sys : RestrictedEqSystem (ZMod p)) [Fintype Sys.EqIdx]
    (N : ℕ) (B : BiasedSet p N ε) (a : (vvSystem Sys N B).Assignment) :
    (((Finset.univ : Finset (vvSystem Sys N B).EqIdx).filter
        (fun ec => (vvSystem Sys N B).evalEq ec a.active a.core = 0)).card : ℝ)
      = ∑ e : Fin N → Sys.EqIdx,
          ((B.A.filter (fun c => ∑ i, c i * tupleValueVec Sys N a.active a.core e i = 0)).card : ℝ) := by
  classical
  rw [Finset.card_filter]
  push_cast
  rw [show (∑ x : (vvSystem Sys N B).EqIdx,
      (if (vvSystem Sys N B).evalEq x a.active a.core = 0 then (1:ℝ) else 0))
    = ∑ x : (Fin N → Sys.EqIdx) × {c : Fin N → ZMod p // c ∈ B.A},
      (if (vvSystem Sys N B).evalEq x a.active a.core = 0 then (1:ℝ) else 0) from rfl]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.card_filter]
  push_cast
  rw [← Finset.sum_coe_sort B.A
    (fun c => if ∑ i, c i * tupleValueVec Sys N a.active a.core e i = 0 then (1:ℝ) else 0)]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rfl

/-- The denominator card of `vvSystem` factors as `(#tuples) · |A|`. -/
theorem vvSystem_card_eqIdx (Sys : RestrictedEqSystem (ZMod p)) [Fintype Sys.EqIdx]
    (N : ℕ) (B : BiasedSet p N ε) :
    Fintype.card (vvSystem Sys N B).EqIdx
      = Fintype.card (Fin N → Sys.EqIdx) * B.A.card := by
  show Fintype.card ((Fin N → Sys.EqIdx) × {c : Fin N → ZMod p // c ∈ B.A})
    = Fintype.card (Fin N → Sys.EqIdx) * B.A.card
  rw [Fintype.card_prod, Fintype.card_coe]

/-- The `ampSystem`-assignment underlying a `vvSystem`-assignment (same active/core). -/
def vvSystem.toAmpAssignment {Sys : RestrictedEqSystem (ZMod p)} {N : ℕ}
    {B : BiasedSet p N ε} (a : (vvSystem Sys N B).Assignment) :
    (ampSystem Sys N).Assignment where
  active := a.active
  core := a.core

/-- **Value-vector Prop 3.7 soundness (RestrictedEqSystem level).** For any
assignment `a`, the satisfied fraction of `vvSystem Sys N B` is at most the satisfied
fraction of the `N`-tuple conjunction system `ampSystem Sys N` (at the same
active/core) plus `(1/p + ε)`. Soundness is derived from `B.bias` applied to each
tuple's value vector, not from polynomial structure. -/
theorem vvSystem_soundness (Sys : RestrictedEqSystem (ZMod p)) [Fintype Sys.EqIdx]
    [Nonempty Sys.EqIdx] (N : ℕ) (B : BiasedSet p N ε)
    (hb : 0 ≤ 1 / (p : ℝ) + ε) (a : (vvSystem Sys N B).Assignment) :
    a.satFrac ≤ (vvSystem.toAmpAssignment a).satFrac + (1 / p + ε) := by
  classical
  have hBpos : 0 < B.A.card := Finset.card_pos.mpr B.Anonempty
  have hTpos : 0 < Fintype.card (Fin N → Sys.EqIdx) := Fintype.card_pos
  set T := Fintype.card (Fin N → Sys.EqIdx) with hT
  -- denominator nonzero
  have hcardEq : Fintype.card (vvSystem Sys N B).EqIdx = T * B.A.card :=
    vvSystem_card_eqIdx Sys N B
  have hne : Fintype.card (vvSystem Sys N B).EqIdx ≠ 0 := by
    rw [hcardEq]; positivity
  -- the satisfied fraction of `vvSystem`, rewritten as a sum over tuples
  have hlhs : a.satFrac
      = (∑ e : Fin N → Sys.EqIdx,
          ((B.A.filter (fun c => ∑ i, c i * tupleValueVec Sys N a.active a.core e i = 0)).card : ℝ))
        / ((T : ℝ) * B.A.card) := by
    unfold RestrictedEqSystem.Assignment.satFrac
    rw [dite_eq_right hne, hcardEq, vvSystem_numerator_eq Sys N B a]
    push_cast
    ring_nf
  rw [hlhs]
  -- per-tuple bound
  have hbound : ∀ e : Fin N → Sys.EqIdx,
      ((B.A.filter (fun c => ∑ i, c i * tupleValueVec Sys N a.active a.core e i = 0)).card : ℝ)
        ≤ (if tupleValueVec Sys N a.active a.core e = 0 then (1 : ℝ) else 0) * B.A.card
          + (if tupleValueVec Sys N a.active a.core e = 0 then (0 : ℝ) else 1 / p + ε) * B.A.card :=
    fun e => vvSystem_per_tuple_count_le Sys N B a.active a.core e
  have hsum_le :
      (∑ e : Fin N → Sys.EqIdx,
        ((B.A.filter (fun c => ∑ i, c i * tupleValueVec Sys N a.active a.core e i = 0)).card : ℝ))
      ≤ ∑ e : Fin N → Sys.EqIdx,
        ((if tupleValueVec Sys N a.active a.core e = 0 then (1 : ℝ) else 0) * B.A.card
          + (if tupleValueVec Sys N a.active a.core e = 0 then (0 : ℝ) else 1 / p + ε) * B.A.card) :=
    Finset.sum_le_sum (fun e _ => hbound e)
  rw [Finset.sum_add_distrib] at hsum_le
  -- the satisfied-tuple count (= ampSystem numerator)
  set S := ((Finset.univ : Finset (Fin N → Sys.EqIdx)).filter
      (fun e => tupleValueVec Sys N a.active a.core e = 0)).card with hS
  have hsat_sum : (∑ e : Fin N → Sys.EqIdx,
        (if tupleValueVec Sys N a.active a.core e = 0 then (1 : ℝ) else 0) * B.A.card)
      = (S : ℝ) * B.A.card := by
    rw [← Finset.sum_mul]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
  have hunsat_sum_le : (∑ e : Fin N → Sys.EqIdx,
        (if tupleValueVec Sys N a.active a.core e = 0 then (0 : ℝ) else 1 / p + ε) * B.A.card)
      ≤ (T : ℝ) * ((1 / p + ε) * B.A.card) := by
    rw [← Finset.sum_mul, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
      nsmul_eq_mul]
    have hcard_le : ((Finset.univ.filter
        (fun e => ¬ tupleValueVec Sys N a.active a.core e = 0)).card : ℝ) ≤ (T : ℝ) := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin N → Sys.EqIdx))
        (fun e => ¬ tupleValueVec Sys N a.active a.core e = 0)
      rw [Finset.card_univ] at this
      exact_mod_cast this
    have hBr1 : (1 : ℝ) ≤ (B.A.card : ℝ) := by exact_mod_cast hBpos
    have hX : (0 : ℝ) ≤ (1 / p + ε) * B.A.card := by positivity
    have := mul_le_mul_of_nonneg_right hcard_le hX
    nlinarith [this]
  rw [hsat_sum] at hsum_le
  have hTr : (0 : ℝ) < T := by exact_mod_cast hTpos
  have hBr : (0 : ℝ) < (B.A.card : ℝ) := by exact_mod_cast hBpos
  -- ampSystem satFrac = S / T
  have hamp : (vvSystem.toAmpAssignment a).satFrac = (S : ℝ) / (T : ℝ) := by
    unfold RestrictedEqSystem.Assignment.satFrac
    have hampcard : Fintype.card (ampSystem Sys N).EqIdx = T := by
      rw [ampSystem_card_eqIdx]
      show (Fintype.card Sys.EqIdx) ^ N = T
      rw [hT, Fintype.card_fun, Fintype.card_fin]
    rw [dite_eq_right (by rw [hampcard]; exact ne_of_gt hTpos)]
    rw [hampcard]
    congr 1
    rw [hS]
    have hfilter :
        (Finset.univ.filter (fun e : Fin N → Sys.EqIdx =>
          (ampSystem Sys N).evalEq e a.active a.core = 0)) =
        (Finset.univ.filter (fun e =>
          tupleValueVec Sys N a.active a.core e = 0)) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ampSystem_evalEq_eq_zero_iff Sys N a.active a.core e
    rw [show (vvSystem.toAmpAssignment a).active = a.active from rfl,
      show (vvSystem.toAmpAssignment a).core = a.core from rfl]
    congr 1
    exact congrArg Finset.card hfilter
  rw [hamp]
  -- final: (∑ count)/(T·|A|) ≤ S/T + (1/p+ε)
  rw [div_le_iff₀ (by positivity)]
  have hnum_le : (∑ e : Fin N → Sys.EqIdx,
        ((B.A.filter (fun c => ∑ i, c i * tupleValueVec Sys N a.active a.core e i = 0)).card : ℝ))
      ≤ (S : ℝ) * B.A.card + (T : ℝ) * ((1 / p + ε) * B.A.card) := by
    linarith [hsum_le, hunsat_sum_le]
  calc (∑ e : Fin N → Sys.EqIdx,
          ((B.A.filter (fun c => ∑ i, c i * tupleValueVec Sys N a.active a.core e i = 0)).card : ℝ))
      ≤ (S : ℝ) * B.A.card + (T : ℝ) * ((1 / p + ε) * B.A.card) := hnum_le
    _ = ((S : ℝ) / (T : ℝ) + (1 / p + ε)) * ((T : ℝ) * B.A.card) := by
        field_simp

/-- **Value-vector Prop 3.7 completeness.** If every equation of `Sys` is satisfied at
`(active, core)` (so every tuple's value vector is `0`), then every equation `(e,c)` of
`vvSystem` is satisfied (`c · 0 = 0`): `vvSystem`'s `satFrac = 1`. -/
theorem vvSystem_complete (Sys : RestrictedEqSystem (ZMod p)) [Fintype Sys.EqIdx]
    [Nonempty Sys.EqIdx] (N : ℕ) (B : BiasedSet p N ε) (a : (vvSystem Sys N B).Assignment)
    (hfull : ∀ d : Sys.EqIdx, Sys.evalEq d a.active a.core = 0) :
    a.satFrac = 1 := by
  classical
  unfold RestrictedEqSystem.Assignment.satFrac
  have hne : Fintype.card (vvSystem Sys N B).EqIdx ≠ 0 := by
    rw [vvSystem_card_eqIdx Sys N B]
    have hBpos : 0 < B.A.card := Finset.card_pos.mpr B.Anonempty
    have hTpos : 0 < Fintype.card (Fin N → Sys.EqIdx) := Fintype.card_pos
    positivity
  rw [dite_eq_right hne]
  have hall : ((Finset.univ : Finset (vvSystem Sys N B).EqIdx).filter
      (fun ec => (vvSystem Sys N B).evalEq ec a.active a.core = 0)) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro ec _
    show ∑ i : Fin N, ec.2.val i * Sys.evalEq (ec.1 i) a.active a.core = 0
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [hfull (ec.1 i), mul_zero]
  rw [hall, Finset.card_univ, div_self (by exact_mod_cast hne)]

/-- **Value-vector Proposition 3.7 completeness from a fully satisfied
amplified conjunction system.** If every `N`-tuple conjunction in
`ampSystem Sys N` is satisfied at the same active/core assignment, then every
linear-combination equation of `vvSystem Sys N B` is satisfied. This is the
paper's Proposition 3.7 YES-side at the value-vector level. -/
theorem vvSystem_complete_of_ampSystem_full
    (Sys : RestrictedEqSystem (ZMod p)) [Fintype Sys.EqIdx] [Nonempty Sys.EqIdx]
    (N : ℕ) (B : BiasedSet p N ε) (a : (vvSystem Sys N B).Assignment)
    (hfull : ∀ e : (ampSystem Sys N).EqIdx,
      (ampSystem Sys N).evalEq e a.active a.core = 0) :
    a.satFrac = 1 := by
  classical
  unfold RestrictedEqSystem.Assignment.satFrac
  have hne : Fintype.card (vvSystem Sys N B).EqIdx ≠ 0 := by
    rw [vvSystem_card_eqIdx Sys N B]
    have hBpos : 0 < B.A.card := Finset.card_pos.mpr B.Anonempty
    have hTpos : 0 < Fintype.card (Fin N → Sys.EqIdx) := Fintype.card_pos
    positivity
  rw [dite_eq_right hne]
  have hall : ((Finset.univ : Finset (vvSystem Sys N B).EqIdx).filter
      (fun ec => (vvSystem Sys N B).evalEq ec a.active a.core = 0)) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro ec _
    have hvec : tupleValueVec Sys N a.active a.core ec.1 = 0 :=
      (ampSystem_evalEq_eq_zero_iff Sys N a.active a.core ec.1).mp (hfull ec.1)
    show ∑ i : Fin N, ec.2.val i * Sys.evalEq (ec.1 i) a.active a.core = 0
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have hi : Sys.evalEq (ec.1 i) a.active a.core = 0 := congrFun hvec i
    rw [hi, mul_zero]
  rw [hall, Finset.card_univ, div_self (by exact_mod_cast hne)]

/-- **Value-vector Proposition 3.7 completeness from `satFrac = 1` for
`ampSystem`.** This packages `satFrac_eq_one_elim` with
`vvSystem_complete_of_ampSystem_full`, transporting the same active/core
assignment from the amplified conjunction system to the value-vector output. -/
theorem vvSystem_complete_of_ampSystem_satFrac_eq_one
    (Sys : RestrictedEqSystem (ZMod p)) [Fintype Sys.EqIdx] [Nonempty Sys.EqIdx]
    (N : ℕ) (B : BiasedSet p N ε)
    (a : (ampSystem Sys N).Assignment) (ha : a.satFrac = 1) :
    ∃ a₀ : (vvSystem Sys N B).Assignment, a₀.satFrac = 1 := by
  classical
  let : Fintype (ampSystem Sys N).EqIdx := ampSystem_eqIdxFintype Sys N
  obtain ⟨_, hfull⟩ := satFrac_eq_one_elim (Sys := ampSystem Sys N) a ha
  let a₀ : (vvSystem Sys N B).Assignment := { active := a.active, core := a.core }
  refine ⟨a₀, ?_⟩
  exact vvSystem_complete_of_ampSystem_full Sys N B a₀ hfull

end ValueVecProp37

/-! ### Full-coefficient Proposition 3.7 (paper's §3.4 form)

The preceding `vvSystem` is the derandomized/biased-set variant over `ZMod p`.
The paper's Proposition 3.7 first has a simpler full-coefficient form over an
arbitrary finite field: replace an `N`-tuple conjunction by all linear
combinations of its `N` equation values. If the tuple is not fully satisfied,
a uniformly random coefficient vector kills its value vector with probability at
most `1 / |F|`. Therefore the replacement system has satisfied fraction at most
the amplified conjunction system's satisfied fraction plus `1 / |F|`.
-/

section FullCoeffProp37

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {N : ℕ}

/-- The paper's full-coefficient conjunction-replacement system. Its equation
indices are `(N`-tuple of old equations, coefficient vector in `F^N`)`, and the
equation value is the corresponding linear combination of the old equation
values. -/
def fullCoeffVvSystem (Sys : RestrictedEqSystem F) (N : ℕ) : RestrictedEqSystem F where
  ActIdx := Sys.ActIdx
  activeDomain := Sys.activeDomain
  CoreIdx := Sys.CoreIdx
  EqIdx := (Fin N → Sys.EqIdx) × (Fin N → F)
  evalEq := fun ec active core =>
    ∑ i : Fin N, ec.2 i * Sys.evalEq (ec.1 i) active core
  activeDep := fun ec => ∑ i : Fin N, Sys.activeDep (ec.1 i)
  coreDep := fun ec => ∑ i : Fin N, Sys.coreDep (ec.1 i)

instance fullCoeffVvSystem_eqIdxFintype (Sys : RestrictedEqSystem F) [Fintype Sys.EqIdx]
    (N : ℕ) : Fintype (fullCoeffVvSystem Sys N).EqIdx :=
  inferInstanceAs (Fintype ((Fin N → Sys.EqIdx) × (Fin N → F)))

omit [Fintype F] in
/-- Full-coefficient conjunction replacement preserves the same dependency
accounting as the ordered tuple: a uniform active-dependency bound is multiplied
by the tuple length. -/
theorem fullCoeffVvSystem_activeDep_le (Sys : RestrictedEqSystem F) (N : ℕ)
    {B : ℕ} (hB : ∀ e : Sys.EqIdx, Sys.activeDep e ≤ B)
    (ec : (fullCoeffVvSystem Sys N).EqIdx) :
    (fullCoeffVvSystem Sys N).activeDep ec ≤ N * B := by
  calc
    ∑ i : Fin N, Sys.activeDep (ec.1 i) ≤ ∑ _i : Fin N, B := by
      exact Finset.sum_le_sum (fun i _hi => hB (ec.1 i))
    _ = N * B := by
      simp

omit [Fintype F] in
/-- Full-coefficient conjunction replacement preserves the same dependency
accounting as the ordered tuple: a uniform core-dependency bound is multiplied
by the tuple length. -/
theorem fullCoeffVvSystem_coreDep_le (Sys : RestrictedEqSystem F) (N : ℕ)
    {B : ℕ} (hB : ∀ e : Sys.EqIdx, Sys.coreDep e ≤ B)
    (ec : (fullCoeffVvSystem Sys N).EqIdx) :
    (fullCoeffVvSystem Sys N).coreDep ec ≤ N * B := by
  calc
    ∑ i : Fin N, Sys.coreDep (ec.1 i) ≤ ∑ _i : Fin N, B := by
      exact Finset.sum_le_sum (fun i _hi => hB (ec.1 i))
    _ = N * B := by
      simp

/-- The value vector of an `N`-tuple of equations at a fixed assignment. -/
def fullCoeffTupleValueVec (Sys : RestrictedEqSystem F) (N : ℕ)
    (active : ∀ i : Sys.ActIdx, LDF F (Sys.activeDomain i).dim (Sys.activeDomain i).upperDeg)
    (core : Sys.CoreIdx → F) (e : Fin N → Sys.EqIdx) : Fin N → F :=
  fun i => Sys.evalEq (e i) active core

omit [Fintype F] in
/-- An amplified tuple is satisfied exactly when its value vector is zero. -/
theorem fullCoeff_ampSystem_evalEq_eq_zero_iff (Sys : RestrictedEqSystem F) (N : ℕ)
    (active : ∀ i : Sys.ActIdx, LDF F (Sys.activeDomain i).dim (Sys.activeDomain i).upperDeg)
    (core : Sys.CoreIdx → F) (e : Fin N → Sys.EqIdx) :
    (ampSystem Sys N).evalEq e active core = 0 ↔
      fullCoeffTupleValueVec Sys N active core e = 0 := by
  classical
  show (if (∀ i : Fin N, Sys.evalEq (e i) active core = 0) then (0 : F) else 1) = 0 ↔ _
  unfold fullCoeffTupleValueVec
  constructor
  · intro h
    by_cases hall : ∀ i : Fin N, Sys.evalEq (e i) active core = 0
    · funext i
      exact hall i
    · rw [ite_eq_right hall] at h
      exact absurd h one_ne_zero
  · intro h
    have hall : ∀ i : Fin N, Sys.evalEq (e i) active core = 0 := fun i => congrFun h i
    rw [ite_eq_left hall]

/-- Numerator decomposition for the full-coefficient system. -/
theorem fullCoeffVvSystem_numerator_eq (Sys : RestrictedEqSystem F) [Fintype Sys.EqIdx]
    (N : ℕ) (a : (fullCoeffVvSystem Sys N).Assignment) :
    (((Finset.univ : Finset (fullCoeffVvSystem Sys N).EqIdx).filter
        (fun ec => (fullCoeffVvSystem Sys N).evalEq ec a.active a.core = 0)).card : ℝ)
      = ∑ e : Fin N → Sys.EqIdx,
          (((Finset.univ : Finset (Fin N → F)).filter
            (fun c => ∑ i, c i * fullCoeffTupleValueVec Sys N a.active a.core e i = 0)).card : ℝ) := by
  classical
  rw [Finset.card_filter]
  push_cast
  rw [show (∑ x : (fullCoeffVvSystem Sys N).EqIdx,
      (if (fullCoeffVvSystem Sys N).evalEq x a.active a.core = 0 then (1 : ℝ) else 0))
    = ∑ x : (Fin N → Sys.EqIdx) × (Fin N → F),
      (if (fullCoeffVvSystem Sys N).evalEq x a.active a.core = 0 then (1 : ℝ) else 0) from rfl]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rfl

/-- The denominator card of the full-coefficient system factors as
`(#tuples) * |F|^N`. -/
theorem fullCoeffVvSystem_card_eqIdx (Sys : RestrictedEqSystem F) [Fintype Sys.EqIdx]
    (N : ℕ) :
    Fintype.card (fullCoeffVvSystem Sys N).EqIdx
      = Fintype.card (Fin N → Sys.EqIdx) * Fintype.card (Fin N → F) := by
  show Fintype.card ((Fin N → Sys.EqIdx) × (Fin N → F))
    = Fintype.card (Fin N → Sys.EqIdx) * Fintype.card (Fin N → F)
  rw [Fintype.card_prod]

omit [DecidableEq F] in
/-- The counting step in Proposition 3.7: if the value vector of
one amplified conjunction is nonzero, a uniformly random full coefficient
vector kills it with probability exactly `1 / |F|`. -/
theorem fullCoeff_random_linearComb_eq_zero_prob_eq
    (e : Fin N → F) (he : ∃ j : Fin N, e j ≠ 0) :
    Probability.eventProb (fun c : Fin N → F => ∑ i, c i * e i = 0)
      = 1 / (Fintype.card F : ℝ) := by
  classical
  have : Nonempty (Fin N → F) := ⟨fun _ => 0⟩
  let ℓ : (Fin N → F) →ₗ[F] F :=
    { toFun := fun c => ∑ i, c i * e i
      map_add' := by
        intro x y
        change (∑ i, (x i + y i) * e i) =
          (∑ i, x i * e i) + ∑ i, y i * e i
        simp_rw [add_mul]
        rw [Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        change (∑ i, (a * x i) * e i) = a * ∑ i, x i * e i
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring }
  have hsurj : Function.Surjective ℓ := by
    obtain ⟨j, hj⟩ := he
    intro y
    refine ⟨fun i => if i = j then y / e j else 0, ?_⟩
    dsimp [ℓ]
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left rfl]
      field_simp [hj]
    · intro i _ hij
      rw [ite_eq_right hij, zero_mul]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ j))
  simpa [ℓ] using
    (PCP.FiniteLinearAlgebra.eventProb_linearMap_eq_singleton ℓ hsurj 0)

/-- For one fixed tuple, the number of coefficient vectors killing its value
vector is bounded by the satisfied-tuple indicator plus the random-linear loss
`1 / |F|`. -/
theorem fullCoeffVvSystem_per_tuple_count_le (Sys : RestrictedEqSystem F) (N : ℕ)
    (active : ∀ i : Sys.ActIdx, LDF F (Sys.activeDomain i).dim (Sys.activeDomain i).upperDeg)
    (core : Sys.CoreIdx → F) (e : Fin N → Sys.EqIdx) :
    (((Finset.univ : Finset (Fin N → F)).filter
      (fun c => ∑ i, c i * fullCoeffTupleValueVec Sys N active core e i = 0)).card : ℝ)
      ≤ (if fullCoeffTupleValueVec Sys N active core e = 0 then (1 : ℝ) else 0)
          * Fintype.card (Fin N → F)
        + (1 / (Fintype.card F : ℝ)) * Fintype.card (Fin N → F) := by
  classical
  have : Nonempty (Fin N → F) := ⟨fun _ => 0⟩
  have hCposNat : 0 < Fintype.card (Fin N → F) := Fintype.card_pos
  have hCpos : (0 : ℝ) < Fintype.card (Fin N → F) := by exact_mod_cast hCposNat
  have hFieldCardPos : (0 : ℝ) < Fintype.card F := by
    have : 0 < Fintype.card F := Fintype.card_pos
    exact_mod_cast this
  by_cases hvec : fullCoeffTupleValueVec Sys N active core e = 0
  · have hfilter : ((Finset.univ : Finset (Fin N → F)).filter
        (fun c => ∑ i, c i * fullCoeffTupleValueVec Sys N active core e i = 0)) = Finset.univ := by
      apply Finset.filter_true_of_mem
      intro c _
      simp [hvec]
    rw [hfilter, Finset.card_univ]
    simp only [hvec, ite_true, one_mul]
    have hloss_nonneg :
        0 ≤ (1 / (Fintype.card F : ℝ)) * Fintype.card (Fin N → F) := by
      positivity
    linarith
  · simp only [hvec, ite_false, zero_mul, zero_add]
    have hnonzero : ∃ j : Fin N, fullCoeffTupleValueVec Sys N active core e j ≠ 0 := by
      by_contra hnone
      apply hvec
      funext j
      by_contra hj
      exact hnone ⟨j, hj⟩
    set Z := (Finset.univ : Finset (Fin N → F)).filter
      (fun c => ∑ i, c i * fullCoeffTupleValueVec Sys N active core e i = 0)
    have hprob :
        (Z.card : ℝ) / Fintype.card (Fin N → F) = 1 / (Fintype.card F : ℝ) := by
      have hprob := fullCoeff_random_linearComb_eq_zero_prob_eq
        (fullCoeffTupleValueVec Sys N active core e) hnonzero
      rw [DHK.eventProb_eq_card_filter_div] at hprob
      simpa [Z] using hprob
    have hcount :
        (Z.card : ℝ) =
          (1 / (Fintype.card F : ℝ)) * Fintype.card (Fin N → F) := by
      calc
        (Z.card : ℝ) = ((Z.card : ℝ) / Fintype.card (Fin N → F))
            * Fintype.card (Fin N → F) := by
          field_simp [ne_of_gt hCpos]
        _ = (1 / (Fintype.card F : ℝ)) * Fintype.card (Fin N → F) := by
          rw [hprob]
    simpa [Z] using le_of_eq hcount

/-- The `ampSystem` assignment underlying a full-coefficient output assignment. -/
def fullCoeffVvSystem.toAmpAssignment {Sys : RestrictedEqSystem F} {N : ℕ}
    (a : (fullCoeffVvSystem Sys N).Assignment) : (ampSystem Sys N).Assignment where
  active := a.active
  core := a.core

/-- **Full-coefficient Proposition 3.7 soundness.** For every assignment, the
linear-combination replacement loses at most `1 / |F|` relative to the amplified
conjunction system. -/
theorem fullCoeffVvSystem_soundness (Sys : RestrictedEqSystem F) [Fintype Sys.EqIdx]
    [Nonempty Sys.EqIdx] (N : ℕ) (a : (fullCoeffVvSystem Sys N).Assignment) :
    a.satFrac ≤ (fullCoeffVvSystem.toAmpAssignment a).satFrac
      + 1 / (Fintype.card F : ℝ) := by
  classical
  have : Nonempty (Fin N → F) := ⟨fun _ => 0⟩
  have hCpos : 0 < Fintype.card (Fin N → F) := Fintype.card_pos
  have hTpos : 0 < Fintype.card (Fin N → Sys.EqIdx) := Fintype.card_pos
  set C := Fintype.card (Fin N → F) with hC
  set T := Fintype.card (Fin N → Sys.EqIdx) with hT
  have hcardEq : Fintype.card (fullCoeffVvSystem Sys N).EqIdx = T * C := by
    rw [fullCoeffVvSystem_card_eqIdx Sys N, hT, hC]
  have hne : Fintype.card (fullCoeffVvSystem Sys N).EqIdx ≠ 0 := by
    rw [hcardEq]
    positivity
  have hlhs : a.satFrac
      = (∑ e : Fin N → Sys.EqIdx,
          (((Finset.univ : Finset (Fin N → F)).filter
            (fun c => ∑ i, c i * fullCoeffTupleValueVec Sys N a.active a.core e i = 0)).card : ℝ))
        / ((T : ℝ) * C) := by
    unfold RestrictedEqSystem.Assignment.satFrac
    rw [dite_eq_right hne, hcardEq, fullCoeffVvSystem_numerator_eq Sys N a]
    push_cast
    ring_nf
  rw [hlhs]
  have hbound : ∀ e : Fin N → Sys.EqIdx,
      (((Finset.univ : Finset (Fin N → F)).filter
        (fun c => ∑ i, c i * fullCoeffTupleValueVec Sys N a.active a.core e i = 0)).card : ℝ)
        ≤ (if fullCoeffTupleValueVec Sys N a.active a.core e = 0 then (1 : ℝ) else 0) * C
          + (1 / (Fintype.card F : ℝ)) * C := by
    intro e
    rw [hC]
    exact fullCoeffVvSystem_per_tuple_count_le Sys N a.active a.core e
  have hsum_le :
      (∑ e : Fin N → Sys.EqIdx,
        (((Finset.univ : Finset (Fin N → F)).filter
          (fun c => ∑ i, c i * fullCoeffTupleValueVec Sys N a.active a.core e i = 0)).card : ℝ))
      ≤ ∑ e : Fin N → Sys.EqIdx,
        ((if fullCoeffTupleValueVec Sys N a.active a.core e = 0 then (1 : ℝ) else 0) * C
          + (1 / (Fintype.card F : ℝ)) * C) :=
    Finset.sum_le_sum (fun e _ => hbound e)
  rw [Finset.sum_add_distrib] at hsum_le
  set S := ((Finset.univ : Finset (Fin N → Sys.EqIdx)).filter
      (fun e => fullCoeffTupleValueVec Sys N a.active a.core e = 0)).card with hS
  have hsat_sum : (∑ e : Fin N → Sys.EqIdx,
        (if fullCoeffTupleValueVec Sys N a.active a.core e = 0 then (1 : ℝ) else 0) * C)
      = (S : ℝ) * C := by
    rw [← Finset.sum_mul]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
  have hloss_sum : (∑ _e : Fin N → Sys.EqIdx,
        (1 / (Fintype.card F : ℝ)) * C)
      = (T : ℝ) * ((1 / (Fintype.card F : ℝ)) * C) := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hT]
  rw [hsat_sum, hloss_sum] at hsum_le
  have hamp : (fullCoeffVvSystem.toAmpAssignment a).satFrac = (S : ℝ) / (T : ℝ) := by
    unfold RestrictedEqSystem.Assignment.satFrac
    have hampcard : Fintype.card (ampSystem Sys N).EqIdx = T := by
      rw [ampSystem_card_eqIdx]
      show (Fintype.card Sys.EqIdx) ^ N = T
      rw [hT, Fintype.card_fun, Fintype.card_fin]
    rw [dite_eq_right (by rw [hampcard]; exact ne_of_gt hTpos)]
    rw [hampcard]
    congr 1
    rw [hS]
    have hfilter :
        (Finset.univ.filter (fun e : Fin N → Sys.EqIdx =>
          (ampSystem Sys N).evalEq e a.active a.core = 0)) =
        (Finset.univ.filter (fun e =>
          fullCoeffTupleValueVec Sys N a.active a.core e = 0)) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fullCoeff_ampSystem_evalEq_eq_zero_iff Sys N a.active a.core e
    rw [show (fullCoeffVvSystem.toAmpAssignment a).active = a.active from rfl,
      show (fullCoeffVvSystem.toAmpAssignment a).core = a.core from rfl]
    congr 1
    exact congrArg Finset.card hfilter
  rw [hamp]
  rw [div_le_iff₀ (by positivity)]
  calc (∑ e : Fin N → Sys.EqIdx,
          (((Finset.univ : Finset (Fin N → F)).filter
            (fun c => ∑ i, c i * fullCoeffTupleValueVec Sys N a.active a.core e i = 0)).card : ℝ))
      ≤ (S : ℝ) * C + (T : ℝ) * ((1 / (Fintype.card F : ℝ)) * C) := hsum_le
    _ = ((S : ℝ) / (T : ℝ) + 1 / (Fintype.card F : ℝ)) * ((T : ℝ) * C) := by
        have hTr : (T : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hTpos)
        field_simp [hTr]

/-- Proposition 3.7 soundness in the paper's system-level form: if the
underlying amplified conjunction system has value at most `γ`, then its
full-coefficient replacement has value at most `γ + 1 / |F|`. -/
theorem fullCoeffVvSystem_soundness_of_amp_bound
    (Sys : RestrictedEqSystem F) [Fintype Sys.EqIdx] [Nonempty Sys.EqIdx]
    (N : ℕ) {γ : ℝ}
    (hγ : ∀ a : (ampSystem Sys N).Assignment, a.satFrac ≤ γ)
    (a : (fullCoeffVvSystem Sys N).Assignment) :
    a.satFrac ≤ γ + 1 / (Fintype.card F : ℝ) := by
  have hsound := fullCoeffVvSystem_soundness Sys N a
  have hamp := hγ (fullCoeffVvSystem.toAmpAssignment a)
  linarith

/-- Reverse reading of Proposition 3.7, used later in DFKRS §5: a highly
satisfied full-coefficient system yields an assignment to the amplified
conjunction system satisfying at least `γ - 1 / |F|`. -/
theorem fullCoeffVvSystem_amp_satFrac_ge_of_output_ge
    (Sys : RestrictedEqSystem F) [Fintype Sys.EqIdx] [Nonempty Sys.EqIdx]
    (N : ℕ) (a : (fullCoeffVvSystem Sys N).Assignment) {γ : ℝ}
    (hγ : γ ≤ a.satFrac) :
    γ - 1 / (Fintype.card F : ℝ)
      ≤ (fullCoeffVvSystem.toAmpAssignment a).satFrac := by
  have hsound := fullCoeffVvSystem_soundness Sys N a
  linarith

/-- Strict reverse reading of Proposition 3.7. This is the form used when a
Markov-style averaging argument starts from a strict acceptance threshold. -/
theorem fullCoeffVvSystem_amp_satFrac_gt_of_output_gt
    (Sys : RestrictedEqSystem F) [Fintype Sys.EqIdx] [Nonempty Sys.EqIdx]
    (N : ℕ) (a : (fullCoeffVvSystem Sys N).Assignment) {γ : ℝ}
    (hγ : γ < a.satFrac) :
    γ - 1 / (Fintype.card F : ℝ)
      < (fullCoeffVvSystem.toAmpAssignment a).satFrac := by
  have hsound := fullCoeffVvSystem_soundness Sys N a
  linarith

/-- Full-coefficient Proposition 3.7 completeness from a fully satisfied
amplified conjunction system. -/
theorem fullCoeffVvSystem_complete_of_ampSystem_full
    (Sys : RestrictedEqSystem F) [Fintype Sys.EqIdx] [Nonempty Sys.EqIdx]
    (N : ℕ) (a : (fullCoeffVvSystem Sys N).Assignment)
    (hfull : ∀ e : (ampSystem Sys N).EqIdx,
      (ampSystem Sys N).evalEq e a.active a.core = 0) :
    a.satFrac = 1 := by
  classical
  unfold RestrictedEqSystem.Assignment.satFrac
  have : Nonempty (Fin N → F) := ⟨fun _ => 0⟩
  have hne : Fintype.card (fullCoeffVvSystem Sys N).EqIdx ≠ 0 := by
    rw [fullCoeffVvSystem_card_eqIdx Sys N]
    have hCpos : 0 < Fintype.card (Fin N → F) := Fintype.card_pos
    have hTpos : 0 < Fintype.card (Fin N → Sys.EqIdx) := Fintype.card_pos
    positivity
  rw [dite_eq_right hne]
  have hall : ((Finset.univ : Finset (fullCoeffVvSystem Sys N).EqIdx).filter
      (fun ec => (fullCoeffVvSystem Sys N).evalEq ec a.active a.core = 0)) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro ec _
    have hvec : fullCoeffTupleValueVec Sys N a.active a.core ec.1 = 0 :=
      (fullCoeff_ampSystem_evalEq_eq_zero_iff Sys N a.active a.core ec.1).mp (hfull ec.1)
    show ∑ i : Fin N, ec.2 i * Sys.evalEq (ec.1 i) a.active a.core = 0
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have hi : Sys.evalEq (ec.1 i) a.active a.core = 0 := congrFun hvec i
    rw [hi, mul_zero]
  rw [hall, Finset.card_univ, div_self (by exact_mod_cast hne)]

/-- Full-coefficient Proposition 3.7 completeness from `satFrac = 1` for the
amplified conjunction system. -/
theorem fullCoeffVvSystem_complete_of_ampSystem_satFrac_eq_one
    (Sys : RestrictedEqSystem F) [Fintype Sys.EqIdx] [Nonempty Sys.EqIdx]
    (N : ℕ) (a : (ampSystem Sys N).Assignment) (ha : a.satFrac = 1) :
    ∃ a₀ : (fullCoeffVvSystem Sys N).Assignment, a₀.satFrac = 1 := by
  classical
  let : Fintype (ampSystem Sys N).EqIdx := ampSystem_eqIdxFintype Sys N
  obtain ⟨_, hfull⟩ := satFrac_eq_one_elim (Sys := ampSystem Sys N) a ha
  let a₀ : (fullCoeffVvSystem Sys N).Assignment := { active := a.active, core := a.core }
  refine ⟨a₀, ?_⟩
  exact fullCoeffVvSystem_complete_of_ampSystem_full Sys N a₀ hfull

end FullCoeffProp37

/-! ### Proposition 5.4 finite averaging step

DFKRS Proposition 5.4 uses Proposition 3.7 in reverse: once the
linear-combination system has acceptance at least `γ`, the conjunction system
has acceptance at least `γ - |F|^{-1}`. Since every fiber `E^ψ` has the same
number of conjunctions, a finite averaging argument shows that a
`γ - 2 |F|^{-1/2}` fraction of original equations have at least a
`|F|^{-1/2}` fraction of their local conjunctions satisfied. The lemmas below
state this averaging argument for a general threshold `τ`, together with the finite averaging
and union-bound steps of the proof of Claim 3.4. -/

section Prop54FiberAveraging

/-- A finite event that holds everywhere has probability `1`. -/
theorem prop54_eventProb_eq_one_of_forall {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (E : Ω → Prop) (hE : ∀ ω, E ω) :
    Probability.eventProb E = 1 := by
  classical
  unfold Probability.eventProb Probability.avg
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Ω ≠ 0)
  have hsum :
      (∑ ω : Ω, if E ω then (1 : ℝ) else 0) = (Fintype.card Ω : ℝ) := by
    simp [hE]
  rw [hsum]
  exact div_self hcard

/-- If a finite event has uniform probability `1`, then it holds everywhere. -/
theorem eventProb_eq_one_elim {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (E : Ω → Prop) (hE : Probability.eventProb E = 1) :
    ∀ ω, E ω := by
  classical
  rw [DHK.eventProb_eq_card_filter_div] at hE
  have hcardℝ : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Ω)
  rw [div_eq_one_iff_eq (ne_of_gt hcardℝ)] at hE
  have hcardeq :
      ((Finset.univ : Finset Ω).filter E).card = Fintype.card Ω := by
    exact_mod_cast hE
  rw [Finset.card_univ.symm] at hcardeq
  have hfilter : (Finset.univ : Finset Ω).filter E = Finset.univ :=
    Finset.eq_univ_of_card _ hcardeq
  intro ω
  have hmem : ω ∈ (Finset.univ : Finset Ω).filter E := by
    rw [hfilter]
    exact Finset.mem_univ ω
  exact (Finset.mem_filter.mp hmem).2

/-- Completeness half of the product/conjunction sampler in DFKRS
Proposition 5.4: if every local conjunction generated in every fiber is
satisfied, then the product-indexed conjunction system has acceptance `1`. -/
theorem prop54_product_acceptance_eq_one_of_forall
    {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (E : A → B → Prop) (hE : ∀ a b, E a b) :
    Probability.eventProb (fun p : A × B => E p.1 p.2) = 1 := by
  exact prop54_eventProb_eq_one_of_forall
    (fun p : A × B => E p.1 p.2) (fun p => hE p.1 p.2)

/-- A finite `[0,1]`-valued function whose average is measured by uniform
probability is bounded above by the mass of fibers above a threshold plus the
threshold. This is the averaging step used in DFKRS Proposition 5.4. -/
theorem avg_le_eventProb_ge_add_threshold {A : Type*} [Fintype A] [Nonempty A]
    (f : A → ℝ) {τ : ℝ} (hτ_nonneg : 0 ≤ τ) (hf_le_one : ∀ a, f a ≤ 1) :
    Probability.avg f ≤ Probability.eventProb (fun a : A => τ ≤ f a) + τ := by
  classical
  let Good : A → Prop := fun a => τ ≤ f a
  have hpoint :
      ∀ a : A, f a ≤ if Good a then (1 : ℝ) else τ := by
    intro a
    by_cases hGood : Good a
    · simp [Good, hGood, hf_le_one a]
    · have hf_lt : f a < τ := not_le.mp hGood
      simp [Good, hGood, le_of_lt hf_lt]
  have havg_le_indicator :
      Probability.avg f ≤ Probability.avg (fun a : A => if Good a then (1 : ℝ) else τ) :=
    Probability.avg_le_avg' hpoint
  have hindicator_le :
      ∀ a : A,
        (if Good a then (1 : ℝ) else τ)
          ≤ (if Good a then (1 : ℝ) else 0) + τ := by
    intro a
    by_cases hGood : Good a
    · simp [Good, hGood, hτ_nonneg]
    · simp [Good, hGood]
  have havg_indicator_le :
      Probability.avg (fun a : A => if Good a then (1 : ℝ) else τ)
        ≤ Probability.avg (fun a : A => (if Good a then (1 : ℝ) else 0) + τ) :=
    Probability.avg_le_avg' hindicator_le
  have havg_add :
      Probability.avg (fun a : A => (if Good a then (1 : ℝ) else 0) + τ)
        = Probability.eventProb Good + τ := by
    rw [Probability.avg_add_const]
    rfl
  exact havg_le_indicator.trans (havg_indicator_le.trans_eq havg_add)

/-- Strict-threshold variant of `avg_le_eventProb_ge_add_threshold`. This is the
finite averaging step in the proof of Claim 3.4: fibers whose local acceptance
is not strictly above the error budget contribute at most that budget. -/
theorem avg_le_eventProb_gt_add_threshold {A : Type*} [Fintype A] [Nonempty A]
    (f : A → ℝ) {τ : ℝ} (hτ_nonneg : 0 ≤ τ) (hf_le_one : ∀ a, f a ≤ 1) :
    Probability.avg f ≤ Probability.eventProb (fun a : A => τ < f a) + τ := by
  classical
  let Good : A → Prop := fun a => τ < f a
  have hpoint :
      ∀ a : A, f a ≤ if Good a then (1 : ℝ) else τ := by
    intro a
    by_cases hGood : Good a
    · simp [Good, hGood, hf_le_one a]
    · have hf_le : f a ≤ τ := not_lt.mp hGood
      simp [Good, hGood, hf_le]
  have havg_le_indicator :
      Probability.avg f ≤ Probability.avg (fun a : A => if Good a then (1 : ℝ) else τ) :=
    Probability.avg_le_avg' hpoint
  have hindicator_le :
      ∀ a : A,
        (if Good a then (1 : ℝ) else τ)
          ≤ (if Good a then (1 : ℝ) else 0) + τ := by
    intro a
    by_cases hGood : Good a
    · simp [Good, hGood, hτ_nonneg]
    · simp [Good, hGood]
  have havg_indicator_le :
      Probability.avg (fun a : A => if Good a then (1 : ℝ) else τ)
        ≤ Probability.avg (fun a : A => (if Good a then (1 : ℝ) else 0) + τ) :=
    Probability.avg_le_avg' hindicator_le
  have havg_add :
      Probability.avg (fun a : A => (if Good a then (1 : ℝ) else 0) + τ)
        = Probability.eventProb Good + τ := by
    rw [Probability.avg_add_const]
    rfl
  exact havg_le_indicator.trans (havg_indicator_le.trans_eq havg_add)

/-- **Claim 3.4 finite averaging step.** If the plugged conjunction sampler over
`Eq × Local` accepts with probability strictly above `γ`, then more than
`γ - η` of the original equations have local-conjunction acceptance strictly
above `η`. In the paper, `η = kε`, and these are the "potentially satisfiable"
equations in the proof of Claim 3.4. -/
theorem claim34_potential_fraction_gt_of_global_acceptance
    {Eq Local : Type*} [Fintype Eq] [Nonempty Eq] [Fintype Local]
    (Sat : Eq → Local → Prop) {η γ : ℝ} (hη_nonneg : 0 ≤ η)
    (hacc : γ < Probability.eventProb (fun p : Eq × Local => Sat p.1 p.2)) :
    γ - η <
      Probability.eventProb (fun e : Eq => η < Probability.eventProb (fun l : Local => Sat e l)) := by
  classical
  have hprod_avg :
      Probability.eventProb (fun p : Eq × Local => Sat p.1 p.2) =
        Probability.avg (fun e : Eq => Probability.eventProb (fun l : Local => Sat e l)) := by
    rw [Probability.eventProb_prod_eq_avg_right]
  have hfiber_le_one : ∀ e : Eq, Probability.eventProb (fun l : Local => Sat e l) ≤ 1 := by
    intro e
    exact Probability.eventProb_le_one _
  have havg_upper :
      Probability.avg (fun e : Eq => Probability.eventProb (fun l : Local => Sat e l))
        ≤ Probability.eventProb (fun e : Eq => η < Probability.eventProb (fun l : Local => Sat e l))
          + η :=
    avg_le_eventProb_gt_add_threshold
      (fun e : Eq => Probability.eventProb (fun l : Local => Sat e l)) hη_nonneg hfiber_le_one
  rw [hprod_avg] at hacc
  linarith

/-- Claim 3.4 local union-bound step. If a fiber is "potentially satisfiable",
meaning its local conjunction acceptance is above the sum of the reader-error
budgets, and each reader slot is erroneous with probability at most `ε`, then
there is an accepting local sample on which no reader slot is erroneous. This is
the union-bound argument in the proof of Claim 3.4. -/
theorem claim34_exists_nonerroneous_local_of_potential
    {Local Slot : Type*} [Fintype Local] [Nonempty Local] [Fintype Slot]
    (LocalSat : Local → Prop) (Err : Slot → Local → Prop) {ε : ℝ}
    (hpotential :
      (Fintype.card Slot : ℝ) * ε < Probability.eventProb LocalSat)
    (hErr : ∀ j : Slot, Probability.eventProb (Err j) ≤ ε) :
    ∃ l : Local, LocalSat l ∧ ∀ j : Slot, ¬ Err j l := by
  classical
  by_contra hnone
  push Not at hnone
  have hsat_le_union :
      Probability.eventProb LocalSat ≤
        Probability.eventProb (fun l : Local => ∃ j : Slot, Err j l) :=
    Probability.eventProb_mono (fun l hl => hnone l hl)
  have hunion_le :
      Probability.eventProb (fun l : Local => ∃ j : Slot, Err j l)
        ≤ (Fintype.card Slot : ℝ) * ε :=
    DHK.eventProb_exists_le_card_mul Err hErr
  exact not_lt_of_ge (hsat_le_union.trans hunion_le) hpotential

/-- If every potentially satisfiable equation is satisfied by a random global
reassignment with probability at least `p`, then some global reassignment
satisfies at least a `p`-multiple of the potentially satisfiable equations.
This is the finite expectation step in the proof of Claim 3.4 after the
permissible-list counting bound has supplied the pointwise lower bound
`p = Ω(ρ^k)`. -/
theorem claim34_exists_reassignment_of_potential_fiber_lower
    {Eq Reassign : Type*} [Fintype Eq] [Nonempty Eq] [Fintype Reassign]
    [Nonempty Reassign] (Potential : Eq → Prop) (Sat : Eq → Reassign → Prop)
    {p : ℝ}
    (hfiber : ∀ e : Eq, Potential e → p ≤ Probability.eventProb (fun A : Reassign => Sat e A)) :
    ∃ A : Reassign,
      p * Probability.eventProb Potential ≤
        Probability.eventProb (fun e : Eq => Potential e ∧ Sat e A) := by
  classical
  have hpoint :
      ∀ e : Eq,
        p * (if Potential e then (1 : ℝ) else 0)
          ≤ Probability.eventProb (fun A : Reassign => Potential e ∧ Sat e A) := by
    intro e
    by_cases hpot : Potential e
    · have hprob :
          Probability.eventProb (fun A : Reassign => Potential e ∧ Sat e A) =
            Probability.eventProb (fun A : Reassign => Sat e A) := by
        congr 1
        funext A
        simp [hpot]
      rw [hprob]
      simp [hpot, hfiber e hpot]
    · have hprob :
          Probability.eventProb (fun A : Reassign => Potential e ∧ Sat e A) = 0 := by
        have hfalse : (fun A : Reassign => Potential e ∧ Sat e A) =
            (fun _A : Reassign => False) := by
          funext A
          simp [hpot]
        rw [hfalse, Probability.eventProb_false]
      rw [hprob]
      simp [hpot]
  have havg_lower :
      p * Probability.eventProb Potential ≤
        Probability.avg
          (fun e : Eq => Probability.eventProb (fun A : Reassign => Potential e ∧ Sat e A)) := by
    have hmul :
        Probability.avg (fun e : Eq => p * (if Potential e then (1 : ℝ) else 0)) =
          p * Probability.eventProb Potential := by
      unfold Probability.eventProb Probability.avg
      rw [← Finset.mul_sum]
      ring
    rw [← hmul]
    exact Probability.avg_le_avg' hpoint
  have hprod :
      Probability.eventProb (fun sample : Eq × Reassign =>
          Potential sample.1 ∧ Sat sample.1 sample.2) =
        Probability.avg
          (fun e : Eq => Probability.eventProb (fun A : Reassign => Potential e ∧ Sat e A)) := by
    rw [Probability.eventProb_prod_eq_avg_right]
  have hflip :
      Probability.eventProb (fun sample : Eq × Reassign =>
          Potential sample.1 ∧ Sat sample.1 sample.2) =
        Probability.avg
          (fun A : Reassign => Probability.eventProb (fun e : Eq => Potential e ∧ Sat e A)) := by
    rw [Probability.eventProb_prod_eq_avg_left]
  have havg_reassign :
      p * Probability.eventProb Potential ≤
        Probability.avg
          (fun A : Reassign => Probability.eventProb (fun e : Eq => Potential e ∧ Sat e A)) := by
    rw [← hflip, hprod]
    exact havg_lower
  by_contra hnone
  push Not at hnone
  have hupper :
      Probability.avg
          (fun A : Reassign => Probability.eventProb (fun e : Eq => Potential e ∧ Sat e A))
        < p * Probability.eventProb Potential := by
    have hpoint_lt :
        ∀ A : Reassign,
          Probability.eventProb (fun e : Eq => Potential e ∧ Sat e A)
            < p * Probability.eventProb Potential := hnone
    unfold Probability.avg
    have hsum_lt :
        (∑ A : Reassign, Probability.eventProb (fun e : Eq => Potential e ∧ Sat e A))
          < ∑ _A : Reassign, p * Probability.eventProb Potential :=
      Finset.sum_lt_sum
        (fun A _hA => le_of_lt (hpoint_lt A))
        (by
          obtain ⟨A⟩ := (inferInstance : Nonempty Reassign)
          exact ⟨A, Finset.mem_univ A, hpoint_lt A⟩)
    have hcard_pos : (0 : ℝ) < Fintype.card Reassign := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Reassign)
    have hdiv := div_lt_div_of_pos_right hsum_lt hcard_pos
    simpa [Finset.sum_const, nsmul_eq_mul] using hdiv
  exact not_lt_of_ge havg_reassign hupper

/-- Claim 3.4 expectation step, combining the "potentially
satisfiable" averaging lemma with the random reassignment argument. If the
plugged system accepts with probability `> γ`, and each potential equation is
satisfied by a random reassignment with probability at least `p`, then one
global reassignment satisfies more than `p * (γ - η)` of the original equation
fibers. In the paper, `η = kε` and `p = Ω(ρ^k)`. -/
theorem claim34_exists_reassignment_of_global_acceptance
    {Eq Local Reassign : Type*} [Fintype Eq] [Nonempty Eq] [Fintype Local]
    [Fintype Reassign] [Nonempty Reassign]
    (LocalSat : Eq → Local → Prop) (Sat : Eq → Reassign → Prop)
    {η γ p : ℝ} (hη_nonneg : 0 ≤ η) (hp_pos : 0 < p)
    (hacc : γ < Probability.eventProb (fun sample : Eq × Local => LocalSat sample.1 sample.2))
    (hfiber : ∀ e : Eq,
      η < Probability.eventProb (fun l : Local => LocalSat e l) →
        p ≤ Probability.eventProb (fun A : Reassign => Sat e A)) :
    ∃ A : Reassign,
      p * (γ - η) < Probability.eventProb (fun e : Eq => Sat e A) := by
  classical
  let Potential : Eq → Prop :=
    fun e => η < Probability.eventProb (fun l : Local => LocalSat e l)
  have hpot :
      γ - η < Probability.eventProb Potential :=
    claim34_potential_fraction_gt_of_global_acceptance LocalSat hη_nonneg hacc
  obtain ⟨A, hA⟩ :=
    claim34_exists_reassignment_of_potential_fiber_lower Potential Sat hfiber
  refine ⟨A, ?_⟩
  have hmul : p * (γ - η) < p * Probability.eventProb Potential := by
    exact mul_lt_mul_of_pos_left hpot hp_pos
  have hmono :
      Probability.eventProb (fun e : Eq => Potential e ∧ Sat e A) ≤
        Probability.eventProb (fun e : Eq => Sat e A) :=
    Probability.eventProb_mono (fun e h => h.2)
  exact lt_of_lt_of_le hmul (hA.trans hmono)

/-- Removing a bad event from a satisfied event costs at most the bad event's
mass. This is the global-error version of the union-bound step used in Claim
3.4 when the generated conjunction sampler already exposes the aggregate
erroneous-reader probability. -/
theorem eventProb_and_not_gt_sub_of_gt_of_eventProb_le
    {Ω : Type*} [Fintype Ω] (E Bad : Ω → Prop) {γ ε : ℝ}
    (hE : γ < Probability.eventProb E) (hBad : Probability.eventProb Bad ≤ ε) :
    γ - ε < Probability.eventProb (fun ω : Ω => E ω ∧ ¬ Bad ω) := by
  classical
  have hcover :
      Probability.eventProb E ≤
        Probability.eventProb (fun ω : Ω => E ω ∧ ¬ Bad ω) + Probability.eventProb Bad := by
    calc
      Probability.eventProb E
          ≤ Probability.eventProb (fun ω : Ω => (E ω ∧ ¬ Bad ω) ∨ Bad ω) :=
            Probability.eventProb_mono (fun ω hω => by
              by_cases hbad : Bad ω
              · exact Or.inr hbad
              · exact Or.inl ⟨hω, hbad⟩)
      _ ≤ Probability.eventProb (fun ω : Ω => E ω ∧ ¬ Bad ω) + Probability.eventProb Bad :=
            DHK.eventProb_or_le _ _
  linarith

/-- Global-good reassignment step for Claim 3.4. If each nonerroneous satisfied
generated conjunction is hit by a random global reassignment with probability at
least `p`, then some reassignment satisfies at least a `p`-multiple of the
global mass of such conjunctions, after marginalizing away the local randomness.

This is the same expectation argument as
`claim34_exists_reassignment_of_potential_fiber_lower`, but applied directly to
the global `Eq × Local` sampler rather than first extracting heavy equation
fibers. -/
theorem claim34_exists_reassignment_of_global_good_hits
    {Eq Local Reassign : Type*} [Fintype Eq] [Nonempty Eq] [Fintype Local]
    [Nonempty Local] [Fintype Reassign] [Nonempty Reassign]
    (Good : Eq → Local → Prop) (Sat : Eq → Reassign → Prop) {p : ℝ}
    (hfiber : ∀ (e : Eq) (l : Local), Good e l →
      p ≤ Probability.eventProb (fun A : Reassign => Sat e A)) :
    ∃ A : Reassign,
      p * Probability.eventProb (fun sample : Eq × Local => Good sample.1 sample.2) ≤
        Probability.eventProb (fun e : Eq => Sat e A) := by
  classical
  have hpoint :
      ∀ sample : Eq × Local,
        p * (if Good sample.1 sample.2 then (1 : ℝ) else 0)
          ≤ Probability.eventProb
            (fun A : Reassign => Good sample.1 sample.2 ∧ Sat sample.1 A) := by
    intro sample
    rcases sample with ⟨e, l⟩
    by_cases hgood : Good e l
    · have hprob :
          Probability.eventProb (fun A : Reassign => Good e l ∧ Sat e A) =
            Probability.eventProb (fun A : Reassign => Sat e A) := by
        congr 1
        funext A
        simp [hgood]
      rw [hprob]
      simp [hgood, hfiber e l hgood]
    · have hprob :
          Probability.eventProb (fun A : Reassign => Good e l ∧ Sat e A) = 0 := by
        have hfalse : (fun A : Reassign => Good e l ∧ Sat e A) =
            (fun _A : Reassign => False) := by
          funext A
          simp [hgood]
        rw [hfalse, Probability.eventProb_false]
      rw [hprob]
      simp [hgood]
  have havg_lower :
      p * Probability.eventProb (fun sample : Eq × Local => Good sample.1 sample.2) ≤
        Probability.avg
          (fun sample : Eq × Local =>
            Probability.eventProb
              (fun A : Reassign => Good sample.1 sample.2 ∧ Sat sample.1 A)) := by
    have hmul :
        Probability.avg (fun sample : Eq × Local =>
            p * (if Good sample.1 sample.2 then (1 : ℝ) else 0)) =
          p * Probability.eventProb (fun sample : Eq × Local => Good sample.1 sample.2) := by
      unfold Probability.eventProb Probability.avg
      rw [← Finset.mul_sum]
      ring
    rw [← hmul]
    exact Probability.avg_le_avg' hpoint
  have hprod :
      Probability.eventProb (fun sample : (Eq × Local) × Reassign =>
          Good sample.1.1 sample.1.2 ∧ Sat sample.1.1 sample.2) =
        Probability.avg
          (fun sample : Eq × Local =>
            Probability.eventProb
              (fun A : Reassign => Good sample.1 sample.2 ∧ Sat sample.1 A)) := by
    rw [Probability.eventProb_prod_eq_avg_right]
  have hflip :
      Probability.eventProb (fun sample : (Eq × Local) × Reassign =>
          Good sample.1.1 sample.1.2 ∧ Sat sample.1.1 sample.2) =
        Probability.avg
          (fun A : Reassign =>
            Probability.eventProb
              (fun sample : Eq × Local => Good sample.1 sample.2 ∧ Sat sample.1 A)) := by
    rw [Probability.eventProb_prod_eq_avg_left]
  have havg_reassign :
      p * Probability.eventProb (fun sample : Eq × Local => Good sample.1 sample.2) ≤
        Probability.avg
          (fun A : Reassign =>
            Probability.eventProb
              (fun sample : Eq × Local => Good sample.1 sample.2 ∧ Sat sample.1 A)) := by
    rw [← hflip, hprod]
    exact havg_lower
  obtain ⟨A, hA⟩ :
      ∃ A : Reassign,
        p * Probability.eventProb (fun sample : Eq × Local => Good sample.1 sample.2) ≤
          Probability.eventProb
            (fun sample : Eq × Local => Good sample.1 sample.2 ∧ Sat sample.1 A) := by
    by_contra hnone
    push Not at hnone
    have hupper :
        Probability.avg
            (fun A : Reassign =>
              Probability.eventProb
                (fun sample : Eq × Local => Good sample.1 sample.2 ∧ Sat sample.1 A))
          < p * Probability.eventProb (fun sample : Eq × Local => Good sample.1 sample.2) := by
      have hpoint_lt :
          ∀ A : Reassign,
            Probability.eventProb
                (fun sample : Eq × Local => Good sample.1 sample.2 ∧ Sat sample.1 A)
              < p * Probability.eventProb (fun sample : Eq × Local => Good sample.1 sample.2) :=
        hnone
      unfold Probability.avg
      have hsum_lt :
          (∑ A : Reassign,
              Probability.eventProb
                (fun sample : Eq × Local => Good sample.1 sample.2 ∧ Sat sample.1 A))
            <
          ∑ _A : Reassign,
            p * Probability.eventProb (fun sample : Eq × Local => Good sample.1 sample.2) :=
        Finset.sum_lt_sum
          (fun A _hA => le_of_lt (hpoint_lt A))
          (by
            obtain ⟨A⟩ := (inferInstance : Nonempty Reassign)
            exact ⟨A, Finset.mem_univ A, hpoint_lt A⟩)
      have hcard_pos : (0 : ℝ) < Fintype.card Reassign := by
        exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Reassign)
      have hdiv := div_lt_div_of_pos_right hsum_lt hcard_pos
      simpa [Finset.sum_const, nsmul_eq_mul] using hdiv
    exact not_lt_of_ge havg_reassign hupper
  refine ⟨A, ?_⟩
  calc
    p * Probability.eventProb (fun sample : Eq × Local => Good sample.1 sample.2)
        ≤ Probability.eventProb
            (fun sample : Eq × Local => Good sample.1 sample.2 ∧ Sat sample.1 A) := hA
    _ ≤ Probability.eventProb (fun sample : Eq × Local => Sat sample.1 A) :=
        Probability.eventProb_mono (fun sample hsample => hsample.2)
    _ = Probability.eventProb (fun e : Eq => Sat e A) :=
        DHK.eventProb_fst (fun e : Eq => Sat e A)

/-- Claim 3.4 expectation step from an aggregate erroneous-reader bound. If the
plugged sampler accepts with probability `> γ`, the erroneous-reader event has
global mass at most `ε`, and each satisfied nonerroneous sample is hit by a
random global reassignment with probability at least `p`, then some reassignment
satisfies more than `p * (γ - ε)` of the original equations. -/
theorem claim34_exists_reassignment_of_global_acceptance_from_global_error
    {Eq Local Reassign : Type*} [Fintype Eq] [Nonempty Eq] [Fintype Local]
    [Nonempty Local] [Fintype Reassign] [Nonempty Reassign]
    (LocalSat Err : Eq → Local → Prop) (Sat : Eq → Reassign → Prop)
    {ε γ p : ℝ} (hp_pos : 0 < p)
    (hErr :
      Probability.eventProb (fun sample : Eq × Local => Err sample.1 sample.2) ≤ ε)
    (hacc :
      γ < Probability.eventProb (fun sample : Eq × Local => LocalSat sample.1 sample.2))
    (hfiber : ∀ (e : Eq) (l : Local), LocalSat e l → ¬ Err e l →
      p ≤ Probability.eventProb (fun A : Reassign => Sat e A)) :
    ∃ A : Reassign,
      p * (γ - ε) < Probability.eventProb (fun e : Eq => Sat e A) := by
  classical
  let Good : Eq → Local → Prop := fun e l => LocalSat e l ∧ ¬ Err e l
  have hgood :
      γ - ε <
        Probability.eventProb (fun sample : Eq × Local => Good sample.1 sample.2) :=
    eventProb_and_not_gt_sub_of_gt_of_eventProb_le
      (fun sample : Eq × Local => LocalSat sample.1 sample.2)
      (fun sample : Eq × Local => Err sample.1 sample.2) hacc hErr
  obtain ⟨A, hA⟩ :=
    claim34_exists_reassignment_of_global_good_hits Good Sat
      (fun e l hgood => hfiber e l hgood.1 hgood.2)
  refine ⟨A, ?_⟩
  have hmul :
      p * (γ - ε) <
        p * Probability.eventProb (fun sample : Eq × Local => Good sample.1 sample.2) :=
    mul_lt_mul_of_pos_left hgood hp_pos
  exact lt_of_lt_of_le hmul hA

/-- Bounded-list tuple sampling for Claim 3.4. If an equation has one satisfying
tuple of choices from a finite list whose size is at most `M`, then a uniformly
random tuple from that list satisfies the equation with probability at least
`(M ^ k)⁻¹`, where `k` is the tuple arity. This is the finite counting core of
the proof of Claim 3.4 after Proposition 3.5 bounds each permissible list by
`O(ρ⁻¹)`. -/
theorem claim34_tuple_sat_probability_lower_of_witness
    {Slot Choice : Type*} [Fintype Slot] [Fintype Choice] [Nonempty Choice]
    [DecidableEq Slot] [DecidableEq Choice] (Sat : (Slot → Choice) → Prop) {M : ℝ}
    (hcard : (Fintype.card Choice : ℝ) ≤ M)
    (hwitness : ∃ tuple : Slot → Choice, Sat tuple) :
    (M ^ Fintype.card Slot)⁻¹ ≤ Probability.eventProb Sat := by
  classical
  obtain ⟨tuple, htuple⟩ := hwitness
  have hsingle :
      Probability.eventProb (fun tuple' : Slot → Choice => tuple' = tuple) =
        ((Fintype.card (Slot → Choice) : ℝ))⁻¹ := by
    rw [DHK.eventProb_eq_card_filter_div]
    have hfilter :
        (Finset.univ.filter (fun tuple' : Slot → Choice => tuple' = tuple)) =
          ({tuple} : Finset (Slot → Choice)) := by
      apply Finset.ext
      intro tuple'
      simp
    rw [hfilter, Finset.card_singleton, Nat.cast_one, one_div]
  have htarget :
      ((Fintype.card (Slot → Choice) : ℝ))⁻¹ ≤ Probability.eventProb Sat := by
    rw [← hsingle]
    exact Probability.eventProb_mono (fun tuple' h => by rw [h]; exact htuple)
  have hcard_fun :
      (Fintype.card (Slot → Choice) : ℝ) =
        (Fintype.card Choice : ℝ) ^ Fintype.card Slot := by
    rw [Fintype.card_fun]
    norm_num
  rw [hcard_fun] at htarget
  have hchoice_nonneg : 0 ≤ (Fintype.card Choice : ℝ) := by positivity
  have hchoice_pos : 0 < (Fintype.card Choice : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Choice)
  have hpow_le :
      (Fintype.card Choice : ℝ) ^ Fintype.card Slot ≤
        M ^ Fintype.card Slot :=
    pow_le_pow_left₀ hchoice_nonneg hcard (Fintype.card Slot)
  have hchoice_pow_pos :
      0 < (Fintype.card Choice : ℝ) ^ Fintype.card Slot :=
    pow_pos hchoice_pos (Fintype.card Slot)
  have hinv :
      (M ^ Fintype.card Slot)⁻¹ ≤
        ((Fintype.card Choice : ℝ) ^ Fintype.card Slot)⁻¹ := by
    simpa [one_div] using one_div_le_one_div_of_le hchoice_pow_pos hpow_le
  exact hinv.trans htarget

/-- Exact probability that a random global domain-reassignment agrees with a
fixed target on a finite touched-domain set. This is the sampler marginal used
in the proof of DFKRS Claim 3.4: repeated reader slots from the same domain
cost only one random choice, so the exponent is the number of *distinct*
touched domains. -/
theorem claim34_domain_assignment_touched_probability_eq
    {Dom Choice : Type*} [Fintype Dom] [DecidableEq Dom] [Fintype Choice]
    [Nonempty Choice] [DecidableEq Choice] (S : Finset Dom) (target : Dom → Choice) :
    Probability.eventProb (fun A : Dom → Choice => ∀ d ∈ S, A d = target d) =
      ((Fintype.card Choice : ℝ) ^ S.card)⁻¹ := by
  classical
  let sets : Dom → Finset Choice := fun d =>
    if d ∈ S then {target d} else Finset.univ
  rw [DHK.eventProb_eq_card_filter_div]
  have hfilter :
      (Finset.univ.filter (fun A : Dom → Choice => ∀ d ∈ S, A d = target d)) =
        Fintype.piFinset sets := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hA d
      by_cases hd : d ∈ S
      · simp [sets, hd, hA d hd]
      · simp [sets, hd]
    · intro hA d hd
      have hdmem := hA d
      simpa [sets, hd] using hdmem
  rw [hfilter, Fintype.card_piFinset]
  have hprod_sets :
      (∏ d : Dom, (sets d).card) =
        Fintype.card Choice ^ (Fintype.card Dom - S.card) := by
    classical
    have hsplit :
        (∏ d : Dom, (sets d).card) =
          (∏ d ∈ S, (sets d).card) * (∏ d ∈ Sᶜ, (sets d).card) := by
      rw [← Finset.prod_union]
      · congr
        ext d
        simp
      · rw [Finset.disjoint_left]
        intro d hdS hdSc
        exact (Finset.mem_compl.mp hdSc) hdS
    rw [hsplit]
    have hS : ∏ d ∈ S, (sets d).card = 1 := by
      apply Finset.prod_eq_one
      intro d hd
      simp [sets, hd]
    have hSc : ∏ d ∈ Sᶜ, (sets d).card =
        Fintype.card Choice ^ (Fintype.card Dom - S.card) := by
      have hSc_eq :
          (∏ d ∈ Sᶜ, (sets d).card) =
            ∏ _d ∈ Sᶜ, Fintype.card Choice := by
        apply Finset.prod_congr rfl
        intro d hd
        have hdS : d ∉ S := Finset.mem_compl.mp hd
        simp [sets, hdS]
      rw [hSc_eq, Finset.prod_const, Finset.card_compl]
    rw [hS, one_mul, hSc]
  rw [hprod_sets, Fintype.card_fun]
  have hchoice_pos : (0 : ℝ) < Fintype.card Choice := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Choice)
  have hS_card_le : S.card ≤ Fintype.card Dom := by
    simpa using S.card_le_univ
  have hcard_eq : Fintype.card Dom = (Fintype.card Dom - S.card) + S.card := by
    omega
  rw [hcard_eq, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  field_simp [ne_of_gt hchoice_pos, pow_ne_zero S.card (ne_of_gt hchoice_pos),
    pow_ne_zero (Fintype.card Dom - S.card) (ne_of_gt hchoice_pos)]
  have hsub_exp :
      Fintype.card Dom - S.card + S.card - S.card =
        Fintype.card Dom - S.card := by
    omega
  rw [hsub_exp, Nat.cast_pow]

/-- Bounded-list lower bound for the Claim 3.4 global reassignment
sampler. If an equation touches at most `k` distinct domains and each domain's
permissible list has size at most `M`, then hitting a prescribed satisfying
choice on all touched domains has probability at least `(M^k)⁻¹`. -/
theorem claim34_domain_assignment_touched_probability_lower
    {Dom Choice : Type*} [Fintype Dom] [DecidableEq Dom] [Fintype Choice]
    [Nonempty Choice] [DecidableEq Choice] (S : Finset Dom) (target : Dom → Choice)
    {M : ℝ} {k : ℕ} (hcard : (Fintype.card Choice : ℝ) ≤ M) (hS : S.card ≤ k) :
    (M ^ k)⁻¹ ≤
      Probability.eventProb (fun A : Dom → Choice => ∀ d ∈ S, A d = target d) := by
  classical
  rw [claim34_domain_assignment_touched_probability_eq S target]
  have hchoice_pos : (0 : ℝ) < Fintype.card Choice := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Choice)
  have hchoice_nonneg : 0 ≤ (Fintype.card Choice : ℝ) := le_of_lt hchoice_pos
  have hone_card : (1 : ℝ) ≤ Fintype.card Choice := by
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card Choice))
  have hM_one : (1 : ℝ) ≤ M := hone_card.trans hcard
  have hpow_card_M :
      (Fintype.card Choice : ℝ) ^ S.card ≤ M ^ S.card :=
    pow_le_pow_left₀ hchoice_nonneg hcard S.card
  have hpow_M :
      M ^ S.card ≤ M ^ k :=
    pow_le_pow_right₀ hM_one hS
  have hpow_le :
      (Fintype.card Choice : ℝ) ^ S.card ≤ M ^ k :=
    hpow_card_M.trans hpow_M
  have hpow_pos : 0 < (Fintype.card Choice : ℝ) ^ S.card :=
    pow_pos hchoice_pos S.card
  simpa [one_div] using one_div_le_one_div_of_le hpow_pos hpow_le

/-- Claim 3.4 reassignment conclusion from explicit touched-domain witnesses.
This is the final finite step of the paper's proof: every potential equation
has one satisfying choice of permissible LDFs on at most `k` distinct domains;
randomly reassigning each domain from a list of size at most `M` hits that
witness with probability at least `(M^k)⁻¹`, so some global reassignment
satisfies a corresponding fraction of the original equations. -/
theorem claim34_exists_reassignment_of_global_acceptance_from_touched_targets
    {Eq Local Dom Choice : Type*} [Fintype Eq] [Nonempty Eq] [Fintype Local]
    [Fintype Dom] [DecidableEq Dom] [Fintype Choice] [Nonempty Choice]
    [DecidableEq Choice]
    (LocalSat : Eq → Local → Prop) (Sat : Eq → (Dom → Choice) → Prop)
    (Touched : Eq → Finset Dom) (target : Eq → Dom → Choice)
    {η γ M : ℝ} {k : ℕ} (hη_nonneg : 0 ≤ η)
    (hcard : (Fintype.card Choice : ℝ) ≤ M)
    (hTouched : ∀ e : Eq, (Touched e).card ≤ k)
    (hhit : ∀ (e : Eq) (A : Dom → Choice),
      (∀ d ∈ Touched e, A d = target e d) → Sat e A)
    (hacc : γ < Probability.eventProb (fun sample : Eq × Local => LocalSat sample.1 sample.2)) :
    ∃ A : Dom → Choice,
      (M ^ k)⁻¹ * (γ - η) < Probability.eventProb (fun e : Eq => Sat e A) := by
  classical
  have hchoice_pos : (0 : ℝ) < Fintype.card Choice := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Choice)
  have hone_card : (1 : ℝ) ≤ Fintype.card Choice := by
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card Choice))
  have hM_one : (1 : ℝ) ≤ M := hone_card.trans hcard
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_one
  have hp_pos : 0 < (M ^ k)⁻¹ := inv_pos.mpr (pow_pos hM_pos k)
  refine claim34_exists_reassignment_of_global_acceptance
    LocalSat Sat hη_nonneg hp_pos hacc ?_
  intro e _hpot
  have hlower :=
    claim34_domain_assignment_touched_probability_lower
      (S := Touched e) (target := target e) (M := M) (k := k)
      hcard (hTouched e)
  exact hlower.trans (Probability.eventProb_mono (fun A hA => hhit e A hA))

/-- Claim 3.4 finite core with the reader-error union bound included. If every
reader slot in every equation fiber is erroneous on at most an `ε` fraction of
local samples, then a plugged-system acceptance rate above `γ` yields a global
domain reassignment satisfying more than
`(M^k)⁻¹ · (γ - |Slot| ε)` of the original equations, provided each potential
fiber's non-erroneous accepting sample determines a satisfying target choice on
the domains touched by that equation. This is the paper's proof of Claim 3.4 before
the asymptotic parameter choice. -/
theorem claim34_exists_reassignment_of_global_acceptance_from_local_errors
    {Eq Local Slot Dom Choice : Type*} [Fintype Eq] [Nonempty Eq]
    [Fintype Local] [Nonempty Local] [Fintype Slot] [Fintype Dom]
    [DecidableEq Dom] [Fintype Choice] [Nonempty Choice] [DecidableEq Choice]
    (LocalSat : Eq → Local → Prop) (Err : Eq → Slot → Local → Prop)
    (Sat : Eq → (Dom → Choice) → Prop)
    (Touched : Eq → Finset Dom) (targetOfLocal : Eq → Local → Dom → Choice)
    {ε γ M : ℝ} {k : ℕ} (hε_nonneg : 0 ≤ ε)
    (hErr : ∀ (e : Eq) (j : Slot), Probability.eventProb (fun l : Local => Err e j l) ≤ ε)
    (hcard : (Fintype.card Choice : ℝ) ≤ M)
    (hTouched : ∀ e : Eq, (Touched e).card ≤ k)
    (hhit : ∀ (e : Eq) (l : Local) (A : Dom → Choice),
      LocalSat e l → (∀ j : Slot, ¬ Err e j l) →
        (∀ d ∈ Touched e, A d = targetOfLocal e l d) → Sat e A)
    (hacc : γ < Probability.eventProb (fun sample : Eq × Local => LocalSat sample.1 sample.2)) :
    ∃ A : Dom → Choice,
      (M ^ k)⁻¹ * (γ - (Fintype.card Slot : ℝ) * ε) <
        Probability.eventProb (fun e : Eq => Sat e A) := by
  classical
  have hη_nonneg : 0 ≤ (Fintype.card Slot : ℝ) * ε := by
    exact mul_nonneg (by positivity) hε_nonneg
  have hchoice_pos : (0 : ℝ) < Fintype.card Choice := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Choice)
  have hone_card : (1 : ℝ) ≤ Fintype.card Choice := by
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card Choice))
  have hM_one : (1 : ℝ) ≤ M := hone_card.trans hcard
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_one
  have hp_pos : 0 < (M ^ k)⁻¹ := inv_pos.mpr (pow_pos hM_pos k)
  refine claim34_exists_reassignment_of_global_acceptance
    LocalSat Sat hη_nonneg hp_pos hacc ?_
  intro e hpotential
  obtain ⟨l, hsat, hgood⟩ :=
    claim34_exists_nonerroneous_local_of_potential
      (LocalSat e) (Err e) hpotential (hErr e)
  have hlower :=
    claim34_domain_assignment_touched_probability_lower
      (S := Touched e) (target := targetOfLocal e l) (M := M) (k := k)
      hcard (hTouched e)
  exact hlower.trans
    (Probability.eventProb_mono (fun A hA => hhit e l A hsat hgood hA))

/-- Claim 3.4 finite soundness core, contrapositive form. If every global
domain reassignment satisfies at most `σ` of the baseline equations, and the
Claim-3.4 random-reassignment lower bound from a plugged acceptance `> γ` would
exceed `σ`, then the plugged system's acceptance is at most `γ`. This is the
aggregate direction used at the end of the proof of Claim 3.4 before choosing the paper's
asymptotic constants. -/
theorem claim34_global_acceptance_le_of_local_errors
    {Eq Local Slot Dom Choice : Type*} [Fintype Eq] [Nonempty Eq]
    [Fintype Local] [Nonempty Local] [Fintype Slot] [Fintype Dom]
    [DecidableEq Dom] [Fintype Choice] [Nonempty Choice] [DecidableEq Choice]
    (LocalSat : Eq → Local → Prop) (Err : Eq → Slot → Local → Prop)
    (Sat : Eq → (Dom → Choice) → Prop)
    (Touched : Eq → Finset Dom) (targetOfLocal : Eq → Local → Dom → Choice)
    {σ ε γ M : ℝ} {k : ℕ} (hε_nonneg : 0 ≤ ε)
    (hErr : ∀ (e : Eq) (j : Slot), Probability.eventProb (fun l : Local => Err e j l) ≤ ε)
    (hcard : (Fintype.card Choice : ℝ) ≤ M)
    (hTouched : ∀ e : Eq, (Touched e).card ≤ k)
    (hhit : ∀ (e : Eq) (l : Local) (A : Dom → Choice),
      LocalSat e l → (∀ j : Slot, ¬ Err e j l) →
        (∀ d ∈ Touched e, A d = targetOfLocal e l d) → Sat e A)
    (hbaseline : ∀ A : Dom → Choice, Probability.eventProb (fun e : Eq => Sat e A) ≤ σ)
    (hthreshold : σ ≤ (M ^ k)⁻¹ * (γ - (Fintype.card Slot : ℝ) * ε)) :
    Probability.eventProb (fun sample : Eq × Local => LocalSat sample.1 sample.2) ≤ γ := by
  classical
  by_contra hnot
  have hacc : γ < Probability.eventProb (fun sample : Eq × Local => LocalSat sample.1 sample.2) :=
    not_le.mp hnot
  obtain ⟨A, hA⟩ :=
    claim34_exists_reassignment_of_global_acceptance_from_local_errors
      LocalSat Err Sat Touched targetOfLocal hε_nonneg hErr hcard hTouched hhit hacc
  have hle :
      Probability.eventProb (fun e : Eq => Sat e A) ≤
        (M ^ k)⁻¹ * (γ - (Fintype.card Slot : ℝ) * ε) :=
    (hbaseline A).trans hthreshold
  exact not_lt_of_ge hle hA

/-- The DFKRS Proposition 5.4 fiber-counting inequality. If an event over a
uniform product sampler has probability at least `γ - τ²`, then at least a
`γ - 2τ` fraction of first-coordinate fibers have conditional event probability
at least `τ`. Instantiating `τ = |F|^{-1/2}` gives the line in the proof of
Proposition 5.4. -/
theorem prop54_many_heavy_fibers_of_product_acceptance
    {A B : Type*} [Fintype A] [Nonempty A] [Fintype B]
    (E : A → B → Prop) {γ τ : ℝ} (hτ_pos : 0 < τ) (hτ_lt_one : τ < 1)
    (hprod : γ - τ ^ 2 ≤ Probability.eventProb (fun p : A × B => E p.1 p.2)) :
    γ - 2 * τ ≤
      Probability.eventProb (fun a : A => τ ≤ Probability.eventProb (fun b : B => E a b)) := by
  classical
  have hprod_avg :
      γ - τ ^ 2 ≤ Probability.avg (fun a : A => Probability.eventProb (fun b : B => E a b)) := by
    rw [Probability.eventProb_prod_eq_avg_right] at hprod
    exact hprod
  have hfiber_le_one : ∀ a : A, Probability.eventProb (fun b : B => E a b) ≤ 1 := by
    intro a
    exact Probability.eventProb_le_one _
  have havg_upper :
      Probability.avg (fun a : A => Probability.eventProb (fun b : B => E a b))
        ≤ Probability.eventProb (fun a : A => τ ≤ Probability.eventProb (fun b : B => E a b)) + τ :=
    avg_le_eventProb_ge_add_threshold
      (fun a : A => Probability.eventProb (fun b : B => E a b)) (le_of_lt hτ_pos) hfiber_le_one
  by_contra hnot
  have hlt_good :
      Probability.eventProb (fun a : A => τ ≤ Probability.eventProb (fun b : B => E a b))
        < γ - 2 * τ := not_le.mp hnot
  have hτ_sq_lt : τ ^ 2 < τ := by
    nlinarith [mul_lt_mul_of_pos_left hτ_lt_one hτ_pos]
  have havg_lt :
      Probability.avg (fun a : A => Probability.eventProb (fun b : B => E a b)) < γ - τ ^ 2 := by
    nlinarith [havg_upper, hlt_good, hτ_sq_lt]
  exact not_lt_of_ge hprod_avg havg_lt

/-- The field-cardinality specialization of
`prop54_many_heavy_fibers_of_product_acceptance`: from product acceptance
`γ - 1/|F|`, at least a `γ - 2 sqrt(1/|F|)` fraction of fibers have conditional
acceptance at least `sqrt(1/|F|)`. This is the exact numerical step in the
soundness proof of DFKRS Proposition 5.4. -/
theorem prop54_many_card_sqrt_heavy_fibers_of_product_acceptance
    {F A B : Type*} [Fintype F] [Fintype A] [Nonempty A] [Fintype B]
    (E : A → B → Prop) {γ : ℝ} (hFcard : 2 ≤ Fintype.card F)
    (hprod :
      γ - 1 / (Fintype.card F : ℝ) ≤ Probability.eventProb (fun p : A × B => E p.1 p.2)) :
    γ - 2 * Real.sqrt (1 / (Fintype.card F : ℝ)) ≤
      Probability.eventProb
        (fun a : A => Real.sqrt (1 / (Fintype.card F : ℝ)) ≤
          Probability.eventProb (fun b : B => E a b)) := by
  classical
  have hFcard_pos_nat : 0 < Fintype.card F := by
    exact lt_of_lt_of_le (by norm_num) hFcard
  have hFcard_pos : (0 : ℝ) < Fintype.card F := by
    exact_mod_cast hFcard_pos_nat
  have hFcard_gt_one : (1 : ℝ) < Fintype.card F := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hFcard)
  have hfrac_pos : 0 < 1 / (Fintype.card F : ℝ) := one_div_pos.mpr hFcard_pos
  have hfrac_nonneg : 0 ≤ 1 / (Fintype.card F : ℝ) := le_of_lt hfrac_pos
  have hfrac_lt_one : 1 / (Fintype.card F : ℝ) < 1 := by
    rw [div_lt_iff₀ hFcard_pos]
    nlinarith
  have hτ_pos : 0 < Real.sqrt (1 / (Fintype.card F : ℝ)) :=
    Real.sqrt_pos.mpr hfrac_pos
  have hτ_lt_one : Real.sqrt (1 / (Fintype.card F : ℝ)) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    simpa using hfrac_lt_one
  have hτ_sq :
      Real.sqrt (1 / (Fintype.card F : ℝ)) ^ 2 = 1 / (Fintype.card F : ℝ) :=
    Real.sq_sqrt hfrac_nonneg
  have hprod' :
      γ - Real.sqrt (1 / (Fintype.card F : ℝ)) ^ 2 ≤
        Probability.eventProb (fun p : A × B => E p.1 p.2) := by
    rwa [hτ_sq]
  exact prop54_many_heavy_fibers_of_product_acceptance E hτ_pos hτ_lt_one hprod'

/-- The full finite-probability soundness transport in DFKRS Proposition 5.4.
If a product-indexed conjunction system has acceptance at least `γ - τ²`, and
the representation procedure's restriction property says that every fiber with
conditional acceptance at least `τ` satisfies the originating equation, then the
originating equation system has satisfied fraction at least `γ - 2τ`. -/
theorem prop54_restriction_transport_of_product_acceptance
    {A B : Type*} [Fintype A] [Nonempty A] [Fintype B]
    (E : A → B → Prop) (Sat : A → Prop) {γ τ : ℝ}
    (hτ_pos : 0 < τ) (hτ_lt_one : τ < 1)
    (hprod : γ - τ ^ 2 ≤ Probability.eventProb (fun p : A × B => E p.1 p.2))
    (hrestrict : ∀ a : A, τ ≤ Probability.eventProb (fun b : B => E a b) → Sat a) :
    γ - 2 * τ ≤ Probability.eventProb Sat := by
  have hheavy :=
    prop54_many_heavy_fibers_of_product_acceptance E hτ_pos hτ_lt_one hprod
  have hmono :
      Probability.eventProb (fun a : A => τ ≤ Probability.eventProb (fun b : B => E a b))
        ≤ Probability.eventProb Sat :=
    Probability.eventProb_mono (fun a ha => hrestrict a ha)
  exact hheavy.trans hmono

/-- The field-cardinality specialization of the Proposition 5.4 restriction
transport. This is the paper's soundness bookkeeping after invoking
Proposition 3.7 in reverse: product/conjunction acceptance `γ - 1/|F|` plus the
restriction property at threshold `sqrt(1/|F|)` yields original acceptance
`γ - 2 sqrt(1/|F|)`. -/
theorem prop54_card_sqrt_restriction_transport_of_product_acceptance
    {F A B : Type*} [Fintype F] [Fintype A] [Nonempty A] [Fintype B]
    (E : A → B → Prop) (Sat : A → Prop) {γ : ℝ} (hFcard : 2 ≤ Fintype.card F)
    (hprod :
      γ - 1 / (Fintype.card F : ℝ) ≤ Probability.eventProb (fun p : A × B => E p.1 p.2))
    (hrestrict : ∀ a : A,
      Real.sqrt (1 / (Fintype.card F : ℝ)) ≤ Probability.eventProb (fun b : B => E a b) →
        Sat a) :
    γ - 2 * Real.sqrt (1 / (Fintype.card F : ℝ)) ≤ Probability.eventProb Sat := by
  have hheavy :=
    prop54_many_card_sqrt_heavy_fibers_of_product_acceptance E hFcard hprod
  have hmono :
      Probability.eventProb
          (fun a : A => Real.sqrt (1 / (Fintype.card F : ℝ)) ≤
            Probability.eventProb (fun b : B => E a b))
        ≤ Probability.eventProb Sat :=
    Probability.eventProb_mono (fun a ha => hrestrict a ha)
  exact hheavy.trans hmono

/-- Direct soundness form of DFKRS Proposition 5.4: under the restriction
property at threshold `τ`, the product-indexed conjunction acceptance is at
most the originating equation-system acceptance plus the exact loss
`2τ - τ²`. -/
theorem prop54_product_acceptance_le_sat_add_loss
    {A B : Type*} [Fintype A] [Nonempty A] [Fintype B]
    (E : A → B → Prop) (Sat : A → Prop) {τ : ℝ}
    (hτ_pos : 0 < τ) (hτ_lt_one : τ < 1)
    (hrestrict : ∀ a : A, τ ≤ Probability.eventProb (fun b : B => E a b) → Sat a) :
    Probability.eventProb (fun p : A × B => E p.1 p.2) ≤ Probability.eventProb Sat + 2 * τ - τ ^ 2 := by
  let γ : ℝ := Probability.eventProb (fun p : A × B => E p.1 p.2) + τ ^ 2
  have hprod :
      γ - τ ^ 2 ≤ Probability.eventProb (fun p : A × B => E p.1 p.2) := by
    dsimp [γ]
    ring_nf
    exact le_rfl
  have htransport :=
    prop54_restriction_transport_of_product_acceptance
      E Sat hτ_pos hτ_lt_one hprod hrestrict
  dsimp [γ] at htransport
  nlinarith

/-- Field-cardinality soundness form of DFKRS Proposition 5.4. If the
representation-procedure restriction property holds at threshold
`sqrt(1/|F|)`, then the product/conjunction system accepts with probability at
most the originating equation-system acceptance plus
`2 sqrt(1/|F|) - 1/|F|`. -/
theorem prop54_card_sqrt_product_acceptance_le_sat_add_loss
    {F A B : Type*} [Fintype F] [Fintype A] [Nonempty A] [Fintype B]
    (E : A → B → Prop) (Sat : A → Prop) (hFcard : 2 ≤ Fintype.card F)
    (hrestrict : ∀ a : A,
      Real.sqrt (1 / (Fintype.card F : ℝ)) ≤ Probability.eventProb (fun b : B => E a b) →
        Sat a) :
    Probability.eventProb (fun p : A × B => E p.1 p.2)
      ≤ Probability.eventProb Sat + 2 * Real.sqrt (1 / (Fintype.card F : ℝ))
        - 1 / (Fintype.card F : ℝ) := by
  let γ : ℝ :=
    Probability.eventProb (fun p : A × B => E p.1 p.2) + 1 / (Fintype.card F : ℝ)
  have hprod :
      γ - 1 / (Fintype.card F : ℝ) ≤
        Probability.eventProb (fun p : A × B => E p.1 p.2) := by
    dsimp [γ]
    ring_nf
    exact le_rfl
  have htransport :=
    prop54_card_sqrt_restriction_transport_of_product_acceptance
      (F := F) E Sat hFcard hprod hrestrict
  dsimp [γ] at htransport
  nlinarith

/-- Bounded-soundness corollary of the field-cardinality Proposition 5.4
transport. If the originating equation system is `σ`-satisfiable, then the
product/conjunction system is at most
`σ + 2 sqrt(1/|F|) - 1/|F|` satisfiable under the restriction property. -/
theorem prop54_card_sqrt_product_acceptance_le_of_sat_bound
    {F A B : Type*} [Fintype F] [Fintype A] [Nonempty A] [Fintype B]
    (E : A → B → Prop) (Sat : A → Prop) {σ : ℝ} (hFcard : 2 ≤ Fintype.card F)
    (hrestrict : ∀ a : A,
      Real.sqrt (1 / (Fintype.card F : ℝ)) ≤ Probability.eventProb (fun b : B => E a b) →
        Sat a)
    (hSat : Probability.eventProb Sat ≤ σ) :
    Probability.eventProb (fun p : A × B => E p.1 p.2)
      ≤ σ + 2 * Real.sqrt (1 / (Fintype.card F : ℝ))
        - 1 / (Fintype.card F : ℝ) := by
  have h :=
    prop54_card_sqrt_product_acceptance_le_sat_add_loss E Sat hFcard hrestrict
  nlinarith

end Prop54FiberAveraging

/-! ### Claim 3.4 (plugging in the CR LDF-reader)

DFKRS §3.2. The CR LDF-reader `T` (a `TupleReader D Rand k`, the §4 output
`cr.output.crRound.T`) is plugged into the sum-check'd system `Ψ_sc`: each domain
variable of `Ψ_sc` is replaced by the reader's evaluator outputs, and each reader
randomness `ω` becomes one equation `Eψ(ω)` = "the local-test `accepts` ∧ the
substituted `ψ'` holds". The resulting system `Ψ_sc'` has:

* VARIABLES = the LDF table (a candidate reader/representation table). We model this as
  `CoreIdx := (Fin D.dim → F)` (one core variable per representation point) and
  `ActIdx := Empty`, so an `Assignment` is *exactly* a `D.Assignment` (its `core` field
  is `(Fin D.dim → F) → F = D.Assignment`).
* EQUATIONS = `EqIdx := Rand` (one per reader randomness `ω`); `evalEq ω · core = 0`
  iff `T.accepts ω core ∧ ψ' ω core` (the `Eψ` conjunction, `0` = satisfied).

The satFrac↔acceptance identity (`claim34System_satFrac_eq`) shows `satFrac` of a table
equals the reader's acceptance probability `eventProb (accepts ∧ ψ')`. The soundness
(`claim34System_soundness`) derives `satFrac ≤ ε` from the reader's
`TupleReader.isSound ρ ε` (the `isErroneous` bound), under the
sum-check hypothesis `hNoPerm` ("when `Ψ_sc` is `2/|F|`-far, no `ρ`-permissible LDF matches
the evaluators"): `accepts ∧ ψ'` then implies `isErroneous`, and `eventProb` is monotone. -/

section Claim34Genuine

variable [Field F] [Fintype F] [DecidableEq F]

/-- **The plugged-in system `Ψ_sc'`** (DFKRS §3.2). Built from the CR
`TupleReader T` on a domain `D` with randomness `Rand`, and the substituted-equation
predicate `ψ' : Rand → D.Assignment → Prop` (the copy of `Ψ_sc`'s equation with its
domain variables replaced by the reader's evaluator outputs). Variables are the LDF
table (`CoreIdx = (Fin D.dim → F)`, `ActIdx = Empty`); one equation per randomness
`ω : Rand`, satisfied (`evalEq = 0`) iff the reader accepts AND `ψ'` holds. -/
def claim34System {D : Domain F} {Rand : Type} {k : ℕ}
    (T : TupleReader D Rand k) (ψ' : Rand → D.Assignment → Prop) :
    RestrictedEqSystem F where
  ActIdx := Empty
  activeDomain := fun e => Empty.elim e
  CoreIdx := (Fin D.dim → F)
  EqIdx := Rand
  evalEq := fun ω _active core => by
    classical
    exact if T.accepts ω core ∧ ψ' ω core then (0 : F) else 1
  activeDep := fun _ => 0
  coreDep := fun _ => k

instance claim34System_eqIdxFintype {D : Domain F} {Rand : Type} [Fintype Rand]
    {k : ℕ} (T : TupleReader D Rand k) (ψ' : Rand → D.Assignment → Prop) :
    Fintype (claim34System T ψ').EqIdx :=
  inferInstanceAs (Fintype Rand)

omit [Fintype F] in
/-- The `core` of an assignment to `claim34System` is *exactly* a `D.Assignment`
(the candidate reader table): `CoreIdx = (Fin D.dim → F)`, so `core : (Fin D.dim → F) → F`. -/
@[simp] theorem claim34System_evalEq_eq_zero_iff {D : Domain F} {Rand : Type} {k : ℕ}
    (T : TupleReader D Rand k) (ψ' : Rand → D.Assignment → Prop)
    (ω : Rand) (a : (claim34System T ψ').Assignment) :
    (claim34System T ψ').evalEq ω a.active a.core = 0 ↔
      (T.accepts ω a.core ∧ ψ' ω a.core) := by
  classical
  show (if T.accepts ω a.core ∧ ψ' ω a.core then (0 : F) else 1) = 0 ↔ _
  by_cases h : T.accepts ω a.core ∧ ψ' ω a.core
  · simp [h]
  · simp [h]

omit [Fintype F] in
/-- **The satFrac↔acceptance identity (DFKRS §3.2).** For any candidate table `a`, the
satisfied fraction of `Ψ_sc'` equals the reader's acceptance probability
`eventProb (fun ω => T.accepts ω a.core ∧ ψ' ω a.core)`. Both are filter-card/card
ratios over the same `Rand`. -/
theorem claim34System_satFrac_eq {D : Domain F} {Rand : Type} [Fintype Rand]
    [Nonempty Rand] {k : ℕ} (T : TupleReader D Rand k)
    (ψ' : Rand → D.Assignment → Prop) (a : (claim34System T ψ').Assignment) :
    a.satFrac = Probability.eventProb (fun ω : Rand => T.accepts ω a.core ∧ ψ' ω a.core) := by
  classical
  unfold RestrictedEqSystem.Assignment.satFrac
  have hcardEq : Fintype.card (claim34System T ψ').EqIdx = Fintype.card Rand := rfl
  have hne : Fintype.card (claim34System T ψ').EqIdx ≠ 0 := by
    rw [hcardEq]; exact Fintype.card_ne_zero
  rw [dite_eq_right hne]
  rw [DHK.eventProb_eq_card_filter_div]
  rw [hcardEq]
  congr 1
  -- the two filter sets agree, by the evalEq=0 ↔ accepts∧ψ' decode
  apply congrArg (Nat.cast)
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro ω _
  exact claim34System_evalEq_eq_zero_iff T ψ' ω a

omit [Fintype F] in
/-- **Claim 3.4 soundness (RestrictedEqSystem level).** Given the reader's
`(ρ, ε)`-soundness (`T.isSound ρ ε`, the `isErroneous` bound) and the
sum-check hypothesis `hNoPerm` — "for every randomness `ω` and table, if the reader accepts
and `ψ'` holds then no `ρ`-permissible LDF matches the evaluators" (the contrapositive
of the §5 sum-check soundness under the `2/|F|`-far hypothesis) — every candidate table
`a` of `Ψ_sc'` satisfies `satFrac ≤ ε`.

The chain: `satFrac = eventProb (accepts ∧ ψ')` (`claim34System_satFrac_eq`)
`≤ eventProb (isErroneous ρ)` (monotone, via `hNoPerm`) `≤ ε` (`isSound`). -/
theorem claim34System_soundness {D : Domain F} {Rand : Type} [Fintype Rand]
    [Nonempty Rand] {k : ℕ} (T : TupleReader D Rand k)
    (ψ' : Rand → D.Assignment → Prop) (ρ ε : ℝ) (hsound : T.isSound ρ ε)
    (hNoPerm : ∀ (a : D.Assignment) (ω : Rand), T.accepts ω a → ψ' ω a →
      ∀ f : LDF F D.dim D.upperDeg, D.IsPermissible ρ a f →
        ∃ i, T.evaluator ω a i ≠ f.eval (T.xs i))
    (a : (claim34System T ψ').Assignment) :
    a.satFrac ≤ ε := by
  classical
  rw [claim34System_satFrac_eq T ψ' a]
  -- accepts ∧ ψ' ⇒ isErroneous (via hNoPerm)
  have hmono : ∀ ω : Rand,
      (T.accepts ω a.core ∧ ψ' ω a.core) → T.isErroneous ω ρ a.core := by
    intro ω ⟨hacc, hψ⟩
    exact ⟨hacc, hNoPerm a.core ω hacc hψ⟩
  calc Probability.eventProb (fun ω : Rand => T.accepts ω a.core ∧ ψ' ω a.core)
      ≤ Probability.eventProb (fun ω : Rand => T.isErroneous ω ρ a.core) :=
        Probability.eventProb_mono hmono
    _ ≤ ε := hsound a.core

omit [Fintype F] in
/-- **Claim 3.4 completeness, table form.** If a candidate domain table `b`
passes every plugged-in local reader and substituted equation, then the
plugged-in system has a fully satisfying assignment. This is the generic
YES-side of DFKRS Claim 3.4: encoding/good assignments supply the table `b`,
and every generated conjunction is satisfied. -/
theorem claim34System_complete_of_forall {D : Domain F} {Rand : Type} [Fintype Rand]
    [Nonempty Rand] {k : ℕ} (T : TupleReader D Rand k)
    (ψ' : Rand → D.Assignment → Prop) (b : D.Assignment)
    (hcomplete : ∀ ω : Rand, T.accepts ω b ∧ ψ' ω b) :
    ∃ a : (claim34System T ψ').Assignment, a.satFrac = 1 := by
  classical
  let a : (claim34System T ψ').Assignment :=
    { active := fun e => Empty.elim e, core := b }
  refine ⟨a, ?_⟩
  unfold RestrictedEqSystem.Assignment.satFrac
  have hne : Fintype.card (claim34System T ψ').EqIdx ≠ 0 := by
    rw [show Fintype.card (claim34System T ψ').EqIdx = Fintype.card Rand from rfl]
    exact Fintype.card_ne_zero
  rw [dite_eq_right hne]
  have hall : ((Finset.univ : Finset (claim34System T ψ').EqIdx).filter
      (fun ω => (claim34System T ψ').evalEq ω a.active a.core = 0)) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro ω _
    exact (claim34System_evalEq_eq_zero_iff T ψ' ω a).mpr (hcomplete ω)
  rw [hall, Finset.card_univ]
  exact div_self (by exact_mod_cast hne)

omit [Fintype F] in
/-- `claim34System` is fully satisfied exactly when every reader randomness
accepts and the substituted equation holds at the assignment's table. -/
theorem claim34System_satFrac_eq_one_iff {D : Domain F} {Rand : Type} [Fintype Rand]
    [Nonempty Rand] {k : ℕ} (T : TupleReader D Rand k)
    (ψ' : Rand → D.Assignment → Prop) (a : (claim34System T ψ').Assignment) :
    a.satFrac = 1 ↔ ∀ ω : Rand, T.accepts ω a.core ∧ ψ' ω a.core := by
  classical
  constructor
  · intro hsat ω
    let : Fintype (claim34System T ψ').EqIdx := claim34System_eqIdxFintype T ψ'
    obtain ⟨_, hfull⟩ := satFrac_eq_one_elim (Sys := claim34System T ψ') a hsat
    exact (claim34System_evalEq_eq_zero_iff T ψ' ω a).mp (hfull ω)
  · intro hcomplete
    unfold RestrictedEqSystem.Assignment.satFrac
    have hne : Fintype.card (claim34System T ψ').EqIdx ≠ 0 := by
      rw [show Fintype.card (claim34System T ψ').EqIdx = Fintype.card Rand from rfl]
      exact Fintype.card_ne_zero
    rw [dite_eq_right hne]
    have hall : ((Finset.univ : Finset (claim34System T ψ').EqIdx).filter
        (fun ω => (claim34System T ψ').evalEq ω a.active a.core = 0)) = Finset.univ := by
      apply Finset.filter_true_of_mem
      intro ω _
      exact (claim34System_evalEq_eq_zero_iff T ψ' ω a).mpr (hcomplete ω)
    rw [hall, Finset.card_univ]
    exact div_self (by exact_mod_cast hne)

/-! ### Concrete representation-variable form

The semantic `claim34System` above carries the
soundness accounting. The paper's plugged system has the full
representation variables of each LDF-reader. The concrete form below is the
Claim-3.4 system for `ConcreteTupleReader`: local tests and evaluators are
linear forms over representation variables, and completeness is derived from the
reader's encoding assignment.
-/

/-- The Claim 3.4 plugged system for a concrete reader. Variables are the
reader's full representation variables, not only the original domain table. One
equation is generated for each local reader; it is satisfied exactly when the
local tests accept and the substituted equation predicate `ψ'` holds. -/
def concreteClaim34System {D : Domain F} {Rand : Type} {k : ℕ}
    (R : ConcreteTupleReader D Rand k) (ψ' : Rand → (R.Var → F) → Prop) :
    RestrictedEqSystem F where
  ActIdx := Empty
  activeDomain := fun e => Empty.elim e
  CoreIdx := R.Var
  EqIdx := Rand
  evalEq := fun ω _active core => by
    classical
    exact if R.accepts ω core ∧ ψ' ω core then (0 : F) else 1
  activeDep := fun _ => 0
  coreDep := fun ω => (R.localReaderSupport ω).card

instance concreteClaim34System_eqIdxFintype {D : Domain F} {Rand : Type}
    [Fintype Rand] {k : ℕ} (R : ConcreteTupleReader D Rand k)
    (ψ' : Rand → (R.Var → F) → Prop) :
    Fintype (concreteClaim34System R ψ').EqIdx :=
  inferInstanceAs (Fintype Rand)

omit [Fintype F] in
/-- Decoding equation satisfaction for the concrete plugged system. -/
@[simp] theorem concreteClaim34System_evalEq_eq_zero_iff {D : Domain F}
    {Rand : Type} {k : ℕ} (R : ConcreteTupleReader D Rand k)
    (ψ' : Rand → (R.Var → F) → Prop)
    (ω : Rand) (a : (concreteClaim34System R ψ').Assignment) :
    (concreteClaim34System R ψ').evalEq ω a.active a.core = 0 ↔
      (R.accepts ω a.core ∧ ψ' ω a.core) := by
  classical
  show (if R.accepts ω a.core ∧ ψ' ω a.core then (0 : F) else 1) = 0 ↔ _
  by_cases h : R.accepts ω a.core ∧ ψ' ω a.core
  · simp [h]
  · simp [h]

omit [Fintype F] in
/-- The satisfied fraction of the concrete plugged system is the probability
that the concrete local reader accepts and the substituted equation holds. -/
theorem concreteClaim34System_satFrac_eq {D : Domain F} {Rand : Type}
    [Fintype Rand] [Nonempty Rand] {k : ℕ} (R : ConcreteTupleReader D Rand k)
    (ψ' : Rand → (R.Var → F) → Prop)
    (a : (concreteClaim34System R ψ').Assignment) :
    a.satFrac = Probability.eventProb (fun ω : Rand => R.accepts ω a.core ∧ ψ' ω a.core) := by
  classical
  unfold RestrictedEqSystem.Assignment.satFrac
  have hcardEq : Fintype.card (concreteClaim34System R ψ').EqIdx = Fintype.card Rand := rfl
  have hne : Fintype.card (concreteClaim34System R ψ').EqIdx ≠ 0 := by
    rw [hcardEq]; exact Fintype.card_ne_zero
  rw [dite_eq_right hne]
  rw [DHK.eventProb_eq_card_filter_div]
  rw [hcardEq]
  congr 1
  apply congrArg (Nat.cast)
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro ω _
  exact concreteClaim34System_evalEq_eq_zero_iff R ψ' ω a

omit [Fintype F] in
/-- Claim 3.4 soundness for concrete representation-variable readers. -/
theorem concreteClaim34System_soundness {D : Domain F} {Rand : Type}
    [Fintype Rand] [Nonempty Rand] {k : ℕ} (R : ConcreteTupleReader D Rand k)
    (ψ' : Rand → (R.Var → F) → Prop) (ρ ε : ℝ) (hsound : R.isSound ρ ε)
    (hNoPerm : ∀ (A : R.Var → F) (ω : Rand), R.accepts ω A → ψ' ω A →
      ∀ f : LDF F D.dim D.upperDeg, D.IsPermissible ρ (R.domainAssignment A) f →
        ∃ i, R.evaluator ω A i ≠ f.eval (R.xs i))
    (a : (concreteClaim34System R ψ').Assignment) :
    a.satFrac ≤ ε := by
  classical
  rw [concreteClaim34System_satFrac_eq R ψ' a]
  have hmono : ∀ ω : Rand,
      (R.accepts ω a.core ∧ ψ' ω a.core) → R.isErroneous ω ρ a.core := by
    intro ω ⟨hacc, hψ⟩
    exact ⟨hacc, hNoPerm a.core ω hacc hψ⟩
  calc Probability.eventProb (fun ω : Rand => R.accepts ω a.core ∧ ψ' ω a.core)
      ≤ Probability.eventProb (fun ω : Rand => R.isErroneous ω ρ a.core) :=
        Probability.eventProb_mono hmono
    _ ≤ ε := hsound a.core

omit [Fintype F] in
/-- Concrete Claim 3.4 completeness from an arbitrary representation assignment
that all local readers accept and all substituted equations satisfy. -/
theorem concreteClaim34System_complete_of_forall {D : Domain F} {Rand : Type}
    [Fintype Rand] [Nonempty Rand] {k : ℕ} (R : ConcreteTupleReader D Rand k)
    (ψ' : Rand → (R.Var → F) → Prop) (A : R.Var → F)
    (hcomplete : ∀ ω : Rand, R.accepts ω A ∧ ψ' ω A) :
    ∃ a : (concreteClaim34System R ψ').Assignment, a.satFrac = 1 := by
  classical
  let a : (concreteClaim34System R ψ').Assignment :=
    { active := fun e => Empty.elim e, core := A }
  refine ⟨a, ?_⟩
  unfold RestrictedEqSystem.Assignment.satFrac
  have hne : Fintype.card (concreteClaim34System R ψ').EqIdx ≠ 0 := by
    rw [show Fintype.card (concreteClaim34System R ψ').EqIdx = Fintype.card Rand from rfl]
    exact Fintype.card_ne_zero
  rw [dite_eq_right hne]
  have hall : ((Finset.univ : Finset (concreteClaim34System R ψ').EqIdx).filter
      (fun ω => (concreteClaim34System R ψ').evalEq ω a.active a.core = 0)) =
      Finset.univ := by
    apply Finset.filter_true_of_mem
    intro ω _
    exact (concreteClaim34System_evalEq_eq_zero_iff R ψ' ω a).mpr (hcomplete ω)
  rw [hall, Finset.card_univ]
  exact div_self (by exact_mod_cast hne)

omit [Fintype F] in
/-- `concreteClaim34System` is fully satisfied exactly when every concrete
local reader accepts and every substituted equation holds at the representation
assignment. -/
theorem concreteClaim34System_satFrac_eq_one_iff {D : Domain F} {Rand : Type}
    [Fintype Rand] [Nonempty Rand] {k : ℕ} (R : ConcreteTupleReader D Rand k)
    (ψ' : Rand → (R.Var → F) → Prop)
    (a : (concreteClaim34System R ψ').Assignment) :
    a.satFrac = 1 ↔ ∀ ω : Rand, R.accepts ω a.core ∧ ψ' ω a.core := by
  classical
  constructor
  · intro hsat ω
    rw [concreteClaim34System_satFrac_eq R ψ' a] at hsat
    exact eventProb_eq_one_elim
      (fun ω : Rand => R.accepts ω a.core ∧ ψ' ω a.core) hsat ω
  · intro hcomplete
    rw [concreteClaim34System_satFrac_eq R ψ' a]
    exact prop54_eventProb_eq_one_of_forall
      (fun ω : Rand => R.accepts ω a.core ∧ ψ' ω a.core) hcomplete

omit [Fintype F] in
/-- Concrete Claim 3.4 completeness from the reader's encoding assignment. -/
theorem concreteClaim34System_complete_of_encoding {D : Domain F} {Rand : Type}
    [Fintype Rand] [Nonempty Rand] {k : ℕ} (R : ConcreteTupleReader D Rand k)
    (ψ' : Rand → (R.Var → F) → Prop)
    (f : LDF F D.dim D.lowerDeg)
    (hψ : ∀ ω : Rand, ψ' ω (R.encoding f)) :
    ∃ a : (concreteClaim34System R ψ').Assignment, a.satFrac = 1 := by
  exact concreteClaim34System_complete_of_forall R ψ' (R.encoding f)
    (fun ω => ⟨R.accepts_encoding f ω, hψ ω⟩)

/-! #### Variable-target concrete reader family

The fixed-tuple `ConcreteTupleReader` above models one generated LDF-reader.
For the Claim-3.4 system, the generated conjunction index ranges over
the original equation together with local-reader choices; the queried points
therefore vary with that index. The following system is the same concrete
representation-variable plugged system, but for `ConcreteTargetReader`, where
the target tuple is `R.xs ω`.
-/

/-- The Claim 3.4 plugged system for a variable-target concrete reader
family. Variables are the reader's full representation variables. One equation
is generated for each conjunction/randomness index `ω`; it is satisfied exactly
when the local tests accept and the substituted equation predicate `ψ'` holds. -/
def concreteTargetClaim34System {D : Domain F} {Rand : Type} {k : ℕ}
    (R : ConcreteTargetReader D Rand k) (ψ' : Rand → (R.Var → F) → Prop) :
    RestrictedEqSystem F where
  ActIdx := Empty
  activeDomain := fun e => Empty.elim e
  CoreIdx := R.Var
  EqIdx := Rand
  evalEq := fun ω _active core => by
    classical
    exact if R.accepts ω core ∧ ψ' ω core then (0 : F) else 1
  activeDep := fun _ => 0
  coreDep := fun ω => (R.localReaderSupport ω).card

instance concreteTargetClaim34System_eqIdxFintype {D : Domain F} {Rand : Type}
    [Fintype Rand] {k : ℕ} (R : ConcreteTargetReader D Rand k)
    (ψ' : Rand → (R.Var → F) → Prop) :
    Fintype (concreteTargetClaim34System R ψ').EqIdx :=
  inferInstanceAs (Fintype Rand)

omit [Fintype F] in
/-- Decoding equation satisfaction for the variable-target concrete plugged
system. -/
@[simp] theorem concreteTargetClaim34System_evalEq_eq_zero_iff {D : Domain F}
    {Rand : Type} {k : ℕ} (R : ConcreteTargetReader D Rand k)
    (ψ' : Rand → (R.Var → F) → Prop)
    (ω : Rand) (a : (concreteTargetClaim34System R ψ').Assignment) :
    (concreteTargetClaim34System R ψ').evalEq ω a.active a.core = 0 ↔
      (R.accepts ω a.core ∧ ψ' ω a.core) := by
  classical
  show (if R.accepts ω a.core ∧ ψ' ω a.core then (0 : F) else 1) = 0 ↔ _
  by_cases h : R.accepts ω a.core ∧ ψ' ω a.core
  · simp [h]
  · simp [h]

omit [Fintype F] in
/-- The satisfied fraction of the variable-target concrete plugged system is
the probability that the generated local reader accepts and the substituted
equation holds. -/
theorem concreteTargetClaim34System_satFrac_eq {D : Domain F} {Rand : Type}
    [Fintype Rand] [Nonempty Rand] {k : ℕ} (R : ConcreteTargetReader D Rand k)
    (ψ' : Rand → (R.Var → F) → Prop)
    (a : (concreteTargetClaim34System R ψ').Assignment) :
    a.satFrac = Probability.eventProb (fun ω : Rand => R.accepts ω a.core ∧ ψ' ω a.core) := by
  classical
  unfold RestrictedEqSystem.Assignment.satFrac
  have hcardEq : Fintype.card (concreteTargetClaim34System R ψ').EqIdx =
      Fintype.card Rand := rfl
  have hne : Fintype.card (concreteTargetClaim34System R ψ').EqIdx ≠ 0 := by
    rw [hcardEq]
    exact Fintype.card_ne_zero
  rw [dite_eq_right hne]
  rw [DHK.eventProb_eq_card_filter_div]
  rw [hcardEq]
  congr 1
  apply congrArg (Nat.cast)
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro ω _
  exact concreteTargetClaim34System_evalEq_eq_zero_iff R ψ' ω a

omit [Fintype F] in
/-- Claim 3.4 soundness bookkeeping for variable-target concrete readers. This
is the same pointwise erroneous-reader implication as the fixed-tuple lemma,
but the evaluator tuple is compared with the generated target tuple
`R.xs ω`. -/
theorem concreteTargetClaim34System_soundness {D : Domain F} {Rand : Type}
    [Fintype Rand] [Nonempty Rand] {k : ℕ} (R : ConcreteTargetReader D Rand k)
    (ψ' : Rand → (R.Var → F) → Prop) (ρ ε : ℝ) (hsound : R.isSound ρ ε)
    (hNoPerm : ∀ (A : R.Var → F) (ω : Rand), R.accepts ω A → ψ' ω A →
      ∀ f : LDF F D.dim D.upperDeg, D.IsPermissible ρ (R.domainAssignment A) f →
        ∃ i, R.evaluator ω A i ≠ f.eval (R.xs ω i))
    (a : (concreteTargetClaim34System R ψ').Assignment) :
    a.satFrac ≤ ε := by
  classical
  rw [concreteTargetClaim34System_satFrac_eq R ψ' a]
  have hmono : ∀ ω : Rand,
      (R.accepts ω a.core ∧ ψ' ω a.core) → R.isErroneous ω ρ a.core := by
    intro ω ⟨hacc, hψ⟩
    exact ⟨hacc, hNoPerm a.core ω hacc hψ⟩
  calc Probability.eventProb (fun ω : Rand => R.accepts ω a.core ∧ ψ' ω a.core)
      ≤ Probability.eventProb (fun ω : Rand => R.isErroneous ω ρ a.core) :=
        Probability.eventProb_mono hmono
    _ ≤ ε := hsound a.core

omit [Fintype F] in
/-- Aggregate soundness over equation/local-reader randomness from per-equation
soundness. This is the finite averaging step in Claim 3.4 after Lemma 3.3
generates an LDF-reader family for each product-check equation tuple. -/
theorem concreteTargetReader_isSound_prod_of_fiberwise
    {D : Domain F} {Eq Local : Type} [Fintype Eq] [Nonempty Eq]
    [Fintype Local] {k : ℕ}
    (R : ConcreteTargetReader D (Eq × Local) k) {ρ ε : ℝ}
    (hfiber :
      ∀ (A : R.Var → F) (e : Eq),
        Probability.eventProb (fun l : Local => R.isErroneous (e, l) ρ A) ≤ ε) :
    R.isSound ρ ε := by
  classical
  intro A
  exact Probability.eventProb_prod_le_of_right_fiber_bound
    (fun sample : Eq × Local => R.isErroneous sample ρ A)
    (hfiber A)

omit [Fintype F] in
/-- Concrete Claim 3.4 completeness from an arbitrary representation assignment
for the variable-target plugged system. -/
theorem concreteTargetClaim34System_complete_of_forall {D : Domain F}
    {Rand : Type} [Fintype Rand] [Nonempty Rand] {k : ℕ}
    (R : ConcreteTargetReader D Rand k) (ψ' : Rand → (R.Var → F) → Prop)
    (A : R.Var → F) (hcomplete : ∀ ω : Rand, R.accepts ω A ∧ ψ' ω A) :
    ∃ a : (concreteTargetClaim34System R ψ').Assignment, a.satFrac = 1 := by
  classical
  let a : (concreteTargetClaim34System R ψ').Assignment :=
    { active := fun e => Empty.elim e, core := A }
  refine ⟨a, ?_⟩
  unfold RestrictedEqSystem.Assignment.satFrac
  have hne : Fintype.card (concreteTargetClaim34System R ψ').EqIdx ≠ 0 := by
    rw [show Fintype.card (concreteTargetClaim34System R ψ').EqIdx =
      Fintype.card Rand from rfl]
    exact Fintype.card_ne_zero
  rw [dite_eq_right hne]
  have hall : ((Finset.univ : Finset (concreteTargetClaim34System R ψ').EqIdx).filter
      (fun ω => (concreteTargetClaim34System R ψ').evalEq ω a.active a.core = 0)) =
      Finset.univ := by
    apply Finset.filter_true_of_mem
    intro ω _
    exact (concreteTargetClaim34System_evalEq_eq_zero_iff R ψ' ω a).mpr
      (hcomplete ω)
  rw [hall, Finset.card_univ]
  exact div_self (by exact_mod_cast hne)

omit [Fintype F] in
/-- `concreteTargetClaim34System` is fully satisfied exactly when every
generated local reader accepts and every substituted equation holds at the
representation assignment. -/
theorem concreteTargetClaim34System_satFrac_eq_one_iff {D : Domain F}
    {Rand : Type} [Fintype Rand] [Nonempty Rand] {k : ℕ}
    (R : ConcreteTargetReader D Rand k) (ψ' : Rand → (R.Var → F) → Prop)
    (a : (concreteTargetClaim34System R ψ').Assignment) :
    a.satFrac = 1 ↔ ∀ ω : Rand, R.accepts ω a.core ∧ ψ' ω a.core := by
  classical
  constructor
  · intro hsat ω
    rw [concreteTargetClaim34System_satFrac_eq R ψ' a] at hsat
    exact eventProb_eq_one_elim
      (fun ω : Rand => R.accepts ω a.core ∧ ψ' ω a.core) hsat ω
  · intro hcomplete
    rw [concreteTargetClaim34System_satFrac_eq R ψ' a]
    exact prop54_eventProb_eq_one_of_forall
      (fun ω : Rand => R.accepts ω a.core ∧ ψ' ω a.core) hcomplete

omit [Fintype F] in
/-- Concrete Claim 3.4 completeness from the variable-target reader's encoding
assignment. -/
theorem concreteTargetClaim34System_complete_of_encoding {D : Domain F}
    {Rand : Type} [Fintype Rand] [Nonempty Rand] {k : ℕ}
    (R : ConcreteTargetReader D Rand k) (ψ' : Rand → (R.Var → F) → Prop)
    (f : LDF F D.dim D.lowerDeg) (hψ : ∀ ω : Rand, ψ' ω (R.encoding f)) :
    ∃ a : (concreteTargetClaim34System R ψ').Assignment, a.satFrac = 1 := by
  exact concreteTargetClaim34System_complete_of_forall R ψ' (R.encoding f)
    (fun ω => ⟨R.accepts_encoding f ω, hψ ω⟩)

end Claim34Genuine

/-! ### Product-check plugged equation readout

To plug a reader into the product-check system, each generated product-check conjunction is
assigned a finite tuple of reader evaluators. The lemmas below give the algebra of the plugged
equation once the tuple coordinates are the product-check query points: encoding assignments
make the plugged equation vanish on a satisfying low-degree product-check table, and a
non-erroneous reader output that matches a candidate LDF transports a satisfied plugged equation
back to `prodCheckSystem.evalEq`.
-/

section ConcreteProductCheckPlugging

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- YES-side product-check plugging algebra for a concrete variable-target
reader. If the reader tuple coordinate `ι q` queries the product-check
point for every `q`, then the reader's encoding assignment satisfies the
substituted product-check equation whenever the encoded low-degree table
satisfies the underlying `prodCheckSystem` equation. -/
theorem concreteTargetProductCheck_encoding_pluggedEval_eq_zero {n : ℕ}
    (Ψ : ProductCheckInput F n)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    {Rand : Type} {k : ℕ}
    (R : ConcreteTargetReader (prodCheckDomain F Ψ.d hwin) Rand k)
    (ω : Rand) (e : (prodCheckSystem Ψ hwin).EqIdx)
    (ι : ProductCheckQuery Ψ.queryArity → Fin k)
    (hxs : ∀ q, R.xs ω (ι q) = prodCheckQueryPoint Ψ e q)
    (g : LDF F (prodCheckDomain F Ψ.d hwin).dim
      (prodCheckDomain F Ψ.d hwin).lowerDeg)
    (core : Fin 3 → F)
    (heq : (prodCheckSystem Ψ hwin).evalEq e
      (fun _ : Unit =>
        g.ofLE (prodCheckDomain F Ψ.d hwin).lower_le_upper) core = 0) :
    prodCheckPluggedEval Ψ e
      (fun q => R.evaluator ω (R.encoding g) (ι q)) = 0 := by
  let D := prodCheckDomain F Ψ.d hwin
  have hval : ∀ q,
      R.evaluator ω (R.encoding g) (ι q) =
        (g.ofLE D.lower_le_upper).eval (prodCheckQueryPoint Ψ e q) := by
    intro q
    rw [ConcreteTargetReader.evaluator_encoding, hxs q]
    change g.eval (prodCheckQueryPoint Ψ e q) =
      g.eval (prodCheckQueryPoint Ψ e q)
    rfl
  exact prodCheckPluggedEval_eq_zero_of_evalEq Ψ e
    (g.ofLE D.lower_le_upper) core hval heq

/-- NO-side product-check plugging algebra for a concrete variable-target
reader. If the reader tuple coordinates are the product-check query tuple and
the reader's returned values match a candidate upper-degree LDF, then a
satisfied plugged equation gives a satisfied `prodCheckSystem` equation for
that LDF. -/
theorem concreteTargetProductCheck_evalEq_eq_zero_of_pluggedEval {n : ℕ}
    (Ψ : ProductCheckInput F n)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    {Rand : Type} {k : ℕ}
    (R : ConcreteTargetReader (prodCheckDomain F Ψ.d hwin) Rand k)
    (ω : Rand) (A : R.Var → F) (e : (prodCheckSystem Ψ hwin).EqIdx)
    (ι : ProductCheckQuery Ψ.queryArity → Fin k)
    (hxs : ∀ q, R.xs ω (ι q) = prodCheckQueryPoint Ψ e q)
    (g : LDF F (prodCheckDomain F Ψ.d hwin).dim
      (prodCheckDomain F Ψ.d hwin).upperDeg)
    (core : Fin 3 → F)
    (hmatch : ∀ q, R.evaluator ω A (ι q) = g.eval (R.xs ω (ι q)))
    (hplug : prodCheckPluggedEval Ψ e
      (fun q => R.evaluator ω A (ι q)) = 0) :
    (prodCheckSystem Ψ hwin).evalEq e (fun _ : Unit => g) core = 0 := by
  have hval : ∀ q,
      R.evaluator ω A (ι q) = g.eval (prodCheckQueryPoint Ψ e q) := by
    intro q
    rw [hmatch q, hxs q]
  exact prodCheckSystem_evalEq_eq_zero_of_pluggedEval Ψ e g core hval hplug

/-- Canonical-arity YES-side product-check plugging algebra. This is the same
statement as `concreteTargetProductCheck_encoding_pluggedEval_eq_zero`, but for
the reader arity `productCheckQueryArity Ψ.queryArity` and the canonical `Fin`
indexing of the product-check query tuple. -/
theorem concreteTargetProductCheck_encoding_pluggedEvalFin_eq_zero {n : ℕ}
    (Ψ : ProductCheckInput F n)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    {Rand : Type}
    (R : ConcreteTargetReader
      (prodCheckDomain F Ψ.d hwin) Rand (productCheckQueryArity Ψ.queryArity))
    (ω : Rand) (e : (prodCheckSystem Ψ hwin).EqIdx)
    (hxs : ∀ i, R.xs ω i = prodCheckFinQueryPoint Ψ e i)
    (g : LDF F (prodCheckDomain F Ψ.d hwin).dim
      (prodCheckDomain F Ψ.d hwin).lowerDeg)
    (core : Fin 3 → F)
    (heq : (prodCheckSystem Ψ hwin).evalEq e
      (fun _ : Unit =>
        g.ofLE (prodCheckDomain F Ψ.d hwin).lower_le_upper) core = 0) :
    prodCheckPluggedEvalFin Ψ e (fun i => R.evaluator ω (R.encoding g) i) = 0 := by
  let D := prodCheckDomain F Ψ.d hwin
  have hval : ∀ i,
      R.evaluator ω (R.encoding g) i =
        (g.ofLE D.lower_le_upper).eval (prodCheckFinQueryPoint Ψ e i) := by
    intro i
    rw [ConcreteTargetReader.evaluator_encoding, hxs i]
    change g.eval (prodCheckFinQueryPoint Ψ e i) =
      g.eval (prodCheckFinQueryPoint Ψ e i)
    rfl
  exact prodCheckPluggedEvalFin_eq_zero_of_evalEq Ψ e
    (g.ofLE D.lower_le_upper) core hval heq

/-- Canonical-arity NO-side product-check plugging algebra. If the concrete
reader's canonical query tuple matches a candidate LDF and the canonical
plugged equation is satisfied, the corresponding product-check equation is
satisfied by that LDF. -/
theorem concreteTargetProductCheck_evalEq_eq_zero_of_pluggedEvalFin {n : ℕ}
    (Ψ : ProductCheckInput F n)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    {Rand : Type}
    (R : ConcreteTargetReader
      (prodCheckDomain F Ψ.d hwin) Rand (productCheckQueryArity Ψ.queryArity))
    (ω : Rand) (A : R.Var → F) (e : (prodCheckSystem Ψ hwin).EqIdx)
    (hxs : ∀ i, R.xs ω i = prodCheckFinQueryPoint Ψ e i)
    (g : LDF F (prodCheckDomain F Ψ.d hwin).dim
      (prodCheckDomain F Ψ.d hwin).upperDeg)
    (core : Fin 3 → F)
    (hmatch : ∀ i, R.evaluator ω A i = g.eval (R.xs ω i))
    (hplug : prodCheckPluggedEvalFin Ψ e (fun i => R.evaluator ω A i) = 0) :
    (prodCheckSystem Ψ hwin).evalEq e (fun _ : Unit => g) core = 0 := by
  have hval : ∀ i,
      R.evaluator ω A i = g.eval (prodCheckFinQueryPoint Ψ e i) := by
    intro i
    rw [hmatch i, hxs i]
  exact prodCheckSystem_evalEq_eq_zero_of_pluggedEvalFin Ψ e g core hval hplug

end ConcreteProductCheckPlugging

/-! ### The §4↔§5 plugging-in transport (`permPassLink`)

Over the product-check domain `prodCheckDomain F d hwin` (`param = univ`), the
`matchingFraction` of a candidate LDF `f` with the table `a` is exactly the
point-agreement probability `eventProb (f.eval x = a x)`. Combined with a carried
witness `g` (the surviving table's LDF, `a = g.eval` everywhere, with vanishing
arithmetization and `≥ |F|^{-5/8}` product-test pass-fraction), `ρ`-permissibility
with `ρ > upperDeg/|F|` forces `f.poly = g.poly` (Schwartz–Zippel), hence
`f.eval = g.eval` everywhere. Both conclusions of `permPassLink` depend only on
the eval-values of `f`, so they transport verbatim from `g`. This is the
plugging-in arithmetic of paper §3.2; the thresholds are compatible:
`ρ = |F|^{-α}` with `α < 3/4` exceeds `upperDeg/|F| ≤ |F|^{-3/4}`. -/

section PermPassTransport

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The `param = univ` matching-fraction identity for `prodCheckDomain`.** Mirrors
`spDomain_matchingFraction_eq_eventProb`: over the full-cube parameter set, the
intrinsic matching fraction of `f` with `a` is the uniform point-agreement
probability `eventProb (f.eval x = a x)`. -/
theorem prodCheckDomain_matchingFraction_eq_eventProb {n : ℕ}
    (Ψ : ProductCheckInput F n)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a : (prodCheckDomain F Ψ.d hwin).Assignment)
    (f : LDF F (prodCheckDomain F Ψ.d hwin).dim (prodCheckDomain F Ψ.d hwin).upperDeg) :
    (prodCheckDomain F Ψ.d hwin).matchingFraction a f =
      Probability.eventProb (fun x : Fin (Ψ.d + Ψ.d) → F =>
        f.eval x = a x) := by
  classical
  rw [DHK.eventProb_eq_card_filter_div
    (fun x : Fin (Ψ.d + Ψ.d) → F => f.eval x = a x)]
  unfold Domain.matchingFraction
  have hparam : (prodCheckDomain F Ψ.d hwin).param = Finset.univ := rfl
  rw [hparam, Finset.card_univ]
  congr

/-- The canonical finite list of `ρ`-permissible LDFs for the product-check
domain under a concrete table assignment. This is the short list sampled in
Claim 3.4's random reassignment step. -/
noncomputable def prodCheckPermissibleLDFs {n : ℕ}
    (Ψ : ProductCheckInput F n)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a : (prodCheckDomain F Ψ.d hwin).Assignment) (ρ : ℝ) :
    Finset (LDF F (prodCheckDomain F Ψ.d hwin).dim
      (prodCheckDomain F Ψ.d hwin).upperDeg) := by
  classical
  exact Finset.univ.filter
    (fun f : LDF F (prodCheckDomain F Ψ.d hwin).dim
      (prodCheckDomain F Ψ.d hwin).upperDeg =>
        (prodCheckDomain F Ψ.d hwin).IsPermissible ρ a f)

/-- Membership in the canonical product-check permissible list is exactly
`Domain.IsPermissible`. -/
theorem mem_prodCheckPermissibleLDFs_iff {n : ℕ}
    (Ψ : ProductCheckInput F n)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a : (prodCheckDomain F Ψ.d hwin).Assignment) (ρ : ℝ)
    (f : LDF F (prodCheckDomain F Ψ.d hwin).dim
      (prodCheckDomain F Ψ.d hwin).upperDeg) :
    f ∈ prodCheckPermissibleLDFs Ψ hwin a ρ ↔
      (prodCheckDomain F Ψ.d hwin).IsPermissible ρ a f := by
  classical
  unfold prodCheckPermissibleLDFs
  constructor
  · intro hf
    exact (Finset.mem_filter.mp hf).2
  · intro hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf⟩

/-- Product-check-domain form of Proposition 3.5 / Claim 4.14. Under the
standard pairwise-agreement gap hypothesis, the canonical permissible list has
`|Per| · ρ ≤ 2`. -/
theorem prodCheckPermissibleLDFs_card_mul_le_two {n : ℕ}
    (Ψ : ProductCheckInput F n)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a : (prodCheckDomain F Ψ.d hwin).Assignment) (ρ : ℝ)
    (hgap :
      (((prodCheckPermissibleLDFs Ψ hwin a ρ).card : ℝ) - 1) *
        (((prodCheckDomain F Ψ.d hwin).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤ ρ) :
    ((prodCheckPermissibleLDFs Ψ hwin a ρ).card : ℝ) * ρ ≤ 2 := by
  classical
  let D := prodCheckDomain F Ψ.d hwin
  let Per := prodCheckPermissibleLDFs Ψ hwin a ρ
  have hdistinct :
      ∀ p ∈ Per, ∀ q ∈ Per, p ≠ q → p.poly ≠ q.poly := by
    intro p _ q _ hne
    exact LDF.poly_ne_of_ne hne
  have hperm :
      ∀ p ∈ Per, ρ ≤ Probability.eventProb (fun x : Fin (Ψ.d + Ψ.d) → F => p.eval x = a x) := by
    intro p hp
    have hpPerm : D.IsPermissible ρ a p :=
      (mem_prodCheckPermissibleLDFs_iff Ψ hwin a ρ p).mp hp
    unfold Domain.IsPermissible at hpPerm
    rwa [prodCheckDomain_matchingFraction_eq_eventProb Ψ hwin a p] at hpPerm
  exact ldf_permissible_count_le (F := F) (d := Ψ.d + Ψ.d)
    (r := D.upperDeg) a ρ Per hdistinct hperm hgap

/-- Division form of the product-check-domain permissible-list bound:
`|Per| ≤ 2 / ρ`. -/
theorem prodCheckPermissibleLDFs_card_le_two_div {n : ℕ}
    (Ψ : ProductCheckInput F n)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a : (prodCheckDomain F Ψ.d hwin).Assignment) {ρ : ℝ}
    (hρ_pos : 0 < ρ)
    (hgap :
      (((prodCheckPermissibleLDFs Ψ hwin a ρ).card : ℝ) - 1) *
        (((prodCheckDomain F Ψ.d hwin).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤ ρ) :
    ((prodCheckPermissibleLDFs Ψ hwin a ρ).card : ℝ) ≤ 2 / ρ := by
  rw [le_div_iff₀ hρ_pos]
  exact prodCheckPermissibleLDFs_card_mul_le_two Ψ hwin a ρ hgap

/-- Product-check-domain form of the paper's Claim 4.14 square-gap list bound.
If `4 · upperDeg / |F| ≤ ρ²`, then the canonical `ρ`-permissible list has
cardinality at most `2 / ρ`.

The proof follows the paper's sublist argument: under a counterexample, choose
`⌊2 / ρ⌋ + 1` permissible LDFs. This controlled sublist satisfies the local
pairwise-agreement gap required by `ldf_permissible_count_le`, contradicting
its cardinality being strictly larger than `2 / ρ`. -/
theorem prodCheckPermissibleLDFs_card_le_two_div_of_square_gap {n : ℕ}
    (Ψ : ProductCheckInput F n)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a : (prodCheckDomain F Ψ.d hwin).Assignment) {ρ : ℝ}
    (hρ_pos : 0 < ρ)
    (hsquare :
      4 * (((prodCheckDomain F Ψ.d hwin).upperDeg : ℝ) /
        (Fintype.card F : ℝ)) ≤ ρ ^ 2) :
    ((prodCheckPermissibleLDFs Ψ hwin a ρ).card : ℝ) ≤ 2 / ρ := by
  classical
  let D := prodCheckDomain F Ψ.d hwin
  let Per := prodCheckPermissibleLDFs Ψ hwin a ρ
  let R : ℝ := ((D.upperDeg : ℝ) / (Fintype.card F : ℝ))
  have hR_nonneg : 0 ≤ R := by
    dsimp [R]
    positivity
  have hsquareR : 4 * R ≤ ρ ^ 2 := by
    simpa [D, R] using hsquare
  have h2R : 2 * R ≤ ρ ^ 2 := by
    nlinarith [hsquareR, hR_nonneg]
  have htwo_div_mul_R_le : (2 / ρ) * R ≤ ρ := by
    have hdiv : (2 * R) / ρ ≤ ρ := by
      rw [div_le_iff₀ hρ_pos]
      nlinarith [h2R]
    have hrewrite : (2 / ρ) * R = (2 * R) / ρ := by
      ring
    rw [hrewrite]
    exact hdiv
  by_contra hnot
  have htoo_big : 2 / ρ < (Per.card : ℝ) := not_le.mp hnot
  let l : ℕ := Nat.floor (2 / ρ) + 1
  have htwo_div_nonneg : 0 ≤ 2 / ρ := by
    positivity
  have hfloor_lt : Nat.floor (2 / ρ) < Per.card := by
    exact (Nat.floor_lt htwo_div_nonneg).2 htoo_big
  have hl_le_card : l ≤ Per.card := Nat.succ_le_of_lt hfloor_lt
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hl_le_card
  have hT_distinct :
      ∀ p ∈ T, ∀ q ∈ T, p ≠ q → p.poly ≠ q.poly := by
    intro p _ q _ hne
    exact LDF.poly_ne_of_ne hne
  have hT_perm :
      ∀ p ∈ T, ρ ≤ Probability.eventProb (fun x : Fin (Ψ.d + Ψ.d) → F => p.eval x = a x) := by
    intro p hpT
    have hpPer : p ∈ Per := hTsub hpT
    have hpPerm : D.IsPermissible ρ a p :=
      (mem_prodCheckPermissibleLDFs_iff Ψ hwin a ρ p).mp hpPer
    unfold Domain.IsPermissible at hpPerm
    rwa [prodCheckDomain_matchingFraction_eq_eventProb Ψ hwin a p] at hpPerm
  have hl_gt_two_div : 2 / ρ < (l : ℝ) := by
    have hfloor_self : (2 / ρ : ℝ) < (Nat.floor (2 / ρ) : ℕ) + 1 :=
      Nat.lt_floor_add_one (2 / ρ)
    simpa [l] using hfloor_self
  have hl_minus_one_le : (l : ℝ) - 1 ≤ 2 / ρ := by
    have hfloor_le : ((Nat.floor (2 / ρ) : ℕ) : ℝ) ≤ 2 / ρ :=
      Nat.floor_le htwo_div_nonneg
    simp [l]
    linarith
  have hTcard_real : (T.card : ℝ) = (l : ℝ) := by
    exact_mod_cast hTcard
  have hgapT :
      ((T.card : ℝ) - 1) *
        (((prodCheckDomain F Ψ.d hwin).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤ ρ := by
    have hleft : ((T.card : ℝ) - 1) * R ≤ (2 / ρ) * R := by
      rw [hTcard_real]
      exact mul_le_mul_of_nonneg_right hl_minus_one_le hR_nonneg
    exact hleft.trans htwo_div_mul_R_le
  have hcount :
      (T.card : ℝ) * ρ ≤ 2 :=
    ldf_permissible_count_le (F := F) (d := Ψ.d + Ψ.d)
      (r := D.upperDeg) a ρ T hT_distinct hT_perm (by
        simpa [D, R] using hgapT)
  have hlt_count : 2 < (T.card : ℝ) * ρ := by
    have hmul := mul_lt_mul_of_pos_right hl_gt_two_div hρ_pos
    have hcancel : (2 / ρ) * ρ = 2 := by
      field_simp [ne_of_gt hρ_pos]
    rw [hTcard_real]
    linarith
  exact not_lt_of_ge hcount hlt_count

/-- The local pairwise-agreement gap on the full permissible list, as used by the
random-reassignment proof, derived from the square-gap condition of Claim 4.14. -/
theorem prodCheckPermissibleLDFs_gap_of_square_gap {n : ℕ}
    (Ψ : ProductCheckInput F n)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a : (prodCheckDomain F Ψ.d hwin).Assignment) {ρ : ℝ}
    (hρ_pos : 0 < ρ)
    (hsquare :
      4 * (((prodCheckDomain F Ψ.d hwin).upperDeg : ℝ) /
        (Fintype.card F : ℝ)) ≤ ρ ^ 2) :
    (((prodCheckPermissibleLDFs Ψ hwin a ρ).card : ℝ) - 1) *
      (((prodCheckDomain F Ψ.d hwin).upperDeg : ℝ) /
        (Fintype.card F : ℝ)) ≤ ρ := by
  classical
  let D := prodCheckDomain F Ψ.d hwin
  let Per := prodCheckPermissibleLDFs Ψ hwin a ρ
  let R : ℝ := ((D.upperDeg : ℝ) / (Fintype.card F : ℝ))
  have hR_nonneg : 0 ≤ R := by
    dsimp [R]
    positivity
  have hsquareR : 4 * R ≤ ρ ^ 2 := by
    simpa [D, R] using hsquare
  have hcard :
      (Per.card : ℝ) ≤ 2 / ρ :=
    prodCheckPermissibleLDFs_card_le_two_div_of_square_gap
      Ψ hwin a hρ_pos (by simpa [D, R] using hsquare)
  have hcard_minus : (Per.card : ℝ) - 1 ≤ 2 / ρ := by
    linarith
  have h2R : 2 * R ≤ ρ ^ 2 := by
    nlinarith [hsquareR, hR_nonneg]
  have htwo_div_mul_R_le : (2 / ρ) * R ≤ ρ := by
    have hdiv : (2 * R) / ρ ≤ ρ := by
      rw [div_le_iff₀ hρ_pos]
      nlinarith [h2R]
    have hrewrite : (2 / ρ) * R = (2 * R) / ρ := by
      ring
    rw [hrewrite]
    exact hdiv
  have hleft : ((Per.card : ℝ) - 1) * R ≤ (2 / ρ) * R :=
    mul_le_mul_of_nonneg_right hcard_minus hR_nonneg
  exact hleft.trans htwo_div_mul_R_le

/-- The finite reassignment support used in Claim 3.4 for the product-check
domain: choose one of the `ρ`-permissible LDFs, with the zero LDF inserted as
the fallback when the permissible list is empty. -/
noncomputable def prodCheckReassignmentChoices {n : ℕ}
    (Ψ : ProductCheckInput F n)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a : (prodCheckDomain F Ψ.d hwin).Assignment) (ρ : ℝ) :
    Finset (LDF F (prodCheckDomain F Ψ.d hwin).dim
      (prodCheckDomain F Ψ.d hwin).upperDeg) :=
  ({LDF.zero (F := F) (prodCheckDomain F Ψ.d hwin).dim
      (prodCheckDomain F Ψ.d hwin).upperDeg} :
    Finset (LDF F (prodCheckDomain F Ψ.d hwin).dim
      (prodCheckDomain F Ψ.d hwin).upperDeg)) ∪
    prodCheckPermissibleLDFs Ψ hwin a ρ

/-- Membership in the Claim-3.4 reassignment support: a choice is either the
zero fallback or a `ρ`-permissible LDF. -/
theorem mem_prodCheckReassignmentChoices_iff {n : ℕ}
    (Ψ : ProductCheckInput F n)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a : (prodCheckDomain F Ψ.d hwin).Assignment) (ρ : ℝ)
    (f : LDF F (prodCheckDomain F Ψ.d hwin).dim
      (prodCheckDomain F Ψ.d hwin).upperDeg) :
    f ∈ prodCheckReassignmentChoices Ψ hwin a ρ ↔
      f =
        LDF.zero (F := F) (prodCheckDomain F Ψ.d hwin).dim
          (prodCheckDomain F Ψ.d hwin).upperDeg ∨
      (prodCheckDomain F Ψ.d hwin).IsPermissible ρ a f := by
  classical
  unfold prodCheckReassignmentChoices
  rw [Finset.mem_union, Finset.mem_singleton, mem_prodCheckPermissibleLDFs_iff]

/-- The zero fallback is always available in the product-check reassignment
support, so the sampler is nonempty even when no permissible LDF exists. -/
theorem zero_mem_prodCheckReassignmentChoices {n : ℕ}
    (Ψ : ProductCheckInput F n)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a : (prodCheckDomain F Ψ.d hwin).Assignment) (ρ : ℝ) :
    LDF.zero (F := F) (prodCheckDomain F Ψ.d hwin).dim
        (prodCheckDomain F Ψ.d hwin).upperDeg ∈
      prodCheckReassignmentChoices Ψ hwin a ρ := by
  classical
  exact (mem_prodCheckReassignmentChoices_iff Ψ hwin a ρ _).mpr (Or.inl rfl)

/-- Every permissible LDF is included in the Claim-3.4 reassignment support. -/
theorem permissible_mem_prodCheckReassignmentChoices {n : ℕ}
    (Ψ : ProductCheckInput F n)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a : (prodCheckDomain F Ψ.d hwin).Assignment) (ρ : ℝ)
    {f : LDF F (prodCheckDomain F Ψ.d hwin).dim
      (prodCheckDomain F Ψ.d hwin).upperDeg}
    (hf : (prodCheckDomain F Ψ.d hwin).IsPermissible ρ a f) :
    f ∈ prodCheckReassignmentChoices Ψ hwin a ρ := by
  classical
  exact (mem_prodCheckReassignmentChoices_iff Ψ hwin a ρ f).mpr (Or.inr hf)

/-- The zero-fallback reassignment support is at most one larger than the
permissible list. -/
theorem prodCheckReassignmentChoices_card_le_permissible_card_add_one {n : ℕ}
    (Ψ : ProductCheckInput F n)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a : (prodCheckDomain F Ψ.d hwin).Assignment) (ρ : ℝ) :
    ((prodCheckReassignmentChoices Ψ hwin a ρ).card : ℝ) ≤
      ((prodCheckPermissibleLDFs Ψ hwin a ρ).card : ℝ) + 1 := by
  classical
  unfold prodCheckReassignmentChoices
  let z : LDF F (prodCheckDomain F Ψ.d hwin).dim
      (prodCheckDomain F Ψ.d hwin).upperDeg :=
    LDF.zero (F := F) (prodCheckDomain F Ψ.d hwin).dim
      (prodCheckDomain F Ψ.d hwin).upperDeg
  let Per := prodCheckPermissibleLDFs Ψ hwin a ρ
  change ((({z} : Finset _) ∪ Per).card : ℝ) ≤ (Per.card : ℝ) + 1
  have hnat : (({z} : Finset _) ∪ Per).card ≤ ({z} : Finset _).card + Per.card :=
    Finset.card_union_le _ _
  have hreal : ((({z} : Finset _) ∪ Per).card : ℝ) ≤
      (({z} : Finset _).card : ℝ) + (Per.card : ℝ) := by
    exact_mod_cast hnat
  calc
    ((({z} : Finset _) ∪ Per).card : ℝ) ≤
        (({z} : Finset _).card : ℝ) + (Per.card : ℝ) := hreal
    _ = 1 + (Per.card : ℝ) := by
      rw [Finset.card_singleton]
      norm_num
    _ = (Per.card : ℝ) + 1 := by ring

/-- Product-check Claim-3.4 reassignment-support size bound. Proposition 3.5 /
Claim 4.14 bounds the permissible list by `2/ρ`; inserting the zero fallback
gives the exact finite support bound `1 + 2/ρ`. -/
theorem prodCheckReassignmentChoices_card_le_one_add_two_div {n : ℕ}
    (Ψ : ProductCheckInput F n)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a : (prodCheckDomain F Ψ.d hwin).Assignment) {ρ : ℝ}
    (hρ_pos : 0 < ρ)
    (hgap :
      (((prodCheckPermissibleLDFs Ψ hwin a ρ).card : ℝ) - 1) *
        (((prodCheckDomain F Ψ.d hwin).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤ ρ) :
    ((prodCheckReassignmentChoices Ψ hwin a ρ).card : ℝ) ≤ 1 + 2 / ρ := by
  have hchoice :=
    prodCheckReassignmentChoices_card_le_permissible_card_add_one Ψ hwin a ρ
  have hper := prodCheckPermissibleLDFs_card_le_two_div Ψ hwin a hρ_pos hgap
  linarith

/-- Uniform sampling from a finite support hits any specified member with
probability at least the reciprocal of any real upper bound on the support
size. This is the finite counting calculation behind the Claim-3.4 random
reassignment step. -/
theorem finsetSubtype_hit_probability_lower {α : Type*} [Fintype α]
    [DecidableEq α] (S : Finset α) {x : α} (hx : x ∈ S) {M : ℝ}
    (hcard : (S.card : ℝ) ≤ M) :
    M⁻¹ ≤ Probability.eventProb (fun y : {z // z ∈ S} => y.1 = x) := by
  classical
  have hprob :
      Probability.eventProb (fun y : {z // z ∈ S} => y.1 = x) =
        (S.card : ℝ)⁻¹ := by
    rw [DHK.eventProb_eq_card_filter_div]
    have hfilter :
        (Finset.univ.filter (fun y : {z // z ∈ S} => y.1 = x)) =
          ({⟨x, hx⟩} : Finset {z // z ∈ S}) := by
      ext y
      constructor
      · intro hy
        have hyx : y.1 = x := (Finset.mem_filter.mp hy).2
        apply Finset.mem_singleton.mpr
        exact Subtype.ext hyx
      · intro hy
        have hyx : y.1 = x := by
          have hyeq : y = ⟨x, hx⟩ := Finset.mem_singleton.mp hy
          exact congrArg Subtype.val hyeq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyx⟩
    rw [hfilter, Finset.card_singleton, Fintype.card_coe, Nat.cast_one, one_div]
  have hSpos_nat : 0 < S.card := Finset.card_pos.mpr ⟨x, hx⟩
  have hSpos : (0 : ℝ) < S.card := by
    exact_mod_cast hSpos_nat
  have hinv : M⁻¹ ≤ (S.card : ℝ)⁻¹ := by
    simpa [one_div] using one_div_le_one_div_of_le hSpos hcard
  rwa [hprob]

/-- Product-check Claim-3.4 hit probability for the canonical reassignment
support. If `f` is one of the support choices, then uniformly sampling the
support hits `f` with probability at least `(1 + 2 / ρ)⁻¹`. -/
theorem prodCheckReassignmentChoices_hit_probability_lower {n : ℕ}
    (Ψ : ProductCheckInput F n)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a : (prodCheckDomain F Ψ.d hwin).Assignment) {ρ : ℝ}
    (hρ_pos : 0 < ρ)
    (hgap :
      (((prodCheckPermissibleLDFs Ψ hwin a ρ).card : ℝ) - 1) *
        (((prodCheckDomain F Ψ.d hwin).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤ ρ)
    {f : LDF F (prodCheckDomain F Ψ.d hwin).dim
      (prodCheckDomain F Ψ.d hwin).upperDeg}
    (hf : f ∈ prodCheckReassignmentChoices Ψ hwin a ρ) :
    (1 + 2 / ρ)⁻¹ ≤
      Probability.eventProb
        (fun y : {g // g ∈ prodCheckReassignmentChoices Ψ hwin a ρ} => y.1 = f) := by
  classical
  exact finsetSubtype_hit_probability_lower
    (S := prodCheckReassignmentChoices Ψ hwin a ρ) hf
    (prodCheckReassignmentChoices_card_le_one_add_two_div Ψ hwin a hρ_pos hgap)

/-- Product-check Claim-3.4 hit probability for a permissible LDF.
The zero fallback makes the support nonempty; Proposition 3.5 / Claim 4.14
bounds its size by `1 + 2 / ρ`. -/
theorem prodCheckReassignmentChoices_hit_permissible_probability_lower {n : ℕ}
    (Ψ : ProductCheckInput F n)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a : (prodCheckDomain F Ψ.d hwin).Assignment) {ρ : ℝ}
    (hρ_pos : 0 < ρ)
    (hgap :
      (((prodCheckPermissibleLDFs Ψ hwin a ρ).card : ℝ) - 1) *
        (((prodCheckDomain F Ψ.d hwin).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤ ρ)
    {f : LDF F (prodCheckDomain F Ψ.d hwin).dim
      (prodCheckDomain F Ψ.d hwin).upperDeg}
    (hf : (prodCheckDomain F Ψ.d hwin).IsPermissible ρ a f) :
    (1 + 2 / ρ)⁻¹ ≤
      Probability.eventProb
        (fun y : {g // g ∈ prodCheckReassignmentChoices Ψ hwin a ρ} => y.1 = f) := by
  classical
  exact prodCheckReassignmentChoices_hit_probability_lower Ψ hwin a hρ_pos hgap
    (permissible_mem_prodCheckReassignmentChoices Ψ hwin a ρ hf)

/-- The exact Claim-3.4 support lower bound implies the usual `Ω(ρ)` form:
for `0 < ρ ≤ 1`, `(1 + 2 / ρ)⁻¹ ≥ ρ / 3`. -/
theorem rho_div_three_le_inv_one_add_two_div {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_le_one : ρ ≤ 1) :
    ρ / 3 ≤ (1 + 2 / ρ)⁻¹ := by
  have hden_pos : 0 < 1 + 2 / ρ := by
    positivity
  rw [inv_eq_one_div]
  rw [le_div_iff₀ hden_pos]
  have hmul : (ρ / 3) * (1 + 2 / ρ) = (ρ + 2) / 3 := by
    field_simp [ne_of_gt hρ_pos]
  rw [hmul]
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
  linarith

/-- Product-check Claim-3.4 hit probability in the paper's `Ω(ρ)` form. For a
permissible LDF, the canonical reassignment sampler hits it with probability
at least `ρ / 3` when `0 < ρ ≤ 1`. -/
theorem prodCheckReassignmentChoices_hit_permissible_probability_lower_rho_div_three {n : ℕ}
    (Ψ : ProductCheckInput F n)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a : (prodCheckDomain F Ψ.d hwin).Assignment) {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_le_one : ρ ≤ 1)
    (hgap :
      (((prodCheckPermissibleLDFs Ψ hwin a ρ).card : ℝ) - 1) *
        (((prodCheckDomain F Ψ.d hwin).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤ ρ)
    {f : LDF F (prodCheckDomain F Ψ.d hwin).dim
      (prodCheckDomain F Ψ.d hwin).upperDeg}
    (hf : (prodCheckDomain F Ψ.d hwin).IsPermissible ρ a f) :
    ρ / 3 ≤
      Probability.eventProb
        (fun y : {g // g ∈ prodCheckReassignmentChoices Ψ hwin a ρ} => y.1 = f) :=
  (rho_div_three_le_inv_one_add_two_div hρ_pos hρ_le_one).trans
    (prodCheckReassignmentChoices_hit_permissible_probability_lower Ψ hwin a
      hρ_pos hgap hf)

/-- Single-active-domain product-check form of the Claim-3.4 finite soundness
core. If every nonerroneous accepting local sample supplies a `ρ`-permissible
LDF whose reassignment satisfies the represented baseline equation, then the
plugged acceptance is bounded by `γ` as soon as the baseline far-ness threshold
is below `(ρ / 3) * (γ - |Slot| ε)`.

This is the paper's random-reassignment argument specialized to the concrete
product-check setting, where there is only one active domain. The support is
the canonical `ρ`-permissible list plus the zero fallback. -/
theorem claim34_productCheck_singleDomain_global_acceptance_le
    {n : ℕ} (Ψ : ProductCheckInput F n)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a : (prodCheckDomain F Ψ.d hwin).Assignment)
    {Eq Local Slot : Type*} [Fintype Eq] [Nonempty Eq]
    [Fintype Local] [Nonempty Local] [Fintype Slot]
    (LocalSat : Eq → Local → Prop) (Err : Eq → Slot → Local → Prop)
    (Sat : Eq →
      LDF F (prodCheckDomain F Ψ.d hwin).dim
        (prodCheckDomain F Ψ.d hwin).upperDeg → Prop)
    (targetOfLocal : Eq → Local →
      LDF F (prodCheckDomain F Ψ.d hwin).dim
        (prodCheckDomain F Ψ.d hwin).upperDeg)
    {ρ ε γ σ : ℝ} (hρ_pos : 0 < ρ) (hρ_le_one : ρ ≤ 1)
    (hε_nonneg : 0 ≤ ε)
    (hgap :
      (((prodCheckPermissibleLDFs Ψ hwin a ρ).card : ℝ) - 1) *
        (((prodCheckDomain F Ψ.d hwin).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤ ρ)
    (hErr : ∀ (e : Eq) (j : Slot), Probability.eventProb (fun l : Local => Err e j l) ≤ ε)
    (hperm : ∀ (e : Eq) (l : Local),
      LocalSat e l → (∀ j : Slot, ¬ Err e j l) →
        (prodCheckDomain F Ψ.d hwin).IsPermissible ρ a (targetOfLocal e l))
    (hhit : ∀ (e : Eq) (l : Local)
      (choice : {g // g ∈ prodCheckReassignmentChoices Ψ hwin a ρ}),
      LocalSat e l → (∀ j : Slot, ¬ Err e j l) →
        choice.1 = targetOfLocal e l → Sat e choice.1)
    (hbaseline : ∀ choice : {g // g ∈ prodCheckReassignmentChoices Ψ hwin a ρ},
      Probability.eventProb (fun e : Eq => Sat e choice.1) ≤ σ)
    (hthreshold : σ ≤ (ρ / 3) * (γ - (Fintype.card Slot : ℝ) * ε)) :
    Probability.eventProb (fun sample : Eq × Local => LocalSat sample.1 sample.2) ≤ γ := by
  classical
  by_contra hnot
  have hacc : γ < Probability.eventProb (fun sample : Eq × Local => LocalSat sample.1 sample.2) :=
    not_le.mp hnot
  have hη_nonneg : 0 ≤ (Fintype.card Slot : ℝ) * ε := by
    exact mul_nonneg (by positivity) hε_nonneg
  have hp_pos : 0 < ρ / 3 := by positivity
  let Choice :=
    {g // g ∈ prodCheckReassignmentChoices Ψ hwin a ρ}
  have hChoice_nonempty : Nonempty Choice := by
    refine ⟨⟨LDF.zero (F := F) (prodCheckDomain F Ψ.d hwin).dim
      (prodCheckDomain F Ψ.d hwin).upperDeg, ?_⟩⟩
    exact zero_mem_prodCheckReassignmentChoices Ψ hwin a ρ
  let : Nonempty Choice := hChoice_nonempty
  have hfiber : ∀ e : Eq,
      (Fintype.card Slot : ℝ) * ε <
        Probability.eventProb (fun l : Local => LocalSat e l) →
      ρ / 3 ≤ Probability.eventProb (fun choice : Choice => Sat e choice.1) := by
    intro e hpotential
    obtain ⟨l, hsat, hgood⟩ :=
      claim34_exists_nonerroneous_local_of_potential
        (LocalSat e) (Err e) hpotential (hErr e)
    have htargetPerm := hperm e l hsat hgood
    have hlower :=
      prodCheckReassignmentChoices_hit_permissible_probability_lower_rho_div_three
        Ψ hwin a hρ_pos hρ_le_one hgap htargetPerm
    exact hlower.trans
      (Probability.eventProb_mono (fun choice hchoice => hhit e l choice hsat hgood hchoice))
  obtain ⟨choice, hchoice⟩ :=
    claim34_exists_reassignment_of_global_acceptance
      (Reassign := Choice) LocalSat (fun e (choice : Choice) => Sat e choice.1)
      hη_nonneg hp_pos hacc hfiber
  have hle :
      Probability.eventProb (fun e : Eq => Sat e choice.1) ≤
        (ρ / 3) * (γ - (Fintype.card Slot : ℝ) * ε) :=
    (hbaseline choice).trans hthreshold
  exact not_lt_of_ge hle hchoice

/-- Single-active-domain product-check Claim-3.4 core from a global
erroneous-reader bound over the generated `Eq × Local` sampler. Here the concrete reader
randomness is the generated conjunction sampler: the global erroneous mass is subtracted from
the global satisfied-conjunction mass, and then the same random-reassignment argument applies. -/
theorem claim34_productCheck_singleDomain_global_error_acceptance_le
    {n : ℕ} (Ψ : ProductCheckInput F n)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a : (prodCheckDomain F Ψ.d hwin).Assignment)
    {Eq Local : Type*} [Fintype Eq] [Nonempty Eq]
    [Fintype Local] [Nonempty Local]
    (LocalSat Err : Eq → Local → Prop)
    (Sat : Eq →
      LDF F (prodCheckDomain F Ψ.d hwin).dim
        (prodCheckDomain F Ψ.d hwin).upperDeg → Prop)
    (targetOfLocal : Eq → Local →
      LDF F (prodCheckDomain F Ψ.d hwin).dim
        (prodCheckDomain F Ψ.d hwin).upperDeg)
    {ρ ε γ σ : ℝ} (hρ_pos : 0 < ρ) (hρ_le_one : ρ ≤ 1)
    (hgap :
      (((prodCheckPermissibleLDFs Ψ hwin a ρ).card : ℝ) - 1) *
        (((prodCheckDomain F Ψ.d hwin).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤ ρ)
    (hErr : Probability.eventProb (fun sample : Eq × Local => Err sample.1 sample.2) ≤ ε)
    (hperm : ∀ (e : Eq) (l : Local),
      LocalSat e l → ¬ Err e l →
        (prodCheckDomain F Ψ.d hwin).IsPermissible ρ a (targetOfLocal e l))
    (hhit : ∀ (e : Eq) (l : Local)
      (choice : {g // g ∈ prodCheckReassignmentChoices Ψ hwin a ρ}),
      LocalSat e l → ¬ Err e l →
        choice.1 = targetOfLocal e l → Sat e choice.1)
    (hbaseline : ∀ choice : {g // g ∈ prodCheckReassignmentChoices Ψ hwin a ρ},
      Probability.eventProb (fun e : Eq => Sat e choice.1) ≤ σ)
    (hthreshold : σ ≤ (ρ / 3) * (γ - ε)) :
    Probability.eventProb (fun sample : Eq × Local => LocalSat sample.1 sample.2) ≤ γ := by
  classical
  by_contra hnot
  have hacc : γ < Probability.eventProb (fun sample : Eq × Local => LocalSat sample.1 sample.2) :=
    not_le.mp hnot
  have hp_pos : 0 < ρ / 3 := by positivity
  let Choice :=
    {g // g ∈ prodCheckReassignmentChoices Ψ hwin a ρ}
  have hChoice_nonempty : Nonempty Choice := by
    refine ⟨⟨LDF.zero (F := F) (prodCheckDomain F Ψ.d hwin).dim
      (prodCheckDomain F Ψ.d hwin).upperDeg, ?_⟩⟩
    exact zero_mem_prodCheckReassignmentChoices Ψ hwin a ρ
  let : Nonempty Choice := hChoice_nonempty
  have hfiber : ∀ (e : Eq) (l : Local), LocalSat e l → ¬ Err e l →
      ρ / 3 ≤ Probability.eventProb (fun choice : Choice => Sat e choice.1) := by
    intro e l hsat hnotErr
    have htargetPerm := hperm e l hsat hnotErr
    have hlower :=
      prodCheckReassignmentChoices_hit_permissible_probability_lower_rho_div_three
        Ψ hwin a hρ_pos hρ_le_one hgap htargetPerm
    exact hlower.trans
      (Probability.eventProb_mono (fun choice hchoice => hhit e l choice hsat hnotErr hchoice))
  obtain ⟨choice, hchoice⟩ :=
    claim34_exists_reassignment_of_global_acceptance_from_global_error
      (Reassign := Choice) LocalSat Err (fun e (choice : Choice) => Sat e choice.1)
      hp_pos hErr hacc hfiber
  have hle :
      Probability.eventProb (fun e : Eq => Sat e choice.1) ≤ (ρ / 3) * (γ - ε) :=
    (hbaseline choice).trans hthreshold
  exact not_lt_of_ge hle hchoice

/-- Concrete product-check plugged-system soundness from the single-domain
Claim-3.4 reassignment core. Here the generated conjunction space is explicitly
split as `(product-check equation, local-reader randomness)`.

For a fixed representation assignment, a nonerroneous accepting local sample
chooses a `ρ`-permissible LDF matching the reader outputs. The plugged-equation
identity then transports the satisfied local conjunction back to the underlying
`prodCheckSystem` equation for that LDF. Sampling from the canonical permissible
list plus zero fallback is exactly the random reassignment step of Claim 3.4. -/
theorem concreteTargetClaim34System_satFrac_le_of_productCheck_reassignment
    {n : ℕ} (Ψ : ProductCheckInput F n)
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    {Local : Type} [Fintype Local] [Nonempty Local]
    (R : ConcreteTargetReader
      (prodCheckDomain F Ψ.d hwin)
      ((prodCheckSystem Ψ hwin).EqIdx × Local)
      (productCheckQueryArity Ψ.queryArity))
    (ψ' : ((prodCheckSystem Ψ hwin).EqIdx × Local) → (R.Var → F) → Prop)
    (hxs : ∀ (e : (prodCheckSystem Ψ hwin).EqIdx) (l : Local)
      (i : Fin (productCheckQueryArity Ψ.queryArity)),
        R.xs (e, l) i = prodCheckFinQueryPoint Ψ e i)
    (hψ' : ∀ (e : (prodCheckSystem Ψ hwin).EqIdx) (l : Local) (A : R.Var → F),
      ψ' (e, l) A ↔
        prodCheckPluggedEvalFin Ψ e (fun i => R.evaluator (e, l) A i) = 0)
    (a' : (concreteTargetClaim34System R ψ').Assignment)
    {ρ ε γ σ : ℝ} (hρ_pos : 0 < ρ) (hρ_le_one : ρ ≤ 1)
    (hε_nonneg : 0 ≤ ε)
    (hgap :
      (((prodCheckPermissibleLDFs Ψ hwin (R.domainAssignment a'.core) ρ).card : ℝ) - 1) *
        (((prodCheckDomain F Ψ.d hwin).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤ ρ)
    (hErr : ∀ e : (prodCheckSystem Ψ hwin).EqIdx,
      Probability.eventProb (fun l : Local => R.isErroneous (e, l) ρ a'.core) ≤ ε)
    (hbaseline :
      ∀ choice :
        {g // g ∈ prodCheckReassignmentChoices Ψ hwin (R.domainAssignment a'.core) ρ},
        Probability.eventProb
          (fun e : (prodCheckSystem Ψ hwin).EqIdx =>
            (prodCheckSystem Ψ hwin).evalEq e (fun _ : Unit => choice.1)
              (fun _ => 0) = 0) ≤ σ)
    (hthreshold : σ ≤ (ρ / 3) * (γ - ε)) :
    @RestrictedEqSystem.Assignment.satFrac _ _ _ _
      (concreteTargetClaim34System_eqIdxFintype R ψ') a' ≤ γ := by
  classical
  let D := prodCheckDomain F Ψ.d hwin
  let Eq := (prodCheckSystem Ψ hwin).EqIdx
  have hEqNonempty : Nonempty (prodCheckSystem Ψ hwin).EqIdx := by
    exact Fintype.card_pos_iff.mp
      (Nat.pos_of_ne_zero (prodCheckSystem_card_ne_zero Ψ hwin))
  let : Nonempty (prodCheckSystem Ψ hwin).EqIdx := hEqNonempty
  let : Nonempty Eq := by
    dsimp [Eq]
    exact hEqNonempty
  let : Nonempty ((prodCheckSystem Ψ hwin).EqIdx × Local) := inferInstance
  let LocalSat : Eq → Local → Prop :=
    fun e l => R.accepts (e, l) a'.core ∧ ψ' (e, l) a'.core
  let Err : Eq → Unit → Local → Prop :=
    fun e _ l => R.isErroneous (e, l) ρ a'.core
  let Sat : Eq → LDF F D.dim D.upperDeg → Prop :=
    fun e f => (prodCheckSystem Ψ hwin).evalEq e (fun _ : Unit => f) (fun _ => 0) = 0
  let Good (e : Eq) (l : Local) : Prop :=
    R.accepts (e, l) a'.core ∧ ψ' (e, l) a'.core ∧
      ∀ _ : Unit, ¬ R.isErroneous (e, l) ρ a'.core
  have existsTarget :
      ∀ (e : Eq) (l : Local), Good e l →
        ∃ f : LDF F D.dim D.upperDeg,
          D.IsPermissible ρ (R.domainAssignment a'.core) f ∧
            ∀ i, R.evaluator (e, l) a'.core i = f.eval (R.xs (e, l) i) := by
    intro e l hgood
    rcases hgood with ⟨hacc, _hψ, hnotErr⟩
    by_contra hnone
    have herr : R.isErroneous (e, l) ρ a'.core := by
      refine ⟨hacc, ?_⟩
      intro f hf
      by_contra hnomismatch
      apply hnone
      refine ⟨f, hf, ?_⟩
      intro i
      by_contra hne
      exact hnomismatch ⟨i, hne⟩
    exact hnotErr () herr
  let targetOfLocal : Eq → Local → LDF F D.dim D.upperDeg :=
    fun e l =>
      if h : Good e l then Classical.choose (existsTarget e l h)
      else LDF.zero (F := F) D.dim D.upperDeg
  have target_spec :
      ∀ (e : Eq) (l : Local),
        LocalSat e l → (∀ j : Unit, ¬ Err e j l) →
          D.IsPermissible ρ (R.domainAssignment a'.core) (targetOfLocal e l) ∧
            ∀ i, R.evaluator (e, l) a'.core i =
              (targetOfLocal e l).eval (R.xs (e, l) i) := by
    intro e l hsat hgood
    have hGood : Good e l := ⟨hsat.1, hsat.2, hgood⟩
    dsimp [targetOfLocal]
    rw [dite_eq_left hGood]
    exact Classical.choose_spec (existsTarget e l hGood)
  have hcore :
      Probability.eventProb (fun sample : Eq × Local => LocalSat sample.1 sample.2) ≤ γ := by
    refine
      claim34_productCheck_singleDomain_global_acceptance_le
        Ψ hwin (R.domainAssignment a'.core)
        LocalSat Err Sat targetOfLocal hρ_pos hρ_le_one hε_nonneg hgap ?_ ?_ ?_
        hbaseline ?_
    · intro e j
      cases j
      exact hErr e
    · intro e l hsat hgood
      exact (target_spec e l hsat hgood).1
    · intro e l choice hsat hgood hchoice
      have hmatch_target := (target_spec e l hsat hgood).2
      have hmatch_choice :
          ∀ i, R.evaluator (e, l) a'.core i = choice.1.eval (R.xs (e, l) i) := by
        intro i
        rw [hchoice]
        exact hmatch_target i
      have hplug :
          prodCheckPluggedEvalFin Ψ e (fun i => R.evaluator (e, l) a'.core i) = 0 :=
        (hψ' e l a'.core).mp hsat.2
      exact concreteTargetProductCheck_evalEq_eq_zero_of_pluggedEvalFin
        Ψ hwin R (e, l) a'.core e (hxs e l) choice.1 (fun _ => 0)
        hmatch_choice hplug
    · simpa using hthreshold
  rw [concreteTargetClaim34System_satFrac_eq R ψ' a']
  simpa [LocalSat, Eq] using hcore

/-- The uniform equation-event probability of a fixed active LDF assignment is
exactly the `satFrac` of the corresponding `prodCheckSystem` assignment. This
turns the baseline side of Claim 3.4 from an event bound into the paper's
ordinary system-value bound. -/
theorem prodCheckSystem_eventProb_evalEq_eq_zero_le_of_satFrac_bound
    {n : ℕ} (Ψ : ProductCheckInput F n)
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (f : LDF F (prodCheckDomain F Ψ.d hwin).dim
      (prodCheckDomain F Ψ.d hwin).upperDeg)
    (core : Fin 3 → F) {σ : ℝ}
    (hfar : ∀ a : (prodCheckSystem Ψ hwin).Assignment, a.satFrac ≤ σ) :
    Probability.eventProb
      (fun e : (prodCheckSystem Ψ hwin).EqIdx =>
        (prodCheckSystem Ψ hwin).evalEq e (fun _ : Unit => f) core = 0) ≤ σ := by
  classical
  let a : (prodCheckSystem Ψ hwin).Assignment :=
    { active := fun _ : Unit => f, core := core }
  have hsat :
      a.satFrac =
        Probability.eventProb
          (fun e : (prodCheckSystem Ψ hwin).EqIdx =>
            (prodCheckSystem Ψ hwin).evalEq e (fun _ : Unit => f) core = 0) := by
    unfold RestrictedEqSystem.Assignment.satFrac
    rw [dite_eq_right (prodCheckSystem_card_ne_zero Ψ hwin)]
    rw [DHK.eventProb_eq_card_filter_div]
    simp [a]
    congr
  calc
    Probability.eventProb
        (fun e : (prodCheckSystem Ψ hwin).EqIdx =>
          (prodCheckSystem Ψ hwin).evalEq e (fun _ : Unit => f) core = 0) =
      a.satFrac := hsat.symm
    _ ≤ σ := hfar a

/-- Concrete product-check plugged-system soundness from the hypothesis that `prodCheckSystem`
is far (`satFrac ≤ σ` for every assignment). This is the system-level
form of `concreteTargetClaim34System_satFrac_le_of_productCheck_reassignment`:
the baseline reassignment bound is proved from `satFrac ≤ σ`, not supplied as a
separate probability assumption. -/
theorem concreteTargetClaim34System_satFrac_le_of_productCheck_far_reassignment
    {n : ℕ} (Ψ : ProductCheckInput F n)
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    {Local : Type} [Fintype Local] [Nonempty Local]
    (R : ConcreteTargetReader
      (prodCheckDomain F Ψ.d hwin)
      ((prodCheckSystem Ψ hwin).EqIdx × Local)
      (productCheckQueryArity Ψ.queryArity))
    (ψ' : ((prodCheckSystem Ψ hwin).EqIdx × Local) → (R.Var → F) → Prop)
    (hxs : ∀ (e : (prodCheckSystem Ψ hwin).EqIdx) (l : Local)
      (i : Fin (productCheckQueryArity Ψ.queryArity)),
        R.xs (e, l) i = prodCheckFinQueryPoint Ψ e i)
    (hψ' : ∀ (e : (prodCheckSystem Ψ hwin).EqIdx) (l : Local) (A : R.Var → F),
      ψ' (e, l) A ↔
        prodCheckPluggedEvalFin Ψ e (fun i => R.evaluator (e, l) A i) = 0)
    (a' : (concreteTargetClaim34System R ψ').Assignment)
    {ρ ε γ σ : ℝ} (hρ_pos : 0 < ρ) (hρ_le_one : ρ ≤ 1)
    (hε_nonneg : 0 ≤ ε)
    (hgap :
      (((prodCheckPermissibleLDFs Ψ hwin (R.domainAssignment a'.core) ρ).card : ℝ) - 1) *
        (((prodCheckDomain F Ψ.d hwin).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤ ρ)
    (hErr : ∀ e : (prodCheckSystem Ψ hwin).EqIdx,
      Probability.eventProb (fun l : Local => R.isErroneous (e, l) ρ a'.core) ≤ ε)
    (hfar : ∀ b : (prodCheckSystem Ψ hwin).Assignment, b.satFrac ≤ σ)
    (hthreshold : σ ≤ (ρ / 3) * (γ - ε)) :
    @RestrictedEqSystem.Assignment.satFrac _ _ _ _
      (concreteTargetClaim34System_eqIdxFintype R ψ') a' ≤ γ := by
  refine
    concreteTargetClaim34System_satFrac_le_of_productCheck_reassignment
      Ψ hwin R ψ' hxs hψ' a' hρ_pos hρ_le_one hε_nonneg hgap hErr ?_
      hthreshold
  intro choice
  exact prodCheckSystem_eventProb_evalEq_eq_zero_le_of_satFrac_bound
    Ψ hwin choice.1 (fun _ => 0) hfar

/-- Concrete product-check plugged-system soundness from the hypothesis that `prodCheckSystem`
is far and the reader's aggregate `(ρ, ε)` soundness over
the generated `Eq × Local` sampler.

In the proof, a satisfied nonerroneous generated conjunction supplies a permissible LDF matching
the reader outputs, the plugged equation transports to the represented product-check equation,
and the global erroneous-reader mass is subtracted once. -/
theorem concreteTargetClaim34System_satFrac_le_of_productCheck_far_global_reassignment
    {n : ℕ} (Ψ : ProductCheckInput F n)
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    {Local : Type} [Fintype Local] [Nonempty Local]
    (R : ConcreteTargetReader
      (prodCheckDomain F Ψ.d hwin)
      ((prodCheckSystem Ψ hwin).EqIdx × Local)
      (productCheckQueryArity Ψ.queryArity))
    (ψ' : ((prodCheckSystem Ψ hwin).EqIdx × Local) → (R.Var → F) → Prop)
    (hxs : ∀ (e : (prodCheckSystem Ψ hwin).EqIdx) (l : Local)
      (i : Fin (productCheckQueryArity Ψ.queryArity)),
        R.xs (e, l) i = prodCheckFinQueryPoint Ψ e i)
    (hψ' : ∀ (e : (prodCheckSystem Ψ hwin).EqIdx) (l : Local) (A : R.Var → F),
      ψ' (e, l) A ↔
        prodCheckPluggedEvalFin Ψ e (fun i => R.evaluator (e, l) A i) = 0)
    (a' : (concreteTargetClaim34System R ψ').Assignment)
    {ρ ε γ σ : ℝ} (hρ_pos : 0 < ρ) (hρ_le_one : ρ ≤ 1)
    (hgap :
      (((prodCheckPermissibleLDFs Ψ hwin (R.domainAssignment a'.core) ρ).card : ℝ) - 1) *
        (((prodCheckDomain F Ψ.d hwin).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤ ρ)
    (hsound : R.isSound ρ ε)
    (hfar : ∀ b : (prodCheckSystem Ψ hwin).Assignment, b.satFrac ≤ σ)
    (hthreshold : σ ≤ (ρ / 3) * (γ - ε)) :
    @RestrictedEqSystem.Assignment.satFrac _ _ _ _
      (concreteTargetClaim34System_eqIdxFintype R ψ') a' ≤ γ := by
  classical
  let D := prodCheckDomain F Ψ.d hwin
  let Eq := (prodCheckSystem Ψ hwin).EqIdx
  have hEqNonempty : Nonempty (prodCheckSystem Ψ hwin).EqIdx := by
    exact Fintype.card_pos_iff.mp
      (Nat.pos_of_ne_zero (prodCheckSystem_card_ne_zero Ψ hwin))
  let : Nonempty (prodCheckSystem Ψ hwin).EqIdx := hEqNonempty
  let : Nonempty Eq := by
    dsimp [Eq]
    exact hEqNonempty
  let : Nonempty ((prodCheckSystem Ψ hwin).EqIdx × Local) := inferInstance
  let LocalSat : Eq → Local → Prop :=
    fun e l => R.accepts (e, l) a'.core ∧ ψ' (e, l) a'.core
  let Err : Eq → Local → Prop :=
    fun e l => R.isErroneous (e, l) ρ a'.core
  let Sat : Eq → LDF F D.dim D.upperDeg → Prop :=
    fun e f => (prodCheckSystem Ψ hwin).evalEq e (fun _ : Unit => f) (fun _ => 0) = 0
  let Good (e : Eq) (l : Local) : Prop :=
    R.accepts (e, l) a'.core ∧ ψ' (e, l) a'.core ∧
      ¬ R.isErroneous (e, l) ρ a'.core
  have existsTarget :
      ∀ (e : Eq) (l : Local), Good e l →
        ∃ f : LDF F D.dim D.upperDeg,
          D.IsPermissible ρ (R.domainAssignment a'.core) f ∧
            ∀ i, R.evaluator (e, l) a'.core i = f.eval (R.xs (e, l) i) := by
    intro e l hgood
    rcases hgood with ⟨hacc, _hψ, hnotErr⟩
    by_contra hnone
    have herr : R.isErroneous (e, l) ρ a'.core := by
      refine ⟨hacc, ?_⟩
      intro f hf
      by_contra hnomismatch
      apply hnone
      refine ⟨f, hf, ?_⟩
      intro i
      by_contra hne
      exact hnomismatch ⟨i, hne⟩
    exact hnotErr herr
  let targetOfLocal : Eq → Local → LDF F D.dim D.upperDeg :=
    fun e l =>
      if h : Good e l then Classical.choose (existsTarget e l h)
      else LDF.zero (F := F) D.dim D.upperDeg
  have target_spec :
      ∀ (e : Eq) (l : Local),
        LocalSat e l → ¬ Err e l →
          D.IsPermissible ρ (R.domainAssignment a'.core) (targetOfLocal e l) ∧
            ∀ i, R.evaluator (e, l) a'.core i =
              (targetOfLocal e l).eval (R.xs (e, l) i) := by
    intro e l hsat hnotErr
    have hGood : Good e l := ⟨hsat.1, hsat.2, hnotErr⟩
    dsimp [targetOfLocal]
    rw [dite_eq_left hGood]
    exact Classical.choose_spec (existsTarget e l hGood)
  have hcore :
      Probability.eventProb (fun sample : Eq × Local => LocalSat sample.1 sample.2) ≤ γ := by
    refine
      claim34_productCheck_singleDomain_global_error_acceptance_le
        (ε := ε) (γ := γ) (σ := σ)
        Ψ hwin (R.domainAssignment a'.core)
        LocalSat Err Sat targetOfLocal hρ_pos hρ_le_one hgap ?_ ?_ ?_
        ?_ ?_
    · exact hsound a'.core
    · intro e l hsat hnotErr
      exact (target_spec e l hsat hnotErr).1
    · intro e l choice hsat hnotErr hchoice
      have hmatch_target := (target_spec e l hsat hnotErr).2
      have hmatch_choice :
          ∀ i, R.evaluator (e, l) a'.core i = choice.1.eval (R.xs (e, l) i) := by
        intro i
        rw [hchoice]
        exact hmatch_target i
      have hplug :
          prodCheckPluggedEvalFin Ψ e (fun i => R.evaluator (e, l) a'.core i) = 0 :=
        (hψ' e l a'.core).mp hsat.2
      exact concreteTargetProductCheck_evalEq_eq_zero_of_pluggedEvalFin
        Ψ hwin R (e, l) a'.core e (hxs e l) choice.1 (fun _ => 0)
        hmatch_choice hplug
    · intro choice
      exact prodCheckSystem_eventProb_evalEq_eq_zero_le_of_satFrac_bound
        Ψ hwin choice.1 (fun _ => 0) hfar
    · simpa using hthreshold
  rw [concreteTargetClaim34System_satFrac_eq R ψ' a']
  simpa [LocalSat, Eq] using hcore

omit [Fintype F] [DecidableEq F] in
/-- `restrictSecondHalf` is functorial in `.poly`: equal polynomials give equal
restrictions. -/
theorem LDF.restrictSecondHalf_poly_congr {d R : ℕ}
    {f g : LDF F (d + d) R} (h : f.poly = g.poly) (xI : Fin d → F) :
    (f.restrictSecondHalf xI).poly = (g.restrictSecondHalf xI).poly := by
  unfold LDF.restrictSecondHalf LDF.comp
  simp only [h]

omit [Fintype F] [DecidableEq F] in
/-- `doubleProduct` is functorial in `.poly`. -/
theorem LDF.doubleProduct_poly_congr {d R : ℕ}
    {f g : LDF F d R} (h : f.poly = g.poly) :
    (f.doubleProduct).poly = (g.doubleProduct).poly := by
  unfold LDF.doubleProduct LDF.mul LDF.firstHalf LDF.secondHalf LDF.comp
  simp only [h]

/-- **The pass-fraction event is poly-only.** If `f.poly = g.poly`, the
self-product-test event sets coincide, so their pass-fractions are equal. -/
theorem permPass_event_transport {n : ℕ} (Ψ : ProductCheckInput F n) {R : ℕ}
    (f g : LDF F (Ψ.d + Ψ.d) R) (hpoly : f.poly = g.poly) :
    Probability.eventProb (fun x : Fin (Ψ.d + Ψ.d) → F =>
        f.eval x = ((f.restrictSecondHalf Ψ.xI).doubleProduct).eval x) =
      Probability.eventProb (fun x : Fin (Ψ.d + Ψ.d) → F =>
        g.eval x = ((g.restrictSecondHalf Ψ.xI).doubleProduct).eval x) := by
  classical
  congr 1
  funext x
  have hfg : f.eval x = g.eval x := LDF.eval_eq_of_poly_eq hpoly x
  have hprod : ((f.restrictSecondHalf Ψ.xI).doubleProduct).eval x =
      ((g.restrictSecondHalf Ψ.xI).doubleProduct).eval x :=
    LDF.eval_eq_of_poly_eq
      (LDF.doubleProduct_poly_congr (LDF.restrictSecondHalf_poly_congr hpoly Ψ.xI)) x
  rw [hfg, hprod]

omit [Fintype F] in
/-- **arithEval is eval-only.** Equal-evaluation LDFs give equal arithmetizations. -/
theorem arithEval_eval_congr {n : ℕ} (Ψ : ProductCheckInput F n) {R : ℕ}
    (f g : LDF F (Ψ.d + Ψ.d) R) (heval : ∀ x, f.eval x = g.eval x)
    (e : Ψ.EqIn) : Ψ.arithEval e f = Ψ.arithEval e g := by
  unfold ProductCheckInput.arithEval
  congr 1
  · congr 1
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [heval]
  · refine Finset.sum_congr rfl (fun u _ => ?_)
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [heval]

end PermPassTransport

/-! ### Claim 3.4 numerics and product-check transport

The facts assembled in `paperClaim34ConcreteProductCheckData_of_reader`: the §5.6 recovery
threshold, the far-ness transport from `prodCheckInputSystem` to `prodCheckSystem`, and the
random-reassignment soundness bound for a concrete CR/LDF reader. -/

section PaperClaim34

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ### Reader-gap / `|F|^{-5/8}` reconciliation

The reader/Claim-3.4 exponent is `α = (1−c₂)cg/k` with
`cg < 1/2`, `k > 1`, `c₂ ∈ (0,1)`, so `α < 1/(2k) < 1/2 < 5/8`, and the regime is
nonempty. `regime_reconcile` compares the two thresholds: at `1 < |F|` and
`α < 5/8`, the heavyFrac-threshold at exponent `5/8` is strictly below the one at
the reader exponent `α`. So feasibility at the reader gap `|F|^{-α}` implies heavyFrac
above the `|F|^{-5/8}` threshold the product check uses. The threshold is non-vacuous
(`heavyFrac ∈ [0,1]`, `|F|^{-5/8} < 1`). -/

/-- **Reader-gap reconciliation.** For `1 < |F|` and `α < 5/8`, the
`|F|^{-5/8}` heavyFrac-threshold is strictly below the `|F|^{-α}` one:
`|F|^{-5/8}·(1−1/|F|) + 1/|F| < |F|^{-α}·(1−1/|F|) + 1/|F|`. Proved from
`Real.rpow_lt_rpow_left_iff` (`|F|^{-5/8} < |F|^{-α} ⟺ α < 5/8`), multiplied by
`(1−1/|F|) > 0`. -/
theorem regime_reconcile (q α : ℝ) (hq : 1 < q) (hα58 : α < 5 / 8) :
    q ^ (-(5 : ℝ) / 8) * (1 - 1 / q) + 1 / q <
      q ^ (-α) * (1 - 1 / q) + 1 / q := by
  have hqpos : (0 : ℝ) < q := by linarith
  have hbase : q ^ (-(5 : ℝ) / 8) < q ^ (-α) := by
    rw [Real.rpow_lt_rpow_left_iff hq]; linarith
  have hone : 0 < 1 - 1 / q := by
    have : 1 / q < 1 := by rw [div_lt_one hqpos]; exact hq
    linarith
  have := mul_lt_mul_of_pos_right hbase hone
  linarith

/-- **The in-regime baseline-threshold reconciliation (§3.7).** With
field size `q = |F|` and biased-set size `s < q^{3/8}` (the paper's regime before
amplification collapses the gap to `2/q`), the baseline far-ness
ceiling `(s-1)/q` is strictly below the `|F|^{-5/8}` satisfied-fraction threshold:
`(s-1)/q < q^{-5/8}`, using `q^{3/8}/q = q^{-5/8}`. -/
theorem noTransport_threshold_inRegime (q s : ℝ) (hq : 1 < q)
    (hs : s < q ^ ((3 : ℝ) / 8)) :
    (s - 1) / q < q ^ (-(5 : ℝ) / 8) := by
  have hqpos : (0 : ℝ) < q := by linarith
  -- `q^{-5/8} = q^{3/8} / q` since `3/8 - 1 = -5/8`.
  have hexp : q ^ (-(5 : ℝ) / 8) = q ^ ((3 : ℝ) / 8) / q := by
    rw [eq_div_iff (ne_of_gt hqpos)]
    nth_rewrite 2 [← Real.rpow_one q]
    rw [← Real.rpow_add hqpos]
    norm_num
  rw [hexp, div_lt_div_iff_of_pos_right hqpos]
  linarith [hs]

/-- **The collapsed-threshold (`2/|F|`) reconciliation (§3.7).** When the baseline far-system
has been driven to the amplified threshold `2/q` (the `s - 1 = 2` case of
`noTransport_threshold_inRegime`), the `|F|^{-5/8}` satisfied-fraction threshold
is strictly above it: `2/q < q^{-5/8}`, using `q^{3/8}/q = q^{-5/8}` and the hypothesis
`2 < q^{3/8}` (which holds for the paper's large fields `|F| = 2^{log^β n}`).
This is the threshold that makes the `|F|^{-5/8}` recovery bound contradict
`2/|F|`-farness once the far-system coincides with `prodCheckInputSystem Ψ`. -/
theorem noTransport_threshold_2pow (q : ℝ) (hq38 : 2 < q ^ ((3 : ℝ) / 8))
    (hqpos : 0 < q) :
    2 / q < q ^ (-(5 : ℝ) / 8) := by
  have hexp : q ^ (-(5 : ℝ) / 8) = q ^ ((3 : ℝ) / 8) / q := by
    rw [eq_div_iff (ne_of_gt hqpos)]
    nth_rewrite 2 [← Real.rpow_one q]
    rw [← Real.rpow_add hqpos]
    norm_num
  rw [hexp, div_lt_div_iff_of_pos_right hqpos]
  exact hq38

/-- **The regime condition for `noTransport_threshold_2pow`.** The required
`2 < q^{3/8}` follows from the field condition `2 < q^{1/8}` (the hypothesis `hcard`
elsewhere): `q^{3/8} = (q^{1/8})^3 > 2^3 = 8 > 2`. -/
theorem cube_root_gt_two_of_eighth_root_gt_two (q : ℝ)
    (hq18 : 2 < q ^ ((1 : ℝ) / 8)) (hqpos : 0 < q) :
    2 < q ^ ((3 : ℝ) / 8) := by
  have h3 : q ^ ((3 : ℝ) / 8) = (q ^ ((1 : ℝ) / 8)) ^ 3 := by
    rw [← Real.rpow_natCast (q ^ ((1 : ℝ) / 8)) 3, ← Real.rpow_mul (le_of_lt hqpos)]
    norm_num
  rw [h3]
  have hb : (0 : ℝ) < q ^ ((1 : ℝ) / 8) := by positivity
  nlinarith [hq18, hb, sq_nonneg (q ^ ((1 : ℝ) / 8))]

/-- Sharp version of `cube_root_gt_two_of_eighth_root_gt_two`: the paper
large-field condition `2 < q^(1/8)` gives `8 < q^(3/8)`. -/
theorem cube_root_gt_eight_of_eighth_root_gt_two (q : ℝ)
    (hq18 : 2 < q ^ ((1 : ℝ) / 8)) (hqpos : 0 < q) :
    8 < q ^ ((3 : ℝ) / 8) := by
  have h3 : q ^ ((3 : ℝ) / 8) = (q ^ ((1 : ℝ) / 8)) ^ 3 := by
    rw [← Real.rpow_natCast (q ^ ((1 : ℝ) / 8)) 3, ← Real.rpow_mul (le_of_lt hqpos)]
    norm_num
  rw [h3]
  have hb : (0 : ℝ) < q ^ ((1 : ℝ) / 8) := by positivity
  nlinarith [hq18, hb, sq_nonneg (q ^ ((1 : ℝ) / 8))]

/-- The product-check recovery threshold appearing in §5.6:
`|F|^{-5/8} · (1 - 1/|F|) + 1/|F|`. Above this threshold,
`prodCheckSystem_passFraction_ge58_of_satFrac_gt` and
`prodCheck_recovered_satFrac_gt58` recover a high-satisfaction input assignment. -/
def prodCheckRecoveryThreshold (F : Type) [Fintype F] : ℝ :=
  (Fintype.card F : ℝ) ^ (-(5 : ℝ) / 8) *
      (1 - 1 / (Fintype.card F : ℝ)) +
    1 / (Fintype.card F : ℝ)

omit [DecidableEq F] in
/-- Split the product-check recovery threshold into the two numerical
conditions that appear in the final Claim 3.4 margin (§5.6): one term controls the
`|F|^{-5/8}` heavy-code threshold, the other the `1 / |F|` averaging loss. -/
theorem prodCheckRecoveryThreshold_le_of_halves
    {ρ ε γ : ℝ}
    (hpow :
      (Fintype.card F : ℝ) ^ (-(5 : ℝ) / 8) ≤
        (ρ / 6) * (γ - ε))
    (hinv :
      1 / (Fintype.card F : ℝ) ≤
        (ρ / 6) * (γ - ε)) :
    prodCheckRecoveryThreshold F ≤ (ρ / 3) * (γ - ε) := by
  let q : ℝ := Fintype.card F
  have hqpos_nat : 0 < Fintype.card F := Fintype.card_pos
  have hqpos : 0 < q := by
    dsimp [q]
    exact_mod_cast hqpos_nat
  have ht_nonneg : 0 ≤ q ^ (-(5 : ℝ) / 8) :=
    Real.rpow_nonneg hqpos.le _
  have hinv_nonneg : 0 ≤ 1 / q := by
    positivity
  have hfactor : 1 - 1 / q ≤ 1 := by
    linarith
  have hfirst : q ^ (-(5 : ℝ) / 8) * (1 - 1 / q) ≤
      q ^ (-(5 : ℝ) / 8) := by
    calc
      q ^ (-(5 : ℝ) / 8) * (1 - 1 / q) ≤
          q ^ (-(5 : ℝ) / 8) * 1 :=
        mul_le_mul_of_nonneg_left hfactor ht_nonneg
      _ = q ^ (-(5 : ℝ) / 8) := by ring
  calc
    prodCheckRecoveryThreshold F =
        q ^ (-(5 : ℝ) / 8) * (1 - 1 / q) + 1 / q := by
      rfl
    _ ≤ q ^ (-(5 : ℝ) / 8) + 1 / q := by
      exact add_le_add hfirst (le_refl _)
    _ ≤ (ρ / 6) * (γ - ε) + (ρ / 6) * (γ - ε) := by
      exact add_le_add hpow hinv
    _ = (ρ / 3) * (γ - ε) := by
      ring

/-- The `|F|^{-5/8}` part of the product-check recovery threshold is below
one eighth of the `ρ = |F|^{-1/8}` Claim 3.4 margin whenever
`α ≤ 1/8`. -/
theorem rpow_neg_five_eighth_le_eighth_margin (q α : ℝ)
    (hq : 1 < q) (hq38 : 8 < q ^ ((3 : ℝ) / 8)) (hα : α ≤ 1 / 8) :
    q ^ (-(5 : ℝ) / 8) ≤ q ^ (-(1 : ℝ) / 8 - α) / 8 := by
  have hqpos : 0 < q := by linarith
  have hexp_le : (3 : ℝ) / 8 ≤ 1 / 2 - α := by
    linarith
  have hpow_le : q ^ ((3 : ℝ) / 8) ≤ q ^ (1 / 2 - α) :=
    Real.rpow_le_rpow_of_exponent_le hq.le hexp_le
  have h8 : 8 < q ^ (1 / 2 - α) := hq38.trans_le hpow_le
  have hnonneg : 0 ≤ q ^ (-(5 : ℝ) / 8) := Real.rpow_nonneg hqpos.le _
  have hmul :
      8 * q ^ (-(5 : ℝ) / 8) ≤ q ^ (1 / 2 - α) * q ^ (-(5 : ℝ) / 8) :=
    mul_le_mul_of_nonneg_right h8.le hnonneg
  have hprod :
      q ^ (1 / 2 - α) * q ^ (-(5 : ℝ) / 8) =
        q ^ (-(1 : ℝ) / 8 - α) := by
    rw [← Real.rpow_add hqpos]
    congr 1
    ring
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
  rw [mul_comm]
  rwa [hprod] at hmul

/-- The `1/|F|` part of the product-check recovery threshold is below one
eighth of the `ρ = |F|^{-1/8}` Claim 3.4 margin whenever `α ≤ 1/2`. -/
theorem inv_le_eighth_margin (q α : ℝ)
    (hq : 1 < q) (hq38 : 8 < q ^ ((3 : ℝ) / 8)) (hα : α ≤ 1 / 2) :
    1 / q ≤ q ^ (-(1 : ℝ) / 8 - α) / 8 := by
  have hqpos : 0 < q := by linarith
  have hexp_le : (3 : ℝ) / 8 ≤ 7 / 8 - α := by
    linarith
  have hpow_le : q ^ ((3 : ℝ) / 8) ≤ q ^ (7 / 8 - α) :=
    Real.rpow_le_rpow_of_exponent_le hq.le hexp_le
  have h8 : 8 < q ^ (7 / 8 - α) := hq38.trans_le hpow_le
  have hnonneg : 0 ≤ q ^ (-(1 : ℝ)) := Real.rpow_nonneg hqpos.le _
  have hmul :
      8 * q ^ (-(1 : ℝ)) ≤ q ^ (7 / 8 - α) * q ^ (-(1 : ℝ)) :=
    mul_le_mul_of_nonneg_right h8.le hnonneg
  have hprod :
      q ^ (7 / 8 - α) * q ^ (-(1 : ℝ)) =
        q ^ (-(1 : ℝ) / 8 - α) := by
    rw [← Real.rpow_add hqpos]
    congr 1
    ring
  rw [show 1 / q = q ^ (-(1 : ℝ)) by rw [Real.rpow_neg_one, one_div]]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
  rw [mul_comm]
  rwa [hprod] at hmul

/-- Concrete Claim 3.4 threshold numerics for the choice
`ρ = |F|^{-1/8}` and `α = crClaim34Alpha K`. Once the CR reader error has been
absorbed to at most one quarter of the target `|F|^{-α}` gap, the whole
product-check recovery threshold is below the random-reassignment margin. -/
theorem prodCheckRecoveryThreshold_le_eighthClaim34Margin
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (K : ℕ) {ε : ℝ}
    (hε : ε ≤ (1 / 4) *
      ((Fintype.card F : ℝ) ^ (-crClaim34Alpha K))) :
    prodCheckRecoveryThreshold F ≤
      (((Fintype.card F : ℝ) ^ (-(1 : ℝ) / 8)) / 3) *
        ((Fintype.card F : ℝ) ^ (-crClaim34Alpha K) - ε) := by
  let q : ℝ := Fintype.card F
  let α : ℝ := crClaim34Alpha K
  let ρ : ℝ := q ^ (-(1 : ℝ) / 8)
  let γ : ℝ := q ^ (-α)
  have hq : 1 < q := by
    dsimp [q]
    exact prodCheck_fieldCard_gt_one_of_card_eighth_gt_two F hcard
  have hqpos : 0 < q := by linarith
  have hq38 : 8 < q ^ ((3 : ℝ) / 8) := by
    dsimp [q]
    exact cube_root_gt_eight_of_eighth_root_gt_two
      (Fintype.card F : ℝ) hcard (by exact_mod_cast Fintype.card_pos)
  have hα18 : α ≤ 1 / 8 := by
    dsimp [α, crClaim34Alpha]
    have h := crExponent_le_one_third K
    linarith
  have hα12 : α ≤ 1 / 2 := by linarith
  have hγ_nonneg : 0 ≤ γ := Real.rpow_nonneg hqpos.le _
  have hmargin : (3 / 4) * γ ≤ γ - ε := by
    dsimp [γ, α, q] at hε ⊢
    linarith
  have hρ_nonneg : 0 ≤ ρ := Real.rpow_nonneg hqpos.le _
  have hlower :
      (ρ / 8) * γ ≤ (ρ / 6) * (γ - ε) := by
    calc
      (ρ / 8) * γ = (ρ / 6) * ((3 / 4) * γ) := by ring
      _ ≤ (ρ / 6) * (γ - ε) := by
        exact mul_le_mul_of_nonneg_left hmargin (by positivity)
  have hργ :
      (ρ / 8) * γ = q ^ (-(1 : ℝ) / 8 - α) / 8 := by
    dsimp [ρ, γ]
    calc
      q ^ (-(1 : ℝ) / 8) / 8 * q ^ (-α) =
          (q ^ (-(1 : ℝ) / 8) * q ^ (-α)) / 8 := by
        ring
      _ = q ^ (-(1 : ℝ) / 8 - α) / 8 := by
        rw [← Real.rpow_add hqpos]
        ring_nf
  refine prodCheckRecoveryThreshold_le_of_halves ?_ ?_
  · calc
      (Fintype.card F : ℝ) ^ (-(5 : ℝ) / 8)
          = q ^ (-(5 : ℝ) / 8) := rfl
      _ ≤ q ^ (-(1 : ℝ) / 8 - α) / 8 :=
        rpow_neg_five_eighth_le_eighth_margin q α hq hq38 hα18
      _ = (ρ / 8) * γ := hργ.symm
      _ ≤ (ρ / 6) * (γ - ε) := hlower
      _ = (((Fintype.card F : ℝ) ^ (-(1 : ℝ) / 8)) / 6) *
          ((Fintype.card F : ℝ) ^ (-crClaim34Alpha K) - ε) := by
        rfl
  · calc
      1 / (Fintype.card F : ℝ)
          = 1 / q := rfl
      _ ≤ q ^ (-(1 : ℝ) / 8 - α) / 8 :=
        inv_le_eighth_margin q α hq hq38 hα12
      _ = (ρ / 8) * γ := hργ.symm
      _ ≤ (ρ / 6) * (γ - ε) := hlower
      _ = (((Fintype.card F : ℝ) ^ (-(1 : ℝ) / 8)) / 6) *
          ((Fintype.card F : ℝ) ^ (-crClaim34Alpha K) - ε) := by
        rfl

/-- **Product-check no-high-reassignment bound (§5.6, contrapositive of
Proposition 5.11 / the product-check soundness paragraph).** If the original
product-check input system is `2 / |F|`-far, then no feasible assignment of the
generated product-check system can exceed the `|F|^{-5/8}` recovery threshold.

This is the upper bound used in Claim 3.4's random-reassignment argument. It is derived from
the recovery theorem `prodCheck_recovered_satFrac_gt58` and the threshold
`2 / |F| < |F|^{-5/8}`, not assumed as far-ness of `prodCheckSystem`. -/
theorem prodCheckSystem_satFrac_le_recoveryThreshold_of_input_far
    {n : ℕ} (Ψ : ProductCheckInput F n)
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (hfar : ∀ a : (prodCheckInputSystem Ψ).Assignment,
      a.satFrac ≤ 2 / (Fintype.card F : ℝ))
    (a' : (prodCheckSystem Ψ hwin).Assignment) :
    a'.satFrac ≤ prodCheckRecoveryThreshold F := by
  classical
  by_contra hnot
  have hgt : prodCheckRecoveryThreshold F < a'.satFrac :=
    not_le.mp hnot
  unfold prodCheckRecoveryThreshold at hgt
  have hF : 1 < (Fintype.card F : ℝ) :=
    prodCheck_fieldCard_gt_one_of_card_eighth_gt_two F hcard
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith [hF]
  have hR :
      ((((prodCheckDomain F Ψ.d hwin).upperDeg * 1) * 1 +
        ((prodCheckDomain F Ψ.d hwin).upperDeg * 1) * 1 : ℕ) : ℝ) ≤
        2 * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 4) := by
    have hub := prodCheckDomain_upper_deg_bound F Ψ.d hwin
    have hnn : (0 : ℝ) ≤ ((prodCheckDomain F Ψ.d hwin).upperDeg : ℝ) := by
      positivity
    push_cast
    ring_nf
    nlinarith [hub, hnn]
  have hpf := prodCheckSystem_passFraction_ge58_of_satFrac_gt Ψ hwin a' hgt hF
  have hrecovered :=
    prodCheck_recovered_satFrac_gt58 Ψ hwin a' hcard hR hpf hgt hF
  have hq38 : 2 < (Fintype.card F : ℝ) ^ ((3 : ℝ) / 8) :=
    cube_root_gt_two_of_eighth_root_gt_two (Fintype.card F : ℝ) hcard hqpos
  have hthr : 2 / (Fintype.card F : ℝ) <
      (Fintype.card F : ℝ) ^ (-(5 : ℝ) / 8) :=
    noTransport_threshold_2pow (Fintype.card F : ℝ) hq38 hqpos
  have hupper := hfar (prodCheckRecovered Ψ hwin a')
  exact not_lt_of_ge hupper (lt_trans hthr hrecovered)

/-- The Lemma 5.6 recovery bound specialized to a quadratic source `QSystem` (the
`QS_p` systems of Håstad–Phillips–Safra).  The
principal-cube source theorem supplies the exact `2 / |F|` premise required by
the generic recovery contrapositive, so the original source far-ness applies
to the first product-check output. -/
theorem prodCheckSystem_satFrac_le_recoveryThreshold_of_QSystem_satFrac_le
    {p n s m : ℕ} [Fact p.Prime] (Q : QSystem p n s) {ε : ℝ}
    (B : BiasedSet p s ε) (C : PrincipalCube (F := ZMod p) n m)
    (hs : 0 < s) (hε : ε ≤ 1 / (p : ℝ))
    (hfar : ∀ A : Fin n → ZMod p, Q.satFrac A ≤ 2 / (p : ℝ))
    (hcard : 2 < (Fintype.card (ZMod p) : ℝ) ^ ((1 : ℝ) / 8))
    (hwin : ⌈(Fintype.card (ZMod p) : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card (ZMod p) : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a' : (prodCheckSystem
      (productCheckInputOfQSystemOnPrincipalCube Q B C) hwin).Assignment) :
    a'.satFrac ≤ prodCheckRecoveryThreshold (ZMod p) := by
  apply prodCheckSystem_satFrac_le_recoveryThreshold_of_input_far
    (productCheckInputOfQSystemOnPrincipalCube Q B C) hcard hwin ?_ a'
  intro a
  exact productCheckInputOfQSystemOnPrincipalCube_satFrac_le_two_div_card_of_satFrac_le
    Q B C hs hε hfar a

/-- Claim 3.4 aggregate soundness for the concrete product-check plugged system,
with the no-side hypothesis stated at the product-check input system.

This combines the random-reassignment core with the §5.6 recovery contrapositive:
the reassignment argument only needs an upper bound on every feasible
`prodCheckSystem` reassignment, and that bound is derived from
`prodCheckInputSystem` far-ness by
`prodCheckSystem_satFrac_le_recoveryThreshold_of_input_far`. -/
theorem concreteTargetClaim34System_satFrac_le_of_input_far_reassignment
    {n : ℕ} (Ψ : ProductCheckInput F n)
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    {Local : Type} [Fintype Local] [Nonempty Local]
    (R : ConcreteTargetReader
      (prodCheckDomain F Ψ.d hwin)
      ((prodCheckSystem Ψ hwin).EqIdx × Local)
      (productCheckQueryArity Ψ.queryArity))
    (ψ' : ((prodCheckSystem Ψ hwin).EqIdx × Local) → (R.Var → F) → Prop)
    (hxs : ∀ (e : (prodCheckSystem Ψ hwin).EqIdx) (l : Local)
      (i : Fin (productCheckQueryArity Ψ.queryArity)),
        R.xs (e, l) i = prodCheckFinQueryPoint Ψ e i)
    (hψ' : ∀ (e : (prodCheckSystem Ψ hwin).EqIdx) (l : Local) (A : R.Var → F),
      ψ' (e, l) A ↔
        prodCheckPluggedEvalFin Ψ e (fun i => R.evaluator (e, l) A i) = 0)
    (a' : (concreteTargetClaim34System R ψ').Assignment)
    {ρ ε γ : ℝ} (hρ_pos : 0 < ρ) (hρ_le_one : ρ ≤ 1)
    (hε_nonneg : 0 ≤ ε)
    (hgap :
      (((prodCheckPermissibleLDFs Ψ hwin (R.domainAssignment a'.core) ρ).card : ℝ) - 1) *
        (((prodCheckDomain F Ψ.d hwin).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤ ρ)
    (hErr : ∀ e : (prodCheckSystem Ψ hwin).EqIdx,
      Probability.eventProb (fun l : Local => R.isErroneous (e, l) ρ a'.core) ≤ ε)
    (hfar : ∀ b : (prodCheckInputSystem Ψ).Assignment,
      b.satFrac ≤ 2 / (Fintype.card F : ℝ))
    (hthreshold : prodCheckRecoveryThreshold F ≤ (ρ / 3) * (γ - ε)) :
    @RestrictedEqSystem.Assignment.satFrac _ _ _ _
      (concreteTargetClaim34System_eqIdxFintype R ψ') a' ≤ γ := by
  classical
  refine
    concreteTargetClaim34System_satFrac_le_of_productCheck_far_reassignment
      Ψ hwin R ψ' hxs hψ' a' hρ_pos hρ_le_one hε_nonneg hgap hErr ?_
      hthreshold
  intro b
  exact prodCheckSystem_satFrac_le_recoveryThreshold_of_input_far Ψ hcard hwin hfar b

/-- Aggregate-reader version of
`concreteTargetClaim34System_satFrac_le_of_input_far_reassignment`, for the case where the
generated reader randomness is the uniform `Eq × Local` sampler and the reader has global
`(ρ, ε)` soundness over it. -/
theorem concreteTargetClaim34System_satFrac_le_of_input_far_global_reassignment
    {n : ℕ} (Ψ : ProductCheckInput F n)
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    {Local : Type} [Fintype Local] [Nonempty Local]
    (R : ConcreteTargetReader
      (prodCheckDomain F Ψ.d hwin)
      ((prodCheckSystem Ψ hwin).EqIdx × Local)
      (productCheckQueryArity Ψ.queryArity))
    (ψ' : ((prodCheckSystem Ψ hwin).EqIdx × Local) → (R.Var → F) → Prop)
    (hxs : ∀ (e : (prodCheckSystem Ψ hwin).EqIdx) (l : Local)
      (i : Fin (productCheckQueryArity Ψ.queryArity)),
        R.xs (e, l) i = prodCheckFinQueryPoint Ψ e i)
    (hψ' : ∀ (e : (prodCheckSystem Ψ hwin).EqIdx) (l : Local) (A : R.Var → F),
      ψ' (e, l) A ↔
        prodCheckPluggedEvalFin Ψ e (fun i => R.evaluator (e, l) A i) = 0)
    (a' : (concreteTargetClaim34System R ψ').Assignment)
    {ρ ε γ : ℝ} (hρ_pos : 0 < ρ) (hρ_le_one : ρ ≤ 1)
    (hgap :
      (((prodCheckPermissibleLDFs Ψ hwin (R.domainAssignment a'.core) ρ).card : ℝ) - 1) *
        (((prodCheckDomain F Ψ.d hwin).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤ ρ)
    (hsound : R.isSound ρ ε)
    (hfar : ∀ b : (prodCheckInputSystem Ψ).Assignment,
      b.satFrac ≤ 2 / (Fintype.card F : ℝ))
    (hthreshold : prodCheckRecoveryThreshold F ≤ (ρ / 3) * (γ - ε)) :
    @RestrictedEqSystem.Assignment.satFrac _ _ _ _
      (concreteTargetClaim34System_eqIdxFintype R ψ') a' ≤ γ := by
  classical
  refine
    concreteTargetClaim34System_satFrac_le_of_productCheck_far_global_reassignment
      Ψ hwin R ψ' hxs hψ' a' hρ_pos hρ_le_one hgap hsound ?_
      hthreshold
  intro b
  exact prodCheckSystem_satFrac_le_recoveryThreshold_of_input_far Ψ hcard hwin hfar b

/-- Concrete Claim 3.4 data for the product-check instance: the data of the §3.2
plugging-in step.

It records the generated reader, the represented product-check equation, the fact that the
substituted predicate is the canonical plugged equation, and bounds on the local reads. Its
soundness field is the aggregate Claim 3.4 conclusion ("if the structured baseline is
`2 / |F|`-far, then the whole plugged system has gap `|F|^{-α}`"). The stronger pointwise
statement, that one satisfied generated conjunction alone recovers a high-satisfaction
product-check assignment, is not what Claim 3.4 gives. The constructor
`paperClaim34ConcreteProductCheckData_of_reader` builds this data from a CR reader. -/
structure PaperClaim34ConcreteProductCheckData
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    {n : ℕ} (Ψ : ProductCheckInput F n)
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn] where
  Rand : Type
  [randFintype : Fintype Rand]
  [randNonempty : Nonempty Rand]
  R : ConcreteTargetReader
    (prodCheckDomain F Ψ.d (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
    Rand (productCheckQueryArity Ψ.queryArity)
  /-- The product-check equation represented by a generated conjunction. -/
  eqOf : Rand →
    (prodCheckSystem Ψ (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx
  /-- The generated reader tuple is exactly the canonical query tuple for
  `eqOf ω`. -/
  hxs : ∀ (ω : Rand) (i : Fin (productCheckQueryArity Ψ.queryArity)),
    R.xs ω i = prodCheckFinQueryPoint Ψ (eqOf ω) i
  ψ' : Rand → (R.Var → F) → Prop
  /-- The substituted predicate is exactly the paper's plugged product-check
  equation evaluated on the local reader's evaluator tuple. -/
  ψ'_iff : ∀ (ω : Rand) (A : R.Var → F),
    ψ' ω A ↔
      prodCheckPluggedEvalFin Ψ (eqOf ω) (fun i => R.evaluator ω A i) = 0
  /-- A uniform bound on the number of linear local-test equations in each
  generated Claim 3.4 conjunction. -/
  localTestCountBound : ℕ
  localTestCountBound_spec : ∀ ω : Rand,
    (R.localTests ω).length ≤ localTestCountBound
  /-- A uniform bound on the number of representation variables touched by any
  generated local-test equation or evaluator. -/
  localReadSupportBound : ℕ
  localTestSupportBound : ∀ (ω : Rand) (L : LinearForm F R.Var),
    L ∈ R.localTests ω → L.support.card ≤ localReadSupportBound
  evaluatorSupportBound : ∀ (ω : Rand) (i : Fin (productCheckQueryArity Ψ.queryArity)),
    (R.evaluators ω i).support.card ≤ localReadSupportBound
  α : ℝ
  α_pos : 0 < α
  hα58 : α < 5 / 8
  /-- The aggregate soundness clause of Claim 3.4 for this concrete
  plugged system. -/
  soundness_at_baseline :
    (∀ a : (prodCheckInputSystem Ψ).Assignment,
      a.satFrac ≤ 2 / (Fintype.card F : ℝ)) →
    ∀ a' : (concreteTargetClaim34System R ψ').Assignment,
      @RestrictedEqSystem.Assignment.satFrac _ _ _ _
        (concreteTargetClaim34System_eqIdxFintype R ψ') a' ≤
          (Fintype.card F : ℝ) ^ (-α)

attribute [instance] PaperClaim34ConcreteProductCheckData.randFintype
  PaperClaim34ConcreteProductCheckData.randNonempty

/-- Each generated Claim 3.4 local reader touches only a bounded number of
representation variables. This is the aggregate Definition 3.2 constant-access
claim: the variables appearing in all local-test equations and all evaluator
forms are bounded by `(local-test-count + tuple-width) * support-bound`. -/
theorem PaperClaim34ConcreteProductCheckData.localReaderSupport_card_le
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (ω : data.Rand) :
    (data.R.localReaderSupport ω).card ≤
      (data.localTestCountBound + productCheckQueryArity Ψ.queryArity) *
        data.localReadSupportBound := by
  exact ConcreteTargetReader.localReaderSupport_card_le data.R ω
    (data.localTestCountBound_spec ω)
    (fun L hL => data.localTestSupportBound ω L hL)
    (fun i => data.evaluatorSupportBound ω i)

/-- The concrete plugged Claim 3.4 system records the exact local-reader
support size as its core dependency metadata. -/
theorem PaperClaim34ConcreteProductCheckData.concreteTargetClaim34System_coreDep_eq
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (ω : (concreteTargetClaim34System data.R data.ψ').EqIdx) :
    (concreteTargetClaim34System data.R data.ψ').coreDep ω =
      (data.R.localReaderSupport ω).card := rfl

/-- Therefore every generated plugged Claim 3.4 equation has bounded core
dependency, with the bound coming from the concrete Lemma 3.3 local-reader
syntax. This is Definition 3.2's constant-access requirement for the plugged system. -/
theorem PaperClaim34ConcreteProductCheckData.concreteTargetClaim34System_coreDep_le
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (ω : (concreteTargetClaim34System data.R data.ψ').EqIdx) :
    (concreteTargetClaim34System data.R data.ψ').coreDep ω ≤
      (data.localTestCountBound + productCheckQueryArity Ψ.queryArity) *
        data.localReadSupportBound := by
  rw [data.concreteTargetClaim34System_coreDep_eq ω]
  exact data.localReaderSupport_card_le ω

/-- The NO-side plugged-equation unpacking for the concrete Claim 3.4 data: the local algebraic
step used inside the aggregate Claim 3.4 proof. -/
theorem PaperClaim34ConcreteProductCheckData.evalEq_of_match
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (A : data.R.Var → F) (ω : data.Rand)
    (hψ : data.ψ' ω A)
    (f : LDF F
      (prodCheckDomain F Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
      (prodCheckDomain F Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg)
    (hmatch : ∀ i, data.R.evaluator ω A i = f.eval (data.R.xs ω i)) :
    (prodCheckSystem Ψ
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).evalEq (data.eqOf ω)
      (fun _ : Unit => f) (fun _ => 0) = 0 := by
  let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
  have hplug :
      prodCheckPluggedEvalFin Ψ (data.eqOf ω)
        (fun i => data.R.evaluator ω A i) = 0 :=
    (data.ψ'_iff ω A).mp hψ
  exact concreteTargetProductCheck_evalEq_eq_zero_of_pluggedEvalFin Ψ hwin data.R
    ω A (data.eqOf ω) (data.hxs ω) f (fun _ => 0) hmatch hplug

/-- Concrete YES-side table completeness for the Claim 3.4
data, derived from the reader's encoding assignment and the plugged-equation
identity. -/
theorem PaperClaim34ConcreteProductCheckData.tableComplete
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (g : LDF F
        (prodCheckDomain F Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
        (prodCheckDomain F Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg)
    (hcomplete : ∀ e :
        (prodCheckSystem Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx,
        (prodCheckSystem Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).evalEq e
          (fun _ : Unit =>
            g.ofLE
              (prodCheckDomain F Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lower_le_upper)
          (fun _ => 0) = 0) :
    ∃ A : data.R.Var → F, ∀ ω : data.Rand, data.R.accepts ω A ∧ data.ψ' ω A := by
  classical
  let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
  refine ⟨data.R.encoding g, ?_⟩
  intro ω
  refine ⟨data.R.accepts_encoding g ω, ?_⟩
  exact (data.ψ'_iff ω (data.R.encoding g)).mpr
    (concreteTargetProductCheck_encoding_pluggedEvalFin_eq_zero Ψ hwin data.R
      ω (data.eqOf ω) (data.hxs ω) g (fun _ => 0) (hcomplete (data.eqOf ω)))

/-- Concrete Claim 3.4 YES-side completeness for the low-degree product-check
table produced by the paper's completeness construction. -/
theorem PaperClaim34ConcreteProductCheckData.complete_at_lowDegreeProductCheck
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    {g : LDF F
        (prodCheckDomain F Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
        (prodCheckDomain F Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg}
    (hcomplete : ∀ e :
        (prodCheckSystem Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx,
        (prodCheckSystem Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).evalEq e
          (fun _ : Unit =>
            g.ofLE
              (prodCheckDomain F Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lower_le_upper)
          (fun _ => 0) = 0) :
    ∃ a' : (concreteTargetClaim34System data.R data.ψ').Assignment,
      a'.satFrac = 1 := by
  obtain ⟨A, hA⟩ := data.tableComplete g hcomplete
  exact concreteTargetClaim34System_complete_of_forall data.R data.ψ' A hA

/-- Assemble the concrete Claim 3.4 data from a generated
CR/LDF reader for the product-check equations.

This is the finite Claim 3.4 reassignment argument in the form used by the
main theorem. What it takes as input is a CR reader from Lemma 3.3 and the explicit
numerical conditions appearing in the hypotheses. -/
noncomputable def paperClaim34ConcreteProductCheckData_of_reader
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    {Local : Type} [Fintype Local] [Nonempty Local]
    (R : ConcreteTargetReader
      (prodCheckDomain F Ψ.d (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
      ((prodCheckSystem Ψ (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx ×
        Local)
      (productCheckQueryArity Ψ.queryArity))
    (ψ' :
      ((prodCheckSystem Ψ (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx ×
        Local) → (R.Var → F) → Prop)
    (hxs : ∀
      (e : (prodCheckSystem Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (l : Local) (i : Fin (productCheckQueryArity Ψ.queryArity)),
        R.xs (e, l) i = prodCheckFinQueryPoint Ψ e i)
    (hψ' : ∀
      (e : (prodCheckSystem Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (l : Local) (A : R.Var → F),
        ψ' (e, l) A ↔
          prodCheckPluggedEvalFin Ψ e (fun i => R.evaluator (e, l) A i) = 0)
    (localTestCountBound : ℕ)
    (localTestCountBound_spec : ∀
      (e : (prodCheckSystem Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (l : Local),
        (R.localTests (e, l)).length ≤ localTestCountBound)
    (localReadSupportBound : ℕ)
    (localTestSupportBound : ∀
      (e : (prodCheckSystem Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (l : Local) (L : LinearForm F R.Var),
        L ∈ R.localTests (e, l) → L.support.card ≤ localReadSupportBound)
    (evaluatorSupportBound : ∀
      (e : (prodCheckSystem Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (l : Local) (i : Fin (productCheckQueryArity Ψ.queryArity)),
        (R.evaluators (e, l) i).support.card ≤ localReadSupportBound)
    {ρ ε α : ℝ}
    (hρ_pos : 0 < ρ) (hρ_le_one : ρ ≤ 1)
    (hsound : R.isSound ρ ε)
    (hsquareGap :
      4 * (((prodCheckDomain F Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg : ℝ) /
        (Fintype.card F : ℝ)) ≤ ρ ^ 2)
    (hthreshold :
      prodCheckRecoveryThreshold F ≤
        (ρ / 3) * ((Fintype.card F : ℝ) ^ (-α) - ε))
    (hα_pos : 0 < α) (hα58 : α < 5 / 8) :
    PaperClaim34ConcreteProductCheckData hcard Ψ := by
  classical
  let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
  refine
    { Rand := (prodCheckSystem Ψ hwin).EqIdx × Local
      randFintype := inferInstance
      randNonempty := ?_
      R := R
      eqOf := fun ω => ω.1
      hxs := ?_
      ψ' := ψ'
      ψ'_iff := ?_
      localTestCountBound := localTestCountBound
      localTestCountBound_spec := ?_
      localReadSupportBound := localReadSupportBound
      localTestSupportBound := ?_
      evaluatorSupportBound := ?_
      α := α
      α_pos := hα_pos
      hα58 := hα58
      soundness_at_baseline := ?_ }
  · have hEqNonempty : Nonempty (prodCheckSystem Ψ hwin).EqIdx :=
      Fintype.card_pos_iff.mp
        (Nat.pos_of_ne_zero (prodCheckSystem_card_ne_zero Ψ hwin))
    let : Nonempty (prodCheckSystem Ψ hwin).EqIdx := hEqNonempty
    infer_instance
  · intro ω i
    exact hxs ω.1 ω.2 i
  · intro ω A
    exact hψ' ω.1 ω.2 A
  · intro ω
    exact localTestCountBound_spec ω.1 ω.2
  · intro ω L hL
    exact localTestSupportBound ω.1 ω.2 L hL
  · intro ω i
    exact evaluatorSupportBound ω.1 ω.2 i
  · intro hfar a'
    have hgap :=
      prodCheckPermissibleLDFs_gap_of_square_gap Ψ hwin
        (R.domainAssignment a'.core) hρ_pos hsquareGap
    exact
      concreteTargetClaim34System_satFrac_le_of_input_far_global_reassignment
        (γ := (Fintype.card F : ℝ) ^ (-α)) Ψ hcard hwin R ψ' hxs hψ'
        a' hρ_pos hρ_le_one hgap hsound hfar hthreshold

end PaperClaim34

end

end
end PCP.DFKRS
