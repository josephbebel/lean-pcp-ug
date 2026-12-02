import Codes.ReedMuller.ListDecodingBound
import PCP.Composition.PaperSoundness
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# From decoding to list-decoding (Moshkovitz–Raz Lemma 6.1)

This file formalizes the abstract setting and statement of **Lemma 6.1** of Moshkovitz–Raz (MR),
*Sub-Constant Error Low Degree Test of Almost Linear Size* (from decoding to list-decoding): if an
oracle admits a *decoder* (significant consistency yields a single relatively-low-degree polynomial
that slightly agrees with the oracle on the points), then it admits a *list-decoder* (almost all
consistency is explained by a short list of polynomials).

## The abstract subspace-LDT system

Points are the concrete `Fin m → F`.  The subspace distribution is abstracted by
a finite sample space `Ω`, where each `ω` carries:

* `pt ω` — the sampled point `x ∈ s`;
* `localVal ω` — the subspace oracle's value `A(s)(x)` at the sampled point;
* `subExplains Q ω` — "`Q ≡ A` on the subspace `s` of `ω`", with the soundness
  field `subExplains_pt`: if `Q` explains the subspace then its value at the
  sampled point equals `localVal`.

A **point oracle** is a function `a : (Fin m → F) → F` (the modifiable `A(x)`).
The *consistency* of a point oracle is `Pr_ω[localVal ω = a (pt ω)]` (the paper's
`E_s[Pr_x[A(s)(x) = A(x)]]`), and the *point agreement* of `a` with a polynomial
`Q` is `Pr_x[a x = Q(x)]` over uniform points.

The subspace Schwartz–Zippel input (`hSZ`) states that a fixed degree-`≤ d'`
polynomial which does *not* explain the subspace nonetheless matches the local
value at the sampled point with probability `≤ d'/|F|` — exactly Schwartz–Zippel
on the subspace.

The abstract model and `subspaceLDT_listDecoding_of_decoding` prove the
MR Lemma 6.1 contradiction argument from the decoder and
subspace-Schwartz–Zippel inputs.  The proof uses the finite union bound,
`succ_div_card_le_sqrt`, and `card_mul_div_le_eps`; its conclusion is the
short-list-decoding bound used in Lemmas 6.3 and 8.3.  The side
conditions `1 ≤ d'` and `1 ≤ m` ensure respectively that the going-up degree is
positive and that `X 0 ^ (d'+1)` is available.
-/

namespace PCP
open Probability Codes

open scoped BigOperators

open MvPolynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

/-- An abstract subspace low-degree-test system over points `Fin m → F`:
a finite sample space `Ω` of `(subspace, point)` pairs, the subspace oracle's
local value at the sampled point, and the per-subspace explanation relation. -/
structure SubspaceLDTSystem (F : Type*) [Field F] [Fintype F] (m : ℕ) where
  /-- The sample space of `(subspace, point)` pairs. -/
  Ω : Type*
  [ωFintype : Fintype Ω]
  [ωNonempty : Nonempty Ω]
  /-- The sampled point `x ∈ s`. -/
  pt : Ω → (Fin m → F)
  /-- The subspace oracle's value `A(s)(x)` at the sampled point. -/
  localVal : Ω → F
  /-- "`Q ≡ A` on the subspace of `ω`" (the subspace is explained by `Q`). -/
  subExplains : MvPolynomial (Fin m) F → Ω → Prop
  [subExplainsDec : ∀ Q, DecidablePred (subExplains Q)]
  /-- Explanation soundness: an explaining polynomial matches the local value at
  the sampled point. -/
  subExplains_pt : ∀ Q ω, subExplains Q ω →
    MvPolynomial.eval (pt ω) Q = localVal ω

attribute [instance] SubspaceLDTSystem.ωFintype SubspaceLDTSystem.ωNonempty
  SubspaceLDTSystem.subExplainsDec

/-- Consistency of a point oracle `a` with the subspace system:
`Pr_ω[localVal ω = a (pt ω)]` (the paper's `E_s[Pr_x[A(s)(x) = A(x)]]`). -/
noncomputable def SubspaceLDTSystem.consistency (𝒮 : SubspaceLDTSystem F m)
    (a : (Fin m → F) → F) : ℝ :=
  eventProb (fun ω : 𝒮.Ω => 𝒮.localVal ω = a (𝒮.pt ω))

/-- Point agreement of a point oracle `a` with a polynomial `Q`:
`Pr_x[a x = Q(x)]` over uniform points `x ∈ Fin m → F`. -/
noncomputable def pointAgreementOracle (a : (Fin m → F) → F)
    (Q : MvPolynomial (Fin m) F) : ℝ :=
  eventProb (fun x : Fin m → F => a x = MvPolynomial.eval x Q)

/-- A *decoder* for the subspace system at degree `d'` and decoding function `f`:
for every point oracle `a` and `0 < γ`, consistency `≥ γ` yields a single
polynomial of degree `≤ d'` with point agreement `≥ f γ`. -/
def IsSubspaceDecoder (𝒮 : SubspaceLDTSystem F m) (d' : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ (a : (Fin m → F) → F) {γ : ℝ}, 0 < γ → γ ≤ 𝒮.consistency a →
    ∃ Q : MvPolynomial (Fin m) F,
      Q.totalDegree ≤ d' ∧ f γ ≤ pointAgreementOracle a Q

omit [DecidableEq F] in
/-- The set of multivariate polynomials of total degree `≤ d'` over a finite
field is finite (it is the carrier of the finite-dimensional submodule
`restrictTotalDegree`, and a finite-dimensional space over a finite field is a
finite type). -/
lemma setOf_totalDegree_le_finite (d' : ℕ) :
    {Q : MvPolynomial (Fin m) F | Q.totalDegree ≤ d'}.Finite := by
  have hfin : Finite (MvPolynomial.restrictTotalDegree (Fin m) F d') :=
    Module.finite_of_finite F
  have hset :
      {Q : MvPolynomial (Fin m) F | Q.totalDegree ≤ d'} =
        (MvPolynomial.restrictTotalDegree (Fin m) F d' :
          Set (MvPolynomial (Fin m) F)) := by
    ext Q
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe,
      MvPolynomial.mem_restrictTotalDegree (σ := Fin m) (R := F)]
  rw [hset, ← Set.finite_coe_iff]
  exact hfin

/-- Finite union bound indexed by a `Finset`: the probability of "there exists a
member `i` of `L` with `E i`" is at most the sum over `L` of the individual
probabilities.  This is `eventProb_exists_le_sum` over the subtype `{i // i ∈ L}`,
re-indexed onto `L`. -/
private lemma eventProb_exists_mem_le_sum {Ω ι : Type*} [Fintype Ω]
    (L : Finset ι) (E : ι → Ω → Prop) :
    eventProb (fun ω : Ω => ∃ i ∈ L, E i ω) ≤
      ∑ i ∈ L, eventProb (E i) := by
  classical
  have hsub :=
    eventProb_exists_le_sum (Ω := Ω) (ι := {i // i ∈ L})
      (fun i ω => E (i : ι) ω)
  have hev :
      eventProb (fun ω : Ω => ∃ i : {i // i ∈ L}, E (i : ι) ω) =
        eventProb (fun ω : Ω => ∃ i ∈ L, E i ω) := by
    congr 1
    funext ω
    apply propext
    constructor
    · rintro ⟨⟨i, hi⟩, hE⟩; exact ⟨i, hi, hE⟩
    · rintro ⟨i, hi, hE⟩; exact ⟨⟨i, hi⟩, hE⟩
  have hsum :
      (∑ i : {i // i ∈ L}, eventProb (E (i : ι))) =
        ∑ i ∈ L, eventProb (E i) := by
    rw [← Finset.sum_attach L (fun i => eventProb (E i))]
    rfl
  rw [hev] at hsub
  rw [hsum] at hsub
  exact hsub

omit [DecidableEq F] in
/-- Numeric Schwartz–Zippel step E bound: `(d'+1)/|F| ≤ √(d'/|F|)` for `1 ≤ d'`
and `d'+3 ≤ |F|`.  (Squaring: `(d'+1)² ≤ d'·|F|`, which holds since
`|F| ≥ d'+3 ≥ (d'+1)²/d'` for `d' ≥ 1`.) -/
lemma succ_div_card_le_sqrt {d' : ℕ}
    (hd' : d' + 3 ≤ Fintype.card F) (hd1 : 1 ≤ d') :
    ((d' : ℝ) + 1) / (Fintype.card F : ℝ) ≤
      Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) := by
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    have : (0 : ℕ) < Fintype.card F := by omega
    exact_mod_cast this
  have hd1R : (1 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd1
  have hFR : (d' : ℝ) + 3 ≤ (Fintype.card F : ℝ) := by exact_mod_cast hd'
  -- It suffices to show `((d'+1)/|F|)² ≤ d'/|F|`, then take sqrt.
  have hkey : ((d' : ℝ) + 1) ^ 2 ≤ (d' : ℝ) * (Fintype.card F : ℝ) := by
    nlinarith [hd1R, hFR, hFpos]
  have hsq : (((d' : ℝ) + 1) / (Fintype.card F : ℝ)) ^ 2 ≤
      (d' : ℝ) / (Fintype.card F : ℝ) := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hFpos]
    nlinarith [hkey, hFpos]
  have hbase_nonneg : (0 : ℝ) ≤ ((d' : ℝ) + 1) / (Fintype.card F : ℝ) := by
    positivity
  calc ((d' : ℝ) + 1) / (Fintype.card F : ℝ)
      = Real.sqrt ((((d' : ℝ) + 1) / (Fintype.card F : ℝ)) ^ 2) := by
        rw [Real.sqrt_sq hbase_nonneg]
    _ ≤ Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) :=
        Real.sqrt_le_sqrt hsq

/-- Numeric step A bound: the union-bound total `n · (d'/|F|)` is `≤ ε₀` once
`n ≤ 2/δ'`, `ε₀² = d'/|F|`, and `2ε₀ ≤ δ'` with `0 < δ'`.  (Then
`n·ε₀² ≤ (2/δ')·ε₀² = (2ε₀/δ')·ε₀ ≤ ε₀`.) -/
private lemma card_mul_div_le_eps {n ε₀ δ' β : ℝ}
    (hn : n ≤ 2 / δ') (hβ : ε₀ ^ 2 = β) (hβ0 : 0 ≤ β)
    (hε₀ : 0 ≤ ε₀) (hδ' : 2 * ε₀ ≤ δ') (hδ'pos : 0 < δ') :
    n * β ≤ ε₀ := by
  have h1 : n * β ≤ (2 / δ') * β := by
    apply mul_le_mul_of_nonneg_right hn hβ0
  have h2 : (2 / δ') * β = (2 / δ') * ε₀ ^ 2 := by rw [hβ]
  have h3 : (2 / δ') * ε₀ ^ 2 ≤ ε₀ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ'pos]
    nlinarith [hδ', hε₀]
  linarith [h1, h2 ▸ h1, h3]

/--
**Lemma 6.1 (from decoding to list-decoding), MR §6.1.**

If `𝒮` admits a decoder at degree `d'` and decoding function `f`, then for the
fixed point oracle `a₀` and any `δ` with `ε₀ < δ < 1` and
`δ' := f (δ − ε₀) − ε₀ ≥ 2 ε₀` (where `ε₀ = √(d'/|F|)`), there is a list `L` of
at most `2/δ'` polynomials of degree `≤ d'` explaining all but `δ` of the
consistency:

  `1 − δ ≤ Pr_ω[ localVal ω ≠ a₀ (pt ω)  ∨  ∃ Q ∈ L, subExplains Q ω ]`.

PROOF OUTLINE (MR §6.1; this is the proof carried out below):
1. Let `L` be the (finite) set of all degree-`≤ d'` polynomials `Q` with
   `pointAgreementOracle a₀ Q ≥ δ'`.  By `reedMuller_listDecoding_card_bound`
   (Prop 3.5), `L.card ≤ 2/δ'` (using `δ' ≥ 2 ε₀ = 2√(d'/|F|)`).
2. Suppose `L` is *not* a list-decoding for `δ`, i.e.
   `Pr_ω[C ∧ ¬S] > δ` where `C ω := localVal ω = a₀ (pt ω)` and
   `S ω := ∃ Q ∈ L, subExplains Q ω`.
3. Subspace Schwartz–Zippel (`hSZ`) + union bound over `L`:
   `Pr_ω[C ∧ P ∧ ¬S] ≤ L.card · d'/|F| ≤ ε₀`, where
   `P ω := ∃ Q ∈ L, a₀ (pt ω) = eval (pt ω) Q`.  Hence `Pr_ω[C ∧ ¬P] > δ − ε₀`.
4. Pick `Q'` with `deg Q' = d' + 1`.  Define the modified point oracle
   `a' x := if (∃ Q ∈ L, a₀ x = eval x Q) then eval x Q' else a₀ x`.
   For `ω` with `C ω ∧ ¬P ω`: `a' (pt ω) = a₀ (pt ω) = localVal ω`, so `a'` is
   consistent at `ω`.  Thus `𝒮.consistency a' ≥ Pr_ω[C ∧ ¬P] > δ − ε₀`.
5. By the decoder at level `δ − ε₀`: `∃ Q, deg Q ≤ d' ∧ pointAgreementOracle a' Q ≥ f(δ − ε₀)`.
6. `Q ≠ Q'` (degrees differ).  Point Schwartz–Zippel
   (`mvPolynomial_zero_eventProb_le_degree_div_card` on `Q − Q'`, degree `≤ d'+1`):
   `Pr_x[a' x = Q(x) ∧ a' x ≠ a₀ x] ≤ Pr_x[eval x Q' = eval x Q] ≤ (d'+1)/|F| ≤ ε₀`.
   Hence `pointAgreementOracle a₀ Q ≥ f(δ − ε₀) − ε₀ = δ'`, so `Q ∈ L`.
7. But then on `{x : a₀ x = eval x Q}` the point is explained, so `a' x = eval x Q'`;
   thus `Pr_x[a₀ x = Q(x) = a' x] ≤ Pr_x[eval x Q' = eval x Q] ≤ ε₀`, while step 6
   gives it `≥ δ' ≥ 2 ε₀`.  Contradiction with `δ' > ε₀`.
-/
theorem subspaceLDT_listDecoding_of_decoding
    (𝒮 : SubspaceLDTSystem F m) {d' : ℕ}
    (hd' : d' + 3 ≤ Fintype.card F)
    (hd1 : 1 ≤ d') (hm1 : 1 ≤ m)
    {f : ℝ → ℝ}
    (hDecode : IsSubspaceDecoder 𝒮 d' f)
    (hSZ : ∀ Q : MvPolynomial (Fin m) F, Q.totalDegree ≤ d' →
      eventProb (fun ω : 𝒮.Ω =>
        ¬ 𝒮.subExplains Q ω ∧ MvPolynomial.eval (𝒮.pt ω) Q = 𝒮.localVal ω) ≤
        (d' : ℝ) / (Fintype.card F : ℝ))
    (a₀ : (Fin m → F) → F)
    {δ : ℝ}
    (hδ_lo : Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) < δ) (hδ_hi : δ < 1)
    (hδ' : 2 * Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) ≤
      f (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
        Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)))
    (hδ'_pos : 0 < f (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
        Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) :
    ∃ L : Finset (MvPolynomial (Fin m) F),
      (L.card : ℝ) ≤
        2 / (f (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
          Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) ∧
      (∀ Q ∈ L, Q.totalDegree ≤ d') ∧
      (∀ Q ∈ L, f (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
          Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) ≤
        pointAgreementOracle a₀ Q) ∧
      1 - δ ≤ eventProb (fun ω : 𝒮.Ω =>
        ¬ (𝒮.localVal ω = a₀ (𝒮.pt ω)) ∨ ∃ Q ∈ L, 𝒮.subExplains Q ω) := by
  classical
  have _ : δ < 1 := hδ_hi
  set ε₀ : ℝ := Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) with hε₀def
  set δ' : ℝ := f (δ - ε₀) - ε₀ with hδ'def
  -- `ε₀ ≥ 0` and the squared-gap bound `4·(d'/|F|) ≤ δ'²` (from `δ' ≥ 2ε₀`),
  -- which is exactly the Johnson-radius hypothesis of the linear Prop 3.5.
  have hε₀_nonneg : 0 ≤ ε₀ := Real.sqrt_nonneg _
  have hε₀sq : ε₀ ^ 2 = (d' : ℝ) / (Fintype.card F : ℝ) := by
    rw [hε₀def]; exact Real.sq_sqrt (by positivity)
  have hβbound : 4 * ((d' : ℝ) / (Fintype.card F : ℝ)) ≤ δ' ^ 2 := by
    rw [← hε₀sq]; nlinarith [hδ', hε₀_nonneg, hδ'_pos]
  -- The heavy candidate list `L`: degree-`≤ d'` polynomials with point agreement
  -- `≥ δ'` against the fixed oracle `a₀` (MR §6.1 step 1).
  set L : Finset (MvPolynomial (Fin m) F) :=
    (setOf_totalDegree_le_finite (F := F) (m := m) d').toFinset.filter
      (fun Q => δ' ≤ pointAgreementOracle a₀ Q) with hLdef
  have hLdeg : ∀ Q ∈ L, Q.totalDegree ≤ d' := by
    intro Q hQ
    have hmem := (Finset.mem_filter.mp hQ).1
    rw [Set.Finite.mem_toFinset] at hmem
    exact hmem
  have hLheavy : ∀ Q ∈ L,
      δ' ≤ eventProb (fun x : Fin m → F => a₀ x = MvPolynomial.eval x Q) := by
    intro Q hQ
    exact (Finset.mem_filter.mp hQ).2
  have hLcard : (L.card : ℝ) ≤ 2 / δ' :=
    reedMuller_listDecoding_card_le_two_div a₀ L hLdeg hδ'_pos hβbound hLheavy
  refine ⟨L, ?_, hLdeg, ?_, ?_⟩
  · -- `|L| ≤ 2/δ'` via the linear Reed–Muller list-decoding bound (Prop 3.5).
    exact hLcard
  · -- Each `Q ∈ L` has point agreement `≥ δ'` against `a₀` (filter membership).
    intro Q hQ
    exact hLheavy Q hQ
  · -- MR §6.1 oracle-modification contradiction (outline steps 2–7).
    -- Abbreviations for the three events.
    set C : 𝒮.Ω → Prop := fun ω => 𝒮.localVal ω = a₀ (𝒮.pt ω) with hCdef
    set Sev : 𝒮.Ω → Prop := fun ω => ∃ Q ∈ L, 𝒮.subExplains Q ω with hSevdef
    set P : 𝒮.Ω → Prop := fun ω => ∃ Q ∈ L, a₀ (𝒮.pt ω) = eval (𝒮.pt ω) Q
      with hPdef
    -- Step 0: reduce the goal to `eventProb (C ∧ ¬Sev) ≤ δ`.
    have hgoal_eq :
        eventProb (fun ω : 𝒮.Ω => ¬ C ω ∨ Sev ω) =
          1 - eventProb (fun ω : 𝒮.Ω => C ω ∧ ¬ Sev ω) := by
      rw [← eventProb_not_eq_one_sub (fun ω : 𝒮.Ω => C ω ∧ ¬ Sev ω)]
      congr 1
      funext ω
      apply propext
      constructor
      · rintro (hnc | hs)
        · exact fun h => hnc h.1
        · exact fun h => h.2 hs
      · intro h
        by_cases hc : C ω
        · exact Or.inr (by
            by_contra hns
            exact h ⟨hc, hns⟩)
        · exact Or.inl hc
    rw [show (fun ω : 𝒮.Ω => ¬ (𝒮.localVal ω = a₀ (𝒮.pt ω)) ∨ ∃ Q ∈ L, 𝒮.subExplains Q ω)
          = (fun ω : 𝒮.Ω => ¬ C ω ∨ Sev ω) from rfl, hgoal_eq]
    -- Nonemptiness / positivity facts shared across the steps.
    have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
      have : (0 : ℕ) < Fintype.card F := by omega
      exact_mod_cast this
    -- Step A: subspace Schwartz–Zippel + the union bound over `L` give
    -- `eventProb (C ∧ P ∧ ¬Sev) ≤ ε₀`.
    have hStepA :
        eventProb (fun ω : 𝒮.Ω => C ω ∧ P ω ∧ ¬ Sev ω) ≤ ε₀ := by
      -- the bad event is contained in `∃ Q ∈ L, ¬subExplains Q ω ∧ eval (pt) Q = localVal`.
      have hsubset :
          eventProb (fun ω : 𝒮.Ω => C ω ∧ P ω ∧ ¬ Sev ω) ≤
            eventProb (fun ω : 𝒮.Ω => ∃ Q ∈ L,
              ¬ 𝒮.subExplains Q ω ∧ eval (𝒮.pt ω) Q = 𝒮.localVal ω) := by
        apply eventProb_mono
        rintro ω ⟨hC, ⟨Q, hQL, hQeval⟩, hnSev⟩
        refine ⟨Q, hQL, ?_, ?_⟩
        · intro hexp
          exact hnSev ⟨Q, hQL, hexp⟩
        · -- eval (pt) Q = a₀ (pt) = localVal
          simp only [hCdef] at hC
          rw [← hQeval, ← hC]
      have hunion :
          eventProb (fun ω : 𝒮.Ω => ∃ Q ∈ L,
              ¬ 𝒮.subExplains Q ω ∧ eval (𝒮.pt ω) Q = 𝒮.localVal ω) ≤
            ∑ Q ∈ L, eventProb (fun ω : 𝒮.Ω =>
              ¬ 𝒮.subExplains Q ω ∧ eval (𝒮.pt ω) Q = 𝒮.localVal ω) :=
        eventProb_exists_mem_le_sum L _
      have hszsum :
          (∑ Q ∈ L, eventProb (fun ω : 𝒮.Ω =>
              ¬ 𝒮.subExplains Q ω ∧ eval (𝒮.pt ω) Q = 𝒮.localVal ω)) ≤
            (L.card : ℝ) * ((d' : ℝ) / (Fintype.card F : ℝ)) := by
        calc (∑ Q ∈ L, eventProb (fun ω : 𝒮.Ω =>
                ¬ 𝒮.subExplains Q ω ∧ eval (𝒮.pt ω) Q = 𝒮.localVal ω))
            ≤ ∑ _Q ∈ L, ((d' : ℝ) / (Fintype.card F : ℝ)) := by
              apply Finset.sum_le_sum
              intro Q hQ
              exact hSZ Q (hLdeg Q hQ)
          _ = (L.card : ℝ) * ((d' : ℝ) / (Fintype.card F : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hbound :
          (L.card : ℝ) * ((d' : ℝ) / (Fintype.card F : ℝ)) ≤ ε₀ :=
        card_mul_div_le_eps hLcard hε₀sq (by positivity)
          hε₀_nonneg (by linarith [hδ']) hδ'_pos
      linarith [hsubset, hunion, hszsum, hbound]
    -- Step C/D: the modified oracle `a'` and the decoder produce a heavy `Q`.
    have hkey : eventProb (fun ω : 𝒮.Ω => C ω ∧ ¬ Sev ω) ≤ δ := by
      by_contra hcon
      push Not at hcon  -- hcon : δ < eventProb (C ∧ ¬Sev)
      -- Step B: `eventProb (C ∧ ¬P) > δ - ε₀`.
      have hCnotSev_le :
          eventProb (fun ω : 𝒮.Ω => C ω ∧ ¬ Sev ω) ≤
            eventProb (fun ω : 𝒮.Ω => C ω ∧ ¬ P ω) +
              eventProb (fun ω : 𝒮.Ω => C ω ∧ P ω ∧ ¬ Sev ω) := by
        have hcover :
            eventProb (fun ω : 𝒮.Ω => C ω ∧ ¬ Sev ω) ≤
              eventProb (fun ω : 𝒮.Ω =>
                (C ω ∧ ¬ P ω) ∨ (C ω ∧ P ω ∧ ¬ Sev ω)) := by
          apply eventProb_mono
          rintro ω ⟨hC, hnSev⟩
          by_cases hP : P ω
          · exact Or.inr ⟨hC, hP, hnSev⟩
          · exact Or.inl ⟨hC, hP⟩
        have hor := eventProb_or_le (fun ω : 𝒮.Ω => C ω ∧ ¬ P ω)
          (fun ω : 𝒮.Ω => C ω ∧ P ω ∧ ¬ Sev ω)
        linarith [hcover, hor]
      have hStepB : δ - ε₀ < eventProb (fun ω : 𝒮.Ω => C ω ∧ ¬ P ω) := by
        linarith [hcon, hStepA, hCnotSev_le]
      -- The going-up polynomial `Q'` of total degree `d'+1`.
      set Qprime : MvPolynomial (Fin m) F :=
        (MvPolynomial.X (⟨0, hm1⟩ : Fin m)) ^ (d' + 1) with hQprimedef
      have hQprimedeg : Qprime.totalDegree = d' + 1 := by
        rw [hQprimedef]; exact MvPolynomial.totalDegree_X_pow _ _
      -- The modified point oracle.
      set aprime : (Fin m → F) → F :=
        fun x => if (∃ Q ∈ L, a₀ x = eval x Q) then eval x Qprime else a₀ x
        with haprimedef
      -- Step C: consistency of `a'` is `≥ eventProb (C ∧ ¬P) > δ - ε₀`.
      have hStepC : δ - ε₀ < 𝒮.consistency aprime := by
        have hmono :
            eventProb (fun ω : 𝒮.Ω => C ω ∧ ¬ P ω) ≤ 𝒮.consistency aprime := by
          rw [SubspaceLDTSystem.consistency]
          apply eventProb_mono
          rintro ω ⟨hC, hnP⟩
          simp only [hCdef] at hC
          simp only [hPdef] at hnP
          -- at pt ω the if-condition is `P ω`, which is false, so aprime (pt) = a₀ (pt)
          show 𝒮.localVal ω = aprime (𝒮.pt ω)
          have hcond : ¬ (∃ Q ∈ L, a₀ (𝒮.pt ω) = eval (𝒮.pt ω) Q) := hnP
          simp only [haprimedef, ite_eq_right hcond]
          exact hC
        linarith [hStepB, hmono]
      -- Step D: the decoder gives `Q` of degree `≤ d'` with point agreement `≥ f(δ-ε₀)`.
      have hδε_pos : 0 < δ - ε₀ := by linarith [hδ_lo]
      obtain ⟨Q, hQdeg, hQagree⟩ :=
        hDecode aprime hδε_pos (le_of_lt hStepC)
      -- `pointAgreementOracle aprime Q = eventProb (fun x => aprime x = eval x Q)`.
      rw [pointAgreementOracle] at hQagree
      -- `Q ≠ Q'` by degree, hence `Qprime - Q ≠ 0`.
      have hQneQprime : Qprime - Q ≠ 0 := by
        intro hQeq
        have : Qprime = Q := by
          have := sub_eq_zero.mp hQeq
          exact this
        rw [this] at hQprimedeg
        omega
      -- Point Schwartz–Zippel against `Q' - Q`, degree `≤ d'+1`.
      have hSZpoint :
          eventProb (fun x : Fin m → F => eval x Qprime = eval x Q) ≤
            ((d' : ℝ) + 1) / (Fintype.card F : ℝ) := by
        have hdegQ' : (Qprime - Q).totalDegree ≤ d' + 1 := by
          calc (Qprime - Q).totalDegree
              ≤ max Qprime.totalDegree Q.totalDegree :=
                MvPolynomial.totalDegree_sub _ _
            _ ≤ d' + 1 := by
                rw [hQprimedeg]
                exact max_le (le_refl _) (le_trans hQdeg (Nat.le_succ d'))
        have hsz := mvPolynomial_zero_eventProb_le_degree_div_card
          (Qprime - Q) hQneQprime hdegQ'
        have heq :
            (fun x : Fin m → F => eval x Qprime = eval x Q) =
              (fun x : Fin m → F => eval x (Qprime - Q) = 0) := by
          funext x
          apply propext
          constructor
          · intro h; rw [map_sub]; rw [h]; ring
          · intro h; rw [map_sub] at h; linear_combination h
        rw [heq]
        have hcast : ((d' + 1 : ℕ) : ℝ) = (d' : ℝ) + 1 := by push_cast; ring
        rw [← hcast]
        exact hsz
      -- `(d'+1)/|F| ≤ ε₀`.
      have hsucc_le : ((d' : ℝ) + 1) / (Fintype.card F : ℝ) ≤ ε₀ := by
        rw [hε₀def]; exact succ_div_card_le_sqrt hd' hd1
      -- Step F: point agreement of `a₀` with `Q` is `≥ δ'`, so `Q ∈ L`.
      -- On `{aprime x = eval x Q ∧ aprime x ≠ a₀ x}` the if fired (so aprime = eval Q'),
      -- giving eval Q' = eval Q; this set has prob ≤ ε₀.
      have hbad_le :
          eventProb (fun x : Fin m → F => aprime x = eval x Q ∧ aprime x ≠ a₀ x) ≤
            ε₀ := by
        refine le_trans ?_ (le_trans hSZpoint hsucc_le)
        apply eventProb_mono
        rintro x ⟨hax, hne⟩
        -- aprime x ≠ a₀ x means the if-condition held, so aprime x = eval x Qprime.
        simp only [haprimedef] at hax hne
        by_cases hcond : (∃ Q ∈ L, a₀ x = eval x Q)
        · rw [ite_eq_left hcond] at hax
          rw [← hax]
        · rw [ite_eq_right hcond] at hne
          exact absurd rfl hne
      -- a₀-agreement `≥ aprime-agreement − ε₀`: on `{aprime x = eval x Q}` either
      -- `a₀ x = aprime x = eval x Q` (good) or it lands in the bad set above.
      have hagree_a0 :
          δ' ≤ eventProb (fun x : Fin m → F => a₀ x = eval x Q) := by
        have hcover :
            eventProb (fun x : Fin m → F => aprime x = eval x Q) ≤
              eventProb (fun x : Fin m → F => a₀ x = eval x Q) +
                eventProb (fun x : Fin m → F =>
                  aprime x = eval x Q ∧ aprime x ≠ a₀ x) := by
          have hsub :
              eventProb (fun x : Fin m → F => aprime x = eval x Q) ≤
                eventProb (fun x : Fin m → F =>
                  (a₀ x = eval x Q) ∨ (aprime x = eval x Q ∧ aprime x ≠ a₀ x)) := by
            apply eventProb_mono
            intro x hx
            by_cases heq : aprime x = a₀ x
            · exact Or.inl (by rw [← heq]; exact hx)
            · exact Or.inr ⟨hx, heq⟩
          have hor := eventProb_or_le (fun x : Fin m → F => a₀ x = eval x Q)
            (fun x : Fin m → F => aprime x = eval x Q ∧ aprime x ≠ a₀ x)
          linarith [hsub, hor]
        -- f(δ-ε₀) ≤ aprime-agreement, so δ' = f(δ-ε₀) - ε₀ ≤ a₀-agreement.
        have : f (δ - ε₀) ≤
            eventProb (fun x : Fin m → F => a₀ x = eval x Q) + ε₀ := by
          linarith [hQagree, hcover, hbad_le]
        rw [hδ'def]; linarith [this]
      have hQmem : Q ∈ L := by
        rw [hLdef, Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [Set.Finite.mem_toFinset]; exact hQdeg
        · rw [pointAgreementOracle]; exact hagree_a0
      -- Step G: contradiction.  Split `{aprime x = eval x Q}` (prob `≥ f(δ-ε₀)`)
      -- into the `aprime = a₀` part and the `aprime ≠ a₀` part.
      -- On the first, `a₀ x = eval x Q`, so (since `Q ∈ L`) the if fires and
      -- `aprime x = eval x Qprime = eval x Q`, i.e. it lands in `{eval Qprime = eval Q}`
      -- (prob `≤ ε₀`).  The second is `≤ ε₀` by `hbad_le`.  Hence `f(δ-ε₀) ≤ 2ε₀`,
      -- forcing `δ' ≤ ε₀` and then `2ε₀ ≤ ε₀ ⇒ ε₀ ≤ 0`, contradicting `hδ'_pos`.
      have hgood_le :
          eventProb (fun x : Fin m → F => aprime x = eval x Q ∧ aprime x = a₀ x) ≤
            ε₀ := by
        refine le_trans ?_ (le_trans hSZpoint hsucc_le)
        apply eventProb_mono
        rintro x ⟨hax, heq⟩
        -- `a₀ x = eval x Q` from `aprime x = a₀ x` and `aprime x = eval x Q`.
        have ha0 : a₀ x = eval x Q := heq.symm.trans hax
        have hcond : (∃ Q' ∈ L, a₀ x = eval x Q') := ⟨Q, hQmem, ha0⟩
        have hap : aprime x = eval x Qprime := by
          simp only [haprimedef, ite_eq_left hcond]
        rw [hap] at hax
        exact hax
      have hsplit :
          eventProb (fun x : Fin m → F => aprime x = eval x Q) ≤
            eventProb (fun x : Fin m → F => aprime x = eval x Q ∧ aprime x = a₀ x) +
              eventProb (fun x : Fin m → F =>
                aprime x = eval x Q ∧ aprime x ≠ a₀ x) := by
        have hsub :
            eventProb (fun x : Fin m → F => aprime x = eval x Q) ≤
              eventProb (fun x : Fin m → F =>
                (aprime x = eval x Q ∧ aprime x = a₀ x) ∨
                  (aprime x = eval x Q ∧ aprime x ≠ a₀ x)) := by
          apply eventProb_mono
          intro x hx
          by_cases heq : aprime x = a₀ x
          · exact Or.inl ⟨hx, heq⟩
          · exact Or.inr ⟨hx, heq⟩
        have hor := eventProb_or_le
          (fun x : Fin m → F => aprime x = eval x Q ∧ aprime x = a₀ x)
          (fun x : Fin m → F => aprime x = eval x Q ∧ aprime x ≠ a₀ x)
        linarith [hsub, hor]
      -- Combine: `f(δ-ε₀) ≤ 2ε₀`, so `δ' = f(δ-ε₀) - ε₀ ≤ ε₀`.
      have hfle : f (δ - ε₀) ≤ 2 * ε₀ := by
        linarith [hQagree, hsplit, hgood_le, hbad_le]
      have hδ'le : δ' ≤ ε₀ := by rw [hδ'def]; linarith [hfle]
      -- with `2ε₀ ≤ δ' ≤ ε₀` and `ε₀ ≥ 0`, get `ε₀ = 0`, then `δ' ≤ 0 < δ'`.
      have hε0_zero : ε₀ ≤ 0 := by linarith [hδ', hδ'le]
      have : δ' ≤ 0 := by linarith [hδ'le, hε0_zero]
      linarith [hδ'_pos, this]
    linarith [hkey]

end PCP
