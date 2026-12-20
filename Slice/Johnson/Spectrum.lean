import Slice.Basic
import Slice.Fourier
import Slice.Profile.Identity

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic

namespace Slice
noncomputable section

open scoped BigOperators
open FiniteDimensional
open Slice.Fourier

/-!
# Johnson Graph Spectrum

This file formalizes the spectrum of the Johnson graph `J(n,m)` from Brouwer–Haemers §12.3.2:
for `0 < m < n` and `d ≤ min(m, n - m)`, the adjacency eigenvalue
`θ_d = (m - d)(n - m - d) - d` has multiplicity `C(n,d) - C(n,d-1)`
(`johnson_adjacency_eigenspace_dim`).

The adjacency operator `johnsonAdjacencyLinear` is `m(n-m)` times the Markov operator
`markovOpLinear` of the Johnson walk, so its eigenspaces `Jdeg` are the Markov eigenspaces
`Edeg`. The multiplicities come from the ranks of inclusion matrices: for `d ≤ m` and
`d + m ≤ n` the span `polyFilt n m d` of indicator monomials of degree at most `d` has
dimension `C(n,d)`, and its degree-`d` layer `polyLayer` lies in `Edeg n m d`.

## Notation

This file uses **Brouwer-Haemers notation** `(n, m)` where:
- `n` = ground set size
- `m` = subset size
-/

/-- Diameter parameter of the Johnson graph `J(n,m)`.

In Brouwer–Haemers §12.3.2, this is `d = min(m, n - m)`. -/
def JD (n m : ℕ) : ℕ :=
  Nat.min m (n - m)

/--
Adjacency linear operator of the Johnson graph `J(n,m)` on the vertex set
`Slice n m`, defined as the scalar multiple

  ((m : ℝ) * (n - m : ℝ)) • markovOpLinear

of the Markov operator.

Unfolding `markovOpLinear`, one checks:

* For `S : Slice n m`,
  `(markovOpLinear f S)
   = ((m : ℝ) * (n - m : ℝ))⁻¹ *
       ∑ ab ∈ (transitions S).attach, f (step S ab.1.1 ab.1.2 ab.2)`,

so

* `(johnsonAdjacencyLinear n m f S)
   = ∑ ab ∈ (transitions S).attach, f (step S ab.1.1 ab.1.2 ab.2)`,

which is precisely the adjacency operator of the Johnson graph on `m`-subsets:
its matrix in the standard basis is the adjacency matrix of `J(n,m)` as
defined in Brouwer–Haemers §12.3.2.
-/
noncomputable def johnsonAdjacencyLinear
    (n m : ℕ) [DecidableEq (Fin n)] :
    (Slice n m → ℝ) →ₗ[ℝ] (Slice n m → ℝ) :=
  ((m : ℝ) * (n - m : ℝ)) • (@markovOpLinear n m _)

/--
Adjacency eigenvalue θ_d of the Johnson graph `J(n,m)`:

  θ_d = (m - d) * (n - m - d) - d

This is exactly the formula in Brouwer–Haemers §12.3.2.
-/
noncomputable def thetaDeg (n m d : ℕ) : ℝ :=
  ((m - d) * (n - m - d) : ℝ) - (d : ℝ)

/--
Eigenspace (over ℝ) of the adjacency operator of `J(n,m)` for the eigenvalue θ_d.
This corresponds to the θ_d-eigenspace of the adjacency matrix in the book.
-/
noncomputable def Jdeg (n m d : ℕ) [DecidableEq (Fin n)] :
    Submodule ℝ (Slice n m → ℝ) :=
  Module.End.eigenspace (johnsonAdjacencyLinear n m) (thetaDeg n m d)

/--
Multiplicity `mult_J n d` = C(n,d) - C(n,d-1) with the convention C(n,-1) := 0
used in Brouwer–Haemers §12.3.2.

In the book the multiplicity is

  binom(n, i) - binom(n, i-1)   with   binom(n, -1) := 0.

Here `i = d`. Because Lean's `Nat.choose` is only defined for natural lower
indices, we encode the convention "binom(n,-1) := 0" by:

  if d = 0 then 0 else Nat.choose n (d - 1).

So `mult_J n d` is exactly the integer in the book's multiplicity formula.
-/
def mult_J (n d : ℕ) : ℕ :=
  Nat.choose n d - (if d = 0 then 0 else Nat.choose n (d - 1))

/-! ### Indicator monomials and the polynomial filtration -/

section IndicatorSpan

variable {n m d : ℕ} [DecidableEq (Fin n)]

/-- Span of indicator monomials of degree at most d. -/
noncomputable def indicatorSpanLe (n m d : ℕ) :
    Submodule ℝ (Slice n m → ℝ) :=
  Submodule.span ℝ { f | ∃ I : Finset (Fin n), I.card ≤ d ∧
    f = indicatorMonomial (m := n) (k := m) I }

/-- Span of indicator monomials of exact degree d. -/
noncomputable def indicatorSpanEq (n m d : ℕ) :
    Submodule ℝ (Slice n m → ℝ) :=
  Submodule.span ℝ { f | ∃ I : Finset (Fin n), I.card = d ∧
    f = indicatorMonomial (m := n) (k := m) I }

lemma indicatorMonomial_eq_prod_coordIndicator (I : Finset (Fin n)) (S : Slice n m) :
    indicatorMonomial I S = ∏ i ∈ I, coordIndicator i S := by
  classical
  by_cases h : I ⊆ S.val
  · have hterm : ∀ i ∈ I, coordIndicator i S = 1 := by
      intro i hi
      unfold coordIndicator
      have : i ∈ S.val := h hi
      simp [this]
    have hprod : (∏ i ∈ I, coordIndicator i S) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      exact hterm i hi
    have hmon : indicatorMonomial I S = 1 := indicatorMonomial_eq_one_of_subset I S h
    simp [hmon, hprod]
  · obtain ⟨i, hiI, hiS⟩ := Finset.not_subset.mp h
    have hprod : (∏ i ∈ I, coordIndicator i S) = 0 := by
      apply Finset.prod_eq_zero hiI
      unfold coordIndicator
      simp [hiS]
    have hmon : indicatorMonomial I S = 0 := indicatorMonomial_eq_zero_of_not_subset I S h
    simp [hmon, hprod]

lemma indicatorMonomial_eq_sum_monomials (I : Finset (Fin n)) :
    (indicatorMonomial I : Slice n m → ℝ) =
      ∑ J ∈ I.powerset, ((m : ℝ) / (n : ℝ)) ^ (I.card - J.card) • (monomial J) := by
  classical
  ext S
  have h_prod : indicatorMonomial I S = ∏ i ∈ I, coordIndicator i S :=
    indicatorMonomial_eq_prod_coordIndicator (n := n) (m := m) I S
  have h_rewrite : (∏ i ∈ I, coordIndicator i S) =
      ∏ i ∈ I, (centeredCoordIndicator i S + (m : ℝ) / (n : ℝ)) := by
    apply Finset.prod_congr rfl
    intro i _hi
    unfold centeredCoordIndicator coordIndicator
    ring
  have h_expand :=
    Finset.prod_add (fun i => centeredCoordIndicator i S) (fun _ => (m : ℝ) / (n : ℝ)) I
  -- Expand the product and rewrite in terms of monomials.
  have h_expand' :
      (∏ i ∈ I, (centeredCoordIndicator i S + (m : ℝ) / (n : ℝ))) =
        ∑ J ∈ I.powerset,
          (∏ i ∈ J, centeredCoordIndicator i S) *
            (∏ i ∈ I \ J, (m : ℝ) / (n : ℝ)) := by
    simpa [sub_eq_add_neg] using h_expand
  have h_monomial : ∀ J, (∏ i ∈ J, centeredCoordIndicator i S) = monomial (k := m) J S := by
    intro J
    classical
    -- Align the implicit DecidableEq instances.
    have h_inst :
        (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
      apply Subsingleton.elim
    cases h_inst
    rfl
  have h_term :
      ∀ J ∈ I.powerset,
        (∏ i ∈ J, centeredCoordIndicator i S) *
            (∏ i ∈ I \ J, (m : ℝ) / (n : ℝ)) =
          ((m : ℝ) / (n : ℝ)) ^ (I.card - J.card) * monomial (k := m) J S := by
    intro J hJ
    have hJ_sub : J ⊆ I := Finset.mem_powerset.mp hJ
    have hcard : (I \ J).card = I.card - J.card := by
      exact Finset.card_sdiff_of_subset hJ_sub
    have hconst :
        (∏ i ∈ I \ J, (m : ℝ) / (n : ℝ)) = ((m : ℝ) / (n : ℝ)) ^ (I \ J).card := by
      simpa using (Finset.prod_const (s := I \ J) ((m : ℝ) / (n : ℝ)))
    calc
      (∏ i ∈ J, centeredCoordIndicator i S) *
          (∏ i ∈ I \ J, (m : ℝ) / (n : ℝ))
          = monomial (k := m) J S * ((m : ℝ) / (n : ℝ)) ^ (I \ J).card := by
              simp [h_monomial J, hconst, mul_comm]
      _ = ((m : ℝ) / (n : ℝ)) ^ (I.card - J.card) * monomial (k := m) J S := by
          simp [hcard, mul_comm]
  calc
    indicatorMonomial I S
        = ∏ i ∈ I, coordIndicator i S := h_prod
    _ = ∏ i ∈ I, (centeredCoordIndicator i S + (m : ℝ) / (n : ℝ)) := h_rewrite
    _ = ∑ J ∈ I.powerset,
          (∏ i ∈ J, centeredCoordIndicator i S) *
            (∏ i ∈ I \ J, (m : ℝ) / (n : ℝ)) := h_expand'
    _ = ∑ J ∈ I.powerset,
          ((m : ℝ) / (n : ℝ)) ^ (I.card - J.card) * monomial (k := m) J S := by
          refine Finset.sum_congr rfl ?_
          intro J hJ
          exact h_term J hJ
    _ = (∑ J ∈ I.powerset,
          ((m : ℝ) / (n : ℝ)) ^ (I.card - J.card) • (monomial (k := m) J)) S := by
          simp [smul_eq_mul]

lemma indicatorMonomial_mem_polyFilt (I : Finset (Fin n)) :
    indicatorMonomial I ∈ polyFilt n m I.card := by
  classical
  have h_expand := indicatorMonomial_eq_sum_monomials (n := n) (m := m) I
  -- Each monomial term has degree ≤ I.card.
  have h_term :
      ∀ J ∈ I.powerset,
        ((m : ℝ) / (n : ℝ)) ^ (I.card - J.card) • (monomial J)
          ∈ polyFilt n m I.card := by
    intro J hJ
    apply Submodule.smul_mem
    apply Submodule.subset_span
    have hJ_sub : J ⊆ I := Finset.mem_powerset.mp hJ
    have hcard : J.card ≤ I.card := by
      simpa using (Finset.card_le_card hJ_sub)
    exact ⟨J, hcard, rfl⟩
  rw [h_expand]
  exact Submodule.sum_mem (polyFilt n m I.card) h_term

lemma indicatorSpanLe_le_polyFilt (n m d : ℕ) [DecidableEq (Fin n)] :
    indicatorSpanLe n m d ≤ polyFilt n m d := by
  classical
  unfold indicatorSpanLe
  refine Submodule.span_le.mpr ?_
  intro f hf
  obtain ⟨I, hI, rfl⟩ := hf
  have hmem : indicatorMonomial I ∈ polyFilt n m I.card :=
    indicatorMonomial_mem_polyFilt (n := n) (m := m) I
  exact (polyFilt_le_of_le n m hI) hmem

lemma polyFilt_le_indicatorSpanLe (n m d : ℕ) [DecidableEq (Fin n)] :
    polyFilt n m d ≤ indicatorSpanLe n m d := by
  classical
  unfold polyFilt indicatorSpanLe
  refine Submodule.span_le.mpr ?_
  intro f hf
  obtain ⟨I, hI, rfl⟩ := hf
  have h_expand :
      (monomial I : Slice n m → ℝ) =
        ∑ J ∈ I.powerset,
          monomialIndicatorCoeff n m I J • indicatorMonomial (m := n) (k := m) J := by
    ext S
    simp [monomial_eq_sum_indicatorMonomials, smul_eq_mul]
  have h_term :
      ∀ J ∈ I.powerset,
        monomialIndicatorCoeff n m I J • indicatorMonomial (m := n) (k := m) J
          ∈ Submodule.span ℝ { f | ∃ I : Finset (Fin n), I.card ≤ d ∧
            f = indicatorMonomial (m := n) (k := m) I } := by
    intro J hJ
    apply Submodule.smul_mem
    apply Submodule.subset_span
    have hJ_sub : J ⊆ I := Finset.mem_powerset.mp hJ
    have hcard : J.card ≤ d := by
      exact le_trans (by simpa using (Finset.card_le_card hJ_sub)) hI
    exact ⟨J, hcard, rfl⟩
  rw [h_expand]
  exact Submodule.sum_mem _ h_term

lemma polyFilt_eq_indicatorSpanLe (n m d : ℕ) [DecidableEq (Fin n)] :
    polyFilt n m d = indicatorSpanLe n m d := by
  apply le_antisymm
  · exact polyFilt_le_indicatorSpanLe n m d
  · exact indicatorSpanLe_le_polyFilt n m d

/-- Count the number of d-slices between I and S. -/
lemma card_slices_between (S : Slice n m) (I : Finset (Fin n))
    (hI_sub : I ⊆ S.val) (hd : I.card ≤ d) :
    ((Finset.univ : Finset (Slice n d)).filter
        (fun T => I ⊆ T.val ∧ T.val ⊆ S.val)).card
      = Nat.choose (m - I.card) (d - I.card) := by
  classical
  -- Build a bijection with (d - |I|)-subsets of S \ I.
  have hI_card_le : I.card ≤ S.val.card := by
    simpa [S.property] using (Finset.card_le_card hI_sub)
  have hSI_card : (S.val \ I).card = m - I.card := by
    have : S.val.card = m := by simp [S.property]
    rw [Finset.card_sdiff_of_subset hI_sub, this]
  let target : Finset (Finset (Fin n)) :=
    Finset.powersetCard (d - I.card) (S.val \ I)
  have h_bij :
      ((Finset.univ : Finset (Slice n d)).filter
          (fun T => I ⊆ T.val ∧ T.val ⊆ S.val)).card =
        target.card := by
    refine Finset.card_bij (fun T _ => T.val \ I) ?_ ?_ ?_
    · intro T hT
      have hT' : I ⊆ T.val ∧ T.val ⊆ S.val := by
        simpa using (Finset.mem_filter.mp hT).2
      have h_subset : T.val \ I ⊆ S.val \ I := by
        intro x hx
        have hxT : x ∈ T.val := (Finset.mem_sdiff.mp hx).1
        have hxI : x ∉ I := (Finset.mem_sdiff.mp hx).2
        exact Finset.mem_sdiff.mpr ⟨hT'.2 hxT, hxI⟩
      have hcard : (T.val \ I).card = d - I.card := by
        have hI_sub_T : I ⊆ T.val := hT'.1
        have hT_card : T.val.card = d := by simp
        rw [Finset.card_sdiff_of_subset hI_sub_T, hT_card]
      exact by
        simp [target, Finset.mem_powersetCard, h_subset, hcard]
    · intro T₁ hT₁ T₂ hT₂ h_eq
      have hT₁' : I ⊆ T₁.val ∧ T₁.val ⊆ S.val := by
        simpa using (Finset.mem_filter.mp hT₁).2
      have hT₂' : I ⊆ T₂.val ∧ T₂.val ⊆ S.val := by
        simpa using (Finset.mem_filter.mp hT₂).2
      apply Subtype.ext
      have h1 : I ∪ (T₁.val \ I) = T₁.val :=
        Finset.union_sdiff_of_subset hT₁'.1
      have h2 : I ∪ (T₂.val \ I) = T₂.val :=
        Finset.union_sdiff_of_subset hT₂'.1
      calc
        T₁.val = I ∪ (T₁.val \ I) := h1.symm
        _ = I ∪ (T₂.val \ I) := by simp [h_eq]
        _ = T₂.val := h2
    · intro U hU
      simp [target, Finset.mem_powersetCard] at hU
      -- Build T = I ∪ U.
      have hU_sub : U ⊆ S.val \ I := hU.1
      have hU_card : U.card = d - I.card := hU.2
      have hIU_disj : Disjoint I U := by
        rw [Finset.disjoint_left]
        intro x hxI hxU
        have : x ∈ S.val \ I := hU_sub hxU
        exact (Finset.mem_sdiff.mp this).2 hxI
      have hIU_sub_S : I ∪ U ⊆ S.val := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxI | hxU
        · exact hI_sub hxI
        · exact (Finset.mem_sdiff.mp (hU_sub hxU)).1
      have hIU_card : (I ∪ U).card = d := by
        rw [Finset.card_union_of_disjoint hIU_disj, hU_card]
        omega
      refine ⟨⟨I ∪ U, hIU_card⟩, ?_, ?_⟩
      · simp [Finset.mem_filter, hIU_sub_S, Finset.subset_union_left]
      · simp [Finset.union_sdiff_cancel_left hIU_disj]
  rw [h_bij, Finset.card_powersetCard, hSI_card]

lemma indicatorMonomial_in_indicatorSpanEq (I : Finset (Fin n))
    (hI : I.card ≤ d) (hdm : d ≤ m) :
    indicatorMonomial I ∈ indicatorSpanEq n m d := by
  classical
  -- Express indicatorMonomial I as average over degree-d supersets.
  have hcoeff_pos :
      (Nat.choose (m - I.card) (d - I.card) : ℝ) ≠ 0 := by
    have hpos : 0 < Nat.choose (m - I.card) (d - I.card) := by
      apply Nat.choose_pos
      have hI_le_m : I.card ≤ m := by
        have : I.card ≤ d := hI
        exact le_trans this hdm
      omega
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  have h_expand :
      (indicatorMonomial (m := n) (k := m) I : Slice n m → ℝ) =
        (Nat.choose (m - I.card) (d - I.card) : ℝ)⁻¹ •
          (∑ T : Slice n d,
            if I ⊆ T.val then indicatorMonomial (m := n) (k := m) T.val else 0) := by
    ext S
    simp [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    by_cases hIS : I ⊆ S.val
    · -- count degree-d supersets inside S
      have hcount :
          ((Finset.univ : Finset (Slice n d)).filter
              (fun T => I ⊆ T.val ∧ T.val ⊆ S.val)).card =
            Nat.choose (m - I.card) (d - I.card) := by
        exact card_slices_between (n := n) (m := m) (d := d) S I hIS hI
      have hsum :
          (∑ T : Slice n d,
            if I ⊆ T.val then indicatorMonomial (m := n) (k := m) T.val S else (0 : ℝ))
            = (Nat.choose (m - I.card) (d - I.card) : ℝ) := by
        -- Only those T ⊆ S contribute, and each contributes 1.
        have :
            (∑ T : Slice n d,
                if I ⊆ T.val then indicatorMonomial (m := n) (k := m) T.val S else (0 : ℝ))
              = ((Finset.univ : Finset (Slice n d)).filter
                  (fun T => I ⊆ T.val ∧ T.val ⊆ S.val)).card := by
          classical
          -- turn the sum into a count of valid T
          have h1 :
              ∀ T : Slice n d,
                (if I ⊆ T.val then indicatorMonomial (m := n) (k := m) T.val S else (0 : ℝ)) =
                  if I ⊆ T.val ∧ T.val ⊆ S.val then (1 : ℝ) else 0 := by
            intro T
            by_cases hIT : I ⊆ T.val
            · by_cases hTS : T.val ⊆ S.val
              · simp [indicatorMonomial, hIT, hTS]
              · have : indicatorMonomial (m := n) (k := m) T.val S = 0 :=
                    indicatorMonomial_eq_zero_of_not_subset (m := n) (k := m) T.val S hTS
                simp [hIT, hTS, this]
            · simp [hIT]
          calc
            (∑ T : Slice n d,
              if I ⊆ T.val then indicatorMonomial (m := n) (k := m) T.val S else (0 : ℝ))
                = ∑ T : Slice n d, if I ⊆ T.val ∧ T.val ⊆ S.val then (1 : ℝ) else 0 := by
                    refine Finset.sum_congr rfl ?_
                    intro T _hT
                    exact h1 T
            _ = ((Finset.univ : Finset (Slice n d)).filter
                  (fun T => I ⊆ T.val ∧ T.val ⊆ S.val)).card := by
                    simp
        simpa [hcount] using this
      have hmon : indicatorMonomial (m := n) (k := m) I S = 1 :=
        indicatorMonomial_eq_one_of_subset (m := n) (k := m) I S hIS
      have hsum' :
          (∑ T : Slice n d,
            if I ⊆ T.val then indicatorMonomial (m := n) (k := m) T.val S else (0 : ℝ))
            = (Nat.choose (m - I.card) (d - I.card) : ℝ) := by
        simpa using hsum
      calc
        indicatorMonomial (m := n) (k := m) I S
            = (1 : ℝ) := hmon
        _ = (Nat.choose (m - I.card) (d - I.card) : ℝ)⁻¹ *
              (Nat.choose (m - I.card) (d - I.card) : ℝ) := by
              symm
              exact inv_mul_cancel₀ (a := (Nat.choose (m - I.card) (d - I.card) : ℝ)) hcoeff_pos
        _ = (Nat.choose (m - I.card) (d - I.card) : ℝ)⁻¹ *
              (∑ T : Slice n d,
                if I ⊆ T.val then indicatorMonomial (m := n) (k := m) T.val S else (0 : ℝ)) := by
              simp [hsum']
        _ = (Nat.choose (m - I.card) (d - I.card) : ℝ)⁻¹ *
              (∑ T : Slice n d,
                (if I ⊆ T.val then indicatorMonomial (m := n) (k := m) T.val else 0) S) := by
              congr 1
              refine Finset.sum_congr rfl ?_
              intro T _hT
              by_cases hIT : I ⊆ T.val
              · simp [hIT]
              · simp [hIT]
    · -- I not subset of S, so both sides are 0.
      have hsum :
          (∑ T : Slice n d,
            if I ⊆ T.val then indicatorMonomial (m := n) (k := m) T.val S else (0 : ℝ)) = 0 := by
        classical
        apply Finset.sum_eq_zero
        intro T _hT
        by_cases hIT : I ⊆ T.val
        · have hTS : ¬T.val ⊆ S.val := by
            intro hTS
            exact hIS (hIT.trans hTS)
          have : indicatorMonomial (m := n) (k := m) T.val S = 0 :=
            indicatorMonomial_eq_zero_of_not_subset (m := n) (k := m) T.val S hTS
          simp [hIT, this]
        · simp [hIT]
      have hmon : indicatorMonomial (m := n) (k := m) I S = 0 :=
        indicatorMonomial_eq_zero_of_not_subset (m := n) (k := m) I S hIS
      have hsum' :
          (∑ T : Slice n d,
            if I ⊆ T.val then indicatorMonomial (m := n) (k := m) T.val S else (0 : ℝ))
            = 0 := by
        simpa using hsum
      calc
        indicatorMonomial (m := n) (k := m) I S
            = (0 : ℝ) := hmon
        _ = (Nat.choose (m - I.card) (d - I.card) : ℝ)⁻¹ *
              (∑ T : Slice n d,
                if I ⊆ T.val then indicatorMonomial (m := n) (k := m) T.val S else (0 : ℝ)) := by
              simp [hsum']
        _ = (Nat.choose (m - I.card) (d - I.card) : ℝ)⁻¹ *
              (∑ T : Slice n d,
                (if I ⊆ T.val then indicatorMonomial (m := n) (k := m) T.val else 0) S) := by
              congr 1
              refine Finset.sum_congr rfl ?_
              intro T _hT
              by_cases hIT : I ⊆ T.val
              · simp [hIT]
              · simp [hIT]
  unfold indicatorSpanEq
  have h_term :
      ∀ T : Slice n d,
        (if I ⊆ T.val then indicatorMonomial (m := n) (k := m) T.val else 0)
          ∈ Submodule.span ℝ
              { f | ∃ I : Finset (Fin n), I.card = d ∧
                  f = indicatorMonomial (m := n) (k := m) I } := by
    intro T
    by_cases hIT : I ⊆ T.val
    · apply Submodule.subset_span
      refine ⟨T.val, by simp, ?_⟩
      simp [hIT]
    · simp [hIT]
  have h_sum :
      (∑ T : Slice n d,
        if I ⊆ T.val then indicatorMonomial (m := n) (k := m) T.val else 0)
        ∈ indicatorSpanEq n m d := by
    exact Submodule.sum_mem _ (by intro T _; exact h_term T)
  rw [h_expand]
  exact Submodule.smul_mem _ _ h_sum

lemma indicatorSpanLe_eq_indicatorSpanEq (n m d : ℕ) [DecidableEq (Fin n)]
    (hdm : d ≤ m) :
    indicatorSpanLe n m d = indicatorSpanEq n m d := by
  classical
  apply le_antisymm
  · -- Any degree ≤ d indicator is a linear combination of degree-d indicators.
    unfold indicatorSpanLe
    refine Submodule.span_le.mpr ?_
    intro f hf
    obtain ⟨I, hI, rfl⟩ := hf
    exact indicatorMonomial_in_indicatorSpanEq (n := n) (m := m) (d := d) I hI hdm
  · -- Trivial inclusion.
    unfold indicatorSpanEq indicatorSpanLe
    refine Submodule.span_le.mpr ?_
    intro f hf
    obtain ⟨I, hI, rfl⟩ := hf
    apply Submodule.subset_span
    exact ⟨I, by simp [hI], rfl⟩

lemma polyFilt_eq_indicatorSpanEq (n m d : ℕ) [DecidableEq (Fin n)]
    (hdm : d ≤ m) :
    polyFilt n m d = indicatorSpanEq n m d := by
  have h1 : polyFilt n m d = indicatorSpanLe n m d :=
    polyFilt_eq_indicatorSpanLe n m d
  have h2 : indicatorSpanLe n m d = indicatorSpanEq n m d :=
    indicatorSpanLe_eq_indicatorSpanEq n m d hdm
  simp [h1, h2]

end IndicatorSpan

/-! ### Inclusion matrices and rank connections -/

section InclusionMatrix

variable {n m d : ℕ} [DecidableEq (Fin n)]

/-- The set-inclusion matrix `W_{t,k}(n)`. -/
noncomputable def inclusionMatrix (n t k : ℕ) :
    Matrix (Slice n t) (Slice n k) ℝ :=
  fun T K => if T.val ⊆ K.val then 1 else 0

lemma inclusionMatrix_row (n t k : ℕ) [DecidableEq (Fin n)] (T : Slice n t) :
    (inclusionMatrix n t k).row T = indicatorMonomial T.val := by
  ext S
  simp [Matrix.row, inclusionMatrix, indicatorMonomial]

lemma indicatorSpanEq_eq_span_rows (n m d : ℕ) [DecidableEq (Fin n)] :
    indicatorSpanEq n m d =
      Submodule.span ℝ (Set.range (inclusionMatrix n d m).row) := by
  classical
  unfold indicatorSpanEq
  congr 1
  ext f
  constructor
  · intro hf
    rcases hf with ⟨I, hI, rfl⟩
    refine ⟨⟨I, hI⟩, ?_⟩
    ext S
    simp [Matrix.row, inclusionMatrix, indicatorMonomial]
  · intro hf
    rcases hf with ⟨T, rfl⟩
    refine ⟨T.val, by simp, ?_⟩
    ext S
    simp [Matrix.row, inclusionMatrix, indicatorMonomial]

lemma finrank_indicatorSpanEq_eq_rank (n m d : ℕ) [DecidableEq (Fin n)] :
    Module.finrank ℝ (indicatorSpanEq n m d) = (inclusionMatrix n d m).rank := by
  classical
  have h := (Matrix.rank_eq_finrank_span_row (A := inclusionMatrix n d m))
  have h' :
      Module.finrank ℝ (indicatorSpanEq n m d) =
        Module.finrank ℝ (Submodule.span ℝ (Set.range (inclusionMatrix n d m).row)) := by
    rw [indicatorSpanEq_eq_span_rows]
  have h'' : Module.finrank ℝ (Submodule.span ℝ (Set.range (inclusionMatrix n d m).row)) =
      (inclusionMatrix n d m).rank := by
    simpa using h.symm
  exact h'.trans h''

end InclusionMatrix

/-! ### Splitting slices by the last element -/

section SliceSplit

variable {n : ℕ} [DecidableEq (Fin (n + 1))]

omit [DecidableEq (Fin (n + 1))] in
lemma castSucc_ne_last (i : Fin n) : (Fin.castSucc i : Fin (n + 1)) ≠ Fin.last n := by
  exact ne_of_lt (Fin.castSucc_lt_last i)

omit [DecidableEq (Fin (n + 1))] in
lemma mem_range_castSucc_iff_ne_last (x : Fin (n + 1)) :
    x ∈ Set.range (Fin.castSucc : Fin n → Fin (n + 1)) ↔ x ≠ Fin.last n := by
  constructor
  · rintro ⟨i, rfl⟩
    exact castSucc_ne_last i
  · intro hx
    rcases Fin.exists_castSucc_eq.2 hx with ⟨i, rfl⟩
    exact ⟨i, rfl⟩

/-- The image of `s ⊆ Fin n` in `Fin (n + 1)` under `Fin.castSucc`. -/
noncomputable def castSuccFinset (s : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  s.map Fin.castSuccEmb

omit [DecidableEq (Fin (n + 1))] in
lemma last_not_mem_castSuccFinset (s : Finset (Fin n)) :
    Fin.last n ∉ castSuccFinset s := by
  classical
  intro h
  rcases Finset.mem_map.1 h with ⟨i, hi, h_eq⟩
  have : (Fin.castSucc i : Fin (n + 1)) ≠ Fin.last n := castSucc_ne_last i
  exact this (by simp at h_eq)

omit [DecidableEq (Fin (n + 1))] in
lemma card_castSuccFinset (s : Finset (Fin n)) :
    (castSuccFinset s).card = s.card := by
  classical
  simp [castSuccFinset]

omit [DecidableEq (Fin (n + 1))] in
lemma castSuccFinset_subset_iff {A B : Finset (Fin n)} :
    castSuccFinset (n := n) A ⊆ castSuccFinset (n := n) B ↔ A ⊆ B := by
  classical
  have h :=
    (Finset.map_subset_iff_subset_preimage (f := Fin.castSuccEmb)
      (s := A) (t := castSuccFinset (n := n) B))
  simp [castSuccFinset]

lemma castSuccFinset_union_last_subset_iff {A B : Finset (Fin n)} :
    castSuccFinset (n := n) A ∪ {Fin.last n} ⊆
        castSuccFinset (n := n) B ∪ {Fin.last n} ↔ A ⊆ B := by
  classical
  constructor
  · intro h
    -- Any element of castSuccFinset A cannot be last.
    have h_sub : castSuccFinset (n := n) A ⊆ castSuccFinset (n := n) B := by
      intro x hx
      have hx_in : x ∈ castSuccFinset (n := n) B ∪ {Fin.last n} :=
        h (Finset.mem_union.mpr (Or.inl hx))
      rcases Finset.mem_union.mp hx_in with hxB | hxlast
      · exact hxB
      · -- x = last is impossible
        have hx_ne : x ≠ Fin.last n := by
          intro hx_eq
          subst hx_eq
          exact last_not_mem_castSuccFinset (n := n) A hx
        have hx_eq : x = Fin.last n := by simpa using hxlast
        exact (hx_ne hx_eq).elim
    exact (castSuccFinset_subset_iff (n := n)).1 h_sub
  · intro h
    have h_sub : castSuccFinset (n := n) A ⊆ castSuccFinset (n := n) B :=
      (castSuccFinset_subset_iff (n := n)).2 h
    exact Finset.union_subset_union h_sub (by simp)

lemma castSuccFinset_subset_union_last_iff {A B : Finset (Fin n)} :
    castSuccFinset (n := n) A ⊆ castSuccFinset (n := n) B ∪ {Fin.last n} ↔ A ⊆ B := by
  classical
  constructor
  · intro h
    have h_sub : castSuccFinset (n := n) A ⊆ castSuccFinset (n := n) B := by
      intro x hx
      have hx' : x ∈ castSuccFinset (n := n) B ∪ {Fin.last n} := h hx
      rcases Finset.mem_union.mp hx' with hxB | hxlast
      · exact hxB
      · -- x = last is impossible
        have hx_ne : x ≠ Fin.last n := by
          intro hx_eq
          subst hx_eq
          exact last_not_mem_castSuccFinset (n := n) A hx
        have hx_eq : x = Fin.last n := by simpa using hxlast
        exact (hx_ne hx_eq).elim
    exact (castSuccFinset_subset_iff (n := n)).1 h_sub
  · intro h
    have h_sub : castSuccFinset (n := n) A ⊆ castSuccFinset (n := n) B :=
      (castSuccFinset_subset_iff (n := n)).2 h
    exact h_sub.trans (Finset.subset_union_left)

lemma card_preimage_castSucc (s : Finset (Fin (n + 1)))
    (hs : ∀ x ∈ s, x ≠ Fin.last n) :
    (s.preimage (Fin.castSucc : Fin n → Fin (n + 1))
        (Fin.castSucc_injective n).injOn).card = s.card := by
  classical
  have h_filter :
      {x ∈ s | x ∈ Set.range (Fin.castSucc : Fin n → Fin (n + 1))} = s := by
    ext x
    constructor
    · intro hx
      exact (Finset.mem_filter.mp hx).1
    · intro hx
      have hx_range : x ∈ Set.range (Fin.castSucc : Fin n → Fin (n + 1)) := by
        have hx_ne : x ≠ Fin.last n := hs x hx
        exact (mem_range_castSucc_iff_ne_last (n := n) x).2 hx_ne
      exact Finset.mem_filter.mpr ⟨hx, hx_range⟩
  have h_card :=
    (Finset.card_preimage s (Fin.castSucc : Fin n → Fin (n + 1))
      (Fin.castSucc_injective n).injOn)
  rw [h_filter] at h_card
  simpa using h_card

lemma castSuccFinset_preimage_eq (s : Finset (Fin (n + 1)))
    (hs : ∀ x ∈ s, x ≠ Fin.last n) :
    castSuccFinset (n := n)
        (s.preimage (Fin.castSucc : Fin n → Fin (n + 1))
          (Fin.castSucc_injective n).injOn) = s := by
  classical
  have h_surj : Set.SurjOn (Fin.castSucc : Fin n → Fin (n + 1))
      ((Fin.castSucc : Fin n → Fin (n + 1)) ⁻¹' (s : Set (Fin (n + 1))))
      (s : Set (Fin (n + 1))) := by
    intro y hy
    have hy_ne : y ≠ Fin.last n := hs y hy
    rcases (mem_range_castSucc_iff_ne_last (n := n) y).2 hy_ne with ⟨x, rfl⟩
    refine ⟨x, ?_, rfl⟩
    simpa using hy
  have h_bij : Set.BijOn (Fin.castSucc : Fin n → Fin (n + 1))
      ((Fin.castSucc : Fin n → Fin (n + 1)) ⁻¹' (s : Set (Fin (n + 1))))
      (s : Set (Fin (n + 1))) := by
    refine ⟨?_, (Fin.castSucc_injective n).injOn, h_surj⟩
    intro x hx
    exact hx
  have h_image :
      (s.preimage (Fin.castSucc : Fin n → Fin (n + 1))
        (Fin.castSucc_injective n).injOn).image
          (Fin.castSucc : Fin n → Fin (n + 1)) = s := by
    simpa using
      (Finset.image_preimage_of_bij (f := (Fin.castSucc : Fin n → Fin (n + 1))) s h_bij)
  simpa [castSuccFinset, Finset.map_eq_image] using h_image

/-- Remove `Fin.last n` from `s ⊆ Fin (n + 1)` and pull the rest back to `Fin n`. -/
noncomputable def dropLastFinset (s : Finset (Fin (n + 1))) :
    Finset (Fin n) :=
  (s.erase (Fin.last n)).preimage (Fin.castSucc : Fin n → Fin (n + 1))
    (Fin.castSucc_injective n).injOn

lemma dropLastFinset_card (s : Finset (Fin (n + 1))) (h : Fin.last n ∈ s) :
    (dropLastFinset (n := n) s).card = s.card - 1 := by
  classical
  have h_erase : (s.erase (Fin.last n)).card = s.card - 1 := by
    simpa using Finset.card_erase_of_mem h
  have h_range : ∀ x ∈ s.erase (Fin.last n), x ≠ Fin.last n := by
    intro x hx
    exact Finset.ne_of_mem_erase hx
  have h_card_pre :
      (dropLastFinset (n := n) s).card = (s.erase (Fin.last n)).card := by
    simpa [dropLastFinset] using
      card_preimage_castSucc (n := n) (s := s.erase (Fin.last n)) h_range
  simpa [h_erase] using h_card_pre

/-- Pull `s ⊆ Fin (n + 1)` back to `Fin n` along `Fin.castSucc` (intended for `s` not
containing `Fin.last n`). -/
noncomputable def dropNoLastFinset (s : Finset (Fin (n + 1))) :
    Finset (Fin n) :=
  s.preimage (Fin.castSucc : Fin n → Fin (n + 1)) (Fin.castSucc_injective n).injOn

lemma dropNoLastFinset_card (s : Finset (Fin (n + 1))) (h : Fin.last n ∉ s) :
    (dropNoLastFinset (n := n) s).card = s.card := by
  classical
  have h_range : ∀ x ∈ s, x ≠ Fin.last n := by
    intro x hx
    exact ne_of_mem_of_not_mem hx h
  simpa [dropNoLastFinset] using card_preimage_castSucc (n := n) (s := s) h_range

/-- A `k`-subset of `Fin n`, viewed as a `k`-subset of `Fin (n + 1)` avoiding the last element. -/
noncomputable def castSuccSlice (k : ℕ) : Slice n k → Slice (n + 1) k :=
  fun S => ⟨castSuccFinset (n := n) S.val, by
    simp [card_castSuccFinset]⟩

/-- A `k`-subset `S` of `Fin n` sent to the `(k + 1)`-subset `S ∪ {last}` of `Fin (n + 1)`. -/
noncomputable def insertLastSlice (k : ℕ) : Slice n k → Slice (n + 1) (k + 1) :=
  fun S =>
    ⟨castSuccFinset (n := n) S.val ∪ {Fin.last n}, by
      classical
      have hlast : Fin.last n ∉ castSuccFinset (n := n) S.val :=
        last_not_mem_castSuccFinset (n := n) S.val
      have hcard : (castSuccFinset (n := n) S.val).card = k := by
        simp [card_castSuccFinset]
      -- union with last adds 1 element
      have hcard' : (castSuccFinset (n := n) S.val ∪ {Fin.last n}).card =
          (castSuccFinset (n := n) S.val).card + 1 := by
        simpa [Finset.union_singleton] using
          (Finset.card_insert_of_notMem hlast)
      have : (castSuccFinset (n := n) S.val ∪ {Fin.last n}).card = k + 1 := by
        calc
          (castSuccFinset (n := n) S.val ∪ {Fin.last n}).card
              = (castSuccFinset (n := n) S.val).card + 1 := hcard'
          _ = k + 1 := by simp [hcard]
      exact this⟩

/-- A `(k + 1)`-subset of `Fin (n + 1)` containing the last element, with that element
removed, as a `k`-subset of `Fin n`. -/
noncomputable def dropLastSlice (k : ℕ) (S : Slice (n + 1) (k + 1))
    (h : Fin.last n ∈ S.val) : Slice n k :=
  ⟨dropLastFinset (n := n) S.val, by
    have hcard := dropLastFinset_card (n := n) (s := S.val) h
    simpa [S.property] using hcard⟩

/-- A `k`-subset of `Fin (n + 1)` avoiding the last element, as a `k`-subset of `Fin n`. -/
noncomputable def dropNoLastSlice (k : ℕ) (S : Slice (n + 1) k)
    (h : Fin.last n ∉ S.val) : Slice n k :=
  ⟨dropNoLastFinset (n := n) S.val, by
    have hcard := dropNoLastFinset_card (n := n) (s := S.val) h
    simpa [S.property] using hcard⟩

/-- The `(k + 1)`-subsets of `Fin (n + 1)` containing the last element correspond to the
`k`-subsets of `Fin n`. -/
noncomputable def sliceWithLastEquiv (k : ℕ) :
    {S : Slice (n + 1) (k + 1) // Fin.last n ∈ S.val} ≃ Slice n k where
  toFun S := dropLastSlice (n := n) k S.1 S.2
  invFun T := ⟨insertLastSlice (n := n) k T, by
    classical
    simp [insertLastSlice, castSuccFinset]⟩
  left_inv S := by
    classical
    apply Subtype.ext
    ext x
    by_cases hx_last : x = Fin.last n
    · subst hx_last
      simp [dropLastSlice, insertLastSlice, castSuccFinset, S.2]
    · -- case `x ≠ last`
      have hpre :
          castSuccFinset (n := n) (dropLastFinset (n := n) S.1.val) =
            S.1.val.erase (Fin.last n) := by
        have h_no_last : ∀ y ∈ S.1.val.erase (Fin.last n), y ≠ Fin.last n := by
          intro y hy
          exact Finset.ne_of_mem_erase hy
        simpa [dropLastFinset] using
          (castSuccFinset_preimage_eq (n := n) (s := S.1.val.erase (Fin.last n)) h_no_last)
      -- membership away from last reduces to membership in the erase.
      have hx_mem :
          x ∈ castSuccFinset (n := n) (dropLastFinset (n := n) S.1.val) ↔
            x ∈ S.1.val.erase (Fin.last n) := by
        simp [hpre]
      simp [dropLastSlice, insertLastSlice, hx_last, hx_mem,
        Finset.mem_erase]
  right_inv T := by
    classical
    -- dropLast (insertLast T) = T
    apply Subtype.ext
    ext x
    simp [dropLastSlice, insertLastSlice, dropLastFinset, castSuccFinset]

/-- The `k`-subsets of `Fin (n + 1)` avoiding the last element correspond to the `k`-subsets of
`Fin n`. -/
noncomputable def sliceWithoutLastEquiv (k : ℕ) :
    {S : Slice (n + 1) k // Fin.last n ∉ S.val} ≃ Slice n k where
  toFun S := dropNoLastSlice (n := n) k S.1 S.2
  invFun T := ⟨castSuccSlice (n := n) k T, by
    classical
    simp [castSuccSlice, castSuccFinset]⟩
  left_inv S := by
    classical
    apply Subtype.ext
    ext x
    by_cases hx_last : x = Fin.last n
    · subst hx_last
      have hleft :
          Fin.last n ∉
            castSuccFinset (n := n) (dropNoLastFinset (n := n) S.1.val) := by
        exact last_not_mem_castSuccFinset (n := n) _
      simp [dropNoLastSlice, castSuccSlice, hleft, S.2]
    · -- preimage/map for elements not last
      have hpre :
          castSuccFinset (n := n) (dropNoLastFinset (n := n) S.1.val) = S.1.val := by
        have h_no_last : ∀ y ∈ S.1.val, y ≠ Fin.last n := by
          intro y hy
          exact ne_of_mem_of_not_mem hy S.2
        simpa [dropNoLastFinset] using
          (castSuccFinset_preimage_eq (n := n) (s := S.1.val) h_no_last)
      have hx_mem :
          x ∈ castSuccFinset (n := n) (dropNoLastFinset (n := n) S.1.val) ↔ x ∈ S.1.val := by
        simp [hpre]
      simp [dropNoLastSlice, castSuccSlice, hx_mem]
  right_inv T := by
    classical
    apply Subtype.ext
    ext x
    simp [dropNoLastSlice, castSuccSlice, dropNoLastFinset, castSuccFinset]

end SliceSplit


/-! ### Inclusion-matrix recurrence (de Caen) -/

section InclusionRecurrence

open scoped Matrix

variable {n t k l : ℕ} [DecidableEq (Fin n)]

lemma inclusionMatrix_mul (n t k l : ℕ) [DecidableEq (Fin n)]
    (htk : t ≤ k):
    inclusionMatrix n t k * inclusionMatrix n k l =
      (Nat.choose (l - t) (k - t) : ℝ) • inclusionMatrix n t l := by
  classical
  have hdec : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  cases hdec
  ext T L
  have hsum_eq :
      (∑ K : Slice n k,
        if K.val ⊆ L.val then if T.val ⊆ K.val then (1 : ℝ) else 0 else 0) =
        ∑ K : Slice n k, if T.val ⊆ K.val ∧ K.val ⊆ L.val then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl ?_
    intro K _hK
    by_cases hKL : K.val ⊆ L.val
    · by_cases hTK : T.val ⊆ K.val
      · simp [hKL, hTK]
      · simp [hKL, hTK]
    · simp [hKL]
  by_cases hTL : T.val ⊆ L.val
  · -- count the number of intermediate k-slices
    have hI_card : T.val.card ≤ k := by
      simpa [T.property] using htk
    have hcount :
        ((Finset.univ : Finset (Slice n k)).filter
            (fun K => T.val ⊆ K.val ∧ K.val ⊆ L.val)).card =
          Nat.choose (l - T.val.card) (k - T.val.card) := by
      exact card_slices_between (n := n) (m := l) (d := k) L T.val hTL hI_card
    have hsum :
        (∑ K : Slice n k,
          if T.val ⊆ K.val ∧ K.val ⊆ L.val then (1 : ℝ) else 0)
          = (Nat.choose (l - T.val.card) (k - T.val.card) : ℝ) := by
      have hsum_card :
          (∑ K : Slice n k,
            if T.val ⊆ K.val ∧ K.val ⊆ L.val then (1 : ℝ) else 0) =
            ((Finset.univ : Finset (Slice n k)).filter
              (fun K => T.val ⊆ K.val ∧ K.val ⊆ L.val)).card := by
        simp
      simp [hcount]
    have hTL' : (inclusionMatrix n t l) T L = (1 : ℝ) := by
      simp [inclusionMatrix, hTL]
    have hsum_nested :
        (∑ x : Slice n k,
          if x.val ⊆ L.val then if T.val ⊆ x.val then (1 : ℝ) else 0 else 0)
          = (Nat.choose (l - T.val.card) (k - T.val.card) : ℝ) := by
      simpa using (hsum_eq.trans hsum)
    have hprod :
        (inclusionMatrix n t k * inclusionMatrix n k l) T L =
          (Nat.choose (l - T.val.card) (k - T.val.card) : ℝ) := by
      simpa [Matrix.mul_apply, inclusionMatrix] using hsum_nested
    calc
      (inclusionMatrix n t k * inclusionMatrix n k l) T L
          = (Nat.choose (l - T.val.card) (k - T.val.card) : ℝ) := hprod
      _ = (Nat.choose (l - t) (k - t) : ℝ) := by
            simp [T.property]
      _ = (Nat.choose (l - t) (k - t) : ℝ) * (inclusionMatrix n t l) T L := by
            simp [inclusionMatrix, hTL]
      _ = (Nat.choose (l - t) (k - t) : ℝ) • inclusionMatrix n t l T L := by
            simp [smul_eq_mul]
  · -- no intermediate k-slices, sum is zero
    have hsum :
        (∑ K : Slice n k,
          if T.val ⊆ K.val ∧ K.val ⊆ L.val then (1 : ℝ) else 0) = 0 := by
      classical
      refine Finset.sum_eq_zero ?_
      intro K _hK
      by_cases hTK : T.val ⊆ K.val
      · have hKL : ¬K.val ⊆ L.val := by
          intro hKL
          exact hTL (hTK.trans hKL)
        simp [hTK, hKL]
      · simp [hTK]
    have hTL' : (inclusionMatrix n t l) T L = 0 := by
      simp [inclusionMatrix, hTL]
    have hsum_nested :
        (∑ x : Slice n k,
          if x.val ⊆ L.val then if T.val ⊆ x.val then (1 : ℝ) else 0 else 0) = 0 := by
      simpa using (hsum_eq.trans hsum)
    have hprod :
        (inclusionMatrix n t k * inclusionMatrix n k l) T L = 0 := by
      simpa [Matrix.mul_apply, inclusionMatrix] using hsum_nested
    calc
      (inclusionMatrix n t k * inclusionMatrix n k l) T L = 0 := hprod
      _ = (Nat.choose (l - t) (k - t) : ℝ) * (inclusionMatrix n t l) T L := by
            simp [inclusionMatrix, hTL]
      _ = (Nat.choose (l - t) (k - t) : ℝ) • inclusionMatrix n t l T L := by
            simp [smul_eq_mul]

section SplitEquiv

variable {n t k : ℕ} [DecidableEq (Fin n)] [DecidableEq (Fin (n + 1))]

/-- Splitting the `(t + 1)`-subsets of `Fin (n + 1)` by whether they contain the last element:
those that do correspond to `Slice n t`, the others to `Slice n (t + 1)`. Used to index the rows
of the inclusion-matrix recurrence. -/
noncomputable def rowSplitEquivSucc (n t : ℕ) :
    Slice (n + 1) (t + 1) ≃ Sum (Slice n t) (Slice n (t + 1)) := by
  classical
  let s : Set (Slice (n + 1) (t + 1)) := {S | Fin.last n ∈ S.val}
  have e1 : s ≃ Slice n t := by
    change { S : Slice (n + 1) (t + 1) // Fin.last n ∈ S.val } ≃ Slice n t
    exact sliceWithLastEquiv (n := n) (k := t)
  have e2 : (sᶜ : Set (Slice (n + 1) (t + 1))) ≃ Slice n (t + 1) := by
    change { S : Slice (n + 1) (t + 1) // Fin.last n ∉ S.val } ≃ Slice n (t + 1)
    exact sliceWithoutLastEquiv (n := n) (k := t + 1)
  exact (Equiv.Set.sumCompl s).symm.trans (Equiv.sumCongr e1 e2)

/-- The same splitting as `rowSplitEquivSucc` for the `(k + 1)`-subsets indexing the columns:
`Slice n k` (containing the last element) and `Slice n (k + 1)` (avoiding it). -/
noncomputable def colSplitEquivSucc (n k : ℕ) :
    Slice (n + 1) (k + 1) ≃ Sum (Slice n k) (Slice n (k + 1)) := by
  classical
  let s : Set (Slice (n + 1) (k + 1)) := {S | Fin.last n ∈ S.val}
  have e1 : s ≃ Slice n k := by
    change { S : Slice (n + 1) (k + 1) // Fin.last n ∈ S.val } ≃ Slice n k
    exact sliceWithLastEquiv (n := n) (k := k)
  have e2 : (sᶜ : Set (Slice (n + 1) (k + 1))) ≃ Slice n (k + 1) := by
    change { S : Slice (n + 1) (k + 1) // Fin.last n ∉ S.val } ≃ Slice n (k + 1)
    exact sliceWithoutLastEquiv (n := n) (k := k + 1)
  exact (Equiv.Set.sumCompl s).symm.trans (Equiv.sumCongr e1 e2)

@[simp] lemma rowSplitEquivSucc_symm_inl (n t : ℕ) [DecidableEq (Fin n)]
    [DecidableEq (Fin (n + 1))] (r : Slice n t) :
    (rowSplitEquivSucc n t).symm (Sum.inl r) =
      (sliceWithLastEquiv (n := n) (k := t)).symm r := by
  classical
  have hdec : (inferInstance : DecidableEq (Fin (n + 1))) =
      instDecidableEqFin (n + 1) := by
    exact Subsingleton.elim _ _
  cases hdec
  change
    (Equiv.Set.sumCompl {S : Slice (n + 1) (t + 1) | Fin.last n ∈ S.val})
        (Sum.inl ((sliceWithLastEquiv (n := n) (k := t)).symm r)) =
      (sliceWithLastEquiv (n := n) (k := t)).symm r
  exact Equiv.Set.sumCompl_apply_inl
    (s := {S : Slice (n + 1) (t + 1) | Fin.last n ∈ S.val})
    (x := (sliceWithLastEquiv (n := n) (k := t)).symm r)

@[simp] lemma rowSplitEquivSucc_symm_inr (n t : ℕ) [DecidableEq (Fin n)]
    [DecidableEq (Fin (n + 1))] (r : Slice n (t + 1)) :
    (rowSplitEquivSucc n t).symm (Sum.inr r) =
      (sliceWithoutLastEquiv (n := n) (k := t + 1)).symm r := by
  classical
  have hdec : (inferInstance : DecidableEq (Fin (n + 1))) =
      instDecidableEqFin (n + 1) := by
    exact Subsingleton.elim _ _
  cases hdec
  change
    (Equiv.Set.sumCompl {S : Slice (n + 1) (t + 1) | Fin.last n ∈ S.val})
        (Sum.inr ((sliceWithoutLastEquiv (n := n) (k := t + 1)).symm r)) =
      (sliceWithoutLastEquiv (n := n) (k := t + 1)).symm r
  exact Equiv.Set.sumCompl_apply_inr
    (s := {S : Slice (n + 1) (t + 1) | Fin.last n ∈ S.val})
    (x := (sliceWithoutLastEquiv (n := n) (k := t + 1)).symm r)

@[simp] lemma colSplitEquivSucc_symm_inl (n k : ℕ) [DecidableEq (Fin n)]
    [DecidableEq (Fin (n + 1))] (r : Slice n k) :
    (colSplitEquivSucc n k).symm (Sum.inl r) =
      (sliceWithLastEquiv (n := n) (k := k)).symm r := by
  classical
  have hdec : (inferInstance : DecidableEq (Fin (n + 1))) =
      instDecidableEqFin (n + 1) := by
    exact Subsingleton.elim _ _
  cases hdec
  change
    (Equiv.Set.sumCompl {S : Slice (n + 1) (k + 1) | Fin.last n ∈ S.val})
        (Sum.inl ((sliceWithLastEquiv (n := n) (k := k)).symm r)) =
      (sliceWithLastEquiv (n := n) (k := k)).symm r
  exact Equiv.Set.sumCompl_apply_inl
    (s := {S : Slice (n + 1) (k + 1) | Fin.last n ∈ S.val})
    (x := (sliceWithLastEquiv (n := n) (k := k)).symm r)

@[simp] lemma colSplitEquivSucc_symm_inr (n k : ℕ) [DecidableEq (Fin n)]
    [DecidableEq (Fin (n + 1))] (r : Slice n (k + 1)) :
    (colSplitEquivSucc n k).symm (Sum.inr r) =
      (sliceWithoutLastEquiv (n := n) (k := k + 1)).symm r := by
  classical
  have hdec : (inferInstance : DecidableEq (Fin (n + 1))) =
      instDecidableEqFin (n + 1) := by
    exact Subsingleton.elim _ _
  cases hdec
  change
    (Equiv.Set.sumCompl {S : Slice (n + 1) (k + 1) | Fin.last n ∈ S.val})
        (Sum.inr ((sliceWithoutLastEquiv (n := n) (k := k + 1)).symm r)) =
      (sliceWithoutLastEquiv (n := n) (k := k + 1)).symm r
  exact Equiv.Set.sumCompl_apply_inr
    (s := {S : Slice (n + 1) (k + 1) | Fin.last n ∈ S.val})
    (x := (sliceWithoutLastEquiv (n := n) (k := k + 1)).symm r)

lemma inclusionMatrix_reindex_block_succ (n t k : ℕ) [DecidableEq (Fin n)]
    [DecidableEq (Fin (n + 1))] :
    (inclusionMatrix (n + 1) (t + 1) (k + 1)).reindex
        (rowSplitEquivSucc n t) (colSplitEquivSucc n k) =
      Matrix.fromBlocks
        (inclusionMatrix n t k)
        0
        (inclusionMatrix n (t + 1) k)
        (inclusionMatrix n (t + 1) (k + 1)) := by
  classical
  simp only [Slice, Matrix.reindex_apply]
  ext r c
  cases r with
  | inl r =>
    cases c with
    | inl c =>
      -- row with last, column with last
      have hsubset :
          insert (Fin.last n) (castSuccFinset (n := n) r.val) ⊆
            insert (Fin.last n) (castSuccFinset (n := n) c.val) ↔ r.val ⊆ c.val := by
        rw [Finset.insert_eq, Finset.insert_eq]
        nth_rw 1 [Finset.union_comm]
        nth_rw 2 [Finset.union_comm]
        exact (castSuccFinset_union_last_subset_iff (n := n) (A := r.val) (B := c.val))
      simp only [Slice, Matrix.submatrix_apply, inclusionMatrix, rowSplitEquivSucc_symm_inl,
          sliceWithLastEquiv, insertLastSlice, Finset.union_singleton, Equiv.coe_fn_symm_mk, colSplitEquivSucc_symm_inl,
          Matrix.fromBlocks_apply₁₁]
      by_cases h : r.val ⊆ c.val
      · have h' :
            insert (Fin.last n) (castSuccFinset (n := n) r.val) ⊆
              insert (Fin.last n) (castSuccFinset (n := n) c.val) := (hsubset.mpr h)
        simp only [h', ↓reduceIte, h]
      · have h' :
            ¬insert (Fin.last n) (castSuccFinset (n := n) r.val) ⊆
              insert (Fin.last n) (castSuccFinset (n := n) c.val) := (hsubset.not.mpr h)
        simp only [h', ↓reduceIte, h]
    | inr c =>
      -- row with last, column without last
      have hnot :
          ¬insert (Fin.last n) (castSuccFinset (n := n) r.val) ⊆
              castSuccFinset (n := n) c.val := by
        intro hsub
        have : Fin.last n ∈ castSuccFinset (n := n) c.val := by
          exact hsub (by simp)
        exact last_not_mem_castSuccFinset (n := n) c.val this
      simp only [Slice, Matrix.submatrix_apply, inclusionMatrix, rowSplitEquivSucc_symm_inl,
        sliceWithLastEquiv, insertLastSlice, Finset.union_singleton, Equiv.coe_fn_symm_mk, colSplitEquivSucc_symm_inr,
        sliceWithoutLastEquiv, castSuccSlice, hnot, ↓reduceIte, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
  | inr r =>
    simp [inclusionMatrix, sliceWithoutLastEquiv, castSuccSlice]
    cases c with
    | inl c =>
      -- row without last, column with last
      have hsubset :
          castSuccFinset (n := n) r.val ⊆
              insert (Fin.last n) (castSuccFinset (n := n) c.val) ↔ r.val ⊆ c.val := by
        rw [Finset.insert_eq]
        nth_rw 1 [Finset.union_comm]
        exact (castSuccFinset_subset_union_last_iff (n := n) (A := r.val) (B := c.val))
      by_cases h : r.val ⊆ c.val
      · have h' :
            castSuccFinset (n := n) r.val ⊆
                insert (Fin.last n) (castSuccFinset (n := n) c.val) := (hsubset.mpr h)
        simp only [colSplitEquivSucc_symm_inl, Slice, sliceWithLastEquiv, insertLastSlice, Finset.union_singleton,
          Equiv.coe_fn_symm_mk, h', ↓reduceIte, Matrix.fromBlocks_apply₂₁, inclusionMatrix, h]
      · have h' :
            ¬castSuccFinset (n := n) r.val ⊆
                insert (Fin.last n) (castSuccFinset (n := n) c.val) := (hsubset.not.mpr h)
        simp only [colSplitEquivSucc_symm_inl, Slice, sliceWithLastEquiv, insertLastSlice, Finset.union_singleton,
          Equiv.coe_fn_symm_mk, h', ↓reduceIte, Matrix.fromBlocks_apply₂₁, inclusionMatrix, h]
    | inr c =>
      simp only [colSplitEquivSucc_symm_inr, Slice, sliceWithoutLastEquiv, castSuccSlice, Equiv.coe_fn_symm_mk,
        Matrix.fromBlocks_apply₂₂, inclusionMatrix]
      -- row without last, column without last
      have hsubset :
          castSuccFinset (n := n) r.val ⊆ castSuccFinset (n := n) c.val ↔ r.val ⊆ c.val := by
        simpa using (castSuccFinset_subset_iff (n := n) (A := r.val) (B := c.val))
      by_cases h : r.val ⊆ c.val
      · have h' : castSuccFinset (n := n) r.val ⊆ castSuccFinset (n := n) c.val :=
          (hsubset.mpr h)
        simp only [h', ↓reduceIte, h]
      · have h' : ¬castSuccFinset (n := n) r.val ⊆ castSuccFinset (n := n) c.val :=
          (hsubset.not.mpr h)
        simp only [h', ↓reduceIte, h]

end SplitEquiv

section BlockRank

open scoped Matrix

variable {M M₂ : Type*} [AddCommGroup M] [AddCommGroup M₂]
  [Module ℝ M] [Module ℝ M₂]

/-- The product of two submodules, as an abstract product, is linearly equivalent to
`Submodule.prod S T`. -/
noncomputable def submoduleProdEquiv (S : Submodule ℝ M) (T : Submodule ℝ M₂) :
    (S × T) ≃ₗ[ℝ] Submodule.prod S T :=
  { toFun := fun x => ⟨(x.1.1, x.2.1), ⟨x.1.2, x.2.2⟩⟩
    invFun := fun x => ⟨⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩⟩
    left_inv := by
      intro x
      cases x
      rfl
    right_inv := by
      intro x
      cases x
      rfl
    map_add' := by
      intro x y
      ext <;> rfl
    map_smul' := by
      intro c x
      ext <;> rfl }

lemma finrank_submodule_prod [FiniteDimensional ℝ M] [FiniteDimensional ℝ M₂]
    (S : Submodule ℝ M) (T : Submodule ℝ M₂) :
    Module.finrank ℝ (Submodule.prod S T) =
      Module.finrank ℝ S + Module.finrank ℝ T := by
  classical
  have h :
      Module.finrank ℝ (Submodule.prod S T) =
        Module.finrank ℝ (S × T) := by
    simpa using (LinearEquiv.finrank_eq (submoduleProdEquiv (S := S) (T := T))).symm

  -- `Module.Free` does not synthesize reliably for submodule carrier types; instead, obtain
  -- concrete finite bases using the PID structure of `ℝ` and compute `finrank` from them.
  let bM : Module.Basis (Fin (Module.finrank ℝ M)) ℝ M := Module.finBasis ℝ M
  let bM₂ : Module.Basis (Fin (Module.finrank ℝ M₂)) ℝ M₂ := Module.finBasis ℝ M₂
  rcases (Submodule.basisOfPid (R := ℝ) (M := M) bM S) with ⟨nS, bS⟩
  rcases (Submodule.basisOfPid (R := ℝ) (M := M₂) bM₂ T) with ⟨nT, bT⟩
  have hS : Module.finrank ℝ S = nS := by
    simpa using (Module.finrank_eq_card_basis (R := ℝ) (M := S) bS)
  have hT : Module.finrank ℝ T = nT := by
    simpa using (Module.finrank_eq_card_basis (R := ℝ) (M := T) bT)
  have hST : Module.finrank ℝ (S × T) = nS + nT := by
    let bST : Module.Basis (Fin nS ⊕ Fin nT) ℝ (S × T) := Module.Basis.prod bS bT
    simpa [bST] using (Module.finrank_eq_card_basis (R := ℝ) (M := S × T) bST)

  calc
    Module.finrank ℝ (Submodule.prod S T) = Module.finrank ℝ (S × T) := h
    _ = Module.finrank ℝ S + Module.finrank ℝ T := by
          simp [hS, hT]

lemma finrank_range_prodMap {M₁ M₂ M₃ M₄ : Type*}
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃] [AddCommGroup M₄]
    [Module ℝ M₁] [Module ℝ M₂] [Module ℝ M₃] [Module ℝ M₄]
    [FiniteDimensional ℝ M₁] [FiniteDimensional ℝ M₂]
    [FiniteDimensional ℝ M₃] [FiniteDimensional ℝ M₄]
    (f : M₁ →ₗ[ℝ] M₂) (g : M₃ →ₗ[ℝ] M₄) :
    Module.finrank ℝ (LinearMap.range (LinearMap.prodMap f g)) =
      Module.finrank ℝ (LinearMap.range f) + Module.finrank ℝ (LinearMap.range g) := by
  have h_fg :=
    LinearMap.finrank_range_add_finrank_ker (LinearMap.prodMap f g)
  have h_fg' :
      Module.finrank ℝ (LinearMap.range (LinearMap.prodMap f g)) +
          (Module.finrank ℝ (LinearMap.ker f) + Module.finrank ℝ (LinearMap.ker g)) =
        Module.finrank ℝ M₁ + Module.finrank ℝ M₃ := by
    have h := h_fg
    rw [LinearMap.ker_prodMap, finrank_submodule_prod, Module.finrank_prod] at h
    simpa using h
  have hf := LinearMap.finrank_range_add_finrank_ker f
  have hg := LinearMap.finrank_range_add_finrank_ker g
  omega

lemma rank_fromBlocks_diag {n l o m : Type*}
    [Fintype n] [Fintype l] [Fintype o] [Fintype m]
    [DecidableEq n] [DecidableEq l] [DecidableEq o] [DecidableEq m]
    (B : Matrix n l ℝ) (D : Matrix o m ℝ) :
    (Matrix.fromBlocks B 0 0 D).rank = B.rank + D.rank := by
  classical
  let e_dom : (l ⊕ m → ℝ) ≃ₗ[ℝ] (l → ℝ) × (m → ℝ) :=
    LinearEquiv.sumArrowLequivProdArrow l m ℝ ℝ
  let e_cod : (n ⊕ o → ℝ) ≃ₗ[ℝ] (n → ℝ) × (o → ℝ) :=
    LinearEquiv.sumArrowLequivProdArrow n o ℝ ℝ
  let M : Matrix (n ⊕ o) (l ⊕ m) ℝ := Matrix.fromBlocks B 0 0 D
  have h_map :
      e_cod.toLinearMap ∘ₗ M.mulVecLin ∘ₗ e_dom.symm.toLinearMap =
        (B.mulVecLin).prodMap (D.mulVecLin) := by
    refine LinearMap.ext ?_
    intro x
    rcases x with ⟨x, y⟩
    have h_inl : (e_dom.symm (x, y)) ∘ Sum.inl = x := by
      funext a
      simp only [Function.comp_apply, LinearEquiv.sumArrowLequivProdArrow_symm_apply_inl, e_dom]
    have h_inr : (e_dom.symm (x, y)) ∘ Sum.inr = y := by
      funext b
      simp only [Function.comp_apply, LinearEquiv.sumArrowLequivProdArrow_symm_apply_inr, e_dom]
    -- Compare the two components in the product.
    ext i <;>
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, Matrix.mulVecBilin_apply,
        Matrix.fromBlocks_mulVec, h_inl, h_inr, Matrix.zero_mulVec, add_zero, zero_add,
        LinearEquiv.sumArrowLequivProdArrow_apply_fst, LinearEquiv.sumArrowLequivProdArrow_apply_snd,
        Sum.elim_inl, Sum.elim_inr, LinearMap.prodMap_apply, e_cod, M, e_dom]
  have h_range_pre :
      LinearMap.range (M.mulVecLin ∘ₗ e_dom.symm.toLinearMap) =
        LinearMap.range M.mulVecLin := by
    -- `e_dom.symm` is surjective.
    have h_top : LinearMap.range e_dom.symm.toLinearMap = ⊤ := by
      simp only [LinearEquiv.range]
    simp only [LinearEquiv.range_comp]
  have h_rank :
      Module.finrank ℝ (LinearMap.range M.mulVecLin) =
        Module.finrank ℝ (LinearMap.range (e_cod.toLinearMap ∘ₗ M.mulVecLin ∘ₗ
          e_dom.symm.toLinearMap)) := by
    -- Post-compose by a linear equivalence; pre-composition doesn't change range.
    have h_range :
        LinearMap.range (e_cod.toLinearMap ∘ₗ M.mulVecLin ∘ₗ e_dom.symm.toLinearMap) =
          Submodule.map (e_cod.toLinearMap)
            (LinearMap.range (M.mulVecLin ∘ₗ e_dom.symm.toLinearMap)) := by
      simp only [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    have h_map_finrank :
        Module.finrank ℝ
            (Submodule.map (e_cod.toLinearMap)
              (LinearMap.range (M.mulVecLin ∘ₗ e_dom.symm.toLinearMap))) =
          Module.finrank ℝ (LinearMap.range (M.mulVecLin ∘ₗ e_dom.symm.toLinearMap)) := by
      simpa using (LinearEquiv.finrank_map_eq
        (e_cod : (n ⊕ o → ℝ) ≃ₗ[ℝ] (n → ℝ) × (o → ℝ))
        (LinearMap.range (M.mulVecLin ∘ₗ e_dom.symm.toLinearMap)))
    calc
      Module.finrank ℝ (LinearMap.range M.mulVecLin)
          = Module.finrank ℝ (LinearMap.range (M.mulVecLin ∘ₗ e_dom.symm.toLinearMap)) := by
            exact
              (congrArg
                (fun S : Submodule ℝ (n ⊕ o → ℝ) => Module.finrank ℝ S)
                h_range_pre.symm)
      _ = Module.finrank ℝ
            (Submodule.map (e_cod.toLinearMap)
              (LinearMap.range (M.mulVecLin ∘ₗ e_dom.symm.toLinearMap))) := by
            simpa using h_map_finrank.symm
      _ = Module.finrank ℝ
            (LinearMap.range (e_cod.toLinearMap ∘ₗ M.mulVecLin ∘ₗ e_dom.symm.toLinearMap)) := by
            exact
              (congrArg
                (fun S : Submodule ℝ ((n → ℝ) × (o → ℝ)) => Module.finrank ℝ S)
                h_range).symm
  have h_rank' :
      Module.finrank ℝ (LinearMap.range (e_cod.toLinearMap ∘ₗ M.mulVecLin ∘ₗ
        e_dom.symm.toLinearMap)) =
        Module.finrank ℝ (LinearMap.range ((B.mulVecLin).prodMap (D.mulVecLin))) := by
    exact
      (congrArg
        (fun f : (l → ℝ) × (m → ℝ) →ₗ[ℝ] (n → ℝ) × (o → ℝ) =>
          Module.finrank ℝ (LinearMap.range f))
        h_map)
  have h_prod :=
    finrank_range_prodMap (f := B.mulVecLin) (g := D.mulVecLin)
  -- `Matrix.rank` is the finrank of the range of `mulVecLin`.
  have h_total :
      Module.finrank ℝ (LinearMap.range M.mulVecLin) =
        Module.finrank ℝ (LinearMap.range B.mulVecLin) +
          Module.finrank ℝ (LinearMap.range D.mulVecLin) := by
    calc
      Module.finrank ℝ (LinearMap.range M.mulVecLin)
          = Module.finrank ℝ
              (LinearMap.range (e_cod.toLinearMap ∘ₗ M.mulVecLin ∘ₗ e_dom.symm.toLinearMap)) := by
                exact h_rank
      _ = Module.finrank ℝ
            (LinearMap.range ((B.mulVecLin).prodMap (D.mulVecLin))) := by
            simpa [h_map] using h_rank'
      _ = Module.finrank ℝ (LinearMap.range B.mulVecLin) +
            Module.finrank ℝ (LinearMap.range D.mulVecLin) := by
            simpa using h_prod
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin B,
    ← Matrix.finrank_range_mulVecLin D]
  exact h_total

lemma rank_smul_ne_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (c : ℝ) (hc : c ≠ 0) (A : Matrix m n ℝ) :
    (c • A).rank = A.rank := by
  classical
  have hdet : IsUnit (Matrix.det (Matrix.diagonal (fun _ : m => c))) := by
    have hdet' :
        Matrix.det (Matrix.diagonal (fun _ : m => c)) = c ^ Fintype.card m := by
      simp only [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]
    have hpow : (c ^ Fintype.card m : ℝ) ≠ 0 := pow_ne_zero _ hc
    exact isUnit_iff_ne_zero.mpr (by simpa [hdet'] using hpow)
  have hmul : c • A = (Matrix.diagonal (fun _ : m => c)) * A := by
    simpa using (Matrix.smul_eq_diagonal_mul (M := A) (a := c))
  calc
    (c • A).rank = ((Matrix.diagonal (fun _ : m => c)) * A).rank := by
      simp only [hmul]
    _ = A.rank := by
      simpa using
        (Matrix.rank_mul_eq_right_of_isUnit_det
          (A := Matrix.diagonal (fun _ : m => c)) (B := A) hdet)

lemma rank_fromBlocks_special {p n l m : Type*}
    [Fintype p] [Fintype n] [Fintype l] [Fintype m]
    [DecidableEq p] [DecidableEq n] [DecidableEq l] [DecidableEq m]
    (A : Matrix p n ℝ) (B : Matrix n l ℝ) (C : Matrix l m ℝ) :
    (Matrix.fromBlocks (A * B) 0 B (B * C)).rank =
      B.rank + (A * B * C).rank := by
  classical
  let M : Matrix (p ⊕ n) (l ⊕ m) ℝ := Matrix.fromBlocks (A * B) 0 B (B * C)
  let Pmat : Matrix (p ⊕ n) (p ⊕ n) ℝ :=
    Matrix.fromBlocks (1 : Matrix p p ℝ) (-A) 0 (1 : Matrix n n ℝ)
  let Qmat : Matrix (l ⊕ m) (l ⊕ m) ℝ :=
    Matrix.fromBlocks (1 : Matrix l l ℝ) (-C) 0 (1 : Matrix m m ℝ)
  have hdetP : IsUnit (Matrix.det Pmat) := by
    have hdet : Matrix.det Pmat = (1 : ℝ) := by
      simp only [Matrix.det_fromBlocks_one₂₂, Matrix.mul_zero, sub_zero, Matrix.det_one, Pmat]
    simp only [hdet, isUnit_iff_ne_zero, ne_eq, one_ne_zero, not_false_eq_true]
  have hdetQ : IsUnit (Matrix.det Qmat) := by
    have hdet : Matrix.det Qmat = (1 : ℝ) := by
      simp only [Matrix.det_fromBlocks_one₂₂, Matrix.mul_zero, sub_zero, Matrix.det_one, Qmat]
    simp only [hdet, isUnit_iff_ne_zero, ne_eq, one_ne_zero, not_false_eq_true]
  have hPM :
      Pmat * M = Matrix.fromBlocks 0 (-(A * (B * C))) B (B * C) := by
    -- Block multiplication with a unit upper-triangular matrix.
    simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.neg_mul, add_neg_cancel, Matrix.mul_zero, zero_add,
      Matrix.zero_mul, Pmat, M]
  have hPMQ :
      Pmat * M * Qmat = Matrix.fromBlocks 0 (-(A * (B * C))) B 0 := by
    -- Another block multiplication cancels the bottom-right block.
    simp only [hPM, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.mul_neg,
      Matrix.zero_mul, neg_zero, zero_add, neg_add_cancel, Qmat]
  have h_rankP : (Pmat * M).rank = M.rank := by
    simpa using (Matrix.rank_mul_eq_right_of_isUnit_det (A := Pmat) (B := M) hdetP)
  have h_rankQ : (Pmat * M * Qmat).rank = (Pmat * M).rank := by
    simpa using (Matrix.rank_mul_eq_left_of_isUnit_det (A := Qmat) (B := Pmat * M) hdetQ)
  have h_rankM : M.rank = (Matrix.fromBlocks 0 (-(A * (B * C))) B 0).rank := by
    calc
      M.rank = (Pmat * M).rank := by simpa using h_rankP.symm
      _ = (Pmat * M * Qmat).rank := by simpa using h_rankQ.symm
      _ = (Matrix.fromBlocks 0 (-(A * (B * C))) B 0).rank := by simp only [hPMQ]
  have h_swap :
      (Matrix.fromBlocks 0 (-(A * (B * C))) B 0).reindex
          (Equiv.refl _) (Equiv.sumComm _ _) =
        Matrix.fromBlocks (-(A * (B * C))) 0 0 B := by
    ext i j
    cases i <;> cases j <;> simp only [Matrix.reindex_apply, Equiv.refl_symm, Equiv.coe_refl, Equiv.sumComm_symm, Equiv.sumComm_apply,
      Matrix.submatrix_apply, id_eq, Sum.swap_inl, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Sum.swap_inr]
  have h_rank_swap :
      (Matrix.fromBlocks 0 (-(A * (B * C))) B 0).rank =
        (Matrix.fromBlocks (-(A * (B * C))) 0 0 B).rank := by
    simpa [h_swap] using
      (Matrix.rank_reindex (em := Equiv.refl (p ⊕ n)) (en := Equiv.sumComm l m)
        (A := Matrix.fromBlocks 0 (-(A * (B * C))) B 0)).symm
  have h_neg :
      (-(A * (B * C))).rank = (A * (B * C)).rank := by
    have hsmul : (-1 : ℝ) • (A * (B * C)) = -(A * (B * C)) := by
      ext i j
      simp
    -- `rank_smul_ne_zero` is stated for scalar multiples; rewrite `(-1) • X` as `-X`.
    simpa [hsmul] using
      (rank_smul_ne_zero (c := (-1 : ℝ)) (hc := by norm_num) (A := A * (B * C)))
  have h_diag :
      (Matrix.fromBlocks (-(A * (B * C))) 0 0 B).rank =
        (A * (B * C)).rank + B.rank := by
    calc
      (Matrix.fromBlocks (-(A * (B * C))) 0 0 B).rank
          = (-(A * (B * C))).rank + B.rank := rank_fromBlocks_diag _ _
      _ = (A * (B * C)).rank + B.rank := by
            simp only [h_neg]
  have h_assoc_rank : (A * (B * C)).rank = (A * B * C).rank := by
    have h_assoc : A * (B * C) = A * B * C := by
      simpa using (Matrix.mul_assoc A B C).symm
    simp only [h_assoc]
  calc
    (Matrix.fromBlocks (A * B) 0 B (B * C)).rank
        = (Matrix.fromBlocks 0 (-(A * (B * C))) B 0).rank := by
            simpa [M] using h_rankM
    _ = (Matrix.fromBlocks (-(A * (B * C))) 0 0 B).rank := h_rank_swap
    _ = (A * B * C).rank + B.rank := by
          simpa [h_assoc_rank] using h_diag
    _ = B.rank + (A * B * C).rank := by ac_rfl

end BlockRank

/-! ### de Caen recurrence for inclusion matrix ranks -/

/-- De Caen's recurrence for inclusion-matrix ranks: for `t < k`,
`rank W_{t+1,k+1}(n+1) = rank W_{t+1,k}(n) + rank W_{t,k+1}(n)`. -/
lemma inclusionMatrix_rank_rec_succ (n t k : ℕ) [DecidableEq (Fin n)]
    [DecidableEq (Fin (n + 1))] (htk : t < k) :
    (inclusionMatrix (n + 1) (t + 1) (k + 1)).rank =
      (inclusionMatrix n (t + 1) k).rank + (inclusionMatrix n t (k + 1)).rank := by
  classical
  have hkt_pos : 0 < k - t := Nat.sub_pos_of_lt htk
  have hkt_ne : ((k - t : ℕ) : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hkt_pos)
  let A : Matrix (Slice n t) (Slice n (t + 1)) ℝ :=
    (1 / ((k - t : ℕ) : ℝ)) • inclusionMatrix n t (t + 1)
  let B : Matrix (Slice n (t + 1)) (Slice n k) ℝ := inclusionMatrix n (t + 1) k
  let C : Matrix (Slice n k) (Slice n (k + 1)) ℝ :=
    (1 / ((k - t : ℕ) : ℝ)) • inclusionMatrix n k (k + 1)
  have h_reindex := inclusionMatrix_reindex_block_succ n t k
  have h_rank_reindex :
      (inclusionMatrix (n + 1) (t + 1) (k + 1)).rank =
        (Matrix.fromBlocks (inclusionMatrix n t k) 0 (inclusionMatrix n (t + 1) k)
          (inclusionMatrix n (t + 1) (k + 1))).rank := by
    calc
      (inclusionMatrix (n + 1) (t + 1) (k + 1)).rank =
          ((inclusionMatrix (n + 1) (t + 1) (k + 1)).reindex
            (rowSplitEquivSucc n t) (colSplitEquivSucc n k)).rank := by
            simp
      _ = (Matrix.fromBlocks (inclusionMatrix n t k) 0 (inclusionMatrix n (t + 1) k)
            (inclusionMatrix n (t + 1) (k + 1))).rank := by
            simp only [Slice, h_reindex]
  have hmul1 :
      inclusionMatrix n t (t + 1) * inclusionMatrix n (t + 1) k =
        ((k - t : ℕ) : ℝ) • inclusionMatrix n t k := by
    have h := inclusionMatrix_mul n t (t + 1) k (by omega)
    simpa [Nat.choose_one_right] using h
  have hAB : A * B = inclusionMatrix n t k := by
    calc
      A * B =
          (1 / ((k - t : ℕ) : ℝ)) •
            (inclusionMatrix n t (t + 1) * inclusionMatrix n (t + 1) k) := by
              simp only [Slice, one_div, Matrix.smul_mul, A, B]
      _ = (1 / ((k - t : ℕ) : ℝ)) • (((k - t : ℕ) : ℝ) • inclusionMatrix n t k) := by
            simp only [Slice, one_div, hmul1]
      _ = inclusionMatrix n t k := by
            simp only [Slice, one_div, smul_smul, ne_eq, hkt_ne, not_false_eq_true, inv_mul_cancel₀, one_smul]
  have hchoose2_nat : Nat.choose (k - t) (k - t - 1) = k - t := by
    have h_le : k - t - 1 ≤ k - t := by exact Nat.sub_le _ _
    have h_symm := Nat.choose_symm (n := k - t) (k := k - t - 1) h_le
    have hdiff : (k - t) - (k - t - 1) = 1 := by omega
    calc
      Nat.choose (k - t) (k - t - 1)
          = Nat.choose (k - t) ((k - t) - (k - t - 1)) := by
              simp only [tsub_le_iff_right, le_add_iff_nonneg_right, zero_le, Nat.choose_symm]
      _ = Nat.choose (k - t) 1 := by simp only [hdiff, Nat.choose_one_right]
      _ = k - t := by simp only [Nat.choose_one_right]
  have hmul2 :
      inclusionMatrix n (t + 1) k * inclusionMatrix n k (k + 1) =
        ((k - t : ℕ) : ℝ) • inclusionMatrix n (t + 1) (k + 1) := by
    have h := inclusionMatrix_mul n (t + 1) k (k + 1) (by omega)
    have hsub : k - (t + 1) = k - t - 1 := by omega
    have hchoose2 : (Nat.choose (k - t) (k - (t + 1)) : ℝ) = ((k - t : ℕ) : ℝ) := by
      have h' : (Nat.choose (k - t) (k - t - 1) : ℝ) = ((k - t : ℕ) : ℝ) := by
        exact_mod_cast hchoose2_nat
      simpa [hsub] using h'
    simpa [hchoose2] using h
  have hBC : B * C = inclusionMatrix n (t + 1) (k + 1) := by
    calc
      B * C =
          (1 / ((k - t : ℕ) : ℝ)) •
            (inclusionMatrix n (t + 1) k * inclusionMatrix n k (k + 1)) := by
              simp only [Slice, one_div, Matrix.mul_smul, B, C]
      _ = (1 / ((k - t : ℕ) : ℝ)) • (((k - t : ℕ) : ℝ) • inclusionMatrix n (t + 1) (k + 1)) := by
            simp only [Slice, one_div, hmul2]
      _ = inclusionMatrix n (t + 1) (k + 1) := by
            simp only [Slice, one_div, smul_smul, ne_eq, hkt_ne, not_false_eq_true, inv_mul_cancel₀, one_smul]
  have h_rank_block :
      (Matrix.fromBlocks (inclusionMatrix n t k) 0 (inclusionMatrix n (t + 1) k)
        (inclusionMatrix n (t + 1) (k + 1))).rank =
        B.rank + (A * B * C).rank := by
    have h :=
      rank_fromBlocks_special (A := A) (B := B) (C := C)
    simpa [hAB, hBC, B] using h
  have hmul3 :
      inclusionMatrix n t (t + 1) * inclusionMatrix n (t + 1) (k + 1) =
        ((k + 1 - t : ℕ) : ℝ) • inclusionMatrix n t (k + 1) := by
    have h := inclusionMatrix_mul n t (t + 1) (k + 1) (by omega)
    simpa [Nat.choose_one_right] using h
  have hABC_mat :
      A * B * C =
        (((k + 1 - t : ℕ) : ℝ) / ((k - t : ℕ) : ℝ)) • inclusionMatrix n t (k + 1) := by
    calc
      A * B * C = A * (B * C) := by simp only [Slice, Matrix.mul_assoc]
      _ = A * inclusionMatrix n (t + 1) (k + 1) := by simp [hBC]
      _ =
          (1 / ((k - t : ℕ) : ℝ)) •
            (inclusionMatrix n t (t + 1) * inclusionMatrix n (t + 1) (k + 1)) := by
              simp [A, Matrix.smul_mul]
      _ = (1 / ((k - t : ℕ) : ℝ)) • (((k + 1 - t : ℕ) : ℝ) • inclusionMatrix n t (k + 1)) := by
            simp [hmul3]
      _ = (((k + 1 - t : ℕ) : ℝ) / ((k - t : ℕ) : ℝ)) • inclusionMatrix n t (k + 1) := by
            simp [smul_smul, div_eq_mul_inv, mul_comm]
  have hscalar_ne : (((k + 1 - t : ℕ) : ℝ) / ((k - t : ℕ) : ℝ)) ≠ 0 := by
    have hnum_ne : ((k + 1 - t : ℕ) : ℝ) ≠ 0 := by
      have hnum_pos : 0 < k + 1 - t := by omega
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnum_pos)
    exact div_ne_zero hnum_ne hkt_ne
  have hABC_rank :
      (A * B * C).rank = (inclusionMatrix n t (k + 1)).rank := by
    calc
      (A * B * C).rank =
          ((((k + 1 - t : ℕ) : ℝ) / ((k - t : ℕ) : ℝ)) • inclusionMatrix n t (k + 1)).rank := by
            simp [hABC_mat]
      _ = (inclusionMatrix n t (k + 1)).rank := by
            simpa using (rank_smul_ne_zero (c := ((k + 1 - t : ℕ) : ℝ) / ((k - t : ℕ) : ℝ))
              (hc := hscalar_ne) (A := inclusionMatrix n t (k + 1)))
  calc
    (inclusionMatrix (n + 1) (t + 1) (k + 1)).rank
        = (Matrix.fromBlocks (inclusionMatrix n t k) 0 (inclusionMatrix n (t + 1) k)
            (inclusionMatrix n (t + 1) (k + 1))).rank := h_rank_reindex
    _ = B.rank + (A * B * C).rank := h_rank_block
    _ = (inclusionMatrix n (t + 1) k).rank + (inclusionMatrix n t (k + 1)).rank := by
          simp [B, hABC_rank]

end InclusionRecurrence

/-! ### Inclusion-matrix rank formula (full row rank) -/

section InclusionRank

open scoped Matrix

variable {n t k : ℕ} [DecidableEq (Fin n)]

lemma inclusionMatrix_eq_one (n t : ℕ) [DecidableEq (Fin n)] :
    inclusionMatrix n t t = (1 : Matrix (Slice n t) (Slice n t) ℝ) := by
  classical
  ext T K
  by_cases hTK : T = K
  · subst hTK
    simp [inclusionMatrix]
  · have hsub : ¬T.val ⊆ K.val := by
      intro hsub
      apply hTK
      apply Subtype.ext
      apply Finset.eq_of_subset_of_card_le hsub
      simp [T.property, K.property]
    simp [inclusionMatrix, hTK, hsub]

lemma inclusionMatrix_rank_zero (n k : ℕ) [DecidableEq (Fin n)] (hk : k ≤ n) :
    (inclusionMatrix n 0 k).rank = 1 := by
  classical
  -- There is only one 0-slice; the row is the all-ones vector, hence rank 1.
  let T0 : Slice n 0 := ⟨∅, by simp⟩
  have h_range :
      Set.range (inclusionMatrix n 0 k).row =
        { (inclusionMatrix n 0 k).row T0 } := by
    ext f
    constructor
    · rintro ⟨T, rfl⟩
      have hT : T = T0 := by
        apply Subtype.ext
        have hT_empty : T.val = (∅ : Finset (Fin n)) := by
          apply Finset.card_eq_zero.mp
          simp
        simp [T0, hT_empty]
      simp [hT]
    · intro hf
      rcases hf with rfl
      exact ⟨T0, rfl⟩
  have h_row_ne : (inclusionMatrix n 0 k).row T0 ≠ 0 := by
    have h_nonempty : Nonempty (Slice n k) := by
      have hk_pos : 0 < Nat.choose n k := Nat.choose_pos hk
      have : 0 < Fintype.card (Slice n k) := by
        simpa [Slice.card] using hk_pos
      exact Fintype.card_pos_iff.mp this
    obtain ⟨S0⟩ := h_nonempty
    intro hzero
    have hval : (inclusionMatrix n 0 k).row T0 S0 = 0 := by
      simpa using congrArg (fun f => f S0) hzero
    have hval' : (inclusionMatrix n 0 k).row T0 S0 = 1 := by
      have hsubset : T0.val ⊆ S0.val := by simp [T0]
      simp [Matrix.row, inclusionMatrix, hsubset]
    have : (1 : ℝ) = 0 := by
      calc
        (1 : ℝ) = (inclusionMatrix n 0 k).row T0 S0 := by simpa [hval']
        _ = 0 := hval
    exact one_ne_zero this
  have h_rank := Matrix.rank_eq_finrank_span_row (A := inclusionMatrix n 0 k)
  -- The span of a singleton nonzero vector has finrank 1.
  have h_span :
      (Submodule.span ℝ (Set.range (inclusionMatrix n 0 k).row)) =
        ℝ ∙ (inclusionMatrix n 0 k).row T0 := by
    classical
    simp [h_range]
  calc
    (inclusionMatrix n 0 k).rank =
        Module.finrank ℝ (Submodule.span ℝ (Set.range (inclusionMatrix n 0 k).row)) := by
          simpa using h_rank
    _ = Module.finrank ℝ (ℝ ∙ (inclusionMatrix n 0 k).row T0) := by
          rw [h_span]
    _ = 1 := by
          simpa using (finrank_span_singleton (K := ℝ) (v := (inclusionMatrix n 0 k).row T0) h_row_ne)

/-- Full row rank of the inclusion matrix: for `t ≤ k` and `t + k ≤ n`, `W_{t,k}(n)` has rank
`C(n,t)`. -/
lemma inclusionMatrix_rank_full (n t k : ℕ) [DecidableEq (Fin n)]
    (htk : t ≤ k) (hkn : t + k ≤ n) :
    (inclusionMatrix n t k).rank = Nat.choose n t := by
  classical
  induction n generalizing t k with
  | zero =>
      have ht0 : t = 0 := by omega
      have hk0 : k = 0 := by omega
      subst ht0 hk0
      have hk : (0 : ℕ) ≤ 0 := by omega
      simpa using inclusionMatrix_rank_zero (n := 0) (k := 0) hk
  | succ n ih =>
      cases t with
      | zero =>
          have hk : k ≤ n + 1 := by omega
          simpa using inclusionMatrix_rank_zero (n := n + 1) (k := k) hk
      | succ t =>
          cases k with
          | zero =>
              -- impossible since t+1 ≤ 0
              omega
          | succ k =>
              by_cases htk' : t = k
              · subst htk'
                have h_id : inclusionMatrix (n + 1) (t + 1) (t + 1) =
                    (1 : Matrix (Slice (n + 1) (t + 1)) (Slice (n + 1) (t + 1)) ℝ) := by
                  simpa using inclusionMatrix_eq_one (n := n + 1) (t := t + 1)
                -- rank of identity is card of the index set
                calc
                  (inclusionMatrix (n + 1) (t + 1) (t + 1)).rank
                      = Fintype.card (Slice (n + 1) (t + 1)) := by
                            simp [h_id]
                  _ = Nat.choose (n + 1) (t + 1) := by
                        simp
              · have htk_lt : t < k := by
                    exact lt_of_le_of_ne (Nat.succ_le_succ_iff.mp htk) htk'
                have hrec :=
                  inclusionMatrix_rank_rec_succ (n := n) (t := t) (k := k) htk_lt
                have h1 : (inclusionMatrix n (t + 1) k).rank = Nat.choose n (t + 1) := by
                  have htk1 : t + 1 ≤ k := by omega
                  have hsum1 : (t + 1) + k ≤ n := by omega
                  exact ih (t := t + 1) (k := k) htk1 hsum1
                have h2 : (inclusionMatrix n t (k + 1)).rank = Nat.choose n t := by
                  have htk2 : t ≤ k + 1 := by omega
                  have hsum2 : t + (k + 1) ≤ n := by omega
                  exact ih (t := t) (k := k + 1) htk2 hsum2
                -- rank recurrence and Pascal's rule
                calc
                  (inclusionMatrix (n + 1) (t + 1) (k + 1)).rank
                      = (inclusionMatrix n (t + 1) k).rank +
                          (inclusionMatrix n t (k + 1)).rank := hrec
                  _ = Nat.choose n (t + 1) + Nat.choose n t := by
                        simp [h1, h2]
                  _ = Nat.choose (n + 1) (t + 1) := by
                        simp [Nat.choose_succ_right, Nat.add_comm]

end InclusionRank

/-! ### Dimension of polyFilt and its orthogonal layers -/

section PolyFiltLayer

variable {n m d : ℕ} [DecidableEq (Fin n)]

/-- For `d ≤ m` and `d + m ≤ n`, the space `polyFilt n m d` of functions of degree at most `d`
on the slice has dimension `C(n,d)`. -/
lemma finrank_polyFilt_eq_choose (n m d : ℕ) [DecidableEq (Fin n)]
    (hdm : d ≤ m) (hsum : d + m ≤ n) :
    Module.finrank ℝ (polyFilt n m d) = Nat.choose n d := by
  classical
  calc
    Module.finrank ℝ (polyFilt n m d) =
        Module.finrank ℝ (indicatorSpanEq n m d) := by
          rw [polyFilt_eq_indicatorSpanEq n m d hdm]
    _ = (inclusionMatrix n d m).rank := finrank_indicatorSpanEq_eq_rank n m d
    _ = Nat.choose n d := inclusionMatrix_rank_full n d m hdm hsum

/-- The identification of functions on `Slice n m` with the Euclidean space `SliceEuclidean n m`. -/
noncomputable def sliceEuclideanEquiv (n m : ℕ) :
    (Slice n m → ℝ) ≃ₗ[ℝ] SliceEuclidean n m := by
  simpa [SliceEuclidean] using (WithLp.linearEquiv 2 ℝ (Slice n m → ℝ)).symm

/-- `polyFilt n m d`, transported to the Euclidean space `SliceEuclidean n m`. -/
noncomputable def polyFiltEuclidean (n m d : ℕ) [DecidableEq (Fin n)] :
    Submodule ℝ (SliceEuclidean n m) :=
  (polyFilt n m d).map (sliceEuclideanEquiv n m).toLinearMap

/-- The degree-`d` layer in `SliceEuclidean n m`: the orthogonal complement of the degree-`(d-1)`
functions inside the degree-`d` functions (all of `polyFiltEuclidean n m 0` for `d = 0`). -/
noncomputable def polyLayerEuclidean (n m d : ℕ) [DecidableEq (Fin n)] :
    Submodule ℝ (SliceEuclidean n m) :=
  if _ : d = 0 then polyFiltEuclidean n m 0
  else polyFiltEuclidean n m d ⊓ (polyFiltEuclidean n m (d - 1))ᗮ

/-- The degree-`d` layer `polyLayerEuclidean n m d`, pulled back to functions on `Slice n m`. -/
noncomputable def polyLayer (n m d : ℕ) [DecidableEq (Fin n)] :
    Submodule ℝ (Slice n m → ℝ) :=
  (polyLayerEuclidean n m d).comap (sliceEuclideanEquiv n m).toLinearMap

lemma polyLayerEuclidean_eq_inf (n m d : ℕ) [DecidableEq (Fin n)] (hd : d ≠ 0) :
    polyLayerEuclidean n m d =
      polyFiltEuclidean n m d ⊓ (polyFiltEuclidean n m (d - 1))ᗮ := by
  simp only [polyLayerEuclidean, hd, ↓reduceDIte]

lemma finrank_polyFiltEuclidean_eq_choose (n m d : ℕ) [DecidableEq (Fin n)]
    (hdm : d ≤ m) (hsum : d + m ≤ n) :
    Module.finrank ℝ (polyFiltEuclidean n m d) = Nat.choose n d := by
  classical
  calc
    Module.finrank ℝ (polyFiltEuclidean n m d)
        = Module.finrank ℝ ((polyFilt n m d).map (sliceEuclideanEquiv n m).toLinearMap) := rfl
    _ = Module.finrank ℝ (polyFilt n m d) := by
          simpa using
            (LinearEquiv.finrank_map_eq (sliceEuclideanEquiv n m) (polyFilt n m d))
    _ = Nat.choose n d := finrank_polyFilt_eq_choose n m d hdm hsum

lemma finrank_polyLayerEuclidean (n m d : ℕ) [DecidableEq (Fin n)]
    (hdm : d ≤ m) (hsum : d + m ≤ n) :
    Module.finrank ℝ (polyLayerEuclidean n m d) = mult_J n d := by
  classical
  by_cases h0 : d = 0
  · subst h0
    have hpf0 : Module.finrank ℝ (polyFiltEuclidean n m 0) = Nat.choose n 0 :=
      finrank_polyFiltEuclidean_eq_choose n m 0 (by omega) hsum
    have hmj : mult_J n 0 = Nat.choose n 0 := by
      simp [mult_J]
    -- `polyLayerEuclidean n m 0 = polyFiltEuclidean n m 0` by definition.
    change Module.finrank ℝ (polyFiltEuclidean n m 0) = Nat.choose n 0
    exact hpf0
  · have hdpos : 0 < d := Nat.pos_of_ne_zero h0
    have h_layer :
        polyLayerEuclidean n m d =
          polyFiltEuclidean n m d ⊓ (polyFiltEuclidean n m (d - 1))ᗮ :=
      polyLayerEuclidean_eq_inf n m d h0
    have hle_base : polyFilt n m (d - 1) ≤ polyFilt n m d :=
      polyFilt_le_of_le n m (Nat.sub_le _ _)
    have hle :
        polyFiltEuclidean n m (d - 1) ≤ polyFiltEuclidean n m d := by
      exact Submodule.map_mono (f := (sliceEuclideanEquiv n m).toLinearMap) hle_base
    have h_inf :
        polyFiltEuclidean n m (d - 1) ⊓ polyLayerEuclidean n m d = ⊥ := by
      calc
        polyFiltEuclidean n m (d - 1) ⊓ polyLayerEuclidean n m d
            =
              polyFiltEuclidean n m (d - 1) ⊓
                (polyFiltEuclidean n m d ⊓ (polyFiltEuclidean n m (d - 1))ᗮ) := by
                simp [h_layer]
        _ =
            (polyFiltEuclidean n m (d - 1) ⊓ polyFiltEuclidean n m d) ⊓
              (polyFiltEuclidean n m (d - 1))ᗮ := by
                simp [inf_assoc]
        _ = polyFiltEuclidean n m (d - 1) ⊓ (polyFiltEuclidean n m (d - 1))ᗮ := by
                simp [inf_eq_left.mpr hle]
        _ = ⊥ := by
              simpa using Submodule.inf_orthogonal_eq_bot (polyFiltEuclidean n m (d - 1))
    have h_sup :
        polyFiltEuclidean n m (d - 1) ⊔ polyLayerEuclidean n m d = polyFiltEuclidean n m d := by
      have h_sup' :
          polyFiltEuclidean n m (d - 1) ⊔
              (polyFiltEuclidean n m (d - 1))ᗮ ⊓ polyFiltEuclidean n m d =
            polyFiltEuclidean n m d := by
        simpa [sup_comm, inf_comm, inf_left_comm, inf_assoc] using
          (Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
            (K₁ := polyFiltEuclidean n m (d - 1))
            (K₂ := polyFiltEuclidean n m d) hle)
      simpa [h_layer, sup_comm, inf_comm, inf_left_comm, inf_assoc] using h_sup'
    have h_sum := Submodule.finrank_sup_add_finrank_inf_eq
      (polyFiltEuclidean n m (d - 1)) (polyLayerEuclidean n m d)
    have h_sum' :
        Module.finrank ℝ (polyFiltEuclidean n m d) =
          Module.finrank ℝ (polyFiltEuclidean n m (d - 1)) +
            Module.finrank ℝ (polyLayerEuclidean n m d) := by
      have h'' := h_sum
      rw [h_sup, h_inf] at h''
      simpa using h''
    have h_layer_dim :
        Module.finrank ℝ (polyLayerEuclidean n m d) =
          Module.finrank ℝ (polyFiltEuclidean n m d) -
            Module.finrank ℝ (polyFiltEuclidean n m (d - 1)) := by
      have h := Nat.add_sub_cancel (Module.finrank ℝ (polyFiltEuclidean n m (d - 1)))
        (Module.finrank ℝ (polyLayerEuclidean n m d))
      have h' :
          Module.finrank ℝ (polyFiltEuclidean n m d) -
            Module.finrank ℝ (polyFiltEuclidean n m (d - 1)) =
              Module.finrank ℝ (polyLayerEuclidean n m d) := by
        simp [h_sum']
      exact h'.symm
    have h_pf : Module.finrank ℝ (polyFiltEuclidean n m d) = Nat.choose n d :=
      finrank_polyFiltEuclidean_eq_choose n m d hdm hsum
    have h_pf_pred : Module.finrank ℝ (polyFiltEuclidean n m (d - 1)) = Nat.choose n (d - 1) := by
      have hdm' : d - 1 ≤ m := by
        exact Nat.le_trans (Nat.sub_le _ _) hdm
      have hsum' : d - 1 + m ≤ n := by
        exact Nat.le_trans (Nat.add_le_add_right (Nat.sub_le _ _) m) hsum
      exact finrank_polyFiltEuclidean_eq_choose n m (d - 1) hdm' hsum'
    simp [mult_J, h0, h_pf, h_pf_pred, h_layer_dim]

/-- For `d ≤ m` and `d + m ≤ n`, the degree-`d` layer has dimension `C(n,d) - C(n,d-1)`. -/
lemma finrank_polyLayer (n m d : ℕ) [DecidableEq (Fin n)]
    (hdm : d ≤ m) (hsum : d + m ≤ n) :
    Module.finrank ℝ (polyLayer n m d) = mult_J n d := by
  classical
  have h_comap :
      polyLayer n m d =
        (polyLayerEuclidean n m d).map (sliceEuclideanEquiv n m).symm.toLinearMap := by
    simpa [polyLayer] using
      (Submodule.comap_equiv_eq_map_symm (sliceEuclideanEquiv n m) (polyLayerEuclidean n m d))
  calc
    Module.finrank ℝ (polyLayer n m d) =
        Module.finrank ℝ
          ((polyLayerEuclidean n m d).map (sliceEuclideanEquiv n m).symm.toLinearMap) := by
            rw [h_comap]
    _ = Module.finrank ℝ (polyLayerEuclidean n m d) := by
          simpa using
            (LinearEquiv.finrank_map_eq (sliceEuclideanEquiv n m).symm (polyLayerEuclidean n m d))
    _ = mult_J n d := finrank_polyLayerEuclidean n m d hdm hsum

end PolyFiltLayer

/-! ### Degree drop: `polyLayer` lies in `Edeg` -/

section DegreeDrop

variable {n m d : ℕ} [DecidableEq (Fin n)]

/-- The coefficient `(m - d + 1) / (m(n - m))` of the lower-degree terms in
`markovOpLinear_indicatorMonomial_formula`: the Markov operator sends the indicator monomial
`x_I` (with `|I| = d`) to `λ_d x_I + β_d ∑_{i ∈ I} x_{I \ {i}}`. -/
noncomputable def betaDeg (n m d : ℕ) : ℝ :=
  ((m - d + 1 : ℕ) : ℝ) / ((m : ℝ) * (n - m : ℝ))

lemma step_val (S : Slice n m) (a b : Fin n) (h : (a, b) ∈ transitions S) :
    (step S a b h).val = insert b (S.val.erase a) := by
  classical
  unfold step
  simp only [Slice.swap_val]

lemma indicatorMonomial_step_eq_of_subset
    (I : Finset (Fin n)) (S : Slice n m) (a b : Fin n)
    (h : (a, b) ∈ transitions S) (hI : I ⊆ S.val) :
    indicatorMonomial I (step S a b h) = if a ∈ I then 0 else 1 := by
  classical
  by_cases ha : a ∈ I
  · have haS : a ∈ S.val := hI ha
    have hbS : b ∉ S.val := (mem_transitions.mp h).2
    have hnot : ¬ I ⊆ (step S a b h).val := by
      intro hsub
      have : a ∈ (step S a b h).val := hsub ha
      have ha_not : a ∉ (step S a b h).val := by
        unfold step
        simpa using (Slice.swap_nmem_of_mem S haS hbS)
      exact ha_not this
    have hmon : indicatorMonomial I (step S a b h) = 0 :=
      indicatorMonomial_eq_zero_of_not_subset I _ hnot
    simp [ha, hmon]
  · have hI_erase : I ⊆ S.val.erase a := by
      intro x hx
      have hxS : x ∈ S.val := hI hx
      have hxa : x ≠ a := by
        intro hxa
        subst hxa
        exact ha hx
      exact Finset.mem_erase.mpr ⟨hxa, hxS⟩
    have hI_step : I ⊆ (step S a b h).val := by
      intro x hx
      have hx' : x ∈ S.val.erase a := hI_erase hx
      have : x ∈ insert b (S.val.erase a) := by
        exact Finset.mem_insert.mpr (Or.inr hx')
      simpa [step_val] using this
    have hmon : indicatorMonomial I (step S a b h) = 1 :=
      indicatorMonomial_eq_one_of_subset I _ hI_step
    simp [ha, hmon]

lemma indicatorMonomial_step_eq_of_missing_one
    (I : Finset (Fin n)) (S : Slice n m) (a b : Fin n)
    (h : (a, b) ∈ transitions S) {x : Fin n} (hmiss : I \ S.val = {x}) :
    indicatorMonomial I (step S a b h) =
      if (a ∉ I ∧ b = x) then 1 else 0 := by
  classical
  have hx_mem : x ∈ I := by
    have : x ∈ (I \ S.val) := by
      simp [hmiss]
    exact (Finset.mem_sdiff.mp this).1
  have hx_not : x ∉ S.val := by
    have : x ∈ (I \ S.val) := by
      simp [hmiss]
    exact (Finset.mem_sdiff.mp this).2
  by_cases ha : a ∈ I
  · have haS : a ∈ S.val := (mem_transitions.mp h).1
    have hnot : ¬ I ⊆ (step S a b h).val := by
      intro hsub
      have : a ∈ (step S a b h).val := hsub ha
      have ha_not : a ∉ (step S a b h).val := by
        unfold step
        have hbS : b ∉ S.val := (mem_transitions.mp h).2
        simpa using (Slice.swap_nmem_of_mem S haS hbS)
      exact ha_not this
    have hmon : indicatorMonomial I (step S a b h) = 0 :=
      indicatorMonomial_eq_zero_of_not_subset I _ hnot
    simp [ha, hmon]
  · by_cases hb : b = x
    · have hI_erase : I.erase x ⊆ S.val := by
        intro y hy
        have hyne : y ≠ x := (Finset.mem_erase.mp hy).1
        have hyI : y ∈ I := (Finset.mem_erase.mp hy).2
        by_contra hyS
        have hy_missing : y ∈ I \ S.val := Finset.mem_sdiff.mpr ⟨hyI, hyS⟩
        have : y = x := by
          have : y ∈ ({x} : Finset (Fin n)) := by
            simpa [hmiss] using hy_missing
          simpa using (Finset.mem_singleton.mp this)
        exact hyne this
      have hI_step : I ⊆ (step S a b h).val := by
        intro y hy
        by_cases hyx : y = x
        · subst hyx
          have : y ∈ insert b (S.val.erase a) := by
            simp [hb]
          simpa [step_val] using this
        · have hyI' : y ∈ I.erase x := by
            exact Finset.mem_erase.mpr ⟨hyx, hy⟩
          have hyS : y ∈ S.val := hI_erase hyI'
          have hya : y ≠ a := by
            intro hya
            subst hya
            exact ha hy
          have : y ∈ S.val.erase a := Finset.mem_erase.mpr ⟨hya, hyS⟩
          have : y ∈ insert b (S.val.erase a) := Finset.mem_insert.mpr (Or.inr this)
          simpa [step_val] using this
      have hmon : indicatorMonomial I (step S a b h) = 1 :=
        indicatorMonomial_eq_one_of_subset I _ hI_step
      have hcond : a ∉ I ∧ b = x := ⟨ha, hb⟩
      calc
        indicatorMonomial I (step S a b h) = 1 := hmon
        _ = if (a ∉ I ∧ b = x) then (1 : ℝ) else 0 := by simp [hcond]
    · have hx_not_step : x ∉ (step S a b h).val := by
        -- x ∉ S and b ≠ x, so x ∉ insert b (S.erase a)
        have : x ∉ insert b (S.val.erase a) := by
          intro hx
          have hx' : x = b ∨ x ∈ S.val.erase a := by
            simpa using (Finset.mem_insert.mp hx)
          cases hx' with
          | inl hxb => exact hb hxb.symm
          | inr hxS =>
              exact hx_not (Finset.mem_erase.mp hxS).2
        simpa [step_val] using this
      have hnot : ¬ I ⊆ (step S a b h).val := by
        intro hsub
        have : x ∈ (step S a b h).val := hsub hx_mem
        exact hx_not_step this
      have hmon : indicatorMonomial I (step S a b h) = 0 :=
        indicatorMonomial_eq_zero_of_not_subset I _ hnot
      have hcond : ¬ (a ∉ I ∧ b = x) := by
        intro hcond
        exact hb hcond.2
      calc
        indicatorMonomial I (step S a b h) = 0 := hmon
        _ = if (a ∉ I ∧ b = x) then (1 : ℝ) else 0 := by simp [hcond]

lemma indicatorMonomial_step_eq_zero_of_missing_ge_two
    (I : Finset (Fin n)) (S : Slice n m) (a b : Fin n)
    (h : (a, b) ∈ transitions S) (hcard : 2 ≤ (I \ S.val).card) :
    indicatorMonomial I (step S a b h) = 0 := by
  classical
  have hnot : ¬ I ⊆ (step S a b h).val := by
    intro hsub
    have hcard_le : (I \ S.val).card ≤ 1 := by
      apply (Finset.card_le_one).2
      intro x hx y hy
      have hxI : x ∈ I := (Finset.mem_sdiff.mp hx).1
      have hxS : x ∉ S.val := (Finset.mem_sdiff.mp hx).2
      have hyI : y ∈ I := (Finset.mem_sdiff.mp hy).1
      have hyS : y ∉ S.val := (Finset.mem_sdiff.mp hy).2
      have hx_step : x ∈ (step S a b h).val := hsub hxI
      have hy_step : y ∈ (step S a b h).val := hsub hyI
      have hx_eq : x = b := by
        have : x ∈ insert b (S.val.erase a) := by simpa [step_val] using hx_step
        have hx' : x = b ∨ x ∈ S.val.erase a := by simpa using (Finset.mem_insert.mp this)
        cases hx' with
        | inl hxb => exact hxb
        | inr hxS' => exact (hxS (Finset.mem_erase.mp hxS').2).elim
      have hy_eq : y = b := by
        have : y ∈ insert b (S.val.erase a) := by simpa [step_val] using hy_step
        have hy' : y = b ∨ y ∈ S.val.erase a := by simpa using (Finset.mem_insert.mp this)
        cases hy' with
        | inl hyb => exact hyb
        | inr hyS' => exact (hyS (Finset.mem_erase.mp hyS').2).elim
      simp [hx_eq, hy_eq]
    exact (Nat.not_le_of_gt hcard) hcard_le
  exact indicatorMonomial_eq_zero_of_not_subset I _ hnot

lemma sum_indicatorMonomial_erase_of_subset
    (I : Finset (Fin n)) (S : Slice n m) (hI : I ⊆ S.val) :
    ∑ i ∈ I, indicatorMonomial (I.erase i) S = (I.card : ℝ) := by
  classical
  have hterm : ∀ i ∈ I, indicatorMonomial (I.erase i) S = 1 := by
    intro i hi
    have hsubset : I.erase i ⊆ S.val := by
      exact Finset.Subset.trans (Finset.erase_subset i I) hI
    exact indicatorMonomial_eq_one_of_subset _ _ hsubset
  calc
    ∑ i ∈ I, indicatorMonomial (I.erase i) S
        = ∑ i ∈ I, (1 : ℝ) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            exact hterm i hi
    _ = (I.card : ℝ) := by
          simp [Finset.sum_const]

lemma sum_indicatorMonomial_erase_of_missing_one
    (I : Finset (Fin n)) (S : Slice n m) {x : Fin n} (hmiss : I \ S.val = {x}) :
    ∑ i ∈ I, indicatorMonomial (I.erase i) S = (1 : ℝ) := by
  classical
  have hx_mem : x ∈ I := by
    have : x ∈ (I \ S.val) := by
      simp [hmiss]
    exact (Finset.mem_sdiff.mp this).1
  have hx_not : x ∉ S.val := by
    have : x ∈ (I \ S.val) := by
      simp [hmiss]
    exact (Finset.mem_sdiff.mp this).2
  have hsubset : I.erase x ⊆ S.val := by
    intro y hy
    have hyne : y ≠ x := (Finset.mem_erase.mp hy).1
    have hyI : y ∈ I := (Finset.mem_erase.mp hy).2
    by_contra hyS
    have hy_missing : y ∈ I \ S.val := Finset.mem_sdiff.mpr ⟨hyI, hyS⟩
    have : y = x := by
      have : y ∈ ({x} : Finset (Fin n)) := by
        simpa [hmiss] using hy_missing
      simpa using (Finset.mem_singleton.mp this)
    exact hyne this
  have hterm_x : indicatorMonomial (I.erase x) S = 1 :=
    indicatorMonomial_eq_one_of_subset _ _ hsubset
  have hterm_ne : ∀ i ∈ I, i ≠ x → indicatorMonomial (I.erase i) S = 0 := by
    intro i hi hix
    have hx_mem_erase : x ∈ I.erase i := by
      exact Finset.mem_erase.mpr ⟨hix.symm, hx_mem⟩
    have hnot : ¬ I.erase i ⊆ S.val := by
      intro hsub
      have : x ∈ S.val := hsub hx_mem_erase
      exact hx_not this
    exact indicatorMonomial_eq_zero_of_not_subset _ _ hnot
  calc
    ∑ i ∈ I, indicatorMonomial (I.erase i) S
        = indicatorMonomial (I.erase x) S +
            ∑ i ∈ I.erase x, indicatorMonomial (I.erase i) S := by
            simpa using
              (Finset.add_sum_erase (s := I)
                (f := fun i => indicatorMonomial (I.erase i) S) hx_mem).symm
    _ = (1 : ℝ) + 0 := by
          have hsum_zero : ∑ i ∈ I.erase x, indicatorMonomial (I.erase i) S = 0 := by
            refine Finset.sum_eq_zero ?_
            intro i hi
            have hix : i ≠ x := (Finset.mem_erase.mp hi).1
            have hiI : i ∈ I := (Finset.mem_erase.mp hi).2
            simp [hterm_ne i hiI hix]
          simp [hterm_x, hsum_zero]
    _ = (1 : ℝ) := by ring

lemma markovOpLinear_indicatorMonomial_subset
    (I : Finset (Fin n)) (S : Slice n m) (hm0 : 0 < m) (hmn : m < n)
    (hI : I ⊆ S.val) :
    markovOpLinear (indicatorMonomial I) S = ((m - I.card : ℕ) : ℝ) / m := by
  classical
  have hsum :
      ∑ ab ∈ (transitions S).attach,
        indicatorMonomial I (step S ab.1.1 ab.1.2 ab.2)
        = ((m - I.card) * (n - m) : ℝ) := by
    have hsum' :
        ∑ ab ∈ (transitions S).attach,
          indicatorMonomial I (step S ab.1.1 ab.1.2 ab.2)
          =
        ∑ ab ∈ (transitions S).attach, if ab.1.1 ∉ I then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro ab hab
      have hstep :=
        indicatorMonomial_step_eq_of_subset (I := I) (S := S)
          (a := ab.1.1) (b := ab.1.2) (h := ab.2) hI
      by_cases hmem : ab.1.1 ∈ I
      · simp [hmem, hstep]
      · simp [hmem, hstep]
    have hcard' :
        ((transitions S).attach.filter (fun ab => ab.1.1 ∉ I)).card =
          ((transitions S).filter (fun ab => ab.1 ∉ I)).card := by
      classical
      simpa using
        congrArg Finset.card
          (Finset.filter_attach (p := fun ab : (Fin n × Fin n) => ab.1 ∉ I) (s := transitions S))
    have hcard :
        ((transitions S).filter (fun ab => ab.1 ∉ I)).card =
          (m - I.card) * (n - m) := by
      have hfilter_prod :
          (transitions S).filter (fun ab => ab.1 ∉ I) =
            (S.val.filter (fun a => a ∉ I)) ×ˢ (Finset.univ \ S.val) := by
          simpa [transitions] using
            (Finset.filter_product_left (s := S.val) (t := (Finset.univ \ S.val))
              (p := fun a => a ∉ I))
      have hfilter_sdiff : S.val.filter (fun a => a ∉ I) = S.val \ I := by
        ext x
        simp [Finset.mem_sdiff]
      have hcard_sdiff : (S.val \ I).card = m - I.card := by
        have hI' : I ⊆ S.val := hI
        simpa [Slice.card_coe] using (Finset.card_sdiff_of_subset hI')
      have hcard_comp : (Finset.univ \ S.val).card = n - m := by
        have hsub : S.val ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
        simpa [Slice.card_coe, Finset.card_univ] using
          (Finset.card_sdiff_of_subset hsub)
      calc
        ((transitions S).filter (fun ab => ab.1 ∉ I)).card
            = ((S.val.filter (fun a => a ∉ I)) ×ˢ (Finset.univ \ S.val)).card := by
                simp [hfilter_prod]
        _ = (S.val.filter (fun a => a ∉ I)).card * (Finset.univ \ S.val).card := by
              simp [Finset.card_product]
        _ = (S.val \ I).card * (n - m) := by
              simp [hfilter_sdiff, hcard_comp]
        _ = (m - I.card) * (n - m) := by
              simp [hcard_sdiff]
    have hIcard : I.card ≤ m := by
      have hIcard' : I.card ≤ S.val.card := Finset.card_le_card hI
      simpa [Slice.card_coe] using hIcard'
    have hmn' : m ≤ n := Nat.le_of_lt hmn
    have hsum'' :
        (∑ ab ∈ (transitions S).attach, if ab.1.1 ∉ I then (1 : ℝ) else 0) =
          ((transitions S).filter (fun ab => ab.1 ∉ I)).card := by
      have hsum_boole :
          (∑ ab ∈ (transitions S).attach, if ab.1.1 ∉ I then (1 : ℝ) else 0) =
            ((transitions S).attach.filter (fun ab => ab.1.1 ∉ I)).card := by
        simpa using (Finset.sum_boole (R := ℝ)
          (p := fun ab : {x // x ∈ transitions S} => ab.1.1 ∉ I)
          (s := (transitions S).attach))
      simpa [hcard'] using hsum_boole
    have hsum_nat :
        (∑ ab ∈ (transitions S).attach, indicatorMonomial I (step S ab.1.1 ab.1.2 ab.2)) =
          ((transitions S).filter (fun ab => ab.1 ∉ I)).card := by
        simpa [hsum'] using hsum''
    simpa [hcard, Nat.cast_sub hIcard, Nat.cast_sub hmn'] using hsum_nat
  have hm_pos : (m : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hm0)
  have hnm_pos : (n - m : ℝ) ≠ 0 := by
    have hne : (n : ℝ) ≠ m := by
      exact_mod_cast (ne_of_lt hmn).symm
    exact sub_ne_zero.mpr hne
  calc
    markovOpLinear (indicatorMonomial I) S
        = ((m : ℝ) * (n - m : ℝ))⁻¹ *
            ∑ ab ∈ (transitions S).attach,
              indicatorMonomial I (step S ab.1.1 ab.1.2 ab.2) := by
                simp [markovOp_def]
    _ = ((m : ℝ) * (n - m : ℝ))⁻¹ * ((m - I.card) * (n - m) : ℝ) := by
          simp [hsum]
    _ = ((m - I.card : ℕ) : ℝ) / m := by
          have hIcard : I.card ≤ m := by
            have hIcard' : I.card ≤ S.val.card := Finset.card_le_card hI
            simpa [Slice.card_coe] using hIcard'
          have hmn' : m ≤ n := Nat.le_of_lt hmn
          field_simp [hm_pos, hnm_pos, Nat.cast_sub hIcard, Nat.cast_sub hmn']
          ring_nf
          simp [Nat.cast_sub hIcard]

lemma markovOpLinear_indicatorMonomial_missing_one
    (I : Finset (Fin n)) (S : Slice n m)
    (hIm : I.card ≤ m) {x : Fin n} (hmiss : I \ S.val = {x}) :
    markovOpLinear (indicatorMonomial I) S =
      ((m - I.card + 1 : ℕ) : ℝ) / ((m : ℝ) * (n - m : ℝ)) := by
  classical
  have hsum :
      ∑ ab ∈ (transitions S).attach,
        indicatorMonomial I (step S ab.1.1 ab.1.2 ab.2)
        = ((m - I.card + 1 : ℕ) : ℝ) := by
    have hsum' :
        ∑ ab ∈ (transitions S).attach,
          indicatorMonomial I (step S ab.1.1 ab.1.2 ab.2)
          =
        ∑ ab ∈ (transitions S).attach,
          if (ab.1.1 ∉ I ∧ ab.1.2 = x) then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro ab hab
      have hstep :=
        indicatorMonomial_step_eq_of_missing_one (I := I) (S := S)
          (a := ab.1.1) (b := ab.1.2) (h := ab.2) (x := x) hmiss
      simpa using hstep
    have hcard' :
        ((transitions S).attach.filter (fun ab => ab.1.1 ∉ I ∧ ab.1.2 = x)).card =
          ((transitions S).filter (fun ab => ab.1 ∉ I ∧ ab.2 = x)).card := by
      classical
      simpa using
        congrArg Finset.card
          (Finset.filter_attach
            (p := fun ab : (Fin n × Fin n) => ab.1 ∉ I ∧ ab.2 = x) (s := transitions S))
    have hcard :
        ((transitions S).filter (fun ab => ab.1 ∉ I ∧ ab.2 = x)).card =
          (m - I.card + 1) := by
      have hfilter_prod :
          (transitions S).filter (fun ab => ab.1 ∉ I ∧ ab.2 = x) =
            (S.val.filter (fun a => a ∉ I)) ×ˢ
              ((Finset.univ \ S.val).filter (fun b => b = x)) := by
          simpa [transitions] using
            (Finset.filter_product (s := S.val) (t := (Finset.univ \ S.val))
              (p := fun a => a ∉ I) (q := fun b => b = x))
      have hfilter_sdiff : S.val.filter (fun a => a ∉ I) = S.val \ I := by
        ext y
        simp [Finset.mem_sdiff]
      have hcard_sdiff : (S.val \ I).card = m - I.card + 1 := by
        have hx_mem : x ∈ I := by
          have : x ∈ (I \ S.val) := by
            simp [hmiss]
          exact (Finset.mem_sdiff.mp this).1
        have hx_not : x ∉ S.val := by
          have : x ∈ (I \ S.val) := by
            simp [hmiss]
          exact (Finset.mem_sdiff.mp this).2
        have hsubset : I.erase x ⊆ S.val := by
          intro y hy
          have hyne : y ≠ x := (Finset.mem_erase.mp hy).1
          have hyI : y ∈ I := (Finset.mem_erase.mp hy).2
          by_contra hyS
          have hy_missing : y ∈ I \ S.val := Finset.mem_sdiff.mpr ⟨hyI, hyS⟩
          have : y = x := by
            have : y ∈ ({x} : Finset (Fin n)) := by
              simpa [hmiss] using hy_missing
            simpa using (Finset.mem_singleton.mp this)
          exact hyne this
        have hcard_erase : (I.erase x).card = I.card - 1 := by
          exact Finset.card_erase_of_mem hx_mem
        have hcard_Sdiff : (S.val \ I.erase x).card = m - (I.erase x).card := by
          have hsubset' : I.erase x ⊆ S.val := hsubset
          simpa [Slice.card_coe] using (Finset.card_sdiff_of_subset hsubset')
        have hSdiff_eq : S.val \ I = S.val \ I.erase x := by
          ext z
          by_cases hzS : z ∈ S.val
          · have hz_ne : z ≠ x := by
              intro hz
              subst hz
              exact hx_not hzS
            simp [Finset.mem_sdiff, hzS, Finset.mem_erase, hz_ne]
          · simp [Finset.mem_sdiff, hzS]
        have hIpos : 0 < I.card := by
          exact Finset.card_pos.mpr ⟨x, hx_mem⟩
        have hIcard_succ : (I.card - 1) + 1 = I.card := by
          simpa [Nat.succ_eq_add_one] using (Nat.succ_pred_eq_of_pos hIpos)
        have hIcard_succ' : I.card = (I.card - 1) + 1 := hIcard_succ.symm
        have hIcard_le' : I.card - 1 ≤ m := by
          exact Nat.le_trans (Nat.sub_le _ _) hIm
        have hsub_eq : m - (I.card - 1) = m - I.card + 1 := by
          apply (Nat.sub_eq_iff_eq_add hIcard_le').2
          calc
            m = m - I.card + I.card := by
                  symm
                  exact Nat.sub_add_cancel hIm
            _ = m - I.card + ((I.card - 1) + 1) := by
                  nth_rewrite 2 [hIcard_succ']
                  rfl
            _ = (m - I.card + 1) + (I.card - 1) := by
                  ac_rfl
        calc
          (S.val \ I).card = (S.val \ I.erase x).card := by simp [hSdiff_eq]
          _ = m - (I.erase x).card := hcard_Sdiff
          _ = m - (I.card - 1) := by simp [hcard_erase]
          _ = m - I.card + 1 := hsub_eq
      have hcard_one : ((Finset.univ \ S.val).filter (fun b => b = x)).card = 1 := by
        have hx_not : x ∉ S.val := by
          have : x ∈ (I \ S.val) := by
            simp [hmiss]
          exact (Finset.mem_sdiff.mp this).2
        have hx_mem : x ∈ (Finset.univ \ S.val) := by
          simp [Finset.mem_sdiff, hx_not]
        have hfilter : (Finset.univ \ S.val).filter (fun b => b = x) = {x} := by
          ext y
          by_cases hy : y = x
          · subst hy
            simp [hx_mem]
          · simp [hy]
        simp [hfilter]
      calc
        ((transitions S).filter (fun ab => ab.1 ∉ I ∧ ab.2 = x)).card
            = ((S.val.filter (fun a => a ∉ I)) ×ˢ
                ((Finset.univ \ S.val).filter (fun b => b = x))).card := by
                  simp [hfilter_prod]
        _ = (S.val.filter (fun a => a ∉ I)).card *
              ((Finset.univ \ S.val).filter (fun b => b = x)).card := by
                simp [Finset.card_product]
        _ = (S.val \ I).card * 1 := by
              simp [hfilter_sdiff, hcard_one]
        _ = m - I.card + 1 := by
              simp [hcard_sdiff]
    have hsum'' :
        (∑ ab ∈ (transitions S).attach,
          if (ab.1.1 ∉ I ∧ ab.1.2 = x) then (1 : ℝ) else 0) =
          ((transitions S).filter (fun ab => ab.1 ∉ I ∧ ab.2 = x)).card := by
      have hsum_boole :
          (∑ ab ∈ (transitions S).attach,
            if (ab.1.1 ∉ I ∧ ab.1.2 = x) then (1 : ℝ) else 0) =
              ((transitions S).attach.filter (fun ab => ab.1.1 ∉ I ∧ ab.1.2 = x)).card := by
        simp
      simp [hcard']
    have hsum_nat :
        ∑ ab ∈ (transitions S).attach, indicatorMonomial I (step S ab.1.1 ab.1.2 ab.2)
          = ((transitions S).filter (fun ab => ab.1 ∉ I ∧ ab.2 = x)).card := by
        simpa [hsum'] using hsum''
    simpa [hcard] using hsum_nat
  calc
    markovOpLinear (indicatorMonomial I) S
        = ((m : ℝ) * (n - m : ℝ))⁻¹ *
            ∑ ab ∈ (transitions S).attach,
              indicatorMonomial I (step S ab.1.1 ab.1.2 ab.2) := by
                simp [markovOp_def]
    _ = ((m : ℝ) * (n - m : ℝ))⁻¹ * ((m - I.card + 1 : ℕ) : ℝ) := by
          simp [hsum]
    _ = ((m - I.card + 1 : ℕ) : ℝ) / ((m : ℝ) * (n - m : ℝ)) := by
          simp [div_eq_mul_inv, mul_comm, mul_assoc]

lemma markovOpLinear_indicatorMonomial_missing_ge_two
    (I : Finset (Fin n)) (S : Slice n m)
    (hcard : 2 ≤ (I \ S.val).card) :
    markovOpLinear (indicatorMonomial I) S = 0 := by
  have hsum :
      ∑ ab ∈ (transitions S).attach,
        indicatorMonomial I (step S ab.1.1 ab.1.2 ab.2) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro ab hab
    have hmon := indicatorMonomial_step_eq_zero_of_missing_ge_two
      (I := I) (S := S) (a := ab.1.1) (b := ab.1.2) (h := ab.2) hcard
    simp [hmon]
  calc
    markovOpLinear (indicatorMonomial I) S
        = ((m : ℝ) * (n - m : ℝ))⁻¹ *
            ∑ ab ∈ (transitions S).attach,
              indicatorMonomial I (step S ab.1.1 ab.1.2 ab.2) := by
                simp [markovOp_def]
    _ = 0 := by simp [hsum]

lemma markovOpLinear_indicatorMonomial_formula
    (I : Finset (Fin n)) (hm0 : 0 < m) (hmn : m < n) (hIm : I.card ≤ m) :
    markovOpLinear (indicatorMonomial I : Slice n m → ℝ) =
      (lambdaDeg n m I.card) • indicatorMonomial I +
        betaDeg n m I.card •
          (∑ i ∈ I, indicatorMonomial (I.erase i)) := by
  classical
  ext S
  by_cases hI : I ⊆ S.val
  · have hleft := markovOpLinear_indicatorMonomial_subset
      (I := I) (S := S) hm0 hmn hI
    have hsum := sum_indicatorMonomial_erase_of_subset (I := I) (S := S) hI
    have hmon : indicatorMonomial I S = 1 := indicatorMonomial_eq_one_of_subset I S hI
    have hcalc :
        lambdaDeg n m I.card + betaDeg n m I.card * (I.card : ℝ) =
          ((m - I.card : ℕ) : ℝ) / m := by
      unfold betaDeg lambdaDeg
      have hIcard : I.card ≤ m := by
        have hIcard' : I.card ≤ S.val.card := Finset.card_le_card hI
        simpa [Slice.card_coe] using hIcard'
      have hm_pos : (m : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hm0)
      have hnm_pos : (n - m : ℝ) ≠ 0 := by
        have : (m : ℝ) < n := Nat.cast_lt.mpr hmn
        linarith
      have hmn' : m ≤ n := Nat.le_of_lt hmn
      field_simp [hm_pos, hnm_pos, Nat.cast_sub hIcard, Nat.cast_sub hmn']
      simp [Nat.cast_add, Nat.cast_sub hIcard]
      ring
    calc
      markovOpLinear (indicatorMonomial I) S
          = ((m - I.card : ℕ) : ℝ) / m := hleft
      _ = lambdaDeg n m I.card + betaDeg n m I.card * (I.card : ℝ) := by
            simpa using hcalc.symm
      _ = lambdaDeg n m I.card * indicatorMonomial I S +
            betaDeg n m I.card * (∑ i ∈ I, indicatorMonomial (I.erase i) S) := by
            simp [hmon, hsum]
      _ =
          ((lambdaDeg n m I.card) • (indicatorMonomial I : Slice n m → ℝ) +
            betaDeg n m I.card •
              (∑ i ∈ I, indicatorMonomial (I.erase i) : Slice n m → ℝ)) S := by
            simp [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  · by_cases hcard : (I \ S.val).card = 1
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
      have hleft := markovOpLinear_indicatorMonomial_missing_one
        (I := I) (S := S) hIm (x := x) hx
      have hsum := sum_indicatorMonomial_erase_of_missing_one (I := I) (S := S) (x := x) hx
      have hmon : indicatorMonomial I S = 0 := by
        exact indicatorMonomial_eq_zero_of_not_subset I S hI
      calc
        markovOpLinear (indicatorMonomial I) S
            = ((m - I.card + 1 : ℕ) : ℝ) / ((m : ℝ) * (n - m : ℝ)) := hleft
        _ = betaDeg n m I.card * (∑ i ∈ I, indicatorMonomial (I.erase i) S) := by
              simp [betaDeg, hsum]
        _ =
            ((lambdaDeg n m I.card) • (indicatorMonomial I : Slice n m → ℝ) +
              betaDeg n m I.card •
                (∑ i ∈ I, indicatorMonomial (I.erase i) : Slice n m → ℝ)) S := by
              simp [Pi.smul_apply, smul_eq_mul, hmon, Finset.sum_apply]
    · have hcard' : 2 ≤ (I \ S.val).card := by
          have hpos : 0 < (I \ S.val).card := by
            obtain ⟨x, hxI, hxS⟩ := Finset.not_subset.mp hI
            exact Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxI, hxS⟩⟩
          omega
      have hleft := markovOpLinear_indicatorMonomial_missing_ge_two
        (I := I) (S := S) hcard'
      have hmon : indicatorMonomial I S = 0 := by
        exact indicatorMonomial_eq_zero_of_not_subset I S hI
      have hsum : ∑ i ∈ I, indicatorMonomial (I.erase i) S = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hi
        have hnot : ¬ I.erase i ⊆ S.val := by
          intro hsub
          -- Then I \ S.val ⊆ {i}, contradicting the cardinal bound.
          have hsubset : I \ S.val ⊆ ({i} : Finset (Fin n)) := by
            intro x hx
            have hxI : x ∈ I := (Finset.mem_sdiff.mp hx).1
            have hxS : x ∉ S.val := (Finset.mem_sdiff.mp hx).2
            by_cases hxi : x = i
            · simp [hxi]
            · have hx' : x ∈ I.erase i := Finset.mem_erase.mpr ⟨hxi, hxI⟩
              have : x ∈ S.val := hsub hx'
              exact (hxS this).elim
          have hcard_le : (I \ S.val).card ≤ 1 := by
            apply (Finset.card_le_one).2
            intro x hx y hy
            have hx' : x = i := by
              have : x ∈ ({i} : Finset (Fin n)) := hsubset hx
              simpa using (Finset.mem_singleton.mp this)
            have hy' : y = i := by
              have : y ∈ ({i} : Finset (Fin n)) := hsubset hy
              simpa using (Finset.mem_singleton.mp this)
            simp [hx', hy']
          exact (Nat.not_le_of_gt hcard') hcard_le
        have hmon' : indicatorMonomial (I.erase i) S = 0 :=
          indicatorMonomial_eq_zero_of_not_subset _ _ hnot
        simp [hmon']
      simp [hleft, hmon, hsum, smul_eq_mul]

lemma degree_drop_mem_polyFilt
    (n m d : ℕ) [DecidableEq (Fin n)] (hm0 : 0 < m) (hmn : m < n)
    (hdm : d ≤ m) (f : Slice n m → ℝ) (hf : f ∈ polyFilt n m d) :
    ((markovOpLinear - (lambdaDeg n m d) • LinearMap.id :
        (Slice n m → ℝ) →ₗ[ℝ] (Slice n m → ℝ)) f) ∈ polyFilt n m (d - 1) := by
  classical
  let L : (Slice n m → ℝ) →ₗ[ℝ] (Slice n m → ℝ) :=
    markovOpLinear - (lambdaDeg n m d) • LinearMap.id
  have hpoly : polyFilt n m d = indicatorSpanEq n m d :=
    polyFilt_eq_indicatorSpanEq n m d hdm
  have hmap :
      Submodule.map L (indicatorSpanEq n m d) ≤ polyFilt n m (d - 1) := by
    -- Map generators of indicatorSpanEq to degree d-1.
    rw [indicatorSpanEq, Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    intro g hg
    rcases hg with ⟨f', hf', rfl⟩
    rcases hf' with ⟨I, hI, rfl⟩
    have hIm : I.card ≤ m := by
      simpa [hI] using hdm
    have hform := markovOpLinear_indicatorMonomial_formula
      (n := n) (m := m) (I := I) hm0 hmn hIm
    have hL :
        L (indicatorMonomial I : Slice n m → ℝ) =
          betaDeg n m I.card •
            (∑ i ∈ I, indicatorMonomial (I.erase i)) := by
      ext S
      have h := congrArg (fun f => f S) hform
      have h' :
          markovOpLinear (indicatorMonomial I) S =
            lambdaDeg n m I.card * indicatorMonomial I S +
              betaDeg n m I.card * (∑ i ∈ I, indicatorMonomial (I.erase i) S) := by
        simpa [Pi.smul_apply, smul_eq_mul] using h
      calc
        L (indicatorMonomial I) S
            = markovOpLinear (indicatorMonomial I) S -
                lambdaDeg n m I.card * indicatorMonomial I S := by
                  simp [L, hI, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
                    smul_eq_mul]
        _ =
            (lambdaDeg n m I.card * indicatorMonomial I S +
              betaDeg n m I.card * (∑ i ∈ I, indicatorMonomial (I.erase i) S)) -
                lambdaDeg n m I.card * indicatorMonomial I S := by
              simp [h']
        _ = betaDeg n m I.card * (∑ i ∈ I, indicatorMonomial (I.erase i) S) := by
              ring
        _ = (betaDeg n m I.card • (∑ i ∈ I, indicatorMonomial (I.erase i))) S := by
              simp [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    -- Each indicatorMonomial (I.erase i) has degree d-1.
    have hsum :
        (∑ i ∈ I, indicatorMonomial (I.erase i)) ∈ indicatorSpanEq n m (d - 1) := by
      have hterm : ∀ i ∈ I, indicatorMonomial (I.erase i) ∈ indicatorSpanEq n m (d - 1) := by
        intro i hi
        have hcard : (I.erase i).card = d - 1 := by
          have hcard' : (I.erase i).card = I.card - 1 := Finset.card_erase_of_mem hi
          simpa [hI] using hcard'
        have hdm' : d - 1 ≤ m := by
          exact Nat.le_trans (Nat.sub_le _ _) hdm
        have hI' : (I.erase i).card ≤ d - 1 := by
          simp [hcard]
        exact indicatorMonomial_in_indicatorSpanEq (n := n) (m := m) (d := d - 1) _ hI' hdm'
      exact Submodule.sum_mem _ (by intro i hi; exact hterm i hi)
    have hsum' : (∑ i ∈ I, indicatorMonomial (I.erase i)) ∈ polyFilt n m (d - 1) := by
      have hdm' : d - 1 ≤ m := by
        exact Nat.le_trans (Nat.sub_le _ _) hdm
      simpa [polyFilt_eq_indicatorSpanEq n m (d - 1) hdm'] using hsum
    simpa [hL] using Submodule.smul_mem (polyFilt n m (d - 1)) (betaDeg n m I.card) hsum'
  have hf' : f ∈ indicatorSpanEq n m d := by simpa [hpoly] using hf
  have hf_map : L f ∈ Submodule.map L (indicatorSpanEq n m d) :=
    Submodule.mem_map_of_mem hf'
  exact hmap hf_map

/-- For `0 < m < n` and `d ≤ min(m, n - m)`, every function in the degree-`d` layer is an
eigenfunction of the Markov operator with eigenvalue `λ_d`. -/
lemma polyLayer_le_Edeg
    (n m d : ℕ) [inst : DecidableEq (Fin n)]
    (hm0 : 0 < m) (hmn : m < n) (hd : d ≤ JD n m) :
    polyLayer n m d ≤ Edeg n m d := by
  classical
  by_cases h0 : d = 0
  · subst h0
    intro f hf
    -- polyLayer 0 = polyFilt 0
    have hfE : (sliceEuclideanEquiv n m) f ∈ polyFiltEuclidean n m 0 := by
      simpa [polyLayer, polyLayerEuclidean] using hf
    have hf' : f ∈ polyFilt n m 0 := by
      rcases (Submodule.mem_map.mp hfE) with ⟨g, hg, hgf⟩
      have : g = f := by
        exact (sliceEuclideanEquiv n m).injective hgf
      simpa [this] using hg
    -- polyFilt 0 = degreeSubspace 0 ⊆ Edeg 0
    have hdeg : degreeSubspace n m 0 ≤ Edeg n m 0 := by
      -- Align the `DecidableEq` instance used in `Edeg`.
      have hdeg' :
          degreeSubspace n m 0 ≤ @Edeg n m 0 (instDecidableEqFin n) := by
        simpa using degreeSubspace_le_Edeg n m 0 hm0 hmn (by omega : 0 ≤ 1)
      have hinst : (instDecidableEqFin n) = inst := by
        exact Subsingleton.elim _ _
      cases hinst
      simpa using hdeg'
    have hpoly : polyFilt n m 0 = degreeSubspace n m 0 := by
      simp [polyFilt_zero, degreeSubspace_zero_eq]
    exact hdeg (by simpa [hpoly] using hf')
  · intro f hf
    let L : (Slice n m → ℝ) →ₗ[ℝ] (Slice n m → ℝ) :=
      markovOpLinear - (lambdaDeg n m d) • LinearMap.id
    let TE : SliceEuclidean n m →ₗ[ℝ] SliceEuclidean n m :=
      markovOpEuclidean (n := n) (m := m)
    have hfE : (sliceEuclideanEquiv n m) f ∈ polyLayerEuclidean n m d := by
      simpa [polyLayer] using hf
    have hfE' :
        (sliceEuclideanEquiv n m) f ∈
          polyFiltEuclidean n m d ⊓ (polyFiltEuclidean n m (d - 1))ᗮ := by
      simpa [polyLayerEuclidean_eq_inf n m d h0] using hfE
    rcases (Submodule.mem_inf.mp hfE') with ⟨hfE_poly, hfE_orth⟩
    have hf_poly : f ∈ polyFilt n m d := by
      rcases (Submodule.mem_map.mp hfE_poly) with ⟨g, hg, hgf⟩
      have : g = f := by
        exact (sliceEuclideanEquiv n m).injective hgf
      simpa [this] using hg
    -- Degree drop: (T - λ_d I) f ∈ polyFilt(d-1)
    have hdm : d ≤ m := Nat.le_trans hd (Nat.min_le_left _ _)
    have hdrop :
        L f ∈ polyFilt n m (d - 1) := by
      simpa [L] using (degree_drop_mem_polyFilt n m d hm0 hmn hdm f hf_poly)
    -- Move to Euclidean space for orthogonality.
    have hdropE :
        (sliceEuclideanEquiv n m)
          (L f)
            ∈ polyFiltEuclidean n m (d - 1) := by
      exact Submodule.mem_map_of_mem hdrop
    -- Symmetry of the shifted operator.
    have hsymm :
        LinearMap.IsSymmetric
          (TE - (lambdaDeg n m d) • (LinearMap.id :
            SliceEuclidean n m →ₗ[ℝ] SliceEuclidean n m)) := by
      have hsymm0 :
          LinearMap.IsSymmetric TE := by
            simpa [TE] using (markovOpEuclidean_isSymmetric (n := n) (m := m) hmn.le)
      have hsymm1 :
          LinearMap.IsSymmetric ((lambdaDeg n m d) • LinearMap.id :
            SliceEuclidean n m →ₗ[ℝ] SliceEuclidean n m) := by
        simpa using (LinearMap.IsSymmetric.smul (by simp) (LinearMap.IsSymmetric.id))
      exact hsymm0.sub hsymm1
    -- Invariance: polyFiltEuclidean (d-1) is stable under the shifted operator.
    have hstable :
        ∀ hE ∈ polyFiltEuclidean n m (d - 1),
          (TE - (lambdaDeg n m d) • (LinearMap.id :
            SliceEuclidean n m →ₗ[ℝ] SliceEuclidean n m)) hE ∈
            polyFiltEuclidean n m (d - 1) := by
      intro hE hhE
      rcases (Submodule.mem_map.mp hhE) with ⟨g, hg, hgh⟩
      have hg' :
          markovOpLinear g ∈ polyFilt n m (d - 1) := by
        have hg'' :
            (@markovOpLinear n m (instDecidableEqFin n)) g ∈ polyFilt n m (d - 1) := by
          simpa using markovOpLinear_map_polyFilt n m (d - 1) hm0 hmn g hg
        have hinst : (instDecidableEqFin n) = inst := by
          exact Subsingleton.elim _ _
        cases hinst
        simpa using hg''
      have hlin :
          (TE - (lambdaDeg n m d) • (LinearMap.id :
            SliceEuclidean n m →ₗ[ℝ] SliceEuclidean n m)) hE =
            (sliceEuclideanEquiv n m)
              (L g) := by
        simp [hgh.symm, TE, markovOpEuclidean, sliceEuclideanEquiv, toSliceEuclidean, fromSliceEuclidean, L,
          LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
      have hdrop' : L g ∈ polyFilt n m (d - 1) := by
        have hg_smul : (lambdaDeg n m d) • g ∈ polyFilt n m (d - 1) :=
          Submodule.smul_mem _ _ hg
        have hsub : markovOpLinear g - (lambdaDeg n m d) • g ∈ polyFilt n m (d - 1) :=
          Submodule.sub_mem _ hg' hg_smul
        simpa [L, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] using hsub
      have : (sliceEuclideanEquiv n m)
          (L g)
            ∈ polyFiltEuclidean n m (d - 1) :=
        Submodule.mem_map_of_mem hdrop'
      simpa [hlin] using this
    -- Orthogonality of the dropped term.
    have hdrop_orth :
        (sliceEuclideanEquiv n m)
            (L f)
          ∈ (polyFiltEuclidean n m (d - 1))ᗮ := by
      -- Use symmetry: ⟪(T-λI) f, h⟫ = ⟪f, (T-λI) h⟫ = 0.
      have hf_orth :
          ∀ hE ∈ polyFiltEuclidean n m (d - 1),
            inner ℝ ((sliceEuclideanEquiv n m) f) hE = 0 := by
        simpa [Submodule.mem_orthogonal'] using hfE_orth
      refine (Submodule.mem_orthogonal'
        (K := polyFiltEuclidean n m (d - 1))
        (v := (sliceEuclideanEquiv n m) (L f))).2 ?_
      intro hE hhE
      have hE' : (TE - (lambdaDeg n m d) • (LinearMap.id :
        SliceEuclidean n m →ₗ[ℝ] SliceEuclidean n m)) hE ∈
          polyFiltEuclidean n m (d - 1) :=
        hstable hE hhE
      have hinner :
          inner ℝ
            ((TE - (lambdaDeg n m d) • (LinearMap.id :
              SliceEuclidean n m →ₗ[ℝ] SliceEuclidean n m))
                ((sliceEuclideanEquiv n m) f)) hE =
            inner ℝ ((sliceEuclideanEquiv n m) f)
              ((TE - (lambdaDeg n m d) • (LinearMap.id :
                SliceEuclidean n m →ₗ[ℝ] SliceEuclidean n m)) hE) :=
        hsymm _ _
      have hzero :
          inner ℝ ((sliceEuclideanEquiv n m) f)
            ((TE - (lambdaDeg n m d) • (LinearMap.id :
              SliceEuclidean n m →ₗ[ℝ] SliceEuclidean n m)) hE) = 0 :=
        hf_orth _ hE'
      have hLf :
          (sliceEuclideanEquiv n m) (L f) =
            (TE - (lambdaDeg n m d) • (LinearMap.id :
              SliceEuclidean n m →ₗ[ℝ] SliceEuclidean n m))
              ((sliceEuclideanEquiv n m) f) := by
        simp [TE, markovOpEuclidean, sliceEuclideanEquiv, toSliceEuclidean, fromSliceEuclidean, L,
          LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
      have hzero' :
          inner ℝ
            ((TE - (lambdaDeg n m d) • (LinearMap.id :
              SliceEuclidean n m →ₗ[ℝ] SliceEuclidean n m))
                ((sliceEuclideanEquiv n m) f)) hE = 0 := by
        calc
          inner ℝ
              ((TE - (lambdaDeg n m d) • (LinearMap.id :
                SliceEuclidean n m →ₗ[ℝ] SliceEuclidean n m))
                  ((sliceEuclideanEquiv n m) f)) hE
              =
            inner ℝ ((sliceEuclideanEquiv n m) f)
              ((TE - (lambdaDeg n m d) • (LinearMap.id :
                SliceEuclidean n m →ₗ[ℝ] SliceEuclidean n m)) hE) := hinner
          _ = 0 := hzero
      simpa [hLf] using hzero'
    -- The dropped term lies in the intersection, hence is zero.
    have hdrop_bot :
        (sliceEuclideanEquiv n m)
            (L f)
          ∈ (⊥ : Submodule ℝ (SliceEuclidean n m)) := by
      have hmem :
          (sliceEuclideanEquiv n m)
              (L f)
            ∈ polyFiltEuclidean n m (d - 1) ⊓ (polyFiltEuclidean n m (d - 1))ᗮ :=
        ⟨hdropE, hdrop_orth⟩
      have hbot :
          polyFiltEuclidean n m (d - 1) ⊓ (polyFiltEuclidean n m (d - 1))ᗮ = ⊥ :=
        Submodule.inf_orthogonal_eq_bot (polyFiltEuclidean n m (d - 1))
      simpa [hbot] using hmem
    have hdrop_zero :
        L f = 0 := by
      have hzero' :
          (sliceEuclideanEquiv n m)
              (L f) = 0 := by
        simpa [Submodule.mem_bot] using hdrop_bot
      exact (sliceEuclideanEquiv n m).injective hzero'
    refine (Module.End.mem_eigenspace_iff).2 ?_
    ext S
    have h := congrArg (fun g => g S) hdrop_zero
    have h' : markovOpLinear f S = lambdaDeg n m d * f S := by
      have hsub :
          markovOpLinear f S - lambdaDeg n m d * f S = 0 := by
        simpa [L, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] using h
      exact sub_eq_zero.mp hsub
    simpa [smul_eq_mul] using h'

end DegreeDrop

section SpectrumMultiplicity

variable {n m d : ℕ} [DecidableEq (Fin n)]

lemma sum_mult_J_eq_choose (n d : ℕ) (hd : d ≤ n / 2) :
    ∑ i ∈ Finset.range (d + 1), mult_J n i = Nat.choose n d := by
  classical
  induction d with
  | zero =>
      simp [mult_J]
  | succ d ih =>
      have hd' : d ≤ n / 2 :=
        Nat.le_trans (Nat.le_of_lt (Nat.lt_succ_self d)) hd
      have ih' : ∑ i ∈ Finset.range (d + 1), mult_J n i = Nat.choose n d := ih hd'
      have hdlt : d < n / 2 := lt_of_lt_of_le (Nat.lt_succ_self d) hd
      have hmono : Nat.choose n d ≤ Nat.choose n (d + 1) :=
        Nat.choose_le_succ_of_lt_half_left (r := d) (n := n) hdlt
      calc
        ∑ i ∈ Finset.range (d + 2), mult_J n i
            = ∑ i ∈ Finset.range (d + 1), mult_J n i + mult_J n (d + 1) := by
                simp [Finset.sum_range_succ]
        _ = Nat.choose n d + mult_J n (d + 1) := by
                rw [ih']
        _ = Nat.choose n d + (Nat.choose n (d + 1) - Nat.choose n d) := by
                simp [mult_J]
        _ = Nat.choose n (d + 1) := by
                exact Nat.add_sub_of_le hmono

/-- `EdegSum n m k` is the sum of the Markov eigenspaces `Edeg n m i` for `i < k`. -/
noncomputable def EdegSum (n m : ℕ) [DecidableEq (Fin n)] : ℕ → Submodule ℝ (Slice n m → ℝ)
  | 0 => ⊥
  | k + 1 => Edeg n m k ⊔ EdegSum n m k

lemma disjoint_EdegSum_of_le
    (n m d i : ℕ) [DecidableEq (Fin n)] (hmn : m < n)
    (hd : d ≤ JD n m) (hi : i ≤ d) :
    Disjoint (Edeg n m d) (EdegSum n m i) := by
  classical
  let T : Module.End ℝ (Slice n m → ℝ) := markovOpLinear
  have hindep : iSupIndep (fun μ : ℝ => Module.End.eigenspace T μ) :=
    Module.End.eigenspaces_iSupIndep T
  have hdisj_all :
      Disjoint (Edeg n m d)
        (⨆ (μ) (_ : μ ≠ lambdaDeg n m d), Module.End.eigenspace T μ) := by
    simpa [Edeg, T] using
      ((iSupIndep_def (t := fun μ : ℝ => Module.End.eigenspace T μ)).1 hindep
        (lambdaDeg n m d))
  have hsum_le :
      EdegSum n m i ≤ ⨆ (μ) (_ : μ ≠ lambdaDeg n m d), Module.End.eigenspace T μ := by
    induction i with
    | zero =>
        simp [EdegSum]
    | succ i ih =>
        have hi' : i ≤ d :=
          Nat.le_trans (Nat.le_of_lt (Nat.lt_succ_self i)) hi
        refine sup_le ?_ ?_
        · have hi_lt : i < d := Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hi
          have hi_le : i ≤ JD n m := Nat.le_trans (Nat.le_of_lt hi_lt) hd
          have hne : lambdaDeg n m i ≠ lambdaDeg n m d := by
            intro h_eq
            have h_eq' := lambdaDeg_injective n m hmn i d hi_le hd h_eq
            exact (ne_of_lt hi_lt) h_eq'
          refine le_iSup_of_le (lambdaDeg n m i) ?_
          refine le_iSup_of_le hne ?_
          simp [Edeg, T]
        · exact ih hi'
  exact hdisj_all.mono_right hsum_le

lemma finrank_EdegSum
    (n m : ℕ) [DecidableEq (Fin n)] (hmn : m < n) :
    ∀ k, k ≤ JD n m + 1 →
      Module.finrank ℝ (EdegSum n m k) =
        ∑ i ∈ Finset.range k, Module.finrank ℝ (Edeg n m i) := by
  classical
  have hdec : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  cases hdec
  intro k hk
  induction k with
  | zero =>
      have h0 : Module.finrank ℝ (EdegSum n m 0) = 0 := by
        simp [EdegSum]
        exact finrank_bot ℝ _
      simp [h0]
  | succ k ih =>
      have hk' : k ≤ JD n m + 1 :=
        Nat.le_trans (Nat.le_of_lt (Nat.lt_succ_self k)) hk
      have hk_deg : k ≤ JD n m := by
        exact Nat.succ_le_succ_iff.mp (by simpa using hk)
      have hdisj :
          Edeg n m k ⊓ EdegSum n m k = ⊥ :=
        (disjoint_EdegSum_of_le n m k k hmn hk_deg (le_rfl)).eq_bot
      have hfinrank :
          Module.finrank ℝ (EdegSum n m (k + 1)) =
            Module.finrank ℝ (Edeg n m k) + Module.finrank ℝ (EdegSum n m k) := by
        have hU : FiniteDimensionalRealSubmodule (Edeg n m k) := by
          dsimp [FiniteDimensionalRealSubmodule]
          infer_instance
        have hV : FiniteDimensionalRealSubmodule (EdegSum n m k) := by
          dsimp [FiniteDimensionalRealSubmodule]
          infer_instance
        change
          Module.finrank ℝ (EdegSum n m (k + 1)) =
            Module.finrank ℝ (Edeg n m k) + Module.finrank ℝ (EdegSum n m k)
        rw [EdegSum]
        exact finrank_sup_of_disjoint (Edeg n m k) (EdegSum n m k) hU hV hdisj
      calc
        Module.finrank ℝ (EdegSum n m (k + 1))
            = Module.finrank ℝ (Edeg n m k) + Module.finrank ℝ (EdegSum n m k) := hfinrank
        _ = Module.finrank ℝ (Edeg n m k) +
              ∑ i ∈ Finset.range k, Module.finrank ℝ (Edeg n m i) := by
              simp [ih hk']
        _ = ∑ i ∈ Finset.range (k + 1), Module.finrank ℝ (Edeg n m i) := by
              simp [Finset.sum_range_succ, add_comm]

lemma sum_finrank_Edeg_le
    (n m : ℕ) [DecidableEq (Fin n)] (hmn : m < n) :
    ∑ i ∈ Finset.range (JD n m + 1), Module.finrank ℝ (Edeg n m i)
      ≤ Module.finrank ℝ (Slice n m → ℝ) := by
  classical
  have hfinrank :
      Module.finrank ℝ (EdegSum n m (JD n m + 1)) =
        ∑ i ∈ Finset.range (JD n m + 1), Module.finrank ℝ (Edeg n m i) := by
    exact finrank_EdegSum n m hmn (JD n m + 1) le_rfl
  have hle :
      Module.finrank ℝ (EdegSum n m (JD n m + 1))
        ≤ Module.finrank ℝ (Slice n m → ℝ) := by
    exact Submodule.finrank_le _
  simpa [hfinrank] using hle

end SpectrumMultiplicity

/-!
### Core Johnson-spectrum theorem from Brouwer–Haemers §12.3.2

The theorem below formalizes:

> "The Johnson graph J(n,m) … is distance-regular with … diameter
>  d = min(m, n − m) and eigenvalues (m − i)(n − m − i) − i with multiplicity
>  C(n, i) − C(n, i − 1)."

encoding "multiplicity" as the ℝ-dimension of the eigenspace.

We restrict to the nontrivial range `0 < m < n`, which is also exactly the
range where the Markov operator has nonzero degree `m(n-m)` and the
Johnson walk is nondegenerate.
-/

/-- The adjacency eigenvalue θ_d equals the Markov eigenvalue λ_d scaled by m(n-m).

Algebraically: (m-d)(n-m-d) - d = m(n-m) * (1 - (nd - d(d-1))/(m(n-m))) -/
lemma thetaDeg_eq_degree_times_lambdaDeg (n m d : ℕ) (hm : 0 < m) (hmn : m < n) :
    thetaDeg n m d = (m : ℝ) * (n - m : ℝ) * lambdaDeg n m d := by
  unfold thetaDeg lambdaDeg
  have hm_pos : (m : ℝ) > 0 := Nat.cast_pos.mpr hm
  have hnm_pos : (n : ℝ) - (m : ℝ) > 0 := by
    have : (n : ℝ) > (m : ℝ) := Nat.cast_lt.mpr hmn
    linarith
  have h_prod_ne : (m : ℝ) * ((n : ℝ) - (m : ℝ)) ≠ 0 := by
    apply mul_ne_zero
    · exact ne_of_gt hm_pos
    · exact ne_of_gt hnm_pos
  field_simp
  ring

/-- The adjacency eigenspace Jdeg equals the Markov eigenspace Edeg.

Since johnsonAdjacencyLinear = (m * (n-m)) • markovOpLinear and
thetaDeg = (m * (n-m)) * lambdaDeg, the eigenspaces coincide. -/
lemma Jdeg_eq_Edeg (n m d : ℕ) [DecidableEq (Fin n)] (hm : 0 < m) (hmn : m < n) :
    Jdeg n m d = Edeg n m d := by
  unfold Jdeg Edeg johnsonAdjacencyLinear
  have h_scale := thetaDeg_eq_degree_times_lambdaDeg n m d hm hmn
  have h_ne : (m : ℝ) * ((n : ℝ) - (m : ℝ)) ≠ 0 := by
    have hm_pos : (m : ℝ) > 0 := Nat.cast_pos.mpr hm
    have hnm_pos : (n : ℝ) - (m : ℝ) > 0 := by
      have : (n : ℝ) > (m : ℝ) := Nat.cast_lt.mpr hmn
      linarith
    exact mul_ne_zero (ne_of_gt hm_pos) (ne_of_gt hnm_pos)
  rw [h_scale]
  exact eigenspace_smul_eq markovOpLinear ((m : ℝ) * ((n : ℝ) - (m : ℝ))) h_ne (lambdaDeg n m d)

set_option maxHeartbeats 2000000
/--
**Theorem (Brouwer–Haemers §12.3.2, Johnson-graph spectrum).**

Let `n` and `m` be natural numbers with `0 < m < n`. Consider the Johnson graph
`J(n,m)` whose vertices are the `m`-element subsets of `{0,…,n-1}`, that is,
the type `Slice n m`, and whose adjacency operator is `johnsonAdjacencyLinear n m`.

Then for each integer `d` in the range `0 ≤ d ≤ JD n m` (where `JD n m = min m (n-m)`
is the diameter), the following holds:

* the number `thetaDeg n m d = (m - d) * (n - m - d) - d` is an adjacency eigenvalue
  of `J(n,m)`, and

* its multiplicity equals `mult_J n d = C(n,d) - C(n,d-1)` with the convention
  `C(n,-1) = 0`.

Formally, we encode "multiplicity" as the ℝ-dimension of the eigenspace
`Jdeg n m d`.
-/
theorem johnson_adjacency_eigenspace_dim
    (n m d : ℕ) [DecidableEq (Fin n)]
    (hm0 : 0 < m) (hmn : m < n)
    (hd : d ≤ JD n m) :
  Module.finrank ℝ (Jdeg n m d) = mult_J n d := by
  classical
  have hJ : Jdeg n m d = Edeg n m d := Jdeg_eq_Edeg n m d hm0 hmn
  set N := JD n m with hN
  have hle_term :
      ∀ i ∈ Finset.range (N + 1), mult_J n i ≤ Module.finrank ℝ (Edeg n m i) := by
    intro i hi
    have hiN : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hdm : i ≤ m := Nat.le_trans hiN (Nat.min_le_left _ _)
    have hi_le_n_minus_m : i ≤ n - m := Nat.le_trans hiN (Nat.min_le_right _ _)
    have hsum : i + m ≤ n := by
      have hmn' : m ≤ n := Nat.le_of_lt hmn
      have hsum' : i + m ≤ (n - m) + m := Nat.add_le_add_right hi_le_n_minus_m m
      simpa [Nat.sub_add_cancel hmn'] using hsum'
    have hpoly : Module.finrank ℝ (polyLayer n m i) = mult_J n i :=
      finrank_polyLayer n m i hdm hsum
    have hle :
        Module.finrank ℝ (polyLayer n m i) ≤ Module.finrank ℝ (Edeg n m i) :=
      Submodule.finrank_mono (polyLayer_le_Edeg n m i hm0 hmn (by simpa [hN] using hiN))
    simpa [hpoly] using hle
  have hsum_le :
      ∑ i ∈ Finset.range (N + 1), mult_J n i
        ≤ ∑ i ∈ Finset.range (N + 1), Module.finrank ℝ (Edeg n m i) := by
    exact Finset.sum_le_sum hle_term
  have hsum_mult :
      ∑ i ∈ Finset.range (N + 1), mult_J n i = Nat.choose n N := by
    have hmn' : m ≤ n := Nat.le_of_lt hmn
    have hN_le_half : N ≤ n / 2 := by
      have hmin1 : N ≤ m := by
        simp [hN, JD]
      have hmin2 : N ≤ n - m := by
        simp [hN, JD]
      have hsum : N + N ≤ m + (n - m) := add_le_add hmin1 hmin2
      have hsum' : N + N ≤ n := by
        have hsum' : N + N ≤ n - m + m := by
          simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hsum
        simpa [Nat.sub_add_cancel hmn'] using hsum'
      have hsum'' : N * 2 ≤ n := by
        simpa [Nat.mul_two] using hsum'
      exact (Nat.le_div_iff_mul_le Nat.zero_lt_two).2 hsum''
    simpa using (sum_mult_J_eq_choose n N hN_le_half)
  have hchoose : Nat.choose n N = Nat.choose n m := by
    by_cases hmin : m ≤ n - m
    · have hN' : N = m := by
        simp [hN, JD, Nat.min_eq_left hmin]
      simp [hN']
    · have hmin' : n - m ≤ m := Nat.le_of_not_ge hmin
      have hN' : N = n - m := by
        simp [hN, JD, Nat.min_eq_right hmin']
      have hsymm : Nat.choose n (n - m) = Nat.choose n m :=
        Nat.choose_symm (Nat.le_of_lt hmn)
      simpa [hN'] using hsymm
  have hdim_space : Module.finrank ℝ (Slice n m → ℝ) = Nat.choose n m := by
    simp
  have hsum_Edeg_le :
      ∑ i ∈ Finset.range (N + 1), Module.finrank ℝ (Edeg n m i)
        ≤ ∑ i ∈ Finset.range (N + 1), mult_J n i := by
    have hle := sum_finrank_Edeg_le n m hmn
    have hle' :
        ∑ i ∈ Finset.range (N + 1), Module.finrank ℝ (Edeg n m i) ≤ Nat.choose n m := by
      simpa [hN, hdim_space] using hle
    have hsum_mult' : ∑ i ∈ Finset.range (N + 1), mult_J n i = Nat.choose n m := by
      simpa [hchoose] using hsum_mult
    simpa [hsum_mult'] using hle'
  have hsum_eq :
      ∑ i ∈ Finset.range (N + 1), mult_J n i =
        ∑ i ∈ Finset.range (N + 1), Module.finrank ℝ (Edeg n m i) := by
    exact le_antisymm hsum_le hsum_Edeg_le
  have hterm_eq :
      ∀ i ∈ Finset.range (N + 1), mult_J n i = Module.finrank ℝ (Edeg n m i) := by
    exact (Finset.sum_eq_sum_iff_of_le hle_term).mp hsum_eq
  have hd_mem : d ∈ Finset.range (N + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa [hN] using hd))
  have hE : Module.finrank ℝ (Edeg n m d) = mult_J n d := by
    exact (hterm_eq d hd_mem).symm
  rw [hJ]
  exact hE
end
end Slice
