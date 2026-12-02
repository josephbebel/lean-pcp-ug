import Boolean.FiniteGroup.Cayley
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lazy increment distribution

The lazy version `lazy μ = 1/2 δ₀ + 1/2 μ` of an increment distribution `μ` on a finite abelian
group `G`. When `G` is an `F₂`-vector space with a pairing `B`, the Cayley-graph eigenvalues
satisfy `λ_{lazy μ}(r) = 1/2 (1 + λ_μ(r))` (`cayleyEigenvalue_lazy`). Since every eigenvalue of a
probability distribution lies in `[-1, 1]`, every eigenvalue of its lazy version lies in `[0, 1]`
(`cayleyEigenvalue_lazy_mem_Icc`).
-/

namespace UniqueGames
section
open Boolean

open scoped BigOperators

noncomputable section

section Lazy

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## Distributions -/

/-- The Dirac mass at `0` (as an `NNReal` weight function). -/
noncomputable def delta0 : G → NNReal :=
  fun b => if b = 0 then 1 else 0

/-- `1/2` as an `NNReal`. -/
noncomputable def halfNN : NNReal := (1 : NNReal) / 2

lemma halfNN_coe : ((halfNN : NNReal) : ℝ) = (1 : ℝ) / 2 := by
  simp only [halfNN, one_div, NNReal.coe_inv, NNReal.coe_ofNat]

/-- The lazy version of an increment distribution: `1/2 δ₀ + 1/2 μ`. -/
noncomputable def lazy (μ : G → NNReal) : G → NNReal :=
  fun b => halfNN * delta0 b + halfNN * μ b

/-! ## Probability normalization -/

/-- A weight function `μ : G → NNReal` is a probability distribution: its total mass, computed
in `ℝ`, is `1`. -/
def IsProbDist (μ : G → NNReal) : Prop :=
  (∑ b : G, (μ b : ℝ)) = 1

lemma isProbDist_delta0 : IsProbDist (delta0 (G := G)) := by
  classical
  unfold IsProbDist delta0
  -- Only the `b = 0` term contributes.
  have hcoe : (fun b : G => ((if b = 0 then (1 : NNReal) else 0 : NNReal) : ℝ)) =
      fun b : G => if b = 0 then (1 : ℝ) else 0 := by
    funext b
    by_cases hb : b = 0 <;> simp only [hb, ↓reduceIte, NNReal.coe_zero, NNReal.coe_one]
  simp only [hcoe, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma isProbDist_lazy {μ : G → NNReal} (hμ : IsProbDist μ) : IsProbDist (lazy (G := G) μ) := by
  classical
  unfold IsProbDist lazy
  have hμ' : (∑ b : G, (μ b : ℝ)) = 1 := by
    simpa [IsProbDist] using hμ
  have hdelta : (∑ b : G, ((delta0 (G := G) b : NNReal) : ℝ)) = 1 := by
    simpa [IsProbDist] using (isProbDist_delta0 (G := G))
  have hhalf : ((halfNN : NNReal) : ℝ) = (1 : ℝ) / 2 := halfNN_coe
  calc
    (∑ b : G, ((halfNN * delta0 (G := G) b + halfNN * μ b : NNReal) : ℝ))
        =
      ∑ b : G, (((halfNN * delta0 (G := G) b : NNReal) : ℝ) + ((halfNN * μ b : NNReal) : ℝ)) := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        simp only [NNReal.coe_add, NNReal.coe_mul]
    _ =
      (∑ b : G, ((halfNN * delta0 (G := G) b : NNReal) : ℝ)) +
        (∑ b : G, ((halfNN * μ b : NNReal) : ℝ)) := by
        simp only [NNReal.coe_mul, Finset.sum_add_distrib]
    _ =
      ((halfNN : NNReal) : ℝ) * (∑ b : G, ((delta0 (G := G) b : NNReal) : ℝ)) +
        ((halfNN : NNReal) : ℝ) * (∑ b : G, (μ b : ℝ)) := by
        -- Pull out the constant `halfNN` in each sum.
        simp only [NNReal.coe_mul, Finset.mul_sum]
    _ =
      ((1 : ℝ) / 2) * 1 + ((1 : ℝ) / 2) * 1 := by
        simp only [hhalf, one_div, hdelta, mul_one, hμ']
    _ = 1 := by
        ring

/-! ## Eigenvalues -/

variable [Module F2 G]
variable (B : Pairing G)

lemma cayleyEigenvalue_delta0 (r : G) :
    cayleyEigenvalue (B := B) (μ := delta0 (G := G)) r = 1 := by
  classical
  unfold cayleyEigenvalue wavg delta0
  -- Only `b = 0` contributes.
  have hterm :
      (fun b : G => ((if b = 0 then (1 : NNReal) else 0 : NNReal) : ℝ) * chi B r b)
        =
      fun b : G => if b = 0 then chi B r b else 0 := by
    funext b
    by_cases hb : b = 0 <;> simp only [hb, ↓reduceIte, NNReal.coe_one, chi_zero_right, mul_one, NNReal.coe_zero, zero_mul]
  calc
    (∑ b : G, ((if b = 0 then (1 : NNReal) else 0 : NNReal) : ℝ) * chi B r b)
        =
      ∑ b : G, if b = 0 then chi B r b else 0 := by
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, chi_zero_right]
    _ = chi B r 0 := by
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, chi_zero_right]
    _ = 1 := by
        simp only [chi_zero_right]

/-- The eigenvalues of the lazy walk: `λ_{lazy μ}(r) = 1/2 (1 + λ_μ(r))`. -/
lemma cayleyEigenvalue_lazy (μ : G → NNReal) (r : G) :
    cayleyEigenvalue (B := B) (μ := lazy (G := G) μ) r
      =
    ((1 : ℝ) / 2) * (1 + cayleyEigenvalue (B := B) (μ := μ) r) := by
  classical
  unfold lazy cayleyEigenvalue wavg
  have hhalf : ((halfNN : NNReal) : ℝ) = (1 : ℝ) / 2 := halfNN_coe
  calc
    (∑ b : G, ((halfNN * delta0 (G := G) b + halfNN * μ b : NNReal) : ℝ) * chi B r b)
        =
      ∑ b : G, ((((halfNN * delta0 (G := G) b : NNReal) : ℝ) +
          ((halfNN * μ b : NNReal) : ℝ)) * chi B r b) := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        simp only [NNReal.coe_add, NNReal.coe_mul]
    _ =
      ∑ b : G, (((halfNN * delta0 (G := G) b : NNReal) : ℝ) * chi B r b) +
        ∑ b : G, (((halfNN * μ b : NNReal) : ℝ) * chi B r b) := by
        simp only [NNReal.coe_mul, add_mul, Finset.sum_add_distrib]
    _ =
      ((halfNN : NNReal) : ℝ) * (∑ b : G, ((delta0 (G := G) b : NNReal) : ℝ) * chi B r b) +
        ((halfNN : NNReal) : ℝ) * (∑ b : G, (μ b : ℝ) * chi B r b) := by
        -- Pull out `halfNN` from each sum.
        simp only [NNReal.coe_mul, mul_comm, Finset.mul_sum, mul_left_comm]
    _ =
      ((1 : ℝ) / 2) * (cayleyEigenvalue (B := B) (μ := delta0 (G := G)) r) +
        ((1 : ℝ) / 2) * (cayleyEigenvalue (B := B) (μ := μ) r) := by
        simp only [hhalf, one_div, cayleyEigenvalue, wavg]
    _ =
      ((1 : ℝ) / 2) * 1 + ((1 : ℝ) / 2) * cayleyEigenvalue (B := B) (μ := μ) r := by
        simp only [one_div, cayleyEigenvalue_delta0 (B := B), mul_one]
    _ =
      ((1 : ℝ) / 2) * (1 + cayleyEigenvalue (B := B) (μ := μ) r) := by
        ring

/-! ## `[0,1]` bounds for lazy eigenvalues -/

omit [Fintype G] [DecidableEq G] in
lemma neg_one_le_chi (r b : G) : (-1 : ℝ) ≤ chi B r b := by
  by_cases h : B r b = 0 <;> simp only [chi, h, ↓reduceIte, neg_le_self_iff, zero_le_one, Std.le_refl]

omit [Fintype G] [DecidableEq G] in
lemma chi_le_one (r b : G) : chi B r b ≤ (1 : ℝ) := by
  by_cases h : B r b = 0 <;> simp only [chi, h, ↓reduceIte, neg_le_self_iff, zero_le_one, Std.le_refl]

omit [DecidableEq G] in
lemma neg_one_le_cayleyEigenvalue {μ : G → NNReal} (hμ : IsProbDist (G := G) μ) (r : G) :
    (-1 : ℝ) ≤ cayleyEigenvalue (B := B) (μ := μ) r := by
  classical
  have hμ' : (∑ b : G, (μ b : ℝ)) = 1 := by
    simpa [IsProbDist] using hμ
  unfold cayleyEigenvalue wavg
  -- Termwise bound: `μ(b) * (-1) ≤ μ(b) * χ_r(b)`.
  have hterm : ∀ b : G, (-1 : ℝ) * (μ b : ℝ) ≤ (μ b : ℝ) * chi B r b := by
    intro b
    have hb : 0 ≤ (μ b : ℝ) := by exact NNReal.coe_nonneg _
    have : (-1 : ℝ) ≤ chi B r b := neg_one_le_chi (B := B) (r := r) (b := b)
    have := mul_le_mul_of_nonneg_left this hb
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  -- Sum the termwise inequalities and use `∑ μ = 1`.
  have hsum :
      (Finset.univ.sum fun b : G => (-1 : ℝ) * (μ b : ℝ))
        ≤
      (Finset.univ.sum fun b : G => (μ b : ℝ) * chi B r b) := by
    exact Finset.sum_le_sum (s := (Finset.univ : Finset G)) (fun b _hb => hterm b)
  have hleft :
      (Finset.univ.sum fun b : G => (-1 : ℝ) * (μ b : ℝ))
        =
      (-1 : ℝ) * (Finset.univ.sum fun b : G => (μ b : ℝ)) := by
    simp only [neg_mul, one_mul, Finset.sum_neg_distrib]
  have : (-1 : ℝ) * (∑ b : G, (μ b : ℝ)) ≤ ∑ b : G, (μ b : ℝ) * chi B r b := by
    simpa [hleft] using hsum
  simpa [hμ', mul_one] using this

omit [DecidableEq G] in
lemma cayleyEigenvalue_le_one {μ : G → NNReal} (hμ : IsProbDist (G := G) μ) (r : G) :
    cayleyEigenvalue (B := B) (μ := μ) r ≤ (1 : ℝ) := by
  classical
  have hμ' : (∑ b : G, (μ b : ℝ)) = 1 := by
    simpa [IsProbDist] using hμ
  unfold cayleyEigenvalue wavg
  -- Termwise bound: `μ(b) * χ_r(b) ≤ μ(b) * 1`.
  have hterm : ∀ b : G, (μ b : ℝ) * chi B r b ≤ (μ b : ℝ) * (1 : ℝ) := by
    intro b
    have hb : 0 ≤ (μ b : ℝ) := by exact NNReal.coe_nonneg _
    have : chi B r b ≤ (1 : ℝ) := chi_le_one (B := B) (r := r) (b := b)
    exact mul_le_mul_of_nonneg_left this hb
  have hsum :
      (Finset.univ.sum fun b : G => (μ b : ℝ) * chi B r b)
        ≤
      (Finset.univ.sum fun b : G => (μ b : ℝ) * (1 : ℝ)) := by
    exact Finset.sum_le_sum (s := (Finset.univ : Finset G)) (fun b _hb => hterm b)
  have hright : (∑ b : G, (μ b : ℝ) * (1 : ℝ)) = (∑ b : G, (μ b : ℝ)) := by
    simp only [mul_one]
  have : (∑ b : G, (μ b : ℝ) * chi B r b) ≤ (∑ b : G, (μ b : ℝ)) := by
    simpa [hright] using hsum
  simpa [hμ'] using this

/-- For a probability distribution `μ`, every eigenvalue of `lazy μ` lies in `[0, 1]`. -/
theorem cayleyEigenvalue_lazy_mem_Icc {μ : G → NNReal} (hμ : IsProbDist (G := G) μ) (r : G) :
    0 ≤ cayleyEigenvalue (B := B) (μ := lazy (G := G) μ) r ∧
      cayleyEigenvalue (B := B) (μ := lazy (G := G) μ) r ≤ 1 := by
  have hlow : (-1 : ℝ) ≤ cayleyEigenvalue (B := B) (μ := μ) r :=
    neg_one_le_cayleyEigenvalue (B := B) hμ r
  have hhigh : cayleyEigenvalue (B := B) (μ := μ) r ≤ (1 : ℝ) :=
    cayleyEigenvalue_le_one (B := B) hμ r
  -- Use the explicit formula `1/2 (1 + lam)`.
  let lam : ℝ := cayleyEigenvalue (B := B) (μ := μ) r
  constructor
  · -- `0 ≤ λ_{lazy μ}(r)`
    have hhalf : 0 ≤ ((1 : ℝ) / 2) := by positivity
    have hadd : 0 ≤ 1 + lam := by
      simpa [lam, add_assoc] using (add_le_add_right hlow 1)
    have : 0 ≤ ((1 : ℝ) / 2) * (1 + lam) := mul_nonneg hhalf hadd
    simpa [lam, cayleyEigenvalue_lazy (B := B) (μ := μ) (r := r)] using this
  · -- `λ_{lazy μ}(r) ≤ 1`
    have hhalf : 0 ≤ ((1 : ℝ) / 2) := by positivity
    -- `1 + λ ≤ 2` from `λ ≤ 1`.
    have hle2 : 1 + cayleyEigenvalue (B := B) (μ := μ) r ≤ (2 : ℝ) := by
      have htmp : lam + 1 ≤ (1 : ℝ) + 1 := by
        dsimp only [lam]
        exact add_le_add_left hhigh 1
      have htmp' : lam + 1 ≤ (2 : ℝ) := by
        simpa [one_add_one_eq_two] using htmp
      simpa [lam, add_comm, add_left_comm, add_assoc] using htmp'
    have : ((1 : ℝ) / 2) * (1 + cayleyEigenvalue (B := B) (μ := μ) r) ≤ ((1 : ℝ) / 2) * 2 := by
      exact mul_le_mul_of_nonneg_left hle2 hhalf
    have hhalf2 : ((1 : ℝ) / 2) * 2 = 1 := by ring
    simpa [cayleyEigenvalue_lazy (B := B) (μ := μ) (r := r), hhalf2] using this

end Lazy

end

end
end UniqueGames
