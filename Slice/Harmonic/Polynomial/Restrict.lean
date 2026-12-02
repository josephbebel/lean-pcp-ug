import Slice.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Boolean.Polynomial.Basic
import Boolean.Polynomial.Eval
open Finset

noncomputable section

namespace Slice
open Boolean

open scoped BigOperators
open MultilinearPoly

/-!
# Multilinear interpolation and restriction to the slice

Indicator vectors, the Möbius-inversion map `toMultilinearPoly` extracting the multilinear
polynomial that agrees with a function on `{0,1}^n` (`toMultilinearPoly_eval_indicatorVec`),
uniqueness of that polynomial (`MultilinearPoly.eq_zero_of_eval_indicatorVec_zero`), and the
linear map `restrictSlice` evaluating a multilinear polynomial on the slice. These are used in
the linear-algebra treatment of harmonic extensions.
-/

/-! ### Indicator vectors -/

/-- Indicator vector `1_S : Fin n → ℝ` of a finset `S`. -/
def indicatorVec {n : ℕ} (S : Finset (Fin n)) : Fin n → ℝ :=
  fun i => if i ∈ S then (1 : ℝ) else 0

/-! ### Products on indicator vectors -/

lemma prod_indicatorVec_eq_ite {n : ℕ} (B S : Finset (Fin n)) :
    ∏ i ∈ B, indicatorVec S i = (if B ⊆ S then (1 : ℝ) else 0) := by
  classical
  by_cases h : B ⊆ S
  ·
    have : (∏ i ∈ B, indicatorVec S i) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have : i ∈ S := h hi
      simp [indicatorVec, this]
    simp [h, this]
  ·
    rcases (Finset.not_subset.mp h) with ⟨i, hiB, hiS⟩
    have h0 : indicatorVec S i = 0 := by simp [indicatorVec, hiS]
    have hprod : (∏ j ∈ B, indicatorVec S j) = 0 := by
      apply Finset.prod_eq_zero hiB
      simpa using h0
    simp [h, hprod]

/-! ### Möbius inversion: extracting a multilinear polynomial -/

/-- The multilinear polynomial that agrees with `F` on `{0,1}^n`, with coefficients given by
Möbius inversion: writing `1_T` for the indicator vector of `T`, the coefficient of the monomial
`∏_{i∈U} x_i` is

`c_U = ∑_{T ⊆ U} (-1)^(|U|-|T|) · F(1_T)`.
-/
noncomputable def toMultilinearPoly {n : ℕ} (F : (Fin n → ℝ) → ℝ) : MultilinearPoly n :=
  ⟨fun U =>
    ∑ T ∈ U.powerset, (-1 : ℝ) ^ (U.card - T.card) * F (indicatorVec T)⟩

@[simp] lemma toMultilinearPoly_coeff {n : ℕ} (F : (Fin n → ℝ) → ℝ) (U : Finset (Fin n)) :
    (toMultilinearPoly F).coeff U =
      ∑ T ∈ U.powerset, (-1 : ℝ) ^ (U.card - T.card) * F (indicatorVec T) := rfl

lemma univ_filter_subset_eq_powerset {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ.filter fun T : Finset (Fin n) => T ⊆ S) = S.powerset := by
  classical
  ext T
  simp [Finset.mem_powerset]

lemma MultilinearPoly.eval_indicatorVec {n : ℕ} (p : MultilinearPoly n) (S : Finset (Fin n)) :
    p.eval (indicatorVec S) = ∑ U ∈ S.powerset, p.coeff U := by
  classical
  unfold MultilinearPoly.eval
  -- Replace the monomial product by an `if`.
  have hterm :
      ∀ U : Finset (Fin n),
        p.coeff U * ∏ i ∈ U, indicatorVec S i = (if U ⊆ S then p.coeff U else 0) := by
    intro U
    by_cases hUS : U ⊆ S
    · simp [prod_indicatorVec_eq_ite, hUS]
    · simp [prod_indicatorVec_eq_ite, hUS]
  simp_rw [hterm]
  -- Turn the `if`-sum into a filtered sum, then identify with `powerset`.
  have hfilter :
      (∑ U : Finset (Fin n), (if U ⊆ S then p.coeff U else 0)) =
        ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) => U ⊆ S), p.coeff U := by
    simp [Finset.sum_filter]
  simp [hfilter, univ_filter_subset_eq_powerset (n := n) S]

/-- If a multilinear polynomial evaluates to 0 on all indicator vectors, then all its
coefficients are 0. So a multilinear polynomial is determined by its values on `{0,1}^n`.

The proof is by strong induction on `|S|`, using `p.eval(1_S) = ∑_{U ⊆ S} p.coeff U`
(`eval_indicatorVec`): once all `p.coeff U` with `U ⊊ S` vanish, so does `p.coeff S`.
-/
lemma MultilinearPoly.eq_zero_of_eval_indicatorVec_zero {n : ℕ} (p : MultilinearPoly n)
    (h : ∀ S : Finset (Fin n), p.eval (indicatorVec S) = 0) : p = 0 := by
  classical
  -- Show p.coeff S = 0 for all S by strong induction on |S|.
  suffices ∀ S : Finset (Fin n), p.coeff S = 0 by
    ext S
    simp [this S]
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    -- From eval_indicatorVec: p.eval(1_S) = ∑_{U ⊆ S} p.coeff U
    have heval := eval_indicatorVec p S
    rw [h S] at heval
    -- Split off the `U = S` term; by IH the sum over `U ⊊ S` vanishes.
    have hsplit : (∑ U ∈ S.powerset, p.coeff U) =
        p.coeff S + ∑ U ∈ S.powerset.erase S, p.coeff U := by
      rw [← Finset.add_sum_erase (S.powerset) (fun U => p.coeff U) (Finset.mem_powerset_self S)]
    rw [hsplit] at heval
    have hproper : ∑ U ∈ S.powerset.erase S, p.coeff U = 0 := by
      apply Finset.sum_eq_zero
      intro U hU
      simp only [Finset.mem_erase, Finset.mem_powerset, ne_eq] at hU
      obtain ⟨hUne, hUsub⟩ := hU
      -- U ⊂ S (strict), so |U| < |S|, apply IH
      have hUstrict : U ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hUsub, hUne⟩
      exact ih U hUstrict
    linarith

lemma sum_powerset_neg_one_pow_card_real {α : Type*} [DecidableEq α] (X : Finset α) :
    (∑ V ∈ X.powerset, (-1 : ℝ) ^ V.card) = (if X = ∅ then 1 else 0) := by
  -- Use the ℤ identity and cast to ℝ.
  have hZ := (Finset.sum_powerset_neg_one_pow_card (x := X) : _)
  exact_mod_cast hZ

/-- `toMultilinearPoly F` agrees with `F` on every indicator vector. -/
lemma toMultilinearPoly_eval_indicatorVec {n : ℕ} (F : (Fin n → ℝ) → ℝ) (S : Finset (Fin n)) :
    (toMultilinearPoly F).eval (indicatorVec S) = F (indicatorVec S) := by
  classical
  -- Reduce to a sum of coefficients over subsets of S.
  have hEval :
      (toMultilinearPoly F).eval (indicatorVec S) =
        ∑ U ∈ S.powerset, ∑ T ∈ U.powerset,
          (-1 : ℝ) ^ (U.card - T.card) * F (indicatorVec T) := by
    simp [MultilinearPoly.eval_indicatorVec, toMultilinearPoly]
  -- Reindex the double sum by `T ⊆ S` and `V ⊆ S \ T` with `U = T ∪ V`.
  let A : Finset (Finset (Fin n)) := S.powerset
  have hSigma :
      (∑ U ∈ A, ∑ T ∈ U.powerset,
          (-1 : ℝ) ^ (U.card - T.card) * F (indicatorVec T)) =
        ∑ x ∈ A.sigma (fun U => U.powerset),
          (-1 : ℝ) ^ (x.1.card - x.2.card) * F (indicatorVec x.2) := by
    simp [Finset.sum_sigma']
  -- Define the target sigma index: pairs (T,V) with `T ⊆ S` and `V ⊆ S \ T`.
  let B : Finset (Finset (Fin n)) := S.powerset
  have hReindex :
      (∑ x ∈ A.sigma (fun U => U.powerset),
          (-1 : ℝ) ^ (x.1.card - x.2.card) * F (indicatorVec x.2)) =
        ∑ y ∈ B.sigma (fun T => (S \ T).powerset),
          (-1 : ℝ) ^ y.2.card * F (indicatorVec y.1) := by
    classical
    -- Bijection: (U,T) ↦ (T, U\T).
    refine Finset.sum_bij
      (fun x _ => ⟨x.2, x.1 \ x.2⟩) ?map ?inj ?surj ?val
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hxU, hxT⟩
      have hUsubS : x.1 ⊆ S := by simpa [A, Finset.mem_powerset] using hxU
      have hTsubU : x.2 ⊆ x.1 := Finset.mem_powerset.mp hxT
      have hTsubS : x.2 ⊆ S := Finset.Subset.trans hTsubU hUsubS
      refine Finset.mem_sigma.mpr ?_
      refine ⟨?_, ?_⟩
      · exact Finset.mem_powerset.mpr hTsubS
      · -- U \ T ⊆ S \ T
        have : x.1 \ x.2 ⊆ S \ x.2 := by
          intro i hi
          have hiU : i ∈ x.1 := (Finset.mem_sdiff.mp hi).1
          have hiT : i ∉ x.2 := (Finset.mem_sdiff.mp hi).2
          exact Finset.mem_sdiff.mpr ⟨hUsubS hiU, hiT⟩
        exact Finset.mem_powerset.mpr this
    · intro x₁ hx₁ x₂ hx₂ hEq
      -- If (T, U\T) matches, recover U since U = (U \ T) ∪ T.
      have hT : x₁.2 = x₂.2 := congrArg Sigma.fst hEq
      have hV : (x₁.1 \ x₁.2) = (x₂.1 \ x₂.2) := by
        have := congrArg Sigma.snd hEq
        simpa [hT] using this
      rcases Finset.mem_sigma.mp hx₁ with ⟨_, hxT₁⟩
      rcases Finset.mem_sigma.mp hx₂ with ⟨_, hxT₂⟩
      have hTsubU₁ : x₁.2 ⊆ x₁.1 := Finset.mem_powerset.mp hxT₁
      have hTsubU₂ : x₂.2 ⊆ x₂.1 := Finset.mem_powerset.mp hxT₂
      have hrec₁ : x₁.1 = (x₁.1 \ x₁.2) ∪ x₁.2 := by
        simpa [Finset.inter_eq_right.mpr hTsubU₁] using (Finset.sdiff_union_inter x₁.1 x₁.2)
      have hrec₂ : x₂.1 = (x₂.1 \ x₂.2) ∪ x₂.2 := by
        simpa [Finset.inter_eq_right.mpr hTsubU₂] using (Finset.sdiff_union_inter x₂.1 x₂.2)
      have hU : x₁.1 = x₂.1 := by
        calc
          x₁.1 = (x₁.1 \ x₁.2) ∪ x₁.2 := hrec₁
          _ = (x₂.1 \ x₂.2) ∪ x₂.2 := by
                have h1 :
                    (x₁.1 \ x₁.2) ∪ x₁.2 = (x₂.1 \ x₂.2) ∪ x₁.2 :=
                  congrArg (fun W => W ∪ x₁.2) hV
                simpa [hT] using h1
          _ = x₂.1 := hrec₂.symm
      cases x₁ with
      | mk U1 T1 =>
        cases x₂ with
        | mk U2 T2 =>
          cases hU
          cases hT
          rfl
    · intro y hy
      -- Inverse: (T,V) ↦ (T ∪ V, T).
      rcases Finset.mem_sigma.mp hy with ⟨hyT, hyV⟩
      have hTsubS : y.1 ⊆ S := by simpa [B, Finset.mem_powerset] using hyT
      have hVsub : y.2 ⊆ S \ y.1 := Finset.mem_powerset.mp hyV
      have hVsubS : y.2 ⊆ S := by
        intro i hi
        exact (Finset.mem_sdiff.mp (hVsub hi)).1
      have hVdisj : Disjoint y.1 y.2 := by
        refine Finset.disjoint_left.2 ?_
        intro i hiT hiV'
        have : i ∈ S \ y.1 := hVsub hiV'
        exact (Finset.mem_sdiff.mp this).2 hiT
      have hxUsubS : y.1 ∪ y.2 ⊆ S := by
        intro i hi
        rcases Finset.mem_union.mp hi with hiT | hiV'
        · exact hTsubS hiT
        · exact hVsubS hiV'
      have hx : Sigma.mk (y.1 ∪ y.2) y.1 ∈ A.sigma (fun U => U.powerset) := by
        refine Finset.mem_sigma.mpr ?_
        refine ⟨Finset.mem_powerset.mpr hxUsubS, ?_⟩
        exact Finset.mem_powerset.mpr Finset.subset_union_left
      refine ⟨Sigma.mk (y.1 ∪ y.2) y.1, hx, ?_⟩
      ext
      · rfl
      · -- (T ∪ V) \ T = V
        simpa [Finset.union_comm] using (Finset.union_sdiff_cancel_left hVdisj)
    · intro x hx
      -- Show the summand transforms: U.card - T.card = (U \ T).card.
      rcases Finset.mem_sigma.mp hx with ⟨_, hxT⟩
      have hTsubU : x.2 ⊆ x.1 := Finset.mem_powerset.mp hxT
      have hcard : x.1.card - x.2.card = (x.1 \ x.2).card := by
        simpa using (Finset.card_sdiff_of_subset hTsubU).symm
      simp [hcard]
  -- Now evaluate the reindexed sum.
  have hFinish :
      (∑ y ∈ B.sigma (fun T => (S \ T).powerset),
          (-1 : ℝ) ^ y.2.card * F (indicatorVec y.1)) = F (indicatorVec S) := by
    have :
        (∑ y ∈ B.sigma (fun T => (S \ T).powerset),
            (-1 : ℝ) ^ y.2.card * F (indicatorVec y.1)) =
          ∑ T ∈ B, F (indicatorVec T) * (∑ V ∈ (S \ T).powerset, (-1 : ℝ) ^ V.card) := by
      simp [Finset.sum_sigma, Finset.mul_sum, mul_comm]
    rw [this]
    -- Use the alternating-sum identity: the inner sum is 1 iff `S \ T = ∅`.
    have :
        (∑ T ∈ B, F (indicatorVec T) * (∑ V ∈ (S \ T).powerset, (-1 : ℝ) ^ V.card)) =
          ∑ T ∈ B, F (indicatorVec T) * (if S \ T = ∅ then 1 else 0) := by
      refine Finset.sum_congr rfl ?_
      intro T _
      simp [sum_powerset_neg_one_pow_card_real]
    rw [this]
    -- Only `T = S` contributes.
    have hS_mem : S ∈ B := by simp [B]
    refine (Finset.sum_eq_single S ?_ ?_).trans ?_
    · intro T hT hTS
      have hTsubS : T ⊆ S := by simpa [B, Finset.mem_powerset] using hT
      have hne : S \ T ≠ ∅ := by
        intro hEmpty
        have hSsubT : S ⊆ T := by
          simpa [Finset.sdiff_eq_empty_iff_subset] using hEmpty
        exact hTS (Finset.eq_of_subset_of_card_le hTsubS (Finset.card_le_card hSsubT))
      simp [hne]
    · intro hnot
      exact (hnot hS_mem).elim
    · simp
  have hAll :
      (∑ U ∈ A, ∑ T ∈ U.powerset,
          (-1 : ℝ) ^ (U.card - T.card) * F (indicatorVec T)) = F (indicatorVec S) := by
    calc
      (∑ U ∈ A, ∑ T ∈ U.powerset,
          (-1 : ℝ) ^ (U.card - T.card) * F (indicatorVec T))
          = ∑ x ∈ A.sigma (fun U => U.powerset),
              (-1 : ℝ) ^ (x.1.card - x.2.card) * F (indicatorVec x.2) := by
                simp [Finset.sum_sigma']
      _ = ∑ y ∈ B.sigma (fun T => (S \ T).powerset),
              (-1 : ℝ) ^ y.2.card * F (indicatorVec y.1) := hReindex
      _ = F (indicatorVec S) := hFinish
  simpa [hEval] using hAll

/-- `toMultilinearPoly F` agrees with `F` on every Boolean vector, viewed as a `0/1` vector. -/
lemma toMultilinearPoly_eval_bool {n : ℕ} (F : (Fin n → ℝ) → ℝ) (x : Fin n → Bool) :
    (toMultilinearPoly F).eval (fun i => if x i then 1 else 0) =
      F (fun i => if x i then 1 else 0) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i => x i
  have hx : (fun i => if x i then (1 : ℝ) else 0) = indicatorVec S := by
    ext i
    by_cases hxi : x i
    · have : i ∈ S := by simp [S, hxi]
      simp [indicatorVec, S, hxi, this]
    · have : i ∉ S := by simp [S, hxi]
      simp [indicatorVec, S, hxi, this]
  simpa [hx] using toMultilinearPoly_eval_indicatorVec (n := n) F S

/-! ### Restriction to the slice as a linear map -/

/-- The linear map restricting a multilinear polynomial to the slice `Slice n r`, by evaluating it
at the indicator vector of each `r`-subset. -/
noncomputable def restrictSlice {n r : ℕ} : MultilinearPoly n →ₗ[ℝ] (Slice n r → ℝ) where
  toFun p := fun S => p.eval (indicatorVec S.1)
  map_add' p q := by
    ext S
    simp [eval_add]
  map_smul' a p := by
    ext S
    simp [eval_smul]


end Slice
