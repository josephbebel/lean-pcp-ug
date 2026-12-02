import Slice.Influence.Coordinate
import Probability.Average.Basic
open Finset

/-!
# Complement symmetry of slice averages, variances and influences

This file constructs the complement equivalence `Slice n r ≃ Slice n (n - r)` and shows that the
slice-side quantities in the hypotheses of the slice invariance theorem (FKMW, Theorem 5.8) are
invariant under complementing the slice: averages, the variance expression, and slice
influences. It is used to remove the hypothesis `p ≤ 1/2` by reducing the case `p > 1/2` to
`1 - p < 1/2` on the complemented slice.
-/

namespace Invariance.FKMW

open scoped BigOperators

noncomputable section

section

section
open Probability Slice

/-! ### Complement equivalence on slices -/

/-- The complement of a slice `S : Slice n r` as a slice of size `n - r`. -/
def sliceCompl {n r : ℕ} (S : Slice n r) : Slice n (n - r) :=
  ⟨(S.1ᶜ : Finset (Fin n)), by
    -- `card Sᶜ = n - card S = n - r`.
    simp [Finset.card_compl, Fintype.card_fin, S.2]⟩

/-- The inverse complement map, using `r ≤ n` to identify `n - (n - r) = r`. -/
def sliceComplInv {n r : ℕ} (hrn : r ≤ n) (T : Slice n (n - r)) : Slice n r :=
  ⟨(T.1ᶜ : Finset (Fin n)), by
    have hcard :
        (T.1ᶜ : Finset (Fin n)).card = n - (n - r) := by
      simp [Finset.card_compl, Fintype.card_fin, T.2]
    simpa [Nat.sub_sub_self hrn] using hcard⟩

lemma sliceComplInv_sliceCompl {n r : ℕ} (hrn : r ≤ n) (S : Slice n r) :
    sliceComplInv (n := n) (r := r) hrn (sliceCompl S) = S := by
  ext i
  simp [sliceCompl, sliceComplInv]

lemma sliceCompl_sliceComplInv {n r : ℕ} (hrn : r ≤ n) (T : Slice n (n - r)) :
    sliceCompl (sliceComplInv (n := n) (r := r) hrn T) = T := by
  ext i
  simp [sliceCompl, sliceComplInv]

/-- Complementing gives an equivalence `Slice n r ≃ Slice n (n - r)` when `r ≤ n`. -/
def sliceComplEquiv {n r : ℕ} (hrn : r ≤ n) : Slice n r ≃ Slice n (n - r) where
  toFun := sliceCompl
  invFun := sliceComplInv (n := n) (r := r) hrn
  left_inv := sliceComplInv_sliceCompl (n := n) (r := r) hrn
  right_inv := sliceCompl_sliceComplInv (n := n) (r := r) hrn

/-- Transport a function `f : Slice n r → ℝ` to the complemented slice. -/
def complFun {n r : ℕ} (hrn : r ≤ n) (f : Slice n r → ℝ) : Slice n (n - r) → ℝ :=
  fun T => f (sliceComplInv (n := n) (r := r) hrn T)

/-! ### Averages and variance expressions -/

lemma avg_eq_avg_complFun {n r : ℕ} (hrn : r ≤ n) (f : Slice n r → ℝ) :
    avg f = avg (complFun (n := n) (r := r) hrn f) := by
  classical
  -- Compare sums via the complement equivalence.
  have hsum :
      (∑ S : Slice n r, f S) =
        ∑ T : Slice n (n - r), complFun (n := n) (r := r) hrn f T := by
    refine
      (Fintype.sum_equiv (sliceComplEquiv (n := n) (r := r) hrn) (fun S => f S)
        (fun T => complFun (n := n) (r := r) hrn f T) ?_)
    intro S
    simp [complFun, sliceComplEquiv, sliceComplInv_sliceCompl]
  have hcardNat :
      Fintype.card (Slice n r) = Fintype.card (Slice n (n - r)) :=
    Fintype.card_congr (sliceComplEquiv (n := n) (r := r) hrn)
  have hcard :
      (Fintype.card (Slice n (n - r)) : ℝ) = (Fintype.card (Slice n r) : ℝ) := by
    exact_mod_cast hcardNat.symm
  unfold avg
  rw [hsum, hcard]

lemma avg_sq_eq_avg_sq_complFun {n r : ℕ} (hrn : r ≤ n) (f : Slice n r → ℝ) :
    avg (fun S : Slice n r => (f S) ^ 2) =
      avg (fun T : Slice n (n - r) => (complFun (n := n) (r := r) hrn f T) ^ 2) := by
  exact (avg_eq_avg_complFun (n := n) (r := r) hrn (fun S => (f S) ^ 2))

lemma varianceExpr_eq_varianceExpr_complFun {n r : ℕ} (hrn : r ≤ n) (f : Slice n r → ℝ) :
    (avg (fun S : Slice n r => (f S) ^ 2) - (avg f) ^ 2)
      =
    (avg (fun T : Slice n (n - r) => (complFun (n := n) (r := r) hrn f T) ^ 2) -
      (avg (complFun (n := n) (r := r) hrn f)) ^ 2) := by
  -- Both `avg f` and `avg f²` are invariant.
  have h1 := avg_eq_avg_complFun (n := n) (r := r) hrn f
  have h2 := avg_sq_eq_avg_sq_complFun (n := n) (r := r) hrn f
  simp [h1, h2]

/-! ### Slice influence invariance under complement -/

lemma sliceCompl_swap {n r : ℕ}
    (S : Slice n r) (a b : Fin n) (ha : a ∈ (S : Finset _)) (hb : b ∉ (S : Finset _)) :
    sliceCompl (Slice.swap S a ha b hb) =
      Slice.swap (sliceCompl S) b (by
        -- `b ∈ Sᶜ`
        simpa [sliceCompl] using hb) a (by
        -- `a ∉ Sᶜ`
        simpa [sliceCompl] using ha) := by
  classical
  let : DecidableEq (Fin n) := instDecidableEqFin n
  ext x
  by_cases hxa : x = a
  · subst hxa
    have hxb : x ≠ b := by
      intro h
      subst h
      exact hb ha
    simp [sliceCompl, Slice.swap_val, ha,  hxb]
  · by_cases hxb : x = b
    · subst hxb
      simp [sliceCompl, Slice.swap_val,  hb, hxa]
    · simp [sliceCompl, Slice.swap_val,   hxa, hxb]

lemma sliceComplInv_swap {n r : ℕ}
    (hrn : r ≤ n) (T : Slice n (n - r)) (a b : Fin n)
    (ha : a ∈ (T : Finset _)) (hb : b ∉ (T : Finset _)) :
    sliceComplInv (n := n) (r := r) hrn (Slice.swap T a ha b hb) =
      Slice.swap (sliceComplInv (n := n) (r := r) hrn T)
        b (by
          -- `b ∈ Tᶜ`
          simpa [sliceComplInv, Finset.mem_compl] using hb)
        a (by
          -- `a ∉ Tᶜ`
          simpa [sliceComplInv, Finset.mem_compl] using ha) := by
  classical
  let : DecidableEq (Fin n) := instDecidableEqFin n
  -- Let `S = Tᶜ`; then complementing swaps the swap-parameters.
  let S : Slice n r := sliceComplInv (n := n) (r := r) hrn T
  have hST : sliceCompl (n := n) (r := r) S = T := by
    simpa [S] using (sliceCompl_sliceComplInv (n := n) (r := r) hrn T)
  have hbS : b ∈ (S : Finset _) := by
    -- `b ∉ T` implies `b ∈ Tᶜ = S`.
    simpa [S, sliceComplInv, Finset.mem_compl] using hb
  have haS : a ∉ (S : Finset _) := by
    -- `a ∈ T` implies `a ∉ Tᶜ = S`.
    simpa [S, sliceComplInv, Finset.mem_compl] using ha
  -- Apply `sliceCompl_swap` to `S` with swapped parameters `(b,a)`.
  have hswap :=
    (sliceCompl_swap (n := n) (r := r) (S := S) (a := b) (b := a) hbS haS)
  -- Rewrite `sliceCompl S = T` and conclude by applying `sliceComplInv` to both sides.
  have hswap' :
      sliceCompl (n := n) (r := r) (Slice.swap S b hbS a haS) = Slice.swap T a ha b hb := by
    simpa [hST] using hswap
  -- Now apply the inverse map `sliceComplInv` and simplify.
  have := congrArg (sliceComplInv (n := n) (r := r) hrn) hswap'
  simpa [sliceComplInv_sliceCompl (n := n) (r := r) hrn, S] using this.symm

/-- The pairwise slice influence `Inf^s_{ij}` is invariant under complementing the slice. -/
lemma pairwiseSliceInfluence_eq_pairwiseSliceInfluence_complFun
    {n r : ℕ}
    (hrn : r ≤ n) (f : Slice n r → ℝ) (i j : Fin n) :
    pairwiseSliceInfluence (n := n) (r := r) f i j =
      pairwiseSliceInfluence (n := n) (r := n - r) (complFun (n := n) (r := r) hrn f) i j := by
  classical
  let : DecidableEq (Fin n) := instDecidableEqFin n
  -- Define the integrand on the original slice.
  let g : Slice n r → ℝ :=
    fun S =>
      if h : i ∈ S.val ∧ j ∉ S.val then
        (f S - f (Slice.swap S i h.1 j h.2)) ^ 2
      else if h : j ∈ S.val ∧ i ∉ S.val then
        (f S - f (Slice.swap S j h.1 i h.2)) ^ 2
      else 0
  -- Transport the average along complement.
  have havg : avg g = avg (complFun (n := n) (r := r) hrn g) :=
    avg_eq_avg_complFun (n := n) (r := r) hrn g
  -- Pointwise simplification: `g (Tᶜ)` matches the integrand for `complFun f` at `T`.
  have hpoint :
      (complFun (n := n) (r := r) hrn g) =
        (fun T : Slice n (n - r) =>
          if h : i ∈ T.val ∧ j ∉ T.val then
            ((complFun (n := n) (r := r) hrn f) T -
                (complFun (n := n) (r := r) hrn f) (Slice.swap T i h.1 j h.2)) ^ 2
          else if h : j ∈ T.val ∧ i ∉ T.val then
            ((complFun (n := n) (r := r) hrn f) T -
                (complFun (n := n) (r := r) hrn f) (Slice.swap T j h.1 i h.2)) ^ 2
          else 0) := by
    funext T
    -- Abbreviate `S = Tᶜ`.
    let S : Slice n r := sliceComplInv (n := n) (r := r) hrn T
    have hiS : i ∈ (S : Finset _) ↔ i ∉ (T : Finset _) := by
      simp [S, sliceComplInv, Finset.mem_compl]
    have hjS : j ∈ (S : Finset _) ↔ j ∉ (T : Finset _) := by
      simp [S, sliceComplInv, Finset.mem_compl]
    -- Case split on membership pattern in `T`.
    by_cases hij : i ∈ (T : Finset _) ∧ j ∉ (T : Finset _)
    ·
      -- In `S = Tᶜ`, the second case `(j ∈ S ∧ i ∉ S)` applies.
      have hjiS : j ∈ (S : Finset _) ∧ i ∉ (S : Finset _) := by
        constructor
        · have : j ∉ (T : Finset _) := hij.2
          simpa [hjS] using this
        · have : i ∈ (T : Finset _) := hij.1
          simpa [hiS] using this
      -- Swap-compatibility under complement.
      have hswap :
          sliceComplInv (n := n) (r := r) hrn (Slice.swap T i hij.1 j hij.2) =
            Slice.swap S j hjiS.1 i hjiS.2 := by
        -- This is `sliceComplInv_swap` with `(a,b) = (i,j)`, rearranged.
        simpa [S] using
          (sliceComplInv_swap (n := n) (r := r) hrn T i j hij.1 hij.2)
      simp [g, complFun, S, hij, hjiS, hswap]
    · by_cases hji : j ∈ (T : Finset _) ∧ i ∉ (T : Finset _)
      ·
        have hijS : i ∈ (S : Finset _) ∧ j ∉ (S : Finset _) := by
          constructor
          · have : i ∉ (T : Finset _) := hji.2
            simpa [hiS] using this
          · have : j ∈ (T : Finset _) := hji.1
            simpa [hjS] using this
        have hswap :
            sliceComplInv (n := n) (r := r) hrn (Slice.swap T j hji.1 i hji.2) =
              Slice.swap S i hijS.1 j hijS.2 := by
          simpa [S] using
            (sliceComplInv_swap (n := n) (r := r) hrn T j i hji.1 hji.2)
        simp [g, complFun, S,  hji, hijS, hswap]
      ·
        -- Neither pattern holds; both sides are zero.
        have h0 :
            ¬ (i ∈ (S : Finset _) ∧ j ∉ (S : Finset _)) ∧
              ¬ (j ∈ (S : Finset _) ∧ i ∉ (S : Finset _)) := by
          constructor
          · intro h
            have : j ∈ (T : Finset _) ∧ i ∉ (T : Finset _) := by
              constructor
              · have : j ∉ (S : Finset _) := h.2
                simpa [hjS] using this
              · have : i ∈ (S : Finset _) := h.1
                simpa [hiS] using this
            exact hji this
          · intro h
            have : i ∈ (T : Finset _) ∧ j ∉ (T : Finset _) := by
              constructor
              · have : i ∉ (S : Finset _) := h.2
                simpa [hiS] using this
              · have : j ∈ (S : Finset _) := h.1
                simpa [hjS] using this
            exact hij this
        have h0a : ¬ (i ∈ (S : Finset _) ∧ j ∉ (S : Finset _)) := h0.1
        have h0b : ¬ (j ∈ (S : Finset _) ∧ i ∉ (S : Finset _)) := h0.2
        simp [g, complFun, S, hij, hji, h0a, h0b]
  -- Now rewrite both sides using the transported average.
  -- `pairwiseSliceInfluence` is `avg g` / `avg` of the corresponding RHS integrand.
  have : avg g =
      avg
        (fun T : Slice n (n - r) =>
          if h : i ∈ T.val ∧ j ∉ T.val then
            ((complFun (n := n) (r := r) hrn f) T -
                (complFun (n := n) (r := r) hrn f) (Slice.swap T i h.1 j h.2)) ^ 2
          else if h : j ∈ T.val ∧ i ∉ T.val then
            ((complFun (n := n) (r := r) hrn f) T -
                (complFun (n := n) (r := r) hrn f) (Slice.swap T j h.1 i h.2)) ^ 2
          else 0) := by
    simpa [hpoint] using havg
  simpa [pairwiseSliceInfluence, g] using this

/-- The slice influence `Inf^s_i` is invariant under complementing the slice. -/
lemma sliceInfluence_eq_sliceInfluence_complFun
    {n r : ℕ}
    (hrn : r ≤ n) (f : Slice n r → ℝ) (i : Fin n) :
    sliceInfluence (n := n) (r := r) f i =
      sliceInfluence (n := n) (r := n - r) (complFun (n := n) (r := r) hrn f) i := by
  classical
  let : DecidableEq (Fin n) := instDecidableEqFin n
  unfold sliceInfluence
  -- Reduce to pairwise invariance and sum over `j`.
  have hpair : ∀ j : Fin n,
      pairwiseSliceInfluence (n := n) (r := r) f i j =
        pairwiseSliceInfluence (n := n) (r := n - r) (complFun (n := n) (r := r) hrn f) i j := by
    intro j
    simpa using
      pairwiseSliceInfluence_eq_pairwiseSliceInfluence_complFun (n := n) (r := r) hrn f i j
  simp [hpair]

end

end

end

end Invariance.FKMW
