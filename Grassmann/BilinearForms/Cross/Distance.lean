import Grassmann.BilinearForms.Cross.Defs
import Probability.Average.Lemmas

/-!
# Normalized Hamming distance for sign functions

This file defines the normalized disagreement probability used in the robust generalized-cross
theorem and proves its basic symmetries.  In particular, simultaneous sign negation and matrix
transposition preserve distance.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Uniform averages on matrix space are invariant under transposition. -/
theorem avg_comp_matrixTranspose {p q : ℕ} (f : MatrixSpace p q → ℝ) :
    Probability.avg (fun T : MatrixSpace q p => f T.transpose) = Probability.avg f := by
  classical
  unfold Probability.avg
  change
    (∑ T : MatrixSpace q p, f ((matrixTransposeEquiv q p) T)) /
        (Fintype.card (MatrixSpace q p) : ℝ) =
      (∑ T : MatrixSpace p q, f T) / (Fintype.card (MatrixSpace p q) : ℝ)
  rw [Equiv.sum_comp (matrixTransposeEquiv q p) f]
  rw [Fintype.card_congr (matrixTransposeEquiv q p)]

/-- The normalized probability that two sign functions disagree. -/
def hammingDistance {α : Type*} [Fintype α] (f g : α → Sign) : ℝ :=
  Probability.avg (fun x => if f x = g x then 0 else 1)

/-- The finite set on which two sign functions disagree. -/
def disagreementFinset {α : Type*} [Fintype α] (f g : α → Sign) : Finset α :=
  Finset.univ.filter (fun x => f x ≠ g x)

@[simp] theorem mem_disagreementFinset {α : Type*} [Fintype α] (f g : α → Sign)
    (x : α) :
    x ∈ disagreementFinset f g ↔ f x ≠ g x := by
  simp [disagreementFinset]

/-- Hamming distance is the number of disagreements divided by the domain size. -/
theorem hammingDistance_eq_card_disagreement_div {α : Type*} [Fintype α]
    (f g : α → Sign) :
    hammingDistance f g =
      (disagreementFinset f g).card / (Fintype.card α : ℝ) := by
  classical
  unfold hammingDistance Probability.avg
  congr 1
  calc
    (∑ x : α, if f x = g x then (0 : ℝ) else 1) =
        ∑ x : α, if f x ≠ g x then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : f x = g x <;> simp [h]
    _ = ((disagreementFinset f g).card : ℝ) := by
      simpa [disagreementFinset] using
        (Finset.sum_boole (R := ℝ) (fun x : α => f x ≠ g x) Finset.univ)

@[simp] theorem hammingDistance_self {α : Type*} [Fintype α] (f : α → Sign) :
    hammingDistance f f = 0 := by
  simp [hammingDistance, Probability.avg]

theorem hammingDistance_symm {α : Type*} [Fintype α] (f g : α → Sign) :
    hammingDistance f g = hammingDistance g f := by
  unfold hammingDistance
  apply Probability.avg_eq_of_const
  intro x
  by_cases h : f x = g x
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · have h' : g x ≠ f x := by
      exact fun hgf => h hgf.symm
    simp [h, h']

/-- Squared `L²` distance between the real embeddings of two sign functions is four times
their normalized Hamming distance. -/
theorem avg_sq_sub_sign_eq_four_mul_hammingDistance
    {α : Type*} [Fintype α] (f g : α → Sign) :
    Probability.avg (fun x => (((f x : Sign) : ℝ) - ((g x : Sign) : ℝ)) ^ 2) =
      4 * hammingDistance f g := by
  unfold hammingDistance
  rw [← Probability.avg_mul_left]
  apply Probability.avg_eq_of_const
  intro x
  rcases (f x).2 with hfx | hfx <;> rcases (g x).2 with hgx | hgx
  · have hfg : f x = g x := Subtype.ext (hfx.trans hgx.symm)
    rw [ite_eq_left hfg, hfx, hgx]
    norm_num
  · have hfg : f x ≠ g x := by
      intro heq
      have hcoe := congrArg (fun z : Sign => (z : ℝ)) heq
      rw [hfx, hgx] at hcoe
      norm_num at hcoe
    rw [ite_eq_right hfg, hfx, hgx]
    norm_num
  · have hfg : f x ≠ g x := by
      intro heq
      have hcoe := congrArg (fun z : Sign => (z : ℝ)) heq
      rw [hfx, hgx] at hcoe
      norm_num at hcoe
    rw [ite_eq_right hfg, hfx, hgx]
    norm_num
  · have hfg : f x = g x := Subtype.ext (hfx.trans hgx.symm)
    rw [ite_eq_left hfg, hfx, hgx]
    norm_num

/-- Normalized Hamming distance satisfies the triangle inequality. -/
theorem hammingDistance_triangle {α : Type*} [Fintype α]
    (f g h : α → Sign) :
    hammingDistance f h ≤ hammingDistance f g + hammingDistance g h := by
  unfold hammingDistance
  rw [← Probability.avg_add]
  apply Probability.avg_le_avg
  intro x
  by_cases hfg : f x = g x
  · rw [ite_eq_left hfg]
    by_cases hfh : f x = h x
    · rw [ite_eq_left hfh]
      positivity
    · have hgh : g x ≠ h x := by
        intro h
        exact hfh (hfg.trans h)
      rw [ite_eq_right hfh, ite_eq_right hgh]
      norm_num
  · rw [ite_eq_right hfg]
    by_cases hgh : g x = h x
    · rw [ite_eq_left hgh]
      by_cases hfh : f x = h x
      · rw [ite_eq_left hfh]
        norm_num
      · rw [ite_eq_right hfh]
        norm_num
    · rw [ite_eq_right hgh]
      split <;> norm_num

theorem hammingDistance_nonneg {α : Type*} [Fintype α] [Nonempty α]
    (f g : α → Sign) :
    0 ≤ hammingDistance f g := by
  apply Probability.avg_nonneg
  intro x
  split <;> norm_num

theorem hammingDistance_le_one {α : Type*} [Fintype α] [Nonempty α]
    (f g : α → Sign) :
    hammingDistance f g ≤ 1 := by
  calc
    hammingDistance f g ≤ Probability.avg (fun _ : α => (1 : ℝ)) := by
      apply Probability.avg_le_avg
      intro x
      split <;> norm_num
    _ = 1 := Probability.avg_const 1

/-- A Hamming distance below one atom of the uniform measure forces pointwise equality. -/
theorem eq_of_hammingDistance_lt_inv_card {α : Type*} [Fintype α] [Nonempty α]
    {f g : α → Sign} (hsmall : hammingDistance f g < (Fintype.card α : ℝ)⁻¹) :
    f = g := by
  funext x
  by_contra hx
  have hxmem : x ∈ disagreementFinset f g := by
    exact (mem_disagreementFinset f g x).mpr hx
  have hcard : 1 ≤ (disagreementFinset f g).card :=
    Finset.one_le_card.mpr ⟨x, hxmem⟩
  rw [hammingDistance_eq_card_disagreement_div, inv_eq_one_div] at hsmall
  have hdomain : 0 < (Fintype.card α : ℝ) := by
    positivity
  have hltRaw := (div_lt_iff₀ hdomain).mp hsmall
  have hdomain_ne : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt hdomain
  have hlt : ((disagreementFinset f g).card : ℝ) < 1 := by
    simpa [div_eq_mul_inv, hdomain_ne] using hltRaw
  have hge : (1 : ℝ) ≤ (disagreementFinset f g).card := by
    exact_mod_cast hcard
  exact (not_lt_of_ge hge) hlt

theorem Sign.neg_injective : Function.Injective (fun x : Sign => -x) := by
  intro x y hxy
  have := congrArg (fun z : Sign => -z) hxy
  simpa using this

/-- Simultaneously negating two sign functions preserves their disagreement probability. -/
@[simp] theorem hammingDistance_negateSignFunction {α : Type*} [Fintype α]
    (f g : α → Sign) :
    hammingDistance (negateSignFunction f) (negateSignFunction g) = hammingDistance f g := by
  unfold hammingDistance
  apply Probability.avg_eq_of_const
  intro x
  by_cases h : f x = g x
  · have hneg : negateSignFunction f x = negateSignFunction g x := by
      exact congrArg (fun z : Sign => -z) h
    rw [ite_eq_left hneg, ite_eq_left h]
  · have hneg : negateSignFunction f x ≠ negateSignFunction g x := by
      intro hneg
      exact h (Sign.neg_injective hneg)
    rw [ite_eq_right hneg, ite_eq_right h]

/-- Pulling both sign functions back along matrix transpose preserves Hamming distance. -/
@[simp] theorem hammingDistance_transpose {p q : ℕ} (f g : MatrixSpace p q → Sign) :
    hammingDistance (fun T : MatrixSpace q p => f T.transpose)
        (fun T : MatrixSpace q p => g T.transpose) =
      hammingDistance f g := by
  exact avg_comp_matrixTranspose (fun T => if f T = g T then 0 else 1)

/-- Negating a cross and a target function together preserves their distance. -/
theorem hammingDistance_neg_cross {p q : ℕ} (f : MatrixSpace p q → Sign)
    (G : Cross p q) :
    hammingDistance (negateSignFunction f) (fun T => (-G) T) =
      hammingDistance f (fun T => G T) := by
  rw [show (fun T => (-G) T) = negateSignFunction (fun T => G T) by
    funext T
    simp [negateSignFunction]]
  exact hammingDistance_negateSignFunction f (fun T => G T)

/-- Transposing a cross and a target function together preserves their distance. -/
theorem hammingDistance_transpose_cross {p q : ℕ} (f : MatrixSpace p q → Sign)
    (G : Cross p q) :
    hammingDistance (fun T : MatrixSpace q p => f T.transpose) (fun T => G.transpose T) =
      hammingDistance f (fun T => G T) := by
  simp

end
end Grassmann.BilinearForms
