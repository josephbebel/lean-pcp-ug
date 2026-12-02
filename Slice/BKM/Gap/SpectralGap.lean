import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Card

import Slice.BKM.Gap.Basic
import Slice.BKM.Gap.NormalizedContractionCore
import Probability.Average.Fubini

/-!
# The class-sum operator and the two-coordinate contraction lemma

Source: the notes *The BKM Balanced Multislice: Exact Extremizers, a Constant Spectral Gap, and
Robust Stability*, Sections 4-6.

This file formalizes the two ingredients behind the constant spectral gap (Theorem B):

* `disjointTranspositionOp` -- the central class-sum element
  `A_2 = E_{τ,σ disjoint}[(I-τ)(I-σ)]` of the group algebra of `S_N` (Section 4), realized
  concretely as an operator on `MultiSlice n → ℝ` via the coordinate-permutation action.
* `twoCoordContraction` -- the two-coordinate conditional-expectation operator `K_M` between the
  degenerate two-coordinate spaces `H_X^{(2)}(M)`, `H_Y^{(2)}(M)` (Section 5).

The Section 4 comparison of `T_n` with `A_2` is
`innerProd_walkOp_add_half_ge_disjointTranspositionOp` (in `Slice.BKM.Gap.MainTheorem`). The
Section 6 argument, which applies the contraction lemma along a junta filtration, ends in
`walkE_ge_sub_dirichlet` (in `Slice.BKM.Gap.TheoremBHalf`), and `Slice.BKM.Gap.DirichletForm`
restates that estimate in the normalized inner product. Theorem B itself is
`Slice.BKM.Gap.walkOp_ge_of_perp_degreeOne` in `Slice.BKM.Gap.MainTheorem`.

## Main definitions

* `coordAct`, `actOnFun` -- the coordinate-permutation action `Equiv.Perm (Fin (6n))` on
  `MultiSlice n` and on functions `MultiSlice n → ℝ`.
* `disjointTranspositionOp` -- the class-sum operator `A_2`.
* `PopMap`, `Token`, `twoCoordContraction` -- the residual pair-type population, its token model,
  and the conditional-expectation operator `K_M`.

## Main results

* `innerProd_disjointTranspositionOp_nonneg` -- `A_2` is positive semidefinite.
* `twoCoordContraction_norm_le` -- the two-coordinate contraction lemma of Section 5.
* `isBalancedPop_of_residual` -- the residual population stays near uniform (Section 6).
-/

noncomputable section

namespace Slice.BKM.Gap

open scoped BigOperators

/-! ## The coordinate-permutation action -/

/-- Permuting coordinates by a bijection preserves the cardinality of each color fiber: the
image of `{j : x j = a}` under `τ` is exactly `{i : x (τ⁻¹ i) = a}`. -/
lemma card_filter_eq_symm (n : ℕ) (τ : Equiv.Perm (Fin (6 * n))) (x : Fin (6 * n) → Fin 3)
    (a : Fin 3) :
    (Finset.univ.filter (fun i => x (τ.symm i) = a)).card
      = (Finset.univ.filter (fun j => x j = a)).card := by
  classical
  have himg : (Finset.univ.filter (fun i => x (τ.symm i) = a))
      = Finset.image τ (Finset.univ.filter (fun j => x j = a)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨τ.symm i, h, by simp⟩
    · rintro ⟨j, hj, rfl⟩
      simpa using hj
  rw [himg, Finset.card_image_of_injective _ τ.injective]

/-- **The coordinate-permutation action on `V_n`.**

Relabeling coordinates by a permutation `τ` of `Fin (6n)` sends a balanced word to a balanced
word, since it just permutes the fibers of each color. -/
def coordAct (n : ℕ) (τ : Equiv.Perm (Fin (6 * n))) (x : MultiSlice n) : MultiSlice n :=
  ⟨fun i => x.1 (τ.symm i), fun a => (card_filter_eq_symm n τ x.1 a).trans (x.2 a)⟩

/-- **The pullback action of `coordAct` on functions `V_n → ℝ`.** -/
def actOnFun (n : ℕ) (τ : Equiv.Perm (Fin (6 * n))) (h : MultiSlice n → ℝ) : MultiSlice n → ℝ :=
  fun x => h (coordAct n τ x)

/-- The mixed second difference `(I - τ)(I - σ)h`, written in the order used by the
paper's class-sum operator. -/
def mixedDifference (n : ℕ) (τ σ : Equiv.Perm (Fin (6 * n)))
    (h : MultiSlice n → ℝ) : MultiSlice n → ℝ :=
  h - actOnFun n τ h - actOnFun n σ h + actOnFun n τ (actOnFun n σ h)

/-- The coordinate action is a bijection of the balanced multislice. -/
def coordActAverageEquiv (n : ℕ) (τ : Equiv.Perm (Fin (6 * n))) :
    MultiSlice n ≃ MultiSlice n :=
  { toFun := coordAct n τ
    invFun := coordAct n τ.symm
    left_inv := by
      intro x
      apply Subtype.ext
      funext i
      simp [coordAct]
    right_inv := by
      intro x
      apply Subtype.ext
      funext i
      simp [coordAct] }

lemma coordAct_symm_apply (n : ℕ) (τ : Equiv.Perm (Fin (6 * n)))
    (x : MultiSlice n) :
    coordAct n τ.symm (coordAct n τ x) = x := by
  apply Subtype.ext
  funext i
  simp [coordAct]

lemma innerProd_sub_left (n : ℕ) (f g k : MultiSlice n → ℝ) :
    innerProd n (f - g) k = innerProd n f k - innerProd n g k := by
  unfold innerProd
  have hfun : (fun x : MultiSlice n => (f - g) x * k x) =
      (fun x => f x * k x - g x * k x) := by
    funext x
    dsimp
    ring
  rw [hfun, Probability.avg_sub]

lemma innerProd_sub_right (n : ℕ) (f g k : MultiSlice n → ℝ) :
    innerProd n f (g - k) = innerProd n f g - innerProd n f k := by
  unfold innerProd
  have hfun : (fun x : MultiSlice n => f x * (g - k) x) =
      (fun x => f x * g x - f x * k x) := by
    funext x
    dsimp
    ring
  rw [hfun, Probability.avg_sub]

lemma innerProd_add_right (n : ℕ) (f g k : MultiSlice n → ℝ) :
    innerProd n f (g + k) = innerProd n f g + innerProd n f k := by
  unfold innerProd
  have hfun : (fun x : MultiSlice n => f x * (g + k) x) =
      (fun x => f x * g x + f x * k x) := by
    funext x
    dsimp
    ring
  rw [hfun, Probability.avg_add]

lemma innerProd_act_left (n : ℕ) (τ : Equiv.Perm (Fin (6 * n)))
    (f g : MultiSlice n → ℝ) :
    innerProd n f (actOnFun n τ g) =
      innerProd n (actOnFun n τ.symm f) g := by
  unfold innerProd actOnFun
  let e := coordActAverageEquiv n τ
  have he := Probability.avg_equiv e
      (fun x : MultiSlice n => f (coordAct n τ.symm x) * g x)
  change Probability.avg (fun x : MultiSlice n =>
      f (coordAct n τ.symm (coordAct n τ x)) * g (coordAct n τ x)) =
    Probability.avg (fun x => f (coordAct n τ.symm x) * g x) at he
  simpa only [coordAct_symm_apply] using he

lemma innerProd_swap_selfadjoint (n : ℕ) (i j : Fin (6 * n))
    (f g : MultiSlice n → ℝ) :
    innerProd n f (actOnFun n (Equiv.swap i j) g) =
      innerProd n (actOnFun n (Equiv.swap i j) f) g := by
  have h := innerProd_act_left n (Equiv.swap i j) f g
  simpa [Equiv.swap_inv] using h

lemma actOnFun_add (n : ℕ) (τ : Equiv.Perm (Fin (6 * n)))
    (f g : MultiSlice n → ℝ) :
    actOnFun n τ (f + g) = actOnFun n τ f + actOnFun n τ g := by
  funext x
  rfl

lemma actOnFun_sub (n : ℕ) (τ : Equiv.Perm (Fin (6 * n)))
    (f g : MultiSlice n → ℝ) :
    actOnFun n τ (f - g) = actOnFun n τ f - actOnFun n τ g := by
  funext x
  rfl

/-- The first difference associated with a coordinate permutation. -/
def diffAct (n : ℕ) (τ : Equiv.Perm (Fin (6 * n)))
    (f : MultiSlice n → ℝ) : MultiSlice n → ℝ :=
  f - actOnFun n τ f

lemma diffAct_add (n : ℕ) (τ : Equiv.Perm (Fin (6 * n)))
    (f g : MultiSlice n → ℝ) :
    diffAct n τ (f + g) = diffAct n τ f + diffAct n τ g := by
  unfold diffAct
  rw [actOnFun_add]
  funext x
  dsimp
  ring

lemma diffAct_comm (n : ℕ) (τ σ : Equiv.Perm (Fin (6 * n)))
    (hcomm : ∀ f : MultiSlice n → ℝ,
      actOnFun n τ (actOnFun n σ f) =
        actOnFun n σ (actOnFun n τ f))
    (f : MultiSlice n → ℝ) :
    diffAct n τ (diffAct n σ f) = diffAct n σ (diffAct n τ f) := by
  unfold diffAct
  rw [actOnFun_sub, actOnFun_sub, hcomm]
  funext x
  dsimp
  ring

lemma diffAct_square (n : ℕ) (τ : Equiv.Perm (Fin (6 * n)))
    (hinv : ∀ f : MultiSlice n → ℝ,
      actOnFun n τ (actOnFun n τ f) = f)
    (f : MultiSlice n → ℝ) :
    diffAct n τ (diffAct n τ f) = diffAct n τ f + diffAct n τ f := by
  unfold diffAct
  rw [actOnFun_sub, hinv]
  funext x
  dsimp
  ring

lemma diffAct_selfadjoint (n : ℕ) (i j : Fin (6 * n))
    (f g : MultiSlice n → ℝ) :
    innerProd n (diffAct n (Equiv.swap i j) f) g =
      innerProd n f (diffAct n (Equiv.swap i j) g) := by
  unfold diffAct
  rw [innerProd_sub_left, innerProd_sub_right, innerProd_swap_selfadjoint]

lemma mixedDifference_eq_diffAct (n : ℕ) (τ σ : Equiv.Perm (Fin (6 * n)))
    (f : MultiSlice n → ℝ) :
    mixedDifference n τ σ f = diffAct n τ (diffAct n σ f) := by
  unfold mixedDifference diffAct
  rw [actOnFun_sub]
  funext x
  dsimp
  ring

lemma mixedDifference_comm_square (n : ℕ) (τ σ : Equiv.Perm (Fin (6 * n)))
    (hinvτ : ∀ f : MultiSlice n → ℝ,
      actOnFun n τ (actOnFun n τ f) = f)
    (hinvσ : ∀ f : MultiSlice n → ℝ,
      actOnFun n σ (actOnFun n σ f) = f)
    (hcomm : ∀ f : MultiSlice n → ℝ,
      actOnFun n τ (actOnFun n σ f) =
        actOnFun n σ (actOnFun n τ f))
    (f : MultiSlice n → ℝ) :
    diffAct n τ (diffAct n σ
      (diffAct n τ (diffAct n σ f))) =
      (diffAct n τ (diffAct n σ f) +
        diffAct n τ (diffAct n σ f)) +
      (diffAct n τ (diffAct n σ f) +
        diffAct n τ (diffAct n σ f)) := by
  calc
    diffAct n τ (diffAct n σ
        (diffAct n τ (diffAct n σ f))) =
        diffAct n τ (diffAct n τ
          (diffAct n σ (diffAct n σ f))) := by
            congr 1
            exact diffAct_comm n σ τ (hcomm := by
              intro g
              exact (hcomm g).symm) (diffAct n σ f)
    _ = diffAct n τ (diffAct n τ
          (diffAct n σ f + diffAct n σ f)) := by
            rw [diffAct_square n σ hinvσ]
    _ = diffAct n τ (diffAct n τ (diffAct n σ f)) +
          diffAct n τ (diffAct n τ (diffAct n σ f)) := by
            rw [diffAct_add, diffAct_add]
    _ = (diffAct n τ (diffAct n σ f) +
          diffAct n τ (diffAct n σ f)) +
        (diffAct n τ (diffAct n σ f) +
          diffAct n τ (diffAct n σ f)) := by
            rw [diffAct_square n τ hinvτ]

lemma mixedDifference_selfadjoint (n : ℕ) (i j k l : Fin (6 * n))
    (hcomm : ∀ f : MultiSlice n → ℝ,
      actOnFun n (Equiv.swap i j) (actOnFun n (Equiv.swap k l) f) =
        actOnFun n (Equiv.swap k l) (actOnFun n (Equiv.swap i j) f))
    (f g : MultiSlice n → ℝ) :
    innerProd n
        (diffAct n (Equiv.swap i j)
          (diffAct n (Equiv.swap k l) f)) g =
      innerProd n f
        (diffAct n (Equiv.swap i j)
          (diffAct n (Equiv.swap k l) g)) := by
  calc
    innerProd n
        (diffAct n (Equiv.swap i j)
          (diffAct n (Equiv.swap k l) f)) g =
        innerProd n (diffAct n (Equiv.swap k l) f)
          (diffAct n (Equiv.swap i j) g) :=
      diffAct_selfadjoint n i j _ _
    _ = innerProd n f
        (diffAct n (Equiv.swap k l)
          (diffAct n (Equiv.swap i j) g)) :=
      diffAct_selfadjoint n k l _ _
    _ = innerProd n f
        (diffAct n (Equiv.swap i j)
          (diffAct n (Equiv.swap k l) g)) := by
      rw [diffAct_comm n (Equiv.swap k l) (Equiv.swap i j)
        (hcomm := by
          intro q
          exact (hcomm q).symm)]

lemma innerProd_diffAct_pair_eq_quarter (n : ℕ) (i j k l : Fin (6 * n))
    (hinvτ : ∀ f : MultiSlice n → ℝ,
      actOnFun n (Equiv.swap i j) (actOnFun n (Equiv.swap i j) f) = f)
    (hinvσ : ∀ f : MultiSlice n → ℝ,
      actOnFun n (Equiv.swap k l) (actOnFun n (Equiv.swap k l) f) = f)
    (hcomm : ∀ f : MultiSlice n → ℝ,
      actOnFun n (Equiv.swap i j) (actOnFun n (Equiv.swap k l) f) =
        actOnFun n (Equiv.swap k l) (actOnFun n (Equiv.swap i j) f))
    (h : MultiSlice n → ℝ) :
    innerProd n h
        (diffAct n (Equiv.swap i j)
          (diffAct n (Equiv.swap k l) h)) =
      (1 / 4 : ℝ) * innerProd n
        (diffAct n (Equiv.swap i j)
          (diffAct n (Equiv.swap k l) h))
        (diffAct n (Equiv.swap i j)
          (diffAct n (Equiv.swap k l) h)) := by
  let D : (MultiSlice n → ℝ) → (MultiSlice n → ℝ) :=
    fun f => diffAct n (Equiv.swap i j)
      (diffAct n (Equiv.swap k l) f)
  have hDsq := mixedDifference_comm_square n (Equiv.swap i j) (Equiv.swap k l)
    hinvτ hinvσ hcomm h
  have hDinner :
      innerProd n h (D (D h)) = 4 * innerProd n h (D h) := by
    change innerProd n h
        (diffAct n (Equiv.swap i j)
          (diffAct n (Equiv.swap k l)
            (diffAct n (Equiv.swap i j)
              (diffAct n (Equiv.swap k l) h)))) =
      4 * innerProd n h (D h)
    rw [hDsq]
    repeat rw [innerProd_add_right]
    ring
  have hDself :
      innerProd n (D h) (D h) = innerProd n h (D (D h)) := by
    simpa [D] using mixedDifference_selfadjoint n i j k l hcomm h (D h)
  change innerProd n h (D h) = (1 / 4 : ℝ) * innerProd n (D h) (D h)
  calc
    innerProd n h (D h) =
        (1 / 4 : ℝ) * (4 * innerProd n h (D h)) := by ring
    _ = (1 / 4 : ℝ) * innerProd n h (D (D h)) := by rw [hDinner]
    _ = (1 / 4 : ℝ) * innerProd n (D h) (D h) := by rw [hDself]

lemma coordAct_disjoint_swap_comm_spectral (n : ℕ) (x : MultiSlice n)
    (i j k l : Fin (6 * n))
    (_hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (_hkl : k ≠ l) :
    coordAct n (Equiv.swap i j)
        (coordAct n (Equiv.swap k l) x) =
      coordAct n (Equiv.swap k l)
        (coordAct n (Equiv.swap i j) x) := by
  apply Subtype.ext
  funext q
  change x.1 ((Equiv.swap k l) ((Equiv.swap i j) q)) =
    x.1 ((Equiv.swap i j) ((Equiv.swap k l) q))
  have hperm : (Equiv.swap k l) ((Equiv.swap i j) q) =
      (Equiv.swap i j) ((Equiv.swap k l) q) := by
    by_cases hqi : q = i
    · subst q
      rw [Equiv.swap_apply_left i j,
        Equiv.swap_apply_of_ne_of_ne hjk hjl,
        Equiv.swap_apply_of_ne_of_ne hik hil,
        Equiv.swap_apply_left i j]
    · by_cases hqj : q = j
      · subst q
        rw [Equiv.swap_apply_right i j,
          Equiv.swap_apply_of_ne_of_ne hik hil,
          Equiv.swap_apply_of_ne_of_ne hjk hjl,
          Equiv.swap_apply_right i j]
      · by_cases hqk : q = k
        · subst q
          rw [Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
            Equiv.swap_apply_left k l,
            Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm]
        · by_cases hql : q = l
          · subst q
            rw [Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm,
              Equiv.swap_apply_right k l,
              Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
          · rw [Equiv.swap_apply_of_ne_of_ne hqi hqj,
              Equiv.swap_apply_of_ne_of_ne hqk hql,
              Equiv.swap_apply_of_ne_of_ne hqi hqj]
  rw [hperm]

lemma actOnFun_disjoint_comm (n : ℕ) (i j k l : Fin (6 * n))
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (f : MultiSlice n → ℝ) :
    actOnFun n (Equiv.swap i j) (actOnFun n (Equiv.swap k l) f) =
      actOnFun n (Equiv.swap k l) (actOnFun n (Equiv.swap i j) f) := by
  funext x
  change f (coordAct n (Equiv.swap k l)
      (coordAct n (Equiv.swap i j) x)) =
    f (coordAct n (Equiv.swap i j)
      (coordAct n (Equiv.swap k l) x))
  exact congrArg f (coordAct_disjoint_swap_comm_spectral n x i j k l
    hij hik hil hjk hjl hkl).symm

lemma actOnFun_swap_involutive (n : ℕ) (i j : Fin (6 * n))
    (f : MultiSlice n → ℝ) :
    actOnFun n (Equiv.swap i j)
      (actOnFun n (Equiv.swap i j) f) = f := by
  funext x
  change f (coordAct n (Equiv.swap i j)
      (coordAct n (Equiv.swap i j) x)) = f x
  have hcoord := congrArg f
    (coordAct_symm_apply n (Equiv.swap i j) x)
  simpa [Equiv.swap_inv] using hcoord

lemma avg_avg_comm_any
    {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    Probability.avg (fun a : α => Probability.avg (fun b : β => f a b)) =
      Probability.avg (fun b : β => Probability.avg (fun a : α => f a b)) := by
  classical
  by_cases hα : Nonempty α
  · let _ : Nonempty α := hα
    by_cases hβ : Nonempty β
    · let _ : Nonempty β := hβ
      exact Probability.avg_avg_comm f
    · let _ : IsEmpty β := not_nonempty_iff.mp hβ
      simp [Probability.avg]
  · let _ : IsEmpty α := not_nonempty_iff.mp hα
    simp [Probability.avg]


/-! ## Section 4: the class-sum operator `A_2` -/

/-- **An ordered pair of disjoint transpositions of `Fin N`**, recorded as the four moved
points together with pairwise-distinctness witnesses. Realizes `(τ, σ)` uniformly random ordered
disjoint transpositions as a `Fintype`. -/
def DisjointTransPair (N : ℕ) : Type :=
  { p : Fin N × Fin N × Fin N × Fin N //
      p.1 ≠ p.2.1 ∧ p.2.2.1 ≠ p.2.2.2 ∧
      p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧ p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 }

instance instFintypeDisjointTransPair {N : ℕ} : Fintype (DisjointTransPair N) := by
  classical
  exact Subtype.fintype _

/-- **`A_2 = E_{τ,σ disjoint}[(I-τ)(I-σ)]`**, the central class-sum operator of Section 4,
realized as an operator on `MultiSlice n → ℝ` via the coordinate-permutation action: the average,
over uniformly random ordered pairs of disjoint transpositions `(τ,σ)` of `Fin (6n)`, of
`h - τ·h - σ·h + τ·(σ·h)` (pointwise). -/
def disjointTranspositionOp (n : ℕ) (h : MultiSlice n → ℝ) (x : MultiSlice n) : ℝ :=
  Probability.avg (fun p : DisjointTransPair (6 * n) =>
    let τ := Equiv.swap p.1.1 p.1.2.1
    let σ := Equiv.swap p.1.2.2.1 p.1.2.2.2
    mixedDifference n τ σ h x)

lemma mixedDifference_pair_energy (n : ℕ) (p : DisjointTransPair (6 * n))
    (h : MultiSlice n → ℝ) :
    innerProd n h
        (mixedDifference n
          (Equiv.swap p.1.1 p.1.2.1)
          (Equiv.swap p.1.2.2.1 p.1.2.2.2) h) =
      (1 / 4 : ℝ) * innerProd n
        (mixedDifference n
          (Equiv.swap p.1.1 p.1.2.1)
          (Equiv.swap p.1.2.2.1 p.1.2.2.2) h)
        (mixedDifference n
          (Equiv.swap p.1.1 p.1.2.1)
          (Equiv.swap p.1.2.2.1 p.1.2.2.2) h) := by
  rcases p.property with ⟨hij, hkl, hik, hil, hjk, hjl⟩
  rw [mixedDifference_eq_diffAct]
  apply innerProd_diffAct_pair_eq_quarter
    (hinvτ := fun f => actOnFun_swap_involutive n p.1.1 p.1.2.1 f)
    (hinvσ := fun f => actOnFun_swap_involutive n p.1.2.2.1 p.1.2.2.2 f)
    (hcomm := fun f => actOnFun_disjoint_comm n
      p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2
      hij hik hil hjk hjl hkl f)

/-- The paper's fixed-pair energy identity, averaged over the class sum:
`D₂(h) = 4 ⟨h, A₂ h⟩`.  The two finite averages are kept explicit so the statement can be
used directly in later positivity or comparison arguments. -/
lemma innerProd_disjointTranspositionOp_eq_quarter_avg_sq (n : ℕ)
    (h : MultiSlice n → ℝ) :
    innerProd n h (disjointTranspositionOp n h) =
      (1 / 4 : ℝ) * Probability.avg (fun p : DisjointTransPair (6 * n) =>
        Probability.avg (fun x : MultiSlice n =>
          (mixedDifference n
            (Equiv.swap p.1.1 p.1.2.1)
            (Equiv.swap p.1.2.2.1 p.1.2.2.2) h x) ^ 2)) := by
  classical
  unfold innerProd disjointTranspositionOp
  have hpoint :
      (fun x : MultiSlice n =>
        h x * Probability.avg (fun p : DisjointTransPair (6 * n) =>
          mixedDifference n
            (Equiv.swap p.1.1 p.1.2.1)
            (Equiv.swap p.1.2.2.1 p.1.2.2.2) h x)) =
      (fun x : MultiSlice n =>
        Probability.avg (fun p : DisjointTransPair (6 * n) =>
          h x * mixedDifference n
            (Equiv.swap p.1.1 p.1.2.1)
            (Equiv.swap p.1.2.2.1 p.1.2.2.2) h x)) := by
    funext x
    rw [Probability.avg_mul_left]
  rw [hpoint, avg_avg_comm_any]
  calc
    Probability.avg (fun p : DisjointTransPair (6 * n) =>
        Probability.avg (fun x : MultiSlice n =>
          h x * mixedDifference n
            (Equiv.swap p.1.1 p.1.2.1)
            (Equiv.swap p.1.2.2.1 p.1.2.2.2) h x)) =
        Probability.avg (fun p : DisjointTransPair (6 * n) =>
          innerProd n h
            (mixedDifference n
              (Equiv.swap p.1.1 p.1.2.1)
              (Equiv.swap p.1.2.2.1 p.1.2.2.2) h)) := by
            apply Probability.avg_eq_of_const
            intro p
            rfl
    _ = Probability.avg (fun p : DisjointTransPair (6 * n) =>
          (1 / 4 : ℝ) * innerProd n
            (mixedDifference n
              (Equiv.swap p.1.1 p.1.2.1)
              (Equiv.swap p.1.2.2.1 p.1.2.2.2) h)
            (mixedDifference n
              (Equiv.swap p.1.1 p.1.2.1)
              (Equiv.swap p.1.2.2.1 p.1.2.2.2) h)) := by
            apply Probability.avg_eq_of_const
            intro p
            exact mixedDifference_pair_energy n p h
    _ = (1 / 4 : ℝ) * Probability.avg (fun p : DisjointTransPair (6 * n) =>
          innerProd n
            (mixedDifference n
              (Equiv.swap p.1.1 p.1.2.1)
              (Equiv.swap p.1.2.2.1 p.1.2.2.2) h)
            (mixedDifference n
              (Equiv.swap p.1.1 p.1.2.1)
              (Equiv.swap p.1.2.2.1 p.1.2.2.2) h)) := by
            rw [Probability.avg_mul_left]
    _ = (1 / 4 : ℝ) * Probability.avg (fun p : DisjointTransPair (6 * n) =>
          Probability.avg (fun x : MultiSlice n =>
            (mixedDifference n
              (Equiv.swap p.1.1 p.1.2.1)
              (Equiv.swap p.1.2.2.1 p.1.2.2.2) h x) ^ 2)) := by
            congr 1
            apply Probability.avg_eq_of_const
            intro p
            unfold innerProd
            apply Probability.avg_eq_of_const
            intro x
            ring

/-- The concrete class-sum operator is positive semidefinite. -/
theorem innerProd_disjointTranspositionOp_nonneg (n : ℕ) (h : MultiSlice n → ℝ) :
    0 ≤ innerProd n h (disjointTranspositionOp n h) := by
  rw [innerProd_disjointTranspositionOp_eq_quarter_avg_sq]
  apply mul_nonneg (by norm_num)
  unfold Probability.avg
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro p hp
    apply div_nonneg
    · exact Finset.sum_nonneg (fun x _ => sq_nonneg _)
    · exact Nat.cast_nonneg _
  · exact Nat.cast_nonneg _

/-! ## Section 5: the two-coordinate contraction lemma -/

/-- **A residual population of off-diagonal color-pair types.** `M a b` records the number of
remaining tokens of ordered type `(a,b)`; only `a ≠ b` entries matter (the paper's `M` has no
diagonal mass). -/
def PopMap : Type := Fin 3 → Fin 3 → ℕ

/-- **The total off-diagonal mass** `m = Σ_{a≠b} M a b`. -/
def totalMass (M : PopMap) : ℕ :=
  ∑ a : Fin 3, ∑ b : Fin 3, if a = b then 0 else M a b

/-- The row mass `∑_{b ≠ a} M a b` of the off-diagonal residual population. -/
def rowMass (M : PopMap) (a : Fin 3) : ℕ :=
  ∑ b : Fin 3, if a = b then 0 else M a b

/-- The column mass `∑_{a ≠ b} M a b` of the off-diagonal residual population. -/
def columnMass (M : PopMap) (b : Fin 3) : ℕ :=
  ∑ a : Fin 3, if a = b then 0 else M a b

lemma totalMass_eq_sum_rowMass (M : PopMap) :
    totalMass M = ∑ a : Fin 3, rowMass M a := by
  rfl

lemma totalMass_eq_sum_columnMass (M : PopMap) :
    totalMass M = ∑ b : Fin 3, columnMass M b := by
  unfold totalMass columnMass
  rw [Finset.sum_comm]

/-- **A single token**: an individual member of the population, tagged by its ordered color pair
`(a,b)` and an index within that pair's `M a b` copies. Drawing two distinct tokens without
replacement models the paper's two-draw law; the off-diagonal restriction is imposed when forming
`tokenPairs`, matching the paper's residual population. -/
def Token (M : PopMap) : Type := Σ a : Fin 3, Σ b : Fin 3, Fin (M a b)

instance instFintypeToken {M : PopMap} : Fintype (Token M) := by
  haveI hb : ∀ a : Fin 3, Fintype (Σ b : Fin 3, Fin (M a b)) := fun a => by infer_instance
  exact Sigma.instFintype

instance instDecidableEqToken {M : PopMap} : DecidableEq (Token M) := by
  haveI hb : ∀ a : Fin 3, DecidableEq (Σ b : Fin 3, Fin (M a b)) := fun a => by infer_instance
  exact instDecidableEqSigma

/-- The first (`X`) color of a token. -/
def xColor {M : PopMap} (t : Token M) : Fin 3 := t.1

/-- The second (`Y`) color of a token. -/
def yColor {M : PopMap} (t : Token M) : Fin 3 := t.2.1

/-- **Ordered pairs of distinct off-diagonal tokens**: drawing two tokens without replacement
from the paper's residual population. Diagonal color-pairs are excluded before the draw. -/
def tokenPairs (M : PopMap) : Finset (Token M × Token M) := by
  exact Finset.univ.filter (fun p =>
    p.1 ≠ p.2 ∧ xColor p.1 ≠ yColor p.1 ∧ xColor p.2 ≠ yColor p.2)

/-- **The joint law of `(X,Y) = ((A_1,A_2),(B_1,B_2))`**, as an unnormalized weight: the number
of ordered token-pairs realizing the given color quadruple. -/
def jointWeight (M : PopMap) (a1 a2 b1 b2 : Fin 3) : ℕ := by
  exact ((tokenPairs M).filter
    (fun p => xColor p.1 = a1 ∧ xColor p.2 = a2 ∧ yColor p.1 = b1 ∧ yColor p.2 = b2)).card

/-- **The `X`-marginal weight** `w_X(a1,a2) = Σ_{b1,b2} jointWeight(a1,a2,b1,b2)`. -/
def pairWeightX (M : PopMap) (a1 a2 : Fin 3) : ℕ :=
  ∑ b1 : Fin 3, ∑ b2 : Fin 3, jointWeight M a1 a2 b1 b2

/-- **The `Y`-marginal weight** `w_Y(b1,b2) = Σ_{a1,a2} jointWeight(a1,a2,b1,b2)`. -/
def pairWeightY (M : PopMap) (b1 b2 : Fin 3) : ℕ :=
  ∑ a1 : Fin 3, ∑ a2 : Fin 3, jointWeight M a1 a2 b1 b2

/-- `pairWeightX M a1 a2` counts the token pairs whose `xColor`s are `(a1, a2)`. -/
lemma pairWeightX_eq_card_filter_x (M : PopMap) (a1 a2 : Fin 3) :
    pairWeightX M a1 a2 =
      ((tokenPairs M).filter (fun p => xColor p.1 = a1 ∧ xColor p.2 = a2)).card := by
  classical
  unfold pairWeightX jointWeight
  let F : Fin 3 × Fin 3 → ℕ := fun b =>
    ((tokenPairs M).filter
      (fun p => xColor p.1 = a1 ∧ xColor p.2 = a2 ∧
        yColor p.1 = b.1 ∧ yColor p.2 = b.2)).card
  have hprod : (∑ b : Fin 3 × Fin 3, F b) = ∑ b1 : Fin 3, ∑ b2 : Fin 3, F (b1, b2) := by
    rw [Fintype.sum_prod_type]
  rw [← hprod]
  unfold F
  rw [Finset.card_eq_sum_card_fiberwise
    (s := (tokenPairs M).filter (fun p => xColor p.1 = a1 ∧ xColor p.2 = a2))
    (f := fun p : Token M × Token M => (yColor p.1, yColor p.2))
    (t := (Finset.univ : Finset (Fin 3 × Fin 3)))
    (fun p _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro b _
  rcases b with ⟨b1, b2⟩
  apply congrArg Finset.card
  ext p
  simp [and_assoc]

/-- `pairWeightY M b1 b2` counts the token pairs whose `yColor`s are `(b1, b2)`. -/
lemma pairWeightY_eq_card_filter_y (M : PopMap) (b1 b2 : Fin 3) :
    pairWeightY M b1 b2 =
      ((tokenPairs M).filter (fun p => yColor p.1 = b1 ∧ yColor p.2 = b2)).card := by
  classical
  unfold pairWeightY jointWeight
  let F : Fin 3 × Fin 3 → ℕ := fun a =>
    ((tokenPairs M).filter
      (fun p => xColor p.1 = a.1 ∧ xColor p.2 = a.2 ∧
        yColor p.1 = b1 ∧ yColor p.2 = b2)).card
  have hprod : (∑ a : Fin 3 × Fin 3, F a) = ∑ a1 : Fin 3, ∑ a2 : Fin 3, F (a1, a2) := by
    rw [Fintype.sum_prod_type]
  rw [← hprod]
  unfold F
  rw [Finset.card_eq_sum_card_fiberwise
    (s := (tokenPairs M).filter (fun p => yColor p.1 = b1 ∧ yColor p.2 = b2))
    (f := fun p : Token M × Token M => (xColor p.1, xColor p.2))
    (t := (Finset.univ : Finset (Fin 3 × Fin 3)))
    (fun p _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro a _
  rcases a with ⟨a1, a2⟩
  apply congrArg Finset.card
  ext p
  simp [and_assoc, and_left_comm, and_comm]

/-- **`H_X^{(2)}(M)`, as a predicate**: `F(X_1,X_2)` with vanishing `X_1`- and `X_2`-conditional
weighted averages. (The `X_1`-average at a fixed value `a1` is `Σ_{a2} w_X(a1,a2) F(a1,a2)`,
proportional to the true conditional expectation `E[F | X_1 = a1]` whenever `a1` has positive
mass, and automatically `0` -- harmlessly -- when it does not.) -/
def isDegenerateX (M : PopMap) (F : Fin 3 × Fin 3 → ℝ) : Prop :=
  (∀ a1 : Fin 3, ∑ a2 : Fin 3, (pairWeightX M a1 a2 : ℝ) * F (a1, a2) = 0) ∧
  (∀ a2 : Fin 3, ∑ a1 : Fin 3, (pairWeightX M a1 a2 : ℝ) * F (a1, a2) = 0)

/-- **`H_Y^{(2)}(M)`, as a predicate**: the analogous degeneracy condition for `G(Y_1,Y_2)`. -/
def isDegenerateY (M : PopMap) (G : Fin 3 × Fin 3 → ℝ) : Prop :=
  (∀ b1 : Fin 3, ∑ b2 : Fin 3, (pairWeightY M b1 b2 : ℝ) * G (b1, b2) = 0) ∧
  (∀ b2 : Fin 3, ∑ b1 : Fin 3, (pairWeightY M b1 b2 : ℝ) * G (b1, b2) = 0)

/-- **`K_M`, the two-coordinate conditional-expectation operator.**

`K_M G (X) = E[G(Y) | X]`, computed as the `jointWeight`-weighted average of `G` over the `Y`
quadrant conditioned on `X`, and set to `0` at `X`-values of zero mass. -/
def twoCoordContraction (M : PopMap) (G : Fin 3 × Fin 3 → ℝ) : Fin 3 × Fin 3 → ℝ :=
  fun p =>
    let denom : ℝ := (pairWeightX M p.1 p.2 : ℝ)
    if denom = 0 then 0
    else (∑ b1 : Fin 3, ∑ b2 : Fin 3, (jointWeight M p.1 p.2 b1 b2 : ℝ) * G (b1, b2)) / denom

/-- **A weighted `L^2` norm-squared** on `Fin 3 × Fin 3 → ℝ`, used to state the operator-norm
bound on `K_M`. -/
def weightedNormSq (w : Fin 3 → Fin 3 → ℕ) (F : Fin 3 × Fin 3 → ℝ) : ℝ :=
  ∑ a1 : Fin 3, ∑ a2 : Fin 3, (w a1 a2 : ℝ) * (F (a1, a2)) ^ 2

/-- **`M` is within `ε` of the uniform (balanced) population** in each off-diagonal cell. -/
def isBalancedPop (M : PopMap) (ε : ℝ) : Prop :=
  ∀ a b : Fin 3, a ≠ b → |((M a b : ℝ) / (totalMass M : ℝ)) - 1 / 6| ≤ ε

lemma cell_pos_of_isBalancedPop (M : PopMap) (ε : ℝ)
    (hε : ε < 1 / 6) (hm : 12 ≤ totalMass M)
    (hbal : isBalancedPop M ε) (a b : Fin 3) (hab : a ≠ b) :
    0 < (M a b : ℝ) := by
  have hmNat : 0 < totalMass M := by omega
  have hmR : 0 < (totalMass M : ℝ) := by exact_mod_cast hmNat
  have hlow : 1 / 6 - ε ≤ (M a b : ℝ) / (totalMass M : ℝ) := by
    linarith [(abs_le.mp (hbal a b hab)).1]
  have hratio : 0 < (M a b : ℝ) / (totalMass M : ℝ) := by
    linarith
  rcases (div_pos_iff.mp hratio) with h | h
  · exact h.1
  · linarith

lemma cell_nat_pos_of_isBalancedPop (M : PopMap) (ε : ℝ)
    (hε : ε < 1 / 6) (hm : 12 ≤ totalMass M)
    (hbal : isBalancedPop M ε) (a b : Fin 3) (hab : a ≠ b) :
    0 < M a b := by
  exact_mod_cast cell_pos_of_isBalancedPop M ε hε hm hbal a b hab

lemma rowMass_ge_two_of_isBalancedPop (M : PopMap) (ε : ℝ)
    (hε : ε < 1 / 6) (hm : 12 ≤ totalMass M)
    (hbal : isBalancedPop M ε) (a : Fin 3) :
    2 ≤ rowMass M a := by
  have h01 : 0 < M (0 : Fin 3) 1 :=
    cell_nat_pos_of_isBalancedPop M ε hε hm hbal 0 1 (by decide)
  have h02 : 0 < M (0 : Fin 3) 2 :=
    cell_nat_pos_of_isBalancedPop M ε hε hm hbal 0 2 (by decide)
  have h10 : 0 < M (1 : Fin 3) 0 :=
    cell_nat_pos_of_isBalancedPop M ε hε hm hbal 1 0 (by decide)
  have h12 : 0 < M (1 : Fin 3) 2 :=
    cell_nat_pos_of_isBalancedPop M ε hε hm hbal 1 2 (by decide)
  have h20 : 0 < M (2 : Fin 3) 0 :=
    cell_nat_pos_of_isBalancedPop M ε hε hm hbal 2 0 (by decide)
  have h21 : 0 < M (2 : Fin 3) 1 :=
    cell_nat_pos_of_isBalancedPop M ε hε hm hbal 2 1 (by decide)
  unfold rowMass
  rw [Fin.sum_univ_three]
  fin_cases a <;> simp <;> omega

lemma columnMass_ge_two_of_isBalancedPop (M : PopMap) (ε : ℝ)
    (hε : ε < 1 / 6) (hm : 12 ≤ totalMass M)
    (hbal : isBalancedPop M ε) (b : Fin 3) :
    2 ≤ columnMass M b := by
  have h01 : 0 < M (0 : Fin 3) 1 :=
    cell_nat_pos_of_isBalancedPop M ε hε hm hbal 0 1 (by decide)
  have h02 : 0 < M (0 : Fin 3) 2 :=
    cell_nat_pos_of_isBalancedPop M ε hε hm hbal 0 2 (by decide)
  have h10 : 0 < M (1 : Fin 3) 0 :=
    cell_nat_pos_of_isBalancedPop M ε hε hm hbal 1 0 (by decide)
  have h12 : 0 < M (1 : Fin 3) 2 :=
    cell_nat_pos_of_isBalancedPop M ε hε hm hbal 1 2 (by decide)
  have h20 : 0 < M (2 : Fin 3) 0 :=
    cell_nat_pos_of_isBalancedPop M ε hε hm hbal 2 0 (by decide)
  have h21 : 0 < M (2 : Fin 3) 1 :=
    cell_nat_pos_of_isBalancedPop M ε hε hm hbal 2 1 (by decide)
  unfold columnMass
  rw [Fin.sum_univ_three]
  fin_cases b <;> simp <;> omega

lemma rowMass_close_to_third (M : PopMap) (ε : ℝ)
    (hbal : isBalancedPop M ε) (a : Fin 3) :
    |(rowMass M a : ℝ) / (totalMass M : ℝ) - 1 / 3| ≤ 2 * ε := by
  have hclose (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) :
      |((M a b : ℝ) / (totalMass M : ℝ) - 1 / 6) +
        ((M a c : ℝ) / (totalMass M : ℝ) - 1 / 6)| ≤ 2 * ε := by
    calc
      |((M a b : ℝ) / (totalMass M : ℝ) - 1 / 6) +
          ((M a c : ℝ) / (totalMass M : ℝ) - 1 / 6)| ≤
          |(M a b : ℝ) / (totalMass M : ℝ) - 1 / 6| +
            |(M a c : ℝ) / (totalMass M : ℝ) - 1 / 6| := abs_add_le _ _
      _ ≤ 2 * ε := by
        linarith [hbal a b hab, hbal a c hac]
  have hrow0 := hclose (0 : Fin 3) 1 2 (by decide) (by decide)
  have hrow1 := hclose (1 : Fin 3) 0 2 (by decide) (by decide)
  have hrow2 := hclose (2 : Fin 3) 0 1 (by decide) (by decide)
  fin_cases a
  · convert hrow0 using 1; simp [rowMass, Fin.sum_univ_three]; ring_nf
  · convert hrow1 using 1; simp [rowMass, Fin.sum_univ_three]; ring_nf
  · convert hrow2 using 1; simp [rowMass, Fin.sum_univ_three]; ring_nf

lemma columnMass_close_to_third (M : PopMap) (ε : ℝ)
    (hbal : isBalancedPop M ε) (b : Fin 3) :
    |(columnMass M b : ℝ) / (totalMass M : ℝ) - 1 / 3| ≤ 2 * ε := by
  have hclose (a c b : Fin 3) (hab : a ≠ b) (hcb : c ≠ b) :
      |((M a b : ℝ) / (totalMass M : ℝ) - 1 / 6) +
        ((M c b : ℝ) / (totalMass M : ℝ) - 1 / 6)| ≤ 2 * ε := by
    calc
      |((M a b : ℝ) / (totalMass M : ℝ) - 1 / 6) +
          ((M c b : ℝ) / (totalMass M : ℝ) - 1 / 6)| ≤
          |(M a b : ℝ) / (totalMass M : ℝ) - 1 / 6| +
            |(M c b : ℝ) / (totalMass M : ℝ) - 1 / 6| := abs_add_le _ _
      _ ≤ 2 * ε := by
        linarith [hbal a b hab, hbal c b hcb]
  have hcol0 := hclose (1 : Fin 3) 2 0 (by decide) (by decide)
  have hcol1 := hclose (0 : Fin 3) 2 1 (by decide) (by decide)
  have hcol2 := hclose (0 : Fin 3) 1 2 (by decide) (by decide)
  fin_cases b
  · convert hcol0 using 1; simp [columnMass, Fin.sum_univ_three]; ring_nf
  · convert hcol1 using 1; simp [columnMass, Fin.sum_univ_three]; ring_nf
  · convert hcol2 using 1; simp [columnMass, Fin.sum_univ_three]; ring_nf

/-! ## The exactly balanced two-coordinate calculation

The following finite identities carry out the Section 5 calculation at the exactly balanced
population `balancedPop q`, ending in `balanced_two_coord_contraction_norm_le`.  The general
lemma `twoCoordContraction_norm_le` uses the normalized version of this calculation in
`Slice.BKM.Gap.NormalizedContractionCore` together with a continuity argument. -/

/-- The exactly balanced population: `q` tokens of each off-diagonal type `(a, b)`, `a ≠ b`. -/
def balancedPop (q : ℕ) : PopMap := fun a b => if a = b then 0 else q

lemma balancedSigma_card (q : ℕ) (a : Fin 3) :
    Fintype.card (Σ b : Fin 3, Fin (balancedPop q a b)) = 2 * q := by
  have h0 : Fintype.card (Σ b : Fin 3,
      Fin (balancedPop q (0 : Fin 3) b)) = 2 * q := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    rw [Fin.sum_univ_three]
    simp [balancedPop]
    omega
  have h1 : Fintype.card (Σ b : Fin 3,
      Fin (balancedPop q (1 : Fin 3) b)) = 2 * q := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    rw [Fin.sum_univ_three]
    simp [balancedPop]
    omega
  have h2 : Fintype.card (Σ b : Fin 3,
      Fin (balancedPop q (2 : Fin 3) b)) = 2 * q := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    rw [Fin.sum_univ_three]
    simp [balancedPop]
    omega
  fin_cases a
  · exact h0
  · exact h1
  · exact h2

/-- In the balanced population, the tokens with first color `a` are in bijection with
`Σ b, Fin (balancedPop q a b)`. -/
def balancedTokenFiberEquiv (q : ℕ) (a : Fin 3) :
    (Σ b : Fin 3, Fin ((balancedPop q) a b)) ≃
      {t : Token (balancedPop q) // xColor t = a} :=
  { toFun := fun z => ⟨⟨a, z⟩, rfl⟩
    invFun := fun t =>
      match t with
      | ⟨⟨a', z⟩, ha⟩ =>
        have ha' : a' = a := by exact ha
        ha' ▸ z
    left_inv := by
      intro z
      rfl
    right_inv := by
      rintro ⟨⟨a', ⟨b, i⟩⟩, ha⟩
      have ha' : a' = a := by exact ha
      subst a'
      rfl }

lemma balancedTokenFiber_card (q : ℕ) (a : Fin 3) :
    (Finset.univ.filter (fun t : Token (balancedPop q) =>
      xColor t = a)).card = 2 * q := by
  have hcard : Fintype.card {t : Token (balancedPop q) // xColor t = a} =
      Fintype.card (Σ b : Fin 3, Fin ((balancedPop q) a b)) :=
    Fintype.card_congr (balancedTokenFiberEquiv q a).symm
  have hfilter : Fintype.card {t : Token (balancedPop q) // xColor t = a} =
      (Finset.univ.filter (fun t : Token (balancedPop q) => xColor t = a)).card := by
    rw [Fintype.card_subtype]
  rw [← hfilter, hcard]
  exact balancedSigma_card q a

lemma balancedToken_offdiag (q : ℕ) (t : Token (balancedPop q)) :
    xColor t ≠ yColor t := by
  intro h
  cases t with
  | mk a z =>
    cases z with
    | mk b i =>
      change a = b at h
      simp [h, balancedPop] at i
      exact Fin.elim0 i

lemma card_filter_pair_ne {α : Type} [DecidableEq α] (s : Finset α) :
    ((s.product s).filter (fun p => p.1 ≠ p.2)).card =
      s.card * (s.card - 1) := by
  let P : Finset (α × α) := s ×ˢ s
  let D : Finset (α × α) := P.filter (fun p => p.1 = p.2)
  have hdiag : D.card = s.card := by
    dsimp [D, P]
    symm
    apply Finset.card_bij (i := fun a _ => (a, a))
    · intro a ha
      simp [ha]
    · intro a₁ ha₁ a₂ ha₂ h
      exact congrArg Prod.fst h
    · intro b hb
      rcases b with ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product] at hb
      rcases hb with ⟨⟨hx, hy⟩, hxy⟩
      refine ⟨x, hx, ?_⟩
      subst y
      rfl
  have hsub : D ⊆ P := by
    intro p hp
    exact (Finset.mem_filter.1 hp).1
  have hfilter : P.filter (fun p => p.1 ≠ p.2) = P \ D := by
    ext p
    by_cases hp : p ∈ P <;> simp [P, D, hp]
  change (P.filter (fun p => p.1 ≠ p.2)).card = _
  rw [hfilter, Finset.card_sdiff, Finset.inter_eq_left.2 hsub, hdiag,
    Finset.card_product]
  rw [Nat.mul_sub_left_distrib]
  simp

/-- The tokens of type `(a, b)` are in bijection with `Fin (M a b)`. -/
def tokenCellEquiv (M : PopMap) (a b : Fin 3) :
    Fin (M a b) ≃ {t : Token M // xColor t = a ∧ yColor t = b} :=
  { toFun := fun i => ⟨⟨a, ⟨b, i⟩⟩, rfl, rfl⟩
    invFun := fun t =>
      match t with
      | ⟨⟨a', ⟨b', i⟩⟩, h⟩ =>
        have ha' : a' = a := by exact h.1
        have hb' : b' = b := by exact h.2
        ha' ▸ hb' ▸ i
    left_inv := by
      intro i
      rfl
    right_inv := by
      rintro ⟨⟨a', ⟨b', i⟩⟩, h⟩
      have ha' : a' = a := by exact h.1
      have hb' : b' = b := by exact h.2
      subst a'
      subst b'
      rfl }

lemma tokenCell_card (M : PopMap) (a b : Fin 3) :
    (Finset.univ.filter (fun t : Token M =>
      xColor t = a ∧ yColor t = b)).card = M a b := by
  have hcard : Fintype.card {t : Token M // xColor t = a ∧ yColor t = b} =
      Fintype.card (Fin (M a b)) :=
    Fintype.card_congr (tokenCellEquiv M a b).symm
  have hfilter : Fintype.card {t : Token M // xColor t = a ∧ yColor t = b} =
      (Finset.univ.filter (fun t : Token M =>
        xColor t = a ∧ yColor t = b)).card := by
    rw [Fintype.card_subtype]
  rw [← hfilter, hcard, Fintype.card_fin]

lemma tokenOffdiagFiber_card (M : PopMap) (a : Fin 3) :
    (Finset.univ.filter (fun t : Token M =>
      xColor t = a ∧ xColor t ≠ yColor t)).card = rowMass M a := by
  classical
  let S : Finset (Token M) :=
    Finset.univ.filter (fun t : Token M =>
      xColor t = a ∧ xColor t ≠ yColor t)
  have hfiber :
      S.card = ∑ b : Fin 3, (S.filter (fun t : Token M => yColor t = b)).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (s := S)
      (f := fun t : Token M => yColor t)
      (t := (Finset.univ : Finset (Fin 3)))
      (fun t _ => Finset.mem_univ _)]
  rw [show (Finset.univ.filter (fun t : Token M =>
      xColor t = a ∧ xColor t ≠ yColor t)) = S by rfl]
  rw [hfiber]
  apply Finset.sum_congr rfl
  intro b hb
  by_cases hab : a = b
  · have hempty : S.filter (fun t : Token M => yColor t = b) = ∅ := by
      ext t
      constructor
      · intro ht
        have htS : xColor t = a ∧ xColor t ≠ yColor t := by
          simpa [S] using (Finset.mem_filter.mp ht).1
        have hyt : yColor t = b := (Finset.mem_filter.mp ht).2
        exact False.elim (htS.2 (by
          calc
            xColor t = a := htS.1
            _ = b := hab
            _ = yColor t := hyt.symm))
      · intro ht
        simp at ht
    rw [hempty]
    simp [hab]
  · have hfilter :
        S.filter (fun t : Token M => yColor t = b) =
          Finset.univ.filter (fun t : Token M =>
            xColor t = a ∧ yColor t = b) := by
      ext t
      constructor
      · intro ht
        have htS : xColor t = a ∧ xColor t ≠ yColor t := by
          simpa [S] using (Finset.mem_filter.mp ht).1
        have hyt : yColor t = b := (Finset.mem_filter.mp ht).2
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, ⟨htS.1, hyt⟩⟩
      · intro ht
        have hxy : xColor t = a ∧ yColor t = b :=
          (Finset.mem_filter.mp ht).2
        have hne : xColor t ≠ yColor t := by
          intro heq
          apply hab
          calc
            a = xColor t := hxy.1.symm
            _ = yColor t := heq
            _ = b := hxy.2
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hxy.1, hne⟩⟩, hxy.2⟩
    rw [hfilter, tokenCell_card]
    simp [hab]

lemma pairWeightX_formula (M : PopMap) (a1 a2 : Fin 3) :
    pairWeightX M a1 a2 =
      if a1 = a2 then rowMass M a1 * (rowMass M a1 - 1)
      else rowMass M a1 * rowMass M a2 := by
  rw [pairWeightX_eq_card_filter_x]
  by_cases hsame : a1 = a2
  · subst a2
    simp only [eq_self, ite_true]
    let S : Finset (Token M) :=
      Finset.univ.filter (fun t : Token M =>
        xColor t = a1 ∧ xColor t ≠ yColor t)
    have hpair :
        (tokenPairs M).filter
            (fun p => xColor p.1 = a1 ∧ xColor p.2 = a1) =
          (S.product S).filter (fun p => p.1 ≠ p.2) := by
      ext p
      rcases p with ⟨t1, t2⟩
      simp [tokenPairs, S]
      constructor
      · rintro ⟨⟨hneq, hoff1, hoff2⟩, hx1, hx2⟩
        exact ⟨⟨⟨hx1, hoff1⟩, ⟨hx2, hoff2⟩⟩, hneq⟩
      · rintro ⟨⟨⟨hx1, hoff1⟩, ⟨hx2, hoff2⟩⟩, hneq⟩
        exact ⟨⟨hneq, hoff1, hoff2⟩, hx1, hx2⟩
    calc
      ((tokenPairs M).filter
          (fun p => xColor p.1 = a1 ∧ xColor p.2 = a1)).card =
          ((S.product S).filter (fun p => p.1 ≠ p.2)).card :=
        congrArg Finset.card hpair
      _ = S.card * (S.card - 1) := by
        exact card_filter_pair_ne _
      _ = rowMass M a1 * (rowMass M a1 - 1) := by
        rw [show S = Finset.univ.filter (fun t : Token M =>
          xColor t = a1 ∧ xColor t ≠ yColor t) by rfl,
          tokenOffdiagFiber_card]
  · simp only [ite_eq_right hsame]
    let S1 : Finset (Token M) :=
      Finset.univ.filter (fun t : Token M =>
        xColor t = a1 ∧ xColor t ≠ yColor t)
    let S2 : Finset (Token M) :=
      Finset.univ.filter (fun t : Token M =>
        xColor t = a2 ∧ xColor t ≠ yColor t)
    have hpair :
        (tokenPairs M).filter
            (fun p => xColor p.1 = a1 ∧ xColor p.2 = a2) =
          S1.product S2 := by
      ext p
      rcases p with ⟨t1, t2⟩
      simp [tokenPairs, S1, S2]
      constructor
      · rintro ⟨⟨hneq, hoff1, hoff2⟩, hx1, hx2⟩
        exact ⟨⟨hx1, hoff1⟩, ⟨hx2, hoff2⟩⟩
      · rintro ⟨⟨hx1, hoff1⟩, ⟨hx2, hoff2⟩⟩
        refine ⟨⟨?_, hoff1, hoff2⟩, hx1, hx2⟩
        intro heq
        apply hsame
        calc
          a1 = xColor t1 := hx1.symm
          _ = xColor t2 := congrArg xColor heq
          _ = a2 := hx2
    calc
      ((tokenPairs M).filter
          (fun p => xColor p.1 = a1 ∧ xColor p.2 = a2)).card =
          (S1.product S2).card := congrArg Finset.card hpair
      _ = S1.card * S2.card := Finset.card_product _ _
      _ = rowMass M a1 * rowMass M a2 := by
        rw [show S1 = Finset.univ.filter (fun t : Token M =>
          xColor t = a1 ∧ xColor t ≠ yColor t) by rfl,
          show S2 = Finset.univ.filter (fun t : Token M =>
          xColor t = a2 ∧ xColor t ≠ yColor t) by rfl,
          tokenOffdiagFiber_card, tokenOffdiagFiber_card]

lemma tokenYOffdiagFiber_card (M : PopMap) (b : Fin 3) :
    (Finset.univ.filter (fun t : Token M =>
      yColor t = b ∧ xColor t ≠ yColor t)).card = columnMass M b := by
  classical
  let S : Finset (Token M) :=
    Finset.univ.filter (fun t : Token M =>
      yColor t = b ∧ xColor t ≠ yColor t)
  have hfiber :
      S.card = ∑ a : Fin 3, (S.filter (fun t : Token M => xColor t = a)).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (s := S)
      (f := fun t : Token M => xColor t)
      (t := (Finset.univ : Finset (Fin 3)))
      (fun t _ => Finset.mem_univ _)]
  rw [show (Finset.univ.filter (fun t : Token M =>
      yColor t = b ∧ xColor t ≠ yColor t)) = S by rfl]
  rw [hfiber]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hab : a = b
  · have hempty : S.filter (fun t : Token M => xColor t = a) = ∅ := by
      ext t
      constructor
      · intro ht
        have htS : yColor t = b ∧ xColor t ≠ yColor t := by
          simpa [S] using (Finset.mem_filter.mp ht).1
        have hxt : xColor t = a := (Finset.mem_filter.mp ht).2
        exact False.elim (htS.2 (by
          calc
            xColor t = a := hxt
            _ = b := hab
            _ = yColor t := htS.1.symm))
      · intro ht
        simp at ht
    rw [hempty]
    simp [hab]
  · have hfilter :
        S.filter (fun t : Token M => xColor t = a) =
          Finset.univ.filter (fun t : Token M =>
            xColor t = a ∧ yColor t = b) := by
      ext t
      constructor
      · intro ht
        have htS : yColor t = b ∧ xColor t ≠ yColor t := by
          simpa [S] using (Finset.mem_filter.mp ht).1
        have hxt : xColor t = a := (Finset.mem_filter.mp ht).2
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, ⟨hxt, htS.1⟩⟩
      · intro ht
        have hxy : xColor t = a ∧ yColor t = b :=
          (Finset.mem_filter.mp ht).2
        have hne : xColor t ≠ yColor t := by
          intro heq
          apply hab
          calc
            a = xColor t := hxy.1.symm
            _ = yColor t := heq
            _ = b := hxy.2
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hxy.2, hne⟩⟩, hxy.1⟩
    rw [hfilter, tokenCell_card]
    simp [hab]

lemma pairWeightY_formula (M : PopMap) (b1 b2 : Fin 3) :
    pairWeightY M b1 b2 =
      if b1 = b2 then columnMass M b1 * (columnMass M b1 - 1)
      else columnMass M b1 * columnMass M b2 := by
  rw [pairWeightY_eq_card_filter_y]
  by_cases hsame : b1 = b2
  · subst b2
    simp only [eq_self, ite_true]
    let S : Finset (Token M) :=
      Finset.univ.filter (fun t : Token M =>
        yColor t = b1 ∧ xColor t ≠ yColor t)
    have hpair :
        (tokenPairs M).filter
            (fun p => yColor p.1 = b1 ∧ yColor p.2 = b1) =
          (S.product S).filter (fun p => p.1 ≠ p.2) := by
      ext p
      rcases p with ⟨t1, t2⟩
      simp [tokenPairs, S]
      constructor
      · rintro ⟨⟨hneq, hoff1, hoff2⟩, hy1, hy2⟩
        exact ⟨⟨⟨hy1, hoff1⟩, ⟨hy2, hoff2⟩⟩, hneq⟩
      · rintro ⟨⟨⟨hy1, hoff1⟩, ⟨hy2, hoff2⟩⟩, hneq⟩
        exact ⟨⟨hneq, hoff1, hoff2⟩, hy1, hy2⟩
    calc
      ((tokenPairs M).filter
          (fun p => yColor p.1 = b1 ∧ yColor p.2 = b1)).card =
          ((S.product S).filter (fun p => p.1 ≠ p.2)).card :=
        congrArg Finset.card hpair
      _ = S.card * (S.card - 1) := by
        exact card_filter_pair_ne _
      _ = columnMass M b1 * (columnMass M b1 - 1) := by
        rw [show S = Finset.univ.filter (fun t : Token M =>
          yColor t = b1 ∧ xColor t ≠ yColor t) by rfl,
          tokenYOffdiagFiber_card]
  · simp only [ite_eq_right hsame]
    let S1 : Finset (Token M) :=
      Finset.univ.filter (fun t : Token M =>
        yColor t = b1 ∧ xColor t ≠ yColor t)
    let S2 : Finset (Token M) :=
      Finset.univ.filter (fun t : Token M =>
        yColor t = b2 ∧ xColor t ≠ yColor t)
    have hpair :
        (tokenPairs M).filter
            (fun p => yColor p.1 = b1 ∧ yColor p.2 = b2) =
          S1.product S2 := by
      ext p
      rcases p with ⟨t1, t2⟩
      simp [tokenPairs, S1, S2]
      constructor
      · rintro ⟨⟨hneq, hoff1, hoff2⟩, hy1, hy2⟩
        exact ⟨⟨hy1, hoff1⟩, ⟨hy2, hoff2⟩⟩
      · rintro ⟨⟨hy1, hoff1⟩, ⟨hy2, hoff2⟩⟩
        refine ⟨⟨?_, hoff1, hoff2⟩, hy1, hy2⟩
        intro heq
        apply hsame
        calc
          b1 = yColor t1 := hy1.symm
          _ = yColor t2 := congrArg yColor heq
          _ = b2 := hy2
    calc
      ((tokenPairs M).filter
          (fun p => yColor p.1 = b1 ∧ yColor p.2 = b2)).card =
          (S1.product S2).card := congrArg Finset.card hpair
      _ = S1.card * S2.card := Finset.card_product _ _
      _ = columnMass M b1 * columnMass M b2 := by
        rw [show S1 = Finset.univ.filter (fun t : Token M =>
          yColor t = b1 ∧ xColor t ≠ yColor t) by rfl,
          show S2 = Finset.univ.filter (fun t : Token M =>
          yColor t = b2 ∧ xColor t ≠ yColor t) by rfl,
          tokenYOffdiagFiber_card, tokenYOffdiagFiber_card]

lemma pairWeightX_pos_of_isBalancedPop (M : PopMap) (ε : ℝ)
    (hε : ε < 1 / 6) (hm : 12 ≤ totalMass M)
    (hbal : isBalancedPop M ε) (a1 a2 : Fin 3) :
    0 < (pairWeightX M a1 a2 : ℝ) := by
  have hr1 : 2 ≤ rowMass M a1 :=
    rowMass_ge_two_of_isBalancedPop M ε hε hm hbal a1
  have hr2 : 2 ≤ rowMass M a2 :=
    rowMass_ge_two_of_isBalancedPop M ε hε hm hbal a2
  rw [pairWeightX_formula]
  by_cases hsame : a1 = a2
  · subst a2
    simp only [eq_self, ite_true]
    have hnat : 0 < rowMass M a1 * (rowMass M a1 - 1) := by
      exact Nat.mul_pos (by omega) (by omega)
    exact_mod_cast hnat
  · simp only [ite_eq_right hsame]
    have hnat : 0 < rowMass M a1 * rowMass M a2 :=
      Nat.mul_pos (by omega) (by omega)
    exact_mod_cast hnat

lemma pairWeightY_pos_of_isBalancedPop (M : PopMap) (ε : ℝ)
    (hε : ε < 1 / 6) (hm : 12 ≤ totalMass M)
    (hbal : isBalancedPop M ε) (b1 b2 : Fin 3) :
    0 < (pairWeightY M b1 b2 : ℝ) := by
  have hc1 : 2 ≤ columnMass M b1 :=
    columnMass_ge_two_of_isBalancedPop M ε hε hm hbal b1
  have hc2 : 2 ≤ columnMass M b2 :=
    columnMass_ge_two_of_isBalancedPop M ε hε hm hbal b2
  rw [pairWeightY_formula]
  by_cases hsame : b1 = b2
  · subst b2
    simp only [eq_self, ite_true]
    have hnat : 0 < columnMass M b1 * (columnMass M b1 - 1) := by
      exact Nat.mul_pos (by omega) (by omega)
    exact_mod_cast hnat
  · simp only [ite_eq_right hsame]
    have hnat : 0 < columnMass M b1 * columnMass M b2 :=
      Nat.mul_pos (by omega) (by omega)
    exact_mod_cast hnat

lemma degenerateY_parameterization
    (M : PopMap) (ε : ℝ) (hε : ε < 1 / 6) (hm : 12 ≤ totalMass M)
    (hbal : isBalancedPop M ε)
    (G : Fin 3 × Fin 3 → ℝ) (hG : isDegenerateY M G) :
    G (2, 0) =
        G (0, 2) + (columnMass M 1 : ℝ) / (columnMass M 2 : ℝ) *
          (G (0, 1) - G (1, 0)) ∧
      G (2, 1) =
        G (1, 2) + (columnMass M 0 : ℝ) / (columnMass M 2 : ℝ) *
          (G (1, 0) - G (0, 1)) ∧
      G (0, 0) =
        -((columnMass M 1 : ℝ) * G (0, 1) +
            (columnMass M 2 : ℝ) * G (0, 2)) /
          ((columnMass M 0 : ℝ) - 1) ∧
      G (1, 1) =
        -((columnMass M 0 : ℝ) * G (1, 0) +
            (columnMass M 2 : ℝ) * G (1, 2)) /
          ((columnMass M 1 : ℝ) - 1) ∧
      G (2, 2) =
        -((columnMass M 0 : ℝ) * G (2, 0) +
            (columnMass M 1 : ℝ) * G (2, 1)) /
          ((columnMass M 2 : ℝ) - 1) := by
  have hc0 : 2 ≤ columnMass M (0 : Fin 3) :=
    columnMass_ge_two_of_isBalancedPop M ε hε hm hbal 0
  have hc1 : 2 ≤ columnMass M (1 : Fin 3) :=
    columnMass_ge_two_of_isBalancedPop M ε hε hm hbal 1
  have hc2 : 2 ≤ columnMass M (2 : Fin 3) :=
    columnMass_ge_two_of_isBalancedPop M ε hε hm hbal 2
  have hden0 : (columnMass M (0 : Fin 3) : ℝ) - 1 ≠ 0 := by
    have h : (2 : ℝ) ≤ (columnMass M (0 : Fin 3) : ℝ) := by
      exact_mod_cast hc0
    linarith
  have hden1 : (columnMass M (1 : Fin 3) : ℝ) - 1 ≠ 0 := by
    have h : (2 : ℝ) ≤ (columnMass M (1 : Fin 3) : ℝ) := by
      exact_mod_cast hc1
    linarith
  have hden2 : (columnMass M (2 : Fin 3) : ℝ) - 1 ≠ 0 := by
    have h : (2 : ℝ) ≤ (columnMass M (2 : Fin 3) : ℝ) := by
      exact_mod_cast hc2
    linarith
  rcases hG with ⟨hrow, hcol⟩
  have hr0 := hrow (0 : Fin 3)
  have hr1 := hrow (1 : Fin 3)
  have hr2 := hrow (2 : Fin 3)
  have hc0' := hcol (0 : Fin 3)
  have hc1' := hcol (1 : Fin 3)
  have hc2' := hcol (2 : Fin 3)
  simp_rw [pairWeightY_formula] at hr0 hr1 hr2 hc0' hc1' hc2'
  rw [Fin.sum_univ_three] at hr0 hr1 hr2 hc0' hc1' hc2'
  have h01ne : (0 : Fin 3) ≠ 1 := by decide
  have h02ne : (0 : Fin 3) ≠ 2 := by decide
  have h10ne : (1 : Fin 3) ≠ 0 := by decide
  have h12ne : (1 : Fin 3) ≠ 2 := by decide
  have h20ne : (2 : Fin 3) ≠ 0 := by decide
  have h21ne : (2 : Fin 3) ≠ 1 := by decide
  simp [h01ne, h02ne, h10ne, h12ne, h20ne, h21ne] at hr0 hr1 hr2 hc0' hc1' hc2'
  simp_rw [Nat.cast_sub (by omega : 1 ≤ columnMass M 0),
    Nat.cast_sub (by omega : 1 ≤ columnMass M 1),
    Nat.cast_sub (by omega : 1 ≤ columnMass M 2)] at hr0 hr1 hr2 hc0' hc1' hc2'
  have hG00 : G (0, 0) =
      -((columnMass M 1 : ℝ) * G (0, 1) +
          (columnMass M 2 : ℝ) * G (0, 2)) /
        ((columnMass M 0 : ℝ) - 1) := by
    have hrow0prod :
        (columnMass M 0 : ℝ) *
            (((columnMass M 0 : ℝ) - 1) * G (0, 0) +
              (columnMass M 1 : ℝ) * G (0, 1) +
              (columnMass M 2 : ℝ) * G (0, 2)) = 0 := by
      linear_combination hr0
    have hrow0lin := (mul_eq_zero.mp hrow0prod).resolve_left (by positivity)
    field_simp [hden0]
    nlinarith only [hrow0lin]
  have hG11 : G (1, 1) =
      -((columnMass M 0 : ℝ) * G (1, 0) +
          (columnMass M 2 : ℝ) * G (1, 2)) /
        ((columnMass M 1 : ℝ) - 1) := by
    have hrow1prod :
        (columnMass M 1 : ℝ) *
            ((columnMass M 0 : ℝ) * G (1, 0) +
              ((columnMass M 1 : ℝ) - 1) * G (1, 1) +
              (columnMass M 2 : ℝ) * G (1, 2)) = 0 := by
      linear_combination hr1
    have hrow1lin := (mul_eq_zero.mp hrow1prod).resolve_left (by positivity)
    field_simp [hden1]
    nlinarith only [hrow1lin]
  have hprod20 :
      (columnMass M 0 : ℝ) *
          ((columnMass M 2 : ℝ) * (G (2, 0) - G (0, 2)) -
            (columnMass M 1 : ℝ) * (G (0, 1) - G (1, 0))) = 0 := by
    linear_combination (1 : ℝ) * hc0' - (1 : ℝ) * hr0
  have hzero20 := (mul_eq_zero.mp hprod20).resolve_left (by positivity)
  have hlin20 :
      (columnMass M 2 : ℝ) * (G (2, 0) - G (0, 2)) =
        (columnMass M 1 : ℝ) * (G (0, 1) - G (1, 0)) := by
    linarith only [hzero20]
  have hG20 : G (2, 0) =
      G (0, 2) + (columnMass M 1 : ℝ) / (columnMass M 2 : ℝ) *
        (G (0, 1) - G (1, 0)) := by
    field_simp [show (columnMass M 2 : ℝ) ≠ 0 by positivity]
    nlinarith only [hlin20]
  have hprod21 :
      (columnMass M 1 : ℝ) *
          ((columnMass M 2 : ℝ) * (G (2, 1) - G (1, 2)) -
            (columnMass M 0 : ℝ) * (G (1, 0) - G (0, 1))) = 0 := by
    linear_combination (1 : ℝ) * hc1' - (1 : ℝ) * hr1
  have hzero21 := (mul_eq_zero.mp hprod21).resolve_left (by positivity)
  have hlin21 :
      (columnMass M 2 : ℝ) * (G (2, 1) - G (1, 2)) =
        (columnMass M 0 : ℝ) * (G (1, 0) - G (0, 1)) := by
    linarith only [hzero21]
  have hG21 : G (2, 1) =
      G (1, 2) + (columnMass M 0 : ℝ) / (columnMass M 2 : ℝ) *
        (G (1, 0) - G (0, 1)) := by
    field_simp [show (columnMass M 2 : ℝ) ≠ 0 by positivity]
    nlinarith only [hlin21]
  have hG22 : G (2, 2) =
      -((columnMass M 0 : ℝ) * G (2, 0) +
          (columnMass M 1 : ℝ) * G (2, 1)) /
        ((columnMass M 2 : ℝ) - 1) := by
    have hrow2prod :
        (columnMass M 2 : ℝ) *
            ((columnMass M 0 : ℝ) * G (2, 0) +
              (columnMass M 1 : ℝ) * G (2, 1) +
              ((columnMass M 2 : ℝ) - 1) * G (2, 2)) = 0 := by
      linear_combination hr2
    have hrow2lin := (mul_eq_zero.mp hrow2prod).resolve_left (by positivity)
    field_simp [hden2]
    nlinarith only [hrow2lin]
  exact ⟨hG20, hG21, hG00, hG11, hG22⟩

lemma jointCarrier (M : PopMap) (a1 a2 b1 b2 : Fin 3)
    (h1 : a1 ≠ b1) (h2 : a2 ≠ b2) :
    (tokenPairs M).filter
        (fun p => xColor p.1 = a1 ∧ xColor p.2 = a2 ∧
          yColor p.1 = b1 ∧ yColor p.2 = b2) =
      ((Finset.univ.filter (fun t : Token M =>
        xColor t = a1 ∧ yColor t = b1)).product
        (Finset.univ.filter (fun t : Token M =>
          xColor t = a2 ∧ yColor t = b2))).filter
        (fun p => p.1 ≠ p.2) := by
  ext p
  rcases p with ⟨t1, t2⟩
  simp [tokenPairs]
  constructor
  · rintro ⟨⟨hneq, hoff1, hoff2⟩, hx1, hx2, hy1, hy2⟩
    exact ⟨⟨⟨hx1, hy1⟩, hx2, hy2⟩, hneq⟩
  · rintro ⟨⟨⟨hx1, hy1⟩, hx2, hy2⟩, hneq⟩
    have hoff1 : xColor t1 ≠ yColor t1 := by
      intro h
      apply h1
      calc
        a1 = xColor t1 := hx1.symm
        _ = yColor t1 := h
        _ = b1 := hy1
    have hoff2 : xColor t2 ≠ yColor t2 := by
      intro h
      apply h2
      calc
        a2 = xColor t2 := hx2.symm
        _ = yColor t2 := h
        _ = b2 := hy2
    exact ⟨⟨hneq, hoff1, hoff2⟩, hx1, hx2, hy1, hy2⟩

lemma jointWeight_formula (M : PopMap) (a1 a2 b1 b2 : Fin 3)
    (h1 : a1 ≠ b1) (h2 : a2 ≠ b2) :
    jointWeight M a1 a2 b1 b2 =
      if a1 = a2 ∧ b1 = b2 then
        M a1 b1 * (M a1 b1 - 1)
      else M a1 b1 * M a2 b2 := by
  rw [jointWeight, jointCarrier M a1 a2 b1 b2 h1 h2]
  by_cases htype : a1 = a2 ∧ b1 = b2
  · rcases htype with ⟨ha, hb⟩
    subst a2
    subst b2
    simp only [eq_self, true_and, ite_true]
    rw [card_filter_pair_ne, tokenCell_card]
  · simp only [ite_eq_right htype]
    have hfilter :
        ((Finset.univ.filter (fun t : Token M =>
          xColor t = a1 ∧ yColor t = b1)).product
          (Finset.univ.filter (fun t : Token M =>
            xColor t = a2 ∧ yColor t = b2))).filter (fun p => p.1 ≠ p.2) =
          (Finset.univ.filter (fun t : Token M =>
            xColor t = a1 ∧ yColor t = b1)).product
          (Finset.univ.filter (fun t : Token M =>
            xColor t = a2 ∧ yColor t = b2)) := by
      ext p
      rcases p with ⟨t1, t2⟩
      simp
      intro hx1 hy1 hx2 hy2 heq
      apply htype
      constructor
      · calc
          a1 = xColor t1 := hx1.symm
          _ = xColor t2 := congrArg xColor heq
          _ = a2 := hx2
      · calc
          b1 = yColor t1 := hy1.symm
          _ = yColor t2 := congrArg yColor heq
          _ = b2 := hy2
    rw [hfilter]
    calc
      ((Finset.univ.filter (fun t : Token M =>
          xColor t = a1 ∧ yColor t = b1)).product
          (Finset.univ.filter (fun t : Token M =>
            xColor t = a2 ∧ yColor t = b2))).card =
          (Finset.univ.filter (fun t : Token M =>
            xColor t = a1 ∧ yColor t = b1)).card *
            (Finset.univ.filter (fun t : Token M =>
              xColor t = a2 ∧ yColor t = b2)).card := Finset.card_product _ _
      _ = M a1 b1 * M a2 b2 := by
        rw [tokenCell_card, tokenCell_card]

lemma jointWeight_zero_of_first_diag (M : PopMap) (a1 a2 b1 b2 : Fin 3)
    (h : a1 = b1) : jointWeight M a1 a2 b1 b2 = 0 := by
  unfold jointWeight
  apply Finset.card_eq_zero.mpr
  ext p
  rcases p with ⟨t1, t2⟩
  simp [tokenPairs]
  intro hneq hoff1 hoff2 hx1 hx2 hy1 hy2
  apply hoff1
  calc
    xColor t1 = a1 := hx1
    _ = b1 := h
    _ = yColor t1 := hy1.symm

lemma jointWeight_zero_of_second_diag (M : PopMap) (a1 a2 b1 b2 : Fin 3)
    (h : a2 = b2) : jointWeight M a1 a2 b1 b2 = 0 := by
  unfold jointWeight
  apply Finset.card_eq_zero.mpr
  ext p
  rcases p with ⟨t1, t2⟩
  simp [tokenPairs]
  intro hneq hoff1 hoff2 hx1 hx2 hy1 hy2
  apply hoff2
  calc
    xColor t2 = a2 := hx2
    _ = b2 := h
    _ = yColor t2 := hy2.symm

lemma jointWeight_offdiag_formula (M : PopMap) (a1 a2 b1 b2 : Fin 3) :
    jointWeight M a1 a2 b1 b2 =
      if a1 ≠ b1 ∧ a2 ≠ b2 then
        if a1 = a2 ∧ b1 = b2 then
          M a1 b1 * (M a1 b1 - 1)
        else M a1 b1 * M a2 b2
      else 0 := by
  by_cases h1 : a1 = b1
  · rw [jointWeight_zero_of_first_diag M a1 a2 b1 b2 h1]
    simp [h1]
  · by_cases h2 : a2 = b2
    · rw [jointWeight_zero_of_second_diag M a1 a2 b1 b2 h2]
      simp [h2]
    · rw [jointWeight_formula M a1 a2 b1 b2 h1 h2]
      simp [h1, h2]

lemma balanced_jointWeight (q : ℕ) (a1 a2 b1 b2 : Fin 3) :
    jointWeight (balancedPop q) a1 a2 b1 b2 =
      if a1 ≠ b1 ∧ a2 ≠ b2 then
        if a1 = a2 ∧ b1 = b2 then q * (q - 1) else q * q
      else 0 := by
  by_cases h1 : a1 = b1
  · rw [jointWeight_zero_of_first_diag (balancedPop q) a1 a2 b1 b2 h1]
    simp [h1]
  · by_cases h2 : a2 = b2
    · rw [jointWeight_zero_of_second_diag (balancedPop q) a1 a2 b1 b2 h2]
      simp [h2]
    · rw [jointWeight_formula (balancedPop q) a1 a2 b1 b2 h1 h2]
      simp [balancedPop, h1, h2]

lemma balanced_pairWeightX (q : ℕ) (a1 a2 : Fin 3) :
    pairWeightX (balancedPop q) a1 a2 =
      if a1 = a2 then 2 * q * (2 * q - 1) else 4 * q ^ 2 := by
  rw [pairWeightX_eq_card_filter_x]
  by_cases hsame : a1 = a2
  · subst a2
    simp only [eq_self, ite_true]
    have hpair :
        (tokenPairs (balancedPop q)).filter
            (fun p => xColor p.1 = a1 ∧ xColor p.2 = a1) =
          ((Finset.univ.filter (fun t : Token (balancedPop q) =>
            xColor t = a1)).product
            (Finset.univ.filter (fun t : Token (balancedPop q) =>
              xColor t = a1))).filter (fun p => p.1 ≠ p.2) := by
      ext p
      rcases p with ⟨t1, t2⟩
      simp [tokenPairs, balancedToken_offdiag q t1, balancedToken_offdiag q t2]
      constructor
      · rintro ⟨hneq, hx1, hx2⟩
        exact ⟨⟨hx1, hx2⟩, hneq⟩
      · rintro ⟨⟨hx1, hx2⟩, hneq⟩
        exact ⟨hneq, hx1, hx2⟩
    calc
      ((tokenPairs (balancedPop q)).filter
          (fun p => xColor p.1 = a1 ∧ xColor p.2 = a1)).card =
          (((Finset.univ.filter (fun t : Token (balancedPop q) =>
            xColor t = a1)).product
            (Finset.univ.filter (fun t : Token (balancedPop q) =>
              xColor t = a1))).filter (fun p => p.1 ≠ p.2)).card :=
        congrArg Finset.card hpair
      _ = (Finset.univ.filter (fun t : Token (balancedPop q) =>
            xColor t = a1)).card *
          ((Finset.univ.filter (fun t : Token (balancedPop q) =>
            xColor t = a1)).card - 1) := by
        exact card_filter_pair_ne _
      _ = 2 * q * (2 * q - 1) := by
        rw [balancedTokenFiber_card]
  · simp only [ite_eq_right hsame]
    have hpair :
        (tokenPairs (balancedPop q)).filter
            (fun p => xColor p.1 = a1 ∧ xColor p.2 = a2) =
          (Finset.univ.filter (fun t : Token (balancedPop q) =>
            xColor t = a1)).product
            (Finset.univ.filter (fun t : Token (balancedPop q) =>
              xColor t = a2)) := by
      ext p
      rcases p with ⟨t1, t2⟩
      simp [tokenPairs]
      intro hx1 hx2
      refine ⟨?_, balancedToken_offdiag q t1, balancedToken_offdiag q t2⟩
      intro heq
      apply hsame
      calc
        a1 = xColor t1 := hx1.symm
        _ = xColor t2 := congrArg xColor heq
        _ = a2 := hx2
    calc
      ((tokenPairs (balancedPop q)).filter
          (fun p => xColor p.1 = a1 ∧ xColor p.2 = a2)).card =
          ((Finset.univ.filter (fun t : Token (balancedPop q) =>
            xColor t = a1)).product
            (Finset.univ.filter (fun t : Token (balancedPop q) =>
              xColor t = a2))).card := congrArg Finset.card hpair
      _ = (Finset.univ.filter (fun t : Token (balancedPop q) =>
            xColor t = a1)).card *
          (Finset.univ.filter (fun t : Token (balancedPop q) =>
            xColor t = a2)).card := Finset.card_product _ _
      _ = 4 * q ^ 2 := by
        rw [balancedTokenFiber_card, balancedTokenFiber_card]
        ring

lemma balancedYSigma_card (q : ℕ) (b : Fin 3) :
    Fintype.card (Σ a : Fin 3, Fin ((balancedPop q) a b)) = 2 * q := by
  have h0 : Fintype.card (Σ a : Fin 3,
      Fin ((balancedPop q) a (0 : Fin 3))) = 2 * q := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    rw [Fin.sum_univ_three]
    simp [balancedPop]
    omega
  have h1 : Fintype.card (Σ a : Fin 3,
      Fin ((balancedPop q) a (1 : Fin 3))) = 2 * q := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    rw [Fin.sum_univ_three]
    simp [balancedPop]
    omega
  have h2 : Fintype.card (Σ a : Fin 3,
      Fin ((balancedPop q) a (2 : Fin 3))) = 2 * q := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    rw [Fin.sum_univ_three]
    simp [balancedPop]
    omega
  fin_cases b
  · exact h0
  · exact h1
  · exact h2

/-- In the balanced population, the tokens with second color `b` are in bijection with
`Σ a, Fin (balancedPop q a b)`. -/
def balancedTokenYFiberEquiv (q : ℕ) (b : Fin 3) :
    (Σ a : Fin 3, Fin ((balancedPop q) a b)) ≃
      {t : Token (balancedPop q) // yColor t = b} :=
  { toFun := fun z => ⟨⟨z.1, ⟨b, z.2⟩⟩, rfl⟩
    invFun := fun t =>
      match t with
      | ⟨⟨a, ⟨b', i⟩⟩, hb⟩ =>
        have hb' : b' = b := by exact hb
        hb' ▸ ⟨a, i⟩
    left_inv := by
      intro z
      rfl
    right_inv := by
      rintro ⟨⟨a, ⟨b', i⟩⟩, hb⟩
      have hb' : b' = b := by exact hb
      subst b'
      rfl }

lemma balancedTokenYFiber_card (q : ℕ) (b : Fin 3) :
    (Finset.univ.filter (fun t : Token (balancedPop q) =>
      yColor t = b)).card = 2 * q := by
  have hcard : Fintype.card {t : Token (balancedPop q) // yColor t = b} =
      Fintype.card (Σ a : Fin 3, Fin ((balancedPop q) a b)) :=
    Fintype.card_congr (balancedTokenYFiberEquiv q b).symm
  have hfilter : Fintype.card {t : Token (balancedPop q) // yColor t = b} =
      (Finset.univ.filter (fun t : Token (balancedPop q) =>
        yColor t = b)).card := by
    rw [Fintype.card_subtype]
  rw [← hfilter, hcard]
  exact balancedYSigma_card q b

lemma balanced_pairWeightY (q : ℕ) (b1 b2 : Fin 3) :
    pairWeightY (balancedPop q) b1 b2 =
      if b1 = b2 then 2 * q * (2 * q - 1) else 4 * q ^ 2 := by
  rw [pairWeightY_eq_card_filter_y]
  by_cases hsame : b1 = b2
  · subst b2
    simp only [eq_self, ite_true]
    have hpair :
        (tokenPairs (balancedPop q)).filter
            (fun p => yColor p.1 = b1 ∧ yColor p.2 = b1) =
          ((Finset.univ.filter (fun t : Token (balancedPop q) =>
            yColor t = b1)).product
            (Finset.univ.filter (fun t : Token (balancedPop q) =>
              yColor t = b1))).filter (fun p => p.1 ≠ p.2) := by
      ext p
      rcases p with ⟨t1, t2⟩
      simp [tokenPairs, balancedToken_offdiag q t1, balancedToken_offdiag q t2]
      constructor
      · rintro ⟨hneq, hy1, hy2⟩
        exact ⟨⟨hy1, hy2⟩, hneq⟩
      · rintro ⟨⟨hy1, hy2⟩, hneq⟩
        exact ⟨hneq, hy1, hy2⟩
    calc
      ((tokenPairs (balancedPop q)).filter
          (fun p => yColor p.1 = b1 ∧ yColor p.2 = b1)).card =
          (((Finset.univ.filter (fun t : Token (balancedPop q) =>
            yColor t = b1)).product
            (Finset.univ.filter (fun t : Token (balancedPop q) =>
              yColor t = b1))).filter (fun p => p.1 ≠ p.2)).card :=
        congrArg Finset.card hpair
      _ = (Finset.univ.filter (fun t : Token (balancedPop q) =>
            yColor t = b1)).card *
          ((Finset.univ.filter (fun t : Token (balancedPop q) =>
            yColor t = b1)).card - 1) := by
        exact card_filter_pair_ne _
      _ = 2 * q * (2 * q - 1) := by
        rw [balancedTokenYFiber_card]
  · simp only [ite_eq_right hsame]
    have hpair :
        (tokenPairs (balancedPop q)).filter
            (fun p => yColor p.1 = b1 ∧ yColor p.2 = b2) =
          (Finset.univ.filter (fun t : Token (balancedPop q) =>
            yColor t = b1)).product
            (Finset.univ.filter (fun t : Token (balancedPop q) =>
              yColor t = b2)) := by
      ext p
      rcases p with ⟨t1, t2⟩
      simp [tokenPairs]
      intro hy1 hy2
      refine ⟨?_, balancedToken_offdiag q t1, balancedToken_offdiag q t2⟩
      intro heq
      apply hsame
      calc
        b1 = yColor t1 := hy1.symm
        _ = yColor t2 := congrArg yColor heq
        _ = b2 := hy2
    calc
      ((tokenPairs (balancedPop q)).filter
          (fun p => yColor p.1 = b1 ∧ yColor p.2 = b2)).card =
          ((Finset.univ.filter (fun t : Token (balancedPop q) =>
            yColor t = b1)).product
            (Finset.univ.filter (fun t : Token (balancedPop q) =>
              yColor t = b2))).card := congrArg Finset.card hpair
      _ = (Finset.univ.filter (fun t : Token (balancedPop q) =>
            yColor t = b1)).card *
          (Finset.univ.filter (fun t : Token (balancedPop q) =>
            yColor t = b2)).card := Finset.card_product _ _
      _ = 4 * q ^ 2 := by
        rw [balancedTokenYFiber_card, balancedTokenYFiber_card]
        ring

set_option maxHeartbeats 1000000 in
/-- At the exactly balanced population with `q ≥ 2` tokens per off-diagonal cell, `K_M` has
weighted norm at most `1/3` on `H_Y^{(2)}`: `‖K_M G‖²_X ≤ (1/3)² ‖G‖²_Y`. -/
theorem balanced_two_coord_contraction_norm_le (q : ℕ) (hq : 2 ≤ q)
    (G : Fin 3 × Fin 3 → ℝ)
    (hG : isDegenerateY (balancedPop q) G) :
    weightedNormSq (pairWeightX (balancedPop q))
        (twoCoordContraction (balancedPop q) G) ≤
      (1 / 3 : ℝ) ^ 2 *
        weightedNormSq (pairWeightY (balancedPop q)) G := by
  let a : ℝ := G (0, 1)
  let b : ℝ := G (0, 2)
  let c : ℝ := G (1, 0)
  let d : ℝ := G (1, 2)
  let t : ℝ := 2 * (q : ℝ) / (2 * (q : ℝ) - 1)
  let A : ℝ := 7 / 48 * t + 7 / 144 * t ^ 2 + 1 / 8 * t ^ 3 - 1 / 8 * t ^ 4
  let B : ℝ := -11 / 144 * t - 1 / 72 * t ^ 2 + 3 / 8 * t ^ 3 - 3 / 16 * t ^ 4
  let C : ℝ := -2 / 9 * t - 1 / 16 * t ^ 2 + 1 / 4 * t ^ 3 - 1 / 16 * t ^ 4
  let D : ℝ := -43 / 144 * t - 1 / 8 * t ^ 2 + 1 / 2 * t ^ 3 - 1 / 8 * t ^ 4
  let E : ℝ := -11 / 72 * t - 1 / 36 * t ^ 2 + 3 / 4 * t ^ 3 - 3 / 8 * t ^ 4
  let Fcoef : ℝ := -3 / 8 * t - 5 / 36 * t ^ 2 + 7 / 8 * t ^ 3 - 5 / 16 * t ^ 4
  let hodd : ℝ := 2 / 9 * t + 1 / 9 * t ^ 2 - 1 / 8 * t ^ 3 - 1 / 16 * t ^ 4
  let Q : ℝ :=
    A * (a ^ 2 + c ^ 2) + E * (b ^ 2 + d ^ 2) +
      2 * B * (a * b + c * d) + 2 * C * a * c +
      2 * D * (a * d + b * c) + 2 * Fcoef * b * d
  let Fdiff : ℝ :=
    (1 / 3 : ℝ) ^ 2 *
        weightedNormSq (pairWeightY (balancedPop q)) G -
      weightedNormSq (pairWeightX (balancedPop q))
        (twoCoordContraction (balancedPop q) G)
  have ha : G (0, 1) = a := rfl
  have hb : G (0, 2) = b := rfl
  have hc : G (1, 0) = c := rfl
  have hd : G (1, 2) = d := rfl
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : 0 < (q : ℝ) := by linarith
  have hq0 : q ≠ 0 := by omega
  have hdenpos : 0 < (2 : ℝ) * (q : ℝ) - 1 := by linarith
  have hden : (2 : ℝ) * (q : ℝ) - 1 ≠ 0 := ne_of_gt hdenpos
  have hden' : -1 + (q : ℝ) * 2 ≠ 0 := by
    intro h
    apply hden
    nlinarith
  have hq1 : 1 ≤ 2 * q := by omega
  have hq1' : 1 ≤ q := by omega
  have htpos : 0 < t := by
    dsimp [t]
    positivity
  have htle : 3 * t ≤ 4 := by
    have hcross : 6 * (q : ℝ) ≤ 4 * (2 * (q : ℝ) - 1) := by
      nlinarith only [hqR]
    calc
      3 * t = (6 * (q : ℝ)) / (2 * (q : ℝ) - 1) := by
        dsimp [t]
        ring
      _ ≤ 4 := (div_le_iff₀ hdenpos).2 hcross
  rcases hG with ⟨hrow, hcol⟩
  have h00 := hrow (0 : Fin 3)
  have h01 := hrow (1 : Fin 3)
  have h02 := hrow (2 : Fin 3)
  have hc0 := hcol (0 : Fin 3)
  have hc1 := hcol (1 : Fin 3)
  have hc2 := hcol (2 : Fin 3)
  simp_rw [balanced_pairWeightY] at h00 h01 h02 hc0 hc1 hc2
  rw [Fin.sum_univ_three] at h00 h01 h02 hc0 hc1 hc2
  have h02ne : (0 : Fin 3) ≠ 2 := by decide
  have h12ne : (1 : Fin 3) ≠ 2 := by decide
  have h20ne : (2 : Fin 3) ≠ 0 := by decide
  have h21ne : (2 : Fin 3) ≠ 1 := by decide
  simp [h02ne, h12ne, h20ne, h21ne] at h00 h01 h02 hc0 hc1 hc2
  rw [Nat.cast_sub hq1] at h00 h01 h02 hc0 hc1 hc2
  norm_num at h00 h01 h02 hc0 hc1 hc2
  have h00mul :
      (q : ℝ) * (G (0, 0) * (2 * (q : ℝ) - 1) +
        2 * (q : ℝ) * (G (0, 1) + G (0, 2))) = 0 := by
    nlinarith only [h00]
  have h01mul :
      (q : ℝ) * (G (1, 1) * (2 * (q : ℝ) - 1) +
        2 * (q : ℝ) * (G (1, 0) + G (1, 2))) = 0 := by
    nlinarith only [h01]
  have h02mul :
      (q : ℝ) * (G (2, 2) * (2 * (q : ℝ) - 1) +
        2 * (q : ℝ) * (G (2, 0) + G (2, 1))) = 0 := by
    nlinarith only [h02]
  have hc0mul :
      (q : ℝ) * (G (0, 0) * (2 * (q : ℝ) - 1) +
        2 * (q : ℝ) * (G (1, 0) + G (2, 0))) = 0 := by
    nlinarith only [hc0]
  have hc1mul :
      (q : ℝ) * (G (1, 1) * (2 * (q : ℝ) - 1) +
        2 * (q : ℝ) * (G (0, 1) + G (2, 1))) = 0 := by
    nlinarith only [hc1]
  have hc2mul :
      (q : ℝ) * (G (2, 2) * (2 * (q : ℝ) - 1) +
        2 * (q : ℝ) * (G (0, 2) + G (1, 2))) = 0 := by
    nlinarith only [hc2]
  have h00lin := (mul_eq_zero.mp h00mul).resolve_left (ne_of_gt hqpos)
  have h01lin := (mul_eq_zero.mp h01mul).resolve_left (ne_of_gt hqpos)
  have h02lin := (mul_eq_zero.mp h02mul).resolve_left (ne_of_gt hqpos)
  have hc0lin := (mul_eq_zero.mp hc0mul).resolve_left (ne_of_gt hqpos)
  have hc1lin := (mul_eq_zero.mp hc1mul).resolve_left (ne_of_gt hqpos)
  have hc2lin := (mul_eq_zero.mp hc2mul).resolve_left (ne_of_gt hqpos)
  have hG00 : G (0, 0) = -t * (a + b) := by
    dsimp [a, b, t]
    field_simp [hden, hden']
    nlinarith [h00lin]
  have hG11 : G (1, 1) = -t * (c + d) := by
    dsimp [c, d, t]
    field_simp [hden, hden']
    nlinarith [h01lin]
  have hG20mul : (q : ℝ) * (G (2, 0) - (a + b - c)) = 0 := by
    nlinarith only [h00lin, hc0lin]
  have hG21mul : (q : ℝ) * (G (2, 1) - (c + d - a)) = 0 := by
    nlinarith only [h01lin, hc1lin]
  have hG20 : G (2, 0) = a + b - c := by
    have h := (mul_eq_zero.mp hG20mul).resolve_left (ne_of_gt hqpos)
    linarith
  have hG21 : G (2, 1) = c + d - a := by
    have h := (mul_eq_zero.mp hG21mul).resolve_left (ne_of_gt hqpos)
    linarith
  have hG22 : G (2, 2) = -t * (b + d) := by
    rw [hG20, hG21] at h02lin
    dsimp [b, d, t]
    field_simp [hden, hden']
    nlinarith [h02lin]
  have hAC_t : A + C =
      -11 / 144 * t - 1 / 72 * t ^ 2 + 3 / 8 * t ^ 3 - 3 / 16 * t ^ 4 := by
    dsimp [A, C]
    ring
  have hdet_t :
      (A + C) * (E + Fcoef) - (B + D) ^ 2 =
        -65 / 648 * t ^ 2 - 109 / 1296 * t ^ 3 + 3289 / 10368 * t ^ 4 +
          173 / 2304 * t ^ 5 - 233 / 1152 * t ^ 6 - 1 / 64 * t ^ 7 +
          1 / 32 * t ^ 8 := by
    dsimp [A, B, C, D, E, Fcoef]
    ring
  have hACnum :
      (A + C) * (2 * (q : ℝ) - 1) ^ 4 =
        11 / 72 * (q : ℝ) - 35 / 36 * (q : ℝ) ^ 2 -
          17 / 18 * (q : ℝ) ^ 3 + 14 / 9 * (q : ℝ) ^ 4 := by
    rw [hAC_t]
    dsimp [t]
    field_simp [hden, hden']
    ring
  let r : ℝ := (q : ℝ) - 2
  have hr : 0 ≤ r := by
    dsimp [r]
    linarith
  have hACshift :
      11 / 72 * (q : ℝ) - 35 / 36 * (q : ℝ) ^ 2 -
          17 / 18 * (q : ℝ) ^ 3 + 14 / 9 * (q : ℝ) ^ 4 =
        55 / 4 + 833 / 24 * r + 1105 / 36 * r ^ 2 +
          23 / 2 * r ^ 3 + 14 / 9 * r ^ 4 := by
    dsimp [r]
    ring
  have hACpoly : 0 <
      11 / 72 * (q : ℝ) - 35 / 36 * (q : ℝ) ^ 2 -
          17 / 18 * (q : ℝ) ^ 3 + 14 / 9 * (q : ℝ) ^ 4 := by
    rw [hACshift]
    positivity
  have hACpos : 0 < A + C := by
    have hscaled : 0 < (A + C) * (2 * (q : ℝ) - 1) ^ 4 := by
      rw [hACnum]
      exact hACpoly
    exact (mul_pos_iff_of_pos_right (pow_pos hdenpos 4)).mp hscaled
  have hdetnum :
      ((A + C) * (E + Fcoef) - (B + D) ^ 2) * (2 * (q : ℝ) - 1) ^ 8 =
        550 * r + 38455 / 18 * r ^ 2 + 188147 / 54 * r ^ 3 +
          2003479 / 648 * r ^ 4 + 1043179 / 648 * r ^ 5 +
          158885 / 324 * r ^ 6 + 161 / 2 * r ^ 7 + 49 / 9 * r ^ 8 := by
    rw [hdet_t]
    dsimp [t]
    field_simp [hden, hden']
    ring
  have hdetpoly : 0 ≤
        550 * r + 38455 / 18 * r ^ 2 + 188147 / 54 * r ^ 3 +
          2003479 / 648 * r ^ 4 + 1043179 / 648 * r ^ 5 +
          158885 / 324 * r ^ 6 + 161 / 2 * r ^ 7 + 49 / 9 * r ^ 8 := by
    positivity
  have hdet : 0 ≤ (A + C) * (E + Fcoef) - (B + D) ^ 2 := by
    have hscaled : 0 ≤ ((A + C) * (E + Fcoef) - (B + D) ^ 2) *
          (2 * (q : ℝ) - 1) ^ 8 := by
      rw [hdetnum]
      exact hdetpoly
    exact nonneg_of_mul_nonneg_left hscaled (by positivity)
  have hodd_factor :
      hodd = t * (4 - 3 * t) * (3 * t ^ 2 + 10 * t + 8) / 144 := by
    dsimp [hodd]
    ring
  have hodd_nonneg : 0 ≤ hodd := by
    rw [hodd_factor]
    have hfour : 0 ≤ 4 - 3 * t := by linarith
    have hquad : 0 ≤ 3 * t ^ 2 + 10 * t + 8 := by positivity
    positivity
  have hdecomp :
      Q =
        (A + C) / 2 * (a + c) ^ 2 + (B + D) * (a + c) * (b + d) +
            (E + Fcoef) / 2 * (b + d) ^ 2 +
          hodd / 2 * (a - c + (b - d)) ^ 2 +
            7 / 96 * t * (a - c) ^ 2 := by
    dsimp [Q, A, B, C, D, E, Fcoef, hodd]
    ring
  have heven_id :
      2 * (A + C) *
          ((A + C) / 2 * (a + c) ^ 2 + (B + D) * (a + c) * (b + d) +
            (E + Fcoef) / 2 * (b + d) ^ 2) =
        ((A + C) * (a + c) + (B + D) * (b + d)) ^ 2 +
          ((A + C) * (E + Fcoef) - (B + D) ^ 2) * (b + d) ^ 2 := by
    ring
  have heven_nonneg :
      0 ≤ (A + C) / 2 * (a + c) ^ 2 + (B + D) * (a + c) * (b + d) +
            (E + Fcoef) / 2 * (b + d) ^ 2 := by
    have hmul : 0 ≤ 2 * (A + C) *
          ((A + C) / 2 * (a + c) ^ 2 + (B + D) * (a + c) * (b + d) +
            (E + Fcoef) / 2 * (b + d) ^ 2) := by
      rw [heven_id]
      positivity
    exact (mul_nonneg_iff_of_pos_left (by positivity)).mp hmul
  have hQ : 0 ≤ Q := by
    rw [hdecomp]
    positivity
  have hF : Fdiff = (2 * (q : ℝ) * (2 * (q : ℝ) - 1)) * Q := by
    dsimp [Fdiff, Q, A, B, C, D, E, Fcoef]
    simp [weightedNormSq, twoCoordContraction, balanced_pairWeightX,
      balanced_pairWeightY, balanced_jointWeight, Fin.sum_univ_three,
      hG00, hG11, hG20, hG21, hG22, ha, hb, hc, hd, hq0, hq1, hq1', hden]
    norm_num
    dsimp [t]
    field_simp [hden, hden', hq0]
    ring
  have hFnonneg : 0 ≤ Fdiff := by
    rw [hF]
    positivity
  dsimp [Fdiff] at hFnonneg
  linarith


/-- **The two-coordinate contraction lemma (Section 5).**

There exist `ε_0 > 0` and `β ∈ [0, 1/2)` such that, for every off-diagonal population `M` within
`ε_0` of balanced and of total mass `≥ 12`, and every `G ∈ H_Y^{(2)}(M)`,
`‖K_M G‖²_X ≤ β² ‖G‖²_Y` in the weighted norms. The proof takes `β = 2/5`: it normalizes `M` to
the real population `M / m` with `s = 1/m ≤ 1/12` and applies
`exists_real_neighborhood_nonneg`, which comes from the explicit computation at the uniform
population and continuity on a compact parameter set. -/
theorem twoCoordContraction_norm_le :
    ∃ ε0 : ℝ, 0 < ε0 ∧ ∃ β : ℝ, 0 ≤ β ∧ β < 1 / 2 ∧
      ∀ M : PopMap, isBalancedPop M ε0 → 12 ≤ totalMass M →
        ∀ G : Fin 3 × Fin 3 → ℝ, isDegenerateY M G →
          weightedNormSq (pairWeightX M) (twoCoordContraction M G)
            ≤ β ^ 2 * weightedNormSq (pairWeightY M) G := by
  rcases exists_real_neighborhood_nonneg with ⟨εN, hεN, hreal⟩
  refine ⟨min εN (1 / 12 : ℝ), ?_, ⟨2 / 5, by norm_num, by norm_num, ?_⟩⟩
  · positivity
  · intro M hbal hm G hG
    let m : ℝ := (totalMass M : ℝ)
    let p : RealPop := fun a b => if a = b then 0 else (M a b : ℝ) / m
    let s : ℝ := 1 / m
    let v : Fin 4 → ℝ := ![G (0, 1), G (0, 2), G (1, 0), G (1, 2)]
    have hmNat : 0 < totalMass M := by omega
    have hmpos : 0 < m := by
      dsimp [m]
      exact_mod_cast hmNat
    have hmne : m ≠ 0 := ne_of_gt hmpos
    have hm12 : (12 : ℝ) ≤ m := by
      dsimp [m]
      exact_mod_cast hm
    have hεsmall : min εN (1 / 12 : ℝ) ≤ 1 / 12 := min_le_right _ _
    have hεlt : min εN (1 / 12 : ℝ) < 1 / 6 := by
      linarith
    have hp : p ∈ realPopBox := by
      intro a b
      by_cases hab : a = b
      · subst b
        simp [p]
      · simp only [p, ite_eq_right hab]
        rw [Set.mem_Icc]
        have hratio :
            |(M a b : ℝ) / m - 1 / 6| ≤ min εN (1 / 12 : ℝ) := by
          simpa [m] using hbal a b hab
        have h := abs_le.mp hratio
        constructor <;> nlinarith
    have hs : s ∈ Set.Icc (0 : ℝ) (1 / 12) := by
      rw [Set.mem_Icc]
      constructor
      · dsimp [s]
        positivity
      · dsimp [s]
        apply (div_le_iff₀ hmpos).2
        nlinarith
    have hbalN :
        ∀ a b : Fin 3, a ≠ b → |p a b - 1 / 6| ≤ εN := by
      intro a b hab
      have hratio :
          |(M a b : ℝ) / (totalMass M : ℝ) - 1 / 6| ≤ εN := by
        exact le_trans (hbal a b hab) (min_le_left _ _)
      simpa [p, m, hab] using hratio
    have hrow2 : ∀ a : Fin 3, 2 ≤ rowMass M a := by
      intro a
      exact rowMass_ge_two_of_isBalancedPop M _ hεlt hm hbal a
    have hcol2 : ∀ b : Fin 3, 2 ≤ columnMass M b := by
      intro b
      exact columnMass_ge_two_of_isBalancedPop M _ hεlt hm hbal b
    have hrowge : ∀ a : Fin 3, 1 ≤ rowMass M a := by
      intro a
      have h := hrow2 a
      omega
    have hcolge : ∀ b : Fin 3, 1 ≤ columnMass M b := by
      intro b
      have h := hcol2 b
      omega
    have hMpos : ∀ a b : Fin 3, a ≠ b → 0 < M a b := by
      intro a b hab
      exact cell_nat_pos_of_isBalancedPop M _ hεlt hm hbal a b hab
    have hrow : ∀ a : Fin 3,
        realRowMass p a = (rowMass M a : ℝ) / m := by
      intro a
      fin_cases a <;>
        simp [p, realRowMass, rowMass, Fin.sum_univ_three] <;>
        field_simp [hmne]
    have hcol : ∀ b : Fin 3,
        realColumnMass p b = (columnMass M b : ℝ) / m := by
      intro b
      fin_cases b <;>
        simp [p, realColumnMass, columnMass, Fin.sum_univ_three] <;>
        field_simp [hmne]
    have hJ : ∀ a1 a2 b1 b2 : Fin 3,
        realJointWeight p s a1 a2 b1 b2 =
          (jointWeight M a1 a2 b1 b2 : ℝ) / m ^ 2 := by
      intro a1 a2 b1 b2
      by_cases h1 : a1 = b1
      · rw [jointWeight_zero_of_first_diag M a1 a2 b1 b2 h1]
        simp [realJointWeight, h1]
      · by_cases h2 : a2 = b2
        · rw [jointWeight_zero_of_second_diag M a1 a2 b1 b2 h2]
          simp [realJointWeight, h1, h2]
        · rw [jointWeight_formula M a1 a2 b1 b2 h1 h2]
          by_cases htype : a1 = a2 ∧ b1 = b2
          · rcases htype with ⟨ha, hb⟩
            subst a2
            subst b2
            have hMone : 1 ≤ M a1 b1 := by
              exact Nat.succ_le_iff.mpr (hMpos a1 b1 h1)
            simp [realJointWeight, p, s, h1]
            rw [Nat.cast_sub hMone]
            field_simp [hmne]
            norm_num
          · simp [realJointWeight, p, h1, h2, htype]
            field_simp [hmne]
    have hs_mul : m * s = 1 := by
      dsimp [s]
      field_simp [hmne]
    have hX : ∀ a1 a2 : Fin 3,
        realPairWeightX p s a1 a2 =
          (pairWeightX M a1 a2 : ℝ) / m ^ 2 := by
      intro a1 a2
      rw [realPairWeightX_formula p s, pairWeightX_formula]
      simp_rw [hrow]
      by_cases hsame : a1 = a2
      · subst a2
        simp only [ite_true]
        rw [Nat.cast_mul, Nat.cast_sub (hrowge a1)]
        field_simp [hmne]
        simp [hs_mul]
      · simp only [ite_eq_right hsame]
        field_simp [hmne]
        simp [Nat.cast_mul]
    have hY : ∀ b1 b2 : Fin 3,
        realPairWeightY p s b1 b2 =
          (pairWeightY M b1 b2 : ℝ) / m ^ 2 := by
      intro b1 b2
      rw [realPairWeightY_formula p s, pairWeightY_formula]
      simp_rw [hcol]
      by_cases hsame : b1 = b2
      · subst b2
        simp only [ite_true]
        rw [Nat.cast_mul, Nat.cast_sub (hcolge b1)]
        field_simp [hmne]
        simp [hs_mul]
      · simp only [ite_eq_right hsame]
        field_simp [hmne]
        simp [Nat.cast_mul]
    have hnum : ∀ a1 a2 : Fin 3,
        (∑ b1 : Fin 3, ∑ b2 : Fin 3,
          realJointWeight p s a1 a2 b1 b2 * G (b1, b2)) =
        (∑ b1 : Fin 3, ∑ b2 : Fin 3,
          (jointWeight M a1 a2 b1 b2 : ℝ) * G (b1, b2)) / m ^ 2 := by
      intro a1 a2
      simp only [Fin.sum_univ_three]
      simp_rw [hJ]
      field_simp [hmne]
    have hK : realTwoCoordContraction p s G =
        twoCoordContraction M G := by
      have hXpos : ∀ a1 a2 : Fin 3, 0 < (pairWeightX M a1 a2 : ℝ) := by
        intro a1 a2
        exact pairWeightX_pos_of_isBalancedPop M _ hεlt hm hbal a1 a2
      funext x
      rcases x with ⟨a1, a2⟩
      have hden : (pairWeightX M a1 a2 : ℝ) ≠ 0 :=
        ne_of_gt (hXpos a1 a2)
      simp only [realTwoCoordContraction, twoCoordContraction]
      rw [hnum a1 a2, hX a1 a2]
      simp [hden]
      field_simp [hmne, hden]
    have hparam : realParameterizedG p s v = G := by
      have hc0 : 2 ≤ columnMass M (0 : Fin 3) := hcol2 0
      have hc1 : 2 ≤ columnMass M (1 : Fin 3) := hcol2 1
      have hc2 : 2 ≤ columnMass M (2 : Fin 3) := hcol2 2
      have hC0 : 0 < (columnMass M (0 : Fin 3) : ℝ) := by
        exact_mod_cast (show 0 < columnMass M (0 : Fin 3) by omega)
      have hC1 : 0 < (columnMass M (1 : Fin 3) : ℝ) := by
        exact_mod_cast (show 0 < columnMass M (1 : Fin 3) by omega)
      have hC2 : 0 < (columnMass M (2 : Fin 3) : ℝ) := by
        exact_mod_cast (show 0 < columnMass M (2 : Fin 3) by omega)
      have hD0 : (columnMass M (0 : Fin 3) : ℝ) - 1 ≠ 0 := by
        have h : (2 : ℝ) ≤ (columnMass M (0 : Fin 3) : ℝ) := by
          exact_mod_cast hc0
        linarith
      have hD1 : (columnMass M (1 : Fin 3) : ℝ) - 1 ≠ 0 := by
        have h : (2 : ℝ) ≤ (columnMass M (1 : Fin 3) : ℝ) := by
          exact_mod_cast hc1
        linarith
      have hD2 : (columnMass M (2 : Fin 3) : ℝ) - 1 ≠ 0 := by
        have h : (2 : ℝ) ≤ (columnMass M (2 : Fin 3) : ℝ) := by
          exact_mod_cast hc2
        linarith
      rcases degenerateY_parameterization M _ hεlt hm hbal G hG with
        ⟨hG20, hG21, hG00, hG11, hG22⟩
      have hG20lin := hG20
      have hG21lin := hG21
      have hG00lin := hG00
      have hG11lin := hG11
      have hG22lin := hG22
      field_simp [hC2] at hG20lin hG21lin
      field_simp [hD0] at hG00lin
      field_simp [hD1] at hG11lin
      rw [hG20, hG21] at hG22lin
      field_simp [hD2, hC2] at hG22lin
      funext x
      rcases x with ⟨a, b⟩
      fin_cases a <;> fin_cases b
      · simp [realParameterizedG, hcol, s, v]
        field_simp [hmne, hD0]
        nlinarith only [hG00lin]
      · simp [realParameterizedG, v]
      · simp [realParameterizedG, v]
      · simp [realParameterizedG, v]
      · simp [realParameterizedG, hcol, s, v]
        field_simp [hmne, hD1]
        nlinarith only [hG11lin]
      · simp [realParameterizedG, v]
      · simp [realParameterizedG, hcol, v]
        field_simp [hmne, hC2]
        nlinarith only [hG20lin]
      · simp [realParameterizedG, hcol, v]
        field_simp [hmne, hC2]
        nlinarith only [hG21lin]
      · simp [realParameterizedG, hcol, s, v]
        field_simp [hmne, hD2, hC2]
        nlinarith only [hG22lin]
    have hXnorm :
        realWeightedNormSq (realPairWeightX p s)
            (twoCoordContraction M G) =
          weightedNormSq (pairWeightX M) (twoCoordContraction M G) / m ^ 2 := by
      simp [realWeightedNormSq, weightedNormSq, Fin.sum_univ_three]
      simp_rw [hX]
      field_simp [hmne]
    have hYnorm :
        realWeightedNormSq (realPairWeightY p s) G =
          weightedNormSq (pairWeightY M) G / m ^ 2 := by
      simp [realWeightedNormSq, weightedNormSq, Fin.sum_univ_three]
      simp_rw [hY]
      field_simp [hmne]
    have hF := hreal p s v hp hs hbalN
    rw [realContractionDiff] at hF
    rw [hparam, hK, hXnorm, hYnorm] at hF
    have hmul := mul_nonneg (sq_nonneg m) hF
    field_simp [hmne] at hmul
    nlinarith [hmul]

/-! ## Section 6: the residual population after exposing pair-types

The §6 argument applies `twoCoordContraction_norm_le` to the residual population left after
exposing the first `k-2` pair-types.  This requires the residual to stay inside the
`ε₀`-neighbourhood of uniform, which is the estimate below: if `r` tokens have been removed from
the balanced population (`n` per off-diagonal cell), each cell has moved by at most
`5r/(6(6n-r))`, so exposing `r ≤ δ·6n` pair-types with `δ` small keeps the residual inside the
neighbourhood the contraction lemma requires.

The hypotheses are stated additively (`totalMass M + r = 6n`, `n ≤ M a b + r`) so that the
statement is free of truncated subtraction.

This section supplies the residual-population bound and the finite tower identity used in
Section 6. The junta-filtration contraction and the resulting Dirichlet estimate are in later
modules, ending with `walkE_ge_sub_dirichlet` in `Slice.BKM.Gap.TheoremBHalf`. -/

/-- **The §6 residual-population estimate.**  A population that started balanced at `n` per
off-diagonal cell and has lost `r` tokens in total -- hence at most `r` from any single cell --
is still within `5r/(6(6n-r))` of uniform in every cell. -/
lemma isBalancedPop_of_residual (n r : ℕ) (M : PopMap)
    (hmass : totalMass M + r = 6 * n)
    (hlow : ∀ a b : Fin 3, a ≠ b → n ≤ M a b + r)
    (hhigh : ∀ a b : Fin 3, a ≠ b → M a b ≤ n)
    (hr : r < 6 * n) :
    isBalancedPop M (5 * (r : ℝ) / (6 * (6 * (n : ℝ) - (r : ℝ)))) := by
  intro a b hab
  have hmassR : (totalMass M : ℝ) = 6 * (n : ℝ) - (r : ℝ) := by
    have : ((totalMass M + r : ℕ) : ℝ) = ((6 * n : ℕ) : ℝ) := by exact_mod_cast hmass
    push_cast at this
    linarith
  have hmpos : (0 : ℝ) < 6 * (n : ℝ) - (r : ℝ) := by
    have : (r : ℝ) < 6 * (n : ℝ) := by exact_mod_cast hr
    linarith
  have hlowR : (n : ℝ) ≤ (M a b : ℝ) + (r : ℝ) := by
    have := hlow a b hab
    exact_mod_cast this
  have hhighR : (M a b : ℝ) ≤ (n : ℝ) := by
    have := hhigh a b hab
    exact_mod_cast this
  have hrR : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  rw [hmassR]
  have hkey : (M a b : ℝ) / (6 * (n : ℝ) - (r : ℝ)) - 1 / 6
      = (6 * (M a b : ℝ) - 6 * (n : ℝ) + (r : ℝ)) / (6 * (6 * (n : ℝ) - (r : ℝ))) := by
    field_simp
    ring
  rw [hkey, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 6 * (6 * (n : ℝ) - (r : ℝ)))]
  have hnum : |6 * (M a b : ℝ) - 6 * (n : ℝ) + (r : ℝ)| ≤ 5 * (r : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  exact div_le_div_of_nonneg_right hnum (by positivity)

/-- **The §6 tower property.**  If an exposure map `π` has all fibers of the same size, the
uniform average splits as the average over exposures of the average over the fiber:
`E_x g = E_w E_{x : π x = w} g`. This is the finite tower identity needed to average
fiberwise estimates, including `E_w‖f_w‖² = ‖f‖²` when applied to squared functions. -/
lemma avg_eq_avg_avgOn_fiber {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Nonempty α] [Nonempty β]
    (π : α → β) (c : ℕ) (hc : 0 < c)
    (hfiber : ∀ w : β, (Finset.univ.filter (fun x : α => π x = w)).card = c)
    (g : α → ℝ) :
    Probability.avg g = Probability.avg (fun w : β =>
      Probability.avgOn (Finset.univ.filter (fun x : α => π x = w)) g) := by
  classical
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hcard : Fintype.card α = Fintype.card β * c := by
    have hsum := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset α)) (t := (Finset.univ : Finset β))
      (f := π) (fun x _ => Finset.mem_univ _)
    rw [Finset.card_univ] at hsum
    rw [hsum, Finset.sum_congr rfl (fun w _ => hfiber w), Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
  have hcardR : (Fintype.card α : ℝ) = (Fintype.card β : ℝ) * (c : ℝ) := by
    exact_mod_cast hcard
  have hβpos : (0 : ℝ) < (Fintype.card β : ℝ) := by
    have : 0 < Fintype.card β := Fintype.card_pos
    exact_mod_cast this
  have hinner : ∀ w : β,
      Probability.avgOn (Finset.univ.filter (fun x : α => π x = w)) g
        = (∑ x ∈ Finset.univ.filter (fun x : α => π x = w), g x) / (c : ℝ) := by
    intro w
    unfold Probability.avgOn
    rw [dite_eq_right (by rw [hfiber w]; omega), hfiber w]
  have houter : Probability.avg (fun w : β =>
      Probability.avgOn (Finset.univ.filter (fun x : α => π x = w)) g)
      = (∑ w : β, (∑ x ∈ Finset.univ.filter (fun x : α => π x = w), g x))
          / ((Fintype.card β : ℝ) * (c : ℝ)) := by
    unfold Probability.avg
    rw [Finset.sum_congr rfl (fun w _ => hinner w), ← Finset.sum_div]
    field_simp
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset α)) (t := (Finset.univ : Finset β))
    (g := π) (f := g) (fun x _ => Finset.mem_univ _)
  rw [houter, hfib, ← hcardR]
  rfl

/-! ### Juntas

The `k`-coordinate junta space is the setting of step (i) of the §6 compression lemma.  This
section records the basic facts: juntas form a subspace, they are monotone in the coordinate set,
the coordinate action transports them along the permutation, and the degree-one generators are
one-coordinate juntas. -/

/-- `h` is an `S`-junta: it depends only on the coordinates in `S`. -/
def IsJunta (n : ℕ) (S : Finset (Fin (6 * n))) (h : MultiSlice n → ℝ) : Prop :=
  ∀ x y : MultiSlice n, (∀ i ∈ S, x.1 i = y.1 i) → h x = h y

lemma isJunta_const (n : ℕ) (S : Finset (Fin (6 * n))) (c : ℝ) :
    IsJunta n S (fun _ => c) := fun _ _ _ => rfl

lemma IsJunta.mono {n : ℕ} {S T : Finset (Fin (6 * n))} {h : MultiSlice n → ℝ}
    (hST : S ⊆ T) (hJ : IsJunta n S h) : IsJunta n T h :=
  fun x y hxy => hJ x y (fun i hi => hxy i (hST hi))

lemma IsJunta.add {n : ℕ} {S : Finset (Fin (6 * n))} {f g : MultiSlice n → ℝ}
    (hf : IsJunta n S f) (hg : IsJunta n S g) : IsJunta n S (f + g) :=
  fun x y hxy => by
    show f x + g x = f y + g y
    rw [hf x y hxy, hg x y hxy]

lemma IsJunta.sub {n : ℕ} {S : Finset (Fin (6 * n))} {f g : MultiSlice n → ℝ}
    (hf : IsJunta n S f) (hg : IsJunta n S g) : IsJunta n S (f - g) :=
  fun x y hxy => by
    show f x - g x = f y - g y
    rw [hf x y hxy, hg x y hxy]

lemma IsJunta.smul {n : ℕ} {S : Finset (Fin (6 * n))} {f : MultiSlice n → ℝ} (c : ℝ)
    (hf : IsJunta n S f) : IsJunta n S (fun x => c * f x) :=
  fun x y hxy => by
    show c * f x = c * f y
    rw [hf x y hxy]

/-- The coordinate action transports juntas along the permutation. -/
lemma IsJunta.actOnFun {n : ℕ} {S : Finset (Fin (6 * n))} {h : MultiSlice n → ℝ}
    (τ : Equiv.Perm (Fin (6 * n))) (hJ : IsJunta n S h) :
    IsJunta n (S.image τ.symm) (actOnFun n τ h) := by
  intro x y hxy
  refine hJ (coordAct n τ x) (coordAct n τ y) (fun i hi => ?_)
  have : τ.symm i ∈ S.image τ.symm := Finset.mem_image_of_mem _ hi
  exact hxy (τ.symm i) this

/-- Each degree-one generator is a one-coordinate junta. -/
lemma isJunta_coordIndicator (n : ℕ) (i : Fin (6 * n)) (a : Fin 3) :
    IsJunta n {i} (coordIndicator n i a) := by
  intro x y hxy
  have hi : x.1 i = y.1 i := hxy i (Finset.mem_singleton_self i)
  simp [coordIndicator, hi]

end Slice.BKM.Gap
