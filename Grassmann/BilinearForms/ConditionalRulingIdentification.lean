import Grassmann.BilinearForms.JointRowReadout
import Grassmann.BilinearForms.Sign
import Grassmann.BilinearForms.Cross.FourierExpansion
import Probability.Average.Fubini
import Probability.Average.L2

/-!
# Conditional identification of row rulings

Conditioning on the row readout `uᵀ T = z` of a nonzero row direction `u` identifies the
`u`-ruling marginal. On such a fiber the characters of the `u`-ruling are constant and the
characters of every other nonzero row ruling average to zero (translate the fiber by a matrix
whose `u`-readout vanishes and whose second readout flips the character). Consequently, for every
real `f`, `rowRulingMarginal f u z` equals the conditional mean of `f` on the fiber minus the
global mean of `f`. The file also proves the Fubini identity for row readouts, the `L²`
contraction of conditioning, and the bound `|rowRulingMarginal g u z| ≤ 2` for `±1`-valued `g`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

open scoped BigOperators


/-- Translation by a matrix in the kernel of a row readout permutes each readout fiber. -/
def rowFiberTranslationEquiv {p q : ℕ} (u : Fin p → F2) (K : MatrixSpace p q)
    (hK : rowReadout u K = 0) (z : Fin q → F2) :
    {T : MatrixSpace p q // rowReadout u T = z} ≃
      {T : MatrixSpace p q // rowReadout u T = z} where
  toFun T := ⟨T.1 + K, by
    rw [← rowReadoutLinear_apply, map_add, rowReadoutLinear_apply, rowReadoutLinear_apply]
    rw [T.2, hK, add_zero]⟩
  invFun T := ⟨T.1 + K, by
    rw [← rowReadoutLinear_apply, map_add, rowReadoutLinear_apply, rowReadoutLinear_apply]
    rw [T.2, hK, add_zero]⟩
  left_inv T := by
    apply Subtype.ext
    ext i j
    simp [f2_add_self, add_assoc]
  right_inv T := by
    apply Subtype.ext
    ext i j
    simp [f2_add_self, add_assoc]

/-- A character from a distinct nonzero row ruling has zero average on a fixed row fiber. -/
theorem conditionalRowAverage_matrixCharacter_outerProduct_eq_zero_of_ne {p q : ℕ}
    (u u' : Fin p → F2) (hu : u ≠ 0) (hu' : u' ≠ 0) (hne : u ≠ u')
    (w : Fin q → F2) (hw : w ≠ 0) (z : Fin q → F2) :
    conditionalRowAverage u (matrixCharacter (outerProduct u' w)) z = 0 := by
  classical
  rcases exists_apply_eq_one_of_ne_zero hw with ⟨j, hwj⟩
  let t : Fin q → F2 := Pi.single j 1
  have hwt : dotProduct w t = 1 := by
    simp [t, dotProduct, Pi.single_apply, hwj]
  rcases jointRowReadout_surjective (q := q) hu hu' hne (0, t) with ⟨K, hK⟩
  have hKu : rowReadout u K = 0 := congrArg Prod.fst hK
  have hKu' : rowReadout u' K = t := congrArg Prod.snd hK
  have hcharK : matrixCharacter (outerProduct u' w) K = -1 := by
    rw [matrixCharacter_outerProduct, hKu', hwt]
    exact f2Sign_one
  let e := rowFiberTranslationEquiv u K hKu z
  let charOnFiber : {T : MatrixSpace p q // rowReadout u T = z} → ℝ :=
    fun T => matrixCharacter (outerProduct u' w) T.1
  let S : ℝ := ∑ T, charOnFiber T
  have hshift : S = ∑ T, charOnFiber (e T) := by
    exact (Equiv.sum_comp e charOnFiber).symm
  have hneg : (∑ T, charOnFiber (e T)) = -S := by
    calc
      (∑ T, charOnFiber (e T)) = ∑ T, -charOnFiber T := by
        apply Finset.sum_congr rfl
        intro T _
        dsimp [charOnFiber, e, rowFiberTranslationEquiv]
        rw [matrixCharacter_add_right, hcharK]
        ring
      _ = -S := by
        simp [S]
  have hS : S = 0 := by
    linarith [hshift.trans hneg]
  unfold conditionalRowAverage Probability.avg
  change S / (Fintype.card {T : MatrixSpace p q // rowReadout u T = z} : ℝ) = 0
  rw [hS]
  simp

/-- A distinct nonzero row readout remains uniform after conditioning on one row readout. -/
theorem conditionalRowAverage_comp_rowReadout_eq_avg_of_ne {p q : ℕ}
    (u u' : NonzeroVector p) (hne : u.1 ≠ u'.1)
    (F : (Fin q → F2) → ℝ) (z : Fin q → F2) :
    conditionalRowAverage u.1 (fun T => F (rowReadout u'.1 T)) z = Probability.avg F := by
  let K := LinearMap.ker (rowReadoutLinear (q := q) u.1)
  let L : K →ₗ[F2] (Fin q → F2) :=
    (rowReadoutLinear u'.1).comp K.subtype
  have hL : Function.Surjective L := by
    intro z'
    obtain ⟨T, hT⟩ := jointRowReadout_surjective u.2 u'.2 hne (0, z')
    let k : K := ⟨T, congrArg Prod.fst hT⟩
    refine ⟨k, ?_⟩
    exact congrArg Prod.snd hT
  obtain ⟨T₀, hT₀⟩ := jointRowReadout_surjective u.2 u'.2 hne (z, 0)
  have hT₀u : rowReadoutLinear u.1 T₀ = z := congrArg Prod.fst hT₀
  have hT₀u' : rowReadout u'.1 T₀ = 0 := congrArg Prod.snd hT₀
  let e := Grassmann.linearMapKerEquivFiber
    (rowReadoutLinear u.1) T₀ hT₀u
  unfold conditionalRowAverage
  calc
    Probability.avg (fun T : {T : MatrixSpace p q // rowReadout u.1 T = z} =>
        F (rowReadout u'.1 T.1)) =
      Probability.avg (fun k : K => F (rowReadout u'.1 (e k).1)) := by
        symm
        exact Probability.avg_equiv e
          (fun T : {T : MatrixSpace p q // rowReadout u.1 T = z} =>
            F (rowReadout u'.1 T.1))
    _ = Probability.avg (fun k : K => F (L k)) := by
      apply Probability.avg_eq_of_const
      intro k
      congr 1
      dsimp [e, Grassmann.linearMapKerEquivFiber]
      rw [← rowReadoutLinear_apply, map_add, rowReadoutLinear_apply,
        rowReadoutLinear_apply, hT₀u', zero_add]
      rfl
    _ = Probability.avg F := by
      exact Grassmann.avg_comp_surjective_linearMap L hL F

/-- Conditioning a row-readout function on its own row readout evaluates it at the label. -/
theorem conditionalRowAverage_comp_rowReadout_same {p q : ℕ}
    (u : NonzeroVector p) (F : (Fin q → F2) → ℝ) (z : Fin q → F2) :
    conditionalRowAverage u.1 (fun T => F (rowReadout u.1 T)) z = F z := by
  let T₀ : MatrixSpace p q := Classical.choose (rowReadoutLinear_surjective (q := q) u.2 z)
  have hT₀ : rowReadout u.1 T₀ = z :=
    Classical.choose_spec (rowReadoutLinear_surjective (q := q) u.2 z)
  let fiberPoint : {T : MatrixSpace p q // rowReadout u.1 T = z} := ⟨T₀, hT₀⟩
  have : Nonempty {T : MatrixSpace p q // rowReadout u.1 T = z} := ⟨fiberPoint⟩
  unfold conditionalRowAverage
  calc
    Probability.avg (fun T : {T : MatrixSpace p q // rowReadout u.1 T = z} =>
        F (rowReadout u.1 T.1)) =
      Probability.avg (fun _ : {T : MatrixSpace p q // rowReadout u.1 T = z} => F z) := by
        apply Probability.avg_eq_of_const
        intro T
        rw [T.2]
    _ = F z := Probability.avg_const _

/-- A nonzero row readout of a uniform matrix is uniformly distributed. -/
theorem avg_comp_nonzeroRowReadout {p q : ℕ} (u : NonzeroVector p)
    (F : (Fin q → F2) → ℝ) :
    Probability.avg (fun T : MatrixSpace p q => F (rowReadout u.1 T)) = Probability.avg F := by
  change Probability.avg (fun T : MatrixSpace p q => F (rowReadoutLinear u.1 T)) = Probability.avg F
  exact Grassmann.avg_comp_surjective_linearMap (rowReadoutLinear u.1)
    (rowReadoutLinear_surjective u.2) F

/-- Conditioning a ruling marginal on its own readout returns its value at the fiber label. -/
theorem conditionalRowAverage_rowRulingMarginal_same {p q : ℕ}
    (f : MatrixSpace p q → ℝ) (u : NonzeroVector p) (z : Fin q → F2) :
    conditionalRowAverage u.1 (fun T => rowRulingMarginal f u (rowReadout u.1 T)) z =
      rowRulingMarginal f u z := by
  let T₀ : MatrixSpace p q := Classical.choose (rowReadoutLinear_surjective (q := q) u.2 z)
  have hT₀ : rowReadout u.1 T₀ = z :=
    Classical.choose_spec (rowReadoutLinear_surjective (q := q) u.2 z)
  let fiberPoint : {T : MatrixSpace p q // rowReadout u.1 T = z} := ⟨T₀, hT₀⟩
  have : Nonempty {T : MatrixSpace p q // rowReadout u.1 T = z} := ⟨fiberPoint⟩
  unfold conditionalRowAverage
  calc
    Probability.avg (fun T : {T : MatrixSpace p q // rowReadout u.1 T = z} =>
        rowRulingMarginal f u (rowReadout u.1 T.1)) =
        Probability.avg (fun _ : {T : MatrixSpace p q // rowReadout u.1 T = z} =>
          rowRulingMarginal f u z) := by
      apply Probability.avg_eq_of_const
      intro T
      rw [T.2]
    _ = rowRulingMarginal f u z := Probability.avg_const _

/-- Conditioning the marginal of a different nonzero row ruling on the `u`-readout gives zero. -/
theorem conditionalRowAverage_rowRulingMarginal_eq_zero_of_ne {p q : ℕ}
    (f : MatrixSpace p q → ℝ) (u u' : NonzeroVector p) (hne : u.1 ≠ u'.1)
    (z : Fin q → F2) :
    conditionalRowAverage u.1 (fun T => rowRulingMarginal f u' (rowReadout u'.1 T)) z = 0 := by
  unfold conditionalRowAverage rowRulingMarginal
  rw [Probability.avg_sum_comm]
  apply Finset.sum_eq_zero
  intro w _
  calc
    Probability.avg (fun T : {T : MatrixSpace p q // rowReadout u.1 T = z} =>
        matrixFourierCoeff f (outerProduct u'.1 w.1) *
          f2Sign (dotProduct w.1 (rowReadout u'.1 T.1))) =
        matrixFourierCoeff f (outerProduct u'.1 w.1) *
          conditionalRowAverage u.1 (matrixCharacter (outerProduct u'.1 w.1)) z := by
      rw [Probability.avg_mul_left]
      congr 1
      unfold conditionalRowAverage
      apply Probability.avg_eq_of_const
      intro T
      rw [matrixCharacter_outerProduct]
    _ = 0 := by
      rw [conditionalRowAverage_matrixCharacter_outerProduct_eq_zero_of_ne
        u.1 u'.1 u.2 u'.2 hne w.1 w.2 z]
      ring

/-- Conditioning the rank-at-most-one projection on `uᵀ T = z` gives the mean of `f` plus the
`u`-ruling marginal at `z`. -/
theorem conditionalRowAverage_rankAtMostOneProjection {p q : ℕ}
    (f : MatrixSpace p q → ℝ) (u : NonzeroVector p) (z : Fin q → F2) :
    conditionalRowAverage u.1 (rankAtMostOneProjection f) z =
      Probability.avg f + rowRulingMarginal f u z := by
  let T₀ : MatrixSpace p q := Classical.choose (rowReadoutLinear_surjective (q := q) u.2 z)
  have hT₀ : rowReadout u.1 T₀ = z :=
    Classical.choose_spec (rowReadoutLinear_surjective (q := q) u.2 z)
  let fiberPoint : {T : MatrixSpace p q // rowReadout u.1 T = z} := ⟨T₀, hT₀⟩
  have : Nonempty {T : MatrixSpace p q // rowReadout u.1 T = z} := ⟨fiberPoint⟩
  unfold conditionalRowAverage
  calc
    Probability.avg (fun T : {T : MatrixSpace p q // rowReadout u.1 T = z} =>
        rankAtMostOneProjection f T.1) =
        Probability.avg (fun T : {T : MatrixSpace p q // rowReadout u.1 T = z} =>
          Probability.avg f +
            ∑ u' : NonzeroVector p, rowRulingMarginal f u' (rowReadout u'.1 T.1)) := by
      apply Probability.avg_eq_of_const
      intro T
      exact rankAtMostOneProjection_eq_avg_add_sum_rowRulingMarginal f T.1
    _ = Probability.avg (fun _ : {T : MatrixSpace p q // rowReadout u.1 T = z} => Probability.avg f) +
        Probability.avg (fun T : {T : MatrixSpace p q // rowReadout u.1 T = z} =>
          ∑ u' : NonzeroVector p, rowRulingMarginal f u' (rowReadout u'.1 T.1)) := by
      rw [Probability.avg_add]
    _ = Probability.avg f +
        ∑ u' : NonzeroVector p,
          conditionalRowAverage u.1
            (fun T => rowRulingMarginal f u' (rowReadout u'.1 T)) z := by
      rw [Probability.avg_const, Probability.avg_sum_comm]
      rfl
    _ = Probability.avg f + rowRulingMarginal f u z := by
      congr 1
      rw [Finset.sum_eq_single u]
      · exact conditionalRowAverage_rowRulingMarginal_same f u z
      · intro u' _ hu'
        apply conditionalRowAverage_rowRulingMarginal_eq_zero_of_ne f u u'
        intro heq
        apply hu'
        exact Subtype.ext heq.symm
      · intro huMissing
        exact False.elim (huMissing (Finset.mem_univ u))

/-- Finite Fubini for a row readout: averaging conditional fiber means against a function of
the readout is the same as averaging the corresponding product on matrix space. -/
theorem avg_conditionalRowAverage_mul {p q : ℕ}
    (u : NonzeroVector p) (f : MatrixSpace p q → ℝ) (h : (Fin q → F2) → ℝ) :
    Probability.avg (fun z => conditionalRowAverage u.1 f z * h z) =
      Probability.avg (fun T => f T * h (rowReadout u.1 T)) := by
  classical
  let L := rowReadoutLinear (q := q) u.1
  have hL : Function.Surjective L := rowReadoutLinear_surjective u.2
  let E := Grassmann.linearMapEquivProdKerOfSurjective L hL
  have hEfst (T : MatrixSpace p q) : (E T).1 = rowReadout u.1 T := by
    rfl
  have hfiber (z : Fin q → F2) :
      conditionalRowAverage u.1 f z =
        Probability.avg (fun k : LinearMap.ker L => f (E.symm (z, k))) := by
    let x₀ : MatrixSpace p q := E.symm (z, 0)
    have hx₀ : L x₀ = z := by
      change (E (E.symm (z, 0))).1 = z
      simp
    let e := Grassmann.linearMapKerEquivFiber L x₀ hx₀
    calc
      conditionalRowAverage u.1 f z =
          Probability.avg (fun x : {x : MatrixSpace p q // L x = z} => f x.1) := by
        rfl
      _ = Probability.avg (fun k : LinearMap.ker L => f (e k).1) := by
        exact (Probability.avg_equiv e
          (fun x : {x : MatrixSpace p q // L x = z} => f x.1)).symm
      _ = Probability.avg (fun k : LinearMap.ker L => f (E.symm (z, k))) := by
        apply Probability.avg_eq_of_const
        intro k
        congr 1
        dsimp [e, x₀, E, Grassmann.linearMapKerEquivFiber,
          Grassmann.linearMapEquivProdKerOfSurjective]
        abel
  calc
    Probability.avg (fun z => conditionalRowAverage u.1 f z * h z) =
        Probability.avg (fun z =>
          Probability.avg (fun k : LinearMap.ker L => f (E.symm (z, k)) * h z)) := by
      apply Probability.avg_eq_of_const
      intro z
      rw [hfiber]
      calc
        Probability.avg (fun k : LinearMap.ker L => f (E.symm (z, k))) * h z =
            h z * Probability.avg (fun k : LinearMap.ker L => f (E.symm (z, k))) := by
          ring
        _ = Probability.avg (fun k : LinearMap.ker L => h z * f (E.symm (z, k))) := by
          rw [Probability.avg_mul_left]
        _ = Probability.avg (fun k : LinearMap.ker L => f (E.symm (z, k)) * h z) := by
          apply Probability.avg_eq_of_const
          intro k
          ring
    _ = Probability.avg (fun pair : (Fin q → F2) × LinearMap.ker L =>
        f (E.symm pair) * h pair.1) := by
      rw [← Probability.avg_prod_eq_avg_avg]
    _ = Probability.avg (fun T : MatrixSpace p q => f T * h (rowReadout u.1 T)) := by
      rw [← Probability.avg_equiv E
        (fun pair : (Fin q → F2) × LinearMap.ker L =>
          f (E.symm pair) * h pair.1)]
      apply Probability.avg_eq_of_const
      intro T
      rw [Equiv.symm_apply_apply, hEfst]

/-- Conditional expectation onto one nonzero row readout contracts normalized squared
`L²` norm. -/
theorem avg_sq_conditionalRowAverage_le {p q : ℕ}
    (u : NonzeroVector p) (f : MatrixSpace p q → ℝ) :
    Probability.avg (fun z => conditionalRowAverage u.1 f z ^ 2) ≤
      Probability.avg (fun T => f T ^ 2) := by
  calc
    Probability.avg (fun z => conditionalRowAverage u.1 f z ^ 2) ≤
        Probability.avg (fun z => conditionalRowAverage u.1 (fun T => f T ^ 2) z) := by
      apply Probability.avg_le_avg
      intro z
      let T₀ : MatrixSpace p q :=
        Classical.choose (rowReadoutLinear_surjective (q := q) u.2 z)
      have hT₀ : rowReadout u.1 T₀ = z :=
        Classical.choose_spec (rowReadoutLinear_surjective (q := q) u.2 z)
      let fiberPoint : {T : MatrixSpace p q // rowReadout u.1 T = z} := ⟨T₀, hT₀⟩
      let : Nonempty {T : MatrixSpace p q // rowReadout u.1 T = z} := ⟨fiberPoint⟩
      exact Probability.sq_avg_le_avg_sq_finite
        (fun T : {T : MatrixSpace p q // rowReadout u.1 T = z} => f T.1)
    _ = Probability.avg (fun T => f T ^ 2) := by
      have hFubini := avg_conditionalRowAverage_mul u (fun T => f T ^ 2) (fun _ => 1)
      simpa using hFubini

/-- Conditional expectation onto a row readout contracts normalized squared `L²`
distance between two real functions. -/
theorem avg_sq_sub_conditionalRowAverage_le {p q : ℕ}
    (u : NonzeroVector p) (f g : MatrixSpace p q → ℝ) :
    Probability.avg (fun z =>
      (conditionalRowAverage u.1 f z - conditionalRowAverage u.1 g z) ^ 2) ≤
      Probability.avg (fun T => (f T - g T) ^ 2) := by
  have hconditional :
      (fun z => conditionalRowAverage u.1 f z - conditionalRowAverage u.1 g z) =
        conditionalRowAverage u.1 (fun T => f T - g T) := by
    funext z
    unfold conditionalRowAverage
    rw [Probability.avg_sub]
  rw [show (fun z =>
      (conditionalRowAverage u.1 f z - conditionalRowAverage u.1 g z) ^ 2) =
      fun z => conditionalRowAverage u.1 (fun T => f T - g T) z ^ 2 by
    funext z
    rw [← congrFun hconditional z]]
  exact avg_sq_conditionalRowAverage_le u (fun T => f T - g T)

/-- Conditioning on `uᵀT` retains exactly the Fourier coefficients on the `u` row ruling. -/
theorem vectorFourierCoeff_conditionalRowAverage {p q : ℕ}
    (u : NonzeroVector p) (f : MatrixSpace p q → ℝ) (w : Fin q → F2) :
    vectorFourierCoeff (conditionalRowAverage u.1 f) w =
      matrixFourierCoeff f (outerProduct u.1 w) := by
  unfold vectorFourierCoeff Boolean.fourierCoeff
  change Probability.avg (fun z =>
      conditionalRowAverage u.1 f z * f2Sign (dotProduct w z)) =
    matrixFourierCoeff f (outerProduct u.1 w)
  rw [avg_conditionalRowAverage_mul]
  unfold matrixFourierCoeff
  apply Probability.avg_eq_of_const
  intro T
  rw [matrixCharacter_outerProduct]

/-- The row-ruling marginal as a conditional mean: for every real `f`, the `u`-ruling marginal at
`z` is the conditional mean of `f` on `uᵀ T = z` minus the global mean. The proof applies Fourier
inversion on `F₂^q` to the conditional average. -/
theorem rowRulingMarginal_eq_conditionalRowAverage_sub_avg {p q : ℕ}
    (f : MatrixSpace p q → ℝ) (u : NonzeroVector p) (z : Fin q → F2) :
    rowRulingMarginal f u z = conditionalRowAverage u.1 f z - Probability.avg f := by
  have hinversion := Boolean.fourierInversion
    (B := UniqueGames.dotPairing (ι := Fin q))
    UniqueGames.dotPairing_flip_nondegenerate
    (conditionalRowAverage u.1 f) z
  change conditionalRowAverage u.1 f z =
    ∑ w : Fin q → F2,
      vectorFourierCoeff (conditionalRowAverage u.1 f) w *
        f2Sign (dotProduct w z) at hinversion
  simp_rw [vectorFourierCoeff_conditionalRowAverage] at hinversion
  rw [Fintype.sum_eq_add_sum_subtype_ne
    (fun w : Fin q → F2 =>
      matrixFourierCoeff f (outerProduct u.1 w) * f2Sign (dotProduct w z)) 0]
    at hinversion
  change conditionalRowAverage u.1 f z =
    matrixFourierCoeff f (outerProduct u.1 0) * f2Sign (dotProduct 0 z) +
      rowRulingMarginal f u z at hinversion
  simp only [Pi.zero_apply, dotProduct, zero_mul, Finset.sum_const_zero, f2Sign_zero,
    mul_one] at hinversion
  have houterZero : outerProduct u.1 (0 : Fin q → F2) = 0 := by
    ext i j
    simp [outerProduct]
  rw [houterZero, matrixFourierCoeff_zero] at hinversion
  linarith

/--
The identity of `rowRulingMarginal_eq_conditionalRowAverage_sub_avg` (the `u`-ruling marginal at
`z` is the conditional mean of `f` on `uᵀ T = z` minus the global mean), for a function equal to
its rank-at-most-one Fourier projection, proved through
`conditionalRowAverage_rankAtMostOneProjection`.
-/
theorem rowRulingMarginal_eq_conditionalRowAverage_sub_avg_of_eq_projection {p q : ℕ}
    (f : MatrixSpace p q → ℝ)
    (hf : ∀ T, f T = rankAtMostOneProjection f T)
    (u : NonzeroVector p) (z : Fin q → F2) :
    rowRulingMarginal f u z = conditionalRowAverage u.1 f z - Probability.avg f := by
  have hconditional :
      conditionalRowAverage u.1 f z =
        conditionalRowAverage u.1 (rankAtMostOneProjection f) z := by
    unfold conditionalRowAverage
    apply Probability.avg_eq_of_const
    intro T
    exact hf T.1
  rw [hconditional, conditionalRowAverage_rankAtMostOneProjection]
  ring

/-- A uniform average of `{−1,1}`-valued data lies in `[-1,1]`. -/
theorem avg_signFunction_bounds {α : Type*} [Fintype α] [Nonempty α]
    (g : α → Grassmann.BilinearForms.Sign) :
    -1 ≤ Probability.avg (fun x => (g x : ℝ)) ∧
      Probability.avg (fun x => (g x : ℝ)) ≤ 1 := by
  constructor
  · calc
      (-1 : ℝ) = Probability.avg (fun _ : α => (-1 : ℝ)) := (Probability.avg_const _).symm
      _ ≤ Probability.avg (fun x => (g x : ℝ)) := by
        apply Probability.avg_le_avg
        intro x
        rcases (g x).2 with hneg | hone
        · rw [hneg]
        · rw [hone]
          norm_num
  · calc
      Probability.avg (fun x => (g x : ℝ)) ≤ Probability.avg (fun _ : α => (1 : ℝ)) := by
        apply Probability.avg_le_avg
        intro x
        rcases (g x).2 with hneg | hone
        · rw [hneg]
          norm_num
        · rw [hone]
      _ = 1 := Probability.avg_const _

/-- Every row-ruling marginal of a sign function has absolute value at most two. -/
theorem abs_rowRulingMarginal_le_two {p q : ℕ}
    (g : MatrixSpace p q → Grassmann.BilinearForms.Sign)
    (u : NonzeroVector p) (z : Fin q → F2) :
    |rowRulingMarginal (fun T => (g T : ℝ)) u z| ≤ 2 := by
  let T₀ : MatrixSpace p q := Classical.choose (rowReadoutLinear_surjective (q := q) u.2 z)
  have hT₀ : rowReadout u.1 T₀ = z :=
    Classical.choose_spec (rowReadoutLinear_surjective (q := q) u.2 z)
  let fiberPoint : {T : MatrixSpace p q // rowReadout u.1 T = z} := ⟨T₀, hT₀⟩
  have : Nonempty {T : MatrixSpace p q // rowReadout u.1 T = z} := ⟨fiberPoint⟩
  have hglobal := avg_signFunction_bounds g
  have hfiber := avg_signFunction_bounds
    (fun T : {T : MatrixSpace p q // rowReadout u.1 T = z} => g T.1)
  change -1 ≤ conditionalRowAverage u.1 (fun T => (g T : ℝ)) z ∧
    conditionalRowAverage u.1 (fun T => (g T : ℝ)) z ≤ 1 at hfiber
  have hrepr := rowRulingMarginal_eq_conditionalRowAverage_sub_avg
    (fun T => (g T : ℝ)) u z
  rw [hrepr]
  apply abs_le.mpr
  constructor <;> linarith

/-- The bound `|rowRulingMarginal g u z| ≤ 2` for a sign function `g` equal to its
rank-at-most-one projection. -/
theorem abs_rowRulingMarginal_le_two_of_eq_projection {p q : ℕ}
    (g : MatrixSpace p q → Grassmann.BilinearForms.Sign)
    (hg : ∀ T,
      (g T : ℝ) = rankAtMostOneProjection (fun S => (g S : ℝ)) T)
    (u : NonzeroVector p) (z : Fin q → F2) :
    |rowRulingMarginal (fun T => (g T : ℝ)) u z| ≤ 2 := by
  let T₀ : MatrixSpace p q := Classical.choose (rowReadoutLinear_surjective (q := q) u.2 z)
  have hT₀ : rowReadout u.1 T₀ = z :=
    Classical.choose_spec (rowReadoutLinear_surjective (q := q) u.2 z)
  let fiberPoint : {T : MatrixSpace p q // rowReadout u.1 T = z} := ⟨T₀, hT₀⟩
  have : Nonempty {T : MatrixSpace p q // rowReadout u.1 T = z} := ⟨fiberPoint⟩
  have hglobal := avg_signFunction_bounds g
  have hfiber := avg_signFunction_bounds
    (fun T : {T : MatrixSpace p q // rowReadout u.1 T = z} => g T.1)
  change -1 ≤ conditionalRowAverage u.1 (fun T => (g T : ℝ)) z ∧
    conditionalRowAverage u.1 (fun T => (g T : ℝ)) z ≤ 1 at hfiber
  have hrepr := rowRulingMarginal_eq_conditionalRowAverage_sub_avg_of_eq_projection
    (fun T => (g T : ℝ)) hg u z
  rw [hrepr]
  apply abs_le.mpr
  constructor <;> linarith

end
end Grassmann.BilinearForms
