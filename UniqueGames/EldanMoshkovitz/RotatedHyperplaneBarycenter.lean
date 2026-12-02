import UniqueGames.EldanMoshkovitz.HyperplaneBarycenter
import UniqueGames.EldanMoshkovitz.Frame.Rotated

/-!
# Rotated hyperplane coefficients in §6.3 of Eldan–Moshkovitz

The first line of the §6.3 calculation in Eldan–Moshkovitz, *Reduction From Non-Unique Games To
Boolean Unique Games*, transports the hyperplane coefficient `b_k(f; θ)` to coordinates in which
the normal is a coordinate vector.  This file proves that transport for a single Hermite
coefficient.  If `Q e_l = θ` for a co-isometry `Q`, then `γ_θ` is the pushforward of the
coordinate hyperplane Gaussian `γ_{e_l}` by `Q`
(`gaussianHyperplane_eq_map_of_isCoIsometry`), and the Hermite tensor entry read in the rotated
basis is the standard entry at the rotated point
(`integral_rotated_hyperplane_coefficient_eq_axis`).  When the scalar factor is constant along
the normal coordinate and the tensor tuple avoids that coordinate, the hyperplane integral is a
full-Gaussian integral (`integral_rotated_hyperplane_coefficient_eq_gaussian_of_invariant`).
-/

open scoped BigOperators
open BigOperators MeasureTheory Matrix
open Gaussian.Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-! ## The axis-hyperplane pushforward -/

/-- A co-isometry `Q` with `Q e_l = θ` carries the axis hyperplane Gaussian
`gaussianHyperplane e_l` to `gaussianHyperplane θ`.  Compare `gaussianHyperplane_eq_map`, where
the frame is not given explicitly; here `Q` is a hypothesis because the coefficient calculations
below use its columns. -/
theorem gaussianHyperplane_eq_map_of_isCoIsometry
    {n : ℕ} {θ : Fin n → ℝ} {l : Fin n}
    {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsCoIsometry Q)
    (hQl : Q *ᵥ Pi.single l (1 : ℝ) = θ) :
    gaussianHyperplane θ =
      (gaussianHyperplane (Pi.single l (1 : ℝ))).map
        (fun y : Fin n → ℝ => Q *ᵥ y) := by
  have hQT : IsCoIsometry Q.transpose := by
    have h : Q.transpose * Q.transpose.transpose = Q.transpose * Q := by
      rw [Matrix.transpose_transpose]
    rw [IsCoIsometry, h]
    exact mul_eq_one_comm.1 hQ
  have hmapT : (gaussianPi n).map (fun x : Fin n → ℝ => Q.transpose *ᵥ x) = gaussianPi n :=
    gaussianPi_map_mulVec hQT
  rw [gaussianHyperplane, gaussianHyperplane]
  have hfun : (fun x : Fin n → ℝ => projPerpMatrix θ *ᵥ x)
      = (fun y : Fin n → ℝ => Q *ᵥ y)
        ∘ ((fun z : Fin n → ℝ =>
          projPerpMatrix (Pi.single l (1 : ℝ)) *ᵥ z) ∘
          (fun x : Fin n → ℝ => Q.transpose *ᵥ x)) := by
    funext x
    exact projPerpMatrix_mulVec_conj hQ hQl x
  rw [hfun, ← Measure.map_map (measurable_mulVec _) ((measurable_mulVec _).comp
      (measurable_mulVec _)),
    ← Measure.map_map (measurable_mulVec _) (measurable_mulVec _), hmapT]

/-! ## Transport of a single coefficient to axis coordinates -/

/-- **§6.3, the change of frame in equation (20).**  For a co-isometry `Q` with `Q e_l = θ`, a
measurable `f` and any tensor tuple `I`, the integral of `f` against the Hermite tensor form in
the rotated basis `(Q e_{I j})_j` over `γ_θ` equals the integral of `f ∘ Q` against the standard
entry `hermiteTensorEntry y I` over the axis hyperplane Gaussian `γ_{e_l}`. -/
theorem integral_rotated_hyperplane_coefficient_eq_axis
    {n k : ℕ} {θ : Fin n → ℝ} {l : Fin n}
    {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsCoIsometry Q)
    (hQl : Q *ᵥ Pi.single l (1 : ℝ) = θ)
    {f : (Fin n → ℝ) → ℝ} (hf : Measurable f)
    (I : Fin k → Fin n) :
    ∫ x, f x * hermiteTensorForm x
        (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
      ∂(gaussianHyperplane θ) =
      ∫ y, f (Q *ᵥ y) *
        hermiteTensorEntry y I
        ∂(gaussianHyperplane (Pi.single l (1 : ℝ))) := by
  have hQT : IsCoIsometry Q.transpose := by
    have h : Q.transpose * Q.transpose.transpose = Q.transpose * Q := by
      rw [Matrix.transpose_transpose]
    rw [IsCoIsometry, h]
    exact mul_eq_one_comm.1 hQ
  have hQt : Q.transpose * Q = 1 := by
    simpa [IsCoIsometry, Matrix.transpose_transpose] using hQT
  have hmeasure := gaussianHyperplane_eq_map_of_isCoIsometry hQ hQl
  have hform : Measurable
      (fun x : Fin n → ℝ =>
        hermiteTensorForm x (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))) := by
    have heq : (fun x : Fin n → ℝ =>
        hermiteTensorForm x (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))) =
        (fun x : Fin n → ℝ => hermiteTensorEntry (Q.transpose *ᵥ x) I) := by
      funext x
      exact hermiteTensorForm_rotatedBasis hQ x I
    rw [heq]
    exact (measurable_hermiteTensorEntry I).comp (measurable_mulVec Q.transpose)
  have hF : AEStronglyMeasurable
      (fun x : Fin n → ℝ => f x *
        hermiteTensorForm x (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ)))
      (gaussianHyperplane θ) :=
    (hf.mul hform).aestronglyMeasurable
  have hFmap : AEStronglyMeasurable
      (fun x : Fin n → ℝ => f x *
        hermiteTensorForm x (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ)))
      (Measure.map (fun y : Fin n → ℝ => Q *ᵥ y)
        (gaussianHyperplane (Pi.single l (1 : ℝ)))) := by
    rw [← hmeasure]
    exact hF
  calc
    ∫ x, f x * hermiteTensorForm x
          (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
        ∂(gaussianHyperplane θ) =
        ∫ y, f (Q *ᵥ y) * hermiteTensorForm (Q *ᵥ y)
          (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
          ∂(gaussianHyperplane (Pi.single l (1 : ℝ))) := by
      rw [hmeasure]
      exact integral_map (measurable_mulVec Q).aemeasurable hFmap
    _ = ∫ y, f (Q *ᵥ y) *
          hermiteTensorEntry y I
          ∂(gaussianHyperplane (Pi.single l (1 : ℝ))) := by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [hermiteTensorForm_rotatedBasis hQ (Q *ᵥ y) I]
      rw [Matrix.mulVec_mulVec, hQt, Matrix.one_mulVec]

/-! ## Adding back the independent normal coordinate -/

/-- The Hermite entry is unchanged by setting coordinate `l` to zero when the tensor tuple never
uses `l`. -/
lemma hermiteTensorEntry_update_axis_of_forall_ne
    {n k : ℕ} (l : Fin n) (I : Fin k → Fin n)
    (hI : ∀ j, I j ≠ l) (x : Fin n → ℝ) :
    hermiteTensorEntry (Function.update x l 0) I = hermiteTensorEntry x I := by
  classical
  have hzero : multIdx (n := n) I l = 0 := (multIdx_eq_zero_iff I l).2 hI
  unfold hermiteTensorEntry Gaussian.hermiteMulti
  refine Finset.prod_congr rfl (fun i hi => ?_)
  by_cases hil : i = l
  · subst i
    simp [hzero]
  · simp [Function.update_of_ne hil]

/-- If `g` is unchanged by setting coordinate `l` to zero and the tensor tuple `I` avoids `l`,
then the coefficient `∫ g · H_I` over the axis hyperplane Gaussian `γ_{e_l}` equals the same
integral over the full Gaussian `γⁿ`.  This adds back the independent normal coordinate in the
first line of the equation-(20) calculation. -/
theorem integral_axis_hyperplane_coefficient_eq_gaussian_of_invariant
    {n k : ℕ} {l : Fin n}
    {g : (Fin n → ℝ) → ℝ} (hg : Measurable g)
    (hginv : ∀ x : Fin n → ℝ, g (Function.update x l 0) = g x)
    (I : Fin k → Fin n) (hI : ∀ j, I j ≠ l) :
    ∫ y, g y * hermiteTensorEntry y I
      ∂(gaussianHyperplane (Pi.single l (1 : ℝ))) =
      ∫ x, g x * hermiteTensorEntry x I ∂(_root_.gaussianPi n) := by
  have hG : Measurable (fun x : Fin n → ℝ => g x * hermiteTensorEntry x I) :=
    hg.mul (measurable_hermiteTensorEntry I)
  rw [integral_gaussianHyperplane (Pi.single l (1 : ℝ)) hG.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [projPerpMatrix_single_mulVec l x]
  rw [hginv x, hermiteTensorEntry_update_axis_of_forall_ne l I hI x]

/-! Composing the two transport steps of equation (20). -/

/-- For a co-isometry `Q` with `Q e_l = θ`, if `g ∘ Q` is unchanged by setting coordinate `l` to
zero and `I` avoids `l`, the coefficient of `g` against the rotated Hermite tensor form over `γ_θ`
equals the full-Gaussian coefficient `∫ g(Q y) H_I(y) dγⁿ(y)`. -/
theorem integral_rotated_hyperplane_coefficient_eq_gaussian_of_invariant
    {n k : ℕ} {θ : Fin n → ℝ} {l : Fin n}
    {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsCoIsometry Q)
    (hQl : Q *ᵥ Pi.single l (1 : ℝ) = θ)
    {g : (Fin n → ℝ) → ℝ} (hg : Measurable g)
    (hginv : ∀ x : Fin n → ℝ,
      g (Q *ᵥ Function.update x l 0) = g (Q *ᵥ x))
    (I : Fin k → Fin n) (hI : ∀ j, I j ≠ l) :
    ∫ x, g x * hermiteTensorForm x
        (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
      ∂(gaussianHyperplane θ) =
      ∫ y, g (Q *ᵥ y) * hermiteTensorEntry y I ∂(_root_.gaussianPi n) := by
  calc
    ∫ x, g x * hermiteTensorForm x
          (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
        ∂(gaussianHyperplane θ) =
        ∫ y, g (Q *ᵥ y) * hermiteTensorEntry y I
          ∂(gaussianHyperplane (Pi.single l (1 : ℝ))) :=
      integral_rotated_hyperplane_coefficient_eq_axis hQ hQl hg I
    _ = ∫ y, g (Q *ᵥ y) * hermiteTensorEntry y I ∂(_root_.gaussianPi n) := by
      have hgQ : Measurable (fun y : Fin n → ℝ => g (Q *ᵥ y)) :=
        hg.comp (measurable_mulVec Q)
      have hginvQ : ∀ y : Fin n → ℝ,
          (fun z : Fin n → ℝ => g (Q *ᵥ z)) (Function.update y l 0) =
            (fun z : Fin n → ℝ => g (Q *ᵥ z)) y := by
        intro y
        exact hginv y
      exact integral_axis_hyperplane_coefficient_eq_gaussian_of_invariant
        hgQ hginvQ I hI

end

end UniqueGames.EldanMoshkovitz
