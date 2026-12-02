import Slice.Harmonic.DegreeProjection

/-!
# Harmonic extension of a character combination

`harmonicExtension` is linear, so for a junta `f` on `coords` the slice function
`f̃(T) = ∑_{S ⊆ coords} f̂(S) χ_S(1_T)` has harmonic extension equal to the corresponding sum of
harmonic extensions of the characters (`exists_harmonicExtension_eq_sum_powerset_cubeCharacter`).
-/

open Finset

namespace Invariance.FKMW
open Slice Boolean

open BigOperators Real MeasureTheory

section

variable {n r : ℕ}

/-- `harmonicExtension` commutes with finite sums of scalar multiples. -/
lemma harmonicExtension_sum_smul
    (hrn : r ≤ n) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (c : ι → ℝ) (f : ι → Slice n r → ℝ) :
    harmonicExtension (n := n) (r := r) (∑ i ∈ s, c i • f i) =
      ∑ i ∈ s, c i • harmonicExtension (n := n) (r := r) (f i) := by
  classical
  -- Push `harmonicExtension` through the sum, then simplify each term using linearity.
  simpa [harmonicExtension_smul, hrn] using
    (harmonicExtension_sum (n := n) (r := r) (hrn := hrn) (s := s) (f := fun i => c i • f i))

end

section

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- Given `tilde S`, the harmonic extension of the slice restriction of the character `χ_S`
evaluated at Boolean points, there is a slice function `f̃` (namely
`f̃(T) = ∑_{S ⊆ coords} hat(S) χ_S(1_T)`) whose harmonic extension at each Boolean point `x` equals
`∑_{S ⊆ coords} hat(S) • tilde S x`. Used in the character-family proof of
`harmonic_projection_approximation`. -/
lemma exists_harmonicExtension_eq_sum_powerset_cubeCharacter
    (hrn : r ≤ n)
    (p : ℝ)
    (coords : Finset (Fin n))
    (hat : Finset (Fin n) → ℝ)
    (tilde : Finset (Fin n) → (Fin n → Bool) → ℝ)
    (h_tilde :
      ∀ S x,
        tilde S x =
          harmonicExtension (n := n) (r := r)
              (fun T : Slice n r => MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1))
              (fun i => if x i then (1 : ℝ) else 0)) :
    ∃ f_tilde : Slice n r → ℝ,
      ∀ x : Fin n → Bool,
        harmonicExtension (n := n) (r := r) f_tilde (fun i => if x i then (1 : ℝ) else 0)
          = ∑ S ∈ coords.powerset, hat S • tilde S x := by
  classical
  let f_tilde : Slice n r → ℝ :=
    fun T => ∑ S ∈ coords.powerset, hat S • MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)
  refine ⟨f_tilde, ?_⟩
  intro x
  -- Push `harmonicExtension` through the sum, then rewrite using `h_tilde`.
  have hlin :=
    harmonicExtension_sum_smul (n := n) (r := r) (hrn := hrn) (s := coords.powerset)
      (c := hat) (f := fun S T => MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1))
  -- Evaluate at the Boolean embedding point.
  have hlin_eval :=
      congrArg (fun F => F (fun i => if x i then (1 : ℝ) else 0)) hlin
  -- Relate `f_tilde` to the finset sum used by `harmonicExtension_sum_smul`.
  have hf_tilde :
      f_tilde =
        (∑ S ∈ coords.powerset,
          hat S • fun T : Slice n r => MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) := by
    funext T
    simp [f_tilde]
  have hf_harm_eval :
      harmonicExtension (n := n) (r := r) f_tilde (fun i => if x i then (1 : ℝ) else 0) =
        harmonicExtension (n := n) (r := r)
            (∑ S ∈ coords.powerset,
              hat S • fun T : Slice n r => MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1))
            (fun i => if x i then (1 : ℝ) else 0) := by
    have hf_harm : harmonicExtension (n := n) (r := r) f_tilde =
        harmonicExtension (n := n) (r := r)
            (∑ S ∈ coords.powerset,
              hat S • fun T : Slice n r => MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) := by
      simp [hf_tilde]
    exact congrArg (fun F => F (fun i => if x i then (1 : ℝ) else 0)) hf_harm
  calc
    harmonicExtension (n := n) (r := r) f_tilde (fun i => if x i then (1 : ℝ) else 0)
        =
      harmonicExtension (n := n) (r := r)
          (∑ S ∈ coords.powerset,
            hat S • fun T : Slice n r => MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1))
          (fun i => if x i then (1 : ℝ) else 0) := hf_harm_eval
    _ = ∑ S ∈ coords.powerset, hat S • tilde S x := by
      simpa [h_tilde, smul_eq_mul] using hlin_eval

end

end Invariance.FKMW
