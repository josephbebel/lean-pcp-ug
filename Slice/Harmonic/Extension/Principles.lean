import Slice.Harmonic.Gaussian.Measure
import Slice.Harmonic.Equivariant.Kernels
import Slice.Harmonic.Equivariant.Diagonalization
import Slice.Harmonic.DegreeProjection

/-!
# Basic properties of harmonic extensions

Agreement on the slice and harmonicity of any `F` with `IsHarmonicExtension f F`, and the Möbius
evaluation identity: `toMultilinearPoly F` agrees with `F` on `{0,1}^n`.
-/

open Finset

namespace Slice

open BigOperators Real MeasureTheory Slice.Fourier

variable {n r : ℕ}

section GapLemmas

/-! #### Agreement and harmonicity -/

/-- A harmonic extension `F` of `f` agrees with `f` on slice indicator points:
`F(1_S) = f(S)` for `S ∈ Slice(n,r)` (the field `IsHarmonicExtension.agree_on_slice`).

For a diagonal weighted-sum identity, see the module `Slice.Harmonic.MobiusSums`.
-/
lemma slice_agree_principle {n r : ℕ} (f : Slice n r → ℝ) (S : Slice n r)
    (F : (Fin n → ℝ) → ℝ) (hF : IsHarmonicExtension f F) :
    F (fun i => if i ∈ S.1 then 1 else 0) = f S :=
  hF.agree_on_slice S

/-- A harmonic extension `F` has zero sum of discrete partial derivatives:
`∑ᵢ (F(x with xᵢ = 1) - F(x with xᵢ = 0)) = 0` (the field `IsHarmonicExtension.harmonic`).
-/
lemma harmonic_principle {n r : ℕ} (f : Slice n r → ℝ) (x : Fin n → ℝ)
    (F : (Fin n → ℝ) → ℝ) (hF : IsHarmonicExtension f F) :
    ∑ i : Fin n, (F (Function.update x i 1) - F (Function.update x i 0)) = 0 :=
  hF.harmonic x



/-! #### Möbius inversion -/

/-- Möbius inversion: `toMultilinearPoly F` agrees with `F` on `{0,1}^n`.

The multilinearity hypothesis `_hF` is not used by the proof; the identity holds for every
`F`. -/
lemma moebius_inversion_identity {n : ℕ} (F : (Fin n → ℝ) → ℝ)
    (_hF : ∀ (i : Fin n) (x : Fin n → ℝ) (t : ℝ),
      F (Function.update x i t) =
        (1 - t) * F (Function.update x i 0) + t * F (Function.update x i 1))
    (S : Finset (Fin n)) :
    (toMultilinearPoly F).eval (indicatorVec S) = F (indicatorVec S) := by
  simpa using (toMultilinearPoly_eval_indicatorVec (n := n) F S)

end GapLemmas

end Slice


section BasicPair

end BasicPair
