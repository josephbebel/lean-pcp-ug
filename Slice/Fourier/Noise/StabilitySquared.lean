import Slice.Fourier.Noise.HarmonicHeat
import Slice.Fourier.DegreeOne.SymmRep
import Slice.Fourier.Noise.Stability
import Slice.Fourier.Parseval

/-!
# Slice noise stability as an `L²` square

For `0 < r < n` and `ρ > 0`, the spectral noise stability of a function on the Johnson slice
is a squared norm (`sliceNoiseStability_eq_l2NormSq_harmonicHeat_sqrt`):

`Stab_ρ(f) = ‖H_{√ρ} f‖₂²`,

where `H_α` is the harmonic heat operator `harmonicHeat` (degree damping) and `‖·‖₂²` is
`l2NormSq`, defined via the uniform average on the slice. The proof is Parseval
(`parseval_slice`) applied to `H_{√ρ} f`.

This is the slice analogue of `Gaussian.NoiseStability.Squared`.
-/

namespace Slice

open scoped BigOperators
open Real Slice.Fourier

noncomputable section

namespace SliceNoise

variable {n r : ℕ} [DecidableEq (Fin n)]

local notation3 "D" => Finset.range (maxDeg n r + 1)

lemma l2NormSq_smul (c : ℝ) (g : Slice n r → ℝ) :
    l2NormSq (fun S => c * g S) = c * c * l2NormSq g := by
  unfold l2NormSq
  simp [_root_.Slice.Fourier.l2Inner_smul_left, _root_.Slice.Fourier.l2Inner_smul_right, mul_assoc]

/-- For `0 < r < n` and `ρ > 0`, slice noise stability equals the squared `L²` norm of the
heat-smoothed function: `Stab_ρ(f) = ‖H_{√ρ} f‖₂²`. -/
lemma sliceNoiseStability_eq_l2NormSq_harmonicHeat_sqrt
    (hr : 0 < r) (hrn : r < n)
    (ρ : ℝ) (hρ : 0 < ρ)
    (f : Slice n r → ℝ) :
    _root_.Slice.Fourier.sliceNoiseStability (n := n) (m := r) ρ f =
      l2NormSq (harmonicHeat (n := n) (r := r) (Real.sqrt ρ) f) := by
  classical
  -- Normalize the `DecidableEq` instance on `Fin n` so `degreeProj` lemmas don't get stuck.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  -- Parseval for `H_{√ρ} f`; the degree-`s` part of `H_{√ρ} f` is `(√ρ)^{e_s} f^{=s}`, whose
  -- squared norm is `ρ^{e_s} ‖f^{=s}‖₂²`.
  have hparse :=
    (parseval_slice (n := n) (r := r) hr hrn (harmonicHeat (n := n) (r := r) (Real.sqrt ρ) f))
  have hs_le : ∀ s ∈ D, s ≤ maxDeg n r := by
    intro s hs
    have : s < maxDeg n r + 1 := Finset.mem_range.1 hs
    exact Nat.le_of_lt_succ this
  have hsqrt_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ
  have :
      l2NormSq (harmonicHeat (n := n) (r := r) (Real.sqrt ρ) f) =
        ∑ s ∈ D,
          ρ^((s : ℝ) * (1 - ((s : ℝ) - 1) / (n : ℝ))) * l2NormSq (degreeProj s f) := by
    rw [hparse]
    refine Finset.sum_congr rfl ?_
    intro s hs
    have hs' : s ≤ maxDeg n r := hs_le s hs
    have hproj :=
      harmonicHeat_degreeProj (n := n) (r := r) hr hrn (Real.sqrt ρ) s hs' f
    have hscale :
        l2NormSq (degreeProj s (harmonicHeat (n := n) (r := r) (Real.sqrt ρ) f)) =
          ρ^((s : ℝ) * (1 - ((s : ℝ) - 1) / (n : ℝ))) * l2NormSq (degreeProj s f) := by
      let e : ℝ := (s : ℝ) * (1 - ((s : ℝ) - 1) / (n : ℝ))
      have hproj' :
          degreeProj s (harmonicHeat (n := n) (r := r) (Real.sqrt ρ) f) =
            fun S => (Real.sqrt ρ)^e * degreeProj s f S := by
        simpa [e] using hproj
      have hmul :
          ((Real.sqrt ρ)^e) * ((Real.sqrt ρ)^e) = ρ^e := by
        have h_add :
            (Real.sqrt ρ)^(e + e) = (Real.sqrt ρ)^e * (Real.sqrt ρ)^e := by
          simpa using (Real.rpow_add (x := Real.sqrt ρ) hsqrt_pos e e)
        have hmul' : (Real.sqrt ρ)^e * (Real.sqrt ρ)^e = (Real.sqrt ρ)^(e + e) := by
          simpa [h_add] using rfl
        have : (Real.sqrt ρ)^(e + e) = ρ^e := by
          have he : e + e = e * 2 := by ring
          have he' : e * 2 = 2 * e := by ring
          calc
            (Real.sqrt ρ)^(e + e) = (Real.sqrt ρ)^(2 * e) := by simp [he, he']
            _ = ((Real.sqrt ρ)^2)^e := by
                  have : 0 ≤ Real.sqrt ρ := by exact Real.sqrt_nonneg _
                  simpa [mul_comm] using (Real.rpow_mul (x := Real.sqrt ρ) this 2 e)
            _ = ρ^e := by
                  have hρ0 : 0 ≤ ρ := le_of_lt hρ
                  simp [Real.sq_sqrt hρ0]
        have : (Real.sqrt ρ)^e * (Real.sqrt ρ)^e = ρ^e := by
          simpa [h_add] using this
        exact this
      have :
          l2NormSq (degreeProj s (harmonicHeat (n := n) (r := r) (Real.sqrt ρ) f)) =
            ((Real.sqrt ρ)^e) * ((Real.sqrt ρ)^e) * l2NormSq (degreeProj s f) := by
        simpa [hproj', l2NormSq_smul, e]
      simpa [hmul, e, l2NormSq] using this
    simpa [_root_.Slice.Fourier.sliceNoiseStability, l2NormSq] using hscale
  rw [_root_.Slice.Fourier.sliceNoiseStability]
  exact this.symm

end SliceNoise

end
