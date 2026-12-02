import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Finite character averages on affine lines

This file proves the character-orthogonality step in the Fourier proof of the line-sampler
variance bound of Moshkovitz–Raz (*Sub-constant error low degree test of almost-linear size*).
Averaging a character over an affine line keeps exactly those frequencies whose restriction to
the line direction is trivial.
-/

namespace PCP
section

open scoped BigOperators

noncomputable section

/-- Uniform complex average over a finite type. -/
def complexAvg {Ω : Type*} [Fintype Ω] (f : Ω → ℂ) : ℂ :=
  (∑ ω : Ω, f ω) / (Fintype.card Ω : ℂ)

namespace complexAvg

variable {Ω G T : Type*}

/-- Complex averaging commutes with multiplying by a constant on the left. -/
theorem const_mul [Fintype Ω] (c : ℂ) (f : Ω → ℂ) :
    complexAvg (fun ω : Ω => c * f ω) = c * complexAvg f := by
  unfold complexAvg
  rw [← Finset.mul_sum]
  ring

/-- Complex averaging commutes with finite sums. -/
theorem sum [Fintype Ω] {ι : Type*} [Fintype ι] (F : ι → Ω → ℂ) :
    complexAvg (fun ω : Ω => ∑ i : ι, F i ω) =
      ∑ i : ι, complexAvg (F i) := by
  unfold complexAvg
  rw [Finset.sum_comm, Finset.sum_div]

/-- The finite average of an additive character is `1` for the trivial character and `0`
otherwise. -/
theorem addChar_eq_ite [AddGroup G] [Fintype G] (ψ : AddChar G ℂ) :
    complexAvg (fun x : G => ψ x) = if ψ = 0 then 1 else 0 := by
  classical
  unfold complexAvg
  rw [AddChar.sum_eq_ite]
  by_cases hψ : ψ = 0
  · simp [hψ, Fintype.card_ne_zero]
  · simp [hψ]

/--
Character average along an affine line.  The average of `ψ (z + L t)` over
`t` is `ψ z` when the restricted character `ψ ∘ L` is trivial, and `0`
otherwise.
-/
theorem addChar_affineLine_eq [AddCommGroup G] [Fintype T]
    [AddGroup T] (ψ : AddChar G ℂ) (L : T →+ G) (z : G) :
    complexAvg (fun t : T => ψ (z + L t)) =
      ψ z * (if ψ.compAddMonoidHom L = 0 then 1 else 0) := by
  classical
  calc
    complexAvg (fun t : T => ψ (z + L t))
        = complexAvg (fun t : T => ψ z * (ψ.compAddMonoidHom L) t) := by
          apply congrArg complexAvg
          funext t
          rw [AddChar.map_add_eq_mul]
          rfl
    _ = ψ z * complexAvg (fun t : T => (ψ.compAddMonoidHom L) t) :=
        const_mul (ψ z) (fun t : T => (ψ.compAddMonoidHom L) t)
    _ = ψ z * (if ψ.compAddMonoidHom L = 0 then 1 else 0) := by
        rw [addChar_eq_ite]

/-- Active-frequency form of `addChar_affineLine_eq`. -/
theorem addChar_affineLine_eq_apply_of_restrict_eq_zero [AddCommGroup G] [Fintype T]
    [AddGroup T] (ψ : AddChar G ℂ) (L : T →+ G) (z : G)
    (hL : ψ.compAddMonoidHom L = 0) :
    complexAvg (fun t : T => ψ (z + L t)) = ψ z := by
  rw [addChar_affineLine_eq, ite_eq_left hL, mul_one]

/-- Inactive-frequency form of `addChar_affineLine_eq`. -/
theorem addChar_affineLine_eq_zero_of_restrict_ne_zero [AddCommGroup G] [Fintype T]
    [AddGroup T] (ψ : AddChar G ℂ) (L : T →+ G) (z : G)
    (hL : ψ.compAddMonoidHom L ≠ 0) :
    complexAvg (fun t : T => ψ (z + L t)) = 0 := by
  rw [addChar_affineLine_eq, ite_eq_right hL, mul_zero]

end complexAvg

end

end
end PCP
