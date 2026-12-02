import PCP.LDT.Fourier.LineAverage

/-!
# Fourier expansion of finite character line averages

This file expands an arbitrary complex-valued function on a finite abelian group in the
additive-character basis and averages it over an affine line, as in the line-sampler variance
calculation of Moshkovitz–Raz (*Sub-constant error low degree test of almost-linear size*). The
resulting formula keeps exactly the frequencies whose restriction to the line direction is
trivial.
-/

namespace PCP
section


open scoped BigOperators

noncomputable section

variable {G T : Type*} [AddCommGroup G] [Fintype G] [AddGroup T] [Fintype T]

/-- Fourier coefficient in the finite complex additive-character basis. -/
def addCharFourierCoeff (f : G → ℂ) (ψ : AddChar G ℂ) : ℂ :=
  (AddChar.complexBasis G).repr f ψ

/-- Average of `f` over the affine line `z + range L`. -/
def affineLineAverage (f : G → ℂ) (L : T →+ G) (z : G) : ℂ :=
  complexAvg (fun t : T => f (z + L t))

/--
Finite Fourier line-average formula.  Averaging over `z + L t` keeps the
Fourier character `ψ` precisely when `ψ ∘ L` is the trivial character.
-/
theorem affineLineAverage_eq_sum_activeCharacters
    (f : G → ℂ) (L : T →+ G) (z : G) :
    affineLineAverage f L z =
      ∑ ψ : AddChar G ℂ,
        addCharFourierCoeff f ψ * ψ z *
          (if ψ.compAddMonoidHom L = 0 then 1 else 0) := by
  classical
  calc
    affineLineAverage f L z
        =
      complexAvg
        (fun t : T =>
          ∑ ψ : AddChar G ℂ,
            addCharFourierCoeff f ψ * ψ (z + L t)) := by
        unfold affineLineAverage
        apply congrArg complexAvg
        funext t
        have hrepr := congrFun ((AddChar.complexBasis G).sum_repr f) (z + L t)
        simpa [addCharFourierCoeff, AddChar.complexBasis_apply, Pi.smul_apply,
          smul_eq_mul] using hrepr.symm
    _ =
      ∑ ψ : AddChar G ℂ,
        complexAvg (fun t : T => addCharFourierCoeff f ψ * ψ (z + L t)) := by
        rw [complexAvg.sum]
    _ =
      ∑ ψ : AddChar G ℂ,
        addCharFourierCoeff f ψ *
          complexAvg (fun t : T => ψ (z + L t)) := by
        refine Finset.sum_congr rfl ?_
        intro ψ _hψ
        rw [complexAvg.const_mul]
    _ =
      ∑ ψ : AddChar G ℂ,
        addCharFourierCoeff f ψ *
          (ψ z * (if ψ.compAddMonoidHom L = 0 then 1 else 0)) := by
        refine Finset.sum_congr rfl ?_
        intro ψ _hψ
        rw [complexAvg.addChar_affineLine_eq]
    _ =
      ∑ ψ : AddChar G ℂ,
        addCharFourierCoeff f ψ * ψ z *
          (if ψ.compAddMonoidHom L = 0 then 1 else 0) := by
        refine Finset.sum_congr rfl ?_
        intro ψ _hψ
        ring

end

end
end PCP
