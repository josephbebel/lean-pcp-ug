import Probability.Average.Basic
import Grassmann.Pseudorandom.Lemma72.SharedRoleTrade
import Grassmann.HGraph.FourierCoeff

/-!
# TR18-006 Lemma 7.2, stage 2b: the shear transport of a Fourier coefficient

`COMPLETION.md` §(V.37) step 4.  After `Lemma72/SharedRoleTrade.lean` has traded
the shared half of the K1 residual shift onto the K3 source (the paper's
`:1934`), the surviving object is `λ̂₃` evaluated at a *sheared* frequency.  The
paper discharges it with the phrase

> "since `B, Z` are present therein and the Fourier coefficients are basis
> invariant, the `σ(B,Z), σ(Z)` terms there can be cleared"  (`TR18-006:1934`)

and the 20260812 prohibition on taking `BasisInvariant F` as an *input* to a
formation equality is respected here because the transport below is **proved,
not hypothesised**: it needs no `BasisInvariant`, no `PairingOrthogonal`, and no
property of `F` whatsoever.

## The identity

`fourierCoeff_dualFrequencyAction` (`FourierCoeff.lean:107`) says that for a
`BasisInvariant` `F` the coefficient is *unchanged* by an invertible dual
frequency action.  Dropping basis invariance, the coefficient is still
transported exactly — onto the coefficient of the **input-sheared function**:

```text
fourierCoeff B F (dualFrequencyAction A T) = fourierCoeff B (F ∘ A⁻¹·) T
```

This is §(V.37) step 4's "`M3(K3 r + t(res)) = M3'(K3 r)` with `M3'` the
coefficient square of `λ₃ ∘ T`", in its general form.  It is structurally
disjoint from the §(V.35)(b) refutation: that argument refuted identifying two
frequencies of the *same* function by a base-point-free fibre sum; here two
*different* functions, related by an explicit input bijection, have their
coefficients identified at transported frequencies.  Nothing is averaged away.

## Consequences for the pair bound

`avg` is invariant under the input bijection (`avg_tupleLinearEquivAction`), so
the sheared function has the same conditional square mass as the original.  That
is why §(V.37) step 5 can report that the numeric endpoint of
`finalFirstThirdRoleMass_le_pairBound` is unchanged — exactly as the paper's
second factor is `‖f_{=i}‖₂²` before and after (`TR18-006:1959`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open scoped BigOperators

universe u v

/-- **Unconditional shear transport of a Fourier coefficient.**

The coefficient of `F` at a dual-transported frequency is the coefficient, at
the untransported frequency, of `F` precomposed with the inverse input action.

No hypothesis on `F`: this is a change of variables in the defining average,
using `hCharacter_tupleLinearMapAction` and the fact that
`tupleLinearEquivAction A` is a bijection of the finite input space.  Compare
`fourierCoeff_dualFrequencyAction`, which assumes `BasisInvariant F` and
concludes the stronger statement that the coefficient is literally unchanged. -/
theorem fourierCoeff_dualFrequencyAction_eq_comp_symm
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (F : HVertex ι V → ℝ)
    (A : (ι → F2) ≃ₗ[F2] (ι → F2)) (T : ι → V) :
    fourierCoeff B F (dualFrequencyAction A.toLinearMap T) =
      fourierCoeff B (fun x => F (tupleLinearEquivAction A.symm x)) T := by
  classical
  unfold fourierCoeff
  calc
    Probability.avg (fun x : HVertex ι V =>
        F x * hCharacter B (dualFrequencyAction A.toLinearMap T) x)
        = Probability.avg (fun x : HVertex ι V =>
            F (tupleLinearEquivAction A.symm (tupleLinearEquivAction A x)) *
              hCharacter B T (tupleLinearEquivAction A x)) := by
          apply Probability.avg_eq_of_const
          intro x
          have hinv :
              tupleLinearEquivAction A.symm (tupleLinearEquivAction A x) = x :=
            (tupleLinearEquivActionEquiv A).left_inv x
          rw [hinv]
          exact congrArg (fun r => F x * r)
            (hCharacter_tupleLinearMapAction B A.toLinearMap T x).symm
    _ = Probability.avg (fun y : HVertex ι V =>
        F (tupleLinearEquivAction A.symm y) * hCharacter B T y) :=
          avg_tupleLinearEquivAction A
            (fun y : HVertex ι V =>
              F (tupleLinearEquivAction A.symm y) * hCharacter B T y)

/-- The squared form, which is what the Lemma 7.2 M3 factor actually carries. -/
theorem fourierCoeff_dualFrequencyAction_sq_eq_comp_symm
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (F : HVertex ι V → ℝ)
    (A : (ι → F2) ≃ₗ[F2] (ι → F2)) (T : ι → V) :
    (fourierCoeff B F (dualFrequencyAction A.toLinearMap T)) ^ 2 =
      (fourierCoeff B (fun x => F (tupleLinearEquivAction A.symm x)) T) ^ 2 := by
  rw [fourierCoeff_dualFrequencyAction_eq_comp_symm B F A T]

/-- **The mass is preserved by the shear.**

`tupleLinearEquivAction A` is a bijection of the finite input space, so any
average of the sheared function equals the corresponding average of the
original.  This is the fact that keeps the numeric endpoint of the Lemma 7.2
pair bound unchanged after §(V.37) step 4: the M3 Parseval mass of `λ₃ ∘ T` is
the M3 Parseval mass of `λ₃`. -/
theorem avg_comp_tupleLinearEquivAction_symm
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [AddCommGroup V] [Module F2 V]
    (F : HVertex ι V → ℝ) (A : (ι → F2) ≃ₗ[F2] (ι → F2)) :
    Probability.avg (fun x : HVertex ι V => F (tupleLinearEquivAction A.symm x)) =
      Probability.avg F :=
  avg_tupleLinearEquivAction A.symm F

end Grassmann.Pseudorandom
