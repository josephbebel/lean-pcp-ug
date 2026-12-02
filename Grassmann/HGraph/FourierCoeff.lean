import Grassmann.HGraph.BasisInvariant
import Grassmann.HGraph.TupleAction

/-!
# Fourier coefficients on the tuple space

The Fourier coefficient `fourierCoeff B F T` of a function on tuples against the tuple character
`hCharacter B T` (Khot, Minzer and Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion*, ECCC TR18-006, Definition 2.9).  The file proves how coefficients change under a
translation of the tuple (a sign `±1`, used in Lemma 3.20), under the invertible coordinate
changes of Definition 2.12 for a basis-invariant function, and under pullback along a
full-row-rank coordinate map; the last two are the change-of-variables step of Lemma 3.1.
-/

noncomputable section

namespace Grassmann

open Boolean

universe u v

/-- The Fourier coefficient `F̂(T) = E_x[F(x) · χ_T(x)]` of `F` against the tuple character
`hCharacter B T`, under the uniform average over tuples. -/
def fourierCoeff {ι : Type u} {V : Type v} [Fintype ι] [DecidableEq ι]
    [Fintype V] [AddCommGroup V] [Module F2 V] (B : Pairing V)
    (F : HVertex ι V → ℝ) (T : ι → V) : ℝ :=
  Probability.avg (fun x : HVertex ι V => F x * hCharacter B T x)

/-- Tuple characters are multiplicative in the tuple argument. -/
theorem hCharacter_add_right {ι : Type u} {V : Type v} [Fintype ι]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (T : ι → V)
    (x y : HVertex ι V) :
    hCharacter B T (fun i => x i + y i) = hCharacter B T x * hCharacter B T y := by
  classical
  unfold hCharacter
  calc
    (∏ i, walsh B (T i) (x i + y i))
        = ∏ i, (walsh B (T i) (x i) * walsh B (T i) (y i)) := by
          apply Finset.prod_congr rfl
          intro i _
          exact walsh_add_right B (T i) (x i) (y i)
    _ = (∏ i, walsh B (T i) (x i)) * ∏ i, walsh B (T i) (y i) := by
          rw [Finset.prod_mul_distrib]

/--
Translating all tuple coordinates multiplies a Fourier coefficient by the
corresponding tuple-character sign.  This is the coefficient-level form of the
`sign ∈ {-1,1}` step in TR18-006 Lemma 3.20.
-/
theorem fourierCoeff_tuple_add_left {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (F : HVertex ι V → ℝ) (T : ι → V) (a : HVertex ι V) :
    fourierCoeff B (fun x : HVertex ι V => F (fun i => a i + x i)) T =
      hCharacter B T a * fourierCoeff B F T := by
  classical
  let G : HVertex ι V → ℝ := fun x =>
    F (fun i => a i + x i) * hCharacter B T x
  have htranslate :
      Probability.avg G =
        Probability.avg (fun x : HVertex ι V => G (fun i => a i + x i)) := by
    exact (avg_tuple_add_left a G).symm
  unfold fourierCoeff
  change Probability.avg G = hCharacter B T a *
    Probability.avg (fun x : HVertex ι V => F x * hCharacter B T x)
  rw [htranslate]
  calc
    Probability.avg (fun x : HVertex ι V => G (fun i => a i + x i))
        = Probability.avg (fun x : HVertex ι V =>
            F x * hCharacter B T (fun i => a i + x i)) := by
          apply Probability.avg_eq_of_const
          intro x
          dsimp [G]
          have harg : (fun i : ι => a i + (a i + x i)) = x := by
            ext i
            have hself : a i + a i = 0 := by
              have h2 : (2 : F2) = 0 := by decide
              have h : (2 : F2) • a i = (0 : F2) • a i :=
                congrArg (fun c : F2 => c • a i) h2
              simpa [two_smul] using h
            rw [← add_assoc, hself, zero_add]
          rw [harg]
    _ = Probability.avg (fun x : HVertex ι V =>
          F x * (hCharacter B T a * hCharacter B T x)) := by
          apply Probability.avg_eq_of_const
          intro x
          rw [hCharacter_add_right]
    _ = hCharacter B T a *
          Probability.avg (fun x : HVertex ι V => F x * hCharacter B T x) := by
          rw [← Probability.avg_mul_left]
          apply Probability.avg_eq_of_const
          intro x
          ring

/-- The square of a Fourier coefficient is unchanged by coordinatewise translation. -/
theorem fourierCoeff_tuple_add_left_sq {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (F : HVertex ι V → ℝ) (T : ι → V) (a : HVertex ι V) :
    (fourierCoeff B (fun x : HVertex ι V => F (fun i => a i + x i)) T) ^ 2 =
      (fourierCoeff B F T) ^ 2 := by
  rw [fourierCoeff_tuple_add_left]
  rw [mul_pow]
  simp

/--
Fourier coefficients of a basis-invariant function are invariant under the dual
frequency action of an invertible coordinate change.

This is the formal change-of-variables identity behind TR18-006 Lemma 3.1.
-/
theorem fourierCoeff_dualFrequencyAction {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {F : HVertex ι V → ℝ} (hF : BasisInvariant F)
    (A : (ι → F2) ≃ₗ[F2] (ι → F2)) (T : ι → V) :
    fourierCoeff B F (dualFrequencyAction A.toLinearMap T) =
      fourierCoeff B F T := by
  classical
  unfold fourierCoeff
  calc
    Probability.avg (fun x : HVertex ι V =>
        F x * hCharacter B (dualFrequencyAction A.toLinearMap T) x)
        = Probability.avg (fun x : HVertex ι V =>
            F x * hCharacter B T (tupleLinearEquivAction A x)) := by
          apply Probability.avg_eq_of_const
          intro x
          have hx := hCharacter_tupleLinearMapAction B A.toLinearMap T x
          change F x * hCharacter B (dualFrequencyAction A.toLinearMap T) x =
            F x * hCharacter B T (tupleLinearMapAction A.toLinearMap x)
          rw [hx]
    _ = Probability.avg (fun x : HVertex ι V =>
        F (tupleLinearEquivAction A x) * hCharacter B T (tupleLinearEquivAction A x)) := by
          apply Probability.avg_eq_of_const
          intro x
          rw [(hF A x).symm]
    _ = Probability.avg (fun x : HVertex ι V => F x * hCharacter B T x) := by
          exact avg_tupleLinearEquivAction A
            (fun y : HVertex ι V => F y * hCharacter B T y)

/-- Symmetric form of `fourierCoeff_dualFrequencyAction`. -/
theorem fourierCoeff_eq_dualFrequencyAction {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {F : HVertex ι V → ℝ} (hF : BasisInvariant F)
    (A : (ι → F2) ≃ₗ[F2] (ι → F2)) (T : ι → V) :
    fourierCoeff B F T = fourierCoeff B F (dualFrequencyAction A.toLinearMap T) := by
  exact (fourierCoeff_dualFrequencyAction B hF A T).symm

/--
Fourier coefficient covariance for full-row-rank tuple-coordinate maps.

Pulling a function on the smaller tuple space back along the surjective tuple
action sends the coefficient at the dual transformed frequency tuple to the
original coefficient.
-/
theorem fourierCoeff_tupleLinearMapAction_fullRowRank {κ : Type w} {ι : Type u}
    {V : Type v} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (A : FullRowRankMap κ ι) (F : HVertex κ V → ℝ) (T : κ → V) :
    fourierCoeff B
        (fun x : HVertex ι V =>
          F (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x))
        (dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) T) =
      fourierCoeff B F T := by
  unfold fourierCoeff
  calc
    Probability.avg (fun x : HVertex ι V =>
        F (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x) *
          hCharacter B (dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) T) x)
        = Probability.avg (fun x : HVertex ι V =>
            F (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x) *
              hCharacter B T
                (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x)) := by
          apply Probability.avg_eq_of_const
          intro x
          rw [← hCharacter_tupleLinearMapAction B (A : (κ → F2) →ₗ[F2] (ι → F2)) T x]
    _ = Probability.avg (fun y : HVertex κ V => F y * hCharacter B T y) := by
          exact FullRowRankMap.avg_tupleLinearMapAction A
            (fun y : HVertex κ V => F y * hCharacter B T y)

end Grassmann
