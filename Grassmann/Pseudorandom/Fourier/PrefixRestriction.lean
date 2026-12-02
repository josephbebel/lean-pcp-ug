import Grassmann.Pseudorandom.Fourier.Parseval
import Grassmann.Pseudorandom.Fourier.Support
import Grassmann.HGraph.ZoomIn

/-!
# Fourier coefficients of fixed-prefix restrictions

The proof of Lemma 3.20 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), fixes a prefix of coordinates and takes Fourier
coefficients in the remaining coordinates. This file proves the finite Fourier identities behind
that step: the prefix Fourier coefficient of a tail coefficient is a full coefficient, the
corresponding Parseval identities, and invariance of the averaged square mass under translations.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe u

/--
For a function `F` on `t + m` coordinates and a tail frequency `U`, the function of the prefix
`x` given by the Fourier coefficient at `U` of the restriction `y ↦ F (x, y)`.
-/
def prefixFourierCoefficientFunction {t m : ℕ} {V : Type u}
    [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin (t + m)) V → ℝ) (U : Fin m → V) :
    HVertex (Fin t) V → ℝ :=
  fun x => fourierCoeff B (fun y : HVertex (Fin m) V => F (Fin.append x y)) U

/--
The Fourier coefficient, in the fixed prefix variables, of the restricted
tail-coefficient function is the full Fourier coefficient at the appended
prefix-tail frequency.
-/
theorem fourierCoeff_prefixFourierCoefficientFunction {t m : ℕ} {V : Type u}
    [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin (t + m)) V → ℝ)
    (Q : Fin t → V) (U : Fin m → V) :
    fourierCoeff B (prefixFourierCoefficientFunction B F U) Q =
      fourierCoeff B F (Fin.append Q U) := by
  classical
  have : Nonempty (HVertex (Fin t) V) := ⟨fun _ => 0⟩
  have : Nonempty (HVertex (Fin m) V) := ⟨fun _ => 0⟩
  let prodFunction : HVertex (Fin t) V → HVertex (Fin m) V → ℝ := fun x y =>
    F (Fin.append x y) * hCharacter B U y * hCharacter B Q x
  have hleft :
      fourierCoeff B (prefixFourierCoefficientFunction B F U) Q =
        Probability.avg (fun x : HVertex (Fin t) V =>
          Probability.avg (fun y : HVertex (Fin m) V => prodFunction x y)) := by
    unfold fourierCoeff prefixFourierCoefficientFunction prodFunction
    apply Probability.avg_eq_of_const
    intro x
    calc
      Probability.avg (fun y : HVertex (Fin m) V =>
          F (Fin.append x y) * hCharacter B U y) * hCharacter B Q x
          = hCharacter B Q x *
              Probability.avg (fun y : HVertex (Fin m) V =>
                F (Fin.append x y) * hCharacter B U y) := by
            ring
      _ = Probability.avg (fun y : HVertex (Fin m) V =>
            hCharacter B Q x * (F (Fin.append x y) * hCharacter B U y)) := by
            rw [Probability.avg_mul_left]
      _ = Probability.avg (fun y : HVertex (Fin m) V =>
            F (Fin.append x y) * hCharacter B U y * hCharacter B Q x) := by
            apply Probability.avg_eq_of_const
            intro y
            ring
  have hright :
      fourierCoeff B F (Fin.append Q U) =
        Probability.avg (fun p : HVertex (Fin t) V × HVertex (Fin m) V =>
          prodFunction p.1 p.2) := by
    unfold fourierCoeff prodFunction
    calc
      Probability.avg (fun z : HVertex (Fin (t + m)) V =>
          F z * hCharacter B (Fin.append Q U) z)
          = Probability.avg (fun p : HVertex (Fin t) V × HVertex (Fin m) V =>
              F (Fin.append p.1 p.2) *
                hCharacter B (Fin.append Q U) (Fin.append p.1 p.2)) := by
            exact (avg_comp_equiv (Fin.appendEquiv t m)
              (fun z : HVertex (Fin (t + m)) V =>
                F z * hCharacter B (Fin.append Q U) z)).symm
      _ = Probability.avg (fun p : HVertex (Fin t) V × HVertex (Fin m) V =>
          F (Fin.append p.1 p.2) * hCharacter B U p.2 * hCharacter B Q p.1) := by
            apply Probability.avg_eq_of_const
            intro p
            rw [hCharacter_append]
            simp
            ring
  rw [hleft, hright]
  exact (Probability.avg_prod_eq_avg_avg prodFunction).symm

/--
Parseval for fixed-prefix restrictions: averaging the squared restricted
tail-Fourier coefficient over prefix assignments equals the square-sum of the
full coefficients over all prefix frequencies.
-/
theorem avg_prefixFourierCoefficientFunction_sq_eq_sum_fourierCoeff_append_sq
    {t m : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin (t + m)) V → ℝ) (U : Fin m → V) :
    Probability.avg (fun x : HVertex (Fin t) V =>
        (prefixFourierCoefficientFunction B F U x) ^ 2) =
      ∑ Q : Fin t → V, (fourierCoeff B F (Fin.append Q U)) ^ 2 := by
  rw [← sum_fourierCoeff_sq_eq_avg_sq B hB (prefixFourierCoefficientFunction B F U)]
  apply Finset.sum_congr rfl
  intro Q _
  rw [fourierCoeff_prefixFourierCoefficientFunction]

/--
Summed form of the fixed-prefix Parseval identity, over tail frequencies of the form
`(A, T)` with `A` fixed. This is the Parseval expansion used in the `s = 0` case of Lemma 3.20.
-/
theorem avg_sum_prefixFourierCoefficientFunction_sq_eq_sum_fourierCoeff_append_append_sq
    {t p q : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin (t + (p + q))) V → ℝ) (A : Fin p → V) :
    Probability.avg (fun x : HVertex (Fin t) V =>
        ∑ T : Fin q → V,
          (prefixFourierCoefficientFunction B F (Fin.append A T) x) ^ 2) =
      ∑ Q : Fin t → V, ∑ T : Fin q → V,
        (fourierCoeff B F (Fin.append Q (Fin.append A T))) ^ 2 := by
  rw [Probability.avg_sum_comm]
  calc
    (∑ T : Fin q → V,
        Probability.avg (fun x : HVertex (Fin t) V =>
          (prefixFourierCoefficientFunction B F (Fin.append A T) x) ^ 2))
        = ∑ T : Fin q → V, ∑ Q : Fin t → V,
            (fourierCoeff B F (Fin.append Q (Fin.append A T))) ^ 2 := by
          apply Finset.sum_congr rfl
          intro T _
          rw [avg_prefixFourierCoefficientFunction_sq_eq_sum_fourierCoeff_append_sq B hB]
    _ = ∑ Q : Fin t → V, ∑ T : Fin q → V,
        (fourierCoeff B F (Fin.append Q (Fin.append A T))) ^ 2 := by
          rw [Finset.sum_comm]

/--
Translating the prefix variables by `prefixShift` and the tail variables by `tailShift` does not
change the averaged square mass `E_x ∑_s (prefix coefficient at freq s)²`. This is the
finite-sum form of the sign cancellation used in Lemma 3.20 after putting an avoiding matrix
into semi-diagonal form.
-/
theorem avg_sum_prefixFourierCoefficientFunction_translate_sq_eq
    {σ : Type*} [Fintype σ] {t m : ℕ} {V : Type u}
    [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin (t + m)) V → ℝ)
    (freq : σ → Fin m → V) (prefixShift : HVertex (Fin t) V)
    (tailShift : HVertex (Fin m) V) :
    Probability.avg (fun x : HVertex (Fin t) V =>
        ∑ s : σ,
          (fourierCoeff B
            (fun y : HVertex (Fin m) V =>
              F (Fin.append (fun i => prefixShift i + x i)
                (fun j => tailShift j + y j)))
            (freq s)) ^ 2) =
      Probability.avg (fun x : HVertex (Fin t) V =>
        ∑ s : σ, (prefixFourierCoefficientFunction B F (freq s) x) ^ 2) := by
  classical
  let mass : HVertex (Fin t) V → ℝ := fun x =>
    ∑ s : σ, (prefixFourierCoefficientFunction B F (freq s) x) ^ 2
  have hpoint : ∀ x : HVertex (Fin t) V,
      (∑ s : σ,
          (fourierCoeff B
            (fun y : HVertex (Fin m) V =>
              F (Fin.append (fun i => prefixShift i + x i)
                (fun j => tailShift j + y j)))
            (freq s)) ^ 2) =
        mass (fun i => prefixShift i + x i) := by
    intro x
    dsimp [mass]
    apply Finset.sum_congr rfl
    intro s _
    change
      (fourierCoeff B
        (fun y : HVertex (Fin m) V =>
          (fun z : HVertex (Fin m) V =>
            F (Fin.append (fun i => prefixShift i + x i) z))
            (fun j => tailShift j + y j))
        (freq s)) ^ 2 =
        (fourierCoeff B
          (fun y : HVertex (Fin m) V =>
            F (Fin.append (fun i => prefixShift i + x i) y))
          (freq s)) ^ 2
    exact fourierCoeff_tuple_add_left_sq B
      (fun y : HVertex (Fin m) V => F (Fin.append (fun i => prefixShift i + x i) y))
      (freq s) tailShift
  calc
    Probability.avg (fun x : HVertex (Fin t) V =>
        ∑ s : σ,
          (fourierCoeff B
            (fun y : HVertex (Fin m) V =>
              F (Fin.append (fun i => prefixShift i + x i)
                (fun j => tailShift j + y j)))
            (freq s)) ^ 2)
        = Probability.avg (fun x : HVertex (Fin t) V => mass (fun i => prefixShift i + x i)) := by
          apply Probability.avg_eq_of_const
          intro x
          exact hpoint x
    _ = Probability.avg mass := by
          exact avg_tuple_add_left prefixShift mass
    _ = Probability.avg (fun x : HVertex (Fin t) V =>
        ∑ s : σ, (prefixFourierCoefficientFunction B F (freq s) x) ^ 2) := by
          rfl

end Grassmann.Pseudorandom
