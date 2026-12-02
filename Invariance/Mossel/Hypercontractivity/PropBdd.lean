import Invariance.Mossel.CJ.Theorem
import Invariance.MOO.FiniteAtom

/-!
# Finite-atom hypercontractivity as input to Mossel's invariance principle

This file connects the finite-atom hypercontractivity estimate for bounded random variables of
Mossel, O'Donnell and Oleszkiewicz (MOO, formalized in `Invariance.MOO`) to the
hypercontractive fields used in the formalization of the invariance principle, Theorem 4.1 of
Mossel, *Gaussian bounds for noise correlation of functions* (`CJ` in Lean names). The constant
is the non-sharp one supplied by the MOO proof:

`η = (2 * sqrt 2 * (sqrt α⁻¹)^{1/3})⁻¹`.

This has the same `α^(1/6)` exponent as Wolff's sharp `q = 3` theorem, but does not depend on
the exact Wolff constant.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

lemma one_div_le_one_div_pow_of_one_le
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {d : ℕ} (hd : 1 ≤ d) :
    1 / η ≤ 1 / η ^ d := by
  rcases Nat.exists_eq_add_of_le hd with ⟨m, rfl⟩
  have hpow_le_one : η ^ m ≤ 1 := pow_le_one₀ hη0.le hη1
  have hpow :
      η ^ (1 + m) ≤ η := by
    calc
      η ^ (1 + m) = η * η ^ m := by
        rw [pow_add, pow_one]
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left hpow_le_one hη0.le
      _ = η := by ring
  have hpow_pos : 0 < η ^ (1 + m) := pow_pos hη0 _
  exact one_div_le_one_div_of_le hpow_pos hpow

/--
The explicit `α` factor `(16 √2 / √α)^d` obtained from the finite-atom MOO constant in the
`q = 3` invariance principle.

The sharp Wolff constant gives `(8 / √α)^d`; the finite-atom MOO estimate gives the same exponent
with the non-sharp constant `16 √2`.
-/
def propBddCjAlphaFactor (α : ℝ) (d : ℕ) : ℝ :=
  ((16 * Real.sqrt 2) / Real.sqrt α) ^ d

theorem inv_propBddEta3_pow_eq_alphaFactor {α : ℝ}
    (hα0 : 0 < α) (d : ℕ) :
    1 / (Invariance.MOO.propBddEta3 α) ^ (3 * d) =
      propBddCjAlphaFactor α d := by
  let r : ℝ := (Real.sqrt α⁻¹) ^ (1 / 3 : ℝ)
  let A : ℝ := 2 * Real.sqrt 2 * r
  have hr3 : r ^ (3 : ℕ) = Real.sqrt α⁻¹ := by
    dsimp [r]
    exact FiniteProbabilityMass.rpow_one_third_pow_three
      (Real.sqrt_nonneg α⁻¹)
  have hsqrt2sq : (Real.sqrt 2) ^ (2 : ℕ) = 2 := by
    rw [Real.sq_sqrt]
    norm_num
  have hA3 : A ^ (3 : ℕ) = (16 * Real.sqrt 2) / Real.sqrt α := by
    calc
      A ^ (3 : ℕ)
          = (2 * Real.sqrt 2) ^ (3 : ℕ) * r ^ (3 : ℕ) := by
            dsimp [A]
            ring
      _ = (2 * Real.sqrt 2) ^ (3 : ℕ) * Real.sqrt α⁻¹ := by
            rw [hr3]
      _ = (16 * Real.sqrt 2) * Real.sqrt α⁻¹ := by
            rw [show (2 * Real.sqrt 2) ^ (3 : ℕ) = 16 * Real.sqrt 2 by
              ring_nf
              rw [show (Real.sqrt 2) ^ (3 : ℕ) =
                  (Real.sqrt 2) ^ (2 : ℕ) * Real.sqrt 2 by ring]
              rw [hsqrt2sq]
              ring]
      _ = (16 * Real.sqrt 2) / Real.sqrt α := by
            rw [Real.sqrt_inv]
            ring
  have hApos : 0 < A := by
    dsimp [A, r]
    positivity
  unfold Invariance.MOO.propBddEta3 propBddCjAlphaFactor
  change 1 / A⁻¹ ^ (3 * d) = ((16 * Real.sqrt 2) / Real.sqrt α) ^ d
  calc
    1 / A⁻¹ ^ (3 * d) = A ^ (3 * d) := by
      rw [one_div, inv_pow, inv_inv]
    _ = (A ^ (3 : ℕ)) ^ d := by
      rw [pow_mul]
    _ = ((16 * Real.sqrt 2) / Real.sqrt α) ^ d := by
      rw [hA3]

/--
One-coordinate Taylor data for the invariance principle without the hypercontractive `L³/L²`
fields of `CJCoordinateTaylorData`.

In their place it records that the coordinate functions `R j`, `S j` have mean zero and second
moment at most `I`, which is what the finite-atom MOO estimate needs to supply the `L³/L²`
bounds.
-/
structure CJCoordinateRawTaylorData
    {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (P : FiniteProbabilityMass Ω) (k d : ℕ)
    (B I ER ES : ℝ) where
  R : Fin k → Ω → ℝ
  S : Fin k → Ω → ℝ
  lowR : ι → ℝ
  lowS : ι → ℝ
  low_match : ∀ a : ι, lowR a = lowS a
  R_taylor :
    |ER - ∑ a : ι, lowR a| ≤
      B * (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
        P.avg (fun ω : Ω => |R a ω * R b ω * R c ω|))
  S_taylor :
    |ES - ∑ a : ι, lowS a| ≤
      B * (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
        P.avg (fun ω : Ω => |S a ω * S b ω * S c ω|))
  R_mean : ∀ j : Fin k, P.avg (R j) = 0
  S_mean : ∀ j : Fin k, P.avg (S j) = 0
  R_second : ∀ j : Fin k, P.secondMoment (R j) ≤ I
  S_second : ∀ j : Fin k, P.secondMoment (S j) ≤ I

namespace CJCoordinateRawTaylorData

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

/--
Completes raw Taylor data to `CJCoordinateTaylorData` by filling the `L³/L²` fields with the
finite-atom `q = 3` hypercontractivity estimate of MOO, at parameter `propBddEta3 α`.
-/
def toCJCoordinateTaylorData_propBddEta3
    (P : FiniteProbabilityMass Ω) {k d : ℕ} {B I ER ES α : ℝ}
    (hα0 : 0 < α)
    (hatom : Invariance.MOO.nonzeroAtomMassAtLeast P α)
    (hd : 1 ≤ d)
    (D : CJCoordinateRawTaylorData (Ω := Ω) (ι := ι) P k d B I ER ES) :
    CJCoordinateTaylorData (Ω := Ω) (ι := ι) P k d B
      (Invariance.MOO.propBddEta3 α) I ER ES where
  R := D.R
  S := D.S
  lowR := D.lowR
  lowS := D.lowS
  low_match := D.low_match
  R_taylor := D.R_taylor
  S_taylor := D.S_taylor
  R_l3_l2 := by
    intro j
    have hη0 : 0 < Invariance.MOO.propBddEta3 α :=
      Invariance.MOO.propBddEta3_pos hα0
    have hη1 : Invariance.MOO.propBddEta3 α ≤ 1 :=
      Invariance.MOO.propBddEta3_le_one_of_nonzeroAtomMassAtLeast
        P hα0 hatom
    have hbase :=
      Invariance.MOO.l3_l2_of_nonzeroAtomMassAtLeast_propBddEta3
        P (D.R j) hα0 hatom (D.R_mean j)
    have hK :
        1 / Invariance.MOO.propBddEta3 α
          ≤ 1 / (Invariance.MOO.propBddEta3 α) ^ d :=
      one_div_le_one_div_pow_of_one_le hη0 hη1 hd
    exact hbase.trans
      (mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg _))
  S_l3_l2 := by
    intro j
    have hη0 : 0 < Invariance.MOO.propBddEta3 α :=
      Invariance.MOO.propBddEta3_pos hα0
    have hη1 : Invariance.MOO.propBddEta3 α ≤ 1 :=
      Invariance.MOO.propBddEta3_le_one_of_nonzeroAtomMassAtLeast
        P hα0 hatom
    have hbase :=
      Invariance.MOO.l3_l2_of_nonzeroAtomMassAtLeast_propBddEta3
        P (D.S j) hα0 hatom (D.S_mean j)
    have hK :
        1 / Invariance.MOO.propBddEta3 α
          ≤ 1 / (Invariance.MOO.propBddEta3 α) ^ d :=
      one_div_le_one_div_pow_of_one_le hη0 hη1 hd
    exact hbase.trans
      (mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg _))
  R_second := D.R_second
  S_second := D.S_second

end CJCoordinateRawTaylorData

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ} (Q : VectorMultilinearCoefficientModel n m k)

/--
Theorem 4.1 of Mossel's paper (the invariance principle) with the hypercontractive fields
supplied by the finite-atom MOO estimate, using the non-sharp `q = 3` constant `propBddEta3 α`.
-/
theorem cjEndpointError_le_propBddEta3_of_rawTaylorData
    {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (P : FiniteProbabilityMass Ω)
    {α τ : ℝ} {d : ℕ} {B : ℝ}
    (E : ℕ → ℝ)
    (hα0 : 0 < α)
    (hatom : Invariance.MOO.nonzeroAtomMassAtLeast P α)
    (hd : 1 ≤ d)
    (hB : 0 ≤ B)
    (hsupp : Q.supportedDegreeLE d)
    (hsmall : ∀ i : Fin n, Q.influence i ≤ τ)
    (hvar : Q.variance ≤ 1)
    (hdata : ∀ i : Fin n,
      CJCoordinateRawTaylorData (Ω := Ω) (ι := ι) P k d B
        (Q.influence i) (E (i : ℕ)) (E ((i : ℕ) + 1))) :
    |E 0 - E n| ≤
      2 * (d : ℝ) * B * (k : ℝ) ^ (3 : ℕ) *
        Real.sqrt τ / (Invariance.MOO.propBddEta3 α) ^ (3 * d) := by
  have hη : 0 < Invariance.MOO.propBddEta3 α :=
    Invariance.MOO.propBddEta3_pos hα0
  refine Q.cjEndpointError_le_paper_of_taylorData
    (Ω := Ω) (ι := ι) P (τ := τ) (d := d) (B := B)
    (η := Invariance.MOO.propBddEta3 α)
    E hB hη hsupp hsmall hvar ?_
  intro i
  exact CJCoordinateRawTaylorData.toCJCoordinateTaylorData_propBddEta3
    P hα0 hatom hd (hdata i)

/--
Theorem 4.1 of Mossel's paper with the finite-atom MOO hypercontractive input expanded into the
explicit `α^{-d/2}` growth factor `propBddCjAlphaFactor α d`.
-/
theorem cjEndpointError_le_propBddAlphaFactor_of_rawTaylorData
    {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (P : FiniteProbabilityMass Ω)
    {α τ : ℝ} {d : ℕ} {B : ℝ}
    (E : ℕ → ℝ)
    (hα0 : 0 < α)
    (hatom : Invariance.MOO.nonzeroAtomMassAtLeast P α)
    (hd : 1 ≤ d)
    (hB : 0 ≤ B)
    (hsupp : Q.supportedDegreeLE d)
    (hsmall : ∀ i : Fin n, Q.influence i ≤ τ)
    (hvar : Q.variance ≤ 1)
    (hdata : ∀ i : Fin n,
      CJCoordinateRawTaylorData (Ω := Ω) (ι := ι) P k d B
        (Q.influence i) (E (i : ℕ)) (E ((i : ℕ) + 1))) :
    |E 0 - E n| ≤
      2 * (d : ℝ) * B * (k : ℝ) ^ (3 : ℕ) *
        propBddCjAlphaFactor α d * Real.sqrt τ := by
  have hbase :=
    Q.cjEndpointError_le_propBddEta3_of_rawTaylorData
      P E hα0 hatom hd hB hsupp hsmall hvar hdata
  calc
    |E 0 - E n|
        ≤ 2 * (d : ℝ) * B * (k : ℝ) ^ (3 : ℕ) *
          Real.sqrt τ / (Invariance.MOO.propBddEta3 α) ^ (3 * d) :=
        hbase
    _ =
      2 * (d : ℝ) * B * (k : ℝ) ^ (3 : ℕ) *
        propBddCjAlphaFactor α d * Real.sqrt τ := by
        rw [show
          2 * (d : ℝ) * B * (k : ℝ) ^ (3 : ℕ) *
              Real.sqrt τ / (Invariance.MOO.propBddEta3 α) ^ (3 * d)
            =
          2 * (d : ℝ) * B * (k : ℝ) ^ (3 : ℕ) *
              (1 / (Invariance.MOO.propBddEta3 α) ^ (3 * d)) *
                Real.sqrt τ by
            ring]
        rw [inv_propBddEta3_pow_eq_alphaFactor hα0 d]

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
