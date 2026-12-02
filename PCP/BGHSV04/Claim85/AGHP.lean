import PCP.BGHSV04.Claim85.CharacterSurvival

/-!
# Claim 8.5: the polynomial-evaluation small-bias space

This file proves the algebraic core of the small-bias space of Alon, Goldreich, Håstad and Peralta
(AGHP), used in Claim 8.5 of §8.1 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust
PCPs of Proximity, Shorter PCPs and Applications to Coding*. The direction indexed by `(a, b)` has
coordinates `a^i * b`. A nonzero frequency `ξ` gives a nonzero polynomial
`∑ ξ_i X^i` of degree `< m`; averaging a primitive additive character over `b` leaves only the
roots of that polynomial, so the bias is at most `(m - 1)/|F|`
(`finiteFieldSmallBias_polynomialEvaluation`). The binary-coordinate version and the choice of the
seed field are in `PCP.BGHSV04.Claim85.AGHPBinary`.
-/

namespace PCP.BGHSV04
section
open PCP.MRLowDegree

open DHK
open Polynomial
open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F]

/-- The polynomial-evaluation direction indexed by `(a, b)`: the vector `(a^i * b)_{i < m}`. -/
def polynomialEvaluationDirection {m : ℕ} (a b : F) : Fin m → F :=
  fun i => a ^ (i : ℕ) * b

/-- The polynomial `∑_i ξ_i X^i` whose coefficients are the frequency `ξ`. -/
def polynomialEvaluationPoly {m : ℕ} (ξ : Fin m → F) : Polynomial F :=
  ∑ i : Fin m, Polynomial.C (ξ i) * Polynomial.X ^ (i : ℕ)

theorem eval_polynomialEvaluationPoly {m : ℕ} (ξ : Fin m → F) (a : F) :
    Polynomial.eval a (polynomialEvaluationPoly ξ) =
      ∑ i : Fin m, ξ i * a ^ (i : ℕ) := by
  unfold polynomialEvaluationPoly
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

theorem polynomialEvaluationPoly_natDegree_lt {m : ℕ}
    {ξ : Fin m → F} (hξ : ξ ≠ 0) :
    (polynomialEvaluationPoly ξ).natDegree < m := by
  apply lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _)
  rw [Finset.fold_max_lt]
  have hm : 1 ≤ m := by
    by_contra hm
    have hm0 : m = 0 := by omega
    subst m
    exact hξ (funext (fun i => Fin.elim0 i))
  refine ⟨hm, ?_⟩
  intro i _hi
  calc
    (Polynomial.C (ξ i) * Polynomial.X ^ (i : ℕ)).natDegree
        ≤ (Polynomial.C (ξ i)).natDegree + (Polynomial.X ^ (i : ℕ)).natDegree :=
          Polynomial.natDegree_mul_le
    _ ≤ 0 + (i : ℕ) := by
      gcongr
      · exact (Polynomial.natDegree_C _).le
      · exact Polynomial.natDegree_X_pow_le _
    _ < m := by simp only [zero_add]; exact i.2

theorem polynomialEvaluationPoly_ne_zero {m : ℕ} {ξ : Fin m → F} (hξ : ξ ≠ 0) :
    polynomialEvaluationPoly ξ ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, ξ i ≠ 0 := by
    by_contra h
    push Not at h
    exact hξ (funext h)
  intro hpoly
  have hcoeff : (polynomialEvaluationPoly ξ).coeff (i : ℕ) = ξ i := by
    unfold polynomialEvaluationPoly
    rw [Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single i]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro j _hj hji
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [ite_eq_right]
      · ring
      · intro h
        exact hji (Fin.ext h.symm)
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [hpoly] at hcoeff
  simp at hcoeff
  exact hi hcoeff.symm

theorem polynomialEvaluation_root_count {m : ℕ} [Fintype F] [DecidableEq F]
    {ξ : Fin m → F} (hξ : ξ ≠ 0) :
    ((Finset.univ.filter
        (fun a : F => ∑ i : Fin m, ξ i * a ^ (i : ℕ) = 0)).card) ≤ m - 1 := by
  set Z : Finset F := Finset.univ.filter
      (fun a : F => Polynomial.eval a (polynomialEvaluationPoly ξ) = 0) with hZ
  have hZeq : (Finset.univ.filter
      (fun a : F => ∑ i : Fin m, ξ i * a ^ (i : ℕ) = 0)) = Z := by
    apply Finset.filter_congr
    intro a _ha
    rw [eval_polynomialEvaluationPoly]
  rw [hZeq]
  have hsub : Z.val ⊆ (polynomialEvaluationPoly ξ).roots := by
    intro a ha
    rw [hZ] at ha
    simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [Polynomial.mem_roots (polynomialEvaluationPoly_ne_zero hξ)]
    exact ha
  have hcard := Polynomial.card_le_degree_of_subset_roots hsub
  have hdeg := polynomialEvaluationPoly_natDegree_lt hξ
  omega

theorem finiteFieldLinearAddChar_polynomialEvaluationDirection {m : ℕ}
    [Fintype F] (ξ : Fin m → F) (a b : F) :
    finiteFieldLinearAddChar (F := F) ξ (polynomialEvaluationDirection a b) =
      (AddChar.FiniteField.primitiveChar_to_Complex F).mulShift
        (∑ i : Fin m, ξ i * a ^ (i : ℕ)) b := by
  change (AddChar.FiniteField.primitiveChar_to_Complex F)
      (finiteFieldDotAddMonoidHom ξ (polynomialEvaluationDirection a b)) = _
  rw [AddChar.mulShift_apply]
  congr 1
  unfold finiteFieldDotAddMonoidHom polynomialEvaluationDirection
  calc
    (∑ i : Fin m, ξ i * (a ^ (i : ℕ) * b)) =
        ∑ i : Fin m, (ξ i * a ^ (i : ℕ)) * b := by
          apply Finset.sum_congr rfl
          intro i _hi
          ring
    _ = (∑ i : Fin m, ξ i * a ^ (i : ℕ)) * b := by
      rw [Finset.sum_mul]

/-- The average over `(a, b) ∈ F × F` of the linear character `ξ` at the direction
`(a^i * b)_i` has norm at most the number of roots of `∑ ξ_i a^i` divided by `|F|`. -/
theorem complexAvg_polynomialEvaluationDirection_norm_le {m : ℕ}
    [Fintype F] [DecidableEq F] (ξ : Fin m → F) :
    ‖complexAvg (fun ab : F × F =>
      finiteFieldLinearAddChar (F := F) ξ
        (polynomialEvaluationDirection ab.1 ab.2))‖ ≤
      ((Finset.univ.filter
        (fun a : F => ∑ i : Fin m, ξ i * a ^ (i : ℕ) = 0)).card : ℝ) /
        Fintype.card F := by
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex F
  let P : F → F := fun a => ∑ i : Fin m, ξ i * a ^ (i : ℕ)
  have hchar (a b : F) :
      finiteFieldLinearAddChar (F := F) ξ
          (polynomialEvaluationDirection a b) =
        (ψ.mulShift (P a)) b := by
    simpa [ψ, P] using finiteFieldLinearAddChar_polynomialEvaluationDirection ξ a b
  have hinner (a : F) :
      ∑ b : F, finiteFieldLinearAddChar (F := F) ξ
          (polynomialEvaluationDirection a b) =
        if P a = 0 then (Fintype.card F : ℂ) else 0 := by
    calc
      ∑ b : F, finiteFieldLinearAddChar (F := F) ξ
          (polynomialEvaluationDirection a b) =
          ∑ b : F, (ψ.mulShift (P a)) b := by
            apply Finset.sum_congr rfl
            intro b _hb
            exact hchar a b
      _ = ∑ b : F, ψ ((P a) * b) := by
            apply Finset.sum_congr rfl
            intro b _hb
            rw [AddChar.mulShift_apply]
      _ = if P a = 0 then (Fintype.card F : ℂ) else 0 := by
            simpa [ψ, mul_comm] using AddChar.sum_mulShift (P a)
              (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F)
  have hsum :
      ∑ ab : F × F,
          finiteFieldLinearAddChar (F := F) ξ
            (polynomialEvaluationDirection ab.1 ab.2) =
        ∑ a : F, if P a = 0 then (Fintype.card F : ℂ) else 0 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _ha
    exact hinner a
  have hsum_filter :
      (∑ a : F, if P a = 0 then (Fintype.card F : ℂ) else 0) =
        ((Finset.univ.filter (fun a : F => P a = 0)).card : ℂ) *
          (Fintype.card F : ℂ) := by
    have hfiltereq :
        (∑ a : F, if P a = 0 then (Fintype.card F : ℂ) else 0) =
          ∑ a ∈ (Finset.univ.filter (fun a : F => P a = 0)),
            (Fintype.card F : ℂ) := by
      rw [Finset.sum_filter]
    rw [hfiltereq]
    simp [nsmul_eq_mul]
  have hcardF : (Fintype.card F : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := F))
  have havg :
      complexAvg (fun ab : F × F =>
          finiteFieldLinearAddChar (F := F) ξ
            (polynomialEvaluationDirection ab.1 ab.2)) =
        ((Finset.univ.filter (fun a : F => P a = 0)).card : ℂ) /
          (Fintype.card F : ℂ) := by
    unfold complexAvg
    rw [hsum, hsum_filter, Fintype.card_prod]
    rw [Nat.cast_mul]
    field_simp
  rw [havg]
  simp only [P]
  have hnonneg : (0 : ℝ) ≤
      ((Finset.univ.filter
        (fun a : F => ∑ i : Fin m, ξ i * a ^ (i : ℕ) = 0)).card : ℝ) /
          Fintype.card F := by
    positivity
  rw [Complex.norm_div, Complex.norm_natCast, Complex.norm_natCast]

/-- The bias bound of `complexAvg_polynomialEvaluationDirection_norm_le` for an arbitrary primitive
additive character `ψ`: the average of `ψ(∑ ξ_i a^i b)` over `(a, b)` has norm at most the number
of roots of `∑ ξ_i a^i` divided by `|F|`. It applies to characters such as the trace of a field
into `ZMod 2` composed with a character of `ZMod 2`. -/
theorem complexAvg_addChar_polynomialEvaluation_norm_le {m : ℕ}
    [Fintype F] [DecidableEq F] (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (ξ : Fin m → F) :
    ‖complexAvg (fun ab : F × F =>
      ψ (∑ i : Fin m, ξ i * (ab.1 ^ (i : ℕ) * ab.2)))‖ ≤
      ((Finset.univ.filter
        (fun a : F => ∑ i : Fin m, ξ i * a ^ (i : ℕ) = 0)).card : ℝ) /
        Fintype.card F := by
  let P : F → F := fun a => ∑ i : Fin m, ξ i * a ^ (i : ℕ)
  have hinner (a : F) :
      ∑ b : F, ψ (∑ i : Fin m, ξ i * (a ^ (i : ℕ) * b)) =
        if P a = 0 then (Fintype.card F : ℂ) else 0 := by
    calc
      ∑ b : F, ψ (∑ i : Fin m, ξ i * (a ^ (i : ℕ) * b)) =
          ∑ b : F, ψ (P a * b) := by
            apply Finset.sum_congr rfl
            intro b _hb
            congr 1
            dsimp [P]
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i _hi
            ring
      _ = if P a = 0 then (Fintype.card F : ℂ) else 0 := by
        simpa [AddChar.mulShift_apply, mul_comm] using AddChar.sum_mulShift (P a) hψ
  have hsum :
      ∑ ab : F × F, ψ (∑ i : Fin m, ξ i * (ab.1 ^ (i : ℕ) * ab.2)) =
        ∑ a : F, if P a = 0 then (Fintype.card F : ℂ) else 0 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _ha
    exact hinner a
  have hsum_filter :
      (∑ a : F, if P a = 0 then (Fintype.card F : ℂ) else 0) =
        ((Finset.univ.filter (fun a : F => P a = 0)).card : ℂ) *
          (Fintype.card F : ℂ) := by
    have hfiltereq :
        (∑ a : F, if P a = 0 then (Fintype.card F : ℂ) else 0) =
          ∑ a ∈ (Finset.univ.filter (fun a : F => P a = 0)),
            (Fintype.card F : ℂ) := by
      rw [Finset.sum_filter]
    rw [hfiltereq]
    simp [nsmul_eq_mul]
  have hcardF : (Fintype.card F : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := F))
  have havg :
      complexAvg (fun ab : F × F =>
          ψ (∑ i : Fin m, ξ i * (ab.1 ^ (i : ℕ) * ab.2))) =
        ((Finset.univ.filter (fun a : F => P a = 0)).card : ℂ) /
          (Fintype.card F : ℂ) := by
    unfold complexAvg
    rw [hsum, hsum_filter, Fintype.card_prod]
    rw [Nat.cast_mul]
    field_simp
  rw [havg]
  simp only [P]
  have hnonneg : (0 : ℝ) ≤
      ((Finset.univ.filter
        (fun a : F => ∑ i : Fin m, ξ i * a ^ (i : ℕ) = 0)).card : ℝ) /
          Fintype.card F := by
    positivity
  rw [Complex.norm_div, Complex.norm_natCast, Complex.norm_natCast]

/-- The AGHP directions `(a^i * b)_i`, `(a, b) ∈ F × F`, form a `λ`-biased family in `F^m`
whenever `(m - 1)/|F| ≤ λ`. -/
theorem finiteFieldSmallBias_polynomialEvaluation {m : ℕ} {lambda : ℝ}
    [Fintype F] [DecidableEq F]
    (hbound : ((m : ℝ) - 1) / Fintype.card F ≤ lambda) :
    finiteFieldSmallBias (m := m) (Y := F × F)
      (fun ab => polynomialEvaluationDirection ab.1 ab.2) lambda := by
  intro ξ hξ
  have hroot := polynomialEvaluation_root_count hξ
  have havg := complexAvg_polynomialEvaluationDirection_norm_le ξ
  have hroot' : ((Finset.univ.filter
        (fun a : F => ∑ i : Fin m, ξ i * a ^ (i : ℕ) = 0)).card : ℝ) ≤ m - 1 := by
    have hm : 1 ≤ m := by
      by_contra hm
      have hm0 : m = 0 := by omega
      subst m
      exact hξ (funext (fun i => Fin.elim0 i))
    calc
      ((Finset.univ.filter
          (fun a : F => ∑ i : Fin m, ξ i * a ^ (i : ℕ) = 0)).card : ℝ) ≤
          ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hroot
      _ = (m : ℝ) - 1 := by rw [Nat.cast_sub hm]; norm_num
  calc
    ‖complexAvg (fun y : F × F =>
        finiteFieldLinearAddChar (F := F) ξ
          (polynomialEvaluationDirection y.1 y.2))‖ ≤
        ((Finset.univ.filter
          (fun a : F => ∑ i : Fin m, ξ i * a ^ (i : ℕ) = 0)).card : ℝ) /
          Fintype.card F := havg
    _ ≤ ((m : ℝ) - 1) / Fintype.card F := by
      gcongr
    _ ≤ lambda := hbound

end
end
end PCP.BGHSV04
