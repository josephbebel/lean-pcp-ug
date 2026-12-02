import UniqueGames.LongCodeMOO.RealChain.Gaussian.ResamplingReduction
import UniqueGames.LongCodeMOO.RealChain.Gaussian.CubicIntegrable
import UniqueGames.LongCodeMOO.Coordinates.Fiber.Averaging
import Gaussian.Measure.MeanComplex
import UniqueGames.LongCodeMOO.RealChain.Ensemble.GaussianFactorMoments

/-!
# Orthonormality of the mixed discrete/Gaussian chain basis

At step `k` of the real-basis replacement chain, the character `χ_β` is replaced by the mixed
basis function `longCodePaperRealChainBasisC k β x y`: the product of the real-basis Gaussian
factors of the coordinates `j < k` and the discrete characters of the coordinates `j ≥ k`. This
file proves that these functions are orthonormal under the uniform average over `x` and the
standard Gaussian mean over `y` (`avg_gaussianMean_longCodePaperRealChainBasisC_mul_conj_eq_ite`).
This is the Parseval identity behind the second-moment identities of the chain.

The proof goes one coordinate at a time. A discrete factor is orthonormal against coefficients
that do not depend on its coordinate
(`avg_gaussianMean_mul_discreteFactor_mul_conj_eq_ite_of_update_invariant`); the same holds for
a Gaussian factor against coefficients that do not depend on its Gaussians
(`gaussianMean_mul_longCodePaperRealGaussianFactor_mul_conj_eq_ite_of_update_invariant`).
Hence replacing coordinate `k` does not change the inner products
(`avg_gaussianMean_longCodePaperRealChainBasisC_succ_eq`), and at step `0` they are those of
the characters.
-/

namespace UniqueGames
section

open Gaussian
open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate

noncomputable section

/-- For a single coordinate (`R = 1`), the Gaussian indices `(0, u)` are in bijection with the
real basis vectors `u`. -/
noncomputable def longCodePaperRealSingleIndexEquiv
    (q : ℕ) [NeZero q] :
    longCodePaperRealGaussianIndex q 1 ≃ LongCodePaperRealCoord q where
  toFun s := s.2
  invFun u := (0, u)
  left_inv s := by
    rcases s with ⟨j, u⟩
    cases' j with j hj
    simp at hj
    subst j
    rfl
  right_inv u := rfl

/-- The mixed basis function of `β` at step `k`: the product of the real-basis Gaussian factors
of the coordinates `j < k` and the discrete characters of the coordinates `j ≥ k`. At `k = 0` it
is the character `χ_β`. -/
def longCodePaperRealChainBasisC
    {q R : ℕ} [NeZero q]
    (k : ℕ)
    (β : LongCodePoint q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) : ℂ :=
  (Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k))
      (fun j => longCodePaperRealGaussianFactor (q := q) (R := R) β j y)) *
    (Finset.prod (Finset.univ.filter (fun j : Fin R => k ≤ j.1))
      (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x))

/-- The mixed basis function of `β` at step `k` without its factor at coordinate `k`: the
Gaussian factors of the coordinates `j < k` times the discrete characters of the coordinates
`j > k`. -/
def longCodePaperRealChainRestBasisC
    {q R : ℕ} [NeZero q]
    (k : Fin R)
    (β : LongCodePoint q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) : ℂ :=
  (Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
      (fun j => longCodePaperRealGaussianFactor (q := q) (R := R) β j y)) *
    (Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
      (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x))

theorem prod_univ_longCodePaperDiscreteFactor_eq_longCodeChar_mixedBasis
    {q R : ℕ} [NeZero q]
    (β x : LongCodePoint q R) :
    ∏ j : Fin R, longCodePaperDiscreteFactor (q := q) (R := R) β j x =
      longCodeChar (q := q) β x := by
  rw [longCodeChar_eq_stdAddChar_sum]
  simp [longCodePaperDiscreteFactor, stdAddChar_sum_eq_prod]

theorem longCodePaperRealChainBasisC_zero_eq_longCodeChar
    {q R : ℕ} [NeZero q]
    (β x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealChainBasisC (q := q) (R := R) 0 β x y =
      longCodeChar (q := q) β x := by
  unfold longCodePaperRealChainBasisC
  simp [prod_univ_longCodePaperDiscreteFactor_eq_longCodeChar_mixedBasis]

theorem longCodePaperRealChainBasisC_eq_rest_mul_discrete
    {q R : ℕ} [NeZero q]
    (k : Fin R)
    (β : LongCodePoint q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealChainBasisC (q := q) (R := R) k.1 β x y =
      longCodePaperRealChainRestBasisC (q := q) (R := R) k β x y *
        longCodePaperDiscreteFactor (q := q) (R := R) β k x := by
  unfold longCodePaperRealChainBasisC longCodePaperRealChainRestBasisC
  have hk_mem : k ∈ Finset.univ.filter (fun j : Fin R => k.1 ≤ j.1) := by
    simp
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hk_mem]
  rw [filter_ge_erase_eq_filter_gt]
  ring

theorem longCodePaperRealChainBasisC_succ_eq_rest_mul_gaussian
    {q R : ℕ} [NeZero q]
    (k : Fin R)
    (β : LongCodePoint q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealChainBasisC (q := q) (R := R) (k.1 + 1) β x y =
      longCodePaperRealChainRestBasisC (q := q) (R := R) k β x y *
        longCodePaperRealGaussianFactor (q := q) (R := R) β k y := by
  unfold longCodePaperRealChainBasisC longCodePaperRealChainRestBasisC
  have hk_mem : k ∈ Finset.univ.filter (fun j : Fin R => j.1 < k.1 + 1) := by
    simp
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hk_mem]
  rw [filter_lt_succ_diff_eq_filter_lt]
  simp [mul_left_comm, mul_comm]

lemma eq_of_update_invariant
    {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → α) → β)
    (hF : ∀ z : ι → α, ∀ i : ι, ∀ t : α, F (Function.update z i t) = F z)
    (z z' : ι → α) :
    F z = F z' := by
  classical
  have haux :
      ∀ s : Finset ι,
        F (fun i => if i ∈ s then z' i else z i) = F z := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro i s hi hs
      let w : ι → α := fun j => if j ∈ s then z' j else z j
      have hupdate :
          Function.update w i (z' i) = fun j => if j ∈ insert i s then z' j else z j := by
        funext j
        by_cases hji : j = i
        · subst hji
          simp [w, hi]
        · by_cases hjs : j ∈ s
          · simp [Function.update, hji, w, hjs]
          · simp [Function.update, hji, w, hjs]
      rw [← hupdate, hF w i (z' i), hs]
  simpa using (haux Finset.univ).symm

lemma longCodePaperRealSplitAssemble_update_active
    {q R : ℕ} [NeZero q]
    (k : Fin R)
    (ya : LongCodePaperRealCoord q → ℝ)
    (yr : longCodePaperRealInactiveIndex q R k → ℝ)
    (u : LongCodePaperRealCoord q)
    (t : ℝ) :
    Function.update
        (longCodePaperRealSplitAssemble (q := q) (R := R) k ya yr)
        ((longCodePaperRealGaussianEquiv q R) (k, u)) t
      =
    longCodePaperRealSplitAssemble (q := q) (R := R) k (Function.update ya u t) yr := by
  funext i
  let s : longCodePaperRealGaussianIndex q R := (longCodePaperRealGaussianEquiv q R).symm i
  have hi : i = (longCodePaperRealGaussianEquiv q R) s := by
    exact ((longCodePaperRealGaussianEquiv q R).apply_symm_apply i).symm
  rcases s with ⟨j, v⟩
  by_cases hj : j = k
  · subst hj
    by_cases hv : v = u
    · subst hv
      simp [Function.update, hi, longCodePaperRealSplitAssemble_apply_active]
    · simp [Function.update, hi, hv, longCodePaperRealSplitAssemble_apply_active]
  · simp [Function.update, hi, hj, longCodePaperRealSplitAssemble_apply_inactive]

theorem avg_avg_update_eq_avg_complex
    {q R : ℕ} [NeZero q] (i : Fin R) (f : LongCodePoint q R → ℂ) :
    Gaussian.avgC (fun x : LongCodePoint q R =>
      Gaussian.avgC (fun a : LongCodeValue q => f (Function.update x i a)))
      =
    Gaussian.avgC f := by
  rw [avg_avg_eq_avg_prod_complex]
  have hsum :
      ∑ p : LongCodePoint q R × LongCodeValue q, f (Function.update p.1 i p.2) =
        ∑ p : LongCodePoint q R × LongCodeValue q, f p.1 := by
    exact Fintype.sum_equiv
      (longCodeCoordUpdateEquiv (q := q) (R := R) i)
      (fun p : LongCodePoint q R × LongCodeValue q => f (Function.update p.1 i p.2))
      (fun p : LongCodePoint q R × LongCodeValue q => f p.1)
      (fun p => by
        rcases p with ⟨x, a⟩
        simp [longCodeCoordUpdateEquiv])
  calc
    Gaussian.avgC
        (fun p : LongCodePoint q R × LongCodeValue q => f (Function.update p.1 i p.2))
      =
        Gaussian.avgC (fun p : LongCodePoint q R × LongCodeValue q => f p.1) := by
          unfold Gaussian.avgC
          simp [Fintype.card_prod, hsum]
    _ = Gaussian.avgC f := by
          calc
            Gaussian.avgC (fun p : LongCodePoint q R × LongCodeValue q => f p.1)
              =
            Gaussian.avgC (fun x : LongCodePoint q R =>
              Gaussian.avgC (fun _a : LongCodeValue q => f x)) := by
                symm
                exact avg_avg_eq_avg_prod_complex
                  (f := fun x : LongCodePoint q R => fun _a : LongCodeValue q => f x)
            _ = Gaussian.avgC f := by
                apply Gaussian.avgC_eq_of_const
                intro x
                unfold Gaussian.avgC
                simp [NeZero.ne q]

theorem avg_gaussianMean_comm_complex
    {α : Type*} [Fintype α]
    (n : ℕ)
    (g : α → (Fin n → ℝ) → ℂ)
    (hg_int : ∀ a, Integrable (g a) (Measure.pi (fun _ : Fin n => gaussianReal 0 1))) :
    Gaussian.avgC (fun a : α => Gaussian.gaussianMeanC n (g a))
      =
    Gaussian.gaussianMeanC n (fun y => Gaussian.avgC (fun a : α => g a y)) := by
  classical
  calc
    Gaussian.avgC (fun a : α => Gaussian.gaussianMeanC n (g a))
      = ((∑ a : α, ∫ x : Fin n → ℝ, g a x ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)) /
          (Fintype.card α : ℂ)) := by
            unfold Gaussian.avgC Gaussian.gaussianMeanC
            simp
    _ =
      (∫ x : Fin n → ℝ, ∑ a : α, g a x ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)) /
        (Fintype.card α : ℂ) := by
          rw [MeasureTheory.integral_finsetSum _ (fun a _ => hg_int a)]
    _ = Gaussian.gaussianMeanC n (fun y => Gaussian.avgC (fun a : α => g a y)) := by
          unfold Gaussian.gaussianMeanC Gaussian.avgC
          rw [show
            (∫ x : Fin n → ℝ, (∑ a : α, g a x) / (Fintype.card α : ℂ)
                ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1))
              =
            (∫ x : Fin n → ℝ, ∑ a : α, g a x
                ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)) / (Fintype.card α : ℂ) by
              simpa [div_eq_mul_inv] using
                (MeasureTheory.integral_mul_const
                  ((Fintype.card α : ℂ)⁻¹)
                  (fun x : Fin n → ℝ => ∑ a : α, g a x))]


theorem longCodePaperRealChainRestBasisC_update_discrete_active
    {q R : ℕ} [NeZero q]
    (k : Fin R)
    (β : LongCodePoint q R)
    (x : LongCodePoint q R)
    (a : LongCodeValue q)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealChainRestBasisC (q := q) (R := R) k β
      (Function.update x k a) y
      =
    longCodePaperRealChainRestBasisC (q := q) (R := R) k β x y := by
  unfold longCodePaperRealChainRestBasisC
  congr 1
  refine Finset.prod_congr rfl ?_
  intro j hj
  have hjne : j ≠ k := by
    have hjgt : k.1 < j.1 := (Finset.mem_filter.mp hj).2
    exact fun hEq => by simp [hEq] at hjgt
  simp [longCodePaperDiscreteFactor, Function.update, hjne]

theorem longCodePaperRealChainRestBasisC_update_gaussian_active
    {q R : ℕ} [NeZero q]
    (k : Fin R)
    (β : LongCodePoint q R)
    (x : LongCodePoint q R)
    (u : LongCodePaperRealCoord q)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ)
    (t : ℝ) :
    longCodePaperRealChainRestBasisC (q := q) (R := R) k β x
      (Function.update y ((longCodePaperRealGaussianEquiv q R) (k, u)) t)
      =
    longCodePaperRealChainRestBasisC (q := q) (R := R) k β x y := by
  unfold longCodePaperRealChainRestBasisC
  congr 1
  refine Finset.prod_congr rfl ?_
  intro j hj
  have hjne : j ≠ k := by
    have hjlt : j.1 < k.1 := (Finset.mem_filter.mp hj).2
    exact fun hEq => by simp [hEq] at hjlt
  exact longCodePaperRealGaussianFactor_update_of_ne
    (q := q) (R := R) hjne u y t

/-- Orthogonality of the discrete factor at coordinate `k` against a coefficient `A` that does not
depend on the `k`-th coordinate of `x`: the mixed mean of `A · χ_{β k} · conj χ_{β' k}` is that
of `A` if `β k = β' k`, and `0` otherwise. -/
theorem avg_gaussianMean_mul_discreteFactor_mul_conj_eq_ite_of_update_invariant
    {q R : ℕ} [NeZero q]
    (k : Fin R)
    (β β' : LongCodePoint q R)
    (A : LongCodePoint q R → (Fin (longCodePaperRealGaussianDim q R) → ℝ) → ℂ)
    (hA : ∀ x : LongCodePoint q R, ∀ a : LongCodeValue q,
      A (Function.update x k a) = A x) :
    Gaussian.avgC (fun x : LongCodePoint q R =>
      Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R)
        (fun y =>
          A x y *
            longCodePaperDiscreteFactor (q := q) (R := R) β k x *
            conj (longCodePaperDiscreteFactor (q := q) (R := R) β' k x)))
      =
    if β k = β' k then
      Gaussian.avgC (fun x : LongCodePoint q R =>
        Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R) (A x))
    else 0 := by
  rw [← avg_avg_update_eq_avg_complex (q := q) (R := R) k
    (f := fun x : LongCodePoint q R =>
      Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R)
        (fun y =>
          A x y *
            longCodePaperDiscreteFactor (q := q) (R := R) β k x *
            conj (longCodePaperDiscreteFactor (q := q) (R := R) β' k x)))]
  have hdisc (x : LongCodePoint q R) :
      Gaussian.avgC (fun a : LongCodeValue q =>
        longCodePaperDiscreteFactor (q := q) (R := R) β k (Function.update x k a) *
          conj (longCodePaperDiscreteFactor (q := q) (R := R) β' k (Function.update x k a)))
        =
      if β k = β' k then 1 else 0 := by
    calc
      Gaussian.avgC (fun a : LongCodeValue q =>
          longCodePaperDiscreteFactor (q := q) (R := R) β k (Function.update x k a) *
            conj (longCodePaperDiscreteFactor (q := q) (R := R) β' k (Function.update x k a)))
        =
          Gaussian.avgC (fun a : LongCodeValue q =>
            ZMod.stdAddChar (N := q) (a * β k) *
              ZMod.stdAddChar (N := q) (-a * β' k)) := by
                apply Gaussian.avgC_eq_of_const
                intro a
                simp [longCodePaperDiscreteFactor, Function.update, mul_comm, AddChar.map_neg_eq_conj]
      _ = if β k = β' k then 1 else 0 := by
            unfold Gaussian.avgC
            have hsum :
                ∑ a : LongCodeValue q,
                  ZMod.stdAddChar (N := q) (a * β k) * ZMod.stdAddChar (N := q) (-a * β' k)
                  =
                if β k - β' k = 0 then q else 0 := by
              calc
                ∑ a : LongCodeValue q,
                    ZMod.stdAddChar (N := q) (a * β k) * ZMod.stdAddChar (N := q) (-a * β' k)
                  =
                    ∑ a : LongCodeValue q, ZMod.stdAddChar (N := q) (a * (β k - β' k)) := by
                      refine Finset.sum_congr rfl ?_
                      intro a ha
                      rw [← AddChar.map_add_eq_mul]
                      congr 1
                      ring
                _ = if β k - β' k = 0 then q else 0 := by
                    simpa [mul_comm] using sum_stdAddChar_mul_eq_ite (q := q) (β k - β' k)
            by_cases hk : β k = β' k
            · have hz : β k - β' k = 0 := sub_eq_zero.mpr hk
              have hqcard : ((Fintype.card (LongCodeValue q) : ℂ)) = q := by simp
              rw [hsum, ite_eq_left hz, hqcard]
              field_simp [NeZero.ne q]
              simp [hk]
            · have hz : β k - β' k ≠ 0 := sub_ne_zero.mpr hk
              have hqcard : ((Fintype.card (LongCodeValue q) : ℂ)) = q := by simp
              rw [hsum, ite_eq_right hz, hqcard]
              simp [hk]
  have houter :
      Gaussian.avgC (fun x : LongCodePoint q R =>
        Gaussian.avgC (fun a : LongCodeValue q =>
          Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R)
            (fun y =>
              A (Function.update x k a) y *
                longCodePaperDiscreteFactor (q := q) (R := R) β k (Function.update x k a) *
                conj
                  (longCodePaperDiscreteFactor
                    (q := q) (R := R) β' k (Function.update x k a)))))
        =
      Gaussian.avgC (fun x : LongCodePoint q R =>
        if β k = β' k then
          Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R) (A x)
        else 0) := by
    apply Gaussian.avgC_eq_of_const
    intro x
    calc
      Gaussian.avgC (fun a : LongCodeValue q =>
          Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R)
            (fun y =>
              A (Function.update x k a) y *
                longCodePaperDiscreteFactor (q := q) (R := R) β k (Function.update x k a) *
                conj
                  (longCodePaperDiscreteFactor
                    (q := q) (R := R) β' k (Function.update x k a))))
        =
          Gaussian.avgC (fun a : LongCodeValue q =>
            Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R)
              (fun y =>
                A x y *
                  (longCodePaperDiscreteFactor (q := q) (R := R) β k
                    (Function.update x k a) *
                    conj
                      (longCodePaperDiscreteFactor
                        (q := q) (R := R) β' k (Function.update x k a))))) := by
              apply Gaussian.avgC_eq_of_const
              intro a
              apply Gaussian.gaussianMeanC_eq_of_pointwise
              intro y
              simp [hA]
              ring
      _ =
          Gaussian.avgC (fun a : LongCodeValue q =>
            Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R) (A x) *
              (longCodePaperDiscreteFactor (q := q) (R := R) β k (Function.update x k a) *
                conj
                  (longCodePaperDiscreteFactor
                    (q := q) (R := R) β' k (Function.update x k a)))) := by
                apply Gaussian.avgC_eq_of_const
                intro a
                calc
                  Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R)
                      (fun y =>
                        A x y *
                          (longCodePaperDiscreteFactor (q := q) (R := R) β k
                            (Function.update x k a) *
                            conj
                              (longCodePaperDiscreteFactor
                                (q := q) (R := R) β' k (Function.update x k a))))
                    =
                      Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R)
                        (fun y =>
                          (longCodePaperDiscreteFactor (q := q) (R := R) β k
                              (Function.update x k a) *
                              conj
                                (longCodePaperDiscreteFactor
                                  (q := q) (R := R) β' k (Function.update x k a))) *
                            A x y) := by
                              apply Gaussian.gaussianMeanC_eq_of_pointwise
                              intro y
                              ring
                  _ =
                      (longCodePaperDiscreteFactor (q := q) (R := R) β k
                          (Function.update x k a) *
                          conj
                            (longCodePaperDiscreteFactor
                              (q := q) (R := R) β' k (Function.update x k a))) *
                        Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R) (A x) := by
                          rw [Gaussian.gaussianMeanC_const_mul]
                  _ =
                      Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R) (A x) *
                        (longCodePaperDiscreteFactor (q := q) (R := R) β k
                          (Function.update x k a) *
                          conj
                            (longCodePaperDiscreteFactor
                              (q := q) (R := R) β' k (Function.update x k a))) := by
                          ring
      _ =
          Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R) (A x) *
            Gaussian.avgC (fun a : LongCodeValue q =>
              longCodePaperDiscreteFactor (q := q) (R := R) β k (Function.update x k a) *
                conj
                  (longCodePaperDiscreteFactor
                    (q := q) (R := R) β' k (Function.update x k a))) := by
              simpa using
                (Gaussian.avgC_mul_left
                  (c := Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R) (A x))
                  (f := fun a : LongCodeValue q =>
                    longCodePaperDiscreteFactor (q := q) (R := R) β k (Function.update x k a) *
                      conj
                        (longCodePaperDiscreteFactor
                          (q := q) (R := R) β' k (Function.update x k a))))
      _ =
          if β k = β' k then
            Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R) (A x)
          else 0 := by
            rw [hdisc]
            by_cases hk : β k = β' k <;> simp [hk]
  calc
    Gaussian.avgC (fun x : LongCodePoint q R =>
      Gaussian.avgC (fun a : LongCodeValue q =>
        Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R)
          (fun y =>
            A (Function.update x k a) y *
              longCodePaperDiscreteFactor (q := q) (R := R) β k (Function.update x k a) *
              conj
                (longCodePaperDiscreteFactor
                  (q := q) (R := R) β' k (Function.update x k a)))))
      =
        Gaussian.avgC (fun x : LongCodePoint q R =>
          if β k = β' k then
            Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R) (A x)
          else 0) := houter
    _ =
        if β k = β' k then
          Gaussian.avgC (fun x : LongCodePoint q R =>
            Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R) (A x))
        else 0 := by
          by_cases hk : β k = β' k <;> simp [hk, Gaussian.avgC]

theorem longCodePaperRealGaussianFactor_splitAssemble_eq_zeroInactive
    {q R : ℕ} [NeZero q]
    (k : Fin R)
    (β : LongCodePoint q R)
    (ya : LongCodePaperRealCoord q → ℝ)
    (yr : longCodePaperRealInactiveIndex q R k → ℝ) :
    longCodePaperRealGaussianFactor (q := q) (R := R) β k
      (longCodePaperRealSplitAssemble (q := q) (R := R) k ya yr)
      =
    longCodePaperRealGaussianFactor (q := q) (R := R) β k
      (longCodePaperRealSplitAssemble (q := q) (R := R) k ya (fun _ => 0)) := by
  unfold longCodePaperRealGaussianFactor
  by_cases hβ : β k = 0
  · simp [hβ]
  · let r := longCodePaperRealRep (q := q) hβ
    by_cases hself : r.1 = -r.1
    · rw [dite_eq_right hβ, dite_eq_right hβ, dite_eq_left hself, dite_eq_left hself]
      rw [longCodePaperRealSplitAssemble_apply_active (q := q) (R := R) k ya yr (.re r)]
      rw [longCodePaperRealSplitAssemble_apply_active (q := q) (R := R) k ya (fun _ => 0) (.re r)]
    · by_cases hrep : β k = r.1
      · rw [dite_eq_right hβ, dite_eq_right hβ, dite_eq_right hself, dite_eq_right hself, dite_eq_left hrep, dite_eq_left hrep]
        rw [longCodePaperRealSplitAssemble_apply_active (q := q) (R := R) k ya yr (.re r)]
        rw [longCodePaperRealSplitAssemble_apply_active (q := q) (R := R) k ya (fun _ => 0) (.re r)]
        rw [longCodePaperRealSplitAssemble_apply_active (q := q) (R := R) k ya yr (.im ⟨r, hself⟩)]
        rw [longCodePaperRealSplitAssemble_apply_active
          (q := q) (R := R) k ya (fun _ => 0) (.im ⟨r, hself⟩)]
      · rw [dite_eq_right hβ, dite_eq_right hβ, dite_eq_right hself, dite_eq_right hself, dite_eq_right hrep, dite_eq_right hrep]
        rw [longCodePaperRealSplitAssemble_apply_active (q := q) (R := R) k ya yr (.re r)]
        rw [longCodePaperRealSplitAssemble_apply_active (q := q) (R := R) k ya (fun _ => 0) (.re r)]
        rw [longCodePaperRealSplitAssemble_apply_active (q := q) (R := R) k ya yr (.im ⟨r, hself⟩)]
        rw [longCodePaperRealSplitAssemble_apply_active
          (q := q) (R := R) k ya (fun _ => 0) (.im ⟨r, hself⟩)]

theorem integral_gaussianPi_active_eq_gaussianMeanC
    {q : ℕ} [NeZero q]
    (F : (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) → ℂ) :
    ∫ ya : (LongCodePaperRealCoord q → ℝ),
        F (longCodePaperRealActiveVec (q := q) ya)
          ∂(Measure.pi (fun _ : LongCodePaperRealCoord q => gaussianReal 0 1))
      =
    Gaussian.gaussianMeanC (longCodePaperRealActiveGaussianDim q) F := by
  let μa : Measure (LongCodePaperRealCoord q → ℝ) :=
    Measure.pi (fun _ : LongCodePaperRealCoord q => gaussianReal 0 1)
  let μf : Measure (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) :=
    Measure.pi (fun _ : Fin (longCodePaperRealActiveGaussianDim q) => gaussianReal 0 1)
  let em : (LongCodePaperRealCoord q → ℝ) ≃ᵐ (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) :=
    MeasurableEquiv.piCongrLeft
      (fun _ : Fin (longCodePaperRealActiveGaussianDim q) => ℝ)
      (longCodePaperRealActiveGaussianEquiv q)
  have hmp : MeasurePreserving em μa μf := by
    simpa [μa, μf, em] using
      (MeasureTheory.measurePreserving_piCongrLeft
        (μ := fun _ : Fin (longCodePaperRealActiveGaussianDim q) => gaussianReal 0 1)
        (α := fun _ : Fin (longCodePaperRealActiveGaussianDim q) => ℝ)
        (longCodePaperRealActiveGaussianEquiv q))
  have hem :
      (fun ya : LongCodePaperRealCoord q → ℝ => F (longCodePaperRealActiveVec (q := q) ya))
        =
      fun ya => F (em ya) := by
    funext ya
    congr 1
    funext i
    simp [em, longCodePaperRealActiveVec, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_eq_cast]
  unfold Gaussian.gaussianMeanC
  simpa [μa, μf, hem] using
    (hmp.integral_comp' (g := F))

theorem longCodePaperRealGaussianFactor_splitAssemble_eq_single
    {q R : ℕ} [NeZero q]
    (k : Fin R)
    (β : LongCodePoint q R)
    (z : longCodePaperRealGaussianIndex q 1 → ℝ) :
    longCodePaperRealGaussianFactor (q := q) (R := R) β k
      (longCodePaperRealSplitAssemble (q := q) (R := R) k
        (fun u => z ((longCodePaperRealSingleIndexEquiv q).symm u))
        (fun _ => 0))
      =
    longCodePaperRealGaussianFactor (q := q) (R := 1) (fun _ => β k) 0
      (fun i => z ((longCodePaperRealGaussianEquiv q 1).symm i)) := by
  unfold longCodePaperRealGaussianFactor
  have hsingle_re (u : LongCodePaperRealCoord q) :
      (fun i => z ((longCodePaperRealGaussianEquiv q 1).symm i))
          ((longCodePaperRealGaussianEquiv q 1) (0, u))
        =
      z (0, u) := by
    simp
  by_cases hβ : β k = 0
  · simp [hβ]
  · let r := longCodePaperRealRep (q := q) hβ
    have hre :
        longCodePaperRealSplitAssemble (q := q) (R := R) k
          (fun u => z ((longCodePaperRealSingleIndexEquiv q).symm u))
          (fun _ => 0)
          ((longCodePaperRealGaussianEquiv q R) (k, .re r))
        =
      z (0, .re r) := by
        rw [longCodePaperRealSplitAssemble_apply_active (q := q) (R := R) k
          (fun u => z ((longCodePaperRealSingleIndexEquiv q).symm u)) (fun _ => 0) (.re r)]
        rfl
    by_cases hself : r.1 = -r.1
    · rw [dite_eq_right hβ, dite_eq_right hβ, dite_eq_left hself, dite_eq_left hself]
      rw [hre]
      simp [r]
    · by_cases hrep : β k = r.1
      · have him :
            longCodePaperRealSplitAssemble (q := q) (R := R) k
              (fun u => z ((longCodePaperRealSingleIndexEquiv q).symm u))
              (fun _ => 0)
              ((longCodePaperRealGaussianEquiv q R) (k, .im ⟨r, hself⟩))
            =
          z (0, .im ⟨r, hself⟩) := by
            rw [longCodePaperRealSplitAssemble_apply_active (q := q) (R := R) k
              (fun u => z ((longCodePaperRealSingleIndexEquiv q).symm u)) (fun _ => 0)
              (.im ⟨r, hself⟩)]
            rfl
        rw [dite_eq_right hβ, dite_eq_right hβ, dite_eq_right hself, dite_eq_right hself, dite_eq_left hrep, dite_eq_left hrep]
        rw [hre, him]
        rw [hsingle_re (.re r), hsingle_re (.im ⟨r, hself⟩)]
      · rw [dite_eq_right hβ, dite_eq_right hβ, dite_eq_right hself, dite_eq_right hself, dite_eq_right hrep, dite_eq_right hrep]
        have him :
            longCodePaperRealSplitAssemble (q := q) (R := R) k
              (fun u => z ((longCodePaperRealSingleIndexEquiv q).symm u))
              (fun _ => 0)
              ((longCodePaperRealGaussianEquiv q R) (k, .im ⟨r, hself⟩))
            =
          z (0, .im ⟨r, hself⟩) := by
            rw [longCodePaperRealSplitAssemble_apply_active (q := q) (R := R) k
              (fun u => z ((longCodePaperRealSingleIndexEquiv q).symm u)) (fun _ => 0)
              (.im ⟨r, hself⟩)]
            rfl
        rw [hre, him]
        rw [hsingle_re (.re r), hsingle_re (.im ⟨r, hself⟩)]

/-- The real-basis Gaussian factors at coordinate `k` are orthonormal over the active Gaussians:
the integral of `G_β · conj G_{β'}` is `1` if `β k = β' k` and `0` otherwise. -/
theorem integral_active_longCodePaperRealGaussianFactor_mul_conj_eq_ite
    {q R : ℕ} [NeZero q]
    (k : Fin R)
    (β β' : LongCodePoint q R) :
    ∫ ya : LongCodePaperRealCoord q → ℝ,
        longCodePaperRealGaussianFactor (q := q) (R := R) β k
          (longCodePaperRealSplitAssemble (q := q) (R := R) k ya (fun _ => 0)) *
          conj
            (longCodePaperRealGaussianFactor (q := q) (R := R) β' k
              (longCodePaperRealSplitAssemble (q := q) (R := R) k ya (fun _ => 0)))
      ∂(Measure.pi (fun _ : LongCodePaperRealCoord q => gaussianReal 0 1))
        =
      if β k = β' k then 1 else 0 := by
  let eCoord : longCodePaperRealGaussianIndex q 1 ≃
      Fin (longCodePaperRealActiveGaussianDim q) :=
    (longCodePaperRealSingleIndexEquiv q).trans (longCodePaperRealActiveGaussianEquiv q)
  let e : Fin (longCodePaperRealActiveGaussianDim q) ≃
      Fin (longCodePaperRealGaussianDim q 1) :=
    (longCodePaperRealActiveGaussianEquiv q).symm.trans
      ((longCodePaperRealSingleIndexEquiv q).symm.trans (longCodePaperRealGaussianEquiv q 1))
  let F : (Fin (longCodePaperRealGaussianDim q 1) → ℝ) → ℂ :=
    fun y =>
      longCodePaperRealGaussianFactor (q := q) (R := 1) (fun _ => β k) 0 y *
        conj (longCodePaperRealGaussianFactor (q := q) (R := 1) (fun _ => β' k) 0 y)
  let G : (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) → ℂ :=
    fun y =>
      longCodePaperRealGaussianFactor (q := q) (R := R) β k
          (longCodePaperRealSplitAssemble (q := q) (R := R) k
            (fun u => y ((longCodePaperRealActiveGaussianEquiv q) u))
            (fun _ => 0)) *
        conj
          (longCodePaperRealGaussianFactor (q := q) (R := R) β' k
            (longCodePaperRealSplitAssemble (q := q) (R := R) k
              (fun u => y ((longCodePaperRealActiveGaussianEquiv q) u))
              (fun _ => 0)))
  have hpoint :
      ∀ y : Fin (longCodePaperRealActiveGaussianDim q) → ℝ,
        G y = F (fun i => y (e.symm i)) := by
    intro y
    dsimp [G, F]
    let z : longCodePaperRealGaussianIndex q 1 → ℝ := fun s => y (eCoord s)
    rw [show
        longCodePaperRealGaussianFactor (q := q) (R := R) β k
            (longCodePaperRealSplitAssemble (q := q) (R := R) k
              (fun u => y ((longCodePaperRealActiveGaussianEquiv q) u))
              (fun _ => 0))
          =
        longCodePaperRealGaussianFactor (q := q) (R := 1) (fun _ => β k) 0
          (fun i => z ((longCodePaperRealGaussianEquiv q 1).symm i)) by
            simpa [z, eCoord] using
              (longCodePaperRealGaussianFactor_splitAssemble_eq_single
                (q := q) (R := R) k β z)]
    rw [show
        longCodePaperRealGaussianFactor (q := q) (R := R) β' k
            (longCodePaperRealSplitAssemble (q := q) (R := R) k
              (fun u => y ((longCodePaperRealActiveGaussianEquiv q) u))
              (fun _ => 0))
          =
        longCodePaperRealGaussianFactor (q := q) (R := 1) (fun _ => β' k) 0
          (fun i => z ((longCodePaperRealGaussianEquiv q 1).symm i)) by
            simpa [z, eCoord] using
              (longCodePaperRealGaussianFactor_splitAssemble_eq_single
                (q := q) (R := R) k β' z)]
    simp [z, e, eCoord]
  calc
    ∫ ya : LongCodePaperRealCoord q → ℝ,
        longCodePaperRealGaussianFactor (q := q) (R := R) β k
          (longCodePaperRealSplitAssemble (q := q) (R := R) k ya (fun _ => 0)) *
          conj
            (longCodePaperRealGaussianFactor (q := q) (R := R) β' k
              (longCodePaperRealSplitAssemble (q := q) (R := R) k ya (fun _ => 0)))
      ∂(Measure.pi (fun _ : LongCodePaperRealCoord q => gaussianReal 0 1))
      =
    Gaussian.gaussianMeanC (longCodePaperRealActiveGaussianDim q) G := by
        simpa [G, longCodePaperRealActiveVec] using
          integral_gaussianPi_active_eq_gaussianMeanC (q := q) G
    _ =
    Gaussian.gaussianMeanC (longCodePaperRealActiveGaussianDim q)
      (fun y => F (fun i => y (e.symm i))) := by
        apply gaussianMeanC_eq_of_pointwise
        intro y
        exact hpoint y
    _ =
    Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q 1) F := by
        let μa : Measure (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) :=
          Measure.pi (fun _ : Fin (longCodePaperRealActiveGaussianDim q) => gaussianReal 0 1)
        let μ1 : Measure (Fin (longCodePaperRealGaussianDim q 1) → ℝ) :=
          Measure.pi (fun _ : Fin (longCodePaperRealGaussianDim q 1) => gaussianReal 0 1)
        let em : (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) ≃ᵐ
            (Fin (longCodePaperRealGaussianDim q 1) → ℝ) :=
          MeasurableEquiv.piCongrLeft (fun _ : Fin (longCodePaperRealGaussianDim q 1) => ℝ) e
        have hmp : MeasurePreserving em μa μ1 := by
          simpa [μa, μ1, em] using
            (MeasureTheory.measurePreserving_piCongrLeft
              (μ := fun _ : Fin (longCodePaperRealGaussianDim q 1) => gaussianReal 0 1)
              (α := fun _ : Fin (longCodePaperRealGaussianDim q 1) => ℝ) e)
        have hem :
            (fun z : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
              F (fun i => z (e.symm i))) = fun z => F (em z) := by
          funext z
          congr 1
          funext i
          simp [em, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
        unfold Gaussian.gaussianMeanC
        simpa [μa, μ1, hem] using
          (hmp.integral_comp' (g := F))
    _ = if β k = β' k then 1 else 0 := by
        simpa [F] using
          (gaussianMeanC_longCodePaperRealGaussianFactor_mul_conj_eq_ite
            (q := q) (R := 1) (fun _ => β k) (fun _ => β' k) 0)

lemma integrable_longCodePaperRealGaussianFactor_mul_conj
    {q R : ℕ} [NeZero q]
    (β β' : LongCodePoint q R) (k : Fin R) :
    Integrable
      (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        longCodePaperRealGaussianFactor (q := q) (R := R) β k y *
          conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' k y))
      (Measure.pi (fun _ : Fin (longCodePaperRealGaussianDim q R) => gaussianReal 0 1)) := by
  have hmeas :
      Measurable
        (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          longCodePaperRealGaussianFactor (q := q) (R := R) β k y *
            conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' k y)) := by
    exact
      (measurable_longCodePaperRealGaussianFactor (q := q) (R := R) β k).mul
        (by
          change Measurable
            ((starRingEnd ℂ) ∘
              fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
                longCodePaperRealGaussianFactor (q := q) (R := R) β' k y)
          exact
            Complex.continuous_conj.measurable.comp
              (measurable_longCodePaperRealGaussianFactor (q := q) (R := R) β' k))
  refine Integrable.mono'
    (((integrable_longCodePaperRealChainOuterMaxDom_pow (q := q) (R := R) 2)).const_mul (4 : ℝ))
    (Measurable.aestronglyMeasurable hmeas) ?_
  filter_upwards with y
  have hβle :=
    norm_longCodePaperRealGaussianFactor_le_two_mul_outerMaxDom
      (q := q) (R := R) β k y
  have hβ'le :=
    norm_longCodePaperRealGaussianFactor_le_two_mul_outerMaxDom
      (q := q) (R := R) β' k y
  have hconj :
      ‖conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' k y)‖
        =
      ‖longCodePaperRealGaussianFactor (q := q) (R := R) β' k y‖ := by
    simp
  rw [norm_mul, hconj]
  have hdom_nonneg : 0 ≤ longCodePaperRealChainOuterMaxDom (q := q) (R := R) y := by
    exact le_trans (by norm_num) <|
      one_le_longCodePaperRealChainOuterMaxDom (q := q) (R := R) y
  have hrhs_nonneg : 0 ≤ 2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y := by
    positivity
  nlinarith [hβle, hβ'le, hdom_nonneg, hrhs_nonneg,
    norm_nonneg (longCodePaperRealGaussianFactor (q := q) (R := R) β k y),
    norm_nonneg (longCodePaperRealGaussianFactor (q := q) (R := R) β' k y)]

lemma integrable_active_longCodePaperRealGaussianFactor_mul_conj
    {q R : ℕ} [NeZero q]
    (k : Fin R)
    (β β' : LongCodePoint q R) :
    Integrable
      (fun ya : LongCodePaperRealCoord q → ℝ =>
        longCodePaperRealGaussianFactor (q := q) (R := R) β k
          (longCodePaperRealSplitAssemble (q := q) (R := R) k ya (fun _ => 0)) *
          conj
            (longCodePaperRealGaussianFactor (q := q) (R := R) β' k
              (longCodePaperRealSplitAssemble (q := q) (R := R) k ya (fun _ => 0))))
      (Measure.pi (fun _ : LongCodePaperRealCoord q => gaussianReal 0 1)) := by
  let eCoord : longCodePaperRealGaussianIndex q 1 ≃
      Fin (longCodePaperRealActiveGaussianDim q) :=
    (longCodePaperRealSingleIndexEquiv q).trans (longCodePaperRealActiveGaussianEquiv q)
  let e : Fin (longCodePaperRealActiveGaussianDim q) ≃
      Fin (longCodePaperRealGaussianDim q 1) :=
    (longCodePaperRealActiveGaussianEquiv q).symm.trans
      ((longCodePaperRealSingleIndexEquiv q).symm.trans (longCodePaperRealGaussianEquiv q 1))
  let F : (Fin (longCodePaperRealGaussianDim q 1) → ℝ) → ℂ :=
    fun y =>
      longCodePaperRealGaussianFactor (q := q) (R := 1) (fun _ => β k) 0 y *
        conj (longCodePaperRealGaussianFactor (q := q) (R := 1) (fun _ => β' k) 0 y)
  let μa : Measure (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) :=
    Measure.pi (fun _ : Fin (longCodePaperRealActiveGaussianDim q) => gaussianReal 0 1)
  let μ1 : Measure (Fin (longCodePaperRealGaussianDim q 1) → ℝ) :=
    Measure.pi (fun _ : Fin (longCodePaperRealGaussianDim q 1) => gaussianReal 0 1)
  let em : (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) ≃ᵐ
      (Fin (longCodePaperRealGaussianDim q 1) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (longCodePaperRealGaussianDim q 1) => ℝ) e
  have hmp : MeasurePreserving em μa μ1 := by
    simpa [μa, μ1, em] using
      (MeasureTheory.measurePreserving_piCongrLeft
        (μ := fun _ : Fin (longCodePaperRealGaussianDim q 1) => gaussianReal 0 1)
        (α := fun _ : Fin (longCodePaperRealGaussianDim q 1) => ℝ) e)
  have hF_int : Integrable F μ1 := by
    simpa [F] using
      integrable_longCodePaperRealGaussianFactor_mul_conj
        (q := q) (R := 1) (fun _ => β k) (fun _ => β' k) 0
  have hcomp :
      Integrable (fun y => F (fun i => y (e.symm i))) μa := by
    have hemF :
        (F ∘ em) = (fun y => F (fun i => y (e.symm i))) := by
      funext y
      dsimp [em]
      congr
      funext i
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    exact hemF ▸ (hmp.integrable_comp_of_integrable hF_int)
  have hpoint :
      (fun y : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
        longCodePaperRealGaussianFactor (q := q) (R := R) β k
            (longCodePaperRealSplitAssemble (q := q) (R := R) k
              (fun u => y ((longCodePaperRealActiveGaussianEquiv q) u))
              (fun _ => 0)) *
          conj
            (longCodePaperRealGaussianFactor (q := q) (R := R) β' k
              (longCodePaperRealSplitAssemble (q := q) (R := R) k
                (fun u => y ((longCodePaperRealActiveGaussianEquiv q) u))
                (fun _ => 0))))
        =
      (fun y => F (fun i => y (e.symm i))) := by
    funext y
    let z : longCodePaperRealGaussianIndex q 1 → ℝ := fun s => y (eCoord s)
    dsimp [F]
    rw [show
        longCodePaperRealGaussianFactor (q := q) (R := R) β k
            (longCodePaperRealSplitAssemble (q := q) (R := R) k
              (fun u => y ((longCodePaperRealActiveGaussianEquiv q) u))
              (fun _ => 0))
          =
        longCodePaperRealGaussianFactor (q := q) (R := 1) (fun _ => β k) 0
          (fun i => z ((longCodePaperRealGaussianEquiv q 1).symm i)) by
            simpa [z, eCoord] using
              (longCodePaperRealGaussianFactor_splitAssemble_eq_single
                (q := q) (R := R) k β z)]
    rw [show
        longCodePaperRealGaussianFactor (q := q) (R := R) β' k
            (longCodePaperRealSplitAssemble (q := q) (R := R) k
              (fun u => y ((longCodePaperRealActiveGaussianEquiv q) u))
              (fun _ => 0))
          =
        longCodePaperRealGaussianFactor (q := q) (R := 1) (fun _ => β' k) 0
          (fun i => z ((longCodePaperRealGaussianEquiv q 1).symm i)) by
            simpa [z, eCoord] using
              (longCodePaperRealGaussianFactor_splitAssemble_eq_single
                (q := q) (R := R) k β' z)]
    simp [z, e, eCoord]
  let μcoord : Measure (LongCodePaperRealCoord q → ℝ) :=
    Measure.pi (fun _ : LongCodePaperRealCoord q => gaussianReal 0 1)
  let emcoord : (LongCodePaperRealCoord q → ℝ) ≃ᵐ
      (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) :=
    MeasurableEquiv.piCongrLeft
      (fun _ : Fin (longCodePaperRealActiveGaussianDim q) => ℝ)
      (longCodePaperRealActiveGaussianEquiv q)
  have hmpcoord : MeasurePreserving emcoord μcoord μa := by
    simpa [μcoord, μa, emcoord] using
      (MeasureTheory.measurePreserving_piCongrLeft
        (μ := fun _ : Fin (longCodePaperRealActiveGaussianDim q) => gaussianReal 0 1)
        (α := fun _ : Fin (longCodePaperRealActiveGaussianDim q) => ℝ)
        (longCodePaperRealActiveGaussianEquiv q))
  have hemcoord :
      ((fun y => F (fun i => y (e.symm i))) ∘ emcoord)
        =
      (fun ya : LongCodePaperRealCoord q → ℝ =>
        longCodePaperRealGaussianFactor (q := q) (R := R) β k
          (longCodePaperRealSplitAssemble (q := q) (R := R) k ya (fun _ => 0)) *
          conj
            (longCodePaperRealGaussianFactor (q := q) (R := R) β' k
              (longCodePaperRealSplitAssemble (q := q) (R := R) k ya (fun _ => 0)))) := by
    funext ya
    have hpoint_ya := congrArg (fun f => f (emcoord ya)) hpoint
    calc
      ((fun y => F (fun i => y (e.symm i))) ∘ emcoord) ya
        = F (fun i => (emcoord ya) (e.symm i)) := rfl
      _ =
        (fun y : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
          longCodePaperRealGaussianFactor (q := q) (R := R) β k
              (longCodePaperRealSplitAssemble (q := q) (R := R) k
                (fun u => y ((longCodePaperRealActiveGaussianEquiv q) u))
                (fun _ => 0)) *
            conj
              (longCodePaperRealGaussianFactor (q := q) (R := R) β' k
                (longCodePaperRealSplitAssemble (q := q) (R := R) k
                  (fun u => y ((longCodePaperRealActiveGaussianEquiv q) u))
                  (fun _ => 0))))
          (emcoord ya) := by
            simpa using hpoint_ya.symm
      _ = longCodePaperRealGaussianFactor (q := q) (R := R) β k
            (longCodePaperRealSplitAssemble (q := q) (R := R) k ya (fun _ => 0)) *
          conj
            (longCodePaperRealGaussianFactor (q := q) (R := R) β' k
              (longCodePaperRealSplitAssemble (q := q) (R := R) k ya (fun _ => 0))) := by
            simp [emcoord, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  exact hemcoord ▸ (hmpcoord.integrable_comp_of_integrable hcomp)

lemma integrable_activeVec_longCodePaperRealGaussianFactor_mul_conj
    {q R : ℕ} [NeZero q]
    (k : Fin R)
    (β β' : LongCodePoint q R) :
    Integrable
      (fun y : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
        longCodePaperRealGaussianFactor (q := q) (R := R) β k
          (longCodePaperRealSplitAssemble (q := q) (R := R) k
            (fun u => y ((longCodePaperRealActiveGaussianEquiv q) u))
            (fun _ => 0)) *
          conj
            (longCodePaperRealGaussianFactor (q := q) (R := R) β' k
              (longCodePaperRealSplitAssemble (q := q) (R := R) k
                (fun u => y ((longCodePaperRealActiveGaussianEquiv q) u))
                (fun _ => 0))))
      (Measure.pi (fun _ : Fin (longCodePaperRealActiveGaussianDim q) => gaussianReal 0 1)) := by
  let eCoord : longCodePaperRealGaussianIndex q 1 ≃
      Fin (longCodePaperRealActiveGaussianDim q) :=
    (longCodePaperRealSingleIndexEquiv q).trans (longCodePaperRealActiveGaussianEquiv q)
  let e : Fin (longCodePaperRealActiveGaussianDim q) ≃
      Fin (longCodePaperRealGaussianDim q 1) :=
    (longCodePaperRealActiveGaussianEquiv q).symm.trans
      ((longCodePaperRealSingleIndexEquiv q).symm.trans (longCodePaperRealGaussianEquiv q 1))
  let F : (Fin (longCodePaperRealGaussianDim q 1) → ℝ) → ℂ :=
    fun y =>
      longCodePaperRealGaussianFactor (q := q) (R := 1) (fun _ => β k) 0 y *
        conj (longCodePaperRealGaussianFactor (q := q) (R := 1) (fun _ => β' k) 0 y)
  let μa : Measure (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) :=
    Measure.pi (fun _ : Fin (longCodePaperRealActiveGaussianDim q) => gaussianReal 0 1)
  let μ1 : Measure (Fin (longCodePaperRealGaussianDim q 1) → ℝ) :=
    Measure.pi (fun _ : Fin (longCodePaperRealGaussianDim q 1) => gaussianReal 0 1)
  let em : (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) ≃ᵐ
      (Fin (longCodePaperRealGaussianDim q 1) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (longCodePaperRealGaussianDim q 1) => ℝ) e
  have hmp : MeasurePreserving em μa μ1 := by
    simpa [μa, μ1, em] using
      (MeasureTheory.measurePreserving_piCongrLeft
        (μ := fun _ : Fin (longCodePaperRealGaussianDim q 1) => gaussianReal 0 1)
        (α := fun _ : Fin (longCodePaperRealGaussianDim q 1) => ℝ) e)
  have hF_int : Integrable F μ1 := by
    simpa [F] using
      integrable_longCodePaperRealGaussianFactor_mul_conj
        (q := q) (R := 1) (fun _ => β k) (fun _ => β' k) 0
  have hcomp :
      Integrable (fun y => F (fun i => y (e.symm i))) μa := by
    have hemF :
        (F ∘ em) = (fun y => F (fun i => y (e.symm i))) := by
      funext y
      dsimp [em]
      congr
      funext i
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    exact hemF ▸ (hmp.integrable_comp_of_integrable hF_int)
  have hpoint :
      (fun y : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
        longCodePaperRealGaussianFactor (q := q) (R := R) β k
            (longCodePaperRealSplitAssemble (q := q) (R := R) k
              (fun u => y ((longCodePaperRealActiveGaussianEquiv q) u))
              (fun _ => 0)) *
          conj
            (longCodePaperRealGaussianFactor (q := q) (R := R) β' k
              (longCodePaperRealSplitAssemble (q := q) (R := R) k
                (fun u => y ((longCodePaperRealActiveGaussianEquiv q) u))
                (fun _ => 0))))
        =
      (fun y => F (fun i => y (e.symm i))) := by
    funext y
    let z : longCodePaperRealGaussianIndex q 1 → ℝ := fun s => y (eCoord s)
    dsimp [F]
    rw [show
        longCodePaperRealGaussianFactor (q := q) (R := R) β k
            (longCodePaperRealSplitAssemble (q := q) (R := R) k
              (fun u => y ((longCodePaperRealActiveGaussianEquiv q) u))
              (fun _ => 0))
          =
        longCodePaperRealGaussianFactor (q := q) (R := 1) (fun _ => β k) 0
          (fun i => z ((longCodePaperRealGaussianEquiv q 1).symm i)) by
            simpa [z, eCoord] using
              (longCodePaperRealGaussianFactor_splitAssemble_eq_single
                (q := q) (R := R) k β z)]
    rw [show
        longCodePaperRealGaussianFactor (q := q) (R := R) β' k
            (longCodePaperRealSplitAssemble (q := q) (R := R) k
              (fun u => y ((longCodePaperRealActiveGaussianEquiv q) u))
              (fun _ => 0))
          =
        longCodePaperRealGaussianFactor (q := q) (R := 1) (fun _ => β' k) 0
          (fun i => z ((longCodePaperRealGaussianEquiv q 1).symm i)) by
            simpa [z, eCoord] using
              (longCodePaperRealGaussianFactor_splitAssemble_eq_single
                (q := q) (R := R) k β' z)]
    simp [z, e, eCoord]
  exact hpoint ▸ hcomp

theorem gaussianMeanC_eq_split_zeroActive_of_update_invariant
    {q R : ℕ} [NeZero q]
    (k : Fin R)
    (A : (Fin (longCodePaperRealGaussianDim q R) → ℝ) → ℂ)
    (hA : ∀ y : Fin (longCodePaperRealGaussianDim q R) → ℝ,
      ∀ u : LongCodePaperRealCoord q, ∀ t : ℝ,
        A (Function.update y ((longCodePaperRealGaussianEquiv q R) (k, u)) t) = A y) :
    Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R) A
      =
    ∫ yr : longCodePaperRealInactiveIndex q R k → ℝ,
        A (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)
      ∂(Measure.pi (fun _ : longCodePaperRealInactiveIndex q R k => gaussianReal 0 1)) := by
  let μa : Measure (LongCodePaperRealCoord q → ℝ) :=
    Measure.pi (fun _ : LongCodePaperRealCoord q => gaussianReal 0 1)
  let μr : Measure (longCodePaperRealInactiveIndex q R k → ℝ) :=
    Measure.pi (fun _ : longCodePaperRealInactiveIndex q R k => gaussianReal 0 1)
  let e := longCodePaperRealSplitMeasurableEquiv (q := q) (R := R) k
  have hmp :=
    longCodePaperRealSplitMeasurableEquiv_measurePreserving (q := q) (R := R) k
  calc
    Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R) A
      =
        ∫ w : (LongCodePaperRealCoord q → ℝ) ×
            (longCodePaperRealInactiveIndex q R k → ℝ),
          A (e w) ∂(μa.prod μr) := by
            unfold Gaussian.gaussianMeanC
            symm
            exact
              MeasureTheory.MeasurePreserving.integral_comp
                (h₁ := hmp) (h₂ := e.measurableEmbedding) (g := A)
    _ =
        ∫ w : (LongCodePaperRealCoord q → ℝ) ×
            (longCodePaperRealInactiveIndex q R k → ℝ),
          A (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) w.2)
            ∂(μa.prod μr) := by
              apply integral_congr_ae
              filter_upwards with w
              rcases w with ⟨ya, yr⟩
              simp [e, longCodePaperRealSplitMeasurableEquiv_apply]
              let B : (LongCodePaperRealCoord q → ℝ) → ℂ := fun za =>
                A (longCodePaperRealSplitAssemble (q := q) (R := R) k za yr)
              have hB :
                  ∀ z : LongCodePaperRealCoord q → ℝ, ∀ u : LongCodePaperRealCoord q, ∀ t : ℝ,
                    B (Function.update z u t) = B z := by
                intro z u t
                dsimp [B]
                rw [← longCodePaperRealSplitAssemble_update_active (q := q) (R := R) k z yr u t]
                exact hA _ u t
              exact eq_of_update_invariant B hB ya (fun _ => 0)
    _ =
        ∫ yr : longCodePaperRealInactiveIndex q R k → ℝ,
          A (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)
            ∂μr := by
              have hfst :=
                (MeasureTheory.integral_fun_snd
                  (μ := μa) (ν := μr)
                  (f := fun yr : longCodePaperRealInactiveIndex q R k → ℝ =>
                    A (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)))
              have hprob : μa.real Set.univ = 1 := by
                simp [μa]
              exact hfst.trans <| by
                rw [hprob]
                exact one_smul ℝ _

    _ =
        ∫ yr : longCodePaperRealInactiveIndex q R k → ℝ,
          A (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)
            ∂(Measure.pi (fun _ : longCodePaperRealInactiveIndex q R k => gaussianReal 0 1)) := by
              simp [μr]

/-- Orthogonality of the Gaussian factor at coordinate `k` against a coefficient `A` that does
not depend on the active Gaussians `y_{(k, u)}`: under an integrability hypothesis, the Gaussian
mean of `A · G_β · conj G_{β'}` is that of `A` if `β k = β' k`, and `0` otherwise. -/
theorem gaussianMean_mul_longCodePaperRealGaussianFactor_mul_conj_eq_ite_of_update_invariant
    {q R : ℕ} [NeZero q]
    (k : Fin R)
    (β β' : LongCodePoint q R)
    (A : (Fin (longCodePaperRealGaussianDim q R) → ℝ) → ℂ)
    (hA : ∀ y : Fin (longCodePaperRealGaussianDim q R) → ℝ,
      ∀ u : LongCodePaperRealCoord q, ∀ t : ℝ,
        A (Function.update y ((longCodePaperRealGaussianEquiv q R) (k, u)) t) = A y)
    (hprod_int :
      Integrable
        (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          A y *
            longCodePaperRealGaussianFactor (q := q) (R := R) β k y *
            conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' k y))
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R))) :
    Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R)
      (fun y =>
        A y *
          longCodePaperRealGaussianFactor (q := q) (R := R) β k y *
          conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' k y))
      =
    if β k = β' k then
      Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R) A
    else 0 := by
  let μa : Measure (LongCodePaperRealCoord q → ℝ) :=
    Measure.pi (fun _ : LongCodePaperRealCoord q => gaussianReal 0 1)
  let μr : Measure (longCodePaperRealInactiveIndex q R k → ℝ) :=
    Measure.pi (fun _ : longCodePaperRealInactiveIndex q R k => gaussianReal 0 1)
  let e := longCodePaperRealSplitMeasurableEquiv (q := q) (R := R) k
  let G :
      (LongCodePaperRealCoord q → ℝ) →
        (longCodePaperRealInactiveIndex q R k → ℝ) → ℂ :=
    fun ya yr =>
      A (longCodePaperRealSplitAssemble (q := q) (R := R) k ya yr) *
        longCodePaperRealGaussianFactor (q := q) (R := R) β k
          (longCodePaperRealSplitAssemble (q := q) (R := R) k ya yr) *
        conj
          (longCodePaperRealGaussianFactor (q := q) (R := R) β' k
            (longCodePaperRealSplitAssemble (q := q) (R := R) k ya yr))
  have hG_prod : Integrable (Function.uncurry G) (μa.prod μr) := by
    have hcomp :=
      (longCodePaperRealSplitMeasurableEquiv_measurePreserving
        (q := q) (R := R) k).integrable_comp_of_integrable hprod_int
    refine hcomp.congr ?_
    filter_upwards with w
    rcases w with ⟨ya, yr⟩
    simp [G, Function.comp, Function.uncurry,
      longCodePaperRealSplitMeasurableEquiv_apply]
  let H :
      (LongCodePaperRealCoord q → ℝ) →
        (longCodePaperRealInactiveIndex q R k → ℝ) → ℂ :=
    fun ya yr =>
      let y0 := longCodePaperRealSplitAssemble (q := q) (R := R) k ya (fun _ => 0)
      A (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) *
        (longCodePaperRealGaussianFactor (q := q) (R := R) β k y0 *
          conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' k y0))
  have hGH :
      Function.uncurry G = Function.uncurry H := by
    funext w
    rcases w with ⟨ya, yr⟩
    dsimp [G, H]
    have hApoint :
        A (longCodePaperRealSplitAssemble (q := q) (R := R) k ya yr)
          =
        A (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) := by
      let B : (LongCodePaperRealCoord q → ℝ) → ℂ := fun za =>
        A (longCodePaperRealSplitAssemble (q := q) (R := R) k za yr)
      have hB :
          ∀ z : LongCodePaperRealCoord q → ℝ, ∀ u : LongCodePaperRealCoord q, ∀ t : ℝ,
            B (Function.update z u t) = B z := by
        intro z u t
        dsimp [B]
        rw [← longCodePaperRealSplitAssemble_update_active (q := q) (R := R) k z yr u t]
        exact hA _ u t
      exact eq_of_update_invariant B hB ya (fun _ => 0)
    have hβ :
        longCodePaperRealGaussianFactor (q := q) (R := R) β k
            (longCodePaperRealSplitAssemble (q := q) (R := R) k ya yr)
          =
        longCodePaperRealGaussianFactor (q := q) (R := R) β k
            (longCodePaperRealSplitAssemble (q := q) (R := R) k ya (fun _ => 0)) :=
      longCodePaperRealGaussianFactor_splitAssemble_eq_zeroInactive
        (q := q) (R := R) k β ya yr
    have hβ' :
        longCodePaperRealGaussianFactor (q := q) (R := R) β' k
            (longCodePaperRealSplitAssemble (q := q) (R := R) k ya yr)
          =
        longCodePaperRealGaussianFactor (q := q) (R := R) β' k
            (longCodePaperRealSplitAssemble (q := q) (R := R) k ya (fun _ => 0)) :=
      longCodePaperRealGaussianFactor_splitAssemble_eq_zeroInactive
        (q := q) (R := R) k β' ya yr
    rw [hApoint, hβ, hβ']
    simp [mul_assoc]
  have hH_prod : Integrable (Function.uncurry H) (μa.prod μr) := by
    rw [← hGH]
    exact hG_prod
  have hsplit :
      Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R)
        (fun y =>
          A y *
            longCodePaperRealGaussianFactor (q := q) (R := R) β k y *
            conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' k y))
        =
      ∫ yr : longCodePaperRealInactiveIndex q R k → ℝ,
          ∫ ya : LongCodePaperRealCoord q → ℝ, H ya yr ∂μa ∂μr := by
    unfold Gaussian.gaussianMeanC
    let e := longCodePaperRealSplitMeasurableEquiv (q := q) (R := R) k
    have hI :
        ∫ w : (LongCodePaperRealCoord q → ℝ) ×
            (longCodePaperRealInactiveIndex q R k → ℝ),
          (fun y =>
              A y *
                longCodePaperRealGaussianFactor (q := q) (R := R) β k y *
                conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' k y)) (e w)
            ∂(μa.prod μr)
          =
        ∫ y : Fin (longCodePaperRealGaussianDim q R) → ℝ,
          A y *
            longCodePaperRealGaussianFactor (q := q) (R := R) β k y *
            conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' k y)
            ∂(Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
          exact
            MeasureTheory.MeasurePreserving.integral_comp
              (h₁ := longCodePaperRealSplitMeasurableEquiv_measurePreserving
                (q := q) (R := R) k)
              (h₂ := e.measurableEmbedding)
              (g := fun y =>
                A y *
                  longCodePaperRealGaussianFactor (q := q) (R := R) β k y *
                  conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' k y))
    have hcomp :
        (fun w : (LongCodePaperRealCoord q → ℝ) ×
            (longCodePaperRealInactiveIndex q R k → ℝ) =>
          (fun y =>
              A y *
                longCodePaperRealGaussianFactor (q := q) (R := R) β k y *
                conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' k y)) (e w))
        = Function.uncurry G := by
      funext w
      rcases w with ⟨ya, yr⟩
      simp [G, Function.uncurry, e, longCodePaperRealSplitMeasurableEquiv_apply]
    calc
      ∫ y : Fin (longCodePaperRealGaussianDim q R) → ℝ,
          A y *
            longCodePaperRealGaussianFactor (q := q) (R := R) β k y *
            conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' k y)
          ∂(Gaussian.gaussianPi (longCodePaperRealGaussianDim q R))
        =
      ∫ w : (LongCodePaperRealCoord q → ℝ) ×
          (longCodePaperRealInactiveIndex q R k → ℝ),
        Function.uncurry G w ∂(μa.prod μr) := by
          rw [← hcomp]
          exact hI.symm
      _ =
      ∫ w : (LongCodePaperRealCoord q → ℝ) ×
          (longCodePaperRealInactiveIndex q R k → ℝ),
        Function.uncurry H w ∂(μa.prod μr) := by
          rw [← hGH]
      _ =
      ∫ yr : longCodePaperRealInactiveIndex q R k → ℝ,
          ∫ ya : LongCodePaperRealCoord q → ℝ, H ya yr ∂μa ∂μr := by
          simpa [Function.uncurry] using
            (MeasureTheory.integral_prod_symm (Function.uncurry H) hH_prod)
  have hinner :
      ∀ yr : longCodePaperRealInactiveIndex q R k → ℝ,
        (∫ ya : LongCodePaperRealCoord q → ℝ, H ya yr ∂μa)
          =
        if β k = β' k then
          A (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)
        else 0 := by
    intro yr
    dsimp [H]
    let F : (LongCodePaperRealCoord q → ℝ) → ℂ := fun ya =>
      longCodePaperRealGaussianFactor (q := q) (R := R) β k
          (longCodePaperRealSplitAssemble (q := q) (R := R) k ya (fun _ => 0)) *
        conj
          (longCodePaperRealGaussianFactor (q := q) (R := R) β' k
            (longCodePaperRealSplitAssemble (q := q) (R := R) k ya (fun _ => 0)))
    calc
      ∫ ya : LongCodePaperRealCoord q → ℝ,
          A (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) * F ya ∂μa
        =
      A (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) *
        ∫ ya : LongCodePaperRealCoord q → ℝ,
            F ya
              ∂μa := by
          simpa [F, mul_assoc] using
            (MeasureTheory.integral_const_mul
              (μ := μa)
              (r := A (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr))
              (f := F))
      _ =
      if β k = β' k then
        A (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)
      else 0 := by
          by_cases hkk : β k = β' k
          · rw [integral_active_longCodePaperRealGaussianFactor_mul_conj_eq_ite]
            simp [hkk]
          · rw [integral_active_longCodePaperRealGaussianFactor_mul_conj_eq_ite]
            simp [hkk]
  by_cases hk : β k = β' k
  · rw [hsplit]
    have hinner' :
        ∀ yr : longCodePaperRealInactiveIndex q R k → ℝ,
          ∫ ya : LongCodePaperRealCoord q → ℝ, H ya yr ∂μa
            =
          A (longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) := by
      intro yr
      simpa [hk] using hinner yr
    rw [integral_congr_ae (Filter.Eventually.of_forall hinner')]
    simp [hk]
    rw [gaussianMeanC_eq_split_zeroActive_of_update_invariant (q := q) (R := R) k A hA]
  · rw [hsplit]
    have hinner' :
        ∀ yr : longCodePaperRealInactiveIndex q R k → ℝ,
          ∫ ya : LongCodePaperRealCoord q → ℝ, H ya yr ∂μa = 0 := by
      intro yr
      simpa [hk] using hinner yr
    rw [integral_congr_ae (Filter.Eventually.of_forall hinner')]
    simp [hk]

lemma measurable_longCodePaperRealChainBasisC_mixed
    {q R : ℕ} [NeZero q]
    (k : ℕ)
    (β : LongCodePoint q R)
    (x : LongCodePoint q R) :
    Measurable (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
      longCodePaperRealChainBasisC (q := q) (R := R) k β x y) := by
  convert ((Finset.measurable_prod _ fun j _ =>
    measurable_longCodePaperRealGaussianFactor (q := q) (R := R) β j).mul measurable_const) using 1 <;>
    rfl

lemma norm_longCodePaperRealChainBasisC_le_two_mul_outerMaxDom_pow
    {q R : ℕ} [NeZero q]
    (k : ℕ)
    (β : LongCodePoint q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    ‖longCodePaperRealChainBasisC (q := q) (R := R) k β x y‖
      ≤
    (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ R := by
  classical
  unfold longCodePaperRealChainBasisC
  have hfac :
      ∀ j : Fin R,
        ‖longCodePaperRealGaussianFactor (q := q) (R := R) β j y‖
          ≤
        2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y := by
    intro j
    exact norm_longCodePaperRealGaussianFactor_le_two_mul_outerMaxDom
      (q := q) (R := R) β j y
  have hdisc :
      ∀ j : Fin R,
        ‖longCodePaperDiscreteFactor (q := q) (R := R) β j x‖
          ≤
        2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y := by
    intro j
    have hone : ‖longCodePaperDiscreteFactor (q := q) (R := R) β j x‖ = 1 := by
      simp [longCodePaperDiscreteFactor]
    rw [hone]
    have hdom : 1 ≤ longCodePaperRealChainOuterMaxDom (q := q) (R := R) y := by
      exact one_le_longCodePaperRealChainOuterMaxDom (q := q) (R := R) y
    nlinarith
  have hnonneg :
      0 ≤ 2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y := by
    have hdom :
        0 ≤ longCodePaperRealChainOuterMaxDom (q := q) (R := R) y := by
      exact le_trans (by norm_num) <|
        one_le_longCodePaperRealChainOuterMaxDom (q := q) (R := R) y
    positivity
  calc
    ‖(Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k))
        (fun j => longCodePaperRealGaussianFactor (q := q) (R := R) β j y)) *
      (Finset.prod (Finset.univ.filter (fun j : Fin R => k ≤ j.1))
        (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x))‖
      =
    ‖Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k))
        (fun j => longCodePaperRealGaussianFactor (q := q) (R := R) β j y)‖ *
      ‖Finset.prod (Finset.univ.filter (fun j : Fin R => k ≤ j.1))
        (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x)‖ := by
      rw [norm_mul]
    _ ≤
    ‖Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k))
        (fun j => longCodePaperRealGaussianFactor (q := q) (R := R) β j y)‖ *
      Finset.prod (Finset.univ.filter (fun j : Fin R => k ≤ j.1))
        (fun j => ‖longCodePaperDiscreteFactor (q := q) (R := R) β j x‖) := by
      gcongr
      exact Finset.norm_prod_le _ _
    _ ≤
    ‖Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k))
        (fun j => longCodePaperRealGaussianFactor (q := q) (R := R) β j y)‖ *
      (Finset.prod (Finset.univ.filter (fun j : Fin R => k ≤ j.1))
        (fun _ => 2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y)) := by
      have hleft_nonneg :
          0 ≤
            ‖Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k))
              (fun j => longCodePaperRealGaussianFactor (q := q) (R := R) β j y)‖ := by
        exact norm_nonneg _
      refine mul_le_mul_of_nonneg_left ?_ hleft_nonneg
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hdisc j)
    _ ≤
    (Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k))
      (fun j => ‖longCodePaperRealGaussianFactor (q := q) (R := R) β j y‖)) *
      (Finset.prod (Finset.univ.filter (fun j : Fin R => k ≤ j.1))
        (fun _ => 2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y)) := by
      have hright_nonneg :
          0 ≤
            Finset.prod (Finset.univ.filter (fun j : Fin R => k ≤ j.1))
              (fun _ => 2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) := by
        positivity
      refine mul_le_mul_of_nonneg_right ?_ hright_nonneg
      exact Finset.norm_prod_le _ _
    _ ≤
    (Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k))
      (fun _ => 2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y)) *
      (Finset.prod (Finset.univ.filter (fun j : Fin R => k ≤ j.1))
        (fun _ => 2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y)) := by
      have hright_nonneg :
          0 ≤
            Finset.prod (Finset.univ.filter (fun j : Fin R => k ≤ j.1))
              (fun _ => 2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) := by
        positivity
      refine mul_le_mul_of_nonneg_right ?_ hright_nonneg
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hfac j)
    _ =
    ∏ j : Fin R, (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) := by
      have hset :
          Finset.univ.filter (fun j : Fin R => k ≤ j.1) =
            Finset.univ.filter (fun j : Fin R => ¬ j.1 < k) := by
        ext j
        simp [not_lt]
      rw [hset, ← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
        (f := fun _ : Fin R => 2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y)
        (p := fun j : Fin R => j.1 < k)]
    _ = (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ R := by
      simp

lemma integrable_longCodePaperRealChainBasisC_mul_conj
    {q R : ℕ} [NeZero q]
    (k : ℕ)
    (β β' : LongCodePoint q R)
    (x : LongCodePoint q R) :
    Integrable
      (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        longCodePaperRealChainBasisC (q := q) (R := R) k β x y *
          conj (longCodePaperRealChainBasisC (q := q) (R := R) k β' x y))
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
  have hmeas :
      Measurable
        (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          longCodePaperRealChainBasisC (q := q) (R := R) k β x y *
            conj (longCodePaperRealChainBasisC (q := q) (R := R) k β' x y)) := by
    exact
      (measurable_longCodePaperRealChainBasisC_mixed (q := q) (R := R) k β x).mul
        (by
          change Measurable
            ((starRingEnd ℂ) ∘
              fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
                longCodePaperRealChainBasisC (q := q) (R := R) k β' x y)
          exact
            Complex.continuous_conj.measurable.comp
              (measurable_longCodePaperRealChainBasisC_mixed
                (q := q) (R := R) k β' x))
  refine Integrable.mono'
    (((integrable_longCodePaperRealChainOuterMaxDom_pow
      (q := q) (R := R) (2 * R))).const_mul ((2 : ℝ) ^ (2 * R)))
    (Measurable.aestronglyMeasurable hmeas) ?_
  filter_upwards with y
  have hβ :=
    norm_longCodePaperRealChainBasisC_le_two_mul_outerMaxDom_pow
      (q := q) (R := R) k β x y
  have hβ' :=
    norm_longCodePaperRealChainBasisC_le_two_mul_outerMaxDom_pow
      (q := q) (R := R) k β' x y
  have hconj :
      ‖conj (longCodePaperRealChainBasisC (q := q) (R := R) k β' x y)‖
        =
      ‖longCodePaperRealChainBasisC (q := q) (R := R) k β' x y‖ := by
    simp
  rw [norm_mul, hconj]
  have hdom_nonneg :
      0 ≤ 2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y := by
    have hdom :
        0 ≤ longCodePaperRealChainOuterMaxDom (q := q) (R := R) y := by
      exact le_trans (by norm_num) <|
        one_le_longCodePaperRealChainOuterMaxDom (q := q) (R := R) y
    positivity
  calc
    ‖longCodePaperRealChainBasisC (q := q) (R := R) k β x y‖ *
        ‖longCodePaperRealChainBasisC (q := q) (R := R) k β' x y‖
      ≤
    (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ R *
        (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ R := by
      exact mul_le_mul hβ hβ' (norm_nonneg _) (by positivity)
    _ =
    (2 * longCodePaperRealChainOuterMaxDom (q := q) (R := R) y) ^ (2 * R) := by
      rw [← pow_add]
      ring_nf
    _ =
    ((2 : ℝ) ^ (2 * R)) *
        longCodePaperRealChainOuterMaxDom (q := q) (R := R) y ^ (2 * R) := by
      rw [mul_pow]

/-- Replacing coordinate `k` does not change the mixed inner products: the inner product of the
mixed basis functions of `β` and `β'` at step `k + 1` equals that at step `k`. -/
theorem avg_gaussianMean_longCodePaperRealChainBasisC_succ_eq
    {q R : ℕ} [NeZero q]
    (k : Fin R)
    (β β' : LongCodePoint q R) :
    Gaussian.avgC (fun x : LongCodePoint q R =>
      Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R)
        (fun y =>
          longCodePaperRealChainBasisC (q := q) (R := R) (k.1 + 1) β x y *
            conj (longCodePaperRealChainBasisC (q := q) (R := R) (k.1 + 1) β' x y)))
      =
    Gaussian.avgC (fun x : LongCodePoint q R =>
      Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R)
        (fun y =>
          longCodePaperRealChainBasisC (q := q) (R := R) k.1 β x y *
            conj (longCodePaperRealChainBasisC (q := q) (R := R) k.1 β' x y))) := by
  let A : LongCodePoint q R → (Fin (longCodePaperRealGaussianDim q R) → ℝ) → ℂ :=
    fun x y =>
      longCodePaperRealChainRestBasisC (q := q) (R := R) k β x y *
        conj (longCodePaperRealChainRestBasisC (q := q) (R := R) k β' x y)
  have hA_disc :
      ∀ x : LongCodePoint q R, ∀ a : LongCodeValue q,
        A (Function.update x k a) = A x := by
    intro x a
    funext y
    dsimp [A]
    simp [longCodePaperRealChainRestBasisC_update_discrete_active]
  have hA_gauss :
      ∀ x : LongCodePoint q R,
        ∀ y : Fin (longCodePaperRealGaussianDim q R) → ℝ,
          ∀ u : LongCodePaperRealCoord q,
            ∀ t : ℝ,
              A x (Function.update y ((longCodePaperRealGaussianEquiv q R) (k, u)) t) = A x y := by
    intro x y u t
    dsimp [A]
    simp [longCodePaperRealChainRestBasisC_update_gaussian_active]
  have hsucc_int :
      ∀ x : LongCodePoint q R,
        Integrable
          (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
            A x y *
              longCodePaperRealGaussianFactor (q := q) (R := R) β k y *
              conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' k y))
          (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
    intro x
    refine (integrable_longCodePaperRealChainBasisC_mul_conj
      (q := q) (R := R) (k := k.1 + 1) β β' x).congr ?_
    filter_upwards with y
    dsimp [A]
    rw [longCodePaperRealChainBasisC_succ_eq_rest_mul_gaussian,
      longCodePaperRealChainBasisC_succ_eq_rest_mul_gaussian]
    simp [mul_assoc, mul_left_comm, mul_comm]
  calc
    Gaussian.avgC (fun x : LongCodePoint q R =>
        Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R)
          (fun y =>
            longCodePaperRealChainBasisC (q := q) (R := R) (k.1 + 1) β x y *
              conj (longCodePaperRealChainBasisC (q := q) (R := R) (k.1 + 1) β' x y)))
      =
    Gaussian.avgC (fun x : LongCodePoint q R =>
      if β k = β' k then
        Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R) (A x)
      else 0) := by
        apply Gaussian.avgC_eq_of_const
        intro x
        rw [show
          Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R)
            (fun y =>
              longCodePaperRealChainBasisC (q := q) (R := R) (k.1 + 1) β x y *
                conj (longCodePaperRealChainBasisC (q := q) (R := R) (k.1 + 1) β' x y))
            =
          Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R)
            (fun y =>
              A x y *
                longCodePaperRealGaussianFactor (q := q) (R := R) β k y *
                conj (longCodePaperRealGaussianFactor (q := q) (R := R) β' k y)) by
            apply Gaussian.gaussianMeanC_eq_of_pointwise
            intro y
            dsimp [A]
            rw [longCodePaperRealChainBasisC_succ_eq_rest_mul_gaussian,
              longCodePaperRealChainBasisC_succ_eq_rest_mul_gaussian]
            simp [mul_assoc, mul_left_comm, mul_comm]]
        exact gaussianMean_mul_longCodePaperRealGaussianFactor_mul_conj_eq_ite_of_update_invariant
          (q := q) (R := R) k β β' (A x) (hA_gauss x) (hsucc_int x)
    _ =
    if β k = β' k then
      Gaussian.avgC (fun x : LongCodePoint q R =>
        Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R) (A x))
    else 0 := by
      by_cases hk' : β k = β' k <;> simp [hk', Gaussian.avgC]
    _ =
    Gaussian.avgC (fun x : LongCodePoint q R =>
      Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R)
        (fun y =>
          longCodePaperRealChainBasisC (q := q) (R := R) k.1 β x y *
            conj (longCodePaperRealChainBasisC (q := q) (R := R) k.1 β' x y))) := by
      symm
      calc
        Gaussian.avgC (fun x : LongCodePoint q R =>
            Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R)
              (fun y =>
                longCodePaperRealChainBasisC (q := q) (R := R) k.1 β x y *
                  conj (longCodePaperRealChainBasisC (q := q) (R := R) k.1 β' x y)))
          =
        Gaussian.avgC (fun x : LongCodePoint q R =>
          Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R)
            (fun y =>
              A x y *
                longCodePaperDiscreteFactor (q := q) (R := R) β k x *
                conj (longCodePaperDiscreteFactor (q := q) (R := R) β' k x))) := by
          apply Gaussian.avgC_eq_of_const
          intro x
          apply Gaussian.gaussianMeanC_eq_of_pointwise
          intro y
          dsimp [A]
          rw [longCodePaperRealChainBasisC_eq_rest_mul_discrete,
            longCodePaperRealChainBasisC_eq_rest_mul_discrete]
          simp [mul_assoc, mul_left_comm, mul_comm]
        _ =
        if β k = β' k then
          Gaussian.avgC (fun x : LongCodePoint q R =>
            Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R) (A x))
        else 0 := by
          exact avg_gaussianMean_mul_discreteFactor_mul_conj_eq_ite_of_update_invariant
            (q := q) (R := R) k β β' A hA_disc

/-- The mixed basis functions at any step `k ≤ R` are orthonormal: the uniform average over `x`
of the Gaussian mean of `B_k(β) · conj B_k(β')` is `1` if `β = β'` and `0` otherwise. -/
theorem avg_gaussianMean_longCodePaperRealChainBasisC_mul_conj_eq_ite
    {q R : ℕ} [NeZero q]
    (k : ℕ) (hk : k ≤ R)
    (β β' : LongCodePoint q R) :
    Gaussian.avgC (fun x : LongCodePoint q R =>
      Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R)
        (fun y =>
          longCodePaperRealChainBasisC (q := q) (R := R) k β x y *
            conj (longCodePaperRealChainBasisC (q := q) (R := R) k β' x y)))
      =
    if β = β' then 1 else 0 := by
  induction k generalizing β β' with
  | zero =>
      calc
        Gaussian.avgC (fun x : LongCodePoint q R =>
            Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R)
              (fun y =>
                longCodePaperRealChainBasisC (q := q) (R := R) 0 β x y *
                  conj (longCodePaperRealChainBasisC (q := q) (R := R) 0 β' x y)))
          =
        Gaussian.avgC (fun x : LongCodePoint q R =>
          Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R)
            (fun _y =>
              longCodeChar (q := q) β x * conj (longCodeChar (q := q) β' x))) := by
          apply Gaussian.avgC_eq_of_const
          intro x
          apply Gaussian.gaussianMeanC_eq_of_pointwise
          intro y
          simp [longCodePaperRealChainBasisC_zero_eq_longCodeChar]
        _ =
        Gaussian.avgC (fun x : LongCodePoint q R =>
          longCodeChar (q := q) β x * conj (longCodeChar (q := q) β' x)) := by
          apply Gaussian.avgC_eq_of_const
          intro x
          unfold Gaussian.gaussianMeanC
          rw [MeasureTheory.integral_const]
          have hprob :
              (Measure.pi (fun _ : Fin (longCodePaperRealGaussianDim q R) => gaussianReal 0 1)).real
                  Set.univ
                =
              1 := by
            simp
          rw [hprob]
          exact one_smul ℝ (longCodeChar (q := q) β x * conj (longCodeChar (q := q) β' x))
        _ = if β = β' then 1 else 0 := by
          simpa [Gaussian.avgC, one_smul] using
            (avg_longCodeChar_mul_conj_eq_ite (q := q) (R := R) β β')
  | succ k ih =>
      have hk' : k + 1 ≤ R := hk
      have hfin : k < R := Nat.lt_of_succ_le hk'
      let i : Fin R := ⟨k, hfin⟩
      calc
        Gaussian.avgC (fun x : LongCodePoint q R =>
            Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R)
              (fun y =>
                longCodePaperRealChainBasisC (q := q) (R := R) (k + 1) β x y *
                  conj (longCodePaperRealChainBasisC (q := q) (R := R) (k + 1) β' x y)))
          =
        Gaussian.avgC (fun x : LongCodePoint q R =>
          Gaussian.gaussianMeanC (longCodePaperRealGaussianDim q R)
            (fun y =>
              longCodePaperRealChainBasisC (q := q) (R := R) k β x y *
                conj (longCodePaperRealChainBasisC (q := q) (R := R) k β' x y))) := by
          simpa [i] using
            (avg_gaussianMean_longCodePaperRealChainBasisC_succ_eq
              (q := q) (R := R) i β β')
        _ = if β = β' then 1 else 0 := by
          exact ih (Nat.le_of_succ_le hk') β β'

end

end
end UniqueGames
