import UniqueGames.LongCodeMOO.RealChain.Ensemble.PairingAlgebra
import UniqueGames.ConstantRegime.RealChain.Basis.Tensorized

/-!
# UniqueGames.ConstantRegime.RealChain.SymmetricReconstruction

Reconstruction of a real long-code function from a negation-symmetric Fourier coefficient family.

For the corrected real-basis chain, the paper-faithful coefficient class consists of:

* supports closed under `β ↦ -β`;
* coefficient families satisfying `c (-β) = conj (c β)`.

This file packages the corresponding inverse-Fourier reconstruction and the induced chain-basis
evaluation formulas.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

def longCodeSparseBasisSumC
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (c : LongCodePoint q R → ℂ) : LongCodeComplexFunc q R :=
  fun x => Finset.sum s (fun β => c β * longCodeChar (q := q) (R := R) β x)

theorem longCodeFourierCoeff_sparseBasisSumC
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (c : LongCodePoint q R → ℂ)
    (β : LongCodePoint q R) :
    longCodeFourierCoeff (q := q) (R := R) (longCodeSparseBasisSumC (q := q) (R := R) s c) β =
      if β ∈ s then c β else 0 := by
  unfold longCodeFourierCoeff longCodeSparseBasisSumC
  have hswap :
      ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
          Finset.sum Finset.univ
            (fun x : LongCodePoint q R =>
              Finset.sum s
                (fun α =>
                  (c α * longCodeChar (q := q) (R := R) α x) *
                    Complex.conj (longCodeChar (q := q) (R := R) β x)))
        =
      ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
        Finset.sum s
          (fun α =>
            Finset.sum Finset.univ
              (fun x : LongCodePoint q R =>
                (c α * longCodeChar (q := q) (R := R) α x) *
                  Complex.conj (longCodeChar (q := q) (R := R) β x))) := by
    refine congrArg (((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) * ·) ?_
    rw [Finset.sum_comm]
  have hscale :
      ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
          Finset.sum s
            (fun α =>
              c α *
                Finset.sum Finset.univ
                  (fun x : LongCodePoint q R =>
                    longCodeChar (q := q) (R := R) α x *
                      Complex.conj (longCodeChar (q := q) (R := R) β x)))
        =
      Finset.sum s
        (fun α =>
          c α *
            (((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
              Finset.sum Finset.univ
                (fun x : LongCodePoint q R =>
                  longCodeChar (q := q) (R := R) α x *
                    Complex.conj (longCodeChar (q := q) (R := R) β x)))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro α hα
    ring
  have hsplit :
      ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
          Finset.sum Finset.univ
            (fun x : LongCodePoint q R =>
              (Finset.sum s (fun α => c α * longCodeChar (q := q) (R := R) α x)) *
                Complex.conj (longCodeChar (q := q) (R := R) β x))
        =
      ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
        Finset.sum Finset.univ
          (fun x : LongCodePoint q R =>
            Finset.sum s
              (fun α =>
                (c α * longCodeChar (q := q) (R := R) α x) *
                  Complex.conj (longCodeChar (q := q) (R := R) β x))) := by
    refine congrArg (((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) * ·) ?_
    refine Finset.sum_congr rfl ?_
    intro x hx
    rw [Finset.sum_mul]
  calc
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
        Finset.sum Finset.univ
          (fun x : LongCodePoint q R =>
            (Finset.sum s (fun α => c α * longCodeChar (q := q) (R := R) α x)) *
              Complex.conj (longCodeChar (q := q) (R := R) β x))
      =
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
      Finset.sum Finset.univ
        (fun x : LongCodePoint q R =>
          Finset.sum s
            (fun α =>
              (c α * longCodeChar (q := q) (R := R) α x) *
                Complex.conj (longCodeChar (q := q) (R := R) β x))) := by
          exact hsplit
    _ =
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
      Finset.sum s
        (fun α =>
          Finset.sum Finset.univ
            (fun x : LongCodePoint q R =>
              (c α * longCodeChar (q := q) (R := R) α x) *
                Complex.conj (longCodeChar (q := q) (R := R) β x))) := by
          exact hswap
    _ =
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
      Finset.sum s
        (fun α =>
          c α *
            Finset.sum Finset.univ
              (fun x : LongCodePoint q R =>
                longCodeChar (q := q) (R := R) α x *
                  Complex.conj (longCodeChar (q := q) (R := R) β x))) := by
          refine congrArg (((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) * ·) ?_
          refine Finset.sum_congr rfl ?_
          intro α hα
          simp_rw [mul_assoc]
          rw [Finset.mul_sum]
    _ =
    Finset.sum s
      (fun α =>
        c α *
          (((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
            Finset.sum Finset.univ
              (fun x : LongCodePoint q R =>
                longCodeChar (q := q) (R := R) α x *
                  Complex.conj (longCodeChar (q := q) (R := R) β x)))) := by
          exact hscale
  have havg (α : LongCodePoint q R) :
      (((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
          Finset.sum Finset.univ
            (fun x : LongCodePoint q R =>
              longCodeChar (q := q) (R := R) α x *
                Complex.conj (longCodeChar (q := q) (R := R) β x)))
        =
      if α = β then 1 else 0 := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (avg_longCodeChar_mul_conj_eq_ite (q := q) (R := R) α β)
  simp_rw [havg]
  by_cases hβ : β ∈ s
  · rw [Finset.sum_eq_single β]
    · simp [hβ]
    · intro α hα hαβ
      have : α ≠ β := hαβ
      simp [this]
    · simp [hβ]
  · rw [Finset.sum_eq_zero]
    · simp [hβ]
    · intro α hα
      have : α ≠ β := by
        intro hEq
        subst hEq
        exact hβ hα
      simp [this]

theorem conj_longCodeSparseBasisSumC
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q R → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (x : LongCodePoint q R) :
    Complex.conj (longCodeSparseBasisSumC (q := q) (R := R) s c x) =
      longCodeSparseBasisSumC (q := q) (R := R) s c x := by
  unfold longCodeSparseBasisSumC
  rw [Complex.conj_sum]
  refine Finset.sum_bij (fun β _ => -β) ?_ ?_ ?_ ?_
  · intro β hβ
    exact (hs β).1 hβ
  · intro β hβ β' hβ' hEq
    simpa using congrArg Neg.neg hEq
  · intro β hβ
    refine ⟨-β, (hs β).1 hβ, by simp⟩
  · intro β hβ
    calc
      Complex.conj (c β * longCodeChar (q := q) (R := R) β x)
          = Complex.conj (c β) * Complex.conj (longCodeChar (q := q) (R := R) β x) := by
              rw [Complex.conj_mul]
      _ = c (-β) * Complex.conj (longCodeChar (q := q) (R := R) β x) := by
            rw [hc]
      _ = c (-β) * longCodeChar (q := q) (R := R) (-β) x := by
            rw [longCodeChar_neg_eq_conj]

theorem longCodeSparseBasisSumC_im_eq_zero
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q R → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (x : LongCodePoint q R) :
    (longCodeSparseBasisSumC (q := q) (R := R) s c x).im = 0 := by
  have h := congrArg Complex.im
    (conj_longCodeSparseBasisSumC (q := q) (R := R) s hs c hc x)
  have h' :
      -(longCodeSparseBasisSumC (q := q) (R := R) s c x).im =
        (longCodeSparseBasisSumC (q := q) (R := R) s c x).im := by
    simpa using h
  linarith

def longCodeSparseBasisSumR
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (c : LongCodePoint q R → ℂ) : LongCodeRealFunc q R :=
  fun x => Complex.re (longCodeSparseBasisSumC (q := q) (R := R) s c x)

theorem longCodeSparseBasisSumC_eq_ofReal
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q R → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (x : LongCodePoint q R) :
    longCodeSparseBasisSumC (q := q) (R := R) s c x =
      (longCodeSparseBasisSumR (q := q) (R := R) s c x : ℂ) := by
  apply Complex.ext
  · simp [longCodeSparseBasisSumR]
  · simp [longCodeSparseBasisSumR,
      longCodeSparseBasisSumC_im_eq_zero (q := q) (R := R) s hs c hc x]

theorem longCodeFourierCoeffReal_sparseBasisSumR
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q R → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (β : LongCodePoint q R) :
    longCodeFourierCoeffReal (q := q) (R := R)
      (longCodeSparseBasisSumR (q := q) (R := R) s c) β
      =
    if β ∈ s then c β else 0 := by
  unfold longCodeFourierCoeffReal longCodeComplexify
  rw [show
      (fun x =>
        ((longCodeSparseBasisSumR (q := q) (R := R) s c x) : ℂ))
        =
      longCodeSparseBasisSumC (q := q) (R := R) s c by
        funext x
        symm
        exact longCodeSparseBasisSumC_eq_ofReal (q := q) (R := R) s hs c hc x]
  exact longCodeFourierCoeff_sparseBasisSumC (q := q) (R := R) s c β

theorem longCodePaperRealChainPolyC_eq_sparseBasisSum
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q R → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (γ : ℝ) (d : ℕ)
    (hsdeg : ∀ β ∈ s, longCodeDegree (q := q) β ≤ d)
    (k : ℕ) (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealChainPolyC (q := q) (R := R) γ d
      (longCodeSparseBasisSumR (q := q) (R := R) s c) k x y
      =
    longCodePaperRealChainBasisSumC (q := q) (R := R) s k
      (fun β => (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) * c β)) x y := by
  let h : LongCodeRealFunc q R :=
    longCodeSparseBasisSumR (q := q) (R := R) s c
  have hs_sub :
      s ⊆ Finset.univ.filter (fun β : LongCodePoint q R => longCodeDegree (q := q) β ≤ d) := by
    intro β hβ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ β, hsdeg β hβ⟩
  rw [longCodePaperRealChainPolyC_eq_sum_basis
    (q := q) (R := R) γ d h k x y]
  unfold longCodePaperRealChainBasisSumC
  calc
    Finset.sum (Finset.univ.filter (fun β : LongCodePoint q R => longCodeDegree (q := q) β ≤ d))
        (fun β =>
          (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
              longCodeFourierCoeffReal (q := q) (R := R) h β) *
            longCodePaperRealChainBasisC (q := q) (R := R) k β x y)
      =
    Finset.sum s
      (fun β =>
        (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
            longCodeFourierCoeffReal (q := q) (R := R) h β) *
          longCodePaperRealChainBasisC (q := q) (R := R) k β x y) := by
          symm
          refine Finset.sum_subset hs_sub ?_
          intro β hβf hβnot
          dsimp [h]
          rw [longCodeFourierCoeffReal_sparseBasisSumR (q := q) (R := R) s hs c hc β]
          simp [hβnot]
    _ =
    Finset.sum s
      (fun β =>
        (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) * c β) *
          longCodePaperRealChainBasisC (q := q) (R := R) k β x y) := by
          refine Finset.sum_congr rfl ?_
          intro β hβ
          dsimp [h]
          rw [longCodeFourierCoeffReal_sparseBasisSumR (q := q) (R := R) s hs c hc β]
          simp [hβ]

end

end UniqueGames.ConstantRegime
