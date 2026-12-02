import UniqueGames.ConstantRegime.Coordinates.Direct.TailCoeffCubicReduction
import UniqueGames.ConstantRegime.Coordinates.GaussianTailReduction
import UniqueGames.ConstantRegime.Coordinates.TailBasis.Orthogonality
import Gaussian.Measure.MeanComplex

/-!
# UniqueGames.ConstantRegime.Coordinates.TailBasis.Parseval

Parseval identities for finite paper-coordinate tail-basis sums.
-/

namespace UniqueGames.ConstantRegime

open Gaussian
open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate

noncomputable section

lemma avgC_equiv
    {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β)
    (f : β → ℂ) :
    avgC (fun a => f (e a)) = avgC f := by
  unfold avgC
  rw [Fintype.sum_equiv e (fun a => f (e a)) f]
  · simp [Fintype.card_congr e]
  · intro a
    rfl

lemma avgC_const
    {α : Type*} [Fintype α] [Nonempty α]
    (c : ℂ) :
    avgC (fun _ : α => c) = c := by
  unfold avgC
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  field_simp [Fintype.card_ne_zero]

lemma avgC_finset_sum
    {α β : Type*} [Fintype α]
    (s : Finset β)
    (f : β → α → ℂ) :
    avgC (fun a => Finset.sum s (fun b => f b a)) = Finset.sum s (fun b => avgC (f b)) := by
  classical
  unfold avgC
  simp_rw [div_eq_mul_inv]
  calc
    (∑ i, Finset.sum s (fun b => f b i)) * (↑(Fintype.card α) : ℂ)⁻¹
        =
      (Finset.sum s (fun b => ∑ i, f b i)) * (↑(Fintype.card α) : ℂ)⁻¹ := by
          rw [Finset.sum_comm]
    _ =
      Finset.sum s (fun b => (∑ i, f b i) * (↑(Fintype.card α) : ℂ)⁻¹) := by
          rw [Finset.sum_mul]

theorem avgC_longCodePointTail_eq
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (F : LongCodePoint q R → ℂ) :
    avgC (fun x : LongCodePoint q (R + 1) => F (longCodePointTail (q := q) k x))
      =
    avgC F := by
  calc
    avgC (fun x : LongCodePoint q (R + 1) => F (longCodePointTail (q := q) k x))
      =
    avgC (fun p : LongCodeValue q × LongCodePoint q R => F p.2) := by
        simpa [longCodePointSplitEquiv] using
          (avgC_equiv
            (e := (longCodePointSplitEquiv (q := q) (R := R) k).symm)
            (f := fun p : LongCodeValue q × LongCodePoint q R => F p.2))
    _ =
    avgC (fun p : LongCodePoint q R × LongCodeValue q => F p.1) := by
        simpa using
          (avgC_equiv
            (e := Equiv.prodComm (LongCodeValue q) (LongCodePoint q R))
            (f := fun p : LongCodePoint q R × LongCodeValue q => F p.1))
    _ =
    avgC (fun β : LongCodePoint q R => avgC (fun _ : LongCodeValue q => F β)) := by
        simpa using
          (avg_avg_eq_avg_prod_complex
            (f := fun β : LongCodePoint q R => fun _ : LongCodeValue q => F β)).symm
    _ = avgC F := by
        apply avgC_eq_of_const
        intro β
        simpa using avgC_const (α := LongCodeValue q) (c := F β)

def longCodePaperCoordinateTailBasisFiniteSumC
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q (R + 1))
    (z : Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) : ℂ :=
  Finset.sum s fun β =>
    c β *
      longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β
        (longCodePointTail (q := q) k x)
        (longCodePaperGaussianTail (q := q) (R := R) k z)

theorem integrable_longCodePaperCoordinateTailBasisLift_mul_conj
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (β β' : LongCodePoint q R)
    (x : LongCodePoint q (R + 1)) :
    Integrable
      (fun z : Fin (longCodePaperGaussianDim q (R + 1)) → ℝ =>
        longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β'
            (longCodePointTail (q := q) k x)
            (longCodePaperGaussianTail (q := q) (R := R) k z) *
          conj
            (longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β
              (longCodePointTail (q := q) k x)
              (longCodePaperGaussianTail (q := q) (R := R) k z)))
      (Gaussian.gaussianPi (longCodePaperGaussianDim q (R + 1))) := by
  let F : (Fin (longCodePaperGaussianDim q R) → ℝ) → ℂ := fun z =>
    longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β'
        (longCodePointTail (q := q) k x) z *
      conj
        (longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β
          (longCodePointTail (q := q) k x) z)
  have hF_int :
      Integrable F (Gaussian.gaussianPi (longCodePaperGaussianDim q R)) := by
    simpa [F] using
      integrable_longCodePaperCoordinateTailBasisC_mul_conj
        (q := q) (R := R) k.1 β β' (longCodePointTail (q := q) k x)
  refine (integrable_longCodePaperGaussianTail_of_integrable
    (q := q) (R := R) k (F := F) hF_int).congr ?_
  filter_upwards with z
  simp [F]

theorem gaussianMeanC_longCodePaperCoordinateTailBasisLift_mul_conj_eq
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (β β' : LongCodePoint q R)
    (x : LongCodePoint q (R + 1)) :
    gaussianMeanC (longCodePaperGaussianDim q (R + 1))
      (fun z =>
        longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β'
            (longCodePointTail (q := q) k x)
            (longCodePaperGaussianTail (q := q) (R := R) k z) *
          conj
            (longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β
              (longCodePointTail (q := q) k x)
              (longCodePaperGaussianTail (q := q) (R := R) k z)))
      =
    gaussianMeanC (longCodePaperGaussianDim q R)
      (fun z =>
        longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β'
            (longCodePointTail (q := q) k x) z *
          conj
            (longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β
              (longCodePointTail (q := q) k x) z)) := by
  let F : (Fin (longCodePaperGaussianDim q R) → ℝ) → ℂ := fun z =>
    longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β'
        (longCodePointTail (q := q) k x) z *
      conj
        (longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β
          (longCodePointTail (q := q) k x) z)
  have hF_int :
      Integrable F (Gaussian.gaussianPi (longCodePaperGaussianDim q R)) := by
    simpa [F] using
      integrable_longCodePaperCoordinateTailBasisC_mul_conj
        (q := q) (R := R) k.1 β β' (longCodePointTail (q := q) k x)
  simpa [F] using
    gaussianMeanC_longCodePaperGaussianTail_eq_of_integrable
      (q := q) (R := R) k (F := F) hF_int

theorem avg_gaussianMean_longCodePaperCoordinateTailBasisLift_mul_conj_eq_ite
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (β β' : LongCodePoint q R) :
    avgC (fun x : LongCodePoint q (R + 1) =>
      gaussianMeanC (longCodePaperGaussianDim q (R + 1))
        (fun z =>
          longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β'
              (longCodePointTail (q := q) k x)
              (longCodePaperGaussianTail (q := q) (R := R) k z) *
            conj
              (longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β
                (longCodePointTail (q := q) k x)
                (longCodePaperGaussianTail (q := q) (R := R) k z))))
      =
    if β' = β then 1 else 0 := by
  calc
    avgC (fun x : LongCodePoint q (R + 1) =>
        gaussianMeanC (longCodePaperGaussianDim q (R + 1))
          (fun z =>
            longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β'
                (longCodePointTail (q := q) k x)
                (longCodePaperGaussianTail (q := q) (R := R) k z) *
              conj
                (longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β
                  (longCodePointTail (q := q) k x)
                  (longCodePaperGaussianTail (q := q) (R := R) k z))))
      =
    avgC (fun x : LongCodePoint q (R + 1) =>
      gaussianMeanC (longCodePaperGaussianDim q R)
        (fun z =>
          longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β'
              (longCodePointTail (q := q) k x) z *
            conj
              (longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β
                (longCodePointTail (q := q) k x) z))) := by
        apply avgC_eq_of_const
        intro x
        exact gaussianMeanC_longCodePaperCoordinateTailBasisLift_mul_conj_eq
          (q := q) (R := R) k β β' x
    _ =
    avgC (fun xt : LongCodePoint q R =>
      gaussianMeanC (longCodePaperGaussianDim q R)
        (fun z =>
          longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β' xt z *
            conj (longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β xt z))) := by
        exact avgC_longCodePointTail_eq (q := q) (R := R) k
          (fun xt =>
            gaussianMeanC (longCodePaperGaussianDim q R)
              (fun z =>
                longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β' xt z *
                  conj (longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β xt z)))
    _ = if β' = β then 1 else 0 := by
        simpa using
          avg_gaussianMean_longCodePaperCoordinateTailBasisC_mul_conj_eq_ite
            (q := q) (R := R) k.1 β β'

theorem avg_gaussianMean_normSq_longCodePaperCoordinateTailBasisFiniteSumC_eq_sum_normSq
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ) :
    Probability.avg (fun x : LongCodePoint q (R + 1) =>
      Gaussian.gaussianMean (longCodePaperGaussianDim q (R + 1))
        (fun z =>
          Complex.normSq
            (longCodePaperCoordinateTailBasisFiniteSumC (q := q) (R := R) s k c x z)))
      =
    Finset.sum s (fun β => Complex.normSq (c β)) := by
  let B : LongCodePoint q (R + 1) → LongCodePoint q R →
      (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) → ℂ :=
    fun x β z =>
      longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β
        (longCodePointTail (q := q) k x)
        (longCodePaperGaussianTail (q := q) (R := R) k z)
  have hnorm :
      avgC (fun x : LongCodePoint q (R + 1) =>
        gaussianMeanC (longCodePaperGaussianDim q (R + 1))
          (fun z =>
            (Complex.normSq
              (Finset.sum s (fun β => c β * B x β z)) : ℂ)))
        =
      Finset.sum s (fun β =>
        Finset.sum s (fun β' =>
          conj (c β) * c β' *
            avgC (fun x : LongCodePoint q (R + 1) =>
              gaussianMeanC (longCodePaperGaussianDim q (R + 1))
                (fun z => B x β' z * conj (B x β z))))) := by
    have hexpand :
        ∀ x : LongCodePoint q (R + 1),
          gaussianMeanC (longCodePaperGaussianDim q (R + 1))
            (fun z =>
              (Complex.normSq
                (Finset.sum s (fun β => c β * B x β z) : ℂ)))
            =
          Finset.sum s (fun β =>
            Finset.sum s (fun β' =>
              conj (c β) * c β' *
                gaussianMeanC (longCodePaperGaussianDim q (R + 1))
                  (fun z => B x β' z * conj (B x β z)))) := by
      intro x
      have hpoint :
          ∀ z,
            (Complex.normSq (Finset.sum s (fun β => c β * B x β z)) : ℂ)
              =
            Finset.sum s (fun β =>
              Finset.sum s (fun β' =>
                conj (c β) * c β' * (B x β' z * conj (B x β z)))) := by
        intro z
        rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro β hβ
        rw [map_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro β' hβ'
        ring_nf
      rw [gaussianMeanC_eq_of_pointwise hpoint]
      unfold gaussianMeanC
      rw [MeasureTheory.integral_finsetSum]
      · refine Finset.sum_congr rfl ?_
        intro β hβ
        rw [MeasureTheory.integral_finsetSum]
        · refine Finset.sum_congr rfl ?_
          intro β' hβ'
          simpa [mul_assoc] using
            (MeasureTheory.integral_const_mul
              (r := conj (c β) * c β')
              (f := fun z => B x β' z * conj (B x β z)))
        · intro β' hβ'
          exact
            (integrable_longCodePaperCoordinateTailBasisLift_mul_conj
              (q := q) (R := R) k β β' x).const_mul
              (conj (c β) * c β')
      · intro β hβ
        refine MeasureTheory.integrable_finsetSum _ ?_
        intro β' hβ'
        exact
          (integrable_longCodePaperCoordinateTailBasisLift_mul_conj
            (q := q) (R := R) k β β' x).const_mul
            (conj (c β) * c β')
    calc
      avgC (fun x : LongCodePoint q (R + 1) =>
          gaussianMeanC (longCodePaperGaussianDim q (R + 1))
            (fun z =>
              (Complex.normSq
                (Finset.sum s (fun β => c β * B x β z)) : ℂ)))
        =
      avgC (fun x : LongCodePoint q (R + 1) =>
        Finset.sum s (fun β =>
          Finset.sum s (fun β' =>
            conj (c β) * c β' *
              gaussianMeanC (longCodePaperGaussianDim q (R + 1))
                (fun z => B x β' z * conj (B x β z))))) := by
          exact avgC_eq_of_const hexpand
      _ =
      Finset.sum s (fun β =>
        Finset.sum s (fun β' =>
          conj (c β) * c β' *
            avgC (fun x : LongCodePoint q (R + 1) =>
              gaussianMeanC (longCodePaperGaussianDim q (R + 1))
                (fun z => B x β' z * conj (B x β z))))) := by
        rw [avgC_finset_sum]
        refine Finset.sum_congr rfl ?_
        intro β hβ
        rw [avgC_finset_sum]
        refine Finset.sum_congr rfl ?_
        intro β' hβ'
        simpa [mul_assoc] using
          (avgC_mul_left
            (conj (c β) * c β')
            (fun x : LongCodePoint q (R + 1) =>
              gaussianMeanC (longCodePaperGaussianDim q (R + 1))
                (fun z => B x β' z * conj (B x β z))))
  have hcomplex :
      avgC (fun x : LongCodePoint q (R + 1) =>
        gaussianMeanC (longCodePaperGaussianDim q (R + 1))
          (fun z =>
            (Complex.normSq
              (longCodePaperCoordinateTailBasisFiniteSumC (q := q) (R := R) s k c x z) : ℂ)))
        =
      ↑(Finset.sum s (fun β => Complex.normSq (c β))) := by
    calc
      avgC (fun x : LongCodePoint q (R + 1) =>
          gaussianMeanC (longCodePaperGaussianDim q (R + 1))
            (fun z =>
              (Complex.normSq
                (longCodePaperCoordinateTailBasisFiniteSumC (q := q) (R := R) s k c x z) : ℂ)))
        =
      Finset.sum s (fun β =>
        Finset.sum s (fun β' =>
          conj (c β) * c β' *
            avgC (fun x : LongCodePoint q (R + 1) =>
              gaussianMeanC (longCodePaperGaussianDim q (R + 1))
                (fun z => B x β' z * conj (B x β z))))) := by
          exact hnorm
      _ =
      Finset.sum s (fun β =>
        Finset.sum s (fun β' =>
          conj (c β) * c β' * (if β' = β then 1 else 0 : ℂ))) := by
            refine Finset.sum_congr rfl ?_
            intro β hβ
            refine Finset.sum_congr rfl ?_
            intro β' hβ'
            apply congrArg (fun z : ℂ => conj (c β) * c β' * z)
            exact
              avg_gaussianMean_longCodePaperCoordinateTailBasisLift_mul_conj_eq_ite
                (q := q) (R := R) k β β'
      _ = Finset.sum s (fun β => ((Complex.normSq (c β) : ℝ) : ℂ)) := by
            refine Finset.sum_congr rfl ?_
            intro β hβ
            rw [Finset.sum_eq_single β]
            · simp [Complex.normSq_eq_conj_mul_self]
            · intro β' hβ' hneq
              simp [hneq]
            · intro hβnot
              exact (hβnot hβ).elim
      _ = ↑(Finset.sum s (fun β => Complex.normSq (c β))) := by
            simp
  let G : LongCodePoint q (R + 1) → ℝ := fun x =>
    Gaussian.gaussianMean (longCodePaperGaussianDim q (R + 1))
      (fun z =>
        Complex.normSq
          (longCodePaperCoordinateTailBasisFiniteSumC
            (q := q) (R := R) s k c x z))
  have hcast :
      ((Probability.avg G : ℝ) : ℂ)
        =
      avgC (fun x : LongCodePoint q (R + 1) =>
        gaussianMeanC (longCodePaperGaussianDim q (R + 1))
          (fun z =>
            (Complex.normSq
              (longCodePaperCoordinateTailBasisFiniteSumC
                (q := q) (R := R) s k c x z) : ℂ))) := by
    unfold G avgC Probability.avg
    simp [gaussianMeanC_ofReal, div_eq_mul_inv, mul_comm]
  exact Complex.ofReal_injective <| by
    simpa [G, hcast] using hcomplex

theorem avg_gaussianMean_normSq_longCodePaperCoordinateTailBasisSumC_eq_sum_normSq
    {q R : ℕ} [NeZero q]
    (d : ℕ)
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ) :
    Probability.avg (fun x : LongCodePoint q (R + 1) =>
      Gaussian.gaussianMean (longCodePaperGaussianDim q (R + 1))
        (fun z =>
          Complex.normSq
            (longCodePaperCoordinateTailBasisSumC (q := q) (R := R) d k c x z)))
      =
    ∑ β : LongCodePoint q R,
      if longCodeDegree (q := q) β < d then Complex.normSq (c β) else 0 := by
  let s : Finset (LongCodePoint q R) :=
    Finset.univ.filter (fun β : LongCodePoint q R => longCodeDegree (q := q) β < d)
  have hsum :
      ∀ x z,
        longCodePaperCoordinateTailBasisSumC (q := q) (R := R) d k c x z
          =
        longCodePaperCoordinateTailBasisFiniteSumC (q := q) (R := R) s k c x z := by
    intro x z
    unfold longCodePaperCoordinateTailBasisSumC s
    rw [show
      Finset.sum Finset.univ (fun β : LongCodePoint q R =>
        if longCodeDegree (q := q) β < d then
          c β *
            longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β
              (longCodePointTail (q := q) k x)
              (longCodePaperGaussianTail (q := q) (R := R) k z)
        else
          0)
      =
      longCodePaperCoordinateTailBasisFiniteSumC
        (q := q) (R := R)
        (Finset.univ.filter (fun β : LongCodePoint q R => longCodeDegree (q := q) β < d))
        k c x z by
      simp [longCodePaperCoordinateTailBasisFiniteSumC, Finset.sum_filter]]
  calc
    Probability.avg (fun x : LongCodePoint q (R + 1) =>
        Gaussian.gaussianMean (longCodePaperGaussianDim q (R + 1))
          (fun z =>
            Complex.normSq
              (longCodePaperCoordinateTailBasisSumC (q := q) (R := R) d k c x z)))
      =
    Probability.avg (fun x : LongCodePoint q (R + 1) =>
      Gaussian.gaussianMean (longCodePaperGaussianDim q (R + 1))
        (fun z =>
          Complex.normSq
            (longCodePaperCoordinateTailBasisFiniteSumC (q := q) (R := R) s k c x z))) := by
        apply avg_congr
        intro x
        apply Gaussian.gaussianMean_eq_of_pointwise
        intro z
        rw [hsum x z]
    _ = Finset.sum s (fun β => Complex.normSq (c β)) := by
        exact avg_gaussianMean_normSq_longCodePaperCoordinateTailBasisFiniteSumC_eq_sum_normSq
          (q := q) (R := R) s k c
    _ = Finset.sum Finset.univ
      (fun β : LongCodePoint q R =>
        if longCodeDegree (q := q) β < d then Complex.normSq (c β) else 0) := by
        simp [s, Finset.sum_filter]

end

end UniqueGames.ConstantRegime
