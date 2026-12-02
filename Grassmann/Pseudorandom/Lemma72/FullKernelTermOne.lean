import Grassmann.Pseudorandom.Lemma72.Disintegration.SharedPrefixPair
import Grassmann.Pseudorandom.Lemma72.Kernel.Averaging

/-!
# The first term of equation (30) with both kernel coordinates averaged

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion*. In the shared-prefix presentation of the first term of equation (30)
(`avg_termOneFactors_eq_avg_sharedPrefixStaticPairs`), the first static assignment has kernel
coordinate `0`. The first-row coefficient depends only on the prefix and static-tail values, not
on that kernel coordinate (`termOneStaticPairWeight_firstKernel_independent`). So the first term
is also the average over a common prefix, two independent static tails and two independent kernel
coordinates (`avg_termOneFactors_eq_fullKernelStaticPairs`), and this average is the uniform
average over pairs of static assignments with the same prefix
(`fullKernelPairWeightAverage_eq_avg_fullSharedPrefixPair`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The static-pair weight `termOneStaticPairWeight` of the first term does not depend on the
kernel coordinate of its first static assignment. -/
theorem termOneStaticPairWeight_firstKernel_independent
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (values : TermOneD1PrefixTailAssignment data V)
    (firstKernel secondKernel :
      TermOneD1StaticPrefixTailKernel (V := V) data hb)
    (thirdStatic : HVertex (termOneD1StaticIndex data) V) :
    termOneStaticPairWeight data B F
        ((termOneD1StaticPrefixTailKernelEquiv data hb).symm
          (values, firstKernel))
        thirdStatic =
      termOneStaticPairWeight data B F
        ((termOneD1StaticPrefixTailKernelEquiv data hb).symm
          (values, secondKernel))
        thirdStatic := by
  unfold termOneStaticPairWeight
  apply Finset.sum_congr rfl
  intro shared _
  apply congrArg₂ (· * ·)
  · apply Finset.sum_congr rfl
    intro left _
    apply congrArg (· ^ 2)
    rw [termOneD1FixedStaticRolePrefixCoeff_kernelEquiv_symm
      data hb B F values.1 values.2 firstKernel (shared, left)]
    rw [termOneD1FixedStaticRolePrefixCoeff_kernelEquiv_symm
      data hb B F values.1 values.2 secondKernel (shared, left)]
  · rfl

/-- For `e : S ≃ (P × T) × K` (prefix, tail, kernel coordinate), the average of `weight x y` over
pairs `x, y` with a common uniform prefix and independent uniform tails and kernel coordinates. -/
@[irreducible]
noncomputable def fullKernelPairWeightAverage
    {S P T K : Type*}
    [Fintype P] [Fintype T] [Fintype K]
    (e : S ≃ (P × T) × K) (weight : S → S → ℝ) : ℝ :=
  Probability.avg (fun pref : P =>
    Probability.avg (fun firstTail : T =>
      Probability.avg (fun thirdTail : T =>
        Probability.avg (fun thirdKernel : K =>
          Probability.avg (fun firstKernel : K =>
            weight
              (e.symm ((pref, firstTail), firstKernel))
              (e.symm ((pref, thirdTail), thirdKernel)))))))

/-- If `weight x y` does not depend on the kernel coordinate of `x`, then its average over pairs
`(x, y)` such that `x` has kernel coordinate `0` and `x, y` have the same prefix equals
`fullKernelPairWeightAverage e weight`. -/
theorem avg_sharedPrefixPairWeight_eq_fullKernel
    {S P T K : Type*}
    [Fintype S] [Fintype P] [Fintype T] [Fintype K]
    [DecidableEq P] [DecidableEq K]
    [Nonempty P] [Nonempty T] [Nonempty K] [Zero K]
    (e : S ≃ (P × T) × K)
    [pairFintype : Fintype { pair : S × S //
      (e pair.1).2 = 0 ∧ (e pair.1).1.1 = (e pair.2).1.1 }]
    (weight : S → S → ℝ)
    (hweight : ∀ values : P × T, ∀ firstKernel : K, ∀ thirdStatic : S,
      weight (e.symm (values, firstKernel)) thirdStatic =
        weight (e.symm (values, 0)) thirdStatic) :
    Probability.avg (fun pair : { pair : S × S //
        (e pair.1).2 = 0 ∧ (e pair.1).1.1 = (e pair.2).1.1 } =>
      weight pair.1.1 pair.1.2) =
      fullKernelPairWeightAverage e weight := by
  let pairEquiv := sharedPrefixPairEquiv e
  calc
    Probability.avg (fun pair : { pair : S × S //
        (e pair.1).2 = 0 ∧ (e pair.1).1.1 = (e pair.2).1.1 } =>
      weight pair.1.1 pair.1.2) =
        Probability.avg (fun x : ((P × T) × T) × K =>
          weight (pairEquiv x).1.1 (pairEquiv x).1.2) := by
      exact (avg_comp_equiv pairEquiv _).symm
    _ = Probability.avg (fun x : ((P × T) × T) × K =>
        weight (e.symm (x.1.1, 0))
          (e.symm ((x.1.1.1, x.1.2), x.2))) := by
      apply Probability.avg_eq_of_const
      intro x
      simp [pairEquiv]
    _ = Probability.avg (fun first : (P × T) × T =>
        Probability.avg (fun kernel : K =>
          weight (e.symm (first.1, 0))
            (e.symm ((first.1.1, first.2), kernel)))) := by
      exact Probability.avg_prod_eq_avg_avg
        (f := fun (first : (P × T) × T) (kernel : K) =>
          weight (e.symm (first.1, 0))
            (e.symm ((first.1.1, first.2), kernel)))
    _ = Probability.avg (fun first : P × T =>
        Probability.avg (fun thirdTail : T =>
          Probability.avg (fun kernel : K =>
            weight (e.symm (first, 0))
              (e.symm ((first.1, thirdTail), kernel))))) := by
      exact Probability.avg_prod_eq_avg_avg
        (f := fun (first : P × T) (thirdTail : T) =>
          Probability.avg (fun kernel : K =>
            weight (e.symm (first, 0))
              (e.symm ((first.1, thirdTail), kernel))))
    _ = Probability.avg (fun pref : P =>
        Probability.avg (fun firstTail : T =>
          Probability.avg (fun thirdTail : T =>
            Probability.avg (fun thirdKernel : K =>
              weight (e.symm ((pref, firstTail), 0))
                (e.symm ((pref, thirdTail), thirdKernel)))))) := by
      exact Probability.avg_prod_eq_avg_avg
        (f := fun (pref : P) (firstTail : T) =>
          Probability.avg (fun thirdTail : T =>
            Probability.avg (fun kernel : K =>
              weight (e.symm ((pref, firstTail), 0))
                (e.symm ((pref, thirdTail), kernel)))))
    _ = fullKernelPairWeightAverage e weight := by
      unfold fullKernelPairWeightAverage
      apply congrArg Probability.avg
      funext pref
      apply congrArg Probability.avg
      funext firstTail
      apply congrArg Probability.avg
      funext thirdTail
      apply congrArg Probability.avg
      funext thirdKernel
      calc
        weight (e.symm ((pref, firstTail), 0))
              (e.symm ((pref, thirdTail), thirdKernel)) =
            Probability.avg (fun _ : K =>
              weight (e.symm ((pref, firstTail), 0))
                (e.symm ((pref, thirdTail), thirdKernel))) := by
          rw [Probability.avg_const]
        _ = _ := by
          apply Probability.avg_eq_of_const
          intro firstKernel
          exact (hweight (pref, firstTail) firstKernel
            (e.symm ((pref, thirdTail), thirdKernel))).symm

/-- `fullKernelPairWeightAverage e weight` is the uniform average of `weight` over
`FullSharedPrefixPair e`, the pairs whose two prefixes agree. -/
theorem fullKernelPairWeightAverage_eq_avg_fullSharedPrefixPair
    {S P T K : Type*}
    [Fintype S] [Fintype P] [Fintype T] [Fintype K]
    [Nonempty P] [Nonempty T] [Nonempty K]
    [DecidableEq P]
    (e : S ≃ (P × T) × K)
    [pairFintype : Fintype (FullSharedPrefixPair e)]
    (weight : S → S → ℝ) :
    fullKernelPairWeightAverage e weight =
      Probability.avg (fun pair : FullSharedPrefixPair e =>
        weight pair.1.1 pair.1.2) := by
  let pairEquiv := fullSharedPrefixPairEquiv e
  unfold fullKernelPairWeightAverage
  rw [← Probability.avg_prod_eq_avg_avg]
  rw [← Probability.avg_prod_eq_avg_avg]
  rw [← Probability.avg_prod_eq_avg_avg]
  rw [← Probability.avg_prod_eq_avg_avg]
  calc
    _ = Probability.avg (fun x : ((((P × T) × T) × K) × K) =>
        weight
          (e.symm (x.1.1.1, x.2))
          (e.symm ((x.1.1.1.1, x.1.1.2), x.1.2))) := by
      apply Probability.avg_eq_of_const
      intro x
      rfl
    _ = Probability.avg (fun x : ((((P × T) × T) × K) × K) =>
        weight (pairEquiv x).1.1 (pairEquiv x).1.2) := by
      apply Probability.avg_eq_of_const
      intro x
      rfl
    _ = _ := avg_comp_equiv pairEquiv
      (fun pair : FullSharedPrefixPair e =>
        weight pair.1.1 pair.1.2)

/-- The first term of equation (30), the prefix average of the sum over shared frequencies of the
product of the first-row and third-row factors, equals `fullKernelPairWeightAverage` of the
static-pair weight: an average over a common prefix, two independent static tails and two
independent kernel coordinates. -/
theorem avg_termOneFactors_eq_fullKernelStaticPairs
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    Probability.avg
        (fun pref : HVertex (Fin (termOneD1PrefixLength data)) V =>
          ∑ shared :
              Eq29.ClearedFrequency.TermOneShared V
                data.HN.carriers.sigma1 data.HN.carriers.sigma2
                data.HN.carriers.d0Right,
            termOneD1PrefixFirstFactor data B F pref shared *
              termOneD1M3PaperFixedStaticSharedFrequencyMass
                data hb B F pref shared) =
      fullKernelPairWeightAverage
        (termOneD1StaticPrefixTailKernelEquiv (V := V) data hb)
        (termOneStaticPairWeight data B F) := by
  rw [avg_termOneFactors_eq_avg_sharedPrefixStaticPairs
    data hb B F]
  let e := termOneD1StaticPrefixTailKernelEquiv (V := V) data hb
  let pairFintype : Fintype { pair : HVertex (termOneD1StaticIndex data) V ×
      HVertex (termOneD1StaticIndex data) V //
      (e pair.1).2 = 0 ∧ (e pair.1).1.1 = (e pair.2).1.1 } := Fintype.ofFinite _
  change
    @Probability.avg _ pairFintype (fun pair : { pair :
        HVertex (termOneD1StaticIndex data) V ×
          HVertex (termOneD1StaticIndex data) V //
        (e pair.1).2 = 0 ∧ (e pair.1).1.1 = (e pair.2).1.1 } =>
      termOneStaticPairWeight data B F pair.1.1 pair.1.2) =
        fullKernelPairWeightAverage e (termOneStaticPairWeight data B F)
  exact avg_sharedPrefixPairWeight_eq_fullKernel (pairFintype := pairFintype)
    e (termOneStaticPairWeight data B F) (by
      intro values firstKernel thirdStatic
      exact termOneStaticPairWeight_firstKernel_independent
        data hb B F values firstKernel 0 thirdStatic)

end Grassmann.Pseudorandom
