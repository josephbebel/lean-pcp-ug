import Grassmann.Pseudorandom.Lemma72.Disintegration.SharedPrefixFubini
import Grassmann.Pseudorandom.Average.Bookkeeping

/-!
# Averaging over the kernel coordinate of the first assignment

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion*. Assignments are written through an equivalence `e : S ≃ (P × T) × K`
as a prefix, a tail and a kernel coordinate. If a function `first` of the first assignment does
not depend on its kernel coordinate, then the average of `first x * third y` over pairs `(x, y)`
with a common prefix and `x` of kernel coordinate `0` equals the average over a common prefix and
independent tails and kernel coordinates (`avg_sharedPrefixPair_eq_fullKernel` and its variants
with a guard factor). That average is in turn the uniform average over pairs with equal prefixes,
`FullSharedPrefixPair` (`fullKernelPairAverage_eq_avg_fullSharedPrefixPair`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

/-- If `first` does not depend on the kernel coordinate, then the average of
`first x * third y` over pairs `(x, y)` with `x` of kernel coordinate `0` and the same prefix as
`y` equals the average over a common prefix, two independent tails and two independent kernel
coordinates. -/
theorem avg_sharedPrefixPair_eq_fullKernel
    {S P T K : Type*}
    [Fintype S] [Fintype P] [Fintype T] [Fintype K]
    [DecidableEq P] [DecidableEq K]
    [Nonempty P] [Nonempty T] [Nonempty K] [Zero K]
    (e : S ≃ (P × T) × K)
    (first third : S → ℝ)
    (hfirst : ∀ values : P × T, ∀ kernel : K,
      first (e.symm (values, kernel)) = first (e.symm (values, 0))) :
    Probability.avg
        (fun pair : { pair : S × S //
            (e pair.1).2 = 0 ∧ (e pair.1).1.1 = (e pair.2).1.1 } =>
          first pair.1.1 * third pair.1.2) =
      Probability.avg (fun pref : P =>
        Probability.avg (fun firstTail : T =>
          Probability.avg (fun thirdTail : T =>
            Probability.avg (fun thirdKernel : K =>
              Probability.avg (fun firstKernel : K =>
                first (e.symm ((pref, firstTail), firstKernel)) *
                  third (e.symm ((pref, thirdTail), thirdKernel))))))) := by
  rw [avg_sharedPrefixPair_eq_independentTails e
    (fun firstStatic thirdStatic => first firstStatic * third thirdStatic)]
  apply congrArg Probability.avg
  funext pref
  apply congrArg Probability.avg
  funext firstTail
  apply congrArg Probability.avg
  funext thirdTail
  apply congrArg Probability.avg
  funext thirdKernel
  calc
    _ = Probability.avg (fun _ : K =>
        first (e.symm ((pref, firstTail), 0)) *
          third (e.symm ((pref, thirdTail), thirdKernel))) := by
      rw [Probability.avg_const]
    _ = _ := by
      apply Probability.avg_eq_of_const
      intro firstKernel
      exact congrArg
        (fun value : ℝ =>
          value * third (e.symm ((pref, thirdTail), thirdKernel)))
        (hfirst (pref, firstTail) firstKernel).symm

/-- `avg_sharedPrefixPair_eq_fullKernel` multiplied by `weight` and the two indicators
`firstKey = target`, `secondKey = target`; the kernel independence of `first` is only needed when
both indicators are `1`. -/
theorem twoGuards_mul_sharedPrefixAverage_eq_fullKernel
    {L S P T K : Type*}
    [DecidableEq L]
    [Fintype S] [Fintype P] [Fintype T] [Fintype K]
    [DecidableEq P] [DecidableEq K]
    [Nonempty P] [Nonempty T] [Nonempty K] [Zero K]
    (firstKey secondKey target : L)
    (e : S ≃ (P × T) × K)
    (first third : S → ℝ)
    (weight : ℝ)
    (hfirst :
      firstKey = target → secondKey = target →
        ∀ values : P × T, ∀ kernel : K,
          first (e.symm (values, kernel)) =
            first (e.symm (values, 0))) :
    weight * (((if firstKey = target then 1 else 0) *
        if secondKey = target then 1 else 0) *
        Probability.avg
          (fun pair : { pair : S × S //
              (e pair.1).2 = 0 ∧ (e pair.1).1.1 = (e pair.2).1.1 } =>
            first pair.1.1 * third pair.1.2)) =
      weight * (((if firstKey = target then 1 else 0) *
        if secondKey = target then 1 else 0) *
        Probability.avg (fun pref : P =>
          Probability.avg (fun firstTail : T =>
            Probability.avg (fun thirdTail : T =>
              Probability.avg (fun thirdKernel : K =>
                Probability.avg (fun firstKernel : K =>
                  first (e.symm ((pref, firstTail), firstKernel)) *
                    third (e.symm
                      ((pref, thirdTail), thirdKernel)))))))) := by
  by_cases hfirstKey : firstKey = target
  · by_cases hsecondKey : secondKey = target
    · simp only [hfirstKey, hsecondKey, ite_true, one_mul]
      exact congrArg (fun value : ℝ => weight * value)
        (avg_sharedPrefixPair_eq_fullKernel e first third
          (hfirst hfirstKey hsecondKey))
    · simp [hsecondKey]
  · simp [hfirstKey]

/-- The average of `first x * third y` over pairs `(x, y)` with `x` of kernel coordinate `0`
and a common prefix. -/
noncomputable def sharedPrefixPairAverage
    {S P T K : Type*}
    [Fintype S] [Fintype P] [Fintype T] [Fintype K]
    [DecidableEq P] [DecidableEq K] [Zero K]
    (e : S ≃ (P × T) × K) (first third : S → ℝ) : ℝ :=
  Probability.avg
    (fun pair : { pair : S × S //
        (e pair.1).2 = 0 ∧ (e pair.1).1.1 = (e pair.2).1.1 } =>
      first pair.1.1 * third pair.1.2)

/-- The average of `first x * third y` over a common prefix, independent first and third tails
and independent kernel coordinates. -/
noncomputable def fullKernelPairAverage
    {S P T K : Type*}
    [Fintype S] [Fintype P] [Fintype T] [Fintype K]
    (e : S ≃ (P × T) × K) (first third : S → ℝ) : ℝ :=
  Probability.avg (fun pref : P =>
    Probability.avg (fun firstTail : T =>
      Probability.avg (fun thirdTail : T =>
        Probability.avg (fun thirdKernel : K =>
          Probability.avg (fun firstKernel : K =>
            first (e.symm ((pref, firstTail), firstKernel)) *
              third (e.symm ((pref, thirdTail), thirdKernel)))))))

/-- If `first` does not depend on the kernel coordinate, then the average over a prefix and two
tails of `first` at kernel coordinate `0` times the kernel average of `third` equals
`fullKernelPairAverage e first third`.

In the proof of Lemma 7.2 this is applied after the third-row side has been rewritten with
`normalizedStaticKernelEnergy`, which averages over the third-row kernel coordinate and leaves
the first-row kernel coordinate at `0`; afterwards
`fullKernelPairAverage_eq_avg_fullSharedPrefixPair` applies. -/
theorem avg_zeroKernelFirst_avg_thirdKernel_eq_fullKernelPairAverage
    {S P T K : Type*}
    [Fintype S] [Fintype P] [Fintype T] [Fintype K] [Zero K]
    [Nonempty K]
    (e : S ≃ (P × T) × K)
    (first third : S → ℝ)
    (hfirst : ∀ values : P × T, ∀ kernel : K,
      first (e.symm (values, kernel)) = first (e.symm (values, 0))) :
    Probability.avg (fun pref : P =>
        Probability.avg (fun firstTail : T =>
          Probability.avg (fun thirdTail : T =>
            first (e.symm ((pref, firstTail), 0)) *
              Probability.avg (fun thirdKernel : K =>
                third (e.symm ((pref, thirdTail), thirdKernel)))))) =
      fullKernelPairAverage e first third := by
  unfold fullKernelPairAverage
  apply congrArg Probability.avg
  funext pref
  apply congrArg Probability.avg
  funext firstTail
  apply congrArg Probability.avg
  funext thirdTail
  have hconst :
      first (e.symm ((pref, firstTail), 0)) =
        Probability.avg (fun firstKernel : K =>
          first (e.symm ((pref, firstTail), firstKernel))) := by
    rw [Probability.avg_eq_of_const
      (fun firstKernel : K => hfirst (pref, firstTail) firstKernel)]
    rw [Probability.avg_const]
  rw [hconst, mul_comm]
  rw [← avg_avg_mul_separable
    (fun thirdKernel : K => third (e.symm ((pref, thirdTail), thirdKernel)))
    (fun firstKernel : K => first (e.symm ((pref, firstTail), firstKernel)))]
  apply congrArg Probability.avg
  funext thirdKernel
  apply congrArg Probability.avg
  funext firstKernel
  ring

/-- Pairs of assignments with the same prefix, with no condition on the tails or kernel
coordinates. -/
abbrev FullSharedPrefixPair
    {S P T K : Type*}
    (e : S ≃ (P × T) × K) :=
  { pair : S × S // (e pair.1).1.1 = (e pair.2).1.1 }

/-- A common prefix, two tails and two kernel coordinates determine exactly a pair of
assignments with equal prefixes. -/
noncomputable def fullSharedPrefixPairEquiv
    {S P T K : Type*}
    (e : S ≃ (P × T) × K) :
    ((((P × T) × T) × K) × K) ≃ FullSharedPrefixPair e := by
  let forward : ((((P × T) × T) × K) × K) →
      FullSharedPrefixPair e := fun x =>
    ⟨(e.symm (x.1.1.1, x.2),
        e.symm ((x.1.1.1.1, x.1.1.2), x.1.2)), by simp⟩
  let backward : FullSharedPrefixPair e →
      ((((P × T) × T) × K) × K) := fun pair =>
    ((((e pair.1.1).1, (e pair.1.2).1.2), (e pair.1.2).2),
      (e pair.1.1).2)
  exact
    { toFun := forward
      invFun := backward
      left_inv := by
        intro x
        simp [forward, backward]
      right_inv := by
        intro pair
        apply Subtype.ext
        rcases pair.2 with hpref
        change (forward (backward pair)).1 = pair.1
        dsimp only [forward, backward]
        apply Prod.ext
        · apply e.injective
          rw [e.apply_symm_apply]
        · apply e.injective
          rw [e.apply_symm_apply]
          apply Prod.ext
          · apply Prod.ext
            · exact hpref
            · rfl
          · rfl }

/-- The average of a weight over `FullSharedPrefixPair e` is the iterated average over the
common prefix, two independent tails and two independent kernel coordinates. -/
theorem avg_fullSharedPrefixPair_eq_avg_prefix_tails_kernels
    {S P T K : Type*}
    [Fintype S] [Fintype P] [Fintype T] [Fintype K]
    [DecidableEq P] [Nonempty P] [Nonempty T] [Nonempty K]
    (e : S ≃ (P × T) × K) (weight : S → S → ℝ) :
    Probability.avg (fun pair : FullSharedPrefixPair e =>
      weight pair.1.1 pair.1.2) =
      Probability.avg (fun pref : P =>
        Probability.avg (fun firstTail : T =>
          Probability.avg (fun thirdTail : T =>
            Probability.avg (fun thirdKernel : K =>
              Probability.avg (fun firstKernel : K =>
                weight
                  (e.symm ((pref, firstTail), firstKernel))
                  (e.symm ((pref, thirdTail), thirdKernel))))))) := by
  let pairEquiv := fullSharedPrefixPairEquiv e
  symm
  rw [← Probability.avg_prod_eq_avg_avg]
  rw [← Probability.avg_prod_eq_avg_avg]
  rw [← Probability.avg_prod_eq_avg_avg]
  rw [← Probability.avg_prod_eq_avg_avg]
  calc
    _ = Probability.avg
        (fun x : ((((P × T) × T) × K) × K) =>
          weight
            (pairEquiv x).1.1
            (pairEquiv x).1.2) := by
          apply Probability.avg_eq_of_const
          intro x
          rfl
    _ = _ := avg_comp_equiv pairEquiv
      (fun pair : FullSharedPrefixPair e =>
        weight pair.1.1 pair.1.2)

/-- `fullKernelPairAverage e first third` is the uniform average of `first x * third y` over
`FullSharedPrefixPair e`, the pairs with equal prefixes. -/
theorem fullKernelPairAverage_eq_avg_fullSharedPrefixPair
    {S P T K : Type*}
    [Fintype S] [Fintype P] [Fintype T] [Fintype K]
    [DecidableEq P] [Nonempty P] [Nonempty T] [Nonempty K]
    (e : S ≃ (P × T) × K) (first third : S → ℝ) :
    fullKernelPairAverage e first third =
      Probability.avg (fun pair : FullSharedPrefixPair e =>
        first pair.1.1 * third pair.1.2) := by
  let pairEquiv := fullSharedPrefixPairEquiv e
  unfold fullKernelPairAverage
  rw [← Probability.avg_prod_eq_avg_avg]
  rw [← Probability.avg_prod_eq_avg_avg]
  rw [← Probability.avg_prod_eq_avg_avg]
  rw [← Probability.avg_prod_eq_avg_avg]
  calc
    _ = Probability.avg (fun x : ((((P × T) × T) × K) × K) =>
        first (e.symm (x.1.1.1, x.2)) *
          third (e.symm ((x.1.1.1.1, x.1.1.2), x.1.2))) := by
      apply Probability.avg_eq_of_const
      intro x
      rfl
    _ = Probability.avg (fun x : ((((P × T) × T) × K) × K) =>
        first (pairEquiv x).1.1 * third (pairEquiv x).1.2) := by
      apply Probability.avg_eq_of_const
      intro x
      rfl
    _ = _ := avg_comp_equiv pairEquiv
      (fun pair : FullSharedPrefixPair e =>
        first pair.1.1 * third pair.1.2)

/-- `guard * sharedPrefixPairAverage e first third = guard * fullKernelPairAverage e first third`,
provided `first` does not depend on the kernel coordinate whenever `guard ≠ 0`. -/
theorem mul_avg_sharedPrefixPair_eq_fullKernel
    {S P T K : Type*}
    [Fintype S] [Fintype P] [Fintype T] [Fintype K]
    [DecidableEq P] [DecidableEq K]
    [Nonempty P] [Nonempty T] [Nonempty K] [Zero K]
    (e : S ≃ (P × T) × K)
    (first third : S → ℝ) (guard : ℝ)
    (hfirst : guard ≠ 0 → ∀ values : P × T, ∀ kernel : K,
      first (e.symm (values, kernel)) = first (e.symm (values, 0))) :
    guard * sharedPrefixPairAverage e first third =
      guard * fullKernelPairAverage e first third := by
  by_cases hguard : guard = 0
  · rw [hguard, zero_mul, zero_mul]
  · unfold sharedPrefixPairAverage fullKernelPairAverage
    exact congrArg (guard * ·)
      (avg_sharedPrefixPair_eq_fullKernel e first third (hfirst hguard))

end Grassmann.Pseudorandom
