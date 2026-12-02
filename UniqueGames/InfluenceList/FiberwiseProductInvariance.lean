import UniqueGames.InfluenceList.Product.InvarianceMeanErrorFinal

/-!
# Fiberwise product invariance for long-code partitions

The Lindeberg invariance principle of Mossel–O'Donnell–Oleszkiewicz is naturally a one-fiber
statement: for a pair of bounded functions it gives a Gaussian replacement plus an error
proportional to the product of the two endpoint low-degree influence profiles.  This file proves
the finite reduction from such a fiberwise statement to the partition-level product-invariance
hypothesis used in the composition with the outer game.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- Low-degree influence is nonnegative. -/
theorem longCodeLowDegreeInfluence_nonneg
    {q R : ℕ} [NeZero q] (L : ℕ)
    (h : LongCodeRealFunc q R) (i : Fin R) :
    0 ≤ longCodeLowDegreeInfluence (q := q) (R := R) L h i := by
  unfold longCodeLowDegreeInfluence
  exact Finset.sum_nonneg fun α _hα => Complex.normSq_nonneg _

/--
Fiberwise product overlap of the two transported low-degree influence profiles.

This is the scalar error statistic appearing in a one-fiber two-function
Lindeberg replacement theorem.
-/
def longCodeFiberInfluenceProductOverlap
    {q R : ℕ} [NeZero q] (L : ℕ) (π : Equiv.Perm (Fin R))
    (f g : LongCodeRealFunc q R) : ℝ :=
  ∑ i : Fin R,
    longCodeLowDegreeInfluence (q := q) (R := R) L f i *
      longCodeLowDegreeInfluence (q := q) (R := R) L g (π i)

/-- Fiberwise product overlap is nonnegative. -/
theorem longCodeFiberInfluenceProductOverlap_nonneg
    {q R : ℕ} [NeZero q] (L : ℕ) (π : Equiv.Perm (Fin R))
    (f g : LongCodeRealFunc q R) :
    0 ≤ longCodeFiberInfluenceProductOverlap (q := q) (R := R) L π f g := by
  unfold longCodeFiberInfluenceProductOverlap
  exact Finset.sum_nonneg fun i _hi =>
    mul_nonneg
      (longCodeLowDegreeInfluence_nonneg (q := q) (R := R) L f i)
      (longCodeLowDegreeInfluence_nonneg (q := q) (R := R) L g (π i))

/--
The sum of same-answer fiberwise product overlaps is bounded by the product overlap of the
endpoint scores.

This lets a one-fiber replacement theorem be summed over the `q` answer fibers without losing an
extra factor of `q`.
-/
theorem sum_longCodeFiberInfluenceProductOverlap_le_scoreOverlap
    {q R : ℕ} [NeZero q] (L : ℕ) (π : Equiv.Perm (Fin R))
    (h0 h1 : LongCodeInfluencePartition q R) :
    (∑ a : LongCodeValue q,
      longCodeFiberInfluenceProductOverlap (q := q) (R := R) L π (h0 a) (h1 a))
      ≤
    longCodeInfluenceScoreOverlap (q := q) (R := R) L π h0 h1 := by
  classical
  unfold longCodeFiberInfluenceProductOverlap longCodeInfluenceScoreOverlap
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum ?_
  intro i _hi
  let I0 : LongCodeValue q → ℝ :=
    fun a => longCodeLowDegreeInfluence (q := q) (R := R) L (h0 a) i
  let I1 : LongCodeValue q → ℝ :=
    fun a => longCodeLowDegreeInfluence (q := q) (R := R) L (h1 a) (π i)
  have hI0_nonneg : ∀ a, 0 ≤ I0 a := by
    intro a
    exact longCodeLowDegreeInfluence_nonneg (q := q) (R := R) L (h0 a) i
  have hI1_nonneg : ∀ a, 0 ≤ I1 a := by
    intro a
    exact longCodeLowDegreeInfluence_nonneg (q := q) (R := R) L (h1 a) (π i)
  have hI1_le_sum :
      ∀ a, I1 a ≤ ∑ b : LongCodeValue q, I1 b := by
    intro a
    exact Finset.single_le_sum
      (fun b _hb => hI1_nonneg b) (Finset.mem_univ a)
  calc
    ∑ a : LongCodeValue q, I0 a * I1 a
        ≤ ∑ a : LongCodeValue q, I0 a * (∑ b : LongCodeValue q, I1 b) := by
          exact Finset.sum_le_sum fun a _ha =>
            mul_le_mul_of_nonneg_left (hI1_le_sum a) (hI0_nonneg a)
    _ = (∑ a : LongCodeValue q, I0 a) * (∑ b : LongCodeValue q, I1 b) := by
          rw [Finset.sum_mul]
    _ =
        longCodeInfluenceScore (q := q) (R := R) L h0 i *
          longCodeInfluenceScore (q := q) (R := R) L h1 (π i) := by
          rfl

/--
Fiberwise linear product-invariance replacement with approximate Gaussian means, for one q-ary
fiber pair.  It bundles a Gaussian model with its cross-Borell data, the mean-neighborhood bound
of `borelGamma`, and the replacement statement: for `[0,1]`-valued `f, g` with mean `1/q`, there
are Gaussian functions with means within `δ` of `1/q` whose cross term bounds the noisy inner
product of `f` and `g ∘ π` up to `Λ` times the fiber influence product overlap plus
`epsReplace / q`.

The replacement error is stated per answer fiber as `epsReplace / q`; after summation it becomes
the partition-level error `epsReplace`.  The structure is an analytic input (an invariance
principle) taken as a hypothesis.
-/
structure TwoFunctionLinearProductReplacementWithMeanErrorQary
    (q : ℕ) [NeZero q] (ρ : ℝ) (L : ℕ)
    (Λ δ epsMean epsReplace : ℝ) where
  GaussianModel : Type
  data : Gaussian.CrossBorellReductionData GaussianModel ρ
  mean_bound : BorellGammaMeanNeighborhoodBound q ρ δ (epsMean / q)
  replacement :
    ∀ {R : ℕ} [NeZero R],
      ∀ (π : Equiv.Perm (Fin R)) (f g : LongCodeRealFunc q R),
        (∀ x, 0 ≤ f x) →
        (∀ x, f x ≤ 1) →
        (∀ x, 0 ≤ g x) →
        (∀ x, g x ≤ 1) →
        longCodeMean f = 1 / q →
        longCodeMean g = 1 / q →
          ∃ F G : GaussianModel,
            |data.mean F - 1 / q| ≤ δ ∧
            |data.mean G - 1 / q| ≤ δ ∧
              longCodeInner (q := q) (R := R) f
                (longCodeNoise (q := q) (R := R) ρ
                  (longCodePermuteRealFunc (q := q) (R := R) π g))
                ≤
              data.cross F G +
                Λ * longCodeFiberInfluenceProductOverlap
                  (q := q) (R := R) L π f g +
                  epsReplace / q

/--
The fiberwise replacement theorem implies the partition-level approximate-mean
product-invariance hypothesis.
-/
def twoEndpointProductInvarianceWithMeanError_of_fiberwiseLinear
    {q : ℕ} [NeZero q] {ρ Λ δ epsMean epsReplace : ℝ} {L : ℕ}
    (hΛ : 0 ≤ Λ)
    (H :
      TwoFunctionLinearProductReplacementWithMeanErrorQary q ρ L
        Λ δ epsMean epsReplace) :
    TwoEndpointProductInvarianceWithMeanErrorQary q ρ
      (fun t : ℝ => Λ * t) L δ epsMean epsReplace := by
  classical
  refine
    { GaussianModel := H.GaussianModel
      data := H.data
      mean_bound := H.mean_bound
      replacement := ?_ }
  intro R _instR π h0 h1 h0non h1non h0sum h1sum h0bal h1bal
  have hrep :
      ∀ a : LongCodeValue q,
        ∃ F G : H.GaussianModel,
          |H.data.mean F - 1 / q| ≤ δ ∧
          |H.data.mean G - 1 / q| ≤ δ ∧
            longCodeInner (q := q) (R := R) (h0 a)
              (longCodeNoise (q := q) (R := R) ρ
                (longCodePermuteRealFunc (q := q) (R := R) π (h1 a)))
              ≤
            H.data.cross F G +
              Λ * longCodeFiberInfluenceProductOverlap
                (q := q) (R := R) L π (h0 a) (h1 a) +
                epsReplace / q := by
    intro a
    exact H.replacement π (h0 a) (h1 a)
      (fun x => h0non a x)
      (fun x => LongCodeInfluencePartition_le_one h0non h0sum a x)
      (fun x => h1non a x)
      (fun x => LongCodeInfluencePartition_le_one h1non h1sum a x)
      (h0bal a) (h1bal a)
  choose F G hFmean hGmean hbound using hrep
  refine ⟨F, G, hFmean, hGmean, ?_⟩
  unfold longCodeTransportedPartitionCrossAcceptance
    longCodePartitionCrossAcceptance longCodeTransportPartition
  have hsum_bound :
      (∑ a : LongCodeValue q,
          longCodeInner (q := q) (R := R) (h0 a)
            (longCodeNoise (q := q) (R := R) ρ
              (longCodePermuteRealFunc (q := q) (R := R) π (h1 a))))
        ≤
      (∑ a : LongCodeValue q, H.data.cross (F a) (G a)) +
        Λ * (∑ a : LongCodeValue q,
          longCodeFiberInfluenceProductOverlap
            (q := q) (R := R) L π (h0 a) (h1 a)) +
          epsReplace := by
    calc
      (∑ a : LongCodeValue q,
          longCodeInner (q := q) (R := R) (h0 a)
            (longCodeNoise (q := q) (R := R) ρ
              (longCodePermuteRealFunc (q := q) (R := R) π (h1 a))))
          ≤
        ∑ a : LongCodeValue q,
          (H.data.cross (F a) (G a) +
            Λ * longCodeFiberInfluenceProductOverlap
              (q := q) (R := R) L π (h0 a) (h1 a) +
              epsReplace / q) := by
            exact Finset.sum_le_sum fun a _ha => hbound a
      _ =
        (∑ a : LongCodeValue q, H.data.cross (F a) (G a)) +
          Λ * (∑ a : LongCodeValue q,
            longCodeFiberInfluenceProductOverlap
              (q := q) (R := R) L π (h0 a) (h1 a)) +
            epsReplace := by
          have hq_ne : (q : ℝ) ≠ 0 := by
            exact_mod_cast (NeZero.ne q)
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          rw [← Finset.mul_sum]
          simp [Finset.sum_const, nsmul_eq_mul, LongCodeValue, ZMod.card]
          field_simp [hq_ne]
  have hoverlap :
      (∑ a : LongCodeValue q,
        longCodeFiberInfluenceProductOverlap (q := q) (R := R) L π (h0 a) (h1 a))
        ≤
      longCodeInfluenceScoreOverlap (q := q) (R := R) L π h0 h1 :=
    sum_longCodeFiberInfluenceProductOverlap_le_scoreOverlap
      (q := q) (R := R) L π h0 h1
  have hoverlap_mul :
      Λ * (∑ a : LongCodeValue q,
        longCodeFiberInfluenceProductOverlap (q := q) (R := R) L π (h0 a) (h1 a))
        ≤
      Λ * longCodeInfluenceScoreOverlap (q := q) (R := R) L π h0 h1 :=
    mul_le_mul_of_nonneg_left hoverlap hΛ
  linarith

/--
Existence form of the fiberwise linear replacement bound: for all positive `epsMean` and
`epsReplace` there are a degree `L`, a constant `Λ ≥ 0` and a radius `δ ≥ 0` for which
`TwoFunctionLinearProductReplacementWithMeanErrorQary q ρ L Λ δ epsMean epsReplace` is
inhabited.  This is a strong analytic statement taken as a hypothesis.
-/
def TwoFunctionLinearProductReplacementWithMeanErrorExistsQary
    (q : ℕ) [NeZero q] (ρ : ℝ) : Prop :=
  ∀ {epsMean epsReplace : ℝ}, 0 < epsMean → 0 < epsReplace →
    ∃ L : ℕ, ∃ Λ : ℝ, ∃ δ : ℝ,
      0 ≤ δ ∧
        Nonempty (TwoFunctionLinearProductReplacementWithMeanErrorQary q ρ L
          Λ δ epsMean epsReplace) ∧
        0 ≤ Λ

/--
Fiberwise linear product replacement supplies the partition-level approximate
mean product-invariance theorem.
-/
theorem twoEndpointLinearProductInvarianceWithMeanErrorExists_of_fiberwise
    {q : ℕ} [NeZero q] {ρ : ℝ}
    (H : TwoFunctionLinearProductReplacementWithMeanErrorExistsQary q ρ) :
    TwoEndpointLinearProductInvarianceWithMeanErrorExistsQary q ρ := by
  intro epsMean epsReplace hepsMean hepsReplace
  rcases H hepsMean hepsReplace with ⟨L, Λ, δ, hδ, ⟨Hfiber⟩, hΛ⟩
  refine ⟨L, Λ, δ, hδ, ?_, hΛ⟩
  exact ⟨twoEndpointProductInvarianceWithMeanError_of_fiberwiseLinear
    (q := q) (ρ := ρ) (Λ := Λ) (δ := δ)
    (epsMean := epsMean) (epsReplace := epsReplace) (L := L)
    hΛ Hfiber⟩

namespace PermutationOuter
open Gaussian

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

/--
YES/NO gap theorem from the fiberwise linear replacement bound, with one total local error
`epsLocal` and `gamma` the Borell partition margin `m` at `ρ = 1 - α`: there are a degree, a
constant and a threshold such that, against any `(N, ν)`-list-sound outer game with `N` large
enough, some folded proof family has inner value at least `1 - epsFinal` and every folded proof
family has inner value at most `1 - m / 4`.
-/
theorem exists_degree_threshold_gapBounds_of_fiberwiseLinearProductReplacementWithMeanError_actualBorellMargin_totalError
    {q : ℕ} [NeZero q]
    {α epsLocal ν epsOut epsFinal : ℝ}
    (H :
      TwoFunctionLinearProductReplacementWithMeanErrorExistsQary q
        (longCodeRhoOfAlpha α))
    (hq : 2 ≤ q)
    (hα : 0 < α ∧ α < 1)
    (hepsLocal_pos : 0 < epsLocal)
    (hepsLocal_lt_gap :
      epsLocal < 1 - (q : ℝ) *
        borelGamma (longCodeRhoOfAlpha α) (1 / q))
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hCompleteBudget : epsOut + α * (1 - 1 / q) ≤ epsFinal)
    (hν_nonneg : 0 ≤ ν)
    (hν :
      ν ≤ longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α)
        epsLocal / 4) :
    0 < longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal ∧
      ∃ Ldeg : ℕ, ∃ Λ : ℝ, ∃ δ : ℝ, ∃ θ : ℝ,
        0 ≤ Λ ∧
          0 ≤ δ ∧
            0 < θ ∧
              ∀ {N : ℕ},
                G.ListSound N ν →
                (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ) →
                  (∃ F : G.FoldedProofFamily q,
                      1 - epsFinal ≤
                        G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F) ∧
                    (∀ F : G.FoldedProofFamily q,
                      G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F
                        ≤
                      1 - longCodeBorellPartitionMargin q
                        (longCodeRhoOfAlpha α) epsLocal / 4) := by
  exact G.exists_degree_threshold_gapBounds_of_linearProductInvarianceWithMeanError_actualBorellMargin_totalError
    (q := q) (α := α) (epsLocal := epsLocal) (ν := ν)
    (epsOut := epsOut) (epsFinal := epsFinal)
    (twoEndpointLinearProductInvarianceWithMeanErrorExists_of_fiberwise
      (q := q) (ρ := longCodeRhoOfAlpha α) H)
    hq hα hepsLocal_pos hepsLocal_lt_gap hOuterComplete hepsOut
    hCompleteBudget hν_nonneg hν

end PermutationOuter

end

end
end UniqueGames
