import Invariance.Mossel.Smoothing.Product

/-!
# Averaging perturbation for the relaxed-influence argument

This file proves the quantitative product estimate used in Lemma 6.7 of Mossel, *Gaussian bounds
for noise correlation of functions*: replacing a list of `[0,1]`-valued factors by another such
list changes the product expectation by at most the sum of the `L²` replacement errors, and hence
by `k √η` when each of the `k` replacements has second moment at most `η`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

/-- Recursive `[0,1]` predicate for a list of real-valued functions. -/
def listFunctionsMemIcc {Ω : Type*} : List (Ω → ℝ) → Prop
  | [] => True
  | f :: fs => (∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1) ∧ listFunctionsMemIcc fs

/-- Sum of coordinate L2 errors between two function lists. -/
def listSqrtSecondMomentDiffSum {Ω : Type*} [Fintype Ω]
    (P : FiniteProbabilityMass Ω) :
    List (Ω → ℝ) → List (Ω → ℝ) → ℝ
  | [], [] => 0
  | f :: fs, g :: gs =>
      Real.sqrt (P.secondMoment fun ω : Ω => f ω - g ω) +
        listSqrtSecondMomentDiffSum P fs gs
  | _, _ => 0

/-- Coordinatewise uniform second-moment control for paired function lists. -/
def listPairwiseSecondMomentLe {Ω : Type*} [Fintype Ω]
    (P : FiniteProbabilityMass Ω) (η : ℝ) :
    List (Ω → ℝ) → List (Ω → ℝ) → Prop
  | [], [] => True
  | f :: fs, g :: gs =>
      P.secondMoment (fun ω : Ω => f ω - g ω) ≤ η ∧
        listPairwiseSecondMomentLe P η fs gs
  | _, _ => False

theorem listPointwiseProduct_mem_Icc
    {Ω : Type*} :
    ∀ {F : List (Ω → ℝ)}, listFunctionsMemIcc F →
      ∀ ω : Ω, 0 ≤ listPointwiseProduct F ω ∧ listPointwiseProduct F ω ≤ 1
  | [], _hF, ω => by
      simp
  | f :: fs, hF, ω => by
      rcases hF with ⟨hf, hfs⟩
      have htail := listPointwiseProduct_mem_Icc hfs ω
      constructor
      · exact mul_nonneg (hf ω).1 htail.1
      · change f ω * listPointwiseProduct fs ω ≤ 1
        nlinarith [(hf ω).1, (hf ω).2, htail.1, htail.2]

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

theorem avg_abs_listPointwiseProduct_sub_le_listSqrtSecondMomentDiffSum_of_mem_Icc
    (P : FiniteProbabilityMass Ω) :
    ∀ {A B : List (Ω → ℝ)}, A.length = B.length →
      listFunctionsMemIcc A →
      listFunctionsMemIcc B →
      P.avg (fun ω : Ω => |listPointwiseProduct A ω - listPointwiseProduct B ω|)
        ≤ listSqrtSecondMomentDiffSum P A B := by
  intro A
  induction A with
  | nil =>
      intro B hlen hA hB
      cases B with
      | nil =>
          simp [listSqrtSecondMomentDiffSum,
            Probability.FiniteProbabilityMass.avg_const]
      | cons b bs =>
          simp at hlen
  | cons a as ih =>
      intro B hlen hA hB
      cases B with
      | nil =>
          simp at hlen
      | cons b bs =>
          rcases hA with ⟨ha, hAs⟩
          rcases hB with ⟨hb, hBs⟩
          have hlen_tail : as.length = bs.length := Nat.succ.inj hlen
          have htail :=
            ih hlen_tail hAs hBs
          have hpoint :
              ∀ ω : Ω,
                |listPointwiseProduct (a :: as) ω -
                    listPointwiseProduct (b :: bs) ω|
                  ≤
                |a ω - b ω| +
                  |listPointwiseProduct as ω - listPointwiseProduct bs ω| := by
            intro ω
            have hAs_prod := listPointwiseProduct_mem_Icc hAs ω
            have hb_abs : |b ω| ≤ 1 := by
              rw [abs_of_nonneg (hb ω).1]
              exact (hb ω).2
            calc
              |listPointwiseProduct (a :: as) ω -
                  listPointwiseProduct (b :: bs) ω|
                  =
                |(a ω - b ω) * listPointwiseProduct as ω +
                  b ω *
                    (listPointwiseProduct as ω -
                      listPointwiseProduct bs ω)| := by
                  simp
                  ring_nf
              _ ≤
                |(a ω - b ω) * listPointwiseProduct as ω| +
                  |b ω *
                    (listPointwiseProduct as ω -
                      listPointwiseProduct bs ω)| :=
                  abs_add_le _ _
              _ =
                |a ω - b ω| * |listPointwiseProduct as ω| +
                  |b ω| *
                    |listPointwiseProduct as ω -
                      listPointwiseProduct bs ω| := by
                  rw [abs_mul, abs_mul]
              _ ≤
                |a ω - b ω| * 1 +
                  1 *
                    |listPointwiseProduct as ω -
                      listPointwiseProduct bs ω| := by
                  refine add_le_add ?_ ?_
                  · exact mul_le_mul_of_nonneg_left
                      (by
                        rw [abs_of_nonneg hAs_prod.1]
                        exact hAs_prod.2)
                      (abs_nonneg (a ω - b ω))
                  · exact mul_le_mul_of_nonneg_right hb_abs
                      (abs_nonneg
                        (listPointwiseProduct as ω -
                          listPointwiseProduct bs ω))
              _ =
                |a ω - b ω| +
                  |listPointwiseProduct as ω - listPointwiseProduct bs ω| := by
                  ring
          have havg :
              P.avg (fun ω : Ω =>
                  |listPointwiseProduct (a :: as) ω -
                    listPointwiseProduct (b :: bs) ω|)
                ≤
              P.avg (fun ω : Ω =>
                  |a ω - b ω| +
                    |listPointwiseProduct as ω -
                      listPointwiseProduct bs ω|) :=
            P.avg_le_of_pointwise hpoint
          calc
            P.avg (fun ω : Ω =>
                |listPointwiseProduct (a :: as) ω -
                  listPointwiseProduct (b :: bs) ω|)
                ≤
              P.avg (fun ω : Ω =>
                |a ω - b ω| +
                  |listPointwiseProduct as ω -
                    listPointwiseProduct bs ω|) := havg
            _ =
              P.avg (fun ω : Ω => |a ω - b ω|) +
                P.avg (fun ω : Ω =>
                  |listPointwiseProduct as ω -
                    listPointwiseProduct bs ω|) := by
                rw [Probability.FiniteProbabilityMass.avg_add]
            _ ≤
              Real.sqrt (P.secondMoment fun ω : Ω => a ω - b ω) +
                listSqrtSecondMomentDiffSum P as bs :=
                add_le_add
                  (avg_abs_le_sqrt_secondMoment P
                    (fun ω : Ω => a ω - b ω))
                  htail
            _ =
              listSqrtSecondMomentDiffSum P (a :: as) (b :: bs) := by
                rfl

theorem abs_avg_listPointwiseProduct_sub_le_listSqrtSecondMomentDiffSum_of_mem_Icc
    (P : FiniteProbabilityMass Ω) {A B : List (Ω → ℝ)}
    (hlen : A.length = B.length)
    (hA : listFunctionsMemIcc A) (hB : listFunctionsMemIcc B) :
    |P.avg (listPointwiseProduct A) - P.avg (listPointwiseProduct B)|
      ≤ listSqrtSecondMomentDiffSum P A B := by
  rw [← avg_sub]
  exact (abs_avg_le_avg_abs P
      (fun ω : Ω => listPointwiseProduct A ω - listPointwiseProduct B ω)).trans
    (avg_abs_listPointwiseProduct_sub_le_listSqrtSecondMomentDiffSum_of_mem_Icc
      P hlen hA hB)

theorem listSqrtSecondMomentDiffSum_le_length_mul_sqrt_of_pairwiseSecondMomentLe
    (P : FiniteProbabilityMass Ω) {η : ℝ} :
    ∀ {A B : List (Ω → ℝ)}, A.length = B.length →
      listPairwiseSecondMomentLe P η A B →
      listSqrtSecondMomentDiffSum P A B ≤ (A.length : ℝ) * Real.sqrt η := by
  intro A
  induction A with
  | nil =>
      intro B hlen hpair
      cases B with
      | nil =>
          simp [listSqrtSecondMomentDiffSum]
      | cons b bs =>
          simp at hlen
  | cons a as ih =>
      intro B hlen hpair
      cases B with
      | nil =>
          simp at hlen
      | cons b bs =>
          rcases hpair with ⟨hhead, htail_pair⟩
          have hlen_tail : as.length = bs.length := Nat.succ.inj hlen
          have htail :=
            ih hlen_tail htail_pair
          have hhead_sqrt :
              Real.sqrt (P.secondMoment fun ω : Ω => a ω - b ω)
                ≤ Real.sqrt η :=
            Real.sqrt_le_sqrt hhead
          calc
            listSqrtSecondMomentDiffSum P (a :: as) (b :: bs)
                =
              Real.sqrt (P.secondMoment fun ω : Ω => a ω - b ω) +
                listSqrtSecondMomentDiffSum P as bs := by
                rfl
            _ ≤ Real.sqrt η + (as.length : ℝ) * Real.sqrt η :=
                add_le_add hhead_sqrt htail
            _ = ((a :: as).length : ℝ) * Real.sqrt η := by
                simp
                ring

/--
Uniform form of the relaxed averaging perturbation estimate.  If every paired
replacement has second moment at most `η`, then replacing `k` bounded factors
costs at most `k sqrt(η)`.
-/
theorem abs_avg_listPointwiseProduct_sub_le_length_mul_sqrt_of_pairwiseSecondMomentLe
    (P : FiniteProbabilityMass Ω) {η : ℝ} {A B : List (Ω → ℝ)}
    (hlen : A.length = B.length)
    (hA : listFunctionsMemIcc A) (hB : listFunctionsMemIcc B)
    (hpair : listPairwiseSecondMomentLe P η A B) :
    |P.avg (listPointwiseProduct A) - P.avg (listPointwiseProduct B)|
      ≤ (A.length : ℝ) * Real.sqrt η := by
  exact
    (abs_avg_listPointwiseProduct_sub_le_listSqrtSecondMomentDiffSum_of_mem_Icc
      P hlen hA hB).trans
      (listSqrtSecondMomentDiffSum_le_length_mul_sqrt_of_pairwiseSecondMomentLe
        P hlen hpair)

end FiniteProbabilityMass

end

end Invariance.Mossel
