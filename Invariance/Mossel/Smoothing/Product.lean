import Invariance.Mossel.Truncation.MomentTail

/-!
# Product smoothing algebra

This file records the finite product estimate used in the multi-function
version of Mossel's Lemma 6.2.  For `[0,1]`-valued factors,
the product map is Lipschitz in coordinate `L¹`; after averaging, each
coordinate error is bounded by its `L²` error.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

/-- The pointwise product of a finite family of real-valued random variables. -/
def pointwiseProduct {Ω : Type*} {k : ℕ} (F : Fin k → Ω → ℝ) : Ω → ℝ :=
  fun ω : Ω => ∏ j : Fin k, F j ω

/--
The pointwise product of a list of real-valued random variables.  Lists give a
lightweight way to express the ordered hybrid replacement appearing in
Mossel's Lemma 6.2, without exposing dependent
`Fin` prefix/suffix types.
-/
def listPointwiseProduct {Ω : Type*} (F : List (Ω → ℝ)) : Ω → ℝ :=
  fun ω : Ω => (F.map fun f => f ω).prod

@[simp] theorem listPointwiseProduct_nil_apply {Ω : Type*} (ω : Ω) :
    listPointwiseProduct ([] : List (Ω → ℝ)) ω = 1 := by
  rfl

@[simp] theorem listPointwiseProduct_cons_apply
    {Ω : Type*} (f : Ω → ℝ) (F : List (Ω → ℝ)) (ω : Ω) :
    listPointwiseProduct (f :: F) ω = f ω * listPointwiseProduct F ω := by
  rfl

@[simp] theorem listPointwiseProduct_cons
    {Ω : Type*} (f : Ω → ℝ) (F : List (Ω → ℝ)) :
    listPointwiseProduct (f :: F) =
      fun ω : Ω => f ω * listPointwiseProduct F ω := by
  rfl

/--
Hybrid replacement error with an accumulated prefix.  At a cons cell it pays
for replacing the current factor while all earlier factors have already been
changed to the `B` list and all later factors remain from the `A` list.
-/
def listProductReplacementErrorAux {Ω : Type*}
    (pref : Ω → ℝ) : List (Ω → ℝ) → List (Ω → ℝ) → Ω → ℝ
  | [], [] => fun _ω => 0
  | a :: as, b :: bs => fun ω =>
      |pref ω * (a ω - b ω)| * |listPointwiseProduct as ω| +
        listProductReplacementErrorAux (fun ω => pref ω * b ω) as bs ω
  | _, _ => fun _ω => 0

/-- Second-moment bound corresponding to `listProductReplacementErrorAux`. -/
def listProductReplacementSecondMomentBoundAux {Ω : Type*} [Fintype Ω]
    (P : FiniteProbabilityMass Ω)
    (pref : Ω → ℝ) : List (Ω → ℝ) → List (Ω → ℝ) → ℝ
  | [], [] => 0
  | a :: as, b :: bs =>
      Real.sqrt (P.secondMoment fun ω : Ω => pref ω * (a ω - b ω)) *
        Real.sqrt (P.secondMoment (listPointwiseProduct as)) +
          listProductReplacementSecondMomentBoundAux P
            (fun ω => pref ω * b ω) as bs
  | _, _ => 0

/--
Second-moment bound for the ordered hybrid, in the form displayed in
Mossel's Lemma 6.2.

At the current replacement step this uses
`‖a - b‖₂ · ‖pref · product(suffix)‖₂`, where `pref` is the product of the
already-smoothed earlier factors and `suffix` is the still-unsmoothed later
factors.  This is the finite list analogue of the displayed
`sqrt(Var[P_j]) sqrt(Var[product hybrid])` term in the paper.
-/
def listProductReplacementPaperBoundAux {Ω : Type*} [Fintype Ω]
    (P : FiniteProbabilityMass Ω)
    (pref : Ω → ℝ) : List (Ω → ℝ) → List (Ω → ℝ) → ℝ
  | [], [] => 0
  | a :: as, b :: bs =>
      Real.sqrt (P.secondMoment fun ω : Ω => a ω - b ω) *
        Real.sqrt (P.secondMoment fun ω : Ω =>
          pref ω * listPointwiseProduct as ω) +
          listProductReplacementPaperBoundAux P
            (fun ω => pref ω * b ω) as bs
  | _, _ => 0

/--
The paper-side hybrid variance expression in Mossel's Lemma 6.2.

If `V[j]` is the variance budget for the current polynomial and `pref` is the
product of the already-smoothed earlier factors, this is the recursive list
version of
`sum_j sqrt(Var[P_j]) sqrt(Var[prod_{j'<j} smoothed P_{j'} prod_{j'>j} P_{j'}])`.
-/
def listProductReplacementHybridVarianceAux {Ω : Type*} [Fintype Ω]
    (P : FiniteProbabilityMass Ω) (pref : Ω → ℝ) :
    List ℝ → List (Ω → ℝ) → List (Ω → ℝ) → ℝ
  | [], [], [] => 0
  | v :: vs, _a :: as, b :: bs =>
      Real.sqrt v *
        Real.sqrt (P.secondMoment fun ω : Ω =>
          pref ω * listPointwiseProduct as ω) +
        listProductReplacementHybridVarianceAux P
          (fun ω => pref ω * b ω) vs as bs
  | _, _, _ => 0

/--
Recursive coordinate smoothing condition for the list form of
Mossel's Lemma 6.2.

The head condition says that the current replacement has `L²` error at most
`eps * sqrt(v)`, where `v` is the variance budget assigned to that factor.
-/
def listProductReplacementSqrtDiffLeAux {Ω : Type*} [Fintype Ω]
    (P : FiniteProbabilityMass Ω) (eps : ℝ) :
    List ℝ → List (Ω → ℝ) → List (Ω → ℝ) → Prop
  | [], [], [] => True
  | v :: vs, a :: as, b :: bs =>
      Real.sqrt (P.secondMoment fun ω : Ω => a ω - b ω) ≤
          eps * Real.sqrt v ∧
        listProductReplacementSqrtDiffLeAux P eps vs as bs
  | _, _, _ => False

/--
Pointwise ordered telescoping estimate for replacing one product by another.
This is the algebraic heart of Mossel's Lemma 6.2.
-/
theorem abs_prefix_listPointwiseProduct_sub_le_replacementErrorAux
    {Ω : Type*} (pref : Ω → ℝ) :
    ∀ {A B : List (Ω → ℝ)}, A.length = B.length → ∀ ω : Ω,
      |pref ω * listPointwiseProduct A ω -
          pref ω * listPointwiseProduct B ω|
        ≤ listProductReplacementErrorAux pref A B ω := by
  intro A
  revert pref
  induction A with
  | nil =>
      intro pref B hlen ω
      cases B with
      | nil =>
          simp [listProductReplacementErrorAux]
      | cons b bs =>
          simp at hlen
  | cons a as ih =>
      intro pref B hlen ω
      cases B with
      | nil =>
          simp at hlen
      | cons b bs =>
          have hlen_tail : as.length = bs.length := Nat.succ.inj hlen
          have htail :=
            ih (fun ω : Ω => pref ω * b ω) hlen_tail ω
          have hsplit :
              pref ω * listPointwiseProduct (a :: as) ω -
                  pref ω * listPointwiseProduct (b :: bs) ω =
                pref ω * (a ω - b ω) * listPointwiseProduct as ω +
                  ((pref ω * b ω) * listPointwiseProduct as ω -
                    (pref ω * b ω) * listPointwiseProduct bs ω) := by
            simp [mul_assoc]
            ring
          calc
            |pref ω * listPointwiseProduct (a :: as) ω -
                pref ω * listPointwiseProduct (b :: bs) ω|
                =
              |pref ω * (a ω - b ω) * listPointwiseProduct as ω +
                  ((pref ω * b ω) * listPointwiseProduct as ω -
                    (pref ω * b ω) * listPointwiseProduct bs ω)| := by
                rw [hsplit]
            _ ≤
              |pref ω * (a ω - b ω) * listPointwiseProduct as ω| +
                |(pref ω * b ω) * listPointwiseProduct as ω -
                  (pref ω * b ω) * listPointwiseProduct bs ω| :=
                abs_add_le _ _
            _ ≤
              |pref ω * (a ω - b ω)| * |listPointwiseProduct as ω| +
                listProductReplacementErrorAux
                  (fun ω : Ω => pref ω * b ω) as bs ω := by
                refine add_le_add ?_ ?_
                · rw [abs_mul]
                · simpa [mul_assoc] using htail
            _ =
              listProductReplacementErrorAux pref (a :: as) (b :: bs) ω := by
                rfl

/--
Pointwise product perturbation for `[0,1]`-valued factors.  This is the
deterministic algebraic part of the bounded case of Mossel's
Lemma 6.2.
-/
theorem abs_pointwiseProduct_sub_le_sum_abs_of_mem_Icc
    {Ω : Type*} {k : ℕ} (A B : Fin k → Ω → ℝ)
    (hA : ∀ j : Fin k, ∀ ω : Ω, 0 ≤ A j ω ∧ A j ω ≤ 1)
    (hB : ∀ j : Fin k, ∀ ω : Ω, 0 ≤ B j ω ∧ B j ω ≤ 1)
    (ω : Ω) :
    |pointwiseProduct A ω - pointwiseProduct B ω|
      ≤ ∑ j : Fin k, |A j ω - B j ω| := by
  exact abs_finset_prod_sub_prod_le_sum_abs_sub_of_mem_Icc
    (s := (Finset.univ : Finset (Fin k)))
    (u := fun j : Fin k => A j ω)
    (v := fun j : Fin k => B j ω)
    (fun j _hj => hA j ω)
    (fun j _hj => hB j ω)

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

/--
The averaged hybrid replacement error is bounded by the corresponding
second-moment expression.  Each term is just Cauchy-Schwarz applied to the
current replacement error and the remaining suffix product.
-/
theorem avg_listProductReplacementErrorAux_le_secondMomentBoundAux
    (P : FiniteProbabilityMass Ω) (pref : Ω → ℝ) :
    ∀ {A B : List (Ω → ℝ)}, A.length = B.length →
      P.avg (listProductReplacementErrorAux pref A B)
        ≤ listProductReplacementSecondMomentBoundAux P pref A B := by
  intro A
  revert pref
  induction A with
  | nil =>
      intro pref B hlen
      cases B with
      | nil =>
          simp [listProductReplacementErrorAux,
            listProductReplacementSecondMomentBoundAux,
            Probability.FiniteProbabilityMass.avg_const]
      | cons b bs =>
          simp at hlen
  | cons a as ih =>
      intro pref B hlen
      cases B with
      | nil =>
          simp at hlen
      | cons b bs =>
          have hlen_tail : as.length = bs.length := Nat.succ.inj hlen
          have hterm :
              P.avg (fun ω : Ω =>
                  |pref ω * (a ω - b ω)| *
                    |listPointwiseProduct as ω|)
                ≤
              Real.sqrt
                    (P.secondMoment fun ω : Ω => pref ω * (a ω - b ω)) *
                Real.sqrt (P.secondMoment (listPointwiseProduct as)) := by
            have hcs :=
              avg_abs_mul_le_sqrt_secondMoment_mul_sqrt_secondMoment P
                (fun ω : Ω => pref ω * (a ω - b ω))
                (listPointwiseProduct as)
            simpa [abs_mul] using hcs
          have htail :=
            ih (fun ω : Ω => pref ω * b ω) hlen_tail
          calc
            P.avg (listProductReplacementErrorAux pref (a :: as) (b :: bs))
                =
              P.avg (fun ω : Ω =>
                  |pref ω * (a ω - b ω)| *
                    |listPointwiseProduct as ω|) +
                P.avg
                  (listProductReplacementErrorAux
                    (fun ω : Ω => pref ω * b ω) as bs) := by
                change P.avg (fun ω : Ω =>
                    |pref ω * (a ω - b ω)| *
                      |listPointwiseProduct as ω| +
                        listProductReplacementErrorAux
                          (fun ω : Ω => pref ω * b ω) as bs ω)
                  =
                  P.avg (fun ω : Ω =>
                    |pref ω * (a ω - b ω)| *
                      |listPointwiseProduct as ω|) +
                    P.avg
                      (listProductReplacementErrorAux
                        (fun ω : Ω => pref ω * b ω) as bs)
                rw [Probability.FiniteProbabilityMass.avg_add]
            _ ≤
              Real.sqrt
                    (P.secondMoment fun ω : Ω => pref ω * (a ω - b ω)) *
                Real.sqrt (P.secondMoment (listPointwiseProduct as)) +
                  listProductReplacementSecondMomentBoundAux P
                    (fun ω : Ω => pref ω * b ω) as bs :=
                add_le_add hterm htail
            _ =
              listProductReplacementSecondMomentBoundAux P pref
                (a :: as) (b :: bs) := by
                rfl

/--
Ordered-hybrid product replacement estimate in the Cauchy-Schwarz form displayed in
Mossel's Lemma 6.2.

This is the finite list version of Lemma 6.2
before substituting the correlation/smoothing
estimate for each factor.  It follows the paper's hybrid path: earlier factors
have already been replaced by the `B` list, while later factors remain from
the `A` list.
-/
theorem abs_avg_prefix_listPointwiseProduct_sub_le_paperBoundAux
    (P : FiniteProbabilityMass Ω) (pref : Ω → ℝ) :
    ∀ {A B : List (Ω → ℝ)}, A.length = B.length →
      |P.avg (fun ω : Ω => pref ω * listPointwiseProduct A ω) -
          P.avg (fun ω : Ω => pref ω * listPointwiseProduct B ω)|
        ≤ listProductReplacementPaperBoundAux P pref A B := by
  intro A
  revert pref
  induction A with
  | nil =>
      intro pref B hlen
      cases B with
      | nil =>
          simp [listProductReplacementPaperBoundAux]
      | cons b bs =>
          simp at hlen
  | cons a as ih =>
      intro pref B hlen
      cases B with
      | nil =>
          simp at hlen
      | cons b bs =>
          have hlen_tail : as.length = bs.length := Nat.succ.inj hlen
          let current : Ω → ℝ := fun ω =>
            (a ω - b ω) * (pref ω * listPointwiseProduct as ω)
          let tailA : Ω → ℝ := fun ω =>
            (pref ω * b ω) * listPointwiseProduct as ω
          let tailB : Ω → ℝ := fun ω =>
            (pref ω * b ω) * listPointwiseProduct bs ω
          have hsplit :
              P.avg (fun ω : Ω => pref ω * listPointwiseProduct (a :: as) ω) -
                  P.avg (fun ω : Ω => pref ω * listPointwiseProduct (b :: bs) ω)
                =
              P.avg current + (P.avg tailA - P.avg tailB) := by
            calc
              P.avg (fun ω : Ω => pref ω * listPointwiseProduct (a :: as) ω) -
                  P.avg (fun ω : Ω => pref ω * listPointwiseProduct (b :: bs) ω)
                  =
                P.avg (fun ω : Ω =>
                  pref ω * listPointwiseProduct (a :: as) ω -
                    pref ω * listPointwiseProduct (b :: bs) ω) := by
                  rw [avg_sub]
              _ =
                P.avg (fun ω : Ω => current ω + (tailA ω - tailB ω)) := by
                  congr 1
                  funext ω
                  simp [current, tailA, tailB, mul_assoc]
                  ring
              _ = P.avg current + P.avg (fun ω : Ω => tailA ω - tailB ω) := by
                  rw [Probability.FiniteProbabilityMass.avg_add]
              _ = P.avg current + (P.avg tailA - P.avg tailB) := by
                  rw [avg_sub]
          have hcurrent :
              |P.avg current|
                ≤
              Real.sqrt (P.secondMoment fun ω : Ω => a ω - b ω) *
                Real.sqrt (P.secondMoment fun ω : Ω =>
                  pref ω * listPointwiseProduct as ω) := by
            exact (abs_avg_le_avg_abs P current).trans
              (by
                simpa [current, abs_mul, mul_comm, mul_left_comm, mul_assoc] using
                  avg_abs_mul_le_sqrt_secondMoment_mul_sqrt_secondMoment P
                    (fun ω : Ω => a ω - b ω)
                    (fun ω : Ω => pref ω * listPointwiseProduct as ω))
          have htail :
              |P.avg tailA - P.avg tailB|
                ≤ listProductReplacementPaperBoundAux P
                    (fun ω : Ω => pref ω * b ω) as bs := by
            simpa [tailA, tailB] using
              ih (fun ω : Ω => pref ω * b ω) hlen_tail
          calc
            |P.avg (fun ω : Ω => pref ω * listPointwiseProduct (a :: as) ω) -
                P.avg (fun ω : Ω => pref ω * listPointwiseProduct (b :: bs) ω)|
                =
              |P.avg current + (P.avg tailA - P.avg tailB)| := by
                rw [hsplit]
            _ ≤ |P.avg current| + |P.avg tailA - P.avg tailB| :=
                abs_add_le _ _
            _ ≤
              Real.sqrt (P.secondMoment fun ω : Ω => a ω - b ω) *
                Real.sqrt (P.secondMoment fun ω : Ω =>
                  pref ω * listPointwiseProduct as ω) +
                listProductReplacementPaperBoundAux P
                  (fun ω : Ω => pref ω * b ω) as bs :=
                add_le_add hcurrent htail
            _ =
              listProductReplacementPaperBoundAux P pref (a :: as) (b :: bs) := by
                rfl

/--
List form of the Lemma 6.2 replacement estimate.  It bounds the change
in the expectation of a product by the sum of Cauchy-Schwarz replacement terms
for the ordered hybrid path from `A` to `B`.
-/
theorem abs_avg_listPointwiseProduct_sub_le_secondMomentBoundAux
    (P : FiniteProbabilityMass Ω) {A B : List (Ω → ℝ)}
    (hlen : A.length = B.length) :
    |P.avg (listPointwiseProduct A) - P.avg (listPointwiseProduct B)|
      ≤ listProductReplacementSecondMomentBoundAux P (fun _ω : Ω => 1) A B := by
  rw [← avg_sub]
  exact (abs_avg_le_avg_abs P
      (fun ω : Ω => listPointwiseProduct A ω - listPointwiseProduct B ω)).trans
    ((P.avg_le_of_pointwise fun ω => by
      have hpoint :=
        abs_prefix_listPointwiseProduct_sub_le_replacementErrorAux
          (fun _ω : Ω => 1) hlen ω
      simpa using hpoint).trans
      (avg_listProductReplacementErrorAux_le_secondMomentBoundAux P
        (fun _ω : Ω => 1) hlen))

/--
List form of the Lemma 6.2 ordered hybrid estimate, with the Cauchy-Schwarz terms of
`listProductReplacementPaperBoundAux`.
-/
theorem abs_avg_listPointwiseProduct_sub_le_paperBoundAux
    (P : FiniteProbabilityMass Ω) {A B : List (Ω → ℝ)}
    (hlen : A.length = B.length) :
    |P.avg (listPointwiseProduct A) - P.avg (listPointwiseProduct B)|
      ≤ listProductReplacementPaperBoundAux P (fun _ω : Ω => 1) A B := by
  simpa using
    abs_avg_prefix_listPointwiseProduct_sub_le_paperBoundAux
      P (fun _ω : Ω => 1) hlen

/--
Substitute coordinate `L²` smoothing estimates into the ordered-hybrid
Cauchy-Schwarz bound.

This is the finite recursive form of the displayed conclusion of
Mossel's Lemma 6.2 after the one-coordinate
estimate has supplied
`‖P_j - T_{1-γ} P_j‖₂ ≤ eps sqrt(Var[P_j])`.
-/
theorem listProductReplacementPaperBoundAux_le_mul_hybridVarianceAux
    (P : FiniteProbabilityMass Ω) (eps : ℝ) (pref : Ω → ℝ) :
    ∀ {V : List ℝ} {A B : List (Ω → ℝ)},
      A.length = B.length → A.length = V.length →
      listProductReplacementSqrtDiffLeAux P eps V A B →
      listProductReplacementPaperBoundAux P pref A B
        ≤ eps * listProductReplacementHybridVarianceAux P pref V A B := by
  intro V
  revert pref
  induction V with
  | nil =>
      intro pref A B hlen hvlen hdiff
      cases A with
      | nil =>
          cases B with
          | nil =>
              simp [listProductReplacementPaperBoundAux,
                listProductReplacementHybridVarianceAux]
          | cons b bs =>
              simp at hlen
      | cons a as =>
          simp at hvlen
  | cons v vs ih =>
      intro pref A B hlen hvlen hdiff
      cases A with
      | nil =>
          simp at hvlen
      | cons a as =>
          cases B with
          | nil =>
              simp at hlen
          | cons b bs =>
              have hlen_tail : as.length = bs.length := Nat.succ.inj hlen
              have hvlen_tail : as.length = vs.length := Nat.succ.inj hvlen
              rcases hdiff with ⟨hdiff_head, hdiff_tail⟩
              have hterm :
                  Real.sqrt (P.secondMoment fun ω : Ω => a ω - b ω) *
                      Real.sqrt (P.secondMoment fun ω : Ω =>
                        pref ω * listPointwiseProduct as ω)
                    ≤
                  (eps * Real.sqrt v) *
                      Real.sqrt (P.secondMoment fun ω : Ω =>
                        pref ω * listPointwiseProduct as ω) := by
                exact mul_le_mul_of_nonneg_right hdiff_head
                  (Real.sqrt_nonneg _)
              have htail :
                  listProductReplacementPaperBoundAux P
                      (fun ω : Ω => pref ω * b ω) as bs
                    ≤
                  eps *
                    listProductReplacementHybridVarianceAux P
                      (fun ω : Ω => pref ω * b ω) vs as bs :=
                ih (fun ω : Ω => pref ω * b ω) hlen_tail hvlen_tail hdiff_tail
              calc
                listProductReplacementPaperBoundAux P pref (a :: as) (b :: bs)
                    =
                  Real.sqrt (P.secondMoment fun ω : Ω => a ω - b ω) *
                      Real.sqrt (P.secondMoment fun ω : Ω =>
                        pref ω * listPointwiseProduct as ω) +
                    listProductReplacementPaperBoundAux P
                      (fun ω : Ω => pref ω * b ω) as bs := by
                    rfl
                _ ≤
                  (eps * Real.sqrt v) *
                      Real.sqrt (P.secondMoment fun ω : Ω =>
                        pref ω * listPointwiseProduct as ω) +
                    eps *
                      listProductReplacementHybridVarianceAux P
                        (fun ω : Ω => pref ω * b ω) vs as bs :=
                    add_le_add hterm htail
                _ =
                  eps *
                    listProductReplacementHybridVarianceAux P pref
                      (v :: vs) (a :: as) (b :: bs) := by
                    rw [listProductReplacementHybridVarianceAux]
                    ring

/--
Prefix form of Mossel's Lemma 6.2 with the
coordinate smoothing estimates already substituted.
-/
theorem abs_avg_prefix_listPointwiseProduct_sub_le_mul_hybridVarianceAux
    (P : FiniteProbabilityMass Ω) (eps : ℝ) (pref : Ω → ℝ)
    {V : List ℝ} {A B : List (Ω → ℝ)}
    (hlen : A.length = B.length) (hvlen : A.length = V.length)
    (hdiff : listProductReplacementSqrtDiffLeAux P eps V A B) :
    |P.avg (fun ω : Ω => pref ω * listPointwiseProduct A ω) -
        P.avg (fun ω : Ω => pref ω * listPointwiseProduct B ω)|
      ≤ eps * listProductReplacementHybridVarianceAux P pref V A B := by
  exact (abs_avg_prefix_listPointwiseProduct_sub_le_paperBoundAux
      P pref hlen).trans
    (listProductReplacementPaperBoundAux_le_mul_hybridVarianceAux
      P eps pref hlen hvlen hdiff)

/--
List form of the displayed conclusion of Mossel's Lemma 6.2
with coordinate smoothing estimates substituted.
-/
theorem abs_avg_listPointwiseProduct_sub_le_mul_hybridVarianceAux
    (P : FiniteProbabilityMass Ω) (eps : ℝ)
    {V : List ℝ} {A B : List (Ω → ℝ)}
    (hlen : A.length = B.length) (hvlen : A.length = V.length)
    (hdiff : listProductReplacementSqrtDiffLeAux P eps V A B) :
    |P.avg (listPointwiseProduct A) - P.avg (listPointwiseProduct B)|
      ≤ eps *
        listProductReplacementHybridVarianceAux P (fun _ω : Ω => 1) V A B := by
  simpa using
    abs_avg_prefix_listPointwiseProduct_sub_le_mul_hybridVarianceAux
      P eps (fun _ω : Ω => 1) hlen hvlen hdiff

/--
Expected product-smoothing error for `[0,1]`-valued factors, controlled by
the coordinate `L²` errors.  This is the bounded product form of
Lemma 6.2: the product perturbation is averaged, then each absolute
coordinate error is estimated by Cauchy-Schwarz.
-/
theorem abs_avg_pointwiseProduct_sub_le_sum_sqrt_secondMoment_of_mem_Icc
    (P : FiniteProbabilityMass Ω) {k : ℕ}
    (A B : Fin k → Ω → ℝ)
    (hA : ∀ j : Fin k, ∀ ω : Ω, 0 ≤ A j ω ∧ A j ω ≤ 1)
    (hB : ∀ j : Fin k, ∀ ω : Ω, 0 ≤ B j ω ∧ B j ω ≤ 1) :
    |P.avg (pointwiseProduct A) - P.avg (pointwiseProduct B)|
      ≤ ∑ j : Fin k,
        Real.sqrt (P.secondMoment fun ω : Ω => A j ω - B j ω) := by
  rw [← avg_sub]
  exact (abs_avg_le_avg_abs P
      (fun ω : Ω => pointwiseProduct A ω - pointwiseProduct B ω)).trans
    ((P.avg_le_of_pointwise fun ω =>
      abs_pointwiseProduct_sub_le_sum_abs_of_mem_Icc A B hA hB ω).trans
      ((avg_finset_sum P (Finset.univ : Finset (Fin k))
        (fun ω : Ω => fun j : Fin k => |A j ω - B j ω|)).le.trans
        (Finset.sum_le_sum fun j _hj =>
          avg_abs_le_sqrt_secondMoment P (fun ω : Ω => A j ω - B j ω))))

/--
Bounded product form of Mossel's Lemma 6.2 after
substituting per-coordinate `L²` smoothing estimates.

If each factor replacement has `L²` error at most `eps * sqrt(V j)`, then the
product expectation changes by at most `eps * sum_j sqrt(V j)`.
-/
theorem abs_avg_pointwiseProduct_sub_le_mul_sum_sqrt_variance_of_mem_Icc
    (P : FiniteProbabilityMass Ω) {k : ℕ}
    (A B : Fin k → Ω → ℝ) (V : Fin k → ℝ) (eps : ℝ)
    (hA : ∀ j : Fin k, ∀ ω : Ω, 0 ≤ A j ω ∧ A j ω ≤ 1)
    (hB : ∀ j : Fin k, ∀ ω : Ω, 0 ≤ B j ω ∧ B j ω ≤ 1)
    (hdiff : ∀ j : Fin k,
      Real.sqrt (P.secondMoment fun ω : Ω => A j ω - B j ω) ≤
        eps * Real.sqrt (V j)) :
    |P.avg (pointwiseProduct A) - P.avg (pointwiseProduct B)|
      ≤ eps * ∑ j : Fin k, Real.sqrt (V j) := by
  calc
    |P.avg (pointwiseProduct A) - P.avg (pointwiseProduct B)|
        ≤ ∑ j : Fin k,
          Real.sqrt (P.secondMoment fun ω : Ω => A j ω - B j ω) :=
          abs_avg_pointwiseProduct_sub_le_sum_sqrt_secondMoment_of_mem_Icc
            P A B hA hB
    _ ≤ ∑ j : Fin k, eps * Real.sqrt (V j) :=
          Finset.sum_le_sum fun j _hj => hdiff j
    _ = eps * ∑ j : Fin k, Real.sqrt (V j) := by
          rw [Finset.mul_sum]

end FiniteProbabilityMass

end

end Invariance.Mossel
