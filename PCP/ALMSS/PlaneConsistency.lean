import PCP.ALMSS.BivariateStitch
import PCP.ALMSS.LineLocal
import PCP.ALMSS.Strong
import Probability.Events.Bounds

/-!
# Plane consistency: the corrected table is line-low-degree (ALMSS Appendix A)

This file proves that when the best line oracle has small line-point failure rate `δ` and `|F|`
is large, the corrected table `fhat` (the plurality of the best line polynomials' basepoint
values) has degree `≤ r` on every affine line (`fhat_isLineLowDegree`). Combined with
`almss_strong`, this gives the strong form of Theorem 65 of Arora–Lund–Motwani–Sudan–Szegedy
(ALMSS), `almss_strong_unconditional`.

Following ALMSS, the argument applies the bivariate stitching `bivariate_stitch` to random
affine planes `Π(s,t) = x + s·h₁ + t·h₂`, whose rows and columns are lines in `F^m`:

* averaging identities express the average row and column distance of a random plane in terms
  of `δ`, using measure-preserving reparameterizations of the sample space;
* Corollary 70 (`candidate_point_consistency` and its bestness variants): on a plane whose table
  is close to its row and column candidates, the two candidates agree at a corner;
* Lemma 71 (`linePoly_intersection_consistency`): for fixed `x` and `t₀`, the best polynomials
  of the lines `(x + t₀·h₁, h₂)` and `(x, h₁)` agree at their common point for most `(h₁, h₂)`;
* Corollary 72 (`fhat_linePoly_agreement`): `fhat` at `x + t·h` agrees with the best polynomial
  of the line `(x, h)` at `t` for most `h`;
* Lemma 73 (`fhat_bestLineOracle_self_zero`): using a hybrid plane table whose `z = 0` column is
  `fhat`, `fhat x` equals the basepoint value of the best polynomial for `fhat` on every line
  through `x`.
-/

namespace PCP.ALMSS
section

open Probability

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

/-- The plane table `A(s,t) = f(x + s·h₁ + t·h₂)` over `F²`, the restriction of `f`
to the affine plane spanned by directions `h₁, h₂` at base point `x`. -/
def planeTable (f : (Fin m → F) → F) (x h₁ h₂ : Fin m → F) : F → F → F :=
  fun s t => f (lineMap (lineMap x h₁ s) h₂ t)

omit [Fintype F] [DecidableEq F] in
/-- Row `s` of the plane is the restriction of `f` to the line through `x + s·h₁` in
direction `h₂`. -/
theorem planeTable_row (f : (Fin m → F) → F) (x h₁ h₂ : Fin m → F) (s : F) :
    (fun t => planeTable f x h₁ h₂ s t) = lineRestr f (lineMap x h₁ s) h₂ := rfl

omit [Fintype F] [DecidableEq F] in
/-- Column `t` of the plane is the restriction of `f` to the line through `x + t·h₂`
in direction `h₁`. -/
theorem planeTable_col (f : (Fin m → F) → F) (x h₁ h₂ : Fin m → F) (t : F) :
    (fun s => planeTable f x h₁ h₂ s t) = lineRestr f (lineMap x h₂ t) h₁ := by
  funext s
  show f (lineMap (lineMap x h₁ s) h₂ t) = f (lineMap (lineMap x h₂ t) h₁ s)
  congr 1
  funext i
  simp only [lineMap]
  ring

/-- The row-best polynomial of the plane is the best polynomial of the row line. -/
theorem planeTable_rowPoly (f : (Fin m → F) → F) (x h₁ h₂ : Fin m → F) (r : ℕ) (s : F) :
    rowPoly (planeTable f x h₁ h₂) r s = bestPoly (lineRestr f (lineMap x h₁ s) h₂) r := by
  show bestPoly (fun t => planeTable f x h₁ h₂ s t) r = _
  rw [planeTable_row]

/-- The column-best polynomial of the plane is the best polynomial of the column line. -/
theorem planeTable_colPoly (f : (Fin m → F) → F) (x h₁ h₂ : Fin m → F) (r : ℕ) (t : F) :
    colPoly (planeTable f x h₁ h₂) r t = bestPoly (lineRestr f (lineMap x h₂ t) h₁) r := by
  show bestPoly (fun s => planeTable f x h₁ h₂ s t) r = _
  rw [planeTable_col]

/-- Failure rate of the best degree-`≤r` polynomial on the line `(x,h)`:
`Pr_t[f(x+t·h) ≠ ρ(t)]` where `ρ = bestPoly` of the line restriction. -/
def bestLineFail (f : (Fin m → F) → F) (r : ℕ) (x h : Fin m → F) : ℝ :=
  eventProb (fun t : F =>
    lineRestr f x h t ≠ (bestPoly (lineRestr f x h) r).eval t)

/-- The row-failure of the plane is the average, over rows `s`, of the best-poly
failure on the row line through `x + s·h₁`. -/
theorem dist2_plane_rowFail (f : (Fin m → F) → F) (x h₁ h₂ : Fin m → F) (r : ℕ) :
    dist2 (planeTable f x h₁ h₂) (Rtab (planeTable f x h₁ h₂) r)
      = Probability.avg (fun s => bestLineFail f r (lineMap x h₁ s) h₂) := by
  rw [dist2, eventProb_prod_eq_avg_right]
  congr 1

/-- The column-failure of the plane is the average, over columns `t`, of the best-poly
failure on the column line through `x + t·h₂`. -/
theorem dist2_plane_colFail (f : (Fin m → F) → F) (x h₁ h₂ : Fin m → F) (r : ℕ) :
    dist2 (planeTable f x h₁ h₂) (Ktab (planeTable f x h₁ h₂) r)
      = Probability.avg (fun t => bestLineFail f r (lineMap x h₂ t) h₁) := by
  rw [dist2, eventProb_prod_eq_avg_left]
  congr 1
  funext t
  rw [bestLineFail]
  congr 1
  funext s
  show (planeTable f x h₁ h₂ s t ≠ (colPoly (planeTable f x h₁ h₂) r t).eval s)
     = (lineRestr f (lineMap x h₂ t) h₁ s
        ≠ (bestPoly (lineRestr f (lineMap x h₂ t) h₁) r).eval s)
  rw [show planeTable f x h₁ h₂ s t
      = lineRestr f (lineMap x h₂ t) h₁ s from congrFun (planeTable_col f x h₁ h₂ t) s,
    planeTable_colPoly]

/-- The global best-line failure rate: `Pr_{z,w,t}[ f(z+t·w) ≠ ρ_{z,w}(t) ]` for the
direct best polynomials `ρ_{z,w} = bestPoly (lineRestr f z w)`. -/
def globalBestLineFail (f : (Fin m → F) → F) (r : ℕ) : ℝ :=
  eventProb (fun p : ((Fin m → F) × (Fin m → F)) × F =>
    f (lineMap p.1.1 p.1.2 p.2) ≠ (bestPoly (lineRestr f p.1.1 p.1.2) r).eval p.2)

/-- The average, over random planes `(x,h₁,h₂)`, of the plane's row-distance. -/
def planeRowFailAvg (f : (Fin m → F) → F) (r : ℕ) : ℝ :=
  Probability.avg (fun a : (Fin m → F) × (Fin m → F) × (Fin m → F) =>
    dist2 (planeTable f a.1 a.2.1 a.2.2) (Rtab (planeTable f a.1 a.2.1 a.2.2) r))

/-- The measure-preserving reindex `(x,h₁,h₂,s,t) ↦ ((x+s·h₁, h₂, t), (h₁, s))` taking
the random-plane row sample to a random line sample (with `(h₁,s)` as dummy factors). -/
def planeShearEquiv (m : ℕ) :
    (((Fin m → F) × (Fin m → F) × (Fin m → F)) × (F × F))
      ≃ ((((Fin m → F) × (Fin m → F)) × F) × ((Fin m → F) × F)) where
  toFun p := (((lineMap p.1.1 p.1.2.1 p.2.1, p.1.2.2), p.2.2), (p.1.2.1, p.2.1))
  invFun q := ((fun i => q.1.1.1 i - q.2.2 * q.2.1 i, q.2.1, q.1.1.2), (q.2.2, q.1.2))
  left_inv := fun ⟨⟨x, h₁, h₂⟩, s, t⟩ => by
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    funext i; simp only [lineMap]; ring
  right_inv := fun ⟨⟨⟨z, w⟩, t⟩, h₁, s⟩ => by
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) rfl
    funext i; simp only [lineMap]; ring

/-- **Row averaging.** The average plane row-distance equals the global best-line failure
rate. -/
theorem avg_plane_rowFail (f : (Fin m → F) → F) (r : ℕ) :
    planeRowFailAvg f r = globalBestLineFail f r := by
  have hbig : planeRowFailAvg f r
      = eventProb (fun p : ((Fin m → F) × (Fin m → F) × (Fin m → F)) × (F × F) =>
          planeTable f p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2
            ≠ Rtab (planeTable f p.1.1 p.1.2.1 p.1.2.2) r p.2.1 p.2.2) := by
    rw [planeRowFailAvg, eventProb_prod_eq_avg_right]; rfl
  have hiff : ∀ p : ((Fin m → F) × (Fin m → F) × (Fin m → F)) × (F × F),
      (planeTable f p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2
        ≠ Rtab (planeTable f p.1.1 p.1.2.1 p.1.2.2) r p.2.1 p.2.2)
      ↔ (f (lineMap (planeShearEquiv m p).1.1.1 (planeShearEquiv m p).1.1.2 (planeShearEquiv m p).1.2)
          ≠ (bestPoly (lineRestr f (planeShearEquiv m p).1.1.1 (planeShearEquiv m p).1.1.2) r).eval
              (planeShearEquiv m p).1.2) := by
    rintro ⟨⟨x, h₁, h₂⟩, s, t⟩
    show (f (lineMap (lineMap x h₁ s) h₂ t) ≠ (rowPoly (planeTable f x h₁ h₂) r s).eval t)
       ↔ (f (lineMap (lineMap x h₁ s) h₂ t)
          ≠ (bestPoly (lineRestr f (lineMap x h₁ s) h₂) r).eval t)
    rw [planeTable_rowPoly]
  rw [hbig, globalBestLineFail,
    eventProb_equiv (planeShearEquiv m) _
      (fun q : (((Fin m → F) × (Fin m → F)) × F) × ((Fin m → F) × F) =>
        f (lineMap q.1.1.1 q.1.1.2 q.1.2) ≠ (bestPoly (lineRestr f q.1.1.1 q.1.1.2) r).eval q.1.2)
      hiff]
  exact eventProb_prod_fst (fun p : ((Fin m → F) × (Fin m → F)) × F =>
    f (lineMap p.1.1 p.1.2 p.2) ≠ (bestPoly (lineRestr f p.1.1 p.1.2) r).eval p.2)

private theorem avg_mono' {Ω : Type*} [Fintype Ω] {a b : Ω → ℝ} (h : ∀ ω, a ω ≤ b ω) :
    Probability.avg a ≤ Probability.avg b :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

/-- Scalar factors out of the uniform average. -/
private theorem avg_const_mul {Ω : Type*} [Fintype Ω] (c : ℝ) (g : Ω → ℝ) :
    Probability.avg (fun x => c * g x) = c * Probability.avg g := by
  unfold Probability.avg; rw [← Finset.mul_sum, mul_div_assoc]

/-- Reindexing a finite average by a self-equivalence. -/
theorem avg_comp_equiv {Ω : Type*} [Fintype Ω] (e : Ω ≃ Ω) (g : Ω → ℝ) :
    Probability.avg (fun a => g (e a)) = Probability.avg g := by
  rw [Probability.avg, Probability.avg]
  congr 1
  exact Fintype.sum_equiv e (fun a => g (e a)) g (fun a => rfl)

/-- Fubini for finite averages. -/
theorem avg_swap {A B : Type*} [Fintype A] [Fintype B] (g : A → B → ℝ) :
    Probability.avg (fun a => Probability.avg (fun b => g a b))
      = Probability.avg (fun b => Probability.avg (fun a => g a b)) := by
  simp only [Probability.avg]
  rw [← Finset.sum_div, ← Finset.sum_div, div_div, div_div, Finset.sum_comm, mul_comm]

/-- The global best-line failure rate is at most the line-point failure rate of
`bestLineOracle`, because `bestPoly` maximises agreement on each line. -/
theorem globalBestLineFail_le (f : (Fin m → F) → F) (r : ℕ) :
    globalBestLineFail f r ≤ lineFailRate f (bestLineOracle f r) := by
  rw [globalBestLineFail, lineFailRate, eventProb_prod_eq_avg_right, eventProb_prod_eq_avg_right]
  refine avg_mono' (fun l => ?_)
  have hcard : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [show (fun t : F => f (lineMap l.1 l.2 t) ≠ (bestPoly (lineRestr f l.1 l.2) r).eval t)
        = (fun t : F => (bestPoly (lineRestr f l.1 l.2) r).eval t ≠ f (lineMap l.1 l.2 t)) from
      funext fun t => propext ne_comm,
    eventProb_eval_ne_eq (fun t => f (lineMap l.1 l.2 t)) (bestPoly (lineRestr f l.1 l.2) r),
    eventProb_eval_ne_eq (fun t => f (lineMap l.1 l.2 t)) (bestLineOracle f r l)]
  have hge : (agreeCount (fun t => f (lineMap l.1 l.2 t)) (bestLineOracle f r l) : ℝ)
      ≤ (agreeCount (fun t => f (lineMap l.1 l.2 t))
            (bestPoly (lineRestr f l.1 l.2) r) : ℝ) := by
    exact_mod_cast agreeCount_le_bestPoly (fun t => f (lineMap l.1 l.2 t)) r
      (bestLineOracle f r l) (bestLineOracle_degreeLE f r l)
  have := div_le_div_of_nonneg_right hge (le_of_lt hcard)
  linarith

/-- The average plane row-distance is at most the line-test failure rate `δ`. -/
theorem planeRowFailAvg_le (f : (Fin m → F) → F) (r : ℕ) :
    planeRowFailAvg f r ≤ lineFailRate f (bestLineOracle f r) := by
  rw [avg_plane_rowFail]; exact globalBestLineFail_le f r

/-- The average, over random planes, of the plane's column-distance. -/
def planeColFailAvg (f : (Fin m → F) → F) (r : ℕ) : ℝ :=
  Probability.avg (fun a : (Fin m → F) × (Fin m → F) × (Fin m → F) =>
    dist2 (planeTable f a.1 a.2.1 a.2.2) (Ktab (planeTable f a.1 a.2.1 a.2.2) r))

/-- The column reindex `(x,h₁,h₂,s,t) ↦ ((x+t·h₂, h₁, s), (h₂, t))`. -/
def planeShearEquivCol (m : ℕ) :
    (((Fin m → F) × (Fin m → F) × (Fin m → F)) × (F × F))
      ≃ ((((Fin m → F) × (Fin m → F)) × F) × ((Fin m → F) × F)) where
  toFun p := (((lineMap p.1.1 p.1.2.2 p.2.2, p.1.2.1), p.2.1), (p.1.2.2, p.2.2))
  invFun q := ((fun i => q.1.1.1 i - q.2.2 * q.2.1 i, q.1.1.2, q.2.1), (q.1.2, q.2.2))
  left_inv := fun ⟨⟨x, h₁, h₂⟩, s, t⟩ => by
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    funext i; simp only [lineMap]; ring
  right_inv := fun ⟨⟨⟨z, h₁⟩, s⟩, h₂, t⟩ => by
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) rfl
    funext i; simp only [lineMap]; ring

/-- **Averaging (column).**  The average plane column-distance equals the global
best-line failure rate. -/
theorem avg_plane_colFail (f : (Fin m → F) → F) (r : ℕ) :
    planeColFailAvg f r = globalBestLineFail f r := by
  have hbig : planeColFailAvg f r
      = eventProb (fun p : ((Fin m → F) × (Fin m → F) × (Fin m → F)) × (F × F) =>
          planeTable f p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2
            ≠ Ktab (planeTable f p.1.1 p.1.2.1 p.1.2.2) r p.2.1 p.2.2) := by
    rw [planeColFailAvg, eventProb_prod_eq_avg_right]; rfl
  have hiff : ∀ p : ((Fin m → F) × (Fin m → F) × (Fin m → F)) × (F × F),
      (planeTable f p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2
        ≠ Ktab (planeTable f p.1.1 p.1.2.1 p.1.2.2) r p.2.1 p.2.2)
      ↔ (f (lineMap (planeShearEquivCol m p).1.1.1 (planeShearEquivCol m p).1.1.2
              (planeShearEquivCol m p).1.2)
          ≠ (bestPoly (lineRestr f (planeShearEquivCol m p).1.1.1
              (planeShearEquivCol m p).1.1.2) r).eval (planeShearEquivCol m p).1.2) := by
    rintro ⟨⟨x, h₁, h₂⟩, s, t⟩
    show (planeTable f x h₁ h₂ s t ≠ (colPoly (planeTable f x h₁ h₂) r t).eval s)
       ↔ (f (lineMap (lineMap x h₂ t) h₁ s)
          ≠ (bestPoly (lineRestr f (lineMap x h₂ t) h₁) r).eval s)
    rw [planeTable_colPoly, show planeTable f x h₁ h₂ s t = f (lineMap (lineMap x h₂ t) h₁ s) from
      congrFun (planeTable_col f x h₁ h₂ t) s]
  rw [hbig, globalBestLineFail,
    eventProb_equiv (planeShearEquivCol m) _
      (fun q : (((Fin m → F) × (Fin m → F)) × F) × ((Fin m → F) × F) =>
        f (lineMap q.1.1.1 q.1.1.2 q.1.2) ≠ (bestPoly (lineRestr f q.1.1.1 q.1.1.2) r).eval q.1.2)
      hiff]
  exact eventProb_prod_fst (fun p : ((Fin m → F) × (Fin m → F)) × F =>
    f (lineMap p.1.1 p.1.2 p.2) ≠ (bestPoly (lineRestr f p.1.1 p.1.2) r).eval p.2)

/-- The average plane column-distance is at most the line-test failure rate `δ`. -/
theorem planeColFailAvg_le (f : (Fin m → F) → F) (r : ℕ) :
    planeColFailAvg f r ≤ lineFailRate f (bestLineOracle f r) := by
  rw [avg_plane_colFail]; exact globalBestLineFail_le f r

omit [DecidableEq F] in
/-- **Markov inequality** over a uniform finite sample space. -/
theorem eventProb_ge_le_avg_div' {Ω : Type*} [Fintype Ω] [Nonempty Ω] (Z : Ω → ℝ)
    (hZ : ∀ ω, 0 ≤ Z ω) {c : ℝ} (hc : 0 < c) :
    eventProb (fun ω => c ≤ Z ω) ≤ Probability.avg Z / c := by
  classical
  have hcard : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [eventProb_eq_filter_card_div, Finset.filter_congr_decidable, le_div_iff₀ hc,
    div_mul_eq_mul_div, Probability.avg, div_le_div_iff_of_pos_right hcard]
  calc ((Finset.univ.filter (fun ω => c ≤ Z ω)).card : ℝ) * c
      = ∑ _ω ∈ Finset.univ.filter (fun ω => c ≤ Z ω), c := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => c ≤ Z ω), Z ω :=
        Finset.sum_le_sum (fun ω hω => (Finset.mem_filter.mp hω).2)
    _ ≤ ∑ ω, Z ω :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun ω _ _ => hZ ω)

/-- **Good-plane bound.** The fraction of planes whose row- or column-distance is at least `ε`
is at most `2δ/ε`, where `δ = lineFailRate f (bestLineOracle f r)`. -/
theorem badPlane_prob_le (f : (Fin m → F) → F) (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    eventProb (fun a : (Fin m → F) × (Fin m → F) × (Fin m → F) =>
      ε ≤ dist2 (planeTable f a.1 a.2.1 a.2.2) (Rtab (planeTable f a.1 a.2.1 a.2.2) r)
        ∨ ε ≤ dist2 (planeTable f a.1 a.2.1 a.2.2) (Ktab (planeTable f a.1 a.2.1 a.2.2) r))
    ≤ 2 * lineFailRate f (bestLineOracle f r) / ε := by
  refine le_trans (eventProb_or_le _ _) ?_
  have hrow := eventProb_ge_le_avg_div'
    (fun a : (Fin m → F) × (Fin m → F) × (Fin m → F) =>
      dist2 (planeTable f a.1 a.2.1 a.2.2) (Rtab (planeTable f a.1 a.2.1 a.2.2) r))
    (fun a => eventProb_nonneg _) hε
  have hcol := eventProb_ge_le_avg_div'
    (fun a : (Fin m → F) × (Fin m → F) × (Fin m → F) =>
      dist2 (planeTable f a.1 a.2.1 a.2.2) (Ktab (planeTable f a.1 a.2.1 a.2.2) r))
    (fun a => eventProb_nonneg _) hε
  have hrδ : planeRowFailAvg f r / ε ≤ lineFailRate f (bestLineOracle f r) / ε :=
    div_le_div_of_nonneg_right (planeRowFailAvg_le f r) (le_of_lt hε)
  have hcδ : planeColFailAvg f r / ε ≤ lineFailRate f (bestLineOracle f r) / ε :=
    div_le_div_of_nonneg_right (planeColFailAvg_le f r) (le_of_lt hε)
  have hrow' : eventProb (fun a : (Fin m → F) × (Fin m → F) × (Fin m → F) =>
      ε ≤ dist2 (planeTable f a.1 a.2.1 a.2.2) (Rtab (planeTable f a.1 a.2.1 a.2.2) r))
      ≤ lineFailRate f (bestLineOracle f r) / ε := le_trans hrow hrδ
  have hcol' : eventProb (fun a : (Fin m → F) × (Fin m → F) × (Fin m → F) =>
      ε ≤ dist2 (planeTable f a.1 a.2.1 a.2.2) (Ktab (planeTable f a.1 a.2.1 a.2.2) r))
      ≤ lineFailRate f (bestLineOracle f r) / ε := le_trans hcol hcδ
  have : 2 * lineFailRate f (bestLineOracle f r) / ε
      = lineFailRate f (bestLineOracle f r) / ε + lineFailRate f (bestLineOracle f r) / ε := by ring
  rw [this]; linarith

/-! ### Charted-candidate averaging (for Lemma 71)

The averaging above is stated for the direct best polynomials `Rtab`/`Ktab`
(`bestPoly (lineRestr …)`) of the plane. The conclusion of Lemma 71 and Corollary 72 is about
the oracle `bestLineOracle`, indexed by the geometric line through the canonical basepoint: it
is the table on which the shear identity `bestLineOracle_shear` holds pointwise, and the table
that defines `fhat`. The same reparameterization with these charted candidates gives the exact
identity: the average charted row distance of a random plane is `δ`, since the candidate is the
oracle whose failure rate defines `δ`. -/

/-- Charted per-line failure: the basepoint-charted best oracle's failure on `(z,w)`,
`Pr_t[ (bestLineOracle f r (z,w)).eval t ≠ f (z + t·w) ]`. -/
def chartedLineFail (f : (Fin m → F) → F) (r : ℕ) (z w : Fin m → F) : ℝ :=
  eventProb (fun t : F => (bestLineOracle f r (z, w)).eval t ≠ f (lineMap z w t))

/-- `δ = lineFailRate` is exactly the average charted per-line failure. -/
theorem lineFailRate_eq_avg_chartedLineFail (f : (Fin m → F) → F) (r : ℕ) :
    lineFailRate f (bestLineOracle f r)
      = Probability.avg (fun l : (Fin m → F) × (Fin m → F) => chartedLineFail f r l.1 l.2) := by
  rw [lineFailRate, eventProb_prod_eq_avg_right]; rfl

/-- Charted row candidate table of the plane: row `s` uses the charted best oracle of
the line through `x+s·h₁` in direction `h₂`. -/
def CRtab (f : (Fin m → F) → F) (r : ℕ) (x h₁ h₂ : Fin m → F) : F → F → F :=
  fun s t => (bestLineOracle f r (lineMap x h₁ s, h₂)).eval t

/-- Charted column candidate table of the plane. -/
def CKtab (f : (Fin m → F) → F) (r : ℕ) (x h₁ h₂ : Fin m → F) : F → F → F :=
  fun s t => (bestLineOracle f r (lineMap x h₂ t, h₁)).eval s

/-- The charted plane row-distance is the average, over rows `s`, of the charted
per-line failure on the row line through `x + s·h₁`. -/
theorem dist2_plane_chartedRowFail (f : (Fin m → F) → F) (x h₁ h₂ : Fin m → F) (r : ℕ) :
    dist2 (planeTable f x h₁ h₂) (CRtab f r x h₁ h₂)
      = Probability.avg (fun s => chartedLineFail f r (lineMap x h₁ s) h₂) := by
  rw [dist2, eventProb_prod_eq_avg_right]
  congr 1
  funext s
  rw [chartedLineFail]
  congr 1
  funext t
  exact propext ne_comm

/-- The charted plane column-distance is the average, over columns `t`, of the charted
per-line failure on the column line through `x + t·h₂`. -/
theorem dist2_plane_chartedColFail (f : (Fin m → F) → F) (x h₁ h₂ : Fin m → F) (r : ℕ) :
    dist2 (planeTable f x h₁ h₂) (CKtab f r x h₁ h₂)
      = Probability.avg (fun t => chartedLineFail f r (lineMap x h₂ t) h₁) := by
  rw [dist2, eventProb_prod_eq_avg_left]
  congr 1
  funext t
  rw [chartedLineFail]
  congr 1
  funext s
  show (planeTable f x h₁ h₂ s t ≠ (bestLineOracle f r (lineMap x h₂ t, h₁)).eval s)
     = ((bestLineOracle f r (lineMap x h₂ t, h₁)).eval s ≠ f (lineMap (lineMap x h₂ t) h₁ s))
  rw [show planeTable f x h₁ h₂ s t = f (lineMap (lineMap x h₂ t) h₁ s) from
    congrFun (planeTable_col f x h₁ h₂ t) s]
  exact propext ne_comm

/-- The average, over random planes, of the plane's charted row-distance. -/
def planeChartedRowAvg (f : (Fin m → F) → F) (r : ℕ) : ℝ :=
  Probability.avg (fun a : (Fin m → F) × (Fin m → F) × (Fin m → F) =>
    dist2 (planeTable f a.1 a.2.1 a.2.2) (CRtab f r a.1 a.2.1 a.2.2))

/-- The average, over random planes, of the plane's charted column-distance. -/
def planeChartedColAvg (f : (Fin m → F) → F) (r : ℕ) : ℝ :=
  Probability.avg (fun a : (Fin m → F) × (Fin m → F) × (Fin m → F) =>
    dist2 (planeTable f a.1 a.2.1 a.2.2) (CKtab f r a.1 a.2.1 a.2.2))

/-- **Charted averaging (row).**  The average plane charted-row distance equals `δ`
*exactly* (the charted candidate is the oracle whose failure defines `δ`). -/
theorem avg_plane_chartedRowFail (f : (Fin m → F) → F) (r : ℕ) :
    planeChartedRowAvg f r = lineFailRate f (bestLineOracle f r) := by
  have hbig : planeChartedRowAvg f r
      = eventProb (fun p : ((Fin m → F) × (Fin m → F) × (Fin m → F)) × (F × F) =>
          planeTable f p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2
            ≠ CRtab f r p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
    rw [planeChartedRowAvg, eventProb_prod_eq_avg_right]; rfl
  have hiff : ∀ p : ((Fin m → F) × (Fin m → F) × (Fin m → F)) × (F × F),
      (planeTable f p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2
        ≠ CRtab f r p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      ↔ ((bestLineOracle f r (planeShearEquiv m p).1.1).eval (planeShearEquiv m p).1.2
          ≠ f (lineMap (planeShearEquiv m p).1.1.1 (planeShearEquiv m p).1.1.2
              (planeShearEquiv m p).1.2)) := by
    rintro ⟨⟨x, h₁, h₂⟩, s, t⟩
    show (f (lineMap (lineMap x h₁ s) h₂ t) ≠ (bestLineOracle f r (lineMap x h₁ s, h₂)).eval t)
       ↔ ((bestLineOracle f r (lineMap x h₁ s, h₂)).eval t
          ≠ f (lineMap (lineMap x h₁ s) h₂ t))
    exact ne_comm
  rw [hbig, lineFailRate,
    eventProb_equiv (planeShearEquiv m) _
      (fun q : (((Fin m → F) × (Fin m → F)) × F) × ((Fin m → F) × F) =>
        (bestLineOracle f r q.1.1).eval q.1.2 ≠ f (lineMap q.1.1.1 q.1.1.2 q.1.2))
      hiff]
  exact eventProb_prod_fst (fun p : ((Fin m → F) × (Fin m → F)) × F =>
    (bestLineOracle f r p.1).eval p.2 ≠ f (lineMap p.1.1 p.1.2 p.2))

/-- **Charted averaging (column).**  The average plane charted-column distance equals `δ`. -/
theorem avg_plane_chartedColFail (f : (Fin m → F) → F) (r : ℕ) :
    planeChartedColAvg f r = lineFailRate f (bestLineOracle f r) := by
  have hbig : planeChartedColAvg f r
      = eventProb (fun p : ((Fin m → F) × (Fin m → F) × (Fin m → F)) × (F × F) =>
          planeTable f p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2
            ≠ CKtab f r p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
    rw [planeChartedColAvg, eventProb_prod_eq_avg_right]; rfl
  have hiff : ∀ p : ((Fin m → F) × (Fin m → F) × (Fin m → F)) × (F × F),
      (planeTable f p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2
        ≠ CKtab f r p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      ↔ ((bestLineOracle f r (planeShearEquivCol m p).1.1).eval (planeShearEquivCol m p).1.2
          ≠ f (lineMap (planeShearEquivCol m p).1.1.1 (planeShearEquivCol m p).1.1.2
              (planeShearEquivCol m p).1.2)) := by
    rintro ⟨⟨x, h₁, h₂⟩, s, t⟩
    show (planeTable f x h₁ h₂ s t ≠ (bestLineOracle f r (lineMap x h₂ t, h₁)).eval s)
       ↔ ((bestLineOracle f r (lineMap x h₂ t, h₁)).eval s
          ≠ f (lineMap (lineMap x h₂ t) h₁ s))
    rw [show planeTable f x h₁ h₂ s t = f (lineMap (lineMap x h₂ t) h₁ s) from
      congrFun (planeTable_col f x h₁ h₂ t) s]
    exact ne_comm
  rw [hbig, lineFailRate,
    eventProb_equiv (planeShearEquivCol m) _
      (fun q : (((Fin m → F) × (Fin m → F)) × F) × ((Fin m → F) × F) =>
        (bestLineOracle f r q.1.1).eval q.1.2 ≠ f (lineMap q.1.1.1 q.1.1.2 q.1.2))
      hiff]
  exact eventProb_prod_fst (fun p : ((Fin m → F) × (Fin m → F)) × F =>
    (bestLineOracle f r p.1).eval p.2 ≠ f (lineMap p.1.1 p.1.2 p.2))

/-- **Good charted-plane bound.**  The fraction of planes whose charted row- or
column-distance exceeds `ε` is at most `2δ/ε`. -/
theorem badPlaneCharted_prob_le (f : (Fin m → F) → F) (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    eventProb (fun a : (Fin m → F) × (Fin m → F) × (Fin m → F) =>
      ε ≤ dist2 (planeTable f a.1 a.2.1 a.2.2) (CRtab f r a.1 a.2.1 a.2.2)
        ∨ ε ≤ dist2 (planeTable f a.1 a.2.1 a.2.2) (CKtab f r a.1 a.2.1 a.2.2))
    ≤ 2 * lineFailRate f (bestLineOracle f r) / ε := by
  refine le_trans (eventProb_or_le _ _) ?_
  have hrow := eventProb_ge_le_avg_div'
    (fun a : (Fin m → F) × (Fin m → F) × (Fin m → F) =>
      dist2 (planeTable f a.1 a.2.1 a.2.2) (CRtab f r a.1 a.2.1 a.2.2))
    (fun a => eventProb_nonneg _) hε
  have hcol := eventProb_ge_le_avg_div'
    (fun a : (Fin m → F) × (Fin m → F) × (Fin m → F) =>
      dist2 (planeTable f a.1 a.2.1 a.2.2) (CKtab f r a.1 a.2.1 a.2.2))
    (fun a => eventProb_nonneg _) hε
  rw [show Probability.avg (fun a : (Fin m → F) × (Fin m → F) × (Fin m → F) =>
        dist2 (planeTable f a.1 a.2.1 a.2.2) (CRtab f r a.1 a.2.1 a.2.2))
      = lineFailRate f (bestLineOracle f r) from avg_plane_chartedRowFail f r] at hrow
  rw [show Probability.avg (fun a : (Fin m → F) × (Fin m → F) × (Fin m → F) =>
        dist2 (planeTable f a.1 a.2.1 a.2.2) (CKtab f r a.1 a.2.1 a.2.2))
      = lineFailRate f (bestLineOracle f r) from avg_plane_chartedColFail f r] at hcol
  have : 2 * lineFailRate f (bestLineOracle f r) / ε
      = lineFailRate f (bestLineOracle f r) / ε + lineFailRate f (bestLineOracle f r) / ε := by
    ring
  rw [this]; linarith

/-! ### Cross-slice averaging (for the Markov bounds in Lemma 71)

Lemma 71 fixes a basepoint `x` and corner parameter `t₀` and averages over plane
directions `h₁, h₂`.  Beyond the two charted plane distances (bounded above), the
bestness Cor 70 (`candidate_point_consistency_best`) needs the two *cross* slice counts
small.  The row cross-slice count is

`#{ y : f(x+y·h₁) ≠ (bestLineOracle f r (x+y·h₁, h₂)).eval 0 }`,

i.e. the basepoint-vote failure of the random line `(x+y·h₁, h₂)`.  For `y ≠ 0` the map
`h₁ ↦ x+y·h₁` is a bijection, so over random `(h₁,h₂)` this is a uniform random line and
its average is exactly `basepointFailRate = δ` (the `y=0` row costs a `1/|F|` atom). -/

/-- For `y ≠ 0`, the affine bijection `h ↦ x + y·h` of `Fin m → F`. -/
def scaleAddEquiv (x : Fin m → F) {y : F} (hy : y ≠ 0) : (Fin m → F) ≃ (Fin m → F) where
  toFun h := fun i => x i + y * h i
  invFun z := fun i => (z i - x i) / y
  left_inv h := by funext i; field_simp; ring
  right_inv z := by funext i; field_simp; ring

/-- The shear `(h₁,h₂) ↦ (h₁+y·h₂, h₂)` of `(Fin m → F)²` (bijection for any `y`),
marginalizing `h₁+y·h₂` to a uniform first coordinate. -/
def addShearEquiv (y : F) : (Fin m → F) × (Fin m → F) ≃ (Fin m → F) × (Fin m → F) where
  toFun a := (fun i => a.1 i + y * a.2 i, a.2)
  invFun b := (fun i => b.1 i - y * b.2 i, b.2)
  left_inv a := by refine Prod.ext ?_ rfl; funext i; ring
  right_inv b := by refine Prod.ext ?_ rfl; funext i; ring

omit [DecidableEq F] in
/-- Marginalizing the `(h₁,h₂) ↦ h₁+y·h₂` shear: an event depending on `(h₁,h₂)` only
through `h₁+y·h₂` has the same probability as over a single uniform direction. -/
theorem eventProb_addShear (y : F) (g : (Fin m → F) → Prop) :
    eventProb (fun a : (Fin m → F) × (Fin m → F) => g (fun i => a.1 i + y * a.2 i))
      = eventProb g := by
  rw [eventProb_equiv (addShearEquiv y)
    (fun a : (Fin m → F) × (Fin m → F) => g (fun i => a.1 i + y * a.2 i))
    (fun b : (Fin m → F) × (Fin m → F) => g b.1) (fun _ => Iff.rfl)]
  exact eventProb_prod_fst g

/-- **Row cross-slice, fixed `y ≠ 0`.**  Averaging the basepoint-vote failure of the line
`(x+y·h₁, h₂)` over random `(h₁,h₂)` gives exactly `δ` (the line is uniform). -/
theorem crossRcol_eventProb_fixed_y (f : (Fin m → F) → F) (r : ℕ) (x : Fin m → F)
    {y : F} (hy : y ≠ 0) :
    eventProb (fun a : (Fin m → F) × (Fin m → F) =>
      f (lineMap x a.1 y) ≠ (bestLineOracle f r (lineMap x a.1 y, a.2)).eval 0)
      = basepointFailRate f r := by
  rw [eventProb_equiv ((scaleAddEquiv x hy).prodCongr (Equiv.refl (Fin m → F)))
    (fun a : (Fin m → F) × (Fin m → F) =>
      f (lineMap x a.1 y) ≠ (bestLineOracle f r (lineMap x a.1 y, a.2)).eval 0)
    (fun b : (Fin m → F) × (Fin m → F) =>
      f b.1 ≠ (bestLineOracle f r (b.1, b.2)).eval 0)
    (fun _ => Iff.rfl)]
  rw [basepointFailRate]
  exact congrArg eventProb (funext fun b => propext ne_comm)

/-- **Row cross-slice average.**  Over random `(h₁,h₂,y)` the basepoint-vote failure of
the line `(x+y·h₁, h₂)` averages to at most `δ + 1/|F|`. -/
theorem avg_crossRcol_le (f : (Fin m → F) → F) (r : ℕ) (x : Fin m → F) :
    eventProb (fun p : ((Fin m → F) × (Fin m → F)) × F =>
      f (lineMap x p.1.1 p.2) ≠ (bestLineOracle f r (lineMap x p.1.1 p.2, p.1.2)).eval 0)
      ≤ basepointFailRate f r + 1 / Fintype.card F := by
  rw [eventProb_prod_eq_avg_left]
  have hpt : ∀ y : F,
      eventProb (fun a : (Fin m → F) × (Fin m → F) =>
        f (lineMap x a.1 y) ≠ (bestLineOracle f r (lineMap x a.1 y, a.2)).eval 0)
        ≤ basepointFailRate f r + (if y = 0 then (1 : ℝ) else 0) := by
    intro y
    by_cases hy : y = 0
    · subst hy; rw [ite_eq_left rfl]
      have h1 := eventProb_le_one (fun a : (Fin m → F) × (Fin m → F) =>
        f (lineMap x a.1 0) ≠ (bestLineOracle f r (lineMap x a.1 0, a.2)).eval 0)
      have h2 := eventProb_nonneg (fun p : (Fin m → F) × (Fin m → F) =>
        (bestLinePoly f r p.1 p.2).eval 0 ≠ f p.1)
      rw [basepointFailRate]; linarith
    · rw [crossRcol_eventProb_fixed_y f r x hy, ite_eq_right hy, add_zero]
  refine le_trans (avg_mono' hpt) ?_
  have hsum : Probability.avg (fun y : F => basepointFailRate f r + (if y = 0 then (1 : ℝ) else 0))
      = basepointFailRate f r + 1 / Fintype.card F := by
    rw [Probability.avg]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq' Finset.univ (0 : F)
      (fun _ => (1 : ℝ))]
    simp only [Finset.mem_univ, ite_true, Finset.card_univ, nsmul_eq_mul]
    have hc : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  rw [hsum]

/-- For `z ≠ 0`, the triangular bijection `(h₁, h₂) ↦ (h₁, x + t₀·h₁ + z·h₂)` of
`(Fin m → F)²` (fix `h₁`, send `h₂` to the plane point `x + t₀·h₁ + z·h₂`). -/
def crossCrowEquiv (x : Fin m → F) (t0 : F) {z : F} (hz : z ≠ 0) :
    (Fin m → F) × (Fin m → F) ≃ (Fin m → F) × (Fin m → F) where
  toFun a := (a.1, fun i => x i + t0 * a.1 i + z * a.2 i)
  invFun b := (b.1, fun i => (b.2 i - x i - t0 * b.1 i) / z)
  left_inv a := by
    refine Prod.ext rfl ?_
    funext i; field_simp; ring
  right_inv b := by
    refine Prod.ext rfl ?_
    funext i; field_simp; ring

/-- **Column cross-slice, fixed `z ≠ 0`.**  After the shear `bestLineOracle_shear` the
column cross-slice failure is the basepoint-vote failure of the line `(x+t₀·h₁+z·h₂, h₁)`;
for `z ≠ 0` the map `h₂ ↦ x+t₀·h₁+z·h₂` is a bijection, so this averages to exactly `δ`. -/
theorem crossCrow_eventProb_fixed_z (f : (Fin m → F) → F) (r : ℕ) (x : Fin m → F) (t0 : F)
    {z : F} (hz : z ≠ 0) :
    eventProb (fun a : (Fin m → F) × (Fin m → F) =>
      f (lineMap (lineMap x a.1 t0) a.2 z)
        ≠ (bestLineOracle f r (lineMap x a.2 z, a.1)).eval t0)
      = basepointFailRate f r := by
  have hev : (fun a : (Fin m → F) × (Fin m → F) =>
        f (lineMap (lineMap x a.1 t0) a.2 z)
          ≠ (bestLineOracle f r (lineMap x a.2 z, a.1)).eval t0)
      = (fun a : (Fin m → F) × (Fin m → F) =>
        f (lineMap (lineMap x a.1 t0) a.2 z)
          ≠ (bestLineOracle f r (lineMap (lineMap x a.1 t0) a.2 z, a.1)).eval 0) := by
    funext a
    have hsw : lineMap (lineMap x a.2 z) a.1 t0 = lineMap (lineMap x a.1 t0) a.2 z := by
      funext i; simp only [lineMap]; ring
    rw [bestLineOracle_shear f r (lineMap x a.2 z) a.1 t0, hsw]
  rw [hev,
    eventProb_equiv (crossCrowEquiv x t0 hz)
      (fun a : (Fin m → F) × (Fin m → F) =>
        f (lineMap (lineMap x a.1 t0) a.2 z)
          ≠ (bestLineOracle f r (lineMap (lineMap x a.1 t0) a.2 z, a.1)).eval 0)
      (fun b : (Fin m → F) × (Fin m → F) => f b.2 ≠ (bestLineOracle f r (b.2, b.1)).eval 0)
      (fun _ => Iff.rfl),
    eventProb_equiv (Equiv.prodComm (Fin m → F) (Fin m → F))
      (fun b : (Fin m → F) × (Fin m → F) => f b.2 ≠ (bestLineOracle f r (b.2, b.1)).eval 0)
      (fun c : (Fin m → F) × (Fin m → F) => f c.1 ≠ (bestLineOracle f r (c.1, c.2)).eval 0)
      (fun _ => Iff.rfl),
    basepointFailRate]
  exact congrArg eventProb (funext fun c => propext ne_comm)

/-- **Column cross-slice average.**  Over random `(h₁,h₂,z)` the column cross-slice
failure averages to at most `δ + 1/|F|`. -/
theorem avg_crossCrow_le (f : (Fin m → F) → F) (r : ℕ) (x : Fin m → F) (t0 : F) :
    eventProb (fun p : ((Fin m → F) × (Fin m → F)) × F =>
      f (lineMap (lineMap x p.1.1 t0) p.1.2 p.2)
        ≠ (bestLineOracle f r (lineMap x p.1.2 p.2, p.1.1)).eval t0)
      ≤ basepointFailRate f r + 1 / Fintype.card F := by
  rw [eventProb_prod_eq_avg_left]
  have hpt : ∀ z : F,
      eventProb (fun a : (Fin m → F) × (Fin m → F) =>
        f (lineMap (lineMap x a.1 t0) a.2 z)
          ≠ (bestLineOracle f r (lineMap x a.2 z, a.1)).eval t0)
        ≤ basepointFailRate f r + (if z = 0 then (1 : ℝ) else 0) := by
    intro z
    by_cases hz : z = 0
    · subst hz; rw [ite_eq_left rfl]
      have h1 := eventProb_le_one (fun a : (Fin m → F) × (Fin m → F) =>
        f (lineMap (lineMap x a.1 t0) a.2 0)
          ≠ (bestLineOracle f r (lineMap x a.2 0, a.1)).eval t0)
      have h2 := eventProb_nonneg (fun p : (Fin m → F) × (Fin m → F) =>
        (bestLinePoly f r p.1 p.2).eval 0 ≠ f p.1)
      rw [basepointFailRate]; linarith
    · rw [crossCrow_eventProb_fixed_z f r x t0 hz, ite_eq_right hz, add_zero]
  refine le_trans (avg_mono' hpt) ?_
  have hsum : Probability.avg (fun z : F => basepointFailRate f r + (if z = 0 then (1 : ℝ) else 0))
      = basepointFailRate f r + 1 / Fintype.card F := by
    rw [Probability.avg, Finset.sum_add_distrib, Finset.sum_const,
      Finset.sum_ite_eq' Finset.univ (0 : F) (fun _ => (1 : ℝ))]
    simp only [Finset.mem_univ, ite_true, Finset.card_univ, nsmul_eq_mul]
    have hc : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  rw [hsum]

/-! ### Fixed-`x` plane-distance averaging (for the Markov bounds in Lemma 71)

With `x` fixed, the average plane row/column distance is `δ + 1/|F|` rather than `δ`
(the `s=0` / `t=0` row/column costs the `1/|F|` atom).  The `s≠0` rows reindex to uniform
lines (`scaleAddEquiv`), so each averages to `δ`. -/

/-- `chartedLineFail` is a probability, hence `≤ 1`. -/
theorem chartedLineFail_le_one (f : (Fin m → F) → F) (r : ℕ) (z w : Fin m → F) :
    chartedLineFail f r z w ≤ 1 := eventProb_le_one _

omit [DecidableEq F] in
/-- The average of the constant `1`. -/
theorem avg_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] : Probability.avg (fun _ : Ω => (1 : ℝ)) = 1 := by
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Probability.avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, div_self hc]

/-- The average of a constant. -/
theorem avg_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℝ) :
    Probability.avg (fun _ : Ω => c) = c := by
  rw [show (fun _ : Ω => c) = (fun _ => c * 1) from funext fun _ => (mul_one c).symm,
    avg_const_mul, avg_one, mul_one]

/-- If an event has probability `< 1`, some sample point avoids it. -/
theorem exists_not_of_eventProb_lt_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] {E : Ω → Prop}
    (h : eventProb E < 1) : ∃ ω, ¬ E ω := by
  classical
  by_contra hne
  push Not at hne
  have h1 : eventProb E = 1 := by
    rw [eventProb_eq_filter_card_div, Finset.filter_congr_decidable,
      Finset.filter_true_of_mem (fun ω _ => hne ω), Finset.card_univ,
      div_self (by exact_mod_cast Fintype.card_ne_zero)]
  linarith

/-- **Row distance, fixed `s ≠ 0`.**  Averaging the charted per-line failure of
`(x+s·h₁, h₂)` over random `(h₁,h₂)` gives `δ`. -/
theorem chartedLineFail_avg_fixed_s (f : (Fin m → F) → F) (r : ℕ) (x : Fin m → F)
    {s : F} (hs : s ≠ 0) :
    Probability.avg (fun a : (Fin m → F) × (Fin m → F) => chartedLineFail f r (lineMap x a.1 s) a.2)
      = lineFailRate f (bestLineOracle f r) := by
  rw [lineFailRate_eq_avg_chartedLineFail]
  exact avg_comp_equiv ((scaleAddEquiv x hs).prodCongr (Equiv.refl (Fin m → F)))
    (fun b : (Fin m → F) × (Fin m → F) => chartedLineFail f r b.1 b.2)

/-- **Column distance, fixed `t ≠ 0`.** -/
theorem chartedLineFail_avg_fixed_t (f : (Fin m → F) → F) (r : ℕ) (x : Fin m → F)
    {t : F} (ht : t ≠ 0) :
    Probability.avg (fun a : (Fin m → F) × (Fin m → F) => chartedLineFail f r (lineMap x a.2 t) a.1)
      = lineFailRate f (bestLineOracle f r) := by
  rw [lineFailRate_eq_avg_chartedLineFail,
    show Probability.avg (fun l : (Fin m → F) × (Fin m → F) => chartedLineFail f r l.1 l.2)
      = Probability.avg (fun b : (Fin m → F) × (Fin m → F) => chartedLineFail f r b.2 b.1) from
    (avg_comp_equiv (Equiv.prodComm (Fin m → F) (Fin m → F))
      (fun l : (Fin m → F) × (Fin m → F) => chartedLineFail f r l.1 l.2)).symm]
  exact avg_comp_equiv ((Equiv.refl (Fin m → F)).prodCongr (scaleAddEquiv x ht))
    (fun b : (Fin m → F) × (Fin m → F) => chartedLineFail f r b.2 b.1)

/-- A function on `F` that is `≤ D` away from `0` and `≤ D + 1` at `0` has average
`≤ D + 1/|F|`. -/
private theorem avg_atom_split (D : ℝ) (g : F → ℝ)
    (hpt : ∀ s : F, g s ≤ D + (if s = 0 then (1 : ℝ) else 0)) :
    Probability.avg g ≤ D + 1 / Fintype.card F := by
  refine le_trans (avg_mono' hpt) ?_
  have hsum : Probability.avg (fun s : F => D + (if s = 0 then (1 : ℝ) else 0))
      = D + 1 / Fintype.card F := by
    rw [Probability.avg, Finset.sum_add_distrib, Finset.sum_const,
      Finset.sum_ite_eq' Finset.univ (0 : F) (fun _ => (1 : ℝ))]
    simp only [Finset.mem_univ, ite_true, Finset.card_univ, nsmul_eq_mul]
    have hc : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  rw [hsum]

/-- **Fixed-`x` average plane row-distance `≤ δ + 1/|F|`.** -/
theorem avg_dist2_chartedRow_fixed_x_le (f : (Fin m → F) → F) (r : ℕ) (x : Fin m → F) :
    Probability.avg (fun a : (Fin m → F) × (Fin m → F) =>
      dist2 (planeTable f x a.1 a.2) (CRtab f r x a.1 a.2))
      ≤ lineFailRate f (bestLineOracle f r) + 1 / Fintype.card F := by
  rw [show (fun a : (Fin m → F) × (Fin m → F) =>
        dist2 (planeTable f x a.1 a.2) (CRtab f r x a.1 a.2))
      = (fun a => Probability.avg (fun s => chartedLineFail f r (lineMap x a.1 s) a.2)) from
    funext fun a => dist2_plane_chartedRowFail f x a.1 a.2 r, avg_swap]
  refine avg_atom_split _ _ (fun s => ?_)
  by_cases hs : s = 0
  · subst hs; rw [ite_eq_left rfl]
    have hnn : (0 : ℝ) ≤ lineFailRate f (bestLineOracle f r) := eventProb_nonneg _
    have h1 : Probability.avg (fun a : (Fin m → F) × (Fin m → F) =>
        chartedLineFail f r (lineMap x a.1 0) a.2) ≤ 1 :=
      le_trans (avg_mono' (fun a => chartedLineFail_le_one f r _ _)) (le_of_eq avg_one)
    linarith
  · rw [chartedLineFail_avg_fixed_s f r x hs, ite_eq_right hs, add_zero]

/-- **Fixed-`x` average plane column-distance `≤ δ + 1/|F|`.** -/
theorem avg_dist2_chartedCol_fixed_x_le (f : (Fin m → F) → F) (r : ℕ) (x : Fin m → F) :
    Probability.avg (fun a : (Fin m → F) × (Fin m → F) =>
      dist2 (planeTable f x a.1 a.2) (CKtab f r x a.1 a.2))
      ≤ lineFailRate f (bestLineOracle f r) + 1 / Fintype.card F := by
  rw [show (fun a : (Fin m → F) × (Fin m → F) =>
        dist2 (planeTable f x a.1 a.2) (CKtab f r x a.1 a.2))
      = (fun a => Probability.avg (fun t => chartedLineFail f r (lineMap x a.2 t) a.1)) from
    funext fun a => dist2_plane_chartedColFail f x a.1 a.2 r, avg_swap]
  refine avg_atom_split _ _ (fun t => ?_)
  by_cases ht : t = 0
  · subst ht; rw [ite_eq_left rfl]
    have hnn : (0 : ℝ) ≤ lineFailRate f (bestLineOracle f r) := eventProb_nonneg _
    have h1 : Probability.avg (fun a : (Fin m → F) × (Fin m → F) =>
        chartedLineFail f r (lineMap x a.2 0) a.1) ≤ 1 :=
      le_trans (avg_mono' (fun a => chartedLineFail_le_one f r _ _)) (le_of_eq avg_one)
    linarith
  · rw [chartedLineFail_avg_fixed_t f r x ht, ite_eq_right ht, add_zero]

theorem dist2_Rtab_le_candidate (A : F → F → F) (r : ℕ) (R : F → Polynomial F)
    (hR : ∀ y, (R y).natDegree ≤ r) :
    dist2 A (Rtab A r) ≤ dist2 A (fun y z => (R y).eval z) := by
  rw [dist2, dist2, eventProb_prod_eq_avg_right, eventProb_prod_eq_avg_right]
  refine avg_mono' (fun y => ?_)
  have hcard : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [show (fun z : F => A y z ≠ Rtab A r y z)
        = (fun z : F => (bestPoly (fun z => A y z) r).eval z ≠ A y z) from
      funext fun z => propext (by rw [Rtab, rowPoly]; exact ne_comm),
    show (fun z : F => A y z ≠ (R y).eval z) = (fun z : F => (R y).eval z ≠ A y z) from
      funext fun z => propext ne_comm,
    eventProb_eval_ne_eq (fun z => A y z) (bestPoly (fun z => A y z) r),
    eventProb_eval_ne_eq (fun z => A y z) (R y)]
  have hge : (agreeCount (fun z => A y z) (R y) : ℝ)
      ≤ (agreeCount (fun z => A y z) (bestPoly (fun z => A y z) r) : ℝ) := by
    exact_mod_cast agreeCount_le_bestPoly (fun z => A y z) r (R y) (hR y)
  have := div_le_div_of_nonneg_right hge (le_of_lt hcard)
  linarith

/-- The best column table is no further from `A` than any degree-`≤r` candidate. -/
theorem dist2_Ktab_le_candidate (A : F → F → F) (r : ℕ) (C : F → Polynomial F)
    (hC : ∀ z, (C z).natDegree ≤ r) :
    dist2 A (Ktab A r) ≤ dist2 A (fun y z => (C z).eval y) := by
  rw [dist2, dist2, eventProb_prod_eq_avg_left, eventProb_prod_eq_avg_left]
  refine avg_mono' (fun z => ?_)
  have hcard : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [show (fun y : F => A y z ≠ Ktab A r y z)
        = (fun y : F => (bestPoly (fun y => A y z) r).eval y ≠ A y z) from
      funext fun y => propext (by rw [Ktab, colPoly]; exact ne_comm),
    show (fun y : F => A y z ≠ (C z).eval y) = (fun y : F => (C z).eval y ≠ A y z) from
      funext fun y => propext ne_comm,
    eventProb_eval_ne_eq (fun y => A y z) (bestPoly (fun y => A y z) r),
    eventProb_eval_ne_eq (fun y => A y z) (C z)]
  have hge : (agreeCount (fun y => A y z) (C z) : ℝ)
      ≤ (agreeCount (fun y => A y z) (bestPoly (fun y => A y z) r) : ℝ) := by
    exact_mod_cast agreeCount_le_bestPoly (fun y => A y z) r (C z) (hC z)
  have := div_le_div_of_nonneg_right hge (le_of_lt hcard)
  linarith

/-- Two distinct degree-`≤r` polynomials agree on at most `r` field points. -/
theorem card_agree_field_le (r : ℕ) (p q : Polynomial F) (hp : p.natDegree ≤ r)
    (hq : q.natDegree ≤ r) (hpq : p ≠ q) :
    (Finset.univ.filter (fun x : F => p.eval x = q.eval x)).card ≤ r := by
  have heq : (Finset.univ.filter (fun x : F => p.eval x = q.eval x))
      = Finset.univ.filter (fun x : F => (p - q).eval x = 0) :=
    Finset.filter_congr (fun x _ => by rw [Polynomial.eval_sub, sub_eq_zero])
  rw [heq]
  refine le_trans (card_eval_zero_le (p - q) (sub_ne_zero.mpr hpq)) ?_
  exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le hp hq)

/-- **Common-approximant uniqueness.** If two degree-`≤r` polynomials each disagree
with a function `A'` on at most `k` (resp. `k'`) points, and `k + k' + r < |F|`, they
are equal: they agree with `A'`, hence with each other, on more than `r` points. This turns
closeness to `A` on a whole row or column into exact equality. -/
theorem eq_of_close_to_common (r : ℕ) (p q : Polynomial F) (A' : F → F) (k k' : ℕ)
    (hp : p.natDegree ≤ r) (hq : q.natDegree ≤ r)
    (hpA : (Finset.univ.filter (fun x : F => p.eval x ≠ A' x)).card ≤ k)
    (hqA : (Finset.univ.filter (fun x : F => q.eval x ≠ A' x)).card ≤ k')
    (hsep : k + k' + r < Fintype.card F) : p = q := by
  by_contra hpq
  have hagree := card_agree_field_le r p q hp hq hpq
  -- The disagreement set of (p,q) is inside the union of the two A'-disagreement sets.
  have hsub : Finset.univ.filter (fun x : F => ¬ p.eval x = q.eval x)
      ⊆ Finset.univ.filter (fun x : F => p.eval x ≠ A' x)
        ∪ Finset.univ.filter (fun x : F => q.eval x ≠ A' x) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_contra hc
    rw [not_or] at hc
    apply hx.2
    have h1 : p.eval x = A' x := by by_contra h; exact hc.1 ⟨Finset.mem_univ x, h⟩
    have h2 : q.eval x = A' x := by by_contra h; exact hc.2 ⟨Finset.mem_univ x, h⟩
    rw [h1, h2]
  have hcardle : (Finset.univ.filter (fun x : F => ¬ p.eval x = q.eval x)).card ≤ k + k' :=
    le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset F)) (p := fun x => p.eval x = q.eval x)
  rw [Finset.card_univ] at hsplit
  omega

omit [Fintype F] [DecidableEq F] in
/-- For a bivariate `G`, the total degree is bounded by the sum of the per-variable
degrees (hence `≤ 2r` when each `degreeOf ≤ r`). -/
theorem totalDegree_le_degreeOf_add (G : MvPolynomial (Fin 2) F) :
    G.totalDegree ≤ MvPolynomial.degreeOf 0 G + MvPolynomial.degreeOf 1 G := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le (fun s hs => ?_)
  have h0 : s 0 ≤ MvPolynomial.degreeOf 0 G := by
    rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun m => m 0) hs
  have h1 : s 1 ≤ MvPolynomial.degreeOf 1 G := by
    rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun m => m 1) hs
  calc s.sum (fun _ e => e) = ∑ i : Fin 2, s i := by
        rw [Finsupp.sum_fintype]; intro _; rfl
    _ = s 0 + s 1 := by rw [Fin.sum_univ_two]
    _ ≤ _ := by omega

/-- Row restriction `G(y, ·)` of a bivariate polynomial (fix variable `0`). -/
noncomputable def rowOf (G : MvPolynomial (Fin 2) F) (y : F) : Polynomial F :=
  RazSafra.restrictToLine G ⟨![y, 0], ![0, 1]⟩

/-- Column restriction `G(·, z)` of a bivariate polynomial (fix variable `1`). -/
noncomputable def colOf (G : MvPolynomial (Fin 2) F) (z : F) : Polynomial F :=
  RazSafra.restrictToLine G ⟨![0, z], ![1, 0]⟩

omit [Fintype F] [DecidableEq F] in
theorem rowOf_eval (G : MvPolynomial (Fin 2) F) (y z : F) :
    (rowOf G y).eval z = MvPolynomial.eval ![y, z] G := by
  rw [rowOf, RazSafra.restrictToLine_eval]
  have : (⟨![y, 0], ![0, 1]⟩ : RazSafra.AffLine F 2).pointAt z = ![y, z] := by
    funext i; fin_cases i <;> simp [RazSafra.AffLine.pointAt]
  rw [this]

omit [Fintype F] [DecidableEq F] in
theorem colOf_eval (G : MvPolynomial (Fin 2) F) (z y : F) :
    (colOf G z).eval y = MvPolynomial.eval ![y, z] G := by
  rw [colOf, RazSafra.restrictToLine_eval]
  have : (⟨![0, z], ![1, 0]⟩ : RazSafra.AffLine F 2).pointAt y = ![y, z] := by
    funext i; fin_cases i <;> simp [RazSafra.AffLine.pointAt]
  rw [this]

omit [Fintype F] [DecidableEq F] in
theorem rowOf_natDegree_le (G : MvPolynomial (Fin 2) F) (y : F) :
    (rowOf G y).natDegree ≤ G.totalDegree := RazSafra.restrictToLine_natDegree_le G _

omit [Fintype F] [DecidableEq F] in
theorem colOf_natDegree_le (G : MvPolynomial (Fin 2) F) (z : F) :
    (colOf G z).natDegree ≤ G.totalDegree := RazSafra.restrictToLine_natDegree_le G _

omit [Fintype F] [DecidableEq F] in
/-- **Tight column degree.**  Fixing the second variable to `z`, the restriction
`G(·, z)` has degree at most `degreeOf 0 G` (only variable `0` is free).  Sharper than
the generic `≤ totalDegree` bound; lets bestness (degree `≤ r`) apply to `colOf`. -/
theorem colOf_natDegree_le_degreeOf (G : MvPolynomial (Fin 2) F) (z : F) :
    (colOf G z).natDegree ≤ MvPolynomial.degreeOf 0 G := by
  rw [colOf, RazSafra.restrictToLine, MvPolynomial.aeval_def, MvPolynomial.eval₂]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le (fun d hd => ?_))
  simp_rw [Function.comp_apply, ← Polynomial.C_eq_algebraMap]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  have hcP0 : ((⟨![0, z], ![1, 0]⟩ : RazSafra.AffLine F 2).coordPoly 0).natDegree ≤ 1 :=
    RazSafra.AffLine.coordPoly_natDegree_le _ _
  have hcP1 : ((⟨![0, z], ![1, 0]⟩ : RazSafra.AffLine F 2).coordPoly 1).natDegree ≤ 0 := by
    simp [RazSafra.AffLine.coordPoly]
  have hterm : ∀ i ∈ d.support,
      (((⟨![0, z], ![1, 0]⟩ : RazSafra.AffLine F 2).coordPoly i) ^ d i).natDegree
        ≤ d i * ((⟨![0, z], ![1, 0]⟩ : RazSafra.AffLine F 2).coordPoly i).natDegree :=
    fun i _ => Polynomial.natDegree_pow_le
  refine (Finset.sum_le_sum hterm).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ => Nat.zero_le _)).trans ?_
  rw [Fin.sum_univ_two]
  have hd0 : d 0 ≤ MvPolynomial.degreeOf 0 G := by
    rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun m => m 0) hd
  calc d 0 * ((⟨![0, z], ![1, 0]⟩ : RazSafra.AffLine F 2).coordPoly 0).natDegree
        + d 1 * ((⟨![0, z], ![1, 0]⟩ : RazSafra.AffLine F 2).coordPoly 1).natDegree
      ≤ d 0 * 1 + d 1 * 0 := by gcongr
    _ = d 0 := by ring
    _ ≤ MvPolynomial.degreeOf 0 G := hd0

omit [Fintype F] [DecidableEq F] in
/-- **Tight row degree.**  Fixing the first variable to `y`, the restriction `G(y, ·)`
has degree at most `degreeOf 1 G`. -/
theorem rowOf_natDegree_le_degreeOf (G : MvPolynomial (Fin 2) F) (y : F) :
    (rowOf G y).natDegree ≤ MvPolynomial.degreeOf 1 G := by
  rw [rowOf, RazSafra.restrictToLine, MvPolynomial.aeval_def, MvPolynomial.eval₂]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le (fun d hd => ?_))
  simp_rw [Function.comp_apply, ← Polynomial.C_eq_algebraMap]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  have hcP0 : ((⟨![y, 0], ![0, 1]⟩ : RazSafra.AffLine F 2).coordPoly 0).natDegree ≤ 0 := by
    simp [RazSafra.AffLine.coordPoly]
  have hcP1 : ((⟨![y, 0], ![0, 1]⟩ : RazSafra.AffLine F 2).coordPoly 1).natDegree ≤ 1 :=
    RazSafra.AffLine.coordPoly_natDegree_le _ _
  have hterm : ∀ i ∈ d.support,
      (((⟨![y, 0], ![0, 1]⟩ : RazSafra.AffLine F 2).coordPoly i) ^ d i).natDegree
        ≤ d i * ((⟨![y, 0], ![0, 1]⟩ : RazSafra.AffLine F 2).coordPoly i).natDegree :=
    fun i _ => Polynomial.natDegree_pow_le
  refine (Finset.sum_le_sum hterm).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ => Nat.zero_le _)).trans ?_
  rw [Fin.sum_univ_two]
  have hd1 : d 1 ≤ MvPolynomial.degreeOf 1 G := by
    rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun m => m 1) hd
  calc d 0 * ((⟨![y, 0], ![0, 1]⟩ : RazSafra.AffLine F 2).coordPoly 0).natDegree
        + d 1 * ((⟨![y, 0], ![0, 1]⟩ : RazSafra.AffLine F 2).coordPoly 1).natDegree
      ≤ d 0 * 0 + d 1 * 1 := by gcongr
    _ = d 1 := by ring
    _ ≤ MvPolynomial.degreeOf 1 G := hd1

omit [Field F] [DecidableEq F] in
/-- The bivariate distance is symmetric. -/
theorem dist2_comm (A B : F → F → F) : dist2 A B = dist2 B A := by
  refine congrArg eventProb ?_; funext p; exact propext ne_comm

/-- **Bad-column count**, mirror of `badRows_card_le` for the column table `(P z).eval y`. -/
theorem badCols_card_le (P Q : F → Polynomial F) (d : ℕ)
    (hP : ∀ z, (P z).natDegree ≤ d) (hQ : ∀ z, (Q z).natDegree ≤ d) :
    (Finset.univ.filter (fun z : F => P z ≠ Q z)).card * (Fintype.card F - d)
      ≤ (Finset.univ.filter (fun p : F × F => (P p.2).eval p.1 ≠ (Q p.2).eval p.1)).card := by
  classical
  have hsum : (Finset.univ.filter (fun p : F × F => (P p.2).eval p.1 ≠ (Q p.2).eval p.1)).card
      = ∑ z : F, (Finset.univ.filter (fun y : F => (P z).eval y ≠ (Q z).eval y)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl (fun z _ => (Finset.card_filter _ _).symm)
  rw [hsum]
  have hper : ∀ z ∈ Finset.univ.filter (fun z : F => P z ≠ Q z),
      Fintype.card F - d ≤ (Finset.univ.filter (fun y : F => (P z).eval y ≠ (Q z).eval y)).card := by
    intro z hz
    have hpq := (Finset.mem_filter.mp hz).2
    have hagree := card_agree_field_le d (P z) (Q z) (hP z) (hQ z) hpq
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
      (p := fun y : F => (P z).eval y = (Q z).eval y)
    rw [Finset.card_univ] at hsplit
    have hne : (Finset.univ.filter (fun y : F => ¬ (P z).eval y = (Q z).eval y)).card
        = (Finset.univ.filter (fun y : F => (P z).eval y ≠ (Q z).eval y)).card := rfl
    omega
  calc (Finset.univ.filter (fun z : F => P z ≠ Q z)).card * (Fintype.card F - d)
      = ∑ _z ∈ Finset.univ.filter (fun z : F => P z ≠ Q z), (Fintype.card F - d) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ z ∈ Finset.univ.filter (fun z : F => P z ≠ Q z),
          (Finset.univ.filter (fun y : F => (P z).eval y ≠ (Q z).eval y)).card :=
        Finset.sum_le_sum hper
    _ ≤ ∑ z : F, (Finset.univ.filter (fun y : F => (P z).eval y ≠ (Q z).eval y)).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

/-- **Bad-row count (double-counting).**  If `P y, Q y` have degree `≤ d`, the number of
rows where `P y ≠ Q y`, times `|F|-d`, is at most the total number of disagreement cells
(each bad row disagrees on `≥ |F|-d` points). -/
theorem badRows_card_le (P Q : F → Polynomial F) (d : ℕ)
    (hP : ∀ y, (P y).natDegree ≤ d) (hQ : ∀ y, (Q y).natDegree ≤ d) :
    (Finset.univ.filter (fun y : F => P y ≠ Q y)).card * (Fintype.card F - d)
      ≤ (Finset.univ.filter (fun p : F × F => (P p.1).eval p.2 ≠ (Q p.1).eval p.2)).card := by
  classical
  have hsum : (Finset.univ.filter (fun p : F × F => (P p.1).eval p.2 ≠ (Q p.1).eval p.2)).card
      = ∑ y : F, (Finset.univ.filter (fun z : F => (P y).eval z ≠ (Q y).eval z)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun y _ => (Finset.card_filter _ _).symm)
  rw [hsum]
  have hper : ∀ y ∈ Finset.univ.filter (fun y : F => P y ≠ Q y),
      Fintype.card F - d ≤ (Finset.univ.filter (fun z : F => (P y).eval z ≠ (Q y).eval z)).card := by
    intro y hy
    have hpq := (Finset.mem_filter.mp hy).2
    have hagree := card_agree_field_le d (P y) (Q y) (hP y) (hQ y) hpq
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
      (p := fun z : F => (P y).eval z = (Q y).eval z)
    rw [Finset.card_univ] at hsplit
    have hne : (Finset.univ.filter (fun z : F => ¬ (P y).eval z = (Q y).eval z)).card
        = (Finset.univ.filter (fun z : F => (P y).eval z ≠ (Q y).eval z)).card := rfl
    omega
  calc (Finset.univ.filter (fun y : F => P y ≠ Q y)).card * (Fintype.card F - d)
      = ∑ _y ∈ Finset.univ.filter (fun y : F => P y ≠ Q y), (Fintype.card F - d) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ y ∈ Finset.univ.filter (fun y : F => P y ≠ Q y),
          (Finset.univ.filter (fun z : F => (P y).eval z ≠ (Q y).eval z)).card :=
        Finset.sum_le_sum hper
    _ ≤ ∑ y : F, (Finset.univ.filter (fun z : F => (P y).eval z ≠ (Q y).eval z)).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

/-- The bad-row fraction is `≤ 2c·|F|` when the row table is `c`-close to `G`. -/
theorem badRows_frac_le (P : F → Polynomial F) (G : MvPolynomial (Fin 2) F) (r : ℕ) {c : ℝ}
    (hP : ∀ y, (P y).natDegree ≤ 2 * r) (hGr : ∀ y, (rowOf G y).natDegree ≤ 2 * r)
    (h4r : 4 * r ≤ Fintype.card F)
    (hclose : dist2 (fun y z => (P y).eval z) (fun y z => MvPolynomial.eval ![y, z] G) ≤ c) :
    ((Finset.univ.filter (fun y => P y ≠ rowOf G y)).card : ℝ) ≤ 2 * c * Fintype.card F := by
  classical
  have hcardF : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have h2r : 2 * r ≤ Fintype.card F := by omega
  have hbad := badRows_card_le P (rowOf G) (2 * r) hP hGr
  have hfeq : (Finset.univ.filter (fun p : F × F => (P p.1).eval p.2 ≠ (rowOf G p.1).eval p.2))
      = Finset.univ.filter (fun p : F × F => (P p.1).eval p.2 ≠ MvPolynomial.eval ![p.1, p.2] G) :=
    Finset.filter_congr (fun p _ => by rw [rowOf_eval])
  have hev : dist2 (fun y z => (P y).eval z) (fun y z => MvPolynomial.eval ![y, z] G)
      = ((Finset.univ.filter (fun p : F × F => (P p.1).eval p.2 ≠ (rowOf G p.1).eval p.2)).card : ℝ)
        / (Fintype.card F : ℝ) ^ 2 := by
    rw [dist2, eventProb_eq_filter_card_div, Finset.filter_congr_decidable, hfeq, Fintype.card_prod]
    push_cast; ring
  have hRHS : ((Finset.univ.filter (fun p : F × F => (P p.1).eval p.2 ≠ (rowOf G p.1).eval p.2)).card : ℝ)
      ≤ c * (Fintype.card F : ℝ) ^ 2 := by
    rw [hev, div_le_iff₀ (by positivity)] at hclose
    nlinarith [hclose]
  have hcast : ((Finset.univ.filter (fun y => P y ≠ rowOf G y)).card : ℝ) * ((Fintype.card F : ℝ) - 2 * r)
      ≤ c * (Fintype.card F : ℝ) ^ 2 := by
    have hc1 : ((Finset.univ.filter (fun y => P y ≠ rowOf G y)).card : ℝ) * ((Fintype.card F : ℝ) - 2 * r)
        = (((Finset.univ.filter (fun y => P y ≠ rowOf G y)).card * (Fintype.card F - 2 * r) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub h2r]; push_cast; ring
    rw [hc1]
    exact le_trans (by exact_mod_cast hbad) hRHS
  have hhalf : (Fintype.card F : ℝ) / 2 ≤ (Fintype.card F : ℝ) - 2 * r := by
    have h4 : (4 * r : ℝ) ≤ Fintype.card F := by exact_mod_cast h4r
    linarith
  have hnn : (0 : ℝ) ≤ (Finset.univ.filter (fun y => P y ≠ rowOf G y)).card := Nat.cast_nonneg _
  nlinarith [hcast, hhalf, hcardF, hnn]

/-- The bad-column fraction is `≤ 2c·|F|` when the column table is `c`-close to `G`. -/
theorem badCols_frac_le (P : F → Polynomial F) (G : MvPolynomial (Fin 2) F) (r : ℕ) {c : ℝ}
    (hP : ∀ z, (P z).natDegree ≤ 2 * r) (hGc : ∀ z, (colOf G z).natDegree ≤ 2 * r)
    (h4r : 4 * r ≤ Fintype.card F)
    (hclose : dist2 (fun y z => (P z).eval y) (fun y z => MvPolynomial.eval ![y, z] G) ≤ c) :
    ((Finset.univ.filter (fun z => P z ≠ colOf G z)).card : ℝ) ≤ 2 * c * Fintype.card F := by
  classical
  have hcardF : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have h2r : 2 * r ≤ Fintype.card F := by omega
  have hbad := badCols_card_le P (colOf G) (2 * r) hP hGc
  have hfeq : (Finset.univ.filter (fun p : F × F => (P p.2).eval p.1 ≠ (colOf G p.2).eval p.1))
      = Finset.univ.filter (fun p : F × F => (P p.2).eval p.1 ≠ MvPolynomial.eval ![p.1, p.2] G) :=
    Finset.filter_congr (fun p _ => by rw [colOf_eval])
  have hev : dist2 (fun y z => (P z).eval y) (fun y z => MvPolynomial.eval ![y, z] G)
      = ((Finset.univ.filter (fun p : F × F => (P p.2).eval p.1 ≠ (colOf G p.2).eval p.1)).card : ℝ)
        / (Fintype.card F : ℝ) ^ 2 := by
    rw [dist2, eventProb_eq_filter_card_div, Finset.filter_congr_decidable, hfeq, Fintype.card_prod]
    push_cast; ring
  have hRHS : ((Finset.univ.filter (fun p : F × F => (P p.2).eval p.1 ≠ (colOf G p.2).eval p.1)).card : ℝ)
      ≤ c * (Fintype.card F : ℝ) ^ 2 := by
    rw [hev, div_le_iff₀ (by positivity)] at hclose
    nlinarith [hclose]
  have hcast : ((Finset.univ.filter (fun z => P z ≠ colOf G z)).card : ℝ) * ((Fintype.card F : ℝ) - 2 * r)
      ≤ c * (Fintype.card F : ℝ) ^ 2 := by
    have hc1 : ((Finset.univ.filter (fun z => P z ≠ colOf G z)).card : ℝ) * ((Fintype.card F : ℝ) - 2 * r)
        = (((Finset.univ.filter (fun z => P z ≠ colOf G z)).card * (Fintype.card F - 2 * r) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub h2r]; push_cast; ring
    rw [hc1]
    exact le_trans (by exact_mod_cast hbad) hRHS
  have hhalf : (Fintype.card F : ℝ) / 2 ≤ (Fintype.card F : ℝ) - 2 * r := by
    have h4 : (4 * r : ℝ) ≤ Fintype.card F := by exact_mod_cast h4r
    linarith
  have hnn : (0 : ℝ) ≤ (Finset.univ.filter (fun z => P z ≠ colOf G z)).card := Nat.cast_nonneg _
  nlinarith [hcast, hhalf, hcardF, hnn]

/-- **Column equality (core of Cor 70).**  Given the stitched `G`, if `R` matches the
rows of `G` except on `nB` rows, the `R`-table at column `z0` matches `A` except on
`nRcol` rows, the candidate `C z0` matches `A` at column `z0` except on `nC0` rows, and
the counts separate, then `C z0 = G(·, z0)`. -/
theorem column_eq_candidate (G : MvPolynomial (Fin 2) F) (A : F → F → F) (r : ℕ)
    (R C : F → Polynomial F) (z0 : F) (hCz0 : (C z0).natDegree ≤ r)
    (hGdeg : (colOf G z0).natDegree ≤ 2 * r) {nB nRcol nC0 : ℕ}
    (hbad : (Finset.univ.filter (fun y => R y ≠ rowOf G y)).card ≤ nB)
    (hRcol : (Finset.univ.filter (fun y => A y z0 ≠ (R y).eval z0)).card ≤ nRcol)
    (hC0 : (Finset.univ.filter (fun y => A y z0 ≠ (C z0).eval y)).card ≤ nC0)
    (hsep : nC0 + (nB + nRcol) + 2 * r < Fintype.card F) :
    C z0 = colOf G z0 := by
  classical
  refine eq_of_close_to_common (2 * r) (C z0) (colOf G z0) (fun y => A y z0) nC0 (nB + nRcol)
    (le_trans hCz0 (by omega)) hGdeg ?_ ?_ hsep
  · refine le_trans (le_of_eq ?_) hC0
    congr 1; exact Finset.filter_congr (fun y _ => by rw [ne_comm])
  · -- the colOf-vs-A disagreement set is inside the bad-row ∪ Rcol-slice union
    have hsub : Finset.univ.filter (fun y => (colOf G z0).eval y ≠ A y z0)
        ⊆ Finset.univ.filter (fun y => R y ≠ rowOf G y)
          ∪ Finset.univ.filter (fun y => A y z0 ≠ (R y).eval z0) := by
      intro y hy
      rw [Finset.mem_filter] at hy
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_contra hc
      rw [not_or] at hc
      apply hy.2
      have h1 : R y = rowOf G y := by by_contra h; exact hc.1 ⟨Finset.mem_univ y, h⟩
      have h2 : A y z0 = (R y).eval z0 := by by_contra h; exact hc.2 ⟨Finset.mem_univ y, h⟩
      rw [colOf_eval, ← rowOf_eval, ← h1, h2]
    exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))

/-- **Row equality (core of Cor 70), symmetric to `column_eq_candidate`.** -/
theorem row_eq_candidate (G : MvPolynomial (Fin 2) F) (A : F → F → F) (r : ℕ)
    (R C : F → Polynomial F) (y0 : F) (hRy0 : (R y0).natDegree ≤ r)
    (hGdeg : (rowOf G y0).natDegree ≤ 2 * r) {nB nCrow nR0 : ℕ}
    (hbad : (Finset.univ.filter (fun z => C z ≠ colOf G z)).card ≤ nB)
    (hCrow : (Finset.univ.filter (fun z => A y0 z ≠ (C z).eval y0)).card ≤ nCrow)
    (hR0 : (Finset.univ.filter (fun z => A y0 z ≠ (R y0).eval z)).card ≤ nR0)
    (hsep : nR0 + (nB + nCrow) + 2 * r < Fintype.card F) :
    R y0 = rowOf G y0 := by
  classical
  refine eq_of_close_to_common (2 * r) (R y0) (rowOf G y0) (fun z => A y0 z) nR0 (nB + nCrow)
    (le_trans hRy0 (by omega)) hGdeg ?_ ?_ hsep
  · refine le_trans (le_of_eq ?_) hR0
    congr 1; exact Finset.filter_congr (fun z _ => by rw [ne_comm])
  · have hsub : Finset.univ.filter (fun z => (rowOf G y0).eval z ≠ A y0 z)
        ⊆ Finset.univ.filter (fun z => C z ≠ colOf G z)
          ∪ Finset.univ.filter (fun z => A y0 z ≠ (C z).eval y0) := by
      intro z hz
      rw [Finset.mem_filter] at hz
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_contra hc
      rw [not_or] at hc
      apply hz.2
      have h1 : C z = colOf G z := by by_contra h; exact hc.1 ⟨Finset.mem_univ z, h⟩
      have h2 : A y0 z = (C z).eval y0 := by by_contra h; exact hc.2 ⟨Finset.mem_univ z, h⟩
      rw [rowOf_eval, ← colOf_eval, ← h1, h2]
    exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))

/-- The disagreement count is the complement of the agreement count. -/
theorem card_disagree_add_agreeCount (g : F → F) (p : Polynomial F) :
    (Finset.univ.filter (fun x : F => p.eval x ≠ g x)).card + agreeCount g p
      = Fintype.card F := by
  classical
  rw [agreeCount, add_comm, ← Finset.card_univ]
  exact Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (p := fun x : F => p.eval x = g x)

/-- Bestness transfers a disagreement bound: if `p` agrees with `g` at least as often as
`q`, then `p` disagrees no more than `q`. -/
theorem card_disagree_le_of_agreeCount_ge (g : F → F) (p q : Polynomial F)
    (hbest : agreeCount g q ≤ agreeCount g p) :
    (Finset.univ.filter (fun x : F => p.eval x ≠ g x)).card
      ≤ (Finset.univ.filter (fun x : F => q.eval x ≠ g x)).card := by
  have hp := card_disagree_add_agreeCount g p
  have hq := card_disagree_add_agreeCount g q
  omega

/-- **Column equality via bestness (Cor 70, target-column form).** Same as
`column_eq_candidate`, but the target candidate `C z0` need only be best for column `z0`
(`agreeCount ≥` that of `colOf G z0`) instead of satisfying an explicit count bound. Lemma 71
supplies this via `agreeCount_le_bestLineOracle`. -/
theorem column_eq_candidate_best (G : MvPolynomial (Fin 2) F) (A : F → F → F) (r : ℕ)
    (R C : F → Polynomial F) (z0 : F) (hCz0 : (C z0).natDegree ≤ r)
    (hGdeg : (colOf G z0).natDegree ≤ r) {nB nRcol : ℕ}
    (hbad : (Finset.univ.filter (fun y => R y ≠ rowOf G y)).card ≤ nB)
    (hRcol : (Finset.univ.filter (fun y => A y z0 ≠ (R y).eval z0)).card ≤ nRcol)
    (hbest : agreeCount (fun y => A y z0) (colOf G z0) ≤ agreeCount (fun y => A y z0) (C z0))
    (hsep : (nB + nRcol) + (nB + nRcol) + r < Fintype.card F) :
    C z0 = colOf G z0 := by
  classical
  -- The `colOf G z0` vs `A` disagreement set sits inside the bad-row ∪ Rcol-slice union.
  have hkG : (Finset.univ.filter (fun y => (colOf G z0).eval y ≠ A y z0)).card ≤ nB + nRcol := by
    have hsub : Finset.univ.filter (fun y => (colOf G z0).eval y ≠ A y z0)
        ⊆ Finset.univ.filter (fun y => R y ≠ rowOf G y)
          ∪ Finset.univ.filter (fun y => A y z0 ≠ (R y).eval z0) := by
      intro y hy
      rw [Finset.mem_filter] at hy
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_contra hc
      rw [not_or] at hc
      apply hy.2
      have h1 : R y = rowOf G y := by by_contra h; exact hc.1 ⟨Finset.mem_univ y, h⟩
      have h2 : A y z0 = (R y).eval z0 := by by_contra h; exact hc.2 ⟨Finset.mem_univ y, h⟩
      rw [colOf_eval, ← rowOf_eval, ← h1, h2]
    exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
  -- Bestness pushes `C z0`'s disagreement below `colOf G z0`'s.
  have hCdis : (Finset.univ.filter (fun y => (C z0).eval y ≠ A y z0)).card ≤ nB + nRcol :=
    le_trans (card_disagree_le_of_agreeCount_ge (fun y => A y z0) (C z0) (colOf G z0) hbest) hkG
  refine eq_of_close_to_common r (C z0) (colOf G z0) (fun y => A y z0) (nB + nRcol) (nB + nRcol)
    hCz0 hGdeg hCdis hkG hsep

/-- **Row equality via bestness (Cor 70, target-row form), symmetric.** -/
theorem row_eq_candidate_best (G : MvPolynomial (Fin 2) F) (A : F → F → F) (r : ℕ)
    (R C : F → Polynomial F) (y0 : F) (hRy0 : (R y0).natDegree ≤ r)
    (hGdeg : (rowOf G y0).natDegree ≤ r) {nB nCrow : ℕ}
    (hbad : (Finset.univ.filter (fun z => C z ≠ colOf G z)).card ≤ nB)
    (hCrow : (Finset.univ.filter (fun z => A y0 z ≠ (C z).eval y0)).card ≤ nCrow)
    (hbest : agreeCount (fun z => A y0 z) (rowOf G y0) ≤ agreeCount (fun z => A y0 z) (R y0))
    (hsep : (nB + nCrow) + (nB + nCrow) + r < Fintype.card F) :
    R y0 = rowOf G y0 := by
  classical
  have hkG : (Finset.univ.filter (fun z => (rowOf G y0).eval z ≠ A y0 z)).card ≤ nB + nCrow := by
    have hsub : Finset.univ.filter (fun z => (rowOf G y0).eval z ≠ A y0 z)
        ⊆ Finset.univ.filter (fun z => C z ≠ colOf G z)
          ∪ Finset.univ.filter (fun z => A y0 z ≠ (C z).eval y0) := by
      intro z hz
      rw [Finset.mem_filter] at hz
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_contra hc
      rw [not_or] at hc
      apply hz.2
      have h1 : C z = colOf G z := by by_contra h; exact hc.1 ⟨Finset.mem_univ z, h⟩
      have h2 : A y0 z = (C z).eval y0 := by by_contra h; exact hc.2 ⟨Finset.mem_univ z, h⟩
      rw [rowOf_eval, ← colOf_eval, ← h1, h2]
    exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
  have hRdis : (Finset.univ.filter (fun z => (R y0).eval z ≠ A y0 z)).card ≤ nB + nCrow :=
    le_trans (card_disagree_le_of_agreeCount_ge (fun z => A y0 z) (R y0) (rowOf G y0) hbest) hkG
  refine eq_of_close_to_common r (R y0) (rowOf G y0) (fun z => A y0 z) (nB + nCrow) (nB + nCrow)
    hRy0 hGdeg hRdis hkG hsep

/-- **Candidate point-consistency (ALMSS Corollary 70).** Given row/column candidate
families `R, C` (degree `≤ r`) whose tables are `ε`-close to a matrix `A`, and a corner
`(y0, z0)` at which both candidates also match `A` on their respective target slices and
cross slices (counts bounded by `nRcol, nC0, nCrow, nR0`), the candidate values agree at
the corner: `(R y0).eval z0 = (C z0).eval y0`.

The proof stitches `A` into a bidegree-`≤r` polynomial `G` (`bivariate_stitch`), shows that `R`
matches the rows of `G` and `C` the columns except on a `14ε`-fraction
(`badRows_frac_le`/`badCols_frac_le`), and uses `column_eq_candidate`/`row_eq_candidate` to force
`C z0 = G(·, z0)` and `R y0 = G(y0, ·)`, whence both corner values equal `eval ![y0,z0] G`. -/
theorem candidate_point_consistency (A : F → F → F) (r : ℕ) {ε : ℝ}
    (hq : 150 * r ^ 3 ≤ Fintype.card F) (hε : ε ≤ 1 / 20)
    (R C : F → Polynomial F) (hR : ∀ y, (R y).natDegree ≤ r) (hC : ∀ z, (C z).natDegree ≤ r)
    (hRclose : dist2 A (fun y z => (R y).eval z) ≤ ε)
    (hCclose : dist2 A (fun y z => (C z).eval y) ≤ ε)
    (y0 z0 : F) {nRcol nC0 nCrow nR0 : ℕ}
    (hRcol : (Finset.univ.filter (fun y => A y z0 ≠ (R y).eval z0)).card ≤ nRcol)
    (hC0 : (Finset.univ.filter (fun y => A y z0 ≠ (C z0).eval y)).card ≤ nC0)
    (hCrow : (Finset.univ.filter (fun z => A y0 z ≠ (C z).eval y0)).card ≤ nCrow)
    (hR0 : (Finset.univ.filter (fun z => A y0 z ≠ (R y0).eval z)).card ≤ nR0)
    (hsep : (nRcol + nC0 + nCrow + nR0 : ℝ) + 14 * ε * Fintype.card F + 2 * r
        < Fintype.card F) :
    (R y0).eval z0 = (C z0).eval y0 := by
  classical
  obtain ⟨G, hG0, hG1, hGdist⟩ := bivariate_stitch A r ε hq hε
    (le_trans (dist2_Rtab_le_candidate A r R hR) hRclose)
    (le_trans (dist2_Ktab_le_candidate A r C hC) hCclose)
  have h4r : 4 * r ≤ Fintype.card F := by
    have hr3 : r ≤ r ^ 3 := Nat.le_self_pow (by norm_num) r
    nlinarith [hq, hr3]
  have hGtot : G.totalDegree ≤ 2 * r := le_trans (totalDegree_le_degreeOf_add G) (by omega)
  have hGtotR : ∀ y, (rowOf G y).natDegree ≤ 2 * r := fun y => le_trans (rowOf_natDegree_le G y) hGtot
  have hGtotC : ∀ z, (colOf G z).natDegree ≤ 2 * r := fun z => le_trans (colOf_natDegree_le G z) hGtot
  have hR2 : ∀ y, (R y).natDegree ≤ 2 * r := fun y => le_trans (hR y) (by omega)
  have hC2 : ∀ z, (C z).natDegree ≤ 2 * r := fun z => le_trans (hC z) (by omega)
  have hRG : dist2 (fun y z => (R y).eval z) (fun y z => MvPolynomial.eval ![y, z] G) ≤ 7 * ε := by
    refine le_trans (dist2_triangle _ A _) ?_
    rw [dist2_comm (fun y z => (R y).eval z) A]; linarith [hRclose, hGdist]
  have hCG : dist2 (fun y z => (C z).eval y) (fun y z => MvPolynomial.eval ![y, z] G) ≤ 7 * ε := by
    refine le_trans (dist2_triangle _ A _) ?_
    rw [dist2_comm (fun y z => (C z).eval y) A]; linarith [hCclose, hGdist]
  have hnB : ((Finset.univ.filter (fun y => R y ≠ rowOf G y)).card : ℝ) ≤ 14 * ε * Fintype.card F := by
    have := badRows_frac_le R G r hR2 hGtotR h4r hRG; linarith
  have hnB' : ((Finset.univ.filter (fun z => C z ≠ colOf G z)).card : ℝ) ≤ 14 * ε * Fintype.card F := by
    have := badCols_frac_le C G r hC2 hGtotC h4r hCG; linarith
  have hcol : C z0 = colOf G z0 := by
    refine column_eq_candidate G A r R C z0 (hC z0) (hGtotC z0) le_rfl hRcol hC0 ?_
    have : (nC0 + ((Finset.univ.filter (fun y => R y ≠ rowOf G y)).card + nRcol) + 2 * r : ℝ)
        < Fintype.card F := by
      nlinarith [hnB, hsep, Nat.cast_nonneg (α := ℝ) nRcol, Nat.cast_nonneg (α := ℝ) nC0,
        Nat.cast_nonneg (α := ℝ) nCrow, Nat.cast_nonneg (α := ℝ) nR0]
    exact_mod_cast this
  have hrow : R y0 = rowOf G y0 := by
    refine row_eq_candidate G A r R C y0 (hR y0) (hGtotR y0) le_rfl hCrow hR0 ?_
    have : (nR0 + ((Finset.univ.filter (fun z => C z ≠ colOf G z)).card + nCrow) + 2 * r : ℝ)
        < Fintype.card F := by
      nlinarith [hnB', hsep, Nat.cast_nonneg (α := ℝ) nRcol, Nat.cast_nonneg (α := ℝ) nC0,
        Nat.cast_nonneg (α := ℝ) nCrow, Nat.cast_nonneg (α := ℝ) nR0]
    exact_mod_cast this
  rw [hrow, rowOf_eval, ← colOf_eval, hcol]

/-- **Candidate point-consistency, bestness form (ALMSS Corollary 70 as stated in the paper).**
Same as `candidate_point_consistency`, but the target row/column candidates `R y0`, `C z0` are
assumed best among degree-`≤r` polynomials for their target slice, instead of satisfying the
explicit count bounds `nR0`, `nC0`. Only the two cross-slice counts `nRcol`, `nCrow` remain.
Lemma 71 uses this form: there the target candidates are the charted `bestLineOracle`s, which
are best by `agreeCount_le_bestLineOracle`, while their line failure over a fixed basepoint has
no useful Markov bound. -/
theorem candidate_point_consistency_best (A : F → F → F) (r : ℕ) {ε : ℝ}
    (hq : 150 * r ^ 3 ≤ Fintype.card F) (hε : ε ≤ 1 / 20)
    (R C : F → Polynomial F) (hR : ∀ y, (R y).natDegree ≤ r) (hC : ∀ z, (C z).natDegree ≤ r)
    (hRclose : dist2 A (fun y z => (R y).eval z) ≤ ε)
    (hCclose : dist2 A (fun y z => (C z).eval y) ≤ ε)
    (y0 z0 : F) {nRcol nCrow : ℕ}
    (hRcol : (Finset.univ.filter (fun y => A y z0 ≠ (R y).eval z0)).card ≤ nRcol)
    (hCrow : (Finset.univ.filter (fun z => A y0 z ≠ (C z).eval y0)).card ≤ nCrow)
    (hCbest : ∀ q : Polynomial F, q.natDegree ≤ r →
      agreeCount (fun y => A y z0) q ≤ agreeCount (fun y => A y z0) (C z0))
    (hRbest : ∀ q : Polynomial F, q.natDegree ≤ r →
      agreeCount (fun z => A y0 z) q ≤ agreeCount (fun z => A y0 z) (R y0))
    (hsep : (2 * (nRcol + nCrow) : ℝ) + 28 * ε * Fintype.card F + r < Fintype.card F) :
    (R y0).eval z0 = (C z0).eval y0 := by
  classical
  obtain ⟨G, hG0, hG1, hGdist⟩ := bivariate_stitch A r ε hq hε
    (le_trans (dist2_Rtab_le_candidate A r R hR) hRclose)
    (le_trans (dist2_Ktab_le_candidate A r C hC) hCclose)
  have h4r : 4 * r ≤ Fintype.card F := by
    have hr3 : r ≤ r ^ 3 := Nat.le_self_pow (by norm_num) r
    nlinarith [hq, hr3]
  have hGtot : G.totalDegree ≤ 2 * r := le_trans (totalDegree_le_degreeOf_add G) (by omega)
  have hGr0 : (colOf G z0).natDegree ≤ r := le_trans (colOf_natDegree_le_degreeOf G z0) hG0
  have hGr1 : (rowOf G y0).natDegree ≤ r := le_trans (rowOf_natDegree_le_degreeOf G y0) hG1
  have hR2 : ∀ y, (R y).natDegree ≤ 2 * r := fun y => le_trans (hR y) (by omega)
  have hC2 : ∀ z, (C z).natDegree ≤ 2 * r := fun z => le_trans (hC z) (by omega)
  have hGtotR : ∀ y, (rowOf G y).natDegree ≤ 2 * r := fun y => le_trans (rowOf_natDegree_le G y) hGtot
  have hGtotC : ∀ z, (colOf G z).natDegree ≤ 2 * r := fun z => le_trans (colOf_natDegree_le G z) hGtot
  have hRG : dist2 (fun y z => (R y).eval z) (fun y z => MvPolynomial.eval ![y, z] G) ≤ 7 * ε := by
    refine le_trans (dist2_triangle _ A _) ?_
    rw [dist2_comm (fun y z => (R y).eval z) A]; linarith [hRclose, hGdist]
  have hCG : dist2 (fun y z => (C z).eval y) (fun y z => MvPolynomial.eval ![y, z] G) ≤ 7 * ε := by
    refine le_trans (dist2_triangle _ A _) ?_
    rw [dist2_comm (fun y z => (C z).eval y) A]; linarith [hCclose, hGdist]
  have hnB : ((Finset.univ.filter (fun y => R y ≠ rowOf G y)).card : ℝ) ≤ 14 * ε * Fintype.card F := by
    have := badRows_frac_le R G r hR2 hGtotR h4r hRG; linarith
  have hnB' : ((Finset.univ.filter (fun z => C z ≠ colOf G z)).card : ℝ) ≤ 14 * ε * Fintype.card F := by
    have := badCols_frac_le C G r hC2 hGtotC h4r hCG; linarith
  have hcol : C z0 = colOf G z0 := by
    refine column_eq_candidate_best G A r R C z0 (hC z0) hGr0 le_rfl hRcol (hCbest _ hGr0) ?_
    have : (((Finset.univ.filter (fun y => R y ≠ rowOf G y)).card + nRcol)
        + ((Finset.univ.filter (fun y => R y ≠ rowOf G y)).card + nRcol) + r : ℝ)
        < Fintype.card F := by
      nlinarith [hnB, hsep, Nat.cast_nonneg (α := ℝ) nRcol, Nat.cast_nonneg (α := ℝ) nCrow]
    exact_mod_cast this
  have hrow : R y0 = rowOf G y0 := by
    refine row_eq_candidate_best G A r R C y0 (hR y0) hGr1 le_rfl hCrow (hRbest _ hGr1) ?_
    have : (((Finset.univ.filter (fun z => C z ≠ colOf G z)).card + nCrow)
        + ((Finset.univ.filter (fun z => C z ≠ colOf G z)).card + nCrow) + r : ℝ)
        < Fintype.card F := by
      nlinarith [hnB', hsep, Nat.cast_nonneg (α := ℝ) nRcol, Nat.cast_nonneg (α := ℝ) nCrow]
    exact_mod_cast this
  rw [hrow, rowOf_eval, ← colOf_eval, hcol]

/-- **Candidate point-consistency, mixed form (for Lemma 73).**  Target *column* `C z0`
is assumed *best* for its slice (bestness, free for a `bestLineOracle` of the
`fhat` table), while the target *row* `R y0` is only matched explicitly (count `nR0`).
This is exactly what the hybrid table of Lemma 73 supplies: `C 0 = bestLineOracle (fhat) x h`
is best for `fhat`'s column, but `R 0` is a candidate for the modified row. -/
theorem candidate_point_consistency_colBest_rowExplicit (A : F → F → F) (r : ℕ) {ε : ℝ}
    (hq : 150 * r ^ 3 ≤ Fintype.card F) (hε : ε ≤ 1 / 20)
    (R C : F → Polynomial F) (hR : ∀ y, (R y).natDegree ≤ r) (hC : ∀ z, (C z).natDegree ≤ r)
    (hRclose : dist2 A (fun y z => (R y).eval z) ≤ ε)
    (hCclose : dist2 A (fun y z => (C z).eval y) ≤ ε)
    (y0 z0 : F) {nRcol nCrow nR0 : ℕ}
    (hRcol : (Finset.univ.filter (fun y => A y z0 ≠ (R y).eval z0)).card ≤ nRcol)
    (hCrow : (Finset.univ.filter (fun z => A y0 z ≠ (C z).eval y0)).card ≤ nCrow)
    (hR0 : (Finset.univ.filter (fun z => A y0 z ≠ (R y0).eval z)).card ≤ nR0)
    (hCbest : ∀ q : Polynomial F, q.natDegree ≤ r →
      agreeCount (fun y => A y z0) q ≤ agreeCount (fun y => A y z0) (C z0))
    (hsep : (2 * nRcol + nCrow + nR0 : ℝ) + 28 * ε * Fintype.card F + 2 * r
        < Fintype.card F) :
    (R y0).eval z0 = (C z0).eval y0 := by
  classical
  have hεnn : 0 ≤ ε := le_trans (eventProb_nonneg _) hRclose
  have hcardnn : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
  obtain ⟨G, hG0, hG1, hGdist⟩ := bivariate_stitch A r ε hq hε
    (le_trans (dist2_Rtab_le_candidate A r R hR) hRclose)
    (le_trans (dist2_Ktab_le_candidate A r C hC) hCclose)
  have h4r : 4 * r ≤ Fintype.card F := by
    have hr3 : r ≤ r ^ 3 := Nat.le_self_pow (by norm_num) r
    nlinarith [hq, hr3]
  have hGtot : G.totalDegree ≤ 2 * r := le_trans (totalDegree_le_degreeOf_add G) (by omega)
  have hGr0 : (colOf G z0).natDegree ≤ r := le_trans (colOf_natDegree_le_degreeOf G z0) hG0
  have hR2 : ∀ y, (R y).natDegree ≤ 2 * r := fun y => le_trans (hR y) (by omega)
  have hC2 : ∀ z, (C z).natDegree ≤ 2 * r := fun z => le_trans (hC z) (by omega)
  have hGtotR : ∀ y, (rowOf G y).natDegree ≤ 2 * r := fun y => le_trans (rowOf_natDegree_le G y) hGtot
  have hGtotC : ∀ z, (colOf G z).natDegree ≤ 2 * r := fun z => le_trans (colOf_natDegree_le G z) hGtot
  have hRG : dist2 (fun y z => (R y).eval z) (fun y z => MvPolynomial.eval ![y, z] G) ≤ 7 * ε := by
    refine le_trans (dist2_triangle _ A _) ?_
    rw [dist2_comm (fun y z => (R y).eval z) A]; linarith [hRclose, hGdist]
  have hCG : dist2 (fun y z => (C z).eval y) (fun y z => MvPolynomial.eval ![y, z] G) ≤ 7 * ε := by
    refine le_trans (dist2_triangle _ A _) ?_
    rw [dist2_comm (fun y z => (C z).eval y) A]; linarith [hCclose, hGdist]
  have hnB : ((Finset.univ.filter (fun y => R y ≠ rowOf G y)).card : ℝ) ≤ 14 * ε * Fintype.card F := by
    have := badRows_frac_le R G r hR2 hGtotR h4r hRG; linarith
  have hnB' : ((Finset.univ.filter (fun z => C z ≠ colOf G z)).card : ℝ) ≤ 14 * ε * Fintype.card F := by
    have := badCols_frac_le C G r hC2 hGtotC h4r hCG; linarith
  have hcol : C z0 = colOf G z0 := by
    refine column_eq_candidate_best G A r R C z0 (hC z0) hGr0 le_rfl hRcol (hCbest _ hGr0) ?_
    have : (((Finset.univ.filter (fun y => R y ≠ rowOf G y)).card + nRcol)
        + ((Finset.univ.filter (fun y => R y ≠ rowOf G y)).card + nRcol) + r : ℝ)
        < Fintype.card F := by
      nlinarith [hnB, hsep, Nat.cast_nonneg (α := ℝ) nCrow, Nat.cast_nonneg (α := ℝ) nR0]
    exact_mod_cast this
  have hrow : R y0 = rowOf G y0 := by
    refine row_eq_candidate G A r R C y0 (hR y0) (hGtotR y0) le_rfl hCrow hR0 ?_
    have : (nR0 + ((Finset.univ.filter (fun z => C z ≠ colOf G z)).card + nCrow) + 2 * r : ℝ)
        < Fintype.card F := by
      nlinarith [hnB', hsep, hεnn, hcardnn, Nat.cast_nonneg (α := ℝ) nRcol]
    exact_mod_cast this
  rw [hrow, rowOf_eval, ← colOf_eval, hcol]

/-- **Charted plane-corner equality (deterministic core of Lemma 71).**  On a good plane
through `x` with directions `h₁, h₂` (charted row/column tables `ε`-close to the plane,
and the two *cross* corner slices small), the charted basepoint votes of the two lines
meeting at `x + t₀·h₁` agree:
`(bestLineOracle f r (x+t₀·h₁, h₂)).eval 0 = (bestLineOracle f r (x, h₁)).eval t₀`.
This is `candidate_point_consistency_best` at the corner `(t₀, 0)` of the plane, with the
target row/column candidates being the charted oracles themselves (bestness free). -/
theorem plane_charted_corner_eq (f : (Fin m → F) → F) (r : ℕ) (x h1 h2 : Fin m → F) (t0 : F)
    {ε : ℝ} (hq : 150 * r ^ 3 ≤ Fintype.card F) (hε : ε ≤ 1 / 20)
    (hRclose : dist2 (planeTable f x h1 h2) (CRtab f r x h1 h2) ≤ ε)
    (hCclose : dist2 (planeTable f x h1 h2) (CKtab f r x h1 h2) ≤ ε)
    {nRcol nCrow : ℕ}
    (hRcol : (Finset.univ.filter (fun y => planeTable f x h1 h2 y 0
        ≠ (bestLineOracle f r (lineMap x h1 y, h2)).eval 0)).card ≤ nRcol)
    (hCrow : (Finset.univ.filter (fun z => planeTable f x h1 h2 t0 z
        ≠ (bestLineOracle f r (lineMap x h2 z, h1)).eval t0)).card ≤ nCrow)
    (hsep : (2 * (nRcol + nCrow) : ℝ) + 28 * ε * Fintype.card F + r < Fintype.card F) :
    (bestLineOracle f r (lineMap x h1 t0, h2)).eval 0
      = (bestLineOracle f r (x, h1)).eval t0 := by
  have key := candidate_point_consistency_best (planeTable f x h1 h2) r hq hε
    (fun w => bestLineOracle f r (lineMap x h1 w, h2))
    (fun w => bestLineOracle f r (lineMap x h2 w, h1))
    (fun _ => bestLineOracle_degreeLE f r _) (fun _ => bestLineOracle_degreeLE f r _)
    hRclose hCclose t0 0 hRcol hCrow ?_ ?_ hsep
  · simp only [lineMap_zero] at key; exact key
  · intro q hq'
    have hAcol : (fun y => planeTable f x h1 h2 y 0) = (fun t => f (lineMap x h1 t)) := by
      funext y; show f (lineMap (lineMap x h1 y) h2 0) = f (lineMap x h1 y); rw [lineMap_zero]
    rw [hAcol]; simp only [lineMap_zero]
    exact agreeCount_le_bestLineOracle f r x h1 q hq'
  · intro q hq'
    exact agreeCount_le_bestLineOracle f r (lineMap x h1 t0) h2 q hq'

/-- **Markov on the row cross-slice fraction.**  The fraction of plane directions
`(h₁,h₂)` whose row cross-slice failure fraction is `≥ Kf` is at most `(δ+1/|F|)/Kf`. -/
theorem crossRcol_markov (f : (Fin m → F) → F) (r : ℕ) (x : Fin m → F) {Kf : ℝ} (hKf : 0 < Kf) :
    eventProb (fun a : (Fin m → F) × (Fin m → F) => Kf ≤
      eventProb (fun y : F => planeTable f x a.1 a.2 y 0
        ≠ (bestLineOracle f r (lineMap x a.1 y, a.2)).eval 0))
      ≤ (basepointFailRate f r + 1 / Fintype.card F) / Kf := by
  refine le_trans (eventProb_ge_le_avg_div' _ (fun a => eventProb_nonneg _) hKf) ?_
  have hbridge : (fun a : (Fin m → F) × (Fin m → F) =>
        eventProb (fun y : F => planeTable f x a.1 a.2 y 0
          ≠ (bestLineOracle f r (lineMap x a.1 y, a.2)).eval 0))
      = (fun a : (Fin m → F) × (Fin m → F) =>
        eventProb (fun y : F => f (lineMap x a.1 y)
          ≠ (bestLineOracle f r (lineMap x a.1 y, a.2)).eval 0)) := by
    funext a; refine congrArg eventProb ?_; funext y
    have hpt0 : planeTable f x a.1 a.2 y 0 = f (lineMap x a.1 y) := by
      show f (lineMap (lineMap x a.1 y) a.2 0) = _; rw [lineMap_zero]
    rw [hpt0]
  rw [hbridge]
  have hprod : Probability.avg (fun a : (Fin m → F) × (Fin m → F) =>
      eventProb (fun y : F => f (lineMap x a.1 y)
        ≠ (bestLineOracle f r (lineMap x a.1 y, a.2)).eval 0))
      = eventProb (fun p : ((Fin m → F) × (Fin m → F)) × F =>
        f (lineMap x p.1.1 p.2) ≠ (bestLineOracle f r (lineMap x p.1.1 p.2, p.1.2)).eval 0) :=
    (eventProb_prod_eq_avg_right (fun p : ((Fin m → F) × (Fin m → F)) × F =>
      f (lineMap x p.1.1 p.2) ≠ (bestLineOracle f r (lineMap x p.1.1 p.2, p.1.2)).eval 0)).symm
  rw [hprod]
  exact (div_le_div_iff_of_pos_right hKf).mpr (avg_crossRcol_le f r x)

/-- **Markov on the column cross-slice fraction.** -/
theorem crossCrow_markov (f : (Fin m → F) → F) (r : ℕ) (x : Fin m → F) (t0 : F)
    {Kf : ℝ} (hKf : 0 < Kf) :
    eventProb (fun a : (Fin m → F) × (Fin m → F) => Kf ≤
      eventProb (fun z : F => planeTable f x a.1 a.2 t0 z
        ≠ (bestLineOracle f r (lineMap x a.2 z, a.1)).eval t0))
      ≤ (basepointFailRate f r + 1 / Fintype.card F) / Kf := by
  refine le_trans (eventProb_ge_le_avg_div' _ (fun a => eventProb_nonneg _) hKf) ?_
  have hprod : Probability.avg (fun a : (Fin m → F) × (Fin m → F) =>
      eventProb (fun z : F => planeTable f x a.1 a.2 t0 z
        ≠ (bestLineOracle f r (lineMap x a.2 z, a.1)).eval t0))
      = eventProb (fun p : ((Fin m → F) × (Fin m → F)) × F =>
        f (lineMap (lineMap x p.1.1 t0) p.1.2 p.2)
          ≠ (bestLineOracle f r (lineMap x p.1.2 p.2, p.1.1)).eval t0) :=
    (eventProb_prod_eq_avg_right (fun p : ((Fin m → F) × (Fin m → F)) × F =>
      f (lineMap (lineMap x p.1.1 t0) p.1.2 p.2)
        ≠ (bestLineOracle f r (lineMap x p.1.2 p.2, p.1.1)).eval t0)).symm
  rw [hprod]
  exact (div_le_div_iff_of_pos_right hKf).mpr (avg_crossCrow_le f r x t0)

/-- Markov for the fixed-`x` plane row-distance. -/
theorem dist2Row_markov (f : (Fin m → F) → F) (r : ℕ) (x : Fin m → F) {ε : ℝ} (hε0 : 0 < ε) :
    eventProb (fun a : (Fin m → F) × (Fin m → F) =>
      ε ≤ dist2 (planeTable f x a.1 a.2) (CRtab f r x a.1 a.2))
      ≤ (lineFailRate f (bestLineOracle f r) + 1 / Fintype.card F) / ε :=
  le_trans (eventProb_ge_le_avg_div' _ (fun _ => eventProb_nonneg _) hε0)
    ((div_le_div_iff_of_pos_right hε0).mpr (avg_dist2_chartedRow_fixed_x_le f r x))

/-- Markov for the fixed-`x` plane column-distance. -/
theorem dist2Col_markov (f : (Fin m → F) → F) (r : ℕ) (x : Fin m → F) {ε : ℝ} (hε0 : 0 < ε) :
    eventProb (fun a : (Fin m → F) × (Fin m → F) =>
      ε ≤ dist2 (planeTable f x a.1 a.2) (CKtab f r x a.1 a.2))
      ≤ (lineFailRate f (bestLineOracle f r) + 1 / Fintype.card F) / ε :=
  le_trans (eventProb_ge_le_avg_div' _ (fun _ => eventProb_nonneg _) hε0)
    ((div_le_div_iff_of_pos_right hε0).mpr (avg_dist2_chartedCol_fixed_x_le f r x))

/-- **Line-polynomial intersection consistency (ALMSS Lemma 71).** For a fixed
basepoint `x` and corner `t₀`, over random plane directions `(h₁,h₂)`, the charted vote
of the line `(x+t₀·h₁, h₂)` at its basepoint and the vote of the line `(x, h₁)` at `t₀`
disagree with probability `≤ 2(δ+1/|F|)/ε + 2(δ+1/|F|)/Kf`. The parameters `ε` (plane
closeness) and `Kf` (cross-slice fraction) are free subject to `ε ≤ 1/20` and
`(4Kf+28ε)|F| + r ≤ |F|`. The proof combines `plane_charted_corner_eq` with four Markov bounds
(two plane distances, two cross slices). -/
theorem linePoly_intersection_consistency (f : (Fin m → F) → F) (r : ℕ) (x : Fin m → F) (t0 : F)
    {ε Kf : ℝ} (hq : 150 * r ^ 3 ≤ Fintype.card F) (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    (hKf : 0 < Kf)
    (hfeas : (4 * Kf + 28 * ε) * Fintype.card F + r ≤ Fintype.card F) :
    eventProb (fun a : (Fin m → F) × (Fin m → F) =>
      (bestLineOracle f r (lineMap x a.1 t0, a.2)).eval 0
        ≠ (bestLineOracle f r (x, a.1)).eval t0)
      ≤ 2 * (lineFailRate f (bestLineOracle f r) + 1 / Fintype.card F) / ε
          + 2 * (lineFailRate f (bestLineOracle f r) + 1 / Fintype.card F) / Kf := by
  classical
  have hcard : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hcontain : ∀ a : (Fin m → F) × (Fin m → F),
      ((bestLineOracle f r (lineMap x a.1 t0, a.2)).eval 0
          ≠ (bestLineOracle f r (x, a.1)).eval t0)
      → (ε ≤ dist2 (planeTable f x a.1 a.2) (CRtab f r x a.1 a.2))
        ∨ ((ε ≤ dist2 (planeTable f x a.1 a.2) (CKtab f r x a.1 a.2))
          ∨ ((Kf ≤ eventProb (fun y : F => planeTable f x a.1 a.2 y 0
                ≠ (bestLineOracle f r (lineMap x a.1 y, a.2)).eval 0))
            ∨ (Kf ≤ eventProb (fun z : F => planeTable f x a.1 a.2 t0 z
                ≠ (bestLineOracle f r (lineMap x a.2 z, a.1)).eval t0)))) := by
    intro a hbad
    by_contra hd
    push Not at hd
    obtain ⟨hD1, hD2, hD3, hD4⟩ := hd
    apply hbad
    have hRfrac : ((Finset.univ.filter (fun y : F => planeTable f x a.1 a.2 y 0
        ≠ (bestLineOracle f r (lineMap x a.1 y, a.2)).eval 0)).card : ℝ) < Kf * Fintype.card F := by
      rw [eventProb_eq_filter_card_div, Finset.filter_congr_decidable] at hD3
      rw [div_lt_iff₀ hcard] at hD3; exact hD3
    have hCfrac : ((Finset.univ.filter (fun z : F => planeTable f x a.1 a.2 t0 z
        ≠ (bestLineOracle f r (lineMap x a.2 z, a.1)).eval t0)).card : ℝ) < Kf * Fintype.card F := by
      rw [eventProb_eq_filter_card_div, Finset.filter_congr_decidable] at hD4
      rw [div_lt_iff₀ hcard] at hD4; exact hD4
    refine plane_charted_corner_eq f r x a.1 a.2 t0 hq hε (le_of_lt hD1) (le_of_lt hD2)
      (le_refl _) (le_refl _) ?_
    have hfeas' : 4 * Kf * Fintype.card F + 28 * ε * Fintype.card F + r ≤ Fintype.card F := by
      nlinarith [hfeas]
    nlinarith [hRfrac, hCfrac, hfeas']
  have hb1 := dist2Row_markov f r x hε0
  have hb2 := dist2Col_markov f r x hε0
  have hb3 : eventProb (fun a : (Fin m → F) × (Fin m → F) =>
      Kf ≤ eventProb (fun y : F => planeTable f x a.1 a.2 y 0
        ≠ (bestLineOracle f r (lineMap x a.1 y, a.2)).eval 0))
      ≤ (lineFailRate f (bestLineOracle f r) + 1 / Fintype.card F) / Kf := by
    rw [← basepointFailRate_eq_lineFailRate]; exact crossRcol_markov f r x hKf
  have hb4 : eventProb (fun a : (Fin m → F) × (Fin m → F) =>
      Kf ≤ eventProb (fun z : F => planeTable f x a.1 a.2 t0 z
        ≠ (bestLineOracle f r (lineMap x a.2 z, a.1)).eval t0))
      ≤ (lineFailRate f (bestLineOracle f r) + 1 / Fintype.card F) / Kf := by
    rw [← basepointFailRate_eq_lineFailRate]; exact crossCrow_markov f r x t0 hKf
  refine le_trans (eventProb_mono hcontain) ?_
  have ho1 := eventProb_or_le
    (fun a : (Fin m → F) × (Fin m → F) => ε ≤ dist2 (planeTable f x a.1 a.2) (CRtab f r x a.1 a.2))
    (fun a => (ε ≤ dist2 (planeTable f x a.1 a.2) (CKtab f r x a.1 a.2))
      ∨ ((Kf ≤ eventProb (fun y : F => planeTable f x a.1 a.2 y 0
            ≠ (bestLineOracle f r (lineMap x a.1 y, a.2)).eval 0))
        ∨ (Kf ≤ eventProb (fun z : F => planeTable f x a.1 a.2 t0 z
            ≠ (bestLineOracle f r (lineMap x a.2 z, a.1)).eval t0))))
  have ho2 := eventProb_or_le
    (fun a : (Fin m → F) × (Fin m → F) => ε ≤ dist2 (planeTable f x a.1 a.2) (CKtab f r x a.1 a.2))
    (fun a => (Kf ≤ eventProb (fun y : F => planeTable f x a.1 a.2 y 0
          ≠ (bestLineOracle f r (lineMap x a.1 y, a.2)).eval 0))
      ∨ (Kf ≤ eventProb (fun z : F => planeTable f x a.1 a.2 t0 z
          ≠ (bestLineOracle f r (lineMap x a.2 z, a.1)).eval t0)))
  have ho3 := eventProb_or_le
    (fun a : (Fin m → F) × (Fin m → F) => Kf ≤ eventProb (fun y : F => planeTable f x a.1 a.2 y 0
        ≠ (bestLineOracle f r (lineMap x a.1 y, a.2)).eval 0))
    (fun a : (Fin m → F) × (Fin m → F) => Kf ≤ eventProb (fun z : F => planeTable f x a.1 a.2 t0 z
        ≠ (bestLineOracle f r (lineMap x a.2 z, a.1)).eval t0))
  have hsplit : (2 : ℝ) * (lineFailRate f (bestLineOracle f r) + 1 / Fintype.card F) / ε
      = (lineFailRate f (bestLineOracle f r) + 1 / Fintype.card F) / ε
        + (lineFailRate f (bestLineOracle f r) + 1 / Fintype.card F) / ε := by ring
  have hsplit' : (2 : ℝ) * (lineFailRate f (bestLineOracle f r) + 1 / Fintype.card F) / Kf
      = (lineFailRate f (bestLineOracle f r) + 1 / Fintype.card F) / Kf
        + (lineFailRate f (bestLineOracle f r) + 1 / Fintype.card F) / Kf := by ring
  linarith [ho1, ho2, ho3, hb1, hb2, hb3, hb4]

/-- **Plurality transfer (ALMSS Corollary 72).**  For fixed `x, t`, over random direction
`h`, the corrected table `fhat` at `x+t·h` agrees with the charted vote of line `(x,h)`
at `t`, except with probability `≤ 2·η₇₁`.  Plurality dominance: if `fhat(x+t·h)` differs
from that vote, then (since `fhat` is the plurality of basepoint votes) at least half of
*all* directions `h'` vote differently at `x+t·h` — an event Lemma 71 bounds by `η₇₁`. -/
theorem fhat_linePoly_agreement (f : (Fin m → F) → F) (r : ℕ) (x : Fin m → F) (t : F)
    {ε Kf : ℝ} (hq : 150 * r ^ 3 ≤ Fintype.card F) (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    (hKf : 0 < Kf)
    (hfeas : (4 * Kf + 28 * ε) * Fintype.card F + r ≤ Fintype.card F) :
    eventProb (fun h : Fin m → F =>
      fhat f r (lineMap x h t) ≠ (bestLineOracle f r (x, h)).eval t)
      ≤ 2 * (2 * (lineFailRate f (bestLineOracle f r) + 1 / Fintype.card F) / ε
          + 2 * (lineFailRate f (bestLineOracle f r) + 1 / Fintype.card F) / Kf) := by
  classical
  set Z : (Fin m → F) → ℝ := fun h => eventProb (fun h' : Fin m → F =>
    (bestLineOracle f r (lineMap x h t, h')).eval 0 ≠ (bestLineOracle f r (x, h)).eval t) with hZ
  have hZavg : Probability.avg Z = eventProb (fun a : (Fin m → F) × (Fin m → F) =>
      (bestLineOracle f r (lineMap x a.1 t, a.2)).eval 0
        ≠ (bestLineOracle f r (x, a.1)).eval t) := by
    rw [eventProb_prod_eq_avg_right]
  set B : (Fin m → F) → Prop :=
    fun h => fhat f r (lineMap x h t) ≠ (bestLineOracle f r (x, h)).eval t with hB
  have hBhalf : ∀ h, B h → (1 / 2 : ℝ) ≤ Z h := by
    intro h hh
    have hne : pluralityValue
        (fun h' : Fin m → F => (bestLineOracle f r (lineMap x h t, h')).eval 0)
        ≠ (bestLineOracle f r (x, h)).eval t := by
      simpa [hB, fhat, bestLinePoly] using hh
    have hhalf := eventProb_eq_le_half_of_pluralityValue_ne
      (fun h' : Fin m → F => (bestLineOracle f r (lineMap x h t, h')).eval 0) hne
    have hsplit : eventProb (fun h' : Fin m → F =>
          (bestLineOracle f r (lineMap x h t, h')).eval 0 ≠ (bestLineOracle f r (x, h)).eval t)
        = 1 - eventProb (fun h' : Fin m → F =>
          (bestLineOracle f r (lineMap x h t, h')).eval 0 = (bestLineOracle f r (x, h)).eval t) :=
      eventProb_not_eq_one_sub _
    rw [hZ]; simp only; rw [hsplit]; linarith
  have hpoint : ∀ h, (if B h then (1 / 2 : ℝ) else 0) ≤ Z h := by
    intro h
    by_cases hh : B h
    · simp only [hh, ite_true]; exact hBhalf h hh
    · simp only [hh, ite_false]; exact eventProb_nonneg _
  have havg : Probability.avg (fun h => if B h then (1 / 2 : ℝ) else 0) = (1 / 2) * eventProb B := by
    unfold eventProb
    rw [← avg_const_mul]
    exact Probability.avg_eq_of_const (fun h => by by_cases hh : B h <;> simp [hh])
  have hmarkov : (1 / 2 : ℝ) * eventProb B ≤ Probability.avg Z := by
    rw [← havg]; exact avg_mono' hpoint
  rw [hZavg] at hmarkov
  have hL71 := linePoly_intersection_consistency f r x t hq hε0 hε hKf hfeas
  show eventProb B ≤ _
  linarith

/-- The Cor 72 bound `η₇₂ = 2·η₇₁`, a named abbreviation (independent of basepoint/`t`). -/
noncomputable def eta72 (f : (Fin m → F) → F) (r : ℕ) (ε Kf : ℝ) : ℝ :=
  2 * (2 * (lineFailRate f (bestLineOracle f r) + 1 / Fintype.card F) / ε
      + 2 * (lineFailRate f (bestLineOracle f r) + 1 / Fintype.card F) / Kf)

/-- Cor 72 restated with the `η₇₂` abbreviation (uniform over basepoint `x` and `t`). -/
theorem fhat_linePoly_agreement_le_eta72 (f : (Fin m → F) → F) (r : ℕ) (x : Fin m → F) (t : F)
    {ε Kf : ℝ} (hq : 150 * r ^ 3 ≤ Fintype.card F) (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    (hKf : 0 < Kf) (hfeas : (4 * Kf + 28 * ε) * Fintype.card F + r ≤ Fintype.card F) :
    eventProb (fun h : Fin m → F =>
      fhat f r (lineMap x h t) ≠ (bestLineOracle f r (x, h)).eval t) ≤ eta72 f r ε Kf :=
  fhat_linePoly_agreement f r x t hq hε0 hε hKf hfeas

/-! ### Hybrid table (ALMSS Lemma 73)

Lemma 73 upgrades the approximate agreement of Corollary 72 to an identity. Fix the target
line `(x, h)`. Over random auxiliary directions `h₁, h₂`, build a table whose `z≠0` part is an
`f`-plane (to which Lemma 71 and Corollary 72 apply) but whose `z=0` column is the corrected
`fhat`. The mixed form of Corollary 70
(`candidate_point_consistency_colBest_rowExplicit`) at the corner `(0,0)` forces
`(bestLineOracle f r (x,h₁)).eval 0 = (bestLineOracle (fhat f r) r (x,h)).eval 0`; Cor 72
at `t=0` gives `fhat f r x = (bestLineOracle f r (x,h₁)).eval 0`; their intersection (a
positive-probability event) proves the deterministic `fhat f r x =
(bestLineOracle (fhat f r) r (x,h)).eval 0`, whose RHS is `h₁,h₂`-independent. -/

/-- The hybrid table: the `z=0` column is the corrected `fhat` on the line `(x,h)`; for
`z≠0` it is the `f`-plane through `x+y·h` with directions `h₁, h₂` (sheared by `y`). -/
noncomputable def hybridTable (f : (Fin m → F) → F) (r : ℕ) (x h h1 h2 : Fin m → F)
    (y z : F) : F :=
  if z = 0 then fhat f r (lineMap x h y)
  else f (lineMap (lineMap x h y) (fun i => h1 i + y * h2 i) z)

/-- Hybrid row candidate: best oracle of the `f`-line through `x+y·h` in direction
`h₁+y·h₂` (matches the table off `z=0`). -/
noncomputable def hybridR (f : (Fin m → F) → F) (r : ℕ) (x h h1 h2 : Fin m → F)
    (y : F) : Polynomial F :=
  bestLineOracle f r (lineMap x h y, fun i => h1 i + y * h2 i)

/-- Hybrid column candidate: `z=0` is the best oracle of the `fhat` table on `(x,h)`;
`z≠0` is the `f`-line through `x+z·h₁` in direction `h+z·h₂`. -/
noncomputable def hybridC (f : (Fin m → F) → F) (r : ℕ) (x h h1 h2 : Fin m → F)
    (z : F) : Polynomial F :=
  if z = 0 then bestLineOracle (fhat f r) r (x, h)
  else bestLineOracle f r (lineMap x h1 z, fun i => h i + z * h2 i)

/-- Corner value of the hybrid row candidate: `(hybridR 0).eval 0 = vote of line (x,h₁)`. -/
theorem hybridR_zero_eval_zero (f : (Fin m → F) → F) (r : ℕ) (x h h1 h2 : Fin m → F) :
    (hybridR f r x h h1 h2 0).eval 0 = (bestLineOracle f r (x, h1)).eval 0 := by
  rw [hybridR, lineMap_zero]
  congr 3
  funext i; simp

/-- Corner value of the hybrid column candidate: `(hybridC 0).eval 0 = fhat-table vote`. -/
theorem hybridC_zero_eval_zero (f : (Fin m → F) → F) (r : ℕ) (x h h1 h2 : Fin m → F) :
    (hybridC f r x h h1 h2 0).eval 0 = (bestLineOracle (fhat f r) r (x, h)).eval 0 := by
  rw [hybridC, ite_eq_left rfl]

/-- The `z=0` column of the hybrid table is the corrected `fhat` on the line `(x,h)`. -/
theorem hybridTable_zero (f : (Fin m → F) → F) (r : ℕ) (x h h1 h2 : Fin m → F) (y : F) :
    hybridTable f r x h h1 h2 y 0 = fhat f r (lineMap x h y) := by
  rw [hybridTable, ite_eq_left rfl]

/-- Off `z=0`, the hybrid table is the `f`-plane, equal to the row line value. -/
theorem hybridTable_ne_zero (f : (Fin m → F) → F) (r : ℕ) (x h h1 h2 : Fin m → F) (y z : F)
    (hz : z ≠ 0) :
    hybridTable f r x h h1 h2 y z
      = f (lineMap (lineMap x h y) (fun i => h1 i + y * h2 i) z) := by
  rw [hybridTable, ite_eq_right hz]

omit [Fintype F] [DecidableEq F] in
/-- The hybrid plane point is symmetric: row-`y`/param-`z` of the row line equals
column-`z`/param-`y` of the column line (both `= x + y·h + z·h₁ + yz·h₂`). -/
theorem hybrid_swap (x h h1 h2 : Fin m → F) (y z : F) :
    lineMap (lineMap x h y) (fun i => h1 i + y * h2 i) z
      = lineMap (lineMap x h1 z) (fun i => h i + z * h2 i) y := by
  funext i; simp only [lineMap]; ring

/-- **Hybrid column-distance decomposition.**  The `z=0` column is the `fhat`-line-`(x,h)`
failure (an atom); each `z≠0` column is the `f`-line `(x+z·h₁, h+z·h₂)` failure. -/
theorem dist2_hybrid_colFail (f : (Fin m → F) → F) (r : ℕ) (x h h1 h2 : Fin m → F) :
    dist2 (hybridTable f r x h h1 h2) (fun y z => (hybridC f r x h h1 h2 z).eval y)
      = Probability.avg (fun z : F => if z = 0 then chartedLineFail (fhat f r) r x h
          else chartedLineFail f r (lineMap x h1 z) (fun i => h i + z * h2 i)) := by
  rw [dist2, eventProb_prod_eq_avg_left]
  congr 1
  funext z
  by_cases hz : z = 0
  · subst hz
    rw [ite_eq_left rfl, chartedLineFail]
    congr 1
    funext y
    rw [hybridTable_zero, hybridC, ite_eq_left rfl]
    exact propext ne_comm
  · rw [ite_eq_right hz, chartedLineFail]
    congr 1
    funext y
    rw [hybridTable_ne_zero _ _ _ _ _ _ _ _ hz, hybrid_swap, hybridC, ite_eq_right hz]
    exact propext ne_comm

/-- **Hybrid column, fixed `z ≠ 0`.**  Averaging the `f`-line `(x+z·h₁, h+z·h₂)` failure
over random `(h₁,h₂)` gives `δ` (basepoint uniform in `h₁`, direction uniform in `h₂`). -/
theorem hybridCol_fixed_z (f : (Fin m → F) → F) (r : ℕ) (x h : Fin m → F) {z : F} (hz : z ≠ 0) :
    Probability.avg (fun a : (Fin m → F) × (Fin m → F) =>
      chartedLineFail f r (lineMap x a.1 z) (fun i => h i + z * a.2 i))
      = lineFailRate f (bestLineOracle f r) := by
  rw [lineFailRate_eq_avg_chartedLineFail]
  exact avg_comp_equiv ((scaleAddEquiv x hz).prodCongr (scaleAddEquiv h hz))
    (fun b : (Fin m → F) × (Fin m → F) => chartedLineFail f r b.1 b.2)

/-- **Hybrid column-distance average `≤ δ + 1/|F|`** (over random `(h₁,h₂)`). -/
theorem hybrid_colClose_avg_le (f : (Fin m → F) → F) (r : ℕ) (x h : Fin m → F) :
    Probability.avg (fun a : (Fin m → F) × (Fin m → F) =>
      dist2 (hybridTable f r x h a.1 a.2) (fun y z => (hybridC f r x h a.1 a.2 z).eval y))
      ≤ lineFailRate f (bestLineOracle f r) + 1 / Fintype.card F := by
  rw [show (fun a : (Fin m → F) × (Fin m → F) =>
        dist2 (hybridTable f r x h a.1 a.2) (fun y z => (hybridC f r x h a.1 a.2 z).eval y))
      = (fun a => Probability.avg (fun z : F => if z = 0 then chartedLineFail (fhat f r) r x h
          else chartedLineFail f r (lineMap x a.1 z) (fun i => h i + z * a.2 i))) from
    funext fun a => dist2_hybrid_colFail f r x h a.1 a.2, avg_swap]
  refine avg_atom_split _ _ (fun z => ?_)
  by_cases hz : z = 0
  · simp only [ite_eq_left hz]
    have hnn : (0 : ℝ) ≤ lineFailRate f (bestLineOracle f r) := eventProb_nonneg _
    have h1 : Probability.avg (fun _ : (Fin m → F) × (Fin m → F) => chartedLineFail (fhat f r) r x h) ≤ 1 :=
      le_trans (avg_mono' (fun _ => chartedLineFail_le_one (fhat f r) r x h)) (le_of_eq avg_one)
    linarith
  · simp only [ite_eq_right hz]
    rw [hybridCol_fixed_z f r x h hz]
    linarith

/-- The `y=0` row of the hybrid table, off `z=0`, is the `f`-line `(x, h₁)` at `z`. -/
theorem hybridTable_zero_row (f : (Fin m → F) → F) (r : ℕ) (x h h1 h2 : Fin m → F) {z : F}
    (hz : z ≠ 0) :
    hybridTable f r x h h1 h2 0 z = f (lineMap x h1 z) := by
  rw [hybridTable_ne_zero _ _ _ _ _ _ _ _ hz]
  congr 1
  funext i; simp only [lineMap]; ring

/-- **Hybrid column cross-slice (target row `y₀=0`), fixed `z ≠ 0`.**  Averaging over
`(h₁,h₂)` gives `δ` (the column-`z` line `(x+z·h₁, h+z·h₂)` is uniform). -/
theorem hybrid_Crow_eventProb_fixed_z (f : (Fin m → F) → F) (r : ℕ) (x h : Fin m → F)
    {z : F} (hz : z ≠ 0) :
    eventProb (fun a : (Fin m → F) × (Fin m → F) =>
      hybridTable f r x h a.1 a.2 0 z ≠ (hybridC f r x h a.1 a.2 z).eval 0)
      = basepointFailRate f r := by
  rw [show (fun a : (Fin m → F) × (Fin m → F) =>
        hybridTable f r x h a.1 a.2 0 z ≠ (hybridC f r x h a.1 a.2 z).eval 0)
      = (fun a => f (lineMap x a.1 z)
          ≠ (bestLineOracle f r (lineMap x a.1 z, fun i => h i + z * a.2 i)).eval 0) from
    funext fun a => by rw [hybridTable_zero_row _ _ _ _ _ _ hz, hybridC, ite_eq_right hz],
    eventProb_equiv ((scaleAddEquiv x hz).prodCongr (scaleAddEquiv h hz))
      (fun a : (Fin m → F) × (Fin m → F) => f (lineMap x a.1 z)
          ≠ (bestLineOracle f r (lineMap x a.1 z, fun i => h i + z * a.2 i)).eval 0)
      (fun b : (Fin m → F) × (Fin m → F) => f b.1 ≠ (bestLineOracle f r (b.1, b.2)).eval 0)
      (fun _ => Iff.rfl),
    basepointFailRate]
  exact congrArg eventProb (funext fun b => propext ne_comm)

/-- **Hybrid column cross-slice average `≤ δ + 1/|F|`** (target row `y₀=0`). -/
theorem hybrid_Crow_avg_le (f : (Fin m → F) → F) (r : ℕ) (x h : Fin m → F) :
    eventProb (fun p : ((Fin m → F) × (Fin m → F)) × F =>
      hybridTable f r x h p.1.1 p.1.2 0 p.2 ≠ (hybridC f r x h p.1.1 p.1.2 p.2).eval 0)
      ≤ basepointFailRate f r + 1 / Fintype.card F := by
  rw [eventProb_prod_eq_avg_left]
  refine avg_atom_split (basepointFailRate f r) _ (fun z => ?_)
  by_cases hz : z = 0
  · subst hz; rw [ite_eq_left rfl]
    have h1 := eventProb_le_one (fun a : (Fin m → F) × (Fin m → F) =>
      hybridTable f r x h a.1 a.2 0 0 ≠ (hybridC f r x h a.1 a.2 0).eval 0)
    have h2 := eventProb_nonneg (fun p : (Fin m → F) × (Fin m → F) =>
      (bestLinePoly f r p.1 p.2).eval 0 ≠ f p.1)
    rw [basepointFailRate]; linarith
  · rw [hybrid_Crow_eventProb_fixed_z f r x h hz, ite_eq_right hz, add_zero]

/-- **Hybrid row cross-slice average `≤ η₇₂`** (column `z₀=0`, the `fhat` column).  The
slice `#{y : fhat(x+y·h) ≠ vote of (x+y·h, h₁+y·h₂)}`: for each `y` the direction
`h₁+y·h₂` is uniform, so it is exactly Cor 72 at the basepoint `x+y·h` (`t=0`). -/
theorem hybrid_Rcol_avg_le (f : (Fin m → F) → F) (r : ℕ) (x h : Fin m → F)
    {ε Kf : ℝ} (hq : 150 * r ^ 3 ≤ Fintype.card F) (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    (hKf : 0 < Kf) (hfeas : (4 * Kf + 28 * ε) * Fintype.card F + r ≤ Fintype.card F) :
    eventProb (fun p : ((Fin m → F) × (Fin m → F)) × F =>
      hybridTable f r x h p.1.1 p.1.2 p.2 0 ≠ (hybridR f r x h p.1.1 p.1.2 p.2).eval 0)
      ≤ eta72 f r ε Kf := by
  rw [eventProb_prod_eq_avg_left]
  refine le_trans (avg_mono' (fun y => ?_)) (le_of_eq (avg_const _))
  rw [show (fun a : (Fin m → F) × (Fin m → F) =>
        hybridTable f r x h a.1 a.2 y 0 ≠ (hybridR f r x h a.1 a.2 y).eval 0)
      = (fun a => fhat f r (lineMap x h y)
          ≠ (bestLineOracle f r (lineMap x h y, fun i => a.1 i + y * a.2 i)).eval 0) from
    funext fun a => by rw [hybridTable_zero, hybridR],
    eventProb_addShear y (fun w : Fin m → F => fhat f r (lineMap x h y)
      ≠ (bestLineOracle f r (lineMap x h y, w)).eval 0)]
  have hcor := fhat_linePoly_agreement_le_eta72 f r (lineMap x h y) 0 hq hε0 hε hKf hfeas
  simp only [lineMap_zero] at hcor
  exact hcor

/-- The hybrid row candidate at `y=0` is the best oracle of the `f`-line `(x, h₁)`. -/
theorem hybridR_zero (f : (Fin m → F) → F) (r : ℕ) (x h h1 h2 : Fin m → F) :
    hybridR f r x h h1 h2 0 = bestLineOracle f r (x, h1) := by
  have hdir : (fun i => h1 i + 0 * h2 i) = h1 := by funext i; simp
  rw [hybridR, lineMap_zero, hdir]

/-- The hybrid column candidate has degree `≤ r`. -/
theorem hybridC_natDegree_le (f : (Fin m → F) → F) (r : ℕ) (x h h1 h2 : Fin m → F) (z : F) :
    (hybridC f r x h h1 h2 z).natDegree ≤ r := by
  rw [hybridC]
  split
  · exact bestLineOracle_degreeLE (fhat f r) r (x, h)
  · exact bestLineOracle_degreeLE f r _

/-- **`f` vs `fhat`, fixed `z ≠ 0`.**  Over random `(h₁,h₂)`, the disagreement of `f` and
`fhat` at the uniform point `x+z·h₁` is exactly `Δ(f, fhat)`. -/
theorem termA_fixed_z (f : (Fin m → F) → F) (r : ℕ) (x : Fin m → F) {z : F} (hz : z ≠ 0) :
    eventProb (fun a : (Fin m → F) × (Fin m → F) =>
      f (lineMap x a.1 z) ≠ fhat f r (lineMap x a.1 z))
      = dist f (fhat f r) := by
  rw [eventProb_prod_fst (fun h1 : Fin m → F =>
      f (lineMap x h1 z) ≠ fhat f r (lineMap x h1 z)),
    eventProb_equiv (scaleAddEquiv x hz)
      (fun h1 : Fin m → F => f (lineMap x h1 z) ≠ fhat f r (lineMap x h1 z))
      (fun p : Fin m → F => f p ≠ fhat f r p) (fun _ => Iff.rfl)]
  rfl

/-- **Term A average `≤ Δ(f,fhat) + 1/|F|`** (over random `(h₁,h₂,z)`). -/
theorem hybrid_termA_avg_le (f : (Fin m → F) → F) (r : ℕ) (x : Fin m → F) :
    eventProb (fun p : ((Fin m → F) × (Fin m → F)) × F =>
      f (lineMap x p.1.1 p.2) ≠ fhat f r (lineMap x p.1.1 p.2))
      ≤ dist f (fhat f r) + 1 / Fintype.card F := by
  rw [eventProb_prod_eq_avg_left]
  refine avg_atom_split (dist f (fhat f r)) _ (fun z => ?_)
  by_cases hz : z = 0
  · subst hz; rw [ite_eq_left rfl]
    have h1 := eventProb_le_one (fun a : (Fin m → F) × (Fin m → F) =>
      f (lineMap x a.1 0) ≠ fhat f r (lineMap x a.1 0))
    have h2 : (0 : ℝ) ≤ dist f (fhat f r) := eventProb_nonneg _
    linarith
  · rw [termA_fixed_z f r x hz, ite_eq_right hz, add_zero]

/-- **Term B average `≤ η₇₂`** (over random `(h₁,h₂,z)`): `fhat` vs the line-`(x,h₁)` vote
at `z` is Cor 72 at basepoint `x`, `t=z`, for each `z`. -/
theorem hybrid_termB_avg_le (f : (Fin m → F) → F) (r : ℕ) (x : Fin m → F)
    {ε Kf : ℝ} (hq : 150 * r ^ 3 ≤ Fintype.card F) (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    (hKf : 0 < Kf) (hfeas : (4 * Kf + 28 * ε) * Fintype.card F + r ≤ Fintype.card F) :
    eventProb (fun p : ((Fin m → F) × (Fin m → F)) × F =>
      fhat f r (lineMap x p.1.1 p.2) ≠ (bestLineOracle f r (x, p.1.1)).eval p.2)
      ≤ eta72 f r ε Kf := by
  rw [eventProb_prod_eq_avg_left]
  refine le_trans (avg_mono' (fun z => ?_)) (le_of_eq (avg_const _))
  rw [eventProb_prod_fst (fun h1 : Fin m → F =>
    fhat f r (lineMap x h1 z) ≠ (bestLineOracle f r (x, h1)).eval z)]
  exact fhat_linePoly_agreement_le_eta72 f r x z hq hε0 hε hKf hfeas

/-- **Hybrid target-row slice average `≤ 2δ + 1/|F| + η₇₂`** (target row `y₀=0`).  The
row-`0` table `(fhat` at `z=0`, `f` at `z≠0)` differs from the line-`(x,h₁)` vote only
through `f≈fhat` (`Δ(f,fhat)≤2δ`, term A) and `fhat≈vote` (Cor 72, term B). -/
theorem hybrid_R0_avg_le (f : (Fin m → F) → F) (r : ℕ) (x h : Fin m → F)
    {ε Kf : ℝ} (hq : 150 * r ^ 3 ≤ Fintype.card F) (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    (hKf : 0 < Kf) (hfeas : (4 * Kf + 28 * ε) * Fintype.card F + r ≤ Fintype.card F) :
    eventProb (fun p : ((Fin m → F) × (Fin m → F)) × F =>
      hybridTable f r x h p.1.1 p.1.2 0 p.2 ≠ (hybridR f r x h p.1.1 p.1.2 0).eval p.2)
      ≤ 2 * lineFailRate f (bestLineOracle f r) + 1 / Fintype.card F + eta72 f r ε Kf := by
  have hcontain : ∀ p : ((Fin m → F) × (Fin m → F)) × F,
      (hybridTable f r x h p.1.1 p.1.2 0 p.2 ≠ (hybridR f r x h p.1.1 p.1.2 0).eval p.2)
      → (f (lineMap x p.1.1 p.2) ≠ fhat f r (lineMap x p.1.1 p.2))
        ∨ (fhat f r (lineMap x p.1.1 p.2) ≠ (bestLineOracle f r (x, p.1.1)).eval p.2) := by
    intro p hM
    rw [hybridR_zero] at hM
    by_contra hc
    push Not at hc
    obtain ⟨hff, hfv⟩ := hc
    apply hM
    by_cases hz : p.2 = 0
    · rw [hz, hybridTable_zero, lineMap_zero]
      rw [hz] at hfv; rw [lineMap_zero] at hfv; exact hfv
    · rw [hybridTable_zero_row _ _ _ _ _ _ hz, hff]; exact hfv
  refine le_trans (eventProb_mono hcontain) (le_trans (eventProb_or_le _ _) ?_)
  have hA := hybrid_termA_avg_le f r x
  have hB := hybrid_termB_avg_le f r x hq hε0 hε hKf hfeas
  have hdist := dist_fhat_le_two_lineFailRate f r
  linarith

/-- For `z ≠ 0`, the reindex `(h₁,h₂) ↦ (x+y·h + z·h₁ + zy·h₂, h₂)` of `(Fin m → F)²`
sending `(h₁,h₂)` to the hybrid plane point of row `y`, param `z`. -/
def hybridRowEquiv (x h : Fin m → F) (y : F) {z : F} (hz : z ≠ 0) :
    (Fin m → F) × (Fin m → F) ≃ (Fin m → F) × (Fin m → F) where
  toFun a := (lineMap (lineMap x h y) (fun i => a.1 i + y * a.2 i) z, a.2)
  invFun b := (fun i => (b.1 i - (lineMap x h y) i - z * y * b.2 i) / z, b.2)
  left_inv a := by refine Prod.ext ?_ rfl; funext i; simp only [lineMap]; field_simp; ring
  right_inv b := by refine Prod.ext ?_ rfl; funext i; simp only [lineMap]; field_simp; ring

/-- **`f` vs `fhat` on the hybrid row, fixed `z ≠ 0`.**  Over random `(h₁,h₂)`, `f` and
`fhat` disagree at the uniform hybrid plane point with probability `Δ(f, fhat)`. -/
theorem rowClose_termA_fixed (f : (Fin m → F) → F) (r : ℕ) (x h : Fin m → F) (y : F)
    {z : F} (hz : z ≠ 0) :
    eventProb (fun a : (Fin m → F) × (Fin m → F) =>
      f (lineMap (lineMap x h y) (fun i => a.1 i + y * a.2 i) z)
        ≠ fhat f r (lineMap (lineMap x h y) (fun i => a.1 i + y * a.2 i) z))
      = dist f (fhat f r) := by
  rw [eventProb_equiv (hybridRowEquiv x h y hz)
    (fun a : (Fin m → F) × (Fin m → F) =>
      f (lineMap (lineMap x h y) (fun i => a.1 i + y * a.2 i) z)
        ≠ fhat f r (lineMap (lineMap x h y) (fun i => a.1 i + y * a.2 i) z))
    (fun b : (Fin m → F) × (Fin m → F) => f b.1 ≠ fhat f r b.1) (fun _ => Iff.rfl),
    eventProb_prod_fst (fun p : Fin m → F => f p ≠ fhat f r p)]
  rfl

/-- **Hybrid row-distance, fixed `z ≠ 0`.**  Averaging over `(h₁,h₂)` and rows `y`, the
`z`-column of the hybrid row distance is `≤ Δ(f,fhat) + η₇₂` (term A `f≈fhat`, term B
`fhat≈vote` via Cor 72 at basepoint `x+y·h`, `t=z`). -/
theorem hybrid_rowClose_fixed_z (f : (Fin m → F) → F) (r : ℕ) (x h : Fin m → F)
    {ε Kf : ℝ} (hq : 150 * r ^ 3 ≤ Fintype.card F) (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    (hKf : 0 < Kf) (hfeas : (4 * Kf + 28 * ε) * Fintype.card F + r ≤ Fintype.card F)
    {z : F} (hz : z ≠ 0) :
    eventProb (fun q : ((Fin m → F) × (Fin m → F)) × F =>
      hybridTable f r x h q.1.1 q.1.2 q.2 z ≠ (hybridR f r x h q.1.1 q.1.2 q.2).eval z)
      ≤ dist f (fhat f r) + eta72 f r ε Kf := by
  have hc : ∀ q : ((Fin m → F) × (Fin m → F)) × F,
      (hybridTable f r x h q.1.1 q.1.2 q.2 z ≠ (hybridR f r x h q.1.1 q.1.2 q.2).eval z)
      → (f (lineMap (lineMap x h q.2) (fun i => q.1.1 i + q.2 * q.1.2 i) z)
            ≠ fhat f r (lineMap (lineMap x h q.2) (fun i => q.1.1 i + q.2 * q.1.2 i) z))
        ∨ (fhat f r (lineMap (lineMap x h q.2) (fun i => q.1.1 i + q.2 * q.1.2 i) z)
            ≠ (bestLineOracle f r (lineMap x h q.2,
                fun i => q.1.1 i + q.2 * q.1.2 i)).eval z) := by
    intro q hM
    rw [hybridTable_ne_zero _ _ _ _ _ _ _ _ hz, hybridR] at hM
    by_contra hc'
    push Not at hc'
    exact hM (hc'.1.trans hc'.2)
  refine le_trans (eventProb_mono hc) (le_trans (eventProb_or_le _ _) (add_le_add ?_ ?_))
  · rw [eventProb_prod_eq_avg_left]
    refine le_of_eq ?_
    rw [show (fun y : F => eventProb (fun a : (Fin m → F) × (Fin m → F) =>
          f (lineMap (lineMap x h y) (fun i => a.1 i + y * a.2 i) z)
            ≠ fhat f r (lineMap (lineMap x h y) (fun i => a.1 i + y * a.2 i) z)))
        = (fun _ => dist f (fhat f r)) from
      funext fun y => rowClose_termA_fixed f r x h y hz, avg_const]
  · rw [eventProb_prod_eq_avg_left]
    refine le_trans (avg_mono' (fun y => ?_)) (le_of_eq (avg_const _))
    rw [eventProb_addShear y (fun w : Fin m → F =>
      fhat f r (lineMap (lineMap x h y) w z) ≠ (bestLineOracle f r (lineMap x h y, w)).eval z)]
    exact fhat_linePoly_agreement_le_eta72 f r (lineMap x h y) z hq hε0 hε hKf hfeas

/-- **Hybrid row-distance average `≤ 2δ + 1/|F| + η₇₂`** (over random `(h₁,h₂)`). -/
theorem hybrid_rowClose_avg_le (f : (Fin m → F) → F) (r : ℕ) (x h : Fin m → F)
    {ε Kf : ℝ} (hq : 150 * r ^ 3 ≤ Fintype.card F) (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    (hKf : 0 < Kf) (hfeas : (4 * Kf + 28 * ε) * Fintype.card F + r ≤ Fintype.card F) :
    Probability.avg (fun a : (Fin m → F) × (Fin m → F) =>
      dist2 (hybridTable f r x h a.1 a.2) (fun y z => (hybridR f r x h a.1 a.2 y).eval z))
      ≤ 2 * lineFailRate f (bestLineOracle f r) + 1 / Fintype.card F + eta72 f r ε Kf := by
  rw [show (fun a : (Fin m → F) × (Fin m → F) =>
        dist2 (hybridTable f r x h a.1 a.2) (fun y z => (hybridR f r x h a.1 a.2 y).eval z))
      = (fun a => Probability.avg (fun z => eventProb (fun y =>
          hybridTable f r x h a.1 a.2 y z ≠ (hybridR f r x h a.1 a.2 y).eval z))) from
    funext fun a => by rw [dist2, eventProb_prod_eq_avg_left], avg_swap]
  refine le_trans (avg_atom_split (dist f (fhat f r) + eta72 f r ε Kf) _ (fun z => ?_)) ?_
  · by_cases hz : z = 0
    · subst hz; rw [ite_eq_left rfl]
      have h1 := eventProb_le_one (fun y : F =>
        hybridTable f r x h (0 : (Fin m → F) × (Fin m → F)).1 (0 : (Fin m → F) × (Fin m → F)).2 y 0
          ≠ (hybridR f r x h (0 : (Fin m → F) × (Fin m → F)).1
              (0 : (Fin m → F) × (Fin m → F)).2 y).eval 0)
      have hdnn : (0 : ℝ) ≤ dist f (fhat f r) := eventProb_nonneg _
      have hennn : (0 : ℝ) ≤ eta72 f r ε Kf := by
        have := fhat_linePoly_agreement_le_eta72 f r x 0 hq hε0 hε hKf hfeas
        exact le_trans (eventProb_nonneg _) this
      have h1' : Probability.avg (fun a : (Fin m → F) × (Fin m → F) => eventProb (fun y : F =>
          hybridTable f r x h a.1 a.2 y 0 ≠ (hybridR f r x h a.1 a.2 y).eval 0)) ≤ 1 :=
        le_trans (avg_mono' (fun a => eventProb_le_one _)) (le_of_eq avg_one)
      linarith
    · rw [ite_eq_right hz, add_zero,
        show Probability.avg (fun a : (Fin m → F) × (Fin m → F) => eventProb (fun y : F =>
            hybridTable f r x h a.1 a.2 y z ≠ (hybridR f r x h a.1 a.2 y).eval z))
          = eventProb (fun q : ((Fin m → F) × (Fin m → F)) × F =>
            hybridTable f r x h q.1.1 q.1.2 q.2 z ≠ (hybridR f r x h q.1.1 q.1.2 q.2).eval z) from
          (eventProb_prod_eq_avg_right (fun q : ((Fin m → F) × (Fin m → F)) × F =>
            hybridTable f r x h q.1.1 q.1.2 q.2 z ≠ (hybridR f r x h q.1.1 q.1.2 q.2).eval z)).symm]
      exact hybrid_rowClose_fixed_z f r x h hq hε0 hε hKf hfeas hz
  · have hdist := dist_fhat_le_two_lineFailRate f r
    linarith

/-! ### Markov bounds for the hybrid table -/

theorem hybrid_rowClose_markov (f : (Fin m → F) → F) (r : ℕ) (x h : Fin m → F)
    {ε Kf : ℝ} (hq : 150 * r ^ 3 ≤ Fintype.card F) (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    (hKf : 0 < Kf) (hfeas : (4 * Kf + 28 * ε) * Fintype.card F + r ≤ Fintype.card F) :
    eventProb (fun a : (Fin m → F) × (Fin m → F) =>
      ε ≤ dist2 (hybridTable f r x h a.1 a.2) (fun y z => (hybridR f r x h a.1 a.2 y).eval z))
      ≤ (2 * lineFailRate f (bestLineOracle f r) + 1 / Fintype.card F + eta72 f r ε Kf) / ε :=
  le_trans (eventProb_ge_le_avg_div' _ (fun _ => eventProb_nonneg _) hε0)
    ((div_le_div_iff_of_pos_right hε0).mpr (hybrid_rowClose_avg_le f r x h hq hε0 hε hKf hfeas))

theorem hybrid_colClose_markov (f : (Fin m → F) → F) (r : ℕ) (x h : Fin m → F)
    {ε : ℝ} (hε0 : 0 < ε) :
    eventProb (fun a : (Fin m → F) × (Fin m → F) =>
      ε ≤ dist2 (hybridTable f r x h a.1 a.2) (fun y z => (hybridC f r x h a.1 a.2 z).eval y))
      ≤ (lineFailRate f (bestLineOracle f r) + 1 / Fintype.card F) / ε :=
  le_trans (eventProb_ge_le_avg_div' _ (fun _ => eventProb_nonneg _) hε0)
    ((div_le_div_iff_of_pos_right hε0).mpr (hybrid_colClose_avg_le f r x h))

theorem hybrid_Rcol_markov (f : (Fin m → F) → F) (r : ℕ) (x h : Fin m → F)
    {ε Kf KRcol : ℝ} (hq : 150 * r ^ 3 ≤ Fintype.card F) (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    (hKf : 0 < Kf) (hfeas : (4 * Kf + 28 * ε) * Fintype.card F + r ≤ Fintype.card F)
    (hK : 0 < KRcol) :
    eventProb (fun a : (Fin m → F) × (Fin m → F) => KRcol ≤
      eventProb (fun y : F => hybridTable f r x h a.1 a.2 y 0
        ≠ (hybridR f r x h a.1 a.2 y).eval 0))
      ≤ eta72 f r ε Kf / KRcol := by
  refine le_trans (eventProb_ge_le_avg_div' _ (fun _ => eventProb_nonneg _) hK) ?_
  rw [show Probability.avg (fun a : (Fin m → F) × (Fin m → F) => eventProb (fun y : F =>
        hybridTable f r x h a.1 a.2 y 0 ≠ (hybridR f r x h a.1 a.2 y).eval 0))
      = eventProb (fun p : ((Fin m → F) × (Fin m → F)) × F =>
        hybridTable f r x h p.1.1 p.1.2 p.2 0 ≠ (hybridR f r x h p.1.1 p.1.2 p.2).eval 0) from
    (eventProb_prod_eq_avg_right (fun p : ((Fin m → F) × (Fin m → F)) × F =>
      hybridTable f r x h p.1.1 p.1.2 p.2 0 ≠ (hybridR f r x h p.1.1 p.1.2 p.2).eval 0)).symm]
  exact (div_le_div_iff_of_pos_right hK).mpr (hybrid_Rcol_avg_le f r x h hq hε0 hε hKf hfeas)

theorem hybrid_Crow_markov (f : (Fin m → F) → F) (r : ℕ) (x h : Fin m → F)
    {KCrow : ℝ} (hK : 0 < KCrow) :
    eventProb (fun a : (Fin m → F) × (Fin m → F) => KCrow ≤
      eventProb (fun z : F => hybridTable f r x h a.1 a.2 0 z
        ≠ (hybridC f r x h a.1 a.2 z).eval 0))
      ≤ (basepointFailRate f r + 1 / Fintype.card F) / KCrow := by
  refine le_trans (eventProb_ge_le_avg_div' _ (fun _ => eventProb_nonneg _) hK) ?_
  rw [show Probability.avg (fun a : (Fin m → F) × (Fin m → F) => eventProb (fun z : F =>
        hybridTable f r x h a.1 a.2 0 z ≠ (hybridC f r x h a.1 a.2 z).eval 0))
      = eventProb (fun p : ((Fin m → F) × (Fin m → F)) × F =>
        hybridTable f r x h p.1.1 p.1.2 0 p.2 ≠ (hybridC f r x h p.1.1 p.1.2 p.2).eval 0) from
    (eventProb_prod_eq_avg_right (fun p : ((Fin m → F) × (Fin m → F)) × F =>
      hybridTable f r x h p.1.1 p.1.2 0 p.2 ≠ (hybridC f r x h p.1.1 p.1.2 p.2).eval 0)).symm]
  exact (div_le_div_iff_of_pos_right hK).mpr (hybrid_Crow_avg_le f r x h)

theorem hybrid_R0_markov (f : (Fin m → F) → F) (r : ℕ) (x h : Fin m → F)
    {ε Kf KR0 : ℝ} (hq : 150 * r ^ 3 ≤ Fintype.card F) (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    (hKf : 0 < Kf) (hfeas : (4 * Kf + 28 * ε) * Fintype.card F + r ≤ Fintype.card F)
    (hK : 0 < KR0) :
    eventProb (fun a : (Fin m → F) × (Fin m → F) => KR0 ≤
      eventProb (fun z : F => hybridTable f r x h a.1 a.2 0 z
        ≠ (hybridR f r x h a.1 a.2 0).eval z))
      ≤ (2 * lineFailRate f (bestLineOracle f r) + 1 / Fintype.card F + eta72 f r ε Kf) / KR0 := by
  refine le_trans (eventProb_ge_le_avg_div' _ (fun _ => eventProb_nonneg _) hK) ?_
  rw [show Probability.avg (fun a : (Fin m → F) × (Fin m → F) => eventProb (fun z : F =>
        hybridTable f r x h a.1 a.2 0 z ≠ (hybridR f r x h a.1 a.2 0).eval z))
      = eventProb (fun p : ((Fin m → F) × (Fin m → F)) × F =>
        hybridTable f r x h p.1.1 p.1.2 0 p.2 ≠ (hybridR f r x h p.1.1 p.1.2 0).eval p.2) from
    (eventProb_prod_eq_avg_right (fun p : ((Fin m → F) × (Fin m → F)) × F =>
      hybridTable f r x h p.1.1 p.1.2 0 p.2 ≠ (hybridR f r x h p.1.1 p.1.2 0).eval p.2)).symm]
  exact (div_le_div_iff_of_pos_right hK).mpr (hybrid_R0_avg_le f r x h hq hε0 hε hKf hfeas)

/-- **Plane-corner consistency for the direct best polynomials.** On a plane
`(z; w₁, w₂)` whose row and column tables are `ε`-close to the plane and whose four corner slices
are small, the two basepoint votes agree:
`(bestPoly (lineRestr f z w₂) r).eval 0 = (bestPoly (lineRestr f z w₁) r).eval 0`.
This is `candidate_point_consistency` at the corner `(0,0)` of `planeTable f z w₁ w₂`. -/
theorem plane_corner_consistency (f : (Fin m → F) → F) (r : ℕ) (z w1 w2 : Fin m → F)
    {ε : ℝ} (hq : 150 * r ^ 3 ≤ Fintype.card F) (hε : ε ≤ 1 / 20)
    (hrow : dist2 (planeTable f z w1 w2) (Rtab (planeTable f z w1 w2) r) ≤ ε)
    (hcol : dist2 (planeTable f z w1 w2) (Ktab (planeTable f z w1 w2) r) ≤ ε)
    {nRcol nC0 nCrow nR0 : ℕ}
    (hRcol : (Finset.univ.filter (fun y => planeTable f z w1 w2 y 0
        ≠ (rowPoly (planeTable f z w1 w2) r y).eval 0)).card ≤ nRcol)
    (hC0 : (Finset.univ.filter (fun y => planeTable f z w1 w2 y 0
        ≠ (colPoly (planeTable f z w1 w2) r 0).eval y)).card ≤ nC0)
    (hCrow : (Finset.univ.filter (fun t => planeTable f z w1 w2 0 t
        ≠ (colPoly (planeTable f z w1 w2) r t).eval 0)).card ≤ nCrow)
    (hR0 : (Finset.univ.filter (fun t => planeTable f z w1 w2 0 t
        ≠ (rowPoly (planeTable f z w1 w2) r 0).eval t)).card ≤ nR0)
    (hsep : (nRcol + nC0 + nCrow + nR0 : ℝ) + 14 * ε * Fintype.card F + 2 * r < Fintype.card F) :
    (bestPoly (lineRestr f z w2) r).eval 0 = (bestPoly (lineRestr f z w1) r).eval 0 := by
  have hzw1 : lineMap z w1 0 = z := by funext i; simp [lineMap]
  have hzw2 : lineMap z w2 0 = z := by funext i; simp [lineMap]
  have hR0eq : rowPoly (planeTable f z w1 w2) r 0 = bestPoly (lineRestr f z w2) r := by
    rw [planeTable_rowPoly, hzw1]
  have hC0eq : colPoly (planeTable f z w1 w2) r 0 = bestPoly (lineRestr f z w1) r := by
    rw [planeTable_colPoly, hzw2]
  have key := candidate_point_consistency (planeTable f z w1 w2) r hq hε
    (rowPoly (planeTable f z w1 w2) r) (colPoly (planeTable f z w1 w2) r)
    (fun y => bestPoly_natDegree_le _ _) (fun t => bestPoly_natDegree_le _ _)
    hrow hcol 0 0 hRcol hC0 hCrow hR0 hsep
  rw [hR0eq, hC0eq] at key
  exact key

/-- **Hybrid exactification (ALMSS Lemma 73), parametric form.** Under the parameter
inequalities `hHybridSep` (the count separation needed by the mixed form of Corollary 70,
`candidate_point_consistency_colBest_rowExplicit`, written in fractions of `|F|`) and `hLt1` (the
six bad events of the hybrid construction have total probability `< 1`), the corrected table
satisfies `fhat f r x = (bestLineOracle (fhat f r) r (x, h)).eval 0`. Some choice of the
auxiliary directions avoids all bad events, and since the right-hand side does not depend on
them, the identity holds outright. -/
theorem fhat_bestLineOracle_self_zero_of_params (f : (Fin m → F) → F) (r : ℕ) (x h : Fin m → F)
    {ε Kf KRcol KCrow KR0 : ℝ}
    (hq : 150 * r ^ 3 ≤ Fintype.card F) (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    (hKf : 0 < Kf) (hfeas : (4 * Kf + 28 * ε) * Fintype.card F + r ≤ Fintype.card F)
    (hKRcol : 0 < KRcol) (hKCrow : 0 < KCrow) (hKR0 : 0 < KR0)
    (hHybridSep : (2 * KRcol + KCrow + KR0) * Fintype.card F
        + 28 * ε * Fintype.card F + 2 * r ≤ Fintype.card F)
    (hLt1 : (2 * lineFailRate f (bestLineOracle f r) + 1 / Fintype.card F + eta72 f r ε Kf) / ε
        + (lineFailRate f (bestLineOracle f r) + 1 / Fintype.card F) / ε
        + eta72 f r ε Kf / KRcol
        + (lineFailRate f (bestLineOracle f r) + 1 / Fintype.card F) / KCrow
        + (2 * lineFailRate f (bestLineOracle f r) + 1 / Fintype.card F + eta72 f r ε Kf) / KR0
        + eta72 f r ε Kf < 1) :
    fhat f r x = (bestLineOracle (fhat f r) r (x, h)).eval 0 := by
  classical
  have hcard : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hbad : eventProb (fun a : (Fin m → F) × (Fin m → F) =>
      (ε ≤ dist2 (hybridTable f r x h a.1 a.2) (fun y z => (hybridR f r x h a.1 a.2 y).eval z))
        ∨ ((ε ≤ dist2 (hybridTable f r x h a.1 a.2) (fun y z => (hybridC f r x h a.1 a.2 z).eval y))
          ∨ ((KRcol ≤ eventProb (fun y : F => hybridTable f r x h a.1 a.2 y 0
                ≠ (hybridR f r x h a.1 a.2 y).eval 0))
            ∨ ((KCrow ≤ eventProb (fun z : F => hybridTable f r x h a.1 a.2 0 z
                  ≠ (hybridC f r x h a.1 a.2 z).eval 0))
              ∨ ((KR0 ≤ eventProb (fun z : F => hybridTable f r x h a.1 a.2 0 z
                    ≠ (hybridR f r x h a.1 a.2 0).eval z))
                ∨ (fhat f r x ≠ (bestLineOracle f r (x, a.1)).eval 0)))))) < 1 := by
    have hb1 := hybrid_rowClose_markov f r x h hq hε0 hε hKf hfeas
    have hb2 := hybrid_colClose_markov f r x h hε0
    have hb3 := hybrid_Rcol_markov f r x h hq hε0 hε hKf hfeas hKRcol
    have hb4 := hybrid_Crow_markov f r x h hKCrow
    rw [basepointFailRate_eq_lineFailRate] at hb4
    have hb5 := hybrid_R0_markov f r x h hq hε0 hε hKf hfeas hKR0
    have hb6 : eventProb (fun a : (Fin m → F) × (Fin m → F) =>
        fhat f r x ≠ (bestLineOracle f r (x, a.1)).eval 0) ≤ eta72 f r ε Kf := by
      rw [eventProb_prod_fst (fun h1 : Fin m → F => fhat f r x ≠ (bestLineOracle f r (x, h1)).eval 0)]
      have hc6 := fhat_linePoly_agreement_le_eta72 f r x 0 hq hε0 hε hKf hfeas
      simp only [lineMap_zero] at hc6
      exact hc6
    have ho1 := eventProb_or_le
      (fun a : (Fin m → F) × (Fin m → F) =>
        ε ≤ dist2 (hybridTable f r x h a.1 a.2) (fun y z => (hybridR f r x h a.1 a.2 y).eval z))
      (fun a => (ε ≤ dist2 (hybridTable f r x h a.1 a.2) (fun y z => (hybridC f r x h a.1 a.2 z).eval y))
        ∨ ((KRcol ≤ eventProb (fun y : F => hybridTable f r x h a.1 a.2 y 0 ≠ (hybridR f r x h a.1 a.2 y).eval 0))
          ∨ ((KCrow ≤ eventProb (fun z : F => hybridTable f r x h a.1 a.2 0 z ≠ (hybridC f r x h a.1 a.2 z).eval 0))
            ∨ ((KR0 ≤ eventProb (fun z : F => hybridTable f r x h a.1 a.2 0 z ≠ (hybridR f r x h a.1 a.2 0).eval z))
              ∨ (fhat f r x ≠ (bestLineOracle f r (x, a.1)).eval 0)))))
    have ho2 := eventProb_or_le
      (fun a : (Fin m → F) × (Fin m → F) =>
        ε ≤ dist2 (hybridTable f r x h a.1 a.2) (fun y z => (hybridC f r x h a.1 a.2 z).eval y))
      (fun a => (KRcol ≤ eventProb (fun y : F => hybridTable f r x h a.1 a.2 y 0 ≠ (hybridR f r x h a.1 a.2 y).eval 0))
        ∨ ((KCrow ≤ eventProb (fun z : F => hybridTable f r x h a.1 a.2 0 z ≠ (hybridC f r x h a.1 a.2 z).eval 0))
          ∨ ((KR0 ≤ eventProb (fun z : F => hybridTable f r x h a.1 a.2 0 z ≠ (hybridR f r x h a.1 a.2 0).eval z))
            ∨ (fhat f r x ≠ (bestLineOracle f r (x, a.1)).eval 0))))
    have ho3 := eventProb_or_le
      (fun a : (Fin m → F) × (Fin m → F) =>
        KRcol ≤ eventProb (fun y : F => hybridTable f r x h a.1 a.2 y 0 ≠ (hybridR f r x h a.1 a.2 y).eval 0))
      (fun a => (KCrow ≤ eventProb (fun z : F => hybridTable f r x h a.1 a.2 0 z ≠ (hybridC f r x h a.1 a.2 z).eval 0))
        ∨ ((KR0 ≤ eventProb (fun z : F => hybridTable f r x h a.1 a.2 0 z ≠ (hybridR f r x h a.1 a.2 0).eval z))
          ∨ (fhat f r x ≠ (bestLineOracle f r (x, a.1)).eval 0)))
    have ho4 := eventProb_or_le
      (fun a : (Fin m → F) × (Fin m → F) =>
        KCrow ≤ eventProb (fun z : F => hybridTable f r x h a.1 a.2 0 z ≠ (hybridC f r x h a.1 a.2 z).eval 0))
      (fun a => (KR0 ≤ eventProb (fun z : F => hybridTable f r x h a.1 a.2 0 z ≠ (hybridR f r x h a.1 a.2 0).eval z))
        ∨ (fhat f r x ≠ (bestLineOracle f r (x, a.1)).eval 0))
    have ho5 := eventProb_or_le
      (fun a : (Fin m → F) × (Fin m → F) =>
        KR0 ≤ eventProb (fun z : F => hybridTable f r x h a.1 a.2 0 z ≠ (hybridR f r x h a.1 a.2 0).eval z))
      (fun a : (Fin m → F) × (Fin m → F) => fhat f r x ≠ (bestLineOracle f r (x, a.1)).eval 0)
    refine lt_of_le_of_lt ?_ hLt1
    linarith [ho1, ho2, ho3, ho4, ho5, hb1, hb2, hb3, hb4, hb5, hb6]
  obtain ⟨a, ha⟩ := exists_not_of_eventProb_lt_one hbad
  push Not at ha
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := ha
  -- counts below thresholds
  have hRcolCount : ((Finset.univ.filter (fun y : F =>
      hybridTable f r x h a.1 a.2 y 0 ≠ (hybridR f r x h a.1 a.2 y).eval 0)).card : ℝ)
      < KRcol * Fintype.card F := by
    rw [eventProb_eq_filter_card_div, Finset.filter_congr_decidable, div_lt_iff₀ hcard] at hd3
    exact hd3
  have hCrowCount : ((Finset.univ.filter (fun z : F =>
      hybridTable f r x h a.1 a.2 0 z ≠ (hybridC f r x h a.1 a.2 z).eval 0)).card : ℝ)
      < KCrow * Fintype.card F := by
    rw [eventProb_eq_filter_card_div, Finset.filter_congr_decidable, div_lt_iff₀ hcard] at hd4
    exact hd4
  have hR0Count : ((Finset.univ.filter (fun z : F =>
      hybridTable f r x h a.1 a.2 0 z ≠ (hybridR f r x h a.1 a.2 0).eval z)).card : ℝ)
      < KR0 * Fintype.card F := by
    rw [eventProb_eq_filter_card_div, Finset.filter_congr_decidable, div_lt_iff₀ hcard] at hd5
    exact hd5
  have hCbest : ∀ q : Polynomial F, q.natDegree ≤ r →
      agreeCount (fun y => hybridTable f r x h a.1 a.2 y 0) q
        ≤ agreeCount (fun y => hybridTable f r x h a.1 a.2 y 0) (hybridC f r x h a.1 a.2 0) := by
    intro q hq'
    rw [show (fun y => hybridTable f r x h a.1 a.2 y 0) = (fun y => fhat f r (lineMap x h y)) from
        funext fun y => hybridTable_zero f r x h a.1 a.2 y,
      show hybridC f r x h a.1 a.2 0 = bestLineOracle (fhat f r) r (x, h) from by rw [hybridC, ite_eq_left rfl]]
    exact agreeCount_le_bestLineOracle (fhat f r) r x h q hq'
  have hkey := candidate_point_consistency_colBest_rowExplicit (hybridTable f r x h a.1 a.2) r hq hε
    (hybridR f r x h a.1 a.2) (hybridC f r x h a.1 a.2)
    (fun _ => bestLineOracle_degreeLE f r _) (fun z => hybridC_natDegree_le f r x h a.1 a.2 z)
    (le_of_lt hd1) (le_of_lt hd2) 0 0 (le_refl _) (le_refl _) (le_refl _) hCbest ?_
  · rw [hybridR_zero_eval_zero, hybridC_zero_eval_zero] at hkey
    rw [hd6, hkey]
  · nlinarith [hRcolCount, hCrowCount, hR0Count, hHybridSep, hcard,
      Nat.cast_nonneg (α := ℝ) (Finset.univ.filter (fun y : F =>
        hybridTable f r x h a.1 a.2 y 0 ≠ (hybridR f r x h a.1 a.2 y).eval 0)).card]

/-- **Hybrid exactification (ALMSS Lemma 73), numeric form.**  With concrete parameters
(`ε=1/40`, `Kf=1/100`, cross thresholds `1/20`) the parametric separation/positive-probability
conditions follow from a large field (`100000·(r+1)³ ≤ |F|`) and a small failure rate
(`δ ≤ 1/100000`), giving `fhat f r x = (bestLineOracle (fhat f r) r (x, h)).eval 0`. -/
theorem fhat_bestLineOracle_self_zero (f : (Fin m → F) → F) (r : ℕ) (x h : Fin m → F)
    (hfield : 100000 * (r + 1) ^ 3 ≤ Fintype.card F)
    (hsmall : lineFailRate f (bestLineOracle f r) ≤ 1 / 100000) :
    fhat f r x = (bestLineOracle (fhat f r) r (x, h)).eval 0 := by
  have hcardR : (100000 : ℝ) * ((r : ℝ) + 1) ^ 3 ≤ (Fintype.card F : ℝ) := by exact_mod_cast hfield
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hr2 : (0 : ℝ) ≤ (r : ℝ) ^ 2 := by positivity
  have hr3 : (0 : ℝ) ≤ (r : ℝ) ^ 3 := by positivity
  have hcube : ((r : ℝ) + 1) ≤ ((r : ℝ) + 1) ^ 3 := by nlinarith [hr0, hr2, hr3]
  have hqbig : (100000 : ℝ) ≤ (Fintype.card F : ℝ) := by nlinarith [hcardR, hr0, hr2, hr3]
  have hqr : (100000 : ℝ) * (r : ℝ) ≤ (Fintype.card F : ℝ) := by nlinarith [hcardR, hr0, hr2, hr3]
  have hq150 : 150 * r ^ 3 ≤ Fintype.card F := by
    have : (150 : ℝ) * (r : ℝ) ^ 3 ≤ (Fintype.card F : ℝ) := by nlinarith [hcardR, hr0, hr2, hr3]
    exact_mod_cast this
  have hqinv : (1 : ℝ) / Fintype.card F ≤ 1 / 100000 :=
    one_div_le_one_div_of_le (by norm_num) hqbig
  have hδ0 : (0 : ℝ) ≤ lineFailRate f (bestLineOracle f r) := eventProb_nonneg _
  have hqinv0 : (0 : ℝ) ≤ (1 : ℝ) / Fintype.card F := by positivity
  refine fhat_bestLineOracle_self_zero_of_params f r x h (ε := 1 / 40) (Kf := 1 / 100)
    (KRcol := 1 / 20) (KCrow := 1 / 20) (KR0 := 1 / 20) hq150 (by norm_num) (by norm_num)
    (by norm_num) ?hfeas (by norm_num) (by norm_num) (by norm_num) ?hHybridSep ?hLt1
  · -- hfeas: (4/100 + 28/40)·q + r ≤ q
    nlinarith [hqr, hr0]
  · -- hHybridSep: (2/20+1/20+1/20 + 28/40)·q + 2r ≤ q
    nlinarith [hqr, hr0]
  · -- hLt1: the six bad events have total probability `< 1`
    rw [eta72]
    simp only [one_div, div_inv_eq_mul] at hqinv hqinv0 ⊢
    nlinarith [hsmall, hqinv, hδ0, hqinv0]

/-- **Plane consistency (ALMSS Lemmas 71–73, Theorem 65).**  When the best line
oracle's failure rate is small (and `|F|` is large), the corrected table `fhat` is
degree-`≤ r` on every affine line.

Degenerate `h = 0` lines are constant (witnessed by `C (fhat x)`); lines with `h ≠ 0`
use the witness `bestLineOracle (fhat f r) r (x, h)` — by the shear identity on the table
`fhat f r` and Lemma 73 (`fhat_bestLineOracle_self_zero`), this oracle reproduces `fhat`
along the whole line. -/
theorem fhat_isLineLowDegree (r : ℕ) (f : (Fin m → F) → F)
    (hfield : 100000 * (r + 1) ^ 3 ≤ Fintype.card F)
    (hsmall : lineFailRate f (bestLineOracle f r) ≤ 1 / 100000) :
    IsLineLowDegree (fhat f r) r := by
  intro x h
  by_cases hh : h = 0
  · refine ⟨Polynomial.C (fhat f r x), by simp, fun t => ?_⟩
    rw [Polynomial.eval_C]
    congr 1
    subst hh
    funext i; simp [lineMap]
  · refine ⟨bestLineOracle (fhat f r) r (x, h), bestLineOracle_degreeLE (fhat f r) r (x, h),
      fun t => ?_⟩
    rw [bestLineOracle_shear (fhat f r) r x h t]
    exact fhat_bestLineOracle_self_zero f r (lineMap x h t) h hfield hsmall

/-- **ALMSS Theorem 65, strong form.** If a degree-`≤ r` line oracle `B` has line-point failure
rate `≤ 1/100000` against `f` and `100000·(r+1)³ ≤ |F|`, then there is a polynomial `g` of total
degree `≤ r` with `Δ(f, g) ≤ 2·lineFailRate f B`. The proof combines `fhat_isLineLowDegree` with
`almss_strong`. -/
theorem almss_strong_unconditional (r : ℕ) (f : (Fin m → F) → F)
    (hfield : 100000 * (r + 1) ^ 3 ≤ Fintype.card F)
    (B : LineOracle F m) (hB : OracleDegreeLE B r)
    (hsmall : lineFailRate f B ≤ 1 / 100000) :
    ∃ g : MvPolynomial (Fin m) F,
      g.totalDegree ≤ r ∧
        dist f (fun x => MvPolynomial.eval x g) ≤ 2 * lineFailRate f B := by
  have hbest : lineFailRate f (bestLineOracle f r) ≤ 1 / 100000 :=
    le_trans (bestLineOracle_fail_le f r B hB) hsmall
  have hq : 2 * r < Fintype.card F := by
    have h1 : (r + 1) ≤ (r + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    calc 2 * r < 100000 * (r + 1) := by omega
      _ ≤ 100000 * (r + 1) ^ 3 := by gcongr
      _ ≤ Fintype.card F := hfield
  exact almss_strong r f hq (fhat_isLineLowDegree r f hfield hbest) B hB

end

end
end PCP.ALMSS
