import PCP.ALMSS.Defs
import PCP.ALMSS.LineChart
import PCP.ALMSS.Plurality
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Best degree-`≤ r` line polynomials and the corrected point table

ALMSS replaces the supplied line oracle with the **best** degree-`≤ r` polynomial
for each line (Prop 64), then defines the corrected table `fhat` as the plurality
of the best line polynomials' values at the basepoint.

The best line oracle is indexed by the *geometric line* via the canonical chart
(`PCP.ALMSS.canonBase`/`shiftCoord`), so that it is tie-independent: this is what
makes the Lemma 66 shear (`bestLineOracle_shear`) a pointwise identity.

This module:
* gives a `Fintype` for degree-`≤ r` univariate polynomials;
* defines `bestPoly g r` = a degree-`≤ r` polynomial maximizing agreement with
  `g : F → F`, with its maximality property;
* defines the line-indexed best oracle, `bestLinePoly`, and the corrected table
  `fhat`;
* proves Prop 64 (`bestLineOracle_fail_le`) and the shear identity.
-/

namespace PCP.ALMSS
section

open Probability Polynomial Probability

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

/-- Degree-`≤ r` univariate polynomials form a finite type: such a polynomial is
determined by its first `r+1` coefficients. -/
noncomputable instance instFintypeDegreeLEPoly (r : ℕ) :
    Fintype {p : Polynomial F // p.natDegree ≤ r} :=
  Fintype.ofInjective
    (fun p : {p : Polynomial F // p.natDegree ≤ r} =>
      (fun i : Fin (r + 1) => (p : Polynomial F).coeff i))
    (by
      intro p q hpq
      apply Subtype.ext
      ext n
      by_cases hn : n ≤ r
      · have h := congrFun hpq ⟨n, by omega⟩
        simpa using h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt p.2 (by omega)),
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt q.2 (by omega))])

/-- Number of points where `p` agrees with `g : F → F`. -/
def agreeCount (g : F → F) (p : Polynomial F) : ℕ :=
  (Finset.univ.filter (fun x : F => p.eval x = g x)).card

/-- A degree-`≤ r` polynomial maximizing agreement with `g : F → F` (Prop 64). -/
noncomputable def bestPoly (g : F → F) (r : ℕ) : Polynomial F :=
  ((Classical.choose
    (Finset.exists_max_image (Finset.univ : Finset {p : Polynomial F // p.natDegree ≤ r})
      (fun p => agreeCount g (p : Polynomial F))
      ⟨⟨0, by simp⟩, Finset.mem_univ _⟩)) : {p : Polynomial F // p.natDegree ≤ r})

theorem bestPoly_natDegree_le (g : F → F) (r : ℕ) : (bestPoly g r).natDegree ≤ r :=
  (Classical.choose
    (Finset.exists_max_image (Finset.univ : Finset {p : Polynomial F // p.natDegree ≤ r})
      (fun p => agreeCount g (p : Polynomial F))
      ⟨⟨0, by simp⟩, Finset.mem_univ _⟩)).2

/-- `bestPoly g r` agrees with `g` at least as often as any degree-`≤ r` polynomial. -/
theorem agreeCount_le_bestPoly (g : F → F) (r : ℕ) (p : Polynomial F) (hp : p.natDegree ≤ r) :
    agreeCount g p ≤ agreeCount g (bestPoly g r) :=
  (Classical.choose_spec
    (Finset.exists_max_image (Finset.univ : Finset {p : Polynomial F // p.natDegree ≤ r})
      (fun p => agreeCount g (p : Polynomial F))
      ⟨⟨0, by simp⟩, Finset.mem_univ _⟩)).2 ⟨p, hp⟩ (Finset.mem_univ _)

omit [Fintype F] [DecidableEq F] in
/-- Composition with the degree-`1` translation `X + C c` preserves degree. -/
theorem natDegree_comp_X_add_C (p : Polynomial F) (c : F) :
    (p.comp (X + C c)).natDegree = p.natDegree := by
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]

/-- Reindexing agreement under the substitution `X ↦ X + c`. -/
theorem agreeCount_comp_X_add_C (g : F → F) (q : Polynomial F) (c : F) :
    agreeCount g (q.comp (X + C c)) = agreeCount (fun u => g (u - c)) q := by
  unfold agreeCount
  rw [← Finset.card_image_of_injective
    (Finset.univ.filter (fun t : F => (q.comp (X + C c)).eval t = g t)) (add_left_injective c)]
  congr 1
  ext u
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rwa [add_sub_cancel_right]
  · intro hu
    exact ⟨u - c, by rw [sub_add_cancel]; exact hu, by rw [sub_add_cancel]⟩

/-- The best line oracle, indexed by the geometric line via the canonical chart:
the best degree-`≤ r` polynomial for the canonical restriction, reparameterized to
the basepoint `x`.  (Degenerate direction `h = 0`: the constant `f x`.) -/
noncomputable def bestLineOracle (f : (Fin m → F) → F) (r : ℕ) : LineOracle F m :=
  fun p =>
    if p.2 = 0 then Polynomial.C (f p.1)
    else (bestPoly (lineRestr f (canonBase p.1 p.2) p.2) r).comp (X + C (shiftCoord p.1 p.2))

theorem bestLineOracle_degreeLE (f : (Fin m → F) → F) (r : ℕ) :
    OracleDegreeLE (bestLineOracle f r) r := by
  intro p
  unfold bestLineOracle
  by_cases hh : p.2 = 0
  · rw [ite_eq_left hh, Polynomial.natDegree_C]; exact Nat.zero_le r
  · rw [ite_eq_right hh, natDegree_comp_X_add_C]; exact bestPoly_natDegree_le _ _

/-- The best line polynomial through `(x,h)`, `P_{x,h}`. -/
noncomputable def bestLinePoly (f : (Fin m → F) → F) (r : ℕ) (x h : Fin m → F) : Polynomial F :=
  bestLineOracle f r (x, h)

/-- The ALMSS corrected point table: the plurality of the best line polynomials'
basepoint values over all directions `h`. -/
noncomputable def fhat (f : (Fin m → F) → F) (r : ℕ) : (Fin m → F) → F :=
  fun x => pluralityValue (fun h : Fin m → F => (bestLinePoly f r x h).eval 0)

/-- Per-line failure probability of a polynomial `p` against `g : F → F` equals
`1 − agreeCount g p / |F|`. -/
theorem eventProb_eval_ne_eq (g : F → F) (p : Polynomial F) :
    eventProb (fun t : F => p.eval t ≠ g t)
      = 1 - (agreeCount g p : ℝ) / (Fintype.card F : ℝ) := by
  have h1 : eventProb (fun t : F => p.eval t ≠ g t)
      = 1 - eventProb (fun t : F => p.eval t = g t) :=
    eventProb_not_eq_one_sub (fun t : F => p.eval t = g t)
  have h2 : eventProb (fun t : F => p.eval t = g t)
      = (agreeCount g p : ℝ) / (Fintype.card F : ℝ) := by
    rw [eventProb_eq_filter_card_div, Finset.filter_congr_decidable]; rfl
  rw [h1, h2]

/-- Monotonicity of the uniform average. -/
private theorem avg_mono {Ω : Type*} [Fintype Ω] {a b : Ω → ℝ}
    (h : ∀ ω, a ω ≤ b ω) : Probability.avg a ≤ Probability.avg b := by
  unfold Probability.avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

/-- On any line, the line-indexed best oracle achieves agreement at least that of
any degree-`≤ r` polynomial (the line-invariant maximality). -/
theorem agreeCount_le_bestLineOracle (f : (Fin m → F) → F) (r : ℕ) (x h : Fin m → F)
    (p : Polynomial F) (hp : p.natDegree ≤ r) :
    agreeCount (fun t => f (lineMap x h t)) p
      ≤ agreeCount (fun t => f (lineMap x h t)) (bestLineOracle f r (x, h)) := by
  by_cases hh : h = 0
  · -- Degenerate direction: the oracle is `C (f x)`, achieving full agreement.
    have hfull : agreeCount (fun t => f (lineMap x h t)) (bestLineOracle f r (x, h))
        = Fintype.card F := by
      have hbase : bestLineOracle f r (x, h) = Polynomial.C (f x) := by
        simp [bestLineOracle, hh]
      have hagree : ∀ t : F, (bestLineOracle f r (x, h)).eval t = f (lineMap x h t) := by
        intro t
        rw [hbase, Polynomial.eval_C]
        have hxm : lineMap x h t = x := by subst hh; funext i; simp [lineMap]
        rw [hxm]
      unfold agreeCount
      rw [Finset.filter_true_of_mem (fun t _ => hagree t), Finset.card_univ]
    rw [hfull]
    unfold agreeCount
    exact le_trans (Finset.card_filter_le _ _) (le_of_eq Finset.card_univ)
  · -- Nondegenerate: reindex to the canonical restriction and use `bestPoly` maximality.
    have hex : ∃ i, h i ≠ 0 := by
      rcases Function.ne_iff.mp hh with ⟨i, hi⟩; exact ⟨i, by simpa using hi⟩
    set c := shiftCoord x h with hcdef
    have hFE1 : (fun u => f (lineMap x h (u - c))) = lineRestr f (canonBase x h) h := by
      funext u
      have hcb := lineRestr_canonBase f x h (u - c)
      rw [show c + (u - c) = u by ring] at hcb
      exact hcb.symm
    have hFE2 : (fun u => lineRestr f (canonBase x h) h (u + c)) = fun t => f (lineMap x h t) := by
      funext u
      rw [add_comm u c, lineRestr_canonBase f x h u]
    have horacle : agreeCount (fun t => f (lineMap x h t)) (bestLineOracle f r (x, h))
        = agreeCount (lineRestr f (canonBase x h) h) (bestPoly (lineRestr f (canonBase x h) h) r) := by
      have hbase : bestLineOracle f r (x, h)
          = (bestPoly (lineRestr f (canonBase x h) h) r).comp (X + C c) := by
        simp [bestLineOracle, hh, hcdef]
      rw [hbase, agreeCount_comp_X_add_C, hFE1]
    have hp_eq : agreeCount (fun t => f (lineMap x h t)) p
        = agreeCount (lineRestr f (canonBase x h) h) (p.comp (X + C (-c))) := by
      rw [agreeCount_comp_X_add_C]
      congr 1
      funext u
      rw [sub_neg_eq_add]
      exact (congrFun hFE2 u).symm
    rw [horacle, hp_eq]
    refine agreeCount_le_bestPoly (lineRestr f (canonBase x h) h) r (p.comp (X + C (-c))) ?_
    rw [natDegree_comp_X_add_C]; exact hp

/-- Per-line: the best line oracle fails no more often than any degree-`≤ r`
oracle polynomial. -/
theorem perLine_bestLineOracle_fail_le (f : (Fin m → F) → F) (r : ℕ)
    (B : LineOracle F m) (hB : OracleDegreeLE B r) (l : (Fin m → F) × (Fin m → F)) :
    eventProb (fun t : F => (bestLineOracle f r l).eval t ≠ f (lineMap l.1 l.2 t))
      ≤ eventProb (fun t : F => (B l).eval t ≠ f (lineMap l.1 l.2 t)) := by
  have key : ∀ p : Polynomial F,
      eventProb (fun t : F => p.eval t ≠ f (lineMap l.1 l.2 t))
        = 1 - (agreeCount (fun t => f (lineMap l.1 l.2 t)) p : ℝ) / (Fintype.card F : ℝ) :=
    fun p => eventProb_eval_ne_eq (fun t => f (lineMap l.1 l.2 t)) p
  rw [key (bestLineOracle f r l), key (B l)]
  have hcard : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hmono : (agreeCount (fun t => f (lineMap l.1 l.2 t)) (B l) : ℝ)
      ≤ (agreeCount (fun t => f (lineMap l.1 l.2 t)) (bestLineOracle f r l) : ℝ) := by
    have := agreeCount_le_bestLineOracle f r l.1 l.2 (B l) (hB l)
    exact_mod_cast this
  have hdiv := div_le_div_of_nonneg_right hmono (le_of_lt hcard)
  linarith

/-- **ALMSS Proposition 64.**  The best line oracle has line-point failure rate no
larger than any supplied degree-`≤ r` line oracle. -/
theorem bestLineOracle_fail_le (f : (Fin m → F) → F) (r : ℕ)
    (B : LineOracle F m) (hB : OracleDegreeLE B r) :
    lineFailRate f (bestLineOracle f r) ≤ lineFailRate f B := by
  rw [lineFailRate, lineFailRate, eventProb_prod_eq_avg_right, eventProb_prod_eq_avg_right]
  exact avg_mono fun l => perLine_bestLineOracle_fail_le f r B hB l

/-- **The shear identity for the best line oracle.** Because the oracle is indexed by the
geometric line, evaluating at parameter `t` from basepoint `x` equals evaluating at parameter `0`
from the basepoint `x + t·h` of the same line. This is the pointwise fact behind the
measure-preserving shear in ALMSS Lemma 66 (`basepointFailRate_eq_lineFailRate`). -/
theorem bestLineOracle_shear (f : (Fin m → F) → F) (r : ℕ) (x h : Fin m → F) (t : F) :
    (bestLineOracle f r (x, h)).eval t = (bestLineOracle f r (lineMap x h t, h)).eval 0 := by
  by_cases hh : h = 0
  · have hxm : lineMap x h t = x := by subst hh; funext i; simp [lineMap]
    have h1 : bestLineOracle f r (x, h) = Polynomial.C (f x) := by simp [bestLineOracle, hh]
    have h2 : bestLineOracle f r (lineMap x h t, h) = Polynomial.C (f (lineMap x h t)) := by
      simp [bestLineOracle, hh]
    rw [h1, h2, hxm, Polynomial.eval_C, Polynomial.eval_C]
  · have hex : ∃ i, h i ≠ 0 := by
      rcases Function.ne_iff.mp hh with ⟨i, hi⟩; exact ⟨i, by simpa using hi⟩
    have h1 : bestLineOracle f r (x, h)
        = (bestPoly (lineRestr f (canonBase x h) h) r).comp (X + C (shiftCoord x h)) := by
      simp [bestLineOracle, hh]
    have h2 : bestLineOracle f r (lineMap x h t, h)
        = (bestPoly (lineRestr f (canonBase (lineMap x h t) h) h) r).comp
          (X + C (shiftCoord (lineMap x h t) h)) := by
      simp [bestLineOracle, hh]
    rw [h1, h2, canonBase_lineMap x h t hex, shiftCoord_lineMap x h t hex]
    simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    congr 1
    ring

end

end
end PCP.ALMSS
