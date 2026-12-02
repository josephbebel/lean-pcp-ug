import PCP.ALMSS.Defs
import Probability.Events.ProductConditioning
import PCP.RazSafra.Lemma4.PlaneReconstruction
import PCP.RazSafra.Lemma4.LowDegreeReconstruction

/-!
# Line-local characterization of low total degree

A function `f : F^m → F` whose restriction to every affine line has degree `≤ r` is represented
by a multivariate polynomial of total degree `≤ r`, provided `2r < |F|`.

This is the final algebraic step of the Arora–Lund–Motwani–Sudan–Szegedy (ALMSS) argument. It is
proved by induction on `m` rather than through the axis-line reconstruction
`PCP.RazSafra.reconstructFromLines_spec`, which only gives total degree `≤ m·r`: the hypothesis
`2r < |F|` does not depend on `m`, so `m·r` can exceed `|F|` and the degree descent below would not
apply. The induction keeps the degree of the interpolant at `≤ 2r` and then descends from `2r`
to `r`.

The degree descent is `totalDegree_le_of_repr_isLineLowDegree`; the main result is
`totalDegree_le_of_isLineLowDegree`.
-/

namespace PCP.ALMSS
section

open Probability MvPolynomial Probability PCP.RazSafra Probability

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

/-- `f` restricts to a degree-`≤ r` univariate polynomial on every affine line. -/
def IsLineLowDegree (f : (Fin m → F) → F) (r : ℕ) : Prop :=
  ∀ x h : Fin m → F, ∃ p : Polynomial F,
    p.natDegree ≤ r ∧ ∀ t : F, f (lineMap x h t) = p.eval t

/-- A nonzero polynomial of total degree below `|F|` has a nonvanishing point. -/
theorem exists_eval_ne_zero (L : MvPolynomial (Fin m) F) (hL : L ≠ 0)
    (hd : L.totalDegree < Fintype.card F) :
    ∃ v : Fin m → F, MvPolynomial.eval v L ≠ 0 := by
  by_contra hc
  simp only [not_exists, not_not] at hc
  have hone : eventProb (fun v : Fin m → F => MvPolynomial.eval v L = 0) = 1 := by
    have heq : (fun v : Fin m → F => MvPolynomial.eval v L = 0) = fun _ => True := by
      funext v; exact eq_true (hc v)
    rw [heq, eventProb_const]
    simp [propIndicator]
  have hle := PCP.mvPolynomial_zero_eventProb_le_totalDegree_div_card L hL
  rw [hone] at hle
  have hcard : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hcard, one_mul] at hle
  have : Fintype.card F ≤ L.totalDegree := by exact_mod_cast hle
  omega

/-- **Degree descent.**  A polynomial `g` representing a line-low-degree
function `f`, with total degree already below `|F|`, in fact has total degree `≤ r`. -/
theorem totalDegree_le_of_repr_isLineLowDegree (r : ℕ) (g : MvPolynomial (Fin m) F)
    (f : (Fin m → F) → F) (hgf : ∀ x, MvPolynomial.eval x g = f x)
    (hgdeg : g.totalDegree < Fintype.card F) (hr : r < Fintype.card F)
    (hline : IsLineLowDegree f r) :
    g.totalDegree ≤ r := by
  by_cases hle : g.totalDegree ≤ r
  · exact hle
  · have hlt : r < g.totalDegree := not_le.mp hle
    have hg0 : g ≠ 0 := by rintro rfl; simp only [MvPolynomial.totalDegree_zero] at hlt; omega
    have hLne : MvPolynomial.homogeneousComponent g.totalDegree g ≠ 0 :=
      homogeneousComponent_totalDegree_ne_zero hg0
    have hLdeg :
        (MvPolynomial.homogeneousComponent g.totalDegree g).totalDegree < Fintype.card F := by
      rw [(MvPolynomial.homogeneousComponent_isHomogeneous g.totalDegree g).totalDegree hLne]
      exact hgdeg
    obtain ⟨v, hv⟩ := exists_eval_ne_zero _ hLne hLdeg
    set ℓ : AffLine F m := ⟨0, v⟩ with hℓ
    obtain ⟨p, hpdeg, hp⟩ := hline ℓ.base ℓ.dir
    have hagree : restrictToLine g ℓ = p := by
      refine univariate_eq_of_agree_card_gt (fun t => f (ℓ.pointAt t)) (restrictToLine g ℓ) p
        (max g.totalDegree r) (le_trans (restrictToLine_natDegree_le g ℓ) (le_max_left _ _))
        (le_trans hpdeg (le_max_right _ _)) Finset.univ ?_ ?_ ?_
      · rw [Finset.card_univ]; exact max_lt hgdeg hr
      · intro t _; rw [restrictToLine_eval, hgf]
      · intro t _; exact hp t
    refine totalDegree_le_of_restrictToLine_natDegree_le_of_ne_zero g ℓ r hg0 ?_ ?_
    · simpa [hℓ] using hv
    · rw [hagree]; exact hpdeg

omit [Fintype F] [DecidableEq F] in
/-- `LowDegreeOnLines` (axis lines) follows from `IsLineLowDegree` (all lines):
the axis line is the line in the corresponding standard direction. -/
theorem lowDegreeOnLines_of_isLineLowDegree (r : ℕ) (f : (Fin m → F) → F)
    (h : IsLineLowDegree f r) : RazSafra.LowDegreeOnLines f r := by
  intro x i
  exact h x (fun j => if j = i then (1 : F) else 0)

/-- Existence half of the line-local characterization, by induction on the
dimension `k`. -/
private theorem lineLowDeg_exists (r : ℕ) (hq : 2 * r < Fintype.card F) :
    ∀ {k : ℕ} (f : (Fin k → F) → F), IsLineLowDegree f r →
      ∃ g : MvPolynomial (Fin k) F,
        g.totalDegree ≤ r ∧ ∀ x, MvPolynomial.eval x g = f x := by
  intro k
  induction k with
  | zero =>
    intro f _hf
    refine ⟨MvPolynomial.C (f (fun i => i.elim0)), by simp, fun x => ?_⟩
    rw [MvPolynomial.eval_C]
    congr 1
    funext i; exact i.elim0
  | succ n IH =>
    intro f hf
    -- Each last-coordinate slice is line-low-degree.
    have hslice : ∀ a : F, IsLineLowDegree (fun y : Fin n → F => f (Fin.snoc y a)) r := by
      intro a x' h'
      obtain ⟨p, hpdeg, hp⟩ := hf (Fin.snoc x' a) (Fin.snoc h' 0)
      refine ⟨p, hpdeg, fun t => ?_⟩
      have hsnoc : Fin.snoc (lineMap x' h' t) a
          = lineMap (Fin.snoc x' a) (Fin.snoc h' 0) t := by
        funext j
        refine Fin.lastCases ?_ ?_ j
        · simp [lineMap]
        · intro i; simp [lineMap, Fin.snoc_castSucc]
      show f (Fin.snoc (lineMap x' h' t) a) = p.eval t
      rw [hsnoc]; exact hp t
    have hLDL : RazSafra.LowDegreeOnLines f r := lowDegreeOnLines_of_isLineLowDegree r f hf
    -- Slice representatives from the inductive hypothesis.
    choose Pc hPdeg hPeval using
      (fun a => IH (fun y : Fin n → F => f (Fin.snoc y a)) (hslice a))
    -- A node set of `r+1` distinct field elements.
    obtain ⟨s, hscard⟩ : ∃ s : Finset F, s.card = r + 1 := by
      obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset F)) (n := r + 1) (by rw [Finset.card_univ]; omega)
      exact ⟨s, hs⟩
    have hrs : r < s.card := by rw [hscard]; omega
    -- The Lagrange interpolant of the slices in the last variable.
    set P : MvPolynomial (Fin (n + 1)) F :=
      ∑ a ∈ s, Polynomial.aeval (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) F)
        (Lagrange.basis s id a) * MvPolynomial.rename Fin.castSucc (Pc a) with hPdef
    -- Total degree `≤ 2r`.
    have hPtot : P.totalDegree ≤ 2 * r := by
      rw [hPdef]
      refine MvPolynomial.totalDegree_finsetSum_le ?_
      intro a ha
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      have h1 : (Polynomial.aeval (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) F)
          (Lagrange.basis s id a)).totalDegree ≤ r := by
        refine le_trans (totalDegree_aeval_X_coord_le _ _) ?_
        rw [Lagrange.natDegree_basis (Set.injOn_id _) ha, hscard]; omega
      have h2 : (MvPolynomial.rename Fin.castSucc (Pc a)).totalDegree ≤ r :=
        le_trans (MvPolynomial.totalDegree_rename_le _ _) (hPdeg a)
      omega
    -- `P` represents `f` (last-coordinate Lagrange recovery).
    have hPf : ∀ x, MvPolynomial.eval x P = f x := by
      intro x
      have hupd : ∀ a, Function.update x (Fin.last n) a = Fin.snoc (Fin.init x) a := by
        intro a; funext j
        refine Fin.lastCases ?_ ?_ j
        · simp
        · intro i
          rw [Function.update_of_ne (Fin.castSucc_ne_last i), Fin.snoc_castSucc, Fin.init_def]
      rw [coord_lagrange_recovery f r hLDL s hrs x (Fin.last n), hPdef, map_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [map_mul, eval_aeval_X_coord, MvPolynomial.eval_rename, hupd a]
      congr 1
      show MvPolynomial.eval (x ∘ Fin.castSucc) (Pc a) = f (Fin.snoc (Fin.init x) a)
      rw [show (x ∘ Fin.castSucc) = Fin.init x from by funext i; rfl, hPeval a]
    -- Descend `2r → r`.
    refine ⟨P, ?_, hPf⟩
    exact totalDegree_le_of_repr_isLineLowDegree r P f hPf
      (lt_of_le_of_lt hPtot (by omega)) (by omega) hf

/-- **ALMSS line-local characterization.**  If every affine-line restriction of `f`
has degree `≤ r` and `2r < |F|`, then `f` is represented by a total-degree-`≤ r`
multivariate polynomial. -/
theorem totalDegree_le_of_isLineLowDegree (r : ℕ) (f : (Fin m → F) → F)
    (hq : 2 * r < Fintype.card F) (h : IsLineLowDegree f r) :
    ∃ g : MvPolynomial (Fin m) F,
      g.totalDegree ≤ r ∧ ∀ x : Fin m → F, MvPolynomial.eval x g = f x :=
  lineLowDeg_exists r hq f h

end

end
end PCP.ALMSS
