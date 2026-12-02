import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A coarse univariate Remez-type inequality on `[-1,1]`

Two results, intended for anti-concentration and small-ball estimates:

* `abs_eval_le_of_bdd_on_separated_nodes`: if a real polynomial `P` of degree at most `d` satisfies
  `|P| ≤ A` on `d+1` nodes in `[-1,1]` that are pairwise at distance at least `δ`, then
  `|P x| ≤ (d+1) (2/δ)^d A` for every `x ∈ [-1,1]`. The proof writes `P` as its Lagrange
  interpolant on the nodes and bounds each Lagrange basis polynomial by `(2/δ)^d`.
* `exists_separated_finset_of_volume_gt`: a measurable set `E ⊆ ℝ` with
  `volume E > k · 2δ` contains `k+1` points that are pairwise at distance at least `δ`
  (greedy packing).

Together they say: if a degree-`d` polynomial is small on a subset of `[-1,1]` of large Lebesgue
measure, then it is not too large on the whole interval. The constants are not sharp.
-/

namespace ForMathlib

open scoped BigOperators Polynomial
open Real MeasureTheory

noncomputable section

namespace Analysis

namespace Remez

open Lagrange

/-- A finset of real nodes is `δ`-separated if any two distinct nodes are at distance at least
`δ`. -/
def Separated (s : Finset ℝ) (δ : ℝ) : Prop :=
  ∀ ⦃a b⦄, a ∈ s → b ∈ s → a ≠ b → δ ≤ |a - b|

/-!
## Greedy selection and coverings by `δ`-intervals

To pass from a measure lower bound to the existence of many separated nodes, we use the standard
greedy packing argument: if a set has large Lebesgue measure, it cannot be covered by too few
intervals of length `2δ`.
-/

/-- The `δ`-cover of a finset of nodes: union of closed intervals `Icc (x-δ) (x+δ)`. -/
def cover (δ : ℝ) (s : Finset ℝ) : Set ℝ :=
  ⋃ x ∈ s, Set.Icc (x - δ) (x + δ)

lemma mem_cover_iff {δ : ℝ} {s : Finset ℝ} {y : ℝ} :
    y ∈ cover δ s ↔ ∃ x ∈ s, y ∈ Set.Icc (x - δ) (x + δ) := by
  classical
  simp [cover, and_left_comm, exists_and_left]

lemma not_mem_cover_iff {δ : ℝ} {s : Finset ℝ} {y : ℝ} :
    y ∉ cover δ s ↔ ∀ x ∈ s, y ∉ Set.Icc (x - δ) (x + δ) := by
  classical
  simp [mem_cover_iff]

lemma le_abs_sub_of_not_mem_Icc {x y δ : ℝ} (hδ : 0 ≤ δ) (hy : y ∉ Set.Icc (x - δ) (x + δ)) :
    δ ≤ |y - x| := by
  have hy' : ¬(x - δ ≤ y ∧ y ≤ x + δ) := by
    simpa [Set.Icc, Set.mem_ofPred_eq] using hy
  have h : y < x - δ ∨ x + δ < y := by
    have h' : (¬(x - δ ≤ y)) ∨ (¬(y ≤ x + δ)) := (not_and_or.1 hy')
    rcases h' with h' | h'
    · exact Or.inl (lt_of_not_ge h')
    · exact Or.inr (lt_of_not_ge h')
  rcases h with hlt | hgt
  · have hyx : y ≤ x := by linarith [hlt, hδ]
    have : δ ≤ x - y := by linarith
    have : δ ≤ |x - y| := by
      simpa [abs_of_nonneg (sub_nonneg.2 hyx)] using this
    simpa [abs_sub_comm] using this
  · have hxy : x ≤ y := by linarith [hgt, hδ]
    have : δ ≤ y - x := by linarith
    simpa [abs_of_nonneg (sub_nonneg.2 hxy)] using this

lemma le_abs_sub_of_not_mem_cover {δ : ℝ} {s : Finset ℝ} {y : ℝ} (hδ : 0 ≤ δ)
    (hy : y ∉ cover δ s) :
    ∀ x ∈ s, δ ≤ |y - x| := by
  intro x hx
  have : y ∉ Set.Icc (x - δ) (x + δ) := (not_mem_cover_iff.1 hy) x hx
  exact le_abs_sub_of_not_mem_Icc (x := x) (y := y) (δ := δ) hδ this

lemma separated_insert_of_not_mem_cover {δ : ℝ} {s : Finset ℝ} {y : ℝ}
    (hδ : 0 ≤ δ) (hs : Separated s δ) (hy : y ∉ cover δ s) :
    Separated (insert y s) δ := by
  classical
  have hysep : ∀ x ∈ s, δ ≤ |y - x| := le_abs_sub_of_not_mem_cover (s := s) (y := y) hδ hy
  intro a b ha hb hab
  rcases Finset.mem_insert.1 ha with rfl | ha'
  · rcases Finset.mem_insert.1 hb with rfl | hb'
    · exact (hab rfl).elim
    · simpa [abs_sub_comm] using hysep b hb'
  · rcases Finset.mem_insert.1 hb with rfl | hb'
    · simpa [abs_sub_comm] using hysep a ha'
    · exact hs ha' hb' hab

lemma cover_insert (δ : ℝ) (y : ℝ) (s : Finset ℝ) :
    cover δ (insert y s) = Set.Icc (y - δ) (y + δ) ∪ cover δ s := by
  classical
  ext x
  simp [cover]

/-- The `δ`-cover of `s` has Lebesgue measure at most `|s| · 2δ`. -/
lemma volume_cover_le (δ : ℝ) (s : Finset ℝ) :
    volume (cover δ s) ≤ (s.card : ENNReal) * ENNReal.ofReal (2 * δ) := by
  classical
  refine Finset.induction_on s ?h0 ?hins
  · simp [cover]
  · intro y s hy hs
    have h_union : cover δ (insert y s) = Set.Icc (y - δ) (y + δ) ∪ cover δ s := cover_insert δ y s
    -- Use subadditivity of measure for unions.
    have hle : volume (cover δ (insert y s)) ≤ volume (Set.Icc (y - δ) (y + δ)) + volume (cover δ s) := by
      simpa [h_union] using
        (measure_union_le (μ := (volume : Measure ℝ)) (Set.Icc (y - δ) (y + δ)) (cover δ s))
    have hI : volume (Set.Icc (y - δ) (y + δ)) = ENNReal.ofReal (2 * δ) := by
      have : (y + δ) - (y - δ) = 2 * δ := by ring
      simp [Real.volume_Icc, this]
    have hrec : volume (cover δ s) ≤ (s.card : ENNReal) * ENNReal.ofReal (2 * δ) := hs
    calc
      volume (cover δ (insert y s))
          ≤ volume (Set.Icc (y - δ) (y + δ)) + volume (cover δ s) := hle
      _ ≤ ENNReal.ofReal (2 * δ) + (s.card : ENNReal) * ENNReal.ofReal (2 * δ) := by
            gcongr
            · simp [hI]
      _ = ((insert y s).card : ENNReal) * ENNReal.ofReal (2 * δ) := by
            have : (insert y s).card = s.card + 1 := Finset.card_insert_of_notMem hy
            simp [this, add_mul, add_comm]

lemma separated_mono {s : Finset ℝ} {δ δ' : ℝ} (h : Separated s δ) (hδ : δ' ≤ δ) :
    Separated s δ' := by
  intro a b ha hb hab
  exact le_trans hδ (h ha hb hab)

lemma abs_sub_le_two_of_mem_Icc {x y : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    |x - y| ≤ 2 := by
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  have h1 : x - y ≤ 2 := by linarith
  have h2 : -(x - y) ≤ 2 := by linarith
  exact abs_le.2 ⟨by linarith, h1⟩

lemma abs_eval_basisDivisor_le {x a b δ : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hb : b ∈ Set.Icc (-1 : ℝ) 1)
    (hδpos : 0 < δ)
    (hsep : δ ≤ |a - b|) :
    |Polynomial.eval x (Lagrange.basisDivisor a b)| ≤ (2 / δ) := by
  -- `basisDivisor a b = C (a - b)⁻¹ * (X - C b)`.
  have hxb : |x - b| ≤ 2 := abs_sub_le_two_of_mem_Icc hx hb
  have hab' : |a - b|⁻¹ ≤ δ⁻¹ := by
    have := (one_div_le_one_div_of_le hδpos hsep)
    simpa [one_div] using this
  calc
    |Polynomial.eval x (Lagrange.basisDivisor a b)|
        = |(a - b)⁻¹ * (x - b)| := by
            simp [Lagrange.basisDivisor, Polynomial.eval_mul]
    _ = |a - b|⁻¹ * |x - b| := by
            simp [abs_mul, abs_inv]
    _ ≤ |a - b|⁻¹ * 2 := by gcongr
    _ ≤ δ⁻¹ * 2 := by gcongr
    _ = 2 / δ := by
            simp [div_eq_mul_inv, mul_comm]

lemma abs_eval_basis_le_of_separated {s : Finset ℝ} {δ : ℝ} {i x : ℝ}
    (hi : i ∈ s)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hs : ∀ a ∈ s, a ∈ Set.Icc (-1 : ℝ) 1)
    (hδpos : 0 < δ)
    (hsep : Separated s δ) :
    |Polynomial.eval x (Lagrange.basis s (fun t : ℝ => t) i)| ≤ (2 / δ) ^ (s.card - 1) := by
  classical
  -- Expand the basis polynomial as a product of basisDivisors.
  have hprod :
      Polynomial.eval x (Lagrange.basis s (fun t : ℝ => t) i) =
        ∏ j ∈ s.erase i, Polynomial.eval x (Lagrange.basisDivisor i j) := by
    simp [Lagrange.basis, Polynomial.eval_prod]
  -- Take absolute values, use `|∏| = ∏ | |`, and bound each factor by `2/δ`.
  have hfac :
      ∀ j, j ∈ s.erase i →
        |Polynomial.eval x (Lagrange.basisDivisor i j)| ≤ (2 / δ) := by
    intro j hj
    have hj' : j ∈ s := (Finset.mem_erase.1 hj).2
    have hij : i ≠ j := (Finset.mem_erase.1 hj).1.symm
    have hs_i : i ∈ Set.Icc (-1 : ℝ) 1 := hs i hi
    have hs_j : j ∈ Set.Icc (-1 : ℝ) 1 := hs j hj'
    have hsepij : δ ≤ |i - j| := hsep hi hj' hij
    simpa using
      (abs_eval_basisDivisor_le (x := x) (a := i) (b := j) (δ := δ) hx hs_j hδpos hsepij)
  calc
    |Polynomial.eval x (Lagrange.basis s (fun t : ℝ => t) i)|
        = |∏ j ∈ s.erase i, Polynomial.eval x (Lagrange.basisDivisor i j)| := by
            simp [hprod]
    _ = ∏ j ∈ s.erase i, |Polynomial.eval x (Lagrange.basisDivisor i j)| := by
            simpa using (Finset.abs_prod (s := s.erase i) (f := fun j => Polynomial.eval x (Lagrange.basisDivisor i j)))
    _ ≤ ∏ _j ∈ s.erase i, (2 / δ) := by
            refine Finset.prod_le_prod₀ ?_ ?_
            · intro j hj
              exact abs_nonneg _
            · intro j hj
              exact hfac j hj
    _ = (2 / δ) ^ (s.erase i).card := by
            simpa using (Finset.prod_const (s := s.erase i) (b := (2 / δ)))
    _ = (2 / δ) ^ (s.card - 1) := by
            simp [Finset.card_erase_of_mem hi]

/-- **Coarse Remez inequality via separated interpolation nodes** on `[-1,1]`.

Let `P` be a real polynomial of degree at most `d`. If `s ⊆ [-1,1]` is a set of `d+1`
`δ`-separated nodes (`δ > 0`) on which `|P| ≤ A`, then `|P x| ≤ |s| · (2/δ)^d · A` for every
`x ∈ [-1,1]`.
-/
theorem abs_eval_le_of_bdd_on_separated_nodes {P : ℝ[X]} {d : ℕ}
    {s : Finset ℝ} {δ A : ℝ}
    (hs_card : s.card = d + 1)
    (hs_Icc : ∀ a ∈ s, a ∈ Set.Icc (-1 : ℝ) 1)
    (hδpos : 0 < δ)
    (hsep : Separated s δ)
    (hPdeg : P.degree ≤ d)
    (hPbnd : ∀ a ∈ s, |P.eval a| ≤ A) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ (s.card : ℝ) * (2 / δ) ^ d * A := by
  classical
  intro x hx
  have hdeg_lt : P.degree < (d + 1 : ℕ) := by
    exact lt_of_le_of_lt hPdeg (WithBot.coe_lt_coe.2 (Nat.lt_succ_self d))
  have hdeg_lt' : P.degree < (s.card : ℕ) := by simpa [hs_card] using hdeg_lt
  have hid_inj : Set.InjOn (fun t : ℝ => t) s := by
    intro a ha b hb hab
    simpa using hab
  -- Interpolate `P` on `s` using the identity nodal map.
  have hP_interp :
      P = Lagrange.interpolate s (fun t : ℝ => t) (fun a => P.eval a) := by
    simpa using (Lagrange.eq_interpolate (s := s) (v := fun t : ℝ => t)
      (f := P) hid_inj hdeg_lt')
  -- Evaluate at `x` and bound the resulting sum.
  have hx_eval :
      P.eval x =
        ∑ a ∈ s, P.eval a * Polynomial.eval x (Lagrange.basis s (fun t : ℝ => t) a) := by
    have : P.eval x = (Lagrange.interpolate s (fun t : ℝ => t) (fun a => P.eval a)).eval x := by
      simpa using congrArg (fun Q : ℝ[X] => Q.eval x) hP_interp
    -- `interpolate_apply` expresses the interpolant as a sum of `C (P.eval a) * basis _ a`.
    simpa [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, mul_assoc, mul_left_comm, mul_comm] using this
  -- Use triangle inequality and the basis bound.
  have hsum_abs :
      |P.eval x| ≤
        ∑ a ∈ s, |P.eval a| * |Polynomial.eval x (Lagrange.basis s (fun t : ℝ => t) a)| := by
    have h :=
      Finset.abs_sum_le_sum_abs
        (f := fun a : ℝ =>
          (P.eval a) * Polynomial.eval x (Lagrange.basis s (fun t : ℝ => t) a))
        (s := s)
    simpa [hx_eval, abs_mul, mul_assoc, mul_left_comm, mul_comm] using h
  have hbasis :
      ∀ a ∈ s, |Polynomial.eval x (Lagrange.basis s (fun t : ℝ => t) a)| ≤ (2 / δ) ^ d := by
    intro a ha
    have h :=
      abs_eval_basis_le_of_separated (s := s) (δ := δ) (i := a) (x := x) ha hx
        (by intro b hb; exact hs_Icc b hb) hδpos hsep
    have : (s.card - 1) = d := by
      simp [hs_card]
    simpa [this] using h
  have hPbnd' : ∀ a ∈ s, |P.eval a| * |Polynomial.eval x (Lagrange.basis s (fun t : ℝ => t) a)|
      ≤ A * (2 / δ) ^ d := by
    intro a ha
    have h1 := hPbnd a ha
    have h2 := hbasis a ha
    have hA : 0 ≤ A := le_trans (abs_nonneg _) h1
    calc
      |P.eval a| * |Polynomial.eval x (Lagrange.basis s (fun t : ℝ => t) a)|
          ≤ A * (2 / δ) ^ d := by
              gcongr
      _ = A * (2 / δ) ^ d := rfl
  -- Sum the bound, then simplify.
  have hsum_le :
      (∑ a ∈ s, |P.eval a| * |Polynomial.eval x (Lagrange.basis s (fun t : ℝ => t) a)|)
        ≤ (s.card : ℝ) * (2 / δ) ^ d * A := by
    have h1 :
        (∑ a ∈ s, |P.eval a| * |Polynomial.eval x (Lagrange.basis s (fun t : ℝ => t) a)|)
          ≤ ∑ _a ∈ s, A * (2 / δ) ^ d := by
      refine Finset.sum_le_sum ?_
      intro a ha
      exact hPbnd' a ha
    have : (∑ _a ∈ s, A * (2 / δ) ^ d) = (s.card : ℝ) * (A * (2 / δ) ^ d) := by
      simp [Finset.sum_const]
    calc
      (∑ a ∈ s, |P.eval a| * |Polynomial.eval x (Lagrange.basis s (fun t : ℝ => t) a)|)
          ≤ (s.card : ℝ) * (A * (2 / δ) ^ d) := by
              simpa [this] using h1
      _ = (s.card : ℝ) * (2 / δ) ^ d * A := by ring
  exact le_trans hsum_abs hsum_le

/-!
## From measure to separated nodes

If `volume E` is larger than `k` times the length `2δ`, then `E` contains at least `k+1` many
`δ`-separated points (greedy packing).
-/

/-- **Greedy packing**: if `E ⊆ ℝ` is measurable, `δ > 0` and `volume E > k · 2δ`, then `E`
contains a `δ`-separated set of `k+1` points. -/
theorem exists_separated_finset_of_volume_gt {E : Set ℝ} (hE : MeasurableSet E)
    {k : ℕ} {δ : ℝ} (hδpos : 0 < δ)
    (hvol : volume E > (k : ENNReal) * ENNReal.ofReal (2 * δ)) :
    ∃ s : Finset ℝ, s.card = k + 1 ∧ (∀ x ∈ s, x ∈ E) ∧ Separated s δ := by
  classical
  have hE' : MeasurableSet E := hE
  -- Greedy construction: from `m ≤ k` separated points of `E`, add a point of `E` outside their
  -- `δ`-cover.
  have hδ : 0 ≤ δ := le_of_lt hδpos
  have hmono : ∀ m : ℕ, m ≤ k → (m : ENNReal) * ENNReal.ofReal (2 * δ) < volume E := by
    intro m hm
    have hm' : (m : ENNReal) ≤ (k : ENNReal) := (Nat.cast_le (α := ENNReal)).2 hm
    have : (m : ENNReal) * ENNReal.ofReal (2 * δ) ≤ (k : ENNReal) * ENNReal.ofReal (2 * δ) := by
      simpa using (mul_le_mul_left hm' (ENNReal.ofReal (2 * δ)))
    exact lt_of_le_of_lt this hvol
  -- Induct on `k+1` (constructing `m` points for all `m ≤ k+1`).
  have hbuild : ∀ m : ℕ, m ≤ k + 1 →
      ∃ s : Finset ℝ, s.card = m ∧ (∀ x ∈ s, x ∈ E) ∧ Separated s δ := by
    intro m hm
    induction m with
    | zero =>
        refine ⟨∅, by simp, by simp, ?_⟩
        intro a b ha
        simp at ha
    | succ m ih =>
        have hm' : m ≤ k := Nat.le_of_succ_le_succ hm
        rcases ih (Nat.le_trans (Nat.le_succ m) hm) with ⟨s, hs_card, hsE, hs_sep⟩
    -- If `E ⊆ cover δ s`, then `volume E ≤ volume (cover δ s) ≤ m * ofReal(2δ)`, contradiction.
        have h_exists : ∃ y, y ∈ E ∧ y ∉ cover δ s := by
          by_contra h'
          have hsub : E ⊆ cover δ s := by
            intro y hyE
            by_contra hyc
            exact h' ⟨y, hyE, hyc⟩
          have hvol_le : volume E ≤ volume (cover δ s) := measure_mono hsub
          have hcover_le : volume (cover δ s) ≤ (s.card : ENNReal) * ENNReal.ofReal (2 * δ) :=
            volume_cover_le (δ := δ) s
          have hlt : (s.card : ENNReal) * ENNReal.ofReal (2 * δ) < volume E := by
            have := hmono m hm'
            simpa [hs_card] using this
          exact (not_lt_of_ge (le_trans hvol_le hcover_le)) hlt
        rcases h_exists with ⟨y, hyE, hyc⟩
        have hy_not_mem : y ∉ s := by
          intro hyin
          -- If `y ∈ s` then `y ∈ cover δ s` (since `δ ≥ 0` and `y ∈ Icc(y-δ,y+δ)`).
          have : y ∈ cover δ s := by
            refine (mem_cover_iff (δ := δ) (s := s) (y := y)).2 ?_
            refine ⟨y, hyin, ?_⟩
            have : y ∈ Set.Icc (y - δ) (y + δ) := by
              constructor <;> linarith [hδ]
            simpa using this
          exact hyc this
        refine ⟨insert y s, ?_, ?_, ?_⟩
        · -- cardinality
          simp [hs_card, hy_not_mem]
        · -- the points lie in `E`
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hyE
          · exact hsE x hx
        · -- separation
          exact separated_insert_of_not_mem_cover (δ := δ) (s := s) (y := y) hδ hs_sep hyc
  exact (hbuild (k + 1) le_rfl)

end Remez

end Analysis

end
