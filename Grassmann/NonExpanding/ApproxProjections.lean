import Grassmann.NonExpanding.Projections
import Grassmann.NonExpanding.Eigenspaces

/-!
# Approximate level projections: TR17-094 Theorem 2.25 and Appendix A

This file proves Theorem 2.25 of Dinur–Khot–Kindler–Minzer–Safra, *On Non-Optimally Expanding
Sets in Grassmann Graphs* (ECCC TR17-094), together with the supporting statements of its
Appendix A. Theorem 2.25 is the error bound that justifies working with the approximate
projections `F_{≈i}` of Definitions 2.23 and 2.24 instead of the exact level components `F_{=i}`:

`‖F_{=i} - F_{≈i}‖₂² ≤ 2^{26ℓ⁴ - k} ‖F‖_∞²`.

**Source note E51** (`Grassmann/NonExpanding/ERRATA.md`). The hypothesis is printed as
`k ≥ 13ℓ² + 1` in the statement of Theorem 2.25 in §2.4.2 and as `k ≥ 5ℓ² + 1` in its
restatement at the start of Appendix A.1, where it is proved.  Appendix A's own Lemma A.4
assumes `k ≥ 5ℓ² + 1`, so the appendix is self-consistent.  We take `k ≥ 13ℓ² + 1`, the
stronger of the two, so that no statement below is weaker than either printed form.

## Main results

* `claimA1`, `lemmaA2`, `lemmaA3`, `lemmaA4`, `claimA5`, `propositionA6`: Claim A.1,
  Lemmas A.2–A.4, Claim A.5 and Proposition A.6 of Appendix A.
* `theorem225`: Theorem 2.25.
-/

noncomputable section

namespace Grassmann.NonExpanding

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

section AppendixA

variable [Fintype V] [DecidableEq V]

/-- **The counting inequality behind Claim A.1.**  `1 + ∑_{j<i} [i j] 2^{j³} ≤ 2^{i³}`.

At `i = 1` this is the equality `1 + 1 = 2`, which is why the crude bound has to be replaced
by an exact computation there; from `i = 2` on, `[i j] ≤ 2^{i²}` and `2^{j³} ≤ 2^{(i-1)³}`
give `i·2^{i² + (i-1)³}`, and `i + i² + (i-1)³ + 1 ≤ i³` because
`i³ - (i-1)³ = 3i² - 3i + 1` outgrows `i² + i + 1` from `i = 2`. -/
theorem claimA1_count (i : ℕ) :
    1 + ∑ j ∈ Finset.range i, gauss2 i j * 2 ^ (j ^ 3) ≤ 2 ^ (i ^ 3) := by
  match i with
  | 0 => simp
  | 1 => simp [gauss2]
  | (m + 2) =>
    have hterm : ∀ j ∈ Finset.range (m + 2),
        gauss2 (m + 2) j * 2 ^ (j ^ 3) ≤ 2 ^ ((m + 2) ^ 2 + (m + 1) ^ 3) := by
      intro j hj
      rw [Finset.mem_range] at hj
      calc gauss2 (m + 2) j * 2 ^ (j ^ 3)
          ≤ 2 ^ ((m + 2) * ((m + 2) - j)) * 2 ^ ((m + 1) ^ 3) :=
            Nat.mul_le_mul (gauss2_le_two_pow (m + 2) j)
              (Nat.pow_le_pow_right (by norm_num)
                (Nat.pow_le_pow_left (by omega) 3))
        _ = 2 ^ ((m + 2) * ((m + 2) - j) + (m + 1) ^ 3) := by rw [pow_add]
        _ ≤ 2 ^ ((m + 2) ^ 2 + (m + 1) ^ 3) := by
            refine Nat.pow_le_pow_right (by norm_num) ?_
            have h : (m + 2) - j ≤ m + 2 := Nat.sub_le _ _
            nlinarith
    have hsum : ∑ j ∈ Finset.range (m + 2), gauss2 (m + 2) j * 2 ^ (j ^ 3)
        ≤ (m + 2) * 2 ^ ((m + 2) ^ 2 + (m + 1) ^ 3) := by
      calc ∑ j ∈ Finset.range (m + 2), gauss2 (m + 2) j * 2 ^ (j ^ 3)
          ≤ ∑ _j ∈ Finset.range (m + 2), 2 ^ ((m + 2) ^ 2 + (m + 1) ^ 3) :=
            Finset.sum_le_sum hterm
        _ = (m + 2) * 2 ^ ((m + 2) ^ 2 + (m + 1) ^ 3) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hi2 : m + 2 ≤ 2 ^ (m + 2) := Nat.le_of_lt (Nat.lt_two_pow_self)
    have hstep : (m + 2) * 2 ^ ((m + 2) ^ 2 + (m + 1) ^ 3)
        ≤ 2 ^ ((m + 2) + ((m + 2) ^ 2 + (m + 1) ^ 3)) := by
      calc (m + 2) * 2 ^ ((m + 2) ^ 2 + (m + 1) ^ 3)
          ≤ 2 ^ (m + 2) * 2 ^ ((m + 2) ^ 2 + (m + 1) ^ 3) := Nat.mul_le_mul_right _ hi2
        _ = 2 ^ ((m + 2) + ((m + 2) ^ 2 + (m + 1) ^ 3)) := (pow_add 2 _ _).symm
    have hexp : (m + 2) + ((m + 2) ^ 2 + (m + 1) ^ 3) + 1 ≤ (m + 2) ^ 3 := by nlinarith
    have hfin : 2 ^ ((m + 2) + ((m + 2) ^ 2 + (m + 1) ^ 3)) * 2 ≤ 2 ^ ((m + 2) ^ 3) := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hone : 1 ≤ 2 ^ ((m + 2) + ((m + 2) ^ 2 + (m + 1) ^ 3)) := Nat.one_le_two_pow
    omega

omit [DecidableEq V] in
/-- **TR17-094 Claim A.1**.  `‖f_{≈i}‖_∞ ≤ 2^{i³} ‖F‖_∞`.

Strong induction on `i` through Definition 2.23: `f_{≈i}(L_i)` is `μ_{L_i,in}(F)`, bounded
by `M`, minus the double sum over `j < i` and `L_j ⊆ L_i`, which has `[i j]` terms at level
`j`, each bounded by `2^{j³}M` inductively.  `claimA1_count` is the resulting count.

`i ≤ ℓ` is not needed: above `ℓ` the zoom-in is an average over an empty slice. -/
theorem claimA1 (F : GrVertex ell V → ℝ) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ L, |F L| ≤ M) :
    ∀ (i : ℕ) (Li : GrVertex i V), |fApprox ell F i Li| ≤ (2 : ℝ) ^ (i ^ 3) * M := by
  classical
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i with
    | 0 =>
      intro Li
      rw [fApprox_zero, show (0 : ℕ) ^ 3 = 0 from by norm_num, pow_zero, one_mul]
      exact abs_avg_le hM0 hM
    | (n + 1) =>
      intro Li
      have heq : fApprox ell F (n + 1) Li
          = zoomIn ell (Li : Submodule F2 V) F
            - ∑ j ∈ Finset.range (n + 1), ∑ Lj ∈ subVertices j Li, fApprox ell F j Lj := by
        rw [fApprox]
        show zoomIn ell (Li : Submodule F2 V) F
            - ∑ j ∈ (Finset.range (n + 1)).attach,
                ∑ Lj ∈ subVertices (j : ℕ) Li, fApprox ell F (j : ℕ) Lj
          = zoomIn ell (Li : Submodule F2 V) F
            - ∑ j ∈ Finset.range (n + 1), ∑ Lj ∈ subVertices j Li, fApprox ell F j Lj
        rw [Finset.sum_attach (Finset.range (n + 1))
          (fun j => ∑ Lj ∈ subVertices j Li, fApprox ell F j Lj)]
      have hz : |zoomIn ell (Li : Submodule F2 V) F| ≤ M := abs_zoomIn_le hM0 hM
      have hinner : ∀ j ∈ Finset.range (n + 1),
          |∑ Lj ∈ subVertices j Li, fApprox ell F j Lj|
            ≤ (gauss2 (n + 1) j : ℝ) * ((2 : ℝ) ^ (j ^ 3) * M) := by
        intro j hj
        rw [Finset.mem_range] at hj
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        refine le_trans (Finset.sum_le_sum fun Lj _ => ih j (by omega) Lj) ?_
        rw [Finset.sum_const, card_subVertices, nsmul_eq_mul]
      have hsum : |∑ j ∈ Finset.range (n + 1), ∑ Lj ∈ subVertices j Li, fApprox ell F j Lj|
          ≤ ∑ j ∈ Finset.range (n + 1), (gauss2 (n + 1) j : ℝ) * ((2 : ℝ) ^ (j ^ 3) * M) :=
        le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hinner)
      have hfac : ∑ j ∈ Finset.range (n + 1), (gauss2 (n + 1) j : ℝ) * ((2 : ℝ) ^ (j ^ 3) * M)
          = (∑ j ∈ Finset.range (n + 1), (gauss2 (n + 1) j : ℝ) * (2 : ℝ) ^ (j ^ 3)) * M := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hcntR : (1 : ℝ)
          + ∑ j ∈ Finset.range (n + 1), (gauss2 (n + 1) j : ℝ) * (2 : ℝ) ^ (j ^ 3)
          ≤ (2 : ℝ) ^ ((n + 1) ^ 3) := by
        have h := (Nat.cast_le (α := ℝ)).mpr (claimA1_count (n + 1))
        push_cast at h
        exact h
      rw [heq]
      refine le_trans (abs_sub _ _) ?_
      rw [hfac] at hsum
      calc |zoomIn ell (Li : Submodule F2 V) F|
            + |∑ j ∈ Finset.range (n + 1), ∑ Lj ∈ subVertices j Li, fApprox ell F j Lj|
          ≤ M + (∑ j ∈ Finset.range (n + 1),
              (gauss2 (n + 1) j : ℝ) * (2 : ℝ) ^ (j ^ 3)) * M := by linarith
        _ = (1 + ∑ j ∈ Finset.range (n + 1),
              (gauss2 (n + 1) j : ℝ) * (2 : ℝ) ^ (j ^ 3)) * M := by ring
        _ ≤ (2 : ℝ) ^ ((n + 1) ^ 3) * M := mul_le_mul_of_nonneg_right hcntR hM0

/-! ## Lemma A.2's exact identity

Definition 2.23 telescopes: `∑_{j ≤ t} ∑_{L_j ⊆ L_t} f_{≈j}(L_j)` is *exactly*
`μ_{L_t,in}(F)`.  Feeding that into the zoom-in of `f_{≈i}` on an `(i-1)`-space — where
Claim 2.7 handles the `μ_{L_i,in}(F)` term and the `L_j ⊆ L_{i-1}` part of each inner sum is
constant in `L_i` — kills every term except the `L_j ⊄ L_{i-1}` ones, and those collapse by
`sum_grSlice_sum_subVertices_notLe`.  This is an identity used in the paper's proof of
Lemma A.2.
-/

omit [DecidableEq V] in
/-- **Definition 2.23, telescoped**.
`∑_{j ≤ t} ∑_{L_j ⊆ L_t} f_{≈j}(L_j) = μ_{L_t,in}(F)`. -/
theorem sum_fApprox_subVertices {t : ℕ} (F : GrVertex ell V → ℝ) (Lt : GrVertex t V) :
    ∑ j ∈ Finset.range (t + 1), ∑ Lj ∈ subVertices j Lt, fApprox ell F j Lj
      = zoomIn ell (Lt : Submodule F2 V) F := by
  classical
  match t with
  | 0 =>
    rw [Finset.sum_range_one, subVertices_zero, Finset.sum_singleton, fApprox_zero,
      show (Lt : Submodule F2 V) = ⊥ from Submodule.finrank_eq_zero.mp Lt.2]
    exact (zoomAvg_bot_top F).symm
  | (m + 1) =>
    rw [Finset.sum_range_succ, subVertices_self, Finset.sum_singleton, fApprox]
    show (∑ j ∈ Finset.range (m + 1), ∑ Lj ∈ subVertices j Lt, fApprox ell F j Lj)
        + (zoomIn ell (Lt : Submodule F2 V) F
            - ∑ j ∈ (Finset.range (m + 1)).attach,
                ∑ Lj ∈ subVertices (j : ℕ) Lt, fApprox ell F (j : ℕ) Lj)
      = zoomIn ell (Lt : Submodule F2 V) F
    rw [Finset.sum_attach (Finset.range (m + 1))
      (fun j => ∑ Lj ∈ subVertices j Lt, fApprox ell F j Lj)]
    ring

open Boolean
omit [DecidableEq V] in
open Classical in
/-- The `j`-spaces inside an `(i+1)`-space `L' ⊇ L_i` that also sit inside `L_i` are exactly
the `j`-spaces inside `L_i` — so that part of Definition 2.23's inner sum is constant in
`L'`. -/
theorem subVertices_filter_le {i j : ℕ} {Li1 : GrVertex i V} {Li : GrVertex (i + 1) V}
    (hle : (Li1 : Submodule F2 V) ≤ (Li : Submodule F2 V)) :
    (subVertices j Li).filter
        (fun Lj : GrVertex j V => (Lj : Submodule F2 V) ≤ (Li1 : Submodule F2 V))
      = subVertices j Li1 := by
  classical
  ext Lj
  simp only [Finset.mem_filter, mem_subVertices]
  exact ⟨fun h => h.2, fun h => ⟨le_trans h hle, h⟩⟩

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The exact identity in the proof of TR17-094 Lemma A.2.**  Zooming `f_{≈(i+1)}` in on an
`i`-space leaves only the `j`-spaces (`j ≤ i`) that stick out of `L_i`:

`μ_{L_i,in}(f_{≈(i+1)}) = -(1/[k-i, 1]) ∑_{j ≤ i} ∑_{dim(L_i + L_j) = i+1} f_{≈j}(L_j)`. -/
theorem zoomIn_fApprox_eq {i : ℕ} (hil : i + 1 ≤ ell) (hk : ell ≤ Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) (Li1 : GrVertex i V) :
    zoomIn (i + 1) (Li1 : Submodule F2 V) (fApprox ell F (i + 1))
      = - (∑ j ∈ Finset.range (i + 1),
            ∑ Lj ∈ Finset.univ.filter (fun Lj : GrVertex j V =>
              Module.finrank F2 ((Li1 : Submodule F2 V) ⊔ (Lj : Submodule F2 V)
                : Submodule F2 V) = i + 1), fApprox ell F j Lj)
          / ((grSlice (i + 1) (Li1 : Submodule F2 V) ⊤).card : ℝ) := by
  classical
  have hcard : (grSlice (i + 1) (Li1 : Submodule F2 V) ⊤).card
      = gauss2 (Module.finrank F2 V - i) (i + 1 - i) := by
    rw [card_grSlice_top (i + 1) _ (by rw [Li1.2]; omega), Li1.2]
  have hNne : (grSlice (i + 1) (Li1 : Submodule F2 V) ⊤).card ≠ 0 := by
    rw [hcard]
    have h := gauss2_pos (k := Module.finrank F2 V - i) (i := i + 1 - i) (by omega)
    omega
  -- Definition 2.23 at `i + 1`, with the inner sums split at `L_j ⊆ L_i`.
  have hexp : ∀ Li ∈ grSlice (i + 1) (Li1 : Submodule F2 V) ⊤,
      fApprox ell F (i + 1) Li
      = zoomIn ell (Li : Submodule F2 V) F
        - (∑ j ∈ Finset.range (i + 1), ∑ Lj ∈ subVertices j Li1, fApprox ell F j Lj)
        - ∑ j ∈ Finset.range (i + 1),
            ∑ Lj ∈ (subVertices j Li).filter
              (fun Lj : GrVertex j V =>
                ¬ ((Lj : Submodule F2 V) ≤ (Li1 : Submodule F2 V))),
              fApprox ell F j Lj := by
    intro Li hLi
    have hle : (Li1 : Submodule F2 V) ≤ (Li : Submodule F2 V) := (mem_grSlice.mp hLi).1
    rw [fApprox]
    show zoomIn ell (Li : Submodule F2 V) F
        - ∑ j ∈ (Finset.range (i + 1)).attach,
            ∑ Lj ∈ subVertices (j : ℕ) Li, fApprox ell F (j : ℕ) Lj
      = _
    rw [Finset.sum_attach (Finset.range (i + 1))
      (fun j => ∑ Lj ∈ subVertices j Li, fApprox ell F j Lj)]
    have hsplit : ∀ j : ℕ, ∑ Lj ∈ subVertices j Li, fApprox ell F j Lj
        = (∑ Lj ∈ subVertices j Li1, fApprox ell F j Lj)
          + ∑ Lj ∈ (subVertices j Li).filter
              (fun Lj : GrVertex j V =>
                ¬ ((Lj : Submodule F2 V) ≤ (Li1 : Submodule F2 V))),
              fApprox ell F j Lj := by
      intro j
      rw [← subVertices_filter_le (j := j) hle,
        Finset.sum_filter_add_sum_filter_not (subVertices j Li)]
    rw [Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_add_distrib]
    ring
  -- The numerator.
  have hnum : ∑ Li ∈ grSlice (i + 1) (Li1 : Submodule F2 V) ⊤, fApprox ell F (i + 1) Li
      = - ∑ j ∈ Finset.range (i + 1),
            ∑ Lj ∈ Finset.univ.filter (fun Lj : GrVertex j V =>
              Module.finrank F2 ((Li1 : Submodule F2 V) ⊔ (Lj : Submodule F2 V)
                : Submodule F2 V) = i + 1), fApprox ell F j Lj := by
    rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    -- Claim 2.7 turns the first sum into `N · μ_{L_i,in}(F)`.
    have h27 := claim27 (V := V) (ell := ell) (i + 1) (Li1 : Submodule F2 V) F
      (by rw [Li1.2]; omega) hil
    rw [Probability.avgOn, dite_eq_right hNne, div_eq_iff (Nat.cast_ne_zero.mpr hNne)] at h27
    rw [h27, Finset.sum_const, nsmul_eq_mul,
      sum_fApprox_subVertices (V := V) (ell := ell) F Li1]
    -- The `L_j ⊄ L_i` part collapses.
    have hcollapse : ∑ Li ∈ grSlice (i + 1) (Li1 : Submodule F2 V) ⊤,
        ∑ j ∈ Finset.range (i + 1),
          ∑ Lj ∈ (subVertices j Li).filter
            (fun Lj : GrVertex j V =>
              ¬ ((Lj : Submodule F2 V) ≤ (Li1 : Submodule F2 V))),
            fApprox ell F j Lj
        = ∑ j ∈ Finset.range (i + 1),
            ∑ Lj ∈ Finset.univ.filter (fun Lj : GrVertex j V =>
              Module.finrank F2 ((Li1 : Submodule F2 V) ⊔ (Lj : Submodule F2 V)
                : Submodule F2 V) = i + 1), fApprox ell F j Lj := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ =>
        sum_grSlice_sum_subVertices_notLe (V := V) Li1 (fApprox ell F j)
    rw [hcollapse]
    ring
  rw [zoomIn, zoomAvg, Probability.avgOn, dite_eq_right hNne, hnum]

/-! ## Lemma A.2's estimate: grouping by `R = L_j ∩ L_i`

For `L_j` with `dim(L_i + L_j) = i+1` the intersection `L_j ∩ L_i` has dimension `j-1`, and
`L_j` is determined to lie in the family
`A_R = {L_j ⊇ R : L_j ∩ L_i ⊆ R}` for that one `R`.  Those are exactly the families
`abs_avgOn_meet_sub_zoomIn_le` compares with `μ_{R,in}`, and `μ_{R,in}(f_{≈j})` is what the
inductive hypothesis bounds.
-/

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The fibre count.**  A `j`-space `L_j` meets `L_i` in a `(j-1)`-space — equivalently
`dim(L_i + L_j) = i+1` — for exactly one `R ⊆ L_i`, namely `L_j ∩ L_i`. -/
theorem card_subVertices_inter {i j : ℕ} (hj : 1 ≤ j) (Li1 : GrVertex i V)
    (Lj : GrVertex j V) :
    ((subVertices (j - 1) Li1).filter (fun R : GrVertex (j - 1) V =>
        (R : Submodule F2 V) ≤ (Lj : Submodule F2 V)
          ∧ (Lj : Submodule F2 V) ⊓ (Li1 : Submodule F2 V) ≤ (R : Submodule F2 V))).card
      = if Module.finrank F2 ((Li1 : Submodule F2 V) ⊔ (Lj : Submodule F2 V)
            : Submodule F2 V) = i + 1
          then 1 else 0 := by
  classical
  -- `dim(L_i + L_j) + dim(L_i ∩ L_j) = i + j`.
  have hmod : Module.finrank F2
        ((Li1 : Submodule F2 V) ⊔ (Lj : Submodule F2 V) : Submodule F2 V)
      + Module.finrank F2
        ((Lj : Submodule F2 V) ⊓ (Li1 : Submodule F2 V) : Submodule F2 V) = i + j := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq
      (Li1 : Submodule F2 V) (Lj : Submodule F2 V)
    rw [Li1.2, Lj.2, inf_comm] at h
    exact h
  -- Anything in the filter *is* `L_j ∩ L_i`.
  have huniq : ∀ R ∈ (subVertices (j - 1) Li1).filter (fun R : GrVertex (j - 1) V =>
      (R : Submodule F2 V) ≤ (Lj : Submodule F2 V)
        ∧ (Lj : Submodule F2 V) ⊓ (Li1 : Submodule F2 V) ≤ (R : Submodule F2 V)),
      (R : Submodule F2 V) = (Lj : Submodule F2 V) ⊓ (Li1 : Submodule F2 V) := by
    intro R hR
    rw [Finset.mem_filter, mem_subVertices] at hR
    exact le_antisymm (le_inf hR.2.1 hR.1) hR.2.2
  by_cases hdim : Module.finrank F2
      ((Li1 : Submodule F2 V) ⊔ (Lj : Submodule F2 V) : Submodule F2 V) = i + 1
  · rw [ite_eq_left hdim]
    have hR : Module.finrank F2
        ((Lj : Submodule F2 V) ⊓ (Li1 : Submodule F2 V) : Submodule F2 V) = j - 1 := by
      omega
    refine Finset.card_eq_one.mpr
      ⟨⟨(Lj : Submodule F2 V) ⊓ (Li1 : Submodule F2 V), hR⟩,
        Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨mem_subVertices.mpr inf_le_right, inf_le_left, le_rfl⟩
    · exact fun R hRmem => Subtype.ext (huniq R hRmem)
  · rw [ite_eq_right hdim, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro R hR
    have hRval := huniq R hR
    have : Module.finrank F2
        ((Lj : Submodule F2 V) ⊓ (Li1 : Submodule F2 V) : Submodule F2 V) = j - 1 := by
      rw [← hRval]
      exact R.2
    exact hdim (by omega)

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The grouping.**  The collapsed sum of `zoomIn_fApprox_eq` splits over the `(j-1)`-spaces
`R ⊆ L_i`, each fibre being the family `A_R` of `j`-spaces above `R` meeting `L_i` only in
`R`. -/
theorem sum_filter_finrank_sup_eq {i j : ℕ} (hj : 1 ≤ j) (Li1 : GrVertex i V)
    (h : GrVertex j V → ℝ) :
    ∑ Lj ∈ Finset.univ.filter (fun Lj : GrVertex j V =>
        Module.finrank F2 ((Li1 : Submodule F2 V) ⊔ (Lj : Submodule F2 V)
          : Submodule F2 V) = i + 1), h Lj
      = ∑ R ∈ subVertices (j - 1) Li1,
          ∑ Lj ∈ (grSlice j (R : Submodule F2 V) ⊤).filter
            (fun Lj : GrVertex j V =>
              (Lj : Submodule F2 V) ⊓ (Li1 : Submodule F2 V) ≤ (R : Submodule F2 V)),
            h Lj := by
  classical
  have hinner : ∀ R : GrVertex (j - 1) V,
      ∑ Lj ∈ (grSlice j (R : Submodule F2 V) ⊤).filter
        (fun Lj : GrVertex j V =>
          (Lj : Submodule F2 V) ⊓ (Li1 : Submodule F2 V) ≤ (R : Submodule F2 V)), h Lj
      = ∑ Lj : GrVertex j V,
          (if (R : Submodule F2 V) ≤ (Lj : Submodule F2 V)
              ∧ (Lj : Submodule F2 V) ⊓ (Li1 : Submodule F2 V) ≤ (R : Submodule F2 V)
            then h Lj else 0) := by
    intro R
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext Lj
    simp only [Finset.mem_filter, mem_grSlice, Finset.mem_univ, true_and, le_top, and_true]
  rw [Finset.sum_congr rfl fun R _ => hinner R, Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun Lj _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, card_subVertices_inter hj Li1 Lj, nsmul_eq_mul]
  split_ifs with hd <;> simp

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The fibre bound.**  On the fibre `A_R = {L_j ⊇ R : L_j ∩ L_i ⊆ R}` the sum of `h` is
`|A_R|` times an average that is `2^{i+3-(k-j+1)}‖h‖_∞`-close to `μ_{R,in}(h)`. -/
theorem abs_sum_fibre_le {i j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ Module.finrank F2 V)
    (Li1 : GrVertex i V) (R : GrVertex (j - 1) V)
    (h : GrVertex j V → ℝ) {Mh xi : ℝ} (hMh0 : 0 ≤ Mh) (hMh : ∀ Lj, |h Lj| ≤ Mh)
    (hxi : |zoomIn j (R : Submodule F2 V) h| ≤ xi) :
    |∑ Lj ∈ (grSlice j (R : Submodule F2 V) ⊤).filter
        (fun Lj : GrVertex j V =>
          (Lj : Submodule F2 V) ⊓ (Li1 : Submodule F2 V) ≤ (R : Submodule F2 V)), h Lj|
      ≤ ((grSlice j (R : Submodule F2 V) ⊤).card : ℝ)
        * (xi + (2 : ℝ) ^ (i + 3)
            / (2 : ℝ) ^ (Module.finrank F2 V - (j - 1)) * Mh) := by
  classical
  have hxi0 : 0 ≤ xi := le_trans (abs_nonneg _) hxi
  have hterm0 : 0 ≤ xi + (2 : ℝ) ^ (i + 3)
      / (2 : ℝ) ^ (Module.finrank F2 V - (j - 1)) * Mh := by positivity
  rcases Finset.eq_empty_or_nonempty ((grSlice j (R : Submodule F2 V) ⊤).filter
      (fun Lj : GrVertex j V =>
        (Lj : Submodule F2 V) ⊓ (Li1 : Submodule F2 V) ≤ (R : Submodule F2 V))) with hA | hA
  · rw [hA, Finset.sum_empty, abs_zero]
    positivity
  · have hane : ((grSlice j (R : Submodule F2 V) ⊤).filter
        (fun Lj : GrVertex j V =>
          (Lj : Submodule F2 V) ⊓ (Li1 : Submodule F2 V) ≤ (R : Submodule F2 V))).card ≠ 0 :=
      Finset.card_ne_zero.mpr hA
    have hsum : ∑ Lj ∈ (grSlice j (R : Submodule F2 V) ⊤).filter
        (fun Lj : GrVertex j V =>
          (Lj : Submodule F2 V) ⊓ (Li1 : Submodule F2 V) ≤ (R : Submodule F2 V)), h Lj
        = (((grSlice j (R : Submodule F2 V) ⊤).filter
            (fun Lj : GrVertex j V =>
              (Lj : Submodule F2 V) ⊓ (Li1 : Submodule F2 V)
                ≤ (R : Submodule F2 V))).card : ℝ)
          * Probability.avgOn ((grSlice j (R : Submodule F2 V) ⊤).filter
              (fun Lj : GrVertex j V =>
                (Lj : Submodule F2 V) ⊓ (Li1 : Submodule F2 V) ≤ (R : Submodule F2 V))) h := by
      rw [Probability.avgOn, dite_eq_right hane]
      field_simp
    -- The total-variation comparison, with `[ℓ] X = L_i` of dimension `i`.
    have htv := abs_avgOn_meet_sub_zoomIn_le (V := V) (J := j) (r := j - 1)
      (R : Submodule F2 V) (Li1 : Submodule F2 V) R.2 (by omega) hjk hA h hMh
    have hEq : 2 * ((2 : ℝ) ^ Module.finrank F2 (Li1 : Submodule F2 V)
          * ((2 : ℝ) ^ (j - (j - 1) + 1)
              / (2 : ℝ) ^ (Module.finrank F2 V - (j - 1)))) * Mh
        = (2 : ℝ) ^ (i + 3) / (2 : ℝ) ^ (Module.finrank F2 V - (j - 1)) * Mh := by
      rw [Li1.2, show j - (j - 1) + 1 = 2 from by omega,
        show i + 3 = i + 1 + 2 from by omega, pow_add, pow_add]
      ring
    rw [hEq] at htv
    have havg : |Probability.avgOn ((grSlice j (R : Submodule F2 V) ⊤).filter
        (fun Lj : GrVertex j V =>
          (Lj : Submodule F2 V) ⊓ (Li1 : Submodule F2 V) ≤ (R : Submodule F2 V))) h|
        ≤ xi + (2 : ℝ) ^ (i + 3)
            / (2 : ℝ) ^ (Module.finrank F2 V - (j - 1)) * Mh := by
      have := abs_sub_abs_le_abs_sub
        (Probability.avgOn ((grSlice j (R : Submodule F2 V) ⊤).filter
          (fun Lj : GrVertex j V =>
            (Lj : Submodule F2 V) ⊓ (Li1 : Submodule F2 V) ≤ (R : Submodule F2 V))) h)
        (zoomIn j (R : Submodule F2 V) h)
      linarith
    have hcardle : (((grSlice j (R : Submodule F2 V) ⊤).filter
        (fun Lj : GrVertex j V =>
          (Lj : Submodule F2 V) ⊓ (Li1 : Submodule F2 V) ≤ (R : Submodule F2 V))).card : ℝ)
        ≤ ((grSlice j (R : Submodule F2 V) ⊤).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    rw [hsum, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (((grSlice j
      (R : Submodule F2 V) ⊤).filter (fun Lj : GrVertex j V =>
        (Lj : Submodule F2 V) ⊓ (Li1 : Submodule F2 V) ≤ (R : Submodule F2 V))).card : ℝ))]
    exact mul_le_mul hcardle havg (abs_nonneg _) (by positivity)

omit [DecidableEq V] in
/-- `#{L_j ⊇ R} = 2^{k-j+1} - 1 ≤ 2^k / 2^{j-1}` for `R` of dimension `j-1`. -/
theorem card_grSlice_top_le {j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ Module.finrank F2 V)
    (R : GrVertex (j - 1) V) :
    ((grSlice j (R : Submodule F2 V) ⊤).card : ℝ)
      ≤ (2 : ℝ) ^ (Module.finrank F2 V) / (2 : ℝ) ^ (j - 1) := by
  rw [card_grSlice_top j _ (by rw [R.2]; omega), R.2,
    show j - (j - 1) = 1 from by omega, gauss2_one_real,
    le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j - 1)), sub_mul, one_mul,
    ← pow_add, show Module.finrank F2 V - (j - 1) + (j - 1) = Module.finrank F2 V from by omega]
  linarith [pow_pos (by norm_num : (0 : ℝ) < 2) (j - 1)]

omit [DecidableEq V] in
/-- `#{L_{i+1} ⊇ L_i} = 2^{k-i} - 1 ≥ 2^k / 2^{i+1}`. -/
theorem two_pow_div_le_card_grSlice {i : ℕ} (hik : i + 1 ≤ Module.finrank F2 V)
    (Li : GrVertex i V) :
    (2 : ℝ) ^ (Module.finrank F2 V) / (2 : ℝ) ^ (i + 1)
      ≤ ((grSlice (i + 1) (Li : Submodule F2 V) ⊤).card : ℝ) := by
  have h2 : (2 : ℝ) ^ (Module.finrank F2 V - i) * (2 : ℝ) ^ i
      = (2 : ℝ) ^ (Module.finrank F2 V) := by
    rw [← pow_add]
    congr 1
    omega
  have hle : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ (Module.finrank F2 V) :=
    pow_le_pow_right₀ (by norm_num) hik
  rw [card_grSlice_top (i + 1) _ (by rw [Li.2]; omega), Li.2,
    show i + 1 - i = 1 from by omega, gauss2_one_real,
    div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (i + 1)),
    show (2 : ℝ) ^ (i + 1) = 2 * (2 : ℝ) ^ i from by ring]
  have hexp : ((2 : ℝ) ^ (Module.finrank F2 V - i) - 1) * (2 * (2 : ℝ) ^ i)
      = 2 * (2 : ℝ) ^ (Module.finrank F2 V) - 2 * (2 : ℝ) ^ i := by
    linear_combination 2 * h2
  rw [show (2 : ℝ) ^ (i + 1) = 2 * (2 : ℝ) ^ i from by ring] at hle
  rw [hexp]
  linarith

/-- The exponent bookkeeping closing Lemma A.2's induction:
`3i + 7 + i² + 10i⁴ ≤ 10(i+1)⁴`. -/
theorem lemmaA2_exponent (i : ℕ) : 3 * i + 7 + i ^ 2 + 10 * i ^ 4 ≤ 10 * (i + 1) ^ 4 := by
  have h : (i + 1) ^ 4 = i ^ 4 + 4 * i ^ 3 + 6 * i ^ 2 + 4 * i + 1 := by ring
  rw [h]
  nlinarith [Nat.zero_le (i ^ 3), Nat.zero_le (i ^ 2), Nat.zero_le i]

/-- `i + 3 + i³ ≤ 10i⁴ + i + 4`: the fibre's transfer error never dominates the inductive
bound. -/
theorem lemmaA2_exponent' (i : ℕ) : i + 3 + i ^ 3 ≤ 10 * i ^ 4 + i + 4 := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · norm_num
  · have h34 : i ^ 3 ≤ i ^ 4 := Nat.pow_le_pow_right h (by omega)
    omega

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **TR17-094 Lemma A.2, with the constant the induction needs.**

The paper states `2^{10ℓ⁴-k}`, but the induction only closes with an `i`-based constant: the
`j`-terms of `zoomIn_fApprox_eq` are amplified by `[i, j-1]·(2^{k-j+1}/2^{k-i})`, which is
larger than `1`, so `ξ_i` must be allowed to grow with `i`.  `10i⁴` is enough:
`10(i+1)⁴ - 10i⁴ ≥ 40i³` swallows the accumulated `i² + 3i + 7` (`lemmaA2_exponent`). -/
theorem lemmaA2_strong (hk : ell + 1 ≤ Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ L, |F L| ≤ M) :
    ∀ i : ℕ, i + 1 ≤ ell → ∀ Li : GrVertex i V,
      |zoomIn (i + 1) (Li : Submodule F2 V) (fApprox ell F (i + 1))|
        ≤ (2 : ℝ) ^ (10 * (i + 1) ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V) * M := by
  classical
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hil Li
    have hik : i + 1 ≤ Module.finrank F2 V := by omega
    -- Each `j`-term of the identity is at most `Bnd`.
    have hterm : ∀ j ∈ Finset.range (i + 1),
        |∑ Lj ∈ Finset.univ.filter (fun Lj : GrVertex j V =>
            Module.finrank F2 ((Li : Submodule F2 V) ⊔ (Lj : Submodule F2 V)
              : Submodule F2 V) = i + 1), fApprox ell F j Lj|
          ≤ (2 : ℝ) ^ (i ^ 2)
            * ((2 : ℝ) ^ (10 * i ^ 4) + (2 : ℝ) ^ (i + 3 + i ^ 3)) * M := by
      intro j hj
      rw [Finset.mem_range] at hj
      rcases Nat.eq_zero_or_pos j with rfl | hj1
      · -- `L_0 = ⊥` never sticks out of `L_i`.
        have hempty : (Finset.univ.filter (fun Lj : GrVertex 0 V =>
            Module.finrank F2 ((Li : Submodule F2 V) ⊔ (Lj : Submodule F2 V)
              : Submodule F2 V) = i + 1)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro L0 hL0
          rw [Finset.mem_filter,
            show (L0 : Submodule F2 V) = ⊥ from Submodule.finrank_eq_zero.mp L0.2,
            sup_bot_eq, Li.2] at hL0
          omega
        rw [hempty, Finset.sum_empty, abs_zero]
        positivity
      · -- The fibre bound, summed over the `[i, j-1]` fibres.
        rw [sum_filter_finrank_sup_eq hj1 Li (fApprox ell F j)]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        have hpk : (2 : ℝ) ^ (Module.finrank F2 V - (j - 1)) * (2 : ℝ) ^ (j - 1)
            = (2 : ℝ) ^ (Module.finrank F2 V) := by
          rw [← pow_add]
          congr 1
          omega
        have hfib : ∀ R ∈ subVertices (j - 1) Li,
            |∑ Lj ∈ (grSlice j (R : Submodule F2 V) ⊤).filter
                (fun Lj : GrVertex j V =>
                  (Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V) ≤ (R : Submodule F2 V)),
                fApprox ell F j Lj|
              ≤ ((2 : ℝ) ^ (10 * j ^ 4) + (2 : ℝ) ^ (i + 3 + j ^ 3)) * M := by
          intro R _
          have hxi : |zoomIn j (R : Submodule F2 V) (fApprox ell F j)|
              ≤ (2 : ℝ) ^ (10 * j ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V) * M := by
            have hIH := ih (j - 1) (by omega) (by omega) R
            rw [show j - 1 + 1 = j from by omega] at hIH
            exact hIH
          have hraw := abs_sum_fibre_le (V := V) (i := i) (j := j) hj1 (by omega) Li R
            (fApprox ell F j) (by positivity) (claimA1 F M hM0 hM j) hxi
          refine le_trans hraw ?_
          have hfac0 : (0 : ℝ) ≤ (2 : ℝ) ^ (10 * j ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V) * M
              + (2 : ℝ) ^ (i + 3) / (2 : ℝ) ^ (Module.finrank F2 V - (j - 1))
                  * ((2 : ℝ) ^ (j ^ 3) * M) := by positivity
          refine le_trans (mul_le_mul_of_nonneg_right
            (card_grSlice_top_le (V := V) hj1 (by omega) R) hfac0) ?_
          have hA : (2 : ℝ) ^ (Module.finrank F2 V) / (2 : ℝ) ^ (j - 1)
                * ((2 : ℝ) ^ (10 * j ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V) * M)
              = (2 : ℝ) ^ (10 * j ^ 4) * M / (2 : ℝ) ^ (j - 1) := by
            field_simp
          have hB : (2 : ℝ) ^ (Module.finrank F2 V) / (2 : ℝ) ^ (j - 1)
                * ((2 : ℝ) ^ (i + 3) / (2 : ℝ) ^ (Module.finrank F2 V - (j - 1))
                    * ((2 : ℝ) ^ (j ^ 3) * M))
              = (2 : ℝ) ^ (i + 3 + j ^ 3) * M := by
            rw [← hpk, pow_add]
            field_simp
            ring
          have hone : (1 : ℝ) ≤ (2 : ℝ) ^ (j - 1) := one_le_pow₀ (by norm_num)
          have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (10 * j ^ 4) * M := by positivity
          have hdiv : (2 : ℝ) ^ (10 * j ^ 4) * M / (2 : ℝ) ^ (j - 1)
              ≤ (2 : ℝ) ^ (10 * j ^ 4) * M := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith
          rw [mul_add, hA, hB]
          nlinarith
        refine le_trans (Finset.sum_le_sum hfib) ?_
        rw [Finset.sum_const, card_subVertices, nsmul_eq_mul]
        have hcnt : ((gauss2 i (j - 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (i ^ 2) := by
          have h := gauss2_le_two_pow i (j - 1)
          have h2 : (2 : ℕ) ^ (i * (i - (j - 1))) ≤ 2 ^ (i ^ 2) :=
            Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.sub_le i (j - 1)])
          have : (gauss2 i (j - 1) : ℕ) ≤ 2 ^ (i ^ 2) := le_trans h h2
          exact_mod_cast this
        have hmono : ((2 : ℝ) ^ (10 * j ^ 4) + (2 : ℝ) ^ (i + 3 + j ^ 3)) * M
            ≤ ((2 : ℝ) ^ (10 * i ^ 4) + (2 : ℝ) ^ (i + 3 + i ^ 3)) * M := by
          have hji : j ≤ i := by omega
          have h1 : (2 : ℝ) ^ (10 * j ^ 4) ≤ (2 : ℝ) ^ (10 * i ^ 4) :=
            pow_le_pow_right₀ (by norm_num)
              (by have := Nat.pow_le_pow_left hji 4; omega)
          have h2 : (2 : ℝ) ^ (i + 3 + j ^ 3) ≤ (2 : ℝ) ^ (i + 3 + i ^ 3) :=
            pow_le_pow_right₀ (by norm_num)
              (by have := Nat.pow_le_pow_left hji 3; omega)
          nlinarith
        have hpos : (0 : ℝ) ≤ ((2 : ℝ) ^ (10 * j ^ 4) + (2 : ℝ) ^ (i + 3 + j ^ 3)) * M := by
          positivity
        calc ((gauss2 i (j - 1) : ℕ) : ℝ)
              * (((2 : ℝ) ^ (10 * j ^ 4) + (2 : ℝ) ^ (i + 3 + j ^ 3)) * M)
            ≤ (2 : ℝ) ^ (i ^ 2)
              * (((2 : ℝ) ^ (10 * j ^ 4) + (2 : ℝ) ^ (i + 3 + j ^ 3)) * M) :=
              mul_le_mul_of_nonneg_right hcnt hpos
          _ ≤ (2 : ℝ) ^ (i ^ 2)
              * (((2 : ℝ) ^ (10 * i ^ 4) + (2 : ℝ) ^ (i + 3 + i ^ 3)) * M) :=
              mul_le_mul_of_nonneg_left hmono (by positivity)
          _ = _ := by ring
    -- Sum the `i+1` terms and divide by `#{L_{i+1} ⊇ L_i} ≥ 2^{k-i-1}`.
    have hS : |∑ j ∈ Finset.range (i + 1),
          ∑ Lj ∈ Finset.univ.filter (fun Lj : GrVertex j V =>
            Module.finrank F2 ((Li : Submodule F2 V) ⊔ (Lj : Submodule F2 V)
              : Submodule F2 V) = i + 1), fApprox ell F j Lj|
        ≤ ((i : ℝ) + 1) * ((2 : ℝ) ^ (i ^ 2)
            * ((2 : ℝ) ^ (10 * i ^ 4) + (2 : ℝ) ^ (i + 3 + i ^ 3)) * M) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      refine le_trans (Finset.sum_le_sum hterm) ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      linarith
    have hNlow := two_pow_div_le_card_grSlice (V := V) (i := i) hik Li
    have hNpos : (0 : ℝ) < ((grSlice (i + 1) (Li : Submodule F2 V) ⊤).card : ℝ) :=
      lt_of_lt_of_le (by positivity) hNlow
    have hinv : 1 / ((grSlice (i + 1) (Li : Submodule F2 V) ⊤).card : ℝ)
        ≤ (2 : ℝ) ^ (i + 1) / (2 : ℝ) ^ (Module.finrank F2 V) := by
      rw [div_le_div_iff₀ hNpos (by positivity)]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (i + 1))] at hNlow
      linarith
    rw [zoomIn_fApprox_eq (V := V) hil (by omega) F Li, abs_div, abs_neg,
      abs_of_pos hNpos, div_eq_mul_one_div]
    have hSnn : (0 : ℝ) ≤ ((i : ℝ) + 1) * ((2 : ℝ) ^ (i ^ 2)
        * ((2 : ℝ) ^ (10 * i ^ 4) + (2 : ℝ) ^ (i + 3 + i ^ 3)) * M) := by positivity
    refine le_trans (mul_le_mul hS hinv (by positivity) hSnn) ?_
    have hi1 : ((i : ℝ) + 1) ≤ (2 : ℝ) ^ (i + 1) := by
      have h := Nat.lt_two_pow_self (n := i)
      have : ((i : ℝ) + 1) ≤ ((2 ^ i : ℕ) : ℝ) := by exact_mod_cast h
      refine le_trans this ?_
      push_cast
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hsum2 : (2 : ℝ) ^ (10 * i ^ 4) + (2 : ℝ) ^ (i + 3 + i ^ 3)
        ≤ (2 : ℝ) ^ (10 * i ^ 4 + i + 5) := by
      have h1 : (2 : ℝ) ^ (10 * i ^ 4) ≤ (2 : ℝ) ^ (10 * i ^ 4 + i + 4) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (i + 3 + i ^ 3) ≤ (2 : ℝ) ^ (10 * i ^ 4 + i + 4) :=
        pow_le_pow_right₀ (by norm_num) (lemmaA2_exponent' i)
      have h3 : (2 : ℝ) ^ (10 * i ^ 4 + i + 5)
          = 2 * (2 : ℝ) ^ (10 * i ^ 4 + i + 4) := by
        rw [show 10 * i ^ 4 + i + 5 = (10 * i ^ 4 + i + 4) + 1 from by omega, pow_succ]
        ring
      linarith
    have hfinal : (2 : ℝ) ^ (i + 1) * ((2 : ℝ) ^ (i ^ 2)
          * (2 : ℝ) ^ (10 * i ^ 4 + i + 5)) * (2 : ℝ) ^ (i + 1)
        ≤ (2 : ℝ) ^ (10 * (i + 1) ^ 4) := by
      have hcollect : (2 : ℝ) ^ (i + 1) * ((2 : ℝ) ^ (i ^ 2)
            * (2 : ℝ) ^ (10 * i ^ 4 + i + 5)) * (2 : ℝ) ^ (i + 1)
          = (2 : ℝ) ^ ((i + 1) + i ^ 2 + (10 * i ^ 4 + i + 5) + (i + 1)) := by
        rw [pow_add, pow_add, pow_add]
        ring
      rw [hcollect]
      exact pow_le_pow_right₀ (by norm_num) (by have := lemmaA2_exponent i; omega)
    have hstep : ((i : ℝ) + 1) * ((2 : ℝ) ^ (i ^ 2)
          * ((2 : ℝ) ^ (10 * i ^ 4) + (2 : ℝ) ^ (i + 3 + i ^ 3))) * (2 : ℝ) ^ (i + 1)
        ≤ (2 : ℝ) ^ (10 * (i + 1) ^ 4) := by
      refine le_trans ?_ hfinal
      have hA : ((i : ℝ) + 1) * ((2 : ℝ) ^ (i ^ 2)
            * ((2 : ℝ) ^ (10 * i ^ 4) + (2 : ℝ) ^ (i + 3 + i ^ 3)))
          ≤ (2 : ℝ) ^ (i + 1) * ((2 : ℝ) ^ (i ^ 2) * (2 : ℝ) ^ (10 * i ^ 4 + i + 5)) := by
        have h1 : (2 : ℝ) ^ (i ^ 2)
            * ((2 : ℝ) ^ (10 * i ^ 4) + (2 : ℝ) ^ (i + 3 + i ^ 3))
            ≤ (2 : ℝ) ^ (i ^ 2) * (2 : ℝ) ^ (10 * i ^ 4 + i + 5) :=
          mul_le_mul_of_nonneg_left hsum2 (by positivity)
        exact mul_le_mul hi1 h1 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right hA (by positivity)
    have hkey : ((i : ℝ) + 1) * ((2 : ℝ) ^ (i ^ 2)
          * ((2 : ℝ) ^ (10 * i ^ 4) + (2 : ℝ) ^ (i + 3 + i ^ 3)) * M) * (2 : ℝ) ^ (i + 1)
        ≤ (2 : ℝ) ^ (10 * (i + 1) ^ 4) * M := by
      calc ((i : ℝ) + 1) * ((2 : ℝ) ^ (i ^ 2)
              * ((2 : ℝ) ^ (10 * i ^ 4) + (2 : ℝ) ^ (i + 3 + i ^ 3)) * M) * (2 : ℝ) ^ (i + 1)
          = (((i : ℝ) + 1) * ((2 : ℝ) ^ (i ^ 2)
              * ((2 : ℝ) ^ (10 * i ^ 4) + (2 : ℝ) ^ (i + 3 + i ^ 3)))
                * (2 : ℝ) ^ (i + 1)) * M := by ring
        _ ≤ (2 : ℝ) ^ (10 * (i + 1) ^ 4) * M := mul_le_mul_of_nonneg_right hstep hM0
    calc ((i : ℝ) + 1) * ((2 : ℝ) ^ (i ^ 2)
            * ((2 : ℝ) ^ (10 * i ^ 4) + (2 : ℝ) ^ (i + 3 + i ^ 3)) * M)
          * ((2 : ℝ) ^ (i + 1) / (2 : ℝ) ^ (Module.finrank F2 V))
        = (((i : ℝ) + 1) * ((2 : ℝ) ^ (i ^ 2)
            * ((2 : ℝ) ^ (10 * i ^ 4) + (2 : ℝ) ^ (i + 3 + i ^ 3)) * M)
              * (2 : ℝ) ^ (i + 1)) / (2 : ℝ) ^ (Module.finrank F2 V) := by ring
      _ ≤ ((2 : ℝ) ^ (10 * (i + 1) ^ 4) * M) / (2 : ℝ) ^ (Module.finrank F2 V) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          exact mul_le_mul_of_nonneg_right hkey (by positivity)
      _ = (2 : ℝ) ^ (10 * (i + 1) ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V) * M := by ring

omit [DecidableEq V] in
/-- **TR17-094 Lemma A.2**.  The zoom-ins of `f_{≈i}` on `(i-1)`-spaces are
`O(2^{10ℓ⁴ - k})`-small; this is the sense in which `F_{≈i}` is nearly orthogonal to the
lower levels.

The printed `ℓ`-based constant is `lemmaA2_strong` at `i ≤ ℓ`; the induction itself runs on
the `i`-based one. -/
theorem lemmaA2 {i : ℕ} (hi : 1 ≤ i) (hil : i ≤ ell)
    (hk : 5 * ell ^ 2 + 1 ≤ Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) (M : ℝ) (hM : ∀ L, |F L| ≤ M)
    (Li1 : GrVertex (i - 1) V) :
    |zoomIn i (Li1 : Submodule F2 V) (fApprox ell F i)|
      ≤ (2 : ℝ) ^ (10 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V) * M := by
  classical
  have hkl : ell + 1 ≤ Module.finrank F2 V := by nlinarith
  have hne : Nonempty (GrVertex ell V) := by
    rw [← Fintype.card_pos_iff, ← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
    exact gauss2_pos (by omega)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM hne.some)
  have hstr := lemmaA2_strong (V := V) (ell := ell) hkl F M hM0 hM (i - 1)
    (by omega) Li1
  rw [show i - 1 + 1 = i from by omega] at hstr
  refine le_trans hstr ?_
  have hmono : (2 : ℝ) ^ (10 * i ^ 4) ≤ (2 : ℝ) ^ (10 * ell ^ 4) :=
    pow_le_pow_right₀ (by norm_num) (by have := Nat.pow_le_pow_left hil 4; omega)
  have hkpos : (0 : ℝ) < (2 : ℝ) ^ (Module.finrank F2 V) := by positivity
  refine mul_le_mul_of_nonneg_right ?_ hM0
  exact div_le_div_of_nonneg_right hmono hkpos.le


omit [DecidableEq V] in
/-- **Lemma A.2 at every lower zoom dimension.**  `μ_{R_r,in}(f_{≈j})` is `2^{10ℓ⁴-k}`-small
for *every* `r < j`, not just `r = j-1`: by Claim 2.7 it is an average of the `r = j-1`
zoom-ins that Lemma A.2 bounds.

Lemma A.4 needs this, because zooming on an `i`-space with `i ≥ j` meets the `j`-spaces in
every dimension below `j`, not only in `j-1`. -/
theorem abs_zoomIn_fApprox_le {j r : ℕ} (hj : 1 ≤ j) (hjl : j ≤ ell) (hrj : r < j)
    (hk : 5 * ell ^ 2 + 1 ≤ Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) (M : ℝ) (hM : ∀ L, |F L| ≤ M) (Rr : GrVertex r V) :
    |zoomIn j (Rr : Submodule F2 V) (fApprox ell F j)|
      ≤ (2 : ℝ) ^ (10 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V) * M := by
  classical
  have hne : Nonempty (GrVertex ell V) := by
    rw [← Fintype.card_pos_iff, ← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
    exact gauss2_pos (by nlinarith)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM hne.some)
  have hbnd0 : (0 : ℝ) ≤ (2 : ℝ) ^ (10 * ell ^ 4)
      / (2 : ℝ) ^ (Module.finrank F2 V) * M := by positivity
  rcases Nat.lt_or_ge r (j - 1) with hlt | hge
  · -- Claim 2.7: average the `(j-1)`-zoom-ins that Lemma A.2 bounds.
    have h27 := claim27 (V := V) (ell := j) (j - 1) (Rr : Submodule F2 V)
      (fApprox ell F j) (by rw [Rr.2]; omega) (by omega)
    rw [← h27]
    refine abs_avgOn_le hbnd0 fun R' => ?_
    exact lemmaA2 (V := V) hj hjl hk F M hM R'
  · -- `r = j - 1` is Lemma A.2 itself.
    obtain rfl : r = j - 1 := by omega
    exact lemmaA2 (V := V) hj hjl hk F M hM Rr

/-- The `ℕ` bound behind Lemma A.3: `[ℓ-i+1, 1] + 1 + (i-1)·2^{6ℓ²}·2^{(i-1)²} ≤ 2^{10ℓ⁴}`.

`[ℓ-i+1, 1] ≤ 2^ℓ`, `[i-1, r] ≤ 2^{(i-1)²}`, `i - 1 ≤ 2^ℓ`, and `7ℓ² + ℓ + 1 ≤ 10ℓ⁴`. -/
theorem lemmaA3_count {ell i : ℕ} (hi : 1 ≤ i) (hil : i < ell) :
    gauss2 (ell - (i - 1)) (i - (i - 1)) + 1
        + (i - 1) * (2 ^ (6 * ell ^ 2) * 2 ^ ((i - 1) * (i - 1)))
      ≤ 2 ^ (10 * ell ^ 4) := by
  have hell : 1 ≤ ell := by omega
  have hone : i - (i - 1) = 1 := by omega
  have h1 : gauss2 (ell - (i - 1)) (i - (i - 1)) + 1 ≤ 2 ^ ell := by
    rw [hone]
    have hg := gauss2_one_add_one (ell - (i - 1))
    have hp : (2 : ℕ) ^ (ell - (i - 1)) ≤ 2 ^ ell :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h2 : (i - 1) * (2 ^ (6 * ell ^ 2) * 2 ^ ((i - 1) * (i - 1)))
      ≤ 2 ^ ell * (2 ^ (6 * ell ^ 2) * 2 ^ (ell ^ 2)) := by
    refine Nat.mul_le_mul ?_ (Nat.mul_le_mul_left _ ?_)
    · calc i - 1 ≤ ell := by omega
        _ ≤ 2 ^ ell := Nat.le_of_lt Nat.lt_two_pow_self
    · refine Nat.pow_le_pow_right (by norm_num) ?_
      have hle : i - 1 ≤ ell := by omega
      calc (i - 1) * (i - 1) ≤ ell * ell := Nat.mul_le_mul hle hle
        _ = ell ^ 2 := by ring
  have hcomb : 2 ^ ell * (2 ^ (6 * ell ^ 2) * 2 ^ (ell ^ 2)) = 2 ^ (ell + 7 * ell ^ 2) := by
    rw [← pow_add, ← pow_add]
    congr 1
    ring
  have hexp : ell + 7 * ell ^ 2 + 1 ≤ 10 * ell ^ 4 := by
    have e1 : ell ≤ ell ^ 2 := Nat.le_self_pow (by norm_num) ell
    have e2 : ell ^ 2 ≤ ell ^ 4 := Nat.pow_le_pow_right hell (by omega)
    have e3 : 1 ≤ ell ^ 4 := Nat.one_le_pow _ _ (by omega)
    linarith
  have h4 : 2 ^ ell + 2 ^ (ell + 7 * ell ^ 2) ≤ 2 ^ (10 * ell ^ 4) := by
    have hle1 : 2 ^ ell ≤ 2 ^ (ell + 7 * ell ^ 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hle2 : 2 * 2 ^ (ell + 7 * ell ^ 2) = 2 ^ (ell + 7 * ell ^ 2 + 1) := by
      rw [pow_succ]; ring
    calc 2 ^ ell + 2 ^ (ell + 7 * ell ^ 2) ≤ 2 * 2 ^ (ell + 7 * ell ^ 2) := by omega
      _ = 2 ^ (ell + 7 * ell ^ 2 + 1) := hle2
      _ ≤ 2 ^ (10 * ell ^ 4) := Nat.pow_le_pow_right (by norm_num) hexp
  omega

omit [DecidableEq V] in
/-- **TR17-094 Lemma A.3**.  `|E_{L ⊇ L_{i-1}}[F_{≈i}[L]]| ≤ 2^{20ℓ⁴-k}‖F‖_∞`.

Claim 2.18 at `j = i - 1` expands the zoom-in of the lift `F_{≈i} = ∑_{L_i ⊆ ·} f_{≈i}`
as `([ℓ-i+1, 1] + β_{i-1})·μ_{L_{i-1},in}(f_{≈i}) + ∑_{r<i-1} β_r ∑_{R_r ⊆ L_{i-1}}
μ_{R_r,in}(f_{≈i})`, with `|β_r| ≤ 2^{6ℓ²}` and `|β_{i-1}| ≤ 2^{7ℓ²-k} ≤ 1`.  Lemma A.2
bounds each zoom-in on an `(i-1)`-space by `ξ = 2^{10ℓ⁴-k}‖F‖_∞`, and Claim 2.7's tower
property extends that to every `R_r` with `r < i - 1`.  `lemmaA3_count` does the counting.

The bound is the printed `2^{20ℓ⁴-k}`, but the statement assumes `i < ℓ` in place
of the printed `i ≤ ℓ`: at `i = ℓ` Definition 2.24 takes its *subtractive* branch and
`F_{≈ℓ}` is not a lift at all, so Claim 2.18 does not apply.  The hypothesis `k ≥ 7ℓ² + 1`
(rather than `5ℓ² + 1`) is Claim 2.18's own. -/
theorem lemmaA3 {i : ℕ} (hi : 1 ≤ i) (hil : i < ell)
    (hk : 7 * ell ^ 2 + 1 ≤ Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ L, |F L| ≤ M)
    (Li1 : GrVertex (i - 1) V) :
    |zoomIn ell (Li1 : Submodule F2 V) (FApprox ell F i)|
      ≤ (2 : ℝ) ^ (20 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V) * M := by
  classical
  set k := Module.finrank F2 V with hkdef
  set f : GrVertex i V → ℝ := fApprox ell F i with hfdef
  set xi : ℝ := (2 : ℝ) ^ (10 * ell ^ 4) / (2 : ℝ) ^ k * M with hxidef
  have hxi0 : 0 ≤ xi := by rw [hxidef]; positivity
  -- `F_{≈i}` is the lift of `f_{≈i}`, since `i < ℓ`.
  have hFA : FApprox ell F i = levelLift i ell f := by
    rw [FApprox, ite_eq_left hil]
  -- Lemma A.2, extended to all levels `r ≤ i - 1` by Claim 2.7.
  have hA2 : ∀ Lr1 : GrVertex (i - 1) V, |zoomIn i (Lr1 : Submodule F2 V) f| ≤ xi :=
    fun Lr1 => lemmaA2 hi (le_of_lt hil) (by omega) F M hM Lr1
  have hlow : ∀ (r : ℕ), r < i - 1 → ∀ Rr : GrVertex r V,
      |zoomIn i (Rr : Submodule F2 V) f| ≤ xi := by
    intro r hr Rr
    have h27 := claim27 (V := V) (ell := i) (i - 1) (Rr : Submodule F2 V) f
      (by rw [Rr.2]; omega) (by omega)
    rw [← h27]
    exact abs_avgOn_le_of_mem hxi0 fun Q _ => hA2 Q
  -- Claim 2.18 at `j = i - 1`.
  obtain ⟨beta, hb1, hb2, hb3⟩ :=
    claim218 (V := V) (ell := ell) (i := i) (j := i - 1) (by omega) (le_of_lt hil) hk
  have hexp := hb3 f Li1
  rw [hFA, hexp]
  -- Bound the two pieces.
  have hb2' : |beta (i - 1)| ≤ 1 := by
    refine le_trans hb2 ?_
    rw [div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hgpos : (0 : ℝ) ≤ (gauss2 (ell - (i - 1)) (i - (i - 1)) : ℝ) := Nat.cast_nonneg _
  have hhead : |((gauss2 (ell - (i - 1)) (i - (i - 1)) : ℝ) + beta (i - 1))
      * zoomIn i (Li1 : Submodule F2 V) f|
      ≤ ((gauss2 (ell - (i - 1)) (i - (i - 1)) : ℝ) + 1) * xi := by
    rw [abs_mul]
    refine mul_le_mul ?_ (hA2 Li1) (abs_nonneg _) (by linarith)
    calc |(gauss2 (ell - (i - 1)) (i - (i - 1)) : ℝ) + beta (i - 1)|
        ≤ |(gauss2 (ell - (i - 1)) (i - (i - 1)) : ℝ)| + |beta (i - 1)| := abs_add_le _ _
      _ ≤ (gauss2 (ell - (i - 1)) (i - (i - 1)) : ℝ) + 1 := by
          rw [abs_of_nonneg hgpos]; linarith
  have htail : |∑ r ∈ Finset.range (i - 1), beta r *
      ∑ Rr ∈ subVertices r Li1, zoomIn i (Rr : Submodule F2 V) f|
      ≤ ((i - 1 : ℕ) : ℝ)
        * ((2 : ℝ) ^ (6 * ell ^ 2) * (2 : ℝ) ^ ((i - 1) * (i - 1))) * xi := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ r ∈ Finset.range (i - 1),
        |beta r * ∑ Rr ∈ subVertices r Li1, zoomIn i (Rr : Submodule F2 V) f|
          ≤ (2 : ℝ) ^ (6 * ell ^ 2) * (2 : ℝ) ^ ((i - 1) * (i - 1)) * xi := by
      intro r hr
      rw [Finset.mem_range] at hr
      rw [abs_mul]
      have hinner : |∑ Rr ∈ subVertices r Li1, zoomIn i (Rr : Submodule F2 V) f|
          ≤ (2 : ℝ) ^ ((i - 1) * (i - 1)) * xi := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        refine le_trans (Finset.sum_le_sum fun Rr _ => hlow r hr Rr) ?_
        rw [Finset.sum_const, card_subVertices, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hxi0
        have hc : gauss2 (i - 1) r ≤ 2 ^ ((i - 1) * (i - 1)) := by
          calc gauss2 (i - 1) r ≤ 2 ^ ((i - 1) * ((i - 1) - r)) := gauss2_le_two_pow _ _
            _ ≤ 2 ^ ((i - 1) * (i - 1)) :=
                Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
        exact_mod_cast hc
      calc |beta r| * |∑ Rr ∈ subVertices r Li1, zoomIn i (Rr : Submodule F2 V) f|
          ≤ (2 : ℝ) ^ (6 * ell ^ 2) * ((2 : ℝ) ^ ((i - 1) * (i - 1)) * xi) :=
            mul_le_mul (hb1 r hr) hinner (abs_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (6 * ell ^ 2) * (2 : ℝ) ^ ((i - 1) * (i - 1)) * xi := by ring
    refine le_trans (Finset.sum_le_sum hterm) (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hfin : ((gauss2 (ell - (i - 1)) (i - (i - 1)) : ℝ) + 1) * xi
      + ((i - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (6 * ell ^ 2) * (2 : ℝ) ^ ((i - 1) * (i - 1))) * xi
      ≤ (2 : ℝ) ^ (20 * ell ^ 4) / (2 : ℝ) ^ k * M := by
    have hcnt := lemmaA3_count (ell := ell) (i := i) hi hil
    have hcntR : (gauss2 (ell - (i - 1)) (i - (i - 1)) : ℝ) + 1
        + ((i - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (6 * ell ^ 2) * (2 : ℝ) ^ ((i - 1) * (i - 1)))
        ≤ (2 : ℝ) ^ (10 * ell ^ 4) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hcnt
      push_cast at h
      linarith
    have hxival : (2 : ℝ) ^ (10 * ell ^ 4) * xi
        = (2 : ℝ) ^ (20 * ell ^ 4) / (2 : ℝ) ^ k * M := by
      rw [hxidef, show 20 * ell ^ 4 = 10 * ell ^ 4 + 10 * ell ^ 4 from by ring, pow_add]
      ring
    calc ((gauss2 (ell - (i - 1)) (i - (i - 1)) : ℝ) + 1) * xi
          + ((i - 1 : ℕ) : ℝ)
            * ((2 : ℝ) ^ (6 * ell ^ 2) * (2 : ℝ) ^ ((i - 1) * (i - 1))) * xi
        = ((gauss2 (ell - (i - 1)) (i - (i - 1)) : ℝ) + 1
            + ((i - 1 : ℕ) : ℝ)
              * ((2 : ℝ) ^ (6 * ell ^ 2) * (2 : ℝ) ^ ((i - 1) * (i - 1)))) * xi := by ring
      _ ≤ (2 : ℝ) ^ (10 * ell ^ 4) * xi := mul_le_mul_of_nonneg_right hcntR hxi0
      _ = _ := hxival
  refine le_trans (le_trans (abs_add_le _ _) ?_) hfin
  exact add_le_add hhead htail

/-! ## Lemma A.4: zooming a level-`j` lift on an `i`-space with `i ≥ j`

The same telescoping as Lemma A.2, but the zoom goes all the way to level `ℓ`, so the
`j`-spaces meet `L_i` in every dimension `d < j`.  `zoomIn_levelLift_grouped` already sorts
them by `d`; the `d = j` group is exactly `∑_{L_j ⊆ L_i} g(L_j)` (its weight is the
normalization itself), and the groups above `j` are empty.
-/

open Boolean
omit [DecidableEq V] in
open Classical in
/-- The `d`-fibre count, indexed by the *intersection* dimension.  Each `L_j` lies over the
single `R = L_j ∩ L_i`, and only when that has dimension `d`. -/
theorem card_subVertices_inter' {i j d : ℕ} (Li : GrVertex i V) (Lj : GrVertex j V) :
    ((subVertices d Li).filter (fun R : GrVertex d V =>
        (R : Submodule F2 V) ≤ (Lj : Submodule F2 V)
          ∧ (Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V) ≤ (R : Submodule F2 V))).card
      = if Module.finrank F2 ((Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V)
            : Submodule F2 V) = d
          then 1 else 0 := by
  classical
  have huniq : ∀ R ∈ (subVertices d Li).filter (fun R : GrVertex d V =>
      (R : Submodule F2 V) ≤ (Lj : Submodule F2 V)
        ∧ (Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V) ≤ (R : Submodule F2 V)),
      (R : Submodule F2 V) = (Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V) := by
    intro R hR
    rw [Finset.mem_filter, mem_subVertices] at hR
    exact le_antisymm (le_inf hR.2.1 hR.1) hR.2.2
  by_cases hdim : Module.finrank F2 ((Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V)
      : Submodule F2 V) = d
  · rw [ite_eq_left hdim]
    refine Finset.card_eq_one.mpr
      ⟨⟨(Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V), hdim⟩,
        Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨mem_subVertices.mpr inf_le_right, inf_le_left, le_rfl⟩
    · exact fun R hRmem => Subtype.ext (huniq R hRmem)
  · rw [ite_eq_right hdim, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro R hR
    exact hdim (by rw [← huniq R hR]; exact R.2)

open Boolean
omit [DecidableEq V] in
open Classical in
/-- The `d`-group splits over the `(d)`-spaces `R ⊆ L_i`, each fibre being
`A_R = {L_j ⊇ R : L_j ∩ L_i ⊆ R}`. -/
theorem sum_filter_finrank_inf_eq {i j d : ℕ} (Li : GrVertex i V) (h : GrVertex j V → ℝ) :
    ∑ Lj ∈ Finset.univ.filter (fun Lj : GrVertex j V =>
        Module.finrank F2 ((Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V)
          : Submodule F2 V) = d), h Lj
      = ∑ R ∈ subVertices d Li,
          ∑ Lj ∈ (grSlice j (R : Submodule F2 V) ⊤).filter
            (fun Lj : GrVertex j V =>
              (Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V) ≤ (R : Submodule F2 V)),
            h Lj := by
  classical
  have hinner : ∀ R : GrVertex d V,
      ∑ Lj ∈ (grSlice j (R : Submodule F2 V) ⊤).filter
        (fun Lj : GrVertex j V =>
          (Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V) ≤ (R : Submodule F2 V)), h Lj
      = ∑ Lj : GrVertex j V,
          (if (R : Submodule F2 V) ≤ (Lj : Submodule F2 V)
              ∧ (Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V) ≤ (R : Submodule F2 V)
            then h Lj else 0) := by
    intro R
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext Lj
    simp only [Finset.mem_filter, mem_grSlice, Finset.mem_univ, true_and, le_top, and_true]
  rw [Finset.sum_congr rfl fun R _ => hinner R, Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun Lj _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, card_subVertices_inter' Li Lj, nsmul_eq_mul]
  split_ifs with hd <;> simp

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The `zoom ≥ level` identity.**  For `j ≤ i ≤ ℓ`, zooming the level-`j` lift of `g` on
an `i`-space is `∑_{L_j ⊆ L_i} g` plus the groups `d < j` weighted by `grWeight`. -/
theorem zoomIn_levelLift_sub {i j : ℕ} (hji : j ≤ i) (hil : i ≤ ell)
    (hlk : ell ≤ Module.finrank F2 V) (g : GrVertex j V → ℝ) (Li : GrVertex i V) :
    zoomIn ell (Li : Submodule F2 V) (levelLift j ell g)
        - ∑ Lj ∈ subVertices j Li, g Lj
      = (∑ d ∈ Finset.range j,
          (grWeight (Module.finrank F2 V) ell j i d : ℝ) *
            ∑ Lj ∈ Finset.univ.filter (fun Lj : GrVertex j V =>
              Module.finrank F2 ((Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V)
                : Submodule F2 V) = d), g Lj)
        / ((grSlice ell (Li : Submodule F2 V) ⊤).card : ℝ) := by
  classical
  have hD : (grSlice ell (Li : Submodule F2 V) ⊤).card
      = gauss2 (Module.finrank F2 V - i) (ell - i) := by
    rw [card_grSlice_top ell _ (by rw [Li.2]; omega), Li.2]
  have hDpos : 0 < (grSlice ell (Li : Submodule F2 V) ⊤).card := by
    rw [hD]
    exact gauss2_pos (by omega)
  have hDne : ((grSlice ell (Li : Submodule F2 V) ⊤).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  -- Split the `d`-range at `j`.
  have hrange : ∀ T : ℕ → ℝ, ∑ d ∈ Finset.range (i + 1), T d
      = ∑ d ∈ Finset.range (j + 1), T d + ∑ d ∈ Finset.Ico (j + 1) (i + 1), T d := by
    intro T
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact (Finset.sum_Ico_consecutive T (Nat.zero_le (j + 1)) (by omega)).symm
  -- Groups above `j` are empty: `dim(L_j ∩ L_i) ≤ j`.
  have htail : ∀ d, j < d → (Finset.univ.filter (fun Lj : GrVertex j V =>
      Module.finrank F2 ((Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V)
        : Submodule F2 V) = d)) = ∅ := by
    intro d hd
    rw [Finset.eq_empty_iff_forall_notMem]
    intro Lj hLj
    rw [Finset.mem_filter] at hLj
    have hmono := Submodule.finrank_mono
      (inf_le_left : (Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V) ≤ (Lj : Submodule F2 V))
    rw [hLj.2, Lj.2] at hmono
    omega
  -- The `d = j` group is `{L_j ⊆ L_i}`, with weight exactly the normalization.
  have hwj : (grWeight (Module.finrank F2 V) ell j i j : ℝ)
      = ((grSlice ell (Li : Submodule F2 V) ⊤).card : ℝ) := by
    have hnat : grWeight (Module.finrank F2 V) ell j i j
        = (grSlice ell (Li : Submodule F2 V) ⊤).card := by
      rw [hD, grWeight, ite_eq_left (by omega : j + i ≤ ell + j)]
      congr 1 <;> omega
    exact_mod_cast hnat
  have hGj : (Finset.univ.filter (fun Lj : GrVertex j V =>
      Module.finrank F2 ((Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V)
        : Submodule F2 V) = j)) = subVertices j Li := by
    ext Lj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_subVertices]
    constructor
    · intro h
      have heq : (Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V) = (Lj : Submodule F2 V) :=
        Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [h, Lj.2])
      rw [← heq]
      exact inf_le_right
    · intro h
      rw [inf_eq_left.mpr h, Lj.2]
  have hnum : ∑ d ∈ Finset.range (i + 1),
        (grWeight (Module.finrank F2 V) ell j i d : ℝ) *
          ∑ Lj ∈ Finset.univ.filter (fun Lj : GrVertex j V =>
            Module.finrank F2 ((Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V)
              : Submodule F2 V) = d), g Lj
      = (∑ d ∈ Finset.range j,
          (grWeight (Module.finrank F2 V) ell j i d : ℝ) *
            ∑ Lj ∈ Finset.univ.filter (fun Lj : GrVertex j V =>
              Module.finrank F2 ((Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V)
                : Submodule F2 V) = d), g Lj)
        + ((grSlice ell (Li : Submodule F2 V) ⊤).card : ℝ)
            * ∑ Lj ∈ subVertices j Li, g Lj := by
    rw [hrange, Finset.sum_range_succ, hwj, hGj]
    have hzero : ∑ d ∈ Finset.Ico (j + 1) (i + 1),
        (grWeight (Module.finrank F2 V) ell j i d : ℝ) *
          ∑ Lj ∈ Finset.univ.filter (fun Lj : GrVertex j V =>
            Module.finrank F2 ((Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V)
              : Submodule F2 V) = d), g Lj = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [Finset.mem_Ico] at hd
      rw [htail d (by omega), Finset.sum_empty, mul_zero]
    rw [hzero, add_zero]
  rw [zoomIn_levelLift_grouped, hnum]
  field_simp
  ring

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The fibre bound at an arbitrary intersection dimension.**  As `abs_sum_fibre_le`, but
with `R` of any dimension `d < j`; the transfer error is `2^{i+j-d+2-(k-d)} = 2^{i+j+2-k}`,
independent of `d`. -/
theorem abs_sum_fibre_le' {i j d : ℕ} (hdj : d < j) (hjk : j ≤ Module.finrank F2 V)
    (Li : GrVertex i V) (R : GrVertex d V)
    (h : GrVertex j V → ℝ) {Mh xi : ℝ} (hMh0 : 0 ≤ Mh) (hMh : ∀ Lj, |h Lj| ≤ Mh)
    (hxi : |zoomIn j (R : Submodule F2 V) h| ≤ xi) :
    |∑ Lj ∈ (grSlice j (R : Submodule F2 V) ⊤).filter
        (fun Lj : GrVertex j V =>
          (Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V) ≤ (R : Submodule F2 V)), h Lj|
      ≤ ((grSlice j (R : Submodule F2 V) ⊤).card : ℝ)
        * (xi + (2 : ℝ) ^ (i + j + 2)
            / (2 : ℝ) ^ (Module.finrank F2 V) * Mh) := by
  classical
  have hxi0 : 0 ≤ xi := le_trans (abs_nonneg _) hxi
  have hterm0 : 0 ≤ xi + (2 : ℝ) ^ (i + j + 2)
      / (2 : ℝ) ^ (Module.finrank F2 V) * Mh := by positivity
  rcases Finset.eq_empty_or_nonempty ((grSlice j (R : Submodule F2 V) ⊤).filter
      (fun Lj : GrVertex j V =>
        (Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V) ≤ (R : Submodule F2 V))) with hA | hA
  · rw [hA, Finset.sum_empty, abs_zero]
    positivity
  · have hane : ((grSlice j (R : Submodule F2 V) ⊤).filter
        (fun Lj : GrVertex j V =>
          (Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V) ≤ (R : Submodule F2 V))).card ≠ 0 :=
      Finset.card_ne_zero.mpr hA
    have hsum : ∑ Lj ∈ (grSlice j (R : Submodule F2 V) ⊤).filter
        (fun Lj : GrVertex j V =>
          (Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V) ≤ (R : Submodule F2 V)), h Lj
        = (((grSlice j (R : Submodule F2 V) ⊤).filter
            (fun Lj : GrVertex j V =>
              (Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V)
                ≤ (R : Submodule F2 V))).card : ℝ)
          * Probability.avgOn ((grSlice j (R : Submodule F2 V) ⊤).filter
              (fun Lj : GrVertex j V =>
                (Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V) ≤ (R : Submodule F2 V))) h := by
      rw [Probability.avgOn, dite_eq_right hane]
      field_simp
    have htv := abs_avgOn_meet_sub_zoomIn_le (V := V) (J := j) (r := d)
      (R : Submodule F2 V) (Li : Submodule F2 V) R.2 hdj hjk hA h hMh
    have hEq : 2 * ((2 : ℝ) ^ Module.finrank F2 (Li : Submodule F2 V)
          * ((2 : ℝ) ^ (j - d + 1)
              / (2 : ℝ) ^ (Module.finrank F2 V - d))) * Mh
        = (2 : ℝ) ^ (i + j + 2) / (2 : ℝ) ^ (Module.finrank F2 V) * Mh := by
      rw [Li.2]
      have hkd : (2 : ℝ) ^ (Module.finrank F2 V - d) * (2 : ℝ) ^ d
          = (2 : ℝ) ^ (Module.finrank F2 V) := by
        rw [← pow_add]
        congr 1
        omega
      have hnum : (2 : ℝ) ^ (i + j + 2)
          = 2 * ((2 : ℝ) ^ i * (2 : ℝ) ^ (j - d + 1) * (2 : ℝ) ^ d) := by
        rw [← pow_add, ← pow_add,
          show (2 : ℝ) * (2 : ℝ) ^ (i + (j - d + 1) + d)
            = (2 : ℝ) ^ (i + (j - d + 1) + d + 1) from by ring]
        congr 1
        omega
      rw [hnum, ← hkd]
      field_simp
    rw [hEq] at htv
    have havg : |Probability.avgOn ((grSlice j (R : Submodule F2 V) ⊤).filter
        (fun Lj : GrVertex j V =>
          (Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V) ≤ (R : Submodule F2 V))) h|
        ≤ xi + (2 : ℝ) ^ (i + j + 2)
            / (2 : ℝ) ^ (Module.finrank F2 V) * Mh := by
      have := abs_sub_abs_le_abs_sub
        (Probability.avgOn ((grSlice j (R : Submodule F2 V) ⊤).filter
          (fun Lj : GrVertex j V =>
            (Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V) ≤ (R : Submodule F2 V))) h)
        (zoomIn j (R : Submodule F2 V) h)
      linarith
    have hcardle : (((grSlice j (R : Submodule F2 V) ⊤).filter
        (fun Lj : GrVertex j V =>
          (Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V) ≤ (R : Submodule F2 V))).card : ℝ)
        ≤ ((grSlice j (R : Submodule F2 V) ⊤).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    rw [hsum, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (((grSlice j
      (R : Submodule F2 V) ⊤).filter (fun Lj : GrVertex j V =>
        (Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V) ≤ (R : Submodule F2 V))).card : ℝ))]
    exact mul_le_mul hcardle havg (abs_nonneg _) (by positivity)


open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The group bound.**  The `d`-group of `zoomIn_levelLift_sub`, weighted, is at most
`2^{2ℓ²+2ℓ}` times the normalization times the fibre estimate. -/
theorem abs_grWeight_group_le {i j d : ℕ} (hdj : d < j) (hji : j ≤ i) (hil : i ≤ ell)
    (hlk : ell ≤ Module.finrank F2 V)
    (Li : GrVertex i V) (h : GrVertex j V → ℝ) {Mh xi : ℝ} (hMh0 : 0 ≤ Mh)
    (hMh : ∀ Lj, |h Lj| ≤ Mh) (hxi0 : 0 ≤ xi)
    (hxi : ∀ R : GrVertex d V, |zoomIn j (R : Submodule F2 V) h| ≤ xi) :
    (grWeight (Module.finrank F2 V) ell j i d : ℝ)
        * |∑ Lj ∈ Finset.univ.filter (fun Lj : GrVertex j V =>
            Module.finrank F2 ((Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V)
              : Submodule F2 V) = d), h Lj|
      ≤ (2 : ℝ) ^ (2 * ell * ell + 2 * ell)
          * ((grSlice ell (Li : Submodule F2 V) ⊤).card : ℝ)
          * (xi + (2 : ℝ) ^ (i + j + 2) / (2 : ℝ) ^ (Module.finrank F2 V) * Mh) := by
  classical
  have hterm0 : (0 : ℝ) ≤ xi + (2 : ℝ) ^ (i + j + 2)
      / (2 : ℝ) ^ (Module.finrank F2 V) * Mh := by positivity
  have hD : (grSlice ell (Li : Submodule F2 V) ⊤).card
      = gauss2 (Module.finrank F2 V - i) (ell - i) := by
    rw [card_grSlice_top ell _ (by rw [Li.2]; omega), Li.2]
  -- The group, fibre by fibre.
  have hgroup : |∑ Lj ∈ Finset.univ.filter (fun Lj : GrVertex j V =>
        Module.finrank F2 ((Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V)
          : Submodule F2 V) = d), h Lj|
      ≤ (gauss2 i d : ℝ) * ((gauss2 (Module.finrank F2 V - d) (j - d) : ℝ)
          * (xi + (2 : ℝ) ^ (i + j + 2) / (2 : ℝ) ^ (Module.finrank F2 V) * Mh)) := by
    rw [sum_filter_finrank_inf_eq Li h]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hR : ∀ R ∈ subVertices d Li,
        |∑ Lj ∈ (grSlice j (R : Submodule F2 V) ⊤).filter
          (fun Lj : GrVertex j V =>
            (Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V) ≤ (R : Submodule F2 V)), h Lj|
          ≤ (gauss2 (Module.finrank F2 V - d) (j - d) : ℝ)
            * (xi + (2 : ℝ) ^ (i + j + 2) / (2 : ℝ) ^ (Module.finrank F2 V) * Mh) := by
      intro R _
      have hcard : (grSlice j (R : Submodule F2 V) ⊤).card
          = gauss2 (Module.finrank F2 V - d) (j - d) := by
        rw [card_grSlice_top j _ (by rw [R.2]; omega), R.2]
      have hfib := abs_sum_fibre_le' (V := V) hdj (by omega) Li R h hMh0 hMh (hxi R)
      rwa [hcard] at hfib
    refine le_trans (Finset.sum_le_sum hR) ?_
    rw [Finset.sum_const, card_subVertices, nsmul_eq_mul]
  by_cases ha : i + j - d ≤ ell
  · have hgw : grWeight (Module.finrank F2 V) ell j i d
        = gauss2 (Module.finrank F2 V - (i + j - d)) (ell - (i + j - d)) := by
      rw [grWeight, ite_eq_left (by omega)]
      congr 1 <;> omega
    have hw := gauss2_weight_le (k := Module.finrank F2 V) (ell := ell)
      (i := i) (j := j) (d := d) hdj hji hil hlk ha
    have hwR : (gauss2 i d : ℝ) * (gauss2 (Module.finrank F2 V - d) (j - d) : ℝ)
        * (grWeight (Module.finrank F2 V) ell j i d : ℝ)
        ≤ (2 : ℝ) ^ (2 * ell * ell + 2 * ell)
          * ((grSlice ell (Li : Submodule F2 V) ⊤).card : ℝ) := by
      rw [hgw, hD]
      exact_mod_cast hw
    calc (grWeight (Module.finrank F2 V) ell j i d : ℝ) * |_|
        ≤ (grWeight (Module.finrank F2 V) ell j i d : ℝ)
            * ((gauss2 i d : ℝ) * ((gauss2 (Module.finrank F2 V - d) (j - d) : ℝ)
              * (xi + (2 : ℝ) ^ (i + j + 2)
                  / (2 : ℝ) ^ (Module.finrank F2 V) * Mh))) :=
          mul_le_mul_of_nonneg_left hgroup (by positivity)
      _ = ((gauss2 i d : ℝ) * (gauss2 (Module.finrank F2 V - d) (j - d) : ℝ)
            * (grWeight (Module.finrank F2 V) ell j i d : ℝ))
          * (xi + (2 : ℝ) ^ (i + j + 2)
              / (2 : ℝ) ^ (Module.finrank F2 V) * Mh) := by ring
      _ ≤ ((2 : ℝ) ^ (2 * ell * ell + 2 * ell)
            * ((grSlice ell (Li : Submodule F2 V) ⊤).card : ℝ))
          * (xi + (2 : ℝ) ^ (i + j + 2)
              / (2 : ℝ) ^ (Module.finrank F2 V) * Mh) :=
          mul_le_mul_of_nonneg_right hwR hterm0
  · have hzero : grWeight (Module.finrank F2 V) ell j i d = 0 := by
      rw [grWeight, ite_eq_right (by omega)]
    rw [hzero, Nat.cast_zero, zero_mul]
    positivity


/-- The exponent bookkeeping closing Lemma A.4: `10ℓ⁴ + 2ℓ² + 4ℓ + 1 ≤ 20ℓ⁴` for `ℓ ≥ 1`. -/
theorem lemmaA4_exponent {ell : ℕ} (hell : 1 ≤ ell) :
    10 * ell ^ 4 + (2 * ell * ell + 2 * ell) + 1 + 2 * ell ≤ 20 * ell ^ 4 := by
  have h2 : ell ^ 2 ≤ ell ^ 4 := Nat.pow_le_pow_right hell (by omega)
  have h1 : ell ≤ ell ^ 4 := Nat.le_self_pow (by omega) ell
  have hsq : ell * ell = ell ^ 2 := by ring
  have hdouble : 2 * ell * ell = ell * ell + ell * ell := by ring
  have h4 : 1 ≤ ell ^ 4 := Nat.one_le_pow _ _ (by omega)
  omega

/-- `2ℓ + 2 + ℓ³ ≤ 10ℓ⁴` for `ℓ ≥ 1`: the transfer error never dominates Lemma A.2's bound. -/
theorem lemmaA4_exponent' {ell : ℕ} (hell : 1 ≤ ell) :
    2 * ell + 2 + ell ^ 3 ≤ 10 * ell ^ 4 := by
  have h3 : ell ^ 3 ≤ ell ^ 4 := Nat.pow_le_pow_right hell (by omega)
  have h1 : ell ≤ ell ^ 4 := Nat.le_self_pow (by omega) ell
  have h4 : 1 ≤ ell ^ 4 := Nat.one_le_pow _ _ (by omega)
  omega

/-- `ℓ(ℓ+1) ≤ 2^{2ℓ}`. -/
theorem lemmaA4_count (ell : ℕ) : ell * (ell + 1) ≤ 2 ^ (2 * ell) := by
  induction ell with
  | zero => norm_num
  | succ n ih =>
    have hpow : 2 ^ (2 * (n + 1)) = 4 * 2 ^ (2 * n) := by
      rw [show 2 * (n + 1) = 2 * n + 2 from by ring, pow_add]
      ring
    have hn : n ≤ 2 ^ (2 * n) := Nat.le_of_lt (Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right (by omega) (by omega)))
    have h1 : 1 ≤ 2 ^ (2 * n) := Nat.one_le_pow _ _ (by omega)
    rw [hpow]
    nlinarith [ih, hn, h1]

omit [DecidableEq V] in
/-- The orthogonality step of the proof of Theorem 2.25 in Appendix A:
`G_i = F - F_{=0} - … - F_{=i}` is orthogonal to `J_{≤i}`. -/
theorem levelResidual_orthogonal {i : ℕ} (hi : i ≤ ell) (F : GrVertex ell V → ℝ)
    (Fc : ℕ → GrVertex ell V → ℝ) (hFc : ∀ j, j ≤ ell → IsLevelComponent j F (Fc j))
    (H : GrVertex ell V → ℝ) (hH : LevelLE i H) :
    ⟪fun L => F L - ∑ j ∈ Finset.range (i + 1), Fc j L, H⟫ = 0 := by
  classical
  obtain ⟨w, hw, hwsum⟩ := exists_levelEq_sum (V := V) (ell := ell) hi H hH
  have hHeq : H = fun L => ∑ j ∈ Finset.range (i + 1), w j L := funext hwsum
  rw [hHeq, grInner_sum_right]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hji : j ≤ i := by omega
  -- `⟪F - ∑_{j'} F_{=j'}, w j⟫ = ⟪F - F_{=j}, w j⟫ - ∑_{j' ≠ j} ⟪F_{=j'}, w j⟫`.
  have hsplit : ⟪fun L => F L - ∑ j' ∈ Finset.range (i + 1), Fc j' L, w j⟫
      = ⟪fun L => F L - Fc j L, w j⟫
        - ∑ j' ∈ (Finset.range (i + 1)).erase j, ⟪Fc j', w j⟫ := by
    have hFin : ⟪fun L => F L - ∑ j' ∈ Finset.range (i + 1), Fc j' L, w j⟫
        = ⟪F, w j⟫ - ∑ j' ∈ Finset.range (i + 1), ⟪Fc j', w j⟫ := by
      rw [grInner_sub_left, grInner_sum_left]
    rw [hFin, ← Finset.sum_erase_add _ _ (Finset.mem_range.mpr (by omega) :
      j ∈ Finset.range (i + 1)), grInner_sub_left]
    ring
  rw [hsplit]
  have h1 : ⟪fun L => F L - Fc j L, w j⟫ = 0 :=
    (hFc j (by omega)).2 (w j) (hw j hji)
  have h2 : ∀ j' ∈ (Finset.range (i + 1)).erase j, ⟪Fc j', w j⟫ = 0 := by
    intro j' hj'
    rw [Finset.mem_erase, Finset.mem_range] at hj'
    exact levelEq_orthogonal hj'.1 ((hFc j' (by omega)).1) (hw j hji)
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_const_zero]
  ring

omit [DecidableEq V] in
/-- Zoom-ins are linear: `μ_{Q,in}(F - G) = μ_{Q,in}(F) - μ_{Q,in}(G)`. -/
theorem zoomIn_sub (Q : Submodule F2 V) (F G : GrVertex ell V → ℝ) :
    zoomIn ell Q (fun L => F L - G L) = zoomIn ell Q F - zoomIn ell Q G := by
  classical
  unfold zoomIn zoomAvg Probability.avgOn
  split_ifs with h
  · ring
  · rw [Finset.sum_sub_distrib, sub_div]

omit [DecidableEq V] in
/-- Zoom-ins commute with finite sums. -/
theorem zoomIn_sum {ι : Type*} (Q : Submodule F2 V) (t : Finset ι)
    (f : ι → GrVertex ell V → ℝ) :
    zoomIn ell Q (fun L => ∑ x ∈ t, f x L) = ∑ x ∈ t, zoomIn ell Q (f x) := by
  classical
  unfold zoomIn zoomAvg Probability.avgOn
  split_ifs with h
  · rw [Finset.sum_const_zero]
  · rw [Finset.sum_comm, Finset.sum_div]

omit [DecidableEq V] in
/-- The `ℕ` geometric bound behind Claim A.5's induction:
`3·∑_{j<i} 2^{2j+(j+1)ℓ²} ≤ 2^{2i+iℓ²}`. -/
theorem claimA5_geom (ell : ℕ) : ∀ i : ℕ,
    3 * ∑ j ∈ Finset.range i, 2 ^ (2 * j + (j + 1) * ell ^ 2) ≤ 2 ^ (2 * i + i * ell ^ 2) := by
  intro i
  induction i with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.mul_add]
    have hstep : 2 ^ (2 * n + n * ell ^ 2) + 3 * 2 ^ (2 * n + (n + 1) * ell ^ 2)
        ≤ 2 ^ (2 * (n + 1) + (n + 1) * ell ^ 2) := by
      have hfac : 2 ^ (2 * (n + 1) + (n + 1) * ell ^ 2)
          = 2 ^ (2 * n + n * ell ^ 2) * (4 * 2 ^ (ell ^ 2)) := by
        rw [show 2 * (n + 1) + (n + 1) * ell ^ 2 = (2 * n + n * ell ^ 2) + (2 + ell ^ 2) from by
          ring, pow_add, pow_add]
        ring
      have hfac2 : 2 ^ (2 * n + (n + 1) * ell ^ 2)
          = 2 ^ (2 * n + n * ell ^ 2) * 2 ^ (ell ^ 2) := by
        rw [← pow_add]
        congr 1
        ring
      have hone : (1 : ℕ) ≤ 2 ^ (ell ^ 2) := Nat.one_le_two_pow
      have hpos : (1 : ℕ) ≤ 2 ^ (2 * n + n * ell ^ 2) := Nat.one_le_two_pow
      rw [hfac, hfac2]
      nlinarith [hone, hpos]
    omega

omit [DecidableEq V] in
/-- **TR17-094 Claim A.5**.  `‖f_{=i}‖_∞ ≤ 2^{2i + iℓ²} ‖F‖_∞`.

Strong induction on `i`.  At `i = 0`, `F_{=0}` is the constant `μ(F)`.  For `i ≥ 1`:
`F - F_{=0} - … - F_{=i}` is orthogonal to `J_{≤i}` (`levelResidual_orthogonal`), so all its
zoom-ins on `i`-spaces vanish (`orthogonal_levelLE_iff_zoomIn_zero`), giving

`|μ_{L_i,in}(F_{=i})| ≤ ‖F‖_∞ + ∑_{j<i} ‖F_{=j}‖_∞ ≤ ‖F‖_∞ + ∑_{j<i} [ℓ j]·2^{2j+jℓ²}‖F‖_∞`.

On the other side `μ_{L_i,in}(F_{=i}) = C·f_{=i}(L_i)` with `C ≥ 1/2`
(`levelLift_self_coeff`, Claim 2.18 at `j = i`, whose hypothesis is Lemma 2.19 applied to
`F_{=i} ∈ J_{=i}`).  The geometric sum `3∑_{j<i} 2^{2j+(j+1)ℓ²} ≤ 2^{2i+iℓ²}`
(`claimA5_geom`) closes the induction.

`fc` names the coefficient functions of the level decomposition — `F_{=j} = ∑_{L_j ⊆ ·}
f_{=j}(L_j)` — which `LevelEq` guarantees exist but does not name.

Theorem 2.25 (`theorem225`) uses this bound through the level decomposition. -/
theorem claimA5 {i : ℕ} (hi : i ≤ ell) (hk : 13 * ell ^ 2 + 1 ≤ Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) (M : ℝ) (hM : ∀ L, |F L| ≤ M)
    (Fc : ℕ → GrVertex ell V → ℝ) (hFc : ∀ j, j ≤ ell → IsLevelComponent j F (Fc j))
    (fc : (j : ℕ) → GrVertex j V → ℝ)
    (hfc : ∀ j, j ≤ ell → Fc j = levelLift j ell (fc j)) (Li : GrVertex i V) :
    |fc i Li| ≤ (2 : ℝ) ^ (2 * i + i * ell ^ 2) * M := by
  classical
  have hkl : ell ≤ Module.finrank F2 V := by nlinarith
  have hne : Nonempty (GrVertex ell V) := by
    rw [← Fintype.card_pos_iff, ← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
    exact gauss2_pos hkl
  have hM0 : (0 : ℝ) ≤ M :=
    le_trans (abs_nonneg _) (hM (Classical.arbitrary (GrVertex ell V)))
  -- `‖F_{=j}‖_∞ ≤ [ℓ j]·‖f_{=j}‖_∞ ≤ 2^{ℓ²}·‖f_{=j}‖_∞`.
  have hlift : ∀ (j : ℕ), j ≤ ell → ∀ (b : ℝ), 0 ≤ b →
      (∀ Lj : GrVertex j V, |fc j Lj| ≤ b) →
      ∀ L : GrVertex ell V, |Fc j L| ≤ (2 : ℝ) ^ (ell ^ 2) * b := by
    intro j hj b hb hbound L
    rw [hfc j hj, levelLift]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum fun Lj _ => hbound Lj) ?_
    rw [Finset.sum_const, card_subVertices, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hb
    have hg : gauss2 ell j ≤ 2 ^ (ell ^ 2) := by
      refine le_trans (gauss2_le_two_pow_tight ell j) (Nat.pow_le_pow_right (by norm_num) ?_)
      rcases Nat.eq_zero_or_pos j with rfl | hjp
      · simp
      · have h1 : j * (ell - j) + j = j * (ell - j + 1) := by ring
        have h2 : j * (ell - j + 1) ≤ ell * ell := Nat.mul_le_mul hj (by omega)
        have h3 : ell * ell = ell ^ 2 := by ring
        omega
    exact_mod_cast hg
  have key : ∀ i : ℕ, i ≤ ell → ∀ Li : GrVertex i V,
      |fc i Li| ≤ (2 : ℝ) ^ (2 * i + i * ell ^ 2) * M := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi Li
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · -- `F_{=0}` is the constant `μ(F)`.
        obtain ⟨w, -, huniq⟩ := exists_levelComponent (V := V) (ell := ell) 0 F
        have h0 : Fc 0 = fun _ : GrVertex ell V => grMu F := by
          rw [huniq (Fc 0) (hFc 0 (Nat.zero_le _)), huniq _ (isLevelComponent_zero F)]
        have hval : fc 0 Li = grMu F := by
          have h' := congrFun (hfc 0 (Nat.zero_le _))
            (Classical.arbitrary (GrVertex ell V))
          rw [h0] at h'
          rw [levelLift, subVertices_zero, Finset.sum_singleton] at h'
          have h : grMu F = fc 0 botVertex := h'
          rw [eq_botVertex Li]
          exact h.symm
        rw [hval, show 2 * 0 + 0 * ell ^ 2 = 0 from by ring, pow_zero, one_mul, grMu]
        exact abs_avg_le hM0 hM
      · -- `i ≥ 1`.
        have hell : 1 ≤ ell := by omega
        -- Lemma 2.19 gives the hypothesis of Claim 2.18 at `j = i`.
        have hvan : ∀ r, r < i → ∀ Rr : GrVertex r V,
            zoomIn i (Rr : Submodule F2 V) (fc i) = 0 := by
          have hLE : LevelEq i (levelLift i ell (fc i)) := by
            rw [← hfc i hi]
            exact (hFc i hi).1
          exact (lemma219 hi (by omega) (fc i)).mp hLE
        obtain ⟨C, hC, hCid⟩ := levelLift_self_coeff (V := V) (ell := ell) hi hk
        have hCval : zoomIn ell (Li : Submodule F2 V) (Fc i) = C * fc i Li := by
          rw [hfc i hi]
          exact hCid (fc i) hvan Li
        -- The residual is orthogonal to `J_{≤i}`, so its zoom-ins vanish.
        have hres : zoomIn ell (Li : Submodule F2 V)
            (fun L => F L - ∑ j ∈ Finset.range (i + 1), Fc j L) = 0 :=
          (orthogonal_levelLE_iff_zoomIn_zero (V := V) (ell := ell) _ hi hkl).mp
            (fun G hG => levelResidual_orthogonal hi F Fc hFc G hG) Li
        have hlin : zoomIn ell (Li : Submodule F2 V) (Fc i)
            = zoomIn ell (Li : Submodule F2 V) F
              - ∑ j ∈ Finset.range i, zoomIn ell (Li : Submodule F2 V) (Fc j) := by
          rw [zoomIn_sub, zoomIn_sum, Finset.sum_range_succ] at hres
          linarith [hres]
        -- Bound each piece.
        have hF : |zoomIn ell (Li : Submodule F2 V) F| ≤ M :=
          abs_zoomIn_le hM0 hM
        have hterms : ∀ j ∈ Finset.range i,
            |zoomIn ell (Li : Submodule F2 V) (Fc j)|
              ≤ (2 : ℝ) ^ (2 * j + (j + 1) * ell ^ 2) * M := by
          intro j hj
          rw [Finset.mem_range] at hj
          have hb := ih j hj (by omega)
          have hbnd := hlift j (by omega) ((2 : ℝ) ^ (2 * j + j * ell ^ 2) * M)
            (by positivity) hb
          refine le_trans (abs_zoomIn_le (by positivity) hbnd) (le_of_eq ?_)
          rw [← mul_assoc, ← pow_add]
          congr 2
          ring
        have hsum : |∑ j ∈ Finset.range i, zoomIn ell (Li : Submodule F2 V) (Fc j)|
            ≤ (∑ j ∈ Finset.range i, (2 : ℝ) ^ (2 * j + (j + 1) * ell ^ 2)) * M := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          refine le_trans (Finset.sum_le_sum hterms) (le_of_eq ?_)
          rw [Finset.sum_mul]
        have habs : |C * fc i Li|
            ≤ M + (∑ j ∈ Finset.range i, (2 : ℝ) ^ (2 * j + (j + 1) * ell ^ 2)) * M := by
          rw [← hCval, hlin]
          exact le_trans (abs_sub _ _) (add_le_add hF hsum)
        have hgeom : 3 * (∑ j ∈ Finset.range i, (2 : ℝ) ^ (2 * j + (j + 1) * ell ^ 2))
            ≤ (2 : ℝ) ^ (2 * i + i * ell ^ 2) := by
          have h := (Nat.cast_le (α := ℝ)).mpr (claimA5_geom ell i)
          push_cast at h
          exact h
        have hbig : (6 : ℝ) ≤ (2 : ℝ) ^ (2 * i + i * ell ^ 2) := by
          have hexp : 3 ≤ 2 * i + i * ell ^ 2 := by
            have h1 : 1 ≤ ell ^ 2 := Nat.one_le_pow _ _ (by omega)
            nlinarith [hipos, h1]
          calc (6 : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ) := by norm_num
            _ ≤ (2 : ℝ) ^ (2 * i + i * ell ^ 2) :=
                pow_le_pow_right₀ (by norm_num) hexp
        have habs' : C * |fc i Li| ≤ M + (∑ j ∈ Finset.range i,
            (2 : ℝ) ^ (2 * j + (j + 1) * ell ^ 2)) * M := by
          rw [← abs_of_nonneg (by linarith : (0 : ℝ) ≤ C), ← abs_mul]
          exact habs
        have hhalf : (1 : ℝ) / 2 * |fc i Li| ≤ C * |fc i Li| :=
          mul_le_mul_of_nonneg_right hC (abs_nonneg _)
        nlinarith [habs', hhalf, hgeom, hbig, hM0, abs_nonneg (fc i Li)]
  exact key i hi Li


omit [DecidableEq V] in
/-- **TR17-094 Proposition A.6**.  If `H` has small averages on all `i`-spaces
and `F ∈ J_{≤i}`, then `⟨H, F⟩` is small.

`⟨H, ∑_{L_i ⊆ ·} f(L_i)⟩` regroups (`sum_mul_levelLift`) as `∑_{L_i} f(L_i) ∑_{L ⊇ L_i} H[L]`,
each inner sum being `[k-i, ℓ-i]·μ_{L_i,in}(H)`.  The three counts then collapse through
`[k ℓ][ℓ i] = [k i][k-i, ℓ-i]` (`gauss2_subset_subset`), leaving exactly `[ℓ i]·ε·M_f`.

`ℓ ≤ k` is added so that the two Grassmannians are nonempty, which is what makes `ε` and
`M_f` nonnegative. -/
theorem propositionA6 {i : ℕ} (hi : i ≤ ell) (hk : ell ≤ Module.finrank F2 V)
    (H : GrVertex ell V → ℝ) (eps : ℝ)
    (hH : ∀ Li : GrVertex i V, |zoomIn ell (Li : Submodule F2 V) H| ≤ eps)
    (f : GrVertex i V → ℝ) (Mf : ℝ) (hMf : ∀ Li, |f Li| ≤ Mf) :
    |⟪H, levelLift i ell f⟫| ≤ (gauss2 ell i : ℝ) * eps * Mf := by
  classical
  set k : ℕ := Module.finrank F2 V with hkdef
  -- The three counts, and the identity that relates them.
  have hcardL : ∀ Li : GrVertex i V,
      (grSlice ell (Li : Submodule F2 V) ⊤).card = gauss2 (k - i) (ell - i) := by
    intro Li
    have h := card_grSlice_eq_gauss2 (le_top : (Li : Submodule F2 V) ≤ ⊤) (t := ell)
      (by rw [Li.2]; omega)
    rwa [finrank_top, Li.2] at h
  have hN : Fintype.card (GrVertex ell V) = gauss2 k ell := by
    rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
  have hNi : Fintype.card (GrVertex i V) = gauss2 k i := by
    rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
  have hipos : 0 < gauss2 k i := gauss2_pos (by omega)
  have hNpos : 0 < gauss2 k ell := gauss2_pos (by omega)
  obtain ⟨Li0⟩ : Nonempty (GrVertex i V) := by
    rw [← Fintype.card_pos_iff, hNi]; exact hipos
  have heps0 : (0 : ℝ) ≤ eps := le_trans (abs_nonneg _) (hH Li0)
  have hMf0 : (0 : ℝ) ≤ Mf := le_trans (abs_nonneg _) (hMf Li0)
  have hkey : gauss2 k ell * gauss2 ell i = gauss2 k i * gauss2 (k - i) (ell - i) :=
    gauss2_subset_subset k ell i hi
  have hkeyR : ((gauss2 k ell : ℕ) : ℝ) * ((gauss2 ell i : ℕ) : ℝ)
      = ((gauss2 k i : ℕ) : ℝ) * ((gauss2 (k - i) (ell - i) : ℕ) : ℝ) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) hkey
  -- The numerator: swap the sums, then bound each term.
  have hnum : |∑ Li : GrVertex i V,
      f Li * ∑ L ∈ grSlice ell (Li : Submodule F2 V) ⊤, H L|
      ≤ (gauss2 k i : ℝ) * ((gauss2 (k - i) (ell - i) : ℝ) * eps * Mf) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ Li : GrVertex i V,
        |f Li * ∑ L ∈ grSlice ell (Li : Submodule F2 V) ⊤, H L|
          ≤ (gauss2 (k - i) (ell - i) : ℝ) * eps * Mf := by
      intro Li
      rw [sum_grSlice_top_eq_card_mul_zoomIn, hcardL Li, abs_mul, abs_mul,
        Nat.abs_cast]
      calc |f Li| * ((gauss2 (k - i) (ell - i) : ℝ)
              * |zoomIn ell (Li : Submodule F2 V) H|)
          ≤ Mf * ((gauss2 (k - i) (ell - i) : ℝ) * eps) :=
            mul_le_mul (hMf Li) (mul_le_mul_of_nonneg_left (hH Li) (by positivity))
              (by positivity) hMf0
        _ = (gauss2 (k - i) (ell - i) : ℝ) * eps * Mf := by ring
    refine le_trans (Finset.sum_le_sum fun Li _ => hterm Li) ?_
    rw [Finset.sum_const, Finset.card_univ, hNi, nsmul_eq_mul]
  rw [grInner, Probability.avg, sum_mul_levelLift, abs_div, Nat.abs_cast, hN,
    div_le_iff₀ (by exact_mod_cast hNpos)]
  refine le_trans hnum (le_of_eq ?_)
  linear_combination (-(eps * Mf)) * hkeyR

/-! ### Theorem 2.25's assembly -/

omit [DecidableEq V] in
/-- Claim 2.7 propagates a zoom-in bound down from level `m` to every lower level. -/
theorem abs_zoomIn_le_of_lower {m : ℕ} (hm : m ≤ ell) (H : GrVertex ell V → ℝ) {eps : ℝ}
    (heps : 0 ≤ eps) (hH : ∀ Lm : GrVertex m V, |zoomIn ell (Lm : Submodule F2 V) H| ≤ eps)
    {j : ℕ} (hj : j < m) (Lj : GrVertex j V) :
    |zoomIn ell (Lj : Submodule F2 V) H| ≤ eps := by
  classical
  have h27 := claim27 (V := V) (ell := ell) m (Lj : Submodule F2 V) H
    (by rw [Lj.2]; omega) hm
  rw [← h27]
  exact abs_avgOn_le_of_mem heps fun Q _ => hH Q

omit [DecidableEq V] in
/-- `G̃_ℓ = 0`: Definition 2.24's top branch is exactly what is left over. -/
theorem sum_FApprox_top (F : GrVertex ell V → ℝ) (L : GrVertex ell V) :
    ∑ j ∈ Finset.range (ell + 1), FApprox ell F j L = F L := by
  rw [Finset.sum_range_succ]
  have hlow : ∀ j ∈ Finset.range ell, FApprox ell F j L = levelLift j ell (fApprox ell F j) L :=
    fun j hj => by rw [FApprox, ite_eq_left (Finset.mem_range.mp hj)]
  have htop : FApprox ell F ell L
      = F L - ∑ j ∈ Finset.range ell, levelLift j ell (fApprox ell F j) L := by
    rw [FApprox, ite_eq_right (lt_irrefl ell)]
  rw [Finset.sum_congr rfl hlow, htop]
  ring

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **TR17-094 Lemma A.4**.  `E_{L ⊇ L_i}[(F - F_{≈0} - … - F_{≈i})[L]]` is at
most `2^{20ℓ⁴-k}‖F‖_∞` for every `L_i`.

The exponent follows the printed bound `2^{20ℓ⁴-k}‖F‖_∞`.  The derivation ends at
`i²·2^{i²+ℓ²}·2^{14i⁴-k}‖F‖_∞ ≤ 2^{20ℓ⁴-k}‖F‖_∞`.

The residual telescopes exactly (`sum_fApprox_subVertices`), leaving only the groups
`d < j` of `zoomIn_levelLift_sub`.  Each is bounded by `abs_grWeight_group_le`, whose two
inputs are Lemma A.2 read at every lower zoom dimension (`abs_zoomIn_fApprox_le`) and the
weight estimate `gauss2_weight_le`. -/
theorem lemmaA4 {i : ℕ} (hi : i ≤ ell) (hk : 5 * ell ^ 2 + 1 ≤ Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) (M : ℝ) (hM : ∀ L, |F L| ≤ M) (Li : GrVertex i V) :
    |zoomIn ell (Li : Submodule F2 V)
        (fun L => F L - ∑ j ∈ Finset.range (i + 1), FApprox ell F j L)|
      ≤ (2 : ℝ) ^ (20 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V) * M := by
  classical
  have hlk : ell ≤ Module.finrank F2 V := by nlinarith
  have hne : Nonempty (GrVertex ell V) := by
    rw [← Fintype.card_pos_iff, ← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
    exact gauss2_pos hlk
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM hne.some)
  rcases Nat.eq_or_lt_of_le hi with heq | hilt
  · -- `i = ℓ`: the residual is identically zero.
    subst heq
    have hzero : (fun L => F L - ∑ j ∈ Finset.range (i + 1), FApprox i F j L)
        = fun _ : GrVertex i V => (0 : ℝ) := by
      funext L
      rw [sum_FApprox_top F L]
      ring
    rw [hzero, show zoomIn i (Li : Submodule F2 V) (fun _ : GrVertex i V => (0 : ℝ)) = 0 from
      by simp [zoomIn, zoomAvg, Probability.avgOn], abs_zero]
    positivity
  · -- `i < ℓ`.
    have hell : 1 ≤ ell := by omega
    have hD : (grSlice ell (Li : Submodule F2 V) ⊤).card
        = gauss2 (Module.finrank F2 V - i) (ell - i) := by
      rw [card_grSlice_top ell _ (by rw [Li.2]; omega), Li.2]
    have hDpos : (0 : ℝ) < ((grSlice ell (Li : Submodule F2 V) ⊤).card : ℝ) := by
      rw [hD]
      exact_mod_cast gauss2_pos (by omega)
    -- Below `ℓ`, `F_{≈j}` is a lift.
    have hFA : ∀ j ∈ Finset.range (i + 1), ∀ L : GrVertex ell V,
        FApprox ell F j L = levelLift j ell (fApprox ell F j) L := by
      intro j hj L
      rw [Finset.mem_range] at hj
      rw [FApprox, ite_eq_left (by omega)]
    -- The identity: everything cancels except the `d < j` groups.
    have hid : zoomIn ell (Li : Submodule F2 V)
          (fun L => F L - ∑ j ∈ Finset.range (i + 1), FApprox ell F j L)
        = - ∑ j ∈ Finset.range (i + 1),
            ((∑ d ∈ Finset.range j,
              (grWeight (Module.finrank F2 V) ell j i d : ℝ) *
                ∑ Lj ∈ Finset.univ.filter (fun Lj : GrVertex j V =>
                  Module.finrank F2 ((Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V)
                    : Submodule F2 V) = d), fApprox ell F j Lj)
              / ((grSlice ell (Li : Submodule F2 V) ⊤).card : ℝ)) := by
      have hrw : (fun L => F L - ∑ j ∈ Finset.range (i + 1), FApprox ell F j L)
          = fun L => F L - ∑ j ∈ Finset.range (i + 1),
              levelLift j ell (fApprox ell F j) L := by
        funext L
        rw [Finset.sum_congr rfl fun j hj => hFA j hj L]
      rw [hrw, zoomIn_sub, zoomIn_sum]
      have hsub : ∀ j ∈ Finset.range (i + 1),
          zoomIn ell (Li : Submodule F2 V) (levelLift j ell (fApprox ell F j))
          = (∑ Lj ∈ subVertices j Li, fApprox ell F j Lj)
            + ((∑ d ∈ Finset.range j,
                (grWeight (Module.finrank F2 V) ell j i d : ℝ) *
                  ∑ Lj ∈ Finset.univ.filter (fun Lj : GrVertex j V =>
                    Module.finrank F2 ((Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V)
                      : Submodule F2 V) = d), fApprox ell F j Lj)
                / ((grSlice ell (Li : Submodule F2 V) ⊤).card : ℝ)) := by
        intro j hj
        rw [Finset.mem_range] at hj
        have h := zoomIn_levelLift_sub (V := V) (ell := ell) (i := i) (j := j)
          (by omega) (by omega) hlk (fApprox ell F j) Li
        linarith
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib,
        sum_fApprox_subVertices (V := V) (ell := ell) F Li]
      ring
    -- Bound each `(j, d)` group.
    have hxi : (0 : ℝ) ≤ (2 : ℝ) ^ (10 * ell ^ 4)
        / (2 : ℝ) ^ (Module.finrank F2 V) * M := by positivity
    have hbetaj : ∀ j, j ≤ i → (2 : ℝ) ^ (10 * ell ^ 4)
          / (2 : ℝ) ^ (Module.finrank F2 V) * M
        + (2 : ℝ) ^ (i + j + 2) / (2 : ℝ) ^ (Module.finrank F2 V)
            * ((2 : ℝ) ^ (j ^ 3) * M)
        ≤ 2 * ((2 : ℝ) ^ (10 * ell ^ 4)
            / (2 : ℝ) ^ (Module.finrank F2 V) * M) := by
      intro j hj
      have hexp : (2 : ℝ) ^ (i + j + 2) * (2 : ℝ) ^ (j ^ 3)
          ≤ (2 : ℝ) ^ (10 * ell ^ 4) := by
        rw [← pow_add]
        refine pow_le_pow_right₀ (by norm_num) ?_
        have h1 := lemmaA4_exponent' (ell := ell) hell
        have h2 : j ^ 3 ≤ ell ^ 3 := Nat.pow_le_pow_left (by omega) 3
        omega
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (Module.finrank F2 V) := by positivity
      have hstep : (2 : ℝ) ^ (i + j + 2) / (2 : ℝ) ^ (Module.finrank F2 V)
            * ((2 : ℝ) ^ (j ^ 3) * M)
          ≤ (2 : ℝ) ^ (10 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V) * M := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hpos hpos]
        have := mul_le_mul_of_nonneg_right hexp hM0
        nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) (Module.finrank F2 V)]
      linarith
    have hgroupj : ∀ j ∈ Finset.range (i + 1),
        |(∑ d ∈ Finset.range j,
            (grWeight (Module.finrank F2 V) ell j i d : ℝ) *
              ∑ Lj ∈ Finset.univ.filter (fun Lj : GrVertex j V =>
                Module.finrank F2 ((Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V)
                  : Submodule F2 V) = d), fApprox ell F j Lj)
            / ((grSlice ell (Li : Submodule F2 V) ⊤).card : ℝ)|
          ≤ (ell : ℝ) * ((2 : ℝ) ^ (2 * ell * ell + 2 * ell)
              * (2 * ((2 : ℝ) ^ (10 * ell ^ 4)
                  / (2 : ℝ) ^ (Module.finrank F2 V) * M))) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [abs_div, abs_of_pos hDpos, div_le_iff₀ hDpos]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hd : ∀ d ∈ Finset.range j,
          |(grWeight (Module.finrank F2 V) ell j i d : ℝ) *
            ∑ Lj ∈ Finset.univ.filter (fun Lj : GrVertex j V =>
              Module.finrank F2 ((Lj : Submodule F2 V) ⊓ (Li : Submodule F2 V)
                : Submodule F2 V) = d), fApprox ell F j Lj|
            ≤ (2 : ℝ) ^ (2 * ell * ell + 2 * ell)
                * ((grSlice ell (Li : Submodule F2 V) ⊤).card : ℝ)
                * (2 * ((2 : ℝ) ^ (10 * ell ^ 4)
                    / (2 : ℝ) ^ (Module.finrank F2 V) * M)) := by
        intro d hdm
        rw [Finset.mem_range] at hdm
        rw [abs_mul, abs_of_nonneg (by positivity :
          (0:ℝ) ≤ (grWeight (Module.finrank F2 V) ell j i d : ℝ))]
        refine le_trans (abs_grWeight_group_le (V := V) (ell := ell) (i := i) (j := j)
          (d := d) hdm (by omega) (by omega) hlk Li (fApprox ell F j)
          (by positivity) (claimA1 F M hM0 hM j) hxi
          (fun R => abs_zoomIn_fApprox_le (V := V) (by omega) (by omega) hdm hk F M hM R)) ?_
        refine mul_le_mul_of_nonneg_left (hbetaj j (by omega)) (by positivity)
      refine le_trans (Finset.sum_le_sum hd) ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hjl : (j : ℝ) ≤ (ell : ℝ) := by exact_mod_cast (by omega : j ≤ ell)
      have hrest : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * ell * ell + 2 * ell)
          * ((grSlice ell (Li : Submodule F2 V) ⊤).card : ℝ)
          * (2 * ((2 : ℝ) ^ (10 * ell ^ 4)
              / (2 : ℝ) ^ (Module.finrank F2 V) * M)) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hjl hrest]
    -- Sum over `j` and finish.
    rw [hid, abs_neg]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum hgroupj) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    have hcount : ((i : ℝ) + 1) * (ell : ℝ) ≤ (2 : ℝ) ^ (2 * ell) := by
      have hnat : ell * (ell + 1) ≤ 2 ^ (2 * ell) := lemmaA4_count ell
      have hcast : ((ell * (ell + 1) : ℕ) : ℝ) ≤ ((2 ^ (2 * ell) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      have hile : ((i : ℝ) + 1) ≤ (ell : ℝ) + 1 := by
        have : (i : ℝ) ≤ (ell : ℝ) := by exact_mod_cast (by omega : i ≤ ell)
        linarith
      have hlnn : (0 : ℝ) ≤ (ell : ℝ) := Nat.cast_nonneg _
      nlinarith [hcast]
    have hfin : (2 : ℝ) ^ (2 * ell) * ((2 : ℝ) ^ (2 * ell * ell + 2 * ell) * 2)
        ≤ (2 : ℝ) ^ (20 * ell ^ 4) / (2 : ℝ) ^ (10 * ell ^ 4) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (10 * ell ^ 4)),
        show (2 : ℝ) ^ (2 * ell) * ((2 : ℝ) ^ (2 * ell * ell + 2 * ell) * 2)
              * (2 : ℝ) ^ (10 * ell ^ 4)
            = (2 : ℝ) ^ (2 * ell + (2 * ell * ell + 2 * ell) + 1 + 10 * ell ^ 4) from by
          rw [pow_add, pow_add, pow_add]
          ring]
      exact pow_le_pow_right₀ (by norm_num)
        (by have := lemmaA4_exponent (ell := ell) hell; omega)
    have hpk : (0 : ℝ) < (2 : ℝ) ^ (Module.finrank F2 V) := by positivity
    have hp10 : (0 : ℝ) < (2 : ℝ) ^ (10 * ell ^ 4) := by positivity
    calc ((i : ℝ) + 1) * ((ell : ℝ) * ((2 : ℝ) ^ (2 * ell * ell + 2 * ell)
            * (2 * ((2 : ℝ) ^ (10 * ell ^ 4)
                / (2 : ℝ) ^ (Module.finrank F2 V) * M))))
        = (((i : ℝ) + 1) * (ell : ℝ))
            * ((2 : ℝ) ^ (2 * ell * ell + 2 * ell) * 2)
            * ((2 : ℝ) ^ (10 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V) * M) := by
          ring
      _ ≤ ((2 : ℝ) ^ (2 * ell)) * ((2 : ℝ) ^ (2 * ell * ell + 2 * ell) * 2)
            * ((2 : ℝ) ^ (10 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V) * M) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcount
            (by positivity)) (by positivity)
      _ ≤ ((2 : ℝ) ^ (20 * ell ^ 4) / (2 : ℝ) ^ (10 * ell ^ 4))
            * ((2 : ℝ) ^ (10 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V) * M) := by
          refine mul_le_mul_of_nonneg_right hfin (by positivity)
      _ = (2 : ℝ) ^ (20 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V) * M := by
          field_simp

omit [DecidableEq V] in
/-- `F_{≈i} ∈ J_{≤i}`: a lift below the top level, and everything at the top. -/
theorem levelLE_FApprox [Module.Finite F2 V] {i : ℕ} (hi : i ≤ ell)
    (F : GrVertex ell V → ℝ) : LevelLE i (FApprox ell F i) := by
  rcases lt_or_ge i ell with h | h
  · exact ⟨fApprox ell F i, by rw [FApprox, ite_eq_left h]⟩
  · have hie : i = ell := by omega
    subst hie
    exact levelLE_top _

/-- The exponent bookkeeping of Theorem 2.25: `[ℓ i] ≤ 2^{ℓ²}`, `ξ = 2^{20ℓ⁴-k}` and
`‖f‖_∞ ≤ 2^{2ℓ+ℓ³}‖F‖_∞` multiply to `2^{24ℓ⁴-k}‖F‖_∞²`. -/
theorem theorem225_exponent {ell : ℕ} :
    ell ^ 2 + 20 * ell ^ 4 + (2 * ell + ell ^ 3) ≤ 24 * ell ^ 4 := by
  rcases Nat.eq_zero_or_pos ell with rfl | h
  · norm_num
  · have e2 : ell ^ 2 ≤ ell ^ 4 := Nat.pow_le_pow_right h (by omega)
    have e3 : ell ^ 3 ≤ ell ^ 4 := Nat.pow_le_pow_right h (by omega)
    have e1 : ell ≤ ell ^ 4 := Nat.le_self_pow (by norm_num) ell
    linarith

/-- `4m ≤ 4^m` for `m ≥ 1`. -/
theorem four_mul_le_two_pow_two_mul : ∀ m : ℕ, 1 ≤ m → 4 * m ≤ 2 ^ (2 * m) := by
  intro m
  induction m with
  | zero => omega
  | succ n ih =>
    intro _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have h := ih hn
      have hpow : 2 ^ (2 * (n + 1)) = 4 * 2 ^ (2 * n) := by
        rw [show 2 * (n + 1) = 2 * n + 2 from by ring, pow_add]
        ring
      have hge : (4 : ℕ) ≤ 2 ^ (2 * n) := by
        calc (4 : ℕ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega

/-- `2ℓ + 2 ≤ 2^{2ℓ⁴}` for `ℓ ≥ 1`, the last step of Theorem 2.25. -/
theorem theorem225_count {ell : ℕ} (hell : 1 ≤ ell) : 2 * ell + 2 ≤ 2 ^ (2 * ell ^ 4) := by
  have h1 : ell ≤ ell ^ 4 := Nat.le_self_pow (by norm_num) ell
  have h2 : 1 ≤ ell ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h3 : 4 * ell ^ 4 ≤ 2 ^ (2 * ell ^ 4) := four_mul_le_two_pow_two_mul _ h2
  omega

omit [DecidableEq V] in
/-- **TR17-094 Theorem 2.25**.
`‖F_{=i} - F_{≈i}‖₂² ≤ 2^{26ℓ⁴ - k} ‖F‖_∞²`.

The proof of Appendix A.  With `G̃_i = F - F_{≈0} - … - F_{≈i}` and `ε = 2^{24ℓ⁴-k}‖F‖_∞²`,
Proposition A.6 turns Lemma A.4's zoom-in bound on `G̃_i` and the sup-norm bounds of
Claim A.1 (for `f_{≈j}`) and Claim A.5 (for `f_{=j}`) into

* `|‖F_{=i}‖₂² - ⟨F_{≈i}, F_{=i}⟩| ≤ ε` — equation (24), because `F_{=i} ⊥ J_{≤i-1}` kills
  the `j < i` terms of `⟨G̃_i, F_{=i}⟩`;
* `|⟨F, F_{≈i}⟩ - ‖F_{≈i}‖₂²| ≤ (i+1)ε` — equation (25), the extra `i` terms being
  `⟨F_{≈j}, F_{≈i}⟩`, each bounded by Lemma A.3 (or, at `i = ℓ`, by Lemma A.4 at `ℓ-1`,
  since `F_{≈ℓ} = G̃_{ℓ-1}`);
* `|⟨F, F_{≈i}⟩ - ⟨F_{=i}, F_{≈i}⟩| ≤ iε` — equation (26), from
  `levelResidual_orthogonal`.

Polarizing, `‖F_{=i} - F_{≈i}‖₂²` is the sum of the first and (`‖F_{≈i}‖₂² - ⟨F_{=i},
F_{≈i}⟩`), hence at most `(2i+2)ε ≤ 2^{26ℓ⁴-k}‖F‖_∞²` by `theorem225_count`.

The assumption `1 ≤ ℓ` supplies `2ℓ + 2 ≤ 2^{2ℓ⁴}`; at `ℓ = 0` the
Grassmann graph is a single vertex, outside this estimate's intended range. -/
theorem theorem225 {i : ℕ} (hi : i ≤ ell) (hell : 1 ≤ ell)
    (hk : 13 * ell ^ 2 + 1 ≤ Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) (M : ℝ) (hM : ∀ L, |F L| ≤ M)
    (Fc : ℕ → GrVertex ell V → ℝ) (hFc : ∀ j, j ≤ ell → IsLevelComponent j F (Fc j)) :
    grNormSq (fun L => Fc i L - FApprox ell F i L)
      ≤ (2 : ℝ) ^ (26 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V) * M ^ 2 := by
  classical
  -- `ℓ ≤ k`, so the vertex set is nonempty and `M ≥ 0`.
  have hkl : ell ≤ Module.finrank F2 V := by
    have h1 : ell ≤ ell ^ 2 := Nat.le_self_pow (by norm_num) ell
    have h2 : ell ^ 2 ≤ 13 * ell ^ 2 := by omega
    omega
  have hne : Nonempty (GrVertex ell V) := by
    rw [← Fintype.card_pos_iff, ← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
    exact gauss2_pos hkl
  have hM0 : (0 : ℝ) ≤ M :=
    le_trans (abs_nonneg _) (hM (Classical.arbitrary (GrVertex ell V)))
  set xi : ℝ := (2 : ℝ) ^ (20 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V) * M with hxidef
  set eps : ℝ := (2 : ℝ) ^ (24 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V) * M ^ 2
    with hepsdef
  have hxi0 : (0 : ℝ) ≤ xi := by rw [hxidef]; positivity
  have heps0 : (0 : ℝ) ≤ eps := by rw [hepsdef]; positivity
  -- Coefficient functions for the exact components.
  have hex : ∀ j : ℕ, ∃ f : GrVertex j V → ℝ, j ≤ ell → Fc j = levelLift j ell f := by
    intro j
    by_cases hj : j ≤ ell
    · obtain ⟨f, hf⟩ := (hFc j hj).1.1
      exact ⟨f, fun _ => hf⟩
    · exact ⟨fun _ => 0, fun h => absurd h hj⟩
  choose fc hfc using hex
  -- Both families of coefficients are bounded by `2^{2ℓ+ℓ³}‖F‖_∞`.
  have hMbound : ∀ (j : ℕ), j ≤ ell → ∀ Lj : GrVertex j V,
      |fc j Lj| ≤ (2 : ℝ) ^ (2 * ell + ell ^ 3) * M := by
    intro j hj Lj
    refine le_trans (claimA5 hj hk F M hM Fc hFc fc hfc Lj) ?_
    refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ?_) hM0
    have h1 : j * ell ^ 2 ≤ ell * ell ^ 2 := Nat.mul_le_mul_right _ hj
    have h2 : ell * ell ^ 2 = ell ^ 3 := by ring
    omega
  have hMapprox : ∀ (j : ℕ), j ≤ ell → ∀ Lj : GrVertex j V,
      |fApprox ell F j Lj| ≤ (2 : ℝ) ^ (2 * ell + ell ^ 3) * M := by
    intro j hj Lj
    refine le_trans (claimA1 F M hM0 hM j Lj) ?_
    refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ?_) hM0
    have h1 : j ^ 3 ≤ ell ^ 3 := Nat.pow_le_pow_left hj 3
    omega
  -- Proposition A.6, specialized to the bounds used here.
  have hA6 : ∀ (j : ℕ), j ≤ ell → ∀ H : GrVertex ell V → ℝ,
      (∀ Lj : GrVertex j V, |zoomIn ell (Lj : Submodule F2 V) H| ≤ xi) →
      ∀ f : GrVertex j V → ℝ, (∀ Lj, |f Lj| ≤ (2 : ℝ) ^ (2 * ell + ell ^ 3) * M) →
      |⟪H, levelLift j ell f⟫| ≤ eps := by
    intro j hj H hH f hf
    refine le_trans (propositionA6 hj hkl H xi hH f _ hf) ?_
    have hgb : (gauss2 ell j : ℝ) ≤ (2 : ℝ) ^ (ell ^ 2) := by
      have h : gauss2 ell j ≤ 2 ^ (ell ^ 2) := by
        refine le_trans (gauss2_le_two_pow_tight ell j) (Nat.pow_le_pow_right (by norm_num) ?_)
        rcases Nat.eq_zero_or_pos j with rfl | hjp
        · simp
        · have h1 : j * (ell - j) + j = j * (ell - j + 1) := by ring
          have h2 : j * (ell - j + 1) ≤ ell * ell := Nat.mul_le_mul hj (by omega)
          have h3 : ell * ell = ell ^ 2 := by ring
          omega
      exact_mod_cast h
    have hprod : (2 : ℝ) ^ (ell ^ 2) * xi * ((2 : ℝ) ^ (2 * ell + ell ^ 3) * M) ≤ eps := by
      rw [hxidef, hepsdef]
      have hexp : (2 : ℝ) ^ (ell ^ 2) * ((2 : ℝ) ^ (20 * ell ^ 4)
          / (2 : ℝ) ^ (Module.finrank F2 V) * M) * ((2 : ℝ) ^ (2 * ell + ell ^ 3) * M)
          = (2 : ℝ) ^ (ell ^ 2 + 20 * ell ^ 4 + (2 * ell + ell ^ 3))
            / (2 : ℝ) ^ (Module.finrank F2 V) * M ^ 2 := by
        rw [pow_add, pow_add]
        ring
      rw [hexp]
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity))
        (sq_nonneg M)
      exact pow_le_pow_right₀ (by norm_num) theorem225_exponent
    refine le_trans ?_ hprod
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hgb hxi0) (by positivity)
  -- The zoom-in bounds.
  have hzG : ∀ Li : GrVertex i V, |zoomIn ell (Li : Submodule F2 V)
      (fun L => F L - ∑ j ∈ Finset.range (i + 1), FApprox ell F j L)| ≤ xi :=
    fun Li => lemmaA4 hi (by omega) F M hM Li
  have hzA : ∀ (j : ℕ), j < i → ∀ Lj : GrVertex j V,
      |zoomIn ell (Lj : Submodule F2 V) (FApprox ell F i)| ≤ xi := by
    intro j hj Lj
    rcases lt_or_ge i ell with hlt | hge
    · have hbase : ∀ Lm : GrVertex (i - 1) V,
          |zoomIn ell (Lm : Submodule F2 V) (FApprox ell F i)| ≤ xi :=
        fun Lm => lemmaA3 (by omega) hlt (by omega) F M hM0 hM Lm
      rcases eq_or_lt_of_le (show j ≤ i - 1 from by omega) with heq | hlt2
      · subst heq; exact hbase Lj
      · exact abs_zoomIn_le_of_lower (by omega) _ hxi0 hbase hlt2 Lj
    · have hie : i = ell := le_antisymm hi hge
      have hFAeq : FApprox ell F i
          = fun L => F L - ∑ j' ∈ Finset.range ((ell - 1) + 1), FApprox ell F j' L := by
        funext L
        rw [hie, FApprox, ite_eq_right (lt_irrefl ell), show ell - 1 + 1 = ell from by omega]
        congr 1
        exact (Finset.sum_congr rfl fun j' hj' => by
          rw [FApprox, ite_eq_left (Finset.mem_range.mp hj')]).symm
      have hbase : ∀ Lm : GrVertex (ell - 1) V,
          |zoomIn ell (Lm : Submodule F2 V) (FApprox ell F i)| ≤ xi := by
        intro Lm
        rw [hFAeq]
        exact lemmaA4 (by omega) (by omega) F M hM Lm
      rcases eq_or_lt_of_le (show j ≤ ell - 1 from by omega) with heq | hlt2
      · subst heq; exact hbase Lj
      · exact abs_zoomIn_le_of_lower (by omega) _ hxi0 hbase hlt2 Lj
  -- The three estimates.
  have hFAlift : ∀ (j : ℕ), j < i → FApprox ell F j = levelLift j ell (fApprox ell F j) :=
    fun j hj => by rw [FApprox, ite_eq_left (by omega : j < ell)]
  have hcross : ∀ (j : ℕ), j < i → ∀ f : GrVertex j V → ℝ,
      (∀ Lj, |f Lj| ≤ (2 : ℝ) ^ (2 * ell + ell ^ 3) * M) →
      |⟪FApprox ell F i, levelLift j ell f⟫| ≤ eps :=
    fun j hj f hf => hA6 j (by omega) _ (hzA j hj) f hf
  -- Equation (24).
  have h24 : |grNormSq (Fc i) - ⟪FApprox ell F i, Fc i⟫| ≤ eps := by
    have hexpand : ⟪fun L => F L - ∑ j ∈ Finset.range (i + 1), FApprox ell F j L, Fc i⟫
        = grNormSq (Fc i) - ⟪FApprox ell F i, Fc i⟫ := by
      rw [grInner_sub_left, grInner_sum_left, Finset.sum_range_succ]
      have hlow : ∀ j ∈ Finset.range i, ⟪FApprox ell F j, Fc i⟫ = 0 := by
        intro j hj
        rw [Finset.mem_range] at hj
        rw [grInner_comm]
        exact (hFc i hi).1.2 j hj _ (levelLE_FApprox (by omega) F)
      have hFi : ⟪F, Fc i⟫ = grNormSq (Fc i) := by
        have h := (hFc i hi).2 (Fc i) (hFc i hi).1
        rw [grInner_sub_left] at h
        unfold grNormSq
        linarith
      rw [Finset.sum_congr rfl hlow, Finset.sum_const_zero, hFi]
      ring
    rw [← hexpand]
    exact hA6 i hi _ hzG (fc i) (hMbound i hi)
      |>.trans_eq' (by rw [← hfc i hi])
  -- Equation (25).
  have h25 : |⟪F, FApprox ell F i⟫ - grNormSq (FApprox ell F i)| ≤ (i + 1 : ℕ) * eps := by
    have hexpand : ⟪fun L => F L - ∑ j ∈ Finset.range (i + 1), FApprox ell F j L,
          FApprox ell F i⟫
        = ⟪F, FApprox ell F i⟫ - grNormSq (FApprox ell F i)
          - ∑ j ∈ Finset.range i, ⟪FApprox ell F j, FApprox ell F i⟫ := by
      rw [grInner_sub_left, grInner_sum_left, Finset.sum_range_succ]
      unfold grNormSq
      ring
    have hG : |⟪fun L => F L - ∑ j ∈ Finset.range (i + 1), FApprox ell F j L,
        FApprox ell F i⟫| ≤ eps := by
      rcases lt_or_ge i ell with hlt | hge
      · have heq : FApprox ell F i = levelLift i ell (fApprox ell F i) := by
          rw [FApprox, ite_eq_left hlt]
        rw [heq]
        exact hA6 i hi _ hzG (fApprox ell F i) (hMapprox i hi)
      · have hie : i = ell := le_antisymm hi hge
        have hzero : (fun L => F L - ∑ j ∈ Finset.range (i + 1), FApprox ell F j L)
            = fun _ : GrVertex ell V => (0 : ℝ) := by
          funext L
          rw [hie, sum_FApprox_top]
          ring
        rw [hzero, grInner_zero_left, abs_zero]
        exact heps0
    have hterms : ∀ j ∈ Finset.range i, |⟪FApprox ell F j, FApprox ell F i⟫| ≤ eps := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [grInner_comm, hFAlift j hj]
      exact hcross j hj _ (hMapprox j (by omega))
    have hsum : |∑ j ∈ Finset.range i, ⟪FApprox ell F j, FApprox ell F i⟫| ≤ (i : ℕ) * eps := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      refine le_trans (Finset.sum_le_sum hterms) (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have habs : |⟪F, FApprox ell F i⟫ - grNormSq (FApprox ell F i)|
        ≤ eps + (i : ℕ) * eps := by
      have hA : ⟪F, FApprox ell F i⟫ - grNormSq (FApprox ell F i)
          = ⟪fun L => F L - ∑ j ∈ Finset.range (i + 1), FApprox ell F j L, FApprox ell F i⟫
            + ∑ j ∈ Finset.range i, ⟪FApprox ell F j, FApprox ell F i⟫ := by
        rw [hexpand]
        ring
      rw [hA]
      exact le_trans (abs_add_le _ _) (add_le_add hG hsum)
    push_cast at habs ⊢
    linarith [habs]
  -- Equation (26).
  have h26 : |⟪F, FApprox ell F i⟫ - ⟪Fc i, FApprox ell F i⟫| ≤ (i : ℕ) * eps := by
    have horth := levelResidual_orthogonal hi F Fc hFc (FApprox ell F i)
      (levelLE_FApprox hi F)
    have hexpand : ⟪fun L => F L - ∑ j ∈ Finset.range (i + 1), Fc j L, FApprox ell F i⟫
        = ⟪F, FApprox ell F i⟫ - ⟪Fc i, FApprox ell F i⟫
          - ∑ j ∈ Finset.range i, ⟪Fc j, FApprox ell F i⟫ := by
      rw [grInner_sub_left, grInner_sum_left, Finset.sum_range_succ]
      ring
    rw [hexpand] at horth
    have hterms : ∀ j ∈ Finset.range i, |⟪Fc j, FApprox ell F i⟫| ≤ eps := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [grInner_comm, hfc j (by omega)]
      exact hcross j hj _ (hMbound j (by omega))
    have hsum : |∑ j ∈ Finset.range i, ⟪Fc j, FApprox ell F i⟫| ≤ (i : ℕ) * eps := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      refine le_trans (Finset.sum_le_sum hterms) (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have heq : ⟪F, FApprox ell F i⟫ - ⟪Fc i, FApprox ell F i⟫
        = ∑ j ∈ Finset.range i, ⟪Fc j, FApprox ell F i⟫ := by linarith
    rw [heq]
    exact hsum
  -- Polarize and combine.
  have hpol : grNormSq (fun L => Fc i L - FApprox ell F i L)
      = (grNormSq (Fc i) - ⟪FApprox ell F i, Fc i⟫)
        + (grNormSq (FApprox ell F i) - ⟪Fc i, FApprox ell F i⟫) := by
    rw [grNormSq_sub, grInner_comm (FApprox ell F i) (Fc i)]
    ring
  have hfin : grNormSq (fun L => Fc i L - FApprox ell F i L)
      ≤ (2 * (i : ℕ) + 2) * eps := by
    have h1 := abs_le.mp h24
    have h2 := abs_le.mp h25
    have h3 := abs_le.mp h26
    rw [hpol]
    push_cast at h2 h3 ⊢
    linarith [h1.2, h2.1, h2.2, h3.1, h3.2]
  refine le_trans hfin ?_
  have hcnt : 2 * (i : ℝ) + 2 ≤ (2 : ℝ) ^ (2 * ell ^ 4) := by
    have h := (Nat.cast_le (α := ℝ)).mpr
      (le_trans (by omega : 2 * i + 2 ≤ 2 * ell + 2) (theorem225_count hell))
    push_cast at h
    exact h
  have hval : (2 : ℝ) ^ (2 * ell ^ 4) * eps
      = (2 : ℝ) ^ (26 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V) * M ^ 2 := by
    rw [hepsdef, show 26 * ell ^ 4 = 2 * ell ^ 4 + 24 * ell ^ 4 from by ring, pow_add]
    ring
  rw [← hval]
  exact mul_le_mul_of_nonneg_right hcnt heps0

end AppendixA

end Grassmann.NonExpanding
