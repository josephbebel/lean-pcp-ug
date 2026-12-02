import Grassmann.Pseudorandom.Fourier.CoeffLinear
import Grassmann.Pseudorandom.Fourier.PrefixRestriction
import Grassmann.HGraph.PseudorandomRestriction
import Grassmann.Pseudorandom.RowSpace.SemiDiagonal
import Grassmann.Pseudorandom.Zoom.Lemma319
import Grassmann.Pseudorandom.Zoom.LevelMeanZero
import Grassmann.Pseudorandom.Zoom.Restriction

/-!
# Distinguished characters and the Lemma 3.20 constants

Moving one distinguished character, or a block of characters, from the middle of a frequency
tuple to the front preserves the generated span. The file also collects the reindexing and
rank-recast identities for `Fin.append` prefixes used in Lemma 3.20 of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006), and the
arithmetic for its constants: the crude beta factor of the `s ≥ 1` induction, the stability of
the paper constant `2^(2sr²+4r²)` under one induction step (with and without the one-coordinate
denominator loss), and its comparison with the coarse `2^(6r³)` constant.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe u

/--
Moving one distinguished character from the middle of a frequency tuple to the
front preserves the generated span.
-/
theorem span_range_append_single_middle_frequency {t q : ℕ} {V : Type u}
    [AddCommGroup V] [Module F2 V] (A : V) (Q : Fin t → V) (T : Fin q → V) :
    Submodule.span F2 (Set.range (Fin.append Q (Fin.append (fun _ : Fin 1 => A) T))) =
      Submodule.span F2 (Set.range (Fin.cons A (Fin.append Q T))) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨i, rfl⟩
    refine Fin.addCases (m := t) (n := 1 + q) (fun j => ?_) (fun j => ?_) i
    · exact Submodule.subset_span ⟨(Fin.castAdd q j).succ, by simp⟩
    · refine Fin.addCases (m := 1) (n := q) (fun j => ?_) (fun k => ?_) j
      · fin_cases j
        simpa using
          (Submodule.subset_span (Set.mem_range_self (0 : Fin ((t + q) + 1))) :
            A ∈ Submodule.span F2 (Set.range (Fin.cons A (Fin.append Q T))))
      · exact Submodule.subset_span ⟨(Fin.natAdd t k).succ, by simp⟩
  · apply Submodule.span_le.mpr
    rintro v ⟨i, rfl⟩
    refine Fin.cases ?_ ?_ i
    · exact Submodule.subset_span ⟨Fin.natAdd t (Fin.castAdd q (0 : Fin 1)), by simp⟩
    · intro j
      refine Fin.addCases (m := t) (n := q) (fun k => ?_) (fun k => ?_) j
      · exact Submodule.subset_span ⟨Fin.castAdd (1 + q) k, by simp⟩
      · exact Submodule.subset_span ⟨Fin.natAdd t (Fin.natAdd 1 k), by simp⟩

/--
Moving a fixed block of middle characters to the front preserves the generated
frequency span.
-/
theorem span_range_append_middle_frequency {t p q : ℕ} {V : Type u}
    [AddCommGroup V] [Module F2 V] (A : Fin p → V) (Q : Fin t → V) (T : Fin q → V) :
    Submodule.span F2 (Set.range (Fin.append Q (Fin.append A T))) =
      Submodule.span F2 (Set.range (Fin.append A (Fin.append Q T))) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨i, rfl⟩
    refine Fin.addCases (m := t) (n := p + q) (fun j => ?_) (fun j => ?_) i
    · exact Submodule.subset_span ⟨Fin.natAdd p (Fin.castAdd q j), by simp⟩
    · refine Fin.addCases (m := p) (n := q) (fun j => ?_) (fun k => ?_) j
      · exact Submodule.subset_span ⟨Fin.castAdd (t + q) j, by simp⟩
      · exact Submodule.subset_span ⟨Fin.natAdd p (Fin.natAdd t k), by simp⟩
  · apply Submodule.span_le.mpr
    rintro v ⟨i, rfl⟩
    refine Fin.addCases (m := p) (n := t + q) (fun j => ?_) (fun j => ?_) i
    · exact Submodule.subset_span ⟨Fin.natAdd t (Fin.castAdd q j), by simp⟩
    · refine Fin.addCases (m := t) (n := q) (fun j => ?_) (fun k => ?_) j
      · exact Submodule.subset_span ⟨Fin.castAdd (p + q) j, by simp⟩
      · exact Submodule.subset_span ⟨Fin.natAdd t (Fin.natAdd p k), by simp⟩

/-- Reindexing a sum over prefix and tail frequency tuples by `Fin.append`. -/
theorem sum_finAppend_eq_sum {t q : ℕ} {V : Type u} [Fintype V]
    (f : (Fin (t + q) → V) → ℝ) :
    (∑ Q : Fin t → V, ∑ T : Fin q → V, f (Fin.append Q T)) =
      ∑ S : Fin (t + q) → V, f S := by
  calc
    (∑ Q : Fin t → V, ∑ T : Fin q → V, f (Fin.append Q T))
        = ∑ p : (Fin t → V) × (Fin q → V), f (Fin.append p.1 p.2) := by
          rw [Fintype.sum_prod_type]
    _ = ∑ S : Fin (t + q) → V, f S := by
          exact Equiv.sum_comp (Fin.appendEquiv t q) f

/--
Reindex a sum over a tail tuple after appending a fixed empty prefix.  This is
the `p = 0` specialization of `sum_finAppend_eq_sum` in a form that keeps the
paper's fixed-block notation.
-/
theorem sum_finAppend_empty_left_eq_sum {q : ℕ} {V : Type u} [Fintype V]
    (A : Fin 0 → V) (f : (Fin (0 + q) → V) → ℝ) :
    (∑ T : Fin q → V, f (Fin.append A T)) =
      ∑ S : Fin (0 + q) → V, f S := by
  have hsub :
      (∑ Q : Fin 0 → V, ∑ T : Fin q → V, f (Fin.append Q T)) =
        ∑ T : Fin q → V, f (Fin.append A T) := by
    apply Finset.sum_eq_single A
    · intro Q _ hQA
      exact False.elim (hQA (Subsingleton.elim Q A))
    · intro hA
      exact False.elim (hA (Finset.mem_univ A))
  calc
    (∑ T : Fin q → V, f (Fin.append A T))
        = ∑ Q : Fin 0 → V, ∑ T : Fin q → V, f (Fin.append Q T) := hsub.symm
    _ = ∑ S : Fin (0 + q) → V, f S := by
          exact sum_finAppend_eq_sum f

/-- Casting a tail tuple into the empty-prefix append convention. -/
theorem finTupleCast_eq_append_emptyPrefix {q : ℕ} {V : Type u}
    (P : Fin 0 → V) (T : Fin q → V) :
    finTupleCast (by omega : q = 0 + q) T = Fin.append P T := by
  have hP : P = fun i => Fin.elim0 i := by
    funext i
    exact Fin.elim0 i
  subst P
  ext k
  refine Fin.addCases (m := 0) (n := q) (fun i => ?_) (fun j => ?_) k
  · exact Fin.elim0 i
  · simp [finTupleCast, Fin.append]
    have hidx : (Fin.cast (by omega : q = 0 + q) j : Fin (0 + q)) =
        Fin.natAdd 0 j := by
      ext
      simp [Fin.natAdd]
    rw [hidx]
    exact (Fin.addCases_right (m := 0) (n := q)
      (motive := fun _ => V)
      (left := fun i : Fin 0 => Fin.elim0 i) (right := T) j).symm

/--
Recasting the rank coordinate of a `zoomLevel` to remove an empty fixed-prefix
block is the same as evaluating after appending that empty prefix.
-/
theorem zoomLevel_recast_emptyPrefix_eq {r n : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin ((0 + r) + n)) V → ℝ) (P : HVertex (Fin 0) V) :
    zoomLevel r n (recastTupleFunction (by omega : r + n = (0 + r) + n) F) =
      fun z : HVertex (Fin r) V => zoomLevel (0 + r) n F (Fin.append P z) := by
  let hr : 0 + r = r := by omega
  let hlen : r + n = (0 + r) + n := by omega
  have hzoom :
      zoomLevel r n (recastTupleFunction hlen F) =
        recastTupleFunction hr.symm (zoomLevel (0 + r) n F) := by
    simpa [hlen, hr] using
      (zoomLevel_recastTupleFunction_rank_eq (r₁ := 0 + r) (r₂ := r) (n := n) hr F)
  rw [hzoom]
  funext z
  simp [recastTupleFunction, finTupleCast_eq_append_emptyPrefix P z]

/-- Casting a consed nonempty prefix into the corresponding appended prefix. -/
theorem finTupleCast_cons_append_tail_eq_append {s q : ℕ} {V : Type u}
    (A : Fin (s + 1) → V) (T : Fin q → V) :
    finTupleCast (by omega : (s + q) + 1 = (s + 1) + q)
        (Fin.cons (A 0) (Fin.append (Fin.tail A) T)) =
      Fin.append A T := by
  ext i
  refine Fin.addCases (m := s + 1) (n := q) (fun j => ?_) (fun k => ?_) i
  · refine Fin.cases ?_ ?_ j
    · have hidx :
          (Fin.cast (by omega : (s + 1) + q = (s + q) + 1)
              (Fin.castAdd q (0 : Fin (s + 1))) : Fin ((s + q) + 1)) = 0 := by
        ext
        simp
      simp [finTupleCast, Fin.append, hidx]
    · intro j
      have hidx :
          (Fin.cast (by omega : (s + 1) + q = (s + q) + 1)
              (Fin.castAdd q j.succ) : Fin ((s + q) + 1)) =
            (Fin.castAdd q j).succ := by
        ext
        simp
      simp [finTupleCast, Fin.append, hidx]
      rfl
  · have hidx :
        (Fin.cast (by omega : (s + 1) + q = (s + q) + 1)
            (Fin.natAdd (s + 1) k) : Fin ((s + q) + 1)) =
          (Fin.natAdd s k).succ := by
      ext
      simp [Fin.natAdd]
      omega
    simp [finTupleCast, Fin.append, hidx]

/--
Recasting the rank coordinate of a `zoomLevel` to split a nonempty appended
prefix into its head and tail.
-/
theorem zoomLevel_recast_cons_append_tail_eq_append {s m n : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin (((s + 1) + m) + n)) V → ℝ)
    (A : Fin (s + 1) → V) (T : Fin m → V) :
    zoomLevel ((s + m) + 1) n
        (recastTupleFunction (by omega : ((s + m) + 1) + n = ((s + 1) + m) + n) F)
        (Fin.cons (A 0) (Fin.append (Fin.tail A) T)) =
      zoomLevel ((s + 1) + m) n F (Fin.append A T) := by
  let hr : ((s + 1) + m) = ((s + m) + 1) := by omega
  let hlen : ((s + m) + 1) + n = ((s + 1) + m) + n := by omega
  have hzoom :
      zoomLevel ((s + m) + 1) n (recastTupleFunction hlen F) =
        recastTupleFunction hr.symm (zoomLevel ((s + 1) + m) n F) := by
    simpa [hlen, hr] using
      (zoomLevel_recastTupleFunction_rank_eq
        (r₁ := ((s + 1) + m)) (r₂ := ((s + m) + 1)) (n := n) hr F)
  rw [hzoom]
  simp [recastTupleFunction, finTupleCast_cons_append_tail_eq_append A T]

/-- Power arithmetic used in the crude `s ≥ 1` induction factor of Lemma 3.20. -/
theorem one_add_two_pow_pred_mul_le_two_pow_sq (r : ℕ) (hr : 0 < r) :
    1 + (2 : ℝ) ^ ((r - 1) * r) ≤ (2 : ℝ) ^ (r * r) := by
  have hone_le : 1 ≤ (2 : ℝ) ^ ((r - 1) * r) :=
    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hpow_nonneg : 0 ≤ (2 : ℝ) ^ ((r - 1) * r) := by
    positivity
  have htwo_le : (2 : ℝ) ≤ (2 : ℝ) ^ r := by
    cases r with
    | zero =>
        omega
    | succ k =>
        rw [pow_succ]
        have hk : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        nlinarith
  have hexp : r * r = (r - 1) * r + r := by
    cases r with
    | zero =>
        omega
    | succ k =>
        simp
        ring
  rw [hexp, pow_add]
  nlinarith

/--
The crude beta-count factor used in the `s ≥ 1` induction step of TR18-006 Lemma 3.20: for
`r > 0`, `(1 + β_{r-1,r} / β_{r-1,r-1}²)(1 + β_{r-1,r}) ≤ 2^(2r²)`.

This formalizes the paper's estimates `β_{r-1,r-1} ≥ 1` and `β_{r-1,r} ≤ 2^(r(r-1))`, followed by
the coarser `(1 + β)² ≤ 2^(2r²)`.
-/
theorem lemma320_beta_induction_factor_le (r : ℕ) (hr : 0 < r) :
    (1 + ((beta (r - 1) r : ℕ) : ℝ) /
          (((beta (r - 1) (r - 1) : ℕ) : ℝ) ^ 2)) *
        (1 + ((beta (r - 1) r : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (2 * r * r) := by
  let b : ℝ := ((beta (r - 1) r : ℕ) : ℝ)
  let c : ℝ := ((beta (r - 1) (r - 1) : ℕ) : ℝ)
  have hb_nonneg : 0 ≤ b := by
    dsimp [b]
    exact_mod_cast Nat.zero_le (beta (r - 1) r)
  have hc_ge_one : 1 ≤ c := by
    dsimp [c]
    exact_mod_cast Nat.succ_le_of_lt (beta_pos_of_le le_rfl)
  have hc_sq_ge_one : 1 ≤ c ^ 2 := by
    nlinarith
  have hc_sq_pos : 0 < c ^ 2 := by
    nlinarith
  have hdiv : b / c ^ 2 ≤ b := by
    rw [div_le_iff₀ hc_sq_pos]
    have hmul : b * 1 ≤ b * c ^ 2 :=
      mul_le_mul_of_nonneg_left hc_sq_ge_one hb_nonneg
    nlinarith
  have hfirst : 1 + b / c ^ 2 ≤ 1 + b := by
    nlinarith
  have hone_add_b_nonneg : 0 ≤ 1 + b := by
    nlinarith
  have hfactor :
      (1 + b / c ^ 2) * (1 + b) ≤ (1 + b) * (1 + b) :=
    mul_le_mul_of_nonneg_right hfirst hone_add_b_nonneg
  have hbeta : b ≤ (2 : ℝ) ^ ((r - 1) * r) := by
    dsimp [b]
    exact_mod_cast beta_le_two_pow_mul (r - 1) r
  have hone_add_b_le : 1 + b ≤ (2 : ℝ) ^ (r * r) := by
    have hpow := one_add_two_pow_pred_mul_le_two_pow_sq r hr
    nlinarith
  have hsquare :
      (1 + b) * (1 + b) ≤ (2 : ℝ) ^ (r * r) * (2 : ℝ) ^ (r * r) :=
    mul_le_mul hone_add_b_le hone_add_b_le hone_add_b_nonneg (by positivity)
  calc
    (1 + ((beta (r - 1) r : ℕ) : ℝ) /
          (((beta (r - 1) (r - 1) : ℕ) : ℝ) ^ 2)) *
        (1 + ((beta (r - 1) r : ℕ) : ℝ))
        = (1 + b / c ^ 2) * (1 + b) := by
          rfl
    _ ≤ (1 + b) * (1 + b) := hfactor
    _ ≤ (2 : ℝ) ^ (r * r) * (2 : ℝ) ^ (r * r) := hsquare
    _ = (2 : ℝ) ^ (2 * r * r) := by
          have hexp : r * r + r * r = 2 * r * r := by
            ring
          rw [← pow_add, hexp]

/--
Exponent arithmetic for the `s ≥ 1` induction in TR18-006 Lemma 3.20: the
constant `C_{s,r}` absorbs `C_{s-1,r-1}` times the crude beta factor.
-/
theorem lemma320_induction_exponent_step_le (s r : ℕ) (hs : 0 < s) :
    2 * (s - 1) * (r - 1) * (r - 1) + 4 * (r - 1) * (r - 1) + 2 * r * r ≤
      2 * s * r * r + 4 * r * r := by
  have hs_pred : s - 1 + 1 = s := Nat.succ_pred_eq_of_pos hs
  have hsq : (r - 1) * (r - 1) ≤ r * r :=
    Nat.mul_le_mul (Nat.sub_le r 1) (Nat.sub_le r 1)
  have hsq_two :
      2 * (s - 1) * ((r - 1) * (r - 1)) ≤ 2 * (s - 1) * (r * r) :=
    Nat.mul_le_mul_left (2 * (s - 1)) hsq
  have hsq_four : 4 * ((r - 1) * (r - 1)) ≤ 4 * (r * r) :=
    Nat.mul_le_mul_left 4 hsq
  nlinarith

/--
The paper constant `2^(2sr²+4r²)` is stable under one `s ≥ 1` induction
step after paying the crude beta factor `2^(2r²)`.
-/
theorem lemma320_induction_constant_step_le (s r : ℕ) (hs : 0 < s) :
    (2 : ℝ) ^ (2 * (s - 1) * (r - 1) * (r - 1) + 4 * (r - 1) * (r - 1)) *
        (2 : ℝ) ^ (2 * r * r) ≤
      (2 : ℝ) ^ (2 * s * r * r + 4 * r * r) := by
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (lemma320_induction_exponent_step_le s r hs)

/--
Combined arithmetic close for the `s ≥ 1` induction step of TR18-006
Lemma 3.20: the lower-rank constant times the beta/Cauchy factor is bounded by
the next paper constant.
-/
theorem lemma320_induction_beta_constant_le (s r : ℕ) (hs : 0 < s) (hr : 0 < r) :
    (2 : ℝ) ^ (2 * (s - 1) * (r - 1) * (r - 1) + 4 * (r - 1) * (r - 1)) *
        ((1 + ((beta (r - 1) r : ℕ) : ℝ) /
            (((beta (r - 1) (r - 1) : ℕ) : ℝ) ^ 2)) *
          (1 + ((beta (r - 1) r : ℕ) : ℝ))) ≤
      (2 : ℝ) ^ (2 * s * r * r + 4 * r * r) := by
  have hfactor := lemma320_beta_induction_factor_le r hr
  have hconst := lemma320_induction_constant_step_le s r hs
  have hprev_nonneg :
      0 ≤ (2 : ℝ) ^
        (2 * (s - 1) * (r - 1) * (r - 1) + 4 * (r - 1) * (r - 1)) := by
    positivity
  calc
    (2 : ℝ) ^ (2 * (s - 1) * (r - 1) * (r - 1) + 4 * (r - 1) * (r - 1)) *
        ((1 + ((beta (r - 1) r : ℕ) : ℝ) /
            (((beta (r - 1) (r - 1) : ℕ) : ℝ) ^ 2)) *
          (1 + ((beta (r - 1) r : ℕ) : ℝ)))
        ≤ (2 : ℝ) ^ (2 * (s - 1) * (r - 1) * (r - 1) +
            4 * (r - 1) * (r - 1)) *
          (2 : ℝ) ^ (2 * r * r) := by
          exact mul_le_mul_of_nonneg_left hfactor hprev_nonneg
    _ ≤ (2 : ℝ) ^ (2 * s * r * r + 4 * r * r) := hconst

/--
Exponent arithmetic for the positive-`s` Lemma 3.20 step with the exact
one-coordinate ambient-denominator loss included.
-/
theorem lemma320_induction_exponent_step_with_denominator_loss_le (s t p q : ℕ) :
    let r₀ : ℕ := s + (t + (p + q))
    2 * s * r₀ * r₀ + 4 * r₀ * r₀ + 2 * (r₀ + 1) * (r₀ + 1) +
        (t + 2 * p + q) ≤
      2 * (s + 1) * (r₀ + 1) * (r₀ + 1) + 4 * (r₀ + 1) * (r₀ + 1) := by
  intro r₀
  have hc : t + 2 * p + q ≤ 2 * r₀ := by
    dsimp [r₀]
    omega
  nlinarith

/--
The positive-`s` Lemma 3.20 induction constant absorbs both the crude beta
Cauchy factor and the one-coordinate denominator loss.
-/
theorem lemma320_induction_beta_constant_with_denominator_loss_le (s t p q : ℕ) :
    let r₀ : ℕ := s + (t + (p + q))
    (2 : ℝ) ^ (2 * s * r₀ * r₀ + 4 * r₀ * r₀) *
        ((1 + ((beta r₀ (r₀ + 1) : ℕ) : ℝ) /
            (((beta r₀ r₀ : ℕ) : ℝ) ^ 2)) *
          (1 + ((beta r₀ (r₀ + 1) : ℕ) : ℝ))) *
        (2 : ℝ) ^ (t + 2 * p + q) ≤
      (2 : ℝ) ^ (2 * (s + 1) * (r₀ + 1) * (r₀ + 1) +
        4 * (r₀ + 1) * (r₀ + 1)) := by
  intro r₀
  have hfactor := lemma320_beta_induction_factor_le (r₀ + 1) (Nat.succ_pos r₀)
  have hprev_nonneg : 0 ≤ (2 : ℝ) ^ (2 * s * r₀ * r₀ + 4 * r₀ * r₀) := by
    positivity
  have hpow_loss_nonneg : 0 ≤ (2 : ℝ) ^ (t + 2 * p + q) := by
    positivity
  have hstep :
      (2 : ℝ) ^ (2 * s * r₀ * r₀ + 4 * r₀ * r₀) *
          ((1 + ((beta r₀ (r₀ + 1) : ℕ) : ℝ) /
              (((beta r₀ r₀ : ℕ) : ℝ) ^ 2)) *
            (1 + ((beta r₀ (r₀ + 1) : ℕ) : ℝ))) *
          (2 : ℝ) ^ (t + 2 * p + q) ≤
        (2 : ℝ) ^ (2 * s * r₀ * r₀ + 4 * r₀ * r₀) *
          (2 : ℝ) ^ (2 * (r₀ + 1) * (r₀ + 1)) *
          (2 : ℝ) ^ (t + 2 * p + q) := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hfactor hprev_nonneg) hpow_loss_nonneg
  have hexp :
      2 * s * r₀ * r₀ + 4 * r₀ * r₀ + 2 * (r₀ + 1) * (r₀ + 1) +
          (t + 2 * p + q) ≤
        2 * (s + 1) * (r₀ + 1) * (r₀ + 1) + 4 * (r₀ + 1) * (r₀ + 1) :=
    lemma320_induction_exponent_step_with_denominator_loss_le s t p q
  have hpow :
      (2 : ℝ) ^ (2 * s * r₀ * r₀ + 4 * r₀ * r₀) *
          (2 : ℝ) ^ (2 * (r₀ + 1) * (r₀ + 1)) *
          (2 : ℝ) ^ (t + 2 * p + q) ≤
        (2 : ℝ) ^ (2 * (s + 1) * (r₀ + 1) * (r₀ + 1) +
          4 * (r₀ + 1) * (r₀ + 1)) := by
    calc
      (2 : ℝ) ^ (2 * s * r₀ * r₀ + 4 * r₀ * r₀) *
          (2 : ℝ) ^ (2 * (r₀ + 1) * (r₀ + 1)) *
          (2 : ℝ) ^ (t + 2 * p + q)
          = (2 : ℝ) ^ (2 * s * r₀ * r₀ + 4 * r₀ * r₀ +
              2 * (r₀ + 1) * (r₀ + 1) + (t + 2 * p + q)) := by
            rw [← pow_add, ← pow_add]
      _ ≤ (2 : ℝ) ^ (2 * (s + 1) * (r₀ + 1) * (r₀ + 1) +
          4 * (r₀ + 1) * (r₀ + 1)) := by
            exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
  exact hstep.trans hpow

/--
The finset of full-row-rank maps whose row space avoids the first basis vector, used in the final
Lemma 3.8 correction, has at most `β_{d,r+1}` elements.
-/
theorem card_fullRowRankMapsAvoidingFirstBasisVector_le_beta (d r : ℕ) :
    ((fullRowRankMapsAvoidingFirstBasisVector d r).card : ℝ) ≤
      ((beta d (r + 1) : ℕ) : ℝ) := by
  exact_mod_cast
    (Finset.card_le_univ (s := fullRowRankMapsAvoidingFirstBasisVector d r))

/-- Exponent arithmetic for the coarse final constant in TR18-006 Lemma 3.20. -/
theorem lemma320_final_exponent_le (s r : ℕ) (hsr : s ≤ r) :
    2 * s * r * r + 4 * r * r ≤ 6 * r * r * r := by
  by_cases hr : r = 0
  · simp [hr]
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    have hr_one : 1 ≤ r := Nat.succ_le_of_lt hrpos
    have hterm1 : 2 * s * r * r ≤ 2 * r * r * r := by
      calc
        2 * s * r * r = (2 * r * r) * s := by
          ring
        _ ≤ (2 * r * r) * r := Nat.mul_le_mul_left (2 * r * r) hsr
        _ = 2 * r * r * r := by
          ring
    have hterm2 : 4 * r * r ≤ 4 * r * r * r := by
      calc
        4 * r * r = (4 * r * r) * 1 := by
          ring
        _ ≤ (4 * r * r) * r := Nat.mul_le_mul_left (4 * r * r) hr_one
        _ = 4 * r * r * r := by
          ring
    calc
      2 * s * r * r + 4 * r * r ≤ 2 * r * r * r + 4 * r * r * r := by
        exact Nat.add_le_add hterm1 hterm2
      _ = 6 * r * r * r := by
        ring

/--
The paper's Lemma 3.20 constant `2^(2sr²+4r²)` is at most the coarser displayed `2^(6r³)` whenever
the fixed-prefix length satisfies `s ≤ r`.
-/
theorem lemma320_constant_le_final (s r : ℕ) (hsr : s ≤ r) :
    (2 : ℝ) ^ (2 * s * r * r + 4 * r * r) ≤
      (2 : ℝ) ^ (6 * r * r * r) := by
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (lemma320_final_exponent_le s r hsr)

end Grassmann.Pseudorandom
