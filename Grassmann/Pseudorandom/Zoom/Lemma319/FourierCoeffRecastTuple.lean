import Grassmann.Pseudorandom.Zoom.RestrictedSums
import Grassmann.Pseudorandom.Zoom.LevelFourierSupport
import Grassmann.Pseudorandom.Zoom.Lemma318
import Grassmann.Pseudorandom.Zoom.OutFourierBounds

/-!
# Fourier coefficients of recast tuples

Fourier coefficients, `H`-pseudorandomness, spans and zoom levels commute with recasting the
length of the coordinate tuple along an equality of lengths. With these, the file proves the
`j = 0` base case of Lemma 3.19 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), both with the sharper ratio `2^(r*r) / 2^(r*(r+n))` and
with the paper's coarse constant `2^(4r²)`, and the `j = 1` estimate for a single nonzero tail
character in the form used by the induction of Lemma 3.19.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe u

/-- Fourier coefficients commute with recasting tuple-coordinate length. -/
theorem fourierCoeff_recastTupleFunction {m l : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (h : m = l) (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (T : Fin m → V) :
    fourierCoeff B (recastTupleFunction h F) T =
      fourierCoeff B F (finTupleCast h T) := by
  cases h
  rfl

/-- `H`-pseudorandomness commutes with recasting tuple-coordinate length. -/
theorem _root_.Grassmann.HPseudorandom.recastTupleFunction {m l r : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (h : m = l) {F : HVertex (Fin l) V → ℝ} {eps : ℝ}
    (hF : HPseudorandom F r eps) :
    HPseudorandom (recastTupleFunction h F) r eps := by
  cases h
  exact hF

/-- Recasting tuple-coordinate length preserves the span of a frequency tuple. -/
theorem span_range_finTupleCast {m l : ℕ} {V : Type u}
    [AddCommGroup V] [Module F2 V] (h : m = l) (T : Fin m → V) :
    Submodule.span F2 (Set.range (finTupleCast h T)) =
      Submodule.span F2 (Set.range T) := by
  cases h
  rfl

/--
The span of a prefix together with one distinguished tail character is the span
of the same prefix with that character consed in front.
-/
theorem span_range_append_single_tail_frequency {r n : ℕ} {V : Type u}
    [AddCommGroup V] [Module F2 V] (A : V) (T : Fin r → V) (target : Fin n) :
    Submodule.span F2 (Set.range (Fin.append T (Pi.single target A))) =
      Submodule.span F2 (Set.range (Fin.cons A T)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨i, rfl⟩
    refine Fin.addCases (m := r) (n := n) (fun j => ?_) (fun j => ?_) i
    · exact Submodule.subset_span ⟨j.succ, by simp⟩
    · by_cases hj : j = target
      · rw [hj]
        have hval :
            Fin.append T (Pi.single target A) (Fin.natAdd r target) = A := by
          simp
        rw [hval]
        exact Submodule.subset_span (Set.mem_range_self (0 : Fin (r + 1)))
      · have hval :
            Fin.append T (Pi.single target A) (Fin.natAdd r j) = 0 := by
          rw [Fin.append_right]
          rw [Pi.single_eq_of_ne hj]
        rw [hval]
        simp
  · apply Submodule.span_le.mpr
    rintro v ⟨i, rfl⟩
    refine Fin.cases ?_ ?_ i
    · exact Submodule.subset_span ⟨Fin.natAdd r target, by simp⟩
    · intro j
      exact Submodule.subset_span ⟨Fin.castAdd n j, by simp⟩

/-- Recasting the rank coordinate of a `zoomLevel` along a length equality. -/
theorem zoomLevel_recastTupleFunction_rank_eq {r₁ r₂ n : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (hr : r₁ = r₂) (F : HVertex (Fin (r₁ + n)) V → ℝ) :
    zoomLevel r₂ n (recastTupleFunction (by rw [hr]) F) =
      recastTupleFunction hr.symm (zoomLevel r₁ n F) := by
  cases hr
  rfl

/-- Casting a cons tuple to the `1 + q` append convention. -/
theorem finTupleCast_cons_eq_append_one {q : ℕ} {V : Type u}
    (P : Fin 1 → V) (T : Fin q → V) :
    finTupleCast (by omega : q + 1 = 1 + q) (Fin.cons (P 0) T) =
      Fin.append P T := by
  ext k
  refine Fin.addCases (m := 1) (n := q) (fun i => ?_) (fun j => ?_) k
  · fin_cases i
    have hidx :
        (Fin.cast (by omega : 1 + q = q + 1) (Fin.castAdd q (0 : Fin 1)) :
            Fin (q + 1)) = 0 := by
      ext
      simp
    simp [finTupleCast, hidx]
  · have hidx :
        (Fin.cast (by omega : 1 + q = q + 1) (Fin.natAdd 1 j) : Fin (q + 1)) =
          j.succ := by
      ext
      simp [Fin.natAdd]
      omega
    simp [finTupleCast, hidx]

/-- Casting a two-coordinate appended prefix to the `Fin.cons` convention. -/
theorem finTupleCast_append_two_eq_cons_append_one {q : ℕ} {V : Type u}
    (P : Fin 2 → V) (T : Fin q → V) :
    finTupleCast (by omega : 2 + q = (1 + q) + 1) (Fin.append P T) =
      Fin.cons (P 0) (Fin.append (fun i : Fin 1 => P i.succ) T) := by
  ext k
  refine Fin.cases ?_ ?_ k
  · change Fin.append P T (Fin.castAdd q (0 : Fin 2)) = P 0
    simp
  · intro k
    refine Fin.addCases (m := 1) (n := q) (fun i => ?_) (fun j => ?_) k
    · have hidx :
          (Fin.cast (by omega : (1 + q) + 1 = 2 + q)
            (Fin.castAdd q i).succ : Fin (2 + q)) =
              Fin.castAdd q i.succ := by
        ext
        simp
      simp [finTupleCast, hidx]
    · have hidx :
          (Fin.cast (by omega : (1 + q) + 1 = 2 + q)
            (Fin.natAdd 1 j).succ : Fin (2 + q)) =
              Fin.natAdd 2 j := by
        ext
        simp [Fin.natAdd]
        omega
      simp [finTupleCast, hidx]

/--
Casting an appended tuple with successor prefix length gives the native
`Fin.cons` view used by the fixed-prefix induction.
-/
theorem finTupleCast_append_succ_prefix_eq_cons_append {s t : ℕ} {V : Type u}
    (P : HVertex (Fin (s + 1)) V) (T : HVertex (Fin t) V) :
    finTupleCast (by omega : (s + 1) + t = (s + t) + 1) (Fin.append P T) =
      Fin.cons (P 0) (Fin.append (fun i : Fin s => P i.succ) T) := by
  ext k
  refine Fin.cases ?_ ?_ k
  · change Fin.append P T (Fin.castAdd t (0 : Fin (s + 1))) = P 0
    simp
  · intro k
    refine Fin.addCases (m := s) (n := t) (fun i => ?_) (fun j => ?_) k
    · have hidx :
          (Fin.cast (by omega : (s + t) + 1 = (s + 1) + t)
            (Fin.castAdd t i).succ : Fin ((s + 1) + t)) =
              Fin.castAdd t i.succ := by
        ext
        simp
      simp [finTupleCast, hidx]
    · have hidx :
          (Fin.cast (by omega : (s + t) + 1 = (s + 1) + t)
            (Fin.natAdd s j).succ : Fin ((s + 1) + t)) =
              Fin.natAdd (s + 1) j := by
        ext
        simp [Fin.natAdd]
        omega
      simp [finTupleCast, hidx]

/--
Fourier coefficients of a zoom level are compatible with viewing a successor
fixed prefix either as an appended prefix or as a first character plus a tail
prefix.
-/
theorem fourierCoeff_zoomLevel_append_succPrefix_eq_cons_recast
    {p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin (((p + 1) + q) + n)) V → ℝ)
    (P : Fin (p + 1) → V) (T : Fin q → V) :
    let hlen : ((p + q) + 1) + n = ((p + 1) + q) + n := by omega
    fourierCoeff B (zoomLevel ((p + 1) + q) n F) (Fin.append P T) =
      fourierCoeff B (zoomLevel ((p + q) + 1) n (recastTupleFunction hlen F))
        (Fin.cons (P 0) (Fin.append (fun i : Fin p => P i.succ) T)) := by
  classical
  let hlen : ((p + q) + 1) + n = ((p + 1) + q) + n := by omega
  let hrank : (p + 1) + q = (p + q) + 1 := by omega
  let F0 : HVertex (Fin (((p + q) + 1) + n)) V → ℝ := recastTupleFunction hlen F
  have hfun :
      zoomLevel ((p + q) + 1) n F0 =
        recastTupleFunction hrank.symm (zoomLevel ((p + 1) + q) n F) := by
    dsimp [F0, hlen, hrank]
    exact zoomLevel_recastTupleFunction_rank_eq (r₁ := (p + 1) + q)
      (r₂ := (p + q) + 1) (n := n) (by omega) F
  have hfun' :
      zoomLevel ((p + 1) + q) n F =
        recastTupleFunction hrank (zoomLevel ((p + q) + 1) n F0) := by
    rw [hfun]
    rw [recastTupleFunction_recastTupleFunction]
    simp
  dsimp only
  calc
    fourierCoeff B (zoomLevel ((p + 1) + q) n F) (Fin.append P T)
        = fourierCoeff B (recastTupleFunction hrank (zoomLevel ((p + q) + 1) n F0))
            (Fin.append P T) := by
          rw [hfun']
    _ = fourierCoeff B (zoomLevel ((p + q) + 1) n F0)
          (finTupleCast hrank (Fin.append P T)) := by
          rw [fourierCoeff_recastTupleFunction hrank]
    _ = fourierCoeff B (zoomLevel ((p + q) + 1) n F0)
          (Fin.cons (P 0) (Fin.append (fun i : Fin p => P i.succ) T)) := by
          rw [finTupleCast_append_succ_prefix_eq_cons_append (s := p) (t := q) P T]

/-- Recursive zoom levels are supported entirely on their top Fourier rank. -/
theorem fourierLevel_zoomLevel_eq_self {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F) :
    fourierLevel B (zoomLevel r n F) r = zoomLevel r n F := by
  classical
  apply eq_of_fourierCoeff_eq B hB
  intro T
  by_cases hT : frequencyRank T = r
  · rw [fourierCoeff_fourierLevel_of_rank B hB (zoomLevel r n F) r T hT]
  · rw [fourierCoeff_fourierLevel_eq_zero_of_rank_ne B hB (zoomLevel r n F) r T hT]
    have hTlt : frequencyRank T < r := by
      have hle := frequencyRank_le_card T
      simp at hle
      omega
    rw [fourierCoeff_zoomLevel_eq_zero_of_frequencyRank_lt B hF hTlt]

/--
The `j = 0` base case of TR18-006 Lemma 3.19, with the sharper ratio constant.

For a basis-invariant `0/1`-valued `F` that is `(r, eps)`-`H`-pseudorandom, with `n > 0`, the
rank-`r` Fourier mass of the zoom level `zoomLevel r n F` is at most
`2^(r*r) / 2^(r*ell) * eps`, where `ell = r + n`.
-/
theorem sum_fourierCoeff_zoomLevel_rank_sq_le_pow_ratio_mul_eps
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (hrn : r < r + n) (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F r eps) (h01 : ∀ x, F x = 0 ∨ F x = 1) :
    (∑ T : {T : Fin r → V // frequencyRank T = r},
        (fourierCoeff B (zoomLevel r n F) T.1) ^ 2) ≤
      ((2 : ℝ) ^ (r * r) / (2 : ℝ) ^ (r * (r + n))) * eps := by
  classical
  let G : HVertex (Fin r) V → ℝ := zoomLevel r n F
  let H : HVertex (Fin (r + n)) V → ℝ :=
    FullRowRankMap.averageLift (κ := Fin r) (ι := Fin (r + n)) (V := V)
      (fourierLevel B G r)
  have htransport :
      (∑ T : {T : Fin r → V // frequencyRank T = r},
          (fourierCoeff B G T.1) ^ 2) ≤
        ((2 : ℝ) ^ (r * r) / (2 : ℝ) ^ (r * (r + n))) *
          ∑ S : {S : Fin (r + n) → V // frequencyRank S = r},
            (fourierCoeff B H S.1) ^ 2 := by
    dsimp [H, G]
    exact FullRowRankMap.sum_fourierCoeff_sq_le_pow_ratio_mul_sum_averageLift_fourierLevel_coeff_sq
      (V := V) hrn B hB (zoomLevel_basisInvariant hF)
  have hH :
      H = fourierLevel B F r := by
    dsimp [H, G]
    rw [fourierLevel_zoomLevel_eq_self B hB hF]
    exact averageLift_zoomLevel_eq_fourierLevel B hB hF
  have htarget :
      (∑ S : {S : Fin (r + n) → V // frequencyRank S = r},
          (fourierCoeff B H S.1) ^ 2) =
        Probability.avg (fun x : HVertex (Fin (r + n)) V => (fourierLevel B F r x) ^ 2) := by
    rw [hH]
    calc
      (∑ S : {S : Fin (r + n) → V // frequencyRank S = r},
          (fourierCoeff B (fourierLevel B F r) S.1) ^ 2)
          = ∑ S : {S : Fin (r + n) → V // frequencyRank S = r},
              (fourierCoeff B F S.1) ^ 2 := by
            apply Finset.sum_congr rfl
            intro S _
            rw [fourierCoeff_fourierLevel_of_rank B hB F r S.1 S.2]
      _ = Probability.avg (fun x : HVertex (Fin (r + n)) V =>
            (fourierLevel B F r x) ^ 2) := by
            rw [avg_fourierLevel_sq_eq_sum_fourierCoeff_sq B hB F r]
  have hlevel_le :
      Probability.avg (fun x : HVertex (Fin (r + n)) V => (fourierLevel B F r x) ^ 2) ≤
        Probability.avg (fun x : HVertex (Fin (r + n)) V => F x ^ 2) := by
    exact avg_fourierLevel_sq_le_avg_sq B hB F
      ⟨r, by
        simp⟩
  have hdensity :
      Probability.avg (fun x : HVertex (Fin (r + n)) V => F x ^ 2) ≤ eps :=
    HPseudorandom.avg_sq_le_eps_of_forall_eq_zero_or_one hpr h01
  calc
    (∑ T : {T : Fin r → V // frequencyRank T = r},
        (fourierCoeff B (zoomLevel r n F) T.1) ^ 2)
        = ∑ T : {T : Fin r → V // frequencyRank T = r},
            (fourierCoeff B G T.1) ^ 2 := by
          rfl
    _ ≤ ((2 : ℝ) ^ (r * r) / (2 : ℝ) ^ (r * (r + n))) *
          ∑ S : {S : Fin (r + n) → V // frequencyRank S = r},
            (fourierCoeff B H S.1) ^ 2 := htransport
    _ = ((2 : ℝ) ^ (r * r) / (2 : ℝ) ^ (r * (r + n))) *
          Probability.avg (fun x : HVertex (Fin (r + n)) V => (fourierLevel B F r x) ^ 2) := by
          rw [htarget]
    _ ≤ ((2 : ℝ) ^ (r * r) / (2 : ℝ) ^ (r * (r + n))) *
          Probability.avg (fun x : HVertex (Fin (r + n)) V => F x ^ 2) := by
          exact mul_le_mul_of_nonneg_left hlevel_le (by positivity)
    _ ≤ ((2 : ℝ) ^ (r * r) / (2 : ℝ) ^ (r * (r + n))) * eps := by
          exact mul_le_mul_of_nonneg_left hdensity (by positivity)

/--
The unrestricted square-sum over `r` frequency coordinates equals the rank-`r`
sum, since every rank-defective zoom-level coefficient vanishes.
-/
theorem sum_fourierCoeff_zoomLevel_sq_eq_rank_sum {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F) :
    (∑ T : Fin r → V, (fourierCoeff B (zoomLevel r n F) T) ^ 2) =
      ∑ T : {T : Fin r → V // frequencyRank T = r},
        (fourierCoeff B (zoomLevel r n F) T.1) ^ 2 := by
  classical
  let pred : (Fin r → V) → Prop := fun T => frequencyRank T = r
  calc
    (∑ T : Fin r → V, (fourierCoeff B (zoomLevel r n F) T) ^ 2)
        = ∑ T : Fin r → V,
            if pred T then (fourierCoeff B (zoomLevel r n F) T) ^ 2 else 0 := by
          apply Finset.sum_congr rfl
          intro T _
          by_cases hT : pred T
          · simp [hT]
          · have hTlt : frequencyRank T < r := by
              have hle := frequencyRank_le_card T
              simp at hle
              omega
            rw [ite_eq_right hT]
            rw [fourierCoeff_zoomLevel_eq_zero_of_frequencyRank_lt B hF hTlt]
            simp
    _ = ∑ T : {T : Fin r → V // pred T},
        (fourierCoeff B (zoomLevel r n F) T.1) ^ 2 := by
          rw [← Finset.sum_filter]
          rw [← Finset.sum_subtype_eq_sum_filter]
          have hfinset :
              Finset.subtype pred (Finset.univ : Finset (Fin r → V)) =
                (Finset.univ : Finset {T : Fin r → V // pred T}) := by
            ext T
            simp [pred]
          rw [hfinset]

/--
The `j = 0` base case of TR18-006 Lemma 3.19 in the paper's unrestricted
frequency-sum form, again with the sharper beta-ratio constant.
-/
theorem sum_all_fourierCoeff_zoomLevel_sq_le_pow_ratio_mul_eps
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (hrn : r < r + n) (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F r eps) (h01 : ∀ x, F x = 0 ∨ F x = 1) :
    (∑ T : Fin r → V, (fourierCoeff B (zoomLevel r n F) T) ^ 2) ≤
      ((2 : ℝ) ^ (r * r) / (2 : ℝ) ^ (r * (r + n))) * eps := by
  rw [sum_fourierCoeff_zoomLevel_sq_eq_rank_sum B hF]
  exact sum_fourierCoeff_zoomLevel_rank_sq_le_pow_ratio_mul_eps
    hrn B hB hF hpr h01

/--
The `j = 0` base case of TR18-006 Lemma 3.19 with the paper's coarse
`2^(4r²)` numerator.  The sharper beta-ratio theorem above implies this
normalization directly for indicator functions.
-/
theorem sum_all_fourierCoeff_zoomLevel_sq_le_paper_mul_eps
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (hrn : r < r + n) (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F r eps) (h01 : ∀ x, F x = 0 ∨ F x = 1) :
    (∑ T : Fin r → V, (fourierCoeff B (zoomLevel r n F) T) ^ 2) ≤
      ((2 : ℝ) ^ (4 * r * r) * eps) / (2 : ℝ) ^ (r * (r + n)) := by
  have heps_nonneg : 0 ≤ eps := by
    have havg_nonneg : 0 ≤ Probability.avg F := by
      apply Probability.avg_nonneg
      intro x
      rcases h01 x with hx | hx <;> simp [hx]
    exact havg_nonneg.trans hpr.avg_le_eps
  have hsharp :=
    sum_all_fourierCoeff_zoomLevel_sq_le_pow_ratio_mul_eps
      hrn B hB hF hpr h01
  have hpow :
      (2 : ℝ) ^ (r * r) ≤ (2 : ℝ) ^ (4 * r * r) := by
    apply pow_le_pow_right₀
    · norm_num
    · have hfactor : r ≤ 4 * r := by omega
      exact Nat.mul_le_mul_right r hfactor
  have hratio :
      ((2 : ℝ) ^ (r * r) / (2 : ℝ) ^ (r * (r + n))) * eps ≤
        ((2 : ℝ) ^ (4 * r * r) / (2 : ℝ) ^ (r * (r + n))) * eps := by
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hpow (by positivity)) heps_nonneg
  calc
    (∑ T : Fin r → V, (fourierCoeff B (zoomLevel r n F) T) ^ 2)
        ≤ ((2 : ℝ) ^ (r * r) / (2 : ℝ) ^ (r * (r + n))) * eps := hsharp
    _ ≤ ((2 : ℝ) ^ (4 * r * r) / (2 : ℝ) ^ (r * (r + n))) * eps := hratio
    _ = ((2 : ℝ) ^ (4 * r * r) * eps) / (2 : ℝ) ^ (r * (r + n)) := by
          ring

/--
The `j = 1` estimate for a single nonzero tail character `A`, bounded by the two lower `j = 0`
masses of Lemma 3.19.

Let `F` be basis-invariant, `0/1`-valued and `(r + 1, eps)`-`H`-pseudorandom, and `n > 0`. The
sum of squared coefficients of `F` at `Fin.append T (Pi.single target A)`, over prefixes `T`
independent together with `A`, is at most `zoomOutCrudeFactor r n` times the sum of two `j = 0`
bounds `2^r * 2^(4r²) eps / 2^(r(r+n))`: one for the zoom level of the restriction of `F` to the
hyperplane `orthogonalSubmodule B A`, one for the zero-tail ambient coefficients.
-/
theorem sum_fourierCoeff_single_tail_sq_le_j1_components
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B)
    {A : V} (hA : A ≠ 0) {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F (r + 1) eps) (h01 : ∀ x, F x = 0 ∨ F x = 1)
    (target : Fin n) (hn : 0 < n) :
    (∑ T : consIndependentFrequencies (r := r) A,
        (fourierCoeff B F (Fin.append T.1 (Pi.single target A))) ^ 2) ≤
      zoomOutCrudeFactor r n *
        (((2 ^ r : ℕ) : ℝ) *
            (((2 : ℝ) ^ (4 * r * r) * eps) / (2 : ℝ) ^ (r * (r + n))) +
          ((2 ^ r : ℕ) : ℝ) *
            (((2 : ℝ) ^ (4 * r * r) * eps) / (2 : ℝ) ^ (r * (r + n)))) := by
  classical
  let W : Submodule F2 V := orthogonalSubmodule B A
  let lowerBound : ℝ :=
    ((2 : ℝ) ^ (4 * r * r) * eps) / (2 : ℝ) ^ (r * (r + n))
  let submoduleZoomLevelSum : ℝ :=
    ∑ S : Fin r → W,
      (fourierCoeff (selfDualPairing W) (zoomLevel r n (submoduleTupleRestriction F W)) S) ^ 2
  let zeroTailSum : ℝ :=
    ∑ T : consIndependentFrequencies (r := r) A,
      (fourierCoeff B F (Fin.append T.1 (fun _ : Fin n => 0))) ^ 2
  have hrn : r < r + n := by omega
  have hbase := sum_fourierCoeff_single_tail_sq_le_crude_collapsed_submoduleZoomLevel
    hB hA hF target hn
  have hG : BasisInvariant (submoduleTupleRestriction F W) := by
    dsimp [W]
    exact submoduleTupleRestriction_basisInvariant hF (orthogonalSubmodule B A)
  have hprW : HPseudorandom (submoduleTupleRestriction F W) r eps := by
    dsimp [W]
    exact HPseudorandom.orthogonalRestriction_succ hB hA hpr
  have h01W : ∀ x : HVertex (Fin (r + n)) W,
      submoduleTupleRestriction F W x = 0 ∨ submoduleTupleRestriction F W x = 1 := by
    intro x
    exact h01 (fun i => ((x i : W) : V))
  have hsubmodule :
      submoduleZoomLevelSum ≤ lowerBound := by
    dsimp [submoduleZoomLevelSum, lowerBound, W]
    exact sum_all_fourierCoeff_zoomLevel_sq_le_paper_mul_eps
      hrn (selfDualPairing (orthogonalSubmodule B A))
      (selfDualPairing_orthogonal (orthogonalSubmodule B A)) hG hprW h01W
  have hzeroTail :
      zeroTailSum ≤ lowerBound := by
    have hbridge :
        zeroTailSum ≤
          ∑ S : Fin r → V, (fourierCoeff B (zoomLevel r n F) S) ^ 2 := by
      dsimp [zeroTailSum]
      exact sum_consIndependent_fourierCoeff_append_zero_sq_le_zoomLevel_sum hB hF
    have hprLower : HPseudorandom F r eps := hpr.mono_rank (Nat.le_succ r)
    have hfull :
        (∑ S : Fin r → V, (fourierCoeff B (zoomLevel r n F) S) ^ 2) ≤
          lowerBound := by
      dsimp [lowerBound]
      exact sum_all_fourierCoeff_zoomLevel_sq_le_paper_mul_eps
        hrn B hB hF hprLower h01
    exact hbridge.trans hfull
  have hpow_nonneg : 0 ≤ (((2 ^ r : ℕ) : ℝ)) := by
    exact_mod_cast Nat.zero_le (2 ^ r)
  have hinner :
      ((2 ^ r : ℕ) : ℝ) * submoduleZoomLevelSum +
          ((2 ^ r : ℕ) : ℝ) * zeroTailSum ≤
        ((2 ^ r : ℕ) : ℝ) * lowerBound +
          ((2 ^ r : ℕ) : ℝ) * lowerBound := by
    exact add_le_add
      (mul_le_mul_of_nonneg_left hsubmodule hpow_nonneg)
      (mul_le_mul_of_nonneg_left hzeroTail hpow_nonneg)
  calc
    (∑ T : consIndependentFrequencies (r := r) A,
        (fourierCoeff B F (Fin.append T.1 (Pi.single target A))) ^ 2)
        ≤ zoomOutCrudeFactor r n *
            (((2 ^ r : ℕ) : ℝ) * submoduleZoomLevelSum +
              ((2 ^ r : ℕ) : ℝ) * zeroTailSum) := by
          exact hbase
    _ ≤ zoomOutCrudeFactor r n *
          (((2 ^ r : ℕ) : ℝ) * lowerBound +
            ((2 ^ r : ℕ) : ℝ) * lowerBound) := by
          exact mul_le_mul_of_nonneg_left hinner (zoomOutCrudeFactor_nonneg r n)
    _ = zoomOutCrudeFactor r n *
        (((2 ^ r : ℕ) : ℝ) *
            (((2 : ℝ) ^ (4 * r * r) * eps) / (2 : ℝ) ^ (r * (r + n))) +
          ((2 ^ r : ℕ) : ℝ) *
            (((2 : ℝ) ^ (4 * r * r) * eps) / (2 : ℝ) ^ (r * (r + n)))) := by
          rfl

/--
The scalar arithmetic that collapses the two lower `j = 0` contributions in the
`j = 1` induction step into the paper's coarse constant.
-/
theorem zoomOutCrudeFactor_j1_components_le_paper (r n : ℕ) {eps : ℝ}
    (heps : 0 ≤ eps) :
    zoomOutCrudeFactor r n *
        (((2 ^ r : ℕ) : ℝ) *
            (((2 : ℝ) ^ (4 * r * r) * eps) / (2 : ℝ) ^ (r * (r + n))) +
          ((2 ^ r : ℕ) : ℝ) *
            (((2 : ℝ) ^ (4 * r * r) * eps) / (2 : ℝ) ^ (r * (r + n)))) ≤
      (((2 : ℝ) ^ (4 * (r + 1) * (r + 1)) * eps) /
        (2 : ℝ) ^ ((r + 2) * (r + n))) := by
  have hpow :
      (2 : ℝ) ^ (4 * r * r + (2 * r + 4)) ≤
        (2 : ℝ) ^ (4 * (r + 1) * (r + 1)) := by
    apply pow_le_pow_right₀
    · norm_num
    · nlinarith [sq_nonneg (r : ℤ)]
  have hcomponent :
      zoomOutCrudeFactor r n *
          (((2 ^ r : ℕ) : ℝ) *
              (((2 : ℝ) ^ (4 * r * r) * eps) / (2 : ℝ) ^ (r * (r + n))) +
            ((2 ^ r : ℕ) : ℝ) *
              (((2 : ℝ) ^ (4 * r * r) * eps) / (2 : ℝ) ^ (r * (r + n)))) =
        ((2 : ℝ) ^ (4 * r * r + (2 * r + 4)) * eps) /
          (2 : ℝ) ^ ((r + 2) * (r + n)) := by
    dsimp [zoomOutCrudeFactor]
    rw [Nat.cast_pow]
    rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num]
    field_simp [pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]
    ring_nf
  rw [hcomponent]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpow heps) (by positivity)

end Grassmann.Pseudorandom
