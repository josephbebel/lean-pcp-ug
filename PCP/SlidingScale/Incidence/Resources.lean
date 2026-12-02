import PCP.SlidingScale.Incidence.Repetition
import PCP.Repetition.ExpanderWalkHitter

/-!
# Exact resources of the repeated incidence test

The repetition of §6.1 of the column takes full `t`-tuples, so the degrees, alphabets and
vertex and edge counts of `incidenceRepeat` are `t`-th powers of those of the incidence game;
no parallel edge is discarded.  The file also bounds the number of repetitions needed for
error `ε` (`incidenceRepeat_count`, `t = O(log(1/ε))`) and the resulting sizes
(`row2_constant_power_bound`, `row2_size_power_bound`), as used in Table 1, row 2.
-/

namespace PCP.SlidingScale

open PCP.Dinur PCP.Dinur.ConstraintGraph
open PCP.Dinur.ConstraintGraph.MultisetPowering
open PCP Games
open scoped BigOperators
open Games.Rao

noncomputable section

variable {V S : Type*} [DecidableEq V] [DecidableEq S]

/-- The `t`-fold repetition is left-regular of degree `2 ^ t`. -/
theorem incidenceRepeat_leftRegular (G : ConstraintGraph V S) (hE : 0 < G.numEdges)
    (t : ℕ) : (incidenceRepeat G hE t).LeftRegular (2 ^ t) := by
  classical
  intro xs
  let e : {zs : Fin t → Dart G // (fun i => (zs i).1) = xs} ≃
      (∀ i : Fin t, {z : Dart G // z.1 = xs i}) :=
    (Equiv.subtypeEquivRight (fun _ => funext_iff)).trans
      (Equiv.subtypePiEquivPi (p := fun i (z : Dart G) => z.1 = xs i))
  change Fintype.card {zs : Fin t → Dart G // (fun i => (zs i).1) = xs} = _
  rw [Fintype.card_congr e, Fintype.card_pi]
  have hdeg := incidenceProjection_leftRegular G hE
  unfold ProjectionLabelCoverMultigraph.LeftRegular at hdeg
  change (∏ i : Fin t,
    Fintype.card {z : Dart G // (incidenceProjection G hE).left z = xs i}) = _
  simp only [hdeg, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- If the incidence game is right-regular of degree `d`, its `t`-fold repetition is
right-regular of degree `d ^ t`. -/
theorem incidenceRepeat_rightRegular (G : ConstraintGraph V S) (hE : 0 < G.numEdges)
    {d : ℕ} (hreg : (incidenceProjection G hE).RightRegular d) (t : ℕ) :
    (incidenceRepeat G hE t).RightRegular (d ^ t) := by
  classical
  intro vs
  let e : {zs : Fin t → Dart G // (fun i => dartSrc G (zs i)) = vs} ≃
      (∀ i : Fin t, {z : Dart G // dartSrc G z = vs i}) :=
    (Equiv.subtypeEquivRight (fun _ => funext_iff)).trans
      (Equiv.subtypePiEquivPi (p := fun i (z : Dart G) => dartSrc G z = vs i))
  change Fintype.card {zs : Fin t → Dart G // (fun i => dartSrc G (zs i)) = vs} = _
  rw [Fintype.card_congr e, Fintype.card_pi]
  unfold ProjectionLabelCoverMultigraph.RightRegular at hreg
  change (∏ i : Fin t,
    Fintype.card {z : Dart G // (incidenceProjection G hE).right z = vs i}) = _
  simp only [hreg, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

omit [DecidableEq V] [DecidableEq S] in
/-- For `t > 0`, the vertex and edge counts of the `t`-fold repetition (occurrence tuples,
vertex tuples and dart tuples) sum to at most the `t`-th power of the same sum for the
incidence game. -/
theorem incidenceRepeat_fullSize [Fintype V] (G : ConstraintGraph V S)
    {t : ℕ} (ht : 0 < t) :
    Fintype.card (Fin t → Occ G) + Fintype.card (Fin t → V) +
        Fintype.card (Fin t → Dart G) ≤
      (Fintype.card (Occ G) + Fintype.card V + Fintype.card (Dart G)) ^ t := by
  simp only [Fintype.card_fun, Fintype.card_fin]
  exact (Nat.add_le_add_right
    (pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) ht.ne') _).trans
      (pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) ht.ne')

/-- For fixed `0 < δ ≤ 1` there is one constant `C > 0` such that every error `0 < ε < 1` is
reached by some `t ≥ 1` repetitions, with `(1 - δ/2) ^ (α δ² t / 6) ≤ ε` and
`t ≤ C log(1/ε) + C`. -/
theorem incidenceRepeat_count {delta : ℝ} (hdelta : 0 < delta) (hdelta1 : delta ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ eps : ℝ, 0 < eps → eps < 1 →
      ∃ t : ℕ, 0 < t ∧
        (1 - delta / 2) ^ (raoTheorem2Alpha * delta ^ 2 * (t : ℝ) / 6) ≤ eps ∧
        (t : ℝ) ≤ C * Real.log (1 / eps) + C := by
  let b : ℝ := 1 - delta / 2
  let a : ℝ := raoTheorem2Alpha * delta ^ 2 / 6
  have hb : 0 < b := by dsimp [b]; linarith
  have hb1 : b < 1 := by dsimp [b]; linarith
  have ha : 0 < a := by
    dsimp [a]
    exact div_pos (mul_pos raoTheorem2Alpha_pos (sq_pos_of_pos hdelta)) (by norm_num)
  have htheta : 0 < b ^ a := Real.rpow_pos_of_pos hb a
  have htheta1 : b ^ a < 1 := Real.rpow_lt_one hb.le hb1 ha
  obtain ⟨C, hC, hchoose⟩ := exists_geometric_walkLength_uniform htheta htheta1
  refine ⟨C, hC, ?_⟩
  intro eps heps heps1
  obtain ⟨t, ht, hsmall, hbound⟩ := hchoose eps heps heps1.le
  refine ⟨t, ht, ?_, hbound⟩
  have hp : (1 - delta / 2) ^ (raoTheorem2Alpha * delta ^ 2 * (t : ℝ) / 6) =
      (b ^ a) ^ t := by
    rw [← Real.rpow_natCast (b ^ a) t, ← Real.rpow_mul hb.le]
    congr 1
    dsimp [a]
    ring
  rw [hp]
  calc
    (b ^ a) ^ t = (b ^ a) ^ (t - 1) * b ^ a := by
      rw [← pow_succ]
      congr 1
      omega
    _ ≤ (b ^ a) ^ (t - 1) :=
      mul_le_of_le_one_right (pow_nonneg htheta.le _) htheta1.le
    _ ≤ eps := hsmall

/-- If `a ≥ 1`, `x > 0` and `t ≤ C log x + C`, then `a ^ t ≤ a ^ C · x ^ (C log a)`: a fixed
base raised to a logarithmic number of repetitions is polynomial in `x` (here `x = 1/ε`). -/
theorem row2_constant_power_bound {a C x : ℝ} (ha : 1 ≤ a) (hx : 0 < x)
    {t : ℕ} (ht : (t : ℝ) ≤ C * Real.log x + C) :
    a ^ t ≤ a ^ C * x ^ (C * Real.log a) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  calc
    a ^ t ≤ a ^ (C * Real.log x + C) := by
      rw [← Real.rpow_natCast a t]
      exact Real.rpow_le_rpow_of_exponent_le ha ht
    _ = a ^ C * x ^ (C * Real.log a) := by
      rw [Real.rpow_def_of_pos ha0, Real.rpow_def_of_pos ha0,
        Real.rpow_def_of_pos hx, ← Real.exp_add]
      congr 1
      ring

/-- For constants `K, p, C > 0` there is `D > 0` with `⌈(K n^p)^t⌉ ≤ n ^ (D log x + D)` whenever
`n ≥ 2`, `x ≥ 1` and `t ≤ C log x + C`: with `x = 1/ε`, the repeated graph has size
`n ^ O(log(1/ε))`, the size scale of Table 1, row 2. -/
theorem row2_size_power_bound (K p C : ℝ) (hK : 0 < K) (hp : 0 < p) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n t : ℕ) (x : ℝ), 2 ≤ n → 1 ≤ x →
      (t : ℝ) ≤ C * Real.log x + C →
      (⌈(K * (n : ℝ) ^ p) ^ t⌉₊ : ℝ) ≤ (n : ℝ) ^ (D * Real.log x + D) := by
  let M := max K 1
  have hM : 1 ≤ M := le_max_right _ _
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let r := Real.log M / Real.log 2
  have hr : 0 ≤ r := div_nonneg (Real.log_nonneg hM) (Real.log_pos (by norm_num)).le
  let q := p + r
  have hq : 0 < q := add_pos_of_pos_of_nonneg hp hr
  refine ⟨q * C + 1, by positivity, ?_⟩
  intro n t x hn hx ht
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hxlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hMn : M ≤ (n : ℝ) ^ r := by
    calc
      M = (2 : ℝ) ^ r := by
        exact (Real.rpow_logb (by norm_num) (by norm_num) hM0).symm
      _ ≤ (n : ℝ) ^ r := Real.rpow_le_rpow (by norm_num) hnR hr
  have hbase : K * (n : ℝ) ^ p ≤ (n : ℝ) ^ q := by
    calc
      K * (n : ℝ) ^ p ≤ (n : ℝ) ^ r * (n : ℝ) ^ p :=
        mul_le_mul_of_nonneg_right ((le_max_left K 1).trans hMn) (by positivity)
      _ = (n : ℝ) ^ q := by rw [← Real.rpow_add hn0]; congr 1; dsimp [q]; ring
  have hpower : (K * (n : ℝ) ^ p) ^ t ≤
      (n : ℝ) ^ (q * C * Real.log x + q * C) := by
    calc
      (K * (n : ℝ) ^ p) ^ t ≤ ((n : ℝ) ^ q) ^ t :=
        pow_le_pow_left₀ (by positivity) hbase t
      _ = (n : ℝ) ^ (q * (t : ℝ)) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ q) t, ← Real.rpow_mul hn0.le]
      _ ≤ (n : ℝ) ^ (q * C * Real.log x + q * C) := by
        apply Real.rpow_le_rpow_of_exponent_le hn1
        nlinarith [mul_le_mul_of_nonneg_left ht hq.le]
  let z := (n : ℝ) ^ (q * C * Real.log x + q * C)
  have hz : 1 ≤ z := Real.one_le_rpow hn1 (by positivity)
  have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ (K * (n : ℝ) ^ p) ^ t)
  calc
    (⌈(K * (n : ℝ) ^ p) ^ t⌉₊ : ℝ) ≤ z + 1 := by dsimp [z]; linarith
    _ ≤ (n : ℝ) * z := by nlinarith
    _ = (n : ℝ) ^ (q * C * Real.log x + q * C + 1) := by
      dsimp [z]
      rw [Real.rpow_add hn0 (q * C * Real.log x + q * C) 1, Real.rpow_one, mul_comm]
    _ ≤ (n : ℝ) ^ ((q * C + 1) * Real.log x + (q * C + 1)) := by
      apply Real.rpow_le_rpow_of_exponent_le hn1
      nlinarith

end

end PCP.SlidingScale
