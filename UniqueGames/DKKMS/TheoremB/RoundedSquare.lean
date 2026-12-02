import UniqueGames.DKKMS.TheoremB.DenominatorSize

/-!
# Rounding before squaring: removing the `lcm` from the squared game's denominator

In the size analysis of Theorem B of Dinur–Khot–Kindler–Minzer–Safra (DKKMS),
`UniqueGames.DKKMS.TheoremB.DenominatorSize` (§8–§9 there) shows that the weight denominators of
the chain's output are controlled everywhere except at the squaring step.
`WeightedTwoToOneSquare.pairWeight G p = w(e₁)·w(e₂) / rightMass(right e₁)`
divides by a **different normalizer at each right vertex**, so writing `w = a/D` and
`A_b = D·rightMass b` the squared weights are `a₁a₂/(D·A_b)` and a common denominator must contain
`lcm_b A_b`.  Explicit counterexamples there (`massProfileGame_scale_dvd`,
`stairProfileGame_scale_dvd`) show that no argument about `squareGame`'s general shape can do
better, and `not_rightMassConst_foldedBundled` shows that the chain's own game is not
right-regular.

## Why the edge weights alone cannot be rounded

The fix is to round the weights before squaring.
**Rounding the edge weights to a common denominator `1/N` does not suffice.**  If every `w e` is an
integer multiple of `1/N` then `rightMass b = A_b/N` with `A_b : ℕ`, and the squared weight is
still `a₁a₂/(N·A_b)`; the `lcm_b A_b` is exactly as before.  Flattening the edge weights says
nothing about the *masses*, which is where the obstruction lives.

What is needed is a **two-level** rounding, matching the two-level structure of `pairWeight`
itself.  Factor the source distribution as

```
w(e) = rightMass(right e) · c(e),      c(e) = w(e) / rightMass(right e)
```

(a right-vertex marginal times a conditional distribution on each fibre) and round the two
levels *separately*:

* the marginal `b ↦ rightMass b` to a distribution `marg b / M` with denominator `M`;
* each fibre's conditional `c(·)` to a distribution `cond e / K` with denominator `K`.

The rounded weight is then `roundedWeight = (marg b / M) · (cond e / K)`, which is again a
probability distribution *by construction*, and whose square is

```
pairWeight = (marg b / M) · (cond e₁ / K) · (cond e₂ / K)
```

with denominator `M · K²`, without a fibre-dependent lcm. The construction makes the
rounded game's right mass equal to `marg b / M`, so this normalizer cancels against
the corresponding marginal factor in the numerator.

## What rounding costs

Rounding changes only the `weight` field: `edges`, `left`, `right` and `accepts` are copied
verbatim.  So

* the `d`-to-`1` structure `squareGame` needs is the same proposition
  (`roundedGame_isDTo1`); in particular rounding a Unique Game preserves uniqueness;
* the value of any assignment moves by at most the `ℓ¹` distance between the two weight vectors
  (`abs_value_roundedGame_sub_le`).

An `ℓ¹` error `η` is achieved by taking both `M` and `K` to be `⌈4|Ed|/η⌉₊ + 1`
(`exists_roundingData_of_le`), **linear in the number of edges** at fixed `η`.  It is the
number of *edges* on both levels, never the number of right vertices: `card_liveRight_le` says
only `≤ |Ed|` right vertices carry mass. This matters because the chain's own
`foldedBundled` has `nB = Nat.card (BVertex ι ell)`, which ranges over all `V : Finset ι` and is
exponential in the number of variables.  The rounding error fits in the chain's soundness budget:
`UniqueGames.DKKMS.weightedCorollaryUG_rat` uses a rational padding parameter `δ` with `6δ ≤ ε`.
The YES conclusion remains `Yes (1/2)` independently of `δ`, and
`WeightedBundledGame.no_mono` transfers the NO bound. Choosing positive parameters
with `6(δ+η) ≤ ε` leaves room for the rounding error as well as the padding loss.

## Main results

* `roundedGame`: the two-level rounded game; `roundedGame_rightMass` (`= marg b / M`),
  `roundedGame_isDTo1`, `roundedGame_edges`.
* `exists_roundingData_of_le`: rounding data of prescribed denominators exists with `ℓ¹` error
  `≤ η`, for `M`, `K` polynomial in the sizes and `1/η`.
* `abs_value_roundedGame_sub_le`, `roundedGame_yes`, `roundedGame_no`: the value transfer.
* `isScaledInt_pairWeight_roundedGame`: scale `M·K²` for the squared rounded game,
  with no `lcm` factor.
* `hasScale_convertedBundled_rounded`: the composite scale for the emitted Unique Game.
* `exists_rounded_unique`, `exists_rounded_unique_lcm_den`: the end-to-end conversion with
  rounding.
-/

noncomputable section

namespace UniqueGames.DKKMS

open scoped BigOperators

namespace RoundedSquare

open Classical
open WeightedTwoToOneSquare
open DenominatorSize

/-! ## §1  Rounding a finite probability distribution to a fixed denominator

Any probability distribution on a nonempty finite set can be replaced by one whose values are
integer multiples of `1/N`, at `ℓ¹` cost `2·|s|/N`: floor every value and put the (at most `|s|`)
leftover units on a single distinguished atom.

Compare `UniqueGames.DKKMS.exists_round_weights`, which rounds for the *unweighted simulation*
and therefore leaves the total `∑ m` unspecified.  Here the total is prescribed, since it is the
denominator being controlled, so a separate lemma is needed. -/

/-- **Rounding to a prescribed denominator.**  A probability weight on a nonempty finite `s`
admits multiplicities summing to exactly `N`, supported on `s`, within `ℓ¹` distance `2·|s|/N`. -/
theorem exists_round_dist {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (w : ι → ℝ)
    (hw : ∀ e ∈ s, 0 ≤ w e) (hsum : ∑ e ∈ s, w e = 1) {N : ℕ} (hN : 0 < N) :
    ∃ m : ι → ℕ, (∀ e, e ∉ s → m e = 0) ∧ (∑ e ∈ s, m e = N) ∧
      ∑ e ∈ s, |(m e : ℝ) / (N : ℝ) - w e| ≤ 2 * (s.card : ℝ) / (N : ℝ) := by
  classical
  obtain ⟨b₀, hb₀⟩ := hs
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set f : ι → ℕ := fun e => ⌊w e * N⌋₊ with hfdef
  have hfle : ∀ e ∈ s, (f e : ℝ) ≤ w e * N := fun e he =>
    Nat.floor_le (mul_nonneg (hw e he) hNR.le)
  have hfgt : ∀ e ∈ s, w e * N - 1 ≤ (f e : ℝ) := fun e _ => by
    have := Nat.lt_floor_add_one (w e * (N : ℝ)); simp only [hfdef]; linarith
  set S : ℕ := ∑ e ∈ s, f e with hSdef
  have hScast : ((S : ℕ) : ℝ) = ∑ e ∈ s, (f e : ℝ) := by rw [hSdef]; push_cast; ring
  have hSle : (S : ℝ) ≤ (N : ℝ) := by
    rw [hScast]
    calc ∑ e ∈ s, (f e : ℝ) ≤ ∑ e ∈ s, w e * (N : ℝ) := Finset.sum_le_sum hfle
      _ = (N : ℝ) := by rw [← Finset.sum_mul, hsum, one_mul]
  have hSleN : S ≤ N := by exact_mod_cast hSle
  have hcard : (N : ℝ) - (s.card : ℝ) ≤ (S : ℝ) := by
    have h1 : ∑ e ∈ s, (w e * (N : ℝ) - 1) ≤ ∑ e ∈ s, (f e : ℝ) := Finset.sum_le_sum hfgt
    have h2 : ∑ e ∈ s, (w e * (N : ℝ) - 1) = (N : ℝ) - (s.card : ℝ) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    rw [h2, ← hScast] at h1
    exact h1
  set d : ℕ := N - S with hddef
  have hdcast : ((d : ℕ) : ℝ) = (N : ℝ) - (S : ℝ) := by
    rw [hddef, Nat.cast_sub hSleN]
  have hdle : ((d : ℕ) : ℝ) ≤ (s.card : ℝ) := by rw [hdcast]; linarith
  set m : ι → ℕ := fun e => if e ∈ s then f e + (if e = b₀ then d else 0) else 0 with hmdef
  have hmout : ∀ e, e ∉ s → m e = 0 := fun e he => by
    simp only [hmdef]; exact ite_eq_right he
  have hmin : ∀ e ∈ s, (m e : ℝ) = (f e : ℝ) + (if e = b₀ then ((d : ℕ) : ℝ) else 0) := by
    intro e he
    simp only [hmdef]
    rw [ite_eq_left he]
    split <;> push_cast <;> ring
  refine ⟨m, hmout, ?_, ?_⟩
  · have hstep : ∀ e ∈ s, m e = f e + (if e = b₀ then d else 0) := by
      intro e he; simp only [hmdef]; exact ite_eq_left he
    calc ∑ e ∈ s, m e = ∑ e ∈ s, (f e + (if e = b₀ then d else 0)) :=
          Finset.sum_congr rfl hstep
      _ = S + d := by
          rw [Finset.sum_add_distrib, ← hSdef, Finset.sum_ite_eq' s b₀ (fun _ => d),
            ite_eq_left hb₀]
      _ = N := by omega
  · have hkey : ∀ e ∈ s, |(m e : ℝ) / (N : ℝ) - w e|
          ≤ 1 / (N : ℝ) + (if e = b₀ then ((d : ℕ) : ℝ) else 0) / (N : ℝ) := by
      intro e he
      have hlo : w e * (N : ℝ) - 1 ≤ (f e : ℝ) := hfgt e he
      have hhi : (f e : ℝ) ≤ w e * (N : ℝ) := hfle e he
      have ht0 : (0 : ℝ) ≤ (if e = b₀ then ((d : ℕ) : ℝ) else 0) := by
        split
        · exact Nat.cast_nonneg _
        · exact le_rfl
      set t : ℝ := (if e = b₀ then ((d : ℕ) : ℝ) else 0) with htdef
      rw [hmin e he]
      have hrew : ((f e : ℝ) + t) / (N : ℝ) - w e
          = (((f e : ℝ) + t) - w e * (N : ℝ)) / (N : ℝ) := by
        field_simp
      have hRHS : 1 / (N : ℝ) + t / (N : ℝ) = (1 + t) / (N : ℝ) := by ring
      rw [hrew, hRHS, abs_div, abs_of_pos hNR, div_le_div_iff_of_pos_right hNR, abs_le]
      constructor <;> linarith
    calc ∑ e ∈ s, |(m e : ℝ) / (N : ℝ) - w e|
        ≤ ∑ e ∈ s, (1 / (N : ℝ) + (if e = b₀ then ((d : ℕ) : ℝ) else 0) / (N : ℝ)) :=
          Finset.sum_le_sum hkey
      _ = (s.card : ℝ) / (N : ℝ) + ((d : ℕ) : ℝ) / (N : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div,
            Finset.sum_ite_eq' s b₀ (fun _ => ((d : ℕ) : ℝ)), ite_eq_left hb₀]
          ring
      _ ≤ 2 * (s.card : ℝ) / (N : ℝ) := by
          rw [show (s.card : ℝ) / (N : ℝ) + ((d : ℕ) : ℝ) / (N : ℝ)
                = ((s.card : ℝ) + ((d : ℕ) : ℝ)) / (N : ℝ) from by ring,
            div_le_div_iff_of_pos_right hNR]
          linarith

/-! ## §2  The two-level rounded game

`RoundingData` records the two rounded levels; §6 shows that such data exists. -/

section Rounded

variable {A B Ed LA LB : Type*}
variable [Fintype B] [DecidableEq B]

/-- **The two levels of a rounding.**  `marg` is a rounded right-vertex marginal with denominator
`M`; `cond` is, on each fibre carrying rounded mass, a rounded conditional distribution with
denominator `K`.  Mass may sit on a right vertex of source mass `0` (a *loaded dead fibre*): its
`ℓ¹` cost is exactly the marginal's error there (`sum_abs_roundedWeight_sub_fibre_dead`), so the
estimates of §3 do not need to exclude it, and the machine's rounding does produce it. -/
structure RoundingData (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) (M K : ℕ) where
  /-- The rounded marginal's numerators. -/
  marg : B → ℕ
  /-- The rounded conditionals' numerators. -/
  cond : Ed → ℕ
  /-- The marginal is a probability distribution over the scale `M`. -/
  sum_marg : ∑ b : B, marg b = M
  /-- Each live fibre's conditional is a probability distribution over the scale `K`. -/
  sum_cond : ∀ b : B, 0 < marg b → ∑ e ∈ incident G b, cond e = K

/-- The rounded edge weight: rounded marginal times rounded conditional. -/
def roundedWeight (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) (M K : ℕ)
    (R : RoundingData G M K) (e : Ed) : ℝ :=
  (R.marg (G.right e) : ℝ) * (R.cond e : ℝ) / ((M : ℝ) * (K : ℝ))

theorem roundedWeight_nonneg (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) (M K : ℕ)
    (R : RoundingData G M K) (e : Ed) : 0 ≤ roundedWeight G M K R e :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)

/-- **The fibrewise total of the unnormalized rounded weight.**  Every fibre contributes
`marg b · K`, including the dead ones (both sides vanish). -/
theorem sum_fibre_marg_mul_cond (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) {M K : ℕ}
    (R : RoundingData G M K) (b : B) :
    ∑ e ∈ G.edges.filter (fun e => G.right e = b),
        (R.marg (G.right e) : ℝ) * (R.cond e : ℝ) = (R.marg b : ℝ) * (K : ℝ) := by
  rcases Nat.eq_zero_or_pos (R.marg b) with h0 | hpos
  · rw [h0, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun e he => ?_
    rw [(Finset.mem_filter.1 he).2, h0, Nat.cast_zero, zero_mul]
  · have hK := R.sum_cond b hpos
    have hcast : ∑ e ∈ incident G b, ((R.cond e : ℕ) : ℝ) = ((K : ℕ) : ℝ) := by
      have h := congrArg (fun n : ℕ => (n : ℝ)) hK
      push_cast at h
      exact h
    calc ∑ e ∈ G.edges.filter (fun e => G.right e = b),
            (R.marg (G.right e) : ℝ) * (R.cond e : ℝ)
        = ∑ e ∈ incident G b, (R.marg b : ℝ) * (R.cond e : ℝ) :=
          Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.1 he).2]
      _ = (R.marg b : ℝ) * ∑ e ∈ incident G b, (R.cond e : ℝ) := by rw [Finset.mul_sum]
      _ = (R.marg b : ℝ) * (K : ℝ) := by rw [hcast]

theorem sum_roundedWeight (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) {M K : ℕ}
    (R : RoundingData G M K) (hM : 0 < M) (hK : 0 < K) :
    ∑ e ∈ G.edges, roundedWeight G M K R e = 1 := by
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hMK : ((M : ℝ) * (K : ℝ)) ≠ 0 := by positivity
  have hsum : ∑ e ∈ G.edges, (R.marg (G.right e) : ℝ) * (R.cond e : ℝ) = (M : ℝ) * (K : ℝ) := by
    rw [← Finset.sum_fiberwise G.edges G.right
      (fun e => (R.marg (G.right e) : ℝ) * (R.cond e : ℝ))]
    have hmargcast : ∑ b : B, ((R.marg b : ℕ) : ℝ) = ((M : ℕ) : ℝ) := by
      have h := congrArg (fun n : ℕ => (n : ℝ)) R.sum_marg
      push_cast at h
      exact h
    rw [Finset.sum_congr rfl fun b _ => sum_fibre_marg_mul_cond G R b, ← Finset.sum_mul,
      hmargcast]
  calc ∑ e ∈ G.edges, roundedWeight G M K R e
      = (∑ e ∈ G.edges, (R.marg (G.right e) : ℝ) * (R.cond e : ℝ)) / ((M : ℝ) * (K : ℝ)) := by
        rw [Finset.sum_div]; rfl
    _ = 1 := by rw [hsum, div_self hMK]

/-- **The rounded game.**  Everything but the weight is copied verbatim — in particular the
constraint structure, so the `d`-to-`1` property is untouched. -/
def roundedGame (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) {M K : ℕ}
    (R : RoundingData G M K) (hM : 0 < M) (hK : 0 < K) :
    WeightedGame A B Ed (fun _ => LA) (fun _ => LB) where
  edges := G.edges
  weight := roundedWeight G M K R
  left := G.left
  right := G.right
  accepts := G.accepts
  weight_nonneg e _ := roundedWeight_nonneg G M K R e
  weight_total := sum_roundedWeight G R hM hK

@[simp] theorem roundedGame_edges (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) {M K : ℕ}
    (R : RoundingData G M K) (hM : 0 < M) (hK : 0 < K) :
    (roundedGame G R hM hK).edges = G.edges := rfl

@[simp] theorem roundedGame_weight (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) {M K : ℕ}
    (R : RoundingData G M K) (hM : 0 < M) (hK : 0 < K) :
    (roundedGame G R hM hK).weight = roundedWeight G M K R := rfl

@[simp] theorem roundedGame_left (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) {M K : ℕ}
    (R : RoundingData G M K) (hM : 0 < M) (hK : 0 < K) :
    (roundedGame G R hM hK).left = G.left := rfl

@[simp] theorem roundedGame_right (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) {M K : ℕ}
    (R : RoundingData G M K) (hM : 0 < M) (hK : 0 < K) :
    (roundedGame G R hM hK).right = G.right := rfl

/-- **Rounding a Unique Game does not break uniqueness.**  More generally the whole `d`-to-`1`
structure survives, because `IsDTo1` mentions only `edges`, `left`, `right` and `accepts`, and
rounding changes only `weight`. -/
theorem roundedGame_isDTo1 (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) {M K : ℕ}
    (R : RoundingData G M K) (hM : 0 < M) (hK : 0 < K) {d : ℕ} (h : G.IsDTo1 d) :
    (roundedGame G R hM hK).IsDTo1 d := h

theorem roundedGame_isUniqueGame (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) {M K : ℕ}
    (R : RoundingData G M K) (hM : 0 < M) (hK : 0 < K) (h : G.IsUniqueGame) :
    (roundedGame G R hM hK).IsUniqueGame := h

/-- The rounded game's incident sets are the source's. -/
theorem roundedGame_incident (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) {M K : ℕ}
    (R : RoundingData G M K) (hM : 0 < M) (hK : 0 < K) (b : B) :
    incident (roundedGame G R hM hK) b = incident G b := rfl

/-- **The right masses of the rounded game are `marg b / M`**, multiples of `1/M` by construction.
This is why the marginal is rounded separately: the normalizer `squareGame` divides by is
controlled directly, not inferred from the edge weights. -/
theorem roundedGame_rightMass (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) {M K : ℕ}
    (R : RoundingData G M K) (hM : 0 < M) (hK : 0 < K) (b : B) :
    rightMass (roundedGame G R hM hK) b = (R.marg b : ℝ) / (M : ℝ) := by
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hsum : ∑ e ∈ incident G b, (R.marg (G.right e) : ℝ) * (R.cond e : ℝ)
      = (R.marg b : ℝ) * (K : ℝ) := sum_fibre_marg_mul_cond G R b
  calc rightMass (roundedGame G R hM hK) b
      = ∑ e ∈ incident G b, roundedWeight G M K R e := rfl
    _ = (∑ e ∈ incident G b, (R.marg (G.right e) : ℝ) * (R.cond e : ℝ)) / ((M : ℝ) * (K : ℝ)) := by
        rw [Finset.sum_div]; rfl
    _ = (R.marg b : ℝ) / (M : ℝ) := by
        rw [hsum]; field_simp

omit [Fintype B] in
/-- **A loaded dead fibre.**  If the source has mass `0` at `b` but the rounding loads it (marginal
`m`, conditionals summing to `K` on the fibre), the fibre's `ℓ¹` error is `m/M = |m/M − 0|` — the
marginal's error at `b`, exactly as for an unloaded dead fibre.  The machine's rounding produces
this case (class `0` dead, leftover on it); it costs the `ℓ¹` estimate nothing. -/
theorem sum_abs_fibre_dead (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) {M K : ℕ}
    (hM : 0 < M) (hK : 0 < K) (marg : B → ℕ) (cond : Ed → ℕ) (b : B)
    (hdead : rightMass G b = 0) (hsum : ∑ e ∈ incident G b, cond e = K) :
    ∑ e ∈ incident G b,
        |(marg (G.right e) : ℝ) * (cond e : ℝ) / ((M : ℝ) * (K : ℝ)) - G.weight e|
      = |(marg b : ℝ) / (M : ℝ) - rightMass G b| := by
  classical
  have hw0 : ∀ e ∈ incident G b, G.weight e = 0 := by
    have hnn : ∀ e ∈ incident G b, 0 ≤ G.weight e := fun e he =>
      G.weight_nonneg e (Finset.mem_filter.1 he).1
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hdead
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hcast : ∑ e ∈ incident G b, (cond e : ℝ) = (K : ℝ) := by exact_mod_cast hsum
  rw [hdead, sub_zero, abs_of_nonneg (by positivity)]
  calc ∑ e ∈ incident G b,
        |(marg (G.right e) : ℝ) * (cond e : ℝ) / ((M : ℝ) * (K : ℝ)) - G.weight e|
      = ∑ e ∈ incident G b, (marg b : ℝ) / ((M : ℝ) * (K : ℝ)) * (cond e : ℝ) := by
        refine Finset.sum_congr rfl fun e he => ?_
        rw [hw0 e he, (Finset.mem_filter.1 he).2, sub_zero, abs_of_nonneg (by positivity)]
        ring
    _ = (marg b : ℝ) / (M : ℝ) := by
        rw [← Finset.mul_sum, hcast]
        field_simp

/-! ## §3  The `ℓ¹` cost of rounding

The rounded weight differs from the source's by at most (marginal error) + (worst conditional
error).  Both levels are estimated separately and glued by the fibre decomposition, exactly as
they were constructed. -/

section Cost

variable {G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)} {M K : ℕ}

/-- **A dead fibre.**  If the rounding puts no mass on `b`, the whole fibre's error is the
marginal's error at `b`. -/
theorem sum_abs_roundedWeight_sub_fibre_zero (R : RoundingData G M K) (b : B)
    (h0 : R.marg b = 0) :
    ∑ e ∈ incident G b, |roundedWeight G M K R e - G.weight e|
      = |(R.marg b : ℝ) / (M : ℝ) - rightMass G b| := by
  have hz : ∀ e ∈ incident G b, roundedWeight G M K R e = 0 := by
    intro e he
    simp only [roundedWeight, (Finset.mem_filter.1 he).2, h0, Nat.cast_zero, zero_mul, zero_div]
  calc ∑ e ∈ incident G b, |roundedWeight G M K R e - G.weight e|
      = ∑ e ∈ incident G b, G.weight e := by
        refine Finset.sum_congr rfl fun e he => ?_
        rw [hz e he, zero_sub, abs_neg,
          abs_of_nonneg (G.weight_nonneg e (Finset.mem_filter.1 he).1)]
    _ = |(R.marg b : ℝ) / (M : ℝ) - rightMass G b| := by
        rw [h0, Nat.cast_zero, zero_div, zero_sub, abs_neg,
          abs_of_nonneg (rightMass_nonneg G b)]
        rfl

/-- **A loaded dead fibre.**  If the source has mass `0` at `b` but the rounding loads it, the
fibre's error is exactly the marginal's error at `b`, as for an unloaded dead fibre. -/
theorem sum_abs_roundedWeight_sub_fibre_dead (R : RoundingData G M K) (hM : 0 < M) (hK : 0 < K)
    (b : B) (hpos : 0 < R.marg b) (hdead : rightMass G b = 0) :
    ∑ e ∈ incident G b, |roundedWeight G M K R e - G.weight e|
      = |(R.marg b : ℝ) / (M : ℝ) - rightMass G b| :=
  sum_abs_fibre_dead G hM hK R.marg R.cond b hdead (R.sum_cond b hpos)

/-- **A live fibre.**  The error splits into the conditional's error, weighted by the rounded
mass, plus the marginal's error at `b`. -/
theorem sum_abs_roundedWeight_sub_fibre_pos (R : RoundingData G M K) (hM : 0 < M) (hK : 0 < K)
    (b : B) (hm0 : rightMass G b ≠ 0) {εC : ℝ}
    (hcond : ∑ e ∈ incident G b, |(R.cond e : ℝ) / (K : ℝ) - G.weight e / rightMass G b| ≤ εC) :
    ∑ e ∈ incident G b, |roundedWeight G M K R e - G.weight e|
      ≤ (R.marg b : ℝ) / (M : ℝ) * εC + |(R.marg b : ℝ) / (M : ℝ) - rightMass G b| := by
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hmpos : 0 < rightMass G b := lt_of_le_of_ne (rightMass_nonneg G b) (Ne.symm hm0)
  have hmargnn : (0 : ℝ) ≤ (R.marg b : ℝ) / (M : ℝ) := by positivity
  have hcondnn : ∀ e ∈ incident G b, (0 : ℝ) ≤ G.weight e / rightMass G b := fun e he =>
    div_nonneg (G.weight_nonneg e (Finset.mem_filter.1 he).1) hmpos.le
  have hcondsum : ∑ e ∈ incident G b, G.weight e / rightMass G b = 1 := by
    rw [← Finset.sum_div]
    exact div_self hm0
  have hstep : ∀ e ∈ incident G b, |roundedWeight G M K R e - G.weight e|
      ≤ (R.marg b : ℝ) / (M : ℝ)
          * |(R.cond e : ℝ) / (K : ℝ) - G.weight e / rightMass G b|
        + |(R.marg b : ℝ) / (M : ℝ) - rightMass G b| * (G.weight e / rightMass G b) := by
    intro e he
    have hre : G.right e = b := (Finset.mem_filter.1 he).2
    have hw : roundedWeight G M K R e
        = ((R.marg b : ℝ) / (M : ℝ)) * ((R.cond e : ℝ) / (K : ℝ)) := by
      simp only [roundedWeight, hre]
      field_simp
    have hkey : roundedWeight G M K R e - G.weight e
        = (R.marg b : ℝ) / (M : ℝ)
            * ((R.cond e : ℝ) / (K : ℝ) - G.weight e / rightMass G b)
          + ((R.marg b : ℝ) / (M : ℝ) - rightMass G b) * (G.weight e / rightMass G b) := by
      rw [hw]
      field_simp
      ring
    calc |roundedWeight G M K R e - G.weight e|
        = |(R.marg b : ℝ) / (M : ℝ)
              * ((R.cond e : ℝ) / (K : ℝ) - G.weight e / rightMass G b)
            + ((R.marg b : ℝ) / (M : ℝ) - rightMass G b) * (G.weight e / rightMass G b)| := by
          rw [hkey]
      _ ≤ |(R.marg b : ℝ) / (M : ℝ)
              * ((R.cond e : ℝ) / (K : ℝ) - G.weight e / rightMass G b)|
            + |((R.marg b : ℝ) / (M : ℝ) - rightMass G b) * (G.weight e / rightMass G b)| :=
          abs_add_le _ _
      _ = _ := by
          rw [abs_mul, abs_mul, abs_of_nonneg hmargnn, abs_of_nonneg (hcondnn e he)]
  calc ∑ e ∈ incident G b, |roundedWeight G M K R e - G.weight e|
      ≤ ∑ e ∈ incident G b, ((R.marg b : ℝ) / (M : ℝ)
            * |(R.cond e : ℝ) / (K : ℝ) - G.weight e / rightMass G b|
          + |(R.marg b : ℝ) / (M : ℝ) - rightMass G b| * (G.weight e / rightMass G b)) :=
        Finset.sum_le_sum hstep
    _ = (R.marg b : ℝ) / (M : ℝ)
          * (∑ e ∈ incident G b, |(R.cond e : ℝ) / (K : ℝ) - G.weight e / rightMass G b|)
        + |(R.marg b : ℝ) / (M : ℝ) - rightMass G b| := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcondsum, mul_one]
    _ ≤ (R.marg b : ℝ) / (M : ℝ) * εC + |(R.marg b : ℝ) / (M : ℝ) - rightMass G b| := by
        have := mul_le_mul_of_nonneg_left hcond hmargnn
        linarith

/-- **The total `ℓ¹` cost of rounding**: the marginal's error plus the worst fibre's conditional
error.  The two levels do not interact, because the rounded weight is their product.  The
conditional error is needed only on fibres that are loaded *and* live; a loaded dead fibre costs
only its marginal error (`sum_abs_roundedWeight_sub_fibre_dead`). `0 ≤ εC` is needed for that
case (when every loaded fibre is dead, `hcond` is vacuous). -/
theorem sum_abs_roundedWeight_sub (R : RoundingData G M K) (hM : 0 < M) (hK : 0 < K)
    {εM εC : ℝ} (hεC : 0 ≤ εC)
    (hmarg : ∑ b : B, |(R.marg b : ℝ) / (M : ℝ) - rightMass G b| ≤ εM)
    (hcond : ∀ b : B, 0 < R.marg b → rightMass G b ≠ 0 →
      ∑ e ∈ incident G b, |(R.cond e : ℝ) / (K : ℝ) - G.weight e / rightMass G b| ≤ εC) :
    ∑ e ∈ G.edges, |roundedWeight G M K R e - G.weight e| ≤ εM + εC := by
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hMne : ((M : ℕ) : ℝ) ≠ 0 := ne_of_gt hMR
  have hmargsum : ∑ b : B, (R.marg b : ℝ) / (M : ℝ) = 1 := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) R.sum_marg
    push_cast at h
    rw [← Finset.sum_div, h, div_self hMne]
  have hfib : ∀ b : B, ∑ e ∈ incident G b, |roundedWeight G M K R e - G.weight e|
      ≤ (R.marg b : ℝ) / (M : ℝ) * εC + |(R.marg b : ℝ) / (M : ℝ) - rightMass G b| := by
    intro b
    rcases Nat.eq_zero_or_pos (R.marg b) with h0 | hpos
    · rw [sum_abs_roundedWeight_sub_fibre_zero R b h0, h0, Nat.cast_zero, zero_div, zero_mul,
        zero_add]
    · by_cases hm0 : rightMass G b = 0
      · rw [sum_abs_roundedWeight_sub_fibre_dead R hM hK b hpos hm0]
        have : 0 ≤ (R.marg b : ℝ) / (M : ℝ) * εC := mul_nonneg (by positivity) hεC
        linarith
      · exact sum_abs_roundedWeight_sub_fibre_pos R hM hK b hm0 (hcond b hpos hm0)
  calc ∑ e ∈ G.edges, |roundedWeight G M K R e - G.weight e|
      = ∑ b : B, ∑ e ∈ incident G b, |roundedWeight G M K R e - G.weight e| :=
        (Finset.sum_fiberwise G.edges G.right _).symm
    _ ≤ ∑ b : B, ((R.marg b : ℝ) / (M : ℝ) * εC
          + |(R.marg b : ℝ) / (M : ℝ) - rightMass G b|) := Finset.sum_le_sum fun b _ => hfib b
    _ = εC + ∑ b : B, |(R.marg b : ℝ) / (M : ℝ) - rightMass G b| := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hmargsum, one_mul]
    _ ≤ εM + εC := by linarith

end Cost

/-! ## §4  The value transfer

An assignment of the source *is* an assignment of the rounded game — the two have the same vertex
sets and the same alphabets — and it satisfies exactly the same edges, since `accepts`, `left` and
`right` were copied verbatim.  So the only thing that moves is the weight, and the value moves by
at most the `ℓ¹` distance. -/

section Value

variable {G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)} {M K : ℕ}

/-- A source assignment read as an assignment of the rounded game. -/
def toRoundedAssignment (R : RoundingData G M K) (hM : 0 < M) (hK : 0 < K) (c : G.Assignment) :
    (roundedGame G R hM hK).Assignment where
  labelA := c.labelA
  labelB := c.labelB

/-- A rounded assignment read back as a source assignment. -/
def ofRoundedAssignment (R : RoundingData G M K) (hM : 0 < M) (hK : 0 < K)
    (c : (roundedGame G R hM hK).Assignment) : G.Assignment where
  labelA := c.labelA
  labelB := c.labelB

theorem toRoundedAssignment_ofRoundedAssignment (R : RoundingData G M K) (hM : 0 < M) (hK : 0 < K)
    (c : (roundedGame G R hM hK).Assignment) :
    toRoundedAssignment R hM hK (ofRoundedAssignment R hM hK c) = c := rfl

theorem satisfies_toRoundedAssignment (R : RoundingData G M K) (hM : 0 < M) (hK : 0 < K)
    (c : G.Assignment) (e : Ed) :
    (roundedGame G R hM hK).Satisfies (toRoundedAssignment R hM hK c) e ↔ G.Satisfies c e :=
  Iff.rfl

open Classical in
/-- **The value moves by at most the `ℓ¹` distance between the weight vectors.** -/
theorem abs_value_roundedGame_sub_le (R : RoundingData G M K) (hM : 0 < M) (hK : 0 < K)
    (c : G.Assignment) :
    |(roundedGame G R hM hK).value (toRoundedAssignment R hM hK c) - G.value c|
      ≤ ∑ e ∈ G.edges, |roundedWeight G M K R e - G.weight e| := by
  classical
  have h1 : (roundedGame G R hM hK).value (toRoundedAssignment R hM hK c)
      = ∑ e ∈ G.edges, roundedWeight G M K R e * (if G.Satisfies c e then (1 : ℝ) else 0) := rfl
  have h2 : G.value c
      = ∑ e ∈ G.edges, G.weight e * (if G.Satisfies c e then (1 : ℝ) else 0) := rfl
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  have habs : |(if G.Satisfies c e then (1 : ℝ) else 0)| ≤ 1 := by
    split <;> simp
  calc |roundedWeight G M K R e * (if G.Satisfies c e then (1 : ℝ) else 0)
          - G.weight e * (if G.Satisfies c e then (1 : ℝ) else 0)|
      = |roundedWeight G M K R e - G.weight e|
          * |(if G.Satisfies c e then (1 : ℝ) else 0)| := by rw [← abs_mul, sub_mul]
    _ ≤ |roundedWeight G M K R e - G.weight e| * 1 :=
        mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    _ = |roundedWeight G M K R e - G.weight e| := mul_one _

/-- **YES transfers**, at an additive loss of the `ℓ¹` error. -/
theorem roundedGame_value_ge (R : RoundingData G M K) (hM : 0 < M) (hK : 0 < K) {η t : ℝ}
    (hl1 : ∑ e ∈ G.edges, |roundedWeight G M K R e - G.weight e| ≤ η)
    (c : G.Assignment) (hc : t ≤ G.value c) :
    t - η ≤ (roundedGame G R hM hK).value (toRoundedAssignment R hM hK c) := by
  have h := abs_value_roundedGame_sub_le R hM hK c
  have h' := (abs_le.1 (h.trans hl1)).1
  linarith

/-- **NO transfers**, at an additive loss of the `ℓ¹` error. -/
theorem roundedGame_value_le (R : RoundingData G M K) (hM : 0 < M) (hK : 0 < K) {η t : ℝ}
    (hl1 : ∑ e ∈ G.edges, |roundedWeight G M K R e - G.weight e| ≤ η)
    (hno : ∀ d : G.Assignment, G.value d ≤ t)
    (c : (roundedGame G R hM hK).Assignment) :
    (roundedGame G R hM hK).value c ≤ t + η := by
  have hc : c = toRoundedAssignment R hM hK (ofRoundedAssignment R hM hK c) :=
    (toRoundedAssignment_ofRoundedAssignment R hM hK c).symm
  rw [hc]
  have h := abs_value_roundedGame_sub_le R hM hK (ofRoundedAssignment R hM hK c)
  have h' := (abs_le.1 (h.trans hl1)).2
  have := hno (ofRoundedAssignment R hM hK c)
  linarith

end Value

/-! ## §5  The squared rounded game has scale `M · K²`

`DenominatorSize.isScaledInt_pairWeight` can only offer `D · D · lcm{1,…,D}` for a general source,
and §9.2 of `UniqueGames.DKKMS.TheoremB.DenominatorSize` shows the `lcm` is attained.
For the rounded game the `lcm` disappears: the normalizer `rightMass = marg b / M` is a
factor of the numerator's own `marg b`, so it cancels, leaving

```
pairWeight = (marg b / M) · (cond e₁ / K) · (cond e₂ / K).
```
-/

section Scale

variable {G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)} {M K : ℕ}

/-- **The squared rounded weight, in closed form.** -/
theorem pairWeight_roundedGame (R : RoundingData G M K) (hM : 0 < M) (hK : 0 < K)
    (p : SquareEdge (roundedGame G R hM hK)) :
    pairWeight (roundedGame G R hM hK) p
      = (R.marg (G.right p.1.1) : ℝ) * (R.cond p.1.1 : ℝ) * (R.cond p.2.1 : ℝ)
          / ((M : ℝ) * (K : ℝ) * (K : ℝ)) := by
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hre2 : G.right p.2.1 = G.right p.1.1 := (Finset.mem_filter.1 p.2.2).2
  rw [pairWeight, roundedGame_rightMass]
  simp only [roundedGame_weight, roundedGame_right, roundedWeight, hre2]
  rcases Nat.eq_zero_or_pos (R.marg (G.right p.1.1)) with h0 | hpos
  · rw [h0]
    push_cast
    simp
  · have hmne : ((R.marg (G.right p.1.1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
    field_simp

/-- **The scale, with no `lcm`.**  Every squared weight of the rounded game is an integer
multiple of `1 / (M·K²)`. -/
theorem isScaledInt_pairWeight_roundedGame (R : RoundingData G M K) (hM : 0 < M) (hK : 0 < K)
    (p : SquareEdge (roundedGame G R hM hK)) :
    IsScaledInt (M * K * K) (pairWeight (roundedGame G R hM hK) p) := by
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  refine ⟨(R.marg (G.right p.1.1) : ℤ) * (R.cond p.1.1 : ℤ) * (R.cond p.2.1 : ℤ), ?_⟩
  rw [pairWeight_roundedGame R hM hK p]
  push_cast
  field_simp

end Scale

/-! ## §6  Rounding data of prescribed denominators exists

Both levels are rounded by `exists_round_dist`: the marginal `b ↦ rightMass G b` over the live
right vertices, and each live fibre's conditional `e ↦ w e / rightMass G b`.  The errors are
`2|Ed|/M` and `2|Ed|/K` (using `card_liveRight_le`), so a *constant* `ℓ¹` budget `η` is obtained
with denominators linear in the instance size. -/

section Existence

variable (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB))

/-- The right vertices of positive mass, `{b | rightMass G b ≠ 0}`. -/
def liveRight : Finset B := Finset.univ.filter fun b => rightMass G b ≠ 0

theorem sum_rightMass_liveRight : ∑ b ∈ liveRight G, rightMass G b = 1 := by
  rw [liveRight, Finset.sum_filter_of_ne (fun b _ h => h), sum_rightMass]

theorem liveRight_nonempty : (liveRight G).Nonempty := by
  rcases Finset.eq_empty_or_nonempty (liveRight G) with h | h
  · exact absurd (by rw [← sum_rightMass_liveRight G, h, Finset.sum_empty] : (0 : ℝ) = 1)
      (by norm_num)
  · exact h

omit [Fintype B] in
theorem incident_nonempty_of_rightMass_ne_zero {b : B} (h : rightMass G b ≠ 0) :
    (incident G b).Nonempty := by
  rcases Finset.eq_empty_or_nonempty (incident G b) with hz | hne
  · exact absurd (by rw [rightMass, hz, Finset.sum_empty] : rightMass G b = 0) h
  · exact hne

/-- **There are at most as many live right vertices as edges.**  This is what keeps the marginal
level polynomial: `Fintype.card B` may be astronomically larger than the game — for the chain's
own `foldedBundled` it is `Nat.card (BVertex ι ell)`, which ranges over *all* `V : Finset ι` and
is therefore exponential in the number of variables — but only the right vertices an edge lands
on carry mass, and there are at most `|Ed|` of those. -/
theorem card_liveRight_le [Fintype Ed] : (liveRight G).card ≤ Fintype.card Ed := by
  classical
  have hsub : liveRight G ⊆ G.edges.image G.right := by
    intro b hb
    have hb' : rightMass G b ≠ 0 := by
      simpa [liveRight] using hb
    obtain ⟨e, he⟩ := incident_nonempty_of_rightMass_ne_zero G hb'
    exact Finset.mem_image.2 ⟨e, (Finset.mem_filter.1 he).1, (Finset.mem_filter.1 he).2⟩
  calc (liveRight G).card ≤ (G.edges.image G.right).card := Finset.card_le_card hsub
    _ ≤ G.edges.card := Finset.card_image_le
    _ ≤ Fintype.card Ed := Finset.card_le_univ G.edges

omit [Fintype B] in
/-- **The conditional distribution on a live fibre.** -/
theorem sum_condDist {b : B} (h : rightMass G b ≠ 0) :
    ∑ e ∈ incident G b, G.weight e / rightMass G b = 1 := by
  rw [← Finset.sum_div]
  exact div_self h

/-- **Rounding data of any prescribed pair of denominators exists**, with *both* levels' errors
controlled by `2|Ed|/M` and `2|Ed|/K` — the number of *edges*, never the number of right
vertices (see `card_liveRight_le`). -/
theorem exists_roundingData [Fintype Ed] {M K : ℕ} (hM : 0 < M) (hK : 0 < K) :
    ∃ R : RoundingData G M K,
      (∑ b : B, |(R.marg b : ℝ) / (M : ℝ) - rightMass G b|
        ≤ 2 * (Fintype.card Ed : ℝ) / (M : ℝ)) ∧
      (∀ b : B, 0 < R.marg b →
        ∑ e ∈ incident G b, |(R.cond e : ℝ) / (K : ℝ) - G.weight e / rightMass G b|
          ≤ 2 * (Fintype.card Ed : ℝ) / (K : ℝ)) := by
  classical
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  -- level one: the right-vertex marginal
  obtain ⟨marg, hmarg0, hmargsum, hmargerr⟩ := exists_round_dist (liveRight G)
    (liveRight_nonempty G) (rightMass G)
    (fun b _ => rightMass_nonneg G b) (sum_rightMass_liveRight G) hM
  have hmarglive : ∀ b : B, 0 < marg b → rightMass G b ≠ 0 := by
    intro b hb
    by_contra hcon
    exact absurd (hmarg0 b (by simp [liveRight, hcon])) (by omega)
  -- level two: the conditional on each live fibre
  have hcb : ∀ b : B, ∃ cb : Ed → ℕ, rightMass G b ≠ 0 →
      ((∑ e ∈ incident G b, cb e = K) ∧
        ∑ e ∈ incident G b, |(cb e : ℝ) / (K : ℝ) - G.weight e / rightMass G b|
          ≤ 2 * (Fintype.card Ed : ℝ) / (K : ℝ)) := by
    intro b
    by_cases hb : rightMass G b ≠ 0
    · have hmpos : 0 < rightMass G b :=
        lt_of_le_of_ne (rightMass_nonneg G b) (Ne.symm hb)
      obtain ⟨cb, -, hsum, herr⟩ := exists_round_dist (incident G b)
        (incident_nonempty_of_rightMass_ne_zero G hb)
        (fun e => G.weight e / rightMass G b)
        (fun e he => div_nonneg (G.weight_nonneg e (Finset.mem_filter.1 he).1) hmpos.le)
        (sum_condDist G hb) hK
      refine ⟨cb, fun _ => ⟨hsum, herr.trans ?_⟩⟩
      have hcard : ((incident G b).card : ℝ) ≤ (Fintype.card Ed : ℝ) := by
        exact_mod_cast Finset.card_le_univ (incident G b)
      rw [div_le_div_iff_of_pos_right hKR]
      linarith
    · exact ⟨fun _ => 0, fun h => absurd h hb⟩
  choose cb hcbspec using hcb
  refine ⟨{ marg := marg
            cond := fun e => cb (G.right e) e
            sum_marg := ?_
            sum_cond := ?_ }, ?_, ?_⟩
  · rw [← hmargsum, liveRight, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : rightMass G b ≠ 0
    · rw [ite_eq_left hb]
    · rw [ite_eq_right hb]
      exact hmarg0 b (by simp [liveRight, hb])
  · intro b hb
    have hlive := hmarglive b hb
    rw [Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_filter.1 he).2] :
      ∀ e ∈ incident G b, cb (G.right e) e = cb b e)]
    exact (hcbspec b hlive).1
  · have hEq : ∑ b : B, |(marg b : ℝ) / (M : ℝ) - rightMass G b|
        = ∑ b ∈ liveRight G, |(marg b : ℝ) / (M : ℝ) - rightMass G b| := by
      rw [liveRight, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : rightMass G b ≠ 0
      · rw [ite_eq_left hb]
      · rw [ite_eq_right hb]
        rw [not_not] at hb
        rw [hb, hmarg0 b (by simp [liveRight, hb])]
        simp
    rw [hEq]
    refine hmargerr.trans ?_
    have hcard : ((liveRight G).card : ℝ) ≤ (Fintype.card Ed : ℝ) := by
      exact_mod_cast card_liveRight_le G
    rw [div_le_div_iff_of_pos_right hMR]
    linarith
  · intro b hb
    have hlive := hmarglive b hb
    rw [Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_filter.1 he).2] :
      ∀ e ∈ incident G b,
        |(cb (G.right e) e : ℝ) / (K : ℝ) - G.weight e / rightMass G b|
          = |(cb b e : ℝ) / (K : ℝ) - G.weight e / rightMass G b|)]
    exact (hcbspec b hlive).2

end Existence

/-! ## §7  Rounding to a prescribed `ℓ¹` budget

`roundDen n η` is a denominator that achieves error `η/2` on a level with `n` atoms.  It is
`⌈4n/η⌉₊ + 1`, **linear in the number of atoms** at fixed `η`, which makes the
whole construction polynomial. -/

section Budget

variable (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) [Fintype Ed]

/-- The denominator `⌈4n/η⌉₊ + 1`, which achieves `ℓ¹` error `η/2` on a level with `n` atoms. -/
def roundDen (n : ℕ) (η : ℝ) : ℕ := ⌈4 * (n : ℝ) / η⌉₊ + 1

theorem roundDen_pos (n : ℕ) (η : ℝ) : 0 < roundDen n η := Nat.succ_pos _

/-- **The defining property of `roundDen`.** -/
theorem round_err_le (n : ℕ) {η : ℝ} (hη : 0 < η) :
    2 * (n : ℝ) / (roundDen n η : ℝ) ≤ η / 2 := by
  have hD : (4 * (n : ℝ) / η) ≤ (roundDen n η : ℝ) := by
    have h1 : (4 * (n : ℝ) / η) ≤ (⌈4 * (n : ℝ) / η⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈4 * (n : ℝ) / η⌉₊ : ℕ) : ℝ) ≤ (roundDen n η : ℝ) := by
      rw [roundDen]; push_cast; linarith
    linarith
  have hDpos : (0 : ℝ) < (roundDen n η : ℝ) := by
    exact_mod_cast roundDen_pos n η
  rw [div_le_div_iff₀ hDpos (by norm_num : (0:ℝ) < 2)]
  have h4 : 4 * (n : ℝ) ≤ η * (roundDen n η : ℝ) := by
    have := mul_le_mul_of_nonneg_left hD hη.le
    rwa [mul_div_cancel₀ _ (ne_of_gt hη)] at this
  linarith

/-- **Rounding data of polynomial denominators, at `ℓ¹` cost `η`.**  Both denominators are
`roundDen |Ed| η = ⌈4|Ed|/η⌉₊ + 1`, **linear in the number of edges** at fixed `η`.  Nothing here
refers to `Fintype.card B`, which for the chain's own game is exponential in the number of
variables. -/
theorem exists_roundingData_of_le {η : ℝ} (hη : 0 < η) :
    ∃ R : RoundingData G (roundDen (Fintype.card Ed) η) (roundDen (Fintype.card Ed) η),
      ∑ e ∈ G.edges,
        |roundedWeight G (roundDen (Fintype.card Ed) η) (roundDen (Fintype.card Ed) η) R e
          - G.weight e| ≤ η := by
  obtain ⟨R, hmarg, hcond⟩ := exists_roundingData G
    (roundDen_pos (Fintype.card Ed) η) (roundDen_pos (Fintype.card Ed) η)
  refine ⟨R, ?_⟩
  have hbound := sum_abs_roundedWeight_sub R (roundDen_pos (Fintype.card Ed) η)
    (roundDen_pos (Fintype.card Ed) η) (by positivity) hmarg fun b hb _ => hcond b hb
  have hK := round_err_le (Fintype.card Ed) hη
  linarith

end Budget

end Rounded

/-! ## §8  The bundled level

`roundedBundled` is `roundedGame` on a `WeightedBundledGame`; it changes none of the five sizes,
so the size bounds for the subsequent conversion apply unchanged. -/

section Bundled

/-- The rounded bundled game: same vertices, same alphabets, same edge index, rounded weights. -/
def roundedBundled (G : WeightedBundledGame) {M K : ℕ} (R : RoundingData G.game M K)
    (hM : 0 < M) (hK : 0 < K) : WeightedBundledGame where
  nA := G.nA
  nB := G.nB
  sA := G.sA
  sB := G.sB
  nE := G.nE
  game := roundedGame G.game R hM hK

@[simp] theorem roundedBundled_sA (G : WeightedBundledGame) {M K : ℕ}
    (R : RoundingData G.game M K) (hM : 0 < M) (hK : 0 < K) :
    (roundedBundled G R hM hK).sA = G.sA := rfl

@[simp] theorem roundedBundled_game (G : WeightedBundledGame) {M K : ℕ}
    (R : RoundingData G.game M K) (hM : 0 < M) (hK : 0 < K) :
    (roundedBundled G R hM hK).game = roundedGame G.game R hM hK := rfl

/-- Rounding preserves the `d`-to-`1` structure at the bundled level too. -/
theorem roundedBundled_isDTo1 (G : WeightedBundledGame) {M K : ℕ}
    (R : RoundingData G.game M K) (hM : 0 < M) (hK : 0 < K) {d : ℕ} (h : G.IsDTo1 d) :
    (roundedBundled G R hM hK).IsDTo1 d := h

/-- **YES at the bundled level.** -/
theorem roundedBundled_yes (G : WeightedBundledGame) {M K : ℕ}
    (R : RoundingData G.game M K) (hM : 0 < M) (hK : 0 < K) {η t : ℝ}
    (hl1 : ∑ e ∈ G.game.edges, |roundedWeight G.game M K R e - G.game.weight e| ≤ η)
    (h : G.Yes t) : (roundedBundled G R hM hK).Yes (t - η) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨toRoundedAssignment R hM hK c, roundedGame_value_ge R hM hK hl1 c hc⟩

/-- **NO at the bundled level.** -/
theorem roundedBundled_no (G : WeightedBundledGame) {M K : ℕ}
    (R : RoundingData G.game M K) (hM : 0 < M) (hK : 0 < K) {η t : ℝ}
    (hl1 : ∑ e ∈ G.game.edges, |roundedWeight G.game M K R e - G.game.weight e| ≤ η)
    (h : G.No t) : (roundedBundled G R hM hK).No (t + η) :=
  fun c => roundedGame_value_le R hM hK hl1 h c

/-! ### §8.1  The composite scale, with no `lcm`

This is `DenominatorSize.hasScale_convertedBundled` with `isScaledInt_pairWeight` replaced by
`isScaledInt_pairWeight_roundedGame`.  The `lcm{1,…,D}` factor, which §9.2 of
`UniqueGames.DKKMS.TheoremB.DenominatorSize` shows is attained for a general source, does not
appear. -/

open WeightedTwoToOneSquare WeightedUnique in
theorem hasScale_convertedBundled_rounded (G : WeightedBundledGame) {M K : ℕ}
    (R : RoundingData G.game M K) (hM : 0 < M) (hK : 0 < K)
    (hG' : (roundedBundled G R hM hK).IsDTo1 2) {d : ℕ} (hd : 0 < d)
    {δ : ℝ} (hδ : 0 ≤ δ) (hη : IsScaledInt d (appendixPaddingMass (2 * δ))) :
    HasScale (convertedBundled (roundedBundled G R hM hK) hG' δ hδ)
      (d * (2 * (M * K * K))) := by
  refine ⟨Nat.mul_pos hd (Nat.mul_pos two_pos
    (Nat.mul_pos (Nat.mul_pos hM hK) hK)), fun e => ?_⟩
  have hsq : ∀ p, IsScaledInt (M * K * K)
      ((squareGame (roundedBundled G R hM hK).game hG').weight p) := fun p =>
    isScaledInt_pairWeight_roundedGame R hM hK p
  have hsp := isScaledInt_splitGame (squareGame (roundedBundled G R hM hK).game hG')
    (squareGame_twoToTwoSplit (roundedBundled G R hM hK).game hG') hsq
  exact isScaledInt_addPerfectMass _ (appendixPaddingMass_nonneg (by linarith))
    (appendixPaddingMass_le_one (by linarith)) hη hsp _

end Bundled

/-! ## §9  The end-to-end conversion with rounding

Round first, then run the conversion of `UniqueGames.DKKMS.TheoremB.DenominatorSize` at the
slightly larger padding parameter `δ + η`.
The YES side is unaffected (`convertedBundled` always emits `Yes (1/2)`); the NO side degrades
from `6δ` to `6(δ+η)`, which the chain absorbs by `WeightedBundledGame.no_mono` after choosing
`δ` and `η` with `6(δ+η) ≤ ε`; both are constants fixed before the instance.

The scale is `den(4(δ+η)/(1+4(δ+η))) · 2 · K³` with `K = roundDen nE η`, i.e.

```
N = c(δ,η) · 2 · (⌈4·nE/η⌉ + 1)³
```

a degree-`3` polynomial in the number of *edges* of the 2-to-1 game, with the constant
depending only on the target parameters.  Nothing depends on `nB`, which for `foldedBundled` is
exponential.  Compare `DenominatorSize.lcm_den_uniqueReduction_foldedBundled_le`, whose bound
carries `lcm{1,…,D}` and is therefore exponential in `D`. -/

section EndToEnd

open WeightedUnique

/-- **The rounded conversion, end to end.**  A `2`-to-`1` bundled game, rounded to `ℓ¹` budget
`η` and then converted at padding `δ + η`, yields a Unique Game with the same `sA`, completeness
`1/2`, soundness `6(δ+η)`, and a weight denominator that is **polynomial in the source's size**. -/
theorem exists_rounded_unique (G : WeightedBundledGame) (hG : G.IsDTo1 2)
    (δ η : ℚ) (hδ : 0 ≤ δ) (hη : 0 < η) :
    ∃ (G'' : WeightedBundledGame) (N : ℕ),
      G''.sA = G.sA ∧ G''.IsUniqueGame ∧
      (G.Yes (1 - (δ : ℝ)) → G''.Yes (1 / 2)) ∧
      (G.No (δ : ℝ) → G''.No (6 * ((δ + η : ℚ) : ℝ))) ∧
      HasScale G'' N ∧
      N = (2 * (2 * (δ + η)) / (1 + 2 * (2 * (δ + η))) : ℚ).den *
        (2 * (roundDen G.nE (η : ℝ) * roundDen G.nE (η : ℝ) * roundDen G.nE (η : ℝ))) := by
  classical
  have hηR : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη
  have hδR : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  obtain ⟨R, hl1⟩ := exists_roundingData_of_le G.game hηR
  have hM : 0 < roundDen (Fintype.card (Fin G.nE)) (η : ℝ) := roundDen_pos _ _
  have hK : 0 < roundDen (Fintype.card (Fin G.nE)) (η : ℝ) := roundDen_pos _ _
  have hG'2 : (roundedBundled G R hM hK).IsDTo1 2 := roundedBundled_isDTo1 G R hM hK hG
  have hp0 : (0 : ℝ) ≤ ((δ + η : ℚ) : ℝ) := by push_cast; linarith
  refine ⟨convertedBundled (roundedBundled G R hM hK) hG'2 ((δ + η : ℚ) : ℝ) hp0, _,
    rfl, convertedBundled_isUniqueGame _ _ _ _, ?_, ?_,
    hasScale_convertedBundled_rounded G R hM hK hG'2
      (2 * (2 * (δ + η)) / (1 + 2 * (2 * (δ + η))) : ℚ).pos hp0
      (isScaledInt_padding_ratCast (δ + η)), by simp⟩
  · intro hy
    refine convertedBundled_yes _ hG'2 _ hp0 ?_
    have h := roundedBundled_yes G R hM hK hl1 hy
    have hcast : (1 : ℝ) - (δ : ℝ) - (η : ℝ) = 1 - ((δ + η : ℚ) : ℝ) := by push_cast; ring
    rwa [hcast] at h
  · intro hn
    refine convertedBundled_no _ hG'2 _ hp0 ?_
    have h := roundedBundled_no G R hM hK hl1 hn
    have hcast : (δ : ℝ) + (η : ℝ) = ((δ + η : ℚ) : ℝ) := by push_cast; ring
    rwa [hcast] at h

/-- **The lcm bound required by the presentation half of Theorem B.**
`UniqueGames.DKKMS.MultPresentation.lcm_den_le_of_gapReducesPoly` asks that the lcm of the
denominators of the emitted game's weights be polynomially bounded, because
`multWeightedGameEncoding` writes the multiplicities in unary.  After rounding, that lcm is at
most

`den(4(δ+η)/(1+4(δ+η))) · 2 · (⌈4·nE/η⌉₊ + 1)³`,

a degree-`3` polynomial in the source 2-to-1 game's edge count. -/
theorem exists_rounded_unique_lcm_den (G : WeightedBundledGame) (hG : G.IsDTo1 2)
    (δ η : ℚ) (hδ : 0 ≤ δ) (hη : 0 < η) :
    ∃ (G'' : WeightedBundledGame) (N : ℕ),
      G''.sA = G.sA ∧ G''.IsUniqueGame ∧
      (G.Yes (1 - (δ : ℝ)) → G''.Yes (1 / 2)) ∧
      (G.No (δ : ℝ) → G''.No (6 * ((δ + η : ℚ) : ℝ))) ∧
      N = (2 * (2 * (δ + η)) / (1 + 2 * (2 * (δ + η))) : ℚ).den *
        (2 * (roundDen G.nE (η : ℝ) * roundDen G.nE (η : ℝ) * roundDen G.nE (η : ℝ))) ∧
      ∀ r : Fin G''.nE → ℚ, (∀ e, ((r e : ℚ) : ℝ) = G''.game.weight e) →
        (Finset.univ.lcm fun e => (r e).den) ≤ N := by
  obtain ⟨G'', N, hsA, hU, hy, hn, hscale, hN⟩ := exists_rounded_unique G hG δ η hδ hη
  exact ⟨G'', N, hsA, hU, hy, hn, hN, fun r hr => lcm_den_le_of_hasScale hscale r hr⟩

end EndToEnd

/-! ## §10  Sanity: the construction is not vacuous

`exists_rounded_unique`'s hypotheses are satisfiable, and on a concrete `2`-to-`1` game the
conclusion is a Unique Game with completeness `1/2` and an explicit finite scale. -/

section Sanity

/-- **A worked instance.**  `perfectProjectionBundledGame 1` is a one-edge `2`-to-`1` game of
value `1`.  Rounding it at `η = 1` and converting at padding `0 + 1` gives a Unique Game with
`Yes (1/2)` and scale `den(4/5) · 2 · 5³ = 1250`. -/
theorem rounded_unique_perfectProjection :
    ∃ (G'' : WeightedBundledGame) (N : ℕ),
      G''.sA = 2 ∧ G''.IsUniqueGame ∧ G''.Yes (1 / 2) ∧ HasScale G'' N ∧ N = 1250 := by
  obtain ⟨G'', N, hsA, hU, hyes, -, hscale, hN⟩ :=
    exists_rounded_unique (perfectProjectionBundledGame 1)
      (perfectProjectionBundledGame_isDTo1 1) 0 1 le_rfl one_pos
  refine ⟨G'', N, by rw [hsA]; rfl, hU, hyes ?_, hscale, ?_⟩
  · obtain ⟨c, hc⟩ := perfectProjectionBundledGame_yes 1
    exact ⟨c, by push_cast; linarith⟩
  · rw [hN]
    norm_num [roundDen, perfectProjectionBundledGame]

end Sanity

end RoundedSquare

end UniqueGames.DKKMS
