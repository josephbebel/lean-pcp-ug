import Grassmann.NonExpanding.Levels
import Grassmann.NonExpanding.Zoom
import Grassmann.NonExpanding.Counting

/-!
# Appendix B of Dinur–Khot–Kindler–Minzer–Safra: proof of Claim 2.18

Appendix B of Dinur–Khot–Kindler–Minzer–Safra, *On Non-Optimally Expanding Sets in Grassmann
Graphs* (ECCC TR17-094), proves Claim 2.18 out of three propositions about the
inclusion–exclusion sequence `a_d(m)` (`aSeq`), defined implicitly by

`a_d(m) + ∑_{n<m} [d+m choose d+n] a_d(n) = 1`,   `a_d(0) = 1`,

with `a_d(m) = 0` read for negative `m`.

* **Proposition B.1** (`propositionB1`): `∑_{dim(R_i ∩ L_j) ≥ d} f(R_i)
  = ∑_{r=d}^{j} a_d(r-d) ∑_{R_r ⊆ L_j} ∑_{R_i ⊇ R_r} f(R_i)`.
* **Proposition B.2** (`propositionB2`): the same with `= d` in place of `≥ d`, at the cost of
  the differences `a_d(r-d) - a_{d+1}(r-d-1)` and the factor `[k-r choose i-r]`.
* **Proposition B.3** (`propositionB3`): the crude bound `|a_d(m)| ≤ (m+1) 2^{m(d+m)}`, which
  is what turns Claim 2.18's `β`'s into the printed `2^{6ℓ²}` and `2^{7ℓ²-k}`.

`claim218` (in `Grassmann.NonExpanding.Eigenspaces`) states the conclusion and uses these
three propositions.

The file also proves subspace counts used in Appendix A and §5: the number of subspaces below
or above a given one (`card_grSlice_bot`, `card_grSlice_top`), the bound on how far
conditioning a random `J`-space above `R` to meet `X` only in `R` moves an average
(`abs_avgOn_meet_sub_zoomIn_le`, used for Lemmas A.2, A.4 and 5.1), and the one-step collapse
of a double sum behind Lemma A.2 (`sum_grSlice_sum_subVertices_notLe`).
-/

noncomputable section

namespace Grassmann.NonExpanding

open Boolean Boolean

universe u

/-- The inclusion–exclusion sequence `a_d(m)` of Appendix B, defined by
`a_d(0) = 1` and `a_d(m) = 1 - ∑_{n<m} [d+m choose d+n] a_d(n)`. -/
def aSeq (d : ℕ) : ℕ → ℝ
  | 0 => 1
  | (m + 1) =>
      1 - ∑ n ∈ (Finset.range (m + 1)).attach,
        (gauss2 (d + m + 1) (d + (n : ℕ)) : ℝ) * aSeq d (n : ℕ)
  decreasing_by exact Finset.mem_range.mp n.2

@[simp] theorem aSeq_zero (d : ℕ) : aSeq d 0 = 1 := by
  rw [aSeq]

/-- The defining relation of `a_d`, in the form the paper uses it. -/
theorem aSeq_sum (d m : ℕ) :
    aSeq d (m + 1)
      + ∑ n ∈ (Finset.range (m + 1)).attach,
          (gauss2 (d + m + 1) (d + (n : ℕ)) : ℝ) * aSeq d (n : ℕ) = 1 := by
  rw [aSeq]
  ring

/-- The recurrence of `a_d` with the `attach` removed. -/
theorem aSeq_succ (d m : ℕ) :
    aSeq d (m + 1)
      = 1 - ∑ n ∈ Finset.range (m + 1), (gauss2 (d + m + 1) (d + n) : ℝ) * aSeq d n := by
  rw [aSeq, Finset.sum_attach (Finset.range (m + 1))
    (fun n => (gauss2 (d + m + 1) (d + n) : ℝ) * aSeq d n)]

/-! ## Proposition B.3

`|a_d(m)| ≤ (m+1) 2^{m(d+m)}`, by strong induction on `m`.

Writing `T = (m+1)(d+m+1)` for the target exponent at `m+1`, the `n`-th term of the
recurrence is bounded, via `gauss2_le_two_pow` and the inductive hypothesis, by
`(n+1) 2^{T - n(m+1-n)}`.  The saving `n(m+1-n)` is at least `m` for every `1 ≤ n ≤ m` —
two positive integers summing to `m+1` have product at least `m` — so every term except
`n = 0` is damped by a full factor `2^{-m}`, and only the polynomially many of them have to
be summed.

**Note on the printed proof.**  The chain there bounds `∑_{n≤m}(n+1)2^{-n}` by
`(m+1)∑_{n≤m}2^{-n}` and then by `m+1`, dropping the factor `∑_{n≤m}2^{-n} ≤ 2`; with that
factor restored the last two printed steps do not close.  The statement is true as printed,
and the argument below reaches it with room to spare by using the sharper exponent saving
`n(m+1-n) ≥ m` in place of `n(m+1-n) ≥ n`.
-/

/-- The exponent saving: for `1 ≤ j ≤ m` the term at `j` loses a full `2^m` against the
target exponent, because `j(m+1-j) ≥ m`. -/
theorem aSeq_exp_le (d : ℕ) {m j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    (d + m + 1) * (m + 1 - j) + j * (d + j) + m ≤ (m + 1) * (d + m + 1) := by
  obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, m = a + b + 1 := ⟨m - a - 1, by omega⟩
  rw [show a + b + 1 + 1 - (a + 1) = b + 1 from by omega]
  nlinarith [Nat.zero_le (a * b)]

/-- The polynomial-versus-exponential estimate that absorbs the surviving terms. -/
theorem propositionB3_sum_le (m : ℕ) :
    (∑ n ∈ Finset.range m, ((n : ℝ) + 2)) + 1 ≤ ((m : ℝ) + 1) * 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    rw [Finset.sum_range_succ, pow_succ]
    push_cast
    nlinarith [ih, hpow]

/-- **Proposition B.3.**  `|a_d(m)| ≤ (m+1) 2^{m(d+m)}`. -/
theorem propositionB3 (d m : ℕ) :
    |aSeq d m| ≤ ((m : ℝ) + 1) * (2 : ℝ) ^ (m * (d + m)) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  match m with
  | 0 => simp
  | (m + 1) =>
    -- `T = (m+1)(d+m+1) = T' + m`; every term but the first is bounded by `·2^{T'}`.
    obtain ⟨T', hT⟩ : ∃ T', (m + 1) * (d + m + 1) = T' + m := by
      refine ⟨(m + 1) * (d + m + 1) - m, ?_⟩
      have hle : m ≤ (m + 1) * (d + m + 1) := by nlinarith
      omega
    have hgoalexp : (m + 1) * (d + (m + 1)) = T' + m := by
      rw [← hT]; ring_nf
    have hT'pow : (1 : ℝ) ≤ 2 ^ T' := one_le_pow₀ (by norm_num)
    -- Each term with index `n + 1`.
    have hterm : ∀ n ∈ Finset.range m,
        |(gauss2 (d + m + 1) (d + (n + 1)) : ℝ) * aSeq d (n + 1)|
          ≤ ((n : ℝ) + 2) * 2 ^ T' := by
      intro n hn
      rw [Finset.mem_range] at hn
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (gauss2 (d + m + 1) (d + (n + 1)) : ℝ))]
      have hg : (gauss2 (d + m + 1) (d + (n + 1)) : ℝ)
          ≤ 2 ^ ((d + m + 1) * (m + 1 - (n + 1))) := by
        have h := gauss2_le_two_pow (d + m + 1) (d + (n + 1))
        rw [show d + m + 1 - (d + (n + 1)) = m + 1 - (n + 1) from by omega] at h
        exact_mod_cast h
      have ha : |aSeq d (n + 1)| ≤ ((n : ℝ) + 2) * 2 ^ ((n + 1) * (d + (n + 1))) := by
        have h := ih (n + 1) (by omega)
        push_cast at h
        convert h using 2
        ring
      have hAB : (d + m + 1) * (m + 1 - (n + 1)) + (n + 1) * (d + (n + 1)) ≤ T' := by
        have h := aSeq_exp_le d (m := m) (j := n + 1) (by omega) (by omega)
        rw [hT] at h
        exact Nat.le_of_add_le_add_right h
      have hstep : (gauss2 (d + m + 1) (d + (n + 1)) : ℝ) * |aSeq d (n + 1)|
          ≤ 2 ^ ((d + m + 1) * (m + 1 - (n + 1)))
            * (((n : ℝ) + 2) * 2 ^ ((n + 1) * (d + (n + 1)))) :=
        mul_le_mul hg ha (abs_nonneg _) (by positivity)
      refine hstep.trans ?_
      rw [show (2 : ℝ) ^ ((d + m + 1) * (m + 1 - (n + 1)))
            * (((n : ℝ) + 2) * 2 ^ ((n + 1) * (d + (n + 1))))
          = ((n : ℝ) + 2)
            * 2 ^ ((d + m + 1) * (m + 1 - (n + 1)) + (n + 1) * (d + (n + 1))) from by
        rw [pow_add]; ring]
      have hpow := pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) hAB
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    -- The `n = 0` term.
    have hzero : |(gauss2 (d + m + 1) (d + 0) : ℝ) * aSeq d 0| ≤ 2 ^ T' * 2 ^ m := by
      rw [aSeq_zero, mul_one,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (gauss2 (d + m + 1) (d + 0) : ℝ))]
      have h := gauss2_le_two_pow (d + m + 1) (d + 0)
      rw [show d + m + 1 - (d + 0) = m + 1 from by omega] at h
      have h' : (gauss2 (d + m + 1) (d + 0) : ℝ) ≤ 2 ^ ((d + m + 1) * (m + 1)) := by
        exact_mod_cast h
      refine h'.trans ?_
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by rw [← hT]; ring_nf; omega)
    rw [aSeq_succ, Finset.sum_range_succ' (fun n => (gauss2 (d + m + 1) (d + n) : ℝ) * aSeq d n) m]
    have hbound : |(1 : ℝ) - ((∑ n ∈ Finset.range m,
          (gauss2 (d + m + 1) (d + (n + 1)) : ℝ) * aSeq d (n + 1))
        + (gauss2 (d + m + 1) (d + 0) : ℝ) * aSeq d 0)|
        ≤ 1 + ((∑ n ∈ Finset.range m, ((n : ℝ) + 2)) * 2 ^ T' + 2 ^ T' * 2 ^ m) := by
      refine (abs_sub _ _).trans ?_
      have habs := (Finset.abs_sum_le_sum_abs
        (fun n => (gauss2 (d + m + 1) (d + (n + 1)) : ℝ) * aSeq d (n + 1))
        (Finset.range m)).trans (Finset.sum_le_sum hterm)
      have hsplit := (abs_add_le _ _).trans (add_le_add habs hzero)
      rw [← Finset.sum_mul] at hsplit
      simpa using add_le_add_left hsplit 1
    refine hbound.trans ?_
    rw [hgoalexp, pow_add]
    have hsum := propositionB3_sum_le m
    have hm : (0 : ℝ) ≤ 2 ^ m := by positivity
    push_cast
    nlinarith [hT'pow, hsum, hm, mul_nonneg hm (le_of_lt (by positivity : (0:ℝ) < 2 ^ T'))]

/-! ## The coefficient of `f(R_i)` in Proposition B.1

The whole content of Proposition B.1 is that on its right-hand side each `R_i` is counted with
total coefficient `1` when `dim(R_i ∩ L_j) ≥ d` and `0` otherwise.  Fixing `R_i` and writing
`D = dim(R_i ∩ L_j)`, the `R_r` contributing at index `r` are exactly the `r`-subspaces of
`R_i ∩ L_j`, of which there are `[D r]`; so the coefficient is `∑_{r=d}^{j} a_d(r-d) [D r]`,
and that is what the two lemmas here evaluate.
-/

/-- The defining relation of `a_d`, read as "the coefficients sum to `1`":
`∑_{n≤M} a_d(n) [d+M, d+n] = 1`.

The `n = M` term is `a_d(M)` since `[d+M, d+M] = 1`, and the rest is `1 - a_d(M)` by the
recurrence `aSeq_succ`. -/
theorem aSeq_coeff_sum (d : ℕ) : ∀ M : ℕ,
    ∑ n ∈ Finset.range (M + 1), aSeq d n * (gauss2 (d + M) (d + n) : ℝ) = 1 := by
  intro M
  match M with
  | 0 => simp
  | (m + 1) =>
    rw [Finset.sum_range_succ, gauss2_self]
    have hcong : ∀ n ∈ Finset.range (m + 1),
        aSeq d n * (gauss2 (d + (m + 1)) (d + n) : ℝ)
          = (gauss2 (d + m + 1) (d + n) : ℝ) * aSeq d n := by
      intro n _
      rw [show d + (m + 1) = d + m + 1 from by omega]
      ring
    rw [Finset.sum_congr rfl hcong, aSeq_succ]
    push_cast
    ring

/-- **The coefficient of `f(R_i)`.**  With `D = dim(R_i ∩ L_j) ≤ j`,
`∑_{r=d}^{j} a_d(r-d) [D r]` is `1` when `d ≤ D` and `0` otherwise.

Below `d` there is nothing to sum; above `D` the Gaussian coefficients vanish, so the range
collapses to `[d, D]`, which is `aSeq_coeff_sum` after the shift `r = d + n`. -/
theorem coeffB1 (d j D : ℕ) (hDj : D ≤ j) :
    ∑ r ∈ Finset.Icc d j, aSeq d (r - d) * (gauss2 D r : ℝ) = if d ≤ D then 1 else 0 := by
  split_ifs with hdD
  · obtain ⟨M, rfl⟩ : ∃ M, D = d + M := ⟨D - d, by omega⟩
    -- Terms with `r > d + M` vanish, so the range collapses to `Icc d (d+M)`.
    have hcollapse : ∑ r ∈ Finset.Icc d (d + M), aSeq d (r - d) * (gauss2 (d + M) r : ℝ)
        = ∑ r ∈ Finset.Icc d j, aSeq d (r - d) * (gauss2 (d + M) r : ℝ) := by
      refine Finset.sum_subset ?_ ?_
      · intro r hr
        rw [Finset.mem_Icc] at hr ⊢
        omega
      · intro r hr hrn
        rw [Finset.mem_Icc] at hr hrn
        rw [gauss2_eq_zero_of_lt (by omega)]
        simp
    rw [← hcollapse]
    -- Shift `r = d + n`.
    have hshift : ∑ r ∈ Finset.Icc d (d + M), aSeq d (r - d) * (gauss2 (d + M) r : ℝ)
        = ∑ n ∈ Finset.range (M + 1), aSeq d n * (gauss2 (d + M) (d + n) : ℝ) := by
      refine Finset.sum_nbij' (i := fun r => r - d) (j := fun n => d + n) ?_ ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_Icc] at hr
        rw [Finset.mem_range]
        omega
      · intro n hn
        rw [Finset.mem_range] at hn
        rw [Finset.mem_Icc]
        omega
      · intro r hr
        rw [Finset.mem_Icc] at hr
        omega
      · intro n _
        omega
      · intro r hr
        rw [Finset.mem_Icc] at hr
        rw [show d + (r - d) = r from by omega]
    rw [hshift]
    exact aSeq_coeff_sum d M
  · refine Finset.sum_eq_zero fun r hr => ?_
    rw [Finset.mem_Icc] at hr
    rw [gauss2_eq_zero_of_lt (by omega)]
    simp

/-! ## Cross-check on the subspace count

Appendix B is the first place the paper uses `[k i]` as an actual *count* rather than as the
solution of the Pascal recurrence, so it is where the identification made in
`Grassmann.NonExpanding.Counting` first matters.

`card_grVertex_eq_gauss2` reaches the count through `Grassmann.grCard` and the incidence
recursion; `card_grVertex_one` (proved in `Grassmann.NonExpanding.Levels` for Fact 2.3) reaches
the `i = 1` case independently, by matching lines with nonzero vectors.  They agree — an
independent confirmation that `gauss2` is normalised the way the paper's `[k i]` is.
-/

example {W : Type u} [AddCommGroup W] [Module F2 W] [Finite W] [Module.Finite F2 W] :
    Nat.card (GrVertex 1 W) + 1 = 2 ^ Module.finrank F2 W := by
  rw [card_grVertex_eq_gauss2, gauss2_one_add_one]

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

section AppendixB

variable [Fintype V] [DecidableEq V]

/-! ## The subspace count in the form Proposition B.1 needs -/

omit [DecidableEq V] in
/-- The `r`-dimensional subspaces of a submodule `X` number `[dim X, r]`.

This is `card_grVertex_eq_gauss2` transported along `card_grSlice_eq_card_grVertex` at
`A = ⊥`, where the interval ambient `intervalAmbient ⊥ X` is `X` itself up to dimension. -/
theorem card_grSlice_bot (r : ℕ) (X : Submodule F2 V) :
    (grSlice r (⊥ : Submodule F2 V) X).card = gauss2 (Module.finrank F2 X) r := by
  classical
  have hbot : Module.finrank F2 (⊥ : Submodule F2 V) = 0 := by simp
  have hcard := card_grSlice_eq_card_grVertex (ell := r)
    (bot_le : (⊥ : Submodule F2 V) ≤ X) hbot (by omega : r = 0 + r)
  have hdim : Module.finrank F2 (intervalAmbient (⊥ : Submodule F2 V) X)
      = Module.finrank F2 X := by
    have hfa := finrank_intervalAmbient (bot_le : (⊥ : Submodule F2 V) ≤ X)
    unfold grCoorder submoduleCodim at hfa
    rw [hbot] at hfa
    have hle : Module.finrank F2 X ≤ Module.finrank F2 V := Submodule.finrank_le X
    omega
  rw [hcard, ← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2, hdim]

omit [DecidableEq V] in
/-- The `t`-dimensional subspaces *above* a submodule `X` number `[k - dim X, t - dim X]`.

`dim X ≤ t` is required: above that there are none, while `[k - dim X, 0] = 1`. -/
theorem card_grSlice_top (t : ℕ) (X : Submodule F2 V) (hX : Module.finrank F2 X ≤ t) :
    (grSlice t X ⊤).card
      = gauss2 (Module.finrank F2 V - Module.finrank F2 X) (t - Module.finrank F2 X) := by
  classical
  have hrk : Module.finrank F2 X ≤ Module.finrank F2 V := Submodule.finrank_le _
  have hc := card_grSlice_eq_card_grVertex (ell := t) (le_top : X ≤ ⊤) rfl
    (by omega : t = Module.finrank F2 X + (t - Module.finrank F2 X))
  have hdim : Module.finrank F2 (intervalAmbient X (⊤ : Submodule F2 V))
      = Module.finrank F2 V - Module.finrank F2 X := by
    have hfa := finrank_intervalAmbient (le_top : X ≤ ⊤)
    unfold grCoorder submoduleCodim at hfa
    rw [finrank_top] at hfa
    omega
  rw [hc, ← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2, hdim]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- Above the dimension there is nothing: no `t`-space contains an `X` of dimension `> t`. -/
theorem card_grSlice_top_eq_zero (t : ℕ) (X : Submodule F2 V) (hX : t < Module.finrank F2 X) :
    (grSlice t X ⊤).card = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro L hL
  rw [mem_grSlice] at hL
  have := Submodule.finrank_mono hL.1
  rw [L.2] at this
  omega

/-! ### How spread out a random `J`-space above `R` is

Lemmas A.2, A.4 and 5.1 all compare `E_{L_J : L_J ⊓ X = R}[g]` with the unconditional
`E_{L_J ⊇ R}[g] = μ_{R,in}(g)`.  The comparison is `abs_avgOn_sub_avgOn_le` applied to the
inclusion `{L_J ⊇ R, L_J ⊓ X ≤ R} ⊆ {L_J ⊇ R}`, so what is needed is that the exceptional
part is a `2^{dim X + J - k}`-fraction: a `J`-space above `R` that meets `X` outside `R`
contains `R + ⟨x⟩` for one of the `< 2^{dim X}` points `x ∈ X`, and there are only
`[k-r-1, J-r-1]` of those.
-/

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The exceptional count.**  Of the `J`-spaces above an `r`-dimensional `R ≤ X`, at most
`2^{dim X}·[k-r-1, J-r-1]` meet `X` outside `R`. -/
theorem card_grSlice_meet_outside_le {J r : ℕ} (R X : Submodule F2 V)
    (hR : Module.finrank F2 R = r) (hrJ : r < J) :
    ((grSlice J R ⊤).filter
        (fun L : GrVertex J V => ¬ ((L : Submodule F2 V) ⊓ X ≤ R))).card
      ≤ 2 ^ Module.finrank F2 X
        * gauss2 (Module.finrank F2 V - r - 1) (J - r - 1) := by
  classical
  set T : Finset V := Finset.univ.filter (fun x => x ∈ X ∧ x ∉ R) with hT
  -- Every exceptional `L` contains `R + ⟨x⟩` for some `x ∈ X \ R`.
  have hsub : (grSlice J R ⊤).filter (fun L : GrVertex J V => ¬ ((L : Submodule F2 V) ⊓ X ≤ R))
      ⊆ T.biUnion (fun x => grSlice J (R ⊔ Submodule.span F2 {x}) ⊤) := by
    intro L hL
    rw [Finset.mem_filter, mem_grSlice] at hL
    obtain ⟨⟨hRL, -⟩, hnot⟩ := hL
    rw [IsConcreteLE.not_le_iff_exists] at hnot
    obtain ⟨x, hxmem, hxR⟩ := hnot
    rw [Submodule.mem_inf] at hxmem
    refine Finset.mem_biUnion.mpr ⟨x, ?_, ?_⟩
    · rw [hT, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hxmem.2, hxR⟩
    · rw [mem_grSlice]
      exact ⟨sup_le hRL (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxmem.1)),
        le_top⟩
  -- Each of them contributes `[k-r-1, J-r-1]` spaces.
  have hcard : ∀ x ∈ T,
      (grSlice J (R ⊔ Submodule.span F2 {x}) ⊤).card
        = gauss2 (Module.finrank F2 V - r - 1) (J - r - 1) := by
    intro x hx
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hdim : Module.finrank F2 (R ⊔ Submodule.span F2 {x} : Submodule F2 V) = r + 1 := by
      rw [← hR]
      exact Submodule.finrank_sup_span_singleton hx.2
    rw [card_grSlice_top J _ (by omega), hdim]
    congr 1
  -- `|T| ≤ 2^{dim X}`.
  have hTcard : T.card ≤ 2 ^ Module.finrank F2 X := by
    have hTX : T ⊆ Finset.univ.filter (fun x => x ∈ X) := by
      intro x hx
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.1
    refine le_trans (Finset.card_le_card hTX) (le_of_eq ?_)
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact card_eq_two_pow_finrank (W := (X : Submodule F2 V))
  calc ((grSlice J R ⊤).filter
          (fun L : GrVertex J V => ¬ ((L : Submodule F2 V) ⊓ X ≤ R))).card
      ≤ (T.biUnion (fun x => grSlice J (R ⊔ Submodule.span F2 {x}) ⊤)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ x ∈ T, (grSlice J (R ⊔ Submodule.span F2 {x}) ⊤).card :=
        Finset.card_biUnion_le
    _ = T.card * gauss2 (Module.finrank F2 V - r - 1) (J - r - 1) := by
        rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ Module.finrank F2 X
          * gauss2 (Module.finrank F2 V - r - 1) (J - r - 1) :=
        Nat.mul_le_mul_right _ hTcard

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The exceptional fraction is `2^{dim X + J - k + 1}`.** -/
theorem exceptional_fraction_le {J r : ℕ} (R X : Submodule F2 V)
    (hR : Module.finrank F2 R = r) (hrJ : r < J)
    (hJk : J ≤ Module.finrank F2 V) :
    ((((grSlice J R ⊤) \ (grSlice J R ⊤).filter
          (fun L : GrVertex J V => (L : Submodule F2 V) ⊓ X ≤ R)).card : ℝ))
        / (((grSlice J R ⊤).card : ℝ))
      ≤ (2 : ℝ) ^ Module.finrank F2 X
          * ((2 : ℝ) ^ (J - r + 1) / (2 : ℝ) ^ (Module.finrank F2 V - r)) := by
  classical
  have hslice : (grSlice J R ⊤).card
      = gauss2 (Module.finrank F2 V - r) (J - r) := by
    rw [card_grSlice_top J R (by omega : Module.finrank F2 R ≤ J), hR]
  have hpos : (0 : ℝ) < ((grSlice J R ⊤).card : ℝ) := by
    rw [hslice]
    exact_mod_cast gauss2_pos (by omega)
  have hdiff : (grSlice J R ⊤) \ (grSlice J R ⊤).filter
      (fun L : GrVertex J V => (L : Submodule F2 V) ⊓ X ≤ R)
      = (grSlice J R ⊤).filter
          (fun L : GrVertex J V => ¬ ((L : Submodule F2 V) ⊓ X ≤ R)) := by
    ext L
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    tauto
  rw [hdiff, div_le_iff₀ hpos]
  have hcnt : (((grSlice J R ⊤).filter
      (fun L : GrVertex J V => ¬ ((L : Submodule F2 V) ⊓ X ≤ R))).card : ℝ)
      ≤ (2 : ℝ) ^ Module.finrank F2 X
        * (gauss2 (Module.finrank F2 V - r - 1) (J - r - 1) : ℝ) := by
    have h := card_grSlice_meet_outside_le (V := V) (J := J) (r := r) R X hR hrJ
    exact_mod_cast (Nat.cast_le (α := ℝ)).mpr h
  have hratio : (gauss2 (Module.finrank F2 V - r - 1) (J - r - 1) : ℝ)
      ≤ ((2 : ℝ) ^ (J - r + 1) / (2 : ℝ) ^ (Module.finrank F2 V - r))
        * (gauss2 (Module.finrank F2 V - r) (J - r) : ℝ) := by
    have hg : (0 : ℝ) < (gauss2 (Module.finrank F2 V - r) (J - r) : ℝ) := by
      exact_mod_cast gauss2_pos (by omega)
    have h := gauss2_ratio_pred_le (a := Module.finrank F2 V - r) (b := J - r)
      (by omega) (by omega)
    rw [div_le_iff₀ hg] at h
    exact h
  have hXnn : (0 : ℝ) ≤ (2 : ℝ) ^ Module.finrank F2 X := by positivity
  calc (((grSlice J R ⊤).filter
          (fun L : GrVertex J V => ¬ ((L : Submodule F2 V) ⊓ X ≤ R))).card : ℝ)
      ≤ (2 : ℝ) ^ Module.finrank F2 X
        * (gauss2 (Module.finrank F2 V - r - 1) (J - r - 1) : ℝ) := hcnt
    _ ≤ (2 : ℝ) ^ Module.finrank F2 X
        * (((2 : ℝ) ^ (J - r + 1) / (2 : ℝ) ^ (Module.finrank F2 V - r))
            * (gauss2 (Module.finrank F2 V - r) (J - r) : ℝ)) :=
        mul_le_mul_of_nonneg_left hratio hXnn
    _ = (2 : ℝ) ^ Module.finrank F2 X
        * ((2 : ℝ) ^ (J - r + 1) / (2 : ℝ) ^ (Module.finrank F2 V - r))
        * ((grSlice J R ⊤).card : ℝ) := by rw [hslice]; ring

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The comparison behind Lemmas A.2, A.4 and 5.1.**  Conditioning a uniform `J`-space
above `R` on meeting `X` only in `R` moves any average of a function bounded by `M` by at most
`2·2^{dim X + J - k + 1}·M`, where `k = dim V`.

The hypothesis `hne` says that some `J`-space above `R` meets `X` only in `R`; it follows from
`exceptional_fraction_le` once `dim X + J + 1 < k`. -/
theorem abs_avgOn_meet_sub_zoomIn_le {J r : ℕ} (R X : Submodule F2 V)
    (hR : Module.finrank F2 R = r) (hrJ : r < J)
    (hJk : J ≤ Module.finrank F2 V)
    (hne : ((grSlice J R ⊤).filter
      (fun L : GrVertex J V => (L : Submodule F2 V) ⊓ X ≤ R)).Nonempty)
    (g : GrVertex J V → ℝ) {M : ℝ} (hM : ∀ L, |g L| ≤ M) :
    |Probability.avgOn ((grSlice J R ⊤).filter
        (fun L : GrVertex J V => (L : Submodule F2 V) ⊓ X ≤ R)) g
       - zoomIn J R g|
      ≤ 2 * ((2 : ℝ) ^ Module.finrank F2 X
          * ((2 : ℝ) ^ (J - r + 1) / (2 : ℝ) ^ (Module.finrank F2 V - r))) * M := by
  classical
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM hne.choose)
  have htv := abs_avgOn_sub_avgOn_le (Finset.filter_subset _ _) hne hM
  have hfrac := exceptional_fraction_le (V := V) (J := J) (r := r) R X hR hrJ hJk
  have hstep : 2 * ((((grSlice J R ⊤) \ (grSlice J R ⊤).filter
        (fun L : GrVertex J V => (L : Submodule F2 V) ⊓ X ≤ R)).card : ℝ)
          / (((grSlice J R ⊤).card : ℝ))) * M
      ≤ 2 * ((2 : ℝ) ^ Module.finrank F2 X
          * ((2 : ℝ) ^ (J - r + 1) / (2 : ℝ) ^ (Module.finrank F2 V - r))) * M := by
    have := mul_le_mul_of_nonneg_left hfrac (by norm_num : (0:ℝ) ≤ 2)
    exact mul_le_mul_of_nonneg_right this hM0
  refine le_trans (le_trans (le_of_eq ?_) htv) hstep
  rw [zoomIn, zoomAvg]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The double count at a fixed `r`.**  Each `R_i` is counted once for every `r`-subspace of
`R_i ∩ L_j`, because `R_r ⊆ L_j` together with `R_r ⊆ R_i` says exactly `R_r ⊆ R_i ∩ L_j`. -/
theorem sum_subVertices_sum_above (r : ℕ) {i j : ℕ} (f : GrVertex i V → ℝ)
    (Lj : GrVertex j V) :
    ∑ Rr ∈ subVertices r Lj,
        ∑ Ri ∈ Finset.univ.filter (fun Ri : GrVertex i V =>
          (Rr : Submodule F2 V) ≤ (Ri : Submodule F2 V)), f Ri
      = ∑ Ri : GrVertex i V,
          (gauss2 (Module.finrank F2 (((Ri : Submodule F2 V) ⊓ (Lj : Submodule F2 V) :
            Submodule F2 V))) r : ℝ) * f Ri := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Ri _ => ?_
  rw [← Finset.sum_filter]
  have hfil : (subVertices r Lj).filter
      (fun Rr : GrVertex r V => (Rr : Submodule F2 V) ≤ (Ri : Submodule F2 V))
      = grSlice r (⊥ : Submodule F2 V)
          (((Ri : Submodule F2 V) ⊓ (Lj : Submodule F2 V) : Submodule F2 V)) := by
    ext Rr
    rw [Finset.mem_filter, mem_subVertices, mem_grSlice]
    constructor
    · rintro ⟨hLj, hRi⟩
      exact ⟨bot_le, le_inf hRi hLj⟩
    · rintro ⟨-, hle⟩
      exact ⟨le_trans hle inf_le_right, le_trans hle inf_le_left⟩
  rw [hfil, Finset.sum_const, nsmul_eq_mul, card_grSlice_bot]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **Proposition B.1.**

Both sides are `∑_{R_i} c(R_i) f(R_i)`.  On the right, fixing `R_i` and writing
`D = dim(R_i ∩ L_j)`, the `R_r` contributing at index `r` are the `r`-subspaces of `R_i ∩ L_j`
(`sum_subVertices_sum_above`), of which there are `[D r]`; so `c(R_i) = ∑_{r=d}^{j} a_d(r-d)[D r]`,
which `coeffB1` evaluates to the left-hand indicator `[d ≤ D]`.

**The printed range hypotheses `0 ≤ d ≤ j < i` are dropped**
(`Grassmann/NonExpanding/ERRATA.md` E60).  They are not needed: at `d > j` both sides are `0` —
the left because `dim(R_i ∩ L_j) ≤ j`, the right because `Icc d j` is empty — and nothing in the
argument compares `i` with `j`.  Dropping them is not cosmetic: Proposition B.2's own proof
applies this proposition at `d + 1`, where `d + 1 ≤ j` fails at `d = j`, so with the printed
hypothesis in place the printed proof of B.2 does not go through. -/
theorem propositionB1 {d j i : ℕ}
    (f : GrVertex i V → ℝ) (Lj : GrVertex j V) :
    ∑ Ri ∈ Finset.univ.filter (fun Ri : GrVertex i V =>
        d ≤ Module.finrank F2 (((Ri : Submodule F2 V) ⊓ (Lj : Submodule F2 V) :
          Submodule F2 V))), f Ri
      = ∑ r ∈ Finset.Icc d j, aSeq d (r - d) *
          ∑ Rr ∈ subVertices r Lj,
            ∑ Ri ∈ Finset.univ.filter (fun Ri : GrVertex i V =>
              (Rr : Submodule F2 V) ≤ (Ri : Submodule F2 V)), f Ri := by
  classical
  -- `dim(R_i ∩ L_j) ≤ j`, which is what `coeffB1` needs.
  have hDle : ∀ Ri : GrVertex i V,
      Module.finrank F2 (((Ri : Submodule F2 V) ⊓ (Lj : Submodule F2 V) :
        Submodule F2 V)) ≤ j := by
    intro Ri
    have h := Submodule.finrank_mono
      (inf_le_right : ((Ri : Submodule F2 V) ⊓ (Lj : Submodule F2 V) :
        Submodule F2 V) ≤ (Lj : Submodule F2 V))
    rw [Lj.2] at h
    exact h
  rw [Finset.sum_filter]
  refine Eq.symm ?_
  calc ∑ r ∈ Finset.Icc d j, aSeq d (r - d) *
        ∑ Rr ∈ subVertices r Lj, ∑ Ri ∈ Finset.univ.filter (fun Ri : GrVertex i V =>
          (Rr : Submodule F2 V) ≤ (Ri : Submodule F2 V)), f Ri
      = ∑ r ∈ Finset.Icc d j, ∑ Ri : GrVertex i V,
          aSeq d (r - d) * ((gauss2 (Module.finrank F2 (((Ri : Submodule F2 V)
            ⊓ (Lj : Submodule F2 V) : Submodule F2 V))) r : ℝ) * f Ri) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [sum_subVertices_sum_above, Finset.mul_sum]
    _ = ∑ Ri : GrVertex i V, ∑ r ∈ Finset.Icc d j,
          aSeq d (r - d) * ((gauss2 (Module.finrank F2 (((Ri : Submodule F2 V)
            ⊓ (Lj : Submodule F2 V) : Submodule F2 V))) r : ℝ) * f Ri) := Finset.sum_comm
    _ = ∑ Ri : GrVertex i V, (∑ r ∈ Finset.Icc d j, aSeq d (r - d)
          * (gauss2 (Module.finrank F2 (((Ri : Submodule F2 V) ⊓ (Lj : Submodule F2 V) :
              Submodule F2 V))) r : ℝ)) * f Ri := by
        refine Finset.sum_congr rfl fun Ri _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ => (mul_assoc _ _ _).symm
    _ = ∑ Ri : GrVertex i V, (if d ≤ Module.finrank F2 (((Ri : Submodule F2 V)
          ⊓ (Lj : Submodule F2 V) : Submodule F2 V)) then (1 : ℝ) else 0) * f Ri := by
        refine Finset.sum_congr rfl fun Ri _ => ?_
        rw [coeffB1 d j _ (hDle Ri)]
    _ = ∑ Ri : GrVertex i V, if d ≤ Module.finrank F2 (((Ri : Submodule F2 V)
          ⊓ (Lj : Submodule F2 V) : Submodule F2 V)) then f Ri else 0 := by
        refine Finset.sum_congr rfl fun Ri _ => ?_
        split_ifs <;> ring

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **Step A of Proposition B.2.**  `∑_{R_i ⊇ R_r} f(R_i) = [k-r, i-r] · E_{R_i ⊇ R_r}[f]`.

The `R_i` above `R_r` form the slice `grSlice i R_r ⊤`, which corresponds to the
`(i-r)`-subspaces of a `(k - r)`-dimensional quotient, so there are `[k-r, i-r]` of them.  No
hypothesis `r ≤ i` is needed: at `r > i` there are no such `R_i`, and both sides are `0` because
the zoom-in average over the empty slice is `0`. -/
theorem sum_above_eq_gauss2_mul_zoomIn {r i : ℕ} (Rr : GrVertex r V)
    (f : GrVertex i V → ℝ) :
    ∑ Ri ∈ Finset.univ.filter (fun Ri : GrVertex i V =>
        (Rr : Submodule F2 V) ≤ (Ri : Submodule F2 V)), f Ri
      = (gauss2 (Module.finrank F2 V - r) (i - r) : ℝ) * zoomIn i (Rr : Submodule F2 V) f := by
  classical
  have hset : Finset.univ.filter (fun Ri : GrVertex i V =>
      (Rr : Submodule F2 V) ≤ (Ri : Submodule F2 V))
      = grSlice i (Rr : Submodule F2 V) ⊤ := by
    ext Ri
    rw [Finset.mem_filter, mem_grSlice]
    exact ⟨fun h => ⟨h.2, le_top⟩, fun h => ⟨Finset.mem_univ _, h.1⟩⟩
  have hrk : r ≤ Module.finrank F2 V := by
    rw [← Rr.2]; exact Submodule.finrank_le _
  rcases Nat.lt_or_ge i r with hri | hri
  · -- `r > i`: there are no `R_i` above `R_r`, and `[k-r, 0]·0 = 0`.
    have hcard0 : (grSlice i (Rr : Submodule F2 V) ⊤).card = 0 :=
      card_grSlice_top_eq_zero i (Rr : Submodule F2 V) (by rw [Rr.2]; omega)
    rw [hset, zoomIn, zoomAvg, Probability.avgOn, dite_eq_left hcard0, mul_zero,
      Finset.card_eq_zero.mp hcard0, Finset.sum_empty]
  have hcard : (grSlice i (Rr : Submodule F2 V) ⊤).card
      = gauss2 (Module.finrank F2 V - r) (i - r) := by
    have hc := card_grSlice_top i (Rr : Submodule F2 V) (by rw [Rr.2]; omega)
    rwa [Rr.2] at hc
  rw [hset, zoomIn, zoomAvg, ← hcard, Probability.avgOn]
  split_ifs with hz
  · rw [Finset.card_eq_zero.mp hz]
    simp
  · have hne : ((grSlice i (Rr : Submodule F2 V) ⊤).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hz
    field_simp

/-- The split of Proposition B.2's coefficient at `r = d`, for an arbitrary `S`.

`Icc d j = {d} ∪ Icc (d+1) j`, and off `d` the coefficient is the difference
`a_d(r-d) - a_{d+1}(r-d-1)`.  This is where the paper's `a_{d+1}(-1) = 0` convention lives:
in `ℕ` the index `r - d - 1` truncates to `0` at `r = d`, so the `r = d` term is split off
rather than written as a difference. -/
theorem aSeq_coeff_split (d j : ℕ) (hdj : d ≤ j) (S : ℕ → ℝ) :
    ∑ r ∈ Finset.Icc d j,
        (if r = d then aSeq d 0 else aSeq d (r - d) - aSeq (d + 1) (r - d - 1)) * S r
      = (∑ r ∈ Finset.Icc d j, aSeq d (r - d) * S r)
        - ∑ r ∈ Finset.Icc (d + 1) j, aSeq (d + 1) (r - d - 1) * S r := by
  classical
  have hins : Finset.Icc d j = insert d (Finset.Icc (d + 1) j) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : d ∉ Finset.Icc (d + 1) j := by simp
  rw [hins, Finset.sum_insert hnot, Finset.sum_insert hnot]
  have hoff : ∀ r ∈ Finset.Icc (d + 1) j,
      (if r = d then aSeq d 0 else aSeq d (r - d) - aSeq (d + 1) (r - d - 1)) * S r
        = aSeq d (r - d) * S r - aSeq (d + 1) (r - d - 1) * S r := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hne : ¬ r = d := by omega
    simp only [hne, ite_false]
    ring
  rw [Finset.sum_congr rfl hoff, Finset.sum_sub_distrib, Nat.sub_self]
  simp
  ring

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **Proposition B.2.**  The `a_{d+1}(-1)` of the printed statement is
`0`; in `ℕ` the index `r - d - 1` truncates to `0` at `r = d`, so that term is split off
explicitly below (`aSeq_coeff_split`).

The printed hypothesis `d ≤ j` is used here, unlike in Proposition B.1: it splits
`Icc d j` at `r = d`.

**The printed `j < i` is dropped entirely** (as `Grassmann/NonExpanding/ERRATA.md` E60 dropped
B.1's).  In the paper it gives `r ≤ i` in `sum_above_eq_gauss2_mul_zoomIn`, but that identity
holds at `r > i` too: both sides are `0`, because there is then no `R_i ⊇ R_r` and
`[k-r, 0]·μ_{R_r,in}(f) = 1·0` with the zoom-in an average over the empty slice.  The case
`j = i` is what Claim A.5 uses, and `j > i` is what Lemma A.4 needs. -/
theorem propositionB2 {d j i : ℕ} (hdj : d ≤ j)
    (f : GrVertex i V → ℝ) (Lj : GrVertex j V) :
    ∑ Ri ∈ Finset.univ.filter (fun Ri : GrVertex i V =>
        Module.finrank F2 (((Ri : Submodule F2 V) ⊓ (Lj : Submodule F2 V) :
          Submodule F2 V)) = d), f Ri
      = ∑ r ∈ Finset.Icc d j,
          (if r = d then aSeq d 0 else aSeq d (r - d) - aSeq (d + 1) (r - d - 1))
            * (gauss2 (Module.finrank F2 V - r) (i - r) : ℝ)
            * ∑ Rr ∈ subVertices r Lj, zoomIn i (Rr : Submodule F2 V) f := by
  classical
  -- Abbreviate the inner double sum of Proposition B.1.
  set S : ℕ → ℝ := fun r => ∑ Rr ∈ subVertices r Lj,
    ∑ Ri ∈ Finset.univ.filter (fun Ri : GrVertex i V =>
      (Rr : Submodule F2 V) ≤ (Ri : Submodule F2 V)), f Ri with hSdef
  -- The right-hand side is `∑_r coef(r) · S r`, by `sum_above_eq_gauss2_mul_zoomIn` inside
  -- each `S r`.
  have hSr : ∀ r ∈ Finset.Icc d j,
      (gauss2 (Module.finrank F2 V - r) (i - r) : ℝ)
          * ∑ Rr ∈ subVertices r Lj, zoomIn i (Rr : Submodule F2 V) f = S r := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [hSdef]
    simp only
    rw [Finset.mul_sum]
    exact (Finset.sum_congr rfl fun Rr _ =>
      sum_above_eq_gauss2_mul_zoomIn Rr f).symm
  have hrhs : ∑ r ∈ Finset.Icc d j,
      (if r = d then aSeq d 0 else aSeq d (r - d) - aSeq (d + 1) (r - d - 1))
        * (gauss2 (Module.finrank F2 V - r) (i - r) : ℝ)
        * ∑ Rr ∈ subVertices r Lj, zoomIn i (Rr : Submodule F2 V) f
      = ∑ r ∈ Finset.Icc d j,
          (if r = d then aSeq d 0 else aSeq d (r - d) - aSeq (d + 1) (r - d - 1)) * S r := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [← hSr r hr, mul_assoc]
  rw [hrhs, aSeq_coeff_split d j hdj S]
  simp only [hSdef]
  -- Proposition B.1 at `d` and at `d + 1`.
  have h1 := propositionB1 (V := V) (d := d) (j := j) f Lj
  have h2 := propositionB1 (V := V) (d := d + 1) (j := j) f Lj
  have h2' : ∑ r ∈ Finset.Icc (d + 1) j, aSeq (d + 1) (r - d - 1) *
        ∑ Rr ∈ subVertices r Lj, ∑ Ri ∈ Finset.univ.filter (fun Ri : GrVertex i V =>
          (Rr : Submodule F2 V) ≤ (Ri : Submodule F2 V)), f Ri
      = ∑ Ri ∈ Finset.univ.filter (fun Ri : GrVertex i V =>
          d + 1 ≤ Module.finrank F2 (((Ri : Submodule F2 V) ⊓ (Lj : Submodule F2 V) :
            Submodule F2 V))), f Ri := by
    rw [h2]
    exact Finset.sum_congr rfl fun r _ => by rw [show r - (d + 1) = r - d - 1 from by omega]
  rw [← h1, h2']
  -- `{D = d} = {D ≥ d} \ {D ≥ d+1}`.
  have hunion : Finset.univ.filter (fun Ri : GrVertex i V =>
      d ≤ Module.finrank F2 (((Ri : Submodule F2 V) ⊓ (Lj : Submodule F2 V) :
        Submodule F2 V)))
      = (Finset.univ.filter (fun Ri : GrVertex i V =>
          Module.finrank F2 (((Ri : Submodule F2 V) ⊓ (Lj : Submodule F2 V) :
            Submodule F2 V)) = d))
        ∪ Finset.univ.filter (fun Ri : GrVertex i V =>
          d + 1 ≤ Module.finrank F2 (((Ri : Submodule F2 V) ⊓ (Lj : Submodule F2 V) :
            Submodule F2 V))) := by
    ext Ri
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hdisj : Disjoint
      (Finset.univ.filter (fun Ri : GrVertex i V =>
        Module.finrank F2 (((Ri : Submodule F2 V) ⊓ (Lj : Submodule F2 V) :
          Submodule F2 V)) = d))
      (Finset.univ.filter (fun Ri : GrVertex i V =>
        d + 1 ≤ Module.finrank F2 (((Ri : Submodule F2 V) ⊓ (Lj : Submodule F2 V) :
          Submodule F2 V)))) := by
    rw [Finset.disjoint_left]
    intro Ri ha hb
    rw [Finset.mem_filter] at ha hb
    omega
  rw [hunion, Finset.sum_union hdisj]
  ring



/-! ### The single-step collapse Lemma A.2 rests on

Zooming from an `(i-1)`-space to the `i`-spaces above it is a *one-dimensional* step, so a
`j`-space `L_j` not inside `L_i` fits inside at most one such `L_{i+1}` — namely
`L_i + L_j`, and only when that sum still has dimension `i + 1`.  This turns the paper's
double sum `∑_{L_i ⊇ L_{i-1}} ∑_{L_j ⊆ L_i, L_j ⊄ L_{i-1}}` in the proof of Lemma A.2 into a
single sum over the `L_j` meeting `L_{i-1}` in dimension `j-1`.
-/

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The one-step count.**  For `L_j ⊄ L_i`, exactly one `(i+1)`-space above `L_i`
contains `L_j` when `dim(L_i + L_j) = i + 1`, and none otherwise. -/
theorem card_grSlice_above_pair {i j : ℕ} (Li1 : GrVertex i V) (Lj : GrVertex j V)
    (hnot : ¬ ((Lj : Submodule F2 V) ≤ (Li1 : Submodule F2 V))) :
    ((grSlice (i + 1) (Li1 : Submodule F2 V) ⊤).filter
        (fun Li : GrVertex (i + 1) V =>
          (Lj : Submodule F2 V) ≤ (Li : Submodule F2 V))).card
      = if Module.finrank F2 ((Li1 : Submodule F2 V) ⊔ (Lj : Submodule F2 V)
            : Submodule F2 V) = i + 1
          then 1 else 0 := by
  classical
  -- The sum is strictly above `L_i`, so its dimension is at least `i + 1`.
  have hlt : (Li1 : Submodule F2 V) < (Li1 : Submodule F2 V) ⊔ (Lj : Submodule F2 V) :=
    lt_of_le_of_ne le_sup_left fun heq => hnot (heq ▸ le_sup_right)
  have hge : i + 1 ≤ Module.finrank F2
      ((Li1 : Submodule F2 V) ⊔ (Lj : Submodule F2 V) : Submodule F2 V) := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    rw [Li1.2] at this
    omega
  by_cases hdim : Module.finrank F2
      ((Li1 : Submodule F2 V) ⊔ (Lj : Submodule F2 V) : Submodule F2 V) = i + 1
  · rw [ite_eq_left hdim]
    refine Finset.card_eq_one.mpr
      ⟨⟨(Li1 : Submodule F2 V) ⊔ (Lj : Submodule F2 V), hdim⟩,
        Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨mem_grSlice.mpr ⟨le_sup_left, le_top⟩, le_sup_right⟩
    · intro Li hLi
      rw [Finset.mem_filter, mem_grSlice] at hLi
      obtain ⟨⟨hLi1, -⟩, hLj⟩ := hLi
      exact Subtype.ext
        (Submodule.eq_of_le_of_finrank_eq (sup_le hLi1 hLj) (by rw [Li.2, hdim])).symm
  · rw [ite_eq_right hdim, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro Li hLi
    rw [Finset.mem_filter, mem_grSlice] at hLi
    obtain ⟨⟨hLi1, -⟩, hLj⟩ := hLi
    have hle : Module.finrank F2
        ((Li1 : Submodule F2 V) ⊔ (Lj : Submodule F2 V) : Submodule F2 V) ≤ i + 1 := by
      have := Submodule.finrank_mono (sup_le hLi1 hLj)
      rw [Li.2] at this
      exact this
    exact hdim (by omega)

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The collapse.**  Summing over the `(i+1)`-spaces above `L_i` and, inside each, over the
`j`-spaces not contained in `L_i`, is the same as summing once over the `j`-spaces whose
join with `L_i` has dimension `i + 1`. -/
theorem sum_grSlice_sum_subVertices_notLe {i j : ℕ}
    (Li1 : GrVertex i V) (h : GrVertex j V → ℝ) :
    ∑ Li ∈ grSlice (i + 1) (Li1 : Submodule F2 V) ⊤,
        ∑ Lj ∈ (subVertices j Li).filter
          (fun Lj : GrVertex j V =>
            ¬ ((Lj : Submodule F2 V) ≤ (Li1 : Submodule F2 V))), h Lj
      = ∑ Lj ∈ Finset.univ.filter (fun Lj : GrVertex j V =>
          Module.finrank F2 ((Li1 : Submodule F2 V) ⊔ (Lj : Submodule F2 V)
            : Submodule F2 V) = i + 1), h Lj := by
  classical
  -- Rewrite the inner sum as a sum over all `L_j` with an indicator, then swap.
  have hinner : ∀ Li : GrVertex (i + 1) V,
      ∑ Lj ∈ (subVertices j Li).filter
        (fun Lj : GrVertex j V =>
          ¬ ((Lj : Submodule F2 V) ≤ (Li1 : Submodule F2 V))), h Lj
      = ∑ Lj : GrVertex j V,
          (if ¬ ((Lj : Submodule F2 V) ≤ (Li1 : Submodule F2 V))
              ∧ (Lj : Submodule F2 V) ≤ (Li : Submodule F2 V) then h Lj else 0) := by
    intro Li
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext Lj
    simp only [Finset.mem_filter, mem_subVertices, Finset.mem_univ, true_and]
    tauto
  rw [Finset.sum_congr rfl fun Li _ => hinner Li, Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun Lj _ => ?_
  by_cases hle : (Lj : Submodule F2 V) ≤ (Li1 : Submodule F2 V)
  · -- `L_j ⊆ L_i` contributes nothing on either side.
    have hz : ∀ Li ∈ grSlice (i + 1) (Li1 : Submodule F2 V) ⊤,
        (if ¬ ((Lj : Submodule F2 V) ≤ (Li1 : Submodule F2 V))
            ∧ (Lj : Submodule F2 V) ≤ (Li : Submodule F2 V) then h Lj else 0) = 0 :=
      fun _ _ => ite_eq_right (by tauto)
    have hne : Module.finrank F2
        ((Li1 : Submodule F2 V) ⊔ (Lj : Submodule F2 V) : Submodule F2 V) ≠ i + 1 := by
      rw [sup_eq_left.mpr hle, Li1.2]
      omega
    rw [Finset.sum_congr rfl hz, Finset.sum_const_zero, ite_eq_right hne]
  · -- Otherwise `card_grSlice_above_pair` counts the single `L_{i+1}` that works.
    have hsimp : ∀ Li : GrVertex (i + 1) V,
        (if ¬ ((Lj : Submodule F2 V) ≤ (Li1 : Submodule F2 V))
            ∧ (Lj : Submodule F2 V) ≤ (Li : Submodule F2 V) then h Lj else 0)
        = (if (Lj : Submodule F2 V) ≤ (Li : Submodule F2 V) then h Lj else 0) := by
      intro Li
      by_cases hc : (Lj : Submodule F2 V) ≤ (Li : Submodule F2 V)
      · rw [ite_eq_left ⟨hle, hc⟩, ite_eq_left hc]
      · rw [ite_eq_right (by tauto), ite_eq_right hc]
    rw [Finset.sum_congr rfl fun Li _ => hsimp Li, ← Finset.sum_filter, Finset.sum_const,
      card_grSlice_above_pair Li1 Lj hle, nsmul_eq_mul]
    split_ifs with hd <;> simp

end AppendixB

end Grassmann.NonExpanding
