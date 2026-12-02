import Grassmann.NonExpanding.Levels
import Grassmann.NonExpanding.Eigenvalues
import Grassmann.NonExpanding.Operator
import Grassmann.NonExpanding.Appendix.B

/-!
# The level spaces `J_{=i}` are eigenspaces: Claim 2.18, Lemmas 2.19–2.21, Theorem 2.16

This file proves Theorem 2.16 of Dinur–Khot–Kindler–Minzer–Safra, *On Non-Optimally Expanding
Sets in Grassmann Graphs* (§2.3):

> If `k ≥ 7ℓ² + 1` then `J_{=i}` is an eigenspace of `A_{G(V,ℓ)}` with eigenvalue
> `λ_i(k, ℓ)` and dimension `[k i] - [k i-1]`.

The proof follows the paper: Claim 2.18 (`claim218`, proved in Appendix B of the paper, with
the coefficients of Proposition B.2 from `Grassmann.NonExpanding.Appendix.B`) expresses the
zoom-ins of a level lift; Lemma 2.19 (`lemma219`) characterizes `J_{=i}` by vanishing
zoom-ins; Lemmas 2.20 and 2.21 (`lemma220`, `lemma221`) compute the eigenvalues by counting
neighbours.  `theorem216_eigenvalue` and `theorem216_dimension` are the two halves of Theorem
2.16; the dimension half is proved under `k ≥ 13ℓ² + 1`, the hypothesis of the injectivity
of the level lift (`levelLift_injective`).  The file ends with the level decomposition
`exists_levelDecomposition` and Parseval's identity `parseval`.
-/

noncomputable section

namespace Grassmann.NonExpanding

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

section Eigenspaces

variable [Fintype V] [DecidableEq V]

/-! ### The first step of Claim 2.18, and the count its printed proof uses

`E_{L ⊇ L_j}[F[L]]` for `F = ∑_{R_i ⊆ ·} f(R_i)` is a weighted sum of the `f(R_i)`, the weight
of `R_i` being the probability that a uniform `L ⊇ L_j` also contains `R_i` — that is, the
number of `ℓ`-spaces above `L_j ⊔ R_i` over the number above `L_j`.  That is
`zoomIn_levelLift` below, and it needs no counting formula at all.

The paper instead groups the `R_i` by `d = dim(R_i ∩ L_j)` and quotes a closed count for each
group.  That quoted count is wrong; see `equation27_printed_count_refuted`.
-/

open Boolean
omit [DecidableEq V] in
open Classical in
/-- The numerator double count: summing `∑_{R_i ⊆ L} f(R_i)` over the `L ⊇ L_j` counts each
`R_i` once for every `ℓ`-space above `L_j ⊔ R_i`. -/
theorem sum_grSlice_sum_subVertices {i : ℕ} {j : ℕ} (f : GrVertex i V → ℝ)
    (Lj : GrVertex j V) :
    ∑ L ∈ grSlice ell (Lj : Submodule F2 V) ⊤, levelLift i ell f L
      = ∑ Ri : GrVertex i V,
          ((grSlice ell (((Lj : Submodule F2 V) ⊔ (Ri : Submodule F2 V) :
            Submodule F2 V)) ⊤).card : ℝ) * f Ri := by
  classical
  have hbody : ∀ L ∈ grSlice ell (Lj : Submodule F2 V) ⊤,
      levelLift i ell f L
        = ∑ Ri : GrVertex i V,
            (if (Ri : Submodule F2 V) ≤ (L : Submodule F2 V) then f Ri else 0) := by
    intro L _
    rw [levelLift, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext Ri
    rw [mem_subVertices, Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl hbody, Finset.sum_comm]
  refine Finset.sum_congr rfl fun Ri _ => ?_
  rw [← Finset.sum_filter]
  have hfil : (grSlice ell (Lj : Submodule F2 V) ⊤).filter
      (fun L : GrVertex ell V => (Ri : Submodule F2 V) ≤ (L : Submodule F2 V))
      = grSlice ell (((Lj : Submodule F2 V) ⊔ (Ri : Submodule F2 V) :
          Submodule F2 V)) ⊤ := by
    ext L
    rw [Finset.mem_filter, mem_grSlice, mem_grSlice]
    constructor
    · rintro ⟨⟨hLj, -⟩, hRi⟩
      exact ⟨sup_le hLj hRi, le_top⟩
    · rintro ⟨hsup, -⟩
      exact ⟨⟨le_trans le_sup_left hsup, le_top⟩, le_trans le_sup_right hsup⟩
  rw [hfil, Finset.sum_const, nsmul_eq_mul]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The first step of the proof of Claim 2.18** (Appendix B), without the printed grouping.

`μ_{L_j,in}(F) = (∑_{R_i} #{L ⊇ L_j ⊔ R_i} · f(R_i)) / #{L ⊇ L_j}`.

The counts are stated as `Finset.card`s rather than Gaussian coefficients: `card_grSlice_top`
converts each of them to `[k - dim X, ℓ - dim X]`, but only when `dim X ≤ ℓ`, and
`dim(L_j ⊔ R_i)` can exceed `ℓ`.  Keeping cardinalities avoids a case split and `ℕ`-truncation;
the conversion is done where the hypothesis is available. -/
theorem zoomIn_levelLift {i j : ℕ} (f : GrVertex i V → ℝ) (Lj : GrVertex j V) :
    zoomIn ell (Lj : Submodule F2 V) (levelLift i ell f)
      = (∑ Ri : GrVertex i V,
          ((grSlice ell (((Lj : Submodule F2 V) ⊔ (Ri : Submodule F2 V) :
            Submodule F2 V)) ⊤).card : ℝ) * f Ri)
        / ((grSlice ell (Lj : Submodule F2 V) ⊤).card : ℝ) := by
  classical
  rw [zoomIn, zoomAvg, Probability.avgOn, sum_grSlice_sum_subVertices]
  split_ifs with hz
  · rw [hz]
    simp
  · rfl

/-- **The weight of the group `dim(R_i ∩ L_j) = d`** in the first step of Claim 2.18: the
number of `ℓ`-spaces containing `L_j ⊔ R_i`, which has dimension `i + j - d`.

The guard `i + j ≤ ℓ + d` is `dim(L_j ⊔ R_i) ≤ ℓ`; off it there is no such `ℓ`-space, so the
weight is `0` rather than the `[k-D, 0] = 1` that `ℕ`-truncation would otherwise produce. -/
def grWeight (k ell i j d : ℕ) : ℕ :=
  if i + j ≤ ell + d then gauss2 (k + d - (i + j)) (ell + d - (i + j)) else 0

omit [DecidableEq V] in
/-- `dim(L_j ⊔ R_i) + dim(R_i ∩ L_j) = i + j`. -/
theorem finrank_sup_add_finrank_inf {i j : ℕ} (Lj : GrVertex j V) (Ri : GrVertex i V) :
    Module.finrank F2 (((Lj : Submodule F2 V) ⊔ (Ri : Submodule F2 V) : Submodule F2 V))
        + Module.finrank F2 (((Ri : Submodule F2 V) ⊓ (Lj : Submodule F2 V) :
          Submodule F2 V))
      = i + j := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (Lj : Submodule F2 V) (Ri : Submodule F2 V)
  rw [Lj.2, Ri.2, inf_comm] at h
  omega

open Boolean
omit [DecidableEq V] in
open Classical in
/-- The weight depends only on `d`: every `R_i` meeting `L_j` in dimension `d` has the same
number `grWeight k ℓ i j d` of `ℓ`-spaces above `L_j ⊔ R_i`. -/
theorem card_grSlice_top_sup {i j d : ℕ} (Lj : GrVertex j V) (Ri : GrVertex i V)
    (h : Module.finrank F2 (((Ri : Submodule F2 V) ⊓ (Lj : Submodule F2 V) :
      Submodule F2 V)) = d) :
    (grSlice ell (((Lj : Submodule F2 V) ⊔ (Ri : Submodule F2 V) : Submodule F2 V)) ⊤).card
      = grWeight (Module.finrank F2 V) ell i j d := by
  classical
  have hsup := finrank_sup_add_finrank_inf Lj Ri
  rw [h] at hsup
  have hle : Module.finrank F2 (((Lj : Submodule F2 V) ⊔ (Ri : Submodule F2 V) :
      Submodule F2 V)) ≤ Module.finrank F2 V := Submodule.finrank_le _
  rw [grWeight]
  split_ifs with hij
  · rw [card_grSlice_top ell _ (by omega)]
    congr 1 <;> omega
  · exact card_grSlice_top_eq_zero ell _ (by omega)

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **Claim 2.18's first step, grouped by `d = dim(R_i ∩ L_j)`** — the form the printed proof
reaches at equation (27), but with the correct weights.

`d` ranges over `[0, j]` because `R_i ∩ L_j ≤ L_j`.  Each group contributes its common weight
`grWeight` times `∑_{dim(R_i ∩ L_j) = d} f(R_i)`, and *that* sum is exactly what
`propositionB2` evaluates. -/
theorem zoomIn_levelLift_grouped {i j : ℕ} (f : GrVertex i V → ℝ) (Lj : GrVertex j V) :
    zoomIn ell (Lj : Submodule F2 V) (levelLift i ell f)
      = (∑ d ∈ Finset.range (j + 1),
          (grWeight (Module.finrank F2 V) ell i j d : ℝ) *
            ∑ Ri ∈ Finset.univ.filter (fun Ri : GrVertex i V =>
              Module.finrank F2 (((Ri : Submodule F2 V) ⊓ (Lj : Submodule F2 V) :
                Submodule F2 V)) = d), f Ri)
        / ((grSlice ell (Lj : Submodule F2 V) ⊤).card : ℝ) := by
  classical
  rw [zoomIn_levelLift]
  congr 1
  have hmaps : ∀ Ri ∈ (Finset.univ : Finset (GrVertex i V)),
      Module.finrank F2 (((Ri : Submodule F2 V) ⊓ (Lj : Submodule F2 V) :
        Submodule F2 V)) ∈ Finset.range (j + 1) := by
    intro Ri _
    rw [Finset.mem_range]
    have h := Submodule.finrank_mono
      (inf_le_right : ((Ri : Submodule F2 V) ⊓ (Lj : Submodule F2 V) :
        Submodule F2 V) ≤ (Lj : Submodule F2 V))
    rw [Lj.2] at h
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Ri hRi => ?_
  rw [Finset.mem_filter] at hRi
  rw [card_grSlice_top_sup Lj Ri hRi.2]

/-- Proposition B.2's coefficient, as a function of the group index `d` and the level `r`. -/
def claim218Coef (d r : ℕ) : ℝ :=
  if r = d then aSeq d 0 else aSeq d (r - d) - aSeq (d + 1) (r - d - 1)

/-- **The coefficient bound.**  For `d ≤ r ≤ ℓ`, `|claim218Coef d r| ≤ 2(ℓ+1)2^{ℓ²}`.

Proposition B.3 gives `|a_d(m)| ≤ (m+1)2^{m(d+m)}`; here `m = r - d` and `d + m = r`, so both
terms are at most `(ℓ+1)2^{ℓ²}`, and the difference is at most twice that.

The paper's proof (Appendix B) gives the sharper `2(r+1)2^{r²} ≤ 2^{2r²+1}`, which is correct
(`r+1 ≤ 2^{r²}` for every `r`).  The bound in terms of `ℓ` is stated because it is uniform in
`r ≤ ℓ`. -/
theorem abs_claim218Coef_le {d r ell : ℕ} (hdr : d ≤ r) (hr : r ≤ ell) :
    |claim218Coef d r| ≤ 2 * ((ell : ℝ) + 1) * 2 ^ (ell * ell) := by
  have hpow : (1 : ℝ) ≤ 2 ^ (ell * ell) := one_le_pow₀ (by norm_num)
  have hell : (0 : ℝ) ≤ (ell : ℝ) := Nat.cast_nonneg _
  -- The single-term bound, applied at `(d, r-d)` and at `(d+1, r-d-1)`.
  have hterm : ∀ d' m' : ℕ, m' ≤ ell → d' + m' ≤ ell →
      |aSeq d' m'| ≤ ((ell : ℝ) + 1) * 2 ^ (ell * ell) := by
    intro d' m' hm' hdm'
    refine (propositionB3 d' m').trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · have : (m' : ℝ) ≤ (ell : ℝ) := Nat.cast_le.mpr hm'
      linarith
    · exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hm' hdm')
  rw [claim218Coef]
  split_ifs with h
  · rw [aSeq_zero, abs_one]
    nlinarith
  · refine (abs_sub _ _).trans ?_
    have hb1 := hterm d (r - d) (by omega) (by omega)
    have hb2 := hterm (d + 1) (r - d - 1) (by omega) (by omega)
    linarith

/-- **Claim 2.18's `β_r`, before normalising** (Appendix B): the coefficient of
`∑_{R_r ⊆ L_j} μ_{R_r,in}(f)` after the interchange of the `d` and `r` sums,
`(∑_{d ≤ r} grWeight k ℓ i j d · claim218Coef d r) · [k-r, i-r]`. -/
def betaRaw (k ell i j r : ℕ) : ℝ :=
  (∑ d ∈ Finset.range (r + 1), (grWeight k ell i j d : ℝ) * claim218Coef d r)
    * (gauss2 (k - r) (i - r) : ℝ)

/-! ### The subset-of-subset identity

What turns Claim 2.18's `r = j, d = j` term into the paper's headline coefficient
`[ℓ-j, i-j]` is the Gaussian identity `[K L][L I] = [K I][K-I, L-I]`, taken at `K = k-j`,
`L = ℓ-j`, `I = i-j`.
-/

/-- **The per-`d` ratio bound in Claim 2.18's own parameters.**

`grWeight k ℓ i j d · [k-r, i-r] ≤ 2^{ℓ²+2ℓ} · [k-j, ℓ-j]` for `d ≤ r < j < i ≤ ℓ ≤ k`.

This is `gauss2_beta_ratio` after the translation `a = ℓ-i`, `m = k-ℓ`, `b = i-j`, `c = j-r`,
`e = r-d`, `g = a-c-e`.  The guard `i + j ≤ ℓ + d` inside `grWeight` is exactly `c + e ≤ a`,
which is what makes `g` well defined; off the guard the weight is `0` and there is nothing to
prove.  The bound does not depend on `d` — that is what lets the sum over `d` be taken
termwise. -/
theorem grWeight_mul_gauss2_le {k ell i j d r : ℕ}
    (hji : j < i) (hi : i ≤ ell) (hk : ell ≤ k) (hdr : d ≤ r) (hrj : r < j) :
    grWeight k ell i j d * gauss2 (k - r) (i - r)
      ≤ 2 ^ (ell * ell + 2 * ell) * gauss2 (k - j) (ell - j) := by
  rw [grWeight]
  split_ifs with hguard
  · obtain ⟨a, ha⟩ : ∃ a, ell = i + a := ⟨ell - i, by omega⟩
    obtain ⟨m, hm⟩ : ∃ m, k = ell + m := ⟨k - ell, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, i = j + b := ⟨i - j, by omega⟩
    obtain ⟨c, hc⟩ : ∃ c, j = r + c := ⟨j - r, by omega⟩
    obtain ⟨e, he⟩ : ∃ e, r = d + e := ⟨r - d, by omega⟩
    obtain ⟨g, hg⟩ : ∃ g, a = g + c + e := ⟨a - c - e, by omega⟩
    rw [show k + d - (i + j) = g + m from by omega,
      show ell + d - (i + j) = g from by omega,
      show k - r = g + c + e + m + b + c from by omega,
      show i - r = b + c from by omega,
      show k - j = g + c + e + m + b from by omega,
      show ell - j = g + c + e + b from by omega]
    refine le_trans (gauss2_beta_ratio g c e b m) ?_
    refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) ?_)
    have hgl : g ≤ ell := by omega
    have hbc : b + c ≤ ell := by omega
    have hae : g + c + e ≤ ell := by omega
    have hprod : (b + c) * (g + c + e) ≤ ell * ell := Nat.mul_le_mul hbc hae
    linarith
  · simp

/-- **The per-`d` ratio at `r = j`, with the `2^{k-ℓ}` gain.**

`grWeight k ℓ i j d · [k-j, i-j] · 2^{k-ℓ} ≤ 2^{ℓ²+2ℓ} · [k-j, ℓ-j]` for `d < j < i ≤ ℓ ≤ k`.

Same translation as `grWeight_mul_gauss2_le`, but at `r = j` — so `c = 0` and `e = j - d ≥ 1`,
and `gauss2_beta_ratio_pow`'s surplus `2^{e·m}` is at least `2^m = 2^{k-ℓ}`.  The strict
`d < j` is exactly what makes `e ≥ 1`, and it is the only reason Claim 2.18's second bullet
carries a `2^{-k}` where the first does not. -/
theorem grWeight_mul_gauss2_le_pow {k ell i j d : ℕ}
    (hji : j < i) (hi : i ≤ ell) (hk : ell ≤ k) (hdj : d < j) :
    grWeight k ell i j d * gauss2 (k - j) (i - j) * 2 ^ (k - ell)
      ≤ 2 ^ (ell * ell + 2 * ell) * gauss2 (k - j) (ell - j) := by
  rw [grWeight]
  split_ifs with hguard
  · obtain ⟨a, ha⟩ : ∃ a, ell = i + a := ⟨ell - i, by omega⟩
    obtain ⟨m, hm⟩ : ∃ m, k = ell + m := ⟨k - ell, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, i = j + b := ⟨i - j, by omega⟩
    obtain ⟨e, he⟩ : ∃ e, j = d + e := ⟨j - d, by omega⟩
    obtain ⟨g, hg⟩ : ∃ g, a = g + e := ⟨a - e, by omega⟩
    rw [show k + d - (i + j) = g + m from by omega,
      show ell + d - (i + j) = g from by omega,
      show k - j = g + e + m + b from by omega,
      show i - j = b from by omega,
      show ell - j = g + e + b from by omega]
    have hlem := gauss2_beta_ratio_pow g 0 e b m
    simp only [Nat.add_zero] at hlem
    have hkm : (2 : ℕ) ^ (k - ell) ≤ 2 ^ (e * m) := by
      refine Nat.pow_le_pow_right (by norm_num) ?_
      rw [show k - ell = m from by omega]
      exact Nat.le_mul_of_pos_left m (by omega)
    calc gauss2 (g + m) g * gauss2 (g + e + m + b) b * 2 ^ (k - ell)
        ≤ gauss2 (g + m) g * gauss2 (g + e + m + b) b * 2 ^ (e * m) :=
          Nat.mul_le_mul_left _ hkm
      _ ≤ 2 ^ (g + b * (g + e) + b) * gauss2 (g + e + m + b) (g + e + b) := hlem
      _ ≤ 2 ^ (ell * ell + 2 * ell) * gauss2 (g + e + m + b) (g + e + b) := by
          refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) ?_)
          have hgl : g ≤ ell := by omega
          have hbl : b ≤ ell := by omega
          have hge : g + e ≤ ell := by omega
          have hprod : b * (g + e) ≤ ell * ell := Nat.mul_le_mul hbl hge
          linarith
  · simp

/-- **Claim 2.18's `β` bound, before the constant is collapsed.**

`|betaRaw k ℓ i j r| ≤ (r+1)·2(ℓ+1)2^{ℓ²}·2^{ℓ²+2ℓ}·[k-j, ℓ-j]` for `r < j`.

Dividing by `[k-j, ℓ-j] = #{L ⊇ L_j}` (the denominator of `zoomIn_levelLift_beta`) leaves a
bound on `β_r` independent of the ambient `k`; this uniformity comes from
`gauss2_beta_ratio`. -/
theorem abs_betaRaw_le {k ell i j r : ℕ}
    (hji : j < i) (hi : i ≤ ell) (hk : ell ≤ k) (hrj : r < j) :
    |betaRaw k ell i j r|
      ≤ ((r : ℝ) + 1) * (2 * ((ell : ℝ) + 1) * 2 ^ (ell * ell))
          * 2 ^ (ell * ell + 2 * ell) * (gauss2 (k - j) (ell - j) : ℝ) := by
  have hg2 : |(gauss2 (k - r) (i - r) : ℝ)| = (gauss2 (k - r) (i - r) : ℝ) :=
    abs_of_nonneg (by positivity)
  calc |betaRaw k ell i j r|
      = |∑ d ∈ Finset.range (r + 1), (grWeight k ell i j d : ℝ) * claim218Coef d r|
          * (gauss2 (k - r) (i - r) : ℝ) := by rw [betaRaw, abs_mul, hg2]
    _ ≤ (∑ d ∈ Finset.range (r + 1), |(grWeight k ell i j d : ℝ) * claim218Coef d r|)
          * (gauss2 (k - r) (i - r) : ℝ) := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ d ∈ Finset.range (r + 1),
          ((grWeight k ell i j d : ℝ) * (gauss2 (k - r) (i - r) : ℝ))
            * |claim218Coef d r| := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (grWeight k ell i j d : ℝ))]
        ring
    _ ≤ ∑ _d ∈ Finset.range (r + 1),
          ((2 : ℝ) ^ (ell * ell + 2 * ell) * (gauss2 (k - j) (ell - j) : ℝ))
            * (2 * ((ell : ℝ) + 1) * 2 ^ (ell * ell)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [Finset.mem_range] at hd
        refine mul_le_mul ?_ (abs_claim218Coef_le (by omega) (by omega))
          (abs_nonneg _) (by positivity)
        exact_mod_cast grWeight_mul_gauss2_le hji hi hk (by omega) hrj
    _ = ((r : ℝ) + 1) * (2 * ((ell : ℝ) + 1) * 2 ^ (ell * ell))
          * 2 ^ (ell * ell + 2 * ell) * (gauss2 (k - j) (ell - j) : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-- **Claim 2.18's first bullet**: `|β_r| ≤ 2^{6ℓ²}` for `r < j`, in un-normalised form.
Dividing by `[k-j, ℓ-j] = #{L ⊇ L_j}` gives the printed statement.

`r + 1 ≤ ℓ + 1 ≤ 2^ℓ` and `2(ℓ+1) ≤ 2^{ℓ+1}`, so the whole product is at most
`2^{2ℓ² + 4ℓ + 1}`, and `4ℓ² ≥ 4ℓ + 1` for `ℓ ≥ 2`.  The hypothesis `r < j < i ≤ ℓ` forces
`ℓ ≥ 2`. -/
theorem abs_betaRaw_le_pow {k ell i j r : ℕ}
    (hji : j < i) (hi : i ≤ ell) (hk : ell ≤ k) (hrj : r < j) :
    |betaRaw k ell i j r| ≤ (2 : ℝ) ^ (6 * ell * ell) * (gauss2 (k - j) (ell - j) : ℝ) := by
  have hell2 : 2 ≤ ell := by omega
  have hn1 : ∀ n : ℕ, ((n : ℝ) + 1) ≤ 2 ^ n := by
    intro n
    have h : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    exact_mod_cast h
  have h1 : ((r : ℝ) + 1) ≤ 2 ^ ell :=
    le_trans (hn1 r) (pow_le_pow_right₀ (by norm_num) (by omega))
  have h2 : 2 * ((ell : ℝ) + 1) ≤ 2 ^ (ell + 1) := by
    rw [pow_succ]
    nlinarith [hn1 ell]
  have hgnn : (0 : ℝ) ≤ (gauss2 (k - j) (ell - j) : ℝ) := by positivity
  refine (abs_betaRaw_le hji hi hk hrj).trans ?_
  have hbound : ((r : ℝ) + 1) * (2 * ((ell : ℝ) + 1) * 2 ^ (ell * ell))
      * 2 ^ (ell * ell + 2 * ell) ≤ (2 : ℝ) ^ (6 * ell * ell) := by
    calc ((r : ℝ) + 1) * (2 * ((ell : ℝ) + 1) * 2 ^ (ell * ell)) * 2 ^ (ell * ell + 2 * ell)
        ≤ (2 : ℝ) ^ ell * ((2 : ℝ) ^ (ell + 1) * 2 ^ (ell * ell))
            * 2 ^ (ell * ell + 2 * ell) := by
          gcongr
      _ = (2 : ℝ) ^ (ell + (ell + 1 + ell * ell) + (ell * ell + 2 * ell)) := by
          rw [← pow_add, ← pow_add, ← pow_add]
      _ ≤ (2 : ℝ) ^ (6 * ell * ell) := by
          refine pow_le_pow_right₀ (by norm_num) ?_
          nlinarith
  nlinarith [hbound, hgnn]

/-- **Claim 2.18's second bullet.**  The `d < j` leftover of `betaRaw_self_split` obeys

`|leftover| · [k-j, i-j] ≤ (2^{7ℓ²} / 2^k) · [k-j, ℓ-j]`,

so dividing by `[k-j, ℓ-j] = #{L ⊇ L_j}` gives the printed `|β_j| ≤ 2^{7ℓ²-k}`.

Every `d` in the sum is `< j`, so `grWeight_mul_gauss2_le_pow` applies and each term carries
the factor `2^{k-ℓ}`; the `j` terms and the coefficient bound contribute `2^{2ℓ²+4ℓ+1}` as in
`abs_betaRaw_le_pow`, and `2ℓ² + 5ℓ + 1 ≤ 7ℓ²` for `ℓ ≥ 2`.  At `j = 0` the sum is empty and
the claim is trivial, which covers `ℓ = 1`.

The only dimension hypothesis needed is `ℓ ≤ k`: the factor `2^{-k}` comes from the surplus in
`gauss2_beta_ratio_pow`. -/
theorem abs_betaRaw_leftover_le {k ell i j : ℕ}
    (hji : j < i) (hi : i ≤ ell) (hk : ell ≤ k) :
    |∑ d ∈ Finset.range j, (grWeight k ell i j d : ℝ) * claim218Coef d j|
        * (gauss2 (k - j) (i - j) : ℝ)
      ≤ (2 : ℝ) ^ (7 * ell * ell) / (2 : ℝ) ^ k * (gauss2 (k - j) (ell - j) : ℝ) := by
  rcases Nat.eq_zero_or_pos j with hj0 | hjpos
  · subst hj0
    simp
    positivity
  have hell2 : 2 ≤ ell := by omega
  have hn1 : ∀ n : ℕ, ((n : ℝ) + 1) ≤ 2 ^ n := by
    intro n
    have h : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    exact_mod_cast h
  -- Termwise, with the `2^{k-ℓ}` factor kept.
  have hterm : ∀ d ∈ Finset.range j,
      |(grWeight k ell i j d : ℝ) * claim218Coef d j| * (gauss2 (k - j) (i - j) : ℝ)
          * 2 ^ (k - ell)
        ≤ (2 : ℝ) ^ (ell * ell + 2 * ell) * (gauss2 (k - j) (ell - j) : ℝ)
            * (2 * ((ell : ℝ) + 1) * 2 ^ (ell * ell)) := by
    intro d hd
    rw [Finset.mem_range] at hd
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (grWeight k ell i j d : ℝ))]
    have hratio : ((grWeight k ell i j d : ℝ)) * (gauss2 (k - j) (i - j) : ℝ) * 2 ^ (k - ell)
        ≤ (2 : ℝ) ^ (ell * ell + 2 * ell) * (gauss2 (k - j) (ell - j) : ℝ) := by
      exact_mod_cast grWeight_mul_gauss2_le_pow hji hi hk hd
    calc (grWeight k ell i j d : ℝ) * |claim218Coef d j| * (gauss2 (k - j) (i - j) : ℝ)
          * 2 ^ (k - ell)
        = ((grWeight k ell i j d : ℝ) * (gauss2 (k - j) (i - j) : ℝ) * 2 ^ (k - ell))
            * |claim218Coef d j| := by ring
      _ ≤ ((2 : ℝ) ^ (ell * ell + 2 * ell) * (gauss2 (k - j) (ell - j) : ℝ))
            * (2 * ((ell : ℝ) + 1) * 2 ^ (ell * ell)) :=
          mul_le_mul hratio (abs_claim218Coef_le (by omega) (by omega))
            (abs_nonneg _) (by positivity)
  -- Sum, then divide out the `2^{k-ℓ}`.
  have hsum : |∑ d ∈ Finset.range j, (grWeight k ell i j d : ℝ) * claim218Coef d j|
        * (gauss2 (k - j) (i - j) : ℝ) * 2 ^ (k - ell)
      ≤ (j : ℝ) * ((2 : ℝ) ^ (ell * ell + 2 * ell) * (gauss2 (k - j) (ell - j) : ℝ)
          * (2 * ((ell : ℝ) + 1) * 2 ^ (ell * ell))) := by
    calc |∑ d ∈ Finset.range j, (grWeight k ell i j d : ℝ) * claim218Coef d j|
          * (gauss2 (k - j) (i - j) : ℝ) * 2 ^ (k - ell)
        ≤ (∑ d ∈ Finset.range j, |(grWeight k ell i j d : ℝ) * claim218Coef d j|)
            * (gauss2 (k - j) (i - j) : ℝ) * 2 ^ (k - ell) := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ d ∈ Finset.range j, |(grWeight k ell i j d : ℝ) * claim218Coef d j|
            * (gauss2 (k - j) (i - j) : ℝ) * 2 ^ (k - ell) := by
          rw [Finset.sum_mul, Finset.sum_mul]
      _ ≤ ∑ _d ∈ Finset.range j, ((2 : ℝ) ^ (ell * ell + 2 * ell)
            * (gauss2 (k - j) (ell - j) : ℝ) * (2 * ((ell : ℝ) + 1) * 2 ^ (ell * ell))) :=
          Finset.sum_le_sum hterm
      _ = (j : ℝ) * ((2 : ℝ) ^ (ell * ell + 2 * ell) * (gauss2 (k - j) (ell - j) : ℝ)
            * (2 * ((ell : ℝ) + 1) * 2 ^ (ell * ell))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Collapse the constant: `2ℓ² + 5ℓ + 1 ≤ 7ℓ²` for `ℓ ≥ 2`.
  have hkl : (2 : ℝ) ^ (k - ell) * 2 ^ ell = 2 ^ k := by
    rw [← pow_add]
    congr 1
    omega
  have hjl : (j : ℝ) ≤ 2 ^ ell := le_trans (by exact_mod_cast Nat.cast_le.mpr (by omega : j ≤ ell))
    (le_trans (le_of_lt (by exact_mod_cast Nat.lt_two_pow_self)) (le_refl _))
  have hconst : (j : ℝ) * ((2 : ℝ) ^ (ell * ell + 2 * ell)
        * (2 * ((ell : ℝ) + 1) * 2 ^ (ell * ell))) * 2 ^ ell
      ≤ (2 : ℝ) ^ (7 * ell * ell) := by
    have h2 : 2 * ((ell : ℝ) + 1) ≤ 2 ^ (ell + 1) := by
      rw [pow_succ]; nlinarith [hn1 ell]
    calc (j : ℝ) * ((2 : ℝ) ^ (ell * ell + 2 * ell)
          * (2 * ((ell : ℝ) + 1) * 2 ^ (ell * ell))) * 2 ^ ell
        ≤ (2 : ℝ) ^ ell * ((2 : ℝ) ^ (ell * ell + 2 * ell)
            * ((2 : ℝ) ^ (ell + 1) * 2 ^ (ell * ell))) * 2 ^ ell := by
          gcongr
      _ = (2 : ℝ) ^ (ell + (ell * ell + 2 * ell + (ell + 1 + ell * ell)) + ell) := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
      _ ≤ (2 : ℝ) ^ (7 * ell * ell) := by
          refine pow_le_pow_right₀ (by norm_num) ?_
          nlinarith
  have hgnn : (0 : ℝ) ≤ (gauss2 (k - j) (ell - j) : ℝ) := by positivity
  have hpk : (0 : ℝ) < (2 : ℝ) ^ (k - ell) := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k), ← hkl]
  nlinarith [hsum, hconst, hgnn, hpk]

/-- **The `r = j` term of Claim 2.18, split.**

`betaRaw k ℓ i j j = [ℓ-j, i-j] · [k-j, ℓ-j] + (leftover) · [k-j, i-j]`, where the leftover is
the `d < j` part of the sum.

Dividing by `[k-j, ℓ-j] = #{L ⊇ L_j}` this is the paper's `([ℓ-j, i-j] + β_j) μ_{L_j,in}(f)`:
the `d = j` term of the sum is `grWeight … j · 1 = [k-i, ℓ-i]`, and
`[k-i, ℓ-i][k-j, i-j] = [ℓ-j, i-j][k-j, ℓ-j]` by `gauss2_subset_subset`.  So the leading
coefficient is `[ℓ-j, i-j]`, exactly as printed, even though the paper derives it through the
false count of `Grassmann/NonExpanding/ERRATA.md` E61. -/
theorem betaRaw_self_split {k ell i j : ℕ} (hji : j < i) (hi : i ≤ ell) (hk : ell ≤ k) :
    betaRaw k ell i j j
      = (gauss2 (ell - j) (i - j) : ℝ) * (gauss2 (k - j) (ell - j) : ℝ)
        + (∑ d ∈ Finset.range j, (grWeight k ell i j d : ℝ) * claim218Coef d j)
            * (gauss2 (k - j) (i - j) : ℝ) := by
  have hcoef : claim218Coef j j = 1 := by rw [claim218Coef]; simp
  have hw : grWeight k ell i j j = gauss2 (k - i) (ell - i) := by
    rw [grWeight]
    split_ifs with hg
    · congr 1 <;> omega
    · omega
  -- `[k-i, ℓ-i][k-j, i-j] = [ℓ-j, i-j][k-j, ℓ-j]`.
  have hid : gauss2 (k - i) (ell - i) * gauss2 (k - j) (i - j)
      = gauss2 (ell - j) (i - j) * gauss2 (k - j) (ell - j) := by
    have h := gauss2_subset_subset (k - j) (ell - j) (i - j) (by omega)
    rw [show k - j - (i - j) = k - i from by omega,
      show ell - j - (i - j) = ell - i from by omega] at h
    calc gauss2 (k - i) (ell - i) * gauss2 (k - j) (i - j)
        = gauss2 (k - j) (i - j) * gauss2 (k - i) (ell - i) := by ring
      _ = gauss2 (k - j) (ell - j) * gauss2 (ell - j) (i - j) := h.symm
      _ = gauss2 (ell - j) (i - j) * gauss2 (k - j) (ell - j) := by ring
  have hidR : (gauss2 (k - i) (ell - i) : ℝ) * (gauss2 (k - j) (i - j) : ℝ)
      = (gauss2 (ell - j) (i - j) : ℝ) * (gauss2 (k - j) (ell - j) : ℝ) := by
    exact_mod_cast congrArg (Nat.cast (R := ℝ)) hid
  rw [betaRaw, Finset.sum_range_succ, hcoef, hw, add_mul, mul_one]
  rw [hidR]
  ring

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **Claim 2.18's identity.**  Feeding `propositionB2` into each group of
`zoomIn_levelLift_grouped` and interchanging the `d, r` sums (as in Appendix B) gives

`μ_{L_j,in}(F) = (∑_{r ≤ j} β̃_r ∑_{R_r ⊆ L_j} μ_{R_r,in}(f)) / #{L ⊇ L_j}`

with the explicit `β̃_r = betaRaw`. The coefficient estimates are
`abs_betaRaw_le_pow` and `abs_betaRaw_leftover_le` above.

The interchange is over the pairs `0 ≤ d ≤ r ≤ j`, read first by `d` (with `r ∈ [d, j]`) and
then by `r` (with `d ∈ [0, r]`). -/
theorem zoomIn_levelLift_beta {i j : ℕ} (f : GrVertex i V → ℝ)
    (Lj : GrVertex j V) :
    zoomIn ell (Lj : Submodule F2 V) (levelLift i ell f)
      = (∑ r ∈ Finset.range (j + 1),
          betaRaw (Module.finrank F2 V) ell i j r *
            ∑ Rr ∈ subVertices r Lj, zoomIn i (Rr : Submodule F2 V) f)
        / ((grSlice ell (Lj : Submodule F2 V) ⊤).card : ℝ) := by
  classical
  rw [zoomIn_levelLift_grouped]
  congr 1
  -- Expand each group by Proposition B.2 and push the weight inside.
  have hgroup : ∀ d ∈ Finset.range (j + 1),
      (grWeight (Module.finrank F2 V) ell i j d : ℝ) *
          ∑ Ri ∈ Finset.univ.filter (fun Ri : GrVertex i V =>
            Module.finrank F2 (((Ri : Submodule F2 V) ⊓ (Lj : Submodule F2 V) :
              Submodule F2 V)) = d), f Ri
        = ∑ r ∈ Finset.Icc d j,
            (grWeight (Module.finrank F2 V) ell i j d : ℝ) *
              (claim218Coef d r * (gauss2 (Module.finrank F2 V - r) (i - r) : ℝ)
                * ∑ Rr ∈ subVertices r Lj, zoomIn i (Rr : Submodule F2 V) f) := by
    intro d hd
    rw [Finset.mem_range] at hd
    rw [propositionB2 (by omega : d ≤ j) f Lj, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [claim218Coef]
  rw [Finset.sum_congr rfl hgroup]
  -- Interchange `d, r` over the pairs `0 ≤ d ≤ r ≤ j`.
  rw [Finset.sum_comm' (t' := Finset.range (j + 1)) (s' := fun r => Finset.range (r + 1))
    (by
      intro d r
      simp only [Finset.mem_range, Finset.mem_Icc]
      omega)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [betaRaw, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun d _ => by ring

/-- **Erratum.**  The proof of equation (27) (Appendix B) asserts that a given `ℓ`-space `L`
has `[j d][ℓ-j, i-d]` subspaces of dimension `i` meeting `L_j` in dimension `d`.  Summed over
`d` that would have to give all `[ℓ i]` of the `i`-subspaces of `L`.  It does not: at `ℓ = 2`,
`i = j = 1` the printed count totals `2`, while `[2 1] = 3`.

See `Grassmann/NonExpanding/ERRATA.md` E61. -/
theorem equation27_printed_count_refuted :
    ∑ d ∈ Finset.range 2, gauss2 1 d * gauss2 1 (1 - d) ≠ gauss2 2 1 := by decide

/-- The corrected count carries a factor `2^{(j-d)(i-d)}` — the number of lifts of a fixed
`(i-d)`-subspace of `L/L_j` to an `i`-space meeting `L_j` in a fixed `d`-space, i.e.
`|Hom(R_i/D, L_j/D)|`.  With it the sum is `q`-Vandermonde and does give `[ℓ i]`. -/
theorem equation27_corrected_count :
    ∑ d ∈ Finset.range 2, gauss2 1 d * gauss2 1 (1 - d) * 2 ^ ((1 - d) * (1 - d))
      = gauss2 2 1 := by decide

omit [DecidableEq V] in
/-- **Claim 2.18 of the paper.**  For `0 ≤ j < i ≤ ℓ` and `k ≥ 7ℓ² + 1` there are
coefficients `β_0, …, β_j`, depending only on `k, ℓ, i, j`, such that every `F ∈ J_{≤i}`
presented as `F[L] = ∑_{R_i ⊆ L} f(R_i)` satisfies

`E_{L ⊇ L_j}[F[L]] = ([ℓ-j choose i-j] + β_j) μ_{L_j,in}(f) + ∑_{r<j} β_r ∑_{R_r ⊆ L_j} μ_{R_r,in}(f)`,

with `|β_r| ≤ 2^{6ℓ²}` for `r < j` and `|β_j| ≤ 2^{7ℓ² - k}`.

As the paper explains, this translates near-orthogonality of `F` to `J_{≤i-1}` into properties
of `f`, and back. -/
theorem claim218 {i j : ℕ} (hji : j < i) (hi : i ≤ ell)
    (hk : 7 * ell ^ 2 + 1 ≤ Module.finrank F2 V) :
    ∃ beta : ℕ → ℝ,
      (∀ r, r < j → |beta r| ≤ (2 : ℝ) ^ (6 * ell ^ 2)) ∧
      |beta j| ≤ (2 : ℝ) ^ (7 * ell ^ 2) / (2 : ℝ) ^ (Module.finrank F2 V) ∧
      ∀ (f : GrVertex i V → ℝ) (Lj : GrVertex j V),
        zoomIn ell (Lj : Submodule F2 V) (levelLift i ell f)
          = ((gauss2 (ell - j) (i - j) : ℝ) + beta j) * zoomIn i (Lj : Submodule F2 V) f
            + ∑ r ∈ Finset.range j, beta r *
                ∑ Rr ∈ subVertices r Lj, zoomIn i (Rr : Submodule F2 V) f := by
  classical
  set k := Module.finrank F2 V with hkdef
  have hellk : ell ≤ k := by nlinarith
  set D : ℝ := (gauss2 (k - j) (ell - j) : ℝ) with hD
  have hDpos : (0 : ℝ) < D := by
    rw [hD]; exact_mod_cast gauss2_pos (by omega)
  have hsq : 6 * ell * ell = 6 * ell ^ 2 := by ring
  have hsq7 : 7 * ell * ell = 7 * ell ^ 2 := by ring
  -- `β_r = betaRaw r / D`, except at `r = j`, where the headline `[ℓ-j, i-j]` is peeled off.
  set beta : ℕ → ℝ := Function.update (fun r => betaRaw k ell i j r / D) j
    ((∑ d ∈ Finset.range j, (grWeight k ell i j d : ℝ) * claim218Coef d j)
      * (gauss2 (k - j) (i - j) : ℝ) / D) with hbeta
  have hbeta_lt : ∀ r, r < j → beta r = betaRaw k ell i j r / D := by
    intro r hr
    rw [hbeta, Function.update_of_ne (by omega) _ _]
  have hbeta_j : beta j
      = (∑ d ∈ Finset.range j, (grWeight k ell i j d : ℝ) * claim218Coef d j)
          * (gauss2 (k - j) (i - j) : ℝ) / D := by
    rw [hbeta, Function.update_self]
  refine ⟨beta, ?_, ?_, ?_⟩
  · -- First bullet, `r < j`.
    intro r hr
    rw [hbeta_lt r hr, abs_div, abs_of_pos hDpos, div_le_iff₀ hDpos, ← hsq]
    exact abs_betaRaw_le_pow hji hi hellk hr
  · -- Second bullet, `r = j`.
    rw [hbeta_j, abs_div, abs_of_pos hDpos, div_le_iff₀ hDpos, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (gauss2 (k - j) (i - j) : ℝ)), ← hsq7]
    exact abs_betaRaw_leftover_le hji hi hellk
  · -- The identity.
    intro f Lj
    have hTj : ∑ Rr ∈ subVertices j Lj, zoomIn i (Rr : Submodule F2 V) f
        = zoomIn i (Lj : Submodule F2 V) f := by
      rw [subVertices_self, Finset.sum_singleton]
    have hcard : ((grSlice ell (Lj : Submodule F2 V) ⊤).card : ℝ) = D := by
      have h := card_grSlice_top (V := V) ell (Lj : Submodule F2 V) (by rw [Lj.2]; omega)
      rw [Lj.2] at h
      rw [hD, h]
    have hlow : ∑ r ∈ Finset.range j, beta r *
          ∑ Rr ∈ subVertices r Lj, zoomIn i (Rr : Submodule F2 V) f
        = (∑ r ∈ Finset.range j, betaRaw k ell i j r *
            ∑ Rr ∈ subVertices r Lj, zoomIn i (Rr : Submodule F2 V) f) / D := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      rw [hbeta_lt r hr]
      ring
    rw [zoomIn_levelLift_beta f Lj, ← hkdef, hcard, Finset.sum_range_succ, hTj,
      betaRaw_self_split hji hi hellk, hbeta_j, hlow, add_div]
    field_simp
    ring

/-! ### Claim 2.18 at `j = i`

Claim 2.18 is printed for `j < i`, but Proposition B.2 needs only `j ≤ i`, and the case
`j = i` is what Claim A.5 uses: the zoom-in of a level-`i` lift on an `i`-space is a *fixed*
multiple of the coefficient there, once the lower zoom-ins of `f` vanish.  The multiple is
`1 + O(2^{ℓ²+4ℓ-k})`, in particular at least `1/2`. -/

/-- The `d < i` weight of Claim 2.18 at `j = i`, against the `2^{k-ℓ}` surplus:
`grWeight k ℓ i i d · 2^{k-ℓ} ≤ 2^ℓ · [k-i, ℓ-i]`. -/
theorem grWeight_self_le {k ell i d : ℕ} (hd : d < i) (hi : i ≤ ell) (hk : ell ≤ k) :
    grWeight k ell i i d * 2 ^ (k - ell) ≤ 2 ^ ell * gauss2 (k - i) (ell - i) := by
  rw [grWeight]
  split_ifs with hg
  · obtain ⟨e, he⟩ : ∃ e, i = d + e ∧ 1 ≤ e := ⟨i - d, by omega, by omega⟩
    obtain ⟨m, hm⟩ : ∃ m, k = ell + m := ⟨k - ell, by omega⟩
    obtain ⟨g, hgdef⟩ : ∃ g, ell = i + e + g := ⟨ell - i - e, by omega⟩
    have h1 : k + d - (i + i) = g + m := by omega
    have h2 : ell + d - (i + i) = g := by omega
    have h3 : k - i = g + e + m := by omega
    have h4 : ell - i = g + e := by omega
    have h5 : k - ell = m := by omega
    rw [h1, h2, h3, h4, h5]
    have hbr := gauss2_beta_ratio_pow g 0 e 0 m
    simp only [Nat.add_zero, gauss2_zero_right, Nat.mul_one, Nat.zero_mul] at hbr
    have hem : (2 : ℕ) ^ m ≤ 2 ^ (e * m) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ (by omega))
    have hgl : (2 : ℕ) ^ g ≤ 2 ^ ell := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc gauss2 (g + m) g * 2 ^ m
        ≤ gauss2 (g + m) g * 2 ^ (e * m) := Nat.mul_le_mul_left _ hem
      _ ≤ 2 ^ g * gauss2 (g + e + m) (g + e) := hbr
      _ ≤ 2 ^ ell * gauss2 (g + e + m) (g + e) := Nat.mul_le_mul_right _ hgl
  · simp

/-- The exponent bookkeeping: `2·ℓ·2^ℓ·2(ℓ+1)·2^{ℓ²} ≤ 2^{k-ℓ}` for `1 ≤ ℓ` and
`k ≥ 13ℓ² + 1`. -/
theorem betaRaw_self_exponent {k ell : ℕ} (hell : 1 ≤ ell) (hk : 13 * ell ^ 2 + 1 ≤ k) :
    2 * (ell * (2 ^ ell * (2 * (ell + 1) * 2 ^ (ell * ell)))) ≤ 2 ^ (k - ell) := by
  have he1 : ell ≤ 2 ^ ell := Nat.le_of_lt Nat.lt_two_pow_self
  have he2 : ell + 1 ≤ 2 ^ (ell + 1) := Nat.le_of_lt Nat.lt_two_pow_self
  have hcalc : 2 * (ell * (2 ^ ell * (2 * (ell + 1) * 2 ^ (ell * ell))))
      ≤ 2 * (2 ^ ell * (2 ^ ell * (2 * 2 ^ (ell + 1) * 2 ^ (ell * ell)))) := by
    have h1 : ell * (2 ^ ell * (2 * (ell + 1) * 2 ^ (ell * ell)))
        ≤ 2 ^ ell * (2 ^ ell * (2 * 2 ^ (ell + 1) * 2 ^ (ell * ell))) := by
      refine Nat.mul_le_mul he1 (Nat.mul_le_mul_left _ ?_)
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he2)
    omega
  have hpow : 2 * (2 ^ ell * (2 ^ ell * (2 * 2 ^ (ell + 1) * 2 ^ (ell * ell))))
      = 2 ^ (ell * ell + 3 * ell + 3) := by
    rw [show ell * ell + 3 * ell + 3 = 1 + (ell + (ell + (1 + ((ell + 1) + ell * ell)))) from by
      ring]
    simp only [pow_add, pow_one]
    ring
  have hexp : ell * ell + 3 * ell + 3 ≤ k - ell := by
    have h1 : ell ≤ ell * ell := Nat.le_mul_of_pos_left _ hell
    have h2 : ell * ell = ell ^ 2 := by ring
    omega
  calc 2 * (ell * (2 ^ ell * (2 * (ell + 1) * 2 ^ (ell * ell))))
      ≤ 2 * (2 ^ ell * (2 ^ ell * (2 * 2 ^ (ell + 1) * 2 ^ (ell * ell)))) := hcalc
    _ = 2 ^ (ell * ell + 3 * ell + 3) := hpow
    _ ≤ 2 ^ (k - ell) := Nat.pow_le_pow_right (by norm_num) hexp

/-- The leftover sum of Claim 2.18 at `j = i` is at most half of `[k-i, ℓ-i]`. -/
theorem abs_betaRaw_self_leftover {k ell i : ℕ} (hi : i ≤ ell)
    (hk : 13 * ell ^ 2 + 1 ≤ k) :
    |∑ d ∈ Finset.range i, (grWeight k ell i i d : ℝ) * claim218Coef d i|
      ≤ (gauss2 (k - i) (ell - i) : ℝ) / 2 := by
  classical
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · simp
    positivity
  have hell : 1 ≤ ell := by omega
  have hkl : ell ≤ k := by nlinarith
  set D : ℝ := (gauss2 (k - i) (ell - i) : ℝ) with hDdef
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hpk : (0 : ℝ) < (2 : ℝ) ^ (k - ell) := by positivity
  -- Termwise.
  have hterm : ∀ d ∈ Finset.range i,
      |(grWeight k ell i i d : ℝ) * claim218Coef d i|
        ≤ ((2 : ℝ) ^ ell * D / (2 : ℝ) ^ (k - ell)) * (2 * ((ell : ℝ) + 1) * 2 ^ (ell * ell)) := by
    intro d hd
    rw [Finset.mem_range] at hd
    rw [abs_mul, Nat.abs_cast]
    refine mul_le_mul ?_ (abs_claim218Coef_le (by omega) (by omega)) (abs_nonneg _)
      (by positivity)
    rw [le_div_iff₀ hpk]
    have h := (Nat.cast_le (α := ℝ)).mpr (grWeight_self_le hd hi hkl)
    push_cast at h
    linarith [h]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hkey : 2 * ((i : ℝ) * ((2 : ℝ) ^ ell * (2 * ((ell : ℝ) + 1) * 2 ^ (ell * ell))))
      ≤ (2 : ℝ) ^ (k - ell) := by
    have hnum := (Nat.cast_le (α := ℝ)).mpr
      (betaRaw_self_exponent (k := k) (ell := ell) hell hk)
    push_cast at hnum
    have hile : (i : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hi
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ ell * (2 * ((ell : ℝ) + 1) * 2 ^ (ell * ell)) := by
      positivity
    nlinarith [hnum, hile, hpos]
  have hfin : (i : ℝ) * ((2 : ℝ) ^ ell * D / (2 : ℝ) ^ (k - ell)
        * (2 * ((ell : ℝ) + 1) * 2 ^ (ell * ell)))
      = D * (2 * ((i : ℝ) * ((2 : ℝ) ^ ell * (2 * ((ell : ℝ) + 1) * 2 ^ (ell * ell)))))
        / (2 * (2 : ℝ) ^ (k - ell)) := by
    field_simp
  rw [hfin, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
  nlinarith [hkey, hD0]

omit [DecidableEq V] in
/-- `μ_{L_i,in}(f) = f(L_i)` for an `i`-space: the only `i`-space above `L_i` is `L_i`. -/
theorem zoomIn_self {i : ℕ} (f : GrVertex i V → ℝ) (Li : GrVertex i V) :
    zoomIn i (Li : Submodule F2 V) f = f Li := by
  classical
  have hslice : grSlice i (Li : Submodule F2 V) ⊤ = {Li} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_grSlice.mpr ⟨le_rfl, le_top⟩, ?_⟩
    intro X hX
    exact (Subtype.ext (Submodule.eq_of_le_of_finrank_eq (mem_grSlice.mp hX).1
      (by rw [X.2, Li.2]))).symm
  rw [zoomIn, zoomAvg, Probability.avgOn, hslice]
  simp

omit [DecidableEq V] in
/-- **Claim 2.18 at `j = i`.**  If every zoom-in of `f` below level `i` vanishes — which by
Lemma 2.19 is exactly `∑_{L_i ⊆ ·} f ∈ J_{=i}` — then the zoom-in of that lift on an
`i`-space is a *fixed* multiple `C ≥ 1/2` of `f` there.

`C = betaRaw(k,ℓ,i,i,i)/[k-i, ℓ-i] = 1 + O(2^{ℓ²+4ℓ-k})`: the `d = i` group of Claim 2.18's
expansion contributes exactly `[k-i, ℓ-i]`, and `abs_betaRaw_self_leftover` bounds the rest
by half of it.  This is Claim A.5's main ingredient. -/
theorem levelLift_self_coeff {i : ℕ} (hi : i ≤ ell)
    (hk : 13 * ell ^ 2 + 1 ≤ Module.finrank F2 V) :
    ∃ C : ℝ, (1 : ℝ) / 2 ≤ C ∧
      ∀ f : GrVertex i V → ℝ,
        (∀ r, r < i → ∀ Rr : GrVertex r V, zoomIn i (Rr : Submodule F2 V) f = 0) →
        ∀ Li : GrVertex i V,
          zoomIn ell (Li : Submodule F2 V) (levelLift i ell f) = C * f Li := by
  classical
  set k := Module.finrank F2 V with hkdef
  have hkl : ell ≤ k := by nlinarith
  set D : ℝ := (gauss2 (k - i) (ell - i) : ℝ) with hDdef
  have hDpos : (0 : ℝ) < D := by
    rw [hDdef]
    exact_mod_cast gauss2_pos (by omega)
  have hsplit : betaRaw k ell i i i
      = D + ∑ d ∈ Finset.range i, (grWeight k ell i i d : ℝ) * claim218Coef d i := by
    rw [betaRaw, show i - i = 0 from by omega, gauss2_zero_right, Nat.cast_one, mul_one,
      Finset.sum_range_succ]
    have hw : (grWeight k ell i i i : ℝ) = D := by
      rw [grWeight, ite_eq_left (by omega : i + i ≤ ell + i), hDdef]
      congr 2 <;> omega
    have hc : claim218Coef i i = 1 := by
      rw [claim218Coef, ite_eq_left rfl, aSeq_zero]
    rw [hw, hc, mul_one]
    ring
  refine ⟨betaRaw k ell i i i / D, ?_, ?_⟩
  · have hlft := abs_betaRaw_self_leftover (k := k) (ell := ell) (i := i) hi hk
    rw [← hDdef] at hlft
    rw [le_div_iff₀ hDpos, hsplit]
    linarith [(abs_le.mp hlft).1]
  · intro f hf Li
    have hcard : ((grSlice ell (Li : Submodule F2 V) ⊤).card : ℝ) = D := by
      have h := card_grSlice_top (V := V) ell (Li : Submodule F2 V) (by rw [Li.2]; omega)
      rw [Li.2] at h
      rw [hDdef, h]
    have hself : ∑ Rr ∈ subVertices i Li, zoomIn i (Rr : Submodule F2 V) f = f Li := by
      rw [subVertices_self, Finset.sum_singleton, zoomIn_self]
    have hlow : ∀ r ∈ Finset.range i, betaRaw k ell i i r *
        ∑ Rr ∈ subVertices r Li, zoomIn i (Rr : Submodule F2 V) f = 0 := by
      intro r hr
      rw [Finset.mem_range] at hr
      rw [Finset.sum_congr rfl (fun Rr _ => hf r hr Rr), Finset.sum_const_zero, mul_zero]
    rw [zoomIn_levelLift_beta f Li, ← hkdef, hcard, Finset.sum_range_succ, hself,
      Finset.sum_congr rfl hlow, Finset.sum_const_zero, zero_add]
    ring


/-! ### Orthogonality to `J_{≤j}`, in terms of zoom-ins

The paper says the left-hand side of Claim 2.18 is "up to normalization, the inner product of
`F` with `G_{L_j}`".  That normalization is `#{L ⊇ L_j} / #Gr(V,ℓ)`, and it is nonzero, so
`F ⊥ J_{≤j}` is exactly the vanishing of all the zoom-ins `μ_{L_j,in}(F)`.
-/

open Boolean
omit [DecidableEq V] in
open Classical in
/-- `⟨F, G_{L_j}⟩ = (#{L ⊇ L_j} / #Gr(V,ℓ)) · μ_{L_j,in}(F)`. -/
theorem grInner_containIndicator (F : GrVertex ell V → ℝ) {j : ℕ} (Lj : GrVertex j V) :
    ⟪F, containIndicator j ell Lj⟫
      = ((grSlice ell (Lj : Submodule F2 V) ⊤).card : ℝ)
          / (Fintype.card (GrVertex ell V) : ℝ)
        * zoomIn ell (Lj : Submodule F2 V) F := by
  classical
  have hset : ∑ L : GrVertex ell V, F L * containIndicator j ell Lj L
      = ∑ L ∈ grSlice ell (Lj : Submodule F2 V) ⊤, F L := by
    simp only [containIndicator, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext L
    rw [Finset.mem_filter, mem_grSlice]
    exact ⟨fun h => ⟨h.2, le_top⟩, fun h => ⟨Finset.mem_univ _, h.1⟩⟩
  rw [grInner, Probability.avg, zoomIn, zoomAvg, Probability.avgOn, hset]
  split_ifs with hz
  · rw [Finset.card_eq_zero.mp hz]
    simp
  · field_simp

omit [DecidableEq V] in
open Classical in
/-- Each containment indicator lies in `J_{≤j}`, by Claim 2.17 with `f` a point mass. -/
theorem levelLE_containIndicator {j : ℕ} (Lj : GrVertex j V) :
    LevelLE j (containIndicator j ell Lj) := by
  classical
  refine (claim217 j _).mpr ⟨fun Li => if Li = Lj then 1 else 0, ?_⟩
  funext L
  rw [Finset.sum_eq_single Lj]
  · simp
  · intro Li _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ Lj) h

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **`F ⊥ J_{≤j}` iff every zoom-in of `F` on a `j`-space vanishes.**

`⟸` by Claim 2.17 and linearity; `⟹` because the normalization
`#{L ⊇ L_j} / #Gr(V,ℓ)` of `grInner_containIndicator` is nonzero once `ℓ ≤ k`. -/
theorem orthogonal_levelLE_iff_zoomIn_zero (F : GrVertex ell V → ℝ) {j : ℕ}
    (hj : j ≤ ell) (hellk : ell ≤ Module.finrank F2 V) :
    (∀ G : GrVertex ell V → ℝ, LevelLE j G → ⟪F, G⟫ = 0)
      ↔ ∀ Lj : GrVertex j V, zoomIn ell (Lj : Submodule F2 V) F = 0 := by
  classical
  have hN : (0 : ℝ) < (Fintype.card (GrVertex ell V) : ℝ) := by
    have h : Fintype.card (GrVertex ell V) = gauss2 (Module.finrank F2 V) ell := by
      rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
    rw [h]
    exact_mod_cast gauss2_pos hellk
  constructor
  · intro h Lj
    have hc : (0 : ℝ) < ((grSlice ell (Lj : Submodule F2 V) ⊤).card : ℝ) := by
      have hcard := card_grSlice_top (V := V) ell (Lj : Submodule F2 V) (by rw [Lj.2]; omega)
      rw [Lj.2] at hcard
      rw [hcard]
      exact_mod_cast gauss2_pos (by omega)
    have hz := h _ (levelLE_containIndicator Lj)
    rw [grInner_containIndicator] at hz
    have := mul_eq_zero.mp hz
    rcases this with hzero | hzero
    · exact absurd hzero (by positivity)
    · exact hzero
  · rintro h G hG
    obtain ⟨g, rfl⟩ := (claim217 j G).mp hG
    rw [grInner_sum_right]
    refine Finset.sum_eq_zero fun Lj _ => ?_
    rw [grInner_smul_right, grInner_containIndicator, h Lj]
    ring

omit [DecidableEq V] in
/-- **Lemma 2.19 of the paper.**  For `F ∈ J_{≤i}` presented by `f`, `F ∈ J_{=i}` iff every
zoom-in of `f` on a subspace of dimension `< i` vanishes (`k ≥ 7ℓ² + 1`).

Both directions go through `orthogonal_levelLE_iff_zoomIn_zero` and Claim 2.18.  The
coefficient of `μ_{L_j,in}(f)` is nonzero because `[ℓ-j, i-j] ≥ 1` while
`|β_j| ≤ 2^{7ℓ²-k} < 1`; this is where `k ≥ 7ℓ²+1` is used.  The forward direction is strong
induction on `j`: the `r < j` terms of Claim 2.18 vanish by the inductive hypothesis, leaving
`([ℓ-j, i-j] + β_j)·μ_{L_j,in}(f) = 0`. -/
theorem lemma219 {i : ℕ} (hi : i ≤ ell) (hk : 7 * ell ^ 2 + 1 ≤ Module.finrank F2 V)
    (f : GrVertex i V → ℝ) :
    LevelEq i (levelLift i ell f) ↔
      ∀ j, j < i → ∀ Lj : GrVertex j V, zoomIn i (Lj : Submodule F2 V) f = 0 := by
  classical
  have hellk : ell ≤ Module.finrank F2 V := by nlinarith
  have hLE : LevelLE i (levelLift i ell f) := ⟨f, rfl⟩
  -- Claim 2.18 at each `j < i`, with its coefficient shown nonzero.
  have hexp : ∀ j, j < i → ∃ beta : ℕ → ℝ,
      (gauss2 (ell - j) (i - j) : ℝ) + beta j ≠ 0 ∧
      ∀ Lj : GrVertex j V,
        zoomIn ell (Lj : Submodule F2 V) (levelLift i ell f)
          = ((gauss2 (ell - j) (i - j) : ℝ) + beta j) * zoomIn i (Lj : Submodule F2 V) f
            + ∑ r ∈ Finset.range j, beta r *
                ∑ Rr ∈ subVertices r Lj, zoomIn i (Rr : Submodule F2 V) f := by
    intro j hj
    obtain ⟨beta, -, hbj, hid⟩ := claim218 (V := V) (ell := ell) hj hi hk
    refine ⟨beta, ?_, hid f⟩
    -- `[ℓ-j, i-j] ≥ 1` while `|β_j| ≤ 2^{7ℓ²-k} < 1`.
    have hg1 : (1 : ℝ) ≤ (gauss2 (ell - j) (i - j) : ℝ) := by
      exact_mod_cast gauss2_pos (by omega)
    have hlt : |beta j| < 1 := by
      refine lt_of_le_of_lt hbj ?_
      rw [div_lt_one (by positivity)]
      exact pow_lt_pow_right₀ (by norm_num) (by nlinarith)
    have := abs_lt.mp hlt
    intro hzero
    linarith [this.1, this.2]
  constructor
  · -- `F ∈ J_{=i}` ⟹ the zoom-ins vanish, by strong induction on `j`.
    rintro ⟨-, horth⟩ j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj Lj
      obtain ⟨beta, hne, hid⟩ := hexp j hj
      have hzoom : zoomIn ell (Lj : Submodule F2 V) (levelLift i ell f) = 0 :=
        (orthogonal_levelLE_iff_zoomIn_zero _ (by omega) hellk).mp
          (fun G hG => horth j hj G hG) Lj
      have hlow : ∑ r ∈ Finset.range j, beta r *
          ∑ Rr ∈ subVertices r Lj, zoomIn i (Rr : Submodule F2 V) f = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        rw [Finset.mem_range] at hr
        have : ∑ Rr ∈ subVertices r Lj, zoomIn i (Rr : Submodule F2 V) f = 0 :=
          Finset.sum_eq_zero fun Rr _ => ih r hr (by omega) Rr
        rw [this, mul_zero]
      rw [hid Lj, hlow, add_zero] at hzoom
      rcases mul_eq_zero.mp hzoom with h | h
      · exact absurd h hne
      · exact h
  · -- The zoom-ins vanish ⟹ `F ∈ J_{=i}`.
    intro h
    refine ⟨hLE, fun j hj G hG => ?_⟩
    refine (orthogonal_levelLE_iff_zoomIn_zero _ (by omega) hellk).mpr ?_ G hG
    intro Lj
    obtain ⟨beta, -, hid⟩ := hexp j hj
    rw [hid Lj, h j hj Lj, mul_zero, zero_add]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [Finset.mem_range] at hr
    have : ∑ Rr ∈ subVertices r Lj, zoomIn i (Rr : Submodule F2 V) f = 0 :=
      Finset.sum_eq_zero fun Rr _ => h r (by omega) Rr
    rw [this, mul_zero]

omit [DecidableEq V] in
/-- **The level lift is injective.**  If `∑_{L_i ⊆ L} f(L_i) = 0` for every `L ∈ [V choose ℓ]`
then `f = 0`.

Lemma 2.19 applied to the zero function says every zoom-in of `f` strictly below level `i`
vanishes; Claim 2.18 at `j = i` (`levelLift_self_coeff`) then reads `0 = C·f(L_i)` with
`C ≥ 1/2`.  Equivalently: the `[k i]` containment indicators `G_{L_i}` of Claim 2.17 are
linearly independent, supplying the dimension argument for Theorem 2.16 below. -/
theorem levelLift_injective {i : ℕ} (hi : i ≤ ell)
    (hk : 13 * ell ^ 2 + 1 ≤ Module.finrank F2 V)
    {f : GrVertex i V → ℝ} (hf : levelLift i ell f = 0) : f = 0 := by
  classical
  have hk7 : 7 * ell ^ 2 + 1 ≤ Module.finrank F2 V := by nlinarith
  have hEq : LevelEq i (levelLift i ell f) := by
    rw [hf]
    exact (levelEqSubmodule (V := V) ell i).zero_mem
  have hlow := (lemma219 hi hk7 f).mp hEq
  obtain ⟨C, hC, hCid⟩ := levelLift_self_coeff (V := V) (ell := ell) hi hk
  funext Li
  have h := hCid f hlow Li
  rw [hf] at h
  have hz : zoomIn ell (Li : Submodule F2 V) (0 : GrVertex ell V → ℝ) = 0 := by
    simp [zoomIn, zoomAvg, Probability.avgOn]
  rw [hz] at h
  have hCpos : (0 : ℝ) < C := by linarith
  have hfz := (mul_eq_zero.mp h.symm).resolve_left (ne_of_gt hCpos)
  simpa using hfz

/-! ### The neighbour count behind Lemma 2.20

The paper's proof of Lemma 2.20 says only "Note that `L_i` is distributed uniformly over all
`i`-dimensional subspaces of `L`".  This needs that

`N(L_i) = #{L' ~ L : L_i ⊆ L'}`

does not depend on which `L_i ⊆ L` is chosen, only on `dim L_i`.  Counting through the
neighbour chart of `Grassmann.Graph.NeighborChart` makes this exact: a chart is a pair `(b, y)`
with `b : L → F₂` nonzero and `y ∉ L`, it covers each neighbour exactly `2^{ℓ-1}` times
(`card_filter_grChart_eq`), and `L_i ⊆ L'(b,y)` is precisely "`b` annihilates `L_i`"
(`le_grNeighborSubmodule_iff`).  The annihilating functionals are counted by
`card_nonzero_dual_annihilating`, and depend only on `dim L_i`.
-/

open Boolean
open Classical in
/-- The charts of `L` whose neighbour contains `L_i` correspond to (nonzero functional
annihilating `L_i`) × (point outside `L`). -/
def chartAboveEquiv {i : ℕ} (L : GrVertex ell V) (Li : GrVertex i V)
    (hLi : (Li : Submodule F2 V) ≤ (L : Submodule F2 V)) :
    { p : GrChart L // (Li : Submodule F2 V) ≤ (p.vertex : Submodule F2 V) } ≃
      { b : (L : Submodule F2 V) →ₗ[F2] F2 //
          b ≠ 0 ∧ (Li : Submodule F2 V)
            ≤ Submodule.map (L : Submodule F2 V).subtype (LinearMap.ker b) } ×
        { y : V // y ∉ (L : Submodule F2 V) } where
  toFun p :=
    (⟨p.1.beta, p.1.beta_ne_zero,
        (le_grNeighborSubmodule_iff p.1.beta p.1.point_notMem hLi).1 p.2⟩,
      ⟨p.1.point, p.1.point_notMem⟩)
  invFun q :=
    ⟨⟨(q.1.1, q.2.1), q.1.2.1, q.2.2⟩,
      (le_grNeighborSubmodule_iff q.1.1 q.2.2 hLi).2 q.1.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The neighbour count.**  For `L_i ⊆ L` with `dim L = ℓ = i + t`,

`#{L' ~ L : L_i ⊆ L'} · 2^{ℓ-1} = (2^t - 1)(2^{ℓ+m} - 2^ℓ)`.

The right-hand side mentions `L_i` only through `t = ℓ - dim L_i`, which is the uniformity the
paper asserts.  At `i = 0` it reduces to `grDegree_mul_two_pow`, i.e. to regularity. -/
theorem card_adjacent_above_mul {m i t : ℕ} (hell : 0 < ell)
    (hk : Module.finrank F2 V = ell + m) (L : GrVertex ell V) (Li : GrVertex i V)
    (hLi : (Li : Submodule F2 V) ≤ (L : Submodule F2 V)) (ht : ell = i + t) :
    (Finset.univ.filter fun L' : GrVertex ell V =>
        GrVertex.Adjacent L L' ∧ (Li : Submodule F2 V) ≤ (L' : Submodule F2 V)).card
      * 2 ^ (ell - 1) = (2 ^ t - 1) * (2 ^ (ell + m) - 2 ^ ell) := by
  classical
  set N : ℕ := (Finset.univ.filter fun L' : GrVertex ell V =>
      GrVertex.Adjacent L L' ∧ (Li : Submodule F2 V) ≤ (L' : Submodule F2 V)).card with hN
  set C : Finset (GrChart L) := Finset.univ.filter
      (fun p : GrChart L => (Li : Submodule F2 V) ≤ (p.vertex : Submodule F2 V)) with hC
  -- The charts above `L_i`, counted as a product.
  have hprod : C.card = (2 ^ t - 1) * (2 ^ (ell + m) - 2 ^ ell) := by
    rw [hC, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      Nat.card_congr (chartAboveEquiv L Li hLi), Nat.card_prod,
      card_nonzero_dual_annihilating hLi Li.2 (by rw [L.2, ht]),
      card_notMem_submodule hk L]
  -- The same charts, counted fibrewise over the neighbour they determine.
  have hmaps : ∀ p ∈ C, p.vertex ∈ Finset.univ.filter (fun L' : GrVertex ell V =>
      GrVertex.Adjacent L L' ∧ (Li : Submodule F2 V) ≤ (L' : Submodule F2 V)) := by
    intro p hp
    rw [hC, Finset.mem_filter] at hp
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, p.adjacent_vertex, hp.2⟩
  have hfiber : ∀ L' ∈ Finset.univ.filter (fun L' : GrVertex ell V =>
      GrVertex.Adjacent L L' ∧ (Li : Submodule F2 V) ≤ (L' : Submodule F2 V)),
      (C.filter fun p : GrChart L => p.vertex = L').card = 2 ^ (ell - 1) := by
    intro L' hL'
    rw [Finset.mem_filter] at hL'
    have hset : C.filter (fun p : GrChart L => p.vertex = L')
        = Finset.univ.filter (fun p : GrChart L => p.vertex = L') := by
      ext p
      rw [hC, Finset.filter_filter, Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨-, -, h⟩
        exact ⟨Finset.mem_univ _, h⟩
      · rintro ⟨-, h⟩
        exact ⟨Finset.mem_univ _, h ▸ hL'.2.2, h⟩
    rw [hset]
    exact card_filter_grChart_eq hell hL'.2.1
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber,
    Finset.sum_const, smul_eq_mul, ← hN] at hprod
  exact hprod

omit [DecidableEq V] in
/-- **Check at `i = 0`.**  With `L_i = ⊥` the containment condition is vacuous, so
`card_adjacent_above_mul` becomes the regularity identity `deg·2^{ℓ-1} = (2^ℓ-1)(2^{ℓ+m}-2^ℓ)`,
which `Grassmann.grDegree_mul_two_pow` also proves. -/
example {m : ℕ} (hell : 0 < ell) (hk : Module.finrank F2 V = ell + m) (L : GrVertex ell V) :
    grDegree ell m * 2 ^ (ell - 1) = (2 ^ ell - 1) * (2 ^ (ell + m) - 2 ^ ell) := by
  classical
  have h := card_adjacent_above_mul (ell := ell) (m := m) (i := 0) (t := ell) hell hk L
    botVertex bot_le (by omega)
  have hset : (Finset.univ.filter fun L' : GrVertex ell V =>
      GrVertex.Adjacent L L' ∧ ((botVertex : GrVertex 0 V) : Submodule F2 V)
        ≤ (L' : Submodule F2 V))
      = Finset.univ.filter (GrVertex.Adjacent L) := by
    ext L'
    simp [botVertex]
  rw [hset, card_adjacent_eq_grDegree hell hk] at h
  exact h

/-- **The `A` coefficient is the paper's.**  `sum_neighbors_sum_inside` produces the ratio
`(2^t - 1)/(2^ℓ - 1)` with `t = ℓ - i`; the paper writes `[ℓ-1 i]/[ℓ i]`.  They agree, because

`[ℓ-1 i](2^ℓ - 1) = [ℓ i](2^{ℓ-i} - 1)`

is exactly Fact 2.12 (`gauss2_pred_mul`) read at `ℓ - 1`.  Stated subtraction-free. -/
theorem gauss2_pred_mul_of_eq {ell i t : ℕ} (hell : 0 < ell) (ht : ell = i + t) :
    gauss2 (ell - 1) i * 2 ^ ell + gauss2 ell i
      = gauss2 (ell - 1) i + gauss2 ell i * 2 ^ t := by
  obtain ⟨e, rfl⟩ : ∃ e, ell = e + 1 := ⟨ell - 1, by omega⟩
  have h := gauss2_pred_mul e i
  rw [show e + 1 - i = t from by omega] at h
  rw [show e + 1 - 1 = e from by omega]
  exact h

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The `A` term of Lemma 2.20**, in multiplicative form.

Summing `∑_{L_i ⊆ L ∩ L'} f(L_i)` over the neighbours `L'` of `L` counts each `L_i ⊆ L` once
per neighbour above it, and `card_adjacent_above_mul` says that count is the same for every
such `L_i`.  Hence

`(∑_{L' ~ L} ∑_{L_i ⊆ L ∩ L'} f(L_i)) · 2^{ℓ-1} = (2^t - 1)(2^{ℓ+m} - 2^ℓ) · F_i[L]`,

which after dividing by `deg · 2^{ℓ-1} = (2^ℓ-1)(2^{ℓ+m}-2^ℓ)` (`grDegree_mul_two_pow`) is the
paper's `A = ([ℓ-1 i]/[ℓ i])·F_i[L]`; the two coefficients agree by Fact 2.12. -/
theorem sum_neighbors_sum_inside {i t m : ℕ} (hell : 0 < ell)
    (hk : Module.finrank F2 V = ell + m) (ht : ell = i + t)
    (f : GrVertex i V → ℝ) (L : GrVertex ell V) :
    (∑ L' ∈ grNeighbors L,
        ∑ Li ∈ (subVertices i L).filter
          (fun Li : GrVertex i V => (Li : Submodule F2 V) ≤ (L' : Submodule F2 V)),
            f Li) * 2 ^ (ell - 1)
      = (((2 ^ t - 1) * (2 ^ (ell + m) - 2 ^ ell) : ℕ) : ℝ)
          * ∑ Li ∈ subVertices i L, f Li := by
  classical
  -- Double count the pairs `(L', L_i)` with `L_i ⊆ L ∩ L'`.
  have hdc : ∑ L' ∈ grNeighbors L,
      ∑ Li ∈ (subVertices i L).filter
        (fun Li : GrVertex i V => (Li : Submodule F2 V) ≤ (L' : Submodule F2 V)), f Li
      = ∑ Li ∈ subVertices i L,
          ((Finset.univ.filter fun L' : GrVertex ell V =>
            GrVertex.Adjacent L L' ∧ (Li : Submodule F2 V) ≤ (L' : Submodule F2 V)).card : ℝ)
            * f Li := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Li _ => ?_
    rw [← Finset.sum_filter, grNeighbors, Finset.filter_filter, Finset.sum_const,
      nsmul_eq_mul]
  -- The count is the same for every `L_i ⊆ L`.
  have hconst : ∀ Li ∈ subVertices i L,
      ((Finset.univ.filter fun L' : GrVertex ell V =>
        GrVertex.Adjacent L L' ∧ (Li : Submodule F2 V) ≤ (L' : Submodule F2 V)).card : ℝ)
          * 2 ^ (ell - 1)
        = (((2 ^ t - 1) * (2 ^ (ell + m) - 2 ^ ell) : ℕ) : ℝ) := by
    intro Li hLi
    have h := card_adjacent_above_mul hell hk L Li (mem_subVertices.mp hLi) ht
    exact_mod_cast congrArg (Nat.cast (R := ℝ)) h
  rw [hdc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Li hLi => ?_
  rw [mul_comm (((2 ^ t - 1) * (2 ^ (ell + m) - 2 ^ ell) : ℕ) : ℝ), ← hconst Li hLi]
  ring

/-! ### The point-to-space-above fibration

In the proof of Lemma 2.20 the paper reparameterises the `B` term as `f_i(R_{i-1} ⊕ Span(x))`
with `x` ranging over points.  This needs: for `x ∉ R` the space `R ⊕ Span(x)` has dimension
`dim R + 1`, and each such space arises from exactly `2^{dim R}` points, the ones in it but not
in `R`.
-/

/-- The `(r+1)`-space `R ⊕ Span(x)` cut out by a point `x ∉ R`. -/
def supVertex (R : Submodule F2 V) {r : ℕ} (hR : Module.finrank F2 R = r)
    (x : { x : V // x ∉ R }) : GrVertex (r + 1) V :=
  ⟨R ⊔ Submodule.span F2 {x.1}, by
    have hx0 : x.1 ≠ 0 := fun h => x.2 (h ▸ R.zero_mem)
    have hinf : R ⊓ Submodule.span F2 ({x.1} : Set V) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro y ⟨hyR, hyS⟩
      rcases eq_zero_or_eq_of_mem_span_singleton hyS with h | h
      · exact h
      · exact absurd (h ▸ hyR) x.2
    have h := Submodule.finrank_sup_add_finrank_inf_eq R (Submodule.span F2 ({x.1} : Set V))
    rw [hinf, hR, finrank_span_singleton hx0] at h
    simpa using h⟩

omit [DecidableEq V] in
@[simp] theorem supVertex_coe (R : Submodule F2 V) {r : ℕ} (hR : Module.finrank F2 R = r)
    (x : { x : V // x ∉ R }) :
    (supVertex R hR x : Submodule F2 V) = R ⊔ Submodule.span F2 {x.1} := rfl

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The fibration.**  Summing over the points outside `R` counts each `(r+1)`-space above `R`
exactly `2^r` times:

`∑_{x ∉ R} g(R ⊕ Span x) = 2^r · ∑_{L ⊇ R, dim L = r+1} g(L)`.

The fibre over `L` is `L \ R`, of size `2^{r+1} - 2^r = 2^r`. -/
theorem sum_supVertex (R : Submodule F2 V) {r : ℕ} (hR : Module.finrank F2 R = r)
    (g : GrVertex (r + 1) V → ℝ) :
    ∑ x : { x : V // x ∉ R }, g (supVertex R hR x)
      = 2 ^ r * ∑ L ∈ grSlice (r + 1) R ⊤, g L := by
  classical
  -- The number of points of a submodule.
  have hcardMem : ∀ M : Submodule F2 V,
      (Finset.univ.filter (fun x : V => x ∈ M)).card = 2 ^ Module.finrank F2 M := by
    intro M
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact card_eq_two_pow_finrank (W := M)
  -- Each point lands above `R`.
  have hmaps : ∀ x ∈ (Finset.univ : Finset { x : V // x ∉ R }),
      supVertex R hR x ∈ grSlice (r + 1) R ⊤ := by
    intro x _
    rw [mem_grSlice]
    exact ⟨le_sup_left, le_top⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun x => g (supVertex R hR x)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun L hL => ?_
  -- On the fibre over `L` the summand is constant.
  have hconst : ∀ x ∈ Finset.univ.filter
      (fun x : { x : V // x ∉ R } => supVertex R hR x = L),
      g (supVertex R hR x) = g L := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [hx.2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  -- The fibre over `L` is `L \ R`.
  have hset : Finset.univ.filter (fun x : { x : V // x ∉ R } => supVertex R hR x = L)
      = Finset.univ.filter (fun x : { x : V // x ∉ R } => x.1 ∈ (L : Submodule F2 V)) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨-, h⟩
      refine ⟨Finset.mem_univ _, ?_⟩
      have hmem : x.1 ∈ (supVertex R hR x : Submodule F2 V) :=
        Submodule.mem_sup_right (Submodule.mem_span_singleton_self x.1)
      rwa [h] at hmem
    · rintro ⟨-, hxL⟩
      refine ⟨Finset.mem_univ _, ?_⟩
      have hRL : R ≤ (L : Submodule F2 V) := (mem_grSlice.mp hL).1
      have hle : (supVertex R hR x : Submodule F2 V) ≤ (L : Submodule F2 V) := by
        rw [supVertex_coe]
        exact sup_le hRL ((Submodule.span_le).2 (by simpa using hxL))
      exact Subtype.ext (Submodule.eq_of_le_of_finrank_eq hle
        (by rw [(supVertex R hR x).2, L.2]))
  rw [hset]
  -- Count it: `2^{r+1} - 2^r = 2^r`.
  have hRL : R ≤ (L : Submodule F2 V) := (mem_grSlice.mp hL).1
  have hequiv : (Finset.univ.filter
        (fun x : { x : V // x ∉ R } => x.1 ∈ (L : Submodule F2 V))).card
      = (Finset.univ.filter (fun x : V => x ∈ (L : Submodule F2 V)) \
          Finset.univ.filter (fun x : V => x ∈ R)).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_coe]
    refine Fintype.card_congr ?_
    refine (Equiv.subtypeSubtypeEquivSubtypeInter _ _).trans ?_
    refine Equiv.subtypeEquivRight fun x => ?_
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hsub : Finset.univ.filter (fun x : V => x ∈ R)
      ⊆ Finset.univ.filter (fun x : V => x ∈ (L : Submodule F2 V)) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, hRL hx.2⟩
  have hcs := Finset.card_sdiff_add_card_eq_card hsub
  rw [hcardMem, hcardMem, L.2, hR] at hcs
  have hfibcard : (Finset.univ.filter (fun x : V => x ∈ (L : Submodule F2 V)) \
      Finset.univ.filter (fun x : V => x ∈ R)).card = 2 ^ r := by
    have hp : (2 : ℕ) ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; ring
    omega
  rw [hequiv, hfibcard]
  push_cast
  ring

omit [DecidableEq V] in
/-- A nonzero `F₂`-functional takes the value `1` on exactly half its domain.

The level set `{v : b v = 1}` is a coset of `ker b`, so `v ↦ v - v₀` for any fixed `v₀` with
`b v₀ = 1` is a bijection onto the kernel. -/
theorem card_apply_eq_one {L : Submodule F2 V} {b : L →ₗ[F2] F2} (hb : b ≠ 0) {t : ℕ}
    (hL : Module.finrank F2 L = t + 1) :
    Nat.card { v : L // b v = 1 } = 2 ^ t := by
  obtain ⟨v0, hv0⟩ := exists_apply_eq_one_of_ne_zero hb
  have hker : ∀ v : { v : L // b v = 1 }, (v.1 - v0) ∈ LinearMap.ker b := by
    intro v
    rw [LinearMap.mem_ker, map_sub, v.2, hv0, sub_self]
  have hone : ∀ w : LinearMap.ker b, b (w.1 + v0) = 1 := by
    intro w
    rw [map_add, LinearMap.mem_ker.mp w.2, hv0, zero_add]
  have e : { v : L // b v = 1 } ≃ LinearMap.ker b :=
    ⟨fun v => ⟨v.1 - v0, hker v⟩, fun w => ⟨w.1 + v0, hone w⟩,
      fun v => Subtype.ext (by simp), fun w => Subtype.ext (by simp)⟩
  rw [Nat.card_congr e, card_eq_two_pow_finrank]
  congr 1
  have h := finrank_ker_add_one hb
  rw [hL] at h
  omega

omit [DecidableEq V] in
/-- **The partition of `B` is well defined** (proof of Lemma 2.20).  An `i`-space inside a
neighbour `L'` of `L` but not inside `L` meets `L` in dimension exactly `i - 1`.

`L ∩ L'` is a hyperplane of `L'` and `L_i ⊆ L'`, so `L_i ∩ L = L_i ∩ (L ∩ L')` can drop the
dimension by at most one; and it does drop, since `L_i ⊄ L`. -/
theorem finrank_inf_add_one {i : ℕ} (hell : 0 < ell) {L L' : GrVertex ell V}
    (hadj : GrVertex.Adjacent L L') {Li : GrVertex i V}
    (hLi' : (Li : Submodule F2 V) ≤ (L' : Submodule F2 V))
    (hLiL : ¬ (Li : Submodule F2 V) ≤ (L : Submodule F2 V)) :
    Module.finrank F2 (((Li : Submodule F2 V) ⊓ (L : Submodule F2 V) : Submodule F2 V)) + 1
      = i := by
  have hadj' : Module.finrank F2 (((L : Submodule F2 V) ⊓ (L' : Submodule F2 V) :
      Submodule F2 V)) = ell - 1 := hadj
  -- `L_i ∩ L = L_i ∩ (L ∩ L')`, because `L_i ⊆ L'`.
  have hsame : ((Li : Submodule F2 V) ⊓ (L : Submodule F2 V) : Submodule F2 V)
      = ((Li : Submodule F2 V) ⊓ ((L : Submodule F2 V) ⊓ (L' : Submodule F2 V)) :
          Submodule F2 V) := by
    refine le_antisymm (le_inf inf_le_left (le_inf inf_le_right ?_))
      (le_inf inf_le_left (le_trans inf_le_right inf_le_left))
    exact le_trans inf_le_left hLi'
  -- Lower bound, from `L_i ⊔ (L ∩ L') ≤ L'`.
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (Li : Submodule F2 V)
    (((L : Submodule F2 V) ⊓ (L' : Submodule F2 V) : Submodule F2 V))
  have hub : Module.finrank F2 (((Li : Submodule F2 V) ⊔
      ((L : Submodule F2 V) ⊓ (L' : Submodule F2 V)) : Submodule F2 V)) ≤ ell := by
    have h := Submodule.finrank_mono (sup_le hLi' inf_le_right :
      ((Li : Submodule F2 V) ⊔ ((L : Submodule F2 V) ⊓ (L' : Submodule F2 V)) :
        Submodule F2 V) ≤ (L' : Submodule F2 V))
    rwa [L'.2] at h
  rw [Li.2, hadj'] at hsum
  -- Upper bound, strict because `L_i ⊄ L`.
  have hlt : Module.finrank F2 (((Li : Submodule F2 V) ⊓ (L : Submodule F2 V) :
      Submodule F2 V)) < i := by
    have hle2 : Module.finrank F2 (((Li : Submodule F2 V) ⊓ (L : Submodule F2 V) :
        Submodule F2 V)) ≤ i := by
      have h := Submodule.finrank_mono (inf_le_left :
        ((Li : Submodule F2 V) ⊓ (L : Submodule F2 V) : Submodule F2 V)
          ≤ (Li : Submodule F2 V))
      rwa [Li.2] at h
    rcases Nat.lt_or_ge (Module.finrank F2 (((Li : Submodule F2 V) ⊓ (L : Submodule F2 V) :
      Submodule F2 V))) i with h | h
    · exact h
    · exact absurd (le_trans (le_of_eq (Submodule.eq_of_le_of_finrank_eq inf_le_left
        (by rw [Li.2]; omega)).symm) inf_le_right) hLiL
  rw [hsame] at hlt ⊢
  omega

omit [Fintype V] [DecidableEq V] in
/-- **When a neighbour contains a point outside `L`.**  For `x ∉ L`, the chart `(b, y)` has
`x ∈ L'(b,y)` exactly when `y = x + v` for some `v ∈ L` with `b v = 1`.

This is what pins the chart's point once `L_i ⊄ L`: unlike `le_grNeighborSubmodule_iff`, which
leaves `y` free, containing a point outside `L` fixes `y` up to the level set `{b = 1}`. -/
theorem mem_grNeighborSubmodule_of_notMem {L : Submodule F2 V} (b : L →ₗ[F2] F2) {y : V}
    {x : V} (hxL : x ∉ L) :
    x ∈ grNeighborSubmodule L b y ↔ ∃ v : L, b v = 1 ∧ y = x + (v : V) := by
  have hself : ∀ w : V, w + w = 0 := by
    intro w
    have h : (2 : F2) • w = w + w := two_smul F2 w
    rw [show (2 : F2) = 0 by decide, zero_smul] at h
    exact h.symm
  constructor
  · rintro ⟨v, hv⟩
    rw [grNeighborMap_apply] at hv
    rcases f2_eq_zero_or_one (b v) with h | h
    · rw [h, zero_smul, add_zero] at hv
      exact absurd (hv ▸ v.2) hxL
    · refine ⟨v, h, ?_⟩
      rw [h, one_smul] at hv
      have hxy : x + (v : V) = y := by
        rw [← hv, add_right_comm, hself, zero_add]
      exact hxy.symm
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v, ?_⟩
    rw [grNeighborMap_apply, hv, one_smul, ← add_assoc, add_right_comm, hself, zero_add]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The neighbour count for `L_i ⊄ L`.**  If `L_i` meets `L` in an `s`-space `R`, and
`ℓ = s + t`, then `#{L' ~ L : L_i ⊆ L'} = 2^t - 1`.

Again the count depends on `L_i` only through `s = dim(L_i ∩ L)`, which is the uniformity the
paper's equation (2) needs.  The chart argument differs from `card_adjacent_above_mul`: writing
`L_i = R ⊕ Span(x)` with `x ∉ L`, containment splits into `R ⊆ L'(b,y)` — free in `y`, giving
the `2^t - 1` valid functionals — and `x ∈ L'(b,y)`, which *pins* `y` to the level set
`{b = 1}` of size `2^{ℓ-1}` (`mem_grNeighborSubmodule_of_notMem`, `card_apply_eq_one`).  The
`2^{ℓ-1}` then cancels against the chart's covering multiplicity. -/
theorem card_adjacent_above_outside {i m s t : ℕ} (hell : 0 < ell)
    (hk : Module.finrank F2 V = ell + m) (L : GrVertex ell V) (Li : GrVertex i V)
    {x : V} (hxLi : x ∈ (Li : Submodule F2 V)) (hxL : x ∉ (L : Submodule F2 V))
    (hs : Module.finrank F2 (((Li : Submodule F2 V) ⊓ (L : Submodule F2 V) :
      Submodule F2 V)) = s)
    (hi : i = s + 1) (ht : ell = s + t) :
    (Finset.univ.filter fun L' : GrVertex ell V =>
        GrVertex.Adjacent L L' ∧ (Li : Submodule F2 V) ≤ (L' : Submodule F2 V)).card
      = 2 ^ t - 1 := by
  classical
  set R : Submodule F2 V := ((Li : Submodule F2 V) ⊓ (L : Submodule F2 V) :
    Submodule F2 V) with hRdef
  have hRL : R ≤ (L : Submodule F2 V) := inf_le_right
  have hxR : x ∉ R := fun h => hxL (hRL h)
  have hx0 : x ≠ 0 := fun h => hxR (h ▸ R.zero_mem)
  -- `L_i = R ⊕ Span(x)`.
  have hLidecomp : (Li : Submodule F2 V) = R ⊔ Submodule.span F2 {x} := by
    refine (Submodule.eq_of_le_of_finrank_eq
      (sup_le inf_le_left ((Submodule.span_le).2 (by simpa using hxLi))) ?_).symm
    have hinf : R ⊓ Submodule.span F2 ({x} : Set V) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro y ⟨hyR, hyS⟩
      rcases eq_zero_or_eq_of_mem_span_singleton hyS with h | h
      · exact h
      · exact absurd (h ▸ hyR) hxR
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq R
      (Submodule.span F2 ({x} : Set V))
    rw [hinf, hs, finrank_span_singleton hx0] at hsum
    rw [Li.2, hi]
    simpa using hsum
  -- Containment in a chart's neighbour, split into the two conditions.
  have hchar : ∀ p : GrChart L, ((Li : Submodule F2 V) ≤ (p.vertex : Submodule F2 V))
      ↔ ((R ≤ Submodule.map (L : Submodule F2 V).subtype (LinearMap.ker p.beta))
          ∧ ∃ v : (L : Submodule F2 V), p.beta v = 1 ∧ p.point = x + (v : V)) := by
    intro p
    have hv : (p.vertex : Submodule F2 V) = grNeighborSubmodule (L : Submodule F2 V)
        p.beta p.point := rfl
    rw [hLidecomp, sup_le_iff, Submodule.span_singleton_le_iff_mem, hv,
      le_grNeighborSubmodule_iff p.beta p.point_notMem hRL,
      mem_grNeighborSubmodule_of_notMem p.beta hxL]
  have hself : ∀ w : V, w + w = 0 := by
    intro w
    have h : (2 : F2) • w = w + w := two_smul F2 w
    rw [show (2 : F2) = 0 by decide, zero_smul] at h
    exact h.symm
  have hnotL : ∀ v : (L : Submodule F2 V), x + (v : V) ∉ (L : Submodule F2 V) := by
    intro v hmem
    refine hxL ?_
    have hx : x = (x + (v : V)) + (v : V) := by rw [add_assoc, hself, add_zero]
    rw [hx]
    exact (L : Submodule F2 V).add_mem hmem v.2
  -- The admissible functionals: nonzero and annihilating `R`.
  set B : Finset ((L : Submodule F2 V) →ₗ[F2] F2) := Finset.univ.filter
    (fun b => b ≠ 0 ∧ R ≤ Submodule.map (L : Submodule F2 V).subtype (LinearMap.ker b))
    with hB
  have hBcard : B.card = 2 ^ t - 1 := by
    rw [hB, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact card_nonzero_dual_annihilating hRL hs (by rw [L.2, ht])
  set C : Finset (GrChart L) := Finset.univ.filter
    (fun p : GrChart L => (Li : Submodule F2 V) ≤ (p.vertex : Submodule F2 V)) with hC
  set N : ℕ := (Finset.univ.filter fun L' : GrVertex ell V =>
      GrVertex.Adjacent L L' ∧ (Li : Submodule F2 V) ≤ (L' : Submodule F2 V)).card with hN
  -- Count `C` by fibring over the neighbour.
  have hCvertex : C.card = N * 2 ^ (ell - 1) := by
    have hmaps : ∀ p ∈ C, p.vertex ∈ Finset.univ.filter (fun L' : GrVertex ell V =>
        GrVertex.Adjacent L L' ∧ (Li : Submodule F2 V) ≤ (L' : Submodule F2 V)) := by
      intro p hp
      rw [hC, Finset.mem_filter] at hp
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, p.adjacent_vertex, hp.2⟩
    have hfiber : ∀ L' ∈ Finset.univ.filter (fun L' : GrVertex ell V =>
        GrVertex.Adjacent L L' ∧ (Li : Submodule F2 V) ≤ (L' : Submodule F2 V)),
        (C.filter fun p : GrChart L => p.vertex = L').card = 2 ^ (ell - 1) := by
      intro L' hL'
      rw [Finset.mem_filter] at hL'
      have hset : C.filter (fun p : GrChart L => p.vertex = L')
          = Finset.univ.filter (fun p : GrChart L => p.vertex = L') := by
        ext p
        rw [hC, Finset.filter_filter, Finset.mem_filter, Finset.mem_filter]
        exact ⟨fun h => ⟨Finset.mem_univ _, h.2.2⟩,
          fun h => ⟨Finset.mem_univ _, h.2 ▸ hL'.2.2, h.2⟩⟩
      rw [hset]
      exact card_filter_grChart_eq hell hL'.2.1
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber,
      Finset.sum_const, smul_eq_mul, ← hN]
  -- Count `C` by fibring over the functional; each fibre is the level set `{b = 1}`.
  have hCbeta : C.card = (2 ^ t - 1) * 2 ^ (ell - 1) := by
    have hmapsB : ∀ p ∈ C, p.beta ∈ B := by
      intro p hp
      rw [hC, Finset.mem_filter] at hp
      rw [hB, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, p.beta_ne_zero, ((hchar p).mp hp.2).1⟩
    have hfiberB : ∀ b ∈ B,
        (C.filter fun p : GrChart L => p.beta = b).card = 2 ^ (ell - 1) := by
      intro b hbB
      have hbB' := hbB
      rw [hB, Finset.mem_filter] at hbB'
      obtain ⟨-, hb0, hbR⟩ := hbB'
      have hTcard : (Finset.univ.filter (fun v : (L : Submodule F2 V) => b v = 1)).card
          = 2 ^ (ell - 1) := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact card_apply_eq_one hb0 (by rw [L.2]; omega)
      rw [← hTcard]
      refine (Finset.card_bij
        (fun (v : (L : Submodule F2 V)) _ =>
          (⟨(b, x + (v : V)), hb0, hnotL v⟩ : GrChart L)) ?_ ?_ ?_).symm
      · intro v hv
        have hvb : b v = 1 := (Finset.mem_filter.mp hv).2
        have hmem : (⟨(b, x + (v : V)), hb0, hnotL v⟩ : GrChart L) ∈ C := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ (α := GrChart L) _, ?_⟩
          exact (hchar (⟨(b, x + (v : V)), hb0, hnotL v⟩ : GrChart L)).mpr
            ⟨hbR, ⟨v, hvb, rfl⟩⟩
        exact Finset.mem_filter.mpr ⟨hmem, rfl⟩
      · intro v _ w _ hvw
        have hpt : x + (v : V) = x + (w : V) :=
          congrArg (fun p : GrChart L => GrChart.point p) hvw
        exact Subtype.ext (add_left_cancel hpt)
      · intro p hp
        obtain ⟨hpC, hpb⟩ := Finset.mem_filter.mp hp
        have hpLi : (Li : Submodule F2 V)
            ≤ ((GrChart.vertex (L := L) p : GrVertex ell V) : Submodule F2 V) :=
          (Finset.mem_filter.mp hpC).2
        obtain ⟨v, hv1, hv2⟩ := ((hchar p).mp hpLi).2
        refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpb ▸ hv1⟩, ?_⟩
        refine Subtype.ext ?_
        rw [Prod.ext_iff]
        exact ⟨hpb.symm, hv2.symm⟩
    rw [Finset.card_eq_sum_card_fiberwise hmapsB, Finset.sum_congr rfl hfiberB,
      Finset.sum_const, smul_eq_mul, hBcard]
  rw [hCvertex] at hCbeta
  exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) hCbeta

open Boolean
omit [DecidableEq V] in
open Classical in
/-- Splitting the points outside `R` by whether they lie in `L`. -/
theorem sum_supVertex_split (R : Submodule F2 V) {r : ℕ} (hR : Module.finrank F2 R = r)
    (L : Submodule F2 V) (g : GrVertex (r + 1) V → ℝ) :
    ∑ x : { x : V // x ∉ R }, g (supVertex R hR x)
      = (∑ x ∈ Finset.univ.filter (fun x : { x : V // x ∉ R } => x.1 ∈ L),
            g (supVertex R hR x))
        + ∑ x ∈ Finset.univ.filter (fun x : { x : V // x ∉ R } => x.1 ∉ L),
            g (supVertex R hR x) :=
  (Finset.sum_filter_add_sum_filter_not _ _ _).symm

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The conditional-expectation identity** (proof of Lemma 2.20).  If every `i`-space above
`R` averages to zero (which is what Lemma 2.19 gives for `F_i ∈ J_{=i}`), then the outside
contribution is exactly minus the inside one:

`∑_{x ∉ L} f(R ⊕ Span x) = - ∑_{x ∈ L \ R} f(R ⊕ Span x)`.

This is the rearrangement the paper performs on its two-term conditional expectation, and it
is where `B` gets its minus sign. -/
theorem sum_supVertex_outside (R : Submodule F2 V) {r : ℕ} (hR : Module.finrank F2 R = r)
    (L : Submodule F2 V) (g : GrVertex (r + 1) V → ℝ)
    (hzero : ∑ Li ∈ grSlice (r + 1) R ⊤, g Li = 0) :
    ∑ x ∈ Finset.univ.filter (fun x : { x : V // x ∉ R } => x.1 ∉ L), g (supVertex R hR x)
      = -∑ x ∈ Finset.univ.filter (fun x : { x : V // x ∉ R } => x.1 ∈ L),
          g (supVertex R hR x) := by
  have htot := sum_supVertex R hR g
  rw [hzero, mul_zero] at htot
  rw [sum_supVertex_split R hR L g] at htot
  linarith

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The outside points fibre onto the family `L_i ∩ L = R`.**

For `R ≤ L` of dimension `s`, the points outside `L` (a subset of those outside `R`) map onto
exactly the `(s+1)`-spaces meeting `L` in `R`, each hit `2^s` times:

`∑_{x ∉ L} f(R ⊕ Span x) = 2^s · ∑_{L_i ∩ L = R} f(L_i)`.

The fibre over `L_i` is `L_i \ L`, of size `2^{s+1} - 2^s = 2^s`, because `L_i ∩ L = R` has
dimension `s`.  The left-hand side is exactly the second summand of `sum_supVertex_split`, so
this is what chains into `sum_supVertex_outside`. -/
theorem sum_supVertex_notMem {s : ℕ} (R : Submodule F2 V) (hR : Module.finrank F2 R = s)
    (L : GrVertex ell V) (hRL : R ≤ (L : Submodule F2 V))
    (f : GrVertex (s + 1) V → ℝ) :
    ∑ x ∈ Finset.univ.filter
        (fun x : { x : V // x ∉ R } => x.1 ∉ (L : Submodule F2 V)), f (supVertex R hR x)
      = 2 ^ s * ∑ Li ∈ Finset.univ.filter (fun Li : GrVertex (s + 1) V =>
          ((Li : Submodule F2 V) ⊓ (L : Submodule F2 V) : Submodule F2 V) = R), f Li := by
  classical
  have hcardMem : ∀ M : Submodule F2 V,
      (Finset.univ.filter (fun x : V => x ∈ M)).card = 2 ^ Module.finrank F2 M := by
    intro M
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact card_eq_two_pow_finrank (W := M)
  -- Each outside point produces a space meeting `L` in exactly `R`.
  have hinf : ∀ x : { x : V // x ∉ R }, x.1 ∉ (L : Submodule F2 V) →
      ((supVertex R hR x : Submodule F2 V) ⊓ (L : Submodule F2 V) : Submodule F2 V) = R := by
    intro x hxL
    refine le_antisymm ?_ (le_inf le_sup_left hRL)
    rintro y ⟨hyS, hyL⟩
    rw [supVertex_coe] at hyS
    obtain ⟨r, hr, z, hz, rfl⟩ := Submodule.mem_sup.mp hyS
    rcases eq_zero_or_eq_of_mem_span_singleton hz with h | h
    · rw [h, add_zero] at hyL ⊢
      exact hr
    · exfalso
      refine hxL ?_
      have hzL : z ∈ (L : Submodule F2 V) := by
        have : z = (r + z) - r := by abel
        rw [this]
        exact (L : Submodule F2 V).sub_mem hyL (hRL hr)
      rwa [h] at hzL
  have hmaps : ∀ x ∈ Finset.univ.filter
      (fun x : { x : V // x ∉ R } => x.1 ∉ (L : Submodule F2 V)),
      supVertex R hR x ∈ Finset.univ.filter (fun Li : GrVertex (s + 1) V =>
        ((Li : Submodule F2 V) ⊓ (L : Submodule F2 V) : Submodule F2 V) = R) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinf x hx.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun x => f (supVertex R hR x)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun Li hLi => ?_
  rw [Finset.mem_filter] at hLi
  -- The summand is constant on the fibre.
  have hconst : ∀ x ∈ (Finset.univ.filter
      (fun x : { x : V // x ∉ R } => x.1 ∉ (L : Submodule F2 V))).filter
      (fun x => supVertex R hR x = Li), f (supVertex R hR x) = f Li := by
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  -- The fibre over `L_i` is `L_i \ L`.
  have hset : (Finset.univ.filter
      (fun x : { x : V // x ∉ R } => x.1 ∉ (L : Submodule F2 V))).filter
      (fun x => supVertex R hR x = Li)
      = Finset.univ.filter (fun x : { x : V // x ∉ R } =>
          x.1 ∈ (Li : Submodule F2 V) ∧ x.1 ∉ (L : Submodule F2 V)) := by
    ext x
    rw [Finset.filter_filter, Finset.mem_filter, Finset.mem_filter]
    refine ⟨fun h => ⟨Finset.mem_univ _, ?_, h.2.1⟩, fun h => ⟨Finset.mem_univ _, h.2.2, ?_⟩⟩
    · have hmem : x.1 ∈ (supVertex R hR x : Submodule F2 V) :=
        Submodule.mem_sup_right (Submodule.mem_span_singleton_self x.1)
      rwa [h.2.2] at hmem
    · refine Subtype.ext ?_
      rw [supVertex_coe]
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · exact sup_le (le_trans (le_of_eq hLi.2.symm) inf_le_left)
          ((Submodule.span_le).2 (by simpa using h.2.1))
      · rw [Li.2]
        exact (supVertex R hR x).2
  rw [hset]
  -- The fibre is `L_i \ L`, and `L_i ∩ L = R` has dimension `s`.
  have hcardMemLi := hcardMem (Li : Submodule F2 V)
  have hcardMemL := hcardMem (L : Submodule F2 V)
  have hcardMemR := hcardMem R
  rw [Li.2] at hcardMemLi
  rw [hR] at hcardMemR
  have hVcard : (Finset.univ.filter (fun x : { x : V // x ∉ R } =>
        x.1 ∈ (Li : Submodule F2 V) ∧ x.1 ∉ (L : Submodule F2 V))).card
      = (Finset.univ.filter (fun x : V =>
          x ∈ (Li : Submodule F2 V) ∧ x ∉ (L : Submodule F2 V))).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.mk
      (fun y => ⟨y.1.1, y.2⟩)
      (fun y => ⟨⟨y.1, fun h => y.2.2 (hRL h)⟩, y.2⟩)
      (fun _ => rfl) (fun _ => rfl))
  have hsdiff : Finset.univ.filter (fun x : V =>
        x ∈ (Li : Submodule F2 V) ∧ x ∉ (L : Submodule F2 V))
      = Finset.univ.filter (fun x : V => x ∈ (Li : Submodule F2 V)) \
        Finset.univ.filter (fun x : V => x ∈ (L : Submodule F2 V)) := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  have hinter : Finset.univ.filter (fun x : V => x ∈ (Li : Submodule F2 V)) ∩
      Finset.univ.filter (fun x : V => x ∈ (L : Submodule F2 V))
      = Finset.univ.filter (fun x : V => x ∈ R) := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hLi.2]
    exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  have hcs := Finset.card_sdiff_add_card_inter
    (Finset.univ.filter (fun x : V => x ∈ (Li : Submodule F2 V)))
    (Finset.univ.filter (fun x : V => x ∈ (L : Submodule F2 V)))
  rw [hinter, hcardMemLi, hcardMemR] at hcs
  have hfin : (Finset.univ.filter (fun x : { x : V // x ∉ R } =>
      x.1 ∈ (Li : Submodule F2 V) ∧ x.1 ∉ (L : Submodule F2 V))).card = 2 ^ s := by
    rw [hVcard, hsdiff]
    have hp : (2 : ℕ) ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [pow_succ]; ring
    omega
  rw [hfin]
  push_cast
  ring

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The inside points fibre onto the interval `[R, L]`.**

The analogue of `sum_supVertex_notMem` for the other summand of `sum_supVertex_split`: for
`R ≤ L` of dimension `s`,

`∑_{x ∈ L \ R} f(R ⊕ Span x) = 2^s · ∑_{R ⊆ L_i ⊆ L} f(L_i)`,

the fibre over `L_i` being `L_i \ R`, again of size `2^{s+1} - 2^s = 2^s`. -/
theorem sum_supVertex_mem {s : ℕ} (R : Submodule F2 V) (hR : Module.finrank F2 R = s)
    (L : GrVertex ell V) (hRL : R ≤ (L : Submodule F2 V))
    (f : GrVertex (s + 1) V → ℝ) :
    ∑ x ∈ Finset.univ.filter
        (fun x : { x : V // x ∉ R } => x.1 ∈ (L : Submodule F2 V)), f (supVertex R hR x)
      = 2 ^ s * ∑ Li ∈ grSlice (s + 1) R (L : Submodule F2 V), f Li := by
  classical
  have hcardMem : ∀ M : Submodule F2 V,
      (Finset.univ.filter (fun x : V => x ∈ M)).card = 2 ^ Module.finrank F2 M := by
    intro M
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact card_eq_two_pow_finrank (W := M)
  have hmaps : ∀ x ∈ Finset.univ.filter
      (fun x : { x : V // x ∉ R } => x.1 ∈ (L : Submodule F2 V)),
      supVertex R hR x ∈ grSlice (s + 1) R (L : Submodule F2 V) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [mem_grSlice, supVertex_coe]
    exact ⟨le_sup_left, sup_le hRL ((Submodule.span_le).2 (by simpa using hx.2))⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun x => f (supVertex R hR x)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun Li hLi => ?_
  rw [mem_grSlice] at hLi
  have hconst : ∀ x ∈ (Finset.univ.filter
      (fun x : { x : V // x ∉ R } => x.1 ∈ (L : Submodule F2 V))).filter
      (fun x => supVertex R hR x = Li), f (supVertex R hR x) = f Li := by
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  -- The fibre over `L_i` is `L_i \ R`.
  have hset : (Finset.univ.filter
      (fun x : { x : V // x ∉ R } => x.1 ∈ (L : Submodule F2 V))).filter
      (fun x => supVertex R hR x = Li)
      = Finset.univ.filter (fun x : { x : V // x ∉ R } =>
          x.1 ∈ (Li : Submodule F2 V)) := by
    ext x
    rw [Finset.filter_filter, Finset.mem_filter, Finset.mem_filter]
    refine ⟨fun h => ⟨Finset.mem_univ _, ?_⟩, fun h => ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · have hmem : x.1 ∈ (supVertex R hR x : Submodule F2 V) :=
        Submodule.mem_sup_right (Submodule.mem_span_singleton_self x.1)
      rwa [h.2.2] at hmem
    · exact hLi.2 h.2
    · refine Subtype.ext ?_
      rw [supVertex_coe]
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · exact sup_le hLi.1 ((Submodule.span_le).2 (by simpa using h.2))
      · rw [Li.2]
        exact (supVertex R hR x).2
  rw [hset]
  have hcardMemLi := hcardMem (Li : Submodule F2 V)
  have hcardMemR := hcardMem R
  rw [Li.2] at hcardMemLi
  rw [hR] at hcardMemR
  have hVcard : (Finset.univ.filter (fun x : { x : V // x ∉ R } =>
        x.1 ∈ (Li : Submodule F2 V))).card
      = (Finset.univ.filter (fun x : V =>
          x ∈ (Li : Submodule F2 V) ∧ x ∉ R)).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.mk
      (fun y => ⟨y.1.1, y.2, y.1.2⟩)
      (fun y => ⟨⟨y.1, y.2.2⟩, y.2.1⟩)
      (fun _ => rfl) (fun _ => rfl))
  have hsdiff : Finset.univ.filter (fun x : V => x ∈ (Li : Submodule F2 V) ∧ x ∉ R)
      = Finset.univ.filter (fun x : V => x ∈ (Li : Submodule F2 V)) \
        Finset.univ.filter (fun x : V => x ∈ R) := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  have hinter : Finset.univ.filter (fun x : V => x ∈ (Li : Submodule F2 V)) ∩
      Finset.univ.filter (fun x : V => x ∈ R)
      = Finset.univ.filter (fun x : V => x ∈ R) := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hLi.1 h, h⟩⟩
  have hcs := Finset.card_sdiff_add_card_inter
    (Finset.univ.filter (fun x : V => x ∈ (Li : Submodule F2 V)))
    (Finset.univ.filter (fun x : V => x ∈ R))
  rw [hinter, hcardMemLi, hcardMemR] at hcs
  have hfin : (Finset.univ.filter (fun x : { x : V // x ∉ R } =>
      x.1 ∈ (Li : Submodule F2 V))).card = 2 ^ s := by
    rw [hVcard, hsdiff]
    have hp : (2 : ℕ) ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [pow_succ]; ring
    omega
  rw [hfin]
  push_cast
  ring

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The `B` identity at a fixed `R`** (the paper's conditional expectation, rearranged).

If every `(s+1)`-space above `R` averages to zero (Lemma 2.19 for `F_i ∈ J_{=i}`), then the
spaces meeting `L` in exactly `R` carry minus the mass of the interval `[R, L]`:

`∑_{L_i ∩ L = R} f(L_i) = - ∑_{R ⊆ L_i ⊆ L} f(L_i)`.

Both sides come from `sum_supVertex_split` at `R`: the outside points fibre onto the left
family (`sum_supVertex_notMem`), the inside points onto the right (`sum_supVertex_mem`), each
with the same multiplicity `2^s`, which therefore cancels. -/
theorem sum_inf_eq_neg_sum_interval {s : ℕ} (R : Submodule F2 V)
    (hR : Module.finrank F2 R = s) (L : GrVertex ell V) (hRL : R ≤ (L : Submodule F2 V))
    (f : GrVertex (s + 1) V → ℝ)
    (hzero : ∑ Li ∈ grSlice (s + 1) R ⊤, f Li = 0) :
    ∑ Li ∈ Finset.univ.filter (fun Li : GrVertex (s + 1) V =>
        ((Li : Submodule F2 V) ⊓ (L : Submodule F2 V) : Submodule F2 V) = R), f Li
      = -∑ Li ∈ grSlice (s + 1) R (L : Submodule F2 V), f Li := by
  have h1 := sum_supVertex_outside R hR (L : Submodule F2 V) f hzero
  rw [sum_supVertex_notMem R hR L hRL f, sum_supVertex_mem R hR L hRL f] at h1
  have hp : (0 : ℝ) < 2 ^ s := by positivity
  have h2 : (2 : ℝ) ^ s * (∑ Li ∈ Finset.univ.filter (fun Li : GrVertex (s + 1) V =>
      ((Li : Submodule F2 V) ⊓ (L : Submodule F2 V) : Submodule F2 V) = R), f Li)
      = (2 : ℝ) ^ s * (-∑ Li ∈ grSlice (s + 1) R (L : Submodule F2 V), f Li) := by
    rw [h1]
    ring
  exact mul_left_cancel₀ (ne_of_gt hp) h2

open Boolean
omit [DecidableEq V] in
open Classical in
/-- The family `dim(L_i ∩ L) = s` is partitioned by the intersection itself: each `L_i` in it
meets `L` in exactly one `R ∈ [L choose s]`. -/
theorem sum_partition_inf {s : ℕ} (L : GrVertex ell V) (f : GrVertex (s + 1) V → ℝ) :
    ∑ R ∈ subVertices s L,
        ∑ Li ∈ Finset.univ.filter (fun Li : GrVertex (s + 1) V =>
          ((Li : Submodule F2 V) ⊓ (L : Submodule F2 V) : Submodule F2 V)
            = (R : Submodule F2 V)), f Li
      = ∑ Li ∈ Finset.univ.filter (fun Li : GrVertex (s + 1) V =>
          Module.finrank F2 (((Li : Submodule F2 V) ⊓ (L : Submodule F2 V) :
            Submodule F2 V)) = s), f Li := by
  classical
  have hdisj : (↑(subVertices s L) : Set (GrVertex s V)).PairwiseDisjoint
      (fun R => Finset.univ.filter (fun Li : GrVertex (s + 1) V =>
        ((Li : Submodule F2 V) ⊓ (L : Submodule F2 V) : Submodule F2 V)
          = (R : Submodule F2 V))) := by
    intro R _ R' _ hne
    refine Finset.disjoint_left.mpr fun Li hLi hLi' => ?_
    rw [Finset.mem_filter] at hLi hLi'
    exact hne (Subtype.ext (hLi.2.symm.trans hLi'.2))
  rw [← Finset.sum_biUnion hdisj]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext Li
  rw [Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨R, hR, hLi⟩
    rw [Finset.mem_filter] at hLi
    exact ⟨Finset.mem_univ _, by rw [hLi.2]; exact R.2⟩
  · rintro ⟨-, hdim⟩
    refine ⟨⟨((Li : Submodule F2 V) ⊓ (L : Submodule F2 V) : Submodule F2 V), hdim⟩, ?_, ?_⟩
    · exact mem_subVertices.mpr inf_le_right
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

open Boolean
omit [DecidableEq V] in
open Classical in
/-- Summing the intervals `[R, L]` over `R ∈ [L choose s]` counts each `(s+1)`-space inside `L`
once per `s`-subspace it contains, i.e. `[s+1 s] = 2^{s+1} - 1` times. -/
theorem sum_interval_count {s : ℕ} (L : GrVertex ell V) (f : GrVertex (s + 1) V → ℝ) :
    ∑ R ∈ subVertices s L,
        ∑ Li ∈ grSlice (s + 1) (R : Submodule F2 V) (L : Submodule F2 V), f Li
      = ((2 ^ (s + 1) - 1 : ℕ) : ℝ) * ∑ Li ∈ subVertices (s + 1) L, f Li := by
  classical
  -- Double count the pairs `R ⊆ L_i ⊆ L`.
  have hswap : ∑ R ∈ subVertices s L,
      ∑ Li ∈ grSlice (s + 1) (R : Submodule F2 V) (L : Submodule F2 V), f Li
      = ∑ Li ∈ subVertices (s + 1) L,
          ((subVertices s Li).card : ℝ) * f Li := by
    rw [Finset.sum_comm' (t' := subVertices (s + 1) L) (s' := fun Li => subVertices s Li) ?_]
    · refine Finset.sum_congr rfl fun Li _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    · intro R Li
      simp only [mem_subVertices, mem_grSlice]
      constructor
      · rintro ⟨hRL, hRLi, hLiL⟩
        exact ⟨hRLi, hLiL⟩
      · rintro ⟨hRLi, hLiL⟩
        exact ⟨le_trans hRLi hLiL, hRLi, hLiL⟩
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Li _ => ?_
  have hcard : (subVertices s Li).card = 2 ^ (s + 1) - 1 := by
    have h : (subVertices s Li).card = gauss2 (s + 1) s := by
      rw [subVertices]
      have h0 := card_grSlice_bot (V := V) s (Li : Submodule F2 V)
      rw [Li.2] at h0
      exact h0
    have h2 := gauss2_pred s
    omega
  rw [hcard]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The family sum, evaluated.**  If every `(s+1)`-space above an `s`-space averages to zero
(Lemma 2.19 for `F_i ∈ J_{=i}`, with `i = s+1`), then

`∑_{dim(L_i ∩ L) = s} f(L_i) = -(2^{s+1} - 1) · F_i[L]`.

This is the paper's `E` in the proof of Lemma 2.20 after clearing denominators: the outside
mass is minus `[i 1] = 2^i - 1` times the mass inside `L`.  The proof combines
`sum_partition_inf`, `sum_inf_eq_neg_sum_interval` at each `R`, and `sum_interval_count`. -/
theorem sum_family_eq_neg {s : ℕ} (L : GrVertex ell V) (f : GrVertex (s + 1) V → ℝ)
    (hzero : ∀ R : GrVertex s V,
      ∑ Li ∈ grSlice (s + 1) (R : Submodule F2 V) ⊤, f Li = 0) :
    ∑ Li ∈ Finset.univ.filter (fun Li : GrVertex (s + 1) V =>
        Module.finrank F2 (((Li : Submodule F2 V) ⊓ (L : Submodule F2 V) :
          Submodule F2 V)) = s), f Li
      = -(((2 ^ (s + 1) - 1 : ℕ) : ℝ) * ∑ Li ∈ subVertices (s + 1) L, f Li) := by
  classical
  rw [← sum_partition_inf L f]
  have hstep : ∀ R ∈ subVertices s L,
      ∑ Li ∈ Finset.univ.filter (fun Li : GrVertex (s + 1) V =>
        ((Li : Submodule F2 V) ⊓ (L : Submodule F2 V) : Submodule F2 V)
          = (R : Submodule F2 V)), f Li
      = -∑ Li ∈ grSlice (s + 1) (R : Submodule F2 V) (L : Submodule F2 V), f Li := by
    intro R hR
    exact sum_inf_eq_neg_sum_interval (R : Submodule F2 V) R.2 L
      (mem_subVertices.mp hR) f (hzero R)
  rw [Finset.sum_congr rfl hstep, Finset.sum_neg_distrib, sum_interval_count L f]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The `B` term of Lemma 2.20**, in the same double-counted form as `A`.

The outside contribution is indexed here by the family `dim(L_i ∩ L) = s` rather than by
`L_i ⊄ L`.  For an `L_i` inside a neighbour of `L` the two conditions agree (`⊆` by
`finrank_inf_add_one`, `⊇` because `dim(L_i ∩ L) = s < i`), and the dimension form is the one
`card_adjacent_above_outside` is stated for, so the count is uniformly `2^t - 1` with no
vanishing case to split off. -/
theorem sum_neighbors_sum_outside {i s t m : ℕ} (hell : 0 < ell)
    (hk : Module.finrank F2 V = ell + m) (hi : i = s + 1) (ht : ell = s + t)
    (f : GrVertex i V → ℝ) (L : GrVertex ell V) :
    ∑ L' ∈ grNeighbors L,
        ∑ Li ∈ (Finset.univ.filter (fun Li : GrVertex i V =>
            Module.finrank F2 (((Li : Submodule F2 V) ⊓ (L : Submodule F2 V) :
              Submodule F2 V)) = s)).filter
          (fun Li : GrVertex i V => (Li : Submodule F2 V) ≤ (L' : Submodule F2 V)), f Li
      = ((2 ^ t - 1 : ℕ) : ℝ)
          * ∑ Li ∈ Finset.univ.filter (fun Li : GrVertex i V =>
              Module.finrank F2 (((Li : Submodule F2 V) ⊓ (L : Submodule F2 V) :
                Submodule F2 V)) = s), f Li := by
  classical
  -- Expand only the inner filter, then swap.
  have hinner : ∀ L' : GrVertex ell V,
      ∑ Li ∈ (Finset.univ.filter (fun Li : GrVertex i V =>
          Module.finrank F2 (((Li : Submodule F2 V) ⊓ (L : Submodule F2 V) :
            Submodule F2 V)) = s)).filter
        (fun Li : GrVertex i V => (Li : Submodule F2 V) ≤ (L' : Submodule F2 V)), f Li
      = ∑ Li ∈ Finset.univ.filter (fun Li : GrVertex i V =>
          Module.finrank F2 (((Li : Submodule F2 V) ⊓ (L : Submodule F2 V) :
            Submodule F2 V)) = s),
          (if (Li : Submodule F2 V) ≤ (L' : Submodule F2 V) then f Li else 0) :=
    fun L' => Finset.sum_filter _ _
  rw [Finset.sum_congr rfl (fun L' _ => hinner L'), Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Li hLi => ?_
  rw [Finset.mem_filter] at hLi
  -- `L_i ⊄ L`, since it meets `L` in dimension `s < i`.
  have hnotle : ¬ (Li : Submodule F2 V) ≤ (L : Submodule F2 V) := by
    intro hle
    have hinf : ((Li : Submodule F2 V) ⊓ (L : Submodule F2 V) : Submodule F2 V)
        = (Li : Submodule F2 V) := inf_eq_left.mpr hle
    have hdim := hLi.2
    rw [hinf, Li.2] at hdim
    omega
  obtain ⟨x, hxLi, hxL⟩ : ∃ x, x ∈ (Li : Submodule F2 V)
      ∧ x ∉ (L : Submodule F2 V) := by
    by_contra hcon
    push Not at hcon
    exact hnotle fun y hy => hcon y hy
  have hcard := card_adjacent_above_outside hell hk L Li hxLi hxL hLi.2 hi ht
  rw [← Finset.sum_filter, grNeighbors, Finset.filter_filter, Finset.sum_const,
    nsmul_eq_mul, hcard]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The `B` term of Lemma 2.20, evaluated.**

`∑_{L' ~ L} ∑_{L_i ⊆ L', L_i ⊄ L} f(L_i) = -(2^t - 1)(2^i - 1) · F_i[L]`, with `i = s+1` and
`t = ℓ - s`.  This combines the double count `sum_neighbors_sum_outside` with the evaluation
`sum_family_eq_neg`; the minus sign is the one the paper's `E` carries. -/
theorem sum_neighbors_sum_outside_eq {s t m : ℕ} (hell : 0 < ell)
    (hk : Module.finrank F2 V = ell + m) (ht : ell = s + t)
    (f : GrVertex (s + 1) V → ℝ) (L : GrVertex ell V)
    (hzero : ∀ R : GrVertex s V,
      ∑ Li ∈ grSlice (s + 1) (R : Submodule F2 V) ⊤, f Li = 0) :
    ∑ L' ∈ grNeighbors L,
        ∑ Li ∈ (Finset.univ.filter (fun Li : GrVertex (s + 1) V =>
            Module.finrank F2 (((Li : Submodule F2 V) ⊓ (L : Submodule F2 V) :
              Submodule F2 V)) = s)).filter
          (fun Li : GrVertex (s + 1) V =>
            (Li : Submodule F2 V) ≤ (L' : Submodule F2 V)), f Li
      = -(((2 ^ t - 1 : ℕ) : ℝ) * ((2 ^ (s + 1) - 1 : ℕ) : ℝ)
          * ∑ Li ∈ subVertices (s + 1) L, f Li) := by
  rw [sum_neighbors_sum_outside hell hk rfl ht f L, sum_family_eq_neg L f hzero]
  ring

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The `A`/`B` split** (proof of Lemma 2.20).  For a neighbour `L'` of `L`, every
`i`-space inside `L'` either lies inside `L` (the `A` family) or meets `L` in dimension exactly
`i - 1` (the `B` family).  The two are disjoint and exhaust `[L' choose i]`.

The dichotomy is `finrank_inf_add_one`: an `L_i ⊆ L'` outside `L` cannot meet `L` in less than
`i - 1`, because `L ∩ L'` is a hyperplane of `L'`. -/
theorem sum_subVertices_split {s : ℕ} (hell : 0 < ell) {L L' : GrVertex ell V}
    (hadj : GrVertex.Adjacent L L') (f : GrVertex (s + 1) V → ℝ) :
    ∑ Li ∈ subVertices (s + 1) L', f Li
      = (∑ Li ∈ (subVertices (s + 1) L).filter (fun Li : GrVertex (s + 1) V =>
            (Li : Submodule F2 V) ≤ (L' : Submodule F2 V)), f Li)
        + ∑ Li ∈ (Finset.univ.filter (fun Li : GrVertex (s + 1) V =>
            Module.finrank F2 (((Li : Submodule F2 V) ⊓ (L : Submodule F2 V) :
              Submodule F2 V)) = s)).filter
          (fun Li : GrVertex (s + 1) V =>
            (Li : Submodule F2 V) ≤ (L' : Submodule F2 V)), f Li := by
  classical
  have hdisj : Disjoint
      ((subVertices (s + 1) L).filter (fun Li : GrVertex (s + 1) V =>
        (Li : Submodule F2 V) ≤ (L' : Submodule F2 V)))
      ((Finset.univ.filter (fun Li : GrVertex (s + 1) V =>
        Module.finrank F2 (((Li : Submodule F2 V) ⊓ (L : Submodule F2 V) :
          Submodule F2 V)) = s)).filter
        (fun Li : GrVertex (s + 1) V =>
          (Li : Submodule F2 V) ≤ (L' : Submodule F2 V))) := by
    refine Finset.disjoint_left.mpr fun Li hA hB => ?_
    rw [Finset.mem_filter, mem_subVertices] at hA
    rw [Finset.mem_filter, Finset.mem_filter] at hB
    have hinf : ((Li : Submodule F2 V) ⊓ (L : Submodule F2 V) : Submodule F2 V)
        = (Li : Submodule F2 V) := inf_eq_left.mpr hA.1
    have hdim := hB.1.2
    rw [hinf, Li.2] at hdim
    omega
  rw [← Finset.sum_union hdisj]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext Li
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter,
    mem_subVertices, mem_subVertices]
  constructor
  · intro hLi'
    by_cases hle : (Li : Submodule F2 V) ≤ (L : Submodule F2 V)
    · exact Or.inl ⟨hle, hLi'⟩
    · refine Or.inr ⟨⟨Finset.mem_univ _, ?_⟩, hLi'⟩
      have h := finrank_inf_add_one hell hadj hLi' hle
      omega
  · rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact h

open Boolean
omit [DecidableEq V] in
open Classical in
/-- Lemma 2.19 gives a vanishing *average*; the computation of the `B` term needs a vanishing
*sum*.  The two agree because the slice above an `s`-space is nonempty once `s + 1 ≤ k`. -/
theorem sum_grSlice_top_eq_zero {s : ℕ} (R : GrVertex s V)
    (hs : s + 1 ≤ Module.finrank F2 V) (f : GrVertex (s + 1) V → ℝ)
    (hz : zoomIn (s + 1) (R : Submodule F2 V) f = 0) :
    ∑ Li ∈ grSlice (s + 1) (R : Submodule F2 V) ⊤, f Li = 0 := by
  classical
  have hcard : (grSlice (s + 1) (R : Submodule F2 V) ⊤).card ≠ 0 := by
    have h := card_grSlice_top (V := V) (s + 1) (R : Submodule F2 V) (by rw [R.2]; omega)
    rw [R.2] at h
    rw [h]
    have hpos := gauss2_pos (k := Module.finrank F2 V - s) (i := s + 1 - s) (by omega)
    omega
  rw [zoomIn, zoomAvg, Probability.avgOn, dite_eq_right hcard, div_eq_zero_iff] at hz
  rcases hz with h | h
  · exact h
  · exact absurd (Nat.cast_eq_zero.mp h) hcard

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **Lemma 2.20's neighbour sum, in closed form.**

`(∑_{L' ~ L} F_i[L']) · 2^{ℓ-1} = [(2^{tA}-1)(2^{ℓ+m}-2^ℓ) - 2^{ℓ-1}(2^{tB}-1)(2^i-1)] · F_i[L]`,

with `i = s+1`, `tA = ℓ - i` and `tB = ℓ - i + 1`.  This is `A + B` after `sum_subVertices_split`;
dividing by `deg·2^{ℓ-1} = (2^ℓ-1)(2^{ℓ+m}-2^ℓ)` gives the eigenvalue. -/
theorem sum_neighbors_levelLift {s tA tB m : ℕ} (hell : 0 < ell)
    (hk : Module.finrank F2 V = ell + m) (htA : ell = (s + 1) + tA) (htB : ell = s + tB)
    (f : GrVertex (s + 1) V → ℝ) (L : GrVertex ell V)
    (hzero : ∀ R : GrVertex s V,
      ∑ Li ∈ grSlice (s + 1) (R : Submodule F2 V) ⊤, f Li = 0) :
    (∑ L' ∈ grNeighbors L, ∑ Li ∈ subVertices (s + 1) L', f Li) * 2 ^ (ell - 1)
      = ((((2 ^ tA - 1) * (2 ^ (ell + m) - 2 ^ ell) : ℕ) : ℝ)
          - (2 : ℝ) ^ (ell - 1) * ((2 ^ tB - 1 : ℕ) : ℝ) * ((2 ^ (s + 1) - 1 : ℕ) : ℝ))
        * ∑ Li ∈ subVertices (s + 1) L, f Li := by
  classical
  have hsplit : ∑ L' ∈ grNeighbors L, ∑ Li ∈ subVertices (s + 1) L', f Li
      = (∑ L' ∈ grNeighbors L,
          ∑ Li ∈ (subVertices (s + 1) L).filter (fun Li : GrVertex (s + 1) V =>
            (Li : Submodule F2 V) ≤ (L' : Submodule F2 V)), f Li)
        + ∑ L' ∈ grNeighbors L,
          ∑ Li ∈ (Finset.univ.filter (fun Li : GrVertex (s + 1) V =>
            Module.finrank F2 (((Li : Submodule F2 V) ⊓ (L : Submodule F2 V) :
              Submodule F2 V)) = s)).filter
            (fun Li : GrVertex (s + 1) V =>
              (Li : Submodule F2 V) ≤ (L' : Submodule F2 V)), f Li := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun L' hL' => ?_
    rw [grNeighbors, Finset.mem_filter] at hL'
    exact sum_subVertices_split hell hL'.2 f
  rw [hsplit, add_mul, sum_neighbors_sum_inside hell hk htA f L,
    sum_neighbors_sum_outside_eq hell hk htB f L hzero]
  ring

omit [DecidableEq V] in
/-- **Lemma 2.20 of the paper.**  For `i ≤ ℓ - 1` (and `k ≥ 7ℓ² + 1`), every `F_i ∈ J_{=i}`
is an eigenfunction of `A_{G(V,ℓ)}` with eigenvalue `λ_i(k, ℓ)`.

At `i = 0` this says that `A` fixes constants, with `λ_0 = 1`.  For `i = s+1` it is the
paper's `A + B` split: `sum_subVertices_split` separates the two families,
`sum_neighbors_sum_inside` and `sum_neighbors_sum_outside_eq` evaluate them, and
`lambdaClosed_mul_denom` identifies the resulting ratio, over
`deg·2^{ℓ-1} = (2^ℓ-1)(2^{ℓ+m}-2^ℓ)`, as the paper's eigenvalue. -/
theorem lemma220 {i : ℕ} (hi : i + 1 ≤ ell) (hk : 7 * ell ^ 2 + 1 ≤ Module.finrank F2 V)
    (Fi : GrVertex ell V → ℝ) (hFi : LevelEq i Fi) :
    grOperator Fi = fun L => lambdaEig (Module.finrank F2 V) ell i * Fi L := by
  classical
  have hell0 : 0 < ell := by omega
  have hkl : 2 * ell ≤ Module.finrank F2 V := by nlinarith
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank F2 V = ell + m := ⟨Module.finrank F2 V - ell, by omega⟩
  have hmpos : 1 ≤ m := by omega
  have hdegpos : 0 < grDegree ell m := grDegree_pos hell0 (by omega)
  funext L
  have hcardN : (grNeighbors L).card = grDegree ell m := by
    rw [grNeighbors]
    exact card_adjacent_eq_grDegree hell0 hm L
  have hNne : (grNeighbors L).card ≠ 0 := by rw [hcardN]; omega
  rw [grOperator, Probability.avgOn, dite_eq_right hNne]
  match i, hFi with
  | 0, hFi =>
    -- `J_{=0}` is the constants and `λ_0 = 1`.
    obtain ⟨c, rfl⟩ := (levelLE_zero_iff _).mp hFi.1
    rw [lambdaEig_zero (by omega : ell ≠ 0), one_mul, Finset.sum_const, nsmul_eq_mul, hcardN]
    field_simp
  | (s + 1), hFi =>
    have hell : 2 ≤ ell := by omega
    obtain ⟨f, rfl⟩ := hFi.1
    -- Lemma 2.19 gives the vanishing zoom-ins, hence the vanishing sums.
    have h219 := (lemma219 (V := V) (ell := ell) (by omega) hk f).mp hFi
    have hzero : ∀ R : GrVertex s V,
        ∑ Li ∈ grSlice (s + 1) (R : Submodule F2 V) ⊤, f Li = 0 := fun R =>
      sum_grSlice_top_eq_zero R (by omega) f (h219 s (by omega) R)
    -- The neighbour sum in closed form.
    obtain ⟨tA, htA⟩ : ∃ tA, ell = (s + 1) + tA := ⟨ell - (s + 1), by omega⟩
    have hsum := sum_neighbors_levelLift (ell := ell) hell0 hm htA
      (show ell = s + (tA + 1) from by omega) f L hzero
    -- Push the `ℕ` subtractions into `ℝ`.
    have hc1 : (((2 ^ tA - 1) * (2 ^ (ell + m) - 2 ^ ell) : ℕ) : ℝ)
        = ((2 : ℝ) ^ tA - 1) * ((2 : ℝ) ^ (ell + m) - (2 : ℝ) ^ ell) := by
      have h1 : (1 : ℕ) ≤ 2 ^ tA := Nat.one_le_two_pow
      have h2 : (2 : ℕ) ^ ell ≤ 2 ^ (ell + m) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
      ring
    have hc2 : ((2 ^ (tA + 1) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (tA + 1) - 1 := by
      have h1 : (1 : ℕ) ≤ 2 ^ (tA + 1) := Nat.one_le_two_pow
      push_cast [Nat.cast_sub h1]
      ring
    have hc3 : ((2 ^ (s + 1) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (s + 1) - 1 := by
      have h1 : (1 : ℕ) ≤ 2 ^ (s + 1) := Nat.one_le_two_pow
      push_cast [Nat.cast_sub h1]
      ring
    rw [hc1, hc2, hc3, ← lambdaClosed_mul_denom (ell := ell) (i := s + 1) (tA := tA)
      (tB := tA + 1) (m := m) (by omega) htA rfl hmpos] at hsum
    -- Divide by `deg · 2^{ℓ-1} = (2^ℓ - 1)(2^{ℓ+m} - 2^ℓ)`.
    have hdeg : ((grDegree ell m : ℝ)) * (2 : ℝ) ^ (ell - 1)
        = ((2 : ℝ) ^ ell - 1) * ((2 : ℝ) ^ (ell + m) - (2 : ℝ) ^ ell) := by
      obtain ⟨e, he⟩ : ∃ e, ell = e + 1 := ⟨ell - 1, by omega⟩
      have h := grDegree_mul_two_pow e m
      rw [← he] at h
      have h1 : (2 : ℕ) ^ ell ≤ 2 ^ (ell + m) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : (1 : ℕ) ≤ 2 ^ ell := Nat.one_le_two_pow
      have hR : ((grDegree ell m * 2 ^ e : ℕ) : ℝ)
          = (((2 ^ ell - 1) * (2 ^ (ell + m) - 2 ^ ell) : ℕ) : ℝ) := by
        rw [h]
      rw [show ell - 1 = e from by omega]
      push_cast [Nat.cast_sub h1, Nat.cast_sub h2] at hR
      linarith [hR]
    have hEpos : (0 : ℝ) < (2 : ℝ) ^ (ell - 1) := by positivity
    have hdpos : (0 : ℝ) < (grDegree ell m : ℝ) := by exact_mod_cast hdegpos
    rw [lambdaEig_eq_lambdaClosed (by omega) hkl hell, hm]
    field_simp
    rw [hcardN]
    have hfinal : (∑ L' ∈ grNeighbors L, ∑ Li ∈ subVertices (s + 1) L', f Li)
          * 2 ^ (ell - 1)
        = ((grDegree ell m : ℝ) * lambdaClosed (ell + m) ell (s + 1)
            * ∑ Li ∈ subVertices (s + 1) L, f Li) * 2 ^ (ell - 1) := by
      rw [hsum, ← hdeg]
      ring
    exact mul_right_cancel₀ (ne_of_gt hEpos) hfinal

omit [DecidableEq V] in
/-- **Lemma 2.21 of the paper.**  For `ℓ ≥ 1`, the top level `J_{=ℓ}` has eigenvalue
`λ_ℓ(k, ℓ)`.

The paper treats this separately from Lemma 2.20 because `J_{=ℓ}` is all of `J_{≤ℓ}`
(`levelLE_top`), so there is no auxiliary `f` at a lower level.  Here the presentation is
`f = F` itself, since the only `ℓ`-space inside `L` is `L` (`subVertices_self`), so the `A`/`B`
computation of Lemma 2.20 applies at `s + 1 = ℓ`, i.e. `t_A = 0`.  The `A` term, counting the
`ℓ`-spaces inside `L ∩ L'` (which has dimension `ℓ - 1`), vanishes, leaving the `B` term:

`(∑_{L' ~ L} F[L'])·2^{ℓ-1} = -2^{ℓ-1}(2^ℓ - 1)·F[L]`,  i.e.  `A F = -(2^ℓ-1)/deg · F`.

The `B` term needs the level-`(ℓ-1)` zoom-ins of `F` to vanish, which follows directly from
`orthogonal_levelLE_iff_zoomIn_zero`; Claim 2.18 and Lemma 2.19 are not used.  The hypothesis
`ℓ ≥ 1` is necessary: at `ℓ = 0` the graph is a single vertex with no edges and the statement
is false for nonzero constants. -/
theorem lemma221 (hell : 1 ≤ ell) (hk : 7 * ell ^ 2 + 1 ≤ Module.finrank F2 V)
    (Fl : GrVertex ell V → ℝ) (hFl : LevelEq ell Fl) :
    grOperator Fl = fun L => lambdaEig (Module.finrank F2 V) ell ell * Fl L := by
  classical
  have hkl : 2 * ell ≤ Module.finrank F2 V := by nlinarith
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank F2 V = ell + m := ⟨Module.finrank F2 V - ell, by omega⟩
  have hmpos : 1 ≤ m := by nlinarith
  obtain ⟨s, rfl⟩ : ∃ s, ell = s + 1 := ⟨ell - 1, by omega⟩
  have hdegpos : 0 < grDegree (s + 1) m := grDegree_pos (by omega) (by omega)
  -- The presentation is `F` itself: the only `ℓ`-space inside `L` is `L`.
  have hself : ∀ L : GrVertex (s + 1) V, ∑ Li ∈ subVertices (s + 1) L, Fl Li = Fl L := by
    intro L
    rw [subVertices_self, Finset.sum_singleton]
  -- Orthogonality to `J_{≤ℓ-1}` is the vanishing of the level-`(ℓ-1)` zoom-ins.
  have hzero : ∀ R : GrVertex s V,
      ∑ Li ∈ grSlice (s + 1) (R : Submodule F2 V) ⊤, Fl Li = 0 := fun R =>
    sum_grSlice_top_eq_zero R (by omega) Fl
      ((orthogonal_levelLE_iff_zoomIn_zero Fl (by omega) (by omega)).mp
        (hFl.2 s (by omega)) R)
  funext L
  have hcardN : (grNeighbors L).card = grDegree (s + 1) m := by
    rw [grNeighbors]
    exact card_adjacent_eq_grDegree (by omega) hm L
  have hNne : (grNeighbors L).card ≠ 0 := by rw [hcardN]; omega
  rw [grOperator, Probability.avgOn, dite_eq_right hNne]
  have hsum := sum_neighbors_levelLift (ell := s + 1) (by omega) hm
    (show s + 1 = (s + 1) + 0 from by omega) (show s + 1 = s + 1 from rfl) Fl L hzero
  simp only [hself] at hsum
  -- Push the `ℕ` subtractions into `ℝ`.  The `A` coefficient `2^0 - 1` is zero.
  have hc1 : (((2 ^ 0 - 1) * (2 ^ (s + 1 + m) - 2 ^ (s + 1)) : ℕ) : ℝ)
      = ((2 : ℝ) ^ 0 - 1) * ((2 : ℝ) ^ (s + 1 + m) - (2 : ℝ) ^ (s + 1)) := by
    norm_num
  have hc2 : ((2 ^ 1 - 1 : ℕ) : ℝ) = (2 : ℝ) ^ 1 - 1 := by norm_num
  have hc3 : ((2 ^ (s + 1) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (s + 1) - 1 := by
    have h1 : (1 : ℕ) ≤ 2 ^ (s + 1) := Nat.one_le_two_pow
    push_cast [Nat.cast_sub h1]
    ring
  rw [hc1, hc2, hc3, ← lambdaClosed_mul_denom (ell := s + 1) (i := s + 1) (tA := 0)
    (tB := 1) (m := m) (by omega) (by omega) rfl hmpos] at hsum
  -- Divide by `deg · 2^{ℓ-1} = (2^ℓ - 1)(2^{ℓ+m} - 2^ℓ)`.
  have hdeg : ((grDegree (s + 1) m : ℝ)) * (2 : ℝ) ^ (s + 1 - 1)
      = ((2 : ℝ) ^ (s + 1) - 1) * ((2 : ℝ) ^ (s + 1 + m) - (2 : ℝ) ^ (s + 1)) := by
    have h := grDegree_mul_two_pow s m
    have h1 : (2 : ℕ) ^ (s + 1) ≤ 2 ^ (s + 1 + m) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (1 : ℕ) ≤ 2 ^ (s + 1) := Nat.one_le_two_pow
    have hR : ((grDegree (s + 1) m * 2 ^ s : ℕ) : ℝ)
        = (((2 ^ (s + 1) - 1) * (2 ^ (s + 1 + m) - 2 ^ (s + 1)) : ℕ) : ℝ) := by rw [h]
    rw [show s + 1 - 1 = s from by omega]
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2] at hR
    linarith [hR]
  have hEpos : (0 : ℝ) < (2 : ℝ) ^ (s + 1 - 1) := by positivity
  have hdpos : (0 : ℝ) < (grDegree (s + 1) m : ℝ) := by exact_mod_cast hdegpos
  rw [lambdaEig_self_eq_lambdaClosed hkl (by omega), hm]
  field_simp
  rw [hcardN]
  have hfinal : (∑ L' ∈ grNeighbors L, Fl L') * 2 ^ (s + 1 - 1)
      = ((grDegree (s + 1) m : ℝ) * lambdaClosed (s + 1 + m) (s + 1) (s + 1) * Fl L)
          * 2 ^ (s + 1 - 1) := by
    rw [hsum, ← hdeg]
    ring
  exact mul_right_cancel₀ (ne_of_gt hEpos) hfinal

omit [DecidableEq V] in
/-- **Theorem 2.16 of the paper**, eigenvalue half.  For `1 ≤ ℓ`, `i ≤ ℓ` and `k ≥ 7ℓ² + 1`,
each `J_{=i}` is an eigenspace of the normalized adjacency operator with eigenvalue
`λ_i(k, ℓ)`.

`ℓ ≥ 1` is necessary: at `ℓ = 0` the Grassmann graph is one vertex with no edges, so `A` is the
zero operator while `λ_0(k, 0) ≠ 0`. -/
theorem theorem216_eigenvalue {i : ℕ} (hell : 1 ≤ ell) (hi : i ≤ ell)
    (hk : 7 * ell ^ 2 + 1 ≤ Module.finrank F2 V)
    (Fi : GrVertex ell V → ℝ) (hFi : LevelEq i Fi) :
    grOperator Fi = fun L => lambdaEig (Module.finrank F2 V) ell i * Fi L := by
  rcases Nat.eq_or_lt_of_le hi with h | h
  · subst h
    exact lemma221 hell hk Fi hFi
  · exact lemma220 h hk Fi hFi

/-- The level lift `f ↦ ∑_{L_i ⊆ ·} f(L_i)` as an `ℝ`-linear map from functions on
`i`-spaces to functions on `ℓ`-spaces; its range is `J_{≤i}` (`range_levelLiftMap`). -/
def levelLiftMap (i ell : ℕ) : (GrVertex i V → ℝ) →ₗ[ℝ] (GrVertex ell V → ℝ) where
  toFun f := levelLift i ell f
  map_add' f g := by
    funext L
    simp [levelLift, Finset.sum_add_distrib]
  map_smul' c f := by
    funext L
    simp [levelLift, Finset.mul_sum]

omit [DecidableEq V] in
/-- `J_{≤i}` is exactly the range of `levelLiftMap` — this is Definition 2.2 verbatim. -/
theorem range_levelLiftMap (i : ℕ) :
    LinearMap.range (levelLiftMap (V := V) i ell) = levelLESubmodule ell i := by
  ext F
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨f, rfl⟩

omit [DecidableEq V] in
/-- **`dim J_{≤i} = [k i]`.**  The lift is injective (`levelLift_injective`), so `J_{≤i}` has
the dimension of its source `ℝ^{[V choose i]}`, whose cardinality is `[k i]`. -/
theorem finrank_levelLESubmodule {i : ℕ} (hi : i ≤ ell)
    (hk : 13 * ell ^ 2 + 1 ≤ Module.finrank F2 V) :
    Module.finrank ℝ (levelLESubmodule (V := V) ell i)
      = gauss2 (Module.finrank F2 V) i := by
  have hinj : Function.Injective (levelLiftMap (V := V) i ell) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hfz
    exact levelLift_injective hi hk hfz
  rw [← range_levelLiftMap (V := V) (ell := ell) i, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
    card_grVertex_eq_gauss2]

omit [DecidableEq V] in
/-- `J_{=0} = J_{≤0}`: the level-`0` orthogonality condition is vacuous. -/
theorem levelEqSubmodule_zero :
    levelEqSubmodule (V := V) ell 0 = levelLESubmodule ell 0 := by
  ext F
  exact ⟨fun h => h.1, fun h => ⟨h, fun j hj => absurd hj (by omega)⟩⟩

omit [DecidableEq V] in
/-- `J_{≤i} ⊓ J_{=i+1} = ⊥`: a common element is orthogonal to itself. -/
theorem levelLE_inf_levelEq_succ {i : ℕ} :
    levelLESubmodule (V := V) ell i ⊓ levelEqSubmodule ell (i + 1) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro G ⟨hLE, hEq⟩
  exact eq_zero_of_grInner_self_eq_zero (hEq.2 i (by omega) G hLE)

omit [DecidableEq V] in
/-- `J_{≤i+1} = J_{≤i} ⊔ J_{=i+1}`, the decomposition of Fact 2.3 plus `exists_levelEq_sum`. -/
theorem levelLE_succ_eq_sup {i : ℕ} (hi : i + 1 ≤ ell) :
    levelLESubmodule (V := V) ell (i + 1)
      = levelLESubmodule ell i ⊔ levelEqSubmodule ell (i + 1) := by
  refine le_antisymm (fun G hG => ?_) (sup_le ?_ ?_)
  · obtain ⟨w, hw, hwsum⟩ := exists_levelEq_sum (V := V) (ell := ell) hi G hG
    have hlow : (∑ j ∈ Finset.range (i + 1), w j) ∈ levelLESubmodule (V := V) ell i :=
      Submodule.sum_mem _ fun j hj => by
        rw [Finset.mem_range] at hj
        exact levelLE_mono (by omega) (by omega) _ (hw j (by omega)).1
    have hhigh : w (i + 1) ∈ levelEqSubmodule (V := V) ell (i + 1) := hw (i + 1) le_rfl
    have hG' : G = (∑ j ∈ Finset.range (i + 1), w j) + w (i + 1) := by
      funext L
      rw [Pi.add_apply, hwsum L, Finset.sum_range_succ, Finset.sum_apply]
    rw [hG']
    exact Submodule.add_mem_sup hlow hhigh
  · exact fun G hG => levelLE_mono (by omega) hi G hG
  · exact fun G hG => hG.1

omit [DecidableEq V] in
/-- **Theorem 2.16 of the paper**, dimension half: `dim J_{=i} = [k i] - [k i-1]` for `i ≤ ℓ`,
under `k ≥ 13ℓ² + 1`.

Stated additively; the paper's convention `[k, -1] = 0` becomes the `i = 0` case, which
`ℕ`-truncation of `i - 1` would otherwise get wrong.  `J_{≤i} = J_{≤i-1} ⊕ J_{=i}` by
`levelLE_succ_eq_sup` and `levelLE_inf_levelEq_succ`, and `dim J_{≤i} = [k i]` by
`finrank_levelLESubmodule`.  The latter is where the bound on `k` enters, through the linear
independence of the containment indicators (`levelLift_injective`, which assumes
`k ≥ 13ℓ² + 1` rather than the paper's `7ℓ² + 1`). -/
theorem theorem216_dimension {i : ℕ} (hi : i ≤ ell)
    (hk : 13 * ell ^ 2 + 1 ≤ Module.finrank F2 V) :
    Module.finrank ℝ (levelEqSubmodule (V := V) ell i)
        + (if i = 0 then 0 else gauss2 (Module.finrank F2 V) (i - 1))
      = gauss2 (Module.finrank F2 V) i := by
  match i, hi with
  | 0, _ =>
    simp only [reduceIte, add_zero]
    rw [levelEqSubmodule_zero]
    exact finrank_levelLESubmodule (Nat.zero_le _) hk
  | (m + 1), hi =>
    have hkey := Submodule.finrank_sup_add_finrank_inf_eq
      (levelLESubmodule (V := V) ell m) (levelEqSubmodule (V := V) ell (m + 1))
    rw [← levelLE_succ_eq_sup hi, levelLE_inf_levelEq_succ, finrank_bot, add_zero,
      finrank_levelLESubmodule (i := m + 1) hi hk] at hkey
    have hm := finrank_levelLESubmodule (V := V) (ell := ell) (i := m) (by omega) hk
    rw [ite_eq_right (by omega), show m + 1 - 1 = m from rfl]
    omega

/-! ## Parseval

The orthogonal decomposition `F = F_{=0} + … + F_{=ℓ}` (§2.1 of the paper) and the resulting
`‖F‖₂² = ∑_i ‖F_{=i}‖₂²`, used in §3.1 and in the proof of Fact D.1.
-/

omit [DecidableEq V] in
/-- **The level decomposition** (§2.1 of the paper).  Every function on `G(V, ℓ)` decomposes
as `∑_{i≤ℓ} F_{=i}` with `F_{=i}` the level components of Definition 2.5.

`J_{≤ℓ}` is everything (`levelLE_top`), so `exists_levelEq_sum` writes `F = ∑_{i≤ℓ} w_i`
with `w_i ∈ J_{=i}`; each `w_i` is then *the* level component of `F`, because
`F - w_i = ∑_{j ≠ i} w_j` is orthogonal to `J_{=i}` term by term (`levelEq_orthogonal`).

This holds for every `k`: the decomposition is the orthogonal splitting of a
finite-dimensional space, and the hypothesis `k ≥ 7ℓ² + 1` of Theorem 2.16 concerns only its
eigenvalue and dimension claims. -/
theorem exists_levelDecomposition (F : GrVertex ell V → ℝ) :
    ∃ Fc : ℕ → GrVertex ell V → ℝ,
      (∀ i, i ≤ ell → IsLevelComponent i F (Fc i)) ∧
      (∀ L, F L = ∑ i ∈ Finset.range (ell + 1), Fc i L) := by
  classical
  obtain ⟨w, hw, hsum⟩ := exists_levelEq_sum (le_refl ell) F (levelLE_top F)
  refine ⟨w, fun i hi => ⟨hw i hi, fun G hG => ?_⟩, hsum⟩
  have hmem : i ∈ Finset.range (ell + 1) := Finset.mem_range.mpr (by omega)
  have hFsub : (fun L => F L - w i L)
      = fun L => ∑ j ∈ (Finset.range (ell + 1)).erase i, w j L := by
    funext L
    rw [hsum L, ← Finset.sum_erase_add _ _ hmem]
    ring
  rw [hFsub, grInner_sum_left]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_erase, Finset.mem_range] at hj
  exact levelEq_orthogonal hj.1 (hw j (by omega)) hG

omit [DecidableEq V] in
/-- **Parseval** (used in §3.1 of the paper).  Given a level decomposition of `F`,
`‖F‖₂² = ∑_{i ≤ ℓ} ⟨F_{=i}, F_{=i}⟩`.  This is orthogonality of the level components; no
bound on `k` is needed. -/
theorem parseval (F : GrVertex ell V → ℝ) (Fc : ℕ → GrVertex ell V → ℝ)
    (hFc : ∀ i, i ≤ ell → IsLevelComponent i F (Fc i))
    (hsum : ∀ L, F L = ∑ i ∈ Finset.range (ell + 1), Fc i L) :
    grNormSq F = ∑ i ∈ Finset.range (ell + 1), grNormSq (Fc i) := by
  classical
  have hFeq : F = fun L => ∑ i ∈ Finset.range (ell + 1), Fc i L := funext hsum
  -- Expand both arguments and kill the off-diagonal terms by `levelEq_orthogonal`.
  have hcross : ∀ i ∈ Finset.range (ell + 1),
      ⟪Fc i, fun L => ∑ j ∈ Finset.range (ell + 1), Fc j L⟫ = grNormSq (Fc i) := by
    intro i hi
    rw [grInner_sum_right]
    rw [Finset.sum_eq_single i]
    · rfl
    · intro j hj hji
      exact levelEq_orthogonal (Ne.symm hji)
        (hFc i (by simpa using Finset.mem_range.mp hi)).1
        (hFc j (by simpa using Finset.mem_range.mp hj)).1
    · intro hi'
      exact absurd hi hi'
  calc grNormSq F
      = ⟪fun L => ∑ i ∈ Finset.range (ell + 1), Fc i L,
          fun L => ∑ j ∈ Finset.range (ell + 1), Fc j L⟫ := by
        unfold grNormSq
        rw [← hFeq]
    _ = ∑ i ∈ Finset.range (ell + 1),
          ⟪Fc i, fun L => ∑ j ∈ Finset.range (ell + 1), Fc j L⟫ := grInner_sum_left _ _ _
    _ = ∑ i ∈ Finset.range (ell + 1), grNormSq (Fc i) :=
        Finset.sum_congr rfl hcross

end Eigenspaces

end Grassmann.NonExpanding
