import Grassmann.NonExpanding.Eigenspaces

/-!
# TR17-094 §3.1: the spectral approach to expansion

This file formalizes §3.1 of Dinur, Khot, Kindler, Minzer and Safra, *On Non-Optimally
Expanding Sets in Grassmann Graphs* (ECCC TR17-094), together with Definition 3.2,
`W^{=i}[F] = ⟨F_{=i}, F_{=i}⟩` (`levelWeight`).

The argument of §3.1 is:

1. `Φ(S) ≤ 1 - δ - ε` rewrites, via equation (28), as `⟨F, A F⟩ ≥ (δ + ε)δ`;
2. expanding in the eigenbasis and peeling off `i = 0` (whose contribution is `δ²`) gives
   the paper's equation (1), `∑_{i≥1} λ_i W^{=i} ≥ δε`;
3. `λ_i ≤ 2^{-i}` plus Parseval bounds the tail `i ≥ ⌈log(2/ε)⌉` by `½εδ`;
4. hence some `i* < ⌈log(2/ε)⌉` carries weight `W^{=i*} ≥ (1/λ_{i*})·(ε/(2⌈log(2/ε)⌉))·δ`.

The statements use a natural number `t` with `2/ε ≤ 2^t` in place of `⌈log(2/ε)⌉`; this is
the only property of `⌈log(2/ε)⌉` the argument uses, and it keeps `Real.logb` out of the
statements.

The last section runs the argument forwards: caps on the weights of levels `1` and `2` bound
the adjacency form from above and hence the expansion from below
(`expansion_ge_of_levelOne_cap`, `expansion_ge_of_levelTwo_cap`), as Theorems 1.8 and 1.9 need.
-/

noncomputable section

namespace Grassmann.NonExpanding

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

section Weights

variable [Fintype V] [DecidableEq V]

/-- The family form of the decomposition `J_{≤ℓ} = J_{=ℓ} ⊕ ⋯ ⊕ J_{=0}` of §2.1: `Fc i` is
`F_{=i}` for every `i ≤ ℓ`, and the `Fc i` sum to `F`. -/
def IsLevelFamily (ell : ℕ) (F : GrVertex ell V → ℝ) (Fc : ℕ → GrVertex ell V → ℝ) : Prop :=
  (∀ i, i ≤ ell → IsLevelComponent i F (Fc i)) ∧
    (∀ L, F L = ∑ i ∈ Finset.range (ell + 1), Fc i L)

/-- **TR17-094 Definition 3.2**.  `W^{=i}[F] = ⟨F_{=i}, F_{=i}⟩`. -/
def levelWeight (Fc : ℕ → GrVertex ell V → ℝ) (i : ℕ) : ℝ :=
  grNormSq (Fc i)

omit [DecidableEq V] in
/-- Each level weight is a squared norm, hence non-negative. -/
theorem levelWeight_nonneg (Fc : ℕ → GrVertex ell V → ℝ) (i : ℕ) :
    0 ≤ levelWeight Fc i :=
  grNormSq_nonneg _

omit [DecidableEq V] in
/-- **TR17-094 §3.1.**  By orthogonality, `W^{=i}[F] = ⟨F, F_{=i}⟩`. -/
theorem levelWeight_eq_inner {F : GrVertex ell V → ℝ} {Fc : ℕ → GrVertex ell V → ℝ}
    (hFc : IsLevelFamily ell F Fc) {i : ℕ} (hi : i ≤ ell) :
    levelWeight Fc i = ⟪F, Fc i⟫ := by
  obtain ⟨hmem, horth⟩ := hFc.1 i hi
  have h := horth (Fc i) hmem
  rw [grInner_sub_left] at h
  unfold levelWeight grNormSq
  linarith

omit [DecidableEq V] in
/-- The level-`0` component of `F` is the constant `μ(F)`, by `isLevelComponent_zero` and
the uniqueness half of `exists_levelComponent`. -/
theorem levelFamily_zero {F : GrVertex ell V → ℝ} {Fc : ℕ → GrVertex ell V → ℝ}
    (hFc : IsLevelFamily ell F Fc) :
    Fc 0 = fun _ => grMu F := by
  obtain ⟨w, -, huniq⟩ := exists_levelComponent (V := V) 0 F
  rw [huniq (Fc 0) (hFc.1 0 (Nat.zero_le _)), huniq _ (isLevelComponent_zero F)]

omit [DecidableEq V] in
/-- **TR17-094 §2.4.1.**  `W^{=0}[F] = μ(F)²`. -/
theorem levelWeight_zero {F : GrVertex ell V → ℝ} {Fc : ℕ → GrVertex ell V → ℝ}
    (hFc : IsLevelFamily ell F Fc) :
    levelWeight Fc 0 = grMu F ^ 2 := by
  classical
  unfold levelWeight grNormSq grInner
  rw [levelFamily_zero hFc]
  rcases isEmpty_or_nonempty (GrVertex ell V) with hempty | hne
  · have hmu : grMu (V := V) (ell := ell) F = 0 := by
      unfold grMu Probability.avg
      simp
    rw [hmu]
    simp [Probability.avg]
  · rw [Probability.avg_const]
    ring

/-! ## The adjacency form in the eigenbasis -/

omit [DecidableEq V] in
/-- **TR17-094 §1.5.1.**  `⟨F, A F⟩ = ∑_{i ≤ ℓ} λ_i W^{=i}[F]`.

`A` is linear (`grOperator_sum`), so `A F = ∑_i A F_{=i} = ∑_i λ_i F_{=i}` by Theorem 2.16;
pairing with `F` and using `W^{=i}[F] = ⟨F, F_{=i}⟩` (`levelWeight_eq_inner`, which is where
the orthogonality of the cross terms is already spent) gives the claim.

`ℓ ≥ 1` comes from Theorem 2.16, which is false on the one-vertex graph `ℓ = 0`. -/
theorem adjacencyForm_eq_sum_lambda (hell : 1 ≤ ell) (hk : 7 * ell ^ 2 + 1 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc) :
    ⟪F, grOperator F⟫
      = ∑ i ∈ Finset.range (ell + 1),
          lambdaEig (Module.finrank F2 V) ell i * levelWeight Fc i := by
  classical
  -- `A F = ∑_i λ_i F_{=i}`.
  have hAF : grOperator F
      = fun L => ∑ i ∈ Finset.range (ell + 1),
          lambdaEig (Module.finrank F2 V) ell i * Fc i L := by
    have hFsum : F = fun L => ∑ i ∈ Finset.range (ell + 1), Fc i L := funext hFc.2
    rw [hFsum, grOperator_sum]
    funext L
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have := theorem216_eigenvalue (V := V) (ell := ell) (i := i) hell (by omega) hk
      (Fc i) (hFc.1 i (by omega)).1
    exact congrFun this L
  rw [hAF, grInner_sum_right]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [grInner_smul_right, levelWeight_eq_inner hFc (by omega)]

/-! ## Equation (1) -/

omit [DecidableEq V] in
/-- **TR17-094 equation (1)**.  If the adjacency form is at least `(δ + ε)δ` then
the levels `i ≥ 1` carry at least `δε`. -/
theorem equation1 (hell : 2 ≤ ell) (hk : 7 * ell ^ 2 + 1 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {delta eps : ℝ} (hdelta : grMu F = delta)
    (hform : (delta + eps) * delta ≤ ⟪F, grOperator F⟫) :
    delta * eps
      ≤ ∑ i ∈ Finset.Ico 1 (ell + 1),
          lambdaEig (Module.finrank F2 V) ell i * levelWeight Fc i := by
  classical
  set g : ℕ → ℝ := fun i =>
    lambdaEig (Module.finrank F2 V) ell i * levelWeight Fc i with hg
  -- Peel off `i = 0`, whose contribution is `λ_0 · W^{=0} = 1 · δ²`.
  have hsplit : ∑ i ∈ Finset.range (ell + 1), g i
      = g 0 + ∑ i ∈ Finset.Ico 1 (ell + 1), g i := by
    rw [Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive g (by omega : 0 ≤ 1) (by omega : 1 ≤ ell + 1)]
    congr 1
    simp
  have hzero : g 0 = delta ^ 2 := by
    rw [hg]
    simp only
    rw [lambdaEig_zero (by omega), levelWeight_zero hFc, hdelta, one_mul]
  rw [adjacencyForm_eq_sum_lambda (by omega) hk hFc, hsplit, hzero] at hform
  nlinarith [hform]

/-! ## The tail bound and the existence of a heavy low level -/

omit [DecidableEq V] in
/-- **TR17-094 §3.1, the tail bound.**  The levels `i ≥ t` contribute at most `½εδ` to the
adjacency form, when `2/ε ≤ 2^t` and `‖F‖₂² ≤ δ`.

`t` stands for the paper's `⌈log(2/ε)⌉`; `ht` is exactly the property of it that the
argument uses. -/
theorem spectral_tail_le (hell : 2 ≤ ell) (hk : 7 * ell ^ 2 + 1 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {delta eps : ℝ} (heps : 0 < eps) (hnorm : grNormSq F ≤ delta) {t : ℕ}
    (ht : 2 / eps ≤ (2 : ℝ) ^ t) :
    ∑ i ∈ Finset.Ico t (ell + 1),
        lambdaEig (Module.finrank F2 V) ell i * levelWeight Fc i
      ≤ eps * delta / 2 := by
  have hkl : 2 * ell ≤ Module.finrank F2 V := by nlinarith
  have ht' : 2 ≤ (2 : ℝ) ^ t * eps := by rwa [div_le_iff₀ heps] at ht
  have hteps : 1 / (2 : ℝ) ^ t ≤ eps / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  -- On the tail, `λ_i ≤ 2^{-i} ≤ 2^{-t} ≤ ε/2` by Fact 2.14.
  have hterm : ∀ i ∈ Finset.Ico t (ell + 1),
      lambdaEig (Module.finrank F2 V) ell i * levelWeight Fc i
        ≤ eps / 2 * levelWeight Fc i := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hile : i ≤ ell := by omega
    have h1 : lambdaEig (Module.finrank F2 V) ell i ≤ 1 / (2 : ℝ) ^ i := by
      rw [lambdaEig_eq_lambdaClosed hile hkl hell]
      exact lambdaClosed_le hile hkl hell
    have h2 : (1 : ℝ) / (2 : ℝ) ^ i ≤ 1 / (2 : ℝ) ^ t :=
      one_div_le_one_div_of_le (by positivity) (two_pow_le_two_pow_of_le hi.1)
    exact mul_le_mul_of_nonneg_right (by linarith) (levelWeight_nonneg Fc i)
  have hsubset : Finset.Ico t (ell + 1) ⊆ Finset.range (ell + 1) := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    exact Finset.mem_range.mpr hx.2
  calc ∑ i ∈ Finset.Ico t (ell + 1),
          lambdaEig (Module.finrank F2 V) ell i * levelWeight Fc i
      ≤ ∑ i ∈ Finset.Ico t (ell + 1), eps / 2 * levelWeight Fc i :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ i ∈ Finset.range (ell + 1), eps / 2 * levelWeight Fc i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubset
          (fun i _ _ => mul_nonneg (by positivity) (levelWeight_nonneg Fc i))
    _ = eps / 2 * ∑ i ∈ Finset.range (ell + 1), grNormSq (Fc i) := by
        rw [← Finset.mul_sum]
        rfl
    _ = eps / 2 * grNormSq F := by rw [← parseval F Fc hFc.1 hFc.2]
    _ ≤ eps / 2 * delta := by nlinarith
    _ = eps * delta / 2 := by ring

omit [DecidableEq V] in
/-- **TR17-094 §3.1, conclusion.**  The spectral reduction: for `ε > 0`, if `μ(F) = δ`,
`‖F‖₂² ≤ δ` (as for the indicator of a set of density `δ`) and the adjacency form is at least
`(δ + ε)δ`, then some level `1 ≤ i < t` has `λ_i · W^{=i} ≥ εδ/(2t)`. Here `t`, with `2/ε ≤ 2^t` and
`2 ≤ t ≤ ℓ + 1`, stands for the paper's `⌈log(2/ε)⌉`. -/
theorem exists_heavy_low_level (hell : 2 ≤ ell)
    (hk : 7 * ell ^ 2 + 1 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {delta eps : ℝ} (heps : 0 < eps) (hdelta : grMu F = delta) (hnorm : grNormSq F ≤ delta)
    {t : ℕ} (ht : 2 / eps ≤ (2 : ℝ) ^ t) (ht1 : 2 ≤ t) (htl : t ≤ ell + 1)
    (hform : (delta + eps) * delta ≤ ⟪F, grOperator F⟫) :
    ∃ i, 1 ≤ i ∧ i < t ∧
      eps * delta / (2 * t) ≤ lambdaEig (Module.finrank F2 V) ell i * levelWeight Fc i := by
  classical
  have hd0 : (0 : ℝ) ≤ delta := le_trans (grNormSq_nonneg F) hnorm
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_two ht1
  set g : ℕ → ℝ := fun i =>
    lambdaEig (Module.finrank F2 V) ell i * levelWeight Fc i with hg
  -- Split the range `[1, ℓ]` at `t` and subtract the tail bound from equation (1).
  have hsplit : (∑ i ∈ Finset.Ico 1 t, g i) + ∑ i ∈ Finset.Ico t (ell + 1), g i
      = ∑ i ∈ Finset.Ico 1 (ell + 1), g i :=
    Finset.sum_Ico_consecutive g (by omega) htl
  have heq1 := equation1 hell hk hFc hdelta hform
  have htail := spectral_tail_le hell hk hFc heps hnorm ht
  have hlow : eps * delta / 2 ≤ ∑ i ∈ Finset.Ico 1 t, g i := by
    have : delta * eps ≤ (∑ i ∈ Finset.Ico 1 t, g i) + eps * delta / 2 := by
      calc delta * eps ≤ ∑ i ∈ Finset.Ico 1 (ell + 1), g i := heq1
        _ = (∑ i ∈ Finset.Ico 1 t, g i) + ∑ i ∈ Finset.Ico t (ell + 1), g i := hsplit.symm
        _ ≤ (∑ i ∈ Finset.Ico 1 t, g i) + eps * delta / 2 := by linarith
    nlinarith [this]
  -- Pigeonhole over the `t - 1` summands.
  have hcard : ((Finset.Ico 1 t).card : ℝ) = (t : ℝ) - 1 := by
    rw [Nat.card_Ico]
    push_cast [Nat.cast_sub (by omega : 1 ≤ t)]
    ring
  have hconst : ∑ _i ∈ Finset.Ico 1 t, eps * delta / (2 * (t : ℝ))
      ≤ ∑ i ∈ Finset.Ico 1 t, g i := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
    have hnn : (0 : ℝ) ≤ eps * delta / (2 * (t : ℝ)) := by positivity
    have hed : (0 : ℝ) ≤ eps * delta / 2 := by
      have := mul_nonneg heps.le hd0; linarith
    have hstep : ((t : ℝ) - 1) * (eps * delta / (2 * (t : ℝ))) ≤ eps * delta / 2 := by
      have key : ((t : ℝ) - 1) * (eps * delta / (2 * (t : ℝ)))
          = eps * delta / 2 * (((t : ℝ) - 1) / (t : ℝ)) := by
        field_simp
      have h1 : ((t : ℝ) - 1) / (t : ℝ) ≤ 1 := by
        rw [div_le_one htpos]; linarith
      rw [key]
      nlinarith [mul_nonneg hed (by linarith : (0 : ℝ) ≤ 1 - ((t : ℝ) - 1) / (t : ℝ))]
    linarith
  obtain ⟨i, hi, hile⟩ :=
    Finset.exists_le_of_sum_le (Finset.nonempty_Ico.mpr (by omega)) hconst
  rw [Finset.mem_Ico] at hi
  exact ⟨i, hi.1, hi.2, hile⟩

/-! ## §3.1 run forwards: from level caps to an expansion bound

The reduction of §3.1 is stated in the contrapositive: from poor expansion to a
heavy low level.  Theorems 1.8 and 1.9 need it the other way round: capping the low levels
caps the adjacency form, hence bounds the expansion from below.  That is what this section
does, exactly (no `o(1)`), for the two cases the paper needs.
-/

omit [DecidableEq V] in
/-- Parseval in the `W^{=i}` notation of Definition 3.2. -/
theorem sum_levelWeight (F : GrVertex ell V → ℝ) (Fc : ℕ → GrVertex ell V → ℝ)
    (hFc : IsLevelFamily ell F Fc) :
    ∑ i ∈ Finset.range (ell + 1), levelWeight Fc i = grNormSq F :=
  (parseval F Fc hFc.1 hFc.2).symm

omit [DecidableEq V] in
/-- Split `∑_{i ≤ ℓ}` into the first `t` levels and the tail, for `t ≤ ℓ + 1`. -/
theorem sum_range_split (g : ℕ → ℝ) {t : ℕ} (ht : t ≤ ell + 1) :
    ∑ i ∈ Finset.range (ell + 1), g i
      = ∑ i ∈ Finset.range t, g i + ∑ i ∈ Finset.Ico t (ell + 1), g i := by
  rw [Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive g (Nat.zero_le t) ht, ← Finset.range_eq_Ico]

omit [DecidableEq V] in
/-- **The §3.1 bound, level-one form.**  With `λ_1 ≤ 1/2` and `λ_i ≤ 1/4` for `i ≥ 2`
(Fact 2.14), Parseval turns a cap on `W^{=1}` into a cap on the adjacency form:

`⟨F, A F⟩ ≤ (3/4)δ² + (1/4)W^{=1} + (1/4)δ`  when `μ(F) = ‖F‖₂² = δ`. -/
theorem adjacencyForm_le_levelOne (hell : 2 ≤ ell)
    (hk : 7 * ell ^ 2 + 1 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {delta : ℝ} (hdelta : grMu F = delta) (hnorm : grNormSq F = delta) :
    ⟪F, grOperator F⟫
      ≤ (3 / 4) * delta ^ 2 + (1 / 4) * levelWeight Fc 1 + (1 / 4) * delta := by
  classical
  have hkl : 2 * ell ≤ Module.finrank F2 V := by nlinarith
  set g : ℕ → ℝ := fun i =>
    lambdaEig (Module.finrank F2 V) ell i * levelWeight Fc i with hg
  have hsplit := sum_range_split (ell := ell) g (by omega : 2 ≤ ell + 1)
  have hW : ∑ i ∈ Finset.range (ell + 1), levelWeight Fc i = delta := by
    rw [sum_levelWeight F Fc hFc, hnorm]
  have hWsplit := sum_range_split (ell := ell) (levelWeight Fc) (by omega : 2 ≤ ell + 1)
  -- The first two levels.
  have hrange2 : ∀ h : ℕ → ℝ, ∑ i ∈ Finset.range 2, h i = h 0 + h 1 := by
    intro h; simp [Finset.sum_range_succ]
  have hzero : g 0 = delta ^ 2 := by
    rw [hg]
    simp only
    rw [lambdaEig_zero (by omega), levelWeight_zero hFc, hdelta, one_mul]
  have hone : g 1 ≤ (1 / 2) * levelWeight Fc 1 := by
    refine mul_le_mul_of_nonneg_right ?_ (levelWeight_nonneg Fc 1)
    have := lambdaEig_le_of_le (k := Module.finrank F2 V) (ell := ell) (i := 1) (t := 1)
      le_rfl (by omega) hkl hell
    simpa using this
  -- The tail, level `≥ 2`.
  have htail : ∑ i ∈ Finset.Ico 2 (ell + 1), g i
      ≤ (1 / 4) * ∑ i ∈ Finset.Ico 2 (ell + 1), levelWeight Fc i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro i hi
    rw [Finset.mem_Ico] at hi
    refine mul_le_mul_of_nonneg_right ?_ (levelWeight_nonneg Fc i)
    have := lambdaEig_le_of_le (k := Module.finrank F2 V) (ell := ell) (i := i) (t := 2)
      hi.1 (by omega) hkl hell
    norm_num at this
    linarith
  rw [adjacencyForm_eq_sum_lambda (by omega) hk hFc, hsplit, hrange2 g, hzero]
  rw [hrange2 (levelWeight Fc)] at hWsplit
  have hW0 : levelWeight Fc 0 = delta ^ 2 := levelWeight_zero hFc ▸ by rw [hdelta]
  linarith [htail, hone, hW, hWsplit, hW0]

omit [DecidableEq V] in
/-- **The §3.1 bound, level-zero form.**  With only `λ_0 = 1` and `λ_i ≤ 1/2` for `i ≥ 1`:

`⟨F, A F⟩ ≤ (1/2)δ² + (1/2)δ`.

This is the crudest of the three and the one Fact D.1 uses: it needs no
information about the individual level weights at all. -/
theorem adjacencyForm_le_levelZero (hell : 2 ≤ ell)
    (hk : 7 * ell ^ 2 + 1 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {delta : ℝ} (hdelta : grMu F = delta) (hnorm : grNormSq F = delta) :
    ⟪F, grOperator F⟫ ≤ (1 / 2) * delta ^ 2 + (1 / 2) * delta := by
  classical
  have hkl : 2 * ell ≤ Module.finrank F2 V := by nlinarith
  set g : ℕ → ℝ := fun i =>
    lambdaEig (Module.finrank F2 V) ell i * levelWeight Fc i with hg
  have hsplit := sum_range_split (ell := ell) g (by omega : 1 ≤ ell + 1)
  have hW : ∑ i ∈ Finset.range (ell + 1), levelWeight Fc i = delta := by
    rw [sum_levelWeight F Fc hFc, hnorm]
  have hWsplit := sum_range_split (ell := ell) (levelWeight Fc) (by omega : 1 ≤ ell + 1)
  have hrange1 : ∀ h : ℕ → ℝ, ∑ i ∈ Finset.range 1, h i = h 0 := by
    intro h; simp
  have hzero : g 0 = delta ^ 2 := by
    rw [hg]
    simp only
    rw [lambdaEig_zero (by omega), levelWeight_zero hFc, hdelta, one_mul]
  have htail : ∑ i ∈ Finset.Ico 1 (ell + 1), g i
      ≤ (1 / 2) * ∑ i ∈ Finset.Ico 1 (ell + 1), levelWeight Fc i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro i hi
    rw [Finset.mem_Ico] at hi
    refine mul_le_mul_of_nonneg_right ?_ (levelWeight_nonneg Fc i)
    have := lambdaEig_le_of_le (k := Module.finrank F2 V) (ell := ell) (i := i) (t := 1)
      hi.1 (by omega) hkl hell
    simpa using this
  rw [adjacencyForm_eq_sum_lambda (by omega) hk hFc, hsplit, hrange1 g, hzero]
  rw [hrange1 (levelWeight Fc)] at hWsplit
  have hW0 : levelWeight Fc 0 = delta ^ 2 := levelWeight_zero hFc ▸ by rw [hdelta]
  linarith [htail, hW, hWsplit, hW0]

omit [DecidableEq V] in
/-- **The §3.1 bound, level-two form.**  With `λ_1 ≤ 1/2`, `λ_2 ≤ 1/4` and `λ_i ≤ 1/8` for
`i ≥ 3`:

`⟨F, A F⟩ ≤ (7/8)δ² + (3/8)W^{=1} + (1/8)W^{=2} + (1/8)δ`. -/
theorem adjacencyForm_le_levelTwo (hell : 3 ≤ ell)
    (hk : 7 * ell ^ 2 + 1 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {delta : ℝ} (hdelta : grMu F = delta) (hnorm : grNormSq F = delta) :
    ⟪F, grOperator F⟫
      ≤ (7 / 8) * delta ^ 2 + (3 / 8) * levelWeight Fc 1 + (1 / 8) * levelWeight Fc 2
        + (1 / 8) * delta := by
  classical
  have hell2 : 2 ≤ ell := by omega
  have hkl : 2 * ell ≤ Module.finrank F2 V := by nlinarith
  set g : ℕ → ℝ := fun i =>
    lambdaEig (Module.finrank F2 V) ell i * levelWeight Fc i with hg
  have hsplit := sum_range_split (ell := ell) g (by omega : 3 ≤ ell + 1)
  have hW : ∑ i ∈ Finset.range (ell + 1), levelWeight Fc i = delta := by
    rw [sum_levelWeight F Fc hFc, hnorm]
  have hWsplit := sum_range_split (ell := ell) (levelWeight Fc) (by omega : 3 ≤ ell + 1)
  have hrange3 : ∀ h : ℕ → ℝ, ∑ i ∈ Finset.range 3, h i = h 0 + h 1 + h 2 := by
    intro h; simp [Finset.sum_range_succ]
  have hzero : g 0 = delta ^ 2 := by
    rw [hg]
    simp only
    rw [lambdaEig_zero (by omega), levelWeight_zero hFc, hdelta, one_mul]
  have hone : g 1 ≤ (1 / 2) * levelWeight Fc 1 := by
    refine mul_le_mul_of_nonneg_right ?_ (levelWeight_nonneg Fc 1)
    have := lambdaEig_le_of_le (k := Module.finrank F2 V) (ell := ell) (i := 1) (t := 1)
      le_rfl (by omega) hkl hell2
    simpa using this
  have htwo : g 2 ≤ (1 / 4) * levelWeight Fc 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (levelWeight_nonneg Fc 2)
    have := lambdaEig_le_of_le (k := Module.finrank F2 V) (ell := ell) (i := 2) (t := 2)
      le_rfl (by omega) hkl hell2
    norm_num at this
    linarith
  have htail : ∑ i ∈ Finset.Ico 3 (ell + 1), g i
      ≤ (1 / 8) * ∑ i ∈ Finset.Ico 3 (ell + 1), levelWeight Fc i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro i hi
    rw [Finset.mem_Ico] at hi
    refine mul_le_mul_of_nonneg_right ?_ (levelWeight_nonneg Fc i)
    have := lambdaEig_le_of_le (k := Module.finrank F2 V) (ell := ell) (i := i) (t := 3)
      hi.1 (by omega) hkl hell2
    norm_num at this
    linarith
  rw [adjacencyForm_eq_sum_lambda (by omega) hk hFc, hsplit, hrange3 g, hzero]
  rw [hrange3 (levelWeight Fc)] at hWsplit
  have hW0 : levelWeight Fc 0 = delta ^ 2 := levelWeight_zero hFc ▸ by rw [hdelta]
  linarith [htail, hone, htwo, hW, hWsplit, hW0,
    levelWeight_nonneg Fc 1, levelWeight_nonneg Fc 2]

/-! ### From the adjacency form to the expansion -/

/-- **Expansion bound behind Theorem 1.8.**  A set whose level-one weight is at most `w₁` has
expansion at least `3/4 - (3/4)δ - (1/4)(w₁/δ)`.

The `(3/4)δ` loss is intrinsic: `Φ(S) ≤ 1 - δ` always. -/
theorem expansion_ge_of_levelOne_cap {m : ℕ} (hell : 2 ≤ ell)
    (hk : Module.finrank F2 V = ell + m) (hm : 0 < m)
    (hspec : 7 * ell ^ 2 + 1 ≤ Module.finrank F2 V)
    {S : Finset (GrVertex ell V)} (hS : S.Nonempty)
    {delta : ℝ} (hd : grDensity S = delta)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell (grIndicator S) Fc)
    {w1 : ℝ} (hw1 : levelWeight Fc 1 ≤ w1) :
    3 / 4 - (3 / 4) * delta - (1 / 4) * (w1 / delta) ≤ grExpansion m S := by
  have hN : (0 : ℝ) < (Fintype.card (GrVertex ell V) : ℝ) := by
    exact_mod_cast card_grVertex_pos (V := V) (by omega : ell ≤ Module.finrank F2 V)
  have hcard : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hS
  have hdpos : 0 < delta := by
    rw [← hd]
    unfold grDensity
    positivity
  have hmu : grMu (grIndicator S) = delta := by rw [grMu_grIndicator, hd]
  have hnorm : grNormSq (grIndicator S) = delta := by rw [grNormSq_grIndicator, hd]
  have hform := adjacencyForm_le_levelOne hell hspec hFc hmu hnorm
  have hwd : w1 / delta * delta = w1 := div_mul_cancel₀ _ hdpos.ne'
  have hXdiv : ⟪grIndicator S, grOperator (grIndicator S)⟫ / delta
      ≤ 1 / 4 + (3 / 4) * delta + (1 / 4) * (w1 / delta) := by
    rw [div_le_iff₀ hdpos]
    nlinarith [hform, hw1, hwd, hdpos]
  rw [grExpansion_eq_one_sub_adjacencyForm hk hm (by omega) hS, hd]
  linarith [hXdiv]

/-- **Expansion bound behind Theorem 1.9.**  A set whose level-one and level-two weights are at
most `w₁` and `w₂` has expansion at least `7/8 - (7/8)δ - (3/8)(w₁/δ) - (1/8)(w₂/δ)`. -/
theorem expansion_ge_of_levelTwo_cap {m : ℕ} (hell : 3 ≤ ell)
    (hk : Module.finrank F2 V = ell + m) (hm : 0 < m)
    (hspec : 7 * ell ^ 2 + 1 ≤ Module.finrank F2 V)
    {S : Finset (GrVertex ell V)} (hS : S.Nonempty)
    {delta : ℝ} (hd : grDensity S = delta)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell (grIndicator S) Fc)
    {w1 w2 : ℝ} (hw1 : levelWeight Fc 1 ≤ w1) (hw2 : levelWeight Fc 2 ≤ w2) :
    7 / 8 - (7 / 8) * delta - (3 / 8) * (w1 / delta) - (1 / 8) * (w2 / delta)
      ≤ grExpansion m S := by
  have hN : (0 : ℝ) < (Fintype.card (GrVertex ell V) : ℝ) := by
    exact_mod_cast card_grVertex_pos (V := V) (by omega : ell ≤ Module.finrank F2 V)
  have hcard : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hS
  have hdpos : 0 < delta := by
    rw [← hd]
    unfold grDensity
    positivity
  have hmu : grMu (grIndicator S) = delta := by rw [grMu_grIndicator, hd]
  have hnorm : grNormSq (grIndicator S) = delta := by rw [grNormSq_grIndicator, hd]
  have hform := adjacencyForm_le_levelTwo hell hspec hFc hmu hnorm
  have hwd1 : w1 / delta * delta = w1 := div_mul_cancel₀ _ hdpos.ne'
  have hwd2 : w2 / delta * delta = w2 := div_mul_cancel₀ _ hdpos.ne'
  have hXdiv : ⟪grIndicator S, grOperator (grIndicator S)⟫ / delta
      ≤ 1 / 8 + (7 / 8) * delta + (3 / 8) * (w1 / delta) + (1 / 8) * (w2 / delta) := by
    rw [div_le_iff₀ hdpos]
    nlinarith [hform, hw1, hw2, hwd1, hwd2, hdpos]
  rw [grExpansion_eq_one_sub_adjacencyForm hk hm (by omega) hS, hd]
  linarith [hXdiv]

end Weights

end Grassmann.NonExpanding
