import Games.MRY.FullRepetition
import Games.MRY.SourceProfile

/-!
# The Moshkovitz–Ramnarayan–Yuen size profile of ordinary full repetition

In Moshkovitz–Ramnarayan–Yuen (MRY) the size profile of a repetition scheme is indexed by the
number `m` of base edges (`Games.EdgeGame.mrySourceProfileSizeBlowup`).  For the ordinary `k`-fold
product scheme it is exactly `m^(k - 1)`: the repeated game has `m^k` edges over a base game with
`m` edges.  This file proves that formula and restates the no-go theorem for full parallel
repetition of an arbitrary finite regular base game, so the canonical `Fin (n + 1)` presentation
of `Games.MRY.NoGo` does not appear in the statements.
-/

namespace Games.MRY

noncomputable section

section
open Probability Games.EdgeGame

universe uA

/-- The paper's choice of the rectangle parameter, `δ = (16 Φ (log₂ Φ)²)⁻¹`, as a function of the
size blowup `Φ`. -/
def _root_.Games.EdgeGame.mrySourceDelta (Φ : ℝ) : ℝ :=
  (16 * Φ * (log2 Φ) ^ 2)⁻¹

/-- For `Φ ≥ 512`, the parameter `mrySourceDelta Φ` lies in `(0, 1]`. -/
theorem _root_.Games.EdgeGame.mrySourceDelta_pos_le_one_of_large_profile
    {Φ : ℝ} (hΦ : (512 : ℝ) ≤ Φ) :
    0 < mrySourceDelta Φ ∧ mrySourceDelta Φ ≤ (1 : ℝ) := by
  dsimp [mrySourceDelta]
  have hΦpos : 0 < Φ := lt_of_lt_of_le (by norm_num) hΦ
  have hlog2pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hΦ2 : (2 : ℝ) ≤ Φ := by linarith
  have hlogmono : Real.log (2 : ℝ) ≤ Real.log Φ :=
    Real.log_le_log (by norm_num) hΦ2
  have hlogΦ : (1 : ℝ) ≤ log2 Φ := by
    unfold log2
    have hlog2ne : Real.log (2 : ℝ) ≠ 0 := ne_of_gt hlog2pos
    field_simp [hlog2ne]
    exact hlogmono
  have hsquare : (1 : ℝ) ^ 2 ≤ (log2 Φ) ^ 2 := by
    nlinarith [sq_nonneg (log2 Φ - 1)]
  have hprod : (1 : ℝ) ≤ Φ * (log2 Φ) ^ 2 := by
    calc
      (1 : ℝ) = 1 * (1 : ℝ) ^ 2 := by norm_num
      _ ≤ Φ * (1 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ Φ * (log2 Φ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsquare hΦpos.le
  have hden : (1 : ℝ) ≤ 16 * Φ * (log2 Φ) ^ 2 := by
    have hscaled := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 16)
    nlinarith
  exact ⟨inv_pos.mpr (by positivity), inv_le_one_of_one_le₀ hden⟩

/-- The size profile of ordinary `k`-fold repetition (`k ≥ 1`) at `m > 0` base edges is exactly
`m^(k - 1)`. -/
theorem _root_.Games.EdgeGame.mryFullSourceProfileSizeBlowup_eq
    (Alphabet : Type uA) (k m : ℕ) (hk : 1 ≤ k) (hm : 0 < m)
    [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet] :
    mrySourceProfileSizeBlowup
        (fullParallelMRYFiniteRepeatedEdgeProfile Alphabet k) m =
      (m : ℝ) ^ (k - 1) := by
  rw [mrySourceProfileSizeBlowup]
  rw [fullParallelMRYFiniteProfileSizeBlowup_eq Alphabet k (m - 1)]
  have hmcast : ((m : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hm)
  have hm_sub : (m - 1) + 1 = m := by omega
  rw [hm_sub]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  simp only [Nat.succ_sub_one, pow_succ]
  field_simp

/-- For `k ≥ 2` and `m ≥ 512` base edges, the size profile of `k`-fold full repetition is at
least `512`. -/
theorem _root_.Games.EdgeGame.mryFullSourceProfileSizeBlowup_ge_512_of_large_base
    (Alphabet : Type uA) (k m : ℕ) (hk2 : 2 ≤ k) (hm : 512 ≤ m)
    [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet] :
    (512 : ℝ) ≤
      mrySourceProfileSizeBlowup
        (fullParallelMRYFiniteRepeatedEdgeProfile Alphabet k) m := by
  have hk1 : 1 ≤ k := by omega
  have hmpos : 0 < m := by omega
  rw [mryFullSourceProfileSizeBlowup_eq Alphabet k m hk1 hmpos]
  let N : ℝ := (m : ℝ)
  have hN512 : (512 : ℝ) ≤ N := by
    dsimp [N]
    exact_mod_cast hm
  have hN1 : (1 : ℝ) ≤ N := by
    dsimp [N]
    exact_mod_cast (Nat.le_trans (by norm_num) hm)
  have hexp : 1 ≤ k - 1 := by omega
  have hpow : N ^ 1 ≤ N ^ (k - 1) := pow_le_pow_right₀ hN1 hexp
  change (512 : ℝ) ≤ N ^ (k - 1)
  exact hN512.trans (by simpa using hpow)

set_option maxHeartbeats 5000000 in
/-- The MRY no-go theorem for `k`-fold full parallel repetition.  Let `G` be a uniform `d`-biregular
edge game with parallel-edge fraction at most `ε`, satisfying `G.HasMixing δ ε d` and
`G.IsFortified δ ε`, of value at most `1 - 20ε`, with `0 < ε < 1/23` and `δ > 0`.  If `Φ = |E|^(k - 1) ≥ 512` and
`δ ≤ (16 Φ (log₂ Φ)²)⁻¹`, then for every `γ` with `γ m ≤ val(G)` for all `m`, the full
repetition of `G` is not a `(γ, ε)`-robust embedding. -/
theorem _root_.Games.EdgeGame.mry_no_robust_embedding_of_full_parallel_repetition_source
    {Alphabet : Type uA} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    {X Y E : Type}
    [Fintype X] [Fintype Y] [Fintype E] [Nonempty E]
    {k : ℕ} (G : EdgeGame X Y Alphabet Alphabet E)
    {δ ε : ℝ} {d : ℕ}
    (hk : 1 ≤ k) (hd : 0 < d)
    (huniform : G.q = FDist.uniform E)
    (hregular : G.IsBiregular d)
    (hparallel : G.parallelEdgeFraction ≤ ε)
    (hmixing : G.HasMixing δ ε d)
    (hvalue : G.value ≤ 1 - 20 * ε)
    (hfortified : G.IsFortified δ ε)
    (hε : 0 < ε ∧ ε < 1 / 23)
    (hδ : 0 < δ)
    (hΦlarge : (512 : ℝ) ≤ (Fintype.card E : ℝ) ^ (k - 1))
    (hδbound : δ ≤
      (16 * ((Fintype.card E : ℝ) ^ (k - 1)) *
        (log2 ((Fintype.card E : ℝ) ^ (k - 1))) ^ 2)⁻¹) :
    let scheme := fullParallelMRYRepeatedEdgeScheme
      (X := Fin 1) (Y := Fin 1) (A := Alphabet) (B := Alphabet) (E := Fin 1) k
    letI := scheme.carrierFintype G
    letI := scheme.carrierNonempty G
    ∀ γ : ℕ → ℝ,
      (∀ m, γ m ≤ G.value) →
      ¬ IsRobustEmbedding (scheme.repeated G) γ ε := by
  let scheme := fullParallelMRYRepeatedEdgeScheme
    (X := Fin 1) (Y := Fin 1) (A := Alphabet) (B := Alphabet) (E := Fin 1) k
  let := scheme.carrierFintype G
  let := scheme.carrierNonempty G
  have hprofile :
      mrySourceProfileSizeBlowup
        (mryFiniteRepeatedEdgeProfileOfScheme scheme) (Fintype.card E) =
        (Fintype.card E : ℝ) ^ (k - 1) := by
    change mrySourceProfileSizeBlowup
      (fullParallelMRYFiniteRepeatedEdgeProfile Alphabet k) (Fintype.card E) =
      (Fintype.card E : ℝ) ^ (k - 1)
    exact mryFullSourceProfileSizeBlowup_eq Alphabet k
      (Fintype.card E) hk Fintype.card_pos
  have hΦlarge' :
      (512 : ℝ) ≤
        mrySourceProfileSizeBlowup
          (mryFiniteRepeatedEdgeProfileOfScheme scheme) (Fintype.card E) := by
    rw [hprofile]
    exact hΦlarge
  have hδbound' : δ ≤
      (16 * mrySourceProfileSizeBlowup
        (mryFiniteRepeatedEdgeProfileOfScheme scheme) (Fintype.card E) *
        (log2 (mrySourceProfileSizeBlowup
          (mryFiniteRepeatedEdgeProfileOfScheme scheme) (Fintype.card E))) ^ 2)⁻¹ := by
    rw [hprofile]
    exact hδbound
  have hkpos : 0 < k := lt_of_lt_of_le (by norm_num) hk
  exact mry_no_robust_embedding_of_scheme_of_biregular
    scheme G hkpos hd huniform hregular hparallel hmixing hvalue hfortified
    hε hδ hΦlarge' hδbound'

set_option maxHeartbeats 5000000 in
/-- `mry_no_robust_embedding_of_full_parallel_repetition_source` with the paper's choice
`δ = (16 Φ (log₂ Φ)²)⁻¹`, `Φ = |E|^(k - 1)`; positivity of `δ` follows from `Φ ≥ 512`. -/
theorem _root_.Games.EdgeGame.mry_no_robust_embedding_of_full_parallel_repetition_source_of_paper_delta
    {Alphabet : Type uA} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    {X Y E : Type}
    [Fintype X] [Fintype Y] [Fintype E] [Nonempty E]
    {k : ℕ} (G : EdgeGame X Y Alphabet Alphabet E)
    {ε : ℝ} {d : ℕ}
    (hk : 1 ≤ k) (hd : 0 < d)
    (huniform : G.q = FDist.uniform E)
    (hregular : G.IsBiregular d)
    (hparallel : G.parallelEdgeFraction ≤ ε)
    (hmixing :
      G.HasMixing
        (mrySourceDelta ((Fintype.card E : ℝ) ^ (k - 1))) ε d)
    (hvalue : G.value ≤ 1 - 20 * ε)
    (hfortified :
      G.IsFortified
        (mrySourceDelta ((Fintype.card E : ℝ) ^ (k - 1))) ε)
    (hε : 0 < ε ∧ ε < 1 / 23)
    (hΦlarge : (512 : ℝ) ≤ (Fintype.card E : ℝ) ^ (k - 1)) :
    let scheme := fullParallelMRYRepeatedEdgeScheme
      (X := Fin 1) (Y := Fin 1) (A := Alphabet) (B := Alphabet) (E := Fin 1) k
    letI := scheme.carrierFintype G
    letI := scheme.carrierNonempty G
    ∀ γ : ℕ → ℝ,
      (∀ m, γ m ≤ G.value) →
      ¬ IsRobustEmbedding (scheme.repeated G) γ ε := by
  have hδfacts := mrySourceDelta_pos_le_one_of_large_profile hΦlarge
  have hδbound :
      mrySourceDelta ((Fintype.card E : ℝ) ^ (k - 1)) ≤
        (16 * ((Fintype.card E : ℝ) ^ (k - 1)) *
          (log2 ((Fintype.card E : ℝ) ^ (k - 1))) ^ 2)⁻¹ := by
    rfl
  exact mry_no_robust_embedding_of_full_parallel_repetition_source
    G hk hd huniform hregular hparallel hmixing hvalue hfortified hε
    hδfacts.1 hΦlarge hδbound

set_option maxHeartbeats 5000000 in
/-- `mry_no_robust_embedding_of_full_parallel_repetition_source` with the hypothesis `Φ ≥ 512`
replaced by `k ≥ 2` and `|E| ≥ 512`. -/
theorem _root_.Games.EdgeGame.mry_no_robust_embedding_of_full_parallel_repetition_source_of_large_base
    {Alphabet : Type uA} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    {X Y E : Type}
    [Fintype X] [Fintype Y] [Fintype E] [Nonempty E]
    {k : ℕ} (G : EdgeGame X Y Alphabet Alphabet E)
    {δ ε : ℝ} {d : ℕ}
    (hk2 : 2 ≤ k) (hd : 0 < d)
    (huniform : G.q = FDist.uniform E)
    (hregular : G.IsBiregular d)
    (hparallel : G.parallelEdgeFraction ≤ ε)
    (hmixing : G.HasMixing δ ε d)
    (hvalue : G.value ≤ 1 - 20 * ε)
    (hfortified : G.IsFortified δ ε)
    (hε : 0 < ε ∧ ε < 1 / 23)
    (hδ : 0 < δ)
    (hElarge : 512 ≤ Fintype.card E)
    (hδbound : δ ≤
      (16 * ((Fintype.card E : ℝ) ^ (k - 1)) *
        (log2 ((Fintype.card E : ℝ) ^ (k - 1))) ^ 2)⁻¹) :
    let scheme := fullParallelMRYRepeatedEdgeScheme
      (X := Fin 1) (Y := Fin 1) (A := Alphabet) (B := Alphabet) (E := Fin 1) k
    letI := scheme.carrierFintype G
    letI := scheme.carrierNonempty G
    ∀ γ : ℕ → ℝ,
      (∀ m, γ m ≤ G.value) →
      ¬ IsRobustEmbedding (scheme.repeated G) γ ε := by
  have hk1 : 1 ≤ k := by omega
  have hΦsource :
      (512 : ℝ) ≤
        mrySourceProfileSizeBlowup
          (fullParallelMRYFiniteRepeatedEdgeProfile Alphabet k) (Fintype.card E) := by
    exact mryFullSourceProfileSizeBlowup_ge_512_of_large_base Alphabet k
      (Fintype.card E) hk2 hElarge
  have hΦlarge : (512 : ℝ) ≤ (Fintype.card E : ℝ) ^ (k - 1) := by
    rw [mryFullSourceProfileSizeBlowup_eq Alphabet k (Fintype.card E) hk1
      Fintype.card_pos] at hΦsource
    exact hΦsource
  simpa using
    (mry_no_robust_embedding_of_full_parallel_repetition_source
      G hk1 hd huniform hregular hparallel hmixing hvalue hfortified hε hδ
      hΦlarge hδbound)

end

end

end Games.MRY
