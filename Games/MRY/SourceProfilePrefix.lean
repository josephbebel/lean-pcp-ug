import Games.MRY.SourceProfile
import Games.MRY.PrefixRepetition

/-!
# The MRY no-go theorem for the correlated prefix scheme

The correlated prefix repetition scheme of `Games.MRY.PrefixRepetition` has size profile exactly
`m ^ (k - 2)` on a base game with `m` edges. This file computes that profile and specializes the
Moshkovitz–Ramnarayan–Yuen (MRY) no-go theorem for arbitrary regular base games to this scheme,
both with the finite premise `512 ≤ Φ` and in the regime `k ≥ 3`, `512 ≤ m` where that premise
holds automatically.
-/

namespace Games.MRY

noncomputable section

section
open Games.EdgeGame Probability

universe uA

/-- The source-indexed profile of the prefix scheme on `m > 0` base edges is exactly
`m ^ (k - 2)`. -/
theorem _root_.Games.EdgeGame.mryPrefixSourceProfileSizeBlowup_eq
    (Alphabet : Type uA) (k m : ℕ) (hk : 2 ≤ k) (hm : 0 < m)
    [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet] :
    mrySourceProfileSizeBlowup
        (mryPrefixFiniteRepeatedEdgeProfile Alphabet k hk) m =
      (m : ℝ) ^ (k - 2) := by
  rw [mrySourceProfileSizeBlowup]
  rw [mryPrefixFiniteProfileSizeBlowup_eq Alphabet k (m - 1) hk]
  simp [Nat.sub_add_cancel hm]

/-- For `k ≥ 3` and at least `512` base edges, the prefix scheme's profile is at least `512`, the
large-profile premise of the finite MRY selector. -/
theorem _root_.Games.EdgeGame.mryPrefixSourceProfileSizeBlowup_ge_512_of_large_base
    (Alphabet : Type uA) (k m : ℕ) (hk3 : 3 ≤ k) (hm : 512 ≤ m)
    [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet] :
    (512 : ℝ) ≤
      mrySourceProfileSizeBlowup
        (mryPrefixFiniteRepeatedEdgeProfile Alphabet k (by omega)) m := by
  have hk2 : 2 ≤ k := by omega
  have hmpos : 0 < m := by omega
  rw [mryPrefixSourceProfileSizeBlowup_eq Alphabet k m hk2 hmpos]
  let N : ℝ := (m : ℝ)
  have hN512 : (512 : ℝ) ≤ N := by
    dsimp [N]
    exact_mod_cast hm
  have hN1 : (1 : ℝ) ≤ N := by
    dsimp [N]
    exact_mod_cast (Nat.le_trans (by norm_num) hm)
  have hexp : 1 ≤ k - 2 := by omega
  have hpow : N ^ 1 ≤ N ^ (k - 2) := pow_le_pow_right₀ hN1 hexp
  change (512 : ℝ) ≤ N ^ (k - 2)
  exact hN512.trans (by simpa using hpow)

set_option maxHeartbeats 5000000 in
/-- The MRY no-go theorem for the correlated prefix scheme on an arbitrary regular finite base
game, with the profile written as `|E| ^ (k - 2)`: the repeated game is not a robust embedding for
any `γ` bounded by the value of `G`. -/
theorem _root_.Games.EdgeGame.mry_no_robust_embedding_of_mry_prefix_repetition_source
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
    (hΦlarge : (512 : ℝ) ≤ (Fintype.card E : ℝ) ^ (k - 2))
    (hδbound : δ ≤
      (16 * ((Fintype.card E : ℝ) ^ (k - 2)) *
        (log2 ((Fintype.card E : ℝ) ^ (k - 2))) ^ 2)⁻¹) :
    let scheme := mryPrefixRepeatedEdgeScheme
      (X := Fin 1) (Y := Fin 1) (A := Alphabet) (B := Alphabet) (E := Fin 1) k hk2
    letI := scheme.carrierFintype G
    letI := scheme.carrierNonempty G
    ∀ γ : ℕ → ℝ,
      (∀ m, γ m ≤ G.value) →
      ¬ IsRobustEmbedding (scheme.repeated G) γ ε := by
  let scheme := mryPrefixRepeatedEdgeScheme
    (X := Fin 1) (Y := Fin 1) (A := Alphabet) (B := Alphabet) (E := Fin 1) k hk2
  let := scheme.carrierFintype G
  let := scheme.carrierNonempty G
  have hprofile :
      mrySourceProfileSizeBlowup
        (mryFiniteRepeatedEdgeProfileOfScheme scheme) (Fintype.card E) =
        (Fintype.card E : ℝ) ^ (k - 2) := by
    change mrySourceProfileSizeBlowup
      (mryPrefixFiniteRepeatedEdgeProfile Alphabet k hk2) (Fintype.card E) =
      (Fintype.card E : ℝ) ^ (k - 2)
    exact mryPrefixSourceProfileSizeBlowup_eq Alphabet k
      (Fintype.card E) hk2 Fintype.card_pos
  have hΦlarge' : (512 : ℝ) ≤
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
  have hk : 0 < k := lt_of_lt_of_le (by norm_num) hk2
  exact mry_no_robust_embedding_of_scheme_of_biregular
    scheme G hk hd huniform hregular hparallel hmixing hvalue hfortified
    hε hδ hΦlarge' hδbound'

set_option maxHeartbeats 5000000 in
/-- The MRY no-go theorem for the correlated prefix scheme when `k ≥ 3` and the base game has at
least `512` edges. The exact profile `|E| ^ (k - 2)` then discharges the selector's `512 ≤ Φ`
premise. -/
theorem _root_.Games.EdgeGame.mry_no_robust_embedding_of_mry_prefix_repetition_source_of_large_base
    {Alphabet : Type uA} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    {X Y E : Type}
    [Fintype X] [Fintype Y] [Fintype E] [Nonempty E]
    {k : ℕ} (G : EdgeGame X Y Alphabet Alphabet E)
    {δ ε : ℝ} {d : ℕ}
    (hk3 : 3 ≤ k) (hd : 0 < d)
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
      (16 * ((Fintype.card E : ℝ) ^ (k - 2)) *
        (log2 ((Fintype.card E : ℝ) ^ (k - 2))) ^ 2)⁻¹) :
    let scheme := mryPrefixRepeatedEdgeScheme
      (X := Fin 1) (Y := Fin 1) (A := Alphabet) (B := Alphabet) (E := Fin 1) k (by omega)
    letI := scheme.carrierFintype G
    letI := scheme.carrierNonempty G
    ∀ γ : ℕ → ℝ,
      (∀ m, γ m ≤ G.value) →
      ¬ IsRobustEmbedding (scheme.repeated G) γ ε := by
  have hk2 : 2 ≤ k := by omega
  have hΦsource : (512 : ℝ) ≤
      mrySourceProfileSizeBlowup
        (mryPrefixFiniteRepeatedEdgeProfile Alphabet k hk2) (Fintype.card E) := by
    exact mryPrefixSourceProfileSizeBlowup_ge_512_of_large_base Alphabet k
      (Fintype.card E) hk3 hElarge
  have hΦlarge : (512 : ℝ) ≤
      (Fintype.card E : ℝ) ^ (k - 2) := by
    rw [mryPrefixSourceProfileSizeBlowup_eq Alphabet k (Fintype.card E) hk2
      Fintype.card_pos] at hΦsource
    exact hΦsource
  simpa using
    (mry_no_robust_embedding_of_mry_prefix_repetition_source
      G hk2 hd huniform hregular hparallel hmixing hvalue hfortified hε hδ hΦlarge
      hδbound)

end

end

end Games.MRY
