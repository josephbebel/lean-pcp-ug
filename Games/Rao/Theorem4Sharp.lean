import Games.Rao.Soundness.AllNSharp
import Games.Rao.Theorem4

/-!
# Rao's Theorem 4 with a sharper constant

`Games.Rao.Theorem4` proves Rao's Theorem 4 (a projection game of value at most `1 - ε` has
`n`-fold repeated value at most `(1 - ε / 2)^(α ε n)`) with exponent `⌊ε n / 1000000⌋`.  The
sharper `75β + ζ` form of Lemma 18 gives the denominator `100000` instead; this file states
Theorem 4 with that constant, for edge-sampled projection games, projection games, unique games and
edge-sampled unique games, both with the integral exponent `⌊α ε n⌋` and with the real exponent
`α ε n` of the paper (where `α` is halved).
-/

namespace Games.Rao

noncomputable section

/-- The constant `α = 1 / 100000` of the integral-exponent form of the sharper Theorem 4. -/
def raoTheorem4SharpAlpha : ℝ := (100000 : ℝ)⁻¹

/-- The constant `α = 1 / 200000` of the real-exponent form of the sharper Theorem 4. -/
def raoTheorem4SharpRealAlpha : ℝ := raoTheorem4SharpAlpha / 2

theorem raoTheorem4SharpAlpha_pos : 0 < raoTheorem4SharpAlpha := by
  norm_num [raoTheorem4SharpAlpha]

theorem raoTheorem4SharpRealAlpha_pos : 0 < raoTheorem4SharpRealAlpha := by
  unfold raoTheorem4SharpRealAlpha
  nlinarith [raoTheorem4SharpAlpha_pos]

theorem raoTheorem4SharpExponent_eq (ε : ℝ) (n : ℕ) :
    Nat.floor (raoTheorem4SharpAlpha * ε * (n : ℝ)) =
      Nat.floor ((ε * (n : ℝ)) / 100000) := by
  congr 1
  rw [raoTheorem4SharpAlpha]
  ring

theorem raoTheorem4SharpRealExponent_eq (ε : ℝ) (n : ℕ) :
    raoTheorem4SharpRealAlpha * ε * (n : ℝ) =
      (raoTheorem4SharpAlpha * ε * (n : ℝ)) / 2 := by
  rw [raoTheorem4SharpRealAlpha]
  ring

section

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- The sharper Theorem 4 for edge-sampled projection games, with integral exponent: if
`G.value ≤ 1 - ε` with `ε > 0`, then the `n`-fold repetition has value at most
`(1 - ε / 2)^⌊ε n / 100000⌋`. -/
theorem _root_.Games.EdgeProjectionGame.parallel_repetition_theorem4_sharp_explicit
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    {ε : ℝ} (n : ℕ)
    (hε0 : 0 < ε)
    (hval : G.value ≤ 1 - ε) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor (raoTheorem4SharpAlpha * ε * (n : ℝ)) := by
  have hε1 : ε ≤ 1 := by
    have hv0 := G.value_nonneg
    linarith
  rw [raoTheorem4SharpExponent_eq]
  exact G.parallel_repetition_all_n_from_block_slack n hε0 hε1 hval

/-- The sharper Theorem 4 for edge-sampled projection games, with the real exponent of the paper:
if `G.value ≤ 1 - ε` with `ε > 0`, then the `n`-fold repetition has value at most
`(1 - ε / 2)^(ε n / 200000)`. -/
theorem _root_.Games.EdgeProjectionGame.parallel_repetition_theorem4_sharp_real_exp
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    {ε : ℝ} (n : ℕ)
    (hε0 : 0 < ε)
    (hval : G.value ≤ 1 - ε) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ (raoTheorem4SharpRealAlpha * ε * (n : ℝ)) := by
  classical
  have hε1 : ε ≤ 1 := by
    have hv0 := G.value_nonneg
    linarith
  let b : ℝ := 1 - ε / 2
  let x : ℝ := raoTheorem4SharpAlpha * ε * (n : ℝ)
  have htarget :
      raoTheorem4SharpRealAlpha * ε * (n : ℝ) = x / 2 := by
    dsimp [x]
    exact raoTheorem4SharpRealExponent_eq ε n
  have hb0 : 0 ≤ b := by
    dsimp [b]
    nlinarith
  have hb1 : b ≤ 1 := by
    dsimp [b]
    nlinarith
  rw [htarget]
  by_cases hnzero : n = 0
  · subst hnzero
    have hone : x / 2 = 0 := by
      dsimp [x]
      ring
    rw [hone, Real.rpow_zero]
    exact (G.parallelRepeat 0).value_le_one
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hnzero
    have hx0 : 0 ≤ x := by
      dsimp [x]
      exact mul_nonneg (mul_nonneg (le_of_lt raoTheorem4SharpAlpha_pos) (le_of_lt hε0))
        (by positivity)
    by_cases hlarge : 1 ≤ x
    · have hfloor := G.parallel_repetition_theorem4_sharp_explicit n hε0 hval
      have hfloorR :
          (G.parallelRepeat n).value ≤ b ^ ((Nat.floor x : ℝ)) := by
        rw [Real.rpow_natCast]
        simpa [b, x] using hfloor
      have hhalf : x / 2 ≤ (Nat.floor x : ℝ) :=
        half_le_natFloor_of_one_le hlarge
      have hpow : b ^ ((Nat.floor x : ℝ)) ≤ b ^ (x / 2) :=
        Real.rpow_le_rpow_of_exponent_ge' hb0 hb1 (by nlinarith) hhalf
      exact le_trans hfloorR hpow
    · have hxlt : x < 1 := lt_of_not_ge hlarge
      have hy0 : 0 ≤ x / 2 := by nlinarith
      have hy1 : x / 2 ≤ 1 := by nlinarith
      have hpow : b ^ (1 : ℝ) ≤ b ^ (x / 2) :=
        Real.rpow_le_rpow_of_exponent_ge' hb0 hb1 hy0 hy1
      calc
        (G.parallelRepeat n).value ≤ G.value :=
          G.parallelRepeat_value_le_value_of_pos n hnpos
        _ ≤ 1 - ε := hval
        _ ≤ b := by
          dsimp [b]
          nlinarith
        _ = b ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        _ ≤ b ^ (x / 2) := hpow

end

section

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- The sharper Theorem 4 for projection games (`ProjectionGame`), with the integral exponent
`⌊ε n / 100000⌋`. -/
theorem _root_.Games.ProjectionGame.parallel_repetition_theorem4_sharp_explicit
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    {ε : ℝ} (n : ℕ)
    (hε0 : 0 < ε)
    (hval : G.value ≤ 1 - ε) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor (raoTheorem4SharpAlpha * ε * (n : ℝ)) := by
  have hε1 : ε ≤ 1 := by
    have hv0 := G.value_nonneg
    linarith
  rw [raoTheorem4SharpExponent_eq]
  exact G.parallel_repetition_all_n_from_edge_block_slack n hε0 hε1 hval

/-- The sharper Theorem 4 for projection games (`ProjectionGame`), with the real exponent
`ε n / 200000`. -/
theorem _root_.Games.ProjectionGame.parallel_repetition_theorem4_sharp_real_exp
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    {ε : ℝ} (n : ℕ)
    (hε0 : 0 < ε)
    (hval : G.value ≤ 1 - ε) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ (raoTheorem4SharpRealAlpha * ε * (n : ℝ)) := by
  simpa using
    EdgeProjectionGame.parallel_repetition_theorem4_sharp_real_exp
      (G := G.toEdge) n hε0 (by simpa using hval)

end

section

variable {X Y S : Type*}
variable [Fintype X] [Fintype Y] [Fintype S]

/-- The sharper Theorem 4 for unique games, with the integral exponent `⌊ε n / 100000⌋`. -/
theorem _root_.Games.UniqueGame.parallel_repetition_theorem4_sharp_explicit
    (G : UniqueGame X Y S) [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    {ε : ℝ} (n : ℕ)
    (hε0 : 0 < ε)
    (hval : G.value ≤ 1 - ε) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor (raoTheorem4SharpAlpha * ε * (n : ℝ)) := by
  have hε1 : ε ≤ 1 := by
    have hv0 : 0 ≤ G.value := by
      simpa [UniqueGame.value] using ProjectionGame.value_nonneg (G := G.toProjectionGame)
    linarith
  rw [raoTheorem4SharpExponent_eq]
  exact G.parallel_repetition_all_n_from_edge_block_slack n hε0 hε1 hval

/-- The sharper Theorem 4 for unique games, with the real exponent `ε n / 200000`. -/
theorem _root_.Games.UniqueGame.parallel_repetition_theorem4_sharp_real_exp
    (G : UniqueGame X Y S) [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    {ε : ℝ} (n : ℕ)
    (hε0 : 0 < ε)
    (hval : G.value ≤ 1 - ε) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ (raoTheorem4SharpRealAlpha * ε * (n : ℝ)) := by
  simpa [UniqueGame.value] using
    ProjectionGame.parallel_repetition_theorem4_sharp_real_exp
      (G := G.toProjectionGame) n hε0 (by simpa [UniqueGame.value] using hval)

end

section

variable {X Y S E : Type*}
variable [Fintype X] [Fintype Y] [Fintype S] [Fintype E]

/-- The sharper Theorem 4 for edge-sampled unique games, with the integral exponent
`⌊ε n / 100000⌋`. -/
theorem _root_.Games.EdgeUniqueGame.parallel_repetition_theorem4_sharp_explicit
    (G : EdgeUniqueGame X Y S E) [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S] [DecidableEq E]
    {ε : ℝ} (n : ℕ)
    (hε0 : 0 < ε)
    (hval : G.value ≤ 1 - ε) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor (raoTheorem4SharpAlpha * ε * (n : ℝ)) := by
  have hε1 : ε ≤ 1 := by
    have hv0 : 0 ≤ G.value := by
      simpa [EdgeUniqueGame.value] using
        EdgeProjectionGame.value_nonneg (G := G.toEdgeProjectionGame)
    linarith
  rw [raoTheorem4SharpExponent_eq]
  exact G.parallel_repetition_all_n_from_block_slack n hε0 hε1 hval

/-- The sharper Theorem 4 for edge-sampled unique games, with the real exponent `ε n / 200000`. -/
theorem _root_.Games.EdgeUniqueGame.parallel_repetition_theorem4_sharp_real_exp
    (G : EdgeUniqueGame X Y S E) [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S] [DecidableEq E]
    {ε : ℝ} (n : ℕ)
    (hε0 : 0 < ε)
    (hval : G.value ≤ 1 - ε) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ (raoTheorem4SharpRealAlpha * ε * (n : ℝ)) := by
  simpa [EdgeUniqueGame.value] using
    EdgeProjectionGame.parallel_repetition_theorem4_sharp_real_exp
      (G := G.toEdgeProjectionGame) n hε0 (by simpa [EdgeUniqueGame.value] using hval)

end

/-- Rao's Theorem 4 for edge-sampled projection games, integral-exponent form: there is a universal
`α > 0` such that value at most `1 - ε` implies `n`-fold value at most `(1 - ε / 2)^⌊α ε n⌋`. -/
theorem raoTheorem4Sharp_edgeProjection_floorExponent :
    ∃ α : ℝ, 0 < α ∧
      ∀ {X Y A B E : Type*}
        [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
        [Nonempty A] [Nonempty B]
        [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E],
        ∀ (G : EdgeProjectionGame X Y A B E) {ε : ℝ} (n : ℕ),
          0 < ε → G.value ≤ 1 - ε →
            (G.parallelRepeat n).value ≤ (1 - ε / 2) ^ Nat.floor (α * ε * (n : ℝ)) := by
  refine ⟨raoTheorem4SharpAlpha, raoTheorem4SharpAlpha_pos, ?_⟩
  intro X Y A B E _ _ _ _ _ _ _ _ _ _ _ _ G ε n hε0 hval
  exact G.parallel_repetition_theorem4_sharp_explicit n hε0 hval

/-- Rao's Theorem 4 for projection games, integral-exponent form: there is a universal `α > 0` such
that value at most `1 - ε` implies `n`-fold value at most `(1 - ε / 2)^⌊α ε n⌋`. -/
theorem raoTheorem4Sharp_projection_floorExponent :
    ∃ α : ℝ, 0 < α ∧
      ∀ {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
        [Nonempty A] [Nonempty B]
        [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B],
        ∀ (G : ProjectionGame X Y A B) {ε : ℝ} (n : ℕ),
          0 < ε → G.value ≤ 1 - ε →
            (G.parallelRepeat n).value ≤ (1 - ε / 2) ^ Nat.floor (α * ε * (n : ℝ)) := by
  refine ⟨raoTheorem4SharpAlpha, raoTheorem4SharpAlpha_pos, ?_⟩
  intro X Y A B _ _ _ _ _ _ _ _ _ _ G ε n hε0 hval
  exact G.parallel_repetition_theorem4_sharp_explicit n hε0 hval

/-- Rao's Theorem 4 for unique games, integral-exponent form: there is a universal `α > 0` such that
value at most `1 - ε` implies `n`-fold value at most `(1 - ε / 2)^⌊α ε n⌋`. -/
theorem raoTheorem4Sharp_unique_floorExponent :
    ∃ α : ℝ, 0 < α ∧
      ∀ {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
        [Nonempty S] [DecidableEq X] [DecidableEq Y] [DecidableEq S],
        ∀ (G : UniqueGame X Y S) {ε : ℝ} (n : ℕ),
          0 < ε → G.value ≤ 1 - ε →
            (G.parallelRepeat n).value ≤ (1 - ε / 2) ^ Nat.floor (α * ε * (n : ℝ)) := by
  refine ⟨raoTheorem4SharpAlpha, raoTheorem4SharpAlpha_pos, ?_⟩
  intro X Y S _ _ _ _ _ _ _ G ε n hε0 hval
  exact G.parallel_repetition_theorem4_sharp_explicit n hε0 hval

/-- Rao's Theorem 4 for edge-sampled projection games, as stated in the paper: there is a universal
`α > 0` such that value at most `1 - ε` implies `n`-fold value at most `(1 - ε / 2)^(α ε n)`. -/
theorem raoTheorem4Sharp_edgeProjection :
    ∃ α : ℝ, 0 < α ∧
      ∀ {X Y A B E : Type*}
        [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
        [Nonempty A] [Nonempty B]
        [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E],
        ∀ (G : EdgeProjectionGame X Y A B E) {ε : ℝ} (n : ℕ),
          0 < ε → G.value ≤ 1 - ε →
            (G.parallelRepeat n).value ≤ (1 - ε / 2) ^ (α * ε * (n : ℝ)) := by
  refine ⟨raoTheorem4SharpRealAlpha, raoTheorem4SharpRealAlpha_pos, ?_⟩
  intro X Y A B E _ _ _ _ _ _ _ _ _ _ _ _ G ε n hε0 hval
  exact G.parallel_repetition_theorem4_sharp_real_exp n hε0 hval

/-- Rao's Theorem 4 for projection games, as stated in the paper: there is a universal `α > 0` such
that value at most `1 - ε` implies `n`-fold value at most `(1 - ε / 2)^(α ε n)`. -/
theorem raoTheorem4Sharp_projection :
    ∃ α : ℝ, 0 < α ∧
      ∀ {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
        [Nonempty A] [Nonempty B]
        [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B],
        ∀ (G : ProjectionGame X Y A B) {ε : ℝ} (n : ℕ),
          0 < ε → G.value ≤ 1 - ε →
            (G.parallelRepeat n).value ≤ (1 - ε / 2) ^ (α * ε * (n : ℝ)) := by
  refine ⟨raoTheorem4SharpRealAlpha, raoTheorem4SharpRealAlpha_pos, ?_⟩
  intro X Y A B _ _ _ _ _ _ _ _ _ _ G ε n hε0 hval
  exact G.parallel_repetition_theorem4_sharp_real_exp n hε0 hval

/-- Rao's Theorem 4 for unique games, as stated in the paper: there is a universal `α > 0` such that
value at most `1 - ε` implies `n`-fold value at most `(1 - ε / 2)^(α ε n)`. -/
theorem raoTheorem4Sharp_unique :
    ∃ α : ℝ, 0 < α ∧
      ∀ {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
        [Nonempty S] [DecidableEq X] [DecidableEq Y] [DecidableEq S],
        ∀ (G : UniqueGame X Y S) {ε : ℝ} (n : ℕ),
          0 < ε → G.value ≤ 1 - ε →
            (G.parallelRepeat n).value ≤ (1 - ε / 2) ^ (α * ε * (n : ℝ)) := by
  refine ⟨raoTheorem4SharpRealAlpha, raoTheorem4SharpRealAlpha_pos, ?_⟩
  intro X Y S _ _ _ _ _ _ _ G ε n hε0 hval
  exact G.parallel_repetition_theorem4_sharp_real_exp n hε0 hval

end

end Games.Rao
