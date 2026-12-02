import Games.Projection.Edge.Monotonicity
import Games.Rao.Soundness.AllN
import Games.Rao.Edge.Paper.FixedEventProductLaw

/-!
# Rao's Theorem 4: parallel repetition for projection games

Rao's Theorem 4 states that there is a universal constant `α > 0` such that a projection game
with value at most `1 - ε` has `n`-fold repeated value at most `(1 - ε / 2)^(α ε n)`.

This file states it first with the integral exponent `⌊α ε n⌋`, `α = raoTheorem4Alpha = 10⁻⁶`
(from `Games.Rao.Soundness.AllN`), and then in the real-exponent form of the paper with
`α = raoTheorem4RealAlpha = α / 2`.  When `α ε n ≥ 1` the real form follows from
`⌊x⌋ ≥ x / 2`; when `α ε n < 1` it follows from `val(G^n) ≤ val(G)` for `n > 0`.  Each form is
given for edge-sampled projection games, projection games, unique games and edge-sampled unique
games, and as an existential statement over a universal `α`.
-/

namespace Games.Rao

noncomputable section

/-- The constant `α = 10⁻⁶` of Theorem 4 with integral exponent `⌊α ε n⌋`. -/
def raoTheorem4Alpha : ℝ := (1000000 : ℝ)⁻¹

/-- The constant `α = 1 / 2000000` of Theorem 4 with real exponent `α ε n`. -/
def raoTheorem4RealAlpha : ℝ := raoTheorem4Alpha / 2

theorem raoTheorem4Alpha_pos : 0 < raoTheorem4Alpha := by
  norm_num [raoTheorem4Alpha]

theorem raoTheorem4RealAlpha_pos : 0 < raoTheorem4RealAlpha := by
  unfold raoTheorem4RealAlpha
  nlinarith [raoTheorem4Alpha_pos]

theorem raoTheorem4Exponent_eq (ε : ℝ) (n : ℕ) :
    Nat.floor (raoTheorem4Alpha * ε * (n : ℝ)) =
      Nat.floor ((ε * (n : ℝ)) / 1000000) := by
  congr 1
  rw [raoTheorem4Alpha]
  ring

theorem raoTheorem4RealExponent_eq (ε : ℝ) (n : ℕ) :
    raoTheorem4RealAlpha * ε * (n : ℝ) =
      (raoTheorem4Alpha * ε * (n : ℝ)) / 2 := by
  rw [raoTheorem4RealAlpha]
  ring

/-- If `x ≥ 1`, then `x / 2 ≤ ⌊x⌋`. -/
theorem half_le_natFloor_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    x / 2 ≤ (Nat.floor x : ℝ) := by
  have hfloor1 : (1 : ℕ) ≤ Nat.floor x := Nat.le_floor (by simpa using hx)
  have hfloor1R : (1 : ℝ) ≤ (Nat.floor x : ℝ) := by
    exact_mod_cast hfloor1
  have hlt := Nat.lt_floor_add_one x
  nlinarith

section

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- Theorem 4 for edge-sampled projection games, integral exponent: if `ε > 0` and `G` has value
at most `1 - ε`, then `val(G^n) ≤ (1 - ε/2)^⌊raoTheorem4Alpha · ε · n⌋`. -/
theorem _root_.Games.EdgeProjectionGame.parallel_repetition_theorem4_explicit
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    {ε : ℝ} (n : ℕ)
    (hε0 : 0 < ε)
    (hval : G.value ≤ 1 - ε) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor (raoTheorem4Alpha * ε * (n : ℝ)) := by
  have hε1 : ε ≤ 1 := by
    have hv0 := G.value_nonneg
    linarith
  rw [raoTheorem4Exponent_eq]
  exact G.parallel_repetition_all_n_from_block n hε0 hε1 hval

/-- Theorem 4 for edge-sampled projection games, real exponent: if `ε > 0` and `G` has value at
most `1 - ε`, then `val(G^n) ≤ (1 - ε/2)^(raoTheorem4RealAlpha · ε · n)`. -/
theorem _root_.Games.EdgeProjectionGame.parallel_repetition_theorem4_real_exp
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    {ε : ℝ} (n : ℕ)
    (hε0 : 0 < ε)
    (hval : G.value ≤ 1 - ε) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ (raoTheorem4RealAlpha * ε * (n : ℝ)) := by
  classical
  have hε1 : ε ≤ 1 := by
    have hv0 := G.value_nonneg
    linarith
  let b : ℝ := 1 - ε / 2
  let x : ℝ := raoTheorem4Alpha * ε * (n : ℝ)
  have htarget :
      raoTheorem4RealAlpha * ε * (n : ℝ) = x / 2 := by
    dsimp [x]
    exact raoTheorem4RealExponent_eq ε n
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
      exact mul_nonneg (mul_nonneg (le_of_lt raoTheorem4Alpha_pos) (le_of_lt hε0))
        (by positivity)
    by_cases hlarge : 1 ≤ x
    · have hfloor := G.parallel_repetition_theorem4_explicit n hε0 hval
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

/-- Theorem 4 for projection games, integral exponent: if `ε > 0` and `G` has value at most
`1 - ε`, then `val(G^n) ≤ (1 - ε/2)^⌊raoTheorem4Alpha · ε · n⌋`. -/
theorem _root_.Games.ProjectionGame.parallel_repetition_theorem4_explicit
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    {ε : ℝ} (n : ℕ)
    (hε0 : 0 < ε)
    (hval : G.value ≤ 1 - ε) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor (raoTheorem4Alpha * ε * (n : ℝ)) := by
  have hε1 : ε ≤ 1 := by
    have hv0 := G.value_nonneg
    linarith
  rw [raoTheorem4Exponent_eq]
  exact G.parallel_repetition_all_n_from_edge_block n hε0 hε1 hval

/-- Theorem 4 for projection games, real exponent: if `ε > 0` and `G` has value at most `1 - ε`,
then `val(G^n) ≤ (1 - ε/2)^(raoTheorem4RealAlpha · ε · n)`. -/
theorem _root_.Games.ProjectionGame.parallel_repetition_theorem4_real_exp
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    {ε : ℝ} (n : ℕ)
    (hε0 : 0 < ε)
    (hval : G.value ≤ 1 - ε) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ (raoTheorem4RealAlpha * ε * (n : ℝ)) := by
  simpa using
    EdgeProjectionGame.parallel_repetition_theorem4_real_exp
      (G := G.toEdge) n hε0 (by simpa using hval)

end

section

variable {X Y S : Type*}
variable [Fintype X] [Fintype Y] [Fintype S]

/-- Theorem 4 for unique games, integral exponent `⌊raoTheorem4Alpha · ε · n⌋`. -/
theorem _root_.Games.UniqueGame.parallel_repetition_theorem4_explicit
    (G : UniqueGame X Y S) [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    {ε : ℝ} (n : ℕ)
    (hε0 : 0 < ε)
    (hval : G.value ≤ 1 - ε) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor (raoTheorem4Alpha * ε * (n : ℝ)) := by
  have hε1 : ε ≤ 1 := by
    have hv0 : 0 ≤ G.value := by
      simpa [UniqueGame.value] using ProjectionGame.value_nonneg (G := G.toProjectionGame)
    linarith
  rw [raoTheorem4Exponent_eq]
  exact G.parallel_repetition_all_n_from_edge_block n hε0 hε1 hval

/-- Theorem 4 for unique games, real exponent `raoTheorem4RealAlpha · ε · n`. -/
theorem _root_.Games.UniqueGame.parallel_repetition_theorem4_real_exp
    (G : UniqueGame X Y S) [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    {ε : ℝ} (n : ℕ)
    (hε0 : 0 < ε)
    (hval : G.value ≤ 1 - ε) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ (raoTheorem4RealAlpha * ε * (n : ℝ)) := by
  simpa [UniqueGame.value] using
    ProjectionGame.parallel_repetition_theorem4_real_exp
      (G := G.toProjectionGame) n hε0 (by simpa [UniqueGame.value] using hval)

end

section

variable {X Y S E : Type*}
variable [Fintype X] [Fintype Y] [Fintype S] [Fintype E]

/-- Theorem 4 for edge-sampled unique games, integral exponent `⌊raoTheorem4Alpha · ε · n⌋`. -/
theorem _root_.Games.EdgeUniqueGame.parallel_repetition_theorem4_explicit
    (G : EdgeUniqueGame X Y S E) [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S] [DecidableEq E]
    {ε : ℝ} (n : ℕ)
    (hε0 : 0 < ε)
    (hval : G.value ≤ 1 - ε) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor (raoTheorem4Alpha * ε * (n : ℝ)) := by
  have hε1 : ε ≤ 1 := by
    have hv0 : 0 ≤ G.value := by
      simpa [EdgeUniqueGame.value] using
        EdgeProjectionGame.value_nonneg (G := G.toEdgeProjectionGame)
    linarith
  rw [raoTheorem4Exponent_eq]
  exact G.parallel_repetition_all_n_from_block n hε0 hε1 hval

/-- Theorem 4 for edge-sampled unique games, real exponent `raoTheorem4RealAlpha · ε · n`. -/
theorem _root_.Games.EdgeUniqueGame.parallel_repetition_theorem4_real_exp
    (G : EdgeUniqueGame X Y S E) [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S] [DecidableEq E]
    {ε : ℝ} (n : ℕ)
    (hε0 : 0 < ε)
    (hval : G.value ≤ 1 - ε) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ (raoTheorem4RealAlpha * ε * (n : ℝ)) := by
  simpa [EdgeUniqueGame.value] using
    EdgeProjectionGame.parallel_repetition_theorem4_real_exp
      (G := G.toEdgeProjectionGame) n hε0 (by simpa [EdgeUniqueGame.value] using hval)

end

/-- Theorem 4 for edge-sampled projection games, integral exponent: there is `α > 0` such that
every edge-sampled projection game of value at most `1 - ε` (`ε > 0`) has
`val(G^n) ≤ (1 - ε/2)^⌊α ε n⌋` for every `n`. -/
theorem raoTheorem4_edgeProjection_floorExponent :
    ∃ α : ℝ, 0 < α ∧
      ∀ {X Y A B E : Type*}
        [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
        [Nonempty A] [Nonempty B]
        [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E],
        ∀ (G : EdgeProjectionGame X Y A B E) {ε : ℝ} (n : ℕ),
          0 < ε → G.value ≤ 1 - ε →
            (G.parallelRepeat n).value ≤ (1 - ε / 2) ^ Nat.floor (α * ε * (n : ℝ)) := by
  refine ⟨raoTheorem4Alpha, raoTheorem4Alpha_pos, ?_⟩
  intro X Y A B E _ _ _ _ _ _ _ _ _ _ _ _ G ε n hε0 hval
  exact G.parallel_repetition_theorem4_explicit n hε0 hval

/-- Theorem 4 for projection games, integral exponent: there is `α > 0` such that every
projection game of value at most `1 - ε` (`ε > 0`) has `val(G^n) ≤ (1 - ε/2)^⌊α ε n⌋`. -/
theorem raoTheorem4_projection_floorExponent :
    ∃ α : ℝ, 0 < α ∧
      ∀ {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
        [Nonempty A] [Nonempty B]
        [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B],
        ∀ (G : ProjectionGame X Y A B) {ε : ℝ} (n : ℕ),
          0 < ε → G.value ≤ 1 - ε →
            (G.parallelRepeat n).value ≤ (1 - ε / 2) ^ Nat.floor (α * ε * (n : ℝ)) := by
  refine ⟨raoTheorem4Alpha, raoTheorem4Alpha_pos, ?_⟩
  intro X Y A B _ _ _ _ _ _ _ _ _ _ G ε n hε0 hval
  exact G.parallel_repetition_theorem4_explicit n hε0 hval

/-- Theorem 4 for unique games, integral exponent: there is `α > 0` such that every unique game
of value at most `1 - ε` (`ε > 0`) has `val(G^n) ≤ (1 - ε/2)^⌊α ε n⌋`. -/
theorem raoTheorem4_unique_floorExponent :
    ∃ α : ℝ, 0 < α ∧
      ∀ {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
        [Nonempty S] [DecidableEq X] [DecidableEq Y] [DecidableEq S],
        ∀ (G : UniqueGame X Y S) {ε : ℝ} (n : ℕ),
          0 < ε → G.value ≤ 1 - ε →
            (G.parallelRepeat n).value ≤ (1 - ε / 2) ^ Nat.floor (α * ε * (n : ℝ)) := by
  refine ⟨raoTheorem4Alpha, raoTheorem4Alpha_pos, ?_⟩
  intro X Y S _ _ _ _ _ _ _ G ε n hε0 hval
  exact G.parallel_repetition_theorem4_explicit n hε0 hval

/-- Theorem 4 for edge-sampled projection games, as printed: there is `α > 0` such that every
edge-sampled projection game of value at most `1 - ε` (`ε > 0`) has
`val(G^n) ≤ (1 - ε/2)^(α ε n)` for every `n`. -/
theorem raoTheorem4_edgeProjection :
    ∃ α : ℝ, 0 < α ∧
      ∀ {X Y A B E : Type*}
        [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
        [Nonempty A] [Nonempty B]
        [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E],
        ∀ (G : EdgeProjectionGame X Y A B E) {ε : ℝ} (n : ℕ),
          0 < ε → G.value ≤ 1 - ε →
            (G.parallelRepeat n).value ≤ (1 - ε / 2) ^ (α * ε * (n : ℝ)) := by
  refine ⟨raoTheorem4RealAlpha, raoTheorem4RealAlpha_pos, ?_⟩
  intro X Y A B E _ _ _ _ _ _ _ _ _ _ _ _ G ε n hε0 hval
  exact G.parallel_repetition_theorem4_real_exp n hε0 hval

/-- Rao's Theorem 4, as printed: there is `α > 0` such that every projection game of value at
most `1 - ε` (`ε > 0`) has `val(G^n) ≤ (1 - ε/2)^(α ε n)` for every `n`. -/
theorem raoTheorem4_projection :
    ∃ α : ℝ, 0 < α ∧
      ∀ {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
        [Nonempty A] [Nonempty B]
        [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B],
        ∀ (G : ProjectionGame X Y A B) {ε : ℝ} (n : ℕ),
          0 < ε → G.value ≤ 1 - ε →
            (G.parallelRepeat n).value ≤ (1 - ε / 2) ^ (α * ε * (n : ℝ)) := by
  refine ⟨raoTheorem4RealAlpha, raoTheorem4RealAlpha_pos, ?_⟩
  intro X Y A B _ _ _ _ _ _ _ _ _ _ G ε n hε0 hval
  exact G.parallel_repetition_theorem4_real_exp n hε0 hval

/-- Theorem 4 for unique games, as printed: there is `α > 0` such that every unique game of
value at most `1 - ε` (`ε > 0`) has `val(G^n) ≤ (1 - ε/2)^(α ε n)` for every `n`. -/
theorem raoTheorem4_unique :
    ∃ α : ℝ, 0 < α ∧
      ∀ {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
        [Nonempty S] [DecidableEq X] [DecidableEq Y] [DecidableEq S],
        ∀ (G : UniqueGame X Y S) {ε : ℝ} (n : ℕ),
          0 < ε → G.value ≤ 1 - ε →
            (G.parallelRepeat n).value ≤ (1 - ε / 2) ^ (α * ε * (n : ℝ)) := by
  refine ⟨raoTheorem4RealAlpha, raoTheorem4RealAlpha_pos, ?_⟩
  intro X Y S _ _ _ _ _ _ _ G ε n hε0 hval
  exact G.parallel_repetition_theorem4_real_exp n hε0 hval

end

end Games.Rao
