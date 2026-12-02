import UniqueGames.ConstantRegime.Pinning.Near1.FromTriangularCover
import UniqueGames.ConstantRegime.Pinning.TailForcing.Singleton
import UniqueGames.ConstantRegime.Pinning.TailForcing.TwoFactor

import Mathlib.Tactic.Linarith

/-!
# ConstantRegime: extending a tail forcing family with base cases (axiom-free)

`Near1PinningFromTriangularCover` packages the constant-regime reduction in terms of a uniform
`TailForcingFamily d`, which provides forcing data for *all* tail dimension lists.

In practice, the only genuinely "hard" forcing inputs are for tails of length `≥ 3`. For tails of
length `1` and `2`, the pure-bias can be computed explicitly, and high bias forces the frequency
to be `0` (so we may take the forcing submodule to be `⊥`).

This file provides a small constructor:

* given forcing data for tails of length `≥ 3`,
* and a bias threshold `ε0 < 1/2`,

build a full `TailForcingFamily d` by filling in the `length = 0/1/2` cases canonically.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace TailForcingFamily
open Boolean

section

variable {d : ℕ}

noncomputable def extendBaseCases (ε0 : ℝ) (hε0 : 0 < ε0) (hε0' : ε0 < (1 : ℝ) / 2)
    (Tcore : (dims : List ℕ) → Submodule F2 (Tensor dims))
    (mem_core :
      ∀ (dims : List ℕ) (s : Tensor dims),
        dims.length ≥ 3 → pureBias dims s ≥ 1 - ε0 → s ∈ Tcore dims) :
    TailForcingFamily d where
  ε0 := ε0
  hε0 := hε0
  T := fun dims =>
    match dims with
    | [] => ⊤
    | [_n] => ⊥
    | [_m, _n] => ⊥
    | _a :: _b :: _c :: _rest => Tcore (_a :: _b :: _c :: _rest)
  mem_of_high_bias := by
    intro dims s hs
    classical
    cases dims with
    | nil =>
        -- `T [] = ⊤`.
        simp
    | cons a dims =>
        cases dims with
        | nil =>
            -- `T [a] = ⊥` by the singleton forcing lemma.
            have hlt1 : ε0 < 1 := by linarith
            let params : TailForcingParams ([a] : List ℕ) :=
              tailForcingParams_singleton_of_eps (n := a) ε0 hε0 hlt1
            have hε0eq : params.ε0 = ε0 := by rfl
            have hTeq : params.T = (⊥ : Submodule F2 (Tensor [a])) := by rfl
            have hs' : pureBias [a] s ≥ 1 - params.ε0 := by
              rw [hε0eq]
              exact hs
            -- Rewrite the goal into `s ∈ params.T` and apply the forcing lemma.
            change s ∈ (⊥ : Submodule F2 (Tensor [a]))
            rw [← hTeq]
            exact params.mem_of_high_bias s hs'
        | cons b dims =>
            cases dims with
            | nil =>
                -- `T [a,b] = ⊥` by the two-factor forcing lemma.
                let params : TailForcingParams ([a, b] : List ℕ) :=
                  tailForcingParams_twoFactor_of_eps (m := a) (n := b) ε0 hε0 hε0'
                have hε0eq : params.ε0 = ε0 := by rfl
                have hTeq : params.T = (⊥ : Submodule F2 (Tensor [a, b])) := by rfl
                have hs' : pureBias [a, b] s ≥ 1 - params.ε0 := by
                  rw [hε0eq]
                  exact hs
                change s ∈ (⊥ : Submodule F2 (Tensor [a, b]))
                rw [← hTeq]
                exact params.mem_of_high_bias s hs'
            | cons c rest =>
                -- length ≥ 3: delegate to `mem_core`.
                have hlen : (List.length (a :: b :: c :: rest)) ≥ 3 := by simp
                -- `T (a::b::c::rest) = Tcore _` by definition.
                simpa using mem_core (dims := (a :: b :: c :: rest)) (s := s) hlen hs

end

end TailForcingFamily

end

end UniqueGames.ConstantRegime
