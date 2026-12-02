import PCP.BenSassonSudan.DeBruijn.Routing

/-!
# Composing collision-free routings in the wrapped de Bruijn graph

Theorem 9 routes one packet per source word through the wrapped de Bruijn
graph so that no two packets ever share a vertex.  The standard construction is
staged: a fixed number of shift-only steps, then one `k`-step stage that writes
an intermediate word, then one `k`-step stage that writes the target word.
This file supplies the bookkeeping that lets such stages be composed, so that
the open part of the routing argument is exactly the *choice of intermediate
permutation* and nothing else.

`PhasedRouting` is one stage: a fixed number of steps, a prescribed starting
layer, and the word map it realizes, together with the requirement that packets
are pairwise distinct at every intermediate time.  `PhasedRouting.trans`
concatenates two stages, and `PhasedRouting.toWrappedRouting` closes a full
cycle of `m` steps back into layer zero.
-/

namespace PCP
namespace RSPCPP

open BenSassonSudan

noncomputable section

/-! ## Layer arithmetic -/

theorem wrappedLayerAdvance_add {m : ℕ} [NeZero m] (a b : ℕ) (i : Fin m) :
    wrappedLayerAdvance (a + b) i = wrappedLayerAdvance b (wrappedLayerAdvance a i) := by
  apply Fin.ext
  rw [wrappedLayerAdvance_eq_mod, wrappedLayerAdvance_eq_mod,
    wrappedLayerAdvance_eq_mod, Nat.mod_add_mod]
  congr 1
  omega

/-! ## One stage of a routing -/

/-- One stage of a collision-free routing: `len` directed steps starting in
layer `start`, moving the packet of each source word `w` to the word `f w`,
with all packets occupying distinct vertices at every intermediate time.

This is a *definition of the conclusion* of a routing construction, never an
input to a theorem that claims to build one. -/
structure PhasedRouting (k m : ℕ) [NeZero k] [NeZero m] (len : ℕ) (start : Fin m)
    (f : (Fin k → Bool) → (Fin k → Bool)) where
  /-- The position of the packet of `w` after `t` steps of this stage. -/
  path : (Fin k → Bool) → ℕ → WrappedDeBruijnVertex k m
  /-- Each packet starts at its own word in the prescribed layer. -/
  path_zero : ∀ w, path w 0 = (w, start)
  /-- After `len` steps each packet carries the word prescribed by `f`. -/
  path_last : ∀ w, path w len = (f w, wrappedLayerAdvance len start)
  /-- Consecutive positions are joined by one of the two de Bruijn branches. -/
  step : ∀ w, ∀ t < len, ∃ b : Bool,
    path w (t + 1) = wrappedDeBruijnNeighbor b (path w t)
  /-- Vertex disjointness at every intermediate time. -/
  disjoint : ∀ t ≤ len, Function.Injective (fun w => path w t)

namespace PhasedRouting

variable {k m : ℕ} [NeZero k] [NeZero m]

/-- The word map realized by a stage is injective, since the packets are
distinct at the final time. -/
theorem injective_map {len : ℕ} {start : Fin m}
    {f : (Fin k → Bool) → (Fin k → Bool)} (R : PhasedRouting k m len start f) :
    Function.Injective f := by
  intro u v huv
  refine R.disjoint len le_rfl ?_
  show R.path u len = R.path v len
  rw [R.path_last, R.path_last, huv]

/-- A zero-length stage realizes the identity word map. -/
theorem eq_self_of_len_zero {start : Fin m}
    {f : (Fin k → Bool) → (Fin k → Bool)} (R : PhasedRouting k m 0 start f)
    (w : Fin k → Bool) : f w = w := by
  have h0 := R.path_zero w
  have h1 := R.path_last w
  rw [h0] at h1
  exact (congrArg Prod.fst h1).symm

/-- The concatenated position function: follow the first stage up to time
`len₁`, then follow the second stage from the word the first stage produced. -/
def transPath (len₁ : ℕ)
    (P₁ P₂ : (Fin k → Bool) → ℕ → WrappedDeBruijnVertex k m)
    (f : (Fin k → Bool) → (Fin k → Bool)) :
    (Fin k → Bool) → ℕ → WrappedDeBruijnVertex k m :=
  fun w t => if t ≤ len₁ then P₁ w t else P₂ (f w) (t - len₁)

theorem transPath_of_le {len₁ : ℕ}
    {P₁ P₂ : (Fin k → Bool) → ℕ → WrappedDeBruijnVertex k m}
    {f : (Fin k → Bool) → (Fin k → Bool)} {w : Fin k → Bool} {t : ℕ}
    (h : t ≤ len₁) : transPath len₁ P₁ P₂ f w t = P₁ w t := ite_eq_left h

theorem transPath_of_gt {len₁ : ℕ}
    {P₁ P₂ : (Fin k → Bool) → ℕ → WrappedDeBruijnVertex k m}
    {f : (Fin k → Bool) → (Fin k → Bool)} {w : Fin k → Bool} {t : ℕ}
    (h : ¬ t ≤ len₁) :
    transPath len₁ P₁ P₂ f w t = P₂ (f w) (t - len₁) := ite_eq_right h

/-- Concatenation of two stages.  The second stage starts where the first
finished, both in layer and in word, so the composite realizes `g ∘ f`. -/
def trans {len₁ len₂ : ℕ} {start : Fin m}
    {f g : (Fin k → Bool) → (Fin k → Bool)}
    (R₁ : PhasedRouting k m len₁ start f)
    (R₂ : PhasedRouting k m len₂ (wrappedLayerAdvance len₁ start) g) :
    PhasedRouting k m (len₁ + len₂) start (fun w => g (f w)) where
  path := transPath len₁ R₁.path R₂.path f
  path_zero w := by
    rw [transPath_of_le (Nat.zero_le _)]
    exact R₁.path_zero w
  path_last w := by
    rcases Nat.eq_zero_or_pos len₂ with hz | hpos
    · subst hz
      simp only [Nat.add_zero]
      rw [transPath_of_le le_rfl, R₁.path_last w,
        R₂.eq_self_of_len_zero (f w)]
    · rw [transPath_of_gt (by omega : ¬ len₁ + len₂ ≤ len₁),
        show len₁ + len₂ - len₁ = len₂ from by omega, R₂.path_last (f w),
        wrappedLayerAdvance_add]
  step w t ht := by
    rcases Nat.lt_or_ge t len₁ with hlt | hge
    · rw [transPath_of_le (le_of_lt hlt), transPath_of_le hlt]
      exact R₁.step w t hlt
    rcases Nat.eq_or_lt_of_le hge with heq | hgt
    · obtain ⟨b, hb⟩ := R₂.step (f w) 0 (by omega : 0 < len₂)
      refine ⟨b, ?_⟩
      rw [transPath_of_le (le_of_eq heq.symm),
        transPath_of_gt (by omega : ¬ t + 1 ≤ len₁),
        show t + 1 - len₁ = 0 + 1 from by omega, hb, R₂.path_zero (f w),
        ← heq, R₁.path_last w]
    · obtain ⟨b, hb⟩ := R₂.step (f w) (t - len₁) (by omega : t - len₁ < len₂)
      refine ⟨b, ?_⟩
      rw [transPath_of_gt (by omega : ¬ t ≤ len₁),
        transPath_of_gt (by omega : ¬ t + 1 ≤ len₁),
        show t + 1 - len₁ = (t - len₁) + 1 from by omega, hb]
  disjoint t ht := by
    rcases le_or_gt t len₁ with hle | hgt
    · intro u v huv
      change transPath len₁ R₁.path R₂.path f u t =
        transPath len₁ R₁.path R₂.path f v t at huv
      rw [transPath_of_le hle, transPath_of_le hle] at huv
      exact R₁.disjoint t hle huv
    · intro u v huv
      have hgt' : ¬ t ≤ len₁ := by omega
      change transPath len₁ R₁.path R₂.path f u t =
        transPath len₁ R₁.path R₂.path f v t at huv
      rw [transPath_of_gt hgt', transPath_of_gt hgt'] at huv
      exact R₁.injective_map
        (R₂.disjoint (t - len₁) (by omega : t - len₁ ≤ len₂) huv)

end PhasedRouting

/-! ## A full cycle -/

/-- A simultaneous packet routing of the permutation `σ`: one directed `m`-step
path per source word, from layer zero back to layer zero, with no two packets
ever sharing a vertex. -/
abbrev WrappedRouting (k m : ℕ) [NeZero k] [NeZero m]
    (σ : (Fin k → Bool) ≃ (Fin k → Bool)) :=
  PhasedRouting k m m (0 : Fin m) σ

theorem wrappedRouting_finish {k m : ℕ} [NeZero k] [NeZero m]
    {σ : (Fin k → Bool) ≃ (Fin k → Bool)} (R : WrappedRouting k m σ)
    (w : Fin k → Bool) : R.path w m = (σ w, 0) := by
  rw [R.path_last w, wrappedLayerAdvance_period]

end

end RSPCPP
end PCP
