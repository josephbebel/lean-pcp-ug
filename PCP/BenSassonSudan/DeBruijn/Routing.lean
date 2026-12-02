import PCP.BenSassonSudan.DeBruijn.RoutingBasics
import Mathlib.Tactic

/-!
# Explicit directed walks in the wrapped de Bruijn graph

Theorem 9 of Ben-Sasson and Sudan uses the wrapped de Bruijn graph as a packet-routing network.
This file carries out the basic routing calculation for a single packet: each edge out of a
vertex chooses the new first bit of the word, so a sequence of `k` such choices reaches an
arbitrary target word. The main result is `exists_wrappedDeBruijnWalk`: for `k ≤ m` there is a
walk of length `m` from `(w, 0)` to `(u, 0)` for any words `w` and `u`. The simultaneous,
collision-free routing of many packets is `exists_wrappedRouting`.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

/-- One step along a wrapped de Bruijn edge, on the word only: cyclically shift `w`, and flip
the new first bit when `branch` is `true`. -/
def routingWordStep {k : ℕ} [NeZero k] (branch : Bool) (w : Fin k → Bool) :
    Fin k → Bool :=
  if branch then toggleFirst (cyclicShift w) else cyclicShift w

/-- The edge label that turns `oldBit` (the last bit, which becomes the first after the shift)
into `newBit`: `true` exactly when the two bits differ. -/
def routingBranchFor (oldBit newBit : Bool) : Bool :=
  if oldBit = newBit then false else true

/-- The de Bruijn step from `w` whose resulting word has first bit `newBit`. -/
def routingWordStepTo {k : ℕ} [NeZero k] (newBit : Bool) (w : Fin k → Bool) :
    Fin k → Bool :=
  routingWordStep (routingBranchFor (w (lastBit : Fin k)) newBit) w

@[simp] theorem routingWordStep_first {k : ℕ} [NeZero k]
    (branch : Bool) (w : Fin k → Bool) :
    routingWordStep branch w (firstBit : Fin k) =
      (if branch then !(w (lastBit : Fin k)) else w (lastBit : Fin k)) := by
  cases branch <;> simp [routingWordStep, cyclicShift]

theorem routingWordStepTo_first {k : ℕ} [NeZero k]
    (newBit : Bool) (w : Fin k → Bool) :
    routingWordStepTo newBit w (firstBit : Fin k) = newBit := by
  unfold routingWordStepTo routingBranchFor
  rw [routingWordStep_first]
  by_cases h : w (lastBit : Fin k) = newBit
  · simp [h]
  · cases hnew : newBit <;> cases hold : w (lastBit : Fin k) <;> simp_all

theorem routingWordStepTo_previous {k : ℕ} [NeZero k]
    (newBit : Bool) (w : Fin k → Bool) {j : Fin k}
    (hj : j ≠ firstBit) :
    routingWordStepTo newBit w j = w ⟨j.val - 1, by
      have _hj0 : j.val ≠ 0 := by
        intro hj0
        apply hj
        apply Fin.ext
        simpa [firstBit] using hj0
      omega⟩ := by
  unfold routingWordStepTo routingWordStep
  split
  · rw [toggleFirst_eq_self_of_ne (cyclicShift w) hj]
    exact cyclicShift_eq_previous w hj
  · exact cyclicShift_eq_previous w hj

/-- The word reached from `w` after `n` de Bruijn steps prescribing the new first bits
`bits 0, bits 1, ..., bits (n - 1)` in that order. -/
def routingAdvance {k : ℕ} [NeZero k] :
    (n : ℕ) → (Fin n → Bool) → (Fin k → Bool) → Fin k → Bool
  | 0, _, w => w
  | n + 1, bits, w =>
      routingAdvance n (fun i => bits i.succ)
        (routingWordStepTo (bits 0) w)

/-- Closed form of `routingAdvance n bits w` for `n ≤ k`: position `j < n` holds
`bits (n - 1 - j)`, and position `j ≥ n` holds the old bit `w (j - n)`. -/
def routingAdvanceFormula {k n : ℕ} (_hn : n ≤ k)
    (bits : Fin n → Bool) (w : Fin k → Bool) (j : Fin k) : Bool :=
  if h : j.val < n then
    bits ⟨n - 1 - j.val, by omega⟩
  else
    w ⟨j.val - n, by omega⟩

/-- `routingAdvance` agrees with its closed form `routingAdvanceFormula` when `n ≤ k`. -/
theorem routingAdvance_formula {k n : ℕ} [NeZero k] (hn : n ≤ k)
    (bits : Fin n → Bool) (w : Fin k → Bool) (j : Fin k) :
    routingAdvance n bits w j = routingAdvanceFormula hn bits w j := by
  induction n generalizing w j with
  | zero =>
      change w j = if h : j.val < 0 then
        bits ⟨0 - 1 - j.val, by omega⟩
      else w ⟨j.val - 0, by omega⟩
      simp only [Nat.not_lt_zero, ↓reduceDIte]
      congr 1
  | succ n ih =>
      have hn' : n ≤ k := by omega
      change routingAdvance n (fun i => bits i.succ)
          (routingWordStepTo (bits 0) w) j = _
      rw [ih hn']
      by_cases hjn : j.val < n
      · dsimp [routingAdvanceFormula]
        rw [dite_eq_left hjn, dite_eq_left (by omega)]
        congr 1
        apply Fin.ext
        simp only
        omega
      · by_cases hjeq : j.val = n
        · have hj : j = ⟨n, by omega⟩ := by
            apply Fin.ext
            exact hjeq
          rw [hj]
          dsimp [routingAdvanceFormula]
          rw [dite_eq_right (by omega)]
          have hzero : (0 : Fin k) = firstBit := by
            apply Fin.ext
            simp [firstBit]
          have hidx0 : (⟨n - n, by omega⟩ : Fin k) = 0 := by
            apply Fin.ext
            simp
          rw [hidx0, hzero, routingWordStepTo_first]
          rw [dite_eq_left (by omega)]
          congr 1
          apply Fin.ext
          simp
        · have hjgt : n < j.val := by omega
          have hright : ¬j.val < n + 1 := by omega
          simp only [routingAdvanceFormula, dite_eq_right hjn, dite_eq_right hright]
          have hidx_ne :
              (⟨j.val - n, by omega⟩ : Fin k) ≠ firstBit := by
            intro hidx
            have := congrArg Fin.val hidx
            simp [firstBit] at this
            omega
          rw [routingWordStepTo_previous (bits 0) w hidx_ne]
          congr 1

/-- The layer index after `n` steps in the wrapped (cyclic) layer order of `Fin m`. -/
def wrappedLayerAdvance {m : ℕ} [NeZero m] : ℕ → Fin m → Fin m
  | 0, i => i
  | n + 1, i => wrappedLayerAdvance n (wrappedNext i)

theorem wrappedLayerAdvance_eq_mod {m n : ℕ} [NeZero m] (i : Fin m) :
    (wrappedLayerAdvance n i).val = (i.val + n) % m := by
  induction n generalizing i with
  | zero =>
      simp [wrappedLayerAdvance, Nat.mod_eq_of_lt i.isLt]
  | succ n ih =>
      rw [wrappedLayerAdvance, ih]
      simp only [wrappedNext]
      rw [Nat.mod_add_mod]
      congr 1
      omega

theorem wrappedLayerAdvance_period {m : ℕ} [NeZero m] :
    wrappedLayerAdvance m (0 : Fin m) = 0 := by
  apply Fin.ext
  rw [wrappedLayerAdvance_eq_mod]
  simp

/-- `WrappedDeBruijnWalk n v u`: there is a directed walk of length exactly `n` from `v` to `u`
in the wrapped de Bruijn graph, each step following `wrappedDeBruijnNeighbor` with some edge
label. -/
inductive WrappedDeBruijnWalk {k m : ℕ} [NeZero k] [NeZero m] :
    ℕ → WrappedDeBruijnVertex k m → WrappedDeBruijnVertex k m → Prop
  | nil (v : WrappedDeBruijnVertex k m) : WrappedDeBruijnWalk 0 v v
  | cons {n : ℕ} {branch : Bool} {v u : WrappedDeBruijnVertex k m}
      (h : WrappedDeBruijnWalk n (wrappedDeBruijnNeighbor branch v) u) :
      WrappedDeBruijnWalk (n + 1) v u

theorem WrappedDeBruijnWalk.trans {k m : ℕ} [NeZero k] [NeZero m] {n r : ℕ}
    {v u z : WrappedDeBruijnVertex k m}
    (h₁ : WrappedDeBruijnWalk n v u) (h₂ : WrappedDeBruijnWalk r u z) :
    WrappedDeBruijnWalk (n + r) v z := by
  induction h₁ generalizing r z with
  | nil v =>
      simpa using h₂
  | @cons n branch v u h ih =>
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        WrappedDeBruijnWalk.cons (ih h₂)

theorem wrappedDeBruijnWalk_of_routingAdvance {k m n : ℕ}
    [NeZero k] [NeZero m] (bits : Fin n → Bool) (w : Fin k → Bool) (i : Fin m) :
    WrappedDeBruijnWalk n (w, i)
      (routingAdvance n bits w, wrappedLayerAdvance n i) := by
  induction n generalizing w i with
  | zero =>
      exact WrappedDeBruijnWalk.nil _
  | succ n ih =>
      let branch := routingBranchFor (w (lastBit : Fin k)) (bits 0)
      have hword : routingWordStep branch w = routingWordStepTo (bits 0) w := by
        rfl
      refine WrappedDeBruijnWalk.cons (branch := branch) ?_
      change WrappedDeBruijnWalk n (routingWordStep branch w, wrappedNext i) _
      rw [hword]
      simpa [routingAdvance, wrappedLayerAdvance] using
        (ih (bits := fun j => bits j.succ)
          (w := routingWordStepTo (bits 0) w) (i := wrappedNext i))

/-- The bit sequence that, fed to `routingAdvance` over `k` steps, produces the word `u`: the
reversal of `u`. -/
def routingTargetBits {k : ℕ} (u : Fin k → Bool) : Fin k → Bool :=
  fun i => u ⟨k - 1 - i.val, by omega⟩

theorem routingAdvance_routingTargetBits {k : ℕ} [NeZero k]
    (u w : Fin k → Bool) :
    routingAdvance k (routingTargetBits u) w = u := by
  funext j
  rw [routingAdvance_formula (le_refl k)]
  simp only [routingAdvanceFormula, dite_eq_left j.isLt]
  apply congrArg u
  apply Fin.ext
  simp only
  omega

/-- For `k ≤ m`, any two words `w`, `u` are joined by a walk of length exactly `m` from layer
`0` back to layer `0` of the wrapped de Bruijn graph: `m - k` arbitrary steps followed by `k`
steps writing `u`. -/
theorem exists_wrappedDeBruijnWalk {k m : ℕ} [NeZero k] [NeZero m]
    (hk : k ≤ m) (w u : Fin k → Bool) :
    WrappedDeBruijnWalk m (w, (0 : Fin m)) (u, (0 : Fin m)) := by
  let middle := routingAdvance (m - k) (fun _ => false) w
  have hfirst := wrappedDeBruijnWalk_of_routingAdvance
    (bits := fun _ : Fin (m - k) => false) (w := w) (i := (0 : Fin m))
  have hsecond := wrappedDeBruijnWalk_of_routingAdvance
    (bits := routingTargetBits u) (w := middle)
    (i := wrappedLayerAdvance (m - k) (0 : Fin m))
  have hpath := WrappedDeBruijnWalk.trans hfirst hsecond
  have hword : routingAdvance k (routingTargetBits u) middle = u :=
    routingAdvance_routingTargetBits u middle
  have hlayer :
      wrappedLayerAdvance k (wrappedLayerAdvance (m - k) (0 : Fin m)) = 0 := by
    apply Fin.ext
    rw [wrappedLayerAdvance_eq_mod, wrappedLayerAdvance_eq_mod]
    simp only [Fin.val_zero, Nat.zero_add]
    have hkpos : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
    have hmk : m - k < m := by omega
    rw [Nat.mod_eq_of_lt hmk]
    rw [Nat.sub_add_cancel hk]
    simp
  simpa [middle, Nat.sub_add_cancel hk, hword, hlayer] using hpath

end
end
end PCP.BenSassonSudan
