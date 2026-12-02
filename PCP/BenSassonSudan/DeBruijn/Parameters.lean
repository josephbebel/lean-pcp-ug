import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Parameters of the wrapped de Bruijn graph

Definition 5.5 chooses the layer count to be the smallest power of two above
`5 * k`.  This file defines that layer count and proves the elementary bounds on it used by the
routing and field-embedding constructions: it is a positive power of two with
`5 * k < L < 2 * (5 * k + 1)`.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

/-- The layer count of the wrapped de Bruijn graph: `2 ^ ⌈log₂ (5k + 1)⌉`, the smallest power
of two strictly greater than `5 * k`. -/
def wrappedDeBruijnLayerCount (k : ℕ) : ℕ :=
  2 ^ Nat.clog 2 (5 * k + 1)

theorem wrappedDeBruijnLayerCount_pos (k : ℕ) :
    0 < wrappedDeBruijnLayerCount k := by
  dsimp [wrappedDeBruijnLayerCount]
  positivity

instance wrappedDeBruijnLayerCount_neZero (k : ℕ) :
    NeZero (wrappedDeBruijnLayerCount k) :=
  ⟨Nat.ne_of_gt (wrappedDeBruijnLayerCount_pos k)⟩

theorem five_mul_lt_wrappedDeBruijnLayerCount (k : ℕ) :
    5 * k < wrappedDeBruijnLayerCount k := by
  dsimp [wrappedDeBruijnLayerCount]
  have hle : 5 * k + 1 ≤ 2 ^ Nat.clog 2 (5 * k + 1) :=
    Nat.le_pow_clog (by omega) (5 * k + 1)
  omega

theorem k_le_wrappedDeBruijnLayerCount (k : ℕ) :
    k ≤ wrappedDeBruijnLayerCount k := by
  have hfive := five_mul_lt_wrappedDeBruijnLayerCount k
  omega

theorem wrappedDeBruijnLayerCount_is_power_of_two (k : ℕ) :
    ∃ s : ℕ, wrappedDeBruijnLayerCount k = 2 ^ s := by
  exact ⟨Nat.clog 2 (5 * k + 1), rfl⟩

/-- The layer count is less than twice `5 * k + 1`. -/
theorem wrappedDeBruijnLayerCount_lt_two_mul (k : ℕ) :
    wrappedDeBruijnLayerCount k < 2 * (5 * k + 1) := by
  by_cases hk : k = 0
  · simp [wrappedDeBruijnLayerCount, hk]
  · have hx : 1 < 5 * k + 1 := by omega
    have hspos : 0 < Nat.clog 2 (5 * k + 1) :=
      Nat.clog_pos (by omega) hx
    have hpred : 2 ^ (Nat.clog 2 (5 * k + 1)).pred < 5 * k + 1 :=
      Nat.pow_pred_clog_lt_self 2 hx
    dsimp [wrappedDeBruijnLayerCount]
    rw [← Nat.succ_pred_eq_of_pos hspos]
    rw [Nat.pow_succ]
    calc
      2 ^ (Nat.clog 2 (5 * k + 1)).pred * 2 <
          (5 * k + 1) * 2 := Nat.mul_lt_mul_of_pos_right hpred (by omega)
      _ = 2 * (5 * k + 1) := by omega

end
end
end PCP.BenSassonSudan
