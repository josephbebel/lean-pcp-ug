import PCP.BGHSV04.General.Zero.QueryCarrier

/-!
# The cardinality of the general-`m` random tape

`exists_generalBaseTiledMainConstructExpectedRobust_selection` instantiates the Main Construct's
random string type at

`GeneralTestRandom F Y (5·blockedRouteDimension m n) (m-1) |H| pivot`,

and later statements quantify over that type existentially.  Theorem 2.6's randomness accounting
needs its cardinality, so this file computes it exactly.

The tape is a product of five independent samples (the canonical low-degree line, two partition
fibers, the Zero-Propagation line and the general-`m` first-axis base), each of which contributes
one factor `|F|^n` (a line through `F^{n+1}` has `|F|^n` parallel classes), together with the seed
index `Y`, the Zero-Propagation coordinate `Fin (n+1)`, its component index `Fin l` and its side
bit `Fin 2`:

`|GeneralTestRandom F Y l n h pivot| = 2·(n+1)·l·|Y|·|F|^{5n}`  (`card_generalTestRandom`).

This is pure counting on `AlgebraicTestRandom` and does not involve the verifier.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- `|AlgebraicTestRandom F Y l n h pivot| = 2·(n+1)·l·|Y|·|F|^{4n}`: the four line/fiber samples
contribute one factor `|F|^n` each, times the Zero-Propagation test's discrete index
`Fin (n+1) × Fin l × Fin 2` and the low-degree seed `Y`. -/
theorem card_algebraicTestRandom {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    (l n h : ℕ) (pivot : Y → Fin (n + 1)) :
    Fintype.card (AlgebraicTestRandom F Y l n h pivot) =
      2 * (n + 1) * l * Fintype.card Y * Fintype.card F ^ (4 * n) := by
  rw [← Fintype.card_congr
    (algebraicTestRandomEquivProduct (F := F) (Y := Y) (l := l) (n := n) (h := h) (pivot := pivot))]
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    canonicalLineRandom_card (Nat.succ_pos n) pivot, partitionRandom_card,
    zeroPropagationRandom_card (F := F) (l := l) (d := n + 1) (Nat.succ_pos n)]
  simp only [Nat.add_sub_cancel]
  have h4 : (4 : ℕ) * n = n + (n + (n + n)) := by ring
  rw [h4, pow_add, pow_add, pow_add]
  ring

/-- **The general-`m` random tape's cardinality:** `2·(n+1)·l·|Y|·|F|^{5n}`, from five line/fiber
samples, the seed set `Y`, and the Zero-Propagation test's `2·(n+1)·l` discrete index. -/
theorem card_generalTestRandom {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    (l n h : ℕ) (pivot : Y → Fin (n + 1)) :
    Fintype.card (GeneralTestRandom F Y l n h pivot) =
      2 * (n + 1) * l * Fintype.card Y * Fintype.card F ^ (5 * n) := by
  rw [Fintype.card_prod, card_algebraicTestRandom l n h pivot,
    axisLineBase_card (F := F) (n := n) (0 : Fin (n + 1))]
  have h5 : (5 : ℕ) * n = 4 * n + n := by ring
  rw [h5, pow_add]
  ring

/-- If the seed set fits inside `F^{n+1}` (as `blockExpBsvw_cardY_le` provides), the tape's
cardinality is at most `2·(n+1)·l·(|F|^{n+1})^6`. -/
theorem card_generalTestRandom_le {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    (l n h : ℕ) (pivot : Y → Fin (n + 1))
    (hY : Fintype.card Y ≤ Fintype.card F ^ (n + 1)) :
    Fintype.card (GeneralTestRandom F Y l n h pivot) ≤
      2 * (n + 1) * l * (Fintype.card F ^ (n + 1)) ^ 6 := by
  rw [card_generalTestRandom l n h pivot]
  have hmono : Fintype.card Y * Fintype.card F ^ (5 * n) ≤
      Fintype.card F ^ (n + 1) * Fintype.card F ^ (5 * n) :=
    Nat.mul_le_mul_right _ hY
  have hpow : Fintype.card F ^ (n + 1) * Fintype.card F ^ (5 * n) ≤
      (Fintype.card F ^ (n + 1)) ^ 6 := by
    rw [← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
  calc 2 * (n + 1) * l * Fintype.card Y * Fintype.card F ^ (5 * n)
      = 2 * (n + 1) * l * (Fintype.card Y * Fintype.card F ^ (5 * n)) := by ring
    _ ≤ 2 * (n + 1) * l * ((Fintype.card F ^ (n + 1)) ^ 6) :=
        Nat.mul_le_mul_left _ (le_trans hmono hpow)

end

end
end PCP.BGHSV04
