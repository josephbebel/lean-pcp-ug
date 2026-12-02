import PCP.BGHSV04.LowDegree.ArityObstruction
import PCP.BGHSV04.General.Window.Degrees

/-!
# Nondegeneracy of the low-degree tests at the verifier's degree parameters

The three theorems of `PCP.BGHSV04.LowDegree.ArityObstruction` are generic in the degree `d` and
assume `d + 1 < Fintype.card F`.  For `d ≥ Fintype.card F - 1` every function `F → F` is the
evaluation of a polynomial of degree `≤ d`, so the test accepts everything; and the same inequality
is what the arity bound needs.  This file proves it at each degree used by the general-`m` verifier
of the Main Construct of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of
Proximity*.

The degrees, as they appear in `PCP.BGHSV04.generalAlgebraicTestFieldAccepts`:

* `assignmentDegree := dA`, from `hdA : 5 * dA ≤ Fintype.card F` with `hassignment`;
* `constraintDegree := dP`, from `hdP : 5 * dP ≤ Fintype.card F` with `hconstraint`;
* the residual `degreeBound`, from `hdegree_param` alone.

The hypothesis names are those of
`PCP.BGHSV04.exists_padGeneralBaseTiledBalanced_binaryPCPPVerifierAlphaUniformL`.
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04.TwoIndex.FanoutCircuit

noncomputable section

/-! ### Generic arithmetic lemmas -/

/-- `5·d ≤ |F|` with `d ≥ 1` gives `d + 1 < |F|`, with margin `4·d - 1`. -/
theorem succ_lt_card_of_five_mul_le {F : Type*} [Fintype F] {d : ℕ}
    (hd : 5 * d ≤ Fintype.card F) (hpos : 0 < d) : d + 1 < Fintype.card F := by
  omega

/-- `100·N ≤ |F|` with `d + 1 ≤ N` gives `d + 1 < |F|`, with margin `99·N`. -/
theorem succ_lt_card_of_hundred_mul_le {F : Type*} [Fintype F] {d N : ℕ}
    (hN : 100 * N ≤ Fintype.card F) (hle : d + 1 ≤ N) : d + 1 < Fintype.card F := by
  omega

/-- The real inequality `(d + 1)/|F| ≤ 1/6` (the form of `hdegree_param`) gives
`6·(d + 1) ≤ |F|` in `ℕ`. -/
theorem six_mul_succ_le_card_of_degree_param {F : Type*} [Fintype F] [Nonempty F] {d : ℕ}
    (hdegree_param : ((d + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1 / 6) :
    6 * (d + 1) ≤ Fintype.card F := by
  have hpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hpos] at hdegree_param
  have hcast : ((6 * (d + 1) : ℕ) : ℝ) ≤ (Fintype.card F : ℝ) := by push_cast at *; linarith
  exact_mod_cast hcast

/-! ### Positivity of the two line degrees -/

/-- The lower bound `(n + 1)·2^h ≤ dA` of `hassignment` is positive, so `dA` is. -/
theorem assignmentDegree_pos_of_hassignment {n h dA : ℕ}
    (hassignment : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ dA) : 0 < dA :=
  lt_of_lt_of_le (Nat.mul_pos n.succ_pos Fintype.card_pos) hassignment

/-- `hconstraint` at the layer index `⟨0, hl⟩`, the stage `j = 0` and `b = 0` gives
`16 · (n+1) · 2^h ≤ dP`, so `dP` is positive. -/
theorem constraintDegree_pos_of_hconstraint {l n h dP : ℕ} (hl : 0 < l)
    (hconstraint : ∀ (_i : Fin l) (j : Fin (n + 2)) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) * ((n + 1) * Fintype.card (Fin h → ZMod 2))
        else
          ((Fintype.card ConstantGateType - 1) + 3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))) +
        (j : ℕ) * (Fintype.card (Fin h → ZMod 2) - 1) ≤ dP) : 0 < dP := by
  have h0 := hconstraint ⟨0, hl⟩ 0 0
  have hpos : 0 < Fintype.card (Fin 4 → ZMod 2) * ((n + 1) * Fintype.card (Fin h → ZMod 2)) :=
    Nat.mul_pos Fintype.card_pos (Nat.mul_pos n.succ_pos Fintype.card_pos)
  simp only [Fin.val_zero, Nat.zero_mul, Nat.add_zero, reduceIte] at h0
  exact Nat.lt_of_lt_of_le hpos h0

/-! ### The three degrees -/

/-- **Assignment degree.**  `hdA` and `hassignment` give `dA + 1 < |F|`. -/
theorem succ_lt_card_assignmentDegree {F : Type*} [Fintype F] {n h dA : ℕ}
    (hdA : 5 * dA ≤ Fintype.card F)
    (hassignment : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ dA) :
    dA + 1 < Fintype.card F :=
  succ_lt_card_of_five_mul_le hdA (assignmentDegree_pos_of_hassignment hassignment)

/-- **Constraint degree.**  `hl`, `hdP` and `hconstraint` give `dP + 1 < |F|`. -/
theorem succ_lt_card_constraintDegree {F : Type*} [Fintype F] {l n h dP : ℕ} (hl : 0 < l)
    (hdP : 5 * dP ≤ Fintype.card F)
    (hconstraint : ∀ (_i : Fin l) (j : Fin (n + 2)) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) * ((n + 1) * Fintype.card (Fin h → ZMod 2))
        else
          ((Fintype.card ConstantGateType - 1) + 3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))) +
        (j : ℕ) * (Fintype.card (Fin h → ZMod 2) - 1) ≤ dP) :
    dP + 1 < Fintype.card F :=
  succ_lt_card_of_five_mul_le hdP (constraintDegree_pos_of_hconstraint hl hconstraint)

/-- **Residual degree.**  `hdegree_param` alone gives `degreeBound + 1 < |F|`, with margin
`5 · (degreeBound + 1)`. -/
theorem succ_lt_card_degreeBound {F : Type*} [Fintype F] [Nonempty F] {degreeBound : ℕ}
    (hdegree_param : ((degreeBound + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1 / 6) :
    degreeBound + 1 < Fintype.card F := by
  have h := six_mul_succ_le_card_of_degree_param (F := F) (d := degreeBound) hdegree_param
  omega

end

end
end PCP.BGHSV04
