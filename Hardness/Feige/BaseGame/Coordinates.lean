import Hardness.Feige.Regularization.Reduction

/-!
# Coordinate laws of the explicit numberings of `Hardness.Feige.reduce`

The values of `var5Numbering` and `clauseNumbering` on each constructor, as plain arithmetic in
the number `m` of source clauses: occurrence variables `x_s` are numbered `s < 6m`, the dummies
`y` from `6m` and the dummies `z` from `18m`; original clauses are numbered from `0`, cycle
clauses from `2m`, forcing clauses from `14m` and filler clauses from `62m`.
-/

noncomputable section

namespace Hardness.Feige.BaseEncoder

open HastadKhot Feige

theorem val_finTwoEquiv_symm (b : Bool) : (finTwoEquiv.symm b : ℕ) = b.toNat := by
  cases b <;> rfl

theorem var5_slot (ψ : CNFB) (s : Slot ψ) : (var5Numbering ψ (Sum.inl s) : ℕ) = s := by
  simp [var5Numbering]

theorem var5_y (ψ : CNFB) (s : Slot ψ) (c : Fin 2) :
    (var5Numbering ψ (Sum.inr (Sum.inl (s, c))) : ℕ) = 6 * ψ.numClauses + c + 2 * s := by
  simp [var5Numbering, finProdFinEquiv_apply_val]
  try omega

theorem var5_z (ψ : CNFB) (s : Slot ψ) (c e : Fin 2) :
    (var5Numbering ψ (Sum.inr (Sum.inr (s, c, e))) : ℕ) =
      18 * ψ.numClauses + e + 2 * c + 4 * s := by
  simp [var5Numbering]
  rw [finProdFinEquiv_apply_val]
  simp only []
  omega

theorem clause_orig (ψ : CNFB) (k : Fin ψ.numClauses) (d : Fin 2) :
    (clauseNumbering ψ (Sum.inl (k, d)) : ℕ) = d + 2 * k := by
  simp [clauseNumbering, finProdFinEquiv_apply_val]

theorem clause_cyc (ψ : CNFB) (s : Slot ψ) (c : Fin 2) :
    (clauseNumbering ψ (Sum.inr (Sum.inl (s, c))) : ℕ) = 2 * ψ.numClauses + c + 2 * s := by
  simp [clauseNumbering, finProdFinEquiv_apply_val]
  try omega

theorem clause_force (ψ : CNFB) (s : Slot ψ) (c : Fin 2) (t : Bool × Bool) :
    (clauseNumbering ψ (Sum.inr (Sum.inr (Sum.inl (s, c, t)))) : ℕ) =
      14 * ψ.numClauses + t.2.toNat + 2 * t.1.toNat + 4 * c + 8 * s := by
  simp [clauseNumbering, finProdFinEquiv_apply_val]
  change ψ.numClauses * 2 + (6 * ψ.numClauses * 2 +
    (((finTwoEquiv.symm t.2 : ℕ) + 2 * (finTwoEquiv.symm t.1 : ℕ) + 4 * c.val)
      + 8 * s.val)) = _
  rw [val_finTwoEquiv_symm, val_finTwoEquiv_symm]
  omega

theorem clause_fill (ψ : CNFB) (k : Fin ψ.numClauses) (t : Fin 8) :
    (clauseNumbering ψ (Sum.inr (Sum.inr (Sum.inr (k, t)))) : ℕ) =
      62 * ψ.numClauses + t + 8 * k := by
  simp [clauseNumbering, finProdFinEquiv_apply_val]
  try omega

end Hardness.Feige.BaseEncoder
