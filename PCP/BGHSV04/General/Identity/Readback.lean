import PCP.BGHSV04.General.LowDegree.BundlingShift
import PCP.BGHSV04.Bundle.Physical.FieldDistance

/-!
# What the Identity Test reads at general ambient dimension

Equation (5) of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of Proximity*, stores the
constraint polynomial `P^{(b)}_{i,j}` in the bundled proof at the shifted point `S^{j + ⌊i/h⌋}(x)`,
where `S = rightCyclicShift` is the cyclic rotation of the coordinates of `F^m`. At ambient
dimension one `S` is the identity (`rightCyclicShiftIterate_ambient_one`), and
`bundledPhysicalAlgebraicFieldView_n0_eq_algebraicTestFieldView_of_decoded` identifies the view
of the bundled verifier with the logical field view.

The Identity Test reads only the terminal stage `j = m` (`Fin.last (n + 1)`), and `S^m = id` on
`F^m`, so the stored exponent `m + ⌊i/h⌋` reduces to `⌊i/h⌋`. This file proves that periodicity,
computes what the Identity queries of the bundled verifier read
(`bundledPhysicalIdentityFieldView_eq_paper`), and derives the Identity part of canonical
completeness at general dimension (`bundledPhysicalIdentity_accepts_of_terminal_zero`).
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree

noncomputable section

/-- `Fin.ofNat` turns a successor into an increment. -/
theorem finOfNat_succ (n k : ℕ) :
    Fin.ofNat (n + 1) (k + 1) = Fin.ofNat (n + 1) k + 1 := by
  apply Fin.ext
  simp [Fin.ofNat, Fin.add_def, Nat.add_mod]

/-- The rotation `S` of Equation (5) satisfies `S^m = id` on `F^m`. The case `m = 1` is
`rightCyclicShiftIterate_ambient_one`. -/
theorem rightCyclicShiftIterate_ambient_eq_self
    {F : Type*} {m : ℕ} (x : Fin m → F) :
    rightCyclicShiftIterate m x = x := by
  cases m with
  | zero =>
      funext i
      exact absurd i.2 (by omega)
  | succ n =>
      have hpow : ∀ (k : ℕ) (i : Fin (n + 1)),
          ((finRotate (n + 1)) ^ k) i = i + Fin.ofNat (n + 1) k := by
        intro k
        induction k with
        | zero => intro i; simp [Fin.ofNat]
        | succ k ih =>
            intro i
            have hstep : ((finRotate (n + 1)) ^ (k + 1)) i =
                ((finRotate (n + 1)) ^ k) (finRotate (n + 1) i) := by
              rw [pow_succ]
              rfl
            rw [hstep, ih, finRotate_apply, finOfNat_succ]
            abel
      have hone : ((finRotate (n + 1)) ^ (n + 1)) = 1 := by
        apply Equiv.ext
        intro i
        rw [hpow]
        have hzero : Fin.ofNat (n + 1) (n + 1) = 0 := by simp [Fin.ofNat]
        rw [hzero, add_zero]
        rfl
      have hsymm : (((finRotate (n + 1)).symm) ^ (n + 1)) = 1 := by
        have hinv : ((finRotate (n + 1)).symm) = (finRotate (n + 1))⁻¹ := rfl
        rw [hinv, inv_pow, hone, inv_one]
      rw [rightCyclicShiftIterate_eq_comp_cyclicShiftPerm]
      funext i
      change x (cyclicShiftPerm (n + 1) (n + 1) i) = x i
      rw [show cyclicShiftPerm (n + 1) (n + 1) = 1 from hsymm]
      rfl

/-- The shift exponent may be reduced modulo the ambient dimension:
`S^{m + k} = S^k` on `F^m`. -/
theorem rightCyclicShiftIterate_ambient_add
    {F : Type*} {m : ℕ} (k : ℕ) (x : Fin m → F) :
    rightCyclicShiftIterate (m + k) x = rightCyclicShiftIterate k x := by
  change (rightCyclicShift (F := F))^[m + k] x = (rightCyclicShift (F := F))^[k] x
  rw [Function.iterate_add_apply]
  exact rightCyclicShiftIterate_ambient_eq_self _

/-- The terminal constraint slot of Equation (5).

The bundled proof stores `P^{(b)}_{i,m}` at `S^{m + ⌊i/h⌋}(x)`, and `S^m = id`, so the terminal slot
of `bundledPhysicalFieldOracle` at `x` is `P^{(b)}_{i,m}(S^{⌊i/h⌋}(x))`. -/
theorem bundledPhysicalFieldOracle_constraintSlot_last
    {F : Type*} {l n h : ℕ}
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (i : Fin l) (b : Fin 2) (x : Fin (n + 1) → F) :
    bundledPhysicalFieldOracle h assignment constraint x
        (constraintSlot i (Fin.last (n + 1)) b) =
      constraint i (Fin.last (n + 1)) b
        (rightCyclicShiftIterate (i.val / h) x) := by
  change constraint i (Fin.last (n + 1)) b
      (rightCyclicShiftIterate ((Fin.last (n + 1)).val + i.val / h) x) = _
  rw [Fin.val_last, rightCyclicShiftIterate_ambient_add]

/-- What the Identity Test reads at general ambient dimension.

The verifier's Identity query reads the bundled symbol at the fiber point `x` and takes its
terminal constraint slot; by `bundledPhysicalFieldOracle_constraintSlot_last` this is the paper's
`P^{(b)}_{i,m}` evaluated at `S^{⌊i/h⌋}(x)`.

This is the Identity analogue of `bundledPhysicalEdgeFieldView_eq_paper` and
`bundledPhysicalEdgeFieldViewLast_eq_paper`. Unlike the Edge Test it needs no second line: the
Identity Test reads one slot family at one point. -/
theorem bundledPhysicalIdentityFieldView_eq_paper
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (i : Fin l) (b : Fin 2) (t : F) :
    bundledPhysicalAlgebraicFieldView pivot nextLayer edgeFlag edgeNudge r
        (fun q => bundledPhysicalFieldOracle h assignment constraint
          (bundledPhysicalAlgebraicPoint direction pivot nodes r q))
        (Sum.inr (Sum.inr (Sum.inr (i, b, t)))) =
      constraint i (Fin.last (n + 1)) b
        (rightCyclicShiftIterate (i.val / h)
          (lastCoordinateFiberPoint r.identityFiber t)) := by
  exact bundledPhysicalFieldOracle_constraintSlot_last assignment constraint i b _

/-- The Identity part of canonical completeness at general ambient dimension.

If every terminal constraint table `constraint i (Fin.last (n + 1)) b` vanishes identically, then
for every random string `r`, layer `i` and `t : F`, both Identity queries `(i, 0, t)` and
`(i, 1, t)` of the bundled verifier's field view read `0`. The Equation (5) shift does not matter
because the tables vanish everywhere.

At ambient dimension one this is the Identity part of
`bundledPhysicalAlgebraicFieldAccepts_n0_iff_of_decoded`; the proof here does not use
`rightCyclicShiftIterate_ambient_one`. -/
theorem bundledPhysicalIdentity_accepts_of_terminal_zero
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (hterminal : ∀ (i : Fin l) (b : Fin 2) (x : Fin (n + 1) → F),
      constraint i (Fin.last (n + 1)) b x = 0) :
    ∀ (i : Fin l) (t : F),
      bundledPhysicalAlgebraicFieldView pivot nextLayer edgeFlag edgeNudge r
          (fun q => bundledPhysicalFieldOracle h assignment constraint
            (bundledPhysicalAlgebraicPoint direction pivot nodes r q))
          (Sum.inr (Sum.inr (Sum.inr (i, (0 : Fin 2), t)))) = 0 ∧
        bundledPhysicalAlgebraicFieldView pivot nextLayer edgeFlag edgeNudge r
          (fun q => bundledPhysicalFieldOracle h assignment constraint
            (bundledPhysicalAlgebraicPoint direction pivot nodes r q))
          (Sum.inr (Sum.inr (Sum.inr (i, (1 : Fin 2), t)))) = 0 := by
  intro i t
  constructor
  · rw [bundledPhysicalIdentityFieldView_eq_paper assignment constraint direction pivot
      nodes nextLayer edgeFlag edgeNudge r i 0 t]
    exact hterminal i 0 _
  · rw [bundledPhysicalIdentityFieldView_eq_paper assignment constraint direction pivot
      nodes nextLayer edgeFlag edgeNudge r i 1 t]
    exact hterminal i 1 _

end

end
end PCP.BGHSV04
