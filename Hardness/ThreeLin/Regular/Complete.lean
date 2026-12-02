import Hardness.ThreeLin.Regular.Thin

/-!
# Satisfied-equation counts, and completeness of the regularization

`satCount A` counts the equations of the regularized instance satisfied by `A`.  An assignment `y`
of the raw instance lifts (`cAssign y`) to an assignment satisfying every gadget equation and
exactly the main equations whose raw equations `y` satisfies.
-/

namespace Hardness.ThreeLin.Regular



noncomputable section

open Classical

variable {E : ExpanderFamily} {J : RawThreeLin}

/-- Booleans as `ZMod 2`. -/
def toF2 (b : Bool) : ZMod 2 := if b then 1 else 0

theorem toF2_raw (a b c d : Bool) :
    (toF2 a + toF2 b + toF2 c = toF2 d) ↔ ((a ^^ (b ^^ c)) == d) = true := by
  revert a b c d; decide

theorem countP_eq_card {α : Type*} (p : α → Bool) :
    ∀ l : List α, l.countP p = (Finset.univ.filter fun i : Fin l.length => p (l.get i) = true).card
  | [] => by simp
  | a :: l => by
    rw [List.countP_cons, countP_eq_card p l, Finset.card_filter, Finset.card_filter]
    show _ = ∑ i : Fin (l.length + 1), (if p ((a :: l).get i) = true then 1 else 0)
    rw [Fin.sum_univ_succ]
    simp only [List.length_cons, List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ]
    by_cases h : p a = true <;> simp [h, add_comm]

/-- Number of raw equations satisfied by `y`. -/
def rawCount (J : RawThreeLin) (y : ℕ → Bool) : ℕ :=
  (Finset.univ.filter fun k : Fin J.length => RawThreeLin.Sat y (J.get k) = true).card

theorem rawCount_eq_countP (y : ℕ → Bool) : rawCount J y = J.countP (RawThreeLin.Sat y) :=
  (countP_eq_card _ J).symm

/-- Satisfied equations of the regularized instance. -/
def satCount (A : RV E J → ZMod 2) : ℕ :=
  (Finset.univ.filter fun e : REq E J => (eqn E J e).Sat A).card

/-- Number of gadget (non-main) equations. -/
def gadgetCount (E : ExpanderFamily) (J : RawThreeLin) : ℕ :=
  Fintype.card (CoreId E J × Fin 4) + Fintype.card (PadId E J × Fin 22)

theorem card_REq : Fintype.card (REq E J) = J.length + gadgetCount E J := by
  simp [REq, gadgetCount, Fintype.card_sum]

theorem satCount_split (A : RV E J → ZMod 2) :
    satCount A = (Finset.univ.filter fun k => (mainEq E J k).Sat A).card +
      ((Finset.univ.filter fun gi : CoreId E J × Fin 4 =>
          ((coreEqs gi.2).map (coreEmb E J gi.1)).Sat A).card +
        (Finset.univ.filter fun pi : PadId E J × Fin 22 =>
          ((padEqs pi.2).map (padEmb E J pi.1)).Sat A).card) := by
  unfold satCount
  rw [card_filter_sum, card_filter_sum]
  rfl

theorem var_zero (k : Fin J.length) : var J (k, 0) = (J.get k).1 := rfl
theorem var_one (k : Fin J.length) : var J (k, 1) = (J.get k).2.1 := rfl
theorem var_two (k : Fin J.length) : var J (k, 2) = (J.get k).2.2.1 := rfl

theorem mainEq_sat_iff (A : RV E J → ZMod 2) (k : Fin J.length) :
    (mainEq E J k).Sat A ↔
      A (zv (k, 0) 0) + A (zv (k, 1) 0) + A (zv (k, 2) 0) = toF2 (J.get k).2.2.2 := by
  simp [mainEq, Tri.Sat, toF2]

/-! ## The lifted assignment -/

/-- The occurrence a core gadget belongs to. -/
def gOcc : CoreId E J → Occ J
  | .inl (o, _) => o
  | .inr (o, _) => o

/-- Lift of `y` on cloud and core variables. -/
def baseAssign (y : ℕ → Bool) : RV E J → ZMod 2
  | .inl (o, _) => toF2 (y (var J o))
  | .inr (.inl (g, k)) => coreSol (toF2 (y (var J (gOcc g)))) (.inr k)
  | .inr (.inr _) => 0

/-- Lift of `y` to all variables (pads solved from their interface value). -/
def cAssign (y : ℕ → Bool) : RV E J → ZMod 2
  | .inr (.inr (p, k)) => padSol (baseAssign y (padIface E J p)) (some k)
  | w => baseAssign y w

theorem cAssign_padIface (y : ℕ → Bool) (p : PadId E J) :
    cAssign y (padIface E J p) = baseAssign y (padIface E J p) := by
  rcases p with ⟨o, a⟩ | o | ⟨g, k, t⟩ <;> rfl

theorem cAssign_core (y : ℕ → Bool) (g : CoreId E J) :
    cAssign y ∘ coreEmb E J g = coreSol (toF2 (y (var J (gOcc g)))) := by
  funext u
  rcases u with (_ | _) | k
  · rcases g with ⟨o, a⟩ | ⟨o, j⟩ <;> rfl
  · rcases g with ⟨o, a⟩ | ⟨o, j⟩
    · rfl
    · show toF2 (y (var J (rotOcc E J (o, j)).1)) = _
      rw [var_rotOcc]; rfl
  · rfl

theorem cAssign_pad (y : ℕ → Bool) (p : PadId E J) :
    cAssign y ∘ padEmb E J p = padSol (cAssign y (padIface E J p)) := by
  funext u
  rcases u with _ | k
  · show cAssign y (padIface E J p) = _
    rw [padSol_none]
  · show padSol (baseAssign y (padIface E J p)) (some k) = _
    rw [cAssign_padIface]

/-- **Completeness.**  The lift `cAssign y` satisfies every gadget equation, and a main equation
exactly when `y` satisfies the raw equation: `satCount (cAssign y) = rawCount J y + gadgetCount`. -/
theorem satCount_cAssign (y : ℕ → Bool) :
    satCount (E := E) (J := J) (cAssign y) = rawCount J y + gadgetCount E J := by
  rw [satCount_split]
  have hcore : (Finset.univ.filter fun gi : CoreId E J × Fin 4 =>
      ((coreEqs gi.2).map (coreEmb E J gi.1)).Sat (cAssign y)).card =
      Fintype.card (CoreId E J × Fin 4) := by
    rw [Finset.filter_true_of_mem, Finset.card_univ]
    rintro ⟨g, i⟩ -
    rw [Tri.sat_map, cAssign_core]
    exact coreSol_sat _ i
  have hpad : (Finset.univ.filter fun pi : PadId E J × Fin 22 =>
      ((padEqs pi.2).map (padEmb E J pi.1)).Sat (cAssign y)).card =
      Fintype.card (PadId E J × Fin 22) := by
    rw [Finset.filter_true_of_mem, Finset.card_univ]
    rintro ⟨p, i⟩ -
    rw [Tri.sat_map, cAssign_pad]
    exact padSol_sat _ i
  have hmain : (Finset.univ.filter fun k => (mainEq E J k).Sat (cAssign y)) =
      Finset.univ.filter fun k : Fin J.length => RawThreeLin.Sat y (J.get k) = true := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mainEq_sat_iff]
    show toF2 (y (var J (k, 0))) + toF2 (y (var J (k, 1))) + toF2 (y (var J (k, 2))) = _ ↔ _
    rw [var_zero, var_one, var_two, toF2_raw]
    rfl
  rw [hcore, hpad, hmain]
  rfl

end

end Hardness.ThreeLin.Regular
