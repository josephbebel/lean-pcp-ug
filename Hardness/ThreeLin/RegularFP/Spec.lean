import Hardness.ThreeLin.Regular.Numbering

/-!
# Arithmetic formulas for the numbered regularized instance

`Regular.regOut E J` is specified through the explicit numberings `eRV`, `eREq` of
`Hardness.ThreeLin.Regular.Numbering`. This file computes those numberings as arithmetic
formulas, so that the incidence table of `regOut` becomes: equation `e` has the three variable
numbers `slotN E J e 0`, `slotN E J e 1`, `slotN E J e 2` (`mem_vars_regOut_iff`), and its
right-hand side is that of raw equation `e` for a main equation and `0` otherwise
(`rhs_regOut`). The formulas only use the sizes `L = J.length`, `D = E.degree`, two constant
gadget tables `coreTab`, `padTab`, and the expander rotation on occurrence numbers `rotNum E J`
(the only non-local quantity).
-/

namespace Hardness.ThreeLin.RegFP

open UniqueGames.DKKMS Hardness.ThreeLin.Regular

noncomputable section

variable (E : ExpanderFamily) (J : RawThreeLin)

/-! ## The numberings as formulas -/

theorem eOcc_val (o : Occ J) : (eOcc J o : ℕ) = o.1 * 3 + o.2 := by
  simp [eOcc, finProdFinEquiv]; ring

theorem eqProd_val {α β : Type*} {a b : ℕ} (e₁ : α ≃ Fin a) (e₂ : β ≃ Fin b) (x : α) (y : β) :
    (eqProd e₁ e₂ (x, y) : ℕ) = e₁ x * b + e₂ y := by
  simp [eqProd, finProdFinEquiv]; ring

theorem eqSum_inl {α β : Type*} {a b : ℕ} (e₁ : α ≃ Fin a) (e₂ : β ≃ Fin b) (x : α) :
    (eqSum e₁ e₂ (.inl x) : ℕ) = e₁ x := by
  simp [eqSum]

theorem eqSum_inr {α β : Type*} {a b : ℕ} (e₁ : α ≃ Fin a) (e₂ : β ≃ Fin b) (y : β) :
    (eqSum e₁ e₂ (.inr y) : ℕ) = a + e₂ y := by
  simp [eqSum]

/-- Number of cloud variables (also of cycle cores and of cloud pads). -/
abbrev nZ : ℕ := J.length * 3 * (E.degree + 1)

theorem eCore_inl (o : Occ J) (a : Fin (E.degree + 1)) :
    (eCore E J (.inl (o, a)) : ℕ) = eOcc J o * (E.degree + 1) + a := by
  unfold eCore; erw [eqSum_inl, eqProd_val]; rfl

theorem eCore_inr (o : Occ J) (j : Fin E.degree) :
    (eCore E J (.inr (o, j)) : ℕ) = nZ E J + (eOcc J o * E.degree + j) := by
  unfold eCore; erw [eqSum_inr, eqProd_val]; rfl

theorem ePad_inl (o : Occ J) (a : Fin (E.degree + 1)) :
    (ePad E J (.inl (o, a)) : ℕ) = eOcc J o * (E.degree + 1) + a := by
  unfold ePad; erw [eqSum_inl, eqProd_val]; rfl

theorem ePad_inrl (o : Occ J) :
    (ePad E J (.inr (.inl o)) : ℕ) = nZ E J + eOcc J o := by
  unfold ePad; erw [eqSum_inr, eqSum_inl]

theorem ePad_inrr (g : CoreId E J) (k : Fin 5) (t : Fin 3) :
    (ePad E J (.inr (.inr (g, k, t))) : ℕ) =
      nZ E J + (J.length * 3 + (eCore E J g * 15 + (k * 3 + t))) := by
  unfold ePad; erw [eqSum_inr, eqSum_inr, eqProd_val, eqProd_val]
  simp only [Equiv.refl_apply, Fin.coe_cast]

theorem eRV_zv (o : Occ J) (a : Fin (E.degree + 1)) :
    (eRV E J (zv o a) : ℕ) = eOcc J o * (E.degree + 1) + a := by
  unfold eRV; erw [eqSum_inl, eqProd_val]; rfl

theorem eRV_cv (g : CoreId E J) (k : Fin 5) :
    (eRV E J (cv g k) : ℕ) = nZ E J + (eCore E J g * 5 + k) := by
  unfold eRV; erw [eqSum_inr, eqSum_inl, eqProd_val]; rfl

theorem eRV_pv (p : PadId E J) (k : Fin 13) :
    (eRV E J (pv p k) : ℕ) = nZ E J + (nCore E J * 5 + (ePad E J p * 13 + k)) := by
  unfold eRV; erw [eqSum_inr, eqSum_inr, eqProd_val]; rfl

theorem eREq_main (k : Fin J.length) : (eREq E J (.inl k) : ℕ) = k := by
  unfold eREq; erw [eqSum_inl]

theorem eREq_core (g : CoreId E J) (i : Fin 4) :
    (eREq E J (.inr (.inl (g, i))) : ℕ) = J.length + (eCore E J g * 4 + i) := by
  unfold eREq; erw [eqSum_inr, eqSum_inl, eqProd_val]; rfl

theorem eREq_pad (p : PadId E J) (i : Fin 22) :
    (eREq E J (.inr (.inr (p, i))) : ℕ) =
      J.length + (nCore E J * 4 + (ePad E J p * 22 + i)) := by
  unfold eREq; erw [eqSum_inr, eqSum_inr, eqProd_val]; rfl


/-! ## The formulas -/

/-- The expander rotation on occurrence numbers (`3 k + p`) and labels; `(0, 0)` outside the
range. -/
def rotNum (o j : ℕ) : ℕ × ℕ :=
  if h : o < J.length * 3 ∧ j < E.degree then
    ((eOcc J (rotOcc E J ((eOcc J).symm ⟨o, h.1⟩, ⟨j, h.2⟩)).1 : ℕ),
      ((rotOcc E J ((eOcc J).symm ⟨o, h.1⟩, ⟨j, h.2⟩)).2 : ℕ))
  else (0, 0)

theorem rotNum_eOcc (o : Occ J) (j : Fin E.degree) :
    rotNum E J (eOcc J o) j = ((eOcc J (rotOcc E J (o, j)).1 : ℕ), ((rotOcc E J (o, j)).2 : ℕ)) := by
  have h : (eOcc J o : ℕ) < J.length * 3 ∧ (j : ℕ) < E.degree := ⟨(eOcc J o).2, j.2⟩
  rw [rotNum, dif_pos h]
  simp

/-- Private core variable `k` of core gadget number `g`. -/
def cvN (g k : ℕ) : ℕ := nZ E J + (g * 5 + k)

/-- Private pad variable `k` of pad number `p`. -/
def pvN (p k : ℕ) : ℕ := nZ E J + (nCore E J * 5 + (p * 13 + k))

/-- The variable number of the first endpoint of core gadget number `c`. -/
def xN (c : ℕ) : ℕ :=
  if c < nZ E J then c
  else (c - nZ E J) / E.degree * (E.degree + 1) + ((c - nZ E J) % E.degree + 1)

/-- The variable number of the second endpoint of core gadget number `c`. -/
def yN (c : ℕ) : ℕ :=
  if c < nZ E J then
    c / (E.degree + 1) * (E.degree + 1) + (c % (E.degree + 1) + 1) % (E.degree + 1)
  else
    (rotNum E J ((c - nZ E J) / E.degree) ((c - nZ E J) % E.degree)).1 * (E.degree + 1) +
      ((rotNum E J ((c - nZ E J) / E.degree) ((c - nZ E J) % E.degree)).2 + 1)

/-- Local variable `code` (`0 = x`, `1 = y`, `k + 2` private) of core gadget number `c`. -/
def coreSlotN (c code : ℕ) : ℕ :=
  if code = 0 then xN E J c else if code = 1 then yN E J c else cvN E J c (code - 2)

/-- The interface variable of pad number `p`. -/
def ifaceN (p : ℕ) : ℕ :=
  if p < nZ E J then p
  else if p < nZ E J + J.length * 3 then (p - nZ E J) * (E.degree + 1)
  else cvN E J ((p - (nZ E J + J.length * 3)) / 15) ((p - (nZ E J + J.length * 3)) % 15 / 3)

/-- Local variable `code` (`0` interface, `k + 1` private) of pad number `p`. -/
def padSlotN (p code : ℕ) : ℕ :=
  if code = 0 then ifaceN E J p else pvN E J p (code - 1)

/-- Codes of the core's local variables. -/
def codeC : CoreLoc → ℕ
  | .inl false => 0
  | .inl true => 1
  | .inr k => k + 2

/-- Codes of the pad's local variables. -/
def codeP : PadLoc → ℕ
  | none => 0
  | some k => k + 1

/-- The core equations `coreEqs`, as codes `codeC`, three per equation. -/
def coreTab : List ℕ := [0, 2, 3, 1, 4, 5, 2, 4, 6, 3, 5, 6]

/-- The pad equations `padEqs`, as codes `codeP`, three per equation. -/
def padTab : List ℕ :=
  [4, 12, 6, 1, 3, 5, 9, 8, 2, 7, 13, 10, 11, 9, 3, 12, 2, 10, 6, 7, 8, 13, 4, 5, 11, 1, 10,
    9, 1, 13, 7, 5, 12, 2, 3, 4, 8, 11, 4, 6, 1, 2, 11, 5, 6, 3, 10, 8, 13, 12, 0, 6, 13, 3,
    9, 7, 4, 9, 5, 10, 2, 7, 11, 8, 12, 1]

/-- The `s`-th variable of a three-variable equation. -/
def tslot {V : Type*} (t : Tri V) (s : Fin 3) : V := ![t.a, t.b, t.c] s

theorem tslot_map {V W : Type*} (f : V → W) (t : Tri V) (s : Fin 3) :
    tslot (t.map f) s = f (tslot t s) := by
  fin_cases s <;> rfl

theorem coreTab_eq (i : Fin 4) (s : Fin 3) :
    coreTab.getD (i * 3 + s) 0 = codeC (tslot (coreEqs i) s) := by
  revert i s; decide

theorem padTab_eq (i : Fin 22) (s : Fin 3) :
    padTab.getD (i * 3 + s) 0 = codeP (tslot (padEqs i) s) := by
  revert i s; decide

/-- The variable number of the `s`-th variable of equation number `e`, by the formulas above: a
main equation, a core equation (read from `coreTab`) or a pad equation (read from `padTab`). -/
def slotN (e s : ℕ) : ℕ :=
  if e < J.length then (e * 3 + s) * (E.degree + 1)
  else if e - J.length < nCore E J * 4 then
    coreSlotN E J ((e - J.length) / 4) (coreTab.getD ((e - J.length) % 4 * 3 + s) 0)
  else
    padSlotN E J ((e - J.length - nCore E J * 4) / 22)
      (padTab.getD ((e - J.length - nCore E J * 4) % 22 * 3 + s) 0)

/-! ## The formulas agree with the numbering -/

theorem eOcc_lt (o : Occ J) : (eOcc J o : ℕ) < J.length * 3 := (eOcc J o).2

theorem eCore_lt (g : CoreId E J) : (eCore E J g : ℕ) < nCore E J := (eCore E J g).2

theorem div_aux {q r D : ℕ} (h : r < D) : (q * D + r) / D = q := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add]

theorem mod_aux {q r D : ℕ} (h : r < D) : (q * D + r) % D = r := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

theorem coreEmb_num (g : CoreId E J) (l : CoreLoc) :
    (eRV E J (coreEmb E J g l) : ℕ) = coreSlotN E J (eCore E J g) (codeC l) := by
  have hD := E.degree_pos
  rcases l with (_ | _) | k
  · -- x endpoint
    simp only [coreEmb, codeC, coreSlotN, if_true]
    rcases g with ⟨o, a⟩ | ⟨o, j⟩
    · simp only [xEnd]
      rw [eRV_zv, eCore_inl, xN, if_pos]
      have := eOcc_lt J o
      have ha := a.2
      simp only [nZ]
      nlinarith
    · simp only [xEnd]
      rw [eRV_zv, eCore_inr, xN, if_neg (by omega)]
      have hj := j.2
      simp only [Fin.val_succ, Nat.add_sub_cancel_left]
      rw [div_aux hj, mod_aux hj]
  · -- y endpoint
    simp only [coreEmb, codeC, coreSlotN, one_ne_zero, if_false, if_true]
    rcases g with ⟨o, a⟩ | ⟨o, j⟩
    · simp only [yEnd]
      rw [eRV_zv, eCore_inl, yN, if_pos]
      · have ha := a.2
        rw [Nat.mul_comm (eOcc J o : ℕ), Nat.mul_add_div (by omega), Nat.div_eq_of_lt ha,
          Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
        simp only [Nat.add_zero]
        rw [Nat.mul_comm (E.degree + 1)]
        congr 1
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < E.degree + 1)]
      · have := eOcc_lt J o
        have ha := a.2
        simp only [nZ]
        nlinarith
    · simp only [yEnd]
      rw [eRV_zv, eCore_inr, yN, if_neg (by omega)]
      have hj := j.2
      simp only [Nat.add_sub_cancel_left]
      rw [div_aux hj, mod_aux hj, rotNum_eOcc]
      simp [Fin.val_succ]
  · show _ = coreSlotN E J _ (k + 2)
    simp only [coreEmb]
    rw [coreSlotN, if_neg (by omega), if_neg (by omega), eRV_cv, cvN, Nat.add_sub_cancel]

theorem padEmb_num (p : PadId E J) (l : PadLoc) :
    (eRV E J (padEmb E J p l) : ℕ) = padSlotN E J (ePad E J p) (codeP l) := by
  rcases l with _ | k
  · simp only [padEmb, codeP, padSlotN, if_true]
    rcases p with ⟨o, a⟩ | o | ⟨g, k, t⟩
    · simp only [padIface]
      rw [eRV_zv, ePad_inl, ifaceN, if_pos]
      have := eOcc_lt J o
      have ha := a.2
      simp only [nZ]
      nlinarith
    · simp only [padIface]
      have := eOcc_lt J o
      rw [eRV_zv, ePad_inrl, ifaceN, if_neg (by omega), if_pos (by omega)]
      simp
    · simp only [padIface]
      rw [eRV_cv, ePad_inrr, ifaceN, if_neg (by omega), if_neg (by omega), cvN]
      have hk := k.2
      have ht := t.2
      rw [show nZ E J + (J.length * 3 + ((eCore E J g : ℕ) * 15 + (k * 3 + t))) -
          (nZ E J + J.length * 3) = (eCore E J g : ℕ) * 15 + (k * 3 + t) by omega,
        div_aux (by omega), mod_aux (by omega), div_aux ht]
  · show _ = padSlotN E J _ (k + 1)
    simp only [padEmb]
    rw [padSlotN, if_neg (by omega), eRV_pv, pvN, Nat.add_sub_cancel]

theorem nCore_eq : nCore E J = nZ E J + J.length * 3 * E.degree := rfl

/-- The formula `slotN` computes the numbering: the `s`-th variable of equation `x` has number
`slotN E J (eREq E J x) s`. -/
theorem slotN_eq (x : REq E J) (s : Fin 3) :
    (eRV E J (tslot (eqn E J x) s) : ℕ) = slotN E J (eREq E J x) s := by
  rcases x with k | ⟨g, i⟩ | ⟨p, i⟩
  · rw [eREq_main, slotN, if_pos k.2]
    simp only [eqn, mainEq]
    fin_cases s <;> simp [tslot, eRV_zv, eOcc_val]
  · simp only [eqn]
    rw [tslot_map, coreEmb_num, eREq_core, slotN, if_neg (by omega), if_pos]
    · have hi := i.2
      simp only [Nat.add_sub_cancel_left]
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hi, coreTab_eq]
    · have := eCore_lt E J g
      have hi := i.2
      omega
  · simp only [eqn]
    rw [tslot_map, padEmb_num, eREq_pad, slotN, if_neg (by omega), if_neg (by omega)]
    have hi := i.2
    simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hi, padTab_eq]


/-! ## The table of `regOut` -/

theorem regOut_n : (regOut E J).n = nRV E J := rfl
theorem regOut_m : (regOut E J).m = nREq E J := rfl

/-- Variables per raw equation. -/
def cRV (d : ℕ) : ℕ := 3 * (d + 1) + ((3 * (d + 1) + 3 * d) * 5 +
  (3 * (d + 1) + (3 + (3 * (d + 1) + 3 * d) * (5 * 3))) * 13)

/-- Equations per raw equation. -/
def cEq (d : ℕ) : ℕ := 1 + ((3 * (d + 1) + 3 * d) * 4 +
  (3 * (d + 1) + (3 + (3 * (d + 1) + 3 * d) * (5 * 3))) * 22)

/-- Core gadgets per raw equation. -/
def cCore (d : ℕ) : ℕ := 3 * (d + 1) + 3 * d

theorem nRV_eq : nRV E J = J.length * cRV E.degree := by
  simp only [nRV, nPad, nCore, cRV]; ring

theorem nREq_eq : nREq E J = J.length * cEq E.degree := by
  simp only [nREq, nPad, nCore, cEq]; ring

theorem nCore_eq' : nCore E J = J.length * cCore E.degree := by
  simp only [nCore, cCore]; ring

open Classical in
/-- The variables of equation `e` of `regOut E J` are the numbers `slotN E J e s`, `s < 3`. -/
theorem mem_vars_regOut_iff (e : Fin (nREq E J)) (i : Fin (nRV E J)) :
    i ∈ (regOut E J).inst.vars e ↔
      (i : ℕ) = slotN E J e 0 ∨ (i : ℕ) = slotN E J e 1 ∨ (i : ℕ) = slotN E J e 2 := by
  change i ∈ (eqn E J ((eREq E J).symm e)).vars.map (eRV E J).toEmbedding ↔ _
  rw [Finset.mem_map_equiv, Tri.mem_vars]
  have h := fun s => slotN_eq E J ((eREq E J).symm e) s
  rw [Equiv.apply_symm_apply] at h
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp only [tslot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  rw [← h0, ← h1, ← h2, Equiv.symm_apply_eq, Equiv.symm_apply_eq, Equiv.symm_apply_eq,
    Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]

/-- The right-hand side of equation `e` of `regOut E J` is that of raw equation `e` when
`e < J.length` (a main equation), and `0` otherwise. -/
theorem rhs_regOut (e : Fin (regOut E J).m) :
    decide ((regOut E J).inst.rhs e = 1) =
      if h : (e : ℕ) < J.length then (J.get ⟨e, h⟩).2.2.2 else false := by
  change decide ((eqn E J ((eREq E J).symm e)).r = 1) = _
  obtain ⟨x, rfl⟩ := (eREq E J).surjective e
  rw [Equiv.symm_apply_apply]
  rcases x with k | ⟨g, i⟩ | ⟨p, i⟩
  · rw [dif_pos (by rw [eREq_main]; exact k.2)]
    simp only [eqn, mainEq]
    have : (⟨(eREq E J (.inl k) : ℕ), by rw [eREq_main]; exact k.2⟩ : Fin J.length) = k :=
      Fin.ext (eREq_main E J k)
    rw [this]
    by_cases h : (J.get k).2.2.2 = true <;> simp [h]
  · rw [dif_neg (by rw [eREq_core]; omega)]
    simp only [eqn, Tri.map, core_rhs]
    decide
  · rw [dif_neg (by rw [eREq_pad]; omega)]
    simp only [eqn, Tri.map, pad_rhs]
    decide

end

end Hardness.ThreeLin.RegFP
