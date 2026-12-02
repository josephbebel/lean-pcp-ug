import Hardness.ThreeLin.Basic
import Hardness.ThreeLin.Regular.Gadget
import Hardness.ThreeLin.Regular.Expander

/-!
# The regularized instance

Given an expander family `E` (degree `d`) and a raw instance `J` with `m` equations, this file
builds a `3`-Lin instance in which every variable occurs in exactly five equations:

* every **occurrence** `o = (k, p)` (equation `k`, position `p`) gets a *cloud* of `d + 1`
  variables `z o a`; `z o 0` replaces the occurrence in the main equation `k`;
* the cloud is closed into a **cycle** of equality cores `z o a ~ z o (a+1)`;
* the occurrences of one raw variable `v` carry the expander of `E` on `cV v` vertices; dart
  `(o, j)` gets an equality core `z o (j+1) ~ z o' (j'+1)` where `(o', j') = rotOcc (o, j)`;
* pads bring every non-pad variable to degree exactly `5`: `z o a` gets one pad, `z o 0` one
  more, and each private core variable three.

The equality core and the pad are the gadgets of `Hardness.ThreeLin.Regular.Gadget`.  Variable and
equation index types are sums and products of finite types, so `Fintype` instances are inferred.
Everything here is classical (the occurrence numbering uses `Fintype.equivFin`); a polynomial-time
writer only has to output an isomorphic copy.
-/

namespace Hardness.ThreeLin.Regular


noncomputable section

variable (E : ExpanderFamily) (J : RawThreeLin)

/-- Occurrences: equation index and position. -/
abbrev Occ := Fin J.length × Fin 3

/-- The raw variable at an occurrence. -/
def var (o : Occ J) : ℕ :=
  ![(J.get o.1).1, (J.get o.1).2.1, (J.get o.1).2.2.1] o.2

/-- The occurrences of raw variable `v`. -/
abbrev OccV (v : ℕ) := {o : Occ J // var J o = v}

/-- The number of occurrences of `v`. -/
abbrev cV (v : ℕ) : ℕ := Fintype.card (OccV J v)

/-- The positions (`3 k + p`) of the occurrences of `v`. -/
def occPos (v : ℕ) : Finset (Fin (J.length * 3)) :=
  Finset.univ.filter fun q => var J (finProdFinEquiv.symm q) = v

theorem card_occPos (v : ℕ) : (occPos J v).card = cV J v := by
  unfold occPos cV
  rw [Fintype.card_subtype]
  refine Finset.card_bij (fun q _ => finProdFinEquiv.symm q) ?_ ?_ ?_
  · intro q hq; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hq).2⟩
  · intro q _ q' _ h; exact finProdFinEquiv.symm.injective h
  · intro o ho
    refine ⟨finProdFinEquiv o, ?_, Equiv.symm_apply_apply _ _⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [Equiv.symm_apply_apply]
    exact (Finset.mem_filter.1 ho).2

/-- **The numbering of the occurrences of `v`**: an occurrence's rank, by position `3 k + p`, among
the occurrences of `v`.  This is an explicit numbering that a polynomial-time writer can
compute. -/
def eV (v : ℕ) : OccV J v ≃ Fin (cV J v) :=
  ((finProdFinEquiv.subtypeEquiv (p := fun o : Occ J => var J o = v)
      (q := fun q => q ∈ occPos J v) (fun o => by
        simp only [occPos, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.symm_apply_apply]))).trans
    ((occPos J v).orderIsoOfFin (card_occPos J v)).symm.toEquiv

/-- The family expander on the occurrences of `v`, as a rotation map. -/
def rotAt (v : ℕ) (x : OccV J v) (j : Fin E.degree) : OccV J v × Fin E.degree :=
  let p := E.rot (cV J v) (eV J v x, j)
  ((eV J v).symm p.1, p.2)

theorem rotAt_involutive (v : ℕ) (x : OccV J v) (j : Fin E.degree) :
    rotAt E J v (rotAt E J v x j).1 (rotAt E J v x j).2 = (x, j) := by
  simp only [rotAt, Equiv.apply_symm_apply, Prod.mk.eta]
  rw [E.rot_involutive]
  simp

/-- The expander rotation on darts `(occurrence, label)`. -/
def rotOcc (δ : Occ J × Fin E.degree) : Occ J × Fin E.degree :=
  ((rotAt E J (var J δ.1) ⟨δ.1, rfl⟩ δ.2).1.1, (rotAt E J (var J δ.1) ⟨δ.1, rfl⟩ δ.2).2)

theorem var_rotOcc (δ : Occ J × Fin E.degree) : var J (rotOcc E J δ).1 = var J δ.1 :=
  (rotAt E J (var J δ.1) ⟨δ.1, rfl⟩ δ.2).1.2

theorem rotAt_var (v : ℕ) (x : OccV J v) (j : Fin E.degree) :
    (rotAt E J (var J x.1) ⟨x.1, rfl⟩ j).1.1 = (rotAt E J v x j).1.1 ∧
      (rotAt E J (var J x.1) ⟨x.1, rfl⟩ j).2 = (rotAt E J v x j).2 := by
  obtain ⟨o, rfl⟩ := x
  exact ⟨rfl, rfl⟩

theorem rotOcc_eq (v : ℕ) (x : OccV J v) (j : Fin E.degree) :
    rotOcc E J (x.1, j) = ((rotAt E J v x j).1.1, (rotAt E J v x j).2) := by
  have := rotAt_var E J v x j
  simp only [rotOcc]
  rw [this.1, this.2]

theorem rotOcc_involutive : Function.Involutive (rotOcc E J) := by
  intro δ
  set v := var J δ.1
  have h1 := rotOcc_eq E J v ⟨δ.1, rfl⟩ δ.2
  rw [h1]
  have h2 := rotOcc_eq E J v (rotAt E J v ⟨δ.1, rfl⟩ δ.2).1 (rotAt E J v ⟨δ.1, rfl⟩ δ.2).2
  rw [h2, rotAt_involutive]

/-! ## Variables and equations -/

/-- Core gadgets: cycle edges `(o, a)` and darts `(o, j)`. -/
abbrev CoreId := (Occ J × Fin (E.degree + 1)) ⊕ (Occ J × Fin E.degree)

/-- Pads: one per cloud variable, one more per `z o 0`, three per private core variable. -/
abbrev PadId := (Occ J × Fin (E.degree + 1)) ⊕ Occ J ⊕ (CoreId E J × Fin 5 × Fin 3)

/-- Variables: cloud variables, private core variables, private pad variables. -/
abbrev RV := (Occ J × Fin (E.degree + 1)) ⊕ (CoreId E J × Fin 5) ⊕ (PadId E J × Fin 13)

/-- Equations: main equations, core equations, pad equations. -/
abbrev REq := Fin J.length ⊕ (CoreId E J × Fin 4) ⊕ (PadId E J × Fin 22)

variable {E J}

/-- Cloud variable. -/
abbrev zv (o : Occ J) (a : Fin (E.degree + 1)) : RV E J := .inl (o, a)

/-- Private core variable. -/
abbrev cv (g : CoreId E J) (k : Fin 5) : RV E J := .inr (.inl (g, k))

/-- Private pad variable. -/
abbrev pv (p : PadId E J) (k : Fin 13) : RV E J := .inr (.inr (p, k))

variable (E J)

/-- First endpoint of a core gadget. -/
def xEnd : CoreId E J → RV E J
  | .inl (o, a) => zv o a
  | .inr (o, j) => zv o j.succ

/-- Second endpoint of a core gadget. -/
def yEnd : CoreId E J → RV E J
  | .inl (o, a) => zv o (a + 1)
  | .inr (o, j) => zv (rotOcc E J (o, j)).1 (rotOcc E J (o, j)).2.succ

/-- Embedding of a core gadget's local variables. -/
def coreEmb (g : CoreId E J) : CoreLoc → RV E J
  | .inl false => xEnd E J g
  | .inl true => yEnd E J g
  | .inr k => cv g k

/-- The variable a pad is attached to. -/
def padIface : PadId E J → RV E J
  | .inl (o, a) => zv o a
  | .inr (.inl o) => zv o 0
  | .inr (.inr (g, k, _)) => cv g k

/-- Embedding of a pad's local variables. -/
def padEmb (p : PadId E J) : PadLoc → RV E J
  | none => padIface E J p
  | some k => pv p k

/-- The main equation replacing raw equation `k`. -/
def mainEq (k : Fin J.length) : Tri (RV E J) :=
  ⟨zv (k, 0) 0, zv (k, 1) 0, zv (k, 2) 0, if (J.get k).2.2.2 then 1 else 0⟩

/-- All equations. -/
def eqn : REq E J → Tri (RV E J)
  | .inl k => mainEq E J k
  | .inr (.inl (g, i)) => (coreEqs i).map (coreEmb E J g)
  | .inr (.inr (p, i)) => (padEqs i).map (padEmb E J p)

end

end Hardness.ThreeLin.Regular
