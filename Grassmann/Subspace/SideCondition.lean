import Grassmann.Subspace.LocalFun

/-!
# Side conditions and `(H,h)`-extensions

This file formalizes the two definitions opening Section 2.1 (preliminaries) of
Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a Proof of the 2-to-1 Games Conjecture?*.

* A **side condition** is a pair `(H, h)` with `H ⊆ X` a subspace and `h : H → F₂` linear.
  A linear function `f : Y → F₂` with `H ⊆ Y` *respects* `(H,h)` when `f|_H = h`.  Side
  conditions arise in the reduction as the equations of the source `3`-Lin instance.

* **The `(H,h)`-extension.**  If `L ∩ H = {0}` then every linear `f : L → F₂` extends
  *uniquely* to a linear function on `L + H` respecting `(H,h)`; the extension is
  `f̃(x + y) = f(x) + h(y)`.

The extension is `LinearMap.ofIsCompl` applied inside `↥(L ⊔ H)`: the hypothesis `L ⊓ H = ⊥`
makes the copies of `L` and `H` inside `↥(L ⊔ H)` (`traceIn`) complementary.
-/

noncomputable section

namespace Grassmann

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V]

/-! ## Side conditions -/

/-- A side condition `(H, h)`: a subspace `H ⊆ X` together with a linear function on it.  The
paper's dimension restriction `dim H ≤ n/2` is a hypothesis of the lemmas that need it, not
part of the data. -/
structure SideCondition (V : Type u) [AddCommGroup V] [Module F2 V] where
  /-- The subspace on which values are prescribed. -/
  H : Submodule F2 V
  /-- The prescribed values. -/
  h : LocalFun H

/-- `f : Y → F₂` respects the side condition `(H,h)` when `f|_H = h`. -/
def SideCondition.Respects (sc : SideCondition V) {Y : Submodule F2 V} (hHY : sc.H ≤ Y)
    (f : LocalFun Y) : Prop :=
  resLE hHY f = sc.h

theorem SideCondition.respects_iff (sc : SideCondition V) {Y : Submodule F2 V}
    (hHY : sc.H ≤ Y) (f : LocalFun Y) :
    sc.Respects hHY f ↔ ∀ x : sc.H, f ⟨(x : V), hHY x.2⟩ = sc.h x := by
  constructor
  · intro hf x
    exact congrArg (fun g : LocalFun sc.H => g x) hf
  · intro hf
    ext x
    simpa using hf x

/-! ## Complementarity inside `L ⊔ H` -/

/-- The copy of a subspace `L` inside the subspace `W`, as a submodule of `↥W` (the preimage of
`L` under the inclusion `W → V`). -/
abbrev traceIn (L W : Submodule F2 V) : Submodule F2 W :=
  L.comap W.subtype

/-- If `L ∩ H = {0}` then, inside `L + H`, the traced copies of `L` and `H` are complementary.
This is the structural content of the paper's "unique way to write `z = x + y`". -/
theorem isCompl_traceIn_sup {L H : Submodule F2 V} (hdisj : L ⊓ H = ⊥) :
    IsCompl (traceIn L (L ⊔ H)) (traceIn H (L ⊔ H)) := by
  constructor
  · rw [disjoint_iff, ← Submodule.comap_inf, hdisj]
    ext x
    simp
  · rw [codisjoint_iff]
    ext x
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 x.2
    have hymem : y ∈ L ⊔ H := Submodule.mem_sup_left hy
    have hzmem : z ∈ L ⊔ H := Submodule.mem_sup_right hz
    have hx : x = (⟨y, hymem⟩ : (L ⊔ H : Submodule F2 V)) + ⟨z, hzmem⟩ := by
      apply Subtype.ext
      simpa using hyz.symm
    rw [hx]
    exact Submodule.add_mem_sup hy hz

/-! ## The `(H,h)`-extension -/

variable {L H : Submodule F2 V}

/-- The `(H,h)`-extension of `f : L → F₂` to `L + H`, defined
when `L ∩ H = {0}`.  It is the unique linear function on `L + H` restricting to `f` on `L` and
to `h` on `H`; concretely `f̃(x + y) = f x + h y`. -/
def extend (hdisj : L ⊓ H = ⊥) (f : LocalFun L) (h : LocalFun H) : LocalFun (L ⊔ H) :=
  LinearMap.ofIsCompl (isCompl_traceIn_sup hdisj)
    (f ∘ₗ (Submodule.comapSubtypeEquivOfLe (le_sup_left : L ≤ L ⊔ H)).toLinearMap)
    (h ∘ₗ (Submodule.comapSubtypeEquivOfLe (le_sup_right : H ≤ L ⊔ H)).toLinearMap)

@[simp] theorem extend_restrict_left (hdisj : L ⊓ H = ⊥) (f : LocalFun L) (h : LocalFun H) :
    resLE (le_sup_left : L ≤ L ⊔ H) (extend hdisj f h) = f := by
  ext x
  have hmem : (x : V) ∈ L ⊔ H := (le_sup_left : L ≤ L ⊔ H) x.2
  have := LinearMap.ofIsCompl_apply_left (isCompl_traceIn_sup hdisj)
    (φ := f ∘ₗ (Submodule.comapSubtypeEquivOfLe (le_sup_left : L ≤ L ⊔ H)).toLinearMap)
    (ψ := h ∘ₗ (Submodule.comapSubtypeEquivOfLe (le_sup_right : H ≤ L ⊔ H)).toLinearMap)
    (⟨⟨(x : V), hmem⟩, x.2⟩ : traceIn L (L ⊔ H))
  simpa [extend, Submodule.comapSubtypeEquivOfLe] using this

@[simp] theorem extend_restrict_right (hdisj : L ⊓ H = ⊥) (f : LocalFun L) (h : LocalFun H) :
    resLE (le_sup_right : H ≤ L ⊔ H) (extend hdisj f h) = h := by
  ext x
  have hmem : (x : V) ∈ L ⊔ H := (le_sup_right : H ≤ L ⊔ H) x.2
  have := LinearMap.ofIsCompl_apply_right (isCompl_traceIn_sup hdisj)
    (φ := f ∘ₗ (Submodule.comapSubtypeEquivOfLe (le_sup_left : L ≤ L ⊔ H)).toLinearMap)
    (ψ := h ∘ₗ (Submodule.comapSubtypeEquivOfLe (le_sup_right : H ≤ L ⊔ H)).toLinearMap)
    (⟨⟨(x : V), hmem⟩, x.2⟩ : traceIn H (L ⊔ H))
  simpa [extend, Submodule.comapSubtypeEquivOfLe] using this

/-- The `(H,h)`-extension respects the side condition, by construction. -/
theorem extend_respects (sc : SideCondition V) (hdisj : L ⊓ sc.H = ⊥) (f : LocalFun L) :
    sc.Respects (le_sup_right : sc.H ≤ L ⊔ sc.H) (extend hdisj f sc.h) :=
  extend_restrict_right hdisj f sc.h

/-- Uniqueness of the `(H,h)`-extension: any linear function on `L + H` restricting
to `f` on `L` and to `h` on `H` *is* the `(H,h)`-extension. -/
theorem eq_extend (hdisj : L ⊓ H = ⊥) (f : LocalFun L) (h : LocalFun H)
    (F : LocalFun (L ⊔ H)) (hFL : resLE (le_sup_left : L ≤ L ⊔ H) F = f)
    (hFH : resLE (le_sup_right : H ≤ L ⊔ H) F = h) :
    F = extend hdisj f h := by
  subst hFL
  subst hFH
  refine (LinearMap.ofIsCompl_eq (isCompl_traceIn_sup hdisj) ?_ ?_).symm
  · intro u
    rfl
  · intro u
    rfl

/-- Two linear functions on `L + H` agreeing on `L` and on `H` are equal. -/
theorem eq_of_restrict_eq (hdisj : L ⊓ H = ⊥) (F G : LocalFun (L ⊔ H))
    (hL : resLE (le_sup_left : L ≤ L ⊔ H) F = resLE (le_sup_left : L ≤ L ⊔ H) G)
    (hH : resLE (le_sup_right : H ≤ L ⊔ H) F = resLE (le_sup_right : H ≤ L ⊔ H) G) :
    F = G := by
  rw [eq_extend hdisj _ _ F rfl rfl, eq_extend hdisj _ _ G rfl rfl, hL, hH]

end Grassmann
