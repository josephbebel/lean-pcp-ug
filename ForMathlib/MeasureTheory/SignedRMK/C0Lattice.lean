import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Order.Lattice
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Lattice structure on `C₀(X,ℝ)`

Mathlib defines `C₀(X,β)` as continuous maps vanishing at infinity, but does not provide the
pointwise lattice structure. This file adds the instances and lemmas used by the functional
Jordan decomposition in the signed Riesz–Markov–Kakutani theorem.
-/

open scoped ZeroAtInfty

namespace ForMathlib

noncomputable section

namespace SignedRMK

open Filter

variable {X : Type*} [TopologicalSpace X]

instance instSubC0BanachLattice : Sub (C₀(X, ℝ)) := ZeroAtInftyContinuousMap.instSub
instance instAddGroupC0BanachLattice : AddGroup (C₀(X, ℝ)) :=
  ZeroAtInftyContinuousMap.instAddGroup
instance instNormedAddCommGroupC0BanachLattice : NormedAddCommGroup (C₀(X, ℝ)) :=
  ZeroAtInftyContinuousMap.instNormedAddCommGroup
instance instNormedSpaceC0BanachLattice : NormedSpace ℝ (C₀(X, ℝ)) :=
  ZeroAtInftyContinuousMap.instNormedSpace

namespace C0Lattice

-- We only need this for `β = ℝ`.

instance : Max (C₀(X, ℝ)) where
  max f g :=
    { toContinuousMap := ⟨fun x => max (f x) (g x), by
        simpa [ContinuousMap.coe_mk] using (f.continuous.max g.continuous)⟩
      zero_at_infty' := by
        have hf : Tendsto f (cocompact X) (nhds (0 : ℝ)) := by simpa using f.zero_at_infty'
        have hg : Tendsto g (cocompact X) (nhds (0 : ℝ)) := by simpa using g.zero_at_infty'
        simpa using hf.max hg }

instance : Min (C₀(X, ℝ)) where
  min f g :=
    { toContinuousMap := ⟨fun x => min (f x) (g x), by
        simpa [ContinuousMap.coe_mk] using (f.continuous.min g.continuous)⟩
      zero_at_infty' := by
        have hf : Tendsto f (cocompact X) (nhds (0 : ℝ)) := by simpa using f.zero_at_infty'
        have hg : Tendsto g (cocompact X) (nhds (0 : ℝ)) := by simpa using g.zero_at_infty'
        simpa using hf.min hg }

@[simp] lemma max_apply (f g : C₀(X, ℝ)) (x : X) : (max f g) x = max (f x) (g x) := rfl
@[simp] lemma min_apply (f g : C₀(X, ℝ)) (x : X) : (min f g) x = min (f x) (g x) := rfl

@[simp] lemma sup_apply (f g : C₀(X, ℝ)) (x : X) : (f ⊔ g) x = max (f x) (g x) := rfl
@[simp] lemma inf_apply (f g : C₀(X, ℝ)) (x : X) : (f ⊓ g) x = min (f x) (g x) := rfl

instance : Lattice (C₀(X, ℝ)) := by
  classical
  refine Lattice.mk'
    (sup_comm := ?_) (sup_assoc := ?_) (inf_comm := ?_) (inf_assoc := ?_)
    (sup_inf_self := ?_) (inf_sup_self := ?_)
  · intro a b
    ext x
    simp [max_comm]
  · intro a b c
    ext x
    simp [max_assoc]
  · intro a b
    ext x
    simp [min_comm]
  · intro a b c
    ext x
    simp [min_assoc]
  · intro a b
    ext x
    simp
  · intro a b
    ext x
    simp

theorem le_iff_forall (f g : C₀(X, ℝ)) : f ≤ g ↔ ∀ x, f x ≤ g x := by
  constructor
  · intro h x
    have hsup : f ⊔ g = g := sup_eq_right.2 h
    have : max (f x) (g x) = g x := by simpa using congrArg (fun h => h x) hsup
    exact (max_eq_right_iff).1 this
  · intro h
    -- use `sup_eq_right` and pointwise `max_eq_right`
    have hsup : f ⊔ g = g := by
      ext x
      simp [max_eq_right (h x)]
    exact (sup_eq_right.1 hsup)

@[simp] theorem abs_apply (f : C₀(X, ℝ)) (x : X) : |f| x = |f x| := by
  rfl

instance : HasSolidNorm (C₀(X, ℝ)) where
  solid {f g} hfg := by
    -- Reduce to the corresponding statement for bounded continuous functions via `toBCF`.
    have hfg' : |f.toBCF| ≤ |g.toBCF| := by
      intro x
      have : |f| x ≤ |g| x := (le_iff_forall (X := X) (|f|) (|g|)).1 hfg x
      simpa using this
    -- apply the solid norm property on `X →ᵇ ℝ`
    simpa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using
      (HasSolidNorm.solid (α := BoundedContinuousFunction X ℝ) hfg')

instance : IsOrderedAddMonoid (C₀(X, ℝ)) where
  add_le_add_left a b hab c := by
    refine (le_iff_forall (X := X) (a + c) (b + c)).2 ?_
    intro x
    have hab' : a x ≤ b x := (le_iff_forall (X := X) a b).1 hab x
    simpa [Pi.add_apply] using add_le_add_right hab' (c x)

end C0Lattice

end SignedRMK

end
end ForMathlib
