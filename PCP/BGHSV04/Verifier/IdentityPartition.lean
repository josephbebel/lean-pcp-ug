import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# The finite partition used by the Edge Consistency and Identity tests

Remark 6.16 of *Robust PCPs of Proximity* allows the Edge Consistency and Identity tests to use
any partition of `F^m` into sets of size `|F|`. This file makes one such partition explicit:
writing the ambient space as `Fin (m + 1) → F`, fix the first `m` coordinates and leave the last
coordinate free. The fibers have `|F|` elements, are pairwise disjoint, and cover the space.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- The first `m` coordinates of a point of `F^(m+1)`. -/
def lastCoordinatePrefix {F : Type*} {m : ℕ} (x : Fin (m + 1) → F) : Fin m → F :=
  fun i => x i.castSucc

/-- The fiber over `a ∈ F^m`: the points of `F^(m+1)` whose first `m` coordinates are `a`. -/
def lastCoordinateFiber {F : Type*} {m : ℕ} (a : Fin m → F) : Set (Fin (m + 1) → F) :=
  {x | lastCoordinatePrefix x = a}

noncomputable instance lastCoordinateFiberFintype
    {F : Type*} [Fintype F] {m : ℕ} (a : Fin m → F) :
    Fintype (lastCoordinateFiber a) :=
  Fintype.ofInjective (fun x : lastCoordinateFiber a => x.1) Subtype.val_injective

/-- The fiber over `a` is parametrized by its last coordinate. -/
def lastCoordinateFiberEquiv {F : Type*} {m : ℕ} (a : Fin m → F) :
    F ≃ lastCoordinateFiber a :=
  { toFun := fun t =>
      ⟨Fin.lastCases t a, by
        funext i
        simp [lastCoordinatePrefix]⟩
    invFun := fun x => x.1 (Fin.last m)
    left_inv := by
      intro t
      simp
    right_inv := by
      intro x
      apply Subtype.ext
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · have hprefix : lastCoordinatePrefix x.1 = a := x.2
        simpa [lastCoordinatePrefix] using (congrFun hprefix j).symm }

theorem lastCoordinateFiber_card
    {F : Type*} [Fintype F] {m : ℕ} (a : Fin m → F) :
    Fintype.card (lastCoordinateFiber a) = Fintype.card F := by
  exact (Fintype.card_congr (lastCoordinateFiberEquiv a)).symm

theorem mem_lastCoordinateFiber_iff
    {F : Type*} {m : ℕ} (a : Fin m → F) (x : Fin (m + 1) → F) :
    x ∈ lastCoordinateFiber a ↔ lastCoordinatePrefix x = a := by
  rfl

theorem mem_lastCoordinateFiber_prefix
    {F : Type*} {m : ℕ} (x : Fin (m + 1) → F) :
    x ∈ lastCoordinateFiber (lastCoordinatePrefix x) := by
  rfl

theorem lastCoordinateFiber_disjoint_of_ne
    {F : Type*} {m : ℕ} {a a' : Fin m → F} (haa' : a ≠ a') :
    Disjoint (lastCoordinateFiber a) (lastCoordinateFiber a') := by
  rw [Set.disjoint_left]
  intro x hxa hxa'
  have hxa0 : lastCoordinatePrefix x = a := hxa
  have hxa'0 : lastCoordinatePrefix x = a' := hxa'
  apply haa'
  exact hxa0.symm.trans hxa'0

theorem lastCoordinateFiber_unique
    {F : Type*} {m : ℕ} {a a' : Fin m → F} {x : Fin (m + 1) → F}
    (hxa : x ∈ lastCoordinateFiber a) (hxa' : x ∈ lastCoordinateFiber a') :
    a = a' := by
  have hxa0 : lastCoordinatePrefix x = a := hxa
  have hxa'0 : lastCoordinatePrefix x = a' := hxa'
  exact hxa0.symm.trans hxa'0

theorem iUnion_lastCoordinateFiber
    {F : Type*} {m : ℕ} :
    ⋃ a : Fin m → F, lastCoordinateFiber a = Set.univ := by
  ext x
  constructor
  · intro hx
    trivial
  · intro hx
    exact Set.mem_iUnion.2 ⟨lastCoordinatePrefix x, mem_lastCoordinateFiber_prefix x⟩

end

end
end PCP.BGHSV04
