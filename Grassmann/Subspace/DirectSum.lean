import Mathlib.Tactic

/-!
# Direct-sum coordinates for disjoint submodules

For disjoint submodules `A` and `B`, the map `(a, b) ↦ a + b` is a linear equivalence
`A × B ≃ A ⊔ B` (`submodulePairSumEquivSup`). It is used after the quotient step in Lemma 4.6 of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006), where the images of two rowspaces are disjoint.
-/

noncomputable section

namespace Grassmann

variable {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]

/-- Add the two coordinates from a pair of submodules in the ambient space. -/
def submodulePairSumMap (A B : Submodule K E) : (↥A × ↥B) →ₗ[K] E where
  toFun x := (x.1 : E) + (x.2 : E)
  map_add' x y := by
    change ((x.1 : E) + (y.1 : E)) + ((x.2 : E) + (y.2 : E)) =
      ((x.1 : E) + (x.2 : E)) + ((y.1 : E) + (y.2 : E))
    abel
  map_smul' c x := by
    change c • (x.1 : E) + c • (x.2 : E) = c • ((x.1 : E) + (x.2 : E))
    rw [smul_add]

/-- For disjoint submodules, a pair whose sum is zero is the zero pair. -/
theorem submodulePairSumMap_eq_zero {A B : Submodule K E} (hdis : Disjoint A B)
    {x : ↥A × ↥B} (hx : submodulePairSumMap A B x = 0) :
    x = 0 := by
  rcases x with ⟨a, b⟩
  change (a : E) + (b : E) = 0 at hx
  have ha_eq_neg_b : (a : E) = -(b : E) := by
    calc
      (a : E) = ((a : E) + (b : E)) + -(b : E) := by abel
      _ = 0 + -(b : E) := by rw [hx]
      _ = -(b : E) := zero_add _
  have haB : (a : E) ∈ B := by
    rw [ha_eq_neg_b]
    exact B.neg_mem b.2
  have hdis' : Disjoint A B := hdis
  rw [Submodule.disjoint_def] at hdis'
  have ha0E : (a : E) = 0 := hdis' (a : E) a.2 haB
  have hb0E : (b : E) = 0 := by
    simpa [ha0E] using hx
  ext <;> simp [ha0E, hb0E]

/-- The pair-sum map has trivial kernel for disjoint submodules. -/
theorem ker_submodulePairSumMap_eq_bot {A B : Submodule K E} (hdis : Disjoint A B) :
    LinearMap.ker (submodulePairSumMap A B) = ⊥ := by
  ext x
  constructor
  · intro hx
    rw [LinearMap.mem_ker] at hx
    rw [Submodule.mem_bot]
    exact submodulePairSumMap_eq_zero hdis hx
  · intro hx
    rw [Submodule.mem_bot] at hx
    rw [hx]
    simp

/-- The pair-sum map is injective when the two submodules are disjoint. -/
theorem submodulePairSumMap_injective {A B : Submodule K E} (hdis : Disjoint A B) :
    Function.Injective (submodulePairSumMap A B) := by
  intro x y hxy
  have hzero : submodulePairSumMap A B (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hsub0 : x - y = 0 := submodulePairSumMap_eq_zero hdis hzero
  exact sub_eq_zero.mp hsub0

/-- The range of the pair-sum map is exactly the submodule sum. -/
theorem range_submodulePairSumMap (A B : Submodule K E) :
    LinearMap.range (submodulePairSumMap A B) = A ⊔ B := by
  ext x
  constructor
  · rintro ⟨coord, rfl⟩
    exact Submodule.add_mem_sup coord.1.2 coord.2.2
  · intro hx
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, hsum⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hsum⟩

/-- The pair-sum map with codomain restricted to the sum submodule. -/
def submodulePairSumToSup (A B : Submodule K E) : (↥A × ↥B) →ₗ[K] ↥(A ⊔ B) :=
  (submodulePairSumMap A B).codRestrict (A ⊔ B) fun x =>
    Submodule.add_mem_sup x.1.2 x.2.2

/-- Disjoint submodules are linearly equivalent to their sum via pair addition. -/
def submodulePairSumEquivSup (A B : Submodule K E) (hdis : Disjoint A B) :
    (↥A × ↥B) ≃ₗ[K] ↥(A ⊔ B) :=
  LinearEquiv.ofBijective (submodulePairSumToSup A B) ⟨by
    intro x y hxy
    apply submodulePairSumMap_injective hdis
    exact congrArg Subtype.val hxy,
  by
    intro x
    have hx : (x : E) ∈ A ⊔ B := x.2
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, hsum⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hsum⟩⟩

@[simp] theorem submodulePairSumEquivSup_apply (A B : Submodule K E)
    (hdis : Disjoint A B) (x : ↥A × ↥B) :
    ((submodulePairSumEquivSup A B hdis x : ↥(A ⊔ B)) : E) = (x.1 : E) + (x.2 : E) :=
  rfl

end Grassmann
