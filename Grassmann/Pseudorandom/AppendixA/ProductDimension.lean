import Grassmann.Pseudorandom.AppendixA.ProductMoreover
import Grassmann.Pseudorandom.AppendixA.MixedRank

/-!
# Dimension count for the Lemma A.1 product split

The proof of Lemma A.3 in Appendix A of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), repeatedly works in product coordinates whose two
coordinate projections are onto.  In that situation, the Lemma A.1 split of `C ≤ A × B` (pure
vectors `a_i`, `b_j` plus mixed vectors `a'_k + b'_k`) gives bases of `A` and `B` made from a pure
coordinate block plus the same mixed block.  When `A` and `B` have the same finite dimension, the
two pure coordinate blocks therefore have the same cardinality
(`card_productPureLeftCoord_basis_eq_productPureRightCoord_basis_of_top`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Module

universe u v w x y z

variable {K : Type u} {A : Type v} {B : Type w}
variable {ι : Type x} {κ : Type y} {τ : Type z}
variable [DivisionRing K] [AddCommGroup A] [AddCommGroup B]
variable [Module K A] [Module K B]

/--
If the first projection of `C` is onto, then every left-axis vector is a sum of
a right-axis vector and a vector of `C`.
-/
theorem range_inl_le_range_inr_sup_of_productFstRange_eq_top
    {C : Submodule K (A × B)} (hfst : productFstRange C = ⊤) :
    LinearMap.range (LinearMap.inl K A B) ≤ LinearMap.range (LinearMap.inr K A B) ⊔ C := by
  rintro x ⟨a, rfl⟩
  have ha : a ∈ productFstRange C := by
    rw [hfst]
    trivial
  rcases (mem_productFstRange_iff C a).mp ha with ⟨b, hb⟩
  rw [Submodule.mem_sup]
  refine ⟨(0, -b), ⟨-b, rfl⟩, (a, b), hb, ?_⟩
  ext <;> simp

/--
If the second projection of `C` is onto, then every right-axis vector is a sum
of a left-axis vector and a vector of `C`.
-/
theorem range_inr_le_range_inl_sup_of_productSndRange_eq_top
    {C : Submodule K (A × B)} (hsnd : productSndRange C = ⊤) :
    LinearMap.range (LinearMap.inr K A B) ≤ LinearMap.range (LinearMap.inl K A B) ⊔ C := by
  rintro x ⟨b, rfl⟩
  have hb : b ∈ productSndRange C := by
    rw [hsnd]
    trivial
  rcases (mem_productSndRange_iff C b).mp hb with ⟨a, ha⟩
  rw [Submodule.mem_sup]
  refine ⟨(-a, 0), ⟨-a, rfl⟩, (a, b), ha, ?_⟩
  ext <;> simp

/--
If `C` projects onto `A`, a basis `u` of `productPureLeftCoord C` together with a basis `m` of the
first projection of the mixed block `M` is a basis of `A`.
-/
def productA1FstCoordinateBasisOfTop {C M : Submodule K (A × B)}
    (hfst : productFstRange C = ⊤)
    (hM : M ≤ C)
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr K A B)))
    (hPureDis : Disjoint (productPurePart C) M)
    (hSup : productPurePart C ⊔ M = C)
    (u : Basis ι K (productPureLeftCoord C))
    (v : Basis κ K (productPureRightCoord C))
    (m : Basis τ K (productFstRange M)) :
    Basis (ι ⊕ τ) K A :=
  Basis.mk (linearIndependent_productA1FstCoordinateFamily hM hMInr hPureDis u v m)
    (by
      rw [span_productA1FstCoordinateFamily_eq_top
        (range_inl_le_range_inr_sup_of_productFstRange_eq_top hfst) hMInr hSup u v m])

/--
If `C` projects onto `B`, a basis `v` of `productPureRightCoord C` together with a basis `m` of the
second projection of the mixed block `M` is a basis of `B`.
-/
def productA1SndCoordinateBasisOfTop {C M : Submodule K (A × B)}
    (hsnd : productSndRange C = ⊤)
    (hM : M ≤ C)
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl K A B)))
    (hPureDis : Disjoint (productPurePart C) M)
    (hSup : productPurePart C ⊔ M = C)
    (u : Basis ι K (productPureLeftCoord C))
    (v : Basis κ K (productPureRightCoord C))
    (m : Basis τ K (productSndRange M)) :
    Basis (κ ⊕ τ) K B :=
  Basis.mk (linearIndependent_productA1SndCoordinateFamily hM hMInl hPureDis u v m)
    (by
      rw [span_productA1SndCoordinateFamily_eq_top
        (range_inr_le_range_inl_sup_of_productSndRange_eq_top hsnd) hMInl hSup u v m])

/--
Let `M` be a complement of the pure part of `C` inside `C`, meeting both axes trivially. If `C`
projects onto `A` and onto `B` and `finrank A = finrank B`, then bases of `productPureLeftCoord C`
and of `productPureRightCoord C` have the same cardinality.
-/
theorem card_productPureLeftCoord_basis_eq_productPureRightCoord_basis_of_top
    [Fintype ι] [Fintype κ] [Fintype τ]
    {C M : Submodule K (A × B)}
    (hfin : Module.finrank K A = Module.finrank K B)
    (hfst : productFstRange C = ⊤)
    (hsnd : productSndRange C = ⊤)
    (hM : M ≤ C)
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr K A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl K A B)))
    (hPureDis : Disjoint (productPurePart C) M)
    (hSup : productPurePart C ⊔ M = C)
    (u : Basis ι K (productPureLeftCoord C))
    (v : Basis κ K (productPureRightCoord C))
    (m : Basis τ K (productFstRange M)) :
    Fintype.card ι = Fintype.card κ := by
  let bA : Basis (ι ⊕ τ) K A :=
    productA1FstCoordinateBasisOfTop hfst hM hMInr hPureDis hSup u v m
  let bB : Basis (κ ⊕ τ) K B :=
    productA1SndCoordinateBasisOfTop hsnd hM hMInl hPureDis hSup u v
      (productFstSndRangeBasis M hMInr hMInl m)
  have hcard :
      Fintype.card (ι ⊕ τ) = Fintype.card (κ ⊕ τ) := by
    exact (Module.finrank_eq_card_basis bA).symm.trans
      (hfin.trans (Module.finrank_eq_card_basis bB))
  rw [Fintype.card_sum, Fintype.card_sum] at hcard
  exact Nat.add_right_cancel hcard

end Grassmann.Pseudorandom
