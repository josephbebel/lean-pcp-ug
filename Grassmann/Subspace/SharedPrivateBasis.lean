import Grassmann.Subspace.DirectSumBasis
import Grassmann.Subspace.ThreeRowNormalForm

/-!
# Bases for shared/private/private decompositions

Lemma 4.6 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), writes the first two rowspaces `A`, `B` as a shared block `A ⊓ B`, a
private block in `A`, and a private block in `B`. This file combines bases of the three blocks
into one basis of `A ⊔ B` (`intersectionPrivateBasisSup`), giving the linearly independent
`w, y, z` family used in the normal form.
-/

noncomputable section

namespace Grassmann

open Module

universe u v x y z

variable {K : Type u} {E : Type v} {ω : Type x} {ι : Type y} {κ : Type z}
variable [DivisionRing K] [AddCommGroup E] [Module K E]

/--
A private block `V ≤ B` disjoint from `A ⊓ B` is disjoint from all of `A`.
-/
theorem disjoint_right_private_of_disjoint_inf {A B V : Submodule K E}
    (hV : V ≤ B) (hVdis : Disjoint (A ⊓ B) V) :
    Disjoint A V := by
  rw [Submodule.disjoint_def] at hVdis ⊢
  intro x hxA hxV
  exact hVdis x ⟨hxA, hV hxV⟩ hxV

/--
If `V` completes `A ⊓ B` to `B`, then adjoining `V` to `A` recovers `A ⊔ B`.
-/
theorem sup_right_private_eq_sup {A B V : Submodule K E}
    (hV : V ≤ B) (hVsup : (A ⊓ B) ⊔ V = B) :
    A ⊔ V = A ⊔ B := by
  apply le_antisymm
  · exact sup_le le_sup_left (fun x hxV => (show B ≤ A ⊔ B from le_sup_right) (hV hxV))
  · apply sup_le le_sup_left
    intro b hbB
    have hbSup : b ∈ (A ⊓ B) ⊔ V := by
      rw [hVsup]
      exact hbB
    rcases Submodule.mem_sup.mp hbSup with ⟨w, hw, v, hv, hsum⟩
    rw [← hsum]
    exact Submodule.add_mem_sup hw.1 hv

/--
Combine a basis of `A ⊓ B`, a basis of a complement `U` of `A ⊓ B` in `A`, and a basis of a
complement `V` of `A ⊓ B` in `B` into a basis of `A ⊔ B`.
-/
def intersectionPrivateBasisSup {A B U V : Submodule K E}
    (hV : V ≤ B) (hUdis : Disjoint (A ⊓ B) U) (hVdis : Disjoint (A ⊓ B) V)
    (hUsup : (A ⊓ B) ⊔ U = A) (hVsup : (A ⊓ B) ⊔ V = B)
    (w : Basis ω K ↥(A ⊓ B)) (u : Basis ι K U) (v : Basis κ K V) :
    Basis ((ω ⊕ ι) ⊕ κ) K ↥(A ⊔ B) :=
  let basisA : Basis (ω ⊕ ι) K A :=
    (submodulePairSumBasisSup (A ⊓ B) U hUdis w u).map (LinearEquiv.ofEq _ _ hUsup)
  (submodulePairSumBasisSup A V (disjoint_right_private_of_disjoint_inf hV hVdis)
      basisA v).map
    (LinearEquiv.ofEq _ _ (sup_right_private_eq_sup hV hVsup))

@[simp] theorem intersectionPrivateBasisSup_apply_shared
    {A B U V : Submodule K E}
    (hV : V ≤ B) (hUdis : Disjoint (A ⊓ B) U) (hVdis : Disjoint (A ⊓ B) V)
    (hUsup : (A ⊓ B) ⊔ U = A) (hVsup : (A ⊓ B) ⊔ V = B)
    (w : Basis ω K ↥(A ⊓ B)) (u : Basis ι K U) (v : Basis κ K V) (i : ω) :
    ((intersectionPrivateBasisSup hV hUdis hVdis hUsup hVsup w u v
        (Sum.inl (Sum.inl i)) : ↥(A ⊔ B)) : E) =
      w i := by
  simp [intersectionPrivateBasisSup]

@[simp] theorem intersectionPrivateBasisSup_apply_leftPrivate
    {A B U V : Submodule K E}
    (hV : V ≤ B) (hUdis : Disjoint (A ⊓ B) U) (hVdis : Disjoint (A ⊓ B) V)
    (hUsup : (A ⊓ B) ⊔ U = A) (hVsup : (A ⊓ B) ⊔ V = B)
    (w : Basis ω K ↥(A ⊓ B)) (u : Basis ι K U) (v : Basis κ K V) (i : ι) :
    ((intersectionPrivateBasisSup hV hUdis hVdis hUsup hVsup w u v
        (Sum.inl (Sum.inr i)) : ↥(A ⊔ B)) : E) =
      u i := by
  simp [intersectionPrivateBasisSup]

@[simp] theorem intersectionPrivateBasisSup_apply_rightPrivate
    {A B U V : Submodule K E}
    (hV : V ≤ B) (hUdis : Disjoint (A ⊓ B) U) (hVdis : Disjoint (A ⊓ B) V)
    (hUsup : (A ⊓ B) ⊔ U = A) (hVsup : (A ⊓ B) ⊔ V = B)
    (w : Basis ω K ↥(A ⊓ B)) (u : Basis ι K U) (v : Basis κ K V) (i : κ) :
    ((intersectionPrivateBasisSup hV hUdis hVdis hUsup hVsup w u v
        (Sum.inr i) : ↥(A ⊔ B)) : E) =
      v i := by
  simp [intersectionPrivateBasisSup]

end Grassmann
