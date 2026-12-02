import Grassmann.Pseudorandom.ThreeRow.QuotientTransport

/-!
# Private blocks and quotient images for Lemma 4.6

For Lemma 4.6 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006): after quotienting by `A ⊓ B`, a complement of `A ⊓ B` inside `A` is
linearly equivalent to the quotient image of `A`, and similarly for `B`. This is the formal
version of the Lemma 4.6 step where vectors pulled back from the quotient may be adjusted by a
linear combination of the shared `w`-block.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Module

universe u v

variable {K : Type u} {E : Type v}
variable [DivisionRing K] [AddCommGroup E] [Module K E]

/-- Quotient map from a private block inside `A` to the quotient image of `A`. -/
def quotientByInfFirstPrivateToImage {A B U : Submodule K E} (hU : U ≤ A) :
    U →ₗ[K] quotientByInfFirstImage A B :=
  ((A ⊓ B).mkQ.comp U.subtype).codRestrict (quotientByInfFirstImage A B) fun x => by
    change (A ⊓ B).mkQ (x : E) ∈ A.map (A ⊓ B).mkQ
    exact ⟨(x : E), hU x.2, rfl⟩

@[simp] theorem quotientByInfFirstPrivateToImage_apply {A B U : Submodule K E}
    (hU : U ≤ A) (x : U) :
    ((quotientByInfFirstPrivateToImage hU x : quotientByInfFirstImage A B) :
        E ⧸ (A ⊓ B)) =
      (A ⊓ B).mkQ (x : E) :=
  rfl

/--
If `U` is an internal complement to `A ⊓ B` inside `A`, quotienting by `A ⊓ B`
identifies `U` with the quotient image of `A`.
-/
def quotientByInfFirstPrivateEquiv {A B U : Submodule K E}
    (hU : U ≤ A) (hUdis : Disjoint (A ⊓ B) U) (hUsup : (A ⊓ B) ⊔ U = A) :
    U ≃ₗ[K] quotientByInfFirstImage A B :=
  LinearEquiv.ofBijective (quotientByInfFirstPrivateToImage hU) ⟨by
    intro x y hxy
    apply mkQ_comp_subtype_injective_of_disjoint (C := U) (K := A ⊓ B) hUdis.symm
    exact congrArg Subtype.val hxy,
  by
    intro y
    rcases y.2 with ⟨a, haA, hqa⟩
    have haSup : a ∈ (A ⊓ B) ⊔ U := by
      rw [hUsup]
      exact haA
    rcases Submodule.mem_sup.mp haSup with ⟨w, hw, u, hu, hsum⟩
    refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
    change (A ⊓ B).mkQ u = (y : E ⧸ (A ⊓ B))
    rw [← hqa, ← hsum]
    have hwq : (A ⊓ B).mkQ w = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hw
    calc
      (A ⊓ B).mkQ u = 0 + (A ⊓ B).mkQ u := by simp
      _ = (A ⊓ B).mkQ w + (A ⊓ B).mkQ u := by rw [hwq]
      _ = (A ⊓ B).mkQ (w + u) := (map_add (A ⊓ B).mkQ w u).symm⟩

@[simp] theorem quotientByInfFirstPrivateEquiv_apply {A B U : Submodule K E}
    (hU : U ≤ A) (hUdis : Disjoint (A ⊓ B) U) (hUsup : (A ⊓ B) ⊔ U = A)
    (x : U) :
    ((quotientByInfFirstPrivateEquiv hU hUdis hUsup x : quotientByInfFirstImage A B) :
        E ⧸ (A ⊓ B)) =
      (A ⊓ B).mkQ (x : E) :=
  rfl

/-- Quotient map from a private block inside `B` to the quotient image of `B`. -/
def quotientByInfSecondPrivateToImage {A B V : Submodule K E} (hV : V ≤ B) :
    V →ₗ[K] quotientByInfSecondImage A B :=
  ((A ⊓ B).mkQ.comp V.subtype).codRestrict (quotientByInfSecondImage A B) fun x => by
    change (A ⊓ B).mkQ (x : E) ∈ B.map (A ⊓ B).mkQ
    exact ⟨(x : E), hV x.2, rfl⟩

@[simp] theorem quotientByInfSecondPrivateToImage_apply {A B V : Submodule K E}
    (hV : V ≤ B) (x : V) :
    ((quotientByInfSecondPrivateToImage hV x : quotientByInfSecondImage A B) :
        E ⧸ (A ⊓ B)) =
      (A ⊓ B).mkQ (x : E) :=
  rfl

/--
If `V` is an internal complement to `A ⊓ B` inside `B`, quotienting by `A ⊓ B`
identifies `V` with the quotient image of `B`.
-/
def quotientByInfSecondPrivateEquiv {A B V : Submodule K E}
    (hV : V ≤ B) (hVdis : Disjoint (A ⊓ B) V) (hVsup : (A ⊓ B) ⊔ V = B) :
    V ≃ₗ[K] quotientByInfSecondImage A B :=
  LinearEquiv.ofBijective (quotientByInfSecondPrivateToImage hV) ⟨by
    intro x y hxy
    apply mkQ_comp_subtype_injective_of_disjoint (C := V) (K := A ⊓ B) hVdis.symm
    exact congrArg Subtype.val hxy,
  by
    intro y
    rcases y.2 with ⟨b, hbB, hqb⟩
    have hbSup : b ∈ (A ⊓ B) ⊔ V := by
      rw [hVsup]
      exact hbB
    rcases Submodule.mem_sup.mp hbSup with ⟨w, hw, v, hv, hsum⟩
    refine ⟨⟨v, hv⟩, Subtype.ext ?_⟩
    change (A ⊓ B).mkQ v = (y : E ⧸ (A ⊓ B))
    rw [← hqb, ← hsum]
    have hwq : (A ⊓ B).mkQ w = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hw
    calc
      (A ⊓ B).mkQ v = 0 + (A ⊓ B).mkQ v := by simp
      _ = (A ⊓ B).mkQ w + (A ⊓ B).mkQ v := by rw [hwq]
      _ = (A ⊓ B).mkQ (w + v) := (map_add (A ⊓ B).mkQ w v).symm⟩

@[simp] theorem quotientByInfSecondPrivateEquiv_apply {A B V : Submodule K E}
    (hV : V ≤ B) (hVdis : Disjoint (A ⊓ B) V) (hVsup : (A ⊓ B) ⊔ V = B)
    (x : V) :
    ((quotientByInfSecondPrivateEquiv hV hVdis hVsup x : quotientByInfSecondImage A B) :
        E ⧸ (A ⊓ B)) =
      (A ⊓ B).mkQ (x : E) :=
  rfl

end Grassmann.Pseudorandom
