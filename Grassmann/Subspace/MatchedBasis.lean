import Grassmann.Subspace.SharedPrivateBasis

/-!
# Matched bases for two subspaces

Appendix A.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), starts by applying one matched change of basis to the two ambient
coordinate spaces. Algebraically, after identifying the two ambient spaces by their original
matched bases, this is the standard decomposition of two subspaces `A`, `B` into a shared block
`A ⊓ B`, a private complement of it in each of `A` and `B`, and an unused complement of `A ⊔ B`.

`intersectionPrivateBasisSup` (in `Grassmann.Subspace.SharedPrivateBasis`) builds a basis of
`A ⊔ B` from the shared and private blocks. This file extends it by a basis of a complement of
`A ⊔ B` to a basis of the whole space (`intersectionPrivateBasisTop`), proves which blocks span
`A`, `B`, `A ⊔ B` and the complement, and fixes a canonical choice of all the complements and
bases (`matchedSubspaceBasisTop`).
-/

noncomputable section

namespace Grassmann

open Module

universe u v w x y z

variable {K : Type u} {E : Type v}
variable {ω : Type w} {ι : Type x} {κ : Type y} {ρ : Type z}
variable [DivisionRing K] [AddCommGroup E] [Module K E]

/-- A basis of a submodule spans that submodule when viewed in the ambient space. -/
theorem span_submodule_basis_coe_eq {α : Type*} (S : Submodule K E) (b : Basis α K S) :
    Submodule.span K (Set.range fun i => ((b i : S) : E)) = S := by
  let f : S →ₗ[K] E := S.subtype
  calc
    Submodule.span K (Set.range fun i => ((b i : S) : E)) =
        (Submodule.span K (Set.range fun i => b i)).map f := by
          rw [Submodule.map_span]
          congr 1
          ext x
          constructor
          · rintro ⟨i, rfl⟩
            exact ⟨b i, ⟨i, rfl⟩, rfl⟩
          · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
            exact ⟨i, rfl⟩
    _ = (⊤ : Submodule K S).map f := by
          rw [b.span_eq]
    _ = S := by
          ext x
          constructor
          · rintro ⟨y, _hy, rfl⟩
            exact y.2
          · intro hx
            exact ⟨⟨x, hx⟩, trivial, rfl⟩

/--
A matched ambient basis for two subspaces `A` and `B`, assembled from a basis `w` of `A ⊓ B`,
bases `u`, `v` of complements `U` of `A ⊓ B` in `A` and `V` of `A ⊓ B` in `B`, and a basis `t`
of a complement `T` of `A ⊔ B` in the whole space.
-/
def intersectionPrivateBasisTop {A B U V T : Submodule K E}
    (hV : V ≤ B)
    (hUdis : Disjoint (A ⊓ B) U) (hVdis : Disjoint (A ⊓ B) V)
    (hUsup : (A ⊓ B) ⊔ U = A) (hVsup : (A ⊓ B) ⊔ V = B)
    (hTdis : Disjoint (A ⊔ B) T) (hTsup : (A ⊔ B) ⊔ T = ⊤)
    (w : Basis ω K ↥(A ⊓ B)) (u : Basis ι K U) (v : Basis κ K V)
    (t : Basis ρ K T) : Basis (((ω ⊕ ι) ⊕ κ) ⊕ ρ) K E :=
  let bAB : Basis ((ω ⊕ ι) ⊕ κ) K ↥(A ⊔ B) :=
    intersectionPrivateBasisSup hV hUdis hVdis hUsup hVsup w u v
  let bTop : Basis (((ω ⊕ ι) ⊕ κ) ⊕ ρ) K ↥((A ⊔ B) ⊔ T) :=
    submodulePairSumBasisSup (A ⊔ B) T hTdis bAB t
  bTop.map (LinearEquiv.ofTop ((A ⊔ B) ⊔ T) hTsup)

@[simp] theorem intersectionPrivateBasisTop_apply_shared
    {A B U V T : Submodule K E}
    (hV : V ≤ B)
    (hUdis : Disjoint (A ⊓ B) U) (hVdis : Disjoint (A ⊓ B) V)
    (hUsup : (A ⊓ B) ⊔ U = A) (hVsup : (A ⊓ B) ⊔ V = B)
    (hTdis : Disjoint (A ⊔ B) T) (hTsup : (A ⊔ B) ⊔ T = ⊤)
    (w : Basis ω K ↥(A ⊓ B)) (u : Basis ι K U) (v : Basis κ K V)
    (t : Basis ρ K T) (i : ω) :
    intersectionPrivateBasisTop hV hUdis hVdis hUsup hVsup hTdis hTsup w u v t
        (Sum.inl (Sum.inl (Sum.inl i))) =
      (w i : E) := by
  simp [intersectionPrivateBasisTop]

@[simp] theorem intersectionPrivateBasisTop_apply_leftPrivate
    {A B U V T : Submodule K E}
    (hV : V ≤ B)
    (hUdis : Disjoint (A ⊓ B) U) (hVdis : Disjoint (A ⊓ B) V)
    (hUsup : (A ⊓ B) ⊔ U = A) (hVsup : (A ⊓ B) ⊔ V = B)
    (hTdis : Disjoint (A ⊔ B) T) (hTsup : (A ⊔ B) ⊔ T = ⊤)
    (w : Basis ω K ↥(A ⊓ B)) (u : Basis ι K U) (v : Basis κ K V)
    (t : Basis ρ K T) (i : ι) :
    intersectionPrivateBasisTop hV hUdis hVdis hUsup hVsup hTdis hTsup w u v t
        (Sum.inl (Sum.inl (Sum.inr i))) =
      (u i : E) := by
  simp [intersectionPrivateBasisTop]

@[simp] theorem intersectionPrivateBasisTop_apply_rightPrivate
    {A B U V T : Submodule K E}
    (hV : V ≤ B)
    (hUdis : Disjoint (A ⊓ B) U) (hVdis : Disjoint (A ⊓ B) V)
    (hUsup : (A ⊓ B) ⊔ U = A) (hVsup : (A ⊓ B) ⊔ V = B)
    (hTdis : Disjoint (A ⊔ B) T) (hTsup : (A ⊔ B) ⊔ T = ⊤)
    (w : Basis ω K ↥(A ⊓ B)) (u : Basis ι K U) (v : Basis κ K V)
    (t : Basis ρ K T) (i : κ) :
    intersectionPrivateBasisTop hV hUdis hVdis hUsup hVsup hTdis hTsup w u v t
        (Sum.inl (Sum.inr i)) =
      (v i : E) := by
  simp [intersectionPrivateBasisTop]

@[simp] theorem intersectionPrivateBasisTop_apply_unused
    {A B U V T : Submodule K E}
    (hV : V ≤ B)
    (hUdis : Disjoint (A ⊓ B) U) (hVdis : Disjoint (A ⊓ B) V)
    (hUsup : (A ⊓ B) ⊔ U = A) (hVsup : (A ⊓ B) ⊔ V = B)
    (hTdis : Disjoint (A ⊔ B) T) (hTsup : (A ⊔ B) ⊔ T = ⊤)
    (w : Basis ω K ↥(A ⊓ B)) (u : Basis ι K U) (v : Basis κ K V)
    (t : Basis ρ K T) (i : ρ) :
    intersectionPrivateBasisTop hV hUdis hVdis hUsup hVsup hTdis hTsup w u v t
        (Sum.inr i) =
      (t i : E) := by
  simp [intersectionPrivateBasisTop]

/--
In the matched ambient basis, the shared block together with the left-private
block spans `A`.
-/
theorem span_intersectionPrivateBasisTop_shared_leftPrivate
    {A B U V T : Submodule K E}
    (hV : V ≤ B)
    (hUdis : Disjoint (A ⊓ B) U) (hVdis : Disjoint (A ⊓ B) V)
    (hUsup : (A ⊓ B) ⊔ U = A) (hVsup : (A ⊓ B) ⊔ V = B)
    (hTdis : Disjoint (A ⊔ B) T) (hTsup : (A ⊔ B) ⊔ T = ⊤)
    (w : Basis ω K ↥(A ⊓ B)) (u : Basis ι K U) (v : Basis κ K V)
    (t : Basis ρ K T) :
    Submodule.span K
        (Set.range
          (Sum.elim
            (fun i : ω =>
              intersectionPrivateBasisTop hV hUdis hVdis hUsup hVsup hTdis hTsup
                w u v t (Sum.inl (Sum.inl (Sum.inl i))))
            (fun i : ι =>
              intersectionPrivateBasisTop hV hUdis hVdis hUsup hVsup hTdis hTsup
                w u v t (Sum.inl (Sum.inl (Sum.inr i)))))) =
      A := by
  rw [Set.Sum.elim_range, Submodule.span_union]
  simp only [intersectionPrivateBasisTop_apply_shared,
    intersectionPrivateBasisTop_apply_leftPrivate]
  rw [span_submodule_basis_coe_eq (A ⊓ B) w, span_submodule_basis_coe_eq U u, hUsup]

/--
In the matched ambient basis, the shared block together with the right-private
block spans `B`.
-/
theorem span_intersectionPrivateBasisTop_shared_rightPrivate
    {A B U V T : Submodule K E}
    (hV : V ≤ B)
    (hUdis : Disjoint (A ⊓ B) U) (hVdis : Disjoint (A ⊓ B) V)
    (hUsup : (A ⊓ B) ⊔ U = A) (hVsup : (A ⊓ B) ⊔ V = B)
    (hTdis : Disjoint (A ⊔ B) T) (hTsup : (A ⊔ B) ⊔ T = ⊤)
    (w : Basis ω K ↥(A ⊓ B)) (u : Basis ι K U) (v : Basis κ K V)
    (t : Basis ρ K T) :
    Submodule.span K
        (Set.range
          (Sum.elim
            (fun i : ω =>
              intersectionPrivateBasisTop hV hUdis hVdis hUsup hVsup hTdis hTsup
                w u v t (Sum.inl (Sum.inl (Sum.inl i))))
            (fun i : κ =>
              intersectionPrivateBasisTop hV hUdis hVdis hUsup hVsup hTdis hTsup
                w u v t (Sum.inl (Sum.inr i))))) =
      B := by
  rw [Set.Sum.elim_range, Submodule.span_union]
  simp only [intersectionPrivateBasisTop_apply_shared,
    intersectionPrivateBasisTop_apply_rightPrivate]
  rw [span_submodule_basis_coe_eq (A ⊓ B) w, span_submodule_basis_coe_eq V v, hVsup]

/-- The used part of a matched ambient basis: shared, left-private, and right-private blocks. -/
def intersectionPrivateBasisTopUsedFamily {A B U V T : Submodule K E}
    (hV : V ≤ B)
    (hUdis : Disjoint (A ⊓ B) U) (hVdis : Disjoint (A ⊓ B) V)
    (hUsup : (A ⊓ B) ⊔ U = A) (hVsup : (A ⊓ B) ⊔ V = B)
    (hTdis : Disjoint (A ⊔ B) T) (hTsup : (A ⊔ B) ⊔ T = ⊤)
    (w : Basis ω K ↥(A ⊓ B)) (u : Basis ι K U) (v : Basis κ K V)
    (t : Basis ρ K T) : (ω ⊕ ι) ⊕ κ → E :=
  fun s =>
    intersectionPrivateBasisTop hV hUdis hVdis hUsup hVsup hTdis hTsup w u v t
      (Sum.inl s)

/-- The unused part of a matched ambient basis. -/
def intersectionPrivateBasisTopUnusedFamily {A B U V T : Submodule K E}
    (hV : V ≤ B)
    (hUdis : Disjoint (A ⊓ B) U) (hVdis : Disjoint (A ⊓ B) V)
    (hUsup : (A ⊓ B) ⊔ U = A) (hVsup : (A ⊓ B) ⊔ V = B)
    (hTdis : Disjoint (A ⊔ B) T) (hTsup : (A ⊔ B) ⊔ T = ⊤)
    (w : Basis ω K ↥(A ⊓ B)) (u : Basis ι K U) (v : Basis κ K V)
    (t : Basis ρ K T) : ρ → E :=
  fun i =>
    intersectionPrivateBasisTop hV hUdis hVdis hUsup hVsup hTdis hTsup w u v t
      (Sum.inr i)

/--
The used part of a matched ambient basis spans `A ⊔ B`.
-/
theorem span_intersectionPrivateBasisTop_used
    {A B U V T : Submodule K E}
    (hV : V ≤ B)
    (hUdis : Disjoint (A ⊓ B) U) (hVdis : Disjoint (A ⊓ B) V)
    (hUsup : (A ⊓ B) ⊔ U = A) (hVsup : (A ⊓ B) ⊔ V = B)
    (hTdis : Disjoint (A ⊔ B) T) (hTsup : (A ⊔ B) ⊔ T = ⊤)
    (w : Basis ω K ↥(A ⊓ B)) (u : Basis ι K U) (v : Basis κ K V)
    (t : Basis ρ K T) :
    Submodule.span K
        (Set.range
          (intersectionPrivateBasisTopUsedFamily hV hUdis hVdis hUsup hVsup
            hTdis hTsup w u v t)) =
      A ⊔ B := by
  change Submodule.span K
      (Set.range
        (fun s : (ω ⊕ ι) ⊕ κ =>
          intersectionPrivateBasisTop hV hUdis hVdis hUsup hVsup hTdis hTsup
            w u v t (Sum.inl s))) = A ⊔ B
  let bAB : Basis ((ω ⊕ ι) ⊕ κ) K ↥(A ⊔ B) :=
    intersectionPrivateBasisSup hV hUdis hVdis hUsup hVsup w u v
  have hpoint :
      (fun s : (ω ⊕ ι) ⊕ κ =>
        intersectionPrivateBasisTop hV hUdis hVdis hUsup hVsup hTdis hTsup w u v t
          (Sum.inl s)) =
        fun s => ((bAB s : ↥(A ⊔ B)) : E) := by
    funext s
    cases s with
    | inl p =>
        cases p with
        | inl i =>
            simp [bAB, intersectionPrivateBasisTop]
        | inr i =>
            simp [bAB, intersectionPrivateBasisTop]
    | inr i =>
        simp [bAB, intersectionPrivateBasisTop]
  rw [hpoint]
  exact span_submodule_basis_coe_eq (A ⊔ B) bAB

/--
The unused part of a matched ambient basis spans the chosen unused complement.
-/
theorem span_intersectionPrivateBasisTop_unused
    {A B U V T : Submodule K E}
    (hV : V ≤ B)
    (hUdis : Disjoint (A ⊓ B) U) (hVdis : Disjoint (A ⊓ B) V)
    (hUsup : (A ⊓ B) ⊔ U = A) (hVsup : (A ⊓ B) ⊔ V = B)
    (hTdis : Disjoint (A ⊔ B) T) (hTsup : (A ⊔ B) ⊔ T = ⊤)
    (w : Basis ω K ↥(A ⊓ B)) (u : Basis ι K U) (v : Basis κ K V)
    (t : Basis ρ K T) :
    Submodule.span K
        (Set.range
          (intersectionPrivateBasisTopUnusedFamily hV hUdis hVdis hUsup hVsup
            hTdis hTsup w u v t)) =
      T := by
  change Submodule.span K
      (Set.range
        (fun i : ρ =>
          intersectionPrivateBasisTop hV hUdis hVdis hUsup hVsup hTdis hTsup
            w u v t (Sum.inr i))) = T
  have hpoint :
      (fun i : ρ =>
        intersectionPrivateBasisTop hV hUdis hVdis hUsup hVsup hTdis hTsup w u v t
          (Sum.inr i)) =
        fun i => ((t i : T) : E) := by
    funext i
    simp [intersectionPrivateBasisTop]
  rw [hpoint]
  exact span_submodule_basis_coe_eq T t

theorem disjoint_span_intersectionPrivateBasisTop_used_unused
    {A B U V T : Submodule K E}
    (hV : V ≤ B)
    (hUdis : Disjoint (A ⊓ B) U) (hVdis : Disjoint (A ⊓ B) V)
    (hUsup : (A ⊓ B) ⊔ U = A) (hVsup : (A ⊓ B) ⊔ V = B)
    (hTdis : Disjoint (A ⊔ B) T) (hTsup : (A ⊔ B) ⊔ T = ⊤)
    (w : Basis ω K ↥(A ⊓ B)) (u : Basis ι K U) (v : Basis κ K V)
    (t : Basis ρ K T) :
    Disjoint
      (Submodule.span K
        (Set.range
          (intersectionPrivateBasisTopUsedFamily hV hUdis hVdis hUsup hVsup
            hTdis hTsup w u v t)))
      (Submodule.span K
        (Set.range
          (intersectionPrivateBasisTopUnusedFamily hV hUdis hVdis hUsup hVsup
            hTdis hTsup w u v t))) := by
  rw [span_intersectionPrivateBasisTop_used hV hUdis hVdis hUsup hVsup hTdis hTsup w u v t,
    span_intersectionPrivateBasisTop_unused hV hUdis hVdis hUsup hVsup hTdis hTsup w u v t]
  exact hTdis

theorem sup_span_intersectionPrivateBasisTop_used_unused
    {A B U V T : Submodule K E}
    (hV : V ≤ B)
    (hUdis : Disjoint (A ⊓ B) U) (hVdis : Disjoint (A ⊓ B) V)
    (hUsup : (A ⊓ B) ⊔ U = A) (hVsup : (A ⊓ B) ⊔ V = B)
    (hTdis : Disjoint (A ⊔ B) T) (hTsup : (A ⊔ B) ⊔ T = ⊤)
    (w : Basis ω K ↥(A ⊓ B)) (u : Basis ι K U) (v : Basis κ K V)
    (t : Basis ρ K T) :
    Submodule.span K
        (Set.range
          (intersectionPrivateBasisTopUsedFamily hV hUdis hVdis hUsup hVsup
            hTdis hTsup w u v t)) ⊔
      Submodule.span K
        (Set.range
          (intersectionPrivateBasisTopUnusedFamily hV hUdis hVdis hUsup hVsup
            hTdis hTsup w u v t)) =
      ⊤ := by
  rw [span_intersectionPrivateBasisTop_used hV hUdis hVdis hUsup hVsup hTdis hTsup w u v t,
    span_intersectionPrivateBasisTop_unused hV hUdis hVdis hUsup hVsup hTdis hTsup w u v t,
    hTsup]

/-! ## A canonical matched basis from chosen complements -/

/-- The chosen private complement to `A ⊓ B` inside `A`. -/
def matchedLeftPrivateComplement (A B : Submodule K E) : Submodule K E :=
  Classical.choose (exists_pair_inf_complements_inside A B)

/-- The chosen private complement to `A ⊓ B` inside `B`. -/
def matchedRightPrivateComplement (A B : Submodule K E) : Submodule K E :=
  Classical.choose (Classical.choose_spec (exists_pair_inf_complements_inside A B))

/-- The specification of the chosen private complements. -/
theorem matchedPrivateComplements_spec (A B : Submodule K E) :
    matchedLeftPrivateComplement A B ≤ A ∧ matchedRightPrivateComplement A B ≤ B ∧
      Disjoint (A ⊓ B) (matchedLeftPrivateComplement A B) ∧
        Disjoint (A ⊓ B) (matchedRightPrivateComplement A B) ∧
          (A ⊓ B) ⊔ matchedLeftPrivateComplement A B = A ∧
            (A ⊓ B) ⊔ matchedRightPrivateComplement A B = B := by
  exact Classical.choose_spec (Classical.choose_spec (exists_pair_inf_complements_inside A B))

theorem matchedLeftPrivateComplement_le (A B : Submodule K E) :
    matchedLeftPrivateComplement A B ≤ A :=
  (matchedPrivateComplements_spec A B).1

theorem matchedRightPrivateComplement_le (A B : Submodule K E) :
    matchedRightPrivateComplement A B ≤ B :=
  (matchedPrivateComplements_spec A B).2.1

theorem matchedLeftPrivateComplement_disjoint (A B : Submodule K E) :
    Disjoint (A ⊓ B) (matchedLeftPrivateComplement A B) :=
  (matchedPrivateComplements_spec A B).2.2.1

theorem matchedRightPrivateComplement_disjoint (A B : Submodule K E) :
    Disjoint (A ⊓ B) (matchedRightPrivateComplement A B) :=
  (matchedPrivateComplements_spec A B).2.2.2.1

theorem matchedLeftPrivateComplement_sup (A B : Submodule K E) :
    (A ⊓ B) ⊔ matchedLeftPrivateComplement A B = A :=
  (matchedPrivateComplements_spec A B).2.2.2.2.1

theorem matchedRightPrivateComplement_sup (A B : Submodule K E) :
    (A ⊓ B) ⊔ matchedRightPrivateComplement A B = B :=
  (matchedPrivateComplements_spec A B).2.2.2.2.2

/-- The chosen unused complement to `A ⊔ B` in the ambient space. -/
def matchedUnusedComplement (A B : Submodule K E) : Submodule K E :=
  Classical.choose (Submodule.exists_isCompl (A ⊔ B))

theorem matchedUnusedComplement_disjoint (A B : Submodule K E) :
    Disjoint (A ⊔ B) (matchedUnusedComplement A B) :=
  (Classical.choose_spec (Submodule.exists_isCompl (A ⊔ B))).disjoint

theorem matchedUnusedComplement_sup (A B : Submodule K E) :
    (A ⊔ B) ⊔ matchedUnusedComplement A B = ⊤ :=
  (Classical.choose_spec (Submodule.exists_isCompl (A ⊔ B))).sup_eq_top

/-- The shared index block for the canonical matched basis. -/
abbrev matchedSharedIndex (A B : Submodule K E) :=
  Basis.ofVectorSpaceIndex K ↥(A ⊓ B)

/-- The left-private index block for the canonical matched basis. -/
abbrev matchedLeftPrivateIndex (A B : Submodule K E) :=
  Basis.ofVectorSpaceIndex K (matchedLeftPrivateComplement A B)

/-- The right-private index block for the canonical matched basis. -/
abbrev matchedRightPrivateIndex (A B : Submodule K E) :=
  Basis.ofVectorSpaceIndex K (matchedRightPrivateComplement A B)

/-- The unused index block for the canonical matched basis. -/
abbrev matchedUnusedIndex (A B : Submodule K E) :=
  Basis.ofVectorSpaceIndex K (matchedUnusedComplement A B)

/-- The full four-block index type for the canonical matched basis. -/
abbrev matchedSubspaceIndex (A B : Submodule K E) :=
  (((matchedSharedIndex A B ⊕ matchedLeftPrivateIndex A B) ⊕
      matchedRightPrivateIndex A B) ⊕ matchedUnusedIndex A B)

/--
The canonical matched ambient basis adapted simultaneously to `A` and `B`.
-/
def matchedSubspaceBasisTop (A B : Submodule K E) :
    Basis (matchedSubspaceIndex A B) K E :=
  intersectionPrivateBasisTop
    (matchedRightPrivateComplement_le A B)
    (matchedLeftPrivateComplement_disjoint A B)
    (matchedRightPrivateComplement_disjoint A B)
    (matchedLeftPrivateComplement_sup A B)
    (matchedRightPrivateComplement_sup A B)
    (matchedUnusedComplement_disjoint A B)
    (matchedUnusedComplement_sup A B)
    (Basis.ofVectorSpace K ↥(A ⊓ B))
    (Basis.ofVectorSpace K (matchedLeftPrivateComplement A B))
    (Basis.ofVectorSpace K (matchedRightPrivateComplement A B))
    (Basis.ofVectorSpace K (matchedUnusedComplement A B))

/-- The shared-plus-left-private subfamily of the canonical matched basis. -/
def matchedSubspaceLeftFamily (A B : Submodule K E) :
    matchedSharedIndex A B ⊕ matchedLeftPrivateIndex A B → E :=
  Sum.elim
    (fun i => matchedSubspaceBasisTop A B (Sum.inl (Sum.inl (Sum.inl i))))
    (fun i => matchedSubspaceBasisTop A B (Sum.inl (Sum.inl (Sum.inr i))))

/-- The shared-plus-right-private subfamily of the canonical matched basis. -/
def matchedSubspaceRightFamily (A B : Submodule K E) :
    matchedSharedIndex A B ⊕ matchedRightPrivateIndex A B → E :=
  Sum.elim
    (fun i => matchedSubspaceBasisTop A B (Sum.inl (Sum.inl (Sum.inl i))))
    (fun i => matchedSubspaceBasisTop A B (Sum.inl (Sum.inr i)))

/-- The canonical used family: shared, left-private, and right-private blocks. -/
def matchedSubspaceUsedFamily (A B : Submodule K E) :
    (matchedSharedIndex A B ⊕ matchedLeftPrivateIndex A B) ⊕
      matchedRightPrivateIndex A B → E :=
  fun s => matchedSubspaceBasisTop A B (Sum.inl s)

/-- The canonical unused family. -/
def matchedSubspaceUnusedFamily (A B : Submodule K E) :
    matchedUnusedIndex A B → E :=
  fun i => matchedSubspaceBasisTop A B (Sum.inr i)

/--
The canonical matched basis is adapted to `A`: the shared and left-private
blocks span exactly `A`.
-/
theorem span_matchedSubspaceLeftFamily (A B : Submodule K E) :
    Submodule.span K (Set.range (matchedSubspaceLeftFamily A B)) = A := by
  exact span_intersectionPrivateBasisTop_shared_leftPrivate
    (matchedRightPrivateComplement_le A B)
    (matchedLeftPrivateComplement_disjoint A B)
    (matchedRightPrivateComplement_disjoint A B)
    (matchedLeftPrivateComplement_sup A B)
    (matchedRightPrivateComplement_sup A B)
    (matchedUnusedComplement_disjoint A B)
    (matchedUnusedComplement_sup A B)
    (Basis.ofVectorSpace K ↥(A ⊓ B))
    (Basis.ofVectorSpace K (matchedLeftPrivateComplement A B))
    (Basis.ofVectorSpace K (matchedRightPrivateComplement A B))
    (Basis.ofVectorSpace K (matchedUnusedComplement A B))

/--
The canonical matched basis is adapted to `B`: the shared and right-private
blocks span exactly `B`.
-/
theorem span_matchedSubspaceRightFamily (A B : Submodule K E) :
    Submodule.span K (Set.range (matchedSubspaceRightFamily A B)) = B := by
  exact span_intersectionPrivateBasisTop_shared_rightPrivate
    (matchedRightPrivateComplement_le A B)
    (matchedLeftPrivateComplement_disjoint A B)
    (matchedRightPrivateComplement_disjoint A B)
    (matchedLeftPrivateComplement_sup A B)
    (matchedRightPrivateComplement_sup A B)
    (matchedUnusedComplement_disjoint A B)
    (matchedUnusedComplement_sup A B)
    (Basis.ofVectorSpace K ↥(A ⊓ B))
    (Basis.ofVectorSpace K (matchedLeftPrivateComplement A B))
    (Basis.ofVectorSpace K (matchedRightPrivateComplement A B))
    (Basis.ofVectorSpace K (matchedUnusedComplement A B))

/--
The canonical matched basis is adapted to `A ⊔ B`: the used blocks span exactly
the sum of the two subspaces.
-/
theorem span_matchedSubspaceUsedFamily (A B : Submodule K E) :
    Submodule.span K (Set.range (matchedSubspaceUsedFamily A B)) = A ⊔ B := by
  exact span_intersectionPrivateBasisTop_used
    (matchedRightPrivateComplement_le A B)
    (matchedLeftPrivateComplement_disjoint A B)
    (matchedRightPrivateComplement_disjoint A B)
    (matchedLeftPrivateComplement_sup A B)
    (matchedRightPrivateComplement_sup A B)
    (matchedUnusedComplement_disjoint A B)
    (matchedUnusedComplement_sup A B)
    (Basis.ofVectorSpace K ↥(A ⊓ B))
    (Basis.ofVectorSpace K (matchedLeftPrivateComplement A B))
    (Basis.ofVectorSpace K (matchedRightPrivateComplement A B))
    (Basis.ofVectorSpace K (matchedUnusedComplement A B))

/-- The canonical unused family spans the chosen unused complement. -/
theorem span_matchedSubspaceUnusedFamily (A B : Submodule K E) :
    Submodule.span K (Set.range (matchedSubspaceUnusedFamily A B)) =
      matchedUnusedComplement A B := by
  exact span_intersectionPrivateBasisTop_unused
    (matchedRightPrivateComplement_le A B)
    (matchedLeftPrivateComplement_disjoint A B)
    (matchedRightPrivateComplement_disjoint A B)
    (matchedLeftPrivateComplement_sup A B)
    (matchedRightPrivateComplement_sup A B)
    (matchedUnusedComplement_disjoint A B)
    (matchedUnusedComplement_sup A B)
    (Basis.ofVectorSpace K ↥(A ⊓ B))
    (Basis.ofVectorSpace K (matchedLeftPrivateComplement A B))
    (Basis.ofVectorSpace K (matchedRightPrivateComplement A B))
    (Basis.ofVectorSpace K (matchedUnusedComplement A B))

/-- The canonical used and unused spans are disjoint. -/
theorem disjoint_span_matchedSubspaceUsed_unused (A B : Submodule K E) :
    Disjoint (Submodule.span K (Set.range (matchedSubspaceUsedFamily A B)))
      (Submodule.span K (Set.range (matchedSubspaceUnusedFamily A B))) := by
  rw [span_matchedSubspaceUsedFamily A B, span_matchedSubspaceUnusedFamily A B]
  exact matchedUnusedComplement_disjoint A B

/-- The canonical used and unused spans fill the whole ambient space. -/
theorem sup_span_matchedSubspaceUsed_unused (A B : Submodule K E) :
    Submodule.span K (Set.range (matchedSubspaceUsedFamily A B)) ⊔
      Submodule.span K (Set.range (matchedSubspaceUnusedFamily A B)) =
      ⊤ := by
  rw [span_matchedSubspaceUsedFamily A B, span_matchedSubspaceUnusedFamily A B,
    matchedUnusedComplement_sup A B]

end Grassmann
