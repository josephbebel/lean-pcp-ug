import Grassmann.HGraph.FourRowSpan
import Grassmann.Subspace.ThreeRowNormalForm
import Grassmann.Pseudorandom.NormalForm.Pullback.Basis

/-!
# Ranks of quotient images for Section 5

Finite-dimensional linear algebra used in Section 5 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006).

* Section 5.1: quotienting four rowspaces by their four-wise intersection, or (when that is
  trivial) by a three-wise intersection, makes the corresponding intersection of the quotient
  images trivial, preserves the condition that each rowspace lies in the sum of the other three,
  and lowers the row counts by the dimension of the intersection
  (`fourwiseIntersectionQuotient_normalization`, `threewiseIntersectionQuotient_step`).
* Lifts of bases of a quotient image `W.map N.mkQ` and bases of the kernel part `W ∩ N`, with the
  canonical basis `submoduleQuotientPullbackCanonicalBasis` of `W` built from them.
* Lemma 5.1: for an omitted rowspace modulo the span of the other three, the image in the
  quotient has positive dimension when the rowspace is not contained in that span, its
  dimension and that of the intersection add up to the row count, and it equals the dimension
  gained by adjoining the omitted rowspace.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Grassmann.FullRowRankMap Boolean

/-- The part of `Q` lying in `P` is linearly equivalent to `P ⊓ Q`. -/
def submoduleComapSubtypeInfLinearEquiv {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (P Q : Submodule K E) : P.comap Q.subtype ≃ₗ[K] ↥(P ⊓ Q) where
  toFun x := ⟨x.1.1, x.2, x.1.2⟩
  invFun x := ⟨⟨x.1, x.2.2⟩, x.2.1⟩
  left_inv x := by
    ext
    rfl
  right_inv x := by
    ext
    rfl
  map_add' x y := by
    ext
    rfl
  map_smul' c x := by
    ext
    rfl

/-- `P.comap Q.subtype`, the kernel of `Q → E ⧸ P`, has the dimension of `P ⊓ Q`. -/
theorem finrank_comap_subtype_eq_inf {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (P Q : Submodule K E) :
    Module.finrank K (P.comap Q.subtype) = Module.finrank K ↥(P ⊓ Q) := by
  exact (submoduleComapSubtypeInfLinearEquiv P Q).finrank_eq

/-- If `P ≤ W`, the kernel of quotienting `W` by `P` has the dimension of `P`. -/
theorem finrank_comap_subtype_eq_of_le {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (P W : Submodule K E) (hle : P ≤ W) :
    Module.finrank K (P.comap W.subtype) = Module.finrank K P := by
  rw [finrank_comap_subtype_eq_inf]
  rw [inf_eq_left.mpr hle]

/-- A subspace has zero image in the quotient by `N` exactly when it is contained in `N`. -/
theorem submodule_map_mkQ_eq_bot_iff_le {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (W N : Submodule K E) :
    W.map N.mkQ = ⊥ ↔ W ≤ N := by
  constructor
  · intro h x hxW
    have hxmap : N.mkQ x ∈ W.map N.mkQ := ⟨x, hxW, rfl⟩
    rw [h] at hxmap
    simpa using hxmap
  · intro hle
    ext y
    constructor
    · rintro ⟨x, hxW, rfl⟩
      have hxN : x ∈ N := hle hxW
      simp [Submodule.Quotient.mk_eq_zero, hxN]
    · intro hy
      simp at hy
      subst y
      exact zero_mem _

/-- The image of `P ⊔ Q` in the quotient by `P` is the image of `Q`. -/
theorem submodule_sup_map_mkQ_eq_right {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (P Q : Submodule K E) :
    (P ⊔ Q).map P.mkQ = Q.map P.mkQ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases Submodule.mem_sup.mp hx with ⟨p, hp, q, hq, rfl⟩
    exact ⟨q, hq, by simp [map_add, hp]⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, (show Q ≤ P ⊔ Q from le_sup_right) hq, rfl⟩

/--
Containment in a three-rowspace sum descends through any quotient map.

This is the Section 5.1 invariant that the condition `A ≤ B ⊔ C ⊔ D` (the rowspace `A` has no
row outside the sum of the other three) survives after quotienting away common intersection rows.
-/
theorem submodule_map_mkQ_le_triple_sup_of_le_triple_sup {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    {A B C D N : Submodule K E} (hA : A ≤ B ⊔ C ⊔ D) :
    A.map N.mkQ ≤ B.map N.mkQ ⊔ C.map N.mkQ ⊔ D.map N.mkQ := by
  calc
    A.map N.mkQ ≤ (B ⊔ C ⊔ D).map N.mkQ := Submodule.map_mono hA
    _ = B.map N.mkQ ⊔ C.map N.mkQ ⊔ D.map N.mkQ := by
          rw [Submodule.map_sup, Submodule.map_sup]

/--
The images of `A`, `B`, `C` in the quotient by `A ⊓ B ⊓ C` have trivial triple intersection.
This is the algebraic core of the Section 5.1 step that removes rows common to three
rowspaces.
-/
theorem submodule_triple_map_mkQ_inf_eq_bot {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (A B C : Submodule K E) :
    let H : Submodule K E := A ⊓ B ⊓ C
    ((A.map H.mkQ ⊓ B.map H.mkQ) ⊓ C.map H.mkQ) = ⊥ := by
  let H : Submodule K E := A ⊓ B ⊓ C
  change ((A.map H.mkQ ⊓ B.map H.mkQ) ⊓ C.map H.mkQ) = ⊥
  rw [eq_bot_iff]
  intro x hx
  rcases hx with ⟨hxAB, hxC⟩
  rcases hxAB with ⟨hxA, hxB⟩
  rcases hxA with ⟨a, haA, hxa⟩
  rcases hxB with ⟨b, hbB, hxb⟩
  rcases hxC with ⟨c, hcC, hxc⟩
  have hdiffAB : a - b ∈ H := by
    have hqeq : H.mkQ a = H.mkQ b := by
      rw [hxa, hxb]
    rw [Submodule.mkQ_apply] at hqeq
    exact (Submodule.Quotient.eq H).mp hqeq
  have hdiffAC : a - c ∈ H := by
    have hqeq : H.mkQ a = H.mkQ c := by
      rw [hxa, hxc]
    rw [Submodule.mkQ_apply] at hqeq
    exact (Submodule.Quotient.eq H).mp hqeq
  dsimp [H] at hdiffAB hdiffAC
  rcases hdiffAB with ⟨⟨_, hAB_B⟩, _⟩
  rcases hdiffAC with ⟨_, hAC_C⟩
  have haB : a ∈ B := by
    have hsum : a - b + b ∈ B := B.add_mem hAB_B hbB
    simpa using hsum
  have haC : a ∈ C := by
    have hsum : a - c + c ∈ C := C.add_mem hAC_C hcC
    simpa using hsum
  have haH : a ∈ H := by
    dsimp [H]
    exact ⟨⟨haA, haB⟩, haC⟩
  have hqa : H.mkQ a = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact haH
  rw [Submodule.mem_bot]
  rw [← hxa, hqa]

/--
If `A ⊓ B ⊓ C ⊓ D = ⊥`, then `A ⊓ B ⊓ C` is disjoint from `D`.
-/
theorem submodule_tripleIntersection_disjoint_fourth_of_fourfold_eq_bot {K E : Type*}
    [Ring K] [AddCommGroup E] [Module K E]
    {A B C D : Submodule K E} (hfour : A ⊓ B ⊓ C ⊓ D = ⊥) :
    Disjoint D (A ⊓ B ⊓ C) := by
  rw [Submodule.disjoint_def]
  intro x hxD hxABC
  have hx : x ∈ A ⊓ B ⊓ C ⊓ D := ⟨hxABC, hxD⟩
  rw [hfour] at hx
  exact hx

/--
If `A ⊓ B ⊓ C ⊓ D = ⊥`, the quotient map by `A ⊓ B ⊓ C` is injective on `D`.
-/
theorem submodule_tripleIntersection_mkQ_injective_on_fourth_of_fourfold_eq_bot
    {K E : Type*} [Ring K] [AddCommGroup E] [Module K E]
    {A B C D : Submodule K E} (hfour : A ⊓ B ⊓ C ⊓ D = ⊥) :
    Function.Injective (fun x : D => (A ⊓ B ⊓ C).mkQ (x : E)) :=
  mkQ_comp_subtype_injective_of_disjoint
    (submodule_tripleIntersection_disjoint_fourth_of_fourfold_eq_bot hfour)

/--
Section 5.1, removal of the four-wise intersection: the images of `A`, `B`, `C`, `D` in the
quotient by `A ⊓ B ⊓ C ⊓ D` have trivial four-wise intersection. This is the algebraic content
of setting the rows shared by all four rowspaces (`H₄`) to zero.
-/
theorem submodule_fourfold_map_mkQ_inf_eq_bot {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (A B C D : Submodule K E) :
    let H : Submodule K E := A ⊓ B ⊓ C ⊓ D
    (((A.map H.mkQ ⊓ B.map H.mkQ) ⊓ C.map H.mkQ) ⊓ D.map H.mkQ) = ⊥ := by
  let H : Submodule K E := A ⊓ B ⊓ C ⊓ D
  change (((A.map H.mkQ ⊓ B.map H.mkQ) ⊓ C.map H.mkQ) ⊓ D.map H.mkQ) = ⊥
  rw [eq_bot_iff]
  intro x hx
  rcases hx with ⟨hxABC, hxD⟩
  rcases hxABC with ⟨hxAB, hxC⟩
  rcases hxAB with ⟨hxA, hxB⟩
  rcases hxA with ⟨a, haA, hxa⟩
  rcases hxB with ⟨b, hbB, hxb⟩
  rcases hxC with ⟨c, hcC, hxc⟩
  rcases hxD with ⟨d, hdD, hxd⟩
  have hdiffAB : a - b ∈ H := by
    have hqeq : H.mkQ a = H.mkQ b := by
      rw [hxa, hxb]
    rw [Submodule.mkQ_apply] at hqeq
    exact (Submodule.Quotient.eq H).mp hqeq
  have hdiffAC : a - c ∈ H := by
    have hqeq : H.mkQ a = H.mkQ c := by
      rw [hxa, hxc]
    rw [Submodule.mkQ_apply] at hqeq
    exact (Submodule.Quotient.eq H).mp hqeq
  have hdiffAD : a - d ∈ H := by
    have hqeq : H.mkQ a = H.mkQ d := by
      rw [hxa, hxd]
    rw [Submodule.mkQ_apply] at hqeq
    exact (Submodule.Quotient.eq H).mp hqeq
  dsimp [H] at hdiffAB hdiffAC hdiffAD
  rcases hdiffAB with ⟨⟨⟨_, hAB_B⟩, _⟩, _⟩
  rcases hdiffAC with ⟨⟨⟨_, _⟩, hAC_C⟩, _⟩
  rcases hdiffAD with ⟨⟨⟨_, _⟩, _⟩, hAD_D⟩
  have haB : a ∈ B := by
    have hsum : a - b + b ∈ B := B.add_mem hAB_B hbB
    simpa using hsum
  have haC : a ∈ C := by
    have hsum : a - c + c ∈ C := C.add_mem hAC_C hcC
    simpa using hsum
  have haD : a ∈ D := by
    have hsum : a - d + d ∈ D := D.add_mem hAD_D hdD
    simpa using hsum
  have haH : a ∈ H := by
    dsimp [H]
    exact ⟨⟨⟨haA, haB⟩, haC⟩, haD⟩
  have hqa : H.mkQ a = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact haH
  rw [Submodule.mem_bot]
  rw [← hxa, hqa]

/--
Section 5.1, normalization by the four-wise intersection: if each of `A0, …, A3` lies in the sum
of the other three, then their images modulo `H = A0 ⊓ A1 ⊓ A2 ⊓ A3` have trivial four-wise
intersection, and each image still lies in the sum of the other three images.
-/
theorem FourCorrelation.QuotientRanks.fourwiseIntersectionQuotient_normalization {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (A0 A1 A2 A3 : Submodule K E)
    (h0 : A0 ≤ A1 ⊔ A2 ⊔ A3)
    (h1 : A1 ≤ A0 ⊔ A2 ⊔ A3)
    (h2 : A2 ≤ A0 ⊔ A1 ⊔ A3)
    (h3 : A3 ≤ A0 ⊔ A1 ⊔ A2) :
    let H : Submodule K E := A0 ⊓ A1 ⊓ A2 ⊓ A3
    (((A0.map H.mkQ ⊓ A1.map H.mkQ) ⊓ A2.map H.mkQ) ⊓ A3.map H.mkQ =
        ⊥) ∧
      A0.map H.mkQ ≤ A1.map H.mkQ ⊔ A2.map H.mkQ ⊔ A3.map H.mkQ ∧
      A1.map H.mkQ ≤ A0.map H.mkQ ⊔ A2.map H.mkQ ⊔ A3.map H.mkQ ∧
      A2.map H.mkQ ≤ A0.map H.mkQ ⊔ A1.map H.mkQ ⊔ A3.map H.mkQ ∧
      A3.map H.mkQ ≤ A0.map H.mkQ ⊔ A1.map H.mkQ ⊔ A2.map H.mkQ := by
  dsimp only
  constructor
  · exact submodule_fourfold_map_mkQ_inf_eq_bot A0 A1 A2 A3
  constructor
  · exact submodule_map_mkQ_le_triple_sup_of_le_triple_sup
      (N := A0 ⊓ A1 ⊓ A2 ⊓ A3) h0
  constructor
  · exact submodule_map_mkQ_le_triple_sup_of_le_triple_sup
      (N := A0 ⊓ A1 ⊓ A2 ⊓ A3) h1
  constructor
  · exact submodule_map_mkQ_le_triple_sup_of_le_triple_sup
      (N := A0 ⊓ A1 ⊓ A2 ⊓ A3) h2
  · exact submodule_map_mkQ_le_triple_sup_of_le_triple_sup
      (N := A0 ⊓ A1 ⊓ A2 ⊓ A3) h3

/--
Section 5.1, row counts after quotienting by `H = A0 ⊓ A1 ⊓ A2 ⊓ A3`: for each `j`,
`dim (Aj.map H.mkQ) + dim H = dim Aj`.
-/
theorem FourCorrelation.QuotientRanks.fourwiseIntersectionQuotient_finrank_splits {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (A0 A1 A2 A3 : Submodule K E) :
    let H : Submodule K E := A0 ⊓ A1 ⊓ A2 ⊓ A3
    Module.finrank K (A0.map H.mkQ) + Module.finrank K H = Module.finrank K A0 ∧
      Module.finrank K (A1.map H.mkQ) + Module.finrank K H = Module.finrank K A1 ∧
        Module.finrank K (A2.map H.mkQ) + Module.finrank K H = Module.finrank K A2 ∧
          Module.finrank K (A3.map H.mkQ) + Module.finrank K H =
            Module.finrank K A3 := by
  dsimp only
  let H : Submodule K E := A0 ⊓ A1 ⊓ A2 ⊓ A3
  have hH0 : H ≤ A0 := by
    intro x hx
    exact hx.1.1.1
  have hH1 : H ≤ A1 := by
    intro x hx
    exact hx.1.1.2
  have hH2 : H ≤ A2 := by
    intro x hx
    exact hx.1.2
  have hH3 : H ≤ A3 := by
    intro x hx
    exact hx.2
  constructor
  · have hsplit :=
      NormalForm.PullbackBasis.finrank_quotientImage_add_kernelPart_eq (W := A0) (N := H)
    have hker : Module.finrank K (H.comap A0.subtype) = Module.finrank K H :=
      finrank_comap_subtype_eq_of_le H A0 hH0
    rw [hker] at hsplit
    exact hsplit
  constructor
  · have hsplit :=
      NormalForm.PullbackBasis.finrank_quotientImage_add_kernelPart_eq (W := A1) (N := H)
    have hker : Module.finrank K (H.comap A1.subtype) = Module.finrank K H :=
      finrank_comap_subtype_eq_of_le H A1 hH1
    rw [hker] at hsplit
    exact hsplit
  constructor
  · have hsplit :=
      NormalForm.PullbackBasis.finrank_quotientImage_add_kernelPart_eq (W := A2) (N := H)
    have hker : Module.finrank K (H.comap A2.subtype) = Module.finrank K H :=
      finrank_comap_subtype_eq_of_le H A2 hH2
    rw [hker] at hsplit
    exact hsplit
  · have hsplit :=
      NormalForm.PullbackBasis.finrank_quotientImage_add_kernelPart_eq (W := A3) (N := H)
    have hker : Module.finrank K (H.comap A3.subtype) = Module.finrank K H :=
      finrank_comap_subtype_eq_of_le H A3 hH3
    rw [hker] at hsplit
    exact hsplit

/--
Section 5.1, total row count after quotienting by `H = A0 ⊓ A1 ⊓ A2 ⊓ A3`: the dimensions of the
four images plus `4 * dim H` equal `dim A0 + dim A1 + dim A2 + dim A3`.
-/
theorem FourCorrelation.QuotientRanks.fourwiseIntersectionQuotient_total_finrank_eq {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (A0 A1 A2 A3 : Submodule K E) :
    let H : Submodule K E := A0 ⊓ A1 ⊓ A2 ⊓ A3
    Module.finrank K (A0.map H.mkQ) + Module.finrank K (A1.map H.mkQ) +
          Module.finrank K (A2.map H.mkQ) + Module.finrank K (A3.map H.mkQ) +
        4 * Module.finrank K H =
      Module.finrank K A0 + Module.finrank K A1 + Module.finrank K A2 +
        Module.finrank K A3 := by
  dsimp only
  have hsplits :=
    FourCorrelation.QuotientRanks.fourwiseIntersectionQuotient_finrank_splits A0 A1 A2 A3
  dsimp only at hsplits
  omega

/--
If the four-wise intersection block is nonzero, quotienting by it strictly
decreases the row count of each of the four rowspaces.
-/
theorem FourCorrelation.QuotientRanks.fourwiseIntersectionQuotient_finrank_lt_of_common_pos
    {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (A0 A1 A2 A3 : Submodule K E) :
    let H : Submodule K E := A0 ⊓ A1 ⊓ A2 ⊓ A3
    0 < Module.finrank K H →
      Module.finrank K (A0.map H.mkQ) < Module.finrank K A0 ∧
        Module.finrank K (A1.map H.mkQ) < Module.finrank K A1 ∧
          Module.finrank K (A2.map H.mkQ) < Module.finrank K A2 ∧
            Module.finrank K (A3.map H.mkQ) < Module.finrank K A3 := by
  dsimp only
  intro hpos
  have hsplits :=
    FourCorrelation.QuotientRanks.fourwiseIntersectionQuotient_finrank_splits A0 A1 A2 A3
  dsimp only at hsplits
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  · omega

/--
If the four-wise intersection block is nonzero, the total remaining row count
of the four quotient rowspaces is strictly smaller than the original total row
count.
-/
theorem FourCorrelation.QuotientRanks.fourwiseIntersectionQuotient_total_finrank_lt_of_common_pos
    {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (A0 A1 A2 A3 : Submodule K E) :
    let H : Submodule K E := A0 ⊓ A1 ⊓ A2 ⊓ A3
    0 < Module.finrank K H →
      Module.finrank K (A0.map H.mkQ) + Module.finrank K (A1.map H.mkQ) +
          Module.finrank K (A2.map H.mkQ) + Module.finrank K (A3.map H.mkQ) <
        Module.finrank K A0 + Module.finrank K A1 + Module.finrank K A2 +
          Module.finrank K A3 := by
  dsimp only
  intro hpos
  have htotal :=
    FourCorrelation.QuotientRanks.fourwiseIntersectionQuotient_total_finrank_eq A0 A1 A2 A3
  dsimp only at htotal
  omega

/--
Section 5.1, removal of a three-wise intersection: if `A0 ⊓ A1 ⊓ A2 ⊓ A3 = ⊥` and each `Aj` lies
in the sum of the other three, then quotienting by `H = A0 ⊓ A1 ⊓ A2` makes the triple
intersection of the images of `A0, A1, A2` trivial, is injective on `A3`, and preserves the four
containments.
-/
theorem FourCorrelation.QuotientRanks.threewiseIntersectionQuotient_step {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (A0 A1 A2 A3 : Submodule K E)
    (hfour : A0 ⊓ A1 ⊓ A2 ⊓ A3 = ⊥)
    (h0 : A0 ≤ A1 ⊔ A2 ⊔ A3)
    (h1 : A1 ≤ A0 ⊔ A2 ⊔ A3)
    (h2 : A2 ≤ A0 ⊔ A1 ⊔ A3)
    (h3 : A3 ≤ A0 ⊔ A1 ⊔ A2) :
    let H : Submodule K E := A0 ⊓ A1 ⊓ A2
    ((A0.map H.mkQ ⊓ A1.map H.mkQ) ⊓ A2.map H.mkQ = ⊥) ∧
      Function.Injective (fun x : A3 => H.mkQ (x : E)) ∧
      A0.map H.mkQ ≤ A1.map H.mkQ ⊔ A2.map H.mkQ ⊔ A3.map H.mkQ ∧
      A1.map H.mkQ ≤ A0.map H.mkQ ⊔ A2.map H.mkQ ⊔ A3.map H.mkQ ∧
      A2.map H.mkQ ≤ A0.map H.mkQ ⊔ A1.map H.mkQ ⊔ A3.map H.mkQ ∧
      A3.map H.mkQ ≤ A0.map H.mkQ ⊔ A1.map H.mkQ ⊔ A2.map H.mkQ := by
  dsimp only
  constructor
  · exact submodule_triple_map_mkQ_inf_eq_bot A0 A1 A2
  constructor
  · exact submodule_tripleIntersection_mkQ_injective_on_fourth_of_fourfold_eq_bot
      hfour
  constructor
  · exact submodule_map_mkQ_le_triple_sup_of_le_triple_sup
      (N := A0 ⊓ A1 ⊓ A2) h0
  constructor
  · exact submodule_map_mkQ_le_triple_sup_of_le_triple_sup
      (N := A0 ⊓ A1 ⊓ A2) h1
  constructor
  · exact submodule_map_mkQ_le_triple_sup_of_le_triple_sup
      (N := A0 ⊓ A1 ⊓ A2) h2
  · exact submodule_map_mkQ_le_triple_sup_of_le_triple_sup
      (N := A0 ⊓ A1 ⊓ A2) h3

/--
If `W` is not contained in `N`, its image in `E ⧸ N` has positive dimension.
-/
theorem submodule_quotientImage_finrank_pos_of_not_le {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (W N : Submodule K E) (hnot : ¬ W ≤ N) :
    0 < Module.finrank K (W.map N.mkQ) := by
  by_contra hpos
  have hzero : Module.finrank K (W.map N.mkQ) = 0 := Nat.eq_zero_of_not_pos hpos
  have hbot : W.map N.mkQ = ⊥ := (Submodule.finrank_eq_zero).mp hzero
  exact hnot ((submodule_map_mkQ_eq_bot_iff_le W N).1 hbot)

/--
`dim (P ⊔ Q) = dim P + dim (Q.map P.mkQ)`: adjoining `Q` to `P` adds the dimension of the image
of `Q` in the quotient by `P`.
-/
theorem finrank_sup_eq_finrank_add_quotientImage {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (P Q : Submodule K E) [FiniteDimensional K P] [FiniteDimensional K Q] :
    Module.finrank K ↥(P ⊔ Q) =
      Module.finrank K P + Module.finrank K (Q.map P.mkQ) := by
  have hquot := NormalForm.PullbackBasis.finrank_quotientImage_add_kernelPart_eq
    (W := Q) (N := P)
  have hinf := Submodule.finrank_sup_add_finrank_inf_eq P Q
  have hker :
      Module.finrank K (P.comap Q.subtype) = Module.finrank K ↥(P ⊓ Q) :=
    finrank_comap_subtype_eq_inf P Q
  omega

/-- A fixed finite basis of the quotient image `W.map N.mkQ`. -/
noncomputable def quotientImageFinBasis {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (W N : Submodule K E) [Module.Finite K (W.map N.mkQ)] :
    Module.Basis (Fin (Module.finrank K (W.map N.mkQ))) K (W.map N.mkQ) :=
  Module.finBasisOfFinrankEq K (W.map N.mkQ) rfl

/-- Lift the fixed quotient-image basis back into `W`. -/
noncomputable def quotientImageBasisLift {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (W N : Submodule K E) [Module.Finite K (W.map N.mkQ)] :
    Fin (Module.finrank K (W.map N.mkQ)) → W :=
  fun j =>
    let q : W.map N.mkQ := quotientImageFinBasis W N j
    let hq : (q : E ⧸ N) ∈ W.map N.mkQ := q.2
    ⟨Classical.choose hq, (Classical.choose_spec hq).1⟩

/-- The chosen quotient-image lift maps back to the selected quotient-image basis vector. -/
theorem quotientImageBasisLift_mkQ {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (W N : Submodule K E) [Module.Finite K (W.map N.mkQ)]
    (j : Fin (Module.finrank K (W.map N.mkQ))) :
    (N.mkQ.comp W.subtype) (quotientImageBasisLift W N j) =
      (quotientImageFinBasis W N j : E ⧸ N) := by
  dsimp [quotientImageBasisLift]
  exact (Classical.choose_spec (quotientImageFinBasis W N j).2).2

/-- The quotient images of the lifted quotient-image basis are linearly independent. -/
theorem quotientImageBasisLift_image_linearIndependent {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (W N : Submodule K E) [Module.Finite K (W.map N.mkQ)] :
    LinearIndependent K ((N.mkQ.comp W.subtype) ∘ quotientImageBasisLift W N) := by
  have hbasis : LinearIndependent K
      ((W.map N.mkQ).subtype ∘ quotientImageFinBasis W N) :=
    LinearIndependent.map' (quotientImageFinBasis W N).linearIndependent
      (W.map N.mkQ).subtype (Submodule.ker_subtype _)
  convert hbasis using 1
  ext j
  exact quotientImageBasisLift_mkQ W N j

/-- The lifted quotient-image basis spans the full quotient image after applying `mkQ`. -/
theorem quotientImageBasisLift_image_span {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (W N : Submodule K E) [Module.Finite K (W.map N.mkQ)] :
    (Submodule.span K (Set.range (quotientImageBasisLift W N))).map
        (N.mkQ.comp W.subtype) = W.map N.mkQ := by
  rw [Submodule.map_span]
  have hbasis_map :
      Submodule.span K (((W.map N.mkQ).subtype) ''
        Set.range (quotientImageFinBasis W N)) = W.map N.mkQ := by
    calc
      Submodule.span K (((W.map N.mkQ).subtype) ''
          Set.range (quotientImageFinBasis W N)) =
          (Submodule.span K (Set.range (quotientImageFinBasis W N))).map
            (W.map N.mkQ).subtype := by
            rw [Submodule.map_span]
      _ = (⊤ : Submodule K (W.map N.mkQ)).map (W.map N.mkQ).subtype := by
            rw [(quotientImageFinBasis W N).span_eq]
      _ = W.map N.mkQ := by
            ext y
            constructor
            · rintro ⟨x, _hx, rfl⟩
              exact x.2
            · intro hy
              exact ⟨⟨y, hy⟩, trivial, rfl⟩
  have hset : (⇑(N.mkQ.comp W.subtype) '' Set.range (quotientImageBasisLift W N)) =
      (⇑(W.map N.mkQ).subtype '' Set.range (quotientImageFinBasis W N)) := by
    ext y
    constructor
    · rintro ⟨x, ⟨j, rfl⟩, rfl⟩
      exact ⟨quotientImageFinBasis W N j, ⟨j, rfl⟩,
        (quotientImageBasisLift_mkQ W N j).symm⟩
    · rintro ⟨x, ⟨j, rfl⟩, rfl⟩
      exact ⟨quotientImageBasisLift W N j, ⟨j, rfl⟩,
        quotientImageBasisLift_mkQ W N j⟩
  rw [hset]
  exact hbasis_map

/-- A fixed finite basis of the part of `W` killed by the quotient map by `N`. -/
noncomputable def quotientKernelFinBasis {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (W N : Submodule K E) [Module.Finite K (N.comap W.subtype)] :
    Module.Basis (Fin (Module.finrank K (N.comap W.subtype))) K
      (N.comap W.subtype) :=
  Module.finBasisOfFinrankEq K (N.comap W.subtype) rfl

/-- Include the fixed kernel-part basis into `W`. -/
noncomputable def quotientKernelBasisInclusion {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (W N : Submodule K E) [Module.Finite K (N.comap W.subtype)] :
    Fin (Module.finrank K (N.comap W.subtype)) → W :=
  fun j => quotientKernelFinBasis W N j

/-- The included kernel-part basis is linearly independent in `W`. -/
theorem quotientKernelBasisInclusion_linearIndependent {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (W N : Submodule K E) [Module.Finite K (N.comap W.subtype)] :
    LinearIndependent K (quotientKernelBasisInclusion W N) := by
  exact LinearIndependent.map' (quotientKernelFinBasis W N).linearIndependent
    (N.comap W.subtype).subtype (Submodule.ker_subtype _)

/-- The included kernel-part basis spans the quotient kernel inside `W`. -/
theorem quotientKernelBasisInclusion_span {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (W N : Submodule K E) [Module.Finite K (N.comap W.subtype)] :
    Submodule.span K (Set.range (quotientKernelBasisInclusion W N)) =
      N.comap W.subtype := by
  have hrange : Set.range (quotientKernelBasisInclusion W N) =
      (⇑(N.comap W.subtype).subtype) '' Set.range (quotientKernelFinBasis W N) := by
    rw [← Set.range_comp]
    rfl
  rw [hrange]
  calc
    Submodule.span K ((⇑(N.comap W.subtype).subtype) ''
        Set.range (quotientKernelFinBasis W N)) =
        (Submodule.span K (Set.range (quotientKernelFinBasis W N))).map
          (N.comap W.subtype).subtype := by
          rw [Submodule.map_span]
    _ = (⊤ : Submodule K (N.comap W.subtype)).map (N.comap W.subtype).subtype := by
          rw [(quotientKernelFinBasis W N).span_eq]
    _ = N.comap W.subtype := by
          ext x
          constructor
          · rintro ⟨y, _hy, rfl⟩
            exact y.2
          · intro hx
            exact ⟨⟨x, hx⟩, trivial, rfl⟩

/--
Chosen representatives in `W` of a family in the quotient image `W.map N.mkQ`.
-/
noncomputable def submoduleQuotientFamilyLift {K E ι : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (W N : Submodule K E) (q : ι → E ⧸ N)
    (hmem : ∀ j, q j ∈ W.map N.mkQ) : ι → W :=
  fun j =>
    Classical.choose
      (show q j ∈ LinearMap.range (N.mkQ.comp W.subtype) from by
        rw [NormalForm.PullbackBasis.submoduleQuotientRange_eq_map W N]
        exact hmem j)

/-- Each chosen representative maps to the given quotient vector. -/
theorem submoduleQuotientFamilyLift_mkQ {K E ι : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (W N : Submodule K E) (q : ι → E ⧸ N)
    (hmem : ∀ j, q j ∈ W.map N.mkQ) (j : ι) :
    (N.mkQ.comp W.subtype) (submoduleQuotientFamilyLift W N q hmem j) = q j := by
  dsimp [submoduleQuotientFamilyLift]
  exact Classical.choose_spec
    (show q j ∈ LinearMap.range (N.mkQ.comp W.subtype) from by
      rw [NormalForm.PullbackBasis.submoduleQuotientRange_eq_map W N]
      exact hmem j)

/-- If the quotient family is linearly independent, so are the images of its chosen lifts. -/
theorem submoduleQuotientFamilyLift_image_linearIndependent {K E ι : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (W N : Submodule K E) (q : ι → E ⧸ N)
    (hmem : ∀ j, q j ∈ W.map N.mkQ)
    (hq : LinearIndependent K q) :
    LinearIndependent K
      ((N.mkQ.comp W.subtype) ∘ submoduleQuotientFamilyLift W N q hmem) := by
  have hfun :
      (N.mkQ.comp W.subtype) ∘ submoduleQuotientFamilyLift W N q hmem = q := by
    funext j
    exact submoduleQuotientFamilyLift_mkQ W N q hmem j
  rw [hfun]
  exact hq

/--
If the quotient family spans `W.map N.mkQ`, so do the images of its chosen lifts.
-/
theorem submoduleQuotientFamilyLift_image_span {K E ι : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (W N : Submodule K E) (q : ι → E ⧸ N)
    (hmem : ∀ j, q j ∈ W.map N.mkQ)
    (hq_span : Submodule.span K (Set.range q) = W.map N.mkQ) :
    (Submodule.span K (Set.range (submoduleQuotientFamilyLift W N q hmem))).map
        (N.mkQ.comp W.subtype) =
      W.map N.mkQ := by
  have hfun :
      (N.mkQ.comp W.subtype) ∘ submoduleQuotientFamilyLift W N q hmem = q := by
    funext j
    exact submoduleQuotientFamilyLift_mkQ W N q hmem j
  rw [Submodule.map_span, ← Set.range_comp]
  change Submodule.span K
      (Set.range
        ((N.mkQ.comp W.subtype) ∘ submoduleQuotientFamilyLift W N q hmem)) =
    W.map N.mkQ
  rw [hfun, hq_span]

/--
A basis `q` of the quotient image `W.map N.mkQ` (linearly independent and spanning it) lifts to
`W` with the same index set; the lifts together with the canonical basis of `W ∩ N` are linearly
independent in `E` and span `W`, and `dim W = |ι| + dim (W ∩ N)`.
-/
theorem exists_submoduleQuotientFamilyLift_completion_ambient {K E ι : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (W N : Submodule K E) [Fintype ι] [Module.Finite K (N.comap W.subtype)]
    (q : ι → E ⧸ N)
    (hq_ind : LinearIndependent K q)
    (hq_span : Submodule.span K (Set.range q) = W.map N.mkQ) :
    ∃ lift : ι → W,
      (∀ j, (N.mkQ.comp W.subtype) (lift j) = q j) ∧
        LinearIndependent K
          (fun s : ι ⊕ Fin (Module.finrank K (N.comap W.subtype)) =>
            ((Sum.elim lift (quotientKernelBasisInclusion W N) s : W) : E)) ∧
          Submodule.span K
              (Set.range fun s : ι ⊕ Fin (Module.finrank K (N.comap W.subtype)) =>
                ((Sum.elim lift (quotientKernelBasisInclusion W N) s : W) : E)) =
            W ∧
            Module.finrank K W =
              Fintype.card ι + Module.finrank K (N.comap W.subtype) := by
  have hmem : ∀ j, q j ∈ W.map N.mkQ := by
    intro j
    rw [← hq_span]
    exact Submodule.subset_span ⟨j, rfl⟩
  let lift := submoduleQuotientFamilyLift W N q hmem
  let kernel := quotientKernelBasisInclusion W N
  have hlift : ∀ j, (N.mkQ.comp W.subtype) (lift j) = q j := by
    intro j
    exact submoduleQuotientFamilyLift_mkQ W N q hmem j
  have hq_ind_lift : LinearIndependent K ((N.mkQ.comp W.subtype) ∘ lift) := by
    exact submoduleQuotientFamilyLift_image_linearIndependent W N q hmem hq_ind
  have hq_span_lift :
      (Submodule.span K (Set.range lift)).map (N.mkQ.comp W.subtype) =
        W.map N.mkQ := by
    exact submoduleQuotientFamilyLift_image_span W N q hmem hq_span
  have hk_ind : LinearIndependent K kernel := by
    dsimp [kernel]
    exact quotientKernelBasisInclusion_linearIndependent W N
  have hk_span : Submodule.span K (Set.range kernel) = N.comap W.subtype := by
    dsimp [kernel]
    exact quotientKernelBasisInclusion_span W N
  refine ⟨lift, hlift, ?_, ?_, ?_⟩
  · exact NormalForm.PullbackBasis.submoduleQuotientPullback_ambient_linearIndependent
      W N lift kernel hq_ind_lift hk_ind (by rw [hk_span])
  · exact NormalForm.PullbackBasis.submoduleQuotientPullback_ambient_span_eq
      W N lift kernel hq_span_lift (by rw [hk_span])
  · let b := NormalForm.PullbackBasis.submoduleQuotientPullbackCompletionBasis
      W N lift kernel hq_ind_lift hq_span_lift hk_ind hk_span
    calc
      Module.finrank K W =
          Fintype.card (ι ⊕ Fin (Module.finrank K (N.comap W.subtype))) := by
            exact Module.finrank_eq_card_basis b
      _ = Fintype.card ι + Module.finrank K (N.comap W.subtype) := by
            simp

/--
Canonical quotient-pullback basis for a submodule `W`: first the fresh quotient
image modulo `N`, then the part of `W` killed by quotienting by `N`.
-/
noncomputable def submoduleQuotientPullbackCanonicalBasis {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (W N : Submodule K E)
    [Module.Finite K (W.map N.mkQ)] [Module.Finite K (N.comap W.subtype)] :
    Module.Basis
      (Fin (Module.finrank K (W.map N.mkQ)) ⊕
        Fin (Module.finrank K (N.comap W.subtype))) K W :=
  NormalForm.PullbackBasis.submoduleQuotientPullbackCompletionBasis W N
    (quotientImageBasisLift W N) (quotientKernelBasisInclusion W N)
    (quotientImageBasisLift_image_linearIndependent W N)
    (quotientImageBasisLift_image_span W N)
    (quotientKernelBasisInclusion_linearIndependent W N)
    (quotientKernelBasisInclusion_span W N)

/--
Lemma 5.1, row count of the omitted rowspace: the dimension of its image modulo the span of the
other three rowspaces plus the dimension of its intersection with that span is `i`.
-/
theorem FourCorrelation.QuotientRanks.rowSpace_quotientImage_add_kernelPart_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    Module.finrank F2 ((A s).rowSpace.map (otherThreeRowSpaceSpan A s).mkQ) +
        Module.finrank F2 ((otherThreeRowSpaceSpan A s).comap (A s).rowSpace.subtype) =
      i := by
  have h := NormalForm.PullbackBasis.finrank_quotientImage_add_kernelPart_eq
    (W := (A s).rowSpace) (N := otherThreeRowSpaceSpan A s)
  rw [FullRowRankMap.finrank_rowSpace] at h
  simpa using h

/--
Lemma 5.1: if the omitted rowspace is not contained in the span of the other three, its image in
the quotient by that span has positive dimension.
-/
theorem FourCorrelation.QuotientRanks.rowSpace_quotientImage_finrank_pos_of_not_le
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4)
    (hnot : ¬ (A s).rowSpace ≤ otherThreeRowSpaceSpan A s) :
    0 < Module.finrank F2 ((A s).rowSpace.map (otherThreeRowSpaceSpan A s).mkQ) := by
  exact submodule_quotientImage_finrank_pos_of_not_le (A s).rowSpace
    (otherThreeRowSpaceSpan A s) hnot

/-- The image of the omitted rowspace modulo the span of the other three has dimension at most
`i`. -/
theorem FourCorrelation.QuotientRanks.rowSpace_quotientImage_finrank_le_rows
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    Module.finrank F2 ((A s).rowSpace.map (otherThreeRowSpaceSpan A s).mkQ) ≤ i := by
  have h := FourCorrelation.QuotientRanks.rowSpace_quotientImage_add_kernelPart_eq A s
  omega

/--
If the omitted rowspace is not contained in the span of the other three, the dimension of its
image in the quotient is positive and at most `i`.
-/
theorem FourCorrelation.QuotientRanks.rowSpace_quotientImage_finrank_pos_le_rows_of_not_le
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4)
    (hnot : ¬ (A s).rowSpace ≤ otherThreeRowSpaceSpan A s) :
    0 < Module.finrank F2 ((A s).rowSpace.map (otherThreeRowSpaceSpan A s).mkQ) ∧
      Module.finrank F2 ((A s).rowSpace.map (otherThreeRowSpaceSpan A s).mkQ) ≤ i := by
  exact ⟨FourCorrelation.QuotientRanks.rowSpace_quotientImage_finrank_pos_of_not_le A s hnot,
    FourCorrelation.QuotientRanks.rowSpace_quotientImage_finrank_le_rows A s⟩

/--
Lemma 5.1, dimension gain: the dimension of the span of the other three rowspaces plus that of
the image of the omitted rowspace modulo it is the dimension of the span of all four.
-/
theorem FourCorrelation.QuotientRanks.rowSpace_quotientImage_add_otherThreeDim_eq_fourRowSpaceDim
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    otherThreeRowSpaceDim A s +
        Module.finrank F2 ((A s).rowSpace.map (otherThreeRowSpaceSpan A s).mkQ) =
      fourRowSpaceDim A := by
  have h := finrank_sup_eq_finrank_add_quotientImage
    (P := otherThreeRowSpaceSpan A s) (Q := (A s).rowSpace)
  rw [otherThreeRowSpaceSpan_sup_self_eq_fourRowSpaceSpan] at h
  simpa [fourRowSpaceDim, otherThreeRowSpaceDim, Nat.add_comm] using h.symm

/--
The image of the span of all four rowspaces modulo the span of the other three equals the image
of the omitted rowspace.
-/
theorem FourCorrelation.QuotientRanks.fourRowSpaceSpan_quotientImage_eq_rowSpace_quotientImage
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    (fourRowSpaceSpan A).map (otherThreeRowSpaceSpan A s).mkQ =
      (A s).rowSpace.map (otherThreeRowSpaceSpan A s).mkQ := by
  rw [← otherThreeRowSpaceSpan_sup_self_eq_fourRowSpaceSpan]
  exact submodule_sup_map_mkQ_eq_right (otherThreeRowSpaceSpan A s) (A s).rowSpace

/--
The intersection of the span of all four rowspaces with the span of the other three (the kernel
of the quotient map) has the dimension of the span of the other three.
-/
theorem FourCorrelation.QuotientRanks.fourRowSpaceSpan_quotientKernel_finrank_eq_otherThreeDim
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    Module.finrank F2
        ((otherThreeRowSpaceSpan A s).comap (fourRowSpaceSpan A).subtype) =
      otherThreeRowSpaceDim A s := by
  exact finrank_comap_subtype_eq_of_le (otherThreeRowSpaceSpan A s) (fourRowSpaceSpan A)
    (otherThreeRowSpaceSpan_le_fourRowSpaceSpan A s)

end Grassmann.Pseudorandom
