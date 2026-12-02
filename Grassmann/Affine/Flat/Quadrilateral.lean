import Grassmann.Affine.Gluing.ExactAffine

/-!
# Parallelograms lie in affine flats

If `2 ≤ h ≤ dim V`, every parallelogram `x, x + a, x + b, x + a + b` in `V` is contained in some
affine `h`-flat (`quadrilateralCover_of_two_le`): the span of `a` and `b` has dimension at most
`2`, so it lies in an `h`-dimensional subspace `H`, and `x + H` contains the parallelogram. This is
the geometric hypothesis `QuadrilateralCover` of the exact gluing theorem in
`Grassmann.Affine.Gluing.ExactAffine`, which therefore holds unconditionally in this range
(`exists_global_affine_of_exact_adjacent_agreement_of_two_le`).

The linear-algebra input is `LinFlat.exists_containing_submodule`, proved by shrinking the whole
space one dimension at a time while keeping a fixed subspace inside.
-/

namespace Grassmann.Affine

noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

namespace LinFlat

variable [FiniteDimensional K V]

/-- The whole ambient space as a linear flat of dimension `finrank K V`. -/
def topFlat : LinFlat K V (Module.finrank K V) where
  carrier := ⊤
  finrank_eq := by rw [finrank_top]

/--
Every subspace of dimension at most `h` lies in an `h`-dimensional subspace, provided
`h ≤ finrank K V`.

The proof starts from the whole space and repeatedly applies `exists_pred_subflat_between` to
shrink by one dimension while keeping the given subspace inside.
-/
theorem exists_containing_submodule (W : Submodule K V) {h : ℕ}
    (hW : Module.finrank K W ≤ h) (hV : h ≤ Module.finrank K V) :
    ∃ H : LinFlat K V h, W ≤ H.carrier := by
  classical
  have aux : ∀ gap m : ℕ, m - h = gap → h ≤ m →
      ∀ A : LinFlat K V m, W ≤ A.carrier → ∃ H : LinFlat K V h, W ≤ H.carrier := by
    intro gap
    induction gap using Nat.strong_induction_on with
    | ind gap ih =>
        intro m hgap hhm A hWA
        by_cases hm : m = h
        · subst m
          exact ⟨A, hWA⟩
        · have hlt : h < m := lt_of_le_of_ne hhm (fun heq => hm heq.symm)
          have hWlt : Module.finrank K W < m := lt_of_le_of_lt hW hlt
          rcases exists_pred_subflat_between A hWA hWlt with ⟨C, hWC, _hCA⟩
          have hhm1 : h ≤ m - 1 := by omega
          have hgaplt : (m - 1) - h < gap := by omega
          exact ih ((m - 1) - h) hgaplt (m - 1) rfl hhm1 C hWC
  exact aux (Module.finrank K V - h) (Module.finrank K V) rfl hV topFlat
    (by intro x _hx; exact Submodule.mem_top)

end LinFlat

namespace CarrierAffFlat

/-- The span of two vectors has dimension at most two. -/
theorem pairSpan_finrank_le_two (a b : V) :
    Module.finrank K (Submodule.span K ({a, b} : Set V)) ≤ 2 := by
  classical
  have hle := finrank_span_finset_le_card (R := K) (M := V) (s := ({a, b} : Finset V))
  have hset : (({a, b} : Finset V) : Set V) = ({a, b} : Set V) := by
    ext x
    simp
  rw [← hset]
  exact hle.trans Finset.card_le_two

/-- `y` lies on the affine flat `x + W` exactly when `y - x ∈ W`. -/
theorem mem_throughFlat_iff (x y : V) {h : ℕ} (W : LinFlat K V h) :
    y ∈ (throughFlat (K := K) (V := V) x W).carrier ↔ y - x ∈ W.carrier := by
  change
    Submodule.Quotient.mk (p := W.carrier) y =
        Submodule.Quotient.mk (p := W.carrier) x ↔
      y - x ∈ W.carrier
  exact (Submodule.Quotient.eq (p := W.carrier) (x := y) (y := x))

variable [FiniteDimensional K V]

/--
If `2 ≤ h ≤ finrank K V`, every parallelogram `x, x + a, x + b, x + a + b` is contained in some
affine `h`-flat.
-/
theorem quadrilateralCover_of_two_le {h : ℕ}
    (h2 : 2 ≤ h) (hV : h ≤ Module.finrank K V) :
    QuadrilateralCover (K := K) (V := V) h := by
  intro x a b
  let W : Submodule K V := Submodule.span K ({a, b} : Set V)
  have hW_le_h : Module.finrank K W ≤ h :=
    (pairSpan_finrank_le_two (K := K) (V := V) a b).trans h2
  rcases LinFlat.exists_containing_submodule W hW_le_h hV with ⟨H, hWH⟩
  refine ⟨throughFlat x H, ?_, ?_, ?_, ?_⟩
  · exact mem_throughFlat_self x H
  · rw [mem_throughFlat_iff]
    have haW : a ∈ W :=
      Submodule.subset_span (by simp)
    have hsub : x + a - x = a := by
      abel
    simpa [hsub] using hWH haW
  · rw [mem_throughFlat_iff]
    have hbW : b ∈ W :=
      Submodule.subset_span (by simp)
    have hsub : x + b - x = b := by
      abel
    simpa [hsub] using hWH hbW
  · rw [mem_throughFlat_iff]
    have haW : a ∈ W :=
      Submodule.subset_span (by simp)
    have hbW : b ∈ W :=
      Submodule.subset_span (by simp)
    have habW : a + b ∈ W := W.add_mem haW hbW
    have hsub : x + a + b - x = a + b := by
      abel
    simpa [hsub] using hWH habW

/-- There is an `h`-dimensional subspace whenever `h ≤ finrank K V`. -/
theorem nonempty_linFlat_of_le_finrank {h : ℕ}
    (hV : h ≤ Module.finrank K V) : Nonempty (LinFlat K V h) := by
  rcases LinFlat.exists_containing_submodule (K := K) (V := V) (⊥ : Submodule K V)
      (h := h) (by simp) hV with ⟨H, _hH⟩
  exact ⟨H⟩

/--
Exact gluing of affine local functions for `2 ≤ h ≤ finrank K V`: if each affine `h`-flat `S`
carries an affine function `P S`, and any two flats with adjacent directions (intersecting in
dimension `h - 1`) agree at every common point, then there are a linear map `L` and a constant `c`
with `P S x = L x + c` for every flat `S` and every point `x ∈ S`.

This is `exists_global_affine_of_exact_adjacent_agreement` with its parallelogram-cover hypothesis
and the existence of an `h`-dimensional subspace both supplied by this file.
-/
theorem exists_global_affine_of_exact_adjacent_agreement_of_two_le {h : ℕ}
    (h2 : 2 ≤ h) (hV : h ≤ Module.finrank K V)
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S)
    (hagree : AdjacentPointAgreement P) :
    ∃ L : V →ₗ[K] K, ∃ c : K,
      ∀ (S : CarrierAffFlat K V h) (x : V) (hx : x ∈ S.carrier),
        (P S).evalAt x hx = L x + c := by
  let : Nonempty (LinFlat K V h) := nonempty_linFlat_of_le_finrank (K := K) (V := V) hV
  exact exists_global_affine_of_exact_adjacent_agreement P hagree
    (quadrilateralCover_of_two_le (K := K) (V := V) h2 hV)

end CarrierAffFlat

end

end Grassmann.Affine
