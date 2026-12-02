import Grassmann.DegreeOne.Duality
import Grassmann.DegreeOne.SemilinearTransport
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Reducing the Grassmann classification to rank two

The induction in Filmus–Ihringer Theorem 4.15 reduces the ambient rank and
the tested rank by one while preserving codimension. Annihilator duality
allows the smaller of the rank and codimension to serve as the fixed
codimension. Only one rank-two coordinate case is needed.
-/

namespace Grassmann.DegreeOne.GrassmannGraph

open Grassmann.Affine

/-- Classification of the Boolean degree-one functions in standard coordinates. -/
def CoordinateGrassmannClassification (K : Type*) [Field K] [Fintype K] (n k : ℕ) : Prop :=
  ∀ f : LinFlat K (Fin n → K) k → ℝ, IsBooleanDegreeOne pointIndicator f →
    IsTrivial (show Module.finrank K (Fin n → K) = n by simp) f

section CoordinateTransport

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]

/-- Classification on standard coordinates is equivalent to classification on
any ambient space of the same dimension. -/
theorem coordinateGrassmannClassification_iff {n k : ℕ}
    (hV : Module.finrank K V = n) :
    CoordinateGrassmannClassification K n k ↔
      ∀ f : LinFlat K V k → ℝ, IsBooleanDegreeOne pointIndicator f → IsTrivial hV f := by
  let σ := RingEquiv.refl K
  let e := LinearEquiv.ofFinrankEqSemilinear σ hV
  have hn : Module.finrank K (Fin n → K) = n := by simp
  exact (forall_isTrivial_of_isBooleanDegreeOne_semilinearEquiv_iff σ e hV hn).symm

end CoordinateTransport

/-- The coordinate classification depends only on the finite field's order. -/
theorem coordinateGrassmannClassification_iff_of_card_eq
    {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    (hcard : Fintype.card K = Fintype.card L) (n k : ℕ) :
    CoordinateGrassmannClassification K n k ↔ CoordinateGrassmannClassification L n k := by
  let σ : K ≃+* L := FiniteField.ringEquivOfCardEq hcard
  have hK : Module.finrank K (Fin n → K) = n := by simp
  have hL : Module.finrank L (Fin n → L) = n := by simp
  let e := LinearEquiv.ofFinrankEqSemilinear σ hK
  exact forall_isTrivial_of_isBooleanDegreeOne_semilinearEquiv_iff σ e hK hL

/-- The proved binary rank-four base case in standard coordinates. -/
theorem coordinateGrassmannClassification_four_two_of_card_eq_two
    {K : Type*} [Field K] [Fintype K] (hK : Fintype.card K = 2) :
    CoordinateGrassmannClassification K 4 2 := by
  intro f hf
  have hV : Module.finrank K (Fin 4 → K) = 4 := by simp
  rcases binaryQ2RankFourClassification hV hK f hf with ht | ht
  · exact ht
  · simpa only [sub_sub_cancel] using isTrivial_complement hV ht

/-- A single rank-two coordinate classification suffices for an ambient
Grassmannian. In codimension at least three, only dimension `n - k + 2`
is used as a base case. Codimension two uses rank two in the dual of the
original ambient space. -/
theorem isTrivial_of_rankTwo_coordinate_classification
    {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
    {n k : ℕ} (hV : Module.finrank K V = n) (hk : 2 ≤ k) (hnk : 2 ≤ n - k)
    (hbase : CoordinateGrassmannClassification K (if n - k = 2 then n else n - k + 2) 2)
    (f : LinFlat K V k → ℝ) (hf : IsBooleanDegreeOne pointIndicator f) :
    IsTrivial hV f := by
  induction k using Nat.strong_induction_on generalizing V n with
  | ind k ih =>
    by_cases hk₂ : k = 2
    · subst k
      have hd : (if n - 2 = 2 then n else n - 2 + 2) = n := by split <;> omega
      rw [hd] at hbase
      exact (coordinateGrassmannClassification_iff hV).mp hbase f hf
    · by_cases hcodim : n - k = 2
      · have hk_eq : k = n - 2 := by omega
        rw [ite_eq_left hcodim] at hbase
        subst k
        have hn : 2 ≤ n := by omega
        let : Finite (Module.Dual K V) := Module.finite_of_finite K
        let : Fintype (Module.Dual K V) := Fintype.ofFinite _
        have hdual : Module.finrank K (Module.Dual K V) = n := by
          rw [Subspace.dual_finrank_eq, hV]
        have hkl : n - 2 + 2 = n := by omega
        apply isTrivial_of_dualEquiv_pullback hV hn hkl
        apply (coordinateGrassmannClassification_iff hdual).mp hbase
        exact isBooleanDegreeOne_dualPullback hV hkl (by decide) hf
      · rw [ite_eq_right hcodim] at hbase
        have hstep := grassmann_inductive_step hV (by omega) (by omega)
          (fun b hb g hg => Or.inl (ih (k - 1) (by omega) (V := V ⧸ b.carrier) (n := n - 1)
            hb (by omega) (by omega) (by
              rwa [show n - 1 - (k - 1) = n - k by omega, ite_eq_right hcodim]) g hg)) f hf
        rcases hstep with ht | ht
        · exact ht
        · simpa only [sub_sub_cancel] using isTrivial_complement hV ht

/-- If either rank or codimension is two, the base case has dimension `n`.
Otherwise, duality lets quotient induction use the base case in dimension
`min k (n - k) + 2`. -/
theorem isTrivial_of_rankTwo_coordinate_classification_min
    {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
    {n k : ℕ} (hV : Module.finrank K V = n) (hk : 2 ≤ k) (hnk : 2 ≤ n - k)
    (hbase : CoordinateGrassmannClassification K
      (if min k (n - k) = 2 then n else min k (n - k) + 2) 2)
    (f : LinFlat K V k → ℝ) (hf : IsBooleanDegreeOne pointIndicator f) :
    IsTrivial hV f := by
  by_cases hle : n - k ≤ k
  · rw [min_eq_right hle] at hbase
    exact isTrivial_of_rankTwo_coordinate_classification hV hk hnk hbase f hf
  · rw [min_eq_left (by omega : k ≤ n - k)] at hbase
    let : Finite (Module.Dual K V) := Module.finite_of_finite K
    let : Fintype (Module.Dual K V) := Fintype.ofFinite _
    have hdual : Module.finrank K (Module.Dual K V) = n := by
      rw [Subspace.dual_finrank_eq, hV]
    have hkl : k + (n - k) = n := by omega
    have hs : n - (n - k) = k := by omega
    apply isTrivial_of_dualEquiv_pullback hV (by omega) hkl
    apply isTrivial_of_rankTwo_coordinate_classification hdual hnk (by omega)
    · rwa [hs]
    · exact isBooleanDegreeOne_dualPullback hV hkl (by omega) hf

/-- The classification range of Filmus–Ihringer Theorem 4.1 follows from
the rank-two coordinate cases in dimensions at least five. The binary
rank-four case is supplied by the finite classification. -/
theorem isTrivial_of_rankTwo_coordinate_classification_from_five
    {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
    {n k : ℕ} (hV : Module.finrank K V = n) (hk : 2 ≤ k) (hnk : 2 ≤ n - k)
    (hn : 5 ≤ n ∨ (n = 4 ∧ Fintype.card K = 2))
    (hbase : ∀ d : ℕ, 5 ≤ d → CoordinateGrassmannClassification K d 2)
    (f : LinFlat K V k → ℝ) (hf : IsBooleanDegreeOne pointIndicator f) :
    IsTrivial hV f := by
  apply isTrivial_of_rankTwo_coordinate_classification_min hV hk hnk ?_ f hf
  have hmin : 2 ≤ min k (n - k) := le_min hk hnk
  split
  · rcases hn with hn | ⟨rfl, hK⟩
    · exact hbase n hn
    · exact coordinateGrassmannClassification_four_two_of_card_eq_two hK
  · exact hbase _ (by omega)

end Grassmann.DegreeOne.GrassmannGraph
