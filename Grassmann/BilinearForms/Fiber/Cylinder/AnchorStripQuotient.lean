import Grassmann.HGraph.TupleAction
import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.BilinearForms.Fiber.Cylinder.AnchorObstruction
import Grassmann.BilinearForms.Fiber.Strip.AffineStripIncidence

/-! Exact quotient images of the strips in Theorem 6.1. -/

noncomputable section

namespace Grassmann.BilinearForms.Anchors

open Grassmann.BilinearForms Boolean
open Grassmann.BilinearForms.Cylinders Boolean Grassmann.BilinearForms.AffineStrips
open Classical
open scoped BigOperators

/-- Surjective factor maps produce every matrix in the quotient factors. -/
theorem exists_matrix_factorMap_preimage {p q p' q' : ℕ}
    (F : BinaryVector p →ₗ[F2] BinaryVector p')
    (G : BinaryVector q →ₗ[F2] BinaryVector q')
    (hF : Function.Surjective F) (hG : Function.Surjective G)
    (M : MatrixSpace p' q') :
    ∃ B : MatrixSpace p q, (fun a => G (fun j => F (fun i => B i j) a)) = M := by
  choose rows hrows using fun a : Fin p' => hG (M a)
  choose cols hcols using fun j : Fin q => hF (fun a => rows a j)
  refine ⟨fun i j => cols j i, ?_⟩
  funext a
  simp_rw [hcols]
  exact hrows a

/-- The full mixed strip maps onto the full mixed strip in the quotient;
this is equality of ranges, not just pointwise containment. -/
theorem map_tensorStrip_eq {p q r p' q' r' : ℕ}
    (F : BinaryVector p →ₗ[F2] BinaryVector p')
    (G : BinaryVector q →ₗ[F2] BinaryVector q')
    (H : BinaryVector r →ₗ[F2] BinaryVector r')
    (hF : Function.Surjective F) (hG : Function.Surjective G)
    (hH : Function.Surjective H) (a : BinaryVector p) (b : BinaryVector q) :
    (tensorStrip a b).map (tensorFactorMap F G H) = tensorStrip (F a) (G b) := by
  apply le_antisymm
  · rintro Y ⟨X, ⟨B, D, rfl⟩, rfl⟩
    refine ⟨(fun j => H (fun k => G (fun i => B i k) j)),
      (fun i => H (fun k => F (fun j => D j k) i)), ?_⟩
    rw [map_add, tensorFactorMap_tensorOfU, tensorFactorMap_tensorOfV]
  · rintro Y ⟨B, D, rfl⟩
    obtain ⟨B', hB⟩ := exists_matrix_factorMap_preimage G H hG hH B
    obtain ⟨D', hD⟩ := exists_matrix_factorMap_preimage F H hF hH D
    refine ⟨tensorOfU a B' + tensorOfV b D', ⟨B', D', rfl⟩, ?_⟩
    rw [map_add, tensorFactorMap_tensorOfU, tensorFactorMap_tensorOfV, hB, hD]

/-- The concrete row-column support is exactly the semantic tensor strip. -/
theorem crossStrip_eq_tensorStrip {n : ℕ} (i : Fin n) :
    crossStrip i = tensorStrip (Pi.single i 1) (Pi.single i 1) := by
  ext A
  constructor
  · intro hA
    refine ⟨(fun c k => A i c k),
      (fun r k => if r = i then 0 else A r i k), ?_⟩
    ext r c k
    by_cases hr : r = i
    · subst r
      simp [tensorOfU, tensorOfV]
    · by_cases hc : c = i
      · subst c
        simp [tensorOfU, tensorOfV, hr]
      · have hz := congrFun (hA r c hr hc) k
        simp [tensorOfU, tensorOfV, hr, hc, hz]
  · rintro ⟨B, D, rfl⟩
    intro r c hr hc
    funext k
    simp [tensorOfU, tensorOfV, hr, hc]

/-- Uniform counting on a cross strip pushes forward to uniform counting
on its full quotient strip, with the actual quotient factors and map. -/
theorem avg_crossStrip_quotientMap {n : ℕ} (D : ProperCutAnchor n) (i : Fin n)
    (g : TensorSpace (Module.finrank F2 (BinaryVector n ⧸ D.singletonP))
      (Module.finrank F2 (BinaryVector n ⧸ D.singletonQ))
      (Module.finrank F2 (BinaryVector n ⧸ D.singletonR)) → ℝ) :
    Probability.avg (fun A : crossStrip i => g (D.quotientMap A.1)) =
      Probability.avg (fun A : tensorStrip
        (quotientCoordinates D.singletonP (Pi.single i 1))
        (quotientCoordinates D.singletonQ (Pi.single i 1)) => g A.1) := by
  let S := tensorStrip (r := Module.finrank F2 (BinaryVector n ⧸ D.singletonR))
    (quotientCoordinates D.singletonP (Pi.single i 1))
    (quotientCoordinates D.singletonQ (Pi.single i 1))
  have hmap : (crossStrip i).map D.quotientMap = S := by
    rw [crossStrip_eq_tensorStrip]
    exact map_tensorStrip_eq _ _ _ (quotientCoordinates_surjective _)
      (quotientCoordinates_surjective _) (quotientCoordinates_surjective _) _ _
  have hmem (A : crossStrip i) : D.quotientMap A.1 ∈ S := by
    rw [← hmap]
    exact ⟨A.1, A.2, rfl⟩
  let L : crossStrip i →ₗ[F2] S :=
    LinearMap.codRestrict S (D.quotientMap.comp (crossStrip i).subtype) hmem
  have hL : Function.Surjective L := by
    intro A
    have hA := hmap.ge A.2
    obtain ⟨X, hX, hXA⟩ := hA
    refine ⟨⟨X, hX⟩, ?_⟩
    exact Subtype.ext hXA
  exact Grassmann.avg_comp_surjective_linearMap L hL (fun A => g A.1)

/-- The quotient containment and union bound in Theorem 6.1, before the
affine incidence estimate is applied to each genuine image element. -/
theorem crossStrip_rankOneNeighborhood_avg_le_sum_quotient {n : ℕ}
    (D : ProperCutAnchor n) (i : Fin n) (A0 : TensorSpace n n n) :
    Probability.avg (fun A : crossStrip i =>
      if A.1 ∈ D.rankOneNeighborhood A0 then (1 : ℝ) else 0) ≤
    ∑ v : D.frequencySpace.map D.quotientMap,
      Probability.avg (fun A : tensorStrip
        (quotientCoordinates D.singletonP (Pi.single i 1))
        (quotientCoordinates D.singletonQ (Pi.single i 1)) =>
        if IsPartitionRankAtMostOne (-(D.quotientMap A0 + v.1) + A.1)
          then (1 : ℝ) else 0) := by
  let I := D.frequencySpace.map D.quotientMap
  let f (A : crossStrip i) (v : I) : ℝ :=
    if IsPartitionRankAtMostOne (-(D.quotientMap A0 + v.1) + D.quotientMap A.1)
      then 1 else 0
  have hpoint (A : crossStrip i) :
      (if A.1 ∈ D.rankOneNeighborhood A0 then (1 : ℝ) else 0) ≤ ∑ v : I, f A v := by
    have hn (v : I) : 0 ≤ f A v := by dsimp [f]; split_ifs <;> norm_num
    by_cases hA : A.1 ∈ D.rankOneNeighborhood A0
    · obtain ⟨d, hd, hsmall⟩ := (Finset.mem_filter.mp hA).2
      let v : I := ⟨D.quotientMap d, ⟨d, hd, rfl⟩⟩
      have himage : IsPartitionRankAtMostOne (D.quotientMap (A.1 - A0 - d)) :=
        tensorFactorMap_preserves_partitionRankOne _ _ _ hsmall
      have heq : D.quotientMap (A.1 - A0 - d) =
          -(D.quotientMap A0 + v.1) + D.quotientMap A.1 := by
        simp only [map_sub, v]
        abel
      rw [heq] at himage
      have hterm : f A v = 1 := by simp only [f, himage, ite_true]
      rw [ite_eq_left hA, ← hterm]
      exact Finset.single_le_sum (fun v _ => hn v) (Finset.mem_univ v)
    · rw [ite_eq_right hA]
      exact Finset.sum_nonneg (fun v _ => hn v)
  calc
    _ ≤ Probability.avg (fun A : crossStrip i => ∑ v : I, f A v) := Probability.avg_le_avg hpoint
    _ = ∑ v : I, Probability.avg (fun A : crossStrip i => f A v) := Probability.avg_sum_comm f
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      exact avg_crossStrip_quotientMap D i (fun A =>
        if IsPartitionRankAtMostOne (-(D.quotientMap A0 + v.1) + A) then (1 : ℝ) else 0)

end Grassmann.BilinearForms.Anchors
