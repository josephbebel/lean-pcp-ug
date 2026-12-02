import Slice.LowDegreeTest.Lemma62.Claim67FixedOrientation

/-!
# TR26-152 Claim 6.7, star case

`claim67_fixedEndpointCanonical_eval_eq_at_of_eq_on_slice` evaluates the fixed-endpoint form of
Claim 6.7 at a full Boolean assignment that takes the prescribed endpoint values. For two star
edges `(center, leaf₁)` and `(center, leaf₂)`, the two values of the center bit (with both leaves
set to its complement) are each handled this way, giving equality of the two ballot-basis
polynomials after substituting `y_leaf := 1 - y_center` for both leaves
(`claim67_starCanonical_eval_eq_of_eq_on_overlap`).
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- The conclusion of `claim67_fixedEndpointCanonical_eval_eq_on_booleanCube_of_eq_on_slice` at a
full assignment `z` that is `1` on `pset` and `0` on `qset`: the ballot-basis representations of
`p` and `q` agree at `z`. -/
theorem claim67_fixedEndpointCanonical_eval_eq_at_of_eq_on_slice
    {n₁ n₀ M k d : ℕ} {G : Type*} [AddCommGroup G]
    (hN : n₀ ≤ 2 * n₀)
    (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (hpr : pset.card + k = n₀)
    (hkm : k ≤ M)
    (h2d : 2 * d ≤ 2 * n₀)
    (hdeleted : ∀ i ∈ (fixedEndpointResidual pset qset)ᶜ,
      i.val < 2 * n₀ - 2 * d)
    (hdK : d ≤ k) (hdMK : d ≤ M - k)
    (p q : GroupPolynomial (SourceVariable n₁ n₀) G)
    (hp : p.HasDegreeAtMost d) (hq : q.HasDegreeAtMost d)
    (heq : ∀ z : BooleanCube n₁ × Slice M k,
      GroupPolynomial.eval p sourceCoordinate
          (z.1, fixedEndpointSliceMap
            pset qset hdisjoint hcard hpr z.2) =
        GroupPolynomial.eval q sourceCoordinate
          (z.1, fixedEndpointSliceMap
            pset qset hdisjoint hcard hpr z.2))
    (z : BooleanCube n₁ × BooleanCube (2 * n₀))
    (hzp : ∀ i ∈ pset, z.2 i = true)
    (hzq : ∀ i ∈ qset, z.2 i = false) :
    GroupPolynomial.eval
        (mixedBallotPolynomial hN
          (fun x y => GroupPolynomial.eval p sourceCoordinate (x, y)))
        (fun z => Sum.elim z.1 z.2) z =
      GroupPolynomial.eval
        (mixedBallotPolynomial hN
          (fun x y => GroupPolynomial.eval q sourceCoordinate (x, y)))
        (fun z => Sum.elim z.1 z.2) z := by
  let pCanon := mixedBallotPolynomial hN
    (fun x y => GroupPolynomial.eval p sourceCoordinate (x, y))
  let qCanon := mixedBallotPolynomial hN
    (fun x y => GroupPolynomial.eval q sourceCoordinate (x, y))
  let pRestr := claim67_fixedEndpointSourceSubstitutePolynomial
    pset qset hdisjoint hcard pCanon
  let qRestr := claim67_fixedEndpointSourceSubstitutePolynomial
    pset qset hdisjoint hcard qCanon
  let u : BooleanCube M := fun m =>
    z.2 (fixedEndpointEmbed pset qset hdisjoint hcard m)
  have hfull :=
    claim67_fixedEndpointCanonical_eval_eq_on_booleanCube_of_eq_on_slice
      hN pset qset hdisjoint hcard hpr hkm h2d hdeleted hdK hdMK
      p q hp hq heq
  have hres := hfull (z.1, u)
  have hcoord := claim67_fixedEndpointSourceCoordinate_restrict
    pset qset hdisjoint hcard z hzp hzq
  have hptransport :
      GroupPolynomial.eval pCanon (fun z => Sum.elim z.1 z.2) z =
        GroupPolynomial.eval pCanon
          (claim67_fixedEndpointSourceCoordinate
            pset qset hdisjoint hcard) (z.1, u) :=
    eval_groupPolynomial_congr pCanon
      (fun z : BooleanCube n₁ × BooleanCube (2 * n₀) =>
        Sum.elim z.1 z.2)
      (claim67_fixedEndpointSourceCoordinate
        pset qset hdisjoint hcard)
      z (z.1, u) (fun v => (congrFun hcoord v).symm)
  have hqtransport :
      GroupPolynomial.eval qCanon (fun z => Sum.elim z.1 z.2) z =
        GroupPolynomial.eval qCanon
          (claim67_fixedEndpointSourceCoordinate
            pset qset hdisjoint hcard) (z.1, u) :=
    eval_groupPolynomial_congr qCanon
      (fun z : BooleanCube n₁ × BooleanCube (2 * n₀) =>
        Sum.elim z.1 z.2)
      (claim67_fixedEndpointSourceCoordinate
        pset qset hdisjoint hcard)
      z (z.1, u) (fun v => (congrFun hcoord v).symm)
  calc
    GroupPolynomial.eval pCanon (fun z => Sum.elim z.1 z.2) z =
        GroupPolynomial.eval pCanon
          (claim67_fixedEndpointSourceCoordinate
            pset qset hdisjoint hcard) (z.1, u) := hptransport
    _ = GroupPolynomial.eval pRestr
        (fun z => Sum.elim z.1 z.2) (z.1, u) :=
      (eval_claim67_fixedEndpointSourceSubstitutePolynomial
        pset qset hdisjoint hcard pCanon (z.1, u)).symm
    _ = GroupPolynomial.eval qRestr
        (fun z => Sum.elim z.1 z.2) (z.1, u) := by
      simpa [pRestr, qRestr, pCanon, qCanon] using hres
    _ = GroupPolynomial.eval qCanon
        (claim67_fixedEndpointSourceCoordinate
          pset qset hdisjoint hcard) (z.1, u) :=
      eval_claim67_fixedEndpointSourceSubstitutePolynomial
        pset qset hdisjoint hcard qCanon (z.1, u)
    _ = GroupPolynomial.eval qCanon
        (fun z => Sum.elim z.1 z.2) z := hqtransport.symm

/-- TR26-152 Claim 6.7 for two edges `(center, leaf₁)`, `(center, leaf₂)` of a star, all among
the first `2n₀ - 2d` coordinates. If two degree-`d` polynomials agree on every slice point with
`y_center ≠ y_leaf₁` and `y_center ≠ y_leaf₂`, then their ballot-basis representations agree at
every point of `{0,1}^{n₁} × {0,1}^{2n₀}` after substituting `y_leaf := 1 - y_center` for both
leaves. -/
theorem claim67_starCanonical_eval_eq_of_eq_on_overlap
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n₀) (h2d3 : 2 * d ≤ 2 * n₀ - 3)
    (center leaf₁ leaf₂ : Fin (2 * n₀))
    (hc₁ : center ≠ leaf₁) (hc₂ : center ≠ leaf₂)
    (h₁₂ : leaf₁ ≠ leaf₂)
    (hcenterEarly : center.val < 2 * n₀ - 2 * d)
    (hleaf₁Early : leaf₁.val < 2 * n₀ - 2 * d)
    (hleaf₂Early : leaf₂.val < 2 * n₀ - 2 * d)
    (p q : GroupPolynomial (SourceVariable n₁ n₀) G)
    (hp : p.HasDegreeAtMost d) (hq : q.HasDegreeAtMost d)
    (heq : ∀ z : BooleanCube n₁ × Slice (2 * n₀) n₀,
      (center ∈ z.2.1 ↔ ¬ leaf₁ ∈ z.2.1) →
      (center ∈ z.2.1 ↔ ¬ leaf₂ ∈ z.2.1) →
      GroupPolynomial.eval p sourceCoordinate z =
        GroupPolynomial.eval q sourceCoordinate z)
    (z : BooleanCube n₁ × BooleanCube (2 * n₀)) :
    GroupPolynomial.eval
        (mixedBallotPolynomial (by omega)
          (fun x y => GroupPolynomial.eval p sourceCoordinate (x, y)))
        (fun z => Sum.elim z.1 z.2)
        (z.1, fun k => if k ∈ ({leaf₁, leaf₂} : Finset _) then
          !z.2 center else z.2 k) =
      GroupPolynomial.eval
        (mixedBallotPolynomial (by omega)
          (fun x y => GroupPolynomial.eval q sourceCoordinate (x, y)))
        (fun z => Sum.elim z.1 z.2)
        (z.1, fun k => if k ∈ ({leaf₁, leaf₂} : Finset _) then
          !z.2 center else z.2 k) := by
  classical
  let w : BooleanCube n₁ × BooleanCube (2 * n₀) :=
    (z.1, fun k => if k ∈ ({leaf₁, leaf₂} : Finset _) then
      !z.2 center else z.2 k)
  have h2d : 2 * d ≤ 2 * n₀ := h2d3.trans (by omega)
  have hdLower : d ≤ n₀ - 2 := by omega
  by_cases hc : z.2 center = false
  · let pset : Finset (Fin (2 * n₀)) := {leaf₁, leaf₂}
    let qset : Finset (Fin (2 * n₀)) := {center}
    have hdisjoint : Disjoint pset qset := by
      rw [Finset.disjoint_left]
      simp [pset, qset, Ne.symm hc₁, Ne.symm hc₂]
    have hcard :
        (fixedEndpointResidual pset qset).card = 2 * n₀ - 3 := by
      rw [fixedEndpointResidual_card _ _ hdisjoint]
      simp [pset, qset, h₁₂]
      omega
    have hpr : pset.card + (n₀ - 2) = n₀ := by
      simp [pset, h₁₂]
      omega
    have heq0 :
        ∀ u : BooleanCube n₁ × Slice (2 * n₀ - 3) (n₀ - 2),
          GroupPolynomial.eval p sourceCoordinate
              (u.1, fixedEndpointSliceMap
                pset qset hdisjoint hcard hpr u.2) =
            GroupPolynomial.eval q sourceCoordinate
              (u.1, fixedEndpointSliceMap
                pset qset hdisjoint hcard hpr u.2) := by
      intro u
      have hfiber := fixedEndpointSliceMap_mem
        pset qset hdisjoint hcard hpr u.2
      rcases hfiber with ⟨hinc, hexc⟩
      have hl₁ :
          leaf₁ ∈ (fixedEndpointSliceMap
            pset qset hdisjoint hcard hpr u.2).1 :=
        hinc (by simp [pset])
      have hl₂ :
          leaf₂ ∈ (fixedEndpointSliceMap
            pset qset hdisjoint hcard hpr u.2).1 :=
        hinc (by simp [pset])
      have hcnot :
          center ∉ (fixedEndpointSliceMap
            pset qset hdisjoint hcard hpr u.2).1 := by
        intro hcmem
        have hinter : center ∈
            (fixedEndpointSliceMap
              pset qset hdisjoint hcard hpr u.2).1 ∩ qset := by
          simp [qset, hcmem]
        rw [hexc] at hinter
        simp at hinter
      have hcond₁ :
          center ∈ (fixedEndpointSliceMap
              pset qset hdisjoint hcard hpr u.2).1 ↔
            ¬ leaf₁ ∈ (fixedEndpointSliceMap
              pset qset hdisjoint hcard hpr u.2).1 := by
        simp [hcnot, hl₁]
      have hcond₂ :
          center ∈ (fixedEndpointSliceMap
              pset qset hdisjoint hcard hpr u.2).1 ↔
            ¬ leaf₂ ∈ (fixedEndpointSliceMap
              pset qset hdisjoint hcard hpr u.2).1 := by
        simp [hcnot, hl₂]
      exact heq _ hcond₁ hcond₂
    have hdeleted :
        ∀ i ∈ (fixedEndpointResidual pset qset)ᶜ,
          i.val < 2 * n₀ - 2 * d := by
      intro i hi
      by_cases hip : i ∈ pset
      · have hip' : i = leaf₁ ∨ i = leaf₂ := by
          simpa [pset] using hip
        rcases hip' with rfl | rfl
        · exact hleaf₁Early
        · exact hleaf₂Early
      · have hiq : i ∈ qset := by
          simpa [fixedEndpointResidual, hip] using hi
        have hiq' : i = center := by
          simpa [qset] using hiq
        simpa [hiq'] using hcenterEarly
    have hzp : ∀ i ∈ pset, w.2 i = true := by
      intro i hi
      have hi' : i = leaf₁ ∨ i = leaf₂ := by
        simpa [pset] using hi
      rcases hi' with rfl | rfl <;> simp [w, hc]
    have hzq : ∀ i ∈ qset, w.2 i = false := by
      intro i hi
      have hi' : i = center := by simpa [qset] using hi
      subst i
      simp [w, hc, hc₁, hc₂]
    have hmain := claim67_fixedEndpointCanonical_eval_eq_at_of_eq_on_slice
      (n₁ := n₁) (n₀ := n₀) (M := 2 * n₀ - 3) (k := n₀ - 2)
      (d := d) (by omega) pset qset hdisjoint hcard hpr
      (by omega) h2d hdeleted hdLower (by omega)
      p q hp hq heq0 w hzp hzq
    simpa [w] using hmain
  · have hc' : z.2 center = true := by
      cases h : z.2 center <;> simp_all
    let pset : Finset (Fin (2 * n₀)) := {center}
    let qset : Finset (Fin (2 * n₀)) := {leaf₁, leaf₂}
    have hdisjoint : Disjoint pset qset := by
      rw [Finset.disjoint_left]
      simp [pset, qset, hc₁, hc₂]
    have hcard :
        (fixedEndpointResidual pset qset).card = 2 * n₀ - 3 := by
      rw [fixedEndpointResidual_card _ _ hdisjoint]
      simp [pset, qset, h₁₂]
      omega
    have hpr : pset.card + (n₀ - 1) = n₀ := by
      simp [pset]
      omega
    have heq1 :
        ∀ u : BooleanCube n₁ × Slice (2 * n₀ - 3) (n₀ - 1),
          GroupPolynomial.eval p sourceCoordinate
              (u.1, fixedEndpointSliceMap
                pset qset hdisjoint hcard hpr u.2) =
            GroupPolynomial.eval q sourceCoordinate
              (u.1, fixedEndpointSliceMap
                pset qset hdisjoint hcard hpr u.2) := by
      intro u
      have hfiber := fixedEndpointSliceMap_mem
        pset qset hdisjoint hcard hpr u.2
      rcases hfiber with ⟨hinc, hexc⟩
      have hcMem :
          center ∈ (fixedEndpointSliceMap
            pset qset hdisjoint hcard hpr u.2).1 :=
        hinc (by simp [pset])
      have hl₁not :
          leaf₁ ∉ (fixedEndpointSliceMap
            pset qset hdisjoint hcard hpr u.2).1 := by
        intro hlmem
        have hinter : leaf₁ ∈
            (fixedEndpointSliceMap
              pset qset hdisjoint hcard hpr u.2).1 ∩ qset := by
          simp [qset, hlmem]
        rw [hexc] at hinter
        simp at hinter
      have hl₂not :
          leaf₂ ∉ (fixedEndpointSliceMap
            pset qset hdisjoint hcard hpr u.2).1 := by
        intro hlmem
        have hinter : leaf₂ ∈
            (fixedEndpointSliceMap
              pset qset hdisjoint hcard hpr u.2).1 ∩ qset := by
          simp [qset, hlmem]
        rw [hexc] at hinter
        simp at hinter
      have hcond₁ :
          center ∈ (fixedEndpointSliceMap
              pset qset hdisjoint hcard hpr u.2).1 ↔
            ¬ leaf₁ ∈ (fixedEndpointSliceMap
              pset qset hdisjoint hcard hpr u.2).1 := by
        simp [hcMem, hl₁not]
      have hcond₂ :
          center ∈ (fixedEndpointSliceMap
              pset qset hdisjoint hcard hpr u.2).1 ↔
            ¬ leaf₂ ∈ (fixedEndpointSliceMap
              pset qset hdisjoint hcard hpr u.2).1 := by
        simp [hcMem, hl₂not]
      exact heq _ hcond₁ hcond₂
    have hdeleted :
        ∀ i ∈ (fixedEndpointResidual pset qset)ᶜ,
          i.val < 2 * n₀ - 2 * d := by
      intro i hi
      by_cases hip : i ∈ pset
      · have hip' : i = center := by
          simpa [pset] using hip
        simpa [hip'] using hcenterEarly
      · have hiq : i ∈ qset := by
          simpa [fixedEndpointResidual, hip] using hi
        have hiq' : i = leaf₁ ∨ i = leaf₂ := by
          simpa [qset] using hiq
        rcases hiq' with rfl | rfl
        · exact hleaf₁Early
        · exact hleaf₂Early
    have hzp : ∀ i ∈ pset, w.2 i = true := by
      intro i hi
      have hi' : i = center := by simpa [pset] using hi
      subst i
      simp [w, hc', hc₁, hc₂]
    have hzq : ∀ i ∈ qset, w.2 i = false := by
      intro i hi
      have hi' : i = leaf₁ ∨ i = leaf₂ := by
        simpa [qset] using hi
      rcases hi' with rfl | rfl <;> simp [w, hc']
    have hmain := claim67_fixedEndpointCanonical_eval_eq_at_of_eq_on_slice
      (n₁ := n₁) (n₀ := n₀) (M := 2 * n₀ - 3) (k := n₀ - 1)
      (d := d) (by omega) pset qset hdisjoint hcard hpr
      (by omega) h2d hdeleted (by omega) (by omega)
      p q hp hq heq1 w hzp hzq
    simpa [w] using hmain

end

end Slice.LowDegreeTest
