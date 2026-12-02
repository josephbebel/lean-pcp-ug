import Grassmann.Pseudorandom.FourCorrelation.QuotientRanks
import Grassmann.Pseudorandom.NormalForm.FirstThree

/-!
# Quotienting three rows by their triple intersection

§5.2 of Khot–Minzer–Safra (ECCC TR18-006) builds the form-(18) bases of three rows `A`, `B`, `M3`
after their triple intersection `H = A ⊓ B ⊓ M3` has been quotiented out. This file proves that
the quotient by `H` makes the triple intersection trivial, preserves the containments
`A ≤ B ⊔ M3` and `B ≤ A ⊔ M3`, and, when `A ⊓ B ⊓ M3 ⊓ D = ⊥`, is injective on a fourth row `D`.
It records the dimension counts of this quotient and combines them with the form-(18)
constructions of `Grassmann.Pseudorandom.NormalForm.FirstThree` to give form-(18) bases in the
quotient.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Module

variable {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]

/--
If `A ≤ B ⊔ M3` and `B ≤ A ⊔ M3`, then modulo `H = A ⊓ B ⊓ M3` the images `A'`, `B'`, `M3'`
satisfy `A' ≤ B' ⊔ M3'`, `B' ≤ A' ⊔ M3'` and `A' ⊓ B' ⊓ M3' = ⊥`: the hypotheses of the §5.2
form-(18) construction for three rows.
-/
theorem NormalForm.TripleQuotient.tripleIntersectionQuotient_hypotheses
    (A B M3 : Submodule K E)
    (hA : A ≤ B ⊔ M3) (hB : B ≤ A ⊔ M3) :
    let H : Submodule K E := A ⊓ B ⊓ M3
    let A' : Submodule K (E ⧸ H) := A.map H.mkQ
    let B' : Submodule K (E ⧸ H) := B.map H.mkQ
    let M3' : Submodule K (E ⧸ H) := M3.map H.mkQ
    A' ≤ B' ⊔ M3' ∧
      B' ≤ A' ⊔ M3' ∧
        A' ⊓ B' ⊓ M3' = ⊥ := by
  dsimp only
  let H : Submodule K E := A ⊓ B ⊓ M3
  constructor
  · calc
      A.map H.mkQ ≤ (B ⊔ M3).map H.mkQ := Submodule.map_mono hA
      _ = B.map H.mkQ ⊔ M3.map H.mkQ := by
            rw [Submodule.map_sup]
  constructor
  · calc
      B.map H.mkQ ≤ (A ⊔ M3).map H.mkQ := Submodule.map_mono hB
      _ = A.map H.mkQ ⊔ M3.map H.mkQ := by
            rw [Submodule.map_sup]
  · simpa [H] using submodule_triple_map_mkQ_inf_eq_bot A B M3

/--
The conclusion of `tripleIntersectionQuotient_hypotheses`, together with injectivity of the
quotient map on a fourth row `D` when `A ⊓ B ⊓ M3 ⊓ D = ⊥`.
-/
theorem NormalForm.TripleQuotient.tripleIntersectionQuotient_hypotheses_with_fourth_injective
    (A B M3 D : Submodule K E)
    (hfour : A ⊓ B ⊓ M3 ⊓ D = ⊥)
    (hA : A ≤ B ⊔ M3) (hB : B ≤ A ⊔ M3) :
    let H : Submodule K E := A ⊓ B ⊓ M3
    let A' : Submodule K (E ⧸ H) := A.map H.mkQ
    let B' : Submodule K (E ⧸ H) := B.map H.mkQ
    let M3' : Submodule K (E ⧸ H) := M3.map H.mkQ
    A' ≤ B' ⊔ M3' ∧
      B' ≤ A' ⊔ M3' ∧
        A' ⊓ B' ⊓ M3' = ⊥ ∧
          Function.Injective (fun x : D => H.mkQ (x : E)) := by
  dsimp only
  let H : Submodule K E := A ⊓ B ⊓ M3
  have hhyp := NormalForm.TripleQuotient.tripleIntersectionQuotient_hypotheses A B M3 hA hB
  exact ⟨hhyp.1, hhyp.2.1, hhyp.2.2,
    submodule_tripleIntersection_mkQ_injective_on_fourth_of_fourfold_eq_bot hfour⟩

/--
Without any containment hypothesis on the rows: modulo `H = A ⊓ B ⊓ M3` the triple intersection
of the images is `⊥`, and if `A ⊓ B ⊓ M3 ⊓ D = ⊥` the quotient map is injective on `D`. These are
the hypotheses of the core/tail form of the §5.2 construction.
-/
theorem NormalForm.TripleQuotient.tripleIntersectionQuotient_coreTail_hypotheses_with_fourth_injective
    (A B M3 D : Submodule K E)
    (hfour : A ⊓ B ⊓ M3 ⊓ D = ⊥) :
    let H : Submodule K E := A ⊓ B ⊓ M3
    let A' : Submodule K (E ⧸ H) := A.map H.mkQ
    let B' : Submodule K (E ⧸ H) := B.map H.mkQ
    let M3' : Submodule K (E ⧸ H) := M3.map H.mkQ
    A' ⊓ B' ⊓ M3' = ⊥ ∧
      Function.Injective (fun x : D => H.mkQ (x : E)) := by
  dsimp only
  let H : Submodule K E := A ⊓ B ⊓ M3
  exact ⟨by
      simpa [H] using submodule_triple_map_mkQ_inf_eq_bot A B M3,
    submodule_tripleIntersection_mkQ_injective_on_fourth_of_fourfold_eq_bot hfour⟩

/--
With `H = A ⊓ B ⊓ M3`, each of the three rows has dimension equal to the dimension of its image
modulo `H` plus `dim H`.
-/
theorem NormalForm.TripleQuotient.tripleIntersectionQuotient_finrank_splits
    [FiniteDimensional K E] (A B M3 : Submodule K E) :
    let H : Submodule K E := A ⊓ B ⊓ M3
    Module.finrank K (A.map H.mkQ) + Module.finrank K H = Module.finrank K A ∧
      Module.finrank K (B.map H.mkQ) + Module.finrank K H = Module.finrank K B ∧
        Module.finrank K (M3.map H.mkQ) + Module.finrank K H = Module.finrank K M3 := by
  dsimp only
  let H : Submodule K E := A ⊓ B ⊓ M3
  have hHA : H ≤ A := by
    intro x hx
    exact hx.1.1
  have hHB : H ≤ B := by
    intro x hx
    exact hx.1.2
  have hHM3 : H ≤ M3 := by
    intro x hx
    exact hx.2
  constructor
  · have hsplit :=
      NormalForm.PullbackBasis.finrank_quotientImage_add_kernelPart_eq (W := A) (N := H)
    have hker : Module.finrank K (H.comap A.subtype) = Module.finrank K H :=
      finrank_comap_subtype_eq_of_le H A hHA
    rw [hker] at hsplit
    exact hsplit
  constructor
  · have hsplit :=
      NormalForm.PullbackBasis.finrank_quotientImage_add_kernelPart_eq (W := B) (N := H)
    have hker : Module.finrank K (H.comap B.subtype) = Module.finrank K H :=
      finrank_comap_subtype_eq_of_le H B hHB
    rw [hker] at hsplit
    exact hsplit
  · have hsplit :=
      NormalForm.PullbackBasis.finrank_quotientImage_add_kernelPart_eq (W := M3) (N := H)
    have hker : Module.finrank K (H.comap M3.subtype) = Module.finrank K H :=
      finrank_comap_subtype_eq_of_le H M3 hHM3
    rw [hker] at hsplit
    exact hsplit

/--
If `H = A ⊓ B ⊓ M3` is nonzero, each of the three rows has strictly smaller dimension modulo `H`.
-/
theorem NormalForm.TripleQuotient.tripleIntersectionQuotient_finrank_lt_of_common_pos
    [FiniteDimensional K E] (A B M3 : Submodule K E) :
    let H : Submodule K E := A ⊓ B ⊓ M3
    0 < Module.finrank K H →
      Module.finrank K (A.map H.mkQ) < Module.finrank K A ∧
        Module.finrank K (B.map H.mkQ) < Module.finrank K B ∧
          Module.finrank K (M3.map H.mkQ) < Module.finrank K M3 := by
  dsimp only
  intro hpos
  have hsplits := NormalForm.TripleQuotient.tripleIntersectionQuotient_finrank_splits A B M3
  dsimp only at hsplits
  constructor
  · omega
  constructor
  · omega
  · omega

/--
If `A ⊓ B ⊓ M3 ⊓ D = ⊥`, the image of `D` modulo `A ⊓ B ⊓ M3` has the same dimension as `D`.
-/
theorem NormalForm.TripleQuotient.tripleIntersectionQuotient_fourth_finrank_eq
    [FiniteDimensional K E] (A B M3 D : Submodule K E)
    (hfour : A ⊓ B ⊓ M3 ⊓ D = ⊥) :
    let H : Submodule K E := A ⊓ B ⊓ M3
    Module.finrank K (D.map H.mkQ) = Module.finrank K D := by
  dsimp only
  let H : Submodule K E := A ⊓ B ⊓ M3
  have hsplit :=
    NormalForm.PullbackBasis.finrank_quotientImage_add_kernelPart_eq (W := D) (N := H)
  have hdis : Disjoint D H := by
    simpa [H] using
      (submodule_tripleIntersection_disjoint_fourth_of_fourfold_eq_bot
        (A := A) (B := B) (C := M3) (D := D) hfour)
  have hker_bot : H.comap D.subtype = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    change (x : E) ∈ H at hx
    have hx0 : (x : E) = 0 := by
      rw [Submodule.disjoint_def] at hdis
      exact hdis (x : E) x.2 hx
    exact Subtype.ext hx0
  have hker_finrank : Module.finrank K (H.comap D.subtype) = 0 := by
    rw [hker_bot]
    simp
  rw [hker_finrank, Nat.add_zero] at hsplit
  simpa [H] using hsplit

/--
If `A ⊓ B ⊓ M3 ⊓ D = ⊥` and `H = A ⊓ B ⊓ M3`, the dimensions of the four rows modulo `H`, plus
`3 · dim H`, add up to `dim A + dim B + dim M3 + dim D`.
-/
theorem NormalForm.TripleQuotient.tripleIntersectionQuotient_total_finrank_eq
    [FiniteDimensional K E] (A B M3 D : Submodule K E)
    (hfour : A ⊓ B ⊓ M3 ⊓ D = ⊥) :
    let H : Submodule K E := A ⊓ B ⊓ M3
    Module.finrank K (A.map H.mkQ) + Module.finrank K (B.map H.mkQ) +
          Module.finrank K (M3.map H.mkQ) + Module.finrank K (D.map H.mkQ) +
        3 * Module.finrank K H =
      Module.finrank K A + Module.finrank K B + Module.finrank K M3 +
        Module.finrank K D := by
  dsimp only
  have hsplits := NormalForm.TripleQuotient.tripleIntersectionQuotient_finrank_splits A B M3
  have hfourth := NormalForm.TripleQuotient.tripleIntersectionQuotient_fourth_finrank_eq
    A B M3 D hfour
  dsimp only at hsplits hfourth
  omega

/--
If `A ⊓ B ⊓ M3 ⊓ D = ⊥` and `H = A ⊓ B ⊓ M3` is nonzero, the total dimension of the four rows
modulo `H` is strictly smaller than `dim A + dim B + dim M3 + dim D`.
-/
theorem NormalForm.TripleQuotient.tripleIntersectionQuotient_total_finrank_lt_of_common_pos
    [FiniteDimensional K E] (A B M3 D : Submodule K E)
    (hfour : A ⊓ B ⊓ M3 ⊓ D = ⊥) :
    let H : Submodule K E := A ⊓ B ⊓ M3
    0 < Module.finrank K H →
      Module.finrank K (A.map H.mkQ) + Module.finrank K (B.map H.mkQ) +
          Module.finrank K (M3.map H.mkQ) + Module.finrank K (D.map H.mkQ) <
        Module.finrank K A + Module.finrank K B + Module.finrank K M3 +
          Module.finrank K D := by
  dsimp only
  intro hpos
  have htotal :=
    NormalForm.TripleQuotient.tripleIntersectionQuotient_total_finrank_eq A B M3 D hfour
  dsimp only at htotal
  omega

/--
The core/tail form-(18) bases of §5.2, modulo the triple intersection `H = A ⊓ B ⊓ M3`, with no
containment hypothesis on the rows. There is a complement `U` of the core
`C = M3' ⊓ (A' ⊔ B')` in `M3'`, disjoint from `A' ⊔ B'`, such that the three core/tail row
families are bases of `A'`, `B'` and `M3'`, the full variable family is a basis of
`A' ⊔ B' ⊔ M3'`, and `dim M3' = dim C + dim U`.
-/
theorem NormalForm.TripleQuotient.exists_firstThreeCoreTailForm18Families_afterTripleQuotient
    [FiniteDimensional K E]
    (A B M3 : Submodule K E) :
    let H : Submodule K E := A ⊓ B ⊓ M3
    let A' : Submodule K (E ⧸ H) := A.map H.mkQ
    let B' : Submodule K (E ⧸ H) := B.map H.mkQ
    let M3' : Submodule K (E ⧸ H) := M3.map H.mkQ
    let hABC' : A' ⊓ B' ⊓ M3' = ⊥ := by
      simpa [H, A', B', M3'] using submodule_triple_map_mkQ_inf_eq_bot A B M3
    ∃ U : Submodule K (E ⧸ H),
      let C := NormalForm.FirstThree.thirdRowInPairSpan A' B' M3'
      U ≤ M3' ∧
        Disjoint C U ∧
          Disjoint (A' ⊔ B') U ∧
            C ⊔ U = M3' ∧
              LinearIndependent K (NormalForm.FirstThree.coreTailFirstRowForm18Family A' B' C) ∧
                Submodule.span K
                    (Set.range (NormalForm.FirstThree.coreTailFirstRowForm18Family A' B' C)) =
                  A' ∧
                  LinearIndependent K
                    (NormalForm.FirstThree.coreTailSecondRowForm18Family A' B' C) ∧
                    Submodule.span K
                        (Set.range
                          (NormalForm.FirstThree.coreTailSecondRowForm18Family A' B' C)) =
                      B' ∧
                      LinearIndependent K
                        (NormalForm.FirstThree.coreTailThirdRowForm18Family
                          (NormalForm.FirstThree.thirdRowInPairSpan_le_pairSpan A' B' M3')
                          (NormalForm.FirstThree.pair_thirdRowInPairSpan_inf_eq_bot hABC')
                          (Basis.ofVectorSpace K U)) ∧
                        Submodule.span K
                            (Set.range
                              (NormalForm.FirstThree.coreTailThirdRowForm18Family
                                (NormalForm.FirstThree.thirdRowInPairSpan_le_pairSpan A' B' M3')
                                (NormalForm.FirstThree.pair_thirdRowInPairSpan_inf_eq_bot hABC')
                                (Basis.ofVectorSpace K U))) =
                          M3' ∧
                          LinearIndependent K
                            (NormalForm.FirstThree.coreTailFullVariableFamily
                              (NormalForm.FirstThree.thirdRowInPairSpan_le_pairSpan A' B' M3')
                              (NormalForm.FirstThree.pair_thirdRowInPairSpan_inf_eq_bot hABC')
                              (Basis.ofVectorSpace K U)) ∧
                            Submodule.span K
                                (Set.range
                                  (NormalForm.FirstThree.coreTailFullVariableFamily
                                    (NormalForm.FirstThree.thirdRowInPairSpan_le_pairSpan A' B' M3')
                                    (NormalForm.FirstThree.pair_thirdRowInPairSpan_inf_eq_bot hABC')
                                    (Basis.ofVectorSpace K U))) =
                              (A' ⊔ B') ⊔ M3' ∧
                              Module.finrank K M3' =
                                Module.finrank K C + Module.finrank K U := by
  dsimp only
  let H : Submodule K E := A ⊓ B ⊓ M3
  let A' : Submodule K (E ⧸ H) := A.map H.mkQ
  let B' : Submodule K (E ⧸ H) := B.map H.mkQ
  let M3' : Submodule K (E ⧸ H) := M3.map H.mkQ
  have hABC' : A' ⊓ B' ⊓ M3' = ⊥ := by
    simpa [H, A', B', M3'] using submodule_triple_map_mkQ_inf_eq_bot A B M3
  exact NormalForm.FirstThree.exists_firstThreeCoreTailForm18Families A' B' M3' hABC'

/--
The form-(18) bases of §5.2, modulo the triple intersection `H = A ⊓ B ⊓ M3`, when
`A ≤ B ⊔ M3` and `B ≤ A ⊔ M3`. There is a complement `U` of the core `C = (A' ⊔ B') ⊓ M3'` in
`M3'`, disjoint from `A' ⊔ B'`, such that the three form-(18) row families are bases of `A'`,
`B'` and `M3'`, the full variable family is a basis of `A' ⊔ B' ⊔ M3'`, and
`dim M3' = dim C + dim U`.
-/
theorem NormalForm.TripleQuotient.exists_firstThreeForm18Families_afterTripleQuotient
    [FiniteDimensional K E]
    (A B M3 : Submodule K E)
    (hA : A ≤ B ⊔ M3) (hB : B ≤ A ⊔ M3) :
    let H : Submodule K E := A ⊓ B ⊓ M3
    let A' : Submodule K (E ⧸ H) := A.map H.mkQ
    let B' : Submodule K (E ⧸ H) := B.map H.mkQ
    let M3' : Submodule K (E ⧸ H) := M3.map H.mkQ
    let hA' : A' ≤ B' ⊔ M3' :=
      (NormalForm.TripleQuotient.tripleIntersectionQuotient_hypotheses A B M3 hA hB).1
    let hB' : B' ≤ A' ⊔ M3' :=
      (NormalForm.TripleQuotient.tripleIntersectionQuotient_hypotheses A B M3 hA hB).2.1
    let hABC' : A' ⊓ B' ⊓ M3' = ⊥ :=
      (NormalForm.TripleQuotient.tripleIntersectionQuotient_hypotheses A B M3 hA hB).2.2
    ∃ U : Submodule K (E ⧸ H),
      U ≤ M3' ∧
        Disjoint (NormalForm.FirstThree.thirdRowInPairSpan A' B' M3') U ∧
          Disjoint (A' ⊔ B') U ∧
            NormalForm.FirstThree.thirdRowInPairSpan A' B' M3' ⊔ U = M3' ∧
              LinearIndependent K (NormalForm.FirstThree.firstRowForm18Family hA') ∧
                Submodule.span K
                    (Set.range (NormalForm.FirstThree.firstRowForm18Family hA')) =
                  A' ∧
                  LinearIndependent K (NormalForm.FirstThree.secondRowForm18Family hB') ∧
                    Submodule.span K
                        (Set.range (NormalForm.FirstThree.secondRowForm18Family hB')) =
                      B' ∧
                      LinearIndependent K
                        (NormalForm.FirstThree.thirdRowForm18Family
                          hABC' (Basis.ofVectorSpace K U)) ∧
                        Submodule.span K
                            (Set.range
                              (NormalForm.FirstThree.thirdRowForm18Family
                                hABC' (Basis.ofVectorSpace K U))) =
                          M3' ∧
                          LinearIndependent K
                            (NormalForm.FirstThree.fullVariableForm18Family hA' hB'
                              hABC' (Basis.ofVectorSpace K U)) ∧
                            Submodule.span K
                                (Set.range
                                  (NormalForm.FirstThree.fullVariableForm18Family hA' hB'
                                    hABC' (Basis.ofVectorSpace K U))) =
                              (A' ⊔ B') ⊔ M3' ∧
                              Module.finrank K M3' =
                                Module.finrank K
                                    (NormalForm.FirstThree.thirdRowInPairSpan A' B' M3') +
                                  Module.finrank K U := by
  dsimp only
  let H : Submodule K E := A ⊓ B ⊓ M3
  let A' : Submodule K (E ⧸ H) := A.map H.mkQ
  let B' : Submodule K (E ⧸ H) := B.map H.mkQ
  let M3' : Submodule K (E ⧸ H) := M3.map H.mkQ
  have hhyp := NormalForm.TripleQuotient.tripleIntersectionQuotient_hypotheses A B M3 hA hB
  exact NormalForm.FirstThree.exists_firstThreeForm18Families A' B' M3'
    hhyp.1 hhyp.2.1 hhyp.2.2

end Grassmann.Pseudorandom
