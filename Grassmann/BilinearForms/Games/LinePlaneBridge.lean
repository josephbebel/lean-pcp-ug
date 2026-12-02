import Grassmann.BilinearForms.Games.LinePlaneGame
import Grassmann.BilinearForms.Games.PlaneDecoder

/-!
# The binary affine line-plane game and its three-point incidence model

This file identifies the quotient-valued affine line-plane game
(`Grassmann.BilinearForms.AffineLinePlaneGame.game`) over `F₂^r` with the binary direction-plane
design.  One-dimensional subspaces correspond to nonzero directions (`binaryDirectionLineEquiv`),
two-dimensional subspaces to direction planes `{h, k, h + k}` (`binaryDirectionPlaneEquiv`), and
the game's incidence edges to pairs of a plane and one of its three directions.  A strategy is
decoded into affine data: an affine line `selectedAffinePair` in each direction and an affine plane
in each direction plane.  The strategy wins an edge exactly when the decoded line lies in the
decoded plane, so its game loss equals the three-point incidence rejection of the decoded data
(`binaryStrategyIncidenceRejection_eq_one_sub_winProb`).

The main results, for `r ≥ 3`: a strategy winning with probability at least `7/8` agrees with the
point strategy of one vector `x` except on a fraction at most five times its loss of the line
questions and at most six times its loss of the plane questions
(`exists_pointStrategy_close_of_binaryGame_winProb_ge_seven_eighth`), and a strategy winning with
probability one is a point strategy (`exists_eq_pointStrategy_of_binaryGame_winProb_eq_one`).
-/

namespace Grassmann.BilinearForms
open Games
section

open Grassmann.Affine
open Probability

noncomputable section

/-- Two distinct nonzero binary vectors are linearly independent. -/
theorem binaryVector_pair_linearIndependent {r : ℕ}
    (h k : NonzeroVector r) (hne : h ≠ k) :
    LinearIndependent F2 ![h.1, k.1] := by
  rw [LinearIndependent.pair_iff' h.2]
  intro a
  rcases f2_eq_zero_or_one a with ha | ha
  · simpa [ha] using Ne.symm k.2
  · rw [ha, one_smul]
    intro heq
    apply hne
    exact Subtype.ext heq

/-- The one-dimensional subspace `span{h}` of `F₂^r`, as a line question of the game. -/
def binaryDirectionLine {r : ℕ} (h : NonzeroVector r) :
    LinFlat F2 (Fin r → F2) 1 where
  carrier := F2 ∙ h.1
  finrank_eq := finrank_span_singleton h.2

/-- Over `F₂`, nonzero vectors classify one-dimensional subspaces without a
projective scalar ambiguity. -/
theorem binaryDirectionLine_injective {r : ℕ} :
    Function.Injective (binaryDirectionLine : NonzeroVector r →
      LinFlat F2 (Fin r → F2) 1) := by
  intro h k heq
  apply Subtype.ext
  have hh : h.1 ∈ (binaryDirectionLine k).carrier := by
    rw [← heq]
    exact Submodule.mem_span_singleton_self h.1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hh
  rcases f2_eq_zero_or_one c with hzero | hone
  · rw [hzero, zero_smul] at hc
    exact False.elim (h.2 hc.symm)
  · rw [hone, one_smul] at hc
    exact hc.symm

/-- Every one-dimensional binary linear flat has a nonzero carrier vector. -/
theorem exists_nonzero_mem_binaryLine {r : ℕ}
    (L : LinFlat F2 (Fin r → F2) 1) :
    ∃ v : Fin r → F2, v ∈ L.carrier ∧ v ≠ 0 := by
  let : Nontrivial L.carrier :=
    Module.nontrivial_of_finrank_pos (R := F2) (by rw [L.finrank_eq]; omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : L.carrier)
  refine ⟨v.1, v.2, ?_⟩
  intro hzero
  apply hv
  apply Subtype.ext
  exact hzero

/-- Every one-dimensional binary game question is represented by a unique
nonzero direction. -/
theorem binaryDirectionLine_surjective {r : ℕ} :
    Function.Surjective (binaryDirectionLine : NonzeroVector r →
      LinFlat F2 (Fin r → F2) 1) := by
  intro L
  obtain ⟨v, hv, hvzero⟩ := exists_nonzero_mem_binaryLine L
  let h : NonzeroVector r := ⟨v, hvzero⟩
  refine ⟨h, ?_⟩
  apply LinFlat.ext
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rw [Set.singleton_subset_iff]
    exact hv
  · rw [(binaryDirectionLine h).finrank_eq, L.finrank_eq]

/-- Nonzero binary vectors classify all one-dimensional game questions. -/
def binaryDirectionLineEquiv {r : ℕ} :
    NonzeroVector r ≃ LinFlat F2 (Fin r → F2) 1 :=
  Equiv.ofBijective binaryDirectionLine
    ⟨binaryDirectionLine_injective, binaryDirectionLine_surjective⟩

/-- The two-dimensional linear-flat question spanned by two distinct binary
directions. -/
def binaryPairDirectionPlane {r : ℕ}
    (h k : NonzeroVector r) (hne : h ≠ k) :
    LinFlat F2 (Fin r → F2) 2 where
  carrier := Submodule.span F2 (Set.range ![h.1, k.1])
  finrank_eq := by
    rw [finrank_span_eq_card (binaryVector_pair_linearIndependent h k hne)]
    simp

/-- The first chosen generator of a binary direction plane. -/
def binaryDirectionPlaneFirst {r : ℕ} (P : BinaryDirectionPlane r) :
    NonzeroVector r :=
  Classical.choose P.2

/-- The second chosen generator of a binary direction plane. -/
def binaryDirectionPlaneSecond {r : ℕ} (P : BinaryDirectionPlane r) :
    NonzeroVector r :=
  Classical.choose (Classical.choose_spec P.2)

/-- The two chosen generators of a binary direction plane are distinct. -/
theorem binaryDirectionPlaneFirst_ne_second {r : ℕ}
    (P : BinaryDirectionPlane r) :
    binaryDirectionPlaneFirst P ≠ binaryDirectionPlaneSecond P :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec P.2))

/-- The chosen generators recover the represented direction triple. -/
theorem binaryDirectionPlane_chosenGenerators {r : ℕ}
    (P : BinaryDirectionPlane r) :
    P.1 = {binaryDirectionPlaneFirst P, binaryDirectionPlaneSecond P,
      sumDirection (binaryDirectionPlaneFirst P) (binaryDirectionPlaneSecond P)
        (binaryDirectionPlaneFirst_ne_second P)} :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec P.2))

/-- The two-dimensional subspace spanned by a binary direction plane, as a plane question of the
game (built from two chosen generators of the plane). -/
def binaryDirectionPlaneFlat {r : ℕ} (P : BinaryDirectionPlane r) :
    LinFlat F2 (Fin r → F2) 2 :=
  binaryPairDirectionPlane (binaryDirectionPlaneFirst P)
    (binaryDirectionPlaneSecond P) (binaryDirectionPlaneFirst_ne_second P)

/-- Every direction of a binary direction plane lies in the subspace `binaryDirectionPlaneFlat`.
-/
theorem direction_mem_binaryDirectionPlaneFlat {r : ℕ}
    (P : BinaryDirectionPlane r) (h : NonzeroVector r) (hh : h ∈ P.1) :
    h.1 ∈ (binaryDirectionPlaneFlat P).carrier := by
  rw [binaryDirectionPlane_chosenGenerators P] at hh
  simp only [Finset.mem_insert, Finset.mem_singleton] at hh
  rcases hh with hfirst | hsecond | hsum
  · subst h
    apply Submodule.subset_span
    exact Set.mem_range_self 0
  · subst h
    apply Submodule.subset_span
    exact Set.mem_range_self 1
  · subst h
    apply Submodule.add_mem
    · apply Submodule.subset_span
      exact Set.mem_range_self 0
    · apply Submodule.subset_span
      exact Set.mem_range_self 1

/-- Every two-dimensional binary linear flat is represented by a binary
direction triple. -/
theorem binaryDirectionPlaneFlat_surjective {r : ℕ} :
    Function.Surjective (binaryDirectionPlaneFlat : BinaryDirectionPlane r →
      LinFlat F2 (Fin r → F2) 2) := by
  intro L
  let : Nontrivial L.carrier :=
    Module.nontrivial_of_finrank_pos (R := F2) (by rw [L.finrank_eq]; omega)
  obtain ⟨x, hx⟩ := exists_ne (0 : L.carrier)
  have hxzero : x.1 ≠ 0 := by
    intro hzero
    apply hx
    apply Subtype.ext
    exact hzero
  obtain ⟨y, hxyIndependent⟩ :=
    exists_linearIndependent_pair_of_one_lt_finrank
      (R := F2) (M := L.carrier) (by rw [L.finrank_eq]; omega) hx
  have hyzero : y.1 ≠ 0 := by
    intro hzero
    exact hxyIndependent.ne_zero 1 (Subtype.ext hzero)
  let h : NonzeroVector r := ⟨x.1, hxzero⟩
  let k : NonzeroVector r := ⟨y.1, hyzero⟩
  have hne : h ≠ k := by
    intro heq
    have hxy : x = y := by
      apply Subtype.ext
      exact congrArg (fun z : NonzeroVector r => z.1) heq
    have hdistinct :=
      (LinearIndependent.pair_iff' hx).mp hxyIndependent (1 : F2)
    exact hdistinct (by simp [hxy])
  let P := directionPlane h k hne
  let S := (binaryPairDirectionPlane h k hne).carrier
  have hS_le_L : S ≤ L.carrier := by
    apply Submodule.span_le.mpr
    intro v hv
    rcases hv with ⟨i, rfl⟩
    fin_cases i
    · exact x.2
    · exact y.2
  have hS_eq_L : S = L.carrier := by
    apply Submodule.eq_of_le_of_finrank_eq hS_le_L
    rw [show Module.finrank F2 S = 2 from
      (binaryPairDirectionPlane h k hne).finrank_eq, L.finrank_eq]
  have hS_le_plane : S ≤ (binaryDirectionPlaneFlat P).carrier := by
    apply Submodule.span_le.mpr
    intro v hv
    rcases hv with ⟨i, rfl⟩
    fin_cases i
    · exact direction_mem_binaryDirectionPlaneFlat P h (by
        simp [P, directionPlane])
    · exact direction_mem_binaryDirectionPlaneFlat P k (by
        simp [P, directionPlane])
  have hS_eq_plane : S = (binaryDirectionPlaneFlat P).carrier := by
    apply Submodule.eq_of_le_of_finrank_eq hS_le_plane
    rw [show Module.finrank F2 S = 2 from
      (binaryPairDirectionPlane h k hne).finrank_eq,
      (binaryDirectionPlaneFlat P).finrank_eq]
  refine ⟨P, ?_⟩
  apply LinFlat.ext
  exact hS_eq_plane.symm.trans hS_eq_L

/-- For a direction `h ∈ P`, the line `span{h}` is contained in the plane subspace
`binaryDirectionPlaneFlat P`. -/
theorem binaryDirectionLine_le_planeFlat {r : ℕ}
    (P : BinaryDirectionPlane r) (h : NonzeroVector r) (hh : h ∈ P.1) :
    (binaryDirectionLine h).carrier ≤ (binaryDirectionPlaneFlat P).carrier := by
  apply Submodule.span_le.mpr
  rw [Set.singleton_subset_iff]
  exact direction_mem_binaryDirectionPlaneFlat P h hh

noncomputable instance decidableMemBinaryDirectionPlaneFlat {r : ℕ}
    (P : BinaryDirectionPlane r) (v : Fin r → F2) :
    Decidable (v ∈ (binaryDirectionPlaneFlat P).carrier) :=
  Classical.propDecidable _

/-- The vectors of the subspace `binaryDirectionPlaneFlat P`, as a finset. -/
def binaryDirectionPlaneCarrierPoints {r : ℕ} (P : BinaryDirectionPlane r) :
    Finset (Fin r → F2) :=
  Finset.univ.filter fun v => v ∈ (binaryDirectionPlaneFlat P).carrier

/-- The explicit carrier-point finset is equivalent to the carrier subtype. -/
def binaryDirectionPlaneCarrierPointsEquiv {r : ℕ} (P : BinaryDirectionPlane r) :
    ↥(binaryDirectionPlaneCarrierPoints P) ≃ (binaryDirectionPlaneFlat P).carrier where
  toFun v := ⟨v.1, (Finset.mem_filter.mp v.2).2⟩
  invFun v := ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The subspace `binaryDirectionPlaneFlat P` has four vectors. -/
theorem card_binaryDirectionPlaneCarrierPoints {r : ℕ}
    (P : BinaryDirectionPlane r) :
    (binaryDirectionPlaneCarrierPoints P).card = 4 := by
  calc
    (binaryDirectionPlaneCarrierPoints P).card =
        Fintype.card ↥(binaryDirectionPlaneCarrierPoints P) :=
      (Fintype.card_coe _).symm
    _ = Fintype.card (binaryDirectionPlaneFlat P).carrier :=
      Fintype.card_congr (binaryDirectionPlaneCarrierPointsEquiv P)
    _ = Fintype.card F2 ^ Module.finrank F2 (binaryDirectionPlaneFlat P).carrier :=
      Module.card_eq_pow_finrank
    _ = 4 := by
      rw [(binaryDirectionPlaneFlat P).finrank_eq]
      norm_num

/-- With origin zero, the four-point affine plane `binaryAffinePlanePoints P 0` is the subspace
`binaryDirectionPlaneFlat P`. -/
theorem binaryAffinePlanePoints_zero_eq_carrierPoints {r : ℕ}
    (P : BinaryDirectionPlane r) :
    binaryAffinePlanePoints P 0 = binaryDirectionPlaneCarrierPoints P := by
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    unfold binaryAffinePlanePoints at hv
    simp only [Finset.mem_insert, Finset.mem_image] at hv
    rcases hv with rfl | hv
    · simp [binaryDirectionPlaneCarrierPoints]
    · obtain ⟨h, hh, rfl⟩ := hv
      simp only [zero_add]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, direction_mem_binaryDirectionPlaneFlat P h hh⟩
  · rw [card_binaryDirectionPlaneCarrierPoints, card_binaryAffinePlanePoints]

/-- A binary direction plane is determined by its four vectors including
zero. -/
theorem binaryDirectionPlane_eq_of_zero_planePoints_eq {r : ℕ}
    (P Q : BinaryDirectionPlane r)
    (heq : binaryAffinePlanePoints P 0 = binaryAffinePlanePoints Q 0) :
    P = Q := by
  apply Subtype.ext
  apply Finset.Subset.antisymm
  · intro h hh
    have hv : h.1 ∈ binaryAffinePlanePoints P 0 := by
      unfold binaryAffinePlanePoints
      exact Finset.mem_insert.mpr (Or.inr
        (Finset.mem_image.mpr ⟨h, hh, by simp⟩))
    rw [heq] at hv
    unfold binaryAffinePlanePoints at hv
    rcases Finset.mem_insert.mp hv with hzero | hvImage
    · exact False.elim (h.2 hzero)
    · obtain ⟨k, hk, hval⟩ := Finset.mem_image.mp hvImage
      have hhk : h = k := by
        apply Subtype.ext
        simpa using hval.symm
      rwa [hhk]
  · intro h hh
    have hv : h.1 ∈ binaryAffinePlanePoints Q 0 := by
      unfold binaryAffinePlanePoints
      exact Finset.mem_insert.mpr (Or.inr
        (Finset.mem_image.mpr ⟨h, hh, by simp⟩))
    rw [← heq] at hv
    unfold binaryAffinePlanePoints at hv
    rcases Finset.mem_insert.mp hv with hzero | hvImage
    · exact False.elim (h.2 hzero)
    · obtain ⟨k, hk, hval⟩ := Finset.mem_image.mp hvImage
      have hhk : h = k := by
        apply Subtype.ext
        simpa using hval.symm
      rwa [hhk]

/-- Binary direction triples classify two-dimensional binary game questions
injectively. -/
theorem binaryDirectionPlaneFlat_injective {r : ℕ} :
    Function.Injective (binaryDirectionPlaneFlat : BinaryDirectionPlane r →
      LinFlat F2 (Fin r → F2) 2) := by
  intro P Q heq
  apply binaryDirectionPlane_eq_of_zero_planePoints_eq
  rw [binaryAffinePlanePoints_zero_eq_carrierPoints,
    binaryAffinePlanePoints_zero_eq_carrierPoints]
  apply Finset.ext
  intro v
  unfold binaryDirectionPlaneCarrierPoints
  have hcarrier := congrArg LinFlat.carrier heq
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hcarrier]

/-- Binary direction triples classify all two-dimensional game questions. -/
def binaryDirectionPlaneEquiv {r : ℕ} :
    BinaryDirectionPlane r ≃ LinFlat F2 (Fin r → F2) 2 :=
  Equiv.ofBijective binaryDirectionPlaneFlat
    ⟨binaryDirectionPlaneFlat_injective, binaryDirectionPlaneFlat_surjective⟩

/-- A nonzero vector lies in the subspace `binaryDirectionPlaneFlat P` exactly when it is one of
the three directions of `P`. -/
theorem mem_binaryDirectionPlaneFlat_iff {r : ℕ}
    (P : BinaryDirectionPlane r) (h : NonzeroVector r) :
    h.1 ∈ (binaryDirectionPlaneFlat P).carrier ↔ h ∈ P.1 := by
  constructor
  · intro hcarrier
    have hv : h.1 ∈ binaryDirectionPlaneCarrierPoints P :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcarrier⟩
    rw [← binaryAffinePlanePoints_zero_eq_carrierPoints] at hv
    unfold binaryAffinePlanePoints at hv
    rcases Finset.mem_insert.mp hv with hzero | hvImage
    · exact False.elim (h.2 hzero)
    · obtain ⟨k, hk, hval⟩ := Finset.mem_image.mp hvImage
      have hhk : h = k := by
        apply Subtype.ext
        simpa using hval.symm
      rwa [hhk]
  · exact direction_mem_binaryDirectionPlaneFlat P h

/-- A vector lies in the four-point affine plane through `origin` exactly when its difference
from `origin` lies in the subspace `binaryDirectionPlaneFlat P`. -/
theorem mem_binaryAffinePlanePoints_iff_sub_mem_planeFlat {r : ℕ}
    (P : BinaryDirectionPlane r) (origin x : Fin r → F2) :
    x ∈ binaryAffinePlanePoints P origin ↔
      x - origin ∈ (binaryDirectionPlaneFlat P).carrier := by
  have htranslate : binaryAffinePlanePoints P origin =
      (binaryAffinePlanePoints P 0).image fun v => origin + v := by
    apply Finset.ext
    intro y
    simp only [binaryAffinePlanePoints, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hy
      rcases hy with rfl | ⟨h, hh, rfl⟩
      · exact ⟨0, Or.inl rfl, by simp⟩
      · exact ⟨h.1, Or.inr ⟨h, hh, by simp⟩, by simp⟩
    · rintro ⟨v, hv, rfl⟩
      rcases hv with rfl | ⟨h, hh, rfl⟩
      · exact Or.inl (by simp)
      · exact Or.inr ⟨h, hh, by simp⟩
  rw [htranslate, binaryAffinePlanePoints_zero_eq_carrierPoints]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hvCarrier := (Finset.mem_filter.mp hv).2
    simpa using hvCarrier
  · intro hx
    refine ⟨x - origin, ?_, by abel⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩

/-- For a member direction, containment of the whole selected line in an
affine plane is equivalent to containment of its decoded base point. -/
theorem binaryAffinePlaneAccepts_iff_base_mem {r : ℕ}
    (base : NonzeroVector r → (Fin r → F2))
    (planeOrigin : BinaryDirectionPlane r → (Fin r → F2))
    (P : BinaryDirectionPlane r) (h : NonzeroVector r) (hh : h ∈ P.1) :
    binaryAffinePlaneAccepts base planeOrigin P h ↔
      base h ∈ binaryAffinePlanePoints P (planeOrigin P) := by
  constructor
  · intro haccept
    exact haccept (by simp [selectedAffinePair])
  · intro hbase x hx
    simp only [selectedAffinePair, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hbase
    · rw [mem_binaryAffinePlanePoints_iff_sub_mem_planeFlat] at hbase ⊢
      have hdir := direction_mem_binaryDirectionPlaneFlat P h hh
      have hadd := Submodule.add_mem (binaryDirectionPlaneFlat P).carrier hbase hdir
      convert hadd using 1
      all_goals abel

/-- The game incidence edge given by the plane question of `P` and the line question of a
direction `h ∈ P`. -/
def binaryDirectionIncidence {r : ℕ}
    (P : BinaryDirectionPlane r) (h : NonzeroVector r) (hh : h ∈ P.1) :
    Grassmann.BilinearForms.AffineLinePlaneGame.Incidence
      (K := F2) (V := Fin r → F2) :=
  ⟨(binaryDirectionLine h, binaryDirectionPlaneFlat P),
    binaryDirectionLine_le_planeFlat P h hh⟩

/-- Pairs `(P, h)` of a binary direction plane and one of its directions. -/
def BinaryDirectionIncidenceIndex (r : ℕ) :=
  {pair : BinaryDirectionPlane r × NonzeroVector r // pair.2 ∈ pair.1.1}

noncomputable instance {r : ℕ} : Fintype (BinaryDirectionIncidenceIndex r) := by
  unfold BinaryDirectionIncidenceIndex
  infer_instance

/-- The game incidence edge of a pair `(P, h)`. -/
def binaryDirectionIncidenceMap {r : ℕ} (index : BinaryDirectionIncidenceIndex r) :
    Grassmann.BilinearForms.AffineLinePlaneGame.Incidence
      (K := F2) (V := Fin r → F2) :=
  binaryDirectionIncidence index.1.1 index.1.2 index.2

/-- Pairs `(P, h)` enumerate the incidence edges of the game bijectively. -/
theorem binaryDirectionIncidenceMap_bijective {r : ℕ} :
    Function.Bijective (binaryDirectionIncidenceMap :
      BinaryDirectionIncidenceIndex r →
        Grassmann.BilinearForms.AffineLinePlaneGame.Incidence
          (K := F2) (V := Fin r → F2)) := by
  constructor
  · intro first second heq
    apply Subtype.ext
    apply Prod.ext
    · apply binaryDirectionPlaneFlat_injective
      exact congrArg (fun incidence => incidence.1.2) heq
    · apply binaryDirectionLine_injective
      exact congrArg (fun incidence => incidence.1.1) heq
  · intro incidence
    obtain ⟨P, hplane⟩ := binaryDirectionPlaneFlat_surjective incidence.1.2
    obtain ⟨h, hline⟩ := binaryDirectionLine_surjective incidence.1.1
    have hcarrier : h.1 ∈ (binaryDirectionPlaneFlat P).carrier := by
      rw [hplane]
      apply incidence.2
      rw [← hline]
      exact Submodule.mem_span_singleton_self h.1
    have hmember : h ∈ P.1 :=
      (mem_binaryDirectionPlaneFlat_iff P h).mp hcarrier
    let index : BinaryDirectionIncidenceIndex r := ⟨(P, h), hmember⟩
    refine ⟨index, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · exact hline
    · exact hplane

/-- Equivalence between pairs `(P, h)` and the incidence edges of the game. -/
def binaryDirectionIncidenceEquiv {r : ℕ} :
    BinaryDirectionIncidenceIndex r ≃
      Grassmann.BilinearForms.AffineLinePlaneGame.Incidence
        (K := F2) (V := Fin r → F2) :=
  Equiv.ofBijective binaryDirectionIncidenceMap
    binaryDirectionIncidenceMap_bijective

/-- Reassociate a binary incidence index as a plane together with a member
direction. -/
def binaryDirectionIncidenceSigmaEquiv {r : ℕ} :
    BinaryDirectionIncidenceIndex r ≃
      Σ P : BinaryDirectionPlane r, ↥P.1 where
  toFun index := ⟨index.1.1, ⟨index.1.2, index.2⟩⟩
  invFun index := ⟨(index.1, index.2.1), index.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The binary line-plane game has exactly three incidence edges per plane question. -/
theorem card_binary_gameIncidence {r : ℕ} :
    Fintype.card (Grassmann.BilinearForms.AffineLinePlaneGame.Incidence
      (K := F2) (V := Fin r → F2)) =
      3 * Fintype.card (BinaryDirectionPlane r) := by
  calc
    Fintype.card (Grassmann.BilinearForms.AffineLinePlaneGame.Incidence
        (K := F2) (V := Fin r → F2)) =
        Fintype.card (BinaryDirectionIncidenceIndex r) :=
      Fintype.card_congr binaryDirectionIncidenceEquiv.symm
    _ = Fintype.card (Σ P : BinaryDirectionPlane r, ↥P.1) :=
      Fintype.card_congr binaryDirectionIncidenceSigmaEquiv
    _ = ∑ P : BinaryDirectionPlane r, Fintype.card ↥P.1 :=
      Fintype.card_sigma
    _ = ∑ _P : BinaryDirectionPlane r, 3 := by
      apply Finset.sum_congr rfl
      intro P _hP
      rw [Fintype.card_coe, card_binaryDirectionPlane]
    _ = 3 * Fintype.card (BinaryDirectionPlane r) := by
      simp [Nat.mul_comm]

@[simp]
theorem binaryDirectionIncidence_line {r : ℕ}
    (P : BinaryDirectionPlane r) (h : NonzeroVector r) (hh : h ∈ P.1) :
    (binaryDirectionIncidence P h hh).1.1 = binaryDirectionLine h := rfl

@[simp]
theorem binaryDirectionIncidence_plane {r : ℕ}
    (P : BinaryDirectionPlane r) (h : NonzeroVector r) (hh : h ∈ P.1) :
    (binaryDirectionIncidence P h hh).1.2 = binaryDirectionPlaneFlat P := rfl

/-- A reference frame for the binary specialization of the affine
line-plane game. -/
abbrev BinaryLinePlaneFrame (r : ℕ) :=
  Grassmann.BilinearForms.AffineLinePlaneGame.Frame (K := F2) (V := Fin r → F2)

/-- Deterministic strategies for the binary affine line-plane game: a plane answer and a line
answer, each in the fixed quotient alphabet of the frame `F`. -/
abbrev BinaryLinePlaneStrategy {r : ℕ} (F : BinaryLinePlaneFrame r) :=
  Strategy
    (Grassmann.BilinearForms.AffineLinePlaneGame.Plane (K := F2) (V := Fin r → F2))
    (Grassmann.BilinearForms.AffineLinePlaneGame.Line (K := F2) (V := Fin r → F2))
    ((Fin r → F2) ⧸ F.plane.carrier)
    ((Fin r → F2) ⧸ F.line.carrier)

/-- A chosen representative in `V` of an element of the quotient `V / W`. -/
def quotientRepresentative {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (W : Submodule K V) (q : V ⧸ W) : V :=
  Classical.choose (Submodule.Quotient.mk_surjective W q)

@[simp]
theorem quotient_mk_representative {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (W : Submodule K V) (q : V ⧸ W) :
    Submodule.Quotient.mk (quotientRepresentative W q) = q :=
  Classical.choose_spec (Submodule.Quotient.mk_surjective W q)

/-- The base point of the line answer of `σ` in direction `h`: a representative in `F₂^r` of the
answer, translated from the fixed quotient alphabet back to the quotient by `span{h}`. -/
def decodedBinaryLineBase {r : ℕ} (F : BinaryLinePlaneFrame r)
    (σ : BinaryLinePlaneStrategy F) (h : NonzeroVector r) : Fin r → F2 :=
  quotientRepresentative (binaryDirectionLine h).carrier
    ((Grassmann.BilinearForms.AffineLinePlaneGame.quotientRelabel
      (binaryDirectionLine h) F.line).symm (σ.2 (binaryDirectionLine h)))

/-- The origin of the plane answer of `σ` for the plane `P`: a representative in `F₂^r` of the
answer, translated from the fixed quotient alphabet back to the quotient by the plane subspace. -/
def decodedBinaryPlaneOrigin {r : ℕ} (F : BinaryLinePlaneFrame r)
    (σ : BinaryLinePlaneStrategy F) (P : BinaryDirectionPlane r) : Fin r → F2 :=
  quotientRepresentative (binaryDirectionPlaneFlat P).carrier
    ((Grassmann.BilinearForms.AffineLinePlaneGame.quotientRelabel
      (binaryDirectionPlaneFlat P) F.plane).symm
        (σ.1 (binaryDirectionPlaneFlat P)))

/-- The decoded line base represents the line answer of `σ`. -/
theorem mk_decodedBinaryLineBase {r : ℕ} (F : BinaryLinePlaneFrame r)
    (σ : BinaryLinePlaneStrategy F) (h : NonzeroVector r) :
    Submodule.Quotient.mk (decodedBinaryLineBase F σ h) =
      (Grassmann.BilinearForms.AffineLinePlaneGame.quotientRelabel
        (binaryDirectionLine h) F.line).symm
          (σ.2 (binaryDirectionLine h)) := by
  exact quotient_mk_representative _ _

/-- The decoded plane origin represents the plane answer of `σ`. -/
theorem mk_decodedBinaryPlaneOrigin {r : ℕ} (F : BinaryLinePlaneFrame r)
    (σ : BinaryLinePlaneStrategy F) (P : BinaryDirectionPlane r) :
    Submodule.Quotient.mk (decodedBinaryPlaneOrigin F σ P) =
      (Grassmann.BilinearForms.AffineLinePlaneGame.quotientRelabel
        (binaryDirectionPlaneFlat P) F.plane).symm
          (σ.1 (binaryDirectionPlaneFlat P)) := by
  exact quotient_mk_representative _ _

/-- Membership in a selected binary affine pair is exactly membership in the
corresponding affine coset of its one-dimensional carrier. -/
theorem mem_selectedAffinePair_iff_sub_mem_binaryDirectionLine {r : ℕ}
    (base : NonzeroVector r → (Fin r → F2))
    (h : NonzeroVector r) (x : Fin r → F2) :
    x ∈ selectedAffinePair base h ↔
      x - base h ∈ (binaryDirectionLine h).carrier := by
  constructor
  · intro hx
    simp only [selectedAffinePair, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp
    · have hmem := Submodule.mem_span_singleton_self (R := F2) h.1
      rw [add_sub_cancel_left]
      exact hmem
  · intro hx
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
    rcases f2_eq_zero_or_one c with hzero | hone
    · rw [hzero, zero_smul] at hc
      have hxb : x = base h := sub_eq_zero.mp hc.symm
      simp [selectedAffinePair, hxb]
    · rw [hone, one_smul] at hc
      have hxb : x = base h + h.1 := calc
        x = base h + (x - base h) := by abel
        _ = base h + h.1 := by rw [← hc]
      simp [selectedAffinePair, hxb]

/-- A decoded selected line contains `x` exactly when the original line
prover answer agrees with the point strategy induced by `x`. -/
theorem mem_selectedAffinePair_iff_lineAnswer_eq_pointStrategy {r : ℕ}
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F)
    (h : NonzeroVector r) (x : Fin r → F2) :
    x ∈ selectedAffinePair (decodedBinaryLineBase F σ) h ↔
      σ.2 (binaryDirectionLine h) =
        (Grassmann.BilinearForms.AffineLinePlaneGame.pointStrategy F x).2
          (binaryDirectionLine h) := by
  rw [mem_selectedAffinePair_iff_sub_mem_binaryDirectionLine]
  let lineEquiv := Grassmann.BilinearForms.AffineLinePlaneGame.quotientRelabel
    (binaryDirectionLine h) F.line
  have hbase := mk_decodedBinaryLineBase F σ h
  change x - decodedBinaryLineBase F σ h ∈ (binaryDirectionLine h).carrier ↔
    σ.2 (binaryDirectionLine h) =
      lineEquiv (Submodule.Quotient.mk x)
  constructor
  · intro hmem
    have hquotient :
        (Submodule.Quotient.mk x :
            (Fin r → F2) ⧸ (binaryDirectionLine h).carrier) =
          Submodule.Quotient.mk (decodedBinaryLineBase F σ h) :=
      (Submodule.Quotient.eq _).mpr hmem
    apply lineEquiv.symm.injective
    rw [lineEquiv.symm_apply_apply]
    exact hbase.symm.trans hquotient.symm
  · intro hanswer
    have hlocal := congrArg lineEquiv.symm hanswer
    rw [lineEquiv.symm_apply_apply] at hlocal
    apply (Submodule.Quotient.eq _).mp
    exact hlocal.symm.trans hbase.symm

/-- Two translates of a binary direction plane agree exactly when their
origins differ by a vector in the represented plane carrier. -/
theorem binaryAffinePlanePoints_eq_iff_sub_mem_planeFlat {r : ℕ}
    (P : BinaryDirectionPlane r) (origin x : Fin r → F2) :
    binaryAffinePlanePoints P origin = binaryAffinePlanePoints P x ↔
      x - origin ∈ (binaryDirectionPlaneFlat P).carrier := by
  constructor
  · intro heq
    have hx : x ∈ binaryAffinePlanePoints P x := by
      simp [binaryAffinePlanePoints]
    rw [← heq] at hx
    exact (mem_binaryAffinePlanePoints_iff_sub_mem_planeFlat P origin x).mp hx
  · intro hmem
    have hx : x ∈ binaryAffinePlanePoints P origin :=
      (mem_binaryAffinePlanePoints_iff_sub_mem_planeFlat P origin x).mpr hmem
    exact (binaryAffinePlanePoints_eq_of_mem P origin x hx).symm

/-- A decoded affine plane equals the translate through `x` exactly when the
original plane prover answer agrees with the point strategy induced by `x`. -/
theorem binaryAffinePlanePoints_eq_iff_planeAnswer_eq_pointStrategy {r : ℕ}
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F)
    (P : BinaryDirectionPlane r) (x : Fin r → F2) :
    binaryAffinePlanePoints P (decodedBinaryPlaneOrigin F σ P) =
        binaryAffinePlanePoints P x ↔
      σ.1 (binaryDirectionPlaneFlat P) =
        (Grassmann.BilinearForms.AffineLinePlaneGame.pointStrategy F x).1
          (binaryDirectionPlaneFlat P) := by
  rw [binaryAffinePlanePoints_eq_iff_sub_mem_planeFlat]
  let planeEquiv := Grassmann.BilinearForms.AffineLinePlaneGame.quotientRelabel
    (binaryDirectionPlaneFlat P) F.plane
  have horigin := mk_decodedBinaryPlaneOrigin F σ P
  change x - decodedBinaryPlaneOrigin F σ P ∈
      (binaryDirectionPlaneFlat P).carrier ↔
    σ.1 (binaryDirectionPlaneFlat P) =
      planeEquiv (Submodule.Quotient.mk x)
  constructor
  · intro hmem
    have hquotient :
        (Submodule.Quotient.mk x :
            (Fin r → F2) ⧸ (binaryDirectionPlaneFlat P).carrier) =
          Submodule.Quotient.mk (decodedBinaryPlaneOrigin F σ P) :=
      (Submodule.Quotient.eq _).mpr hmem
    apply planeEquiv.symm.injective
    rw [planeEquiv.symm_apply_apply]
    exact horigin.symm.trans hquotient.symm
  · intro hanswer
    have hlocal := congrArg planeEquiv.symm hanswer
    rw [planeEquiv.symm_apply_apply] at hlocal
    apply (Submodule.Quotient.eq _).mp
    exact hlocal.symm.trans horigin.symm

/-- The strategy `σ` wins the game edge of the pair `(P, h)`. -/
def binaryStrategyAcceptsIncidence {r : ℕ} (F : BinaryLinePlaneFrame r)
    (σ : BinaryLinePlaneStrategy F) (P : BinaryDirectionPlane r)
    (h : NonzeroVector r) : Prop :=
  if hh : h ∈ P.1 then
    (Grassmann.BilinearForms.AffineLinePlaneGame.game F).wins
      (binaryDirectionIncidence P h hh)
      (σ.1 (binaryDirectionPlaneFlat P))
      (σ.2 (binaryDirectionLine h))
  else False

instance decidableBinaryStrategyAcceptsIncidence {r : ℕ}
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F)
    (P : BinaryDirectionPlane r) (h : NonzeroVector r) :
    Decidable (binaryStrategyAcceptsIncidence F σ P h) := by
  exact Classical.propDecidable _

theorem binaryStrategyAcceptsIncidence_of_mem {r : ℕ}
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F)
    (P : BinaryDirectionPlane r) (h : NonzeroVector r) (hh : h ∈ P.1) :
    binaryStrategyAcceptsIncidence F σ P h ↔
      (Grassmann.BilinearForms.AffineLinePlaneGame.game F).wins
        (binaryDirectionIncidence P h hh)
        (σ.1 (binaryDirectionPlaneFlat P))
        (σ.2 (binaryDirectionLine h)) := by
  unfold binaryStrategyAcceptsIncidence
  rw [dite_eq_left hh]

/-- The strategy `σ` wins a given incidence edge of the binary affine line-plane game. -/
def binaryGameStrategyWinsEdge {r : ℕ} (F : BinaryLinePlaneFrame r)
    (σ : BinaryLinePlaneStrategy F)
    (incidence : Grassmann.BilinearForms.AffineLinePlaneGame.Incidence
      (K := F2) (V := Fin r → F2)) : Prop :=
  (Grassmann.BilinearForms.AffineLinePlaneGame.game F).wins incidence
    (σ.1 incidence.1.2) (σ.2 incidence.1.1)

/-- The strategy `σ` wins the game edge of an incidence pair `(P, h)`. -/
def binaryGameStrategyWinsIndex {r : ℕ} (F : BinaryLinePlaneFrame r)
    (σ : BinaryLinePlaneStrategy F)
    (index : BinaryDirectionIncidenceIndex r) : Prop :=
  binaryGameStrategyWinsEdge F σ (binaryDirectionIncidenceEquiv index)

/-- Winning the game edge of an incidence pair is `binaryStrategyAcceptsIncidence`. -/
theorem binaryGameStrategyWinsIndex_iff {r : ℕ}
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F)
    (index : BinaryDirectionIncidenceIndex r) :
    binaryGameStrategyWinsIndex F σ index ↔
      binaryStrategyAcceptsIncidence F σ index.1.1 index.1.2 := by
  change (Grassmann.BilinearForms.AffineLinePlaneGame.game F).wins
      (binaryDirectionIncidence index.1.1 index.1.2 index.2)
      (σ.1 (binaryDirectionPlaneFlat index.1.1))
      (σ.2 (binaryDirectionLine index.1.2)) ↔
    binaryStrategyAcceptsIncidence F σ index.1.1 index.1.2
  exact (binaryStrategyAcceptsIncidence_of_mem
    F σ index.1.1 index.1.2 index.2).symm

/-- The strategy `σ` wins the game edge of `(P, h)` exactly when the decoded affine line in
direction `h` lies in the decoded four-point affine plane of `P`. -/
theorem binaryStrategyAcceptsIncidence_iff_affinePlaneAccepts {r : ℕ}
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F)
    (P : BinaryDirectionPlane r) (h : NonzeroVector r) (hh : h ∈ P.1) :
    binaryStrategyAcceptsIncidence F σ P h ↔
      binaryAffinePlaneAccepts
        (decodedBinaryLineBase F σ) (decodedBinaryPlaneOrigin F σ) P h := by
  rw [binaryStrategyAcceptsIncidence_of_mem F σ P h hh,
    binaryAffinePlaneAccepts_iff_base_mem _ _ P h hh,
    mem_binaryAffinePlanePoints_iff_sub_mem_planeFlat]
  let planeEquiv := Grassmann.BilinearForms.AffineLinePlaneGame.quotientRelabel
    (binaryDirectionPlaneFlat P) F.plane
  let lineEquiv := Grassmann.BilinearForms.AffineLinePlaneGame.quotientRelabel
    (binaryDirectionLine h) F.line
  let incidence := binaryDirectionIncidence P h hh
  have incidence_mk (y : Fin r → F2) :
      Grassmann.BilinearForms.AffineLinePlaneGame.incidenceQuotientMap incidence
          (Submodule.Quotient.mk y) =
        (Submodule.Quotient.mk y :
          (Fin r → F2) ⧸ (binaryDirectionPlaneFlat P).carrier) := by
    exact Grassmann.BilinearForms.AffineLinePlaneGame.incidenceQuotientMap_mk incidence y
  change σ.1 (binaryDirectionPlaneFlat P) =
      planeEquiv
        (Grassmann.BilinearForms.AffineLinePlaneGame.incidenceQuotientMap incidence
          (lineEquiv.symm (σ.2 (binaryDirectionLine h)))) ↔
    decodedBinaryLineBase F σ h - decodedBinaryPlaneOrigin F σ P ∈
      (binaryDirectionPlaneFlat P).carrier
  constructor
  · intro hwins
    have hlocal := (congrArg planeEquiv.symm hwins).trans
      (planeEquiv.symm_apply_apply
        (Grassmann.BilinearForms.AffineLinePlaneGame.incidenceQuotientMap incidence
          (lineEquiv.symm (σ.2 (binaryDirectionLine h)))))
    have hplane := mk_decodedBinaryPlaneOrigin F σ P
    have hline := mk_decodedBinaryLineBase F σ h
    change Submodule.Quotient.mk (decodedBinaryPlaneOrigin F σ P) =
      planeEquiv.symm (σ.1 (binaryDirectionPlaneFlat P)) at hplane
    change Submodule.Quotient.mk (decodedBinaryLineBase F σ h) =
      lineEquiv.symm (σ.2 (binaryDirectionLine h)) at hline
    rw [← hplane, ← hline] at hlocal
    have hlocal' := hlocal.trans
      (incidence_mk (decodedBinaryLineBase F σ h))
    have hquotient := (Submodule.Quotient.eq _).mp hlocal'.symm
    exact hquotient
  · intro hmem
    have hquotient :
        (Submodule.Quotient.mk (decodedBinaryPlaneOrigin F σ P) :
            (Fin r → F2) ⧸ (binaryDirectionPlaneFlat P).carrier) =
          Submodule.Quotient.mk (decodedBinaryLineBase F σ h) := by
      apply (Submodule.Quotient.eq _).mpr
      have hneg := Submodule.neg_mem (binaryDirectionPlaneFlat P).carrier hmem
      convert hneg using 1
      abel
    apply planeEquiv.symm.injective
    have hplane := mk_decodedBinaryPlaneOrigin F σ P
    have hline := mk_decodedBinaryLineBase F σ h
    change Submodule.Quotient.mk (decodedBinaryPlaneOrigin F σ P) =
      planeEquiv.symm (σ.1 (binaryDirectionPlaneFlat P)) at hplane
    change Submodule.Quotient.mk (decodedBinaryLineBase F σ h) =
      lineEquiv.symm (σ.2 (binaryDirectionLine h)) at hline
    let mappedLine :
        (Fin r → F2) ⧸ (binaryDirectionPlaneFlat P).carrier :=
      Grassmann.BilinearForms.AffineLinePlaneGame.incidenceQuotientMap incidence
        (lineEquiv.symm (σ.2 (binaryDirectionLine h)))
    have hinc :
        (Submodule.Quotient.mk (decodedBinaryLineBase F σ h) :
            (Fin r → F2) ⧸ (binaryDirectionPlaneFlat P).carrier) =
          mappedLine :=
      (incidence_mk (decodedBinaryLineBase F σ h)).symm.trans
        (congrArg
          (Grassmann.BilinearForms.AffineLinePlaneGame.incidenceQuotientMap incidence) hline)
    have hround : planeEquiv.symm (planeEquiv mappedLine) = mappedLine :=
      planeEquiv.symm_apply_apply mappedLine
    calc
      planeEquiv.symm (σ.1 (binaryDirectionPlaneFlat P)) =
          (Submodule.Quotient.mk (decodedBinaryPlaneOrigin F σ P) :
            (Fin r → F2) ⧸ (binaryDirectionPlaneFlat P).carrier) := hplane.symm
      _ = (Submodule.Quotient.mk (decodedBinaryLineBase F σ h) :
            (Fin r → F2) ⧸ (binaryDirectionPlaneFlat P).carrier) := hquotient
      _ = mappedLine := hinc
      _ = planeEquiv.symm (planeEquiv mappedLine) := hround.symm

/-- The incidences lost by `σ` are exactly the failures of the decoded affine data to satisfy
line-in-plane containment. -/
theorem binaryStrategyIncidenceFailures_eq_affinePlaneFailures {r : ℕ}
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F) :
    threePointIncidenceFailures
        (fun P : BinaryDirectionPlane r => P.1)
        (binaryStrategyAcceptsIncidence F σ) =
      threePointIncidenceFailures
        (fun P : BinaryDirectionPlane r => P.1)
        (binaryAffinePlaneAccepts
          (decodedBinaryLineBase F σ) (decodedBinaryPlaneOrigin F σ)) := by
  classical
  apply Finset.ext
  intro incidence
  unfold threePointIncidenceFailures
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hall, hmember, hrejection⟩
    refine ⟨hall, hmember, ?_⟩
    exact mt (binaryStrategyAcceptsIncidence_iff_affinePlaneAccepts
      F σ incidence.1 incidence.2 hmember).mpr hrejection
  · rintro ⟨hall, hmember, hrejection⟩
    refine ⟨hall, hmember, ?_⟩
    exact mt (binaryStrategyAcceptsIncidence_iff_affinePlaneAccepts
      F σ incidence.1 incidence.2 hmember).mp hrejection

/-- The incidence pairs `(P, h)` whose game edge `σ` loses. -/
def binaryStrategyRejectedIndices {r : ℕ}
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F) :
    Finset (BinaryDirectionIncidenceIndex r) :=
  Finset.univ.filter fun index =>
    ¬binaryStrategyAcceptsIncidence F σ index.1.1 index.1.2

/-- The incidence edges of the game lost by `σ`. -/
def binaryGameStrategyRejectedEdges {r : ℕ}
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F) :
    Finset (Grassmann.BilinearForms.AffineLinePlaneGame.Incidence
      (K := F2) (V := Fin r → F2)) := by
  classical
  exact Finset.univ.filter fun incidence => ¬binaryGameStrategyWinsEdge F σ incidence

/-- The equivalence between incidence pairs and game edges restricts to the lost ones. -/
def binaryStrategyRejectedIndicesEquivEdges {r : ℕ}
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F) :
    ↥(binaryStrategyRejectedIndices F σ) ≃
      ↥(binaryGameStrategyRejectedEdges F σ) :=
  binaryDirectionIncidenceEquiv.subtypeEquiv fun index => by
    simp only [binaryStrategyRejectedIndices, binaryGameStrategyRejectedEdges,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact not_congr (binaryGameStrategyWinsIndex_iff F σ index).symm

/-- The number of lost game edges equals the number of lost incidence pairs. -/
theorem card_binaryGameStrategyRejectedEdges {r : ℕ}
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F) :
    (binaryGameStrategyRejectedEdges F σ).card =
      (binaryStrategyRejectedIndices F σ).card := by
  calc
    (binaryGameStrategyRejectedEdges F σ).card =
        Fintype.card ↥(binaryGameStrategyRejectedEdges F σ) :=
      (Fintype.card_coe _).symm
    _ = Fintype.card ↥(binaryStrategyRejectedIndices F σ) :=
      Fintype.card_congr (binaryStrategyRejectedIndicesEquivEdges F σ).symm
    _ = (binaryStrategyRejectedIndices F σ).card :=
      Fintype.card_coe _

/-- The probability that `σ` loses a uniformly random incidence edge of the game. -/
noncomputable def binaryGameStrategyLossProbability {r : ℕ}
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F) : ℝ := by
  classical
  letI : Nonempty (Grassmann.BilinearForms.AffineLinePlaneGame.Incidence
      (K := F2) (V := Fin r → F2)) :=
    ⟨⟨(F.line, F.plane), F.line_le_plane⟩⟩
  exact (FDist.uniform (Grassmann.BilinearForms.AffineLinePlaneGame.Incidence
    (K := F2) (V := Fin r → F2))).prob fun incidence =>
      ¬binaryGameStrategyWinsEdge F σ incidence

/-- The loss probability is the fraction of incidence edges lost by `σ`. -/
theorem binaryGameStrategyLossProbability_eq_card {r : ℕ}
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F) :
    binaryGameStrategyLossProbability F σ =
      ((binaryGameStrategyRejectedEdges F σ).card : ℝ) /
        Fintype.card (Grassmann.BilinearForms.AffineLinePlaneGame.Incidence
          (K := F2) (V := Fin r → F2)) := by
  classical
  unfold binaryGameStrategyLossProbability
  rw [FDist.prob_eq_sum_filter]
  simp [binaryGameStrategyRejectedEdges, div_eq_mul_inv]

/-- The loss probability is one minus the winning probability of `σ` in the game. -/
theorem binaryGameStrategyLossProbability_eq_one_sub_winProb {r : ℕ}
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F) :
    binaryGameStrategyLossProbability F σ =
      1 - (Grassmann.BilinearForms.AffineLinePlaneGame.game F).winProb σ := by
  classical
  unfold binaryGameStrategyLossProbability binaryGameStrategyWinsEdge
    EdgeProjectionGame.winProb EdgeProjectionGame.wins
    Grassmann.BilinearForms.AffineLinePlaneGame.game
  rw [FDist.prob_not_eq_one_sub_prob]

/-- The pairs `(P, h)` with `h ∈ P` at which `σ` loses, as a finset of the product type. -/
def binaryStrategyIncidenceFailureFinset {r : ℕ}
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F) :
    Finset (BinaryDirectionPlane r × NonzeroVector r) :=
  threePointIncidenceFailures
    (fun P : BinaryDirectionPlane r => P.1)
    (binaryStrategyAcceptsIncidence F σ)

/-- A lost incidence pair, viewed as an element of `binaryStrategyIncidenceFailureFinset`. -/
def binaryRejectedIndexToFailure {r : ℕ}
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F)
    (index : ↥(binaryStrategyRejectedIndices F σ)) :
    ↥(binaryStrategyIncidenceFailureFinset F σ) := by
  classical
  refine ⟨index.1.1, ?_⟩
  have hrejected := (Finset.mem_filter.mp index.2).2
  unfold binaryStrategyIncidenceFailureFinset threePointIncidenceFailures
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_product.mpr
    ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
    index.1.2, hrejected⟩

/-- An element of `binaryStrategyIncidenceFailureFinset`, viewed as a lost incidence pair. -/
def binaryFailureToRejectedIndex {r : ℕ}
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F)
    (failure : ↥(binaryStrategyIncidenceFailureFinset F σ)) :
    ↥(binaryStrategyRejectedIndices F σ) := by
  classical
  have hfailure := Finset.mem_filter.mp failure.2
  refine ⟨⟨failure.1, hfailure.2.1⟩, ?_⟩
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, hfailure.2.2⟩

/-- The lost incidence pairs are equivalent to `binaryStrategyIncidenceFailureFinset`. -/
def binaryStrategyRejectedIndicesEquivFailures {r : ℕ}
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F) :
    ↥(binaryStrategyRejectedIndices F σ) ≃
      ↥(binaryStrategyIncidenceFailureFinset F σ) where
  toFun := binaryRejectedIndexToFailure F σ
  invFun := binaryFailureToRejectedIndex F σ
  left_inv _ := rfl
  right_inv _ := rfl

/-- The number of lost incidence pairs is the three-point failure count. -/
theorem card_binaryStrategyRejectedIndices {r : ℕ}
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F) :
    (binaryStrategyRejectedIndices F σ).card =
      (binaryStrategyIncidenceFailureFinset F σ).card := by
  calc
    (binaryStrategyRejectedIndices F σ).card =
        Fintype.card ↥(binaryStrategyRejectedIndices F σ) :=
      (Fintype.card_coe _).symm
    _ = Fintype.card ↥(binaryStrategyIncidenceFailureFinset F σ) :=
      Fintype.card_congr (binaryStrategyRejectedIndicesEquivFailures F σ)
    _ = (binaryStrategyIncidenceFailureFinset F σ).card :=
      Fintype.card_coe _

/-- The three-point incidence rejection rate of `σ`: the fraction of incidence pairs `(P, h)`
whose game edge `σ` loses. -/
def binaryStrategyIncidenceRejection {r : ℕ}
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F) : ℝ :=
  threePointIncidenceRejection
    (fun P : BinaryDirectionPlane r => P.1)
    (binaryStrategyAcceptsIncidence F σ)

/-- The three-point rejection rate of `σ` is its loss probability on uniformly random game edges.
-/
theorem binaryStrategyIncidenceRejection_eq_lossProbability {r : ℕ}
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F) :
    binaryStrategyIncidenceRejection F σ =
      binaryGameStrategyLossProbability F σ := by
  rw [binaryGameStrategyLossProbability_eq_card]
  unfold binaryStrategyIncidenceRejection threePointIncidenceRejection
  change ((binaryStrategyIncidenceFailureFinset F σ).card : ℝ) /
      (3 * Fintype.card (BinaryDirectionPlane r) : ℕ) =
    ((binaryGameStrategyRejectedEdges F σ).card : ℝ) /
      Fintype.card (Grassmann.BilinearForms.AffineLinePlaneGame.Incidence
        (K := F2) (V := Fin r → F2))
  rw [← card_binaryStrategyRejectedIndices,
    card_binaryGameStrategyRejectedEdges, card_binary_gameIncidence]

/-- The three-point incidence rejection rate of `σ` is one minus its winning probability in the
affine line-plane game. -/
theorem binaryStrategyIncidenceRejection_eq_one_sub_winProb {r : ℕ}
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F) :
    binaryStrategyIncidenceRejection F σ =
      1 - (Grassmann.BilinearForms.AffineLinePlaneGame.game F).winProb σ := by
  rw [binaryStrategyIncidenceRejection_eq_lossProbability,
    binaryGameStrategyLossProbability_eq_one_sub_winProb]

/-- The directions whose decoded selected line does not contain `x`. -/
def binarySelectedLineDisagreements {r : ℕ}
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F)
    (x : Fin r → F2) : Finset (NonzeroVector r) := by
  classical
  exact Finset.univ.filter fun h =>
    x ∉ selectedAffinePair (decodedBinaryLineBase F σ) h

/-- Full line questions on which a strategy disagrees with the point strategy
induced by `x`. -/
def binaryLineStrategyDisagreements {r : ℕ}
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F)
    (x : Fin r → F2) :
    Finset (Grassmann.BilinearForms.AffineLinePlaneGame.Line
      (K := F2) (V := Fin r → F2)) := by
  classical
  exact Finset.univ.filter fun line =>
    σ.2 line ≠ (Grassmann.BilinearForms.AffineLinePlaneGame.pointStrategy F x).2 line

/-- Full plane questions on which a strategy disagrees with the point strategy
induced by `x`. -/
def binaryPlaneStrategyDisagreements {r : ℕ}
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F)
    (x : Fin r → F2) :
    Finset (Grassmann.BilinearForms.AffineLinePlaneGame.Plane
      (K := F2) (V := Fin r → F2)) := by
  classical
  exact Finset.univ.filter fun plane =>
    σ.1 plane ≠ (Grassmann.BilinearForms.AffineLinePlaneGame.pointStrategy F x).1 plane

/-- The directions whose decoded line misses `x` correspond to the line questions on which `σ`
disagrees with the point strategy of `x`. -/
def binarySelectedLineDisagreementsEquivStrategyDisagreements {r : ℕ}
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F)
    (x : Fin r → F2) :
    ↥(binarySelectedLineDisagreements F σ x) ≃
      ↥(binaryLineStrategyDisagreements F σ x) :=
  binaryDirectionLineEquiv.subtypeEquiv fun h => by
    simp only [binarySelectedLineDisagreements,
      binaryLineStrategyDisagreements, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact not_congr (mem_selectedAffinePair_iff_lineAnswer_eq_pointStrategy
      F σ h x)

/-- The planes whose decoded affine plane does not pass through `x` correspond to the plane
questions on which `σ` disagrees with the point strategy of `x`. -/
def binaryAffinePlaneDisagreementsEquivStrategyDisagreements {r : ℕ}
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F)
    (x : Fin r → F2) :
    ↥(binaryAffinePlaneDisagreements (decodedBinaryPlaneOrigin F σ) x) ≃
      ↥(binaryPlaneStrategyDisagreements F σ x) :=
  binaryDirectionPlaneEquiv.subtypeEquiv fun P => by
    simp only [binaryAffinePlaneDisagreements,
      binaryPlaneStrategyDisagreements, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact not_congr
      (binaryAffinePlanePoints_eq_iff_planeAnswer_eq_pointStrategy F σ P x)

/-- The number of line questions on which `σ` disagrees with the point strategy of `x` is the
number of decoded lines missing `x`. -/
theorem card_binaryLineStrategyDisagreements {r : ℕ}
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F)
    (x : Fin r → F2) :
    (binaryLineStrategyDisagreements F σ x).card =
      (binarySelectedLineDisagreements F σ x).card := by
  calc
    (binaryLineStrategyDisagreements F σ x).card =
        Fintype.card ↥(binaryLineStrategyDisagreements F σ x) :=
      (Fintype.card_coe _).symm
    _ = Fintype.card ↥(binarySelectedLineDisagreements F σ x) :=
      Fintype.card_congr
        (binarySelectedLineDisagreementsEquivStrategyDisagreements F σ x).symm
    _ = (binarySelectedLineDisagreements F σ x).card :=
      Fintype.card_coe _

/-- The number of plane questions on which `σ` disagrees with the point strategy of `x` is the
number of decoded planes not passing through `x`. -/
theorem card_binaryPlaneStrategyDisagreements {r : ℕ}
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F)
    (x : Fin r → F2) :
    (binaryPlaneStrategyDisagreements F σ x).card =
      (binaryAffinePlaneDisagreements (decodedBinaryPlaneOrigin F σ) x).card := by
  calc
    (binaryPlaneStrategyDisagreements F σ x).card =
        Fintype.card ↥(binaryPlaneStrategyDisagreements F σ x) :=
      (Fintype.card_coe _).symm
    _ = Fintype.card
        ↥(binaryAffinePlaneDisagreements (decodedBinaryPlaneOrigin F σ) x) :=
      Fintype.card_congr
        (binaryAffinePlaneDisagreementsEquivStrategyDisagreements F σ x).symm
    _ = (binaryAffinePlaneDisagreements
          (decodedBinaryPlaneOrigin F σ) x).card :=
      Fintype.card_coe _

/-- The game rejection rate of `σ` equals the three-point rejection rate of its decoded affine
data. -/
theorem binaryStrategyIncidenceRejection_eq_affinePlaneRejection {r : ℕ}
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F) :
    binaryStrategyIncidenceRejection F σ =
      threePointIncidenceRejection
        (fun P : BinaryDirectionPlane r => P.1)
        (binaryAffinePlaneAccepts
          (decodedBinaryLineBase F σ) (decodedBinaryPlaneOrigin F σ)) := by
  unfold binaryStrategyIncidenceRejection threePointIncidenceRejection
  rw [binaryStrategyIncidenceFailures_eq_affinePlaneFailures]

/-- For `r ≥ 3`, if the incidence rejection rate `δ` of `σ` is at most `1/8`, there is a point `x`
such that the decoded lines miss `x` for at most a fraction `5δ` of the directions and the decoded
planes miss `x` for at most a fraction `6δ` of the direction planes. -/
theorem exists_point_of_binaryGameStrategy_rejection_le_one_eighth
    {r : ℕ} (hr : 3 ≤ r) (fallback : BinaryDirectionPlane r)
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F)
    (hrejection : binaryStrategyIncidenceRejection F σ ≤ 1 / 8) :
    ∃ x,
      (((Finset.univ : Finset (NonzeroVector r)).filter fun h =>
          x ∉ selectedAffinePair (decodedBinaryLineBase F σ) h).card : ℝ) /
          Fintype.card (NonzeroVector r) ≤
        5 * binaryStrategyIncidenceRejection F σ ∧
      ((binaryAffinePlaneDisagreements (decodedBinaryPlaneOrigin F σ) x).card : ℝ) /
          Fintype.card (BinaryDirectionPlane r) ≤
        6 * binaryStrategyIncidenceRejection F σ := by
  have hrejectionSemantic :
      threePointIncidenceRejection
        (fun P : BinaryDirectionPlane r => P.1)
        (binaryAffinePlaneAccepts
          (decodedBinaryLineBase F σ) (decodedBinaryPlaneOrigin F σ)) ≤ 1 / 8 := by
    rw [← binaryStrategyIncidenceRejection_eq_affinePlaneRejection]
    exact hrejection
  obtain ⟨x, hline, hplane⟩ :=
    exists_point_binaryAffinePlane_disagreementFraction_le_six_mul_rejection
      hr fallback (decodedBinaryLineBase F σ) (decodedBinaryPlaneOrigin F σ)
      hrejectionSemantic
  refine ⟨x, ?_, ?_⟩
  · rw [binaryStrategyIncidenceRejection_eq_affinePlaneRejection]
    exact hline
  · rw [binaryStrategyIncidenceRejection_eq_affinePlaneRejection]
    exact hplane

/-- For `r ≥ 3`, a strategy winning the uniformly sampled affine line-plane game with probability
at least `7/8` has a point `x` such that the decoded lines miss `x` for a fraction at most
`5 · loss` of the directions and the decoded planes miss `x` for a fraction at most `6 · loss` of
the direction planes, where `loss = 1 - winProb`. -/
theorem exists_point_of_binaryGame_winProb_ge_seven_eighth
    {r : ℕ} (hr : 3 ≤ r) (fallback : BinaryDirectionPlane r)
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F)
    (hwin : 7 / 8 ≤ (Grassmann.BilinearForms.AffineLinePlaneGame.game F).winProb σ) :
    ∃ x,
      (((Finset.univ : Finset (NonzeroVector r)).filter fun h =>
          x ∉ selectedAffinePair (decodedBinaryLineBase F σ) h).card : ℝ) /
          Fintype.card (NonzeroVector r) ≤
        5 * (1 - (Grassmann.BilinearForms.AffineLinePlaneGame.game F).winProb σ) ∧
      ((binaryAffinePlaneDisagreements (decodedBinaryPlaneOrigin F σ) x).card : ℝ) /
          Fintype.card (BinaryDirectionPlane r) ≤
        6 * (1 - (Grassmann.BilinearForms.AffineLinePlaneGame.game F).winProb σ) := by
  have hcomplement :
      1 - (Grassmann.BilinearForms.AffineLinePlaneGame.game F).winProb σ ≤ 1 / 8 := by
    linarith
  have hrejection : binaryStrategyIncidenceRejection F σ ≤ 1 / 8 := by
    rw [binaryStrategyIncidenceRejection_eq_one_sub_winProb]
    exact hcomplement
  obtain ⟨x, hline, hplane⟩ :=
    exists_point_of_binaryGameStrategy_rejection_le_one_eighth
      hr fallback F σ hrejection
  refine ⟨x, ?_, ?_⟩
  · rw [← binaryStrategyIncidenceRejection_eq_one_sub_winProb]
    exact hline
  · rw [← binaryStrategyIncidenceRejection_eq_one_sub_winProb]
    exact hplane

/-- **Stability of the binary line-plane game.**  For `r ≥ 3`, every strategy with winning
probability at least `7/8` agrees with the point strategy of one vector `x` except on a fraction
at most `5 · loss` of the line questions and at most `6 · loss` of the plane questions, where
`loss = 1 - winProb`. -/
theorem exists_pointStrategy_close_of_binaryGame_winProb_ge_seven_eighth
    {r : ℕ} (hr : 3 ≤ r) (fallback : BinaryDirectionPlane r)
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F)
    (hwin : 7 / 8 ≤ (Grassmann.BilinearForms.AffineLinePlaneGame.game F).winProb σ) :
    ∃ x,
      ((binaryLineStrategyDisagreements F σ x).card : ℝ) /
          Fintype.card (Grassmann.BilinearForms.AffineLinePlaneGame.Line
            (K := F2) (V := Fin r → F2)) ≤
        5 * (1 - (Grassmann.BilinearForms.AffineLinePlaneGame.game F).winProb σ) ∧
      ((binaryPlaneStrategyDisagreements F σ x).card : ℝ) /
          Fintype.card (Grassmann.BilinearForms.AffineLinePlaneGame.Plane
            (K := F2) (V := Fin r → F2)) ≤
        6 * (1 - (Grassmann.BilinearForms.AffineLinePlaneGame.game F).winProb σ) := by
  obtain ⟨x, hline, hplane⟩ :=
    exists_point_of_binaryGame_winProb_ge_seven_eighth hr fallback F σ hwin
  refine ⟨x, ?_, ?_⟩
  · rw [card_binaryLineStrategyDisagreements,
      ← Fintype.card_congr binaryDirectionLineEquiv]
    exact hline
  · rw [card_binaryPlaneStrategyDisagreements,
      ← Fintype.card_congr binaryDirectionPlaneEquiv]
    exact hplane

/-- **Rigidity of perfect strategies.**  For `r ≥ 3`, a strategy that wins the binary line-plane
game with probability one is the point strategy of one vector `x`. -/
theorem exists_eq_pointStrategy_of_binaryGame_winProb_eq_one
    {r : ℕ} (hr : 3 ≤ r) (fallback : BinaryDirectionPlane r)
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F)
    (hwin : (Grassmann.BilinearForms.AffineLinePlaneGame.game F).winProb σ = 1) :
    ∃ x, σ = Grassmann.BilinearForms.AffineLinePlaneGame.pointStrategy F x := by
  let : Nonempty (Grassmann.BilinearForms.AffineLinePlaneGame.Line
      (K := F2) (V := Fin r → F2)) := ⟨F.line⟩
  let : Nonempty (Grassmann.BilinearForms.AffineLinePlaneGame.Plane
      (K := F2) (V := Fin r → F2)) := ⟨F.plane⟩
  have hseven :
      7 / 8 ≤ (Grassmann.BilinearForms.AffineLinePlaneGame.game F).winProb σ := by
    rw [hwin]
    norm_num
  obtain ⟨x, hline, hplane⟩ :=
    exists_pointStrategy_close_of_binaryGame_winProb_ge_seven_eighth
      hr fallback F σ hseven
  have hlineLe :
      ((binaryLineStrategyDisagreements F σ x).card : ℝ) /
          Fintype.card (Grassmann.BilinearForms.AffineLinePlaneGame.Line
            (K := F2) (V := Fin r → F2)) ≤ 0 := by
    simpa [hwin] using hline
  have hplaneLe :
      ((binaryPlaneStrategyDisagreements F σ x).card : ℝ) /
          Fintype.card (Grassmann.BilinearForms.AffineLinePlaneGame.Plane
            (K := F2) (V := Fin r → F2)) ≤ 0 := by
    simpa [hwin] using hplane
  have hlineDen :
      0 < (Fintype.card (Grassmann.BilinearForms.AffineLinePlaneGame.Line
        (K := F2) (V := Fin r → F2)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hplaneDen :
      0 < (Fintype.card (Grassmann.BilinearForms.AffineLinePlaneGame.Plane
        (K := F2) (V := Fin r → F2)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hlineCardReal :
      ((binaryLineStrategyDisagreements F σ x).card : ℝ) = 0 := by
    have hdiv :
        ((binaryLineStrategyDisagreements F σ x).card : ℝ) /
            Fintype.card (Grassmann.BilinearForms.AffineLinePlaneGame.Line
              (K := F2) (V := Fin r → F2)) = 0 := by
      apply le_antisymm hlineLe
      exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hlineDen)
    exact (div_eq_zero_iff).mp hdiv |>.resolve_right (ne_of_gt hlineDen)
  have hplaneCardReal :
      ((binaryPlaneStrategyDisagreements F σ x).card : ℝ) = 0 := by
    have hdiv :
        ((binaryPlaneStrategyDisagreements F σ x).card : ℝ) /
            Fintype.card (Grassmann.BilinearForms.AffineLinePlaneGame.Plane
              (K := F2) (V := Fin r → F2)) = 0 := by
      apply le_antisymm hplaneLe
      exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hplaneDen)
    exact (div_eq_zero_iff).mp hdiv |>.resolve_right (ne_of_gt hplaneDen)
  have hlineCard : (binaryLineStrategyDisagreements F σ x).card = 0 := by
    exact_mod_cast hlineCardReal
  have hplaneCard : (binaryPlaneStrategyDisagreements F σ x).card = 0 := by
    exact_mod_cast hplaneCardReal
  have hlineEmpty : binaryLineStrategyDisagreements F σ x = ∅ :=
    Finset.card_eq_zero.mp hlineCard
  have hplaneEmpty : binaryPlaneStrategyDisagreements F σ x = ∅ :=
    Finset.card_eq_zero.mp hplaneCard
  refine ⟨x, ?_⟩
  apply Prod.ext
  · funext plane
    have hnot : plane ∉ binaryPlaneStrategyDisagreements F σ x := by
      rw [hplaneEmpty]
      simp
    simpa [binaryPlaneStrategyDisagreements] using hnot
  · funext line
    have hnot : line ∉ binaryLineStrategyDisagreements F σ x := by
      rw [hlineEmpty]
      simp
    simpa [binaryLineStrategyDisagreements] using hnot

end

end
end Grassmann.BilinearForms
