import Grassmann.BilinearForms.Games.DirectionPlaneDesign

/-!
# Decoding the binary affine line-plane test

A binary direction plane has three nonzero directions; translating zero and those three
directions by an origin gives a four-point affine plane of `F₂^r`.  In the line-plane test, each
nonzero direction `h` has a selected affine line `{b h, b h + h}` and each direction plane has a
selected affine plane, and an incidence `(P, h)` with `h ∈ P` accepts when the line lies in the
plane.

Two selected lines in directions of one accepting plane must meet
(`binaryAffinePlaneAccepts_pairwise_not_disjoint`).  With the agreement theorems for affine pair
families this gives, for `r ≥ 3`:

* perfect decoding: if every incidence accepts, one point `x` determines every line and every
  plane (`binaryAffinePlane_perfect_decoding`);
* robust decoding: if the incidence rejection probability `δ` is at most `1/8`, one point lies on
  all but a `5δ` fraction of the lines and agrees with all but a `6δ` fraction of the planes
  (`exists_point_binaryAffinePlane_disagreementFraction_le_six_mul_rejection`).
-/

namespace Grassmann.BilinearForms
section

noncomputable section

/-- The four points in the translate of a binary direction plane. -/
def binaryAffinePlanePoints {r : ℕ} (P : BinaryDirectionPlane r)
    (origin : Fin r → F2) : Finset (Fin r → F2) :=
  insert origin (P.1.image fun h => origin + h.1)

/-- Translating a binary direction plane produces exactly four points. -/
theorem card_binaryAffinePlanePoints {r : ℕ} (P : BinaryDirectionPlane r)
    (origin : Fin r → F2) :
    (binaryAffinePlanePoints P origin).card = 4 := by
  classical
  have horigin : origin ∉ P.1.image (fun h => origin + h.1) := by
    intro hmem
    obtain ⟨h, _hh, heq⟩ := Finset.mem_image.mp hmem
    apply h.2
    apply add_left_cancel (a := origin)
    simpa using heq.symm
  have hinjective : Set.InjOn (fun h : NonzeroVector r => origin + h.1) P.1 := by
    intro h _hh k _hk heq
    apply Subtype.ext
    exact add_left_cancel heq
  rw [binaryAffinePlanePoints, Finset.card_insert_of_notMem horigin,
    Finset.card_image_iff.mpr hinjective, card_binaryDirectionPlane]

/-- Any point of a binary affine plane may be used as its origin. -/
theorem binaryAffinePlanePoints_eq_of_mem {r : ℕ}
    (P : BinaryDirectionPlane r) (origin x : Fin r → F2)
    (hx : x ∈ binaryAffinePlanePoints P origin) :
    binaryAffinePlanePoints P x = binaryAffinePlanePoints P origin := by
  classical
  rcases P.2 with ⟨h, k, hne, hP⟩
  unfold binaryAffinePlanePoints at hx ⊢
  rw [hP] at hx ⊢
  simp [sumDirection] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    ext y <;>
    simp [sumDirection, f2Vector_add_self, f2Vector_add_add_left,
      add_comm, add_left_comm, or_comm, or_left_comm, or_assoc]

/-- Two affine lines in distinct directions of one binary affine plane meet.
The hypotheses name only their base points; the second endpoint is determined
by the direction. -/
theorem selectedAffinePair_not_disjoint_of_bases_mem_directionPlane
    {r : ℕ} (h k : NonzeroVector r) (hne : h ≠ k)
    (origin baseH baseK : Fin r → F2)
    (hbaseH : baseH ∈ binaryAffinePlanePoints (directionPlane h k hne) origin)
    (hbaseK : baseK ∈ binaryAffinePlanePoints (directionPlane h k hne) origin) :
    ¬Disjoint (selectedAffinePair (fun _ => baseH) h)
      (selectedAffinePair (fun _ => baseK) k) := by
  classical
  simp [binaryAffinePlanePoints, directionPlane] at hbaseH hbaseK
  rcases hbaseH with rfl | rfl | rfl | rfl <;>
    rcases hbaseK with rfl | rfl | rfl | rfl <;>
    simp [selectedAffinePair, sumDirection, f2Vector_add_self,
      f2Vector_add_add_left, add_comm, add_left_comm]

/-- A plane answer accepts a selected line when both endpoints lie in its
four-point affine plane. -/
def binaryAffinePlaneAccepts {r : ℕ}
    (base : NonzeroVector r → (Fin r → F2))
    (planeOrigin : BinaryDirectionPlane r → (Fin r → F2))
    (P : BinaryDirectionPlane r) (h : NonzeroVector r) : Prop :=
  selectedAffinePair base h ⊆ binaryAffinePlanePoints P (planeOrigin P)

instance decidableBinaryAffinePlaneAccepts {r : ℕ}
    (base : NonzeroVector r → (Fin r → F2))
    (planeOrigin : BinaryDirectionPlane r → (Fin r → F2))
    (P : BinaryDirectionPlane r) (h : NonzeroVector r) :
    Decidable (binaryAffinePlaneAccepts base planeOrigin P h) := by
  unfold binaryAffinePlaneAccepts
  infer_instance

/-- If one plane answer accepts the selected lines in two directions `h, k` of its plane, those
two lines intersect. -/
theorem binaryAffinePlaneAccepts_pairwise_not_disjoint
    {r : ℕ} (base : NonzeroVector r → (Fin r → F2))
    (planeOrigin : BinaryDirectionPlane r → (Fin r → F2))
    (P : BinaryDirectionPlane r) (h : NonzeroVector r) (hh : h ∈ P.1)
    (k : NonzeroVector r) (hk : k ∈ P.1)
    (haccept : binaryAffinePlaneAccepts base planeOrigin P h)
    (kaccept : binaryAffinePlaneAccepts base planeOrigin P k) :
    ¬Disjoint (selectedAffinePair base h) (selectedAffinePair base k) := by
  classical
  by_cases hne : h ≠ k
  · have hbaseH : base h ∈ binaryAffinePlanePoints P (planeOrigin P) :=
      haccept (by simp [selectedAffinePair])
    have hbaseK : base k ∈ binaryAffinePlanePoints P (planeOrigin P) :=
      kaccept (by simp [selectedAffinePair])
    have hplane : directionPlane h k hne = P :=
      directionPlane_eq_of_mem P hh hk hne
    rw [← hplane] at hbaseH hbaseK
    exact selectedAffinePair_not_disjoint_of_bases_mem_directionPlane
      h k hne (planeOrigin (directionPlane h k hne))
      (base h) (base k) hbaseH hbaseK
  · have heq : h = k := not_ne_iff.mp hne
    rw [heq]
    simp [selectedAffinePair]

/-- **Perfect binary affine line-plane rigidity.**  If every incidence is
accepted, one ambient point determines every selected line and every plane
answer exactly. -/
theorem binaryAffinePlane_perfect_decoding
    {r : ℕ} (hr : 3 ≤ r)
    (base : NonzeroVector r → (Fin r → F2))
    (planeOrigin : BinaryDirectionPlane r → (Fin r → F2))
    (hperfect : ∀ P h, h ∈ P.1 →
      binaryAffinePlaneAccepts base planeOrigin P h) :
    ∃ x,
      (∀ h, selectedAffinePair base h = {x, x + h.1}) ∧
      ∀ P, binaryAffinePlanePoints P (planeOrigin P) =
        binaryAffinePlanePoints P x := by
  have hintersect : ∀ h k, h ≠ k →
      ∃ x, x ∈ selectedAffinePair base h ∧ x ∈ selectedAffinePair base k := by
    intro h k hne
    let P := directionPlane h k hne
    have hmembers := generators_mem_directionPlane h k hne
    have hnotDisjoint := binaryAffinePlaneAccepts_pairwise_not_disjoint
      base planeOrigin P h hmembers.1 k hmembers.2
      (hperfect P h hmembers.1) (hperfect P k hmembers.2)
    exact Finset.not_disjoint_iff.mp hnotDisjoint
  obtain ⟨x, hlines⟩ :=
    selectedAffinePair_eq_pointStrategy_of_pairwise_intersecting
      hr base hintersect
  refine ⟨x, hlines, ?_⟩
  intro P
  have hnonempty : P.1.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hcard := card_binaryDirectionPlane P
    rw [hempty] at hcard
    simp at hcard
  obtain ⟨h, hh⟩ := hnonempty
  have hxLine : x ∈ selectedAffinePair base h := by
    rw [hlines h]
    simp
  have hxPlane : x ∈ binaryAffinePlanePoints P (planeOrigin P) :=
    hperfect P h hh hxLine
  exact (binaryAffinePlanePoints_eq_of_mem P (planeOrigin P) x hxPlane).symm

/-- Line decoding for the binary affine line-plane test.  If at most one eighth of the incidences
`(P, h)` with `h ∈ P` reject, some point lies on all but at most five times that fraction of the
selected lines.  The plane `fallback` only witnesses that direction planes exist. -/
theorem exists_point_outsideFraction_le_five_mul_binaryAffinePlaneRejection
    {r : ℕ} (hr : 3 ≤ r) (fallback : BinaryDirectionPlane r)
    (base : NonzeroVector r → (Fin r → F2))
    (planeOrigin : BinaryDirectionPlane r → (Fin r → F2))
    (hrejection : threePointIncidenceRejection
      (fun P : BinaryDirectionPlane r => P.1)
      (binaryAffinePlaneAccepts base planeOrigin) ≤ 1 / 8) :
    ∃ x, (((Finset.univ : Finset (NonzeroVector r)).filter
          fun h => x ∉ selectedAffinePair base h).card : ℝ) /
        Fintype.card (NonzeroVector r) ≤
      5 * threePointIncidenceRejection
        (fun P : BinaryDirectionPlane r => P.1)
        (binaryAffinePlaneAccepts base planeOrigin) := by
  exact
    exists_point_selectedAffinePair_outsideFraction_le_five_mul_binaryIncidenceRejection
      hr fallback base (binaryAffinePlaneAccepts base planeOrigin)
      (binaryAffinePlaneAccepts_pairwise_not_disjoint base planeOrigin)
      hrejection

/-- Plane answers that disagree with the affine plane induced by `x`. -/
def binaryAffinePlaneDisagreements {r : ℕ}
    (planeOrigin : BinaryDirectionPlane r → (Fin r → F2))
    (x : Fin r → F2) : Finset (BinaryDirectionPlane r) :=
  Finset.univ.filter fun P =>
    binaryAffinePlanePoints P (planeOrigin P) ≠ binaryAffinePlanePoints P x

/-- Membership of a direction in a binary direction plane. -/
def binaryDirectionIncident {r : ℕ}
    (incidence : BinaryDirectionPlane r × NonzeroVector r) : Prop :=
  incidence.2 ∈ incidence.1.1

instance decidableBinaryDirectionIncident {r : ℕ}
    (incidence : BinaryDirectionPlane r × NonzeroVector r) :
    Decidable (binaryDirectionIncident incidence) := by
  unfold binaryDirectionIncident
  infer_instance

/-- A selected line misses the candidate ambient point. -/
def binarySelectedLineMisses {r : ℕ}
    (base : NonzeroVector r → (Fin r → F2)) (x : Fin r → F2)
    (h : NonzeroVector r) : Prop :=
  x ∉ selectedAffinePair base h

instance decidableBinarySelectedLineMisses {r : ℕ}
    (base : NonzeroVector r → (Fin r → F2)) (x : Fin r → F2)
    (h : NonzeroVector r) : Decidable (binarySelectedLineMisses base x h) := by
  unfold binarySelectedLineMisses
  infer_instance

/-- Incidences lying over plane answers that disagree with `x`. -/
def binaryBadPlaneIncidences {r : ℕ}
    (planeOrigin : BinaryDirectionPlane r → (Fin r → F2))
  (x : Fin r → F2) : Finset (BinaryDirectionPlane r × NonzeroVector r) :=
  (Finset.univ.product Finset.univ).filter fun incidence =>
    binaryDirectionIncident incidence ∧
      incidence.1 ∈ binaryAffinePlaneDisagreements planeOrigin x

/-- Incidences whose selected line misses `x`. -/
def binaryBadLineIncidences {r : ℕ}
    (base : NonzeroVector r → (Fin r → F2))
  (x : Fin r → F2) : Finset (BinaryDirectionPlane r × NonzeroVector r) :=
  (Finset.univ.product Finset.univ).filter fun incidence =>
    binaryDirectionIncident incidence ∧
      binarySelectedLineMisses base x incidence.2

/-- Every incidence over a disagreeing plane is either a rejected incidence
or its selected line already misses the candidate point. -/
theorem binaryBadPlaneIncidences_subset_failures_union_badLineIncidences
    {r : ℕ} (base : NonzeroVector r → (Fin r → F2))
    (planeOrigin : BinaryDirectionPlane r → (Fin r → F2))
    (x : Fin r → F2) :
    binaryBadPlaneIncidences planeOrigin x ⊆
      threePointIncidenceFailures
          (fun P : BinaryDirectionPlane r => P.1)
          (binaryAffinePlaneAccepts base planeOrigin) ∪
        binaryBadLineIncidences base x := by
  classical
  intro incidence hincidence
  have hdata := Finset.mem_filter.mp hincidence
  have hmember : incidence.2 ∈ incidence.1.1 := hdata.2.1
  have hbad := (Finset.mem_filter.mp hdata.2.2).2
  by_cases hreject : ¬binaryAffinePlaneAccepts base planeOrigin
      incidence.1 incidence.2
  · apply Finset.mem_union_left
    unfold threePointIncidenceFailures
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hmember, hreject⟩
  · by_cases hmiss : x ∉ selectedAffinePair base incidence.2
    · apply Finset.mem_union_right
      unfold binaryBadLineIncidences
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          hmember, hmiss⟩
    · exfalso
      have haccept : binaryAffinePlaneAccepts base planeOrigin
          incidence.1 incidence.2 := not_not.mp hreject
      have hxLine : x ∈ selectedAffinePair base incidence.2 := not_not.mp hmiss
      have hxPlane : x ∈ binaryAffinePlanePoints incidence.1
          (planeOrigin incidence.1) := haccept hxLine
      exact hbad (binaryAffinePlanePoints_eq_of_mem incidence.1
        (planeOrigin incidence.1) x hxPlane).symm

/-- There are exactly three bad-plane incidences per disagreeing plane. -/
theorem card_binaryBadPlaneIncidences {r : ℕ}
    (planeOrigin : BinaryDirectionPlane r → (Fin r → F2))
    (x : Fin r → F2) :
    (binaryBadPlaneIncidences planeOrigin x).card =
      3 * (binaryAffinePlaneDisagreements planeOrigin x).card := by
  classical
  unfold binaryBadPlaneIncidences
  rw [Finset.card_filter]
  calc
    (∑ incidence ∈ Finset.univ.product Finset.univ,
        if binaryDirectionIncident incidence ∧
          incidence.1 ∈ binaryAffinePlaneDisagreements planeOrigin x
        then 1 else 0) =
        ∑ P : BinaryDirectionPlane r,
          ∑ h : NonzeroVector r,
            if binaryDirectionIncident (P, h) ∧
              P ∈ binaryAffinePlaneDisagreements planeOrigin x
            then 1 else 0 := by
      exact Finset.sum_product _ _ _
    _ = ∑ P : BinaryDirectionPlane r,
        if P ∈ binaryAffinePlaneDisagreements planeOrigin x then 3 else 0 := by
      apply Finset.sum_congr rfl
      intro P _hP
      by_cases hbad : P ∈ binaryAffinePlaneDisagreements planeOrigin x
      · rw [ite_eq_left hbad]
        rw [← card_binaryDirectionPlane P]
        simp [binaryDirectionIncident, hbad]
      · simp [hbad]
    _ = 3 * (binaryAffinePlaneDisagreements planeOrigin x).card := by
      rw [← Finset.sum_filter]
      simp [Nat.mul_comm]

/-- Exact line marginal of the binary incidence design, restricted to the
selected lines missing `x`. -/
theorem two_mul_card_binaryBadLineIncidences {r : ℕ}
    (fallback : BinaryDirectionPlane r)
    (base : NonzeroVector r → (Fin r → F2)) (x : Fin r → F2) :
    2 * (binaryBadLineIncidences base x).card =
      (Fintype.card (NonzeroVector r) - 1) *
        (pairFamilyOutsideStar (selectedAffinePair base) x).card := by
  classical
  have hcard : (binaryBadLineIncidences base x).card =
      ∑ h : NonzeroVector r,
        if binarySelectedLineMisses base x h
        then (binaryDirectionPlanesThrough h).card else 0 := by
    unfold binaryBadLineIncidences
    rw [Finset.card_filter]
    calc
      (∑ incidence ∈ Finset.univ.product Finset.univ,
          if binaryDirectionIncident incidence ∧
            binarySelectedLineMisses base x incidence.2 then 1 else 0) =
          ∑ P : BinaryDirectionPlane r,
            ∑ h : NonzeroVector r,
              if binaryDirectionIncident (P, h) ∧
                binarySelectedLineMisses base x h then 1 else 0 := by
        exact Finset.sum_product _ _ _
      _ = ∑ h : NonzeroVector r,
          ∑ P : BinaryDirectionPlane r,
            if binaryDirectionIncident (P, h) ∧
              binarySelectedLineMisses base x h then 1 else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ h : NonzeroVector r,
          if binarySelectedLineMisses base x h
          then (binaryDirectionPlanesThrough h).card else 0 := by
        apply Finset.sum_congr rfl
        intro h _hh
        by_cases hmiss : binarySelectedLineMisses base x h
        · rw [ite_eq_left hmiss]
          unfold binaryDirectionPlanesThrough
          rw [Finset.card_filter]
          simp [binaryDirectionIncident, hmiss]
        · simp [hmiss]
  rw [hcard, Finset.mul_sum]
  calc
    (∑ h : NonzeroVector r,
        2 * if binarySelectedLineMisses base x h
          then (binaryDirectionPlanesThrough h).card else 0) =
        ∑ h : NonzeroVector r,
          if binarySelectedLineMisses base x h
          then Fintype.card (NonzeroVector r) - 1 else 0 := by
      apply Finset.sum_congr rfl
      intro h _hh
      by_cases hmiss : binarySelectedLineMisses base x h
      · simp only [hmiss, ite_true]
        exact two_mul_card_binaryDirectionPlanesThrough fallback h
      · simp [hmiss]
    _ = (Fintype.card (NonzeroVector r) - 1) *
        (pairFamilyOutsideStar (selectedAffinePair base) x).card := by
      unfold pairFamilyOutsideStar
      rw [Finset.card_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _hh
      by_cases hmiss : binarySelectedLineMisses base x h <;>
        simp [binarySelectedLineMisses]

/-- Integral form of the plane-disagreement charge.  Doubling avoids any
division by the number of planes through a direction. -/
theorem six_mul_card_binaryAffinePlaneDisagreements_le
    {r : ℕ} (fallback : BinaryDirectionPlane r)
    (base : NonzeroVector r → (Fin r → F2))
    (planeOrigin : BinaryDirectionPlane r → (Fin r → F2))
    (x : Fin r → F2) :
    6 * (binaryAffinePlaneDisagreements planeOrigin x).card ≤
      2 * (threePointIncidenceFailures
        (fun P : BinaryDirectionPlane r => P.1)
        (binaryAffinePlaneAccepts base planeOrigin)).card +
      (Fintype.card (NonzeroVector r) - 1) *
        (pairFamilyOutsideStar (selectedAffinePair base) x).card := by
  classical
  have hsubset :=
    binaryBadPlaneIncidences_subset_failures_union_badLineIncidences
      base planeOrigin x
  have hcardUnion :
      (binaryBadPlaneIncidences planeOrigin x).card ≤
        (threePointIncidenceFailures
          (fun P : BinaryDirectionPlane r => P.1)
          (binaryAffinePlaneAccepts base planeOrigin)).card +
        (binaryBadLineIncidences base x).card := by
    calc
      (binaryBadPlaneIncidences planeOrigin x).card ≤
          (threePointIncidenceFailures
            (fun P : BinaryDirectionPlane r => P.1)
            (binaryAffinePlaneAccepts base planeOrigin) ∪
            binaryBadLineIncidences base x).card := Finset.card_le_card hsubset
      _ ≤ (threePointIncidenceFailures
            (fun P : BinaryDirectionPlane r => P.1)
            (binaryAffinePlaneAccepts base planeOrigin)).card +
          (binaryBadLineIncidences base x).card := Finset.card_union_le _ _
  have htwice := Nat.mul_le_mul_left 2 hcardUnion
  have htwice' :
      2 * (binaryBadPlaneIncidences planeOrigin x).card ≤
        2 * (threePointIncidenceFailures
          (fun P : BinaryDirectionPlane r => P.1)
          (binaryAffinePlaneAccepts base planeOrigin)).card +
        2 * (binaryBadLineIncidences base x).card := by
    omega
  rw [card_binaryBadPlaneIncidences,
    two_mul_card_binaryBadLineIncidences fallback] at htwice'
  omega

/-- Normalization of the doubled incidence charge in an exact regular
three-point design. -/
theorem planeFraction_le_failureFraction_add_lineFraction
    (m n badPlanes failures badLines : ℕ)
    (hm : 1 < m) (hn : 0 < n)
    (hdesign : 6 * n = m * (m - 1))
    (hcharge : 6 * badPlanes ≤ 2 * failures + (m - 1) * badLines) :
    (badPlanes : ℝ) / n ≤
      (failures : ℝ) / (3 * n) + (badLines : ℝ) / m := by
  have hmReal : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hnReal : (0 : ℝ) < n := by exact_mod_cast hn
  have hdesignReal : (6 : ℝ) * n = m * (m - 1) := by
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, hdesign]
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have hchargeCast : ((6 * badPlanes : ℕ) : ℝ) ≤
      ((2 * failures + (m - 1) * badLines : ℕ) : ℝ) := by
    exact_mod_cast hcharge
  have hchargeReal : (6 : ℝ) * (badPlanes : ℝ) ≤
      2 * (failures : ℝ) + ((m : ℝ) - 1) * (badLines : ℝ) := by
    norm_num [Nat.cast_add, Nat.cast_mul] at hchargeCast
    rw [Nat.cast_sub (by omega : 1 ≤ m)] at hchargeCast
    norm_num at hchargeCast
    exact hchargeCast
  field_simp [ne_of_gt hmReal, ne_of_gt hnReal]
  nlinarith [hdesignReal, hchargeReal]

/-- For every point `x`, the fraction of plane answers disagreeing with the plane through `x` is at
most the incidence rejection probability plus the fraction of selected lines missing `x`. -/
theorem binaryAffinePlaneDisagreementFraction_le_rejection_add_outsideFraction
    {r : ℕ} (hr : 3 ≤ r) (fallback : BinaryDirectionPlane r)
    (base : NonzeroVector r → (Fin r → F2))
    (planeOrigin : BinaryDirectionPlane r → (Fin r → F2))
    (x : Fin r → F2) :
    ((binaryAffinePlaneDisagreements planeOrigin x).card : ℝ) /
        Fintype.card (BinaryDirectionPlane r) ≤
      threePointIncidenceRejection
          (fun P : BinaryDirectionPlane r => P.1)
          (binaryAffinePlaneAccepts base planeOrigin) +
        ((pairFamilyOutsideStar (selectedAffinePair base) x).card : ℝ) /
          Fintype.card (NonzeroVector r) := by
  have hm : 1 < Fintype.card (NonzeroVector r) := by
    rw [card_nonzeroVector]
    have hpow : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
    norm_num at hpow ⊢
    omega
  have hn : 0 < Fintype.card (BinaryDirectionPlane r) :=
    Fintype.card_pos_iff.mpr ⟨fallback⟩
  have hnormalized := planeFraction_le_failureFraction_add_lineFraction
    (Fintype.card (NonzeroVector r))
    (Fintype.card (BinaryDirectionPlane r))
    (binaryAffinePlaneDisagreements planeOrigin x).card
    (threePointIncidenceFailures
      (fun P : BinaryDirectionPlane r => P.1)
      (binaryAffinePlaneAccepts base planeOrigin)).card
    (pairFamilyOutsideStar (selectedAffinePair base) x).card
    hm hn (six_mul_card_binaryDirectionPlane fallback)
    (six_mul_card_binaryAffinePlaneDisagreements_le
      fallback base planeOrigin x)
  unfold threePointIncidenceRejection
  norm_num [Nat.cast_mul] at hnormalized ⊢
  exact hnormalized

/-- **Binary affine line-plane `6δ` decoder.**  If the incidence rejection probability `δ` is at
most `1/8`, one point lies on all but a `5δ` fraction of the selected lines and agrees with all but
a `6δ` fraction of the four-point plane answers. -/
theorem exists_point_binaryAffinePlane_disagreementFraction_le_six_mul_rejection
    {r : ℕ} (hr : 3 ≤ r) (fallback : BinaryDirectionPlane r)
    (base : NonzeroVector r → (Fin r → F2))
    (planeOrigin : BinaryDirectionPlane r → (Fin r → F2))
    (hrejection : threePointIncidenceRejection
      (fun P : BinaryDirectionPlane r => P.1)
      (binaryAffinePlaneAccepts base planeOrigin) ≤ 1 / 8) :
    ∃ x,
      (((Finset.univ : Finset (NonzeroVector r)).filter
          fun h => x ∉ selectedAffinePair base h).card : ℝ) /
          Fintype.card (NonzeroVector r) ≤
        5 * threePointIncidenceRejection
          (fun P : BinaryDirectionPlane r => P.1)
          (binaryAffinePlaneAccepts base planeOrigin) ∧
      ((binaryAffinePlaneDisagreements planeOrigin x).card : ℝ) /
          Fintype.card (BinaryDirectionPlane r) ≤
        6 * threePointIncidenceRejection
          (fun P : BinaryDirectionPlane r => P.1)
          (binaryAffinePlaneAccepts base planeOrigin) := by
  obtain ⟨x, hline⟩ :=
    exists_point_outsideFraction_le_five_mul_binaryAffinePlaneRejection
      hr fallback base planeOrigin hrejection
  refine ⟨x, hline, ?_⟩
  have hplane :=
    binaryAffinePlaneDisagreementFraction_le_rejection_add_outsideFraction
      hr fallback base planeOrigin x
  have hline' :
      ((pairFamilyOutsideStar (selectedAffinePair base) x).card : ℝ) /
          Fintype.card (NonzeroVector r) ≤
        5 * threePointIncidenceRejection
          (fun P : BinaryDirectionPlane r => P.1)
          (binaryAffinePlaneAccepts base planeOrigin) := by
    rw [pairFamilyOutsideStar]
    exact hline
  linarith

end

end
end Grassmann.BilinearForms
