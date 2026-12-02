import Grassmann.BilinearForms.Games.LinePlaneBridge

/-!
# Sharp non-point bounds for the binary line-plane game

Let `m = 2^r - 1` be the number of nonzero directions in `F₂^r`.  This file transfers the
three-point incidence lower bound to the uniformly sampled binary line-plane projection game: a
strategy whose line answers are not all those of a single point strategy loses with probability
at least `(m - 3) / (m (m - 1))` (`binaryGame_loss_ge_of_no_common_line_point`).  The bound is
sharp: the one-edge corruption (the line through zero in every direction except `h₀`, where it is
translated by `a`), turned into a quotient-valued game strategy, has no common point and loses with
probability exactly `(m - 3) / (m (m - 1))`
(`exists_binaryGameStrategy_no_common_line_point_loss_eq_sharpBound`).
-/

namespace Grassmann.BilinearForms
section

open Grassmann.Affine Games

noncomputable section

/-- The game strategy with plane answers the cosets of `origin P` and line answers the cosets of
`base h`, each relabeled into the fixed quotient of the reference frame `F`. -/
def binaryLinePlaneStrategyOfAffineData {r : ℕ} (F : BinaryLinePlaneFrame r)
    (base : NonzeroVector r → (Fin r → F2))
    (origin : BinaryDirectionPlane r → (Fin r → F2)) :
    BinaryLinePlaneStrategy F :=
  (fun plane =>
    Grassmann.BilinearForms.AffineLinePlaneGame.quotientRelabel plane F.plane
      (Submodule.Quotient.mk (origin (binaryDirectionPlaneEquiv.symm plane))),
   fun line =>
    Grassmann.BilinearForms.AffineLinePlaneGame.quotientRelabel line F.line
      (Submodule.Quotient.mk (base (binaryDirectionLineEquiv.symm line))))

/-- Decoding a strategy built from affine data recovers the supplied line
coset. -/
theorem mk_decodedBinaryLineBase_strategyOfAffineData {r : ℕ}
    (F : BinaryLinePlaneFrame r)
    (base : NonzeroVector r → (Fin r → F2))
    (origin : BinaryDirectionPlane r → (Fin r → F2))
    (h : NonzeroVector r) :
    Submodule.Quotient.mk
        (decodedBinaryLineBase F
          (binaryLinePlaneStrategyOfAffineData F base origin) h) =
      (Submodule.Quotient.mk (base h) :
        (Fin r → F2) ⧸ (binaryDirectionLine h).carrier) := by
  rw [mk_decodedBinaryLineBase]
  simp [binaryLinePlaneStrategyOfAffineData]
  rw [show binaryDirectionLineEquiv.symm (binaryDirectionLine h) = h from
    binaryDirectionLineEquiv.symm_apply_apply h]

/-- Decoding a strategy built from affine data recovers the supplied plane
coset. -/
theorem mk_decodedBinaryPlaneOrigin_strategyOfAffineData {r : ℕ}
    (F : BinaryLinePlaneFrame r)
    (base : NonzeroVector r → (Fin r → F2))
    (origin : BinaryDirectionPlane r → (Fin r → F2))
    (P : BinaryDirectionPlane r) :
    Submodule.Quotient.mk
        (decodedBinaryPlaneOrigin F
          (binaryLinePlaneStrategyOfAffineData F base origin) P) =
      (Submodule.Quotient.mk (origin P) :
        (Fin r → F2) ⧸ (binaryDirectionPlaneFlat P).carrier) := by
  rw [mk_decodedBinaryPlaneOrigin]
  simp [binaryLinePlaneStrategyOfAffineData]
  rw [show binaryDirectionPlaneEquiv.symm (binaryDirectionPlaneFlat P) = P from
    binaryDirectionPlaneEquiv.symm_apply_apply P]

/-- The decoded selected line of an affine-data strategy is exactly the
supplied affine pair, independently of the chosen quotient representative. -/
theorem selectedAffinePair_decoded_strategyOfAffineData {r : ℕ}
    (F : BinaryLinePlaneFrame r)
    (base : NonzeroVector r → (Fin r → F2))
    (origin : BinaryDirectionPlane r → (Fin r → F2))
    (h : NonzeroVector r) :
    selectedAffinePair
        (decodedBinaryLineBase F
          (binaryLinePlaneStrategyOfAffineData F base origin)) h =
      selectedAffinePair base h := by
  apply Finset.ext
  intro x
  rw [mem_selectedAffinePair_iff_sub_mem_binaryDirectionLine,
    mem_selectedAffinePair_iff_sub_mem_binaryDirectionLine]
  constructor
  · intro hx
    apply (Submodule.Quotient.eq _).mp
    exact ((Submodule.Quotient.eq _).mpr hx).trans
      (mk_decodedBinaryLineBase_strategyOfAffineData F base origin h)
  · intro hx
    apply (Submodule.Quotient.eq _).mp
    exact ((Submodule.Quotient.eq _).mpr hx).trans
      (mk_decodedBinaryLineBase_strategyOfAffineData F base origin h).symm

/-- The decoded affine plane of an affine-data strategy is exactly the
supplied affine plane. -/
theorem binaryAffinePlanePoints_decoded_strategyOfAffineData {r : ℕ}
    (F : BinaryLinePlaneFrame r)
    (base : NonzeroVector r → (Fin r → F2))
    (origin : BinaryDirectionPlane r → (Fin r → F2))
    (P : BinaryDirectionPlane r) :
    binaryAffinePlanePoints P
        (decodedBinaryPlaneOrigin F
          (binaryLinePlaneStrategyOfAffineData F base origin) P) =
      binaryAffinePlanePoints P (origin P) := by
  rw [binaryAffinePlanePoints_eq_iff_sub_mem_planeFlat]
  apply (Submodule.Quotient.eq _).mp
  exact (mk_decodedBinaryPlaneOrigin_strategyOfAffineData F base origin P).symm

/-- A strategy built from affine data passes the line-plane incidence test exactly where the
affine data does (`binaryAffinePlaneAccepts`). -/
theorem binaryAffinePlaneAccepts_decoded_strategyOfAffineData_iff {r : ℕ}
    (F : BinaryLinePlaneFrame r)
    (base : NonzeroVector r → (Fin r → F2))
    (origin : BinaryDirectionPlane r → (Fin r → F2))
    (P : BinaryDirectionPlane r) (h : NonzeroVector r) :
    binaryAffinePlaneAccepts
        (decodedBinaryLineBase F
          (binaryLinePlaneStrategyOfAffineData F base origin))
        (decodedBinaryPlaneOrigin F
          (binaryLinePlaneStrategyOfAffineData F base origin)) P h ↔
      binaryAffinePlaneAccepts base origin P h := by
  unfold binaryAffinePlaneAccepts
  rw [selectedAffinePair_decoded_strategyOfAffineData F base origin h,
    binaryAffinePlanePoints_decoded_strategyOfAffineData F base origin P]

/-- The game rejection of a strategy built from affine data equals the three-point incidence
rejection of that data. -/
theorem binaryStrategyIncidenceRejection_strategyOfAffineData {r : ℕ}
    (F : BinaryLinePlaneFrame r)
    (base : NonzeroVector r → (Fin r → F2))
    (origin : BinaryDirectionPlane r → (Fin r → F2)) :
    binaryStrategyIncidenceRejection F
        (binaryLinePlaneStrategyOfAffineData F base origin) =
      threePointIncidenceRejection
        (fun P : BinaryDirectionPlane r => P.1)
        (binaryAffinePlaneAccepts base origin) := by
  rw [binaryStrategyIncidenceRejection_eq_affinePlaneRejection]
  have hfailures :
      threePointIncidenceFailures
          (fun P : BinaryDirectionPlane r => P.1)
          (binaryAffinePlaneAccepts
            (decodedBinaryLineBase F
              (binaryLinePlaneStrategyOfAffineData F base origin))
            (decodedBinaryPlaneOrigin F
              (binaryLinePlaneStrategyOfAffineData F base origin))) =
        threePointIncidenceFailures
          (fun P : BinaryDirectionPlane r => P.1)
          (binaryAffinePlaneAccepts base origin) := by
    apply Finset.ext
    intro incidence
    simp only [threePointIncidenceFailures, Finset.mem_filter]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      not_congr (binaryAffinePlaneAccepts_decoded_strategyOfAffineData_iff
        F base origin incidence.1 incidence.2)
  unfold threePointIncidenceRejection
  rw [hfailures]

/-- **Sharp non-point bound.**  For `r ≥ 3`, if the line answers of a game strategy are not those
of any single point strategy, its loss is at least `(m - 3) / (m (m - 1))`, where `m = 2^r - 1` is
the number of nonzero directions. -/
theorem binaryGame_loss_ge_of_no_common_line_point
    {r : ℕ} (hr : 3 ≤ r) (fallback : BinaryDirectionPlane r)
    (F : BinaryLinePlaneFrame r) (σ : BinaryLinePlaneStrategy F)
    (hnoPointLine : ¬∃ x, ∀ line,
      σ.2 line = (Grassmann.BilinearForms.AffineLinePlaneGame.pointStrategy F x).2 line) :
    ((Fintype.card (NonzeroVector r) : ℝ) - 3) /
        (Fintype.card (NonzeroVector r) *
          (Fintype.card (NonzeroVector r) - 1) : ℕ) ≤
      1 - (Grassmann.BilinearForms.AffineLinePlaneGame.game F).winProb σ := by
  have hnoCommon :
      ¬∃ x, ∀ h, x ∈ selectedAffinePair (decodedBinaryLineBase F σ) h := by
    rintro ⟨x, hx⟩
    apply hnoPointLine
    refine ⟨x, ?_⟩
    intro line
    obtain ⟨h, rfl⟩ := binaryDirectionLine_surjective line
    exact (mem_selectedAffinePair_iff_lineAnswer_eq_pointStrategy F σ h x).mp
      (hx h)
  have hcard : 7 ≤ Fintype.card (NonzeroVector r) := by
    rw [card_nonzeroVector]
    have hpow : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
    norm_num at hpow ⊢
    omega
  have hlower := threePointIncidenceRejection_ge_of_no_common_vertex
    (selectedAffinePair (decodedBinaryLineBase F σ))
    (card_selectedAffinePair (decodedBinaryLineBase F σ))
    (selectedAffinePair_injective (decodedBinaryLineBase F σ))
    (fun P : BinaryDirectionPlane r => P.1)
    (binaryAffinePlaneAccepts
      (decodedBinaryLineBase F σ) (decodedBinaryPlaneOrigin F σ))
    (directionPlaneOfPair fallback) hcard card_binaryDirectionPlane
    (six_mul_card_binaryDirectionPlane fallback)
    (fun h k hne => mem_directionPlaneOfPair fallback h k hne)
    (binaryAffinePlaneAccepts_pairwise_not_disjoint
      (decodedBinaryLineBase F σ) (decodedBinaryPlaneOrigin F σ))
    hnoCommon
  rw [← binaryStrategyIncidenceRejection_eq_affinePlaneRejection,
    binaryStrategyIncidenceRejection_eq_one_sub_winProb] at hlower
  exact hlower

/-- The planes through the corrupted direction `h₀` that do not contain the translation direction;
with zero plane origins, these are the planes on which the one-edge corruption fails. -/
def oneEdgeCorruptionBadPlanes {r : ℕ}
    (h₀ aDirection : NonzeroVector r) : Finset (BinaryDirectionPlane r) :=
  Finset.univ.filter fun P => h₀ ∈ P.1 ∧ aDirection ∉ P.1

/-- The bad planes are all planes through the corrupted direction except the
unique plane containing the translation direction. -/
theorem oneEdgeCorruptionBadPlanes_eq_erase {r : ℕ}
    (h₀ aDirection : NonzeroVector r) (hne : h₀ ≠ aDirection) :
    oneEdgeCorruptionBadPlanes h₀ aDirection =
      (binaryDirectionPlanesThrough h₀).erase
        (directionPlane h₀ aDirection hne) := by
  classical
  apply Finset.ext
  intro P
  simp only [oneEdgeCorruptionBadPlanes, binaryDirectionPlanesThrough,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  constructor
  · rintro ⟨hh₀, ha⟩
    refine ⟨?_, hh₀⟩
    intro heq
    apply ha
    rw [heq]
    exact (generators_mem_directionPlane h₀ aDirection hne).2
  · rintro ⟨hPne, hh₀⟩
    refine ⟨hh₀, ?_⟩
    intro ha
    apply hPne
    exact (directionPlane_eq_of_mem P hh₀ ha hne).symm

/-- Twice the number of bad planes of the one-edge corruption is `m - 3`. -/
theorem two_mul_card_oneEdgeCorruptionBadPlanes {r : ℕ}
    (fallback : BinaryDirectionPlane r)
    (h₀ aDirection : NonzeroVector r) (hne : h₀ ≠ aDirection) :
    2 * (oneEdgeCorruptionBadPlanes h₀ aDirection).card =
      Fintype.card (NonzeroVector r) - 3 := by
  rw [oneEdgeCorruptionBadPlanes_eq_erase h₀ aDirection hne,
    Finset.card_erase_of_mem]
  · have hregular :=
      two_mul_card_binaryDirectionPlanesThrough fallback h₀
    omega
  · unfold binaryDirectionPlanesThrough
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,
      (generators_mem_directionPlane h₀ aDirection hne).1⟩

/-- A zero-origin plane accepts the one-edge corruption exactly unless the
incidence is the corrupted direction in a bad plane. -/
theorem binaryAffinePlaneAccepts_oneEdgeCorruption_iff {r : ℕ}
    (h₀ : NonzeroVector r) (a : Fin r → F2) (haZero : a ≠ 0)
    (P : BinaryDirectionPlane r) (h : NonzeroVector r) (hh : h ∈ P.1) :
    binaryAffinePlaneAccepts
        (oneEdgeCorruptionBase h₀ a) (fun _ => 0) P h ↔
      h ≠ h₀ ∨ (⟨a, haZero⟩ : NonzeroVector r) ∈ P.1 := by
  rw [binaryAffinePlaneAccepts_iff_base_mem _ _ P h hh]
  by_cases heq : h = h₀
  · subst h
    simp only [oneEdgeCorruptionBase, ite_eq_left]
    constructor
    · intro haMem
      right
      unfold binaryAffinePlanePoints at haMem
      simp only [Finset.mem_insert, Finset.mem_image, zero_add] at haMem
      rcases haMem with ha | ha
      · exact False.elim (haZero ha)
      · obtain ⟨k, hk, hka⟩ := ha
        have : k = (⟨a, haZero⟩ : NonzeroVector r) := by
          apply Subtype.ext
          exact hka
        exact this ▸ hk
    · intro haccept
      rcases haccept with hne | haMem
      · exact False.elim (hne rfl)
      · unfold binaryAffinePlanePoints
        simp only [Finset.mem_insert, Finset.mem_image, zero_add]
        right
        exact ⟨⟨a, haZero⟩, haMem, rfl⟩
  · simp [oneEdgeCorruptionBase, heq, binaryAffinePlanePoints]

/-- The failed-incidence set of the one-edge corruption is the product of its
bad planes with the corrupted direction. -/
theorem threePointIncidenceFailures_oneEdgeCorruption {r : ℕ}
    (h₀ : NonzeroVector r) (a : Fin r → F2) (haZero : a ≠ 0) :
    threePointIncidenceFailures
        (fun P : BinaryDirectionPlane r => P.1)
        (binaryAffinePlaneAccepts
          (oneEdgeCorruptionBase h₀ a) (fun _ => 0)) =
      (oneEdgeCorruptionBadPlanes h₀ ⟨a, haZero⟩).product {h₀} := by
  classical
  apply Finset.ext
  intro incidence
  constructor
  · intro hfailure
    have hdata := (Finset.mem_filter.mp hfailure).2
    have hh := hdata.1
    have hreject := hdata.2
    have hnot := mt (binaryAffinePlaneAccepts_oneEdgeCorruption_iff
      h₀ a haZero incidence.1 incidence.2 hh).mpr hreject
    have heq : incidence.2 = h₀ :=
      not_ne_iff.mp fun hne => hnot (Or.inl hne)
    have ha : (⟨a, haZero⟩ : NonzeroVector r) ∉ incidence.1.1 :=
      fun ha => hnot (Or.inr ha)
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact ⟨heq ▸ hh, ha⟩
    · exact Finset.mem_singleton.mpr heq
  · intro hproduct
    have hdata := Finset.mem_product.mp hproduct
    have hbad := (Finset.mem_filter.mp hdata.1).2
    have heq := Finset.mem_singleton.mp hdata.2
    have hh : incidence.2 ∈ incidence.1.1 := heq ▸ hbad.1
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hh, ?_⟩
    apply mt (binaryAffinePlaneAccepts_oneEdgeCorruption_iff
      h₀ a haZero incidence.1 incidence.2 hh).mp
    intro haccept
    rcases haccept with hne | ha
    · exact hne heq
    · exact hbad.2 ha

/-- For `r ≥ 3`, the incidence rejection of the one-edge corruption with zero plane origins is
exactly `(m - 3) / (m (m - 1))`, the non-point lower bound. -/
theorem threePointIncidenceRejection_oneEdgeCorruption
    {r : ℕ} (hr : 3 ≤ r) (fallback : BinaryDirectionPlane r)
    (h₀ : NonzeroVector r) (a : Fin r → F2)
    (haZero : a ≠ 0) (haDirection : a ≠ h₀.1) :
    threePointIncidenceRejection
        (fun P : BinaryDirectionPlane r => P.1)
        (binaryAffinePlaneAccepts
          (oneEdgeCorruptionBase h₀ a) (fun _ => 0)) =
      ((Fintype.card (NonzeroVector r) : ℝ) - 3) /
        (Fintype.card (NonzeroVector r) *
          (Fintype.card (NonzeroVector r) - 1) : ℕ) := by
  let aDirection : NonzeroVector r := ⟨a, haZero⟩
  have hne : h₀ ≠ aDirection := by
    intro heq
    apply haDirection
    exact congrArg Subtype.val heq |>.symm
  let bad := oneEdgeCorruptionBadPlanes h₀ aDirection
  let m := Fintype.card (NonzeroVector r)
  let planeCount := Fintype.card (BinaryDirectionPlane r)
  have hm : 7 ≤ m := by
    dsimp [m]
    rw [card_nonzeroVector]
    have hpow : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
    norm_num at hpow ⊢
    omega
  have hbadNat : 2 * bad.card = m - 3 :=
    two_mul_card_oneEdgeCorruptionBadPlanes fallback h₀ aDirection hne
  have hdesignNat : 6 * planeCount = m * (m - 1) :=
    six_mul_card_binaryDirectionPlane fallback
  have hfailure :
      (threePointIncidenceFailures
        (fun P : BinaryDirectionPlane r => P.1)
        (binaryAffinePlaneAccepts
          (oneEdgeCorruptionBase h₀ a) (fun _ => 0))).card = bad.card := by
    rw [threePointIncidenceFailures_oneEdgeCorruption h₀ a haZero]
    change (bad.product {h₀}).card = bad.card
    calc
      (bad.product {h₀}).card = bad.card * ({h₀} : Finset _).card :=
        Finset.card_product bad {h₀}
      _ = bad.card := by simp
  have hbadCast : ((2 * bad.card : ℕ) : ℝ) = ((m - 3 : ℕ) : ℝ) := by
    exact_mod_cast hbadNat
  have hbadReal : 2 * (bad.card : ℝ) = (m : ℝ) - 3 := by
    norm_num only [Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub (by omega : 3 ≤ m)] at hbadCast
    exact hbadCast
  have hdesignCast :
      ((m * (m - 1) : ℕ) : ℝ) = ((6 * planeCount : ℕ) : ℝ) := by
    exact_mod_cast hdesignNat.symm
  have hdesignReal :
      (m : ℝ) * ((m - 1 : ℕ) : ℝ) = 6 * (planeCount : ℝ) := by
    norm_num only [Nat.cast_mul, Nat.cast_ofNat] at hdesignCast
    exact hdesignCast
  unfold threePointIncidenceRejection
  rw [hfailure]
  change (bad.card : ℝ) / (3 * planeCount : ℕ) =
    ((m : ℝ) - 3) / (m * (m - 1) : ℕ)
  norm_num only [Nat.cast_mul, Nat.cast_ofNat]
  rw [hdesignReal, ← hbadReal]
  ring

/-- The one-edge corruption, as a quotient-valued game strategy, loses with probability exactly
`(m - 3) / (m (m - 1))`. -/
theorem binaryGame_loss_oneEdgeCorruption
    {r : ℕ} (hr : 3 ≤ r) (fallback : BinaryDirectionPlane r)
    (F : BinaryLinePlaneFrame r) (h₀ : NonzeroVector r)
    (a : Fin r → F2) (haZero : a ≠ 0) (haDirection : a ≠ h₀.1) :
    1 - (Grassmann.BilinearForms.AffineLinePlaneGame.game F).winProb
        (binaryLinePlaneStrategyOfAffineData F
          (oneEdgeCorruptionBase h₀ a) (fun _ => 0)) =
      ((Fintype.card (NonzeroVector r) : ℝ) - 3) /
        (Fintype.card (NonzeroVector r) *
          (Fintype.card (NonzeroVector r) - 1) : ℕ) := by
  rw [← binaryStrategyIncidenceRejection_eq_one_sub_winProb,
    binaryStrategyIncidenceRejection_strategyOfAffineData]
  exact threePointIncidenceRejection_oneEdgeCorruption
    hr fallback h₀ a haZero haDirection

/-- The one-edge corruption has no point common to all of its selected affine
lines.  A bad plane supplies a direction whose line is disjoint from the
corrupted line. -/
theorem oneEdgeCorruption_no_common_point
    {r : ℕ} (hr : 3 ≤ r) (fallback : BinaryDirectionPlane r)
    (h₀ : NonzeroVector r) (a : Fin r → F2)
    (haZero : a ≠ 0) (haDirection : a ≠ h₀.1) :
    ¬∃ x, ∀ h, x ∈ selectedAffinePair (oneEdgeCorruptionBase h₀ a) h := by
  let aDirection : NonzeroVector r := ⟨a, haZero⟩
  have hneDirection : h₀ ≠ aDirection := by
    intro heq
    apply haDirection
    exact congrArg Subtype.val heq |>.symm
  let bad := oneEdgeCorruptionBadPlanes h₀ aDirection
  have hm : 7 ≤ Fintype.card (NonzeroVector r) := by
    rw [card_nonzeroVector]
    have hpow : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
    norm_num at hpow ⊢
    omega
  have hbadCard := two_mul_card_oneEdgeCorruptionBadPlanes
    fallback h₀ aDirection hneDirection
  change 2 * bad.card = Fintype.card (NonzeroVector r) - 3 at hbadCard
  have hbadPos : 0 < bad.card := by omega
  obtain ⟨P, hPbad⟩ := Finset.card_pos.mp hbadPos
  have hPdata := (Finset.mem_filter.mp hPbad).2
  have hotherCard : (P.1.erase h₀).card = 2 :=
    card_erase_binaryDirectionPlane_eq_two P h₀ hPdata.1
  have hotherNonempty : (P.1.erase h₀).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty] at hotherCard
    simp at hotherCard
  obtain ⟨h, hh⟩ := hotherNonempty
  have hhData := Finset.mem_erase.mp hh
  have hne : h ≠ h₀ := hhData.1
  have haNe : a ≠ h.1 := by
    intro heq
    apply hPdata.2
    have haDirectionEq : aDirection = h := Subtype.ext heq
    exact haDirectionEq ▸ hhData.2
  have haPlusNe : a + h₀.1 ≠ h.1 := by
    intro heq
    apply hPdata.2
    have haEq : a = h₀.1 + h.1 := by
      calc
        a = (a + h₀.1) + h₀.1 := by
          symm
          apply funext
          intro i
          simp only [Pi.add_apply]
          rw [add_assoc, f2_add_self, add_zero]
        _ = h.1 + h₀.1 := by rw [heq]
        _ = h₀.1 + h.1 := add_comm _ _
    let hsum := sumDirection h₀ h (Ne.symm hne)
    have haDirectionEq : aDirection = hsum := by
      apply Subtype.ext
      exact haEq
    have hsumMem : hsum ∈ P.1 := by
      rw [← directionPlane_eq_of_mem P hPdata.1 hhData.2 (Ne.symm hne)]
      simp [hsum, directionPlane]
    exact haDirectionEq ▸ hsumMem
  have hdisjoint :
      Disjoint (selectedAffinePair (oneEdgeCorruptionBase h₀ a) h₀)
        (selectedAffinePair (oneEdgeCorruptionBase h₀ a) h) := by
    apply (disjoint_selectedAffinePair_oneEdgeCorruption_iff
      h₀ a haZero haDirection h₀ h).mpr
    left
    exact ⟨rfl, hne, haNe, haPlusNe⟩
  rintro ⟨x, hx⟩
  exact Finset.disjoint_left.mp hdisjoint (hx h₀) (hx h)

/-- The line answers of the one-edge corruption, as a quotient-valued game strategy, are not those
of any single point strategy. -/
theorem binaryLinePlaneStrategy_oneEdgeCorruption_no_common_line_point
    {r : ℕ} (hr : 3 ≤ r) (fallback : BinaryDirectionPlane r)
    (F : BinaryLinePlaneFrame r) (h₀ : NonzeroVector r)
    (a : Fin r → F2) (haZero : a ≠ 0) (haDirection : a ≠ h₀.1) :
    ¬∃ x, ∀ line,
      (binaryLinePlaneStrategyOfAffineData F
          (oneEdgeCorruptionBase h₀ a) (fun _ => 0)).2 line =
        (Grassmann.BilinearForms.AffineLinePlaneGame.pointStrategy F x).2 line := by
  rintro ⟨x, hx⟩
  apply oneEdgeCorruption_no_common_point
    hr fallback h₀ a haZero haDirection
  refine ⟨x, ?_⟩
  intro h
  rw [← selectedAffinePair_decoded_strategyOfAffineData F
    (oneEdgeCorruptionBase h₀ a) (fun _ => 0) h]
  apply (mem_selectedAffinePair_iff_lineAnswer_eq_pointStrategy F
    (binaryLinePlaneStrategyOfAffineData F
      (oneEdgeCorruptionBase h₀ a) (fun _ => 0)) h x).mpr
  exact hx (binaryDirectionLine h)

/-- For `r ≥ 2` there are a nonzero direction `h₀` and a vector `a` with `a ≠ 0` and `a ≠ h₀`
(two distinct coordinate vectors). -/
theorem exists_binary_oneEdgeCorruption_directions {r : ℕ} (hr : 2 ≤ r) :
    ∃ (h₀ : NonzeroVector r) (a : Fin r → F2),
      a ≠ 0 ∧ a ≠ h₀.1 := by
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have hi : i₁ ≠ i₀ := by
    intro heq
    have hval := congrArg Fin.val heq
    simp [i₀, i₁] at hval
  let e₀ : Fin r → F2 := Pi.single i₀ 1
  let e₁ : Fin r → F2 := Pi.single i₁ 1
  have he₀Zero : e₀ ≠ 0 := by
    intro heq
    have hcoord := congrFun heq i₀
    simp [e₀] at hcoord
  have he₁Zero : e₁ ≠ 0 := by
    intro heq
    have hcoord := congrFun heq i₁
    simp [e₁] at hcoord
  let h₀ : NonzeroVector r := ⟨e₀, he₀Zero⟩
  have he₁Direction : e₁ ≠ h₀.1 := by
    intro heq
    have hcoord := congrFun heq i₀
    simp [e₁, h₀, e₀, hi] at hcoord
  exact ⟨h₀, e₁, he₁Zero, he₁Direction⟩

/-- **Sharpness.**  For every `r ≥ 3` and every reference frame there is a quotient-valued
strategy whose line answers are not those of any point strategy and whose loss is exactly
`(m - 3) / (m (m - 1))`. -/
theorem exists_binaryGameStrategy_no_common_line_point_loss_eq_sharpBound
    {r : ℕ} (hr : 3 ≤ r) (fallback : BinaryDirectionPlane r)
    (F : BinaryLinePlaneFrame r) :
    ∃ σ : BinaryLinePlaneStrategy F,
      (¬∃ x, ∀ line,
        σ.2 line =
          (Grassmann.BilinearForms.AffineLinePlaneGame.pointStrategy F x).2 line) ∧
      1 - (Grassmann.BilinearForms.AffineLinePlaneGame.game F).winProb σ =
        ((Fintype.card (NonzeroVector r) : ℝ) - 3) /
          (Fintype.card (NonzeroVector r) *
            (Fintype.card (NonzeroVector r) - 1) : ℕ) := by
  obtain ⟨h₀, a, haZero, haDirection⟩ :=
    exists_binary_oneEdgeCorruption_directions (by omega : 2 ≤ r)
  let σ := binaryLinePlaneStrategyOfAffineData F
    (oneEdgeCorruptionBase h₀ a) (fun _ => 0)
  refine ⟨σ, ?_, ?_⟩
  · exact binaryLinePlaneStrategy_oneEdgeCorruption_no_common_line_point
      hr fallback F h₀ a haZero haDirection
  · exact binaryGame_loss_oneEdgeCorruption
      hr fallback F h₀ a haZero haDirection

end

end
end Grassmann.BilinearForms
