import Grassmann.Affine.Plurality.Existence
import Probability.Events.Zero

/-!
# BLR stability for finite approximate homomorphisms

The Blum–Luby–Rubinfeld (BLR) stability theorem for maps `F : A → G` between finite groups, not
necessarily abelian. The first section studies the right-quotient decoder
`R_x(y) = F (x * y) * (F y)⁻¹`: if the homomorphism test `F (x * y) = F x * F y` fails with
probability at most `ε`, then for each fixed `x` two independent samples of `R_x` disagree with
probability at most `2ε`, so a plurality value is within `2ε` of `R_x`. The second section shows
that the plurality map is a homomorphism and that `F` is close to it: for `6ε < 1`, `F` agrees with
a homomorphism outside a set of density at most `3ε` (`exists_hom_close_of_homFailure_le`).
-/

namespace Grassmann.Affine

noncomputable section

namespace ApproxHomomorphism

variable {A G : Type*}

/-- The homomorphism test rejects `F` on the sample `(x, y)`: `F (x * y) ≠ F x * F y`. -/
def homFailure [Mul A] [Mul G] (F : A → G) (sample : A × A) : Prop :=
  F (sample.1 * sample.2) ≠ F sample.1 * F sample.2

/-- The right quotient `R_x(y) = F (x * y) * (F y)⁻¹`; it equals `F x` when `F` is a
homomorphism. -/
def rightQuotient [Mul A] [Group G] (F : A → G) (x y : A) : G :=
  F (x * y) * (F y)⁻¹

/-- For fixed `x`, the two samples `y, z` give different right quotients: `R_x(y) ≠ R_x(z)`. -/
def rightQuotientPairDisagreement [Mul A] [Group G]
    (F : A → G) (x : A) (sample : A × A) : Prop :=
  rightQuotient F x sample.1 ≠ rightQuotient F x sample.2

/--
For fixed `x`, the bijection `(y, z) ↦ (x * z, z⁻¹ * y)` of `A × A`. The homomorphism test at the
image checks `F (x * y) = F (x * z) * F (z⁻¹ * y)`, the first of the two tests whose success gives
`R_x(y) = R_x(z)`.
-/
def firstFailureEquiv [Group A] (x : A) : A × A ≃ A × A where
  toFun sample := (x * sample.2, sample.2⁻¹ * sample.1)
  invFun sample := (x⁻¹ * sample.1 * sample.2, x⁻¹ * sample.1)
  left_inv sample := by
    ext <;> simp
  right_inv sample := by
    ext <;> simp [mul_assoc]

/-- The bijection `(y, z) ↦ (z, z⁻¹ * y)` of `A × A`. The homomorphism test at the image checks
`F y = F z * F (z⁻¹ * y)`, the second test needed for `R_x(y) = R_x(z)`. -/
def secondFailureEquiv [Group A] : A × A ≃ A × A where
  toFun sample := (sample.2, sample.2⁻¹ * sample.1)
  invFun sample := (sample.1 * sample.2, sample.1)
  left_inv sample := by
    ext <;> simp
  right_inv sample := by
    ext <;> simp

theorem firstFailure_eventProb_eq [Group A] [Fintype A] [Group G]
    (F : A → G) (x : A) :
    Probability.eventProb
        (fun sample : A × A =>
          homFailure F (x * sample.2, sample.2⁻¹ * sample.1)) =
      Probability.eventProb (homFailure F) := by
  exact Probability.eventProb_equiv (firstFailureEquiv x)
    (fun sample : A × A =>
      homFailure F (x * sample.2, sample.2⁻¹ * sample.1))
    (homFailure F)
    (fun _ => Iff.rfl)

theorem secondFailure_eventProb_eq [Group A] [Fintype A] [Group G]
    (F : A → G) :
    Probability.eventProb
        (fun sample : A × A =>
          homFailure F (sample.2, sample.2⁻¹ * sample.1)) =
      Probability.eventProb (homFailure F) := by
  exact Probability.eventProb_equiv secondFailureEquiv
    (fun sample : A × A =>
      homFailure F (sample.2, sample.2⁻¹ * sample.1))
    (homFailure F)
    (fun _ => Iff.rfl)

/--
If both homomorphism tests produced by the BLR change of variables pass, then
the two right-quotient samples agree.
-/
theorem rightQuotient_eq_of_no_first_second_failure
    [Group A] [Group G]
    (F : A → G) (x y z : A)
    (hfirst : ¬ homFailure F (x * z, z⁻¹ * y))
    (hsecond : ¬ homFailure F (z, z⁻¹ * y)) :
    rightQuotient F x y = rightQuotient F x z := by
  have hfirst_eq : F (x * y) = F (x * z) * F (z⁻¹ * y) := by
    have h := not_not.mp hfirst
    simpa [homFailure, mul_assoc] using h
  have hsecond_eq : F y = F z * F (z⁻¹ * y) := by
    have h := not_not.mp hsecond
    simpa [homFailure, mul_assoc] using h
  simp [rightQuotient, hfirst_eq, hsecond_eq, mul_assoc]

/--
Pointwise containment: disagreement of two right-quotient samples is caused by
one of the two homomorphism-test failures in the BLR change of variables.
-/
theorem rightQuotientPairDisagreement_imp_failures
    [Group A] [Group G]
    (F : A → G) (x : A) (sample : A × A)
    (hdisag : rightQuotientPairDisagreement F x sample) :
    homFailure F (x * sample.2, sample.2⁻¹ * sample.1) ∨
      homFailure F (sample.2, sample.2⁻¹ * sample.1) := by
  classical
  by_cases hfirst : homFailure F (x * sample.2, sample.2⁻¹ * sample.1)
  · exact Or.inl hfirst
  · by_cases hsecond : homFailure F (sample.2, sample.2⁻¹ * sample.1)
    · exact Or.inr hsecond
    · exfalso
      exact hdisag
        (rightQuotient_eq_of_no_first_second_failure
          F x sample.1 sample.2 hfirst hsecond)

/--
For every fixed `x`, pair-disagreement of the right quotient is bounded by
twice the homomorphism-test failure probability.
-/
theorem rightQuotientPairDisagreement_eventProb_le_two_homFailure
    [Group A] [Fintype A] [Group G]
    (F : A → G) (x : A) :
    Probability.eventProb (rightQuotientPairDisagreement F x) ≤
      2 * Probability.eventProb (homFailure F) := by
  have hsubset := Probability.eventProb_mono
    (rightQuotientPairDisagreement_imp_failures F x)
  have hunion := Probability.eventProb_or_le
    (fun sample : A × A =>
      homFailure F (x * sample.2, sample.2⁻¹ * sample.1))
    (fun sample : A × A =>
      homFailure F (sample.2, sample.2⁻¹ * sample.1))
  calc
    Probability.eventProb (rightQuotientPairDisagreement F x)
        ≤ Probability.eventProb
            (fun sample : A × A =>
              homFailure F (x * sample.2, sample.2⁻¹ * sample.1) ∨
                homFailure F (sample.2, sample.2⁻¹ * sample.1)) :=
          hsubset
    _ ≤
        Probability.eventProb
            (fun sample : A × A =>
              homFailure F (x * sample.2, sample.2⁻¹ * sample.1)) +
          Probability.eventProb
            (fun sample : A × A =>
              homFailure F (sample.2, sample.2⁻¹ * sample.1)) :=
          hunion
    _ = 2 * Probability.eventProb (homFailure F) := by
          rw [firstFailure_eventProb_eq F x, secondFailure_eventProb_eq F]
          ring

/--
If the homomorphism test fails with probability at most `ε`, then for every `x` there is a value
`phi` with `R_x(y) ≠ phi` for at most a `2ε` fraction of `y`.
-/
theorem exists_rightQuotient_plurality_close
    [Group A] [Fintype A] [Nonempty A]
    [Group G] [Fintype G] [Nonempty G] [DecidableEq G]
    (F : A → G) {ε : ℝ}
    (hfail : Probability.eventProb (homFailure F) ≤ ε) (x : A) :
    ∃ phi : G,
      Probability.eventProb (fun y : A => rightQuotient F x y ≠ phi) ≤ 2 * ε := by
  rcases PluralityPointDecoder.exists_plurality_error_le_pair_disagreement
      (fun y : A => rightQuotient F x y) with
    ⟨phi, hphi⟩
  refine ⟨phi, ?_⟩
  calc
    Probability.eventProb (fun y : A => rightQuotient F x y ≠ phi)
        ≤ Probability.eventProb
            (fun sample : A × A =>
              rightQuotient F x sample.1 ≠ rightQuotient F x sample.2) :=
          hphi
    _ = Probability.eventProb (rightQuotientPairDisagreement F x) := by
          rfl
    _ ≤ 2 * Probability.eventProb (homFailure F) :=
          rightQuotientPairDisagreement_eventProb_le_two_homFailure F x
    _ ≤ 2 * ε := by
          nlinarith

/-! ## BLR stability from the right-quotient plurality decoder -/

/--
If a finite event has probability strictly less than one, then some sample
avoids it.
-/
theorem exists_not_of_eventProb_lt_one {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (E : Ω → Prop) (hE : Probability.eventProb E < 1) :
    ∃ ω : Ω, ¬ E ω := by
  classical
  by_contra hnone
  have hall : ∀ ω : Ω, E ω := by
    intro ω
    by_contra hnot
    exact hnone ⟨ω, hnot⟩
  have hnot_zero : Probability.eventProb (fun ω : Ω => ¬ E ω) = 0 := by
    rw [(Probability.eventProb_eq_zero_iff_forall_not (fun ω : Ω => ¬ E ω)).2]
    intro ω hnot
    exact hnot (hall ω)
  have hcomp := Probability.eventProb_not_eq_one_sub E
  nlinarith

/-- Left multiplication by a fixed group element is a finite equivalence. -/
def leftMulEquiv [Group A] (z : A) : A ≃ A where
  toFun y := z * y
  invFun y := z⁻¹ * y
  left_inv y := by simp
  right_inv y := by simp

/-- Uniform event probability is invariant under left multiplication. -/
theorem eventProb_left_mul_eq [Group A] [Fintype A] (E : A → Prop) (z : A) :
    Probability.eventProb (fun y : A => E (z * y)) = Probability.eventProb E := by
  exact Probability.eventProb_equiv (leftMulEquiv z)
    (fun y : A => E (z * y)) E (fun _ => Iff.rfl)

/--
A homomorphism `Phi : A → A` of a finite group that moves fewer than half of the elements is the
identity. If `Phi x ≠ x`, left multiplication by `x` maps the fixed set into the moved set, so the
fixed set is no larger than the moved set.
-/
theorem hom_eq_id_of_moved_eventProb_lt_half
    [Group A] [Fintype A] [Nonempty A]
    (Phi : A → A)
    (hhom : ∀ x y : A, Phi (x * y) = Phi x * Phi y)
    (hmoved : Probability.eventProb (fun x : A => Phi x ≠ x) < 1 / 2) :
    ∀ x : A, Phi x = x := by
  classical
  intro x
  by_contra hx
  let Fixed : A → Prop := fun y => Phi y = y
  let Moved : A → Prop := fun y => Phi y ≠ y
  have hfixed_to_moved :
      ∀ y : A, Fixed y → Moved (x * y) := by
    intro y hy
    by_contra hnot_moved
    have hxy : Phi (x * y) = x * y := hnot_moved
    have hcancel : Phi x * y = x * y := by
      calc
        Phi x * y = Phi x * Phi y := by rw [hy]
        _ = Phi (x * y) := (hhom x y).symm
        _ = x * y := hxy
    exact hx (mul_right_cancel hcancel)
  have hfixed_le_moved : Probability.eventProb Fixed ≤ Probability.eventProb Moved := by
    calc
      Probability.eventProb Fixed
          ≤ Probability.eventProb (fun y : A => Moved (x * y)) :=
            Probability.eventProb_mono hfixed_to_moved
      _ = Probability.eventProb Moved :=
            eventProb_left_mul_eq Moved x
  have hmoved_eq : Probability.eventProb Moved = 1 - Probability.eventProb Fixed := by
    have hcomp := Probability.eventProb_not_eq_one_sub Fixed
    simpa [Moved, Fixed] using hcomp
  nlinarith

/--
For a nonempty finite `Β`, the probability of an event of `ω` under the uniform measure on `Ω × Β`
equals its probability under the uniform measure on `Ω`.
-/
theorem eventProb_prod_fst_eq {Ω Β : Type*} [Fintype Ω] [Fintype Β] [Nonempty Β]
    (E : Ω → Prop) :
    Probability.eventProb (fun sample : Ω × Β => E sample.1) = Probability.eventProb E := by
  rw [Probability.eventProb_prod_eq_avg_right]
  unfold Probability.eventProb
  apply Probability.avg_eq_of_const
  intro ω
  by_cases hω : E ω
  · unfold Probability.avg
    have hcard : (Fintype.card Β : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    simp [hω, Finset.sum_const, nsmul_eq_mul, hcard]
  · simp [hω, Probability.avg]

/--
The plurality values of `exists_rightQuotient_plurality_close` assemble into one function `Phi`:
for every `x`, `R_x(y) ≠ Phi x` for at most a `2ε` fraction of `y`.
-/
theorem exists_rightQuotient_plurality_function_close
    [Group A] [Fintype A] [Nonempty A]
    [Group G] [Fintype G] [Nonempty G] [DecidableEq G]
    (F : A → G) {ε : ℝ}
    (hfail : Probability.eventProb (homFailure F) ≤ ε) :
    ∃ Phi : A → G,
      ∀ x : A,
        Probability.eventProb (fun y : A => rightQuotient F x y ≠ Phi x) ≤ 2 * ε := by
  classical
  refine ⟨fun x => Classical.choose (exists_rightQuotient_plurality_close F hfail x), ?_⟩
  intro x
  exact Classical.choose_spec (exists_rightQuotient_plurality_close F hfail x)

/--
The identity `R_x(z * y) * R_z(y) = R_{x * z}(y)` behind the proof that the plurality map is a
homomorphism.
-/
theorem rightQuotient_mul_identity [Group A] [Group G]
    (F : A → G) (x z y : A) :
    rightQuotient F x (z * y) * rightQuotient F z y =
      rightQuotient F (x * z) y := by
  simp [rightQuotient, mul_assoc]

/--
If for every `x` the right quotient `R_x(y)` differs from `Phi x` for at most an `η` fraction of
`y`, and `3η < 1`, then `Phi` is a homomorphism.
-/
theorem rightQuotient_plurality_is_hom
    [Group A] [Fintype A] [Nonempty A]
    [Group G] [DecidableEq G]
    (F : A → G) (Phi : A → G) {η : ℝ}
    (hclose :
      ∀ x : A,
        Probability.eventProb (fun y : A => rightQuotient F x y ≠ Phi x) ≤ η)
    (hsmall : 3 * η < 1) :
    ∀ x z : A, Phi (x * z) = Phi x * Phi z := by
  classical
  intro x z
  let BadX : A → Prop := fun y => rightQuotient F x (z * y) ≠ Phi x
  let BadZ : A → Prop := fun y => rightQuotient F z y ≠ Phi z
  let BadXZ : A → Prop := fun y => rightQuotient F (x * z) y ≠ Phi (x * z)
  have hbadX : Probability.eventProb BadX ≤ η := by
    have htranslate :
        Probability.eventProb BadX =
          Probability.eventProb (fun y : A => rightQuotient F x y ≠ Phi x) := by
      simpa [BadX] using
        eventProb_left_mul_eq
          (fun y : A => rightQuotient F x y ≠ Phi x) z
    rw [htranslate]
    exact hclose x
  have hbadZ : Probability.eventProb BadZ ≤ η := by
    simpa [BadZ] using hclose z
  have hbadXZ : Probability.eventProb BadXZ ≤ η := by
    simpa [BadXZ] using hclose (x * z)
  have hbad_union :
      Probability.eventProb (fun y : A => BadX y ∨ BadZ y ∨ BadXZ y) ≤ 3 * η := by
    have hunion := Probability.eventProb_union3_le
      (Ω := A)
      (Bad := fun y : A => BadX y ∨ BadZ y ∨ BadXZ y)
      (A := BadX) (B := BadZ) (C := BadXZ)
      (by intro y hy; exact hy)
    nlinarith
  have hlt :
      Probability.eventProb (fun y : A => BadX y ∨ BadZ y ∨ BadXZ y) < 1 :=
    lt_of_le_of_lt hbad_union hsmall
  rcases exists_not_of_eventProb_lt_one
      (fun y : A => BadX y ∨ BadZ y ∨ BadXZ y) hlt with
    ⟨y, hy⟩
  have hx : rightQuotient F x (z * y) = Phi x := by
    by_contra hne
    exact hy (Or.inl hne)
  have hz : rightQuotient F z y = Phi z := by
    by_contra hne
    exact hy (Or.inr (Or.inl hne))
  have hxz : rightQuotient F (x * z) y = Phi (x * z) := by
    by_contra hne
    exact hy (Or.inr (Or.inr hne))
  calc
    Phi (x * z) = rightQuotient F (x * z) y := hxz.symm
    _ = rightQuotient F x (z * y) * rightQuotient F z y := by
          rw [← rightQuotient_mul_identity F x z y]
    _ = Phi x * Phi z := by
          rw [hx, hz]

/-- If the homomorphism test passes at `(x,y)`, the right quotient equals `F x`. -/
theorem rightQuotient_eq_self_of_no_homFailure [Group A] [Group G]
    (F : A → G) (x y : A) (h : ¬ homFailure F (x, y)) :
    rightQuotient F x y = F x := by
  have hpass : F (x * y) = F x * F y := by
    have hnot := not_not.mp h
    simpa [homFailure] using hnot
  simp [rightQuotient, hpass, mul_assoc]

/--
If `F` fails the homomorphism test with probability at most `ε` and each `R_x` differs from
`Phi x` with probability at most `η`, then `F` differs from `Phi` with probability at most `ε + η`.
-/
theorem map_close_of_rightQuotient_close
    [Group A] [Fintype A] [Nonempty A] [Group G]
    (F : A → G) (Phi : A → G) {ε η : ℝ}
    (hfail : Probability.eventProb (homFailure F) ≤ ε)
    (hclose :
      ∀ x : A,
        Probability.eventProb (fun y : A => rightQuotient F x y ≠ Phi x) ≤ η) :
    Probability.eventProb (fun x : A => F x ≠ Phi x) ≤ ε + η := by
  classical
  let BadF : A → Prop := fun x => F x ≠ Phi x
  let BadPair : A × A → Prop :=
    fun sample =>
      homFailure F sample ∨ rightQuotient F sample.1 sample.2 ≠ Phi sample.1
  have hsubset :
      ∀ sample : A × A, BadF sample.1 → BadPair sample := by
    intro sample hbad
    by_cases hhom : homFailure F sample
    · exact Or.inl hhom
    · exact Or.inr (by
        have hquot :=
          rightQuotient_eq_self_of_no_homFailure F sample.1 sample.2 hhom
        rw [hquot]
        exact hbad)
  have hfst :
      Probability.eventProb (fun sample : A × A => BadF sample.1) =
        Probability.eventProb BadF :=
    eventProb_prod_fst_eq BadF
  have hpair_mono :
      Probability.eventProb (fun sample : A × A => BadF sample.1) ≤
        Probability.eventProb BadPair :=
    Probability.eventProb_mono hsubset
  have hor :
      Probability.eventProb BadPair ≤
        Probability.eventProb (homFailure F) +
          Probability.eventProb
            (fun sample : A × A =>
              rightQuotient F sample.1 sample.2 ≠ Phi sample.1) := by
    exact Probability.eventProb_or_le
      (homFailure F)
      (fun sample : A × A => rightQuotient F sample.1 sample.2 ≠ Phi sample.1)
  have hright :
      Probability.eventProb
          (fun sample : A × A =>
            rightQuotient F sample.1 sample.2 ≠ Phi sample.1) ≤ η :=
    Probability.eventProb_prod_le_of_right_fiber_bound
      (fun sample : A × A =>
        rightQuotient F sample.1 sample.2 ≠ Phi sample.1)
      hclose
  calc
    Probability.eventProb BadF
        = Probability.eventProb (fun sample : A × A => BadF sample.1) := hfst.symm
    _ ≤ Probability.eventProb BadPair := hpair_mono
    _ ≤ Probability.eventProb (homFailure F) +
        Probability.eventProb
          (fun sample : A × A =>
            rightQuotient F sample.1 sample.2 ≠ Phi sample.1) := hor
    _ ≤ ε + η := by
          nlinarith

/--
BLR stability for finite groups: if the homomorphism test rejects `F` with probability at most `ε`
and `6ε < 1`, then there is a homomorphism `Phi` with `F x ≠ Phi x` on at most a `3ε` fraction
of `A`.
-/
theorem exists_hom_close_of_homFailure_le
    [Group A] [Fintype A] [Nonempty A]
    [Group G] [Fintype G] [Nonempty G] [DecidableEq G]
    (F : A → G) {ε : ℝ}
    (hfail : Probability.eventProb (homFailure F) ≤ ε)
    (hsmall : 6 * ε < 1) :
    ∃ Phi : A → G,
      (∀ x z : A, Phi (x * z) = Phi x * Phi z) ∧
        Probability.eventProb (fun x : A => F x ≠ Phi x) ≤ 3 * ε := by
  rcases exists_rightQuotient_plurality_function_close F hfail with ⟨Phi, hPhi⟩
  refine ⟨Phi, ?_, ?_⟩
  · apply rightQuotient_plurality_is_hom F Phi hPhi
    nlinarith
  · have hclose := map_close_of_rightQuotient_close
      (F := F) (Phi := Phi) (ε := ε) (η := 2 * ε) hfail hPhi
    nlinarith

end ApproxHomomorphism

end

end Grassmann.Affine
