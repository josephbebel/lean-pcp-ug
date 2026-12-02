import Boolean.FiniteGroup.Cayley
import UniqueGames.GrassmannAgreement.LocalMajorityConsistency

/-!
# The Blum–Luby–Rubinfeld linearity test over `F₂`

For a function `A : X → F₂` on a finite `F₂`-module, the BLR test picks `x, y` uniformly and
accepts when `A x + A y = A (x + y)`. This file proves the Fourier-analytic soundness bound of
Bellare, Coppersmith, Håstad, Kiwi and Sudan: if the test accepts with probability at least
`1 - δ`, then `A` agrees with some linear functional on at least a `1 - δ` fraction of `X`
(`blr_linear_close_of_high_acceptance_F2`).

The proof writes the signed acceptance `2 · acceptance - 1` as the cubic Fourier moment
`∑ₐ σ̂(a)³` of the sign function `σ = (-1)^A` (`blrSignedCorrelationF2_eq_sum_fourierCoeff_cube`),
bounds it by the largest coefficient using Parseval, and identifies agreement with a character as
`(1 + σ̂(a)) / 2` (`f2LinearCloseMass_eq_half_add_fourierCoeff`). Characters are taken with
respect to a nondegenerate pairing `B : Pairing X`. The result is used in
`UniqueGames.GrassmannAgreement.Plane.DecodeCompositionF2`.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open Boolean

section Avg

lemma finiteAvg_const_mul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    Probability.avg (fun a => c * f a) = c * Probability.avg f := by
  have hcomm :
      (fun a => c * f a) = fun a => f a * c := by
    funext a
    ring
  rw [hcomm, finiteAvg_mul_const]
  ring

lemma finiteAvg_affine {α : Type*} [Fintype α] [Nonempty α]
    (c d : ℝ) (f : α → ℝ) :
    Probability.avg (fun a => c * f a + d) = c * Probability.avg f + d := by
  rw [finiteAvg_add, finiteAvg_const_mul, finiteAvg_const]

lemma avg_pm_one_eq_two_mul_indicator_sub_one
    {α : Type*} [Fintype α] [Nonempty α]
    (P : α → Prop) [DecidablePred P] :
    Probability.avg (fun a => if P a then (1 : ℝ) else -1) =
      2 * Probability.avg (fun a => if P a then (1 : ℝ) else 0) - 1 := by
  calc
    Probability.avg (fun a => if P a then (1 : ℝ) else -1)
        =
      Probability.avg (fun a => 2 * (if P a then (1 : ℝ) else 0) + (-1)) := by
        apply Probability.avg_eq_of_const
        intro a
        by_cases ha : P a <;> norm_num [ha]
    _ = 2 * Probability.avg (fun a => if P a then (1 : ℝ) else 0) - 1 := by
        rw [finiteAvg_affine]
        ring

end Avg

section Signs

lemma signF2_mul_eq_indicator_eq (a b : F2) :
    signF2 a * signF2 b = if a = b then (1 : ℝ) else -1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
      simp [signF2]

lemma signF2_sq (a : F2) :
    signF2 a ^ 2 = (1 : ℝ) := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp [signF2]

lemma signF2_mul_mul_eq_blr_indicator (a b c : F2) :
    signF2 a * signF2 b * signF2 c =
      if a + b = c then (1 : ℝ) else -1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
        simp [signF2, CharTwo.add_self_eq_zero]

end Signs

/-- The BLR acceptance probability of `A : X → F₂`: the probability over uniform `x, y : X` that
`A x + A y = A (x + y)`. -/
def blrAcceptanceF2 {X : Type*} [AddCommGroup X] [Fintype X]
    (A : X → F2) : ℝ :=
  Probability.avg fun x : X =>
    Probability.avg fun y : X =>
      if A x + A y = A (x + y) then (1 : ℝ) else 0

/-- The signed BLR correlation `𝔼_{x,y} σ(x) σ(y) σ(x + y)` of `A`, where `σ = signF2 ∘ A`; it
equals `2 * acceptance - 1` (`blrSignedCorrelationF2_eq_two_mul_acceptance_sub_one`). -/
def blrSignedCorrelationF2 {X : Type*} [AddCommGroup X] [Fintype X]
    (A : X → F2) : ℝ :=
  Probability.avg fun x : X =>
    Probability.avg fun y : X =>
      signF2 (A x) * signF2 (A y) * signF2 (A (x + y))

/-- The fraction of points `x : X` at which `A x` agrees with the linear functional `F`. -/
def f2LinearCloseMass {X : Type*} [AddCommGroup X] [Fintype X] [Module F2 X]
    (A : X → F2) (F : X →ₗ[F2] F2) : ℝ :=
  Probability.avg fun x : X => if A x = F x then (1 : ℝ) else 0

/-- Signed BLR correlation is `2 * acceptance - 1`. -/
theorem blrSignedCorrelationF2_eq_two_mul_acceptance_sub_one
    {X : Type*} [AddCommGroup X] [Fintype X] [Nonempty X]
    (A : X → F2) :
    blrSignedCorrelationF2 A = 2 * blrAcceptanceF2 A - 1 := by
  unfold blrSignedCorrelationF2 blrAcceptanceF2
  calc
    Probability.avg (fun x : X =>
      Probability.avg (fun y : X =>
        signF2 (A x) * signF2 (A y) * signF2 (A (x + y))))
        =
      Probability.avg (fun x : X =>
        Probability.avg (fun y : X =>
          if A x + A y = A (x + y) then (1 : ℝ) else -1)) := by
        apply Probability.avg_eq_of_const
        intro x
        apply Probability.avg_eq_of_const
        intro y
        exact signF2_mul_mul_eq_blr_indicator (A x) (A y) (A (x + y))
    _ =
      Probability.avg (fun x : X =>
        2 * Probability.avg (fun y : X =>
          if A x + A y = A (x + y) then (1 : ℝ) else 0) - 1) := by
        apply Probability.avg_eq_of_const
        intro x
        exact avg_pm_one_eq_two_mul_indicator_sub_one
          (fun y : X => A x + A y = A (x + y))
    _ =
      2 * Probability.avg (fun x : X =>
        Probability.avg (fun y : X =>
          if A x + A y = A (x + y) then (1 : ℝ) else 0)) - 1 := by
        have h :=
          finiteAvg_affine (α := X) (c := 2) (d := -1)
            (fun x : X =>
              Probability.avg (fun y : X =>
                if A x + A y = A (x + y) then (1 : ℝ) else 0))
        simpa [sub_eq_add_neg] using h

/-- A BLR acceptance lower bound gives the corresponding signed-correlation lower bound. -/
theorem one_sub_two_mul_le_blrSignedCorrelationF2_of_acceptance
    {X : Type*} [AddCommGroup X] [Fintype X] [Nonempty X]
    (A : X → F2) {δ : ℝ}
    (hlin : 1 - δ ≤ blrAcceptanceF2 A) :
    1 - 2 * δ ≤ blrSignedCorrelationF2 A := by
  rw [blrSignedCorrelationF2_eq_two_mul_acceptance_sub_one]
  nlinarith

/-- The signed BLR correlation is the cubic Fourier moment. -/
theorem blrSignedCorrelationF2_eq_sum_fourierCoeff_cube
    {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] [Module F2 X]
    (B : Pairing X) (hB : B.flip.Nondegenerate)
    (A : X → F2) :
    blrSignedCorrelationF2 A =
      ∑ a : X, (fourierCoeff (B := B) (fun x : X => signF2 (A x)) a) ^ 3 := by
  classical
  have : Nonempty X := ⟨0⟩
  let σ : X → ℝ := fun x => signF2 (A x)
  let coeff : X → ℝ := fun a => fourierCoeff (B := B) σ a
  have hinv : ∀ z : X, σ z = ∑ a : X, coeff a * chi B a z := by
    intro z
    simpa [coeff] using fourierInversion (B := B) hB σ z
  have hterm :
      ∀ a : X,
        Probability.avg (fun x : X =>
          Probability.avg (fun y : X =>
            coeff a * ((σ x * chi B a x) * (σ y * chi B a y)))) =
          coeff a ^ 3 := by
    intro a
    have hinner :
        ∀ x : X,
          Probability.avg (fun y : X =>
            coeff a * ((σ x * chi B a x) * (σ y * chi B a y))) =
            (coeff a * (σ x * chi B a x)) * coeff a := by
      intro x
      calc
        Probability.avg (fun y : X =>
          coeff a * ((σ x * chi B a x) * (σ y * chi B a y)))
            =
          Probability.avg (fun y : X =>
            (coeff a * (σ x * chi B a x)) * (σ y * chi B a y)) := by
            apply Probability.avg_eq_of_const
            intro y
            ring
        _ =
          (coeff a * (σ x * chi B a x)) *
            Probability.avg (fun y : X => σ y * chi B a y) := by
            rw [finiteAvg_const_mul]
        _ = (coeff a * (σ x * chi B a x)) * coeff a := by
            rfl
    calc
      Probability.avg (fun x : X =>
        Probability.avg (fun y : X =>
          coeff a * ((σ x * chi B a x) * (σ y * chi B a y))))
          =
        Probability.avg (fun x : X =>
          (coeff a * (σ x * chi B a x)) * coeff a) := by
          apply Probability.avg_eq_of_const
          intro x
          exact hinner x
      _ =
        Probability.avg (fun x : X =>
          (coeff a * coeff a) * (σ x * chi B a x)) := by
          apply Probability.avg_eq_of_const
          intro x
          ring
      _ =
        (coeff a * coeff a) *
          Probability.avg (fun x : X => σ x * chi B a x) := by
          rw [finiteAvg_const_mul]
      _ = coeff a ^ 3 := by
          change coeff a * coeff a * coeff a = coeff a ^ 3
          ring
  unfold blrSignedCorrelationF2
  calc
    Probability.avg (fun x : X =>
      Probability.avg (fun y : X =>
        signF2 (A x) * signF2 (A y) * signF2 (A (x + y))))
        =
      Probability.avg (fun x : X =>
        Probability.avg (fun y : X =>
          σ x * σ y * σ (x + y))) := by
        rfl
    _ =
      Probability.avg (fun x : X =>
        Probability.avg (fun y : X =>
          σ x * σ y * (∑ a : X, coeff a * chi B a (x + y)))) := by
        apply Probability.avg_eq_of_const
        intro x
        apply Probability.avg_eq_of_const
        intro y
        rw [hinv (x + y)]
    _ =
      Probability.avg (fun x : X =>
        Probability.avg (fun y : X =>
          ∑ a : X, coeff a * ((σ x * chi B a x) * (σ y * chi B a y)))) := by
        apply Probability.avg_eq_of_const
        intro x
        apply Probability.avg_eq_of_const
        intro y
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _ha
        have hchi : chi B a (x + y) = chi B a x * chi B a y :=
          chi_add_right (B := B) a x y
        rw [hchi]
        ring
    _ =
      Probability.avg (fun x : X =>
        ∑ a : X,
          Probability.avg (fun y : X =>
            coeff a * ((σ x * chi B a x) * (σ y * chi B a y)))) := by
        apply Probability.avg_eq_of_const
        intro x
        exact avg_sum
          (g := fun y a : X =>
            coeff a * ((σ x * chi B a x) * (σ y * chi B a y)))
    _ =
      ∑ a : X,
        Probability.avg (fun x : X =>
          Probability.avg (fun y : X =>
            coeff a * ((σ x * chi B a x) * (σ y * chi B a y)))) := by
        exact avg_sum
          (g := fun x a : X =>
            Probability.avg (fun y : X =>
              coeff a * ((σ x * chi B a x) * (σ y * chi B a y))))
    _ = ∑ a : X, coeff a ^ 3 := by
        apply Finset.sum_congr rfl
        intro a _ha
        exact hterm a
    _ =
      ∑ a : X, (fourierCoeff (B := B) (fun x : X => signF2 (A x)) a) ^ 3 := by
        rfl

lemma signF2_mul_chi_eq_indicator_linear_eq
    {X : Type*} [AddCommGroup X] [Module F2 X]
    (B : Pairing X) (A : X → F2) (a x : X) :
    signF2 (A x) * chi B a x =
      if A x = B a x then (1 : ℝ) else -1 := by
  rw [chi_eq_signF2]
  exact signF2_mul_eq_indicator_eq (A x) (B a x)

/--
Agreement with a Fourier character is exactly half of one plus the corresponding Fourier
coefficient of the sign function.
-/
theorem f2LinearCloseMass_eq_half_add_fourierCoeff
    {X : Type*} [AddCommGroup X] [Fintype X] [Nonempty X] [Module F2 X]
    (B : Pairing X) (A : X → F2) (a : X) :
    f2LinearCloseMass A (B a) =
      (1 + fourierCoeff (B := B) (fun x : X => signF2 (A x)) a) / 2 := by
  have hfour :
      fourierCoeff (B := B) (fun x : X => signF2 (A x)) a =
        2 * f2LinearCloseMass A (B a) - 1 := by
    unfold fourierCoeff avg f2LinearCloseMass
    calc
      Probability.avg (fun x : X => signF2 (A x) * chi B a x)
          =
        Probability.avg (fun x : X => if A x = B a x then (1 : ℝ) else -1) := by
          apply Probability.avg_eq_of_const
          intro x
          exact signF2_mul_chi_eq_indicator_linear_eq B A a x
      _ = 2 * Probability.avg (fun x : X => if A x = B a x then (1 : ℝ) else 0) - 1 := by
          exact avg_pm_one_eq_two_mul_indicator_sub_one (fun x : X => A x = B a x)
  nlinarith

/--
If the cubic Fourier moment of the sign function is at least `1 - 2δ`, then the tested function
is `δ`-close to some linear character from the nondegenerate pairing.
-/
theorem blr_linear_close_of_fourier_cubic_lower_bound_F2
    {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] [Module F2 X]
    (B : Pairing X) (hB : B.flip.Nondegenerate)
    (A : X → F2) {δ : ℝ}
    (hcubic :
      1 - 2 * δ ≤
        ∑ a : X, (fourierCoeff (B := B) (fun x : X => signF2 (A x)) a) ^ 3) :
    ∃ F : X →ₗ[F2] F2,
      1 - δ ≤ f2LinearCloseMass A F := by
  classical
  have : Nonempty X := ⟨0⟩
  let σ : X → ℝ := fun x => signF2 (A x)
  let coeff : X → ℝ := fun a => fourierCoeff (B := B) σ a
  obtain ⟨a, _ha_mem, ha_max⟩ :=
    Finset.exists_max_image
      (s := (Finset.univ : Finset X)) (f := coeff) (h := Finset.univ_nonempty)
  have hcoeff_le : ∀ b : X, coeff b ≤ coeff a := by
    intro b
    exact ha_max b (Finset.mem_univ b)
  have hsigma_l2 : l2sq σ = 1 := by
    unfold l2sq ip avg σ
    calc
      Probability.avg (fun x : X => signF2 (A x) * signF2 (A x))
          =
        Probability.avg (fun _ : X => (1 : ℝ)) := by
          apply Probability.avg_eq_of_const
          intro x
          have hsq := signF2_sq (A x)
          nlinarith
      _ = 1 := finiteAvg_const 1
  have hparseval :
      ∑ b : X, coeff b ^ 2 = 1 := by
    have hp := parseval (B := B) hB σ
    nlinarith
  have hcube_le_sum :
      (∑ b : X, coeff b ^ 3) ≤ ∑ b : X, coeff a * coeff b ^ 2 := by
    apply Finset.sum_le_sum
    intro b _hb
    have hb_sq_nonneg : 0 ≤ coeff b ^ 2 := sq_nonneg (coeff b)
    have hb := mul_le_mul_of_nonneg_right (hcoeff_le b) hb_sq_nonneg
    nlinarith
  have hsum_factor :
      (∑ b : X, coeff a * coeff b ^ 2) =
        coeff a * (∑ b : X, coeff b ^ 2) := by
    simpa using
      (Finset.mul_sum (s := (Finset.univ : Finset X))
        (f := fun b : X => coeff b ^ 2) (a := coeff a)).symm
  have hcube_le :
      (∑ b : X, coeff b ^ 3) ≤ coeff a * (∑ b : X, coeff b ^ 2) := by
    rw [← hsum_factor]
    exact hcube_le_sum
  have hcube_le_a :
      (∑ b : X, coeff b ^ 3) ≤ coeff a := by
    calc
      (∑ b : X, coeff b ^ 3) ≤ coeff a * (∑ b : X, coeff b ^ 2) := hcube_le
      _ = coeff a * 1 := by rw [hparseval]
      _ = coeff a := by ring
  have hlarge : 1 - 2 * δ ≤ coeff a := by
    have hcubic' : 1 - 2 * δ ≤ ∑ b : X, coeff b ^ 3 := by
      simpa [coeff, σ] using hcubic
    exact le_trans hcubic' hcube_le_a
  refine ⟨B a, ?_⟩
  have hclose := f2LinearCloseMass_eq_half_add_fourierCoeff B A a
  unfold coeff σ at hlarge
  nlinarith

/--
Soundness of the BLR test over a finite `F₂`-module: if `A` passes with probability at least
`1 - δ`, then some linear functional `F : X →ₗ[F₂] F₂` agrees with `A` on at least a `1 - δ`
fraction of `X`.

The pairing `B` (assumed nondegenerate) supplies the Fourier characters used in the proof.
-/
theorem blr_linear_close_of_high_acceptance_F2
    {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] [Module F2 X]
    (B : Pairing X) (hB : B.flip.Nondegenerate)
    (A : X → F2) {δ : ℝ}
    (hlin : 1 - δ ≤ blrAcceptanceF2 A) :
    ∃ F : X →ₗ[F2] F2,
      1 - δ ≤ f2LinearCloseMass A F := by
  classical
  have : Nonempty X := ⟨0⟩
  have hcorr : 1 - 2 * δ ≤ blrSignedCorrelationF2 A :=
    one_sub_two_mul_le_blrSignedCorrelationF2_of_acceptance A hlin
  have hcubic :
      1 - 2 * δ ≤
        ∑ a : X, (fourierCoeff (B := B) (fun x : X => signF2 (A x)) a) ^ 3 := by
    rwa [blrSignedCorrelationF2_eq_sum_fourierCoeff_cube B hB A] at hcorr
  exact blr_linear_close_of_fourier_cubic_lower_bound_F2 B hB A hcubic

end GrassmannAgreement

end

end
end UniqueGames
