import Grassmann.Pseudorandom.ThreeWise.FourierBound
import Grassmann.Pseudorandom.Average.Nested

/-!
# Fourier expansion for the three-wise normal form

This file formalizes the line in TR18-006 Section 4.2 where the
normal-form average over `w,y,z` is expanded in the Fourier basis and the
orthogonality of the independent variables leaves the convolution
`∑_{T,W,P,Q} \hat h(W,T,P)\hat h(W,T,Q)\hat h(T,P,Q)`.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace ThreeWiseScalar


open scoped BigOperators
open Boolean

universe u

/--
A constant multiple of a pair of tuple characters averages to the same constant
times the Kronecker delta of the two frequency tuples.
-/
theorem avg_const_mul_hCharacter_mul_eq_if
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B) (c : ℝ) (S T : ι → V) :
    Probability.avg (fun x : HVertex ι V => c * (hCharacter B S x * hCharacter B T x)) =
      c * if S = T then 1 else 0 := by
  rw [Probability.avg_mul_left]
  rw [avg_hCharacter_mul_eq_if_eq B hB S T]

/-- Appending an empty frequency and point prefix does not change a tuple character. -/
theorem hCharacter_append_empty_left {q : ℕ} {V : Type u}
    [AddCommGroup V] [Module F2 V] (B : Pairing V)
    (E : Fin 0 → V) (T : Fin q → V) (x : HVertex (Fin 0) V)
    (y : HVertex (Fin q) V) :
    hCharacter B (Fin.append E T) (Fin.append x y) = hCharacter B T y := by
  rw [hCharacter_append]
  have hE : hCharacter B E x = 1 := by
    unfold hCharacter
    simp
  simp [hE]

/--
Fourier inversion on a tuple split as a prefix and a tail, with the frequency
sum reindexed by the same `Fin.append` coordinates.
-/
theorem fourierExpansion_append_two
    {t q : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin (t + q)) V → ℝ)
    (x : HVertex (Fin t) V) (y : HVertex (Fin q) V) :
    F (Fin.append x y) =
      ∑ A : Fin t → V, ∑ T : Fin q → V,
        fourierCoeff B F (Fin.append A T) *
          hCharacter B (Fin.append A T) (Fin.append x y) := by
  rw [← congr_fun (hCharacterCombination_fourierCoeff_eq B hB F) (Fin.append x y)]
  unfold hCharacterCombination
  exact (sum_finAppend_eq_sum (fun S : Fin (t + q) → V =>
    fourierCoeff B F S * hCharacter B S (Fin.append x y))).symm

/--
Fourier inversion on a tuple split into the three coordinate blocks used for
the first two TR18-006 Section 4.2 normal-form factors.
-/
theorem fourierExpansion_append_three
    {t p q : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin (t + (p + q))) V → ℝ)
    (x : HVertex (Fin t) V) (y : HVertex (Fin p) V) (z : HVertex (Fin q) V) :
    F (Fin.append x (Fin.append y z)) =
      ∑ A : Fin t → V, ∑ P : Fin p → V, ∑ Q : Fin q → V,
        fourierCoeff B F (Fin.append A (Fin.append P Q)) *
          hCharacter B (Fin.append A (Fin.append P Q))
            (Fin.append x (Fin.append y z)) := by
  rw [fourierExpansion_append_two B hB F x (Fin.append y z)]
  apply Finset.sum_congr rfl
  intro A _
  exact (sum_finAppend_eq_sum (fun S : Fin (p + q) → V =>
    fourierCoeff B F (Fin.append A S) *
      hCharacter B (Fin.append A S) (Fin.append x (Fin.append y z)))).symm

/--
Fourier inversion for the third TR18-006 Section 4.2 normal-form factor, whose
paper coordinates keep an explicit empty prefix before the `T,P,Q` blocks.
-/
theorem fourierExpansion_empty_append_three
    {p q r : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin (0 + (p + (q + r)))) V → ℝ)
    (y : HVertex (Fin p) V) (z : HVertex (Fin q) V) (u : HVertex (Fin r) V) :
    F (Fin.append (fun i : Fin 0 => Fin.elim0 i)
        (Fin.append y (Fin.append z u))) =
      ∑ P : Fin p → V, ∑ Q : Fin q → V, ∑ R : Fin r → V,
        fourierCoeff B F
            (Fin.append (fun i : Fin 0 => Fin.elim0 i)
              (Fin.append P (Fin.append Q R))) *
          hCharacter B
            (Fin.append (fun i : Fin 0 => Fin.elim0 i)
              (Fin.append P (Fin.append Q R)))
            (Fin.append (fun i : Fin 0 => Fin.elim0 i)
              (Fin.append y (Fin.append z u))) := by
  let E : Fin 0 → V := fun i => Fin.elim0 i
  rw [← congr_fun (hCharacterCombination_fourierCoeff_eq B hB F)
    (Fin.append E (Fin.append y (Fin.append z u)))]
  unfold hCharacterCombination
  rw [← sum_finAppend_empty_left_eq_sum E (fun S : Fin (0 + (p + (q + r))) → V =>
    fourierCoeff B F S *
      hCharacter B S (Fin.append E (Fin.append y (Fin.append z u))))]
  rw [← sum_finAppend_eq_sum (fun S : Fin (p + (q + r)) → V =>
    fourierCoeff B F (Fin.append E S) *
      hCharacter B (Fin.append E S) (Fin.append E (Fin.append y (Fin.append z u))))]
  apply Finset.sum_congr rfl
  intro P _
  exact (sum_finAppend_eq_sum (fun S : Fin (q + r) → V =>
    fourierCoeff B F (Fin.append E (Fin.append P S)) *
      hCharacter B (Fin.append E (Fin.append P S))
        (Fin.append E (Fin.append y (Fin.append z u))))).symm

/--
Algebraic expansion of the product of the three Fourier sums appearing in the
three-wise normal form into a single nine-frequency sum.
-/
theorem threewise_sum_product_expand
    {W T P : Type*} [Fintype W] [Fintype T] [Fintype P]
    (a : W → T → P → ℝ) (c : T → P → P → ℝ)
    (χ₁ : W → T → P → ℝ) (χ₂ : W → T → P → ℝ) (χ₃ : T → P → P → ℝ) :
    (∑ W₁ : W, ∑ T₁ : T, ∑ P₁ : P, a W₁ T₁ P₁ * χ₁ W₁ T₁ P₁) *
        (∑ W₂ : W, ∑ T₂ : T, ∑ Q₂ : P, a W₂ T₂ Q₂ * χ₂ W₂ T₂ Q₂) *
          (∑ T₃ : T, ∑ P₃ : P, ∑ Q₃ : P, c T₃ P₃ Q₃ * χ₃ T₃ P₃ Q₃) =
      ∑ T₃ : T, ∑ P₃ : P, ∑ Q₃ : P, ∑ W₂ : W, ∑ T₂ : T, ∑ Q₂ : P,
        ∑ W₁ : W, ∑ T₁ : T, ∑ P₁ : P,
          a W₁ T₁ P₁ * a W₂ T₂ Q₂ * c T₃ P₃ Q₃ *
            (χ₁ W₁ T₁ P₁ * χ₂ W₂ T₂ Q₂ * χ₃ T₃ P₃ Q₃) := by
  classical
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T₃ _
  apply Finset.sum_congr rfl
  intro P₃ _
  apply Finset.sum_congr rfl
  intro Q₃ _
  apply Finset.sum_congr rfl
  intro W₂ _
  apply Finset.sum_congr rfl
  intro T₂ _
  apply Finset.sum_congr rfl
  intro Q₂ _
  apply Finset.sum_congr rfl
  intro W₁ _
  apply Finset.sum_congr rfl
  intro T₁ _
  apply Finset.sum_congr rfl
  intro P₁ _
  ring

/--
The character-orthogonality calculation behind the three-wise Fourier
convolution in TR18-006 Section 4.2.

The third factor contains the `y + z` block; `hCharacter_add_right` splits it
into a `y` character and a `z` character, and the five independent averages
force the displayed frequency equalities.
-/
theorem avg_threewise_character_product_eq_indicator
    {n m : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (W₁ W₂ : Fin m → V) (T₁ T₂ T₃ : Fin n → V)
    (P₁ P₃ Q₂ Q₃ : Fin m → V) :
    Probability.avg (fun w : HVertex (Fin m) V =>
      Probability.avg (fun y : HVertex (Fin n) V =>
        Probability.avg (fun p : HVertex (Fin m) V =>
          Probability.avg (fun z : HVertex (Fin n) V =>
            Probability.avg (fun q : HVertex (Fin m) V =>
              hCharacter B W₁ w * hCharacter B T₁ y * hCharacter B P₁ p *
                hCharacter B W₂ w * hCharacter B T₂ z * hCharacter B Q₂ q *
                  hCharacter B T₃ (fun j => y j + z j) *
                    hCharacter B P₃ p * hCharacter B Q₃ q))))) =
      (if W₁ = W₂ then 1 else 0) *
        (if T₁ = T₃ then 1 else 0) *
          (if P₁ = P₃ then 1 else 0) *
            (if T₂ = T₃ then 1 else 0) *
              (if Q₂ = Q₃ then 1 else 0) := by
  classical
  have : Nonempty (HVertex (Fin m) V) := ⟨fun _ => 0⟩
  have : Nonempty (HVertex (Fin n) V) := ⟨fun _ => 0⟩
  simp_rw [hCharacter_add_right B T₃]
  calc
    Probability.avg (fun w : HVertex (Fin m) V =>
      Probability.avg (fun y : HVertex (Fin n) V =>
        Probability.avg (fun p : HVertex (Fin m) V =>
          Probability.avg (fun z : HVertex (Fin n) V =>
            Probability.avg (fun q : HVertex (Fin m) V =>
              hCharacter B W₁ w * hCharacter B T₁ y * hCharacter B P₁ p *
                hCharacter B W₂ w * hCharacter B T₂ z * hCharacter B Q₂ q *
                  (hCharacter B T₃ y * hCharacter B T₃ z) *
                    hCharacter B P₃ p * hCharacter B Q₃ q)))))
        =
      Probability.avg (fun w : HVertex (Fin m) V =>
        Probability.avg (fun y : HVertex (Fin n) V =>
          Probability.avg (fun p : HVertex (Fin m) V =>
            Probability.avg (fun z : HVertex (Fin n) V =>
              (hCharacter B W₁ w * hCharacter B T₁ y * hCharacter B P₁ p *
                hCharacter B W₂ w * hCharacter B T₂ z *
                  (hCharacter B T₃ y * hCharacter B T₃ z) *
                    hCharacter B P₃ p) *
                (if Q₂ = Q₃ then 1 else 0))))) := by
          apply Probability.avg_eq_of_const
          intro w
          apply Probability.avg_eq_of_const
          intro y
          apply Probability.avg_eq_of_const
          intro p
          apply Probability.avg_eq_of_const
          intro z
          calc
            Probability.avg (fun q : HVertex (Fin m) V =>
              hCharacter B W₁ w * hCharacter B T₁ y * hCharacter B P₁ p *
                hCharacter B W₂ w * hCharacter B T₂ z * hCharacter B Q₂ q *
                  (hCharacter B T₃ y * hCharacter B T₃ z) *
                    hCharacter B P₃ p * hCharacter B Q₃ q)
                =
              Probability.avg (fun q : HVertex (Fin m) V =>
                (hCharacter B W₁ w * hCharacter B T₁ y * hCharacter B P₁ p *
                  hCharacter B W₂ w * hCharacter B T₂ z *
                    (hCharacter B T₃ y * hCharacter B T₃ z) *
                      hCharacter B P₃ p) *
                  (hCharacter B Q₂ q * hCharacter B Q₃ q)) := by
                apply Probability.avg_eq_of_const
                intro q
                ring
            _ =
              (hCharacter B W₁ w * hCharacter B T₁ y * hCharacter B P₁ p *
                hCharacter B W₂ w * hCharacter B T₂ z *
                  (hCharacter B T₃ y * hCharacter B T₃ z) *
                    hCharacter B P₃ p) *
                (if Q₂ = Q₃ then 1 else 0) := by
                rw [avg_const_mul_hCharacter_mul_eq_if B hB]
    _ =
      Probability.avg (fun w : HVertex (Fin m) V =>
        Probability.avg (fun y : HVertex (Fin n) V =>
          Probability.avg (fun p : HVertex (Fin m) V =>
            (hCharacter B W₁ w * hCharacter B T₁ y * hCharacter B P₁ p *
              hCharacter B W₂ w * hCharacter B T₃ y * hCharacter B P₃ p) *
              (if T₂ = T₃ then 1 else 0) *
                (if Q₂ = Q₃ then 1 else 0)))) := by
          apply Probability.avg_eq_of_const
          intro w
          apply Probability.avg_eq_of_const
          intro y
          apply Probability.avg_eq_of_const
          intro p
          calc
            Probability.avg (fun z : HVertex (Fin n) V =>
              (hCharacter B W₁ w * hCharacter B T₁ y * hCharacter B P₁ p *
                hCharacter B W₂ w * hCharacter B T₂ z *
                  (hCharacter B T₃ y * hCharacter B T₃ z) *
                    hCharacter B P₃ p) *
                (if Q₂ = Q₃ then 1 else 0))
                =
              Probability.avg (fun z : HVertex (Fin n) V =>
                (hCharacter B W₁ w * hCharacter B T₁ y * hCharacter B P₁ p *
                  hCharacter B W₂ w * hCharacter B T₃ y * hCharacter B P₃ p *
                    (if Q₂ = Q₃ then 1 else 0)) *
                  (hCharacter B T₂ z * hCharacter B T₃ z)) := by
                apply Probability.avg_eq_of_const
                intro z
                ring
            _ =
              (hCharacter B W₁ w * hCharacter B T₁ y * hCharacter B P₁ p *
                hCharacter B W₂ w * hCharacter B T₃ y * hCharacter B P₃ p *
                  (if Q₂ = Q₃ then 1 else 0)) *
                (if T₂ = T₃ then 1 else 0) := by
                rw [avg_const_mul_hCharacter_mul_eq_if B hB]
            _ =
              (hCharacter B W₁ w * hCharacter B T₁ y * hCharacter B P₁ p *
                hCharacter B W₂ w * hCharacter B T₃ y * hCharacter B P₃ p) *
                (if T₂ = T₃ then 1 else 0) *
                  (if Q₂ = Q₃ then 1 else 0) := by
                ring
    _ =
      Probability.avg (fun w : HVertex (Fin m) V =>
        Probability.avg (fun y : HVertex (Fin n) V =>
          (hCharacter B W₁ w * hCharacter B T₁ y *
            hCharacter B W₂ w * hCharacter B T₃ y) *
            (if P₁ = P₃ then 1 else 0) *
              (if T₂ = T₃ then 1 else 0) *
                (if Q₂ = Q₃ then 1 else 0))) := by
          apply Probability.avg_eq_of_const
          intro w
          apply Probability.avg_eq_of_const
          intro y
          calc
            Probability.avg (fun p : HVertex (Fin m) V =>
              (hCharacter B W₁ w * hCharacter B T₁ y * hCharacter B P₁ p *
                hCharacter B W₂ w * hCharacter B T₃ y * hCharacter B P₃ p) *
                (if T₂ = T₃ then 1 else 0) *
                  (if Q₂ = Q₃ then 1 else 0))
                =
              Probability.avg (fun p : HVertex (Fin m) V =>
                (hCharacter B W₁ w * hCharacter B T₁ y *
                  hCharacter B W₂ w * hCharacter B T₃ y *
                    (if T₂ = T₃ then 1 else 0) *
                      (if Q₂ = Q₃ then 1 else 0)) *
                  (hCharacter B P₁ p * hCharacter B P₃ p)) := by
                apply Probability.avg_eq_of_const
                intro p
                ring
            _ =
              (hCharacter B W₁ w * hCharacter B T₁ y *
                hCharacter B W₂ w * hCharacter B T₃ y *
                  (if T₂ = T₃ then 1 else 0) *
                    (if Q₂ = Q₃ then 1 else 0)) *
                (if P₁ = P₃ then 1 else 0) := by
                rw [avg_const_mul_hCharacter_mul_eq_if B hB]
            _ =
              (hCharacter B W₁ w * hCharacter B T₁ y *
                hCharacter B W₂ w * hCharacter B T₃ y) *
                (if P₁ = P₃ then 1 else 0) *
                  (if T₂ = T₃ then 1 else 0) *
                    (if Q₂ = Q₃ then 1 else 0) := by
                ring
    _ =
      Probability.avg (fun w : HVertex (Fin m) V =>
        (hCharacter B W₁ w * hCharacter B W₂ w) *
          (if T₁ = T₃ then 1 else 0) *
            (if P₁ = P₃ then 1 else 0) *
              (if T₂ = T₃ then 1 else 0) *
                (if Q₂ = Q₃ then 1 else 0)) := by
          apply Probability.avg_eq_of_const
          intro w
          calc
            Probability.avg (fun y : HVertex (Fin n) V =>
              (hCharacter B W₁ w * hCharacter B T₁ y *
                hCharacter B W₂ w * hCharacter B T₃ y) *
                (if P₁ = P₃ then 1 else 0) *
                  (if T₂ = T₃ then 1 else 0) *
                    (if Q₂ = Q₃ then 1 else 0))
                =
              Probability.avg (fun y : HVertex (Fin n) V =>
                (hCharacter B W₁ w * hCharacter B W₂ w *
                  (if P₁ = P₃ then 1 else 0) *
                    (if T₂ = T₃ then 1 else 0) *
                      (if Q₂ = Q₃ then 1 else 0)) *
                  (hCharacter B T₁ y * hCharacter B T₃ y)) := by
                apply Probability.avg_eq_of_const
                intro y
                ring
            _ =
              (hCharacter B W₁ w * hCharacter B W₂ w *
                (if P₁ = P₃ then 1 else 0) *
                  (if T₂ = T₃ then 1 else 0) *
                    (if Q₂ = Q₃ then 1 else 0)) *
                (if T₁ = T₃ then 1 else 0) := by
                rw [avg_const_mul_hCharacter_mul_eq_if B hB]
            _ =
              (hCharacter B W₁ w * hCharacter B W₂ w) *
                (if T₁ = T₃ then 1 else 0) *
                  (if P₁ = P₃ then 1 else 0) *
                    (if T₂ = T₃ then 1 else 0) *
                      (if Q₂ = Q₃ then 1 else 0) := by
                ring
    _ =
      (if W₁ = W₂ then 1 else 0) *
        (if T₁ = T₃ then 1 else 0) *
          (if P₁ = P₃ then 1 else 0) *
            (if T₂ = T₃ then 1 else 0) *
              (if Q₂ = Q₃ then 1 else 0) := by
          calc
            Probability.avg (fun w : HVertex (Fin m) V =>
              (hCharacter B W₁ w * hCharacter B W₂ w) *
                (if T₁ = T₃ then 1 else 0) *
                  (if P₁ = P₃ then 1 else 0) *
                    (if T₂ = T₃ then 1 else 0) *
                      (if Q₂ = Q₃ then 1 else 0))
                =
              Probability.avg (fun w : HVertex (Fin m) V =>
                ((if T₁ = T₃ then 1 else 0) *
                  (if P₁ = P₃ then 1 else 0) *
                    (if T₂ = T₃ then 1 else 0) *
                      (if Q₂ = Q₃ then 1 else 0)) *
                  (hCharacter B W₁ w * hCharacter B W₂ w)) := by
                apply Probability.avg_eq_of_const
                intro w
                ring
            _ =
              ((if T₁ = T₃ then 1 else 0) *
                (if P₁ = P₃ then 1 else 0) *
                  (if T₂ = T₃ then 1 else 0) *
                    (if Q₂ = Q₃ then 1 else 0)) *
                (if W₁ = W₂ then 1 else 0) := by
                rw [avg_const_mul_hCharacter_mul_eq_if B hB]
            _ =
              (if W₁ = W₂ then 1 else 0) *
                (if T₁ = T₃ then 1 else 0) *
                  (if P₁ = P₃ then 1 else 0) *
                    (if T₂ = T₃ then 1 else 0) *
                      (if Q₂ = Q₃ then 1 else 0) := by
                ring

/--
The same orthogonality collapse in the appended-coordinate notation used by
Fourier inversion of the three Lemma 4.6 normal-form factors.
-/
theorem avg_threewise_appended_character_product_eq_indicator
    {n m : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (W₁ W₂ : Fin m → V) (T₁ T₂ T₃ : Fin n → V)
    (P₁ P₃ Q₂ Q₃ : Fin m → V) :
    Probability.avg (fun w : HVertex (Fin m) V =>
      Probability.avg (fun y : HVertex (Fin n) V =>
        Probability.avg (fun p : HVertex (Fin m) V =>
          Probability.avg (fun z : HVertex (Fin n) V =>
            Probability.avg (fun q : HVertex (Fin m) V =>
              hCharacter B (Fin.append W₁ (Fin.append T₁ P₁))
                  (Fin.append w (Fin.append y p)) *
                hCharacter B (Fin.append W₂ (Fin.append T₂ Q₂))
                  (Fin.append w (Fin.append z q)) *
                  hCharacter B
                    (Fin.append (fun i : Fin 0 => Fin.elim0 i)
                      (Fin.append T₃ (Fin.append P₃ Q₃)))
                    (Fin.append (fun i : Fin 0 => Fin.elim0 i)
                      (Fin.append (fun j => y j + z j) (Fin.append p q)))))))) =
      (if W₁ = W₂ then 1 else 0) *
        (if T₁ = T₃ then 1 else 0) *
          (if P₁ = P₃ then 1 else 0) *
            (if T₂ = T₃ then 1 else 0) *
              (if Q₂ = Q₃ then 1 else 0) := by
  classical
  have hbase :=
    avg_threewise_character_product_eq_indicator B hB W₁ W₂ T₁ T₂ T₃ P₁ P₃ Q₂ Q₃
  calc
    Probability.avg (fun w : HVertex (Fin m) V =>
      Probability.avg (fun y : HVertex (Fin n) V =>
        Probability.avg (fun p : HVertex (Fin m) V =>
          Probability.avg (fun z : HVertex (Fin n) V =>
            Probability.avg (fun q : HVertex (Fin m) V =>
              hCharacter B (Fin.append W₁ (Fin.append T₁ P₁))
                  (Fin.append w (Fin.append y p)) *
                hCharacter B (Fin.append W₂ (Fin.append T₂ Q₂))
                  (Fin.append w (Fin.append z q)) *
                  hCharacter B
                    (Fin.append (fun i : Fin 0 => Fin.elim0 i)
                      (Fin.append T₃ (Fin.append P₃ Q₃)))
                    (Fin.append (fun i : Fin 0 => Fin.elim0 i)
                      (Fin.append (fun j => y j + z j) (Fin.append p q))))))))
        =
      Probability.avg (fun w : HVertex (Fin m) V =>
        Probability.avg (fun y : HVertex (Fin n) V =>
          Probability.avg (fun p : HVertex (Fin m) V =>
            Probability.avg (fun z : HVertex (Fin n) V =>
              Probability.avg (fun q : HVertex (Fin m) V =>
                hCharacter B W₁ w * hCharacter B T₁ y * hCharacter B P₁ p *
                  hCharacter B W₂ w * hCharacter B T₂ z * hCharacter B Q₂ q *
                    hCharacter B T₃ (fun j => y j + z j) *
                      hCharacter B P₃ p * hCharacter B Q₃ q))))) := by
          apply Probability.avg_eq_of_const
          intro w
          apply Probability.avg_eq_of_const
          intro y
          apply Probability.avg_eq_of_const
          intro p
          apply Probability.avg_eq_of_const
          intro z
          apply Probability.avg_eq_of_const
          intro q
          rw [hCharacter_append_empty_left B
            (fun i : Fin 0 => Fin.elim0 i) (Fin.append T₃ (Fin.append P₃ Q₃))
            (fun i : Fin 0 => Fin.elim0 i)
            (Fin.append (fun j => y j + z j) (Fin.append p q))]
          simp [hCharacter_append]
          ring
    _ =
      (if W₁ = W₂ then 1 else 0) *
        (if T₁ = T₃ then 1 else 0) *
          (if P₁ = P₃ then 1 else 0) *
            (if T₂ = T₃ then 1 else 0) *
              (if Q₂ = Q₃ then 1 else 0) := hbase

/--
After the five independent character averages have produced Kronecker deltas,
the nine-frequency sum collapses to the four-frequency convolution.

This version keeps the surviving variables in the order naturally produced by
`simp`.
-/
theorem sum_threewise_indicator_mul_eq_convolution_simpOrder
    {W T P : Type*} [Fintype W] [Fintype T] [Fintype P]
    [DecidableEq W] [DecidableEq T] [DecidableEq P]
    (a : W → T → P → ℝ) (c : T → P → P → ℝ) :
    (∑ W₁ : W, ∑ T₁ : T, ∑ P₁ : P, ∑ W₂ : W, ∑ T₂ : T, ∑ Q₂ : P,
      ∑ T₃ : T, ∑ P₃ : P, ∑ Q₃ : P,
        a W₁ T₁ P₁ * a W₂ T₂ Q₂ * c T₃ P₃ Q₃ *
          (if W₁ = W₂ then 1 else 0) *
            (if T₁ = T₃ then 1 else 0) *
              (if P₁ = P₃ then 1 else 0) *
                (if T₂ = T₃ then 1 else 0) *
                  (if Q₂ = Q₃ then 1 else 0)) =
      ∑ W₀ : W, ∑ T₀ : T, ∑ P₀ : P, ∑ Q₀ : P,
        a W₀ T₀ P₀ * a W₀ T₀ Q₀ * c T₀ P₀ Q₀ := by
  classical
  simp

/--
Paper-order version of the delta-collapse:
`∑_{T,W,P,Q} \hat h(W,T,P)\hat h(W,T,Q)\hat h(T,P,Q)`.
-/
theorem sum_threewise_indicator_mul_eq_convolution
    {W T P : Type*} [Fintype W] [Fintype T] [Fintype P]
    [DecidableEq W] [DecidableEq T] [DecidableEq P]
    (a : W → T → P → ℝ) (c : T → P → P → ℝ) :
    (∑ W₁ : W, ∑ T₁ : T, ∑ P₁ : P, ∑ W₂ : W, ∑ T₂ : T, ∑ Q₂ : P,
      ∑ T₃ : T, ∑ P₃ : P, ∑ Q₃ : P,
        a W₁ T₁ P₁ * a W₂ T₂ Q₂ * c T₃ P₃ Q₃ *
          (if W₁ = W₂ then 1 else 0) *
            (if T₁ = T₃ then 1 else 0) *
              (if P₁ = P₃ then 1 else 0) *
                (if T₂ = T₃ then 1 else 0) *
                  (if Q₂ = Q₃ then 1 else 0)) =
      ∑ T₀ : T, ∑ W₀ : W, ∑ P₀ : P, ∑ Q₀ : P,
        a W₀ T₀ P₀ * a W₀ T₀ Q₀ * c T₀ P₀ Q₀ := by
  rw [sum_threewise_indicator_mul_eq_convolution_simpOrder a c]
  rw [Finset.sum_comm]

/--
Delta-collapse in the frequency order produced by expanding the product of the
third Fourier sum, then the second, then the first.
-/
theorem sum_threewise_indicator_productOrder_eq_convolution
    {W T P : Type*} [Fintype W] [Fintype T] [Fintype P]
    [DecidableEq W] [DecidableEq T] [DecidableEq P]
    (a : W → T → P → ℝ) (c : T → P → P → ℝ) :
    (∑ T₃ : T, ∑ P₃ : P, ∑ Q₃ : P, ∑ W₂ : W, ∑ T₂ : T, ∑ Q₂ : P,
      ∑ W₁ : W, ∑ T₁ : T, ∑ P₁ : P,
        a W₁ T₁ P₁ * a W₂ T₂ Q₂ * c T₃ P₃ Q₃ *
          ((if W₁ = W₂ then 1 else 0) *
            (if T₁ = T₃ then 1 else 0) *
              (if P₁ = P₃ then 1 else 0) *
                (if T₂ = T₃ then 1 else 0) *
                  (if Q₂ = Q₃ then 1 else 0))) =
      ∑ T₀ : T, ∑ W₀ : W, ∑ P₀ : P, ∑ Q₀ : P,
        a W₀ T₀ P₀ * a W₀ T₀ Q₀ * c T₀ P₀ Q₀ := by
  classical
  calc
    (∑ T₃ : T, ∑ P₃ : P, ∑ Q₃ : P, ∑ W₂ : W, ∑ T₂ : T, ∑ Q₂ : P,
      ∑ W₁ : W, ∑ T₁ : T, ∑ P₁ : P,
        a W₁ T₁ P₁ * a W₂ T₂ Q₂ * c T₃ P₃ Q₃ *
          ((if W₁ = W₂ then 1 else 0) *
            (if T₁ = T₃ then 1 else 0) *
              (if P₁ = P₃ then 1 else 0) *
                (if T₂ = T₃ then 1 else 0) *
                  (if Q₂ = Q₃ then 1 else 0)))
        =
      ∑ T₀ : T, ∑ P₀ : P, ∑ Q₀ : P, ∑ W₀ : W,
        a W₀ T₀ P₀ * a W₀ T₀ Q₀ * c T₀ P₀ Q₀ := by
          simp
    _ =
      ∑ T₀ : T, ∑ W₀ : W, ∑ P₀ : P, ∑ Q₀ : P,
        a W₀ T₀ P₀ * a W₀ T₀ Q₀ * c T₀ P₀ Q₀ := by
          apply Finset.sum_congr rfl
          intro T₀ _
          calc
            (∑ P₀ : P, ∑ Q₀ : P, ∑ W₀ : W,
              a W₀ T₀ P₀ * a W₀ T₀ Q₀ * c T₀ P₀ Q₀)
                =
              ∑ P₀ : P, ∑ W₀ : W, ∑ Q₀ : P,
                a W₀ T₀ P₀ * a W₀ T₀ Q₀ * c T₀ P₀ Q₀ := by
                apply Finset.sum_congr rfl
                intro P₀ _
                rw [Finset.sum_comm]
            _ =
              ∑ W₀ : W, ∑ P₀ : P, ∑ Q₀ : P,
                a W₀ T₀ P₀ * a W₀ T₀ Q₀ * c T₀ P₀ Q₀ := by
                rw [Finset.sum_comm]

/--
The Fourier-expanded three-wise normal-form average collapses to the paper's
four-frequency convolution.
-/
theorem avg_threewise_character_sums_eq_convolution
    {n m : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (a : (Fin m → V) → (Fin n → V) → (Fin m → V) → ℝ)
    (c : (Fin n → V) → (Fin m → V) → (Fin m → V) → ℝ) :
    Probability.avg (fun w : HVertex (Fin m) V =>
      Probability.avg (fun y : HVertex (Fin n) V =>
        Probability.avg (fun p : HVertex (Fin m) V =>
          Probability.avg (fun z : HVertex (Fin n) V =>
            Probability.avg (fun q : HVertex (Fin m) V =>
              (∑ W₁ : Fin m → V, ∑ T₁ : Fin n → V, ∑ P₁ : Fin m → V,
                a W₁ T₁ P₁ *
                  hCharacter B (Fin.append W₁ (Fin.append T₁ P₁))
                    (Fin.append w (Fin.append y p))) *
                (∑ W₂ : Fin m → V, ∑ T₂ : Fin n → V, ∑ Q₂ : Fin m → V,
                  a W₂ T₂ Q₂ *
                    hCharacter B (Fin.append W₂ (Fin.append T₂ Q₂))
                      (Fin.append w (Fin.append z q))) *
                  (∑ T₃ : Fin n → V, ∑ P₃ : Fin m → V, ∑ Q₃ : Fin m → V,
                    c T₃ P₃ Q₃ *
                      hCharacter B
                        (Fin.append (fun i : Fin 0 => Fin.elim0 i)
                          (Fin.append T₃ (Fin.append P₃ Q₃)))
                        (Fin.append (fun i : Fin 0 => Fin.elim0 i)
                          (Fin.append (fun j => y j + z j) (Fin.append p q))))))))) =
      ∑ T₀ : Fin n → V, ∑ W₀ : Fin m → V, ∑ P₀ : Fin m → V, ∑ Q₀ : Fin m → V,
        a W₀ T₀ P₀ * a W₀ T₀ Q₀ * c T₀ P₀ Q₀ := by
  classical
  let E : Fin 0 → V := fun i => Fin.elim0 i
  calc
    Probability.avg (fun w : HVertex (Fin m) V =>
      Probability.avg (fun y : HVertex (Fin n) V =>
        Probability.avg (fun p : HVertex (Fin m) V =>
          Probability.avg (fun z : HVertex (Fin n) V =>
            Probability.avg (fun q : HVertex (Fin m) V =>
              (∑ W₁ : Fin m → V, ∑ T₁ : Fin n → V, ∑ P₁ : Fin m → V,
                a W₁ T₁ P₁ *
                  hCharacter B (Fin.append W₁ (Fin.append T₁ P₁))
                    (Fin.append w (Fin.append y p))) *
                (∑ W₂ : Fin m → V, ∑ T₂ : Fin n → V, ∑ Q₂ : Fin m → V,
                  a W₂ T₂ Q₂ *
                    hCharacter B (Fin.append W₂ (Fin.append T₂ Q₂))
                      (Fin.append w (Fin.append z q))) *
                  (∑ T₃ : Fin n → V, ∑ P₃ : Fin m → V, ∑ Q₃ : Fin m → V,
                    c T₃ P₃ Q₃ *
                      hCharacter B
                        (Fin.append E (Fin.append T₃ (Fin.append P₃ Q₃)))
                        (Fin.append E
                          (Fin.append (fun j => y j + z j) (Fin.append p q)))))))))
        =
      Probability.avg (fun w : HVertex (Fin m) V =>
        Probability.avg (fun y : HVertex (Fin n) V =>
          Probability.avg (fun p : HVertex (Fin m) V =>
            Probability.avg (fun z : HVertex (Fin n) V =>
              Probability.avg (fun q : HVertex (Fin m) V =>
                ∑ T₃ : Fin n → V, ∑ P₃ : Fin m → V, ∑ Q₃ : Fin m → V,
                  ∑ W₂ : Fin m → V, ∑ T₂ : Fin n → V, ∑ Q₂ : Fin m → V,
                    ∑ W₁ : Fin m → V, ∑ T₁ : Fin n → V, ∑ P₁ : Fin m → V,
                      a W₁ T₁ P₁ * a W₂ T₂ Q₂ * c T₃ P₃ Q₃ *
                        (hCharacter B (Fin.append W₁ (Fin.append T₁ P₁))
                            (Fin.append w (Fin.append y p)) *
                          hCharacter B (Fin.append W₂ (Fin.append T₂ Q₂))
                            (Fin.append w (Fin.append z q)) *
                            hCharacter B
                              (Fin.append E (Fin.append T₃ (Fin.append P₃ Q₃)))
                              (Fin.append E
                                (Fin.append (fun j => y j + z j)
                                  (Fin.append p q))))))))) := by
          apply Probability.avg_eq_of_const
          intro w
          apply Probability.avg_eq_of_const
          intro y
          apply Probability.avg_eq_of_const
          intro p
          apply Probability.avg_eq_of_const
          intro z
          apply Probability.avg_eq_of_const
          intro q
          exact threewise_sum_product_expand
            (W := Fin m → V) (T := Fin n → V) (P := Fin m → V) a c
            (fun W₁ T₁ P₁ =>
              hCharacter B (Fin.append W₁ (Fin.append T₁ P₁))
                (Fin.append w (Fin.append y p)))
            (fun W₂ T₂ Q₂ =>
              hCharacter B (Fin.append W₂ (Fin.append T₂ Q₂))
                (Fin.append w (Fin.append z q)))
            (fun T₃ P₃ Q₃ =>
              hCharacter B (Fin.append E (Fin.append T₃ (Fin.append P₃ Q₃)))
                (Fin.append E (Fin.append (fun j => y j + z j) (Fin.append p q))))
    _ =
      ∑ T₃ : Fin n → V, ∑ P₃ : Fin m → V, ∑ Q₃ : Fin m → V,
        ∑ W₂ : Fin m → V, ∑ T₂ : Fin n → V, ∑ Q₂ : Fin m → V,
          ∑ W₁ : Fin m → V, ∑ T₁ : Fin n → V, ∑ P₁ : Fin m → V,
            a W₁ T₁ P₁ * a W₂ T₂ Q₂ * c T₃ P₃ Q₃ *
              Probability.avg (fun w : HVertex (Fin m) V =>
                Probability.avg (fun y : HVertex (Fin n) V =>
                  Probability.avg (fun p : HVertex (Fin m) V =>
                    Probability.avg (fun z : HVertex (Fin n) V =>
                      Probability.avg (fun q : HVertex (Fin m) V =>
                        hCharacter B (Fin.append W₁ (Fin.append T₁ P₁))
                            (Fin.append w (Fin.append y p)) *
                          hCharacter B (Fin.append W₂ (Fin.append T₂ Q₂))
                            (Fin.append w (Fin.append z q)) *
                            hCharacter B
                              (Fin.append E (Fin.append T₃ (Fin.append P₃ Q₃)))
                              (Fin.append E
                                (Fin.append (fun j => y j + z j)
                                  (Fin.append p q)))))))) := by
          rw [avg_five_sum_comm]
          apply Finset.sum_congr rfl
          intro T₃ _
          rw [avg_five_sum_comm]
          apply Finset.sum_congr rfl
          intro P₃ _
          rw [avg_five_sum_comm]
          apply Finset.sum_congr rfl
          intro Q₃ _
          rw [avg_five_sum_comm]
          apply Finset.sum_congr rfl
          intro W₂ _
          rw [avg_five_sum_comm]
          apply Finset.sum_congr rfl
          intro T₂ _
          rw [avg_five_sum_comm]
          apply Finset.sum_congr rfl
          intro Q₂ _
          rw [avg_five_sum_comm]
          apply Finset.sum_congr rfl
          intro W₁ _
          rw [avg_five_sum_comm]
          apply Finset.sum_congr rfl
          intro T₁ _
          rw [avg_five_sum_comm]
          apply Finset.sum_congr rfl
          intro P₁ _
          rw [avg_five_mul_left]
    _ =
      ∑ T₃ : Fin n → V, ∑ P₃ : Fin m → V, ∑ Q₃ : Fin m → V,
        ∑ W₂ : Fin m → V, ∑ T₂ : Fin n → V, ∑ Q₂ : Fin m → V,
          ∑ W₁ : Fin m → V, ∑ T₁ : Fin n → V, ∑ P₁ : Fin m → V,
            a W₁ T₁ P₁ * a W₂ T₂ Q₂ * c T₃ P₃ Q₃ *
              ((if W₁ = W₂ then 1 else 0) *
                (if T₁ = T₃ then 1 else 0) *
                  (if P₁ = P₃ then 1 else 0) *
                    (if T₂ = T₃ then 1 else 0) *
                      (if Q₂ = Q₃ then 1 else 0)) := by
          apply Finset.sum_congr rfl
          intro T₃ _
          apply Finset.sum_congr rfl
          intro P₃ _
          apply Finset.sum_congr rfl
          intro Q₃ _
          apply Finset.sum_congr rfl
          intro W₂ _
          apply Finset.sum_congr rfl
          intro T₂ _
          apply Finset.sum_congr rfl
          intro Q₂ _
          apply Finset.sum_congr rfl
          intro W₁ _
          apply Finset.sum_congr rfl
          intro T₁ _
          apply Finset.sum_congr rfl
          intro P₁ _
          rw [avg_threewise_appended_character_product_eq_indicator B hB
            W₁ W₂ T₁ T₂ T₃ P₁ P₃ Q₂ Q₃]
    _ =
      ∑ T₀ : Fin n → V, ∑ W₀ : Fin m → V, ∑ P₀ : Fin m → V, ∑ Q₀ : Fin m → V,
        a W₀ T₀ P₀ * a W₀ T₀ Q₀ * c T₀ P₀ Q₀ := by
          rw [sum_threewise_indicator_productOrder_eq_convolution
            (W := Fin m → V) (T := Fin n → V) (P := Fin m → V) a c]

/--
The three-wise normal-form correlation from TR18-006 Section 4.2, after the
Lemma 4.6 rowspace normalization and before Fourier expansion.
-/
def threewiseNormalFormAverage {n m : ℕ} {V : Type u} [Fintype V] [Add V]
    (H₂ : HVertex (Fin (m + (n + m))) V → ℝ)
    (H₁ : HVertex (Fin (0 + (n + (m + m)))) V → ℝ) : ℝ :=
  Probability.avg (fun w : HVertex (Fin m) V =>
    Probability.avg (fun y : HVertex (Fin n) V =>
      Probability.avg (fun p : HVertex (Fin m) V =>
        Probability.avg (fun z : HVertex (Fin n) V =>
          Probability.avg (fun q : HVertex (Fin m) V =>
            H₂ (Fin.append w (Fin.append y p)) *
              H₂ (Fin.append w (Fin.append z q)) *
                H₁ (Fin.append (fun i : Fin 0 => Fin.elim0 i)
                  (Fin.append (fun j => y j + z j) (Fin.append p q))))))))

/--
The fixed-`g` zoom-level instance of the three-wise normal form used in the
proof of TR18-006 Theorem 4.4.
-/
def threewiseZoomNormalFormAverage {s n m tail : ℕ} {V : Type u}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F₂ : HVertex (Fin ((s + (m + (n + m))) + tail)) V → ℝ)
    (F₁ : HVertex (Fin ((s + (0 + (n + (m + m)))) + tail)) V → ℝ)
    (g : HVertex (Fin s) V) : ℝ :=
  threewiseNormalFormAverage
    (fun z : HVertex (Fin (m + (n + m))) V =>
      zoomLevel (s + (m + (n + m))) tail F₂ (Fin.append g z))
    (lemma320PrefixFunction (s := s) (t := 0) (p := n) (q := m + m)
      (n := tail) F₁ g)

/--
The TR18-006 Section 4.2 Fourier expansion identity for the three-wise
normal-form average.
-/
theorem avg_threewise_fourierExpansion_eq_convolution
    {n m : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (H₂ : HVertex (Fin (m + (n + m))) V → ℝ)
    (H₁ : HVertex (Fin (0 + (n + (m + m)))) V → ℝ) :
    Probability.avg (fun w : HVertex (Fin m) V =>
      Probability.avg (fun y : HVertex (Fin n) V =>
        Probability.avg (fun p : HVertex (Fin m) V =>
          Probability.avg (fun z : HVertex (Fin n) V =>
            Probability.avg (fun q : HVertex (Fin m) V =>
              H₂ (Fin.append w (Fin.append y p)) *
                H₂ (Fin.append w (Fin.append z q)) *
                  H₁ (Fin.append (fun i : Fin 0 => Fin.elim0 i)
                    (Fin.append (fun j => y j + z j) (Fin.append p q)))))))) =
      ∑ T₀ : Fin n → V, ∑ W₀ : Fin m → V, ∑ P₀ : Fin m → V, ∑ Q₀ : Fin m → V,
        fourierCoeff B H₂ (Fin.append W₀ (Fin.append T₀ P₀)) *
          fourierCoeff B H₂ (Fin.append W₀ (Fin.append T₀ Q₀)) *
            fourierCoeff B H₁
              (Fin.append (fun i : Fin 0 => Fin.elim0 i)
                (Fin.append T₀ (Fin.append P₀ Q₀))) := by
  classical
  let a : (Fin m → V) → (Fin n → V) → (Fin m → V) → ℝ :=
    fun W T P => fourierCoeff B H₂ (Fin.append W (Fin.append T P))
  let c : (Fin n → V) → (Fin m → V) → (Fin m → V) → ℝ :=
    fun T P Q =>
      fourierCoeff B H₁
        (Fin.append (fun i : Fin 0 => Fin.elim0 i) (Fin.append T (Fin.append P Q)))
  calc
    Probability.avg (fun w : HVertex (Fin m) V =>
      Probability.avg (fun y : HVertex (Fin n) V =>
        Probability.avg (fun p : HVertex (Fin m) V =>
          Probability.avg (fun z : HVertex (Fin n) V =>
            Probability.avg (fun q : HVertex (Fin m) V =>
              H₂ (Fin.append w (Fin.append y p)) *
                H₂ (Fin.append w (Fin.append z q)) *
                  H₁ (Fin.append (fun i : Fin 0 => Fin.elim0 i)
                    (Fin.append (fun j => y j + z j) (Fin.append p q))))))))
        =
      Probability.avg (fun w : HVertex (Fin m) V =>
        Probability.avg (fun y : HVertex (Fin n) V =>
          Probability.avg (fun p : HVertex (Fin m) V =>
            Probability.avg (fun z : HVertex (Fin n) V =>
              Probability.avg (fun q : HVertex (Fin m) V =>
                (∑ W₁ : Fin m → V, ∑ T₁ : Fin n → V, ∑ P₁ : Fin m → V,
                  a W₁ T₁ P₁ *
                    hCharacter B (Fin.append W₁ (Fin.append T₁ P₁))
                      (Fin.append w (Fin.append y p))) *
                  (∑ W₂ : Fin m → V, ∑ T₂ : Fin n → V, ∑ Q₂ : Fin m → V,
                    a W₂ T₂ Q₂ *
                      hCharacter B (Fin.append W₂ (Fin.append T₂ Q₂))
                        (Fin.append w (Fin.append z q))) *
                    (∑ T₃ : Fin n → V, ∑ P₃ : Fin m → V, ∑ Q₃ : Fin m → V,
                      c T₃ P₃ Q₃ *
                        hCharacter B
                          (Fin.append (fun i : Fin 0 => Fin.elim0 i)
                            (Fin.append T₃ (Fin.append P₃ Q₃)))
                          (Fin.append (fun i : Fin 0 => Fin.elim0 i)
                            (Fin.append (fun j => y j + z j) (Fin.append p q))))))))) := by
          apply Probability.avg_eq_of_const
          intro w
          apply Probability.avg_eq_of_const
          intro y
          apply Probability.avg_eq_of_const
          intro p
          apply Probability.avg_eq_of_const
          intro z
          apply Probability.avg_eq_of_const
          intro q
          rw [fourierExpansion_append_three B hB H₂ w y p]
          rw [fourierExpansion_append_three B hB H₂ w z q]
          rw [fourierExpansion_empty_append_three B hB H₁
            (fun j => y j + z j) p q]
    _ =
      ∑ T₀ : Fin n → V, ∑ W₀ : Fin m → V, ∑ P₀ : Fin m → V, ∑ Q₀ : Fin m → V,
        fourierCoeff B H₂ (Fin.append W₀ (Fin.append T₀ P₀)) *
          fourierCoeff B H₂ (Fin.append W₀ (Fin.append T₀ Q₀)) *
            fourierCoeff B H₁
              (Fin.append (fun i : Fin 0 => Fin.elim0 i)
                (Fin.append T₀ (Fin.append P₀ Q₀))) := by
          simpa [a, c] using avg_threewise_character_sums_eq_convolution B hB a c

/--
TR18-006 Section 4.2: the bound on the average absolute value of the normalized three-wise
expression.

This combines the exact Fourier expansion of the normal form with the
`A₁`/`A₂` convolution bound.  It is the finite version of the paper's step from the displayed
Fourier sum through equations (16) and (17).
-/
theorem avg_abs_threewiseZoomNormalFormAverage_le_finalBound
    {s n m tail r : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (htail : 0 < tail) (hir : s + (m + (n + m)) ≤ r)
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F₂ : HVertex (Fin ((s + (m + (n + m))) + tail)) V → ℝ}
    (hF₂ : BasisInvariant F₂)
    {F₁ : HVertex (Fin ((s + (0 + (n + (m + m)))) + tail)) V → ℝ}
    (hF₁ : BasisInvariant F₁)
    {eta eps : ℝ}
    (heta : Probability.avg (fun x : HVertex (Fin ((s + (m + (n + m))) + tail)) V =>
      (fourierLevel B F₂ (s + (m + (n + m))) x) ^ 2) ≤ eta)
    (hpr : HPseudorandom F₁ (s + (0 + (n + (m + m)))) eps)
    (h01 : ∀ x, F₁ x = 0 ∨ F₁ x = 1) :
    Probability.avg (fun g : HVertex (Fin s) V =>
        |threewiseZoomNormalFormAverage F₂ F₁ g|) ≤
      finalBound (3 * r ^ 3) (r ^ 2) ((n + m) + (s + (m + (n + m))))
        ((s + (m + (n + m))) + tail) eta eps := by
  classical
  let aCoeff :
      HVertex (Fin s) V → (Fin m → V) → (Fin n → V) → (Fin m → V) → ℝ :=
    fun g W T P =>
      fourierCoeff B
        (fun z : HVertex (Fin (m + (n + m))) V =>
          zoomLevel (s + (m + (n + m))) tail F₂ (Fin.append g z))
        (Fin.append W (Fin.append T P))
  let cCoeff :
      HVertex (Fin s) V → (Fin n → V) → (Fin m → V) → (Fin m → V) → ℝ :=
    fun g T P Q =>
      fourierCoeff B
        (lemma320PrefixFunction (s := s) (t := 0) (p := n) (q := m + m)
          (n := tail) F₁ g)
        (Fin.append (fun i : Fin 0 => Fin.elim0 i) (Fin.append T (Fin.append P Q)))
  have hconv :=
    avg_threewise_fourier_convolution_le_finalBound
      (s := s) (n := n) (m := m) (tail := tail) (r := r)
      htail hir B hB hF₂ hF₁ heta hpr h01
  have hpoint : ∀ g : HVertex (Fin s) V,
      |threewiseZoomNormalFormAverage F₂ F₁ g| ≤
        ∑ T : Fin n → V,
          |∑ W : Fin m → V, ∑ P : Fin m → V, ∑ Q : Fin m → V,
            aCoeff g W T P * aCoeff g W T Q * cCoeff g T P Q| := by
    intro g
    dsimp [threewiseZoomNormalFormAverage, threewiseNormalFormAverage]
    rw [avg_threewise_fourierExpansion_eq_convolution B hB
      (fun z : HVertex (Fin (m + (n + m))) V =>
        zoomLevel (s + (m + (n + m))) tail F₂ (Fin.append g z))
      (lemma320PrefixFunction (s := s) (t := 0) (p := n) (q := m + m)
        (n := tail) F₁ g)]
    simpa [aCoeff, cCoeff] using
      (Finset.abs_sum_le_sum_abs (fun T : Fin n → V =>
        ∑ W : Fin m → V, ∑ P : Fin m → V, ∑ Q : Fin m → V,
          aCoeff g W T P * aCoeff g W T Q * cCoeff g T P Q) Finset.univ)
  exact (Probability.avg_le_avg hpoint).trans (by
    simpa [aCoeff, cCoeff] using hconv)

/--
Absolute value of the average form of the Section 4.2 normal-form bound, as stated in the
paper.
-/
theorem abs_avg_threewiseZoomNormalFormAverage_le_finalBound
    {s n m tail r : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (htail : 0 < tail) (hir : s + (m + (n + m)) ≤ r)
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F₂ : HVertex (Fin ((s + (m + (n + m))) + tail)) V → ℝ}
    (hF₂ : BasisInvariant F₂)
    {F₁ : HVertex (Fin ((s + (0 + (n + (m + m)))) + tail)) V → ℝ}
    (hF₁ : BasisInvariant F₁)
    {eta eps : ℝ}
    (heta : Probability.avg (fun x : HVertex (Fin ((s + (m + (n + m))) + tail)) V =>
      (fourierLevel B F₂ (s + (m + (n + m))) x) ^ 2) ≤ eta)
    (hpr : HPseudorandom F₁ (s + (0 + (n + (m + m)))) eps)
    (h01 : ∀ x, F₁ x = 0 ∨ F₁ x = 1) :
    |Probability.avg (fun g : HVertex (Fin s) V => threewiseZoomNormalFormAverage F₂ F₁ g)| ≤
      finalBound (3 * r ^ 3) (r ^ 2) ((n + m) + (s + (m + (n + m))))
        ((s + (m + (n + m))) + tail) eta eps := by
  have : Nonempty (HVertex (Fin s) V) := ⟨fun _ => 0⟩
  exact (Probability.abs_avg_le_avg_abs
    (fun g : HVertex (Fin s) V => threewiseZoomNormalFormAverage F₂ F₁ g)).trans
      (avg_abs_threewiseZoomNormalFormAverage_le_finalBound
        htail hir B hB hF₂ hF₁ heta hpr h01)

/--
Dimension arithmetic in the Lemma 4.6 three-wise normal form.

Here `s` is the common prefix, `m` is the shared `w` block and also the private
tail length, and `n` is the mixed `y+z` block.  The rank is
`s + (m + (n + m))`; the total span dimension in Theorem 4.4 is
`2*rank - s - m`.
-/
theorem threewiseNormalForm_spanDim_eq (s n m : ℕ) :
    2 * (s + (m + (n + m))) - s - m =
      (n + m) + (s + (m + (n + m))) := by
  omega

/--
Exact-power version of the Section 4.2 average-of-absolute-values bound.

This is the paper's display after the Fourier expansion and Cauchy–Schwarz step, with the
exponent supplied by the Lemma 3.20 and Lemma 4.3 inputs.
-/
theorem avg_abs_threewiseZoomNormalFormAverage_le_power
    {s n m tail r : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (htail : 0 < tail) (hir : s + (m + (n + m)) ≤ r)
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F₂ : HVertex (Fin ((s + (m + (n + m))) + tail)) V → ℝ}
    (hF₂ : BasisInvariant F₂)
    {F₁ : HVertex (Fin ((s + (0 + (n + (m + m)))) + tail)) V → ℝ}
    (hF₁ : BasisInvariant F₁)
    {eta eps : ℝ}
    (heta : Probability.avg (fun x : HVertex (Fin ((s + (m + (n + m))) + tail)) V =>
      (fourierLevel B F₂ (s + (m + (n + m))) x) ^ 2) ≤ eta)
    (hpr : HPseudorandom F₁ (s + (0 + (n + (m + m)))) eps)
    (h01 : ∀ x, F₁ x = 0 ∨ F₁ x = 1) :
    Probability.avg (fun g : HVertex (Fin s) V =>
        |threewiseZoomNormalFormAverage F₂ F₁ g|) ≤
      ((2 : ℝ) ^ (3 * r ^ 3 + r ^ 2) * eta * √eps) /
        (2 : ℝ) ^
          ((2 * (s + (m + (n + m))) - s - m) *
            ((s + (m + (n + m))) + tail)) := by
  simpa [finalBound, threewiseNormalForm_spanDim_eq] using
    avg_abs_threewiseZoomNormalFormAverage_le_finalBound
      htail hir B hB hF₂ hF₁ heta hpr h01

/--
Exact-power version of `abs_avg_threewiseZoomNormalFormAverage_le_finalBound`: the absolute
value of the average, as in the paper's Section 4.2 bound.
-/
theorem abs_avg_threewiseZoomNormalFormAverage_le_power
    {s n m tail r : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (htail : 0 < tail) (hir : s + (m + (n + m)) ≤ r)
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F₂ : HVertex (Fin ((s + (m + (n + m))) + tail)) V → ℝ}
    (hF₂ : BasisInvariant F₂)
    {F₁ : HVertex (Fin ((s + (0 + (n + (m + m)))) + tail)) V → ℝ}
    (hF₁ : BasisInvariant F₁)
    {eta eps : ℝ}
    (heta : Probability.avg (fun x : HVertex (Fin ((s + (m + (n + m))) + tail)) V =>
      (fourierLevel B F₂ (s + (m + (n + m))) x) ^ 2) ≤ eta)
    (hpr : HPseudorandom F₁ (s + (0 + (n + (m + m)))) eps)
    (h01 : ∀ x, F₁ x = 0 ∨ F₁ x = 1) :
    |Probability.avg (fun g : HVertex (Fin s) V => threewiseZoomNormalFormAverage F₂ F₁ g)| ≤
      ((2 : ℝ) ^ (3 * r ^ 3 + r ^ 2) * eta * √eps) /
        (2 : ℝ) ^
          ((2 * (s + (m + (n + m))) - s - m) *
            ((s + (m + (n + m))) + tail)) := by
  simpa [finalBound, threewiseNormalForm_spanDim_eq] using
    abs_avg_threewiseZoomNormalFormAverage_le_finalBound
      htail hir B hB hF₂ hF₁ heta hpr h01

/-!
## Basis-invariance transports across coordinate reindexings

The three-wise bound
`abs_avg_threewiseZoomNormalFormAverage_le_finalBound` keeps the two presentations
`F₂` and `F₁` of `f_{=i}` as separate inputs (`F₂` at rank `s+(m+(n+m))`, `F₁` at
rank `s+(0+(n+(m+m)))`).  In the paper they are the *same* function `f_{=i}`
viewed in two coordinate systems; the reduction `F₂ = F₁` is a coordinate
reindexing.  The next lemma is the reusable core of that reduction:
`BasisInvariant` — invariance under *all* invertible coordinate changes — is
itself preserved under reindexing the coordinate type by any bijection `e`.
A reindexing is one more invertible coordinate change, which a
basis-invariant function absorbs.
-/

/-- A square coordinate action commutes with the `funCongrLeft` reindexing of a
bijection `e`, after conjugating the action by `e`. -/
theorem tupleLinearMapAction_funCongrLeft_comm {κ ι : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (e : κ ≃ ι) (A : (κ → F2) ≃ₗ[F2] (κ → F2)) :
    A.toLinearMap.comp (LinearEquiv.funCongrLeft F2 F2 e).toLinearMap =
      (LinearEquiv.funCongrLeft F2 F2 e).toLinearMap.comp
        ((LinearEquiv.funCongrLeft F2 F2 e ≪≫ₗ A ≪≫ₗ
          (LinearEquiv.funCongrLeft F2 F2 e).symm)).toLinearMap := by
  ext v i
  simp [LinearEquiv.funCongrLeft, LinearMap.funLeft]

/--
**`BasisInvariant` transports across coordinate reindexing.**  If
`F : HVertex ι V → ℝ` is basis-invariant and `e : κ ≃ ι` is a bijection of the
coordinate types, then `fun x : HVertex κ V => F (tupleLinearMapAction
(funCongrLeft F2 F2 e) x)` is basis-invariant.

This is the coordinate-frame independence that lets the same `f_{=i}` serve as
both `F₂` and `F₁` in the three-wise bound.
-/
theorem basisInvariant_comp_tupleLinearMapAction_funCongrLeft
    {κ ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [AddCommMonoid V] [Module F2 V]
    (e : κ ≃ ι) {F : HVertex ι V → ℝ} (hF : BasisInvariant F) :
    BasisInvariant (fun x : HVertex κ V =>
      F (tupleLinearMapAction (LinearEquiv.funCongrLeft F2 F2 e).toLinearMap x)) := by
  intro A x
  set fe : (ι → F2) ≃ₗ[F2] (κ → F2) := LinearEquiv.funCongrLeft F2 F2 e with hfe
  set A' : (ι → F2) ≃ₗ[F2] (ι → F2) := fe ≪≫ₗ A ≪≫ₗ fe.symm with hA'
  -- Push the reindex through the square action via the conjugate `A'`.
  show F (tupleLinearMapAction fe.toLinearMap (tupleLinearEquivAction A x)) =
      F (tupleLinearMapAction fe.toLinearMap x)
  rw [tupleLinearEquivAction, tupleLinearMapAction_comp]
  have hcomm : A.toLinearMap.comp fe.toLinearMap =
      fe.toLinearMap.comp A'.toLinearMap := by
    simpa [hfe, hA'] using tupleLinearMapAction_funCongrLeft_comm e A
  rw [hcomm, ← tupleLinearMapAction_comp]
  -- The outer action is the invertible `A'`, which `F` absorbs.
  have hkey : F (tupleLinearMapAction A'.toLinearMap
      (tupleLinearMapAction fe.toLinearMap x)) =
      F (tupleLinearMapAction fe.toLinearMap x) := hF A' _
  exact hkey

end ThreeWiseScalar
end Grassmann.Pseudorandom
