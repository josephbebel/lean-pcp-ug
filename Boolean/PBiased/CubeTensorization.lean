import Boolean.PBiased.FriedgutApproximation
import Boolean.PBiased.Hypercontractivity
import Invariance.MOO.FiniteLp

/-!
# Tensorization of p-biased hypercontractivity

The one-coordinate estimate in `Boolean.PBiased.Hypercontractivity` is expressed
using `FiniteProbabilityMass`.  This file splits the p-biased cube on `Fin (n + 1)` into one
Bernoulli head coordinate and the p-biased cube on the tail, on both the measure and the
frequency side, and closes the induction on the dimension: `pBiasedCube_hypercontractive` is
the dimension-independent hypercontractive inequality for the p-biased noise operator.
-/

namespace Boolean
namespace PBiasedCubeTensorization


open Invariance.MOO
open Invariance.MOO
open PBiasedHypercontractivity
open Slice.MultilinearPoly
open Boolean.FriedgutApproximation Probability Boolean.MultilinearPoly

noncomputable section

/-- The p-biased product mass on the Boolean cube. -/
def pBiasedCubeMass (n : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    FiniteProbabilityMass (Fin n → Bool) where
  weight x := cubeWeight n q x
  nonneg := Boolean.MultilinearPoly.cubeWeight_nonneg n hq0 hq1
  total := sum_cubeWeight_eq_one n q

/--
The complete p-biased average on an `(n + 1)`-cube factors into the head
Bernoulli average and the tail p-biased cube average.
-/
theorem pBiasedCubeMass_succ_avg_eq_head_tail
    {n : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (f : (Fin (n + 1) → Bool) → ℝ) :
    (pBiasedCubeMass (n + 1) q hq0 hq1).avg f =
      (pBiasedBoolMass q hq0 hq1).avg
        (fun b : Bool =>
          (pBiasedCubeMass n q hq0 hq1).avg
            (fun y : Fin n → Bool => f (Fin.cons b y))) := by
  unfold pBiasedCubeMass pBiasedBoolMass FiniteProbabilityMass.avg
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
  calc
    ∑ x : Fin (n + 1) → Bool, cubeWeight (n + 1) q x * f x =
        ∑ z : Bool × (Fin n → Bool),
          cubeWeight (n + 1) q (e z) * f (e z) := by
      symm
      apply Fintype.sum_equiv e
      intro z
      rfl
    _ = ∑ b : Bool, ∑ y : Fin n → Bool,
          cubeWeight (n + 1) q (Fin.cons b y) * f (Fin.cons b y) := by
      have he : ∀ z : Bool × (Fin n → Bool), e z = Fin.cons z.1 z.2 := by
        intro z
        exact Fin.consEquiv_apply (fun _ : Fin (n + 1) => Bool) z
      simp only [he]
      exact Fintype.sum_prod_type _
    _ = ∑ b : Bool, ∑ y : Fin n → Bool,
          (if b then q else 1 - q) *
            (cubeWeight n q y * f (Fin.cons b y)) := by
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro y hy
      cases b <;>
        simp [cubeWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] <;>
        ring
    _ = ∑ b : Bool, (if b then q else 1 - q) *
          ∑ y : Fin n → Bool, cubeWeight n q y * f (Fin.cons b y) := by
      apply Finset.sum_congr rfl
      intro b hb
      simp only [Finset.mul_sum]
    _ = (pBiasedBoolMass q hq0 hq1).avg
        (fun b : Bool =>
          (pBiasedCubeMass n q hq0 hq1).avg
            (fun y : Fin n → Bool => f (Fin.cons b y))) := by
      rfl

/-!
The next lemmas make the head/tail split on the *frequency* side.  The tail of a frequency set is
its preimage under `Fin.succ`, the same map that splits cube points into head and tail above.
-/

/-- The tail frequencies of a subset of `Fin (n + 1)`. -/
noncomputable def pBiasedTailSet {n : ℕ} (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
  S.preimage Fin.succ (Fin.succ_injective n).injOn

lemma pBiasedTailSet_mem {n : ℕ} (S : Finset (Fin (n + 1))) (i : Fin n) :
    i ∈ pBiasedTailSet S ↔ Fin.succ i ∈ S := by
  simp [pBiasedTailSet]

/-- Split a frequency set into its head frequency and its tail frequencies. -/
lemma pBiasedFinset_split {n : ℕ} (S : Finset (Fin (n + 1))) :
    S = (if 0 ∈ S then {0} else ∅) ∪
      Finset.image Fin.succ (pBiasedTailSet S) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · by_cases h : 0 ∈ S <;> simp [h]
  · by_cases h : 0 ∈ S <;>
      simp [h, pBiasedTailSet, Fin.succ_ne_zero]

/-- The frequency-set cardinality also splits into head and tail cardinalities. -/
lemma pBiasedTailSet_card {n : ℕ} (S : Finset (Fin (n + 1))) :
    S.card = (if 0 ∈ S then 1 else 0) + (pBiasedTailSet S).card := by
  calc
    S.card = ((if 0 ∈ S then {0} else ∅) ∪
        Finset.image Fin.succ (pBiasedTailSet S)).card :=
      congrArg Finset.card (pBiasedFinset_split S)
    _ = (if 0 ∈ S then 1 else 0) + (pBiasedTailSet S).card := by
      by_cases h : 0 ∈ S
      · simp [h, Fin.succ_ne_zero,
          Finset.card_image_of_injective (pBiasedTailSet S) (Fin.succ_injective n)]
        omega
      · simp [h,
          Finset.card_image_of_injective (pBiasedTailSet S) (Fin.succ_injective n)]

/-- A p-biased character factors over the head and tail frequency sets. -/
lemma pBiasedCubeCharacter_split
    {n : ℕ} (q : ℝ) (S : Finset (Fin (n + 1)))
    (b : Bool) (y : Fin n → Bool) :
    cubeCharacter (n + 1) q S (Fin.cons b y) =
      (if 0 ∈ S then pBiasedNormalizedCenteredBool q b else 1) *
        cubeCharacter n q (pBiasedTailSet S) y := by
  let T := pBiasedTailSet S
  have hS : S = (if 0 ∈ S then {0} else ∅) ∪ Finset.image Fin.succ T := by
    simpa [T] using pBiasedFinset_split S
  calc
    cubeCharacter (n + 1) q S (Fin.cons b y) =
        cubeCharacter (n + 1) q
          ((if 0 ∈ S then {0} else ∅) ∪ Finset.image Fin.succ T)
          (Fin.cons b y) := by
            conv_lhs => rw [hS]
    _ = (if 0 ∈ S then pBiasedNormalizedCenteredBool q b else 1) *
        cubeCharacter n q T y := by
      have hcard : (Finset.image Fin.succ T).card = T.card :=
        Finset.card_image_of_injective T (Fin.succ_injective n)
      by_cases h : 0 ∈ S
      · simp [cubeCharacter, h, T, hcard, Finset.prod_image,
          pBiasedNormalizedCenteredBool]
        cases b <;> simp [pow_succ] <;> ring
      · simp [cubeCharacter, h, T, hcard, Finset.prod_image]

/-- The p-biased spectral operator acts diagonally on a cube character. -/
lemma pBiasedNoiseOperator_cubeCharacter
    {n : ℕ} (q ρ : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (T : Finset (Fin n)) (y : Fin n → Bool) :
    biasedNoiseOperator n q ρ (cubeCharacter n q T) y =
      ρ ^ T.card * cubeCharacter n q T y := by
  unfold biasedNoiseOperator
  rw [Finset.sum_eq_single T]
  · simp [cubeFourierCoeff_cubeCharacter n q hq0 hq1]
  · intro S _ hST
    simp [cubeFourierCoeff_cubeCharacter n q hq0 hq1, hST]
  · intro hT
    exact (hT (Finset.mem_univ T)).elim

/-- Finite linearity of the spectral operator, used on the Fourier expansion. -/
lemma pBiasedNoiseOperator_sum_smul
    {n : ℕ} {ι : Type*} (q ρ : ℝ) (s : Finset ι)
    (a : ι → ℝ) (g : ι → (Fin n → Bool) → ℝ) (y : Fin n → Bool) :
    biasedNoiseOperator n q ρ
        (fun x => ∑ T ∈ s, a T * g T x) y =
      ∑ T ∈ s, a T * biasedNoiseOperator n q ρ (g T) y := by
  unfold biasedNoiseOperator
  simp_rw [cubeFourierCoeff_sum_left, cubeFourierCoeff_smul]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  apply Finset.sum_congr rfl
  intro S _
  ring

/-- The `q`-biased noise operator applied to the tail coordinates only, with the head
coordinate `x 0` held fixed. -/
def pBiasedTailNoiseOperator
    (n : ℕ) (q ρ : ℝ) (f : (Fin (n + 1) → Bool) → ℝ) :
    (Fin (n + 1) → Bool) → ℝ :=
  fun x =>
    biasedNoiseOperator n q ρ
      (fun y : Fin n → Bool => f (Fin.cons (x 0) y)) (Fin.tail x)

lemma pBiasedTailNoiseOperator_sum_smul
    {n : ℕ} {ι : Type*} (q ρ : ℝ) (s : Finset ι)
    (a : ι → ℝ) (g : ι → (Fin (n + 1) → Bool) → ℝ)
    (x : Fin (n + 1) → Bool) :
    pBiasedTailNoiseOperator n q ρ
        (fun z => ∑ S ∈ s, a S * g S z) x =
      ∑ S ∈ s, a S * pBiasedTailNoiseOperator n q ρ (g S) x := by
  unfold pBiasedTailNoiseOperator
  simpa using
    (pBiasedNoiseOperator_sum_smul (n := n) q ρ s a
      (fun S (y : Fin n → Bool) => g S (Fin.cons (x 0) y)) (Fin.tail x))

lemma pBiasedTailNoiseOperator_cubeCharacter
    {n : ℕ} (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (ρ : ℝ)
    (S : Finset (Fin (n + 1))) (b : Bool) (y : Fin n → Bool) :
    pBiasedTailNoiseOperator n q ρ (cubeCharacter (n + 1) q S)
        (Fin.cons b y) =
      ρ ^ (pBiasedTailSet S).card *
        cubeCharacter (n + 1) q S (Fin.cons b y) := by
  have hslice :
      (fun z : Fin n → Bool => cubeCharacter (n + 1) q S (Fin.cons b z)) =
        (fun z : Fin n → Bool =>
          (if 0 ∈ S then pBiasedNormalizedCenteredBool q b else 1) *
            cubeCharacter n q (pBiasedTailSet S) z) := by
    funext z
    exact pBiasedCubeCharacter_split q S b z
  unfold pBiasedTailNoiseOperator
  simp only [Fin.cons_zero, Fin.tail_cons]
  rw [hslice]
  unfold biasedNoiseOperator
  simp_rw [cubeFourierCoeff_smul]
  rw [Finset.sum_eq_single (pBiasedTailSet S)]
  · simp [cubeFourierCoeff_cubeCharacter n q hq0 hq1,
      pBiasedCubeCharacter_split q S b y]
    by_cases h : 0 ∈ S
    · simp [h]
      ring
    · simp [h]
  · intro T _ hT
    simp [cubeFourierCoeff_cubeCharacter n q hq0 hq1, hT]
  · intro hT
    exact (hT (Finset.mem_univ (pBiasedTailSet S))).elim

/-- The `q`-biased noise kernel acting on the head coordinate only:
`x ↦ E_c[f(c, tail x) (1 + ρ χ(x 0) χ(c))]`, where `χ = pBiasedNormalizedCenteredBool q` and
`c` is a `q`-biased bit. -/
def pBiasedHeadNoiseOperator
    (n : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (rho : ℝ)
    (f : (Fin (n + 1) → Bool) → ℝ) : (Fin (n + 1) → Bool) → ℝ :=
  fun x =>
    (pBiasedBoolMass q hq0 hq1).avg
      (fun c : Bool =>
        f (Fin.cons c (Fin.tail x)) *
          (1 + rho * pBiasedNormalizedCenteredBool q (x 0) *
            pBiasedNormalizedCenteredBool q c))

/-- Finite linearity of the head kernel. -/
lemma pBiasedHeadNoiseOperator_sum_smul
    {n : ℕ} {ι : Type*} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (rho : ℝ)
    (s : Finset ι) (a : ι → ℝ)
    (g : ι → (Fin (n + 1) → Bool) → ℝ)
    (x : Fin (n + 1) → Bool) :
    pBiasedHeadNoiseOperator n q hq0 hq1 rho
        (fun z => ∑ S ∈ s, a S * g S z) x =
      ∑ S ∈ s, a S * pBiasedHeadNoiseOperator n q hq0 hq1 rho (g S) x := by
  unfold pBiasedHeadNoiseOperator Probability.FiniteProbabilityMass.avg
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro c _
  ring

lemma pBiasedHeadTailNoiseOperator_cubeCharacter
    {n : ℕ} (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (ρ : ℝ)
    (S : Finset (Fin (n + 1))) (b : Bool) (y : Fin n → Bool) :
    pBiasedHeadNoiseOperator n q hq0.le hq1.le ρ
        (pBiasedTailNoiseOperator n q ρ (cubeCharacter (n + 1) q S))
        (Fin.cons b y) =
      ρ ^ S.card * cubeCharacter (n + 1) q S (Fin.cons b y) := by
  have htail (c : Bool) :
      pBiasedTailNoiseOperator n q ρ (cubeCharacter (n + 1) q S)
          (Fin.cons c y) =
        ρ ^ (pBiasedTailSet S).card *
          ((if 0 ∈ S then pBiasedNormalizedCenteredBool q c else 1) *
            cubeCharacter n q (pBiasedTailSet S) y) := by
    rw [pBiasedTailNoiseOperator_cubeCharacter q hq0 hq1 ρ S c y]
    rw [pBiasedCubeCharacter_split q S c y]
  have havg_const_mul (a : ℝ) (g : Bool → ℝ) :
      (pBiasedBoolMass q hq0.le hq1.le).avg (fun c => a * g c) =
        a * (pBiasedBoolMass q hq0.le hq1.le).avg g := by
    unfold pBiasedBoolMass FiniteProbabilityMass.avg
    calc
      (∑ ω, (if ω then q else 1 - q) * (a * g ω)) =
          ∑ ω, a * ((if ω then q else 1 - q) * g ω) := by
            apply Finset.sum_congr rfl
            intro ω _
            ring
      _ = a * ∑ ω, (if ω then q else 1 - q) * g ω := by
            rw [Finset.mul_sum]
  have havg_mul_const (g : Bool → ℝ) (a : ℝ) :
      (pBiasedBoolMass q hq0.le hq1.le).avg (fun c => g c * a) =
        (pBiasedBoolMass q hq0.le hq1.le).avg g * a := by
    calc
      (pBiasedBoolMass q hq0.le hq1.le).avg (fun c => g c * a) =
          (pBiasedBoolMass q hq0.le hq1.le).avg (fun c => a * g c) := by
            congr 1
            funext c
            ring
      _ = a * (pBiasedBoolMass q hq0.le hq1.le).avg g := havg_const_mul a g
      _ = (pBiasedBoolMass q hq0.le hq1.le).avg g * a := by ring
  have hconst (a : ℝ) :
      (pBiasedBoolMass q hq0.le hq1.le).avg (fun _ : Bool => a) = a := by
    rw [pBiasedBoolMass_avg]
    ring
  have hmean :
      (pBiasedBoolMass q hq0.le hq1.le).avg
          (fun c => pBiasedNormalizedCenteredBool q c) = 0 :=
    pBiasedNormalizedCenteredBool_mean q hq0 hq1
  have hsecond :
      (pBiasedBoolMass q hq0.le hq1.le).avg
          (fun c => pBiasedNormalizedCenteredBool q c *
            pBiasedNormalizedCenteredBool q c) = 1 := by
    simpa [FiniteProbabilityMass.secondMoment, pow_two] using
      pBiasedNormalizedCenteredBool_secondMoment q hq0 hq1
  have hkernel (A : Bool → ℝ) (z : ℝ) :
      (pBiasedBoolMass q hq0.le hq1.le).avg
          (fun c => A c * (1 + z * pBiasedNormalizedCenteredBool q c)) =
        (pBiasedBoolMass q hq0.le hq1.le).avg A + z *
          (pBiasedBoolMass q hq0.le hq1.le).avg
            (fun c => A c * pBiasedNormalizedCenteredBool q c) := by
    unfold pBiasedBoolMass FiniteProbabilityMass.avg
    calc
      (∑ ω, (if ω then q else 1 - q) *
          (A ω * (1 + z * pBiasedNormalizedCenteredBool q ω))) =
          ∑ ω, ((if ω then q else 1 - q) * A ω +
            (if ω then q else 1 - q) *
              (z * (A ω * pBiasedNormalizedCenteredBool q ω))) := by
            apply Finset.sum_congr rfl
            intro ω _
            ring
      _ = (∑ ω, (if ω then q else 1 - q) * A ω) +
          ∑ ω, (if ω then q else 1 - q) *
            (z * (A ω * pBiasedNormalizedCenteredBool q ω)) := by
            rw [Finset.sum_add_distrib]
      _ = (∑ ω, (if ω then q else 1 - q) * A ω) + z *
          (∑ ω, (if ω then q else 1 - q) *
            (A ω * pBiasedNormalizedCenteredBool q ω)) := by
            congr 1
            calc
              (∑ ω, (if ω then q else 1 - q) *
                  (z * (A ω * pBiasedNormalizedCenteredBool q ω))) =
                  ∑ ω, z * ((if ω then q else 1 - q) *
                    (A ω * pBiasedNormalizedCenteredBool q ω)) := by
                    apply Finset.sum_congr rfl
                    intro ω _
                    ring
              _ = z * (∑ ω, (if ω then q else 1 - q) *
                    (A ω * pBiasedNormalizedCenteredBool q ω)) := by
                    rw [Finset.mul_sum]
      _ = _ := by ring
  unfold pBiasedHeadNoiseOperator
  simp only [Fin.cons_zero, Fin.tail_cons]
  simp_rw [htail]
  rw [hkernel]
  by_cases h : 0 ∈ S
  · have hfirst :
        (pBiasedBoolMass q hq0.le hq1.le).avg
            (fun c => ρ ^ (pBiasedTailSet S).card *
              (pBiasedNormalizedCenteredBool q c *
                cubeCharacter n q (pBiasedTailSet S) y)) = 0 := by
      calc
        _ = ρ ^ (pBiasedTailSet S).card *
            (pBiasedBoolMass q hq0.le hq1.le).avg
              (fun c => pBiasedNormalizedCenteredBool q c *
                cubeCharacter n q (pBiasedTailSet S) y) := by
              exact havg_const_mul _ _
        _ = ρ ^ (pBiasedTailSet S).card *
            ((pBiasedBoolMass q hq0.le hq1.le).avg
              (fun c => pBiasedNormalizedCenteredBool q c) *
                cubeCharacter n q (pBiasedTailSet S) y) := by
              rw [havg_mul_const]
        _ = 0 := by rw [hmean]; ring
    have hsecondavg :
        (pBiasedBoolMass q hq0.le hq1.le).avg
            (fun c => ρ ^ (pBiasedTailSet S).card *
              (pBiasedNormalizedCenteredBool q c *
                cubeCharacter n q (pBiasedTailSet S) y) *
              pBiasedNormalizedCenteredBool q c) =
          ρ ^ (pBiasedTailSet S).card *
            cubeCharacter n q (pBiasedTailSet S) y := by
      calc
        _ = (pBiasedBoolMass q hq0.le hq1.le).avg
            (fun c =>
              (ρ ^ (pBiasedTailSet S).card *
                cubeCharacter n q (pBiasedTailSet S) y) *
                (pBiasedNormalizedCenteredBool q c *
                  pBiasedNormalizedCenteredBool q c)) := by
              congr 1
              funext c
              ring
        _ = ρ ^ (pBiasedTailSet S).card *
            cubeCharacter n q (pBiasedTailSet S) y *
              (pBiasedBoolMass q hq0.le hq1.le).avg
                (fun c => pBiasedNormalizedCenteredBool q c *
                  pBiasedNormalizedCenteredBool q c) := by
              rw [havg_const_mul]
        _ = ρ ^ (pBiasedTailSet S).card *
            cubeCharacter n q (pBiasedTailSet S) y := by rw [hsecond]; ring
    simp only [ite_eq_left h] at *
    rw [hfirst, hsecondavg]
    rw [pBiasedCubeCharacter_split q S b y]
    rw [pBiasedTailSet_card S]
    simp [h]
    ring
  · have hfirst :
        (pBiasedBoolMass q hq0.le hq1.le).avg
            (fun _c : Bool => ρ ^ (pBiasedTailSet S).card *
              cubeCharacter n q (pBiasedTailSet S) y) =
          ρ ^ (pBiasedTailSet S).card *
            cubeCharacter n q (pBiasedTailSet S) y := by
      apply hconst
    have hsecondavg :
        (pBiasedBoolMass q hq0.le hq1.le).avg
            (fun c => ρ ^ (pBiasedTailSet S).card *
              cubeCharacter n q (pBiasedTailSet S) y *
              pBiasedNormalizedCenteredBool q c) = 0 := by
      calc
        _ = ρ ^ (pBiasedTailSet S).card *
            cubeCharacter n q (pBiasedTailSet S) y *
              (pBiasedBoolMass q hq0.le hq1.le).avg
                (fun c => pBiasedNormalizedCenteredBool q c) := by
              rw [havg_const_mul]
        _ = 0 := by rw [hmean]; ring
    simp only [ite_eq_right h, one_mul] at *
    rw [hfirst, hsecondavg]
    rw [pBiasedCubeCharacter_split q S b y]
    rw [pBiasedTailSet_card S]
    simp [h]

/-- The head/tail composition is the full p-biased spectral operator. -/
theorem pBiasedHeadTailNoiseOperator_eq_biasedNoiseOperator
    {n : ℕ} (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (ρ : ℝ)
    (f : (Fin (n + 1) → Bool) → ℝ) (x : Fin (n + 1) → Bool) :
    pBiasedHeadNoiseOperator n q hq0.le hq1.le ρ
        (pBiasedTailNoiseOperator n q ρ f) x =
      biasedNoiseOperator (n + 1) q ρ f x := by
  have hFourier :
      f = fun z : Fin (n + 1) → Bool =>
        ∑ S : Finset (Fin (n + 1)),
          cubeFourierCoeff (n + 1) q f S * cubeCharacter (n + 1) q S z := by
    funext z
    exact Boolean.cubeFourierInversion (n + 1) q hq0 hq1 f z
  rw [hFourier]
  have htail_sum :
      pBiasedTailNoiseOperator n q ρ
          (fun z : Fin (n + 1) → Bool =>
            ∑ S : Finset (Fin (n + 1)),
              cubeFourierCoeff (n + 1) q f S * cubeCharacter (n + 1) q S z) =
        (fun z : Fin (n + 1) → Bool =>
          ∑ S : Finset (Fin (n + 1)),
            cubeFourierCoeff (n + 1) q f S *
              pBiasedTailNoiseOperator n q ρ
                (cubeCharacter (n + 1) q S) z) := by
    funext z
    exact pBiasedTailNoiseOperator_sum_smul (n := n)
      (ι := Finset (Fin (n + 1))) q ρ
      (Finset.univ : Finset (Finset (Fin (n + 1))))
      (fun S => cubeFourierCoeff (n + 1) q f S)
      (fun S => cubeCharacter (n + 1) q S) z
  rw [htail_sum]
  rw [pBiasedHeadNoiseOperator_sum_smul (n := n)
    (ι := Finset (Fin (n + 1))) q hq0.le hq1.le ρ
    (Finset.univ : Finset (Finset (Fin (n + 1))))
    (fun S => cubeFourierCoeff (n + 1) q f S)
    (fun S => pBiasedTailNoiseOperator n q ρ
      (cubeCharacter (n + 1) q S)) x]
  rw [pBiasedNoiseOperator_sum_smul (n := n + 1)
    (ι := Finset (Fin (n + 1))) q ρ
    (Finset.univ : Finset (Finset (Fin (n + 1))))
    (fun S => cubeFourierCoeff (n + 1) q f S)
    (fun S => cubeCharacter (n + 1) q S) x]
  apply Finset.sum_congr rfl
  intro S _
  have hbasis :
      pBiasedHeadNoiseOperator n q hq0.le hq1.le ρ
          (pBiasedTailNoiseOperator n q ρ (cubeCharacter (n + 1) q S)) x =
        ρ ^ S.card * cubeCharacter (n + 1) q S x := by
    rw [← Fin.cons_self_tail x]
    exact pBiasedHeadTailNoiseOperator_cubeCharacter q hq0 hq1 ρ S
      (x 0) (Fin.tail x)
  rw [hbasis]
  rw [pBiasedNoiseOperator_cubeCharacter q ρ hq0 hq1 S x]

lemma pBiasedHeadNoiseOperator_eq_affine
    {n : ℕ} (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (rho : ℝ)
    (f : (Fin (n + 1) → Bool) → ℝ) (x : Fin (n + 1) → Bool) :
    pBiasedHeadNoiseOperator n q hq0.le hq1.le rho f x =
      (pBiasedBoolMass q hq0.le hq1.le).avg
        (fun c : Bool => f (Fin.cons c (Fin.tail x))) +
        rho *
          (pBiasedBoolMass q hq0.le hq1.le).avg
            (fun c : Bool =>
              f (Fin.cons c (Fin.tail x)) *
                pBiasedNormalizedCenteredBool q c) *
          pBiasedNormalizedCenteredBool q (x 0) := by
  unfold pBiasedHeadNoiseOperator FiniteProbabilityMass.avg
  calc
    (∑ ω, (pBiasedBoolMass q hq0.le hq1.le).weight ω *
        (fun c : Bool =>
          f (Fin.cons c (Fin.tail x)) *
            (1 + rho * pBiasedNormalizedCenteredBool q (x 0) *
              pBiasedNormalizedCenteredBool q c)) ω) =
        ∑ ω, ((pBiasedBoolMass q hq0.le hq1.le).weight ω *
          (fun c : Bool => f (Fin.cons c (Fin.tail x))) ω +
          (pBiasedBoolMass q hq0.le hq1.le).weight ω *
            (rho * pBiasedNormalizedCenteredBool q (x 0) *
              ((fun c : Bool => f (Fin.cons c (Fin.tail x)) *
                pBiasedNormalizedCenteredBool q c) ω))) := by
      apply Finset.sum_congr rfl
      intro ω hω
      ring
    _ = (∑ ω, (pBiasedBoolMass q hq0.le hq1.le).weight ω *
          (fun c : Bool => f (Fin.cons c (Fin.tail x))) ω) +
        ∑ ω, (rho * pBiasedNormalizedCenteredBool q (x 0)) *
          ((pBiasedBoolMass q hq0.le hq1.le).weight ω *
            (fun c : Bool => f (Fin.cons c (Fin.tail x)) *
              pBiasedNormalizedCenteredBool q c) ω) := by
      rw [Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro ω hω
      ring
    _ = (∑ ω, (pBiasedBoolMass q hq0.le hq1.le).weight ω *
          (fun c : Bool => f (Fin.cons c (Fin.tail x))) ω) +
        rho * pBiasedNormalizedCenteredBool q (x 0) *
          (∑ ω, (pBiasedBoolMass q hq0.le hq1.le).weight ω *
            (fun c : Bool => f (Fin.cons c (Fin.tail x)) *
              pBiasedNormalizedCenteredBool q c) ω) := by
      rw [Finset.mul_sum]
    _ = _ := by
      ring

/-- Every p-biased two-point function has an exact affine character expansion. -/
lemma pBiasedBool_affine_decomposition
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (g : Bool → ℝ) :
    ∀ c : Bool, g c =
      (pBiasedBoolMass q hq0.le hq1.le).avg g +
        (pBiasedBoolMass q hq0.le hq1.le).avg
          (fun d => g d * pBiasedNormalizedCenteredBool q d) *
          pBiasedNormalizedCenteredBool q c := by
  intro c
  rw [pBiasedBoolMass_avg, pBiasedBoolMass_avg]
  have hprod : 0 < q * (1 - q) := mul_pos hq0 (sub_pos.mpr hq1)
  have hsqrt : Real.sqrt (q * (1 - q)) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr hprod
  have hsq : Real.sqrt (q * (1 - q)) ^ (2 : ℕ) = q * (1 - q) :=
    Real.sq_sqrt hprod.le
  cases c <;>
    simp [pBiasedNormalizedCenteredBool, pBiasedCenteredBool] <;>
    field_simp [hsqrt] <;>
    rw [hsq] <;>
    ring

lemma pBiasedHeadNoise_fiber_lpNorm_le
    {n : ℕ} (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    {r : ℝ} (hr : 2 ≤ r) (f : (Fin (n + 1) → Bool) → ℝ)
    (y : Fin n → Bool) :
    lpNormReal (pBiasedBoolMass q hq0.le hq1.le) r
        (fun b : Bool =>
          pBiasedHeadNoiseOperator n q hq0.le hq1.le
            (pBiasedHypercontractiveEta q r) f (Fin.cons b y)) ≤
      l2Norm (pBiasedBoolMass q hq0.le hq1.le)
        (fun b : Bool => f (Fin.cons b y)) := by
  let g : Bool → ℝ := fun c => f (Fin.cons c y)
  let a : ℝ := (pBiasedBoolMass q hq0.le hq1.le).avg g
  let bcoef : ℝ :=
    (pBiasedBoolMass q hq0.le hq1.le).avg
      (fun c => g c * pBiasedNormalizedCenteredBool q c)
  have hdecomp : ∀ c : Bool, g c = a + bcoef *
      pBiasedNormalizedCenteredBool q c := by
    intro c
    dsimp [a, bcoef]
    exact pBiasedBool_affine_decomposition q hq0 hq1 g c
  have hhead : ∀ b : Bool,
      pBiasedHeadNoiseOperator n q hq0.le hq1.le
          (pBiasedHypercontractiveEta q r) f (Fin.cons b y) =
        a + pBiasedHypercontractiveEta q r * bcoef *
          pBiasedNormalizedCenteredBool q b := by
    intro b
    rw [pBiasedHeadNoiseOperator_eq_affine (q := q) hq0 hq1]
    simp only [Fin.cons_zero, Fin.tail_cons]
    rw [show (fun c : Bool => f (Fin.cons c y)) = g by rfl]
  have hhc :=
    pBiasedNormalizedCenteredBool_affine_hypercontractive q hq0 hq1 hr a bcoef
  calc
    lpNormReal (pBiasedBoolMass q hq0.le hq1.le) r
        (fun b : Bool =>
          pBiasedHeadNoiseOperator n q hq0.le hq1.le
            (pBiasedHypercontractiveEta q r) f (Fin.cons b y)) =
      lpNormReal (pBiasedBoolMass q hq0.le hq1.le) r
        (fun b : Bool =>
          a + pBiasedHypercontractiveEta q r * bcoef *
            pBiasedNormalizedCenteredBool q b) := by
          congr 1
          funext b
          exact hhead b
    _ ≤ l2Norm (pBiasedBoolMass q hq0.le hq1.le)
        (fun b : Bool => a + bcoef *
          pBiasedNormalizedCenteredBool q b) := hhc
    _ = l2Norm (pBiasedBoolMass q hq0.le hq1.le)
        (fun b : Bool => f (Fin.cons b y)) := by
          congr 1
          funext b
          exact (hdecomp b).symm

lemma pBiasedCubeMass_head_tail_avg_swap
    {n : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (H : Bool → (Fin n → Bool) → ℝ) :
    (pBiasedBoolMass q hq0 hq1).avg
        (fun b => (pBiasedCubeMass n q hq0 hq1).avg (H b)) =
      (pBiasedCubeMass n q hq0 hq1).avg
        (fun y => (pBiasedBoolMass q hq0 hq1).avg (fun b => H b y)) := by
  unfold FiniteProbabilityMass.avg
  calc
    ∑ b : Bool, (pBiasedBoolMass q hq0 hq1).weight b *
        (∑ y : Fin n → Bool, (pBiasedCubeMass n q hq0 hq1).weight y * H b y) =
      ∑ b : Bool, ∑ y : Fin n → Bool,
        (pBiasedBoolMass q hq0 hq1).weight b *
          ((pBiasedCubeMass n q hq0 hq1).weight y * H b y) := by
            apply Finset.sum_congr rfl
            intro b hb
            rw [Finset.mul_sum]
    _ = ∑ y : Fin n → Bool, ∑ b : Bool,
        (pBiasedBoolMass q hq0 hq1).weight b *
          ((pBiasedCubeMass n q hq0 hq1).weight y * H b y) := by
            rw [Finset.sum_comm]
    _ = ∑ y : Fin n → Bool, (pBiasedCubeMass n q hq0 hq1).weight y *
        (∑ b : Bool, (pBiasedBoolMass q hq0 hq1).weight b * H b y) := by
            apply Finset.sum_congr rfl
            intro y hy
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b hb
            ring

theorem pBiasedHeadNoise_lpNorm_le_tail_fiber_l2
    {n : ℕ} (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    {r : ℝ} (hr : 2 ≤ r) (f : (Fin (n + 1) → Bool) → ℝ) :
    lpNormReal
        (pBiasedCubeMass (n + 1) q hq0.le hq1.le) r
        (pBiasedHeadNoiseOperator n q hq0.le hq1.le
          (pBiasedHypercontractiveEta q r) f) ≤
      lpNormReal (pBiasedCubeMass n q hq0.le hq1.le) r
        (fun y : Fin n → Bool =>
          l2Norm (pBiasedBoolMass q hq0.le hq1.le)
            (fun b : Bool => f (Fin.cons b y))) := by
  have hrpos : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hmoment :
      lpMomentReal
          (pBiasedCubeMass (n + 1) q hq0.le hq1.le) r
          (pBiasedHeadNoiseOperator n q hq0.le hq1.le
            (pBiasedHypercontractiveEta q r) f) ≤
        lpMomentReal (pBiasedCubeMass n q hq0.le hq1.le) r
          (fun y : Fin n → Bool =>
            l2Norm (pBiasedBoolMass q hq0.le hq1.le)
              (fun b : Bool => f (Fin.cons b y))) := by
    unfold lpMomentReal
    rw [pBiasedCubeMass_succ_avg_eq_head_tail q hq0.le hq1.le]
    rw [pBiasedCubeMass_head_tail_avg_swap]
    apply (pBiasedCubeMass n q hq0.le hq1.le).avg_le_of_pointwise
    intro y
    have hfiber :=
      pBiasedHeadNoise_fiber_lpNorm_le q hq0 hq1 hr f y
    have hpow :=
      Real.rpow_le_rpow
        (lpNormReal_nonneg (pBiasedBoolMass q hq0.le hq1.le) r
          (fun b : Bool =>
            pBiasedHeadNoiseOperator n q hq0.le hq1.le
              (pBiasedHypercontractiveEta q r) f (Fin.cons b y)))
        hfiber (show 0 ≤ r by linarith)
    have hleft :
        (lpNormReal (pBiasedBoolMass q hq0.le hq1.le) r
          (fun b : Bool =>
            pBiasedHeadNoiseOperator n q hq0.le hq1.le
              (pBiasedHypercontractiveEta q r) f (Fin.cons b y))) ^ r =
          lpMomentReal (pBiasedBoolMass q hq0.le hq1.le) r
            (fun b : Bool =>
              pBiasedHeadNoiseOperator n q hq0.le hq1.le
                (pBiasedHypercontractiveEta q r) f (Fin.cons b y)) := by
      unfold lpNormReal
      exact Real.rpow_inv_rpow
        (lpMomentReal_nonneg _ _ _) (ne_of_gt hrpos)
    rw [hleft] at hpow
    have hL20 :
        0 ≤ l2Norm (pBiasedBoolMass q hq0.le hq1.le)
          (fun b : Bool => f (Fin.cons b y)) :=
      l2Norm_nonneg _ _
    simpa [lpMomentReal, abs_of_nonneg hL20] using hpow
  unfold lpNormReal
  exact Real.rpow_le_rpow
    (lpMomentReal_nonneg _ _ _) hmoment
    (inv_nonneg.mpr hrpos.le)

/-- Mixed-norm inequality: for a `q`-biased bit `b`, a finite probability mass `Q` and `r ≥ 2`,
`‖ y ↦ ‖F(·, y)‖_{L²(b)} ‖_{L^r(Q)} ≤ ‖ b ↦ ‖F(b, ·)‖_{L^r(Q)} ‖_{L²(b)}`. -/
theorem pBiasedBool_mixed_l2_lp
    {Ω : Type*} [Fintype Ω] (Q : FiniteProbabilityMass Ω)
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    {r : ℝ} (hr : 2 ≤ r) (F : Bool → Ω → ℝ) :
    lpNormReal Q r
        (fun y => l2Norm (pBiasedBoolMass q hq0.le hq1.le)
          (fun b => F b y)) ≤
      l2Norm (pBiasedBoolMass q hq0.le hq1.le)
        (fun b => lpNormReal Q r (F b)) := by
  have hrpos : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hp : 1 ≤ r / 2 := by linarith
  let G0 : Ω → ℝ := fun y => Real.sqrt (1 - q) * F false y
  let G1 : Ω → ℝ := fun y => Real.sqrt q * F true y
  have hq1nonneg : 0 ≤ 1 - q := sub_nonneg.mpr hq1.le
  have hfiber (y : Ω) :
      l2Norm (pBiasedBoolMass q hq0.le hq1.le)
          (fun b => F b y) =
        Real.sqrt ((G0 y) ^ (2 : ℕ) + (G1 y) ^ (2 : ℕ)) := by
    unfold l2Norm FiniteProbabilityMass.secondMoment
    rw [pBiasedBoolMass_avg]
    have hs0 : Real.sqrt (1 - q) ^ (2 : ℕ) = 1 - q :=
      Real.sq_sqrt hq1nonneg
    have hs1 : Real.sqrt q ^ (2 : ℕ) = q :=
      Real.sq_sqrt hq0.le
    simp [G0, G1, mul_pow, hs0, hs1]
  have hleft_sq :
      (lpNormReal Q r
          (fun y => l2Norm (pBiasedBoolMass q hq0.le hq1.le)
            (fun b => F b y))) ^ (2 : ℕ) =
        lpNormReal Q (r / 2)
          (fun y => (G0 y) ^ (2 : ℕ) + (G1 y) ^ (2 : ℕ)) := by
    calc
      (lpNormReal Q r
          (fun y => l2Norm (pBiasedBoolMass q hq0.le hq1.le)
            (fun b => F b y))) ^ (2 : ℕ) =
          lpNormReal Q (r / 2)
            (fun y =>
              (l2Norm (pBiasedBoolMass q hq0.le hq1.le)
                (fun b => F b y)) ^ (2 : ℕ)) := by
            symm
            exact lpNormReal_sq_eq_sq_lpNormReal Q hrpos
              (fun y => l2Norm (pBiasedBoolMass q hq0.le hq1.le)
                (fun b => F b y))
      _ = lpNormReal Q (r / 2)
          (fun y => (G0 y) ^ (2 : ℕ) + (G1 y) ^ (2 : ℕ)) := by
            congr 1
            funext y
            rw [hfiber y]
            exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have htri :=
    lpNormReal_add_le Q hp (fun y => (G0 y) ^ (2 : ℕ))
      (fun y => (G1 y) ^ (2 : ℕ))
  have hsq_bound :
      (lpNormReal Q r
          (fun y => l2Norm (pBiasedBoolMass q hq0.le hq1.le)
            (fun b => F b y))) ^ (2 : ℕ) ≤
        (lpNormReal Q r (F false)) ^ (2 : ℕ) * (1 - q) +
          (lpNormReal Q r (F true)) ^ (2 : ℕ) * q := by
    rw [hleft_sq]
    calc
      lpNormReal Q (r / 2)
          (fun y => (G0 y) ^ (2 : ℕ) + (G1 y) ^ (2 : ℕ)) ≤
          lpNormReal Q (r / 2) (fun y => (G0 y) ^ (2 : ℕ)) +
            lpNormReal Q (r / 2) (fun y => (G1 y) ^ (2 : ℕ)) := htri
      _ = (lpNormReal Q r G0) ^ (2 : ℕ) +
          (lpNormReal Q r G1) ^ (2 : ℕ) := by
            rw [lpNormReal_sq_eq_sq_lpNormReal Q hrpos G0]
            rw [lpNormReal_sq_eq_sq_lpNormReal Q hrpos G1]
      _ = (Real.sqrt (1 - q) * lpNormReal Q r (F false)) ^ (2 : ℕ) +
          (Real.sqrt q * lpNormReal Q r (F true)) ^ (2 : ℕ) := by
            have hG0 : lpNormReal Q r G0 =
                Real.sqrt (1 - q) * lpNormReal Q r (F false) := by
              dsimp [G0]
              rw [lpNormReal_smul Q hrpos]
              rw [abs_of_nonneg (Real.sqrt_nonneg _)]
            have hG1 : lpNormReal Q r G1 =
                Real.sqrt q * lpNormReal Q r (F true) := by
              dsimp [G1]
              rw [lpNormReal_smul Q hrpos]
              rw [abs_of_nonneg (Real.sqrt_nonneg _)]
            rw [hG0, hG1]
      _ = (lpNormReal Q r (F false)) ^ (2 : ℕ) * (1 - q) +
          (lpNormReal Q r (F true)) ^ (2 : ℕ) * q := by
            have hs0 : Real.sqrt (1 - q) ^ (2 : ℕ) = 1 - q :=
              Real.sq_sqrt hq1nonneg
            have hs1 : Real.sqrt q ^ (2 : ℕ) = q :=
              Real.sq_sqrt hq0.le
            rw [mul_pow, mul_pow, hs0, hs1]
            ring
  have hright_sq :
      (l2Norm (pBiasedBoolMass q hq0.le hq1.le)
          (fun b => lpNormReal Q r (F b))) ^ (2 : ℕ) =
        (lpNormReal Q r (F false)) ^ (2 : ℕ) * (1 - q) +
          (lpNormReal Q r (F true)) ^ (2 : ℕ) * q := by
    unfold l2Norm FiniteProbabilityMass.secondMoment
    rw [pBiasedBoolMass_avg]
    have hnonneg :
        0 ≤ (1 - q) * (lpNormReal Q r (F false)) ^ (2 : ℕ) +
          q * (lpNormReal Q r (F true)) ^ (2 : ℕ) :=
      add_nonneg
        (mul_nonneg hq1nonneg (sq_nonneg _))
        (mul_nonneg hq0.le (sq_nonneg _))
    rw [Real.sq_sqrt hnonneg]
    ring
  have hsq :
      (lpNormReal Q r
          (fun y => l2Norm (pBiasedBoolMass q hq0.le hq1.le)
            (fun b => F b y))) ^ (2 : ℕ) ≤
        (l2Norm (pBiasedBoolMass q hq0.le hq1.le)
          (fun b => lpNormReal Q r (F b))) ^ (2 : ℕ) := by
    rw [hright_sq]
    exact hsq_bound
  nlinarith [lpNormReal_nonneg Q r
      (fun y => l2Norm (pBiasedBoolMass q hq0.le hq1.le)
        (fun b => F b y)),
    l2Norm_nonneg (pBiasedBoolMass q hq0.le hq1.le)
      (fun b => lpNormReal Q r (F b))]

/-! The remaining declarations close the dimension induction. -/

/-- The `L²` norm on the `(n+1)`-cube is the `L²` norm, over the head bit, of the `L²` norms of
the tail fibers. -/
theorem pBiasedCubeMass_succ_l2_eq_head_tail
    {n : ℕ} (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (f : (Fin (n + 1) → Bool) → ℝ) :
    l2Norm (pBiasedCubeMass (n + 1) q hq0.le hq1.le) f =
      l2Norm (pBiasedBoolMass q hq0.le hq1.le)
        (fun b => l2Norm (pBiasedCubeMass n q hq0.le hq1.le)
          (fun y => f (Fin.cons b y))) := by
  unfold l2Norm
  congr 1
  unfold FiniteProbabilityMass.secondMoment
  rw [pBiasedCubeMass_succ_avg_eq_head_tail q hq0.le hq1.le
    (fun x => f x ^ (2 : ℕ))]
  apply congrArg (pBiasedBoolMass q hq0.le hq1.le).avg
  funext b
  have hnonneg :
      0 ≤ (pBiasedCubeMass n q hq0.le hq1.le).avg
        (fun y => f (Fin.cons b y) ^ (2 : ℕ)) :=
    FiniteProbabilityMass.secondMoment_nonneg _ _
  rw [Real.sq_sqrt hnonneg]

/-- The zero-dimensional p-biased spectral operator is the identity. -/
lemma pBiasedNoiseOperator_zero
    (q ρ : ℝ) (f : (Fin 0 → Bool) → ℝ) (x : Fin 0 → Bool) :
    biasedNoiseOperator 0 q ρ f x = f x := by
  unfold biasedNoiseOperator
  rw [Fintype.sum_unique]
  have hS : (default : Finset (Fin 0)) = ∅ := Subsingleton.elim _ _
  rw [hS]
  simp [cubeFourierCoeff, cubeInner, cubeWeight, cubeCharacter]
  rw [show x = (default : Fin 0 → Bool) from Subsingleton.elim _ _]
  exact congrArg f (Subsingleton.elim _ _)

/-- In dimension zero, the p-biased `L^r` and `L²` norms coincide. -/
theorem pBiasedCubeMass_zero_lpNormReal_eq_l2Norm
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    {r : ℝ} (hr : 2 ≤ r) (f : (Fin 0 → Bool) → ℝ) :
    lpNormReal (pBiasedCubeMass 0 q hq0.le hq1.le) r f =
      l2Norm (pBiasedCubeMass 0 q hq0.le hq1.le) f := by
  have hrpos : 0 < r := lt_of_lt_of_le (by norm_num) hr
  let x0 : Fin 0 → Bool := fun i => Fin.elim0 i
  have hfun : f = fun _ => f x0 := by
    funext x
    exact congrArg f (Subsingleton.elim _ _)
  rw [hfun]
  rw [lpNormReal_const (pBiasedCubeMass 0 q hq0.le hq1.le) hrpos (f x0)]
  unfold l2Norm FiniteProbabilityMass.secondMoment
  unfold Probability.FiniteProbabilityMass.avg
  rw [Fintype.sum_unique]
  simp [pBiasedCubeMass, cubeWeight]
  rw [Real.sqrt_sq_eq_abs]

/-- Dimension-independent p-biased hypercontractivity on the Boolean cube: for `r ≥ 2` and
`η = pBiasedHypercontractiveEta q r`, `‖T_η f‖_r ≤ ‖f‖₂` under `μ_q`, for every `n`. -/
theorem pBiasedCube_hypercontractive
    {n : ℕ} (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    {r : ℝ} (hr : 2 ≤ r)
    (f : (Fin n → Bool) → ℝ) :
    lpNormReal (pBiasedCubeMass n q hq0.le hq1.le) r
      (biasedNoiseOperator n q (pBiasedHypercontractiveEta q r) f) ≤
      l2Norm (pBiasedCubeMass n q hq0.le hq1.le) f := by
  induction n with
  | zero =>
      have hnoise :
          biasedNoiseOperator 0 q (pBiasedHypercontractiveEta q r) f = f := by
        funext x
        exact pBiasedNoiseOperator_zero q
          (pBiasedHypercontractiveEta q r) f x
      rw [hnoise]
      exact (pBiasedCubeMass_zero_lpNormReal_eq_l2Norm q hq0 hq1 hr f).le
  | succ n ih =>
      let ρ := pBiasedHypercontractiveEta q r
      calc
        lpNormReal (pBiasedCubeMass (n + 1) q hq0.le hq1.le) r
            (biasedNoiseOperator (n + 1) q ρ f) =
            lpNormReal (pBiasedCubeMass (n + 1) q hq0.le hq1.le) r
              (fun x =>
                pBiasedHeadNoiseOperator n q hq0.le hq1.le ρ
                  (pBiasedTailNoiseOperator n q ρ f) x) := by
          congr 1
          funext x
          exact (pBiasedHeadTailNoiseOperator_eq_biasedNoiseOperator
            q hq0 hq1 ρ f x).symm
        _ ≤ lpNormReal (pBiasedCubeMass n q hq0.le hq1.le) r
            (fun y => l2Norm (pBiasedBoolMass q hq0.le hq1.le)
              (fun b => pBiasedTailNoiseOperator n q ρ f (Fin.cons b y))) :=
          pBiasedHeadNoise_lpNorm_le_tail_fiber_l2 q hq0 hq1 hr
            (pBiasedTailNoiseOperator n q ρ f)
        _ ≤ l2Norm (pBiasedBoolMass q hq0.le hq1.le)
            (fun b => lpNormReal (pBiasedCubeMass n q hq0.le hq1.le) r
              (fun y => pBiasedTailNoiseOperator n q ρ f (Fin.cons b y))) :=
          pBiasedBool_mixed_l2_lp
            (pBiasedCubeMass n q hq0.le hq1.le) q hq0 hq1 hr
            (fun b y => pBiasedTailNoiseOperator n q ρ f (Fin.cons b y))
        _ ≤ l2Norm (pBiasedBoolMass q hq0.le hq1.le)
            (fun b => l2Norm (pBiasedCubeMass n q hq0.le hq1.le)
              (fun y => f (Fin.cons b y))) := by
          have htail (b : Bool) :
              lpNormReal (pBiasedCubeMass n q hq0.le hq1.le) r
                  (fun y => pBiasedTailNoiseOperator n q ρ f
                    (Fin.cons b y)) ≤
                l2Norm (pBiasedCubeMass n q hq0.le hq1.le)
                  (fun y => f (Fin.cons b y)) := by
            simpa [pBiasedTailNoiseOperator] using
              (ih (fun y => f (Fin.cons b y)))
          change Real.sqrt
              ((pBiasedBoolMass q hq0.le hq1.le).secondMoment
                (fun b => lpNormReal (pBiasedCubeMass n q hq0.le hq1.le) r
                  (fun y => pBiasedTailNoiseOperator n q ρ f
                    (Fin.cons b y)))) ≤
            Real.sqrt
              ((pBiasedBoolMass q hq0.le hq1.le).secondMoment
                (fun b => l2Norm (pBiasedCubeMass n q hq0.le hq1.le)
                  (fun y => f (Fin.cons b y))))
          apply Real.sqrt_le_sqrt
          unfold FiniteProbabilityMass.secondMoment
          apply (pBiasedBoolMass q hq0.le hq1.le).avg_le_of_pointwise
          intro b
          have hleft := lpNormReal_nonneg
            (pBiasedCubeMass n q hq0.le hq1.le) r
            (fun y => pBiasedTailNoiseOperator n q ρ f
              (Fin.cons b y))
          have hright := l2Norm_nonneg
            (pBiasedCubeMass n q hq0.le hq1.le)
            (fun y => f (Fin.cons b y))
          exact sq_le_sq' (by linarith) (htail b)
        _ = l2Norm (pBiasedCubeMass (n + 1) q hq0.le hq1.le) f :=
          (pBiasedCubeMass_succ_l2_eq_head_tail q hq0 hq1 f).symm

end

end PBiasedCubeTensorization
end Boolean
