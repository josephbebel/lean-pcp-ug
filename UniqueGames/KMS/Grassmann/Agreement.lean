import Grassmann.Counting.Containment
import UniqueGames.DKKMS.ListDecoding.FlagSampling
import UniqueGames.DKKMS.AgreementTest.GlobalAgreement
import Grassmann.Counting.GrCardLower
import UniqueGames.DKKMS.AgreementTest.RandomTable
import UniqueGames.DKKMS.AgreementTest.WindowGrassmann
import UniqueGames.Walk.DictatorSubspaces
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Grassmann.HGraph.FourierCoeff
import Probability.Average.Fubini
import Probability.Average.L2
import Probability.Average.Sigma
import Boolean.Fourier.Walsh

/-!
# KMS Theorem B.1: the `ell`-space versus `t`-space agreement test

This file proves Theorem B.1 of Khot–Minzer–Safra (KMS), *On Independent Sets, 2-to-2 Games and
Grassmann Graphs* (Theorem D.1 in the STOC version), as `agreement_ellVsT`: if a table `F` on
`ell`-spaces and a table `A` on `t`-spaces, `t = ⌊ell/10⌋`, pass the restriction test
(`ellVsTValue`) with probability `δ`, then some global linear function agrees with `F` on a
`δ³/300` fraction of the `ell`-spaces.  The proof follows the paper's Appendix B:

* Appendix B.1, the Gowers test: the acceptance probability of the vector-valued Gowers test is
  a fourth-power Fourier mass (`gowersValue_eq_fourierFourthMass`, Lemma B.3), and a large
  Fourier coefficient of the tuple encoding of `A` yields a global linear function agreeing with
  `A` (`exists_global_of_baseline_add_le_gowersValue_sqrt`), using the random-basis lemma (Lemma
  C.3) and the dependent-tuple bound (Fact C.4);
* Appendix B.2, agreement with `ell`-spaces: the local/global Gowers comparison, the
  concentration on the set `B*`, and the hyperplane loss, assembled in
  `exists_global_agreement_of_excess`.

The proof of the paper's off-`B*` randomization step has a gap (`ERRATA.md` E1); the proof here
closes it with the same constant `δ³/300`.  The Dinur–Khot–Kindler–Minzer–Safra (DKKMS)
two-`ell`-space test is reduced to this test in
`UniqueGames.DKKMS.AgreementTest.SmallIntersection`.
-/

noncomputable section

namespace UniqueGames.KMS


open scoped BigOperators

/-! ## KMS Appendix B.1: the scalar Gowers identity -/

open Classical Boolean Grassmann

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- The canonical identification of Boolean bits with `F2`. -/
def boolF2Equiv : Bool ≃ F2 :=
  finTwoEquiv.symm.trans (ZMod.finEquiv 2).toEquiv

/-- Flattening a Boolean cube indexed by `(tuple coordinate, vector
coordinate)` is the tuple space used by the Grassmann encoding. -/
def cubeTupleEquiv (t ell : ℕ) :
    Cube.Ω (Fin t × Fin ell) ≃ HVertex (Fin t) (Fin ell → F2) where
  toFun x i j := boolF2Equiv (x (i, j))
  invFun x p := boolF2Equiv.symm (x p.1 p.2)
  left_inv x := by
    funext p
    simp
  right_inv x := by
    funext i j
    simp

/-- The `i`th ambient Walsh frequency obtained by splitting a Boolean-cube
frequency along the tuple-coordinate axis. -/
def walshRowFrequency {t ell : ℕ} (S : Finset (Fin t × Fin ell)) :
    Fin t → Fin ell → F2 :=
  fun i j => if (i, j) ∈ S then 1 else 0

/-- The sign representation of an `F2` bit. -/
def f2Sign (a : F2) : ℝ :=
  Cube.sgn (boolF2Equiv.symm a)

@[simp] theorem f2Sign_zero : f2Sign 0 = 1 := by
  norm_num [f2Sign, boolF2Equiv, Cube.sgn, finTwoEquiv]

theorem f2Sign_sq (a : F2) : f2Sign a ^ 2 = 1 := by
  rcases b : boolF2Equiv.symm a with _ | _ <;>
    norm_num [f2Sign, b, Cube.sgn]

@[simp] theorem abs_f2Sign (a : F2) : |f2Sign a| = 1 := by
  rcases sq_eq_one_iff.mp (f2Sign_sq a) with h | h <;> rw [h] <;> norm_num

theorem f2Sign_injective : Function.Injective f2Sign := by
  intro a b h
  apply boolF2Equiv.symm.injective
  rcases ha : boolF2Equiv.symm a with _ | _ <;>
    rcases hb : boolF2Equiv.symm b with _ | _ <;>
    simp_all [f2Sign, Cube.sgn] <;> norm_num at h

/-- The Boolean-cube sign convention agrees with the tuple-character sign
convention after the canonical identification with `F2`. -/
theorem cube_sgn_eq_hGraph_f2Sign (b : Bool) :
    Cube.sgn b = Grassmann.f2Sign (boolF2Equiv b) := by
  cases b <;>
    norm_num [Cube.sgn, Grassmann.f2Sign, boolF2Equiv, finTwoEquiv]

/-- The local sign convention `f2Sign` coincides with `Grassmann.f2Sign`. -/
theorem f2Sign_eq_hGraph_f2Sign (a : F2) :
    f2Sign a = Grassmann.f2Sign a := by
  unfold f2Sign
  simpa using cube_sgn_eq_hGraph_f2Sign (boolF2Equiv.symm a)

/-- **KMS Appendix B.1, coefficient inspection.**  Splitting a Walsh
frequency on the flattened Boolean cube into its tuple rows gives the tuple
character `hCharacter` for the `F2` dot pairing. -/
theorem cube_chi_eq_hCharacter {t ell : ℕ}
    (S : Finset (Fin t × Fin ell)) (x : Cube.Ω (Fin t × Fin ell)) :
    Cube.χ S x =
      hCharacter (UniqueGames.dotPairing (ι := Fin ell))
        (walshRowFrequency S) (cubeTupleEquiv t ell x) := by
  unfold hCharacter Grassmann.walsh
  simp only [UniqueGames.dotPairing_apply, UniqueGames.dot,
    walshRowFrequency]
  simp_rw [Grassmann.f2Sign_sum]
  simp only [ite_mul, one_mul, zero_mul]
  change Cube.χ S x =
    ∏ i : Fin t, ∏ j : Fin ell,
      Grassmann.f2Sign
        (if (i, j) ∈ S then boolF2Equiv (x (i, j)) else 0)
  rw [← Fintype.prod_prod_type (fun p : Fin t × Fin ell =>
    Grassmann.f2Sign
      (if p ∈ S then boolF2Equiv (x p) else 0))]
  unfold Cube.χ
  simp only [cube_sgn_eq_hGraph_f2Sign, apply_ite,
    Grassmann.f2Sign_zero]
  calc
    (∏ p ∈ S, Grassmann.f2Sign (boolF2Equiv (x p))) =
        ∏ p ∈ S,
          if p ∈ S then
            Grassmann.f2Sign (boolF2Equiv (x p))
          else 1 := by
            simp
    _ = ∏ p ∈ Finset.univ,
          if p ∈ S then
            Grassmann.f2Sign (boolF2Equiv (x p))
          else 1 := by
            apply Finset.prod_subset
            · simp
            · intro p _ hp
              simp [hp]

/-- **KMS Appendix B.1, Fourier coefficients under flattening.**  A Walsh
coefficient of a function pulled back to the flattened Boolean cube is the
tuple-space Fourier coefficient at the corresponding row frequencies. -/
theorem cube_fhat_comp_cubeTupleEquiv_eq_fourierCoeff {t ell : ℕ}
    (f : HVertex (Fin t) (Fin ell → F2) → ℝ)
    (S : Finset (Fin t × Fin ell)) :
    Cube.fhat (fun x => f (cubeTupleEquiv t ell x)) S =
      Grassmann.fourierCoeff
        (UniqueGames.dotPairing (ι := Fin ell)) f
        (walshRowFrequency S) := by
  unfold Cube.fhat Cube.ip Cube.avg Grassmann.fourierCoeff Probability.avg
  rw [Fintype.card_congr (cubeTupleEquiv t ell)]
  rw [← Equiv.sum_comp (cubeTupleEquiv t ell)
    (fun w : HVertex (Fin t) (Fin ell → F2) =>
      f w * hCharacter (UniqueGames.dotPairing (ι := Fin ell))
        (walshRowFrequency S) w)]
  rw [one_div, div_eq_mul_inv,
    mul_comm (∑ i, f (cubeTupleEquiv t ell i) *
      hCharacter (UniqueGames.dotPairing (ι := Fin ell))
        (walshRowFrequency S) (cubeTupleEquiv t ell i))]
  apply congrArg (fun z : ℝ =>
    (Fintype.card (HVertex (Fin t) (Fin ell → F2)) : ℝ)⁻¹ * z)
  apply Finset.sum_congr rfl
  intro x _
  change f (cubeTupleEquiv t ell x) * Cube.χ S x = _
  rw [cube_chi_eq_hCharacter]

/-- Addition in `F2` becomes multiplication of signs. -/
theorem f2Sign_add (a b : F2) :
    f2Sign (a + b) = f2Sign a * f2Sign b := by
  let ba := boolF2Equiv.symm a
  let bb := boolF2Equiv.symm b
  have ha : a = boolF2Equiv ba := by simp [ba]
  have hb : b = boolF2Equiv bb := by simp [bb]
  rw [ha, hb]
  rcases ba <;> rcases bb <;>
    norm_num [f2Sign, boolF2Equiv, Cube.sgn] <;> decide

/-- Pointwise multiplication in the sign model, represented as XOR in the
Boolean model of the Walsh–Fourier analysis on `Cube.Ω`. -/
def cubeXor (x y : Cube.Ω ι) : Cube.Ω ι :=
  fun i => Bool.xor (x i) (y i)

/-- Boolean XOR becomes vector addition under `cubeTupleEquiv`. -/
theorem cubeTupleEquiv_cubeXor {t ell : ℕ}
    (x y : Cube.Ω (Fin t × Fin ell)) :
    cubeTupleEquiv t ell (cubeXor x y) =
      cubeTupleEquiv t ell x + cubeTupleEquiv t ell y := by
  funext i j
  change boolF2Equiv (Bool.xor (x (i, j)) (y (i, j))) =
    boolF2Equiv (x (i, j)) + boolF2Equiv (y (i, j))
  cases x (i, j) <;> cases y (i, j) <;> decide

@[simp] theorem sgn_xor (a b : Bool) :
    Cube.sgn (Bool.xor a b) = Cube.sgn a * Cube.sgn b := by
  cases a <;> cases b <;> norm_num [Cube.sgn]

omit [Fintype ι] [DecidableEq ι] in
/-- Walsh characters turn pointwise XOR into multiplication. -/
theorem chi_cubeXor (S : Finset ι) (x y : Cube.Ω ι) :
    Cube.χ S (cubeXor x y) = Cube.χ S x * Cube.χ S y := by
  unfold Cube.χ cubeXor
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => sgn_xor (x i) (y i)

/-- Pull a constant through a uniform Boolean-cube average. -/
theorem cube_avg_const_mul (c : ℝ) (f : Cube.Ω ι → ℝ) :
    Cube.avg (fun x => c * f x) = c * Cube.avg f := by
  unfold Cube.avg
  rw [← Finset.mul_sum]
  ring

/-- Commute a finite sum with a uniform Boolean-cube average. -/
theorem cube_avg_sum {β : Type*} [DecidableEq β] (s : Finset β)
    (f : β → Cube.Ω ι → ℝ) :
    Cube.avg (fun x => ∑ b ∈ s, f b x) = ∑ b ∈ s, Cube.avg (f b) := by
  unfold Cube.avg
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- Commute a finite sum with the three independent averages in the Gowers
test. -/
theorem cube_avg3_sum {β : Type*} [DecidableEq β] (s : Finset β)
    (f : β → Cube.Ω ι → Cube.Ω ι → Cube.Ω ι → ℝ) :
    Cube.avg (fun x => Cube.avg (fun y => Cube.avg (fun z => ∑ b ∈ s, f b x y z))) =
      ∑ b ∈ s, Cube.avg (fun x => Cube.avg (fun y => Cube.avg (fun z => f b x y z))) := by
  calc
    Cube.avg (fun x => Cube.avg (fun y => Cube.avg (fun z => ∑ b ∈ s, f b x y z)))
      = Cube.avg (fun x => Cube.avg (fun y => ∑ b ∈ s, Cube.avg (fun z => f b x y z))) := by
          apply congrArg Cube.avg
          funext x
          apply congrArg Cube.avg
          funext y
          exact cube_avg_sum s fun b z => f b x y z
    _ = Cube.avg (fun x => ∑ b ∈ s, Cube.avg (fun y => Cube.avg (fun z => f b x y z))) := by
          apply congrArg Cube.avg
          funext x
          exact cube_avg_sum s fun b y => Cube.avg fun z => f b x y z
    _ = ∑ b ∈ s, Cube.avg (fun x => Cube.avg (fun y => Cube.avg (fun z => f b x y z))) :=
      cube_avg_sum s fun b x => Cube.avg fun y => Cube.avg fun z => f b x y z

/-- A product in three independent cube variables factors into the product of
its three averages. -/
theorem cube_avg3_separable (c : ℝ) (a b d : Cube.Ω ι → ℝ) :
    Cube.avg (fun x => Cube.avg (fun y => Cube.avg (fun z => c * a x * b y * d z))) =
      c * Cube.avg a * Cube.avg b * Cube.avg d := by
  have hz : ∀ x y, Cube.avg (fun z => c * a x * b y * d z) =
      (c * a x * b y) * Cube.avg d := by
    intro x y
    exact cube_avg_const_mul (c * a x * b y) d
  simp_rw [hz]
  have hy : ∀ x, Cube.avg (fun y => c * a x * b y * Cube.avg d) =
      (c * a x * Cube.avg d) * Cube.avg b := by
    intro x
    rw [show (fun y => c * a x * b y * Cube.avg d) =
      fun y => (c * a x * Cube.avg d) * b y by funext y; ring]
    exact cube_avg_const_mul (c * a x * Cube.avg d) b
  simp_rw [hy]
  rw [show (fun x => c * a x * Cube.avg d * Cube.avg b) =
    fun x => (c * Cube.avg d * Cube.avg b) * a x by funext x; ring]
  rw [cube_avg_const_mul]
  ring

/-- **KMS Lemma B.3, scalar Fourier step.**  The fourfold correlation used
by the Gowers test is the fourth-power mass of the Fourier coefficients. -/
theorem cube_fourfold_correlation (f : Cube.Ω ι → ℝ) :
    Cube.avg (fun x => Cube.avg (fun y => Cube.avg (fun z =>
      f x * f y * f z * f (cubeXor x (cubeXor y z))))) =
      ∑ S : Finset ι, Cube.fhat f S ^ 4 := by
  have hchi : ∀ S : Finset ι, ∀ x y z : Cube.Ω ι,
      Cube.χ S (cubeXor x (cubeXor y z)) =
        Cube.χ S x * Cube.χ S y * Cube.χ S z := by
    intro S x y z
    rw [chi_cubeXor, chi_cubeXor]
    ring
  have hexpand : ∀ x y z : Cube.Ω ι,
      f x * f y * f z * f (cubeXor x (cubeXor y z)) =
        ∑ S : Finset ι, Cube.fhat f S * (f x * Cube.χ S x) *
          (f y * Cube.χ S y) * (f z * Cube.χ S z) := by
    intro x y z
    rw [congrFun (Cube.fourier_expand f) (cubeXor x (cubeXor y z))]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    rw [hchi S x y z]
    ring
  calc
    Cube.avg (fun x => Cube.avg (fun y => Cube.avg (fun z =>
        f x * f y * f z * f (cubeXor x (cubeXor y z)))))
      = Cube.avg (fun x => Cube.avg (fun y => Cube.avg (fun z =>
          ∑ S : Finset ι, Cube.fhat f S * (f x * Cube.χ S x) *
            (f y * Cube.χ S y) * (f z * Cube.χ S z)))) := by
          apply congrArg Cube.avg
          funext x
          apply congrArg Cube.avg
          funext y
          apply congrArg Cube.avg
          funext z
          exact hexpand x y z
    _ = ∑ S : Finset ι, Cube.avg (fun x => Cube.avg (fun y => Cube.avg (fun z =>
          Cube.fhat f S * (f x * Cube.χ S x) *
            (f y * Cube.χ S y) * (f z * Cube.χ S z)))) := by
          simpa using cube_avg3_sum (ι := ι) (Finset.univ : Finset (Finset ι))
            (fun S x y z => Cube.fhat f S * (f x * Cube.χ S x) *
              (f y * Cube.χ S y) * (f z * Cube.χ S z))
    _ = ∑ S : Finset ι, Cube.fhat f S ^ 4 := by
          apply Finset.sum_congr rfl
          intro S _
          rw [cube_avg3_separable]
          unfold Cube.fhat Cube.ip
          ring

/-- The indicator that every sign `q i` is `1`, expanded over all coordinate
subsets. This is the coordinatewise first half of KMS Lemma B.3. -/
theorem all_signs_one_indicator (q : Fin t → ℝ) (hq : ∀ i, q i ^ 2 = 1) :
    (if ∀ i, q i = 1 then (1 : ℝ) else 0) =
      1 / 2 ^ t * ∑ T : Finset (Fin t), ∏ i ∈ T, q i := by
  have hfactor : ∀ i, (1 + q i) / 2 =
      if q i = 1 then (1 : ℝ) else 0 := by
    intro i
    by_cases hi : q i = 1
    · simp [hi]
    · rcases sq_eq_one_iff.mp (hq i) with hone | hneg
      · exact (hi hone).elim
      · norm_num [hneg]
  calc
    (if ∀ i, q i = 1 then (1 : ℝ) else 0)
      = ∏ i : Fin t, (if q i = 1 then (1 : ℝ) else 0) := by
          by_cases h : ∀ i, q i = 1
          · simp [h]
          · rw [ite_eq_right h]
            push Not at h
            obtain ⟨i, hi⟩ := h
            symm
            apply Finset.prod_eq_zero (Finset.mem_univ i)
            rw [ite_eq_right hi]
    _ = ∏ i : Fin t, ((1 + q i) / 2) := by
          apply Finset.prod_congr rfl
          intro i _
          rw [hfactor]
    _ = 1 / 2 ^ t * ∏ i : Fin t, (1 + q i) := by
          rw [Finset.prod_div_distrib]
          simp [Fintype.card_fin]
          ring
    _ = 1 / 2 ^ t * ∑ T : Finset (Fin t), ∏ i ∈ T, q i := by
          rw [Finset.prod_one_add]
          simp

/-- Product of the output coordinates indexed by `T`, denoted `h_T` in KMS
Appendix B.1. -/
def coordinateProduct (h : Cube.Ω ι → Fin t → ℝ) (T : Finset (Fin t)) :
    Cube.Ω ι → ℝ :=
  fun x => ∏ i ∈ T, h x i

open Boolean Grassmann
open Classical in
/-- Acceptance probability of the vector-valued Gowers test in KMS
Definition B.2. -/
def gowersValue (h : Cube.Ω ι → Fin t → ℝ) : ℝ :=
  Cube.avg fun x => Cube.avg fun y => Cube.avg fun z =>
    if ∀ i, h x i * h y i * h z i * h (cubeXor x (cubeXor y z)) i = 1
    then (1 : ℝ) else 0

theorem gowersValue_nonneg (h : Cube.Ω ι → Fin t → ℝ) :
    0 ≤ gowersValue h := by
  unfold gowersValue Cube.avg
  positivity

/-- A cube average is monotone under a pointwise inequality. -/
theorem cube_avg_le {f g : Cube.Ω ι → ℝ} (hfg : ∀ x, f x ≤ g x) :
    Cube.avg f ≤ Cube.avg g := by
  unfold Cube.avg
  apply mul_le_mul_of_nonneg_left
  · exact Finset.sum_le_sum fun x _ => hfg x
  · positivity

/-- **KMS Appendix B.1, fourth-power convexity step.**  If `l` is a
square-one sign vector which is multiplicative under cube XOR, then the
fourth power of the density on which `h = l` is at most the Gowers-test value
of `h`. -/
theorem agreementDensity_pow_four_le_gowersValue
    (h l : Cube.Ω ι → Fin t → ℝ)
    (hlSq : ∀ x i, l x i ^ 2 = 1)
    (hlMul : ∀ x y i, l (cubeXor x y) i = l x i * l y i) :
    (Cube.avg fun x => if h x = l x then (1 : ℝ) else 0) ^ 4 ≤
      gowersValue h := by
  let a : Cube.Ω ι → ℝ := fun x => if h x = l x then 1 else 0
  have haFourier :
      Cube.avg (fun x => Cube.avg (fun y => Cube.avg (fun z =>
        a x * a y * a z * a (cubeXor x (cubeXor y z))))) =
        ∑ S : Finset ι, Cube.fhat a S ^ 4 :=
    cube_fourfold_correlation a
  have haEmpty : Cube.fhat a ∅ = Cube.avg a := by
    unfold Cube.fhat Cube.ip Cube.χ
    simp
  have haLower : Cube.avg a ^ 4 ≤
      Cube.avg (fun x => Cube.avg (fun y => Cube.avg (fun z =>
        a x * a y * a z * a (cubeXor x (cubeXor y z))))) := by
    rw [haFourier, ← haEmpty]
    exact Finset.single_le_sum
      (s := Finset.univ)
      (f := fun S : Finset ι => Cube.fhat a S ^ 4)
      (fun S _ => by positivity) (Finset.mem_univ ∅)
  have hpoint : ∀ x y z : Cube.Ω ι,
      a x * a y * a z * a (cubeXor x (cubeXor y z)) ≤
        (if ∀ i, h x i * h y i * h z i *
            h (cubeXor x (cubeXor y z)) i = 1 then (1 : ℝ) else 0) := by
    intro x y z
    by_cases hx : h x = l x
    · by_cases hy : h y = l y
      · by_cases hz : h z = l z
        · by_cases hw : h (cubeXor x (cubeXor y z)) =
              l (cubeXor x (cubeXor y z))
          · have htest : ∀ i, h x i * h y i * h z i *
                h (cubeXor x (cubeXor y z)) i = 1 := by
              intro i
              rw [congrFun hx i, congrFun hy i, congrFun hz i, congrFun hw i]
              rw [hlMul, hlMul]
              have hxSq := hlSq x i
              have hySq := hlSq y i
              have hzSq := hlSq z i
              calc
                l x i * l y i * l z i * (l x i * (l y i * l z i)) =
                    l x i ^ 2 * l y i ^ 2 * l z i ^ 2 := by ring
                _ = 1 := by rw [hxSq, hySq, hzSq]; norm_num
            rw [ite_eq_left htest]
            simp [a, hx, hy, hz, hw]
          · have hnonneg : 0 ≤
                (if ∀ i, h x i * h y i * h z i *
                    h (cubeXor x (cubeXor y z)) i = 1 then (1 : ℝ) else 0) := by
              split <;> norm_num
            simpa [a, hx, hy, hz, hw] using hnonneg
        · have hnonneg : 0 ≤
              (if ∀ i, h x i * h y i * h z i *
                  h (cubeXor x (cubeXor y z)) i = 1 then (1 : ℝ) else 0) := by
            split <;> norm_num
          simpa [a, hx, hy, hz] using hnonneg
      · have hnonneg : 0 ≤
            (if ∀ i, h x i * h y i * h z i *
                h (cubeXor x (cubeXor y z)) i = 1 then (1 : ℝ) else 0) := by
          split <;> norm_num
        simpa [a, hx, hy] using hnonneg
    · have hnonneg : 0 ≤
          (if ∀ i, h x i * h y i * h z i *
              h (cubeXor x (cubeXor y z)) i = 1 then (1 : ℝ) else 0) := by
        split <;> norm_num
      simpa [a, hx] using hnonneg
  calc
    (Cube.avg fun x => if h x = l x then (1 : ℝ) else 0) ^ 4
      = Cube.avg a ^ 4 := by rfl
    _ ≤ Cube.avg (fun x => Cube.avg (fun y => Cube.avg (fun z =>
        a x * a y * a z * a (cubeXor x (cubeXor y z))))) := haLower
    _ ≤ gowersValue h := by
      unfold gowersValue
      apply cube_avg_le
      intro x
      apply cube_avg_le
      intro y
      apply cube_avg_le
      intro z
      exact hpoint x y z

/-- Pull a constant through all three independent Gowers-test averages. -/
theorem cube_avg3_const_mul (c : ℝ)
    (f : Cube.Ω ι → Cube.Ω ι → Cube.Ω ι → ℝ) :
    Cube.avg (fun x => Cube.avg (fun y => Cube.avg (fun z => c * f x y z))) =
      c * Cube.avg (fun x => Cube.avg (fun y => Cube.avg (fun z => f x y z))) := by
  simp_rw [cube_avg_const_mul]

/-- **KMS Lemma B.3 (Gowers-test Fourier identity).**  For a
sign-vector-valued function, the test acceptance probability is the average,
over all output-coordinate subsets, of the fourth-power Fourier mass of the
corresponding coordinate product. The empty subset contributes the paper's
baseline `2⁻ᵗ`. -/
theorem gowersValue_eq_fourierFourthMass (h : Cube.Ω ι → Fin t → ℝ)
    (hsign : ∀ x i, (h x i) ^ 2 = 1) :
    gowersValue h =
      1 / 2 ^ t * ∑ T : Finset (Fin t),
        ∑ S : Finset ι, Cube.fhat (coordinateProduct h T) S ^ 4 := by
  have hpoint : ∀ x y z : Cube.Ω ι,
      (if ∀ i, h x i * h y i * h z i * h (cubeXor x (cubeXor y z)) i = 1
        then (1 : ℝ) else 0) =
      1 / 2 ^ t * ∑ T : Finset (Fin t),
        coordinateProduct h T x * coordinateProduct h T y *
          coordinateProduct h T z * coordinateProduct h T (cubeXor x (cubeXor y z)) := by
    intro x y z
    let q : Fin t → ℝ := fun i =>
      h x i * h y i * h z i * h (cubeXor x (cubeXor y z)) i
    have hq : ∀ i, q i ^ 2 = 1 := by
      intro i
      dsimp [q]
      rw [mul_pow, mul_pow, mul_pow, hsign, hsign, hsign, hsign]
      norm_num
    rw [all_signs_one_indicator q hq]
    congr 1
    apply Finset.sum_congr rfl
    intro T _
    unfold coordinateProduct q
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  unfold gowersValue
  calc
    Cube.avg (fun x => Cube.avg (fun y => Cube.avg (fun z =>
        if ∀ i, h x i * h y i * h z i * h (cubeXor x (cubeXor y z)) i = 1
        then (1 : ℝ) else 0)))
      = Cube.avg (fun x => Cube.avg (fun y => Cube.avg (fun z =>
          1 / 2 ^ t * ∑ T : Finset (Fin t),
            coordinateProduct h T x * coordinateProduct h T y *
              coordinateProduct h T z *
                coordinateProduct h T (cubeXor x (cubeXor y z))))) := by
          apply congrArg Cube.avg
          funext x
          apply congrArg Cube.avg
          funext y
          apply congrArg Cube.avg
          funext z
          exact hpoint x y z
    _ = 1 / 2 ^ t * ∑ T : Finset (Fin t),
          Cube.avg (fun x => Cube.avg (fun y => Cube.avg (fun z =>
            coordinateProduct h T x * coordinateProduct h T y *
              coordinateProduct h T z *
                coordinateProduct h T (cubeXor x (cubeXor y z))))) := by
          rw [cube_avg3_const_mul]
          congr 1
          simpa using cube_avg3_sum (ι := ι) (Finset.univ : Finset (Finset (Fin t)))
            (fun T x y z => coordinateProduct h T x * coordinateProduct h T y *
              coordinateProduct h T z *
                coordinateProduct h T (cubeXor x (cubeXor y z)))
    _ = 1 / 2 ^ t * ∑ T : Finset (Fin t),
          ∑ S : Finset ι, Cube.fhat (coordinateProduct h T) S ^ 4 := by
          congr 1
          apply Finset.sum_congr rfl
          intro T _
          exact cube_fourfold_correlation (coordinateProduct h T)

/-- The empty output-coordinate subset contributes exactly one unit of
Fourier fourth mass. -/
theorem coordinateProduct_empty_fourierFourthMass
    (h : Cube.Ω ι → Fin t → ℝ) :
    (∑ S : Finset ι, Cube.fhat (coordinateProduct h ∅) S ^ 4) = 1 := by
  rw [← cube_fourfold_correlation]
  simp [coordinateProduct, Cube.avg]

/-- **KMS Lemma B.3, baseline-separated form.**  The empty output subset contributes the
`2⁻ᵗ` baseline: `gowersValue h = 2⁻ᵗ + 2⁻ᵗ ∑_{T ≠ ∅} ∑_S ĥ_T(S)⁴`. -/
theorem gowersValue_eq_baseline_add_nonemptyFourierFourthMass
    (h : Cube.Ω ι → Fin t → ℝ) (hsign : ∀ x i, h x i ^ 2 = 1) :
    gowersValue h =
      1 / 2 ^ t + 1 / 2 ^ t *
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin t))).erase ∅,
          ∑ S : Finset ι, Cube.fhat (coordinateProduct h T) S ^ 4 := by
  rw [gowersValue_eq_fourierFourthMass h hsign]
  let F : Finset (Fin t) → ℝ := fun T =>
    ∑ S : Finset ι, Cube.fhat (coordinateProduct h T) S ^ 4
  change 1 / 2 ^ t * (Finset.univ.sum F) =
    1 / 2 ^ t + 1 / 2 ^ t * (Finset.univ.erase ∅).sum F
  have hFempty : F ∅ = 1 := by
    simpa [F] using coordinateProduct_empty_fourierFourthMass h
  rw [← Finset.sum_erase_add (Finset.univ : Finset (Finset (Fin t))) F
    (Finset.mem_univ (∅ : Finset (Fin t)))]
  rw [hFempty]
  ring

/-- **KMS Appendix B.1, Parseval coefficient selection.**  For a `±1`-valued
function `f` there is a frequency `S` with `∑_R f̂(R)⁴ ≤ f̂(S)²`. -/
theorem exists_fourierCoeff_sq_ge_fourthMass
    (f : Cube.Ω ι → ℝ) (hf : ∀ x, f x ^ 2 = 1) :
    ∃ S : Finset ι,
      (∑ R : Finset ι, Cube.fhat f R ^ 4) ≤ Cube.fhat f S ^ 2 := by
  let values : Finset ℝ :=
    (Finset.univ : Finset (Finset ι)).image (fun S => Cube.fhat f S ^ 2)
  have hvalues : values.Nonempty := by
    exact Finset.image_nonempty.mpr Finset.univ_nonempty
  let M : ℝ := values.max' hvalues
  obtain ⟨S, -, hSM⟩ : ∃ S ∈ (Finset.univ : Finset (Finset ι)),
      Cube.fhat f S ^ 2 = M := by
    have hMmem : M ∈ values := Finset.max'_mem values hvalues
    simpa [values] using hMmem
  refine ⟨S, ?_⟩
  have hcoeff : ∀ R : Finset ι, Cube.fhat f R ^ 2 ≤ M := by
    intro R
    apply Finset.le_max' values (Cube.fhat f R ^ 2)
    exact Finset.mem_image.2 ⟨R, Finset.mem_univ R, rfl⟩
  have hparseval : (∑ R : Finset ι, Cube.fhat f R ^ 2) = 1 := by
    rw [Cube.parseval_coeffs]
    unfold Cube.ip
    have hpoint : (fun x => f x * f x) = fun _ => (1 : ℝ) := by
      funext x
      nlinarith [hf x]
    rw [hpoint]
    simp [Cube.avg]
  calc
    (∑ R : Finset ι, Cube.fhat f R ^ 4)
      = ∑ R : Finset ι,
          (Cube.fhat f R ^ 2) * (Cube.fhat f R ^ 2) := by
            apply Finset.sum_congr rfl
            intro R _
            ring
    _ ≤ ∑ R : Finset ι, M * (Cube.fhat f R ^ 2) := by
          apply Finset.sum_le_sum
          intro R _
          exact mul_le_mul_of_nonneg_right (hcoeff R) (sq_nonneg _)
    _ = M := by rw [← Finset.mul_sum, hparseval, mul_one]
    _ = Cube.fhat f S ^ 2 := hSM.symm

omit [Fintype ι] [DecidableEq ι] in
theorem coordinateProduct_sq (h : Cube.Ω ι → Fin t → ℝ)
    (hsign : ∀ x i, h x i ^ 2 = 1) (T : Finset (Fin t)) (x : Cube.Ω ι) :
    coordinateProduct h T x ^ 2 = 1 := by
  unfold coordinateProduct
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i hi
  simpa using hsign x i

/-- **KMS Appendix B.1, nonempty subset and frequency selection.**  Any
excess `ε` of the Gowers value above the `2⁻ᵗ` baseline yields a nonempty
output-coordinate subset and a frequency whose squared Fourier coefficient
is at least `ε`. -/
theorem exists_nonempty_fourierCoeff_sq_ge_of_baseline_add_le_gowersValue
    {t : ℕ} (ht : 0 < t) (h : Cube.Ω ι → Fin t → ℝ)
    (hsign : ∀ x i, h x i ^ 2 = 1) {ε : ℝ}
    (hlarge : 1 / 2 ^ t + ε ≤ gowersValue h) :
    ∃ T : Finset (Fin t), T ≠ ∅ ∧
      ∃ S : Finset ι, ε ≤ Cube.fhat (coordinateProduct h T) S ^ 2 := by
  let Ts := (Finset.univ : Finset (Finset (Fin t))).erase ∅
  let mass : Finset (Fin t) → ℝ := fun T =>
    ∑ S : Finset ι, Cube.fhat (coordinateProduct h T) S ^ 4
  let i : Fin t := ⟨0, ht⟩
  have hTs : Ts.Nonempty := by
    refine ⟨{i}, ?_⟩
    simp [Ts]
  let values : Finset ℝ := Ts.image mass
  have hvalues : values.Nonempty := Finset.image_nonempty.mpr hTs
  let M : ℝ := values.max' hvalues
  obtain ⟨T, hTmem, hTM⟩ : ∃ T ∈ Ts, mass T = M := by
    have hMmem : M ∈ values := Finset.max'_mem values hvalues
    simpa [values] using hMmem
  have hTne : T ≠ ∅ := (Finset.mem_erase.1 hTmem).1
  have hmassLe : ∀ R ∈ Ts, mass R ≤ M := by
    intro R hR
    apply Finset.le_max' values (mass R)
    exact Finset.mem_image.2 ⟨R, hR, rfl⟩
  have hsumLe : Ts.sum mass ≤ (Ts.card : ℝ) * M := by
    calc
      Ts.sum mass ≤ ∑ _R ∈ Ts, M := Finset.sum_le_sum hmassLe
      _ = (Ts.card : ℝ) * M := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hM0 : 0 ≤ M := by
    rw [← hTM]
    exact Finset.sum_nonneg fun S _ => by positivity
  have hcardNat : Ts.card ≤ 2 ^ t := by
    calc
      Ts.card ≤ (Finset.univ : Finset (Finset (Fin t))).card :=
        Finset.card_le_card (Finset.erase_subset _ _)
      _ = 2 ^ t := by simp
  have hcard : (Ts.card : ℝ) ≤ (2 : ℝ) ^ t := by
    exact_mod_cast hcardNat
  have htotal : (2 : ℝ) ^ t * ε ≤ Ts.sum mass := by
    have heq := gowersValue_eq_baseline_add_nonemptyFourierFourthMass h hsign
    have heps : ε ≤ 1 / (2 : ℝ) ^ t * Ts.sum mass := by
      rw [heq] at hlarge
      simpa [Ts, mass] using (sub_le_sub_left hlarge (1 / (2 : ℝ) ^ t))
    have heps' : ε ≤ Ts.sum mass / (2 : ℝ) ^ t := by
      simpa [div_eq_mul_inv, mul_comm] using heps
    simpa [mul_comm] using
      (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ t)).1 heps'
  have htotalM : Ts.sum mass ≤ (2 : ℝ) ^ t * M :=
    hsumLe.trans (mul_le_mul_of_nonneg_right hcard hM0)
  have hepsM : ε ≤ M := by
    exact le_of_mul_le_mul_left (htotal.trans htotalM)
      (show (0 : ℝ) < (2 : ℝ) ^ t by positivity)
  obtain ⟨S, hS⟩ := exists_fourierCoeff_sq_ge_fourthMass
    (coordinateProduct h T) (coordinateProduct_sq h hsign T)
  exact ⟨T, hTne, S, hepsM.trans (hTM ▸ hS)⟩

/-! ## KMS Appendix C: dependent tuples -/

/-- The fraction of ordered `t`-tuples in `F₂^ell` that are linearly
dependent: the mass the paper discards when it restricts to independent tuples, denoted `γ` in
Appendix B.1. -/
def dependentTupleDensity (t ell : ℕ) : ℝ :=
  Nat.card {w : Fin t → (Fin ell → F2) // ¬ LinearIndependent F2 w} /
    (2 : ℝ) ^ (ell * t)

/-- A finite-product form of the union bound. -/
theorem one_sub_prod_one_sub_le_sum {α : Type*} [DecidableEq α]
    (s : Finset α) (x : α → ℝ)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∏ i ∈ s, (1 - x i) ≤ ∑ i ∈ s, x i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hxa0 : 0 ≤ x a := hx0 a (Finset.mem_insert_self a s)
      have hxa1 : x a ≤ 1 := hx1 a (Finset.mem_insert_self a s)
      have hs0 : ∀ i ∈ s, 0 ≤ x i :=
        fun i hi => hx0 i (Finset.mem_insert_of_mem hi)
      have hs1 : ∀ i ∈ s, x i ≤ 1 :=
        fun i hi => hx1 i (Finset.mem_insert_of_mem hi)
      have hprod0 : 0 ≤ ∏ i ∈ s, (1 - x i) :=
        Finset.prod_nonneg fun i hi => sub_nonneg.mpr (hs1 i hi)
      have hprod1 : ∏ i ∈ s, (1 - x i) ≤ 1 := by
        exact Finset.prod_le_one₀ (fun i hi => sub_nonneg.mpr (hs1 i hi))
          (fun i hi => by linarith [hs0 i hi])
      have hih := ih hs0 hs1
      nlinarith

/-- The exact complement-of-independent-tuples formula underlying KMS
Fact C.4. -/
theorem dependentTupleDensity_eq {t ell : ℕ} (ht : t ≤ ell) :
    dependentTupleDensity t ell =
      1 - ∏ i : Fin t, (1 - (2 : ℝ) ^ (i : ℕ) / 2 ^ ell) := by
  have hind :
      Nat.card {w : Fin t → (Fin ell → F2) // LinearIndependent F2 w} =
        ∏ i : Fin t, (2 ^ ell - 2 ^ (i : ℕ)) := by
    rw [card_linearIndependent]
    · simp
    · simpa using ht
  have hdep :
      Nat.card {w : Fin t → (Fin ell → F2) // ¬ LinearIndependent F2 w} =
        (2 ^ ell) ^ t - ∏ i : Fin t, (2 ^ ell - 2 ^ (i : ℕ)) := by
    rw [← Fintype.card_eq_nat_card, Fintype.card_subtype_compl]
    simp only [Fintype.card_fun, Fintype.card_fin]
    have hcard :
        Fintype.card {w : Fin t → (Fin ell → F2) // LinearIndependent F2 w} =
          Nat.card {w : Fin t → (Fin ell → F2) // LinearIndependent F2 w} :=
      Fintype.card_eq_nat_card
    rw [hcard, hind]
    norm_num
  have hprodle :
      (∏ i : Fin t, (2 ^ ell - 2 ^ (i : ℕ))) ≤ (2 ^ ell) ^ t := by
    rw [← hind]
    simpa using
      (Nat.card_le_card_of_injective
        (fun w : {w : Fin t → (Fin ell → F2) // LinearIndependent F2 w} => w.1)
        Subtype.val_injective)
  have hcastdep :
      (((2 ^ ell) ^ t - ∏ i : Fin t, (2 ^ ell - 2 ^ (i : ℕ)) : ℕ) : ℝ) =
        ((2 : ℝ) ^ ell) ^ t -
          ∏ i : Fin t, (((2 ^ ell - 2 ^ (i : ℕ) : ℕ) : ℝ)) := by
    rw [Nat.cast_sub hprodle, Nat.cast_pow, Nat.cast_pow, Nat.cast_prod]
    norm_num
  unfold dependentTupleDensity
  rw [hdep, hcastdep]
  rw [show (2 : ℝ) ^ (ell * t) = ((2 : ℝ) ^ ell) ^ t by rw [← pow_mul]]
  have hcast : ∀ i : Fin t,
      ((2 ^ ell - 2 ^ (i : ℕ) : ℕ) : ℝ) =
        (2 : ℝ) ^ ell - (2 : ℝ) ^ (i : ℕ) := by
    intro i
    rw [Nat.cast_sub (pow_le_pow_right₀ (a := (2 : ℕ)) (by norm_num)
      (le_trans (Nat.le_of_lt i.isLt) ht))]
    norm_num
  simp_rw [hcast]
  rw [sub_div, div_self (pow_ne_zero _ (by norm_num))]
  congr 1
  rw [← show ∏ _i : Fin t, (2 : ℝ) ^ ell = ((2 : ℝ) ^ ell) ^ t by simp]
  rw [← Finset.prod_div_distrib
    (s := Finset.univ)
    (fun i : Fin t => (2 : ℝ) ^ ell - 2 ^ (i : ℕ))
    (fun _i : Fin t => (2 : ℝ) ^ ell)]
  apply Finset.prod_congr rfl
  intro i _
  field_simp

/-- **KMS Fact C.4.**  At most a `2^(t-ell)` fraction of ordered `t`-tuples
in `F₂^ell` are linearly dependent.  The bound is written as `2^t / 2^ell` because the
natural-number subtraction `t - ell` would truncate to `0`. -/
theorem dependentTupleDensity_le {t ell : ℕ} (ht : t ≤ ell) :
    dependentTupleDensity t ell ≤ (2 : ℝ) ^ t / 2 ^ ell := by
  rw [dependentTupleDensity_eq ht]
  calc
    1 - ∏ i : Fin t, (1 - (2 : ℝ) ^ (i : ℕ) / 2 ^ ell)
      ≤ ∑ i : Fin t, (2 : ℝ) ^ (i : ℕ) / 2 ^ ell := by
        apply one_sub_prod_one_sub_le_sum
        · intro i _
          positivity
        · intro i _
          exact div_le_one₀ (by positivity) |>.mpr
            (pow_le_pow_right₀ (by norm_num)
              (le_trans (Nat.le_of_lt i.isLt) ht))
    _ = ((2 : ℝ) ^ t - 1) / 2 ^ ell := by
        rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range]
        rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
        norm_num
    _ ≤ (2 : ℝ) ^ t / 2 ^ ell := by
        apply div_le_div_of_nonneg_right
        · linarith
        · positivity

/-- The complete sum over independent tuples is the Grassmann sum repeated
once for every ordered basis. -/
theorem sum_independentSpan {W : Type u} [AddCommGroup W] [Module F2 W]
    [Fintype W] {t : ℕ} (φ : GrVertex t W → ℝ) :
    (∑ w : {x : HVertex (Fin t) W // IndepTuple x},
      φ (grVertexOfIndep w.2)) =
      (orderedBasisCount t : ℝ) *
        ∑ B : GrVertex t W, φ B := by
  calc
    (∑ w : {x : HVertex (Fin t) W // IndepTuple x},
        φ (grVertexOfIndep w.2))
      = ∑ w : {x : HVertex (Fin t) W // IndepTuple x},
          grPullback φ w.1 := by
            apply Finset.sum_congr rfl
            intro w _
            rw [grPullback_of_indep φ w.2]
    _ = ∑ x : HVertex (Fin t) W, grPullback φ x := by
          rw [← Finset.sum_subtype
            ((Finset.univ : Finset (HVertex (Fin t) W)).filter IndepTuple)
            (fun x => by simp)
            (grPullback φ)]
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : IndepTuple x
          · simp [hx]
          · simp [hx, grPullback_of_not_indep φ hx]
    _ = (orderedBasisCount t : ℝ) *
          ∑ B : GrVertex t W, φ B :=
      sum_grPullback φ

/-- **KMS Appendix B.1, span reindexing.**  The span of a
uniform linearly independent ordered `t`-tuple is a uniform `t`-subspace. -/
theorem avg_independentSpan {W : Type u} [AddCommGroup W] [Module F2 W]
    [Fintype W] [Module.Finite F2 W] {t : ℕ}
    (ht : t ≤ Module.finrank F2 W) (φ : GrVertex t W → ℝ) :
    Probability.avg
        (fun w : {x : HVertex (Fin t) W // IndepTuple x} =>
          φ (grVertexOfIndep w.2)) =
      Probability.avg φ := by
  have hsum := sum_independentSpan φ
  have hcard :
      (Fintype.card
          {x : HVertex (Fin t) W // IndepTuple x} : ℝ) =
        (orderedBasisCount t : ℝ) *
          Fintype.card (GrVertex t W) := by
    have hone := sum_independentSpan
      (W := W) (t := t) (fun _ => (1 : ℝ))
    simpa [Finset.sum_const, nsmul_eq_mul] using hone
  have hC : (orderedBasisCount t : ℝ) ≠ 0 := by
    let x : HVertex (Fin t) (Fin t → F2) := Pi.basisFun F2 (Fin t)
    have hx : IndepTuple x := (Pi.basisFun F2 (Fin t)).linearIndependent
    let L : GrVertex t (Fin t → F2) := grVertexOfIndep hx
    have hnonempty : Nonempty (SpanFiber t (L : Submodule F2 (Fin t → F2))) :=
      ⟨⟨x, hx, rfl⟩⟩
    have hpos : 0 < orderedBasisCount t := by
      rw [← card_spanFiber_eq_orderedBasisCount L]
      let _ : Nonempty (SpanFiber t (L : Submodule F2 (Fin t → F2))) := hnonempty
      exact Nat.card_pos
    exact_mod_cast hpos.ne'
  have hnonempty : Nonempty (GrVertex t W) :=
    Grassmann.grVertex_nonempty ht
  have hG : (Fintype.card (GrVertex t W) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr hnonempty).ne'
  unfold Probability.avg
  rw [hsum, hcard]
  field_simp [hC, hG]

/-- **KMS Appendix B.1, span and basis sampling.**  A uniform independent
tuple can be sampled by first choosing its uniform span and then a uniform
ordered basis of that span, for any integrand depending on the tuple. -/
theorem avg_independent_eq_avg_spanFiber {W : Type u}
    [AddCommGroup W] [Module F2 W] [Fintype W] [Module.Finite F2 W]
    {t : ℕ} (ht : t ≤ Module.finrank F2 W)
    (f : {x : HVertex (Fin t) W // IndepTuple x} → ℝ) :
    Probability.avg f =
      Probability.avg (fun B : GrVertex t W =>
        Probability.avg (fun w : SpanFiber t (B : Submodule F2 W) =>
          f ⟨w.1, w.2.1⟩)) := by
  let Independent := {x : HVertex (Fin t) W // IndepTuple x}
  let spanOf : Independent → GrVertex t W := fun w =>
    grVertexOfIndep w.2
  let fiberEquiv (B : GrVertex t W) :
      {w : Independent // spanOf w = B} ≃
        SpanFiber t (B : Submodule F2 W) := {
    toFun := fun w => ⟨w.1.1, w.1.2, congrArg Subtype.val w.2⟩
    invFun := fun w => ⟨⟨w.1, w.2.1⟩, Subtype.ext w.2.2⟩
    left_inv := fun w => by
      apply Subtype.ext
      apply Subtype.ext
      rfl
    right_inv := fun w => by
      apply Subtype.ext
      rfl }
  have hfiberSum (B : GrVertex t W) :
      (∑ w : SpanFiber t (B : Submodule F2 W), f ⟨w.1, w.2.1⟩) =
        ∑ w : Independent with spanOf w = B, f w := by
    calc
      (∑ w : SpanFiber t (B : Submodule F2 W), f ⟨w.1, w.2.1⟩) =
          ∑ w : {w : Independent // spanOf w = B}, f w.1 := by
            rw [← Equiv.sum_comp (fiberEquiv B)]
            apply Finset.sum_congr rfl
            intro w _
            rfl
      _ = ∑ w : Independent with spanOf w = B, f w := by
        rw [← Finset.sum_subtype
          ((Finset.univ : Finset Independent).filter fun w => spanOf w = B)
          (fun w => by simp) f]
  have hsum :
      (∑ w : Independent, f w) =
        ∑ B : GrVertex t W,
          ∑ w : SpanFiber t (B : Submodule F2 W), f ⟨w.1, w.2.1⟩ := by
    calc
      (∑ w : Independent, f w) =
          ∑ B : GrVertex t W,
            ∑ w : Independent with spanOf w = B, f w := by
              symm
              simpa using
                Finset.sum_fiberwise (Finset.univ : Finset Independent) spanOf f
      _ = _ := by
        apply Finset.sum_congr rfl
        intro B _
        exact (hfiberSum B).symm
  have hFiberCard : ∀ B : GrVertex t W,
      Fintype.card (SpanFiber t (B : Submodule F2 W)) =
        orderedBasisCount t := by
    intro B
    rw [← Nat.card_eq_fintype_card, card_spanFiber_eq_orderedBasisCount]
  have hcard : (Fintype.card Independent : ℝ) =
      (orderedBasisCount t : ℝ) * Fintype.card (GrVertex t W) := by
    have hone := sum_independentSpan
      (W := W) (t := t) (fun _ => (1 : ℝ))
    simpa [Independent, Finset.sum_const, nsmul_eq_mul] using hone
  have hC : (orderedBasisCount t : ℝ) ≠ 0 := by
    let x : HVertex (Fin t) (Fin t → F2) := Pi.basisFun F2 (Fin t)
    have hx : IndepTuple x := (Pi.basisFun F2 (Fin t)).linearIndependent
    let L : GrVertex t (Fin t → F2) := grVertexOfIndep hx
    have hnonempty : Nonempty (SpanFiber t (L : Submodule F2 (Fin t → F2))) :=
      ⟨⟨x, hx, rfl⟩⟩
    have hpos : 0 < orderedBasisCount t := by
      rw [← card_spanFiber_eq_orderedBasisCount L]
      let _ : Nonempty (SpanFiber t (L : Submodule F2 (Fin t → F2))) := hnonempty
      exact Nat.card_pos
    exact_mod_cast hpos.ne'
  have hG : (Fintype.card (GrVertex t W) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr
      (Grassmann.grVertex_nonempty (ell := t) ht)).ne'
  unfold Probability.avg
  simp_rw [hFiberCard]
  rw [← Finset.sum_div, ← hsum, hcard]
  field_simp [hC, hG]

/-- Lift an independent tuple in a subspace to the ambient space. -/
def liftIndependentTuple {W : Type u} [AddCommGroup W] [Module F2 W]
    {k ell : ℕ} (L : GrVertex ell W)
    (x : {x : HVertex (Fin k) L // IndepTuple x}) :
    {x : HVertex (Fin k) W // IndepTuple x} :=
  ⟨fun i => (x.1 i : W),
    LinearIndependent.map' x.2 (L : Submodule F2 W).subtype
      (Submodule.ker_subtype (L : Submodule F2 W))⟩

/-- A jointly independent tuple sampled inside an `ell`-space is equivalently
an ambient independent tuple together with an `ell`-space containing its
span.  It is used to compare the local and global tuple distributions in step (1) of the proof
of Theorem B.1. -/
def independentTupleFlagEquiv {W : Type u} [AddCommGroup W] [Module F2 W]
    {k ell : ℕ} :
    (Σ L : GrVertex ell W, {x : HVertex (Fin k) L // IndepTuple x}) ≃
      (Σ x : {x : HVertex (Fin k) W // IndepTuple x},
        {L : GrVertex ell W // spanTuple x.1 ≤ (L : Submodule F2 W)}) where
  toFun z :=
    ⟨liftIndependentTuple z.1 z.2,
      ⟨z.1, by
        change spanTuple (fun i => (z.2.1 i : W)) ≤
          (z.1 : Submodule F2 W)
        apply Submodule.span_le.2
        rintro _ ⟨i, rfl⟩
        exact (z.2.1 i).2⟩⟩
  invFun z :=
    ⟨z.2.1,
      ⟨fun i => ⟨z.1.1 i, z.2.2 (mem_spanTuple z.1.1 i)⟩,
        LinearIndependent.of_comp
          (z.2.1 : Submodule F2 W).subtype (by
            change LinearIndependent F2 (fun i => z.1.1 i)
            exact z.1.2)⟩⟩
  left_inv z := by
    rfl
  right_inv z := by
    rfl

/-- **KMS Appendix B.1, local/global identity for independent tuples.**  After
conditioning the combined rows to be linearly independent, sampling a uniform
`ell`-space and then a uniform tuple inside it gives the uniform ambient
independent-tuple distribution. -/
theorem avg_subspace_avg_independent_eq_avg_independent
    {W : Type u} [AddCommGroup W] [Module F2 W] [Fintype W]
    [Module.Finite F2 W] {k ell : ℕ} (hk : k ≤ ell)
    (hell : ell ≤ Module.finrank F2 W)
    (f : {x : HVertex (Fin k) W // IndepTuple x} → ℝ) :
    Probability.avg (fun L : GrVertex ell W =>
        Probability.avg (fun x : {x : HVertex (Fin k) L // IndepTuple x} =>
          f (liftIndependentTuple L x))) =
      Probability.avg f := by
  let leftCard : ℕ := ∏ i : Fin k, (2 ^ ell - 2 ^ (i : ℕ))
  let rightCard : ℕ :=
    Grassmann.grCard (Module.finrank F2 W - k) (ell - k)
  have hleftCard : ∀ L : GrVertex ell W,
      Fintype.card {x : HVertex (Fin k) L // IndepTuple x} = leftCard := by
    intro L
    rw [Fintype.card_eq_nat_card]
    change Nat.card
      {x : Fin k → ↥(L : Submodule F2 W) // LinearIndependent F2 x} = leftCard
    rw [card_linearIndependent]
    · simp [leftCard, L.2]
    · simpa [L.2] using hk
  have hleftPos : 0 < leftCard := by
    apply Finset.prod_pos
    intro i _
    exact Nat.sub_pos_of_lt
      (Nat.pow_lt_pow_right (by omega) (lt_of_lt_of_le i.isLt hk))
  have hrightCard : ∀ x : {x : HVertex (Fin k) W // IndepTuple x},
      Fintype.card
          {L : GrVertex ell W // spanTuple x.1 ≤ (L : Submodule F2 W)} =
        rightCard := by
    intro x
    let e :
        {L : GrVertex ell W // spanTuple x.1 ≤ (L : Submodule F2 W)} ≃
          ↥(Grassmann.zoom ell (spanTuple x.1) (⊤ : Submodule F2 W)) := {
      toFun := fun L =>
        ⟨L.1, Grassmann.mem_zoom.2 ⟨L.2, le_top⟩⟩
      invFun := fun L =>
        ⟨L.1, (Grassmann.mem_zoom.1 L.2).1⟩
      left_inv := fun L => by ext; rfl
      right_inv := fun L => by ext; rfl }
    calc
      Fintype.card
          {L : GrVertex ell W // spanTuple x.1 ≤ (L : Submodule F2 W)} =
          Fintype.card ↥(Grassmann.zoom ell (spanTuple x.1)
            (⊤ : Submodule F2 W)) := Fintype.card_congr e
      _ = (Grassmann.zoom ell (spanTuple x.1) (⊤ : Submodule F2 W)).card :=
        Fintype.card_coe _
      _ = rightCard := by
        simpa [rightCard] using Grassmann.card_zoom_eq_grCard
          (Q := spanTuple x.1) (W := (⊤ : Submodule F2 W)) le_top
          (finrank_spanTuple x.2) hk
  have hrightPos : 0 < rightCard := by
    unfold rightCard Grassmann.grCard
    have hdim : ell - k ≤ Module.finrank F2 W - k := by omega
    let _ : Nonempty
        (GrVertex (ell - k) (Fin (Module.finrank F2 W - k) → F2)) :=
      Grassmann.grVertex_nonempty (by simpa using hdim)
    exact Nat.card_pos
  have hleftNonempty : ∀ L : GrVertex ell W,
      Nonempty {x : HVertex (Fin k) L // IndepTuple x} := by
    intro L
    exact Fintype.card_pos_iff.mp (by rw [hleftCard L]; exact hleftPos)
  let _ : Nonempty (GrVertex ell W) := Grassmann.grVertex_nonempty hell
  have hambientNonempty :
      Nonempty {x : HVertex (Fin k) W // IndepTuple x} := by
    let L : GrVertex ell W := Classical.choice inferInstance
    let x : {x : HVertex (Fin k) L // IndepTuple x} :=
      Classical.choice (hleftNonempty L)
    exact ⟨liftIndependentTuple L x⟩
  let _ : Nonempty {x : HVertex (Fin k) W // IndepTuple x} :=
    hambientNonempty
  have hrightNonempty : ∀ x : {x : HVertex (Fin k) W // IndepTuple x},
      Nonempty {L : GrVertex ell W //
        spanTuple x.1 ≤ (L : Submodule F2 W)} := by
    intro x
    exact Fintype.card_pos_iff.mp (by rw [hrightCard x]; exact hrightPos)
  let Fleft :
      (Σ L : GrVertex ell W, {x : HVertex (Fin k) L // IndepTuple x}) → ℝ :=
    fun z => f (liftIndependentTuple z.1 z.2)
  let Fright :
      (Σ x : {x : HVertex (Fin k) W // IndepTuple x},
        {L : GrVertex ell W // spanTuple x.1 ≤ (L : Submodule F2 W)}) → ℝ :=
    fun z => f z.1
  calc
    Probability.avg (fun L : GrVertex ell W =>
        Probability.avg (fun x : {x : HVertex (Fin k) L // IndepTuple x} =>
          f (liftIndependentTuple L x))) = Probability.avg Fleft := by
      symm
      exact Probability.avg_sigma_eq_avg_avg_of_card_eq
        leftCard hleftCard hleftPos (fun L x => f (liftIndependentTuple L x))
    _ = Probability.avg Fright := by
      change Probability.avg (fun z =>
        Fright (independentTupleFlagEquiv (W := W) (k := k) (ell := ell) z)) =
          Probability.avg Fright
      exact Probability.avg_equiv
        (independentTupleFlagEquiv (W := W) (k := k) (ell := ell)) Fright
    _ = Probability.avg (fun x : {x : HVertex (Fin k) W // IndepTuple x} =>
        Probability.avg (fun _L :
          {L : GrVertex ell W // spanTuple x.1 ≤ (L : Submodule F2 W)} => f x)) :=
      Probability.avg_sigma_eq_avg_avg_of_card_eq
        rightCard hrightCard hrightPos (fun x _L => f x)
    _ = Probability.avg f := by
      apply Probability.avg_eq_of_const
      intro x
      let _ : Nonempty {L : GrVertex ell W //
        spanTuple x.1 ≤ (L : Submodule F2 W)} := hrightNonempty x
      rw [Probability.avg_const]

/-! ## KMS Appendix B.1: encoding the small-space table on tuples -/

/-- Encode the small-space table on an ordered tuple.  On an independent
tuple, the output coordinates are the values of the label on the spanned
space at the tuple vectors.  The paper permits an arbitrary value on dependent
tuples; we choose zero. -/
def tupleLabel {W : Type u} [AddCommGroup W] [Module F2 W] {t : ℕ}
    (A : DKKMS.Assignment t W) (x : HVertex (Fin t) W) : Fin t → F2 :=
  fun i =>
    if hx : IndepTuple x then
      A (grVertexOfIndep hx) ⟨x i, mem_spanTuple x i⟩
    else 0

/-- The tuple encoding of a restricted table agrees with the ambient tuple
encoding whenever the tuple is independent. -/
theorem tupleLabel_windowRestrict_of_indep
    {W : Type u} [AddCommGroup W] [Module F2 W] {t : ℕ}
    (A : DKKMS.Assignment t W) (L : Submodule F2 W)
    (x : HVertex (Fin t) L) (hx : IndepTuple x) :
    tupleLabel (DKKMS.windowRestrict A L) x =
      tupleLabel A (fun i => (x i : W)) := by
  have hamb : IndepTuple (fun i => (x i : W)) :=
    LinearIndependent.map' hx L.subtype (Submodule.ker_subtype L)
  have hspan :
      Submodule.map L.subtype (spanTuple x) =
        spanTuple (fun i => (x i : W)) := by
    unfold spanTuple
    rw [Submodule.map_span]
    congr 1
    ext z
    simp
  have hB :
      (DKKMS.windowPush L (grVertexOfIndep hx)).1 =
        grVertexOfIndep hamb := by
    apply GrVertex.ext
    exact hspan
  funext i
  simp only [tupleLabel, dite_eq_left hx, dite_eq_left hamb,
    DKKMS.windowRestrict_apply]
  let Bpush : GrVertex t W :=
    (DKKMS.windowPush L (grVertexOfIndep hx)).1
  let y : ↥(Bpush : Submodule F2 W) :=
    Submodule.equivSubtypeMap L (spanTuple x)
      ⟨x i, mem_spanTuple x i⟩
  have hyMem : (x i : W) ∈ (Bpush : Submodule F2 W) := by
    simpa [y, Bpush] using y.2
  have hindexed :
      (⟨Bpush, hyMem⟩ :
        {B : GrVertex t W // (x i : W) ∈ (B : Submodule F2 W)}) =
      ⟨grVertexOfIndep hamb,
        mem_spanTuple (fun i => (x i : W)) i⟩ := by
    apply Subtype.ext
    exact hB
  have hvalue := congrArg
    (fun B : {B : GrVertex t W // (x i : W) ∈ (B : Submodule F2 W)} =>
      A B.1 ⟨x i, B.2⟩) hindexed
  calc
    A Bpush y = A Bpush ⟨x i, hyMem⟩ := by
      apply congrArg
      apply Subtype.ext
      rfl
    _ = A (grVertexOfIndep hamb)
        ⟨(x i : W), mem_spanTuple (fun i => (x i : W)) i⟩ := hvalue

/-- Concatenate the three `t`-tuples in the Gowers test into the paper's
single ordered family of `3t` vectors. -/
def tripleTupleEquiv (W : Type u) (t : ℕ) :
    (HVertex (Fin t) W ×
      (HVertex (Fin t) W × HVertex (Fin t) W)) ≃
      HVertex (Fin (t + (t + t))) W :=
  ((Equiv.sumArrowEquivProdArrow (Fin t) (Fin t ⊕ Fin t) W).trans
      (Equiv.prodCongr (Equiv.refl _)
        (Equiv.sumArrowEquivProdArrow (Fin t) (Fin t) W))).symm.trans
    (Equiv.arrowCongr
      ((Equiv.sumCongr (Equiv.refl (Fin t)) finSumFinEquiv).trans
        finSumFinEquiv) (Equiv.refl W))

@[simp] theorem tripleTupleEquiv_apply_first
    {W : Type u} {t : ℕ} (x y z : HVertex (Fin t) W) (i : Fin t) :
    tripleTupleEquiv W t (x, y, z) (Fin.castAdd (t + t) i) = x i := by
  let e : Fin t ⊕ (Fin t ⊕ Fin t) ≃ Fin (t + (t + t)) :=
    (Equiv.sumCongr (Equiv.refl (Fin t)) finSumFinEquiv).trans
      finSumFinEquiv
  have hi : e.symm (Fin.castAdd (t + t) i) = Sum.inl i := by
    apply e.injective
    simp [e]
  rw [show tripleTupleEquiv W t (x, y, z) =
      (Equiv.arrowCongr e (Equiv.refl W))
        ((Equiv.sumArrowEquivProdArrow (Fin t) (Fin t ⊕ Fin t) W).symm
          (x, (Equiv.sumArrowEquivProdArrow (Fin t) (Fin t) W).symm
            (y, z))) by rfl]
  simp [Equiv.arrowCongr_apply, hi]

@[simp] theorem tripleTupleEquiv_apply_second
    {W : Type u} {t : ℕ} (x y z : HVertex (Fin t) W) (i : Fin t) :
    tripleTupleEquiv W t (x, y, z)
        (Fin.natAdd t (Fin.castAdd t i)) = y i := by
  let e : Fin t ⊕ (Fin t ⊕ Fin t) ≃ Fin (t + (t + t)) :=
    (Equiv.sumCongr (Equiv.refl (Fin t)) finSumFinEquiv).trans
      finSumFinEquiv
  have hi : e.symm (Fin.natAdd t (Fin.castAdd t i)) =
      Sum.inr (Sum.inl i) := by
    apply e.injective
    simp [e]
  rw [show tripleTupleEquiv W t (x, y, z) =
      (Equiv.arrowCongr e (Equiv.refl W))
        ((Equiv.sumArrowEquivProdArrow (Fin t) (Fin t ⊕ Fin t) W).symm
          (x, (Equiv.sumArrowEquivProdArrow (Fin t) (Fin t) W).symm
            (y, z))) by rfl]
  simp [Equiv.arrowCongr_apply, hi]

@[simp] theorem tripleTupleEquiv_apply_third
    {W : Type u} {t : ℕ} (x y z : HVertex (Fin t) W) (i : Fin t) :
    tripleTupleEquiv W t (x, y, z)
        (Fin.natAdd t (i.addNat t)) = z i := by
  let e : Fin t ⊕ (Fin t ⊕ Fin t) ≃ Fin (t + (t + t)) :=
    (Equiv.sumCongr (Equiv.refl (Fin t)) finSumFinEquiv).trans
      finSumFinEquiv
  have hi' : e.symm (Fin.natAdd t (i.addNat t)) =
      Sum.inr (Sum.inr i) := by
    apply e.injective
    simp [e]
  rw [show tripleTupleEquiv W t (x, y, z) =
      (Equiv.arrowCongr e (Equiv.refl W))
        ((Equiv.sumArrowEquivProdArrow (Fin t) (Fin t ⊕ Fin t) W).symm
          (x, (Equiv.sumArrowEquivProdArrow (Fin t) (Fin t) W).symm
            (y, z))) by rfl]
  simp [Equiv.arrowCongr_apply, hi']

/-- If the `3t` vectors of `x`, `y`, `z` are jointly independent, then each of the four
Gowers-test queries `x`, `y`, `z`, `x + (y + z)` is an independent tuple. -/
theorem gowersQueries_indep_of_triple_indep
    {W : Type u} [AddCommGroup W] [Module F2 W] {t : ℕ}
    (x y z : HVertex (Fin t) W)
    (hxyz : IndepTuple (tripleTupleEquiv W t (x, y, z))) :
    IndepTuple x ∧ IndepTuple y ∧ IndepTuple z ∧
      IndepTuple (x + (y + z)) := by
  let w := tripleTupleEquiv W t (x, y, z)
  have hx : IndepTuple x := by
    have h := hxyz.comp (Fin.castAdd (t + t))
      (Fin.castAdd_injective t (t + t))
    have heq : (tripleTupleEquiv W t (x, y, z)) ∘
        Fin.castAdd (t + t) = x := by
      funext i
      exact tripleTupleEquiv_apply_first x y z i
    rw [heq] at h
    exact h
  have hy : IndepTuple y := by
    have hinj : Function.Injective
        (fun i : Fin t => Fin.natAdd t (Fin.castAdd t i)) :=
      (Fin.natAdd_injective (t + t) t).comp
        (Fin.castAdd_injective t t)
    have h := hxyz.comp
      (fun i : Fin t => Fin.natAdd t (Fin.castAdd t i)) hinj
    have heq : (tripleTupleEquiv W t (x, y, z)) ∘
        (fun i : Fin t => Fin.natAdd t (Fin.castAdd t i)) = y := by
      funext i
      exact tripleTupleEquiv_apply_second x y z i
    rw [heq] at h
    exact h
  have hz : IndepTuple z := by
    have hinj : Function.Injective
        (fun i : Fin t => Fin.natAdd t (i.addNat t)) := by
      intro i j hij
      apply Fin.ext
      have hval := congrArg Fin.val hij
      simp at hval
      exact hval
    have h := hxyz.comp
      (fun i : Fin t => Fin.natAdd t (i.addNat t)) hinj
    have heq : (tripleTupleEquiv W t (x, y, z)) ∘
        (fun i : Fin t => Fin.natAdd t (i.addNat t)) = z := by
      funext i
      exact tripleTupleEquiv_apply_third x y z i
    rw [heq] at h
    exact h
  let coeff : Fin t → Fin (t + (t + t)) → F2 := fun i =>
    Pi.single (Fin.castAdd (t + t) i) 1 +
      Pi.single (Fin.natAdd t (Fin.castAdd t i)) 1 +
        Pi.single (Fin.natAdd t (i.addNat t)) 1
  have hcoeff : LinearIndependent F2 coeff := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hcoord := congrFun hc (Fin.castAdd (t + t) i)
    simp only [Finset.sum_apply, Pi.smul_apply] at hcoord
    have hfirstSecond : ∀ j : Fin t,
        Fin.castAdd (t + t) i ≠ Fin.natAdd t (Fin.castAdd t j) := by
      intro j h
      have hval := congrArg Fin.val h
      simp at hval
      omega
    have hfirstThird : ∀ j : Fin t,
        Fin.castAdd (t + t) i ≠ Fin.natAdd t (j.addNat t) := by
      intro j h
      have hval := congrArg Fin.val h
      simp at hval
      omega
    simpa [coeff, Pi.single_apply, hfirstSecond, hfirstThird] using hcoord
  let combine := Fintype.linearCombination F2 w
  have hcombine : Function.Injective combine :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp hxyz
  have hmapped : LinearIndependent F2 (combine ∘ coeff) :=
    LinearIndependent.map' hcoeff combine
      (LinearMap.ker_eq_bot_of_injective hcombine)
  have heval : combine ∘ coeff = x + (y + z) := by
    funext i
    simp [combine, coeff, Fintype.linearCombination_apply, w,
      Pi.single_apply, add_smul, Finset.sum_add_distrib,
      tripleTupleEquiv_apply_third, add_assoc]
  exact ⟨hx, hy, hz, heval ▸ hmapped⟩

/-- The KMS Gowers test written directly on three ordered tuples in an
arbitrary finite ambient space: the probability over `x, y, z` that the sign products of the
tuple labels at `x`, `y`, `z`, `x + (y + z)` are all `1`.  Step (1) of the proof of Theorem B.1
compares this value on a random `ell`-space with its value on the whole space. -/
def tupleGowersValue {W : Type u} [AddCommGroup W] [Module F2 W] [Finite W]
    {t : ℕ} (A : DKKMS.Assignment t W) : ℝ := by
  letI : Fintype W := Fintype.ofFinite W
  exact Probability.avg fun x : HVertex (Fin t) W =>
    Probability.avg fun y : HVertex (Fin t) W =>
      Probability.avg fun z : HVertex (Fin t) W =>
        if ∀ i,
            f2Sign (tupleLabel A x i) * f2Sign (tupleLabel A y i) *
              f2Sign (tupleLabel A z i) *
                f2Sign (tupleLabel A (x + (y + z)) i) = 1 then
          (1 : ℝ)
        else 0

theorem tupleGowersValue_nonneg {W : Type u} [AddCommGroup W] [Module F2 W]
    [Finite W] {t : ℕ} (A : DKKMS.Assignment t W) :
    0 ≤ tupleGowersValue A := by
  let _ : Fintype W := Fintype.ofFinite W
  unfold tupleGowersValue
  apply Probability.avg_nonneg
  intro x
  apply Probability.avg_nonneg
  intro y
  apply Probability.avg_nonneg
  intro z
  split <;> norm_num

/-- The Gowers-test acceptance indicator after concatenating `(x,y,z)` into the
paper's single ordered family of `3t` sampled vectors. -/
def combinedTupleGowersIndicator
    {W : Type u} [AddCommGroup W] [Module F2 W] {t : ℕ}
    (A : DKKMS.Assignment t W)
    (w : HVertex (Fin (t + (t + t))) W) : ℝ :=
  let x : HVertex (Fin t) W := fun i => w (Fin.castAdd (t + t) i)
  let y : HVertex (Fin t) W := fun i =>
    w (Fin.natAdd t (Fin.castAdd t i))
  let z : HVertex (Fin t) W := fun i => w (Fin.natAdd t (i.addNat t))
  if ∀ i,
      f2Sign (tupleLabel A x i) * f2Sign (tupleLabel A y i) *
        f2Sign (tupleLabel A z i) *
          f2Sign (tupleLabel A (x + (y + z)) i) = 1 then
    (1 : ℝ)
  else 0

/-- On a jointly independent combined tuple, restricting the table to a
window and then evaluating the Gowers-test indicator is the same as lifting
the tuple and evaluating the ambient table. -/
theorem combinedTupleGowersIndicator_liftIndependentTuple
    {W : Type u} [AddCommGroup W] [Module F2 W] {t ell : ℕ}
    (A : DKKMS.Assignment t W) (L : GrVertex ell W)
    (w : {w : HVertex (Fin (t + (t + t))) L // IndepTuple w}) :
    combinedTupleGowersIndicator
        (DKKMS.windowRestrict A (L : Submodule F2 W)) w.1 =
      combinedTupleGowersIndicator A (liftIndependentTuple L w).1 := by
  let xyz := (tripleTupleEquiv L t).symm w.1
  let x := xyz.1
  let y := xyz.2.1
  let z := xyz.2.2
  have hw : tripleTupleEquiv L t (x, y, z) = w.1 := by
    exact (tripleTupleEquiv L t).apply_symm_apply w.1
  have hxyz : IndepTuple (tripleTupleEquiv L t (x, y, z)) := by
    rw [hw]
    exact w.2
  obtain ⟨hx, hy, hz, hsum⟩ :=
    gowersQueries_indep_of_triple_indep x y z hxyz
  have hxlocal : (fun i => w.1 (Fin.castAdd (t + t) i)) = x := by
    funext i
    have hi := congrFun hw (Fin.castAdd (t + t) i)
    rw [tripleTupleEquiv_apply_first] at hi
    exact hi.symm
  have hylocal :
      (fun i => w.1 (Fin.natAdd t (Fin.castAdd t i))) = y := by
    funext i
    have hi := congrFun hw (Fin.natAdd t (Fin.castAdd t i))
    rw [tripleTupleEquiv_apply_second] at hi
    exact hi.symm
  have hzlocal : (fun i => w.1 (Fin.natAdd t (i.addNat t))) = z := by
    funext i
    have hi := congrFun hw (Fin.natAdd t (i.addNat t))
    rw [tripleTupleEquiv_apply_third] at hi
    exact hi.symm
  have hxval : (fun i => (w.1 (Fin.castAdd (t + t) i) : W)) =
      (fun i => (x i : W)) := congrArg (fun q => fun i => (q i : W)) hxlocal
  have hyval :
      (fun i => (w.1 (Fin.natAdd t (Fin.castAdd t i)) : W)) =
        (fun i => (y i : W)) :=
    congrArg (fun q => fun i => (q i : W)) hylocal
  have hzval : (fun i => (w.1 (Fin.natAdd t (i.addNat t)) : W)) =
      (fun i => (z i : W)) := congrArg (fun q => fun i => (q i : W)) hzlocal
  have hsumval :
      (fun i => ((x + (y + z)) i : W)) =
        (fun i => (x i : W) + ((y i : W) + (z i : W))) := by
    rfl
  have hlabelX := tupleLabel_windowRestrict_of_indep A
    (L : Submodule F2 W) x hx
  have hlabelY := tupleLabel_windowRestrict_of_indep A
    (L : Submodule F2 W) y hy
  have hlabelZ := tupleLabel_windowRestrict_of_indep A
    (L : Submodule F2 W) z hz
  have hlabelSum := tupleLabel_windowRestrict_of_indep A
    (L : Submodule F2 W) (x + (y + z)) hsum
  have hlabelX' : tupleLabel
      (DKKMS.windowRestrict A (L : Submodule F2 W)) x =
        tupleLabel A (fun i => (w.1 (Fin.castAdd (t + t) i) : W)) :=
    hlabelX.trans (congrArg (tupleLabel A) hxval).symm
  have hlabelY' : tupleLabel
      (DKKMS.windowRestrict A (L : Submodule F2 W)) y =
        tupleLabel A
          (fun i => (w.1 (Fin.natAdd t (Fin.castAdd t i)) : W)) :=
    hlabelY.trans (congrArg (tupleLabel A) hyval).symm
  have hlabelZ' : tupleLabel
      (DKKMS.windowRestrict A (L : Submodule F2 W)) z =
        tupleLabel A (fun i => (w.1 (Fin.natAdd t (i.addNat t)) : W)) :=
    hlabelZ.trans (congrArg (tupleLabel A) hzval).symm
  have hdirectSum :
      ((fun i => (w.1 (Fin.castAdd (t + t) i) : W)) +
        ((fun i => (w.1 (Fin.natAdd t (Fin.castAdd t i)) : W)) +
          (fun i => (w.1 (Fin.natAdd t (i.addNat t)) : W)))) =
        (fun i => ((x + (y + z)) i : W)) := by
    rw [hxval, hyval, hzval]
    exact hsumval.symm
  have hlabelSum' : tupleLabel
      (DKKMS.windowRestrict A (L : Submodule F2 W)) (x + (y + z)) =
        tupleLabel A
          ((fun i => (w.1 (Fin.castAdd (t + t) i) : W)) +
            ((fun i => (w.1 (Fin.natAdd t (Fin.castAdd t i)) : W)) +
              (fun i => (w.1 (Fin.natAdd t (i.addNat t)) : W)))) :=
    hlabelSum.trans (congrArg (tupleLabel A) hdirectSum).symm
  unfold combinedTupleGowersIndicator
  rw [hxlocal, hylocal, hzlocal]
  simp only [liftIndependentTuple]
  change (if ∀ i,
      f2Sign (tupleLabel
        (DKKMS.windowRestrict A (L : Submodule F2 W)) x i) *
        f2Sign (tupleLabel
          (DKKMS.windowRestrict A (L : Submodule F2 W)) y i) *
        f2Sign (tupleLabel
          (DKKMS.windowRestrict A (L : Submodule F2 W)) z i) *
        f2Sign (tupleLabel
          (DKKMS.windowRestrict A (L : Submodule F2 W))
            (x + (y + z)) i) = 1 then (1 : ℝ) else 0) = _
  apply if_congr
  · constructor
    · intro h i
      simpa only [hlabelX', hlabelY', hlabelZ', hlabelSum'] using h i
    · intro h i
      simpa only [hlabelX', hlabelY', hlabelZ', hlabelSum'] using h i
  · rfl
  · rfl

/-- **KMS Appendix B.1, local/global Gowers identity for independent tuples.**  Once
the three sampled `t`-tuples are jointly independent, averaging the local
Gowers-test indicator through a random `ell`-space is exactly the corresponding
ambient conditioned average. -/
theorem avg_subspace_avg_independent_gowers_eq
    {W : Type u} [AddCommGroup W] [Module F2 W] [Fintype W]
    [Module.Finite F2 W] {t ell : ℕ}
    (hjoint : t + (t + t) ≤ ell) (hell : ell ≤ Module.finrank F2 W)
    (A : DKKMS.Assignment t W) :
    Probability.avg (fun L : GrVertex ell W =>
        Probability.avg (fun w :
          {w : HVertex (Fin (t + (t + t))) L // IndepTuple w} =>
          combinedTupleGowersIndicator
            (DKKMS.windowRestrict A (L : Submodule F2 W)) w.1)) =
      Probability.avg (fun w :
        {w : HVertex (Fin (t + (t + t))) W // IndepTuple w} =>
        combinedTupleGowersIndicator A w.1) := by
  calc
    Probability.avg (fun L : GrVertex ell W =>
        Probability.avg (fun w :
          {w : HVertex (Fin (t + (t + t))) L // IndepTuple w} =>
          combinedTupleGowersIndicator
            (DKKMS.windowRestrict A (L : Submodule F2 W)) w.1)) =
        Probability.avg (fun L : GrVertex ell W =>
          Probability.avg (fun w :
            {w : HVertex (Fin (t + (t + t))) L // IndepTuple w} =>
            combinedTupleGowersIndicator A
              (liftIndependentTuple L w).1)) := by
      apply Probability.avg_eq_of_const
      intro L
      apply Probability.avg_eq_of_const
      intro w
      exact combinedTupleGowersIndicator_liftIndependentTuple A L w
    _ = Probability.avg (fun w :
        {w : HVertex (Fin (t + (t + t))) W // IndepTuple w} =>
        combinedTupleGowersIndicator A w.1) :=
      avg_subspace_avg_independent_eq_avg_independent hjoint hell
        (fun w => combinedTupleGowersIndicator A w.1)

/-- The complete concatenated-tuple indicator is exactly the nested Gowers
probability used by `tupleGowersValue`. -/
theorem avg_combinedTupleGowersIndicator_eq_tupleGowersValue
    {W : Type u} [AddCommGroup W] [Module F2 W] [Finite W]
    {t : ℕ} (A : DKKMS.Assignment t W) :
    (by
      letI : Fintype W := Fintype.ofFinite W
      exact Probability.avg (fun w : HVertex (Fin (t + (t + t))) W =>
        combinedTupleGowersIndicator A w)) =
      tupleGowersValue A := by
  let _ : Fintype W := Fintype.ofFinite W
  let event : HVertex (Fin t) W ×
      (HVertex (Fin t) W × HVertex (Fin t) W) → ℝ := fun xyz =>
    let x := xyz.1
    let y := xyz.2.1
    let z := xyz.2.2
    if ∀ i,
        f2Sign (tupleLabel A x i) * f2Sign (tupleLabel A y i) *
          f2Sign (tupleLabel A z i) *
            f2Sign (tupleLabel A (x + (y + z)) i) = 1 then
      (1 : ℝ)
    else 0
  calc
    Probability.avg (fun w : HVertex (Fin (t + (t + t))) W =>
        combinedTupleGowersIndicator A w) = Probability.avg event := by
      rw [← Probability.avg_equiv (tripleTupleEquiv W t)]
      apply Probability.avg_eq_of_const
      intro xyz
      rcases xyz with ⟨x, y, z⟩
      simp [event, combinedTupleGowersIndicator]
    _ = Probability.avg (fun x : HVertex (Fin t) W =>
        Probability.avg (fun yz : HVertex (Fin t) W × HVertex (Fin t) W =>
          event (x, yz))) := by
      simpa only using (Probability.avg_prod_eq_avg_avg
        (f := fun x yz => event (x, yz)))
    _ = Probability.avg (fun x : HVertex (Fin t) W =>
        Probability.avg (fun y : HVertex (Fin t) W =>
          Probability.avg (fun z : HVertex (Fin t) W => event (x, y, z)))) := by
      apply Probability.avg_eq_of_const
      intro x
      simpa only using (Probability.avg_prod_eq_avg_avg
        (f := fun y z => event (x, y, z)))
    _ = tupleGowersValue A := by
      unfold tupleGowersValue
      rfl

/-- The sign-vector function on the Boolean cube obtained from the table's
tuple encoding. -/
def tupleSign {t ell : ℕ} (A : DKKMS.Assignment t (Fin ell → F2)) :
    Cube.Ω (Fin t × Fin ell) → Fin t → ℝ :=
  fun x i => f2Sign (tupleLabel A (cubeTupleEquiv t ell x) i)

/-- The selected output-coordinate product written directly on the tuple
space, before conditioning on linear independence. -/
def tupleCoordinateProduct {t ell : ℕ}
    (A : DKKMS.Assignment t (Fin ell → F2)) (T : Finset (Fin t))
    (w : HVertex (Fin t) (Fin ell → F2)) : ℝ :=
  ∏ i ∈ T, f2Sign (tupleLabel A w i)

theorem tupleCoordinateProduct_sq {t ell : ℕ}
    (A : DKKMS.Assignment t (Fin ell → F2)) (T : Finset (Fin t))
    (w : HVertex (Fin t) (Fin ell → F2)) :
    tupleCoordinateProduct A T w ^ 2 = 1 := by
  unfold tupleCoordinateProduct
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun i _ => f2Sign_sq _

/-- **KMS Appendix B.1, Walsh coefficient of a coordinate product.**  The
Walsh coefficient of the coordinate product on the flattened Boolean cube is the tuple Fourier
coefficient of `tupleCoordinateProduct`. -/
theorem cube_fhat_coordinateProduct_tupleSign_eq_fourierCoeff {t ell : ℕ}
    (A : DKKMS.Assignment t (Fin ell → F2)) (T : Finset (Fin t))
    (R : Finset (Fin t × Fin ell)) :
    Cube.fhat (coordinateProduct (tupleSign A) T) R =
      Grassmann.fourierCoeff
        (UniqueGames.dotPairing (ι := Fin ell))
        (tupleCoordinateProduct A T) (walshRowFrequency R) := by
  rw [show coordinateProduct (tupleSign A) T =
      fun x => tupleCoordinateProduct A T (cubeTupleEquiv t ell x) by
    funext x
    rfl]
  exact cube_fhat_comp_cubeTupleEquiv_eq_fourierCoeff
    (f := tupleCoordinateProduct A T) R

/-- The sign vector obtained by evaluating a global linear function on every
tuple coordinate. -/
def globalTupleSign {t ell : ℕ} (g : (Fin ell → F2) →ₗ[F2] F2) :
    Cube.Ω (Fin t × Fin ell) → Fin t → ℝ :=
  fun x i => f2Sign (g (cubeTupleEquiv t ell x i))

theorem tupleSign_sq {t ell : ℕ}
    (A : DKKMS.Assignment t (Fin ell → F2))
    (x : Cube.Ω (Fin t × Fin ell)) (i : Fin t) :
    tupleSign A x i ^ 2 = 1 :=
  f2Sign_sq _

theorem globalTupleSign_sq {t ell : ℕ}
    (g : (Fin ell → F2) →ₗ[F2] F2)
    (x : Cube.Ω (Fin t × Fin ell)) (i : Fin t) :
    globalTupleSign g x i ^ 2 = 1 :=
  f2Sign_sq _

theorem globalTupleSign_cubeXor {t ell : ℕ}
    (g : (Fin ell → F2) →ₗ[F2] F2)
    (x y : Cube.Ω (Fin t × Fin ell)) (i : Fin t) :
    globalTupleSign g (cubeXor x y) i =
      globalTupleSign g x i * globalTupleSign g y i := by
  unfold globalTupleSign
  rw [cubeTupleEquiv_cubeXor]
  change f2Sign (g (cubeTupleEquiv t ell x i + cubeTupleEquiv t ell y i)) = _
  rw [map_add, f2Sign_add]

/-- Equality of the encoded sign vector with a linear label is exactly
equality of the underlying `F2` vectors. -/
theorem tupleSign_eq_global_iff {t ell : ℕ}
    (A : DKKMS.Assignment t (Fin ell → F2))
    (g : (Fin ell → F2) →ₗ[F2] F2)
    (x : Cube.Ω (Fin t × Fin ell)) :
    tupleSign A x =
        (fun i => f2Sign (g (cubeTupleEquiv t ell x i))) ↔
      tupleLabel A (cubeTupleEquiv t ell x) =
        (fun i => g (cubeTupleEquiv t ell x i)) := by
  constructor
  · intro h
    funext i
    apply f2Sign_injective
    exact congrFun h i
  · intro h
    funext i
    unfold tupleSign
    rw [congrFun h i]

/-- **KMS Appendix B.1, tuple/sign density identity.**  The tuple
agreement density is unchanged when the tuple space is flattened to a
Boolean cube and the `F2` output vector is represented by signs. -/
theorem cube_avg_tupleSign_eq_global {t ell : ℕ}
    (A : DKKMS.Assignment t (Fin ell → F2))
    (g : (Fin ell → F2) →ₗ[F2] F2) :
    Cube.avg (fun x : Cube.Ω (Fin t × Fin ell) =>
        if tupleSign A x =
            (fun i => f2Sign (g (cubeTupleEquiv t ell x i))) then
          (1 : ℝ)
        else 0) =
      Probability.avg (fun w : HVertex (Fin t) (Fin ell → F2) =>
        if tupleLabel A w = (fun i => g (w i)) then (1 : ℝ) else 0) := by
  have hsum :
      (∑ x : Cube.Ω (Fin t × Fin ell),
          if tupleSign A x =
              (fun i => f2Sign (g (cubeTupleEquiv t ell x i))) then
            (1 : ℝ)
          else 0) =
        ∑ w : HVertex (Fin t) (Fin ell → F2),
          if tupleLabel A w = (fun i => g (w i)) then (1 : ℝ) else 0 := by
    rw [← Equiv.sum_comp (cubeTupleEquiv t ell)
      (fun w : HVertex (Fin t) (Fin ell → F2) =>
        if tupleLabel A w = (fun i => g (w i)) then (1 : ℝ) else 0)]
    apply Finset.sum_congr rfl
    intro x _
    exact if_congr (tupleSign_eq_global_iff A g x) rfl rfl
  have hcard :
      Fintype.card (Cube.Ω (Fin t × Fin ell)) =
        Fintype.card (HVertex (Fin t) (Fin ell → F2)) :=
    Fintype.card_congr (cubeTupleEquiv t ell)
  unfold Cube.avg Probability.avg
  rw [hsum, hcard]
  ring

/-- **KMS Appendix B.1, Gowers lower bound for the encoded table.**  The
fourth power of the complete tuple agreement density with a global linear
label is bounded by the Gowers value of the table's sign encoding. -/
theorem tupleAgreement_pow_four_le_gowersValue {t ell : ℕ}
    (A : DKKMS.Assignment t (Fin ell → F2))
    (g : (Fin ell → F2) →ₗ[F2] F2) :
    (Probability.avg (fun w : HVertex (Fin t) (Fin ell → F2) =>
        if tupleLabel A w = (fun i => g (w i)) then (1 : ℝ) else 0)) ^ 4 ≤
      gowersValue (tupleSign A) := by
  rw [← cube_avg_tupleSign_eq_global A g]
  exact agreementDensity_pow_four_le_gowersValue
    (tupleSign A) (globalTupleSign g)
    (globalTupleSign_sq g) (globalTupleSign_cubeXor g)

@[simp] theorem tupleLabel_of_indep {W : Type u} [AddCommGroup W]
    [Module F2 W] {t : ℕ} (A : DKKMS.Assignment t W)
    (x : HVertex (Fin t) W) (hx : IndepTuple x) (i : Fin t) :
    tupleLabel A x i =
      A (grVertexOfIndep hx) ⟨x i, mem_spanTuple x i⟩ := by
  simp [tupleLabel, hx]

/-- Two linear labels on a `t`-space are equal exactly when they agree on an
ordered basis of that space.  This is the basis-determination step used to
turn coordinate agreement of the tuple encoding back into table agreement. -/
theorem basisValues_eq_global_iff {W : Type u} [AddCommGroup W]
    [Module F2 W] {t : ℕ} (A : DKKMS.Assignment t W)
    (g : W →ₗ[F2] F2) (B : GrVertex t W) (w : SpanFiber t B) :
    (∀ i, A B ⟨w.1 i, mem_of_spanTuple_eq w.2.2 i⟩ = g (w.1 i)) ↔
      A B = Grassmann.globalRes g (B : Submodule F2 W) := by
  let y := (spanFiberEquivOrderedBases t (B : Submodule F2 W)) w
  constructor
  · intro h
    apply LinearMap.ext_on_range y.2.2
    intro i
    simpa [y, spanFiberEquivOrderedBases] using h i
  · intro h i
    have hi := LinearMap.congr_fun h (y.1 i)
    simpa [y, spanFiberEquivOrderedBases] using hi

/-- **KMS Appendix B.1, tuple-label correctness.**  On an independent tuple,
the encoded coordinate vector agrees with a global linear function precisely
when the table label on the tuple's span is that function's restriction. -/
theorem tupleLabel_eq_global_iff {W : Type u} [AddCommGroup W]
    [Module F2 W] {t : ℕ} (A : DKKMS.Assignment t W)
    (g : W →ₗ[F2] F2) (x : HVertex (Fin t) W) (hx : IndepTuple x) :
    tupleLabel A x = (fun i => g (x i)) ↔
      A (grVertexOfIndep hx) =
        Grassmann.globalRes g (grVertexOfIndep hx : Submodule F2 W) := by
  let B : GrVertex t W := grVertexOfIndep hx
  let w : SpanFiber t (B : Submodule F2 W) := ⟨x, hx, rfl⟩
  rw [← basisValues_eq_global_iff A g B w]
  constructor
  · intro h i
    rw [← tupleLabel_of_indep A x hx]
    exact congrFun h i
  · intro h
    funext i
    rw [tupleLabel_of_indep A x hx]
    exact h i

/-! ### Transport to a coordinate model -/

/-- Transport a Grassmann assignment along a linear equivalence.  At a target
space `C`, pull `C` back and precompose its source label with the induced
equivalence of the two subspaces. -/
def assignmentCongr {W : Type u} {U : Type v}
    [AddCommGroup W] [Module F2 W] [AddCommGroup U] [Module F2 U]
    {t : ℕ} (e : W ≃ₗ[F2] U) (A : DKKMS.Assignment t W) :
    DKKMS.Assignment t U :=
  fun C =>
    (A ((Grassmann.grVertexCongr e.symm t) C)).comp
      (e.symm.submoduleMap (C : Submodule F2 U)).toLinearMap

/-- The tuple encoding is natural under a linear equivalence. -/
theorem tupleLabel_assignmentCongr {W : Type u} {U : Type v}
    [AddCommGroup W] [Module F2 W] [AddCommGroup U] [Module F2 U]
    {t : ℕ} (e : W ≃ₗ[F2] U) (A : DKKMS.Assignment t W)
    (x : HVertex (Fin t) W) :
    tupleLabel (assignmentCongr e A) (fun i => e (x i)) = tupleLabel A x := by
  funext i
  by_cases hx : IndepTuple x
  · have hy : IndepTuple (fun i => e (x i)) := by
      exact LinearIndependent.map' hx e.toLinearMap e.ker
    rw [tupleLabel_of_indep (assignmentCongr e A) _ hy,
      tupleLabel_of_indep A x hx]
    have hspan :
        Submodule.map e.symm.toLinearMap
            (spanTuple (fun i => e (x i))) = spanTuple x := by
      unfold spanTuple
      rw [Submodule.map_span]
      congr 1
      ext z
      simp
    have hB :
        (Grassmann.grVertexCongr e.symm t) (grVertexOfIndep hy) =
          grVertexOfIndep hx := by
      apply GrVertex.ext
      exact hspan
    change (A ((Grassmann.grVertexCongr e.symm t) (grVertexOfIndep hy))).comp
      (e.symm.submoduleMap
        ((grVertexOfIndep hy : GrVertex t U) : Submodule F2 U)).toLinearMap _ = _
    have hxmap : x i ∈
        (((Grassmann.grVertexCongr e.symm t) (grVertexOfIndep hy) :
          GrVertex t W) : Submodule F2 W) := by
      rw [show (((Grassmann.grVertexCongr e.symm t) (grVertexOfIndep hy) :
        GrVertex t W) : Submodule F2 W) = spanTuple x from hspan]
      exact mem_spanTuple x i
    have hindexed :
        (⟨(Grassmann.grVertexCongr e.symm t) (grVertexOfIndep hy), hxmap⟩ :
            {B : GrVertex t W // x i ∈ (B : Submodule F2 W)}) =
          ⟨grVertexOfIndep hx, mem_spanTuple x i⟩ := by
      apply Subtype.ext
      exact hB
    have hvalue := congrArg
      (fun B : {B : GrVertex t W // x i ∈ (B : Submodule F2 W)} =>
        A B.1 ⟨x i, B.2⟩) hindexed
    let y : ↥((grVertexOfIndep hy : GrVertex t U) : Submodule F2 U) :=
      ⟨e (x i), mem_spanTuple (fun i => e (x i)) i⟩
    have harg :
        e.symm.submoduleMap
            ((grVertexOfIndep hy : GrVertex t U) : Submodule F2 U) y =
          ⟨x i, hxmap⟩ := by
      apply Subtype.ext
      exact e.symm_apply_apply (x i)
    calc
      (A ((Grassmann.grVertexCongr e.symm t) (grVertexOfIndep hy))).comp
          (e.symm.submoduleMap
            ((grVertexOfIndep hy : GrVertex t U) : Submodule F2 U)).toLinearMap _ =
        A ((Grassmann.grVertexCongr e.symm t) (grVertexOfIndep hy)) ⟨x i, hxmap⟩ := by
          exact congrArg
            (A ((Grassmann.grVertexCongr e.symm t) (grVertexOfIndep hy))) harg
      _ = A (grVertexOfIndep hx) ⟨x i, mem_spanTuple x i⟩ := hvalue
  · have hy : ¬IndepTuple (fun i => e (x i)) := by
      intro hy
      apply hx
      exact LinearIndependent.of_comp e.toLinearMap hy
    simp [tupleLabel, hx, hy]

/-- Coordinate flattening and transport of the table preserve the
Gowers-test probability, so the basis chosen for a local or global space
does not affect it. -/
theorem gowersValue_tupleSign_assignmentCongr {W : Type u}
    [AddCommGroup W] [Module F2 W] [Finite W]
    {t ell : ℕ} (e : W ≃ₗ[F2] (Fin ell → F2))
    (A : DKKMS.Assignment t W) :
    gowersValue (tupleSign (assignmentCongr e A)) = tupleGowersValue A := by
  let _ : Fintype W := Fintype.ofFinite W
  let E : Cube.Ω (Fin t × Fin ell) ≃ HVertex (Fin t) W :=
    (cubeTupleEquiv t ell).trans
      (Equiv.piCongrRight fun _ => e.symm.toEquiv)
  have hcube (f : Cube.Ω (Fin t × Fin ell) → ℝ) :
      Cube.avg f = Probability.avg f := by
    unfold Cube.avg Probability.avg
    ring
  unfold gowersValue tupleGowersValue
  simp_rw [hcube]
  rw [← Probability.avg_equiv E]
  apply Probability.avg_eq_of_const
  intro x
  rw [← Probability.avg_equiv E]
  apply Probability.avg_eq_of_const
  intro y
  rw [← Probability.avg_equiv E]
  apply Probability.avg_eq_of_const
  intro z
  have hlabel (q : Cube.Ω (Fin t × Fin ell)) :
      tupleLabel (assignmentCongr e A) (cubeTupleEquiv t ell q) =
        tupleLabel A (E q) := by
    simpa [E] using tupleLabel_assignmentCongr e A (E q)
  have hsum :
      E (cubeXor x (cubeXor y z)) = E x + (E y + E z) := by
    funext i
    simp only [E, Equiv.trans_apply, Equiv.piCongrRight_apply]
    rw [cubeTupleEquiv_cubeXor, cubeTupleEquiv_cubeXor]
    simp
  apply if_congr
  · constructor
    · intro h i
      simpa [tupleSign, hlabel, hsum] using h i
    · intro h i
      simpa [tupleSign, hlabel, hsum] using h i
  · rfl
  · rfl

/-- Transporting both a table and a global linear label preserves their
agreement on each corresponding Grassmann vertex. -/
theorem assignmentCongr_eq_globalRes_iff {W : Type u} {U : Type v}
    [AddCommGroup W] [Module F2 W] [AddCommGroup U] [Module F2 U]
    {t : ℕ} (e : W ≃ₗ[F2] U) (A : DKKMS.Assignment t W)
    (g : W →ₗ[F2] F2) (C : GrVertex t U) :
    assignmentCongr e A C =
        Grassmann.globalRes (g.comp e.symm.toLinearMap) (C : Submodule F2 U) ↔
      A ((Grassmann.grVertexCongr e.symm t) C) =
        Grassmann.globalRes g
          ((Grassmann.grVertexCongr e.symm t C : GrVertex t W) :
            Submodule F2 W) := by
  let p := e.symm.submoduleMap (C : Submodule F2 U)
  constructor
  · intro h
    ext y
    obtain ⟨x, rfl⟩ := p.surjective y
    exact LinearMap.congr_fun h x
  · intro h
    ext x
    have hx := LinearMap.congr_fun h (p x)
    exact hx

/-- **KMS Appendix B.1, coordinate transport.**  The Grassmann agreement
average is invariant when the ambient space, the table, and the candidate
linear label are transported together along a linear equivalence. -/
theorem avg_assignmentCongr_eq_globalRes {W : Type u} {U : Type v}
    [AddCommGroup W] [Module F2 W] [Finite W]
    [AddCommGroup U] [Module F2 U] [Finite U]
    {t : ℕ} (e : W ≃ₗ[F2] U) (A : DKKMS.Assignment t W)
    (g : W →ₗ[F2] F2) :
    Probability.avg (fun C : GrVertex t U =>
        if assignmentCongr e A C =
            Grassmann.globalRes (g.comp e.symm.toLinearMap)
              (C : Submodule F2 U) then (1 : ℝ) else 0) =
      Probability.avg (fun B : GrVertex t W =>
        if A B = Grassmann.globalRes g (B : Submodule F2 W) then
          (1 : ℝ)
        else 0) := by
  let E := Grassmann.grVertexCongr e t
  have hround : ∀ B : GrVertex t W,
      (Grassmann.grVertexCongr e.symm t) (E B) = B := by
    intro B
    apply GrVertex.ext
    change Submodule.map e.symm.toLinearMap
        (Submodule.map e.toLinearMap (B : Submodule F2 W)) = B
    rw [← Submodule.map_comp]
    simp
  unfold Probability.avg
  rw [← Equiv.sum_comp E (fun C : GrVertex t U =>
    if assignmentCongr e A C =
        Grassmann.globalRes (g.comp e.symm.toLinearMap)
          (C : Submodule F2 U) then (1 : ℝ) else 0)]
  rw [Fintype.card_congr E]
  congr 1
  apply Finset.sum_congr rfl
  intro B _
  rw [if_congr (assignmentCongr_eq_globalRes_iff e A g (E B)) rfl rfl]
  rw [hround B]

/-- Discarding the complement of a finite event loses at most its density.
This is the finite-probability inequality used when KMS replaces all tuples
by the linearly independent tuples. -/
theorem avg_subtype_sub_complDensity_le
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (p : α → Prop) [DecidablePred p] (hp : Nonempty {x // p x})
    (f : α → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    Probability.avg (fun x : {x // p x} => f x.1) -
        (Fintype.card {x // ¬p x} : ℝ) / Fintype.card α ≤
      Probability.avg f := by
  let good := (Finset.univ : Finset α).filter p
  let bad := (Finset.univ : Finset α).filter (¬p ·)
  let e : {x // p x} ≃ {x // x ∈ good} := {
    toFun := fun x =>
      ⟨x.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, x.2⟩⟩
    invFun := fun x => ⟨x.1, (Finset.mem_filter.1 x.2).2⟩
    left_inv := fun x => by ext; rfl
    right_inv := fun x => by ext; rfl }
  have hgood : Probability.avg (fun x : {x // p x} => f x.1) =
      Probability.avgOn good f := DKKMS.avg_eq_avgOn_of_equiv e f
  have hfull : Probability.avg f = Probability.avgOn (Finset.univ : Finset α) f := by
    unfold Probability.avg Probability.avgOn
    rw [dite_eq_right (by simp), Finset.card_univ]
  have hpart := Probability.avgOn_filter_add_compl (Finset.univ : Finset α) p f
  change Probability.avgOn (Finset.univ : Finset α) f =
      (good.card : ℝ) / Fintype.card α * Probability.avgOn good f +
        (bad.card : ℝ) / Fintype.card α * Probability.avgOn bad f at hpart
  have hgoodNonempty : good.Nonempty := by
    obtain ⟨x, hx⟩ := hp
    exact ⟨x, by simp [good, hx]⟩
  have hbad0 : 0 ≤ Probability.avgOn bad f :=
    Probability.avgOn_nonneg_of_nonneg bad f fun x _ => hf0 x
  have hgood1 : Probability.avgOn good f ≤ 1 := by
    unfold Probability.avgOn
    rw [dite_eq_right (Finset.card_ne_zero.mpr hgoodNonempty)]
    apply (div_le_one (by positivity : (0 : ℝ) < good.card)).2
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ good) => hf1 x
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum
  have hbadCard : Fintype.card {x // ¬p x} = bad.card := by
    simp [bad, Fintype.card_subtype]
  have hd0 : 0 ≤ (bad.card : ℝ) / Fintype.card α := by positivity
  have hweights :
      (good.card : ℝ) / Fintype.card α +
          (bad.card : ℝ) / Fintype.card α = 1 := by
    rw [← add_div]
    have hcard := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset α)) p
    rw [Finset.card_univ] at hcard
    rw [← Nat.cast_add, hcard]
    exact div_self (by positivity)
  rw [hgood, hbadCard, hfull, hpart]
  have hnonneg := mul_nonneg hd0 (by linarith [hgood1, hbad0] :
    0 ≤ 1 - Probability.avgOn good f + Probability.avgOn bad f)
  nlinarith

/-- Conditioning a `[0,1]`-valued finite event changes its expectation by at
most the discarded mass.  It is used for the Gowers-test indicator in step (1) of the proof of
Theorem B.1. -/
theorem abs_avg_sub_avg_subtype_le_complDensity
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (p : α → Prop) [DecidablePred p] (hp : Nonempty {x // p x})
    (f : α → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    |Probability.avg f - Probability.avg (fun x : {x // p x} => f x.1)| ≤
      (Fintype.card {x // ¬p x} : ℝ) / Fintype.card α := by
  let d : ℝ :=
    (Fintype.card {x // ¬p x} : ℝ) / Fintype.card α
  let conditioned : ℝ := Probability.avg (fun x : {x // p x} => f x.1)
  have hforward := avg_subtype_sub_complDensity_le p hp f hf0 hf1
  have hbackward := avg_subtype_sub_complDensity_le p hp
    (fun x => 1 - f x) (fun x => by linarith [hf1 x])
      (fun x => by linarith [hf0 x])
  have hfullComp : Probability.avg (fun x => 1 - f x) = 1 - Probability.avg f := by
    rw [Probability.avg_sub, Probability.avg_const]
  have hconditionedComp :
      Probability.avg (fun x : {x // p x} => 1 - f x.1) = 1 - conditioned := by
    rw [Probability.avg_sub, Probability.avg_const]
  rw [hfullComp, hconditionedComp] at hbackward
  change conditioned - d ≤ Probability.avg f at hforward
  rw [abs_le]
  constructor <;> linarith

/-- **KMS Claim C.2.**  Conditioning a real random variable bounded by one
changes its expectation by at most twice the probability of the discarded
event. -/
theorem abs_avg_sub_avg_subtype_le_two_mul_complDensity
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (p : α → Prop) [DecidablePred p] (hp : Nonempty {x // p x})
    (f : α → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |Probability.avg f - Probability.avg (fun x : {x // p x} => f x.1)| ≤
      2 * ((Fintype.card {x // ¬p x} : ℝ) / Fintype.card α) := by
  let d : ℝ := (Fintype.card {x // ¬p x} : ℝ) / Fintype.card α
  let qPlus : α → ℝ := fun x => (1 + f x) / 2
  let qMinus : α → ℝ := fun x => (1 - f x) / 2
  have hPlus := avg_subtype_sub_complDensity_le p hp qPlus
    (fun x => by
      have hx := (abs_le.mp (hf x)).1
      dsimp [qPlus]
      linarith)
    (fun x => by
      have hx := (abs_le.mp (hf x)).2
      dsimp [qPlus]
      linarith)
  have hMinus := avg_subtype_sub_complDensity_le p hp qMinus
    (fun x => by
      have hx := (abs_le.mp (hf x)).2
      dsimp [qMinus]
      linarith)
    (fun x => by
      have hx := (abs_le.mp (hf x)).1
      dsimp [qMinus]
      linarith)
  have hPlusFull : Probability.avg qPlus = (1 + Probability.avg f) / 2 := by
    calc
      Probability.avg qPlus = Probability.avg (fun x => (2 : ℝ)⁻¹ * (1 + f x)) := by
        apply Probability.avg_eq_of_const
        intro x
        simp [qPlus, div_eq_mul_inv, mul_comm]
      _ = _ := by
        rw [Probability.avg_mul_left, Probability.avg_const_add]
        ring
  have hPlusCond : Probability.avg (fun x : {x // p x} => qPlus x.1) =
      (1 + Probability.avg (fun x : {x // p x} => f x.1)) / 2 := by
    calc
      Probability.avg (fun x : {x // p x} => qPlus x.1) =
          Probability.avg (fun x : {x // p x} => (2 : ℝ)⁻¹ * (1 + f x.1)) := by
        apply Probability.avg_eq_of_const
        intro x
        simp [qPlus, div_eq_mul_inv, mul_comm]
      _ = _ := by
        rw [Probability.avg_mul_left, Probability.avg_const_add]
        ring
  have hMinusFull : Probability.avg qMinus = (1 - Probability.avg f) / 2 := by
    calc
      Probability.avg qMinus = Probability.avg (fun x => (2 : ℝ)⁻¹ * (1 - f x)) := by
        apply Probability.avg_eq_of_const
        intro x
        simp [qMinus, div_eq_mul_inv, mul_comm]
      _ = _ := by
        rw [Probability.avg_mul_left, Probability.avg_sub, Probability.avg_const]
        ring
  have hMinusCond : Probability.avg (fun x : {x // p x} => qMinus x.1) =
      (1 - Probability.avg (fun x : {x // p x} => f x.1)) / 2 := by
    calc
      Probability.avg (fun x : {x // p x} => qMinus x.1) =
          Probability.avg (fun x : {x // p x} => (2 : ℝ)⁻¹ * (1 - f x.1)) := by
        apply Probability.avg_eq_of_const
        intro x
        simp [qMinus, div_eq_mul_inv, mul_comm]
      _ = _ := by
        rw [Probability.avg_mul_left, Probability.avg_sub, Probability.avg_const]
        ring
  change _ ≤ 2 * d
  rw [hPlusFull, hPlusCond] at hPlus
  rw [hMinusFull, hMinusCond] at hMinus
  rw [abs_le]
  constructor <;> linarith

/-- **KMS Lemma C.3, exceptional-tail identification.**  An independent
`n`-tuple contained in the kernel of a nonzero functional on `F2^(n+1)` is an
ordered basis of that kernel.  This identifies the exceptional set `A₀` in
the paper's shear argument. -/
theorem span_eq_ker_of_linearIndependent_of_forall_apply_eq_zero {n : ℕ}
    (g : (Fin (n + 1) → F2) →ₗ[F2] F2) (hg : g ≠ 0)
    (tail : Fin n → (Fin (n + 1) → F2))
    (htail : LinearIndependent F2 tail)
    (hker : ∀ j, g (tail j) = 0) :
    Submodule.span F2 (Set.range tail) = LinearMap.ker g := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    intro x hx
    obtain ⟨j, rfl⟩ := hx
    exact LinearMap.mem_ker.mpr (hker j)
  · rw [finrank_span_eq_card htail, Fintype.card_fin]
    have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hg
    rw [Module.finrank_fin_fun] at hdim
    omega

/-- **KMS Lemma C.3, exceptional-basis parametrization.**  An ordered basis
whose tail lies in the kernel of a nonzero functional consists uniquely of an
ordered basis of that kernel and a head vector outside it. -/
def exceptionalBasisEquivKernelBasisProd {n : ℕ}
    (g : (Fin (n + 1) → F2) →ₗ[F2] F2) (hg : g ≠ 0) :
    {v : Fin (n + 1) → (Fin (n + 1) → F2) //
      LinearIndependent F2 v ∧ ∀ j : Fin n, g (Fin.tail v j) = 0} ≃
    ({tail : Fin n → LinearMap.ker g //
      LinearIndependent F2 (fun j => (tail j : Fin (n + 1) → F2))} ×
      {x : Fin (n + 1) → F2 // g x ≠ 0}) where
  toFun v := by
    have hcons : LinearIndependent F2
        (Fin.cons (v.1 0) (Fin.tail v.1)) := by
      simpa only [Fin.cons_self_tail] using v.2.1
    have htailAmbient := (linearIndependent_finCons.mp hcons).1
    let tail : Fin n → LinearMap.ker g := fun j =>
      ⟨Fin.tail v.1 j, LinearMap.mem_ker.mpr (v.2.2 j)⟩
    have htail : LinearIndependent F2
        (fun j => (tail j : Fin (n + 1) → F2)) := by
      simpa [tail] using htailAmbient
    have hhead : g (v.1 0) ≠ 0 := by
      intro hzero
      apply (linearIndependent_finCons.mp hcons).2
      rw [span_eq_ker_of_linearIndependent_of_forall_apply_eq_zero g hg
        (Fin.tail v.1) htailAmbient v.2.2]
      exact LinearMap.mem_ker.mpr hzero
    exact (⟨tail, htail⟩, ⟨v.1 0, hhead⟩)
  invFun pair := by
    let tail : Fin n → (Fin (n + 1) → F2) := fun j => pair.1.1 j
    have htail : LinearIndependent F2 tail := by
      simpa [tail] using pair.1.2
    have hzero : ∀ j, g (tail j) = 0 := fun j => (pair.1.1 j).2
    have hspan :=
      span_eq_ker_of_linearIndependent_of_forall_apply_eq_zero g hg tail htail hzero
    have hhead : pair.2.1 ∉ Submodule.span F2 (Set.range tail) := by
      rw [hspan]
      simpa [LinearMap.mem_ker] using pair.2.2
    exact ⟨Fin.cons pair.2.1 tail,
      linearIndependent_finCons.mpr ⟨htail, hhead⟩, by
        intro j
        simp [tail]⟩
  left_inv v := by
    apply Subtype.ext
    exact Fin.cons_self_tail v.1
  right_inv pair := by
    apply Prod.ext
    · apply Subtype.ext
      funext j
      apply Subtype.ext
      rfl
    · apply Subtype.ext
      rfl

/-- **KMS Lemma C.3, exceptional-basis count.**  For a nonzero functional on
`F2^(n+1)`, the ordered bases whose last `n` vectors lie in its kernel are
counted by the ordered bases of `F2^n`, times the `2^n` possible heads outside
the kernel. -/
theorem card_exceptionalBasis {n : ℕ}
    (g : (Fin (n + 1) → F2) →ₗ[F2] F2) (hg : g ≠ 0) :
    Fintype.card {v : Fin (n + 1) → (Fin (n + 1) → F2) //
      LinearIndependent F2 v ∧ ∀ j : Fin n, g (Fin.tail v j) = 0} =
      (∏ i : Fin n, (2 ^ n - 2 ^ (i : ℕ))) * 2 ^ n := by
  rw [Fintype.card_congr (exceptionalBasisEquivKernelBasisProd g hg),
    Fintype.card_prod]
  have hdim : Module.finrank F2 (LinearMap.ker g) = n := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hg
    rw [Module.finrank_fin_fun] at h
    omega
  have htail :
      Fintype.card {tail : Fin n → LinearMap.ker g //
        LinearIndependent F2 (fun j => (tail j : Fin (n + 1) → F2))} =
        ∏ i : Fin n, (2 ^ n - 2 ^ (i : ℕ)) := by
    let e :
        {tail : Fin n → LinearMap.ker g //
          LinearIndependent F2 (fun j => (tail j : Fin (n + 1) → F2))} ≃
        {tail : Fin n → LinearMap.ker g // LinearIndependent F2 tail} :=
      Equiv.subtypeEquiv (Equiv.refl _) fun tail => by
        constructor
        · intro h
          exact LinearIndependent.of_comp (LinearMap.ker g).subtype (by
            simpa [Function.comp_def] using h)
        · intro h
          simpa [Function.comp_def] using
            h.map' (LinearMap.ker g).subtype (Submodule.ker_subtype _)
    rw [Fintype.card_congr e, ← Nat.card_eq_fintype_card,
      card_linearIndependent (by rw [hdim])]
    simp [hdim]
  have hhead :
      Fintype.card {x : Fin (n + 1) → F2 // g x ≠ 0} = 2 ^ n := by
    change Fintype.card {x : Fin (n + 1) → F2 // ¬g x = 0} = _
    rw [Fintype.card_subtype_compl]
    have hkerCard :
        Fintype.card {x : Fin (n + 1) → F2 // g x = 0} =
          Fintype.card (LinearMap.ker g) := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquiv (Equiv.refl _) fun x => LinearMap.mem_ker.symm
    rw [hkerCard]
    rw [Module.card_eq_pow_finrank (K := F2) (V := LinearMap.ker g), hdim]
    simp [pow_succ]
    omega
  rw [htail, hhead]

/-- **KMS Lemma C.3, exceptional-basis density denominator.**  The full set of
ordered bases of `F2^(n+1)` has `2^(n+1) - 1` times as many members as the
exceptional set for any fixed nonzero functional. -/
theorem card_independentBasis_eq_card_exceptionalBasis_mul {n : ℕ}
    (g : (Fin (n + 1) → F2) →ₗ[F2] F2) (hg : g ≠ 0) :
    Fintype.card {v : Fin (n + 1) → (Fin (n + 1) → F2) //
      LinearIndependent F2 v} =
      Fintype.card {v : Fin (n + 1) → (Fin (n + 1) → F2) //
        LinearIndependent F2 v ∧ ∀ j : Fin n, g (Fin.tail v j) = 0} *
        (2 ^ (n + 1) - 1) := by
  rw [← Nat.card_eq_fintype_card,
    card_linearIndependent (by rw [Module.finrank_fin_fun]),
    card_exceptionalBasis g hg]
  simp only [Module.finrank_fin_fun, ZMod.card]
  rw [Fin.prod_univ_succ]
  have hterm (i : Fin n) :
      2 ^ (n + 1) - 2 ^ (i.succ : ℕ) =
        (2 ^ n - 2 ^ (i : ℕ)) * 2 := by
    simp only [Nat.pow_succ]
    exact (Nat.mul_sub_right_distrib _ _ _).symm
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib]
  simp
  ac_rfl

/-- **KMS Lemma C.3, exceptional-basis density bound.**  The probability that
all `n` tail vectors of a uniformly random ordered basis of `F2^(n+1)` lie in
the kernel of a fixed nonzero functional is at most `2⁻ⁿ`. -/
theorem exceptionalBasisDensity_le {n : ℕ}
    (g : (Fin (n + 1) → F2) →ₗ[F2] F2) (hg : g ≠ 0) :
    (Fintype.card {v : Fin (n + 1) → (Fin (n + 1) → F2) //
        LinearIndependent F2 v ∧ ∀ j : Fin n, g (Fin.tail v j) = 0} : ℝ) /
      Fintype.card {v : Fin (n + 1) → (Fin (n + 1) → F2) //
        LinearIndependent F2 v} ≤
      1 / (2 : ℝ) ^ n := by
  let exceptional := {v : Fin (n + 1) → (Fin (n + 1) → F2) //
    LinearIndependent F2 v ∧ ∀ j : Fin n, g (Fin.tail v j) = 0}
  have hcard :
      Fintype.card {v : Fin (n + 1) → (Fin (n + 1) → F2) //
        LinearIndependent F2 v} =
        Fintype.card exceptional * (2 ^ (n + 1) - 1) := by
    simpa [exceptional] using card_independentBasis_eq_card_exceptionalBasis_mul g hg
  have hExceptionalNat : 0 < Fintype.card exceptional := by
    change 0 < Fintype.card {v : Fin (n + 1) → (Fin (n + 1) → F2) //
      LinearIndependent F2 v ∧ ∀ j : Fin n, g (Fin.tail v j) = 0}
    rw [card_exceptionalBasis g hg]
    exact Nat.mul_pos (Finset.prod_pos fun i _ =>
      Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by omega) i.isLt)) (pow_pos (by omega) _)
  have hExceptional : (Fintype.card exceptional : ℝ) ≠ 0 := by
    exact_mod_cast hExceptionalNat.ne'
  have hPow : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) _
  have hFactor : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) - 1 := by
    have hPowOne : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    nlinarith
  have hCastFactor : (((2 ^ (n + 1) - 1 : ℕ) : ℝ)) =
      (2 : ℝ) ^ (n + 1) - 1 := by
    rw [Nat.cast_sub (by
      have hp : 0 < 2 ^ (n + 1) := pow_pos (by omega) _
      omega), Nat.cast_pow]
    norm_num
  change (Fintype.card exceptional : ℝ) / _ ≤ _
  rw [hcard, Nat.cast_mul, hCastFactor]
  calc
    (Fintype.card exceptional : ℝ) /
          ((Fintype.card exceptional : ℝ) * (2 ^ (n + 1) - 1)) =
        1 / ((2 : ℝ) ^ (n + 1) - 1) := by
          field_simp
    _ ≤ 1 / (2 : ℝ) ^ n := one_div_le_one_div_of_le hPow hFactor

/-- **KMS Lemma C.3, head shear.**  Adding one tail vector to the head of a
`Fin (n+1)`-indexed tuple preserves linear independence.  This is the
sign-reversing shear used off the exceptional set. -/
theorem linearIndependent_cons_add_tail_iff {n : ℕ}
    (head : Fin (n + 1) → F2) (tail : Fin n → (Fin (n + 1) → F2)) (j : Fin n) :
    LinearIndependent F2 (Fin.cons (head + tail j) tail) ↔
      LinearIndependent F2 (Fin.cons head tail) := by
  rw [linearIndependent_finCons, linearIndependent_finCons]
  constructor
  · rintro ⟨htail, hhead⟩
    refine ⟨htail, ?_⟩
    intro hmem
    apply hhead
    exact (Submodule.span F2 (Set.range tail)).add_mem hmem
      (Submodule.subset_span (Set.mem_range_self j))
  · rintro ⟨htail, hhead⟩
    refine ⟨htail, ?_⟩
    intro hmem
    apply hhead
    have hj : tail j ∈ Submodule.span F2 (Set.range tail) :=
      Submodule.subset_span (Set.mem_range_self j)
    have hsub := (Submodule.span F2 (Set.range tail)).sub_mem hmem hj
    simpa using hsub

/-- An index `j` with `g (tail j) ≠ 0`, chosen by `Classical.choose`, for the shear of
Lemma C.3.  It does not depend on the proof `h` (`detectedTailIndex_proof_irrel`). -/
def detectedTailIndex {n : ℕ}
    (g : (Fin (n + 1) → F2) →ₗ[F2] F2)
    (tail : Fin n → (Fin (n + 1) → F2))
    (h : ¬∀ j, g (tail j) = 0) : Fin n :=
  Classical.choose (not_forall.mp h)

@[simp] theorem detectedTailIndex_proof_irrel {n : ℕ}
    (g : (Fin (n + 1) → F2) →ₗ[F2] F2)
    (tail : Fin n → (Fin (n + 1) → F2))
    (h h' : ¬∀ j, g (tail j) = 0) :
    detectedTailIndex g tail h = detectedTailIndex g tail h' := by
  rfl

/-- **KMS Lemma C.3, good-basis shear equivalence.**  Off the exceptional
set, choose a tail vector detected by `g` and add it to the head.  The tail is
unchanged, so the same detected coordinate is chosen on the second
application and the characteristic-two shear is an involution. -/
def goodBasisHeadShear {n : ℕ}
    (g : (Fin (n + 1) → F2) →ₗ[F2] F2) :
    {v : Fin (n + 1) → (Fin (n + 1) → F2) //
      LinearIndependent F2 v ∧ ¬∀ j : Fin n, g (Fin.tail v j) = 0} ≃
    {v : Fin (n + 1) → (Fin (n + 1) → F2) //
      LinearIndependent F2 v ∧ ¬∀ j : Fin n, g (Fin.tail v j) = 0} where
  toFun v := by
    let j := detectedTailIndex g (Fin.tail v.1) v.2.2
    exact ⟨Fin.cons (v.1 0 + Fin.tail v.1 j) (Fin.tail v.1),
      (linearIndependent_cons_add_tail_iff (v.1 0) (Fin.tail v.1) j).2 (by
        simpa only [Fin.cons_self_tail] using v.2.1), by
      simpa using v.2.2⟩
  invFun v := by
    let j := detectedTailIndex g (Fin.tail v.1) v.2.2
    exact ⟨Fin.cons (v.1 0 + Fin.tail v.1 j) (Fin.tail v.1),
      (linearIndependent_cons_add_tail_iff (v.1 0) (Fin.tail v.1) j).2 (by
        simpa only [Fin.cons_self_tail] using v.2.1), by
      simpa using v.2.2⟩
  left_inv v := by
    apply Subtype.ext
    change Fin.cons ((v.1 0 + _) + _) (Fin.tail v.1) = v.1
    simp only [Fin.tail_cons]
    rw [add_assoc, Grassmann.add_self_eq_zero_of_f2, add_zero]
    exact Fin.cons_self_tail v.1
  right_inv v := by
    apply Subtype.ext
    change Fin.cons ((v.1 0 + _) + _) (Fin.tail v.1) = v.1
    simp only [Fin.tail_cons]
    rw [add_assoc, Grassmann.add_self_eq_zero_of_f2, add_zero]
    exact Fin.cons_self_tail v.1

/-- **KMS Lemma C.3, shear sign flip.**  On every good ordered basis, the
head shear flips the character selected at coordinate zero and leaves all
other coordinate characters unchanged. -/
theorem goodBasisHeadShear_characterProduct {n : ℕ}
    (s : Fin (n + 1) → ((Fin (n + 1) → F2) →ₗ[F2] F2))
    (v : {v : Fin (n + 1) → (Fin (n + 1) → F2) //
      LinearIndependent F2 v ∧ ¬∀ j : Fin n, s 0 (Fin.tail v j) = 0}) :
    (∏ i : Fin (n + 1),
        f2Sign (s i ((goodBasisHeadShear (s 0) v).1 i))) =
      -(∏ i : Fin (n + 1), f2Sign (s i (v.1 i))) := by
  let j := detectedTailIndex (s 0) (Fin.tail v.1) v.2.2
  have hj : s 0 (Fin.tail v.1 j) ≠ 0 := by
    exact Classical.choose_spec (not_forall.mp v.2.2)
  have hjOne : s 0 (Fin.tail v.1 j) = 1 := by
    have hcases : ∀ a : F2, a = 0 ∨ a = 1 := by decide
    exact (hcases _).resolve_left hj
  have hsign : f2Sign (s 0 (Fin.tail v.1 j)) = -1 := by
    rw [hjOne]
    norm_num [f2Sign, boolF2Equiv, Cube.sgn, finTwoEquiv]
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  change f2Sign (s 0 (v.1 0 + Fin.tail v.1 j)) * _ = _
  rw [map_add, f2Sign_add, hsign]
  have htail (i : Fin n) :
      (goodBasisHeadShear (s 0) v).1 i.succ = v.1 i.succ := by
    rfl
  simp_rw [htail]
  ring

/-- **KMS Lemma C.3, off-exceptional cancellation.**  If the selected head
functional detects at least one tail vector, its signed coordinate-character
product has average exactly zero over the good ordered bases. -/
theorem avg_goodBasis_characterProduct_eq_zero {n : ℕ}
    (s : Fin (n + 1) → ((Fin (n + 1) → F2) →ₗ[F2] F2)) :
    Probability.avg
        (fun v : {v : Fin (n + 1) → (Fin (n + 1) → F2) //
          LinearIndependent F2 v ∧ ¬∀ j : Fin n, s 0 (Fin.tail v j) = 0} =>
          ∏ i : Fin (n + 1), f2Sign (s i (v.1 i))) = 0 := by
  let Good := {v : Fin (n + 1) → (Fin (n + 1) → F2) //
    LinearIndependent F2 v ∧ ¬∀ j : Fin n, s 0 (Fin.tail v j) = 0}
  let f : Good → ℝ := fun v =>
    ∏ i : Fin (n + 1), f2Sign (s i (v.1 i))
  have hinvariant :
      Probability.avg (fun v : Good => f (goodBasisHeadShear (s 0) v)) = Probability.avg f := by
    unfold Probability.avg
    rw [Equiv.sum_comp]
  have hflip :
      Probability.avg (fun v : Good => f (goodBasisHeadShear (s 0) v)) =
        Probability.avg (fun v : Good => -f v) := by
    apply Probability.avg_eq_of_const
    intro v
    exact goodBasisHeadShear_characterProduct s v
  change Probability.avg f = 0
  have hneg : Probability.avg (fun v : Good => -f v) = -Probability.avg f := by
    unfold Probability.avg
    rw [Finset.sum_neg_distrib]
    ring
  rw [hflip, hneg] at hinvariant
  linarith

/-- **KMS Lemma C.3, fixed-head-coordinate estimate.**  If the functional in
coordinate zero is nonzero, its signed character product over uniformly
random ordered bases is at most `4 / 2^(n+1)` in absolute value. -/
theorem abs_avg_independentBasis_characterProduct_le {n : ℕ}
    (s : Fin (n + 1) → ((Fin (n + 1) → F2) →ₗ[F2] F2)) (hs : s 0 ≠ 0) :
    |Probability.avg
      (fun v : {v : Fin (n + 1) → (Fin (n + 1) → F2) //
        LinearIndependent F2 v} =>
        ∏ i : Fin (n + 1), f2Sign (s i (v.1 i)))| ≤
      4 / (2 : ℝ) ^ (n + 1) := by
  let Basis := {v : Fin (n + 1) → (Fin (n + 1) → F2) // LinearIndependent F2 v}
  let bad : Basis → Prop := fun v => ∀ j : Fin n, s 0 (Fin.tail v.1 j) = 0
  let good : Basis → Prop := fun v => ¬bad v
  let f : Basis → ℝ := fun v =>
    ∏ i : Fin (n + 1), f2Sign (s i (v.1 i))
  have hBasis : Nonempty Basis := by
    exact ⟨⟨Pi.basisFun F2 (Fin (n + 1)),
      (Pi.basisFun F2 (Fin (n + 1))).linearIndependent⟩⟩
  have hf : ∀ v : Basis, |f v| ≤ 1 := by
    intro v
    dsimp [f]
    rw [Finset.abs_prod]
    simp
  by_cases hn : n = 0
  · subst n
    calc
      |Probability.avg f| ≤ Probability.avg (fun v => |f v|) := Probability.abs_avg_le_avg_abs f
      _ ≤ Probability.avg (fun _ : Basis => (1 : ℝ)) := Probability.avg_le_avg hf
      _ = 1 := Probability.avg_const 1
      _ ≤ 4 / (2 : ℝ) ^ (0 + 1) := by norm_num
  · let DirectBad := {v : Fin (n + 1) → (Fin (n + 1) → F2) //
      LinearIndependent F2 v ∧ ∀ j : Fin n, s 0 (Fin.tail v j) = 0}
    let DirectGood := {v : Fin (n + 1) → (Fin (n + 1) → F2) //
      LinearIndependent F2 v ∧ ¬∀ j : Fin n, s 0 (Fin.tail v j) = 0}
    let badEquiv : {v : Basis // bad v} ≃ DirectBad := {
      toFun := fun v => ⟨v.1.1, v.1.2, v.2⟩
      invFun := fun v => ⟨⟨v.1, v.2.1⟩, v.2.2⟩
      left_inv := fun v => rfl
      right_inv := fun v => rfl }
    let goodEquiv : {v : Basis // good v} ≃ DirectGood := {
      toFun := fun v => ⟨v.1.1, v.1.2, v.2⟩
      invFun := fun v => ⟨⟨v.1, v.2.1⟩, v.2.2⟩
      left_inv := fun v => rfl
      right_inv := fun v => rfl }
    have hBadPos : 0 < Fintype.card DirectBad := by
      change 0 < Fintype.card {v : Fin (n + 1) → (Fin (n + 1) → F2) //
        LinearIndependent F2 v ∧ ∀ j : Fin n, s 0 (Fin.tail v j) = 0}
      rw [card_exceptionalBasis (s 0) hs]
      exact Nat.mul_pos (Finset.prod_pos fun i _ =>
        Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by omega) i.isLt)) (pow_pos (by omega) _)
    have hBadLt : Fintype.card DirectBad < Fintype.card Basis := by
      have hcard := card_independentBasis_eq_card_exceptionalBasis_mul (s 0) hs
      change Fintype.card Basis = Fintype.card DirectBad * (2 ^ (n + 1) - 1) at hcard
      rw [hcard]
      have hfactor : 1 < 2 ^ (n + 1) - 1 := by
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        have hp : 4 ≤ 2 ^ (n + 1) := by
          calc
            4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (n + 1) :=
              Nat.pow_le_pow_right (n := 2) (by norm_num) (by omega)
        omega
      nlinarith
    have hGoodCard : 0 < Fintype.card {v : Basis // good v} := by
      have hcomp := Fintype.card_subtype_compl bad
      have hbadCard : Fintype.card {v : Basis // bad v} = Fintype.card DirectBad :=
        Fintype.card_congr badEquiv
      change 0 < Fintype.card {v : Basis // ¬bad v}
      rw [hcomp, hbadCard]
      omega
    have hGood : Nonempty {v : Basis // good v} :=
      Fintype.card_pos_iff.mp hGoodCard
    have hgoodAvg : Probability.avg (fun v : {v : Basis // good v} => f v.1) = 0 := by
      have hdirect := avg_goodBasis_characterProduct_eq_zero s
      unfold Probability.avg at hdirect ⊢
      rw [← Equiv.sum_comp goodEquiv] at hdirect
      rw [Fintype.card_congr goodEquiv]
      change (∑ v : {v : Basis // good v}, f v.1) /
        (Fintype.card DirectGood : ℝ) = 0 at hdirect
      exact hdirect
    have hcondition := abs_avg_sub_avg_subtype_le_two_mul_complDensity
      good hGood f hf
    rw [hgoodAvg, sub_zero] at hcondition
    have hcomplCard :
        Fintype.card {v : Basis // ¬good v} = Fintype.card DirectBad := by
      calc
        Fintype.card {v : Basis // ¬good v} = Fintype.card {v : Basis // bad v} := by
          apply Fintype.card_congr
          exact Equiv.subtypeEquiv (Equiv.refl _) fun v => not_not
        _ = Fintype.card DirectBad := Fintype.card_congr badEquiv
    rw [hcomplCard] at hcondition
    have hdensity := exceptionalBasisDensity_le (s 0) hs
    change (Fintype.card DirectBad : ℝ) / Fintype.card Basis ≤
      1 / (2 : ℝ) ^ n at hdensity
    calc
      |Probability.avg f| ≤ 2 * ((Fintype.card DirectBad : ℝ) / Fintype.card Basis) := hcondition
      _ ≤ 2 * (1 / (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hdensity (by norm_num)
      _ = 4 / (2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring

/-- **KMS Lemma C.3.**  If at least one coordinate functional is nonzero, the
signed coordinate-character product over uniformly random ordered bases of
`F2^t` has absolute average at most `4 / 2^t`. -/
theorem abs_avg_independentBasis_characterProduct_le_of_exists_ne_zero
    {t : ℕ} (ht : 0 < t)
    (s : Fin t → ((Fin t → F2) →ₗ[F2] F2))
    (hs : ∃ i, s i ≠ 0) :
    |Probability.avg
      (fun v : {v : Fin t → (Fin t → F2) // LinearIndependent F2 v} =>
        ∏ i : Fin t, f2Sign (s i (v.1 i)))| ≤
      4 / (2 : ℝ) ^ t := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  obtain ⟨k, hk⟩ := hs
  let e : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k
  let s' : Fin (n + 1) → ((Fin (n + 1) → F2) →ₗ[F2] F2) := fun i => s (e i)
  have hs' : s' 0 ≠ 0 := by
    simpa [s', e] using hk
  let Basis := {v : Fin (n + 1) → (Fin (n + 1) → F2) // LinearIndependent F2 v}
  let reindexBasis : Basis ≃ Basis := {
    toFun := fun v => ⟨fun i => v.1 (e i), v.2.comp e e.injective⟩
    invFun := fun v => ⟨fun i => v.1 (e.symm i), v.2.comp e.symm e.symm.injective⟩
    left_inv := fun v => by
      apply Subtype.ext
      funext i
      simp
    right_inv := fun v => by
      apply Subtype.ext
      funext i
      simp }
  let f : Basis → ℝ := fun v => ∏ i : Fin (n + 1), f2Sign (s i (v.1 i))
  let f' : Basis → ℝ := fun v => ∏ i : Fin (n + 1), f2Sign (s' i (v.1 i))
  have hpoint (v : Basis) : f' (reindexBasis v) = f v := by
    change (∏ i : Fin (n + 1), f2Sign (s (e i) (v.1 (e i)))) =
      ∏ i : Fin (n + 1), f2Sign (s i (v.1 i))
    exact Equiv.prod_comp e (fun i => f2Sign (s i (v.1 i)))
  have hinvariant : Probability.avg (fun v : Basis => f' (reindexBasis v)) = Probability.avg f' := by
    unfold Probability.avg
    rw [Equiv.sum_comp]
  have havg : Probability.avg f = Probability.avg f' := by
    calc
      Probability.avg f = Probability.avg (fun v : Basis => f' (reindexBasis v)) := by
        apply Probability.avg_eq_of_const
        intro v
        exact (hpoint v).symm
      _ = Probability.avg f' := hinvariant
  change |Probability.avg f| ≤ _
  rw [havg]
  exact abs_avg_independentBasis_characterProduct_le s' hs'

/-- **KMS Lemma C.3, coordinate-free form.**  The basis-character estimate
transports along coordinates to any finite `t`-dimensional `F2`-space. -/
theorem abs_avg_linearIndependent_characterProduct_le_of_exists_ne_zero
    {t : ℕ} (ht : 0 < t) {W : Type*} [AddCommGroup W] [Module F2 W] [Fintype W]
    (e : W ≃ₗ[F2] (Fin t → F2)) (s : Fin t → (W →ₗ[F2] F2))
    (hs : ∃ i, s i ≠ 0) :
    |Probability.avg (fun v : {v : Fin t → W // LinearIndependent F2 v} =>
      ∏ i : Fin t, f2Sign (s i (v.1 i)))| ≤
      4 / (2 : ℝ) ^ t := by
  let StandardBasis :=
    {v : Fin t → (Fin t → F2) // LinearIndependent F2 v}
  let WBasis := {v : Fin t → W // LinearIndependent F2 v}
  let basisEquiv : WBasis ≃ StandardBasis := {
    toFun := fun v => ⟨fun i => e (v.1 i), by
      simpa [Function.comp_def] using
        v.2.map' e.toLinearMap (LinearEquiv.ker e)⟩
    invFun := fun v => ⟨fun i => e.symm (v.1 i), by
      simpa [Function.comp_def] using
        v.2.map' e.symm.toLinearMap (LinearEquiv.ker e.symm)⟩
    left_inv := fun v => by
      apply Subtype.ext
      funext i
      simp
    right_inv := fun v => by
      apply Subtype.ext
      funext i
      simp }
  let s' : Fin t → ((Fin t → F2) →ₗ[F2] F2) := fun i =>
    (s i).comp e.symm.toLinearMap
  have hs' : ∃ i, s' i ≠ 0 := by
    obtain ⟨i, hi⟩ := hs
    refine ⟨i, ?_⟩
    intro hzero
    apply hi
    ext x
    have hx := LinearMap.congr_fun hzero (e x)
    simpa [s'] using hx
  let f : WBasis → ℝ := fun v => ∏ i : Fin t, f2Sign (s i (v.1 i))
  let f' : StandardBasis → ℝ := fun v => ∏ i : Fin t, f2Sign (s' i (v.1 i))
  have hpoint (v : WBasis) : f' (basisEquiv v) = f v := by
    apply Finset.prod_congr rfl
    intro i _
    simp [s', basisEquiv]
  have hinvariant : Probability.avg (fun v : WBasis => f' (basisEquiv v)) = Probability.avg f' := by
    unfold Probability.avg
    rw [Equiv.sum_comp, Fintype.card_congr basisEquiv]
  have havg : Probability.avg f = Probability.avg f' := by
    calc
      Probability.avg f = Probability.avg (fun v : WBasis => f' (basisEquiv v)) := by
        apply Probability.avg_eq_of_const
        intro v
        exact (hpoint v).symm
      _ = Probability.avg f' := hinvariant
  change |Probability.avg f| ≤ _
  rw [havg]
  exact abs_avg_independentBasis_characterProduct_le_of_exists_ne_zero ht s' hs'

/-- **KMS Appendix B.1, fixed-space row functional.**  On a `t`-space `B`,
the `i`th factor in the inspected Fourier coefficient is the sum of the table
label (when `i ∈ T`) and the restriction of the `i`th ambient Walsh
frequency. -/
def inspectedBasisRowFunctional {t ell : ℕ}
    (A : DKKMS.Assignment t (Fin ell → F2)) (T : Finset (Fin t))
    (S : Fin t → (Fin ell → F2)) (B : GrVertex t (Fin ell → F2))
    (i : Fin t) : B →ₗ[F2] F2 :=
  (if i ∈ T then A B else 0) +
    (UniqueGames.dotPairing (S i)).comp B.1.subtype

/-- Vanishing of the inspected row at an active output coordinate says that
the table label equals the restriction of that row's global dot character. -/
theorem agreement_of_inspectedBasisRowFunctional_eq_zero
    {t ell : ℕ} (A : DKKMS.Assignment t (Fin ell → F2))
    (T : Finset (Fin t)) (S : Fin t → (Fin ell → F2))
    (B : GrVertex t (Fin ell → F2)) (i : Fin t) (hi : i ∈ T)
    (hzero : inspectedBasisRowFunctional A T S B i = 0) :
    A B = Grassmann.globalRes (UniqueGames.dotPairing (S i))
      (B : Submodule F2 (Fin ell → F2)) := by
  unfold inspectedBasisRowFunctional at hzero
  rw [ite_eq_left hi] at hzero
  exact (Grassmann.add_eq_zero_iff_eq_of_f2 _ _).mp hzero

/-- **KMS Appendix B.1, fixed-space coefficient inspection.**  On an ordered
basis of `B`, the selected output-coordinate product times its tuple Walsh
character is exactly the product of the inspected row functionals. -/
theorem basis_coordinateProduct_mul_hCharacter_eq {t ell : ℕ}
    (A : DKKMS.Assignment t (Fin ell → F2)) (T : Finset (Fin t))
    (S : Fin t → (Fin ell → F2)) (B : GrVertex t (Fin ell → F2))
    (w : SpanFiber t (B : Submodule F2 (Fin ell → F2))) :
    (∏ i ∈ T,
        f2Sign (A B ⟨w.1 i, mem_of_spanTuple_eq w.2.2 i⟩)) *
      hCharacter (UniqueGames.dotPairing (ι := Fin ell)) S w.1 =
    ∏ i : Fin t,
      f2Sign (inspectedBasisRowFunctional A T S B i
        ⟨w.1 i, mem_of_spanTuple_eq w.2.2 i⟩) := by
  unfold inspectedBasisRowFunctional hCharacter Grassmann.walsh
  simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
    apply_ite]
  simp_rw [← f2Sign_eq_hGraph_f2Sign]
  simp_rw [f2Sign_add]
  rw [Finset.prod_mul_distrib]
  congr 1
  calc
    (∏ i ∈ T, f2Sign (A B ⟨w.1 i, mem_of_spanTuple_eq w.2.2 i⟩)) =
        ∏ i ∈ (Finset.univ : Finset (Fin t)) with i ∈ T,
          f2Sign (A B ⟨w.1 i, mem_of_spanTuple_eq w.2.2 i⟩) := by simp
    _ = ∏ i ∈ (Finset.univ : Finset (Fin t)),
          if i ∈ T then
            f2Sign (A B ⟨w.1 i, mem_of_spanTuple_eq w.2.2 i⟩)
          else 1 := Finset.prod_filter _ _
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ T
      · simp [hi]
      · simp [hi]

/-- **KMS Appendix B.1, bad-space coefficient bound.**  If one inspected row
functional on `B` is nonzero, Lemma C.3 bounds the complete ordered-basis
average of the selected coefficient integrand by `4 / 2^t`. -/
theorem abs_avg_spanFiber_coordinateProduct_mul_hCharacter_le
    {t ell : ℕ} (ht : 0 < t)
    (A : DKKMS.Assignment t (Fin ell → F2)) (T : Finset (Fin t))
    (S : Fin t → (Fin ell → F2)) (B : GrVertex t (Fin ell → F2))
    (e : (B : Submodule F2 (Fin ell → F2)) ≃ₗ[F2] (Fin t → F2))
    (hrow : ∃ i, inspectedBasisRowFunctional A T S B i ≠ 0) :
    |Probability.avg (fun w : SpanFiber t (B : Submodule F2 (Fin ell → F2)) =>
      (∏ i ∈ T,
          f2Sign (A B ⟨w.1 i, mem_of_spanTuple_eq w.2.2 i⟩)) *
        hCharacter (UniqueGames.dotPairing (ι := Fin ell)) S w.1)| ≤
      4 / (2 : ℝ) ^ t := by
  let _ : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  let InternalBasis := {v : Fin t → (B : Submodule F2 (Fin ell → F2)) //
    LinearIndependent F2 v}
  let liEquivOrdered : InternalBasis ≃ OrderedBases t (B : Submodule F2 (Fin ell → F2)) := {
    toFun := fun v => ⟨v.1, v.2, v.2.span_eq_top_of_card_eq_finrank (by
      rw [Fintype.card_fin, B.2])⟩
    invFun := fun v => ⟨v.1, v.2.1⟩
    left_inv := fun v => rfl
    right_inv := fun v => rfl }
  let basisEquiv : InternalBasis ≃ SpanFiber t (B : Submodule F2 (Fin ell → F2)) :=
    liEquivOrdered.trans (spanFiberEquivOrderedBases t (B : Submodule F2 (Fin ell → F2))).symm
  let f : SpanFiber t (B : Submodule F2 (Fin ell → F2)) → ℝ := fun w =>
    (∏ i ∈ T, f2Sign (A B ⟨w.1 i, mem_of_spanTuple_eq w.2.2 i⟩)) *
      hCharacter (UniqueGames.dotPairing (ι := Fin ell)) S w.1
  let f' : InternalBasis → ℝ := fun v =>
    ∏ i : Fin t, f2Sign (inspectedBasisRowFunctional A T S B i (v.1 i))
  have hpoint (v : InternalBasis) : f (basisEquiv v) = f' v := by
    simpa [f, f', basisEquiv, liEquivOrdered, spanFiberEquivOrderedBases] using
      basis_coordinateProduct_mul_hCharacter_eq A T S B (basisEquiv v)
  have hinvariant : Probability.avg (fun v : InternalBasis => f (basisEquiv v)) = Probability.avg f := by
    unfold Probability.avg
    rw [Equiv.sum_comp, Fintype.card_congr basisEquiv]
  have havg : Probability.avg f = Probability.avg f' := by
    calc
      Probability.avg f = Probability.avg (fun v : InternalBasis => f (basisEquiv v)) := hinvariant.symm
      _ = Probability.avg f' := by
        apply Probability.avg_eq_of_const
        exact hpoint
  change |Probability.avg f| ≤ _
  rw [havg]
  exact abs_avg_linearIndependent_characterProduct_le_of_exists_ne_zero
    ht e (fun i => inspectedBasisRowFunctional A T S B i) hrow

/-- **KMS Appendix B.1, selected-coefficient conditioning loss.**  Replacing
the complete tuple Fourier coefficient by its restriction to independent
tuples costs at most twice the dependent-tuple density from Fact C.4. -/
theorem abs_fourierCoeff_sub_avg_independent_le
    {t ell : ℕ} (ht : t ≤ ell)
    (A : DKKMS.Assignment t (Fin ell → F2)) (T : Finset (Fin t))
    (S : Fin t → (Fin ell → F2)) :
    |Grassmann.fourierCoeff
          (UniqueGames.dotPairing (ι := Fin ell))
          (tupleCoordinateProduct A T) S -
        Probability.avg
          (fun w : {x : HVertex (Fin t) (Fin ell → F2) // IndepTuple x} =>
            tupleCoordinateProduct A T w.1 *
              hCharacter (UniqueGames.dotPairing (ι := Fin ell)) S w.1)| ≤
      2 * ((2 : ℝ) ^ t / 2 ^ ell) := by
  let f : HVertex (Fin t) (Fin ell → F2) → ℝ := fun w =>
    tupleCoordinateProduct A T w *
      hCharacter (UniqueGames.dotPairing (ι := Fin ell)) S w
  have hindependent :
      Nonempty {x : HVertex (Fin t) (Fin ell → F2) // IndepTuple x} := by
    let x : HVertex (Fin t) (Fin ell → F2) :=
      fun i => Pi.basisFun F2 (Fin ell) (Fin.castLE ht i)
    refine ⟨⟨x, ?_⟩⟩
    exact (Pi.basisFun F2 (Fin ell)).linearIndependent.comp
      (Fin.castLE ht) (Fin.castLE_injective ht)
  have hf : ∀ w, |f w| ≤ 1 := by
    intro w
    have hsq : f w ^ 2 = 1 := by
      dsimp [f]
      rw [mul_pow, tupleCoordinateProduct_sq, hCharacter_sq, one_mul]
    rcases sq_eq_one_iff.mp hsq with h | h <;> rw [h] <;> norm_num
  have hcondition := abs_avg_sub_avg_subtype_le_two_mul_complDensity
    (fun w : HVertex (Fin t) (Fin ell → F2) => IndepTuple w)
    hindependent f hf
  have hdensity :
      (Fintype.card
          {x : HVertex (Fin t) (Fin ell → F2) // ¬IndepTuple x} : ℝ) /
          Fintype.card (HVertex (Fin t) (Fin ell → F2)) =
        dependentTupleDensity t ell := by
    unfold dependentTupleDensity
    rw [Fintype.card_eq_nat_card]
    congr 1
    simp [HVertex, ← pow_mul]
  unfold Grassmann.fourierCoeff
  change |Probability.avg f - _| ≤ _
  rw [hdensity] at hcondition
  exact hcondition.trans
    (mul_le_mul_of_nonneg_left (dependentTupleDensity_le ht) (by norm_num))

/-- **KMS Appendix B.1, selected-coefficient span disintegration.**  After
conditioning on independence, the selected tuple coefficient is exactly the
uniform average over `t`-spaces of the complete ordered-basis average of the
inspected row-functional product. -/
theorem avg_independent_tupleCoefficient_eq_avg_spanFiber_rows
    {t ell : ℕ} (ht : t ≤ ell)
    (A : DKKMS.Assignment t (Fin ell → F2)) (T : Finset (Fin t))
    (S : Fin t → (Fin ell → F2)) :
    Probability.avg
        (fun w : {x : HVertex (Fin t) (Fin ell → F2) // IndepTuple x} =>
          tupleCoordinateProduct A T w.1 *
            hCharacter (UniqueGames.dotPairing (ι := Fin ell)) S w.1) =
      Probability.avg (fun B : GrVertex t (Fin ell → F2) =>
        Probability.avg (fun w : SpanFiber t (B : Submodule F2 (Fin ell → F2)) =>
          ∏ i : Fin t,
            f2Sign (inspectedBasisRowFunctional A T S B i
              ⟨w.1 i, mem_of_spanTuple_eq w.2.2 i⟩))) := by
  rw [avg_independent_eq_avg_spanFiber (by simpa using ht)]
  apply Probability.avg_eq_of_const
  intro B
  apply Probability.avg_eq_of_const
  intro w
  calc
    tupleCoordinateProduct A T w.1 *
          hCharacter (UniqueGames.dotPairing (ι := Fin ell)) S w.1 =
        (∏ i ∈ T,
          f2Sign (A B ⟨w.1 i, mem_of_spanTuple_eq w.2.2 i⟩)) *
          hCharacter (UniqueGames.dotPairing (ι := Fin ell)) S w.1 := by
            congr 1
            unfold tupleCoordinateProduct
            apply Finset.prod_congr rfl
            intro i _
            rw [tupleLabel_of_indep A w.1 w.2.1]
            have hB : grVertexOfIndep w.2.1 = B := Subtype.ext w.2.2
            have assignment_apply_eq
                (B' C' : GrVertex t (Fin ell → F2)) (h : B' = C')
                (x : Fin ell → F2) (hx : x ∈ (B' : Submodule F2 (Fin ell → F2)))
                (hy : x ∈ (C' : Submodule F2 (Fin ell → F2))) :
                A B' ⟨x, hx⟩ = A C' ⟨x, hy⟩ := by
              subst C'
              rfl
            apply congrArg f2Sign
            exact assignment_apply_eq _ _ hB (w.1 i)
              (mem_spanTuple w.1 i) (mem_of_spanTuple_eq w.2.2 i)
    _ = _ := basis_coordinateProduct_mul_hCharacter_eq A T S B w

/-- **KMS Appendix B.1, aggregate Lemma C.3 bound.**  The absolute value of
the span-disintegrated selected coefficient is bounded by the density of
spaces on which every inspected row vanishes, plus `4 / 2^t`. -/
theorem abs_avg_spanFiber_rows_le_zeroRowDensity_add
    {t ell : ℕ} (ht0 : 0 < t) (htell : t ≤ ell)
    (A : DKKMS.Assignment t (Fin ell → F2)) (T : Finset (Fin t))
    (S : Fin t → (Fin ell → F2)) :
    |Probability.avg (fun B : GrVertex t (Fin ell → F2) =>
        Probability.avg (fun w : SpanFiber t (B : Submodule F2 (Fin ell → F2)) =>
          ∏ i : Fin t,
            f2Sign (inspectedBasisRowFunctional A T S B i
              ⟨w.1 i, mem_of_spanTuple_eq w.2.2 i⟩)))| ≤
      Probability.avg (fun B : GrVertex t (Fin ell → F2) =>
        if ∀ i, inspectedBasisRowFunctional A T S B i = 0 then (1 : ℝ) else 0) +
        4 / (2 : ℝ) ^ t := by
  let inner : GrVertex t (Fin ell → F2) → ℝ := fun B =>
    Probability.avg (fun w : SpanFiber t (B : Submodule F2 (Fin ell → F2)) =>
      ∏ i : Fin t,
        f2Sign (inspectedBasisRowFunctional A T S B i
          ⟨w.1 i, mem_of_spanTuple_eq w.2.2 i⟩))
  let zeroRows : GrVertex t (Fin ell → F2) → Prop := fun B =>
    ∀ i, inspectedBasisRowFunctional A T S B i = 0
  have hBasisCount : 0 < orderedBasisCount t := by
    let x : HVertex (Fin t) (Fin t → F2) := Pi.basisFun F2 (Fin t)
    have hx : IndepTuple x := (Pi.basisFun F2 (Fin t)).linearIndependent
    let L : GrVertex t (Fin t → F2) := grVertexOfIndep hx
    rw [← card_spanFiber_eq_orderedBasisCount L]
    let _ : Nonempty (SpanFiber t (L : Submodule F2 (Fin t → F2))) :=
      ⟨⟨x, hx, rfl⟩⟩
    exact Nat.card_pos
  have hFiberNonempty (B : GrVertex t (Fin ell → F2)) :
      Nonempty (SpanFiber t (B : Submodule F2 (Fin ell → F2))) := by
    apply Fintype.card_pos_iff.mp
    rw [← Nat.card_eq_fintype_card, card_spanFiber_eq_orderedBasisCount]
    exact hBasisCount
  have hinner (B : GrVertex t (Fin ell → F2)) :
      |inner B| ≤ (if zeroRows B then (1 : ℝ) else 0) + 4 / (2 : ℝ) ^ t := by
    let _ := hFiberNonempty B
    by_cases hzero : zeroRows B
    · have hpoint :
          (fun w : SpanFiber t (B : Submodule F2 (Fin ell → F2)) =>
            ∏ i : Fin t,
              f2Sign (inspectedBasisRowFunctional A T S B i
                ⟨w.1 i, mem_of_spanTuple_eq w.2.2 i⟩)) =
            fun _ => (1 : ℝ) := by
          funext w
          apply Finset.prod_eq_one
          intro i _
          rw [hzero i]
          simp
      rw [ite_eq_left hzero]
      have hinnerOne : inner B = 1 := by
        dsimp [inner]
        rw [hpoint, Probability.avg_const]
      rw [hinnerOne, abs_one]
      have heta : (0 : ℝ) ≤ 4 / (2 : ℝ) ^ t := by positivity
      linarith
    · rw [ite_eq_right hzero, zero_add]
      have hrow : ∃ i, inspectedBasisRowFunctional A T S B i ≠ 0 := by
        apply not_forall.mp
        simpa [zeroRows] using hzero
      have hrank : Module.finrank F2 (B : Submodule F2 (Fin ell → F2)) =
          Module.finrank F2 (Fin t → F2) := by
        rw [B.2, Module.finrank_fin_fun]
      obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hrank
      have heq : inner B =
          Probability.avg (fun w : SpanFiber t (B : Submodule F2 (Fin ell → F2)) =>
            (∏ i ∈ T,
                f2Sign (A B ⟨w.1 i, mem_of_spanTuple_eq w.2.2 i⟩)) *
              hCharacter (UniqueGames.dotPairing (ι := Fin ell)) S w.1) := by
        dsimp [inner]
        apply Probability.avg_eq_of_const
        intro w
        exact (basis_coordinateProduct_mul_hCharacter_eq A T S B w).symm
      rw [heq]
      exact abs_avg_spanFiber_coordinateProduct_mul_hCharacter_le
        ht0 A T S B e hrow
  have hGr : Nonempty (GrVertex t (Fin ell → F2)) :=
    Grassmann.grVertex_nonempty (ell := t) (by simpa using htell)
  let _ := hGr
  calc
    |Probability.avg inner| ≤ Probability.avg (fun B => |inner B|) := Probability.abs_avg_le_avg_abs inner
    _ ≤ Probability.avg (fun B =>
        (if zeroRows B then (1 : ℝ) else 0) + 4 / (2 : ℝ) ^ t) :=
      Probability.avg_le_avg hinner
    _ = Probability.avg (fun B => if zeroRows B then (1 : ℝ) else 0) +
        4 / (2 : ℝ) ^ t := by
      rw [Probability.avg_add, Probability.avg_const]

/-- **KMS Appendix B.1, coefficient-to-small-space agreement extraction.**
A nonempty selected output set turns any large tuple Fourier coefficient into
agreement of the small-space table with one global dot character, up to the
dependent-tuple loss and the `4 / 2^t` Lemma C.3 loss. -/
theorem exists_global_of_nonempty_fourierCoeff
    {t ell : ℕ} (ht0 : 0 < t) (htell : t ≤ ell)
    (A : DKKMS.Assignment t (Fin ell → F2))
    (T : Finset (Fin t)) (hT : T ≠ ∅)
    (S : Fin t → (Fin ell → F2)) :
    ∃ g : (Fin ell → F2) →ₗ[F2] F2,
      |Grassmann.fourierCoeff
          (UniqueGames.dotPairing (ι := Fin ell))
          (tupleCoordinateProduct A T) S| -
          2 * ((2 : ℝ) ^ t / 2 ^ ell) - 4 / (2 : ℝ) ^ t ≤
        Probability.avg (fun B : GrVertex t (Fin ell → F2) =>
          if A B = Grassmann.globalRes g (B : Submodule F2 (Fin ell → F2)) then
            (1 : ℝ)
          else 0) := by
  obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hT
  let g : (Fin ell → F2) →ₗ[F2] F2 := UniqueGames.dotPairing (S k)
  let coeff : ℝ := Grassmann.fourierCoeff
    (UniqueGames.dotPairing (ι := Fin ell)) (tupleCoordinateProduct A T) S
  let independentCoeff : ℝ := Probability.avg
    (fun w : {x : HVertex (Fin t) (Fin ell → F2) // IndepTuple x} =>
      tupleCoordinateProduct A T w.1 *
        hCharacter (UniqueGames.dotPairing (ι := Fin ell)) S w.1)
  let spanCoeff : ℝ := Probability.avg (fun B : GrVertex t (Fin ell → F2) =>
    Probability.avg (fun w : SpanFiber t (B : Submodule F2 (Fin ell → F2)) =>
      ∏ i : Fin t,
        f2Sign (inspectedBasisRowFunctional A T S B i
          ⟨w.1 i, mem_of_spanTuple_eq w.2.2 i⟩)))
  let zeroDensity : ℝ := Probability.avg (fun B : GrVertex t (Fin ell → F2) =>
    if ∀ i, inspectedBasisRowFunctional A T S B i = 0 then (1 : ℝ) else 0)
  let agreement : ℝ := Probability.avg (fun B : GrVertex t (Fin ell → F2) =>
    if A B = Grassmann.globalRes g (B : Submodule F2 (Fin ell → F2)) then
      (1 : ℝ)
    else 0)
  have hcondition : |coeff - independentCoeff| ≤
      2 * ((2 : ℝ) ^ t / 2 ^ ell) := by
    exact abs_fourierCoeff_sub_avg_independent_le htell A T S
  have hfubini : independentCoeff = spanCoeff := by
    exact avg_independent_tupleCoefficient_eq_avg_spanFiber_rows htell A T S
  have haggregate : |spanCoeff| ≤ zeroDensity + 4 / (2 : ℝ) ^ t := by
    exact abs_avg_spanFiber_rows_le_zeroRowDensity_add ht0 htell A T S
  have hzeroAgreement : zeroDensity ≤ agreement := by
    apply Probability.avg_le_avg
    intro B
    by_cases hzero : ∀ i, inspectedBasisRowFunctional A T S B i = 0
    · have hAB : A B = Grassmann.globalRes g (B : Submodule F2 (Fin ell → F2)) := by
        exact agreement_of_inspectedBasisRowFunctional_eq_zero
          A T S B k hk (hzero k)
      simp [hzero, hAB]
    · by_cases hAB : A B = Grassmann.globalRes g (B : Submodule F2 (Fin ell → F2))
      · simp [hzero, hAB]
      · simp [hzero, hAB]
  have htriangle : |coeff| ≤ |coeff - independentCoeff| + |independentCoeff| := by
    calc
      |coeff| = |(coeff - independentCoeff) + independentCoeff| := by ring_nf
      _ ≤ |coeff - independentCoeff| + |independentCoeff| := abs_add_le _ _
  refine ⟨g, ?_⟩
  change |coeff| - _ - _ ≤ agreement
  rw [hfubini] at hcondition htriangle
  linarith

/-- A selected tuple Fourier coefficient has absolute value at most one.  Both
the table-coordinate product and the dot character are signs, so their product
is pointwise a sign and its uniform average lies in `[-1, 1]`. -/
theorem abs_fourierCoeff_tupleCoordinateProduct_le_one
    {t ell : ℕ} (A : DKKMS.Assignment t (Fin ell → F2))
    (T : Finset (Fin t)) (S : Fin t → (Fin ell → F2)) :
    |Grassmann.fourierCoeff
        (UniqueGames.dotPairing (ι := Fin ell))
        (tupleCoordinateProduct A T) S| ≤ 1 := by
  let f : HVertex (Fin t) (Fin ell → F2) → ℝ := fun w =>
    tupleCoordinateProduct A T w *
      hCharacter (UniqueGames.dotPairing (ι := Fin ell)) S w
  have hf : ∀ w, |f w| = 1 := by
    intro w
    have hsq : f w ^ 2 = 1 := by
      dsimp [f]
      rw [mul_pow, tupleCoordinateProduct_sq, hCharacter_sq, one_mul]
    rcases sq_eq_one_iff.mp hsq with h | h <;> rw [h] <;> norm_num
  unfold Grassmann.fourierCoeff
  change |Probability.avg f| ≤ 1
  calc
    |Probability.avg f| ≤ Probability.avg (fun w => |f w|) := Probability.abs_avg_le_avg_abs f
    _ = Probability.avg (fun _ => (1 : ℝ)) := Probability.avg_eq_of_const hf
    _ = 1 := Probability.avg_const 1

/-- **KMS Appendix B.1, fixed-space extraction.**  Excess of the encoded
Gowers value above the empty-coordinate baseline produces a global linear
function agreeing with the small-space table.  The two losses are exactly the
dependent-tuple conditioning loss and the aggregate Lemma C.3 loss. -/
theorem exists_global_of_baseline_add_le_gowersValue
    {t ell : ℕ} (ht0 : 0 < t) (htell : t ≤ ell)
    (A : DKKMS.Assignment t (Fin ell → F2)) {ε : ℝ}
    (hlarge : 1 / 2 ^ t + ε ≤ gowersValue (tupleSign A)) :
    ∃ g : (Fin ell → F2) →ₗ[F2] F2,
      ε - 2 * ((2 : ℝ) ^ t / 2 ^ ell) - 4 / (2 : ℝ) ^ t ≤
        Probability.avg (fun B : GrVertex t (Fin ell → F2) =>
          if A B = Grassmann.globalRes g (B : Submodule F2 (Fin ell → F2)) then
            (1 : ℝ)
          else 0) := by
  obtain ⟨T, hT, R, hcoeffSq⟩ :=
    exists_nonempty_fourierCoeff_sq_ge_of_baseline_add_le_gowersValue
      ht0 (tupleSign A) (tupleSign_sq A) hlarge
  rw [cube_fhat_coordinateProduct_tupleSign_eq_fourierCoeff] at hcoeffSq
  let coeff := Grassmann.fourierCoeff
    (UniqueGames.dotPairing (ι := Fin ell))
    (tupleCoordinateProduct A T) (walshRowFrequency R)
  have habsLe : |coeff| ≤ 1 :=
    abs_fourierCoeff_tupleCoordinateProduct_le_one A T (walshRowFrequency R)
  have habsSqLe : |coeff| ^ 2 ≤ |coeff| := by
    nlinarith [mul_nonneg (abs_nonneg coeff) (sub_nonneg.mpr habsLe)]
  have heps : ε ≤ |coeff| := by
    change ε ≤ coeff ^ 2 at hcoeffSq
    rw [← sq_abs] at hcoeffSq
    exact hcoeffSq.trans habsSqLe
  obtain ⟨g, hg⟩ := exists_global_of_nonempty_fourierCoeff
    ht0 htell A T hT (walshRowFrequency R)
  refine ⟨g, ?_⟩
  change |coeff| - _ - _ ≤ _ at hg
  linarith

/-- **KMS Appendix B.1, fixed-space extraction, square-root form.**
The Parseval step supplies `ε ≤ coeff ^ 2` for the selected Fourier
coefficient, so the extraction keeps the square root: the paper's own
chain passes from `f̂_T(S)^2 ≥ ε` to `|f̂_T(S)| ≥ √ε`.  This is the form used in the proof of
Theorem B.1, where the incoming excess `ε` is already the
*fourth* power of the test excess. -/
theorem exists_global_of_baseline_add_le_gowersValue_sqrt
    {t ell : ℕ} (ht0 : 0 < t) (htell : t ≤ ell)
    (A : DKKMS.Assignment t (Fin ell → F2)) {ε : ℝ}
    (hlarge : 1 / 2 ^ t + ε ≤ gowersValue (tupleSign A)) :
    ∃ g : (Fin ell → F2) →ₗ[F2] F2,
      Real.sqrt ε - 2 * ((2 : ℝ) ^ t / 2 ^ ell) - 4 / (2 : ℝ) ^ t ≤
        Probability.avg (fun B : GrVertex t (Fin ell → F2) =>
          if A B = Grassmann.globalRes g (B : Submodule F2 (Fin ell → F2)) then
            (1 : ℝ)
          else 0) := by
  obtain ⟨T, hT, R, hcoeffSq⟩ :=
    exists_nonempty_fourierCoeff_sq_ge_of_baseline_add_le_gowersValue
      ht0 (tupleSign A) (tupleSign_sq A) hlarge
  rw [cube_fhat_coordinateProduct_tupleSign_eq_fourierCoeff] at hcoeffSq
  let coeff := Grassmann.fourierCoeff
    (UniqueGames.dotPairing (ι := Fin ell))
    (tupleCoordinateProduct A T) (walshRowFrequency R)
  have heps : Real.sqrt ε ≤ |coeff| := by
    change ε ≤ coeff ^ 2 at hcoeffSq
    have hstep : Real.sqrt ε ≤ Real.sqrt (coeff ^ 2) := Real.sqrt_le_sqrt hcoeffSq
    rwa [Real.sqrt_sq_eq_abs] at hstep
  obtain ⟨g, hg⟩ := exists_global_of_nonempty_fourierCoeff
    ht0 htell A T hT (walshRowFrequency R)
  refine ⟨g, ?_⟩
  change |coeff| - _ - _ ≤ _ at hg
  linarith

/-- **KMS Appendix B.1, independent-tuple agreement reindex.**  Averaging the
coordinate agreement event over independent tuples in `F2^ell` is exactly
averaging table agreement with the global label over `Gr(ell,t)`. -/
theorem avg_independent_tupleLabel_eq {t ell : ℕ} (ht : t ≤ ell)
    (A : DKKMS.Assignment t (Fin ell → F2))
    (g : (Fin ell → F2) →ₗ[F2] F2) :
    Probability.avg
        (fun w : {x : HVertex (Fin t) (Fin ell → F2) // IndepTuple x} =>
          if tupleLabel A w.1 = (fun i => g (w.1 i)) then (1 : ℝ) else 0) =
      Probability.avg fun B : GrVertex t (Fin ell → F2) =>
        if A B = Grassmann.globalRes g (B : Submodule F2 (Fin ell → F2)) then
          (1 : ℝ)
        else 0 := by
  let φ : GrVertex t (Fin ell → F2) → ℝ := fun B =>
    if A B = Grassmann.globalRes g (B : Submodule F2 (Fin ell → F2)) then 1 else 0
  rw [← avg_independentSpan (by simpa using ht) φ]
  apply Probability.avg_eq_of_const
  intro w
  exact if_congr (tupleLabel_eq_global_iff A g w.1 w.2) rfl rfl

/-- **KMS Appendix B.1, fixed-coordinate exceptional-mass bound.**  The
complete tuple agreement average is at least the Grassmann agreement average
minus the dependent-tuple probability from Fact C.4. -/
theorem grassmannAgreement_sub_dependent_le_tupleAgreement
    {t ell : ℕ} (ht : t ≤ ell)
    (A : DKKMS.Assignment t (Fin ell → F2))
    (g : (Fin ell → F2) →ₗ[F2] F2) :
    Probability.avg (fun B : GrVertex t (Fin ell → F2) =>
          if A B = Grassmann.globalRes g (B : Submodule F2 (Fin ell → F2)) then
            (1 : ℝ)
          else 0) -
        (2 : ℝ) ^ t / 2 ^ ell ≤
      Probability.avg (fun x : HVertex (Fin t) (Fin ell → F2) =>
        if tupleLabel A x = (fun i => g (x i)) then (1 : ℝ) else 0) := by
  let f : HVertex (Fin t) (Fin ell → F2) → ℝ := fun x =>
    if tupleLabel A x = (fun i => g (x i)) then 1 else 0
  have hindependent :
      Nonempty {x : HVertex (Fin t) (Fin ell → F2) // IndepTuple x} := by
    let x : HVertex (Fin t) (Fin ell → F2) :=
      fun i => Pi.basisFun F2 (Fin ell) (Fin.castLE ht i)
    refine ⟨⟨x, ?_⟩⟩
    exact (Pi.basisFun F2 (Fin ell)).linearIndependent.comp
      (Fin.castLE ht) (Fin.castLE_injective ht)
  have hdiscard := avg_subtype_sub_complDensity_le
    (fun x : HVertex (Fin t) (Fin ell → F2) => IndepTuple x)
    hindependent f
      (fun x => by
        by_cases h : tupleLabel A x = (fun i => g (x i)) <;> simp [f, h])
      (fun x => by
        by_cases h : tupleLabel A x = (fun i => g (x i)) <;> simp [f, h])
  have hdensity :
      (Fintype.card
          {x : HVertex (Fin t) (Fin ell → F2) // ¬IndepTuple x} : ℝ) /
          Fintype.card (HVertex (Fin t) (Fin ell → F2)) =
        dependentTupleDensity t ell := by
    unfold dependentTupleDensity
    rw [Fintype.card_eq_nat_card]
    congr 1
    simp [HVertex, ← pow_mul]
  rw [avg_independent_tupleLabel_eq ht A g, hdensity] at hdiscard
  exact le_trans (sub_le_sub_left (dependentTupleDensity_le ht) _) hdiscard

/-! ## The Grassmann agreement test -/

variable {V : Type u} [AddCommGroup V] [Module F2 V]
  [Finite V] [Module.Finite F2 V]
variable {ell t : ℕ}

open Boolean Grassmann
open Classical in
/-- Acceptance indicator for the KMS `ell`-space versus `t`-space test. -/
def ellVsTConsistent (F : DKKMS.Assignment ell V) (A : DKKMS.Assignment t V)
    (B : GrVertex t V) (L : GrVertex ell V) : ℝ :=
  if h : (B : Submodule F2 V) ≤ (L : Submodule F2 V) then
    if A B = Grassmann.resLE h (F L) then (1 : ℝ) else 0
  else 0

omit [Module.Finite F2 V] in
/-- **KMS Appendix B.1, fixed-space flag reindex.**  For a fixed `ell`-space
`L`, the ambient test over `t`-spaces below `L` is the same as agreement of
the table restricted to the window `L` with the local linear function `F L`.
Both labels are transported pointwise through the canonical window
equivalence. -/
theorem avg_fixedSpaceConsistent (F : DKKMS.Assignment ell V)
    (A : DKKMS.Assignment t V) (L : GrVertex ell V) :
    Probability.avg (fun K : GrVertex t L =>
        if DKKMS.windowRestrict A (L : Submodule F2 V) K =
            Grassmann.globalRes (F L) (K : Submodule F2 L) then (1 : ℝ) else 0) =
      Probability.avgOn (Grassmann.zoom t (⊥ : Submodule F2 V) (L : Submodule F2 V))
        (fun B => ellVsTConsistent F A B L) := by
  rw [← DKKMS.avg_eq_avgOn_of_equiv
    (DKKMS.windowGrEquivZoom (ell := t) (L : Submodule F2 V))
    (fun B => ellVsTConsistent F A B L)]
  apply Probability.avg_eq_of_const
  intro K
  have hKL :
      ((DKKMS.windowPush (L : Submodule F2 V) K).1 : Submodule F2 V) ≤
        (L : Submodule F2 V) :=
    (DKKMS.windowPush (L : Submodule F2 V) K).2.2
  have hiff :
      DKKMS.windowRestrict A (L : Submodule F2 V) K =
          Grassmann.globalRes (F L) (K : Submodule F2 L) ↔
        A (DKKMS.windowPush (L : Submodule F2 V) K).1 =
          Grassmann.resLE hKL (F L) := by
    constructor
    · intro h
      ext y
      obtain ⟨x, rfl⟩ :=
        (Submodule.equivSubtypeMap (L : Submodule F2 V)
          (K : Submodule F2 L)).surjective y
      exact LinearMap.congr_fun h x
    · intro h
      ext x
      have hx := LinearMap.congr_fun h
        (Submodule.equivSubtypeMap (L : Submodule F2 V)
          (K : Submodule F2 L) x)
      exact hx
  change (if DKKMS.windowRestrict A (L : Submodule F2 V) K =
      Grassmann.globalRes (F L) (K : Submodule F2 L) then (1 : ℝ) else 0) =
    ellVsTConsistent F A (DKKMS.windowPush (L : Submodule F2 V) K).1 L
  unfold ellVsTConsistent
  rw [dite_eq_left hKL]
  exact if_congr hiff rfl rfl

omit [Module.Finite F2 V] in
/-- **KMS Appendix B.1, fixed-space tuple bound.**  After choosing coordinates
on a fixed `ell`-space `L`, its conditional test value is bounded by the
complete tuple agreement average, with exactly the dependent-tuple loss from
Fact C.4. -/
theorem fixedSpaceConsistent_sub_dependent_le_tupleAgreement
    (ht : t ≤ ell) (F : DKKMS.Assignment ell V)
    (A : DKKMS.Assignment t V) (L : GrVertex ell V)
    (e : L ≃ₗ[F2] (Fin ell → F2)) :
    Probability.avgOn (Grassmann.zoom t (⊥ : Submodule F2 V) (L : Submodule F2 V))
          (fun B => ellVsTConsistent F A B L) -
        (2 : ℝ) ^ t / 2 ^ ell ≤
      Probability.avg (fun x : HVertex (Fin t) (Fin ell → F2) =>
        if tupleLabel
              (assignmentCongr e
                (DKKMS.windowRestrict A (L : Submodule F2 V))) x =
            (fun i => (F L).comp e.symm.toLinearMap (x i)) then
          (1 : ℝ)
        else 0) := by
  have htuple := grassmannAgreement_sub_dependent_le_tupleAgreement ht
    (assignmentCongr e (DKKMS.windowRestrict A (L : Submodule F2 V)))
    ((F L).comp e.symm.toLinearMap)
  rw [avg_assignmentCongr_eq_globalRes e
    (DKKMS.windowRestrict A (L : Submodule F2 V)) (F L)] at htuple
  rw [avg_fixedSpaceConsistent F A L] at htuple
  exact htuple

omit [Module.Finite F2 V] in
/-- **KMS Appendix B.1, fixed-space Gowers lower bound.**  If the conditional
test value on `L` exceeds the dependent-tuple error, its excess to the fourth
power is bounded by the Gowers value of the transported tuple encoding. -/
theorem fixedSpaceGap_pow_four_le_gowersValue
    (ht : t ≤ ell) (F : DKKMS.Assignment ell V)
    (A : DKKMS.Assignment t V) (L : GrVertex ell V)
    (e : L ≃ₗ[F2] (Fin ell → F2))
    (hgap : (2 : ℝ) ^ t / 2 ^ ell ≤
      Probability.avgOn (Grassmann.zoom t (⊥ : Submodule F2 V) (L : Submodule F2 V))
        (fun B => ellVsTConsistent F A B L)) :
    (Probability.avgOn (Grassmann.zoom t (⊥ : Submodule F2 V) (L : Submodule F2 V))
          (fun B => ellVsTConsistent F A B L) -
        (2 : ℝ) ^ t / 2 ^ ell) ^ 4 ≤
      gowersValue
        (tupleSign
          (assignmentCongr e
            (DKKMS.windowRestrict A (L : Submodule F2 V)))) := by
  let Acoord := assignmentCongr e
    (DKKMS.windowRestrict A (L : Submodule F2 V))
  let gcoord := (F L).comp e.symm.toLinearMap
  have htuple := fixedSpaceConsistent_sub_dependent_le_tupleAgreement
    ht F A L e
  have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hgap) htuple 4
  exact hpow.trans (tupleAgreement_pow_four_le_gowersValue Acoord gcoord)

open Grassmann Boolean
open Classical in
/-- Value of the KMS `ell`-space versus `t`-space agreement test. -/
def ellVsTValue (F : DKKMS.Assignment ell V) (A : DKKMS.Assignment t V) : ℝ :=
  Probability.avg fun B : GrVertex t V =>
    Probability.avgOn (Grassmann.zoom ell (B : Submodule F2 V) ⊤) fun L =>
      ellVsTConsistent F A B L

open Boolean Grassmann
open Classical in
/-- Indicator that an `ell`-space label and a global function agree after
restriction to a sampled `t`-subspace. -/
def restrictionConsistent (F : DKKMS.Assignment ell V) (g : V →ₗ[F2] F2)
    (B : GrVertex t V) (L : GrVertex ell V) : ℝ :=
  if h : (B : Submodule F2 V) ≤ (L : Submodule F2 V) then
    if Grassmann.resLE h (F L) = Grassmann.globalRes g (B : Submodule F2 V) then (1 : ℝ) else 0
  else 0

open Boolean Grassmann
open Classical in
/-- Flag-average agreement between the `ell`-table and a global function,
measured only on the sampled `t`-space. -/
def restrictionValue (F : DKKMS.Assignment ell V) (g : V →ₗ[F2] F2) : ℝ :=
  Probability.avg fun B : GrVertex t V =>
    Probability.avgOn (Grassmann.zoom ell (B : Submodule F2 V) ⊤) fun L =>
      restrictionConsistent F g B L

open Boolean Grassmann
open Classical in
/-- **KMS Appendix B.2, flag reindexing.**  Sampling a uniform
`t`-space and then a uniform containing `ell`-space gives the same uniform
flag distribution as sampling the `ell`-space first and then a uniform
`t`-subspace of it, for an integrand depending on both spaces. -/
theorem avg_flag_swap (ht : t ≤ ell) (hell : ell ≤ Module.finrank F2 V)
    (f : GrVertex t V → GrVertex ell V → ℝ) :
    Probability.avg (fun B : GrVertex t V =>
        Probability.avgOn (Grassmann.zoom ell (B : Submodule F2 V) ⊤) (f B))
      =
    Probability.avg (fun L : GrVertex ell V =>
        Probability.avgOn (Grassmann.zoom t (⊥ : Submodule F2 V) (L : Submodule F2 V))
          (fun B => f B L)) := by
  let A := Fintype.card (GrVertex t V)
  let C := Fintype.card (GrVertex ell V)
  let P := Grassmann.grCard (Module.finrank F2 V - t) (ell - t)
  let D := Grassmann.grCard ell t
  have hP : ∀ B : GrVertex t V,
      (Grassmann.zoom ell (B : Submodule F2 V) ⊤).card = P := by
    intro B
    simpa [P] using Grassmann.card_zoom_eq_grCard
      (Q := (B : Submodule F2 V)) (W := (⊤ : Submodule F2 V)) le_top B.2 ht
  have hD : ∀ L : GrVertex ell V,
      (Grassmann.zoom t (⊥ : Submodule F2 V) (L : Submodule F2 V)).card = D := by
    intro L
    simpa [D, L.2] using Grassmann.card_zoom_eq_grCard
      (ell := t) (q := 0) (Q := (⊥ : Submodule F2 V))
      (W := (L : Submodule F2 V)) bot_le (by simp) (Nat.zero_le t)
  have hPpos : 0 < P := by
    let B₀ : GrVertex t V := Classical.choice
      (Grassmann.grVertex_nonempty (ell := t) (le_trans ht hell))
    rw [← hP B₀]
    exact Finset.card_pos.2
      (Grassmann.zoom_nonempty le_top (by rw [B₀.2]; exact ht) (by simp; exact hell))
  have hDpos : 0 < D := by
    let L₀ : GrVertex ell V := Classical.choice
      (Grassmann.grVertex_nonempty (ell := ell) hell)
    rw [← hD L₀]
    exact Finset.card_pos.2
      (Grassmann.zoom_nonempty bot_le (by simp) (by rw [L₀.2]; exact ht))
  have hzoomT :
      Grassmann.zoom t (⊥ : Submodule F2 V) (⊤ : Submodule F2 V) = Finset.univ :=
    Finset.eq_univ_of_forall fun B => Grassmann.mem_zoom.2 ⟨bot_le, le_top⟩
  have hzoomE :
      Grassmann.zoom ell (⊥ : Submodule F2 V) (⊤ : Submodule F2 V) = Finset.univ :=
    Finset.eq_univ_of_forall fun L => Grassmann.mem_zoom.2 ⟨bot_le, le_top⟩
  have hnorm : (A : ℝ) * P = D * C := by
    have h := DKKMS.sum_zoom_flag (V := V) (⊤ : Submodule F2 V) t ell
      (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    rw [hzoomT, hzoomE,
      Finset.sum_congr rfl (fun B _ => by rw [hP B]),
      Finset.sum_const, nsmul_eq_mul] at h
    simpa [A, C, D] using h
  have hnum :
      ∑ B : GrVertex t V, ∑ L ∈ Grassmann.zoom ell (B : Submodule F2 V) ⊤, f B L
        = ∑ L : GrVertex ell V,
            ∑ B ∈ Grassmann.zoom t (⊥ : Submodule F2 V) (L : Submodule F2 V), f B L := by
    have hswap : ∀ (B : GrVertex t V) (L : GrVertex ell V),
        (B ∈ (Finset.univ : Finset (GrVertex t V)) ∧
            L ∈ Grassmann.zoom ell (B : Submodule F2 V) ⊤) ↔
          (B ∈ Grassmann.zoom t (⊥ : Submodule F2 V) (L : Submodule F2 V) ∧
            L ∈ (Finset.univ : Finset (GrVertex ell V))) := by
      intro B L
      simp only [Finset.mem_univ, and_true, true_and, Grassmann.mem_zoom, bot_le, le_top]
    exact Finset.sum_comm' hswap
  have hleft : ∀ B : GrVertex t V,
      Probability.avgOn (Grassmann.zoom ell (B : Submodule F2 V) ⊤) (f B)
        = (∑ L ∈ Grassmann.zoom ell (B : Submodule F2 V) ⊤, f B L) / P := by
    intro B
    unfold Probability.avgOn
    rw [dite_eq_right (by rw [hP B]; omega), hP B]
  have hright : ∀ L : GrVertex ell V,
      Probability.avgOn (Grassmann.zoom t (⊥ : Submodule F2 V) (L : Submodule F2 V))
          (fun B => f B L)
        = (∑ B ∈ Grassmann.zoom t (⊥ : Submodule F2 V) (L : Submodule F2 V), f B L) / D := by
    intro L
    unfold Probability.avgOn
    rw [dite_eq_right (by rw [hD L]; omega), hD L]
  unfold Probability.avg
  rw [Finset.sum_congr rfl (fun B _ => hleft B),
    Finset.sum_congr rfl (fun L _ => hright L),
    ← Finset.sum_div, ← Finset.sum_div, hnum,
    show Fintype.card (GrVertex t V) = A from rfl,
    show Fintype.card (GrVertex ell V) = C from rfl,
    div_div, div_div]
  congr 1
  nlinarith [hnorm]

/-- **KMS Appendix B.1, local fourth-power aggregation.**  If the complete
flag test has excess `ε` and the dependent-tuple loss is no larger than the
Fourier baseline, then the fourth power of `ε` is bounded by the average
local Gowers value.  The nonnegative part is needed because an individual
`ell`-space can have conditional test value below the tuple-dependence loss. -/
theorem excess_pow_four_le_avg_fixedSpaceGowers
    (ht : t ≤ ell) (hell : ell ≤ Module.finrank F2 V)
    (F : DKKMS.Assignment ell V) (A : DKKMS.Assignment t V)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hdep : (2 : ℝ) ^ t / 2 ^ ell ≤ 1 / 2 ^ t)
    (hvalue : 1 / 2 ^ t + ε ≤ ellVsTValue F A) :
    ε ^ 4 ≤
      Probability.avg (fun L : GrVertex ell V =>
        tupleGowersValue
          (DKKMS.windowRestrict A (L : Submodule F2 V))) := by
  let d : ℝ := (2 : ℝ) ^ t / 2 ^ ell
  let localValue : GrVertex ell V → ℝ := fun L =>
    Probability.avgOn (Grassmann.zoom t (⊥ : Submodule F2 V) (L : Submodule F2 V))
      (fun B => ellVsTConsistent F A B L)
  let gap : GrVertex ell V → ℝ := fun L => max (localValue L - d) 0
  let localGowers : GrVertex ell V → ℝ := fun L =>
    tupleGowersValue (DKKMS.windowRestrict A (L : Submodule F2 V))
  let _ : Nonempty (GrVertex ell V) := Grassmann.grVertex_nonempty hell
  have hflag : ellVsTValue F A = Probability.avg localValue := by
    unfold ellVsTValue
    exact avg_flag_swap ht hell (fun B L => ellVsTConsistent F A B L)
  have havgGap : ε ≤ Probability.avg gap := by
    calc
      ε ≤ ellVsTValue F A - d := by
        dsimp [d]
        linarith
      _ = Probability.avg (fun L => localValue L - d) := by
        rw [hflag, Probability.avg_sub, Probability.avg_const]
      _ ≤ Probability.avg gap := by
        apply Probability.avg_le_avg
        intro L
        exact le_max_left _ _
  have hsq := Probability.sq_avg_le_avg_sq_finite gap
  have hsqSq := Probability.sq_avg_le_avg_sq_finite (fun L => gap L ^ 2)
  have hfourth : Probability.avg gap ^ 4 ≤ Probability.avg (fun L => gap L ^ 4) := by
    have hsquare : (Probability.avg gap ^ 2) ^ 2 ≤
        Probability.avg (fun L => gap L ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg (Probability.avg gap)) hsq 2
    calc
      Probability.avg gap ^ 4 = (Probability.avg gap ^ 2) ^ 2 := by ring
      _ ≤ Probability.avg (fun L => gap L ^ 2) ^ 2 := hsquare
      _ ≤ Probability.avg (fun L => (gap L ^ 2) ^ 2) := hsqSq
      _ = Probability.avg (fun L => gap L ^ 4) := by
        apply Probability.avg_eq_of_const
        intro L
        ring
  have hpoint : ∀ L, gap L ^ 4 ≤ localGowers L := by
    intro L
    by_cases hL : d ≤ localValue L
    · have hgap : gap L = localValue L - d := by
        simp [gap, max_eq_left (sub_nonneg.mpr hL)]
      rw [hgap]
      let eL : L ≃ₗ[F2] (Fin ell → F2) :=
        LinearEquiv.ofFinrankEq L (Fin ell → F2) (by
          rw [L.2, Module.finrank_fin_fun])
      have hlocal := fixedSpaceGap_pow_four_le_gowersValue
        ht F A L eL (by simpa [d, localValue] using hL)
      rw [gowersValue_tupleSign_assignmentCongr] at hlocal
      simpa [d, localValue, localGowers] using hlocal
    · have hgap : gap L = 0 := by
        simp [gap, max_eq_right (by linarith : localValue L - d ≤ 0)]
      rw [hgap]
      norm_num
      exact tupleGowersValue_nonneg _
  exact (pow_le_pow_left₀ hε havgGap 4).trans
    (hfourth.trans (Probability.avg_le_avg hpoint))

open Grassmann Boolean
open Classical in
/-- **KMS Appendix B.2, the hyperplane loss.**  Two distinct linear functions
on an `ell`-space agree after restriction to at most a `2⁻ᵗ` fraction of its
`t`-subspaces.

Their difference is a nonzero functional, so its kernel has codimension one;
restriction agreement is exactly containment in that kernel. -/
theorem avg_restriction_eq_le_inv_pow (L : GrVertex ell V)
    (f g : Grassmann.LocalFun (L : Submodule F2 V)) (hfg : f ≠ g) :
    Probability.avg (fun B : GrVertex t L =>
      if Grassmann.globalRes f (B : Submodule F2 L) =
          Grassmann.globalRes g (B : Submodule F2 L) then (1 : ℝ) else 0)
      ≤ 1 / 2 ^ t := by
  let d : L →ₗ[F2] F2 := f - g
  have hd : d ≠ 0 := sub_ne_zero.mpr hfg
  have hker : Module.finrank F2 (LinearMap.ker d) + 1 = Module.finrank F2 L :=
    Module.Dual.finrank_ker_add_one_of_ne_zero hd
  have hpoint : ∀ B : GrVertex t L,
      (Grassmann.globalRes f (B : Submodule F2 L) =
          Grassmann.globalRes g (B : Submodule F2 L)) ↔
        (B : Submodule F2 L) ≤ LinearMap.ker d := by
    intro B
    constructor
    · intro h x hx
      rw [LinearMap.mem_ker]
      apply sub_eq_zero.mpr
      have hfun := LinearMap.congr_fun h ⟨x, hx⟩
      simpa [Grassmann.globalRes_apply] using hfun
    · intro h
      ext x
      have hx := h x.2
      rw [LinearMap.mem_ker] at hx
      exact sub_eq_zero.mp hx
  calc
    Probability.avg (fun B : GrVertex t L =>
        if Grassmann.globalRes f (B : Submodule F2 L) =
            Grassmann.globalRes g (B : Submodule F2 L) then (1 : ℝ) else 0)
      = Probability.avg (fun B : GrVertex t L =>
          if (B : Submodule F2 L) ≤ LinearMap.ker d then (1 : ℝ) else 0) :=
        Probability.avg_eq_of_const fun B => if_congr (hpoint B) rfl rfl
    _ ≤ 1 / 2 ^ t := by
      simpa using Grassmann.avg_below_le (ell := t) (c := 1)
        (W := LinearMap.ker d) (n := Module.finrank F2 L) rfl hker

open Boolean Grassmann
open Classical in
/-- **KMS Appendix B.2, agreement transfer across a flag.**  Agreement of an
`ell`-space label with a global function on a random `t`-subspace is bounded
by their full `ell`-space agreement plus the `2⁻ᵗ` hyperplane loss. -/
theorem restrictionValue_le_globalAgreement_add (ht : t ≤ ell)
    (hell : ell ≤ Module.finrank F2 V) (F : DKKMS.Assignment ell V)
    (g : V →ₗ[F2] F2) :
    restrictionValue (t := t) F g ≤ DKKMS.globalAgreement F g + 1 / 2 ^ t := by
  have hinner : ∀ L : GrVertex ell V,
      Probability.avgOn (Grassmann.zoom t (⊥ : Submodule F2 V) (L : Submodule F2 V))
          (fun B => restrictionConsistent F g B L)
        ≤ (if F L = Grassmann.globalRes g (L : Submodule F2 V) then (1 : ℝ) else 0) +
          1 / 2 ^ t := by
    intro L
    by_cases hFL : F L = Grassmann.globalRes g (L : Submodule F2 V)
    · have hzoom :
          (Grassmann.zoom t (⊥ : Submodule F2 V) (L : Submodule F2 V)).Nonempty :=
        Grassmann.zoom_nonempty bot_le (by simp) (by rw [L.2]; exact ht)
      have hconst : ∀ B ∈ Grassmann.zoom t (⊥ : Submodule F2 V) (L : Submodule F2 V),
          restrictionConsistent F g B L = 1 := by
        intro B hB
        have hBL := (Grassmann.mem_zoom.1 hB).2
        simp [restrictionConsistent, hBL, hFL, Grassmann.resLE_globalRes]
      rw [DKKMS.avgOn_congr _ hconst, DKKMS.avgOn_const hzoom, ite_eq_left hFL]
      have he : (0 : ℝ) ≤ 1 / 2 ^ t := by positivity
      linarith
    · rw [ite_eq_right hFL, zero_add]
      let e := DKKMS.windowGrEquivZoom (ell := t) (L : Submodule F2 V)
      have heq : ∀ K : GrVertex t L,
          restrictionConsistent F g (e K).1 L =
            (if Grassmann.globalRes (F L) (K : Submodule F2 L) =
                Grassmann.globalRes (Grassmann.globalRes g (L : Submodule F2 V))
                  (K : Submodule F2 L) then (1 : ℝ) else 0) := by
        intro K
        have hKL : ((e K).1 : Submodule F2 V) ≤ (L : Submodule F2 V) :=
          (Grassmann.mem_zoom.1 (e K).2).2
        have hiff :
            Grassmann.resLE hKL (F L) = Grassmann.globalRes g ((e K).1 : Submodule F2 V) ↔
              Grassmann.globalRes (F L) (K : Submodule F2 L) =
                Grassmann.globalRes (Grassmann.globalRes g (L : Submodule F2 V))
                  (K : Submodule F2 L) := by
          let p := (Submodule.equivSubtypeMap (L : Submodule F2 V)
            (K : Submodule F2 L)).toLinearMap
          have hpF : (Grassmann.resLE hKL (F L)).comp p =
              Grassmann.globalRes (F L) (K : Submodule F2 L) := by
            ext x
            rfl
          have hpg : (Grassmann.globalRes g ((e K).1 : Submodule F2 V)).comp p =
              Grassmann.globalRes (Grassmann.globalRes g (L : Submodule F2 V))
                (K : Submodule F2 L) := by
            ext x
            rfl
          constructor
          · intro h
            rw [← hpF, ← hpg, h]
          · intro h
            ext y
            obtain ⟨x, rfl⟩ := (Submodule.equivSubtypeMap (L : Submodule F2 V)
              (K : Submodule F2 L)).surjective y
            have hc : (Grassmann.resLE hKL (F L)).comp p =
                (Grassmann.globalRes g ((e K).1 : Submodule F2 V)).comp p := by
              rw [hpF, hpg]
              exact h
            exact LinearMap.congr_fun hc x
        simp only [restrictionConsistent, hKL, dite_eq_left]
        exact if_congr hiff rfl rfl
      rw [← DKKMS.avg_eq_avgOn_of_equiv e (fun B => restrictionConsistent F g B L)]
      calc
        Probability.avg (fun K : GrVertex t L => restrictionConsistent F g (e K).1 L)
            = Probability.avg (fun K : GrVertex t L =>
                if Grassmann.globalRes (F L) (K : Submodule F2 L) =
                    Grassmann.globalRes (Grassmann.globalRes g (L : Submodule F2 V))
                      (K : Submodule F2 L) then (1 : ℝ) else 0) :=
              Probability.avg_eq_of_const heq
        _ ≤ 1 / 2 ^ t := avg_restriction_eq_le_inv_pow L (F L)
          (Grassmann.globalRes g (L : Submodule F2 V)) hFL
  rw [restrictionValue, avg_flag_swap ht hell]
  unfold DKKMS.globalAgreement Probability.avg
  have hcard : (0 : ℝ) < Fintype.card (GrVertex ell V) := by
    exact_mod_cast Fintype.card_pos_iff.mpr
      (Grassmann.grVertex_nonempty (ell := ell) hell)
  apply div_le_iff₀ hcard |>.2
  have hsum := Finset.sum_le_sum fun L (_ : L ∈ (Finset.univ : Finset (GrVertex ell V))) =>
    hinner L
  calc
    ∑ L : GrVertex ell V,
        Probability.avgOn (Grassmann.zoom t (⊥ : Submodule F2 V) (L : Submodule F2 V))
          (fun B => restrictionConsistent F g B L)
      ≤ ∑ L : GrVertex ell V,
          ((if F L = Grassmann.globalRes g (L : Submodule F2 V) then (1 : ℝ) else 0) +
            1 / 2 ^ t) := hsum
    _ = ((∑ L : GrVertex ell V,
          if F L = Grassmann.globalRes g (L : Submodule F2 V) then (1 : ℝ) else 0) /
            Fintype.card (GrVertex ell V) + 1 / 2 ^ t) *
          Fintype.card (GrVertex ell V) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.card_univ]
      field_simp

/-! ## KMS Appendix B, step (1) of the proof of Theorem B.1: local/global Gowers comparison

The ambient distribution `D` (three ordered `t`-tuples in `V`) and the local
distribution `D'` (pick a uniform `ell`-space `L`, then three ordered `t`-tuples inside `L`)
coincide once both are conditioned on joint linear independence of the `3t` sampled
vectors; restoring the two discarded dependent masses costs at most
`2 · 2^(3t)/2^ell`, which is dominated by the paper's `3 · 2^(3t-ell)`.
-/

/-- Finite averages do not depend on the chosen `Fintype` instance.  It relates an
ambient `Fintype` instance to the `Fintype.ofFinite` instance inside `tupleGowersValue`. -/
theorem avg_fintype_congr {α : Type*} (i j : Fintype α) (f : α → ℝ) :
    @Probability.avg α i f = @Probability.avg α j f := by
  rw [Subsingleton.elim i j]

/-- **KMS Fact C.4, ambient form.**  The dependent-tuple density of an
arbitrary finite `F2`-space depends only on its dimension. -/
theorem dependentTupleCard_div_eq {W : Type u} [AddCommGroup W] [Module F2 W]
    [Fintype W] [Module.Finite F2 W] (k : ℕ) :
    (Fintype.card {w : HVertex (Fin k) W // ¬ IndepTuple w} : ℝ) /
        Fintype.card (HVertex (Fin k) W) =
      dependentTupleDensity k (Module.finrank F2 W) := by
  let e : W ≃ₗ[F2] (Fin (Module.finrank F2 W) → F2) :=
    LinearEquiv.ofFinrankEq W (Fin (Module.finrank F2 W) → F2)
      (by rw [Module.finrank_fin_fun])
  let E : HVertex (Fin k) W ≃ HVertex (Fin k) (Fin (Module.finrank F2 W) → F2) :=
    Equiv.piCongrRight fun _ => e.toEquiv
  have hE : ∀ w : HVertex (Fin k) W, IndepTuple w ↔ IndepTuple (E w) := by
    intro w
    exact ⟨fun hw => hw.map' e.toLinearMap (LinearEquiv.ker e),
      fun hw => LinearIndependent.of_comp e.toLinearMap hw⟩
  have hnum : Fintype.card {w : HVertex (Fin k) W // ¬ IndepTuple w} =
      Fintype.card {v : HVertex (Fin k) (Fin (Module.finrank F2 W) → F2) //
        ¬ IndepTuple v} :=
    Fintype.card_congr (Equiv.subtypeEquiv E (fun w => not_congr (hE w)))
  have hden : Fintype.card (HVertex (Fin k) W) =
      Fintype.card (HVertex (Fin k) (Fin (Module.finrank F2 W) → F2)) :=
    Fintype.card_congr E
  rw [hnum, hden]
  unfold dependentTupleDensity
  rw [Fintype.card_eq_nat_card]
  congr 1
  simp [HVertex, ← pow_mul]

/-- An independent `k`-tuple exists in any `F2`-space of dimension at least
`k`. -/
theorem nonempty_indepTuple {W : Type u} [AddCommGroup W] [Module F2 W]
    [Fintype W] [Module.Finite F2 W] {k : ℕ} (hk : k ≤ Module.finrank F2 W) :
    Nonempty {w : HVertex (Fin k) W // IndepTuple w} := by
  let e : W ≃ₗ[F2] (Fin (Module.finrank F2 W) → F2) :=
    LinearEquiv.ofFinrankEq W (Fin (Module.finrank F2 W) → F2)
      (by rw [Module.finrank_fin_fun])
  refine ⟨⟨fun i => e.symm (Pi.basisFun F2 (Fin (Module.finrank F2 W))
    (Fin.castLE hk i)), ?_⟩⟩
  exact (((Pi.basisFun F2 (Fin (Module.finrank F2 W))).linearIndependent.comp
    (Fin.castLE hk) (Fin.castLE_injective hk)).map' e.symm.toLinearMap
      (LinearEquiv.ker e.symm))

/-- The concatenated-tuple Gowers indicator is nonnegative. -/
theorem combinedTupleGowersIndicator_nonneg {W : Type u} [AddCommGroup W]
    [Module F2 W] {t : ℕ} (A : DKKMS.Assignment t W)
    (w : HVertex (Fin (t + (t + t))) W) :
    0 ≤ combinedTupleGowersIndicator A w := by
  simp only [combinedTupleGowersIndicator]
  split <;> norm_num

/-- The concatenated-tuple Gowers indicator is at most one. -/
theorem combinedTupleGowersIndicator_le_one {W : Type u} [AddCommGroup W]
    [Module F2 W] {t : ℕ} (A : DKKMS.Assignment t W)
    (w : HVertex (Fin (t + (t + t))) W) :
    combinedTupleGowersIndicator A w ≤ 1 := by
  simp only [combinedTupleGowersIndicator]
  split <;> norm_num

/-- **KMS Appendix B.1, per-space conditioning loss.**  Conditioning the
`3t`-vector Gowers event on joint linear independence moves its value
by at most the dependent-tuple density of the ambient space. -/
theorem abs_tupleGowersValue_sub_avg_independent_le
    {W : Type u} [AddCommGroup W] [Module F2 W] [Fintype W] [Module.Finite F2 W]
    {t : ℕ} (hk : t + (t + t) ≤ Module.finrank F2 W)
    (A : DKKMS.Assignment t W) :
    |tupleGowersValue A -
        Probability.avg (fun w : {w : HVertex (Fin (t + (t + t))) W // IndepTuple w} =>
          combinedTupleGowersIndicator A w.1)| ≤
      (2 : ℝ) ^ (t + (t + t)) / 2 ^ Module.finrank F2 W := by
  have hcomplete : Probability.avg (fun w : HVertex (Fin (t + (t + t))) W =>
      combinedTupleGowersIndicator A w) = tupleGowersValue A := by
    rw [← avg_combinedTupleGowersIndicator_eq_tupleGowersValue A]
    exact avg_fintype_congr _ _ _
  have hcond := abs_avg_sub_avg_subtype_le_complDensity
    (fun w : HVertex (Fin (t + (t + t))) W => IndepTuple w)
    (nonempty_indepTuple hk)
    (fun w => combinedTupleGowersIndicator A w)
    (combinedTupleGowersIndicator_nonneg A)
    (combinedTupleGowersIndicator_le_one A)
  rw [hcomplete, dependentTupleCard_div_eq (W := W) (t + (t + t))] at hcond
  exact hcond.trans (dependentTupleDensity_le hk)

/-- **KMS Appendix B.1, local/global Gowers comparison.**
Conditioning both the local and the ambient `3t`-vector distributions on joint
linear independence identifies them exactly; restoring the two discarded
dependent masses costs at most `2 · 2^(3t)/2^ell`. -/
theorem avg_windowRestrict_tupleGowersValue_le
    (hjoint : t + (t + t) ≤ ell) (hell : ell ≤ Module.finrank F2 V)
    (A : DKKMS.Assignment t V) :
    Probability.avg (fun L : GrVertex ell V =>
        tupleGowersValue (DKKMS.windowRestrict A (L : Submodule F2 V))) ≤
      tupleGowersValue A + 2 * ((2 : ℝ) ^ (t + (t + t)) / 2 ^ ell) := by
  let : Fintype V := Fintype.ofFinite V
  let : Nonempty (GrVertex ell V) := Grassmann.grVertex_nonempty hell
  set c : ℝ := (2 : ℝ) ^ (t + (t + t)) / 2 ^ ell with hc
  set E : ℝ := Probability.avg (fun w : {w : HVertex (Fin (t + (t + t))) V // IndepTuple w} =>
    combinedTupleGowersIndicator A w.1) with hE
  have hpoint : ∀ L : GrVertex ell V,
      tupleGowersValue (DKKMS.windowRestrict A (L : Submodule F2 V)) ≤
        Probability.avg (fun w : {w : HVertex (Fin (t + (t + t))) ↥(L : Submodule F2 V) //
            IndepTuple w} =>
          combinedTupleGowersIndicator
            (DKKMS.windowRestrict A (L : Submodule F2 V)) w.1) + c := by
    intro L
    have h := abs_tupleGowersValue_sub_avg_independent_le
      (W := ↥(L : Submodule F2 V)) (t := t) (by rw [L.2]; exact hjoint)
      (DKKMS.windowRestrict A (L : Submodule F2 V))
    rw [L.2] at h
    have h2 := (abs_le.mp h).2
    rw [hc]
    linarith
  have hlocal : Probability.avg (fun L : GrVertex ell V =>
      tupleGowersValue (DKKMS.windowRestrict A (L : Submodule F2 V))) ≤ E + c := by
    calc
      Probability.avg (fun L : GrVertex ell V =>
          tupleGowersValue (DKKMS.windowRestrict A (L : Submodule F2 V)))
          ≤ Probability.avg (fun L : GrVertex ell V =>
              Probability.avg (fun w : {w : HVertex (Fin (t + (t + t))) ↥(L : Submodule F2 V) //
                  IndepTuple w} =>
                combinedTupleGowersIndicator
                  (DKKMS.windowRestrict A (L : Submodule F2 V)) w.1) + c) :=
            Probability.avg_le_avg hpoint
      _ = E + c := by
            rw [Probability.avg_add, Probability.avg_const, hE]
            exact congrArg (· + c) (avg_subspace_avg_independent_gowers_eq hjoint hell A)
  have hambient : E ≤ tupleGowersValue A + c := by
    have h := abs_tupleGowersValue_sub_avg_independent_le (W := V) (t := t)
      (le_trans hjoint hell) A
    have h2 := (abs_le.mp h).1
    have hmono : (2 : ℝ) ^ (t + (t + t)) / 2 ^ Module.finrank F2 V ≤ c := by
      rw [hc]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by norm_num) hell)
    rw [← hE] at h2
    linarith
  linarith

/-- **KMS Appendix B.1, the paper's displayed comparison.**
Averaging the local Gowers value over `ell`-spaces exceeds the global Gowers
value by at most the paper's `3 · 2^(3t-ell)` statistical distance. -/
theorem avg_windowRestrict_tupleGowersValue_le_paper
    (hjoint : 3 * t ≤ ell) (hell : ell ≤ Module.finrank F2 V)
    (A : DKKMS.Assignment t V) :
    Probability.avg (fun L : GrVertex ell V =>
        tupleGowersValue (DKKMS.windowRestrict A (L : Submodule F2 V))) ≤
      tupleGowersValue A + 3 * (2 : ℝ) ^ (3 * t) / 2 ^ ell := by
  have h := avg_windowRestrict_tupleGowersValue_le (V := V) (t := t)
    (by omega) hell A
  rw [show t + (t + t) = 3 * t by ring] at h
  rw [mul_div_assoc]
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (3 * t) / 2 ^ ell := by positivity
  linarith


/-! ### Elementary bounds on uniform averages

Bounds on averages of `[0,1]`-valued functions, used to show that the two-table test value is at
most `1`. -/

/-- A uniform average of a `≤ 1`-valued function is at most `1`.  The empty
type is covered because `Probability.avg` is then `0`. -/
theorem avg_le_one_of_le_one {α : Type*} [Fintype α] {f : α → ℝ}
    (hf : ∀ x, f x ≤ 1) : Probability.avg f ≤ 1 := by
  classical
  unfold Probability.avg
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h | h
  · have huniv : (Finset.univ : Finset α) = ∅ :=
      Finset.card_eq_zero.mp (by rwa [Finset.card_univ])
    rw [huniv]
    simp
  · have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast h
    rw [div_le_one hc]
    calc ∑ x : α, f x ≤ ∑ _x : α, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => hf x
      _ = (Fintype.card α : ℝ) := by simp [Finset.card_univ]

/-- A uniform average over a `Finset` of a `≤ 1`-valued function is at most
`1`.  The empty `Finset` is covered because `Probability.avgOn` is then `0`. -/
theorem avgOn_le_one_of_le_one {α : Type*} [DecidableEq α] (s : Finset α)
    {f : α → ℝ} (hf : ∀ x ∈ s, f x ≤ 1) : Probability.avgOn s f ≤ 1 := by
  classical
  unfold Probability.avgOn
  by_cases hc : s.card = 0
  · rw [dite_eq_left hc]; norm_num
  · rw [dite_eq_right hc]
    have hpos : (0 : ℝ) < (s.card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hc
    rw [div_le_one hpos]
    calc s.sum f ≤ ∑ _x ∈ s, (1 : ℝ) := Finset.sum_le_sum hf
      _ = (s.card : ℝ) := by simp

/-- Monotonicity of `Probability.avgOn`. -/
theorem avgOn_le_avgOn {α : Type*} [DecidableEq α] (s : Finset α) {f g : α → ℝ}
    (h : ∀ x ∈ s, f x ≤ g x) : Probability.avgOn s f ≤ Probability.avgOn s g := by
  classical
  unfold Probability.avgOn
  by_cases hc : s.card = 0
  · rw [dite_eq_left hc, dite_eq_left hc]
  · rw [dite_eq_right hc, dite_eq_right hc]
    have hpos : (0 : ℝ) < (s.card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hc
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum h) hpos.le

omit [Finite V] [Module.Finite F2 V] in
/-- The acceptance indicator of the two-table test is nonnegative. -/
theorem ellVsTConsistent_nonneg (F : DKKMS.Assignment ell V)
    (A : DKKMS.Assignment t V) (B : GrVertex t V) (L : GrVertex ell V) :
    0 ≤ ellVsTConsistent F A B L := by
  unfold ellVsTConsistent
  split_ifs <;> norm_num

omit [Finite V] [Module.Finite F2 V] in
/-- The acceptance indicator of the two-table test is at most one. -/
theorem ellVsTConsistent_le_one (F : DKKMS.Assignment ell V)
    (A : DKKMS.Assignment t V) (B : GrVertex t V) (L : GrVertex ell V) :
    ellVsTConsistent F A B L ≤ 1 := by
  unfold ellVsTConsistent
  split_ifs <;> norm_num

omit [Module.Finite F2 V] in
/-- The two-table test value is a probability, hence at most `1`. -/
theorem ellVsTValue_le_one (F : DKKMS.Assignment ell V)
    (A : DKKMS.Assignment t V) : ellVsTValue F A ≤ 1 := by
  unfold ellVsTValue
  refine avg_le_one_of_le_one ?_
  intro B
  exact avgOn_le_one_of_le_one _ fun L _ => ellVsTConsistent_le_one F A B L

/-! ## KMS Appendix B, step (2) of the proof of Theorem B.1: a global function for the `t`-table

The fourth-power local aggregation, the local/global comparison of step (1), and the Fourier
coefficient inspection combine, in the ambient dimension `Module.finrank F2 V`, into one global
linear function agreeing with the `t`-table. -/

/-- **KMS Appendix B.1, global small-space extraction.**
Let `0 < t`, `3t ≤ ell ≤ dim V`, `2^t/2^ell ≤ 2^(-t)` and `0 ≤ eps`.
If the test value is at least `2^(-t) + eps`, there is a single global linear
function `g` with `g|_B = A[B]` for at least a
`√(eps⁴ - 2·2^(3t)/2^ell - 2^(-t)) - 2·2^t/2^(dim V) - 4/2^t` fraction of the `t`-spaces `B`.
The incoming excess enters the Fourier step as `eps ^ 4`, so the extraction keeps the
square root, as the paper does when it passes from
`f̂_T(S) ^ 2 ≥ eps ^ 4 / 32` to `|f̂_T(S)| ≥ eps ^ 2 / 6`. -/
theorem exists_global_smallSpace_agreement
    (ht0 : 0 < t) (hjoint : t + (t + t) ≤ ell)
    (hell : ell ≤ Module.finrank F2 V)
    (hdep : (2 : ℝ) ^ t / 2 ^ ell ≤ 1 / 2 ^ t)
    (F : DKKMS.Assignment ell V) (A : DKKMS.Assignment t V)
    {eps : ℝ} (heps : 0 ≤ eps)
    (hvalue : 1 / 2 ^ t + eps ≤ ellVsTValue F A) :
    ∃ g : V →ₗ[F2] F2,
      Real.sqrt (eps ^ 4 - 2 * ((2 : ℝ) ^ (t + (t + t)) / 2 ^ ell) - 1 / 2 ^ t)
          - 2 * ((2 : ℝ) ^ t / 2 ^ Module.finrank F2 V) - 4 / (2 : ℝ) ^ t ≤
        Probability.avg (fun B : GrVertex t V =>
          if A B = Grassmann.globalRes g (B : Submodule F2 V) then (1 : ℝ) else 0) := by
  have ht_le_ell : t ≤ ell := by omega
  have hstep0 :=
    excess_pow_four_le_avg_fixedSpaceGowers ht_le_ell hell F A heps hdep hvalue
  have hstep1 := avg_windowRestrict_tupleGowersValue_le hjoint hell A
  have hG : eps ^ 4 - 2 * ((2 : ℝ) ^ (t + (t + t)) / 2 ^ ell) ≤
      tupleGowersValue A := by linarith
  set N : ℕ := Module.finrank F2 V with hN
  let e : V ≃ₗ[F2] (Fin N → F2) :=
    LinearEquiv.ofFinrankEq V (Fin N → F2) (by rw [Module.finrank_fin_fun])
  have hlarge : 1 / 2 ^ t +
      (eps ^ 4 - 2 * ((2 : ℝ) ^ (t + (t + t)) / 2 ^ ell) - 1 / 2 ^ t) ≤
      gowersValue (tupleSign (assignmentCongr e A)) := by
    rw [gowersValue_tupleSign_assignmentCongr]
    linarith
  obtain ⟨gc, hgc⟩ := exists_global_of_baseline_add_le_gowersValue_sqrt
    (t := t) (ell := N) ht0 (le_trans ht_le_ell hell) (assignmentCongr e A) hlarge
  refine ⟨gc.comp e.toLinearMap, ?_⟩
  have hcomp : (gc.comp e.toLinearMap).comp e.symm.toLinearMap = gc := by
    ext x; simp [e]
  have htrans := avg_assignmentCongr_eq_globalRes e A (gc.comp e.toLinearMap)
  rw [hcomp] at htrans
  rw [← htrans]
  exact hgc

/-! ## KMS Appendix B.2, step (3) of the proof of Theorem B.1: the set `B*` -/

open Boolean Grassmann
open Classical in
/-- `Pr_{L ⊇ B}[F[L]|_B = A[B]]`, the conditional consistency of a
`t`-space `B` in the two-table test. -/
def localConsistency (F : DKKMS.Assignment ell V) (A : DKKMS.Assignment t V)
    (B : GrVertex t V) : ℝ :=
  Probability.avgOn (Grassmann.zoom ell (B : Submodule F2 V) ⊤)
    (fun L => ellVsTConsistent F A B L)

omit [Module.Finite F2 V] in
/-- The two-table test value is the uniform average of the conditional
consistency over `t`-spaces. -/
theorem ellVsTValue_eq_avg_localConsistency (F : DKKMS.Assignment ell V)
    (A : DKKMS.Assignment t V) :
    ellVsTValue F A = Probability.avg (fun B : GrVertex t V => localConsistency F A B) :=
  rfl

omit [Module.Finite F2 V] in
/-- Conditional consistency is a probability, hence nonnegative. -/
theorem localConsistency_nonneg (F : DKKMS.Assignment ell V)
    (A : DKKMS.Assignment t V) (B : GrVertex t V) :
    0 ≤ localConsistency F A B :=
  Probability.avgOn_nonneg_of_nonneg _ _ fun L _ => ellVsTConsistent_nonneg F A B L

open Boolean Grassmann
open Classical in
/-- **KMS Appendix B.2, the set `B*`.**  The `t`-spaces whose
conditional consistency with the `t`-table is at least the threshold `θ`. -/
def bstar (F : DKKMS.Assignment ell V) (A : DKKMS.Assignment t V) (θ : ℝ) :
    Finset (GrVertex t V) :=
  Finset.univ.filter fun B => θ ≤ localConsistency F A B

omit [Module.Finite F2 V] in
theorem mem_bstar {F : DKKMS.Assignment ell V} {A : DKKMS.Assignment t V}
    {θ : ℝ} {B : GrVertex t V} :
    B ∈ bstar F A θ ↔ θ ≤ localConsistency F A B := by
  simp [bstar]

/-- **KMS Appendix B.2, the `B*` averaging bound.**  For `θ ≥ 0`, the test value minus `θ`
is at most the average of `localConsistency F A B` restricted to `B ∈ B*`.  This is stronger
than the paper's density statement `|B*| ≥ θ · |Gr(V,t)|`, which is not needed. -/
theorem sub_le_avg_bstar_localConsistency (htV : t ≤ Module.finrank F2 V)
    (F : DKKMS.Assignment ell V) (A : DKKMS.Assignment t V) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    ellVsTValue F A - θ ≤
      Probability.avg (fun B : GrVertex t V =>
        if B ∈ bstar F A θ then localConsistency F A B else 0) := by
  have : Nonempty (GrVertex t V) := Grassmann.grVertex_nonempty htV
  have hpt : ∀ B : GrVertex t V, localConsistency F A B ≤
      (if B ∈ bstar F A θ then localConsistency F A B else 0) + θ := by
    intro B
    by_cases h : B ∈ bstar F A θ
    · rw [ite_eq_left h]; linarith
    · rw [ite_eq_right h]
      have hlt : localConsistency F A B < θ := by
        by_contra hcon
        exact h (mem_bstar.mpr (not_lt.mp hcon))
      linarith
  have hmono := Probability.avg_le_avg hpt
  rw [ellVsTValue_eq_avg_localConsistency]
  rw [Probability.avg_add, Probability.avg_const] at hmono
  linarith

omit [Finite V] [Module.Finite F2 V] in
/-- The acceptance indicator only reads the `t`-table at the sampled space. -/
theorem ellVsTConsistent_congr (F : DKKMS.Assignment ell V)
    (A A' : DKKMS.Assignment t V) (B : GrVertex t V) (h : A' B = A B)
    (L : GrVertex ell V) :
    ellVsTConsistent F A' B L = ellVsTConsistent F A B L := by
  unfold ellVsTConsistent
  rw [h]

omit [Module.Finite F2 V] in
/-- Conditional consistency only reads the `t`-table at the sampled space. -/
theorem localConsistency_congr (F : DKKMS.Assignment ell V)
    (A A' : DKKMS.Assignment t V) (B : GrVertex t V) (h : A' B = A B) :
    localConsistency F A' B = localConsistency F A B :=
  DKKMS.avgOn_congr _ fun L _ => ellVsTConsistent_congr F A A' B h L

/-- **KMS Appendix B.2, step (3b).**  *Any* table `A'` agreeing
with `A` on `B*` passes the two-table test with value at least
`ellVsTValue F A - θ`, whatever its values off `B*`. -/
theorem ellVsTValue_ge_of_agrees_on_bstar (htV : t ≤ Module.finrank F2 V)
    (F : DKKMS.Assignment ell V) (A A' : DKKMS.Assignment t V) {θ : ℝ}
    (hθ : 0 ≤ θ) (hagree : ∀ B ∈ bstar F A θ, A' B = A B) :
    ellVsTValue F A - θ ≤ ellVsTValue F A' := by
  refine le_trans (sub_le_avg_bstar_localConsistency htV F A hθ) ?_
  rw [ellVsTValue_eq_avg_localConsistency]
  refine Probability.avg_le_avg ?_
  intro B
  by_cases h : B ∈ bstar F A θ
  · rw [ite_eq_left h, localConsistency_congr F A A' B (hagree B h)]
  · rw [ite_eq_right h]
    exact localConsistency_nonneg F A' B

/-- The ambient dimension is dwarfed by the number of `t`-spaces once `2 ≤ t`
and `2 * t ≤ finrank`.  This is the slack that lets a union bound over the whole
dual space `V →ₗ[F2] F2` (of size `2^finrank`) survive. -/
theorem finrank_lt_card_grVertex (ht2 : 2 ≤ t)
    (hfin : 2 * t ≤ Module.finrank F2 V) :
    Module.finrank F2 V < Fintype.card (GrVertex t V) := by
  have h1 : 2 ^ (t * (Module.finrank F2 V - t)) ≤ Grassmann.grCard (Module.finrank F2 V) t :=
    Grassmann.pow_le_grCard t _ (by omega)
  have h2 : Module.finrank F2 V ≤ t * (Module.finrank F2 V - t) := by
    have h : 2 * (Module.finrank F2 V - t) ≤ t * (Module.finrank F2 V - t) :=
      Nat.mul_le_mul_right _ ht2
    omega
  have h3 : Module.finrank F2 V < 2 ^ Module.finrank F2 V := Nat.lt_two_pow_self
  have h4 : (2 : ℕ) ^ Module.finrank F2 V ≤ 2 ^ (t * (Module.finrank F2 V - t)) :=
    Nat.pow_le_pow_right (by omega) h2
  have h5 : Fintype.card (GrVertex t V) = Grassmann.grCard (Module.finrank F2 V) t := by
    rw [← Nat.card_eq_fintype_card]
    exact Grassmann.card_grVertex_eq_grCard rfl
  omega

/-- The counting inequality for the union bound of `UniqueGames.DKKMS.exists_good_table_of_lt`:
with `k` just above `ϑ * N` and `2 ≤ t * ϑ`, the exponent `t * k` beats
`2 * N`, hence the ambient dimension plus the size of the randomized part. -/
theorem union_budget_lt {d m N k : ℕ} {ϑ : ℝ} (ht2 : 2 ≤ t)
    (hcal : 2 ≤ (t : ℝ) * ϑ) (hdN : d < N) (hmN : m ≤ N)
    (hk : ϑ * (N : ℝ) < (k : ℝ)) :
    d + m < t * k := by
  have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  have hdR : (d : ℝ) < (N : ℝ) := by exact_mod_cast hdN
  have hmR : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
  have hNR : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hstep : 2 * (N : ℝ) ≤ (t : ℝ) * (ϑ * (N : ℝ)) := by nlinarith
  have hfinal : (d : ℝ) + (m : ℝ) < (t : ℝ) * (k : ℝ) := by nlinarith
  exact_mod_cast hfinal

/-- A count strictly below `⌊ϑ N⌋ + 1` is a density at most `ϑ`. -/
theorem card_div_le_of_lt_floor_succ {N c : ℕ} {ϑ : ℝ} (hϑ : 0 ≤ ϑ) (hN : 0 < N)
    (hc : c < ⌊ϑ * (N : ℝ)⌋₊ + 1) :
    (c : ℝ) / (N : ℝ) ≤ ϑ := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1 : (c : ℝ) ≤ (⌊ϑ * (N : ℝ)⌋₊ : ℝ) := by
    exact_mod_cast Nat.lt_succ_iff.mp hc
  have h2 : ((⌊ϑ * (N : ℝ)⌋₊ : ℕ) : ℝ) ≤ ϑ * (N : ℝ) :=
    Nat.floor_le (by positivity)
  rw [div_le_iff₀ hNR]
  linarith

/-- Turning a `Finset.filter` cardinality bound into a bound on the average of
the corresponding `0/1` indicator. -/
theorem avg_indicator_le_of_card_lt_floor_succ {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] {ϑ : ℝ} (hϑ : 0 ≤ ϑ)
    (hpos : 0 < Fintype.card α)
    (hcard : ((Finset.univ : Finset α).filter P).card
      < ⌊ϑ * (Fintype.card α : ℝ)⌋₊ + 1) :
    Probability.avg (fun x : α => if P x then (1 : ℝ) else 0) ≤ ϑ := by
  rw [Probability.avg_dite_indicator]
  exact card_div_le_of_lt_floor_succ hϑ hpos hcard

/-- The full Grassmannian has enough coordinates for a dual-space union bound. -/
theorem finrank_mul_two_pow_le_card_grVertex {t : ℕ} (ht2 : 2 ≤ t)
    (hfin : 2*t ≤ Module.finrank F2 V) :
    2^t * Module.finrank F2 V ≤ Fintype.card (GrVertex t V) := by
  have htwo (m : ℕ) (hm : 2 ≤ m) : 2*m ≤ 2^m := by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih => rw [pow_succ]; omega
  let n := Module.finrank F2 V
  have hnt : t ≤ n-t := by dsimp [n]; omega
  have hn : n ≤ 2*(n-t) := by omega
  have hnpow : n ≤ 2^(n-t) := hn.trans (htwo _ (by omega))
  have hnprod : n ≤ t*(n-t) := hn.trans (Nat.mul_le_mul_right _ ht2)
  have hcard : Fintype.card (GrVertex t V) = grCard n t := by
    rw [← Nat.card_eq_fintype_card]
    exact card_grVertex_eq_grCard rfl
  rw [hcard]
  calc 2^t*n ≤ 2^t*2^(n-t) := Nat.mul_le_mul_left _ hnpow
       _ = 2^n := by rw [← pow_add, Nat.add_sub_of_le (show t ≤ n by omega)]
       _ ≤ 2^(t*(n-t)) := Nat.pow_le_pow_right (by decide) hnprod
       _ ≤ _ := pow_le_grCard t n (by omega)

/-- **KMS Appendix B.2, the off-`B*` table, in the repaired order of quantifiers
(`ERRATA.md` E1).**  If `2 ≤ t`, `2t ≤ dim V`, `0 < θ` and `12 ≤ 2^t θ`, then for every set `S`
of `t`-spaces there is a table `A'` equal to `A` on `S` such that for *every* global linear `g`,
the `t`-spaces `B ∉ S` with `A'[B] = g|_B` form at most a `θ` fraction of all `t`-spaces.  The
proof is a binomial-tail union bound over the whole dual space. -/
theorem exists_offBstar_table {t : ℕ} (ht2 : 2 ≤ t)
    (hfin : 2*t ≤ Module.finrank F2 V) {theta : ℝ} (htheta : 0 < theta)
    (hcal : 12 ≤ (2 : ℝ)^t*theta) (A : DKKMS.Assignment t V)
    (S : Finset (GrVertex t V)) :
    ∃ A' : DKKMS.Assignment t V, (∀ B ∈ S, A' B = A B) ∧
      ∀ g : V →ₗ[F2] F2, Probability.avg (fun B : GrVertex t V =>
        if B ∉ S ∧ A' B = globalRes g (B : Submodule F2 V) then (1 : ℝ) else 0) ≤ theta := by
  classical
  by_cases htheta1 : 1 ≤ theta
  · refine ⟨A, fun B hB => rfl, fun g => le_trans ?_ htheta1⟩
    apply avg_le_one_of_le_one
    intro B
    split_ifs <;> norm_num
  let d : ℕ := ⌈theta⁻¹⌉₊
  have hd : 0 < d := Nat.ceil_pos.mpr (inv_pos.mpr htheta)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdinv : theta⁻¹ ≤ (d : ℝ) := Nat.le_ceil _
  have hdupper : (d : ℝ) ≤ theta⁻¹+1 := (Nat.ceil_lt_add_one (inv_pos.mpr htheta).le).le
  have hthetaD : 1 ≤ theta*(d : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hdinv htheta.le
    rwa [mul_inv_cancel₀ htheta.ne'] at hh
  have hthetaDupper : theta*(d : ℝ) ≤ 2 := by
    have hh := mul_le_mul_of_nonneg_left hdupper htheta.le
    rw [mul_add, mul_inv_cancel₀ htheta.ne', mul_one] at hh
    linarith
  have h6d : (6 : ℝ)*d ≤ (2 : ℝ)^t := by nlinarith
  have hpow : (2 : ℝ)^t = 2*(2 : ℝ)^(t-1) := by
    calc _ = (2 : ℝ)^((t-1)+1) := by congr 1; omega
         _ = _ := by rw [pow_succ]; ring
  have h3d : 3*d ≤ 2^(t-1) := by exact_mod_cast (show (3 : ℝ)*d ≤ (2 : ℝ)^(t-1) by linarith)
  have hdPow : d ≤ 2^t := by
    have hh : 2^(t-1) ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let N := Fintype.card (GrVertex t V)
  let k := N/d+1
  have hN : 2^t * Module.finrank F2 V ≤ N := finrank_mul_two_pow_le_card_grVertex ht2 hfin
  have hNpos : 0 < N := by
    have hnpos : 0 < Module.finrank F2 V := by omega
    exact (Nat.mul_pos (Nat.two_pow_pos _) hnpos).trans_le hN
  have hdn : d*Module.finrank F2 V ≤ N :=
    (Nat.mul_le_mul_right _ hdPow).trans hN
  have hnk : Module.finrank F2 V < k := by
    have hh : Module.finrank F2 V ≤ N/d :=
      (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hdn)
    dsimp [k]
    omega
  let : Fintype (V →ₗ[F2] F2) := Fintype.ofFinite _
  let T : Finset (V →ₗ[F2] F2) := Finset.univ
  have hT : T.card = 2^Module.finrank F2 V := by
    change (Finset.univ : Finset (V →ₗ[F2] F2)).card = _
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, DKKMS.natCard_dual]
  have hcomp : (Sᶜ : Finset (GrVertex t V)).card ≤ N := Finset.card_le_univ _
  have hchoose : (Sᶜ : Finset (GrVertex t V)).card.choose k ≤ (3*d)^k :=
    (Nat.choose_le_choose k hcomp).trans (DKKMS.choose_div_add_one_le N d (by omega))
  have htail : T.card*(Sᶜ : Finset (GrVertex t V)).card.choose k < (2^t)^k := by
    calc _ ≤ 2^Module.finrank F2 V * (2^(t-1))^k :=
           Nat.mul_le_mul hT.le (hchoose.trans (Nat.pow_le_pow_left h3d k))
         _ = 2^(Module.finrank F2 V+(t-1)*k) := by rw [← pow_mul, ← pow_add]
         _ < 2^(t*k) := by
           apply Nat.pow_lt_pow_right (by decide)
           have hh : (t-1)*k+k = t*k := by
             calc _ = (t-1+1)*k := by ring
                  _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ t)]
           omega
         _ = _ := pow_mul _ _ _
  obtain ⟨D, hD⟩ := DKKMS.exists_good_table Sᶜ k T htail
  refine ⟨fun B => if B ∈ S then A B else D B, ?_, ?_⟩
  · intro B hB
    exact ite_eq_left hB
  · intro g
    have hc := hD g (Finset.mem_univ g)
    have hcount : d*((Sᶜ).filter fun B => D B = globalRes g (B : Submodule F2 V)).card ≤ N := by
      have hh := Nat.mul_le_mul_left d (Nat.lt_succ_iff.mp hc)
      exact hh.trans (Nat.mul_div_le N d)
    have hset : ((Finset.univ : Finset (GrVertex t V)).filter fun B =>
        B ∉ S ∧ (if B ∈ S then A B else D B) = globalRes g (B : Submodule F2 V)) =
        Sᶜ.filter fun B => D B = globalRes g (B : Submodule F2 V) := by
      ext B
      by_cases hB : B ∈ S <;> simp [hB]
    rw [Probability.avg_dite_indicator, hset]
    have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hcR : (d : ℝ)*(((Sᶜ).filter fun B => D B = globalRes g (B : Submodule F2 V)).card : ℝ) ≤ N := by
      exact_mod_cast hcount
    have hinvd : (d : ℝ)⁻¹ ≤ theta := by
      rw [inv_eq_one_div, div_le_iff₀ hdR]
      simpa [mul_comm] using hthetaD
    apply le_trans ?_ hinvd
    rw [inv_eq_one_div, div_le_div_iff₀ hNR hdR]
    simpa [mul_comm] using hcR

/-- **KMS Appendix B.2, conclusion of step (3).**  Extraction run
on a table `A'` that agrees with `A` on `B*` and that is uniformly poor off
`B*` yields a global linear function whose agreement with `A` is concentrated
*inside* `B*`. -/
theorem exists_global_agreement_on_bstar
    (ht0 : 0 < t) (hjoint : t + (t + t) ≤ ell)
    (hell : ell ≤ Module.finrank F2 V)
    (hdep : (2 : ℝ) ^ t / 2 ^ ell ≤ 1 / 2 ^ t)
    (F : DKKMS.Assignment ell V) (A : DKKMS.Assignment t V)
    {θ ϑ : ℝ} (hθ : 0 ≤ θ)
    (hvalue : 1 / 2 ^ t + 2 * θ ≤ ellVsTValue F A)
    (A' : DKKMS.Assignment t V)
    (hagree : ∀ B ∈ bstar F A θ, A' B = A B)
    (hoff : ∀ g : V →ₗ[F2] F2,
      Probability.avg (fun B : GrVertex t V =>
        if B ∉ bstar F A θ ∧ A' B = Grassmann.globalRes g (B : Submodule F2 V) then
          (1 : ℝ) else 0) ≤ ϑ) :
    ∃ g : V →ₗ[F2] F2,
      Real.sqrt (θ ^ 4 - 2 * ((2 : ℝ) ^ (t + (t + t)) / 2 ^ ell) - 1 / 2 ^ t)
          - 2 * ((2 : ℝ) ^ t / 2 ^ Module.finrank F2 V) - 4 / (2 : ℝ) ^ t - ϑ ≤
        Probability.avg (fun B : GrVertex t V =>
          if B ∈ bstar F A θ ∧ A B = Grassmann.globalRes g (B : Submodule F2 V) then
            (1 : ℝ) else 0) := by
  have htV : t ≤ Module.finrank F2 V := le_trans (by omega) hell
  have hvalue' : 1 / 2 ^ t + θ ≤ ellVsTValue F A' := by
    have h := ellVsTValue_ge_of_agrees_on_bstar htV F A A' hθ hagree
    linarith
  obtain ⟨g, hg⟩ :=
    exists_global_smallSpace_agreement ht0 hjoint hell hdep F A' (heps := hθ) hvalue'
  refine ⟨g, ?_⟩
  have hpt : ∀ B : GrVertex t V,
      (if A' B = Grassmann.globalRes g (B : Submodule F2 V) then (1 : ℝ) else 0) ≤
        (if B ∈ bstar F A θ ∧ A B = Grassmann.globalRes g (B : Submodule F2 V) then
            (1 : ℝ) else 0) +
          (if B ∉ bstar F A θ ∧ A' B = Grassmann.globalRes g (B : Submodule F2 V) then
            (1 : ℝ) else 0) := by
    intro B
    by_cases hB : B ∈ bstar F A θ
    · by_cases hmatch : A' B = Grassmann.globalRes g (B : Submodule F2 V)
      · rw [ite_eq_left hmatch]
        rw [hagree B hB] at hmatch
        rw [ite_eq_left ⟨hB, hmatch⟩]
        have h0 : (0 : ℝ) ≤
            if B ∉ bstar F A θ ∧ A' B = Grassmann.globalRes g (B : Submodule F2 V) then
              (1 : ℝ) else 0 := by split <;> norm_num
        linarith
      · rw [ite_eq_right hmatch]
        positivity
    · by_cases hmatch : A' B = Grassmann.globalRes g (B : Submodule F2 V)
      · rw [ite_eq_left hmatch, ite_eq_right (fun h => hB h.1), ite_eq_left ⟨hB, hmatch⟩]
        norm_num
      · rw [ite_eq_right hmatch]
        positivity
  have hmono := Probability.avg_le_avg hpt
  rw [Probability.avg_add] at hmono
  have hoffbound := hoff g
  linarith

omit [Finite V] [Module.Finite F2 V] in
/-- The agreement-transfer indicator of the flag test is nonnegative. -/
theorem restrictionConsistent_nonneg (F : DKKMS.Assignment ell V)
    (g : V →ₗ[F2] F2) (B : GrVertex t V) (L : GrVertex ell V) :
    0 ≤ restrictionConsistent F g B L := by
  unfold restrictionConsistent
  split_ifs <;> norm_num

omit [Finite V] [Module.Finite F2 V] in
/-- Pointwise, on the sampled `t`-space `B`, the two-table acceptance
indicator against the `ell`-table `F` and the `t`-table `A` is dominated by
the agreement-transfer indicator against `F` and any global `g` agreeing
with `A` at `B`. -/
theorem ellVsTConsistent_le_restrictionConsistent_of_eq
    (F : DKKMS.Assignment ell V) (A : DKKMS.Assignment t V) (g : V →ₗ[F2] F2)
    (B : GrVertex t V) (hAB : A B = Grassmann.globalRes g (B : Submodule F2 V))
    (L : GrVertex ell V) :
    ellVsTConsistent F A B L ≤ restrictionConsistent F g B L := by
  unfold ellVsTConsistent restrictionConsistent
  by_cases h : (B : Submodule F2 V) ≤ (L : Submodule F2 V)
  · rw [dite_eq_left h, dite_eq_left h]
    by_cases heq : A B = Grassmann.resLE h (F L)
    · rw [ite_eq_left heq]
      have : Grassmann.resLE h (F L) = Grassmann.globalRes g (B : Submodule F2 V) := by
        rw [← heq, hAB]
      rw [ite_eq_left this]
    · rw [ite_eq_right heq]
      exact restrictionConsistent_nonneg F g B L |>.trans_eq' rfl |>.trans (by
        unfold restrictionConsistent; rw [dite_eq_left h])
  · rw [dite_eq_right h, dite_eq_right h]

omit [Module.Finite F2 V] in
/-- On a `B ∈ bstar F A θ` that also agrees with `g` at `A B`, the conditional
consistency of the two-table test against `A` is dominated by that of the
flag test against `g`. -/
theorem localConsistency_le_avgOn_restrictionConsistent
    (F : DKKMS.Assignment ell V) (A : DKKMS.Assignment t V) (g : V →ₗ[F2] F2)
    (B : GrVertex t V) (hAB : A B = Grassmann.globalRes g (B : Submodule F2 V)) :
    localConsistency F A B ≤
      Probability.avgOn (Grassmann.zoom ell (B : Submodule F2 V) ⊤)
        (fun L => restrictionConsistent F g B L) := by
  unfold localConsistency
  exact avgOn_le_avgOn _ fun L _ =>
    ellVsTConsistent_le_restrictionConsistent_of_eq F A g B hAB L

omit [Module.Finite F2 V] in
/-- **KMS Appendix B.2, step (4): the joint flag lower bound.**
Multiplying the `B*` agreement mass by the `B*` threshold `θ` bounds the
flag-restricted agreement between the `ell`-table and `g` from below: every
`B ∈ B*` on which `A[B] = g|_B` contributes at least `θ` to the inner flag
average of `restrictionConsistent`. -/
theorem mul_bstar_agreement_le_restrictionValue
    (F : DKKMS.Assignment ell V) (A : DKKMS.Assignment t V) (g : V →ₗ[F2] F2)
    {θ : ℝ} :
    θ * Probability.avg (fun B : GrVertex t V =>
        if B ∈ bstar F A θ ∧ A B = Grassmann.globalRes g (B : Submodule F2 V) then
          (1 : ℝ) else 0)
      ≤ restrictionValue (t := t) F g := by
  rw [← Probability.avg_mul_left]
  unfold restrictionValue
  refine Probability.avg_le_avg fun B => ?_
  by_cases hB : B ∈ bstar F A θ ∧ A B = Grassmann.globalRes g (B : Submodule F2 V)
  · rw [ite_eq_left hB, mul_one]
    exact (mem_bstar.mp hB.1).trans
      (localConsistency_le_avgOn_restrictionConsistent F A g B hB.2)
  · rw [ite_eq_right hB, mul_zero]
    exact Probability.avgOn_nonneg_of_nonneg _ _ fun L _ => restrictionConsistent_nonneg F g B L

/-! ## KMS Appendix B, step (6) of the proof of Theorem B.1: parameter arithmetic -/

/-- If `t * eps ^ 2` is large and `eps ≤ 1`, then `t ≥ 2`.  Used to discharge
the `2 ≤ t` side condition of `exists_offBstar_table`. -/
theorem two_le_of_big {t : ℕ} {eps : ℝ} (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1)
    (hbig : (800 : ℝ) ≤ (t : ℝ) * eps ^ 2) : 2 ≤ t := by
  have hsq : eps ^ 2 ≤ 1 := pow_le_one₀ heps0 heps1
  have hR : (800 : ℝ) ≤ (t : ℝ) := by nlinarith
  have hN : (800 : ℕ) ≤ t := by exact_mod_cast hR
  omega

/-- The quartic Gowers excess `(eps/2)^4`, after subtracting two error terms
each dominated by `eps^4 / 10^6`, still has square root at least `eps^2/5`.
Used in `exists_global_agreement_of_excess`. -/
theorem quarticSqrt_ge {eps a b : ℝ} (ha : a ≤ eps ^ 4 / 10 ^ 6)
    (hb : b ≤ eps ^ 4 / 10 ^ 6) :
    eps ^ 2 / 5 ≤ Real.sqrt ((eps / 2) ^ 4 - 2 * a - b) := by
  apply Real.le_sqrt_of_sq_le
  have hX : (0 : ℝ) ≤ eps ^ 4 := by positivity
  nlinarith [ha, hb, hX]

/-- Final numeric absorption after the joint flag bound and the hyperplane
transfer: an average excess `mu` at least `eps^2/6`, minus a hyperplane loss
`u` dominated by `eps^4/10^6`, still clears the paper's `eps^3/200` target. -/
theorem final_bound_of_mu {eps mu u : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1)
    (hmu : eps ^ 2 / 6 ≤ mu) (hu : u ≤ eps ^ 4 / 10 ^ 6) :
    eps ^ 3 / 200 ≤ eps / 2 * mu - u := by
  have hstep : eps / 2 * (eps ^ 2 / 6) ≤ eps / 2 * mu :=
    mul_le_mul_of_nonneg_left hmu (by linarith)
  have heq : eps / 2 * (eps ^ 2 / 6) = eps ^ 3 / 12 := by ring
  have he4 : eps ^ 4 ≤ eps ^ 3 := by
    have hcube : (0:ℝ) ≤ eps ^ 3 := by positivity
    nlinarith [hcube, heps1]
  nlinarith [hstep, heq, hu, he4]

/-- Calibration transfer: if the hyperplane loss `u` is below `δ^4 / 10^7`
then it is below `(δ - u)^4 / 10^6`, i.e. shaving `u` off `δ` costs almost
nothing in the fourth power. -/
theorem calibration_of_small {δ u : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hu0 : 0 < u)
    (hu : u ≤ δ ^ 4 / 10 ^ 7) : u ≤ (δ - u) ^ 4 / 10 ^ 6 := by
  have hcube : δ ^ 3 ≤ 1 := pow_le_one₀ hδ.le hδ1
  have hd4 : δ ^ 4 ≤ δ := by nlinarith
  have hu2 : u ≤ δ / 10 ^ 7 := by linarith
  have h9 : (9 : ℝ) / 10 * δ ≤ δ - u := by linarith
  have h90 : (0 : ℝ) ≤ (9 : ℝ) / 10 * δ := by positivity
  have hp : ((9 : ℝ) / 10 * δ) ^ 4 ≤ (δ - u) ^ 4 := pow_le_pow_left₀ h90 h9 4
  nlinarith [hp, hu, pow_nonneg hδ.le 4]

/-- Final numeric absorption: an excess `δ - u` with `u ≤ δ / 100` still
delivers the paper's `δ^3 / 300` target from a `1/200` cube bound. -/
theorem cube_target_of_small {δ u : ℝ} (hδ : 0 < δ)
    (hu : u ≤ δ / 100) : δ ^ 3 / 300 ≤ (δ - u) ^ 3 / 200 := by
  have h99 : (99 : ℝ) / 100 * δ ≤ δ - u := by linarith
  have h0 : (0 : ℝ) ≤ (99 : ℝ) / 100 * δ := by positivity
  have hp : ((99 : ℝ) / 100 * δ) ^ 3 ≤ (δ - u) ^ 3 := pow_le_pow_left₀ h0 h99 3
  nlinarith [hp, pow_pos hδ 3]

/-- **KMS Appendix B, steps (3)–(6) of the proof of Theorem B.1.**  If `0 < t`,
`3t ≤ ell ≤ dim V`, both `2^(-t)` and `2^(3t)/2^ell` are at most `eps⁴/10⁶`, and the test value is
at least `2^(-t) + eps`, then some global linear `g` agrees with `F` on at least an
`eps³/200` fraction of the `ell`-spaces. -/
theorem exists_global_agreement_of_excess
    (ht0 : 0 < t) (h3t : 3 * t ≤ ell) (hell : ell ≤ Module.finrank F2 V)
    (F : DKKMS.Assignment ell V) (A : DKKMS.Assignment t V)
    {eps : ℝ} (heps : 0 < eps)
    (hcal : 1 / (2 : ℝ) ^ t ≤ eps ^ 4 / 10 ^ 6)
    (hgap : (2 : ℝ) ^ (3 * t) / 2 ^ ell ≤ eps ^ 4 / 10 ^ 6)
    (hvalue : 1 / 2 ^ t + eps ≤ ellVsTValue F A) :
    ∃ g : V →ₗ[F2] F2, eps ^ 3 / 200 ≤ DKKMS.globalAgreement F g := by
  have heps1 : eps ≤ 1 := by
    have h1 := ellVsTValue_le_one F A
    have h2 : (0 : ℝ) ≤ 1 / 2 ^ t := by positivity
    linarith
  have ht2 : 2 ≤ t := by
    have h4 : eps^4 ≤ 1 := pow_le_one₀ heps.le heps1
    by_contra ht
    have hh : t = 0 ∨ t = 1 := by omega
    rcases hh with rfl | rfl <;> norm_num at hcal <;> linarith
  have hfin : 2 * t ≤ Module.finrank F2 V := by
    have h1 : 2 * t ≤ 3 * t := by omega
    exact h1.trans (h3t.trans hell)
  set ϑ : ℝ := eps ^ 2 / 100 with hϑdef
  have hϑpos : 0 < ϑ := by rw [hϑdef]; positivity
  have hcalϑ : (12 : ℝ) ≤ (2 : ℝ)^t * ϑ := by
    have h4 : eps^4 ≤ eps^2 := by
      have hs : eps^2 ≤ 1 := pow_le_one₀ heps.le heps1
      nlinarith [sq_nonneg eps]
    have hm := (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 10^6)).mp hcal
    have hbound := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 2^t by positivity)
    rw [hϑdef]
    nlinarith [hm,hbound]
  obtain ⟨A', hagree, hoff⟩ :=
    exists_offBstar_table (t := t) ht2 hfin hϑpos hcalϑ A (bstar F A (eps / 2))
  have hjoint : t + (t + t) ≤ ell := by omega
  have hdep : (2 : ℝ) ^ t / 2 ^ ell ≤ 1 / 2 ^ t := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hθ : (0 : ℝ) ≤ eps / 2 := by linarith
  have hvalue' : 1 / 2 ^ t + 2 * (eps / 2) ≤ ellVsTValue F A := by
    have h2 : (2 : ℝ) * (eps / 2) = eps := by ring
    rw [h2]; exact hvalue
  obtain ⟨g, hg⟩ := exists_global_agreement_on_bstar (t := t) (ell := ell)
    ht0 hjoint hell hdep F A hθ hvalue' A' hagree hoff
  rw [show t + (t + t) = 3 * t from by ring] at hg
  have hsqrt := quarticSqrt_ge (eps := eps) (a := (2 : ℝ) ^ (3 * t) / 2 ^ ell)
    (b := 1 / (2 : ℝ) ^ t) hgap hcal
  have htail1 : (2 : ℝ) ^ t / 2 ^ Module.finrank F2 V ≤ (2 : ℝ) ^ (3 * t) / 2 ^ ell := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have htail : (2 : ℝ) ^ t / 2 ^ Module.finrank F2 V ≤ eps ^ 4 / 10 ^ 6 :=
    htail1.trans hgap
  have hfour : 4 / (2 : ℝ) ^ t ≤ 4 * (eps ^ 4 / 10 ^ 6) := by
    have : 4 / (2 : ℝ) ^ t = 4 * (1 / (2 : ℝ) ^ t) := by ring
    rw [this]; nlinarith [hcal]
  have heps4 : eps ^ 4 ≤ eps ^ 2 := by
    have hsq : eps ^ 2 ≤ 1 := pow_le_one₀ heps.le heps1
    nlinarith [sq_nonneg eps, hsq]
  have hμ : eps ^ 2 / 6 ≤
      Probability.avg (fun B : GrVertex t V =>
        if B ∈ bstar F A (eps / 2) ∧ A B = Grassmann.globalRes g (B : Submodule F2 V) then
          (1 : ℝ) else 0) := by
    rw [hϑdef] at hg
    nlinarith [hg, hsqrt, htail, hfour, heps4]
  have hmul :=
    mul_bstar_agreement_le_restrictionValue (θ := eps / 2) F A g
  have ht_le_ell : t ≤ ell := by omega
  have htrans := restrictionValue_le_globalAgreement_add ht_le_ell hell F g
  have hfinal := final_bound_of_mu heps heps1 hμ hcal
  exact ⟨g, by linarith [hfinal, hmul, htrans]⟩


/-- **KMS Theorem B.1.**  For every `δ > 0` there is `ell₀` such that for `ell ≥ ell₀`, every
`F₂`-space `V` with `2 ell ≤ dim V`, every table `F` on `ell`-spaces and every table `A` on
`⌊ell/10⌋`-spaces with `δ ≤ ellVsTValue F A`, some global linear function `g` agrees with `F`
on at least a `δ³/300` fraction of the `ell`-spaces (`DKKMS.globalAgreement F g`).

This is the form of the theorem cited by DKKMS.  The proof follows steps (1)–(6) of the paper's
Appendix B: the local/global Gowers comparison `avg_windowRestrict_tupleGowersValue_le`, the
global extraction `exists_global_smallSpace_agreement`, the `B*`
concentration `exists_offBstar_table` / `exists_global_agreement_on_bstar`,
the joint flag bound `mul_bstar_agreement_le_restrictionValue`, the
hyperplane transfer `restrictionValue_le_globalAgreement_add` (combined
in `exists_global_agreement_of_excess`), and the parameter arithmetic
`calibration_of_small` / `cube_target_of_small`. -/
theorem agreement_ellVsT :
    ∀ δ : ℝ, 0 < δ → ∃ ell₀ : ℕ, ∀ ell ≥ ell₀,
      ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V],
        2 * ell ≤ Module.finrank F2 V →
          ∀ (F : DKKMS.Assignment ell V) (A : DKKMS.Assignment (ell / 10) V),
            δ ≤ ellVsTValue F A →
              ∃ g : V →ₗ[F2] F2, δ ^ 3 / 300 ≤ DKKMS.globalAgreement F g := by
  intro δ hδ
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < δ ^ 4 / 10 ^ 7 :=
    exists_pow_lt_of_lt_one (by positivity) (by norm_num)
  refine ⟨10 * (n + 1), ?_⟩
  intro ell hell0 W _ _ _ _ hfin F A hvalue
  have hδ1 : δ ≤ 1 := le_trans hvalue (ellVsTValue_le_one F A)
  have hnt : n + 1 ≤ ell / 10 :=
    (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
  have ht0 : 0 < ell / 10 := by omega
  have h3t : 3 * (ell / 10) ≤ ell := by omega
  have h4t : 4 * (ell / 10) ≤ ell := by omega
  have hellW : ell ≤ Module.finrank F2 W := by omega
  have hpowmono : (1 / 2 : ℝ) ^ (ell / 10) ≤ (1 / 2 : ℝ) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hconv : (1 / 2 : ℝ) ^ (ell / 10) = 1 / 2 ^ (ell / 10) := by
    rw [div_pow, one_pow]
  have hsmall : 1 / (2 : ℝ) ^ (ell / 10) ≤ δ ^ 4 / 10 ^ 7 := by
    rw [← hconv]; linarith
  have hu0 : (0 : ℝ) < 1 / 2 ^ (ell / 10) := by positivity
  have hcal := calibration_of_small hδ hδ1 hu0 hsmall
  have hcube : δ ^ 3 ≤ 1 := pow_le_one₀ hδ.le hδ1
  have hd4 : δ ^ 4 ≤ δ := by nlinarith
  have hu100 : 1 / (2 : ℝ) ^ (ell / 10) ≤ δ / 100 := by linarith
  have heps : 0 < δ - 1 / (2 : ℝ) ^ (ell / 10) := by linarith
  -- the local/global statistical distance `2^(3t)/2^ell` is dominated by
  -- `1/2^t`, hence by `hcal`, using the (generous) slack `4t ≤ ell`.
  have hgap : (2 : ℝ) ^ (3 * (ell / 10)) / 2 ^ ell ≤
      (δ - 1 / (2 : ℝ) ^ (ell / 10)) ^ 4 / 10 ^ 6 := by
    have hstep : (2 : ℝ) ^ (3 * (ell / 10)) / 2 ^ ell ≤ 1 / (2 : ℝ) ^ (ell / 10) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact hstep.trans hcal
  obtain ⟨g, hg⟩ :=
    exists_global_agreement_of_excess ht0 h3t hellW F A heps hcal hgap (by linarith)
  exact ⟨g, le_trans (cube_target_of_small hδ hu100) hg⟩

end UniqueGames.KMS
