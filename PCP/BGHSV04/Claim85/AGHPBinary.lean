import PCP.BGHSV04.Claim85.AGHP
import PCP.BGHSV04.Claim85.SamplerTranslation
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# §8.1 Claim 8.5: binary-coordinate AGHP generator

This file carries the polynomial small-bias construction of Alon, Goldreich, Håstad and Peralta
(AGHP) through the characteristic-two coordinate change required by the paper.  A seed
`(a, b) ∈ K × K` over a binary field `K` produces `N` binary coordinates
`Tr(b · aⁱ)` by the finite-field trace, and an additive equivalence transports those coordinates
into the target `F^m`.  The file proves the character-bias transport, constructs the coordinate
equivalence, and chooses `K = GaloisField 2 r` with `2^r` of order `N / λ`; the
set-versus-indexed-generator convention is not treated here.
-/

namespace PCP.BGHSV04
section
open PCP.MRLowDegree

open DHK
open Polynomial
open scoped BigOperators

noncomputable section

noncomputable instance galoisFieldBinaryFintype (r : ℕ) : Fintype (GaloisField 2 r) :=
  Fintype.ofFinite (GaloisField 2 r)

/-- The AGHP direction for seed `(a, b)`: the binary vector `i ↦ Tr_{K/𝔽₂}(b · aⁱ)`. -/
def traceEvaluationDirection {K : Type*} [Field K] [Fintype K]
    [CharP K 2] [Algebra (ZMod 2) K] {n : ℕ} (a b : K) : Fin n → ZMod 2 :=
  fun i => Algebra.trace (ZMod 2) K (b * a ^ (i : ℕ))

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K]

/-- The additive character `x ↦ (-1)^{Tr(x)}` of `K`, the trace composed with the primitive
character of `ZMod 2`. -/
def traceSeedChar : AddChar K ℂ :=
  (AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2)).compAddMonoidHom
    (Algebra.trace (ZMod 2) K).toAddMonoidHom

theorem traceEvaluationDirection_char {n : ℕ} (η : Fin n → ZMod 2) (a b : K) :
    finiteFieldLinearAddChar (F := ZMod 2) η (traceEvaluationDirection a b) =
      traceSeedChar (∑ i : Fin n,
        algebraMap (ZMod 2) K (η i) * a ^ (i : ℕ) * b) := by
  unfold finiteFieldLinearAddChar traceSeedChar traceEvaluationDirection
  change (AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2))
      (∑ i : Fin n, η i * Algebra.trace (ZMod 2) K (b * a ^ (i : ℕ))) =
    (AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2))
      (Algebra.trace (ZMod 2) K
        (∑ i : Fin n, algebraMap (ZMod 2) K (η i) * a ^ (i : ℕ) * b))
  congr 1
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  have hsmul :
      algebraMap (ZMod 2) K (η i) * a ^ (i : ℕ) * b =
        (η i) • (a ^ (i : ℕ) * b) := by
    simp [Algebra.smul_def, mul_assoc]
  rw [hsmul, map_smul]
  simp only [smul_eq_mul]
  ring_nf

omit [CharP K 2] in
theorem traceSeedChar_isPrimitive : (traceSeedChar : AddChar K ℂ).IsPrimitive := by
  apply AddChar.IsPrimitive.of_ne_one
  intro h
  have htr := (traceForm_nondegenerate (ZMod 2) K).1 (1 : K)
  have hnot : ¬ ∀ y : K, (Algebra.traceForm (ZMod 2) K) 1 y = 0 := by
    intro hz
    exact one_ne_zero (htr hz)
  push Not at hnot
  obtain ⟨b, hb⟩ := hnot
  have hb' : Algebra.trace (ZMod 2) K b ≠ 0 := by
    intro hbz
    apply hb
    rw [Algebra.traceForm_apply]
    simpa using hbz
  have hb1 : Algebra.trace (ZMod 2) K b = 1 := by
    generalize hz : Algebra.trace (ZMod 2) K b = z
    have hv : z.val < 2 := ZMod.val_lt z
    have hv' : z.val = 0 ∨ z.val = 1 := by omega
    rcases hv' with hv0 | hv1
    · have : z = 0 := (ZMod.val_eq_zero z).mp hv0
      exact False.elim (hb' (hz.trans this))
    · have : z = 1 := (ZMod.val_eq_one (by decide) z).mp hv1
      exact this
  have hvalue :
      (AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2))
          (Algebra.trace (ZMod 2) K b) = 1 := by
    simpa [traceSeedChar, hb] using DFunLike.congr_fun h b
  have hnot :
      (AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2))
          (Algebra.trace (ZMod 2) K b) ≠ 1 := by
    rw [hb1]
    intro hone
    have hiff := AddChar.IsPrimitive.zmod_char_eq_one_iff 2
      (ψ := AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2))
      (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive (ZMod 2))
      (1 : ZMod 2)
    exact one_ne_zero (hiff.mp hone)
  exact hnot hvalue

/-- A binary coefficient vector viewed in `K` through `ZMod 2 → K`. -/
def traceCoefficient {n : ℕ} (η : Fin n → ZMod 2) : Fin n → K :=
  fun i => algebraMap (ZMod 2) K (η i)

omit [Fintype K] [CharP K 2] in
theorem traceCoefficient_ne_zero {n : ℕ} {η : Fin n → ZMod 2} (hη : η ≠ 0) :
    traceCoefficient η ≠ (0 : Fin n → K) := by
  obtain ⟨i, hi⟩ : ∃ i, η i ≠ 0 := by
    by_contra h
    push Not at h
    exact hη (funext h)
  intro hzero
  have hi' : traceCoefficient (K := K) η i = (0 : K) := by
    simpa only [Pi.zero_apply] using congrFun hzero i
  have hi'' : algebraMap (ZMod 2) K (η i) = 0 := by
    simpa only [traceCoefficient] using hi'
  exact hi (by simpa using hi'')

/-- An additive equivalence between binary vectors of length `m · [F : 𝔽₂]` and `F^m`,
obtained from a `ZMod 2`-basis of `F` coordinatewise. -/
def binaryCoordinateEquiv {F : Type*} [Field F] [Fintype F] [CharP F 2]
    [Algebra (ZMod 2) F] (m : ℕ) :
    (Fin (m * Module.finrank (ZMod 2) F) → ZMod 2) ≃+ (Fin m → F) := by
  let basisEquiv : F ≃ₗ[ZMod 2] (Fin (Module.finrank (ZMod 2) F) → ZMod 2) :=
    (Module.finBasis (ZMod 2) F).equivFun
  let pointwiseEquiv : (Fin m → F) ≃ₗ[ZMod 2]
      (Fin m → (Fin (Module.finrank (ZMod 2) F) → ZMod 2)) :=
    LinearEquiv.piCongrRight (fun _ : Fin m => basisEquiv)
  let curry : (Fin m → Fin (Module.finrank (ZMod 2) F) → ZMod 2) ≃ₗ[ZMod 2]
      (Fin m × Fin (Module.finrank (ZMod 2) F) → ZMod 2) :=
    { toFun := fun g p => g p.1 p.2
      invFun := fun g i j => g (i, j)
      left_inv := by intro g; rfl
      right_inv := by intro g; rfl
      map_add' := by intro g h; rfl
      map_smul' := by intro c g; rfl }
  let flatten : (Fin m → Fin (Module.finrank (ZMod 2) F) → ZMod 2) ≃ₗ[ZMod 2]
      (Fin (m * Module.finrank (ZMod 2) F) → ZMod 2) :=
    curry.trans <|
      LinearEquiv.piCongrLeft (ZMod 2)
        (fun _ : Fin (m * Module.finrank (ZMod 2) F) => ZMod 2) finProdFinEquiv
  exact (flatten.symm.trans pointwiseEquiv.symm).toAddEquiv

/-- The AGHP trace generator over `K × K` is `((n - 1)/|K|)`-biased for the `𝔽₂`-linear
characters of `𝔽₂ⁿ`: a nonzero character becomes the trace character of a nonzero polynomial of
degree `< n`, which has at most `n - 1` roots. -/
theorem finiteFieldSmallBias_traceEvaluation {n : ℕ} {lambda : ℝ}
    (hbound : ((n : ℝ) - 1) / Fintype.card K ≤ lambda) :
    finiteFieldSmallBias (F := ZMod 2) (Y := K × K) (m := n)
      (fun ab => traceEvaluationDirection (n := n) ab.1 ab.2) lambda := by
  classical
  intro η hη
  have hηK := traceCoefficient_ne_zero (K := K) hη
  have havg := complexAvg_addChar_polynomialEvaluation_norm_le
    (ψ := traceSeedChar (K := K)) (traceSeedChar_isPrimitive (K := K))
    (traceCoefficient η)
  have hrewrite :
      complexAvg (fun ab : K × K =>
        finiteFieldLinearAddChar (F := ZMod 2) η
          (traceEvaluationDirection ab.1 ab.2)) =
        complexAvg (fun ab : K × K =>
          traceSeedChar (∑ i : Fin n,
            traceCoefficient η i * (ab.1 ^ (i : ℕ) * ab.2))) := by
    apply congrArg complexAvg
    funext ab
    simpa [traceCoefficient, mul_assoc] using
      traceEvaluationDirection_char (K := K) η ab.1 ab.2
  rw [hrewrite]
  have hroot := polynomialEvaluation_root_count (F := K) hηK
  have hroot' :
      ((Finset.univ.filter
        (fun a : K => ∑ i : Fin n, traceCoefficient η i * a ^ (i : ℕ) = 0)).card : ℝ)
          ≤ (n : ℝ) - 1 := by
    have hn : 1 ≤ n := by
      by_contra hn
      have hn0 : n = 0 := by omega
      subst n
      exact hη (funext (fun i => Fin.elim0 i))
    calc
      ((Finset.univ.filter
          (fun a : K => ∑ i : Fin n, traceCoefficient η i * a ^ (i : ℕ) = 0)).card : ℝ)
          ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hroot
      _ = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; norm_num
  calc
    ‖complexAvg (fun ab : K × K =>
        traceSeedChar (∑ i : Fin n,
          traceCoefficient η i * (ab.1 ^ (i : ℕ) * ab.2)))‖ ≤
        ((Finset.univ.filter
          (fun a : K => ∑ i : Fin n, traceCoefficient η i * a ^ (i : ℕ) = 0)).card : ℝ) /
          Fintype.card K := havg
    _ ≤ ((n : ℝ) - 1) / Fintype.card K := by
      gcongr
    _ ≤ lambda := hbound

/-- Small bias transfers along any additive equivalence `𝔽₂ⁿ ≃+ F^m`. -/
theorem finiteFieldSmallBias_traceEvaluation_transport
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m n : ℕ} (e : (Fin n → ZMod 2) ≃+ (Fin m → F)) {lambda : ℝ}
    (hbound : ((n : ℝ) - 1) / Fintype.card K ≤ lambda) :
    finiteFieldSmallBias (F := F) (Y := K × K) (m := m)
      (fun ab => e (traceEvaluationDirection (n := n) ab.1 ab.2)) lambda := by
  classical
  intro ξ hξ
  let ψ : AddChar (Fin n → ZMod 2) ℂ :=
    (finiteFieldLinearAddChar (F := F) ξ).compAddMonoidHom e.toAddMonoidHom
  have hξchar : finiteFieldLinearAddChar (F := F) ξ ≠ 0 := by
    intro hzero
    apply hξ
    apply finiteFieldLinearAddChar_injective (F := F)
    rw [hzero]
    exact (finiteFieldLinearAddChar_zero (F := F)).symm
  have hψ : ψ ≠ 0 := by
    intro hzero
    apply hξchar
    ext x
    obtain ⟨z, rfl⟩ := e.surjective x
    have hz := DFunLike.congr_fun hzero z
    simpa [ψ] using hz
  let η : Fin n → ZMod 2 := finiteFieldCharacterFrequency (F := ZMod 2) ψ
  have hη : η ≠ 0 := finiteFieldCharacterFrequency_ne_zero hψ
  have hηsmall := finiteFieldSmallBias_traceEvaluation (K := K) hbound
  have hηchar : finiteFieldLinearAddChar (F := ZMod 2) η = ψ :=
    finiteFieldLinearAddChar_characterFrequency ψ
  have hpointwise (ab : K × K) :
      finiteFieldLinearAddChar (F := F) ξ
          (e (traceEvaluationDirection (n := n) ab.1 ab.2)) =
        finiteFieldLinearAddChar (F := ZMod 2) η
          (traceEvaluationDirection (n := n) ab.1 ab.2) := by
    rw [hηchar]
    rfl
  rw [show complexAvg (fun ab : K × K =>
      finiteFieldLinearAddChar (F := F) ξ
        (e (traceEvaluationDirection (n := n) ab.1 ab.2))) =
      complexAvg (fun ab : K × K =>
        finiteFieldLinearAddChar (F := ZMod 2) η
          (traceEvaluationDirection (n := n) ab.1 ab.2)) by
        apply congrArg complexAvg
        funext ab
        exact hpointwise ab]
  exact hηsmall η hη

/-- The AGHP trace generator transported to `F^m` by `binaryCoordinateEquiv` is small-biased. -/
theorem finiteFieldSmallBias_traceEvaluation_basis
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    [Algebra (ZMod 2) F] {m : ℕ} {lambda : ℝ}
    (hbound : (((m * Module.finrank (ZMod 2) F : ℕ) : ℝ) - 1) /
        Fintype.card K ≤ lambda) :
    finiteFieldSmallBias (F := F) (Y := K × K) (m := m)
      (fun ab => binaryCoordinateEquiv (F := F) m
        (traceEvaluationDirection (n := m * Module.finrank (ZMod 2) F) ab.1 ab.2)) lambda := by
  exact finiteFieldSmallBias_traceEvaluation_transport
    (K := K) (binaryCoordinateEquiv (F := F) m) hbound

theorem galoisField_binary_card {r : ℕ} (hr : r ≠ 0) :
    Fintype.card (GaloisField 2 r) = 2 ^ r := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 r hr]

theorem exists_binary_power_window {A : ℝ} (hA : 0 < A) :
    ∃ r : ℕ, 0 < r ∧ A ≤ (2 ^ r : ℕ) ∧ (2 ^ r : ℕ) < 2 * (A + 1) := by
  let c : ℕ := ⌈A⌉₊
  have hcpos : 0 < c := Nat.ceil_pos.mpr hA
  have hAc : A ≤ (c : ℝ) := Nat.le_ceil A
  let q : ℕ := Nat.clog 2 c
  let r : ℕ := max 1 q
  have hqpow : c ≤ 2 ^ q := by
    exact (Nat.clog_le_iff_le_pow (by norm_num)).mp le_rfl
  have hcr : c ≤ 2 ^ r := by
    dsimp [r]
    by_cases hq : 1 ≤ q
    · rw [max_eq_right hq]
      exact hqpow
    · have hq0 : q = 0 := by omega
      have hc1 : c ≤ 1 := by
        dsimp [q] at hq0
        have hqle : Nat.clog 2 c ≤ 0 := by omega
        exact (Nat.clog_le_iff_le_pow (by norm_num)).mp hqle
      have htwo : c ≤ 2 := hc1.trans (by norm_num)
      simpa [hq0] using htwo
  have hrpos : 0 < r := by
    dsimp [r]
    exact lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)
  refine ⟨r, hrpos, hAc.trans (by exact_mod_cast hcr), ?_⟩
  have hc_lt : (c : ℝ) < A + 1 := Nat.ceil_lt_add_one (le_of_lt hA)
  by_cases hc1 : c = 1
  · have hc1' : ⌈A⌉₊ = 1 := by simpa [c] using hc1
    have hq0 : q = 0 := by
      dsimp [q, c]
      rw [hc1', Nat.clog_one_right]
    have hr1 : r = 1 := by
      dsimp [r]
      simp [hq0]
    rw [hr1]
    norm_num
    linarith
  · have hc2 : 1 < c := by omega
    have hqpos : 0 < q := by
      dsimp [q]
      exact Nat.clog_pos (by norm_num) hc2
    have hpowpred : 2 ^ q.pred < c :=
      Nat.pow_pred_clog_lt_self 2 hc2
    have hrq : r = q := by
      dsimp [r]
      exact max_eq_right (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hqpos))
    rw [hrq]
    have hqsucc : q.pred + 1 = q := Nat.succ_pred_eq_of_pos hqpos
    rw [← hqsucc, pow_succ]
    have hpowpred' : ((2 ^ q.pred : ℕ) : ℝ) < c := by exact_mod_cast hpowpred
    have hc_lt' : ((c : ℕ) : ℝ) < A + 1 := hc_lt
    norm_num at *
    nlinarith

theorem finiteFieldSmallBias_galoisTraceEvaluation_basis
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    [Algebra (ZMod 2) F] {m r : ℕ} {lambda : ℝ} (hr : r ≠ 0)
    (hbound : (((m * Module.finrank (ZMod 2) F : ℕ) : ℝ) - 1) /
        (2 ^ r : ℕ) ≤ lambda) :
    finiteFieldSmallBias (F := F) (Y := GaloisField 2 r × GaloisField 2 r) (m := m)
      (fun ab => binaryCoordinateEquiv (F := F) m
        (traceEvaluationDirection (n := m * Module.finrank (ZMod 2) F) ab.1 ab.2)) lambda := by
  have hbound' : (((m * Module.finrank (ZMod 2) F : ℕ) : ℝ) - 1) /
      Fintype.card (GaloisField 2 r) ≤ lambda := by
    rw [galoisField_binary_card hr]
    exact hbound
  exact finiteFieldSmallBias_traceEvaluation_basis
    (K := GaloisField 2 r) hbound'

/-- For `N = m · [F : 𝔽₂] > 0` and `λ > 0`, some binary field `GaloisField 2 r` with
`2^r < 2(N/λ + 1)` gives a `λ`-biased AGHP generator into `F^m`. -/
theorem exists_finiteFieldSmallBias_galoisTraceEvaluation_basis
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    [Algebra (ZMod 2) F] {m : ℕ} {lambda : ℝ}
    (hN : 0 < m * Module.finrank (ZMod 2) F) (hlambda : 0 < lambda) :
    ∃ r : ℕ, 0 < r ∧
      finiteFieldSmallBias (F := F) (Y := GaloisField 2 r × GaloisField 2 r) (m := m)
        (fun ab => binaryCoordinateEquiv (F := F) m
          (traceEvaluationDirection (n := m * Module.finrank (ZMod 2) F) ab.1 ab.2)) lambda ∧
      (2 ^ r : ℕ) <
        2 * ((((m * Module.finrank (ZMod 2) F : ℕ) : ℝ) / lambda) + 1) := by
  let N : ℕ := m * Module.finrank (ZMod 2) F
  have hN' : 0 < (N : ℝ) := by
    dsimp [N]
    exact_mod_cast hN
  obtain ⟨r, hr, hlow, hupp⟩ :=
    exists_binary_power_window (A := (N : ℝ) / lambda) (div_pos hN' hlambda)
  have hpowpos : 0 < ((2 ^ r : ℕ) : ℝ) := by positivity
  have hNupper : (N : ℝ) ≤ lambda * ((2 ^ r : ℕ) : ℝ) := by
    simpa [mul_comm] using (div_le_iff₀ hlambda).mp hlow
  have hbound : (((N : ℝ) - 1) / (2 ^ r : ℕ)) ≤ lambda := by
    apply (div_le_iff₀ hpowpos).2
    linarith
  refine ⟨r, hr, ?_, ?_⟩
  · dsimp [N] at hbound ⊢
    exact finiteFieldSmallBias_galoisTraceEvaluation_basis (F := F)
      (ne_of_gt hr) hbound
  · simpa [N] using hupp

theorem exists_nonzero_galoisTraceEvaluation_basis
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    [Algebra (ZMod 2) F] {m r : ℕ} {lambda : ℝ} (hr : r ≠ 0)
    (hbound : (((m * Module.finrank (ZMod 2) F : ℕ) : ℝ) - 1) /
        (2 ^ r : ℕ) ≤ lambda)
    (hcard : Fintype.card (GaloisField 2 r × GaloisField 2 r) <
      Fintype.card (Fin m → F)) :
    ∃ shift : Fin m → F,
      (∀ ab : GaloisField 2 r × GaloisField 2 r,
        binaryCoordinateEquiv (F := F) m
            (traceEvaluationDirection (n := m * Module.finrank (ZMod 2) F) ab.1 ab.2) + shift ≠ 0) ∧
        finiteFieldSmallBias (F := F)
          (fun ab : GaloisField 2 r × GaloisField 2 r =>
            binaryCoordinateEquiv (F := F) m
                (traceEvaluationDirection (n := m * Module.finrank (ZMod 2) F) ab.1 ab.2) + shift)
          lambda := by
  exact exists_nonzero_translate_preserving_smallBias
    (direction := fun ab : GaloisField 2 r × GaloisField 2 r =>
      binaryCoordinateEquiv (F := F) m
        (traceEvaluationDirection (n := m * Module.finrank (ZMod 2) F) ab.1 ab.2))
    lambda (finiteFieldSmallBias_galoisTraceEvaluation_basis (F := F) hr hbound) hcard

theorem galoisTrace_seed_card_lt {A : ℝ} {r : ℕ} (hr : r ≠ 0)
    (hupper : ((2 ^ r : ℕ) : ℝ) < 2 * (A + 1)) (hA : 0 < A) :
    ((Fintype.card (GaloisField 2 r × GaloisField 2 r) : ℕ) : ℝ) <
      4 * (A + 1) ^ 2 := by
  rw [Fintype.card_prod, galoisField_binary_card hr]
  push_cast
  have hpow_nonneg : 0 ≤ ((2 ^ r : ℕ) : ℝ) := by positivity
  have hsq : ((2 ^ r : ℕ) : ℝ) ^ 2 < (2 * (A + 1)) ^ 2 :=
    (sq_lt_sq₀ hpow_nonneg (by linarith)).2 hupper
  convert hsq using 1
  all_goals norm_num [pow_two, Nat.cast_pow]
  all_goals ring

/-- If `F^m` has more than `4(N/λ + 1)²` points, there is a seed field `GaloisField 2 r` and a
shift such that the shifted AGHP generator into `F^m` never hits `0`, is `λ`-biased, and has seed
space of size `< 4(N/λ + 1)²`. -/
theorem exists_nonzero_galoisTraceEvaluation_basis_of_largeTarget
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    [Algebra (ZMod 2) F] {m : ℕ} {lambda : ℝ}
    (hN : 0 < m * Module.finrank (ZMod 2) F) (hlambda : 0 < lambda)
    (hlarge : 4 * ((((m * Module.finrank (ZMod 2) F : ℕ) : ℝ) / lambda) + 1) ^ 2 <
      (Fintype.card (Fin m → F) : ℕ)) :
    ∃ r : ℕ, 0 < r ∧ ∃ shift : Fin m → F,
      (∀ ab : GaloisField 2 r × GaloisField 2 r,
        binaryCoordinateEquiv (F := F) m
            (traceEvaluationDirection (n := m * Module.finrank (ZMod 2) F) ab.1 ab.2) + shift ≠ 0) ∧
        finiteFieldSmallBias (F := F)
          (fun ab : GaloisField 2 r × GaloisField 2 r =>
            binaryCoordinateEquiv (F := F) m
                (traceEvaluationDirection (n := m * Module.finrank (ZMod 2) F) ab.1 ab.2) + shift)
          lambda ∧
        ((Fintype.card (GaloisField 2 r × GaloisField 2 r) : ℕ) : ℝ) <
          4 * ((((m * Module.finrank (ZMod 2) F : ℕ) : ℝ) / lambda) + 1) ^ 2 := by
  let N : ℕ := m * Module.finrank (ZMod 2) F
  have hN' : 0 < (N : ℝ) := by
    dsimp [N]
    exact_mod_cast hN
  obtain ⟨r, hr, hsmall, hupp⟩ :=
    exists_finiteFieldSmallBias_galoisTraceEvaluation_basis (F := F) hN hlambda
  have hseed := galoisTrace_seed_card_lt (A := (N : ℝ) / lambda)
    (r := r) (ne_of_gt hr) hupp (div_pos hN' hlambda)
  have hcard_real :
      (Fintype.card (GaloisField 2 r × GaloisField 2 r) : ℝ) <
        Fintype.card (Fin m → F) := by
    exact hseed.trans hlarge
  have hcard : Fintype.card (GaloisField 2 r × GaloisField 2 r) <
      Fintype.card (Fin m → F) := by exact_mod_cast hcard_real
  obtain ⟨shift, hshift, hshiftSmall⟩ :=
    exists_nonzero_translate_preserving_smallBias
      (direction := fun ab : GaloisField 2 r × GaloisField 2 r =>
        binaryCoordinateEquiv (F := F) m
          (traceEvaluationDirection (n := m * Module.finrank (ZMod 2) F) ab.1 ab.2))
      lambda hsmall hcard
  exact ⟨r, hr, shift, hshift, hshiftSmall, hseed⟩

end
end
end PCP.BGHSV04
