import PCP.BenSassonSudan.Recursive.ChildCarriers
import PCP.BGHSV05.AdditiveFFT.FieldMul
import PCP.BGHSV05.FieldCircuit.TailEquation
import PCP.BGHSV05.Circuit.SharedBoolean
import PCP.BGHSV05.FieldCircuit.Polynomial
import PCP.BGHSV05.PhysicalCircuit.Equality
import Mathlib.LinearAlgebra.Lagrange

/-!
# A quasi-linear circuit for the Reed–Solomon PCPP base-case acceptance predicate

`PCP.BenSassonSudan.rsBaseAccept S d answers` (in `PCP.BenSassonSudan.Recursive.Verifier`) is the
base case of the recursive Reed–Solomon PCP-of-proximity (PCPP) verifier of Ben-Sasson and Sudan,
used in the proof of the main theorems of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Short
PCPs Verifiable in Polylogarithmic Time*. It asserts `rsBaseWord S answers ∈ reedSolomonCode S d`,
i.e. the `S.card` queried answers are the evaluation table on `S` of *some* polynomial of degree
`< d`. This file builds a Boolean circuit deciding it whose size is quasi-linear in the field bit
width `f`.

**Why `S` is small.** `rsBaseVerifier64`/`rsBaseAccept64` pad this test to a fixed arity-`64` local
check, and their only use, in `rsVerifierFamily`, is with `S = parentCoordinates L` for an
`AddSubgroup L` with `Fintype.card L = 2 ^ k` and `k ≤ 6` (the case `hk : k ≤ 6` of
`rsVerifierFamily`). So `S` is (the coercion to `F` of) an `𝔽₂`-linear subspace of dimension `≤ 6`
of the big field `F`, and `64` is a fixed constant.

**Part 1.** `rsBaseAccept` is equivalent to a finite family of `F`-linear "syndrome" checks on
`answers`, with coefficients depending on `S` and `d` but not on `answers`: writing `P` for the
Lagrange interpolation of `answers` through the nodes of `S` (`rsBaseInterpolate`),
`rsBaseAccept S d answers` holds iff every coefficient of `P` at an index `k` with `d ≤ k < S.card`
vanishes, and each such coefficient is the fixed `F`-linear form
`∑ i, answers i * rsBaseSyndromeCoeff S k i` in the `≤ 64` answers. This is the standard
"Reed–Solomon codeword membership = vanishing of finitely many syndromes" fact, proved from
Mathlib's `Lagrange.interpolate`. Since `S.card ≤ 64` is an absolute constant, no basis change or
additive FFT is needed, unlike the low-degree test on a whole line in
`PCP.BGHSV05.PhysicalCircuit.ReedSolomon`, whose domain grows.

**Part 2.** Each syndrome is a fixed-coefficient `F`-linear combination of `≤ 64` field values, so
the predicate reduces to `≤ 64` such linear forms, each summing `≤ 64` constant-times-variable
products. The expensive primitive is multiplication of an unknown field element by a *known*
constant, which must cost `O(f · polylog f)`, not the `O(f²)` of the generic linear map
`fieldAddConstMulSharedCircuit`. Part 2 builds such a multiplier, `rsBaseConstMulSharedCircuit`, by
hard-wiring one operand of the quasi-linear multiplier `quasiLinearFieldMulCoreCircuit` to the bit
pattern of the constant (`rsBaseConstOperandCircuit`); its correctness theorem
`rsBaseConstMulSharedCircuit_eval` assumes that the coefficient sequence of the variable operand
vanishes from index `f` on (`hbound`), because that operand is read as a raw packed
`(2 ^ k) * k`-bit input. Addition is coordinatewise `XOR` on the basis-bit encoding
(`fieldBasisBitsEquiv_add`, `rsBaseAddSharedCircuit`), so summing `≤ 64` products and testing that
`≤ 64` syndromes vanish costs `O(64 · f)` beyond the multiplications.

**Parts 3–5.** Part 3 folds the terms of one syndrome (`rsBaseSyndromeSumListSharedCircuit`). It
multiplies with `rsBaseSyndromeConstMulSharedCircuit` from `PCP.BGHSV05.FieldCircuit.TailEquation`,
which reads its variable operand in the natural `f`-bit basis encoding, rather than with the
packed-input circuit of Part 2. Part 4 assembles every syndrome for `k ∈ Finset.Ico d S.card`
(indexed by `Fin (S.card - d)` via `k = d + j`; `forall_fin_sub_iff_forall_mem_Ico` makes this
correspondence exact, including the case `d ≥ S.card` where both sides are vacuous) into one
`parallelFixedOutput` family, tests it with `indexedAllFalseDecisionSharedCircuit`, and proves that
the resulting decision circuit `rsBaseAcceptDecisionSharedCircuit` accepts iff
`rsBaseAccept S d answers` (`rsBaseAcceptDecisionSharedCircuit_eval_eq_true_iff`). Part 5 gives
the size bounds.
-/

namespace PCP.BGHSV05
section

noncomputable section

open Polynomial
open PCP.BenSassonSudan

/-! ## Part 1: `rsBaseAccept` as a finite family of `F`-linear syndrome checks -/

variable {F : Type*} [Field F]

/-- The canonical node map turning `Fin S.card` into the points of `S`, in the same enumeration
`rsBaseWord`/`rsBaseQuery` already use. -/
noncomputable def rsBaseNode (S : Finset F) (i : Fin S.card) : F :=
  ((finsetEquivFin S).symm i : F)

omit [Field F] in
theorem rsBaseNode_injOn (S : Finset F) :
    Set.InjOn (rsBaseNode S) (Finset.univ : Finset (Fin S.card)) := by
  intro i _ j _ hij
  exact (finsetEquivFin S).symm.injective (Subtype.ext hij)

/-- The Lagrange interpolation of the base-case answers through the nodes of `S`: the unique
polynomial of degree `< S.card` reproducing every queried value. -/
noncomputable def rsBaseInterpolate (S : Finset F) (answers : Fin S.card → F) : F[X] :=
  Lagrange.interpolate (Finset.univ : Finset (Fin S.card)) (rsBaseNode S) answers

theorem rsBaseWord_eq_evaluationTable_iff (S : Finset F) (answers : Fin S.card → F)
    (P : Polynomial F) :
    rsBaseWord S answers = evaluationTable S P ↔
      ∀ i : Fin S.card, P.eval (rsBaseNode S i) = answers i := by
  constructor
  · intro h i
    have hx := congrFun h ((finsetEquivFin S).symm i)
    simpa [rsBaseWord, evaluationTable, rsBaseNode] using hx.symm
  · intro h
    funext x
    have hx := h (finsetEquivFin S x)
    simpa [rsBaseWord, evaluationTable, rsBaseNode] using hx.symm

/-- **`rsBaseAccept` is a degree bound on the Lagrange interpolation of the answers.** -/
theorem rsBaseAccept_iff_degree_rsBaseInterpolate_lt (S : Finset F) (d : ℕ)
    (answers : Fin S.card → F) :
    rsBaseAccept S d answers ↔
      (rsBaseInterpolate S answers).degree < (d : WithBot ℕ) := by
  have hcard : (Finset.univ : Finset (Fin S.card)).card = S.card := by
    simp
  unfold rsBaseAccept
  rw [mem_reedSolomonCode_iff]
  constructor
  · rintro ⟨P, hPdeg, hPeq⟩
    rw [rsBaseWord_eq_evaluationTable_iff] at hPeq
    by_cases hd : d ≤ S.card
    · have hPdeg' : P.degree < ((Finset.univ : Finset (Fin S.card)).card : WithBot ℕ) := by
        rw [hcard]
        exact hPdeg.trans_le (by exact_mod_cast hd)
      have hPeq' : P = rsBaseInterpolate S answers :=
        Lagrange.eq_interpolate_of_eval_eq answers (rsBaseNode_injOn S) hPdeg'
          (fun i _ => hPeq i)
      rw [← hPeq']
      exact hPdeg
    · push Not at hd
      have hlt : (rsBaseInterpolate S answers).degree <
          ((Finset.univ : Finset (Fin S.card)).card : WithBot ℕ) :=
        Lagrange.degree_interpolate_lt answers (rsBaseNode_injOn S)
      rw [hcard] at hlt
      exact hlt.trans (by exact_mod_cast hd)
  · intro hdeg
    refine ⟨rsBaseInterpolate S answers, hdeg, ?_⟩
    rw [rsBaseWord_eq_evaluationTable_iff]
    intro i
    exact Lagrange.eval_interpolate_at_node answers (rsBaseNode_injOn S) (Finset.mem_univ i)

/-- **`rsBaseAccept` is the vanishing of the high-order interpolation coefficients.** -/
theorem rsBaseAccept_iff_forall_coeff_eq_zero (S : Finset F) (d : ℕ)
    (answers : Fin S.card → F) :
    rsBaseAccept S d answers ↔
      ∀ k, d ≤ k → (rsBaseInterpolate S answers).coeff k = 0 := by
  rw [rsBaseAccept_iff_degree_rsBaseInterpolate_lt, degree_lt_iff_coeff_zero]

/-- The fixed `F`-valued syndrome coefficient: the `k`-th coefficient of the `i`-th Lagrange basis
polynomial at the nodes of `S`. Depends only on `S` (and `k`, `i`), never on `answers`. -/
noncomputable def rsBaseSyndromeCoeff (S : Finset F) (k : ℕ) (i : Fin S.card) : F :=
  (Lagrange.basis (Finset.univ : Finset (Fin S.card)) (rsBaseNode S) i).coeff k

/-- Each interpolation coefficient is the fixed `F`-linear form in the answers given by the
syndrome coefficients. -/
theorem rsBaseInterpolate_coeff_eq_sum (S : Finset F) (answers : Fin S.card → F) (k : ℕ) :
    (rsBaseInterpolate S answers).coeff k =
      ∑ i : Fin S.card, answers i * rsBaseSyndromeCoeff S k i := by
  rw [rsBaseInterpolate, Lagrange.interpolate_apply, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul]
  rfl

/-- **The finite form: `rsBaseAccept` is `≤ S.card` fixed `F`-linear syndrome checks on the `≤ 64`
answers.** Together with `rsBaseInterpolate_coeff_eq_sum`, this is the standard "Reed–Solomon
codeword membership = vanishing parity checks" fact, with explicit coefficients
`rsBaseSyndromeCoeff` computable from `S`. -/
theorem rsBaseAccept_iff_forall_Ico_syndrome_eq_zero (S : Finset F) (d : ℕ)
    (answers : Fin S.card → F) :
    rsBaseAccept S d answers ↔
      ∀ k ∈ Finset.Ico d S.card, ∑ i : Fin S.card, answers i * rsBaseSyndromeCoeff S k i = 0 := by
  rw [rsBaseAccept_iff_forall_coeff_eq_zero]
  constructor
  · intro h k hk
    rw [← rsBaseInterpolate_coeff_eq_sum]
    exact h k (Finset.mem_Ico.mp hk).1
  · intro h k hk
    by_cases hkS : k < S.card
    · rw [rsBaseInterpolate_coeff_eq_sum]
      exact h k (Finset.mem_Ico.mpr ⟨hk, hkS⟩)
    · push Not at hkS
      apply Polynomial.coeff_eq_zero_of_degree_lt
      calc (rsBaseInterpolate S answers).degree <
            ((Finset.univ : Finset (Fin S.card)).card : WithBot ℕ) :=
            Lagrange.degree_interpolate_lt answers (rsBaseNode_injOn S)
        _ = (S.card : WithBot ℕ) := by rw [Finset.card_univ, Fintype.card_fin]
        _ ≤ (k : WithBot ℕ) := by exact_mod_cast hkS

/-! ## Part 2: a circuit for one constant multiplication, quasi-linear in `f`

Here `F` is `GaloisField 2 f`, presented as `𝔽₂[X]/(p)` through a generator `θ` that is a root of
the degree-`f` polynomial `p` with at most `s` nonzero coefficients, as in
`quasiLinearFieldMulCoreCircuit`. -/

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit

variable {f : ℕ}

/-- The canonical `θ`-power-basis coefficient of a `GaloisField 2 f` element: the presentation
in which the reduction step of `quasiLinearFieldMulCoreCircuit` produces its outputs (see the
conclusion of `exists_quasiLinear_reductionSharedCircuit`). -/
noncomputable def rsBaseFieldCoeffAt (hf : f ≠ 0) (θ : GaloisField 2 f)
    (hgen : Function.Surjective (Polynomial.aeval θ : Polynomial (ZMod 2) → GaloisField 2 f))
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (y : GaloisField 2 f) (i : Fin f) : ZMod 2 :=
  (Equiv.ofBijective _ (bijective_aeval_theta_degreeLT hf θ hgen p hpdeg hproot)).symm y i

/-- Pack a *known* field constant into the zero/one `GaloisField 2 k`-valued coefficient function
`quasiLinearFieldMulCoreCircuit` expects for one of its two operands (zero-padded from `f` to
`2 ^ k`). -/
noncomputable def rsBaseConstSmallFieldCoeff (hf : f ≠ 0) (θ : GaloisField 2 f)
    (hgen : Function.Surjective (Polynomial.aeval θ : Polynomial (ZMod 2) → GaloisField 2 f))
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (k : ℕ) (c : GaloisField 2 f) (n : ℕ) : GaloisField 2 k :=
  if hn : n < f then
    (if rsBaseFieldCoeffAt hf θ hgen p hpdeg hproot c ⟨n, hn⟩ = 1 then 1 else 0)
  else 0

theorem rsBaseConstSmallFieldCoeff_eq_zero_or_one (hf : f ≠ 0) (θ : GaloisField 2 f)
    (hgen : Function.Surjective (Polynomial.aeval θ : Polynomial (ZMod 2) → GaloisField 2 f))
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (k : ℕ) (c : GaloisField 2 f) (n : ℕ) :
    rsBaseConstSmallFieldCoeff hf θ hgen p hpdeg hproot k c n = 0 ∨
      rsBaseConstSmallFieldCoeff hf θ hgen p hpdeg hproot k c n = 1 := by
  unfold rsBaseConstSmallFieldCoeff
  split
  · split <;> simp
  · simp

theorem rsBaseConstSmallFieldCoeff_eq_zero_of_le (hf : f ≠ 0) (θ : GaloisField 2 f)
    (hgen : Function.Surjective (Polynomial.aeval θ : Polynomial (ZMod 2) → GaloisField 2 f))
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (k : ℕ) (c : GaloisField 2 f) (n : ℕ) (hn : f ≤ n) :
    rsBaseConstSmallFieldCoeff hf θ hgen p hpdeg hproot k c n = 0 := by
  unfold rsBaseConstSmallFieldCoeff
  rw [dite_eq_right (by omega)]

/-- A circuit on the shared `(2 ^ k) * k`-wide input tape that ignores its inputs and always
outputs the bit pattern of a *known* field constant's small-field-coefficient-vector operand
encoding. -/
noncomputable def rsBaseConstOperandCircuit (hf : f ≠ 0) (θ : GaloisField 2 f)
    (hgen : Function.Surjective (Polynomial.aeval θ : Polynomial (ZMod 2) → GaloisField 2 f))
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (k : ℕ) (hk : k ≠ 0) (c : GaloisField 2 f) :
    SharedBinaryEncoderCircuit ((2 ^ k) * k) ((2 ^ k) * k) :=
  castOutputs (Nat.mul_comm k (2 ^ k))
    (parallelFixedOutput (fun n : Fin (2 ^ k) =>
      fieldConstantSharedCircuit (galoisFieldBasis k hk) ((2 ^ k) * k)
        (rsBaseConstSmallFieldCoeff hf θ hgen p hpdeg hproot k c (n : ℕ))))

theorem rsBaseConstOperandCircuit_size_le (hf : f ≠ 0) (θ : GaloisField 2 f)
    (hgen : Function.Surjective (Polynomial.aeval θ : Polynomial (ZMod 2) → GaloisField 2 f))
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (k : ℕ) (hk : k ≠ 0) (c : GaloisField 2 f) :
    (rsBaseConstOperandCircuit hf θ hgen p hpdeg hproot k hk c).size ≤ (2 ^ k) * k := by
  rw [rsBaseConstOperandCircuit, castOutputs_size]
  exact parallelFixedOutput_size_le _ k
    (fun n => fieldConstantSharedCircuit_size_le (galoisFieldBasis k hk) ((2 ^ k) * k) _)

/-- Output bit `(n, j)` of `rsBaseConstOperandCircuit` (indexed through `finProdFinEquiv`) is bit
`j` of the basis encoding of the `n`-th packed coefficient `rsBaseConstSmallFieldCoeff … c n`. -/
theorem rsBaseConstOperandCircuit_eval_apply (hf : f ≠ 0) (θ : GaloisField 2 f)
    (hgen : Function.Surjective (Polynomial.aeval θ : Polynomial (ZMod 2) → GaloisField 2 f))
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (k : ℕ) (hk : k ≠ 0) (c : GaloisField 2 f) (w : Fin ((2 ^ k) * k) → Bool)
    (n : Fin (2 ^ k)) (j : Fin k) :
    (rsBaseConstOperandCircuit hf θ hgen p hpdeg hproot k hk c).evalOutputs w
        (finProdFinEquiv (n, j)) =
      fieldBasisBitsEquiv (galoisFieldBasis k hk)
        (rsBaseConstSmallFieldCoeff hf θ hgen p hpdeg hproot k c (n : ℕ)) j := by
  rw [rsBaseConstOperandCircuit, castOutputs_evalOutputs]
  dsimp only
  have hidx : Fin.cast (Nat.mul_comm k (2 ^ k)).symm (finProdFinEquiv (n, j)) =
      parallelFixedOutputIndex n j := by
    apply Fin.ext
    simp [finProdFinEquiv, parallelFixedOutputIndex]
    ring
  rw [hidx, parallelFixedOutput_evalOutputs_apply, fieldConstantSharedCircuit_eval]

/-- **`rsBaseConstOperandCircuit` emits the constant**: it ignores its input `w` and outputs the
packed small-field-coefficient encoding of `c`. -/
theorem rsBaseConstOperandCircuit_eval (hf : f ≠ 0) (θ : GaloisField 2 f)
    (hgen : Function.Surjective (Polynomial.aeval θ : Polynomial (ZMod 2) → GaloisField 2 f))
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (k : ℕ) (hk : k ≠ 0) (c : GaloisField 2 f) (w : Fin ((2 ^ k) * k) → Bool) :
    (rsBaseConstOperandCircuit hf θ hgen p hpdeg hproot k hk c).evalOutputs w =
      additiveEncodedFieldBlock (fieldBasisBitsEquiv (galoisFieldBasis k hk))
        (fun n : Fin (2 ^ k) => rsBaseConstSmallFieldCoeff hf θ hgen p hpdeg hproot k c (n : ℕ)) := by
  funext q
  have hp : finProdFinEquiv ((finProdFinEquiv.symm q).1, (finProdFinEquiv.symm q).2) = q :=
    Equiv.apply_symm_apply finProdFinEquiv q
  rw [← hp]
  simpa [additiveEncodedFieldBlock] using
    rsBaseConstOperandCircuit_eval_apply hf θ hgen p hpdeg hproot k hk c w
      (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2

open Classical in
/-- **The packed constant coefficients of `c` reconstruct `c`**: for `f ≤ 2 ^ k`, evaluating at `θ`
the `𝔽₂`-polynomial whose coefficients are `rsBaseConstSmallFieldCoeff … c n` gives back `c`.
This follows from the power-basis bijection `bijective_aeval_theta_degreeLT` that defines
`rsBaseFieldCoeffAt`. -/
theorem aeval_zmod2PolyOfSmallFieldBits_rsBaseConstSmallFieldCoeff (hf : f ≠ 0) (θ : GaloisField 2 f)
    (hgen : Function.Surjective (Polynomial.aeval θ : Polynomial (ZMod 2) → GaloisField 2 f))
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (k : ℕ) (h2fk : f ≤ 2 ^ k) (c : GaloisField 2 f) :
    Polynomial.aeval θ
        (zmod2PolyOfSmallFieldBits
          (fun n => rsBaseConstSmallFieldCoeff hf θ hgen p hpdeg hproot k c n) (2 ^ k)) =
      c := by
  have hpoly :
      zmod2PolyOfSmallFieldBits
          (fun n => rsBaseConstSmallFieldCoeff hf θ hgen p hpdeg hproot k c n) (2 ^ k) =
        ∑ i : Fin f, Polynomial.C (rsBaseFieldCoeffAt hf θ hgen p hpdeg hproot c i) *
          Polynomial.X ^ (i : ℕ) := by
    rw [zmod2PolyOfSmallFieldBits]
    have hsub : Finset.range f ⊆ Finset.range (2 ^ k) :=
      Finset.range_subset.mpr (fun x hx => Finset.mem_range.mpr (by omega))
    rw [← Finset.sum_subset hsub (fun n _ hnf => by
      have hn : f ≤ n := by simpa [Finset.mem_range, not_lt] using hnf
      rw [rsBaseConstSmallFieldCoeff_eq_zero_of_le hf θ hgen p hpdeg hproot k c n hn]
      simp)]
    rw [← Fin.sum_univ_eq_sum_range
      (fun n => Polynomial.C
        (if rsBaseConstSmallFieldCoeff hf θ hgen p hpdeg hproot k c n = 1 then (1 : ZMod 2) else 0) *
          Polynomial.X ^ n) f]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hval : rsBaseConstSmallFieldCoeff hf θ hgen p hpdeg hproot k c (i : ℕ) =
        (if rsBaseFieldCoeffAt hf θ hgen p hpdeg hproot c i = 1 then (1 : GaloisField 2 k)
          else 0) := by
      unfold rsBaseConstSmallFieldCoeff
      rw [dite_eq_left i.isLt]
    rw [hval]
    have hzmod2 : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
    by_cases hbit : rsBaseFieldCoeffAt hf θ hgen p hpdeg hproot c i = 1
    · simp [hbit]
    · simp [hzmod2 _ hbit]
  rw [hpoly]
  exact Equiv.apply_symm_apply
    (Equiv.ofBijective _ (bijective_aeval_theta_degreeLT hf θ hgen p hpdeg hproot)) c

/-- **Quasi-linear multiplication of a *variable* field element by a *known* field constant `c`.**
Built by hard-wiring one operand of `quasiLinearFieldMulCoreCircuit` to `c`'s bit pattern; the
other operand is read from the packed `(2 ^ k) * k`-bit input. Its size is that circuit's
quasi-linear-in-`f` bound plus `(2 ^ k) * k` for the constant
(`rsBaseConstMulSharedCircuit_size_le`; here `f ≤ 2 ^ k`). -/
noncomputable def rsBaseConstMulSharedCircuit (hf : f ≠ 0) (k : ℕ) (hk : k ≠ 0) (hfk : 2 * f ≤ 2 ^ k + 1)
    (θ : GaloisField 2 f)
    (hgen : Function.Surjective (Polynomial.aeval θ : Polynomial (ZMod 2) → GaloisField 2 f))
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s) (c : GaloisField 2 f) :
    SharedBinaryEncoderCircuit ((2 ^ k) * k) f :=
  compose
    (parallel (rsBaseConstOperandCircuit hf θ hgen p hpdeg hproot k hk c) (wireCircuit id))
    (quasiLinearFieldMulCoreCircuit f k hf hk hfk θ p hpdeg hproot s hsparse)

theorem rsBaseConstMulSharedCircuit_size_le (hf : f ≠ 0) (k : ℕ) (hk : k ≠ 0) (hfk : 2 * f ≤ 2 ^ k + 1)
    (θ : GaloisField 2 f)
    (hgen : Function.Surjective (Polynomial.aeval θ : Polynomial (ZMod 2) → GaloisField 2 f))
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s) (c : GaloisField 2 f) :
    (rsBaseConstMulSharedCircuit hf k hk hfk θ hgen p hpdeg hproot s hsparse c).size ≤
      (2 ^ k) * k +
        (2 * ((2 ^ k * (k + 1) ^ 2) * (k * (k + k)) + k * (2 ^ k) * ((k + k) * (k + k))) +
          (2 ^ k * (k * k + k * (k * k))) +
          k * (2 ^ k) * ((k + k) * (k + k)) +
          (2 ^ k * (k + 1) ^ 2) * (k * (k + k)) +
          (2 ^ k) * (s + 1) * 2) := by
  rw [rsBaseConstMulSharedCircuit, compose_size, parallel_size, wireCircuit_size, Nat.add_zero]
  exact Nat.add_le_add (rsBaseConstOperandCircuit_size_le hf θ hgen p hpdeg hproot k hk c)
    (quasiLinearFieldMulCoreCircuit_size_le f k hf hk hfk θ p hpdeg hproot s hsparse)

/-- **Correctness of `rsBaseConstMulSharedCircuit`.** If the packed variable operand has `0`/`1`
coefficients `coeff n` vanishing for `n ≥ f`, the circuit outputs the `θ`-power-basis coefficients
of `c * x`, where `x` is the field element those coefficients represent. The vanishing hypothesis
`hbound` is the one `quasiLinearFieldMulCoreCircuit_eval` imposes on both operands. -/
theorem rsBaseConstMulSharedCircuit_eval (hf : f ≠ 0) (k : ℕ) (hk : k ≠ 0) (hfk : 2 * f ≤ 2 ^ k + 1)
    (θ : GaloisField 2 f)
    (hgen : Function.Surjective (Polynomial.aeval θ : Polynomial (ZMod 2) → GaloisField 2 f))
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s) (c : GaloisField 2 f)
    (coeff : ℕ → GaloisField 2 k) (hcoeff : ∀ n, coeff n = 0 ∨ coeff n = 1)
    (hbound : ∀ n, f ≤ n → coeff n = 0) :
    (rsBaseConstMulSharedCircuit hf k hk hfk θ hgen p hpdeg hproot s hsparse c).evalOutputs
        (additiveEncodedFieldBlock (fieldBasisBitsEquiv (galoisFieldBasis k hk))
          (fun n : Fin (2 ^ k) => coeff n)) =
      fun i => decide (rsBaseFieldCoeffAt hf θ hgen p hpdeg hproot
        (c * Polynomial.aeval θ (zmod2PolyOfSmallFieldBits coeff (2 ^ k))) i = 1) := by
  classical
  rw [rsBaseConstMulSharedCircuit, compose_evalOutputs, parallel_evalOutputs,
    rsBaseConstOperandCircuit_eval, wireCircuit_evalOutputs]
  have hcore := quasiLinearFieldMulCoreCircuit_eval f k hf hk hfk θ p hpdeg hproot s hsparse
    (fun n => rsBaseConstSmallFieldCoeff hf θ hgen p hpdeg hproot k c n) coeff
    (fun n => rsBaseConstSmallFieldCoeff_eq_zero_or_one hf θ hgen p hpdeg hproot k c n)
    hcoeff
    (fun n hn => rsBaseConstSmallFieldCoeff_eq_zero_of_le hf θ hgen p hpdeg hproot k c n hn)
    hbound
  rw [aeval_zmod2PolyOfSmallFieldBits_rsBaseConstSmallFieldCoeff hf θ hgen p hpdeg hproot k
    (by omega) c] at hcore
  set OUT := (quasiLinearFieldMulCoreCircuit f k hf hk hfk θ p hpdeg hproot s hsparse).evalOutputs
    (Fin.append
      (additiveEncodedFieldBlock (fieldBasisBitsEquiv (galoisFieldBasis k hk))
        (fun n : Fin (2 ^ k) => rsBaseConstSmallFieldCoeff hf θ hgen p hpdeg hproot k c (n : ℕ)))
      (additiveEncodedFieldBlock (fieldBasisBitsEquiv (galoisFieldBasis k hk))
        (fun n : Fin (2 ^ k) => coeff n))) with hOUTdef
  set bij := Equiv.ofBijective _ (bijective_aeval_theta_degreeLT hf θ hgen p hpdeg hproot) with hbijdef
  have hbijw : bij (fun i : Fin f => if OUT i then (1 : ZMod 2) else 0) =
      c * Polynomial.aeval θ (zmod2PolyOfSmallFieldBits coeff (2 ^ k)) := by
    rw [hbijdef, Equiv.ofBijective_apply]
    exact hcore.symm
  have hw : (fun i : Fin f => if OUT i then (1 : ZMod 2) else 0) =
      bij.symm (c * Polynomial.aeval θ (zmod2PolyOfSmallFieldBits coeff (2 ^ k))) := by
    rw [← hbijw, Equiv.symm_apply_apply]
  show OUT = _
  funext i
  have hi := congrFun hw i
  have hrs : bij.symm (c * Polynomial.aeval θ (zmod2PolyOfSmallFieldBits coeff (2 ^ k))) i =
      rsBaseFieldCoeffAt hf θ hgen p hpdeg hproot
        (c * Polynomial.aeval θ (zmod2PolyOfSmallFieldBits coeff (2 ^ k))) i := by
    rw [hbijdef, rsBaseFieldCoeffAt]
  rw [hrs] at hi
  by_cases hbit : OUT i = true
  · simp [hbit] at hi
    simp [hbit, hi]
  · simp [hbit] at hi
    simp only [Bool.not_eq_true] at hbit
    simp [hbit, ← hi]


/-! ## Part 3: folding the constant-times-variable terms of one syndrome

The answers `answers : Fin S.card → GaloisField 2 f` arrive in the `f`-bit basis encoding, which
does not match the packed `(2 ^ k) * k`-bit input of `rsBaseConstMulSharedCircuit`. This part
therefore multiplies with `rsBaseSyndromeConstMulSharedCircuit` (in
`PCP.BGHSV05.FieldCircuit.TailEquation`), which has an `f`-bit input and output (it hard-wires the
first operand of `quasiLinearFieldMulSharedCircuit` to the `f`-bit encoding of a constant via
`fieldConstantSharedCircuit`) and is correct when the basis is the `θ`-power basis (`hbasis`). -/

/-- One term `c * answers i`, reading the `f`-bit block of `i` out of the shared `S.card * f`-wide
answer tape (the variable-selection shape of `fieldMonomialTermSharedCircuit`, specialized to a
single linear term). -/
noncomputable def rsBaseSyndromeTermSharedCircuit {arity : ℕ} (hf : f ≠ 0) (k : ℕ) (hk : k ≠ 0)
    (hfk : 2 * f ≤ 2 ^ k + 1) (θ : GaloisField 2 f)
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s)
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f)) (i : Fin arity) (c : GaloisField 2 f) :
    SharedBinaryEncoderCircuit (arity * f) f :=
  compose (fieldVariableWireCircuit arity f i)
    (rsBaseSyndromeConstMulSharedCircuit hf k hk hfk θ p hpdeg hproot s hsparse basis c)

theorem rsBaseSyndromeTermSharedCircuit_eval {arity : ℕ} (hf : f ≠ 0) (k : ℕ) (hk : k ≠ 0)
    (hfk : 2 * f ≤ 2 ^ k + 1) (θ : GaloisField 2 f)
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s)
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (hbasis : ∀ i : Fin f, basis i = θ ^ (i : ℕ)) (i : Fin arity) (c : GaloisField 2 f)
    (x : Fin arity → GaloisField 2 f) :
    (rsBaseSyndromeTermSharedCircuit hf k hk hfk θ p hpdeg hproot s hsparse basis i c).evalOutputs
        (fun q => fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm q).1)
          (finProdFinEquiv.symm q).2) =
      fieldBasisBitsEquiv basis (c * x i) := by
  rw [rsBaseSyndromeTermSharedCircuit, compose_evalOutputs, fieldVariableWireCircuit_eval]
  exact rsBaseSyndromeConstMulSharedCircuit_eval hf k hk hfk θ p hpdeg hproot s hsparse basis
    hbasis c (x i)

theorem rsBaseSyndromeTermSharedCircuit_size_le {arity : ℕ} (hf : f ≠ 0) (k : ℕ) (hk : k ≠ 0)
    (hfk : 2 * f ≤ 2 ^ k + 1) (θ : GaloisField 2 f)
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s)
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f)) (i : Fin arity) (c : GaloisField 2 f) :
    (rsBaseSyndromeTermSharedCircuit hf k hk hfk θ p hpdeg hproot s hsparse basis i c).size ≤
      f + qlMulBound k s := by
  rw [rsBaseSyndromeTermSharedCircuit, compose_size, fieldVariableWireCircuit, wireCircuit_size,
    Nat.zero_add]
  exact rsBaseSyndromeConstMulSharedCircuit_size_le hf k hk hfk θ p hpdeg hproot s hsparse
    basis c

/-- The circuit computing `∑ (i, c) ∈ terms, c * x i` from the `f`-bit encodings of
`x : Fin arity → GaloisField 2 f`: one quasi-linear constant multiplication
(`rsBaseSyndromeTermSharedCircuit`) per term and one `O(f)` addition (`rsBaseAddSharedCircuit`)
per term, instead of the `O(f²)` `fieldAddConstMulSharedCircuit`. -/
noncomputable def rsBaseSyndromeSumListSharedCircuit {arity : ℕ} (hf : f ≠ 0) (k : ℕ) (hk : k ≠ 0)
    (hfk : 2 * f ≤ 2 ^ k + 1) (θ : GaloisField 2 f)
    (hgen : Function.Surjective (Polynomial.aeval θ : Polynomial (ZMod 2) → GaloisField 2 f))
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s)
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f)) :
    List (Fin arity × GaloisField 2 f) → SharedBinaryEncoderCircuit (arity * f) f
  | [] => fieldConstantSharedCircuit basis (arity * f) 0
  | ic :: rest =>
      compose
        (parallel
          (rsBaseSyndromeTermSharedCircuit hf k hk hfk θ p hpdeg hproot s hsparse basis
            ic.1 ic.2)
          (rsBaseSyndromeSumListSharedCircuit hf k hk hfk θ hgen p hpdeg hproot s hsparse basis
            rest))
        (rsBaseAddSharedCircuit f)

theorem rsBaseSyndromeSumListSharedCircuit_eval {arity : ℕ} (hf : f ≠ 0) (k : ℕ) (hk : k ≠ 0)
    (hfk : 2 * f ≤ 2 ^ k + 1) (θ : GaloisField 2 f)
    (hgen : Function.Surjective (Polynomial.aeval θ : Polynomial (ZMod 2) → GaloisField 2 f))
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s)
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (hbasis : ∀ i : Fin f, basis i = θ ^ (i : ℕ))
    (terms : List (Fin arity × GaloisField 2 f)) (x : Fin arity → GaloisField 2 f) :
    (rsBaseSyndromeSumListSharedCircuit hf k hk hfk θ hgen p hpdeg hproot s hsparse basis
        terms).evalOutputs
        (fun q => fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm q).1)
          (finProdFinEquiv.symm q).2) =
      fieldBasisBitsEquiv basis (terms.map (fun ic => ic.2 * x ic.1)).sum := by
  induction terms with
  | nil =>
      rw [rsBaseSyndromeSumListSharedCircuit]
      simpa using fieldConstantSharedCircuit_eval basis (arity * f) 0
        (fun q => fieldBasisBitsEquiv basis (x (finProdFinEquiv.symm q).1)
          (finProdFinEquiv.symm q).2)
  | cons ic rest ih =>
      rw [rsBaseSyndromeSumListSharedCircuit, compose_evalOutputs, parallel_evalOutputs,
        rsBaseSyndromeTermSharedCircuit_eval hf k hk hfk θ p hpdeg hproot s hsparse basis
          hbasis, ih]
      rw [rsBaseAddSharedCircuit_eval_field]
      simp

theorem rsBaseSyndromeSumListSharedCircuit_size_le {arity : ℕ} (hf : f ≠ 0) (k : ℕ) (hk : k ≠ 0)
    (hfk : 2 * f ≤ 2 ^ k + 1) (θ : GaloisField 2 f)
    (hgen : Function.Surjective (Polynomial.aeval θ : Polynomial (ZMod 2) → GaloisField 2 f))
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s)
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (terms : List (Fin arity × GaloisField 2 f)) :
    (rsBaseSyndromeSumListSharedCircuit hf k hk hfk θ hgen p hpdeg hproot s hsparse basis
        terms).size ≤
      f + terms.length * (f + qlMulBound k s + f) := by
  induction terms with
  | nil =>
      rw [rsBaseSyndromeSumListSharedCircuit]
      simpa using fieldConstantSharedCircuit_size_le basis (arity * f) 0
  | cons ic rest ih =>
      rw [rsBaseSyndromeSumListSharedCircuit, compose_size, parallel_size]
      have hterm := rsBaseSyndromeTermSharedCircuit_size_le hf k hk hfk θ p hpdeg hproot s
        hsparse basis ic.1 ic.2
      have hadd := rsBaseAddSharedCircuit_size_le f
      have hlen : ((ic :: rest).length : ℕ) = rest.length + 1 := rfl
      calc
        (rsBaseSyndromeTermSharedCircuit hf k hk hfk θ p hpdeg hproot s hsparse basis ic.1
              ic.2).size +
            (rsBaseSyndromeSumListSharedCircuit hf k hk hfk θ hgen p hpdeg hproot s hsparse basis
              rest).size +
            (rsBaseAddSharedCircuit f).size ≤
            (f + qlMulBound k s) + (f + rest.length * (f + qlMulBound k s + f)) + f := by omega
        _ = f + (ic :: rest).length * (f + qlMulBound k s + f) := by rw [hlen]; ring

/-! ## Part 4: all syndromes in parallel, and the final decision

Built from `rsBaseSyndromeSumListSharedCircuit` (Part 3) and
`indexedAllFalseDecisionSharedCircuit` (from `PCP.BGHSV05.PhysicalCircuit.Equality`). -/

/-- Ranging over `d + j` for `j : Fin (n - d)` is the same as ranging over `Finset.Ico d n`, also
when `d ≥ n` (both sides are vacuous, since `n - d = 0` and `Finset.Ico d n = ∅`). -/
theorem forall_fin_sub_iff_forall_mem_Ico {n d : ℕ} (Q : ℕ → Prop) :
    (∀ j : Fin (n - d), Q (d + (j : ℕ))) ↔ ∀ k ∈ Finset.Ico d n, Q k := by
  constructor
  · intro h k hk
    rw [Finset.mem_Ico] at hk
    have hj : k - d < n - d := by omega
    have hQ := h ⟨k - d, hj⟩
    rwa [show d + (k - d) = k by omega] at hQ
  · intro h j
    exact h (d + (j : ℕ)) (Finset.mem_Ico.mpr (by have := j.isLt; omega))

/-- The circuit computing the `f`-bit encoding of one Reed–Solomon syndrome,
`∑ i, answers i * rsBaseSyndromeCoeff S kIdx i`, from the `S.card` answers, via
`rsBaseSyndromeSumListSharedCircuit`. -/
noncomputable def rsBaseSyndromeSharedCircuit (hf : f ≠ 0) (k : ℕ) (hk : k ≠ 0)
    (hfk : 2 * f ≤ 2 ^ k + 1) (θ : GaloisField 2 f)
    (hgen : Function.Surjective (Polynomial.aeval θ : Polynomial (ZMod 2) → GaloisField 2 f))
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s)
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (S : Finset (GaloisField 2 f)) (kIdx : ℕ) :
    SharedBinaryEncoderCircuit (S.card * f) f :=
  rsBaseSyndromeSumListSharedCircuit hf k hk hfk θ hgen p hpdeg hproot s hsparse basis
    (List.ofFn (fun i : Fin S.card => (i, rsBaseSyndromeCoeff S kIdx i)))

theorem rsBaseSyndromeSharedCircuit_eval (hf : f ≠ 0) (k : ℕ) (hk : k ≠ 0)
    (hfk : 2 * f ≤ 2 ^ k + 1) (θ : GaloisField 2 f)
    (hgen : Function.Surjective (Polynomial.aeval θ : Polynomial (ZMod 2) → GaloisField 2 f))
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s)
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (hbasis : ∀ i : Fin f, basis i = θ ^ (i : ℕ))
    (S : Finset (GaloisField 2 f)) (kIdx : ℕ) (answers : Fin S.card → GaloisField 2 f) :
    (rsBaseSyndromeSharedCircuit hf k hk hfk θ hgen p hpdeg hproot s hsparse basis S
        kIdx).evalOutputs
        (fun q => fieldBasisBitsEquiv basis (answers (finProdFinEquiv.symm q).1)
          (finProdFinEquiv.symm q).2) =
      fieldBasisBitsEquiv basis (∑ i : Fin S.card, answers i * rsBaseSyndromeCoeff S kIdx i) := by
  rw [rsBaseSyndromeSharedCircuit,
    rsBaseSyndromeSumListSharedCircuit_eval hf k hk hfk θ hgen p hpdeg hproot s hsparse basis
      hbasis]
  congr 1
  simp only [List.map_ofFn, Function.comp_def, List.sum_ofFn]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Every syndrome for `k ∈ Finset.Ico d S.card`, laid out as a `parallelFixedOutput` family
indexed by `Fin (S.card - d)` (via `k = d + j`), giving one combined `f * (S.card - d)`-wide
output. -/
noncomputable def rsBaseAllSyndromesSharedCircuit (hf : f ≠ 0) (k : ℕ) (hk : k ≠ 0)
    (hfk : 2 * f ≤ 2 ^ k + 1) (θ : GaloisField 2 f)
    (hgen : Function.Surjective (Polynomial.aeval θ : Polynomial (ZMod 2) → GaloisField 2 f))
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s)
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (S : Finset (GaloisField 2 f)) (d : ℕ) :
    SharedBinaryEncoderCircuit (S.card * f) (f * (S.card - d)) :=
  parallelFixedOutput (fun j : Fin (S.card - d) =>
    rsBaseSyndromeSharedCircuit hf k hk hfk θ hgen p hpdeg hproot s hsparse basis S (d + (j : ℕ)))

theorem rsBaseAllSyndromesSharedCircuit_eval_apply (hf : f ≠ 0) (k : ℕ) (hk : k ≠ 0)
    (hfk : 2 * f ≤ 2 ^ k + 1) (θ : GaloisField 2 f)
    (hgen : Function.Surjective (Polynomial.aeval θ : Polynomial (ZMod 2) → GaloisField 2 f))
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s)
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (S : Finset (GaloisField 2 f)) (d : ℕ) (w : Fin (S.card * f) → Bool)
    (j : Fin (S.card - d)) (bIdx : Fin f) :
    (rsBaseAllSyndromesSharedCircuit hf k hk hfk θ hgen p hpdeg hproot s hsparse basis S
        d).evalOutputs w (parallelFixedOutputIndex j bIdx) =
      (rsBaseSyndromeSharedCircuit hf k hk hfk θ hgen p hpdeg hproot s hsparse basis S
        (d + (j : ℕ))).evalOutputs w bIdx :=
  parallelFixedOutput_evalOutputs_apply _ w j bIdx

/-- **The base-case acceptance decision circuit**: computes every syndrome for
`kIdx ∈ Finset.Ico d S.card` (`rsBaseAllSyndromesSharedCircuit`) and outputs `true` iff all their
bits are zero. -/
noncomputable def rsBaseAcceptDecisionSharedCircuit (hf : f ≠ 0) (k : ℕ) (hk : k ≠ 0)
    (hfk : 2 * f ≤ 2 ^ k + 1) (θ : GaloisField 2 f)
    (hgen : Function.Surjective (Polynomial.aeval θ : Polynomial (ZMod 2) → GaloisField 2 f))
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s)
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (S : Finset (GaloisField 2 f)) (d : ℕ) :
    SharedBinaryEncoderCircuit (S.card * f) 1 :=
  compose (rsBaseAllSyndromesSharedCircuit hf k hk hfk θ hgen p hpdeg hproot s hsparse basis S d)
    (indexedAllFalseDecisionSharedCircuit (id : Fin (f * (S.card - d)) → Fin (f * (S.card - d))))

/-- **Correctness**: when `basis` is the `θ`-power basis, the decision circuit applied to the
basis encoding of `answers` outputs `true` iff `rsBaseAccept S d answers` holds. -/
theorem rsBaseAcceptDecisionSharedCircuit_eval_eq_true_iff (hf : f ≠ 0) (k : ℕ) (hk : k ≠ 0)
    (hfk : 2 * f ≤ 2 ^ k + 1) (θ : GaloisField 2 f)
    (hgen : Function.Surjective (Polynomial.aeval θ : Polynomial (ZMod 2) → GaloisField 2 f))
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s)
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (hbasis : ∀ i : Fin f, basis i = θ ^ (i : ℕ))
    (S : Finset (GaloisField 2 f)) (d : ℕ) (answers : Fin S.card → GaloisField 2 f) :
    (rsBaseAcceptDecisionSharedCircuit hf k hk hfk θ hgen p hpdeg hproot s hsparse basis S
        d).evalOutputs
        (fun q => fieldBasisBitsEquiv basis (answers (finProdFinEquiv.symm q).1)
          (finProdFinEquiv.symm q).2) 0 = true ↔
      rsBaseAccept S d answers := by
  rw [rsBaseAccept_iff_forall_Ico_syndrome_eq_zero, rsBaseAcceptDecisionSharedCircuit,
    compose_evalOutputs, indexedAllFalseDecisionSharedCircuit_eval_eq_true_iff]
  rw [← forall_fin_sub_iff_forall_mem_Ico
    (fun kIdx => ∑ i : Fin S.card, answers i * rsBaseSyndromeCoeff S kIdx i = 0)]
  constructor
  · intro hall j
    apply (fieldBasisBitsEquiv basis).injective
    funext bIdx
    rw [fieldBasisBitsEquiv_zero,
      ← rsBaseSyndromeSharedCircuit_eval hf k hk hfk θ hgen p hpdeg hproot s hsparse basis hbasis
        S (d + (j : ℕ)) answers,
      ← rsBaseAllSyndromesSharedCircuit_eval_apply hf k hk hfk θ hgen p hpdeg hproot s hsparse
        basis S d _ j bIdx]
    exact hall (parallelFixedOutputIndex j bIdx)
  · intro hall q
    simp only [id_eq]
    have hflt : 0 < f := Nat.pos_of_ne_zero hf
    set j : Fin (S.card - d) := ⟨(q : ℕ) / f, Nat.div_lt_of_lt_mul q.isLt⟩ with hjdef
    set bIdx : Fin f := ⟨(q : ℕ) % f, Nat.mod_lt _ hflt⟩ with hbdef
    have hq : parallelFixedOutputIndex j bIdx = q := by
      apply Fin.ext
      show f * ((q : ℕ) / f) + (q : ℕ) % f = (q : ℕ)
      exact Nat.div_add_mod (q : ℕ) f
    rw [← hq, rsBaseAllSyndromesSharedCircuit_eval_apply hf k hk hfk θ hgen p hpdeg hproot s
      hsparse basis S d _ j bIdx,
      rsBaseSyndromeSharedCircuit_eval hf k hk hfk θ hgen p hpdeg hproot s hsparse basis hbasis
        S (d + (j : ℕ)) answers, hall j]
    exact fieldBasisBitsEquiv_zero basis bIdx

/-! ## Part 5: size bounds for the base-case circuits

Size bounds for `rsBaseSyndromeSharedCircuit`, `rsBaseAllSyndromesSharedCircuit` and
`rsBaseAcceptDecisionSharedCircuit`, by composing those of their building blocks
(`rsBaseSyndromeSumListSharedCircuit_size_le`, `indexedAllFalseDecisionSharedCircuit_size_le`). -/

/-- **Size bound for one syndrome circuit**: `f + S.card * (f + qlMulBound k s + f)`, the bound of
`rsBaseSyndromeSumListSharedCircuit_size_le` for `S.card` terms. -/
theorem rsBaseSyndromeSharedCircuit_size_le (hf : f ≠ 0) (k : ℕ) (hk : k ≠ 0)
    (hfk : 2 * f ≤ 2 ^ k + 1) (θ : GaloisField 2 f)
    (hgen : Function.Surjective (Polynomial.aeval θ : Polynomial (ZMod 2) → GaloisField 2 f))
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s)
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (S : Finset (GaloisField 2 f)) (kIdx : ℕ) :
    (rsBaseSyndromeSharedCircuit hf k hk hfk θ hgen p hpdeg hproot s hsparse basis S
        kIdx).size ≤ f + S.card * (f + qlMulBound k s + f) := by
  rw [rsBaseSyndromeSharedCircuit]
  have h := rsBaseSyndromeSumListSharedCircuit_size_le hf k hk hfk θ hgen p hpdeg hproot s hsparse
    basis (List.ofFn (fun i : Fin S.card => (i, rsBaseSyndromeCoeff S kIdx i)))
  rwa [List.length_ofFn] at h

/-- **Size bound for all syndromes in parallel**: `S.card - d` copies of the per-syndrome bound. -/
theorem rsBaseAllSyndromesSharedCircuit_size_le (hf : f ≠ 0) (k : ℕ) (hk : k ≠ 0)
    (hfk : 2 * f ≤ 2 ^ k + 1) (θ : GaloisField 2 f)
    (hgen : Function.Surjective (Polynomial.aeval θ : Polynomial (ZMod 2) → GaloisField 2 f))
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s)
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (S : Finset (GaloisField 2 f)) (d : ℕ) :
    (rsBaseAllSyndromesSharedCircuit hf k hk hfk θ hgen p hpdeg hproot s hsparse basis S
        d).size ≤ (S.card - d) * (f + S.card * (f + qlMulBound k s + f)) := by
  rw [rsBaseAllSyndromesSharedCircuit]
  exact parallelFixedOutput_size_le _ _ (fun j =>
    rsBaseSyndromeSharedCircuit_size_le hf k hk hfk θ hgen p hpdeg hproot s hsparse basis S
      (d + (j : ℕ)))

/-- **Size bound for the base-case decision circuit**: the syndrome family plus the final
all-false test. The bound is quasi-linear: every factor is a multiple of `f` or of
`qlMulBound k s`, and `S.card` enters only as a bounded constant at the call site
`rsBaseAccept64`, where `S.card ≤ 64`. -/
theorem rsBaseAcceptDecisionSharedCircuit_size_le (hf : f ≠ 0) (k : ℕ) (hk : k ≠ 0)
    (hfk : 2 * f ≤ 2 ^ k + 1) (θ : GaloisField 2 f)
    (hgen : Function.Surjective (Polynomial.aeval θ : Polynomial (ZMod 2) → GaloisField 2 f))
    (p : Polynomial (ZMod 2)) (hpdeg : p.natDegree = f) (hproot : Polynomial.aeval θ p = 0)
    (s : ℕ) (hsparse : p.support.card ≤ s)
    (basis : Module.Basis (Fin f) (ZMod 2) (GaloisField 2 f))
    (S : Finset (GaloisField 2 f)) (d : ℕ) :
    (rsBaseAcceptDecisionSharedCircuit hf k hk hfk θ hgen p hpdeg hproot s hsparse basis S
        d).size ≤
      (S.card - d) * (f + S.card * (f + qlMulBound k s + f)) + (2 * (f * (S.card - d)) + 1) := by
  rw [rsBaseAcceptDecisionSharedCircuit, compose_size]
  have h1 := rsBaseAllSyndromesSharedCircuit_size_le hf k hk hfk θ hgen p hpdeg hproot s hsparse
    basis S d
  have h2 := indexedAllFalseDecisionSharedCircuit_size_le
    (id : Fin (f * (S.card - d)) → Fin (f * (S.card - d)))
  omega

end

end
end PCP.BGHSV05
