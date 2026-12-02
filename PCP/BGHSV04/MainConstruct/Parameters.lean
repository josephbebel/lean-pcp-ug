import PCP.BGHSV04.Bundle.DummyFree.Reachability
import PCP.BGHSV04.Binary.SpielmanFactor
import PCP.BGHSV04.Claim85.AGHPBinary
import PCP.BGHSV04.Claim85.InputDensity

/-!
# The parameter choices for Theorem 3.1

This file chooses every parameter of the verifier of Theorem 3.1 (the Main Construct of
Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of Proximity*) and proves the numeric
conditions they must satisfy.  The result, `exists_mainConstructVerifier`, proves
`exists_mainConstructExpectedRobust_of_sizeBound` (module `PCP.BGHSV04.MainConstruct.Assembly`),
the form of the theorem that assumes the size bound `c ≤ (γδ)³·n` that Theorem 3.1's size
hypothesis gives for `m ≥ 2`.

It instantiates `exists_uniformBundledPhysicalShort_baseBinaryPCPPVerifier` (module
`PCP.BGHSV04.Bundle.DummyFree.Uniform`), which takes a field, a `ZMod 2`-basis, a direction
sampler, the three degree parameters, `ε`, `samplingDelta`, `lambda`, `bundleBits` and the
repetition count `rep` of the input slot.  Here all are explicit functions of the circuit size
`n` and of Theorem 3.1's `δ, γ`, and each of the roughly twenty-five numeric side conditions is
proved.  The repetition count `rep` comes from the reachability theorem
`exists_rep_bundledPhysicalShortBaseRobustThreshold_ge_expectedRobustness`.  With
`B := uniformRouteDimension n` and `h := 2 ^ B` (`= Fintype.card (Fin B → ZMod 2)`):

| parameter | value | forced by |
|---|---|---|
| `F` | `GaloisField 2 (B + 14)`, i.e. `|F| = 2 ^ 14 · h` | `hroot` needs `|F| ≥ 11700 h` |
| `assignmentDegree`, `repairDegree` | `h` | `hassignmentDegree`, `hrepairDegree` |
| `constraintDegree` | `117 · h`, `117 = card ConstantGateType + 45` | `hconstraintDegree` |
| `ε` | `1/100` | `hroot` and the four algebraic terms of the threshold |
| `bundleBits` | `(B + 14) · (25 · B)` | `hcardEq` via `bundledProofAlphabet_card_eq` |
| `Y`, `direction` | the nonzero scalars, `y ↦ (fun _ => y)` | `hdir` is immediate |
| `lambda` | `1/(|F| - 1)` | `finiteFieldSmallBias_nonzeroScalarDirection` |
| `samplingDelta` | `γδ/2` | `baseInputArm_ge_expectedRobustness` |
| `rep` | from the reachability theorem | the weighting of §8.3 |

The universal constant is `mainConstructConstant`.  It exceeds `200000000`, which covers the
sampling condition `hparam` of Claim 8.5 at deviation scale `a = 648`: that condition is
equivalent to `5038848(1 + λ|F|) ≤ samplingDelta³·n`, and `λ|F| ≤ 2`, `samplingDelta³ = (γδ)³/8`,
so `(γδ)³·n ≥ 120932352` suffices.  It also exceeds `1050 / spielmanRobustFactorLowerBound`, which
covers the four algebraic proof-side terms of `bundledPhysicalShortBaseRobustThreshold` through
`baseProofBranch_ge_expectedRobustness_of_delta_le`.
-/

namespace PCP.BGHSV04
section
open PCP.MRLowDegree

open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- The one-dimensional direction sampler indexed by the nonzero field elements.  Every direction
is nonzero, which is the hypothesis `hdir` of the verifiers of §8.2 and §8.3. -/
def nonzeroScalarDirection (F : Type*) [Field F] [Fintype F] :
    {b : F // b ≠ 0} → (Fin 1 → F) := fun b _ => b.1

theorem card_nonzeroSubtype [DecidableEq F] :
    Fintype.card {b : F // b ≠ 0} = Fintype.card F - 1 := by
  simp [Fintype.card_subtype_compl]

/-- The nontrivial additive characters sum to `-1` over the nonzero field elements. -/
theorem sum_nonzero_primitiveChar [DecidableEq F] {a : F} (ha : a ≠ 0) :
    ∑ y : {b : F // b ≠ 0},
        (AddChar.FiniteField.primitiveChar_to_Complex F) (a * y.1) = -1 := by
  classical
  set ψ := AddChar.FiniteField.primitiveChar_to_Complex F with hψ
  have hall : ∑ b : F, ψ (a * b) = 0 := by
    have h := AddChar.sum_mulShift (R := F) (R' := ℂ) (ψ := ψ) a
      (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F)
    simpa [ha, mul_comm] using h
  have hsplit : ψ (a * 0) + ∑ b ∈ Finset.univ.erase (0 : F), ψ (a * b) =
      ∑ b : F, ψ (a * b) :=
    Finset.add_sum_erase (f := fun b : F => ψ (a * b)) Finset.univ (Finset.mem_univ (0 : F))
  have hsub : ∑ b ∈ Finset.univ.erase (0 : F), ψ (a * b) =
      ∑ y : {b : F // b ≠ 0}, ψ (a * y.1) := by
    refine Finset.sum_subtype _ ?_ _
    intro x
    simp
  rw [hsub, hall] at hsplit
  simp at hsplit
  linear_combination hsplit

theorem finiteFieldLinearAddChar_nonzeroScalarDirection
    (xi : Fin 1 → F) (y : {b : F // b ≠ 0}) :
    finiteFieldLinearAddChar (F := F) xi (nonzeroScalarDirection F y) =
      (AddChar.FiniteField.primitiveChar_to_Complex F) (xi 0 * y.1) := by
  change (AddChar.FiniteField.primitiveChar_to_Complex F)
      (finiteFieldDotAddMonoidHom xi (nonzeroScalarDirection F y)) = _
  congr 1
  change (∑ i : Fin 1, xi i * nonzeroScalarDirection F y i) = xi 0 * y.1
  simp [nonzeroScalarDirection]

/-- **The nonzero-scalar direction sampler is `1/(|F| - 1)`-biased.**

This is the sharpest bias attainable by a sampler all of whose directions are nonzero (a
zero-bias family would have to be uniform on `F`, hence hit `0`), and `λ · |F| ≤ 2` is exactly
what the Claim-8.5 condition `hparam` needs. -/
theorem finiteFieldSmallBias_nonzeroScalarDirection [DecidableEq F] :
    finiteFieldSmallBias (F := F) (Y := {b : F // b ≠ 0}) (m := 1)
      (nonzeroScalarDirection F) (1 / ((Fintype.card F : ℝ) - 1)) := by
  classical
  intro xi hxi
  have hxi0 : xi 0 ≠ 0 := by
    intro h
    exact hxi (funext (fun i => by rw [Subsingleton.elim i 0]; exact h))
  have hcard2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hsum := sum_nonzero_primitiveChar (F := F) hxi0
  have hcong : ∀ y : {b : F // b ≠ 0},
      finiteFieldLinearAddChar (F := F) xi (nonzeroScalarDirection F y) =
        (AddChar.FiniteField.primitiveChar_to_Complex F) (xi 0 * y.1) :=
    fun y => finiteFieldLinearAddChar_nonzeroScalarDirection xi y
  have havg : complexAvg (fun y : {b : F // b ≠ 0} =>
      finiteFieldLinearAddChar (F := F) xi (nonzeroScalarDirection F y)) =
      (-1) / ((Fintype.card {b : F // b ≠ 0} : ℕ) : ℂ) := by
    unfold complexAvg
    rw [Finset.sum_congr rfl (fun y _ => hcong y), hsum]
  rw [havg, card_nonzeroSubtype]
  have hcast : (((Fintype.card F - 1 : ℕ) : ℂ)) = (Fintype.card F : ℂ) - 1 := by
    have h1 : (1 : ℕ) ≤ Fintype.card F := by omega
    push_cast [Nat.cast_sub h1]
    ring
  rw [hcast]
  have hreal : ((Fintype.card F : ℝ) - 1) > 0 := by
    have : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hcard2
    linarith
  rw [norm_div]
  have hnormden : ‖((Fintype.card F : ℂ) - 1)‖ = (Fintype.card F : ℝ) - 1 := by
    rw [show ((Fintype.card F : ℂ) - 1) = (((Fintype.card F : ℝ) - 1 : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real]
    exact Real.norm_of_nonneg hreal.le
  rw [hnormden]
  simp

end

end
end PCP.BGHSV04

namespace PCP.BGHSV04
section

open PCP.BGHSV04.TwoIndex.StraightLineBridge
open PCP.BGHSV04.TwoIndex.FanoutCircuit

noncomputable section

/-! ### The field -/

/-- The Main Construct's field: a binary field of degree `uniformRouteDimension n + 14`, so that
`|F| = 2 ^ 14 · 2 ^ B` clears the low-degree condition `constraintDegree / |F| ≤ 1/100` with
`constraintDegree = 117 · 2 ^ B`. -/
abbrev mainConstructField (n : ℕ) : Type := GaloisField 2 (uniformRouteDimension n + 14)

noncomputable instance mainConstructFieldDecEq (n : ℕ) :
    DecidableEq (mainConstructField n) := Classical.decEq _

/-- The `ZMod 2`-basis of `mainConstructField n` from which the binary answer alphabet of the §8.2
verifier is read. -/
def mainConstructBasis (n : ℕ) :
    Module.Basis (Fin (uniformRouteDimension n + 14)) (ZMod 2) (mainConstructField n) :=
  Module.finBasisOfFinrankEq (ZMod 2) (mainConstructField n)
    (GaloisField.finrank 2 (by omega))

theorem mainConstructField_card (n : ℕ) :
    Fintype.card (mainConstructField n) = 2 ^ (uniformRouteDimension n + 14) :=
  PCP.BGHSV04.galoisField_binary_card (by omega)

theorem routeDimension_pos {n : ℕ} (hn : 0 < n) : 0 < uniformRouteDimension n := by
  have h : (1 : ℕ) < 5 * (3 * n + 19) := by omega
  exact Nat.clog_pos (by norm_num) h

theorem le_two_pow_routeDimension (n : ℕ) :
    5 * (3 * n + 19) ≤ 2 ^ uniformRouteDimension n :=
  Nat.le_pow_clog (by norm_num) _

theorem card_binaryRoute (n : ℕ) :
    Fintype.card (Fin (uniformRouteDimension n) → ZMod 2) = 2 ^ uniformRouteDimension n := by
  simp

/-! ### The universal constant -/

/-- Theorem 3.1's universal constant `c`.  It must cover the sampling condition of Claim 8.5
(`mainConstructConstant_ge_big`) and the four algebraic proof-side terms of the threshold
(`c · spielmanRobustFactor ≥ 1050`, `mainConstructConstant_mul_factor`). -/
def mainConstructConstant : ℕ :=
  200000000 + ⌈(1050 : ℝ) / spielmanRobustFactorLowerBound⌉₊

theorem mainConstructConstant_pos : 0 < mainConstructConstant := by
  unfold mainConstructConstant
  omega

/-- `200000000 ≤ mainConstructConstant`.  This covers the sampling condition `hparam` of Claim 8.5
at the deviation scale `a = 648` used throughout `PCP.BGHSV04.Claim85.RepairDensity` (see
`sizeBound_forced_of_sampling_general`): `a² · b = 419904 · 12 = 5038848`, and
`200000000 / 8 ≥ 5038848 · 3` (using `λ|F| ≤ 2`). -/
theorem mainConstructConstant_ge_big : (200000000 : ℝ) ≤ (mainConstructConstant : ℝ) := by
  unfold mainConstructConstant
  have : (200000000 : ℝ) ≤
      ((200000000 + ⌈(1050 : ℝ) / spielmanRobustFactorLowerBound⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_right 200000000 _
  exact this

theorem mainConstructConstant_ge : (20000 : ℝ) ≤ (mainConstructConstant : ℝ) :=
  le_trans (by norm_num) mainConstructConstant_ge_big

/-- The constant dominates `1050 / spielmanRobustFactor a` for every positive block size. -/
theorem mainConstructConstant_mul_factor {a : ℕ} (ha : 0 < a) :
    1050 ≤ (mainConstructConstant : ℝ) * spielmanRobustFactor a := by
  have hlb : 0 < spielmanRobustFactorLowerBound := spielmanRobustFactorLowerBound_pos
  have hfac : spielmanRobustFactorLowerBound ≤ spielmanRobustFactor a :=
    spielmanRobustFactorLowerBound_le ha
  have hceil : (1050 : ℝ) / spielmanRobustFactorLowerBound ≤
      (⌈(1050 : ℝ) / spielmanRobustFactorLowerBound⌉₊ : ℝ) := Nat.le_ceil _
  have hle : (⌈(1050 : ℝ) / spielmanRobustFactorLowerBound⌉₊ : ℝ) ≤
      (mainConstructConstant : ℝ) := by
    unfold mainConstructConstant
    exact_mod_cast Nat.le_add_left _ 200000000
  have hstep : (1050 : ℝ) / spielmanRobustFactorLowerBound ≤ (mainConstructConstant : ℝ) :=
    le_trans hceil hle
  have h1 : (1050 : ℝ) ≤ (mainConstructConstant : ℝ) * spielmanRobustFactorLowerBound := by
    rw [div_le_iff₀ hlb] at hstep
    exact hstep
  have hcpos : (0 : ℝ) ≤ (mainConstructConstant : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hfac hcpos]

/-! ### The numeric side conditions -/

/-- From the cubic size bound and `γ, δ < 1/2`, the linear bound `16c ≤ γδ·n`. -/
theorem mainConstruct_linear_sizeBound {c γ δ nR : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hn : 0 < nR)
    (h : c ≤ (γ * δ) ^ 3 * nR) : 16 * c ≤ γ * δ * nR := by
  have hu0 : 0 < γ * δ := mul_pos hγ0 hδ0
  have hu : γ * δ < 1 / 4 := by nlinarith
  have hkey : 16 * ((γ * δ) ^ 3 * nR) ≤ γ * δ * nR := by
    have hsq : (γ * δ) ^ 2 ≤ 1 / 16 := by nlinarith
    nlinarith [mul_pos hu0 hn]
  linarith

/-- The sampling hypothesis `hparam` of Claim 8.5, from the cubic size bound.  At the exact
input-location density `n/|F|` it is equivalent to `5038848 · (1 + λ|F|) ≤ samplingDelta³ · n`
(the constant `a² · b = 648² · 12` for the deviation scale `a = 648` used throughout
`PCP.BGHSV04.Claim85.RepairDensity`). -/
theorem mainConstruct_samplingParam {Fc lam sd nR : ℝ}
    (hFc : 0 < Fc) (hn : 0 < nR) (hlam : 0 ≤ lam) (hsd : 0 < sd)
    (hcube : 5038848 * (1 + lam * Fc) ≤ sd ^ 3 * nR) :
    419904 * (1 / Fc + lam) / (sd ^ 2 * (nR / Fc)) ≤ sd / 12 := by
  have hY : (0 : ℝ) < sd ^ 2 * (nR / Fc) := by positivity
  rw [div_le_div_iff₀ hY (by norm_num : (0:ℝ) < 12)]
  have hmul : 419904 * (1 / Fc + lam) * 12 * Fc = 5038848 * (1 + lam * Fc) := by
    field_simp
    ring_nf
  have hrhs : sd * (sd ^ 2 * (nR / Fc)) * Fc = sd ^ 3 * nR := by
    field_simp
  have hstep : 419904 * (1 / Fc + lam) * 12 * Fc ≤ sd * (sd ^ 2 * (nR / Fc)) * Fc := by
    rw [hmul, hrhs]
    exact hcube
  exact le_of_mul_le_mul_right (by linarith) hFc

/-- The proof-side sampling hypothesis `hproof_param` of Claim 8.5. -/
theorem mainConstruct_proofParam {Fc lam sd : ℝ}
    (h : 432 * (1 / Fc + lam) ≤ sd) :
    (1 / Fc + lam) * (1 / 4 : ℝ) / (1 / 12 : ℝ) ^ (2 : ℕ) ≤ sd / 12 := by
  have hrw : (1 / Fc + lam) * (1 / 4 : ℝ) / (1 / 12 : ℝ) ^ (2 : ℕ) = 36 * (1 / Fc + lam) := by
    norm_num
    ring
  rw [hrw]
  linarith

/-- `λ = 1/(|F| - 1)` satisfies `λ · |F| ≤ 2` as soon as `|F| ≥ 2`. -/
theorem nonzeroBias_mul_card_le {Fc : ℝ} (hFc : 2 ≤ Fc) :
    (1 / (Fc - 1)) * Fc ≤ 2 := by
  have h1 : (0 : ℝ) < Fc - 1 := by linarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h1]
  linarith

/-- `λ = 1/(|F| - 1)` satisfies `1/|F| + λ ≤ 3/|F|` as soon as `|F| ≥ 2`. -/

theorem nonzeroBias_add_le {Fc : ℝ} (hFc : 2 ≤ Fc) :
    1 / Fc + 1 / (Fc - 1) ≤ 3 / Fc := by
  have h0 : (0 : ℝ) < Fc := by linarith
  have h1 : (0 : ℝ) < Fc - 1 := by linarith
  rw [div_add_div _ _ (ne_of_gt h0) (ne_of_gt h1), div_le_div_iff₀ (by positivity) h0]
  nlinarith

/-- `λ = 1/(|F| - 1)` is positive. -/
theorem nonzeroBias_pos {Fc : ℝ} (hFc : 2 ≤ Fc) : 0 < 1 / (Fc - 1) := by
  have h1 : (0 : ℝ) < Fc - 1 := by linarith
  positivity

/-- The side condition `hcAlg` of
`exists_rep_bundledPhysicalShortBaseRobustThreshold_ge_expectedRobustness`, at `ε = 1/100`. -/
theorem mainConstruct_cAlg {C fac : ℝ} (h : 1050 ≤ C * fac) :
    (12 : ℝ) ≤ C * fac * (8 * (1 / 100 : ℝ) / 7) := by linarith

/-- The side condition `hcArm` of
`exists_rep_bundledPhysicalShortBaseRobustThreshold_ge_expectedRobustness`. -/
theorem mainConstruct_cArm {C fac : ℝ} (h : 1050 ≤ C * fac) :
    (12 : ℝ) ≤ C * fac * (1 / 28 : ℝ) := by linarith

/-- The cubic size bound, scaled to the sampling parameter `samplingDelta = γδ/2`. -/
theorem mainConstruct_cubeBound {u lamF nR : ℝ} (hlamF : lamF ≤ 2)
    (h : 200000000 ≤ u ^ 3 * nR) : 5038848 * (1 + lamF) ≤ (u / 2) ^ 3 * nR := by
  nlinarith

/-- The linear size bound at a universal constant `C ≥ 20000`. -/
theorem mainConstruct_linear20000 {C u nR : ℝ} (h1 : 16 * C ≤ u * nR) (h2 : 20000 ≤ C) :
    320000 ≤ u * nR := by linarith

/-- `γδ · |F| ≥ 2592`, which is what the proof-side sampling condition `hproof_param` needs. -/
theorem mainConstruct_prodKey {u nR Fc : ℝ} (hu : 0 < u) (h1 : 320000 ≤ u * nR)
    (h2 : 245760 * nR ≤ Fc) : 2592 ≤ u * Fc := by
  nlinarith [mul_le_mul_of_nonneg_left h2 hu.le]

/-- The proof-side sampling bound `432(1/|F| + λ) ≤ γδ/2`, from `γδ · |F| ≥ 2592` and
`1/|F| + λ ≤ 3/|F|`. -/
theorem mainConstruct_proofParamBound {Fc lam u : ℝ} (hFc : 0 < Fc)
    (hb : 1 / Fc + lam ≤ 3 / Fc) (h : 2592 ≤ u * Fc) :
    432 * (1 / Fc + lam) ≤ u / 2 := by
  have hstep : 432 * (3 / Fc) ≤ u / 2 := by
    rw [show (432 : ℝ) * (3 / Fc) = 1296 / Fc by ring, div_le_iff₀ hFc]
    linarith
  linarith

/-- The low-degree condition `constraintDegree / |F| ≤ ε` at `constraintDegree = 117 h`,
`|F| = 16384 h` and `ε = 1/100`. -/
theorem mainConstruct_rootBound {P : ℝ} (hP : 1 ≤ P) : 117 * P / (16384 * P) ≤ 1 / 100 := by
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- The repair-degree condition `(repairDegree + 1)/|F| ≤ 1/6` of Claim 8.5. -/
theorem mainConstruct_degreeBound {P : ℝ} (hP : 1 ≤ P) : (P + 1) / (16384 * P) ≤ 1 / 6 := by
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- The sampling parameter is below the proximity parameter. -/
theorem mainConstruct_sd_lt {γ δ : ℝ} (hδ0 : 0 < δ) (hγ1 : γ < 1 / 2) :
    γ * δ / 2 < δ := by nlinarith

/-- The expected robustness `(1 - γ/3)² δ` is at most one. -/
theorem mainConstruct_rho_le_one {γ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) : (1 - γ / 3) ^ 2 * δ ≤ 1 := by
  have h1 : (0 : ℝ) ≤ 1 - γ / 3 := by linarith
  have h2 : (1 - γ / 3) ^ 2 ≤ 1 := by nlinarith
  nlinarith


/-! ### The instantiation -/

set_option maxHeartbeats 4000000 in
/-- **Step 1 of Theorem 3.1, with every parameter chosen.**

For `n > 0`, `0 < δ, γ < 1/2`, `δ ≤ γ/c` and `c ≤ (γδ)³·n` with `c = mainConstructConstant`,
Circuit Value has a PCPP verifier with proximity parameter `δ`, base soundness `s < 1`, positive
query count, nonempty local accepting sets, and expected robustness `(1 - γ/3)² · δ`.  It is
`exists_uniformBundledPhysicalShort_baseBinaryPCPPVerifier` at the parameters tabulated in the
module docstring.  The Lemma 2.11 step of `exists_mainConstruct` starts from this verifier. -/
theorem exists_mainConstructVerifier (n : ℕ) (hn : 0 < n) (δ γ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (hδγ : δ ≤ γ / (mainConstructConstant : ℝ))
    (hsize : (mainConstructConstant : ℝ) ≤ (γ * δ) ^ 3 * (n : ℝ)) :
    ∃ (proofLen queryCount : ℕ) (Rand : Type) (_ : Fintype Rand) (_ : Nonempty Rand)
        (s : ℝ), 0 < queryCount ∧ 0 ≤ s ∧ s < 1 ∧
      ∃ V : PCPPVerifier (CircuitValueInput n) n proofLen 1 queryCount Rand
          (circuitValueLanguage n) δ s,
        (∀ (x : CircuitValueInput n) (R : Rand), Set.Nonempty
          {w : Fin queryCount → Fin (2 ^ 1) | V.toQueryVerifier.acceptLocal x R w}) ∧
          V.RobustSoundness ((1 - γ / 3) ^ 2 * δ) := by
  classical
  -- ### The size parameters
  have hBpos : 0 < uniformRouteDimension n := routeDimension_pos hn
  have hPn : 5 * (3 * n + 19) ≤ 2 ^ uniformRouteDimension n := le_two_pow_routeDimension n
  have hFP : Fintype.card (mainConstructField n) = 16384 * 2 ^ uniformRouteDimension n := by
    rw [mainConstructField_card n, pow_add]
    ring
  have hhcard : Fintype.card (Fin (uniformRouteDimension n) → ZMod 2)
      = 2 ^ uniformRouteDimension n := card_binaryRoute n
  have hFpos : (0 : ℝ) < (Fintype.card (mainConstructField n) : ℝ) := by
    have h : 0 < Fintype.card (mainConstructField n) := by omega
    exact_mod_cast h
  have hF2 : (2 : ℝ) ≤ (Fintype.card (mainConstructField n) : ℝ) := by
    have h : 2 ≤ Fintype.card (mainConstructField n) := by omega
    exact_mod_cast h
  have hFPr : (Fintype.card (mainConstructField n) : ℝ)
      = 16384 * ((2 ^ uniformRouteDimension n : ℕ) : ℝ) := by
    rw [hFP]
    push_cast
    ring
  have hPr : (1 : ℝ) ≤ (2 : ℝ) ^ uniformRouteDimension n :=
    one_le_pow₀ (by norm_num)
  -- ### The universal constant
  have hc0 : (0 : ℝ) < (mainConstructConstant : ℝ) := by
    have h := mainConstructConstant_pos
    exact_mod_cast h
  have hcge : (20000 : ℝ) ≤ (mainConstructConstant : ℝ) := mainConstructConstant_ge
  have hApos : 0 < (uniformRouteDimension n + 14) * (25 * uniformRouteDimension n) :=
    Nat.mul_pos (by omega) (by omega)
  have hfacpos : 0 < spielmanRobustFactor ((uniformRouteDimension n + 14) *
      (25 * uniformRouteDimension n)) :=
    lt_of_lt_of_le spielmanRobustFactorLowerBound_pos (spielmanRobustFactorLowerBound_le hApos)
  have hcfac : 1050 ≤ (mainConstructConstant : ℝ) *
      spielmanRobustFactor ((uniformRouteDimension n + 14) * (25 * uniformRouteDimension n)) :=
    mainConstructConstant_mul_factor hApos
  -- ### The repetition count
  have hδ1le : δ ≤ 1 := le_of_lt (lt_trans hδ1 (by norm_num))
  have hsd0 : (0 : ℝ) < γ * δ / 2 := by positivity
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlin : 16 * (mainConstructConstant : ℝ) ≤ γ * δ * (n : ℝ) :=
    mainConstruct_linear_sizeBound hγ0 hγ1 hδ0 hδ1 hnR hsize
  have hlin' : (320000 : ℝ) ≤ γ * δ * (n : ℝ) := mainConstruct_linear20000 hlin hcge
  have hhF : Fintype.card (Fin (uniformRouteDimension n) → ZMod 2) ≤
      Fintype.card (mainConstructField n) := by omega
  have hKF : n ≤ Fintype.card (mainConstructField n) := by omega
  obtain ⟨rep, hrep, hthreshold⟩ :=
    exists_rep_bundledPhysicalShortBaseRobustThreshold_ge_expectedRobustness
      n (Fintype.card (Fin (uniformRouteDimension n) → ZMod 2))
      ((uniformRouteDimension n + 14) * (25 * uniformRouteDimension n))
      (mainConstructField n)
      (ε := 1 / 100) (samplingDelta := γ * δ / 2) (δ := δ) (γ := γ)
      (c := (mainConstructConstant : ℝ))
      hhF hn hKF hγ0 hγ1 hδ0 hδ1le (by norm_num) (by norm_num) hsd0 le_rfl
      hfacpos hc0 (mainConstruct_cAlg hcfac) (mainConstruct_cArm hcfac) hδγ
  -- ### The direction sampler
  have : Nonempty {b : mainConstructField n // b ≠ 0} := by
    obtain ⟨b, hb⟩ := exists_ne (0 : mainConstructField n)
    exact ⟨⟨b, hb⟩⟩
  have hBf : uniformRouteDimension n ≤ uniformRouteDimension n + 14 := by omega
  have hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := mainConstructField n)
      (fun _ : {b : mainConstructField n // b ≠ 0} => (0 : Fin 1)),
      PCP.BGHSV04.nonzeroScalarDirection (mainConstructField n) line.1 0 ≠ 0 :=
    fun line => line.1.2
  have hlambda : (0 : ℝ) < 1 / ((Fintype.card (mainConstructField n) : ℝ) - 1) :=
    nonzeroBias_pos hF2
  -- ### The two Claim-8.5 sampling conditions
  have hbiasMul : (1 / ((Fintype.card (mainConstructField n) : ℝ) - 1)) *
      (Fintype.card (mainConstructField n) : ℝ) ≤ 2 := nonzeroBias_mul_card_le hF2
  have hcube : 5038848 * (1 + (1 / ((Fintype.card (mainConstructField n) : ℝ) - 1)) *
      (Fintype.card (mainConstructField n) : ℝ)) ≤ (γ * δ / 2) ^ 3 * (n : ℝ) :=
    mainConstruct_cubeBound hbiasMul (le_trans mainConstructConstant_ge_big hsize)
  have hparam : ∀ X : CircuitValueInput n,
      419904 * (1 / (Fintype.card (mainConstructField n) : ℝ) +
          1 / ((Fintype.card (mainConstructField n) : ℝ) - 1)) /
        ((γ * δ / 2) ^ 2 * Probability.eventProb (inputLocationEvent
          (commonTwoIndexInputPoint (mainConstructBasis n) hBf
            (uniformRouteDimension_le_self n) X))) ≤ (γ * δ / 2) / 12 := by
    intro X
    rw [commonTwoIndex_inputLocationEvent_prob (mainConstructBasis n) hBf
      (uniformRouteDimension_le_self n) X]
    exact mainConstruct_samplingParam hFpos hnR hlambda.le hsd0 hcube
  have hFge : (245760 : ℝ) * (n : ℝ) ≤ (Fintype.card (mainConstructField n) : ℝ) := by
    have hnat : 245760 * n ≤ Fintype.card (mainConstructField n) := by omega
    exact_mod_cast hnat
  have hprodkey : (2592 : ℝ) ≤ γ * δ * (Fintype.card (mainConstructField n) : ℝ) :=
    mainConstruct_prodKey (mul_pos hγ0 hδ0) hlin' hFge
  have hproof_param : (1 / (Fintype.card (mainConstructField n) : ℝ) +
      1 / ((Fintype.card (mainConstructField n) : ℝ) - 1)) * (1 / 4 : ℝ) /
        (1 / 12 : ℝ) ^ (2 : ℕ) ≤ (γ * δ / 2) / 12 :=
    mainConstruct_proofParam
      (mainConstruct_proofParamBound hFpos (nonzeroBias_add_le hF2) hprodkey)
  -- ### The degree parameters
  have h4card : Fintype.card (Fin 4 → ZMod 2) = 16 := by simp
  have hres0 : max (117 * 2 ^ uniformRouteDimension n)
      (Fintype.card (Fin 4 → ZMod 2) * 2 ^ uniformRouteDimension n) ≤
      117 * 2 ^ uniformRouteDimension n := by
    rw [h4card]
    omega
  have hres1 : max (117 * 2 ^ uniformRouteDimension n)
      (((Fintype.card ConstantGateType - 1) + 3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
        max (Fintype.card (Fin (uniformRouteDimension n) → ZMod 2))
          (max (2 ^ uniformRouteDimension n)
            (max (2 ^ uniformRouteDimension n) (2 ^ uniformRouteDimension n)))) ≤
      117 * 2 ^ uniformRouteDimension n := by
    rw [h4card, constantGateType_card_eq, hhcard]
    simp only [max_self]
    omega
  have hconstr : ∀ (_i : Fin (5 * uniformRouteDimension n)) (j b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            (1 * Fintype.card (Fin (uniformRouteDimension n) → ZMod 2))
        else
          ((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            (1 * Fintype.card (Fin (uniformRouteDimension n) → ZMod 2))) +
        (j : ℕ) * (Fintype.card (Fin (uniformRouteDimension n) → ZMod 2) - 1) ≤
        117 * 2 ^ uniformRouteDimension n := by
    intro _i j b
    have hone : 1 ≤ 2 ^ uniformRouteDimension n := Nat.one_le_two_pow
    rw [h4card, constantGateType_card_eq, hhcard]
    have hj : (j : ℕ) = 0 ∨ (j : ℕ) = 1 := by omega
    rcases hj with hj | hj <;> rw [hj] <;> split_ifs <;> omega
  -- ### The bundle alphabet and the low-degree parameters
  have hcardEq : Fintype.card (bundledProofAlphabet (mainConstructField n)
      (5 * uniformRouteDimension n) 1) =
      2 ^ ((uniformRouteDimension n + 14) * (25 * uniformRouteDimension n)) := by
    have hexp : (uniformRouteDimension n + 14) *
        (5 * uniformRouteDimension n +
          (5 * uniformRouteDimension n * 1 + 5 * uniformRouteDimension n) * 2) =
        (uniformRouteDimension n + 14) * (25 * uniformRouteDimension n) := by ring
    rw [bundledProofAlphabet_card_eq, mainConstructField_card, ← pow_mul, hexp]
  have hroot : ((117 * 2 ^ uniformRouteDimension n : ℕ) : ℝ) /
      (Fintype.card (mainConstructField n) : ℝ) ≤ 1 / 100 := by
    rw [hFPr]
    push_cast
    exact mainConstruct_rootBound hPr
  have hdegParam : ((2 ^ uniformRouteDimension n + 1 : ℕ) : ℝ) /
      (Fintype.card (mainConstructField n) : ℝ) ≤ 1 / 6 := by
    rw [hFPr]
    push_cast
    exact mainConstruct_degreeBound hPr
  -- ### The verifier
  obtain ⟨V, hV, hne⟩ :=
    exists_uniformBundledPhysicalShort_baseBinaryPCPPVerifier rep hrep
      (n := n) (f := uniformRouteDimension n + 14)
      (bundleBits := (uniformRouteDimension n + 14) * (25 * uniformRouteDimension n))
      (assignmentDegree := 2 ^ uniformRouteDimension n)
      (constraintDegree := 117 * 2 ^ uniformRouteDimension n)
      (repairDegree := 2 ^ uniformRouteDimension n)
      (ε := 1 / 100) (samplingDelta := γ * δ / 2) (inputFarDelta := δ)
      (lambda := 1 / ((Fintype.card (mainConstructField n) : ℝ) - 1))
      (rho := (1 - γ / 3) ^ 2 * δ)
      (F := mainConstructField n) (Y := {b : mainConstructField n // b ≠ 0})
      (mainConstructBasis n) (by omega) hBf (by omega) hn
      (PCP.BGHSV04.nonzeroScalarDirection (mainConstructField n))
      (fun _ => 0) hdir
      (PCP.BGHSV04.finiteFieldSmallBias_nonzeroScalarDirection) hlambda hsd0 (by norm_num)
      (mainConstruct_sd_lt hδ0 hγ1) hδ1le hdegParam (by omega) le_rfl hparam hproof_param
      hres0 hres1 (fun _ _ => 0) (fun _ _ _ _ => 0) (le_of_eq hcardEq) hcardEq hApos hroot
      (by omega) (by omega) hconstr hthreshold
  have hrhopos : (0 : ℝ) < (1 - γ / 3) ^ 2 * δ := by
    have hg : (0 : ℝ) < 1 - γ / 3 := by linarith
    positivity
  have hrhole : (1 - γ / 3) ^ 2 * δ ≤ 1 := mainConstruct_rho_le_one hδ0 hδ1 hγ0 hγ1
  refine ⟨_, _, _, inferInstance, ?_, 1 - (1 - γ / 3) ^ 2 * δ, ?_, by linarith, by linarith,
    V, hne, hV⟩
  · exact algebraicTestRandom_zero_nonempty _ (by omega)
  · exact Nat.mul_pos (Nat.factorial_pos _) (Nat.lt_of_lt_of_le hApos (Nat.le_add_right _ _))

end

end
end PCP.BGHSV04
