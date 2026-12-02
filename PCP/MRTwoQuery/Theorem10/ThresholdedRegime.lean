import PCP.MRTwoQuery.Theorem10.QuantitativeBounds

/-!
# Theorem 10 of Moshkovitz–Raz in the high-error regime, at the target error `ε`

For the high-error case of Theorem 10 of Moshkovitz and Raz (MR), "Two Query PCP with
Sub-Constant Error", `theorem10hrChoiceAssemblyData` (in
`PCP.MRTwoQuery.Theorem10.QuantitativeBounds`) gives `Theorem10AssemblyData` for the error schedule
`theorem10hrEps`, and `theorem10hrqEps_le` gives `theorem10hrEps n ≤ ε n` for `n ≥ H.N₁`. This
file restates the result at the target error `ε`, for all `n` beyond a threshold.

Soundness transfers directly, since `ValueAtMost` is monotone in the error bound. The size and
alphabet bounds of `theorem10hrChoiceAssemblyData` are stated in terms of
`inverseErrorScale (theorem10hrEps n)` and `errorLogScale (theorem10hrEps n)`; these scales are
antitone, so transferring them to `ε n` needs a lower bound on `theorem10hrEps n`. For `n ≥ H.N₁`,
`theorem10hrEps n = T14.soundnessConstant * δ n + envelope n * η n` (with `envelope` the
list-size bound `theorem10hrListMaxEnvelope`), both summands nonnegative, and the first equals
`theorem10hreC1 T14 * ε n`, where
`theorem10hreC1 T14 := T14.soundnessConstant / (2 * T14.soundnessConstant + 1) ∈ (0, 1)`. For
`n < H.N₁`, `theorem10hrEps n = 1 > theorem10hreC1 T14 * ε n`. Hence
`theorem10hreC1 T14 * ε n ≤ theorem10hrEps n` for every `n` (`theorem10hre_eps_ge_c1_mul_eps`),
which gives `inverseErrorScale (theorem10hrEps n) ≤ (1 / theorem10hreC1 T14) *
inverseErrorScale (ε n)` and, by `theorem10hrq_logMul_le_KB`,
`errorLogScale (theorem10hrEps n) ≤ theorem10hreKB T14 * errorLogScale (ε n)`.

## Main results

* `theorem10_highRegime_labelCover_reduction_eventual`: for all large `n`, every 3SAT instance `φ`
  of size `n` has Label-Cover instance data with soundness error `ε n`.
* `theorem10_highRegime_assemblyData_eventual`: the same instances, together with a sublogarithmic
  overhead and size and alphabet bounds stated in terms of `ε n`.
-/

namespace PCP.MRTwoQuery
section

open DHK Section15QueryAlignment Filter

noncomputable section

variable (T14 : Theorem14BipartiteLDRCConstruction) (ε : ℕ → ℝ)

/-!
## The fixed constant `theorem10hreC1`
-/

/-- The constant `c₁ := S / (2 * S + 1)`, where `S := T14.soundnessConstant`, so that
`S * theorem10hrChoiceDelta T14 ε n = c₁ * ε n`. -/
noncomputable def theorem10hreC1 (T14 : Theorem14BipartiteLDRCConstruction) : ℝ :=
  T14.soundnessConstant / (2 * T14.soundnessConstant + 1)

theorem theorem10hreC1_pos : 0 < theorem10hreC1 T14 :=
  div_pos T14.soundnessConstant_pos (by linarith [T14.soundnessConstant_pos])

theorem theorem10hreC1_lt_one : theorem10hreC1 T14 < 1 := by
  unfold theorem10hreC1
  rw [div_lt_one (by linarith [T14.soundnessConstant_pos])]
  linarith [T14.soundnessConstant_pos]

/-- `S * theorem10hrChoiceDelta T14 ε n = theorem10hreC1 T14 * ε n` for every `n`, where
`S := T14.soundnessConstant`. -/
theorem theorem10hre_soundnessTerm_eq (n : ℕ) :
    T14.soundnessConstant * theorem10hrChoiceDelta T14 ε n = theorem10hreC1 T14 * ε n := by
  unfold theorem10hrChoiceDelta theorem10hreC1
  ring

/-!
## The lower bound `theorem10hreC1 T14 * ε n ≤ theorem10hrEps n`
-/

variable {T7 : Theorem7LowErrorPCPFamily (theorem10hrChoiceEta T14 ε)}

/-- `theorem10hreC1 T14 * ε n ≤ theorem10hrEps n` for every `n` with `0 < ε n < 1`. For
`n ≥ H.N₁` the soundness term equals `theorem10hreC1 T14 * ε n` (`theorem10hre_soundnessTerm_eq`)
and the list-size term is nonnegative; for `n < H.N₁`, `theorem10hrEps n = 1` and both factors of
`theorem10hreC1 T14 * ε n` are less than `1`. -/
theorem theorem10hre_eps_ge_c1_mul_eps
    (H : Theorem10HighRegimeCompositionHypotheses T7 T14 (theorem10hrChoiceDelta T14 ε))
    (n : ℕ) (hεn_pos : 0 < ε n) (hεn_lt1 : ε n < 1) :
    theorem10hreC1 T14 * ε n ≤ theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n := by
  unfold theorem10hrEps
  split_ifs with hn
  · rw [← theorem10hre_soundnessTerm_eq T14 ε n]
    have hδ_pos := theorem10hrChoiceDelta_pos T14 ε n hεn_pos
    have henv_nonneg :=
      theorem10hrListMaxEnvelope_nonneg T14 (theorem10hrChoiceDelta T14 ε) n hδ_pos.le
    have hη_pos := theorem10hrChoiceEta_pos T14 ε n hεn_pos
    linarith [mul_nonneg henv_nonneg hη_pos.le]
  · have hc1_pos := theorem10hreC1_pos T14
    have hc1_lt1 := theorem10hreC1_lt_one T14
    nlinarith [mul_lt_mul_of_pos_left hεn_lt1 hc1_pos]

/-- `theorem10hrEps n` is positive for every `n` with `0 < ε n < 1`, by
`theorem10hre_eps_ge_c1_mul_eps`. -/
theorem theorem10hre_eps_pos
    (H : Theorem10HighRegimeCompositionHypotheses T7 T14 (theorem10hrChoiceDelta T14 ε))
    (n : ℕ) (hεn_pos : 0 < ε n) (hεn_lt1 : ε n < 1) :
    0 < theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n :=
  lt_of_lt_of_le (mul_pos (theorem10hreC1_pos T14) hεn_pos)
    (theorem10hre_eps_ge_c1_mul_eps T14 ε H n hεn_pos hεn_lt1)

/-!
## Comparing the error scales of `theorem10hrEps` and `ε`
-/

/-- `inverseErrorScale (theorem10hrEps n) ≤ (1 / theorem10hreC1 T14) * inverseErrorScale (ε n)` for
every `n` with `0 < ε n < 1`, by `theorem10hre_eps_ge_c1_mul_eps`. -/
theorem theorem10hre_inverseErrorScale_eps_le
    (H : Theorem10HighRegimeCompositionHypotheses T7 T14 (theorem10hrChoiceDelta T14 ε))
    (n : ℕ) (hεn_pos : 0 < ε n) (hεn_lt1 : ε n < 1) :
    PCP.inverseErrorScale (theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n) ≤
      (1 / theorem10hreC1 T14) * PCP.inverseErrorScale (ε n) := by
  have hlb := theorem10hre_eps_ge_c1_mul_eps T14 ε H n hεn_pos hεn_lt1
  have hc1_pos := theorem10hreC1_pos T14
  have ha_pos : 0 < theorem10hreC1 T14 * ε n := mul_pos hc1_pos hεn_pos
  have hstep :
      PCP.inverseErrorScale (theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n) ≤
        PCP.inverseErrorScale (theorem10hreC1 T14 * ε n) :=
    theorem10hrq_inverseErrorScale_anti ha_pos hlb
  have heq : PCP.inverseErrorScale (theorem10hreC1 T14 * ε n) =
      (1 / theorem10hreC1 T14) * PCP.inverseErrorScale (ε n) := by
    unfold PCP.inverseErrorScale
    field_simp
  rwa [heq] at hstep

/-- The constant `theorem10hreKB T14 := Real.log (1 / theorem10hreC1 T14) / Real.log 2 + 1`, with
`errorLogScale (theorem10hrEps n) ≤ theorem10hreKB T14 * errorLogScale (ε n)`
(`theorem10hre_errorLogScale_eps_le`). -/
noncomputable def theorem10hreKB (T14 : Theorem14BipartiteLDRCConstruction) : ℝ :=
  Real.log (1 / theorem10hreC1 T14) / Real.log 2 + 1

theorem theorem10hreKB_pos : 0 < theorem10hreKB T14 := by
  unfold theorem10hreKB
  have hc1_pos := theorem10hreC1_pos T14
  have hc1_lt1 := theorem10hreC1_lt_one T14
  have hA_gt1 : (1:ℝ) < 1 / theorem10hreC1 T14 := by
    rw [lt_div_iff₀ hc1_pos]; linarith
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogA : (0:ℝ) < Real.log (1 / theorem10hreC1 T14) := Real.log_pos hA_gt1
  have : (0:ℝ) ≤ Real.log (1 / theorem10hreC1 T14) / Real.log 2 := div_nonneg hlogA.le hlog2.le
  linarith

/-- `errorLogScale (theorem10hrEps n) ≤ theorem10hreKB T14 * errorLogScale (ε n)` for every `n`
with `0 < ε n < 1`, by `theorem10hre_inverseErrorScale_eps_le` and `theorem10hrq_logMul_le_KB`. -/
theorem theorem10hre_errorLogScale_eps_le
    (H : Theorem10HighRegimeCompositionHypotheses T7 T14 (theorem10hrChoiceDelta T14 ε))
    (n : ℕ) (hεn_pos : 0 < ε n) (hεn_lt1 : ε n < 1) :
    errorLogScale (theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n) ≤
      theorem10hreKB T14 * errorLogScale (ε n) := by
  unfold errorLogScale theorem10hreKB
  have hA_ge1 : (1:ℝ) ≤ 1 / theorem10hreC1 T14 := by
    rw [le_div_iff₀ (theorem10hreC1_pos T14)]
    linarith [theorem10hreC1_lt_one T14]
  have hx_pos : (0:ℝ) < PCP.inverseErrorScale (ε n) := by
    unfold PCP.inverseErrorScale; positivity
  have hbound := theorem10hre_inverseErrorScale_eps_le T14 ε H n hεn_pos hεn_lt1
  have heps_pos := theorem10hre_eps_pos T14 ε H n hεn_pos hεn_lt1
  have hy_pos : (0:ℝ) < PCP.inverseErrorScale
      (theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n) + 2 := by
    unfold PCP.inverseErrorScale
    have : (0:ℝ) < 1 / theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n :=
      div_pos one_pos heps_pos
    linarith
  calc Real.log (PCP.inverseErrorScale
        (theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n) + 2)
      ≤ Real.log (1 / theorem10hreC1 T14 * PCP.inverseErrorScale (ε n) + 2) :=
        Real.log_le_log hy_pos (by linarith [hbound])
    _ ≤ (Real.log (1 / theorem10hreC1 T14) / Real.log 2 + 1) *
          Real.log (PCP.inverseErrorScale (ε n) + 2) :=
        theorem10hrq_logMul_le_KB (1 / theorem10hreC1 T14) (PCP.inverseErrorScale (ε n))
          hA_ge1 hx_pos

/-!
## The reduction at error `ε`
-/

/-- High-error case of Theorem 10. Suppose `0 < ε n < 1` for all `n` and `c / (log n)^β ≤ ε n` for
all `n ≥ N₀`, with `0 < β < T14.α` and `c > 0`, and let `T7` be a `Theorem7LowErrorPCPFamily` for
`η := theorem10hrChoiceEta T14 ε`. Then there is `N` such that for every `n ≥ N`, every 3SAT
instance `φ` of size `n` has `Theorem10LabelCoverInstanceData φ (ε n)`. The instance is
`theorem10hrBundle`, whose soundness bound `theorem10hrEps n` is at most `ε n` by
`theorem10hrqEps_le`. -/
theorem theorem10_highRegime_labelCover_reduction_eventual
    (T14 : Theorem14BipartiteLDRCConstruction) (ε : ℕ → ℝ)
    (T7 : Theorem7LowErrorPCPFamily (theorem10hrChoiceEta T14 ε))
    {β c : ℝ} (hβ_pos : 0 < β) (hβ_small : β < T14.α) (hc_pos : 0 < c) (N₀ : ℕ)
    (hε_floor : ∀ n : ℕ, N₀ ≤ n → c / Real.log n ^ β ≤ ε n)
    (hε_pos : ∀ n, 0 < ε n) (hε_lt_one : ∀ n, ε n < 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ φ : PCP.SizedThreeSAT n,
      Nonempty (Theorem10LabelCoverInstanceData.{0} φ (ε n)) :=
  let H := theorem10hrChoiceCompositionHypotheses T14 ε T7 hβ_pos hβ_small hc_pos N₀ hε_floor
    hε_pos hε_lt_one
  ⟨H.N₁, fun n hn φ =>
    let b := theorem10hrBundle T7 T14 (theorem10hrChoiceDelta T14 ε) H n φ
    let inst : Theorem10LabelCoverInstanceData.{0} φ (ε n) :=
      { b with
        soundness := fun hunsat L =>
          le_trans (b.soundness hunsat L) (theorem10hrqEps_le T14 ε H n hn (hε_pos n)) }
    ⟨inst⟩⟩

/-!
## The reduction at error `ε`, with size and alphabet bounds

The size and alphabet bounds of `theorem10hrChoiceAssemblyData` hold for every `n ≥ 2`, and the
comparisons above convert them to bounds in terms of `ε n` for every `n`. The size bound needs no
conversion, since `size_p = 0`. Only soundness needs `n ≥ N`. -/

/-- High-error case of Theorem 10 with explicit bounds. Under the hypotheses of
`theorem10_highRegime_labelCover_reduction_eventual`, there are a threshold `N`, an overhead
`overhead ≥ 0` with `overhead n = o(logInputSize n)`, and constants `C_L > 0`, `p ≥ 0`, `C_R > 0`
such that for every `n ≥ max N 2` and every 3SAT instance `φ` of size `n` there is
`inst : Theorem10LabelCoverInstanceData φ (ε n)` with at most `n * 2 ^ (overhead n)` vertices,
log left alphabet size at most `C_L * (inverseErrorScale (ε n)) ^ p`, and log right alphabet size
at most `C_R * errorLogScale (ε n)`. -/
theorem theorem10_highRegime_assemblyData_eventual
    (T14 : Theorem14BipartiteLDRCConstruction) (ε : ℕ → ℝ)
    (T7 : Theorem7LowErrorPCPFamily (theorem10hrChoiceEta T14 ε))
    {β c : ℝ} (hβ_pos : 0 < β) (hβ_small : β < T14.α) (hc_pos : 0 < c) (N₀ : ℕ)
    (hε_floor : ∀ n : ℕ, N₀ ≤ n → c / Real.log n ^ β ≤ ε n)
    (hε_pos : ∀ n, 0 < ε n) (hε_lt_one : ∀ n, ε n < 1) :
    ∃ N : ℕ, ∃ overhead : ℕ → ℝ, (∀ n, 0 ≤ overhead n) ∧
      (∀ c' : ℝ, 0 < c' → ∃ N' : ℕ, ∀ n : ℕ, N' ≤ n → overhead n ≤ c' * PCP.logInputSize n) ∧
      ∃ leftAlphabet_C leftAlphabet_p : ℝ, 0 < leftAlphabet_C ∧ 0 ≤ leftAlphabet_p ∧
      ∃ rightAlphabet_C : ℝ, 0 < rightAlphabet_C ∧
      ∀ n : ℕ, N ≤ n → ∀ φ : PCP.SizedThreeSAT n, 2 ≤ n →
        ∃ inst : Theorem10LabelCoverInstanceData.{0} φ (ε n),
          ((@PCP.ProjectionLabelCoverMultigraph.vertexSize
              inst.A inst.B inst.Edge inst.SigmaA inst.SigmaB inst.fintypeA inst.fintypeB
              inst.graph : ℕ) : ℝ) ≤ (n : ℝ) * Real.rpow 2 (overhead n) ∧
          PCP.logNatSize (@Fintype.card inst.SigmaA inst.fintypeSigmaA) ≤
            leftAlphabet_C * Real.rpow (PCP.inverseErrorScale (ε n)) leftAlphabet_p ∧
          PCP.logNatSize (@Fintype.card inst.SigmaB inst.fintypeSigmaB) ≤
            rightAlphabet_C * errorLogScale (ε n) := by
  set H := theorem10hrChoiceCompositionHypotheses T14 ε T7 hβ_pos hβ_small hc_pos N₀ hε_floor
    hε_pos hε_lt_one with hH_def
  set A := theorem10hrChoiceAssemblyData T14 ε T7 hβ_pos hβ_small hc_pos N₀ hε_floor hε_pos
    hε_lt_one with hA_def
  have hc1_pos := theorem10hreC1_pos T14
  have hKB_pos := theorem10hreKB_pos T14
  refine ⟨H.N₁, A.overhead, A.overhead_nonneg, A.overhead_sublog,
    A.leftAlphabet_C * (1 / theorem10hreC1 T14) ^ A.leftAlphabet_p,
    A.leftAlphabet_p,
    mul_pos A.leftAlphabet_C_pos (Real.rpow_pos_of_pos (div_pos one_pos hc1_pos) _),
    A.leftAlphabet_p_nonneg,
    A.rightAlphabet_C * theorem10hreKB T14, mul_pos A.rightAlphabet_C_pos hKB_pos,
    fun n hn φ hn2 => ?_⟩
  have hεn_pos := hε_pos n
  have hεn_lt1 := hε_lt_one n
  -- The instance of `theorem10_highRegime_labelCover_reduction_eventual`, as a structure update
  -- of `A.output n φ`.
  set inst : Theorem10LabelCoverInstanceData.{0} φ (ε n) :=
    { A.output n φ with
      soundness := fun hunsat L =>
        le_trans ((A.output n φ).soundness hunsat L)
          (theorem10hrqEps_le T14 ε H n hn (hε_pos n)) } with hinst_def
  refine ⟨inst, ?_, ?_, ?_⟩
  · -- Size: `size_p = 0`, so the factor depending on the error is `1` on both sides.
    have hsize := A.size_bound n φ hn2
    have hspec : A.size_p = 0 := rfl
    have hsize_C : A.size_C = 1 := by
      rw [hA_def]
      rfl
    have hpow1 : (PCP.inverseErrorScale
        (theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n)).rpow A.size_p = 1 := by
      rw [hspec]; exact Real.rpow_zero _
    rw [hpow1, mul_one] at hsize
    rw [hsize_C] at hsize
    simpa [one_mul] using hsize
  · -- `leftAlphabet_bound`: convert via `theorem10hre_inverseErrorScale_eps_le`.
    have hleft := A.leftAlphabet_bound n φ hn2
    have hconv := theorem10hre_inverseErrorScale_eps_le T14 ε H n hεn_pos hεn_lt1
    have heps_pos := theorem10hre_eps_pos T14 ε H n hεn_pos hεn_lt1
    have hinv_theorem10hrEps_nonneg :
        (0:ℝ) ≤ PCP.inverseErrorScale
          (theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n) :=
      (div_pos one_pos heps_pos).le
    have hinv_ε_nonneg : (0:ℝ) ≤ PCP.inverseErrorScale (ε n) := (div_pos one_pos hεn_pos).le
    have hinvA_nonneg : (0:ℝ) ≤ 1 / theorem10hreC1 T14 := (div_pos one_pos hc1_pos).le
    have hconv' : PCP.inverseErrorScale
        (theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n) ^ A.leftAlphabet_p ≤
          ((1 / theorem10hreC1 T14) * PCP.inverseErrorScale (ε n)) ^ A.leftAlphabet_p :=
      Real.rpow_le_rpow hinv_theorem10hrEps_nonneg hconv A.leftAlphabet_p_nonneg
    have hpow_eq : ((1 / theorem10hreC1 T14) * PCP.inverseErrorScale (ε n)) ^ A.leftAlphabet_p
        = (1 / theorem10hreC1 T14) ^ A.leftAlphabet_p *
          PCP.inverseErrorScale (ε n) ^ A.leftAlphabet_p :=
      Real.mul_rpow hinvA_nonneg hinv_ε_nonneg
    have hC_nonneg : (0:ℝ) ≤ A.leftAlphabet_C := A.leftAlphabet_C_pos.le
    calc PCP.logNatSize (@Fintype.card (A.output n φ).SigmaA (A.output n φ).fintypeSigmaA)
        ≤ A.leftAlphabet_C * PCP.inverseErrorScale
            (theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n) ^ A.leftAlphabet_p := hleft
      _ ≤ A.leftAlphabet_C *
            (((1 / theorem10hreC1 T14) * PCP.inverseErrorScale (ε n)) ^ A.leftAlphabet_p) :=
          mul_le_mul_of_nonneg_left hconv' hC_nonneg
      _ = A.leftAlphabet_C * ((1 / theorem10hreC1 T14) ^ A.leftAlphabet_p) *
            PCP.inverseErrorScale (ε n) ^ A.leftAlphabet_p := by rw [hpow_eq]; ring
  · -- `rightAlphabet_bound`: convert via `theorem10hre_errorLogScale_eps_le`.
    have hright := A.rightAlphabet_bound n φ hn2
    have hconv := theorem10hre_errorLogScale_eps_le T14 ε H n hεn_pos hεn_lt1
    have hC_nonneg : (0:ℝ) ≤ A.rightAlphabet_C := A.rightAlphabet_C_pos.le
    calc PCP.logNatSize (@Fintype.card (A.output n φ).SigmaB (A.output n φ).fintypeSigmaB)
        ≤ A.rightAlphabet_C * errorLogScale
            (theorem10hrEps T7 T14 (theorem10hrChoiceDelta T14 ε) H n) := hright
      _ ≤ A.rightAlphabet_C * (theorem10hreKB T14 * errorLogScale (ε n)) :=
          mul_le_mul_of_nonneg_left hconv hC_nonneg
      _ = A.rightAlphabet_C * theorem10hreKB T14 * errorLogScale (ε n) := by ring

end

end
end PCP.MRTwoQuery
