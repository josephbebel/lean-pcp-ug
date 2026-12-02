import PCP.HarshaSudan.Encoded.VerifierSource.Strategies
import PCP.HarshaSudan.Encoded.VerifierSource.ContextSize
import PCP.HarshaSudan.Encoded.FrontierSourceCNF

/-!
# Completeness and soundness of the three-prover verifier on large inputs

`exists_uniform_sourceHSFullAcceptProgram` fixes the parameters of the three-prover verifier
`sourceHSFullAcceptProgram` of Harsha–Sudan, *Small PCPs with low query complexity* (§3.4), with
grid constant `C = 40` and outer field the quadratic extension (`u = 2`) of the inner field. For
every `μ > 0` it chooses a scale such that, on all sufficiently large 3SAT inputs, satisfiable
inputs have prover strategies accepted on every random string and unsatisfiable inputs are
accepted with probability at most `μ`. The numerical side conditions of Claim 12
(`sourceHSFullAcceptProgram_soundness`) are verified from the parameter schedule
`exists_eventual_routeBlockSchedule`; `routeCoefficientBoxConcentration_of_powerGap` is the
union-bound estimate among them.
-/

namespace PCP.HarshaSudan.BinaryPolynomial
open PCP.HarshaSudan UniqueGames.DKKMS Polynomial
open scoped Classical

/-- If `L ≤ mm * e < L + mm` with `0 < mm`, then `e = ⌈L / mm⌉`, written `(L + (mm - 1)) / mm`. -/
theorem routeExponent_eq_ceil (L mm e : ℕ) (hmm : 0 < mm)
    (hlo : L ≤ mm * e) (hhi : mm * e < L + mm) :
    e = (L + (mm - 1)) / mm := by
  have hdiv := Nat.div_add_mod (L + (mm-1)) mm
  have hmod := Nat.mod_lt (L + (mm-1)) hmm
  have hsub : mm - 1 + 1 = mm := by omega
  apply le_antisymm
  · by_contra h
    have hz : (L + (mm-1)) / mm + 1 ≤ e := by omega
    have hp := Nat.mul_le_mul_left mm hz
    rw [Nat.mul_add, Nat.mul_one] at hp
    omega
  · by_contra h
    have hz : e + 1 ≤ (L + (mm-1)) / mm := by omega
    have hp := Nat.mul_le_mul_left mm hz
    rw [Nat.mul_add, Nat.mul_one] at hp
    omega

/-- The union-bound estimate of Claim 12: if `L ≥ 2`, `d ≤ L ^ (scale + 3)`,
`L ^ (scale + 9 + c₁) ≤ q`, and `L` is at least `16 e² / δ²` and `8 / δ`, then the number
`q ^ ((d + 1) ^ m)` of coefficient vectors times the tail bound
`exp (-(δ/4) q ^ m (log (δ q / 4) - 1))` is less than `1`. -/
theorem routeCoefficientBoxConcentration_of_powerGap
    (L scale c₁ d m qNat : ℕ) (δ : ℝ)
    (hL : 2 ≤ L) (hδ : 0 < δ) (hm : 0 < m)
    (hd : d ≤ L ^ (scale + 3))
    (hq : L ^ (scale + 9 + c₁) ≤ qNat)
    (hlogCoeff : 16 * Real.exp 2 / δ ^ 2 ≤ (L : ℝ))
    (hboxCoeff : 8 / δ ≤ (L : ℝ)) :
    (qNat : ℝ)^((d+1)^m) *
        Real.exp (
          -((δ / 2) / 2 *
            (qNat : ℝ) ^ m) *
          (Real.log ((δ / 2) *
            (qNat : ℝ) / 2) - 1)) < 1 := by
  let q : ℝ := qNat
  have hqNat : 1 < qNat := by
    calc
      1 < L ^ (scale + 9 + c₁) :=
        Nat.one_lt_pow (by omega) (by omega)
      _ ≤ qNat := hq
  have hqReal : 1 < q := by
    dsimp [q]
    exact_mod_cast hqNat
  have hqBase : (L : ℝ) ≤ q := by
    have hLpow : L ≤ L ^ (scale + 9 + c₁) := by
      calc
        L = L ^ 1 := by simp
        _ ≤ L ^ (scale + 9 + c₁) :=
          Nat.pow_le_pow_right (by omega) (by omega)
    dsimp [q]
    exact_mod_cast hLpow.trans hq
  have hlogScale : 4 * Real.exp 2 ≤ (δ / 2) ^ 2 * q := by
    have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδ
    have hfixed : 16 * Real.exp 2 ≤ (L : ℝ) * δ ^ 2 :=
      (div_le_iff₀ hδsq).mp hlogCoeff
    have hfield : (L : ℝ) * δ ^ 2 ≤ q * δ ^ 2 :=
      mul_le_mul_of_nonneg_right hqBase hδsq.le
    nlinarith
  have hpowerPos : 0 < L ^ (scale + 3) := Nat.pow_pos (by omega)
  have hbase : d + 1 ≤ L ^ (scale + 4) := by
    calc
      d + 1 ≤ L ^ (scale + 3) + 1 := Nat.add_le_add_right hd 1
      _ ≤ 2 * L ^ (scale + 3) := by omega
      _ ≤ L * L ^ (scale + 3) :=
        Nat.mul_le_mul_right (L ^ (scale + 3)) hL
      _ = L ^ (scale + 4) := by
        simpa [Nat.mul_comm, show scale + 4 = (scale + 3) + 1 by omega] using
          (pow_succ L (scale + 3)).symm
  have hLpowm : L ≤ L ^ m := by
    calc
      L = L ^ 1 := by simp
      _ ≤ L ^ m := Nat.pow_le_pow_right (by omega) hm
  have hboxNat : L * (d + 1) ^ m < qNat ^ m := by
    calc
      L * (d + 1) ^ m ≤ L ^ m * (L ^ (scale + 4)) ^ m :=
        Nat.mul_le_mul hLpowm (Nat.pow_le_pow_left hbase m)
      _ = (L * L ^ (scale + 4)) ^ m := (Nat.mul_pow _ _ _).symm
      _ = (L ^ (scale + 5)) ^ m := by
        congr 1
        simpa [Nat.mul_comm, show scale + 5 = (scale + 4) + 1 by omega] using
          (pow_succ L (scale + 4)).symm
      _ < (L ^ (scale + 9 + c₁)) ^ m := by
        apply Nat.pow_lt_pow_left
        · exact Nat.pow_lt_pow_right (by omega) (by omega)
        · omega
      _ ≤ qNat ^ m := Nat.pow_le_pow_left hq m
  have hscaled :
      (8 / δ) * (((d + 1) ^ m : ℕ) : ℝ) <
        (qNat : ℝ) ^ m := by
    calc
      (8 / δ) * (((d + 1) ^ m : ℕ) : ℝ) ≤
          (L : ℝ) * (((d + 1) ^ m : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hboxCoeff (by positivity)
      _ < (qNat : ℝ) ^ m := by exact_mod_cast hboxNat
  have hscaledMul := mul_lt_mul_of_pos_right hscaled hδ
  have hbox :
      (((d + 1) ^ m : ℕ) : ℝ) <
        (δ / 2) * q ^ m / 4 := by
    dsimp [q]
    field_simp [hδ.ne'] at hscaledMul
    nlinarith
  have hcard : ((qNat ^ ((d+1)^m) : ℕ) : ℝ) ≤ q ^ ((d+1)^m) := by
    simp only [Nat.cast_pow, q]
    exact le_refl _
  simpa only [q, Nat.cast_pow] using
    polynomialCarrier_mul_qaryTail_lt_one
      (qNat ^ ((d+1)^m)) ((d+1)^m) m
      (δ/2) q (by positivity) hqReal hcard hlogScale hbox

/-- For every `μ > 0` and every `minScale` there are `scale ≥ max 2 minScale` and `n₀` such that,
for every encoded 3SAT input of decoded size at least `n₀` (with `C = 40`, `u = 2`): a satisfiable
input has three prover strategies that `sourceHSFullAcceptProgram` accepts on every outer random
string, and for an unsatisfiable input every three strategies are accepted with probability at
most `μ`. -/
theorem exists_uniform_sourceHSFullAcceptProgram (μ : ℝ) (hμ : 0 < μ) (minScale : ℕ := 0) :
    ∃ scale n₀ : ℕ, 2 ≤ scale ∧ minScale ≤ scale ∧
      ∀ source : List Bool,
        n₀ ≤ PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source) →
        (source ∈ frontierThreeSATLanguage →
          ∃ word : Fin 3 → List Bool →
              Answer (sourceHSAnswerWidthProgram 40 scale 2 true source).length,
            ∀ R : RandTape (sourceHSOuterRandomRuler 40 scale 2 source).length,
              sourceHSFullAcceptProgram 40 scale 2
                (wirePair source (wirePair (List.ofFn R) (List.ofFn fun i : Fin 3 => List.ofFn (word i
                  (sourceHSQuestionKeyProgram 40 scale 2 i
                    (wirePair source (List.ofFn R))))).flatten)) = [true]) ∧
        (source ∉ frontierThreeSATLanguage →
          ∀ word : Fin 3 → List Bool →
              Answer (sourceHSAnswerWidthProgram 40 scale 2 true source).length,
            Probability.eventProb
              (fun R : RandTape (sourceHSOuterRandomRuler 40 scale 2 source).length =>
                sourceHSFullAcceptProgram 40 scale 2
                  (wirePair source (wirePair (List.ofFn R) (List.ofFn fun i : Fin 3 => List.ofFn (word i
                    (sourceHSQuestionKeyProgram 40 scale 2 i
                      (wirePair source (List.ofFn R))))).flatten)) = [true]) ≤ μ) := by
  classical
  obtain ⟨c₀,c₁,hsound⟩ := sourceHSFullAcceptProgram_soundness
  let ν := min μ 1
  have hν : 0 < ν := lt_min hμ (by norm_num)
  have hν1 : ν ≤ 1 := min_le_right _ _
  have hνμ : ν ≤ μ := min_le_left _ _
  let δ := ν/8
  let κ := ν/2
  let ηcap := δ*κ/12
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by dsimp [δ]; linarith
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hηcap : 0 < ηcap := by dsimp [ηcap]; positivity
  let scale := max minScale (max (9+c₁) (max 2 ⌈1/ηcap⌉₊))
  have hscale : 2 ≤ scale := (Nat.le_max_left _ _).trans
    ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  have hminScale : minScale ≤ scale := Nat.le_max_left _ _
  have htarget : scale+9+c₁ ≤ scale*2 := by
    have := Nat.le_max_left (9+c₁) (max 2 ⌈1/ηcap⌉₊)
    have hbound : 9+c₁ ≤ scale := this.trans (Nat.le_max_right _ _)
    omega
  have hηscale : 1/ηcap ≤ (scale : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast (Nat.le_max_right 2 ⌈1/ηcap⌉₊).trans
        (Nat.le_max_right (9+c₁) (max 2 ⌈1/ηcap⌉₊)) |>.trans (Nat.le_max_right _ _))
  let R := max ((c₀ : ℝ)*(2/δ)^c₁)
    (max (16/δ^2) (max (16*Real.exp 2/δ^2)
      (max (8/δ) (max (24/(δ*κ)) (4/ν)))))
  let K := max 2066 (max scale
    (max (max 12 (2*2067*2^(scale+1)+2)) ⌈R⌉₊))
  obtain ⟨NRoute,hRoute⟩ := exists_eventual_routeBlockSchedule 40 scale (by norm_num) hscale
  refine ⟨scale,max NRoute (2^K),hscale,hminScale,?_⟩
  intro source hsource
  let n := PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)
  let L := Nat.clog 2 (40*n)
  have hN : NRoute ≤ n := (Nat.le_max_left _ _).trans hsource
  have hpow : 2^K ≤ n := (Nat.le_max_right _ _).trans hsource
  have hKL : K ≤ L := by
    calc
      K = Nat.clog 2 (2^K) := (Nat.clog_pow 2 K (by norm_num)).symm
      _ ≤ Nat.clog 2 (40*n) := Nat.clog_mono_right 2 (hpow.trans (by omega))
  have h2066 : 2066 ≤ L := (Nat.le_max_left _ _).trans hKL
  have h2049 : 2049 ≤ L := by omega
  have hscaleL : scale ≤ L :=
    (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans hKL)
  have hlarge : max 12 (2*2067*2^(scale+1)+2) ≤ L :=
    (Nat.le_max_left _ _).trans
      ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans hKL))
  have hceilR : ⌈R⌉₊ ≤ L :=
    (Nat.le_max_right _ _).trans
      ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans hKL))
  have hR : R ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceilR)
  obtain ⟨hfieldCoeff,hmeanCoeff,hlogCoeff,hboxCoeff,herrorCoeff,hoffCoeff⟩ :
      (c₀ : ℝ)*(2/δ)^c₁ ≤ L ∧ 16/δ^2 ≤ (L : ℝ) ∧
      16*Real.exp 2/δ^2 ≤ (L : ℝ) ∧ 8/δ ≤ (L : ℝ) ∧
      24/(δ*κ) ≤ (L : ℝ) ∧ 4/ν ≤ (L : ℝ) := by
    simpa only [R,max_le_iff] using hR
  obtain ⟨mm,e,hmm,hn,hL16,hmpos,hepos,hlo,hcapacity,hpad,heScale,heUpper,_⟩ :=
    hRoute n hN
  let : NeZero mm := ⟨Nat.ne_of_gt hmpos⟩
  have he := routeExponent_eq_ceil L mm e hmpos hlo hpad
  have hL : 2 ≤ L := by omega
  have hmmLe : mm ≤ L := by rw [hmm]; exact Nat.div_le_self _ _
  have hroute := innerFieldCard_le_of_blockExponent L scale e hL heUpper
  have hQ : 1 < 40*n := by omega
  have hcolor : 2049 ≤ 2^e := by
    apply h2049.trans
    apply (Nat.le_pow_clog (b := 2) (by norm_num) L).trans
    apply Nat.pow_le_pow_right (by norm_num)
    have ht : Nat.clog 2 L ≤ scale * Nat.clog 2 L := by
      nlinarith
    exact ht.trans heScale
  let m := mm+3
  let q : ℕ := 2^(e*2)
  let N := L^3
  let d := 2067*(mm+2)*2^e+(mm+3)
  let η : ℝ := (max (2066*d) (d+2^e) : ℕ) / q
  have hq : L^(scale+9+c₁) ≤ q :=
    routeOuterFieldPowerBound L scale (scale+9+c₁) e 2 heScale htarget
  have hd : d ≤ L^(scale+3) :=
    routeBundleDegree_le_budget L scale 2066 2066 mm (2^e) hlarge (le_refl _) hmmLe hroute
  have hdpos : 0 < d := by dsimp [d]; positivity
  have hh : 2^e ≤ d := by dsimp [d]; nlinarith [show 1 ≤ 2^e from Nat.one_le_two_pow]
  have hη : η ≤ ηcap :=
    routeUniformThreshold_ratio_le L scale 2066 2066 d (2^e) q c₁ ηcap
      hηcap hηscale hL hscaleL (le_refl _) (by omega) hd hh hq
  have hfield := routeTheorem11Field_of_powerGap L scale c₀ c₁ d m q δ
    hL hδ hd (by dsimp [m]; omega) hq hfieldCoeff
  have hmean := routeMeanAndJohnson_of_powerGap L scale c₁ d q δ
    hL hδ hδ1 hdpos hd hq hmeanCoeff
  have hunion := routeCoefficientBoxConcentration_of_powerGap L scale c₁ d m q δ
    hL hδ (by dsimp [m]; omega) hd hq hlogCoeff hboxCoeff
  have herror := routeSoundnessEndpoint_of_powerGap L scale c₁ d N q δ η κ
    hL hδ hκ (by dsimp [δ,κ]; linarith) hη hscaleL hd rfl hq herrorCoeff
  have hoff := routeOffGridError_of_powerGap L scale c₁ N q ν
    hL hν hscaleL rfl hq hoffCoeff
  constructor
  · exact sourceHSFullAcceptProgram_completeness 40 scale c₁ 2 source mm e
      hmm he hepos (by norm_num) hroute hQ hpad hcapacity hcolor hscale hL hlarge
      hmmLe heScale htarget heUpper
  · intro hreject word
    have hbound := hsound 40 scale 2 source mm e hmm he hepos (by norm_num) hroute
      hQ hpad hcapacity hcolor hscale hL hlarge hmmLe heScale htarget heUpper
      δ hδ hδ1 hfield hmean.1 hunion hmean.2 hreject word
    exact hbound.trans (by
      change δ+4*η/δ+4*((scale*N*d : ℕ) : ℝ)/(δ*((q : ℝ)-(N : ℝ)))+
        (scale : ℝ)*(N : ℝ)/(q : ℝ) ≤ μ
      dsimp [κ] at herror
      linarith)


/-- The scheduled Frontier context has the three-prover guarantees and the bounds used in compression. -/
theorem exists_uniform_frontierHSContext_correct (μ : ℝ) (hμ : 0 < μ) (minScale : ℕ := 0) :
    ∃ scale n₀ : ℕ, 2 ≤ scale ∧ minScale ≤ scale ∧
      ∀ source : List Bool,
        n₀ ≤ PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source) →
        0 < (sourceEProgram 40 scale (sourceSizeRuler source)).length ∧
        2 ^ (sourceEProgram 40 scale (sourceSizeRuler source)).length ≤
          (sourceCapProgram 40 scale source).length ∧
        (frontierHSControl 40 scale source).2.1 <
          2 ^ (frontierSourceModuli 40 scale 2 source).1.length ∧
        0 < (frontierHSControl 40 scale source).2.1 ∧
        Irreducible (modulus (frontierSourceModuli 40 scale 2 source).1) ∧
        (∀ tape : List Bool, (frontierHSContext 40 scale 2 source tape).length ≤
          (2*scale+120)*((sourceHSAnswerWidthProgram 40 scale 2 true source).length+1)) ∧
        let a := (sourceHSAnswerWidthProgram 40 scale 2 true source).length
        let rr := (sourceHSOuterRandomRuler 40 scale 2 source).length
        let accept := fun (R : RandTape rr) (strategy : Fin 3 → List Bool → Answer a) =>
          frontierHSContextDecision scale (frontierHSContext 40 scale 2 source (List.ofFn R))
            (List.ofFn (answerFlatten 3 a (fun i => strategy i
              (sourceHSQuestionKeyProgram 40 scale 2 i (wirePair source (List.ofFn R))))))
        (source ∈ frontierThreeSATLanguage → ∃ strategy, ∀ R, accept R strategy = true) ∧
        (source ∉ frontierThreeSATLanguage →
          ∀ strategy, Probability.eventProb (fun R => accept R strategy = true) ≤ μ) := by
  classical
  obtain ⟨c₀,c₁,hsound⟩ := sourceHSFullAcceptProgram_soundness
  let ν := min μ 1
  have hν : 0 < ν := lt_min hμ (by norm_num)
  have hν1 : ν ≤ 1 := min_le_right _ _
  have hνμ : ν ≤ μ := min_le_left _ _
  let δ := ν/8
  let κ := ν/2
  let ηcap := δ*κ/12
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by dsimp [δ]; linarith
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hηcap : 0 < ηcap := by dsimp [ηcap]; positivity
  let scale := max minScale (max (9+c₁) (max 2 ⌈1/ηcap⌉₊))
  have hscale : 2 ≤ scale := (Nat.le_max_left _ _).trans
    ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  have hminScale : minScale ≤ scale := Nat.le_max_left _ _
  have htarget : scale+9+c₁ ≤ scale*2 := by
    have := Nat.le_max_left (9+c₁) (max 2 ⌈1/ηcap⌉₊)
    have hbound : 9+c₁ ≤ scale := this.trans (Nat.le_max_right _ _)
    omega
  have hηscale : 1/ηcap ≤ (scale : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast (Nat.le_max_right 2 ⌈1/ηcap⌉₊).trans
        (Nat.le_max_right (9+c₁) (max 2 ⌈1/ηcap⌉₊)) |>.trans (Nat.le_max_right _ _))
  let R := max ((c₀ : ℝ)*(2/δ)^c₁)
    (max (16/δ^2) (max (16*Real.exp 2/δ^2)
      (max (8/δ) (max (24/(δ*κ)) (4/ν)))))
  let K := max 2066 (max scale
    (max (max 12 (2*2067*2^(scale+1)+2)) ⌈R⌉₊))
  obtain ⟨NRoute,hRoute⟩ := exists_eventual_routeBlockSchedule 40 scale (by norm_num) hscale
  refine ⟨scale,max NRoute (2^K),hscale,hminScale,?_⟩
  intro source hsource
  let n := PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)
  let L := Nat.clog 2 (40*n)
  have hN : NRoute ≤ n := (Nat.le_max_left _ _).trans hsource
  have hpow : 2^K ≤ n := (Nat.le_max_right _ _).trans hsource
  have hKL : K ≤ L := by
    calc
      K = Nat.clog 2 (2^K) := (Nat.clog_pow 2 K (by norm_num)).symm
      _ ≤ Nat.clog 2 (40*n) := Nat.clog_mono_right 2 (hpow.trans (by omega))
  have h2066 : 2066 ≤ L := (Nat.le_max_left _ _).trans hKL
  have h2049 : 2049 ≤ L := by omega
  have hscaleL : scale ≤ L :=
    (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans hKL)
  have hlarge : max 12 (2*2067*2^(scale+1)+2) ≤ L :=
    (Nat.le_max_left _ _).trans
      ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans hKL))
  have hceilR : ⌈R⌉₊ ≤ L :=
    (Nat.le_max_right _ _).trans
      ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans hKL))
  have hR : R ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceilR)
  obtain ⟨hfieldCoeff,hmeanCoeff,hlogCoeff,hboxCoeff,herrorCoeff,hoffCoeff⟩ :
      (c₀ : ℝ)*(2/δ)^c₁ ≤ L ∧ 16/δ^2 ≤ (L : ℝ) ∧
      16*Real.exp 2/δ^2 ≤ (L : ℝ) ∧ 8/δ ≤ (L : ℝ) ∧
      24/(δ*κ) ≤ (L : ℝ) ∧ 4/ν ≤ (L : ℝ) := by
    simpa only [R,max_le_iff] using hR
  obtain ⟨mm,e,hmm,hn,hL16,hmpos,hepos,hlo,hcapacity,hpad,heScale,heUpper,_⟩ :=
    hRoute n hN
  let : NeZero mm := ⟨Nat.ne_of_gt hmpos⟩
  have he := routeExponent_eq_ceil L mm e hmpos hlo hpad
  have hL : 2 ≤ L := by omega
  have hmmLe : mm ≤ L := by rw [hmm]; exact Nat.div_le_self _ _
  have hroute := innerFieldCard_le_of_blockExponent L scale e hL heUpper
  have hQ : 1 < 40*n := by omega
  have hcolor : 2049 ≤ 2^e := by
    apply h2049.trans
    apply (Nat.le_pow_clog (b := 2) (by norm_num) L).trans
    apply Nat.pow_le_pow_right (by norm_num)
    have ht : Nat.clog 2 L ≤ scale * Nat.clog 2 L := by
      nlinarith
    exact ht.trans heScale
  let m := mm+3
  let q : ℕ := 2^(e*2)
  let N := L^3
  let d := 2067*(mm+2)*2^e+(mm+3)
  let η : ℝ := (max (2066*d) (d+2^e) : ℕ) / q
  have hq : L^(scale+9+c₁) ≤ q :=
    routeOuterFieldPowerBound L scale (scale+9+c₁) e 2 heScale htarget
  have hd : d ≤ L^(scale+3) :=
    routeBundleDegree_le_budget L scale 2066 2066 mm (2^e) hlarge (le_refl _) hmmLe hroute
  have hdpos : 0 < d := by dsimp [d]; positivity
  have hh : 2^e ≤ d := by dsimp [d]; nlinarith [show 1 ≤ 2^e from Nat.one_le_two_pow]
  have hη : η ≤ ηcap :=
    routeUniformThreshold_ratio_le L scale 2066 2066 d (2^e) q c₁ ηcap
      hηcap hηscale hL hscaleL (le_refl _) (by omega) hd hh hq
  have hfield := routeTheorem11Field_of_powerGap L scale c₀ c₁ d m q δ
    hL hδ hd (by dsimp [m]; omega) hq hfieldCoeff
  have hmean := routeMeanAndJohnson_of_powerGap L scale c₁ d q δ
    hL hδ hδ1 hdpos hd hq hmeanCoeff
  have hunion := routeCoefficientBoxConcentration_of_powerGap L scale c₁ d m q δ
    hL hδ (by dsimp [m]; omega) hd hq hlogCoeff hboxCoeff
  have herror := routeSoundnessEndpoint_of_powerGap L scale c₁ d N q δ η κ
    hL hδ hκ (by dsimp [δ,κ]; linarith) hη hscaleL hd rfl hq herrorCoeff
  have hoff := routeOffGridError_of_powerGap L scale c₁ N q ν
    hL hν hscaleL rfl hq hoffCoeff
  have hencodedE : (sourceEProgram 40 scale (sourceSizeRuler source)).length = e := by
    rw [sourceEProgram_length, sourceSizeRuler_length, ← hmm, ← he]
  have hepositive := hencodedE.symm ▸ hepos
  have hcap := hencodedE.symm ▸ sourceCapProgram_covers 40 scale e source hroute
  have ⟨hgridpos, hgrid⟩ := frontierHSControl_grid_bounds 40 scale c₁ 2 source hscale hL
    (hencodedE.symm ▸ heScale) htarget
  have hirr := frontierSourceModuli_outer_irreducible 40 scale 2 source hepositive (by norm_num) hcap
  refine ⟨hepositive, hcap, hgrid, hgridpos, hirr, ?_, ?_⟩
  · intro tape
    exact frontierHSContext_length_le_answer 40 scale 2 source tape mm e hmm he hepos
      (by norm_num) hroute hQ hpad hlarge (by omega)
  dsimp only
  have haccept :
          (source ∈ frontierThreeSATLanguage →
            ∃ word : Fin 3 → List Bool →
                Answer (sourceHSAnswerWidthProgram 40 scale 2 true source).length,
              ∀ R : RandTape (sourceHSOuterRandomRuler 40 scale 2 source).length,
                sourceHSFullAcceptProgram 40 scale 2
                  (wirePair source (wirePair (List.ofFn R) (List.ofFn fun i : Fin 3 => List.ofFn (word i
                    (sourceHSQuestionKeyProgram 40 scale 2 i
                      (wirePair source (List.ofFn R))))).flatten)) = [true]) ∧
          (source ∉ frontierThreeSATLanguage →
            ∀ word : Fin 3 → List Bool →
                Answer (sourceHSAnswerWidthProgram 40 scale 2 true source).length,
              Probability.eventProb
                (fun R : RandTape (sourceHSOuterRandomRuler 40 scale 2 source).length =>
                  sourceHSFullAcceptProgram 40 scale 2
                    (wirePair source (wirePair (List.ofFn R) (List.ofFn fun i : Fin 3 => List.ofFn (word i
                      (sourceHSQuestionKeyProgram 40 scale 2 i
                        (wirePair source (List.ofFn R))))).flatten)) = [true]) ≤ μ) := by
    constructor
    · exact sourceHSFullAcceptProgram_completeness 40 scale c₁ 2 source mm e
        hmm he hepos (by norm_num) hroute hQ hpad hcapacity hcolor hscale hL hlarge
        hmmLe heScale htarget heUpper
    · intro hreject word
      have hbound := hsound 40 scale 2 source mm e hmm he hepos (by norm_num) hroute
        hQ hpad hcapacity hcolor hscale hL hlarge hmmLe heScale htarget heUpper
        δ hδ hδ1 hfield hmean.1 hunion hmean.2 hreject word
      exact hbound.trans (by
        change δ+4*η/δ+4*((scale*N*d : ℕ) : ℝ)/(δ*((q : ℝ)-(N : ℝ)))+
          (scale : ℝ)*(N : ℝ)/(q : ℝ) ≤ μ
        dsimp [κ] at herror
        linarith)
  have houter := encodedOuterPrimitiveModulusInput_degree 40 scale 2 source mm e hmm he
  simp only [encodedOuterPrimitiveModulusInput, UniqueGames.DKKMS.wirePairPrefix_wirePair] at houter
  have hmmSrc : (sourceMMProgram 40 scale (sourceSizeRuler source)).length = mm := by
    rw [sourceMMProgram_length,sourceSizeRuler_length,← hmm]
  have hr : (sourceHSOuterRandomRuler 40 scale 2 source).length = (e*2)*(3*(mm+3)+2+scale) := by
    rw [sourceHSOuterRandomRuler_length,houter,hmmSrc]
  let a := (sourceHSAnswerWidthProgram 40 scale 2 true source).length
  have hequiv (R : RandTape (sourceHSOuterRandomRuler 40 scale 2 source).length)
      (answers : Fin 3 → Answer a) :
      frontierHSContextDecision scale (frontierHSContext 40 scale 2 source (List.ofFn R))
        (List.ofFn (answerFlatten 3 a answers)) = true ↔
      sourceHSFullAcceptProgram 40 scale 2 (wirePair source (wirePair (List.ofFn R)
        (List.ofFn fun i => List.ofFn (answers i)).flatten)) = [true] := by
    let T := fun i => R (Fin.cast hr.symm i)
    have hbits : List.ofFn T = List.ofFn R := (List.ofFn_congr hr R).symm
    have hpack : (List.ofFn fun i => List.ofFn (answers i)).flatten =
        List.ofFn (answerFlatten 3 a answers) := by
      simpa only [Equiv.symm_apply_apply] using answerFlatten_ofFn 3 a (answerFlatten 3 a answers)
    have hs := frontierHSFullAccept_selected_iff 40 scale c₁ 2 L source mm e hmm he hepos
      (by norm_num) hroute hQ hpad hcapacity hcolor hscale hL hlarge hmmLe heScale htarget heUpper
      T answers
    dsimp only at hs
    rw [hbits, ← hpack] at hs
    rw [hpack, frontierHSContextDecision_eq_fullAccept 40 scale 2 source (List.ofFn R)
      (List.ofFn (answerFlatten 3 a answers)) mm e hmm he hepos hroute, ← hpack]
    exact hs
  constructor
  · intro hsat
    obtain ⟨strategy, hall⟩ := haccept.1 hsat
    exact ⟨strategy, fun R => (hequiv R _).2 (hall R)⟩
  · intro hreject strategy
    have hbound := haccept.2 hreject strategy
    convert hbound using 1
    apply congrArg Probability.eventProb
    funext R
    exact propext (hequiv R _)

end PCP.HarshaSudan.BinaryPolynomial
