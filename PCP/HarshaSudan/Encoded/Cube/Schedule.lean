import PCP.HarshaSudan.Encoded.Cube.Field
import UniqueGames.DKKMS.WirePair
import PCP.HarshaSudan.AroraSudan.CubeFeasibility
import PCP.HarshaSudan.Encoded.CNF.BlockAllocation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# The cube geometry and field of an answer compression

From the answer width `a` (in unary) and a constant `floor`, `compressionGeometryProgram` computes
the parameters of the cube arithmetization: the scale `M = max floor ⌈log₂ (a+2)⌉`,
`c = ⌈log₂ M⌉`, the grid size `k = 2^(c+1)`, the address dimension `u = (z+6) · (M / c)`, the
ambient dimension `m = 8(u+1) + 1`, the degree `d = 6 · 4(u+1)(k-1) + 1` and the error degree `E`.
`compressionCubeFieldProgram` then selects the prime field with `compressionFieldProgram`, with
`a₂ = 5` cube queries. `exists_compressionCubeFieldProgram_resources` gives one `floor`,
independent of the input, for which on every input the field satisfies the side conditions of the
compression, the cube has room for the circuit, and the field size, randomness and answer sizes
obey explicit bounds.
-/

namespace PCP.HarshaSudan
open UniqueGames.DKKMS Polynomial AroraSudan AroraSafra

/-- The scale `M = max floor ⌈log₂ (|a| + 2)⌉`, in unary. -/
def compressionScaleProgram (floor : ℕ) (a : List Bool) : List Bool :=
  List.replicate (max floor (Nat.clog 2 (a.length+2))) false

/-- The cube parameters computed from the answer width `a`, as
`wirePair (wirePair M c) (wirePair (wirePair u k) (wirePair m (wirePair d E)))`; their values are given by
`compressionGeometryProgram_reflect`. -/
def compressionGeometryProgram (floor z : ℕ) (a : List Bool) : List Bool :=
  let M := max floor (Nat.clog 2 (a.length + 2))
  let c := Nat.clog 2 M
  let u := (z + 6) * (M / c)
  let k := 2 ^ (c + 1)
  let h := 4 * (u + 1) * (k - 1)
  let d := 6 * h + 1
  let E := errorDegree h d k
  wirePair (wirePair (List.replicate M false) (List.replicate c true))
    (wirePair (wirePair (List.replicate u false) (List.replicate k true))
      (wirePair (List.replicate (8 * (u + 1) + 1) false)
        (wirePair (List.replicate d false) (List.replicate E false))))

theorem compressionGeometryProgram_reflect (floor z : ℕ) (a : List Bool) :
    let M := max floor (Nat.clog 2 (a.length+2))
    let c := Nat.clog 2 M
    let u := (z+6)*(M/c)
    let k := 2^(c+1)
    let h := 4*(u+1)*(k-1)
    let d := 6*h+1
    let E := errorDegree h d k
    compressionGeometryProgram floor z a =
      wirePair (wirePair (List.replicate M false) (List.replicate c true))
        (wirePair (wirePair (List.replicate u false) (List.replicate k true))
          (wirePair (List.replicate (8*(u+1)+1) false)
            (wirePair (List.replicate d false) (List.replicate E false)))) := by
  rfl


open Turing.MultiTapeTM in
theorem compressionGeometryAddressWidth_computableInPolyTime (floor z : ℕ) :
    ComputableInPolyTime (fun a =>
      (wirePairPrefix (wirePairPrefix (wirePairSuffix (compressionGeometryProgram floor z (List.replicate a false))))).length)
      encUnary encUnary := by
  simpa only [compressionGeometryProgram_reflect, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate]
    using compressionAddressDimension_computableInPolyTime floor z

/-- For every `p` there is a `floor ≥ max 4 p` such that `⌈log₂ M⌉² ≤ M` for all `M ≥ floor`. -/
theorem exists_compressionScaleFloor (p : ℕ) :
    ∃ floor : ℕ, 4 ≤ floor ∧ p ≤ floor ∧
      ∀ M, floor ≤ M → (Nat.clog 2 M)^2 ≤ M := by
  obtain ⟨N,hN⟩ := exists_eventual_clogSquareBound 1 (by decide)
  refine ⟨max 4 (max p N), le_max_left _ _, ?_, ?_⟩
  · exact (le_max_left p N).trans (le_max_right _ _)
  · intro M hM
    have hNM : N ≤ M := (le_max_right p N).trans ((le_max_right _ _).trans hM)
    simpa only [one_mul] using hN M hNM

theorem compressionCubeFieldProgram_reflect (p z floor c₀ c₁ : ℕ) (ρ : ℝ)
    (a : List Bool) :
    let M := max floor (Nat.clog 2 (a.length+2))
    let c := Nat.clog 2 M
    let u := (z+6)*(M/c)
    let k := 2^(c+1)
    let h := 4*(u+1)*(k-1)
    let d := 6*h+1
    let E := errorDegree h d k
    compressionCubeFieldProgram p z floor c₀ c₁ ρ a =
      compressionFieldProgram p 5 c₀ c₁ ρ
        (wirePair (List.replicate (4*(u+1)+4*(u+1)+1) false)
            (wirePair (List.replicate d false) (List.replicate E false))) := by
  simp only [compressionCubeFieldProgram, compressionFieldProgram, compressionFieldThresholdProgram,
    compressionPrimeProgram, Function.comp_def, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate,
    errorDegree]


attribute [local irreducible] compressionCubeFieldProgram compressionFieldProgram
  compressionFieldThreshold compressionFieldCoefficient compressionGeometryProgram compressionPrimeProgram

/-- For `0 < ρ ≤ 1` and `1/2^t ≤ ρ²/2`, the field size `q` computed by
`compressionCubeFieldProgram` is prime and `ZMod q` satisfies `SideConditions` at the cube
parameters. -/
theorem compressionCubeFieldProgram_sideConditions (p z floor c₀ c₁ t : ℕ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (ht : (1 : ℝ)/2^t ≤ ρ^2/2)
    (a : List Bool) :
    let M := max floor (Nat.clog 2 (a.length+2))
    let c := Nat.clog 2 M
    let u := (z+6)*(M/c)
    let k := 2^(c+1)
    let h := 4*(u+1)*(k-1)
    let d := 6*h+1
    let E := errorDegree h d k
    let q := (compressionCubeFieldProgram p z floor c₀ c₁ ρ a).length
    ∃ hq : q.Prime,
      letI : Fact q.Prime := ⟨hq⟩
      SideConditions (ZMod q) p 5 (4*(u+1)+4*(u+1)+1) d c₀ c₁ E t ρ := by
  dsimp only
  let M := max floor (Nat.clog 2 (a.length+2))
  let u := (z+6)*(M/Nat.clog 2 M)
  let k := 2^(Nat.clog 2 M+1)
  let h := 4*(u+1)*(k-1)
  let d := 6*h+1
  let E := errorDegree h d k
  let m := 4 * (u + 1) + 4 * (u + 1) + 1
  let q := (compressionCubeFieldProgram p z floor c₀ c₁ ρ a).length
  have hsize : q = compressionPrimeSearch (compressionFieldThreshold p 5 m d c₀ c₁ E ρ) := by
    simp only [q, compressionCubeFieldProgram, List.length_replicate]
    rfl
  have hb := compressionFieldSearch_prime_bounds p 5 c₀ c₁ ρ m d E
  have hq : q.Prime := hsize ▸ hb.1
  have hlt : compressionFieldThreshold p 5 m d c₀ c₁ E ρ < q := hsize ▸ hb.2.1
  letI : Fact q.Prime := ⟨hq⟩
  exact ⟨hq, compressionField_sideConditions_of_lt p 5 c₀ c₁ t hρ hρ1 m d E
    (by dsimp [m]; omega) ht hlt⟩

/-- For `floor ≥ 4`, `⌈log₂ q⌉ ≤ A + 3(c₁+2) c` for the field size `q`, where `c = ⌈log₂ M⌉` and
`A` depends only on `p`, `z`, `c₀`, `c₁` and `ρ`. -/
theorem compressionCubeFieldProgram_clog (p z floor c₀ c₁ : ℕ) (ρ : ℝ)
    (hfloor : 4 ≤ floor) (a : List Bool) :
    let M := max floor (Nat.clog 2 (a.length+2))
    let c := Nat.clog 2 M
    let Ceps := 1+Nat.clog 2 (compressionFieldCoefficient c₁ ρ)
    let Cbase := Nat.clog 2 (p+c₀+3000*(z+8)+10)
    Nat.clog 2 (compressionCubeFieldProgram p z floor c₀ c₁ ρ a).length ≤
      (Ceps+(c₁+2)*(Cbase+3)) + 3*(c₁+2)*c := by
  dsimp only
  let M := max floor (Nat.clog 2 (a.length+2))
  let c := Nat.clog 2 M
  let u := (z+6)*(M/c)
  let k := 2^(c+1)
  let h := 4*(u+1)*(k-1)
  let d := 6*h+1
  let E := errorDegree h d k
  let m := 4 * (u + 1) + 4 * (u + 1) + 1
  have hq := compressionFieldSearch_clog p 5 c₀ c₁ ρ m d E
  simp only [compressionCubeFieldProgram, List.length_replicate]
  have hbase := clog_cubeFieldBase_le p c₀ z M c
    (hfloor.trans (le_max_left _ _)) rfl
  change Nat.clog 2 (p+5+(4*(u+1)+4*(u+1)+1)+d+c₀+E+3) ≤
    Nat.clog 2 (p+c₀+3000*(z+8)+10) + 3*(c+1) at hbase
  have hh := hq.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (c₁+2) hbase) _)
  convert hh using 1 <;> simp only [E, errorDegree, c, M] <;> ring

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
/-- There is one `floor` (with `4 ≤ floor` and `p ≤ floor`) for which the Frontier field
selector runs in polynomial time and its prime output satisfies the following bounds for every `a`.
`SideConditions` at the cube parameters; `p + 1 ≤ k`, `a ≤ k^u` and
`tseitinBound (p a) ((a+2)^z) ≤ k^u` (room for the circuit); `k ≤ q` and `(u+1)(k-1) < q`;
`M ≤ (floor+1) L`; `⌈log₂ q⌉ ≤ A + B c`; and the randomness and answer-size bounds
`(8(u+1)+1) ⌈log₂ q⌉ ≤ (8(z+6)+9)(A+B) M` and `d ⌈log₂ q⌉ ≤ 100(z+7)(A+B) M³`. -/
theorem exists_compressionCubeFieldProgram_resources (p z c₀ c₁ t : ℕ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (ht : (1 : ℝ)/2^t ≤ ρ^2/2) :
    ∃ floor : ℕ, 4 ≤ floor ∧ p ≤ floor ∧
      ComputableInPolyTime (compressionCubeFieldProgram p z floor c₀ c₁ ρ) encBits encBits ∧
      ∀ a : List Bool,
        let L := Nat.clog 2 (a.length+2)
        let M := max floor L
        let c := Nat.clog 2 M
        let u := (z+6)*(M/c)
        let mv := u+1
        let k := 2^(c+1)
        let h := 4*mv*(k-1)
        let d := 6*h+1
        let E := errorDegree h d k
        let A := 1+Nat.clog 2 (compressionFieldCoefficient c₁ ρ) +
          (c₁+2)*(Nat.clog 2 (p+c₀+3000*(z+8)+10)+3)
        let B := 3*(c₁+2)
        let q := (compressionCubeFieldProgram p z floor c₀ c₁ ρ a).length
        ∃ hq : q.Prime,
          letI : Fact q.Prime := ⟨hq⟩
          SideConditions (ZMod q) p 5 (4*mv+4*mv+1) d c₀ c₁ E t ρ ∧
          p+1 ≤ k ∧ a.length ≤ k^u ∧
          tseitinBound (p*a.length) ((a.length+2)^z) ≤ k^u ∧
          k ≤ q ∧ mv*(k-1) < q ∧ M ≤ (floor+1)*L ∧
          Nat.clog 2 q ≤ A+B*c ∧
          (8*mv+1)*Nat.clog 2 q ≤ (8*(z+6)+9)*(A+B)*M ∧
          d*Nat.clog 2 q ≤ 100*(z+7)*(A+B)*M^3 := by
  obtain ⟨floor,hfloor,hp,hsquare⟩ := exists_compressionScaleFloor p
  have hr : ComputableInPolyTime (compressionCubeFieldProgram p z floor c₀ c₁ ρ) encBits encBits := by
    apply ((compressionCubeFieldProgram_computableInPolyTime p z floor c₀ c₁ ρ).comp
      length_bits).of_enc_eq
    intro a
    simp only [Function.comp_def, compressionCubeFieldProgram, List.length_replicate]
  refine ⟨floor, hfloor, hp, hr, ?_⟩
  intro a
  dsimp only
  let L := Nat.clog 2 (a.length+2)
  let M := max floor L
  let c := Nat.clog 2 M
  let u := (z+6)*(M/c)
  let mv := u+1
  let k := 2^(c+1)
  let h := 4*mv*(k-1)
  let d := 6*h+1
  let E := errorDegree h d k
  let A := 1+Nat.clog 2 (compressionFieldCoefficient c₁ ρ) +
    (c₁+2)*(Nat.clog 2 (p+c₀+3000*(z+8)+10)+3)
  let B := 3*(c₁+2)
  let q := (compressionCubeFieldProgram p z floor c₀ c₁ ρ a).length
  have hM4 : 4 ≤ M := hfloor.trans (le_max_left _ _)
  have hpM : p ≤ M := hp.trans (le_max_left _ _)
  have hsq : c^2 ≤ M := hsquare M (le_max_left _ _)
  have hLM : L ≤ M := le_max_right _ _
  have hAaM : a.length+2 ≤ 2^M :=
    (Nat.le_pow_clog (b := 2) (by decide) _).trans (Nat.pow_le_pow_right (by decide) hLM)
  have hLpos : 0 < L := Nat.clog_pos (by decide) (by omega)
  have hMupper : M ≤ (floor+1)*L := by
    have hmax : M ≤ floor+L := by dsimp only [M]; omega
    nlinarith
  obtain ⟨htag,hbits,hgrid⟩ := cubeCapacity_schedule p a.length z M c hAaM rfl hM4 hsq hpM
  obtain ⟨hqp,hsc⟩ := compressionCubeFieldProgram_sideConditions p z floor c₀ c₁ t hρ hρ1 ht a
  change q.Prime at hqp
  have : Fact q.Prime := ⟨hqp⟩
  change SideConditions (ZMod q) p 5 (4*mv+4*mv+1) d c₀ c₁ E t ρ at hsc
  have hcard : Fintype.card (ZMod q) = q := ZMod.card q
  have hmean := hsc.mean
  rw [hcard] at hmean
  have hrhs : (ρ/2)*(q : ℝ) ≤ (q : ℝ) := by
    have hqnonneg : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    nlinarith
  have hdq : d+1 ≤ q := by
    have hreal : ((d+1 : ℕ) : ℝ) ≤ (q : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast hreal
  have hkpos : 0 < k := by dsimp only [k]; positivity
  have hmvpos : 0 < mv := by dsimp only [mv]; omega
  have hkq : k ≤ q := by
    have hscale : k-1 ≤ 4*mv*(k-1) := by nlinarith
    have hkd : k ≤ d+1 := by dsimp only [d,h]; omega
    exact hkd.trans hdq
  have hseed : mv*(k-1) < q := by
    have hseedd : mv*(k-1) < d+1 := by dsimp only [d,h]; nlinarith
    exact hseedd.trans_le hdq
  have hqclog : Nat.clog 2 q ≤ A+B*c :=
    compressionCubeFieldProgram_clog p z floor c₀ c₁ ρ hfloor a
  obtain ⟨hrandom,hanswer⟩ := cube_randomness_answer_le z M c A B (Nat.clog 2 q)
    hM4 rfl hqclog
  exact ⟨hqp,hsc,htag,hbits,hgrid,hkq,hseed,hMupper,hqclog,hrandom,hanswer⟩

end PCP.HarshaSudan
