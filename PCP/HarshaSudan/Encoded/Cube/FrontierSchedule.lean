import PCP.HarshaSudan.Encoded.CompressionPrimeSearch
import PCP.HarshaSudan.Encoded.PrimeField.FrontierSampler
import UniqueGames.DKKMS.WirePairReader
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Floor.Ring
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

namespace PCP.HarshaSudan

/-- The coefficient `⌈(42 + 16 e²) / ρ^(c₁+4)⌉ + 1` of the field-size polynomial; it depends
only on `c₁` and `ρ`, not on the input dimensions. -/
noncomputable def compressionFieldCoefficient (c₁ : ℕ) (ρ : ℝ) : ℕ :=
  ⌈(42+16*Real.exp 2)/ρ^(c₁+4)⌉₊+1

/-- The integer field-size threshold `K · (p + a₂ + m + d + c₀ + E + 3)^(c₁+2)`, with
`K = compressionFieldCoefficient c₁ ρ`; it exceeds `⌈fieldThreshold⌉` for `0 < ρ ≤ 1`
(`ceil_fieldThreshold_lt_compressionFieldThreshold`). -/
noncomputable def compressionFieldThreshold (p a₂ m d c₀ c₁ E : ℕ) (ρ : ℝ) : ℕ :=
  compressionFieldCoefficient c₁ ρ * (p+a₂+m+d+c₀+E+3)^(c₁+2)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem compressionFieldThreshold_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (p a₂ c₀ c₁ : ℕ) (ρ : ℝ) {m d E : α → ℕ}
    (hm : ComputableInPolyTime m enc Turing.MultiTapeTM.encUnary)
    (hd : ComputableInPolyTime d enc Turing.MultiTapeTM.encUnary)
    (hE : ComputableInPolyTime E enc Turing.MultiTapeTM.encUnary) :
    ComputableInPolyTime (fun x => compressionFieldThreshold p a₂ (m x) (d x) c₀ c₁ (E x) ρ)
      enc Turing.MultiTapeTM.encUnary := by
  have hbase := unary_add' (unary_add' (unary_add' (unary_add' (unary_add'
    (const (p + a₂)) hm) hd) (const c₀)) hE) (const 3)
  exact unary_mul' (const (compressionFieldCoefficient c₁ ρ)) ((unary_pow (c₁ + 2)).comp hbase)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem compressionAddressDimension_computableInPolyTime (floor z : ℕ) :
    ComputableInPolyTime (fun a =>
      let M := max floor (Nat.clog 2 (a + 2))
      (z + 6) * (M / Nat.clog 2 M))
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
  have hlog := binary_clog_two.comp (unary_to_binary.comp (unary_add'
    (id' (encIn := Turing.MultiTapeTM.encUnary)) (const 2)))
  have hM := unary_max' (const floor) hlog
  have hc := binary_clog_two.comp (unary_to_binary.comp hM)
  exact unary_mul' (const (z + 6)) (unary_div' hM hc)

/-- Choose the prime field for the five cube queries from the answer width. -/
noncomputable def compressionCubeFieldProgram (p z floor c₀ c₁ : ℕ) (ρ : ℝ)
    (a : List Bool) : List Bool :=
  let M := max floor (Nat.clog 2 (a.length + 2))
  let c := Nat.clog 2 M
  let dimension := (z + 6) * (M / c)
  let k := 2 ^ (c + 1)
  let h := 4 * (dimension + 1) * (k - 1)
  let d := 6 * h + 1
  let half := 4 * (dimension + 1)
  List.replicate (compressionPrimeSearch
    (compressionFieldThreshold p 5 (half + half + 1) d c₀ c₁ (6 * max h d * k) ρ)) true

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem compressionCubeGridWidth_computableInPolyTime (floor : ℕ) :
    ComputableInPolyTime (fun a => 2 ^ (Nat.clog 2 (max floor (Nat.clog 2 (a + 2))) + 1))
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
  have hlog := binary_clog_two.comp (unary_to_binary.comp (unary_add'
    (id' (encIn := Turing.MultiTapeTM.encUnary)) (const 2)))
  have hM := unary_max' (const floor) hlog
  have hc := binary_clog_two.comp (unary_to_binary.comp hM)
  exact binary_to_unary_bounded (binary_pow' (const 2) (unary_add' hc (const 1)))
    (unary_mul' (const 4) hM) (by
      intro a
      change 2 ^ (Nat.clog 2 (max floor (Nat.clog 2 (a + 2))) + 1) ≤
        4 * max floor (Nat.clog 2 (a + 2))
      rw [pow_succ]
      let M := max floor (Nat.clog 2 (a + 2))
      have hM : 0 < M := (Nat.clog_pos (by decide) (by omega : 1 < a + 2)).trans_le (le_max_right _ _)
      change 2 ^ Nat.clog 2 M * 2 ≤ 4 * M
      rcases Nat.lt_or_ge M 2 with hc | hc
      · have : M = 1 := by omega
        simp [this]
      · have hlog : 0 < Nat.clog 2 M := Nat.clog_pos (by decide) (by omega)
        have hpow : 2 ^ (Nat.clog 2 M - 1) < M := by
          simpa only [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self 2 (x := M) (by omega)
        rw [show Nat.clog 2 M = (Nat.clog 2 M - 1) + 1 by omega, pow_succ]
        omega)
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem compressionCubeFieldProgram_computableInPolyTime (p z floor c₀ c₁ : ℕ) (ρ : ℝ) :
    ComputableInPolyTime (fun a => compressionCubeFieldProgram p z floor c₀ c₁ ρ (List.replicate a false))
      Turing.MultiTapeTM.encUnary encBits := by
  have hk := compressionCubeGridWidth_computableInPolyTime floor
  have hwidth := compressionAddressDimension_computableInPolyTime floor z
  have hu := unary_add' hwidth (const 1)
  have hN := unary_mul' (const 4) hu
  have hm := unary_add' (unary_add' hN hN) (const 1)
  have hh := unary_mul' hN (unary_sub' hk (const 1))
  have hd := unary_add' (unary_mul' (const 6) hh) (const 1)
  have hE := unary_mul' (unary_mul' (const 6) (unary_max' hh hd)) hk
  have h := (bitsReplicate true).comp (compressionPrimeSearch_computableInPolyTime.comp
    (compressionFieldThreshold_computableInPolyTime p 5 c₀ c₁ ρ hm hd hE))
  simpa only [compressionCubeFieldProgram, List.length_replicate, Function.comp_def]
    using h

/-- The unary word of length `(|a|+2)^(16(z+7)(floor+1))`, the cap passed to grid-sum evaluation. -/
def compressionGridCapProgram (z floor : ℕ) (a : List Bool) : List Bool :=
  List.replicate ((a.length+2)^(16*(z+7)*(floor+1))) true

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem compressionGridCapProgram_computableInPolyTime (z floor : ℕ) :
    ComputableInPolyTime (compressionGridCapProgram z floor) encBits encBits := by
  have hlen := unary_add' length_bits (const 2)
  have hpow := (unary_pow (16 * (z + 7) * (floor + 1))).comp hlen
  change ComputableInPolyTime (fun a => compressionGridCapProgram z floor a) encBits encBits
  simpa only [compressionGridCapProgram, Function.comp_def] using (bitsReplicate true).comp hpow

open UniqueGames.DKKMS

/-- Frame the parameters, circuit code, and evaluation point for a cube check. -/
noncomputable def frontierCubePacket (p z floor c₀ c₁ : ℕ) (ρ : ℝ)
    (a : ℕ) (code point : List Bool) : List Bool :=
  let width := List.replicate a false
  let M := max floor (Nat.clog 2 (a + 2))
  let c := Nat.clog 2 M
  let k := List.replicate (2 ^ (c + 1)) false
  let mv := List.replicate ((z + 6) * (M / c) + 1) false
  let q := compressionCubeFieldProgram p z floor c₀ c₁ ρ width
  let cap := compressionGridCapProgram z floor width
  wirePair (wirePair (List.replicate p false) width)
    (wirePair q (wirePair k (wirePair mv (wirePair cap (wirePair code point)))))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierCubePacket_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (p z floor c₀ c₁ : ℕ) (ρ : ℝ) {width : α → ℕ} {code point : α → List Bool}
    (hw : ComputableInPolyTime width enc encUnary)
    (hcode : ComputableInPolyTime code enc encBits)
    (hpoint : ComputableInPolyTime point enc encBits) :
    ComputableInPolyTime (fun a => frontierCubePacket p z floor c₀ c₁ ρ
      (width a) (code a) (point a)) enc encBits := by
  have pack := wirePair_computableInPolyTime
  have ha := (bitsReplicate false).comp hw
  have hk := (bitsReplicate false).comp ((compressionCubeGridWidth_computableInPolyTime floor).comp hw)
  have hm := (bitsReplicate false).comp
    (unary_add' ((compressionAddressDimension_computableInPolyTime floor z).comp hw) (const 1))
  have hq := (compressionCubeFieldProgram_computableInPolyTime p z floor c₀ c₁ ρ).comp hw
  have hc := (compressionGridCapProgram_computableInPolyTime z floor).comp ha
  have hparams := pack.comp ((const (List.replicate p false)).prod ha)
  have hgrid := pack.comp (hk.prod (pack.comp (hm.prod (pack.comp (hc.prod
    (pack.comp (hcode.prod hpoint)))))))
  exact (pack.comp (hparams.prod (pack.comp (hq.prod hgrid)))).of_enc_eq fun _ => by
    simp only [frontierCubePacket, Function.comp_def]

/-- The exponent constant `K` of the randomness budget of the field schedule, for `p` provers, used
in `compressionPointCapProgram`. -/
noncomputable def compressionPointCoefficient (p z c₀ c₁ : ℕ) (ρ : ℝ) : ℕ :=
  (8*(z+6)+9)*(1+Nat.clog 2 (compressionFieldCoefficient c₁ ρ) +
    (c₁+2)*(Nat.clog 2 (p+c₀+3000*(z+8)+10)+3) + 3*(c₁+2))

/-- The unary cap `(|a| + 2)^(2K(floor+1))` on the size of the point space, `K` being
`compressionPointCoefficient`. -/
noncomputable def compressionPointCapProgram (p z floor c₀ c₁ : ℕ) (ρ : ℝ) (a : List Bool) : List Bool :=
  List.replicate ((a.length+2)^(2*compressionPointCoefficient p z c₀ c₁ ρ*(floor+1))) false

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem compressionPointCapProgram_length_computableInPolyTime (p z floor c₀ c₁ : ℕ) (ρ : ℝ) :
    ComputableInPolyTime (fun a =>
      (compressionPointCapProgram p z floor c₀ c₁ ρ (List.replicate a false)).length)
      encUnary encUnary := by
  simp only [compressionPointCapProgram, List.length_replicate]
  exact (unary_pow _).comp (unary_add' id' (const 2))

/-- Frame the field, dimension, tape lengths, and sample cap for a compression sampler. -/
noncomputable def frontierSamplerConfig (p z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (width : ℕ) (outer cap : List Bool) : List Bool :=
  let a := List.replicate width false
  let M := max floor (Nat.clog 2 (width + 2))
  let mv := (z + 6) * (M / Nat.clog 2 M) + 1
  let q := compressionCubeFieldProgram p z floor c₀ c₁ ρ a
  let points := (compressionPointCapProgram p z floor c₀ c₁ ρ a).length
  let inner := Nat.clog 2 (primeSampleCount q.length (4 * mv) points) + t
  wirePair q (wirePair (List.replicate (8 * mv + 1) false)
    (wirePair outer (wirePair (List.replicate inner false) cap)))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSamplerConfig_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (p z floor c₀ c₁ t : ℕ) (ρ : ℝ) {width : α → ℕ} {outer cap : α → List Bool}
    (hw : ComputableInPolyTime width enc encUnary)
    (ho : ComputableInPolyTime outer enc encBits)
    (hc : ComputableInPolyTime cap enc encBits) :
    ComputableInPolyTime (fun a => frontierSamplerConfig p z floor c₀ c₁ t ρ
      (width a) (outer a) (cap a)) enc encBits := by
  have hmv := unary_add' ((compressionAddressDimension_computableInPolyTime floor z).comp hw) (const 1)
  have hq := (compressionCubeFieldProgram_computableInPolyTime p z floor c₀ c₁ ρ).comp hw
  have hpoint := (compressionPointCapProgram_length_computableInPolyTime p z floor c₀ c₁ ρ).comp hw
  have hi := primeSamplerRandomnessWidth_computableInPolyTime t (length_bits.comp hq)
    (unary_mul' (const 4) hmv) hpoint
  have hm := (bitsReplicate false).comp (unary_add' (unary_mul' (const 8) hmv) (const 1))
  have pack {f g : α → List Bool}
      (hf : ComputableInPolyTime f enc encBits) (hg : ComputableInPolyTime g enc encBits) :=
    wirePair_computableInPolyTime.comp (hf.prod hg)
  exact (pack hq (pack hm (pack ho (pack ((bitsReplicate false).comp hi) hc)))).of_enc_eq fun _ => by
    simp only [frontierSamplerConfig, Function.comp_def]

end PCP.HarshaSudan
