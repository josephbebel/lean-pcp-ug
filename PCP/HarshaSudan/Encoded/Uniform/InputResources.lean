import PCP.HarshaSudan.Encoded.Uniform.Soundness
import PCP.HarshaSudan.Encoded.Uniform.Resources
/-!
# Resource bounds in the input length

Bounds on the randomness and answer width of the verifiers, for all inputs whose decoded 3SAT
instance is large enough. `sourceHS_base_resources` bounds the three-prover Harsha–Sudan verifier
in terms of `L = ⌈log₂ (C·s)⌉`, `s` the instance size. `sourcePhysical_input_resource_bounds` gives,
for the twice-compressed verifier and in terms of the input bit length `n`, randomness at most
`(6+ε)·log n` (the paper claims `(3+ε)·log n`, which its construction cannot reach; see
`ERRATA.md` E163) and proof cells of width `O((log log log n)^5)`.
-/

namespace PCP.HarshaSudan.BinaryPolynomial
open PCP.HarshaSudan UniqueGames.DKKMS Polynomial PCP.HarshaSudan.AroraSudan
attribute [local irreducible] sourceHSAnswerWidthProgram sourceHSOuterRandomRuler graphSourceSearchInput
/-- For `C > 0` and `scale ≥ 2`, there is `N` such that on every input whose decoded instance has
size `s ≥ N`, with `L = ⌈log₂ (C·s)⌉`, the three-prover verifier (at `u = 2`) uses at most
`6L + 6⌊L/scale⌋ + 2(scale+1)(scale+11)·⌈log₂ L⌉` random bits and its answer width is at most
`L^(scale² + 8·scale + 5)`. -/
theorem sourceHS_base_resources (C scale : ℕ) (hC : 0 < C) (hscale : 2 ≤ scale) :
    ∃ N : ℕ, ∀ source : List Bool,
      N ≤ PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source) →
      let L := Nat.clog 2 (C*PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))
      (sourceHSOuterRandomRuler C scale 2 source).length ≤
        6*L+6*(L/scale)+2*(scale+1)*(scale+11)*Nat.clog 2 L ∧
      (sourceHSAnswerWidthProgram C scale 2 true source).length ≤ L^(scale*scale+8*scale+5) := by
  classical
  obtain ⟨NRoute,hRoute⟩ := exists_eventual_routeBlockSchedule C scale hC hscale
  refine ⟨max NRoute (2^(scale+16)),?_⟩
  intro source hn L
  let n := PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)
  have hN : NRoute ≤ n := (le_max_left _ _).trans hn
  have hpow : 2^(scale+16) ≤ n := (le_max_right _ _).trans hn
  have hscaleL : scale+16 ≤ L := by
    calc
      scale+16 = Nat.clog 2 (2^(scale+16)) := (Nat.clog_pow 2 _ (by norm_num)).symm
      _ ≤ L := Nat.clog_mono_right 2 (hpow.trans (Nat.le_mul_of_pos_left _ hC))
  obtain ⟨mm,e,hmm,hn2,hL16,hmpos,hepos,hlo,hcapacity,hpad,heScale,heUpper,_⟩ := hRoute n hN
  have he := routeExponent_eq_ceil L mm e hmpos hlo hpad
  have hinner := innerFieldCard_le_of_blockExponent L scale e (by omega) heUpper
  have hQ : 1 < C*n := by nlinarith
  obtain ⟨inner,outer,_,_,_,_,hgraph⟩ := graphSourceSearchInput_reflect C scale 2 source []
    mm e hmm he hepos (by norm_num) hinner hQ hpad
  have hwidth : (sourceHSAnswerWidthProgram C scale 2 true source).length =
      hsAnswerBitBudget (e*2) scale (L^(scale+3)) (L^3) := by
    simp only [sourceHSAnswerWidthProgram, hsAnswerWidthProgram, hgraph,
      UniqueGames.DKKMS.wirePairPrefix_wirePair, UniqueGames.DKKMS.wirePairSuffix_wirePair,
      List.length_ofFn,List.length_replicate,sourceHSGridRuler,
      length_sourceClogRuler,sourceSizeRuler_length,ite_true]
    rfl
  have hclog : Nat.clog 2 L ≤ L := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  have hf : e*2 ≤ L^3 := by
    have hbase : (scale+1)*Nat.clog 2 L ≤ (L+1)*L :=
      Nat.mul_le_mul (by omega) hclog
    have he' : e ≤ (scale+1)*Nat.clog 2 L := by
      have hc : 1 ≤ Nat.clog 2 L := Nat.clog_pos (by norm_num) (by omega)
      nlinarith
    nlinarith
  constructor
  · rw [sourceHSOuterRandomRuler_length,sourceOuterDegreeProgram_length,sourceEProgram_length,
      sourceMMProgram_length,sourceSizeRuler_length]
    rw [← hmm,← he]
    have hbudget := routeRandomBudget_le L scale mm e hscale
      (Nat.clog_pos (by norm_num) (by omega)) hpad hmm heUpper
    simpa only [Nat.mul_comm] using hbudget
  · rw [hwidth]
    exact hsAnswerBitBudget_le_pow L scale (e*2) (by omega) hscale (by omega) hf
attribute [local irreducible] sourceRecompressedRandomnessProgram sourceRecompressedProofWidthValue
  sourceComposedAnswerWidthValue sourceComposedRandomnessProgram
/-- If `scale ≥ 100 / min ε 1` (and `scale ≥ 2`, `C > 0`, both floors `≥ 4`), there are `N` and `K`
such that on every input `source` whose decoded instance has size at least `N`, the twice-compressed
verifier uses at most `(6+ε)·logInputSize |source|` random bits, and its proof cells have width at
most `K·(⌈log₂ ⌈log₂ L⌉⌉ + 1)^5` with `L = ⌈log₂ (5C(|source|+2))⌉`. -/
theorem sourcePhysical_input_resource_bounds
    (C scale z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ ε : ℝ)
    (hC : 0 < C) (hscale : 2 ≤ scale) (hε : 0 < ε)
    (hscaleSlack : 100/min ε 1 ≤ (scale : ℝ))
    (hfloor : 4 ≤ floor) (hfloor₂ : 4 ≤ floor₂) :
    ∃ N K : ℕ, ∀ source : List Bool,
      N ≤ PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source) →
      let L := Nat.clog 2 (5*C*(source.length+2))
      ((sourceRecompressedRandomnessProgram C scale 2 z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length : ℝ) ≤
        (6+ε)*PCP.logInputSize source.length ∧
      sourceRecompressedProofWidthValue C scale 2 z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source ≤ K*(Nat.clog 2 (Nat.clog 2 L)+1)^5 := by
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  let A := scale*scale+8*scale+5
  let G₀ := 2*(scale+1)*(scale+11)
  obtain ⟨Nbase,hbase⟩ := sourceHS_base_resources C scale hC hscale
  obtain ⟨K,hphysical⟩ := sourcePhysical_resource_bounds C scale 2 z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ hfloor hfloor₂
  let G := G₀+K*(A+2)
  obtain ⟨Nlin,hlin⟩ := exists_eventual_clogLinearBound (2*G) (by dsimp [G,G₀]; positivity)
    (δ/100) (by positivity)
  obtain ⟨Nclog,hclog⟩ := exists_eventual_clogInputBound (10*C) (by positivity)
    (δ/100) (by positivity)
  let Nbits := max 2 (max Nclog (2^Nlin))
  let B := Nat.clog 2 (A+2)+3
  refine ⟨max Nbase (max (2*Nbits+3) (2^16)),K*B^5,?_⟩
  intro source hn L
  let n := PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)
  let L₀ := Nat.clog 2 (C*n)
  let a := (sourceHSAnswerWidthProgram C scale 2 true source).length
  let La := Nat.clog 2 (a+2)
  have hnbase : Nbase ≤ n := (le_max_left _ _).trans hn
  have hNbits : 2*Nbits+3 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hsize := PCP.DHK.EncodedThreeSAT.decode_size_le source
  have hlen : Nbits ≤ source.length := by omega
  have hlen2 : 2 ≤ source.length := (le_max_left _ _).trans hlen
  have hsize' : n ≤ 5*(source.length+2) := by dsimp only [n]; omega
  have hL₀L : L₀ ≤ L := Nat.clog_mono_right 2 (by
    have hh := Nat.mul_le_mul_left C hsize'
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh)
  have hn16 : 2^16 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hL16 : 16 ≤ L := by
    calc
      16 = Nat.clog 2 (2^16) := (Nat.clog_pow 2 _ (by norm_num)).symm
      _ ≤ L₀ := Nat.clog_mono_right 2 (hn16.trans (Nat.le_mul_of_pos_left _ hC))
      _ ≤ L := hL₀L
  have hclogpos : 1 ≤ Nat.clog 2 L := Nat.clog_pos (by norm_num) (by omega)
  have hLlin : Nlin ≤ L := by
    have hpow : 2^Nlin ≤ source.length :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hlen)
    calc
      Nlin = Nat.clog 2 (2^Nlin) := (Nat.clog_pow 2 _ (by norm_num)).symm
      _ ≤ L := Nat.clog_mono_right 2 (hpow.trans (by
        have hh : source.length ≤ 5*C*(source.length+2) :=
          (Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_left _ (by positivity))
        exact hh))
  have hinput : (L : ℝ) ≤ (1+δ/100)*PCP.logInputSize source.length := by
    apply (show (L : ℝ) ≤ (Nat.clog 2 (10*C*source.length) : ℝ) from
      by
        have hh := Nat.mul_le_mul_left (5*C) (show source.length+2 ≤ 2*source.length by omega)
        have hh' : 5*C*(source.length+2) ≤ 10*C*source.length := by nlinarith only [hh]
        exact_mod_cast Nat.clog_mono_right 2 hh').trans
    exact hclog source.length ((le_max_left _ _).trans ((le_max_right _ _).trans hlen))
  have hanswer : a ≤ L^A :=
    (hbase source hnbase).2.trans (Nat.pow_le_pow_left hL₀L A)
  have hLa : La ≤ A*Nat.clog 2 L+2 := by
    calc
      La ≤ Nat.clog 2 a+2 := clog_add_two_le a
      _ ≤ Nat.clog 2 (L^A)+2 := Nat.add_le_add_right (Nat.clog_mono_right 2 hanswer) 2
      _ ≤ A*Nat.clog 2 L+2 := Nat.add_le_add_right (clog_pow_le _ _) 2
  have hLascaled : La ≤ (A+2)*(Nat.clog 2 L+1) := by nlinarith only [hLa]
  have hlogL₀ : Nat.clog 2 L₀ ≤ Nat.clog 2 L := Nat.clog_mono_right 2 hL₀L
  have hresidual : G₀*Nat.clog 2 L₀+K*La ≤ (2*G)*Nat.clog 2 L := by
    have h₁ := Nat.mul_le_mul_left G₀ hlogL₀
    have h₂ := Nat.mul_le_mul_left K hLascaled
    have hh := Nat.mul_le_mul_left G (show Nat.clog 2 L+1 ≤ 2*Nat.clog 2 L by omega)
    dsimp only [G] at hh ⊢
    nlinarith only [h₁,h₂,hh,Nat.zero_le G₀]
  constructor
  · have hbaseR := (hbase source hnbase).1
    have hphysicalR := (hphysical source).1
    change (sourceHSOuterRandomRuler C scale 2 source).length ≤
      6*L₀+6*(L₀/scale)+G₀*Nat.clog 2 L₀ at hbaseR
    change (sourceRecompressedRandomnessProgram C scale 2 z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length ≤
      (sourceHSOuterRandomRuler C scale 2 source).length+K*La at hphysicalR
    have hnat : (sourceRecompressedRandomnessProgram C scale 2 z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length ≤
        6*L₀+6*(L₀/scale)+(2*G)*Nat.clog 2 L := by omega
    have hcast : ((sourceRecompressedRandomnessProgram C scale 2 z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length : ℝ) ≤
        6*(L₀ : ℝ)+6*((L₀/scale : ℕ) : ℝ)+(2*G : ℕ)*(Nat.clog 2 L : ℝ) := by exact_mod_cast hnat
    have hLcast : (L₀ : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL₀L
    have hscalePos : (0 : ℝ) < scale := by exact_mod_cast (by omega : 0 < scale)
    have h100 : (100 : ℝ) ≤ (scale : ℝ)*δ := (div_le_iff₀ hδ).1 hscaleSlack
    have hdivslack : (L₀ : ℝ)/(scale : ℝ) ≤ (L : ℝ)*(δ/100) := by
      apply (div_le_iff₀ hscalePos).2
      have hh := mul_le_mul_of_nonneg_left h100 (Nat.cast_nonneg L)
      nlinarith only [hh,hLcast]
    have hdiv : ((L₀/scale : ℕ) : ℝ) ≤ (L : ℝ)*(δ/100) := Nat.cast_div_le.trans hdivslack
    have hres : ((2*G : ℕ) : ℝ)*(Nat.clog 2 L : ℝ) ≤ (δ/100)*(L : ℝ) := hlin L hLlin
    have hbudget : ((sourceRecompressedRandomnessProgram C scale 2 z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length : ℝ) ≤ (L : ℝ)*(6+7*(δ/100)) := by linarith
    have hlog0 : 0 ≤ PCP.logInputSize source.length := by
      unfold PCP.logInputSize
      apply div_nonneg
      · apply Real.log_nonneg
        exact_mod_cast (show 1 ≤ max source.length 2 by omega)
      · exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    have hcoef : (1+δ/100)*(6+7*(δ/100)) ≤ 6+ε := by nlinarith only [hδ.le,hδ1,hδε]
    calc
      _ ≤ (L : ℝ)*(6+7*(δ/100)) := hbudget
      _ ≤ ((1+δ/100)*PCP.logInputSize source.length)*(6+7*(δ/100)) :=
        mul_le_mul_of_nonneg_right hinput (by positivity)
      _ = ((1+δ/100)*(6+7*(δ/100)))*PCP.logInputSize source.length := by ring
      _ ≤ (6+ε)*PCP.logInputSize source.length := mul_le_mul_of_nonneg_right hcoef hlog0
  · have hlogLa : Nat.clog 2 La ≤ Nat.clog 2 (A+2)+Nat.clog 2 (Nat.clog 2 L)+2 := by
      calc
        Nat.clog 2 La ≤ Nat.clog 2 ((A+2)*(Nat.clog 2 L+1)) := Nat.clog_mono_right 2 hLascaled
        _ ≤ Nat.clog 2 (A+2)+Nat.clog 2 (Nat.clog 2 L+1) := clog_mul_le _ _
        _ ≤ Nat.clog 2 (A+2)+(Nat.clog 2 (Nat.clog 2 L)+2) := Nat.add_le_add_left
          ((Nat.clog_mono_right 2 (by omega : Nat.clog 2 L+1 ≤ Nat.clog 2 L+2)).trans
            (clog_add_two_le _)) _
        _ = _ := by omega
    have hlogScaled : Nat.clog 2 La+1 ≤ B*(Nat.clog 2 (Nat.clog 2 L)+1) := by dsimp only [B]; nlinarith only [hlogLa]
    calc
      sourceRecompressedProofWidthValue C scale 2 z floor c₀ c₁ t ρ
          z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source ≤ K*(Nat.clog 2 La+1)^5 := (hphysical source).2
      _ ≤ K*(B*(Nat.clog 2 (Nat.clog 2 L)+1))^5 :=
        Nat.mul_le_mul_left K (Nat.pow_le_pow_left hlogScaled 5)
      _ = (K*B^5)*(Nat.clog 2 (Nat.clog 2 L)+1)^5 := by rw [mul_pow]; ring

end PCP.HarshaSudan.BinaryPolynomial

