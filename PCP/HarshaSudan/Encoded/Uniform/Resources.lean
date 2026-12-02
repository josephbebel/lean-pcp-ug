import PCP.HarshaSudan.Encoded.Cube.Schedule
import PCP.HarshaSudan.Encoded.Proof.Global
/-!
# Randomness and answer width of the two compressions

Each compression adds `O(L)` random bits to those of the verifier it compresses and produces answers
of width `O(L^5)`, where `L = ⌈log₂ (a+2)⌉` and `a` is the answer width of the compressed verifier
(`nativeCompression_resource_bounds`, then `sourceComposed_resource_bounds` and
`sourceRecompressed_resource_bounds`). Over both compressions, the randomness is that of the
three-prover Harsha–Sudan verifier, with coefficient one, plus `O(L)`, and the proof cells have
width `O((log L)^5)` with `L` the logarithm of the three-prover answer width
(`sourcePhysical_resource_bounds`).
-/

namespace PCP.HarshaSudan.BinaryPolynomial
open UniqueGames.DKKMS AroraSudan AroraSafra
/-- The point sampler over `(ZMod q)^m` uses at most `m·⌈log₂ q⌉ + t` random bits. -/
theorem primePointRandomnessProgram_le (t : ℕ) (qword mword cap : List Bool)
    (hq : 2 ≤ qword.length) :
    (primeSamplerRandomnessProgram t (wirePair qword (wirePair mword cap))).length ≤
      mword.length*Nat.clog 2 qword.length+t := by
  have hcount : primeSampleCount qword.length mword.length cap.length ≤ qword.length^mword.length := by
    simp only [primeSampleCount,max_eq_right hq]
    exact max_le (Nat.one_le_pow _ _ (by omega)) (min_le_left _ _)
  change (primeSamplerRandomnessProgram t
    (UniqueGames.DKKMS.wirePair qword (UniqueGames.DKKMS.wirePair mword cap))).length ≤ _
  simp only [primeSamplerRandomnessProgram, UniqueGames.DKKMS.wirePairPrefix_wirePair,
    UniqueGames.DKKMS.wirePairSuffix_wirePair, List.length_replicate]
  exact Nat.add_le_add_right
    ((Nat.clog_mono_right 2 hcount).trans (clog_pow_le _ _)) t

/-- The joint sampler of the composition uses at most
`r + r₂ + ⌈log₂ q⌉·(m(p+3)+3) + t` random bits, where `r` and `r₂` are the outer and inner
randomness. -/
theorem primeJointRandomnessProgram_le (p a₂ t : ℕ) (qword mword rword r₂word cap : List Bool)
    (hq : 2 ≤ qword.length) :
    (primeComposedRandomnessProgram p a₂ t
      (wirePair qword (wirePair mword (wirePair rword (wirePair r₂word cap))))).length ≤
      rword.length+r₂word.length+Nat.clog 2 qword.length*(mword.length*(p+3)+3)+t := by
  let q := qword.length
  let m := mword.length
  let r := rword.length
  let r₂ := r₂word.length
  let c := cap.length
  let cq := Nat.clog 2 q
  have hq2 : 2 ≤ q := hq
  have hcount : primeComposedCountValue p a₂ q m r r₂ c ≤
      2^r*2^r₂*(q^m)^(p+3)*q^2*q := by
    simp only [primeComposedCountValue,max_eq_right hq2]
    apply max_le
    · have hp : 0 < 2^r*2^r₂*(q^m)^(p+3)*q^2*q := by positivity
      omega
    · apply (min_le_left _ _).trans
      gcongr
      · exact min_le_left _ _
      · exact min_le_left _ _
      · exact min_le_left _ _
      · exact max_le (by omega) (Nat.sub_le _ _)
  have hqpow : q ≤ 2^cq := Nat.le_pow_clog (by norm_num) _
  have hpow : 2^r*2^r₂*(q^m)^(p+3)*q^2*q ≤ 2^(r+r₂+cq*(m*(p+3)+3)) := by
    calc
      2^r*2^r₂*(q^m)^(p+3)*q^2*q ≤
          2^r*2^r₂*((2^cq)^m)^(p+3)*(2^cq)^2*2^cq := by gcongr
      _ = _ := by
        simp only [← pow_mul,← pow_add]
        congr 1
        ring
  simp only [primeComposedRandomnessProgram, frontierComposedRandomnessWidth,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate]
  exact Nat.add_le_add_right (Nat.clog_le_of_le_pow (hcount.trans hpow)) t
/-- One compression, at the field and cube geometry computed from the answer width `a`: there is a
constant `K` such that for every `a`, with `L = ⌈log₂ (|a|+2)⌉`, the field size is prime, the
joint sampler uses at most `|outer| + K·L` random bits, and the composed answer width
`composedAnswerBitBudget` is at most `K·L^5`. -/
theorem nativeCompression_resource_bounds (p z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (hfloor : 4 ≤ floor) :
    ∃ K : ℕ, ∀ a outer pointCap totalCap : List Bool,
      let L := Nat.clog 2 (a.length+2)
      let M := max floor L
      let b := Nat.clog 2 M
      let mv := (z+6)*(M/b)+1
      let k := 2^(b+1)
      let d := 6*(4*mv*(k-1))+1
      let qword := compressionCubeFieldProgram p z floor c₀ c₁ ρ a
      qword.length.Prime ∧
      (primeComposedRandomnessProgram p 5 (t+1)
        (wirePair qword (wirePair (List.replicate (8*mv+1) false)
          (wirePair outer (wirePair
            (primeSamplerRandomnessProgram t
              (wirePair qword (wirePair (List.replicate (4*mv) false) pointCap))) totalCap))))).length ≤
        outer.length+K*L ∧
      composedAnswerBitBudget (Nat.clog 2 qword.length) d (d*(5+p)) ≤ K*L^5 := by
  let A := 1+Nat.clog 2 (compressionFieldCoefficient c₁ ρ)+
    (c₁+2)*(Nat.clog 2 (p+c₀+3000*(z+8)+10)+3)
  let B := 3*(c₁+2)
  let G := (8*(z+6)+9)*(A+B)
  let H := 20200*(p+6)*(z+7)^2*(A+B)+2
  let R := (p+7)*G*(floor+1)+(2*t+1)
  let S := H*(floor+1)^5
  refine ⟨max R S,?_⟩
  intro a outer pointCap totalCap L M b mv k d qword
  have hL : 1 ≤ L := Nat.clog_pos (by norm_num) (by omega)
  have hM4 : 4 ≤ M := hfloor.trans (le_max_left _ _)
  have hM : M ≤ (floor+1)*L := by
    have hmax : M ≤ floor+L := by dsimp only [M]; omega
    nlinarith
  have hq : qword.length.Prime := by
    dsimp only [qword]
    rw [compressionCubeFieldProgram_reflect]
    exact (compressionFieldProgram_prime_bounds p 5 c₀ c₁ ρ _ _ _).1
  have hq2 : 2 ≤ qword.length := hq.two_le
  have hqlog : Nat.clog 2 qword.length ≤ A+B*b :=
    compressionCubeFieldProgram_clog p z floor c₀ c₁ ρ hfloor a
  have hgeometry := cube_randomness_answer_le z M b A B (Nat.clog 2 qword.length) hM4 rfl hqlog
  have hanswer := cube_composedAnswerBitBudget_le p z M b A B
    (Nat.clog 2 qword.length) hM4 rfl hqlog
  refine ⟨hq,?_,?_⟩
  · let inner := primeSamplerRandomnessProgram t
      (wirePair qword (wirePair (List.replicate (4*mv) false) pointCap))
    have hi : inner.length ≤ 4*mv*Nat.clog 2 qword.length+t := by
      simpa only [List.length_replicate] using
        primePointRandomnessProgram_le t qword (List.replicate (4*mv) false) pointCap hq2
    have hj := primeJointRandomnessProgram_le p 5 (t+1) qword
      (List.replicate (8*mv+1) false) outer inner totalCap hq2
    simp only [List.length_replicate] at hj
    have hc : 4*mv+(8*mv+1)*(p+3)+3 ≤ (8*mv+1)*(p+7) := by nlinarith
    have hcm := Nat.mul_le_mul_right (Nat.clog 2 qword.length) hc
    have hgeom : (8*mv+1)*Nat.clog 2 qword.length ≤ G*M := hgeometry.1
    have hfactor := Nat.mul_le_mul_left (p+7) hgeom
    have hscale := Nat.mul_le_mul_left ((p+7)*G) hM
    have hR : R ≤ max R S := le_max_left _ _
    have hRmul := Nat.mul_le_mul_right L hR
    have hfixed : 2*t+1 ≤ (2*t+1)*L := Nat.le_mul_of_pos_right _ hL
    have hpre : (primeComposedRandomnessProgram p 5 (t+1)
        (wirePair qword (wirePair (List.replicate (8*mv+1) false)
          (wirePair outer (wirePair inner totalCap))))).length ≤ outer.length+R*L := by
      dsimp only [R]
      nlinarith
    exact hpre.trans (Nat.add_le_add_left hRmul outer.length)
  · have hpow := Nat.pow_le_pow_left hM 5
    have hmul := Nat.mul_le_mul_left H hpow
    have hS : S ≤ max R S := le_max_right _ _
    have hSmul := Nat.mul_le_mul_right (L^5) hS
    change composedAnswerBitBudget _ _ _ ≤ _
    calc
      composedAnswerBitBudget (Nat.clog 2 qword.length) d (d*(5+p)) ≤ H*M^5 := hanswer
      _ ≤ H*((floor+1)*L)^5 := hmul
      _ = S*L^5 := by dsimp only [S]; rw [mul_pow]; ring
      _ ≤ (max R S)*L^5 := hSmul

attribute [local irreducible] sourceHSAnswerWidthProgram sourceHSOuterRandomRuler
  sourceComposedRandomnessProgram sourceComposedAnswerWidthValue sourceComposedConfigProgram
  sourceComposedDegreeProgram sourceComposedCapProgram compressionCubeFieldProgram
  sourceRecompressedRandomnessProgram sourceRecompressedProofWidthValue sourceRecompressedConfigProgram
  sourceRecompressedCapProgram

/-- The first compression: its randomness exceeds that of the three-prover verifier by at most
`K·L`, and its answer width is at most `K·L^5`, where `L = ⌈log₂ (a+2)⌉` and `a` is the
three-prover answer width. -/
theorem sourceComposed_resource_bounds (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (hfloor : 4 ≤ floor) :
    ∃ K : ℕ, ∀ source : List Bool,
      let L := Nat.clog 2 ((sourceHSAnswerWidthProgram C scale u true source).length+2)
      (sourceComposedRandomnessProgram C scale u z floor c₀ c₁ t ρ source).length ≤
        (sourceHSOuterRandomRuler C scale u source).length+K*L ∧
      sourceComposedAnswerWidthValue C scale u z floor c₀ c₁ t ρ source ≤ K*L^5 := by
  obtain ⟨K,hK⟩ := nativeCompression_resource_bounds 3 z floor c₀ c₁ t ρ hfloor
  refine ⟨K,fun source => ?_⟩
  let a := List.replicate (sourceHSAnswerWidthProgram C scale u true source).length false
  have hbounds := hK a (sourceHSOuterRandomRuler C scale u source)
    (compressionPointCapProgram 3 z floor c₀ c₁ ρ a)
    (sourceComposedCapProgram C scale u z floor c₀ c₁ t ρ source)
  constructor
  · simpa only [sourceComposedRandomnessProgram,sourceComposedConfigProgram, compressionGeometryProgram_reflect,wirePairPrefix_wirePair,wirePairSuffix_wirePair,List.length_replicate,a]
      using hbounds.2.1
  · simpa only [sourceComposedAnswerWidthValue,sourceComposedDegreeProgram_eq C scale u z floor source rfl,
      sourceComposedConfigProgram, wirePairPrefix_wirePair,wirePairSuffix_wirePair,List.length_replicate,a,Nat.mul_comm]
      using hbounds.2.2

/-- The second compression: its randomness exceeds that of the first by at most `K·L`, and its
proof-cell width is at most `K·L^5`, where `L = ⌈log₂ (A+2)⌉` and `A` is the answer width of the
first compression. -/
theorem sourceRecompressed_resource_bounds (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ) (hfloor₂ : 4 ≤ floor₂) :
    ∃ K : ℕ, ∀ source : List Bool,
      let L := Nat.clog 2 (sourceComposedAnswerWidthValue C scale u z floor c₀ c₁ t ρ source+2)
      (sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length ≤
        (sourceComposedRandomnessProgram C scale u z floor c₀ c₁ t ρ source).length+K*L ∧
      sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source ≤ K*L^5 := by
  obtain ⟨K,hK⟩ := nativeCompression_resource_bounds 6 z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ hfloor₂
  refine ⟨K,fun source => ?_⟩
  let a := List.replicate (sourceComposedAnswerWidthValue C scale u z floor c₀ c₁ t ρ source) false
  have hbounds := hK a (sourceComposedRandomnessProgram C scale u z floor c₀ c₁ t ρ source)
    (compressionPointCapProgram 6 z₂ floor₂ c₂₀ c₂₁ ρ₂ a)
    (sourceRecompressedCapProgram C scale u z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source)
  constructor
  · simpa only [sourceRecompressedRandomnessProgram,sourceRecompressedConfigProgram,
      compressionGeometryProgram_reflect,wirePairPrefix_wirePair,wirePairSuffix_wirePair,List.length_replicate,a]
      using hbounds.2.1
  · rw [sourceRecompressedProofWidthValue_canonical C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source hbounds.1]
    simpa only [a,List.length_replicate,Nat.mul_comm] using hbounds.2.2

/-- Both compressions together: the randomness exceeds that of the three-prover verifier by at most
`K·L`, and the proof-cell width is at most `K·(⌈log₂ L⌉ + 1)^5`, where `L = ⌈log₂ (a+2)⌉` and `a`
is the three-prover answer width. -/
theorem sourcePhysical_resource_bounds (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ)
    (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ : ℝ)
    (hfloor : 4 ≤ floor) (hfloor₂ : 4 ≤ floor₂) :
    ∃ K : ℕ, ∀ source : List Bool,
      let L := Nat.clog 2 ((sourceHSAnswerWidthProgram C scale u true source).length+2)
      (sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length ≤
        (sourceHSOuterRandomRuler C scale u source).length+K*L ∧
      sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source ≤ K*(Nat.clog 2 L+1)^5 := by
  obtain ⟨K₁,hfirst⟩ := sourceComposed_resource_bounds C scale u z floor c₀ c₁ t ρ hfloor
  obtain ⟨K₂,hsecond⟩ := sourceRecompressed_resource_bounds C scale u z floor c₀ c₁ t ρ
    z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ hfloor₂
  let c := Nat.clog 2 K₁+7
  let R := K₁+K₂*c
  let A := K₂*c^5
  refine ⟨max R A,fun source => ?_⟩
  let L := Nat.clog 2 ((sourceHSAnswerWidthProgram C scale u true source).length+2)
  let L₂ := Nat.clog 2 (sourceComposedAnswerWidthValue C scale u z floor c₀ c₁ t ρ source+2)
  have hL : 1 ≤ L := Nat.clog_pos (by norm_num) (by omega)
  have hlog : L₂ ≤ Nat.clog 2 K₁+5*Nat.clog 2 L+2 := by
    calc
      L₂ ≤ Nat.clog 2 (sourceComposedAnswerWidthValue C scale u z floor c₀ c₁ t ρ source)+2 :=
        clog_add_two_le _
      _ ≤ Nat.clog 2 (K₁*L^5)+2 := Nat.add_le_add_right
        (Nat.clog_mono_right 2 (hfirst source).2) 2
      _ ≤ Nat.clog 2 K₁+Nat.clog 2 (L^5)+2 :=
        Nat.add_le_add_right (clog_mul_le _ _) 2
      _ ≤ Nat.clog 2 K₁+5*Nat.clog 2 L+2 := by
        gcongr
        exact clog_pow_le _ _
  have hclog : Nat.clog 2 L ≤ L := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  have hlinear : L₂ ≤ c*L := by
    have hconst := Nat.le_mul_of_pos_right (Nat.clog 2 K₁+2) hL
    dsimp only [c]
    nlinarith
  have hiterated : L₂ ≤ c*(Nat.clog 2 L+1) := by dsimp only [c]; nlinarith
  constructor
  · have h₁ := (hfirst source).1
    have h₂ := (hsecond source).1
    have hfield := Nat.mul_le_mul_left K₂ hlinear
    change (sourceComposedRandomnessProgram C scale u z floor c₀ c₁ t ρ source).length ≤
      (sourceHSOuterRandomRuler C scale u source).length+K₁*L at h₁
    change (sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ
      z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length ≤
      (sourceComposedRandomnessProgram C scale u z floor c₀ c₁ t ρ source).length+K₂*L₂ at h₂
    have hpre : (sourceRecompressedRandomnessProgram C scale u z floor c₀ c₁ t ρ
        z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source).length ≤
        (sourceHSOuterRandomRuler C scale u source).length+R*L := by
      dsimp only [R]
      nlinarith
    exact hpre.trans (Nat.add_le_add_left (Nat.mul_le_mul_right L (le_max_left R A)) _)
  · calc
      sourceRecompressedProofWidthValue C scale u z floor c₀ c₁ t ρ
          z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ source ≤ K₂*L₂^5 := (hsecond source).2
      _ ≤ K₂*(c*(Nat.clog 2 L+1))^5 :=
        Nat.mul_le_mul_left K₂ (Nat.pow_le_pow_left hiterated 5)
      _ = A*(Nat.clog 2 L+1)^5 := by dsimp only [A]; rw [mul_pow]; ring
      _ ≤ (max R A)*(Nat.clog 2 L+1)^5 :=
        Nat.mul_le_mul_right _ (le_max_right _ _)

end PCP.HarshaSudan.BinaryPolynomial

