import PCP.HarshaSudan.Theorem2
import PCP.HarshaSudan.Encoded.Inner.FrontierRandomness
import PCP.HarshaSudan.Encoded.Uniform.InputResources

/-!
# Randomness of the composed verifier

The composed verifier of Harsha–Sudan, *Small PCPs with low query complexity* (Lemma 6), uses the
outer verifier's random bits followed by `innerBits p a = p·2^a + 5·2^(p a)` bits for the inner
random tables, where `a` is the answer width. `composedSourceRandomnessProgram` writes this tape
length in `FP`, with the inner part capped at `⌈log₂ (|source| + 2)⌉` so that the program is
polynomial time on every input. For answer widths of order `(log log log n)⁵` the inner part is
`o(log n)` and the cap is eventually not reached (`sourceInnerBits_eventual`). For the nine-prover
nine-prover verifier, `sourceRecompressed_innerRandomness_resources` shows that
on large enough sources the total randomness is at most `(6+ε) log n`, where `n` is the encoded
length of the source (the bound of `theorem2`; see `ERRATA.md` E163 for the paper's `3 + ε`).
-/

namespace PCP.HarshaSudan.BinaryPolynomial
open UniqueGames.DKKMS Filter
/-- If the answer width satisfies `a ≤ K (⌈log₂ ⌈log₂ ⌈log₂ (200(n+2))⌉⌉⌉ + 1)⁵`, then for all
large `n` the inner randomness `innerBits p a` is at most `⌈log₂ (n+2)⌉` and at most
`ε · log₂ n`. -/
theorem sourceInnerBits_eventual (p K : ℕ) (hp : 1≤p) (ε : ℝ) (hε : 0<ε) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → ∀ a : ℕ,
      a ≤ K*(Nat.clog 2 (Nat.clog 2 (Nat.clog 2 (200*(n+2))))+1)^5 →
      innerBits p a ≤ Nat.clog 2 (n+2) ∧
        (innerBits p a : ℝ) ≤ ε*PCP.logInputSize n := by
  let δ := min ε 1
  have hδ : 0<δ := lt_min hε (by norm_num)
  have hδ1 : δ≤1 := min_le_right _ _
  have hδε : δ≤ε := min_le_left _ _
  let C₁ : ℝ := 2/Real.log 2
  have hC₁ : 0<C₁ := by dsimp [C₁]; positivity
  have hg₁ : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg₂ : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hg₁
  obtain ⟨N₁,h₁⟩ := exists_eventual_clogInputBound 400 (by norm_num) 1 (by norm_num)
  obtain ⟨C₂,hC₂,N₂,h₂⟩ := exists_clog_step C₁ 1 hC₁ hg₁
  obtain ⟨C₃,hC₃,N₃,h₃⟩ := exists_clog_step C₂ 1 hC₂ hg₂
  obtain ⟨N₄,h₄⟩ := Filter.eventually_atTop.mp (logloglog_nat_tendsto_atTop.eventually_ge_atTop 1)
  let A := ⌈(K:ℝ)*(C₃+1)^5⌉₊
  obtain ⟨N₅,h₅⟩ := exists_schedule_bound p (p+5) A 5 δ hδ
  refine ⟨max 2 (max N₁ (max N₂ (max N₃ (max N₄ N₅)))),?_⟩
  intro n hn a ha
  have hn2 : 2≤n := (le_max_left _ _).trans hn
  have hn₁ : N₁≤n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn₂ : N₂≤n := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn₃ : N₃≤n := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have hn₄ : N₄≤n := by omega
  have hn₅ : N₅≤n := by omega
  let L₁ := Nat.clog 2 (200*(n+2))
  let L₂ := Nat.clog 2 L₁
  let L₃ := Nat.clog 2 L₂
  let x := Real.log (Real.log (Real.log (n:ℝ)))
  have hx : 1≤x := h₄ n hn₄
  have hL₁ : (L₁:ℝ)≤C₁*Real.log n := by
    have hm : 200*(n+2)≤400*n := by omega
    have hmon := Nat.clog_mono_right 2 hm
    have hh := h₁ n hn₁
    have heq : PCP.logInputSize n=Real.log n/Real.log 2 := by
      simp only [PCP.logInputSize,max_eq_left hn2]
    rw [heq] at hh
    change (L₁:ℝ)≤_
    calc
      (L₁:ℝ) ≤ Nat.clog 2 (400*n) := by exact_mod_cast hmon
      _ ≤ (1+1)*(Real.log n/Real.log 2) := hh
      _ = C₁*Real.log n := by dsimp [C₁]; ring
  have hL₂ : (L₂:ℝ)≤C₂*Real.log (Real.log n) := by
    have hh := h₂ n hn₂ L₁ (by simpa only [Real.rpow_one] using hL₁)
    have hm : (L₂:ℝ) ≤ (Nat.clog 2 (L₁+2):ℝ) := by
      exact_mod_cast Nat.clog_mono_right 2 (by omega : L₁≤L₁+2)
    exact hm.trans hh
  have hL₃ : (L₃:ℝ)≤C₃*x := by
    have hh := h₃ n hn₃ L₂ (by simpa only [Real.rpow_one] using hL₂)
    have hm : (L₃:ℝ) ≤ (Nat.clog 2 (L₂+2):ℝ) := by
      exact_mod_cast Nat.clog_mono_right 2 (by omega : L₂≤L₂+2)
    exact hm.trans hh
  have hplus : (L₃:ℝ)+1≤(C₃+1)*x := by nlinarith only [hL₃,hx]
  have hA : (K:ℝ)*(C₃+1)^5≤(A:ℝ) := Nat.le_ceil _
  have haReal : (a:ℝ)≤(A:ℝ)*x^5 := by
    have hcast : (a:ℝ)≤(K:ℝ)*((L₃:ℝ)+1)^5 := by exact_mod_cast ha
    calc
      (a:ℝ) ≤ (K:ℝ)*((L₃:ℝ)+1)^5 := hcast
      _ ≤ (K:ℝ)*((C₃+1)*x)^5 := by gcongr
      _ = ((K:ℝ)*(C₃+1)^5)*x^5 := by rw [mul_pow]; ring
      _ ≤ (A:ℝ)*x^5 := mul_le_mul_of_nonneg_right hA (by positivity)
  have haSchedule : (a:ℝ)≤(A:ℝ)*Real.log (Real.log (Real.log (n:ℝ)))^(5:ℝ) := by
    change (a:ℝ) ≤ (A:ℝ)*x^((5:ℕ):ℝ)
    rw [Real.rpow_natCast]
    exact haReal
  have hinner : (innerBits p a:ℝ)≤δ*PCP.logInputSize n := by
    have hh : (innerBits p a:ℝ) ≤ ((p+5)*2^(p*a):ℕ) := by exact_mod_cast innerBits_le p a hp
    exact hh.trans (h₅ n hn₅ a haSchedule)
  have hlog : 0≤PCP.logInputSize n := by
    exact div_nonneg (Real.log_natCast_nonneg _) (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  have hclog : PCP.logInputSize n ≤ (Nat.clog 2 (n+2):ℝ) := by
    have hh : PCP.logInputSize n ≤ (Nat.clog 2 (max n 2):ℝ) := by
      change Real.logb 2 (max n 2:ℕ) ≤ (Nat.clog 2 (max n 2):ℝ)
      rw [← Real.natCeil_logb_natCast]
      exact Nat.le_ceil _
    have hm := Nat.clog_mono_right 2 (by omega : max n 2≤n+2)
    exact (show PCP.logInputSize n≤(Nat.clog 2 (max n 2):ℝ) from hh).trans (by exact_mod_cast hm)
  constructor
  · have hh : δ*PCP.logInputSize n ≤ PCP.logInputSize n := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hδ1 hlog
    exact_mod_cast hinner.trans (hh.trans hclog)
  · exact hinner.trans (mul_le_mul_of_nonneg_right hδε hlog)

theorem composedSourceInnerRandomnessValue_inactive (p : ℕ) (hp : 1≤p)
    (width : List Bool → ℕ) (source : List Bool)
    (h : innerBits p (width source)≤Nat.clog 2 (source.length+2)) :
    composedSourceInnerRandomnessValue p width source=innerBits p (width source) := by
  have hfirst : 2^(width source)≤Nat.clog 2 (source.length+2) := by
    have hh := Nat.le_mul_of_pos_left (2^(width source)) (by omega : 0<p)
    unfold innerBits at h
    omega
  have hsecond : 2^(p*width source)≤Nat.clog 2 (source.length+2) := by
    unfold innerBits at h
    omega
  simp only [composedSourceInnerRandomnessValue,min_eq_left hfirst,min_eq_left hsecond]
  exact min_eq_left h
/-- With `C = 40`, `u = 2`, `2 ≤ scale`, `100 / min (ε/2) 1 ≤ scale`, `4 ≤ floor` and
`4 ≤ floor₂`, there is `N` such that every source with `N ≤ size(decode source)` has uncapped
inner randomness `innerBits 9 a` and total composed randomness at most `(6+ε) log₂ |source|`. -/
theorem sourceRecompressed_innerRandomness_resources
    (scale z floor c₀ c₁ t : ℕ) (ρ : ℝ) (z₂ floor₂ c₂₀ c₂₁ t₂ : ℕ) (ρ₂ ε : ℝ)
    (hscale : 2 ≤ scale) (hε : 0<ε)
    (hscaleSlack : 100/min (ε/2) 1 ≤ (scale:ℝ)) (hfloor : 4≤floor) (hfloor₂ : 4≤floor₂) :
    let width := sourceRecompressedProofWidthValue 40 scale 2 z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
    let ruler := sourceRecompressedRandomnessProgram 40 scale 2 z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂
    ∃ N : ℕ, ∀ source : List Bool,
      N≤PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source) →
      composedSourceInnerRandomnessValue 9 width source=innerBits 9 (width source) ∧
      ((composedSourceRandomnessProgram 9 width ruler source).length:ℝ) ≤
        (6+ε)*PCP.logInputSize source.length := by
  intro width ruler
  obtain ⟨Ninput,K,hinput⟩ := sourcePhysical_input_resource_bounds
    40 scale z floor c₀ c₁ t ρ z₂ floor₂ c₂₀ c₂₁ t₂ ρ₂ (ε/2)
      (by norm_num) hscale (by positivity) hscaleSlack hfloor hfloor₂
  obtain ⟨Nbits,hbits⟩ := sourceInnerBits_eventual 9 K (by norm_num) (ε/2) (by positivity)
  refine ⟨max Ninput (2*Nbits+3),?_⟩
  intro source hn
  have hi := hinput source ((le_max_left _ _).trans hn)
  have hlen : Nbits ≤ source.length := by
    have hh := PCP.DHK.EncodedThreeSAT.decode_size_le source
    have hc := (le_max_right _ _).trans hn
    omega
  have hin := hbits source.length hlen (width source) hi.2
  have heq := composedSourceInnerRandomnessValue_inactive 9 (by norm_num) width source hin.1
  refine ⟨heq,?_⟩
  simp only [composedSourceRandomnessProgram,List.length_append,List.length_replicate,heq,Nat.cast_add]
  calc
    ((ruler source).length:ℝ)+(innerBits 9 (width source):ℝ) ≤
        (6+ε/2)*PCP.logInputSize source.length+(ε/2)*PCP.logInputSize source.length :=
      add_le_add hi.1 hin.2
    _ = (6+ε)*PCP.logInputSize source.length := by ring
end PCP.HarshaSudan.BinaryPolynomial
