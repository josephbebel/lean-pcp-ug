import PCP.MRTwoQuery.Reduction.SubconstantReader
import PCP.MRTwoQuery.Reduction.Hardness
import PCP.EncodedLabelCover.Succinct.SizeGap
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Frontier hardness of succinct projection games with shrinking error

For each `q`, the output-size gap promise with soundness `succinctLoglogError D q n`
is promise-NP-complete for some `D > 0`. The reduction compiles the runtime reader
into a circuit, then writes the endpoint table and circuit as a succinct instance.
-/

namespace PCP.MRTwoQuery

/-- For a polynomial-time `f` there is `D > 0` with
`sourceLoglogBase |f source| ≤ D · sourceLoglogBase |source|` for every `source`: a polynomial
output length changes the logarithmic scale by at most a constant factor. -/
theorem sourceLoglogBase_output_le_of_bound {f : List Bool → List Bool}
    (hf : ∃ A d : ℕ, ∀ source, (f source).length ≤ A*(source.length+1)^d) :
    ∃ D : ℕ, 0<D ∧ ∀ source,
      sourceLoglogBase (f source).length ≤ D*sourceLoglogBase source.length := by
  obtain ⟨A,d,hAd⟩ := hf
  let a := Nat.clog 2 (A+2)
  let D := a+2*d+1
  refine ⟨D,by dsimp only [D]; omega,?_⟩
  intro source
  let H := sourceLoglogBase source.length
  have hH : 2≤ H := Nat.le_max_right _ _
  have hbase : max source.length 2≤2^H :=
    (Nat.le_pow_clog (by decide : 1<2) _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))
  have hsum : source.length+1≤2^(H+1) := by
    rw [pow_succ]
    omega
  have hA : A≤2^a := (by omega : A≤ A+2).trans (Nat.le_pow_clog (by decide) _)
  have hm : (f source).length≤2^(a+(H+1)*d) := by
    calc
      (f source).length≤ A*(source.length+1)^d := hAd source
      _≤2^a*(2^(H+1))^d :=
        Nat.mul_le_mul hA (Nat.pow_le_pow_left hsum d)
      _=2^(a+(H+1)*d) := by rw [← pow_mul,← pow_add]
  have htwo : 2≤2^(a+(H+1)*d) := by
    calc
      2≤ A+2 := by omega
      _≤2^a := Nat.le_pow_clog (by decide) _
      _≤2^(a+(H+1)*d) := Nat.pow_le_pow_right (by decide) (by omega)
  have hclog : Nat.clog 2 (max (f source).length 2)≤ a+(H+1)*d :=
    Nat.clog_le_of_le_pow (max_le hm htwo)
  have hlinear : a+(H+1)*d≤ D*H := by
    have ha := Nat.mul_le_mul_left a (by omega : 1≤ H)
    have hd := Nat.mul_le_mul_left d (by omega : H+1≤2*H)
    dsimp only [D]
    nlinarith
  have hDH : 2≤ D*H := by
    have hD : 1≤ D := by dsimp only [D]; omega
    have hh := Nat.mul_le_mul_right H hD
    omega
  exact max_le (hclog.trans hlinear) hDH


open Turing.MultiTapeTM in
/-- The runtime Frontier reduction, with error measured at the source word length. -/
theorem exists_frontierThreeSAT_loglog_instance_reduction (q : ℕ) :
    ∃ f : List Bool → List Bool, ComputableInPolyTime f encBits encBits ∧
      ∀ source : List Bool,
        PCP.Succinct.canonicalize (f source) = f source ∧
        (PCP.Succinct.decode (f source)).Valid ∧
        (PCP.Succinct.decode (f source)).IsProjection ∧
        (source ∈ PCP.HarshaSudan.frontierThreeSATLanguage →
          (PCP.Succinct.decode (f source)).Satisfiable) ∧
        (source ∉ PCP.HarshaSudan.frontierThreeSATLanguage →
          (PCP.Succinct.decode (f source)).ValueAtMost (1/(sourceLoglogBase source.length:ℝ)^(q+1))) := by
  obtain ⟨count,arity,scale,degree,R,B,W,hcount,harity,hscale,hdegree,hR,hW,ht,hB,hfull,hsource⟩ :=
    exists_uniform_frontier_loglog_reader q
  obtain ⟨code,hcode,heval⟩ :=
    exists_frontierReaderRuntimeWireCircuitCode hscale hcount hdegree hR hW ht hB harity
  let target := fun source => frontierReaderSuccinctInstance scale count degree R B W code (arity source) source
  refine ⟨fun source => (target source).encode,
    frontierReaderSuccinctInstance_encode_runtime_computableInPolyTime
      hscale hcount hdegree hR hW ht hB hfull hcode harity, ?_⟩
  intro source
  obtain ⟨hpos,hyes,hno⟩ := hsource source
  obtain ⟨hgraphYes,hgraphNo⟩ := frontierReaderWordGraph_correct W scale count degree R
    (arity source) source hpos (B source.length) (1/(sourceLoglogBase source.length:ℝ)^(q+1))
  obtain ⟨hproj,hcomplete,hsound⟩ := frontierReaderSuccinctInstance_correct
    scale count degree R B W code (arity source) source hpos (fun input hlen hinput => by
      simpa only [hinput] using heval source input hlen)
  have hvalid := frontierReaderSuccinctInstance_valid scale count degree R B W code (arity source) source
  simp only [PCP.Succinct.canonicalize, PCP.Succinct.decode_encode]
  exact ⟨True.intro,hvalid,hproj,fun h => hcomplete (hgraphYes (hyes h)),
    fun h => hsound _ (hgraphNo (hno h))⟩

/-- The error `1 / sourceLoglogBase n ^ (q+1)` is at most `1/2`. -/
theorem sourceLoglogError_le_half (q n : ℕ) :
    1/(sourceLoglogBase n:ℝ)^(q+1)≤1/2 := by
  have hH : (2:ℝ)≤ sourceLoglogBase n := by
    exact_mod_cast (Nat.le_max_right (Nat.clog 2 (max n 2)) 2)
  have hpow : (2:ℝ)≤(sourceLoglogBase n:ℝ)^(q+1) := by
    rw [pow_succ]
    have hp : (1:ℝ)≤(sourceLoglogBase n:ℝ)^q := one_le_pow₀ (by linarith)
    nlinarith
  exact one_div_le_one_div_of_le (by norm_num) hpow


/-- The soundness threshold at encoding length `n`:
`min (1/2) (D^(q+1) / sourceLoglogBase n ^ (q+1))`, of order `(D / log₂ n)^(q+1)`. -/
noncomputable def succinctLoglogError (D q n : ℕ) : ℝ :=
  min (1/2) ((D:ℝ)^(q+1)/(sourceLoglogBase n:ℝ)^(q+1))

theorem succinctLoglogError_lt_one (D q n : ℕ) : succinctLoglogError D q n<1 :=
  (min_le_left _ _).trans_lt (by norm_num)

theorem sourceLoglogBase_tendsto_atTop :
    Filter.Tendsto sourceLoglogBase Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.mpr
  intro M
  apply Filter.eventually_atTop.mpr
  refine ⟨2^M,?_⟩
  intro n hn
  calc
    M=Nat.clog 2 (2^M) := (Nat.clog_pow 2 M (by decide)).symm
    _≤ Nat.clog 2 (max n 2) := Nat.clog_mono_right 2 (hn.trans (Nat.le_max_left _ _))
    _≤ sourceLoglogBase n := Nat.le_max_left _ _

/-- The soundness threshold `succinctLoglogError D q n` tends to `0` as `n → ∞`. -/
theorem succinctLoglogError_tendsto_zero (D q : ℕ) :
    Filter.Tendsto (succinctLoglogError D q) Filter.atTop (nhds 0) := by
  change Filter.Tendsto (fun n => min (1/2) ((D:ℝ)^(q+1)/(sourceLoglogBase n:ℝ)^(q+1)))
    Filter.atTop (nhds 0)
  have hratio := (tendsto_const_div_atTop_nhds_zero_nat (D:ℝ)).comp sourceLoglogBase_tendsto_atTop
  have hpow := hratio.pow (q+1)
  simpa only [succinctLoglogError,Function.comp_def,div_pow,zero_pow (by omega : q+1≠0),
    min_eq_right (by norm_num : (0:ℝ)≤1/2)] using
      (Filter.Tendsto.min (tendsto_const_nhds (x := (1/2:ℝ))) hpow)


open Turing.MultiTapeTM in
theorem frontierThreeSAT_polyTimeReducible_loglogGap (q : ℕ) :
    ∃ D : ℕ, 0<D ∧
      Cslib.Complexity.PromiseProblem.PolyTimeReducible encBits encBits
        (Cslib.Complexity.PromiseProblem.ofSet PCP.HarshaSudan.frontierThreeSATLanguage)
        (PCP.Succinct.frontierSizeGapPromise (succinctLoglogError D q) (succinctLoglogError_lt_one D q)) := by
  obtain ⟨f,hf,hcorrect⟩ := exists_frontierThreeSAT_loglog_instance_reduction q
  obtain ⟨D,hD,hsize⟩ := sourceLoglogBase_output_le_of_bound (f := f) (by
    simpa only [encBits_apply] using hf.polyBounded_length.exists_le)
  refine ⟨D,hD,f,hf,?_,?_⟩
  · intro source hsat
    obtain ⟨hcanonical,hvalid,hproj,hyes,hno⟩ := hcorrect source
    exact ⟨hcanonical,hproj,hyes hsat⟩
  · intro source hnot
    obtain ⟨hcanonical,hvalid,hproj,hyes,hno⟩ := hcorrect source
    refine ⟨hcanonical,hvalid,hproj,?_⟩
    have hsrc : (0:ℝ)<sourceLoglogBase source.length := by
      have hh := Nat.le_max_right (Nat.clog 2 (max source.length 2)) 2
      exact_mod_cast (by dsimp only [sourceLoglogBase]; omega : 0<sourceLoglogBase source.length)
    have htgt : (0:ℝ)<sourceLoglogBase (f source).length := by
      have hh := Nat.le_max_right (Nat.clog 2 (max (f source).length 2)) 2
      exact_mod_cast (by dsimp only [sourceLoglogBase]; omega : 0<sourceLoglogBase (f source).length)
    have hbound : 1/(sourceLoglogBase source.length:ℝ)^(q+1)≤
        succinctLoglogError D q (f source).length := by
      apply le_min (sourceLoglogError_le_half q source.length)
      apply (div_le_div_iff₀ (pow_pos hsrc _) (pow_pos htgt _)).mpr
      have hcast : (sourceLoglogBase (f source).length:ℝ)≤
          (D:ℝ)*(sourceLoglogBase source.length:ℝ) := by exact_mod_cast hsize source
      simpa only [one_mul,mul_pow] using pow_le_pow_left₀ htgt.le hcast (q+1)
    intro hv labels
    exact ((hno hnot) hv labels).trans hbound

open Turing.MultiTapeTM in
/-- Frontier promise-NP completeness at an inverse-polylogarithmic error in the instance size. -/
theorem exists_frontierLoglogGapPromise_npComplete (q : ℕ) :
    ∃ D : ℕ, 0 < D ∧
      let gap := PCP.Succinct.frontierSizeGapPromise
        (succinctLoglogError D q) (succinctLoglogError_lt_one D q)
      gap ∈ Cslib.Complexity.PromiseNP encBits ∧ Cslib.Complexity.PromiseProblem.NPHard encBits gap := by
  obtain ⟨D,hD,hred⟩ := frontierThreeSAT_polyTimeReducible_loglogGap q
  refine ⟨D,hD,PCP.Succinct.frontierSizeGapPromise_mem_PromiseNP _ _,?_⟩
  exact (Cslib.Complexity.PromiseProblem.npHard_ofSet_iff.mpr
    _root_.PCP.HarshaSudan.frontierThreeSATLanguage_npHard).trans hred

end PCP.MRTwoQuery
