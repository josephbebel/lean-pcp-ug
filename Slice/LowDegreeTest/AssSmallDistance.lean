import PCP.DinurReingold.Codes.GilbertVarshamov
import PCP.DinurReingold.Codes.Assembly
import Mathlib.LinearAlgebra.Dual.Lemmas
import Slice.LowDegreeTest.BooleanCube.Junta
import Codes.ListDecoding.EventList
import PCP.Hastad.Fourier
import PCP.DinurReingold.Aggregation.Basic
import Probability.Average.Lemmas
import Boolean.Fourier.LowDegreeConsistency

/-!
# Binary codes for the small-distance case of the grid tester

This file builds the finite coding objects used in the small-distance analysis of the
low-degree test over grids of Amireddy, Srinivasan and Sudan [ASS23], which
`Slice.LowDegreeTest.GridTester` applies.

* Gilbert–Varshamov codes (via `PCP.DinurReingold.exists_gvCode`): a binary linear code of
  length `10n`, dimension `5n+1` and minimum weight `n+1` (`exists_assPrimalCode`), and a
  two-sided variant of length `128n` and dimension `12n` whose nonzero words have weight in
  `[32n, 96n]` (`exists_assBalancedCodeWithHittingCharacter`).
* The four-block padding `assPaddedWord`, which puts the weight of every nonzero padded word of
  the first code in `[2(n+1), 20n]` out of `40n` coordinates (`exists_assPaddedCode`).
* A hitting character: a linear functional `η` on the code that is not a sum of at most `d`
  coordinate functionals. Its signed sum vanishes on every fiber obtained by fixing at most `d`
  coordinates (`ass_fiber_character_sum_eq_zero`), so a degree-`d` function cannot be nonzero
  at exactly one code query (`ass_junta_not_singleton_on_code`,
  `ass_junta_not_singleton_on_directCode`).
* Probability estimates: the exact-one Bonferroni inequality, the small-set expansion bound
  `⟨1_A, T_τ 1_A⟩ ≤ δ^(2/(1+τ))`, and its consequence `δ^(20/19)` for the pair of queries
  given by two distinct padded codewords (`ass_distinct_codeQuery_pair_le`).

## References

* [ASS23] P. Amireddy, S. Srinivasan, M. Sudan, *Low-Degree Testing over Grids*.
-/

namespace Slice.LowDegreeTest

open scoped BigOperators

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

noncomputable local instance assSubmoduleFintype {D : ℕ}
    (S : Submodule (ZMod 2) (Fin D → ZMod 2)) : Fintype S :=
  Fintype.ofInjective (fun x : S => x.1) Subtype.val_injective

noncomputable local instance assSubmoduleAddCommGroup {D : ℕ}
    (S : Submodule (ZMod 2) (Fin D → ZMod 2)) : AddCommGroup S := by
  let moduleFn : Module (ZMod 2) (Fin D → ZMod 2) := inferInstance
  let group := @Submodule.addCommGroup (ZMod 2) (Fin D → ZMod 2)
    inferInstance inferInstance moduleFn S
  exact { group with toAddCommMonoid := S.addCommMonoid }

noncomputable local instance assDualFintype {D : ℕ}
    (S : Submodule (ZMod 2) (Fin D → ZMod 2)) :
    Fintype (Module.Dual (ZMod 2) S) :=
  Fintype.ofInjective
    (fun f : Module.Dual (ZMod 2) S => (f : S → ZMod 2))
    LinearMap.coe_injective

/-! ### Two-sided Gilbert--Varshamov codes for ASS23 Claim 3.7 -/

/-- Adding the all-ones word complements the support of a binary vector. -/
theorem ass_gvWeight_add_one {D : ℕ} (x : Fin D → ZMod 2) :
    PCP.DinurReingold.gvWeight (x + 1) = D - PCP.DinurReingold.gvWeight x := by
  unfold PCP.DinurReingold.gvWeight
  have hfilter :
      (Finset.univ.filter fun i : Fin D => (x + 1) i ≠ 0) =
        Finset.univ.filter (fun i : Fin D => ¬ x i ≠ 0) := by
    ext i
    rcases PCP.DinurReingold.zmod_two_eq_zero_or_one (x i) with hi | hi
    · simp [hi]
    · simp [hi, PCP.DinurReingold.zmod_two_add_self]
  rw [hfilter]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin D))) (fun i => x i ≠ 0)
  simp only [Finset.card_univ, Fintype.card_fin] at hpart
  omega

/-- Candidate vectors forbidden by one current codeword in the balanced
Gilbert--Varshamov construction: the low-weight ball and its high-weight
complement. -/
def assBalancedGvBall (D dist : ℕ) (c : Fin D → ZMod 2) :
    Finset (Fin D → ZMod 2) :=
  PCP.DinurReingold.gvBall D dist c ∪ PCP.DinurReingold.gvBall D dist (c + 1)

/-- One balanced forbidden region has at most twice the ordinary Hamming-ball
volume. -/
theorem assBalancedGvBall_card_le (D dist : ℕ) (c : Fin D → ZMod 2) :
    (assBalancedGvBall D dist c).card ≤
      2 * ∑ j ∈ Finset.range dist, D.choose j := by
  unfold assBalancedGvBall
  calc
    (PCP.DinurReingold.gvBall D dist c ∪
        PCP.DinurReingold.gvBall D dist (c + 1)).card ≤
        (PCP.DinurReingold.gvBall D dist c).card +
          (PCP.DinurReingold.gvBall D dist (c + 1)).card :=
      Finset.card_union_le _ _
    _ = 2 * (PCP.DinurReingold.gvBall D dist 0).card := by
      rw [PCP.DinurReingold.gvBall_card_eq D dist c,
        PCP.DinurReingold.gvBall_card_eq D dist (c + 1)]
      omega
    _ ≤ 2 * ∑ j ∈ Finset.range dist, D.choose j :=
      Nat.mul_le_mul_left 2 (PCP.DinurReingold.card_gvBall_zero_le D dist)

/-- The balanced Gilbert--Varshamov extension step.  Besides excluding the
usual radius-`dist-1` balls, it excludes their translates by the all-ones
word, so every new nonzero codeword has weight in `[dist, D-dist]`. -/
theorem exists_assBalancedGvExtend {D dist : ℕ} (hdist : 0 < dist)
    (C : Submodule (ZMod 2) (Fin D → ZMod 2))
    (hcount : 2 ^ Module.finrank (ZMod 2) C *
      (2 * ∑ j ∈ Finset.range dist, D.choose j) < 2 ^ D)
    (hC : ∀ x ∈ C, x ≠ 0 →
      dist ≤ PCP.DinurReingold.gvWeight x ∧
        PCP.DinurReingold.gvWeight x ≤ D - dist) :
    ∃ C' : Submodule (ZMod 2) (Fin D → ZMod 2), C ≤ C' ∧
      Module.finrank (ZMod 2) C' = Module.finrank (ZMod 2) C + 1 ∧
      ∀ x ∈ C', x ≠ 0 →
        dist ≤ PCP.DinurReingold.gvWeight x ∧
          PCP.DinurReingold.gvWeight x ≤ D - dist := by
  classical
  let moduleFn : Module (ZMod 2) (Fin D → ZMod 2) := inferInstance
  let : Module (ZMod 2) (Fin D → ZMod 2) := moduleFn
  set Sc : Finset (Fin D → ZMod 2) :=
    Finset.univ.filter (fun x => x ∈ C) with hScdef
  have hScard : Sc.card = 2 ^ Module.finrank (ZMod 2) C := by
    rw [hScdef, ← Fintype.card_subtype]
    let addC : AddCommGroup C := assSubmoduleAddCommGroup C
    let moduleC : Module (ZMod 2) C := C.module
    have hM := @Module.card_eq_pow_finrank (ZMod 2) C
      inferInstance addC moduleC inferInstance (assSubmoduleFintype C)
    simpa using hM
  set U : Finset (Fin D → ZMod 2) :=
    Sc.biUnion (fun c => assBalancedGvBall D dist c) with hUdef
  have hUcard : U.card < 2 ^ D := by
    have h1 : U.card ≤
        ∑ c ∈ Sc, (assBalancedGvBall D dist c).card :=
      Finset.card_biUnion_le
    have h2 : ∀ c ∈ Sc, (assBalancedGvBall D dist c).card ≤
        2 * ∑ j ∈ Finset.range dist, D.choose j := by
      intro c _
      exact assBalancedGvBall_card_le D dist c
    have h3 :
        (∑ c ∈ Sc, (assBalancedGvBall D dist c).card) ≤
          Sc.card * (2 * ∑ j ∈ Finset.range dist, D.choose j) := by
      calc
        (∑ c ∈ Sc, (assBalancedGvBall D dist c).card) ≤
            ∑ _c ∈ Sc,
              (2 * ∑ j ∈ Finset.range dist, D.choose j) :=
          Finset.sum_le_sum h2
        _ = Sc.card *
            (2 * ∑ j ∈ Finset.range dist, D.choose j) := by
          rw [Finset.sum_const, smul_eq_mul]
    calc
      U.card ≤ ∑ c ∈ Sc, (assBalancedGvBall D dist c).card := h1
      _ ≤ Sc.card *
          (2 * ∑ j ∈ Finset.range dist, D.choose j) := h3
      _ = 2 ^ Module.finrank (ZMod 2) C *
          (2 * ∑ j ∈ Finset.range dist, D.choose j) := by rw [hScard]
      _ < 2 ^ D := hcount
  have hUuniv : U.card <
      (Finset.univ : Finset (Fin D → ZMod 2)).card := by
    rwa [Finset.card_univ, PCP.DinurReingold.card_fin_arrow_zmod_two]
  have hUssub : U ⊂ Finset.univ :=
    Finset.ssubset_univ_iff.mpr (fun h => by
      rw [h] at hUuniv
      exact absurd hUuniv (lt_irrefl _))
  obtain ⟨v, -, hvU⟩ := Finset.exists_of_ssubset hUssub
  have hvbalanced : ∀ c ∈ C,
      dist ≤ PCP.DinurReingold.gvWeight (v + c) ∧
        PCP.DinurReingold.gvWeight (v + c) ≤ D - dist := by
    intro c hc
    have hcS : c ∈ Sc := by simp [hScdef, hc]
    have hvnot : v ∉ assBalancedGvBall D dist c := fun hmem =>
      hvU (Finset.mem_biUnion.mpr ⟨c, hcS, hmem⟩)
    have hvlow : v ∉ PCP.DinurReingold.gvBall D dist c := fun hmem =>
      hvnot (Finset.mem_union_left _ hmem)
    have hvhigh : v ∉ PCP.DinurReingold.gvBall D dist (c + 1) := fun hmem =>
      hvnot (Finset.mem_union_right _ hmem)
    have hlower : dist ≤ PCP.DinurReingold.gvWeight (v + c) := by
      simpa [PCP.DinurReingold.gvBall] using hvlow
    have hcomplement : dist ≤ PCP.DinurReingold.gvWeight (v + (c + 1)) := by
      simpa [PCP.DinurReingold.gvBall] using hvhigh
    have hadd : v + (c + 1) = (v + c) + 1 := by
      simp only [add_assoc]
    rw [hadd, ass_gvWeight_add_one] at hcomplement
    exact ⟨hlower, by omega⟩
  have hvne : v ≠ 0 := by
    have hv0 := (hvbalanced 0 (Submodule.zero_mem C)).1
    simpa using (PCP.DinurReingold.gvWeight_ne_zero_of_pos
      (lt_of_lt_of_le hdist hv0))
  have hvnotC : v ∉ C := by
    intro hvC
    have := (hvbalanced v hvC).1
    rw [PCP.DinurReingold.gv_add_self, PCP.DinurReingold.gvWeight_zero] at this
    omega
  let spanV : Submodule (ZMod 2) (Fin D → ZMod 2) :=
    Submodule.span (ZMod 2) ({v} : Set (Fin D → ZMod 2))
  set C' : Submodule (ZMod 2) (Fin D → ZMod 2) := C ⊔ spanV with hC'def
  have hCC' : C ≤ C' := le_sup_left
  have hinf : C ⊓ spanV = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨hxC, hxspan⟩ := Submodule.mem_inf.mp hx
    rw [Submodule.mem_span_singleton] at hxspan
    obtain ⟨a, ha⟩ := hxspan
    rcases PCP.DinurReingold.zmod_two_eq_zero_or_one a with ha0 | ha1
    · rw [ha0, zero_smul] at ha
      simp [← ha]
    · rw [ha1, one_smul] at ha
      exact absurd (ha ▸ hxC) hvnotC
  have hspanFinrank : Module.finrank (ZMod 2) spanV = 1 := by
    exact @finrank_span_singleton (ZMod 2) (Fin D → ZMod 2)
      inferInstance inferInstance moduleFn v hvne
  have hfinrank : Module.finrank (ZMod 2) C' =
      Module.finrank (ZMod 2) C + 1 := by
    let : Finite C := Fintype.finite (assSubmoduleFintype C)
    let : Finite spanV := Fintype.finite (assSubmoduleFintype spanV)
    let : Module.Finite (ZMod 2) C := Module.Finite.of_finite
    let : Module.Finite (ZMod 2) spanV := Module.Finite.of_finite
    let finiteC : FiniteDimensional (ZMod 2) C := inferInstance
    let finiteSpan : FiniteDimensional (ZMod 2) spanV := inferInstance
    have hsum := @Submodule.finrank_sup_add_finrank_inf_eq
      (ZMod 2) (Fin D → ZMod 2)
      inferInstance inferInstance moduleFn C
      spanV finiteC finiteSpan
    rw [hC'def]
    have hinfRank : Module.finrank (ZMod 2) ↥(C ⊓ spanV) = 0 := by
      calc
        Module.finrank (ZMod 2) ↥(C ⊓ spanV) =
            Module.finrank (ZMod 2) ↥(⊥ : Submodule (ZMod 2) (Fin D → ZMod 2)) :=
          congrArg (fun T : Submodule (ZMod 2) (Fin D → ZMod 2) =>
            Module.finrank (ZMod 2) ↥T) hinf
        _ = 0 := finrank_bot _ _
    calc
      Module.finrank (ZMod 2) ↥(C ⊔ spanV) =
          Module.finrank (ZMod 2) ↥(C ⊔ spanV) + 0 := by simp
      _ = Module.finrank (ZMod 2) ↥C + Module.finrank (ZMod 2) ↥spanV := by
        rw [← hinfRank]
        exact hsum
      _ = Module.finrank (ZMod 2) ↥C + 1 := by rw [hspanFinrank]
  refine ⟨C', hCC', hfinrank, ?_⟩
  intro x hx hxne
  rw [hC'def, Submodule.mem_sup] at hx
  obtain ⟨y, hy, z, hz, hyz⟩ := hx
  rw [Submodule.mem_span_singleton] at hz
  obtain ⟨a, ha⟩ := hz
  rcases PCP.DinurReingold.zmod_two_eq_zero_or_one a with ha0 | ha1
  · rw [ha0, zero_smul] at ha
    have hxy : x = y := by rw [← hyz, ← ha, add_zero]
    exact hxy ▸ hC y hy (hxy ▸ hxne)
  · rw [ha1, one_smul] at ha
    have hxvy : x = v + y := by rw [← hyz, ← ha, add_comm]
    rw [hxvy]
    exact hvbalanced y hy

/-- Two-sided finite Gilbert–Varshamov bound (used for ASS23 Claim 3.7): if
`2^i · 2·Vol(D, dist-1) < 2^D` for every `i < K`, there is a binary linear code of length `D`
and dimension `K` whose nonzero words all have weight in `[dist, D - dist]`. -/
theorem exists_assBalancedGvCode (D dist : ℕ) (hdist : 0 < dist) :
    ∀ K : ℕ, (∀ i < K, 2 ^ i *
      (2 * ∑ j ∈ Finset.range dist, D.choose j) < 2 ^ D) →
      ∃ S : Submodule (ZMod 2) (Fin D → ZMod 2),
        Module.finrank (ZMod 2) S = K ∧
        ∀ x ∈ S, x ≠ 0 →
          dist ≤ PCP.DinurReingold.gvWeight x ∧
            PCP.DinurReingold.gvWeight x ≤ D - dist := by
  intro K
  induction K with
  | zero =>
      intro _
      exact ⟨⊥, finrank_bot _ _, fun x hx hxne =>
        absurd (Submodule.mem_bot (ZMod 2) |>.mp hx) hxne⟩
  | succ k ih =>
      intro hcount
      obtain ⟨C, hCdim, hCdist⟩ :=
        ih (fun i hi => hcount i (hi.trans (Nat.lt_succ_self k)))
      obtain ⟨C', -, hC'dim, hC'dist⟩ :=
        exists_assBalancedGvExtend hdist C
          (by rw [hCdim]; exact hcount k (Nat.lt_succ_self k)) hCdist
      exact ⟨C', by rw [hC'dim, hCdim], hC'dist⟩

/-- The counting hypothesis of `exists_assBalancedGvCode` at the parameters of ASS23
Claim 3.7: for every dimension `i < 12n`, `2^i` times twice the volume of the radius-`(32n-1)`
Hamming ball is less than `2^(128n)`. -/
theorem ass_balancedGvCount (n : ℕ) (hn : 1 ≤ n) :
    ∀ i < 12 * n,
      2 ^ i * (2 * ∑ j ∈ Finset.range (32 * n), (128 * n).choose j) <
        2 ^ (128 * n) := by
  have hquarter :
      (∑ j ∈ Finset.range (32 * n + 1),
          (((128 * n).choose j : ℕ) : ℝ)) *
        (3 ^ (96 * n) / 4 ^ (128 * n)) ≤ 1 := by
    have h := PCP.DinurReingold.CodeAssembly.sum_choose_mul_pow_le_one
      (D := 128 * n) (k := 32 * n) (lam := (1 : ℝ) / 4)
      (by norm_num) (by norm_num) (by omega)
    have hexp : 128 * n - 32 * n = 96 * n := by omega
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, hexp] at h
    convert h using 1
    rw [div_pow, div_pow, one_pow]
    field_simp
    ring
  have hball :
      (∑ j ∈ Finset.range (32 * n + 1), (128 * n).choose j) *
          3 ^ (96 * n) ≤ 4 ^ (128 * n) := by
    have hpos : (0 : ℝ) < 4 ^ (128 * n) := by positivity
    have hdiv :
        ((∑ j ∈ Finset.range (32 * n + 1),
            (((128 * n).choose j : ℕ) : ℝ)) *
          3 ^ (96 * n)) / 4 ^ (128 * n) ≤ 1 := by
      calc
        _ = (∑ j ∈ Finset.range (32 * n + 1),
              (((128 * n).choose j : ℕ) : ℝ)) *
            (3 ^ (96 * n) / 4 ^ (128 * n)) := by ring
        _ ≤ 1 := hquarter
    have hreal :
        ((∑ j ∈ Finset.range (32 * n + 1),
            (((128 * n).choose j : ℕ) : ℝ)) *
          3 ^ (96 * n)) ≤ 4 ^ (128 * n) := by
      have hc := (div_le_iff₀ hpos).mp hdiv
      simpa using hc
    exact_mod_cast hreal
  have hexponential :
      2 ^ (13 * n) * 4 ^ (128 * n) <
        2 ^ (128 * n) * 3 ^ (96 * n) := by
    have hbase : (2 : ℕ) ^ 141 < 3 ^ 96 := by norm_num
    have hpow : ((2 : ℕ) ^ 141) ^ n < (3 ^ 96) ^ n :=
      Nat.pow_lt_pow_left hbase (Nat.ne_of_gt hn)
    calc
      2 ^ (13 * n) * 4 ^ (128 * n) =
          2 ^ (128 * n) * ((2 : ℕ) ^ 141) ^ n := by
        simp only [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
        congr 1
        omega
      _ < 2 ^ (128 * n) * (3 ^ 96) ^ n :=
        Nat.mul_lt_mul_of_pos_left hpow (by positivity)
      _ = 2 ^ (128 * n) * 3 ^ (96 * n) := by
        rw [← pow_mul]
  intro i hi
  have hsum :
      (∑ j ∈ Finset.range (32 * n), (128 * n).choose j) ≤
        ∑ j ∈ Finset.range (32 * n + 1), (128 * n).choose j := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.range_mono (by omega)
    · exact fun _ _ _ => Nat.zero_le _
  have hvolume :
      (∑ j ∈ Finset.range (32 * n), (128 * n).choose j) *
          3 ^ (96 * n) ≤ 4 ^ (128 * n) := by
    calc
      _ ≤ (∑ j ∈ Finset.range (32 * n + 1), (128 * n).choose j) *
          3 ^ (96 * n) := Nat.mul_le_mul_right _ hsum
      _ ≤ 4 ^ (128 * n) := hball
  have hfactor : 2 ^ i * 2 ≤ 2 ^ (13 * n) := by
    calc
      2 ^ i * 2 = 2 ^ (i + 1) := by rw [pow_succ]
      _ ≤ 2 ^ (13 * n) := Nat.pow_le_pow_right (by omega) (by omega)
  have hmul :
      (2 ^ i * (2 * ∑ j ∈ Finset.range (32 * n),
          (128 * n).choose j)) * 3 ^ (96 * n) <
        2 ^ (128 * n) * 3 ^ (96 * n) := by
    calc
      _ = (2 ^ i * 2) *
          ((∑ j ∈ Finset.range (32 * n), (128 * n).choose j) *
            3 ^ (96 * n)) := by ring
      _ ≤ 2 ^ (13 * n) *
          ((∑ j ∈ Finset.range (32 * n), (128 * n).choose j) *
            3 ^ (96 * n)) := Nat.mul_le_mul_right _ hfactor
      _ ≤ 2 ^ (13 * n) * 4 ^ (128 * n) :=
        Nat.mul_le_mul_left _ hvolume
      _ < 2 ^ (128 * n) * 3 ^ (96 * n) := hexponential
  exact Nat.lt_of_mul_lt_mul_right hmul

/-- There are fewer degree-`d` coordinate subsets than characters of the
`12*n`-dimensional balanced code, for every `d ≤ n`. -/
theorem ass_balancedLowCoordinate_count_lt {n d : ℕ}
    (hn : 1 ≤ n) (hd : d ≤ n) :
    (∑ j ∈ Finset.range (d + 1), (128 * n).choose j) < 2 ^ (12 * n) := by
  have hsmall :
      (∑ j ∈ Finset.range (n + 1),
          (((128 * n).choose j : ℕ) : ℝ)) *
        (127 ^ (127 * n) / 128 ^ (128 * n)) ≤ 1 := by
    have h := PCP.DinurReingold.CodeAssembly.sum_choose_mul_pow_le_one
      (D := 128 * n) (k := n) (lam := (1 : ℝ) / 128)
      (by norm_num) (by norm_num) (by omega)
    have hexp : 128 * n - n = 127 * n := by omega
    rw [show (1 : ℝ) - 1 / 128 = 127 / 128 by norm_num, hexp] at h
    convert h using 1
    rw [div_pow, div_pow, one_pow]
    field_simp
    ring
  have hball :
      (∑ j ∈ Finset.range (n + 1), (128 * n).choose j) *
          127 ^ (127 * n) ≤ 128 ^ (128 * n) := by
    have hpos : (0 : ℝ) < 128 ^ (128 * n) := by positivity
    have hdiv :
        ((∑ j ∈ Finset.range (n + 1),
            (((128 * n).choose j : ℕ) : ℝ)) *
          127 ^ (127 * n)) / 128 ^ (128 * n) ≤ 1 := by
      calc
        _ = (∑ j ∈ Finset.range (n + 1),
              (((128 * n).choose j : ℕ) : ℝ)) *
            (127 ^ (127 * n) / 128 ^ (128 * n)) := by ring
        _ ≤ 1 := hsmall
    have hreal :
        ((∑ j ∈ Finset.range (n + 1),
            (((128 * n).choose j : ℕ) : ℝ)) *
          127 ^ (127 * n)) ≤ 128 ^ (128 * n) := by
      have hc := (div_le_iff₀ hpos).mp hdiv
      simpa using hc
    exact_mod_cast hreal
  have hexponential :
      128 ^ (128 * n) < 2 ^ (12 * n) * 127 ^ (127 * n) := by
    have hbase : (128 : ℕ) ^ 128 < 2 ^ 12 * 127 ^ 127 := by norm_num
    have hpow : ((128 : ℕ) ^ 128) ^ n <
        (2 ^ 12 * 127 ^ 127) ^ n :=
      Nat.pow_lt_pow_left hbase (Nat.ne_of_gt hn)
    calc
      128 ^ (128 * n) = ((128 : ℕ) ^ 128) ^ n := by
        rw [← pow_mul]
      _ < (2 ^ 12 * 127 ^ 127) ^ n := hpow
      _ = 2 ^ (12 * n) * 127 ^ (127 * n) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
  have hsum :
      (∑ j ∈ Finset.range (d + 1), (128 * n).choose j) ≤
        ∑ j ∈ Finset.range (n + 1), (128 * n).choose j := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.range_mono (by omega)
    · exact fun _ _ _ => Nat.zero_le _
  have hmul :
      (∑ j ∈ Finset.range (d + 1), (128 * n).choose j) *
          127 ^ (127 * n) <
        2 ^ (12 * n) * 127 ^ (127 * n) := by
    calc
      _ ≤ (∑ j ∈ Finset.range (n + 1), (128 * n).choose j) *
          127 ^ (127 * n) := Nat.mul_le_mul_right _ hsum
      _ ≤ 128 ^ (128 * n) := hball
      _ < 2 ^ (12 * n) * 127 ^ (127 * n) := hexponential
  exact Nat.lt_of_mul_lt_mul_right hmul

/-- Volume bound for the radius-`n` Hamming ball in `{0,1}^(10n)`:
`(∑_{j ≤ n} C(10n, j)) · 9^(9n) / 10^(10n) ≤ 1`. It follows from the binomial expansion of
`(1/10 + 9/10)^(10n) = 1`. -/
theorem ass_sum_choose_ball_le (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (((10 * n).choose j : ℕ) : ℝ)) *
        (9 ^ (9 * n) / 10 ^ (10 * n)) ≤ 1 := by
  have hbin : ∑ j ∈ Finset.range (10 * n + 1),
      ((1 / 10 : ℝ) ^ j * (9 / 10 : ℝ) ^ (10 * n - j) *
        ((10 * n).choose j : ℝ)) = 1 := by
    have h := add_pow (1 / 10 : ℝ) (9 / 10 : ℝ) (10 * n)
    norm_num at h ⊢
    exact h.symm
  have hterm : ∀ j ∈ Finset.range (n + 1),
      (((10 * n).choose j : ℕ) : ℝ) *
          ((1 / 10 : ℝ) ^ n * (9 / 10 : ℝ) ^ (9 * n)) ≤
        (1 / 10 : ℝ) ^ j * (9 / 10 : ℝ) ^ (10 * n - j) *
          ((10 * n).choose j : ℝ) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hjn : j ≤ n := by omega
    have hpowOne : (1 / 10 : ℝ) ^ n =
        (1 / 10 : ℝ) ^ j * (1 / 10 : ℝ) ^ (n - j) := by
      rw [← pow_add]
      congr 1
      omega
    have hpowNine : (9 / 10 : ℝ) ^ (10 * n - j) =
        (9 / 10 : ℝ) ^ (n - j) * (9 / 10 : ℝ) ^ (9 * n) := by
      rw [← pow_add]
      congr 1
      omega
    have hsmall : (1 / 10 : ℝ) ^ (n - j) ≤ (9 / 10 : ℝ) ^ (n - j) := by
      gcongr
      norm_num
    rw [hpowOne, hpowNine]
    have hnonneg : 0 ≤ (((10 * n).choose j : ℕ) : ℝ) *
        (1 / 10 : ℝ) ^ j * (9 / 10 : ℝ) ^ (9 * n) := by
      positivity
    nlinarith
  have hsub : Finset.range (n + 1) ⊆ Finset.range (10 * n + 1) := by
    intro j hj
    simp only [Finset.mem_range] at hj ⊢
    omega
  have hpartial :
      (∑ j ∈ Finset.range (n + 1), (((10 * n).choose j : ℕ) : ℝ)) *
          ((1 / 10 : ℝ) ^ n * (9 / 10 : ℝ) ^ (9 * n)) ≤ 1 := by
    calc
      (∑ j ∈ Finset.range (n + 1), (((10 * n).choose j : ℕ) : ℝ)) *
          ((1 / 10 : ℝ) ^ n * (9 / 10 : ℝ) ^ (9 * n)) =
          ∑ j ∈ Finset.range (n + 1), (((10 * n).choose j : ℕ) : ℝ) *
            ((1 / 10 : ℝ) ^ n * (9 / 10 : ℝ) ^ (9 * n)) := by
        rw [Finset.sum_mul]
      _ ≤ ∑ j ∈ Finset.range (n + 1),
          (1 / 10 : ℝ) ^ j * (9 / 10 : ℝ) ^ (10 * n - j) *
            ((10 * n).choose j : ℝ) := Finset.sum_le_sum hterm
      _ ≤ ∑ j ∈ Finset.range (10 * n + 1),
          (1 / 10 : ℝ) ^ j * (9 / 10 : ℝ) ^ (10 * n - j) *
            ((10 * n).choose j : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
        intro j _ _
        positivity
      _ = 1 := hbin
  have hten : (10 : ℝ) ^ (10 * n) = 10 ^ n * 10 ^ (9 * n) := by
    rw [← pow_add]
    congr 1
    omega
  have hrw : ((1 / 10 : ℝ) ^ n * (9 / 10 : ℝ) ^ (9 * n)) =
      9 ^ (9 * n) / 10 ^ (10 * n) := by
    rw [div_pow, div_pow, one_pow, hten, div_mul_div_comm, one_mul]
  rwa [hrw] at hpartial

/-- The numerical inequality `10^(10n) < 2^(5n) · 9^(9n)` for `n ≥ 1`, which gives the rate
of the Claim 24 code. -/
theorem ass_ten_pow_lt (n : ℕ) (hn : 1 ≤ n) :
    (10 : ℕ) ^ (10 * n) < 2 ^ (5 * n) * 9 ^ (9 * n) := by
  rw [pow_mul, pow_mul, pow_mul, ← mul_pow]
  exact Nat.pow_lt_pow_left (by norm_num) (by omega)

/-- The Gilbert–Varshamov counting hypothesis for length `10n`, radius `n` and every
dimension `i < 5n+1`. -/
theorem ass_gvCount (n : ℕ) (hn : 1 ≤ n) :
    ∀ i < 5 * n + 1,
      2 ^ i * (∑ j ∈ Finset.range (n + 1), (10 * n).choose j) < 2 ^ (10 * n) := by
  refine PCP.DinurReingold.forall_lt_gvCount_of_pred (by omega) ?_
  have hpred : 5 * n + 1 - 1 = 5 * n := by omega
  rw [hpred]
  have hball := ass_sum_choose_ball_le n
  have h9 : (0 : ℝ) < 9 ^ (9 * n) := by positivity
  have h10 : (0 : ℝ) < 10 ^ (10 * n) := by positivity
  let S : ℝ := ∑ j ∈ Finset.range (n + 1), (((10 * n).choose j : ℕ) : ℝ)
  have hSle : S * 9 ^ (9 * n) ≤ 10 ^ (10 * n) := by
    dsimp [S]
    rw [mul_div_assoc'] at hball
    rw [div_le_one h10] at hball
    exact hball
  have hkey : (10 : ℝ) ^ (10 * n) < 2 ^ (5 * n) * 9 ^ (9 * n) := by
    exact_mod_cast ass_ten_pow_lt n hn
  have hSlt : S < 2 ^ (5 * n) := by
    have hstep : S * 9 ^ (9 * n) < 2 ^ (5 * n) * 9 ^ (9 * n) :=
      lt_of_le_of_lt hSle hkey
    exact lt_of_mul_lt_mul_right hstep (le_of_lt h9)
  have hreal : (2 : ℝ) ^ (5 * n) * S < 2 ^ (10 * n) := by
    have hpow : (2 : ℝ) ^ (10 * n) = 2 ^ (5 * n) * 2 ^ (5 * n) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    exact mul_lt_mul_of_pos_left hSlt (by positivity)
  have hcast :
      ((2 ^ (5 * n) * (∑ j ∈ Finset.range (n + 1), (10 * n).choose j) : ℕ) : ℝ) <
        ((2 ^ (10 * n) : ℕ) : ℝ) := by
    push_cast
    simpa [S] using hreal
  exact_mod_cast hcast

/-- The first code of ASS23 Claim 24: a binary linear code of length `10n`, dimension
`5n+1`, and minimum nonzero weight `n+1`. -/
theorem exists_assPrimalCode (n : ℕ) (hn : 1 ≤ n) :
    ∃ S : Submodule (ZMod 2) (Fin (10 * n) → ZMod 2),
      Module.finrank (ZMod 2) S = 5 * n + 1 ∧
      ∀ x ∈ S, x ≠ 0 → n + 1 ≤ PCP.DinurReingold.gvWeight x := by
  exact PCP.DinurReingold.exists_gvCode (10 * n) (n + 1) (by omega)
    (5 * n + 1) (ass_gvCount n hn)

/-! ### Balanced-distance padding

Two copies of a codeword followed by two zero blocks preserve linear
injectivity.  They double every Hamming distance while placing it in an
ambient space four times as long, so all relative distances are at most
`1/2` and the Gilbert--Varshamov lower bound remains a positive constant.
-/

/-- The four-block padded codeword before reindexing the product coordinates
as one `Fin` type. -/
def assPaddedProductWord {D : ℕ} (x : Fin D → ZMod 2) :
    Fin 4 × Fin D → ZMod 2 := fun p =>
  if p.1.1 < 2 then x p.2 else 0

theorem assPaddedProductWord_weight {D : ℕ} (x : Fin D → ZMod 2) :
    (Finset.univ.filter fun p : Fin 4 × Fin D =>
      assPaddedProductWord x p ≠ 0).card =
      2 * PCP.DinurReingold.gvWeight x := by
  classical
  have hfilter :
      (Finset.univ.filter fun p : Fin 4 × Fin D => assPaddedProductWord x p ≠ 0) =
        (Finset.univ.filter fun a : Fin 4 => a.1 < 2) ×ˢ
          (Finset.univ.filter fun i : Fin D => x i ≠ 0) := by
    ext p
    simp [assPaddedProductWord]
  unfold PCP.DinurReingold.gvWeight
  rw [hfilter, Finset.card_product]
  have htwo : (Finset.univ.filter fun a : Fin 4 => a.1 < 2).card = 2 := by
    decide
  rw [htwo]

/-- The number of elements satisfying a predicate is invariant under an equivalence of
index types. -/
theorem ass_card_filter_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (pred : κ → Prop) [DecidablePred pred] :
    (Finset.univ.filter fun i : ι => pred (e i)).card =
      (Finset.univ.filter pred).card := by
  classical
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))

/-- Claim 24's padded word, reindexed as a Boolean-grid coordinate tuple of
length `4*D`. -/
def assPaddedWord {D : ℕ} (x : Fin D → ZMod 2) :
    Fin (4 * D) → ZMod 2 := fun i =>
  assPaddedProductWord x (finProdFinEquiv.symm i)

@[simp]
theorem assPaddedWord_apply {D : ℕ} (x : Fin D → ZMod 2)
    (a : Fin 4) (i : Fin D) :
    assPaddedWord x (finProdFinEquiv (a, i)) =
      if a.1 < 2 then x i else 0 := by
  simp [assPaddedWord, assPaddedProductWord]

theorem assPaddedWord_weight {D : ℕ} (x : Fin D → ZMod 2) :
    PCP.DinurReingold.gvWeight (assPaddedWord x) =
      2 * PCP.DinurReingold.gvWeight x := by
  unfold PCP.DinurReingold.gvWeight assPaddedWord
  have hreindex := ass_card_filter_equiv
    (finProdFinEquiv.symm : Fin (4 * D) ≃ Fin 4 × Fin D)
    (fun p => assPaddedProductWord x p ≠ 0)
  exact hreindex.trans (assPaddedProductWord_weight x)

theorem assPaddedWord_injective {D : ℕ} :
    Function.Injective (assPaddedWord (D := D)) := by
  intro x y hxy
  funext i
  have h := congrFun hxy (finProdFinEquiv (⟨0, by omega⟩, i))
  simpa using h

theorem assPaddedWord_weight_le {D : ℕ} (x : Fin D → ZMod 2) :
    PCP.DinurReingold.gvWeight (assPaddedWord x) ≤ 2 * D := by
  rw [assPaddedWord_weight]
  apply Nat.mul_le_mul_left
  unfold PCP.DinurReingold.gvWeight
  simpa using
    (Finset.card_le_univ (Finset.univ.filter fun i : Fin D => x i ≠ 0))

/-- There is a binary linear code of length `10n` and dimension `5n+1` whose nonzero words
have padded words `assPaddedWord x` of weight in `[2(n+1), 20n]` out of `40n` coordinates
(the code of `exists_assPrimalCode`, padded). -/
theorem exists_assPaddedCode (n : ℕ) (hn : 1 ≤ n) :
    ∃ S : Submodule (ZMod 2) (Fin (10 * n) → ZMod 2),
      Module.finrank (ZMod 2) S = 5 * n + 1 ∧
      ∀ x ∈ S, x ≠ 0 →
        2 * (n + 1) ≤ PCP.DinurReingold.gvWeight (assPaddedWord x) ∧
        PCP.DinurReingold.gvWeight (assPaddedWord x) ≤ 20 * n := by
  obtain ⟨S, hdim, hdist⟩ := exists_assPrimalCode n hn
  refine ⟨S, hdim, ?_⟩
  intro x hx hxne
  constructor
  · rw [assPaddedWord_weight]
    exact Nat.mul_le_mul_left 2 (hdist x hx hxne)
  · have h := assPaddedWord_weight_le x
    omega

/-! ### A character outside all low-coordinate spans -/

/-- Restriction of one ambient coordinate to a binary linear code. -/
def assCoordinateFunctional {D : ℕ}
    (S : Submodule (ZMod 2) (Fin D → ZMod 2)) (i : Fin D) :
    Module.Dual (ZMod 2) S where
  toFun := fun x => x.1 i
  map_add' := by
    intro x y
    rfl
  map_smul' := by
    intro c x
    rfl

@[simp]
theorem assCoordinateFunctional_apply {D : ℕ}
    (S : Submodule (ZMod 2) (Fin D → ZMod 2)) (i : Fin D) (x : S) :
    assCoordinateFunctional S i x = x.1 i := rfl

/-- The character generated by summing a specified set of query
coordinates. -/
def assCoordinateCharacterSum {D : ℕ}
    (S : Submodule (ZMod 2) (Fin D → ZMod 2)) (A : Finset (Fin D)) :
    Module.Dual (ZMod 2) S :=
  ∑ i ∈ A, assCoordinateFunctional S i

/-- All characters representable using at most `d` ambient coordinates. -/
noncomputable def assLowCoordinateCharacters {D : ℕ}
    (S : Submodule (ZMod 2) (Fin D → ZMod 2)) (d : ℕ) :
    Finset (Module.Dual (ZMod 2) S) := by
  classical
  exact ((Finset.univ : Finset (Fin D)).powerset.filter fun A => A.card < d + 1).image
    (assCoordinateCharacterSum S)

theorem assLowCoordinateCharacters_card_le {D d : ℕ}
    (S : Submodule (ZMod 2) (Fin D → ZMod 2)) :
    (assLowCoordinateCharacters S d).card ≤
      ∑ j ∈ Finset.range (d + 1), D.choose j := by
  classical
  unfold assLowCoordinateCharacters
  exact Finset.card_image_le.trans (PCP.DinurReingold.card_filter_card_lt D (d + 1))

theorem ass_dual_card {D : ℕ}
    (S : Submodule (ZMod 2) (Fin D → ZMod 2)) :
    Fintype.card (Module.Dual (ZMod 2) S) =
      2 ^ Module.finrank (ZMod 2) S := by
  classical
  let addS : AddCommGroup S := assSubmoduleAddCommGroup S
  let : AddCommGroup S := addS
  let : AddCommMonoid S := S.addCommMonoid
  let fieldR : Field (ZMod 2) := inferInstance
  let divisionR : DivisionRing (ZMod 2) :=
    { fieldR.toDivisionRing with
      toRing :=
        { fieldR.toDivisionRing.toRing with
          toSemiring := fieldR.toSemifield.toSemiring } }
  let : DivisionRing (ZMod 2) := divisionR
  let : Semiring (ZMod 2) := divisionR.toSemiring
  let moduleS : Module (ZMod 2) S := S.module
  let : Module (ZMod 2) S := moduleS
  let addR : AddCommGroup (ZMod 2) := inferInstance
  let : AddCommGroup (ZMod 2) := addR
  let moduleR : Module (ZMod 2) (ZMod 2) := inferInstance
  let : Module (ZMod 2) (ZMod 2) := moduleR
  let addMonoidR : AddCommMonoid (ZMod 2) := inferInstance
  let addDual : AddCommGroup (Module.Dual (ZMod 2) S) :=
    @LinearMap.addCommGroup (ZMod 2) (ZMod 2) S (ZMod 2)
      divisionR.toSemiring divisionR.toSemiring S.addCommMonoid addR
      moduleS moduleR (RingHom.id (ZMod 2))
  let : AddCommGroup (Module.Dual (ZMod 2) S) := addDual
  let moduleDual : Module (ZMod 2) (Module.Dual (ZMod 2) S) :=
    @LinearMap.module (ZMod 2) (ZMod 2) (ZMod 2) S (ZMod 2)
      divisionR.toSemiring divisionR.toSemiring S.addCommMonoid addMonoidR
      moduleS moduleR (RingHom.id (ZMod 2)) divisionR.toSemiring moduleR
      inferInstance
  let : Module (ZMod 2) (Module.Dual (ZMod 2) S) := moduleDual
  let dualFintype : Fintype (Module.Dual (ZMod 2) S) := assDualFintype S
  let : Fintype (Module.Dual (ZMod 2) S) := dualFintype
  have hcard := @Module.card_eq_pow_finrank (ZMod 2) (Module.Dual (ZMod 2) S)
    divisionR addDual moduleDual inferInstance dualFintype
  have hdim := @Subspace.dual_finrank_eq (ZMod 2) S inferInstance addS moduleS
  have hcardR : Fintype.card (ZMod 2) = 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zmod]
  calc
    Fintype.card (Module.Dual (ZMod 2) S) =
        Fintype.card (ZMod 2) ^ Module.finrank (ZMod 2) (Module.Dual (ZMod 2) S) := hcard
    _ = 2 ^ Module.finrank (ZMod 2) S := by rw [hcardR, hdim]

/-- Finite counting form of Claim 24's choice of `η`: if the number of
low-coordinate subsets is smaller than the dual code, some character is not
generated by any set of at most `d` coordinates. -/
theorem exists_assHittingCharacter_of_count {D d : ℕ}
    (S : Submodule (ZMod 2) (Fin D → ZMod 2))
    (hcount : (∑ j ∈ Finset.range (d + 1), D.choose j) <
      2 ^ Module.finrank (ZMod 2) S) :
    ∃ η : Module.Dual (ZMod 2) S,
      η ∉ assLowCoordinateCharacters S d := by
  classical
  have hcard : (assLowCoordinateCharacters S d).card <
      Fintype.card (Module.Dual (ZMod 2) S) := by
    rw [ass_dual_card]
    exact lt_of_le_of_lt (assLowCoordinateCharacters_card_le S) hcount
  have hproper : assLowCoordinateCharacters S d ⊂ Finset.univ := by
    apply Finset.ssubset_univ_iff.mpr
    intro hfull
    rw [hfull, Finset.card_univ] at hcard
    exact (Nat.lt_irrefl _ hcard).elim
  obtain ⟨η, -, hη⟩ := Finset.exists_of_ssubset hproper
  exact ⟨η, hη⟩

/-- The code of ASS23 Claim 3.7: a binary linear code of length `128n` and dimension `12n`
whose nonzero words have weight in `[32n, 96n]` (the middle half of the cube), together with
a character `η` that is not a sum of at most `d` coordinate functionals. -/
theorem exists_assBalancedCodeWithHittingCharacter {n d : ℕ}
    (hn : 1 ≤ n) (hd : d ≤ n) :
    ∃ S : Submodule (ZMod 2) (Fin (128 * n) → ZMod 2),
      Module.finrank (ZMod 2) S = 12 * n ∧
      (∀ x ∈ S, x ≠ 0 →
        32 * n ≤ PCP.DinurReingold.gvWeight x ∧
          PCP.DinurReingold.gvWeight x ≤ 96 * n) ∧
      ∃ η : Module.Dual (ZMod 2) S,
        η ∉ assLowCoordinateCharacters S d := by
  obtain ⟨S, hdim, hdist⟩ :=
    exists_assBalancedGvCode (128 * n) (32 * n) (by omega)
      (12 * n) (ass_balancedGvCount n hn)
  refine ⟨S, hdim, ?_, ?_⟩
  · intro x hx hxne
    obtain ⟨hlower, hupper⟩ := hdist x hx hxne
    exact ⟨hlower, by omega⟩
  · apply exists_assHittingCharacter_of_count
    rw [hdim]
    exact ass_balancedLowCoordinate_count_lt hn hd

theorem ass_hammingBall_card_lt_half (n : ℕ) (hn : 1 ≤ n) :
    (∑ j ∈ Finset.range (n + 1), (10 * n).choose j) < 2 ^ (5 * n) := by
  have h := ass_gvCount n hn (5 * n) (by omega)
  have hpow : 2 ^ (10 * n) = 2 ^ (5 * n) * 2 ^ (5 * n) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow] at h
  exact Nat.lt_of_mul_lt_mul_left h

theorem ass_lowCoordinate_count_lt {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ n) :
    (∑ j ∈ Finset.range (d + 1), (10 * n).choose j) < 2 ^ (5 * n + 1) := by
  have hsub : Finset.range (d + 1) ⊆ Finset.range (n + 1) := by
    intro j hj
    simp only [Finset.mem_range] at hj ⊢
    omega
  have hle : (∑ j ∈ Finset.range (d + 1), (10 * n).choose j) ≤
      ∑ j ∈ Finset.range (n + 1), (10 * n).choose j := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hhalf := ass_hammingBall_card_lt_half n hn
  have hpow : 2 ^ (5 * n) < 2 ^ (5 * n + 1) := by
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  exact lt_of_le_of_lt hle (hhalf.trans hpow)

/-- Claim 24's hitting character for the code supplied by
`exists_assPrimalCode`, specialized to every `d ≤ n`. -/
theorem exists_assCodeWithHittingCharacter {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ n) :
    ∃ S : Submodule (ZMod 2) (Fin (10 * n) → ZMod 2),
      Module.finrank (ZMod 2) S = 5 * n + 1 ∧
      (∀ x ∈ S, x ≠ 0 → n + 1 ≤ PCP.DinurReingold.gvWeight x) ∧
      ∃ η : Module.Dual (ZMod 2) S,
        η ∉ assLowCoordinateCharacters S d := by
  obtain ⟨S, hdim, hdist⟩ := exists_assPrimalCode n hn
  refine ⟨S, hdim, hdist, ?_⟩
  apply exists_assHittingCharacter_of_count
  rw [hdim]
  exact ass_lowCoordinate_count_lt hn hd

/-- Restriction of a codeword to a specified coordinate set. -/
def assCoordinateRestriction {D : ℕ}
    (S : Submodule (ZMod 2) (Fin D → ZMod 2)) (A : Finset (Fin D)) :
    S →ₗ[ZMod 2] (A → ZMod 2) where
  toFun := fun x i => x.1 i.1
  map_add' := by
    intro x y
    rfl
  map_smul' := by
    intro c x
    rfl

@[simp]
theorem assCoordinateRestriction_apply {D : ℕ}
    (S : Submodule (ZMod 2) (Fin D → ZMod 2)) (A : Finset (Fin D))
    (x : S) (i : A) :
    assCoordinateRestriction S A x i = x.1 i.1 := rfl

/-- Every functional pulled back from at most `d` restricted coordinates is
one of the low-coordinate characters counted above. -/
theorem ass_dualMap_mem_lowCoordinateCharacters {D d : ℕ}
    (S : Submodule (ZMod 2) (Fin D → ZMod 2))
    (A : Finset (Fin D)) (hA : A.card ≤ d)
    (lam : Module.Dual (ZMod 2) (A → ZMod 2)) :
    (assCoordinateRestriction S A).dualMap lam ∈
      assLowCoordinateCharacters S d := by
  classical
  let b : Module.Basis A (ZMod 2) (A → ZMod 2) := Pi.basisFun (ZMod 2) A
  let coeff : Fin D → ZMod 2 := fun i =>
    if hi : i ∈ A then lam (b ⟨i, hi⟩) else 0
  let B : Finset (Fin D) := A.filter fun i => coeff i ≠ 0
  have hBsub : B ⊆ A := Finset.filter_subset _ _
  have hBcard : B.card < d + 1 := by
    have := Finset.card_le_card hBsub
    omega
  have hBmem : B ∈ (Finset.univ : Finset (Fin D)).powerset.filter
      (fun C => C.card < d + 1) := by
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.subset_univ B, hBcard⟩
  unfold assLowCoordinateCharacters
  rw [Finset.mem_image]
  refine ⟨B, hBmem, ?_⟩
  symm
  apply LinearMap.ext
  intro x
  rw [LinearMap.dualMap_apply]
  have hdecomp := b.sum_repr (assCoordinateRestriction S A x)
  calc
    lam (assCoordinateRestriction S A x) =
        lam (∑ i : A, ((b.repr (assCoordinateRestriction S A x)) i) • b i) := by
      rw [hdecomp]
    _ = ∑ i : A, x.1 i.1 * lam (b i) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_smul, Pi.basisFun_repr]
      rfl
    _ = ∑ i : A, x.1 i.1 * coeff i.1 := by
      apply Finset.sum_congr rfl
      intro i hi
      have hcoeff : coeff i.1 = lam (b i) := by
        simp [coeff, i.property]
      rw [hcoeff]
    _ = ∑ i ∈ A, x.1 i * coeff i := by
      exact (Finset.sum_subtype A (fun i => by simp)
        (fun i => x.1 i * coeff i)).symm
    _ = ∑ i ∈ B, x.1 i := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      have hcoeff : coeff i = lam (b ⟨i, hi⟩) := by
        simp [coeff, hi]
      rcases PCP.DinurReingold.zmod_two_eq_zero_or_one (coeff i) with hc | hc
      · simp [hc]
      · simp [hc]
    _ = assCoordinateCharacterSum S B x := by
      simp [assCoordinateCharacterSum]

/-- A hitting character supplies a translation direction that fixes any
chosen `d` coordinates and flips the character. -/
theorem exists_assHittingDirection {D d : ℕ}
    (S : Submodule (ZMod 2) (Fin D → ZMod 2))
    (η : Module.Dual (ZMod 2) S)
    (hη : η ∉ assLowCoordinateCharacters S d)
    (A : Finset (Fin D)) (hA : A.card ≤ d) :
    ∃ v : S, (∀ i ∈ A, v.1 i = 0) ∧ η v = 1 := by
  classical
  by_contra hno
  push Not at hno
  let addS : AddCommGroup S := assSubmoduleAddCommGroup S
  let : AddCommGroup S := addS
  let : AddCommMonoid S := S.addCommMonoid
  let moduleS : Module (ZMod 2) S := S.module
  let : Module (ZMod 2) S := moduleS
  let : Module (ZMod 2) (ZMod 2) := inferInstance
  let moduleA : Module (ZMod 2) (A → ZMod 2) :=
    Pi.module (↥A) (fun _ => ZMod 2) (ZMod 2)
  let : Module (ZMod 2) (A → ZMod 2) := moduleA
  let addA : AddCommGroup (A → ZMod 2) := inferInstance
  let : AddCommGroup (A → ZMod 2) := addA
  let φ := assCoordinateRestriction S A
  have hetaAnn : η ∈ (LinearMap.ker φ).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro v hv
    have hφ : φ v = 0 := LinearMap.mem_ker.mp hv
    have hcoords : ∀ i ∈ A, v.1 i = 0 := by
      intro i hi
      have happly := congrFun hφ ⟨i, hi⟩
      simpa [φ] using happly
    have hne := hno v hcoords
    rcases PCP.DinurReingold.zmod_two_eq_zero_or_one (η v) with hz | ho
    · exact hz
    · exact (hne ho).elim
  have hetaRange : η ∈ LinearMap.range φ.dualMap := by
    have hRange := @LinearMap.range_dualMap_eq_dualAnnihilator_ker
      (ZMod 2) S (A → ZMod 2) inferInstance addS moduleS addA
      moduleA φ
    exact hRange ▸ hetaAnn
  obtain ⟨lam, hlam⟩ := LinearMap.mem_range.mp hetaRange
  have hmem := ass_dualMap_mem_lowCoordinateCharacters S A hA lam
  rw [hlam] at hmem
  exact hη hmem

/-- The real sign of a binary linear character. -/
def assCharacterSign {D : ℕ}
    (S : Submodule (ZMod 2) (Fin D → ZMod 2))
    (η : Module.Dual (ZMod 2) S) (x : S) : ℝ :=
  if η x = 0 then 1 else -1

theorem assCharacterSign_add_eq_neg {D : ℕ}
    (S : Submodule (ZMod 2) (Fin D → ZMod 2))
    (η : Module.Dual (ZMod 2) S) (x v : S) (hv : η v = 1) :
    assCharacterSign S η (x + v) = -assCharacterSign S η x := by
  rcases PCP.DinurReingold.zmod_two_eq_zero_or_one (η x) with hx | hx
  · simp [assCharacterSign, map_add, hx, hv]
  · simp [assCharacterSign, map_add, hx, hv,
      PCP.DinurReingold.zmod_two_add_self]

/-- A signed indicator of one fiber of a coordinate restriction. -/
def assFiberSignedTerm {D : ℕ}
    (S : Submodule (ZMod 2) (Fin D → ZMod 2))
    (η : Module.Dual (ZMod 2) S) (A : Finset (Fin D))
    (y : A → ZMod 2) (x : S) : ℝ :=
  if (∀ i : A, x.1 i.1 = y i) then assCharacterSign S η x else 0

theorem assFiberSignedTerm_add_eq_neg {D : ℕ}
    (S : Submodule (ZMod 2) (Fin D → ZMod 2))
    (η : Module.Dual (ZMod 2) S) (A : Finset (Fin D))
    (y : A → ZMod 2) (x v : S)
    (hvA : ∀ i ∈ A, v.1 i = 0) (hvη : η v = 1) :
    assFiberSignedTerm S η A y (x + v) =
      -assFiberSignedTerm S η A y x := by
  have hcoord (i : A) : (x + v).1 i.1 = x.1 i.1 := by
    change x.1 i.1 + v.1 i.1 = x.1 i.1
    rw [hvA i.1 i.2, add_zero]
  have hfiber : (∀ i : A, (x + v).1 i.1 = y i) ↔
      (∀ i : A, x.1 i.1 = y i) := by
    constructor <;> intro h i
    · rw [← hcoord i]
      exact h i
    · rw [hcoord i]
      exact h i
  by_cases hx : ∀ i : A, x.1 i.1 = y i
  · have hxv : ∀ i : A, (x + v).1 i.1 = y i := hfiber.mpr hx
    change (if (∀ i : A, (x + v).1 i.1 = y i) then
        assCharacterSign S η (x + v) else 0) =
      -(if (∀ i : A, x.1 i.1 = y i) then assCharacterSign S η x else 0)
    simpa [hxv, hx] using assCharacterSign_add_eq_neg S η x v hvη
  · have hxv : ¬∀ i : A, (x + v).1 i.1 = y i := by
      exact fun h => hx (hfiber.mp h)
    change (if (∀ i : A, (x + v).1 i.1 = y i) then
        assCharacterSign S η (x + v) else 0) =
      -(if (∀ i : A, x.1 i.1 = y i) then assCharacterSign S η x else 0)
    rw [ite_eq_right hxv, ite_eq_right hx, neg_zero]

/-- Claim 24's hitting property: on every fiber obtained by fixing at most
`d` coordinates, the character has exact signed sum zero. -/
theorem ass_fiber_character_sum_eq_zero {D d : ℕ}
    (S : Submodule (ZMod 2) (Fin D → ZMod 2))
    (η : Module.Dual (ZMod 2) S)
    (hη : η ∉ assLowCoordinateCharacters S d)
    (A : Finset (Fin D)) (hA : A.card ≤ d) (y : A → ZMod 2) :
    ∑ x : S, assFiberSignedTerm S η A y x = 0 := by
  obtain ⟨v, hvA, hvη⟩ := exists_assHittingDirection S η hη A hA
  let F : S → ℝ := assFiberSignedTerm S η A y
  have hreindex : (∑ x : S, F (x + v)) = ∑ x : S, F x := by
    simpa only [Equiv.coe_addRight] using
      (Equiv.sum_comp (Equiv.addRight v) F)
  have hflip : (∑ x : S, F (x + v)) = -∑ x : S, F x := by
    calc
      (∑ x : S, F (x + v)) = ∑ x : S, -F x := by
        apply Finset.sum_congr rfl
        intro x hx
        exact assFiberSignedTerm_add_eq_neg S η A y x v hvA hvη
      _ = -∑ x : S, F x := by
        rw [Finset.sum_neg_distrib]
  have hself : (∑ x : S, F x) = -∑ x : S, F x := by
    calc
      (∑ x : S, F x) = ∑ x : S, F (x + v) := hreindex.symm
      _ = -∑ x : S, F x := hflip
  change (∑ x : S, F x) = 0
  linarith

/-! ### Claim 24: exclusion of a singleton error -/

/-- Convert a binary-field coordinate to the corresponding Boolean query
coordinate. -/
def assBoolOfBit (z : ZMod 2) : Bool := decide (z ≠ 0)

/-- The direct Boolean query of ASS23 Claim 3.7, with one Boolean coordinate
for each coordinate of the binary linear code. -/
def assDirectCodeQuery {D : ℕ} (x : Fin D → ZMod 2) : BooleanCube D :=
  fun i => assBoolOfBit (x i)

/-- The xor distance between two direct code queries is exactly the Hamming
weight of their binary difference. -/
theorem assDirectCodeQuery_xor_true_card {D : ℕ}
    (x y : Fin D → ZMod 2) :
    (Finset.univ.filter fun i : Fin D =>
      Bool.xor (assDirectCodeQuery x i) (assDirectCodeQuery y i) = true).card =
      PCP.DinurReingold.gvWeight (x - y) := by
  classical
  unfold PCP.DinurReingold.gvWeight
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases PCP.DinurReingold.zmod_two_eq_zero_or_one (x i) with hx | hx <;>
    rcases PCP.DinurReingold.zmod_two_eq_zero_or_one (y i) with hy | hy <;>
    simp [assDirectCodeQuery, assBoolOfBit, hx, hy]

/-- The Boolean query obtained from the balanced four-block padding. -/
def assCodeQuery {D : ℕ} (x : Fin D → ZMod 2) : BooleanCube (4 * D) :=
  fun i => assBoolOfBit (assPaddedWord x i)

/-- The number of coordinates where two padded Boolean queries differ is the Hamming weight
of the padded difference `assPaddedWord (x - y)`. -/
theorem assCodeQuery_xor_true_card {D : ℕ}
    (x y : Fin D → ZMod 2) :
    (Finset.univ.filter fun i : Fin (4 * D) =>
      Bool.xor (assCodeQuery x i) (assCodeQuery y i) = true).card =
      PCP.DinurReingold.gvWeight (assPaddedWord (x - y)) := by
  classical
  unfold PCP.DinurReingold.gvWeight
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  let p := finProdFinEquiv.symm i
  have hi : i = finProdFinEquiv p := by
    exact (finProdFinEquiv.apply_symm_apply i).symm
  rw [hi]
  by_cases hp : p.1.1 < 2
  · rcases PCP.DinurReingold.zmod_two_eq_zero_or_one (x p.2) with hx | hx <;>
      rcases PCP.DinurReingold.zmod_two_eq_zero_or_one (y p.2) with hy | hy <;>
      simp [assCodeQuery, assPaddedWord, assPaddedProductWord,
        assBoolOfBit, hp, hx, hy]
  · simp [assCodeQuery, assPaddedWord, assPaddedProductWord,
      assBoolOfBit, hp]

theorem assBoolOfBit_injective : Function.Injective assBoolOfBit := by
  intro a b hab
  rcases PCP.DinurReingold.zmod_two_eq_zero_or_one a with ha | ha <;>
    rcases PCP.DinurReingold.zmod_two_eq_zero_or_one b with hb | hb
  · exact ha.trans hb.symm
  · subst a
    subst b
    simp [assBoolOfBit] at hab
  · subst a
    subst b
    simp [assBoolOfBit] at hab
  · exact ha.trans hb.symm

theorem assDirectCodeQuery_injective {D : ℕ} :
    Function.Injective (assDirectCodeQuery (D := D)) := by
  intro x y hxy
  funext i
  apply assBoolOfBit_injective
  exact congrFun hxy i

theorem assCodeQuery_injective {D : ℕ} :
    Function.Injective (assCodeQuery (D := D)) := by
  intro x y hxy
  apply assPaddedWord_injective
  funext i
  apply assBoolOfBit_injective
  exact congrFun hxy i

/-- For distinct messages of a code whose nonzero padded words have weight in
`[2(n+1), 20n]`, the correlation `1 - 2·(number of differing query coordinates)/(40n)` lies in
`[0, 9/10]`. -/
theorem ass_codeQuery_correlation_bounds
    {n : ℕ} (hn : 1 ≤ n)
    (S : Submodule (ZMod 2) (Fin (10 * n) → ZMod 2))
    (hdist : ∀ z ∈ S, z ≠ 0 →
      2 * (n + 1) ≤ PCP.DinurReingold.gvWeight (assPaddedWord z) ∧
      PCP.DinurReingold.gvWeight (assPaddedWord z) ≤ 20 * n)
    (x y : S) (hxy : x ≠ y) :
    0 ≤ 1 - 2 *
        ((Finset.univ.filter fun i : Fin (4 * (10 * n)) =>
          Bool.xor (assCodeQuery x.1 i) (assCodeQuery y.1 i) = true).card : ℝ) /
          (4 * (10 * n) : ℝ) ∧
      1 - 2 *
        ((Finset.univ.filter fun i : Fin (4 * (10 * n)) =>
          Bool.xor (assCodeQuery x.1 i) (assCodeQuery y.1 i) = true).card : ℝ) /
          (4 * (10 * n) : ℝ) ≤ 9 / 10 := by
  let w :=
    (Finset.univ.filter fun i : Fin (4 * (10 * n)) =>
      Bool.xor (assCodeQuery x.1 i) (assCodeQuery y.1 i) = true).card
  have hval : x.1 ≠ y.1 := by
    intro h
    exact hxy (Subtype.ext h)
  have hdiffMem : x.1 - y.1 ∈ S := S.sub_mem x.2 y.2
  have hdiffNe : x.1 - y.1 ≠ 0 := sub_ne_zero.mpr hval
  have hweight := hdist (x.1 - y.1) hdiffMem hdiffNe
  have hwEq : w = PCP.DinurReingold.gvWeight (assPaddedWord (x.1 - y.1)) := by
    exact assCodeQuery_xor_true_card x.1 y.1
  rw [← hwEq] at hweight
  have hwLower : (2 : ℝ) * (n + 1) ≤ (w : ℝ) := by
    exact_mod_cast hweight.1
  have hwUpper : (w : ℝ) ≤ 20 * n := by
    exact_mod_cast hweight.2
  have hnR : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n by omega)
  have hden : (0 : ℝ) < 4 * (10 * n) := by positivity
  change 0 ≤ 1 - 2 * (w : ℝ) / (4 * (10 * n) : ℝ) ∧
    1 - 2 * (w : ℝ) / (4 * (10 * n) : ℝ) ≤ 9 / 10
  constructor
  · rw [sub_nonneg, div_le_one hden]
    nlinarith
  · have hfrac : (1 / 10 : ℝ) ≤
        2 * (w : ℝ) / (4 * (10 * n) : ℝ) := by
      rw [le_div_iff₀ hden]
      nlinarith
    nlinarith

/-- The character-signed value of a Boolean-cube function on one direct code
message. -/
def assDirectSignedQueryValue {D : ℕ} {G : Type*} [AddCommGroup G]
    (S : Submodule (ZMod 2) (Fin D → ZMod 2))
    (η : Module.Dual (ZMod 2) S) (f : BooleanCube D → G)
    (x : S) : G :=
  if η x = 0 then f (assDirectCodeQuery x.1) else -f (assDirectCodeQuery x.1)

/-- ASS23 Claim 3.7 cancellation: if `η` is not in `assLowCoordinateCharacters S d`, every
degree-`d` function has zero `η`-signed sum over the direct code queries. -/
theorem ass_junta_directSignedQuerySum_eq_zero {D d : ℕ}
    {G : Type*} [AddCommGroup G]
    (S : Submodule (ZMod 2) (Fin D → ZMod 2))
    (η : Module.Dual (ZMod 2) S)
    (hη : η ∉ assLowCoordinateCharacters S d)
    (f : BooleanCube D → G)
    (hf : BooleanJuntaDegreeAtMost d f) :
    ∑ x : S, assDirectSignedQueryValue S η f x = 0 := by
  classical
  rcases hf with ⟨terms, hdegree, heval⟩
  have hterm (t : BooleanJuntaTerm D G) (ht : t ∈ terms) :
      ∑ x : S, assDirectSignedQueryValue S η t.value x = 0 := by
    let A : Finset (Fin D) := t.support
    have hAcard : A.card ≤ d := hdegree t ht
    obtain ⟨v, hvA, hvη⟩ :=
      exists_assHittingDirection S η hη A hAcard
    have hvne : v ≠ 0 := by
      intro hv
      rw [hv, map_zero] at hvη
      exact zero_ne_one hvη
    have hvself : v + v = 0 := by
      apply Subtype.ext
      funext i
      exact PCP.DinurReingold.zmod_two_add_self (v.1 i)
    have hquery (x : S) :
        t.value (assDirectCodeQuery (x + v).1) =
          t.value (assDirectCodeQuery x.1) := by
      apply t.dependsOn
      intro i hi
      have hvi := hvA i hi
      simp [assDirectCodeQuery, hvi]
    have hquery' (x : S) :
        t.value (assDirectCodeQuery (x.1 + v.1)) =
          t.value (assDirectCodeQuery x.1) := hquery x
    let F : S → G := fun x => assDirectSignedQueryValue S η t.value x
    have hpair (x : S) : F x + F (x + v) = 0 := by
      rcases PCP.DinurReingold.zmod_two_eq_zero_or_one (η x) with hx | hx
      · have hxv : η (x + v) = 1 := by
          simp [map_add, hx, hvη]
        simp [F, assDirectSignedQueryValue, hx, hxv, hquery' x]
      · have hxv : η (x + v) = 0 := by
          simp [map_add, hx, hvη, PCP.DinurReingold.zmod_two_add_self]
        simp [F, assDirectSignedQueryValue, hx, hxv, hquery' x]
    have hcancel : (Finset.univ : Finset S).sum F = 0 := by
      simpa using Finset.sum_involution
        (s := (Finset.univ : Finset S)) (f := F)
        (fun x _ => x + v)
        (fun x _ => hpair x)
        (fun x _ _ hxv => hvne (by
          have h : x + v = x + 0 := by simpa using hxv
          exact add_left_cancel h))
        (fun _ _ => Finset.mem_univ _)
        (fun x _ => by simp [add_assoc, hvself])
    simpa [F] using hcancel
  have hneg (xs : List G) :
      -xs.sum = (xs.map fun z => -z).sum := by
    induction xs with
    | nil => simp
    | cons z zs ih => simp [ih, add_comm]
  have hpoint (x : S) :
      assDirectSignedQueryValue S η f x =
        (terms.map fun t => assDirectSignedQueryValue S η t.value x).sum := by
    by_cases hx : η x = 0
    · simp [assDirectSignedQueryValue, hx, heval]
    · simp only [assDirectSignedQueryValue, hx, ite_false, heval]
      rw [hneg, List.map_map]
      rfl
  have hswap (ts : List (BooleanJuntaTerm D G)) :
      (∑ x : S,
          (ts.map fun t => assDirectSignedQueryValue S η t.value x).sum) =
        (ts.map fun t =>
          ∑ x : S, assDirectSignedQueryValue S η t.value x).sum := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
        rw [ih]
  calc
    (∑ x : S, assDirectSignedQueryValue S η f x) =
        ∑ x : S,
          (terms.map fun t => assDirectSignedQueryValue S η t.value x).sum := by
      apply Finset.sum_congr rfl
      intro x hx
      exact hpoint x
    _ = (terms.map fun t =>
          ∑ x : S, assDirectSignedQueryValue S η t.value x).sum := hswap terms
    _ = 0 := by
      apply List.sum_eq_zero
      intro z hz
      rcases List.mem_map.mp hz with ⟨t, ht, rfl⟩
      exact hterm t ht

/-- If `η` is not in `assLowCoordinateCharacters S d`, a degree-`d` function cannot be
nonzero at exactly one query of the direct ASS23 Claim 3.7 code. -/
theorem ass_junta_not_singleton_on_directCode {D d : ℕ}
    {G : Type*} [AddCommGroup G]
    (S : Submodule (ZMod 2) (Fin D → ZMod 2))
    (η : Module.Dual (ZMod 2) S)
    (hη : η ∉ assLowCoordinateCharacters S d)
    (f : BooleanCube D → G)
    (hf : BooleanJuntaDegreeAtMost d f)
    (x₀ : S) (hx₀ : f (assDirectCodeQuery x₀.1) ≠ 0)
    (hother : ∀ x : S, x ≠ x₀ →
      f (assDirectCodeQuery x.1) = 0) : False := by
  classical
  have hsum := ass_junta_directSignedQuerySum_eq_zero S η hη f hf
  have hrest :
      ∑ x ∈ (Finset.univ : Finset S).erase x₀,
        assDirectSignedQueryValue S η f x = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hxne : x ≠ x₀ := (Finset.mem_erase.mp hx).1
    simp [assDirectSignedQueryValue, hother x hxne]
  have hsplit := Finset.sum_erase_add
    (Finset.univ : Finset S)
    (fun x => assDirectSignedQueryValue S η f x)
    (Finset.mem_univ x₀)
  have hxzero : assDirectSignedQueryValue S η f x₀ = 0 := by
    rw [hrest, zero_add] at hsplit
    exact hsplit.trans hsum
  by_cases hchar : η x₀ = 0
  · apply hx₀
    simpa [assDirectSignedQueryValue, hchar] using hxzero
  · apply hx₀
    have hneg : -f (assDirectCodeQuery x₀.1) = 0 := by
      simpa [assDirectSignedQueryValue, hchar] using hxzero
    exact neg_eq_zero.mp hneg

/-- The character-signed value of a Boolean-cube function on one code
message. -/
def assSignedQueryValue {D : ℕ} {G : Type*} [AddCommGroup G]
    (S : Submodule (ZMod 2) (Fin D → ZMod 2))
    (η : Module.Dual (ZMod 2) S) (f : BooleanCube (4 * D) → G)
    (x : S) : G :=
  if η x = 0 then f (assCodeQuery x.1) else -f (assCodeQuery x.1)

/-- Claim 24 cancellation: if `η` is not in `assLowCoordinateCharacters S d`, every
degree-`d` function has zero `η`-signed sum over the padded code queries. -/
theorem ass_junta_signedQuerySum_eq_zero {D d : ℕ}
    {G : Type*} [AddCommGroup G]
    (S : Submodule (ZMod 2) (Fin D → ZMod 2))
    (η : Module.Dual (ZMod 2) S)
    (hη : η ∉ assLowCoordinateCharacters S d)
    (f : BooleanCube (4 * D) → G)
    (hf : BooleanJuntaDegreeAtMost d f) :
    ∑ x : S, assSignedQueryValue S η f x = 0 := by
  classical
  rcases hf with ⟨terms, hdegree, heval⟩
  have hterm (t : BooleanJuntaTerm (4 * D) G) (ht : t ∈ terms) :
      ∑ x : S, assSignedQueryValue S η t.value x = 0 := by
    let A : Finset (Fin D) :=
      t.support.image fun i => (finProdFinEquiv.symm i).2
    have hAcard : A.card ≤ d := by
      exact Finset.card_image_le.trans (hdegree t ht)
    obtain ⟨v, hvA, hvη⟩ :=
      exists_assHittingDirection S η hη A hAcard
    have hvne : v ≠ 0 := by
      intro hv
      rw [hv, map_zero] at hvη
      exact zero_ne_one hvη
    have hvself : v + v = 0 := by
      apply Subtype.ext
      funext i
      exact PCP.DinurReingold.zmod_two_add_self (v.1 i)
    have hquery (x : S) :
        t.value (assCodeQuery (x + v).1) =
          t.value (assCodeQuery x.1) := by
      apply t.dependsOn
      intro i hi
      let p := finProdFinEquiv.symm i
      have hiA : p.2 ∈ A := by
        exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
      have hvi := hvA p.2 hiA
      apply congrArg assBoolOfBit
      change assPaddedProductWord (x + v).1 p =
        assPaddedProductWord x.1 p
      by_cases hp : p.1.1 < 2
      · simp [assPaddedProductWord, hp, hvi]
      · simp [assPaddedProductWord, hp]
    have hquery' (x : S) :
        t.value (assCodeQuery (x.1 + v.1)) =
          t.value (assCodeQuery x.1) := hquery x
    let F : S → G := fun x => assSignedQueryValue S η t.value x
    have hpair (x : S) : F x + F (x + v) = 0 := by
      rcases PCP.DinurReingold.zmod_two_eq_zero_or_one (η x) with hx | hx
      · have hxv : η (x + v) = 1 := by
          simp [map_add, hx, hvη]
        simp [F, assSignedQueryValue, hx, hxv, hquery' x]
      · have hxv : η (x + v) = 0 := by
          simp [map_add, hx, hvη, PCP.DinurReingold.zmod_two_add_self]
        simp [F, assSignedQueryValue, hx, hxv, hquery' x]
    have hcancel : (Finset.univ : Finset S).sum F = 0 := by
      simpa using Finset.sum_involution
        (s := (Finset.univ : Finset S)) (f := F)
        (fun x _ => x + v)
        (fun x _ => hpair x)
        (fun x _ _ hxv => hvne (by
          have h : x + v = x + 0 := by simpa using hxv
          exact add_left_cancel h))
        (fun _ _ => Finset.mem_univ _)
        (fun x _ => by simp [add_assoc, hvself])
    simpa [F] using hcancel
  have hneg (xs : List G) :
      -xs.sum = (xs.map fun z => -z).sum := by
    induction xs with
    | nil => simp
    | cons z zs ih => simp [ih, add_comm]
  have hpoint (x : S) :
      assSignedQueryValue S η f x =
        (terms.map fun t => assSignedQueryValue S η t.value x).sum := by
    by_cases hx : η x = 0
    · simp [assSignedQueryValue, hx, heval]
    · simp only [assSignedQueryValue, hx, ite_false, heval]
      rw [hneg, List.map_map]
      rfl
  have hswap (ts : List (BooleanJuntaTerm (4 * D) G)) :
      (∑ x : S,
          (ts.map fun t => assSignedQueryValue S η t.value x).sum) =
        (ts.map fun t =>
          ∑ x : S, assSignedQueryValue S η t.value x).sum := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
        rw [ih]
  calc
    (∑ x : S, assSignedQueryValue S η f x) =
        ∑ x : S,
          (terms.map fun t => assSignedQueryValue S η t.value x).sum := by
      apply Finset.sum_congr rfl
      intro x hx
      exact hpoint x
    _ = (terms.map fun t =>
          ∑ x : S, assSignedQueryValue S η t.value x).sum := hswap terms
    _ = 0 := by
      apply List.sum_eq_zero
      intro z hz
      rcases List.mem_map.mp hz with ⟨t, ht, rfl⟩
      exact hterm t ht

/-- ASS23 Claim 24: if `η` is not in `assLowCoordinateCharacters S d`, a degree-`d` function
cannot be nonzero at exactly one query of the padded binary code. -/
theorem ass_junta_not_singleton_on_code {D d : ℕ}
    {G : Type*} [AddCommGroup G]
    (S : Submodule (ZMod 2) (Fin D → ZMod 2))
    (η : Module.Dual (ZMod 2) S)
    (hη : η ∉ assLowCoordinateCharacters S d)
    (f : BooleanCube (4 * D) → G)
    (hf : BooleanJuntaDegreeAtMost d f)
    (x₀ : S) (hx₀ : f (assCodeQuery x₀.1) ≠ 0)
    (hother : ∀ x : S, x ≠ x₀ → f (assCodeQuery x.1) = 0) : False := by
  classical
  have hsum := ass_junta_signedQuerySum_eq_zero S η hη f hf
  have hrest :
      ∑ x ∈ (Finset.univ : Finset S).erase x₀,
        assSignedQueryValue S η f x = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hxne : x ≠ x₀ := by
      exact (Finset.mem_erase.mp hx).1
    simp [assSignedQueryValue, hother x hxne]
  have hsplit := Finset.sum_erase_add
    (Finset.univ : Finset S) (fun x => assSignedQueryValue S η f x)
    (Finset.mem_univ x₀)
  have hxzero : assSignedQueryValue S η f x₀ = 0 := by
    rw [hrest, zero_add] at hsplit
    exact hsplit.trans hsum
  by_cases hchar : η x₀ = 0
  · apply hx₀
    simpa [assSignedQueryValue, hchar] using hxzero
  · apply hx₀
    have hneg : -f (assCodeQuery x₀.1) = 0 := by
      simpa [assSignedQueryValue, hchar] using hxzero
    exact neg_eq_zero.mp hneg

/-- The exact-one Bonferroni inequality used in ASS23 Lemma 15, equation (4): the probability
that exactly one event of the family holds is at least the sum of the probabilities minus the
sum of the pairwise intersection probabilities over ordered pairs. -/
theorem ass_eventProb_exactlyOne_ge_sum_sub_offDiag
    {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (s : Finset α) (pred : α → Ω → Prop)
    [∀ y ω, Decidable (pred y ω)] :
    (∑ y ∈ s, Probability.eventProb (pred y)) -
        (∑ p ∈ s.offDiag,
          Probability.eventProb (fun ω : Ω => pred p.1 ω ∧ pred p.2 ω)) ≤
      Probability.eventProb (fun ω : Ω =>
        (s.filter fun y => pred y ω).card = 1) := by
  classical
  have hpoint (ω : Ω) :
      (∑ y ∈ s, Codes.Agreement.propIndicator (pred y ω)) -
          (∑ p ∈ s.offDiag,
            Codes.Agreement.propIndicator (pred p.1 ω ∧ pred p.2 ω)) ≤
        Codes.Agreement.propIndicator
          ((s.filter fun y => pred y ω).card = 1) := by
    let A : Finset α := s.filter fun y => pred y ω
    have hsingle :
        (∑ y ∈ s, Codes.Agreement.propIndicator (pred y ω)) =
          (A.card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro y hy
      by_cases h : pred y ω <;> simp [Codes.Agreement.propIndicator, h]
    have hfilter :
        s.offDiag.filter (fun p : α × α => pred p.1 ω ∧ pred p.2 ω) =
          A.offDiag := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_offDiag]
      simp [A]
      tauto
    have hpair :
        (∑ p ∈ s.offDiag,
          Codes.Agreement.propIndicator (pred p.1 ω ∧ pred p.2 ω)) =
            (A.offDiag.card : ℝ) := by
      rw [← hfilter, Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro p hp
      by_cases h : pred p.1 ω ∧ pred p.2 ω <;>
        simp [Codes.Agreement.propIndicator, h]
    have hoff :
        (A.offDiag.card : ℝ) =
          (A.card : ℝ) * (A.card : ℝ) - (A.card : ℝ) := by
      rw [Finset.offDiag_card, Nat.cast_sub]
      · norm_num
      · exact Nat.le_mul_self A.card
    rw [hsingle, hpair, hoff]
    change (A.card : ℝ) -
        ((A.card : ℝ) * (A.card : ℝ) - (A.card : ℝ)) ≤
      Codes.Agreement.propIndicator (A.card = 1)
    by_cases hA : A.card = 1
    · simp [Codes.Agreement.propIndicator, hA]
    · simp only [Codes.Agreement.propIndicator, ite_eq_right hA]
      rcases Nat.eq_zero_or_pos A.card with hzero | hpos
      · simp [hzero]
      · have htwo : 2 ≤ A.card := by omega
        have htwoR : (2 : ℝ) ≤ A.card := by exact_mod_cast htwo
        nlinarith
  rw [Codes.HadLintest.sum_eventProb_eq_avg_sum s pred]
  rw [Codes.HadLintest.sum_offDiag_eventProb_eq_avg_sum s pred]
  rw [← Probability.avg_sub]
  apply Probability.avg_le_avg
  intro ω
  exact hpoint ω

/-- The Boolean small-set expansion bound of ASS23 Claim 19: for `0 ≤ τ ≤ 1` and a set `A`
of measure `δ > 0`, `⟨1_A, T_τ 1_A⟩ ≤ δ^(2/(1+τ))`. -/
theorem ass_indicator_noise_pair_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : ℝ) (hτ_nonneg : 0 ≤ τ) (hτ_le : τ ≤ 1)
    (A : Finset (Boolean.Cube.Ω ι)) (δ : ℝ)
    (hδ : Boolean.Cube.measure A = δ) (hδ_pos : 0 < δ) :
    Boolean.Cube.ip (Boolean.Cube.indicator A) (Boolean.Cube.Tρ τ (Boolean.Cube.indicator A)) ≤
      δ ^ (2 / (1 + τ)) := by
  let ρ : ℝ := Real.sqrt τ
  have hρ_nonneg : 0 ≤ ρ := Real.sqrt_nonneg τ
  have hρ_le : ρ ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_le_sqrt hτ_le
  have hρ_sq : ρ ^ 2 = τ := by
    exact Real.sq_sqrt hτ_nonneg
  have henergy :
      Boolean.Cube.ip (Boolean.Cube.indicator A) (Boolean.Cube.Tρ τ (Boolean.Cube.indicator A)) =
        Boolean.Cube.ip (Boolean.Cube.Tρ ρ (Boolean.Cube.indicator A))
          (Boolean.Cube.Tρ ρ (Boolean.Cube.indicator A)) := by
    rw [Boolean.Cube.ip_eq_sum_fhat, Boolean.Cube.ip_eq_sum_fhat]
    apply Finset.sum_congr rfl
    intro S _
    simp only [Boolean.Cube.fhat_Tρ]
    rw [← hρ_sq]
    have hpow : (ρ ^ 2) ^ S.card = ρ ^ S.card * ρ ^ S.card := by
      rw [← pow_mul]
      rw [show 2 * S.card = S.card + S.card by omega, pow_add]
    rw [hpow]
    ring
  rw [henergy]
  simpa [hρ_sq] using
    (Boolean.Cube.bonami_beckner_indicator ρ hρ_nonneg hρ_le A δ hδ hδ_pos)

/-- The one-coordinate finite coupling used in ASS23 Claim 19.  Sampling a
code coordinate whose pair-difference mask has weight `w` applies Boolean
noise with correlation `1 - 2w/N` at the selected ambient coordinate. -/
theorem ass_avg_sampled_flip_eq_Tρ_coord
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ℕ} (hN : 0 < N) (mask : Fin N → Bool)
    (i : ι) (f : Boolean.Cube.Ω ι → ℝ) (x : Boolean.Cube.Ω ι) :
    Probability.avg (fun a : Fin N =>
      f (if mask a = true then Boolean.Cube.flipAt i x else x)) =
      Boolean.Cube.Tρ_coord
        (1 - 2 * (((Finset.univ.filter fun a : Fin N =>
          mask a = true).card : ℕ) : ℝ) / (N : ℝ))
        i f x := by
  classical
  rw [Probability.avg_fin_eq_sum_div]
  simp_rw [apply_ite]
  change ((∑ a ∈ Finset.univ,
    if mask a = true then f (Boolean.Cube.flipAt i x) else f x) / (N : ℝ)) = _
  rw [Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hcard :=
    Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (fun a : Fin N => mask a = true)
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  have hcardR :
      ((Finset.univ.filter fun a : Fin N => mask a = true).card : ℝ) +
          ((Finset.univ.filter fun a : Fin N => ¬mask a = true).card : ℝ) =
        (N : ℝ) := by
    exact_mod_cast hcard
  have hfalse :
      ((Finset.univ.filter fun a : Fin N => ¬mask a = true).card : ℝ) =
        (N : ℝ) -
          ((Finset.univ.filter fun a : Fin N => mask a = true).card : ℝ) := by
    linarith
  rw [hfalse]
  unfold Boolean.Cube.Tρ_coord
  have hNR : (N : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hN)
  field_simp
  ring

/-- The one-coordinate marginal in the finite seed pushforward from ASS23
Claim 19.  A uniformly sampled code coordinate reads the true mask fiber with
probability equal to its relative cardinality. -/
theorem ass_mask_marginal_real
    {N : ℕ} (hN : 0 < N) (mask : Fin N → Bool) (b : Bool) :
    (∑ _t ∈ Finset.univ.filter (fun t : Fin N => mask t = b),
        (1 / (N : ℝ))) =
      if b then
        ((Finset.univ.filter fun a : Fin N => mask a = true).card : ℝ) /
          (N : ℝ)
      else
        1 - ((Finset.univ.filter fun a : Fin N => mask a = true).card : ℝ) /
          (N : ℝ) := by
  classical
  have hw :
      (Finset.univ.filter fun a : Fin N => mask a = true).card ≤ N := by
    simpa using
      (Finset.card_le_card
        (Finset.filter_subset (fun a : Fin N => mask a = true) Finset.univ))
  have hNR : (N : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hN
  cases b with
  | false =>
      have hcard :=
        Finset.card_filter_add_card_filter_not
          (s := Finset.univ) (fun a : Fin N => mask a = true)
      have hcard' :
          (Finset.univ.filter fun a : Fin N => mask a = true).card +
              (Finset.univ.filter fun a : Fin N => mask a = false).card = N := by
        simpa [Bool.not_eq_true] using hcard
      have hfalse :
          (Finset.univ.filter fun a : Fin N => mask a = false).card =
            N - (Finset.univ.filter fun a : Fin N => mask a = true).card := by
        omega
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [hfalse, Nat.cast_sub hw]
      norm_num
      field_simp
  | true =>
      simp [div_eq_mul_inv]

/-- Averaging `f (x · z)` over the product noise distribution `PCP.FDist.noiseCube ι q`
(the coordinates of `z` are independent and `true` with probability `q`) gives `T_(1-2q) f x`. -/
theorem ass_noiseCube_expect_eq_Tρ
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : NNReal) (hq : q ≤ 1)
    (f : Boolean.Cube.Ω ι → ℝ) (x : Boolean.Cube.Ω ι) :
    (∑ z : Boolean.Cube.Ω ι,
      ((PCP.FDist.noiseCube ι q hq).p z : ℝ) *
        f (PCP.BoolCube.mul x z)) =
      Boolean.Cube.Tρ (1 - 2 * (q : ℝ)) f x := by
  have hT :
      Boolean.Cube.Tρ (1 - 2 * (q : ℝ)) f x =
        ∑ S : Finset ι,
          (1 - 2 * (q : ℝ)) ^ S.card * Boolean.Cube.fhat f S * Boolean.Cube.χ S x := by
    have hexpand :=
      congrFun (Boolean.Cube.fourier_expand
        (Boolean.Cube.Tρ (1 - 2 * (q : ℝ)) f)) x
    simpa [Boolean.Cube.fhat_Tρ] using hexpand
  rw [hT]
  simp_rw [show ∀ z : Boolean.Cube.Ω ι,
      f (PCP.BoolCube.mul x z) =
        ∑ S : Finset ι,
          Boolean.Cube.fhat f S * Boolean.Cube.χ S x * Boolean.Cube.χ S z by
    intro z
    have hexpand := congrFun (Boolean.Cube.fourier_expand f) (PCP.BoolCube.mul x z)
    simpa [PCP.Hastad.Fourier.chi_mul_cube, mul_assoc] using hexpand]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  calc
    (∑ z : Boolean.Cube.Ω ι,
        ((PCP.FDist.noiseCube ι q hq).p z : ℝ) *
          (Boolean.Cube.fhat f S * Boolean.Cube.χ S x * Boolean.Cube.χ S z)) =
        (Boolean.Cube.fhat f S * Boolean.Cube.χ S x) *
          ∑ z : Boolean.Cube.Ω ι,
            ((PCP.FDist.noiseCube ι q hq).p z : ℝ) * Boolean.Cube.χ S z := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = (1 - 2 * (q : ℝ)) ^ S.card *
          Boolean.Cube.fhat f S * Boolean.Cube.χ S x := by
      rw [PCP.Hastad.Fourier.noiseCube_chi_expectation S q hq]
      ring

/-- The seed pushforward in ASS23 Claim 19. Sampling one code coordinate independently for
each ambient coordinate and flipping where the fixed difference mask is set applies the noise
operator `T_ρ` with `ρ = 1 - 2·(mask weight)/N`. -/
theorem ass_avg_sampledMask_eq_Tρ
    {n N : ℕ} (hN : 0 < N) (mask : Fin N → Bool)
    (f : Boolean.Cube.Ω (Fin n) → ℝ) (x : Boolean.Cube.Ω (Fin n)) :
    Probability.avg (fun φ : Fin n → Fin N =>
      f (PCP.BoolCube.mul x (fun j => mask (φ j)))) =
      Boolean.Cube.Tρ
        (1 - 2 *
          ((Finset.univ.filter fun a : Fin N => mask a = true).card : ℝ) /
            (N : ℝ)) f x := by
  classical
  let w := (Finset.univ.filter fun a : Fin N => mask a = true).card
  let q : NNReal := (w : NNReal) / (N : NNReal)
  have hw : w ≤ N := by
    dsimp [w]
    simpa using
      (Finset.card_le_card
        (Finset.filter_subset (fun a : Fin N => mask a = true) Finset.univ))
  have hq : q ≤ 1 := by
    dsimp [q]
    rw [div_le_one (by exact_mod_cast hN)]
    exact_mod_cast hw
  have hmargNoise (b : Bool) :
      (∑ t ∈ Finset.univ.filter (fun t : Fin N => mask t = b),
          (1 / (N : ℝ))) =
        ((PCP.FDist.noiseBit q hq).p b : ℝ) := by
    rw [ass_mask_marginal_real hN mask b]
    cases b with
    | false =>
        rw [PCP.FDist.noiseBit_apply_false]
        simp only [NNReal.coe_sub hq]
        rfl
    | true =>
        rw [PCP.FDist.noiseBit_apply_true]
        rfl
  have hpush :=
    PCP.DinurReingold.sum_pi_pushforward
      (V := Bool) (σ := Fin N) (ℓ := n)
      (fun _ _ => (1 / (N : ℝ))) (fun _ t => mask t)
      (fun z => f (PCP.BoolCube.mul x z))
  have hdist :
      (∑ φ : Fin n → Fin N,
          (∏ _j : Fin n, (1 / (N : ℝ))) *
            f (PCP.BoolCube.mul x (fun j => mask (φ j)))) =
        ∑ z : Boolean.Cube.Ω (Fin n),
          ((PCP.FDist.noiseCube (Fin n) q hq).p z : ℝ) *
            f (PCP.BoolCube.mul x z) := by
    rw [hpush]
    apply Finset.sum_congr rfl
    intro z _hz
    congr 1
    simp_rw [hmargNoise]
    simp only [PCP.FDist.noiseCube,
      Probability.FDist.pi_apply, NNReal.coe_prod]
  have hprod :
      (∏ _j : Fin n, (1 / (N : ℝ))) =
        1 / (Fintype.card (Fin n → Fin N) : ℝ) := by
    simp
  have havg :
      Probability.avg (fun φ : Fin n → Fin N =>
          f (PCP.BoolCube.mul x (fun j => mask (φ j)))) =
        ∑ φ : Fin n → Fin N,
          (∏ _j : Fin n, (1 / (N : ℝ))) *
            f (PCP.BoolCube.mul x (fun j => mask (φ j))) := by
    unfold Probability.avg
    rw [← Finset.mul_sum, hprod, div_eq_mul_inv]
    ring
  rw [havg, hdist, ass_noiseCube_expect_eq_Tρ q hq f x]
  congr 2
  rw [show (q : ℝ) =
      ((Finset.univ.filter fun a : Fin N => mask a = true).card : ℝ) /
        (N : ℝ) by simp [q, w]]
  ring

/-- ASS23 Claim 19 pair-event identity: with the first query a uniform cube point and the
second its flip along the sampled mask, the probability that both lie in `A` is
`⟨1_A, T_ρ 1_A⟩`, `ρ = 1 - 2·(mask weight)/N`. -/
theorem ass_avg_sampledMask_pair_eq_ip
    {n N : ℕ} (hN : 0 < N) (mask : Fin N → Bool)
    (A : Finset (Boolean.Cube.Ω (Fin n))) :
    Probability.avg (fun x : Boolean.Cube.Ω (Fin n) =>
      Probability.avg (fun φ : Fin n → Fin N =>
        Boolean.Cube.indicator A x *
          Boolean.Cube.indicator A
            (PCP.BoolCube.mul x (fun j => mask (φ j))))) =
      Boolean.Cube.ip (Boolean.Cube.indicator A)
        (Boolean.Cube.Tρ
          (1 - 2 *
            ((Finset.univ.filter fun a : Fin N => mask a = true).card : ℝ) /
              (N : ℝ))
          (Boolean.Cube.indicator A)) := by
  unfold Boolean.Cube.ip
  rw [Boolean.Cube.avg_eq_UST_avg]
  apply congrArg Probability.avg
  funext x
  rw [Probability.avg_mul_left]
  rw [ass_avg_sampledMask_eq_Tρ hN mask (Boolean.Cube.indicator A) x]

/-- ASS23 Claim 19 for two distinct messages of the padded code: the probability that both
queries lie in a set `A` of measure `δ > 0` is at most `δ^(20/19)`. -/
theorem ass_distinct_codeQuery_pair_le
    {m n : ℕ} (hn : 1 ≤ n)
    (S : Submodule (ZMod 2) (Fin (10 * n) → ZMod 2))
    (hdist : ∀ z ∈ S, z ≠ 0 →
      2 * (n + 1) ≤ PCP.DinurReingold.gvWeight (assPaddedWord z) ∧
      PCP.DinurReingold.gvWeight (assPaddedWord z) ≤ 20 * n)
    (u v : S) (huv : u ≠ v)
    (A : Finset (Boolean.Cube.Ω (Fin m))) (δ : ℝ)
    (hδ : Boolean.Cube.measure A = δ) (hδ_pos : 0 < δ) :
    Probability.avg (fun x : Boolean.Cube.Ω (Fin m) =>
      Probability.avg (fun φ : Fin m → Fin (4 * (10 * n)) =>
        Boolean.Cube.indicator A x *
          Boolean.Cube.indicator A
            (PCP.BoolCube.mul x (fun j =>
              Bool.xor (assCodeQuery u.1 (φ j))
                (assCodeQuery v.1 (φ j)))))) ≤
      δ ^ (20 / 19 : ℝ) := by
  let mask : Fin (4 * (10 * n)) → Bool := fun i =>
    Bool.xor (assCodeQuery u.1 i) (assCodeQuery v.1 i)
  let τ : ℝ :=
    1 - 2 *
      ((Finset.univ.filter fun i : Fin (4 * (10 * n)) =>
        mask i = true).card : ℝ) / (4 * (10 * n) : ℝ)
  have htau := ass_codeQuery_correlation_bounds hn S hdist u v huv
  have htau_nonneg : 0 ≤ τ := by
    simpa [τ, mask] using htau.1
  have htau_upper : τ ≤ 9 / 10 := by
    simpa [τ, mask] using htau.2
  have htau_le : τ ≤ 1 := htau_upper.trans (by norm_num)
  have hN : 0 < 4 * (10 * n) := by omega
  have hδ_le : δ ≤ 1 := by
    rw [← hδ]
    unfold Boolean.Cube.measure
    rw [div_le_one (by positivity)]
    exact_mod_cast Finset.card_le_univ A
  have hexp : (20 / 19 : ℝ) ≤ 2 / (1 + τ) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  calc
    Probability.avg (fun x : Boolean.Cube.Ω (Fin m) =>
        Probability.avg (fun φ : Fin m → Fin (4 * (10 * n)) =>
          Boolean.Cube.indicator A x *
            Boolean.Cube.indicator A
              (PCP.BoolCube.mul x (fun j =>
                Bool.xor (assCodeQuery u.1 (φ j))
                  (assCodeQuery v.1 (φ j)))))) =
        Boolean.Cube.ip (Boolean.Cube.indicator A) (Boolean.Cube.Tρ τ (Boolean.Cube.indicator A)) := by
      simpa [τ, mask] using
        (ass_avg_sampledMask_pair_eq_ip
          (n := m) hN mask A)
    _ ≤ δ ^ (2 / (1 + τ)) :=
      ass_indicator_noise_pair_le τ htau_nonneg htau_le A δ hδ hδ_pos
    _ ≤ δ ^ (20 / 19 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le hexp

end

end Slice.LowDegreeTest
