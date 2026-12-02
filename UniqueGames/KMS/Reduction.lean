import UniqueGames.KMS.Transitive.Bundled
import UniqueGames.KMS.JointParameters
import UniqueGames.KMS.SourceGap
import UniqueGames.DKKMS.Statements
import PCP.SlidingScale.Basic

/-!
# KMS: the reduction from regular 3-Lin to 2-to-2 games

This file states the reduction of Khot–Minzer–Safra (KMS), *On Independent Sets, 2-to-2 Games
and Grassmann Graphs*, as an instance of the abstract `GapReduces` interface. The source is
`Gap3Lin` on regular instances with at least one equation; the target is the transitive 2-to-2
games of `UniqueGames.KMS.TransitiveGame`, with completeness a `(1, 1 - δ)` coloring and
soundness the absence of a `(j, δ)` coloring. The source promises include regularity and a
nonempty equation set, the domain on which the construction is proved; outside it the map
returns a fixed trivial game, which is therefore never used on an instance satisfying either
promise.

## Main results

* `sizedGapReduction_of_kms_parameters`: the reduction at fixed parameters, with a polynomial
  bound on the number of vertices of the output game.
* `kms_main_reduction_of_GrassmannMain2`: the main reduction (Theorem 1.8 of the paper), assuming
  the paper's Grassmann hypothesis `GrassmannMain2`.
* `kms_main_hardness_of_regularGap3Lin`: its composition with regular `Gap3Lin` hardness
  (Theorem 3.1 of the paper).
-/

noncomputable section

namespace UniqueGames.KMS
namespace Reduction

open Classical
open ConstantRegime
open DKKMS
open DKKMS.ThreeLin
open OuterPoints
open SourceBlowup
open Games
open Grassmann.Pseudorandom
open GlobalColoring
open UniqueGames.KMS.TransitiveGame Boolean

universe u v

/-! ## Source and target promise predicates -/

/-- Regular `Gap3Lin` hardness with soundness `s` relative to a source gap problem
`srcYes`/`srcNo`: `1/2 < s < 1`, and for every `ε > 0` the source problem reduces (`GapReduces`)
to `Gap3LinYes ε` versus `Gap3LinNo s`.

This is the form of Theorem 3.1 of the paper (regular 3-Lin hardness, obtained from Håstad's
theorem), written with the promises of this file rather than
`UniqueGames.DKKMS.Gap3LinYes`/`Gap3LinNo`. As in the paper, the soundness constant lies in
`(1/2, 1)`. The lower bound rules out `s < 1/2`, where the no-promise is unsatisfiable because
some assignment satisfies at least half of the equations. -/
def RegularGap3LinHardness {S : Type*}
    (srcYes srcNo : S → Prop) (s : ℝ) : Prop :=
  1 / 2 < s ∧ s < 1 ∧ ∀ ε : ℝ, 0 < ε →
    GapReduces srcYes srcNo (Gap3LinYes ε) (Gap3LinNo s)

/-! ## A fixed regular fallback instance

`UniqueGames.DKKMS.Gap3LinHardness` is stated for bundled instances that may have no equations,
whereas the KMS construction needs `0 < m`. The fixed regular instance below (15 variables,
25 equations) replaces the empty outputs of a source reduction. Six of its equations have
right-hand sides summing to `1` while every variable occurs exactly twice among them, so the
instance is unsatisfiable. -/

/-- The variables of equation `e = 5a + b` (`a, b < 5`) of the fallback instance:
`a`, `5 + b` and `10 + (a + b) % 5`. -/
def regularFallbackVars (e : Fin 25) : Finset (Fin 15) :=
  let a := e.val / 5
  let b := e.val % 5
  {⟨a, by omega⟩, ⟨5 + b, by omega⟩, ⟨10 + (a + b) % 5, by omega⟩}

/-- The right-hand side of the fallback instance: `1` on equation `1`, `0` elsewhere. -/
def regularFallbackRhs (e : Fin 25) : F2 :=
  if e.val = 1 then 1 else 0

/-- The fallback 3-Lin instance on 15 variables and 25 equations. -/
def regularFallbackInst : ThreeLin (Fin 15) (Fin 25) where
  vars := regularFallbackVars
  card_vars := by decide
  rhs := regularFallbackRhs

theorem regularFallbackInst_isRegular : regularFallbackInst.IsRegular := by
  constructor
  · intro e e' hne
    change (regularFallbackVars e ∩ regularFallbackVars e').card ≤ 1
    revert e e'
    decide +kernel
  · intro i
    fin_cases i <;> decide

/-- The fallback instance as a bundled regular 3-Lin instance. -/
def regularFallback : BundledThreeLin where
  n := 15
  m := 25
  inst := regularFallbackInst
  regular := regularFallbackInst_isRegular

theorem regularFallback_unsatisfiable :
    ¬ ∃ x : ThreeLin.Space (Fin 15), ∀ e, regularFallbackInst.Satisfies x e := by
  rintro ⟨x, hx⟩
  have h1 := (ThreeLin.satisfies_iff.mp (hx 1))
  have h2 := (ThreeLin.satisfies_iff.mp (hx 2))
  have h5 := (ThreeLin.satisfies_iff.mp (hx 5))
  have h7 := (ThreeLin.satisfies_iff.mp (hx 7))
  have h10 := (ThreeLin.satisfies_iff.mp (hx 10))
  have h11 := (ThreeLin.satisfies_iff.mp (hx 11))
  simp [regularFallbackInst, regularFallbackVars, regularFallbackRhs] at h1 h2 h5 h7 h10 h11
  have hsum :
      (x 0 + (x 6 + x 11)) + (x 0 + (x 7 + x 12))
          + (x 1 + (x 5 + x 11)) + (x 1 + (x 7 + x 13))
          + (x 2 + (x 5 + x 12)) + (x 2 + (x 6 + x 13)) =
        (1 : F2) + 0 + 0 + 0 + 0 + 0 := by
    rw [h1, h2, h5, h7, h10, h11]
  ring_nf at hsum
  have htwo : (2 : F2) = 0 := by decide
  rw [htwo] at hsum
  norm_num at hsum

theorem regularFallback_satFrac_le (x : ThreeLin.Space (Fin 15)) :
    regularFallbackInst.satFrac x ≤ 24 / 25 := by
  classical
  have hcard :
      (Finset.univ.filter fun e => regularFallbackInst.Satisfies x e).card ≤ 24 := by
    by_contra hc
    push Not at hc
    have hall :
        (Finset.univ.filter fun e => regularFallbackInst.Satisfies x e) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      have hle := Finset.card_filter_le (Finset.univ : Finset (Fin 25))
        fun e => regularFallbackInst.Satisfies x e
      simp only [Finset.card_univ, Fintype.card_fin] at hle ⊢
      omega
    apply regularFallback_unsatisfiable
    refine ⟨x, ?_⟩
    intro e
    have he : e ∈ Finset.univ.filter fun e => regularFallbackInst.Satisfies x e := by
      rw [hall]
      exact Finset.mem_univ _
    exact (Finset.mem_filter.1 he).2
  have hcardR :
      ((Finset.univ.filter fun e => regularFallbackInst.Satisfies x e).card : ℝ) ≤ 24 := by
    exact_mod_cast hcard
  rw [ThreeLin.satFrac]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  linarith

theorem source_yes_nonempty_of_lt_one {ε : ℝ} (hε : ε < 1)
    {I : BundledThreeLin} (h : DKKMS.Gap3LinYes ε I) : 0 < I.m := by
  by_contra hm
  have hm0 : I.m = 0 := Nat.eq_zero_of_not_pos hm
  obtain ⟨x, hx⟩ := h
  have hfrac : I.inst.satFrac x = 0 := by
    rw [ThreeLin.satFrac]
    simp [hm0]
  linarith

/-- Every `UniqueGames.DKKMS.Gap3LinHardness` with soundness `s` gives
`RegularGap3LinHardness` with soundness `max s (24/25)`: outputs of the source reduction with no
equations are replaced by `regularFallback`, which is unsatisfiable and so satisfies at most a
`24/25` fraction of its equations. This changes only how empty outputs are represented; it makes
no complexity claim. -/
theorem regularGap3LinHardness_of_gap3LinHardness
    {S : Type*} {srcYes srcNo : S → Prop} {s : ℝ}
    (h : DKKMS.Gap3LinHardness srcYes srcNo s) :
    RegularGap3LinHardness srcYes srcNo (max s (24 / 25)) := by
  have hs'lower : 1 / 2 < max s (24 / 25) := by
    exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hs'upper : max s (24 / 25) < 1 := by
    exact max_lt h.1 (by norm_num)
  refine ⟨hs'lower, hs'upper, ?_⟩
  intro ε hε
  obtain ⟨f, hfy, hfn⟩ := h.2 ε hε
  let f' : S → BundledThreeLin := fun z =>
    if (f z).m = 0 then regularFallback else f z
  refine ⟨f', ?_, ?_⟩
  · intro z hz
    have hyes := hfy z hz
    by_cases hmzero : (f z).m = 0
    · have hmap : f' z = regularFallback := by simp [f', hmzero]
      rw [hmap]
      by_cases hεone : 1 ≤ ε
      · refine ⟨⟨regularFallback.regular, ?_⟩, ?_⟩
        · change 0 < 25
          norm_num
        refine ⟨fun _ => 0, ?_⟩
        change 1 - ε ≤ regularFallbackInst.satFrac (fun _ : Fin 15 => 0)
        have hnonneg :
            0 ≤ regularFallbackInst.satFrac (fun _ : Fin 15 => 0) := by
          rw [ThreeLin.satFrac]
          positivity
        linarith
      · have hεlt : ε < 1 := lt_of_not_ge hεone
        have hmpos := source_yes_nonempty_of_lt_one hεlt hyes
        exact (Nat.ne_of_gt hmpos hmzero).elim
    · have hmpos : 0 < (f z).m := Nat.pos_of_ne_zero hmzero
      have hmap : f' z = f z := by simp [f', hmzero]
      rw [hmap]
      exact ⟨⟨(f z).regular, hmpos⟩, hyes⟩
  · intro z hz
    have hno := hfn z hz
    by_cases hmzero : (f z).m = 0
    · have hmap : f' z = regularFallback := by simp [f', hmzero]
      rw [hmap]
      refine ⟨⟨regularFallback.regular, ?_⟩, ?_⟩
      · change 0 < 25
        norm_num
      intro x
      exact (regularFallback_satFrac_le x).trans (le_max_right _ _)
    · have hmpos : 0 < (f z).m := Nat.pos_of_ne_zero hmzero
      have hmap : f' z = f z := by simp [f', hmzero]
      rw [hmap]
      refine ⟨⟨(f z).regular, hmpos⟩, ?_⟩
      intro x
      exact (hno x).trans (le_max_left _ _)

/-- The completeness promise of the target: `G` is a nonempty 2-to-2 game with alphabet size
`2 ^ ell` and quotient size `2 ^ (ell - 1)` that has a `(1, 1 - δ)` coloring. -/
def JDeltaYes (ell : ℕ) (δ : ℝ) (G : TransitiveGame.BundledGame) : Prop :=
  0 < G.vertexCard ∧
    G.alphabetCard = 2 ^ ell ∧
      G.quotientCard = 2 ^ (ell - 1) ∧
      BundledHasJDeltaColoring G 1 (1 - δ)

/-- The soundness promise of the target: `G` is a nonempty 2-to-2 game with alphabet size
`2 ^ ell` and quotient size `2 ^ (ell - 1)` that has no `(j, δ)` coloring. -/
def JDeltaNo (ell j : ℕ) (δ : ℝ) (G : TransitiveGame.BundledGame) : Prop :=
  0 < G.vertexCard ∧
    G.alphabetCard = 2 ^ ell ∧
      G.quotientCard = 2 ^ (ell - 1) ∧
      BundledHasNoJDeltaColoring G j δ

/-! ## The source-to-game map -/

/-- The KMS map with copy count `r = max k m₀`: a regular nonempty instance `I` is sent to the
global block game, with parameters `ell` and `k`, of `r` disjoint copies of `I`; every other
instance is sent to `trivialBundledGame`.

The threshold `m₀` is chosen by the numerical part of the proof before the map is formed. Keeping
it as an explicit argument lets the size and encoding statements refer to the map. -/
noncomputable def kmsMap_of_copyCount (m₀ ell k : ℕ) (hell : 1 ≤ ell) :
    BundledThreeLin → TransitiveGame.BundledGame :=
  let r : ℕ := max k m₀
  fun I =>
    if hI : RegularNonempty I then
      bundleGame
        (globalBlockGame (inst := disjointCopy r I.inst) (ell := ell) (k := k)
          (disjointCopy_isRegular hI.1).thin hell)
    else
      trivialBundledGame

/-! ## The size of the KMS game -/

/-- A bound on the number of vertices of `kmsMap_of_copyCount m₀ ell k` on a source with `n`
equations.

The `+ 1` covers the fallback game; on a regular source the second summand bounds the vertex set
of the block game on the copied instance. -/
def kmsGameSizeBound (m₀ ell k n : ℕ) : ℕ :=
  1 + (max k m₀ * (n + 1)) ^ k * Grassmann.grCard (2 * k) ell

/-- The vertex count of `kmsMap_of_copyCount m₀ ell k hell I` is at most
`kmsGameSizeBound m₀ ell k I.m`. -/
theorem kmsMap_vertexCard_le_sizeBound
    {m₀ ell k : ℕ} (hell : 1 ≤ ell) (I : BundledThreeLin) :
    (kmsMap_of_copyCount m₀ ell k hell I).vertexCard ≤
      kmsGameSizeBound m₀ ell k I.m := by
  by_cases hI : RegularNonempty I
  · have hcopy :=
      globalBlockVertex_card_le_pow
        (inst := disjointCopy (max k m₀) I.inst) (ell := ell) (k := k)
    have hmul : max k m₀ * I.m ≤ max k m₀ * (I.m + 1) := by
      exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    have hpow :
        (max k m₀ * I.m) ^ k ≤ (max k m₀ * (I.m + 1)) ^ k := by
      exact Nat.pow_le_pow_left hmul k
    have hprod :
        (max k m₀ * I.m) ^ k * Grassmann.grCard (2 * k) ell ≤
          (max k m₀ * (I.m + 1)) ^ k * Grassmann.grCard (2 * k) ell := by
      exact Nat.mul_le_mul_right _ hpow
    have hcopy' :
        (kmsMap_of_copyCount m₀ ell k hell I).vertexCard ≤
          (max k m₀ * I.m) ^ k * Grassmann.grCard (2 * k) ell := by
      simpa [kmsMap_of_copyCount, hI, Fintype.card_fin] using hcopy
    dsimp [kmsGameSizeBound]
    calc
      (kmsMap_of_copyCount m₀ ell k hell I).vertexCard ≤
          (max k m₀ * I.m) ^ k * Grassmann.grCard (2 * k) ell := hcopy'
      _ ≤ (max k m₀ * (I.m + 1)) ^ k * Grassmann.grCard (2 * k) ell := hprod
      _ ≤ 1 + (max k m₀ * (I.m + 1)) ^ k * Grassmann.grCard (2 * k) ell := by
        omega
  · have htriv :
        (kmsMap_of_copyCount m₀ ell k hell I).vertexCard = 1 := by
      have hI' : ¬ (I.inst.IsRegular ∧ 0 < I.m) := by
        simpa [RegularNonempty] using hI
      have hmap :
          kmsMap_of_copyCount m₀ ell k hell I = trivialBundledGame := by
        unfold kmsMap_of_copyCount
        split
        · next h => exact (hI' h).elim
        · next h => rfl
      rw [hmap]
      rfl
    rw [htriv]
    dsimp [kmsGameSizeBound]
    omega

/-- For fixed parameters, `kmsGameSizeBound` grows polynomially in the source equation count. -/
theorem kmsGameSizeBound_polyInN (m₀ ell k : ℕ) :
    PCP.SlidingScale.PolyInN (fun n => (kmsGameSizeBound m₀ ell k n : ℝ)) := by
  let A : ℕ := max k m₀
  let B : ℕ := Grassmann.grCard (2 * k) ell
  refine ⟨(2 + 2 ^ k * A ^ k * B : ℕ), (k : ℝ), ?_, ?_, ?_⟩
  · exact_mod_cast (show 0 < 2 + 2 ^ k * A ^ k * B by omega)
  · exact_mod_cast (Nat.zero_le k)
  · intro n hn
    have hn1 : n + 1 ≤ 2 * n := by omega
    have hpow : (n + 1) ^ k ≤ (2 * n) ^ k := by
      exact Nat.pow_le_pow_left hn1 k
    have hprod :
        (A * (n + 1)) ^ k * B ≤ 2 ^ k * A ^ k * B * n ^ k := by
      calc
        (A * (n + 1)) ^ k * B =
            A ^ k * (n + 1) ^ k * B := by rw [Nat.mul_pow]
        _ ≤ A ^ k * (2 * n) ^ k * B :=
          Nat.mul_le_mul_right B (Nat.mul_le_mul_left (A ^ k) hpow)
        _ = 2 ^ k * A ^ k * B * n ^ k := by
          rw [Nat.mul_pow]
          ac_rfl
    have hnPow : 1 ≤ n ^ k := by
      exact one_le_pow_of_one_le' (by omega) k
    have hnat :
        1 + (A * (n + 1)) ^ k * B ≤
          (2 + 2 ^ k * A ^ k * B) * n ^ k := by
      calc
        1 + (A * (n + 1)) ^ k * B ≤ 1 + 2 ^ k * A ^ k * B * n ^ k :=
          Nat.add_le_add_left hprod 1
        _ ≤ 2 * n ^ k + 2 ^ k * A ^ k * B * n ^ k := by omega
        _ = (2 + 2 ^ k * A ^ k * B) * n ^ k := by ring
    have hcast : (kmsGameSizeBound m₀ ell k n : ℝ) ≤
        ((2 + 2 ^ k * A ^ k * B : ℕ) : ℝ) * (n : ℝ) ^ (k : ℝ) := by
      exact_mod_cast hnat
    simpa [kmsGameSizeBound, A, B, Real.rpow_natCast] using hcast

/-! ## The reduction at fixed parameters -/

open Boolean Grassmann Games.Rao
open Classical in
/-- The KMS reduction at fixed parameters, as a `SizedGapReduction` from `Gap3LinYes ε` and
`Gap3LinNo s` to `JDeltaYes ell δ` and `JDeltaNo ell j δ`, with output vertex count bounded by
`kmsGameSizeBound m₀ ell k`.

The numerical and Grassmann hypotheses are those of
`exists_kms_shared_disjointCopy_game_of_parameters`; `hm₀` says that every copy count `m ≥ m₀`
is large enough for the soundness analysis. The size bound counts vertices of the output game, as
in the size estimate of Section 4 of the paper; it makes no running-time claim. -/
noncomputable def sizedGapReduction_of_kms_parameters
    {ε s β : ℝ} {j ell k q : ℕ} {δ : ℝ} {C : ℝ} {α : ℕ → ℝ}
    (hs1 : s < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hβpos : 0 < β)
    (hj : 1 ≤ j) (hδ : 0 < δ) (hk : 1 ≤ k)
    (hC0 : 0 < C) (hC1 : C < 1)
    (hα : ∀ ell', 0 < α ell' ∧ α ell' ≤ 1)
    (hell : 1 ≤ ell) (hellk : ell ≤ k)
    (hscaleHalf :
      Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ 1 / 2)
    (hPow : (2 : ℝ) ^ k / 2 ^ (3 * k) ≤ α ell / 24)
    (hNum :
      (1 ≤ ell ∧ q < ell ∧
          (j : ℝ) * (1 / 2 ^ (ell - q)) ≤ C ^ 2 / 32) ∧
        ((2 : ℝ) ^ ell * β ≤ 1 / 8 ∧
          (2 : ℝ) ^ (k + ell + 1) / 2 ^ (3 * k) +
              2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) *
                2 ^ (ell + 5)) ≤ C / 2 ∧
          α ell / 2 ≤
            (((α ell - (2 : ℝ) ^ (k + q) / 2 ^ (3 * k) -
                  2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
                  (2 : ℝ) ^ q / 2 ^ k) +
                ((1 - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4)) -
                  2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
                  (2 : ℝ) ^ q / 2 ^ k) - 1) +
              (((1 - (2 : ℝ) ^ (k + q) / 2 ^ (3 * k)) -
                  2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
                  (2 : ℝ) ^ q / 2 ^ k) - 1))))
    (nMain : ℕ) (hNMain : nMain ≤ 2 * k)
    (hMainAtGeneric :
      ∀ n ≥ nMain, ∀ (V : Type)
        [AddCommGroup V] [Module F2 V] [Finite V] [Fintype V]
        [Module.Finite F2 V],
        Module.finrank F2 V = n →
        ∀ (S : Finset (GrVertex ell V)) (F : ListAssignment ell V),
          IsGrassmannListAssignment ell j (δ / 2) S F →
          α ell ≤ Probability.avg (fun Q : GrVertex q V =>
            if ∃ g : V →ₗ[F2] F2,
              C ≤ conditionalListAgreement F Q g then (1 : ℝ) else 0))
    (hBlockExp :
      Real.exp (-(raoTheorem4RealAlpha * ((1 - s) / 6) ^ 2 / 2) *
          ((k / outerBlockLen β q : ℕ) : ℝ)) <
        kmsPointsLowerEndpointHalf δ α C j ell / 4)
    (m₀ : ℕ)
    (hm₀ : ∀ m : ℕ, m₀ ≤ m →
      (482 : ℝ) * (k : ℝ) ≤ (1 - s) * (m : ℝ) ∧
        kmsLegitimacyLoss k m < kmsPointsLowerEndpointHalf δ α C j ell / 8)
    (hε : 0 ≤ ε) (hεloss : ε * 227 * k ≤ δ) :
    PCP.SlidingScale.SizedGapReduction
      (fun I : BundledThreeLin => I.m)
      (fun G : TransitiveGame.BundledGame => G.vertexCard)
      (Gap3LinYes ε)
      (Gap3LinNo s)
      (fun G => JDeltaYes ell δ G)
      (fun G => JDeltaNo ell j δ G)
      (kmsGameSizeBound m₀ ell k) := by
  let r : ℕ := max k m₀
  let shared : ∀ (I : BundledThreeLin), RegularNonempty I →
      0 < r ∧ k ≤ r ∧
        (disjointCopy r I.inst).IsRegular ∧
        (legitTuples (disjointCopy r I.inst) k).Nonempty ∧
        (∀ ε' : ℝ, ∀ x : Space (Fin I.n),
          0 ≤ ε' → ε' * 227 * k ≤ δ →
          1 - ε' ≤ I.inst.satFrac x →
          JDeltaColoring
            (globalBlockGame (disjointCopy_isRegular I.regular).thin hell)
            (satisfyingGlobalBlockSupport
              (inst := disjointCopy r I.inst) ell k (copyAssignment x))
            (globalBlockFixedList
              (satisfyingBlockColors
                (inst := disjointCopy r I.inst) (ell := ell) (k := k)
                (copyAssignment x)))
            1 (1 - δ)) ∧
        ((∀ y : Space (Fin r × Fin I.n),
            (disjointCopy r I.inst).satFrac y ≤ s) →
          ¬ ∃ (Assigned : Finset
                (GlobalBlockVertex (disjointCopy r I.inst) ell k))
              (F : ∀ U : Finset (Fin r × Fin I.m),
                ∀ v : BlockVertex (disjointCopy r I.inst) ell k U,
                  Finset (BlockColor (disjointCopy r I.inst) ell k U v)),
            JDeltaColoring
              (globalBlockGame (disjointCopy_isRegular I.regular).thin hell)
              Assigned (globalBlockFixedList F) j δ) := by
    intro I hI
    have hE : Nonempty (Fin I.m) := Fin.pos_iff_nonempty.mp hI.2
    obtain ⟨r', hrpos, hrk, hrEq, hcopyreg, hcopylegit, hColor, hNoColor⟩ :=
      exists_kms_shared_disjointCopy_game_of_parameters
      (inst := I.inst) (s := s) (β := β) (j := j) (ell := ell) (k := k)
      (δ := δ) (q := q) (C := C) (α := α)
      hs1 hβ0 hβ1 hβpos hE hI.1 hj hδ hk hC0 hC1 hα hell hellk
      hscaleHalf hPow hNum nMain hNMain hMainAtGeneric hBlockExp m₀ hm₀
    have hrEq' : r' = r := by simpa [r] using hrEq
    subst r'
    exact ⟨hrpos, hrk, hcopyreg, hcopylegit, hColor, hNoColor⟩
  refine
    { reduce := kmsMap_of_copyCount m₀ ell k hell
      size_le := ?_
      completeness := ?_
      soundness := ?_ }
  · intro I
    exact kmsMap_vertexCard_le_sizeBound hell I
  · intro I hYes
    rcases hYes with ⟨hI, x, hx⟩
    obtain ⟨-, -, -, hlegit, hColor, -⟩ := shared I hI
    have hColor' := hColor ε x hε hεloss hx
    let e := Fintype.equivFin
      (GlobalBlockVertex (disjointCopy r I.inst) ell k)
    let G :=
      globalBlockGame (inst := disjointCopy r I.inst) (ell := ell) (k := k)
        (disjointCopy_isRegular hI.1).thin hell
    let Xb : Finset (Fin (bundleGame G).vertexCard) := by
      simpa [bundleGame] using
        (pushSupport e
          (satisfyingGlobalBlockSupport
            (inst := disjointCopy r I.inst) ell k (copyAssignment x)))
    let Ab : Fin (bundleGame G).vertexCard →
        Finset (Fin (bundleGame G).alphabetCard) := by
      simpa [bundleGame] using
        (pushLists e
          (globalBlockFixedList
            (satisfyingBlockColors
              (inst := disjointCopy r I.inst) (ell := ell) (k := k)
              (copyAssignment x))))
    have hBundleColor :
        BundledJDeltaColoring
          (bundleGame G) Xb Ab
          1 (1 - δ) := by
      simpa [BundledJDeltaColoring, Xb, Ab, G, e, bundleGame] using
        (jDeltaColoring_push e G
          (satisfyingGlobalBlockSupport
            (inst := disjointCopy r I.inst) ell k (copyAssignment x))
          (globalBlockFixedList
            (satisfyingBlockColors
              (inst := disjointCopy r I.inst) (ell := ell) (k := k)
              (copyAssignment x))) hColor')
    have hlegitCard :
        0 < (legitTuples (disjointCopy r I.inst) k).card := by
      exact Finset.card_pos.mpr hlegit
    have hgrCard : 0 < Grassmann.grCard (2 * k) ell := by
      exact Grassmann.grCard_pos (by omega)
    have hvertex :
        0 < Fintype.card (GlobalBlockVertex (disjointCopy r I.inst) ell k) := by
      rw [globalBlockVertex_card_eq]
      exact Nat.mul_pos hlegitCard hgrCard
    have hf : kmsMap_of_copyCount m₀ ell k hell I =
        bundleGame
          (globalBlockGame (inst := disjointCopy r I.inst) (ell := ell) (k := k)
            (disjointCopy_isRegular hI.1).thin hell) := by
      simp [kmsMap_of_copyCount, hI, r]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hf]
      change 0 < Fintype.card (GlobalBlockVertex (disjointCopy r I.inst) ell k)
      exact hvertex
    · rw [hf]
    · rw [hf]
    · rw [hf]
      exact ⟨Xb, Ab, by simpa [G] using hBundleColor⟩
  · intro I hNo
    rcases hNo with ⟨hI, hsat⟩
    have hE : Nonempty (Fin I.m) := Fin.pos_iff_nonempty.mp hI.2
    obtain ⟨hr, -, -, hlegit, -, hNoColor⟩ := shared I hI
    have hcopysat : ∀ y : Space (Fin r × Fin I.n),
        (disjointCopy r I.inst).satFrac y ≤ s := by
      intro y
      exact disjointCopy_satFrac_le hr (by exact_mod_cast
        (Fintype.card_pos_iff.mpr hE)) hsat y
    have hlegitCard :
        0 < (legitTuples (disjointCopy r I.inst) k).card := by
      exact Finset.card_pos.mpr hlegit
    have hgrCard : 0 < Grassmann.grCard (2 * k) ell := by
      exact Grassmann.grCard_pos (by omega)
    have hvertex :
        0 < Fintype.card (GlobalBlockVertex (disjointCopy r I.inst) ell k) := by
      rw [globalBlockVertex_card_eq]
      exact Nat.mul_pos hlegitCard hgrCard
    have hf : kmsMap_of_copyCount m₀ ell k hell I =
        bundleGame
          (globalBlockGame (inst := disjointCopy r I.inst) (ell := ell) (k := k)
            (disjointCopy_isRegular hI.1).thin hell) := by
      simp [kmsMap_of_copyCount, hI, r]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hf]
      change 0 < Fintype.card (GlobalBlockVertex (disjointCopy r I.inst) ell k)
      exact hvertex
    · rw [hf]
    · rw [hf]
    · rw [hf]
      intro hcolor
      rcases hcolor with ⟨X, A, hcolor⟩
      have horiginal :=
        (jDeltaColoring_bundle_iff
          (globalBlockGame (inst := disjointCopy r I.inst) (ell := ell) (k := k)
            (disjointCopy_isRegular hI.1).thin hell) X A).mp hcolor
      let e := Fintype.equivFin
        (GlobalBlockVertex (disjointCopy r I.inst) ell k)
      let A' := pullLists e A
      let F : ∀ U : Finset (Fin r × Fin I.m),
          ∀ v : BlockVertex (disjointCopy r I.inst) ell k U,
            Finset (BlockColor (disjointCopy r I.inst) ell k U v) := fun U v =>
        if hU : U ∈ legitTuples (disjointCopy r I.inst) k then
          let x' : GlobalBlockVertex (disjointCopy r I.inst) ell k :=
            ⟨⟨U, hU⟩, v⟩
          (A' x').map (globalBlockColorEquivFin x').symm.toEmbedding
        else
          ∅
      have hF : globalBlockFixedList F = A' := by
        funext x'
        rcases x' with ⟨U, v⟩
        have hU := mem_legitTuples.mp U.property
        ext a
        simp [globalBlockFixedList, F, A', hU]
        constructor
        · rintro ⟨b, hb, hmem, hba⟩
          rw [← hba]
          exact hmem
        · intro ha
          let c := (globalBlockColorEquivFin (⟨U, v⟩ :
            GlobalBlockVertex (disjointCopy r I.inst) ell k)).symm a
          refine ⟨c.1, c.2, ?_, ?_⟩
          · simpa [c] using ha
          · exact (globalBlockColorEquivFin (⟨U, v⟩ :
              GlobalBlockVertex (disjointCopy r I.inst) ell k)).apply_symm_apply a
      apply hNoColor hcopysat
      refine ⟨pullSupport e X, F, ?_⟩
      rw [hF]
      exact horiginal

open Boolean Grassmann Games.Rao
open Classical in
/-- The KMS reduction at fixed parameters as a `GapReduces` statement: this is
`sizedGapReduction_of_kms_parameters` with the size bound forgotten and the copy-count threshold
`m₀` supplied by `exists_kms_source_cardinality_threshold`. -/
theorem gapReduces_of_kms_parameters
    {ε s β : ℝ} {j ell k q : ℕ} {δ : ℝ} {C : ℝ} {α : ℕ → ℝ}
    (hs1 : s < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hβpos : 0 < β)
    (hj : 1 ≤ j) (hδ : 0 < δ) (hk : 1 ≤ k)
    (hC0 : 0 < C) (hC1 : C < 1)
    (hα : ∀ ell', 0 < α ell' ∧ α ell' ≤ 1)
    (hell : 1 ≤ ell) (hellk : ell ≤ k)
    (hscaleHalf :
      Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ 1 / 2)
    (hPow : (2 : ℝ) ^ k / 2 ^ (3 * k) ≤ α ell / 24)
    (hNum :
      (1 ≤ ell ∧ q < ell ∧
          (j : ℝ) * (1 / 2 ^ (ell - q)) ≤ C ^ 2 / 32) ∧
        ((2 : ℝ) ^ ell * β ≤ 1 / 8 ∧
          (2 : ℝ) ^ (k + ell + 1) / 2 ^ (3 * k) +
              2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) *
                2 ^ (ell + 5)) ≤ C / 2 ∧
          α ell / 2 ≤
            (((α ell - (2 : ℝ) ^ (k + q) / 2 ^ (3 * k) -
                  2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
                  (2 : ℝ) ^ q / 2 ^ k) +
                ((1 - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4)) -
                  2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
                  (2 : ℝ) ^ q / 2 ^ k) - 1) +
              (((1 - (2 : ℝ) ^ (k + q) / 2 ^ (3 * k)) -
                  2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
                  (2 : ℝ) ^ q / 2 ^ k) - 1))))
    (nMain : ℕ) (hNMain : nMain ≤ 2 * k)
    (hMainAtGeneric :
      ∀ n ≥ nMain, ∀ (V : Type)
        [AddCommGroup V] [Module F2 V] [Finite V] [Fintype V]
        [Module.Finite F2 V],
        Module.finrank F2 V = n →
        ∀ (S : Finset (GrVertex ell V)) (F : ListAssignment ell V),
          IsGrassmannListAssignment ell j (δ / 2) S F →
          α ell ≤ Probability.avg (fun Q : GrVertex q V =>
            if ∃ g : V →ₗ[F2] F2,
              C ≤ conditionalListAgreement F Q g then (1 : ℝ) else 0))
    (hBlockExp :
      Real.exp (-(raoTheorem4RealAlpha * ((1 - s) / 6) ^ 2 / 2) *
          ((k / outerBlockLen β q : ℕ) : ℝ)) <
        kmsPointsLowerEndpointHalf δ α C j ell / 4)
    (hε : 0 ≤ ε) (hεloss : ε * 227 * k ≤ δ) :
    GapReduces
      (Gap3LinYes ε)
      (Gap3LinNo s)
      (fun G => JDeltaYes ell δ G)
      (fun G => JDeltaNo ell j δ G) := by
  let p₀ : ℝ := kmsPointsLowerEndpointHalf δ α C j ell
  have hp₀ : 0 < p₀ := by
    dsimp [p₀, kmsPointsLowerEndpointHalf]
    have hαell : 0 < α ell := (hα ell).1
    have hjpos : 0 < j := by omega
    have hjreal : 0 < (j : ℝ) := by exact_mod_cast hjpos
    positivity
  obtain ⟨m₀, hm₀⟩ :=
    exists_kms_source_cardinality_threshold hs1 hp₀ k
  have hm₀' : ∀ m : ℕ, m₀ ≤ m →
      (482 : ℝ) * (k : ℝ) ≤ (1 - s) * (m : ℝ) ∧
        kmsLegitimacyLoss k m < kmsPointsLowerEndpointHalf δ α C j ell / 8 := by
    simpa [p₀] using hm₀
  exact
    (sizedGapReduction_of_kms_parameters
      hs1 hβ0 hβ1 hβpos hj hδ hk hC0 hC1 hα hell hellk
      hscaleHalf hPow hNum nMain hNMain hMainAtGeneric hBlockExp
      m₀ hm₀' hε hεloss).toGapReduces

open Games.Rao
open Classical in
/-- Assuming `GrassmannMain2`, for `s < 1`, `j ≥ 1`, `δ > 0` and every `ellMin` there are
`ε > 0` and `ell ≥ ellMin` such that regular `Gap3Lin(1 - ε, s)` reduces to the `(j, δ)` gap
problem on 2-to-2 games with alphabet size `2 ^ ell`. All parameters are chosen before the source
instance. -/
theorem exists_kms_gap_reduction_of_GrassmannMain2
    (hMain2 : GrassmannMain2.{0}) {s : ℝ} {j : ℕ} {δ : ℝ}
    (hs1 : s < 1) (hj : 1 ≤ j) (hδ : 0 < δ) (ellMin : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ ell : ℕ, ellMin ≤ ell ∧
      GapReduces
        (Gap3LinYes ε)
        (Gap3LinNo s)
        (fun G => JDeltaYes ell δ G)
        (fun G => JDeltaNo ell j δ G) := by
  have hδhalf : 0 < δ / 2 := by linarith
  obtain ⟨q, C, hC0, hC1, α, hα, ellMain, hMainN⟩ :=
    exists_commonGrassmann_parameters
      (hMain2 := hMain2) (j := j) (δ := δ / 2) hj hδhalf
  obtain ⟨ellNum, hellNum⟩ :=
    exists_kms_list_decoding_regime hC0 j q
  let ell : ℕ := max ellMin (max ellMain ellNum)
  have hEllMain : ellMain ≤ ell := by
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hEllNum : ellNum ≤ ell := by
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hEllMin : ellMin ≤ ell := by
    exact le_max_left _ _
  obtain ⟨hell, hqell, hden⟩ := hellNum ell hEllNum
  obtain ⟨nMain, hMainAtGeneric⟩ := hMainN ell hEllMain
  have hαell : 0 < α ell := (hα ell).1
  obtain ⟨θRaw, hθRaw, kNum, hNum⟩ :=
    exists_kms_soundness_numeric_regime
      (α := α ell) (C := C) hαell hC0 hC1 q ell
  let θ : ℝ := min θRaw (1 / 2)
  have hθ : 0 < θ := by
    dsimp [θ]
    exact lt_min hθRaw (by norm_num)
  obtain ⟨kPow, hkPow⟩ :=
    exists_pow_div_le 0 (ε := α ell / 24) (by positivity)
  let p₀ : ℝ := kmsPointsLowerEndpointHalf δ α C j ell
  have hp₀ : 0 < p₀ := by
    dsimp [p₀, kmsPointsLowerEndpointHalf]
    have hjpos : 0 < j := by omega
    have hjreal : 0 < (j : ℝ) := by exact_mod_cast hjpos
    positivity
  let ε₀ : ℝ := (1 - s) / 6
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    linarith
  obtain ⟨T, hT, kBeta, hkBeta, hJoint⟩ :=
    exists_kms_joint_beta_regime hp₀ hε₀ hθ q ell
  let k : ℕ := max nMain (max kNum (max kPow kBeta))
  have hkMain : nMain ≤ k := by
    dsimp [k]
    exact le_max_left _ _
  have hkNum : kNum ≤ k := by
    dsimp [k]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hkPowBound : kPow ≤ k := by
    dsimp [k]
    exact le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))
  have hkBeta' : kBeta ≤ k := by
    dsimp [k]
    exact le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨hβpos, hβ1, -, hscale, hellk, -, -, hBlockExp⟩ :=
    hJoint k hkBeta'
  have hβ0 : 0 ≤ T / (k : ℝ) := hβpos.le
  have hscaleRaw :
      Real.sqrt (T / (k : ℝ)) * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ θRaw := by
    exact hscale.trans (min_le_left _ _)
  have hscaleHalf :
      Real.sqrt (T / (k : ℝ)) * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ 1 / 2 := by
    exact hscale.trans (min_le_right _ _)
  have hPow : (2 : ℝ) ^ k / 2 ^ (3 * k) ≤ α ell / 24 := by
    have hpow := hkPow k hkPowBound
    have hdenpow : (2 : ℝ) ^ k ≤ 2 ^ (2 * k) := by
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      (2 : ℝ) ^ k / 2 ^ (3 * k) = 1 / 2 ^ (2 * k) := by
        rw [show 3 * k = k + 2 * k by omega, pow_add]
        field_simp
      _ ≤ 1 / 2 ^ k := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        simpa using hdenpow
      _ = (2 : ℝ) ^ 0 / 2 ^ k := by norm_num
      _ ≤ α ell / 24 := hpow
  have hNum' := And.intro (show 1 ≤ ell ∧ q < ell ∧
      (j : ℝ) * (1 / 2 ^ (ell - q)) ≤ C ^ 2 / 32 from
      ⟨hell, hqell, hden⟩)
    (hNum k hkNum (T / (k : ℝ)) hβ0 hβ1 hscaleRaw)
  have hk : 1 ≤ k := by omega
  have hNMain : nMain ≤ 2 * k := by omega
  have hBlockExp' :
      Real.exp (-(raoTheorem4RealAlpha * ((1 - s) / 6) ^ 2 / 2) *
          ((k / outerBlockLen (T / (k : ℝ)) q : ℕ) : ℝ)) <
        kmsPointsLowerEndpointHalf δ α C j ell / 4 := by
    simpa [ε₀, p₀, kmsPointsLowerEndpointHalf] using hBlockExp
  let ε : ℝ := δ / ((227 : ℝ) * (k : ℝ))
  have hkpos : 0 < (k : ℝ) := by
    exact_mod_cast (show 0 < k by omega)
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  have hεloss : ε * 227 * k ≤ δ := by
    have heq : ε * (227 : ℝ) * (k : ℝ) = δ := by
      dsimp [ε]
      field_simp [ne_of_gt hkpos]
    simpa using heq.le
  refine ⟨ε, hε, ell, hEllMin, ?_⟩
  exact gapReduces_of_kms_parameters
    (ε := ε) (s := s) (β := T / (k : ℝ)) (j := j) (ell := ell) (k := k)
    (q := q) (δ := δ) (C := C) (α := α)
    hs1 hβ0 hβ1 hβpos hj hδ hk hC0 hC1 hα hell hellk
    hscaleHalf hPow hNum' nMain hNMain hMainAtGeneric hBlockExp' hε.le hεloss

/-- Theorem 1.8 of the paper (the main reduction), in the paper's quantifier order: assuming
`GrassmannMain2` and `s < 1`, for every `j ≥ 1` and `δ > 0` there are `ε > 0` and `ell ≥ ellMin`
such that regular `Gap3Lin(1 - ε, s)` reduces to the `(j, δ)` gap problem on 2-to-2 games.

`GapReduces` asks only for a reduction map; polynomial-time computability is not part of it (see
`UniqueGames.DKKMS.Statements`). The polynomial-time form is
`kmsTwoToTwoHardnessPoly_of_regularGap3LinPoly`. -/
theorem kms_main_reduction_of_GrassmannMain2
    (hMain2 : GrassmannMain2.{0}) {s : ℝ}
    (hs1 : s < 1) (ellMin : ℕ) :
    ∀ j : ℕ, 1 ≤ j → ∀ δ : ℝ, 0 < δ →
      ∃ ε : ℝ, 0 < ε ∧ ∃ ell : ℕ, ellMin ≤ ell ∧
        GapReduces
          (Gap3LinYes ε)
          (Gap3LinNo s)
          (fun G => JDeltaYes ell δ G)
          (fun G => JDeltaNo ell j δ G) := by
  intro j hj δ hδ
  exact exists_kms_gap_reduction_of_GrassmannMain2 hMain2 hs1 hj hδ ellMin

/-- 2-to-2 hardness from regular `Gap3Lin` hardness: composing `RegularGap3LinHardness` with
`kms_main_reduction_of_GrassmannMain2` gives, for every `j ≥ 1` and `δ > 0`, some `ell ≥ ellMin`
and a reduction from `srcYes`/`srcNo` to the `(j, δ)` gap problem on 2-to-2 games. -/
theorem kms_main_hardness_of_regularGap3Lin
    {S : Type*} {srcYes srcNo : S → Prop} {s : ℝ}
    (h3 : RegularGap3LinHardness srcYes srcNo s)
    (hMain2 : GrassmannMain2.{0}) (ellMin : ℕ) :
    ∀ j : ℕ, 1 ≤ j → ∀ δ : ℝ, 0 < δ →
      ∃ ell : ℕ, ellMin ≤ ell ∧
        GapReduces
          srcYes srcNo
          (fun G => JDeltaYes ell δ G)
          (fun G => JDeltaNo ell j δ G) := by
  intro j hj δ hδ
  obtain ⟨ε, hε, ell, hell, hkms⟩ :=
    kms_main_reduction_of_GrassmannMain2 hMain2 h3.2.1 ellMin j hj δ hδ
  exact ⟨ell, hell, (h3.2.2 ε hε).trans hkms⟩

end Reduction
end UniqueGames.KMS
