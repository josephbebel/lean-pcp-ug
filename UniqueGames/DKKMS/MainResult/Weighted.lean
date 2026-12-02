import UniqueGames.DKKMS.MainResult.Packaging
import UniqueGames.DKKMS.Completeness.TupleDegree
import UniqueGames.DKKMS.MainResult.Fallback

/-!
# The DKKMS main theorem, weighted form

This file proves the main theorem of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), "Towards a proof of
the 2-to-1 Games Conjecture?" (Section 1.2: `2`-to-`1` hardness with imperfect completeness), for
weighted games: `weightedMainResult` and `weightedMainResult_holds`.  `foldedGame_soundness`
supplies the NO half, `foldedGame_completeness_of_degBound` the YES half, and
`UniqueGames.DKKMS.MainResult.Packaging` moves both onto a `WeightedBundledGame`.

## Degenerate instances

`foldedGame` needs `(legitTuples inst k).Nonempty` (a tuple of `k` pairwise variable-disjoint
equations must exist), and for `k > |E|` there is none; the soundness lemma also needs the
source instance to be large relative to `k`.  `GapReduces` asks for a total function on instances,
so these degenerate instances cannot simply be excluded from the conclusion.

`weightedMainResultOn` proves the reduction on the instances satisfying `NonDegenerate k`.  The
final theorem `weightedMainResult` is total: since `ε₀ < 1 - s`, no instance satisfies both source
promises, so on a degenerate instance the map tests the YES promise and outputs one of the explicit
`2`-to-`1` games of `UniqueGames.DKKMS.MainResult.Fallback`, the perfect projection game or the
cyclic game of value exactly `1/m`.

A single fixed output cannot serve both promises: it would have to satisfy both `Yes (1-δ)` and
`No δ`, which is impossible for `δ < 1/2`.  A low-value fallback must be a genuine gap
instance: `IsDTo1 2` gives every `B`-label exactly two accepted `A`-labels, so a one-edge game
always has value `1`.  Padding the instance with `k` fresh equations does not
work either: fresh equations raise the NO value to `(s|E| + k)/(|E| + k)`, and contradictory pairs
of fresh equations lower the YES value to `((1-ε)|E| + k)/(|E| + 2k)`; both are off by
`Θ(k/(|E|+k))`, which is small only when `|E| ≫ k`, where a legitimate `k`-tuple already exists.
-/

noncomputable section

namespace UniqueGames.DKKMS

open ConstantRegime Grassmann.Pseudorandom

open scoped BigOperators

/-- A game with one vertex on each side, one edge and one label on each side, accepting
everything.  It is the default output of maps on inputs outside their domain (for example the
conversion in `UniqueGames.DKKMS.Applications.CorrUG`); nothing is claimed about it. -/
def trivialWeightedBundledGame : WeightedBundledGame where
  nA := 1
  nB := 1
  sA := 1
  sB := 1
  nE := 1
  game :=
    { edges := Finset.univ
      weight := fun _ => 1
      left := fun _ => 0
      right := fun _ => 0
      accepts := fun _ _ _ => True
      weight_nonneg := fun _ _ => zero_le_one
      weight_total := by simp }

/-- The instances the core reduction applies to: those admitting a legitimate `k`-tuple, and with
`k³ ≤ I.n`.

The second clause is hypothesis H3 of `UniqueGames/DKKMS/ERRATA.md` E2, required by
`Soundness.lem_s` and `foldedGame_soundness`: DKKMS assume the source instance is large relative
to `k`, the illegitimate fraction being `O(k²/|X|)`, and `I.n` is `|X|`, the number of variables.
Like the first clause it only restricts the domain of `weightedMainResultOn`; the final
`weightedMainResult` is total, with the excluded instances sent to the fallback games of
`UniqueGames.DKKMS.MainResult.Fallback`.

The condition is the cube `k ^ 3 ≤ I.n`, not the square: `lem_s` bounds the illegitimate mass
through `outer_soundness_bundled`, which concludes `4·(exp(-cβk/exp q) + 241k(k-1)/(2·I.m))`, so
H3 has to make the second term vanish; the square only makes it `O(1)`, the cube makes it
`241/(2k)`. -/
def NonDegenerate (k : ℕ) (I : BundledThreeLin) : Prop :=
  (ThreeLin.legitTuples I.inst k).Nonempty ∧ k ^ 3 ≤ I.n

/-- **The main theorem, weighted, on nondegenerate instances**, at `Gap3Lin` soundness `s`: for
every `δ > 0` there are `0 < ε₀ < 1 - s`, `m > 0` with `1/m ≤ δ`, and `k`, such that `Gap3Lin`
(YES: `Gap3LinYes ε₀`, NO: `Gap3LinNo s`, both restricted to `NonDegenerate k`) reduces to
weighted `2`-to-`1` games with left alphabet size `2m`, which are `δ`-almost perfect of value at
least `1 - δ` on YES instances and of value at most `δ` on NO instances. -/
def WeightedMainResultOnAt (s : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 - s ∧ ∃ m k : ℕ,
    0 < m ∧ (m : ℝ)⁻¹ ≤ δ ∧
    GapReduces (fun I => Gap3LinYes ε₀ I ∧ NonDegenerate k I)
      (fun I => Gap3LinNo s I ∧ NonDegenerate k I)
      (fun G : WeightedBundledGame =>
        G.sA = 2 * m ∧ G.IsDTo1 2 ∧ G.AlmostPerfect δ ∧ G.Yes (1 - δ))
      (fun G : WeightedBundledGame => G.sA = 2 * m ∧ G.IsDTo1 2 ∧ G.No δ)

/-! ## The reduction -/

open Classical in
/-- **The main theorem, weighted, on nondegenerate instances.**  Soundness comes from the soundness
lemma (through `ThreeLin.foldedGame_soundness`) and completeness from the tuple-degree estimate
`exists_tupleDeg_bound`.

`ℓ` is taken at least `1` so that the constraints are `2`-to-`1` (`foldedGame_isDTo1` needs it),
and `k` large enough for three separate reasons: past the soundness lemma's threshold, past `ℓ+2`
so that `goodMass` is positive, and far enough that the discarded mass `2^{ℓ+2}/2^k` is at most
`δ/2`.  Soundness is therefore applied at `δ/2`, leaving the other half for the discarded mass. -/
theorem weightedMainResultOn (s : ℝ) (hs1 : s < 1) : WeightedMainResultOnAt s := by
  classical
  intro δ hδ
  obtain ⟨t, ht⟩ : ∃ t : ℕ, 1 / δ < (2 : ℝ) ^ t :=
    pow_unbounded_of_one_lt _ (by norm_num)
  obtain ⟨ℓ₀, hl⟩ := ThreeLin.foldedGame_soundness s hs1 (δ / 2) (by linarith)
  obtain ⟨k₀, hk⟩ := hl (max (max ℓ₀ 1) (t + 1))
    (le_trans (le_max_left _ _) (le_max_left _ _))
  -- `k` must clear the soundness lemma's threshold, exceed `ℓ+2`, and make the discarded mass small
  obtain ⟨n, hn⟩ : ∃ n : ℕ,
      (2 : ℝ) ^ (max (max ℓ₀ 1) (t + 1) + 2) * 2 / δ < 2 ^ n :=
    pow_unbounded_of_one_lt _ (by norm_num)
  obtain ⟨β, hβ, hmain⟩ := hk (max (max k₀ (max (max ℓ₀ 1) (t + 1) + 3)) n)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨C, hCpos, hdeg⟩ := exists_tupleDeg_bound
    (max (max k₀ (max (max ℓ₀ 1) (t + 1) + 3)) n)
  set ell := max (max ℓ₀ 1) (t + 1) with hell_def
  set k := max (max k₀ (ell + 3)) n with hk_def
  have hell1 : 1 ≤ ell :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) le_rfl)
  have hlk : ell + 2 < k := by
    have : ell + 3 ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
    omega
  have hell_le : ell ≤ k := by omega
  have hkpos : 0 < (k : ℝ) := by
    have : 0 < k := by omega
    exact_mod_cast this
  -- the discarded mass is at most `δ/2`
  have htail : (2 : ℝ) ^ (ell + 2) / 2 ^ k ≤ δ / 2 := by
    have hnk : (2 : ℝ) ^ n ≤ 2 ^ k :=
      pow_le_pow_right₀ (by norm_num) (le_trans (le_max_right _ _) le_rfl)
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    rw [div_le_iff₀ h2k]
    have : (2 : ℝ) ^ (ell + 2) * 2 / δ < 2 ^ k := lt_of_lt_of_le hn hnk
    rw [div_lt_iff₀ hδ] at this
    linarith
  have hmpos : 0 < 1 - (2 : ℝ) ^ (ell + 2) / 2 ^ k := by
    have : (2 : ℝ) ^ (ell + 2) / 2 ^ k < 1 := by
      rw [div_lt_one (by positivity)]
      exact pow_lt_pow_right₀ (by norm_num) hlk
    linarith
  set m := 2 ^ (ell - 1) with hm_def
  have hmnat : 0 < m := by simp [m]
  have htell : t ≤ ell - 1 := by omega
  have htm : (2 : ℝ) ^ t ≤ m := by
    rw [hm_def, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) htell
  have hmδ : (m : ℝ)⁻¹ ≤ δ := by
    have h1m : 1 / δ < (m : ℝ) := ht.trans_le htm
    have hmreal : (0 : ℝ) < m := by exact_mod_cast hmnat
    rw [inv_le_iff_one_le_mul₀' hmreal]
    rw [div_lt_iff₀ hδ] at h1m
    linarith
  have hsA : 2 ^ ell = 2 * m := by
    calc
      2 ^ ell = 2 ^ (ell - 1 + 1) := by rw [Nat.sub_add_cancel hell1]
      _ = 2 ^ (ell - 1) * 2 := by rw [pow_succ]
      _ = 2 * m := by rw [hm_def, mul_comm]
  let εraw := δ * (1 - (2 : ℝ) ^ (ell + 2) / 2 ^ k) / (C * k)
  let ε₀ := min εraw ((1 - s) / 2)
  have hεraw : 0 < εraw := by
    dsimp [εraw]
    positivity
  have hεgap : 0 < (1 - s) / 2 := by linarith
  have hε₀ : 0 < ε₀ := lt_min hεraw hεgap
  have hε₀raw : ε₀ ≤ εraw := min_le_left _ _
  have hε₀gap : ε₀ < 1 - s := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨ε₀, hε₀, hε₀gap, m, k, hmnat, hmδ, ?_⟩
  refine ⟨fun I => if h : NonDegenerate k I then
      ThreeLin.foldedBundled I.regular.thin hβ.1.le hβ.2 h.1 hell_le hlk
    else trivialWeightedBundledGame, ?_, ?_⟩
  · -- YES
    rintro I ⟨⟨α, hsat⟩, hnd⟩
    simp only []
    rw [dite_eq_left hnd]
    have hgood : 1 - (2 : ℝ) ^ (ell + 2) / 2 ^ k
        ≤ ThreeLin.goodMass I.inst β ell k :=
      ThreeLin.one_sub_le_goodMass hβ.1.le hβ.2 hnd.1 hell_le
    have hgpos : 0 < ThreeLin.goodMass I.inst β ell k := by linarith
    have hdegI : ∀ e : Fin I.m, (ThreeLin.tupleDeg I.inst k e : ℝ)
        * (Fintype.card (Fin I.m) : ℝ)
        ≤ C * k * ((ThreeLin.legitTuples I.inst k).card : ℝ) := by
      intro e
      rw [Fintype.card_fin]
      exact hdeg I e
    have hparam : ε₀ * C * k / ThreeLin.goodMass I.inst β ell k ≤ δ := by
      rw [div_le_iff₀ hgpos]
      calc
        ε₀ * C * k ≤ εraw * C * k := by
          gcongr
        _ = δ * (1 - (2 : ℝ) ^ (ell + 2) / 2 ^ k) := by
          dsimp [εraw]
          field_simp
        _ ≤ δ * ThreeLin.goodMass I.inst β ell k := by nlinarith
    have hlossδ : (∑ e ∈ ThreeLin.unsatEqs I.inst α, (ThreeLin.tupleDeg I.inst k e : ℝ))
        / (((ThreeLin.legitTuples I.inst k).card : ℝ) * ThreeLin.goodMass I.inst β ell k)
        ≤ δ := by
      exact (ThreeLin.completeness_loss_le (β := β) hnd.1 hsat (by positivity)
        hCpos.le hgpos hdegI).trans hparam
    refine ⟨hsA, ThreeLin.foldedBundled_isDTo1 _ _ _ _ _ _ hell1, ?_, ?_⟩
    · -- the `AlmostPerfect` clause
      exact ThreeLin.foldedBundled_almostPerfect I.regular.thin hβ.1.le hβ.2 hnd.1 hell_le hlk α
        (le_trans (ThreeLin.sum_weight_classUnassignable_le I.regular.thin hβ.1.le hβ.2
          hnd.1 hell_le hlk α) hlossδ)
    · -- and the value clause
      refine ThreeLin.foldedBundled_yes _ _ _ _ _ _ (t := 1 - δ)
        (c := ThreeLin.completenessAssignment I.regular.thin hβ.1.le hβ.2 hnd.1 hell_le hlk α) ?_
      refine le_trans ?_ (ThreeLin.foldedGame_completeness_of_degBound I.regular.thin hβ.1.le
        hβ.2 hnd.1 hell_le hlk hsat (by positivity) hCpos.le hdegI)
      linarith
  · -- NO
    rintro I ⟨hno, hnd⟩
    simp only []
    rw [dite_eq_left hnd]
    refine ⟨hsA, ThreeLin.foldedBundled_isDTo1 _ _ _ _ _ _ hell1, ?_⟩
    refine ThreeLin.foldedBundled_no _ _ _ _ _ _ fun c => ?_
    have := hmain I hno hnd.1 hnd.2 hell_le hlk c
    linarith

open Classical in
/-- **The main theorem, weighted, on all finite source instances** (`WeightedMainResultStatementAt
s` for every `s < 1`).

On a `NonDegenerate k` instance the map is that of `weightedMainResultOn`.  Otherwise the map
tests the YES promise: a YES input is sent to the perfect projection game, and every other input
to the low-value cyclic game.  The source promises are disjoint because `ε₀ < 1-s`, so a degenerate
NO input is sent to the low-value game. -/
theorem weightedMainResult (s : ℝ) (hs1 : s < 1) : WeightedMainResultStatementAt s := by
  intro δ hδ
  obtain ⟨ε₀, hε₀, hεgap, m, k, hm, hmδ, f, hfy, hfn⟩ :=
    weightedMainResultOn s hs1 δ hδ
  let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
  refine ⟨ε₀, hε₀, 2 * m, ?_⟩
  refine ⟨fun I => if hnd : NonDegenerate k I then f I
    else if hy : Gap3LinYes ε₀ I then perfectProjectionBundledGame m
    else cyclicProjectionBundledGame m, ?_, ?_⟩
  · intro I hy
    by_cases hnd : NonDegenerate k I
    · simp only [hnd, ↓reduceDIte]
      exact hfy I ⟨hy, hnd⟩
    · simp only [hnd, hy, ↓reduceDIte]
      refine ⟨rfl, perfectProjectionBundledGame_isDTo1 m,
        perfectProjectionBundledGame_almostPerfect m hδ.le, ?_⟩
      obtain ⟨c, hc⟩ := perfectProjectionBundledGame_yes m
      exact ⟨c, by linarith⟩
  · intro I hno
    by_cases hnd : NonDegenerate k I
    · simp only [hnd, ↓reduceDIte]
      exact hfn I ⟨hno, hnd⟩
    · have hnotYes : ¬ Gap3LinYes ε₀ I := by
        rintro ⟨x, hx⟩
        have hnx := hno x
        linarith
      simp only [hnd, hnotYes, ↓reduceDIte]
      refine ⟨rfl, cyclicProjectionBundledGame_isDTo1 m, ?_⟩
      intro c
      exact (cyclicProjectionBundledGame_no m c).trans hmδ

/-- `WeightedMainResultOnAt` with the `Gap3Lin` soundness constant existentially quantified, as in
`MainResultStatement`.  The clause `1/2 ≤ s` is kept from there: below `1/2` the NO promise is
unsatisfiable, since a uniformly random assignment satisfies each `F₂`-equation with probability
`1/2`. -/
def WeightedMainResultOn : Prop :=
  ∃ s : ℝ, 1 / 2 ≤ s ∧ s < 1 ∧ WeightedMainResultOnAt s

/-- **The main theorem holds**, weighted, on nondegenerate instances.

The reduction is proved for every `s < 1`, so the existential is witnessed at `s = 1/2`, the
smallest value for which the NO promise is satisfiable. -/
theorem weightedMainResultOn_holds : WeightedMainResultOn :=
  ⟨1 / 2, le_refl _, by norm_num, weightedMainResultOn _ (by norm_num)⟩

/-- **The main theorem of DKKMS, weighted form** (`WeightedMainResultStatement`), on all source
instances; witnessed at `s = 1/2`. -/
theorem weightedMainResult_holds : WeightedMainResultStatement :=
  ⟨1 / 2, le_refl _, by norm_num, weightedMainResult _ (by norm_num)⟩

end UniqueGames.DKKMS
