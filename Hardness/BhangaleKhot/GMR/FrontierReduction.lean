import Hardness.BhangaleKhot.GMR.Promise
import Hardness.BhangaleKhot.GMR.FrontierWriter
import Hardness.BhangaleKhot.GMR.Theorem14
import Hardness.BhangaleKhot.Poly.FrontierSplit

namespace Hardness.BhangaleKhot.Poly.Apps.MAS

open UniqueGames.DKKMS Cslib.Complexity BhangaleKhot.MaxAcyclic

/-- A separated gap for the value of a weighted Max Acyclic Subgraph instance. -/
def masGap (a b : ℝ) (hgap : b < a) : PromiseProblem WeightedTupleInstance where
  yes := {T | MASYes a T}
  no := {T | MASNo b T}
  disjoint := Set.disjoint_left.mpr fun _ hY hN => by
    obtain ⟨_, hy⟩ := hY
    obtain ⟨_, hn⟩ := hN
    exact (not_le_of_gt hgap) (hy.trans hn)

/-- Bhangale–Khot Theorem 1.4 as a Frontier polynomial-time reduction. -/
theorem mas_hardness_frontier (s : ℝ) (hs1 : s < 1) (ε' : ℝ) (hε' : 0 < ε')
    (hgap : 1 / 2 + ε' < 3 / 4 - ε') :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ source : PromiseProblem BundledThreeLin,
      source.yes = {I | Gap3LinYes ε₀ I} ∧ source.no = {I | Gap3LinNo s I} ∧
      PromiseProblem.PolyTimeReducible bundledThreeLinEncoding.embedding weightedTupleEncoding.embedding
        source (masGap (3 / 4 - ε') (1 / 2 + ε') hgap) := by
  have hGad : GMRGadgetExistsQ := GMR.gmrGadgetExistsQ
  have hSnd : GMRSoundness := GMR.gmrSoundness
  -- a rational `e ∈ (0, min ε' 1)`
  obtain ⟨eq, heq0, heq1⟩ := exists_rat_btwn (lt_min hε' one_pos)
  have heq0' : (0 : ℚ) < eq := by exact_mod_cast heq0
  set e : ℝ := (eq : ℝ) with he
  have he0 : 0 < e := heq0
  have he1 : e ≤ 1 := (le_of_lt heq1).trans (min_le_right _ _)
  have heε : e ≤ ε' := (le_of_lt heq1).trans (min_le_left _ _)
  -- the noise `ε = e/8` (rational) and the gadget accuracy `η = e/8`
  have hq0 : (0 : ℚ) ≤ eq / 8 := by positivity
  have hq1 : eq / 8 ≤ 1 := by
    have h' : (eq : ℝ) ≤ 1 := he1
    have : eq ≤ 1 := by exact_mod_cast h'
    linarith
  have hεv : ((eq / 8 : ℚ) : ℝ) = e / 8 := by push_cast; rfl
  have hεpos : 0 < ((epsI hq0 hq1 : Set.Icc (0 : ℝ) 1) : ℝ) := by
    show 0 < ((eq / 8 : ℚ) : ℝ); rw [hεv]; positivity
  obtain ⟨t₀, ht₀⟩ := hSnd (epsI hq0 hq1) hεpos (e / 8) (by positivity) (e / 2) (by positivity)
  obtain ⟨m₀, hm₀⟩ := hGad (e / 8) (by positivity) (max t₀ 1) (by omega)
  set m := max m₀ ⌈4 / e⌉₊ with hm
  obtain ⟨g⟩ := hm₀ m (le_max_left _ _)
  obtain ⟨δ₀, hδ₀, hsnd⟩ := ht₀ (max t₀ 1) (le_max_left _ _) m g.toReal
  have hm4 : 4 / e ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right m₀ ⌈4 / e⌉₊)
  have hβ0 := beta_ge he0 hm4
  have hβ1 : 1 / 2 - 1 / (2 * (m : ℝ)) ≤ 1 / 2 := by
    have : 0 ≤ 1 / (2 * (m : ℝ)) := by positivity
    linarith
  have hα := alpha_ge e
  have hαβ : 1 / 2 - 1 / (2 * (m : ℝ)) ≤ (1 - 2 * ((eq / 8 : ℚ) : ℝ)) * (1 - e / 8) := by
    rw [hεv]; linarith
  -- the precision factor `P ≥ 16/e`, so `2/P ≤ e/8`
  set P := ⌈16 / e⌉₊ with hPdef
  have hP16 : 16 / e ≤ (P : ℝ) := Nat.le_ceil _
  have hPpos' : (0 : ℝ) < P := lt_of_lt_of_le (by positivity) hP16
  have hP : 0 < P := by exact_mod_cast hPpos'
  have h2P : 2 / (P : ℝ) ≤ e / 8 := by
    rw [div_le_iff₀ hPpos']
    have : 16 ≤ (P : ℝ) * e := by rwa [div_le_iff₀ he0] at hP16
    nlinarith
  -- the main theorem at `δ = min δ₀ (e/8)`
  set δ := min δ₀ (e / 8) with hδ
  have hδpos : 0 < δ := lt_min hδ₀ (by positivity)
  have hδsep : δ < 1 / 4 := by linarith [min_le_right δ₀ (e / 8)]
  obtain ⟨ε₀, hε₀, L, -, source, hY, hN, hmain⟩ :=
    mainTheoremPolyK_frontier s hs1 δ hδpos hδsep
  have hsnd' : ∀ (A B Ed : Type) (L : ℕ) (G : UGInstance A B Ed L),
      (∀ c, G.val c ≤ δ) → (masGraph G g.toReal (epsI hq0 hq1)).masValue ≤ 1 / 2 + e / 8 + e / 2 :=
    fun A B Ed L G hG => hsnd A B Ed L G fun c => (hG c).trans (min_le_left _ _)
  refine ⟨ε₀, hε₀, source, hY, hN, hmain.trans ?_⟩
  refine ⟨masMult g (eq / 8) P L, coreMult_computableInPolyTime (consts g (eq / 8) P L), ?_, ?_⟩
  · intro Q hQ
    obtain ⟨hk, hT⟩ := masMult_yes g hq0 hq1 hP (by linarith) hαβ hQ
    refine ⟨hk, le_trans ?_ hT⟩
    have hs0 : 1 / 2 - e / 8 ≤ 1 / 2 - δ := by
      have := min_le_right δ₀ (e / 8)
      linarith
    have hfin := final_arith he0 he1 hs0 hα hβ0 hβ1
    rw [hεv]
    linarith
  · intro Q hQ
    obtain ⟨hk, hT⟩ := masMult_no g hq0 hq1 hP hsnd' hQ
    exact ⟨hk, by linarith⟩

end Hardness.BhangaleKhot.Poly.Apps.MAS
