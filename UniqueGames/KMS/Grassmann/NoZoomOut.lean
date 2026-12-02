import UniqueGames.DKKMS.AgreementTest.Hypothesis
import UniqueGames.DKKMS.AgreementTest.RandomTable
import UniqueGames.DKKMS.ListDecoding.FlagSampling
import UniqueGames.KMS.Outer.Points

/-!
# A zoom-out-free hypothesis implying `GrassmannMain2`

This file states `MainHypothesisNoZoomOut`, a single-valued-table statement with no zoom-out, and
proves `grassmannMain2_of_noZoomOut`: it implies `UniqueGames.KMS.OuterPoints.GrassmannMain2`, the
Grassmann hypothesis (the first hypothesis of Section 2.3) of Khot–Minzer–Safra (KMS), *On
Independent Sets, 2-to-2 Games and Grassmann Graphs*.

`MainHypothesisNoZoomOut` is false: `not_mainHypothesis_noZoomOut`, in
`UniqueGames.KMS.Grassmann.NoZoomOutRefutation`, refutes it with the coordinate hyperplane
counterexample in growing ambient dimension. The implication
therefore says nothing about `GrassmannMain2`, and no unconditional `GrassmannMain2` theorem is
stated here. The intermediate results hold for any hypothesis of this shape:

* `exists_selector_agr_ge` (Step 1): a `(j, δ)`-list assignment has a single-valued table that
  picks a list entry on the support and has agreement rate at least `δ²/j²`;
* `exists_offSupport_filler` (Step 2): a table off the support that matches every global linear
  function on at most an `ε` fraction of every zoom window;
* `exists_many_good_zoomIns_noZoomOut_univ` (Step 4): `MainHypothesisNoZoomOut`, stated for
  `V : Type`, transported to `V : Type u`;
* `grassmannMain2_of_noZoomOut` (Step 5): the implication.
-/

noncomputable section

namespace UniqueGames.KMS

namespace NoZoomOut

open ConstantRegime Grassmann.Pseudorandom DKKMS
open scoped BigOperators
open Boolean Grassmann

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V]
variable {ell j q : ℕ} {δ : ℝ}

/-! ## Averaging lemmas

Facts about `Probability.avg` and `Probability.avgOn` used in Step 1: the two averages commute
with each other, a uniform average satisfies Cauchy–Schwarz, and `{0,1}` indicators are monotone
in their conditions.
-/

/-- Two uniform averages commute. -/
theorem avg_avg_comm {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    Probability.avg (fun a => Probability.avg (fun b => f a b))
      = Probability.avg (fun b => Probability.avg (fun a => f a b)) := by
  classical
  unfold Probability.avg
  rw [← Finset.sum_div, ← Finset.sum_div, div_div, div_div, Finset.sum_comm, mul_comm]

/-- A uniform average over a type commutes with a uniform average over a finite set. -/
theorem avg_avgOn_comm {α β : Type*} [Fintype α] [DecidableEq β] (s : Finset β)
    (f : α → β → ℝ) :
    Probability.avg (fun a => Probability.avgOn s (fun b => f a b))
      = Probability.avgOn s (fun b => Probability.avg (fun a => f a b)) := by
  classical
  by_cases hs : s.card = 0
  · have hs' : s = ∅ := Finset.card_eq_zero.mp hs
    unfold Probability.avg Probability.avgOn
    simp [hs']
  · unfold Probability.avg Probability.avgOn
    simp only [dite_eq_right hs]
    rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm]
    ring

/-- **Cauchy–Schwarz for a uniform average.** -/
theorem sq_avg_le_avg_sq {α : Type*} [Fintype α] (f : α → ℝ) :
    Probability.avg f ^ 2 ≤ Probability.avg (fun a => f a ^ 2) := by
  classical
  unfold Probability.avg
  rcases Nat.eq_zero_or_pos (Fintype.card α) with hc | hc
  · have hempty : (Finset.univ : Finset α) = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_univ]; exact hc
    simp [hc, hempty]
  · have hcR : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hc
    rw [div_pow, div_le_div_iff₀ (by positivity) hcR]
    have hcs : (∑ a : α, f a) ^ 2 ≤ (Finset.univ.card : ℝ) * ∑ a : α, f a ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [Finset.card_univ] at hcs
    nlinarith [hcs, hcR, sq_nonneg (∑ a : α, f a)]

/-- Comparing two `{0,1}` indicators: the implication of the conditions suffices.  Stated with
both `Decidable` instances open so that it applies to indicators built by `classical`. -/
theorem ite_le_ite_of_imp {a b : Prop} {da : Decidable a} {db : Decidable b} (hab : a → b) :
    (@ite ℝ a da 1 0) ≤ (@ite ℝ b db 1 0) := by
  by_cases ha : a
  · rw [ite_eq_left ha, ite_eq_left (hab ha)]
  · rw [ite_eq_right ha]
    split <;> norm_num

/-! ## Step 1: a single-valued table from a list assignment

The paper's list assignment carries `j` candidate labels on each member of a `δ`-dense support
`S`, with an edge-consistency clause on adjacent pairs inside `S`.  A uniformly random *selector*
— one entry chosen at each member of `S`, independently — turns it into a single-valued table
whose Grassmann agreement rate is at least `δ²/j²` in expectation.
-/

/-- A choice of one list entry at every member of the support.

An `abbrev`, so that `Fintype` and friends are found by unfolding to the underlying finite
product — which is also what makes `UniqueGames.DKKMS.card_prescribedOn_mul` applicable to it. -/
abbrev Selector (ell : ℕ) (F : ListAssignment ell V) (S : Finset (GrVertex ell V)) : Type u :=
  ∀ L : {L : GrVertex ell V // L ∈ S}, {f : LocalFun (L.1 : Submodule F2 V) // f ∈ F L.1}

/-- The support is nonempty at every member, so selectors exist. -/
theorem nonempty_selector {F : ListAssignment ell V} {S : Finset (GrVertex ell V)}
    (hj : 1 ≤ j) (hcard : ∀ K ∈ S, (F K).card = j) : Nonempty (Selector ell F S) := by
  have h : ∀ L : {L : GrVertex ell V // L ∈ S},
      Nonempty {f : LocalFun (L.1 : Submodule F2 V) // f ∈ F L.1} := by
    intro L
    have hpos : 0 < (F L.1).card := by rw [hcard L.1 L.2]; omega
    obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
    exact ⟨f, hf⟩
  exact ⟨fun L => (h L).some⟩

/-- Two distinct `ell`-spaces above a common `(ell-1)`-space meet exactly in it. -/
theorem coe_eq_inf_of_le [Finite V] [Module.Finite F2 V] (hell : 1 ≤ ell)
    {Lp : GrVertex (ell - 1) V} {L₁ L₂ : GrVertex ell V}
    (hz₁ : (Lp : Submodule F2 V) ≤ (L₁ : Submodule F2 V))
    (hz₂ : (Lp : Submodule F2 V) ≤ (L₂ : Submodule F2 V)) (hne : L₁ ≠ L₂) :
    (Lp : Submodule F2 V) = (L₁ : Submodule F2 V) ⊓ (L₂ : Submodule F2 V) := by
  have hle : (Lp : Submodule F2 V) ≤ (L₁ : Submodule F2 V) ⊓ (L₂ : Submodule F2 V) :=
    le_inf hz₁ hz₂
  have hmono : Module.finrank F2
      ((L₁ : Submodule F2 V) ⊓ (L₂ : Submodule F2 V) : Submodule F2 V)
        ≤ Module.finrank F2 (L₁ : Submodule F2 V) :=
    Submodule.finrank_mono inf_le_left
  have hne' : Module.finrank F2
      ((L₁ : Submodule F2 V) ⊓ (L₂ : Submodule F2 V) : Submodule F2 V)
        ≠ Module.finrank F2 (L₁ : Submodule F2 V) := by
    intro heq
    have h1 : (L₁ : Submodule F2 V) ⊓ (L₂ : Submodule F2 V) = (L₁ : Submodule F2 V) :=
      Submodule.eq_of_le_of_finrank_le inf_le_left (le_of_eq heq.symm)
    have h12 : (L₁ : Submodule F2 V) ≤ (L₂ : Submodule F2 V) := h1 ▸ inf_le_right
    exact hne (GrVertex.ext
      (Submodule.eq_of_le_of_finrank_le h12 (le_of_eq (L₂.2.trans L₁.2.symm))))
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  rw [Lp.2]
  rw [L₁.2] at hmono hne'
  omega

/-- Two list entries agreeing on the intersection restrict equally to any subspace of it. -/
theorem resLE_eq_of_agreesOnInf {K L P : Submodule F2 V} (hP : P = K ⊓ L)
    {f : LocalFun K} {g : LocalFun L} (h : OuterPoints.agreesOnInf f g)
    (hK : P ≤ K) (hL : P ≤ L) : resLE hK f = resLE hL g := by
  ext x
  have hx : (x : V) ∈ K ⊓ L := hP ▸ x.2
  simpa using h ⟨(x : V), hx⟩

open Grassmann Boolean
open Classical in
/-- The single-valued table a selector determines: the chosen entry on the support, and the
supplied filler table off it. -/
def selectorAssignment (F : ListAssignment ell V) (S : Finset (GrVertex ell V))
    (D : Assignment ell V) (σ : Selector ell F S) : Assignment ell V :=
  fun L => if h : L ∈ S then (σ ⟨L, h⟩ : LocalFun (L : Submodule F2 V)) else D L

theorem selectorAssignment_mem (F : ListAssignment ell V) (S : Finset (GrVertex ell V))
    (D : Assignment ell V) (σ : Selector ell F S) {L : GrVertex ell V} (hL : L ∈ S) :
    selectorAssignment F S D σ L ∈ F L := by
  classical
  simp only [selectorAssignment, dite_eq_left hL]
  exact (σ ⟨L, hL⟩).2

theorem selectorAssignment_not_mem (F : ListAssignment ell V) (S : Finset (GrVertex ell V))
    (D : Assignment ell V) (σ : Selector ell F S) {L : GrVertex ell V} (hL : L ∉ S) :
    selectorAssignment F S D σ L = D L := by
  classical
  simp only [selectorAssignment, dite_eq_right hL]

theorem selectorAssignment_eq (F : ListAssignment ell V) (S : Finset (GrVertex ell V))
    (D : Assignment ell V) (σ : Selector ell F S) {L : GrVertex ell V} (hL : L ∈ S) :
    selectorAssignment F S D σ L = (σ ⟨L, hL⟩).1 := by
  classical
  simp only [selectorAssignment, dite_eq_left hL]

/-- **A uniform selector realizes an edge with probability at least `1/j²`.**

For two members of the support above a common `(ell-1)`-space, the edge-consistency clause of
`IsGrassmannListAssignment` supplies one consistent pair of list entries, and a uniform selector
picks that pair on both spaces with probability `1/j²`.  The diagonal `L₁ = L₂` is even better:
the indicator is identically `1`. -/
theorem inv_sq_le_avg_agreeOn [Finite V] [Module.Finite F2 V]
    (hj : 1 ≤ j) (hell : 1 ≤ ell)
    {S : Finset (GrVertex ell V)} {F : ListAssignment ell V} (D : Assignment ell V)
    (hcard : ∀ K ∈ S, (F K).card = j)
    (hedge : ∀ K ∈ S, ∀ L ∈ S, OuterPoints.traceAdjacent K L →
      ∃ f ∈ F K, ∃ g ∈ F L, OuterPoints.agreesOnInf f g)
    {Lp : GrVertex (ell - 1) V} {L₁ L₂ : GrVertex ell V}
    (h₁ : L₁ ∈ S) (h₂ : L₂ ∈ S)
    (hz₁ : (Lp : Submodule F2 V) ≤ (L₁ : Submodule F2 V))
    (hz₂ : (Lp : Submodule F2 V) ≤ (L₂ : Submodule F2 V)) :
    1 / (j : ℝ) ^ 2 ≤
      Probability.avg (fun σ : Selector ell F S =>
        agreeOn (selectorAssignment F S D σ) (Lp : Submodule F2 V) L₁ L₂) := by
  classical
  have hnes : Nonempty (Selector ell F S) := nonempty_selector hj hcard
  have hjR : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hNpos : 0 < Fintype.card (Selector ell F S) := Fintype.card_pos
  have hNR : (0 : ℝ) < (Fintype.card (Selector ell F S) : ℝ) := by exact_mod_cast hNpos
  -- a set of selectors on which the test certainly accepts, of density at least `1/j²`
  have hgood : ∃ T : Finset (Selector ell F S),
      (Fintype.card (Selector ell F S) : ℝ) ≤ (T.card : ℝ) * (j : ℝ) ^ 2 ∧
      ∀ σ ∈ T, agreeOn (selectorAssignment F S D σ) (Lp : Submodule F2 V) L₁ L₂ = 1 := by
    by_cases hLL : L₁ = L₂
    · refine ⟨Finset.univ, ?_, ?_⟩
      · rw [Finset.card_univ]
        have hjsq : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left hjsq hNR.le
        linarith
      · intro σ _
        subst hLL
        rw [agreeOn_eq_one_iff _ hz₁ hz₂]
    · have hinf := coe_eq_inf_of_le hell hz₁ hz₂ hLL
      have htr : OuterPoints.traceAdjacent L₁ L₂ := by
        show Module.finrank F2
          ((L₁ : Submodule F2 V) ⊓ (L₂ : Submodule F2 V) : Submodule F2 V) + 1 = ell
        rw [← hinf, Lp.2]
        omega
      obtain ⟨f, hf, g, hg, hfg⟩ := hedge L₁ h₁ L₂ h₂ htr
      obtain ⟨t₀⟩ := hnes
      have hii : (⟨L₁, h₁⟩ : {L : GrVertex ell V // L ∈ S}) ≠ ⟨L₂, h₂⟩ :=
        fun hcon => hLL (congrArg Subtype.val hcon)
      set t : Selector ell F S :=
        Function.update (Function.update t₀ ⟨L₁, h₁⟩ ⟨f, hf⟩) ⟨L₂, h₂⟩ ⟨g, hg⟩ with ht
      have ht₂ : t ⟨L₂, h₂⟩ = ⟨g, hg⟩ := by rw [ht]; exact Function.update_self _ _ _
      have ht₁ : t ⟨L₁, h₁⟩ = ⟨f, hf⟩ := by
        rw [ht, Function.update_of_ne hii, Function.update_self]
      set K : Finset {L : GrVertex ell V // L ∈ S} := {⟨L₁, h₁⟩, ⟨L₂, h₂⟩} with hK
      have hKcard : K.card = 2 := by
        rw [hK, Finset.card_insert_of_notMem (by simpa using hii), Finset.card_singleton]
      have hjc : ∀ i : {L : GrVertex ell V // L ∈ S},
          Fintype.card {f' : LocalFun (i.1 : Submodule F2 V) // f' ∈ F i.1} = j := by
        intro i
        rw [Fintype.card_coe]
        exact hcard i.1 i.2
      have hpre := DKKMS.card_prescribedOn_mul j hjc t K
      rw [hKcard] at hpre
      refine ⟨DKKMS.prescribedOn t K, ?_, ?_⟩
      · have : ((DKKMS.prescribedOn t K).card * j ^ 2 : ℕ) =
            Fintype.card (Selector ell F S) := hpre
        have hcast : ((DKKMS.prescribedOn t K).card : ℝ) * (j : ℝ) ^ 2
            = (Fintype.card (Selector ell F S) : ℝ) := by exact_mod_cast this
        exact le_of_eq hcast.symm
      · intro σ hσ
        have hmem : ∀ i ∈ K, σ i = t i := by
          have := Finset.mem_filter.mp hσ
          exact this.2
        have hσ₁ : σ ⟨L₁, h₁⟩ = ⟨f, hf⟩ := by
          rw [hmem ⟨L₁, h₁⟩ (by rw [hK]; exact Finset.mem_insert_self _ _), ht₁]
        have hσ₂ : σ ⟨L₂, h₂⟩ = ⟨g, hg⟩ := by
          rw [hmem ⟨L₂, h₂⟩
              (by rw [hK]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), ht₂]
        rw [agreeOn_eq_one_iff _ hz₁ hz₂]
        have e₁ : selectorAssignment F S D σ L₁ = f :=
          (selectorAssignment_eq F S D σ h₁).trans (congrArg Subtype.val hσ₁)
        have e₂ : selectorAssignment F S D σ L₂ = g :=
          (selectorAssignment_eq F S D σ h₂).trans (congrArg Subtype.val hσ₂)
        rw [e₁, e₂]
        exact resLE_eq_of_agreesOnInf hinf hfg hz₁ hz₂
  obtain ⟨T, hTcard, hTone⟩ := hgood
  have hsum : (T.card : ℝ) ≤
      ∑ σ : Selector ell F S,
        agreeOn (selectorAssignment F S D σ) (Lp : Submodule F2 V) L₁ L₂ := by
    calc (T.card : ℝ) = ∑ _σ ∈ T, (1 : ℝ) := by simp
      _ = ∑ σ ∈ T, agreeOn (selectorAssignment F S D σ) (Lp : Submodule F2 V) L₁ L₂ :=
        Finset.sum_congr rfl fun σ hσ => (hTone σ hσ).symm
      _ ≤ ∑ σ : Selector ell F S,
            agreeOn (selectorAssignment F S D σ) (Lp : Submodule F2 V) L₁ L₂ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun σ _ _ => agreeOn_nonneg _ _ _ _
  unfold Probability.avg
  rw [le_div_iff₀ hNR]
  have hkey : 1 / (j : ℝ) ^ 2 * (Fintype.card (Selector ell F S) : ℝ) ≤ (T.card : ℝ) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- **The two-step flag identity for the support density.**

Averaging the local density of `S` inside `Zoom[L', ⊤]` over a uniform `(ell-1)`-space `L'`
returns the global density of `S`, because drawing `L'` and then `L ⊇ L'` draws `L` uniformly
(`UniqueGames.DKKMS.avgOn_zoom_flag`). -/
theorem avg_support_density [Finite V] [Module.Finite F2 V] (hell : 1 ≤ ell)
    (hV : ell ≤ Module.finrank F2 V) (S : Finset (GrVertex ell V)) :
    Probability.avg (fun Lp : GrVertex (ell - 1) V =>
        Probability.avgOn (zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V))
          (fun L => if L ∈ S then (1 : ℝ) else 0))
      = (S.card : ℝ) / (Fintype.card (GrVertex ell V) : ℝ) := by
  classical
  have htop : ell ≤ Module.finrank F2 (⊤ : Submodule F2 V) := by rw [finrank_top]; exact hV
  have hflag := DKKMS.avgOn_zoom_flag (V := V) (b := ell - 1) (ell := ell)
    (W := (⊤ : Submodule F2 V)) (by omega) htop (fun L => if L ∈ S then (1 : ℝ) else 0)
  rw [DKKMS.Soundness.zoom_bot_top, DKKMS.Soundness.avgOn_univ] at hflag
  rw [hflag, DKKMS.Soundness.zoom_bot_top, DKKMS.Soundness.avgOn_univ]
  unfold Probability.avg
  congr 1
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp

/-- **Step 1: a list assignment has a selector with agreement `δ²/j²`.**

From a `(j,δ)`-list assignment `F` supported on `S`, together with any filler table `D` used off
`S`, there is a single-valued table `F'` that picks an entry of the list at every member of the
support, is the filler off it, and has Grassmann agreement rate at least `δ²/j²`.

The proof averages over uniformly random selectors, pushes that average all the way inside the
three averages defining `agr` (`avg_avg_comm`, `avg_avgOn_comm`), applies
`inv_sq_le_avg_agreeOn` pointwise, and closes with Cauchy–Schwarz (`sq_avg_le_avg_sq`) and the
flag identity (`avg_support_density`).  `UniqueGames.BKS.exists_le_of_avg_le` then extracts one good
selector. -/
theorem exists_selector_agr_ge [Finite V] [Module.Finite F2 V]
    (hj : 1 ≤ j) (hδ : 0 ≤ δ) (hell : 1 ≤ ell) (hV : ell ≤ Module.finrank F2 V)
    (S : Finset (GrVertex ell V)) (F : ListAssignment ell V) (D : Assignment ell V)
    (hF : OuterPoints.IsGrassmannListAssignment ell j δ S F) :
    ∃ F' : Assignment ell V,
      (∀ L ∈ S, F' L ∈ F L) ∧ (∀ L, L ∉ S → F' L = D L) ∧
        δ ^ 2 / (j : ℝ) ^ 2 ≤ agr F' := by
  classical
  obtain ⟨hdense, hcard, hedge⟩ := hF
  have hnes : Nonempty (Selector ell F S) := nonempty_selector hj hcard
  have hjR : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  -- the selector average of `agr`, with the selector average pushed all the way inside
  have hagrEq : ∀ σ : Selector ell F S,
      agr (selectorAssignment F S D σ)
        = Probability.avg (fun Lp : GrVertex (ell - 1) V =>
            Probability.avgOn (zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V)) (fun L₁ =>
              Probability.avgOn (zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V)) (fun L₂ =>
                agreeOn (selectorAssignment F S D σ) (Lp : Submodule F2 V) L₁ L₂))) :=
    fun _ => rfl
  have hswap2 : ∀ Lp : GrVertex (ell - 1) V,
      Probability.avg (fun σ : Selector ell F S =>
          Probability.avgOn (zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V)) (fun L₁ =>
            Probability.avgOn (zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V)) (fun L₂ =>
              agreeOn (selectorAssignment F S D σ) (Lp : Submodule F2 V) L₁ L₂)))
        = Probability.avgOn (zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V)) (fun L₁ =>
            Probability.avgOn (zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V)) (fun L₂ =>
              Probability.avg (fun σ : Selector ell F S =>
                agreeOn (selectorAssignment F S D σ) (Lp : Submodule F2 V) L₁ L₂))) := by
    intro Lp
    rw [avg_avgOn_comm]
    refine DKKMS.avgOn_congr _ fun L₁ _ => ?_
    rw [avg_avgOn_comm]
  have hswap :
      Probability.avg (fun σ : Selector ell F S => agr (selectorAssignment F S D σ))
        = Probability.avg (fun Lp : GrVertex (ell - 1) V =>
            Probability.avgOn (zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V)) (fun L₁ =>
              Probability.avgOn (zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V)) (fun L₂ =>
                Probability.avg (fun σ : Selector ell F S =>
                  agreeOn (selectorAssignment F S D σ) (Lp : Submodule F2 V) L₁ L₂)))) := by
    simp only [hagrEq]
    rw [avg_avg_comm]
    simp only [hswap2]
  -- nonnegativity of the innermost selector average
  have hnn : ∀ (Lp : GrVertex (ell - 1) V) (L₁ L₂ : GrVertex ell V),
      0 ≤ Probability.avg (fun σ : Selector ell F S =>
        agreeOn (selectorAssignment F S D σ) (Lp : Submodule F2 V) L₁ L₂) := by
    intro Lp L₁ L₂
    unfold Probability.avg
    exact div_nonneg (Finset.sum_nonneg fun σ _ => agreeOn_nonneg _ _ _ _) (by positivity)
  -- the pointwise bound
  have hpt : ∀ (Lp : GrVertex (ell - 1) V),
      ∀ L₁ ∈ zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V),
      ∀ L₂ ∈ zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V),
      1 / (j : ℝ) ^ 2 * ((if L₁ ∈ S then (1 : ℝ) else 0) * (if L₂ ∈ S then (1 : ℝ) else 0))
        ≤ Probability.avg (fun σ : Selector ell F S =>
            agreeOn (selectorAssignment F S D σ) (Lp : Submodule F2 V) L₁ L₂) := by
    intro Lp L₁ hL₁ L₂ hL₂
    by_cases h1 : L₁ ∈ S
    · by_cases h2 : L₂ ∈ S
      · rw [ite_eq_left h1, ite_eq_left h2, mul_one, mul_one]
        exact inv_sq_le_avg_agreeOn hj hell D hcard hedge h1 h2
          (mem_zoom.mp hL₁).1 (mem_zoom.mp hL₂).1
      · rw [ite_eq_right h2, mul_zero, mul_zero]
        exact hnn Lp L₁ L₂
    · rw [ite_eq_right h1, zero_mul, mul_zero]
      exact hnn Lp L₁ L₂
  -- the window bound
  have hEbound : ∀ Lp : GrVertex (ell - 1) V,
      1 / (j : ℝ) ^ 2 *
          Probability.avgOn (zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V))
            (fun L => if L ∈ S then (1 : ℝ) else 0) ^ 2
        ≤ Probability.avgOn (zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V)) (fun L₁ =>
            Probability.avgOn (zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V)) (fun L₂ =>
              Probability.avg (fun σ : Selector ell F S =>
                agreeOn (selectorAssignment F S D σ) (Lp : Submodule F2 V) L₁ L₂))) := by
    intro Lp
    have hinner : ∀ L₁ : GrVertex ell V,
        Probability.avgOn (zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V)) (fun L₂ =>
            1 / (j : ℝ) ^ 2 *
              ((if L₁ ∈ S then (1 : ℝ) else 0) * (if L₂ ∈ S then (1 : ℝ) else 0)))
          = 1 / (j : ℝ) ^ 2 * (if L₁ ∈ S then (1 : ℝ) else 0) *
              Probability.avgOn (zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V))
                (fun L => if L ∈ S then (1 : ℝ) else 0) := by
      intro L₁
      rw [show (fun L₂ : GrVertex ell V =>
            1 / (j : ℝ) ^ 2 *
              ((if L₁ ∈ S then (1 : ℝ) else 0) * (if L₂ ∈ S then (1 : ℝ) else 0)))
          = fun L₂ : GrVertex ell V =>
            1 / (j : ℝ) ^ 2 * (if L₁ ∈ S then (1 : ℝ) else 0) *
              (if L₂ ∈ S then (1 : ℝ) else 0) from funext fun L₂ => by ring]
      exact DKKMS.avgOn_const_mul _ _ _
    have houter :
        Probability.avgOn (zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V)) (fun L₁ =>
            Probability.avgOn (zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V)) (fun L₂ =>
              1 / (j : ℝ) ^ 2 *
                ((if L₁ ∈ S then (1 : ℝ) else 0) * (if L₂ ∈ S then (1 : ℝ) else 0))))
          = 1 / (j : ℝ) ^ 2 *
              Probability.avgOn (zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V))
                (fun L => if L ∈ S then (1 : ℝ) else 0) ^ 2 := by
      simp only [hinner]
      rw [show (fun L₁ : GrVertex ell V =>
            1 / (j : ℝ) ^ 2 * (if L₁ ∈ S then (1 : ℝ) else 0) *
              Probability.avgOn (zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V))
                (fun L => if L ∈ S then (1 : ℝ) else 0))
          = fun L₁ : GrVertex ell V =>
            (1 / (j : ℝ) ^ 2 *
              Probability.avgOn (zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V))
                (fun L => if L ∈ S then (1 : ℝ) else 0)) *
              (if L₁ ∈ S then (1 : ℝ) else 0) from funext fun L₁ => by ring]
      rw [DKKMS.avgOn_const_mul]
      ring
    rw [← houter]
    refine DKKMS.ThreeLin.avgOn_le_avgOn _ fun L₁ hL₁ => ?_
    exact DKKMS.ThreeLin.avgOn_le_avgOn _ fun L₂ hL₂ => hpt Lp L₁ hL₁ L₂ hL₂
  -- the global density is at least `δ`
  have : Nonempty (GrVertex ell V) := grVertex_nonempty hV
  have hcardpos : (0 : ℝ) < (Fintype.card (GrVertex ell V) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hdensity : δ ≤ Probability.avg (fun Lp : GrVertex (ell - 1) V =>
      Probability.avgOn (zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V))
        (fun L => if L ∈ S then (1 : ℝ) else 0)) := by
    rw [avg_support_density hell hV S, le_div_iff₀ hcardpos]
    exact hdense
  have hlower : δ ^ 2 / (j : ℝ) ^ 2
      ≤ Probability.avg (fun σ : Selector ell F S => agr (selectorAssignment F S D σ)) := by
    rw [hswap]
    calc δ ^ 2 / (j : ℝ) ^ 2 = 1 / (j : ℝ) ^ 2 * δ ^ 2 := by ring
      _ ≤ 1 / (j : ℝ) ^ 2 * Probability.avg (fun Lp : GrVertex (ell - 1) V =>
            Probability.avgOn (zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V))
              (fun L => if L ∈ S then (1 : ℝ) else 0)) ^ 2 := by
          have hsq : δ ^ 2 ≤ Probability.avg (fun Lp : GrVertex (ell - 1) V =>
              Probability.avgOn (zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V))
                (fun L => if L ∈ S then (1 : ℝ) else 0)) ^ 2 := by
            nlinarith
          have : (0 : ℝ) ≤ 1 / (j : ℝ) ^ 2 := by positivity
          nlinarith
      _ ≤ 1 / (j : ℝ) ^ 2 * Probability.avg (fun Lp : GrVertex (ell - 1) V =>
            Probability.avgOn (zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V))
              (fun L => if L ∈ S then (1 : ℝ) else 0) ^ 2) := by
          have := sq_avg_le_avg_sq (fun Lp : GrVertex (ell - 1) V =>
            Probability.avgOn (zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V))
              (fun L => if L ∈ S then (1 : ℝ) else 0))
          have hpos : (0 : ℝ) ≤ 1 / (j : ℝ) ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_left this hpos
      _ = Probability.avg (fun Lp : GrVertex (ell - 1) V =>
            1 / (j : ℝ) ^ 2 *
              Probability.avgOn (zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V))
                (fun L => if L ∈ S then (1 : ℝ) else 0) ^ 2) :=
          (Probability.avg_mul_left _ _).symm
      _ ≤ _ := Probability.avg_le_avg hEbound
  obtain ⟨σ, hσ⟩ := BKS.exists_le_of_avg_le hlower
  exact ⟨selectorAssignment F S D σ, fun L hL => selectorAssignment_mem F S D σ hL,
    fun L hL => selectorAssignment_not_mem F S D σ hL, hσ⟩

/-! ## Step 2: the off-support filler

Step 1 alone is not enough.  If the table off `S` were `g|_L` for the global `g` that the
hypothesis returns, the subtraction in Step 5 would need `C > 1 - δ`, which is not available.  The
filler must therefore be a table that *no* pair `(Q, g)` correlates with.  A uniformly random
table is one, by the union bound of `UniqueGames.DKKMS.exists_good_table_family` over the finitely
many pairs `(Q,g)`.
-/

/-! ### Elementary arithmetic for the union bound -/

/-- `2b ≤ 2^b`. -/
theorem two_mul_le_two_pow : ∀ b : ℕ, 2 * b ≤ 2 ^ b := by
  intro b
  induction b with
  | zero => simp
  | succ b ih =>
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · norm_num
      · have h2 : (2 : ℕ) ≤ 2 ^ b := by
          calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
        have hsucc : (2 : ℕ) ^ (b + 1) = 2 ^ b + 2 ^ b := by ring
        omega

/-- **An exponential beats a linear function.**  `A·(m+E) ≤ 2^m` as soon as `m ≥ 2A + E`;
split `2^m = 2^A · 2^{m-A}`, bound the first factor below by `A` and the second by `2(m-A)`. -/
theorem mul_add_le_two_pow {A E m : ℕ} (hm : 2 * A + E ≤ m) : A * (m + E) ≤ 2 ^ m := by
  have hA : A ≤ 2 ^ A := le_of_lt (Nat.lt_two_pow_self)
  have hb : m + E ≤ 2 * (m - A) := by omega
  have hb2 : 2 * (m - A) ≤ 2 ^ (m - A) := two_mul_le_two_pow _
  calc A * (m + E) ≤ 2 ^ A * 2 ^ (m - A) := Nat.mul_le_mul hA (le_trans hb hb2)
    _ = 2 ^ (A + (m - A)) := (pow_add 2 A (m - A)).symm
    _ = 2 ^ m := by congr 1; omega

/-- **The union-bound condition of `UniqueGames.DKKMS.exists_good_table_family`, in pure
arithmetic.**

`B` bounds the number of targets, `M` the size of every window, and `k = ⌊M/d⌋ + 1` is the
threshold.  The binomial cost at that threshold is `(3d)^k`
(`UniqueGames.DKKMS.choose_div_add_one_le`), so paying `2^c ≥ 3d` per prescribed coordinate leaves
`(ell - c)·k` of the exponent `ell·k`, and one unit of that already covers the `2^N ≥ B`
targets. -/
theorem filler_count_lt {ell c d M k B N : ℕ} (hd : 1 ≤ d) (hc : 3 * d ≤ 2 ^ c)
    (hell : c + 1 ≤ ell) (hk : k = M / d + 1) (hB : B ≤ 2 ^ N) (hN : N < k) :
    B * M.choose k < (2 ^ ell) ^ k := by
  have h1 : M.choose k ≤ (3 * d) ^ k := by
    rw [hk]; exact DKKMS.choose_div_add_one_le M d hd
  have h2 : (3 * d) ^ k ≤ (2 ^ c) ^ k := Nat.pow_le_pow_left hc k
  have hexp : N + c * k < ell * k := by
    calc N + c * k < k + c * k := by omega
      _ = (c + 1) * k := by ring
      _ ≤ ell * k := Nat.mul_le_mul_right k hell
  calc B * M.choose k ≤ 2 ^ N * (2 ^ c) ^ k := Nat.mul_le_mul hB (le_trans h1 h2)
    _ = 2 ^ (N + c * k) := by rw [← pow_mul, ← pow_add]
    _ < 2 ^ (ell * k) := Nat.pow_lt_pow_right (by norm_num) hexp
    _ = (2 ^ ell) ^ k := by rw [pow_mul]

/-- **The pairs `(Q, g)` are few.**  There are `[n choose q]_2 ≤ 2^{nq}` zoom-ins and `2^n`
global linear functions. -/
theorem natCard_index_le [Finite V] [Module.Finite F2 V] {n : ℕ}
    (hV : Module.finrank F2 V = n) (q : ℕ) :
    Nat.card (GrVertex q V × (V →ₗ[F2] F2)) ≤ 2 ^ ((q + 1) * n) := by
  rw [Nat.card_prod, card_grVertex_eq_grCard hV, DKKMS.natCard_dual, hV]
  calc grCard n q * 2 ^ n ≤ 2 ^ (n * q) * 2 ^ n :=
        Nat.mul_le_mul_right _ (DKKMS.grCard_le_two_pow_mul n q)
    _ = 2 ^ (n * q + n) := (pow_add 2 (n * q) n).symm
    _ = 2 ^ ((q + 1) * n) := by ring_nf

-- The `∃ ell₀, ∀ ell ≥ ell₀` shape is necessary: with `ell` quantified uniformly the statement
-- is false:
--
-- * at `ell = q` the window `Zoom[Q,⊤]` is the single vertex `Q`, so for `Q ∉ S` *every* table
--   matches the global function extending `D Q` — density `1`, not `≤ ε`.  (At `ell < q` the
--   window is empty and the bound is vacuous, so `ell = q` is the only counterexample, but
--   `q < ell` is what the counting needs anyway: it is what makes `M` grow with `n`.)
-- * the tail bound beats the union bound only once `2^ell > 3d ≈ 6/ε`; for small `ell` the
--   `C(M,k)` factor swamps `2^{-ell k}` at every threshold `k ≤ ε M`.
--
-- This quantifier order is the one `grassmannMain2_of_noZoomOut` needs: there `ε` is `C/2`, and
-- `C` is fixed before `ell` and `n`, so both may be taken large after it.
/-- **Step 2: a filler table nothing correlates with.**

For every `ε > 0` there is, once `ell` and then `n` are large, a table `D` such that in *every*
zoom window `Zoom[Q, ⊤]` and against *every* global linear function `g`, the members outside `S`
on which `D` matches `g` have density at most `ε`.

**The proof.**  `UniqueGames.DKKMS.exists_good_table_family` at index type
`ι = GrVertex q V × (V →ₗ[F2] F2)`, window sets `Zoom[Q, ⊤] \ S` and targets `g|_·`, run at the
threshold `k = ⌊M/d⌋ + 1`, where `M = |Zoom[Q, ⊤]| = grCard (n-q) (ell-q)` is the same for every
`Q` (`card_zoom_eq_grCard`) and `1/d ≤ ε`.  Its hypothesis is `∑ i, C(|S i|, k) < (2^ell)^k`;
the crude `UniqueGames.DKKMS.choose_le_two_pow` is too weak for it (it would force
`k ≳ |Gr(V,ell)|/ell`, far above the window size), so the binomial cost comes from
`UniqueGames.DKKMS.choose_div_add_one_le`, which gives `C(M, ⌊M/d⌋+1) ≤ (3d)^k`.  With
`3d ≤ 2^c` and `|ι| ≤ 2^{(q+1)n}` (`natCard_index_le`) the condition becomes
`(q+1)·n + c·k < ell·k` (`filler_count_lt`), and since `ell ≥ c+1` it holds as soon as
`(q+1)·n < k`.  That last inequality is where `n` must be large:
`M ≥ 2^{(ell-q)(n-ell)} ≥ 2^{n-ell}` (`pow_le_grCard`, using `q < ell`) and an exponential beats
a linear function (`mul_add_le_two_pow`).  Finally `k - 1 = ⌊M/d⌋` bounds the matching members of
each window, so their density is at most `1/d ≤ ε`. -/
theorem exists_offSupport_filler (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ell₀ : ℕ, ∀ ell ≥ ell₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ (V : Type u) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V],
        Module.finrank F2 V = n →
        ∀ S : Finset (GrVertex ell V), ∃ D : Assignment ell V,
          ∀ (Q : GrVertex q V) (g : V →ₗ[F2] F2),
            Probability.avgOn (zoom ell (Q : Submodule F2 V) ⊤)
                (fun L => if L ∉ S ∧ D L = globalRes g (L : Submodule F2 V)
                  then (1 : ℝ) else 0) ≤ ε := by
  classical
  -- a denominator `d` with `1/d ≤ ε`, and a `c` with `3d ≤ 2^c`
  obtain ⟨d, hdgt⟩ := exists_nat_gt (1 / ε)
  have hdpos : (0 : ℝ) < d := lt_trans (by positivity) hdgt
  have hd1 : 1 ≤ d := Nat.cast_pos.mp hdpos
  have hdinv : (1 : ℝ) / d ≤ ε := by
    have hkey : (1 : ℝ) < d * ε := (div_lt_iff₀ hε).mp hdgt
    rw [div_le_iff₀ hdpos]
    nlinarith
  obtain ⟨c, hc⟩ : ∃ c : ℕ, 3 * d ≤ 2 ^ c := ⟨3 * d, le_of_lt (Nat.lt_two_pow_self)⟩
  refine ⟨max (q + 1) (c + 1), ?_⟩
  intro ell hell
  have hqell : q + 1 ≤ ell := le_trans (le_max_left _ _) hell
  have hcell : c + 1 ≤ ell := le_trans (le_max_right _ _) hell
  set A : ℕ := d * (q + 1) with hA
  refine ⟨2 * A + 2 * ell, ?_⟩
  intro n hn V _ _ _ _ hV S
  set M : ℕ := grCard (n - q) (ell - q) with hMdef
  set k : ℕ := M / d + 1 with hkdef
  -- every window has exactly `M` members
  have hwin : ∀ Q : GrVertex q V,
      (zoom ell (Q : Submodule F2 V) (⊤ : Submodule F2 V)).card = M := by
    intro Q
    rw [card_zoom_eq_grCard le_top Q.2 (by omega), finrank_top, hV]
  have hMpos : 0 < M := by
    obtain ⟨Q⟩ : Nonempty (GrVertex q V) := grVertex_nonempty (by rw [hV]; omega)
    rw [← hwin Q]
    exact Finset.card_pos.2 (zoom_nonempty le_top (by rw [Q.2]; omega)
      (by rw [finrank_top, hV]; omega))
  -- the window is large: `M ≥ 2^{n-ell} ≥ A·n`
  have hMlow : A * n ≤ M := by
    have h1 : 2 ^ ((ell - q) * ((n - q) - (ell - q))) ≤ M :=
      pow_le_grCard (ell - q) (n - q) (by omega)
    have h2 : n - ell ≤ (ell - q) * ((n - q) - (ell - q)) := by
      have hsub : (n - q) - (ell - q) = n - ell := by omega
      rw [hsub]
      exact Nat.le_mul_of_pos_left _ (by omega)
    have h3 : 2 ^ (n - ell) ≤ 2 ^ ((ell - q) * ((n - q) - (ell - q))) :=
      Nat.pow_le_pow_right (by norm_num) h2
    have h4 : A * ((n - ell) + ell) ≤ 2 ^ (n - ell) := mul_add_le_two_pow (by omega)
    have h5 : (n - ell) + ell = n := by omega
    rw [h5] at h4
    omega
  have hkbig : (q + 1) * n < k := by
    have hdiv : (q + 1) * n ≤ M / d := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < d)]
      calc (q + 1) * n * d = A * n := by rw [hA]; ring
        _ ≤ M := hMlow
    omega
  -- the union bound over all pairs `(Q, g)`
  let hFin2 : Fintype (V →ₗ[F2] F2) := Fintype.ofFinite _
  let hFin : Fintype (GrVertex q V × (V →ₗ[F2] F2)) := instFintypeProd _ _
  let hDec : DecidableEq (GrVertex q V × (V →ₗ[F2] F2)) := fun _ _ => Classical.dec _
  have hcount : (∑ i : GrVertex q V × (V →ₗ[F2] F2),
      ((zoom ell ((i.1 : GrVertex q V) : Submodule F2 V) (⊤ : Submodule F2 V)) \ S).card.choose k)
        < (2 ^ ell) ^ k := by
    have hbound : ∀ i : GrVertex q V × (V →ₗ[F2] F2),
        ((zoom ell ((i.1 : GrVertex q V) : Submodule F2 V) (⊤ : Submodule F2 V)) \ S).card.choose k
          ≤ M.choose k := by
      intro i
      refine Nat.choose_le_choose k ?_
      rw [← hwin i.1]
      exact Finset.card_le_card Finset.sdiff_subset
    have hsum : (∑ i : GrVertex q V × (V →ₗ[F2] F2),
        ((zoom ell ((i.1 : GrVertex q V) : Submodule F2 V) (⊤ : Submodule F2 V)) \ S).card.choose k)
        ≤ Fintype.card (GrVertex q V × (V →ₗ[F2] F2)) * M.choose k := by
      calc (∑ i : GrVertex q V × (V →ₗ[F2] F2),
              ((zoom ell ((i.1 : GrVertex q V) : Submodule F2 V)
                (⊤ : Submodule F2 V)) \ S).card.choose k)
          ≤ ∑ _i : GrVertex q V × (V →ₗ[F2] F2), M.choose k :=
            Finset.sum_le_sum fun i _ => hbound i
        _ = Fintype.card (GrVertex q V × (V →ₗ[F2] F2)) * M.choose k := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
    have hcard : Fintype.card (GrVertex q V × (V →ₗ[F2] F2)) ≤ 2 ^ ((q + 1) * n) := by
      rw [← Nat.card_eq_fintype_card]
      exact natCard_index_le hV q
    exact lt_of_le_of_lt hsum (filler_count_lt hd1 hc hcell hkdef hcard hkbig)
  obtain ⟨D, hD⟩ := DKKMS.exists_good_table_family
    (W := V) (ell' := ell) (ι := GrVertex q V × (V →ₗ[F2] F2))
    (fun i => (zoom ell ((i.1 : GrVertex q V) : Submodule F2 V) (⊤ : Submodule F2 V)) \ S)
    (fun i => fun N => globalRes i.2 (N : Submodule F2 V)) k hcount
  · refine ⟨D, fun Q g => ?_⟩
    have hlt := hD (Q, g)
    have hfil : (zoom ell (Q : Submodule F2 V) (⊤ : Submodule F2 V)).filter
          (fun L => L ∉ S ∧ D L = globalRes g (L : Submodule F2 V))
        = ((zoom ell (Q : Submodule F2 V) (⊤ : Submodule F2 V)) \ S).filter
            (fun N => D N = globalRes g (N : Submodule F2 V)) := by
      ext L
      simp only [Finset.mem_filter, Finset.mem_sdiff, and_assoc]
    rw [DKKMS.avgOn_indicator, hfil, hwin Q]
    set F : ℕ := (((zoom ell (Q : Submodule F2 V) (⊤ : Submodule F2 V)) \ S).filter
      (fun N => D N = globalRes g (N : Submodule F2 V))).card with hF
    have hFle : F ≤ M / d := by omega
    have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
    have hFR : (F : ℝ) ≤ (M : ℝ) / d :=
      le_trans (by exact_mod_cast hFle) (Nat.cast_div_le)
    rw [div_le_iff₀ hMR]
    have hmul : (M : ℝ) / d = (M : ℝ) * (1 / d) := by ring
    nlinarith

/-! ## Step 3: the zoom-out-free hypothesis -/

/-- A zoom-out-free statement about single-valued tables; it is false
(`not_mainHypothesis_noZoomOut`).

For every `δ > 0` there are `q`, `C ∈ (0, 1]` and `α : ℕ → (0, 1)` such that for all large `ell`
and then all large `n`, every table `F` on `Gr(V, ell)` with `dim V = n` and `δ ≤ agr F` has, for
at least an `α ell` fraction of the `q`-dimensional zoom-ins `Q`, a *global* linear function `g`
that `F` matches on a `C` fraction of *all* the `ell`-spaces above `Q`.

This is the conclusion of `UniqueGames.DKKMS.exists_many_good_zoomIns` with the zoom-out
codimension `r` set to `0`.  It implies `UniqueGames.DKKMS.MainHypothesis` (take the zoom-out
`W = ⊤`), but not conversely: the converse transfer costs a factor `2^{-r(ℓ-q)}` and `C` is fixed
before `ℓ`.

It is not the KMS Grassmann hypothesis, which concerns `j`-lists on a support of density at least
`δ` with local compatibility on adjacent vertices (`OuterPoints.GrassmannMain2`); the refutation
of this statement does not refute that hypothesis. -/
def MainHypothesisNoZoomOut : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ q : ℕ, ∃ C : ℝ, 0 < C ∧ C ≤ 1 ∧ ∃ α : ℕ → ℝ,
    (∀ ell, 0 < α ell ∧ α ell < 1) ∧ ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V],
        Module.finrank F2 V = n →
        ∀ F : Assignment ell V, δ ≤ agr F →
          α ell ≤ Probability.avg fun Q : GrVertex q V =>
            if ∃ g : V →ₗ[F2] F2,
                C ≤ Probability.avgOn (zoom ell (Q : Submodule F2 V) (⊤ : Submodule F2 V))
                  (agreesWith F ⟨(⊤ : Submodule F2 V), globalRes g (⊤ : Submodule F2 V)⟩)
              then (1 : ℝ) else 0

/-! ## Step 4: universe transport

`MainHypothesisNoZoomOut` quantifies over `V : Type` (universe `0`), matching
`UniqueGames.DKKMS.exists_many_good_zoomIns`, while `GrassmannMain2` quantifies over `V : Type u`.
Every finite-dimensional `F₂`-space is linearly isomorphic to one in `Type 0`, and
`UniqueGames.KMS.assignmentCongr` together with `UniqueGames.BKS.agrWith_assignmentCongr'`
transports the statement along such an isomorphism.
-/

/-- On a zoom window with zoom-out `⊤` every vertex lies below `⊤`, so agreement with the pair
`⟨⊤, g|_⊤⟩` is agreement with the restriction of `g`.

This is `UniqueGames.BKS.avgOn_zoom_eq_agrWith`, which is stated only for `V : Type 0`;
`GrassmannMain2` quantifies over `V : Type u`, so the two-line proof is repeated here. -/
theorem avgOn_zoom_top_eq [Finite V] [Module.Finite F2 V]
    (F : Assignment ell V) (Q : Submodule F2 V) (g : V →ₗ[F2] F2) :
    Probability.avgOn (zoom ell Q (⊤ : Submodule F2 V))
        (agreesWith F ⟨(⊤ : Submodule F2 V), globalRes g (⊤ : Submodule F2 V)⟩)
      = Probability.avgOn (zoom ell Q (⊤ : Submodule F2 V))
          (fun L => if F L = globalRes g (L : Submodule F2 V) then (1 : ℝ) else 0) := by
  classical
  refine DKKMS.avgOn_congr _ fun L _ => ?_
  show agreesWith F ⟨(⊤ : Submodule F2 V), globalRes g (⊤ : Submodule F2 V)⟩ L = _
  unfold agreesWith
  rw [dite_eq_left (le_top : (L : Submodule F2 V) ≤ ⊤)]
  simp only [resLE_globalRes]

section Transport

universe v

variable {U : Type v} [AddCommGroup U] [Module F2 U]

omit [AddCommGroup V] [Module F2 V] [AddCommGroup U] [Module F2 U] in
theorem coe_grVertexCongr {V : Type u} {U : Type v} [AddCommGroup V] [Module F2 V]
    [AddCommGroup U] [Module F2 U] (e : V ≃ₗ[F2] U) (L : GrVertex ell V) :
    ((grVertexCongr e ell L : GrVertex ell U) : Submodule F2 U)
      = Submodule.map (e : V →ₗ[F2] U) (L : Submodule F2 V) := rfl

/-- **The window correspondence.**  `Submodule.map` along an equivalence is an order
isomorphism, so it carries `Zoom[Q, W]` onto `Zoom[Q.map e, W.map e]`.  (Copied from
`UniqueGames.BKS.mem_zoom_map_iff`, which is stated only in `Type 0`.) -/
theorem mem_zoom_map_iff [Finite V] [Module.Finite F2 V] [Finite U] [Module.Finite F2 U]
    (e : V ≃ₗ[F2] U) {Q W : Submodule F2 V} {L : GrVertex ell V} :
    (grVertexCongr e ell L) ∈ zoom ell (Submodule.map (e : V →ₗ[F2] U) Q)
        (Submodule.map (e : V →ₗ[F2] U) W)
      ↔ L ∈ zoom ell Q W := by
  rw [mem_zoom, mem_zoom, coe_grVertexCongr]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(Submodule.map_le_map_iff_of_injective e.injective _ _).mp h1,
      (Submodule.map_le_map_iff_of_injective e.injective _ _).mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Submodule.map_mono h1, Submodule.map_mono h2⟩

/-- Reindexing a zoom-window average along a linear equivalence.  (Copied from
`UniqueGames.BKS.avgOn_zoom_congr`, which is stated only in `Type 0`.) -/
theorem avgOn_zoom_congr [Finite V] [Module.Finite F2 V] [Finite U] [Module.Finite F2 U]
    (e : V ≃ₗ[F2] U) (Q W : Submodule F2 V) (f : GrVertex ell U → ℝ) :
    Probability.avgOn (zoom ell (Submodule.map (e : V →ₗ[F2] U) Q)
        (Submodule.map (e : V →ₗ[F2] U) W)) f
      = Probability.avgOn (zoom ell Q W) (fun L => f (grVertexCongr e ell L)) := by
  classical
  have hcard : (zoom ell (Submodule.map (e : V →ₗ[F2] U) Q)
      (Submodule.map (e : V →ₗ[F2] U) W)).card = (zoom ell Q W).card := by
    refine Finset.card_bij' (fun C _ => (grVertexCongr e ell).symm C)
      (fun L _ => grVertexCongr e ell L) ?_ ?_ ?_ ?_
    · intro C hC
      refine (mem_zoom_map_iff (Q := Q) (W := W) e
        (L := (grVertexCongr e ell).symm C)).mp ?_
      simpa using hC
    · intro L hL
      exact (mem_zoom_map_iff e).mpr hL
    · intro C _; simp
    · intro L _; simp
  have hsum : ∑ C ∈ zoom ell (Submodule.map (e : V →ₗ[F2] U) Q)
      (Submodule.map (e : V →ₗ[F2] U) W), f C
      = ∑ L ∈ zoom ell Q W, f (grVertexCongr e ell L) := by
    refine (Finset.sum_nbij' (fun L => grVertexCongr e ell L)
      (fun C => (grVertexCongr e ell).symm C) ?_ ?_ ?_ ?_ ?_).symm
    · intro L hL
      exact (mem_zoom_map_iff e).mpr hL
    · intro C hC
      refine (mem_zoom_map_iff (Q := Q) (W := W) e
        (L := (grVertexCongr e ell).symm C)).mp ?_
      simpa using hC
    · intro L _; simp
    · intro C _; simp
    · intro L _; rfl
  unfold Probability.avgOn
  rw [hcard, hsum]

/-- The transported table at a transported vertex is the source table read through `e`. -/
theorem assignmentCongr_apply (e : V ≃ₗ[F2] U) (F : Assignment ell V)
    (L : GrVertex ell V) (y : ↥((grVertexCongr e ell L : GrVertex ell U) : Submodule F2 U)) :
    KMS.assignmentCongr e F (grVertexCongr e ell L) y
      = F L ⟨e.symm (y : U), by
          have hy : (y : U) ∈ Submodule.map (e : V →ₗ[F2] U) (L : Submodule F2 V) := y.2
          obtain ⟨x, hx, hxe⟩ := hy
          simpa [← hxe] using hx⟩ := by
  classical
  -- both sides are `F L` evaluated at the same element of `L`, the membership proofs differing
  have hround : (grVertexCongr e.symm ell) (grVertexCongr e ell L) = L := by
    apply GrVertex.ext
    change Submodule.map e.symm.toLinearMap
      (Submodule.map (e : V →ₗ[F2] U) (L : Submodule F2 V)) = (L : Submodule F2 V)
    rw [← Submodule.map_comp]
    simp
  have key : ∀ (W : GrVertex ell V) (hW : W = L) (z : V)
      (hz : z ∈ (W : Submodule F2 V)) (hz' : z ∈ (L : Submodule F2 V)),
      F W ⟨z, hz⟩ = F L ⟨z, hz'⟩ := by
    rintro W rfl z hz hz'
    rfl
  exact key _ hround _ _ _

/-- **The agreement indicator transports along a linear equivalence.** -/
theorem agreeOn_assignmentCongr [Finite V] [Module.Finite F2 V] [Finite U]
    [Module.Finite F2 U] (e : V ≃ₗ[F2] U) (F : Assignment ell V)
    (P : Submodule F2 V) (L₁ L₂ : GrVertex ell V) :
    agreeOn (KMS.assignmentCongr e F) (Submodule.map (e : V →ₗ[F2] U) P)
        (grVertexCongr e ell L₁) (grVertexCongr e ell L₂)
      = agreeOn F P L₁ L₂ := by
  classical
  have hiff : ∀ X : Submodule F2 V,
      Submodule.map (e : V →ₗ[F2] U) P ≤ Submodule.map (e : V →ₗ[F2] U) X ↔ P ≤ X :=
    fun X => Submodule.map_le_map_iff_of_injective e.injective _ _
  unfold agreeOn
  by_cases hc : P ≤ (L₁ : Submodule F2 V) ∧ P ≤ (L₂ : Submodule F2 V)
  · have hc' : Submodule.map (e : V →ₗ[F2] U) P ≤
        ((grVertexCongr e ell L₁ : GrVertex ell U) : Submodule F2 U) ∧
      Submodule.map (e : V →ₗ[F2] U) P ≤
        ((grVertexCongr e ell L₂ : GrVertex ell U) : Submodule F2 U) := by
      rw [coe_grVertexCongr, coe_grVertexCongr]
      exact ⟨(hiff _).mpr hc.1, (hiff _).mpr hc.2⟩
    rw [dite_eq_left hc, dite_eq_left hc']
    refine if_congr ?_ rfl rfl
    constructor
    · intro hEq
      ext x
      have hx : (e (x : V) : U) ∈ Submodule.map (e : V →ₗ[F2] U) P :=
        ⟨(x : V), x.2, rfl⟩
      have := congrArg (fun k => k ⟨(e (x : V) : U), hx⟩) hEq
      simp only [resLE_apply] at this
      rw [assignmentCongr_apply e F L₁, assignmentCongr_apply e F L₂] at this
      simpa using this
    · intro hEq
      ext y
      have hy : ((y : U)) ∈ Submodule.map (e : V →ₗ[F2] U) P := y.2
      obtain ⟨x, hx, hxe⟩ := hy
      simp only [resLE_apply]
      rw [assignmentCongr_apply e F L₁, assignmentCongr_apply e F L₂]
      have := congrArg (fun k => k ⟨e.symm (y : U), by
        rw [← hxe]; simpa using hx⟩) hEq
      simpa using this
  · have hc' : ¬ (Submodule.map (e : V →ₗ[F2] U) P ≤
        ((grVertexCongr e ell L₁ : GrVertex ell U) : Submodule F2 U) ∧
      Submodule.map (e : V →ₗ[F2] U) P ≤
        ((grVertexCongr e ell L₂ : GrVertex ell U) : Submodule F2 U)) := by
      rw [coe_grVertexCongr, coe_grVertexCongr]
      intro hcon
      exact hc ⟨(hiff _).mp hcon.1, (hiff _).mp hcon.2⟩
    rw [dite_eq_right hc, dite_eq_right hc']

/-- **The Grassmann agreement test is invariant under a linear isomorphism.** -/
theorem agrT_assignmentCongr [Finite V] [Module.Finite F2 V] [Finite U]
    [Module.Finite F2 U] (e : V ≃ₗ[F2] U) (F : Assignment ell V) (t : ℕ) :
    agrT (KMS.assignmentCongr e F) t = agrT F t := by
  classical
  unfold agrT
  rw [← Probability.avg_equiv (grVertexCongr e t)]
  refine congrArg Probability.avg (funext fun Lp => ?_)
  have hQ : ((grVertexCongr e t Lp : GrVertex t U) : Submodule F2 U)
      = Submodule.map (e : V →ₗ[F2] U) (Lp : Submodule F2 V) := rfl
  have htop : Submodule.map (e : V →ₗ[F2] U) (⊤ : Submodule F2 V) = (⊤ : Submodule F2 U) := by
    rw [Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective
  rw [hQ, ← htop, avgOn_zoom_congr]
  refine DKKMS.avgOn_congr _ fun L₁ _ => ?_
  rw [avgOn_zoom_congr]
  refine DKKMS.avgOn_congr _ fun L₂ _ => ?_
  exact agreeOn_assignmentCongr e F (Lp : Submodule F2 V) L₁ L₂

/-- `agr` is invariant under a linear isomorphism. -/
theorem agr_assignmentCongr [Finite V] [Module.Finite F2 V] [Finite U]
    [Module.Finite F2 U] (e : V ≃ₗ[F2] U) (F : Assignment ell V) :
    agr (KMS.assignmentCongr e F) = agr F :=
  agrT_assignmentCongr e F (ell - 1)

/-- The image of `⊤` under a linear equivalence is `⊤`. -/
theorem map_top_equiv (e : V ≃ₗ[F2] U) :
    Submodule.map (e : V →ₗ[F2] U) (⊤ : Submodule F2 V) = (⊤ : Submodule F2 U) := by
  rw [Submodule.map_top]
  exact LinearMap.range_eq_top.mpr e.surjective

/-- **The zoom-in agreement rate with a *global* label transports along a linear
equivalence.**  This is `UniqueGames.BKS.agrWith_assignmentCongr` at `W = ⊤`, restated across
universes. -/
theorem avgOn_zoom_top_assignmentCongr [Finite V] [Module.Finite F2 V] [Finite U]
    [Module.Finite F2 U] (e : V ≃ₗ[F2] U) (F : Assignment ell V)
    (Q : Submodule F2 V) (g : V →ₗ[F2] F2) :
    Probability.avgOn (zoom ell (Submodule.map (e : V →ₗ[F2] U) Q) (⊤ : Submodule F2 U))
        (agreesWith (KMS.assignmentCongr e F)
          ⟨(⊤ : Submodule F2 U),
            globalRes (g.comp (e.symm : U →ₗ[F2] V)) (⊤ : Submodule F2 U)⟩)
      = Probability.avgOn (zoom ell Q (⊤ : Submodule F2 V))
          (agreesWith F ⟨(⊤ : Submodule F2 V), globalRes g (⊤ : Submodule F2 V)⟩) := by
  classical
  have hround : ∀ L : GrVertex ell V,
      (grVertexCongr e.symm ell) (grVertexCongr e ell L) = L := by
    intro L
    apply GrVertex.ext
    change Submodule.map e.symm.toLinearMap
      (Submodule.map (e : V →ₗ[F2] U) (L : Submodule F2 V)) = (L : Submodule F2 V)
    rw [← Submodule.map_comp]
    simp
  rw [avgOn_zoom_top_eq (KMS.assignmentCongr e F) _ (g.comp (e.symm : U →ₗ[F2] V)),
    avgOn_zoom_top_eq F Q g, ← map_top_equiv e, avgOn_zoom_congr]
  refine DKKMS.avgOn_congr _ fun L _ => ?_
  rw [if_congr (KMS.assignmentCongr_eq_globalRes_iff e F g (grVertexCongr e ell L)) rfl rfl,
    hround L]

end Transport

/-- **`MainHypothesisNoZoomOut` in an arbitrary universe.**

`MainHypothesisNoZoomOut` is stated for `V : Type 0`, exactly matching
`UniqueGames.DKKMS.exists_many_good_zoomIns`.  Every `n`-dimensional `F₂`-space is linearly
isomorphic to the coordinate model `Fin n → F2`, and the statement transports along that
isomorphism: `agr_assignmentCongr` moves the hypothesis, `Probability.avg_equiv` reindexes the
outer average over zoom-ins, and `avgOn_zoom_top_assignmentCongr` moves the inner window agreement
rate back. -/
theorem exists_many_good_zoomIns_noZoomOut_univ (h : MainHypothesisNoZoomOut) :
    ∀ δ : ℝ, 0 < δ → ∃ q : ℕ, ∃ C : ℝ, 0 < C ∧ C ≤ 1 ∧ ∃ α : ℕ → ℝ,
      (∀ ell, 0 < α ell ∧ α ell < 1) ∧ ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ (V : Type u) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V],
          Module.finrank F2 V = n →
          ∀ F : Assignment ell V, δ ≤ agr F →
            α ell ≤ Probability.avg fun Q : GrVertex q V =>
              if ∃ g : V →ₗ[F2] F2,
                  C ≤ Probability.avgOn (zoom ell (Q : Submodule F2 V) (⊤ : Submodule F2 V))
                    (agreesWith F ⟨(⊤ : Submodule F2 V), globalRes g (⊤ : Submodule F2 V)⟩)
                then (1 : ℝ) else 0 := by
  classical
  intro δ hδ
  obtain ⟨q, C, hC0, hC1, α, hα, ℓ₀, hmain⟩ := h δ hδ
  refine ⟨q, C, hC0, hC1, α, hα, ℓ₀, ?_⟩
  intro ell hell
  obtain ⟨n₀, hmain'⟩ := hmain ell hell
  refine ⟨n₀, ?_⟩
  intro n hn V _ _ _ _ hV F hagr
  subst hV
  -- the coordinate model
  set m := Module.finrank F2 V with hm
  let e : V ≃ₗ[F2] (Fin m → F2) := (Module.finBasis F2 V).equivFun
  have hrank : Module.finrank F2 (Fin m → F2) = m := by
    simp [Module.finrank_fintype_fun_eq_card]
  have h₀ := hmain' m hn (Fin m → F2) hrank (KMS.assignmentCongr e F)
    (by rw [agr_assignmentCongr]; exact hagr)
  rw [← Probability.avg_equiv (grVertexCongr e q)] at h₀
  refine le_trans h₀ (Probability.avg_le_avg fun Q => ite_le_ite_of_imp ?_)
  rintro ⟨g', hg'⟩
  refine ⟨g'.comp (e : V →ₗ[F2] (Fin m → F2)), ?_⟩
  have hg : (g'.comp (e : V →ₗ[F2] (Fin m → F2))).comp
      (e.symm : (Fin m → F2) →ₗ[F2] V) = g' := by
    ext x; simp
  have hmove := avgOn_zoom_top_assignmentCongr (ell := ell) e F (Q : Submodule F2 V)
    (g'.comp (e : V →ₗ[F2] (Fin m → F2)))
  rw [hg] at hmove
  rw [← hmove]
  exact hg'

/-! ## Step 5: the implication -/

/-- **The pointwise comparison used in Step 5.**

A table that selects list entries on `S` and is the filler `D` off it can agree with a global
`g` only where the list already contains `g|_L`, or on the off-support set the filler controls.
So its window agreement rate is at most the conditional list agreement plus the off-support
density. -/
theorem avgOn_agreesWith_le [Finite V] [Module.Finite F2 V]
    (S : Finset (GrVertex ell V)) (F : ListAssignment ell V) (D F' : Assignment ell V)
    (hmem : ∀ L ∈ S, F' L ∈ F L) (hoff : ∀ L, L ∉ S → F' L = D L)
    (Q : GrVertex q V) (g : V →ₗ[F2] F2) :
    Probability.avgOn (zoom ell (Q : Submodule F2 V) (⊤ : Submodule F2 V))
        (agreesWith F' ⟨(⊤ : Submodule F2 V), globalRes g (⊤ : Submodule F2 V)⟩)
      ≤ conditionalListAgreement F Q g +
          Probability.avgOn (zoom ell (Q : Submodule F2 V) (⊤ : Submodule F2 V))
            (fun L => if L ∉ S ∧ D L = globalRes g (L : Submodule F2 V)
              then (1 : ℝ) else 0) := by
  classical
  have hlhs :
      Probability.avgOn (zoom ell (Q : Submodule F2 V) (⊤ : Submodule F2 V))
          (agreesWith F' ⟨(⊤ : Submodule F2 V), globalRes g (⊤ : Submodule F2 V)⟩)
        = Probability.avgOn (zoom ell (Q : Submodule F2 V) (⊤ : Submodule F2 V))
            (fun L => if F' L = globalRes g (L : Submodule F2 V) then (1 : ℝ) else 0) :=
    avgOn_zoom_top_eq F' (Q : Submodule F2 V) g
  rw [hlhs, show conditionalListAgreement F Q g
      = Probability.avgOn (zoom ell (Q : Submodule F2 V) (⊤ : Submodule F2 V))
          (fun L => if globalRes g (L : Submodule F2 V) ∈ F L then (1 : ℝ) else 0) from rfl,
    ← DKKMS.avgOn_add]
  refine DKKMS.ThreeLin.avgOn_le_avgOn _ fun L _ => ?_
  by_cases hagree : F' L = globalRes g (L : Submodule F2 V)
  · rw [ite_eq_left hagree]
    by_cases hLS : L ∈ S
    · have hin : globalRes g (L : Submodule F2 V) ∈ F L := hagree ▸ hmem L hLS
      rw [ite_eq_left hin]
      have : (0 : ℝ) ≤ if L ∉ S ∧ D L = globalRes g (L : Submodule F2 V)
          then (1 : ℝ) else 0 := by split <;> norm_num
      linarith
    · have hD : D L = globalRes g (L : Submodule F2 V) := (hoff L hLS).symm.trans hagree
      rw [ite_eq_left (⟨hLS, hD⟩ : L ∉ S ∧ D L = globalRes g (L : Submodule F2 V))]
      have : (0 : ℝ) ≤ if globalRes g (L : Submodule F2 V) ∈ F L then (1 : ℝ) else 0 := by
        split <;> norm_num
      linarith
  · rw [ite_eq_right hagree]
    have h₁ : (0 : ℝ) ≤ if globalRes g (L : Submodule F2 V) ∈ F L then (1 : ℝ) else 0 := by
      split <;> norm_num
    have h₂ : (0 : ℝ) ≤ if L ∉ S ∧ D L = globalRes g (L : Submodule F2 V)
        then (1 : ℝ) else 0 := by split <;> norm_num
    linarith

/-- **`MainHypothesisNoZoomOut` implies `GrassmannMain2`.**

Since `MainHypothesisNoZoomOut` is false, this implication proves nothing about the KMS Grassmann
hypothesis.

Run the transported hypothesis at `δ' = δ²/j²` to obtain `q, C, α, ℓ₀`; output the same `q` and
`α`, and `C_final = C/2`, which is positive and `< 1` because `0 < C ≤ 1`.  Fix `ε = C/2` and take
`ell₀` above `ℓ₀`, above `1`, and above the `ell₀` the filler needs; then `n₀` above both `n₀`s and
above `ell`.  Given `S` and `F`, the filler supplies `D`, `exists_selector_agr_ge` supplies `F'`,
and the hypothesis gives, for an `α ell` fraction of the zoom-ins `Q`, a global `g` with
`C ≤ agrWith F' Q ⟨⊤, g|_⊤⟩`.  `avgOn_agreesWith_le` splits that over `L ∈ S` and `L ∉ S`: the
first part is at most `conditionalListAgreement F Q g` because `F' L ∈ F L` there, and the second
is at most `ε`.  Hence `C - ε = C/2 ≤ conditionalListAgreement F Q g`. -/
theorem grassmannMain2_of_noZoomOut (h : MainHypothesisNoZoomOut) :
    OuterPoints.GrassmannMain2.{u} := by
  classical
  intro j hj δ hδ
  have hjR : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hδ' : 0 < δ ^ 2 / (j : ℝ) ^ 2 := by positivity
  obtain ⟨q, C, hC0, hC1, α, hα, ℓ₀, hmain⟩ :=
    exists_many_good_zoomIns_noZoomOut_univ.{u} h (δ ^ 2 / (j : ℝ) ^ 2) hδ'
  obtain ⟨ellF, hfill⟩ := exists_offSupport_filler.{u} q (ε := C / 2) (by linarith)
  refine ⟨q, C / 2, by linarith, by linarith, α,
    fun ell => ⟨(hα ell).1, (hα ell).2.le⟩, max (max ℓ₀ 1) ellF, ?_⟩
  intro ell hell
  have hell1 : 1 ≤ ell :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hell
  obtain ⟨n₁, hmain'⟩ :=
    hmain ell (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hell)
  obtain ⟨n₂, hfill'⟩ := hfill ell (le_trans (le_max_right _ _) hell)
  refine ⟨max (max n₁ n₂) ell, ?_⟩
  intro n hn V _ _ _ _ _ hV S F hSF
  have hn₁ : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn₂ : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hEll : ell ≤ Module.finrank F2 V := by
    rw [hV]; exact le_trans (le_max_right _ _) hn
  obtain ⟨D, hD⟩ := hfill' n hn₂ V hV S
  obtain ⟨F', hmem, hoff, hagr⟩ := exists_selector_agr_ge hj hδ.le hell1 hEll S F D hSF
  refine le_trans (hmain' n hn₁ V hV F' hagr) (Probability.avg_le_avg fun Q => ?_)
  refine ite_le_ite_of_imp ?_
  rintro ⟨g, hg⟩
  have hcmp := avgOn_agreesWith_le S F D F' hmem hoff Q g
  have hDg := hD Q g
  exact ⟨g, by linarith⟩

end NoZoomOut

end UniqueGames.KMS

end
