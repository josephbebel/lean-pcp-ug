import Grassmann.NonExpanding.Level1.Improved

/-!
# The second level: setup of §7.1–§7.2 and Appendix E.1

This file formalizes §7.1–§7.2 and Appendix E.1 of Dinur, Khot, Kindler, Minzer and Safra, *On
Non-Optimally Expanding Sets in Grassmann Graphs* (ECCC TR17-094). Section 7 runs the level-one
argument one level up.  The objects:

* Definition 7.1 (`fApprox2`) extends `f_{≈2}`, a priori a function on
  `[V choose 2]`, to all of `V × V`, so that it has a Fourier expansion (`fourierCoeff2`).
  The extension is `f_{≈2}(x,y) = f_{≈2}(Span{x,y})` when `x, y` are independent,
  `μ - μ_{Span(x),in}` when `y ∈ {0, x}` and `x ≠ 0` (symmetrically for `x = 0`), and `0` at
  `(0,0)`.
* Definition 7.7 (`restrictOut`) restricts `F` to a zoom-out `F_W`.

The results: Claims 7.2 and 7.3 (elementary symmetries), Lemma 7.4 (`lemma74`, the level-two
analogue of Lemma 4.2) together with its proof from Appendix E.1, including Proposition E.1
and equation (30), Claim 7.8 for `F` itself (`claim78`: pseudorandomness drops from level two to
level one), and Claims 7.9 (item 1) and 7.10, the size bounds used in §7.3–§7.4. Lemma 7.4 is
stated with a corrected error term (erratum E67).
-/

noncomputable section

namespace Grassmann.NonExpanding

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

section Level2

variable [Fintype V] [DecidableEq V]

/-- **TR17-094 Definition 7.1**.  `f_{≈2}` as a function on `V × V`. -/
def fApprox2 (ell : ℕ) (F : GrVertex ell V → ℝ) (x y : V) : ℝ :=
  if _hx : x = 0 then
    if y = 0 then 0 else grMu F - zoomIn ell (Submodule.span F2 {y}) F
  else if _hy : y = 0 ∨ y = x then
    grMu F - zoomIn ell (Submodule.span F2 {x}) F
  else if h2 : Module.finrank F2 (Submodule.span F2 ({x, y} : Set V)) = 2 then
    fApprox ell F 2 ⟨Submodule.span F2 ({x, y} : Set V), h2⟩
  else
    grMu F - zoomIn ell (Submodule.span F2 {x}) F

/-- **TR17-094 Claim 7.2**, item 3.  `f_{≈2}(x,y) = f_{≈2}(y,x)`.

The degenerate branches match because over `F₂` "`y ∈ {0, x}`" is symmetric in `x` and `y`
once one of them is nonzero, and the main branch because `Span{x,y} = Span{y,x}`. -/
theorem fApprox2_comm (F : GrVertex ell V → ℝ) (x y : V) :
    fApprox2 ell F x y = fApprox2 ell F y x := by
  classical
  unfold fApprox2
  by_cases hx : x = 0
  · subst hx
    by_cases hy : y = 0
    · subst hy; simp
    · rw [dite_eq_left rfl, dite_eq_right hy, ite_eq_right hy,
        dite_eq_left (Or.inl rfl : (0 : V) = 0 ∨ (0 : V) = y)]
  · by_cases hy : y = 0
    · subst hy
      rw [dite_eq_left rfl, dite_eq_right hx, ite_eq_right hx,
        dite_eq_left (Or.inl rfl : (0 : V) = 0 ∨ (0 : V) = x)]
    · by_cases hxy : y = x
      · subst hxy; rfl
      · have hyx : x ≠ y := fun h => hxy h.symm
        have h2 : Module.finrank F2 (Submodule.span F2 ({x, y} : Set V)) = 2 :=
          (finrank_span_pair_eq_two_iff hy).mpr ⟨hx, hyx⟩
        have h2' : Module.finrank F2 (Submodule.span F2 ({y, x} : Set V)) = 2 :=
          (finrank_span_pair_eq_two_iff hx).mpr ⟨hy, hxy⟩
        rw [dite_eq_right hx, dite_eq_right hy,
          dite_eq_right (show ¬(y = 0 ∨ y = x) from fun h => h.elim hy hxy),
          dite_eq_right (show ¬(x = 0 ∨ x = y) from fun h => h.elim hx hyx),
          dite_eq_left h2, dite_eq_left h2']
        congr 1
        refine Subtype.ext ?_
        show Submodule.span F2 ({x, y} : Set V) = Submodule.span F2 ({y, x} : Set V)
        rw [Set.pair_comm]

/-- **TR17-094 Claim 7.2**, item 2.  `f_{≈2}(x,y) = f_{≈2}(x, x+y)`.

Over `F₂` the involution `y ↦ x + y` swaps `y = 0` with `y = x`, so it preserves the
degenerate branch, and `Span{x, x+y} = Span{x, y}` (`span_pair_add`). -/
theorem fApprox2_add (F : GrVertex ell V → ℝ) (x y : V) :
    fApprox2 ell F x y = fApprox2 ell F x (x + y) := by
  classical
  unfold fApprox2
  by_cases hx : x = 0
  · subst hx; rw [zero_add]
  · rw [dite_eq_right hx, dite_eq_right hx]
    by_cases hdeg : y = 0 ∨ y = x
    · have hdeg' : x + y = 0 ∨ x + y = x := by
        rcases hdeg with rfl | rfl
        · exact Or.inr (add_zero x)
        · exact Or.inl (add_self_eq_zero_f2 y)
      rw [dite_eq_left hdeg, dite_eq_left hdeg']
    · have hy0 : y ≠ 0 := fun h => hdeg (Or.inl h)
      have hyx : y ≠ x := fun h => hdeg (Or.inr h)
      have hdeg' : ¬(x + y = 0 ∨ x + y = x) := by
        rintro (hc | hc)
        · exact hyx ((add_eq_zero_iff_eq_f2 x y).mp hc)
        · exact hy0 (by simpa using hc)
      have hspan : Submodule.span F2 ({x, x + y} : Set V)
          = Submodule.span F2 ({x, y} : Set V) := span_pair_add x y
      have h2 : Module.finrank F2 (Submodule.span F2 ({x, y} : Set V)) = 2 :=
        (finrank_span_pair_eq_two_iff hy0).mpr ⟨hx, fun h => hyx h.symm⟩
      have h2' : Module.finrank F2 (Submodule.span F2 ({x, x + y} : Set V)) = 2 := by
        rw [hspan]; exact h2
      rw [dite_eq_right hdeg, dite_eq_right hdeg', dite_eq_left h2, dite_eq_left h2']
      congr 1
      exact Subtype.ext hspan.symm

open Classical in
/-- `∑_{a ∈ s} g a = |s| · E_{a ∈ s}[g a]`, valid also for `s = ∅`. -/
theorem sum_eq_card_mul_avgOn {α : Type*} [DecidableEq α] (s : Finset α) (g : α → ℝ) :
    ∑ a ∈ s, g a = (s.card : ℝ) * Probability.avgOn s g := by
  classical
  unfold Probability.avgOn
  split_ifs with h
  · rw [Finset.card_eq_zero.mp h, Finset.sum_empty, mul_zero]
  · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h)]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- A plane has four points. -/
theorem card_filter_mem_plane (P : GrVertex 2 V) :
    (Finset.univ.filter (fun y : V => y ∈ (P : Submodule F2 V))).card = 4 := by
  classical
  have h1 : (Finset.univ.filter (fun y : V => y ∈ (P : Submodule F2 V))).card
      = Fintype.card {y : V // y ∈ (P : Submodule F2 V)} := (Fintype.card_subtype _).symm
  have h2 : Nat.card (P : Submodule F2 V) = 2 ^ Module.finrank F2 (P : Submodule F2 V) :=
    card_eq_two_pow_finrank
  rw [P.2] at h2
  rw [h1, ← Nat.card_eq_fintype_card]
  exact h2

open Boolean
omit [DecidableEq V] in
open Classical in
/-- The `2`-space above `Span{x}` containing a given `y ∉ {0, x}` is `Span{x,y}`, and it is
the only one: `∑_{P ⊇ Span{x}} [y ∈ P]·g(P) = g(Span{x,y})`. -/
theorem sum_planes_above_indicator {x y : V} (hx : x ≠ 0) (hy0 : y ≠ 0) (hyx : y ≠ x)
    (g : GrVertex 2 V → ℝ) :
    ∑ P ∈ grSlice 2 (Submodule.span F2 ({x} : Set V)) ⊤,
        (if y ∈ (P : Submodule F2 V) then g P else 0)
      = g ⟨Submodule.span F2 ({x, y} : Set V),
          (finrank_span_pair_eq_two_iff hy0).mpr ⟨hx, fun h => hyx h.symm⟩⟩ := by
  classical
  set Pxy : GrVertex 2 V := ⟨Submodule.span F2 ({x, y} : Set V),
    (finrank_span_pair_eq_two_iff hy0).mpr ⟨hx, fun h => hyx h.symm⟩⟩ with hPxy
  have hmemx : Submodule.span F2 ({x} : Set V) ≤ (Pxy : Submodule F2 V) := by
    rw [hPxy]
    exact Submodule.span_mono (by simp)
  have hPmem : Pxy ∈ grSlice 2 (Submodule.span F2 ({x} : Set V)) ⊤ :=
    mem_grSlice.mpr ⟨hmemx, le_top⟩
  have hyPxy : y ∈ (Pxy : Submodule F2 V) := by
    rw [hPxy]
    exact Submodule.subset_span (by simp)
  refine Finset.sum_eq_single_of_mem Pxy hPmem ?_ |>.trans (ite_eq_left hyPxy)
  intro P hP hne
  refine ite_eq_right fun hyP => hne ?_
  -- `Span{x,y} ≤ P` and both are planes, so they coincide.
  have hxP : Submodule.span F2 ({x} : Set V) ≤ (P : Submodule F2 V) :=
    (mem_grSlice.mp hP).1
  have hle : (Pxy : Submodule F2 V) ≤ (P : Submodule F2 V) := by
    rw [hPxy]
    refine Submodule.span_le.mpr ?_
    rintro w (rfl | rfl)
    · exact hxP (Submodule.subset_span (by simp))
    · exact hyP
  exact Subtype.ext (Submodule.eq_of_le_of_finrank_eq hle (by rw [P.2, Pxy.2])).symm

open Boolean
open Classical in
/-- **TR17-094 Claim 7.2**, item 1.  `E_y[f_{≈2}(x,y)] = 0`.

At `x = 0` this is `∑_{L₁} (μ_{L₁,in}(F) - μ(F)) = 0`.  At `x ≠ 0`, writing
`h(L₁) = μ_{L₁,in}(F) - μ(F)` and `L₁ˣ = Span{x}`, the two degenerate points `y ∈ {0, x}`
contribute `-2h(L₁ˣ)`, and each plane `P ⊇ L₁ˣ` is hit by exactly two of the remaining `y`
(the two points of `P` outside `{0, x}`), so the rest contributes
`2 ∑_{P ⊇ L₁ˣ} f_{≈2}(P)`.  Definition 2.23 splits that as

`∑_{P} (μ_{P,in}(F) - μ) - ∑_P ∑_{L₁ ⊆ P} h(L₁) = N·h(L₁ˣ) - (N-1)·h(L₁ˣ) = h(L₁ˣ)`,

the first sum by Claim 2.7 and the second by `sum_grSlice_levelLift_of_sum_eq_zero` at
`ℓ = 2` (where `[k-2, 0] = 1`). -/
theorem fApprox2_avg_eq_zero (hell : 2 ≤ ell) (hk : ell < Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) (x : V) :
    Probability.avg (fun y : V => fApprox2 ell F x y) = 0 := by
  classical
  set h : GrVertex 1 V → ℝ := fun L1 => zoomIn ell (L1 : Submodule F2 V) F - grMu F with hhdef
  have hzero : ∑ L1 : GrVertex 1 V, h L1 = 0 :=
    sum_zoomIn_sub_grMu_eq_zero (by omega) hk F
  have hsum0 : ∑ y : V, fApprox2 ell F x y = 0 := by
    by_cases hx : x = 0
    · subst hx
      have heq : ∀ y : V, fApprox2 ell F 0 y = pointFun (fun L1 => -h L1) y := by
        intro y
        unfold fApprox2 pointFun
        rw [dite_eq_left rfl]
        by_cases hy : y = 0
        · rw [ite_eq_left hy, dite_eq_left hy]
        · rw [ite_eq_right hy, dite_eq_right hy, hhdef]
          ring
      rw [Finset.sum_congr rfl fun y _ => heq y, sum_pointFun,
        Finset.sum_neg_distrib, hzero, neg_zero]
    · -- The two degenerate points.
      set L1x : GrVertex 1 V := ⟨Submodule.span F2 ({x} : Set V), finrank_span_singleton hx⟩
        with hL1x
      set T : Finset (GrVertex 2 V) :=
        grSlice 2 (Submodule.span F2 ({x} : Set V)) ⊤ with hT
      set S : Finset V := Finset.univ.filter (fun y : V => y ≠ 0 ∧ y ≠ x) with hS
      have hdeg : ∀ y : V, (y = 0 ∨ y = x) → fApprox2 ell F x y = -h L1x := by
        intro y hy
        unfold fApprox2
        rw [dite_eq_right hx, dite_eq_left hy, hhdef, hL1x]
        ring
      have hmain : ∀ y ∈ S, fApprox2 ell F x y
          = ∑ P ∈ T, (if y ∈ (P : Submodule F2 V) then fApprox ell F 2 P else 0) := by
        intro y hy
        obtain ⟨hy0, hyx⟩ := (Finset.mem_filter.mp hy).2
        rw [hT, sum_planes_above_indicator hx hy0 hyx]
        unfold fApprox2
        rw [dite_eq_right hx, dite_eq_right (show ¬(y = 0 ∨ y = x) from fun hc => hc.elim hy0 hyx),
          dite_eq_left ((finrank_span_pair_eq_two_iff hy0).mpr ⟨hx, fun hc => hyx hc.symm⟩)]
      -- Split `V` into `{0, x}` and `S`.
      have hsplit : ∑ y : V, fApprox2 ell F x y
          = (fApprox2 ell F x 0 + fApprox2 ell F x x) + ∑ y ∈ S, fApprox2 ell F x y := by
        have hpair : ({0, x} : Finset V).sum (fun y => fApprox2 ell F x y)
            = fApprox2 ell F x 0 + fApprox2 ell F x x :=
          Finset.sum_pair (Ne.symm hx)
        have hSc : S = (Finset.univ : Finset V) \ ({0, x} : Finset V) := by
          ext y
          simp only [hS, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          tauto
        rw [hSc, ← hpair, Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]
        ring
      -- Swap the double sum and count the fibres.
      have hswap : ∑ y ∈ S, fApprox2 ell F x y = ∑ P ∈ T, 2 * fApprox ell F 2 P := by
        rw [Finset.sum_congr rfl hmain, Finset.sum_comm]
        refine Finset.sum_congr rfl fun P hP => ?_
        have hcnt : (S.filter (fun y : V => y ∈ (P : Submodule F2 V))).card = 2 := by
          have hxP : x ∈ (P : Submodule F2 V) :=
            (mem_grSlice.mp (hT ▸ hP)).1 (Submodule.subset_span (by simp))
          have hset : S.filter (fun y : V => y ∈ (P : Submodule F2 V))
              = (Finset.univ.filter (fun y : V => y ∈ (P : Submodule F2 V)))
                \ ({0, x} : Finset V) := by
            ext y
            simp only [hS, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton]
            tauto
          have hsub : ({0, x} : Finset V)
              ⊆ Finset.univ.filter (fun y : V => y ∈ (P : Submodule F2 V)) := by
            intro y hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases hy with rfl | rfl
            · exact Submodule.zero_mem _
            · exact hxP
          rw [hset, Finset.card_sdiff, card_filter_mem_plane,
            Finset.inter_eq_left.mpr hsub, Finset.card_pair (Ne.symm hx)]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt]
        norm_num
      -- `∑_{P ⊇ L₁ˣ} f_{≈2}(P) = h(L₁ˣ)`.
      have hL1xc : (L1x : Submodule F2 V) = Submodule.span F2 ({x} : Set V) := rfl
      have hhL : h L1x = zoomIn ell (Submodule.span F2 ({x} : Set V)) F - grMu F := rfl
      have hTc : T = grSlice 2 (L1x : Submodule F2 V) ⊤ := by rw [hT, hL1xc]
      have hplanes : ∑ P ∈ T, fApprox ell F 2 P = h L1x := by
        have hexp : ∀ P ∈ T, fApprox ell F 2 P
            = (zoomIn ell (P : Submodule F2 V) F - grMu F) - levelLift 1 2 h P :=
          fun P _ => fApprox_two F P
        have hlift : ∑ P ∈ T, levelLift 1 2 h P
            = ((gauss2 (Module.finrank F2 V - 1) 1 : ℝ) - 1) * h L1x := by
          rw [hTc, sum_grSlice_levelLift_of_sum_eq_zero (V := V) (ell := 2)
            (by omega) h hzero L1x]
          norm_num
        have hcard : (T.card : ℝ) = (gauss2 (Module.finrank F2 V - 1) 1 : ℝ) := by
          rw [hTc]
          exact_mod_cast congrArg (fun n : ℕ => (n : ℝ))
            (card_grSlice_above_line (V := V) (ell := 2) (by omega) L1x)
        have h27 : Probability.avgOn T (fun P : GrVertex 2 V => zoomIn ell (P : Submodule F2 V) F)
            = zoomIn ell (Submodule.span F2 ({x} : Set V)) F := by
          rw [hT]
          exact claim27 (V := V) (ell := ell) 2 (Submodule.span F2 ({x} : Set V)) F
            (by rw [finrank_span_singleton hx]; omega) hell
        have hzoom : ∑ P ∈ T, (zoomIn ell (P : Submodule F2 V) F - grMu F)
            = (gauss2 (Module.finrank F2 V - 1) 1 : ℝ) * h L1x := by
          rw [Finset.sum_sub_distrib, sum_eq_card_mul_avgOn T
            (fun P : GrVertex 2 V => zoomIn ell (P : Submodule F2 V) F), h27,
            Finset.sum_const, nsmul_eq_mul, hcard, hhL]
          ring
        rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, hlift, hzoom]
        ring
      rw [hsplit, hdeg 0 (Or.inl rfl), hdeg x (Or.inr rfl), hswap, ← Finset.mul_sum,
        hplanes]
      ring
  unfold Probability.avg
  rw [hsum0, zero_div]

/-- **TR17-094 Claim 7.2**, items 1–3: `E_y[f_{≈2}(x,y)] = 0`,
`f_{≈2}(x,y) = f_{≈2}(x, x+y)`, and `f_{≈2}(x,y) = f_{≈2}(y,x)`.

Items 2 and 3 are `fApprox2_add` and `fApprox2_comm`, unconditional.  Item 1 is
`fApprox2_avg_eq_zero`, which needs `2 ≤ ℓ < k` — at `ℓ < 2` the zoom-in of a plane is an
average over the empty slice and the identity fails. -/
theorem claim72 (hell : 2 ≤ ell) (hk : ell < Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) :
    (∀ x : V, Probability.avg (fun y : V => fApprox2 ell F x y) = 0) ∧
    (∀ x y : V, fApprox2 ell F x y = fApprox2 ell F x (x + y)) ∧
    (∀ x y : V, fApprox2 ell F x y = fApprox2 ell F y x) :=
  ⟨fApprox2_avg_eq_zero hell hk F, fApprox2_add F, fApprox2_comm F⟩

/-- The two-variable Fourier coefficient `ĝ(φ₁, φ₂) = E_{x,y}[g(x,y) χ_{φ₁}(x) χ_{φ₂}(y)]` of
`g : V → V → ℝ`, where `χ_φ = (-1)^φ`; at `g = f_{≈2}` this is `f̂_{≈2}(φ₁, φ₂)` of §7.1. -/
def fourierCoeff2 (g : V → V → ℝ) (φ₁ φ₂ : V →ₗ[F2] F2) : ℝ :=
  Probability.avg fun p : V × V => g p.1 p.2 * f2Sign (φ₁ p.1) * f2Sign (φ₂ p.2)

/-- **TR17-094 Claim 7.3**.  `f̂_{≈2}(φ, 0) = 0`,
`f̂_{≈2}(φ₁, φ₂) = f̂_{≈2}(φ₁, φ₁ + φ₂)`, and `f̂_{≈2}(φ₁, φ₂) = f̂_{≈2}(φ₂, φ₁)`. -/
theorem claim73 (hell : 2 ≤ ell) (hk : ell < Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) :
    (∀ φ : V →ₗ[F2] F2, fourierCoeff2 (fApprox2 ell F) φ 0 = 0) ∧
    (∀ φ₁ φ₂ : V →ₗ[F2] F2,
      fourierCoeff2 (fApprox2 ell F) φ₁ φ₂ = fourierCoeff2 (fApprox2 ell F) φ₁ (φ₁ + φ₂)) ∧
    (∀ φ₁ φ₂ : V →ₗ[F2] F2,
      fourierCoeff2 (fApprox2 ell F) φ₁ φ₂ = fourierCoeff2 (fApprox2 ell F) φ₂ φ₁) := by
  classical
  obtain ⟨havg, hshift, hsymm⟩ := claim72 (V := V) (ell := ell) hell hk F
  set g : V → V → ℝ := fApprox2 ell F with hgdef
  have hNne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- (3)  Symmetry, from `g x y = g y x` and the swap `(x, y) ↦ (y, x)`.
  have h3 : ∀ φ₁ φ₂ : V →ₗ[F2] F2, fourierCoeff2 g φ₁ φ₂ = fourierCoeff2 g φ₂ φ₁ := by
    intro φ₁ φ₂
    unfold fourierCoeff2 Probability.avg
    congr 1
    rw [← Equiv.sum_comp (Equiv.prodComm V V)
      (fun p : V × V => g p.1 p.2 * f2Sign (φ₂ p.1) * f2Sign (φ₁ p.2))]
    refine Finset.sum_congr rfl fun p _ => ?_
    show g p.1 p.2 * f2Sign (φ₁ p.1) * f2Sign (φ₂ p.2)
      = g p.2 p.1 * f2Sign (φ₂ p.2) * f2Sign (φ₁ p.1)
    rw [hsymm p.1 p.2]
    ring
  -- (2′)  The shift `(x, y) ↦ (x, x + y)`, an involution over `F₂`.
  have hself : ∀ z : V, z + z = 0 := fun z => by
    have h : (2 : F2) • z = z + z := two_smul F2 z
    rw [show (2 : F2) = 0 by decide, zero_smul] at h
    exact h.symm
  have hinv : Function.Involutive (fun p : V × V => (p.1, p.1 + p.2)) := by
    intro p
    have h : p.1 + (p.1 + p.2) = p.2 := by rw [← add_assoc, hself p.1, zero_add]
    simp only [h]
  have h2' : ∀ φ₁ φ₂ : V →ₗ[F2] F2,
      fourierCoeff2 g φ₁ φ₂ = fourierCoeff2 g (φ₁ + φ₂) φ₂ := by
    intro φ₁ φ₂
    unfold fourierCoeff2 Probability.avg
    congr 1
    rw [← Equiv.sum_comp (hinv.toPerm _)
      (fun p : V × V => g p.1 p.2 * f2Sign ((φ₁ + φ₂) p.1) * f2Sign (φ₂ p.2))]
    refine Finset.sum_congr rfl fun p _ => ?_
    show g p.1 p.2 * f2Sign (φ₁ p.1) * f2Sign (φ₂ p.2)
      = g p.1 (p.1 + p.2) * f2Sign ((φ₁ + φ₂) p.1) * f2Sign (φ₂ (p.1 + p.2))
    rw [← hshift p.1 p.2, LinearMap.add_apply, f2Sign_add, map_add, f2Sign_add]
    have hsq : f2Sign (φ₂ p.1) * f2Sign (φ₂ p.1) = 1 := by
      have h := f2Sign_sq (φ₂ p.1)
      rw [sq] at h
      exact h
    calc g p.1 p.2 * f2Sign (φ₁ p.1) * f2Sign (φ₂ p.2)
        = (f2Sign (φ₂ p.1) * f2Sign (φ₂ p.1))
            * (g p.1 p.2 * f2Sign (φ₁ p.1) * f2Sign (φ₂ p.2)) := by
          rw [hsq, one_mul]
      _ = g p.1 p.2 * (f2Sign (φ₁ p.1) * f2Sign (φ₂ p.1))
            * (f2Sign (φ₂ p.1) * f2Sign (φ₂ p.2)) := by ring
  -- (1)  `f̂(φ, 0) = 0`, because `χ_0 ≡ 1` and every inner sum vanishes.
  have h1 : ∀ φ : V →ₗ[F2] F2, fourierCoeff2 g φ 0 = 0 := by
    intro φ
    unfold fourierCoeff2 Probability.avg
    rw [div_eq_zero_iff]
    refine Or.inl ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hy : ∀ y : V, g x y * f2Sign (φ x) * f2Sign ((0 : V →ₗ[F2] F2) y)
        = f2Sign (φ x) * g x y := by
      intro y
      simp only [LinearMap.zero_apply, f2Sign_zero, mul_one]
      ring
    rw [Finset.sum_congr rfl fun y _ => hy y, ← Finset.mul_sum]
    have hz : ∑ y : V, g x y = 0 := by
      have h := havg x
      unfold Probability.avg at h
      rcases div_eq_zero_iff.mp h with h' | h'
      · exact h'
      · exact absurd h' hNne
    rw [hz, mul_zero]
  refine ⟨h1, ?_, h3⟩
  intro φ₁ φ₂
  calc fourierCoeff2 g φ₁ φ₂
      = fourierCoeff2 g φ₂ φ₁ := h3 φ₁ φ₂
    _ = fourierCoeff2 g (φ₂ + φ₁) φ₁ := h2' φ₂ φ₁
    _ = fourierCoeff2 g φ₁ (φ₂ + φ₁) := h3 _ _
    _ = fourierCoeff2 g φ₁ (φ₁ + φ₂) := by rw [add_comm φ₂ φ₁]

/-! ### Appendix E.1, step one: `f̂_{≈2}` is an average over the off-hyperplane quadrant

Appendix E.1 splits `f̂_{≈2}(S₁, S₂)` into its four sign quadrants and uses Claim 7.2 to cancel
three of them.  Written multiplicatively, that is `fourierCoeff_of_sum_eq_zero` applied once
in each variable: a mean-zero function paired against `χ_φ` is `-2` times its sum off `ker φ`.
-/

omit [DecidableEq V] in
/-- **The proof of Lemma 4.2, as a plain sum.**  For a mean-zero `u`,
`∑ u·χ_φ = -2 ∑_{x ∉ ker φ} u`.  This is `fourierCoeff_of_sum_eq_zero` with the `2^k`
cleared. -/
theorem sum_mul_f2Sign_of_sum_eq_zero {u : V → ℝ} (hsum : ∑ x : V, u x = 0)
    (φ : V →ₗ[F2] F2) :
    ∑ x : V, u x * f2Sign (φ x)
      = -2 * ∑ x ∈ Finset.univ.filter (fun x : V => φ x ≠ 0), u x := by
  classical
  have hNne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := fourierCoeff_of_sum_eq_zero hsum φ
  rw [fourierCoeff, Probability.avg] at h
  field_simp at h
  linarith [h]

/-- `f_{≈2}` has mean zero in its second variable — Claim 7.2, item 1, as a plain sum. -/
theorem sum_fApprox2_right (hell : 2 ≤ ell) (hk : ell < Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) (x : V) : ∑ y : V, fApprox2 ell F x y = 0 := by
  have hNne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := (claim72 (V := V) (ell := ell) hell hk F).1 x
  unfold Probability.avg at h
  rcases div_eq_zero_iff.mp h with h' | h'
  · exact h'
  · exact absurd h' hNne

/-- `f_{≈2}` has mean zero in its first variable too, by the symmetry of Claim 7.2. -/
theorem sum_fApprox2_left (hell : 2 ≤ ell) (hk : ell < Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) (y : V) : ∑ x : V, fApprox2 ell F x y = 0 := by
  rw [Finset.sum_congr rfl fun x _ => (claim72 (V := V) (ell := ell) hell hk F).2.2 x y]
  exact sum_fApprox2_right hell hk F y

open Boolean
open Classical in
/-- **TR17-094, the first step of Appendix E.1.**

`f̂_{≈2}(φ₁, φ₂)` is `4/2^{2k}` times the sum of `f_{≈2}` over the quadrant
`U = {(x, y) : x ∉ W_{φ₁}, y ∉ W_{φ₂}}` — equivalently, `f̂_{≈2}(φ₁, φ₂)` is the *average* of
`f_{≈2}` over `U`, since `|U| = 2^{2k}/4`.

The paper cancels three of the four sign quadrants against each other using Claim 7.2's
mean-zero item; here the same cancellation is done one variable at a time with
`sum_mul_f2Sign_of_sum_eq_zero`, which is exactly the computation in the proof of Lemma 4.2.
The inner application needs mean-zero in `y` for each fixed `x`, and the outer one needs the
sum over `x` of the inner sums to vanish, which is mean-zero in `x`. -/
theorem fourierCoeff2_eq_sum_off (hell : 2 ≤ ell) (hk : ell < Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) (φ₁ φ₂ : V →ₗ[F2] F2) :
    fourierCoeff2 (fApprox2 ell F) φ₁ φ₂
      = 4 * (∑ x ∈ Finset.univ.filter (fun x : V => φ₁ x ≠ 0),
              ∑ y ∈ Finset.univ.filter (fun y : V => φ₂ y ≠ 0), fApprox2 ell F x y)
          / ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) := by
  classical
  set g : V → V → ℝ := fApprox2 ell F with hgdef
  -- The inner sum, once the `y`-character has been resolved.
  have hinner : ∀ x : V, ∑ y : V, g x y * f2Sign (φ₂ y)
      = -2 * ∑ y ∈ Finset.univ.filter (fun y : V => φ₂ y ≠ 0), g x y := fun x =>
    sum_mul_f2Sign_of_sum_eq_zero (sum_fApprox2_right hell hk F x) φ₂
  -- The outer function is mean-zero, by mean-zero in the first variable.
  have houter : ∑ x : V, (∑ y ∈ Finset.univ.filter (fun y : V => φ₂ y ≠ 0), g x y) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun y _ => sum_fApprox2_left hell hk F y
  have hstep : ∑ x : V, ∑ y : V, g x y * f2Sign (φ₁ x) * f2Sign (φ₂ y)
      = 4 * ∑ x ∈ Finset.univ.filter (fun x : V => φ₁ x ≠ 0),
              ∑ y ∈ Finset.univ.filter (fun y : V => φ₂ y ≠ 0), g x y := by
    have hx : ∀ x : V, (∑ y : V, g x y * f2Sign (φ₁ x) * f2Sign (φ₂ y))
        = (-2 * ∑ y ∈ Finset.univ.filter (fun y : V => φ₂ y ≠ 0), g x y)
            * f2Sign (φ₁ x) := by
      intro x
      rw [← hinner x, Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [Finset.sum_congr rfl fun x _ => hx x]
    have hpull : ∀ x : V, (-2 * ∑ y ∈ Finset.univ.filter (fun y : V => φ₂ y ≠ 0), g x y)
        * f2Sign (φ₁ x)
        = -2 * ((∑ y ∈ Finset.univ.filter (fun y : V => φ₂ y ≠ 0), g x y)
            * f2Sign (φ₁ x)) := fun x => by ring
    rw [Finset.sum_congr rfl fun x _ => hpull x, ← Finset.mul_sum,
      sum_mul_f2Sign_of_sum_eq_zero houter φ₁]
    ring
  unfold fourierCoeff2 Probability.avg
  rw [Fintype.sum_prod_type, hstep, Fintype.card_prod]
  push_cast
  ring

omit [Fintype V] [DecidableEq V] in
/-- A pair spans a plane exactly when it is non-degenerate. -/
theorem finrank_span_pair_eq_two_iff' {x y : V} :
    Module.finrank F2 (Submodule.span F2 ({x, y} : Set V)) = 2 ↔ y ≠ 0 ∧ x ≠ 0 ∧ x ≠ y := by
  constructor
  · intro h
    by_cases hy : y = 0
    · exfalso
      subst hy
      rw [Set.insert_eq, Submodule.span_union, Submodule.span_zero_singleton,
        sup_bot_eq] at h
      by_cases hx : x = 0
      · rw [hx, Submodule.span_zero_singleton] at h
        simp at h
      · rw [finrank_span_singleton hx] at h
        omega
    · exact ⟨hy, (finrank_span_pair_eq_two_iff hy).mp h⟩
  · rintro ⟨hy, hx, hxy⟩
    exact (finrank_span_pair_eq_two_iff hy).mpr ⟨hx, hxy⟩

/-! ### Appendix E.1, step two: `f_{≈2}` off the diagonal

Appendix E.1 replaces `f_{≈2}(x, y)` on the quadrant by
`μ_{Span(x,y),in} - μ_{Span(x),in} - μ_{Span(y),in} - μ_{Span(x+y),in} + 2μ`, which is exact
whenever `x, y` are independent — over `F₂` that is `x ≠ y` with both nonzero.
-/

omit [Fintype V] [DecidableEq V] in
/-- Over `F₂` a nonzero vector is determined by the line it spans. -/
theorem span_singleton_inj_f2 {a b : V} (hb : b ≠ 0)
    (h : Submodule.span F2 ({a} : Set V) = Submodule.span F2 ({b} : Set V)) : a = b := by
  have hbmem : b ∈ Submodule.span F2 ({a} : Set V) := by
    rw [h]
    exact Submodule.subset_span (by simp)
  rw [Submodule.mem_span_singleton] at hbmem
  obtain ⟨t, ht⟩ := hbmem
  rcases (by decide : ∀ y : F2, y = 0 ∨ y = 1) t with h' | h'
  · rw [h', zero_smul] at ht
    exact absurd ht.symm hb
  · rw [h', one_smul] at ht
    exact ht

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The three lines of a plane.**  `Span{x, y}` contains exactly the lines `Span{x}`,
`Span{y}` and `Span{x+y}` — the `[2 1] = 3` of `card_subVertices` — so a sum over
`subVertices 1` is a sum of three named terms. -/
theorem sum_subVertices_one_plane {x y : V} (L2 : GrVertex 2 V)
    (hL2 : (L2 : Submodule F2 V) = Submodule.span F2 ({x, y} : Set V))
    (Lx Ly Lz : GrVertex 1 V)
    (hLx : (Lx : Submodule F2 V) = Submodule.span F2 ({x} : Set V))
    (hLy : (Ly : Submodule F2 V) = Submodule.span F2 ({y} : Set V))
    (hLz : (Lz : Submodule F2 V) = Submodule.span F2 ({x + y} : Set V))
    (h : GrVertex 1 V → ℝ) :
    ∑ L1 ∈ subVertices 1 L2, h L1 = h Lx + h Ly + h Lz := by
  classical
  have h2 : Module.finrank F2 (Submodule.span F2 ({x, y} : Set V)) = 2 := hL2 ▸ L2.2
  obtain ⟨hy0, hx0, hxy⟩ := finrank_span_pair_eq_two_iff'.mp h2
  have hz0 : x + y ≠ 0 := fun hc => hxy ((add_eq_zero_iff_eq_f2 x y).mp hc).symm
  have hxz : x ≠ x + y := by
    intro hc
    apply hy0
    have hstep : x + x = x + (x + y) := by rw [← hc]
    rw [add_self_eq_zero_f2, ← add_assoc, add_self_eq_zero_f2, zero_add] at hstep
    exact hstep.symm
  have hyz : y ≠ x + y := by
    intro hc
    apply hx0
    have hstep : y + y = y + (x + y) := by rw [← hc]
    rw [add_self_eq_zero_f2, show y + (x + y) = x from by
      rw [add_comm x y, ← add_assoc, add_self_eq_zero_f2, zero_add]] at hstep
    exact hstep.symm
  -- The three lines are distinct.
  have hne1 : Lx ≠ Ly := fun hc => hxy (span_singleton_inj_f2 hy0 (by rw [← hLx, ← hLy, hc]))
  have hne2 : Lx ≠ Lz := fun hc => hxz (span_singleton_inj_f2 hz0 (by rw [← hLx, ← hLz, hc]))
  have hne3 : Ly ≠ Lz := fun hc => hyz (span_singleton_inj_f2 hz0 (by rw [← hLy, ← hLz, hc]))
  -- and they lie in the plane.
  have hmem : ({Lx, Ly, Lz} : Finset (GrVertex 1 V)) ⊆ subVertices 1 L2 := by
    intro L hL
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    refine mem_subVertices.mpr ?_
    rw [hL2]
    rcases hL with h' | h' | h'
    · rw [h', hLx, Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span (by simp)
    · rw [h', hLy, Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span (by simp)
    · rw [h', hLz, Submodule.span_le, Set.singleton_subset_iff]
      exact add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  have hcard3 : ({Lx, Ly, Lz} : Finset (GrVertex 1 V)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
      Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
  have heq : ({Lx, Ly, Lz} : Finset (GrVertex 1 V)) = subVertices 1 L2 := by
    refine Finset.eq_of_subset_of_card_le hmem ?_
    rw [hcard3, card_subVertices]
    have hg := gauss2_one_add_one 2
    omega
  rw [← heq, Finset.sum_insert (by simp [hne1, hne2]),
    Finset.sum_insert (by simp [hne3]), Finset.sum_singleton, add_assoc]

open Boolean
open Classical in
/-- **TR17-094 Appendix E.1.**  On an independent pair, `f_{≈2}` is the inclusion–exclusion of the
four zoom-ins.  Over `F₂` independence of `x, y` is exactly `dim Span{x,y} = 2`, i.e. `x ≠ y`
with both nonzero, and the third line of the plane is `Span{x+y}`. -/
theorem fApprox2_of_plane (F : GrVertex ell V → ℝ) {x y : V}
    (h2 : Module.finrank F2 (Submodule.span F2 ({x, y} : Set V)) = 2) :
    fApprox2 ell F x y
      = zoomIn ell (Submodule.span F2 ({x, y} : Set V)) F
        - zoomIn ell (Submodule.span F2 ({x} : Set V)) F
        - zoomIn ell (Submodule.span F2 ({y} : Set V)) F
        - zoomIn ell (Submodule.span F2 ({x + y} : Set V)) F
        + 2 * grMu F := by
  classical
  obtain ⟨hy0, hx0, hxy⟩ := finrank_span_pair_eq_two_iff'.mp h2
  have hz0 : x + y ≠ 0 := fun hc => hxy ((add_eq_zero_iff_eq_f2 x y).mp hc).symm
  set L2 : GrVertex 2 V := ⟨Submodule.span F2 ({x, y} : Set V), h2⟩ with hL2def
  have hbranch : fApprox2 ell F x y = fApprox ell F 2 L2 := by
    rw [hL2def]
    unfold fApprox2
    rw [dite_eq_right hx0, dite_eq_right (by
      rintro (h | h)
      · exact hy0 h
      · exact hxy h.symm), dite_eq_left h2]
  rw [hbranch, fApprox_two,
    sum_subVertices_one_plane (x := x) (y := y) L2 rfl
      ⟨Submodule.span F2 ({x} : Set V), finrank_span_singleton (K := F2) hx0⟩
      ⟨Submodule.span F2 ({y} : Set V), finrank_span_singleton (K := F2) hy0⟩
      ⟨Submodule.span F2 ({x + y} : Set V), finrank_span_singleton (K := F2) hz0⟩
      rfl rfl rfl
      (fun L1 => zoomIn ell (L1 : Submodule F2 V) F - grMu F)]
  show zoomIn ell (Submodule.span F2 ({x, y} : Set V)) F - grMu F
      - ((zoomIn ell (Submodule.span F2 ({x} : Set V)) F - grMu F)
        + (zoomIn ell (Submodule.span F2 ({y} : Set V)) F - grMu F)
        + (zoomIn ell (Submodule.span F2 ({x + y} : Set V)) F - grMu F)) = _
  ring

/-- The inclusion–exclusion expression Appendix E.1 substitutes for `f_{≈2}` on independent
pairs: `μ_{Span(x,y),in} - μ_{Span(x),in} - μ_{Span(y),in} - μ_{Span(x+y),in} + 2μ`. -/
def planeIE (ell : ℕ) (F : GrVertex ell V → ℝ) (x y : V) : ℝ :=
  zoomIn ell (Submodule.span F2 ({x, y} : Set V)) F
    - zoomIn ell (Submodule.span F2 ({x} : Set V)) F
    - zoomIn ell (Submodule.span F2 ({y} : Set V)) F
    - zoomIn ell (Submodule.span F2 ({x + y} : Set V)) F
    + 2 * grMu F

/-- `|f_{≈2}(x, y)| ≤ 2‖F‖_∞` on the degenerate branches, where it is `μ - μ_{Span(·),in}`. -/
theorem abs_fApprox2_degenerate_le (F : GrVertex ell V → ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ L, |F L| ≤ M) (x : V) : |fApprox2 ell F x x| ≤ 2 * M := by
  classical
  have hmu : |grMu F| ≤ M := by
    rw [← zoomAvg_bot_top F]
    exact abs_zoomAvg_le hM0 hM
  have hbnd : ∀ Q : Submodule F2 V, |zoomIn ell Q F| ≤ M := fun Q => abs_zoomIn_le hM0 hM
  unfold fApprox2
  by_cases hx : x = 0
  · rw [dite_eq_left hx, ite_eq_left hx]
    simpa using hM0
  · rw [dite_eq_right hx, dite_eq_left (Or.inr rfl)]
    exact le_trans (abs_sub _ _) (by linarith [hmu, hbnd (Submodule.span F2 ({x} : Set V))])

omit [DecidableEq V] in
/-- `|planeIE| ≤ 6‖F‖_∞`: four zoom-ins and twice the mean. -/
theorem abs_planeIE_le (F : GrVertex ell V → ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ L, |F L| ≤ M) (x y : V) : |planeIE ell F x y| ≤ 6 * M := by
  have hmu : |grMu F| ≤ M := by
    rw [← zoomAvg_bot_top F]
    exact abs_zoomAvg_le hM0 hM
  have hbnd : ∀ Q : Submodule F2 V, |zoomIn ell Q F| ≤ M := fun Q => abs_zoomIn_le hM0 hM
  unfold planeIE
  have h1 := hbnd (Submodule.span F2 ({x, y} : Set V))
  have h2 := hbnd (Submodule.span F2 ({x} : Set V))
  have h3 := hbnd (Submodule.span F2 ({y} : Set V))
  have h4 := hbnd (Submodule.span F2 ({x + y} : Set V))
  rw [abs_le] at h1 h2 h3 h4 hmu ⊢
  constructor <;> linarith

/-- **Off the diagonal, `f_{≈2}` *is* `planeIE`**: the inclusion–exclusion step of
Appendix E.1, with the error term made explicit by naming what it corrects.  Over `F₂` a pair
of nonzero vectors is independent exactly when it is not the diagonal. -/
theorem fApprox2_eq_planeIE (F : GrVertex ell V → ℝ) {x y : V} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ≠ y) : fApprox2 ell F x y = planeIE ell F x y :=
  fApprox2_of_plane F (finrank_span_pair_eq_two_iff'.mpr ⟨hy, hx, hxy⟩)

open Boolean
open Classical in
/-- **TR17-094 Appendix E.1, the `O(2^{-k}‖F‖_∞)` step.**  Replacing `f_{≈2}` by `planeIE` inside
the quadrant `U = {x ∉ ker φ₁, y ∉ ker φ₂}` costs at most `32‖F‖_∞/2^k`: the two agree except
on the diagonal `x = y`, which contributes at most `8‖F‖_∞` per `x`. -/
theorem abs_fourierCoeff2_sub_quadrant_le (hell : 2 ≤ ell) (hk : ell < Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ L, |F L| ≤ M)
    (φ₁ φ₂ : V →ₗ[F2] F2) :
    |fourierCoeff2 (fApprox2 ell F) φ₁ φ₂
        - 4 * (∑ x ∈ Finset.univ.filter (fun x : V => φ₁ x ≠ 0),
                ∑ y ∈ Finset.univ.filter (fun y : V => φ₂ y ≠ 0), planeIE ell F x y)
            / ((Fintype.card V : ℝ) * (Fintype.card V : ℝ))|
      ≤ 32 * M / (Fintype.card V : ℝ) := by
  classical
  set A : Finset V := Finset.univ.filter (fun x : V => φ₁ x ≠ 0) with hAdef
  set B : Finset V := Finset.univ.filter (fun y : V => φ₂ y ≠ 0) with hBdef
  set d : V → V → ℝ := fun x y => fApprox2 ell F x y - planeIE ell F x y with hddef
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hAne : ∀ x ∈ A, x ≠ 0 := by
    intro x hx hc
    exact (Finset.mem_filter.mp hx).2 (by rw [hc, map_zero])
  have hBne : ∀ y ∈ B, y ≠ 0 := by
    intro y hy hc
    exact (Finset.mem_filter.mp hy).2 (by rw [hc, map_zero])
  -- The two agree off the diagonal.
  have hoff : ∀ x ∈ A, ∀ y ∈ B, y ≠ x → d x y = 0 := by
    intro x hx y hy hne
    rw [hddef]
    simp only [sub_eq_zero]
    exact fApprox2_eq_planeIE F (hAne x hx) (hBne y hy) (Ne.symm hne)
  -- so each inner sum is one diagonal term at most.
  have hinner : ∀ x ∈ A, |∑ y ∈ B, d x y| ≤ 8 * M := by
    intro x hx
    by_cases hxB : x ∈ B
    · rw [Finset.sum_eq_single_of_mem x hxB (fun y hy hne => hoff x hx y hy hne)]
      exact le_trans (abs_sub _ _)
        (by linarith [abs_fApprox2_degenerate_le F hM0 hM x, abs_planeIE_le F hM0 hM x x])
    · rw [Finset.sum_eq_zero fun y hy => hoff x hx y hy (fun hc => hxB (hc ▸ hy))]
      simpa using hM0
  have hsum : |∑ x ∈ A, ∑ y ∈ B, d x y| ≤ (Fintype.card V : ℝ) * (8 * M) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum hinner) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    have : A.card ≤ Fintype.card V := Finset.card_le_univ A
    exact_mod_cast this
  rw [fourierCoeff2_eq_sum_off hell hk F φ₁ φ₂, ← hAdef, ← hBdef, div_sub_div_same,
    ← mul_sub, ← Finset.sum_sub_distrib]
  have hcongr : ∀ x ∈ A, (∑ y ∈ B, fApprox2 ell F x y) - ∑ y ∈ B, planeIE ell F x y
      = ∑ y ∈ B, d x y := fun x _ => by rw [hddef, Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl hcongr, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),
    abs_of_pos (by positivity : (0:ℝ) < (Fintype.card V : ℝ) * (Fintype.card V : ℝ)),
    div_le_div_iff₀ (by positivity) hVpos]
  nlinarith [hsum, hVpos, hM0, abs_nonneg (∑ x ∈ A, ∑ y ∈ B, d x y)]

open Boolean
open Classical in
/-- **TR17-094 Appendix E.1.**  The single-point term of Appendix E.1: summing `μ_{Span(x),in}`
over `x ∉ ker φ` is `|A|·μ` minus half of `2^k` times the level-one Fourier coefficient.
Lemma 4.2 then rewrites that coefficient as `c₁(k,ℓ)(μ_{ker φ,out} - μ)`. -/
theorem sum_filter_zoomIn_span_singleton (hell : 1 ≤ ell) (hk : ell ≤ Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) (φ : V →ₗ[F2] F2) :
    ∑ x ∈ Finset.univ.filter (fun x : V => φ x ≠ 0),
        zoomIn ell (Submodule.span F2 ({x} : Set V)) F
      = ((Finset.univ.filter (fun x : V => φ x ≠ 0)).card : ℝ) * grMu F
        - ((Fintype.card V : ℝ) / 2) * fourierCoeff (pointFun (fApprox ell F 1)) φ := by
  classical
  have hVne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpt : ∀ x ∈ Finset.univ.filter (fun x : V => φ x ≠ 0),
      zoomIn ell (Submodule.span F2 ({x} : Set V)) F
        = pointFun (fApprox ell F 1) x + grMu F := by
    intro x hx
    have hx0 : x ≠ 0 := fun hc => (Finset.mem_filter.mp hx).2 (by rw [hc, map_zero])
    have hfa : fApprox ell F 1 (⟨Submodule.span F2 ({x} : Set V),
        finrank_span_singleton (K := F2) hx0⟩ : GrVertex 1 V)
        = zoomIn ell (Submodule.span F2 ({x} : Set V)) F - grMu F :=
      fApprox_one F _
    rw [pointFun, dite_eq_right hx0, hfa]
    ring
  have hfc := fourierCoeff_of_sum_eq_zero (sum_pointFun_fApprox_one_eq_zero hell hk F) φ
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hfc]
  field_simp
  ring

open Boolean
open Classical in
/-- **The point-average of the line zoom-ins is `μ`.**  Over `F₂` the map `u ↦ Span{u}` is a
bijection from the nonzero vectors to the lines (`sum_grVertex_one`), so the sum is `μ` — the
`u = 0` term, where `Span{0} = ⊥` — plus `[k 1]·μ` by Claim 2.7 over the lines, and
`[k 1] + 1 = 2^k = |V|`.  This is what makes the `μ_{Span(x+y),in}` term of Appendix E.1
collapse to `μ`. -/
theorem sum_zoomIn_span_singleton (hell : 1 ≤ ell) (hk : ell ≤ Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) :
    ∑ u : V, zoomIn ell (Submodule.span F2 ({u} : Set V)) F
      = (Fintype.card V : ℝ) * grMu F := by
  classical
  have hzero : zoomIn ell (Submodule.span F2 ({(0 : V)} : Set V)) F = grMu F := by
    rw [Submodule.span_zero_singleton, zoomIn_def, zoomAvg_bot_top]
  have hN1 : Fintype.card (GrVertex 1 V) = gauss2 (Module.finrank F2 V) 1 := by
    rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
  have hN1pos : 0 < Fintype.card (GrVertex 1 V) := by
    rw [hN1]
    exact gauss2_pos (by omega)
  have hN1R : (Fintype.card (GrVertex 1 V) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN1pos.ne'
  have hlines := sum_zoomIn_line hell hk F
  -- Split off `u = 0` and re-index the rest by lines.
  have hera : ∑ L1 : GrVertex 1 V, zoomIn ell (L1 : Submodule F2 V) F
      = ∑ u ∈ (Finset.univ : Finset V).erase 0,
          zoomIn ell (Submodule.span F2 ({u} : Set V)) F := by
    rw [sum_grVertex_one (fun L1 : GrVertex 1 V => zoomIn ell (L1 : Submodule F2 V) F),
      ← Finset.sum_erase_add (Finset.univ : Finset V)
        (fun u : V => if h : u = 0 then (0 : ℝ)
          else zoomIn ell (Submodule.span F2 ({u} : Set V)) F) (Finset.mem_univ (0 : V))]
    rw [dite_eq_left rfl, add_zero]
    exact Finset.sum_congr rfl fun u hu => dite_eq_right (Finset.mem_erase.mp hu).1
  have htotal : ∑ u : V, zoomIn ell (Submodule.span F2 ({u} : Set V)) F
      = grMu F + ∑ L1 : GrVertex 1 V, zoomIn ell (L1 : Submodule F2 V) F := by
    rw [hera, ← Finset.sum_erase_add (Finset.univ : Finset V)
      (fun u : V => zoomIn ell (Submodule.span F2 ({u} : Set V)) F) (Finset.mem_univ (0 : V)),
      hzero]
    ring
  have hcardV : (Fintype.card V : ℝ) = (Fintype.card (GrVertex 1 V) : ℝ) + 1 := by
    have hV : Fintype.card V = 2 ^ Module.finrank F2 V := by
      rw [← Nat.card_eq_fintype_card]
      exact card_eq_two_pow_finrank
    have hg := gauss2_one_add_one (Module.finrank F2 V)
    have : Fintype.card V = Fintype.card (GrVertex 1 V) + 1 := by
      rw [hV, hN1]
      omega
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) this
  rw [htotal, hlines, hcardV]
  ring

/-! ### Proposition E.1 proper

Appendix E.1 sets `U = {(x, y) : x ∉ W_{S₁}, y ∉ W_{S₂}}` (no independence condition), and
Proposition E.1 says `x + y` is uniform over `V` for `(x, y)` uniform on `U`.
That is true as printed.  The paper's proof splits on whether `x ∈ W_{S₂}`; the count below
runs the same argument as a translation.
-/

omit [Fintype V] [DecidableEq V] in
/-- **A witness separating two distinct nonzero functionals.**  If `φ₂ ≠ 0` and `φ₁ ≠ φ₂`
there is a `w` with `φ₁ w = 0` and `φ₂ w = 1`, i.e. `ker φ₁ ⊄ ker φ₂`.  Over `F₂` the three
cases are exhaustive because a functional takes only the values `0` and `1`. -/
theorem exists_ker_witness {φ₁ φ₂ : V →ₗ[F2] F2} (h₂ : φ₂ ≠ 0) (hne : φ₁ ≠ φ₂) :
    ∃ w : V, φ₁ w = 0 ∧ φ₂ w = 1 := by
  obtain ⟨v, hv⟩ : ∃ v : V, φ₁ v ≠ φ₂ v := by
    by_contra hc
    push Not at hc
    exact hne (LinearMap.ext hc)
  rcases (by decide : ∀ y : F2, y = 0 ∨ y = 1) (φ₁ v) with h1 | h1
  · refine ⟨v, h1, ?_⟩
    rcases (by decide : ∀ y : F2, y = 0 ∨ y = 1) (φ₂ v) with h2 | h2
    · exact absurd (h1.trans h2.symm) hv
    · exact h2
  · have h2v : φ₂ v = 0 := by
      rcases (by decide : ∀ y : F2, y = 0 ∨ y = 1) (φ₂ v) with h2 | h2
      · exact h2
      · exact absurd (h1.trans h2.symm) hv
    obtain ⟨z, hz⟩ : ∃ z : V, φ₂ z ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h₂ (LinearMap.ext fun x => by rw [hc x]; rfl)
    have hz1 : φ₂ z = 1 := by
      rcases (by decide : ∀ y : F2, y = 0 ∨ y = 1) (φ₂ z) with h | h
      · exact absurd h hz
      · exact h
    rcases (by decide : ∀ y : F2, y = 0 ∨ y = 1) (φ₁ z) with h | h
    · exact ⟨z, h, hz1⟩
    · refine ⟨z + v, ?_, ?_⟩
      · rw [map_add, h, h1]
        decide
      · rw [map_add, hz1, h2v, add_zero]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **Translating along a witness.**  Adding `w` with `φ₁ w = 0`, `φ₂ w = 1` is an involution
of `{x : φ₁ x = 1}` that flips the value of `φ₂`. -/
theorem card_filter_translate {φ₁ φ₂ : V →ₗ[F2] F2} {w : V} (hw1 : φ₁ w = 0) (hw2 : φ₂ w = 1)
    (a : F2) :
    (Finset.univ.filter fun x : V => φ₁ x = 1 ∧ φ₂ x = a).card
      = (Finset.univ.filter fun x : V => φ₁ x = 1 ∧ φ₂ x = a + 1).card := by
  classical
  refine Finset.card_nbij' (fun x => x + w) (fun x => x + w) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx1, hx2⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [map_add, hx1, hw1, add_zero], by rw [map_add, hx2, hw2]⟩
  · intro x hx
    obtain ⟨hx1, hx2⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [map_add, hx1, hw1, add_zero], ?_⟩
    rw [map_add, hx2, hw2, add_assoc]
    simp [add_self_eq_zero_f2]
  · intro x _
    show x + w + w = x
    rw [add_assoc, add_self_eq_zero_f2, add_zero]
  · intro x _
    show x + w + w = x
    rw [add_assoc, add_self_eq_zero_f2, add_zero]

open Boolean
open Classical in
/-- **The fibre of `x + y` over `u`, as a set of `x`'s.**  With `y` determined by `x + y = u`,
the pair condition `φ₁ x = 1 ∧ φ₂ y = 1` becomes `φ₁ x = 1 ∧ φ₂ x = 1 + φ₂ u`. -/
theorem card_fibre_pair_hyperplanes {φ₁ φ₂ : V →ₗ[F2] F2} (u : V) :
    (Finset.univ.filter fun p : V × V =>
        φ₁ p.1 = 1 ∧ φ₂ p.2 = 1 ∧ p.1 + p.2 = u).card
      = (Finset.univ.filter fun x : V => φ₁ x = 1 ∧ φ₂ x = 1 + φ₂ u).card := by
  classical
  refine Finset.card_nbij' (fun p => p.1) (fun x => (x, x + u)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb, hsum⟩ := (Finset.mem_filter.mp hp).2
    have hbu : b = a + u := by
      rw [← hsum, ← add_assoc, add_self_eq_zero_f2, zero_add]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, ?_⟩
    show φ₂ a = 1 + φ₂ u
    rw [hbu, map_add] at hb
    rw [← hb, add_assoc, add_self_eq_zero_f2, add_zero]
  · intro x hx
    obtain ⟨hx1, hx2⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1, ?_, ?_⟩
    · rw [map_add, hx2, add_assoc, add_self_eq_zero_f2, add_zero]
    · rw [← add_assoc, add_self_eq_zero_f2, zero_add]
  · rintro ⟨a, b⟩ hp
    obtain ⟨-, -, hsum⟩ := (Finset.mem_filter.mp hp).2
    have hbu : b = a + u := by
      rw [← hsum, ← add_assoc, add_self_eq_zero_f2, zero_add]
    simp [hbu]
  · intro x _
    rfl

open Boolean
open Classical in
/-- **TR17-094 Proposition E.1**.  For distinct nonzero `φ₁, φ₂` with
`W_i = ker φ_i`, let `U = {(x, y) : x ∉ W₁, y ∉ W₂}`.  Then `x + y` is uniform
over `V` when `(x, y)` is uniform on `U`: every fibre has the same size.

The paper's proof conditions on whether `x ∈ W₂`; here the fibre over `u` is first identified
with `{x : φ₁ x = 1, φ₂ x = 1 + φ₂ u}` (`card_fibre_pair_hyperplanes`), and the two possible
values of `φ₂ u` are matched by translating along a `w ∈ W₁ \ W₂`, which exists exactly
because `φ₁ ≠ φ₂` (`exists_ker_witness`).

The statement is true as printed; note that `U` is not restricted to *independent* pairs.
Over `F₂`, `x ∉ ker φ` is `φ x = 1`. -/
theorem propositionE1 {φ₁ φ₂ : V →ₗ[F2] F2} (h₂ : φ₂ ≠ 0) (hne : φ₁ ≠ φ₂) (u v : V) :
    (Finset.univ.filter fun p : V × V =>
        φ₁ p.1 = 1 ∧ φ₂ p.2 = 1 ∧ p.1 + p.2 = u).card
      = (Finset.univ.filter fun p : V × V =>
        φ₁ p.1 = 1 ∧ φ₂ p.2 = 1 ∧ p.1 + p.2 = v).card := by
  classical
  obtain ⟨w, hw1, hw2⟩ := exists_ker_witness h₂ hne
  rw [card_fibre_pair_hyperplanes u, card_fibre_pair_hyperplanes v]
  rcases (by decide : ∀ y z : F2, y = z ∨ y = z + 1) (1 + φ₂ u) (1 + φ₂ v) with h | h
  · rw [h]
  · rw [h, ← card_filter_translate hw1 hw2]

/-- Over `F₂`, "nonzero" and "equal to `1`" are the same condition. -/
theorem f2_ne_zero_iff_eq_one : ∀ a : F2, a ≠ 0 ↔ a = 1 := by decide

open Boolean
open Classical in
/-- **TR17-094 Appendix E.1.**  Proposition E.1 collapses the `μ_{Span(x+y),in}` term: summed over
the quadrant `U`, it is `|U|·μ`.

Every fibre of `(x, y) ↦ x + y` on `U` has the same size (`propositionE1`), so the sum
refibres as that common size times `∑_u μ_{Span(u),in}`, which is `2^k·μ`
(`sum_zoomIn_span_singleton`); and the common size times `2^k` is `|U|` by counting the
fibres. -/
theorem sum_quadrant_zoomIn_add (hell : 1 ≤ ell) (hk : ell ≤ Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) {φ₁ φ₂ : V →ₗ[F2] F2} (h₂ : φ₂ ≠ 0) (hne : φ₁ ≠ φ₂) :
    ∑ x ∈ Finset.univ.filter (fun x : V => φ₁ x ≠ 0),
        ∑ y ∈ Finset.univ.filter (fun y : V => φ₂ y ≠ 0),
          zoomIn ell (Submodule.span F2 ({x + y} : Set V)) F
      = ((Finset.univ.filter (fun x : V => φ₁ x ≠ 0)).card : ℝ)
          * ((Finset.univ.filter (fun y : V => φ₂ y ≠ 0)).card : ℝ) * grMu F := by
  classical
  set A := Finset.univ.filter (fun x : V => φ₁ x ≠ 0) with hAdef
  set B := Finset.univ.filter (fun y : V => φ₂ y ≠ 0) with hBdef
  set zf : V → ℝ := fun u => zoomIn ell (Submodule.span F2 ({u} : Set V)) F with hzfdef
  have hfil : ∀ u : V, (A ×ˢ B).filter (fun p : V × V => p.1 + p.2 = u)
      = Finset.univ.filter (fun p : V × V => φ₁ p.1 = 1 ∧ φ₂ p.2 = 1 ∧ p.1 + p.2 = u) := by
    intro u
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, hAdef, hBdef, Finset.mem_univ, true_and,
      f2_ne_zero_iff_eq_one]
    tauto
  set c : ℕ := ((A ×ˢ B).filter (fun p : V × V => p.1 + p.2 = 0)).card with hcdef
  have hconst : ∀ u : V, ((A ×ˢ B).filter (fun p : V × V => p.1 + p.2 = u)).card = c := by
    intro u
    rw [hcdef, hfil u, hfil 0]
    exact propositionE1 h₂ hne u 0
  have hprod : ∑ x ∈ A, ∑ y ∈ B, zf (x + y) = ∑ p ∈ A ×ˢ B, zf (p.1 + p.2) :=
    Eq.symm (Finset.sum_product A B fun p => zf (p.1 + p.2))
  have hfiber : ∑ p ∈ A ×ˢ B, zf (p.1 + p.2) = ∑ u : V, (c : ℝ) * zf u := by
    rw [← Finset.sum_fiberwise (A ×ˢ B) (fun p : V × V => p.1 + p.2)
      (fun p : V × V => zf (p.1 + p.2))]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hval : ∀ p ∈ (A ×ˢ B).filter (fun p : V × V => p.1 + p.2 = u),
        zf (p.1 + p.2) = zf u := fun p hp => by rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, hconst u, nsmul_eq_mul]
  have hcount : (c : ℝ) * (Fintype.card V : ℝ) = (A.card : ℝ) * (B.card : ℝ) := by
    have h1 : ∑ _u : V, ((A ×ˢ B).filter (fun p : V × V => p.1 + p.2 = _u)).card
        = (A ×ˢ B).card := by
      simpa only [Finset.card_eq_sum_ones] using
        Finset.sum_fiberwise (A ×ˢ B) (fun p : V × V => p.1 + p.2) (fun _ => (1 : ℕ))
    rw [Finset.sum_congr rfl (fun u _ => hconst u), Finset.sum_const, Finset.card_univ,
      smul_eq_mul, Finset.card_product] at h1
    have hcast : ((Fintype.card V * c : ℕ) : ℝ) = ((A.card * B.card : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at hcast
    linarith
  rw [hprod, hfiber, ← Finset.mul_sum, sum_zoomIn_span_singleton hell hk F, ← mul_assoc,
    hcount]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **A nonzero functional splits `V` in half.**  Translating by any `w` with `φ w = 1`
exchanges `ker φ` with its complement, so `2·|{x : φ x ≠ 0}| = 2^k`. -/
theorem two_mul_card_filter_ne_zero (φ : V →ₗ[F2] F2) (hφ : φ ≠ 0) :
    2 * (Finset.univ.filter (fun x : V => φ x ≠ 0)).card = Fintype.card V := by
  classical
  obtain ⟨w, hw⟩ : ∃ w : V, φ w = 1 := by
    obtain ⟨w, hw⟩ : ∃ w : V, φ w ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hφ (LinearMap.ext fun x => by rw [hc x]; rfl)
    exact ⟨w, (f2_ne_zero_iff_eq_one _).mp hw⟩
  have hbij : (Finset.univ.filter (fun x : V => φ x = 0)).card
      = (Finset.univ.filter (fun x : V => φ x ≠ 0)).card := by
    refine Finset.card_nbij' (fun x => x + w) (fun x => x + w) ?_ ?_ ?_ ?_
    · intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [map_add, (Finset.mem_filter.mp hx).2, hw, zero_add]
      decide
    · intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [map_add, (f2_ne_zero_iff_eq_one _).mp (Finset.mem_filter.mp hx).2, hw]
      decide
    · intro x _
      show x + w + w = x
      rw [add_assoc, add_self_eq_zero_f2, add_zero]
    · intro x _
      show x + w + w = x
      rw [add_assoc, add_self_eq_zero_f2, add_zero]
  have hsplit : (Finset.univ.filter (fun x : V => φ x = 0)).card
      + (Finset.univ.filter (fun x : V => ¬ (φ x = 0))).card = Fintype.card V := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
  simp only [ne_eq] at hbij hsplit ⊢
  omega

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **Two distinct nonzero functionals split `V` in four.**  `|{x : φ₁ x ≠ 0 ∧ φ₂ x ≠ 0}|`
is `2^{k-2}`: the two values of `φ₂` are exchanged by translating along a `w ∈ ker φ₁ \ ker φ₂`
(`card_filter_translate`), and together they exhaust `{φ₁ x ≠ 0}`, which is half of `V`. -/
theorem four_mul_card_filter_pair {φ₁ φ₂ : V →ₗ[F2] F2} (h₁ : φ₁ ≠ 0) (h₂ : φ₂ ≠ 0)
    (hne : φ₁ ≠ φ₂) :
    4 * (Finset.univ.filter (fun x : V => φ₁ x ≠ 0 ∧ φ₂ x ≠ 0)).card = Fintype.card V := by
  classical
  obtain ⟨w, hw1, hw2⟩ := exists_ker_witness h₂ hne
  have hflip := card_filter_translate (φ₁ := φ₁) (φ₂ := φ₂) hw1 hw2 0
  have hzo : (0 : F2) + 1 = 1 := by decide
  rw [hzo] at hflip
  -- `{φ₁ ≠ 0}` splits into the two `φ₂`-classes.
  have hsplit : (Finset.univ.filter (fun x : V => φ₁ x = 1 ∧ φ₂ x = 0)).card
      + (Finset.univ.filter (fun x : V => φ₁ x = 1 ∧ φ₂ x = 1)).card
      = (Finset.univ.filter (fun x : V => φ₁ x ≠ 0)).card := by
    have h1 : (Finset.univ.filter (fun x : V => φ₁ x = 1 ∧ φ₂ x = 0))
        = (Finset.univ.filter (fun x : V => φ₁ x ≠ 0)).filter (fun x : V => φ₂ x = 0) := by
      rw [Finset.filter_filter]
      exact Finset.filter_congr fun x _ => by
        rw [f2_ne_zero_iff_eq_one]
    have h2 : (Finset.univ.filter (fun x : V => φ₁ x = 1 ∧ φ₂ x = 1))
        = (Finset.univ.filter (fun x : V => φ₁ x ≠ 0)).filter
            (fun x : V => ¬ (φ₂ x = 0)) := by
      rw [Finset.filter_filter]
      refine Finset.filter_congr fun x _ => ⟨?_, ?_⟩
      · rintro ⟨ha, hb⟩
        exact ⟨(f2_ne_zero_iff_eq_one _).mpr ha, by rw [hb]; decide⟩
      · rintro ⟨ha, hb⟩
        exact ⟨(f2_ne_zero_iff_eq_one _).mp ha, (f2_ne_zero_iff_eq_one _).mp hb⟩
    rw [h1, h2, Finset.card_filter_add_card_filter_not]
  have hpair : (Finset.univ.filter (fun x : V => φ₁ x ≠ 0 ∧ φ₂ x ≠ 0))
      = Finset.univ.filter (fun x : V => φ₁ x = 1 ∧ φ₂ x = 1) :=
    Finset.filter_congr fun x _ => by
      rw [f2_ne_zero_iff_eq_one, f2_ne_zero_iff_eq_one]
  have hhalf := two_mul_card_filter_ne_zero φ₁ h₁
  rw [hpair]
  omega

open Boolean
omit [DecidableEq V] in
open Classical in
/-- Counting inside a submodule is counting the ambient vectors that lie in it. -/
theorem card_filter_mem_submodule (W : Submodule F2 V) (p : V → Prop) :
    (Finset.univ.filter (fun v : W => p (v : V))).card
      = (Finset.univ.filter (fun x : V => p x ∧ x ∈ W)).card := by
  classical
  refine Finset.card_bij' (fun v _ => (v : V))
    (fun x hx => (⟨x, (Finset.mem_filter.mp hx).2.2⟩ : W)) ?_ ?_ ?_ ?_
  · intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2, v.2⟩
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
  · intro v _
    rfl
  · intro x _
    rfl

open Classical in
/-- The ordered pairs from `A × B` off the diagonal: `|A|·|B| - |A ∩ B|`, stated additively
to keep `ℕ`-subtraction out of the way. -/
theorem card_offdiag_product {alpha : Type*} [Fintype alpha] [DecidableEq alpha]
    (A B : Finset alpha) :
    (Finset.univ.filter (fun p : alpha × alpha => p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 ≠ p.2)).card
      + (A ∩ B).card = A.card * B.card := by
  classical
  have hset : Finset.univ.filter (fun p : alpha × alpha => p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 ≠ p.2)
      = (A ×ˢ B).filter (fun p : alpha × alpha => ¬ (p.1 = p.2)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, ne_eq]
    tauto
  have hdiag : ((A ×ˢ B).filter (fun p : alpha × alpha => p.1 = p.2)).card = (A ∩ B).card := by
    refine Finset.card_bij' (fun p _ => p.1) (fun x _ => (x, x)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      obtain ⟨hmem, heq⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hmem
      simp only at heq
      exact Finset.mem_inter.mpr ⟨ha, heq ▸ hb⟩
    · intro x hx
      obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
    · rintro ⟨a, b⟩ hp
      have heq : a = b := (Finset.mem_filter.mp hp).2
      simp [heq]
    · intro x _
      rfl
  have htot : ((A ×ˢ B).filter (fun p : alpha × alpha => p.1 = p.2)).card
      + ((A ×ˢ B).filter (fun p : alpha × alpha => ¬ (p.1 = p.2))).card = (A ×ˢ B).card :=
    Finset.card_filter_add_card_filter_not _
  rw [Finset.card_product] at htot
  rw [hset]
  omega

open Boolean
omit [DecidableEq V] in
open Classical in
/-- The points of an `ℓ`-space: `2^ℓ` of them. -/
theorem card_filter_mem_space (L : GrVertex ell V) :
    (Finset.univ.filter (fun y : V => y ∈ (L : Submodule F2 V))).card = 2 ^ ell := by
  classical
  have h1 : (Finset.univ.filter (fun y : V => y ∈ (L : Submodule F2 V))).card
      = Fintype.card {y : V // y ∈ (L : Submodule F2 V)} := (Fintype.card_subtype _).symm
  have h2 : Nat.card (L : Submodule F2 V) = 2 ^ Module.finrank F2 (L : Submodule F2 V) :=
    card_eq_two_pow_finrank
  rw [L.2] at h2
  rw [h1, ← Nat.card_eq_fintype_card]
  exact h2

open Boolean
omit [DecidableEq V] in
open Classical in
/-- Splitting the points of `L` by the value of a functional. -/
theorem card_split_in_space (L : GrVertex ell V) (φ : V →ₗ[F2] F2) :
    (Finset.univ.filter (fun x : V => φ x = 0 ∧ x ∈ (L : Submodule F2 V))).card
      + (Finset.univ.filter (fun x : V => φ x ≠ 0 ∧ x ∈ (L : Submodule F2 V))).card
      = 2 ^ ell := by
  classical
  have e1 : (Finset.univ.filter (fun x : V => φ x = 0 ∧ x ∈ (L : Submodule F2 V)))
      = (Finset.univ.filter (fun y : V => y ∈ (L : Submodule F2 V))).filter
          (fun x : V => φ x = 0) := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr fun x _ => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  have e2 : (Finset.univ.filter (fun x : V => φ x ≠ 0 ∧ x ∈ (L : Submodule F2 V)))
      = (Finset.univ.filter (fun y : V => y ∈ (L : Submodule F2 V))).filter
          (fun x : V => ¬ (φ x = 0)) := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr fun x _ => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  rw [e1, e2, Finset.card_filter_add_card_filter_not, card_filter_mem_space L]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **`|L ∖ ker φ| = 2^{ℓ-1}`** when `L ⊄ ker φ`: translating by any `w ∈ L` with `φ w ≠ 0`
exchanges the two halves of `L`. -/
theorem two_mul_card_ne_zero_in_space (L : GrVertex ell V) (φ : V →ₗ[F2] F2)
    (hL : ¬ ((L : Submodule F2 V) ≤ LinearMap.ker φ)) :
    2 * (Finset.univ.filter (fun x : V => φ x ≠ 0
        ∧ x ∈ (L : Submodule F2 V))).card = 2 ^ ell := by
  classical
  obtain ⟨w, hwL, hw⟩ : ∃ w ∈ (L : Submodule F2 V), φ w ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hL fun v hv => hc v hv
  have hbij : (Finset.univ.filter (fun x : V => φ x = 0 ∧ x ∈ (L : Submodule F2 V))).card
      = (Finset.univ.filter (fun x : V => φ x ≠ 0 ∧ x ∈ (L : Submodule F2 V))).card := by
    refine Finset.card_nbij' (fun x => x + w) (fun x => x + w) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨h0, hm⟩ := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, add_mem hm hwL⟩
      rw [map_add, h0, zero_add]
      exact hw
    · intro x hx
      obtain ⟨h0, hm⟩ := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, add_mem hm hwL⟩
      rw [map_add, (f2_ne_zero_iff_eq_one _).mp h0, (f2_ne_zero_iff_eq_one _).mp hw]
      decide
    · intro x _
      show x + w + w = x
      rw [add_assoc, add_self_eq_zero_f2, add_zero]
    · intro x _
      show x + w + w = x
      rw [add_assoc, add_self_eq_zero_f2, add_zero]
  have hsplit := card_split_in_space L φ
  omega

open Boolean
omit [DecidableEq V] in
open Classical in
/-- `L ⊆ ker φ` leaves nothing outside. -/
theorem card_ne_zero_in_space_eq_zero (L : GrVertex ell V) (φ : V →ₗ[F2] F2)
    (hL : (L : Submodule F2 V) ≤ LinearMap.ker φ) :
    (Finset.univ.filter (fun x : V => φ x ≠ 0
        ∧ x ∈ (L : Submodule F2 V))).card = 0 := by
  classical
  rw [Finset.card_eq_zero]
  refine Finset.filter_eq_empty_iff.mpr fun x _ => ?_
  rintro ⟨hx, hxL⟩
  exact hx (hL hxL)

omit [Fintype V] [DecidableEq V] in
/-- **`exists_ker_witness` inside `L`.**  If none of `φ₁`, `φ₂`, `φ₁+φ₂` kills `L`, then `L`
contains a `w` with `φ₁ w = 0` and `φ₂ w = 1`. -/
theorem exists_ker_witness_in_space (L : GrVertex ell V) {φ₁ φ₂ : V →ₗ[F2] F2}
    (h2 : ¬ ((L : Submodule F2 V) ≤ LinearMap.ker φ₂))
    (h3 : ¬ ((L : Submodule F2 V) ≤ LinearMap.ker (φ₁ + φ₂))) :
    ∃ w ∈ (L : Submodule F2 V), φ₁ w = 0 ∧ φ₂ w = 1 := by
  obtain ⟨v, hvL, hv⟩ : ∃ v ∈ (L : Submodule F2 V), φ₁ v ≠ φ₂ v := by
    by_contra hc
    push Not at hc
    refine h3 fun v hv => ?_
    rw [LinearMap.mem_ker, LinearMap.add_apply, hc v hv]
    exact add_self_eq_zero_f2 _
  rcases (by decide : ∀ y : F2, y = 0 ∨ y = 1) (φ₁ v) with h1 | h1
  · refine ⟨v, hvL, h1, ?_⟩
    rcases (by decide : ∀ y : F2, y = 0 ∨ y = 1) (φ₂ v) with h | h
    · exact absurd (h1.trans h.symm) hv
    · exact h
  · have h2v : φ₂ v = 0 := by
      rcases (by decide : ∀ y : F2, y = 0 ∨ y = 1) (φ₂ v) with h | h
      · exact h
      · exact absurd (h1.trans h.symm) hv
    obtain ⟨z, hzL, hz⟩ : ∃ z ∈ (L : Submodule F2 V), φ₂ z ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h2 fun x hx => hc x hx
    have hz1 : φ₂ z = 1 := by
      rcases (by decide : ∀ y : F2, y = 0 ∨ y = 1) (φ₂ z) with h | h
      · exact absurd h hz
      · exact h
    rcases (by decide : ∀ y : F2, y = 0 ∨ y = 1) (φ₁ z) with h | h
    · exact ⟨z, hzL, h, hz1⟩
    · refine ⟨z + v, add_mem hzL hvL, ?_, ?_⟩
      · rw [map_add, h, h1]
        decide
      · rw [map_add, hz1, h2v, add_zero]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **`|L ∖ (ker φ₁ ∪ ker φ₂)| = 2^{ℓ-2}`** when none of `φ₁`, `φ₂`, `φ₁+φ₂` kills `L`. -/
theorem four_mul_card_pair_in_space (L : GrVertex ell V) {φ₁ φ₂ : V →ₗ[F2] F2}
    (h1 : ¬ ((L : Submodule F2 V) ≤ LinearMap.ker φ₁))
    (h2 : ¬ ((L : Submodule F2 V) ≤ LinearMap.ker φ₂))
    (h3 : ¬ ((L : Submodule F2 V) ≤ LinearMap.ker (φ₁ + φ₂))) :
    4 * (Finset.univ.filter (fun x : V => (φ₁ x ≠ 0 ∧ φ₂ x ≠ 0)
        ∧ x ∈ (L : Submodule F2 V))).card = 2 ^ ell := by
  classical
  obtain ⟨w, hwL, hw1, hw2⟩ := exists_ker_witness_in_space L h2 h3
  -- The two `φ₂`-classes inside `L ∖ ker φ₁` are exchanged by translating along `w`.
  have hbij : (Finset.univ.filter (fun x : V => (φ₁ x ≠ 0 ∧ φ₂ x = 0)
        ∧ x ∈ (L : Submodule F2 V))).card
      = (Finset.univ.filter (fun x : V => (φ₁ x ≠ 0 ∧ φ₂ x ≠ 0)
          ∧ x ∈ (L : Submodule F2 V))).card := by
    refine Finset.card_nbij' (fun x => x + w) (fun x => x + w) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨⟨ha, hb⟩, hm⟩ := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩, add_mem hm hwL⟩
      · rw [map_add, hw1, add_zero]
        exact ha
      · rw [map_add, hb, hw2, zero_add]
        decide
    · intro x hx
      obtain ⟨⟨ha, hb⟩, hm⟩ := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩, add_mem hm hwL⟩
      · rw [map_add, hw1, add_zero]
        exact ha
      · rw [map_add, (f2_ne_zero_iff_eq_one _).mp hb, hw2]
        decide
    · intro x _
      show x + w + w = x
      rw [add_assoc, add_self_eq_zero_f2, add_zero]
    · intro x _
      show x + w + w = x
      rw [add_assoc, add_self_eq_zero_f2, add_zero]
  -- and together they exhaust `L ∖ ker φ₁`.
  have hsplit : (Finset.univ.filter (fun x : V => (φ₁ x ≠ 0 ∧ φ₂ x = 0)
        ∧ x ∈ (L : Submodule F2 V))).card
      + (Finset.univ.filter (fun x : V => (φ₁ x ≠ 0 ∧ φ₂ x ≠ 0)
          ∧ x ∈ (L : Submodule F2 V))).card
      = (Finset.univ.filter (fun x : V => φ₁ x ≠ 0
          ∧ x ∈ (L : Submodule F2 V))).card := by
    have e1 : (Finset.univ.filter (fun x : V => (φ₁ x ≠ 0 ∧ φ₂ x = 0)
          ∧ x ∈ (L : Submodule F2 V)))
        = (Finset.univ.filter (fun x : V => φ₁ x ≠ 0
            ∧ x ∈ (L : Submodule F2 V))).filter (fun x : V => φ₂ x = 0) := by
      rw [Finset.filter_filter]
      exact Finset.filter_congr fun x _ =>
        ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
    have e2 : (Finset.univ.filter (fun x : V => (φ₁ x ≠ 0 ∧ φ₂ x ≠ 0)
          ∧ x ∈ (L : Submodule F2 V)))
        = (Finset.univ.filter (fun x : V => φ₁ x ≠ 0
            ∧ x ∈ (L : Submodule F2 V))).filter (fun x : V => ¬ (φ₂ x = 0)) := by
      rw [Finset.filter_filter]
      exact Finset.filter_congr fun x _ =>
        ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
    rw [e1, e2, Finset.card_filter_add_card_filter_not]
  have hhalf := two_mul_card_ne_zero_in_space L φ₁ h1
  omega

open Boolean
omit [DecidableEq V] in
open Classical in
/-- When `L ⊆ ker(φ₁+φ₂)` the two restrictions agree, so the two exceptional sets coincide. -/
theorem card_pair_in_space_of_sum (L : GrVertex ell V) {φ₁ φ₂ : V →ₗ[F2] F2}
    (h3 : (L : Submodule F2 V) ≤ LinearMap.ker (φ₁ + φ₂)) :
    (Finset.univ.filter (fun x : V => (φ₁ x ≠ 0 ∧ φ₂ x ≠ 0)
        ∧ x ∈ (L : Submodule F2 V))).card
      = (Finset.univ.filter (fun x : V => φ₁ x ≠ 0
          ∧ x ∈ (L : Submodule F2 V))).card := by
  classical
  refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
  constructor
  · rintro ⟨⟨ha, -⟩, hx⟩
    exact ⟨ha, hx⟩
  · rintro ⟨ha, hx⟩
    refine ⟨⟨ha, ?_⟩, hx⟩
    have hsum : φ₁ x + φ₂ x = 0 := by
      have hm := h3 hx
      rw [LinearMap.mem_ker, LinearMap.add_apply] at hm
      exact hm
    intro hb
    rw [hb, add_zero] at hsum
    exact ha hsum

open Boolean
omit [DecidableEq V] in
open Classical in
/-- `|L ∖ ker φ|` as a real number: `0` or `2^{ℓ-1}`. -/
theorem card_ne_zero_in_space_real (L : GrVertex ell V) (hell : 1 ≤ ell)
    (φ : V →ₗ[F2] F2) :
    ((Finset.univ.filter (fun x : V => φ x ≠ 0
        ∧ x ∈ (L : Submodule F2 V))).card : ℝ)
      = if (L : Submodule F2 V) ≤ LinearMap.ker φ then 0 else (2 : ℝ) ^ (ell - 1) := by
  classical
  by_cases h : (L : Submodule F2 V) ≤ LinearMap.ker φ
  · rw [ite_eq_left h, card_ne_zero_in_space_eq_zero L φ h, Nat.cast_zero]
  · rw [ite_eq_right h]
    have hn := two_mul_card_ne_zero_in_space L φ h
    have hp : (2 : ℕ) ^ ell = 2 * 2 ^ (ell - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hval : (Finset.univ.filter (fun x : V => φ x ≠ 0
        ∧ x ∈ (L : Submodule F2 V))).card = 2 ^ (ell - 1) := by omega
    rw [hval]
    push_cast
    ring

open Boolean
omit [DecidableEq V] in
open Classical in
/-- `|L ∖ (ker φ₁ ∪ ker φ₂)|` as a real number. -/
theorem card_pair_in_space_real (L : GrVertex ell V) (hell : 2 ≤ ell)
    (φ₁ φ₂ : V →ₗ[F2] F2) :
    ((Finset.univ.filter (fun x : V => (φ₁ x ≠ 0 ∧ φ₂ x ≠ 0)
        ∧ x ∈ (L : Submodule F2 V))).card : ℝ)
      = if (L : Submodule F2 V) ≤ LinearMap.ker φ₁
            ∨ (L : Submodule F2 V) ≤ LinearMap.ker φ₂ then 0
        else if (L : Submodule F2 V) ≤ LinearMap.ker (φ₁ + φ₂)
          then (2 : ℝ) ^ (ell - 1) else (2 : ℝ) ^ (ell - 2) := by
  classical
  by_cases h : (L : Submodule F2 V) ≤ LinearMap.ker φ₁
      ∨ (L : Submodule F2 V) ≤ LinearMap.ker φ₂
  · rw [ite_eq_left h]
    have hz : (Finset.univ.filter (fun x : V => (φ₁ x ≠ 0 ∧ φ₂ x ≠ 0)
        ∧ x ∈ (L : Submodule F2 V))).card = 0 := by
      rw [Finset.card_eq_zero]
      refine Finset.filter_eq_empty_iff.mpr fun x _ => ?_
      rintro ⟨⟨ha, hb⟩, hx⟩
      rcases h with h | h
      · exact ha (h hx)
      · exact hb (h hx)
    rw [hz, Nat.cast_zero]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨h1, h2⟩ := h
    by_cases h3 : (L : Submodule F2 V) ≤ LinearMap.ker (φ₁ + φ₂)
    · rw [ite_eq_left h3, card_pair_in_space_of_sum L h3]
      exact card_ne_zero_in_space_real L (by omega) φ₁ |>.trans (by rw [ite_eq_right h1])
    · rw [ite_eq_right h3]
      have hn := four_mul_card_pair_in_space L h1 h2 h3
      have hp : (2 : ℕ) ^ ell = 4 * 2 ^ (ell - 2) := by
        rw [show (4 : ℕ) = 2 ^ 2 from by norm_num, ← pow_add]
        congr 1
        omega
      have hval : (Finset.univ.filter (fun x : V => (φ₁ x ≠ 0 ∧ φ₂ x ≠ 0)
          ∧ x ∈ (L : Submodule F2 V))).card = 2 ^ (ell - 2) := by omega
      rw [hval]
      push_cast
      ring

omit [Fintype V] [DecidableEq V] in
/-- Two of `ker φ₁`, `ker φ₂`, `ker(φ₁+φ₂)` containing `L` forces the third. -/
theorem ker_add_le_of_two {W : Submodule F2 V} {φ₁ φ₂ : V →ₗ[F2] F2}
    (h1 : W ≤ LinearMap.ker φ₁) (h2 : W ≤ LinearMap.ker φ₂) :
    W ≤ LinearMap.ker (φ₁ + φ₂) := by
  intro v hv
  rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mem_ker.mp (h1 hv),
    LinearMap.mem_ker.mp (h2 hv), add_zero]

omit [Fintype V] [DecidableEq V] in
/-- The other direction of the same triangle. -/
theorem ker_le_of_ker_add {W : Submodule F2 V} {φ₁ φ₂ : V →ₗ[F2] F2}
    (h1 : W ≤ LinearMap.ker φ₁) (h3 : W ≤ LinearMap.ker (φ₁ + φ₂)) :
    W ≤ LinearMap.ker φ₂ := by
  intro v hv
  have h := LinearMap.mem_ker.mp (h3 hv)
  rw [LinearMap.add_apply, LinearMap.mem_ker.mp (h1 hv), zero_add] at h
  exact LinearMap.mem_ker.mpr h

open Boolean
open Classical in
-- The same `simp only` set is used in every case of the split below, so the linter reports
-- a different unused member in each case.
set_option linter.unusedSimpArgs false in
/-- **TR17-094 Appendix E.1, the weight `ρ(L)`.**  The ordered pairs `(x, y)` of `U'` with both
entries in `L` number `2^{2ℓ-2} - 2^{ℓ-2}` in general, `2^{2ℓ-2} - 2^{ℓ-1}` when
`L ⊆ ker(φ₁+φ₂)`, and `0` when `L` sits inside either kernel.  Written as a linear
combination of the four containment indicators, which is the shape the regrouping
(`sum_pairs_sum_above_regroup`) uses. -/
theorem card_pairs_in_space (L : GrVertex ell V) (hell : 2 ≤ ell) (φ₁ φ₂ : V →ₗ[F2] F2) :
    ((Finset.univ.filter (fun p : V × V =>
        (φ₁ p.1 ≠ 0 ∧ p.1 ∈ (L : Submodule F2 V))
          ∧ (φ₂ p.2 ≠ 0 ∧ p.2 ∈ (L : Submodule F2 V))
          ∧ p.1 ≠ p.2)).card : ℝ)
      = ((2 : ℝ) ^ (2 * ell - 2) - (2 : ℝ) ^ (ell - 2))
        - ((2 : ℝ) ^ (2 * ell - 2) - (2 : ℝ) ^ (ell - 2))
            * (if (L : Submodule F2 V) ≤ LinearMap.ker φ₁ then 1 else 0)
        - ((2 : ℝ) ^ (2 * ell - 2) - (2 : ℝ) ^ (ell - 2))
            * (if (L : Submodule F2 V) ≤ LinearMap.ker φ₂ then 1 else 0)
        + (2 : ℝ) ^ (2 * ell - 2)
            * (if (L : Submodule F2 V) ≤ LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂ then 1 else 0)
        - (2 : ℝ) ^ (ell - 2)
            * (if (L : Submodule F2 V) ≤ LinearMap.ker (φ₁ + φ₂) then 1 else 0) := by
  classical
  have hpow1 : (2 : ℝ) ^ (ell - 1) * (2 : ℝ) ^ (ell - 1) = (2 : ℝ) ^ (2 * ell - 2) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow2 : (2 : ℝ) ^ (ell - 1) = 2 * (2 : ℝ) ^ (ell - 2) := by
    rw [← pow_succ']
    congr 1
    omega
  have hcount := card_offdiag_product
    (Finset.univ.filter (fun x : V => φ₁ x ≠ 0 ∧ x ∈ (L : Submodule F2 V)))
    (Finset.univ.filter (fun y : V => φ₂ y ≠ 0 ∧ y ∈ (L : Submodule F2 V)))
  have hset : (Finset.univ.filter (fun p : V × V =>
      (φ₁ p.1 ≠ 0 ∧ p.1 ∈ (L : Submodule F2 V))
        ∧ (φ₂ p.2 ≠ 0 ∧ p.2 ∈ (L : Submodule F2 V))
        ∧ p.1 ≠ p.2))
      = Finset.univ.filter (fun p : V × V =>
          p.1 ∈ Finset.univ.filter (fun x : V => φ₁ x ≠ 0 ∧ x ∈ (L : Submodule F2 V))
            ∧ p.2 ∈ Finset.univ.filter (fun y : V => φ₂ y ≠ 0 ∧ y ∈ (L : Submodule F2 V))
            ∧ p.1 ≠ p.2) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hinter : (Finset.univ.filter (fun x : V => φ₁ x ≠ 0 ∧ x ∈ (L : Submodule F2 V)))
        ∩ (Finset.univ.filter (fun y : V => φ₂ y ≠ 0 ∧ y ∈ (L : Submodule F2 V)))
      = Finset.univ.filter (fun x : V => (φ₁ x ≠ 0 ∧ φ₂ x ≠ 0)
          ∧ x ∈ (L : Submodule F2 V)) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [hinter] at hcount
  have hR : ((Finset.univ.filter (fun p : V × V =>
      p.1 ∈ Finset.univ.filter (fun x : V => φ₁ x ≠ 0 ∧ x ∈ (L : Submodule F2 V))
        ∧ p.2 ∈ Finset.univ.filter (fun y : V => φ₂ y ≠ 0 ∧ y ∈ (L : Submodule F2 V))
        ∧ p.1 ≠ p.2)).card : ℝ)
      = ((Finset.univ.filter (fun x : V => φ₁ x ≠ 0 ∧ x ∈ (L : Submodule F2 V))).card : ℝ)
          * ((Finset.univ.filter (fun y : V => φ₂ y ≠ 0 ∧ y ∈ (L : Submodule F2 V))).card : ℝ)
        - ((Finset.univ.filter (fun x : V => (φ₁ x ≠ 0 ∧ φ₂ x ≠ 0)
            ∧ x ∈ (L : Submodule F2 V))).card : ℝ) := by
    have hc : (((Finset.univ.filter (fun p : V × V =>
        p.1 ∈ Finset.univ.filter (fun x : V => φ₁ x ≠ 0 ∧ x ∈ (L : Submodule F2 V))
          ∧ p.2 ∈ Finset.univ.filter (fun y : V => φ₂ y ≠ 0 ∧ y ∈ (L : Submodule F2 V))
          ∧ p.1 ≠ p.2)).card
        + (Finset.univ.filter (fun x : V => (φ₁ x ≠ 0 ∧ φ₂ x ≠ 0)
            ∧ x ∈ (L : Submodule F2 V))).card : ℕ) : ℝ)
        = (((Finset.univ.filter (fun x : V => φ₁ x ≠ 0 ∧ x ∈ (L : Submodule F2 V))).card
            * (Finset.univ.filter (fun y : V => φ₂ y ≠ 0
                ∧ y ∈ (L : Submodule F2 V))).card : ℕ) : ℝ) := by
      exact_mod_cast hcount
    push_cast at hc
    linarith
  rw [hset, hR, card_ne_zero_in_space_real L (by omega) φ₁,
    card_ne_zero_in_space_real L (by omega) φ₂, card_pair_in_space_real L hell φ₁ φ₂]
  have hinf : ((L : Submodule F2 V) ≤ LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂)
      ↔ ((L : Submodule F2 V) ≤ LinearMap.ker φ₁
          ∧ (L : Submodule F2 V) ≤ LinearMap.ker φ₂) := le_inf_iff
  by_cases e1 : (L : Submodule F2 V) ≤ LinearMap.ker φ₁
  · by_cases e2 : (L : Submodule F2 V) ≤ LinearMap.ker φ₂
    · simp only [eq_true e1, eq_true e2, eq_true (hinf.mpr ⟨e1, e2⟩),
        eq_true (ker_add_le_of_two e1 e2), ite_true, or_self, or_true, true_or]
      ring
    · have e3 : ¬ ((L : Submodule F2 V) ≤ LinearMap.ker (φ₁ + φ₂)) :=
        fun hc => e2 (ker_le_of_ker_add e1 hc)
      simp only [eq_true e1, eq_false e2, eq_false (fun hc => e2 (hinf.mp hc).2),
        eq_false e3, ite_true, ite_false, or_false, true_or]
      ring
  · by_cases e2 : (L : Submodule F2 V) ≤ LinearMap.ker φ₂
    · have e3 : ¬ ((L : Submodule F2 V) ≤ LinearMap.ker (φ₁ + φ₂)) := by
        intro hc
        refine e1 (ker_le_of_ker_add e2 ?_)
        intro v hv
        have h := LinearMap.mem_ker.mp (hc hv)
        rw [LinearMap.add_apply] at h
        rw [LinearMap.mem_ker, LinearMap.add_apply, add_comm]
        exact h
      simp only [eq_false e1, eq_true e2, eq_false (fun hc => e1 (hinf.mp hc).1),
        eq_false e3, ite_true, ite_false, false_or, or_true]
      ring
    · have hno : ((L : Submodule F2 V) ≤ LinearMap.ker φ₁
          ∨ (L : Submodule F2 V) ≤ LinearMap.ker φ₂) = False :=
        eq_false (by rintro (h | h); exacts [e1 h, e2 h])
      by_cases e3 : (L : Submodule F2 V) ≤ LinearMap.ker (φ₁ + φ₂)
      · simp only [eq_false e1, eq_false e2, eq_false (fun hc => e1 (hinf.mp hc).1),
          eq_true e3, ite_true, ite_false, or_self]
        rw [hpow1, hpow2]
        ring
      · simp only [eq_false e1, eq_false e2, eq_false (fun hc => e1 (hinf.mp hc).1),
          eq_false e3, ite_true, ite_false, or_self]
        rw [hpow1]
        ring

omit [Fintype V] [DecidableEq V] in
/-- A plane sits inside `L` exactly when both of its spanning vectors do. -/
theorem span_pair_le_iff (x y : V) (L : GrVertex ell V) :
    Submodule.span F2 ({x, y} : Set V) ≤ (L : Submodule F2 V)
      ↔ x ∈ (L : Submodule F2 V) ∧ y ∈ (L : Submodule F2 V) := by
  rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact Iff.rfl

open Boolean
open Classical in
/-- **The double count of Appendix E.1.**  Summing `F` over the `ℓ`-spaces above `Span(x, y)`, for
every pair of `U'`, weights each `L` by exactly `ρ(L)` — the number of pairs of `U'` that fit
inside it. -/
theorem sum_pairs_sum_above (F : GrVertex ell V → ℝ) (φ₁ φ₂ : V →ₗ[F2] F2) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V => φ₁ p.1 ≠ 0 ∧ φ₂ p.2 ≠ 0 ∧ p.1 ≠ p.2),
        ∑ L ∈ grSlice ell (Submodule.span F2 ({p.1, p.2} : Set V))
          (⊤ : Submodule F2 V), F L
      = ∑ L : GrVertex ell V,
          ((Finset.univ.filter (fun p : V × V =>
              (φ₁ p.1 ≠ 0 ∧ p.1 ∈ (L : Submodule F2 V))
                ∧ (φ₂ p.2 ≠ 0 ∧ p.2 ∈ (L : Submodule F2 V))
                ∧ p.1 ≠ p.2)).card : ℝ) * F L := by
  classical
  have hin : ∀ p : V × V,
      (∑ L ∈ grSlice ell (Submodule.span F2 ({p.1, p.2} : Set V))
          (⊤ : Submodule F2 V), F L)
        = ∑ L : GrVertex ell V,
            (if p.1 ∈ (L : Submodule F2 V) ∧ p.2 ∈ (L : Submodule F2 V)
              then F L else 0) := by
    intro p
    rw [grSlice, Finset.sum_filter]
    refine Finset.sum_congr rfl fun L _ => ?_
    by_cases h : Submodule.span F2 ({p.1, p.2} : Set V) ≤ (L : Submodule F2 V)
    · rw [ite_eq_left ⟨h, le_top⟩, ite_eq_left ((span_pair_le_iff p.1 p.2 L).mp h)]
    · rw [ite_eq_right (fun hc => h hc.1),
        ite_eq_right (fun hc => h ((span_pair_le_iff p.1 p.2 L).mpr hc))]
  rw [Finset.sum_congr rfl (fun p _ => hin p), Finset.sum_comm]
  refine Finset.sum_congr rfl fun L _ => ?_
  have hfil : (Finset.univ.filter (fun p : V × V => φ₁ p.1 ≠ 0 ∧ φ₂ p.2 ≠ 0 ∧ p.1 ≠ p.2)).filter
      (fun p : V × V => p.1 ∈ (L : Submodule F2 V) ∧ p.2 ∈ (L : Submodule F2 V))
      = Finset.univ.filter (fun p : V × V =>
          (φ₁ p.1 ≠ 0 ∧ p.1 ∈ (L : Submodule F2 V))
            ∧ (φ₂ p.2 ≠ 0 ∧ p.2 ∈ (L : Submodule F2 V))
            ∧ p.1 ≠ p.2) := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr fun p _ => by tauto
  rw [← Finset.sum_filter, hfil, Finset.sum_const, nsmul_eq_mul]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- An indicator sum over the `ℓ`-spaces below `W` is a sum over the zoom-out slice. -/
theorem sum_indicator_le_eq (W : Submodule F2 V) (F : GrVertex ell V → ℝ) :
    ∑ L : GrVertex ell V, (if (L : Submodule F2 V) ≤ W then (1 : ℝ) else 0) * F L
      = ∑ L ∈ grSlice ell (⊥ : Submodule F2 V) W, F L := by
  classical
  rw [grSlice, Finset.sum_filter]
  refine Finset.sum_congr rfl fun L _ => ?_
  by_cases h : (L : Submodule F2 V) ≤ W
  · rw [ite_eq_left h, ite_eq_left ⟨bot_le, h⟩, one_mul]
  · rw [ite_eq_right h, ite_eq_right (fun hc => h hc.2), zero_mul]

open Boolean
open Classical in
/-- **TR17-094 Appendix E.1, the regrouping.**  Feeding `ρ(L)` into the double count turns the
pair term into a combination of five zoom-out sums: the full sum (which vanishes against `μ`),
the two hyperplane sums, the sum below `ker φ₁ ∩ ker φ₂`, and the sum below `ker(φ₁+φ₂)`. -/
theorem sum_pairs_sum_above_regroup (hell : 2 ≤ ell) (F : GrVertex ell V → ℝ)
    (φ₁ φ₂ : V →ₗ[F2] F2) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V => φ₁ p.1 ≠ 0 ∧ φ₂ p.2 ≠ 0 ∧ p.1 ≠ p.2),
        ∑ L ∈ grSlice ell (Submodule.span F2 ({p.1, p.2} : Set V))
          (⊤ : Submodule F2 V), F L
      = ((2 : ℝ) ^ (2 * ell - 2) - (2 : ℝ) ^ (ell - 2)) * (∑ L : GrVertex ell V, F L)
        - ((2 : ℝ) ^ (2 * ell - 2) - (2 : ℝ) ^ (ell - 2))
            * (∑ L ∈ grSlice ell (⊥ : Submodule F2 V) (LinearMap.ker φ₁), F L)
        - ((2 : ℝ) ^ (2 * ell - 2) - (2 : ℝ) ^ (ell - 2))
            * (∑ L ∈ grSlice ell (⊥ : Submodule F2 V) (LinearMap.ker φ₂), F L)
        + (2 : ℝ) ^ (2 * ell - 2)
            * (∑ L ∈ grSlice ell (⊥ : Submodule F2 V)
                (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂), F L)
        - (2 : ℝ) ^ (ell - 2)
            * (∑ L ∈ grSlice ell (⊥ : Submodule F2 V) (LinearMap.ker (φ₁ + φ₂)), F L) := by
  classical
  rw [sum_pairs_sum_above F φ₁ φ₂]
  have hterm : ∀ L : GrVertex ell V,
      ((Finset.univ.filter (fun p : V × V =>
          (φ₁ p.1 ≠ 0 ∧ p.1 ∈ (L : Submodule F2 V))
            ∧ (φ₂ p.2 ≠ 0 ∧ p.2 ∈ (L : Submodule F2 V))
            ∧ p.1 ≠ p.2)).card : ℝ) * F L
      = ((2 : ℝ) ^ (2 * ell - 2) - (2 : ℝ) ^ (ell - 2)) * F L
        - ((2 : ℝ) ^ (2 * ell - 2) - (2 : ℝ) ^ (ell - 2))
            * ((if (L : Submodule F2 V) ≤ LinearMap.ker φ₁ then (1 : ℝ) else 0) * F L)
        - ((2 : ℝ) ^ (2 * ell - 2) - (2 : ℝ) ^ (ell - 2))
            * ((if (L : Submodule F2 V) ≤ LinearMap.ker φ₂ then (1 : ℝ) else 0) * F L)
        + (2 : ℝ) ^ (2 * ell - 2)
            * ((if (L : Submodule F2 V) ≤ LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂
                then (1 : ℝ) else 0) * F L)
        - (2 : ℝ) ^ (ell - 2)
            * ((if (L : Submodule F2 V) ≤ LinearMap.ker (φ₁ + φ₂) then (1 : ℝ) else 0)
                * F L) := by
    intro L
    rw [card_pairs_in_space L hell φ₁ φ₂]
    ring
  rw [Finset.sum_congr rfl fun L _ => hterm L]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_indicator_le_eq (LinearMap.ker φ₁) F, sum_indicator_le_eq (LinearMap.ker φ₂) F,
    sum_indicator_le_eq (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂) F,
    sum_indicator_le_eq (LinearMap.ker (φ₁ + φ₂)) F]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- A zoom-out slice sum is the slice size times the zoom-out average; the empty slice makes
both sides `0`. -/
theorem sum_grSlice_bot_eq (W : Submodule F2 V) (F : GrVertex ell V → ℝ) :
    ∑ L ∈ grSlice ell (⊥ : Submodule F2 V) W, F L
      = ((grSlice ell (⊥ : Submodule F2 V) W).card : ℝ) * zoomOut ell W F := by
  classical
  rw [zoomOut_def, zoomAvg, Probability.avgOn]
  by_cases h : (grSlice ell (⊥ : Submodule F2 V) W).card = 0
  · rw [dite_eq_left h, mul_zero, Finset.card_eq_zero.mp h, Finset.sum_empty]
  · rw [dite_eq_right h, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h)]

omit [DecidableEq V] in
/-- The total of `F` is `|Gr(V,ℓ)|·μ`. -/
theorem sum_eq_card_mul_grMu (hk : ell ≤ Module.finrank F2 V) (F : GrVertex ell V → ℝ) :
    ∑ L : GrVertex ell V, F L = (Fintype.card (GrVertex ell V) : ℝ) * grMu F := by
  classical
  have hpos : 0 < Fintype.card (GrVertex ell V) := by
    rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
    exact gauss2_pos hk
  rw [grMu, Probability.avg, mul_div_cancel₀ _ (by exact_mod_cast hpos.ne' :
    (Fintype.card (GrVertex ell V) : ℝ) ≠ 0)]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- The slice above a plane has `[k-2, ℓ-2]` members. -/
theorem card_grSlice_plane (hell : 2 ≤ ell) {x y : V}
    (h2 : Module.finrank F2 (Submodule.span F2 ({x, y} : Set V)) = 2) :
    (grSlice ell (Submodule.span F2 ({x, y} : Set V)) (⊤ : Submodule F2 V)).card
      = gauss2 (Module.finrank F2 V - 2) (ell - 2) := by
  have h := card_grSlice_eq_gauss2
    (le_top : Submodule.span F2 ({x, y} : Set V) ≤ ⊤) (t := ell) (by rw [h2]; omega)
  rwa [h2, finrank_top] at h

open Boolean
omit [DecidableEq V] in
open Classical in
/-- On a pair spanning a plane, the zoom-in is the slice sum over `[k-2, ℓ-2]`. -/
theorem zoomIn_span_pair_eq (hell : 2 ≤ ell) (hk : ell ≤ Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) {x y : V}
    (h2 : Module.finrank F2 (Submodule.span F2 ({x, y} : Set V)) = 2) :
    zoomIn ell (Submodule.span F2 ({x, y} : Set V)) F
      = (∑ L ∈ grSlice ell (Submodule.span F2 ({x, y} : Set V)) (⊤ : Submodule F2 V), F L)
        / (gauss2 (Module.finrank F2 V - 2) (ell - 2) : ℝ) := by
  classical
  have hpos : 0 < gauss2 (Module.finrank F2 V - 2) (ell - 2) := gauss2_pos (by omega)
  rw [zoomIn_def, zoomAvg, Probability.avgOn,
    dite_eq_right (by rw [card_grSlice_plane hell h2]; exact hpos.ne'),
    card_grSlice_plane hell h2]

open Boolean
open Classical in
/-- **The pair term of Appendix E.1 over `U'`.**  Dividing the double count by `[k-2, ℓ-2]`. -/
theorem sum_pairs_zoomIn_eq (hell : 2 ≤ ell) (hk : ell ≤ Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) (φ₁ φ₂ : V →ₗ[F2] F2) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V => φ₁ p.1 ≠ 0 ∧ φ₂ p.2 ≠ 0 ∧ p.1 ≠ p.2),
        zoomIn ell (Submodule.span F2 ({p.1, p.2} : Set V)) F
      = (∑ p ∈ Finset.univ.filter (fun p : V × V => φ₁ p.1 ≠ 0 ∧ φ₂ p.2 ≠ 0 ∧ p.1 ≠ p.2),
          ∑ L ∈ grSlice ell (Submodule.span F2 ({p.1, p.2} : Set V))
            (⊤ : Submodule F2 V), F L)
        / (gauss2 (Module.finrank F2 V - 2) (ell - 2) : ℝ) := by
  classical
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨h1, h2, hne⟩ := (Finset.mem_filter.mp hp).2
  have hx0 : p.1 ≠ 0 := fun hc => h1 (by rw [hc, map_zero])
  have hy0 : p.2 ≠ 0 := fun hc => h2 (by rw [hc, map_zero])
  exact zoomIn_span_pair_eq hell hk F (finrank_span_pair_eq_two_iff'.mpr ⟨hy0, hx0, hne⟩)

open Boolean
open Classical in
/-- **The `U → U'` diagonal of Appendix E.1.**  Dropping the pairs with `x = y` from the quadrant
sum of `μ_{Span(x,y),in}` costs at most `2^k‖F‖_∞`: the diagonal injects into `V`. -/
theorem abs_sum_quadrant_sub_offdiag (F : GrVertex ell V → ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ L, |F L| ≤ M) (φ₁ φ₂ : V →ₗ[F2] F2) :
    |(∑ x ∈ Finset.univ.filter (fun x : V => φ₁ x ≠ 0),
          ∑ y ∈ Finset.univ.filter (fun y : V => φ₂ y ≠ 0),
            zoomIn ell (Submodule.span F2 ({x, y} : Set V)) F)
        - ∑ p ∈ Finset.univ.filter (fun p : V × V => φ₁ p.1 ≠ 0 ∧ φ₂ p.2 ≠ 0 ∧ p.1 ≠ p.2),
            zoomIn ell (Submodule.span F2 ({p.1, p.2} : Set V)) F|
      ≤ (Fintype.card V : ℝ) * M := by
  classical
  set A := Finset.univ.filter (fun x : V => φ₁ x ≠ 0) with hAdef
  set B := Finset.univ.filter (fun y : V => φ₂ y ≠ 0) with hBdef
  set g : V × V → ℝ := fun p => zoomIn ell (Submodule.span F2 ({p.1, p.2} : Set V)) F with hgdef
  have hprod : (∑ x ∈ A, ∑ y ∈ B, zoomIn ell (Submodule.span F2 ({x, y} : Set V)) F)
      = ∑ p ∈ A ×ˢ B, g p := Eq.symm (Finset.sum_product A B g)
  have hoff : Finset.univ.filter (fun p : V × V => φ₁ p.1 ≠ 0 ∧ φ₂ p.2 ≠ 0 ∧ p.1 ≠ p.2)
      = (A ×ˢ B).filter (fun p : V × V => ¬ (p.1 = p.2)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, hAdef, hBdef, Finset.mem_univ,
      true_and, ne_eq]
    tauto
  have hsplit : (∑ p ∈ (A ×ˢ B).filter (fun p : V × V => p.1 = p.2), g p)
      + (∑ p ∈ (A ×ˢ B).filter (fun p : V × V => ¬ (p.1 = p.2)), g p)
      = ∑ p ∈ A ×ˢ B, g p := Finset.sum_filter_add_sum_filter_not _ _ _
  have hdcard : ((A ×ˢ B).filter (fun p : V × V => p.1 = p.2)).card ≤ Fintype.card V := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun p => p.1) (fun p _ => Finset.mem_univ _) ?_
    intro p hp q hq h
    have hp' : p.1 = p.2 := (Finset.mem_filter.mp hp).2
    have hq' : q.1 = q.2 := (Finset.mem_filter.mp hq).2
    have h1 : p.1 = q.1 := h
    exact Prod.ext h1 (by rw [← hp', ← hq']; exact h1)
  have hbnd : ∀ p : V × V, |g p| ≤ M := fun p => abs_zoomIn_le hM0 hM
  have hdiag : |∑ p ∈ (A ×ˢ B).filter (fun p : V × V => p.1 = p.2), g p|
      ≤ (Fintype.card V : ℝ) * M := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum fun p _ => hbnd p) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdcard) hM0
  rw [hprod, hoff]
  calc |(∑ p ∈ A ×ˢ B, g p)
          - ∑ p ∈ (A ×ˢ B).filter (fun p : V × V => ¬ (p.1 = p.2)), g p|
      = |∑ p ∈ (A ×ˢ B).filter (fun p : V × V => p.1 = p.2), g p| := by
        congr 1
        linarith [hsplit]
    _ ≤ (Fintype.card V : ℝ) * M := hdiag

open Boolean
omit [DecidableEq V] in
open Classical in
/-- `card_filter_translate` at an arbitrary `φ₁`-value: translating along `w` fixes `φ₁` and
flips `φ₂`. -/
theorem card_filter_translate' {φ₁ φ₂ : V →ₗ[F2] F2} {w : V} (hw1 : φ₁ w = 0)
    (hw2 : φ₂ w = 1) (a b : F2) :
    (Finset.univ.filter (fun x : V => φ₁ x = b ∧ φ₂ x = a)).card
      = (Finset.univ.filter (fun x : V => φ₁ x = b ∧ φ₂ x = a + 1)).card := by
  classical
  refine Finset.card_nbij' (fun x => x + w) (fun x => x + w) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx1, hx2⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [map_add, hx1, hw1, add_zero], by rw [map_add, hx2, hw2]⟩
  · intro x hx
    obtain ⟨hx1, hx2⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [map_add, hx1, hw1, add_zero], ?_⟩
    rw [map_add, hx2, hw2, add_assoc]
    simp [add_self_eq_zero_f2]
  · intro x _
    show x + w + w = x
    rw [add_assoc, add_self_eq_zero_f2, add_zero]
  · intro x _
    show x + w + w = x
    rw [add_assoc, add_self_eq_zero_f2, add_zero]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- The common kernel of two distinct nonzero functionals holds a quarter of `V`. -/
theorem four_mul_card_filter_both_zero {φ₁ φ₂ : V →ₗ[F2] F2} (h₁ : φ₁ ≠ 0) (h₂ : φ₂ ≠ 0)
    (hne : φ₁ ≠ φ₂) :
    4 * (Finset.univ.filter (fun x : V => φ₁ x = 0 ∧ φ₂ x = 0)).card = Fintype.card V := by
  classical
  obtain ⟨w, hw1, hw2⟩ := exists_ker_witness h₂ hne
  have hflip := card_filter_translate' (φ₁ := φ₁) (φ₂ := φ₂) hw1 hw2 0 0
  have hzo : (0 : F2) + 1 = 1 := by decide
  rw [hzo] at hflip
  have hsplit : (Finset.univ.filter (fun x : V => φ₁ x = 0 ∧ φ₂ x = 0)).card
      + (Finset.univ.filter (fun x : V => φ₁ x = 0 ∧ φ₂ x = 1)).card
      = (Finset.univ.filter (fun x : V => φ₁ x = 0)).card := by
    have h1 : (Finset.univ.filter (fun x : V => φ₁ x = 0 ∧ φ₂ x = 0))
        = (Finset.univ.filter (fun x : V => φ₁ x = 0)).filter (fun x : V => φ₂ x = 0) := by
      rw [Finset.filter_filter]
    have h2 : (Finset.univ.filter (fun x : V => φ₁ x = 0 ∧ φ₂ x = 1))
        = (Finset.univ.filter (fun x : V => φ₁ x = 0)).filter
            (fun x : V => ¬ (φ₂ x = 0)) := by
      rw [Finset.filter_filter]
      refine Finset.filter_congr fun x _ => ⟨?_, ?_⟩
      · rintro ⟨ha, hb⟩
        exact ⟨ha, by rw [hb]; decide⟩
      · rintro ⟨ha, hb⟩
        exact ⟨ha, (f2_ne_zero_iff_eq_one _).mp hb⟩
    rw [h1, h2, Finset.card_filter_add_card_filter_not]
  have hcompl : (Finset.univ.filter (fun x : V => φ₁ x = 0)).card
      + (Finset.univ.filter (fun x : V => ¬ (φ₁ x = 0))).card = Fintype.card V := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hhalf := two_mul_card_filter_ne_zero φ₁ h₁
  simp only [ne_eq] at hhalf
  omega

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The common kernel of two distinct nonzero functionals has codimension `2`.** -/
theorem finrank_inf_ker_add_two {φ₁ φ₂ : V →ₗ[F2] F2} (h₁ : φ₁ ≠ 0) (h₂ : φ₂ ≠ 0)
    (hne : φ₁ ≠ φ₂) :
    Module.finrank F2 (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂ : Submodule F2 V) + 2
      = Module.finrank F2 V := by
  classical
  have hset : (Finset.univ.filter
      (fun x : V => x ∈ (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂ : Submodule F2 V)))
      = Finset.univ.filter (fun x : V => φ₁ x = 0 ∧ φ₂ x = 0) := by
    refine Finset.filter_congr fun x _ => ?_
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]
  have hcard : Nat.card (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂ : Submodule F2 V)
      = (Finset.univ.filter (fun x : V => φ₁ x = 0 ∧ φ₂ x = 0)).card := by
    rw [Nat.card_eq_fintype_card, ← hset, Fintype.card_subtype]
  have h4 := four_mul_card_filter_both_zero h₁ h₂ hne
  have hpow : Nat.card (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂ : Submodule F2 V)
      = 2 ^ Module.finrank F2 (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂ : Submodule F2 V) :=
    card_eq_two_pow_finrank
  have hV : Fintype.card V = 2 ^ Module.finrank F2 V := by
    rw [← Nat.card_eq_fintype_card]
    exact card_eq_two_pow_finrank
  have heq : 2 ^ (Module.finrank F2
      (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂ : Submodule F2 V) + 2)
      = 2 ^ Module.finrank F2 V := by
    rw [pow_add, ← hpow, hcard, ← hV]
    norm_num
    omega
  exact Nat.pow_right_injective (le_refl 2) heq

open Boolean
omit [DecidableEq V] in
open Classical in
/-- The zoom-out slice below `W` has `[dim W, ℓ]` members. -/
theorem card_grSlice_bot_eq_gauss2 (W : Submodule F2 V) :
    (grSlice ell (⊥ : Submodule F2 V) W).card = gauss2 (Module.finrank F2 W) ell := by
  have hbot : Module.finrank F2 (⊥ : Submodule F2 V) = 0 := by simp
  have h := card_grSlice_eq_gauss2 (bot_le : (⊥ : Submodule F2 V) ≤ W) (t := ell)
    (by rw [hbot]; omega)
  rwa [hbot, Nat.sub_zero, Nat.sub_zero] at h

omit [Fintype V] [DecidableEq V] in
/-- Over `F₂`, `φ₁ + φ₂ = 0` means `φ₁ = φ₂`. -/
theorem add_ne_zero_of_ne {φ₁ φ₂ : V →ₗ[F2] F2} (hne : φ₁ ≠ φ₂) : φ₁ + φ₂ ≠ 0 := by
  intro hc
  refine hne (LinearMap.ext fun x => ?_)
  have h := congrArg (fun f : V →ₗ[F2] F2 => f x) hc
  simp only [LinearMap.add_apply, LinearMap.zero_apply] at h
  exact (add_eq_zero_iff_eq_f2 (φ₁ x) (φ₂ x)).mp h |>.symm

open Boolean
open Classical in
/-- **TR17-094 Appendix E.1.**  The pair term over `U'`, in zoom-outs: the regrouping
`sum_pairs_sum_above_regroup` with every slice count named. -/
theorem sum_pairs_zoomIn_expand (hell : 2 ≤ ell) (hkl : ell < Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) {φ₁ φ₂ : V →ₗ[F2] F2} (h₁ : φ₁ ≠ 0) (h₂ : φ₂ ≠ 0)
    (hne : φ₁ ≠ φ₂) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V => φ₁ p.1 ≠ 0 ∧ φ₂ p.2 ≠ 0 ∧ p.1 ≠ p.2),
        zoomIn ell (Submodule.span F2 ({p.1, p.2} : Set V)) F
      = (((2 : ℝ) ^ (2 * ell - 2) - (2 : ℝ) ^ (ell - 2))
            * (gauss2 (Module.finrank F2 V) ell : ℝ) * grMu F
          - ((2 : ℝ) ^ (2 * ell - 2) - (2 : ℝ) ^ (ell - 2))
            * (gauss2 (Module.finrank F2 V - 1) ell : ℝ)
            * zoomOut ell (LinearMap.ker φ₁) F
          - ((2 : ℝ) ^ (2 * ell - 2) - (2 : ℝ) ^ (ell - 2))
            * (gauss2 (Module.finrank F2 V - 1) ell : ℝ)
            * zoomOut ell (LinearMap.ker φ₂) F
          + (2 : ℝ) ^ (2 * ell - 2) * (gauss2 (Module.finrank F2 V - 2) ell : ℝ)
            * zoomOut ell (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂) F
          - (2 : ℝ) ^ (ell - 2) * (gauss2 (Module.finrank F2 V - 1) ell : ℝ)
            * zoomOut ell (LinearMap.ker (φ₁ + φ₂)) F)
        / (gauss2 (Module.finrank F2 V - 2) (ell - 2) : ℝ) := by
  classical
  have hk1 : Module.finrank F2 (LinearMap.ker φ₁) = Module.finrank F2 V - 1 := by
    have h := finrank_assocHyperplane_add_one h₁
    unfold assocHyperplane at h
    omega
  have hk2 : Module.finrank F2 (LinearMap.ker φ₂) = Module.finrank F2 V - 1 := by
    have h := finrank_assocHyperplane_add_one h₂
    unfold assocHyperplane at h
    omega
  have hk3 : Module.finrank F2 (LinearMap.ker (φ₁ + φ₂)) = Module.finrank F2 V - 1 := by
    have h := finrank_assocHyperplane_add_one (add_ne_zero_of_ne hne)
    unfold assocHyperplane at h
    omega
  have hk12 : Module.finrank F2 (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂ : Submodule F2 V)
      = Module.finrank F2 V - 2 := by
    have h := finrank_inf_ker_add_two h₁ h₂ hne
    omega
  have hGr : (Fintype.card (GrVertex ell V) : ℝ)
      = (gauss2 (Module.finrank F2 V) ell : ℝ) := by
    rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
  rw [sum_pairs_zoomIn_eq hell (by omega) F φ₁ φ₂,
    sum_pairs_sum_above_regroup hell F φ₁ φ₂,
    sum_eq_card_mul_grMu (by omega) F, hGr,
    sum_grSlice_bot_eq (LinearMap.ker φ₁) F, sum_grSlice_bot_eq (LinearMap.ker φ₂) F,
    sum_grSlice_bot_eq (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂) F,
    sum_grSlice_bot_eq (LinearMap.ker (φ₁ + φ₂)) F,
    card_grSlice_bot_eq_gauss2 (LinearMap.ker φ₁),
    card_grSlice_bot_eq_gauss2 (LinearMap.ker φ₂),
    card_grSlice_bot_eq_gauss2 (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂),
    card_grSlice_bot_eq_gauss2 (LinearMap.ker (φ₁ + φ₂)), hk1, hk2, hk3, hk12]
  ring

/-! ### Gaussian-binomial input for the coefficient estimates of Appendix E.1

The three coefficient estimates of Appendix E.1's last paragraph.  Two of them rest on the
*column* recurrence `[n, m+1](2^{m+1} - 1) = [n, m](2^{n-m} - 1)`; Fact 2.11 and Fact 2.12
both move the upper index.  It follows from the two of them by
cancelling `2^n - 1`.
-/

/-- **The column recurrence.**  `[n, m+1]·(2^{m+1} - 1) = [n, m]·(2^{n-m} - 1)`, obtained by
composing `gauss2_mul_pow_sub_one` (which drops both indices) with `gauss2_pred_mul` (which
drops the upper one) and cancelling `2^n - 1`. -/
theorem gauss2_col_mul_real {n m : ℕ} (hmn : m < n) :
    (gauss2 n (m + 1) : ℝ) * ((2 : ℝ) ^ (m + 1) - 1)
      = (gauss2 n m : ℝ) * ((2 : ℝ) ^ (n - m) - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) - 1 := by
    have h : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    simp only [pow_one] at h
    linarith
  have h1 := gauss2_mul_pow_sub_one_real j m
  have h2 := gauss2_pred_mul_real j m
  -- `h2` is Fact 2.12 additively; put it in product form.
  have h2' : (gauss2 j m : ℝ) * ((2 : ℝ) ^ (j + 1) - 1)
      = (gauss2 (j + 1) m : ℝ) * ((2 : ℝ) ^ (j + 1 - m) - 1) := by linarith
  refine mul_right_cancel₀ hpos.ne' ?_
  calc (gauss2 (j + 1) (m + 1) : ℝ) * ((2 : ℝ) ^ (m + 1) - 1) * ((2 : ℝ) ^ (j + 1) - 1)
      = ((2 : ℝ) ^ (j + 1) - 1) * ((gauss2 j m : ℝ) * ((2 : ℝ) ^ (j + 1) - 1)) := by
        rw [h1]; ring
    _ = ((2 : ℝ) ^ (j + 1) - 1)
          * ((gauss2 (j + 1) m : ℝ) * ((2 : ℝ) ^ (j + 1 - m) - 1)) := by rw [h2']
    _ = (gauss2 (j + 1) m : ℝ) * ((2 : ℝ) ^ (j + 1 - m) - 1) * ((2 : ℝ) ^ (j + 1) - 1) := by
        ring

/-- **The `a - b` identity of Appendix E.1's last paragraph.**  Fact 2.11's second form gives
`2^{ℓ-2}[k-1, ℓ] = 2^{2ℓ-2}[k-2, ℓ] + 2^{ℓ-2}[k-2, ℓ-1]`, so the numerators of the first two
coefficients differ by exactly `2^{ℓ-2}[k-2, ℓ-1]` — which the column recurrence then turns
into `[k-2, ℓ-2](2^{k-ℓ}-1)/(2^{ℓ-1}-1)`, of size `2^{k-2ℓ+1}[k-2, ℓ-2]`. -/
theorem gauss2_ab_identity (e m : ℕ) :
    2 ^ e * gauss2 (m + 1) (e + 2)
      = 2 ^ (2 * e + 2) * gauss2 m (e + 2) + 2 ^ e * gauss2 m (e + 1) := by
  rw [gauss2_succ_succ' m (e + 1), show 2 * e + 2 = e + (e + 2) from by omega, pow_add]
  ring

/-! ### The five coefficients of Appendix E.1 are rational in `2^ℓ` and `2^k`

Writing `ℓ = e+2` and `k = ℓ+c`, every Gaussian binomial that Appendix E.1's coefficients
mention — `[k-2, ℓ-1]`, `[k-2, ℓ]`, `[k-1, ℓ]`, `[k-1, ℓ-1]`, `[k, ℓ]` — is `[k-2, ℓ-2]` times
an explicit rational function of `A = 2^ℓ` and `B = 2^k`.  Since `[k-2, ℓ-2]` is also the
normalizer `g`, it cancels out of every coefficient, and the three estimates of Appendix E.1 become
rational-function inequalities in `A` and `B`.  Explicitly, with `g = [k-2, ℓ-2]`:

* `[k-2, ℓ-1] = g·2(B-A)/(A(A-2))`,
* `[k-2, ℓ] = g·(B-A)(B-2A)/(A²(A-2)(A-1))`,
* `[k-1, ℓ] = g·(B-A)(B-2)/(A(A-2)(A-1))`,
* `[k-1, ℓ-1] = g·(B-2)/(A-2)`,
* `[k, ℓ] = g·(B-2)(B-1)/((A-2)(A-1))`.

Each is one instance of `gauss2_col_mul_real`, Fact 2.11 or Fact 2.12.
-/

/-- `[k-2, ℓ-1]·A(A-2) = g·2(B-A)`. -/
theorem gauss2_norm_pred (e c : ℕ) (hc : 2 ≤ c) :
    (gauss2 (e + c) (e + 1) : ℝ) * ((2 : ℝ) ^ (e + 2) * ((2 : ℝ) ^ (e + 2) - 2))
      = (gauss2 (e + c) e : ℝ) * (2 * ((2 : ℝ) ^ (e + c + 2) - (2 : ℝ) ^ (e + 2))) := by
  have h := gauss2_col_mul_real (n := e + c) (m := e) (by omega)
  rw [show e + c - e = c from by omega] at h
  have hA : (2 : ℝ) ^ (e + 2) * ((2 : ℝ) ^ (e + 2) - 2)
      = (2 : ℝ) ^ (e + 3) * ((2 : ℝ) ^ (e + 1) - 1) := by
    rw [show e + 3 = (e + 1) + 2 from by omega, show e + 2 = (e + 1) + 1 from by omega]
    ring
  have hB : 2 * ((2 : ℝ) ^ (e + c + 2) - (2 : ℝ) ^ (e + 2))
      = (2 : ℝ) ^ (e + 3) * ((2 : ℝ) ^ c - 1) := by
    rw [show e + c + 2 = (e + 3) + c - 1 from by omega]
    rw [show (e + 3) + c - 1 = (e + 2) + c from by omega, pow_add,
      show e + 3 = (e + 2) + 1 from by omega, pow_add]
    ring
  rw [hA, hB, ← mul_assoc, mul_comm ((gauss2 (e + c) (e + 1) : ℝ)) _, mul_assoc,
    ← mul_assoc ((gauss2 (e + c) e : ℝ)), mul_comm ((gauss2 (e + c) e : ℝ)), mul_assoc]
  exact congrArg (fun t => (2 : ℝ) ^ (e + 3) * t) h

/-- `[k-1, ℓ-1]·(A-2) = g·(B-2)`. -/
theorem gauss2_norm_pred_pred (e c : ℕ) (hc : 2 ≤ c) :
    (gauss2 (e + c + 1) (e + 1) : ℝ) * ((2 : ℝ) ^ (e + 2) - 2)
      = (gauss2 (e + c) e : ℝ) * ((2 : ℝ) ^ (e + c + 2) - 2) := by
  have h1 := gauss2_col_mul_real (n := e + c + 1) (m := e) (by omega)
  rw [show e + c + 1 - e = c + 1 from by omega] at h1
  have h2 := gauss2_pred_mul_real (e + c) e
  have h2' : (gauss2 (e + c) e : ℝ) * ((2 : ℝ) ^ (e + c + 1) - 1)
      = (gauss2 (e + c + 1) e : ℝ) * ((2 : ℝ) ^ (e + c + 1 - e) - 1) := by linarith
  rw [show e + c + 1 - e = c + 1 from by omega] at h2'
  have hA : (2 : ℝ) ^ (e + 2) - 2 = 2 * ((2 : ℝ) ^ (e + 1) - 1) := by
    rw [show e + 2 = (e + 1) + 1 from by omega, pow_succ]
    ring
  have hB : (2 : ℝ) ^ (e + c + 2) - 2 = 2 * ((2 : ℝ) ^ (e + c + 1) - 1) := by
    rw [show e + c + 2 = (e + c + 1) + 1 from by omega, pow_succ]
    ring
  rw [hA, hB]
  have : (gauss2 (e + c + 1) (e + 1) : ℝ) * ((2 : ℝ) ^ (e + 1) - 1)
      = (gauss2 (e + c) e : ℝ) * ((2 : ℝ) ^ (e + c + 1) - 1) := by
    rw [h1, ← h2']
  linarith [this]

/-! With `ℓ = e+2`, `k = ℓ+d+2`, `x = 2^ℓ` and `y = 2^{k-ℓ}` (so `2^k = xy`), the five
normalized identities read

`[k-2,ℓ-1](x-2) = 2g(y-1)`, `[k-2,ℓ](x-2)(x-1) = g(y-1)(y-2)`,
`[k-1,ℓ](x-2)(x-1) = g(y-1)(xy-2)`, `[k-1,ℓ-1](x-2) = g(xy-2)`,
`[k,ℓ](x-2)(x-1) = g(xy-2)(xy-1)`. -/

/-- `[k-2, ℓ-1](x-2) = 2g(y-1)`, from `gauss2_norm_pred` with the `2^ℓ` cancelled. -/
theorem gauss2_norm_one (e d : ℕ) :
    (gauss2 (e + d + 2) (e + 1) : ℝ) * ((2 : ℝ) ^ (e + 2) - 2)
      = (gauss2 (e + d + 2) e : ℝ) * (2 * ((2 : ℝ) ^ (d + 2) - 1)) := by
  have h := gauss2_norm_pred e (d + 2) (by omega)
  rw [show e + (d + 2) = e + d + 2 from by omega,
    show e + d + 2 + 2 = (e + 2) + (d + 2) from by omega,
    pow_add (2 : ℝ) (e + 2) (d + 2)] at h
  have hx : (0 : ℝ) < (2 : ℝ) ^ (e + 2) := by positivity
  refine mul_left_cancel₀ hx.ne' ?_
  calc (2 : ℝ) ^ (e + 2) * ((gauss2 (e + d + 2) (e + 1) : ℝ) * ((2 : ℝ) ^ (e + 2) - 2))
      = (gauss2 (e + d + 2) (e + 1) : ℝ)
          * ((2 : ℝ) ^ (e + 2) * ((2 : ℝ) ^ (e + 2) - 2)) := by ring
    _ = (gauss2 (e + d + 2) e : ℝ)
          * (2 * ((2 : ℝ) ^ (e + 2) * (2 : ℝ) ^ (d + 2) - (2 : ℝ) ^ (e + 2))) := h
    _ = (2 : ℝ) ^ (e + 2)
          * ((gauss2 (e + d + 2) e : ℝ) * (2 * ((2 : ℝ) ^ (d + 2) - 1))) := by ring

/-- `[k-2, ℓ](x-2)(x-1) = g(y-1)(y-2)`. -/
theorem gauss2_norm_two (e d : ℕ) :
    (gauss2 (e + d + 2) (e + 2) : ℝ)
        * (((2 : ℝ) ^ (e + 2) - 2) * ((2 : ℝ) ^ (e + 2) - 1))
      = (gauss2 (e + d + 2) e : ℝ)
          * (((2 : ℝ) ^ (d + 2) - 1) * ((2 : ℝ) ^ (d + 2) - 2)) := by
  have hcol := gauss2_col_mul_real (n := e + d + 2) (m := e + 1) (by omega)
  rw [show e + d + 2 - (e + 1) = d + 1 from by omega] at hcol
  have hy : (2 : ℝ) ^ (d + 1) - 1 = ((2 : ℝ) ^ (d + 2) - 2) / 2 := by
    rw [show d + 2 = (d + 1) + 1 from by omega, pow_succ]
    ring
  rw [hy] at hcol
  have hN1 := gauss2_norm_one e d
  have hstep : (gauss2 (e + d + 2) (e + 2) : ℝ) * ((2 : ℝ) ^ (e + 2) - 1)
        * ((2 : ℝ) ^ (e + 2) - 2)
      = (gauss2 (e + d + 2) (e + 1) : ℝ) * ((2 : ℝ) ^ (e + 2) - 2)
        * (((2 : ℝ) ^ (d + 2) - 2) / 2) := by
    rw [hcol]
    ring
  rw [hN1] at hstep
  linarith [hstep]

/-- `[k-1, ℓ](x-2)(x-1) = g(y-1)(xy-2)`, by Fact 2.11's second form. -/
theorem gauss2_norm_three (e d : ℕ) :
    (gauss2 (e + d + 3) (e + 2) : ℝ)
        * (((2 : ℝ) ^ (e + 2) - 2) * ((2 : ℝ) ^ (e + 2) - 1))
      = (gauss2 (e + d + 2) e : ℝ)
          * (((2 : ℝ) ^ (d + 2) - 1)
              * ((2 : ℝ) ^ (e + 2) * (2 : ℝ) ^ (d + 2) - 2)) := by
  have hrec := gauss2_succ_succ' (e + d + 2) (e + 1)
  rw [show e + d + 2 + 1 = e + d + 3 from by omega] at hrec
  have hrecR : (gauss2 (e + d + 3) (e + 2) : ℝ)
      = (2 : ℝ) ^ (e + 2) * (gauss2 (e + d + 2) (e + 2) : ℝ)
        + (gauss2 (e + d + 2) (e + 1) : ℝ) := by exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) hrec
  have hN1 := gauss2_norm_one e d
  have hN2 := gauss2_norm_two e d
  rw [hrecR]
  linear_combination (2 : ℝ) ^ (e + 2) * hN2 + ((2 : ℝ) ^ (e + 2) - 1) * hN1

/-- `[k, ℓ](x-2)(x-1) = g(xy-2)(xy-1)`, by Fact 2.11's first form. -/
theorem gauss2_norm_four (e d : ℕ) :
    (gauss2 (e + d + 4) (e + 2) : ℝ)
        * (((2 : ℝ) ^ (e + 2) - 2) * ((2 : ℝ) ^ (e + 2) - 1))
      = (gauss2 (e + d + 2) e : ℝ)
          * (((2 : ℝ) ^ (e + 2) * (2 : ℝ) ^ (d + 2) - 2)
              * ((2 : ℝ) ^ (e + 2) * (2 : ℝ) ^ (d + 2) - 1)) := by
  have hrec := gauss2_succ_succ (e + d + 3) (e + 1)
  rw [show e + d + 3 + 1 = e + d + 4 from by omega,
    show e + d + 3 - (e + 1) = d + 2 from by omega] at hrec
  have hrecR : (gauss2 (e + d + 4) (e + 2) : ℝ)
      = (gauss2 (e + d + 3) (e + 2) : ℝ)
        + (2 : ℝ) ^ (d + 2) * (gauss2 (e + d + 3) (e + 1) : ℝ) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) hrec
  have hN3 := gauss2_norm_three e d
  have hN4 := gauss2_norm_pred_pred e (d + 2) (by omega)
  rw [show e + (d + 2) = e + d + 2 from by omega,
    show e + d + 2 + 1 = e + d + 3 from by omega,
    show e + d + 2 + 2 = (e + 2) + (d + 2) from by omega,
    pow_add (2 : ℝ) (e + 2) (d + 2)] at hN4
  rw [hrecR]
  linear_combination hN3 + ((2 : ℝ) ^ (d + 2) * ((2 : ℝ) ^ (e + 2) - 1)) * hN4

/-! ### Appendix E.1, first two estimates

In the closed forms above the two `O(2^{ℓ-k})` claims are exact cancellations:
`a - b = -2(B-A)/(B²(A-2))` and `c₁ - e = 2(B-A)/(B²(A-1))`, both at most `4/(AB)`.
-/

/-- **Appendix E.1, "the difference between the first two is `O(2^{ℓ-k})`".**  Exactly,
`a - b = -2(B-A)/(B²(A-2))`. -/
theorem coeff_ab_bound {A B : ℝ} (hA : 4 ≤ A) (hB : 2 * A ≤ B) :
    |(B - A) * (B - 2 * A) / (B ^ 2 * (A - 1) * (A - 2))
        - (B - A) * (B - 2) / (B ^ 2 * (A - 1) * (A - 2))|
      ≤ 4 / (A * B) := by
  have hApos : (0 : ℝ) < A := by linarith
  have hBpos : (0 : ℝ) < B := by linarith
  have hA1 : (0 : ℝ) < A - 1 := by linarith
  have hA2 : (0 : ℝ) < A - 2 := by linarith
  have hdiff : (B - A) * (B - 2 * A) / (B ^ 2 * (A - 1) * (A - 2))
      - (B - A) * (B - 2) / (B ^ 2 * (A - 1) * (A - 2))
      = -(2 * (B - A) / (B ^ 2 * (A - 2))) := by
    field_simp
    ring
  have hBA : (0 : ℝ) ≤ B - A := by linarith
  rw [hdiff, abs_neg,
    abs_of_nonneg (div_nonneg (by linarith) (mul_nonneg (sq_nonneg B) hA2.le)),
    div_le_div_iff₀ (mul_pos (pow_pos hBpos 2) hA2) (mul_pos hApos hBpos)]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ A - 4) hBpos.le, hApos, hBpos, hBA,
    sq_nonneg A]

/-- **Appendix E.1, "the coefficient in the third line is `O(2^{ℓ-k})`".**  Exactly,
`c₁ - e = 2(B-A)/(B²(A-1))`. -/
theorem coeff_ce_bound {A B : ℝ} (hA : 4 ≤ A) (hB : 2 * A ≤ B) :
    |(B - A) / (B * (A - 1)) - (B - A) * (B - 2) / (B ^ 2 * (A - 1))| ≤ 4 / (A * B) := by
  have hApos : (0 : ℝ) < A := by linarith
  have hBpos : (0 : ℝ) < B := by linarith
  have hA1 : (0 : ℝ) < A - 1 := by linarith
  have hdiff : (B - A) / (B * (A - 1)) - (B - A) * (B - 2) / (B ^ 2 * (A - 1))
      = 2 * (B - A) / (B ^ 2 * (A - 1)) := by
    field_simp
    ring
  have hBA : (0 : ℝ) ≤ B - A := by linarith
  rw [hdiff,
    abs_of_nonneg (div_nonneg (by linarith) (mul_nonneg (sq_nonneg B) hA1.le)),
    div_le_div_iff₀ (mul_pos (pow_pos hBpos 2) hA1) (mul_pos hApos hBpos)]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ A - 2) hBpos.le, hApos, hBpos, hBA,
    sq_nonneg A]

/-- **Appendix E.1, third estimate, the one erratum E67 corrects.**  `b - c₂` is *not* `O(2^{ℓ-k})`;
its exact value is `(B-A)·N/D` with

`N = -2B³ + (4A³ - 10A² + 16A)B² - (8A³ - 4A² + 12A)B + 8A³`,
`D = B²(A-1)(A-2)·A(B-2)(AB - 3B + 2A²)`,

whose leading behaviour is `-2B⁴/(A⁴B⁴) = -2/A⁴`.  Under `k ≥ 4ℓ+1` — that is `B ≥ 2A⁴`,
which is `lemma74`'s dimension hypothesis — the crude bounds `|N| ≤ 4B³` and `D ≥ A⁴B⁴/16`
give `|b - c₂| ≤ 128/A⁴`.  (The true supremum is `≈ 4.9/A⁴` at `ℓ = 3`, falling to `2/A⁴`.)

Without a `k`-versus-`ℓ` hypothesis no such bound holds: at `k = ℓ+2` the ratio
`|b-c₂|·A⁴` already grows like `A²`. -/
theorem coeff_bc2_bound {A B : ℝ} (hA : 8 ≤ A) (hB : 2 * A ^ 4 ≤ B) :
    |(B - A) * (B - 2) / (B ^ 2 * (A - 1) * (A - 2))
        - (B - A) * (B - 2 * A) / (A * (B - 2) * (A * B - 3 * B + 2 * A ^ 2))|
      ≤ 128 / A ^ 4 := by
  have hApos : (0 : ℝ) < A := by linarith
  have hA1 : (0 : ℝ) < A - 1 := by linarith
  have hA2 : (0 : ℝ) < A - 2 := by linarith
  have hA3le : A ≤ A ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg hApos.le (by linarith : (0 : ℝ) ≤ A - 1))
      (by linarith : (0 : ℝ) ≤ A + 1)]
  have hA2le : A ^ 2 ≤ A ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg hApos.le hApos.le) (by linarith : (0 : ℝ) ≤ A - 1)]
  have hA3B : 16 * A ^ 3 ≤ B := by nlinarith
  have hBpos : (0 : ℝ) < B := by nlinarith
  have hB1 : (1 : ℝ) ≤ B := by nlinarith
  have hB2 : (0 : ℝ) < B - 2 := by nlinarith
  have hBsq : B ^ 2 ≤ B ^ 3 := by nlinarith
  have hB0 : B ≤ B ^ 3 := by nlinarith
  have hlin : (0 : ℝ) < A * B - 3 * B + 2 * A ^ 2 := by nlinarith
  -- Monomial bounds, all linear consequences of `16 A³ ≤ B`.
  have hp1 : A ^ 3 * B ^ 2 ≤ B ^ 3 / 16 := by nlinarith [sq_nonneg B]
  have hp2 : A ^ 3 * B ≤ B ^ 2 / 16 := by nlinarith
  have hp3 : A ^ 2 * B ^ 2 ≤ B ^ 3 / 16 := by nlinarith [sq_nonneg B]
  have hp4 : A * B ^ 2 ≤ B ^ 3 / 16 := by nlinarith [sq_nonneg B]
  have hp5 : A * B ≤ B ^ 2 / 16 := by nlinarith
  have hp6 : A ^ 2 * B ≤ B ^ 2 / 16 := by nlinarith
  have hp7 : A ^ 3 ≤ B / 16 := by linarith
  -- The numerator polynomial and its bound.
  have hNle : |(-2 * B ^ 3 + (4 * A ^ 3 - 10 * A ^ 2 + 16 * A) * B ^ 2
      - (8 * A ^ 3 - 4 * A ^ 2 + 12 * A) * B + 8 * A ^ 3)| ≤ 4 * B ^ 3 := by
    rw [abs_le]
    constructor <;> nlinarith [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hBsq, hB0]
  have hBA : |B - A| ≤ B := by
    rw [abs_of_nonneg (by nlinarith : (0 : ℝ) ≤ B - A)]
    linarith
  have hnum : |(B - A) * (-2 * B ^ 3 + (4 * A ^ 3 - 10 * A ^ 2 + 16 * A) * B ^ 2
      - (8 * A ^ 3 - 4 * A ^ 2 + 12 * A) * B + 8 * A ^ 3)| ≤ 4 * B ^ 4 := by
    rw [abs_mul]
    calc |B - A| * |(-2 * B ^ 3 + (4 * A ^ 3 - 10 * A ^ 2 + 16 * A) * B ^ 2
            - (8 * A ^ 3 - 4 * A ^ 2 + 12 * A) * B + 8 * A ^ 3)|
        ≤ B * (4 * B ^ 3) :=
          mul_le_mul hBA hNle (abs_nonneg _) hBpos.le
      _ = 4 * B ^ 4 := by ring
  -- The denominator and its bound.
  have hd1 : (0 : ℝ) < B ^ 2 * (A - 1) * (A - 2) :=
    mul_pos (mul_pos (pow_pos hBpos 2) hA1) hA2
  have hd2 : (0 : ℝ) < A * (B - 2) * (A * B - 3 * B + 2 * A ^ 2) :=
    mul_pos (mul_pos hApos hB2) hlin
  have hD : (0 : ℝ) < (B ^ 2 * (A - 1) * (A - 2))
      * (A * (B - 2) * (A * B - 3 * B + 2 * A ^ 2)) := mul_pos hd1 hd2
  have hden : A ^ 4 * B ^ 4 / 16
      ≤ (B ^ 2 * (A - 1) * (A - 2)) * (A * (B - 2) * (A * B - 3 * B + 2 * A ^ 2)) := by
    calc A ^ 4 * B ^ 4 / 16
        = (B ^ 2 * (A / 2) * (A / 2)) * (A * (B / 2) * (A * B / 2)) := by ring
      _ ≤ (B ^ 2 * (A - 1) * (A - 2))
            * (A * (B - 2) * (A * B - 3 * B + 2 * A ^ 2)) := by
          gcongr <;> nlinarith
  have hAne : A ≠ 0 := hApos.ne'
  have hBne : B ≠ 0 := hBpos.ne'
  have hA1ne : A - 1 ≠ 0 := hA1.ne'
  have hA2ne : A - 2 ≠ 0 := hA2.ne'
  have hB2ne : B - 2 ≠ 0 := hB2.ne'
  have hlinne : A * B - 3 * B + 2 * A ^ 2 ≠ 0 := hlin.ne'
  have hEq : (B - A) * (B - 2) / (B ^ 2 * (A - 1) * (A - 2))
      - (B - A) * (B - 2 * A) / (A * (B - 2) * (A * B - 3 * B + 2 * A ^ 2))
      = ((B - A) * (-2 * B ^ 3 + (4 * A ^ 3 - 10 * A ^ 2 + 16 * A) * B ^ 2
            - (8 * A ^ 3 - 4 * A ^ 2 + 12 * A) * B + 8 * A ^ 3))
        / ((B ^ 2 * (A - 1) * (A - 2))
            * (A * (B - 2) * (A * B - 3 * B + 2 * A ^ 2))) := by
    rw [div_sub_div _ _ hd1.ne' hd2.ne']
    congr 1
    ring
  rw [hEq, abs_div, abs_of_pos hD,
    div_le_div_iff₀ hD (by positivity : (0 : ℝ) < A ^ 4)]
  calc |(B - A) * (-2 * B ^ 3 + (4 * A ^ 3 - 10 * A ^ 2 + 16 * A) * B ^ 2
          - (8 * A ^ 3 - 4 * A ^ 2 + 12 * A) * B + 8 * A ^ 3)| * A ^ 4
      ≤ (4 * B ^ 4) * A ^ 4 := mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = 64 * (A ^ 4 * B ^ 4 / 16) := by ring
    _ ≤ 64 * ((B ^ 2 * (A - 1) * (A - 2))
          * (A * (B - 2) * (A * B - 3 * B + 2 * A ^ 2))) := by linarith
    _ ≤ 128 * ((B ^ 2 * (A - 1) * (A - 2))
          * (A * (B - 2) * (A * B - 3 * B + 2 * A ^ 2))) := by linarith

/-- **The numerical step in the proof of Lemma 7.4.**  Once equation (30), the `U → U'` diagonal
and `sum_pairs_zoomIn_expand` have put `f̂_{≈2}` within `40‖F‖_∞/2^k` of

`a·W₁₂ - (b+e)(W₁+W₂) - b·W₃ + c₁(W₁+W₂)`

— the coefficients in closed form, `W` the centred zoom-out defects — replacing the whole
thing by `c₂·(W₁₂ - (W₃+W₁+W₂))` costs only what the three estimates of Appendix E.1 allow:
`|a-c₂| , |(c₁-e)-(b-c₂)| ≤ 4/(AB) + 2^7/A⁴` and `|b-c₂| ≤ 2^7/A⁴`.  The total fits inside
`(A⁴/B + 2^{11}/A⁴)‖F‖_∞`. -/
theorem lemma74_numeric {f W1 W2 W3 W12 M A B : ℝ} (hM0 : 0 ≤ M)
    (hA : 8 ≤ A) (hAB : 2 * A ^ 4 ≤ B)
    (hW1 : |W1| ≤ 2 * M) (hW2 : |W2| ≤ 2 * M) (hW3 : |W3| ≤ 2 * M) (hW12 : |W12| ≤ 2 * M)
    (hf : |f - ((B - A) * (B - 2 * A) / (B ^ 2 * (A - 1) * (A - 2)) * W12
        - (B - A) * (B - 2) / (B ^ 2 * (A - 2)) * (W1 + W2)
        - (B - A) * (B - 2) / (B ^ 2 * (A - 1) * (A - 2)) * W3
        + (B - A) / (B * (A - 1)) * (W1 + W2))| ≤ 40 * M / B) :
    |f - (B - A) * (B - 2 * A) / (A * (B - 2) * (A * B - 3 * B + 2 * A ^ 2))
        * (W12 - (W3 + W1 + W2))|
      ≤ (A ^ 4 / B + 2 ^ 11 / A ^ 4) * M := by
  have hApos : (0 : ℝ) < A := by linarith
  have hA1 : (0 : ℝ) < A - 1 := by linarith
  have hA2 : (0 : ℝ) < A - 2 := by linarith
  have hA4le : A ≤ A ^ 4 := by nlinarith [sq_nonneg A, sq_nonneg (A - 1)]
  have hAB2 : 2 * A ≤ B := by linarith
  have hBpos : (0 : ℝ) < B := by linarith
  have hab := coeff_ab_bound (by linarith : (4 : ℝ) ≤ A) hAB2
  have hce := coeff_ce_bound (by linarith : (4 : ℝ) ≤ A) hAB2
  have hbc := coeff_bc2_bound hA hAB
  -- `b + e` in closed form.
  have hbe : (B - A) * (B - 2) / (B ^ 2 * (A - 2))
      = (B - A) * (B - 2) / (B ^ 2 * (A - 1) * (A - 2))
        + (B - A) * (B - 2) / (B ^ 2 * (A - 1)) := by
    field_simp
    ring
  -- The three coefficient gaps.
  have hgap1 : |(B - A) * (B - 2 * A) / (B ^ 2 * (A - 1) * (A - 2))
      - (B - A) * (B - 2 * A) / (A * (B - 2) * (A * B - 3 * B + 2 * A ^ 2))|
      ≤ 4 / (A * B) + 2 ^ 7 / A ^ 4 := by
    calc |(B - A) * (B - 2 * A) / (B ^ 2 * (A - 1) * (A - 2))
            - (B - A) * (B - 2 * A) / (A * (B - 2) * (A * B - 3 * B + 2 * A ^ 2))|
        ≤ |(B - A) * (B - 2 * A) / (B ^ 2 * (A - 1) * (A - 2))
              - (B - A) * (B - 2) / (B ^ 2 * (A - 1) * (A - 2))|
            + |(B - A) * (B - 2) / (B ^ 2 * (A - 1) * (A - 2))
              - (B - A) * (B - 2 * A) / (A * (B - 2) * (A * B - 3 * B + 2 * A ^ 2))| := by
          exact abs_sub_le _ _ _
      _ ≤ 4 / (A * B) + 2 ^ 7 / A ^ 4 := by
          have h128 : (128 : ℝ) / A ^ 4 = 2 ^ 7 / A ^ 4 := by norm_num
          rw [← h128]
          exact add_le_add hab hbc
  have hgap2 : |(B - A) / (B * (A - 1)) - (B - A) * (B - 2) / (B ^ 2 * (A - 1))
      - ((B - A) * (B - 2) / (B ^ 2 * (A - 1) * (A - 2))
        - (B - A) * (B - 2 * A) / (A * (B - 2) * (A * B - 3 * B + 2 * A ^ 2)))|
      ≤ 4 / (A * B) + 2 ^ 7 / A ^ 4 := by
    have h128 : (128 : ℝ) / A ^ 4 = 2 ^ 7 / A ^ 4 := by norm_num
    rw [← h128]
    exact le_trans (abs_sub _ _) (add_le_add hce hbc)
  -- Regroup and apply the triangle inequality.
  have hkey : f - (B - A) * (B - 2 * A) / (A * (B - 2) * (A * B - 3 * B + 2 * A ^ 2))
        * (W12 - (W3 + W1 + W2))
      = (f - ((B - A) * (B - 2 * A) / (B ^ 2 * (A - 1) * (A - 2)) * W12
          - ((B - A) * (B - 2) / (B ^ 2 * (A - 1) * (A - 2))
            + (B - A) * (B - 2) / (B ^ 2 * (A - 1))) * (W1 + W2)
          - (B - A) * (B - 2) / (B ^ 2 * (A - 1) * (A - 2)) * W3
          + (B - A) / (B * (A - 1)) * (W1 + W2)))
        + ((B - A) * (B - 2 * A) / (B ^ 2 * (A - 1) * (A - 2))
            - (B - A) * (B - 2 * A) / (A * (B - 2) * (A * B - 3 * B + 2 * A ^ 2))) * W12
        + ((B - A) * (B - 2 * A) / (A * (B - 2) * (A * B - 3 * B + 2 * A ^ 2))
            - (B - A) * (B - 2) / (B ^ 2 * (A - 1) * (A - 2))) * W3
        + ((B - A) / (B * (A - 1)) - (B - A) * (B - 2) / (B ^ 2 * (A - 1))
            - ((B - A) * (B - 2) / (B ^ 2 * (A - 1) * (A - 2))
              - (B - A) * (B - 2 * A)
                / (A * (B - 2) * (A * B - 3 * B + 2 * A ^ 2)))) * (W1 + W2) := by
    ring
  rw [hkey, ← hbe]
  have hW12' : |W1 + W2| ≤ 4 * M := le_trans (abs_add_le _ _) (by linarith)
  have hbc' : |(B - A) * (B - 2 * A) / (A * (B - 2) * (A * B - 3 * B + 2 * A ^ 2))
      - (B - A) * (B - 2) / (B ^ 2 * (A - 1) * (A - 2))| ≤ 2 ^ 7 / A ^ 4 := by
    rw [abs_sub_comm]
    have h128 : (128 : ℝ) / A ^ 4 = 2 ^ 7 / A ^ 4 := by norm_num
    rw [← h128]
    exact hbc
  have hMnn : (0 : ℝ) ≤ 2 * M := by linarith
  have hst : |f - ((B - A) * (B - 2 * A) / (B ^ 2 * (A - 1) * (A - 2)) * W12
        - (B - A) * (B - 2) / (B ^ 2 * (A - 2)) * (W1 + W2)
        - (B - A) * (B - 2) / (B ^ 2 * (A - 1) * (A - 2)) * W3
        + (B - A) / (B * (A - 1)) * (W1 + W2))
      + ((B - A) * (B - 2 * A) / (B ^ 2 * (A - 1) * (A - 2))
          - (B - A) * (B - 2 * A) / (A * (B - 2) * (A * B - 3 * B + 2 * A ^ 2))) * W12
      + ((B - A) * (B - 2 * A) / (A * (B - 2) * (A * B - 3 * B + 2 * A ^ 2))
          - (B - A) * (B - 2) / (B ^ 2 * (A - 1) * (A - 2))) * W3
      + ((B - A) / (B * (A - 1)) - (B - A) * (B - 2) / (B ^ 2 * (A - 1))
          - ((B - A) * (B - 2) / (B ^ 2 * (A - 1) * (A - 2))
            - (B - A) * (B - 2 * A)
              / (A * (B - 2) * (A * B - 3 * B + 2 * A ^ 2)))) * (W1 + W2)|
      ≤ 40 * M / B + (4 / (A * B) + 2 ^ 7 / A ^ 4) * (2 * M)
        + 2 ^ 7 / A ^ 4 * (2 * M) + (4 / (A * B) + 2 ^ 7 / A ^ 4) * (4 * M) := by
    refine le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_add_le _ _)
      (add_le_add (le_trans (abs_add_le _ _) (add_le_add hf ?_)) ?_)) ?_)
    · rw [abs_mul]
      exact mul_le_mul hgap1 hW12 (abs_nonneg _) (by positivity)
    · rw [abs_mul]
      exact mul_le_mul hbc' hW3 (abs_nonneg _) (by positivity)
    · rw [abs_mul]
      exact mul_le_mul hgap2 hW12' (abs_nonneg _) (by positivity)
  refine le_trans hst ?_
  have hAB4 : (4096 : ℝ) ≤ A ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) hA 4
    norm_num at h
    linarith
  have h1 : 4 / (A * B) ≤ 1 / B := by
    rw [div_le_div_iff₀ (by positivity) hBpos]
    nlinarith
  have hA4pos : (0 : ℝ) < A ^ 4 := by positivity
  have hmain : 40 * M / B + (1 / B + 2 ^ 7 / A ^ 4) * (2 * M) + 2 ^ 7 / A ^ 4 * (2 * M)
      + (1 / B + 2 ^ 7 / A ^ 4) * (4 * M)
      ≤ (A ^ 4 / B + 2 ^ 11 / A ^ 4) * M := by
    have hb1 : 46 * (M / B) ≤ A ^ 4 / B * M := by
      rw [div_mul_eq_mul_div, mul_comm ((A : ℝ) ^ 4) M, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith) hBpos.le
    have hb2 : 1024 * (M / A ^ 4) ≤ 2 ^ 11 / A ^ 4 * M := by
      rw [div_mul_eq_mul_div, mul_comm ((2 : ℝ) ^ 11) M, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith) hA4pos.le
    have he1 : (1 / B) * (2 * M) = 2 * (M / B) := by ring
    have he2 : (1 / B) * (4 * M) = 4 * (M / B) := by ring
    have he3 : (2 : ℝ) ^ 7 / A ^ 4 * (2 * M) = 256 * (M / A ^ 4) := by
      rw [div_mul_eq_mul_div]
      ring
    have he4 : (2 : ℝ) ^ 7 / A ^ 4 * (4 * M) = 512 * (M / A ^ 4) := by
      rw [div_mul_eq_mul_div]
      ring
    have he0 : 40 * M / B = 40 * (M / B) := by ring
    linarith [hb1, hb2, he0, he1, he2, he3, he4]
  refine le_trans (add_le_add (add_le_add (add_le_add le_rfl ?_) le_rfl) ?_) hmain
  · exact mul_le_mul_of_nonneg_right (by linarith [h1]) hMnn
  · exact mul_le_mul_of_nonneg_right (by linarith [h1]) (by linarith : (0 : ℝ) ≤ 4 * M)

open Boolean
open Classical in
/-- **TR17-094 equation (30)**.  For distinct nonzero `φ₁, φ₂`, `ℓ ≥ 2`, `ℓ < k` and `|F| ≤ M`,
up to an error of at most `32M/2^k`,

`f̂_{≈2}(φ₁, φ₂) = (E_{(x,y) ∈ U}[μ_{Span(x,y),in}] - μ) + f̂_{≈1}(φ₁) + f̂_{≈1}(φ₂)`,

where `U = {(x, y) : φ₁ x ≠ 0, φ₂ y ≠ 0}` has `|U| = 2^{2k}/4` points.

The proof expands `f_{≈2}` on `U` as the inclusion–exclusion `planeIE`: the
`Span(x+y)` term collapses to `μ` by Proposition E.1 (`sum_quadrant_zoomIn_add`), and each
single-point term is `|U|·μ` corrected by the level-one Fourier coefficient
(`sum_filter_zoomIn_span_singleton`), which Lemma 4.2 identifies with
`c₁(k,ℓ)(μ_{ker φ,out} - μ)`.  The remaining pair term
`E_{(x,y) ∈ U}[μ_{Span(x,y),in}]` is computed in the rest of Appendix E.1, and `lemma74_combine`
combines the error terms. -/
theorem abs_fourierCoeff2_sub_equation30_le (hell : 2 ≤ ell)
    (hkl : ell < Module.finrank F2 V) (F : GrVertex ell V → ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ L, |F L| ≤ M) {φ₁ φ₂ : V →ₗ[F2] F2} (h₁ : φ₁ ≠ 0) (h₂ : φ₂ ≠ 0)
    (hne : φ₁ ≠ φ₂) :
    |fourierCoeff2 (fApprox2 ell F) φ₁ φ₂
        - ((4 * (∑ x ∈ Finset.univ.filter (fun x : V => φ₁ x ≠ 0),
                  ∑ y ∈ Finset.univ.filter (fun y : V => φ₂ y ≠ 0),
                    zoomIn ell (Submodule.span F2 ({x, y} : Set V)) F)
              / ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) - grMu F)
            + fourierCoeff (pointFun (fApprox ell F 1)) φ₁
            + fourierCoeff (pointFun (fApprox ell F 1)) φ₂)|
      ≤ 32 * M / (Fintype.card V : ℝ) := by
  classical
  have hVne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hSx := sum_filter_zoomIn_span_singleton (V := V) (ell := ell) (by omega) (by omega) F φ₁
  have hSy := sum_filter_zoomIn_span_singleton (V := V) (ell := ell) (by omega) (by omega) F φ₂
  have hSz := sum_quadrant_zoomIn_add (V := V) (ell := ell) (by omega) (by omega) F h₂ hne
  have hcA := two_mul_card_filter_ne_zero φ₁ h₁
  have hcB := two_mul_card_filter_ne_zero φ₂ h₂
  set A := Finset.univ.filter (fun x : V => φ₁ x ≠ 0) with hAdef
  set B := Finset.univ.filter (fun y : V => φ₂ y ≠ 0) with hBdef
  have hAv : (A.card : ℝ) = (Fintype.card V : ℝ) / 2 := by
    have hc : ((2 * A.card : ℕ) : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hcA
    push_cast at hc
    linarith
  have hBv : (B.card : ℝ) = (Fintype.card V : ℝ) / 2 := by
    have hc : ((2 * B.card : ℕ) : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hcB
    push_cast at hc
    linarith
  -- Expand the inclusion–exclusion sum over the quadrant.
  have hin : ∀ x ∈ A, ∑ y ∈ B, planeIE ell F x y
      = (∑ y ∈ B, zoomIn ell (Submodule.span F2 ({x, y} : Set V)) F)
        - (B.card : ℝ) * zoomIn ell (Submodule.span F2 ({x} : Set V)) F
        - (∑ y ∈ B, zoomIn ell (Submodule.span F2 ({y} : Set V)) F)
        - (∑ y ∈ B, zoomIn ell (Submodule.span F2 ({x + y} : Set V)) F)
        + 2 * (B.card : ℝ) * grMu F := by
    intro x _
    unfold planeIE
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul]
    ring
  have hIE : ∑ x ∈ A, ∑ y ∈ B, planeIE ell F x y
      = (∑ x ∈ A, ∑ y ∈ B, zoomIn ell (Submodule.span F2 ({x, y} : Set V)) F)
        - (B.card : ℝ) * (∑ x ∈ A, zoomIn ell (Submodule.span F2 ({x} : Set V)) F)
        - (A.card : ℝ) * (∑ y ∈ B, zoomIn ell (Submodule.span F2 ({y} : Set V)) F)
        - (∑ x ∈ A, ∑ y ∈ B, zoomIn ell (Submodule.span F2 ({x + y} : Set V)) F)
        + 2 * (A.card : ℝ) * (B.card : ℝ) * grMu F := by
    rw [Finset.sum_congr rfl hin]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hkey : 4 * (∑ x ∈ A, ∑ y ∈ B, planeIE ell F x y)
        / ((Fintype.card V : ℝ) * (Fintype.card V : ℝ))
      = (4 * (∑ x ∈ A, ∑ y ∈ B, zoomIn ell (Submodule.span F2 ({x, y} : Set V)) F)
            / ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) - grMu F)
          + fourierCoeff (pointFun (fApprox ell F 1)) φ₁
          + fourierCoeff (pointFun (fApprox ell F 1)) φ₂ := by
    rw [hIE, hSx, hSy, hSz, hAv, hBv]
    field_simp
    ring
  rw [← hkey]
  exact abs_fourierCoeff2_sub_quadrant_le hell hkl F hM0 hM φ₁ φ₂

/-- **TR17-094 Lemma 7.4.**  The level-two analogue of Lemma 4.2's constant:
`c₂(k, ℓ) = [k-2 ℓ] / ([k ℓ] - 3[k-1 ℓ] + 2[k-1 ℓ-1]) = 2^{-2ℓ} + O(2^{-3ℓ})`. -/
def c2Coeff (k ell : ℕ) : ℝ :=
  (gauss2 (k - 2) ell : ℝ)
    / ((gauss2 k ell : ℝ) - 3 * (gauss2 (k - 1) ell : ℝ) + 2 * (gauss2 (k - 1) (ell - 1) : ℝ))

/-- **`c₂` in closed form.**  With `ℓ = e+2`, `k = ℓ+d+2`, `A = 2^ℓ`, `B = 2^k`, the five
normalized Gaussian identities make `[k-2, ℓ-2]` cancel out of `c₂`, leaving

`c₂(k, ℓ) = (B-A)(B-2A) / (A(B-2)(AB - 3B + 2A²))`.

This is the coefficient the three estimates of Appendix E.1 compare against. -/
theorem c2Coeff_closed_form (e d : ℕ) :
    c2Coeff (e + d + 4) (e + 2)
      = ((2 : ℝ) ^ (e + d + 4) - (2 : ℝ) ^ (e + 2))
          * ((2 : ℝ) ^ (e + d + 4) - 2 * (2 : ℝ) ^ (e + 2))
        / ((2 : ℝ) ^ (e + 2) * ((2 : ℝ) ^ (e + d + 4) - 2)
            * ((2 : ℝ) ^ (e + 2) * (2 : ℝ) ^ (e + d + 4)
              - 3 * (2 : ℝ) ^ (e + d + 4) + 2 * ((2 : ℝ) ^ (e + 2)) ^ 2)) := by
  have hXY : (2 : ℝ) ^ (e + d + 4) = (2 : ℝ) ^ (e + 2) * (2 : ℝ) ^ (d + 2) := by
    rw [← pow_add]
    congr 1
    omega
  have hX : (4 : ℝ) ≤ (2 : ℝ) ^ (e + 2) := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (e + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hY : (4 : ℝ) ≤ (2 : ℝ) ^ (d + 2) := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (d + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  set X := (2 : ℝ) ^ (e + 2) with hXdef
  set Y := (2 : ℝ) ^ (d + 2) with hYdef
  have hgpos : (0 : ℝ) < (gauss2 (e + d + 2) e : ℝ) := by
    exact_mod_cast gauss2_pos (by omega)
  have hne1 : (X - 2) * (X - 1) ≠ 0 := by nlinarith
  have hneX : X ≠ 0 := by linarith
  have hneXY : X * Y - 2 ≠ 0 := by nlinarith
  have hnelin : X * Y - 3 * Y + 2 * X ≠ 0 := by nlinarith
  have hN2 := gauss2_norm_two e d
  have hN3 := gauss2_norm_three e d
  have hN4 := gauss2_norm_four e d
  have hN1 := gauss2_norm_pred_pred e (d + 2) (by omega)
  rw [show e + (d + 2) = e + d + 2 from by omega,
    show e + d + 2 + 1 = e + d + 3 from by omega,
    show e + d + 2 + 2 = e + d + 4 from by omega, hXY] at hN1
  rw [← hXdef, ← hYdef] at hN2 hN3 hN4
  rw [← hXdef] at hN1
  rw [hXY]
  -- Solve for each Gaussian binomial.
  have g2 : (gauss2 (e + d + 2) (e + 2) : ℝ)
      = (gauss2 (e + d + 2) e : ℝ) * ((Y - 1) * (Y - 2)) / ((X - 2) * (X - 1)) :=
    eq_div_of_mul_eq hne1 hN2
  have g3 : (gauss2 (e + d + 3) (e + 2) : ℝ)
      = (gauss2 (e + d + 2) e : ℝ) * ((Y - 1) * (X * Y - 2)) / ((X - 2) * (X - 1)) :=
    eq_div_of_mul_eq hne1 hN3
  have g4 : (gauss2 (e + d + 4) (e + 2) : ℝ)
      = (gauss2 (e + d + 2) e : ℝ) * ((X * Y - 2) * (X * Y - 1)) / ((X - 2) * (X - 1)) :=
    eq_div_of_mul_eq hne1 hN4
  have g1 : (gauss2 (e + d + 3) (e + 1) : ℝ)
      = (gauss2 (e + d + 2) e : ℝ) * (X * Y - 2) / (X - 2) :=
    eq_div_of_mul_eq (by nlinarith) hN1
  have hgne : (gauss2 (e + d + 2) e : ℝ) ≠ 0 := hgpos.ne'
  have hX2 : X - 2 ≠ 0 := by nlinarith
  have hX1 : X - 1 ≠ 0 := by nlinarith
  have hlinpos : (0 : ℝ) < X * Y - 3 * Y + 2 * X := by nlinarith
  have hXYpos : (0 : ℝ) < X * Y - 2 := by nlinarith
  -- The denominator of `c₂`, in closed form.
  have hden : (gauss2 (e + d + 4) (e + 2) : ℝ) - 3 * (gauss2 (e + d + 3) (e + 2) : ℝ)
        + 2 * (gauss2 (e + d + 3) (e + 1) : ℝ)
      = (gauss2 (e + d + 2) e : ℝ) * ((X * Y - 2) * (X * Y - 3 * Y + 2 * X))
        / ((X - 2) * (X - 1)) := by
    rw [g1, g3, g4]
    field_simp
    ring
  have hRne : (gauss2 (e + d + 2) e : ℝ) * ((X * Y - 2) * (X * Y - 3 * Y + 2 * X)) ≠ 0 := by
    have : (0 : ℝ) < (gauss2 (e + d + 2) e : ℝ)
        * ((X * Y - 2) * (X * Y - 3 * Y + 2 * X)) := by
      exact mul_pos hgpos (mul_pos hXYpos hlinpos)
    exact this.ne'
  unfold c2Coeff
  rw [show e + d + 4 - 2 = e + d + 2 from by omega,
    show e + d + 4 - 1 = e + d + 3 from by omega,
    show e + 2 - 1 = e + 1 from by omega, g2, hden]
  have hRQne : (gauss2 (e + d + 2) e : ℝ) * ((X * Y - 2) * (X * Y - 3 * Y + 2 * X))
      / ((X - 2) * (X - 1)) ≠ 0 := div_ne_zero hRne hne1
  field_simp

/-- **The pair term, centred.**  Feeding the three normalized Gaussian identities into
`sum_pairs_zoomIn_expand`'s right-hand side makes `[k-2, ℓ-2]` cancel and turns the whole
expression into the closed-form coefficients acting on the *centred* zoom-out defects, plus a
residual `-μ/B`.  (The residual is the `U` versus `U'` normalization: the coefficients of the
`U'`-sum add up to `1 - 1/B`, not `1`.) -/
theorem pair_term_centered {X Y G2 G3 G4 g Z1 Z2 Z3 Z12 mu : ℝ}
    (hX : 4 ≤ X) (hY : 4 ≤ Y) (hg : 0 < g)
    (hN2 : G2 * ((X - 2) * (X - 1)) = g * ((Y - 1) * (Y - 2)))
    (hN3 : G3 * ((X - 2) * (X - 1)) = g * ((Y - 1) * (X * Y - 2)))
    (hN4 : G4 * ((X - 2) * (X - 1)) = g * ((X * Y - 2) * (X * Y - 1))) :
    4 * (((X ^ 2 / 4 - X / 4) * G4 * mu
          - (X ^ 2 / 4 - X / 4) * G3 * Z1 - (X ^ 2 / 4 - X / 4) * G3 * Z2
          + X ^ 2 / 4 * G2 * Z12 - X / 4 * G3 * Z3) / g)
        / (X * Y * (X * Y)) - mu
      = (X * Y - X) * (X * Y - 2 * X) / ((X * Y) ^ 2 * (X - 1) * (X - 2)) * (Z12 - mu)
        - (X * Y - X) * (X * Y - 2) / ((X * Y) ^ 2 * (X - 2)) * ((Z1 - mu) + (Z2 - mu))
        - (X * Y - X) * (X * Y - 2) / ((X * Y) ^ 2 * (X - 1) * (X - 2)) * (Z3 - mu)
        - mu / (X * Y) := by
  have hX1 : X - 1 ≠ 0 := by intro h; linarith
  have hX2 : X - 2 ≠ 0 := by intro h; linarith
  have hXne : X ≠ 0 := by intro h; linarith
  have hYne : Y ≠ 0 := by intro h; linarith
  have hgne : g ≠ 0 := hg.ne'
  have hne1 : (X - 2) * (X - 1) ≠ 0 := mul_ne_zero hX2 hX1
  have g2 : G2 = g * ((Y - 1) * (Y - 2)) / ((X - 2) * (X - 1)) := eq_div_of_mul_eq hne1 hN2
  have g3 : G3 = g * ((Y - 1) * (X * Y - 2)) / ((X - 2) * (X - 1)) := eq_div_of_mul_eq hne1 hN3
  have g4 : G4 = g * ((X * Y - 2) * (X * Y - 1)) / ((X - 2) * (X - 1)) :=
    eq_div_of_mul_eq hne1 hN4
  rw [g2, g3, g4]
  field_simp
  ring

/-- **`c₁` in closed form.**  Lemma 4.2's constant `[k-1, ℓ]/([k ℓ] - [k-1, ℓ])` is
`(B-A)/(B(A-1))` — again `[k-2, ℓ-2]` cancels. -/
theorem c1Coeff_closed_form {X Y G3 G4 g : ℝ} (hX : 4 ≤ X) (hY : 4 ≤ Y) (hg : 0 < g)
    (hN3 : G3 * ((X - 2) * (X - 1)) = g * ((Y - 1) * (X * Y - 2)))
    (hN4 : G4 * ((X - 2) * (X - 1)) = g * ((X * Y - 2) * (X * Y - 1))) :
    G3 / (G4 - G3) = (X * Y - X) / (X * Y * (X - 1)) := by
  have hX1 : X - 1 ≠ 0 := by intro h; linarith
  have hX2 : X - 2 ≠ 0 := by intro h; linarith
  have hXne : X ≠ 0 := by intro h; linarith
  have hYne : Y ≠ 0 := by intro h; linarith
  have hY1 : Y - 1 ≠ 0 := by intro h; linarith
  have hgne : g ≠ 0 := hg.ne'
  have hne1 : (X - 2) * (X - 1) ≠ 0 := mul_ne_zero hX2 hX1
  have hXY2 : X * Y - 2 ≠ 0 := by
    intro h
    nlinarith
  have hXY2' : (-2 : ℝ) + Y * X ≠ 0 := fun h => hXY2 (by linarith)
  have g3 : G3 = g * ((Y - 1) * (X * Y - 2)) / ((X - 2) * (X - 1)) := eq_div_of_mul_eq hne1 hN3
  have g4 : G4 = g * ((X * Y - 2) * (X * Y - 1)) / ((X - 2) * (X - 1)) :=
    eq_div_of_mul_eq hne1 hN4
  have hdiff : G4 - G3 = g * ((X * Y - 2) * Y) / (X - 2) := by
    rw [g3, g4, div_sub_div _ _ hne1 hne1, div_eq_div_iff (mul_ne_zero hne1 hne1) hX2]
    ring
  have hdne : g * ((X * Y - 2) * Y) / (X - 2) ≠ 0 :=
    div_ne_zero (mul_ne_zero hgne (mul_ne_zero hXY2 hYne)) hX2
  have hden : X * Y * (X - 1) ≠ 0 := mul_ne_zero (mul_ne_zero hXne hYne) hX1
  rw [hdiff, g3, eq_div_iff hden]
  field_simp
  exact div_self (fun h => hXY2 (by linarith))

/-- Normalizing a `|Q - O| ≤ B·M` difference by `4/B²` costs `4M/B`. -/
theorem abs_normalized_diff_le {Q O B M mu : ℝ} (hB : 0 < B) (h : |Q - O| ≤ B * M) :
    |(4 * Q / (B * B) - mu) - (4 * O / (B * B) - mu)| ≤ 4 * M / B := by
  have hBne : B ≠ 0 := hB.ne'
  have h1 : (4 * Q / (B * B) - mu) - (4 * O / (B * B) - mu) = 4 * (Q - O) / (B * B) := by
    field_simp
    ring
  have h2 : 4 * (B * M) / (B * B) = 4 * M / B := by
    field_simp
  rw [h1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < B * B), abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (4 : ℝ)), ← h2]
  gcongr

/-- **Combining the error terms of Appendix E.1.**  Three separate `O(2^{-k})` losses —
equation (30)'s `32M/B`, the diagonal correction's `4M/B`, and the `-μ/B` residual of the
`U`-versus-`U'` normalization — add up to the single `40M/B` hypothesis of `lemma74_numeric`. -/
theorem lemma74_combine {f D D' W1 W2 W3 W12 a b c ecoef mu B M : ℝ} (hB : 0 < B)
    (hM0 : 0 ≤ M)
    (h1 : |f - (D + c * W1 + c * W2)| ≤ 32 * M / B)
    (h2 : |D - D'| ≤ 4 * M / B)
    (h3 : D' = a * W12 - b * (W1 + W2) - ecoef * W3 - mu / B)
    (h4 : |mu| ≤ M) :
    |f - (a * W12 - b * (W1 + W2) - ecoef * W3 + c * (W1 + W2))| ≤ 40 * M / B := by
  have hmu : |(-(mu / B))| ≤ M / B := by
    rw [abs_neg, abs_div, abs_of_pos hB]
    gcongr
  have hMB : (0 : ℝ) ≤ M / B := div_nonneg hM0 hB.le
  have key : f - (a * W12 - b * (W1 + W2) - ecoef * W3 + c * (W1 + W2))
      = (f - (D + c * W1 + c * W2)) + (D - D') + (-(mu / B)) := by
    rw [h3]; ring
  calc |f - (a * W12 - b * (W1 + W2) - ecoef * W3 + c * (W1 + W2))|
      = |(f - (D + c * W1 + c * W2)) + (D - D') + (-(mu / B))| := by rw [key]
    _ ≤ |(f - (D + c * W1 + c * W2)) + (D - D')| + |(-(mu / B))| := abs_add_le _ _
    _ ≤ (|f - (D + c * W1 + c * W2)| + |D - D'|) + |(-(mu / B))| := by
        gcongr
        exact abs_add_le _ _
    _ ≤ (32 * M / B + 4 * M / B) + M / B := by gcongr
    _ ≤ 40 * M / B := by
        have h32 : 32 * M / B = 32 * (M / B) := by ring
        have h4' : 4 * M / B = 4 * (M / B) := by ring
        have h40 : 40 * M / B = 40 * (M / B) := by ring
        rw [h32, h4', h40]
        linarith

/-- **TR17-094 Lemma 7.4**.  The level-two analogue of Lemma 4.2: for distinct
nonzero `φ₁, φ₂`, with `W_i = ker φ_i` and
`c₂(k,ℓ) = [k-2 ℓ] / ([k ℓ] - 3[k-1 ℓ] + 2[k-1 ℓ-1])` (`c2Coeff`),

`|f̂_{≈2}(φ₁,φ₂) - c₂(k,ℓ)[μ_{W₁∩W₂,out} - μ - (μ_{W_{φ₁+φ₂},out} + μ_{W₁,out} + μ_{W₂,out} - 3μ)]|
   ≤ (2^{4ℓ}/2^k + 2^{11}/2^{4ℓ}) M`

whenever `|F| ≤ M`, `ℓ > 2` and `k ≥ 4ℓ + 1`. The paper states the error as
`O(2^{ℓ-k} ‖F‖_∞)`; see the erratum below. Proved in Appendix E.1.

The hypothesis `2 < ℓ` is needed: by Fact 2.11 the denominator of `c₂` equals
`[k-1, ℓ-1]·(2^{k-ℓ}(1 - 2/(2^ℓ-1)) + 2 + 2/(2^ℓ-1))`, which is positive only for `ℓ ≥ 2` —
at `ℓ = 1, k = 3` it is `0`, so `c2Coeff` divides by zero, and it is negative for `ℓ = 1`,
`k ≥ 4`.  `ℓ > 2` is also what makes `f_{≈2}` a lift, as for `claim710`.

**The dimension hypothesis** `4ℓ + 1 ≤ k`: the proof in Appendix E.1 spends `O(2^{-k})` five
separate times (linear dependence of `x, y`; `x = y`; and three coefficient estimates), each
needing `k` large against `ℓ`.  **The error term** `2^{4ℓ}/2^k` accounts for this
accumulation: five accumulated `O(2^{-k})` steps do not fit under constant `1`, and `4ℓ` is the
exponent the analogous level-one accumulation needs (`claim55`).

**The nonvanishing error term corrects the paper's estimate (erratum E67).**  Appendix E.1's last
paragraph claims the coefficient `2^{ℓ-2}[k-1, ℓ]/W` is `O(2^{ℓ-k})`-close to
`c₂(k, ℓ)`.  It is not: both converge as `k` grows, to *different* limits — at `ℓ = 3` they are
`1/42` and `1/40` — so the gap is `Θ(2^{-4ℓ})` and does not shrink with `k` at all.  With the
printed error the lemma is false for `k > 8ℓ - 4`.  The bracket is at most `8‖F‖_∞`, and
`coeff_bc2_bound` proves `|b - c₂| ≤ 2^7/2^{4ℓ}` under `4ℓ+1 ≤ k` (the true supremum is
`≈ 4.9·2^{-4ℓ}`, but the crude monomial bounds give `2^7`), so `2^{10}/2^{4ℓ}` covers the
coefficient correction; the theorem uses `2^{11}/2^{4ℓ}` in its total error.
The `4ℓ+1 ≤ k` hypothesis is what makes any such bound hold: without a
`k`-versus-`ℓ` constraint `|b - c₂|·2^{4ℓ}` grows like `2^{2ℓ}`. -/
theorem lemma74 (hell : 2 < ell) (hk : 4 * ell + 1 ≤ Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) (M : ℝ) (hM : ∀ L, |F L| ≤ M)
    {φ₁ φ₂ : V →ₗ[F2] F2} (h₁ : φ₁ ≠ 0) (h₂ : φ₂ ≠ 0) (hne : φ₁ ≠ φ₂) :
    |fourierCoeff2 (fApprox2 ell F) φ₁ φ₂
        - c2Coeff (Module.finrank F2 V) ell
          * ((zoomOut ell (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂) F - grMu F)
            - (zoomOut ell (LinearMap.ker (φ₁ + φ₂)) F
                + zoomOut ell (LinearMap.ker φ₁) F
                + zoomOut ell (LinearMap.ker φ₂) F - 3 * grMu F))|
      ≤ ((2 : ℝ) ^ (4 * ell) / (2 : ℝ) ^ (Module.finrank F2 V)
          + (2 : ℝ) ^ (11 : ℕ) / (2 : ℝ) ^ (4 * ell)) * M := by
  classical
  -- `M` is nonnegative because `Gr(V, ℓ)` is nonempty.
  have hcardpos : 0 < Fintype.card (GrVertex ell V) := by
    rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
    exact gauss2_pos (by omega)
  obtain ⟨L0⟩ := Fintype.card_pos_iff.mp hcardpos
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM L0)
  -- Parametrise `ℓ = e+2`, `k = e+d+4`.
  obtain ⟨e, he⟩ : ∃ e, ell = e + 2 := ⟨ell - 2, by omega⟩
  subst he
  obtain ⟨d, hd⟩ : ∃ d, Module.finrank F2 V = e + d + 4 := ⟨Module.finrank F2 V - e - 4, by omega⟩
  have he1 : 1 ≤ e := by omega
  have hde : 3 * e + 5 ≤ d := by omega
  -- The two scales.
  have hA8 : (8 : ℝ) ≤ (2 : ℝ) ^ (e + 2) := by
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (2 : ℝ) ^ (e + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hY4 : (4 : ℝ) ≤ (2 : ℝ) ^ (d + 2) := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (d + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hcardV : (Fintype.card V : ℝ) = (2 : ℝ) ^ (e + 2) * (2 : ℝ) ^ (d + 2) := by
    have h : Fintype.card V = 2 ^ Module.finrank F2 V := by
      rw [← Nat.card_eq_fintype_card]
      exact card_eq_two_pow_finrank
    rw [h, hd, ← pow_add]
    push_cast
    congr 1
    omega
  have heq30 := abs_fourierCoeff2_sub_equation30_le (V := V) (ell := e + 2)
    (by omega) (by omega) F hM0 hM h₁ h₂ hne
  have hdiag := abs_sum_quadrant_sub_offdiag (V := V) (ell := e + 2) F hM0 hM φ₁ φ₂
  have hexp := sum_pairs_zoomIn_expand (V := V) (ell := e + 2) (by omega) (by omega) F h₁ h₂ hne
  have hl1 := lemma42 (V := V) (ell := e + 2) (by omega) (by omega) F h₁
  have hl2 := lemma42 (V := V) (ell := e + 2) (by omega) (by omega) F h₂
  -- Rewrite `k - 1`, `k - 2` and `ℓ - 2` in terms of `e` and `d`.
  rw [hd, show e + d + 4 - 1 = e + d + 3 from by omega,
    show e + d + 4 - 2 = e + d + 2 from by omega,
    show e + 2 - 2 = e from by omega,
    show 2 * (e + 2) - 2 = 2 * e + 2 from by omega] at hexp
  rw [hd, show e + d + 4 - 1 = e + d + 3 from by omega] at hl1 hl2
  unfold assocHyperplane at hl1 hl2
  have hpowA : (2 : ℝ) ^ (2 * e + 2) = ((2 : ℝ) ^ (e + 2)) ^ 2 / 4 := by
    rw [← pow_mul, show (e + 2) * 2 = 2 * e + 2 + 2 from by omega,
      pow_add (2 : ℝ) (2 * e + 2) 2]
    norm_num
  have hpowB : (2 : ℝ) ^ e = (2 : ℝ) ^ (e + 2) / 4 := by
    rw [pow_add]
    norm_num
  rw [hpowA, hpowB] at hexp
  have hgpos : (0 : ℝ) < (gauss2 (e + d + 2) e : ℝ) := by
    exact_mod_cast gauss2_pos (by omega)
  have hA4 : (4 : ℝ) ≤ (2 : ℝ) ^ (e + 2) := by linarith
  -- The centred pair term, with `[k-2, ℓ-2]` cancelled out of every coefficient.
  have hpt := pair_term_centered (X := (2 : ℝ) ^ (e + 2)) (Y := (2 : ℝ) ^ (d + 2))
    (G2 := (gauss2 (e + d + 2) (e + 2) : ℝ)) (G3 := (gauss2 (e + d + 3) (e + 2) : ℝ))
    (G4 := (gauss2 (e + d + 4) (e + 2) : ℝ)) (g := (gauss2 (e + d + 2) e : ℝ))
    (Z1 := zoomOut (e + 2) (LinearMap.ker φ₁) F)
    (Z2 := zoomOut (e + 2) (LinearMap.ker φ₂) F)
    (Z3 := zoomOut (e + 2) (LinearMap.ker (φ₁ + φ₂)) F)
    (Z12 := zoomOut (e + 2) (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂) F)
    (mu := grMu F)
    hA4 hY4 hgpos (gauss2_norm_two e d) (gauss2_norm_three e d) (gauss2_norm_four e d)
  rw [← hexp] at hpt
  rw [hcardV] at heq30 hdiag
  -- `c₁` in closed form, substituted into the two Lemma 4.2 identities.
  have hc1 := c1Coeff_closed_form (X := (2 : ℝ) ^ (e + 2)) (Y := (2 : ℝ) ^ (d + 2))
    (G3 := (gauss2 (e + d + 3) (e + 2) : ℝ)) (G4 := (gauss2 (e + d + 4) (e + 2) : ℝ))
    (g := (gauss2 (e + d + 2) e : ℝ)) hA4 hY4 hgpos
    (gauss2_norm_three e d) (gauss2_norm_four e d)
  rw [hc1] at hl1 hl2
  rw [hl1, hl2] at heq30
  -- The three losses, combined into the single `40M/B` bound of `lemma74_numeric`.
  have hBpos : (0 : ℝ) < (2 : ℝ) ^ (e + 2) * (2 : ℝ) ^ (d + 2) := by positivity
  have hdiag' := abs_normalized_diff_le (mu := grMu F) hBpos hdiag
  have hmuM : |grMu F| ≤ M := abs_avg_le hM0 hM
  have hf := lemma74_combine hBpos hM0 heq30 hdiag' hpt hmuM
  -- The four zoom-out defects are bounded by `2M`.
  have hZ : ∀ W : Submodule F2 V, |zoomOut (e + 2) W F - grMu F| ≤ 2 * M := by
    intro W
    have h1 : |zoomOut (e + 2) W F| ≤ M := abs_zoomAvg_le hM0 hM
    calc |zoomOut (e + 2) W F - grMu F| ≤ |zoomOut (e + 2) W F| + |grMu F| := abs_sub _ _
      _ ≤ M + M := by linarith
      _ = 2 * M := by ring
  have hAB : 2 * ((2 : ℝ) ^ (e + 2)) ^ 4 ≤ (2 : ℝ) ^ (e + 2) * (2 : ℝ) ^ (d + 2) := by
    rw [← pow_mul, ← pow_add, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hfin := lemma74_numeric hM0 hA8 hAB (hZ _) (hZ _) (hZ _) (hZ _) hf
  have hXY : (2 : ℝ) ^ (e + d + 4) = (2 : ℝ) ^ (e + 2) * (2 : ℝ) ^ (d + 2) := by
    rw [← pow_add]
    congr 1
    omega
  have hbr : zoomOut (e + 2) (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂) F - grMu F
        - (zoomOut (e + 2) (LinearMap.ker (φ₁ + φ₂)) F + zoomOut (e + 2) (LinearMap.ker φ₁) F
            + zoomOut (e + 2) (LinearMap.ker φ₂) F - 3 * grMu F)
      = (zoomOut (e + 2) (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂) F - grMu F)
        - ((zoomOut (e + 2) (LinearMap.ker (φ₁ + φ₂)) F - grMu F)
            + (zoomOut (e + 2) (LinearMap.ker φ₁) F - grMu F)
            + (zoomOut (e + 2) (LinearMap.ker φ₂) F - grMu F)) := by ring
  rw [hbr, hd, c2Coeff_closed_form e d, hXY,
    show 4 * (e + 2) = (e + 2) * 4 from by omega, pow_mul]
  exact hfin

/-! ## Restrictions -/

omit [Fintype V] [DecidableEq V] in
/-- Pushing a subspace of `W` forward along `W.subtype` preserves its dimension, since the
inclusion is injective. -/
theorem finrank_map_subtype {W : Submodule F2 V} {i : ℕ} (L : GrVertex i W) :
    Module.finrank F2 ((L : Submodule F2 W).map W.subtype) = i :=
  Eq.trans (LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective W.subtype (Submodule.injective_subtype W)
      (L : Submodule F2 W))).symm L.2

/-- **TR17-094 Definition 7.7**.  The zoom-out restriction `F_W[L] = F[L]` for
`L ⊆ W`, transported to `G(W, ℓ)`. -/
def restrictOut (ell : ℕ) (F : GrVertex ell V → ℝ) (W : Submodule F2 V)
    (L : GrVertex ell W) : ℝ :=
  F ⟨(L : Submodule F2 W).map W.subtype, finrank_map_subtype L⟩

omit [DecidableEq V] in
/-- **TR17-094 Claim 7.8**, the part about `F` itself: `(2, ε)`-pseudorandomness implies
`(1, ε)`-pseudorandomness.

An `m = 1` zoom `μ_{(Q,in),(W,out)}(F)` is, by Claim 2.7 in its interval form
(`claim27_interval`), the average of the `m = 2` zooms `μ_{(Q',in),(W,out)}(F)` over the
`(dim Q + 1)`-spaces `Q'` between `Q` and `W`; each of those is within `ε` of `μ(F)`, and
that slice is nonempty because `dim W ≥ ℓ ≥ 2 > dim Q`.  This covers both `m = 1` shapes at
once — `(dim Q, codim W) = (1,0)` and `(0,1)` — since only `dim Q + codim W` matters.

The statements of Claim 7.8 about the restrictions `F_x` and `F_W` are not formalized. -/
theorem claim78 (hell : 2 ≤ ell) {eps : ℝ} (F : GrVertex ell V → ℝ)
    (hpr : PseudorandomFun ell 2 eps F) :
    PseudorandomFun ell 1 eps F := by
  classical
  intro Q W hQW hQ hW hdim
  set q : ℕ := Module.finrank F2 Q with hqdef
  have hq1 : q ≤ 1 := by omega
  have hWq : q ≤ Module.finrank F2 W := hqdef ▸ Submodule.finrank_mono hQW
  -- The `(q+1)`-spaces between `Q` and `W` form a nonempty slice.
  have hcpos : 0 < (grSlice (q + 1) Q W).card := by
    rw [card_grSlice_eq_gauss2 hQW (t := q + 1) (by omega), show q + 1 - q = 1 from by omega]
    exact gauss2_pos (by omega)
  obtain ⟨Q0, hQ0⟩ : (grSlice (q + 1) Q W).Nonempty := Finset.card_pos.mp hcpos
  -- Each of them is a legitimate `m = 2` zoom, so is within `ε` of `μ(F)`.
  have hbound : ∀ Q' ∈ grSlice (q + 1) Q W,
      |zoomAvg ell (Q' : Submodule F2 V) W F - grMu F| ≤ eps := by
    intro Q' hQ'
    exact hpr (Q' : Submodule F2 V) W (mem_grSlice.mp hQ').2 (by rw [Q'.2]; omega) hW
      (by rw [Q'.2]; omega)
  -- Claim 2.7 in its interval form says the `m = 1` zoom is their average.
  have hc27 := claim27_interval (V := V) (ell := ell) (q + 1) Q W hQW F (by omega)
    (by omega)
  rw [← hc27, ← avgOn_sub_const (Finset.card_pos.mp hcpos)
    (fun Q' : GrVertex (q + 1) V => zoomAvg ell (Q' : Submodule F2 V) W F) (grMu F)]
  exact abs_avgOn_le_of_mem (le_trans (abs_nonneg _) (hbound Q0 hQ0)) hbound

/-- **TR17-094 Claim 7.9**, item 1: `‖f_{≈2}‖_∞ ≤ 4ε` under
`(2, ε)`-pseudorandomness.

The paper's proof writes `f_{≈2}(x,y)` as the four brackets
`(μ_{Span(x,y),in} - δ) - (μ_{Span(x),in} - δ) - (μ_{Span(y),in} - δ) - (μ_{Span(x+y),in} - δ)`
— which is `fApprox_two`, since a plane holds exactly `[2 1] = 3` lines — and each bracket
is at most `ε`: the first by `hpr`, the other three by `claim78`.  The degenerate branches
of Definition 7.1 are single brackets, so they are bounded by `ε` outright.

The printed hypotheses `ε ≥ δ` and `μ(F) = δ` are not needed and are dropped. -/
theorem claim79_sup (hell : 2 ≤ ell) (hk : ell ≤ Module.finrank F2 V)
    {eps : ℝ} (F : GrVertex ell V → ℝ) (hpr : PseudorandomFun ell 2 eps F) :
    ∀ x y : V, |fApprox2 ell F x y| ≤ 4 * eps := by
  classical
  have hpr1 : PseudorandomFun ell 1 eps F := claim78 hell F hpr
  -- Every line's and every plane's zoom-in is within `ε` of `μ(F)`.
  have hline : ∀ L1 : GrVertex 1 V,
      |zoomIn ell (L1 : Submodule F2 V) F - grMu F| ≤ eps := by
    intro L1
    have h := hpr1 (L1 : Submodule F2 V) ⊤ le_top (by rw [L1.2]; omega)
      (by rw [finrank_top]; omega) (by rw [L1.2]; simp)
    rwa [← zoomIn_def] at h
  have hplane : ∀ L2 : GrVertex 2 V,
      |zoomIn ell (L2 : Submodule F2 V) F - grMu F| ≤ eps := by
    intro L2
    have h := hpr (L2 : Submodule F2 V) ⊤ le_top (by rw [L2.2]; omega)
      (by rw [finrank_top]; omega) (by rw [L2.2]; simp)
    rwa [← zoomIn_def] at h
  have hspan : ∀ z : V, (hz : z ≠ 0) →
      |zoomIn ell (Submodule.span F2 ({z} : Set V)) F - grMu F| ≤ eps := fun z hz =>
    hline ⟨Submodule.span F2 ({z} : Set V), finrank_span_singleton (K := F2) hz⟩
  have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F2) (by omega)
  obtain ⟨z0, hz0⟩ := exists_ne (0 : V)
  have heps0 : (0 : ℝ) ≤ eps := le_trans (abs_nonneg _) (hspan z0 hz0)
  intro x y
  unfold fApprox2
  split_ifs with hx hy hy2 h2
  · simpa using by linarith
  · rw [abs_sub_comm]
    linarith [hspan y hy]
  · rw [abs_sub_comm]
    linarith [hspan x hx]
  · -- The main case: `Span{x, y}` is a plane, where Definition 2.23 has four terms.
    set L2 : GrVertex 2 V := ⟨Submodule.span F2 ({x, y} : Set V), h2⟩ with hL2
    show |fApprox ell F 2 L2| ≤ 4 * eps
    rw [fApprox_two]
    have hcard : (subVertices 1 L2).card = 3 := by
      rw [card_subVertices]
      have h := gauss2_one_add_one 2
      omega
    have hsum : |∑ L1 ∈ subVertices 1 L2,
        (zoomIn ell (L1 : Submodule F2 V) F - grMu F)| ≤ 3 * eps := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      refine le_trans (Finset.sum_le_sum fun L1 _ => hline L1) ?_
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      norm_num
    calc |(zoomIn ell (L2 : Submodule F2 V) F - grMu F)
            - ∑ L1 ∈ subVertices 1 L2, (zoomIn ell (L1 : Submodule F2 V) F - grMu F)|
        ≤ |zoomIn ell (L2 : Submodule F2 V) F - grMu F|
            + |∑ L1 ∈ subVertices 1 L2,
                (zoomIn ell (L1 : Submodule F2 V) F - grMu F)| := abs_sub _ _
      _ ≤ eps + 3 * eps := add_le_add (hplane L2) hsum
      _ = 4 * eps := by ring
  · rw [abs_sub_comm]
    linarith [hspan x hx]

/-! ### Claim 7.10: from planes to ordered pairs -/

open Boolean
open Classical in
/-- A plane is spanned by exactly `6` ordered pairs: three nonzero points, each paired with
either of the other two. -/
theorem card_pairs_spanning (P : GrVertex 2 V) :
    (Finset.univ.filter (fun p : V × V =>
        Submodule.span F2 ({p.1, p.2} : Set V) = (P : Submodule F2 V)
        ∧ Module.finrank F2 (Submodule.span F2 ({p.1, p.2} : Set V)) = 2)).card = 6 := by
  classical
  set Pne : Finset V :=
    Finset.univ.filter (fun y : V => y ∈ (P : Submodule F2 V) ∧ y ≠ 0) with hPne
  -- `P` has four points, one of which is `0`.
  have hPcard : Pne.card = 3 := by
    have hsub : Pne
        = (Finset.univ.filter (fun y : V => y ∈ (P : Submodule F2 V))) \ {0} := by
      ext y
      rw [hPne, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => ⟨⟨Finset.mem_univ _, h.2.1⟩, h.2.2⟩,
        fun h => ⟨Finset.mem_univ _, h.1.2, h.2⟩⟩
    have hmem : ({0} : Finset V)
        ⊆ Finset.univ.filter (fun y : V => y ∈ (P : Submodule F2 V)) := by
      intro y hy
      rw [Finset.mem_singleton] at hy
      subst hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Submodule.zero_mem _⟩
    rw [hsub, Finset.card_sdiff, card_filter_mem_plane, Finset.inter_eq_left.mpr hmem]
    simp
  -- The spanning pairs are the ordered pairs of distinct nonzero points of `P`.
  have hset : Finset.univ.filter (fun p : V × V =>
      Submodule.span F2 ({p.1, p.2} : Set V) = (P : Submodule F2 V)
      ∧ Module.finrank F2 (Submodule.span F2 ({p.1, p.2} : Set V)) = 2)
      = Pne.biUnion (fun x => (Pne.erase x).image (fun y => (x, y))) := by
    ext p
    constructor
    · intro hp
      obtain ⟨-, hspan, hdim⟩ := Finset.mem_filter.mp hp
      obtain ⟨hy0, hx0, hxy⟩ := finrank_span_pair_eq_two_iff'.mp hdim
      have hxP : p.1 ∈ (P : Submodule F2 V) := by
        rw [← hspan]
        exact Submodule.subset_span (by simp)
      have hyP : p.2 ∈ (P : Submodule F2 V) := by
        rw [← hspan]
        exact Submodule.subset_span (by simp)
      have hx : p.1 ∈ Pne := by
        rw [hPne]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxP, hx0⟩
      have hy : p.2 ∈ Pne.erase p.1 := by
        refine Finset.mem_erase.mpr ⟨fun h => hxy h.symm, ?_⟩
        rw [hPne]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyP, hy0⟩
      exact Finset.mem_biUnion.mpr ⟨p.1, hx, Finset.mem_image.mpr ⟨p.2, hy, rfl⟩⟩
    · intro hp
      obtain ⟨x, hx, hp'⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨hyx, hyPne⟩ := Finset.mem_erase.mp hy
      rw [hPne, Finset.mem_filter] at hx hyPne
      obtain ⟨-, hxP, hx0⟩ := hx
      obtain ⟨-, hyP, hy0⟩ := hyPne
      have hdim : Module.finrank F2 (Submodule.span F2 ({x, y} : Set V)) = 2 :=
        finrank_span_pair_eq_two_iff'.mpr ⟨hy0, hx0, fun h => hyx h.symm⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hdim⟩
      refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [hdim, P.2])
      exact Submodule.span_le.mpr (by rintro w (rfl | rfl) <;> assumption)
  rw [hset, Finset.card_biUnion]
  · have hterm : ∀ x ∈ Pne, ((Pne.erase x).image (fun y => (x, y))).card = 2 := by
      intro x hx
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.injEq _ _ _ _ ▸ h).2),
        Finset.card_erase_of_mem hx, hPcard]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hPcard, smul_eq_mul]
  · intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun p hp hp' => hab ?_
    rw [Finset.mem_image] at hp hp'
    obtain ⟨y, -, rfl⟩ := hp
    obtain ⟨y', -, hy'⟩ := hp'
    exact ((Prod.mk.injEq _ _ _ _ ▸ hy').1).symm

open Boolean
open Classical in
/-- The pairs that span a plane. -/
def goodPairs (V : Type u) [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] :
    Finset (V × V) :=
  Finset.univ.filter (fun p : V × V =>
    Module.finrank F2 (Submodule.span F2 ({p.1, p.2} : Set V)) = 2)

open Boolean
open Classical in
/-- Summing over the plane-spanning pairs is summing over planes, six times each. -/
theorem sum_over_goodPairs (φ : GrVertex 2 V → ℝ) (ψ : V × V → ℝ)
    (hψ : ∀ (p : V × V) (P : GrVertex 2 V),
      Submodule.span F2 ({p.1, p.2} : Set V) = (P : Submodule F2 V) → ψ p = φ P) :
    ∑ p ∈ goodPairs V, ψ p = 6 * ∑ P : GrVertex 2 V, φ P := by
  classical
  have hpt : ∀ p ∈ goodPairs V, ψ p
      = ∑ P : GrVertex 2 V, (if Submodule.span F2 ({p.1, p.2} : Set V) = (P : Submodule F2 V)
          then φ P else 0) := by
    intro p hp
    have hdim : Module.finrank F2 (Submodule.span F2 ({p.1, p.2} : Set V)) = 2 :=
      (Finset.mem_filter.mp hp).2
    set Pp : GrVertex 2 V := ⟨Submodule.span F2 ({p.1, p.2} : Set V), hdim⟩ with hPp
    have hone : ∑ P : GrVertex 2 V,
        (if Submodule.span F2 ({p.1, p.2} : Set V) = (P : Submodule F2 V) then φ P else 0)
        = φ Pp := by
      refine (Finset.sum_eq_single_of_mem Pp (Finset.mem_univ _) ?_).trans (ite_eq_left rfl)
      intro P _ hne
      refine ite_eq_right fun hc => hne ?_
      exact Subtype.ext hc.symm
    rw [hone]
    exact hψ p Pp rfl
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfil : (goodPairs V).filter
      (fun p : V × V => Submodule.span F2 ({p.1, p.2} : Set V) = (P : Submodule F2 V))
      = Finset.univ.filter (fun p : V × V =>
        Submodule.span F2 ({p.1, p.2} : Set V) = (P : Submodule F2 V)
        ∧ Module.finrank F2 (Submodule.span F2 ({p.1, p.2} : Set V)) = 2) := by
    ext p
    simp only [goodPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [hfil, card_pairs_spanning]
  norm_num

open Boolean
open Classical in
/-- The non-spanning pairs are few: `x = 0`, `y = 0` or `x = y`. -/
theorem card_badPairs_le :
    ((Finset.univ : Finset (V × V)) \ goodPairs V).card ≤ 3 * Fintype.card V := by
  classical
  have hsub : (Finset.univ : Finset (V × V)) \ goodPairs V
      ⊆ (Finset.univ.filter (fun p : V × V => p.1 = 0))
        ∪ ((Finset.univ.filter (fun p : V × V => p.2 = 0))
          ∪ (Finset.univ.filter (fun p : V × V => p.1 = p.2))) := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    have hnd : ¬ Module.finrank F2 (Submodule.span F2 ({p.1, p.2} : Set V)) = 2 := by
      intro h
      exact hp.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [finrank_span_pair_eq_two_iff'] at hnd
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : p.1 = 0
    · exact Or.inl h1
    · by_cases h2 : p.2 = 0
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (by tauto))
  have hcard1 : ∀ (f : V × V → V) (s : Finset (V × V)),
      Set.InjOn f s → s.card ≤ Fintype.card V := by
    intro f s hinj
    have h := Finset.card_le_card_of_injOn f (fun a _ => Finset.mem_univ (f a)) hinj
    rwa [Finset.card_univ] at h
  have hA : (Finset.univ.filter (fun p : V × V => p.1 = 0)).card ≤ Fintype.card V := by
    refine hcard1 (fun p => p.2) _ ?_
    intro a ha b hb hab
    rw [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
    exact Prod.ext (ha.2.trans hb.2.symm) hab
  have hB : (Finset.univ.filter (fun p : V × V => p.2 = 0)).card ≤ Fintype.card V := by
    refine hcard1 (fun p => p.1) _ ?_
    intro a ha b hb hab
    rw [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
    exact Prod.ext hab (ha.2.trans hb.2.symm)
  have hC : (Finset.univ.filter (fun p : V × V => p.1 = p.2)).card ≤ Fintype.card V := by
    refine hcard1 (fun p => p.1) _ ?_
    intro a ha b hb hab
    rw [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
    exact Prod.ext hab (by rw [← ha.2, ← hb.2]; exact hab)
  calc ((Finset.univ : Finset (V × V)) \ goodPairs V).card
      ≤ _ := Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter (fun p : V × V => p.1 = 0)).card
        + ((Finset.univ.filter (fun p : V × V => p.2 = 0)).card
          + (Finset.univ.filter (fun p : V × V => p.1 = p.2)).card) :=
        le_trans (Finset.card_union_le _ _)
          (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    _ ≤ 3 * Fintype.card V := by omega

open Boolean
open Classical in
/-- On a degenerate pair `f_{≈2}` is a difference of two zoom-ins of a Boolean `F`, hence at
most `2` in absolute value. -/
theorem abs_fApprox2_le_two_of_bad {F : GrVertex ell V → ℝ}
    (hbool : ∀ L, F L = 0 ∨ F L = 1) (p : V × V)
    (hp : ¬ Module.finrank F2 (Submodule.span F2 ({p.1, p.2} : Set V)) = 2) :
    |fApprox2 ell F p.1 p.2| ≤ 2 := by
  classical
  have hbnd : ∀ L, |F L| ≤ 1 := fun L => by
    rcases hbool L with h | h <;> rw [h] <;> norm_num
  have hdiff : ∀ Q : Submodule F2 V, |grMu F - zoomIn ell Q F| ≤ 2 := by
    intro Q
    have h1 : |zoomIn ell Q F| ≤ 1 := abs_zoomIn_le zero_le_one hbnd
    have h2 : |grMu F| ≤ 1 := abs_avg_le zero_le_one hbnd
    calc |grMu F - zoomIn ell Q F| ≤ |grMu F| + |zoomIn ell Q F| := abs_sub _ _
      _ ≤ 2 := by linarith
  by_cases hx : p.1 = 0
  · unfold fApprox2
    rw [dite_eq_left hx]
    split_ifs
    · norm_num
    · exact hdiff _
  · by_cases hy : p.2 = 0 ∨ p.2 = p.1
    · unfold fApprox2
      rw [dite_eq_right hx, dite_eq_left hy]
      exact hdiff _
    · unfold fApprox2
      rw [dite_eq_right hx, dite_eq_right hy, dite_eq_right hp]
      exact hdiff _

open Boolean
open Classical in
/-- **TR17-094 Claim 7.10**.
`‖f_{≈2}‖₂² = η/[ℓ 2] + O(2^{16ℓ⁴ - k/2})`.

`sum_over_goodPairs` turns the average over `V × V` into the average over planes — each
plane is spanned by exactly six ordered pairs — and `card_badPairs_le` bounds the `3·2^k`
degenerate pairs, on which `|f_{≈2}| ≤ 2`.  Claim 6.2 at `r = 2` then supplies
`E_{L₂}[f_{≈2}²] = η/[ℓ 2] + O(2^{13ℓ⁴-⌊k/2⌋})`.

**Erratum E64** (`Grassmann/NonExpanding/ERRATA.md`).  The printed error is `O(2^{16ℓ⁴-k})`, but Claim 7.10 reaches
`η = W^{=2}[F]` only through Claim 6.1, whose error is `O(2^{13ℓ⁴-k/2})` — Theorem 2.25's
`2^{-k/2}`.  The exponent `2^{-k}` is not available; `2^{-⌊k/2⌋}` is.

**Added hypotheses.**  `hbool`, `hFc` and a dimension hypothesis are added:
without `hFc` the family `Fc` — and hence `η` — is unconstrained, and the statement is
false.  `2 < ℓ` is needed for `F_{≈2}` to be a lift. -/
theorem claim710 (hell : 2 < ell) (hk : 27 * ell ^ 4 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {eta : ℝ} (heta : levelWeight Fc 2 = eta) :
    |Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) - eta / (gauss2 ell 2 : ℝ)|
      ≤ (2 : ℝ) ^ (16 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2) := by
  classical
  have hbnd : ∀ L, |F L| ≤ 1 := fun L => by
    rcases hbool L with h | h <;> rw [h] <;> norm_num
  set N : ℝ := (Fintype.card V : ℝ) with hNdef
  have hNpos : (0 : ℝ) < N := by
    rw [hNdef]
    exact_mod_cast Fintype.card_pos
  set NP : ℝ := (Fintype.card (GrVertex 2 V) : ℝ) with hNPdef
  set B : ℝ := Probability.avg (fun P : GrVertex 2 V => fApprox ell F 2 P ^ 2) with hBdef
  -- `0 ≤ B ≤ 2^16`.
  have hB0 : (0 : ℝ) ≤ B := by
    rw [hBdef]
    unfold Probability.avg
    exact div_nonneg (Finset.sum_nonneg fun P _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hB16 : B ≤ (2 : ℝ) ^ (16 : ℕ) := by
    rw [hBdef]
    refine le_trans (le_abs_self _) (abs_avg_le (by positivity) fun P => ?_)
    have h := claimA1 F 1 zero_le_one hbnd 2 P
    rw [mul_one] at h
    rw [abs_of_nonneg (sq_nonneg _)]
    have hpw : ((2 : ℝ) ^ (2 ^ 3 : ℕ)) ^ 2 = (2 : ℝ) ^ (16 : ℕ) := by norm_num
    nlinarith [h, abs_nonneg (fApprox ell F 2 P), sq_abs (fApprox ell F 2 P), hpw]
  -- The plane-spanning pairs.
  have hgood : ∑ p ∈ goodPairs V, fApprox2 ell F p.1 p.2 ^ 2
      = 6 * ∑ P : GrVertex 2 V, fApprox ell F 2 P ^ 2 := by
    refine sum_over_goodPairs _ _ fun p P hspan => ?_
    have hdim : Module.finrank F2 (Submodule.span F2 ({p.1, p.2} : Set V)) = 2 := by
      rw [hspan]; exact P.2
    obtain ⟨hy0, hx0, hxy⟩ := finrank_span_pair_eq_two_iff'.mp hdim
    have hPeq : (⟨Submodule.span F2 ({p.1, p.2} : Set V), hdim⟩ : GrVertex 2 V) = P :=
      Subtype.ext hspan
    unfold fApprox2
    rw [dite_eq_right hx0, dite_eq_right (show ¬(p.2 = 0 ∨ p.2 = p.1) from fun h =>
        h.elim hy0 fun hc => hxy hc.symm), dite_eq_left hdim, hPeq]
  have hcount : ((goodPairs V).card : ℝ) = 6 * NP := by
    have h := sum_over_goodPairs (V := V) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
      (fun _ _ _ => rfl)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] at h
    rw [h, hNPdef]
  -- The degenerate pairs.
  have hbadcard : (((Finset.univ : Finset (V × V)) \ goodPairs V).card : ℝ) ≤ 3 * N := by
    have h := card_badPairs_le (V := V)
    rw [hNdef]
    exact_mod_cast h
  have hbadsum : |∑ p ∈ (Finset.univ : Finset (V × V)) \ goodPairs V,
      fApprox2 ell F p.1 p.2 ^ 2| ≤ 12 * N := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ p ∈ (Finset.univ : Finset (V × V)) \ goodPairs V,
        |fApprox2 ell F p.1 p.2 ^ 2| ≤ 4 := by
      intro p hp
      have hnd : ¬ Module.finrank F2 (Submodule.span F2 ({p.1, p.2} : Set V)) = 2 := by
        intro h
        exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have h2 := abs_fApprox2_le_two_of_bad hbool p hnd
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [h2, abs_nonneg (fApprox2 ell F p.1 p.2), sq_abs (fApprox2 ell F p.1 p.2)]
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    nlinarith [hbadcard, hNpos]
  -- Split the average over `V × V` into degenerate and plane-spanning pairs.
  have hsplit : ∑ p : V × V, fApprox2 ell F p.1 p.2 ^ 2
      = ∑ p ∈ (Finset.univ : Finset (V × V)) \ goodPairs V, fApprox2 ell F p.1 p.2 ^ 2
        + ∑ p ∈ goodPairs V, fApprox2 ell F p.1 p.2 ^ 2 :=
    (Finset.sum_sdiff (Finset.filter_subset _ _)).symm
  have hSP : ∑ P : GrVertex 2 V, fApprox ell F 2 P ^ 2 = NP * B := by
    rw [hBdef, hNPdef]
    unfold Probability.avg
    rcases Nat.eq_zero_or_pos (Fintype.card (GrVertex 2 V)) with h0 | hpos
    · rw [Fintype.card_eq_zero_iff] at h0
      rw [Finset.univ_eq_empty, Finset.sum_empty]
      simp
    · have : (0 : ℝ) < (Fintype.card (GrVertex 2 V) : ℝ) := by exact_mod_cast hpos
      field_simp
  have hcardpair : (Fintype.card (V × V) : ℝ) = N * N := by
    rw [Fintype.card_prod, hNdef]
    push_cast
    ring
  have havg : Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2)
      = (∑ p ∈ (Finset.univ : Finset (V × V)) \ goodPairs V, fApprox2 ell F p.1 p.2 ^ 2
          + 6 * (NP * B)) / (N * N) := by
    unfold Probability.avg
    rw [hsplit, hgood, hSP, hcardpair]
  -- `|E - B| ≤ 2^18 / N`.
  have hgoodle : 6 * NP ≤ N * N := by
    rw [← hcount, ← hcardpair]
    exact_mod_cast Finset.card_le_card (Finset.subset_univ _)
  have hgap : |Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) - B|
      ≤ (2 : ℝ) ^ (18 : ℕ) / N := by
    rw [havg]
    have hbadeq : N * N - 6 * NP
        = (((Finset.univ : Finset (V × V)) \ goodPairs V).card : ℝ) := by
      rw [← hcount, ← hcardpair]
      have h := Finset.card_sdiff_add_card_eq_card
        (Finset.subset_univ (goodPairs V))
      have h' : ((((Finset.univ : Finset (V × V)) \ goodPairs V).card
          + (goodPairs V).card : ℕ) : ℝ) = (Fintype.card (V × V) : ℝ) := by
        rw [h, Finset.card_univ]
      push_cast at h'
      linarith
    have hrw : (∑ p ∈ (Finset.univ : Finset (V × V)) \ goodPairs V,
          fApprox2 ell F p.1 p.2 ^ 2 + 6 * (NP * B)) / (N * N) - B
        = (∑ p ∈ (Finset.univ : Finset (V × V)) \ goodPairs V,
            fApprox2 ell F p.1 p.2 ^ 2 - (N * N - 6 * NP) * B) / (N * N) := by
      field_simp
      ring
    rw [hrw, abs_div, abs_of_pos (by positivity : (0 : ℝ) < N * N), div_le_div_iff₀
      (by positivity) hNpos]
    have hnum : |∑ p ∈ (Finset.univ : Finset (V × V)) \ goodPairs V,
        fApprox2 ell F p.1 p.2 ^ 2 - (N * N - 6 * NP) * B| ≤ 12 * N + 3 * N * B := by
      refine le_trans (abs_sub _ _) ?_
      have hb2 : |(N * N - 6 * NP) * B| ≤ 3 * N * B := by
        rw [abs_mul, abs_of_nonneg hB0, hbadeq, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_right hbadcard hB0
      linarith [hbadsum, hb2]
    have h216 : (3 : ℝ) * N * B ≤ 3 * N * (2 : ℝ) ^ (16 : ℕ) :=
      mul_le_mul_of_nonneg_left hB16 (by positivity)
    nlinarith [hnum, h216, hNpos]
  -- Claim 6.2 at `r = 2`.
  have h62 := claim62 (V := V) (ell := ell) (r := 2) (by omega) hell (by omega) hk hbool hFc heta
  -- Express `N = 2^k` and compare the error terms.
  have hN2 : N = (2 : ℝ) ^ (Module.finrank F2 V) := by
    have h : Nat.card V = 2 ^ Module.finrank F2 V := card_eq_two_pow_finrank
    rw [Nat.card_eq_fintype_card] at h
    rw [hNdef]
    exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) h
  have hhalf : (2 : ℝ) ^ (Module.finrank F2 V / 2) ≤ (2 : ℝ) ^ (Module.finrank F2 V) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hfirst : (2 : ℝ) ^ (18 : ℕ) / N
      ≤ (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2) := by
    rw [hN2, div_le_div_iff₀ (by positivity) (by positivity)]
    have h18 : (2 : ℝ) ^ (18 : ℕ) ≤ (2 : ℝ) ^ (13 * ell ^ 4) := by
      refine pow_le_pow_right₀ (by norm_num) ?_
      have hp : (2 : ℕ) ^ 4 ≤ ell ^ 4 := Nat.pow_le_pow_left (by omega) 4
      have h4 : (16 : ℕ) ≤ ell ^ 4 := by norm_num at hp; exact hp
      linarith [h4]
    nlinarith [h18, hhalf, pow_pos (show (0:ℝ) < 2 by norm_num) (Module.finrank F2 V / 2)]
  have hsecond : 5 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2)
      ≤ (2 : ℝ) ^ (16 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h8 : (5 : ℝ) * (2 : ℝ) ^ (13 * ell ^ 4) ≤ (2 : ℝ) ^ (13 * ell ^ 4 + 3) := by
      rw [pow_add]
      nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) (13 * ell ^ 4)]
    refine le_trans h8 (pow_le_pow_right₀ (by norm_num) ?_)
    have h1 : 1 ≤ ell ^ 4 := Nat.one_le_pow _ _ (by omega)
    omega
  calc |Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) - eta / (gauss2 ell 2 : ℝ)|
      ≤ |Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) - B|
        + |B - eta / (gauss2 ell 2 : ℝ)| := abs_sub_le _ _ _
    _ ≤ (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2)
        + 4 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2) := by
        exact add_le_add (le_trans hgap hfirst) h62
    _ = 5 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2) := by ring
    _ ≤ _ := hsecond


end Level2

end Grassmann.NonExpanding
