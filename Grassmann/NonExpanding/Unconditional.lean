import Grassmann.NonExpanding.Appendix.D
import UniqueGames.KMS.Grassmann.Agreement
import UniqueGames.KMS.Grassmann.NoZoomOut

/-!
# Theorem 1.3 and Hypothesis 1.1 from the library's agreement theorems

This module proves the two agreement statements used in Appendix D of Dinur, Khot, Kindler,
Minzer and Safra, *On Non-Optimally Expanding Sets in Grassmann Graphs* (ECCC TR17-094), from
agreement theorems formalized elsewhere in the library.
`theorem13_unconditional` uses `UniqueGames.KMS.agreement_ellVsT`, Theorem D.1 of
Khot–Minzer–Safra, *On Independent Sets, 2-to-2 Games and Grassmann Graphs* (KMS16), a
list-decoding result for the `ℓ`-versus-`t` agreement test. `hypothesis11` follows from
`UniqueGames.DKKMS.mainHypothesis`, the main hypothesis of Dinur–Khot–Kindler–Minzer–Safra,
*Towards a proof of the 2-to-1 Games Conjecture?* (DKKMS). The proofs reconcile three
differences between the statements.

* Appendix D samples `L` and then `B ⊆ L`, while KMS samples `B` and then
  `L ⊇ B`. Biregularity makes both distributions uniform on flags, as expressed by
  `avg_subVertices_swap` and the flag-agreement identities below.
* The Grassmann consistency test samples edges with `dim(L ∩ L') = ell-1`.
  DKKMS first samples the intersection and then two superspaces independently, including
  the diagonal where acceptance is one. Thus its agreement is a mixture of edge consistency
  and one, giving the required inequality `consistency ≤ agr`.
* The imported agreement statements quantify over `V : Type`, while this development
  allows `V : Type u`. A finite F2-space is linearly equivalent to `Fin k → F2`;
  the agreement transport lemmas transfer the result back from that coordinate model.

The coordinate equivalence is chosen noncomputably.
-/

noncomputable section

namespace Grassmann.NonExpanding

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] {ell : ℕ}

/-! ## The coordinate model

`Fin k → F₂` is a `Type`-valued space of dimension `k`, so it receives every finite
`F₂`-space of dimension `k` along a linear equivalence.
-/

/-- The `Type 0` model of a `k`-dimensional `F₂`-space. -/
abbrev Coord (k : ℕ) : Type := Fin k → F2

instance (k : ℕ) : Fintype (Coord k) := inferInstanceAs (Fintype (Fin k → F2))

/-- The coordinate model has the dimension it should. -/
theorem finrank_coord (k : ℕ) : Module.finrank F2 (Coord k) = k := by
  simp

/-- **Every finite `F₂`-space descends to `Type 0`.** -/
theorem exists_coord_equiv (V : Type u) [AddCommGroup V] [Module F2 V] [Fintype V] :
    Nonempty (V ≃ₗ[F2] Coord (Module.finrank F2 V)) := by
  have : Module.Finite F2 V := Module.Finite.of_finite
  exact ⟨LinearEquiv.ofFinrankEq V (Coord (Module.finrank F2 V))
    (by rw [finrank_coord])⟩

/-! ## The two ways of writing the flag agreement

The lemmas below identify the flag average used by Appendix D with the KMS and DKKMS
formulations and transport agreement along a coordinate equivalence.
-/

open Boolean
open Classical in
/-- **The flag agreement** of `F` and `P`: the probability, over a uniform flag `B ⊆ L` with
`dim L = ℓ` and `dim B = b`, that `F[L]` restricted to `B` is `P[B]`. This is the quantity in
the list-decoding hypothesis `hKMS` of `theorem13`. -/
def flagAgreement (ell b : ℕ) (F : Labelling ell V)
    (P : ∀ B : GrVertex b V, (B : Submodule F2 V) →ₗ[F2] F2) : ℝ :=
  Probability.avg fun L : GrVertex ell V =>
    Probability.avgOn (subVertices b L) fun B =>
      if ∀ (v : V) (hB : v ∈ (B : Submodule F2 V)) (hL : v ∈ (L : Submodule F2 V)),
          P B ⟨v, hB⟩ = F L ⟨v, hL⟩ then 1 else 0

omit [DecidableEq V] in
/-- `flagAgreement` is a probability. -/
theorem flagAgreement_le_one {b : ℕ} (F : Labelling ell V)
    (P : ∀ B : GrVertex b V, (B : Submodule F2 V) →ₗ[F2] F2) :
    flagAgreement ell b F P ≤ 1 := by
  classical
  unfold flagAgreement Probability.avg
  rcases Nat.eq_zero_or_pos (Fintype.card (GrVertex ell V)) with hz | hpos
  · rw [hz]; norm_num
  · have hposR : (0 : ℝ) < (Fintype.card (GrVertex ell V) : ℝ) := by exact_mod_cast hpos
    rw [div_le_one hposR]
    calc ∑ L : GrVertex ell V, Probability.avgOn (subVertices b L) (fun B =>
            if ∀ (v : V) (hB : v ∈ (B : Submodule F2 V))
                (hL : v ∈ (L : Submodule F2 V)), P B ⟨v, hB⟩ = F L ⟨v, hL⟩ then 1 else 0)
        ≤ ∑ _L : GrVertex ell V, (1 : ℝ) :=
          Finset.sum_le_sum fun L _ =>
            avgOn_le_one _ _ fun B _ => by split_ifs <;> norm_num
      _ = (Fintype.card (GrVertex ell V) : ℝ) := by
          simp [Finset.card_univ]

omit [DecidableEq V] in
/-- **The flag exchange.**  `flagAgreement` is `UniqueGames.KMS.ellVsTValue`: both average the same
acceptance indicator over the same uniform flag distribution, one sampling `L` first and the
other `B` first. -/
theorem flagAgreement_eq_ellVsTValue {b : ℕ} (hb : b ≤ ell)
    (hell : ell ≤ Module.finrank F2 V) (F : Labelling ell V)
    (P : ∀ B : GrVertex b V, (B : Submodule F2 V) →ₗ[F2] F2) :
    flagAgreement ell b F P = UniqueGames.KMS.ellVsTValue F P := by
  classical
  have hswap := avg_subVertices_swap (V := V) (ell := ell) hb hell
    (fun L B => UniqueGames.KMS.ellVsTConsistent F P B L)
  -- `KMS.zoom ell B ⊤` is `grSlice ell B ⊤` by definition, so this is the swap's right side.
  have hR : UniqueGames.KMS.ellVsTValue F P
      = Probability.avg fun B : GrVertex b V =>
          Probability.avgOn (grSlice ell (B : Submodule F2 V) ⊤) fun L =>
            UniqueGames.KMS.ellVsTConsistent F P B L := rfl
  rw [hR, ← hswap]
  unfold flagAgreement
  refine congrArg Probability.avg (funext fun L => ?_)
  refine UniqueGames.DKKMS.avgOn_congr _ fun B hBmem => ?_
  have hBL : (B : Submodule F2 V) ≤ (L : Submodule F2 V) := mem_subVertices.mp hBmem
  -- The two acceptance indicators agree: `P B = (F L)|_B` as linear maps is the pointwise
  -- statement, the membership proofs being irrelevant.
  have hiff : (∀ (v : V) (hB : v ∈ (B : Submodule F2 V)) (hL : v ∈ (L : Submodule F2 V)),
      P B ⟨v, hB⟩ = F L ⟨v, hL⟩) ↔ P B = Grassmann.resLE hBL (F L) := by
    constructor
    · intro h
      ext x
      exact h (x : V) x.2 (hBL x.2)
    · intro h v hB hL
      simpa using LinearMap.congr_fun h ⟨v, hB⟩
  simp only [UniqueGames.KMS.ellVsTConsistent, dite_eq_left hBL]
  by_cases hc : P B = Grassmann.resLE hBL (F L)
  · rw [ite_eq_left hc, ite_eq_left (hiff.mpr hc)]
  · rw [ite_eq_right hc, ite_eq_right fun h => hc (hiff.mp h)]

omit [DecidableEq V] in
/-- **The two global-agreement definitions agree.**  This paper's `globalAgreement` is a
`grDensity` of a filter; DKKMS's is an average of an indicator. -/
theorem globalAgreement_eq_dkkms (F : Labelling ell V) (H : V →ₗ[F2] F2) :
    globalAgreement ell F H = UniqueGames.DKKMS.globalAgreement F H := by
  classical
  have hpred : ∀ L : GrVertex ell V,
      (∀ (v : V) (hv : v ∈ (L : Submodule F2 V)), F L ⟨v, hv⟩ = H v)
        ↔ F L = Grassmann.globalRes H (L : Submodule F2 V) := by
    intro L
    constructor
    · intro h
      ext x
      exact h (x : V) x.2
    · intro h v hv
      exact LinearMap.congr_fun h ⟨v, hv⟩
  unfold globalAgreement grDensity UniqueGames.DKKMS.globalAgreement Probability.avg
  congr 1
  rw [Finset.sum_boole]
  congr 1
  exact congrArg Finset.card (Finset.filter_congr fun L _ => by simpa using hpred L)

omit [DecidableEq V] in
/-- **The `ℓ`-versus-`t` acceptance indicator transports along a linear equivalence.**  The
counterpart of `UniqueGames.KMS.NoZoomOut.agreeOn_assignmentCongr` for the flag test. -/
theorem ellVsTConsistent_assignmentCongr {U : Type*} [AddCommGroup U] [Module F2 U]
    [Fintype U] [DecidableEq U] {b : ℕ} (e : V ≃ₗ[F2] U) (F : Labelling ell V)
    (P : ∀ B : GrVertex b V, (B : Submodule F2 V) →ₗ[F2] F2)
    (B : GrVertex b V) (L : GrVertex ell V) :
    UniqueGames.KMS.ellVsTConsistent (UniqueGames.KMS.assignmentCongr e F) (UniqueGames.KMS.assignmentCongr e P)
        (Grassmann.grVertexCongr e b B) (Grassmann.grVertexCongr e ell L)
      = UniqueGames.KMS.ellVsTConsistent F P B L := by
  classical
  have hle : ((Grassmann.grVertexCongr e b B : GrVertex b U) : Submodule F2 U)
        ≤ ((Grassmann.grVertexCongr e ell L : GrVertex ell U) : Submodule F2 U)
      ↔ (B : Submodule F2 V) ≤ (L : Submodule F2 V) := by
    rw [UniqueGames.KMS.NoZoomOut.coe_grVertexCongr, UniqueGames.KMS.NoZoomOut.coe_grVertexCongr]
    exact Submodule.map_le_map_iff_of_injective e.injective _ _
  by_cases hBL : (B : Submodule F2 V) ≤ (L : Submodule F2 V)
  · -- Both sides take the containment branch; compare the two label equalities pointwise.
    have hBL' := hle.mpr hBL
    unfold UniqueGames.KMS.ellVsTConsistent
    rw [dite_eq_left hBL', dite_eq_left hBL]
    have hval : (UniqueGames.KMS.assignmentCongr e P (Grassmann.grVertexCongr e b B)
          = Grassmann.resLE hBL' (UniqueGames.KMS.assignmentCongr e F (Grassmann.grVertexCongr e ell L)))
        ↔ (P B = Grassmann.resLE hBL (F L)) := by
      constructor
      · intro hEq
        ext x
        have hx : (e (x : V)) ∈ Submodule.map (e : V →ₗ[F2] U) (B : Submodule F2 V) :=
          ⟨(x : V), x.2, rfl⟩
        have := congrArg (fun k => k ⟨e (x : V), hx⟩) hEq
        simp only [Grassmann.resLE_apply] at this
        rw [UniqueGames.KMS.NoZoomOut.assignmentCongr_apply e P B,
          UniqueGames.KMS.NoZoomOut.assignmentCongr_apply e F L] at this
        simpa using this
      · intro hEq
        ext y
        have hy : ((y : U)) ∈ Submodule.map (e : V →ₗ[F2] U) (B : Submodule F2 V) := y.2
        obtain ⟨x, hx, hxe⟩ := hy
        simp only [Grassmann.resLE_apply]
        rw [UniqueGames.KMS.NoZoomOut.assignmentCongr_apply e P B,
          UniqueGames.KMS.NoZoomOut.assignmentCongr_apply e F L]
        have := congrArg (fun k => k ⟨e.symm (y : U), by rw [← hxe]; simpa using hx⟩) hEq
        simpa using this
    by_cases hc : P B = Grassmann.resLE hBL (F L)
    · rw [ite_eq_left hc, ite_eq_left (hval.mpr hc)]
    · rw [ite_eq_right hc, ite_eq_right fun h => hc (hval.mp h)]
  · unfold UniqueGames.KMS.ellVsTConsistent
    rw [dite_eq_right fun h => hBL (hle.mp h), dite_eq_right hBL]

omit [DecidableEq V] in
/-- **`ellVsTValue` transports along a linear equivalence.**  The KMS counterpart of
`agrT_assignmentCongr`, whose proof this follows. -/
theorem ellVsTValue_assignmentCongr {U : Type*} [AddCommGroup U] [Module F2 U] [Fintype U]
    [DecidableEq U] {b : ℕ} (e : V ≃ₗ[F2] U) (F : Labelling ell V)
    (P : ∀ B : GrVertex b V, (B : Submodule F2 V) →ₗ[F2] F2) :
    UniqueGames.KMS.ellVsTValue (UniqueGames.KMS.assignmentCongr e F) (UniqueGames.KMS.assignmentCongr e P)
      = UniqueGames.KMS.ellVsTValue F P := by
  classical
  unfold UniqueGames.KMS.ellVsTValue
  rw [← Probability.avg_equiv (Grassmann.grVertexCongr e b)]
  refine congrArg Probability.avg (funext fun B => ?_)
  have hQ : ((Grassmann.grVertexCongr e b B : GrVertex b U) : Submodule F2 U)
      = Submodule.map (e : V →ₗ[F2] U) (B : Submodule F2 V) := rfl
  have htop : Submodule.map (e : V →ₗ[F2] U) (⊤ : Submodule F2 V) = (⊤ : Submodule F2 U) := by
    rw [Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective
  rw [hQ, ← htop, UniqueGames.KMS.NoZoomOut.avgOn_zoom_congr]
  refine UniqueGames.DKKMS.avgOn_congr _ fun L _ => ?_
  exact ellVsTConsistent_assignmentCongr e F P B L

/-! ## [KMS16, Theorem D.1] over `Type u`

`UniqueGames.KMS.agreement_ellVsT` is stated over `V : Type`, so the proof below passes through
`Coord k` and the three transport lemmas above.
-/

/-- **The list-decoding step of TR17-094 Appendix D.**  For `γ > 0` there is `ℓ₀` such that,
for `ℓ ≥ ℓ₀` and `2ℓ ≤ dim W`: if an assignment `P` on `⌊ℓ/10⌋`-spaces agrees with `F` on a
`γ` fraction of the flags `B ⊆ L`, then some global linear function matches `F` on a
`γ³/300` fraction of the `ℓ`-spaces.

This is `UniqueGames.KMS.agreement_ellVsT` (KMS16 Theorem D.1) transferred from `Type` to
`Type u` and stated with `flagAgreement` and `globalAgreement`.  Its `γ³/300` is *stronger*
than the `γ⁶/2¹²` that `theorem13`'s `hKMS` asks for; see
`exists_globalAgreement_of_flagAgreement_pow_six`. -/
theorem exists_globalAgreement_of_flagAgreement (gamma : ℝ) (hgamma : 0 < gamma) :
    ∃ ell₀ : ℕ, ∀ ell : ℕ, ell₀ ≤ ell →
      ∀ (W : Type u) [AddCommGroup W] [Module F2 W] [Fintype W] [DecidableEq W],
        2 * ell ≤ Module.finrank F2 W →
        ∀ (F : Labelling ell W)
          (P : ∀ B : GrVertex (ell / 10) W, (B : Submodule F2 W) →ₗ[F2] F2),
          gamma ≤ flagAgreement ell (ell / 10) F P →
            ∃ H : W →ₗ[F2] F2, gamma ^ 3 / 300 ≤ globalAgreement ell F H := by
  classical
  obtain ⟨ell₀, hKMSmain⟩ := UniqueGames.KMS.agreement_ellVsT gamma hgamma
  refine ⟨ell₀, fun ell hell W _ _ _ _ hdim F P hflag => ?_⟩
  -- descend to the coordinate model
  set k : ℕ := Module.finrank F2 W with hk
  obtain ⟨e⟩ := exists_coord_equiv W
  have : Module.Finite F2 W := Module.Finite.of_finite
  have hcoord : Module.finrank F2 (Coord k) = k := finrank_coord k
  set F0 : UniqueGames.DKKMS.Assignment ell (Coord k) := UniqueGames.KMS.assignmentCongr e F with hF0
  set P0 : UniqueGames.DKKMS.Assignment (ell / 10) (Coord k) := UniqueGames.KMS.assignmentCongr e P with hP0
  have hdim0 : 2 * ell ≤ Module.finrank F2 (Coord k) := by rw [hcoord]; exact hdim
  -- the hypothesis, moved across
  have hvalue : gamma ≤ UniqueGames.KMS.ellVsTValue F0 P0 := by
    rw [hF0, hP0, ellVsTValue_assignmentCongr e F P,
      ← flagAgreement_eq_ellVsTValue (by omega) (by omega) F P]
    exact hflag
  obtain ⟨g0, hg0⟩ := hKMSmain ell hell (Coord k) hdim0 F0 P0 hvalue
  -- and the conclusion, moved back
  refine ⟨g0.comp (e : W →ₗ[F2] Coord k), ?_⟩
  have hcomp : (g0.comp (e : W →ₗ[F2] Coord k)).comp (e.symm : Coord k →ₗ[F2] W) = g0 := by
    ext x; simp
  have hkey := UniqueGames.KMS.avg_assignmentCongr_eq_globalRes e F (g0.comp (e : W →ₗ[F2] Coord k))
  rw [hcomp] at hkey
  rw [globalAgreement_eq_dkkms]
  calc gamma ^ 3 / 300 ≤ UniqueGames.DKKMS.globalAgreement F0 g0 := hg0
    _ = UniqueGames.DKKMS.globalAgreement F (g0.comp (e : W →ₗ[F2] Coord k)) := hkey

/-- **The same, at the exponent `theorem13` asks for.**  `γ ≤ 1` always (it is a
probability), so `γ⁶ ≤ γ³`, and `300 ≤ 2¹²`; the KMS bound therefore implies the paper's. -/
theorem exists_globalAgreement_of_flagAgreement_pow_six (gamma : ℝ) (hgamma : 0 < gamma) :
    ∃ ell₀ : ℕ, ∀ ell : ℕ, ell₀ ≤ ell →
      ∀ (W : Type u) [AddCommGroup W] [Module F2 W] [Fintype W] [DecidableEq W],
        2 * ell ≤ Module.finrank F2 W →
        ∀ (F : Labelling ell W)
          (P : ∀ B : GrVertex (ell / 10) W, (B : Submodule F2 W) →ₗ[F2] F2),
          gamma ≤ flagAgreement ell (ell / 10) F P →
            ∃ H : W →ₗ[F2] F2,
              gamma ^ 6 / (2 : ℝ) ^ (12 : ℕ) ≤ globalAgreement ell F H := by
  obtain ⟨ell₀, hmain⟩ := exists_globalAgreement_of_flagAgreement gamma hgamma
  refine ⟨ell₀, fun ell hell W _ _ _ _ hdim F P hflag => ?_⟩
  obtain ⟨H, hH⟩ := hmain ell hell W hdim F P hflag
  refine ⟨H, le_trans ?_ hH⟩
  -- `γ ≤ 1`, because `flagAgreement` is an average of an indicator.
  have hg1 : gamma ≤ 1 := le_trans hflag (flagAgreement_le_one F P)
  have hpow : gamma ^ 6 ≤ gamma ^ 3 :=
    pow_le_pow_of_le_one hgamma.le hg1 (by norm_num)
  have h300 : (300 : ℝ) ≤ (2 : ℝ) ^ (12 : ℕ) := by norm_num
  have h3nn : (0 : ℝ) ≤ gamma ^ 3 := by positivity
  calc gamma ^ 6 / (2 : ℝ) ^ (12 : ℕ)
      ≤ gamma ^ 3 / (2 : ℝ) ^ (12 : ℕ) := by gcongr
    _ ≤ gamma ^ 3 / 300 := by gcongr

/-! ## TR17-094 Theorem 1.3, without the list-decoding hypothesis

The paper states Theorem 1.3 as "for every `δ > 1/2` there exists `ε > 0` such that the
following holds for sufficiently large `k, ℓ`".  `theorem13` fixes `ℓ` and `k` and
takes the list-decoding step as a hypothesis; the version below has the printed quantifier
order, which is where KMS's `ℓ₀` can live, and takes no such hypothesis.
-/

/-- **TR17-094 Theorem 1.3** (restated in Appendix D), unconditionally.  For every
`δ > 1/2` there is an `ε > 0` such that, for all large enough `ℓ` and then all large enough
`k`, a labelling of `G(V, ℓ)` with `δ`-consistency agrees with some global linear function on
an `ε` fraction of the `ℓ`-spaces.

`ε = ((δ - 1/2)²/2)⁶ / 2¹²` is the paper's own constant.  The list-decoding step `hKMS` that
`theorem13` takes as a hypothesis is proved here as
`exists_globalAgreement_of_flagAgreement_pow_six`, i.e. by `UniqueGames.KMS.agreement_ellVsT`. -/
theorem theorem13_unconditional (delta : ℝ) (hdelta : 1 / 2 < delta) :
    ∃ eps : ℝ, 0 < eps ∧
      ∃ ell₀ : ℕ, ∀ ell : ℕ, ell₀ ≤ ell →
        ∃ k₀ : ℕ, ∀ (W : Type u) [AddCommGroup W] [Module F2 W] [Fintype W] [DecidableEq W],
          k₀ ≤ Module.finrank F2 W →
          ∀ F : Labelling ell W, delta ≤ consistency ell F →
            ∃ H : W →ₗ[F2] F2, eps ≤ globalAgreement ell F H := by
  classical
  have heps : 0 < (delta - 1 / 2) ^ 2 / 2 := by positivity
  obtain ⟨ell₁, hlist⟩ :=
    exists_globalAgreement_of_flagAgreement_pow_six.{u} ((delta - 1 / 2) ^ 2 / 2) heps
  refine ⟨((delta - 1 / 2) ^ 2 / 2) ^ 6 / (2 : ℝ) ^ (12 : ℕ), by positivity,
    max ell₁ 11, fun ell hell => ?_⟩
  have hell₁ : ell₁ ≤ ell := le_trans (le_max_left _ _) hell
  have hell11 : 10 < ell := lt_of_lt_of_le (by omega) (le_trans (le_max_right _ _) hell)
  refine ⟨7 * ell ^ 2 + 1, fun W _ _ _ _ hk F hcons => ?_⟩
  -- `7ℓ² + 1 ≤ k` supplies both of `theorem13`'s dimension hypotheses and KMS's `2ℓ ≤ k`.
  have hdim2 : 2 * ell ≤ Module.finrank F2 W := by nlinarith [sq_nonneg (ell : ℕ)]
  refine theorem13 hell11 (m := Module.finrank F2 W - ell) (by omega) hk hdelta F hcons ?_
  rintro b rfl ⟨P, hP⟩
  exact hlist ell hell₁ W hdim2 F P hP

/-! ## TR17-094 Hypothesis 1.1

`Hypothesis11` is the DKKMS agreement hypothesis in this paper's notation.  It is
`UniqueGames.DKKMS.MainHypothesis`, proved as `UniqueGames.DKKMS.mainHypothesis`.  The lemmas
here relate the two statements: the edge distributions (`consistency_le_agr`), the window
averages (`agrWith_eq_avgOn_indicator`), a single dimension `r` in place of separate zoom-in
and zoom-out dimensions (`exists_zoomIn_pad`, `exists_zoomOut_shrink`), and the universe level.
-/

section Hypothesis11

variable [Module.Finite F2 V]

omit [Fintype V] [DecidableEq V] [Module.Finite F2 V] in
/-- The DKKMS acceptance indicator at the intersection of an edge is this paper's
`testAccepts`. -/
theorem agreeOn_inf_eq_testAccepts (F : Labelling ell V) (L L' : GrVertex ell V) :
    UniqueGames.DKKMS.agreeOn F ((L : Submodule F2 V) ⊓ (L' : Submodule F2 V)) L L'
      = if testAccepts F L L' then (1 : ℝ) else 0 := by
  classical
  have hiff : (Grassmann.resLE
        (inf_le_left : (L : Submodule F2 V) ⊓ (L' : Submodule F2 V) ≤ L) (F L)
      = Grassmann.resLE
        (inf_le_right : (L : Submodule F2 V) ⊓ (L' : Submodule F2 V) ≤ L') (F L'))
      ↔ testAccepts F L L' := by
    constructor
    · intro h v hv hL hL'
      simpa using LinearMap.congr_fun h ⟨v, hv⟩
    · intro h
      ext x
      have hx : (x : V) ∈ (L : Submodule F2 V) ⊓ (L' : Submodule F2 V) := x.2
      simpa using h (x : V) hx hx.1 hx.2
  unfold UniqueGames.DKKMS.agreeOn
  rw [dite_eq_left (⟨inf_le_left, inf_le_right⟩ :
    (L : Submodule F2 V) ⊓ (L' : Submodule F2 V) ≤ (L : Submodule F2 V) ∧
      (L : Submodule F2 V) ⊓ (L' : Submodule F2 V) ≤ (L' : Submodule F2 V))]
  by_cases hc : testAccepts F L L'
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
  · rw [ite_eq_right fun h => hc (hiff.mp h), ite_eq_right hc]

omit [DecidableEq V] [Module.Finite F2 V] in
/-- **`consistency` is the uniform ordered-edge agreement.**  The paper's test picks `L, L'`
with `dim(L ∩ L') = ℓ - 1`, i.e. a uniform ordered edge; `consistency` picks `L` and then a
uniform neighbour.  The Grassmann graph is `grDegree ℓ m`-regular
(`card_adjacent_eq_grDegree`), so the two distributions coincide.

`UniqueGames.BKS.AdjacentPair`'s `Fintype` instance is built by `Fintype.ofInjective`, not from
`DecidablePred`, so `Fintype.card_subtype` will not match it; everything below crosses to
the edge `Finset` along an explicit equivalence instead. -/
theorem consistency_eq_avg_edgeAgreement {m : ℕ} (hell : 0 < ell) (hm : 0 < m)
    (hk : Module.finrank F2 V = ell + m) (F : Labelling ell V) :
    consistency ell F = Probability.avg (UniqueGames.BKS.edgeAgreement F) := by
  classical
  set E : Finset (GrVertex ell V × GrVertex ell V) :=
    Finset.univ.filter (fun p => GrVertex.Adjacent p.1 p.2) with hE
  have hmemE : ∀ p : GrVertex ell V × GrVertex ell V,
      p ∈ E ↔ GrVertex.Adjacent p.1 p.2 := by
    intro p; rw [hE]; simp
  let eqv : UniqueGames.BKS.AdjacentPair ell V ≃ {p // p ∈ E} :=
    { toFun := fun p => ⟨p.1, (hmemE p.1).mpr p.2⟩
      invFun := fun p => ⟨p.1, (hmemE p.1).mp p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  -- the edge sum, as a sum over the edge `Finset`
  have hsum : ∑ p : UniqueGames.BKS.AdjacentPair ell V, UniqueGames.BKS.edgeAgreement F p
      = ∑ p ∈ E, (if testAccepts F p.1 p.2 then (1 : ℝ) else 0) := by
    rw [Fintype.sum_equiv eqv (fun p => UniqueGames.BKS.edgeAgreement F p)
      (fun p : {p // p ∈ E} => if testAccepts F p.1.1 p.1.2 then (1 : ℝ) else 0)
      (fun p => agreeOn_inf_eq_testAccepts F p.1.1 p.1.2)]
    exact Finset.sum_coe_sort E (fun p => if testAccepts F p.1 p.2 then (1 : ℝ) else 0)
  have hcard : Fintype.card (UniqueGames.BKS.AdjacentPair ell V) = E.card := by
    rw [Fintype.card_congr eqv, Fintype.card_coe]
  -- the edge `Finset`, sliced by its first coordinate
  have hEsum : ∀ g : GrVertex ell V × GrVertex ell V → ℝ,
      ∑ p ∈ E, g p
        = ∑ L : GrVertex ell V, ∑ L' ∈ Finset.univ.filter (GrVertex.Adjacent L), g (L, L') := by
    intro g
    rw [hE, Finset.sum_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun L _ => (Finset.sum_filter _ _).symm
  have hEcard : E.card = Fintype.card (GrVertex ell V) * grDegree ell m := by
    have hstep : E.card
        = ∑ _L : GrVertex ell V, grDegree ell m := by
      rw [hE, Finset.card_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun L _ => by
        rw [← Finset.card_filter]
        exact card_adjacent_eq_grDegree hell hk L
    rw [hstep, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [consistency_eq_div hell hm hk F]
  unfold Probability.avg
  rw [hsum, hEsum, hcard, hEcard]
  push_cast
  ring_nf

omit [DecidableEq V] [Module.Finite F2 V] in
/-- **Perfect completeness for the paper's test.**  The Grassmann encoding of a global
linear function passes the edge test with probability `1`.

This also shows the hypothesis `δ ≤ consistency ℓ F` of `theorem13_unconditional` and
`hypothesis11` is satisfiable: the `F` here attains `consistency = 1`, so that hypothesis holds
for every `δ ≤ 1`, in particular throughout `theorem13_unconditional`'s regime
`1/2 < δ ≤ 1`. -/
theorem consistency_globalAssignment {m : ℕ} (hell : 0 < ell) (hm : 0 < m)
    (hk : Module.finrank F2 V = ell + m) (g : V →ₗ[F2] F2) :
    consistency ell (fun L : GrVertex ell V =>
      Grassmann.globalRes g (L : Submodule F2 V)) = 1 := by
  classical
  have hne : Nonempty (GrVertex ell V) := Grassmann.grVertex_nonempty (by omega)
  have hinner : ∀ L : GrVertex ell V,
      Probability.avgOn (Finset.univ.filter (GrVertex.Adjacent L))
        (fun L' => if testAccepts
            (fun L : GrVertex ell V => Grassmann.globalRes g (L : Submodule F2 V)) L L'
          then (1 : ℝ) else 0) = 1 := by
    intro L
    refine UniqueGames.DKKMS.avgOn_eq_one_of_forall ?_ fun L' _ => ?_
    · rw [← Finset.card_pos, card_adjacent_eq_grDegree hell hk L]
      exact grDegree_pos hell hm
    · exact ite_eq_left fun _ _ _ _ => rfl
  unfold consistency
  rw [Probability.avg_eq_of_const hinner, Probability.avg_const]

omit [DecidableEq V] [Module.Finite F2 V] in
/-- **The diagonal only helps.**  `UniqueGames.DKKMS.agr` samples the intersection first and
then two superspaces *independently*, so it is a mixture of the uniform-edge agreement and the
always-accepting diagonal.  Hence it dominates `consistency`, which is the direction needed
to apply `UniqueGames.DKKMS.mainHypothesis`. -/
theorem consistency_le_agr {m : ℕ} (hell : 0 < ell) (hm : 0 < m)
    (hk : Module.finrank F2 V = ell + m) (F : Labelling ell V) :
    consistency ell F ≤ UniqueGames.DKKMS.agr F := by
  rw [consistency_eq_avg_edgeAgreement hell hm hk F]
  exact UniqueGames.BKS.avg_edgeAgreement_le_agr (n := ell + m) hell (by omega) hk F

/-- **Biregular averaging between two windows.**  If the incidence between `S` and `T` is
biregular — every `a ∈ S` meets `da` elements of `T` and every `b ∈ T` meets `db` elements
of `S` — then averaging `f` over `T` is the same as averaging, over `a ∈ S`, the average of
`f` on `a`'s neighbourhood.  Both padding lemmas below are this with `S` a set of
intermediate subspaces. -/
theorem avgOn_avgOn_swap {alpha beta : Type*} [DecidableEq alpha] [DecidableEq beta]
    (S : Finset alpha) (T : Finset beta) (R : alpha → Finset beta) (Rt : beta → Finset alpha)
    (hR : ∀ a ∈ S, R a ⊆ T) (hRt : ∀ b ∈ T, Rt b ⊆ S)
    (hmem : ∀ a ∈ S, ∀ b ∈ T, (b ∈ R a ↔ a ∈ Rt b))
    {da db : ℕ} (hda : ∀ a ∈ S, (R a).card = da) (hdb : ∀ b ∈ T, (Rt b).card = db)
    (hda0 : 0 < da) (hdb0 : 0 < db) (hS : S.Nonempty) (f : beta → ℝ) :
    Probability.avgOn S (fun a => Probability.avgOn (R a) f) = Probability.avgOn T f := by
  classical
  -- the double count, for an arbitrary summand
  have hswap : ∀ g : beta → ℝ,
      ∑ a ∈ S, ∑ b ∈ R a, g b = ∑ b ∈ T, ∑ _a ∈ Rt b, g b := by
    intro g
    refine Finset.sum_comm' (fun a b => ?_)
    constructor
    · rintro ⟨haS, hbRa⟩
      exact ⟨(hmem a haS b (hR a haS hbRa)).mp hbRa, hR a haS hbRa⟩
    · rintro ⟨haRt, hbT⟩
      exact ⟨hRt b hbT haRt, (hmem a (hRt b hbT haRt) b hbT).mpr haRt⟩
  have hTne : T.Nonempty := by
    obtain ⟨a, haS⟩ := hS
    have hcard : (R a).card = da := hda a haS
    obtain ⟨b, hb⟩ : (R a).Nonempty := Finset.card_pos.mp (by rw [hcard]; exact hda0)
    exact ⟨b, hR a haS hb⟩
  have hScard : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hTcard : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.mpr hTne
  -- the cardinality identity, from the double count at `g = 1`
  have hcount : (S.card : ℝ) * da = (T.card : ℝ) * db := by
    have h := hswap (fun _ => (1 : ℝ))
    have hLside : ∑ a ∈ S, ∑ _b ∈ R a, (1 : ℝ) = (S.card : ℝ) * (da : ℝ) := by
      rw [Finset.sum_congr rfl fun a haS => by
        rw [Finset.sum_const, hda a haS, nsmul_eq_mul, mul_one],
        Finset.sum_const, nsmul_eq_mul]
    have hRside : ∑ b ∈ T, ∑ _a ∈ Rt b, (1 : ℝ) = (T.card : ℝ) * (db : ℝ) := by
      rw [Finset.sum_congr rfl fun b hbT => by
        rw [Finset.sum_const, hdb b hbT, nsmul_eq_mul, mul_one],
        Finset.sum_const, nsmul_eq_mul]
    rw [← hLside, ← hRside]
    exact h
  -- both sides, written out
  have hinner : ∀ a ∈ S, Probability.avgOn (R a) f = (∑ b ∈ R a, f b) / (da : ℝ) := by
    intro a haS
    unfold Probability.avgOn
    rw [dite_eq_right (show ¬((R a).card = 0) by rw [hda a haS]; omega), hda a haS]
  have hlhs : Probability.avgOn S (fun a => Probability.avgOn (R a) f)
      = (∑ a ∈ S, ∑ b ∈ R a, f b) / ((S.card : ℝ) * (da : ℝ)) := by
    rw [UniqueGames.DKKMS.avgOn_congr S hinner]
    unfold Probability.avgOn
    rw [dite_eq_right (show ¬(S.card = 0) from Finset.card_ne_zero.mpr hS), ← Finset.sum_div]
    rw [div_div, mul_comm (da : ℝ)]
  have hrhs : Probability.avgOn T f = (∑ b ∈ T, f b) / (T.card : ℝ) := by
    unfold Probability.avgOn
    rw [dite_eq_right (show ¬(T.card = 0) from Finset.card_ne_zero.mpr hTne)]
  have hdbR : (0 : ℝ) < (db : ℝ) := by exact_mod_cast hdb0
  rw [hlhs, hrhs, hswap f, hcount,
    Finset.sum_congr rfl fun b hbT => by
      rw [Finset.sum_const, hdb b hbT, nsmul_eq_mul], ← Finset.mul_sum]
  rw [mul_comm ((T.card : ℝ)) ((db : ℝ)), mul_div_mul_left _ _ (ne_of_gt hdbR)]

/-- If a window average is at least `C`, some member of the window is. -/
theorem exists_le_of_avgOn_le {alpha : Type*} [DecidableEq alpha] {S : Finset alpha}
    {g : alpha → ℝ} {C : ℝ} (hS : S.Nonempty) (h : C ≤ Probability.avgOn S g) :
    ∃ a ∈ S, C ≤ g a := by
  classical
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hsum : ∑ _a ∈ S, C ≤ ∑ a ∈ S, g a := by
    rw [Finset.sum_const, nsmul_eq_mul]
    unfold Probability.avgOn at h
    rw [dite_eq_right (show ¬(S.card = 0) from Finset.card_ne_zero.mpr hS),
      le_div_iff₀ hcard] at h
    linarith
  exact Finset.exists_le_of_sum_le hS hsum

omit [DecidableEq V] [Module.Finite F2 V] in
/-- **Zoom-in padding.**  A window `Gr[Q, B]` on which `f` averages at least `C` has, for
every `r` between `dim Q` and `ℓ`, a sub-window `Gr[Q', B]` with `Q ≤ Q' ≤ B`,
`dim Q' = r`, and average still at least `C`.

The windows `Gr[Q', B]`, as `Q'` ranges over the `r`-spaces between `Q` and `B`, average to
`Gr[Q, B]`: the incidence `Q' ⊆ L` is biregular because the number of `r`-spaces between `Q`
and an `ℓ`-space `L` depends only on `ℓ` and `dim Q`. -/
theorem exists_zoomIn_pad {Q B : Submodule F2 V} (hQB : Q ≤ B) {r : ℕ}
    (hQr : Module.finrank F2 Q ≤ r) (hr : r ≤ ell) (hell : ell ≤ Module.finrank F2 B)
    (f : GrVertex ell V → ℝ) {C : ℝ} (hC : C ≤ Probability.avgOn (grSlice ell Q B) f) :
    ∃ Q' : Submodule F2 V, Q ≤ Q' ∧ Q' ≤ B ∧ Module.finrank F2 Q' = r ∧
      C ≤ Probability.avgOn (grSlice ell Q' B) f := by
  classical
  have hSne : (grSlice r Q B).Nonempty :=
    (grSlice_nonempty_iff hQB).mpr ⟨hQr, le_trans hr hell⟩
  have hR : ∀ Q' ∈ grSlice r Q B,
      grSlice ell (Q' : Submodule F2 V) B ⊆ grSlice ell Q B := by
    intro Q' hQ'S L hL
    rw [mem_grSlice] at hQ'S hL ⊢
    exact ⟨le_trans hQ'S.1 hL.1, hL.2⟩
  have hRt : ∀ L ∈ grSlice ell Q B,
      grSlice r Q (L : Submodule F2 V) ⊆ grSlice r Q B := by
    intro L hLT Q' hQ'
    rw [mem_grSlice] at hLT hQ' ⊢
    exact ⟨hQ'.1, le_trans hQ'.2 hLT.2⟩
  have hmem : ∀ Q' ∈ grSlice r Q B, ∀ L ∈ grSlice ell Q B,
      (L ∈ grSlice ell (Q' : Submodule F2 V) B
        ↔ Q' ∈ grSlice r Q (L : Submodule F2 V)) := by
    intro Q' hQ'S L hLT
    rw [mem_grSlice] at hQ'S hLT
    rw [mem_grSlice, mem_grSlice]
    exact ⟨fun h => ⟨hQ'S.1, h.1⟩, fun h => ⟨h.2, hLT.2⟩⟩
  have hda : ∀ Q' ∈ grSlice r Q B, (grSlice ell (Q' : Submodule F2 V) B).card
      = gauss2 (Module.finrank F2 B - r) (ell - r) := by
    intro Q' hQ'S
    rw [mem_grSlice] at hQ'S
    rw [card_grSlice_eq_gauss2 hQ'S.2 (by rw [Q'.2]; exact hr), Q'.2]
  have hdb : ∀ L ∈ grSlice ell Q B, (grSlice r Q (L : Submodule F2 V)).card
      = gauss2 (ell - Module.finrank F2 Q) (r - Module.finrank F2 Q) := by
    intro L hLT
    rw [mem_grSlice] at hLT
    rw [card_grSlice_eq_gauss2 hLT.1 hQr, L.2]
  have hda0 : 0 < gauss2 (Module.finrank F2 B - r) (ell - r) := gauss2_pos (by omega)
  have hdb0 : 0 < gauss2 (ell - Module.finrank F2 Q) (r - Module.finrank F2 Q) :=
    gauss2_pos (by omega)
  have hkey := avgOn_avgOn_swap (grSlice r Q B) (grSlice ell Q B)
    (fun Q' : GrVertex r V => grSlice ell (Q' : Submodule F2 V) B)
    (fun L : GrVertex ell V => grSlice r Q (L : Submodule F2 V))
    hR hRt hmem hda hdb hda0 hdb0 hSne f
  obtain ⟨Q', hQ'S, hQ'ge⟩ := exists_le_of_avgOn_le (C := C) hSne (by rw [hkey]; exact hC)
  rw [mem_grSlice] at hQ'S
  exact ⟨(Q' : Submodule F2 V), hQ'S.1, hQ'S.2, Q'.2, hQ'ge⟩

omit [DecidableEq V] [Module.Finite F2 V] in
/-- **Zoom-out shrinking.**  Dually, `B` may be replaced by a `B' ≤ B` of any prescribed
larger codimension `c`, still containing `Q` and still carrying average at least `C`. -/
theorem exists_zoomOut_shrink {Q B : Submodule F2 V} (hQB : Q ≤ B) {c : ℕ}
    (hc : submoduleCodim B ≤ c) (hQell : Module.finrank F2 Q ≤ ell)
    (hBV : Module.finrank F2 B ≤ Module.finrank F2 V)
    (hcell : ell + c ≤ Module.finrank F2 V)
    (f : GrVertex ell V → ℝ) {C : ℝ} (hC : C ≤ Probability.avgOn (grSlice ell Q B) f) :
    ∃ B' : Submodule F2 V, Q ≤ B' ∧ B' ≤ B ∧ submoduleCodim B' = c ∧
      C ≤ Probability.avgOn (grSlice ell Q B') f := by
  classical
  set d : ℕ := Module.finrank F2 V - c with hd
  have hcodim : Module.finrank F2 V - Module.finrank F2 B ≤ c := hc
  have hdB : d ≤ Module.finrank F2 B := by omega
  have helld : ell ≤ d := by omega
  have hSne : (grSlice d Q B).Nonempty :=
    (grSlice_nonempty_iff hQB).mpr ⟨by omega, hdB⟩
  have hR : ∀ B' ∈ grSlice d Q B,
      grSlice ell Q (B' : Submodule F2 V) ⊆ grSlice ell Q B := by
    intro B' hB'S L hL
    rw [mem_grSlice] at hB'S hL ⊢
    exact ⟨hL.1, le_trans hL.2 hB'S.2⟩
  have hRt : ∀ L ∈ grSlice ell Q B,
      grSlice d (L : Submodule F2 V) B ⊆ grSlice d Q B := by
    intro L hLT B' hB'
    rw [mem_grSlice] at hLT hB' ⊢
    exact ⟨le_trans hLT.1 hB'.1, hB'.2⟩
  have hmem : ∀ B' ∈ grSlice d Q B, ∀ L ∈ grSlice ell Q B,
      (L ∈ grSlice ell Q (B' : Submodule F2 V)
        ↔ B' ∈ grSlice d (L : Submodule F2 V) B) := by
    intro B' hB'S L hLT
    rw [mem_grSlice] at hB'S hLT
    rw [mem_grSlice, mem_grSlice]
    exact ⟨fun h => ⟨h.2, hB'S.2⟩, fun h => ⟨hLT.1, h.1⟩⟩
  have hda : ∀ B' ∈ grSlice d Q B, (grSlice ell Q (B' : Submodule F2 V)).card
      = gauss2 (d - Module.finrank F2 Q) (ell - Module.finrank F2 Q) := by
    intro B' hB'S
    rw [mem_grSlice] at hB'S
    rw [card_grSlice_eq_gauss2 hB'S.1 hQell, B'.2]
  have hdb : ∀ L ∈ grSlice ell Q B, (grSlice d (L : Submodule F2 V) B).card
      = gauss2 (Module.finrank F2 B - ell) (d - ell) := by
    intro L hLT
    rw [mem_grSlice] at hLT
    rw [card_grSlice_eq_gauss2 hLT.2 (by rw [L.2]; exact helld), L.2]
  have hda0 : 0 < gauss2 (d - Module.finrank F2 Q) (ell - Module.finrank F2 Q) :=
    gauss2_pos (by omega)
  have hdb0 : 0 < gauss2 (Module.finrank F2 B - ell) (d - ell) := gauss2_pos (by omega)
  have hkey := avgOn_avgOn_swap (grSlice d Q B) (grSlice ell Q B)
    (fun B' : GrVertex d V => grSlice ell Q (B' : Submodule F2 V))
    (fun L : GrVertex ell V => grSlice d (L : Submodule F2 V) B)
    hR hRt hmem hda hdb hda0 hdb0 hSne f
  obtain ⟨B', hB'S, hB'ge⟩ := exists_le_of_avgOn_le (C := C) hSne (by rw [hkey]; exact hC)
  rw [mem_grSlice] at hB'S
  refine ⟨(B' : Submodule F2 V), hB'S.1, hB'S.2, ?_, hB'ge⟩
  rw [submoduleCodim, B'.2, hd]
  omega

omit [DecidableEq V] [Module.Finite F2 V] in
/-- **`agrWith` is this paper's window average.**  Inside `Gr[Q, B]` every `L` is below `B`,
so DKKMS's `agreesWith` indicator is the pointwise agreement predicate of `Hypothesis11`. -/
theorem agrWith_eq_avgOn_indicator (F : Labelling ell V) (Q B : Submodule F2 V)
    (H : (B : Submodule F2 V) →ₗ[F2] F2) :
    UniqueGames.DKKMS.agrWith F Q ⟨B, H⟩
      = Probability.avgOn (grSlice ell Q B) fun L =>
          if ∀ (v : V) (hv : v ∈ (L : Submodule F2 V)) (hB : v ∈ B),
              F L ⟨v, hv⟩ = H ⟨v, hB⟩ then 1 else 0 := by
  classical
  unfold UniqueGames.DKKMS.agrWith Grassmann.zoom
  refine UniqueGames.DKKMS.avgOn_congr _ fun L hL => ?_
  have hLB : (L : Submodule F2 V) ≤ B := (mem_grSlice.mp hL).2
  have hiff : (F L = Grassmann.resLE hLB H)
      ↔ ∀ (v : V) (hv : v ∈ (L : Submodule F2 V)) (hB : v ∈ B),
          F L ⟨v, hv⟩ = H ⟨v, hB⟩ := by
    constructor
    · intro h v hv hB
      simpa using LinearMap.congr_fun h ⟨v, hv⟩
    · intro h
      ext x
      exact h (x : V) x.2 (hLB x.2)
  unfold UniqueGames.DKKMS.agreesWith
  rw [dite_eq_left hLB]
  by_cases hc : F L = Grassmann.resLE hLB H
  · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
  · rw [ite_eq_right hc, ite_eq_right fun h => hc (hiff.mpr h)]

open Boolean
open Classical in
/-- The `Hypothesis11` agreement indicator, written with a *global* functional.  Padding the
zoom-in and shrinking the zoom-out both change the window but not this function, so the proof
of `hypothesis11` works with the global form and restricts to the window only at the end. -/
def globalIndicator (ell : ℕ) (F : Labelling ell V) (G : V →ₗ[F2] F2)
    (L : GrVertex ell V) : ℝ :=
  if ∀ (v : V) (hv : v ∈ (L : Submodule F2 V)), F L ⟨v, hv⟩ = G v then 1 else 0

omit [DecidableEq V] [Module.Finite F2 V] in
/-- `agrWith` against a restricted global functional is the window average of
`globalIndicator`. -/
theorem agrWith_globalRes_eq_avgOn (F : Labelling ell V) (Q B : Submodule F2 V)
    (G : V →ₗ[F2] F2) :
    UniqueGames.DKKMS.agrWith F Q ⟨B, Grassmann.globalRes G B⟩
      = Probability.avgOn (grSlice ell Q B) (globalIndicator ell F G) := by
  classical
  rw [agrWith_eq_avgOn_indicator]
  refine UniqueGames.DKKMS.avgOn_congr _ fun L hL => ?_
  have hLB : (L : Submodule F2 V) ≤ B := (mem_grSlice.mp hL).2
  unfold globalIndicator
  exact if_congr ⟨fun h v hv => h v hv (hLB hv), fun h v hv _ => h v hv⟩ rfl rfl

omit [DecidableEq V] in
/-- **`agrWith` against a restricted global functional transports along a linear
equivalence.**  `UniqueGames.BKS.agrWith_assignmentCongr'` is this statement in `Type 0`; this
version allows `V` and `U` in different universes, as the descent from `Type u` requires. -/
theorem agrWith_globalRes_assignmentCongr' {U : Type*} [AddCommGroup U] [Module F2 U]
    [Fintype U] [DecidableEq U] [Module.Finite F2 U]
    (e : V ≃ₗ[F2] U) (F : Labelling ell V) (Q' W' : Submodule F2 U) (G : U →ₗ[F2] F2) :
    UniqueGames.DKKMS.agrWith (UniqueGames.KMS.assignmentCongr e F) Q' ⟨W', Grassmann.globalRes G W'⟩
      = UniqueGames.DKKMS.agrWith F (Submodule.map (e.symm : U →ₗ[F2] V) Q')
          ⟨Submodule.map (e.symm : U →ₗ[F2] V) W',
            Grassmann.globalRes (G.comp (e : V →ₗ[F2] U))
              (Submodule.map (e.symm : U →ₗ[F2] V) W')⟩ := by
  classical
  rw [agrWith_globalRes_eq_avgOn (V := U) (ell := ell) (UniqueGames.KMS.assignmentCongr e F) Q' W' G,
    agrWith_globalRes_eq_avgOn (V := V) (ell := ell) F
      (Submodule.map (e.symm : U →ₗ[F2] V) Q')
      (Submodule.map (e.symm : U →ₗ[F2] V) W') (G.comp (e : V →ₗ[F2] U))]
  -- Reindex the source window forward along `e`, so that `assignmentCongr_apply` applies
  -- with no round trip.
  have hmapQ : Submodule.map (e : V →ₗ[F2] U)
      (Submodule.map (e.symm : U →ₗ[F2] V) Q') = Q' := by
    rw [← Submodule.map_comp]; simp
  have hmapW : Submodule.map (e : V →ₗ[F2] U)
      (Submodule.map (e.symm : U →ₗ[F2] V) W') = W' := by
    rw [← Submodule.map_comp]; simp
  have hcongr := UniqueGames.KMS.NoZoomOut.avgOn_zoom_congr (ell := ell) e
    (Submodule.map (e.symm : U →ₗ[F2] V) Q')
    (Submodule.map (e.symm : U →ₗ[F2] V) W')
    (globalIndicator ell (UniqueGames.KMS.assignmentCongr e F) G)
  rw [hmapQ, hmapW] at hcongr
  rw [show grSlice ell Q' W' = Grassmann.zoom ell Q' W' from rfl,
    show grSlice ell (Submodule.map (e.symm : U →ₗ[F2] V) Q')
        (Submodule.map (e.symm : U →ₗ[F2] V) W')
      = Grassmann.zoom ell (Submodule.map (e.symm : U →ₗ[F2] V) Q')
          (Submodule.map (e.symm : U →ₗ[F2] V) W') from rfl, hcongr]
  refine UniqueGames.DKKMS.avgOn_congr _ fun L₀ _ => ?_
  -- the two indicators agree at corresponding vertices
  unfold globalIndicator
  refine if_congr ⟨fun h w hw => ?_, fun h v hv => ?_⟩ rfl rfl
  · have hv : e w ∈ Submodule.map (e : V →ₗ[F2] U) (L₀ : Submodule F2 V) := ⟨w, hw, rfl⟩
    have hh := h (e w) hv
    rw [UniqueGames.KMS.NoZoomOut.assignmentCongr_apply e F L₀] at hh
    simpa using hh
  · rw [UniqueGames.KMS.NoZoomOut.assignmentCongr_apply e F L₀]
    have hv' : v ∈ Submodule.map (e : V →ₗ[F2] U) (L₀ : Submodule F2 V) := hv
    obtain ⟨w, hw, rfl⟩ := hv'
    simpa using h w hw

end Hypothesis11

/-- **TR17-094 Hypothesis 1.1 is a theorem**, by `UniqueGames.DKKMS.mainHypothesis` — that is,
by Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006), composed with the Barak–Kothari–Steurer shortcode reduction.

The paper left it open, and this paper's Theorem 1.3 proves only the `δ > 1/2` case
(`theorem13_unconditional`); the full statement follows from the later work. -/
theorem hypothesis11 : Hypothesis11.{u} := by
  classical
  intro delta hdelta
  obtain ⟨rd, q, C, hCpos, ell₀, hmain⟩ := UniqueGames.DKKMS.mainHypothesis delta hdelta
  -- The paper asks for a *single* `r`; DKKMS produces a zoom-in dimension `q` and a
  -- zoom-out codimension `rd` separately, so take the larger and pad both up to it.
  refine ⟨C, max q rd, hCpos, max ell₀ (max q rd + 1), fun ell hell => ?_⟩
  have hell0 : ell₀ ≤ ell := le_trans (le_max_left _ _) hell
  have hRell : max q rd < ell := by
    have h := le_trans (le_max_right ell₀ (max q rd + 1)) hell
    omega
  obtain ⟨n₀, hn⟩ := hmain ell hell0
  refine ⟨n₀ + ell + 2 * max q rd + 2, fun m hm W _ _ _ _ hk F hcons => ?_⟩
  have hfin : Module.Finite F2 W := Module.Finite.of_finite
  have hqR : q ≤ max q rd := le_max_left _ _
  have hrR : rd ≤ max q rd := le_max_right _ _
  have hmbig : n₀ ≤ ell + m ∧ max q rd ≤ m := ⟨by omega, by omega⟩
  -- descend to the coordinate model
  have hcoord : Module.finrank F2 (Coord (ell + m)) = ell + m := finrank_coord _
  obtain ⟨e⟩ : Nonempty (W ≃ₗ[F2] Coord (ell + m)) :=
    ⟨LinearEquiv.ofFinrankEq W (Coord (ell + m)) (by rw [hk, hcoord])⟩
  have hagr : delta ≤ UniqueGames.DKKMS.agr (UniqueGames.KMS.assignmentCongr e F) := by
    rw [UniqueGames.KMS.NoZoomOut.agr_assignmentCongr e F]
    exact le_trans hcons (consistency_le_agr (by omega) (by omega) hk F)
  obtain ⟨Q0, W0, hQW0, hQ0, hW0, g0, hC0⟩ :=
    hn (ell + m) hmbig.1 (Coord (ell + m)) hcoord (UniqueGames.KMS.assignmentCongr e F) hagr
  -- extend the local label to a global functional, so `agrWith_globalRes_assignmentCongr'` applies
  obtain ⟨G0, hG0⟩ := g0.exists_extend
  rw [show g0 = Grassmann.globalRes G0 W0 from hG0.symm] at hC0
  rw [agrWith_globalRes_assignmentCongr' e F Q0 W0 G0] at hC0
  -- transported back
  set Q1 : Submodule F2 W := Submodule.map (e.symm : Coord (ell + m) →ₗ[F2] W) Q0 with hQ1
  set B1 : Submodule F2 W := Submodule.map (e.symm : Coord (ell + m) →ₗ[F2] W) W0 with hB1
  set G : W →ₗ[F2] F2 := G0.comp (e : W →ₗ[F2] Coord (ell + m)) with hG
  rw [agrWith_globalRes_eq_avgOn] at hC0
  have hQ1B1 : Q1 ≤ B1 := Submodule.map_mono hQW0
  have hQ1rank : Module.finrank F2 Q1 = q := by
    rw [hQ1, LinearEquiv.finrank_map_eq, hQ0]
  have hB1rank : Module.finrank F2 B1 = ell + m - rd := by
    rw [hB1, LinearEquiv.finrank_map_eq, hW0]
  -- pad the zoom-in up to `max q rd`, then shrink the zoom-out down to codimension `max q rd`
  obtain ⟨Q', hQQ', hQ'B1, hQ'rank, hQ'avg⟩ :=
    exists_zoomIn_pad (ell := ell) (r := max q rd) hQ1B1 (by rw [hQ1rank]; exact hqR)
      (le_of_lt hRell) (by rw [hB1rank]; omega) (globalIndicator ell F G) hC0
  obtain ⟨B', hQ'B', hB'B1, hB'codim, hB'avg⟩ :=
    exists_zoomOut_shrink (ell := ell) (c := max q rd) hQ'B1
      (by rw [submoduleCodim, hk, hB1rank]; omega) (by rw [hQ'rank]; omega)
      (by rw [hB1rank, hk]; omega) (by rw [hk]; omega)
      (globalIndicator ell F G) hQ'avg
  refine ⟨Q', B', Grassmann.globalRes G B', hQ'B', hQ'rank, hB'codim, ?_⟩
  rw [← agrWith_eq_avgOn_indicator, agrWith_globalRes_eq_avgOn]
  exact hB'avg

end Grassmann.NonExpanding
