import Gaussian.KindlerODonnell.MaxCut.Completeness
import Gaussian.KindlerODonnell.MaxCut.Soundness
import Gaussian.KindlerODonnell.Applications

/-!
# Kindler–O'Donnell Theorem 2.7: Max-Cut is UG-hard to `(½ + ½ cos ε, 1 - s(ε) + η)`-approximate

Kindler–O'Donnell, *Gaussian noise sensitivity and Fourier tails*, §2.3 cite
Khot–Kindler–Mossel–O'Donnell [KKMO07] and Mossel–O'Donnell–Oleszkiewicz [MOO10] for
Theorem 2.7. This file proves it as an unconditional gap transfer through the explicit KKMO
reduction `kkmoGraph`, in the same form as `UniqueGames.uniqueGames_max3Lin_gap` and
`Hardness.BhangaleKhot.IndependentSet.theorem_4_1_unconditional`: all constants are chosen before
the instance, and the two directions are statements about the one map `G ↦ kkmoGraph G ρ`.
Here `s(ε)` is `maxCutS ε`, the infimum of the rotation sensitivity at angle `ε` over
measurable volume-`½` sets.
Composing with the Unique Games Conjecture turns this into the hardness statement; that
composition needs a polynomial-time implementation of the map and is not formalized here.

* `kkmo_gap`: for `-1 < ρ < 0` and `ε > 0` there is `δ > 0` such that for every instance `G`:
  a labeling of value `≥ 1 - η` yields a cut of weight `≥ (1 - 2η)(1 - ρ)/2`, and if every
  labeling has value `≤ δ` then every cut has weight `≤ arccos(ρ)/π + ε`.
* `theorem_2_7_neg_cos`: at `ρ = -cos ε`, completeness `½ + ½ cos ε - η` and soundness
  `1 - s(ε) + η` (`arccos(-cos ε)/π = 1 - ε/π ≤ 1 - s(ε)` by `maxCutS_le`).
* `theorem_2_7`: the paper's statement with exact completeness `½ + ½ cos ε` (the correlation is
  moved to `-cos ε'` for some `ε' < ε` depending on `η`).
* `theorem_2_7_pi_div_four`: the `.8787` instance (`ε = π/4`), via `ratio_pi_div_four`.
* `alphaGW`, `kkmo_alphaGW`: the Goemans–Williamson constant
  `α_GW = inf_{θ ∈ (0, π]} (θ/π)/((1 - cos θ)/2)` and the `α_GW + ε` gap.
* `shiftUG`, `shiftUG_val`, `exists_shiftUG_val_le`: a UG instance all of whose labelings have
  value `1/(n+1)`, so the soundness hypotheses are satisfiable; `oneEdgeUG` satisfies the
  completeness hypothesis.
-/

noncomputable section

open scoped BigOperators

namespace Gaussian.KindlerODonnell.MaxCut

open Hardness.BhangaleKhot Hardness.BhangaleKhot.IndependentSet UniqueGames.DKKMS

/-! ## The KKMO gap transfer -/

/-- **The KKMO gap transfer.**  For `-1 < ρ < 0` and `ε > 0` there is `δ > 0` such that for
every weighted Unique Games instance `G`:
1. (completeness) a labeling of value `≥ 1 - η` gives a cut of weight `≥ (1 - 2η)(1 - ρ)/2`;
2. (soundness) if every labeling has value `≤ δ`, every cut has weight `≤ arccos(ρ)/π + ε`. -/
theorem kkmo_gap {ρ : ℝ} (hρ1 : -1 < ρ) (hρ0 : ρ < 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (A B Ed : Type*) [Fintype A] (L : ℕ) (G : UGInstance A B Ed L),
      (∀ (η : ℝ) (c : G.Labeling), 1 - η ≤ G.val c →
        ∃ S : Finset (A × (Fin L → Bool)),
          (1 - 2 * η) * ((1 - ρ) / 2) ≤ cutWeight (kkmoGraph G ρ (rho_mem_Icc hρ1 hρ0)) S) ∧
      ((∀ c : G.Labeling, G.val c ≤ δ) →
        ∀ S : Finset (A × (Fin L → Bool)),
          cutWeight (kkmoGraph G ρ (rho_mem_Icc hρ1 hρ0)) S ≤ Real.arccos ρ / Real.pi + ε) := by
  obtain ⟨δ, hδ, hsound⟩ := kkmo_soundness hρ1 hρ0 hε
  exact ⟨δ, hδ, fun A B Ed _ L G =>
    ⟨fun η c hc => ⟨dictatorSet G c, kkmo_completeness G _ c hc⟩, hsound A B Ed L G⟩⟩

/-! ## Theorem 2.7 -/

theorem neg_cos_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < Real.pi / 2) :
    -1 < -Real.cos ε ∧ -Real.cos ε < 0 := by
  have hc0 : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, hε1⟩
  have hc1 : Real.cos ε < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hε1.le hε0
    rwa [Real.cos_zero] at this
  constructor <;> linarith

/-- `ρ = -cos ε` lies in `[-1, 1]`. -/
theorem neg_cos_mem_Icc {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < Real.pi / 2) :
    -1 ≤ -Real.cos ε ∧ -Real.cos ε ≤ 1 :=
  rho_mem_Icc (neg_cos_bounds hε0 hε1).1 (neg_cos_bounds hε0 hε1).2

/-- `arccos(-cos ε)/π = 1 - ε/π` on `[0, π]`. -/
theorem arccos_neg_cos_div_pi {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ Real.pi) :
    Real.arccos (-Real.cos ε) / Real.pi = 1 - ε / Real.pi := by
  rw [Real.arccos_neg, Real.arccos_cos hε0 hε1]
  field_simp

/-- **Theorem 2.7 at the fixed correlation `ρ = -cos ε`.**  For `ε ∈ (0, π/2)` and `η > 0`
there are `ζ > 0` and `δ > 0` such that for every weighted Unique Games instance `G`:
1. if some labeling has value `≥ 1 - ζ`, some cut has weight `≥ ½ + ½ cos ε - η`;
2. if every labeling has value `≤ δ`, every cut has weight `≤ 1 - s(ε) + η`.
`theorem_2_7` removes the `- η` from the completeness bound by moving `ρ` slightly. -/
theorem theorem_2_7_neg_cos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < Real.pi / 2) {η : ℝ} (hη : 0 < η) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (A B Ed : Type*) [Fintype A] (L : ℕ) (G : UGInstance A B Ed L),
        ((∃ c : G.Labeling, 1 - ζ ≤ G.val c) →
          ∃ S : Finset (A × (Fin L → Bool)),
            1 / 2 + 1 / 2 * Real.cos ε - η
              ≤ cutWeight (kkmoGraph G (-Real.cos ε) (neg_cos_mem_Icc hε0 hε1)) S) ∧
        ((∀ c : G.Labeling, G.val c ≤ δ) →
          ∀ S : Finset (A × (Fin L → Bool)),
            cutWeight (kkmoGraph G (-Real.cos ε) (neg_cos_mem_Icc hε0 hε1)) S
              ≤ 1 - maxCutS ε + η) := by
  obtain ⟨hρ1, hρ0⟩ := neg_cos_bounds hε0 hε1
  obtain ⟨δ, hδ, hgap⟩ := kkmo_gap hρ1 hρ0 hη
  have hpi := Real.pi_pos
  have hs : maxCutS ε ≤ ε / Real.pi := maxCutS_le ε hε0.le (by linarith)
  have hθ := arccos_neg_cos_div_pi hε0.le (by linarith : ε ≤ Real.pi)
  have hc1 : Real.cos ε ≤ 1 := Real.cos_le_one ε
  refine ⟨η / 2, half_pos hη, δ, hδ, fun A B Ed _ L G => ⟨?_, ?_⟩⟩
  · rintro ⟨c, hc⟩
    obtain ⟨S, hS⟩ := (hgap A B Ed L G).1 (η / 2) c hc
    refine ⟨S, le_trans ?_ hS⟩
    nlinarith
  · intro hval S
    have h := (hgap A B Ed L G).2 hval S
    rw [hθ] at h
    linarith

/-- **Kindler–O'Donnell Theorem 2.7** (KKMO, MOO), as printed: completeness exactly
`½ + ½ cos ε`, soundness `1 - s(ε) + η`.  For `ε ∈ (0, π/2)` and `η > 0` there are a correlation
`ρ ∈ (-1, 0)` and `ζ, δ > 0` such that for every weighted Unique Games instance `G`:
1. if some labeling has value `≥ 1 - ζ`, the KKMO graph `kkmoGraph G ρ` has a cut of weight
   `≥ ½ + ½ cos ε`;
2. if every labeling has value `≤ δ`, every cut of `kkmoGraph G ρ` has weight `≤ 1 - s(ε) + η`.

Proof: run the reduction at `ρ = -cos ε'` with `ε' = ε - min(πη/2, ε/2) < ε`; the completeness
`½ + ½ cos ε'` exceeds `½ + ½ cos ε` by a margin that absorbs the UG slack `ζ`, and the soundness
`1 - ε'/π + η/2 ≤ 1 - ε/π + η ≤ 1 - s(ε) + η` (`maxCutS_le`). -/
theorem theorem_2_7 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < Real.pi / 2) {η : ℝ} (hη : 0 < η) :
    ∃ (ρ : ℝ) (hρ1 : -1 < ρ) (hρ0 : ρ < 0), ∃ ζ : ℝ, 0 < ζ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (A B Ed : Type*) [Fintype A] (L : ℕ) (G : UGInstance A B Ed L),
        ((∃ c : G.Labeling, 1 - ζ ≤ G.val c) →
          ∃ S : Finset (A × (Fin L → Bool)),
            1 / 2 + 1 / 2 * Real.cos ε ≤ cutWeight (kkmoGraph G ρ (rho_mem_Icc hρ1 hρ0)) S) ∧
        ((∀ c : G.Labeling, G.val c ≤ δ) →
          ∀ S : Finset (A × (Fin L → Bool)),
            cutWeight (kkmoGraph G ρ (rho_mem_Icc hρ1 hρ0)) S ≤ 1 - maxCutS ε + η) := by
  have hpi := Real.pi_pos
  set t := min (Real.pi * η / 2) (ε / 2)
  have ht0 : 0 < t := lt_min (by positivity) (by linarith)
  have ht1 : t ≤ Real.pi * η / 2 := min_le_left _ _
  have ht2 : t ≤ ε / 2 := min_le_right _ _
  set ε' := ε - t
  have hε'0 : 0 < ε' := by simp only [ε']; linarith
  have hε'1 : ε' < Real.pi / 2 := by simp only [ε']; linarith
  have hcos : Real.cos ε < Real.cos ε' :=
    Real.cos_lt_cos_of_nonneg_of_le_pi_div_two hε'0.le hε1.le (by simp only [ε']; linarith)
  obtain ⟨hρ1, hρ0⟩ := neg_cos_bounds hε'0 hε'1
  obtain ⟨δ, hδ, hgap⟩ := kkmo_gap hρ1 hρ0 (half_pos hη)
  have hs : maxCutS ε ≤ ε / Real.pi := maxCutS_le ε hε0.le (by linarith)
  have hθ := arccos_neg_cos_div_pi hε'0.le (by linarith : ε' ≤ Real.pi)
  have hc1 : Real.cos ε' ≤ 1 := Real.cos_le_one ε'
  set γ := (Real.cos ε' - Real.cos ε) / 4
  have hγ : 0 < γ := by simp only [γ]; linarith
  refine ⟨-Real.cos ε', hρ1, hρ0, γ, hγ, δ, hδ, fun A B Ed _ L G => ⟨?_, ?_⟩⟩
  · rintro ⟨c, hc⟩
    obtain ⟨S, hS⟩ := (hgap A B Ed L G).1 γ c hc
    refine ⟨S, le_trans ?_ hS⟩
    have : γ * (1 + Real.cos ε') ≤ 2 * γ := by nlinarith
    simp only [γ] at this ⊢
    nlinarith
  · intro hval S
    have h := (hgap A B Ed L G).2 hval S
    rw [hθ] at h
    have : ε / Real.pi - ε' / Real.pi ≤ η / 2 := by
      rw [← sub_div, div_le_iff₀ hpi]
      simp only [ε']
      linarith
    linarith

/-! ## The `.8787` instance -/

/-- **The `.8787` hardness** (Kindler–O'Donnell §2.3, `ε = π/4`): with completeness
`c* = ½ + ½ cos(π/4)` and soundness `s* = 1 - s(π/4) = (3/(2+√2)) c*`, where
`.8786 < 3/(2+√2) < .8787` (`three_div_two_add_sqrt_two_mem`), for every `η > 0` there are
`ρ ∈ (-1, 0)` and `ζ, δ > 0` such that for every UG instance `G`: value `≥ 1 - ζ` gives a cut
`≥ c*`, and value `≤ δ` forces every cut `≤ (3/(2+√2)) c* + η`. -/
theorem theorem_2_7_pi_div_four {η : ℝ} (hη : 0 < η) :
    ∃ (ρ : ℝ) (hρ1 : -1 < ρ) (hρ0 : ρ < 0), ∃ ζ : ℝ, 0 < ζ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (A B Ed : Type*) [Fintype A] (L : ℕ) (G : UGInstance A B Ed L),
        ((∃ c : G.Labeling, 1 - ζ ≤ G.val c) →
          ∃ S : Finset (A × (Fin L → Bool)),
            1 / 2 + 1 / 2 * Real.cos (Real.pi / 4)
              ≤ cutWeight (kkmoGraph G ρ (rho_mem_Icc hρ1 hρ0)) S) ∧
        ((∀ c : G.Labeling, G.val c ≤ δ) →
          ∀ S : Finset (A × (Fin L → Bool)),
            cutWeight (kkmoGraph G ρ (rho_mem_Icc hρ1 hρ0)) S
              ≤ 3 / (2 + Real.sqrt 2) * (1 / 2 + 1 / 2 * Real.cos (Real.pi / 4)) + η) := by
  have hpi := Real.pi_pos
  obtain ⟨ρ, hρ1, hρ0, ζ, hζ, δ, hδ, h⟩ :=
    theorem_2_7 (ε := Real.pi / 4) (by positivity) (by linarith) hη
  have hcpos : 0 < 1 / 2 + 1 / 2 * Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]; positivity
  have hr := ratio_pi_div_four
  rw [div_eq_iff hcpos.ne'] at hr
  refine ⟨ρ, hρ1, hρ0, ζ, hζ, δ, hδ, fun A B Ed _ L G => ⟨(h A B Ed L G).1, fun hval S => ?_⟩⟩
  have := (h A B Ed L G).2 hval S
  rw [hr] at this
  exact this

/-! ## The Goemans–Williamson constant -/

/-- The KKMO ratio `(θ/π) / ((1 - cos θ)/2)` at angle `θ`. -/
def gwRatio (θ : ℝ) : ℝ := (θ / Real.pi) / ((1 - Real.cos θ) / 2)

/-- The Goemans–Williamson constant `α_GW = inf_{θ ∈ (0, π]} (θ/π) / ((1 - cos θ)/2)`. -/
def alphaGW : ℝ := sInf (gwRatio '' Set.Ioc 0 Real.pi)

theorem gwRatio_nonneg {θ : ℝ} (hθ : 0 ≤ θ) : 0 ≤ gwRatio θ :=
  div_nonneg (div_nonneg hθ Real.pi_pos.le) (by linarith [Real.cos_le_one θ])

theorem bddBelow_gwRatio : BddBelow (gwRatio '' Set.Ioc 0 Real.pi) :=
  ⟨0, by rintro _ ⟨θ, hθ, rfl⟩; exact gwRatio_nonneg hθ.1.le⟩

theorem cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]

/-- `(2/3) / (3/4) = 8/9` at `θ = 2π/3`. -/
theorem gwRatio_two_pi_div_three : gwRatio (2 * Real.pi / 3) = 8 / 9 := by
  unfold gwRatio
  rw [cos_two_pi_div_three]
  have hpi := Real.pi_pos.ne'
  field_simp
  ring

theorem alphaGW_le : alphaGW ≤ 8 / 9 := by
  rw [← gwRatio_two_pi_div_three]
  refine csInf_le bddBelow_gwRatio ⟨_, ⟨by positivity, ?_⟩, rfl⟩
  linarith [Real.pi_pos]

/-- On `(0, π/2]` the ratio is at least `1` (`1 - cos θ ≤ 2θ/π`). -/
theorem one_le_gwRatio {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ Real.pi / 2) : 1 ≤ gwRatio θ := by
  have hpi := Real.pi_pos
  have hb := Real.one_sub_mul_le_cos hθ0.le hθ1
  have hc1 : Real.cos θ < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hθ1 hθ0
    rwa [Real.cos_zero] at this
  unfold gwRatio
  rw [le_div_iff₀ (by linarith)]
  have : 2 / Real.pi * θ = 2 * (θ / Real.pi) := by ring
  linarith

/-- **The `α_GW + ε` gap.** For every `ε > 0` there are a correlation `ρ ∈ (-1, 0)`, a
completeness `c > 0` and a soundness `s ≤ (α_GW + ε) c` such that for every `η > 0` there are
`ζ, δ > 0` with: for every UG instance `G`, value `≥ 1 - ζ` gives a cut of `kkmoGraph G ρ` of
weight `≥ c - η`, and value `≤ δ` forces every cut of `kkmoGraph G ρ` to have weight `≤ s + η`. -/
theorem kkmo_alphaGW {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : ℝ) (hρ1 : -1 < ρ) (hρ0 : ρ < 0) (c s : ℝ), 0 < c ∧ s ≤ (alphaGW + ε) * c ∧
      ∀ η : ℝ, 0 < η → ∃ ζ : ℝ, 0 < ζ ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ (A B Ed : Type*) [Fintype A] (L : ℕ) (G : UGInstance A B Ed L),
          ((∃ lab : G.Labeling, 1 - ζ ≤ G.val lab) →
            ∃ S : Finset (A × (Fin L → Bool)),
              c - η ≤ cutWeight (kkmoGraph G ρ (rho_mem_Icc hρ1 hρ0)) S) ∧
          ((∀ lab : G.Labeling, G.val lab ≤ δ) →
            ∀ S : Finset (A × (Fin L → Bool)),
              cutWeight (kkmoGraph G ρ (rho_mem_Icc hρ1 hρ0)) S ≤ s + η) := by
  have hpi := Real.pi_pos
  set ε' := min ε (1 / 18)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hne : (gwRatio '' Set.Ioc 0 Real.pi).Nonempty :=
    ⟨_, ⟨Real.pi, ⟨hpi, le_rfl⟩, rfl⟩⟩
  obtain ⟨_, ⟨θ, ⟨hθ0, hθπ⟩, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right alphaGW hε')
  have hratio : gwRatio θ < 1 := by
    have := alphaGW_le
    have : ε' ≤ 1 / 18 := min_le_right _ _
    unfold alphaGW at *
    linarith
  -- the near-minimiser lies in `(π/2, π)`
  have hθ1 : Real.pi / 2 < θ := by
    by_contra h
    push_neg at h
    linarith [one_le_gwRatio hθ0 h]
  have hθ2 : θ < Real.pi := by
    rcases eq_or_lt_of_le hθπ with h | h
    · exfalso
      rw [h] at hratio
      unfold gwRatio at hratio
      rw [Real.cos_pi, div_self hpi.ne'] at hratio
      norm_num at hratio
    · exact h
  have hρ0 : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hθ1 (by linarith)
  have hρ1 : -1 < Real.cos θ := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) le_rfl hθ2
    rwa [Real.cos_pi] at this
  have hc : 0 < (1 - Real.cos θ) / 2 := by linarith
  refine ⟨Real.cos θ, hρ1, hρ0, (1 - Real.cos θ) / 2, θ / Real.pi, hc, ?_, ?_⟩
  · have h1 : θ / Real.pi = gwRatio θ * ((1 - Real.cos θ) / 2) := by
      have hne' : (1 - Real.cos θ) ≠ 0 := by linarith
      unfold gwRatio; field_simp
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ hc.le
    have : ε' ≤ ε := min_le_left _ _
    linarith
  · intro η hη
    obtain ⟨δ, hδ, hgap⟩ := kkmo_gap hρ1 hρ0 hη
    refine ⟨η / 2, half_pos hη, δ, hδ, fun A B Ed _ L G => ⟨?_, ?_⟩⟩
    · rintro ⟨lab, hlab⟩
      obtain ⟨S, hS⟩ := (hgap A B Ed L G).1 (η / 2) lab hlab
      refine ⟨S, le_trans ?_ hS⟩
      have : 1 - Real.cos θ ≤ 2 := by linarith
      nlinarith
    · intro hval S
      have h := (hgap A B Ed L G).2 hval S
      rwa [Real.arccos_cos (by linarith) hθπ] at h

/-! ## Sanity checks: both hypotheses are satisfiable -/

/-- The one-edge Unique Game with one label; its labeling has value `1`. -/
def oneEdgeUG : UGInstance Unit Unit Unit 1 where
  game :=
    { edges := Finset.univ
      weight := fun _ => 1
      left := fun _ => ()
      right := fun _ => ()
      accepts := fun _ σ σ' => σ' = σ
      weight_nonneg := fun _ _ => zero_le_one
      weight_total := by simp }
  perm := fun _ => 1
  accepts_iff := fun _ _ _ => by simp

/-- The labeling of `oneEdgeUG`. -/
def oneEdgeLabeling : oneEdgeUG.Labeling := ⟨fun _ => 0, fun _ => 0⟩

theorem oneEdgeUG_val : oneEdgeUG.val oneEdgeLabeling = 1 := by
  classical
  show WeightedGame.value _ _ = 1
  unfold WeightedGame.value wexp WeightedGame.Satisfies
  simp [oneEdgeUG, oneEdgeLabeling]

/-- **Completeness is not vacuous**: on `oneEdgeUG` the dictator cut has weight
`≥ (1 - ρ)/2 > 0`. -/
theorem oneEdgeUG_cut {ρ : ℝ} (hρ1 : -1 < ρ) (hρ0 : ρ < 0) :
    (1 - ρ) / 2 ≤ cutWeight (kkmoGraph oneEdgeUG ρ (rho_mem_Icc hρ1 hρ0))
      (dictatorSet oneEdgeUG oneEdgeLabeling) := by
  have h := kkmo_completeness oneEdgeUG (rho_mem_Icc hρ1 hρ0) oneEdgeLabeling (η := 0)
    (by rw [oneEdgeUG_val]; norm_num)
  norm_num at h
  linarith

/-- The cyclic Unique Game on labels `Fin (n+1)`: one left and one right vertex, `n + 1` parallel
edges of weight `1/(n+1)`, the edge `k` carrying the shift `σ ↦ σ + k`. This is the instance
`Hardness.BhangaleKhot.cyclicUG (n+1)`, defined again here so that this file does not import
`Hardness.BhangaleKhot.Main`. -/
def shiftUG (n : ℕ) : UGInstance Unit Unit (Fin (n + 1)) (n + 1) where
  game :=
    { edges := Finset.univ
      weight := fun _ => 1 / (n + 1 : ℝ)
      left := fun _ => ()
      right := fun _ => ()
      accepts := fun k σ σ' => σ' + k = σ
      weight_nonneg := fun _ _ => by positivity
      weight_total := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp }
  perm := fun k => Equiv.addRight k
  accepts_iff := fun _ _ _ => by simp

/-- **Soundness is not vacuous**: every labeling of `shiftUG n` has value `1/(n+1)`, so for
every `δ > 0` some instance has all labelings of value `≤ δ`. -/
theorem shiftUG_val (n : ℕ) (c : (shiftUG n).Labeling) :
    (shiftUG n).val c = 1 / (n + 1 : ℝ) := by
  classical
  show WeightedGame.value _ _ = _
  unfold WeightedGame.value wexp WeightedGame.Satisfies
  have h : ∀ k : Fin (n + 1), ((shiftUG n).game.accepts k (c.labelA ()) (c.labelB ()))
      ↔ k = c.labelA () - c.labelB () := fun k => by
    show c.labelB () + k = c.labelA () ↔ _
    constructor
    · intro h; rw [← h]; abel
    · intro h; rw [h]; abel
  simp only [h]
  simp [shiftUG]

theorem exists_shiftUG_val_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, ∀ c : (shiftUG n).Labeling, (shiftUG n).val c ≤ δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  refine ⟨n, fun c => ?_⟩
  rw [shiftUG_val]
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hδ] at hn
  nlinarith

end Gaussian.KindlerODonnell.MaxCut
