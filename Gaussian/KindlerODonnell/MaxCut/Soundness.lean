import Gaussian.KindlerODonnell.MaxCut.Graph
import Invariance.Mossel.GaussianThreshold.Sheppard

/-!
# KKMO soundness

The soundness half of the Khot–Kindler–Mossel–O'Donnell (KKMO) reduction from Unique Games to
Max-Cut, as used in Kindler–O'Donnell Theorem 2.7: for `-1 < ρ < 0` and `ε > 0` there is `δ > 0`
such that for every weighted Unique Games instance `G` with `val(G) ≤ δ`, every cut of the KKMO
graph has weight `≤ arccos(ρ)/π + ε` (`kkmo_soundness`).

The proof is that of [KKMO07] Theorem 1 in the weighted setting, organised like the
Austrin–Khot–Safra soundness proof in `Hardness.BhangaleKhot.AKS.Soundness`. Fix `S` and write
`F_u = centreFn G S u`, so `centreFn G Sᶜ u = 1 - F_u` on centres.

* `edgeWeightWithin_kkmo_eq`: `w(S, S) = E_u[Stab_ρ(F_u)]`; with `cut(S) = 1 - w(S,S) - w(Sᶜ,Sᶜ)`
  this gives `cut(S) = E_u[1 - Stab_ρ(F_u) - Stab_ρ(1 - F_u)]` (`cutWeight_kkmo_eq`).
* At a centre where both `F_u` and `1 - F_u` have small low-degree influences, majority is
  stablest (`kkmo_mist`) gives `Stab_ρ(F_u) ≥ Λ(μ_u) - ε/4` and `Stab_ρ(1-F_u) ≥ Λ(1-μ_u) - ε/4`
  with `Λ = Λ_{-ρ}`. Convexity of `Λ` (`aksLambda_convexOn`) gives
  `Λ(μ) + Λ(1-μ) ≥ 2Λ(1/2)`, and Sheppard's formula gives `1 - 2Λ(1/2) = arccos(ρ)/π`
  (`one_sub_two_aksLambda_half`). Every other centre contributes at most its mass.
* The influential centres for `S` and for `Sᶜ` are bounded separately (`badMass_le`): the
  candidate lists of `Hardness.BhangaleKhot.AKS.Soundness` at `p = 1/2` and the list decoding
  `Hardness.BhangaleKhot.Decoding.exists_labeling_of_lists` show that each has mass `≤ ε/4` once
  `val(G) ≤ δ`.
-/

noncomputable section

open scoped BigOperators

namespace Gaussian.KindlerODonnell.MaxCut

open Hardness.BhangaleKhot Hardness.BhangaleKhot.IndependentSet UniqueGames.DKKMS Classical

/-- `Stab_ρ(F) = E_{(x,y)}[F(x) F(y)]` for the `ρ`-correlated uniform pair. -/
def rhoStab {L : ℕ} (ρ : ℝ) (F : (Fin L → Bool) → ℝ) : ℝ :=
  ∑ z : Fin L → Bool × Bool, rhoZWeight ρ z * (F (fun i => (z i).1) * F (fun i => (z i).2))

theorem rhoStab_nonneg {L : ℕ} {ρ : ℝ} (h : -1 ≤ ρ ∧ ρ ≤ 1) {F : (Fin L → Bool) → ℝ}
    (hF : ∀ x, 0 ≤ F x) : 0 ≤ rhoStab ρ F :=
  Finset.sum_nonneg fun z _ => mul_nonneg (rhoZWeight_nonneg h z) (mul_nonneg (hF _) (hF _))

/-! ## Sheppard at `μ = 1/2` and the balanced bound -/

/-- **`1 - 2Λ_{-ρ}(1/2) = arccos(ρ)/π`** (Sheppard's formula). -/
theorem one_sub_two_aksLambda_half {ρ : ℝ} (hρ : -1 < ρ ∧ ρ < 1) :
    1 - 2 * aksLambda (-ρ) (1 / 2) = Real.arccos ρ / Real.pi := by
  have h := Invariance.Mossel.FiniteProbabilityMass.stabThrMin₂_half_half_eq_quarter_sub_arcsin
    (ρ := -ρ) ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
  show 1 - 2 * Invariance.Mossel.stabThrMin₂ (-ρ) (1 / 2) (1 / 2) = _
  rw [h, Real.arcsin_neg, Real.arccos_eq_pi_div_two_sub_arcsin]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- **Balanced is the worst case** (`r ∈ [0,1]`): `Λ_r(μ) + Λ_r(1-μ) ≥ 2Λ_r(1/2)`. -/
theorem two_aksLambda_half_le {r μ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    2 * aksLambda r (1 / 2) ≤ aksLambda r μ + aksLambda r (1 - μ) := by
  have h := (aksLambda_convexOn hr0 hr1).2 (show μ ∈ Set.Icc (0 : ℝ) 1 from ⟨hμ0, hμ1⟩)
    (show 1 - μ ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at h
  have e : 1 / 2 * μ + 1 / 2 * (1 - μ) = 1 / 2 := by ring
  rw [e] at h
  linarith

/-! ## The cut as an average over centres -/

section Plumbing

variable {A B Ed : Type*} [Fintype A] {L : ℕ} (G : UGInstance A B Ed L)
variable (S : Finset (A × (Fin L → Bool)))

/-- **`w(S, S) = E_u[Stab_ρ(F_u)]`.** -/
theorem edgeWeightWithin_kkmo_eq {ρ : ℝ} (h : -1 ≤ ρ ∧ ρ ≤ 1) :
    (kkmoGraph G ρ h).edgeWeightWithin S
      = ∑ u ∈ centres G, rightMass G.game u * rhoStab ρ (centreFn G S u) := by
  unfold WGraph.edgeWeightWithin
  rw [sum_sum_kkmoEdgeWeight G h S S]
  have hexp : ∀ u, rightMass G.game u * rhoStab ρ (centreFn G S u)
      = ∑ t ∈ aksTriples G, rightMass G.game u * (centreWeight G u t.1 * centreWeight G u t.2.1) *
          rhoZWeight ρ t.2.2 * (edgeInd G S t.1 (fun i => (t.2.2 i).1) *
            edgeInd G S t.2.1 (fun i => (t.2.2 i).2)) := by
    intro u
    unfold aksTriples rhoStab
    simp only [Finset.sum_product]
    calc rightMass G.game u * ∑ z : Fin L → Bool × Bool, rhoZWeight ρ z *
          (centreFn G S u (fun i => (z i).1) * centreFn G S u (fun i => (z i).2))
        = ∑ z : Fin L → Bool × Bool, ∑ e₁ ∈ G.game.edges, ∑ e₂ ∈ G.game.edges,
            rightMass G.game u * (centreWeight G u e₁ * centreWeight G u e₂) * rhoZWeight ρ z *
              (edgeInd G S e₁ (fun i => (z i).1) * edgeInd G S e₂ (fun i => (z i).2)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          unfold centreFn
          rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e₂ _ => ?_
          ring
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e₁ _ => ?_
          exact Finset.sum_comm
  rw [Finset.sum_congr rfl fun u _ => hexp u, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, sum_mass_centreWeight_mul G (Finset.mem_product.1 ht).1]

/-- On a centre, `F_u` for `Sᶜ` is `1 - F_u` for `S`. -/
theorem centreFn_compl {u : B} (hu : u ∈ centres G) (x : Fin L → Bool) :
    centreFn G Sᶜ u x = 1 - centreFn G S u x := by
  unfold centreFn
  have he : ∀ e, edgeInd G Sᶜ e x = 1 - edgeInd G S e x := fun e => by
    unfold edgeInd
    by_cases h : pull G e x ∈ S
    · simp [h]
    · simp [h]
  simp only [he, mul_sub, mul_one, Finset.sum_sub_distrib, sum_centreWeight G hu]

theorem centreMean_compl {u : B} (hu : u ∈ centres G) :
    centreMean G Sᶜ (1 / 2) u = 1 - centreMean G S (1 / 2) u := by
  unfold centreMean
  simp only [centreFn_compl G S hu, mul_sub, mul_one, Finset.sum_sub_distrib, sum_muP]

/-- **`cut(S) = E_u[1 - Stab_ρ(F_u) - Stab_ρ(F'_u)]`**, `F'_u` the centre function of `Sᶜ`. -/
theorem cutWeight_kkmo_eq {ρ : ℝ} (h : -1 ≤ ρ ∧ ρ ≤ 1) :
    cutWeight (kkmoGraph G ρ h) S
      = ∑ u ∈ centres G, rightMass G.game u *
          (1 - rhoStab ρ (centreFn G S u) - rhoStab ρ (centreFn G Sᶜ u)) := by
  have h1 := cutWeight_add_edgeWeightWithin (kkmoGraph G ρ h) S
  rw [edgeWeightWithin_kkmo_eq G S h, edgeWeightWithin_kkmo_eq G Sᶜ h] at h1
  have h2 := sum_centres_mass G
  have e : ∑ u ∈ centres G, rightMass G.game u *
        (1 - rhoStab ρ (centreFn G S u) - rhoStab ρ (centreFn G Sᶜ u))
      = ∑ u ∈ centres G, rightMass G.game u
        - ∑ u ∈ centres G, rightMass G.game u * rhoStab ρ (centreFn G S u)
        - ∑ u ∈ centres G, rightMass G.game u * rhoStab ρ (centreFn G Sᶜ u) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [e, h2]
  linarith

end Plumbing

/-! ## Decoding the influential centres -/

section Decode

variable {A B Ed : Type*} [Fintype A] {L : ℕ} (G : UGInstance A B Ed L)
variable (S : Finset (A × (Fin L → Bool)))

/-- **The influential centres are light when every labeling is bad**: if every labeling has value
`≤ τ η / (K_A K_B)`, where `K_A = max 1 ⌊d/(τ/2)⌋` and `K_B = max 1 ⌊d/τ⌋`, then the centres at
which the centre function of `S` has some degree-`≤ d` influence `> τ` have total mass `≤ η/2`. -/
theorem badMass_le (d : ℕ) {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (hval : ∀ c : G.Labeling, G.val c ≤
      τ * η / (((max 1 ⌊(d : ℝ) / (τ / 2)⌋₊ : ℕ) : ℝ) * ((max 1 ⌊(d : ℝ) / τ⌋₊ : ℕ) : ℝ))) :
    ∑ u ∈ badCentres G S (1 / 2) d τ, rightMass G.game u ≤ η / 2 := by
  set KA : ℕ := max 1 ⌊(d : ℝ) / (τ / 2)⌋₊
  set KB : ℕ := max 1 ⌊(d : ℝ) / τ⌋₊
  have hKA : (0 : ℝ) < KA := by exact_mod_cast lt_of_lt_of_le one_pos (le_max_left _ _)
  have hKB : (0 : ℝ) < KB := by exact_mod_cast lt_of_lt_of_le one_pos (le_max_left _ _)
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 / 2 := le_rfl
  by_contra hlt
  push_neg at hlt
  have hlg := listGoodMass_ge G S hp0 hp1 d hτ.le
  have hpos : 0 < Decoding.listGoodMass G (leftList S (1 / 2) d τ)
      (rightList G S (1 / 2) d τ) := by
    nlinarith
  obtain ⟨c, hc⟩ := Decoding.exists_labeling_of_lists G (leftList S (1 / 2) d τ)
    (rightList G S (1 / 2) d τ) (card_leftList_le S hp0 hp1 d hτ)
    (card_rightList_le G S hp0 hp1 d hτ) hpos
  have hv := hval c
  change Decoding.listGoodMass G (leftList S (1 / 2) d τ) (rightList G S (1 / 2) d τ)
    / ((KA : ℝ) * KB) ≤ G.val c at hc
  have hK : (0 : ℝ) < (KA : ℝ) * KB := mul_pos hKA hKB
  have h1 : τ * η < Decoding.listGoodMass G (leftList S (1 / 2) d τ)
      (rightList G S (1 / 2) d τ) := by
    nlinarith
  have h2 : τ * η / ((KA : ℝ) * KB)
      < Decoding.listGoodMass G (leftList S (1 / 2) d τ) (rightList G S (1 / 2) d τ)
          / ((KA : ℝ) * KB) :=
    div_lt_div_of_pos_right h1 hK
  linarith

end Decode

/-! ## Soundness -/

theorem rho_mem_Icc {ρ : ℝ} (hρ1 : -1 < ρ) (hρ0 : ρ < 0) : -1 ≤ ρ ∧ ρ ≤ 1 :=
  ⟨hρ1.le, by linarith⟩

/-- **Per-centre bound.** Let `F` be `[0,1]`-valued and let `F'` have mean `1 - E F`. If
`Stab_ρ(F) ≥ Λ_{-ρ}(E F) - η` and `Stab_ρ(F') ≥ Λ_{-ρ}(E F') - η`, then the cut contribution
`1 - Stab_ρ(F) - Stab_ρ(F')` is `≤ arccos(ρ)/π + 2η`. -/
theorem centre_cut_le {L : ℕ} {ρ η : ℝ} (hρ1 : -1 < ρ) (hρ0 : ρ < 0)
    (F F' : (Fin L → Bool) → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hmean : ∑ x, muP (1 / 2) x * F' x = 1 - ∑ x, muP (1 / 2) x * F x)
    (hs : aksLambda (-ρ) (∑ x, muP (1 / 2) x * F x) - η ≤ rhoStab ρ F)
    (hs' : aksLambda (-ρ) (∑ x, muP (1 / 2) x * F' x) - η ≤ rhoStab ρ F') :
    1 - rhoStab ρ F - rhoStab ρ F' ≤ Real.arccos ρ / Real.pi + 2 * η := by
  have hμ0 : 0 ≤ ∑ x, muP (1 / 2) x * F x :=
    Finset.sum_nonneg fun x _ => mul_nonneg (muP_nonneg (by norm_num) le_rfl x) (hF x).1
  have hμ1 : ∑ x, muP (1 / 2) x * F x ≤ 1 := by
    calc ∑ x, muP (1 / 2) x * F x ≤ ∑ x : Fin L → Bool, muP (1 / 2) x :=
          Finset.sum_le_sum fun x _ =>
            mul_le_of_le_one_right (muP_nonneg (by norm_num) le_rfl x) (hF x).2
      _ = 1 := sum_muP L _
  have hb := two_aksLambda_half_le (r := -ρ) (by linarith) (by linarith) hμ0 hμ1
  have hS := one_sub_two_aksLambda_half (ρ := ρ) ⟨hρ1, by linarith⟩
  rw [hmean] at hs'
  linarith

/-- **KKMO soundness.**  For `-1 < ρ < 0` and `ε > 0` there is `δ > 0` such that for every
weighted Unique Games instance `G` all of whose labelings have value `≤ δ`, every cut of the
KKMO graph has weight `≤ arccos(ρ)/π + ε`. -/
theorem kkmo_soundness {ρ : ℝ} (hρ1 : -1 < ρ) (hρ0 : ρ < 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (A B Ed : Type*) [Fintype A] (L : ℕ) (G : UGInstance A B Ed L),
      (∀ c : G.Labeling, G.val c ≤ δ) →
        ∀ S : Finset (A × (Fin L → Bool)),
          cutWeight (kkmoGraph G ρ (rho_mem_Icc hρ1 hρ0)) S ≤ Real.arccos ρ / Real.pi + ε := by
  have hh := rho_mem_Icc hρ1 hρ0
  obtain ⟨τ, hτ, d, hmist⟩ := kkmo_mist hρ1 hρ0 (ε := ε / 4) (by positivity)
  set KA : ℕ := max 1 ⌊(d : ℝ) / (τ / 2)⌋₊
  set KB : ℕ := max 1 ⌊(d : ℝ) / τ⌋₊
  have hKA : (0 : ℝ) < KA := by exact_mod_cast lt_of_lt_of_le one_pos (le_max_left _ _)
  have hKB : (0 : ℝ) < KB := by exact_mod_cast lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨τ * (ε / 2) / ((KA : ℝ) * KB), by positivity, fun A B Ed _ L G hval S => ?_⟩
  have hbS := badMass_le G S d hτ (half_pos hε) hval
  have hbS' := badMass_le G Sᶜ d hτ (half_pos hε) hval
  set bad := badCentres G S (1 / 2) d τ
  set bad' := badCentres G Sᶜ (1 / 2) d τ
  set θ := Real.arccos ρ / Real.pi
  have hθ : 0 ≤ θ := div_nonneg (Real.arccos_nonneg ρ) Real.pi_pos.le
  -- low influence off the bad sets
  have hlow : ∀ (T : Finset (A × (Fin L → Bool))) (u : B), u ∈ centres G →
      u ∉ badCentres G T (1 / 2) d τ → ∀ i, pbInf (1 / 2) d (centreFn G T u) i ≤ τ := by
    intro T u hu hnb i
    by_contra hi
    push_neg at hi
    exact hnb (Finset.mem_filter.2 ⟨hu, i, mem_pbHigh.2 hi⟩)
  -- per-centre bound
  have hpt : ∀ u ∈ centres G,
      rightMass G.game u * (1 - rhoStab ρ (centreFn G S u) - rhoStab ρ (centreFn G Sᶜ u))
        ≤ rightMass G.game u * (θ + ε / 2) + (if u ∈ bad then rightMass G.game u else 0)
          + (if u ∈ bad' then rightMass G.game u else 0) := by
    intro u hu
    have hm := rightMass_nonneg G.game u
    have hF := centreFn_mem G S hu
    have hF' := centreFn_mem G Sᶜ hu
    have hs0 := rhoStab_nonneg hh (fun x => (hF x).1)
    have hs0' := rhoStab_nonneg hh (fun x => (hF' x).1)
    by_cases hb : u ∈ bad ∨ u ∈ bad'
    · have hg : 1 - rhoStab ρ (centreFn G S u) - rhoStab ρ (centreFn G Sᶜ u)
          ≤ θ + ε / 2 + 1 := by linarith
      have : rightMass G.game u * (θ + ε / 2) + rightMass G.game u
          ≤ rightMass G.game u * (θ + ε / 2) + (if u ∈ bad then rightMass G.game u else 0)
            + (if u ∈ bad' then rightMass G.game u else 0) := by
        rcases hb with hb | hb
        · rw [if_pos hb]; split_ifs <;> linarith
        · rw [if_pos hb]; split_ifs <;> linarith
      nlinarith [mul_le_mul_of_nonneg_left hg hm]
    · push_neg at hb
      rw [if_neg hb.1, if_neg hb.2, add_zero, add_zero]
      have hs := hmist L (centreFn G S u) hF (hlow S u hu hb.1)
      have hs' := hmist L (centreFn G Sᶜ u) hF' (hlow Sᶜ u hu hb.2)
      have hmean := centreMean_compl G S hu
      unfold centreMean at hmean
      have hg := centre_cut_le hρ1 hρ0 (centreFn G S u) (centreFn G Sᶜ u) hF hmean hs hs'
      have : 2 * (ε / 4) = ε / 2 := by ring
      rw [this] at hg
      exact mul_le_mul_of_nonneg_left hg hm
  rw [cutWeight_kkmo_eq G S hh]
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, sum_centres_mass G,
    one_mul, Finset.sum_ite_mem, Finset.sum_ite_mem] at hsum
  have hsub : bad ⊆ centres G := Finset.filter_subset _ _
  have hsub' : bad' ⊆ centres G := Finset.filter_subset _ _
  rw [Finset.inter_eq_right.2 hsub, Finset.inter_eq_right.2 hsub'] at hsum
  linarith

end Gaussian.KindlerODonnell.MaxCut
