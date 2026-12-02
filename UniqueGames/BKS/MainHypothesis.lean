import UniqueGames.BKS.GrassmannTest.AgrWithTransport
import UniqueGames.BKS.GrassmannTest.EdgeAgreementTransport
import UniqueGames.BKS.GrassmannTest.AgreementDecomposition
import UniqueGames.DKKMS.AgreementTest.MainHypothesisStatement

/-!
# The DKKMS Grassmann agreement hypothesis

This file proves `UniqueGames.DKKMS.MainHypothesis`, the Grassmann agreement hypothesis of
Dinur–Khot–Kindler–Minzer–Safra (DKKMS, "Towards a proof of the 2-to-1 Games Conjecture?"), as
`mainHypothesis`. The argument is that of Barak–Kothari–Steurer (BKS, "Small-set expansion in
shortcode graph and the 2-to-2 conjecture"), with the expansion theorem of Khot–Minzer–Safra
("Pseudorandom sets in Grassmann graph have near-perfect expansion", Theorem 1.8) as input.
For an `F₂`-space `V` of dimension `n` and an assignment `F` with `δ ≤ agr F`, the proof chains:

1. `agr F - 1/grCard (n-(ell-1)) 1 ≤ avg (edgeAgreement F)`, removing the self-loops
   (`agr_sub_inv_extensionDegree_le_avg_edgeAgreement`);
2. `avg (edgeAgreement (assignmentCongr e₀ F)) = avg (edgeAgreement F)`, moving to the coordinate
   model `ChartAmbient ell m` (`avg_edgeAgreement_congr`);
3. `(1/4)·avg (edgeAgreement F') ≤ avg over charts of acc (chartLabeling ...)`
   (`quarter_edgeAgreement_le_avg_acc_chartLabeling`);
4. shortcode soundness (`shortcodeSoundnessHypothesis`), which returns a nice set and an affine
   decoder;
5. `exists_fixedFlag_agrWith_ge_decoderDensity`, which produces a fixed zoom-in/zoom-out pair;
6. `agrWith_assignmentCongr'`, transporting that pair back to `V`.

Steps 2 and 6 are proved in `UniqueGames.BKS.GrassmannTest.EdgeAgreementTransport` and
`UniqueGames.BKS.GrassmannTest.AgrWithTransport`. This file adds the remaining arithmetic fact,
that the self-loop term of step 1 tends to `0` as `n → ∞` (`exists_n0_inv_grCard_le`).
-/

namespace UniqueGames.BKS

open ConstantRegime Grassmann.Pseudorandom DKKMS

open scoped BigOperators
open Grassmann Boolean

noncomputable section

/-- If the mean of `f` over a nonempty finite type is at least `c`, then `c ≤ f x` for some `x`. -/
theorem exists_le_of_avg_le {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ} {c : ℝ}
    (h : c ≤ Probability.avg f) : ∃ x, c ≤ f x := by
  by_contra hcon
  have hlt : ∀ x : α, f x < c := fun x => not_le.mp fun hx => hcon ⟨x, hx⟩
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ _x : α, f _x < ∑ _x : α, c :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ => hlt x
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  unfold Probability.avg at h
  rw [le_div_iff₀ hcard] at h
  linarith

/-- **The self-loop correction is eventually negligible.**

`grCard k 1 = 2^k - 1` counts the `ell`-extensions of one `(ell-1)`-space, so the term
`1/grCard (n-(ell-1)) 1` that `agr_sub_inv_extensionDegree_le_avg_edgeAgreement` subtracts is at
most any given `δ > 0` once `n` is large. In `mainHypothesis` this loss is absorbed into the
threshold `n₀`. -/
theorem exists_n0_inv_grCard_le {delta : ℝ} (hdelta : 0 < delta) (ell : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 / (grCard (n - (ell - 1)) 1 : ℝ) ≤ delta := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 / delta < (2 : ℝ) ^ N := by
    refine ⟨⌈1 / delta⌉₊, ?_⟩
    calc (1 / delta : ℝ) ≤ (⌈1 / delta⌉₊ : ℝ) := Nat.le_ceil _
      _ < 2 ^ (⌈1 / delta⌉₊ : ℕ) := by exact_mod_cast Nat.lt_two_pow_self
  refine ⟨N + ell + 1, fun n hn => ?_⟩
  have hk : N + 1 ≤ n - (ell - 1) := by omega
  have hone : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
  have hpow : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (n - (ell - 1)) - 1 := by
    have h1 : (2 : ℝ) ^ (N + 1) ≤ (2 : ℝ) ^ (n - (ell - 1)) :=
      pow_le_pow_right₀ (by norm_num) hk
    rw [pow_succ] at h1
    linarith
  have hcast : ((grCard (n - (ell - 1)) 1 : ℕ) : ℝ) = (2 : ℝ) ^ (n - (ell - 1)) - 1 := by
    rw [grCard_one]
    have hle : (1 : ℕ) ≤ 2 ^ (n - (ell - 1)) := Nat.one_le_two_pow
    push_cast [Nat.cast_sub hle]
    ring
  rw [hcast]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (n - (ell - 1)) - 1 := by linarith
  rw [div_le_iff₀ hpos]
  have hgt : 1 / delta < (2 : ℝ) ^ (n - (ell - 1)) - 1 := lt_of_lt_of_le hN hpow
  rw [div_lt_iff₀ hdelta] at hgt
  linarith

/-! ## The composition -/

/-- The BKS shortcode soundness statement `ShortcodeSoundnessHypothesis`, obtained from
Khot–Minzer–Safra Theorem 1.8 (`grassmannTheorem18_implies_inverseShortcode`) through the inverse
shortcode and unique-decoding soundness statements. -/
theorem shortcodeSoundnessHypothesis : ShortcodeSoundnessHypothesis :=
  uniqueSoundness_implies_shortcodeSoundness
    (inverseShortcode_implies_uniqueSoundness grassmannTheorem18_implies_inverseShortcode)

/-- **The DKKMS Grassmann agreement hypothesis** `UniqueGames.DKKMS.MainHypothesis` holds. -/
theorem mainHypothesis : DKKMS.MainHypothesis := by
  intro delta hdelta
  obtain ⟨d', hd'pos, rsc, ell0sc, hsound⟩ :=
    shortcodeSoundnessHypothesis (delta / 8) (by positivity)
  refine ⟨rsc, rsc, d' / 4, by positivity, max (max ell0sc rsc) 1, ?_⟩
  intro ell hell
  have hellsc : ell0sc ≤ ell := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hell
  have hRell : rsc ≤ ell := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hell
  have hell0 : 0 < ell := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hell)
  obtain ⟨m0, hm⟩ := hsound ell hellsc
  obtain ⟨n1, hn1⟩ := exists_n0_inv_grCard_le (delta := delta / 2) (by positivity) ell
  refine ⟨max (max (m0 + ell) (rsc + ell)) (max n1 (ell + 1)), ?_⟩
  intro n hn V _ _ _ hVn F hagr
  have : Module.Finite F2 V := Module.Finite.of_finite
  -- the coordinate model
  set m : ℕ := n - ell with hmdef
  have helln : ell ≤ n := by omega
  have hnm : ell + m = n := by omega
  have hm0 : m0 ≤ m := by omega
  have hmpos : 0 < m := by omega
  have hRtail : rsc + ell ≤ ell + m := by omega
  have hn1' : n1 ≤ n := by omega
  have hChart : Module.finrank F2 (ChartAmbient ell m) = n := by
    simp [ChartAmbient, hnm]
  obtain ⟨e0⟩ : Nonempty (V ≃ₗ[F2] ChartAmbient ell m) :=
    ⟨LinearEquiv.ofFinrankEq V (ChartAmbient ell m) (by rw [hVn, hChart])⟩
  set F0 : Assignment ell (ChartAmbient ell m) := KMS.assignmentCongr e0 F with hF0
  -- (1) drop the self-loops, (2) move to the coordinate model
  have hedge : delta / 2 ≤ Probability.avg (edgeAgreement F0) := by
    have h1 := agr_sub_inv_extensionDegree_le_avg_edgeAgreement hell0 helln hVn F
    have h2 := hn1 n hn1'
    have h3 : Probability.avg (edgeAgreement F0) = Probability.avg (edgeAgreement F) :=
      avg_edgeAgreement_congr e0 F
    rw [h3]
    linarith
  -- (3) some coordinate chart retains a quarter
  have hchart : delta / 8 ≤ Probability.avg (fun e : ChartAmbient ell m ≃ₗ[F2] ChartAmbient ell m =>
      acc (chartLabeling (KMS.assignmentCongr e F0))) := by
    have h := quarter_edgeAgreement_le_avg_acc_chartLabeling hell0 hmpos F0
    linarith
  obtain ⟨e, he⟩ := exists_le_of_avg_le hchart
  -- (4) shortcode soundness
  obtain ⟨T, hTc, hTne, z, u, hdd⟩ :=
    hm m hm0 (chartLabeling (KMS.assignmentCongr e F0)) he
  -- (5) a fixed flag
  obtain ⟨Q', W', hQW', hQ', hW', hflag⟩ :=
    exists_fixedFlag_agrWith_ge_decoderDensity T hTne hTc hRell hRtail
      (KMS.assignmentCongr e F0) z u
  -- (6) transport back, twice
  set g0 : ChartAmbient ell m →ₗ[F2] F2 := rightConstraintFunctional z u with hg0
  rw [agrWith_assignmentCongr' e F0 Q' W' g0] at hflag
  rw [agrWith_assignmentCongr' e0 F _ _ _] at hflag
  set Qv : Submodule F2 V := Submodule.map (e0.symm : ChartAmbient ell m →ₗ[F2] V)
    (Submodule.map (e.symm : ChartAmbient ell m →ₗ[F2] ChartAmbient ell m) Q') with hQv
  set Wv : Submodule F2 V := Submodule.map (e0.symm : ChartAmbient ell m →ₗ[F2] V)
    (Submodule.map (e.symm : ChartAmbient ell m →ₗ[F2] ChartAmbient ell m) W') with hWv
  refine ⟨Qv, Wv, ?_, ?_, ?_,
    globalRes ((g0 ∘ₗ (e : ChartAmbient ell m →ₗ[F2] ChartAmbient ell m))
      ∘ₗ (e0 : V →ₗ[F2] ChartAmbient ell m)) Wv, ?_⟩
  · rw [hQv, hWv]
    exact Submodule.map_mono (Submodule.map_mono hQW')
  · rw [hQv, LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq, hQ']
  · rw [hWv, LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq, hW']
    omega
  · linarith

end

end UniqueGames.BKS
