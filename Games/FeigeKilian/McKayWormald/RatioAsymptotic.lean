import Games.FeigeKilian.McKayWormald.Iteration.ProductNormalization

/-!
# McKay--Wormald Lemma 3.3: the ratio of graph-class sizes

This file proves Lemma 3.3 of McKay--Wormald, *Asymptotic enumeration by degree sequence of
graphs with degrees `o(n^(1/2))`*, for a sequence of instances: if `M = ∑ᵥ kᵥ → ∞`,
`e(H) = o(M)`, `k_max (k_max + l_max) e(J) = o(M)`, `H + J` is supported by `L` and the class
`𝒞(L, H)` is eventually nonempty, then
`|𝒞(L, H + J)| / |𝒞(L, H)| = mainTerm · (1 + r)` with `r = O(k_max (k_max + l_max) e(J) / M)`.
The case `e(J) = 0` is exact; for `e(J) ≥ 1` the file checks the size conditions of the finite
switching estimate `mckayWormaldGraphClass_exists_relativeError` and bounds its error term.
-/

namespace Games.FeigeKilian
section

noncomputable section
open Classical Filter
open scoped BigOperators

/-- If the maximum prescribed degree `g` is at least `1`, the loop collision scale `Γ` is at most
`2 g (g + l_max)`. -/
theorem mckayWormaldLoopUpperCollisionScale_le_two_mul_degreeScale_draft {n : ℕ} (L : MckayWormaldSupportGraph (Fin n)) (k : Fin n → ℕ)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k) :
    mckayWormaldLoopUpperCollisionScale L k ≤
      2 * (mckayWormaldDegreeMaximum k *
        (mckayWormaldDegreeMaximum k + mckayWormaldSupportDegreeMaximum L)) := by
  have hn : 0 < n := by
    by_contra hn
    have hz : n = 0 := by omega
    subst n
    simp [mckayWormaldDegreeMaximum] at hg
  let v : Fin n := ⟨0, hn⟩
  have hc : 0 < Fintype.card {w : Fin n // L.Adj v w} :=
    Fintype.card_pos_iff.mpr ⟨⟨v, L.loop v⟩⟩
  have hm := mckayWormaldSupportDegree_le_maximum L v
  unfold mckayWormaldSupportDegree at hm
  have hell : 2 ≤ mckayWormaldSupportDegreeMaximum L := by omega
  unfold mckayWormaldLoopUpperCollisionScale
  nlinarith

/-- Under the hypotheses of Lemma 3.3, eventually, whenever `e(J) ≥ 1`, the size conditions of the
finite switching estimate hold: `0 < M/2`, `2 (e(H) + Γ + e(J)) ≤ M/2` and `2 Γ e(J) ≤ M/2`,
where `M = ∑ᵥ kᵥ` and `Γ` is the loop collision scale. -/
theorem mckayWormald_eventually_upperResidual_smallness_pointwise_draft
    {ι : Type*} (l : Filter ι)
    (n : ι → ℕ)
    (k : ∀ i, Fin (n i) → ℕ)
    (L : ∀ i, MckayWormaldSupportGraph (Fin (n i)))
    (H J : ∀ i, MckayWormaldMultigraph (Fin (n i)))
    (hM : Tendsto
      (fun i => ((∑ v : Fin (n i), k i v) : ℝ)) l atTop)
    (hHsmall :
      (fun i => (mckayWormaldMultigraphEdgeCount (H i) : ℝ)) =o[l]
        (fun i => ((∑ v : Fin (n i), k i v) : ℝ)))
    (hJsmall :
      (fun i =>
        (mckayWormaldDegreeMaximum (k i) : ℝ) *
          ((mckayWormaldDegreeMaximum (k i) : ℝ) +
            (mckayWormaldSupportDegreeMaximum (L i) : ℝ)) *
            (mckayWormaldMultigraphEdgeCount (J i) : ℝ)) =o[l]
        (fun i => ((∑ v : Fin (n i), k i v) : ℝ)))
    (hnonempty : ∀ᶠ i in l,
      0 < Fintype.card (mckayWormaldGraphClass (L i) (H i) (k i))) :
    ∀ᶠ i in l, 1 ≤ mckayWormaldMultigraphEdgeCount (J i) →
      0 < (∑ v : Fin (n i), k i v) / 2 ∧
      2 * (mckayWormaldMultigraphEdgeCount (H i) +
        mckayWormaldLoopUpperCollisionScale (L i) (k i) +
          mckayWormaldMultigraphEdgeCount (J i)) ≤
        (∑ v : Fin (n i), k i v) / 2 ∧
      2 * mckayWormaldLoopUpperCollisionScale (L i) (k i) *
          mckayWormaldMultigraphEdgeCount (J i) ≤
        (∑ v : Fin (n i), k i v) / 2 := by
  have hparity : ∀ᶠ i in l, 2 ∣ ∑ v : Fin (n i), k i v := by
    filter_upwards [hnonempty] with i hi
    obtain ⟨p⟩ := Fintype.card_pos_iff.mp hi
    have hEven : Even (Fintype.card (mckayWormaldPort (k i))) :=
      mckayWormald_finitePairingOn_card_even p.1
    rw [even_iff_two_dvd] at hEven
    simpa [mckayWormaldPort, Fintype.card_sigma] using hEven
  have hHbound := hHsmall.bound (by norm_num : (0 : ℝ) < 1 / 16)
  have hJbound := hJsmall.bound (by norm_num : (0 : ℝ) < 1 / 16)
  have hSpos : ∀ᶠ i in l,
      (0 : ℝ) < ((∑ v : Fin (n i), k i v) : ℝ) :=
    hM.eventually_gt_atTop 0
  filter_upwards [hparity, hHbound, hJbound, hSpos] with i hpar hHb hJb hSp
  intro hj
  have hg : 1 ≤ mckayWormaldDegreeMaximum (k i) := by
    by_contra hn
    have hz : mckayWormaldDegreeMaximum (k i) = 0 := by omega
    have hzero : ∑ v, k i v = 0 := Finset.sum_eq_zero (fun v _ => by
      have := mckayWormaldDegree_le_maximum (k i) v
      omega)
    have hSpN : 0 < ∑ v, k i v := by exact_mod_cast hSp
    omega
  have hb := And.intro hg hj
  let S := ∑ v : Fin (n i), k i v
  let h := mckayWormaldMultigraphEdgeCount (H i)
  let g := mckayWormaldDegreeMaximum (k i)
  let ell := mckayWormaldSupportDegreeMaximum (L i)
  let j := mckayWormaldMultigraphEdgeCount (J i)
  let q := g * (g + ell)
  let P := q * j
  let Gamma := mckayWormaldLoopUpperCollisionScale (L i) (k i)
  have hS : 0 < S := by
    exact_mod_cast hSp
  have hcastS : (S : ℝ) = ∑ v : Fin (n i), (k i v : ℝ) := by
    simp [S]
  change ‖(h : ℝ)‖ ≤
    (1 / 16 : ℝ) * ‖∑ v : Fin (n i), (k i v : ℝ)‖ at hHb
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_nonneg (by positivity), ← hcastS] at hHb
  have hH16 : 16 * h ≤ S := by
    exact_mod_cast (show (16 : ℝ) * h ≤ S by nlinarith [hHb])
  change ‖(g : ℝ) * ((g : ℝ) + (ell : ℝ)) * (j : ℝ)‖ ≤
    (1 / 16 : ℝ) * ‖∑ v : Fin (n i), (k i v : ℝ)‖ at hJb
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_nonneg (by positivity), ← hcastS] at hJb
  have hP16 : 16 * P ≤ S := by
    have hcastP : (P : ℝ) =
        (g : ℝ) * ((g : ℝ) + (ell : ℝ)) * (j : ℝ) := by
      simp [P, q]
    rw [← hcastP] at hJb
    have hr : (16 : ℝ) * P ≤ S := by nlinarith [hJb]
    exact_mod_cast hr
  have hGamma : Gamma ≤ 2 * q := by
    dsimp [Gamma, q, g, ell]
    exact mckayWormaldLoopUpperCollisionScale_le_two_mul_degreeScale_draft
      (L i) (k i) hb.1
  have hq : 1 ≤ q := by
    dsimp [q, g, ell]
    have hg : 1 ≤ mckayWormaldDegreeMaximum (k i) := by
      by_contra hn
      have hz : mckayWormaldDegreeMaximum (k i) = 0 := by omega
      simp [hz] at hb
    nlinarith
  have hj : 1 ≤ j := by
    simpa [j] using hb.2
  have hjP : j ≤ P := by
    dsimp [P]
    nlinarith
  have hGammaP : Gamma ≤ 2 * P := by
    have hqP : q ≤ P := by
      dsimp [P]
      nlinarith
    omega
  have hGammaMulP : Gamma * j ≤ 2 * P := by
    dsimp [P]
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_right j hGamma
  have hmass4 : 4 * (h + Gamma + j) ≤ S := by omega
  have hprod8 : 2 * (2 * Gamma * j) ≤ S := by
    calc
      2 * (2 * Gamma * j) = 4 * (Gamma * j) := by ring
      _ ≤ 4 * (2 * P) := Nat.mul_le_mul_left 4 hGammaMulP
      _ ≤ 16 * P := by omega
      _ ≤ S := hP16
  have hparS : 2 ∣ S := by
    simpa [S] using hpar
  obtain ⟨T, hT⟩ := hparS
  have hhalf : S / 2 = T := by omega
  have hMpos : 0 < S / 2 := by omega
  have hmass : 2 * (h + Gamma + j) ≤ S / 2 := by omega
  have hprod : 2 * Gamma * j ≤ S / 2 := by omega
  simpa [S, h, Gamma, j] using
    And.intro hMpos (And.intro hmass hprod)

/-- The error term `4 Γ e(J) / (M/2)` of the finite switching estimate is
`O(k_max (k_max + l_max) e(J) / M)`, where `M = ∑ᵥ kᵥ → ∞` and the classes are eventually
nonempty. -/
theorem mckayWormald_upperResidualError_isBigO_degreeScale_draft
    {ι : Type*} (l : Filter ι)
    (n : ι → ℕ)
    (k : ∀ i, Fin (n i) → ℕ)
    (L : ∀ i, MckayWormaldSupportGraph (Fin (n i)))
    (H J : ∀ i, MckayWormaldMultigraph (Fin (n i)))
    (hM : Tendsto
      (fun i => ((∑ v : Fin (n i), k i v) : ℝ)) l atTop)
    (hnonempty : ∀ᶠ i in l,
      0 < Fintype.card (mckayWormaldGraphClass (L i) (H i) (k i))) :
    (fun i =>
      4 * ((mckayWormaldLoopUpperCollisionScale (L i) (k i) : ℝ) *
        (mckayWormaldMultigraphEdgeCount (J i) : ℝ)) /
        ((∑ v : Fin (n i), k i v) / 2 : ℕ)) =O[l]
      (fun i =>
        ((mckayWormaldDegreeMaximum (k i) : ℝ) *
          ((mckayWormaldDegreeMaximum (k i) : ℝ) +
            (mckayWormaldSupportDegreeMaximum (L i) : ℝ)) *
          (mckayWormaldMultigraphEdgeCount (J i) : ℝ)) /
          ((∑ v : Fin (n i), k i v) : ℝ)) := by
  have hparity : ∀ᶠ i in l, 2 ∣ ∑ v : Fin (n i), k i v := by
    filter_upwards [hnonempty] with i hi
    obtain ⟨p⟩ := Fintype.card_pos_iff.mp hi
    have hEven : Even (Fintype.card (mckayWormaldPort (k i))) :=
      mckayWormald_finitePairingOn_card_even p.1
    rw [even_iff_two_dvd] at hEven
    simpa [mckayWormaldPort, Fintype.card_sigma] using hEven
  have hSpos : ∀ᶠ i in l,
      (0 : ℝ) < ((∑ v : Fin (n i), k i v) : ℝ) :=
    hM.eventually_gt_atTop 0
  apply Asymptotics.IsBigO.of_bound 16
  filter_upwards [hparity, hSpos] with i hpar hSp
  have hb : 1 ≤ mckayWormaldDegreeMaximum (k i) := by
    by_contra hn
    have hz : mckayWormaldDegreeMaximum (k i) = 0 := by omega
    have hzero : ∑ v, k i v = 0 := Finset.sum_eq_zero (fun v _ => by
      have := mckayWormaldDegree_le_maximum (k i) v
      omega)
    have hSpN : 0 < ∑ v, k i v := by exact_mod_cast hSp
    omega
  let S := ∑ v : Fin (n i), k i v
  let M := S / 2
  let g := mckayWormaldDegreeMaximum (k i)
  let ell := mckayWormaldSupportDegreeMaximum (L i)
  let j := mckayWormaldMultigraphEdgeCount (J i)
  let q := g * (g + ell)
  let Gamma := mckayWormaldLoopUpperCollisionScale (L i) (k i)
  have hS : 0 < S := by
    exact_mod_cast hSp
  have hMnat : 0 < M := by
    dsimp [M, S]
    omega
  have hGamma : Gamma ≤ 2 * q := by
    dsimp [Gamma, q, g, ell]
    exact mckayWormaldLoopUpperCollisionScale_le_two_mul_degreeScale_draft
      (L i) (k i) hb
  have hparS : 2 ∣ S := by
    simpa [S] using hpar
  have hSM : S = 2 * M := by
    dsimp [M]
    omega
  have hSr : (0 : ℝ) < S := by
    exact_mod_cast hS
  have hMr : (0 : ℝ) < M := by
    exact_mod_cast hMnat
  have hGammaR : (Gamma : ℝ) ≤ 2 * (q : ℝ) := by
    exact_mod_cast hGamma
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have hineq : 4 * ((Gamma : ℝ) * (j : ℝ)) / (M : ℝ) ≤
      16 * (((q : ℝ) * (j : ℝ)) / (S : ℝ)) := by
    rw [show 16 * (((q : ℝ) * (j : ℝ)) / (S : ℝ)) =
      (16 * (q : ℝ) * (j : ℝ)) / (S : ℝ) by ring]
    rw [div_le_div_iff₀ hMr hSr]
    have hSMr : (S : ℝ) = 2 * (M : ℝ) := by
      exact_mod_cast hSM
    rw [hSMr]
    have hmul : (Gamma : ℝ) * (j : ℝ) * (M : ℝ) ≤
        (2 * (q : ℝ)) * (j : ℝ) * (M : ℝ) := by
      gcongr
    nlinarith
  simpa [Gamma, j, M, S, q, g, ell] using hineq

/-- **Lemma 3.3 of McKay--Wormald.** If `M = ∑ᵥ kᵥ → ∞`, `e(H) = o(M)`,
`k_max (k_max + l_max) e(J) = o(M)`, `H + J` is eventually supported by `L` and `𝒞(L, H)` is
eventually nonempty, then there is an `r = O(k_max (k_max + l_max) e(J) / M)` with
`|𝒞(L, H + J)| / |𝒞(L, H)| = mckayWormaldGraphClassRatioMainTerm H J k · (1 + r)` eventually. -/
theorem mckayWormaldGraphClass_ratio_littleO
    {ι : Type*} (l : Filter ι)
    (n : ι → ℕ)
    (k : ∀ i, Fin (n i) → ℕ)
    (L : ∀ i, MckayWormaldSupportGraph (Fin (n i)))
    (H J : ∀ i, MckayWormaldMultigraph (Fin (n i)))
    (hM : Tendsto
      (fun i => ((∑ v : Fin (n i), k i v) : ℝ)) l atTop)
    (hHsmall :
      (fun i => (mckayWormaldMultigraphEdgeCount (H i) : ℝ)) =o[l]
        (fun i => ((∑ v : Fin (n i), k i v) : ℝ)))
    (hJsmall :
      (fun i =>
        (mckayWormaldDegreeMaximum (k i) : ℝ) *
          ((mckayWormaldDegreeMaximum (k i) : ℝ) +
            (mckayWormaldSupportDegreeMaximum (L i) : ℝ)) *
            (mckayWormaldMultigraphEdgeCount (J i) : ℝ)) =o[l]
        (fun i => ((∑ v : Fin (n i), k i v) : ℝ)))
    (hHJsupport : ∀ᶠ i in l,
      mckayWormaldMultigraphSupportedBy
        (mckayWormaldMultigraphAdd (H i) (J i)) (L i))
    (hnonempty : ∀ᶠ i in l,
      0 < Fintype.card (mckayWormaldGraphClass (L i) (H i) (k i))) :
    ∃ r : ι → ℝ,
      (fun i => r i) =O[l]
        (fun i =>
          ((mckayWormaldDegreeMaximum (k i) : ℝ) *
            ((mckayWormaldDegreeMaximum (k i) : ℝ) +
              (mckayWormaldSupportDegreeMaximum (L i) : ℝ)) *
            (mckayWormaldMultigraphEdgeCount (J i) : ℝ)) /
            ((∑ v : Fin (n i), k i v) : ℝ)) ∧
      ∀ᶠ i in l,
        (Fintype.card
            (mckayWormaldGraphClass (L i)
              (mckayWormaldMultigraphAdd (H i) (J i)) (k i)) : ℝ) /
          (Fintype.card (mckayWormaldGraphClass (L i) (H i) (k i)) : ℝ) =
          mckayWormaldGraphClassRatioMainTerm (H i) (J i) (k i) *
            (1 + r i) := by
  let Q (i : ι) : ℝ :=
    (Fintype.card (mckayWormaldGraphClass (L i)
      (mckayWormaldMultigraphAdd (H i) (J i)) (k i)) : ℝ) /
      (Fintype.card (mckayWormaldGraphClass (L i) (H i) (k i)) : ℝ)
  let E (i : ι) : ℝ :=
    4 * ((mckayWormaldLoopUpperCollisionScale (L i) (k i) : ℝ) *
      (mckayWormaldMultigraphEdgeCount (J i) : ℝ)) /
      ((∑ v : Fin (n i), k i v) / 2 : ℕ)
  let R (i : ι) (r : ℝ) : Prop :=
    Q i = mckayWormaldGraphClassRatioMainTerm (H i) (J i) (k i) * (1 + r) ∧
      |r| ≤ E i
  have hsmall := mckayWormald_eventually_upperResidual_smallness_pointwise_draft
    l n k L H J hM hHsmall hJsmall hnonempty
  have hex : ∀ᶠ i in l, ∃ r : ℝ, R i r := by
    filter_upwards [hsmall, hM.eventually_gt_atTop 0, hnonempty, hHJsupport] with
      i hi hSp hne hs
    by_cases hj : mckayWormaldMultigraphEdgeCount (J i) = 0
    · refine ⟨0, ?_, ?_⟩
      · dsimp [Q]
        rw [mckayWormaldGraphClass_ratio_eq_mainTerm_of_edgeCount_J_zero
          (L i) (H i) (J i) (k i) hj hne]
        ring
      · simp [E, hj]
    have hsize := hi (by omega)
    have hg : 1 ≤ mckayWormaldDegreeMaximum (k i) := by
      by_contra hn
      have hz : mckayWormaldDegreeMaximum (k i) = 0 := by omega
      have hzero : ∑ v, k i v = 0 := Finset.sum_eq_zero (fun v _ => by
        have := mckayWormaldDegree_le_maximum (k i) v
        omega)
      have hSpN : 0 < ∑ v, k i v := by exact_mod_cast hSp
      omega
    have hport : Fintype.card (mckayWormaldPort (k i)) =
        2 * ((∑ v : Fin (n i), k i v) / 2) := by
      obtain ⟨p⟩ := Fintype.card_pos_iff.mp hne
      have hp := mckayWormald_finitePairingOn_card_even p.1
      rw [even_iff_two_dvd] at hp
      simp [mckayWormaldPort, Fintype.card_sigma] at hp ⊢
      omega
    exact mckayWormaldGraphClass_exists_relativeError (L i) (k i)
      ((∑ v : Fin (n i), k i v) / 2) (H i) (J i) hport hg hs hne
      hsize.1 hsize.2.1 hsize.2.2
  let r (i : ι) : ℝ := if h : ∃ x, R i x then Classical.choose h else 0
  have hr : ∀ᶠ i in l, R i (r i) := by
    filter_upwards [hex] with i hi
    dsimp only [r]
    rw [dite_eq_left hi]
    exact Classical.choose_spec hi
  have hrO : r =O[l] E := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [hr] with i hi
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact hi.2.trans (le_abs_self _)
  refine ⟨r, ?_, ?_⟩
  · exact hrO.trans (mckayWormald_upperResidualError_isBigO_degreeScale_draft
      l n k L H J hM hnonempty)
  · filter_upwards [hr] with i hi
    exact hi.1

end
end
end Games.FeigeKilian
