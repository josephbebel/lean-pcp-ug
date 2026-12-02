import Games.FeigeKilian.McKayWormald.Lemma34.EndpointRatio
import Games.FeigeKilian.McKayWormald.Lemma34.ZeroResidualEndpoint
import Games.FeigeKilian.McKayWormald.SingleEdgeMainTerm

/-!
# McKay--Wormald: fixed-`D` residual edge probabilities

The exact carrier ratio for adding one edge to a residual graph is an odds ratio.  This file uses
the global little-o bounds to make the odds denominator negligible, and rewrites the conditional
edge probability in the relative-error form of the McKay--Wormald Lemma 3.4 summand.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical Filter
open scoped BigOperators

/-- Algebraic normalization of a small nonnegative odds ratio: if `0 ≤ A` and `|r| ≤ 1/4`, then
`A (1 + r) / (1 + A (1 + r)) = A (1 + s)` for some `s` with `|s| ≤ 2 |r| + 2 A`. -/
theorem mckayWormald_normalize_probability_relativeError
    {A r : ℝ} (hA : 0 ≤ A) (hr : |r| ≤ 1 / 4) :
    ∃ s : ℝ,
      A * (1 + r) / (1 + A * (1 + r)) = A * (1 + s) ∧
        |s| ≤ 2 * |r| + 2 * A := by
  have hrb := (abs_le.mp hr)
  have hu0 : 0 ≤ 1 + r := by linarith
  have huabs : |1 + r| ≤ (5 / 4 : ℝ) := by
    rw [abs_of_nonneg hu0]
    linarith
  have hden : 0 < 1 + A * (1 + r) := by
    nlinarith
  have hden1 : 1 ≤ 1 + A * (1 + r) := by
    nlinarith
  let s : ℝ := (1 + r) / (1 + A * (1 + r)) - 1
  refine ⟨s, ?_, ?_⟩
  · dsimp [s]
    field_simp [ne_of_gt hden]
    ring
  · have htriangle :
        |r - A * (1 + r)| ≤ |r| + |A * (1 + r)| := by
      calc
        |r - A * (1 + r)| = |r + -(A * (1 + r))| := by congr 1
        _ ≤ |r| + |-(A * (1 + r))| := abs_add_le _ _
        _ = |r| + |A * (1 + r)| := by rw [abs_neg]
    have hAu : A * |1 + r| ≤ 2 * A := by
      have hmul := mul_le_mul_of_nonneg_left huabs hA
      nlinarith
    have hnum : |r - A * (1 + r)| ≤ 2 * |r| + 2 * A := by
      rw [abs_mul, abs_of_nonneg hA] at htriangle
      have hrabs0 : 0 ≤ |r| := abs_nonneg r
      calc
        |r - A * (1 + r)| ≤ |r| + A * |1 + r| := htriangle
        _ ≤ 2 * |r| + 2 * A := by nlinarith [hAu]
    have hbound : 0 ≤ 2 * |r| + 2 * A := by positivity
    have hscaled :
        (2 * |r| + 2 * A) ≤
          (2 * |r| + 2 * A) * (1 + A * (1 + r)) := by
      calc
        2 * |r| + 2 * A = (2 * |r| + 2 * A) * 1 := by ring
        _ ≤ (2 * |r| + 2 * A) * (1 + A * (1 + r)) :=
          mul_le_mul_of_nonneg_left hden1 hbound
    dsimp [s]
    rw [show (1 + r) / (1 + A * (1 + r)) - 1 =
        (r - A * (1 + r)) / (1 + A * (1 + r)) by
      field_simp [ne_of_gt hden]
      ring]
    rw [abs_div, abs_of_pos hden]
    apply (div_le_iff₀ hden).2
    nlinarith

/-- The global support-scale little-o makes every one-edge collision scale negligible: eventually,
for all vertices `x, x'`, `32` times the loop collision scale of `D ⊔ xx'` is at most the half-port
count `(∑ d) / 2`. -/
theorem mckayWormald_eventually_fixedD_endpoint_collisionScale_small
    {ι : Type*} (l : Filter ι)
    (n : ι → ℕ) (d : ℕ)
    (D : ∀ i, SimpleGraph (Fin (n i)))
    (hM : Tendsto
      (fun i => ((∑ _v : Fin (n i), d) : ℝ)) l atTop)
    (hHsmall :
      (fun i =>
        (mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph (D i)) : ℝ)) =o[l]
        (fun i => ((∑ _v : Fin (n i), d) : ℝ)))
    (hJsmall :
      (fun i =>
        (mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) : ℝ) *
          ((mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) : ℝ) +
            (mckayWormaldSupportDegreeMaximum
              (mckayWormaldLoopedSimpleGraphSupport (D i)) : ℝ))) =o[l]
        (fun i => ((∑ _v : Fin (n i), d) : ℝ)))
    (hnonempty : ∀ᶠ i in l,
      0 < Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport (D i))
          (mckayWormaldDoubleProfileMultigraph (D i))
          (fun _ : Fin (n i) => d))) :
    ∀ᶠ i in l, ∀ x x' : Fin (n i),
      32 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((D i) ⊔ SimpleGraph.edge x x')) (fun _ : Fin (n i) => d) ≤
        (∑ _v : Fin (n i), d) / 2 := by
  let k : ∀ i, Fin (n i) → ℕ := fun _ _ => d
  have hM' : Tendsto
      (fun i => ((∑ v : Fin (n i), k i v) : ℝ)) l atTop := by
    simpa [k] using hM
  have hJsmall' :
      (fun i =>
        (mckayWormaldDegreeMaximum (k i) : ℝ) *
          ((mckayWormaldDegreeMaximum (k i) : ℝ) +
            (mckayWormaldSupportDegreeMaximum
              (mckayWormaldLoopedSimpleGraphSupport (D i)) : ℝ))) =o[l]
        (fun i => ((∑ v : Fin (n i), k i v) : ℝ)) := by
    simpa [k] using hJsmall
  have hnonempty' : ∀ᶠ i in l,
      0 < Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport (D i))
          (mckayWormaldDoubleProfileMultigraph (D i)) (k i)) := by
    simpa [k] using hnonempty
  have hside := mckayWormald_eventually_fixedD_endpoint_sideConditions
    l n k D (fun i => mckayWormaldDoubleProfileMultigraph (D i))
    hM' hHsmall hJsmall' hnonempty'
  have hJbound := hJsmall'.bound (by norm_num : (0 : ℝ) < 1 / 256)
  have hSpos : ∀ᶠ i in l,
      (0 : ℝ) < ((∑ v : Fin (n i), k i v) : ℝ) :=
    hM'.eventually_gt_atTop 0
  filter_upwards [hside, hJbound, hSpos] with i hsidei hJb hSp
  rcases hsidei with ⟨hMpos, hg, _⟩
  let S := ∑ v : Fin (n i), k i v
  let g := mckayWormaldDegreeMaximum (k i)
  let ell := mckayWormaldSupportDegreeMaximum
    (mckayWormaldLoopedSimpleGraphSupport (D i))
  let q := g * (g + ell)
  have hS : 0 < S := by
    exact_mod_cast hSp
  have hcastS : (S : ℝ) = ∑ v : Fin (n i), (k i v : ℝ) := by
    simp [S]
  change ‖(g : ℝ) * ((g : ℝ) + (ell : ℝ))‖ ≤
    (1 / 256 : ℝ) * ‖∑ v : Fin (n i), (k i v : ℝ)‖ at hJb
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_nonneg (by positivity), ← hcastS] at hJb
  have hq256 : 256 * q ≤ S := by
    have hcastQ : (q : ℝ) =
        (g : ℝ) * ((g : ℝ) + (ell : ℝ)) := by
      simp [q]
    rw [← hcastQ] at hJb
    exact_mod_cast (show (256 : ℝ) * q ≤ S by nlinarith [hJb])
  have hqg : g ≤ q := by
    dsimp [q]
    nlinarith
  have hqone : 1 ≤ q := le_trans hg hqg
  have hgammaEndpoint (x x' : Fin (n i)) :
      mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((D i) ⊔ SimpleGraph.edge x x')) (k i) ≤ 4 * q := by
    have hgamma :=
      mckayWormaldLoopUpperCollisionScale_loopedSupEdge_le_add_degreeMaximum
        (D i) x x' (k i)
    have hbase :
        mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport (D i)) (k i) =
          1 + g + q := by
      simp [mckayWormaldLoopUpperCollisionScale, q, g, ell]
      ring
    rw [hbase] at hgamma
    omega
  intro x x'
  have hscale :
      mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((D i) ⊔ SimpleGraph.edge x x')) (k i) ≤ 4 * q := by
    exact hgammaEndpoint x x'
  have hscale' :
      32 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((D i) ⊔ SimpleGraph.edge x x')) (k i) ≤ 128 * q := by
    omega
  have hqhalf : 128 * q ≤ S / 2 := by
    omega
  have hresult := hscale'.trans hqhalf
  simpa [S, k] using hresult

/-- Eventually, for every non-adjacent pair `x ≠ x'`, the fraction of clean residual graphs that
contain the edge `xx'` equals the main term `mckayWormaldGraphClassRatioMainTerm` times `1 + s`, with
`|s| ≤ 10 · (collision scale of D ⊔ xx') / ((∑ d) / 2)`; this is the relative-error form of the
one-edge Lemma 3.4 summand. -/
theorem mckayWormald_eventually_fixedD_residualEdgeProbability_exists_relativeError
    {ι : Type*} (l : Filter ι)
    (n : ι → ℕ) (d : ℕ)
    (D : ∀ i, SimpleGraph (Fin (n i)))
    (hM : Tendsto
      (fun i => ((∑ _v : Fin (n i), d) : ℝ)) l atTop)
    (hHsmall :
      (fun i =>
        (mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph (D i)) : ℝ)) =o[l]
        (fun i => ((∑ _v : Fin (n i), d) : ℝ)))
    (hJsmall :
      (fun i =>
        (mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) : ℝ) *
          ((mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) : ℝ) +
            (mckayWormaldSupportDegreeMaximum
              (mckayWormaldLoopedSimpleGraphSupport (D i)) : ℝ))) =o[l]
        (fun i => ((∑ _v : Fin (n i), d) : ℝ)))
    (hnonempty : ∀ᶠ i in l,
      0 < Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport (D i))
          (mckayWormaldDoubleProfileMultigraph (D i))
          (fun _ : Fin (n i) => d))) :
    ∀ᶠ i in l, ∀ x x' : Fin (n i), x ≠ x' → ¬ (D i).Adj x x' →
      ∃ s : ℝ,
        (Fintype.card
          (mckayWormaldCleanResidualGraphWithEdge (d := d) (D i) x x') : ℝ) /
            Fintype.card
              (mckayWormaldCleanResidualGraph (d := d) (D i)) =
          mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph (D i))
            (mckayWormaldSingleEdgeMultigraph x x')
            (fun _ : Fin (n i) => d) * (1 + s) ∧
        |s| ≤ 10 * ((mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((D i) ⊔ SimpleGraph.edge x x')) (fun _ : Fin (n i) => d) : ℝ)) /
          ((∑ _v : Fin (n i), d) / 2 : ℕ) := by
  have hsmall := mckayWormald_eventually_fixedD_endpoint_collisionScale_small
    l n d D hM hHsmall hJsmall hnonempty
  have hratio := mckayWormald_eventually_fixedD_cleanCarrierRatio_exists_relativeError
    l n d D hM hHsmall hJsmall hnonempty
  have hHbound := hHsmall.bound (by norm_num : (0 : ℝ) < 1 / 64)
  have hSpos : ∀ᶠ i in l,
      (0 : ℝ) < ((∑ _v : Fin (n i), d) : ℝ) :=
    hM.eventually_gt_atTop 0
  filter_upwards [hsmall, hratio, hHbound, hSpos, hnonempty] with
      i hsmalli hratioi hHb hSp hfull
  intro x x' hne hDx
  have hMpos : 0 < (∑ _v : Fin (n i), d) / 2 := by
    obtain ⟨p⟩ := Fintype.card_pos_iff.mp hfull
    have hEven : Even
        (Fintype.card (mckayWormaldPort (fun _ : Fin (n i) => d))) :=
      mckayWormald_finitePairingOn_card_even p.1
    rw [even_iff_two_dvd] at hEven
    have hdiv : 2 ∣ ∑ _v : Fin (n i), d := by
      simpa [mckayWormaldPort, Fintype.card_sigma] using hEven
    have hsumpos : 0 < ∑ _v : Fin (n i), d := by exact_mod_cast hSp
    omega
  let S := ∑ _v : Fin (n i), d
  let M := S / 2
  let Gamma := mckayWormaldLoopUpperCollisionScale
    (mckayWormaldLoopedSimpleGraphSupport
      ((D i) ⊔ SimpleGraph.edge x x')) (fun _ : Fin (n i) => d)
  have hGammaM : 32 * Gamma ≤ M := by
    simpa [S, M, Gamma] using hsmalli x x'
  have hHbound' := hHb
  change ‖(mckayWormaldMultigraphEdgeCount
      (mckayWormaldDoubleProfileMultigraph (D i)) : ℝ)‖ ≤
    (1 / 64 : ℝ) * ‖∑ _v : Fin (n i), (d : ℝ)‖ at hHbound'
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hHbound'
  have hSreal : (S : ℝ) = ∑ _v : Fin (n i), (d : ℝ) := by
    simp [S]
  rw [← hSreal] at hHbound'
  have hH64 : 64 * mckayWormaldMultigraphEdgeCount
      (mckayWormaldDoubleProfileMultigraph (D i)) ≤ S := by
    exact_mod_cast (show (64 : ℝ) *
      mckayWormaldMultigraphEdgeCount
        (mckayWormaldDoubleProfileMultigraph (D i)) ≤ S by
      nlinarith [hHbound'])
  have hdouble := mckayWormaldDoubleProfileMultigraph_edgeCount_eq (D i)
  have hparity : 2 ∣ S := by
    obtain ⟨p⟩ := Fintype.card_pos_iff.mp hfull
    have hEven : Even (Fintype.card (mckayWormaldPort
        (fun _ : Fin (n i) => d))) :=
      mckayWormald_finitePairingOn_card_even p.1
    rw [even_iff_two_dvd] at hEven
    simpa [S, mckayWormaldPort, Fintype.card_sigma] using hEven
  have hS_eq : S = 2 * M := by
    omega
  have hdenReal :
      (M : ℝ) ≤ 2 * ((M - 2 * (D i).edgeFinset.card : ℕ) : ℝ) := by
    have hnat : M ≤ 2 * (M - 2 * (D i).edgeFinset.card) := by
      omega
    exact_mod_cast hnat
  have hMreal : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hAformula := mckayWormaldGraphClassRatioMainTerm_doubleProfile_singleEdge
    (d := d) (D i) x x' hne hDx
  have hresx : d - 2 * (D i).degree x ≤
      mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) := by
    have hdeg := mckayWormaldDegree_le_maximum
      (fun _ : Fin (n i) => d) x
    omega
  have hresx' : d - 2 * (D i).degree x' ≤
      mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) := by
    have hdeg := mckayWormaldDegree_le_maximum
      (fun _ : Fin (n i) => d) x'
    omega
  have hnumNat :
      (d - 2 * (D i).degree x) * (d - 2 * (D i).degree x') ≤ Gamma := by
    have hprod := Nat.mul_le_mul hresx hresx'
    have hqgamma :
        mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) ^ 2 ≤ Gamma := by
      dsimp [Gamma]
      unfold mckayWormaldLoopUpperCollisionScale
      omega
    exact hprod.trans (by simpa [pow_two] using hqgamma)
  have hA_nonneg : 0 ≤
      mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph (D i))
        (mckayWormaldSingleEdgeMultigraph x x')
        (fun _ : Fin (n i) => d) := by
    rw [hAformula]
    positivity
  have hA_bound :
      mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph (D i))
        (mckayWormaldSingleEdgeMultigraph x x')
        (fun _ : Fin (n i) => d) ≤ (Gamma : ℝ) / M := by
    rw [hAformula]
    apply div_le_div₀
    · positivity
    · exact_mod_cast hnumNat
    · exact hMreal
    · exact hdenReal
  have hGammaM_real : (32 : ℝ) * (Gamma : ℝ) ≤ M := by
    exact_mod_cast hGammaM
  have hGM : (Gamma : ℝ) / M ≤ 1 / 32 := by
    apply (div_le_iff₀ hMreal).2
    linarith only [hGammaM_real]
  have hA_small :
      mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph (D i))
        (mckayWormaldSingleEdgeMultigraph x x')
        (fun _ : Fin (n i) => d) ≤ 1 / 4 := by
    exact hA_bound.trans (by linarith only [hGM])
  rcases hratioi x x' hne hDx with ⟨r, hratio, herr⟩
  have hsingle := mckayWormaldSingleEdgeMultigraph_edgeCount_eq_one x x' hne
  have herr' : |r| ≤ 1 / 4 := by
    rw [hsingle] at herr
    have hbound : |r| ≤ 4 * (Gamma : ℝ) / M := by
      simpa [S, Gamma, M] using herr
    calc
      |r| ≤ 4 * (Gamma : ℝ) / M := hbound
      _ = 4 * ((Gamma : ℝ) / M) := by ring
      _ ≤ 1 / 4 := by linarith only [hGM]
  rcases mckayWormald_normalize_probability_relativeError
      hA_nonneg herr' with ⟨s, hsprob, hsbound⟩
  refine ⟨s, ?_, ?_⟩
  · exact hratio.trans hsprob
  ·
    have herrbound : |r| ≤ 4 * (Gamma : ℝ) / M := by
      simpa [S, Gamma, M, hsingle] using herr
    have hsbound' : |s| ≤ 2 * |r| + 2 * ((Gamma : ℝ) / M) := by
      have hAterm : 2 *
          mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph (D i))
            (mckayWormaldSingleEdgeMultigraph x x')
            (fun _ : Fin (n i) => d) ≤
          2 * ((Gamma : ℝ) / M) :=
        mul_le_mul_of_nonneg_left hA_bound (by norm_num)
      exact hsbound.trans (by
        simpa [add_comm, add_left_comm, add_assoc] using
          (add_le_add_left hAterm (2 * |r|)))
    have herrbound' : |r| ≤ 4 * ((Gamma : ℝ) / M) := by
      calc
        |r| ≤ 4 * (Gamma : ℝ) / M := herrbound
        _ = 4 * ((Gamma : ℝ) / M) := by ring
    have hfinal : |s| ≤ 10 * (Gamma : ℝ) / M := by
      calc
        |s| ≤ 2 * |r| + 2 * ((Gamma : ℝ) / M) := hsbound'
        _ ≤ 2 * (4 * ((Gamma : ℝ) / M)) +
            2 * ((Gamma : ℝ) / M) := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left herrbound' (by norm_num)) le_rfl
        _ = 10 * ((Gamma : ℝ) / M) := by ring
        _ = 10 * (Gamma : ℝ) / M := by ring
    simpa [S, Gamma, M] using hfinal

end
end
end Games.FeigeKilian
