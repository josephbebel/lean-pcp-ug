import Games.FeigeKilian.McKayWormald.Lemma34.ProbabilityScale

/-!
# McKay--Wormald: uniform fixed-`D` endpoint side conditions

The global little-o hypotheses in the McKay--Wormald regime must be strong enough for every
ordered endpoint used by the fixed-`D` residual aggregate.  This file combines the global bounds
with the one-edge support-scale comparison, so no mass hypothesis is needed for individual
endpoints.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical Filter
open scoped BigOperators

/-- The global McKay--Wormald smallness hypotheses eventually give the finite mass and product
bounds after one prescribed edge is added to the support, uniformly over all endpoints. -/
theorem mckayWormald_eventually_fixedD_endpoint_sideConditions
    {ι : Type*} (l : Filter ι)
    (n : ι → ℕ)
    (k : ∀ i, Fin (n i) → ℕ)
    (D : ∀ i, SimpleGraph (Fin (n i)))
    (H : ∀ i, MckayWormaldMultigraph (Fin (n i)))
    (hM : Tendsto
      (fun i => ((∑ v : Fin (n i), k i v) : ℝ)) l atTop)
    (hHsmall :
      (fun i => (mckayWormaldMultigraphEdgeCount (H i) : ℝ)) =o[l]
        (fun i => ((∑ v : Fin (n i), k i v) : ℝ)))
    (hJsmall :
      (fun i =>
        (mckayWormaldDegreeMaximum (k i) : ℝ) *
          ((mckayWormaldDegreeMaximum (k i) : ℝ) +
            (mckayWormaldSupportDegreeMaximum
              (mckayWormaldLoopedSimpleGraphSupport (D i)) : ℝ))) =o[l]
        (fun i => ((∑ v : Fin (n i), k i v) : ℝ)))
    (hnonempty : ∀ᶠ i in l,
      0 < Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport (D i)) (H i) (k i))) :
    ∀ᶠ i in l,
      0 < (∑ v : Fin (n i), k i v) / 2 ∧
      1 ≤ mckayWormaldDegreeMaximum (k i) ∧
      ∀ x x' : Fin (n i),
        2 * (mckayWormaldMultigraphEdgeCount (H i) +
          mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              (D i ⊔ SimpleGraph.edge x x')) (k i) + 1) ≤
          (∑ v : Fin (n i), k i v) / 2 ∧
        2 * mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              (D i ⊔ SimpleGraph.edge x x')) (k i) ≤
          (∑ v : Fin (n i), k i v) / 2 := by
  have hparity : ∀ᶠ i in l, 2 ∣ ∑ v : Fin (n i), k i v := by
    filter_upwards [hnonempty] with i hi
    obtain ⟨p⟩ := Fintype.card_pos_iff.mp hi
    have hEven : Even (Fintype.card (mckayWormaldPort (k i))) :=
      mckayWormald_finitePairingOn_card_even p.1
    rw [even_iff_two_dvd] at hEven
    simpa [mckayWormaldPort, Fintype.card_sigma] using hEven
  have hHbound := hHsmall.bound (by norm_num : (0 : ℝ) < 1 / 64)
  have hJbound := hJsmall.bound (by norm_num : (0 : ℝ) < 1 / 64)
  have hSpos : ∀ᶠ i in l,
      (0 : ℝ) < ((∑ v : Fin (n i), k i v) : ℝ) :=
    hM.eventually_gt_atTop 0
  filter_upwards [hparity, hHbound, hJbound, hSpos] with
      i hpar hHb hJb hSp
  have hg : 1 ≤ mckayWormaldDegreeMaximum (k i) := by
    by_contra hn
    have hz : mckayWormaldDegreeMaximum (k i) = 0 := by omega
    have hzero : ∑ v, k i v = 0 := Finset.sum_eq_zero (fun v _ => by
      have := mckayWormaldDegree_le_maximum (k i) v
      omega)
    have hSpN : 0 < ∑ v, k i v := by exact_mod_cast hSp
    omega
  let S := ∑ v : Fin (n i), k i v
  let h := mckayWormaldMultigraphEdgeCount (H i)
  let g := mckayWormaldDegreeMaximum (k i)
  let ell := mckayWormaldSupportDegreeMaximum
    (mckayWormaldLoopedSimpleGraphSupport (D i))
  let q := g * (g + ell)
  have hS : 0 < S := by
    exact_mod_cast hSp
  have hcastS : (S : ℝ) = ∑ v : Fin (n i), (k i v : ℝ) := by
    simp [S]
  change ‖(h : ℝ)‖ ≤
    (1 / 64 : ℝ) * ‖∑ v : Fin (n i), (k i v : ℝ)‖ at hHb
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_nonneg (by positivity), ← hcastS] at hHb
  have hH64 : 64 * h ≤ S := by
    exact_mod_cast (show (64 : ℝ) * h ≤ S by nlinarith [hHb])
  change ‖(g : ℝ) * ((g : ℝ) + (ell : ℝ))‖ ≤
    (1 / 64 : ℝ) * ‖∑ v : Fin (n i), (k i v : ℝ)‖ at hJb
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_nonneg (by positivity), ← hcastS] at hJb
  have hq64 : 64 * q ≤ S := by
    have hcastQ : (q : ℝ) =
        (g : ℝ) * ((g : ℝ) + (ell : ℝ)) := by
      simp [q]
    rw [← hcastQ] at hJb
    exact_mod_cast (show (64 : ℝ) * q ≤ S by nlinarith [hJb])
  have hqg : g ≤ q := by
    dsimp [q]
    nlinarith
  have hqone : 1 ≤ q := le_trans hg hqg
  have hgamma :
      mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport (D i)) (k i) =
        1 + g + q := by
    simp [mckayWormaldLoopUpperCollisionScale, q, g, ell]
    ring
  have hgammaEndpoint (x x' : Fin (n i)) :
      mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D i ⊔ SimpleGraph.edge x x')) (k i) ≤
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport (D i)) (k i) + g := by
    simpa [g] using
      (mckayWormaldLoopUpperCollisionScale_loopedSupEdge_le_add_degreeMaximum
        (D i) x x' (k i))
  have hgammaEndpoint_le (x x' : Fin (n i)) :
      mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D i ⊔ SimpleGraph.edge x x')) (k i) ≤ 4 * q := by
    have hscale := hgammaEndpoint x x'
    rw [hgamma] at hscale
    omega
  have hmass4 (x x' : Fin (n i)) :
      4 * (h +
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D i ⊔ SimpleGraph.edge x x')) (k i) + 1) ≤ S := by
    have hscale := hgammaEndpoint_le x x'
    omega
  have hproduct4 (x x' : Fin (n i)) :
      4 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D i ⊔ SimpleGraph.edge x x')) (k i) ≤ S := by
    have hscale := hgammaEndpoint_le x x'
    omega
  have hparS : 2 ∣ S := by
    simpa [S] using hpar
  obtain ⟨T, hT⟩ := hparS
  have hhalf : S / 2 = T := by omega
  have hMpos : 0 < S / 2 := by omega
  refine ⟨hMpos, hg, ?_⟩
  intro x x'
  constructor
  · have hbound := hmass4 x x'
    omega
  · have hbound := hproduct4 x x'
    omega

end
end
end Games.FeigeKilian
