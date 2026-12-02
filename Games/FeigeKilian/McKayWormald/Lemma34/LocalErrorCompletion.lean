import Games.FeigeKilian.McKayWormald.Lemma34.LocalErrorMass
import Games.FeigeKilian.McKayWormald.Forward.MixedCompletion

/-!
# McKay--Wormald: completion-normalized local `P₁` error mass

The fixed-`D` weighted Lemma 3.4 aggregate is first normalized on clean residual graphs.  This
file transports that exact aggregate through the double-link colouring/completion identity, so
the `P₁` weight is expressed on the fixed double-link fibre while its endpoint-dependent error
mass remains unchanged.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical Filter
open scoped BigOperators

/-- The completion-normalized fixed-`D` `P₁` aggregate with local error mass: eventually, the
double-link fibre sum of `∑_v deg_D(v) · deg(v)`, normalized by `2^{|E(D)|}` over the clean residual
count times `(d!)^n`, equals the weighted main-term sum over non-adjacent ordered pairs times
`1 + R`, with the error `|R|` times that sum bounded by the local error mass. -/
theorem mckayWormald_eventually_fixedD_weightedResidualDegree_mul_colorFactor_exists_localErrorMass
    {ι : Type*} (l : Filter ι)
    (n : ι → ℕ) (d : ℕ)
    (i : ∀ j, mckayWormaldClassIndex (n j) d)
    (D : ∀ j, SimpleGraph (Fin (n j)))
    (hloop : ∀ᶠ j in l, (i j).1.1 = 0)
    (hidouble : ∀ᶠ j in l,
      ((i j).2.1.1 : ℕ) = (D j).edgeFinset.card)
    (htriple : ∀ᶠ j in l, (i j).2.2.1 = 0)
    (hM : Tendsto
      (fun j => ((∑ _v : Fin (n j), d) : ℝ)) l atTop)
    (hHsmall :
      (fun j =>
        (mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph (D j)) : ℝ)) =o[l]
        (fun j => ((∑ _v : Fin (n j), d) : ℝ)))
    (hJsmall :
      (fun j =>
        (mckayWormaldDegreeMaximum (fun _ : Fin (n j) => d) : ℝ) *
          ((mckayWormaldDegreeMaximum (fun _ : Fin (n j) => d) : ℝ) +
            (mckayWormaldSupportDegreeMaximum
              (mckayWormaldLoopedSimpleGraphSupport (D j)) : ℝ))) =o[l]
        (fun j => ((∑ _v : Fin (n j), d) : ℝ)))
    (hnonempty : ∀ᶠ j in l,
      0 < Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport (D j))
          (mckayWormaldDoubleProfileMultigraph (D j))
          (fun _ : Fin (n j) => d))) :
    ∀ᶠ j in l, ∃ R : ℝ,
      (((∑ p : mckayWormaldDoubleLinkFiber (i j) (D j),
          ∑ v : Fin (n j),
            (D j).degree v *
              (mckayWormaldSingleLinkGraph p.1.1.1).degree v : ℕ) : ℝ) *
          ((2 ^ (D j).edgeFinset.card : ℕ) : ℝ)) /
        ((Fintype.card
            (mckayWormaldCleanResidualGraph (d := d) (D j)) : ℝ) *
          (((Nat.factorial d) ^ (n j) : ℕ) : ℝ)) =
        (∑ e ∈ Finset.univ.filter
          (fun e : Fin (n j) × Fin (n j) =>
            e.1 ≠ e.2 ∧ ¬ (D j).Adj e.1 e.2),
          (((D j).degree e.1 : ℕ) : ℝ) *
            mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph (D j))
              (mckayWormaldSingleEdgeMultigraph e.1 e.2)
              (fun _ : Fin (n j) => d)) * (1 + R) ∧
      |R| *
          (∑ e ∈ Finset.univ.filter
            (fun e : Fin (n j) × Fin (n j) =>
              e.1 ≠ e.2 ∧ ¬ (D j).Adj e.1 e.2),
            (((D j).degree e.1 : ℕ) : ℝ) *
              mckayWormaldGraphClassRatioMainTerm
                (mckayWormaldDoubleProfileMultigraph (D j))
                (mckayWormaldSingleEdgeMultigraph e.1 e.2)
                (fun _ : Fin (n j) => d)) ≤
        ∑ e ∈ Finset.univ.filter
          (fun e : Fin (n j) × Fin (n j) =>
            e.1 ≠ e.2 ∧ ¬ (D j).Adj e.1 e.2),
          (((D j).degree e.1 : ℕ) : ℝ) *
            mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph (D j))
              (mckayWormaldSingleEdgeMultigraph e.1 e.2)
              (fun _ : Fin (n j) => d) *
            (10 * ((mckayWormaldLoopUpperCollisionScale
              (mckayWormaldLoopedSimpleGraphSupport
                ((D j) ⊔ SimpleGraph.edge e.1 e.2))
              (fun _ : Fin (n j) => d) : ℝ)) /
              ((∑ _v : Fin (n j), d) / 2 : ℕ)) := by
  have hweighted :=
    mckayWormald_eventually_fixedD_weightedResidualDegree_exists_localErrorMass
      l n d D hM hHsmall hJsmall hnonempty
  have hclean : ∀ᶠ j in l,
      0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) (D j)) := by
    filter_upwards [hnonempty] with j hfull
    exact mckayWormaldFixedD_clean_carrier_card_pos_of_fullGraphClass
      (mckayWormaldFixedDClassIndex (d := d) (D j)) (D j)
      (mckayWormaldFixedDClassIndex_loopCount (d := d) (D j))
      (mckayWormaldFixedDClassIndex_doubleLinkCount (d := d) (D j))
      (mckayWormaldFixedDClassIndex_tripleLinkCount (d := d) (D j)) hfull
  filter_upwards [hweighted, hclean, hloop, hidouble, htriple] with
    j hweightedj hcleanj hloopj hdoublej htriplej
  rcases hweightedj with ⟨R, hlocal, hmass⟩
  let Z : ℕ := Fintype.card (mckayWormaldCleanResidualGraph (d := d) (D j))
  let K : ℕ := (Nat.factorial d) ^ (n j)
  let F : ℕ := ∑ p : mckayWormaldDoubleLinkFiber (i j) (D j),
    ∑ v : Fin (n j),
      (D j).degree v *
        (mckayWormaldSingleLinkGraph p.1.1.1).degree v
  let C : ℕ := 2 ^ (D j).edgeFinset.card
  let W : ℕ := ∑ S : mckayWormaldCleanResidualGraph (d := d) (D j),
    ∑ v : Fin (n j), (D j).degree v * S.1.degree v
  have hcompletion :=
    mckayWormaldDoubleLinkFiber_weightedResidualDegree_mul_colorFactor_eq_residualGraph_sum
      (i j) (D j) hloopj hdoublej htriplej
  have hcompletionR :
      (F : ℝ) * (C : ℝ) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) (D j),
          (K : ℝ) *
            ((∑ v : Fin (n j), (D j).degree v * S.1.degree v : ℕ) : ℝ) := by
    dsimp [F, C, K]
    exact_mod_cast hcompletion
  have hfactor :
      (∑ S : mckayWormaldCleanResidualGraph (d := d) (D j),
          (K : ℝ) *
            ((∑ v : Fin (n j), (D j).degree v * S.1.degree v : ℕ) : ℝ)) =
        (K : ℝ) * (W : ℝ) := by
    dsimp [W]
    push_cast
    rw [Finset.mul_sum]
  have hZpos : (0 : ℝ) < (Z : ℝ) := by
    dsimp [Z]
    exact_mod_cast hcleanj
  have hKpos : (0 : ℝ) < (K : ℝ) := by
    dsimp [K]
    positivity
  have hnormalized :
      ((F : ℝ) * (C : ℝ)) / ((Z : ℝ) * (K : ℝ)) =
        ((W : ℝ) / (Z : ℝ)) := by
    rw [hcompletionR, hfactor]
    field_simp [ne_of_gt hZpos, ne_of_gt hKpos]
  have hlocal' :
      (W : ℝ) / (Z : ℝ) =
        (∑ e ∈ Finset.univ.filter
          (fun e : Fin (n j) × Fin (n j) =>
            e.1 ≠ e.2 ∧ ¬ (D j).Adj e.1 e.2),
          (((D j).degree e.1 : ℕ) : ℝ) *
            (mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph (D j))
              (mckayWormaldSingleEdgeMultigraph e.1 e.2)
              (fun _ : Fin (n j) => d))) * (1 + R) := by
    simpa [W, Z] using hlocal
  refine ⟨R, ?_, ?_⟩
  · calc
      (((F : ℝ) * (C : ℝ)) / ((Z : ℝ) * (K : ℝ))) =
          (W : ℝ) / (Z : ℝ) := hnormalized
      _ = _ := hlocal'
  · simpa [W, Z] using hmass

/-- The completion-normalized local aggregate, with the fixed-`D` `P₁` profile correction written
on the pairing side. -/
theorem mckayWormald_eventually_fixedD_profileCorrection_mul_colorFactor_exists_localErrorMass
    {ι : Type*} (l : Filter ι)
    (n : ι → ℕ) (d : ℕ)
    (i : ∀ j, mckayWormaldClassIndex (n j) d)
    (D : ∀ j, SimpleGraph (Fin (n j)))
    (hloop : ∀ᶠ j in l, (i j).1.1 = 0)
    (hidouble : ∀ᶠ j in l,
      ((i j).2.1.1 : ℕ) = (D j).edgeFinset.card)
    (htriple : ∀ᶠ j in l, (i j).2.2.1 = 0)
    (hM : Tendsto
      (fun j => ((∑ _v : Fin (n j), d) : ℝ)) l atTop)
    (hHsmall :
      (fun j =>
        (mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph (D j)) : ℝ)) =o[l]
        (fun j => ((∑ _v : Fin (n j), d) : ℝ)))
    (hJsmall :
      (fun j =>
        (mckayWormaldDegreeMaximum (fun _ : Fin (n j) => d) : ℝ) *
          ((mckayWormaldDegreeMaximum (fun _ : Fin (n j) => d) : ℝ) +
            (mckayWormaldSupportDegreeMaximum
              (mckayWormaldLoopedSimpleGraphSupport (D j)) : ℝ))) =o[l]
        (fun j => ((∑ _v : Fin (n j), d) : ℝ)))
    (hnonempty : ∀ᶠ j in l,
      0 < Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport (D j))
          (mckayWormaldDoubleProfileMultigraph (D j))
          (fun _ : Fin (n j) => d))) :
    ∀ᶠ j in l, ∃ R : ℝ,
      (((((Fintype.card (mckayWormaldDoubleLinkFiber (i j) (D j)) : ℕ) *
          (∑ v : Fin (n j),
            (D j).degree v * (d - 2 * (D j).degree v) : ℕ) : ℕ) : ℝ) *
          ((2 ^ (D j).edgeFinset.card : ℕ) : ℝ)) /
        ((Fintype.card
            (mckayWormaldCleanResidualGraph (d := d) (D j)) : ℝ) *
          (((Nat.factorial d) ^ (n j) : ℕ) : ℝ))) =
        (∑ e ∈ Finset.univ.filter
          (fun e : Fin (n j) × Fin (n j) =>
            e.1 ≠ e.2 ∧ ¬ (D j).Adj e.1 e.2),
          (((D j).degree e.1 : ℕ) : ℝ) *
            mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph (D j))
              (mckayWormaldSingleEdgeMultigraph e.1 e.2)
              (fun _ : Fin (n j) => d)) * (1 + R) ∧
      |R| *
          (∑ e ∈ Finset.univ.filter
            (fun e : Fin (n j) × Fin (n j) =>
              e.1 ≠ e.2 ∧ ¬ (D j).Adj e.1 e.2),
            (((D j).degree e.1 : ℕ) : ℝ) *
              mckayWormaldGraphClassRatioMainTerm
                (mckayWormaldDoubleProfileMultigraph (D j))
                (mckayWormaldSingleEdgeMultigraph e.1 e.2)
                (fun _ : Fin (n j) => d)) ≤
        ∑ e ∈ Finset.univ.filter
          (fun e : Fin (n j) × Fin (n j) =>
            e.1 ≠ e.2 ∧ ¬ (D j).Adj e.1 e.2),
          (((D j).degree e.1 : ℕ) : ℝ) *
            mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph (D j))
              (mckayWormaldSingleEdgeMultigraph e.1 e.2)
              (fun _ : Fin (n j) => d) *
            (10 * ((mckayWormaldLoopUpperCollisionScale
              (mckayWormaldLoopedSimpleGraphSupport
                ((D j) ⊔ SimpleGraph.edge e.1 e.2))
              (fun _ : Fin (n j) => d) : ℝ)) /
              ((∑ _v : Fin (n j), d) / 2 : ℕ)) := by
  have hlocal :=
    mckayWormald_eventually_fixedD_weightedResidualDegree_mul_colorFactor_exists_localErrorMass
      l n d i D hloop hidouble htriple hM hHsmall hJsmall hnonempty
  filter_upwards [hlocal, hloop, htriple] with
    j hlocalj hloopj htriplej
  rcases hlocalj with ⟨R, hsource, hmass⟩
  have hprofile :=
    mckayWormaldDoubleLinkFiber_weightedResidualDegree_eq_profile_correction
      (i j) (D j) hloopj htriplej
  refine ⟨R, ?_, hmass⟩
  calc
    (((((Fintype.card (mckayWormaldDoubleLinkFiber (i j) (D j)) : ℕ) *
        (∑ v : Fin (n j),
          (D j).degree v * (d - 2 * (D j).degree v) : ℕ) : ℕ) : ℝ) *
        ((2 ^ (D j).edgeFinset.card : ℕ) : ℝ)) /
      ((Fintype.card
          (mckayWormaldCleanResidualGraph (d := d) (D j)) : ℝ) *
        (((Nat.factorial d) ^ (n j) : ℕ) : ℝ))) =
        (((∑ p : mckayWormaldDoubleLinkFiber (i j) (D j),
          ∑ v : Fin (n j),
            (D j).degree v *
              (mckayWormaldSingleLinkGraph p.1.1.1).degree v : ℕ) : ℝ) *
          ((2 ^ (D j).edgeFinset.card : ℕ) : ℝ)) /
        ((Fintype.card
            (mckayWormaldCleanResidualGraph (d := d) (D j)) : ℝ) *
          (((Nat.factorial d) ^ (n j) : ℕ) : ℝ)) := by
      rw [hprofile]
    _ = _ := hsource

end
end
end Games.FeigeKilian
