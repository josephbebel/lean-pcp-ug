import UniqueGames.ConstantRegime.CompressedQary.Core.GreedyCover
import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.ListObstruction
import Probability.Average.Lemmas

/-!
# Budget obstructions for affine-projection incidence stitching

Ordinary affine projection soundness is bounded below by the inverse right-alphabet size.
Consequently, an explainer count that pays the right-alphabet factor cannot satisfy a budget
`N * s ≤ γ` with `γ < 1` under the density assumptions stated below. The file also proves
that singleton left lists, propagated to right lists using the right-degree bound, force
the corresponding list-soundness bound to be at least one.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionOuter

variable {q D : ℕ} [NeZero q] (G : AffineProjectionOuter q D)

lemma sum_constRight_edgeSatisfied_eq_one
    [Nonempty (AffineLabelSpace q G.b)]
    (labU : G.LeftLabeling) (u : G.U) (k : Fin D) :
    (∑ c : AffineLabelSpace q G.b,
        G.edgeSatisfied labU (fun _ => c) u k) = 1 := by
  classical
  let target : AffineLabelSpace q G.b := (G.proj u k).eval (labU u)
  calc
    (∑ c : AffineLabelSpace q G.b,
        G.edgeSatisfied labU (fun _ => c) u k)
        =
      ∑ c : AffineLabelSpace q G.b,
        if target = c then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro c _
        rfl
    _ = 1 := by
        rw [Finset.sum_eq_single target]
        · simp
        · intro c _ hc
          have htarget_ne_c : target ≠ c := fun h => hc h.symm
          simp [htarget_ne_c]
        · intro htarget
          exact False.elim (htarget (Finset.mem_univ target))

lemma avg_constRight_edgeSatisfied_eq_inv_rightAlphabet
    [Nonempty (AffineLabelSpace q G.b)]
    (labU : G.LeftLabeling) (u : G.U) (k : Fin D) :
    Probability.avg
        (fun c : AffineLabelSpace q G.b =>
          G.edgeSatisfied labU (fun _ => c) u k)
      =
    1 / (Fintype.card (AffineLabelSpace q G.b) : ℝ) := by
  unfold Probability.avg
  rw [G.sum_constRight_edgeSatisfied_eq_one labU u k]

lemma avg_constRight_value_eq_inv_rightAlphabet
    [Nonempty (G.U × Fin D)]
    [Nonempty (AffineLabelSpace q G.b)]
    (labU : G.LeftLabeling) :
    Probability.avg
        (fun c : AffineLabelSpace q G.b =>
          G.value labU (fun _ => c))
      =
    1 / (Fintype.card (AffineLabelSpace q G.b) : ℝ) := by
  calc
    Probability.avg
        (fun c : AffineLabelSpace q G.b =>
          G.value labU (fun _ => c))
        =
      Probability.avg
        (fun c : AffineLabelSpace q G.b =>
          Probability.avg (fun uk : G.U × Fin D =>
            G.edgeSatisfied labU (fun _ => c) uk.1 uk.2)) := by
        rfl
    _ =
      Probability.avg
        (fun uk : G.U × Fin D =>
          Probability.avg (fun c : AffineLabelSpace q G.b =>
            G.edgeSatisfied labU (fun _ => c) uk.1 uk.2)) := by
        exact Probability.avg_avg_comm
          (fun c : AffineLabelSpace q G.b => fun uk : G.U × Fin D =>
            G.edgeSatisfied labU (fun _ => c) uk.1 uk.2)
    _ =
      Probability.avg
        (fun _uk : G.U × Fin D =>
          1 / (Fintype.card (AffineLabelSpace q G.b) : ℝ)) := by
        congr
        funext uk
        exact G.avg_constRight_edgeSatisfied_eq_inv_rightAlphabet labU uk.1 uk.2
    _ =
      1 / (Fintype.card (AffineLabelSpace q G.b) : ℝ) := by
        exact Probability.avg_const _

/--
Randomizing only over constant right labelings already gives the ordinary projection-game floor:
some ordinary labeling satisfies at least a `1 / |Σ_V|` fraction of incidences.
-/
theorem value_ge_inv_rightAlphabet_of_leftLabeling
    [Nonempty (G.U × Fin D)]
    [Nonempty (AffineLabelSpace q G.b)]
    (labU : G.LeftLabeling) :
    ∃ labV : G.RightLabeling,
      (1 / (Fintype.card (AffineLabelSpace q G.b) : ℝ)) ≤ G.value labU labV := by
  classical
  rcases exists_avg_le_value
      (fun c : AffineLabelSpace q G.b => G.value labU (fun _ => c)) with
    ⟨c, hc⟩
  rw [G.avg_constRight_value_eq_inv_rightAlphabet labU] at hc
  exact ⟨fun _ => c, hc⟩

/-- Every affine projection outer has ordinary value at least the inverse right alphabet size. -/
theorem value_ge_inv_rightAlphabet
    [Nonempty (G.U × Fin D)]
    [Nonempty (AffineLabelSpace q G.a)]
    [Nonempty (AffineLabelSpace q G.b)] :
    ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
      (1 / (Fintype.card (AffineLabelSpace q G.b) : ℝ)) ≤ G.value labU labV := by
  classical
  let a0 : AffineLabelSpace q G.a := Classical.choice inferInstance
  let labU : G.LeftLabeling := fun _ => a0
  rcases G.value_ge_inv_rightAlphabet_of_leftLabeling labU with ⟨labV, hval⟩
  exact ⟨labU, labV, hval⟩

/-- Ordinary soundness cannot be below the inverse right alphabet size. -/
theorem ordinarySound_floor
    [Nonempty (G.U × Fin D)]
    [Nonempty (AffineLabelSpace q G.a)]
    [Nonempty (AffineLabelSpace q G.b)]
    {s : ℝ}
    (hSound : ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s) :
    (1 / (Fintype.card (AffineLabelSpace q G.b) : ℝ)) ≤ s := by
  rcases G.value_ge_inv_rightAlphabet with ⟨labU, labV, hfloor⟩
  exact le_trans hfloor (hSound labU labV)

/--
The left-only induced-list route also has a formal obstruction: singleton left lists propagated
to right lists of size at most the right-degree bound already satisfy every incidence, so any
`(1,B)` list-soundness bound must be at least one.
-/
theorem listSound_floor_of_singletonLeftLists
    [Nonempty (G.U × Fin D)]
    [Nonempty (AffineLabelSpace q G.a)]
    {B : ℕ} {ν : ℝ}
    (hRight : G.RightDegreeBound B)
    (hListSound : G.ListSound 1 B ν) :
    1 ≤ ν := by
  classical
  let a0 : AffineLabelSpace q G.a := Classical.choice inferInstance
  let labU : G.LeftLabeling := fun _ => a0
  rcases affineProjectionOuter_listValue_one_of_singletonLeftLists
      G hRight labU with
    ⟨LU, LV, hLU, hLV, hvalue⟩
  have h := hListSound LU LV hLU hLV
  rw [hvalue] at h
  exact h

end AffineProjectionOuter

/--
Public obstruction name for the ordinary projection route: ordinary projection soundness has the
inverse-right alphabet floor.
-/
theorem affineProjectionOuter_ordinarySound_floor
    {q D : ℕ} [NeZero q] (G : AffineProjectionOuter q D)
    [Nonempty (G.U × Fin D)]
    [Nonempty (AffineLabelSpace q G.a)]
    [Nonempty (AffineLabelSpace q G.b)] :
    ∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
      (1 / (Fintype.card (AffineLabelSpace q G.b) : ℝ)) ≤ G.value labU labV := by
  exact G.value_ge_inv_rightAlphabet

/--
Full ordinary-labeling hitting cannot close a constant budget when the explainer density pays a
right-alphabet factor and ordinary soundness has the random-right-labeling floor.
-/
theorem fullLabelingExplainerBudget_obstruction
    {A SigmaV : Type*}
    [Fintype A] [Fintype SigmaV]
    [Nonempty A] [Nonempty SigmaV]
    {η s γ : ℝ}
    (hη0 : 0 < η)
    (hη1 : η ≤ 1)
    (hSoundFloor :
      1 / (Fintype.card SigmaV : ℝ) ≤ s)
    (hγ : γ < 1)
    (N : ℕ)
    (hN :
      (Fintype.card A : ℝ) *
        (Fintype.card SigmaV : ℝ) / η ≤ (N : ℝ)) :
    ¬ ((N : ℝ) * s ≤ γ) := by
  intro hbudget
  have hSigma_ne : (Fintype.card SigmaV : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card SigmaV ≠ 0)
  have hN_nonneg : 0 ≤ (N : ℝ) := by positivity
  have hinv_nonneg : 0 ≤ 1 / (Fintype.card SigmaV : ℝ) := by positivity
  have hmul :
      ((Fintype.card A : ℝ) * (Fintype.card SigmaV : ℝ) / η) *
          (1 / (Fintype.card SigmaV : ℝ))
        ≤ (N : ℝ) * s := by
    exact mul_le_mul hN hSoundFloor hinv_nonneg hN_nonneg
  have hcancel :
      ((Fintype.card A : ℝ) * (Fintype.card SigmaV : ℝ) / η) *
          (1 / (Fintype.card SigmaV : ℝ))
        =
      (Fintype.card A : ℝ) / η := by
    field_simp [hSigma_ne]
  rw [hcancel] at hmul
  have hA_ge_one : (1 : ℝ) ≤ Fintype.card A := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance : 0 < Fintype.card A)
  have hone_le_A_div_eta : (1 : ℝ) ≤ (Fintype.card A : ℝ) / η := by
    rw [le_div_iff₀ hη0]
    nlinarith
  have hone_le_Ns : (1 : ℝ) ≤ (N : ℝ) * s := le_trans hone_le_A_div_eta hmul
  have hone_le_gamma : (1 : ℝ) ≤ γ := le_trans hone_le_Ns hbudget
  linarith

/--
Public obstruction name for the ordinary projection route: the single-incidence
explainer-density budget cannot beat a constant when ordinary soundness only supplies the
projection-game floor.
-/
theorem singleIncidenceExplainerBudget_obstruction
    {A SigmaV : Type*}
    [Fintype A] [Fintype SigmaV]
    [Nonempty A] [Nonempty SigmaV]
    {η s γ : ℝ}
    (hη0 : 0 < η)
    (hη1 : η ≤ 1)
    (hSoundFloor :
      1 / (Fintype.card SigmaV : ℝ) ≤ s)
    (hγ : γ < 1)
    (N : ℕ)
    (hN :
      (Fintype.card A : ℝ) *
        (Fintype.card SigmaV : ℝ) / η ≤ (N : ℝ)) :
    ¬ ((N : ℝ) * s ≤ γ) := by
  exact fullLabelingExplainerBudget_obstruction hη0 hη1 hSoundFloor hγ N hN

end

end UniqueGames.ConstantRegime
