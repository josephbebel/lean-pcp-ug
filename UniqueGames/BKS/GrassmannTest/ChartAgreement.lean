import UniqueGames.BKS.Chart.PairOrbit
import UniqueGames.BKS.Shortcode.Uniquifying
import UniqueGames.KMS.Grassmann.Agreement

/-!
# Random coordinates turn Grassmann edge agreement into shortcode acceptance

This is the random-basis step of the section “Shortcode Test vs Grassmann Test” of
Barak–Kothari–Steurer (BKS), *Small-set expansion in shortcode graph and the 2-to-2 conjecture*,
used by `UniqueGames.BKS.mainHypothesis`.

The starting quantity is the indicator that a Grassmann assignment (in the sense of
Dinur–Khot–Kindler–Minzer–Safra) agrees on an ordered adjacent Grassmann pair, averaged first
over an ambient coordinate automorphism and then over a nondegenerate shortcode sample `(M,a,b)`.
The end quantity is the uniform ordered-edge agreement average.  The passage between them
is the transitive action of `GL(V)` on ordered adjacent pairs (`avg_adjacentPairMap`),
followed by exchanging the two finite averages.  The resulting bound,
`quarter_edgeAgreement_le_avg_acc_chartLabeling`, says that the shortcode acceptance of the
chart labeling, averaged over coordinate automorphisms, is at least a quarter of the edge
agreement.
-/

noncomputable section

namespace UniqueGames.BKS

open Boolean Boolean Boolean
open UniqueGames.DKKMS

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V]

/-- Agreement of a Grassmann assignment on an ordered adjacent pair. -/
def edgeAgreement {ell : ℕ} (F : Assignment ell V)
    (p : AdjacentPair ell V) : ℝ :=
  agreeOn F
    ((p.1.1 : Submodule F2 V) ⊓ (p.1.2 : Submodule F2 V))
    p.1.1 p.1.2

omit [Finite V] in
/-- Transporting the assignment and the edge by inverse coordinate changes
preserves their agreement indicator. -/
theorem edgeAgreement_assignmentCongr {ell : ℕ}
    (e : V ≃ₗ[F2] V) (F : Assignment ell V) (p : AdjacentPair ell V) :
    edgeAgreement (KMS.assignmentCongr e F) p =
      edgeAgreement F (adjacentPairMap e.symm p) := by
  classical
  simp [edgeAgreement, DKKMS.agreeOn, KMS.assignmentCongr, adjacentPairMap]
  apply if_congr
  · constructor
    · intro h
      ext x
      rcases x.2.1 with ⟨x₁, hx₁, hmap₁⟩
      rcases x.2.2 with ⟨x₂, hx₂, hmap₂⟩
      have he₁ : e x.1 = x₁ := by
        calc
          e x.1 = e (e.symm x₁) := congrArg e hmap₁.symm
          _ = x₁ := e.apply_symm_apply x₁
      have he₂ : e x.1 = x₂ := by
        calc
          e x.1 = e (e.symm x₂) := congrArg e hmap₂.symm
          _ = x₂ := e.apply_symm_apply x₂
      have hx₁' : e x.1 ∈ (p.1.1 : Submodule F2 V) := he₁.symm ▸ hx₁
      have hx₂' : e x.1 ∈ (p.1.2 : Submodule F2 V) := he₂.symm ▸ hx₂
      have hxEq := LinearMap.congr_fun h
        ⟨e x.1, show e x.1 ∈
          (p.1.1 : Submodule F2 V) ⊓ (p.1.2 : Submodule F2 V) from ⟨hx₁', hx₂'⟩⟩
      convert hxEq using 1
      · change F ((Grassmann.grVertexCongr e.symm ell) p.1.1) _ =
          F ((Grassmann.grVertexCongr e.symm ell) p.1.1) _
        apply congrArg (F ((Grassmann.grVertexCongr e.symm ell) p.1.1))
        apply Subtype.ext
        change x.1 = e.symm (e x.1)
        exact (e.symm_apply_apply x.1).symm
      · change F ((Grassmann.grVertexCongr e.symm ell) p.1.2) _ =
          F ((Grassmann.grVertexCongr e.symm ell) p.1.2) _
        apply congrArg (F ((Grassmann.grVertexCongr e.symm ell) p.1.2))
        apply Subtype.ext
        change x.1 = e.symm (e x.1)
        exact (e.symm_apply_apply x.1).symm
    · intro h
      ext x
      have hx₁ : e.symm x.1 ∈
          Submodule.map e.symm.toLinearMap (p.1.1 : Submodule F2 V) :=
        ⟨x.1, x.2.1, rfl⟩
      have hx₂ : e.symm x.1 ∈
          Submodule.map e.symm.toLinearMap (p.1.2 : Submodule F2 V) :=
        ⟨x.1, x.2.2, rfl⟩
      have hxEq := LinearMap.congr_fun h
        ⟨e.symm x.1, show e.symm x.1 ∈
          Submodule.map e.symm.toLinearMap (p.1.1 : Submodule F2 V) ⊓
            Submodule.map e.symm.toLinearMap (p.1.2 : Submodule F2 V) from
          ⟨hx₁, hx₂⟩⟩
      convert hxEq using 1
      · change F ((Grassmann.grVertexCongr e.symm ell) p.1.1) _ =
          F ((Grassmann.grVertexCongr e.symm ell) p.1.1) _
        rfl
      · change F ((Grassmann.grVertexCongr e.symm ell) p.1.2) _ =
          F ((Grassmann.grVertexCongr e.symm ell) p.1.2) _
        rfl
  · rfl
  · rfl

/-- Averaging the transported agreement of one fixed edge over all coordinate
automorphisms is exactly the uniform ordered-edge agreement. -/
theorem avg_edgeAgreement_assignmentCongr {ell : ℕ}
    (F : Assignment ell V) (p : AdjacentPair ell V) :
    Probability.avg (fun e : V ≃ₗ[F2] V =>
      edgeAgreement (KMS.assignmentCongr e F) p) =
        Probability.avg (edgeAgreement F) := by
  let E : (V ≃ₗ[F2] V) ≃ (V ≃ₗ[F2] V) :=
    { toFun := LinearEquiv.symm
      invFun := LinearEquiv.symm
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    Probability.avg (fun e : V ≃ₗ[F2] V =>
        edgeAgreement (KMS.assignmentCongr e F) p) =
      Probability.avg (fun e : V ≃ₗ[F2] V =>
        edgeAgreement F (adjacentPairMap e.symm p)) := by
          apply Probability.avg_eq_of_const
          exact fun e => edgeAgreement_assignmentCongr e F p
    _ = Probability.avg (fun e : V ≃ₗ[F2] V =>
        edgeAgreement F (adjacentPairMap e p)) :=
      Probability.avg_equiv E
        (fun e : V ≃ₗ[F2] V => edgeAgreement F (adjacentPairMap e p))
    _ = Probability.avg (edgeAgreement F) :=
      avg_adjacentPairMap p (edgeAgreement F)

/-- A nondegenerate shortcode sample, viewed as its ordered
Grassmann edge in the standard graph chart. -/
def shortcodeAdjacentPair {ell m : ℕ} (M : Mat ell m)
    (a : Fin ell → F2) (b : Fin m → F2) (ha : a ≠ 0) (hb : b ≠ 0) :
    AdjacentPair ell (ChartAmbient ell m) :=
  ⟨(graphVertex M, graphVertex (step M a b)),
    graphVertex_step_finrank_inf M a b ha hb⟩

open Boolean
open Classical in
/-- On a nondegenerate sample, the shortcode acceptance indicator is exactly
the assignment's agreement indicator on the corresponding Grassmann edge. -/
theorem acceptsPair_chartLabeling_indicator_eq_edgeAgreement
    {ell m : ℕ} (F : Assignment ell (ChartAmbient ell m))
    (M : Mat ell m) (a : Fin ell → F2) (b : Fin m → F2)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (if AcceptsPair (chartLabeling F) M a b then (1 : ℝ) else 0) =
      edgeAgreement F (shortcodeAdjacentPair M a b ha hb) := by
  classical
  have hiff : AcceptsPair (chartLabeling F) M a b ↔
      edgeAgreement F (shortcodeAdjacentPair M a b ha hb) = 1 := by
    simpa [edgeAgreement, shortcodeAdjacentPair, graphVertex] using
      acceptsPair_chartLabeling_iff_agreeOn_eq_one F M a b hb
  by_cases hacc : AcceptsPair (chartLabeling F) M a b
  · rw [ite_eq_left hacc, (hiff.mp hacc)]
  · rw [ite_eq_right hacc]
    have hne : edgeAgreement F (shortcodeAdjacentPair M a b ha hb) ≠ 1 := by
      exact fun h => hacc (hiff.mpr h)
    unfold edgeAgreement DKKMS.agreeOn at hne ⊢
    split <;> simp_all

open Boolean
open Classical in
/-- **Averaged random-chart law.**  The average over shortcode samples `(M, a, b)` of the uniform
ordered-edge agreement, restricted to nondegenerate samples (`a ≠ 0` and `b ≠ 0`), is at most the
shortcode acceptance of the chart labeling averaged over coordinate automorphisms.  On each
nondegenerate sample the two averages agree; degenerate samples contribute `0` on the left. -/
theorem avg_nondegenerate_edgeAgreement_le_avg_acc_chartLabeling
    {ell m : ℕ} (F : Assignment ell (ChartAmbient ell m)) :
    Probability.avg (fun s : Sample ell m =>
        if s.2.1 ≠ 0 ∧ s.2.2 ≠ 0 then
          Probability.avg (edgeAgreement F)
        else 0) ≤
      Probability.avg (fun e : ChartAmbient ell m ≃ₗ[F2] ChartAmbient ell m =>
        acc (chartLabeling (KMS.assignmentCongr e F))) := by
  unfold acc
  rw [Probability.avg_avg_comm]
  apply Probability.avg_le_avg
  rintro ⟨M, a, b⟩
  change (if a ≠ 0 ∧ b ≠ 0 then Probability.avg (edgeAgreement F) else 0) ≤
    Probability.avg (fun e : ChartAmbient ell m ≃ₗ[F2] ChartAmbient ell m =>
      if AcceptsPair (chartLabeling (KMS.assignmentCongr e F)) M a b then
        (1 : ℝ)
      else 0)
  by_cases hnondeg : a ≠ 0 ∧ b ≠ 0
  · rw [ite_eq_left hnondeg]
    let p := shortcodeAdjacentPair M a b hnondeg.1 hnondeg.2
    calc
      Probability.avg (edgeAgreement F) =
          Probability.avg (fun e : ChartAmbient ell m ≃ₗ[F2] ChartAmbient ell m =>
            edgeAgreement (KMS.assignmentCongr e F) p) :=
        (avg_edgeAgreement_assignmentCongr F p).symm
      _ ≤ Probability.avg (fun e : ChartAmbient ell m ≃ₗ[F2] ChartAmbient ell m =>
          if AcceptsPair (chartLabeling (KMS.assignmentCongr e F)) M a b then
            (1 : ℝ)
          else 0) := by
        apply le_of_eq
        apply Probability.avg_eq_of_const
        intro e
        exact (acceptsPair_chartLabeling_indicator_eq_edgeAgreement
          (KMS.assignmentCongr e F) M a b hnondeg.1 hnondeg.2).symm
  · rw [ite_eq_right hnondeg]
    exact Probability.avg_nonneg fun e => by positivity

open Boolean
open Classical in
/-- **BKS random-coordinate acceptance bound.**  If both matrix dimensions are positive, the
shortcode acceptance of the chart labeling of the transported assignment, averaged over all
coordinate automorphisms, is at least one quarter of the uniform ordered-edge agreement.  The
factor `1/4` comes from the subevent in which one fixed coordinate of each rank-one direction
equals one. -/
theorem quarter_edgeAgreement_le_avg_acc_chartLabeling
    {ell m : ℕ} (hell : 0 < ell) (hm : 0 < m)
    (F : Assignment ell (ChartAmbient ell m)) :
    (1 / 4) * Probability.avg (edgeAgreement F) ≤
      Probability.avg (fun e : ChartAmbient ell m ≃ₗ[F2] ChartAmbient ell m =>
        acc (chartLabeling (KMS.assignmentCongr e F))) := by
  let i : Fin ell := ⟨0, hell⟩
  let j : Fin m := ⟨0, hm⟩
  let c : ℝ := Probability.avg (edgeAgreement F)
  have hi : (Pi.single i 1 : Fin ell → F2) ≠ 0 := by
    intro h
    have := congrFun h i
    simp [i] at this
  have hj : (Pi.single j 1 : Fin m → F2) ≠ 0 := by
    intro h
    have := congrFun h j
    simp [j] at this
  let : Nonempty (AdjacentPair ell (ChartAmbient ell m)) :=
    ⟨shortcodeAdjacentPair (0 : Mat ell m)
      (Pi.single i 1) (Pi.single j 1) hi hj⟩
  have hc : 0 ≤ c := by
    apply Probability.avg_nonneg
    intro p
    exact agreeOn_nonneg F
      ((p.1.1 : Submodule F2 (ChartAmbient ell m)) ⊓
        (p.1.2 : Submodule F2 (ChartAmbient ell m))) p.1.1 p.1.2
  have hhalfA : Probability.avg (fun a : Fin ell → F2 =>
      if a i = 1 then (1 : ℝ) else 0) = 1 / 2 := by
    simpa only [single_one_dotProduct] using
      (avg_dotIndicator_eq_half hi (1 : F2))
  have hhalfB : Probability.avg (fun b : Fin m → F2 =>
      if b j = 1 then (1 : ℝ) else 0) = 1 / 2 := by
    simpa only [single_one_dotProduct] using
      (avg_dotIndicator_eq_half hj (1 : F2))
  have hscaledA (d : ℝ) : Probability.avg (fun a : Fin ell → F2 =>
      if a i = 1 then d else 0) = d / 2 := by
    calc
      Probability.avg (fun a : Fin ell → F2 => if a i = 1 then d else 0) =
          Probability.avg (fun a : Fin ell → F2 =>
            d * (if a i = 1 then (1 : ℝ) else 0)) := by
        apply Probability.avg_eq_of_const
        intro a
        split <;> simp_all
      _ = d * Probability.avg (fun a : Fin ell → F2 =>
          if a i = 1 then (1 : ℝ) else 0) := by
        exact Probability.avg_mul_left d
          (fun a : Fin ell → F2 => if a i = 1 then (1 : ℝ) else 0)
      _ = d / 2 := by rw [hhalfA]; ring
  have hscaledB (d : ℝ) : Probability.avg (fun b : Fin m → F2 =>
      if b j = 1 then d else 0) = d / 2 := by
    calc
      Probability.avg (fun b : Fin m → F2 => if b j = 1 then d else 0) =
          Probability.avg (fun b : Fin m → F2 =>
            d * (if b j = 1 then (1 : ℝ) else 0)) := by
        apply Probability.avg_eq_of_const
        intro b
        split <;> simp_all
      _ = d * Probability.avg (fun b : Fin m → F2 =>
          if b j = 1 then (1 : ℝ) else 0) := by
        exact Probability.avg_mul_left d
          (fun b : Fin m → F2 => if b j = 1 then (1 : ℝ) else 0)
      _ = d / 2 := by rw [hhalfB]; ring
  have hdirection : Probability.avg (fun d : (Fin ell → F2) × (Fin m → F2) =>
      if d.1 i = 1 ∧ d.2 j = 1 then c else 0) = c / 4 := by
    calc
      Probability.avg (fun d : (Fin ell → F2) × (Fin m → F2) =>
          if d.1 i = 1 ∧ d.2 j = 1 then c else 0) =
          Probability.avg (fun a : Fin ell → F2 =>
            Probability.avg (fun b : Fin m → F2 =>
              if a i = 1 ∧ b j = 1 then c else 0)) := by
        simpa only using (Probability.avg_prod_eq_avg_avg
          (f := fun a : Fin ell → F2 => fun b : Fin m → F2 =>
            if a i = 1 ∧ b j = 1 then c else 0))
      Probability.avg (fun a : Fin ell → F2 =>
          Probability.avg (fun b : Fin m → F2 =>
            if a i = 1 ∧ b j = 1 then c else 0)) =
          Probability.avg (fun a : Fin ell → F2 =>
            if a i = 1 then c / 2 else 0) := by
        apply Probability.avg_eq_of_const
        intro a
        by_cases ha : a i = 1
        · simp only [ha, true_and, ite_true]
          exact hscaledB c
        · simp [ha, Probability.avg_const]
      _ = c / 4 := by rw [hscaledA]; ring
  have hsample : Probability.avg (fun s : Sample ell m =>
      if s.2.1 i = 1 ∧ s.2.2 j = 1 then c else 0) = c / 4 := by
    calc
      Probability.avg (fun s : Sample ell m =>
          if s.2.1 i = 1 ∧ s.2.2 j = 1 then c else 0) =
          Probability.avg (fun _M : Mat ell m =>
            Probability.avg (fun d : (Fin ell → F2) × (Fin m → F2) =>
              if d.1 i = 1 ∧ d.2 j = 1 then c else 0)) := by
        simpa only using (Probability.avg_prod_eq_avg_avg
          (f := fun _M : Mat ell m =>
            fun d : (Fin ell → F2) × (Fin m → F2) =>
              if d.1 i = 1 ∧ d.2 j = 1 then c else 0))
      Probability.avg (fun _M : Mat ell m =>
          Probability.avg (fun d : (Fin ell → F2) × (Fin m → F2) =>
            if d.1 i = 1 ∧ d.2 j = 1 then c else 0)) =
          Probability.avg (fun _M : Mat ell m => c / 4) := by
        apply Probability.avg_eq_of_const
        intro _M
        exact hdirection
      _ = c / 4 := Probability.avg_const (c / 4)
  have hsubevent : Probability.avg (fun s : Sample ell m =>
      if s.2.1 i = 1 ∧ s.2.2 j = 1 then c else 0) ≤
      Probability.avg (fun s : Sample ell m =>
        if s.2.1 ≠ 0 ∧ s.2.2 ≠ 0 then c else 0) := by
    apply Probability.avg_le_avg
    rintro ⟨M, a, b⟩
    by_cases hab : a i = 1 ∧ b j = 1
    · have ha : a ≠ 0 := by
        intro h
        have := congrFun h i
        simp_all
      have hb : b ≠ 0 := by
        intro h
        have := congrFun h j
        simp_all
      simp [hab, ha, hb]
    · rw [ite_eq_right hab]
      split
      · exact hc
      · norm_num
  have hquarter : (1 / 4) * c ≤ Probability.avg (fun s : Sample ell m =>
      if s.2.1 ≠ 0 ∧ s.2.2 ≠ 0 then c else 0) := by
    rw [hsample] at hsubevent
    convert hsubevent using 1; ring
  change (1 / 4) * c ≤ _
  exact hquarter.trans (avg_nondegenerate_edgeAgreement_le_avg_acc_chartLabeling F)

end UniqueGames.BKS
