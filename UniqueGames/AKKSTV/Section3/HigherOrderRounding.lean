import UniqueGames.AKKSTV.Section3.MomentSymmetrization

/-!
# AKKSTV Theorem 3.2: rounding with the higher-order cut relaxation

Theorem 3.2 of Arora–Khot–Kolla–Steurer–Tulsiani–Vishnoi (AKKSTV), *Unique Games on Expanding
Constraint Graphs are Easy*, concerns Γ-Max-2-Lin instances (unique games over `ZMod k` whose
constraints commute with label shifts, `IsTranslationGame`) on regular constraint graphs.  If the
instance has optimum at least `1 − ε`, and a vector solution with defect at most `ε` is the
singleton part of a feasible `r`-round moment solution, then the rounding of the
shift-symmetrized solution has value at least `1 − 24ε / z_r`, where `z_r = cutMomentValue` is the
value of the cut relaxation of Figure 2.  This file proves `z_r ≤ 2` on regular instances (with a
singleton cut, `cutMomentValue_le_two`) and assembles `theorem_3_2`.  Solving the SDP and running
time are not modeled.
-/

namespace UniqueGames.AKKSTV

open SDP
open scoped BigOperators InnerProductSpace

noncomputable section

variable {V Lab : Type*} [Fintype V] [Fintype Lab]

/-- The optimum of a unique-game instance is attained by some labeling. -/
theorem UGInstance.exists_labeling_eq_opt [DecidableEq Lab] [Nonempty Lab]
    (U : UGInstance V Lab) : ∃ Λ : V → Lab, U.value Λ = U.opt := by
  classical
  have hmem : U.opt ∈ (Finset.univ : Finset (V → Lab)).image U.value := by
    unfold UGInstance.opt
    exact Finset.max'_mem ((Finset.univ : Finset (V → Lab)).image U.value)
      (Finset.image_nonempty.mpr Finset.univ_nonempty)
  obtain ⟨Λ, _, hΛ⟩ := Finset.mem_image.mp hmem
  exact ⟨Λ, hΛ⟩

variable [DecidableEq V]

/-- The `{0, 1}` moment solution of a cut `S`: the scalar moment of a set `I` is `1` if `I ⊆ S`
and `0` otherwise. -/
def cutMoments (S : Finset V) (r : ℕ) : MomentVectors V r ℝ where
  vec I := if I.val ⊆ S then 1 else 0
  union_inner I J I' J' h := by
    have heq : (I.val ⊆ S ∧ J.val ⊆ S) ↔ (I'.val ⊆ S ∧ J'.val ⊆ S) := by
      rw [← Finset.union_subset_iff, ← Finset.union_subset_iff, h]
    simp only [RCLike.inner_apply, conj_trivial]
    split_ifs <;> simp_all
  empty_norm := by simp

/-- The pair energy of the singleton cut `{a}` is `2(n − 1)/n²`, where `n = card V`. -/
theorem singletonCut_pairEnergy (a : V) {r : ℕ} (hr : 1 ≤ r) :
    (cutMoments {a} r).pairEnergy hr =
      2 * ((Fintype.card V : ℝ) - 1) /
        ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) := by
  have hdist (u v : V) :
      ‖(if u = a then (1 : ℝ) else 0) - (if v = a then (1 : ℝ) else 0)‖ ^ 2 =
        (if u = a then (1 : ℝ) else 0) + (if v = a then (1 : ℝ) else 0) -
          2 * (if u = a then (1 : ℝ) else 0) * (if v = a then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  unfold MomentVectors.pairEnergy
  simp only [cutMoments, Finset.singleton_subset_iff, Finset.mem_singleton, hdist]
  congr 1
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp
  ring

/-- On a regular instance the edge energy of the singleton cut `{a}` is at most `2/n`. -/
theorem singletonCut_edgeEnergy_le (U : UGInstance V Lab)
    (hreg : HasUniformVertexMarginals U) (a : V) {r : ℕ} (hr : 1 ≤ r) :
    (cutMoments {a} r).edgeEnergy U hr ≤ 2 / (Fintype.card V : ℝ) := by
  have hpoint (u v : V) :
      ‖(if u = a then (1 : ℝ) else 0) - (if v = a then (1 : ℝ) else 0)‖ ^ 2 ≤
        (if u = a then (1 : ℝ) else 0) + (if v = a then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  unfold MomentVectors.edgeEnergy
  simp only [cutMoments, Finset.singleton_subset_iff, Finset.mem_singleton]
  calc
    _ ≤ ∑ e : V × V, (U.edges.p e : ℝ) *
        ((if e.1 = a then (1 : ℝ) else 0) + (if e.2 = a then (1 : ℝ) else 0)) := by
      apply Finset.sum_le_sum
      intro e _
      exact mul_le_mul_of_nonneg_left (hpoint e.1 e.2) (by positivity)
    _ = 2 / (Fintype.card V : ℝ) := by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [hreg.left (fun u => if u = a then 1 else 0),
        hreg.right (fun u => if u = a then 1 else 0)]
      simp
      ring

/-- On a regular instance `z_r = cutMomentValue U r ≤ 2`, witnessed by a singleton cut.  When `V`
has one element no family has positive pair energy, and the infimum is `sInf ∅ = 0`. -/
theorem cutMomentValue_le_two [Nonempty V] (U : UGInstance V Lab)
    (hreg : HasUniformVertexMarginals U) {r : ℕ} (hr : 1 ≤ r) :
    cutMomentValue U r hr ≤ 2 := by
  classical
  cases subsingleton_or_nontrivial V with
  | inl hV =>
    have hpair (d : ℕ) (X : MomentVectors V r (EuclideanSpace ℝ (Fin d))) :
        X.pairEnergy hr = 0 := by
      unfold MomentVectors.pairEnergy
      have heq (u v : V) : X.vec ⟨{u}, by simp [hr]⟩ = X.vec ⟨{v}, by simp [hr]⟩ := by
        rw [Subsingleton.elim u v]
      have hdist (u v : V) : ‖X.vec ⟨{u}, by simp [hr]⟩ -
          X.vec ⟨{v}, by simp [hr]⟩‖ ^ 2 = 0 := by
        rw [heq u v, sub_self]
        norm_num
      simp only [hdist, Finset.sum_const_zero, zero_div]
    have hempty : {q : ℝ | ∃ d : ℕ, ∃ X : MomentVectors V r (EuclideanSpace ℝ (Fin d)),
        0 < X.pairEnergy hr ∧ q = X.edgeEnergy U hr / X.pairEnergy hr} = ∅ := by
      ext q
      simp only [hpair, lt_self_iff_false, false_and, exists_false, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false]
    simp [cutMomentValue, hempty]
  | inr hV =>
    let a : V := Classical.choice (inferInstance : Nonempty V)
    have hn : (2 : ℝ) ≤ Fintype.card V := by
      exact_mod_cast Fintype.one_lt_card
    have hnpos : (0 : ℝ) < Fintype.card V := by linarith
    have hb := cutMomentValue_mul_pairEnergy_le U hr (cutMoments {a} r)
    have he := singletonCut_edgeEnergy_le U hreg a hr
    rw [singletonCut_pairEnergy a hr] at hb
    have hratio : cutMomentValue U r hr *
        (2 * ((Fintype.card V : ℝ) - 1) /
          ((Fintype.card V : ℝ) * (Fintype.card V : ℝ))) ≤
        2 / (Fintype.card V : ℝ) := hb.trans he
    have hc := (mul_le_mul_iff_of_pos_right (mul_pos hnpos hnpos)).mpr hratio
    have hclear :
        cutMomentValue U r hr * (2 * ((Fintype.card V : ℝ) - 1)) ≤
          2 * (Fintype.card V : ℝ) := by
      field_simp at hc
      nlinarith only [hc]
    have hden : 0 < (Fintype.card V : ℝ) - 1 := by linarith
    nlinarith only [hclear, hn, hden]

/-- **Theorem 3.2 of AKKSTV**, for a given feasible solution.  Let `U` be a regular translation
game over `ZMod k` with `z_r = cutMomentValue U r > 0` and optimum at least `1 − ε`, and let `L` be
a vector solution with defect at most `ε` whose singleton vectors are those of a moment solution
`Y`.  Then the rounding of the shift-symmetrized solution `shiftSymmetrized L` has expected value
at least `1 − 24ε / z_r`, and some labeling has value at least `1 − 24ε / z_r`. -/
theorem theorem_3_2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {k r : ℕ} [NeZero k] [Nonempty V] (hr : 1 ≤ r)
    (U : UGInstance V (ZMod k)) (L : VectorLabeling V (ZMod k) H)
    (Y : MomentVectors (V × ZMod k) r H)
    (hsingle : ∀ u i, Y.vec ⟨{(u, i)}, by simp [hr]⟩ = L.vec u i)
    (hgame : IsTranslationGame U) (hreg : HasUniformVertexMarginals U)
    (hz : 0 < cutMomentValue U r hr) {ε : ℝ}
    (hopt : 1 - ε ≤ U.opt) (hdefect : U.sdpDefect L ≤ ε) :
    (1 - 24 * ε / cutMomentValue U r hr ≤ U.roundedValue (shiftSymmetrized L)) ∧
      ∃ Λout : V → ZMod k, 1 - 24 * ε / cutMomentValue U r hr ≤ U.value Λout := by
  classical
  obtain ⟨Λ, hΛ⟩ := U.exists_labeling_eq_opt
  have hvalue : U.value Λ = 1 - (1 - U.value Λ) := by ring
  have hraw := theorem_3_2_symmetrized_roundedValue_ge hr U L Y hsingle
    hgame hreg hz Λ hvalue
  have hdelta : 1 - U.value Λ ≤ ε := by
    rw [hΛ]
    linarith only [hopt]
  have heta := U.sdpDefect_nonneg L
  have hprod := mul_le_mul_of_nonneg_left (cutMomentValue_le_two U hreg hr) heta
  have hnum : 3 * U.sdpDefect L * cutMomentValue U r hr +
      6 * (U.sdpDefect L + 2 * (1 - U.value Λ)) ≤ 24 * ε := by
    nlinarith only [hprod, hdefect, hdelta]
  have hdiv := div_le_div_of_nonneg_right hnum hz.le
  have heq : (3 * U.sdpDefect L * cutMomentValue U r hr +
      6 * (U.sdpDefect L + 2 * (1 - U.value Λ))) / cutMomentValue U r hr =
      3 * U.sdpDefect L +
        6 * (U.sdpDefect L + 2 * (1 - U.value Λ)) / cutMomentValue U r hr := by
    simp [add_div, hz.ne']
  rw [heq] at hdiv
  have hround : 1 - 24 * ε / cutMomentValue U r hr ≤
      U.roundedValue (shiftSymmetrized L) := by
    linarith only [hraw, hdiv]
  obtain ⟨Λout, hout⟩ := U.exists_labeling_ge_roundedValue (shiftSymmetrized L)
  exact ⟨hround, Λout, hround.trans hout⟩

end
end UniqueGames.AKKSTV
