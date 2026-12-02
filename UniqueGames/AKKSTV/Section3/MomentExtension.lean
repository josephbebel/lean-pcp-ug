import UniqueGames.AKKSTV.Section3.ShiftSymmetrization

/-!
# Moment relaxations and the cut value `z_r` (AKKSTV Section 3)

Figure 2 of Arora–Khot–Kolla–Steurer–Tulsiani–Vishnoi (AKKSTV), *Unique Games on Expanding
Constraint Graphs are Easy*, is a cut relaxation over moment vectors indexed by sets of at most
`r` vertices (`MomentVectors`).  Its value `cutMomentValue` (the paper's `z_r`) is the infimum of
edge energy over pair energy, over finite-dimensional Euclidean realizations with positive pair
energy.  Appendix A.1 pulls a moment solution of the unique game (indexed by sets of vertex–label
pairs) back along the graph of a labeling (`selectedMoments`).  This gives the variational
inequality for the shift-invariant profile (`selectedMoments_profile_energy`) and, with
Lemma 3.1 and Lemma 2.1, the rounding bound `theorem_3_2_roundedValue_ge` for shift-invariant
solutions.
-/

namespace UniqueGames.AKKSTV

open SDP
open scoped BigOperators InnerProductSpace

noncomputable section

variable {A V Lab H : Type*} [DecidableEq A] [DecidableEq V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Feasible solutions of the `r`-round moment relaxation over a ground set `A` (the constraints
of Figure 2): a vector `x_I` for every set `I` of at most `r` elements, whose Gram entries
`⟪x_I, x_J⟫` depend only on `I ∪ J`, with `‖x_∅‖² = 1`. -/
structure MomentVectors (A : Type*) [DecidableEq A] (r : ℕ) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  vec : {I : Finset A // I.card ≤ r} → H
  union_inner : ∀ I J I' J', I.val ∪ J.val = I'.val ∪ J'.val →
    ⟪vec I, vec J⟫_ℝ = ⟪vec I', vec J'⟫_ℝ
  empty_norm : ‖vec ⟨∅, by simp⟩‖ ^ 2 = 1

/-- Appendix A.1's construction `x_I = y_{φ(I)}`, where `φ(I) = {(u, Λ u) | u ∈ I}` is the graph
of the labeling `Λ` restricted to `I`. -/
def selectedMoments [DecidableEq Lab] {r : ℕ} (Y : MomentVectors (V × Lab) r H) (Λ : V → Lab) :
    MomentVectors V r H where
  vec I := Y.vec ⟨I.val.image (fun u => (u, Λ u)), (Finset.card_image_le).trans I.property⟩
  union_inner I J I' J' h := by
    apply Y.union_inner
    change I.val.image _ ∪ J.val.image _ = I'.val.image _ ∪ J'.val.image _
    rw [← Finset.image_union, ← Finset.image_union, h]
  empty_norm := by
    simp only [Finset.image_empty]
    exact Y.empty_norm

/-- The selected moment family extends the chosen singleton vectors. -/
theorem selectedMoments_singleton [DecidableEq Lab] {r : ℕ} (hr : 1 ≤ r)
    (Y : MomentVectors (V × Lab) r H) (Λ : V → Lab) (u : V) :
    (selectedMoments Y Λ).vec ⟨{u}, by simp [hr]⟩ =
      Y.vec ⟨{(u, Λ u)}, by simp [hr]⟩ := by
  simp [selectedMoments]

/-- Every moment family over a finite ground set has a realization in a finite-dimensional
Euclidean space with the same Gram entries. -/
theorem MomentVectors.exists_euclidean [Fintype A] {r : ℕ} (X : MomentVectors A r H) :
    ∃ d : ℕ, ∃ Y : MomentVectors A r (EuclideanSpace ℝ (Fin d)),
      ∀ I J, ⟪Y.vec I, Y.vec J⟫_ℝ = ⟪X.vec I, X.vec J⟫_ℝ := by
  classical
  obtain ⟨d, c, hc⟩ := exists_coords X.vec
  have hinner (I J) :
      ⟪(WithLp.toLp 2 (c I) : EuclideanSpace ℝ (Fin d)), WithLp.toLp 2 (c J)⟫_ℝ =
        ⟪X.vec I, X.vec J⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    convert hc I J using 1
    unfold ip
    apply Finset.sum_congr rfl
    intro i _
    ring
  let Y : MomentVectors A r (EuclideanSpace ℝ (Fin d)) :=
    { vec := fun I => WithLp.toLp 2 (c I)
      union_inner := fun I J I' J' h => by
        rw [hinner, hinner]
        exact X.union_inner I J I' J' h
      empty_norm := by
        rw [← real_inner_self_eq_norm_sq, hinner, real_inner_self_eq_norm_sq]
        exact X.empty_norm }
  exact ⟨d, Y, hinner⟩

variable [Fintype V] [Fintype Lab]

/-- The average of `‖x_{u} − x_{v}‖²` over uniform independent pairs of vertices: the denominator
of Figure 2's ratio. -/
def MomentVectors.pairEnergy {r : ℕ} (X : MomentVectors V r H) (hr : 1 ≤ r) : ℝ :=
  (∑ u : V, ∑ v : V, ‖X.vec ⟨{u}, by simp [hr]⟩ -
    X.vec ⟨{v}, by simp [hr]⟩‖ ^ 2) /
      ((Fintype.card V : ℝ) * (Fintype.card V : ℝ))

/-- The average of `‖x_{u} − x_{v}‖²` over the edge distribution: the numerator of Figure 2's
ratio. -/
def MomentVectors.edgeEnergy {r : ℕ} (X : MomentVectors V r H)
    (U : UGInstance V Lab) (hr : 1 ≤ r) : ℝ :=
  ∑ e : V × V, (U.edges.p e : ℝ) *
    ‖X.vec ⟨{e.1}, by simp [hr]⟩ - X.vec ⟨{e.2}, by simp [hr]⟩‖ ^ 2

/-- The value `z_r` of Figure 2's relaxation: the infimum of `edgeEnergy / pairEnergy` over moment
families in finite-dimensional Euclidean spaces with positive pair energy.  Restricting to such
realizations loses nothing, by `MomentVectors.exists_euclidean`. -/
def cutMomentValue (U : UGInstance V Lab) (r : ℕ) (hr : 1 ≤ r) : ℝ :=
  sInf {q : ℝ | ∃ d : ℕ, ∃ X : MomentVectors V r (EuclideanSpace ℝ (Fin d)),
    0 < X.pairEnergy hr ∧ q = X.edgeEnergy U hr / X.pairEnergy hr}

/-- Every moment family, in any inner-product space, satisfies
`z_r · pairEnergy ≤ edgeEnergy`, including when its pair energy is zero. -/
theorem cutMomentValue_mul_pairEnergy_le (U : UGInstance V Lab) {r : ℕ}
    (hr : 1 ≤ r) (X : MomentVectors V r H) :
    cutMomentValue U r hr * X.pairEnergy hr ≤ X.edgeEnergy U hr := by
  have hpair : 0 ≤ X.pairEnergy hr := by
    unfold MomentVectors.pairEnergy
    positivity
  have hedge : 0 ≤ X.edgeEnergy U hr := by
    unfold MomentVectors.edgeEnergy
    positivity
  by_cases hp : 0 < X.pairEnergy hr
  · obtain ⟨d, Y, hgram⟩ := X.exists_euclidean
    have hdist (I J) : ‖Y.vec I - Y.vec J‖ ^ 2 = ‖X.vec I - X.vec J‖ ^ 2 := by
      simp only [norm_sub_sq_real]
      simp only [← real_inner_self_eq_norm_sq, hgram]
    have hpairEq : Y.pairEnergy hr = X.pairEnergy hr := by
      simp only [MomentVectors.pairEnergy, hdist]
    have hedgeEq : Y.edgeEnergy U hr = X.edgeEnergy U hr := by
      simp only [MomentVectors.edgeEnergy, hdist]
    have hbelow : BddBelow {q : ℝ | ∃ d : ℕ,
        ∃ Z : MomentVectors V r (EuclideanSpace ℝ (Fin d)),
          0 < Z.pairEnergy hr ∧ q = Z.edgeEnergy U hr / Z.pairEnergy hr} := by
      refine ⟨0, ?_⟩
      rintro q ⟨d, Z, hZ, rfl⟩
      apply div_nonneg _ hZ.le
      unfold MomentVectors.edgeEnergy
      positivity
    apply (le_div_iff₀ hp).mp
    unfold cutMomentValue
    apply csInf_le hbelow
    refine ⟨d, Y, ?_, ?_⟩
    · rw [hpairEq]
      exact hp
    · rw [hpairEq, hedgeEq]
  · have hz : X.pairEnergy hr = 0 := le_antisymm (le_of_not_gt hp) hpair
    rw [hz, mul_zero]
    exact hedge

/-- Appendix A.1's energy inequality for the selected profile: if the singleton vectors of `Y`
are those of `L`, the profile `Z = shiftInvariantProfile L Λ` satisfies
`z_r · E_{u,v} ‖Z_u − Z_v‖² ≤ E_{(u,v) ∈ E} ‖Z_u − Z_v‖²`.  Both averages are `k` times those of
`selectedMoments Y Λ`, because of the `√k` normalization of `Z`. -/
theorem selectedMoments_profile_energy {k r : ℕ} [NeZero k] (hr : 1 ≤ r)
    (U : UGInstance V (ZMod k)) (L : VectorLabeling V (ZMod k) H)
    (Y : MomentVectors (V × ZMod k) r H)
    (hsingle : ∀ u i, Y.vec ⟨{(u, i)}, by simp [hr]⟩ = L.vec u i)
    (Λ : V → ZMod k) :
    cutMomentValue U r hr *
      ((∑ u : V, ∑ v : V, ‖shiftInvariantProfile L Λ u -
        shiftInvariantProfile L Λ v‖ ^ 2) /
          ((Fintype.card V : ℝ) * (Fintype.card V : ℝ))) ≤
      ∑ e : V × V, (U.edges.p e : ℝ) *
        ‖shiftInvariantProfile L Λ e.1 - shiftInvariantProfile L Λ e.2‖ ^ 2 := by
  let X := selectedMoments Y Λ
  have hsingleX (u : V) : X.vec ⟨{u}, by simp [hr]⟩ = L.vec u (Λ u) := by
    rw [selectedMoments_singleton hr, hsingle]
  have hscale (u v : V) :
      ‖shiftInvariantProfile L Λ u - shiftInvariantProfile L Λ v‖ ^ 2 =
        (k : ℝ) * ‖L.vec u (Λ u) - L.vec v (Λ v)‖ ^ 2 := by
    unfold shiftInvariantProfile
    rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (Nat.cast_nonneg k)]
  have hpair :
      ((∑ u : V, ∑ v : V, ‖shiftInvariantProfile L Λ u -
        shiftInvariantProfile L Λ v‖ ^ 2) /
          ((Fintype.card V : ℝ) * (Fintype.card V : ℝ))) =
      (k : ℝ) * X.pairEnergy hr := by
    simp only [MomentVectors.pairEnergy, hsingleX, hscale, ← Finset.mul_sum]
    ring
  have hedge :
      (∑ e : V × V, (U.edges.p e : ℝ) *
        ‖shiftInvariantProfile L Λ e.1 - shiftInvariantProfile L Λ e.2‖ ^ 2) =
      (k : ℝ) * X.edgeEnergy U hr := by
    simp only [MomentVectors.edgeEnergy, hsingleX, hscale, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [hpair, hedge, ← mul_left_comm]
  exact mul_le_mul_of_nonneg_left (cutMomentValue_mul_pairEnergy_le U hr X)
    (Nat.cast_nonneg k)

/-- The rounding bound behind Theorem 3.2 for a shift-invariant solution, with the cut value
`z_r > 0` in place of the spectral gap: on a regular translation game, a labeling `Λ` of value
`1 − ε` gives `1 − 3η − 6(η + 2ε)/z_r ≤ roundedValue L`.  Shift invariance of `L` is a
hypothesis here; `theorem_3_2_symmetrized_roundedValue_ge` removes it. -/
theorem theorem_3_2_roundedValue_ge {k r : ℕ} [NeZero k] [Nonempty V] (hr : 1 ≤ r)
    (U : UGInstance V (ZMod k)) (L : VectorLabeling V (ZMod k) H)
    (Y : MomentVectors (V × ZMod k) r H)
    (hsingle : ∀ u i, Y.vec ⟨{(u, i)}, by simp [hr]⟩ = L.vec u i)
    (hshift : IsShiftInvariant L) (hgame : IsTranslationGame U)
    (hreg : HasUniformVertexMarginals U) (hz : 0 < cutMomentValue U r hr)
    (Λ : V → ZMod k) {ε : ℝ} (hvalue : U.value Λ = 1 - ε) :
    1 - 3 * U.sdpDefect L -
      6 * (U.sdpDefect L + 2 * ε) / cutMomentValue U r hr ≤ U.roundedValue L := by
  obtain ⟨hrho, henergy⟩ := lemma_3_1 U L hshift hgame Λ hvalue
  have hprofile := selectedMoments_profile_energy hr U L Y hsingle Λ
  let A := ((∑ u : V, ∑ v : V, ‖shiftInvariantProfile L Λ u -
    shiftInvariantProfile L Λ v‖ ^ 2) /
      ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)))
  have hsum : (∑ u : V, ∑ v : V, L.rho u v) ≤
      (∑ u : V, ∑ v : V, ‖shiftInvariantProfile L Λ u -
        shiftInvariantProfile L Λ v‖ ^ 2) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun v _ => hrho u v
  have hglobal : globalRho L ≤ A / 2 := calc
    _ ≤ ((∑ u : V, ∑ v : V, ‖shiftInvariantProfile L Λ u -
        shiftInvariantProfile L Λ v‖ ^ 2) / 2) /
        ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) :=
      div_le_div_of_nonneg_right hsum (by positivity)
    _ = A / 2 := by dsimp [A]; ring
  have hedge : (∑ e : V × V, (U.edges.p e : ℝ) *
      ‖shiftInvariantProfile L Λ e.1 - shiftInvariantProfile L Λ e.2‖ ^ 2) / 2 ≤
      U.sdpDefect L + 2 * ε := by
    rw [Finset.sum_div]
    simp only [mul_div_assoc]
    exact henergy
  have hρ : globalRho L ≤ (U.sdpDefect L + 2 * ε) / cutMomentValue U r hr := by
    apply (le_div_iff₀ hz).mpr
    have hmul := mul_le_mul_of_nonneg_left hglobal hz.le
    change cutMomentValue U r hr * A ≤ _ at hprofile
    nlinarith only [hmul, hprofile, hedge]
  have hround := U.lemma_2_1_of_regular L hreg
  have hscaled := mul_le_mul_of_nonneg_left hρ (show (0 : ℝ) ≤ 6 by norm_num)
  rw [← mul_div_assoc] at hscaled
  linarith only [hround, hscaled]

end
end UniqueGames.AKKSTV
