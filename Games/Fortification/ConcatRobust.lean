import Games.Fortification.IncidenceKernel
import Games.Fortification.Descend

/-!
# Fortifiers imply robustness for a concatenated game

This file proves Theorem 1.6 of Bhangale, Saptharishi, Varma, Venkat (BSVV), *On Fortification of
Projection Games* (arXiv:1504.05556): concatenating a game on a bi-regular graph with two
`(δ, ε, ε)`-fortifiers gives a `(δ, 4ε + ε²)`-robust game (`isRobust_concatGame`).

It combines three results of this component:

* `Games.Fortification.value_rectLaw_le_of_fortifiers`: two `(δ, ε, ε)`-fortifiers make the law
  that a large rectangle induces on the constraints of `G` worth at most `val(G) + 4ε + ε²`;
* `Games.Fortification.Incidence.card_filter_rev_mem`: the double count restricted to `S`, which
  identifies the induced law with the law (3.1) of BSVV;
* `Games.Fortification.value_ge_of_index_weights`: a strategy of the restricted game descends to a
  randomized strategy of `G`, even though its law on reverse indices depends on the question.
-/

namespace Games.Fortification

open Games
open scoped BigOperators
open Probability

noncomputable section

variable {W X Y Z A B Sl₁ Sl₂ I₁ I₂ : Type*}
variable [Fintype W] [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B]
variable [Fintype Sl₁] [Fintype Sl₂] [Fintype I₁] [Fintype I₂]
variable [DecidableEq W] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
variable [DecidableEq Sl₁] [DecidableEq Sl₂] [DecidableEq I₁] [DecidableEq I₂]
variable [Nonempty I₁] [Nonempty I₂] [Nonempty Sl₁] [Nonempty Sl₂]
variable [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]

/-! ## The hidden-edge sum of a concatenated game restricted to a rectangle -/

omit [DecidableEq W] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq I₁]
  [DecidableEq I₂] [Nonempty Sl₁] [Nonempty Sl₂] [Nonempty X] [Nonempty Y] [Nonempty A]
  [Nonempty B] in
/-- The concatenated game's edge mass, split into the `G`-edge and the two reverse indices. -/
theorem q_concatGame_apply (G : Game X Y A B) (H₁ : Incidence W X Sl₁ I₁)
    (H₂ : Incidence Z Y Sl₂ I₂) (ω : (X × Y) × (I₁ × I₂)) :
    (((concatGame G H₁ H₂).q.p ω : NNReal) : ℝ) =
      1 / (Fintype.card (I₁ × I₂) : ℝ) * (G.q.p ω.1 : ℝ) := by
  have hprod : ((concatGame G H₁ H₂).q.p ω : NNReal) =
      G.q.p ω.1 * (FDist.uniform (I₁ × I₂)).p ω.2 :=
    FDist.prod_apply G.q (FDist.uniform (I₁ × I₂)) ω
  rw [hprod, FDist.uniform_apply]
  push_cast
  ring

omit [DecidableEq W] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Nonempty X] [Nonempty Y]
  [Nonempty A] [Nonempty B] in
omit [Nonempty Sl₁] [Nonempty Sl₂] in
/-- **The edge sum of the concatenated game inside a rectangle.**

Each hidden edge's mass factors as `(1/|I₁×I₂|)·q(x,y)` times the two rectangle indicators on the
reverse indices *separately*.  That product form is what makes the descent possible. -/
theorem prob_concat_rect_and (G : Game X Y A B) (H₁ : Incidence W X Sl₁ I₁)
    (H₂ : Incidence Z Y Sl₂ I₂) (S : Finset W) (T : Finset Z)
    (R₁ : X → Finset I₁) (R₂ : Y → Finset I₂)
    (hR₁ : ∀ x r, r ∈ R₁ x ↔ (H₁.rev x r).1 ∈ S)
    (hR₂ : ∀ y r, r ∈ R₂ y ↔ (H₂.rev y r).1 ∈ T)
    (F : X → Y → I₁ → I₂ → Prop) [∀ x y r₁ r₂, Decidable (F x y r₁ r₂)] :
    (concatGame G H₁ H₂).q.prob
        (fun ω => (concatGame G H₁ H₂).rectEvent S T ω ∧ F ω.1.1 ω.1.2 ω.2.1 ω.2.2) =
      ∑ x, ∑ y, ∑ r₁, ∑ r₂,
        (1 / (Fintype.card (I₁ × I₂) : ℝ) * (G.q.p (x, y) : ℝ)) *
          (if r₁ ∈ R₁ x then (1 : ℝ) else 0) * (if r₂ ∈ R₂ y then (1 : ℝ) else 0) *
          (if F x y r₁ r₂ then (1 : ℝ) else 0) := by
  classical
  rw [FDist.prob_eq_sum]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
  have hp := q_concatGame_apply G H₁ H₂ ((x, y), (r₁, r₂))
  have hrect : (concatGame G H₁ H₂).rectEvent S T ((x, y), (r₁, r₂)) ↔
      ((H₁.rev x r₁).1 ∈ S ∧ (H₂.rev y r₂).1 ∈ T) := Iff.rfl
  by_cases h1 : (H₁.rev x r₁).1 ∈ S
  · by_cases h2 : (H₂.rev y r₂).1 ∈ T
    · by_cases h3 : F x y r₁ r₂
      · have hcond : (concatGame G H₁ H₂).rectEvent S T ((x, y), (r₁, r₂)) ∧ F x y r₁ r₂ :=
          ⟨hrect.mpr ⟨h1, h2⟩, h3⟩
        rw [ite_eq_left hcond, hp]
        rw [ite_eq_left ((hR₁ x r₁).mpr h1), ite_eq_left ((hR₂ y r₂).mpr h2), ite_eq_left h3]
        ring
      · have hcond : ¬ ((concatGame G H₁ H₂).rectEvent S T ((x, y), (r₁, r₂)) ∧ F x y r₁ r₂) :=
          fun hc => h3 hc.2
        rw [ite_eq_right hcond, ite_eq_right h3]
        ring
    · have hcond : ¬ ((concatGame G H₁ H₂).rectEvent S T ((x, y), (r₁, r₂)) ∧ F x y r₁ r₂) :=
        fun hc => h2 (hrect.mp hc.1).2
      have hmem : ¬ (r₂ ∈ R₂ y) := fun hc => h2 ((hR₂ y r₂).mp hc)
      rw [ite_eq_right hcond, ite_eq_right hmem]
      ring
  · have hcond : ¬ ((concatGame G H₁ H₂).rectEvent S T ((x, y), (r₁, r₂)) ∧ F x y r₁ r₂) :=
      fun hc => h1 (hrect.mp hc.1).1
    have hmem : ¬ (r₁ ∈ R₁ x) := fun hc => h1 ((hR₁ x r₁).mp hc)
    rw [ite_eq_right hcond, ite_eq_right hmem]
    ring

/-! ## BSVV Theorem 1.6 -/

/-- **The value of the concatenated game restricted to a `δ`-large rectangle** is at most
`val(G) + 4ε + ε²`. This is the main step of BSVV Theorem 1.6:

1. *(Equation (3.1).)* The verifier's hidden edge is `((x, y), (r₁, r₂))` drawn from `G.q ⊗ unif`
   conditioned on `rev x r₁ ∈ S` and `rev y r₂ ∈ T`. Because these two conditions are indicators
   of the two reverse indices separately, the mass factors, and the double count
   `Incidence.card_filter_rev_mem` turns the number of admissible `r₁` into `|S|·|Sl₁|·μ_S(x)`.
   So the `(x, y)`-weight is a fixed constant `D` times `μ_S(x)·μ_T(y)·step(x, y)`, which is
   `Gk.rectLaw μ_S μ_T` up to the normalization `⟪Gμ_S, μ_T⟫`.
2. *(Descent.)* Conditioned on `(x, y)` the two indices are independent and depend only on `x`,
   resp. `y`, so `value_ge_of_index_weights` bounds the win mass by `⟪Gμ_S, μ_T⟫·D` times the
   value of `G` played against `rectLaw`, and the rectangle's mass is exactly `⟪Gμ_S, μ_T⟫·D`.
3. *(Analysis.)* `value_rectLaw_le_of_fortifiers` bounds that value by `val(G) + 4ε + ε²`. -/
theorem value_onRect_concatGame_le
    (G : Game X Y A B) (H₁ : Incidence W X Sl₁ I₁) (H₂ : Incidence Z Y Sl₂ I₂)
    (hp₁ : H₁.IsProper) (hp₂ : H₂.IsProper)
    (Gk : WalkKernel X Y) (hq : G.q = Gk.unifLaw)
    {δ eps : ℝ} (heps : 0 ≤ eps) (hsmall : eps < 1)
    (hK₁ : IsFortifier (H₁.kernel hp₁) δ eps eps)
    (hK₂ : IsFortifier (H₂.kernel hp₂) δ eps eps)
    (S : Finset W) (T : Finset Z)
    (h : (concatGame G H₁ H₂).rectMassNNReal S T ≠ 0)
    (hlarge : Game.IsLargeRect (X := W) (Y := Z) δ S T) :
    ((concatGame G H₁ H₂).onRect S T h).value ≤ G.value + (4 * eps + eps ^ 2) := by
  classical
  set E := concatGame G H₁ H₂ with hE
  set K₁ := H₁.kernel hp₁ with hK₁def
  set K₂ := H₂.kernel hp₂ with hK₂def
  set μS := K₁.fromSet S with hμS
  set μT := K₂.fromSet T with hμT
  -- The rectangle carries mass, so neither side is empty.
  have hSne : S.Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    refine h ?_
    unfold EGame.rectMassNNReal
    rw [E.q.probNNReal_congr (F := fun _ : (X × Y) × (I₁ × I₂) => False) ?_]
    · exact FDist.probNNReal_of_false E.q
    · intro ω
      constructor
      · rintro ⟨h1, -⟩
        rw [hcon] at h1
        simp at h1
      · exact False.elim
  have hTne : T.Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    refine h ?_
    unfold EGame.rectMassNNReal
    rw [E.q.probNNReal_congr (F := fun _ : (X × Y) × (I₁ × I₂) => False) ?_]
    · exact FDist.probNNReal_of_false E.q
    · intro ω
      constructor
      · rintro ⟨-, h2⟩
        rw [hcon] at h2
        simp at h2
      · exact False.elim
  -- Largeness of `S` and `T`, in the form required by `IsFortifier`.
  have hWpos : (0 : ℝ) < (Fintype.card W : ℝ) := by
    have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨hSne.choose⟩
    exact_mod_cast hpos
  have hZcard : (0 : ℝ) < (Fintype.card Z : ℝ) := by
    have hpos : 0 < Fintype.card Z := Fintype.card_pos_iff.mpr ⟨hTne.choose⟩
    exact_mod_cast hpos
  have hSd : δ * (Fintype.card W : ℝ) ≤ (S.card : ℝ) := by
    have hd : ((S.dens : NNRat) : ℝ) = (S.card : ℝ) / (Fintype.card W : ℝ) := by
      rw [Finset.dens]
      push_cast
      ring
    have h1 := hlarge.1
    rw [hd] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 hWpos.le
    rwa [div_mul_cancel₀ _ (ne_of_gt hWpos)] at h2
  have hTd : δ * (Fintype.card Z : ℝ) ≤ (T.card : ℝ) := by
    have hd : ((T.dens : NNRat) : ℝ) = (T.card : ℝ) / (Fintype.card Z : ℝ) := by
      rw [Finset.dens]
      push_cast
      ring
    have h1 := hlarge.2
    rw [hd] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 hZcard.le
    rwa [div_mul_cancel₀ _ (ne_of_gt hZcard)] at h2
  have hipos : 0 < Gk.ipPush μS μT :=
    ipPush_fromSet_pos Gk K₁ K₂ heps hsmall hK₁ hK₂ hSne hTne hSd hTd
  have hine : Gk.ipPush μS μT ≠ 0 := ne_of_gt hipos
  -- The law (3.1) of BSVV, as an `FDist`.
  have hpq : ∀ (x : X) (y : Y),
      ((Gk.rectLaw μS μT (fun x => K₁.fromSet_nonneg S x) (fun y => K₂.fromSet_nonneg T y)
        hipos).p (x, y) : ℝ) = Gk.rectEdge μS μT x y := by
    intro x y
    simp only [WalkKernel.rectLaw, fdistOfNonneg_apply]
  set π' : FDist (X × Y) :=
    Gk.rectLaw μS μT (fun x => K₁.fromSet_nonneg S x) (fun y => K₂.fromSet_nonneg T y) hipos
    with hπ'
  -- Step 3: the analytic bound.
  have h3 : (Game.mk π' G.accept).value ≤ G.value + (4 * eps + eps ^ 2) := by
    have hmain := value_rectLaw_le_of_fortifiers Gk K₁ K₂ G.accept heps hsmall hK₁ hK₂
      hSne hTne hSd hTd
    have hGeq : (Game.mk Gk.unifLaw G.accept) = G := by rw [← hq]
    rw [hGeq] at hmain
    exact hmain
  -- Steps 1 and 2.
  have h12 : (E.onRect S T h).value ≤ (Game.mk π' G.accept).value := by
    refine EGame.value_le_of_forall_strategy _ ?_
    intro τ
    set f : X → I₁ → A := fun x r₁ => τ.1 (H₁.rev x r₁).1 (H₁.rev x r₁).2 with hf
    set g : Y → I₂ → B := fun y r₂ => τ.2 (H₂.rev y r₂).1 (H₂.rev y r₂).2 with hg
    set R₁ : X → Finset I₁ := fun x => Finset.univ.filter fun i => (H₁.rev x i).1 ∈ S with hR₁def
    set R₂ : Y → Finset I₂ := fun y => Finset.univ.filter fun i => (H₂.rev y i).1 ∈ T with hR₂def
    have hR₁ : ∀ x r, r ∈ R₁ x ↔ (H₁.rev x r).1 ∈ S := by
      intro x r; rw [hR₁def]; simp
    have hR₂ : ∀ y r, r ∈ R₂ y ↔ (H₂.rev y r).1 ∈ T := by
      intro y r; rw [hR₂def]; simp
    set N : ℝ := (Fintype.card (I₁ × I₂) : ℝ) with hN
    set D : ℝ := 1 / N * (1 / (Fintype.card X : ℝ)) *
      ((S.card : ℝ) * (Fintype.card Sl₁ : ℝ)) * ((T.card : ℝ) * (Fintype.card Sl₂ : ℝ)) with hD
    -- The `(x, y)`-weight of the sub-game, up to the constant `D`.
    have hm : ∀ (x : X) (y : Y),
        1 / N * (G.q.p (x, y) : ℝ) * ((R₁ x).card : ℝ) * ((R₂ y).card : ℝ) =
          D * (μS x * μT y * Gk.step x y) := by
      intro x y
      have hqxy : (G.q.p (x, y) : ℝ) = Gk.step x y / (Fintype.card X : ℝ) := by
        rw [hq]
        simp only [WalkKernel.unifLaw, fdistOfNonneg_apply]
        rfl
      have hc₁ : ((R₁ x).card : ℝ) = (S.card : ℝ) * (Fintype.card Sl₁ : ℝ) * μS x := by
        rw [hR₁def, hμS, hK₁def]
        exact H₁.card_filter_rev_mem hp₁ S x
      have hc₂ : ((R₂ y).card : ℝ) = (T.card : ℝ) * (Fintype.card Sl₂ : ℝ) * μT y := by
        rw [hR₂def, hμT, hK₂def]
        exact H₂.card_filter_rev_mem hp₂ T y
      rw [hqxy, hc₁, hc₂, hD]
      field_simp
    -- `μ_S(x)·μ_T(y)·step(x,y)` is `⟪Gμ_S, μ_T⟫` times the mass of the law (3.1).
    have hpi : ∀ (x : X) (y : Y),
        μS x * μT y * Gk.step x y = Gk.ipPush μS μT * (π'.p (x, y) : ℝ) := by
      intro x y
      rw [hπ', hpq x y, WalkKernel.rectEdge]
      field_simp
    -- The mass of the rectangle.
    have hZ : E.rectMass S T = D * Gk.ipPush μS μT := by
      have hprob : E.rectMass S T =
          E.q.prob (fun ω => E.rectEvent S T ω ∧
            (fun _ _ _ _ => True) ω.1.1 ω.1.2 ω.2.1 ω.2.2) :=
        FDist.prob_congr E.q (fun ω => ⟨fun hc => ⟨hc, trivial⟩, fun hc => hc.1⟩)
      rw [hprob, hE, prob_concat_rect_and G H₁ H₂ S T R₁ R₂ hR₁ hR₂ (fun _ _ _ _ => True)]
      have hTrue : (if (True : Prop) then (1 : ℝ) else 0) = 1 := by simp
      have hin : ∀ (x : X) (y : Y),
          (∑ r₁, ∑ r₂, (1 / N * (G.q.p (x, y) : ℝ)) *
              (if r₁ ∈ R₁ x then (1 : ℝ) else 0) * (if r₂ ∈ R₂ y then (1 : ℝ) else 0) *
              (if (True : Prop) then (1 : ℝ) else 0)) = D * (μS x * μT y * Gk.step x y) := by
        intro x y
        rw [sum_indicator_pair (R₁ x) (R₂ y) (1 / N * (G.q.p (x, y) : ℝ))
          (fun _ _ => (if (True : Prop) then (1 : ℝ) else 0))]
        have hone : (∑ r₁, ∑ r₂, unifWeight (R₁ x) r₁ * unifWeight (R₂ y) r₂ *
            (if (True : Prop) then (1 : ℝ) else 0)) = 1 := by
          rw [hTrue]
          simp only [mul_one]
          rw [← Finset.sum_mul_sum, sum_unifWeight, sum_unifWeight, mul_one]
        rw [hone, mul_one, ← hm x y]
      rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hin x y]
      have hpull : (∑ x, ∑ y, D * (μS x * μT y * Gk.step x y)) =
          D * ∑ x, ∑ y, (μS x * μT y * Gk.step x y) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      rw [hpull, Gk.sum_sum_mul_step μS μT]
    -- The win mass.
    have hW : E.q.prob (fun ω => E.rectEvent S T ω ∧
          E.accept ω (τ.1 (E.left ω)) (τ.2 (E.right ω))) =
        D * Gk.ipPush μS μT *
          (∑ x, ∑ y, (π'.p (x, y) : ℝ) *
            ∑ r₁, ∑ r₂, unifWeight (R₁ x) r₁ * unifWeight (R₂ y) r₂ *
              (if G.accept x y (f x r₁) (g y r₂) then (1 : ℝ) else 0)) := by
      have hprob : E.q.prob (fun ω => E.rectEvent S T ω ∧
            E.accept ω (τ.1 (E.left ω)) (τ.2 (E.right ω))) =
          E.q.prob (fun ω => E.rectEvent S T ω ∧
            (fun x y r₁ r₂ => G.accept x y (f x r₁) (g y r₂)) ω.1.1 ω.1.2 ω.2.1 ω.2.2) :=
        FDist.prob_congr E.q (fun ω => Iff.rfl)
      rw [hprob, hE, prob_concat_rect_and G H₁ H₂ S T R₁ R₂ hR₁ hR₂
        (fun x y r₁ r₂ => G.accept x y (f x r₁) (g y r₂))]
      have hterm : ∀ (x : X) (y : Y),
          (∑ r₁, ∑ r₂, (1 / N * (G.q.p (x, y) : ℝ)) *
              (if r₁ ∈ R₁ x then (1 : ℝ) else 0) * (if r₂ ∈ R₂ y then (1 : ℝ) else 0) *
              (if G.accept x y (f x r₁) (g y r₂) then (1 : ℝ) else 0)) =
            D * Gk.ipPush μS μT * ((π'.p (x, y) : ℝ) *
              ∑ r₁, ∑ r₂, unifWeight (R₁ x) r₁ * unifWeight (R₂ y) r₂ *
                (if G.accept x y (f x r₁) (g y r₂) then (1 : ℝ) else 0)) := by
        intro x y
        rw [sum_indicator_pair (R₁ x) (R₂ y) (1 / N * (G.q.p (x, y) : ℝ))
          (fun r₁ r₂ => if G.accept x y (f x r₁) (g y r₂) then (1 : ℝ) else 0)]
        rw [hm x y, hpi x y]
        ring
      rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hterm x y]
      have hpull : (∑ x, ∑ y, D * Gk.ipPush μS μT * ((π'.p (x, y) : ℝ) *
            ∑ r₁, ∑ r₂, unifWeight (R₁ x) r₁ * unifWeight (R₂ y) r₂ *
              (if G.accept x y (f x r₁) (g y r₂) then (1 : ℝ) else 0))) =
          D * Gk.ipPush μS μT * ∑ x, ∑ y, ((π'.p (x, y) : ℝ) *
            ∑ r₁, ∑ r₂, unifWeight (R₁ x) r₁ * unifWeight (R₂ y) r₂ *
              (if G.accept x y (f x r₁) (g y r₂) then (1 : ℝ) else 0)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      rw [hpull]
    -- The descent bound.
    have hVle : (∑ x, ∑ y, (π'.p (x, y) : ℝ) *
        ∑ r₁, ∑ r₂, unifWeight (R₁ x) r₁ * unifWeight (R₂ y) r₂ *
          (if G.accept x y (f x r₁) (g y r₂) then (1 : ℝ) else 0)) ≤
        (Game.mk π' G.accept).value :=
      value_ge_of_index_weights (Game.mk π' G.accept)
        (fun x => unifWeight (R₁ x)) (fun y => unifWeight (R₂ y))
        (fun x r => unifWeight_nonneg (R₁ x) r) (fun y r => unifWeight_nonneg (R₂ y) r)
        (fun x => sum_unifWeight (R₁ x)) (fun y => sum_unifWeight (R₂ y)) f g
    have hZpos : 0 < E.rectMass S T := (E.rectMass_pos_iff S T).mpr h
    have hcancel : ∀ (a b : ℝ), a ≠ 0 → a * b / a = b := by
      intro a b ha
      field_simp
    rw [EGame.winProb_onRect, hW, hZ]
    rw [hZ] at hZpos
    rw [hcancel _ _ (ne_of_gt hZpos)]
    exact hVle
  linarith

/-- **BSVV Theorem 1.6** (fortifiers imply robustness).

Concatenating a two-prover game on a bi-regular graph with two `(δ, ε, ε)`-fortifiers, for
`0 ≤ ε < 1`, produces a `(δ, 4ε + ε²)`-robust game. -/
theorem isRobust_concatGame
    (G : Game X Y A B) (H₁ : Incidence W X Sl₁ I₁) (H₂ : Incidence Z Y Sl₂ I₂)
    (hp₁ : H₁.IsProper) (hp₂ : H₂.IsProper)
    (Gk : WalkKernel X Y) (hq : G.q = Gk.unifLaw)
    {δ eps : ℝ} (heps : 0 ≤ eps) (hsmall : eps < 1)
    (hK₁ : IsFortifier (H₁.kernel hp₁) δ eps eps)
    (hK₂ : IsFortifier (H₂.kernel hp₂) δ eps eps) :
    (concatGame G H₁ H₂).IsRobust δ (4 * eps + eps ^ 2) := by
  intro S T h hlarge
  rw [value_concatGame G H₁ H₂]
  exact value_onRect_concatGame_le G H₁ H₂ hp₁ hp₂ Gk hq heps hsmall hK₁ hK₂ S T h hlarge

end

end Games.Fortification
