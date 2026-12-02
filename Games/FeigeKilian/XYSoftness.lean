import Games.FeigeKilian.CleverOrientation

/-!
# Feige--Kilian: `XY`-softness of the orientation game

The `XY`-softness of Feige--Kilian consists of two statements, `X`-softness and `Y`-softness: a
partial strategy fixed on any small set of one prover's questions extends to a perfect strategy on
any small set of question pairs. `YSoftExtension` is the form used by the clever-verifier theorem.
This file defines the `X` analogue and proves that the orientation game on a regular graph whose
small sets expand is `X`-soft, hence `XY`-soft (Lemma 15).
-/

namespace Games.FeigeKilian

noncomputable section

section

open Classical

/-- `X`-softness at size `t`: for every set `C_X` of at most `t` left questions there is a partial
answer `f` on `C_X` such that every subset `C ⊆ S` of at most `t` question pairs is won by some full
strategy agreeing with `f` on `C_X`. This is the left-prover analogue of `YSoftExtension`. -/
def XSoftExtension
    {X Y A B : Type*} [DecidableEq X] [DecidableEq Y]
    (S : Finset (X × Y)) (accept : X → Y → A → B → Prop) (t : ℕ) : Prop :=
  ∀ C_X : Finset X, C_X.card ≤ t →
    ∃ f : C_X → A,
      ∀ C : Finset (X × Y), C ⊆ S → C.card ≤ t →
        ∃ σ : (X → A) × (Y → B),
          (∀ x : C_X, σ.1 x.1 = f x) ∧
            ∀ p ∈ C, accept p.1 p.2 (σ.1 p.1) (σ.2 p.2)

/-- The finite conjunction of the two asymmetric softness properties (the paper's `XY`-softness). -/
def XYSoftExtension
    {X Y A B : Type*} [DecidableEq X] [DecidableEq Y]
    (S : Finset (X × Y)) (accept : X → Y → A → B → Prop) (t : ℕ) : Prop :=
  XSoftExtension S accept t ∧ YSoftExtension S accept t

/-- If `H` is `δ`-regular, `k > 0`, `7t < 2m` and every set of at most `m` vertices has edge
expansion at least `δ - k/4`, then every set `S` of edges of `H` (as ordered pairs) is `X`-soft at
size `t` for the orientation acceptance predicate. -/
theorem feigeKilian_orientation_x_soft_extension_to_xSoftExtension
    {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [LinearOrder V]
    (δ k m t : ℕ)
    (hreg : H.IsRegularOfDegree δ) (hk : 0 < k)
    (hsize : 7 * t < 2 * m)
    (hexpand : ∀ Q : Finset V, Q.card ≤ m → edgeExpansionAtLeast H δ k Q)
    (S : Finset (V × V))
    (hS : ∀ ⦃p : V × V⦄, p ∈ S → H.Adj p.1 p.2) :
    XSoftExtension S (orientationPairAccept H k) t := by
  intro C_X hCX
  have hsize' : 3 * t + 4 * t < 2 * m := by omega
  obtain ⟨oA, _hoA, _hfeedA, hExt⟩ :=
    feigeKilian_orientation_y_soft_extension H δ k m t t hreg hk hsize' hexpand
      C_X hCX
  refine ⟨fun x => oA x, ?_⟩
  intro C hCsub hCcard
  let D : Finset H.Dart :=
    C.attach.image (fun p : {p : V × V // p ∈ C} =>
      ⟨p.1, hS (hCsub p.2)⟩)
  have hDcard : D.card ≤ t := by
    calc
      D.card ≤ C.attach.card := Finset.card_image_le
      _ = C.card := by simp
      _ ≤ t := hCcard
  obtain ⟨o, _ho, hagree, hwin⟩ := hExt D hDcard
  refine ⟨(fun x => o x, fun y => o y), ?_, ?_⟩
  · intro x
    funext z
    exact hagree (Or.inl x.property)
  · intro p hp
    let e : H.Dart := ⟨p, hS (hCsub hp)⟩
    have heD : e ∈ D := by
      apply Finset.mem_image.mpr
      refine ⟨⟨p, hp⟩, Finset.mem_attach C ⟨p, hp⟩, ?_⟩
      rfl
    have hw := hwin e heD
    simpa [orientationPairAccept, orientationWins, e] using hw

/-- Lemma 15 of Feige--Kilian, `X` direction: under the expansion hypothesis with `7t < 2m`, the
orientation game support is `X`-soft at size `t`. -/
theorem feigeKilian_orientation_game_x_soft_of_expansion_range
    {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [LinearOrder V] [Nonempty H.Dart]
    (d k m t : ℕ) (hreg : H.IsRegularOfDegree d) (hk : 0 < k)
    (hsize : 7 * t < 2 * m)
    (hexpand : ∀ Q : Finset V, Q.card ≤ m → edgeExpansionAtLeast H d k Q) :
    XSoftExtension (orientationGameSupport H) (orientationPairAccept H k) t := by
  apply feigeKilian_orientation_x_soft_extension_to_xSoftExtension
    H d k m t hreg hk hsize hexpand (orientationGameSupport H)
  intro p hp
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
  exact e.adj

/-- Lemma 15 of Feige--Kilian: under the expansion hypothesis with `7t < 2m`, the orientation game
support is `XY`-soft at size `t`. -/
theorem feigeKilian_orientation_game_xy_soft_of_expansion_range
    {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [LinearOrder V] [Nonempty H.Dart]
    (d k m t : ℕ) (hreg : H.IsRegularOfDegree d) (hk : 0 < k)
    (hsize : 7 * t < 2 * m)
    (hexpand : ∀ Q : Finset V, Q.card ≤ m → edgeExpansionAtLeast H d k Q) :
    XYSoftExtension (orientationGameSupport H) (orientationPairAccept H k) t := by
  exact ⟨feigeKilian_orientation_game_x_soft_of_expansion_range
      H d k m t hreg hk hsize hexpand,
    feigeKilian_orientation_game_y_soft_of_expansion_range
      H d k m t hreg hk hsize hexpand⟩

end

end

end Games.FeigeKilian
