import Games.FeigeKilian.Orientation
import Games.FeigeKilian.CleverVerifier

/-!
# Feige–Kilian: the orientation game is `Y`-soft

Feige–Kilian, *Impossibility results for recycling random bits in two-prover proof systems*.
The orientation game on a regular graph `H` asks each prover for an orientation bit on the
edges at a vertex; a vertex is *fed* when at most `k` of its incident edges point away from it.
The orientation peeling theorem (`feigeKilian_orientation_y_soft_extension`) is stated for finite
sets of darts of `H`, while the clever-verifier theorems of Section 4 use finite sets of question
pairs and the predicate `YSoftExtension`. This file translates between the two formulations,
proves Lemma 15 (the orientation game on a small-set edge expander is `Y`-soft) on the support
`orientationGameSupport H`, and instantiates the Section 4 results on that game.
-/

namespace Games.FeigeKilian

noncomputable section

section
open Probability

open Classical

/-- The acceptance predicate of the orientation game on the question pair `(x, y)`: both answers
feed their vertex (`orientationFed H k`), and the two answers orient the edge `xy` consistently
(`a y = !b x`). -/
def orientationPairAccept
    {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    (k : ℕ) (x y : V) (a b : V → Bool) : Prop :=
  orientationFed H k x a ∧
    orientationFed H k y b ∧
      a y = Bool.not (b x)

/--
Orientation peeling gives `Y`-softness. If `H` is `δ`-regular and every vertex set of size at
most `m` satisfies `edgeExpansionAtLeast H δ k`, with `7t < 2m`, then for every finite set `S`
of adjacent pairs, `YSoftExtension S (orientationPairAccept H k) t` holds.

A set of question pairs is lifted to a set of darts of the same cardinality (via
`Finset.attach`), and `feigeKilian_orientation_y_soft_extension` supplies the common orientation
extension.
-/
theorem feigeKilian_orientation_y_soft_extension_to_ySoftExtension
    {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [LinearOrder V]
    (δ k m t : ℕ)
    (hreg : H.IsRegularOfDegree δ) (hk : 0 < k)
    (hsize : 7 * t < 2 * m)
    (hexpand : ∀ Q : Finset V, Q.card ≤ m → edgeExpansionAtLeast H δ k Q)
    (S : Finset (V × V))
    (hS : ∀ ⦃p : V × V⦄, p ∈ S → H.Adj p.1 p.2) :
    YSoftExtension S (orientationPairAccept H k) t := by
  intro C_Y hCY
  have hsize' : 3 * t + 4 * t < 2 * m := by omega
  obtain ⟨oA, _hoA, _hfeedA, hExt⟩ :=
    feigeKilian_orientation_y_soft_extension H δ k m t t hreg hk hsize' hexpand
      C_Y hCY
  refine ⟨fun y => oA y, ?_⟩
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
  · intro y
    funext z
    exact hagree (Or.inl y.property)
  · intro p hp
    let e : H.Dart := ⟨p, hS (hCsub hp)⟩
    have heD : e ∈ D := by
      apply Finset.mem_image.mpr
      refine ⟨⟨p, hp⟩, Finset.mem_attach C ⟨p, hp⟩, ?_⟩
      rfl
    have hw := hwin e heD
    simpa [orientationPairAccept, orientationWins, e] using hw

/-- The support of the orientation game: the ordered endpoint pairs `(e.fst, e.snd)` of all darts
`e` of `H`. -/
def orientationGameSupport
    {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] : Finset (V × V) :=
  (Finset.univ : Finset H.Dart).image (fun e => (e.fst, e.snd))

/-- A specialization of Lemma 15 of Feige–Kilian with expansion cutoff `|V| / d`: if `H` is
`d`-regular with `d ≥ 4`, `0 < t`, `d² t < n = |V|`, and every vertex set of size at most
`|V| / d` expands, then the orientation game on `orientationGameSupport H` is `Y`-soft with
threshold `t`. -/
theorem feigeKilian_orientation_game_y_soft_of_degree_sq
    {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [LinearOrder V] [Nonempty H.Dart]
    (n d t k : ℕ) (hcard : Fintype.card V = n)
    (hreg : H.IsRegularOfDegree d) (hk : 0 < k)
    (hd : 4 ≤ d) (ht : 0 < t) (hdegree : d ^ 2 * t < n)
    (hexpand : ∀ Q : Finset V, Q.card ≤ Fintype.card V / d →
      edgeExpansionAtLeast H d k Q) :
    YSoftExtension (orientationGameSupport H) (orientationPairAccept H k) t := by
  have hsizeN := feigeKilian_degree_sq_range_slack n d t hd ht hdegree
  rw [← hcard] at hsizeN
  have hsize : 7 * t < 2 * (Fintype.card V / d) := by
    omega
  apply feigeKilian_orientation_y_soft_extension_to_ySoftExtension
    H d k (Fintype.card V / d) t hreg hk hsize hexpand (orientationGameSupport H)
  intro p hp
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
  exact e.adj

/-- Lemma 15 of Feige–Kilian with an explicit expansion cutoff `m`: if `H` is `d`-regular, every
vertex set of size at most `m` expands, and `7t < 2m`, then the orientation game on
`orientationGameSupport H` is `Y`-soft with threshold `t`. This is the form matching the paper;
`feigeKilian_orientation_game_y_soft_of_degree_sq` specializes it to the cutoff `m = |V| / d`,
which suits a different parameter regime than the paper's growing-degree statement. -/
theorem feigeKilian_orientation_game_y_soft_of_expansion_range
    {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [LinearOrder V] [Nonempty H.Dart]
    (d k m t : ℕ) (hreg : H.IsRegularOfDegree d) (hk : 0 < k)
    (hsize : 7 * t < 2 * m)
    (hexpand : ∀ Q : Finset V, Q.card ≤ m →
      edgeExpansionAtLeast H d k Q) :
    YSoftExtension (orientationGameSupport H) (orientationPairAccept H k) t := by
  apply feigeKilian_orientation_y_soft_extension_to_ySoftExtension
    H d k m t hreg hk hsize hexpand (orientationGameSupport H)
  intro p hp
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
  exact e.adj

/-- Lemma 15 of Feige–Kilian with the softness threshold `t = ⌊|V|^η⌋` measured against the
vertex count, as in the paper (`η > 0`, `|V| > 1`). The conclusion also records `0 < t`. This
scale differs from the dart-count scale used by `edgeGameSoft`. -/
theorem feigeKilian_orientation_game_y_soft_of_vertex_rpow_range
    {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [LinearOrder V] [Nonempty H.Dart]
    (η : ℝ) (d k m : ℕ) (hreg : H.IsRegularOfDegree d) (hk : 0 < k)
    (hη : 0 < η) (hn : 1 < Fintype.card V)
    (hsize : 7 * Nat.floor ((Fintype.card V : ℝ) ^ η) < 2 * m)
    (hexpand : ∀ Q : Finset V, Q.card ≤ m →
      edgeExpansionAtLeast H d k Q) :
    0 < Nat.floor ((Fintype.card V : ℝ) ^ η) ∧
      YSoftExtension (orientationGameSupport H) (orientationPairAccept H k)
        (Nat.floor ((Fintype.card V : ℝ) ^ η)) := by
  have hnR : (1 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast hn
  have hthreshold : 1 < (Fintype.card V : ℝ) ^ η :=
    Real.one_lt_rpow hnR hη
  have ht : 0 < Nat.floor ((Fintype.card V : ℝ) ^ η) := by
    exact (Nat.floor_pos).2 hthreshold.le
  refine ⟨ht, ?_⟩
  exact feigeKilian_orientation_game_y_soft_of_expansion_range
    H d k m (Nat.floor ((Fintype.card V : ℝ) ^ η)) hreg hk hsize hexpand

/-- In a `d`-regular graph, each vertex `x` is the first coordinate of at most `d` pairs of
`orientationGameSupport H`: the support has left degree at most `d`. This is the degree bound
needed to apply the Section 4 clever-verifier results to the orientation game. -/
lemma feigeKilian_orientation_game_support_left_degree_le
    {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] (d : ℕ) (hreg : H.IsRegularOfDegree d) :
    ∀ x : V, ((orientationGameSupport H).filter (fun p => p.1 = x)).card ≤ d := by
  intro x
  let Sx : Finset (V × V) :=
    (orientationGameSupport H).filter (fun p => p.1 = x)
  let target : Finset V := H.neighborFinset x
  let f : {p : V × V // p ∈ Sx} → {y : V // y ∈ target} := fun p => by
    refine ⟨p.1.2, ?_⟩
    have hp := Finset.mem_filter.mp p.2
    obtain ⟨e, he, hEp⟩ := Finset.mem_image.mp hp.1
    have hfst : e.fst = x := by
      have h := congrArg Prod.fst hEp
      exact h.trans hp.2
    have hsnd : e.snd = p.1.2 := congrArg Prod.snd hEp
    apply (H.mem_neighborFinset x p.1.2).2
    rw [← hsnd, ← hfst]
    exact e.adj
  have hf : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    apply Prod.ext
    · exact (Finset.mem_filter.mp p.2).2.trans (Finset.mem_filter.mp q.2).2.symm
    · exact congrArg Subtype.val hpq
  calc
    ((orientationGameSupport H).filter (fun p => p.1 = x)).card = Sx.card := by rfl
    _ = Fintype.card {p : V × V // p ∈ Sx} := (Fintype.card_coe Sx).symm
    _ ≤ Fintype.card {y : V // y ∈ target} := Fintype.card_le_of_injective f hf
    _ = target.card := Fintype.card_coe target
    _ ≤ d := by
      have hdeg : target.card = d := by
        simpa [target, H.card_neighborFinset_eq_degree] using hreg.degree_eq x
      exact hdeg.le

/-- The Section 4 success-probability lower bound with Boolean seeds, for the orientation game.
Against a clever verifier whose two question phases are generated from `b` random bits, there is
a strategy and an advice pattern whose acceptance probability over the seeds is at least
`(∑_{j ≤ K} C(|phase₁| + |phase₂|, j))⁻¹ · (d·ell)^(-K)`. Lemma 15
(`feigeKilian_orientation_game_y_soft_of_expansion_range`) supplies the `Y`-softness and
`feigeKilian_orientation_game_support_left_degree_le` the left-degree bound. -/
theorem feigeKilian_orientation_game_seed_bits_success_mass_lower_bound
    {V : Type*}
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [LinearOrder V] [LinearOrder (V ⊕ V)] [Nonempty H.Dart]
    (d k m t b K ell : ℕ)
    (phase₁ phase₂ : Finset (Fin m))
    (question : (Fin b → Bool) → Fin m → V ⊕ V)
    (hreg : H.IsRegularOfDegree d) (hk : 0 < k)
    (hsize : 7 * t < 2 * m)
    (hexpand : ∀ Q : Finset V, Q.card ≤ m → edgeExpansionAtLeast H d k Q)
    (n c ε φ : ℝ) (hn : 1 < n)
    (hbits : (b : ℝ) ≤ c * log2 n)
    (hfactor : (k : ℝ) = n ^ ε / (2 * (ell : ℝ)))
    (hphi : φ = (1 + log2 (ell : ℝ)) / log2 n) (hφ : φ < ε)
    (hK : Nat.floor (c / (ε - φ)) ≤ K)
    (hphase₁ : phase₁.card ≤ ell) (hphase₂ : phase₂.card ≤ ell)
    (hd : 0 < d) (hell : 0 < ell) (fallback : V)
    (hk' : 0 < k) (hpublicCarrier : 2 * ell * k ≤ t)
    (hlocalCarrier : d * ell ≤ t) :
    ∃ strategy : FeigeKilianCleverStrategy V V (V → Bool) (V → Bool) ell,
      ∃ A : AdvicePattern (phase₁.card + phase₂.card) K,
        ∃ _g : (i : ↥A.1) → Fin (d * ell),
          (1 : ℝ) / (∑ j ∈ Finset.range (K + 1),
              Nat.choose (phase₁.card + phase₂.card) j) *
              (1 / ((d * ell : ℕ) : ℝ)) ^ K ≤
            (Finset.filter (fun r : (Fin b → Bool) =>
              feigeKilianCleverVerifierAccepts (orientationGameSupport H)
                (orientationPairAccept H k) strategy
                (FeigeKilianCleverQuestionSet.ofCanonicalPhase
                  question phase₂ r hphase₂)
                (FeigeKilianCleverQuestionSet.ofCanonicalPhase
                  question phase₁ r hphase₁))
              (Finset.univ : Finset (Fin b → Bool))).card /
              (Fintype.card (Fin b → Bool) : ℝ) := by
  let : Nonempty V := ⟨(Classical.choice (inferInstance : Nonempty H.Dart)).fst⟩
  have hysoft := feigeKilian_orientation_game_y_soft_of_expansion_range
    H d k m t hreg hk hsize hexpand
  have hdegree := feigeKilian_orientation_game_support_left_degree_le H d hreg
  exact feigeKilian_canonical_visible_common_strategy_success_mass_lower_bound_of_seed_bits
    (S := orientationGameSupport H) (question := question)
    phase₁ phase₂ hphase₁ hphase₂ k d t n c ε φ hn hbits hfactor hphi hφ hK hdegree
    hd hell fallback (orientationPairAccept H k) hysoft hk'
    hpublicCarrier hlocalCarrier

/-- Lemma 11 of Feige–Kilian (the two-phase no-failure statement of Section 4) for the
orientation game: given `Y`-softness with threshold `t ≥ 2·d·ell` and the two uncovered-edge
conditions, there is a strategy accepting every support pair between the two phases. -/
theorem feigeKilian_orientation_lemma11_of_y_soft_extension
    {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V]
    (k d ell t : ℕ) (hreg : H.IsRegularOfDegree d)
    (Z₁ Z₂ : Finset (V ⊕ V)) (partialY fullY : Finset V)
    (hysoft : YSoftExtension (orientationGameSupport H) (orientationPairAccept H k) t)
    (hpartialY : partialY.card ≤ t)
    (hcarrier : 2 * d * ell ≤ t)
    (hZ₁ : Z₁.card ≤ ell) (hZ₂ : Z₂.card ≤ ell)
    (huncovered₁ : ∀ ⦃p : V × V⦄, p ∈ orientationGameSupport H →
      Sum.inl p.1 ∈ Z₁ → Sum.inr p.2 ∈ Z₂ → p.2 ∉ partialY → False)
    (huncovered₂ : ∀ ⦃p : V × V⦄, p ∈ orientationGameSupport H →
      Sum.inl p.1 ∈ Z₂ → Sum.inr p.2 ∈ Z₁ → p.2 ∉ fullY → False) :
    ∃ f : ↥partialY → (V → Bool),
      ∃ σ : (V → (V → Bool)) × (V → (V → Bool)),
      (∀ y, σ.2 y.1 = f y) ∧
        ((∀ ⦃p : V × V⦄, p ∈ orientationGameSupport H →
            Sum.inl p.1 ∈ Z₁ → Sum.inr p.2 ∈ Z₂ →
            orientationPairAccept H k p.1 p.2 (σ.1 p.1) (σ.2 p.2)) ∧
          (∀ ⦃p : V × V⦄, p ∈ orientationGameSupport H →
            Sum.inl p.1 ∈ Z₂ → Sum.inr p.2 ∈ Z₁ →
            orientationPairAccept H k p.1 p.2 (σ.1 p.1) (σ.2 p.2))) := by
  apply feigeKilian_lemma11_of_y_soft_extension
    (orientationGameSupport H) Z₁ Z₂ partialY fullY (orientationPairAccept H k)
    d ell t hysoft hpartialY hcarrier
      (feigeKilian_orientation_game_support_left_degree_le H d hreg) hZ₁ hZ₂
      huncovered₁ huncovered₂

end

end

end Games.FeigeKilian
