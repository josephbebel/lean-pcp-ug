import Games.General.EdgeRepetition
import Probability.FDist.Pi.Basic
import Probability.FDist.Measure
import Probability.FDist.InjectiveProjection
import Probability.FDist.UnionBound
import Probability.FDist.Prod
import Probability.FDist.Partition
import Probability.FDist.Conditioning
import Probability.FDist.CorrelatedSampling.Basic
import Probability.Tails.Permutation
import PCP.Max3Lin.Basic
import PCP.LDT.Sampling
import Codes.ListDecoding.EventList
import Probability.Events.ExponentialTail
import Mathlib.Probability.Moments.SubGaussian

/-!
# Moshkovitz–Ramnarayan–Yuen: beyond Feige–Kilian

This file formalizes the no-go theorem of Moshkovitz, Ramnarayan and Yuen (MRY), "A no-go theorem
for derandomized parallel repetition: beyond Feige–Kilian" (arXiv:1607.07130), in an explicit-edge
setting. The base and repeated games retain their incidence (edge) carriers, so parallel edges with
different constraints are not identified by their visible question pair.

The file contains the finite size profiles of repetition schemes, the deterministic Main Theorem
(Theorem 4.1 of the paper, `Games.EdgeGame.mry_no_robust_embedding`) with the lemmas of
Appendix A, the random-CSP construction of Appendix D (random games are fortified,
`Games.EdgeGame.random_csp`), and their combination
(`Games.EdgeGame.random_csp_no_robust_embedding` and its variants).
-/

namespace Games.MRY

open scoped BigOperators

noncomputable section

section
open Games.EdgeGame Probability

open Classical
open MeasureTheory
open ProbabilityTheory

universe uX uY uA uB uE

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [Nonempty E]
variable {G : EdgeGame X Y A B E}

/--
A finite family of repeated games whose output incidence carrier may depend on the sampled base
game.  This is the dependent-carrier form of the black-box scheme `G ↦ H ⊆ G^k` of MRY;
the carrier type is kept as data instead of being fixed for every sample.
-/
structure _root_.Games.EdgeGame.MRYRepeatedEdgeFamily
    {Z X Y A B E : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Nonempty E]
    (G : Z → EdgeGame X Y A B E) (k : ℕ) where
  carrier : Z → Type*
  carrierFintype : ∀ z, Fintype (carrier z)
  carrierNonempty : ∀ z, Nonempty (carrier z)
  repeated : ∀ z,
    @RepeatedEdgeGame X Y A B E _ _ _ _ _ (G z) k (carrier z)
      (carrierFintype z) (carrierNonempty z)

/-- The size blowup of a finite family of repeated games: the maximum of `sizeBlowup` over all
samples. The paper defines the scheme blowup as a maximum over all base games of a fixed size; when
the represented game universe is finite, this is an exact finite version of that maximum. The
output carrier is installed separately at each sample, so parallel edges and game-dependent carrier
types are retained. -/
noncomputable def _root_.Games.EdgeGame.finiteFamilySizeBlowup
    {Z X Y A B E : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Nonempty E] [Fintype Z] [Nonempty Z] {k : ℕ}
    (G : Z → EdgeGame X Y A B E)
    (family : MRYRepeatedEdgeFamily G k) : ℝ :=
  (Finset.univ.image (fun z =>
    letI := family.carrierFintype z
    letI := family.carrierNonempty z
    sizeBlowup (family.repeated z))).max'
    (by
      exact Finset.image_nonempty.mpr ⟨Classical.choice (inferInstance : Nonempty Z),
        Finset.mem_univ _⟩)

theorem _root_.Games.EdgeGame.sizeBlowup_le_finiteFamilySizeBlowup
    {Z X Y A B E : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Nonempty E] [Fintype Z] [Nonempty Z] {k : ℕ}
    (G : Z → EdgeGame X Y A B E)
    (family : MRYRepeatedEdgeFamily G k) (z : Z) :
    letI := family.carrierFintype z
    letI := family.carrierNonempty z
    sizeBlowup (family.repeated z) ≤ finiteFamilySizeBlowup G family := by
  classical
  dsimp [finiteFamilySizeBlowup]
  apply Finset.le_max'
  exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩

/-- The finite encoding of a base game with `n + 1` incidences over the alphabet `Alphabet`: two
endpoint maps `Fin (n + 1) → Fin (n + 1)` and a Boolean table recording the constraint relation of
each incidence. The paper's maximum ranges over finitely many such tables once question labels are
ignored. The successor indexing keeps the edge carrier nonempty while covering every positive
size. -/
abbrev _root_.Games.EdgeGame.MRYCanonicalGame (n : ℕ) (Alphabet : Type*) [Fintype Alphabet] [DecidableEq Alphabet] :=
  (Fin (n + 1) → Fin (n + 1)) ×
    (Fin (n + 1) → Fin (n + 1)) ×
      (Fin (n + 1) → Alphabet → Alphabet → Bool)

/-- The uniform explicit-edge game encoded by an `MRYCanonicalGame`. -/
noncomputable def _root_.Games.EdgeGame.MRYCanonicalGame.toEdgeGame
    {n : ℕ} {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet]
    (G : MRYCanonicalGame n Alphabet) :
    EdgeGame (Fin (n + 1)) (Fin (n + 1)) Alphabet Alphabet (Fin (n + 1)) where
  q := FDist.uniform (Fin (n + 1))
  left := G.1
  right := G.2.1
  accept := fun e a b => G.2.2 e a b = true

theorem _root_.Games.EdgeGame.mryCanonicalGame_edge_card
    {n : ℕ} :
    Fintype.card (Fin (n + 1)) = n + 1 := by
  simp

/-- A finite Boolean-table presentation with `n + 1` incidences, `x + 1` left questions and `y + 1`
right questions. The paper's maximum ignores question labels, so the two endpoint universes must be
allowed to have cardinalities independent of the number of incidences. -/
abbrev _root_.Games.EdgeGame.MRYCanonicalGameAt
    (n x y : ℕ) (Alphabet : Type*)
    [Fintype Alphabet] [DecidableEq Alphabet] :=
  (Fin (n + 1) → Fin (x + 1)) ×
    (Fin (n + 1) → Fin (y + 1)) ×
      (Fin (n + 1) → Alphabet → Alphabet → Bool)

/-- The finite universe of base-game presentations with `n + 1` incidences: a choice of endpoint
cardinalities `x + 1, y + 1 ≤ n + 1` together with an `MRYCanonicalGameAt n x y` table. -/
abbrev _root_.Games.EdgeGame.MRYFiniteCanonicalGame
    (n : ℕ) (Alphabet : Type*)
    [Fintype Alphabet] [DecidableEq Alphabet] :=
  Σ x : Fin (n + 1), Σ y : Fin (n + 1),
    MRYCanonicalGameAt n x.val y.val Alphabet

noncomputable instance _root_.Games.EdgeGame.mryCanonicalGameAt_fintype
    {n x y : ℕ} {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet] :
    Fintype (MRYCanonicalGameAt n x y Alphabet) := inferInstance

noncomputable instance _root_.Games.EdgeGame.mryFiniteCanonicalGame_fintype
    {n : ℕ} {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet] :
    Fintype (MRYFiniteCanonicalGame n Alphabet) :=
  Fintype.mk
    (Finset.sigma Finset.univ fun x =>
      Finset.sigma Finset.univ fun y => Finset.univ)
    (by
      intro z
      rcases z with ⟨x, y, G⟩
      simp)

/-- The uniform explicit-edge game encoded by an `MRYFiniteCanonicalGame`. -/
noncomputable def _root_.Games.EdgeGame.MRYFiniteCanonicalGame.toEdgeGame
    {n : ℕ} {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet]
    (G : MRYFiniteCanonicalGame n Alphabet) :
    EdgeGame (Fin (G.1.val + 1)) (Fin (G.2.1.val + 1))
      Alphabet Alphabet (Fin (n + 1)) where
  q := FDist.uniform (Fin (n + 1))
  left := G.2.2.1
  right := G.2.2.2.1
  accept := fun e a b => G.2.2.2.2 e a b = true

/-- The Boolean-table presentation of a labeled base game `G`, given equivalences of its
endpoint, answer and incidence types with the canonical finite types. -/
noncomputable def _root_.Games.EdgeGame.MRYFiniteCanonicalGame.ofEdgeGameAt
    {n : ℕ} {x y : Fin (n + 1)} {Alphabet A B X Y E : Type*}
    [Fintype Alphabet] [DecidableEq Alphabet]
    [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [Fintype E]
    (G : EdgeGame X Y A B E)
    (ex : X ≃ Fin (x.val + 1)) (ey : Y ≃ Fin (y.val + 1))
    (ea : A ≃ Alphabet) (eb : B ≃ Alphabet)
    (ee : E ≃ Fin (n + 1)) :
    MRYCanonicalGameAt n x.val y.val Alphabet :=
  (fun e => ex (G.left (ee.symm e)),
    fun e => ey (G.right (ee.symm e)),
    fun e a b => decide (G.accept (ee.symm e) (ea.symm a) (eb.symm b)))

/-- The point of the finite canonical universe presenting `G` through the given equivalences. -/
noncomputable def _root_.Games.EdgeGame.MRYFiniteCanonicalGame.ofEdgeGame
    {n : ℕ} {x y : Fin (n + 1)} {Alphabet A B X Y E : Type*}
    [Fintype Alphabet] [DecidableEq Alphabet]
    [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [Fintype E]
    (G : EdgeGame X Y A B E)
    (ex : X ≃ Fin (x.val + 1)) (ey : Y ≃ Fin (y.val + 1))
    (ea : A ≃ Alphabet) (eb : B ≃ Alphabet)
    (ee : E ≃ Fin (n + 1)) :
    MRYFiniteCanonicalGame n Alphabet :=
  ⟨x, ⟨y, MRYFiniteCanonicalGame.ofEdgeGameAt G ex ey ea eb ee⟩⟩

/-- A fixed element of the finite canonical universe (one left and one right question, every
constraint accepting), witnessing that the universe is nonempty. -/
def _root_.Games.EdgeGame.MRYFiniteCanonicalGame.default
    {n : ℕ} {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet] :
    MRYFiniteCanonicalGame n Alphabet :=
  ⟨0, ⟨0, (fun _ => 0, fun _ => 0, fun _ _ _ => true)⟩⟩

theorem _root_.Games.EdgeGame.mryFiniteCanonicalGame_nonempty
    {n : ℕ} {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet] :
    Nonempty (MRYFiniteCanonicalGame n Alphabet) :=
  ⟨MRYFiniteCanonicalGame.default⟩

/-- A finite Boolean-table presentation over fixed endpoint and incidence universes: two endpoint
maps and a constraint table. Unlike `MRYCanonicalGame`, this keeps the endpoint types fixed; it is
the presentation used by the sampled random-CSP game. -/
abbrev _root_.Games.EdgeGame.MRYUniformBaseGame
    (X Y E Alphabet : Type*) :=
  (E → X) × (E → Y) × (E → Alphabet → Alphabet → Bool)

/-- The explicit-edge game with uniform edge distribution encoded by an `MRYUniformBaseGame`. -/
noncomputable def _root_.Games.EdgeGame.MRYUniformBaseGame.toEdgeGame
    {X Y E Alphabet : Type*}
    [Fintype X] [Fintype Y] [Fintype E] [Fintype Alphabet]
    [Nonempty E]
    (G : MRYUniformBaseGame X Y E Alphabet) :
    EdgeGame X Y Alphabet Alphabet E where
  q := FDist.uniform E
  left := G.1
  right := G.2.1
  accept := fun e a b => G.2.2 e a b = true

/-- Transport an `MRYUniformBaseGame` along equivalences of the endpoint, alphabet and incidence
types. -/
noncomputable def _root_.Games.EdgeGame.MRYUniformBaseGame.relabel
    {X Y E Alphabet X' Y' E' Alphabet' : Type*}
    (G : MRYUniformBaseGame X Y E Alphabet)
    (ex : X' ≃ X) (ey : Y' ≃ Y) (ea : Alphabet' ≃ Alphabet) (ee : E' ≃ E) :
    MRYUniformBaseGame X' Y' E' Alphabet' :=
  (fun e' => ex.symm (G.1 (ee e')),
    fun e' => ey.symm (G.2.1 (ee e')),
    fun e' a' b' => G.2.2 (ee e') (ea a') (ea b'))

/-- Presentation transport for explicit-edge games: change endpoint, answer and base-incidence
labels by equivalences. This is the paper's relabeling operation; identifying the output of an
arbitrary scheme on the relabeled game with a transported output requires a separate scheme
law. -/
noncomputable def _root_.Games.EdgeGame.relabelBasePresentation
    {X Y A B E X' Y' A' B' E' : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B'] [Fintype E']
    (G : EdgeGame X Y A B E)
    (ex : X' ≃ X) (ey : Y' ≃ Y) (ea : A' ≃ A) (eb : B' ≃ B) (ee : E' ≃ E) :
    EdgeGame X' Y' A' B' E' where
  q := G.q.map ee.symm
  left := fun e' => ex.symm (G.left (ee e'))
  right := fun e' => ey.symm (G.right (ee e'))
  accept := fun e' a' b' => G.accept (ee e') (ea a') (eb b')

/-- Transport a repeated game of `G` to the relabeled base game `relabelBasePresentation G ...`,
keeping the repeated carrier `C`. -/
noncomputable def _root_.Games.EdgeGame.relabelRepeatedPresentation
    {X Y A B E X' Y' A' B' E' C : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B'] [Fintype E']
    [Fintype C] [Nonempty E] [Nonempty E'] [Nonempty C]
    {G : EdgeGame X Y A B E} {k : ℕ}
    (R : RepeatedEdgeGame G k C)
    (ex : X' ≃ X) (ey : Y' ≃ Y) (ea : A' ≃ A) (eb : B' ≃ B) (ee : E' ≃ E) :
    RepeatedEdgeGame (relabelBasePresentation G ex ey ea eb ee) k C where
  H :=
    { q := R.H.q
      left := fun h i => ex.symm (R.H.left h i)
      right := fun h i => ey.symm (R.H.right h i)
      accept := fun h as bs =>
        R.H.accept h (fun i => ea (as i)) (fun i => eb (bs i)) }
  source := fun h i => ee.symm (R.source h i)
  left_eq := by
    intro h i
    dsimp [relabelBasePresentation]
    simp only [Equiv.apply_symm_apply]
    exact congrArg ex.symm (R.left_eq h i)
  right_eq := by
    intro h i
    dsimp [relabelBasePresentation]
    simp only [Equiv.apply_symm_apply]
    exact congrArg ey.symm (R.right_eq h i)
  accept_eq := by
    intro h as bs
    rw [R.accept_eq]
    constructor
    · intro hwin i
      simpa [relabelBasePresentation] using hwin i
    · intro hwin i
      simpa [relabelBasePresentation] using hwin i
  uniform := R.uniform

theorem _root_.Games.EdgeGame.sizeBlowup_relabelRepeatedPresentation
    {X Y A B E X' Y' A' B' E' C : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B'] [Fintype E']
    [Fintype C] [Nonempty E] [Nonempty E'] [Nonempty C]
    {G : EdgeGame X Y A B E} {k : ℕ}
    (R : RepeatedEdgeGame G k C)
    (ex : X' ≃ X) (ey : Y' ≃ Y) (ea : A' ≃ A) (eb : B' ≃ B) (ee : E' ≃ E) :
    sizeBlowup (relabelRepeatedPresentation R ex ey ea eb ee) = sizeBlowup R := by
  simp only [sizeBlowup_eq_card_ratio]
  rw [Fintype.card_congr ee]

/-- Uniform finite edge distributions are invariant under incidence reindexing. -/
theorem _root_.Games.EdgeGame.uniform_map_equiv
    {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) :
    (FDist.uniform α).map e = FDist.uniform β := by
  apply FDist.ext
  intro b
  rw [FDist.map_apply]
  unfold FDist.probNNReal
  rw [Finset.sum_eq_single (e.symm b)]
  · simp [FDist.uniform_apply, Fintype.card_congr e]
  · intro a _ha ha
    have hne : e a ≠ b := by
      intro hab
      apply ha
      exact e.injective (by simpa using hab)
    simp [hne]
  · intro hmem
    simp at hmem

/-- The index `|X| - 1 : Fin (n + 1)` of a nonempty endpoint type with `|X| ≤ n + 1`, which
represents `X` in the finite canonical universe. -/
noncomputable def _root_.Games.EdgeGame.mryEndpointIndex
    {n : ℕ} (X : Type*) [Fintype X] [Nonempty X]
    (hcard : Fintype.card X ≤ n + 1) : Fin (n + 1) :=
  ⟨Fintype.card X - 1, by
    have hpos : 0 < Fintype.card X := Fintype.card_pos
    omega⟩

theorem _root_.Games.EdgeGame.mryEndpointIndex_card
    {n : ℕ} (X : Type*) [Fintype X] [Nonempty X]
    (hcard : Fintype.card X ≤ n + 1) :
    (mryEndpointIndex X hcard).val + 1 = Fintype.card X := by
  dsimp [mryEndpointIndex]
  have hpos : 0 < Fintype.card X := Fintype.card_pos
  omega

/-- The equivalence of `X` with `Fin (mryEndpointIndex X hcard + 1)`. -/
noncomputable def _root_.Games.EdgeGame.mryEndpointEquiv
    {n : ℕ} (X : Type*) [Fintype X] [Nonempty X]
    (hcard : Fintype.card X ≤ n + 1) :
    X ≃ Fin ((mryEndpointIndex X hcard).val + 1) :=
  (Fintype.equivFin X).trans
    (finCongr (mryEndpointIndex_card X hcard).symm)

theorem _root_.Games.EdgeGame.relabelBasePresentation_mryFiniteCanonicalGame_ofEdgeGame
    {n : ℕ} {x y : Fin (n + 1)} {Alphabet A B X Y E : Type*}
    [Fintype Alphabet] [DecidableEq Alphabet]
    [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [Fintype E]
    [Nonempty E]
    (G : EdgeGame X Y A B E)
    (ex : X ≃ Fin (x.val + 1)) (ey : Y ≃ Fin (y.val + 1))
    (ea : A ≃ Alphabet) (eb : B ≃ Alphabet)
    (ee : E ≃ Fin (n + 1))
    (hGq : G.q = FDist.uniform E) :
    relabelBasePresentation
        (MRYFiniteCanonicalGame.toEdgeGame
          (MRYFiniteCanonicalGame.ofEdgeGame G ex ey ea eb ee))
        ex ey ea eb ee = G := by
  cases G with
  | mk q left right accept =>
    rw [EdgeGame.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [MRYFiniteCanonicalGame.toEdgeGame, relabelBasePresentation]
      rw [uniform_map_equiv ee.symm]
      simpa using hGq.symm
    · funext e
      dsimp [MRYFiniteCanonicalGame.toEdgeGame, relabelBasePresentation,
        MRYFiniteCanonicalGame.ofEdgeGame, MRYFiniteCanonicalGame.ofEdgeGameAt]
      rw [ee.symm_apply_apply]
      exact ex.symm_apply_apply _
    · funext e
      dsimp [MRYFiniteCanonicalGame.toEdgeGame, relabelBasePresentation,
        MRYFiniteCanonicalGame.ofEdgeGame, MRYFiniteCanonicalGame.ofEdgeGameAt]
      rw [ee.symm_apply_apply]
      exact ey.symm_apply_apply _
    · funext e a b
      simp [MRYFiniteCanonicalGame.toEdgeGame, relabelBasePresentation,
        MRYFiniteCanonicalGame.ofEdgeGame, MRYFiniteCanonicalGame.ofEdgeGameAt]

theorem _root_.Games.EdgeGame.exists_mryFiniteCanonicalPresentation
    {n : ℕ} {Alphabet X Y E : Type*}
    [Fintype Alphabet] [DecidableEq Alphabet]
    [Fintype X] [Fintype Y] [Fintype E]
    [Nonempty X] [Nonempty Y] [Nonempty E]
    (G : EdgeGame X Y Alphabet Alphabet E)
    (hcardE : Fintype.card E = n + 1)
    (hcardX : Fintype.card X ≤ Fintype.card E)
    (hcardY : Fintype.card Y ≤ Fintype.card E)
    (hGq : G.q = FDist.uniform E) :
    ∃ (x y : Fin (n + 1))
      (ex : X ≃ Fin (x.val + 1)) (ey : Y ≃ Fin (y.val + 1))
      (ee : E ≃ Fin (n + 1)),
      relabelBasePresentation
          (MRYFiniteCanonicalGame.toEdgeGame
            (MRYFiniteCanonicalGame.ofEdgeGame G ex ey (Equiv.refl _) (Equiv.refl _) ee))
          ex ey (Equiv.refl _) (Equiv.refl _) ee = G := by
  have hX : Fintype.card X ≤ n + 1 := by omega
  have hY : Fintype.card Y ≤ n + 1 := by omega
  let x : Fin (n + 1) := mryEndpointIndex X hX
  let y : Fin (n + 1) := mryEndpointIndex Y hY
  let ex : X ≃ Fin (x.val + 1) := mryEndpointEquiv X hX
  let ey : Y ≃ Fin (y.val + 1) := mryEndpointEquiv Y hY
  let ee : E ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hcardE
  refine ⟨x, y, ex, ey, ee, ?_⟩
  exact relabelBasePresentation_mryFiniteCanonicalGame_ofEdgeGame
    G ex ey (Equiv.refl _) (Equiv.refl _) ee hGq

/-- Presentation transport when the repetition scheme changes the output carrier type. The
output-carrier equivalence is explicit data here; nothing asserts that an arbitrary black-box
scheme supplies it. -/
noncomputable def _root_.Games.EdgeGame.relabelRepeatedPresentationWithCarrier
    {X Y A B E X' Y' A' B' E' C C' : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B'] [Fintype E']
    [Fintype C] [Fintype C'] [Nonempty E] [Nonempty E'] [Nonempty C] [Nonempty C']
    {G : EdgeGame X Y A B E} {k : ℕ}
    (R : RepeatedEdgeGame G k C)
    (ex : X' ≃ X) (ey : Y' ≃ Y) (ea : A' ≃ A) (eb : B' ≃ B)
    (ee : E' ≃ E) (ec : C' ≃ C) :
    RepeatedEdgeGame (relabelBasePresentation G ex ey ea eb ee) k C' where
  H :=
    { q := R.H.q.map ec.symm
      left := fun h i => ex.symm (R.H.left (ec h) i)
      right := fun h i => ey.symm (R.H.right (ec h) i)
      accept := fun h as bs =>
        R.H.accept (ec h) (fun i => ea (as i)) (fun i => eb (bs i)) }
  source := fun h i => ee.symm (R.source (ec h) i)
  left_eq := by
    intro h i
    dsimp [relabelBasePresentation]
    simp only [Equiv.apply_symm_apply]
    exact congrArg ex.symm (R.left_eq (ec h) i)
  right_eq := by
    intro h i
    dsimp [relabelBasePresentation]
    simp only [Equiv.apply_symm_apply]
    exact congrArg ey.symm (R.right_eq (ec h) i)
  accept_eq := by
    intro h as bs
    rw [R.accept_eq]
    constructor
    · intro hwin i
      simpa [relabelBasePresentation] using hwin i
    · intro hwin i
      simpa [relabelBasePresentation] using hwin i
  uniform := by
    rw [R.uniform]
    exact uniform_map_equiv ec.symm

theorem _root_.Games.EdgeGame.sizeBlowup_relabelRepeatedPresentationWithCarrier
    {X Y A B E X' Y' A' B' E' C C' : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B'] [Fintype E']
    [Fintype C] [Fintype C'] [Nonempty E] [Nonempty E'] [Nonempty C] [Nonempty C']
    {G : EdgeGame X Y A B E} {k : ℕ}
    (R : RepeatedEdgeGame G k C)
    (ex : X' ≃ X) (ey : Y' ≃ Y) (ea : A' ≃ A) (eb : B' ≃ B)
    (ee : E' ≃ E) (ec : C' ≃ C) :
    sizeBlowup (relabelRepeatedPresentationWithCarrier R ex ey ea eb ee ec) =
      sizeBlowup R := by
  simp only [sizeBlowup_eq_card_ratio]
  rw [Fintype.card_congr ec, Fintype.card_congr ee]

/-- A full presentation-commutation law transports the source size cap.  The hypothesis is an
explicit equality of repeated records, so it retains the output distribution, visible questions,
acceptance predicate, and source map rather than assuming only equality of their cardinality
ratios. -/
theorem _root_.Games.EdgeGame.sizeBlowup_relabelled_output_le_of_commutes
    {X Y A B E X' Y' A' B' E' C C' : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B'] [Fintype E']
    [Fintype C] [Fintype C'] [Nonempty E] [Nonempty E'] [Nonempty C] [Nonempty C']
    {G : EdgeGame X Y A B E} {k : ℕ}
    (ex : X' ≃ X) (ey : Y' ≃ Y) (ea : A' ≃ A) (eb : B' ≃ B)
    (ee : E' ≃ E) (ec : C' ≃ C)
    (R : RepeatedEdgeGame G k C)
    (R' : RepeatedEdgeGame
      (relabelBasePresentation G ex ey ea eb ee) k C')
    (Φ : ℝ)
    (hcomm : R' = relabelRepeatedPresentationWithCarrier R ex ey ea eb ee ec)
    (hbound : sizeBlowup R ≤ Φ) :
    sizeBlowup R' ≤ Φ := by
  rw [hcomm]
  calc
    sizeBlowup (relabelRepeatedPresentationWithCarrier R ex ey ea eb ee ec) =
        sizeBlowup R :=
      sizeBlowup_relabelRepeatedPresentationWithCarrier R ex ey ea eb ee ec
    _ ≤ Φ := hbound

theorem _root_.Games.EdgeGame.hasUniformMarginals_relabelRepeatedPresentationWithCarrier
    {X Y A B E X' Y' A' B' E' C C' : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B'] [Fintype E']
    [Fintype C] [Fintype C'] [Nonempty E] [Nonempty E'] [Nonempty C] [Nonempty C']
    {G : EdgeGame X Y A B E} {k : ℕ}
    (R : RepeatedEdgeGame G k C) (hMarg : HasUniformMarginals R)
    (ex : X' ≃ X) (ey : Y' ≃ Y) (ea : A' ≃ A) (eb : B' ≃ B)
    (ee : E' ≃ E) (ec : C' ≃ C) :
    HasUniformMarginals
      (relabelRepeatedPresentationWithCarrier R ex ey ea eb ee ec) := by
  intro i
  unfold sourceMarginal
  dsimp [relabelRepeatedPresentationWithCarrier]
  have hi : R.H.q.map (fun h => R.source h i) = FDist.uniform E := by
    simpa [sourceMarginal] using hMarg i
  have htransport := congrArg (fun μ : FDist E => μ.map ee.symm) hi
  rw [uniform_map_equiv ee.symm] at htransport
  simpa [FDist.map_map] using htransport

theorem _root_.Games.EdgeGame.MRYUniformBaseGame.toEdgeGame_relabel
    {X Y E Alphabet X' Y' E' Alphabet' : Type*}
    [Fintype X] [Fintype Y] [Fintype E] [Fintype Alphabet]
    [Fintype X'] [Fintype Y'] [Fintype E'] [Fintype Alphabet']
    [Nonempty E] [Nonempty E']
    (G : MRYUniformBaseGame X Y E Alphabet)
    (ex : X' ≃ X) (ey : Y' ≃ Y) (ea : Alphabet' ≃ Alphabet) (ee : E' ≃ E) :
    MRYUniformBaseGame.toEdgeGame (MRYUniformBaseGame.relabel G ex ey ea ee) =
      relabelBasePresentation
        (MRYUniformBaseGame.toEdgeGame G) ex ey ea ea ee := by
  dsimp [MRYUniformBaseGame.toEdgeGame, MRYUniformBaseGame.relabel,
    relabelBasePresentation]
  rw [uniform_map_equiv ee.symm]

theorem _root_.Games.EdgeGame.relabelBasePresentation_q_uniform
    {X Y A B E X' Y' A' B' E' : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B'] [Fintype E']
    [Nonempty E] [Nonempty E']
    (G : EdgeGame X Y A B E) (hG : G.q = FDist.uniform E)
    (ex : X' ≃ X) (ey : Y' ≃ Y) (ea : A' ≃ A) (eb : B' ≃ B) (ee : E' ≃ E) :
    (relabelBasePresentation G ex ey ea eb ee).q = FDist.uniform E' := by
  dsimp [relabelBasePresentation]
  rw [hG]
  exact uniform_map_equiv ee.symm

theorem _root_.Games.EdgeGame.hasUniformMarginals_relabelRepeatedPresentation
    {X Y A B E X' Y' A' B' E' C : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B'] [Fintype E']
    [Fintype C] [Nonempty E] [Nonempty E'] [Nonempty C]
    {G : EdgeGame X Y A B E} {k : ℕ}
    (R : RepeatedEdgeGame G k C) (hMarg : HasUniformMarginals R)
    (ex : X' ≃ X) (ey : Y' ≃ Y) (ea : A' ≃ A) (eb : B' ≃ B) (ee : E' ≃ E) :
    HasUniformMarginals (relabelRepeatedPresentation R ex ey ea eb ee) := by
  intro i
  unfold sourceMarginal
  dsimp [relabelRepeatedPresentation]
  rw [← FDist.map_map]
  have hi : R.H.q.map (fun h => R.source h i) = FDist.uniform E := by
    simpa [sourceMarginal] using hMarg i
  rw [hi]
  exact uniform_map_equiv ee.symm

/-- A repetition scheme whose carrier and repeated game are supplied uniformly across the
canonical game universes `MRYCanonicalGame n Alphabet` of every size. This is the varying-size form
of the paper's scheme; it is stronger than a single fixed `MRYRepeatedEdgeScheme`, but it does not
assume that the profile has any asymptotic growth bound. -/
structure _root_.Games.EdgeGame.MRYRepeatedEdgeProfile
    (Alphabet : Type*) (k : ℕ) [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet] where
  carrier : ∀ n, MRYCanonicalGame n Alphabet → Type*
  carrierFintype : ∀ n G, Fintype (carrier n G)
  carrierNonempty : ∀ n G, Nonempty (carrier n G)
  repeated : ∀ n (G : MRYCanonicalGame n Alphabet),
    letI := carrierFintype n G
    letI := carrierNonempty n G
    RepeatedEdgeGame (G.toEdgeGame) k (carrier n G)
  uniformMarginals : ∀ n (G : MRYCanonicalGame n Alphabet),
    letI := carrierFintype n G
    letI := carrierNonempty n G
    HasUniformMarginals (repeated n G)

/-- The paper's size profile `Φ_{S,Σ}(n)` for a profile `P`, at size `n + 1`: the maximum
size blowup of `P` over all games in `MRYCanonicalGame n Alphabet`. -/
noncomputable def _root_.Games.EdgeGame.mryProfileSizeBlowup
    {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    {k : ℕ} (P : MRYRepeatedEdgeProfile Alphabet k) (n : ℕ) : ℝ :=
  let g : MRYCanonicalGame n Alphabet :=
    (fun _ => ⟨0, Nat.succ_pos n⟩,
      fun _ => ⟨0, Nat.succ_pos n⟩,
      fun _ _ _ => true)
  letI : Nonempty (MRYCanonicalGame n Alphabet) := ⟨g⟩
  (Finset.univ.image (fun G =>
    letI := P.carrierFintype n G
    letI := P.carrierNonempty n G
    sizeBlowup (P.repeated n G))).max'
    (by
      rw [Finset.image_nonempty]
      exact Finset.univ_nonempty)

theorem _root_.Games.EdgeGame.sizeBlowup_le_mryProfileSizeBlowup
    {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    {k : ℕ} (P : MRYRepeatedEdgeProfile Alphabet k) (n : ℕ)
    (G : MRYCanonicalGame n Alphabet) :
    letI := P.carrierFintype n G
    letI := P.carrierNonempty n G
    sizeBlowup (P.repeated n G) ≤ mryProfileSizeBlowup P n := by
  classical
  dsimp [mryProfileSizeBlowup]
  apply Finset.le_max'
  exact Finset.mem_image.mpr ⟨G, Finset.mem_univ G, rfl⟩

/-- A repetition scheme supplied uniformly over the finite canonical universes
`MRYFiniteCanonicalGame n Alphabet`, which allow varying endpoint cardinalities. Every incidence
count is represented, while the two endpoint types and the repeated output carrier depend on the
presentation. -/
structure _root_.Games.EdgeGame.MRYFiniteRepeatedEdgeProfile
    (Alphabet : Type*) (k : ℕ)
    [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet] where
  carrier : ∀ n, MRYFiniteCanonicalGame n Alphabet → Type*
  carrierFintype : ∀ n G, Fintype (carrier n G)
  carrierNonempty : ∀ n G, Nonempty (carrier n G)
  repeated : ∀ n (G : MRYFiniteCanonicalGame n Alphabet),
    letI := carrierFintype n G
    letI := carrierNonempty n G
    RepeatedEdgeGame (MRYFiniteCanonicalGame.toEdgeGame G) k (carrier n G)
  uniformMarginals : ∀ n (G : MRYFiniteCanonicalGame n Alphabet),
    letI := carrierFintype n G
    letI := carrierNonempty n G
    HasUniformMarginals (repeated n G)

/-- The paper's size profile `Φ_{S,Σ}(n)` for a finite profile `P`, at size `n + 1`: the maximum
size blowup of `P` over `MRYFiniteCanonicalGame n Alphabet`, with endpoint cardinalities part of the
presentation. -/
noncomputable def _root_.Games.EdgeGame.mryFiniteProfileSizeBlowup
    {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    {k : ℕ} (P : MRYFiniteRepeatedEdgeProfile Alphabet k) (n : ℕ) : ℝ :=
  let g : MRYFiniteCanonicalGame n Alphabet :=
    MRYFiniteCanonicalGame.default
  letI : Nonempty (MRYFiniteCanonicalGame n Alphabet) :=
    ⟨g⟩
  (Finset.univ.image (fun G =>
    letI := P.carrierFintype n G
    letI := P.carrierNonempty n G
    sizeBlowup (P.repeated n G))).max'
    (by
      rw [Finset.image_nonempty]
      exact Finset.univ_nonempty)

theorem _root_.Games.EdgeGame.sizeBlowup_le_mryFiniteProfileSizeBlowup
    {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    {k : ℕ} (P : MRYFiniteRepeatedEdgeProfile Alphabet k) (n : ℕ)
    (G : MRYFiniteCanonicalGame n Alphabet) :
    letI := P.carrierFintype n G
    letI := P.carrierNonempty n G
    sizeBlowup (P.repeated n G) ≤ mryFiniteProfileSizeBlowup P n := by
  classical
  dsimp [mryFiniteProfileSizeBlowup]
  apply Finset.le_max'
  exact Finset.mem_image.mpr ⟨G, Finset.mem_univ _, rfl⟩

/-- The varying-endpoint finite profile bounds a labeled presentation once the paper's full
presentation-invariance law identifies its repeated output with the transported canonical one. -/
theorem _root_.Games.EdgeGame.sizeBlowup_relabelled_finite_profile_le_of_commutes
    {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    {n k : ℕ}
    (P : MRYFiniteRepeatedEdgeProfile Alphabet k)
    (G : MRYFiniteCanonicalGame n Alphabet)
    {X Y A B E C' : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E] [Fintype C']
    [Nonempty E] [Nonempty C']
    (ex : X ≃ Fin (G.1.val + 1)) (ey : Y ≃ Fin (G.2.1.val + 1))
    (ea : A ≃ Alphabet) (eb : B ≃ Alphabet) (ee : E ≃ Fin (n + 1))
    (ec : C' ≃ P.carrier n G)
    (R' : RepeatedEdgeGame
      (relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame G) ex ey ea eb ee) k C')
    (hcomm :
      letI := P.carrierFintype n G
      letI := P.carrierNonempty n G
      R' = relabelRepeatedPresentationWithCarrier
        (P.repeated n G) ex ey ea eb ee ec) :
    sizeBlowup R' ≤ mryFiniteProfileSizeBlowup P n := by
  let := P.carrierFintype n G
  let := P.carrierNonempty n G
  have hbound : sizeBlowup (P.repeated n G) ≤ mryFiniteProfileSizeBlowup P n :=
    sizeBlowup_le_mryFiniteProfileSizeBlowup P n G
  have hcomm' :
      R' = relabelRepeatedPresentationWithCarrier
        (P.repeated n G) ex ey ea eb ee ec := by
    simpa using hcomm
  exact sizeBlowup_relabelled_output_le_of_commutes
    ex ey ea eb ee ec (P.repeated n G) R' (mryFiniteProfileSizeBlowup P n)
    hcomm' hbound

/-- The canonical finite profile also bounds a relabeled presentation once the paper's full
presentation-invariance law identifies its repeated output with the transported canonical one. -/
theorem _root_.Games.EdgeGame.sizeBlowup_relabelled_canonical_profile_le_of_commutes
    {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    {n k : ℕ}
    (P : MRYRepeatedEdgeProfile Alphabet k)
    (G : MRYCanonicalGame n Alphabet)
    {X Y A B E C' : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E] [Fintype C']
    [Nonempty E] [Nonempty C']
    (ex : X ≃ Fin (n + 1)) (ey : Y ≃ Fin (n + 1))
    (ea : A ≃ Alphabet) (eb : B ≃ Alphabet) (ee : E ≃ Fin (n + 1))
    (ec : C' ≃ P.carrier n G)
    (R' : RepeatedEdgeGame
      (relabelBasePresentation (MRYCanonicalGame.toEdgeGame G) ex ey ea eb ee) k C')
    (hcomm :
      letI := P.carrierFintype n G
      letI := P.carrierNonempty n G
      R' = relabelRepeatedPresentationWithCarrier
        (P.repeated n G) ex ey ea eb ee ec) :
    sizeBlowup R' ≤ mryProfileSizeBlowup P n := by
  let := P.carrierFintype n G
  let := P.carrierNonempty n G
  have hbound : sizeBlowup (P.repeated n G) ≤ mryProfileSizeBlowup P n :=
    sizeBlowup_le_mryProfileSizeBlowup P n G
  have hcomm' :
      R' = relabelRepeatedPresentationWithCarrier
        (P.repeated n G) ex ey ea eb ee ec := by
    simpa using hcomm
  exact sizeBlowup_relabelled_output_le_of_commutes
    ex ey ea eb ee ec (P.repeated n G) R' (mryProfileSizeBlowup P n)
    hcomm' hbound

/--
A label-independent MRY repetition scheme.  The carrier and repeated game range over all finite
presentations at fixed universe levels, and the relabeling field records the invariance, stated in
a footnote of the paper, under renaming questions, answers and incidences.  The repeated-record
equality is complete: it transports the distribution, visible questions, acceptance predicate,
source map and uniformity proof together.
-/
structure _root_.Games.EdgeGame.MRYRepeatedEdgeScheme
    {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB} {E : Type uE}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E] [Nonempty E]
    (k : ℕ) where
  carrier : {X' : Type uX} → {Y' : Type uY} → {A' : Type uA} → {B' : Type uB} → {E' : Type uE} →
    [Fintype X'] → [Fintype Y'] → [Fintype A'] → [Fintype B'] → [Fintype E'] →
    [Nonempty E'] → EdgeGame X' Y' A' B' E' → Type uE
  carrierFintype : ∀ {X' : Type uX} {Y' : Type uY} {A' : Type uA} {B' : Type uB} {E' : Type uE}
    [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B'] [Fintype E'] [Nonempty E']
    (G : EdgeGame X' Y' A' B' E'), Fintype (carrier G)
  carrierNonempty : ∀ {X' : Type uX} {Y' : Type uY} {A' : Type uA} {B' : Type uB} {E' : Type uE}
    [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B'] [Fintype E'] [Nonempty E']
    (G : EdgeGame X' Y' A' B' E'), Nonempty (carrier G)
  repeated : ∀ {X' : Type uX} {Y' : Type uY} {A' : Type uA} {B' : Type uB} {E' : Type uE}
    [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B'] [Fintype E'] [Nonempty E']
    (G : EdgeGame X' Y' A' B' E'),
    @RepeatedEdgeGame X' Y' A' B' E' _ _ _ _ _ G k (carrier G)
      (carrierFintype G) (carrierNonempty G)
  uniformMarginals : ∀ {X' : Type uX} {Y' : Type uY} {A' : Type uA} {B' : Type uB} {E' : Type uE}
    [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B'] [Fintype E'] [Nonempty E']
    (G : EdgeGame X' Y' A' B' E'),
    letI := carrierFintype G;
    letI := carrierNonempty G;
    HasUniformMarginals (repeated G)
  relabelCarrierEquiv : ∀
    {X' : Type uX} {Y' : Type uY} {A' : Type uA} {B' : Type uB} {E' : Type uE}
    [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B'] [Fintype E'] [Nonempty E']
    {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB} {E : Type uE}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E] [Nonempty E]
    (G : EdgeGame X Y A B E) (ex : X' ≃ X) (ey : Y' ≃ Y)
    (ea : A' ≃ A) (eb : B' ≃ B) (ee : E' ≃ E),
    carrier (relabelBasePresentation G ex ey ea eb ee) ≃ carrier G
  relabelCommutes : ∀
    {X' : Type uX} {Y' : Type uY} {A' : Type uA} {B' : Type uB} {E' : Type uE}
    [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B'] [Fintype E'] [Nonempty E']
    {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB} {E : Type uE}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E] [Nonempty E]
    (G : EdgeGame X Y A B E) (ex : X' ≃ X) (ey : Y' ≃ Y)
    (ea : A' ≃ A) (eb : B' ≃ B) (ee : E' ≃ E),
    letI := carrierFintype G;
    letI := carrierNonempty G;
    letI := carrierFintype (relabelBasePresentation G ex ey ea eb ee);
    letI := carrierNonempty (relabelBasePresentation G ex ey ea eb ee);
    repeated (relabelBasePresentation G ex ey ea eb ee) =
      relabelRepeatedPresentationWithCarrier (repeated G) ex ey ea eb ee
        (relabelCarrierEquiv G ex ey ea eb ee)
  sizeCap : ℕ → ℝ
  sizeBlowup_le : ∀ {X' : Type uX} {Y' : Type uY} {A' : Type uA} {B' : Type uB} {E' : Type uE}
    [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B'] [Fintype E'] [Nonempty E']
    (G : EdgeGame X' Y' A' B' E'),
    letI := carrierFintype G;
    letI := carrierNonempty G;
    sizeBlowup (repeated G) ≤ sizeCap (Fintype.card E')

/-- The finite profile obtained by evaluating a scheme on every `MRYFiniteCanonicalGame`. The
anchor types `X0 Y0 E0` are arbitrary finite types; they only fix the universe levels of the
scheme. -/
noncomputable def _root_.Games.EdgeGame.mryFiniteRepeatedEdgeProfileOfScheme
    {X0 Y0 E0 : Type}
    [Fintype X0] [Fintype Y0] [Fintype E0] [Nonempty E0]
    {Alphabet : Type uA} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    {k : ℕ}
    (scheme : MRYRepeatedEdgeScheme
      (X := X0) (Y := Y0) (A := Alphabet) (B := Alphabet) (E := E0) k) :
    MRYFiniteRepeatedEdgeProfile Alphabet k where
  carrier := fun _n G => scheme.carrier (MRYFiniteCanonicalGame.toEdgeGame G)
  carrierFintype := fun _n G => scheme.carrierFintype (MRYFiniteCanonicalGame.toEdgeGame G)
  carrierNonempty := fun _n G => scheme.carrierNonempty (MRYFiniteCanonicalGame.toEdgeGame G)
  repeated := fun _n G => scheme.repeated (MRYFiniteCanonicalGame.toEdgeGame G)
  uniformMarginals := fun _n G => scheme.uniformMarginals (MRYFiniteCanonicalGame.toEdgeGame G)

/-- The scheme law is exactly the commutation law used by the finite profile: it identifies the
repeated record on a relabeled canonical presentation with the carrier-aware transport of the
canonical record. -/
theorem _root_.Games.EdgeGame.mryFiniteRepeatedEdgeProfileOfScheme_relabel_commutes
    {X0 Y0 E0 : Type}
    [Fintype X0] [Fintype Y0] [Fintype E0] [Nonempty E0]
    {Alphabet : Type uA} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    {n k : ℕ}
    (scheme : MRYRepeatedEdgeScheme
      (X := X0) (Y := Y0) (A := Alphabet) (B := Alphabet) (E := E0) k)
    (G : MRYFiniteCanonicalGame n Alphabet)
    {X Y E : Type} {A B : Type uA}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Nonempty E]
    (ex : X ≃ Fin (G.1.val + 1)) (ey : Y ≃ Fin (G.2.1.val + 1))
    (ea : A ≃ Alphabet) (eb : B ≃ Alphabet) (ee : E ≃ Fin (n + 1)) :
    let P := mryFiniteRepeatedEdgeProfileOfScheme scheme
    letI := P.carrierFintype n G
    letI := P.carrierNonempty n G
    letI := scheme.carrierFintype
      (relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame G)
        ex ey ea eb ee)
    letI := scheme.carrierNonempty
      (relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame G)
        ex ey ea eb ee)
    scheme.repeated
        (relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame G)
          ex ey ea eb ee) =
      relabelRepeatedPresentationWithCarrier
        (P.repeated n G) ex ey ea eb ee
        (scheme.relabelCarrierEquiv
          (MRYFiniteCanonicalGame.toEdgeGame G) ex ey ea eb ee) := by
  let P := mryFiniteRepeatedEdgeProfileOfScheme scheme
  let := P.carrierFintype n G
  let := P.carrierNonempty n G
  let := scheme.carrierFintype (MRYFiniteCanonicalGame.toEdgeGame G)
  let := scheme.carrierNonempty (MRYFiniteCanonicalGame.toEdgeGame G)
  let := scheme.carrierFintype
    (relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame G)
      ex ey ea eb ee)
  let := scheme.carrierNonempty
    (relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame G)
      ex ey ea eb ee)
  change scheme.repeated
      (relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame G)
        ex ey ea eb ee) =
    relabelRepeatedPresentationWithCarrier
      (scheme.repeated (MRYFiniteCanonicalGame.toEdgeGame G)) ex ey ea eb ee
      (scheme.relabelCarrierEquiv
        (MRYFiniteCanonicalGame.toEdgeGame G) ex ey ea eb ee)
  exact scheme.relabelCommutes
    (MRYFiniteCanonicalGame.toEdgeGame G) ex ey ea eb ee

/-- The diagonal repetition of `G`: one copy of each base incidence, repeated in every
coordinate. Its size blowup is `1`; it serves as a concrete test case for the finite threshold. -/
noncomputable def _root_.Games.EdgeGame.diagonalRepeatedEdgeGame
    {X Y A B E : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Nonempty E]
    (G : EdgeGame X Y A B E) (k : ℕ) :
    RepeatedEdgeGame G k E where
  H :=
    { q := FDist.uniform E
      left := fun e _ => G.left e
      right := fun e _ => G.right e
      accept := fun e as bs => ∀ i, G.accept e (as i) (bs i) }
  source := fun e _ => e
  left_eq := by simp
  right_eq := by simp
  accept_eq := by
    intro e as bs
    rfl
  uniform := rfl

theorem _root_.Games.EdgeGame.diagonalRepeatedEdgeGame_uniformMarginals
    {X Y A B E : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Nonempty E]
    (G : EdgeGame X Y A B E) (k : ℕ) :
    HasUniformMarginals (diagonalRepeatedEdgeGame G k) := by
  intro i
  unfold sourceMarginal
  dsimp [diagonalRepeatedEdgeGame]
  change (FDist.uniform E).map id = FDist.uniform E
  exact FDist.map_id _

theorem _root_.Games.EdgeGame.diagonalRepeatedEdgeGame_sizeBlowup
    {X Y A B E : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Nonempty E]
    (G : EdgeGame X Y A B E) (k : ℕ) :
    sizeBlowup (diagonalRepeatedEdgeGame G k) = 1 := by
  rw [sizeBlowup_eq_card_ratio]
  have hE : (Fintype.card E : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card E ≠ 0)
  field_simp

/-- The diagonal scheme satisfies the paper's label-independence premise. The output carrier
changes along with the incidence presentation, so the comparison uses the full carrier-aware
transport of repeated records rather than only a size equality. -/
theorem _root_.Games.EdgeGame.diagonalRepeatedEdgeGame_relabel_commutes
    {X Y A B E X' Y' A' B' E' : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B'] [Fintype E']
    [Nonempty E] [Nonempty E']
    (G : EdgeGame X Y A B E) (k : ℕ)
    (ex : X' ≃ X) (ey : Y' ≃ Y) (ea : A' ≃ A) (eb : B' ≃ B)
    (ee : E' ≃ E) :
    diagonalRepeatedEdgeGame (relabelBasePresentation G ex ey ea eb ee) k =
      relabelRepeatedPresentationWithCarrier
        (diagonalRepeatedEdgeGame G k) ex ey ea eb ee ee := by
  rw [RepeatedEdgeGame.mk.injEq]
  constructor
  · rw [EdgeGame.mk.injEq]
    dsimp [diagonalRepeatedEdgeGame, relabelRepeatedPresentationWithCarrier,
      relabelBasePresentation]
    constructor
    · exact (uniform_map_equiv ee.symm).symm
    constructor
    · funext e'
      funext i
      rfl
    constructor
    · funext e'
      funext i
      rfl
    · funext e' as bs
      rfl
  · funext e'
    funext i
    dsimp [diagonalRepeatedEdgeGame, relabelRepeatedPresentationWithCarrier,
      relabelBasePresentation]
    simp

/-- The diagonal repetition as an `MRYRepeatedEdgeScheme`. -/
noncomputable def _root_.Games.EdgeGame.diagonalMRYRepeatedEdgeScheme
    {X Y A B E : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Nonempty E]
    (k : ℕ) :
    MRYRepeatedEdgeScheme (X := X) (Y := Y) (A := A) (B := B) (E := E) k where
  carrier := fun {X' Y' A' B' E'} _ _ _ _ _ _ _ => E'
  carrierFintype := fun _ => inferInstance
  carrierNonempty := fun _ => inferInstance
  repeated := by
    intro X' Y' A' B' E' iX' iY' iA' iB' iE' iNE' G
    exact diagonalRepeatedEdgeGame G k
  uniformMarginals := by
    intro X' Y' A' B' E' iX' iY' iA' iB' iE' iNE' G
    exact diagonalRepeatedEdgeGame_uniformMarginals G k
  relabelCarrierEquiv := by
    intro X' Y' A' B' E' iX' iY' iA' iB' iE' iNE'
      X Y A B E iX iY iA iB iE iNE G ex ey ea eb ee
    exact ee
  relabelCommutes := by
    intro X' Y' A' B' E' iX' iY' iA' iB' iE' iNE'
      X Y A B E iX iY iA iB iE iNE G ex ey ea eb ee
    simpa using diagonalRepeatedEdgeGame_relabel_commutes G k ex ey ea eb ee
  sizeCap := fun _ => 1
  sizeBlowup_le := by
    intro X' Y' A' B' E' iX' iY' iA' iB' iE' iNE' G
    exact le_of_eq (diagonalRepeatedEdgeGame_sizeBlowup G k)

theorem _root_.Games.EdgeGame.diagonalMRYRepeatedEdgeScheme_sizeCap
    {X Y A B E : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Nonempty E]
    (k : ℕ) :
    (diagonalMRYRepeatedEdgeScheme (X := X) (Y := Y) (A := A) (B := B) (E := E) k).sizeCap
      (Fintype.card E) = 1 := by
  rfl

/-- The diagonal scheme as a varying-endpoint finite profile. Its output carrier is the incidence
type, so every presentation keeps its edge count, and the uniform-marginal and repeated-record laws
hold exactly. -/
noncomputable def _root_.Games.EdgeGame.diagonalMRYFiniteRepeatedEdgeProfile
    (Alphabet : Type*) (k : ℕ)
    [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet] :
    MRYFiniteRepeatedEdgeProfile Alphabet k where
  carrier := fun n _ => Fin (n + 1)
  carrierFintype := fun _ _ => inferInstance
  carrierNonempty := fun _ _ => inferInstance
  repeated := fun n G =>
    diagonalRepeatedEdgeGame (MRYFiniteCanonicalGame.toEdgeGame G) k
  uniformMarginals := by
    intro n G
    exact diagonalRepeatedEdgeGame_uniformMarginals
      (MRYFiniteCanonicalGame.toEdgeGame G) k

theorem _root_.Games.EdgeGame.diagonalMRYFiniteRepeatedEdgeProfile_sizeBlowup
    (Alphabet : Type*) (k n : ℕ)
    [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    (G : MRYFiniteCanonicalGame n Alphabet) :
    let P := diagonalMRYFiniteRepeatedEdgeProfile Alphabet k
    letI := P.carrierFintype n G
    letI := P.carrierNonempty n G
    sizeBlowup (P.repeated n G) = 1 := by
  let P := diagonalMRYFiniteRepeatedEdgeProfile Alphabet k
  change sizeBlowup (diagonalRepeatedEdgeGame
    (MRYFiniteCanonicalGame.toEdgeGame G) k) = 1
  exact diagonalRepeatedEdgeGame_sizeBlowup
    (MRYFiniteCanonicalGame.toEdgeGame G) k

theorem _root_.Games.EdgeGame.diagonalMRYFiniteProfileSizeBlowup_eq_one
    (Alphabet : Type*) (k n : ℕ)
    [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet] :
    mryFiniteProfileSizeBlowup (diagonalMRYFiniteRepeatedEdgeProfile Alphabet k) n = 1 := by
  classical
  let P := diagonalMRYFiniteRepeatedEdgeProfile Alphabet k
  let S : Finset ℝ :=
    Finset.univ.image (fun G : MRYFiniteCanonicalGame n Alphabet =>
      letI := P.carrierFintype n G
      letI := P.carrierNonempty n G
      sizeBlowup (P.repeated n G))
  have hS : S.Nonempty := by
    change (Finset.univ.image (fun G : MRYFiniteCanonicalGame n Alphabet =>
      letI := P.carrierFintype n G
      letI := P.carrierNonempty n G
      sizeBlowup (P.repeated n G))).Nonempty
    exact Finset.image_nonempty.mpr
      ⟨MRYFiniteCanonicalGame.default, Finset.mem_univ _⟩
  have hdef : mryFiniteProfileSizeBlowup P n = S.max' hS := by
    simp [mryFiniteProfileSizeBlowup, S]
  rw [hdef]
  apply le_antisymm
  · apply Finset.max'_le S hS
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨G, hG, rfl⟩
    change sizeBlowup (diagonalRepeatedEdgeGame
      (MRYFiniteCanonicalGame.toEdgeGame G) k) ≤ 1
    rw [diagonalRepeatedEdgeGame_sizeBlowup]
  · have himage : (1 : ℝ) ∈ S := by
      change (1 : ℝ) ∈ Finset.univ.image (fun G : MRYFiniteCanonicalGame n Alphabet =>
        letI := P.carrierFintype n G
        letI := P.carrierNonempty n G
        sizeBlowup (P.repeated n G))
      refine Finset.mem_image.mpr ⟨MRYFiniteCanonicalGame.default,
        Finset.mem_univ _, ?_⟩
      change sizeBlowup (diagonalRepeatedEdgeGame
        (MRYFiniteCanonicalGame.toEdgeGame
          (MRYFiniteCanonicalGame.default : MRYFiniteCanonicalGame n Alphabet)) k) = 1
      rw [diagonalRepeatedEdgeGame_sizeBlowup]
    exact Finset.le_max' S 1 himage

/-- The fixed-universe analogue of the paper's maximum over games of a given size: the maximum
size blowup of a scheme over all `MRYUniformBaseGame X Y E Alphabet`. The two nonemptiness
witnesses only ensure that this finite universe is nonempty; they are not properties of the
repetition scheme. -/
noncomputable def _root_.Games.EdgeGame.mryFixedUniverseSizeBlowup
    {X Y E Alphabet : Type*}
    [Fintype X] [Fintype Y] [Fintype E] [Fintype Alphabet]
    [Nonempty E]
    {k : ℕ}
    (hX : Nonempty X) (hY : Nonempty Y)
    (scheme : MRYRepeatedEdgeScheme
      (X := X) (Y := Y) (A := Alphabet) (B := Alphabet) (E := E) k) : ℝ :=
  letI := hX
  letI := hY
  let g : MRYUniformBaseGame X Y E Alphabet :=
    (fun _ => Classical.choice hX,
      fun _ => Classical.choice hY,
      fun _ _ _ => false)
  letI : Nonempty (MRYUniformBaseGame X Y E Alphabet) := ⟨g⟩
  (Finset.univ.image (fun G =>
    letI := scheme.carrierFintype (MRYUniformBaseGame.toEdgeGame G)
    letI := scheme.carrierNonempty (MRYUniformBaseGame.toEdgeGame G)
    sizeBlowup (scheme.repeated (MRYUniformBaseGame.toEdgeGame G)))).max'
    (by
      exact Finset.image_nonempty.mpr ⟨g, Finset.mem_univ _⟩)

theorem _root_.Games.EdgeGame.sizeBlowup_le_mryFixedUniverseSizeBlowup
    {X Y E Alphabet : Type*}
    [Fintype X] [Fintype Y] [Fintype E] [Fintype Alphabet]
    [Nonempty E]
    {k : ℕ}
    (hX : Nonempty X) (hY : Nonempty Y)
    (scheme : MRYRepeatedEdgeScheme
      (X := X) (Y := Y) (A := Alphabet) (B := Alphabet) (E := E) k)
    (G : MRYUniformBaseGame X Y E Alphabet) :
    letI := scheme.carrierFintype (MRYUniformBaseGame.toEdgeGame G)
    letI := scheme.carrierNonempty (MRYUniformBaseGame.toEdgeGame G)
    sizeBlowup (scheme.repeated (MRYUniformBaseGame.toEdgeGame G)) ≤
      mryFixedUniverseSizeBlowup hX hY scheme := by
  classical
  dsimp [mryFixedUniverseSizeBlowup]
  apply Finset.le_max'
  exact Finset.mem_image.mpr ⟨G, Finset.mem_univ G, rfl⟩

/-- The event that an edge lies in the rectangle `S × T` of visible questions. -/
def _root_.Games.EdgeGame.rectangleEvent (G : EdgeGame X Y A B E) (S : Finset X) (T : Finset Y) (e : E) : Prop :=
  G.left e ∈ S ∧ G.right e ∈ T

/-- The mass of a visible rectangle in an explicit-edge game. -/
def _root_.Games.EdgeGame.rectangleMassNNReal (G : EdgeGame X Y A B E) (S : Finset X) (T : Finset Y) : NNReal :=
  G.q.probNNReal (G.rectangleEvent S T)

/-- The mass of a visible rectangle, as a real number. -/
def _root_.Games.EdgeGame.rectangleMass (G : EdgeGame X Y A B E) (S : Finset X) (T : Finset Y) : ℝ :=
  G.rectangleMassNNReal S T

/-- The game conditioned on a non-null visible rectangle. -/
def _root_.Games.EdgeGame.onRectangle (G : EdgeGame X Y A B E) (S : Finset X) (T : Finset Y)
    (h : G.rectangleMassNNReal S T ≠ 0) : EdgeGame X Y A B E where
  q := G.q.cond (G.rectangleEvent S T) h
  left := G.left
  right := G.right
  accept := G.accept

/-- MRY fortification (Definition 4.2 of the paper): every rectangle of relative size at least
`δ` on both sides has value at most the base value plus `ε`. -/
def _root_.Games.EdgeGame.IsFortified (G : EdgeGame X Y A B E) [Nonempty A] [Nonempty B]
    (δ ε : ℝ) : Prop :=
  ∀ (S : Finset X) (T : Finset Y),
    δ * (Fintype.card X : ℝ) ≤ S.card ∧
      δ * (Fintype.card Y : ℝ) ≤ T.card →
    ∀ h : G.rectangleMassNNReal S T ≠ 0,
      (G.onRectangle S T h).value ≤ G.value + ε

/-- Number of incidences in a rectangle, counting parallel edges separately. -/
def _root_.Games.EdgeGame.rectangleEdgeCount (G : EdgeGame X Y A B E) (S : Finset X) (T : Finset Y) : ℕ :=
  (Finset.univ.filter (G.rectangleEvent S T)).card

/-- The number of incidences at a left question. -/
noncomputable def _root_.Games.EdgeGame.leftDegree (G : EdgeGame X Y A B E) (x : X) : ℕ :=
  (Finset.univ.filter (fun e => G.left e = x)).card

/-- The number of incidences at a right question. -/
noncomputable def _root_.Games.EdgeGame.rightDegree (G : EdgeGame X Y A B E) (y : Y) : ℕ :=
  (Finset.univ.filter (fun e => G.right e = y)).card

/-- The underlying incidence multigraph is `d`-regular on both sides. -/
def _root_.Games.EdgeGame.IsBiregular (G : EdgeGame X Y A B E) (d : ℕ) : Prop :=
  (∀ x, G.leftDegree x = d) ∧ ∀ y, G.rightDegree y = d

/-! ### The random-matching carrier of Appendix D

The union of `d` perfect matchings is represented by the incidence carrier
`Fin d × Fin t`: the first coordinate records the matching and the second records its left
endpoint.  Keeping the matching index in the carrier is what preserves parallel edges. -/

/-- The explicit-edge game generated by a family of perfect matchings on `[t] × [t]`. -/
noncomputable def _root_.Games.EdgeGame.matchingGame
    {A B : Type*} [Fintype A] [Fintype B]
    {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    (perms : Fin d → Equiv.Perm (Fin t))
    (accept : (Fin d × Fin t) → A → B → Prop) :
    EdgeGame (Fin t) (Fin t) A B (Fin d × Fin t) := by
  let : Nonempty (Fin d × Fin t) := ⟨(⟨0, hd⟩, ⟨0, ht⟩)⟩
  exact
    { q := FDist.uniform (Fin d × Fin t)
      left := fun e => e.2
      right := fun e => perms e.1 e.2
      accept := accept }

@[simp]
theorem _root_.Games.EdgeGame.matchingGame_left
    {A B : Type*} [Fintype A] [Fintype B]
    {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    (perms : Fin d → Equiv.Perm (Fin t))
    (accept : (Fin d × Fin t) → A → B → Prop) (e : Fin d × Fin t) :
    (matchingGame hd ht perms accept).left e = e.2 := by
  rfl

@[simp]
theorem _root_.Games.EdgeGame.matchingGame_right
    {A B : Type*} [Fintype A] [Fintype B]
    {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    (perms : Fin d → Equiv.Perm (Fin t))
    (accept : (Fin d × Fin t) → A → B → Prop) (e : Fin d × Fin t) :
    (matchingGame hd ht perms accept).right e = perms e.1 e.2 := by
  rfl

/-- The matching carrier has exactly `d` incidences at each left and right question. -/
theorem _root_.Games.EdgeGame.matchingGame_isBiregular
    {A B : Type*} [Fintype A] [Fintype B]
    {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    (perms : Fin d → Equiv.Perm (Fin t))
    (accept : (Fin d × Fin t) → A → B → Prop) :
    (matchingGame hd ht perms accept).IsBiregular d := by
  constructor
  · intro x
    unfold leftDegree
    rw [Finset.filter_congr_decidable]
    have hcard :
        (Finset.univ.filter
            (fun e : Fin d × Fin t =>
              (matchingGame hd ht perms accept).left e = x)).card =
          (Finset.univ : Finset (Fin d)).card := by
      refine Finset.card_bij
        (s := Finset.univ.filter
          (fun e : Fin d × Fin t =>
            (matchingGame hd ht perms accept).left e = x))
        (t := Finset.univ) (fun e _ => e.1) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_univ]
      · intro e₁ he₁ e₂ he₂ he
        apply Prod.ext he
        have h₁ := (Finset.mem_filter.mp he₁).2
        have h₂ := (Finset.mem_filter.mp he₂).2
        simpa only [matchingGame_left] using h₁.trans h₂.symm
      · intro j hj
        refine ⟨(j, x), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, matchingGame_left]
    simpa using hcard
  · intro y
    unfold rightDegree
    rw [Finset.filter_congr_decidable]
    have hcard :
        (Finset.univ.filter
            (fun e : Fin d × Fin t =>
              (matchingGame hd ht perms accept).right e = y)).card =
          (Finset.univ : Finset (Fin d)).card := by
      refine Finset.card_bij
        (s := Finset.univ.filter
          (fun e : Fin d × Fin t =>
            (matchingGame hd ht perms accept).right e = y))
        (t := Finset.univ) (fun e _ => e.1) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_univ]
      · intro e₁ he₁ e₂ he₂ he
        apply Prod.ext he
        have h₁ := (Finset.mem_filter.mp he₁).2
        have h₂ := (Finset.mem_filter.mp he₂).2
        apply (perms e₁.1).injective
        have h₂' : (perms e₁.1) e₂.2 = y := by
          rw [he]
          exact h₂
        simpa only [matchingGame_right] using h₁.trans h₂'.symm
      · intro j hj
        refine ⟨(j, (perms j).symm y), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, matchingGame_right]
        exact (perms j).apply_symm_apply y
    simpa using hcard

/-! ### Appendix D (random games are fortified): the constraint index -/

/-- All rectangle and two-prover assignment choices in the random-CSP sample. -/
abbrev _root_.Games.EdgeGame.rectangleAssignmentIndex (t : ℕ) (A B : Type*) :=
  Finset (Fin t) × Finset (Fin t) × (Fin t → A) × (Fin t → B)

/-- The rectangle-size qualification used before the constraint union bound. -/
def _root_.Games.EdgeGame.rectangleAssignmentQualifies {t : ℕ} {A B : Type*} (δ : ℝ)
    (q : rectangleAssignmentIndex t A B) : Prop :=
  δ * (t : ℝ) ≤ (q.1.card : ℝ) ∧ δ * (t : ℝ) ≤ (q.2.1.card : ℝ)

/-- The explicit incidence carrier of a rectangle in a union of matching permutations. -/
def _root_.Games.EdgeGame.matchingRectangleCarrier {d t : ℕ}
    (perms : Fin d → Equiv.Perm (Fin t))
    (S T : Finset (Fin t)) : Finset (Fin d × Fin t) :=
  Finset.univ.filter (fun e => e.2 ∈ S ∧ perms e.1 e.2 ∈ T)

/-! ### Appendix D: fixed-assignment constraint tail

The random constraint table is sampled coordinatewise, so a fixed assignment sees one independent
Bernoulli coordinate for each incidence in the selected rectangle.  The theorems below isolate
this Chernoff step of Claim D.5; the random-CSP theorem instantiates the incidence type with the
rectangle edge carrier and the bits with the assignment-selected constraint memberships. -/

/-- The real indicator associated with a Boolean constraint-membership bit. -/
def _root_.Games.EdgeGame.constraintBitValue (b : Bool) : ℝ := if b = true then 1 else 0

/-- The number of successful incidences in a fixed assignment's Bernoulli sample. -/
def _root_.Games.EdgeGame.constraintSuccessCount {ι : Type*} [Fintype ι] (ω : ι → Bool) : ℝ :=
  ∑ i, constraintBitValue (ω i)

/-- The successful-incidence count on a finite edge carrier and fixed label functions. -/
def _root_.Games.EdgeGame.finsetConstraintSuccessCount {E A B : Type*}
    (W : Finset E) (ω : (E × (A × B)) → Bool)
    (labelA : E → A) (labelB : E → B) : ℝ :=
  ∑ e ∈ W, constraintBitValue (ω (e, (labelA e, labelB e)))

/-- The bad fixed-assignment event of Claim D.5 of the paper, for a qualifying rectangle.

The constraint table is global; this event selects the label pair dictated by the assignment
at each explicit matching incidence. -/
def _root_.Games.EdgeGame.matchingRectangleConstraintBad {d t : ℕ} {A B : Type*}
    (perms : Fin d → Equiv.Perm (Fin t)) (β η δ : ℝ)
    (ω : ((Fin d × Fin t) × (A × B)) → Bool)
    (q : {q : rectangleAssignmentIndex t A B // rectangleAssignmentQualifies δ q}) : Prop :=
  let W := matchingRectangleCarrier perms q.1.1 q.1.2.1
  β * (W.card : ℝ) + η * (W.card : ℝ) <
    finsetConstraintSuccessCount W ω
      (fun e => q.1.2.2.1 e.2)
      (fun e => q.1.2.2.2 (perms e.1 e.2))

/-- The lower-tail half of the two-sided fixed-assignment event. -/
def _root_.Games.EdgeGame.matchingRectangleConstraintBadLower {d t : ℕ} {A B : Type*}
    (perms : Fin d → Equiv.Perm (Fin t)) (β η δ : ℝ)
    (ω : ((Fin d × Fin t) × (A × B)) → Bool)
    (q : {q : rectangleAssignmentIndex t A B // rectangleAssignmentQualifies δ q}) : Prop :=
  let W := matchingRectangleCarrier perms q.1.1 q.1.2.1
  finsetConstraintSuccessCount W ω
      (fun e => q.1.2.2.1 e.2)
      (fun e => q.1.2.2.2 (perms e.1 e.2)) <
    β * (W.card : ℝ) - η * (W.card : ℝ)

/-- The two-sided fixed-assignment event of Claim D.5. -/
def _root_.Games.EdgeGame.matchingRectangleConstraintBadTwoSided {d t : ℕ} {A B : Type*}
    (perms : Fin d → Equiv.Perm (Fin t)) (β η δ : ℝ)
    (ω : ((Fin d × Fin t) × (A × B)) → Bool)
    (q : {q : rectangleAssignmentIndex t A B // rectangleAssignmentQualifies δ q}) : Prop :=
  matchingRectangleConstraintBadLower perms β η δ ω q ∨
    matchingRectangleConstraintBad perms β η δ ω q

/-- A global random constraint table, with one independent bit for every incidence and label pair.

The table is flattened to `E × (A × B)` so that a fixed assignment is an injective coordinate
projection.  The Boolean value at `(e, (a, b))` says whether that label pair belongs to the
constraint carried by incidence `e`. -/
noncomputable def _root_.Games.EdgeGame.randomConstraintTable
    {E A B : Type*} [Fintype E] [DecidableEq E]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (β : NNReal) (hβ : β ≤ 1) : FDist ((E × (A × B)) → Bool) :=
  FDist.pi (fun _ : E × (A × B) => PCP.FDist.noiseBit β hβ)

/-- The selected membership bits for a fixed assignment on an incidence-indexed carrier. -/
def _root_.Games.EdgeGame.selectedConstraintBits
    {E A B ι : Type*}
    (ω : (E × (A × B)) → Bool) (edge : ι → E)
    (labelA : ι → A) (labelB : ι → B) : ι → Bool :=
  fun i => ω (edge i, (labelA i, labelB i))

/-- A fixed assignment sees independent Bernoulli bits in one global random constraint table. -/
lemma _root_.Games.EdgeGame.randomConstraintTable_selected_bits
    {E A B ι : Type*} [Fintype E] [DecidableEq E]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype ι] [DecidableEq ι]
    (β : NNReal) (hβ : β ≤ 1) (edge : ι → E)
    (labelA : ι → A) (labelB : ι → B) (hedge : Function.Injective edge) :
    (randomConstraintTable β hβ).map
        (selectedConstraintBits · edge labelA labelB) =
      FDist.pi (fun _ : ι => PCP.FDist.noiseBit β hβ) := by
  let g : ι → E × (A × B) := fun i => (edge i, (labelA i, labelB i))
  have hg : Function.Injective g := by
    intro i j hij
    apply hedge
    exact congrArg Prod.fst hij
  change (FDist.pi (fun _ : E × (A × B) => PCP.FDist.noiseBit β hβ)).map
      (fun ω i => ω (g i)) = _
  exact FDist.pi_map_injective_bool (fun _ : E × (A × B) => PCP.FDist.noiseBit β hβ) g hg

lemma _root_.Games.EdgeGame.noiseBit_constraintBitValue_integral (β : NNReal) (hβ : β ≤ 1) :
    ∫ b : Bool, constraintBitValue b ∂FDist.toMeasure
      (PCP.FDist.noiseBit β hβ) = β := by
  rw [FDist.integral_toMeasure]
  rw [Fintype.sum_bool]
  simp [constraintBitValue, PCP.FDist.noiseBit]

lemma _root_.Games.EdgeGame.fixed_assignment_constraint_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι]
    (β : NNReal) (hβ : β ≤ 1) (η : ℝ) (hη : 0 ≤ η) :
    (FDist.pi (fun _ : ι => PCP.FDist.noiseBit β hβ)).prob
        (fun ω => (β : ℝ) * (Fintype.card ι : ℝ) +
          η * (Fintype.card ι : ℝ) < constraintSuccessCount ω) ≤
      Real.exp (-2 * η ^ (2 : ℕ) * (Fintype.card ι : ℝ)) := by
  classical
  let κ : ∀ _ : ι, FDist Bool := fun _ => PCP.FDist.noiseBit β hβ
  let μ : FDist (ι → Bool) := FDist.pi κ
  let P : Measure (ι → Bool) := Measure.pi (fun i => FDist.toMeasure (κ i))
  have hP : FDist.toMeasure μ = P := by
    dsimp [μ, P]
    exact FDist.toMeasure_pi κ
  have hmean (i : ι) :
      ∫ ω, constraintBitValue (ω i) ∂P = (β : ℝ) := by
    dsimp [P]
    rw [MeasureTheory.integral_comp_eval
      (μ := fun j : ι => FDist.toMeasure (κ j)) (i := i)
      (f := constraintBitValue)
      ((measurable_of_finite (constraintBitValue : Bool → ℝ)).aestronglyMeasurable)]
    simpa [κ] using noiseBit_constraintBitValue_integral β hβ
  have h_indep_raw :
      iIndepFun (fun i (ω : ι → Bool) => constraintBitValue (ω i)) P := by
    dsimp [P]
    apply iIndepFun_pi
    intro i
    exact (measurable_of_finite (constraintBitValue : Bool → ℝ)).aemeasurable
  let X : ι → (ι → Bool) → ℝ := fun i ω =>
    constraintBitValue (ω i) - ∫ z, constraintBitValue (z i) ∂P
  have h_indep : iIndepFun X P := by
    have h := h_indep_raw.comp
      (fun i b => b - ∫ z, constraintBitValue (z i) ∂P)
      (by
        intro i
        fun_prop)
    simpa [X, Function.comp_def] using h
  have h_subG (i : ι) :
      ProbabilityTheory.HasSubgaussianMGF (X i) ((1 : NNReal) / 4) P := by
    have h := hasSubgaussianMGF_of_mem_Icc
      (μ := P) (X := fun ω => constraintBitValue (ω i)) (a := (0 : ℝ)) (b := 1)
      (measurable_of_finite (fun ω : ι → Bool => constraintBitValue (ω i))).aemeasurable
      (by
        filter_upwards [] with ω
        cases h : ω i <;> simp [constraintBitValue])
    convert h using 1; norm_num [X, hmean i]
  have htail :
      P.real {ω | η * (Fintype.card ι : ℝ) ≤
        ∑ i ∈ (Finset.univ : Finset ι), X i ω} ≤
        Real.exp (-(η * (Fintype.card ι : ℝ)) ^ (2 : ℕ) /
          (2 * ∑ i ∈ (Finset.univ : Finset ι), (1 : NNReal) / 4)) := by
    apply HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (μ := P) (X := X)
      (c := fun _ => (1 : NNReal) / 4) (s := Finset.univ) h_indep
    · intro i hi
      simpa using h_subG i
    · positivity
  have hsum (ω : ι → Bool) :
      ∑ i ∈ (Finset.univ : Finset ι), X i ω =
        constraintSuccessCount ω - (β : ℝ) * (Fintype.card ι : ℝ) := by
    simp [X, constraintSuccessCount, hmean, Finset.sum_sub_distrib]
    ring
  have hcard : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have htail' :
      P.real {ω | η * (Fintype.card ι : ℝ) ≤
        ∑ i ∈ (Finset.univ : Finset ι), X i ω} ≤
        Real.exp (-2 * η ^ (2 : ℕ) * (Fintype.card ι : ℝ)) := by
    calc
      _ ≤ Real.exp (-(η * (Fintype.card ι : ℝ)) ^ (2 : ℕ) /
          (2 * ∑ i ∈ (Finset.univ : Finset ι), (1 : NNReal) / 4)) := htail
      _ = Real.exp (-2 * η ^ (2 : ℕ) * (Fintype.card ι : ℝ)) := by
        congr 1
        simp [Finset.sum_const]
        field_simp [ne_of_gt hcard]
        ring
  have hsubset :
      {ω | (β : ℝ) * (Fintype.card ι : ℝ) +
          η * (Fintype.card ι : ℝ) < constraintSuccessCount ω} ⊆
        {ω | η * (Fintype.card ι : ℝ) ≤
          ∑ i ∈ (Finset.univ : Finset ι), X i ω} := by
    intro ω hω
    change η * (Fintype.card ι : ℝ) ≤
      ∑ i ∈ (Finset.univ : Finset ι), X i ω
    change (β : ℝ) * (Fintype.card ι : ℝ) +
      η * (Fintype.card ι : ℝ) < constraintSuccessCount ω at hω
    rw [hsum]
    linarith
  have hprob :
      μ.prob (fun ω => (β : ℝ) * (Fintype.card ι : ℝ) +
          η * (Fintype.card ι : ℝ) < constraintSuccessCount ω) ≤
        Real.exp (-2 * η ^ (2 : ℕ) * (Fintype.card ι : ℝ)) := by
    calc
      μ.prob (fun ω => (β : ℝ) * (Fintype.card ι : ℝ) +
          η * (Fintype.card ι : ℝ) < constraintSuccessCount ω) =
          (FDist.toMeasure μ).real {ω | (β : ℝ) * (Fintype.card ι : ℝ) +
            η * (Fintype.card ι : ℝ) < constraintSuccessCount ω} :=
        FDist.prob_eq_toMeasure_real μ _
      _ = P.real {ω | (β : ℝ) * (Fintype.card ι : ℝ) +
            η * (Fintype.card ι : ℝ) < constraintSuccessCount ω} := by rw [hP]
      _ ≤ P.real {ω | η * (Fintype.card ι : ℝ) ≤
          ∑ i ∈ (Finset.univ : Finset ι), X i ω} := measureReal_mono hsubset
      _ ≤ Real.exp (-2 * η ^ (2 : ℕ) * (Fintype.card ι : ℝ)) := htail'
  simpa [μ, κ] using hprob

/-- The lower-tail half of the fixed-assignment Chernoff estimate of Claim D.5, obtained from the
same globally sampled table by complementing every selected membership bit. -/
lemma _root_.Games.EdgeGame.fixed_assignment_constraint_lower_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι]
    (β : NNReal) (hβ : β ≤ 1) (η : ℝ) (hη : 0 ≤ η) :
    (FDist.pi (fun _ : ι => PCP.FDist.noiseBit β hβ)).prob
        (fun ω => constraintSuccessCount ω <
          (β : ℝ) * (Fintype.card ι : ℝ) - η * (Fintype.card ι : ℝ)) ≤
      Real.exp (-2 * η ^ (2 : ℕ) * (Fintype.card ι : ℝ)) := by
  let notBits : (ι → Bool) → (ι → Bool) := fun ω i => !(ω i)
  have hnotMap :
      (FDist.pi (fun _ : ι => PCP.FDist.noiseBit β hβ)).map notBits =
        FDist.pi (fun _ : ι => PCP.FDist.noiseBit (1 - β) (tsub_le_self)) := by
    apply FDist.ext
    intro ω
    rw [FDist.map_apply]
    unfold FDist.probNNReal
    rw [Finset.sum_eq_single (fun i : ι => !(ω i))]
    · have hnotnot : (fun i : ι => !!ω i) = ω := by
        funext i
        simp
      dsimp [notBits]
      simp only [hnotnot, ite_true]
      apply Fintype.prod_congr
      intro i
      by_cases h : ω i
      · simp [h, PCP.FDist.noiseBit]
      · simp [h, PCP.FDist.noiseBit]
        exact (tsub_tsub_cancel_of_le hβ).symm
    · intro xs _hxs hxs
      have hne : (fun i : ι => !(xs i)) ≠ ω := by
        intro heq
        apply hxs
        funext i
        have hi := congrFun heq i
        have hi' := congrArg Bool.not hi
        simpa using hi'
      simp [notBits, hne]
    · intro hmem
      simp at hmem
  have hcount (ω : ι → Bool) :
      constraintSuccessCount (notBits ω) =
        (Fintype.card ι : ℝ) - constraintSuccessCount ω := by
    have hbit (b : Bool) : constraintBitValue (!b) = 1 - constraintBitValue b := by
      cases b <;> simp [constraintBitValue]
    unfold constraintSuccessCount
    calc
      (∑ i, constraintBitValue (!(ω i))) =
          ∑ i, (1 - constraintBitValue (ω i)) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hbit (ω i)
      _ = (Fintype.card ι : ℝ) - ∑ i, constraintBitValue (ω i) := by
            rw [Finset.sum_sub_distrib]
            simp
  let E : (ι → Bool) → Prop := fun bits =>
    ((1 - β : NNReal) : ℝ) * (Fintype.card ι : ℝ) +
        η * (Fintype.card ι : ℝ) < constraintSuccessCount bits
  have hevent (ω : ι → Bool) :
      constraintSuccessCount ω <
          (β : ℝ) * (Fintype.card ι : ℝ) - η * (Fintype.card ι : ℝ) ↔
        E (notBits ω) := by
    dsimp [E]
    rw [hcount]
    have hid :
        (((1 - β : NNReal) : ℝ) * (Fintype.card ι : ℝ) +
            η * (Fintype.card ι : ℝ)) =
          (Fintype.card ι : ℝ) -
            ((β : ℝ) * (Fintype.card ι : ℝ) -
              η * (Fintype.card ι : ℝ)) := by
      rw [NNReal.coe_sub hβ]
      norm_num
      ring
    rw [hid]
    constructor <;> intro h <;> linarith
  calc
    _ = (FDist.pi (fun _ : ι => PCP.FDist.noiseBit β hβ)).prob
        (fun ω => E (notBits ω)) := by
          apply FDist.prob_congr
          intro ω
          exact hevent ω
    _ = ((FDist.pi (fun _ : ι => PCP.FDist.noiseBit β hβ)).map notBits).prob E := by
          rw [FDist.prob_map_preimage]
    _ = (FDist.pi (fun _ : ι => PCP.FDist.noiseBit (1 - β) (tsub_le_self))).prob E := by
          rw [hnotMap]
    _ ≤ Real.exp (-2 * η ^ (2 : ℕ) * (Fintype.card ι : ℝ)) := by
          exact fixed_assignment_constraint_tail (1 - β) tsub_le_self η hη

/-- The fixed-assignment tail bound under the one globally sampled random constraint table. -/
lemma _root_.Games.EdgeGame.randomConstraintTable_fixed_assignment_tail
    {E A B ι : Type*} [Fintype E] [DecidableEq E]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (β : NNReal) (hβ : β ≤ 1) (η : ℝ) (hη : 0 ≤ η)
    (edge : ι → E) (labelA : ι → A) (labelB : ι → B)
    (hedge : Function.Injective edge) :
    (randomConstraintTable β hβ).prob
        (fun ω => (β : ℝ) * (Fintype.card ι : ℝ) +
          η * (Fintype.card ι : ℝ) <
            constraintSuccessCount (selectedConstraintBits ω edge labelA labelB)) ≤
      Real.exp (-2 * η ^ (2 : ℕ) * (Fintype.card ι : ℝ)) := by
  rw [← FDist.prob_map_preimage (randomConstraintTable β hβ)
    (selectedConstraintBits · edge labelA labelB)
    (fun bits : ι → Bool => (β : ℝ) * (Fintype.card ι : ℝ) +
      η * (Fintype.card ι : ℝ) < constraintSuccessCount bits)]
  rw [randomConstraintTable_selected_bits β hβ edge labelA labelB hedge]
  exact fixed_assignment_constraint_tail β hβ η hη

/-- The tail bound written directly for a nonempty finite incidence carrier. -/
lemma _root_.Games.EdgeGame.randomConstraintTable_finset_tail
    {E A B : Type*} [Fintype E] [DecidableEq E]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (β : NNReal) (hβ : β ≤ 1) (η : ℝ) (hη : 0 ≤ η)
    (W : Finset E) (hW : W.Nonempty)
    (labelA : E → A) (labelB : E → B) :
    (randomConstraintTable β hβ).prob
        (fun ω => (β : ℝ) * (W.card : ℝ) + η * (W.card : ℝ) <
          finsetConstraintSuccessCount W ω labelA labelB) ≤
      Real.exp (-2 * η ^ (2 : ℕ) * (W.card : ℝ)) := by
  obtain ⟨e, he⟩ := hW
  have hnonemptyW : Nonempty W := ⟨⟨e, he⟩⟩
  have h := @randomConstraintTable_fixed_assignment_tail E A B W
    _ _ _ _ _ _ _ _ hnonemptyW β hβ η hη
    (edge := fun e : W => (e : E))
    (labelA := fun e : W => labelA (e : E))
    (labelB := fun e : W => labelB (e : E)) Subtype.val_injective
  have hsum (ω : (E × (A × B)) → Bool) :
      constraintSuccessCount
          (selectedConstraintBits ω (fun e : W => (e : E))
            (fun e : W => labelA (e : E)) (fun e : W => labelB (e : E))) =
        finsetConstraintSuccessCount W ω labelA labelB := by
    change (∑ i ∈ W.attach, constraintBitValue
        (ω (↑i, (labelA (↑i), labelB (↑i))))) = _
    unfold finsetConstraintSuccessCount
    exact Finset.sum_attach W (fun e : E =>
      constraintBitValue (ω (e, (labelA e, labelB e))))
  calc
    _ = (randomConstraintTable β hβ).prob
        (fun ω => (β : ℝ) * (Fintype.card W : ℝ) +
          η * (Fintype.card W : ℝ) <
            constraintSuccessCount
              (selectedConstraintBits ω (fun e : W => (e : E))
                (fun e : W => labelA (e : E)) (fun e : W => labelB (e : E)))) := by
      apply FDist.prob_congr
      intro ω
      simp only [hsum ω, Fintype.card_coe]
    _ ≤ _ := by simpa only [Fintype.card_coe] using h

/-- The lower-tail bound written directly for a nonempty finite incidence carrier. -/
lemma _root_.Games.EdgeGame.randomConstraintTable_finset_lower_tail
    {E A B : Type*} [Fintype E] [DecidableEq E]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (β : NNReal) (hβ : β ≤ 1) (η : ℝ) (hη : 0 ≤ η)
    (W : Finset E) (hW : W.Nonempty)
    (labelA : E → A) (labelB : E → B) :
    (randomConstraintTable β hβ).prob
        (fun ω => finsetConstraintSuccessCount W ω labelA labelB <
          (β : ℝ) * (W.card : ℝ) - η * (W.card : ℝ)) ≤
      Real.exp (-2 * η ^ (2 : ℕ) * (W.card : ℝ)) := by
  obtain ⟨e, he⟩ := hW
  have hnonemptyW : Nonempty W := ⟨⟨e, he⟩⟩
  let f : ((E × (A × B)) → Bool) → (W → Bool) := fun ω =>
    selectedConstraintBits ω
      (fun e : W => (e : E))
      (fun e : W => labelA (e : E))
      (fun e : W => labelB (e : E))
  have hfixed := @fixed_assignment_constraint_lower_tail W _ _ hnonemptyW β hβ η hη
  have hsum (ω : (E × (A × B)) → Bool) :
      constraintSuccessCount (f ω) =
        finsetConstraintSuccessCount W ω labelA labelB := by
    change (∑ i ∈ W.attach, constraintBitValue
        (ω (↑i, (labelA (↑i), labelB (↑i))))) = _
    unfold finsetConstraintSuccessCount
    exact Finset.sum_attach W (fun e : E =>
      constraintBitValue (ω (e, (labelA e, labelB e))))
  have hf : Function.Injective (fun e : W => (e : E)) := Subtype.val_injective
  have hmap :
      (randomConstraintTable β hβ).map f =
        FDist.pi (fun _ : W => PCP.FDist.noiseBit β hβ) := by
    dsimp [f]
    exact randomConstraintTable_selected_bits β hβ
      (fun e : W => (e : E))
      (fun e : W => labelA (e : E))
      (fun e : W => labelB (e : E)) hf
  calc
    _ = (randomConstraintTable β hβ).prob
        (fun ω => constraintSuccessCount (f ω) <
          (β : ℝ) * (Fintype.card W : ℝ) - η * (Fintype.card W : ℝ)) := by
      apply FDist.prob_congr
      intro ω
      simp only [hsum ω, Fintype.card_coe]
    _ = ((randomConstraintTable β hβ).map f).prob
        (fun bits => constraintSuccessCount bits <
          (β : ℝ) * (Fintype.card W : ℝ) - η * (Fintype.card W : ℝ)) := by
      rw [FDist.prob_map_preimage]
    _ = (FDist.pi (fun _ : W => PCP.FDist.noiseBit β hβ)).prob
        (fun bits => constraintSuccessCount bits <
          (β : ℝ) * (Fintype.card W : ℝ) - η * (Fintype.card W : ℝ)) := by
      rw [hmap]
    _ ≤ _ := by simpa only [Fintype.card_coe] using hfixed

/-- Finite union bound for all nonempty fixed-assignment/rectangle incidence carriers. -/
lemma _root_.Games.EdgeGame.randomConstraintTable_finset_union_tail
    {Q E A B : Type*} [Fintype Q]
    [Fintype E] [DecidableEq E]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (β : NNReal) (hβ : β ≤ 1) (η : ℝ) (hη : 0 ≤ η)
    (W : Q → Finset E) (hW : ∀ q, (W q).Nonempty)
    (labelA : Q → E → A) (labelB : Q → E → B) :
    (randomConstraintTable β hβ).prob
        (fun ω => ∃ q, (β : ℝ) * ((W q).card : ℝ) +
          η * ((W q).card : ℝ) <
            finsetConstraintSuccessCount (W q) ω (labelA q) (labelB q)) ≤
      ∑ q, Real.exp (-2 * η ^ (2 : ℕ) * ((W q).card : ℝ)) := by
  classical
  calc
    _ ≤ ∑ q, (randomConstraintTable β hβ).prob
        (fun ω => (β : ℝ) * ((W q).card : ℝ) +
          η * ((W q).card : ℝ) <
            finsetConstraintSuccessCount (W q) ω (labelA q) (labelB q)) :=
      FDist.prob_exists_le_sum _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro q hq
      exact randomConstraintTable_finset_tail β hβ η hη (W q) (hW q)
        (labelA q) (labelB q)

/-- The MRY exponent and cardinality step after the assignment/rectangle union bound. -/
lemma _root_.Games.EdgeGame.randomConstraintTable_finset_union_tail_of_card_lower
    {Q E A B : Type*} [Fintype Q]
    [Fintype E] [DecidableEq E]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (β : NNReal) (hβ : β ≤ 1) (η δ : ℝ) (hη : 0 ≤ η)
    (d t : ℕ)
    (W : Q → Finset E) (hW : ∀ q, (W q).Nonempty)
    (hcard : ∀ q, δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ) / 2 ≤ (W q).card)
    (labelA : Q → E → A) (labelB : Q → E → B) :
    (randomConstraintTable β hβ).prob
        (fun ω => ∃ q, (β : ℝ) * ((W q).card : ℝ) +
          η * ((W q).card : ℝ) <
            finsetConstraintSuccessCount (W q) ω (labelA q) (labelB q)) ≤
      (Fintype.card Q : ℝ) *
        Real.exp (-η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ)) := by
  classical
  let bound : ℝ :=
    Real.exp (-η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ))
  have hterm (q : Q) :
      Real.exp (-2 * η ^ (2 : ℕ) * ((W q).card : ℝ)) ≤ bound := by
    have hscale : 0 ≤ 2 * η ^ (2 : ℕ) := by positivity
    have hfirst := mul_le_mul_of_nonneg_left (hcard q) hscale
    have hfirst' :
        η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ) ≤
          2 * η ^ (2 : ℕ) * ((W q).card : ℝ) := by
      calc
        η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ) =
            (2 * η ^ (2 : ℕ)) * (δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ) / 2) := by ring
        _ ≤ 2 * η ^ (2 : ℕ) * ((W q).card : ℝ) := hfirst
    have hexponent :
        -2 * η ^ (2 : ℕ) * ((W q).card : ℝ) ≤
          -η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ) := by
      calc
        -2 * η ^ (2 : ℕ) * ((W q).card : ℝ) =
            -(2 * η ^ (2 : ℕ) * ((W q).card : ℝ)) := by ring
        _ ≤ -(η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ)) :=
          neg_le_neg hfirst'
        _ = -η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ) := by ring
    dsimp [bound]
    exact Real.exp_le_exp.mpr hexponent
  calc
    _ ≤ ∑ q, Real.exp (-2 * η ^ (2 : ℕ) * ((W q).card : ℝ)) :=
      randomConstraintTable_finset_union_tail β hβ η hη W hW labelA labelB
    _ ≤ ∑ _q : Q, bound := by
      apply Finset.sum_le_sum
      intro q hq
      exact hterm q
    _ = (Fintype.card Q : ℝ) * bound := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = _ := by rfl

/-- The full finite carrier of rectangle and assignment choices has the paper's cardinality. -/
lemma _root_.Games.EdgeGame.rectangle_assignment_index_card
    {t : ℕ} {A B : Type*} [Fintype A] [Fintype B] :
    Fintype.card (Finset (Fin t) × Finset (Fin t) ×
      (Fin t → A) × (Fin t → B)) =
      2 ^ (2 * t) * (Fintype.card A) ^ t * (Fintype.card B) ^ t := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
  simp only [Fintype.card_finset, Fintype.card_fun, Fintype.card_fin]
  ring

/-- Qualifying rectangle/assignment choices are bounded by the full finite carrier of choices. -/
lemma _root_.Games.EdgeGame.randomConstraintTable_subtype_union_tail_of_card_lower
    {R E A B : Type*} [Fintype R]
    [Fintype E] [DecidableEq E]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P : R → Prop) [DecidablePred P]
    (β : NNReal) (hβ : β ≤ 1) (η δ : ℝ) (hη : 0 ≤ η)
    (d t : ℕ)
    (W : {q : R // P q} → Finset E) (hW : ∀ q, (W q).Nonempty)
    (hcard : ∀ q, δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ) / 2 ≤ (W q).card)
    (labelA : {q : R // P q} → E → A)
    (labelB : {q : R // P q} → E → B) :
    (randomConstraintTable β hβ).prob
        (fun ω => ∃ q, (β : ℝ) * ((W q).card : ℝ) +
          η * ((W q).card : ℝ) <
            finsetConstraintSuccessCount (W q) ω (labelA q) (labelB q)) ≤
      (Fintype.card R : ℝ) *
        Real.exp (-η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ)) := by
  classical
  have hmain := randomConstraintTable_finset_union_tail_of_card_lower
    β hβ η δ hη d t W hW hcard labelA labelB
  have hcard' : (Fintype.card {q : R // P q} : ℝ) ≤ Fintype.card R := by
    exact_mod_cast Fintype.card_subtype_le P
  have hexp : 0 ≤ Real.exp (-η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ)) :=
    Real.exp_nonneg _
  calc
    _ ≤ (Fintype.card {q : R // P q} : ℝ) *
        Real.exp (-η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ)) := hmain
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard' hexp

/-- Claim D.5 for one fixed matching graph and its qualifying rectangles. -/
lemma _root_.Games.EdgeGame.matchingConstraintTable_qualifying_union_tail
    {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (perms : Fin d → Equiv.Perm (Fin t))
    (β : NNReal) (hβ : β ≤ 1) (η δ : ℝ) (hη : 0 ≤ η)
    (hδ : 0 < δ)
    (hgraph : ∀ (S T : Finset (Fin t)),
      δ * (t : ℝ) ≤ (S.card : ℝ) →
      δ * (t : ℝ) ≤ (T.card : ℝ) →
      δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ) / 2 ≤ (matchingRectangleCarrier perms S T).card) :
    (randomConstraintTable β hβ).prob
        (fun ω => ∃ q :
          {q : rectangleAssignmentIndex t A B // rectangleAssignmentQualifies δ q},
            matchingRectangleConstraintBad perms (β : ℝ) η δ ω q) ≤
      (2 : ℝ) ^ (2 * t) * (Fintype.card A : ℝ) ^ t *
        (Fintype.card B : ℝ) ^ t *
        Real.exp (-η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ)) := by
  classical
  let Q := {q : rectangleAssignmentIndex t A B // rectangleAssignmentQualifies δ q}
  let W : Q → Finset (Fin d × Fin t) :=
    fun q => matchingRectangleCarrier perms q.1.1 q.1.2.1
  have hcard : ∀ q : Q,
      δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ) / 2 ≤ (W q).card := by
    intro q
    exact hgraph q.1.1 q.1.2.1 q.2.1 q.2.2
  have hW : ∀ q : Q, (W q).Nonempty := by
    intro q
    have hpos : 0 < δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ) / 2 := by positivity
    have hcardpos : 0 < ((W q).card : ℝ) := lt_of_lt_of_le hpos (hcard q)
    apply Finset.card_pos.mp
    exact_mod_cast hcardpos
  have hmain := randomConstraintTable_subtype_union_tail_of_card_lower
    (P := rectangleAssignmentQualifies δ) β hβ η δ hη d t W hW hcard
    (fun q e => q.1.2.2.1 e.2)
    (fun q e => q.1.2.2.2 (perms e.1 e.2))
  have hcardIndex := rectangle_assignment_index_card (t := t) (A := A) (B := B)
  rw [hcardIndex] at hmain
  simpa [Q, W, matchingRectangleConstraintBad, matchingRectangleCarrier,
    rectangleAssignmentQualifies, rectangleAssignmentIndex] using hmain

/-- The two-sided fixed-graph constraint union bound used by the fortified-game claim. -/
lemma _root_.Games.EdgeGame.matchingConstraintTable_qualifying_two_sided_union_tail
    {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (perms : Fin d → Equiv.Perm (Fin t))
    (β : NNReal) (hβ : β ≤ 1) (η δ : ℝ) (hη : 0 ≤ η)
    (hδ : 0 < δ)
    (hgraph : ∀ (S T : Finset (Fin t)),
      δ * (t : ℝ) ≤ (S.card : ℝ) →
      δ * (t : ℝ) ≤ (T.card : ℝ) →
      δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ) / 2 ≤ (matchingRectangleCarrier perms S T).card) :
    (randomConstraintTable β hβ).prob
        (fun ω => ∃ q :
          {q : rectangleAssignmentIndex t A B // rectangleAssignmentQualifies δ q},
            matchingRectangleConstraintBadTwoSided perms (β : ℝ) η δ ω q) ≤
      2 * ((2 : ℝ) ^ (2 * t) * (Fintype.card A : ℝ) ^ t *
        (Fintype.card B : ℝ) ^ t *
        Real.exp (-η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ))) := by
  classical
  let Q := {q : rectangleAssignmentIndex t A B // rectangleAssignmentQualifies δ q}
  let W : Q → Finset (Fin d × Fin t) :=
    fun q => matchingRectangleCarrier perms q.1.1 q.1.2.1
  let labelA : Q → (Fin d × Fin t) → A :=
    fun q e => q.1.2.2.1 e.2
  let labelB : Q → (Fin d × Fin t) → B :=
    fun q e => q.1.2.2.2 (perms e.1 e.2)
  have hcard : ∀ q : Q,
      δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ) / 2 ≤ (W q).card := by
    intro q
    exact hgraph q.1.1 q.1.2.1 q.2.1 q.2.2
  have hW : ∀ q : Q, (W q).Nonempty := by
    intro q
    have hpos : 0 < δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ) / 2 := by positivity
    have hcardpos : 0 < ((W q).card : ℝ) := lt_of_lt_of_le hpos (hcard q)
    apply Finset.card_pos.mp
    exact_mod_cast hcardpos
  let E : (Q × Bool) →
      (((Fin d × Fin t) × (A × B)) → Bool) → Prop :=
    fun i ω => if i.2 then
      matchingRectangleConstraintBadLower perms (β : ℝ) η δ ω i.1
    else matchingRectangleConstraintBad perms (β : ℝ) η δ ω i.1
  have hevent (ω : ((Fin d × Fin t) × (A × B)) → Bool) :
      (∃ q : Q, matchingRectangleConstraintBadTwoSided perms (β : ℝ) η δ ω q) ↔
        ∃ i : Q × Bool, E i ω := by
    constructor
    · rintro ⟨q, hq⟩
      rcases hq with hq | hq
      · exact ⟨(q, true), by simp [E, hq]
        ⟩
      · exact ⟨(q, false), by simp [E, hq]
        ⟩
    · rintro ⟨⟨q, b⟩, hq⟩
      refine ⟨q, ?_⟩
      cases b
      · exact Or.inr (by simpa [E] using hq)
      · exact Or.inl (by simpa [E] using hq)
  let bound : ℝ :=
    Real.exp (-η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ))
  have hterm (q : Q) :
      Real.exp (-2 * η ^ (2 : ℕ) * ((W q).card : ℝ)) ≤ bound := by
    have hscale : 0 ≤ 2 * η ^ (2 : ℕ) := by positivity
    have hfirst := mul_le_mul_of_nonneg_left (hcard q) hscale
    have hfirst' :
        η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ) ≤
          2 * η ^ (2 : ℕ) * ((W q).card : ℝ) := by
      calc
        η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ) =
            (2 * η ^ (2 : ℕ)) * (δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ) / 2) := by ring
        _ ≤ 2 * η ^ (2 : ℕ) * ((W q).card : ℝ) := hfirst
    have hexponent :
        -2 * η ^ (2 : ℕ) * ((W q).card : ℝ) ≤
          -η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ) := by
      calc
        -2 * η ^ (2 : ℕ) * ((W q).card : ℝ) =
            -(2 * η ^ (2 : ℕ) * ((W q).card : ℝ)) := by ring
        _ ≤ -(η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ)) :=
          neg_le_neg hfirst'
        _ = -η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ) := by ring
    dsimp [bound]
    exact Real.exp_le_exp.mpr hexponent
  have hdir (q : Q) (b : Bool) :
      (randomConstraintTable β hβ).prob (E (q, b)) ≤ bound := by
    cases b
    · calc
        _ ≤ Real.exp (-2 * η ^ (2 : ℕ) * ((W q).card : ℝ)) := by
          simpa [E, W, labelA, labelB, matchingRectangleConstraintBad] using
            (randomConstraintTable_finset_tail β hβ η hη (W q) (hW q)
              (labelA q) (labelB q))
        _ ≤ bound := hterm q
    · calc
        _ ≤ Real.exp (-2 * η ^ (2 : ℕ) * ((W q).card : ℝ)) := by
          simpa [E, W, labelA, labelB, matchingRectangleConstraintBadLower] using
            (randomConstraintTable_finset_lower_tail β hβ η hη (W q) (hW q)
              (labelA q) (labelB q))
        _ ≤ bound := hterm q
  have hunion :
      (randomConstraintTable β hβ).prob
          (fun ω => ∃ q : Q, matchingRectangleConstraintBadTwoSided
            perms (β : ℝ) η δ ω q) ≤
        ∑ i : Q × Bool, (randomConstraintTable β hβ).prob (E i) := by
    calc
      _ = (randomConstraintTable β hβ).prob
          (fun ω => ∃ i : Q × Bool, E i ω) := by
            apply FDist.prob_congr
            intro ω
            exact hevent ω
      _ ≤ _ := FDist.prob_exists_le_sum _ _
  have hsum :
      ∑ i : Q × Bool, (randomConstraintTable β hβ).prob (E i) ≤
        ∑ q : Q, (bound + bound) := by
    calc
      _ = ∑ q : Q,
          ((randomConstraintTable β hβ).prob (E (q, false)) +
            (randomConstraintTable β hβ).prob (E (q, true))) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro q hq
        rw [Fintype.sum_bool]
        ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro q hq
        exact add_le_add (hdir q false) (hdir q true)
  have hcardQ : (Fintype.card Q : ℝ) ≤
      (2 : ℝ) ^ (2 * t) * (Fintype.card A : ℝ) ^ t *
        (Fintype.card B : ℝ) ^ t := by
    have hcardQ' : Fintype.card Q ≤
        Fintype.card (rectangleAssignmentIndex t A B) := by
      exact Fintype.card_subtype_le (rectangleAssignmentQualifies δ)
    have hcardIndex := rectangle_assignment_index_card (t := t) (A := A) (B := B)
    rw [hcardIndex] at hcardQ'
    exact_mod_cast hcardQ'
  have hbound : 0 ≤ 2 * bound := by positivity
  calc
    _ ≤ ∑ q : Q, (bound + bound) := hunion.trans hsum
    _ = (Fintype.card Q : ℝ) * (2 * bound) := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ ((2 : ℝ) ^ (2 * t) * (Fintype.card A : ℝ) ^ t *
        (Fintype.card B : ℝ) ^ t) * (2 * bound) := by
      exact mul_le_mul_of_nonneg_right hcardQ hbound
    _ = 2 * ((2 : ℝ) ^ (2 * t) * (Fintype.card A : ℝ) ^ t *
        (Fintype.card B : ℝ) ^ t * bound) := by
      dsimp [bound]
      ring

/-- The rectangle/assignment cardinality factor in exponential form. -/
lemma _root_.Games.EdgeGame.rectangle_assignment_factor_le_exp {c t d : ℕ} (hc : 0 < c) (η δ : ℝ) :
    (2 : ℝ) ^ (2 * t) * (c : ℝ) ^ t * (c : ℝ) ^ t *
        Real.exp (-η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ)) ≤
      Real.exp (-(η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) -
        2 * (1 + Real.log (c : ℝ))) * (t : ℝ)) := by
  have hcpos : 0 < (c : ℝ) := by exact_mod_cast hc
  have hpow2 : (2 : ℝ) ^ (2 * t) = Real.exp ((2 * t : ℕ) * Real.log (2 : ℝ)) := by
    calc
      (2 : ℝ) ^ (2 * t) = (Real.exp (Real.log (2 : ℝ))) ^ (2 * t) := by
        rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      _ = Real.exp ((2 * t : ℕ) * Real.log (2 : ℝ)) := by
        rw [Real.exp_nat_mul]
  have hpowc : (c : ℝ) ^ t = Real.exp ((t : ℕ) * Real.log (c : ℝ)) := by
    calc
      (c : ℝ) ^ t = (Real.exp (Real.log (c : ℝ))) ^ t := by
        rw [Real.exp_log hcpos]
      _ = Real.exp ((t : ℕ) * Real.log (c : ℝ)) := by
        rw [Real.exp_nat_mul]
  have hfactor :
      (2 : ℝ) ^ (2 * t) * (c : ℝ) ^ t * (c : ℝ) ^ t *
          Real.exp (-η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ)) =
        Real.exp (((2 * t : ℕ) : ℝ) * Real.log (2 : ℝ) +
          ((t : ℕ) : ℝ) * Real.log (c : ℝ) +
          ((t : ℕ) : ℝ) * Real.log (c : ℝ) +
          (-η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ))) := by
    rw [hpow2, hpowc]
    calc
      Real.exp (((2 * t : ℕ) : ℝ) * Real.log (2 : ℝ)) *
          Real.exp (((t : ℕ) : ℝ) * Real.log (c : ℝ)) *
          Real.exp (((t : ℕ) : ℝ) * Real.log (c : ℝ)) *
          Real.exp (-η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ)) =
          (Real.exp (((2 * t : ℕ) : ℝ) * Real.log (2 : ℝ)) *
            Real.exp (((t : ℕ) : ℝ) * Real.log (c : ℝ))) *
            (Real.exp (((t : ℕ) : ℝ) * Real.log (c : ℝ)) *
              Real.exp (-η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ))) := by ring
      _ = Real.exp (((2 * t : ℕ) : ℝ) * Real.log (2 : ℝ) +
            ((t : ℕ) : ℝ) * Real.log (c : ℝ)) *
          Real.exp (((t : ℕ) : ℝ) * Real.log (c : ℝ) +
            (-η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ))) := by
        rw [← Real.exp_add, ← Real.exp_add]
      _ = Real.exp (((2 * t : ℕ) : ℝ) * Real.log (2 : ℝ) +
          ((t : ℕ) : ℝ) * Real.log (c : ℝ) +
          ((t : ℕ) : ℝ) * Real.log (c : ℝ) +
          (-η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ))) := by
        rw [← Real.exp_add]
        congr 1
        ring
  rw [hfactor]
  apply Real.exp_le_exp.mpr
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)
    norm_num at h ⊢
    exact h
  have hscaled : ((2 * t : ℕ) : ℝ) * Real.log (2 : ℝ) ≤
      ((2 * t : ℕ) : ℝ) * 1 :=
    mul_le_mul_of_nonneg_left hlog2 (by exact_mod_cast Nat.zero_le (2 * t))
  calc
    _ ≤ ((2 * t : ℕ) : ℝ) * 1 +
        ((t : ℕ) : ℝ) * Real.log (c : ℝ) +
        ((t : ℕ) : ℝ) * Real.log (c : ℝ) +
        (-η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ)) := by
      nlinarith [hscaled]
    _ = -(η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) -
        2 * (1 + Real.log (c : ℝ))) * (t : ℝ) := by
      norm_num [Nat.cast_mul]
      ring

/-- Under the lower bound on `d` of Lemma D.1, the constraint failure is exponentially small. -/
lemma _root_.Games.EdgeGame.rectangle_assignment_exponent_le_neg_two_mul {c t d : ℕ} (hc : 0 < c) (η δ : ℝ)
    (hη : 0 < η) (hδ : 0 < δ)
    (hd : 4 * (1 + Real.log (c : ℝ)) /
        (η ^ (2 : ℕ) * δ ^ (2 : ℕ)) < (d : ℝ)) :
    -(η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) -
        2 * (1 + Real.log (c : ℝ))) * (t : ℝ) ≤ -2 * (t : ℝ) := by
  have hc1 : 1 ≤ c := Nat.succ_le_iff.mpr hc
  have hclog : 0 ≤ Real.log (c : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast hc1
  have hden : 0 < η ^ (2 : ℕ) * δ ^ (2 : ℕ) := by positivity
  have hnum :
      4 * (1 + Real.log (c : ℝ)) ≤
        η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) := by
    have h := (div_le_iff₀ hden).mp (le_of_lt hd)
    calc
      4 * (1 + Real.log (c : ℝ)) ≤
          (d : ℝ) * (η ^ (2 : ℕ) * δ ^ (2 : ℕ)) := h
      _ = η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) := by ring
  have hcore :
      2 ≤ η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) -
        2 * (1 + Real.log (c : ℝ)) := by
    nlinarith [hnum, hclog]
  have hmul := mul_le_mul_of_nonneg_right hcore
    (by exact_mod_cast Nat.zero_le t : (0 : ℝ) ≤ (t : ℝ))
  calc
    -(η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) -
        2 * (1 + Real.log (c : ℝ))) * (t : ℝ) ≤
        -(2 : ℝ) * (t : ℝ) := by nlinarith [hmul]
    _ = -2 * (t : ℝ) := by ring

/-- The fixed-graph random-CSP union bound in the logarithmic form used in Lemma D.1. -/
lemma _root_.Games.EdgeGame.matchingConstraintTable_qualifying_union_tail_log_bound
    {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    (perms : Fin d → Equiv.Perm (Fin t))
    (β : NNReal) (hβ : β ≤ 1) (η δ : ℝ) (hη : 0 ≤ η)
    (hδ : 0 < δ)
    (hgraph : ∀ (S T : Finset (Fin t)),
      δ * (t : ℝ) ≤ (S.card : ℝ) →
      δ * (t : ℝ) ≤ (T.card : ℝ) →
      δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ) / 2 ≤ (matchingRectangleCarrier perms S T).card) :
    (randomConstraintTable β hβ).prob
        (fun ω => ∃ q :
          {q : rectangleAssignmentIndex t Alphabet Alphabet //
            rectangleAssignmentQualifies δ q},
            matchingRectangleConstraintBad perms (β : ℝ) η δ ω q) ≤
      Real.exp (-(η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) -
        2 * (1 + Real.log (Fintype.card Alphabet : ℝ))) * (t : ℝ)) := by
  have htail := matchingConstraintTable_qualifying_union_tail
    (A := Alphabet) (B := Alphabet) hd ht perms β hβ η δ hη hδ hgraph
  calc
    _ ≤ (2 : ℝ) ^ (2 * t) * (Fintype.card Alphabet : ℝ) ^ t *
        (Fintype.card Alphabet : ℝ) ^ t *
        Real.exp (-η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ)) := htail
    _ ≤ _ := rectangle_assignment_factor_le_exp Fintype.card_pos η δ

/-- Under the degree hypothesis of Lemma D.1, the fixed-graph constraint failure is at most
`exp(-2t)`. -/
lemma _root_.Games.EdgeGame.matchingConstraintTable_qualifying_union_tail_exp_neg_two
    {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    (perms : Fin d → Equiv.Perm (Fin t))
    (β : NNReal) (hβ : β ≤ 1) (η δ : ℝ) (hη : 0 < η)
    (hδ : 0 < δ)
    (hdlog : 4 * (1 + Real.log (Fintype.card Alphabet : ℝ)) /
        (η ^ (2 : ℕ) * δ ^ (2 : ℕ)) < (d : ℝ))
    (hgraph : ∀ (S T : Finset (Fin t)),
      δ * (t : ℝ) ≤ (S.card : ℝ) →
      δ * (t : ℝ) ≤ (T.card : ℝ) →
      δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ) / 2 ≤ (matchingRectangleCarrier perms S T).card) :
    (randomConstraintTable β hβ).prob
        (fun ω => ∃ q :
          {q : rectangleAssignmentIndex t Alphabet Alphabet //
            rectangleAssignmentQualifies δ q},
            matchingRectangleConstraintBad perms (β : ℝ) η δ ω q) ≤
      Real.exp (-2 * (t : ℝ)) := by
  have htail := matchingConstraintTable_qualifying_union_tail_log_bound
    (Alphabet := Alphabet) hd ht perms β hβ η δ (le_of_lt hη) hδ hgraph
  have hexponent := rectangle_assignment_exponent_le_neg_two_mul
    (c := Fintype.card Alphabet) (t := t) (d := d) Fintype.card_pos η δ hη hδ hdlog
  calc
    _ ≤ Real.exp (-(η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) -
        2 * (1 + Real.log (Fintype.card Alphabet : ℝ))) * (t : ℝ)) := htail
    _ ≤ Real.exp (-2 * (t : ℝ)) := Real.exp_le_exp.mpr hexponent

/-- Under the degree hypothesis of Lemma D.1, both constraint tails together are at most
`2 exp(-2t)`. -/
lemma _root_.Games.EdgeGame.matchingConstraintTable_qualifying_two_sided_union_tail_exp_neg_two
    {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    (perms : Fin d → Equiv.Perm (Fin t))
    (β : NNReal) (hβ : β ≤ 1) (η δ : ℝ) (hη : 0 < η)
    (hδ : 0 < δ)
    (hdlog : 4 * (1 + Real.log (Fintype.card Alphabet : ℝ)) /
        (η ^ (2 : ℕ) * δ ^ (2 : ℕ)) < (d : ℝ))
    (hgraph : ∀ (S T : Finset (Fin t)),
      δ * (t : ℝ) ≤ (S.card : ℝ) →
      δ * (t : ℝ) ≤ (T.card : ℝ) →
      δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ) / 2 ≤ (matchingRectangleCarrier perms S T).card) :
    (randomConstraintTable β hβ).prob
        (fun ω => ∃ q :
          {q : rectangleAssignmentIndex t Alphabet Alphabet //
            rectangleAssignmentQualifies δ q},
            matchingRectangleConstraintBadTwoSided perms (β : ℝ) η δ ω q) ≤
      2 * Real.exp (-2 * (t : ℝ)) := by
  have htail := matchingConstraintTable_qualifying_two_sided_union_tail
    (A := Alphabet) (B := Alphabet) hd ht perms β hβ η δ (le_of_lt hη) hδ hgraph
  have hfactor := rectangle_assignment_factor_le_exp
    (c := Fintype.card Alphabet) (t := t) (d := d) Fintype.card_pos η δ
  have hexponent := rectangle_assignment_exponent_le_neg_two_mul
    (c := Fintype.card Alphabet) (t := t) (d := d) Fintype.card_pos η δ hη hδ hdlog
  calc
    _ ≤ 2 * ((2 : ℝ) ^ (2 * t) * (Fintype.card Alphabet : ℝ) ^ t *
        (Fintype.card Alphabet : ℝ) ^ t *
        Real.exp (-η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ))) := htail
    _ ≤ 2 * Real.exp (-(η ^ (2 : ℕ) * δ ^ (2 : ℕ) * (d : ℝ) -
        2 * (1 + Real.log (Fintype.card Alphabet : ℝ))) * (t : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hfactor (by norm_num)
    _ ≤ 2 * Real.exp (-2 * (t : ℝ)) := by
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) (by norm_num)

/-! ### Lemma D.3: few parallel edges

For independent random perfect matchings, the paper counts collisions between distinct
matchings at a common left endpoint.  The carrier keeps the matching index, so this collision
count is an upper bound for the parallel-edge excess of the explicit-edge game. -/

/-- The ordered off-diagonal collision count of a tuple of perfect matchings. -/
def _root_.Games.EdgeGame.matchingCollisionCount {d t : ℕ}
    (perms : Fin d → Equiv.Perm (Fin t)) : ℕ :=
  (Finset.univ.filter (fun z : Fin d × (Fin d × Fin t) =>
    z.1 ≠ z.2.1 ∧ perms z.1 z.2.2 = perms z.2.1 z.2.2)).card

/-- A uniformly random permutation sends a fixed point to a fixed target with probability `1/t`. -/
lemma _root_.Games.EdgeGame.uniform_perm_eval_prob {t : ℕ} (ht : 0 < t) (i y : Fin t) :
    (FDist.uniform (Equiv.Perm (Fin t))).prob (fun p => p i = y) =
      1 / (t : ℝ) := by
  classical
  let P := Equiv.Perm (Fin t)
  have hfiber_eq (y z : Fin t) :
      (Finset.univ.filter (fun p : P => p i = y)).card =
        (Finset.univ.filter (fun p : P => p i = z)).card := by
    refine Finset.card_bij
      (s := Finset.univ.filter (fun p : P => p i = y))
      (t := Finset.univ.filter (fun p : P => p i = z))
      (fun p _ => p.trans (Equiv.swap y z)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [Equiv.trans_apply, hp, Equiv.swap_apply_left]
    · intro p hp q hq heq
      have heq' := congrArg (fun r : P => r.trans (Equiv.swap y z)) heq
      simpa [Equiv.trans_assoc, Equiv.swap_swap] using heq'
    · intro q hq
      refine ⟨q.trans (Equiv.swap y z), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        rw [Equiv.trans_apply, hq]
        exact Equiv.swap_apply_right y z
      · rw [Equiv.trans_assoc, Equiv.swap_swap, Equiv.trans_refl]
  have hsum :
      ∑ z : Fin t, (Finset.univ.filter (fun p : P => p i = z)).card =
        Fintype.card P := by
    calc
      ∑ z : Fin t, (Finset.univ.filter (fun p : P => p i = z)).card =
          ∑ z : Fin t, ∑ p ∈ (Finset.univ : Finset P) with p i = z, (1 : ℕ) := by
            apply Finset.sum_congr rfl
            intro z hz
            rw [Finset.sum_filter]
            simp
      _ = ∑ p ∈ (Finset.univ : Finset P), (1 : ℕ) := by
            rw [Finset.sum_fiberwise]
      _ = Fintype.card P := by simp
  rw [Games.EdgeGame.uniform_prob_eq_filter_card]
  have hcard_pos : 0 < (Fintype.card P : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hsum_eq :
      ∑ z : Fin t, (Finset.univ.filter (fun p : P => p i = z)).card =
        ∑ z : Fin t, (Finset.univ.filter (fun p : P => p i = y)).card := by
    apply Finset.sum_congr rfl
    intro z hz
    exact hfiber_eq z y
  have hsum' :
      t * (Finset.univ.filter (fun p : P => p i = y)).card = Fintype.card P := by
    calc
      t * (Finset.univ.filter (fun p : P => p i = y)).card =
          ∑ z : Fin t, (Finset.univ.filter (fun p : P => p i = y)).card := by simp
      _ = ∑ z : Fin t, (Finset.univ.filter (fun p : P => p i = z)).card := hsum_eq.symm
      _ = Fintype.card P := hsum
  have hcy_pos :
      0 < (Finset.univ.filter (fun p : P => p i = y)).card := by
    have hmulpos :
        0 < t * (Finset.univ.filter (fun p : P => p i = y)).card := by
      rw [hsum']
      exact Fintype.card_pos_iff.mpr inferInstance
    exact Nat.pos_of_mul_pos_left hmulpos
  have hsum_real :
      (t : ℝ) * (Finset.univ.filter (fun p : P => p i = y)).card =
        (Fintype.card P : ℝ) := by
    exact_mod_cast hsum'
  calc
    (Finset.univ.filter (fun p : P => p i = y)).card /
        (Fintype.card (Equiv.Perm (Fin t)) : ℝ) =
        (Finset.univ.filter (fun p : P => p i = y)).card /
          ((t : ℝ) * (Finset.univ.filter (fun p : P => p i = y)).card) := by
            rw [hsum_real]
    _ = 1 / (t : ℝ) := by
      field_simp [ne_of_gt hcy_pos, ne_of_gt (show (0 : ℝ) < t by exact_mod_cast ht)]

/-! ### Lemma D.2: random matchings sample well

The paper's proof exposes each matching without replacement.
`Probability.avg_exp_perm_sub_avg_le` is that bounded-transposition moment-generating-function
argument.  We use it for each independent matching and then factor the finite product average.
The statistic below keeps matching labels, because the displayed union in the paper would discard
parallel incidences while the proof's `Y = ∑ j i, 1[E_i^j ∈ Z]` retains them. -/

/-- The number of edges of one permutation matching that lie in `Z`, as a real count. -/
def _root_.Games.EdgeGame.matchingZSingleCount {t : ℕ} (Z : Finset (Fin t × Fin t))
    (p : Equiv.Perm (Fin t)) : ℝ :=
  ∑ i : Fin t, if (i, p i) ∈ Z then (1 : ℝ) else 0

/-- The labeled incidence count over a tuple of independent matchings, as in Lemma D.2. -/
def _root_.Games.EdgeGame.matchingZIncidenceCount {d t : ℕ} (Z : Finset (Fin t × Fin t))
    (perms : Fin d → Equiv.Perm (Fin t)) : ℝ :=
  ∑ j : Fin d, matchingZSingleCount Z (perms j)

/-- Swapping two revealed left positions changes one matching's `Z` count by at most two. -/
lemma _root_.Games.EdgeGame.matchingZSingleCount_transposition_lipschitz {t : ℕ}
    (Z : Finset (Fin t × Fin t)) (σ : Equiv.Perm (Fin t)) (x y : Fin t) :
    |matchingZSingleCount Z ((Equiv.swap x y).trans σ) - matchingZSingleCount Z σ| ≤ 2 := by
  classical
  let g : Fin t → ℝ := fun i =>
    (if (i, σ ((Equiv.swap x y) i)) ∈ Z then (1 : ℝ) else 0) -
      (if (i, σ i) ∈ Z then (1 : ℝ) else 0)
  have hzero (i : Fin t) (hi : i ≠ x) (hiy : i ≠ y) : g i = 0 := by
    dsimp [g]
    have hswap_i : Equiv.swap x y i = i := by
      exact Equiv.swap_apply_of_ne_of_ne hi hiy
    simp [hswap_i]
  have hsum : ∑ i : Fin t, g i = ∑ i ∈ ({x, y} : Finset (Fin t)), g i := by
    symm
    apply Finset.sum_subset
    · simp
    · intro i hi hnot
      have hix : i ≠ x := by
        intro h
        apply hnot
        simp [h]
      have hiy : i ≠ y := by
        intro h
        apply hnot
        simp [h]
      exact hzero i hix hiy
  have hbound : ∑ i ∈ ({x, y} : Finset (Fin t)), |g i| ≤ 2 := by
    calc
      ∑ i ∈ ({x, y} : Finset (Fin t)), |g i| ≤
          ∑ _i ∈ ({x, y} : Finset (Fin t)), (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro i hi
            dsimp [g]
            by_cases h₁ : (i, σ ((Equiv.swap x y) i)) ∈ Z <;>
              by_cases h₂ : (i, σ i) ∈ Z <;> simp [h₁, h₂]
      _ = (({x, y} : Finset (Fin t)).card : ℝ) := by simp
      _ ≤ 2 := by
        calc
          (({x, y} : Finset (Fin t)).card : ℝ) ≤
              (({y} : Finset (Fin t)).card : ℝ) + 1 := by
                exact_mod_cast Finset.card_insert_le x ({y} : Finset (Fin t))
          _ ≤ 2 := by norm_num
  have hdiff :
      matchingZSingleCount Z ((Equiv.swap x y).trans σ) - matchingZSingleCount Z σ =
        ∑ i, g i := by
    calc
      matchingZSingleCount Z ((Equiv.swap x y).trans σ) - matchingZSingleCount Z σ =
          (∑ i : Fin t, if (i, σ ((Equiv.swap x y) i)) ∈ Z then (1 : ℝ) else 0) -
            ∑ i : Fin t, if (i, σ i) ∈ Z then (1 : ℝ) else 0 := by
              congr 1
      _ = ∑ i : Fin t,
          ((if (i, σ ((Equiv.swap x y) i)) ∈ Z then (1 : ℝ) else 0) -
            (if (i, σ i) ∈ Z then (1 : ℝ) else 0)) := by
              rw [Finset.sum_sub_distrib]
      _ = ∑ i, g i := by rfl
  rw [hdiff, hsum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans hbound

/-- The mean number of `Z` edges in one uniformly random perfect matching is `|Z|/t`. -/
lemma _root_.Games.EdgeGame.matchingZSingleCount_avg {t : ℕ} (ht : 0 < t)
    (Z : Finset (Fin t × Fin t)) :
    Probability.avg (matchingZSingleCount Z) = (Z.card : ℝ) / (t : ℝ) := by
  classical
  have h_eval (i y : Fin t) :
      Probability.avg (fun p : Equiv.Perm (Fin t) =>
        if p i = y then (1 : ℝ) else 0) = 1 / (t : ℝ) := by
    have h := uniform_perm_eval_prob ht i y
    rw [Probability.FDist.uniform_prob_eq_average_indicator] at h
    simpa [Probability.avg] using h
  have hpoint (i : Fin t) (p : Equiv.Perm (Fin t)) :
      (if (i, p i) ∈ Z then (1 : ℝ) else 0) =
        ∑ y : Fin t,
          (if (i, y) ∈ Z then (1 : ℝ) else 0) *
            (if p i = y then (1 : ℝ) else 0) := by
    by_cases hZ : (i, p i) ∈ Z
    · rw [Finset.sum_eq_single (p i)]
      · simp [hZ]
      · intro y hy hne
        simp [Ne.symm hne]
      · simp
    · have hzero (y : Fin t) :
          (if (i, y) ∈ Z then (1 : ℝ) else 0) *
              (if p i = y then (1 : ℝ) else 0) = 0 := by
        by_cases hEq : p i = y
        · subst y
          simp [hZ]
        · simp [hEq]
      rw [Finset.sum_eq_zero (fun y hy => hzero y)]
      simp [hZ]
  calc
    Probability.avg (matchingZSingleCount Z) =
        ∑ i : Fin t, Probability.avg (fun p : Equiv.Perm (Fin t) =>
          if (i, p i) ∈ Z then (1 : ℝ) else 0) := by
      change Probability.avg (fun p : Equiv.Perm (Fin t) =>
        ∑ i : Fin t, if (i, p i) ∈ Z then (1 : ℝ) else 0) = _
      exact Probability.avg_sum_comm
        (f := fun (p : Equiv.Perm (Fin t)) (i : Fin t) =>
          if (i, p i) ∈ Z then (1 : ℝ) else 0)
    _ = ∑ i : Fin t, Probability.avg (fun p : Equiv.Perm (Fin t) =>
          ∑ y : Fin t,
            (if (i, y) ∈ Z then (1 : ℝ) else 0) *
              (if p i = y then (1 : ℝ) else 0)) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Probability.avg_eq_of_const
      intro p
      exact hpoint i p
    _ = ∑ i : Fin t, ∑ y : Fin t,
          (if (i, y) ∈ Z then (1 : ℝ) else 0) *
            Probability.avg (fun p : Equiv.Perm (Fin t) =>
              if p i = y then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Probability.avg_sum_comm]
      apply Finset.sum_congr rfl
      intro y hy
      rw [Probability.avg_mul_left]
    _ = ∑ i : Fin t, ∑ y : Fin t,
          if (i, y) ∈ Z then (1 / (t : ℝ)) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro y hy
      rw [h_eval]
      by_cases hZ : (i, y) ∈ Z <;> simp [hZ]
    _ = (Z.card : ℝ) / (t : ℝ) := by
      let c : ℝ := 1 / (t : ℝ)
      calc
        (∑ i : Fin t, ∑ y : Fin t,
            if (i, y) ∈ Z then (1 / (t : ℝ)) else 0) =
            ∑ z : Fin t × Fin t, if z ∈ Z then c else 0 := by
              rw [Fintype.sum_prod_type]
        _ = ∑ z ∈ Z, c := by
              rw [← Finset.sum_filter]
              simp
        _ = (Z.card : ℝ) * c := by simp
        _ = (Z.card : ℝ) / (t : ℝ) := by simp [c, div_eq_mul_inv]

/-- Tensorize the independent permutation MGF over the matching index. -/
lemma _root_.Games.EdgeGame.avg_exp_sum_independent_perm_le {d t : ℕ}
    (g : Fin d → Equiv.Perm (Fin t) → ℝ) (lam C : ℝ)
    (hmgf : ∀ j : Fin d,
      Probability.avg (fun p => Real.exp (lam * (g j p - Probability.avg (g j)))) ≤ Real.exp C) :
    Probability.avg (fun ps : Fin d → Equiv.Perm (Fin t) =>
      Real.exp (lam * ∑ j, (g j (ps j) - Probability.avg (g j)))) ≤
      Real.exp ((d : ℝ) * C) := by
  classical
  have hpoint (ps : Fin d → Equiv.Perm (Fin t)) :
      Real.exp (lam * ∑ j, (g j (ps j) - Probability.avg (g j))) =
        ∏ j : Fin d, Real.exp (lam * (g j (ps j) - Probability.avg (g j))) := by
    calc
      Real.exp (lam * ∑ j, (g j (ps j) - Probability.avg (g j))) =
          Real.exp (∑ j : Fin d, lam * (g j (ps j) - Probability.avg (g j))) := by
            congr 1
            rw [Finset.mul_sum]
      _ = ∏ j : Fin d, Real.exp (lam * (g j (ps j) - Probability.avg (g j))) := by
            rw [Real.exp_sum]
  have hprod :
      Probability.avg (fun ps : Fin d → Equiv.Perm (Fin t) =>
        Real.exp (lam * ∑ j, (g j (ps j) - Probability.avg (g j)))) =
        ∏ j : Fin d, Probability.avg (fun p =>
          Real.exp (lam * (g j p - Probability.avg (g j)))) := by
    rw [show (fun ps : Fin d → Equiv.Perm (Fin t) =>
        Real.exp (lam * ∑ j, (g j (ps j) - Probability.avg (g j)))) =
        (fun ps => ∏ j : Fin d,
          Real.exp (lam * (g j (ps j) - Probability.avg (g j)))) by
      funext ps
      exact hpoint ps]
    unfold Probability.avg
    have hfactor :
        (∑ ps : Fin d → Equiv.Perm (Fin t),
          ∏ j : Fin d, Real.exp (lam *
            (g j (ps j) - (∑ p : Equiv.Perm (Fin t), g j p) /
              (Fintype.card (Equiv.Perm (Fin t)) : ℝ)))) =
          ∏ j : Fin d, ∑ p : Equiv.Perm (Fin t),
            Real.exp (lam * (g j p -
              (∑ p : Equiv.Perm (Fin t), g j p) /
                (Fintype.card (Equiv.Perm (Fin t)) : ℝ))) := by
      exact (Fintype.prod_sum
        (f := fun (j : Fin d) (p : Equiv.Perm (Fin t)) =>
          Real.exp (lam * (g j p -
            (∑ q : Equiv.Perm (Fin t), g j q) /
              (Fintype.card (Equiv.Perm (Fin t)) : ℝ))))).symm
    rw [hfactor]
    simp only [Fintype.card_fun]
    rw [Finset.prod_div_distrib]
    congr 1
    rw [Nat.cast_pow, Finset.prod_const]
    simp [Fintype.card_fin]
  rw [hprod]
  calc
    ∏ j : Fin d, Probability.avg (fun p =>
        Real.exp (lam * (g j p - Probability.avg (g j)))) ≤
        ∏ _j : Fin d, Real.exp C := by
          apply Finset.prod_le_prod₀
          · intro j hj
            exact Probability.avg_nonneg (fun p => Real.exp_nonneg _)
          · intro j hj
            exact hmgf j
    _ = Real.exp ((d : ℝ) * C) := by
      rw [← Real.exp_sum]
      congr 1
      simp

/-- Center the labeled matching incidence count at its exact expectation. -/
lemma _root_.Games.EdgeGame.matchingZIncidenceCount_centered {d t : ℕ} (ht : 0 < t)
    (Z : Finset (Fin t × Fin t))
    (perms : Fin d → Equiv.Perm (Fin t)) :
    matchingZIncidenceCount Z perms - (d : ℝ) * (Z.card : ℝ) / (t : ℝ) =
      ∑ j : Fin d,
        (matchingZSingleCount Z (perms j) - Probability.avg (matchingZSingleCount Z)) := by
  unfold matchingZIncidenceCount
  rw [show (d : ℝ) * (Z.card : ℝ) / (t : ℝ) =
      ∑ j : Fin d, Probability.avg (matchingZSingleCount Z) by
    rw [matchingZSingleCount_avg ht]
    simp [div_eq_mul_inv]
    ring]
  simp only [Finset.sum_sub_distrib]

/-- Lemma D.2 of the paper (random matchings sample well) for nonempty `Z`, for the labeled
incidence statistic of the paper's martingale argument. -/
lemma _root_.Games.EdgeGame.lemma_random_permutation_incidence_of_nonempty {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    (Z : Finset (Fin t × Fin t)) (hZ : 0 < Z.card)
    (rho : ℝ) (hrho : 0 < rho) :
    Probability.eventProb (fun perms : Fin d → Equiv.Perm (Fin t) =>
      rho * ((Z.card : ℝ) / (t : ℝ)) * (d : ℝ) <
        |matchingZIncidenceCount Z perms -
          (d : ℝ) * (Z.card : ℝ) / (t : ℝ)|) ≤
      2 * Real.exp (-
        (rho * ((Z.card : ℝ) / (t : ℝ)) * (d : ℝ)) ^ (2 : ℕ) /
          (8 * (d : ℝ) * (t : ℝ))) := by
  classical
  let S : (Fin d → Equiv.Perm (Fin t)) → ℝ := fun perms =>
    ∑ j : Fin d,
      (matchingZSingleCount Z (perms j) - Probability.avg (matchingZSingleCount Z))
  let threshold : ℝ := rho * ((Z.card : ℝ) / (t : ℝ)) * (d : ℝ)
  let lam : ℝ := threshold / (4 * (d : ℝ) * (t : ℝ))
  let C : ℝ := (t : ℝ) * (2 : ℝ) ^ (2 : ℕ) * lam ^ (2 : ℕ) / 2
  have hdt : 0 < (d : ℝ) * (t : ℝ) := by
    positivity
  have hmean_pos : 0 < (Z.card : ℝ) / (t : ℝ) := by
    positivity
  have hthreshold_pos : 0 < threshold := by
    dsimp [threshold]
    positivity
  have hlam_pos : 0 < lam := by
    dsimp [lam]
    exact div_pos hthreshold_pos (by positivity)
  have hsingle (j : Fin d) :
      Probability.avg (fun p : Equiv.Perm (Fin t) =>
        Real.exp (lam *
          (matchingZSingleCount Z p - Probability.avg (matchingZSingleCount Z)))) ≤
        Real.exp ((t : ℝ) * (2 : ℝ) ^ (2 : ℕ) * lam ^ (2 : ℕ) / 2) := by
    exact Probability.avg_exp_perm_sub_avg_le t (matchingZSingleCount Z) 2 lam (by norm_num)
      (matchingZSingleCount_transposition_lipschitz Z)
  have hmgf :
      Probability.avg (fun perms : Fin d → Equiv.Perm (Fin t) =>
        Real.exp (lam * S perms)) ≤ Real.exp ((d : ℝ) * C) := by
    have h := avg_exp_sum_independent_perm_le
      (g := fun _ : Fin d => matchingZSingleCount Z) lam
      ((t : ℝ) * (2 : ℝ) ^ (2 : ℕ) * lam ^ (2 : ℕ) / 2) hsingle
    simpa [S, C] using h
  have hmgf_neg :
      Probability.avg (fun perms : Fin d → Equiv.Perm (Fin t) =>
        Real.exp (lam * (-S perms))) ≤ Real.exp ((d : ℝ) * C) := by
    have hsingle_neg (j : Fin d) :
        Probability.avg (fun p : Equiv.Perm (Fin t) =>
          Real.exp ((-lam) *
            (matchingZSingleCount Z p - Probability.avg (matchingZSingleCount Z)))) ≤
          Real.exp ((t : ℝ) * (2 : ℝ) ^ (2 : ℕ) * (-lam) ^ (2 : ℕ) / 2) := by
      exact Probability.avg_exp_perm_sub_avg_le t (matchingZSingleCount Z) 2 (-lam) (by norm_num)
        (matchingZSingleCount_transposition_lipschitz Z)
    have h := avg_exp_sum_independent_perm_le
      (g := fun _ : Fin d => matchingZSingleCount Z) (-lam)
      ((t : ℝ) * (2 : ℝ) ^ (2 : ℕ) * (-lam) ^ (2 : ℕ) / 2) hsingle_neg
    convert h using 1
    · congr 1
      funext perms
      congr 1
      dsimp [S]
      ring
    · congr 1
      dsimp [C]
      simp
  have hupper :
      Probability.eventProb (fun perms : Fin d → Equiv.Perm (Fin t) => threshold < S perms) ≤
        Real.exp (-lam * threshold + (d : ℝ) * C) := by
    exact Probability.HadLintest.eventProb_gt_le_exp_of_mgf_bound
      S (lam := lam) (t := threshold) (M := (d : ℝ) * C) hlam_pos hmgf
  have hlower :
      Probability.eventProb (fun perms : Fin d → Equiv.Perm (Fin t) => threshold < -S perms) ≤
        Real.exp (-lam * threshold + (d : ℝ) * C) := by
    exact Probability.HadLintest.eventProb_gt_le_exp_of_mgf_bound
      (fun perms => -S perms) (lam := lam) (t := threshold)
      (M := (d : ℝ) * C) hlam_pos hmgf_neg
  have hexponent :
      -lam * threshold + (d : ℝ) * C =
        -(threshold ^ (2 : ℕ) / (8 * (d : ℝ) * (t : ℝ))) := by
    dsimp [lam, C]
    field_simp [ne_of_gt (show (0 : ℝ) < 4 * (d : ℝ) * (t : ℝ) by positivity)]
    ring
  have hunion := Probability.eventProb_union3_le
    (Bad := fun perms : Fin d → Equiv.Perm (Fin t) => threshold < |S perms|)
    (A := fun perms => threshold < S perms)
    (B := fun perms => threshold < -S perms)
    (C := fun _ => False) (hBad := by
      intro perms hbad
      by_cases hS : 0 ≤ S perms
      · left
        simpa [abs_of_nonneg hS] using hbad
      · right
        left
        have hS' : S perms ≤ 0 := le_of_not_ge hS
        simpa [abs_of_nonpos hS'] using hbad)
  have htail :
      Probability.eventProb (fun perms : Fin d → Equiv.Perm (Fin t) => threshold < |S perms|) ≤
        2 * Real.exp (-threshold ^ (2 : ℕ) / (8 * (d : ℝ) * (t : ℝ))) := by
    calc
      Probability.eventProb (fun perms : Fin d → Equiv.Perm (Fin t) => threshold < |S perms|) ≤
          Probability.eventProb (fun perms => threshold < S perms) +
            Probability.eventProb (fun perms => threshold < -S perms) +
              Probability.eventProb (fun _ => False) := hunion
      _ = Probability.eventProb (fun perms => threshold < S perms) +
            Probability.eventProb (fun perms => threshold < -S perms) := by
              rw [Probability.eventProb_false, add_zero]
      _ ≤ Real.exp (-lam * threshold + (d : ℝ) * C) +
            Real.exp (-lam * threshold + (d : ℝ) * C) :=
              add_le_add hupper hlower
      _ = 2 * Real.exp (-threshold ^ (2 : ℕ) / (8 * (d : ℝ) * (t : ℝ))) := by
              rw [hexponent]
              ring_nf
  have hevent :
      (fun perms : Fin d → Equiv.Perm (Fin t) => threshold < |S perms|) =
        (fun perms : Fin d → Equiv.Perm (Fin t) =>
          rho * ((Z.card : ℝ) / (t : ℝ)) * (d : ℝ) <
            |matchingZIncidenceCount Z perms -
              (d : ℝ) * (Z.card : ℝ) / (t : ℝ)|) := by
    funext perms
    dsimp [threshold, S]
    rw [matchingZIncidenceCount_centered ht Z perms]
  rw [hevent] at htail
  exact htail

/-- Lemma D.2, including the empty `Z` case, which is deterministic. -/
lemma _root_.Games.EdgeGame.lemma_random_permutation_incidence {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    (Z : Finset (Fin t × Fin t)) (rho : ℝ) (hrho : 0 < rho) :
    Probability.eventProb (fun perms : Fin d → Equiv.Perm (Fin t) =>
      rho * ((Z.card : ℝ) / (t : ℝ)) * (d : ℝ) <
        |matchingZIncidenceCount Z perms -
          (d : ℝ) * (Z.card : ℝ) / (t : ℝ)|) ≤
      2 * Real.exp (-
        (rho * ((Z.card : ℝ) / (t : ℝ)) * (d : ℝ)) ^ (2 : ℕ) /
          (8 * (d : ℝ) * (t : ℝ))) := by
  classical
  by_cases hZ : Z.card = 0
  · have hZempty : Z = ∅ := Finset.card_eq_zero.mp hZ
    subst Z
    simp [matchingZIncidenceCount, matchingZSingleCount]
  · exact lemma_random_permutation_incidence_of_nonempty hd ht Z
      (Nat.pos_of_ne_zero hZ) rho hrho

/-- The bad incidence event for one large rectangle in Corollary D.4. -/
def _root_.Games.EdgeGame.rectangleIncidenceBad {d t : ℕ} (rho delta : ℝ)
    (S T : Finset (Fin t)) (perms : Fin d → Equiv.Perm (Fin t)) : Prop :=
  delta * (t : ℝ) ≤ (S.card : ℝ) ∧
    delta * (t : ℝ) ≤ (T.card : ℝ) ∧
      rho * (((S.product T).card : ℝ) / (t : ℝ)) * (d : ℝ) <
        |matchingZIncidenceCount (S.product T) perms -
          (d : ℝ) * ((S.product T).card : ℝ) / (t : ℝ)|

/-- Corollary D.4 of the paper (edge density), with the finite union bound and labeled
incidences explicit.  The `δ⁴` exponent is the exact consequence of the quadratic
single-rectangle tail. -/
lemma _root_.Games.EdgeGame.edge_density_incidence {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    (delta rho : ℝ) (hdelta : 0 < delta) (hrho : 0 < rho) :
    Probability.eventProb (fun perms : Fin d → Equiv.Perm (Fin t) =>
      ∃ ST : Finset (Fin t) × Finset (Fin t),
        rectangleIncidenceBad rho delta ST.1 ST.2 perms) ≤
      2 * (2 : ℝ) ^ (2 * t) *
        Real.exp (-(rho ^ (2 : ℕ)) * delta ^ (4 : ℕ) * (d : ℝ) * (t : ℝ) / 8) := by
  classical
  let bound : ℝ :=
    2 * Real.exp (-(rho ^ (2 : ℕ)) * delta ^ (4 : ℕ) * (d : ℝ) * (t : ℝ) / 8)
  have hpair (ST : Finset (Fin t) × Finset (Fin t)) :
      Probability.eventProb (fun perms : Fin d → Equiv.Perm (Fin t) =>
        rectangleIncidenceBad rho delta ST.1 ST.2 perms) ≤ bound := by
    by_cases hlarge :
        delta * (t : ℝ) ≤ (ST.1.card : ℝ) ∧
          delta * (t : ℝ) ≤ (ST.2.card : ℝ)
    · have htail := lemma_random_permutation_incidence hd ht
        (ST.1.product ST.2) rho hrho
      have hmon :
          Probability.eventProb (fun perms : Fin d → Equiv.Perm (Fin t) =>
            rectangleIncidenceBad rho delta ST.1 ST.2 perms) ≤
            Probability.eventProb (fun perms : Fin d → Equiv.Perm (Fin t) =>
              rho * (((ST.1.product ST.2).card : ℝ) / (t : ℝ)) * (d : ℝ) <
                |matchingZIncidenceCount (ST.1.product ST.2) perms -
                  (d : ℝ) * (ST.1.product ST.2).card / (t : ℝ)|) := by
        apply Probability.eventProb_mono
        intro perms h
        exact h.2.2
      have harea :
          delta ^ (2 : ℕ) ≤
            (((ST.1.product ST.2).card : ℝ) / (t : ℝ) ^ (2 : ℕ)) := by
        have hcardprod : (ST.1.product ST.2).card = ST.1.card * ST.2.card :=
          Finset.card_product _ _
        rw [hcardprod]
        have hprod :
            (delta * (t : ℝ)) * (delta * (t : ℝ)) ≤
              (ST.1.card : ℝ) * (ST.2.card : ℝ) := by
          exact mul_le_mul hlarge.1 hlarge.2 (by positivity) (by positivity)
        apply (le_div_iff₀ (by positivity : (0 : ℝ) < (t : ℝ) ^ (2 : ℕ))).2
        norm_num [Nat.cast_mul] at hprod ⊢
        nlinarith [hprod]
      have hsq :
          delta ^ (4 : ℕ) ≤
            ((((ST.1.product ST.2).card : ℝ) / (t : ℝ) ^ (2 : ℕ)) ^ (2 : ℕ)) := by
        nlinarith [harea]
      have hexponent_le :
          rho ^ (2 : ℕ) * delta ^ (4 : ℕ) * (d : ℝ) * (t : ℝ) / 8 ≤
            (rho * (((ST.1.product ST.2).card : ℝ) / (t : ℝ)) * (d : ℝ)) ^ (2 : ℕ) /
              (8 * (d : ℝ) * (t : ℝ)) := by
        have hscale :
            0 ≤ rho ^ (2 : ℕ) * (d : ℝ) * (t : ℝ) / 8 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hsq hscale
        have hrewrite :
            (rho ^ (2 : ℕ) * delta ^ (4 : ℕ) * (d : ℝ) * (t : ℝ) / 8) =
              (rho ^ (2 : ℕ) * (d : ℝ) * (t : ℝ) / 8) * delta ^ (4 : ℕ) := by ring
        have hrewrite' :
            (rho ^ (2 : ℕ) * (d : ℝ) * (t : ℝ) / 8) *
                (((ST.1.product ST.2).card : ℝ) / (t : ℝ) ^ (2 : ℕ)) ^ (2 : ℕ) =
              (rho * (((ST.1.product ST.2).card : ℝ) / (t : ℝ)) * (d : ℝ)) ^ (2 : ℕ) /
                (8 * (d : ℝ) * (t : ℝ)) := by
          field_simp [ne_of_gt (show (0 : ℝ) < (d : ℝ) by exact_mod_cast hd),
            ne_of_gt (show (0 : ℝ) < (t : ℝ) by exact_mod_cast ht)]
        rw [hrewrite]
        exact hmul.trans_eq hrewrite'
      have hexp :
          2 * Real.exp (-
              (rho * (((ST.1.product ST.2).card : ℝ) / (t : ℝ)) * (d : ℝ)) ^ (2 : ℕ) /
                (8 * (d : ℝ) * (t : ℝ))) ≤ bound := by
        dsimp [bound]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        apply Real.exp_le_exp.mpr
        calc
          -(rho * (((ST.1.product ST.2).card : ℝ) / (t : ℝ)) * (d : ℝ)) ^ (2 : ℕ) /
              (8 * (d : ℝ) * (t : ℝ)) =
            -((rho * (((ST.1.product ST.2).card : ℝ) / (t : ℝ)) * (d : ℝ)) ^ (2 : ℕ) /
              (8 * (d : ℝ) * (t : ℝ))) := by ring
          _ ≤ -(rho ^ (2 : ℕ) * delta ^ (4 : ℕ) * (d : ℝ) * (t : ℝ) / 8) :=
            neg_le_neg hexponent_le
          _ = -rho ^ (2 : ℕ) * delta ^ (4 : ℕ) * (d : ℝ) * (t : ℝ) / 8 := by ring
      exact hmon.trans (htail.trans hexp)
    · have hzero :
          (fun perms : Fin d → Equiv.Perm (Fin t) =>
            rectangleIncidenceBad rho delta ST.1 ST.2 perms) =
            (fun _ => False) := by
        funext perms
        apply propext
        constructor
        · intro h
          exact (hlarge ⟨h.1, h.2.1⟩).elim
        · intro h
          exact h.elim
      rw [hzero, Probability.eventProb_false]
      dsimp [bound]
      positivity
  have hunion := Probability.eventProb_exists_le_sum
    (Ω := Fin d → Equiv.Perm (Fin t))
    (ι := Finset (Fin t) × Finset (Fin t))
    (fun ST => fun perms => rectangleIncidenceBad rho delta ST.1 ST.2 perms)
  calc
    Probability.eventProb (fun perms : Fin d → Equiv.Perm (Fin t) =>
        ∃ ST : Finset (Fin t) × Finset (Fin t),
          rectangleIncidenceBad rho delta ST.1 ST.2 perms) ≤
        ∑ ST : Finset (Fin t) × Finset (Fin t),
          Probability.eventProb (fun perms => rectangleIncidenceBad rho delta ST.1 ST.2 perms) := hunion
    _ ≤ ∑ _ST : Finset (Fin t) × Finset (Fin t), bound := by
      apply Finset.sum_le_sum
      intro ST hST
      exact hpair ST
    _ = (Fintype.card (Finset (Fin t) × Finset (Fin t)) : ℝ) * bound := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = 2 * (2 : ℝ) ^ (2 * t) *
        Real.exp (-(rho ^ (2 : ℕ)) * delta ^ (4 : ℕ) * (d : ℝ) * (t : ℝ) / 8) := by
      have hcard : Fintype.card (Finset (Fin t) × Finset (Fin t)) = 2 ^ (2 * t) := by
        rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
        rw [← pow_add]
        congr 1
        omega
      rw [hcard]
      simp [bound]
      ring

/-- The density deviation event for one large rectangle, using the explicit matching carrier. -/
def _root_.Games.EdgeGame.rectangleDensityBad {d t : ℕ} (rho delta : ℝ)
    (S T : Finset (Fin t)) (perms : Fin d → Equiv.Perm (Fin t)) : Prop :=
  delta * (t : ℝ) ≤ (S.card : ℝ) ∧
    delta * (t : ℝ) ≤ (T.card : ℝ) ∧
      rho * (d : ℝ) / (t : ℝ) <
        |matchingZIncidenceCount (S.product T) perms /
            ((S.card : ℝ) * (T.card : ℝ)) - (d : ℝ) / (t : ℝ)|

/-- The incidence union bound of `edge_density_incidence`, normalized to the paper's density
expression. -/
lemma _root_.Games.EdgeGame.edge_density_ratio {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    (delta rho : ℝ) (hdelta : 0 < delta) (hrho : 0 < rho) :
    Probability.eventProb (fun perms : Fin d → Equiv.Perm (Fin t) =>
      ∃ ST : Finset (Fin t) × Finset (Fin t),
        rectangleDensityBad rho delta ST.1 ST.2 perms) ≤
      2 * (2 : ℝ) ^ (2 * t) *
        Real.exp (-(rho ^ (2 : ℕ)) * delta ^ (4 : ℕ) * (d : ℝ) * (t : ℝ) / 8) := by
  have hsubset : ∀ (S T : Finset (Fin t))
      (perms : Fin d → Equiv.Perm (Fin t)),
      rectangleDensityBad rho delta S T perms →
        rectangleIncidenceBad rho delta S T perms := by
    intro S T perms h
    rcases h with ⟨hS, hT, hbad⟩
    refine ⟨hS, hT, ?_⟩
    have hδt : 0 < delta * (t : ℝ) := mul_pos hdelta (by exact_mod_cast ht)
    have hs : 0 < (S.card : ℝ) := lt_of_lt_of_le hδt hS
    have hTpos : 0 < (T.card : ℝ) := lt_of_lt_of_le hδt hT
    have hst : 0 < (S.card : ℝ) * (T.card : ℝ) := mul_pos hs hTpos
    have hcard : (S.product T).card = S.card * T.card := Finset.card_product _ _
    have hmul := mul_lt_mul_of_pos_left hbad hst
    have hidentity :
        (S.card : ℝ) * (T.card : ℝ) *
            (matchingZIncidenceCount (S.product T) perms /
              ((S.card : ℝ) * (T.card : ℝ)) - (d : ℝ) / (t : ℝ)) =
          matchingZIncidenceCount (S.product T) perms -
            (d : ℝ) * ((S.product T).card : ℝ) / (t : ℝ) := by
      rw [hcard]
      field_simp [ne_of_gt hs, ne_of_gt hTpos, ne_of_gt
        (show (0 : ℝ) < (t : ℝ) by exact_mod_cast ht)]
      norm_num [Nat.cast_mul] at ⊢
      ring
    calc
      rho * (((S.product T).card : ℝ) / (t : ℝ)) * (d : ℝ) =
          (S.card : ℝ) * (T.card : ℝ) * (rho * (d : ℝ) / (t : ℝ)) := by
            rw [hcard]
            norm_num [Nat.cast_mul]
            ring
      _ < (S.card : ℝ) * (T.card : ℝ) *
          |matchingZIncidenceCount (S.product T) perms /
              ((S.card : ℝ) * (T.card : ℝ)) - (d : ℝ) / (t : ℝ)| := hmul
      _ = |matchingZIncidenceCount (S.product T) perms -
          (d : ℝ) * ((S.product T).card : ℝ) / (t : ℝ)| := by
            rw [← hidentity, abs_mul, abs_of_pos hst]
  have hmono :
      Probability.eventProb (fun perms : Fin d → Equiv.Perm (Fin t) =>
        ∃ ST : Finset (Fin t) × Finset (Fin t),
          rectangleDensityBad rho delta ST.1 ST.2 perms) ≤
        Probability.eventProb (fun perms : Fin d → Equiv.Perm (Fin t) =>
          ∃ ST : Finset (Fin t) × Finset (Fin t),
            rectangleIncidenceBad rho delta ST.1 ST.2 perms) := by
    apply Probability.eventProb_mono
    intro perms h
    rcases h with ⟨ST, hST⟩
    refine ⟨ST, hsubset ST.1 ST.2 perms hST⟩
  exact hmono.trans (edge_density_incidence hd ht delta rho hdelta hrho)

/-- The labeled incidence count as a natural cardinality. -/
def _root_.Games.EdgeGame.matchingZIncidenceCountNat {d t : ℕ}
    (Z : Finset (Fin t × Fin t)) (perms : Fin d → Equiv.Perm (Fin t)) : ℕ :=
  (Finset.univ.filter (fun e : Fin d × Fin t =>
    (e.2, perms e.1 e.2) ∈ Z)).card

/-- The number of distinct visible pairs in a rectangle. -/
def _root_.Games.EdgeGame.matchingSimpleZCount {d t : ℕ}
    (Z : Finset (Fin t × Fin t)) (perms : Fin d → Equiv.Perm (Fin t)) : ℕ :=
  ((Finset.univ.image (fun e : Fin d × Fin t => (e.2, perms e.1 e.2))).filter
    (fun p => p ∈ Z)).card

lemma _root_.Games.EdgeGame.matchingZIncidenceCount_eq_nat {d t : ℕ}
    (Z : Finset (Fin t × Fin t)) (perms : Fin d → Equiv.Perm (Fin t)) :
    matchingZIncidenceCount Z perms = (matchingZIncidenceCountNat Z perms : ℝ) := by
  unfold matchingZIncidenceCount matchingZIncidenceCountNat
  calc
    (∑ j : Fin d, ∑ i : Fin t,
        if (i, perms j i) ∈ Z then (1 : ℝ) else 0) =
        ∑ e : Fin d × Fin t,
          if (e.2, perms e.1 e.2) ∈ Z then (1 : ℝ) else 0 := by
            rw [Fintype.sum_prod_type]
    _ = (Finset.univ.filter (fun e : Fin d × Fin t =>
          (e.2, perms e.1 e.2) ∈ Z)).card := by
            rw [Finset.sum_boole]

lemma _root_.Games.EdgeGame.matchingRectangleCarrier_card_eq_incidenceCountNat {d t : ℕ}
    (perms : Fin d → Equiv.Perm (Fin t)) (S T : Finset (Fin t)) :
    (matchingRectangleCarrier perms S T).card =
      matchingZIncidenceCountNat (S.product T) perms := by
  unfold matchingRectangleCarrier matchingZIncidenceCountNat
  congr 1
  ext e
  simp [Finset.mem_product]

/-- The density estimate gives the quadratic-in-`δ` carrier size needed by the constraint tail.
This is the graph step in the proof of Lemma D.1; it does not identify the explicit
matching-incidence carrier with a simple edge set. -/
lemma _root_.Games.EdgeGame.matchingRectangleCarrier_lower_of_density_good
    {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    (perms : Fin d → Equiv.Perm (Fin t)) (δ η : ℝ)
    (hδ : 0 < δ) (hηhalf : η ≤ 1 / 2)
    {S T : Finset (Fin t)}
    (hS : δ * (t : ℝ) ≤ (S.card : ℝ))
    (hT : δ * (t : ℝ) ≤ (T.card : ℝ))
    (hgood : ¬ rectangleDensityBad η δ S T perms) :
    δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ) / 2 ≤
      (matchingRectangleCarrier perms S T).card := by
  classical
  have hδt : 0 < δ * (t : ℝ) := by
    positivity
  have hs : 0 < (S.card : ℝ) := lt_of_lt_of_le hδt hS
  have hTpos : 0 < (T.card : ℝ) := lt_of_lt_of_le hδt hT
  have hst : 0 < (S.card : ℝ) * (T.card : ℝ) := mul_pos hs hTpos
  have hdev :
      |matchingZIncidenceCount (S.product T) perms /
          ((S.card : ℝ) * (T.card : ℝ)) - (d : ℝ) / (t : ℝ)| ≤
        η * (d : ℝ) / (t : ℝ) := by
    apply le_of_not_gt
    intro hbad
    exact hgood ⟨hS, hT, hbad⟩
  have hratio :
      (d : ℝ) / (t : ℝ) / 2 ≤
        matchingZIncidenceCount (S.product T) perms /
          ((S.card : ℝ) * (T.card : ℝ)) := by
    have hleft := (abs_le.mp hdev).1
    have hnonneg :
        0 ≤ (d : ℝ) / (t : ℝ) * (1 / 2 - η) := by
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hηhalf)
    have hleft' :
        -(η * ((d : ℝ) / (t : ℝ))) ≤
          matchingZIncidenceCount (S.product T) perms /
            ((S.card : ℝ) * (T.card : ℝ)) - (d : ℝ) / (t : ℝ) := by
      simpa [div_eq_mul_inv, mul_assoc] using hleft
    have hq :
        (d : ℝ) / (t : ℝ) / 2 ≤
          (d : ℝ) / (t : ℝ) - η * ((d : ℝ) / (t : ℝ)) := by
      nlinarith [hnonneg]
    linarith
  have hcountmul :
      ((d : ℝ) / (t : ℝ) / 2) * ((S.card : ℝ) * (T.card : ℝ)) ≤
        matchingZIncidenceCount (S.product T) perms := by
    exact (le_div_iff₀ hst).mp hratio
  have hprod :
      δ * (t : ℝ) * (δ * (t : ℝ)) ≤
        (S.card : ℝ) * (T.card : ℝ) := by
    calc
      δ * (t : ℝ) * (δ * (t : ℝ)) ≤
          (S.card : ℝ) * (δ * (t : ℝ)) := by
        exact mul_le_mul_of_nonneg_right hS (by positivity)
      _ ≤ (S.card : ℝ) * (T.card : ℝ) := by
        exact mul_le_mul_of_nonneg_left hT (le_of_lt hs)
  have hscaled :
      ((d : ℝ) / (t : ℝ) / 2) * (δ * (t : ℝ) * (δ * (t : ℝ))) ≤
        ((d : ℝ) / (t : ℝ) / 2) * ((S.card : ℝ) * (T.card : ℝ)) := by
    exact mul_le_mul_of_nonneg_left hprod (by positivity)
  have hcarrierNat :
      (matchingRectangleCarrier perms S T).card =
        matchingZIncidenceCountNat (S.product T) perms :=
    matchingRectangleCarrier_card_eq_incidenceCountNat perms S T
  have hcount_card :
      matchingZIncidenceCount (S.product T) perms =
        ((matchingRectangleCarrier perms S T).card : ℝ) := by
    rw [matchingZIncidenceCount_eq_nat, ← hcarrierNat]
  calc
    δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ) / 2 =
        ((d : ℝ) / (t : ℝ) / 2) *
          (δ * (t : ℝ) * (δ * (t : ℝ))) := by
            field_simp [ne_of_gt (show (0 : ℝ) < (t : ℝ) by exact_mod_cast ht)]
    _ ≤ ((d : ℝ) / (t : ℝ) / 2) *
        ((S.card : ℝ) * (T.card : ℝ)) := hscaled
    _ ≤ matchingZIncidenceCount (S.product T) perms := hcountmul
    _ = (matchingRectangleCarrier perms S T).card := hcount_card

/-- The bad simple-edge density event for one large rectangle. -/
def _root_.Games.EdgeGame.rectangleSimpleDensityBad {d t : ℕ} (rho delta : ℝ)
    (S T : Finset (Fin t)) (perms : Fin d → Equiv.Perm (Fin t)) : Prop :=
  delta * (t : ℝ) ≤ (S.card : ℝ) ∧
    delta * (t : ℝ) ≤ (T.card : ℝ) ∧
      rho * (d : ℝ) / (t : ℝ) <
        |(matchingSimpleZCount (S.product T) perms : ℝ) /
            ((S.card : ℝ) * (T.card : ℝ)) - (d : ℝ) / (t : ℝ)|

/-- Under a uniform explicit-edge verifier, the conditioned rectangle value of a strategy is the
ratio of its accepted incidences to all incidences in the rectangle. -/
theorem _root_.Games.EdgeGame.onRectangle_winProb_eq_card_ratio
    (G : EdgeGame X Y A B E) (S : Finset X) (T : Finset Y)
    (h : G.rectangleMassNNReal S T ≠ 0)
    (σ : Strategy X Y A B)
    (huniform : G.q = FDist.uniform E) :
    (G.onRectangle S T h).winProb σ =
      ((Finset.univ.filter (fun e =>
        G.rectangleEvent S T e ∧
          G.wins e (σ.1 (G.left e)) (σ.2 (G.right e)))).card : ℝ) /
        (G.rectangleEdgeCount S T : ℝ) := by
  classical
  have h' : G.q.probNNReal (G.rectangleEvent S T) ≠ 0 := h
  change (G.q.cond (G.rectangleEvent S T) h').prob
      (fun e => G.wins e (σ.1 (G.left e)) (σ.2 (G.right e))) = _
  rw [FDist.cond_prob_eq G.q (G.rectangleEvent S T)]
  rw [huniform]
  rw [uniform_prob_eq_filter_card E]
  rw [uniform_prob_eq_filter_card E]
  unfold rectangleEdgeCount
  simp only [rectangleEvent]
  field_simp

/-- The final fortification step: a strategy whose accepted-incidence ratio on a rectangle exceeds
`value + ε` contradicts the conditioned value bound. -/
theorem _root_.Games.EdgeGame.not_fortified_of_strategy_card_ratio
    [Nonempty A] [Nonempty B]
    (G : EdgeGame X Y A B E) (S : Finset X) (T : Finset Y)
    (σ : Strategy X Y A B) (δ ε : ℝ)
    (huniform : G.q = FDist.uniform E)
    (hfortified : G.IsFortified δ ε)
    (hlarge : δ * (Fintype.card X : ℝ) ≤ S.card ∧
      δ * (Fintype.card Y : ℝ) ≤ T.card)
    (hrectpos : 0 < (G.rectangleEdgeCount S T : ℝ))
    (hcount : G.value + ε <
      ((Finset.univ.filter (fun e =>
        G.rectangleEvent S T e ∧
          G.wins e (σ.1 (G.left e)) (σ.2 (G.right e)))).card : ℝ) /
        (G.rectangleEdgeCount S T : ℝ)) : False := by
  classical
  have hEpos : 0 < (Fintype.card E : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hrectprob : 0 < G.q.prob (G.rectangleEvent S T) := by
    rw [huniform, uniform_prob_eq_filter_card E]
    unfold rectangleEdgeCount at hrectpos
    exact div_pos (by exact_mod_cast hrectpos) hEpos
  have hmass : G.rectangleMassNNReal S T ≠ 0 := by
    exact FDist.probNNReal_ne_zero_of_prob_pos G.q
      (G.rectangleEvent S T) hrectprob
  have hval := hfortified S T hlarge hmass
  have hwin := onRectangle_winProb_eq_card_ratio G S T hmass σ huniform
  have hstrategy := (G.onRectangle S T hmass).strategyValue_le_value σ
  rw [hwin] at hstrategy
  linarith

/-! ### The parallel-edge-free carrier used in the first case of the proof in Appendix A -/

/-- The base incidence carrier has no parallel visible question pairs. -/
def _root_.Games.EdgeGame.IsSimple (G : EdgeGame X Y A B E) : Prop :=
  Function.Injective (fun e : E => (G.left e, G.right e))

/-- The number of repeated left vertices whose `s`-coordinate is `x`. -/
def _root_.Games.EdgeGame.leftWeight
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (s : Fin k)
    {i : Fin k} (emb : CoordinateEmbedding R i) (x : X) : ℕ :=
  (Finset.univ.filter (fun v : X => emb.left v s = x)).card

/-- Uniform marginals make the concrete blowup an integer: every base incidence has the same
natural-number source fiber.  This replaces the paper's informal regime for `z` by natural dyadic
buckets. -/
theorem _root_.Games.EdgeGame.sizeBlowup_eq_source_fiber_card
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (hMarg : HasUniformMarginals R)
    (i : Fin k) (e : E) :
    sizeBlowup R =
      ((Finset.univ.filter (fun h => R.source h i = e)).card : ℝ) := by
  have hEpos : 0 < (Fintype.card E : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hE'pos : 0 < (Fintype.card E' : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hratio := source_fiber_card_ratio R hMarg i e
  field_simp [ne_of_gt hEpos, ne_of_gt hE'pos] at hratio
  rw [sizeBlowup_eq_card_ratio]
  apply (div_eq_iff (ne_of_gt hEpos)).2
  nlinarith

/-- Uniform marginals force the repeated source carrier to cover every base incidence, so the
size blowup is at least `1`.  This is weaker than the separate threshold `512` used by the finite
selector. -/
theorem _root_.Games.EdgeGame.one_le_sizeBlowup_of_uniform_marginals
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (hk : 0 < k)
    (hMarg : HasUniformMarginals R) :
    1 ≤ sizeBlowup R := by
  classical
  let i : Fin k := ⟨0, hk⟩
  have hsurj : Function.Surjective (fun h : E' => R.source h i) := by
    intro e
    have hratio := source_fiber_card_ratio R hMarg i e
    have hfiberpos :
        0 < ((Finset.univ.filter (fun h => R.source h i = e)).card : ℝ) := by
      have hEpos : 0 < (Fintype.card E : ℝ) := by
        exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
      have hE'pos : 0 < (Fintype.card E' : ℝ) := by
        exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
      have hright :
          0 < (1 : ℝ) / (Fintype.card E : ℝ) := by positivity
      have hratio' :
          ((Finset.univ.filter (fun h => R.source h i = e)).card : ℝ) /
              (Fintype.card E' : ℝ) =
            1 / (Fintype.card E : ℝ) := hratio
      have hleft :
          0 < ((Finset.univ.filter (fun h => R.source h i = e)).card : ℝ) /
              (Fintype.card E' : ℝ) := by
        rw [hratio']
        exact hright
      rcases (div_pos_iff.mp hleft) with hpos | hneg
      · exact hpos.1
      · exact False.elim ((not_lt_of_ge hE'pos.le) hneg.2)
    have hfiberposNat :
        0 < (Finset.univ.filter (fun h => R.source h i = e)).card := by
      exact_mod_cast hfiberpos
    obtain ⟨h, hh⟩ := Finset.card_pos.mp hfiberposNat
    exact ⟨h, (Finset.mem_filter.mp hh).2⟩
  have hcard : Fintype.card E ≤ Fintype.card E' :=
    Fintype.card_le_of_surjective (fun h : E' => R.source h i) hsurj
  have hEpos : 0 < (Fintype.card E : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  rw [sizeBlowup_eq_card_ratio]
  apply (le_div_iff₀ hEpos).2
  simpa using (show (Fintype.card E : ℝ) ≤ (Fintype.card E' : ℝ) by
    exact_mod_cast hcard)

theorem _root_.Games.EdgeGame.one_le_mryProfileSizeBlowup
    {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    {k : ℕ} (P : MRYRepeatedEdgeProfile Alphabet k) (n : ℕ) (hk : 0 < k) :
    1 ≤ mryProfileSizeBlowup P n := by
  classical
  let g : MRYCanonicalGame n Alphabet :=
    (fun _ => ⟨0, Nat.succ_pos n⟩,
      fun _ => ⟨0, Nat.succ_pos n⟩,
      fun _ _ _ => true)
  let : Nonempty (MRYCanonicalGame n Alphabet) := ⟨g⟩
  let := P.carrierFintype n g
  let := P.carrierNonempty n g
  have hg : 1 ≤ sizeBlowup (P.repeated n g) :=
    one_le_sizeBlowup_of_uniform_marginals
      (P.repeated n g) hk (P.uniformMarginals n g)
  exact hg.trans (sizeBlowup_le_mryProfileSizeBlowup P n g)

/-- Uniform marginals give the lower bound `1` for the varying-endpoint finite profile. This does
not give the separate finite selector threshold `512`. -/
theorem _root_.Games.EdgeGame.one_le_mryFiniteProfileSizeBlowup
    {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    {k : ℕ} (P : MRYFiniteRepeatedEdgeProfile Alphabet k) (n : ℕ) (hk : 0 < k) :
    1 ≤ mryFiniteProfileSizeBlowup P n := by
  classical
  let G : MRYFiniteCanonicalGame n Alphabet := MRYFiniteCanonicalGame.default
  let : Nonempty (MRYFiniteCanonicalGame n Alphabet) := ⟨G⟩
  let := P.carrierFintype n G
  let := P.carrierNonempty n G
  have hG : 1 ≤ sizeBlowup (P.repeated n G) :=
    one_le_sizeBlowup_of_uniform_marginals
      (P.repeated n G) hk (P.uniformMarginals n G)
  exact hG.trans (sizeBlowup_le_mryFiniteProfileSizeBlowup P n G)

/-- The incidence carrier obtained by lifting every base edge through an embedding. -/
def _root_.Games.EdgeGame.liftedCarrier
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') {i : Fin k}
    (emb : CoordinateEmbedding R i) : Finset E' :=
  Finset.univ.image emb.lift

omit [Nonempty E] in
theorem _root_.Games.EdgeGame.CoordinateEmbedding.source_coordinate_eq
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (i : Fin k)
    (emb : CoordinateEmbedding R i) (hsimple : G.IsSimple) (e : E) :
    R.source (emb.lift e) i = e := by
  apply hsimple
  apply Prod.ext
  · calc
      G.left (R.source (emb.lift e) i) = R.H.left (emb.lift e) i := by
        rw [R.left_eq]
      _ = emb.left (G.left e) i := by rw [emb.lift_left]
      _ = G.left e := emb.left_coordinate _
  · calc
      G.right (R.source (emb.lift e) i) = R.H.right (emb.lift e) i := by
        rw [R.right_eq]
      _ = emb.right (G.right e) i := by rw [emb.lift_right]
      _ = G.right e := emb.right_coordinate _

omit [Nonempty E] in
theorem _root_.Games.EdgeGame.CoordinateEmbedding.lift_injective_of_simple
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (i : Fin k)
    (emb : CoordinateEmbedding R i) (hsimple : G.IsSimple) :
    Function.Injective emb.lift := by
  intro e₁ e₂ he
  calc
    e₁ = R.source (emb.lift e₁) i :=
      (emb.source_coordinate_eq R i hsimple e₁).symm
    _ = R.source (emb.lift e₂) i := by rw [he]
    _ = e₂ := emb.source_coordinate_eq R i hsimple e₂

omit [Nonempty E] in
/-- The explicit-edge embedding law makes the full incidence lift injective, including parallel
incidences.  This is used in the multiset version of the argument of Appendix A. -/
theorem _root_.Games.EdgeGame.CoordinateEmbedding.lift_injective
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (i : Fin k)
    (emb : CoordinateEmbedding R i) :
    Function.Injective emb.lift := by
  intro e₁ e₂ he
  calc
    e₁ = R.source (emb.lift e₁) i := (emb.source_coordinate e₁).symm
    _ = R.source (emb.lift e₂) i := by rw [he]
    _ = e₂ := emb.source_coordinate e₂

omit [Nonempty E] in
theorem _root_.Games.EdgeGame.CoordinateEmbedding.liftedCarrier_card
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (i : Fin k)
    (emb : CoordinateEmbedding R i) :
    (liftedCarrier R emb).card = Fintype.card E := by
  unfold liftedCarrier
  rw [Finset.card_image_iff.mpr]
  · simp
  · intro e₁ he₁ e₂ he₂ he
    exact emb.lift_injective R i he

omit [Nonempty E] in
theorem _root_.Games.EdgeGame.CoordinateEmbedding.lifted_left_count
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (i s : Fin k)
    (emb : CoordinateEmbedding R i) (x : X) (d : ℕ)
    (hreg : ∀ x, G.leftDegree x = d) :
    ((liftedCarrier R emb).filter
        (fun h => R.H.left h s = x)).card = leftWeight R s emb x * d := by
  have hlift : Function.Injective emb.lift := emb.lift_injective R i
  let P : E → Prop := fun e => emb.left (G.left e) s = x
  have hfilter :
      (liftedCarrier R emb).filter (fun h => R.H.left h s = x) =
        (Finset.univ.filter P).image emb.lift := by
    ext h
    constructor
    · intro hh
      have hh' := Finset.mem_filter.mp hh
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hh'.1
      apply Finset.mem_image.mpr
      refine ⟨e, ?_, rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have hcoord : emb.left (G.left e) s = x := by
        calc
          emb.left (G.left e) s = R.H.left (emb.lift e) s := by
            rw [emb.lift_left]
          _ = x := hh'.2
      exact hcoord
    · intro hh
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hh
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩, ?_⟩
      rw [emb.lift_left]
      exact (Finset.mem_filter.mp he).2
  rw [hfilter]
  rw [Finset.card_image_iff.mpr]
  · let Dom := Σ v : {v : X // emb.left v s = x}, {e : E // G.left e = v.1}
    let Cod := {e : E // emb.left (G.left e) s = x}
    let ecard : Dom ≃ Cod :=
      { toFun := fun z => ⟨z.2.1, by simpa [z.2.2] using z.1.2⟩
        invFun := fun z => ⟨⟨G.left z.1, z.2⟩, ⟨z.1, rfl⟩⟩
        left_inv := by
          intro z
          cases z with
          | mk v e =>
              cases v with
              | mk v hv =>
                  cases e with
                  | mk e he =>
                      cases he
                      rfl
        right_inv := by
          intro z
          cases z with
          | mk e he =>
              apply Subtype.ext
              rfl }
    have hcard_cod : Fintype.card Cod = (Finset.univ.filter P).card := by
      simpa [Cod, P] using
        (Fintype.card_of_subtype (s := Finset.univ.filter P)
          (p := fun e : E => emb.left (G.left e) s = x)
          (fun e => by simp [P]))
    have hcard_dom : Fintype.card Dom = leftWeight R s emb x * d := by
      simp only [Dom, Fintype.card_sigma]
      calc
        (∑ v : {v : X // emb.left v s = x},
            Fintype.card {e : E // G.left e = v.1}) =
            ∑ v : {v : X // emb.left v s = x}, G.leftDegree v.1 := by
          apply Finset.sum_congr rfl
          intro v hv
          have hcard : Fintype.card {e : E // G.left e = v.1} =
              G.leftDegree v.1 := by
            unfold leftDegree
            apply Fintype.card_of_subtype
            intro e
            simp
          exact hcard
        _ = ∑ v : {v : X // emb.left v s = x}, d := by
          apply Finset.sum_congr rfl
          intro v hv
          exact hreg v.1
        _ = leftWeight R s emb x * d := by
          have hweight :
              Fintype.card {v : X // emb.left v s = x} = leftWeight R s emb x := by
            simpa [leftWeight] using
              (Fintype.card_of_subtype (s := Finset.univ.filter
                (fun v : X => emb.left v s = x)) (fun v => by simp))
          rw [← hweight]
          simp
    calc
      (Finset.univ.filter P).card = Fintype.card Cod := hcard_cod.symm
      _ = Fintype.card Dom := (Fintype.card_congr ecard).symm
      _ = leftWeight R s emb x * d := hcard_dom
  · intro a ha b hb hab
    exact hlift hab

/-- The number of repeated right vertices whose `s`-coordinate is `y`. -/
def _root_.Games.EdgeGame.rightWeight
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (s : Fin k)
    {i : Fin k} (emb : CoordinateEmbedding R i) (y : Y) : ℕ :=
  (Finset.univ.filter (fun v : Y => emb.right v s = y)).card

/-- Coordinatewise lift of a deterministic base strategy to repeated question vectors. -/
def _root_.Games.EdgeGame.coordinatewiseRepeatedStrategy
    {k : ℕ} (σ : Strategy X Y A B) :
    Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B) :=
  (fun xs i => σ.1 (xs i), fun ys i => σ.2 (ys i))

omit [Nonempty E] in
/-- A finite explicit-edge game has a deterministic strategy attaining its value. -/
theorem _root_.Games.EdgeGame.exists_strategy_value
    (G : EdgeGame X Y A B E) [Nonempty A] [Nonempty B] :
    ∃ σ : Strategy X Y A B, G.winProb σ = G.value := by
  classical
  unfold value
  have hnonempty :
      ((Finset.univ : Finset (Strategy X Y A B)).image G.winProb).Nonempty := by
    rw [Finset.image_nonempty]
    exact Finset.univ_nonempty
  have hmem :
      ((Finset.univ : Finset (Strategy X Y A B)).image G.winProb).max' hnonempty ∈
        ((Finset.univ : Finset (Strategy X Y A B)).image G.winProb) :=
    Finset.max'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨σ, _hσ, hσ⟩
  exact ⟨σ, hσ⟩

/-- The deterministic part of Lemma D.1: once every qualifying rectangle and assignment avoids the
two-sided constraint event, the explicit matching game has the claimed value and fortification
bounds.  The lower-tail half is needed for the lower bound on the base value. -/
theorem _root_.Games.EdgeGame.matchingConstraintTable_good_game
    {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    (perms : Fin d → Equiv.Perm (Fin t))
    (β : NNReal) (η δ : ℝ) (hδ1 : δ ≤ 1)
    (ω : ((Fin d × Fin t) × (Alphabet × Alphabet)) → Bool)
    (hgood : ∀ q : {q : rectangleAssignmentIndex t Alphabet Alphabet //
        rectangleAssignmentQualifies δ q},
      ¬ matchingRectangleConstraintBadTwoSided perms (β : ℝ) η δ ω q) :
    let G := matchingGame hd ht perms (fun e a b => ω (e, (a, b)) = true)
    G.value ≤ (β : ℝ) + η ∧
      (β : ℝ) - η ≤ G.value ∧ G.IsFortified δ (2 * η) := by
  classical
  let : Nonempty (Fin d × Fin t) := ⟨(⟨0, hd⟩, ⟨0, ht⟩)⟩
  let G : EdgeGame (Fin t) (Fin t) Alphabet Alphabet (Fin d × Fin t) :=
    matchingGame hd ht perms (fun e a b => ω (e, (a, b)) = true)
  change G.value ≤ (β : ℝ) + η ∧
    (β : ℝ) - η ≤ G.value ∧ G.IsFortified δ (2 * η)
  have hEpos : 0 < (Fintype.card (Fin d × Fin t) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hcount_card :
      ∀ (S T : Finset (Fin t)) (a b : Fin t → Alphabet),
        finsetConstraintSuccessCount (matchingRectangleCarrier perms S T) ω
            (fun e => a e.2) (fun e => b (perms e.1 e.2)) =
          (Finset.card ((matchingRectangleCarrier perms S T).filter (fun e =>
            ω (e, (a e.2, b (perms e.1 e.2))) = true)) : ℝ) := by
    intro S T a b
    unfold finsetConstraintSuccessCount
    simp only [constraintBitValue]
    rw [Finset.sum_boole]
  have haccepted_card :
      ∀ (S T : Finset (Fin t)) (a b : Fin t → Alphabet),
        (Finset.card (Finset.univ.filter (fun e : Fin d × Fin t =>
          G.rectangleEvent S T e ∧
            G.wins e (a (G.left e)) (b (G.right e)))) : ℝ) =
          finsetConstraintSuccessCount (matchingRectangleCarrier perms S T) ω
            (fun e => a e.2) (fun e => b (perms e.1 e.2)) := by
    intro S T a b
    have hfilter :
        Finset.univ.filter (fun e : Fin d × Fin t =>
          G.rectangleEvent S T e ∧
            G.wins e (a (G.left e)) (b (G.right e))) =
          (matchingRectangleCarrier perms S T).filter (fun e =>
            ω (e, (a e.2, b (perms e.1 e.2))) = true) := by
      ext e
      simp [G, matchingGame, rectangleEvent, EdgeGame.wins,
        matchingRectangleCarrier]
    calc
      (Finset.card (Finset.univ.filter (fun e : Fin d × Fin t =>
          G.rectangleEvent S T e ∧
            G.wins e (a (G.left e)) (b (G.right e)))) : ℝ) =
          (Finset.card ((matchingRectangleCarrier perms S T).filter (fun e =>
            ω (e, (a e.2, b (perms e.1 e.2))) = true)) : ℝ) := by
        rw [hfilter]
      _ = finsetConstraintSuccessCount (matchingRectangleCarrier perms S T) ω
            (fun e => a e.2) (fun e => b (perms e.1 e.2)) :=
        (hcount_card S T a b).symm
  have hwinprob :
      ∀ σ : Strategy (Fin t) (Fin t) Alphabet Alphabet,
        G.winProb σ =
          (Finset.card (Finset.univ.filter (fun e : Fin d × Fin t =>
            ω (e, (σ.1 e.2, σ.2 (perms e.1 e.2))) = true)) : ℝ) /
            (Fintype.card (Fin d × Fin t) : ℝ) := by
    intro σ
    unfold EdgeGame.winProb
    rw [show G.q = FDist.uniform (Fin d × Fin t) by rfl]
    rw [uniform_prob_eq_filter_card]
    have hcard :
        Finset.card (Finset.univ.filter (fun e : Fin d × Fin t =>
          G.wins e (σ.1 (G.left e)) (σ.2 (G.right e)))) =
          Finset.card (Finset.univ.filter (fun e : Fin d × Fin t =>
            ω (e, (σ.1 e.2, σ.2 (perms e.1 e.2))) = true)) := by
      congr 1
      ext e
      simp [G, matchingGame, EdgeGame.wins]
    simp only [Fintype.card_prod]
    rw [hcard]
  have hqual_of_large :
      ∀ (S T : Finset (Fin t)),
        δ * (t : ℝ) ≤ (S.card : ℝ) →
        δ * (t : ℝ) ≤ (T.card : ℝ) →
        ∀ (a b : Fin t → Alphabet),
          rectangleAssignmentQualifies δ (S, T, a, b) := by
    intro S T hS hT a b
    simpa [rectangleAssignmentQualifies] using And.intro hS hT
  have hcount_bounds :
      ∀ (S T : Finset (Fin t)) (a b : Fin t → Alphabet),
        rectangleAssignmentQualifies δ (S, T, a, b) →
        (β : ℝ) * ((matchingRectangleCarrier perms S T).card : ℝ) -
              η * ((matchingRectangleCarrier perms S T).card : ℝ) ≤
            finsetConstraintSuccessCount (matchingRectangleCarrier perms S T) ω
              (fun e => a e.2) (fun e => b (perms e.1 e.2)) ∧
        finsetConstraintSuccessCount (matchingRectangleCarrier perms S T) ω
              (fun e => a e.2) (fun e => b (perms e.1 e.2)) ≤
            (β : ℝ) * ((matchingRectangleCarrier perms S T).card : ℝ) +
              η * ((matchingRectangleCarrier perms S T).card : ℝ) := by
    intro S T a b hq
    let q₀ : rectangleAssignmentIndex t Alphabet Alphabet := (S, T, a, b)
    have hq₀ : rectangleAssignmentQualifies δ q₀ := by
      simpa [q₀] using hq
    have hnot := hgood ⟨q₀, hq₀⟩
    rw [matchingRectangleConstraintBadTwoSided] at hnot
    have hparts := not_or.mp hnot
    constructor
    · have h := le_of_not_gt hparts.1
      simpa [matchingRectangleConstraintBadLower, q₀] using h
    · have h := le_of_not_gt hparts.2
      simpa [matchingRectangleConstraintBad, q₀] using h
  let Wfull : Finset (Fin d × Fin t) :=
    matchingRectangleCarrier perms (Finset.univ : Finset (Fin t))
      (Finset.univ : Finset (Fin t))
  have hWfull : Wfull = (Finset.univ : Finset (Fin d × Fin t)) := by
    ext e
    simp [Wfull, matchingRectangleCarrier]
  have hWfullcard : (Wfull.card : ℝ) = (Fintype.card (Fin d × Fin t) : ℝ) := by
    rw [hWfull]
    simp
  have hfull_count_card :
      ∀ σ : Strategy (Fin t) (Fin t) Alphabet Alphabet,
        finsetConstraintSuccessCount Wfull ω
            (fun e => σ.1 e.2) (fun e => σ.2 (perms e.1 e.2)) =
          (Finset.card (Finset.univ.filter (fun e : Fin d × Fin t =>
            ω (e, (σ.1 e.2, σ.2 (perms e.1 e.2))) = true)) : ℝ) := by
    intro σ
    calc
      finsetConstraintSuccessCount Wfull ω
          (fun e => σ.1 e.2) (fun e => σ.2 (perms e.1 e.2)) =
          (Finset.card (Wfull.filter (fun e =>
            ω (e, (σ.1 e.2, σ.2 (perms e.1 e.2))) = true)) : ℝ) := by
        simpa [Wfull] using (hcount_card (Finset.univ : Finset (Fin t))
          (Finset.univ : Finset (Fin t)) σ.1 σ.2)
      _ = (Finset.card (Finset.univ.filter (fun e : Fin d × Fin t =>
            ω (e, (σ.1 e.2, σ.2 (perms e.1 e.2))) = true)) : ℝ) := by
        have hfilter : Wfull.filter (fun e =>
            ω (e, (σ.1 e.2, σ.2 (perms e.1 e.2))) = true) =
            Finset.univ.filter (fun e : Fin d × Fin t =>
              ω (e, (σ.1 e.2, σ.2 (perms e.1 e.2))) = true) := by
          rw [hWfull]
        rw [hfilter]
  have hfull_qual :
      ∀ (a b : Fin t → Alphabet),
        rectangleAssignmentQualifies δ
          (Finset.univ, Finset.univ, a, b) := by
    intro a b
    have hδt : δ * (t : ℝ) ≤ (t : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hδ1
        (show (0 : ℝ) ≤ (t : ℝ) by positivity)
      simpa using h
    exact hqual_of_large (Finset.univ : Finset (Fin t))
      (Finset.univ : Finset (Fin t)) (by simpa using hδt) (by simpa using hδt) a b
  have hstrategy_upper :
      ∀ σ : Strategy (Fin t) (Fin t) Alphabet Alphabet,
        G.winProb σ ≤ (β : ℝ) + η := by
    intro σ
    have hbounds := hcount_bounds (Finset.univ : Finset (Fin t))
      (Finset.univ : Finset (Fin t)) σ.1 σ.2 (hfull_qual σ.1 σ.2)
    have hupper :
        (Finset.card (Finset.univ.filter (fun e : Fin d × Fin t =>
          ω (e, (σ.1 e.2, σ.2 (perms e.1 e.2))) = true)) : ℝ) ≤
          ((β : ℝ) + η) * (Fintype.card (Fin d × Fin t) : ℝ) := by
      calc
        (Finset.card (Finset.univ.filter (fun e : Fin d × Fin t =>
            ω (e, (σ.1 e.2, σ.2 (perms e.1 e.2))) = true)) : ℝ) =
            finsetConstraintSuccessCount Wfull ω
              (fun e => σ.1 e.2) (fun e => σ.2 (perms e.1 e.2)) :=
          (hfull_count_card σ).symm
        _ ≤ (β : ℝ) * (Wfull.card : ℝ) + η * (Wfull.card : ℝ) := by
          simpa [Wfull] using hbounds.2
        _ = ((β : ℝ) + η) * (Fintype.card (Fin d × Fin t) : ℝ) := by
          rw [hWfullcard]
          ring
    rw [hwinprob σ]
    exact (div_le_iff₀ hEpos).2 hupper
  have hstrategy_lower :
      ∀ σ : Strategy (Fin t) (Fin t) Alphabet Alphabet,
        (β : ℝ) - η ≤ G.winProb σ := by
    intro σ
    have hbounds := hcount_bounds (Finset.univ : Finset (Fin t))
      (Finset.univ : Finset (Fin t)) σ.1 σ.2 (hfull_qual σ.1 σ.2)
    have hlower :
        ((β : ℝ) - η) * (Fintype.card (Fin d × Fin t) : ℝ) ≤
          (Finset.card (Finset.univ.filter (fun e : Fin d × Fin t =>
            ω (e, (σ.1 e.2, σ.2 (perms e.1 e.2))) = true)) : ℝ) := by
      calc
        ((β : ℝ) - η) * (Fintype.card (Fin d × Fin t) : ℝ) =
            (β : ℝ) * (Wfull.card : ℝ) - η * (Wfull.card : ℝ) := by
          rw [hWfullcard]
          ring
        _ ≤ finsetConstraintSuccessCount Wfull ω
              (fun e => σ.1 e.2) (fun e => σ.2 (perms e.1 e.2)) := by
          simpa [Wfull] using hbounds.1
        _ = (Finset.card (Finset.univ.filter (fun e : Fin d × Fin t =>
            ω (e, (σ.1 e.2, σ.2 (perms e.1 e.2))) = true)) : ℝ) :=
          hfull_count_card σ
    rw [hwinprob σ]
    exact (le_div_iff₀ hEpos).2 hlower
  have hvalue_upper : G.value ≤ (β : ℝ) + η :=
    G.value_le_of_forall_strategy hstrategy_upper
  have hvalue_lower : (β : ℝ) - η ≤ G.value := by
    obtain ⟨σ, hσ⟩ := G.exists_strategy_value
    calc
      (β : ℝ) - η ≤ G.winProb σ := hstrategy_lower σ
      _ = G.value := hσ
  have hfortified : G.IsFortified δ (2 * η) := by
    intro S T hlarge hmass
    have hlarge' :
        δ * (t : ℝ) ≤ (S.card : ℝ) ∧ δ * (t : ℝ) ≤ (T.card : ℝ) := by
      simpa using hlarge
    have hcond_upper :
        ∀ σ : Strategy (Fin t) (Fin t) Alphabet Alphabet,
          (G.onRectangle S T hmass).winProb σ ≤ (β : ℝ) + η := by
      intro σ
      let W : Finset (Fin d × Fin t) := matchingRectangleCarrier perms S T
      have hbounds := hcount_bounds S T σ.1 σ.2
        (hqual_of_large S T hlarge'.1 hlarge'.2 σ.1 σ.2)
      have hrectprobpos : 0 < G.q.prob (G.rectangleEvent S T) := by
        have hne : G.q.probNNReal (G.rectangleEvent S T) ≠ 0 := by
          simpa [rectangleMassNNReal] using hmass
        exact_mod_cast (pos_iff_ne_zero.mpr hne)
      have hrectcard :
          (Finset.card (Finset.univ.filter (G.rectangleEvent S T)) : ℝ) =
            (W.card : ℝ) := by
        have hfilter : Finset.univ.filter (G.rectangleEvent S T) = W := by
          ext e
          simp [W, G, matchingGame, rectangleEvent, matchingRectangleCarrier]
        rw [hfilter]
      have hrectprobpos' := hrectprobpos
      rw [show G.q = FDist.uniform (Fin d × Fin t) by rfl,
        uniform_prob_eq_filter_card] at hrectprobpos'
      rw [hrectcard] at hrectprobpos'
      have hWpos : 0 < (W.card : ℝ) := by
        by_contra hnot
        have hWle : (W.card : ℝ) ≤ 0 := le_of_not_gt hnot
        have hdivle :
            (W.card : ℝ) / (Fintype.card (Fin d × Fin t) : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hWle (le_of_lt hEpos)
        linarith
      have hrectcount :
          (G.rectangleEdgeCount S T : ℝ) = (W.card : ℝ) := by
        unfold rectangleEdgeCount
        have hfilter : Finset.univ.filter (G.rectangleEvent S T) = W := by
          ext e
          simp [W, G, matchingGame, rectangleEvent, matchingRectangleCarrier]
        rw [hfilter]
      let Acc : Finset (Fin d × Fin t) := Finset.univ.filter (fun e =>
        G.rectangleEvent S T e ∧
          G.wins e (σ.1 (G.left e)) (σ.2 (G.right e)))
      have hcondratio :
          (G.onRectangle S T hmass).winProb σ =
            finsetConstraintSuccessCount W ω
                (fun e => σ.1 e.2) (fun e => σ.2 (perms e.1 e.2)) /
              (W.card : ℝ) := by
        calc
          (G.onRectangle S T hmass).winProb σ =
              (Acc.card : ℝ) /
                (G.rectangleEdgeCount S T : ℝ) :=
            by
              simpa [Acc] using
                (onRectangle_winProb_eq_card_ratio G S T hmass σ (by rfl))
          _ = finsetConstraintSuccessCount W ω
                (fun e => σ.1 e.2) (fun e => σ.2 (perms e.1 e.2)) /
              (W.card : ℝ) := by
            have hAcc : (Acc.card : ℝ) =
                finsetConstraintSuccessCount W ω
                  (fun e => σ.1 e.2) (fun e => σ.2 (perms e.1 e.2)) := by
              simpa [Acc, W] using haccepted_card S T σ.1 σ.2
            rw [hAcc, hrectcount]
      rw [hcondratio]
      apply (div_le_iff₀ hWpos).2
      calc
        finsetConstraintSuccessCount W ω
              (fun e => σ.1 e.2) (fun e => σ.2 (perms e.1 e.2)) ≤
            (β : ℝ) * (W.card : ℝ) + η * (W.card : ℝ) := by
          simpa [W] using hbounds.2
        _ = ((β : ℝ) + η) * (W.card : ℝ) := by ring
    have hcond_value : (G.onRectangle S T hmass).value ≤ (β : ℝ) + η :=
      (G.onRectangle S T hmass).value_le_of_forall_strategy hcond_upper
    have hgap : (β : ℝ) + η ≤ G.value + 2 * η := by
      linarith
    exact hcond_value.trans hgap
  exact ⟨hvalue_upper, hvalue_lower, hfortified⟩

/-- Uniform marginal transport for a singleton coordinate under a coordinatewise strategy. -/
theorem _root_.Games.EdgeGame.repeated_singleton_winProb_coordinatewise
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (hMarg : HasUniformMarginals R)
    (huniform : G.q = FDist.uniform E) (σ : Strategy X Y A B) (s : Fin k) :
    R.H.q.prob
        (winsOn R (coordinatewiseRepeatedStrategy σ) ({s} : Finset (Fin k))) =
      G.winProb σ := by
  let P : E → Prop := fun e => G.wins e (σ.1 (G.left e)) (σ.2 (G.right e))
  have hpoint : ∀ h : E',
      winsOn R (coordinatewiseRepeatedStrategy σ) ({s} : Finset (Fin k)) h ↔
        P (R.source h s) := by
    intro h
    constructor
    · intro hh
      have hs := hh s (by simp)
      simpa [P, coordinatewiseRepeatedStrategy, R.left_eq, R.right_eq, EdgeGame.wins] using hs
    · intro hp i hi
      have his : i = s := by simpa using hi
      subst i
      simpa [P, coordinatewiseRepeatedStrategy, R.left_eq, R.right_eq, EdgeGame.wins] using hp
  calc
    R.H.q.prob
          (winsOn R (coordinatewiseRepeatedStrategy σ) ({s} : Finset (Fin k))) =
        R.H.q.prob (fun h => P (R.source h s)) := by
          apply FDist.prob_congr
          intro h
          exact hpoint h
    _ = (sourceMarginal R s).prob P := by
          symm
          exact FDist.prob_map_preimage R.H.q (fun h => R.source h s) P
    _ = (FDist.uniform E).prob P := by rw [hMarg s]
    _ = G.winProb σ := by
          simp [P, EdgeGame.winProb]
          rw [huniform]

omit [Nonempty E] in
theorem _root_.Games.EdgeGame.CoordinateEmbedding.left_injective
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (i : Fin k) (emb : CoordinateEmbedding R i) :
    Function.Injective emb.left := by
  intro x y hxy
  calc
    x = emb.left x i := (emb.left_coordinate x).symm
    _ = emb.left y i := by rw [hxy]
    _ = y := emb.left_coordinate y

omit [Nonempty E] in
theorem _root_.Games.EdgeGame.CoordinateEmbedding.right_injective
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (i : Fin k) (emb : CoordinateEmbedding R i) :
    Function.Injective emb.right := by
  intro x y hxy
  calc
    x = emb.right x i := (emb.right_coordinate x).symm
    _ = emb.right y i := by rw [hxy]
    _ = y := emb.right_coordinate y

omit [Nonempty E] in
theorem _root_.Games.EdgeGame.CoordinateEmbedding.lifted_right_count
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (i s : Fin k)
    (emb : CoordinateEmbedding R i) (y : Y) (d : ℕ)
    (hreg : ∀ y, G.rightDegree y = d) :
    ((liftedCarrier R emb).filter
        (fun h => R.H.right h s = y)).card = rightWeight R s emb y * d := by
  have hlift : Function.Injective emb.lift := emb.lift_injective R i
  let P : E → Prop := fun e => emb.right (G.right e) s = y
  have hfilter :
      (liftedCarrier R emb).filter (fun h => R.H.right h s = y) =
        (Finset.univ.filter P).image emb.lift := by
    ext h
    constructor
    · intro hh
      have hh' := Finset.mem_filter.mp hh
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hh'.1
      apply Finset.mem_image.mpr
      refine ⟨e, ?_, rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have hcoord : emb.right (G.right e) s = y := by
        calc
          emb.right (G.right e) s = R.H.right (emb.lift e) s := by
            rw [emb.lift_right]
          _ = y := hh'.2
      exact hcoord
    · intro hh
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hh
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩, ?_⟩
      rw [emb.lift_right]
      exact (Finset.mem_filter.mp he).2
  rw [hfilter]
  rw [Finset.card_image_iff.mpr]
  · let Dom := Σ v : {v : Y // emb.right v s = y}, {e : E // G.right e = v.1}
    let Cod := {e : E // emb.right (G.right e) s = y}
    let ecard : Dom ≃ Cod :=
      { toFun := fun z => ⟨z.2.1, by simpa [z.2.2] using z.1.2⟩
        invFun := fun z => ⟨⟨G.right z.1, z.2⟩, ⟨z.1, rfl⟩⟩
        left_inv := by
          intro z
          cases z with
          | mk v e =>
              cases v with
              | mk v hv =>
                  cases e with
                  | mk e he =>
                      cases he
                      rfl
        right_inv := by
          intro z
          cases z with
          | mk e he =>
              apply Subtype.ext
              rfl }
    have hcard_cod : Fintype.card Cod = (Finset.univ.filter P).card := by
      simpa [Cod, P] using
        (Fintype.card_of_subtype (s := Finset.univ.filter P)
          (p := fun e : E => emb.right (G.right e) s = y)
          (fun e => by simp [P]))
    have hcard_dom : Fintype.card Dom = rightWeight R s emb y * d := by
      simp only [Dom, Fintype.card_sigma]
      calc
        (∑ v : {v : Y // emb.right v s = y},
            Fintype.card {e : E // G.right e = v.1}) =
            ∑ v : {v : Y // emb.right v s = y}, G.rightDegree v.1 := by
          apply Finset.sum_congr rfl
          intro v hv
          have hcard : Fintype.card {e : E // G.right e = v.1} =
              G.rightDegree v.1 := by
            unfold rightDegree
            apply Fintype.card_of_subtype
            intro e
            simp
          exact hcard
        _ = ∑ v : {v : Y // emb.right v s = y}, d := by
          apply Finset.sum_congr rfl
          intro v hv
          exact hreg v.1
        _ = rightWeight R s emb y * d := by
          have hweight :
              Fintype.card {v : Y // emb.right v s = y} = rightWeight R s emb y := by
            simpa [rightWeight] using
              (Fintype.card_of_subtype (s := Finset.univ.filter
                (fun v : Y => emb.right v s = y)) (fun v => by simp))
          rw [← hweight]
          simp
    calc
      (Finset.univ.filter P).card = Fintype.card Cod := hcard_cod.symm
      _ = Fintype.card Dom := (Fintype.card_congr ecard).symm
      _ = rightWeight R s emb y * d := hcard_dom
  · intro a ha b hb hab
    exact hlift hab

/-- The projected-coordinate count of Appendix A on the right endpoint. -/
theorem _root_.Games.EdgeGame.repeated_right_coordinate_count_ratio
    {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (hMarg : HasUniformMarginals R)
    (s : Fin k) (y : Y) :
    ((Finset.univ.filter (fun h => R.H.right h s = y)).card : ℝ) /
        (Fintype.card E' : ℝ) =
      (G.rightDegree y : ℝ) / (Fintype.card E : ℝ) := by
  have hprob :
      R.H.q.prob (fun h => R.H.right h s = y) =
        (FDist.uniform E).prob (fun e => G.right e = y) := by
    calc
      R.H.q.prob (fun h => R.H.right h s = y) =
          R.H.q.prob (fun h => G.right (R.source h s) = y) := by
            apply FDist.prob_congr
            intro h
            rw [R.right_eq]
      _ = (sourceMarginal R s).prob (fun e => G.right e = y) := by
            symm
            exact FDist.prob_map_preimage R.H.q (fun h => R.source h s)
              (fun e => G.right e = y)
      _ = (FDist.uniform E).prob (fun e => G.right e = y) := by
            rw [hMarg s]
  have hright :
      R.H.q.prob (fun h => R.H.right h s = y) =
        ((Finset.univ.filter (fun h => R.H.right h s = y)).card : ℝ) /
          (Fintype.card E' : ℝ) := by
    rw [R.uniform]
    exact uniform_prob_eq_filter_card E'
      (fun h => R.H.right h s = y)
  have hbase :
      (FDist.uniform E).prob (fun e => G.right e = y) =
        (G.rightDegree y : ℝ) / (Fintype.card E : ℝ) := by
    rw [uniform_prob_eq_filter_card E]
    rfl
  rw [hright] at hprob
  rw [hbase] at hprob
  exact hprob

theorem _root_.Games.EdgeGame.repeated_right_coordinate_count_ratio_of_regular
    {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (hMarg : HasUniformMarginals R)
    (s : Fin k) (y : Y) (d : ℕ) (hreg : G.IsBiregular d) :
    ((Finset.univ.filter (fun h => R.H.right h s = y)).card : ℝ) /
        (Fintype.card E' : ℝ) =
      (d : ℝ) / (Fintype.card E : ℝ) := by
  rw [repeated_right_coordinate_count_ratio R hMarg s y, hreg.2 y]

/-- The projected-coordinate count of Appendix A: uniform marginals preserve the base left-degree
mass. -/
theorem _root_.Games.EdgeGame.repeated_left_coordinate_count_ratio
    {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (hMarg : HasUniformMarginals R)
    (s : Fin k) (x : X) :
    ((Finset.univ.filter (fun h => R.H.left h s = x)).card : ℝ) /
        (Fintype.card E' : ℝ) =
      (G.leftDegree x : ℝ) / (Fintype.card E : ℝ) := by
  have hprob :
      R.H.q.prob (fun h => R.H.left h s = x) =
        (FDist.uniform E).prob (fun e => G.left e = x) := by
    calc
      R.H.q.prob (fun h => R.H.left h s = x) =
          R.H.q.prob (fun h => G.left (R.source h s) = x) := by
            apply FDist.prob_congr
            intro h
            rw [R.left_eq]
      _ = (sourceMarginal R s).prob (fun e => G.left e = x) := by
            symm
            exact FDist.prob_map_preimage R.H.q (fun h => R.source h s)
              (fun e => G.left e = x)
      _ = (FDist.uniform E).prob (fun e => G.left e = x) := by
            rw [hMarg s]
  have hleft :
      R.H.q.prob (fun h => R.H.left h s = x) =
        ((Finset.univ.filter (fun h => R.H.left h s = x)).card : ℝ) /
          (Fintype.card E' : ℝ) := by
    rw [R.uniform]
    exact uniform_prob_eq_filter_card E'
      (fun h => R.H.left h s = x)
  have hbase :
      (FDist.uniform E).prob (fun e => G.left e = x) =
        (G.leftDegree x : ℝ) / (Fintype.card E : ℝ) := by
    rw [uniform_prob_eq_filter_card E]
    rfl
  rw [hleft] at hprob
  rw [hbase] at hprob
  exact hprob

theorem _root_.Games.EdgeGame.repeated_left_coordinate_count_ratio_of_regular
    {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (hMarg : HasUniformMarginals R)
    (s : Fin k) (x : X) (d : ℕ) (hreg : G.IsBiregular d) :
    ((Finset.univ.filter (fun h => R.H.left h s = x)).card : ℝ) /
        (Fintype.card E' : ℝ) =
      (d : ℝ) / (Fintype.card E : ℝ) := by
  rw [repeated_left_coordinate_count_ratio R hMarg s x, hreg.1 x]

/-! ### The finite charge used in Lemma A.3 (few bad edges) -/

omit [Fintype X] [Fintype E] in
theorem _root_.Games.EdgeGame.bad_edge_count_of_fiber_charge
    {E' : Type*} (q : E' → X) (Hat W : Finset E') (Bad : Finset X)
    (z d N : ℝ)
    (hWsub : W ⊆ Hat)
    (hcharge : ∀ x ∈ Bad,
      z * d ≤
        (((Hat \ W).filter (fun h => q h = x)).card : ℝ))
    (hupper : ∀ x ∈ Bad,
      ((W.filter (fun h => q h = x)).card : ℝ) ≤ z * d)
    (hclose : ((Hat \ W).card : ℝ) ≤ N) :
    ((W.filter (fun h => q h ∈ Bad)).card : ℝ) ≤ N := by
  let fiber : Finset E' → X → Finset E' :=
    fun S x => S.filter (fun h => q h = x)
  have hpair (S : Finset E') :
      (↑Bad : Set X).PairwiseDisjoint (fun x => fiber S x) := by
    rw [Finset.pairwiseDisjoint_iff]
    intro x hx y hy hinter
    rcases Set.nonempty_def.mp hinter with ⟨h, hh⟩
    have hhfin : h ∈ fiber S x ∩ fiber S y := by
      simpa using hh
    have hh' : h ∈ fiber S x ∧ h ∈ fiber S y :=
      Finset.mem_inter.mp hhfin
    have hx_h := hh'.1
    have hy_h := hh'.2
    have hxy : x = y := by
      exact (Finset.mem_filter.mp hx_h).2.symm.trans (Finset.mem_filter.mp hy_h).2
    exact hxy
  have hunion (S : Finset E') :
      Bad.biUnion (fun x => fiber S x) = S.filter (fun h => q h ∈ Bad) := by
    ext h
    rw [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨x, hx, hS⟩
      exact ⟨(Finset.mem_filter.mp hS).1,
        by simpa [(Finset.mem_filter.mp hS).2] using hx⟩
    · intro hh
      exact ⟨q h, hh.2, Finset.mem_filter.mpr ⟨hh.1, rfl⟩⟩
  have hbad_card (S : Finset E') :
      (S.filter (fun h => q h ∈ Bad)).card =
        ∑ x ∈ Bad, (fiber S x).card := by
    rw [← hunion S, Finset.card_biUnion (hpair S)]
  have hdiff_fiber (x : X) :
      fiber (Hat \ W) x = fiber Hat x \ fiber W x := by
    ext h
    simp only [fiber, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hfiber_sub (x : X) : fiber W x ⊆ fiber Hat x := by
    intro h hh
    exact Finset.mem_filter.mpr ⟨hWsub (Finset.mem_filter.mp hh).1,
      (Finset.mem_filter.mp hh).2⟩
  have hsplit (x : X) :
      (fiber (Hat \ W) x).card + (fiber W x).card = (fiber Hat x).card := by
    rw [hdiff_fiber, Finset.card_sdiff_add_card]
    rw [Finset.union_eq_left.mpr (hfiber_sub x)]
  have hcharge_sum :
      (Bad.card : ℝ) * (z * d) ≤
        ∑ x ∈ Bad, ((fiber (Hat \ W) x).card : ℝ) := by
    calc
      (Bad.card : ℝ) * (z * d) = ∑ x ∈ Bad, z * d := by simp
      _ ≤ ∑ x ∈ Bad, ((fiber (Hat \ W) x).card : ℝ) := by
        apply Finset.sum_le_sum
        intro x hx
        exact hcharge x hx
  have hupper_sum :
      ∑ x ∈ Bad, ((fiber W x).card : ℝ) ≤ (Bad.card : ℝ) * (z * d) := by
    calc
      ∑ x ∈ Bad, ((fiber W x).card : ℝ) ≤ ∑ x ∈ Bad, z * d := by
        apply Finset.sum_le_sum
        intro x hx
        exact hupper x hx
      _ = (Bad.card : ℝ) * (z * d) := by simp
  have hbadW :
      ((W.filter (fun h => q h ∈ Bad)).card : ℝ) =
        ∑ x ∈ Bad, ((fiber W x).card : ℝ) := by
    rw [hbad_card W]
    simp only [Nat.cast_sum]
  have hbadDiff :
      ∑ x ∈ Bad, ((fiber (Hat \ W) x).card : ℝ) ≤
        ((Hat \ W).card : ℝ) := by
    calc
      ∑ x ∈ Bad, ((fiber (Hat \ W) x).card : ℝ) =
          ((∑ x ∈ Bad, (fiber (Hat \ W) x).card : ℕ) : ℝ) := by
            simp only [Nat.cast_sum]
      _ = ((Hat \ W).filter (fun h => q h ∈ Bad)).card := by
            rw [hbad_card]
      _ ≤ ((Hat \ W).card : ℝ) := by
            exact_mod_cast Finset.card_filter_le (Hat \ W)
              (fun h => q h ∈ Bad)
  calc
    ((W.filter (fun h => q h ∈ Bad)).card : ℝ) =
        ∑ x ∈ Bad, ((fiber W x).card : ℝ) := hbadW
    _ ≤ (Bad.card : ℝ) * (z * d) := hupper_sum
    _ ≤ ∑ x ∈ Bad, ((fiber (Hat \ W) x).card : ℝ) := hcharge_sum
    _ ≤ ((Hat \ W).card : ℝ) := hbadDiff
    _ ≤ N := hclose

omit [Fintype X] [Fintype E] [Nonempty E] in
theorem _root_.Games.EdgeGame.bad_edge_count_of_fiber_charge_with_removed
    {E' : Type*} (q : E' → X) (qRemoved : E → X)
    (Hat W : Finset E') (Removed : Finset E) (Bad : Finset X)
    (z d N M : ℝ)
    (hWsub : W ⊆ Hat)
    (hcharge : ∀ x ∈ Bad,
      z * d ≤
        (((Hat \ W).filter (fun h => q h = x)).card : ℝ) +
          ((Removed.filter (fun e => qRemoved e = x)).card : ℝ))
    (hupper : ∀ x ∈ Bad,
      ((W.filter (fun h => q h = x)).card : ℝ) ≤ z * d)
    (hclose : ((Hat \ W).card : ℝ) ≤ N)
    (hRemoved : (Removed.card : ℝ) ≤ M) :
    ((W.filter (fun h => q h ∈ Bad)).card : ℝ) ≤ N + M := by
  let fiber : Finset E' → X → Finset E' :=
    fun S x => S.filter (fun h => q h = x)
  have hpair (S : Finset E') :
      (↑Bad : Set X).PairwiseDisjoint (fun x => fiber S x) := by
    rw [Finset.pairwiseDisjoint_iff]
    intro x hx y hy hinter
    rcases Set.nonempty_def.mp hinter with ⟨h, hh⟩
    have hhfin : h ∈ fiber S x ∩ fiber S y := by
      simpa using hh
    have hh' : h ∈ fiber S x ∧ h ∈ fiber S y :=
      Finset.mem_inter.mp hhfin
    have hxy : x = y := by
      exact (Finset.mem_filter.mp hh'.1).2.symm.trans
        (Finset.mem_filter.mp hh'.2).2
    exact hxy
  have hunion (S : Finset E') :
      Bad.biUnion (fun x => fiber S x) = S.filter (fun h => q h ∈ Bad) := by
    ext h
    rw [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨x, hx, hS⟩
      exact ⟨(Finset.mem_filter.mp hS).1,
        by simpa [(Finset.mem_filter.mp hS).2] using hx⟩
    · intro hh
      exact ⟨q h, hh.2, Finset.mem_filter.mpr ⟨hh.1, rfl⟩⟩
  have hbad_card (S : Finset E') :
      (S.filter (fun h => q h ∈ Bad)).card =
        ∑ x ∈ Bad, (fiber S x).card := by
    rw [← hunion S, Finset.card_biUnion (hpair S)]
  have hdiff_fiber (x : X) :
      fiber (Hat \ W) x = fiber Hat x \ fiber W x := by
    ext h
    simp only [fiber, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hfiber_sub (x : X) : fiber W x ⊆ fiber Hat x := by
    intro h hh
    exact Finset.mem_filter.mpr ⟨hWsub (Finset.mem_filter.mp hh).1,
      (Finset.mem_filter.mp hh).2⟩
  have hsplit (x : X) :
      (fiber (Hat \ W) x).card + (fiber W x).card = (fiber Hat x).card := by
    rw [hdiff_fiber, Finset.card_sdiff_add_card]
    rw [Finset.union_eq_left.mpr (hfiber_sub x)]
  have hcharge_sum :
      (Bad.card : ℝ) * (z * d) ≤
        (∑ x ∈ Bad, ((fiber (Hat \ W) x).card : ℝ)) +
          ∑ x ∈ Bad, ((Removed.filter (fun e => qRemoved e = x)).card : ℝ) := by
    calc
      (Bad.card : ℝ) * (z * d) = ∑ x ∈ Bad, z * d := by simp
      _ ≤ ∑ x ∈ Bad,
          (((fiber (Hat \ W) x).card : ℝ) +
            ((Removed.filter (fun e => qRemoved e = x)).card : ℝ)) := by
        apply Finset.sum_le_sum
        intro x hx
        exact hcharge x hx
      _ = (∑ x ∈ Bad, ((fiber (Hat \ W) x).card : ℝ)) +
          ∑ x ∈ Bad, ((Removed.filter (fun e => qRemoved e = x)).card : ℝ) := by
        rw [Finset.sum_add_distrib]
  have hupper_sum :
      ∑ x ∈ Bad, ((fiber W x).card : ℝ) ≤ (Bad.card : ℝ) * (z * d) := by
    calc
      ∑ x ∈ Bad, ((fiber W x).card : ℝ) ≤ ∑ x ∈ Bad, z * d := by
        apply Finset.sum_le_sum
        intro x hx
        exact hupper x hx
      _ = (Bad.card : ℝ) * (z * d) := by simp
  have hbadW :
      ((W.filter (fun h => q h ∈ Bad)).card : ℝ) =
        ∑ x ∈ Bad, ((fiber W x).card : ℝ) := by
    rw [hbad_card W]
    simp only [Nat.cast_sum]
  have hbadDiff :
      ∑ x ∈ Bad, ((fiber (Hat \ W) x).card : ℝ) ≤
        ((Hat \ W).card : ℝ) := by
    calc
      ∑ x ∈ Bad, ((fiber (Hat \ W) x).card : ℝ) =
          ((∑ x ∈ Bad, (fiber (Hat \ W) x).card : ℕ) : ℝ) := by
            simp only [Nat.cast_sum]
      _ = ((Hat \ W).filter (fun h => q h ∈ Bad)).card := by
            rw [hbad_card]
      _ ≤ ((Hat \ W).card : ℝ) := by
            exact_mod_cast Finset.card_filter_le (Hat \ W)
              (fun h => q h ∈ Bad)
  have hremoved_sum :
      ∑ x ∈ Bad, ((Removed.filter (fun e => qRemoved e = x)).card : ℝ) ≤
        (Removed.card : ℝ) := by
    let rfiber : X → Finset E :=
      fun x => Removed.filter (fun e => qRemoved e = x)
    have rpair :
        (↑Bad : Set X).PairwiseDisjoint rfiber := by
      rw [Finset.pairwiseDisjoint_iff]
      intro x hx y hy hinter
      rcases Set.nonempty_def.mp hinter with ⟨e, he⟩
      have he' : e ∈ rfiber x ∧ e ∈ rfiber y := by
        simpa using he
      exact (Finset.mem_filter.mp he'.1).2.symm.trans
        (Finset.mem_filter.mp he'.2).2
    have runion :
        Bad.biUnion rfiber = Removed.filter (fun e => qRemoved e ∈ Bad) := by
      ext e
      rw [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨x, hx, he⟩
        exact ⟨(Finset.mem_filter.mp he).1,
          by simpa [(Finset.mem_filter.mp he).2] using hx⟩
      · intro he
        exact ⟨qRemoved e, he.2, Finset.mem_filter.mpr ⟨he.1, rfl⟩⟩
    calc
      ∑ x ∈ Bad, ((Removed.filter (fun e => qRemoved e = x)).card : ℝ) =
          ((Bad.biUnion rfiber).card : ℝ) := by
            rw [Finset.card_biUnion rpair]
            simp only [Nat.cast_sum, rfiber]
      _ = (Removed.filter (fun e => qRemoved e ∈ Bad)).card := by rw [runion]
      _ ≤ (Removed.card : ℝ) := by
        exact_mod_cast Finset.card_filter_le Removed (fun e => qRemoved e ∈ Bad)
  calc
    ((W.filter (fun h => q h ∈ Bad)).card : ℝ) =
        ∑ x ∈ Bad, ((fiber W x).card : ℝ) := hbadW
    _ ≤ (Bad.card : ℝ) * (z * d) := hupper_sum
    _ ≤ (∑ x ∈ Bad, ((fiber (Hat \ W) x).card : ℝ)) +
        ∑ x ∈ Bad, ((Removed.filter (fun e => qRemoved e = x)).card : ℝ) := hcharge_sum
    _ ≤ ((Hat \ W).card : ℝ) + (Removed.card : ℝ) :=
      add_le_add hbadDiff hremoved_sum
    _ ≤ N + M := add_le_add hclose hRemoved
/-- The base questions whose repeated representatives exceed the threshold `2z` of Lemma A.3. -/
def _root_.Games.EdgeGame.leftBad
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (s : Fin k)
    {i : Fin k} (emb : CoordinateEmbedding R i) (z : ℝ) : Finset X :=
  Finset.univ.filter (fun x => 2 * z < (leftWeight R s emb x : ℝ))

/-- The left-side half of the bad-edge charge of Lemma A.3, for a simple base carrier. -/
theorem _root_.Games.EdgeGame.left_bad_edge_count
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (s : Fin k)
    {i : Fin k} (emb : CoordinateEmbedding R i) (d : ℕ) (z ε : ℝ)
    (hreg : G.IsBiregular d)
    (hMarg : HasUniformMarginals R)
    (hz : (Fintype.card E' : ℝ) / (Fintype.card E : ℝ) = z)
    (W : Finset E')
    (hWsub : W ⊆ liftedCarrier R emb)
    (hclose : ((liftedCarrier R emb \ W).card : ℝ) ≤
      ε * (Fintype.card E : ℝ)) :
    ((W.filter (fun h => R.H.left h s ∈ leftBad R s emb z)).card : ℝ) ≤
      ε * (Fintype.card E : ℝ) := by
  let q : E' → X := fun h => R.H.left h s
  let Bad : Finset X := leftBad R s emb z
  have hEpos : 0 < (Fintype.card E : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hE'pos : 0 < (Fintype.card E' : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hzpos : 0 < z := by
    rw [← hz]
    positivity
  have hfull_eq (x : X) :
      ((Finset.univ.filter (fun h => R.H.left h s = x)).card : ℝ) = z * d := by
    have hratio :=
      repeated_left_coordinate_count_ratio_of_regular R hMarg s x d hreg
    calc
      ((Finset.univ.filter (fun h => R.H.left h s = x)).card : ℝ) =
          (((Finset.univ.filter (fun h => R.H.left h s = x)).card : ℝ) /
            (Fintype.card E' : ℝ)) * (Fintype.card E' : ℝ) := by
              field_simp
      _ = ((d : ℝ) / (Fintype.card E : ℝ)) * (Fintype.card E' : ℝ) := by
              rw [hratio]
      _ = ((Fintype.card E' : ℝ) / (Fintype.card E : ℝ)) * d := by ring
      _ = z * d := by rw [hz]
  have hcharge : ∀ x ∈ Bad,
      z * d ≤
        (((liftedCarrier R emb \ W).filter (fun h => q h = x)).card : ℝ) := by
    intro x hx
    have hbad : 2 * z < (leftWeight R s emb x : ℝ) :=
      (Finset.mem_filter.mp hx).2
    have hhat := emb.lifted_left_count R i s x d hreg.1
    have hsplit :
        ((liftedCarrier R emb \ W).filter (fun h => q h = x)).card +
            (W.filter (fun h => q h = x)).card =
          ((liftedCarrier R emb).filter (fun h => q h = x)).card := by
      have hdiff :
          (liftedCarrier R emb \ W).filter (fun h => q h = x) =
            (liftedCarrier R emb).filter (fun h => q h = x) \
              (W.filter (fun h => q h = x)) := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        tauto
      have hsub : W.filter (fun h => q h = x) ⊆
          (liftedCarrier R emb).filter (fun h => q h = x) := by
        intro h hh
        exact Finset.mem_filter.mpr ⟨hWsub (Finset.mem_filter.mp hh).1,
          (Finset.mem_filter.mp hh).2⟩
      rw [hdiff, Finset.card_sdiff_add_card]
      rw [Finset.union_eq_left.mpr hsub]
    have hupper :
        ((W.filter (fun h => q h = x)).card : ℝ) ≤ z * d := by
      have hsub' : W.filter (fun h => q h = x) ⊆
          Finset.univ.filter (fun h => R.H.left h s = x) := by
        intro h hh
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hh).2⟩
      have hcard := Finset.card_le_card hsub'
      calc
        ((W.filter (fun h => q h = x)).card : ℝ) ≤
            ((Finset.univ.filter (fun h => R.H.left h s = x)).card : ℝ) := by
              exact_mod_cast hcard
        _ = z * d := hfull_eq x
    have hweight : 2 * z * d ≤ (leftWeight R s emb x : ℝ) * d := by
      have := mul_le_mul_of_nonneg_right (le_of_lt hbad)
        (show 0 ≤ (d : ℝ) by positivity)
      nlinarith
    have hhat' :
        ((liftedCarrier R emb).filter (fun h => q h = x)).card =
          leftWeight R s emb x * d := hhat
    have hhat'' :
        ((liftedCarrier R emb).filter (fun h => q h = x)).card =
          (leftWeight R s emb x : ℝ) * d := by
      rw [hhat']
      norm_num
    have hsplit' :
        (((liftedCarrier R emb \ W).filter (fun h => q h = x)).card : ℝ) +
            ((W.filter (fun h => q h = x)).card : ℝ) =
          ((liftedCarrier R emb).filter (fun h => q h = x)).card := by
      exact_mod_cast hsplit
    rw [hhat''] at hsplit'
    linarith
  have hupperBad : ∀ x ∈ Bad,
      ((W.filter (fun h => q h = x)).card : ℝ) ≤ z * d := by
    intro x hx
    have hsub' : W.filter (fun h => q h = x) ⊆
        Finset.univ.filter (fun h => R.H.left h s = x) := by
      intro h hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hh).2⟩
    have hcard := Finset.card_le_card hsub'
    calc
      ((W.filter (fun h => q h = x)).card : ℝ) ≤
          ((Finset.univ.filter (fun h => R.H.left h s = x)).card : ℝ) := by
            exact_mod_cast hcard
      _ = z * d := hfull_eq x
  exact bad_edge_count_of_fiber_charge q (liftedCarrier R emb) W Bad z d
    (ε * (Fintype.card E : ℝ)) hWsub hcharge hupperBad hclose

/-- The base questions whose repeated representatives exceed the threshold `2z` of Lemma A.3 on the
right endpoint. -/
def _root_.Games.EdgeGame.rightBad
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (s : Fin k)
    {i : Fin k} (emb : CoordinateEmbedding R i) (z : ℝ) : Finset Y :=
  Finset.univ.filter (fun y => 2 * z < (rightWeight R s emb y : ℝ))

/-- The right-side half of the bad-edge charge of Lemma A.3, for a simple base carrier. -/
theorem _root_.Games.EdgeGame.right_bad_edge_count
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (s : Fin k)
    {i : Fin k} (emb : CoordinateEmbedding R i) (d : ℕ) (z ε : ℝ)
    (hreg : G.IsBiregular d)
    (hMarg : HasUniformMarginals R)
    (hz : (Fintype.card E' : ℝ) / (Fintype.card E : ℝ) = z)
    (W : Finset E')
    (hWsub : W ⊆ liftedCarrier R emb)
    (hclose : ((liftedCarrier R emb \ W).card : ℝ) ≤
      ε * (Fintype.card E : ℝ)) :
    ((W.filter (fun h => R.H.right h s ∈ rightBad R s emb z)).card : ℝ) ≤
      ε * (Fintype.card E : ℝ) := by
  let q : E' → Y := fun h => R.H.right h s
  let Bad : Finset Y := rightBad R s emb z
  have hEpos : 0 < (Fintype.card E : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hE'pos : 0 < (Fintype.card E' : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hzpos : 0 < z := by
    rw [← hz]
    positivity
  have hfull_eq (y : Y) :
      ((Finset.univ.filter (fun h => R.H.right h s = y)).card : ℝ) = z * d := by
    have hratio :=
      repeated_right_coordinate_count_ratio_of_regular R hMarg s y d hreg
    calc
      ((Finset.univ.filter (fun h => R.H.right h s = y)).card : ℝ) =
          (((Finset.univ.filter (fun h => R.H.right h s = y)).card : ℝ) /
            (Fintype.card E' : ℝ)) * (Fintype.card E' : ℝ) := by
              field_simp
      _ = ((d : ℝ) / (Fintype.card E : ℝ)) * (Fintype.card E' : ℝ) := by
              rw [hratio]
      _ = ((Fintype.card E' : ℝ) / (Fintype.card E : ℝ)) * d := by ring
      _ = z * d := by rw [hz]
  have hcharge : ∀ y ∈ Bad,
      z * d ≤
        (((liftedCarrier R emb \ W).filter (fun h => q h = y)).card : ℝ) := by
    intro y hy
    have hbad : 2 * z < (rightWeight R s emb y : ℝ) :=
      (Finset.mem_filter.mp hy).2
    have hhat := emb.lifted_right_count R i s y d hreg.2
    have hsplit :
        ((liftedCarrier R emb \ W).filter (fun h => q h = y)).card +
            (W.filter (fun h => q h = y)).card =
          ((liftedCarrier R emb).filter (fun h => q h = y)).card := by
      have hdiff :
          (liftedCarrier R emb \ W).filter (fun h => q h = y) =
            (liftedCarrier R emb).filter (fun h => q h = y) \
              (W.filter (fun h => q h = y)) := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        tauto
      have hsub : W.filter (fun h => q h = y) ⊆
          (liftedCarrier R emb).filter (fun h => q h = y) := by
        intro h hh
        exact Finset.mem_filter.mpr ⟨hWsub (Finset.mem_filter.mp hh).1,
          (Finset.mem_filter.mp hh).2⟩
      rw [hdiff, Finset.card_sdiff_add_card]
      rw [Finset.union_eq_left.mpr hsub]
    have hupper :
        ((W.filter (fun h => q h = y)).card : ℝ) ≤ z * d := by
      have hsub' : W.filter (fun h => q h = y) ⊆
          Finset.univ.filter (fun h => R.H.right h s = y) := by
        intro h hh
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hh).2⟩
      have hcard := Finset.card_le_card hsub'
      calc
        ((W.filter (fun h => q h = y)).card : ℝ) ≤
            ((Finset.univ.filter (fun h => R.H.right h s = y)).card : ℝ) := by
              exact_mod_cast hcard
        _ = z * d := hfull_eq y
    have hweight : 2 * z * d ≤ (rightWeight R s emb y : ℝ) * d := by
      have := mul_le_mul_of_nonneg_right (le_of_lt hbad)
        (show 0 ≤ (d : ℝ) by positivity)
      nlinarith
    have hhat' :
        ((liftedCarrier R emb).filter (fun h => q h = y)).card =
          rightWeight R s emb y * d := hhat
    have hhat'' :
        ((liftedCarrier R emb).filter (fun h => q h = y)).card =
          (rightWeight R s emb y : ℝ) * d := by
      rw [hhat']
      norm_num
    have hsplit' :
        (((liftedCarrier R emb \ W).filter (fun h => q h = y)).card : ℝ) +
            ((W.filter (fun h => q h = y)).card : ℝ) =
          ((liftedCarrier R emb).filter (fun h => q h = y)).card := by
      exact_mod_cast hsplit
    rw [hhat''] at hsplit'
    linarith
  have hupperBad : ∀ y ∈ Bad,
      ((W.filter (fun h => q h = y)).card : ℝ) ≤ z * d := by
    intro y hy
    have hsub' : W.filter (fun h => q h = y) ⊆
        Finset.univ.filter (fun h => R.H.right h s = y) := by
      intro h hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hh).2⟩
    have hcard := Finset.card_le_card hsub'
    calc
      ((W.filter (fun h => q h = y)).card : ℝ) ≤
          ((Finset.univ.filter (fun h => R.H.right h s = y)).card : ℝ) := by
            exact_mod_cast hcard
      _ = z * d := hfull_eq y
  exact bad_edge_count_of_fiber_charge q (liftedCarrier R emb) W Bad z d
    (ε * (Fintype.card E : ℝ)) hWsub hcharge hupperBad hclose

/-- Lemma A.3 of the paper (few bad edges) for a simple base carrier. -/
theorem _root_.Games.EdgeGame.simple_few_bad_edges
    {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (s i : Fin k)
    (emb : CoordinateEmbedding R i)
    (ψ : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B))
    (d : ℕ) (z ε : ℝ)
    (hreg : G.IsBiregular d)
    (huniform : G.q = FDist.uniform E)
    (hMarg : HasUniformMarginals R)
    (hz : (Fintype.card E' : ℝ) / (Fintype.card E : ℝ) = z)
    (hbad : G.q.prob
      (fun e => ¬ winsOn R ψ ({s} : Finset (Fin k)) (emb.lift e)) ≤ ε) :
    ∃ W : Finset E',
      W ⊆ liftedCarrier R emb ∧
      ((liftedCarrier R emb \ W).card : ℝ) ≤ ε * (Fintype.card E : ℝ) ∧
      ((W.filter (fun h => R.H.left h s ∈ leftBad R s emb z)).card : ℝ) ≤
        ε * (Fintype.card E : ℝ) ∧
      ((W.filter (fun h => R.H.right h s ∈ rightBad R s emb z)).card : ℝ) ≤
        ε * (Fintype.card E : ℝ) := by
  let Hat : Finset E' := liftedCarrier R emb
  let W : Finset E' := Hat.filter
    (fun h => winsOn R ψ ({s} : Finset (Fin k)) h)
  have hlift : Function.Injective emb.lift := emb.lift_injective R i
  have hWsub : W ⊆ Hat := by
    intro h hh
    exact (Finset.mem_filter.mp hh).1
  have hdiff :
      Hat \ W =
        (Finset.univ.filter
          (fun e => ¬ winsOn R ψ ({s} : Finset (Fin k)) (emb.lift e))).image emb.lift := by
    ext h
    constructor
    · intro hh
      have hh' := Finset.mem_sdiff.mp hh
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hh'.1
      apply Finset.mem_image.mpr
      refine ⟨e, ?_, rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hwin
      exact hh'.2 (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨e, Finset.mem_univ _, rfl⟩, by simpa using hwin⟩)
    · intro hh
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hh
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩, ?_⟩
      intro hwin
      exact (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hwin).2
  have hbad_card :
      ((Finset.univ.filter
        (fun e => ¬ winsOn R ψ ({s} : Finset (Fin k)) (emb.lift e))).card : ℝ) ≤
        ε * (Fintype.card E : ℝ) := by
    have hprob := hbad
    rw [huniform, uniform_prob_eq_filter_card E] at hprob
    have hEpos : 0 < (Fintype.card E : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
    exact (div_le_iff₀ hEpos).mp hprob
  have hclose : ((Hat \ W).card : ℝ) ≤ ε * (Fintype.card E : ℝ) := by
    rw [hdiff]
    rw [Finset.card_image_iff.mpr]
    · simpa [Hat] using hbad_card
    · intro a ha b hb hab
      exact hlift hab
  have hleft := left_bad_edge_count R s emb d z ε hreg hMarg hz W hWsub hclose
  have hright := right_bad_edge_count R s emb d z ε hreg hMarg hz W hWsub hclose
  exact ⟨W, hWsub, hclose, hleft, hright⟩

/-- The full-carrier form of the bad-edge deletion of Lemma A.3.  Unlike the representative version,
this theorem counts every explicit repeated incidence in `W`; its only loss is the supplied
carrier deficit. -/
theorem _root_.Games.EdgeGame.full_few_bad_edges
    {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (s : Fin k)
    {i : Fin k} (emb : CoordinateEmbedding R i) (d : ℕ) (z η : ℝ)
    (hreg : G.IsBiregular d) (hMarg : HasUniformMarginals R)
    (hz : (Fintype.card E' : ℝ) / (Fintype.card E : ℝ) = z)
    (W : Finset E')
    (hWsub : W ⊆ liftedCarrier R emb)
    (hclose : ((liftedCarrier R emb \ W).card : ℝ) ≤
      η * (Fintype.card E : ℝ)) :
    ((W.filter (fun h =>
      R.H.left h s ∈ leftBad R s emb z ∨
        R.H.right h s ∈ rightBad R s emb z)).card : ℝ) ≤
      2 * η * (Fintype.card E : ℝ) := by
  let LeftBadEdges : Finset E' :=
    W.filter (fun h => R.H.left h s ∈ leftBad R s emb z)
  let RightBadEdges : Finset E' :=
    W.filter (fun h => R.H.right h s ∈ rightBad R s emb z)
  have hleft := left_bad_edge_count R s emb d z η hreg hMarg hz W hWsub hclose
  have hright := right_bad_edge_count R s emb d z η hreg hMarg hz W hWsub hclose
  have hleft' : (LeftBadEdges.card : ℝ) ≤ η * (Fintype.card E : ℝ) := by
    simpa [LeftBadEdges] using hleft
  have hright' : (RightBadEdges.card : ℝ) ≤ η * (Fintype.card E : ℝ) := by
    simpa [RightBadEdges] using hright
  have hunion :
      W.filter (fun h =>
        R.H.left h s ∈ leftBad R s emb z ∨
          R.H.right h s ∈ rightBad R s emb z) =
        LeftBadEdges ∪ RightBadEdges := by
    ext h
    simp only [Finset.mem_union, LeftBadEdges, RightBadEdges, Finset.mem_filter]
    tauto
  have hcard :
      ((W.filter (fun h =>
        R.H.left h s ∈ leftBad R s emb z ∨
          R.H.right h s ∈ rightBad R s emb z)).card : ℝ) ≤
        (LeftBadEdges.card : ℝ) + (RightBadEdges.card : ℝ) := by
    rw [hunion]
    exact_mod_cast Finset.card_union_le LeftBadEdges RightBadEdges
  linarith

/-- The visible question-pair image of an explicit incidence carrier. -/
def _root_.Games.EdgeGame.visiblePairImage (G : EdgeGame X Y A B E) : Finset (X × Y) :=
  Finset.univ.image (fun e => (G.left e, G.right e))

/-- A chosen incidence representing a visible question pair, when that pair occurs. -/
def _root_.Games.EdgeGame.visiblePairRepresentative (G : EdgeGame X Y A B E) (p : X × Y) : E :=
  if h : p ∈ G.visiblePairImage then
    Classical.choose (Finset.mem_image.mp h)
  else
    Classical.choice (inferInstance : Nonempty E)

/-- One representative incidence for each visible question pair. -/
def _root_.Games.EdgeGame.simpleRepresentativeCarrier (G : EdgeGame X Y A B E) : Finset E :=
  G.visiblePairImage.image G.visiblePairRepresentative

theorem _root_.Games.EdgeGame.visiblePairRepresentative_spec
    (G : EdgeGame X Y A B E) {p : X × Y} (hp : p ∈ G.visiblePairImage) :
    (G.left (G.visiblePairRepresentative p), G.right (G.visiblePairRepresentative p)) = p := by
  unfold visiblePairRepresentative
  rw [dite_eq_left hp]
  exact (Classical.choose_spec (Finset.mem_image.mp hp)).2

theorem _root_.Games.EdgeGame.simpleRepresentativeCarrier_card (G : EdgeGame X Y A B E) :
    (G.simpleRepresentativeCarrier).card = G.visiblePairImage.card := by
  unfold simpleRepresentativeCarrier
  apply Finset.card_image_iff.mpr
  intro p hp q hq heq
  have hpair := congrArg (fun e : E => (G.left e, G.right e)) heq
  rw [G.visiblePairRepresentative_spec hp, G.visiblePairRepresentative_spec hq] at hpair
  exact hpair

theorem _root_.Games.EdgeGame.simpleRepresentativeCarrier_pair_injective
    (G : EdgeGame X Y A B E) {e₁ e₂ : E}
    (he₁ : e₁ ∈ G.simpleRepresentativeCarrier)
    (he₂ : e₂ ∈ G.simpleRepresentativeCarrier)
    (hpair : (G.left e₁, G.right e₁) = (G.left e₂, G.right e₂)) :
    e₁ = e₂ := by
  obtain ⟨p, hp, h₁⟩ := Finset.mem_image.mp he₁
  obtain ⟨q, hq, h₂⟩ := Finset.mem_image.mp he₂
  have hpq : p = q := by
    rw [← G.visiblePairRepresentative_spec hp, ← G.visiblePairRepresentative_spec hq]
    rw [h₁, h₂]
    exact hpair
  rw [← hpq] at h₂
  exact h₁.symm.trans h₂

theorem _root_.Games.EdgeGame.simpleRepresentativeCarrier_removed_card (G : EdgeGame X Y A B E) :
    ((Finset.univ : Finset E) \ G.simpleRepresentativeCarrier).card =
      Fintype.card E -
        (Finset.univ.image (fun e => (G.left e, G.right e))).card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    G.simpleRepresentativeCarrier_card]
  rfl

theorem _root_.Games.EdgeGame.simpleRepresentativeCarrier_lift_injective
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (i : Fin k)
    (emb : CoordinateEmbedding R i) {e₁ e₂ : E}
    (he₁ : e₁ ∈ G.simpleRepresentativeCarrier)
    (he₂ : e₂ ∈ G.simpleRepresentativeCarrier)
    (he : emb.lift e₁ = emb.lift e₂) :
    e₁ = e₂ := by
  apply G.simpleRepresentativeCarrier_pair_injective he₁ he₂
  apply Prod.ext
  · calc
      G.left e₁ = emb.left (G.left e₁) i := (emb.left_coordinate _).symm
      _ = R.H.left (emb.lift e₁) i := by rw [emb.lift_left]
      _ = R.H.left (emb.lift e₂) i := by rw [he]
      _ = emb.left (G.left e₂) i := by rw [emb.lift_left]
      _ = G.left e₂ := emb.left_coordinate _
  · calc
      G.right e₁ = emb.right (G.right e₁) i := (emb.right_coordinate _).symm
      _ = R.H.right (emb.lift e₁) i := by rw [emb.lift_right]
      _ = R.H.right (emb.lift e₂) i := by rw [he]
      _ = emb.right (G.right e₂) i := by rw [emb.lift_right]
      _ = G.right e₂ := emb.right_coordinate _

theorem _root_.Games.EdgeGame.simpleRepresentativeCarrier_lift_card
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (i : Fin k)
    (emb : CoordinateEmbedding R i) (S : Finset E)
    (hS : S ⊆ G.simpleRepresentativeCarrier) :
    (S.image emb.lift).card = S.card := by
  apply Finset.card_image_iff.mpr
  intro e he f hf hEq
  exact simpleRepresentativeCarrier_lift_injective R i emb (hS he) (hS hf) hEq

/-- The representative-carrier form of the singleton winning set.  This is the first carrier step
of the argument of Appendix A: it converts a base-edge win probability into the missing-edge
estimate used by the parallel bad-edge charge. -/
theorem _root_.Games.EdgeGame.exists_winning_representative_carrier
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (s i : Fin k)
    (emb : CoordinateEmbedding R i)
    (ψ : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B))
    (ε : ℝ) (huniform : G.q = FDist.uniform E)
    (hbad : G.q.prob
      (fun e => ¬ winsOn R ψ ({s} : Finset (Fin k)) (emb.lift e)) ≤ ε) :
    ∃ W : Finset E',
      W ⊆ G.simpleRepresentativeCarrier.image emb.lift ∧
      ((G.simpleRepresentativeCarrier.image emb.lift \ W).card : ℝ) ≤
        ε * (Fintype.card E : ℝ) ∧
      ∀ h ∈ W, winsOn R ψ ({s} : Finset (Fin k)) h := by
  let Hat : Finset E' := G.simpleRepresentativeCarrier.image emb.lift
  let W : Finset E' := Hat.filter
    (fun h => winsOn R ψ ({s} : Finset (Fin k)) h)
  have hlift : ∀ {e₁ e₂ : E},
      e₁ ∈ G.simpleRepresentativeCarrier →
      e₂ ∈ G.simpleRepresentativeCarrier →
      emb.lift e₁ = emb.lift e₂ → e₁ = e₂ := by
    intro e₁ e₂ he₁ he₂ he
    exact G.simpleRepresentativeCarrier_lift_injective R i emb he₁ he₂ he
  have hWsub : W ⊆ Hat := by
    intro h hh
    exact (Finset.mem_filter.mp hh).1
  have hdiff :
      Hat \ W =
        (G.simpleRepresentativeCarrier.filter
          (fun e => ¬ winsOn R ψ ({s} : Finset (Fin k)) (emb.lift e))).image emb.lift := by
    ext h
    constructor
    · intro hh
      have hh' := Finset.mem_sdiff.mp hh
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hh'.1
      apply Finset.mem_image.mpr
      refine ⟨e, ?_, rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨he, ?_⟩
      by_contra hwin
      exact hh'.2 (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨e, he, rfl⟩, by simpa using hwin⟩)
    · intro hh
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hh
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_image.mpr ⟨e, (Finset.mem_filter.mp he).1, rfl⟩, ?_⟩
      intro hwin
      exact (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hwin).2
  have hbad_card :
      ((Finset.univ.filter
        (fun e => ¬ winsOn R ψ ({s} : Finset (Fin k)) (emb.lift e))).card : ℝ) ≤
        ε * (Fintype.card E : ℝ) := by
    have hprob := hbad
    rw [huniform, uniform_prob_eq_filter_card E] at hprob
    have hEpos : 0 < (Fintype.card E : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
    exact (div_le_iff₀ hEpos).mp hprob
  have hclose : ((Hat \ W).card : ℝ) ≤ ε * (Fintype.card E : ℝ) := by
    rw [hdiff]
    rw [Finset.card_image_iff.mpr]
    · have hbad_rep :
          ((G.simpleRepresentativeCarrier.filter
            (fun e => ¬ winsOn R ψ ({s} : Finset (Fin k)) (emb.lift e))).card : ℝ) ≤
          ε * (Fintype.card E : ℝ) := by
        calc
          ((G.simpleRepresentativeCarrier.filter
            (fun e => ¬ winsOn R ψ ({s} : Finset (Fin k)) (emb.lift e))).card : ℝ) ≤
              ((Finset.univ.filter
                (fun e => ¬ winsOn R ψ ({s} : Finset (Fin k)) (emb.lift e))).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (by
              intro e he
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
          _ ≤ ε * (Fintype.card E : ℝ) := hbad_card
      simpa [Hat] using hbad_rep
    · intro a ha b hb hab
      exact hlift (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
  have hWwin : ∀ h ∈ W, winsOn R ψ ({s} : Finset (Fin k)) h := by
    intro h hh
    exact (Finset.mem_filter.mp hh).2
  exact ⟨W, hWsub, by simpa [Hat] using hclose, hWwin⟩

/-- The base-incidence form of the paper's parallel-edge convention.  The winning carrier keeps one
representative for each visible pair, while the full carrier used later retains every explicit
incidence. -/
theorem _root_.Games.EdgeGame.exists_winning_simple_base_carrier
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (s i : Fin k)
    (emb : CoordinateEmbedding R i)
    (ψ : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B))
    (ε : ℝ) (huniform : G.q = FDist.uniform E)
    (hbad : G.q.prob
      (fun e => ¬ winsOn R ψ ({s} : Finset (Fin k)) (emb.lift e)) ≤ ε) :
    ∃ W : Finset E,
      W ⊆ G.simpleRepresentativeCarrier ∧
      ((G.simpleRepresentativeCarrier \ W).card : ℝ) ≤
        ε * (Fintype.card E : ℝ) ∧
      ∀ e ∈ W, winsOn R ψ ({s} : Finset (Fin k)) (emb.lift e) := by
  let W : Finset E := G.simpleRepresentativeCarrier.filter
    (fun e => winsOn R ψ ({s} : Finset (Fin k)) (emb.lift e))
  have hWsub : W ⊆ G.simpleRepresentativeCarrier := by
    intro e he
    exact (Finset.mem_filter.mp he).1
  have hbad_card :
      ((Finset.univ.filter
        (fun e => ¬ winsOn R ψ ({s} : Finset (Fin k)) (emb.lift e))).card : ℝ) ≤
        ε * (Fintype.card E : ℝ) := by
    have hprob := hbad
    rw [huniform, uniform_prob_eq_filter_card E] at hprob
    have hEpos : 0 < (Fintype.card E : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
    exact (div_le_iff₀ hEpos).mp hprob
  have hdiff :
      G.simpleRepresentativeCarrier \ W =
        G.simpleRepresentativeCarrier.filter
          (fun e => ¬ winsOn R ψ ({s} : Finset (Fin k)) (emb.lift e)) := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨heS, heW⟩
      exact ⟨heS, fun hewin => heW (Finset.mem_filter.mpr ⟨heS, hewin⟩)⟩
    · rintro ⟨heS, heNot⟩
      exact ⟨heS, fun hewin => heNot (Finset.mem_filter.mp hewin).2⟩
  have hclose : ((G.simpleRepresentativeCarrier \ W).card : ℝ) ≤
      ε * (Fintype.card E : ℝ) := by
    rw [hdiff]
    calc
      ((G.simpleRepresentativeCarrier.filter
          (fun e => ¬ winsOn R ψ ({s} : Finset (Fin k)) (emb.lift e))).card : ℝ) ≤
          ((Finset.univ.filter
            (fun e => ¬ winsOn R ψ ({s} : Finset (Fin k)) (emb.lift e))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (by
          intro e he
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
      _ ≤ ε * (Fintype.card E : ℝ) := hbad_card
  have hWwin : ∀ e ∈ W,
      winsOn R ψ ({s} : Finset (Fin k)) (emb.lift e) := by
    intro e he
    exact (Finset.mem_filter.mp he).2
  exact ⟨W, hWsub, hclose, hWwin⟩

/-- The number of repeated visible pairs beyond the first incidence at each pair. -/
def _root_.Games.EdgeGame.parallelEdgeCount (G : EdgeGame X Y A B E) : ℕ :=
  Fintype.card E -
    (Finset.univ.image (fun e => (G.left e, G.right e))).card

/-- Every non-representative incidence injects into an off-diagonal matching collision. -/
lemma _root_.Games.EdgeGame.matching_parallelEdgeCount_le_collisionCount
    {A B : Type*} [Fintype A] [Fintype B]
    {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    (perms : Fin d → Equiv.Perm (Fin t))
    (accept : (Fin d × Fin t) → A → B → Prop) :
    (matchingGame hd ht perms accept).parallelEdgeCount ≤
      matchingCollisionCount perms := by
  classical
  let : DecidableEq (Fin d × Fin t) := Classical.decEq _
  let : DecidableEq (Fin t × Fin t) := Classical.decEq _
  let : Nonempty (Fin d × Fin t) :=
    ⟨(⟨0, hd⟩, ⟨0, ht⟩)⟩
  let G := matchingGame hd ht perms accept
  let S : Finset (Fin d × Fin t) := G.simpleRepresentativeCarrier
  let D : Finset (Fin d × Fin t) := Finset.univ.filter (fun e => e ∉ S)
  let rep : (Fin d × Fin t) → (Fin d × Fin t) := fun e =>
    G.visiblePairRepresentative (G.left e, G.right e)
  let f : (Fin d × Fin t) → (Fin d × (Fin d × Fin t)) := fun e =>
    (e.1, (rep e).1, e.2)
  let C : Finset (Fin d × (Fin d × Fin t)) := Finset.univ.filter (fun z =>
    z.1 ≠ z.2.1 ∧ perms z.1 z.2.2 = perms z.2.1 z.2.2)
  have hmaps : Set.MapsTo f (D : Set (Fin d × Fin t)) (C : Set _) := by
    intro e he
    have heD : e ∈ D := he
    have heS : e ∉ S := (Finset.mem_filter.mp heD).2
    have hp : (G.left e, G.right e) ∈ G.visiblePairImage := by
      simp only [visiblePairImage, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨e, rfl⟩
    have hrepS : rep e ∈ S := by
      have hrepS' : G.visiblePairRepresentative (G.left e, G.right e) ∈
          G.visiblePairImage.image G.visiblePairRepresentative :=
        Finset.mem_image.mpr ⟨(G.left e, G.right e), hp, rfl⟩
      simpa only [rep, S, simpleRepresentativeCarrier] using hrepS'
    have hspec := G.visiblePairRepresentative_spec hp
    have hleft : (rep e).2 = e.2 := by
      have h := congrArg Prod.fst hspec
      simpa only [rep, G, matchingGame_left] using h
    have hright : perms (rep e).1 (rep e).2 = perms e.1 e.2 := by
      have h := congrArg Prod.snd hspec
      simpa only [rep, G, matchingGame_right] using h
    have hne : e ≠ rep e := by
      intro heq
      apply heS
      rw [heq]
      exact hrepS
    have hidx : e.1 ≠ (rep e).1 := by
      intro heq
      apply hne
      apply Prod.ext heq
      exact hleft.symm
    have hright' : perms (rep e).1 e.2 = perms e.1 e.2 := by
      rw [hleft] at hright
      exact hright
    have hpred : e.1 ≠ (rep e).1 ∧ perms e.1 e.2 = perms (rep e).1 e.2 :=
      ⟨hidx, hright'.symm⟩
    change f e ∈ C
    change f e ∈ Finset.univ.filter (fun z =>
      z.1 ≠ z.2.1 ∧ perms z.1 z.2.2 = perms z.2.1 z.2.2)
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    simpa only [f] using hpred
  have hinj : Set.InjOn f (D : Set (Fin d × Fin t)) := by
    intro e he g hg hEq
    apply Prod.ext
    · exact congrArg (fun z : Fin d × (Fin d × Fin t) => z.1) hEq
    · exact congrArg (fun z : Fin d × (Fin d × Fin t) => z.2.2) hEq
  have hcard : D.card ≤ C.card :=
    Finset.card_le_card_of_injOn f hmaps hinj
  have hD : D = (Finset.univ : Finset (Fin d × Fin t)) \
      G.simpleRepresentativeCarrier := by
    ext e
    simp only [D, S, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff]
  have hremoved : D.card = G.parallelEdgeCount := by
    rw [hD]
    exact G.simpleRepresentativeCarrier_removed_card
  change G.parallelEdgeCount ≤ matchingCollisionCount perms
  calc
    G.parallelEdgeCount = D.card := hremoved.symm
    _ ≤ C.card := hcard
    _ = matchingCollisionCount perms := by rfl

lemma _root_.Games.EdgeGame.uniform_perm_eval_probNNReal {t : ℕ} (ht : 0 < t) (i y : Fin t) :
    (FDist.uniform (Equiv.Perm (Fin t))).probNNReal (fun p => p i = y) =
      (t : NNReal)⁻¹ := by
  apply NNReal.eq
  change (FDist.uniform (Equiv.Perm (Fin t))).prob (fun p => p i = y) =
    (((t : NNReal)⁻¹ : NNReal) : ℝ)
  rw [uniform_perm_eval_prob ht i y]
  simp

lemma _root_.Games.EdgeGame.pi_two_perm_eval_eq_probNNReal
    {d t : ℕ} (ht : 0 < t) (j j' : Fin d) (hjj : j ≠ j') (i : Fin t) :
    (FDist.pi (fun _ : Fin d => FDist.uniform (Equiv.Perm (Fin t)))).probNNReal
        (fun ps => ps j i = ps j' i) =
      (t : NNReal)⁻¹ := by
  classical
  let P := Equiv.Perm (Fin t)
  let κ : Fin d → FDist P := fun _ => FDist.uniform P
  let μ := FDist.pi κ
  have hdecomp :
      μ.probNNReal (fun ps => ps j i = ps j' i) =
        ∑ y : Fin t, μ.probNNReal (fun ps => ps j i = y ∧ ps j' i = y) := by
    change
      (∑ ps : Fin d → P,
          if ps j i = ps j' i then ∏ k, (κ k).p (ps k) else 0) =
        ∑ y : Fin t, ∑ ps : Fin d → P,
          if ps j i = y ∧ ps j' i = y then ∏ k, (κ k).p (ps k) else 0
    calc
      (∑ ps : Fin d → P,
          if ps j i = ps j' i then ∏ k, (κ k).p (ps k) else 0) =
          ∑ ps : Fin d → P, ∑ y : Fin t,
            if ps j i = y ∧ ps j' i = y then ∏ k, (κ k).p (ps k) else 0 := by
        apply Finset.sum_congr rfl
        intro ps hps
        by_cases heq : ps j i = ps j' i
        · rw [Finset.sum_eq_single (ps j' i)]
          · simp [heq]
          · intro y hy hne
            by_cases hcond : ps j i = y ∧ ps j' i = y
            · exact False.elim (hne hcond.2.symm)
            · simp [hcond]
          · simp
        · rw [ite_eq_right heq]
          symm
          refine Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin t))) ?_
          intro y hy
          by_cases h : ps j i = y ∧ ps j' i = y
          · exact False.elim (heq (h.1.trans h.2.symm))
          · simp [h]
      _ = ∑ y : Fin t, ∑ ps : Fin d → P,
            if ps j i = y ∧ ps j' i = y then ∏ k, (κ k).p (ps k) else 0 := by
          rw [Finset.sum_comm]
      _ = ∑ y : Fin t, μ.probNNReal (fun ps => ps j i = y ∧ ps j' i = y) := by
          rfl
  have hpair (y : Fin t) :
      μ.probNNReal (fun ps => ps j i = y ∧ ps j' i = y) =
        (t : NNReal)⁻¹ * (t : NNReal)⁻¹ := by
    let E : Fin d → P → Prop := fun k p =>
      if k = j then p i = y else if k = j' then p i = y else True
    have hevent : ∀ ps : Fin d → P,
        (∀ k, E k (ps k)) ↔ ps j i = y ∧ ps j' i = y := by
      intro ps
      constructor
      · intro h
        constructor
        · have h' := h j
          simp [E] at h'
          exact h'
        · have h' := h j'
          simp [E, hjj.symm] at h'
          exact h'
      · rintro ⟨h₁, h₂⟩ k
        by_cases hkj : k = j
        · subst k
          simp [E, h₁]
        · by_cases hkj' : k = j'
          · subst k
            simp [E, hjj.symm, h₂]
          · simp [E, hkj, hkj']
    let decE : ∀ k, DecidablePred (E k) := fun k => Classical.decPred _
    let decAll : DecidablePred (fun ps : Fin d → P => ∀ k, E k (ps k)) :=
      fun ps =>
        @Fintype.decidableForallFintype (Fin d) (fun k => E k (ps k))
          (fun k => (inferInstance : Decidable (E k (ps k)))) inferInstance
    have hfactor :
        μ.probNNReal (fun ps => ps j i = y ∧ ps j' i = y) =
          ∏ k, (κ k).probNNReal (E k) := by
      calc
        μ.probNNReal (fun ps => ps j i = y ∧ ps j' i = y) =
            μ.probNNReal (fun ps => ∀ k, E k (ps k)) := by
              apply @FDist.probNNReal_congr _ _ μ _ _ inferInstance decAll
              intro ps
              exact (hevent ps).symm
        _ = ∏ k, @FDist.probNNReal _ _ (κ k) (E k) (decE k) := by
              exact @FDist.pi_probNNReal_forall (Fin d) inferInstance inferInstance
                (fun _ => P) (fun _ => inferInstance) κ E decE
    let s : Finset (Fin d) := ((Finset.univ : Finset (Fin d)) \ {j}) \ {j'}
    have hj'mem : j' ∈ (Finset.univ : Finset (Fin d)) \ {j} := by
      have hji : j' ≠ j := hjj.symm
      simp [hji]
    have hrest :
        ∏ k ∈ s,
          (κ k).probNNReal (E k) = 1 := by
      apply Finset.prod_eq_one
      intro k hk
      have hk' : k ≠ j ∧ k ≠ j' := by
        simpa [s] using hk
      have hkj : k ≠ j := hk'.1
      have hkj' : k ≠ j' := hk'.2
      simp [E, hkj, hkj', FDist.probNNReal_true]
    have h₁ : (κ j).probNNReal (E j) = (t : NNReal)⁻¹ := by
      simpa [κ, E] using uniform_perm_eval_probNNReal ht i y
    have h₂ : (κ j').probNNReal (E j') = (t : NNReal)⁻¹ := by
      have hji : j' ≠ j := hjj.symm
      simpa [κ, E, hji] using uniform_perm_eval_probNNReal ht i y
    have hs : ((Finset.univ : Finset (Fin d)) \ {j}) \ {j'} = s := by
      rfl
    rw [hfactor]
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ j)]
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hj'mem]
    rw [hs, hrest, h₁, h₂]
    simp
  have hsum_pair :
      ∑ y : Fin t, μ.probNNReal (fun ps => ps j i = y ∧ ps j' i = y) =
        (t : NNReal) * ((t : NNReal)⁻¹ * (t : NNReal)⁻¹) := by
    rw [show (∑ y : Fin t, μ.probNNReal
        (fun ps => ps j i = y ∧ ps j' i = y)) =
          ∑ _y : Fin t, ((t : NNReal)⁻¹ * (t : NNReal)⁻¹) by
            apply Finset.sum_congr rfl
            intro y hy
            exact hpair y]
    simp
  have hcollapse :
      (t : NNReal) * ((t : NNReal)⁻¹ * (t : NNReal)⁻¹) = (t : NNReal)⁻¹ := by
    apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast]
    field_simp [ne_of_gt (show (0 : ℝ) < t by exact_mod_cast ht)]
  change μ.probNNReal (fun ps => ps j i = ps j' i) = (t : NNReal)⁻¹
  rw [hdecomp, hsum_pair, hcollapse]

lemma _root_.Games.EdgeGame.pi_uniform_perm_eq_uniform {d t : ℕ} :
    FDist.pi (fun _ : Fin d => FDist.uniform (Equiv.Perm (Fin t))) =
      FDist.uniform (Fin d → Equiv.Perm (Fin t)) := by
  classical
  let P := Equiv.Perm (Fin t)
  let : Nonempty P := ⟨Equiv.refl _⟩
  let : Nonempty (Fin d → P) := ⟨fun _ => Equiv.refl _⟩
  apply FDist.ext
  intro ps
  simp [P]

lemma _root_.Games.EdgeGame.pi_two_perm_eval_prob
    {d t : ℕ} (ht : 0 < t) (j j' : Fin d) (hjj : j ≠ j') (i : Fin t) :
    (FDist.pi (fun _ : Fin d => FDist.uniform (Equiv.Perm (Fin t)))).prob
        (fun ps => ps j i = ps j' i) =
      1 / (t : ℝ) := by
  have h := congrArg (fun x : NNReal => (x : ℝ))
    (pi_two_perm_eval_eq_probNNReal ht j j' hjj i)
  simpa [FDist.prob] using h

lemma _root_.Games.EdgeGame.matchingCollisionCount_eq_sum
    {d t : ℕ} (perms : Fin d → Equiv.Perm (Fin t)) :
    (matchingCollisionCount perms : ℝ) =
      ∑ j : Fin d, ∑ j' : Fin d, ∑ i : Fin t,
        if j ≠ j' ∧ perms j i = perms j' i then (1 : ℝ) else 0 := by
  classical
  unfold matchingCollisionCount
  calc
    ((Finset.univ.filter (fun z : Fin d × (Fin d × Fin t) =>
        z.1 ≠ z.2.1 ∧ perms z.1 z.2.2 = perms z.2.1 z.2.2)).card : ℝ) =
        ∑ z : Fin d × (Fin d × Fin t),
          if z.1 ≠ z.2.1 ∧ perms z.1 z.2.2 = perms z.2.1 z.2.2 then
            (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]
    _ = ∑ j : Fin d, ∑ z : Fin d × Fin t,
          if j ≠ z.1 ∧ perms j z.2 = perms z.1 z.2 then (1 : ℝ) else 0 := by
      rw [Fintype.sum_prod_type]
    _ = ∑ j : Fin d, ∑ j' : Fin d, ∑ i : Fin t,
          if j ≠ j' ∧ perms j i = perms j' i then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Fintype.sum_prod_type]

lemma _root_.Games.EdgeGame.matchingCollisionCount_avg_eq_event_sum
    {d t : ℕ} :
    Probability.avg (fun ps : Fin d → Equiv.Perm (Fin t) =>
        (matchingCollisionCount ps : ℝ)) =
      ∑ z : Fin d × (Fin d × Fin t),
        Probability.eventProb
          (fun ps : Fin d → Equiv.Perm (Fin t) =>
            z.1 ≠ z.2.1 ∧ ps z.1 z.2.2 = ps z.2.1 z.2.2) := by
  classical
  let P := Equiv.Perm (Fin t)
  let Ω := Fin d → P
  let : Nonempty P := ⟨Equiv.refl _⟩
  let : Nonempty Ω := ⟨fun _ => Equiv.refl _⟩
  have hcount (ps : Ω) :
        (matchingCollisionCount ps : ℝ) =
        ∑ z : Fin d × (Fin d × Fin t),
          Codes.Agreement.propIndicator
            (z.1 ≠ z.2.1 ∧ ps z.1 z.2.2 = ps z.2.1 z.2.2) := by
    rw [matchingCollisionCount_eq_sum]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j' hj'
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : j ≠ j' ∧ ps j i = ps j' i <;>
      simp [Codes.Agreement.propIndicator, h]
  have hsum := Codes.HadLintest.sum_eventProb_eq_avg_sum
    (s := (Finset.univ : Finset (Fin d × (Fin d × Fin t))))
    (P := fun z (ps : Ω) =>
      z.1 ≠ z.2.1 ∧ ps z.1 z.2.2 = ps z.2.1 z.2.2)
  calc
    Probability.avg (fun ps : Ω => (matchingCollisionCount ps : ℝ)) =
        Probability.avg (fun ps : Ω =>
          ∑ z : Fin d × (Fin d × Fin t),
            Codes.Agreement.propIndicator
              (z.1 ≠ z.2.1 ∧ ps z.1 z.2.2 = ps z.2.1 z.2.2)) := by
      apply congrArg Probability.avg
      funext ps
      exact hcount ps
    _ = ∑ z : Fin d × (Fin d × Fin t),
        Probability.eventProb
          (fun ps : Ω =>
            z.1 ≠ z.2.1 ∧ ps z.1 z.2.2 = ps z.2.1 z.2.2) := by
      simpa using hsum.symm

lemma _root_.Games.EdgeGame.matchingCollisionCount_avg_le
    {d t : ℕ} (ht : 0 < t) :
    Probability.avg (fun ps : Fin d → Equiv.Perm (Fin t) =>
        (matchingCollisionCount ps : ℝ)) ≤ (d : ℝ) ^ (2 : ℕ) := by
  classical
  let P := Equiv.Perm (Fin t)
  let Ω := Fin d → P
  let : Nonempty P := ⟨Equiv.refl _⟩
  let : Nonempty Ω := ⟨fun _ => Equiv.refl _⟩
  have huniform :
      FDist.pi (fun _ : Fin d => FDist.uniform P) = FDist.uniform Ω := by
    exact pi_uniform_perm_eq_uniform
  have hevent_uniform (E : Ω → Prop) :
      Probability.eventProb E = (FDist.uniform Ω).prob E := by
    unfold Probability.eventProb Probability.avg
    rw [FDist.uniform_prob_eq_average_indicator]
  have hprob_decide (μ : FDist Ω) (E : Ω → Prop)
      (d₁ d₂ : DecidablePred E) :
      @FDist.prob Ω _ μ E d₁ = @FDist.prob Ω _ μ E d₂ := by
    unfold FDist.prob FDist.probNNReal
    apply congrArg (fun q : NNReal => (q : ℝ))
    apply Finset.sum_congr rfl
    intro ps hps
    by_cases h : E ps <;> simp [h]
  have hpair (j j' : Fin d) (hjj : j ≠ j') (i : Fin t) :
      Probability.eventProb (fun ps : Ω => ps j i = ps j' i) = 1 / (t : ℝ) := by
    have hpi' :
        (FDist.uniform Ω).prob (fun ps : Ω => ps j i = ps j' i) =
          1 / (t : ℝ) := by
      rw [← huniform]
      convert (pi_two_perm_eval_prob ht j j' hjj i) using 1
    have hdec :
        @FDist.prob Ω _ (FDist.uniform Ω)
            (fun ps : Ω => ps j i = ps j' i)
            (fun ps => Classical.propDecidable (ps j i = ps j' i)) =
          @FDist.prob Ω _ (FDist.uniform Ω)
            (fun ps : Ω => ps j i = ps j' i)
            (fun ps => inferInstance) := by
      apply hprob_decide
    calc
      Probability.eventProb (fun ps : Ω => ps j i = ps j' i) =
          @FDist.prob Ω _ (FDist.uniform Ω)
            (fun ps : Ω => ps j i = ps j' i)
            (fun ps => Classical.propDecidable (ps j i = ps j' i)) :=
        hevent_uniform _
      _ = (FDist.uniform Ω).prob (fun ps => ps j i = ps j' i) := hdec
      _ = 1 / (t : ℝ) := hpi'
  have hterm (j j' : Fin d) (i : Fin t) :
      Probability.eventProb
          (fun ps : Ω => j ≠ j' ∧ ps j i = ps j' i) =
        if j ≠ j' then 1 / (t : ℝ) else 0 := by
    by_cases hjj : j ≠ j'
    · simpa [hjj] using hpair j j' hjj i
    · simp [hjj]
  have hinner (j j' : Fin d) :
      ∑ i : Fin t, (if j ≠ j' then 1 / (t : ℝ) else 0) =
        if j ≠ j' then 1 else 0 := by
    by_cases hjj : j ≠ j'
    · simp [hjj]
      field_simp [ne_of_gt (show (0 : ℝ) < t by exact_mod_cast ht)]
    · simp [hjj]
  have hsum :
      (∑ z : Fin d × (Fin d × Fin t),
        Probability.eventProb
          (fun ps : Ω =>
            z.1 ≠ z.2.1 ∧ ps z.1 z.2.2 = ps z.2.1 z.2.2)) ≤
        (d : ℝ) ^ (2 : ℕ) := by
    calc
      (∑ z : Fin d × (Fin d × Fin t),
          Probability.eventProb
            (fun ps : Ω =>
              z.1 ≠ z.2.1 ∧ ps z.1 z.2.2 = ps z.2.1 z.2.2)) =
          ∑ j : Fin d, ∑ z : Fin d × Fin t,
            Probability.eventProb
              (fun ps : Ω => j ≠ z.1 ∧ ps j z.2 = ps z.1 z.2) := by
        rw [Fintype.sum_prod_type]
      _ = ∑ j : Fin d, ∑ j' : Fin d, ∑ i : Fin t,
            Probability.eventProb
              (fun ps : Ω => j ≠ j' ∧ ps j i = ps j' i) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Fintype.sum_prod_type]
      _ = ∑ j : Fin d, ∑ j' : Fin d, ∑ i : Fin t,
            (if j ≠ j' then 1 / (t : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro j' hj'
        apply Finset.sum_congr rfl
        intro i hi
        exact hterm j j' i
      _ = ∑ j : Fin d, ∑ j' : Fin d, if j ≠ j' then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro j' hj'
        exact hinner j j'
      _ ≤ ∑ j : Fin d, (d : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        calc
          (∑ j' : Fin d, (if j ≠ j' then (1 : ℝ) else 0)) ≤
              ∑ _j' : Fin d, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro j' hj'
            by_cases h : j ≠ j' <;> simp [h]
          _ = (d : ℝ) := by simp
      _ = (d : ℝ) ^ (2 : ℕ) := by
        simp
        ring
  rw [matchingCollisionCount_avg_eq_event_sum]
  exact hsum

/-- Lemma D.3 of the paper (few parallel edges): a random union of `d` matchings has at most
`200 d²` parallel-edge excess except with probability less than `1/200`.  The sample space is the
uniform finite space of permutation tuples; `pi_uniform_perm_eq_uniform` identifies it with
the paper's independent-uniform-permutation experiment. -/
lemma _root_.Games.EdgeGame.few_parallel_edges
    {A B : Type*} [Fintype A] [Fintype B]
    {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    (accept : (Fin d × Fin t) → A → B → Prop) :
    Probability.eventProb (fun perms : Fin d → Equiv.Perm (Fin t) =>
      (200 * d ^ (2 : ℕ) : ℕ) <
        (matchingGame hd ht perms accept).parallelEdgeCount) < (1 / 200 : ℝ) := by
  let Ω := Fin d → Equiv.Perm (Fin t)
  let threshold : ℕ := 200 * d ^ (2 : ℕ)
  let E : Ω → Prop := fun perms =>
    threshold < (matchingGame hd ht perms accept).parallelEdgeCount
  let Z : Ω → ℝ := fun perms => (matchingCollisionCount perms : ℝ)
  have hZ_nonneg : ∀ perms : Ω, 0 ≤ Z perms := by
    intro perms
    change 0 ≤ (matchingCollisionCount perms : ℝ)
    exact_mod_cast (Nat.zero_le (matchingCollisionCount perms))
  have hpoint : ∀ perms : Ω,
      E perms → ((threshold + 1 : ℕ) : ℝ) ≤ Z perms := by
    intro perms hE
    have hpar : threshold < (matchingGame hd ht perms accept).parallelEdgeCount := hE
    have hcoll : threshold < matchingCollisionCount perms :=
      lt_of_lt_of_le hpar
        (matching_parallelEdgeCount_le_collisionCount hd ht perms accept)
    change ((threshold + 1 : ℕ) : ℝ) ≤ (matchingCollisionCount perms : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt hcoll)
  have hmark :
      Probability.eventProb E * ((threshold + 1 : ℕ) : ℝ) ≤ Probability.avg Z :=
    PCP.eventProb_mul_le_avg_of_event_imp_le E Z hZ_nonneg hpoint
  have havg : Probability.avg Z ≤ (d : ℝ) ^ (2 : ℕ) := by
    exact matchingCollisionCount_avg_le ht
  have hmul :
      Probability.eventProb E * ((threshold + 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ (2 : ℕ) :=
    hmark.trans havg
  have hdreal : 0 < (d : ℝ) := by exact_mod_cast hd
  have hdsq : 0 < (d : ℝ) ^ (2 : ℕ) := sq_pos_of_pos hdreal
  have hprob : Probability.eventProb E < (1 / 200 : ℝ) := by
    by_contra hnot
    have hlow : (1 / 200 : ℝ) ≤ Probability.eventProb E := le_of_not_gt hnot
    dsimp [threshold] at hmul
    norm_num at hmul
    nlinarith
  simpa [E, threshold, Ω] using hprob

/-- The rectangle-density condition used by the random-CSP construction. -/
def _root_.Games.EdgeGame.HasMixing (G : EdgeGame X Y A B E) (δ ε : ℝ) (d : ℕ) : Prop :=
  ∀ (S : Finset X) (T : Finset Y),
    δ * (Fintype.card X : ℝ) ≤ S.card ∧
      δ * (Fintype.card Y : ℝ) ≤ T.card →
    |(G.rectangleEdgeCount S T : ℝ) /
          ((S.card : ℝ) * (T.card : ℝ)) - (d : ℝ) / (Fintype.card Y : ℝ)| ≤
      ε * (d : ℝ) / (Fintype.card Y : ℝ)

/-- The sampled game of Lemma D.1: the matching game of the sampled permutations, with acceptance
given by the sampled constraint table. The matching index remains part of the incidence carrier. -/
noncomputable def _root_.Games.EdgeGame.randomCspGame
    {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    {Alphabet : Type*} [Fintype Alphabet]
    (z : (Fin d → Equiv.Perm (Fin t)) ×
      (((Fin d × Fin t) × (Alphabet × Alphabet)) → Bool)) :
    EdgeGame (Fin t) (Fin t) Alphabet Alphabet (Fin d × Fin t) :=
  matchingGame hd ht z.1 (fun e a b => z.2 (e, (a, b)) = true)

set_option maxHeartbeats 5000000 in
/-- Lemma D.1 of the paper (random CSPs), in common-sample form.  The finite failure budget is
explicit: the asymptotic choice of `d` behind the paper's probability `.99` is a hypothesis of this
statement. -/
theorem _root_.Games.EdgeGame.random_csp
    {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    (β : NNReal) (hβ : β ≤ 1) (η δ : ℝ)
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hdlog : 4 * (1 + Real.log (Fintype.card Alphabet : ℝ)) /
        (η ^ (2 : ℕ) * δ ^ (2 : ℕ)) < (d : ℝ))
    (hbudget :
      (1 / 200 : ℝ) +
          2 * (2 : ℝ) ^ (2 * t) *
            Real.exp (-η ^ (2 : ℕ) * δ ^ (4 : ℕ) * (d : ℝ) * (t : ℝ) / 8) +
          2 * Real.exp (-2 * (t : ℝ)) ≤
        1 / 100) :
    ((FDist.uniform (Fin d → Equiv.Perm (Fin t))).prod
        (randomConstraintTable β hβ)).prob
        (fun z =>
          let G : EdgeGame (Fin t) (Fin t) Alphabet Alphabet (Fin d × Fin t) :=
            matchingGame hd ht z.1
            (fun e a b => z.2 (e, (a, b)) = true)
          G.IsBiregular d ∧
            G.parallelEdgeCount ≤ 200 * d ^ (2 : ℕ) ∧
            G.HasMixing δ η d ∧
            G.value ≤ (β : ℝ) + η ∧
            (β : ℝ) - η ≤ G.value ∧
            G.IsFortified δ (2 * η)) ≥
      (99 / 100 : ℝ) := by
  classical
  let P := Equiv.Perm (Fin t)
  let Ω := Fin d → P
  let Table := ((Fin d × Fin t) × (Alphabet × Alphabet)) → Bool
  let : Nonempty P := ⟨Equiv.refl _⟩
  let : Nonempty Ω := ⟨fun _ => Equiv.refl _⟩
  let μ : FDist Ω := FDist.uniform Ω
  let ν : FDist Table := randomConstraintTable β hβ
  let trueAccept : (Fin d × Fin t) → Unit → Unit → Prop :=
    fun _ _ _ => True
  let parallelBad : Ω → Prop := fun perms =>
    (200 * d ^ (2 : ℕ) : ℕ) <
      (matchingGame hd ht perms trueAccept).parallelEdgeCount
  let densityBad : Ω → Prop := fun perms =>
    ∃ ST : Finset (Fin t) × Finset (Fin t),
      rectangleDensityBad η δ ST.1 ST.2 perms
  let constraintBad : Ω × Table → Prop := fun z =>
    ∃ q : {q : rectangleAssignmentIndex t Alphabet Alphabet //
        rectangleAssignmentQualifies δ q},
      matchingRectangleConstraintBadTwoSided z.1 (β : ℝ) η δ z.2 q
  let graphBad : Ω → Prop := fun perms => parallelBad perms ∨ densityBad perms
  let game : Ω × Table → EdgeGame (Fin t) (Fin t) Alphabet Alphabet (Fin d × Fin t) :=
    fun z => randomCspGame hd ht z
  have hevent_uniform (E : Ω → Prop) :
      Probability.eventProb E = μ.prob E := by
    dsimp [μ]
    unfold Probability.eventProb Probability.avg
    rw [FDist.uniform_prob_eq_average_indicator]
  have hprob_decide (E : Ω → Prop) (d₁ d₂ : DecidablePred E) :
      @FDist.prob Ω _ μ E d₁ = @FDist.prob Ω _ μ E d₂ := by
    unfold FDist.prob FDist.probNNReal
    apply congrArg (fun q : NNReal => (q : ℝ))
    apply Finset.sum_congr rfl
    intro perms hperms
    by_cases h : E perms <;> simp [h]
  have hevent_uniform_of_decide (E : Ω → Prop) (dE : DecidablePred E) :
      @FDist.prob Ω _ μ E dE = Probability.eventProb E := by
    exact (hprob_decide E dE (fun perms => Classical.propDecidable (E perms))).trans
      (hevent_uniform E).symm
  have hparallel_decide :
      μ.prob parallelBad =
        μ.prob (fun perms : Ω =>
          (200 * d ^ (2 : ℕ) : ℕ) <
            (matchingGame hd ht perms trueAccept).parallelEdgeCount) := by
    apply FDist.prob_congr
    intro perms
    rfl
  have hparallel : μ.prob parallelBad < (1 / 200 : ℝ) := by
    calc
      μ.prob parallelBad = μ.prob (fun perms : Ω =>
          (200 * d ^ (2 : ℕ) : ℕ) <
            (matchingGame hd ht perms trueAccept).parallelEdgeCount) := hparallel_decide
      _ = Probability.eventProb (fun perms : Ω =>
          (200 * d ^ (2 : ℕ) : ℕ) <
            (matchingGame hd ht perms trueAccept).parallelEdgeCount) :=
        hevent_uniform_of_decide _ _
      _ < (1 / 200 : ℝ) := by
        simpa [parallelBad, trueAccept, P, Ω] using
          (few_parallel_edges (A := Unit) (B := Unit) hd ht trueAccept)
  have hdensity_decide :
      μ.prob densityBad =
        μ.prob (fun perms : Ω =>
          ∃ ST : Finset (Fin t) × Finset (Fin t),
            rectangleDensityBad η δ ST.1 ST.2 perms) := by
    apply FDist.prob_congr
    intro perms
    rfl
  have hdensity : μ.prob densityBad ≤
      2 * (2 : ℝ) ^ (2 * t) *
        Real.exp (-η ^ (2 : ℕ) * δ ^ (4 : ℕ) * (d : ℝ) * (t : ℝ) / 8) := by
    calc
      μ.prob densityBad = μ.prob (fun perms : Ω =>
          ∃ ST : Finset (Fin t) × Finset (Fin t),
            rectangleDensityBad η δ ST.1 ST.2 perms) := hdensity_decide
      _ = Probability.eventProb (fun perms : Ω =>
          ∃ ST : Finset (Fin t) × Finset (Fin t),
            rectangleDensityBad η δ ST.1 ST.2 perms) :=
        hevent_uniform_of_decide _ _
      _ ≤ _ := by
        simpa [densityBad] using edge_density_ratio hd ht δ η hδ hη
  have hgraphprob : μ.prob graphBad ≤
      (1 / 200 : ℝ) +
        2 * (2 : ℝ) ^ (2 * t) *
          Real.exp (-η ^ (2 : ℕ) * δ ^ (4 : ℕ) * (d : ℝ) * (t : ℝ) / 8) := by
    have hor := FDist.CorrProtocolApprox.prob_or_le_add μ parallelBad densityBad
    have hor' : μ.prob graphBad ≤ μ.prob parallelBad + μ.prob densityBad := by
      simpa [graphBad] using hor
    calc
      μ.prob graphBad ≤ μ.prob parallelBad + μ.prob densityBad := hor'
      _ ≤ (1 / 200 : ℝ) +
          2 * (2 : ℝ) ^ (2 * t) *
            Real.exp (-η ^ (2 : ℕ) * δ ^ (4 : ℕ) * (d : ℝ) * (t : ℝ) / 8) := by
        exact add_le_add (le_of_lt hparallel) hdensity
  have hconstraint_fiber :
      (μ.prod ν).prob (fun z => ¬ graphBad z.1 ∧ constraintBad z) ≤
        2 * Real.exp (-2 * (t : ℝ)) := by
    rw [FDist.prob_prod_fiberwise_fst]
    apply FDist.weighted_sum_le μ
    intro perms
    by_cases hp : graphBad perms
    · simp [hp]
      positivity
    · have hp' : ¬ densityBad perms := by
        have hsplit : ¬ parallelBad perms ∧ ¬ densityBad perms := by
          simpa [graphBad] using hp
        exact hsplit.2
      have hgraph : ∀ (S T : Finset (Fin t)),
          δ * (t : ℝ) ≤ (S.card : ℝ) →
          δ * (t : ℝ) ≤ (T.card : ℝ) →
          δ ^ (2 : ℕ) * (d : ℝ) * (t : ℝ) / 2 ≤
            (matchingRectangleCarrier perms S T).card := by
        intro S T hS hT
        apply matchingRectangleCarrier_lower_of_density_good
          hd ht perms δ η hδ hηhalf hS hT
        intro hbad
        exact hp' ⟨(S, T), hbad⟩
      have htail :=
        matchingConstraintTable_qualifying_two_sided_union_tail_exp_neg_two
          (Alphabet := Alphabet) hd ht perms β hβ η δ hη hδ hdlog hgraph
      simpa [constraintBad, hp] using htail
  have hgraphprob_joint :
      (μ.prod ν).prob (fun z => graphBad z.1) = μ.prob graphBad := by
    exact FDist.prob_prod_fst_event μ ν graphBad
  have hbad_total :
      (μ.prod ν).prob
          (fun z => graphBad z.1 ∨ (¬ graphBad z.1 ∧ constraintBad z)) ≤
        (1 / 200 : ℝ) +
          2 * (2 : ℝ) ^ (2 * t) *
            Real.exp (-η ^ (2 : ℕ) * δ ^ (4 : ℕ) * (d : ℝ) * (t : ℝ) / 8) +
          2 * Real.exp (-2 * (t : ℝ)) := by
    have hor := FDist.CorrProtocolApprox.prob_or_le_add (μ.prod ν)
      (fun z => graphBad z.1)
      (fun z => ¬ graphBad z.1 ∧ constraintBad z)
    calc
      (μ.prod ν).prob
          (fun z => graphBad z.1 ∨ (¬ graphBad z.1 ∧ constraintBad z)) ≤
          (μ.prod ν).prob (fun z => graphBad z.1) +
            (μ.prod ν).prob (fun z => ¬ graphBad z.1 ∧ constraintBad z) := hor
      _ = μ.prob graphBad +
            (μ.prod ν).prob (fun z => ¬ graphBad z.1 ∧ constraintBad z) := by
        rw [hgraphprob_joint]
      _ ≤ (1 / 200 : ℝ) +
          2 * (2 : ℝ) ^ (2 * t) *
            Real.exp (-η ^ (2 : ℕ) * δ ^ (4 : ℕ) * (d : ℝ) * (t : ℝ) / 8) +
          2 * Real.exp (-2 * (t : ℝ)) := by
        exact add_le_add hgraphprob hconstraint_fiber
  have hgoodprob :
      (99 / 100 : ℝ) ≤
        (μ.prod ν).prob (fun z => ¬ graphBad z.1 ∧ ¬ constraintBad z) := by
    have hnot := FDist.prob_not_eq_one_sub_prob (μ.prod ν)
      (fun z => graphBad z.1 ∨ (¬ graphBad z.1 ∧ constraintBad z))
    have hnot' :
        (μ.prod ν).prob (fun z => ¬ graphBad z.1 ∧ ¬ constraintBad z) =
          1 - (μ.prod ν).prob
            (fun z => graphBad z.1 ∨ (¬ graphBad z.1 ∧ constraintBad z)) := by
      calc
        (μ.prod ν).prob (fun z => ¬ graphBad z.1 ∧ ¬ constraintBad z) =
            (μ.prod ν).prob
              (fun z => ¬ (graphBad z.1 ∨ (¬ graphBad z.1 ∧ constraintBad z))) := by
          apply FDist.prob_congr
          intro z
          constructor
          · rintro ⟨hnotGraph, hnotConstraint⟩ hbad
            rcases hbad with hbadGraph | ⟨hnotGraph', hbadConstraint⟩
            · exact hnotGraph hbadGraph
            · exact hnotConstraint hbadConstraint
          · intro hbad
            by_cases hnotGraph : ¬ graphBad z.1
            · refine ⟨hnotGraph, ?_⟩
              intro hbadConstraint
              exact hbad (Or.inr ⟨hnotGraph, hbadConstraint⟩)
            · exact (hbad (Or.inl (not_not.mp hnotGraph))).elim
        _ = _ := hnot
    rw [hnot']
    have hbad := hbad_total.trans hbudget
    linarith
  have hgood_to_target : ∀ z : Ω × Table,
      (¬ graphBad z.1 ∧ ¬ constraintBad z) →
        (game z).IsBiregular d ∧
          (game z).parallelEdgeCount ≤ 200 * d ^ (2 : ℕ) ∧
          (game z).HasMixing δ η d ∧
          (game z).value ≤ (β : ℝ) + η ∧
          (β : ℝ) - η ≤ (game z).value ∧
          (game z).IsFortified δ (2 * η) := by
    intro z hz
    rcases hz with ⟨hgraphnot, hconstraintnot⟩
    have hparallelnot : ¬ parallelBad z.1 := by
      intro hbad
      exact hgraphnot (Or.inl hbad)
    have hparallel_true :
        (matchingGame hd ht z.1 trueAccept).parallelEdgeCount ≤
          200 * d ^ (2 : ℕ) := by
      apply Nat.le_of_not_gt
      simpa [parallelBad] using hparallelnot
    have hparallel_game : (game z).parallelEdgeCount =
        (matchingGame hd ht z.1 trueAccept).parallelEdgeCount := by
      unfold game randomCspGame parallelEdgeCount
      rfl
    have hmix : (game z).HasMixing δ η d := by
      unfold HasMixing
      intro S T hlarge
      rcases hlarge with ⟨hS, hT⟩
      have hnotdensity : ¬ rectangleDensityBad η δ S T z.1 := by
        intro hbad
        exact hgraphnot (Or.inr ⟨(S, T), hbad⟩)
      have hdev :
          |matchingZIncidenceCount (S.product T) z.1 /
              ((S.card : ℝ) * (T.card : ℝ)) - (d : ℝ) / (t : ℝ)| ≤
            η * (d : ℝ) / (t : ℝ) := by
        apply le_of_not_gt
        intro hbad
        have hS' : δ * (t : ℝ) ≤ (S.card : ℝ) := by
          simpa using hS
        have hT' : δ * (t : ℝ) ≤ (T.card : ℝ) := by
          simpa using hT
        exact hnotdensity ⟨hS', hT', hbad⟩
      have hcarrierNat :=
        matchingRectangleCarrier_card_eq_incidenceCountNat z.1 S T
      have hcount_card :
          matchingZIncidenceCount (S.product T) z.1 =
            ((matchingRectangleCarrier z.1 S T).card : ℝ) := by
        rw [matchingZIncidenceCount_eq_nat, ← hcarrierNat]
      have hrect :
          ((game z).rectangleEdgeCount S T : ℝ) =
            (matchingRectangleCarrier z.1 S T).card := by
        unfold game randomCspGame rectangleEdgeCount
        have hcarrier :
            (Finset.univ.filter
                ((matchingGame hd ht z.1 (fun e a b => z.2 (e, (a, b)) = true)).rectangleEvent S T)) =
              matchingRectangleCarrier z.1 S T := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, rectangleEvent,
            matchingGame_left, matchingGame_right, matchingRectangleCarrier]
        rw [hcarrier]
      rw [← hrect] at hcount_card
      rw [hcount_card] at hdev
      simpa using hdev
    have hconstraintgood : ∀ q :
        {q : rectangleAssignmentIndex t Alphabet Alphabet //
          rectangleAssignmentQualifies δ q},
        ¬ matchingRectangleConstraintBadTwoSided z.1 (β : ℝ) η δ z.2 q := by
      intro q hbad
      exact hconstraintnot ⟨q, hbad⟩
    have hdet := matchingConstraintTable_good_game
      (Alphabet := Alphabet) hd ht z.1 β η δ hδ1 z.2 hconstraintgood
    have hdet' :
        (game z).value ≤ (β : ℝ) + η ∧
          (β : ℝ) - η ≤ (game z).value ∧
          (game z).IsFortified δ (2 * η) := by
      simpa [game, randomCspGame] using hdet
    have hregular : (game z).IsBiregular d := by
      simpa [game, randomCspGame] using
        (matchingGame_isBiregular hd ht z.1
          (fun e a b => z.2 (e, (a, b)) = true))
    refine ⟨hregular, ?_, hmix, hdet'.1, hdet'.2.1, hdet'.2.2⟩
    exact hparallel_game ▸ hparallel_true
  have htargetprob := FDist.prob_mono (μ.prod ν) hgood_to_target
  have hfinal : (99 / 100 : ℝ) ≤
      (μ.prod ν).prob (fun z =>
        (game z).IsBiregular d ∧
          (game z).parallelEdgeCount ≤ 200 * d ^ (2 : ℕ) ∧
          (game z).HasMixing δ η d ∧
          (game z).value ≤ (β : ℝ) + η ∧
          (β : ℝ) - η ≤ (game z).value ∧
          (game z).IsFortified δ (2 * η)) :=
    hgoodprob.trans htargetprob
  simpa [game, randomCspGame, μ, ν, Ω, Table, P] using hfinal

/-- The finite exponential budget behind the sufficiently-large-`t` argument of Lemma D.1. -/
theorem _root_.Games.EdgeGame.random_csp_tail_budget_of_threshold
    {a : ℝ} {t : ℕ}
    (ha : 2 * Real.log 2 < a)
    (htgap : Real.log 800 / (a - 2 * Real.log 2) ≤ (t : ℝ))
    (httwo : Real.log 800 / 2 ≤ (t : ℝ)) :
    (1 / 200 : ℝ) +
        2 * (2 : ℝ) ^ (2 * t) * Real.exp (-a * (t : ℝ)) +
          2 * Real.exp (-2 * (t : ℝ)) ≤
      1 / 100 := by
  have hgap : 0 < a - 2 * Real.log 2 := by
    linarith
  have hpow2 :
      (2 : ℝ) ^ (2 * t) = Real.exp ((2 * (t : ℝ)) * Real.log 2) := by
    calc
      (2 : ℝ) ^ (2 * t) = (2 : ℝ) ^ ((2 * t : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
      _ = Real.exp (Real.log 2 * ((2 * t : ℕ) : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
      _ = Real.exp ((2 * (t : ℝ)) * Real.log 2) := by
        congr 1
        norm_num
        ring
  have hmulgap : Real.log 800 ≤ (t : ℝ) * (a - 2 * Real.log 2) :=
    (div_le_iff₀ hgap).mp htgap
  have hexpgap :
      Real.exp (-(a - 2 * Real.log 2) * (t : ℝ)) ≤
        Real.exp (-Real.log 800) := by
    apply Real.exp_le_exp.mpr
    nlinarith [hmulgap]
  have hexp800 : Real.exp (-Real.log 800) = (1 / 800 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hterm1 :
      2 * (2 : ℝ) ^ (2 * t) * Real.exp (-a * (t : ℝ)) ≤
        (1 / 400 : ℝ) := by
    calc
      2 * (2 : ℝ) ^ (2 * t) * Real.exp (-a * (t : ℝ)) =
          2 * (Real.exp ((2 * (t : ℝ)) * Real.log 2) *
            Real.exp (-a * (t : ℝ))) := by
        rw [hpow2]
        ring
      _ = 2 * Real.exp (-(a - 2 * Real.log 2) * (t : ℝ)) := by
        rw [← Real.exp_add]
        congr 2
        ring
      _ ≤ 2 * Real.exp (-Real.log 800) :=
        mul_le_mul_of_nonneg_left hexpgap (by norm_num)
      _ = (1 / 400 : ℝ) := by rw [hexp800]; norm_num
  have hmultwo : Real.log 800 ≤ 2 * (t : ℝ) := by
    linarith [httwo]
  have hexptwo :
      Real.exp (-2 * (t : ℝ)) ≤ Real.exp (-Real.log 800) := by
    apply Real.exp_le_exp.mpr
    nlinarith [hmultwo]
  have hterm2 :
      2 * Real.exp (-2 * (t : ℝ)) ≤ (1 / 400 : ℝ) := by
    calc
      2 * Real.exp (-2 * (t : ℝ)) ≤ 2 * Real.exp (-Real.log 800) :=
        mul_le_mul_of_nonneg_left hexptwo (by norm_num)
      _ = (1 / 400 : ℝ) := by rw [hexp800]; norm_num
  calc
    (1 / 200 : ℝ) +
        2 * (2 : ℝ) ^ (2 * t) * Real.exp (-a * (t : ℝ)) +
          2 * Real.exp (-2 * (t : ℝ)) ≤
      (1 / 200 : ℝ) + 1 / 400 + 1 / 400 := by
        linarith
    _ = (1 / 100 : ℝ) := by norm_num

set_option maxHeartbeats 5000000 in
/-- Lemma D.1 with the implicit large-`t` condition of the paper made explicit as a threshold
on `t`. -/
theorem _root_.Games.EdgeGame.random_csp_of_tail_threshold
    {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    (β : NNReal) (hβ : β ≤ 1) (η δ : ℝ)
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hdlog : 4 * (1 + Real.log (Fintype.card Alphabet : ℝ)) /
        (η ^ (2 : ℕ) * δ ^ (2 : ℕ)) < (d : ℝ))
    (hgap : 2 * Real.log 2 < η ^ (2 : ℕ) * δ ^ (4 : ℕ) * (d : ℝ) / 8)
    (htgap : Real.log 800 /
        (η ^ (2 : ℕ) * δ ^ (4 : ℕ) * (d : ℝ) / 8 - 2 * Real.log 2) ≤ (t : ℝ))
    (httwo : Real.log 800 / 2 ≤ (t : ℝ)) :
    ((FDist.uniform (Fin d → Equiv.Perm (Fin t))).prod
        (randomConstraintTable β hβ)).prob
        (fun z =>
          let G : EdgeGame (Fin t) (Fin t) Alphabet Alphabet (Fin d × Fin t) :=
            matchingGame hd ht z.1
            (fun e a b => z.2 (e, (a, b)) = true)
          G.IsBiregular d ∧
            G.parallelEdgeCount ≤ 200 * d ^ (2 : ℕ) ∧
            G.HasMixing δ η d ∧
            G.value ≤ (β : ℝ) + η ∧
            (β : ℝ) - η ≤ G.value ∧
            G.IsFortified δ (2 * η)) ≥
      (99 / 100 : ℝ) := by
  apply random_csp hd ht β hβ η δ hη hηhalf hδ hδ1 hdlog
  have htail := random_csp_tail_budget_of_threshold
    (a := η ^ (2 : ℕ) * δ ^ (4 : ℕ) * (d : ℝ) / 8) (t := t)
    hgap htgap httwo
  convert htail using 1; ring_nf

lemma _root_.Games.EdgeGame.matchingZIncidenceCountNat_sub_simple_le_parallel {d t : ℕ}
    (hd : 0 < d) (ht : 0 < t)
    (Z : Finset (Fin t × Fin t)) (perms : Fin d → Equiv.Perm (Fin t)) :
      matchingZIncidenceCountNat Z perms - matchingSimpleZCount Z perms ≤
      (matchingGame hd ht perms
        (fun _ : Fin d × Fin t => fun _ : Unit => fun _ : Unit => True)).parallelEdgeCount := by
  classical
  let : Nonempty (Fin d × Fin t) :=
    ⟨(⟨0, hd⟩, ⟨0, ht⟩)⟩
  let G : EdgeGame (Fin t) (Fin t) Unit Unit (Fin d × Fin t) :=
    matchingGame hd ht perms
      (fun _ : Fin d × Fin t => fun _ : Unit => fun _ : Unit => True)
  let f : (Fin d × Fin t) → (Fin t × Fin t) :=
    fun e => (e.2, perms e.1 e.2)
  let A : Finset (Fin d × Fin t) :=
    Finset.univ.filter (fun e => f e ∈ Z)
  let R : Finset (Fin d × Fin t) :=
    G.simpleRepresentativeCarrier.filter (fun e => f e ∈ Z)
  let D : Finset (Fin d × Fin t) :=
    (Finset.univ : Finset (Fin d × Fin t)) \ G.simpleRepresentativeCarrier
  have hRsubA : R ⊆ A := by
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
  have hAdiff : A.card - R.card = (A \ R).card := by
    rw [Finset.card_sdiff_of_subset hRsubA]
  have hAdiff_le : (A \ R).card ≤ D.card := by
    apply Finset.card_le_card
    intro e he
    have heA := (Finset.mem_sdiff.mp he).1
    have heR := (Finset.mem_sdiff.mp he).2
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro heS
    exact heR (Finset.mem_filter.mpr ⟨heS, (Finset.mem_filter.mp heA).2⟩)
  have hDcard : D.card = G.parallelEdgeCount := by
    dsimp [D, parallelEdgeCount]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      G.simpleRepresentativeCarrier_card]
    rfl
  have hvisible : G.visiblePairImage = Finset.univ.image f := by
    ext p
    simp only [G, visiblePairImage, f, Finset.mem_image, Finset.mem_univ, true_and,
      matchingGame_left, matchingGame_right]
  have hsimple : R.card = matchingSimpleZCount Z perms := by
    have hcard : R.card =
        (G.visiblePairImage.filter (fun p => p ∈ Z)).card := by
      apply Finset.card_bij (fun e _ => f e)
      · intro e he
        apply Finset.mem_filter.mpr
        refine ⟨?_, (Finset.mem_filter.mp he).2⟩
        simp only [G, visiblePairImage, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨e, rfl⟩
      · intro e₁ he₁ e₂ he₂ heq
        exact G.simpleRepresentativeCarrier_pair_injective
          (Finset.mem_filter.mp he₁).1 (Finset.mem_filter.mp he₂).1 heq
      · intro p hp
        have hp' : p ∈ G.visiblePairImage := (Finset.mem_filter.mp hp).1
        have hspec := G.visiblePairRepresentative_spec hp'
        have hfrep : f (G.visiblePairRepresentative p) = p := by
          simpa only [f, G, matchingGame_left, matchingGame_right] using hspec
        have hrep : G.visiblePairRepresentative p ∈ G.simpleRepresentativeCarrier := by
          simp only [G, simpleRepresentativeCarrier, Finset.mem_image]
          exact ⟨p, hp', rfl⟩
        refine ⟨G.visiblePairRepresentative p, ?_, hfrep⟩
        refine Finset.mem_filter.mpr ⟨hrep, ?_⟩
        rw [hfrep]
        exact (Finset.mem_filter.mp hp).2
    rw [hvisible] at hcard
    exact hcard
  have hinc : A.card = matchingZIncidenceCountNat Z perms := by
    rfl
  rw [← hsimple, ← hinc, hAdiff]
  exact hAdiff_le.trans_eq hDcard

/-- The simple-edge version of Corollary D.4, with the collision correction explicit. -/
lemma _root_.Games.EdgeGame.edge_density_simple {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    (delta rho : ℝ) (hdelta : 0 < delta) (hrho : 0 < rho)
    (hside : 400 * (d : ℝ) ≤ rho * delta ^ (2 : ℕ) * (t : ℝ)) :
    Probability.eventProb (fun perms : Fin d → Equiv.Perm (Fin t) =>
      ∃ ST : Finset (Fin t) × Finset (Fin t),
        rectangleSimpleDensityBad rho delta ST.1 ST.2 perms) ≤
      2 * (2 : ℝ) ^ (2 * t) *
        Real.exp (-((rho / 2) ^ (2 : ℕ)) * delta ^ (4 : ℕ) *
          (d : ℝ) * (t : ℝ) / 8) + (1 / 200 : ℝ) := by
  let accept : (Fin d × Fin t) → Unit → Unit → Prop :=
    fun _ _ _ => True
  let collisionBad : (Fin d → Equiv.Perm (Fin t)) → Prop := fun perms =>
    (200 * d ^ (2 : ℕ) : ℕ) <
      (matchingGame (A := Unit) (B := Unit) hd ht perms accept).parallelEdgeCount
  let incidenceBad : (Fin d → Equiv.Perm (Fin t)) → Prop := fun perms =>
    ∃ ST : Finset (Fin t) × Finset (Fin t),
      rectangleIncidenceBad (rho / 2) delta ST.1 ST.2 perms
  let simpleBad : (Fin d → Equiv.Perm (Fin t)) → Prop := fun perms =>
    ∃ ST : Finset (Fin t) × Finset (Fin t),
      rectangleSimpleDensityBad rho delta ST.1 ST.2 perms
  have hcover : ∀ perms, simpleBad perms → incidenceBad perms ∨ collisionBad perms := by
    intro perms hbad
    rcases hbad with ⟨ST, hS, hT, hsimple⟩
    by_cases hcollision : collisionBad perms
    · exact Or.inr hcollision
    · left
      refine ⟨ST, hS, hT, ?_⟩
      have hδt : 0 < delta * (t : ℝ) := mul_pos hdelta (by exact_mod_cast ht)
      have hs : 0 < (ST.1.card : ℝ) := lt_of_lt_of_le hδt hS
      have hTpos : 0 < (ST.2.card : ℝ) := lt_of_lt_of_le hδt hT
      have hst : 0 < (ST.1.card : ℝ) * (ST.2.card : ℝ) := mul_pos hs hTpos
      have hcard : (ST.1.product ST.2).card = ST.1.card * ST.2.card :=
        Finset.card_product _ _
      have hsimple_count :
          rho * (((ST.1.card : ℝ) * (ST.2.card : ℝ)) / (t : ℝ)) * (d : ℝ) <
            |(matchingSimpleZCount (ST.1.product ST.2) perms : ℝ) -
              (d : ℝ) * ((ST.1.card : ℝ) * (ST.2.card : ℝ)) / (t : ℝ)| := by
        have hmul := mul_lt_mul_of_pos_left hsimple hst
        calc
          rho * (((ST.1.card : ℝ) * (ST.2.card : ℝ)) / (t : ℝ)) * (d : ℝ) =
              (ST.1.card : ℝ) * (ST.2.card : ℝ) * (rho * (d : ℝ) / (t : ℝ)) := by
                ring
          _ < (ST.1.card : ℝ) * (ST.2.card : ℝ) *
              |(matchingSimpleZCount (ST.1.product ST.2) perms : ℝ) /
                ((ST.1.card : ℝ) * (ST.2.card : ℝ)) - (d : ℝ) / (t : ℝ)| := hmul
          _ = |(matchingSimpleZCount (ST.1.product ST.2) perms : ℝ) -
              (d : ℝ) * ((ST.1.card : ℝ) * (ST.2.card : ℝ)) / (t : ℝ)| := by
                have hidentity :
                    (ST.1.card : ℝ) * (ST.2.card : ℝ) *
                        ((matchingSimpleZCount (ST.1.product ST.2) perms : ℝ) /
                          ((ST.1.card : ℝ) * (ST.2.card : ℝ)) - (d : ℝ) / (t : ℝ)) =
                      (matchingSimpleZCount (ST.1.product ST.2) perms : ℝ) -
                        (d : ℝ) * ((ST.1.card : ℝ) * (ST.2.card : ℝ)) / (t : ℝ) := by
                  field_simp [ne_of_gt hs, ne_of_gt hTpos, ne_of_gt
                    (show (0 : ℝ) < (t : ℝ) by exact_mod_cast ht)]
                rw [← hidentity, abs_mul, abs_of_pos hst]
      have hsimple_le_inc :
          matchingSimpleZCount (ST.1.product ST.2) perms ≤
            matchingZIncidenceCountNat (ST.1.product ST.2) perms := by
        unfold matchingSimpleZCount matchingZIncidenceCountNat
        rw [Finset.filter_image]
        exact Finset.card_image_le
      have hdiff_nat := matchingZIncidenceCountNat_sub_simple_le_parallel
        hd ht (ST.1.product ST.2) perms
      have hdiff_real :
          (matchingZIncidenceCountNat (ST.1.product ST.2) perms : ℝ) -
              (matchingSimpleZCount (ST.1.product ST.2) perms : ℝ) ≤
            ((matchingGame (A := Unit) (B := Unit) hd ht perms accept).parallelEdgeCount : ℝ) := by
        rw [← Nat.cast_sub hsimple_le_inc]
        simpa [accept] using (show
          (matchingZIncidenceCountNat (ST.1.product ST.2) perms -
              matchingSimpleZCount (ST.1.product ST.2) perms : ℕ) ≤
            (matchingGame (A := Unit) (B := Unit) hd ht perms accept).parallelEdgeCount from hdiff_nat)
      have hpar_le :
          ((matchingGame (A := Unit) (B := Unit) hd ht perms accept).parallelEdgeCount : ℝ) ≤
            (rho / 2) *
              ((ST.1.product ST.2).card : ℝ) / (t : ℝ) * (d : ℝ) := by
        have hpar_nat : (matchingGame (A := Unit) (B := Unit) hd ht perms accept).parallelEdgeCount ≤
            200 * d ^ (2 : ℕ) := Nat.le_of_not_gt hcollision
        have hpar_real :
            ((matchingGame (A := Unit) (B := Unit) hd ht perms accept).parallelEdgeCount : ℝ) ≤
              (200 * d ^ (2 : ℕ) : ℕ) := by exact_mod_cast hpar_nat
        have harea :
            delta ^ (2 : ℕ) ≤
              (((ST.1.product ST.2).card : ℝ) / (t : ℝ) ^ (2 : ℕ)) := by
          rw [hcard]
          have hprod :
              (delta * (t : ℝ)) * (delta * (t : ℝ)) ≤
                (ST.1.card : ℝ) * (ST.2.card : ℝ) := by
            exact mul_le_mul hS hT (by positivity) (by positivity)
          apply (le_div_iff₀ (by positivity : (0 : ℝ) < (t : ℝ) ^ (2 : ℕ))).2
          norm_num [Nat.cast_mul] at hprod ⊢
          nlinarith [hprod]
        have hside' :
            (200 : ℝ) * (d : ℝ) ^ (2 : ℕ) ≤
              (rho / 2) * delta ^ (2 : ℕ) * (d : ℝ) * (t : ℝ) := by
          nlinarith [hside]
        have harea' :
            (rho / 2) * delta ^ (2 : ℕ) * (d : ℝ) * (t : ℝ) ≤
              (rho / 2) *
                (((ST.1.product ST.2).card : ℝ) / (t : ℝ) ^ (2 : ℕ)) *
                (d : ℝ) * (t : ℝ) := by
          gcongr
        calc
          ((matchingGame (A := Unit) (B := Unit) hd ht perms accept).parallelEdgeCount : ℝ) ≤
              (200 * d ^ (2 : ℕ) : ℕ) := hpar_real
          _ = (200 : ℝ) * (d : ℝ) ^ (2 : ℕ) := by norm_num
          _ ≤ (rho / 2) * delta ^ (2 : ℕ) * (d : ℝ) * (t : ℝ) := hside'
          _ ≤ (rho / 2) *
                (((ST.1.product ST.2).card : ℝ) / (t : ℝ) ^ (2 : ℕ)) *
                (d : ℝ) * (t : ℝ) := harea'
          _ = (rho / 2) * ((ST.1.product ST.2).card : ℝ) / (t : ℝ) *
                (d : ℝ) := by
                field_simp [ne_of_gt (show (0 : ℝ) < (t : ℝ) by exact_mod_cast ht)]
      have htriangle :
          |(matchingSimpleZCount (ST.1.product ST.2) perms : ℝ) -
              (d : ℝ) * ((ST.1.product ST.2).card : ℝ) / (t : ℝ)| ≤
            |(matchingZIncidenceCountNat (ST.1.product ST.2) perms : ℝ) -
                (d : ℝ) * ((ST.1.product ST.2).card : ℝ) / (t : ℝ)| +
              |(matchingZIncidenceCountNat (ST.1.product ST.2) perms : ℝ) -
                (matchingSimpleZCount (ST.1.product ST.2) perms : ℝ)| := by
        calc
          |(matchingSimpleZCount (ST.1.product ST.2) perms : ℝ) -
              (d : ℝ) * ((ST.1.product ST.2).card : ℝ) / (t : ℝ)| ≤
              |(matchingSimpleZCount (ST.1.product ST.2) perms : ℝ) -
                  (matchingZIncidenceCountNat (ST.1.product ST.2) perms : ℝ)| +
                |(matchingZIncidenceCountNat (ST.1.product ST.2) perms : ℝ) -
                  (d : ℝ) * ((ST.1.product ST.2).card : ℝ) / (t : ℝ)| :=
            abs_sub_le _ _ _
          _ = |(matchingZIncidenceCountNat (ST.1.product ST.2) perms : ℝ) -
                (d : ℝ) * ((ST.1.product ST.2).card : ℝ) / (t : ℝ)| +
              |(matchingZIncidenceCountNat (ST.1.product ST.2) perms : ℝ) -
                (matchingSimpleZCount (ST.1.product ST.2) perms : ℝ)| := by
            rw [abs_sub_comm
              (matchingSimpleZCount (ST.1.product ST.2) perms : ℝ)
              (matchingZIncidenceCountNat (ST.1.product ST.2) perms : ℝ)]
            ring
      have hdiff_abs :
          |(matchingZIncidenceCountNat (ST.1.product ST.2) perms : ℝ) -
                (matchingSimpleZCount (ST.1.product ST.2) perms : ℝ)| ≤
            (rho / 2) * ((ST.1.product ST.2).card : ℝ) / (t : ℝ) * (d : ℝ) := by
        rw [abs_of_nonneg]
        · exact hdiff_real.trans hpar_le
        · exact sub_nonneg.mpr (by exact_mod_cast hsimple_le_inc)
      have hinc_bad :
          (rho / 2) * (((ST.1.product ST.2).card : ℝ) / (t : ℝ)) * (d : ℝ) <
            |(matchingZIncidenceCountNat (ST.1.product ST.2) perms : ℝ) -
              (d : ℝ) * ((ST.1.product ST.2).card : ℝ) / (t : ℝ)| := by
        have hdiff_abs' :
            |(matchingZIncidenceCountNat (ST.1.product ST.2) perms : ℝ) -
                  (matchingSimpleZCount (ST.1.product ST.2) perms : ℝ)| ≤
              (rho / 2) * (((ST.1.product ST.2).card : ℝ) / (t : ℝ)) *
                (d : ℝ) := by
          simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiff_abs
        have hsimple_count' :
            rho * (((ST.1.product ST.2).card : ℝ) / (t : ℝ)) * (d : ℝ) <
              |(matchingSimpleZCount (ST.1.product ST.2) perms : ℝ) -
                (d : ℝ) * ((ST.1.product ST.2).card : ℝ) / (t : ℝ)| := by
          simpa [hcard, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hsimple_count
        have hscale :
            rho * (((ST.1.product ST.2).card : ℝ) / (t : ℝ)) * (d : ℝ) =
              2 * ((rho / 2) * (((ST.1.product ST.2).card : ℝ) / (t : ℝ)) *
                (d : ℝ)) := by ring
        have hupper :
            |(matchingSimpleZCount (ST.1.product ST.2) perms : ℝ) -
                (d : ℝ) * ((ST.1.product ST.2).card : ℝ) / (t : ℝ)| ≤
              |(matchingZIncidenceCountNat (ST.1.product ST.2) perms : ℝ) -
                  (d : ℝ) * ((ST.1.product ST.2).card : ℝ) / (t : ℝ)| +
            (rho / 2) * (((ST.1.product ST.2).card : ℝ) / (t : ℝ)) *
                  (d : ℝ) := by
          exact htriangle.trans (add_le_add
            (le_refl
              |(matchingZIncidenceCountNat (ST.1.product ST.2) perms : ℝ) -
                  (d : ℝ) * ((ST.1.product ST.2).card : ℝ) / (t : ℝ)|)
            hdiff_abs')
        have hfull_lt :
            2 * ((rho / 2) * (((ST.1.product ST.2).card : ℝ) / (t : ℝ)) *
              (d : ℝ)) <
              |(matchingSimpleZCount (ST.1.product ST.2) perms : ℝ) -
                (d : ℝ) * ((ST.1.product ST.2).card : ℝ) / (t : ℝ)| := by
          rw [← hscale]
          exact hsimple_count'
        nlinarith [hfull_lt, hupper]
      have hbridge := matchingZIncidenceCount_eq_nat
        (ST.1.product ST.2) perms
      rw [hbridge]
      exact hinc_bad
  have hinc_prob := edge_density_incidence hd ht delta (rho / 2) hdelta (by positivity)
  have hcollision_prob := few_parallel_edges hd ht accept
  have hunion := Probability.eventProb_union3_le
    (Bad := simpleBad) (A := incidenceBad) (B := collisionBad) (C := fun _ => False)
    (by
      intro perms h
      rcases hcover perms h with hi | hc
      · exact Or.inl hi
      · exact Or.inr (Or.inl hc))
  change Probability.eventProb simpleBad ≤ _
  calc
    Probability.eventProb simpleBad ≤ Probability.eventProb incidenceBad + Probability.eventProb collisionBad := by
      calc
        Probability.eventProb simpleBad ≤ Probability.eventProb incidenceBad +
            Probability.eventProb collisionBad + Probability.eventProb (fun _ => False) := hunion
        _ = Probability.eventProb incidenceBad + Probability.eventProb collisionBad := by
          rw [Probability.eventProb_false, add_zero]
    _ ≤ 2 * (2 : ℝ) ^ (2 * t) *
          Real.exp (-((rho / 2) ^ (2 : ℕ)) * delta ^ (4 : ℕ) *
            (d : ℝ) * (t : ℝ) / 8) + (1 / 200 : ℝ) := by
      have hinc_prob' : Probability.eventProb incidenceBad ≤
          2 * (2 : ℝ) ^ (2 * t) *
            Real.exp (-((rho / 2) ^ (2 : ℕ)) * delta ^ (4 : ℕ) *
              (d : ℝ) * (t : ℝ) / 8) := by
        simpa [incidenceBad] using hinc_prob
      have hcoll_prob' : Probability.eventProb collisionBad ≤ (1 / 200 : ℝ) :=
        le_of_lt (by simpa [collisionBad] using hcollision_prob)
      linarith

/-- The parallel-edge fraction used in the MRY theorem. -/
def _root_.Games.EdgeGame.parallelEdgeFraction (G : EdgeGame X Y A B E) : ℝ :=
  (G.parallelEdgeCount : ℝ) / (Fintype.card E : ℝ)

theorem _root_.Games.EdgeGame.parallel_left_bad_edge_count
    {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (s : Fin k)
    {i : Fin k} (emb : CoordinateEmbedding R i) (d : ℕ) (z ε : ℝ)
    (hreg : G.IsBiregular d) (hMarg : HasUniformMarginals R)
    (hz : (Fintype.card E' : ℝ) / (Fintype.card E : ℝ) = z)
    (W : Finset E')
    (hWsub : W ⊆ G.simpleRepresentativeCarrier.image emb.lift)
    (hclose :
      ((G.simpleRepresentativeCarrier.image emb.lift \ W).card : ℝ) ≤
        ε * (Fintype.card E : ℝ)) :
    ((W.filter (fun h => R.H.left h s ∈ leftBad R s emb z)).card : ℝ) ≤
      ε * (Fintype.card E : ℝ) + (G.parallelEdgeCount : ℝ) := by
  let S : Finset E := G.simpleRepresentativeCarrier
  let Hat : Finset E' := S.image emb.lift
  let D : Finset E := (Finset.univ : Finset E) \ S
  let qH : E' → X := fun h => R.H.left h s
  let qE : E → X := fun e => emb.left (G.left e) s
  let Bad : Finset X := leftBad R s emb z
  have hWsub' : W ⊆ Hat := by
    simpa [Hat, S] using hWsub
  have hclose' : ((Hat \ W).card : ℝ) ≤ ε * (Fintype.card E : ℝ) := by
    simpa [Hat, S] using hclose
  have hDcard : D.card = G.parallelEdgeCount := by
    simpa [D, S, parallelEdgeCount] using G.simpleRepresentativeCarrier_removed_card
  have hD : (D.card : ℝ) ≤ (G.parallelEdgeCount : ℝ) := by
    rw [hDcard]
  have hbase : ∀ x : X,
      ((Finset.univ.filter (fun e => qE e = x)).card : ℝ) =
        (leftWeight R s emb x : ℝ) * d := by
    intro x
    let P : E → Prop := fun e => qE e = x
    let Dom := Σ v : {v : X // emb.left v s = x}, {e : E // G.left e = v.1}
    let Cod := {e : E // qE e = x}
    let ecard : Dom ≃ Cod :=
      { toFun := fun z => ⟨z.2.1, by simpa [qE, z.2.2] using z.1.2⟩
        invFun := fun z => ⟨⟨G.left z.1, z.2⟩, ⟨z.1, rfl⟩⟩
        left_inv := by
          intro z
          cases z with
          | mk v e =>
              cases v with
              | mk v hv =>
                  cases e with
                  | mk e he =>
                      cases he
                      rfl
        right_inv := by
          intro z
          cases z with
          | mk e he =>
              apply Subtype.ext
              rfl }
    have hcard_cod : Fintype.card Cod = (Finset.univ.filter P).card := by
      simpa [Cod, P, qE] using
        (Fintype.card_of_subtype (s := Finset.univ.filter P)
          (p := fun e : E => qE e = x) (fun e => by simp [P]))
    have hcard_dom : Fintype.card Dom = leftWeight R s emb x * d := by
      simp only [Dom, Fintype.card_sigma]
      calc
        (∑ v : {v : X // emb.left v s = x},
            Fintype.card {e : E // G.left e = v.1}) =
            ∑ v : {v : X // emb.left v s = x}, G.leftDegree v.1 := by
          apply Finset.sum_congr rfl
          intro v hv
          have hcard : Fintype.card {e : E // G.left e = v.1} =
              G.leftDegree v.1 := by
            unfold leftDegree
            apply Fintype.card_of_subtype
            intro e
            simp
          exact hcard
        _ = ∑ v : {v : X // emb.left v s = x}, d := by
          apply Finset.sum_congr rfl
          intro v hv
          exact hreg.1 v.1
        _ = leftWeight R s emb x * d := by
          have hweight :
              Fintype.card {v : X // emb.left v s = x} = leftWeight R s emb x := by
            simpa [leftWeight] using
              (Fintype.card_of_subtype (s := Finset.univ.filter
                (fun v : X => emb.left v s = x)) (fun v => by simp))
          rw [← hweight]
          simp
    calc
      ((Finset.univ.filter (fun e => qE e = x)).card : ℝ) =
          (Fintype.card Cod : ℝ) := by rw [hcard_cod]
      _ = (Fintype.card Dom : ℝ) := by rw [Fintype.card_congr ecard]
      _ = (leftWeight R s emb x : ℝ) * d := by exact_mod_cast hcard_dom
  have hselected : ∀ x : X,
      ((Hat.filter (fun h => qH h = x)).card : ℝ) =
        ((S.filter (fun e => qE e = x)).card : ℝ) := by
    intro x
    have hfilter :
        Hat.filter (fun h => qH h = x) =
          (S.filter (fun e => qE e = x)).image emb.lift := by
      ext h
      constructor
      · intro hh
        have hh' := Finset.mem_filter.mp hh
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hh'.1
        apply Finset.mem_image.mpr
        refine ⟨e, ?_, rfl⟩
        apply Finset.mem_filter.mpr
        refine ⟨he, ?_⟩
        change emb.left (G.left e) s = x
        calc
          emb.left (G.left e) s = R.H.left (emb.lift e) s := by rw [emb.lift_left]
          _ = x := hh'.2
      · intro hh
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hh
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_image.mpr ⟨e, (Finset.mem_filter.mp he).1, rfl⟩, ?_⟩
        change R.H.left (emb.lift e) s = x
        rw [emb.lift_left]
        exact (Finset.mem_filter.mp he).2
    rw [hfilter]
    have hS : S.filter (fun e => qE e = x) ⊆ G.simpleRepresentativeCarrier := by
      intro e he
      exact (Finset.mem_filter.mp he).1
    have hcard := G.simpleRepresentativeCarrier_lift_card R i emb
      (S.filter (fun e => qE e = x)) hS
    exact_mod_cast hcard
  have hfullH : ∀ x : X,
      ((Finset.univ.filter (fun h => qH h = x)).card : ℝ) = z * d := by
    intro x
    have hratio := repeated_left_coordinate_count_ratio_of_regular R hMarg s x d hreg
    have hEpos : 0 < (Fintype.card E : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
    have hE'pos : 0 < (Fintype.card E' : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
    calc
      ((Finset.univ.filter (fun h => qH h = x)).card : ℝ) =
          (((Finset.univ.filter (fun h => qH h = x)).card : ℝ) /
            (Fintype.card E' : ℝ)) * (Fintype.card E' : ℝ) := by
              field_simp
      _ = ((d : ℝ) / (Fintype.card E : ℝ)) * (Fintype.card E' : ℝ) := by
              rw [hratio]
      _ = ((Fintype.card E' : ℝ) / (Fintype.card E : ℝ)) * d := by ring
      _ = z * d := by rw [hz]
  have hupper : ∀ x ∈ Bad,
      ((W.filter (fun h => qH h = x)).card : ℝ) ≤ z * d := by
    intro x hx
    have hsub' : W.filter (fun h => qH h = x) ⊆
        Finset.univ.filter (fun h => qH h = x) := by
      intro h hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hh).2⟩
    have hcard := Finset.card_le_card hsub'
    calc
      ((W.filter (fun h => qH h = x)).card : ℝ) ≤
          ((Finset.univ.filter (fun h => qH h = x)).card : ℝ) := by
            exact_mod_cast hcard
      _ = z * d := hfullH x
  have hbase_split : ∀ x : X,
      ((S.filter (fun e => qE e = x)).card : ℝ) +
          ((D.filter (fun e => qE e = x)).card : ℝ) =
        ((Finset.univ.filter (fun e => qE e = x)).card : ℝ) := by
    intro x
    have hdiff :
        D.filter (fun e => qE e = x) =
          (Finset.univ.filter (fun e => qE e = x)) \
            (S.filter (fun e => qE e = x)) := by
      ext e
      simp only [D, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ]
      tauto
    have hsub : S.filter (fun e => qE e = x) ⊆
        Finset.univ.filter (fun e => qE e = x) := by
      intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
    have hcard :
        (S.filter (fun e => qE e = x)).card +
            (D.filter (fun e => qE e = x)).card =
          (Finset.univ.filter (fun e => qE e = x)).card := by
      rw [hdiff, add_comm, Finset.card_sdiff_add_card]
      rw [Finset.union_eq_left.mpr hsub]
    exact_mod_cast hcard
  have hcharge : ∀ x ∈ Bad,
      z * d ≤
        (((Hat \ W).filter (fun h => qH h = x)).card : ℝ) +
          ((D.filter (fun e => qE e = x)).card : ℝ) := by
    intro x hx
    have hbad : 2 * z < (leftWeight R s emb x : ℝ) :=
      (Finset.mem_filter.mp hx).2
    have hweight : 2 * z * d ≤ (leftWeight R s emb x : ℝ) * d := by
      have := mul_le_mul_of_nonneg_right (le_of_lt hbad)
        (show 0 ≤ (d : ℝ) by positivity)
      nlinarith
    have hsplitHat :
        ((Hat \ W).filter (fun h => qH h = x)).card +
            (W.filter (fun h => qH h = x)).card =
          (Hat.filter (fun h => qH h = x)).card := by
      have hdiff :
          (Hat \ W).filter (fun h => qH h = x) =
            Hat.filter (fun h => qH h = x) \
              (W.filter (fun h => qH h = x)) := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        tauto
      have hsub : W.filter (fun h => qH h = x) ⊆
          Hat.filter (fun h => qH h = x) := by
        intro h hh
        exact Finset.mem_filter.mpr ⟨hWsub' (Finset.mem_filter.mp hh).1,
          (Finset.mem_filter.mp hh).2⟩
      rw [hdiff, Finset.card_sdiff_add_card]
      rw [Finset.union_eq_left.mpr hsub]
    have hsplitHat' :
        (((Hat \ W).filter (fun h => qH h = x)).card : ℝ) +
            ((W.filter (fun h => qH h = x)).card : ℝ) =
          ((Hat.filter (fun h => qH h = x)).card : ℝ) := by
      exact_mod_cast hsplitHat
    have hbase' := hbase x
    have hselected' := hselected x
    have hsplitBase := hbase_split x
    have hupper' := hupper x hx
    linarith
  have hremoved : (D.card : ℝ) ≤ (G.parallelEdgeCount : ℝ) := hD
  have hresult := bad_edge_count_of_fiber_charge_with_removed qH qE Hat W D Bad z d
    (ε * (Fintype.card E : ℝ)) (G.parallelEdgeCount : ℝ)
    hWsub' hcharge hupper hclose' hremoved
  simpa [qH, Bad] using hresult
theorem _root_.Games.EdgeGame.parallel_right_bad_edge_count
    {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (s : Fin k)
    {i : Fin k} (emb : CoordinateEmbedding R i) (d : ℕ) (z ε : ℝ)
    (hreg : G.IsBiregular d) (hMarg : HasUniformMarginals R)
    (hz : (Fintype.card E' : ℝ) / (Fintype.card E : ℝ) = z)
    (W : Finset E')
    (hWsub : W ⊆ G.simpleRepresentativeCarrier.image emb.lift)
    (hclose :
      ((G.simpleRepresentativeCarrier.image emb.lift \ W).card : ℝ) ≤
        ε * (Fintype.card E : ℝ)) :
    ((W.filter (fun h => R.H.right h s ∈ rightBad R s emb z)).card : ℝ) ≤
      ε * (Fintype.card E : ℝ) + (G.parallelEdgeCount : ℝ) := by
  let S : Finset E := G.simpleRepresentativeCarrier
  let Hat : Finset E' := S.image emb.lift
  let D : Finset E := (Finset.univ : Finset E) \ S
  let qH : E' → Y := fun h => R.H.right h s
  let qE : E → Y := fun e => emb.right (G.right e) s
  let Bad : Finset Y := rightBad R s emb z
  have hWsub' : W ⊆ Hat := by
    simpa [Hat, S] using hWsub
  have hclose' : ((Hat \ W).card : ℝ) ≤ ε * (Fintype.card E : ℝ) := by
    simpa [Hat, S] using hclose
  have hDcard : D.card = G.parallelEdgeCount := by
    simpa [D, S, parallelEdgeCount] using G.simpleRepresentativeCarrier_removed_card
  have hD : (D.card : ℝ) ≤ (G.parallelEdgeCount : ℝ) := by
    rw [hDcard]
  have hbase : ∀ y : Y,
      ((Finset.univ.filter (fun e => qE e = y)).card : ℝ) =
        (rightWeight R s emb y : ℝ) * d := by
    intro y
    let P : E → Prop := fun e => qE e = y
    let Dom := Σ v : {v : Y // emb.right v s = y}, {e : E // G.right e = v.1}
    let Cod := {e : E // qE e = y}
    let ecard : Dom ≃ Cod :=
      { toFun := fun z => ⟨z.2.1, by simpa [qE, z.2.2] using z.1.2⟩
        invFun := fun z => ⟨⟨G.right z.1, z.2⟩, ⟨z.1, rfl⟩⟩
        left_inv := by
          intro z
          cases z with
          | mk v e =>
              cases v with
              | mk v hv =>
                  cases e with
                  | mk e he =>
                      cases he
                      rfl
        right_inv := by
          intro z
          cases z with
          | mk e he =>
              apply Subtype.ext
              rfl }
    have hcard_cod : Fintype.card Cod = (Finset.univ.filter P).card := by
      simpa [Cod, P, qE] using
        (Fintype.card_of_subtype (s := Finset.univ.filter P)
          (p := fun e : E => qE e = y) (fun e => by simp [P]))
    have hcard_dom : Fintype.card Dom = rightWeight R s emb y * d := by
      simp only [Dom, Fintype.card_sigma]
      calc
        (∑ v : {v : Y // emb.right v s = y},
            Fintype.card {e : E // G.right e = v.1}) =
            ∑ v : {v : Y // emb.right v s = y}, G.rightDegree v.1 := by
          apply Finset.sum_congr rfl
          intro v hv
          have hcard : Fintype.card {e : E // G.right e = v.1} =
              G.rightDegree v.1 := by
            unfold rightDegree
            apply Fintype.card_of_subtype
            intro e
            simp
          exact hcard
        _ = ∑ v : {v : Y // emb.right v s = y}, d := by
          apply Finset.sum_congr rfl
          intro v hv
          exact hreg.2 v.1
        _ = rightWeight R s emb y * d := by
          have hweight :
              Fintype.card {v : Y // emb.right v s = y} = rightWeight R s emb y := by
            simpa [rightWeight] using
              (Fintype.card_of_subtype (s := Finset.univ.filter
                (fun v : Y => emb.right v s = y)) (fun v => by simp))
          rw [← hweight]
          simp
    calc
      ((Finset.univ.filter (fun e => qE e = y)).card : ℝ) =
          (Fintype.card Cod : ℝ) := by rw [hcard_cod]
      _ = (Fintype.card Dom : ℝ) := by rw [Fintype.card_congr ecard]
      _ = (rightWeight R s emb y : ℝ) * d := by exact_mod_cast hcard_dom
  have hselected : ∀ y : Y,
      ((Hat.filter (fun h => qH h = y)).card : ℝ) =
        ((S.filter (fun e => qE e = y)).card : ℝ) := by
    intro y
    have hfilter :
        Hat.filter (fun h => qH h = y) =
          (S.filter (fun e => qE e = y)).image emb.lift := by
      ext h
      constructor
      · intro hh
        have hh' := Finset.mem_filter.mp hh
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hh'.1
        apply Finset.mem_image.mpr
        refine ⟨e, ?_, rfl⟩
        apply Finset.mem_filter.mpr
        refine ⟨he, ?_⟩
        change emb.right (G.right e) s = y
        calc
          emb.right (G.right e) s = R.H.right (emb.lift e) s := by rw [emb.lift_right]
          _ = y := hh'.2
      · intro hh
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hh
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_image.mpr ⟨e, (Finset.mem_filter.mp he).1, rfl⟩, ?_⟩
        change R.H.right (emb.lift e) s = y
        rw [emb.lift_right]
        exact (Finset.mem_filter.mp he).2
    rw [hfilter]
    have hS : S.filter (fun e => qE e = y) ⊆ G.simpleRepresentativeCarrier := by
      intro e he
      exact (Finset.mem_filter.mp he).1
    have hcard := G.simpleRepresentativeCarrier_lift_card R i emb
      (S.filter (fun e => qE e = y)) hS
    exact_mod_cast hcard
  have hfullH : ∀ y : Y,
      ((Finset.univ.filter (fun h => qH h = y)).card : ℝ) = z * d := by
    intro y
    have hratio := repeated_right_coordinate_count_ratio_of_regular R hMarg s y d hreg
    have hEpos : 0 < (Fintype.card E : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
    have hE'pos : 0 < (Fintype.card E' : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
    calc
      ((Finset.univ.filter (fun h => qH h = y)).card : ℝ) =
          (((Finset.univ.filter (fun h => qH h = y)).card : ℝ) /
            (Fintype.card E' : ℝ)) * (Fintype.card E' : ℝ) := by
              field_simp
      _ = ((d : ℝ) / (Fintype.card E : ℝ)) * (Fintype.card E' : ℝ) := by
              rw [hratio]
      _ = ((Fintype.card E' : ℝ) / (Fintype.card E : ℝ)) * d := by ring
      _ = z * d := by rw [hz]
  have hupper : ∀ y ∈ Bad,
      ((W.filter (fun h => qH h = y)).card : ℝ) ≤ z * d := by
    intro y hx
    have hsub' : W.filter (fun h => qH h = y) ⊆
        Finset.univ.filter (fun h => qH h = y) := by
      intro h hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hh).2⟩
    have hcard := Finset.card_le_card hsub'
    calc
      ((W.filter (fun h => qH h = y)).card : ℝ) ≤
          ((Finset.univ.filter (fun h => qH h = y)).card : ℝ) := by
            exact_mod_cast hcard
      _ = z * d := hfullH y
  have hbase_split : ∀ y : Y,
      ((S.filter (fun e => qE e = y)).card : ℝ) +
          ((D.filter (fun e => qE e = y)).card : ℝ) =
        ((Finset.univ.filter (fun e => qE e = y)).card : ℝ) := by
    intro y
    have hdiff :
        D.filter (fun e => qE e = y) =
          (Finset.univ.filter (fun e => qE e = y)) \
            (S.filter (fun e => qE e = y)) := by
      ext e
      simp only [D, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ]
      tauto
    have hsub : S.filter (fun e => qE e = y) ⊆
        Finset.univ.filter (fun e => qE e = y) := by
      intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
    have hcard :
        (S.filter (fun e => qE e = y)).card +
            (D.filter (fun e => qE e = y)).card =
          (Finset.univ.filter (fun e => qE e = y)).card := by
      rw [hdiff, add_comm, Finset.card_sdiff_add_card]
      rw [Finset.union_eq_left.mpr hsub]
    exact_mod_cast hcard
  have hcharge : ∀ y ∈ Bad,
      z * d ≤
        (((Hat \ W).filter (fun h => qH h = y)).card : ℝ) +
          ((D.filter (fun e => qE e = y)).card : ℝ) := by
    intro y hx
    have hbad : 2 * z < (rightWeight R s emb y : ℝ) :=
      (Finset.mem_filter.mp hx).2
    have hweight : 2 * z * d ≤ (rightWeight R s emb y : ℝ) * d := by
      have := mul_le_mul_of_nonneg_right (le_of_lt hbad)
        (show 0 ≤ (d : ℝ) by positivity)
      nlinarith
    have hsplitHat :
        ((Hat \ W).filter (fun h => qH h = y)).card +
            (W.filter (fun h => qH h = y)).card =
          (Hat.filter (fun h => qH h = y)).card := by
      have hdiff :
          (Hat \ W).filter (fun h => qH h = y) =
            Hat.filter (fun h => qH h = y) \
              (W.filter (fun h => qH h = y)) := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        tauto
      have hsub : W.filter (fun h => qH h = y) ⊆
          Hat.filter (fun h => qH h = y) := by
        intro h hh
        exact Finset.mem_filter.mpr ⟨hWsub' (Finset.mem_filter.mp hh).1,
          (Finset.mem_filter.mp hh).2⟩
      rw [hdiff, Finset.card_sdiff_add_card]
      rw [Finset.union_eq_left.mpr hsub]
    have hsplitHat' :
        (((Hat \ W).filter (fun h => qH h = y)).card : ℝ) +
            ((W.filter (fun h => qH h = y)).card : ℝ) =
          ((Hat.filter (fun h => qH h = y)).card : ℝ) := by
      exact_mod_cast hsplitHat
    have hbase' := hbase y
    have hselected' := hselected y
    have hsplitBase := hbase_split y
    have hupper' := hupper y hx
    linarith
  have hremoved : (D.card : ℝ) ≤ (G.parallelEdgeCount : ℝ) := hD
  have hresult := bad_edge_count_of_fiber_charge_with_removed qH qE Hat W D Bad z d
    (ε * (Fintype.card E : ℝ)) (G.parallelEdgeCount : ℝ)
    hWsub' hcharge hupper hclose' hremoved
  simpa [qH, Bad] using hresult
theorem _root_.Games.EdgeGame.parallel_few_bad_edges
    {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (s : Fin k)
    {i : Fin k} (emb : CoordinateEmbedding R i) (d : ℕ) (z ε : ℝ)
    (hreg : G.IsBiregular d) (hMarg : HasUniformMarginals R)
    (hz : (Fintype.card E' : ℝ) / (Fintype.card E : ℝ) = z)
    (W : Finset E')
    (hWsub : W ⊆ G.simpleRepresentativeCarrier.image emb.lift)
    (hclose :
      ((G.simpleRepresentativeCarrier.image emb.lift \ W).card : ℝ) ≤
        ε * (Fintype.card E : ℝ)) :
    ((W.filter (fun h =>
      R.H.left h s ∈ leftBad R s emb z ∨
        R.H.right h s ∈ rightBad R s emb z)).card : ℝ) ≤
      2 * (ε * (Fintype.card E : ℝ) + (G.parallelEdgeCount : ℝ)) := by
  let LeftBadEdges : Finset E' :=
    W.filter (fun h => R.H.left h s ∈ leftBad R s emb z)
  let RightBadEdges : Finset E' :=
    W.filter (fun h => R.H.right h s ∈ rightBad R s emb z)
  have hleft := parallel_left_bad_edge_count R s emb d z ε hreg hMarg hz W hWsub hclose
  have hright := parallel_right_bad_edge_count R s emb d z ε hreg hMarg hz W hWsub hclose
  have hleft' : (LeftBadEdges.card : ℝ) ≤
      ε * (Fintype.card E : ℝ) + (G.parallelEdgeCount : ℝ) := by
    simpa [LeftBadEdges] using hleft
  have hright' : (RightBadEdges.card : ℝ) ≤
      ε * (Fintype.card E : ℝ) + (G.parallelEdgeCount : ℝ) := by
    simpa [RightBadEdges] using hright
  have hunion :
      W.filter (fun h =>
        R.H.left h s ∈ leftBad R s emb z ∨
          R.H.right h s ∈ rightBad R s emb z) =
        LeftBadEdges ∪ RightBadEdges := by
    ext h
    simp only [Finset.mem_union, LeftBadEdges, RightBadEdges, Finset.mem_filter]
    tauto
  have hcard :
      ((W.filter (fun h =>
        R.H.left h s ∈ leftBad R s emb z ∨
          R.H.right h s ∈ rightBad R s emb z)).card : ℝ) ≤
        (LeftBadEdges.card : ℝ) + (RightBadEdges.card : ℝ) := by
    rw [hunion]
    exact_mod_cast Finset.card_union_le LeftBadEdges RightBadEdges
  linarith

/-- The paper's simultaneous deletion of bad edges, transported back to the base representative
carrier.  The removed losing incidences do not affect the missing-edge estimate: the cleaned
missing carrier is a subset of the original missing carrier. -/
theorem _root_.Games.EdgeGame.exists_clean_representative_carriers
    {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (s : Fin k) {i : Fin k}
    (emb : CoordinateEmbedding R i) (d : ℕ) (z ε : ℝ)
    (hreg : G.IsBiregular d)
    (hMarg : HasUniformMarginals R)
    (hz : (Fintype.card E' : ℝ) / (Fintype.card E : ℝ) = z)
    (hparallel : G.parallelEdgeFraction ≤ ε)
    (W0 : Finset E')
    (hW0sub : W0 ⊆ G.simpleRepresentativeCarrier.image emb.lift)
    (hclose0 :
      ((G.simpleRepresentativeCarrier.image emb.lift \ W0).card : ℝ) ≤
        ε * (Fintype.card E : ℝ))
    (ψ : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B))
    (hW0win : ∀ h ∈ W0, winsOn R ψ ({s} : Finset (Fin k)) h) :
    ∃ Hat W : Finset E,
      W ⊆ Hat ∧
      Hat ⊆ G.simpleRepresentativeCarrier ∧
      (1 - 6 * ε) * (Fintype.card E : ℝ) ≤ (Hat.card : ℝ) ∧
      ((Hat \ W).card : ℝ) ≤ ε * (Fintype.card E : ℝ) ∧
      (∀ e ∈ W, winsOn R ψ ({s} : Finset (Fin k)) (emb.lift e)) ∧
      (∀ e ∈ Hat,
        0 < leftWeight R s emb ((emb.left (G.left e)) s) ∧
          (leftWeight R s emb ((emb.left (G.left e)) s) : ℝ) ≤ 2 * z) ∧
      (∀ e ∈ Hat,
        0 < rightWeight R s emb ((emb.right (G.right e)) s) ∧
          (rightWeight R s emb ((emb.right (G.right e)) s) : ℝ) ≤ 2 * z) := by
  let S0 : Finset E := G.simpleRepresentativeCarrier
  let Hat0 : Finset E' := S0.image emb.lift
  let bad : E' → Prop := fun h =>
    R.H.left h s ∈ leftBad R s emb z ∨
      R.H.right h s ∈ rightBad R s emb z
  let BadW : Finset E' := W0.filter bad
  let Wclean : Finset E' := W0.filter (fun h => ¬ bad h)
  let Hat : Finset E := S0.filter (fun e => ¬ bad (emb.lift e))
  let W : Finset E := Hat.filter (fun e => emb.lift e ∈ W0)
  have hbadW : (BadW.card : ℝ) ≤
      2 * (ε * (Fintype.card E : ℝ) + (G.parallelEdgeCount : ℝ)) := by
    have h := parallel_few_bad_edges R s emb d z ε
      hreg hMarg hz W0 hW0sub hclose0
    simpa [BadW, bad] using h
  have hEpos : 0 < (Fintype.card E : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hPbound : (G.parallelEdgeCount : ℝ) ≤
      ε * (Fintype.card E : ℝ) := by
    have h := (div_le_iff₀ hEpos).mp (by
      simpa [parallelEdgeFraction] using hparallel)
    exact h
  have hS0plus : S0.card + G.parallelEdgeCount = Fintype.card E := by
    let V0 : Finset (X × Y) := Finset.univ.image (fun e => (G.left e, G.right e))
    have hVle : V0.card ≤ Fintype.card E := by
      exact_mod_cast (Finset.card_image_le
        (s := (Finset.univ : Finset E)) (f := fun e : E => (G.left e, G.right e)))
    have hS0 : S0.card = V0.card := by
      simpa [S0, V0, visiblePairImage] using G.simpleRepresentativeCarrier_card
    have hP : G.parallelEdgeCount = Fintype.card E - V0.card := by
      rfl
    rw [hS0, hP]
    omega
  have hHat0card : Hat0.card = S0.card := by
    simpa [Hat0] using G.simpleRepresentativeCarrier_lift_card R i emb S0
      (by intro e he; exact he)
  have hHat0plus : Hat0.card + G.parallelEdgeCount = Fintype.card E := by
    rw [hHat0card]
    exact hS0plus
  have hWclean_image : W.image emb.lift = Wclean := by
    ext h
    constructor
    · intro hh
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hh
      have heW := Finset.mem_filter.mp he
      apply Finset.mem_filter.mpr
      refine ⟨heW.2, ?_⟩
      exact (Finset.mem_filter.mp heW.1).2
    · intro hh
      obtain ⟨hhW0, hhgood⟩ := Finset.mem_filter.mp hh
      obtain ⟨e, heS0, rfl⟩ := Finset.mem_image.mp (hW0sub hhW0)
      apply Finset.mem_image.mpr
      refine ⟨e, ?_, rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨?_, ?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨heS0, ?_⟩
        simpa [bad] using hhgood
      · exact hhW0
  have hWsubHat : W ⊆ Hat := by
    intro e he
    exact (Finset.mem_filter.mp he).1
  have hHatsub : Hat ⊆ G.simpleRepresentativeCarrier := by
    intro e he
    exact (Finset.mem_filter.mp he).1
  have hWsubS0 : W ⊆ S0 := by
    intro e he
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
  have hWcard : (W.card : ℝ) = (Wclean.card : ℝ) := by
    calc
      (W.card : ℝ) = ((W.image emb.lift).card : ℝ) := by
        have hcard := G.simpleRepresentativeCarrier_lift_card R i emb W hWsubS0
        exact_mod_cast hcard.symm
      _ = (Wclean.card : ℝ) := by rw [hWclean_image]
  have hsplitW : BadW.card + Wclean.card = W0.card := by
    simpa [BadW, Wclean] using
      (Finset.card_filter_add_card_filter_not (s := W0) (p := bad))
  have hsplitW0 : (Hat0 \ W0).card + W0.card = Hat0.card := by
    exact Finset.card_sdiff_add_card_eq_card hW0sub
  have hsplitW0R : ((Hat0 \ W0).card : ℝ) + (W0.card : ℝ) = (Hat0.card : ℝ) := by
    exact_mod_cast hsplitW0
  have hsplitWR : (BadW.card : ℝ) + (Wclean.card : ℝ) = (W0.card : ℝ) := by
    exact_mod_cast hsplitW
  have hW0lower : (Hat0.card : ℝ) - ((Hat0 \ W0).card : ℝ) ≤ (W0.card : ℝ) := by
    linarith
  have hWclean_lower : (W0.card : ℝ) - (BadW.card : ℝ) ≤ (Wclean.card : ℝ) := by
    linarith
  have hHatlower : (1 - 6 * ε) * (Fintype.card E : ℝ) ≤ (Hat.card : ℝ) := by
    have hHatWcard : (W.card : ℝ) ≤ (Hat.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hWsubHat
    have hHat0plusR : (Hat0.card : ℝ) + (G.parallelEdgeCount : ℝ) =
        (Fintype.card E : ℝ) := by
      exact_mod_cast hHat0plus
    linarith
  have hmissing_image : (Hat \ W).image emb.lift ⊆ Hat0 \ W0 := by
    intro h hh
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hh
    have he' := Finset.mem_sdiff.mp he
    have heHat := Finset.mem_filter.mp he'.1
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨e, heHat.1, rfl⟩, ?_⟩
    intro hwin
    apply he'.2
    exact Finset.mem_filter.mpr ⟨he'.1, hwin⟩
  have hmissing_subS0 : Hat \ W ⊆ S0 := by
    intro e he
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1
  have hmissing_card : ((Hat \ W).image emb.lift).card = (Hat \ W).card := by
    exact G.simpleRepresentativeCarrier_lift_card R i emb (Hat \ W) hmissing_subS0
  have hdef : ((Hat \ W).card : ℝ) ≤ ε * (Fintype.card E : ℝ) := by
    calc
      ((Hat \ W).card : ℝ) = ((Hat \ W).image emb.lift).card := by
        exact_mod_cast hmissing_card.symm
      _ ≤ ((Hat0 \ W0).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hmissing_image
      _ ≤ ε * (Fintype.card E : ℝ) := hclose0
  have hWwin : ∀ e ∈ W, winsOn R ψ ({s} : Finset (Fin k)) (emb.lift e) := by
    intro e he
    have he' := Finset.mem_filter.mp he
    exact hW0win (emb.lift e) he'.2
  have hweightL : ∀ e ∈ Hat,
      0 < leftWeight R s emb ((emb.left (G.left e)) s) ∧
        (leftWeight R s emb ((emb.left (G.left e)) s) : ℝ) ≤ 2 * z := by
    intro e he
    have hegood : ¬ bad (emb.lift e) := (Finset.mem_filter.mp he).2
    have hegood' :
        ¬ (R.H.left (emb.lift e) s ∈ leftBad R s emb z ∨
          R.H.right (emb.lift e) s ∈ rightBad R s emb z) := by
      simpa [bad] using hegood
    have hnotL : ¬ R.H.left (emb.lift e) s ∈ leftBad R s emb z := by
      intro hL
      exact hegood' (Or.inl hL)
    have hnotL' : ¬ 2 * z <
        (leftWeight R s emb ((emb.left (G.left e)) s) : ℝ) := by
      simpa [leftBad, emb.lift_left] using hnotL
    have hpos : 0 < leftWeight R s emb ((emb.left (G.left e)) s) := by
      unfold leftWeight
      apply Finset.card_pos.mpr
      refine ⟨G.left e, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    exact ⟨hpos, le_of_not_gt hnotL'⟩
  have hweightR : ∀ e ∈ Hat,
      0 < rightWeight R s emb ((emb.right (G.right e)) s) ∧
        (rightWeight R s emb ((emb.right (G.right e)) s) : ℝ) ≤ 2 * z := by
    intro e he
    have hegood : ¬ bad (emb.lift e) := (Finset.mem_filter.mp he).2
    have hegood' :
        ¬ (R.H.left (emb.lift e) s ∈ leftBad R s emb z ∨
          R.H.right (emb.lift e) s ∈ rightBad R s emb z) := by
      simpa [bad] using hegood
    have hnotR : ¬ R.H.right (emb.lift e) s ∈ rightBad R s emb z := by
      intro hR
      exact hegood' (Or.inr hR)
    have hnotR' : ¬ 2 * z <
        (rightWeight R s emb ((emb.right (G.right e)) s) : ℝ) := by
      simpa [rightBad, emb.lift_right] using hnotR
    have hpos : 0 < rightWeight R s emb ((emb.right (G.right e)) s) := by
      unfold rightWeight
      apply Finset.card_pos.mpr
      refine ⟨G.right e, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    exact ⟨hpos, le_of_not_gt hnotR'⟩
  exact ⟨Hat, W, hWsubHat, hHatsub, hHatlower, hdef, hWwin, hweightL, hweightR⟩

/-- The full-incidence cleaning step of the paper.  `Hat` retains every explicit base incidence,
while `W` is the cleaned representative carrier without parallel edges used by the one-to-one
projection.  The two losses are the initial winning deficit and the parallel-incidence deficit,
so the later one-to-one step uses `η = 2 * ε`. -/
theorem _root_.Games.EdgeGame.exists_clean_full_carriers
    {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (s : Fin k) {i : Fin k}
    (emb : CoordinateEmbedding R i) (d : ℕ) (z ε : ℝ)
    (hreg : G.IsBiregular d)
    (hMarg : HasUniformMarginals R)
    (hz : (Fintype.card E' : ℝ) / (Fintype.card E : ℝ) = z)
    (hparallel : G.parallelEdgeFraction ≤ ε)
    (W0 : Finset E)
    (hW0sub : W0 ⊆ G.simpleRepresentativeCarrier)
    (hclose0 : ((G.simpleRepresentativeCarrier \ W0).card : ℝ) ≤
      ε * (Fintype.card E : ℝ))
    (ψ : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B))
    (hW0win : ∀ e ∈ W0, winsOn R ψ ({s} : Finset (Fin k)) (emb.lift e)) :
    ∃ Hat W : Finset E,
      W ⊆ Hat ∧
      W ⊆ G.simpleRepresentativeCarrier ∧
      (1 - 4 * ε) * (Fintype.card E : ℝ) ≤ (Hat.card : ℝ) ∧
      ((Hat \ W).card : ℝ) ≤ 2 * ε * (Fintype.card E : ℝ) ∧
      (∀ e ∈ W, winsOn R ψ ({s} : Finset (Fin k)) (emb.lift e)) ∧
      (∀ e ∈ Hat,
        0 < leftWeight R s emb ((emb.left (G.left e)) s) ∧
          (leftWeight R s emb ((emb.left (G.left e)) s) : ℝ) ≤ 2 * z) ∧
      (∀ e ∈ Hat,
        0 < rightWeight R s emb ((emb.right (G.right e)) s) ∧
          (rightWeight R s emb ((emb.right (G.right e)) s) : ℝ) ≤ 2 * z) ∧
      (∀ e,
        (leftWeight R s emb ((emb.left (G.left e)) s) : ℝ) ≤ 2 * z →
        (rightWeight R s emb ((emb.right (G.right e)) s) : ℝ) ≤ 2 * z →
          e ∈ Hat) := by
  let S0 : Finset E := G.simpleRepresentativeCarrier
  let Full0 : Finset E := Finset.univ
  let Hat0 : Finset E' := liftedCarrier R emb
  let W0H : Finset E' := W0.image emb.lift
  let bad : E' → Prop := fun h =>
    R.H.left h s ∈ leftBad R s emb z ∨
      R.H.right h s ∈ rightBad R s emb z
  let BadW : Finset E' := W0H.filter bad
  let Wclean : Finset E' := W0H.filter (fun h => ¬ bad h)
  let Hat : Finset E := Full0.filter (fun e => ¬ bad (emb.lift e))
  let W : Finset E := Hat.filter (fun e => e ∈ W0)
  have hEpos : 0 < (Fintype.card E : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hPbound : (G.parallelEdgeCount : ℝ) ≤
      ε * (Fintype.card E : ℝ) := by
    have h := (div_le_iff₀ hEpos).mp (by
      simpa [parallelEdgeFraction] using hparallel)
    exact h
  have hεnonneg : 0 ≤ ε := by
    have hpar : 0 ≤ G.parallelEdgeFraction := by
      unfold parallelEdgeFraction
      positivity
    exact hpar.trans hparallel
  have hremoved : ((Full0 \ S0).card : ℝ) = (G.parallelEdgeCount : ℝ) := by
    simpa [Full0, S0, parallelEdgeCount] using
      G.simpleRepresentativeCarrier_removed_card
  have hfullSplit :
      ((Full0 \ W0).card : ℝ) + (W0.card : ℝ) = (Fintype.card E : ℝ) := by
    have h := Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ W0)
    exact_mod_cast h
  have hsimpleSplit :
      ((S0 \ W0).card : ℝ) + (W0.card : ℝ) = (S0.card : ℝ) := by
    have h := Finset.card_sdiff_add_card_eq_card hW0sub
    exact_mod_cast h
  have hS0Split :
      (S0.card : ℝ) + (G.parallelEdgeCount : ℝ) =
        (Fintype.card E : ℝ) := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S0)
    have h' : ((Full0 \ S0).card : ℝ) + (S0.card : ℝ) =
        (Fintype.card E : ℝ) := by
      exact_mod_cast h
    linarith [hremoved]
  have hfullClose : ((Full0 \ W0).card : ℝ) ≤
      2 * ε * (Fintype.card E : ℝ) := by
    linarith [hclose0, hPbound, hfullSplit, hsimpleSplit, hS0Split]
  have hHat0card : (Hat0.card : ℝ) = (Fintype.card E : ℝ) := by
    have h := emb.liftedCarrier_card R i
    simpa [Hat0] using congrArg (fun n : ℕ => (n : ℝ)) h
  have hW0Hsub : W0H ⊆ Hat0 := by
    intro h hh
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hh
    apply Finset.mem_image.mpr
    exact ⟨e, Finset.mem_univ _, rfl⟩
  have hW0Hcard : (W0H.card : ℝ) = (W0.card : ℝ) := by
    have hcard : W0H.card = W0.card := by
      apply Finset.card_image_iff.mpr
      intro e he f hf hEq
      exact emb.lift_injective R i hEq
    exact_mod_cast hcard
  have hHat0Split :
      ((Hat0 \ W0H).card : ℝ) + (W0H.card : ℝ) = (Hat0.card : ℝ) := by
    have h := Finset.card_sdiff_add_card_eq_card hW0Hsub
    exact_mod_cast h
  have hHat0Close : ((Hat0 \ W0H).card : ℝ) ≤
      2 * ε * (Fintype.card E : ℝ) := by
    linarith [hfullClose, hHat0Split, hW0Hcard, hHat0card, hfullSplit]
  have hbadW : (BadW.card : ℝ) ≤
      2 * (2 * ε) * (Fintype.card E : ℝ) := by
    have h := full_few_bad_edges R s emb d z (2 * ε) hreg hMarg hz W0H
      hW0Hsub hHat0Close
    simpa [BadW, bad] using h
  let BadFull : Finset E := Full0.filter (fun e => bad (emb.lift e))
  let BadFullLift : Finset E' := Hat0.filter bad
  have hbadFullLift : (BadFullLift.card : ℝ) ≤
      2 * (2 * ε) * (Fintype.card E : ℝ) := by
    have h := full_few_bad_edges R s emb d z (2 * ε) hreg hMarg hz Hat0
      (by intro h hh; exact hh) (by
        have hcard : 0 ≤ (Fintype.card E : ℝ) := by positivity
        have hnonneg : 0 ≤ 2 * ε * (Fintype.card E : ℝ) := by
          nlinarith
        simpa [Hat0, liftedCarrier] using hnonneg)
    simpa [BadFullLift, bad, Hat0] using h
  have hBadFullImage : BadFull.image emb.lift = BadFullLift := by
    ext h
    constructor
    · intro hh
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hh
      apply Finset.mem_filter.mpr
      refine ⟨?_, (Finset.mem_filter.mp he).2⟩
      apply Finset.mem_image.mpr
      exact ⟨e, Finset.mem_univ _, rfl⟩
    · intro hh
      obtain ⟨hhHat, hhBad⟩ := Finset.mem_filter.mp hh
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hhHat
      apply Finset.mem_image.mpr
      refine ⟨e, ?_, rfl⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, hhBad⟩
  have hBadFullCard : (BadFull.card : ℝ) = (BadFullLift.card : ℝ) := by
    have hcard : BadFullLift.card = BadFull.card := by
      rw [← hBadFullImage]
      apply Finset.card_image_iff.mpr
      intro e he f hf hEq
      exact emb.lift_injective R i hEq
    exact_mod_cast hcard.symm
  have hbadFull : (BadFull.card : ℝ) ≤
      2 * (2 * ε) * (Fintype.card E : ℝ) := by
    linarith [hbadFullLift, hBadFullCard]
  have hHatBadSplit : (BadFull.card : ℝ) + (Hat.card : ℝ) =
      (Full0.card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := Full0)
      (p := fun e => bad (emb.lift e))
    have h' : BadFull.card + Hat.card = Full0.card := by
      simpa [BadFull, Hat] using h
    exact_mod_cast h'
  have hWclean_image : W.image emb.lift = Wclean := by
    ext h
    constructor
    · intro hh
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hh
      have heW := Finset.mem_filter.mp he
      apply Finset.mem_filter.mpr
      refine ⟨?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨e, heW.2, rfl⟩
      · exact (Finset.mem_filter.mp heW.1).2
    · intro hh
      obtain ⟨hhW0, hhgood⟩ := Finset.mem_filter.mp hh
      obtain ⟨e, heW0, rfl⟩ := Finset.mem_image.mp hhW0
      apply Finset.mem_image.mpr
      refine ⟨e, ?_, rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhgood⟩
      · exact heW0
  have hWsubHat : W ⊆ Hat := by
    intro e he
    exact (Finset.mem_filter.mp he).1
  have hWcard : (W.card : ℝ) = (Wclean.card : ℝ) := by
    calc
      (W.card : ℝ) = ((W.image emb.lift).card : ℝ) := by
        have hcard : (W.image emb.lift).card = W.card := by
          apply Finset.card_image_iff.mpr
          intro e he f hf hEq
          exact emb.lift_injective R i hEq
        exact_mod_cast hcard.symm
      _ = (Wclean.card : ℝ) := by rw [hWclean_image]
  have hsplitW : (BadW.card : ℝ) + (Wclean.card : ℝ) = (W0H.card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := W0H) (p := bad)
    have h' : BadW.card + Wclean.card = W0H.card := by
      simpa [BadW, Wclean] using h
    exact_mod_cast h'
  have hW0lower : (Fintype.card E : ℝ) -
      2 * ε * (Fintype.card E : ℝ) ≤ (W0.card : ℝ) := by
    linarith [hfullClose, hfullSplit]
  have hWcleanLower : (W0.card : ℝ) -
      2 * (2 * ε) * (Fintype.card E : ℝ) ≤ (Wclean.card : ℝ) := by
    linarith [hbadW, hsplitW, hW0Hcard]
  have hHatLower : (1 - 4 * ε) * (Fintype.card E : ℝ) ≤ (Hat.card : ℝ) := by
    have hsplit : (BadFull.card : ℝ) + (Hat.card : ℝ) =
        (Fintype.card E : ℝ) := by
      simpa [Full0] using hHatBadSplit
    linarith [hbadFull, hsplit]
  have hWsimple : W ⊆ G.simpleRepresentativeCarrier := by
    intro e he
    exact hW0sub (Finset.mem_filter.mp he).2
  have hHatLower_old : (1 - 6 * ε) * (Fintype.card E : ℝ) ≤ (Hat.card : ℝ) := by
    have hHatWcard : (W.card : ℝ) ≤ (Hat.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hWsubHat
    linarith [hW0lower, hWcleanLower, hWcard]
  have hmissingSub : Hat \ W ⊆ Full0 \ W0 := by
    intro e he
    have he' := Finset.mem_sdiff.mp he
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro heW0
    exact he'.2 (Finset.mem_filter.mpr ⟨he'.1, heW0⟩)
  have hdef : ((Hat \ W).card : ℝ) ≤
      2 * ε * (Fintype.card E : ℝ) := by
    have hcard := Finset.card_le_card hmissingSub
    have hcard' : ((Hat \ W).card : ℝ) ≤ ((Full0 \ W0).card : ℝ) := by
      exact_mod_cast hcard
    exact hcard'.trans hfullClose
  have hWwin : ∀ e ∈ W,
      winsOn R ψ ({s} : Finset (Fin k)) (emb.lift e) := by
    intro e he
    exact hW0win e (Finset.mem_filter.mp he).2
  have hweightL : ∀ e ∈ Hat,
      0 < leftWeight R s emb ((emb.left (G.left e)) s) ∧
        (leftWeight R s emb ((emb.left (G.left e)) s) : ℝ) ≤ 2 * z := by
    intro e he
    have hegood : ¬ bad (emb.lift e) := (Finset.mem_filter.mp he).2
    have hegood' :
        ¬ (R.H.left (emb.lift e) s ∈ leftBad R s emb z ∨
          R.H.right (emb.lift e) s ∈ rightBad R s emb z) := by
      simpa [bad] using hegood
    have hnotL : ¬ R.H.left (emb.lift e) s ∈ leftBad R s emb z := by
      intro hL
      exact hegood' (Or.inl hL)
    have hnotL' : ¬ 2 * z <
        (leftWeight R s emb ((emb.left (G.left e)) s) : ℝ) := by
      simpa [leftBad, emb.lift_left] using hnotL
    have hpos : 0 < leftWeight R s emb ((emb.left (G.left e)) s) := by
      unfold leftWeight
      apply Finset.card_pos.mpr
      refine ⟨G.left e, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    exact ⟨hpos, le_of_not_gt hnotL'⟩
  have hweightR : ∀ e ∈ Hat,
      0 < rightWeight R s emb ((emb.right (G.right e)) s) ∧
        (rightWeight R s emb ((emb.right (G.right e)) s) : ℝ) ≤ 2 * z := by
    intro e he
    have hegood : ¬ bad (emb.lift e) := (Finset.mem_filter.mp he).2
    have hegood' :
        ¬ (R.H.left (emb.lift e) s ∈ leftBad R s emb z ∨
          R.H.right (emb.lift e) s ∈ rightBad R s emb z) := by
      simpa [bad] using hegood
    have hnotR : ¬ R.H.right (emb.lift e) s ∈ rightBad R s emb z := by
      intro hR
      exact hegood' (Or.inr hR)
    have hnotR' : ¬ 2 * z <
        (rightWeight R s emb ((emb.right (G.right e)) s) : ℝ) := by
      simpa [rightBad, emb.lift_right] using hnotR
    have hpos : 0 < rightWeight R s emb ((emb.right (G.right e)) s) := by
      unfold rightWeight
      apply Finset.card_pos.mpr
      refine ⟨G.right e, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    exact ⟨hpos, le_of_not_gt hnotR'⟩
  have hHatfull : ∀ e,
      (leftWeight R s emb ((emb.left (G.left e)) s) : ℝ) ≤ 2 * z →
      (rightWeight R s emb ((emb.right (G.right e)) s) : ℝ) ≤ 2 * z →
        e ∈ Hat := by
    intro e hL hR
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hbad
    have hbad' : R.H.left (emb.lift e) s ∈ leftBad R s emb z ∨
        R.H.right (emb.lift e) s ∈ rightBad R s emb z := by
      simpa [bad] using hbad
    rcases hbad' with hbadL | hbadR
    · have hlt : 2 * z <
          (leftWeight R s emb ((emb.left (G.left e)) s) : ℝ) := by
        simpa [leftBad, emb.lift_left] using hbadL
      exact (not_lt_of_ge hL) hlt
    · have hlt : 2 * z <
          (rightWeight R s emb ((emb.right (G.right e)) s) : ℝ) := by
        simpa [rightBad, emb.lift_right] using hbadR
      exact (not_lt_of_ge hR) hlt
  exact ⟨Hat, W, hWsubHat, hWsimple, hHatLower, hdef, hWwin, hweightL, hweightR,
    hHatfull⟩

/-- The finite dyadic-bucket selection step of Lemma A.4 of the paper (same weights).  The carrier
`F` represents explicit incidences, while `L` and `Rbucket` encode the left and right weight
buckets.  Keeping the carrier and endpoint maps visible makes this statement applicable to
repeated multigraph carriers without identifying parallel incidences. -/
theorem _root_.Games.EdgeGame.same_weights
    {F X₁ Y₁ : Type*} [Fintype F] [Fintype X₁] [Fintype Y₁]
    (Hat W : Finset F) (lx : F → X₁) (ry : F → Y₁)
    (I : Finset ℕ) (L : ℕ → X₁ → Prop) (Rbucket : ℕ → Y₁ → Prop)
    (η N α : ℝ)
    (hI : I.Nonempty) (hη : 0 < η)
    (hNpos : 0 < N) (hαpos : 0 < α)
    (hHat : ((1 + α) / 2) * N ≤ (Hat.card : ℝ))
    (hdef : ((Hat \ W).card : ℝ) ≤ η * N)
    (hcover : ∀ e ∈ Hat, ∃ i ∈ I, ∃ j ∈ I,
      L i (lx e) ∧ Rbucket j (ry e))
    (hLdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x, ¬ (L i x ∧ L j x))
    (hRdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ y, ¬ (Rbucket i y ∧ Rbucket j y)) :
    ∃ p ∈ I.product I,
      α * N / (2 * (I.card : ℝ) ^ 2) ≤
          ((Hat.filter (fun e => L p.1 (lx e) ∧ Rbucket p.2 (ry e))).card : ℝ) ∧
        (((Hat.filter (fun e => L p.1 (lx e) ∧ Rbucket p.2 (ry e))) \
            (W.filter (fun e => L p.1 (lx e) ∧ Rbucket p.2 (ry e)))).card : ℝ) ≤
          2 * η * ((Hat.filter
            (fun e => L p.1 (lx e) ∧ Rbucket p.2 (ry e))).card : ℝ) := by
  let P : Finset (ℕ × ℕ) := I.product I
  let pair : (ℕ × ℕ) → Finset F := fun p =>
    Hat.filter (fun e => L p.1 (lx e) ∧ Rbucket p.2 (ry e))
  let diffPair : (ℕ × ℕ) → Finset F := fun p =>
    (Hat \ W).filter (fun e => L p.1 (lx e) ∧ Rbucket p.2 (ry e))
  have hpair : (↑P : Set (ℕ × ℕ)).PairwiseDisjoint pair := by
    rw [Finset.pairwiseDisjoint_iff]
    intro p hp q hq hpq
    rcases Set.nonempty_def.mp hpq with ⟨e, he⟩
    have he' : e ∈ pair p ∧ e ∈ pair q := by simpa using he
    have hep := Finset.mem_filter.mp he'.1
    have heq := Finset.mem_filter.mp he'.2
    have hpI : p ∈ I.product I := by simpa [P] using hp
    have hqI : q ∈ I.product I := by simpa [P] using hq
    have hpi := Finset.mem_product.mp hpI
    have hqi := Finset.mem_product.mp hqI
    have hpq1 : p.1 = q.1 := by
      by_contra hne
      exact hLdisj p.1 hpi.1 q.1 hqi.1 hne (lx e) ⟨hep.2.1, heq.2.1⟩
    have hpq2 : p.2 = q.2 := by
      by_contra hne
      exact hRdisj p.2 hpi.2 q.2 hqi.2 hne (ry e) ⟨hep.2.2, heq.2.2⟩
    exact Prod.ext hpq1 hpq2
  have hunion : P.biUnion pair = Hat := by
    ext e
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨p, hp, he⟩
      exact (Finset.mem_filter.mp he).1
    · intro he
      obtain ⟨i, hi, j, hj, hLi, hRj⟩ := hcover e he
      exact ⟨(i, j), by simp [P, hi, hj],
        Finset.mem_filter.mpr ⟨he, ⟨hLi, hRj⟩⟩⟩
  have hcard_sum : ∑ p ∈ P, (pair p).card = Hat.card := by
    rw [← hunion, Finset.card_biUnion hpair]
  have hdiffPair_disj : (↑P : Set (ℕ × ℕ)).PairwiseDisjoint diffPair := by
    rw [Finset.pairwiseDisjoint_iff]
    intro p hp q hq hpq
    rcases Set.nonempty_def.mp hpq with ⟨e, he⟩
    have he' : e ∈ diffPair p ∧ e ∈ diffPair q := by simpa using he
    have hep := Finset.mem_filter.mp he'.1
    have heq := Finset.mem_filter.mp he'.2
    have hpI : p ∈ I.product I := by simpa [P] using hp
    have hqI : q ∈ I.product I := by simpa [P] using hq
    have hpi := Finset.mem_product.mp hpI
    have hqi := Finset.mem_product.mp hqI
    have hpq1 : p.1 = q.1 := by
      by_contra hne
      exact hLdisj p.1 hpi.1 q.1 hqi.1 hne (lx e) ⟨hep.2.1, heq.2.1⟩
    have hpq2 : p.2 = q.2 := by
      by_contra hne
      exact hRdisj p.2 hpi.2 q.2 hqi.2 hne (ry e) ⟨hep.2.2, heq.2.2⟩
    exact Prod.ext hpq1 hpq2
  have hdiff_union : P.biUnion diffPair = Hat \ W := by
    ext e
    rw [Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨p, hp, he⟩
      exact Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1
    · intro he
      obtain ⟨i, hi, j, hj, hLi, hRj⟩ := hcover e he.1
      exact ⟨(i, j), by simp [P, hi, hj],
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr he, ⟨hLi, hRj⟩⟩⟩
  have hdiff_sum :
      (∑ p ∈ P, ((diffPair p).card : ℝ)) = ((Hat \ W).card : ℝ) := by
    have hdiff_sum_nat : ∑ p ∈ P, (diffPair p).card = (Hat \ W).card := by
      rw [← hdiff_union, Finset.card_biUnion hdiffPair_disj]
    exact_mod_cast hdiff_sum_nat
  let Bad : Finset (ℕ × ℕ) := P.filter
    (fun p => ((diffPair p).card : ℝ) > 2 * η * (pair p).card)
  have hBad_sub : Bad ⊆ P := by
    intro p hp
    exact (Finset.mem_filter.mp hp).1
  have hBad_charge :
      2 * η * (∑ p ∈ Bad, ((pair p).card : ℝ)) ≤ η * N := by
    calc
      2 * η * (∑ p ∈ Bad, ((pair p).card : ℝ)) =
          ∑ p ∈ Bad, (2 * η * (pair p).card) := by
            rw [Finset.mul_sum]
      _ ≤ ∑ p ∈ Bad, ((diffPair p).card : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        exact le_of_lt (Finset.mem_filter.mp hp).2
      _ ≤ ((Hat \ W).card : ℝ) := by
        calc
          ∑ p ∈ Bad, ((diffPair p).card : ℝ) ≤
              ∑ p ∈ P, ((diffPair p).card : ℝ) := by
                apply Finset.sum_le_sum_of_subset_of_nonneg hBad_sub
                intro p hp hnot
                positivity
          _ = ((Hat \ W).card : ℝ) := hdiff_sum
      _ ≤ η * N := hdef
  have hBad_card :
      (∑ p ∈ Bad, ((pair p).card : ℝ)) ≤ N / 2 := by
    have hηmul : η * (2 * (∑ p ∈ Bad, ((pair p).card : ℝ))) ≤ η * N := by
      nlinarith [hBad_charge]
    have h := le_of_mul_le_mul_left hηmul hη
    nlinarith
  let Good : Finset (ℕ × ℕ) := P \ Bad
  have hGood_sum :
      α * N / 2 ≤ ∑ p ∈ Good, ((pair p).card : ℝ) := by
    have hsplit :
        (∑ p ∈ Good, ((pair p).card : ℝ)) +
            ∑ p ∈ Bad, ((pair p).card : ℝ) =
          ∑ p ∈ P, ((pair p).card : ℝ) := by
      rw [← Finset.sum_sdiff hBad_sub]
    have hsum : (Hat.card : ℝ) = ∑ p ∈ P, ((pair p).card : ℝ) := by
      exact_mod_cast hcard_sum.symm
    rw [← hsum] at hsplit
    linarith [hHat, hBad_card]
  have hGood_nonempty : Good.Nonempty := by
    by_contra hne
    have hzero : Good = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hzero, Finset.sum_empty] at hGood_sum
    nlinarith [hαpos, hNpos]
  have hpairCount : (P.card : ℝ) = (I.card : ℝ) ^ 2 := by
    simp [P]
    ring
  have hGood_pair : ∃ p ∈ Good,
      α * N / (2 * (I.card : ℝ) ^ 2) ≤ (pair p).card := by
    by_contra hnone
    push Not at hnone
    have hlt : ∀ p ∈ Good,
        ((pair p).card : ℝ) < α * N / (2 * (I.card : ℝ) ^ 2) := by
      intro p hp
      exact hnone p hp
    have hsumlt : ∑ p ∈ Good, ((pair p).card : ℝ) <
        ∑ p ∈ Good, α * N / (2 * (I.card : ℝ) ^ 2) := by
      exact Finset.sum_lt_sum_of_nonempty hGood_nonempty hlt
    have hsumconst :
        ∑ p ∈ Good, α * N / (2 * (I.card : ℝ) ^ 2) ≤
          α * N / 2 := by
      have hGoodSub : Good ⊆ P := Finset.sdiff_subset
      have hsumsub :
          (∑ p ∈ Good, α * N / (2 * (I.card : ℝ) ^ 2)) ≤
            ∑ p ∈ P, α * N / (2 * (I.card : ℝ) ^ 2) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hGoodSub
        intro p hp hnot
        have hnonneg' : 0 ≤ α * N := by
          positivity
        positivity
      calc
        (∑ p ∈ Good, α * N / (2 * (I.card : ℝ) ^ 2)) ≤
            ∑ p ∈ P, α * N / (2 * (I.card : ℝ) ^ 2) := hsumsub
        _ = α * N / 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, hpairCount]
          have hIcard : 0 < (I.card : ℝ) := by
            exact_mod_cast hI.card_pos
          field_simp
    have hcontra : α * N / 2 < α * N / 2 :=
      lt_of_le_of_lt hGood_sum (lt_of_lt_of_le hsumlt hsumconst)
    exact (lt_irrefl _ hcontra)
  obtain ⟨p, hpGood, hpMass⟩ := hGood_pair
  refine ⟨p, ?_, hpMass, ?_⟩
  · exact (Finset.mem_sdiff.mp hpGood).1
  · have hpnot : p ∉ Bad := by
      intro hp
      exact (Finset.mem_sdiff.mp hpGood).2 hp
    have hpP : p ∈ P := (Finset.mem_sdiff.mp hpGood).1
    have hpbound : ((diffPair p).card : ℝ) ≤ 2 * η * (pair p).card := by
      by_contra hbad
      exact hpnot (Finset.mem_filter.mpr ⟨hpP, lt_of_not_ge hbad⟩)
    have hdiff_eq :
        diffPair p = pair p \ W.filter
          (fun e => L p.1 (lx e) ∧ Rbucket p.2 (ry e)) := by
      ext e
      simp only [diffPair, pair, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨heHat, heW⟩, hcond⟩
        refine ⟨⟨heHat, hcond⟩, ?_⟩
        intro heWpred
        exact heW heWpred.1
      · rintro ⟨⟨heHat, hcond⟩, heW⟩
        refine ⟨⟨heHat, ?_⟩, hcond⟩
        intro heWin
        exact heW ⟨heWin, hcond⟩
    have hpbound' :
        (((pair p) \ W.filter
          (fun e => L p.1 (lx e) ∧ Rbucket p.2 (ry e))).card : ℝ) ≤
          2 * η * (pair p).card := by
      rw [← hdiff_eq]
      exact hpbound
    simpa [pair] using hpbound'

/-- Every `0 < n < 2 ^ m` lies in a dyadic bucket `[2 ^ i, 2 ^ (i + 1))` with `i < m`. -/
theorem _root_.Games.EdgeGame.dyadic_bucket_cover
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hnupper : n < 2 ^ m) :
    ∃ i ∈ Finset.range m, 2 ^ i ≤ n ∧ n < 2 ^ (i + 1) := by
  let i := Nat.log 2 n
  have hpowlo : 2 ^ i ≤ n := by
    exact Nat.pow_log_le_self 2 hn.ne'
  have hpoghi : n < 2 ^ (i + 1) := by
    exact Nat.lt_pow_succ_log_self (by decide) n
  have hil : i < m := by
    dsimp [i]
    exact Nat.log_lt_of_lt_pow' hm.ne' hnupper
  exact ⟨i, by simpa using hil, hpowlo, hpoghi⟩

theorem _root_.Games.EdgeGame.dyadic_bucket_disjoint
    {i j n : ℕ} (hne : i ≠ j) :
    ¬ ((2 ^ i ≤ n ∧ n < 2 ^ (i + 1)) ∧
      (2 ^ j ≤ n ∧ n < 2 ^ (j + 1))) := by
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hpow : 2 ^ (i + 1) ≤ 2 ^ j :=
      Nat.pow_le_pow_right (by decide) (Nat.succ_le_iff.mpr hij)
    intro h
    have hlt : 2 ^ j < 2 ^ (i + 1) := lt_of_le_of_lt h.2.1 h.1.2
    exact (Nat.not_lt_of_ge hpow) hlt
  · have hpow : 2 ^ (j + 1) ≤ 2 ^ i :=
      Nat.pow_le_pow_right (by decide) (Nat.succ_le_iff.mpr hji)
    intro h
    have hlt : 2 ^ i < 2 ^ (j + 1) := lt_of_le_of_lt h.1.1 h.2.2
    exact (Nat.not_lt_of_ge hpow) hlt

/-- The dyadic specialization of `same_weights`.  The upper bound is strict so that the half-open
buckets are disjoint; their endpoint inequality still gives the paper's factor-of-two weight
bound. -/
theorem _root_.Games.EdgeGame.same_weights_dyadic
    {F X₁ Y₁ : Type*} [Fintype F] [Fintype X₁] [Fintype Y₁]
    (Hat W : Finset F) (lx : F → X₁) (ry : F → Y₁)
    (wL : X₁ → ℕ) (wR : Y₁ → ℕ) (m : ℕ) (η N α : ℝ)
    (hm : 0 < m) (hη : 0 < η)
    (hNpos : 0 < N) (hαpos : 0 < α)
    (hHat : ((1 + α) / 2) * N ≤ (Hat.card : ℝ))
    (hdef : ((Hat \ W).card : ℝ) ≤ η * N)
    (hweightL : ∀ e ∈ Hat, 0 < wL (lx e) ∧ wL (lx e) < 2 ^ m)
    (hweightR : ∀ e ∈ Hat, 0 < wR (ry e) ∧ wR (ry e) < 2 ^ m) :
    ∃ p ∈ (Finset.range m).product (Finset.range m),
      α * N / (2 * (m : ℝ) ^ 2) ≤
          ((Hat.filter (fun e =>
            2 ^ p.1 ≤ wL (lx e) ∧ wL (lx e) < 2 ^ (p.1 + 1) ∧
            2 ^ p.2 ≤ wR (ry e) ∧ wR (ry e) < 2 ^ (p.2 + 1))).card : ℝ) ∧
        (((Hat.filter (fun e =>
            2 ^ p.1 ≤ wL (lx e) ∧ wL (lx e) < 2 ^ (p.1 + 1) ∧
            2 ^ p.2 ≤ wR (ry e) ∧ wR (ry e) < 2 ^ (p.2 + 1))) \
            (W.filter (fun e =>
            2 ^ p.1 ≤ wL (lx e) ∧ wL (lx e) < 2 ^ (p.1 + 1) ∧
            2 ^ p.2 ≤ wR (ry e) ∧ wR (ry e) < 2 ^ (p.2 + 1)))).card : ℝ) ≤
          2 * η * ((Hat.filter (fun e =>
            2 ^ p.1 ≤ wL (lx e) ∧ wL (lx e) < 2 ^ (p.1 + 1) ∧
            2 ^ p.2 ≤ wR (ry e) ∧ wR (ry e) < 2 ^ (p.2 + 1))).card : ℝ) := by
  let I : Finset ℕ := Finset.range m
  let L : ℕ → X₁ → Prop := fun i x =>
    2 ^ i ≤ wL x ∧ wL x < 2 ^ (i + 1)
  let Rbucket : ℕ → Y₁ → Prop := fun j y =>
    2 ^ j ≤ wR y ∧ wR y < 2 ^ (j + 1)
  have hInonempty : I.Nonempty := by
    refine ⟨0, ?_⟩
    simp [I, hm]
  have hcover : ∀ e ∈ Hat, ∃ i ∈ I, ∃ j ∈ I,
      L i (lx e) ∧ Rbucket j (ry e) := by
    intro e he
    obtain ⟨hLpos, hLupper⟩ := hweightL e he
    obtain ⟨hRpos, hRupper⟩ := hweightR e he
    obtain ⟨i, hi, hLi₁, hLi₂⟩ := dyadic_bucket_cover hm hLpos hLupper
    obtain ⟨j, hj, hRj₁, hRj₂⟩ := dyadic_bucket_cover hm hRpos hRupper
    exact ⟨i, by simpa [I] using hi, j, by simpa [I] using hj,
      by simpa [L, Rbucket] using
        ⟨⟨hLi₁, hLi₂⟩, ⟨hRj₁, hRj₂⟩⟩⟩
  have hLdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x, ¬ (L i x ∧ L j x) := by
    intro i hi j hj hne x h
    apply dyadic_bucket_disjoint hne
    simpa [L] using h
  have hRdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ y, ¬ (Rbucket i y ∧ Rbucket j y) := by
    intro i hi j hj hne y h
    apply dyadic_bucket_disjoint hne
    simpa [Rbucket] using h
  have hresult := same_weights Hat W lx ry I L Rbucket η N α hInonempty hη hNpos
    hαpos hHat hdef hcover hLdisj hRdisj
  simpa [I, L, Rbucket, pow_two, and_assoc] using hresult

/-- The numerical bound for the strict half-open bucket convention.  The extra bucket makes
the upper endpoint strict; under the side condition `8 ≤ log₂ z` it still fits the paper's
denominator `4 * log2(z)^2`. -/
theorem _root_.Games.EdgeGame.dyadic_bucket_count_strict_upper
    {z : ℝ} (hz : 0 < z) (hlog : 8 ≤ log2 z) :
    let m := Nat.ceil (Real.log (2 * z) / Real.log 2) + 1
    0 < m ∧
      ((m : ℝ) ^ 2 ≤ 2 * (log2 z) ^ 2) ∧
      2 * z < ((2 ^ m : ℕ) : ℝ) := by
  let m := Nat.ceil (Real.log (2 * z) / Real.log 2) + 1
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogz : 8 * Real.log 2 ≤ Real.log z := by
    exact (le_div_iff₀ hlog2pos).mp hlog
  have hlog2z : 0 ≤ Real.log (2 * z) := by
    rw [Real.log_mul (by norm_num) hz.ne']
    nlinarith [hlogz]
  have harg : 0 ≤ Real.log (2 * z) / Real.log 2 :=
    div_nonneg hlog2z hlog2pos.le
  have hceil := Nat.ceil_lt_add_one harg
  have harg_eq : Real.log (2 * z) / Real.log 2 = log2 z + 1 := by
    unfold log2
    rw [Real.log_mul (by norm_num) hz.ne']
    field_simp
    ring
  have hmcast : (m : ℝ) < log2 z + 3 := by
    dsimp [m]
    norm_num [Nat.cast_add, Nat.cast_one]
    linarith [hceil]
  have hmpos : 0 < m := by
    dsimp [m]
    omega
  have hmsq : (m : ℝ) ^ 2 ≤ 2 * (log2 z) ^ 2 := by
    have hmnonneg : 0 ≤ (m : ℝ) := by positivity
    nlinarith [sq_nonneg (log2 z - 3)]
  have hrex : Real.log (2 * z) / Real.log 2 < (m : ℝ) := by
    dsimp [m]
    have hceil_le : Real.log (2 * z) / Real.log 2 ≤
        (Nat.ceil (Real.log (2 * z) / Real.log 2) : ℕ) := Nat.le_ceil _
    have hceil_lt :
        ((Nat.ceil (Real.log (2 * z) / Real.log 2) : ℕ) : ℝ) <
          (Nat.ceil (Real.log (2 * z) / Real.log 2) : ℕ) + 1 := by
      norm_num
    have hceil_lt' :
        ((Nat.ceil (Real.log (2 * z) / Real.log 2) : ℕ) : ℝ) <
          ((Nat.ceil (Real.log (2 * z) / Real.log 2) + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact hceil_lt
    exact lt_of_le_of_lt hceil_le hceil_lt'
  have h2zpos : 0 < 2 * z := by positivity
  have hpowr : (2 : ℝ) ^ (Real.log (2 * z) / Real.log 2) = 2 * z := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have hmul : Real.log 2 * (Real.log (2 * z) / Real.log 2) = Real.log (2 * z) := by
      field_simp
    rw [hmul, Real.exp_log h2zpos]
  have hpowlt : (2 : ℝ) ^ (Real.log (2 * z) / Real.log 2) <
      (2 : ℝ) ^ (m : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hrex
  have hpow_nat : (2 : ℝ) ^ (m : ℝ) = ((2 ^ m : ℕ) : ℝ) := by
    norm_num [Real.rpow_natCast, Nat.cast_pow]
  refine ⟨hmpos, hmsq, ?_⟩
  calc
    2 * z = (2 : ℝ) ^ (Real.log (2 * z) / Real.log 2) := hpowr.symm
    _ < (2 : ℝ) ^ (m : ℝ) := hpowlt
    _ = ((2 ^ m : ℕ) : ℝ) := hpow_nat

/-- Lemma A.4 (`same_weights`) after choosing the bucket count from `z`. -/
theorem _root_.Games.EdgeGame.same_weights_from_z
    {F X₁ Y₁ : Type*} [Fintype F] [Fintype X₁] [Fintype Y₁]
    (Hat W : Finset F) (lx : F → X₁) (ry : F → Y₁)
    (wL : X₁ → ℕ) (wR : Y₁ → ℕ) (z η N α : ℝ)
    (hz : 0 < z) (hlog : 8 ≤ log2 z)
    (hη : 0 < η) (hNpos : 0 < N) (hαpos : 0 < α)
    (hHat : ((1 + α) / 2) * N ≤ (Hat.card : ℝ))
    (hdef : ((Hat \ W).card : ℝ) ≤ η * N)
    (hweightL : ∀ e ∈ Hat, 0 < wL (lx e) ∧ (wL (lx e) : ℝ) ≤ 2 * z)
    (hweightR : ∀ e ∈ Hat, 0 < wR (ry e) ∧ (wR (ry e) : ℝ) ≤ 2 * z) :
    let m := Nat.ceil (Real.log (2 * z) / Real.log 2) + 1
    ∃ p ∈ (Finset.range m).product (Finset.range m),
      α * N / (4 * (log2 z) ^ 2) ≤
          ((Hat.filter (fun e =>
            2 ^ p.1 ≤ wL (lx e) ∧ wL (lx e) < 2 ^ (p.1 + 1) ∧
            2 ^ p.2 ≤ wR (ry e) ∧ wR (ry e) < 2 ^ (p.2 + 1))).card : ℝ) ∧
        (((Hat.filter (fun e =>
            2 ^ p.1 ≤ wL (lx e) ∧ wL (lx e) < 2 ^ (p.1 + 1) ∧
            2 ^ p.2 ≤ wR (ry e) ∧ wR (ry e) < 2 ^ (p.2 + 1))) \
            (W.filter (fun e =>
            2 ^ p.1 ≤ wL (lx e) ∧ wL (lx e) < 2 ^ (p.1 + 1) ∧
            2 ^ p.2 ≤ wR (ry e) ∧ wR (ry e) < 2 ^ (p.2 + 1)))).card : ℝ) ≤
          2 * η * ((Hat.filter (fun e =>
            2 ^ p.1 ≤ wL (lx e) ∧ wL (lx e) < 2 ^ (p.1 + 1) ∧
            2 ^ p.2 ≤ wR (ry e) ∧ wR (ry e) < 2 ^ (p.2 + 1))).card : ℝ) := by
  let m := Nat.ceil (Real.log (2 * z) / Real.log 2) + 1
  have hnum := dyadic_bucket_count_strict_upper hz hlog
  dsimp [m] at hnum ⊢
  obtain ⟨hm, hmsq, hpow⟩ := hnum
  have hweightL' : ∀ e ∈ Hat, 0 < wL (lx e) ∧ wL (lx e) < 2 ^ m := by
    intro e he
    obtain ⟨hpos, hle⟩ := hweightL e he
    have hcast : (wL (lx e) : ℝ) < ((2 ^ m : ℕ) : ℝ) :=
      lt_of_le_of_lt hle hpow
    have hnat : wL (lx e) < 2 ^ m := by exact_mod_cast hcast
    exact ⟨hpos, hnat⟩
  have hweightR' : ∀ e ∈ Hat, 0 < wR (ry e) ∧ wR (ry e) < 2 ^ m := by
    intro e he
    obtain ⟨hpos, hle⟩ := hweightR e he
    have hcast : (wR (ry e) : ℝ) < ((2 ^ m : ℕ) : ℝ) :=
      lt_of_le_of_lt hle hpow
    have hnat : wR (ry e) < 2 ^ m := by exact_mod_cast hcast
    exact ⟨hpos, hnat⟩
  obtain ⟨p, hp, hmass, hclose⟩ := same_weights_dyadic Hat W lx ry wL wR m η N α
    hm hη hNpos hαpos hHat hdef hweightL' hweightR'
  have hA : 0 ≤ α * N := by positivity
  have hmass' : α * N / (4 * (log2 z) ^ 2) ≤
      α * N / (2 * (m : ℝ) ^ 2) := by
    apply div_le_div₀ hA le_rfl (by positivity)
    nlinarith [hmsq]
  refine ⟨p, hp, hmass'.trans hmass, hclose⟩

/-- Membership in the `i`-th cyclic label class, used in the proof of Lemma A.5 (one-to-one
rectangle).  A vertex of a projection fiber `s` of size `w` receives its rank and its rank shifted
by `w`.  Thus, when `K ≤ 2w`, every label class contains one vertex of the fiber, while a vertex
occurs in at most two classes. -/
def _root_.Games.EdgeGame.cyclicMember {V : Type*} (s : Finset V) {K : ℕ} (i : Fin K) (v : V) : Prop :=
  ∃ hv : v ∈ s,
    let r : Fin s.card := (Finset.equivFin s) ⟨v, hv⟩
    i.val = r.val ∨ i.val = r.val + s.card

/-- The `i`-th cyclic label class of the finite set `s`. -/
def _root_.Games.EdgeGame.cyclicClass {V : Type*} (s : Finset V) (K : ℕ) (i : Fin K) : Finset V :=
  s.filter (cyclicMember s i)

theorem _root_.Games.EdgeGame.cyclic_class_card
    {V : Type*} (s : Finset V) {K : ℕ} (hk2 : K ≤ 2 * s.card) (i : Fin K) :
    (cyclicClass s K i).card = 1 := by
  have hmem : ∃ v, v ∈ cyclicClass s K i := by
    by_cases hi : i.val < s.card
    · let r : Fin s.card := ⟨i.val, hi⟩
      let v : V := (Finset.equivFin s).symm r
      refine ⟨v, ?_⟩
      apply Finset.mem_filter.mpr
      refine ⟨(Finset.equivFin s).symm r |>.property, ?_⟩
      refine ⟨(Finset.equivFin s).symm r |>.property, ?_⟩
      left
      change i.val = ((Finset.equivFin s) ((Finset.equivFin s).symm r)).val
      rw [(congrArg Fin.val ((Finset.equivFin s).apply_symm_apply r))]
    · have hi' : s.card ≤ i.val := Nat.le_of_not_gt hi
      have hilower : i.val - s.card < s.card := by omega
      let r : Fin s.card := ⟨i.val - s.card, hilower⟩
      let v : V := (Finset.equivFin s).symm r
      refine ⟨v, ?_⟩
      apply Finset.mem_filter.mpr
      refine ⟨(Finset.equivFin s).symm r |>.property, ?_⟩
      refine ⟨(Finset.equivFin s).symm r |>.property, ?_⟩
      right
      have hrank : (Finset.equivFin s) ((Finset.equivFin s).symm r) = r :=
        (Finset.equivFin s).apply_symm_apply r
      change i.val = ((Finset.equivFin s) ((Finset.equivFin s).symm r)).val + s.card
      rw [hrank]
      dsimp [r]
      rw [Nat.sub_add_cancel hi']
  have hcard_pos : 0 < (cyclicClass s K i).card := Finset.card_pos.mpr hmem
  have hcard_le : (cyclicClass s K i).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro v hv w hw
    have hv' := Finset.mem_filter.mp hv
    have hw' := Finset.mem_filter.mp hw
    rcases hv'.2 with ⟨hvS, hvi⟩
    rcases hw'.2 with ⟨hwS, hwi⟩
    dsimp at hvi hwi
    have hrvlt : ((Finset.equivFin s) ⟨v, hvS⟩).val < s.card :=
      (Finset.equivFin s) ⟨v, hvS⟩ |>.isLt
    have hrwlt : ((Finset.equivFin s) ⟨w, hwS⟩).val < s.card :=
      (Finset.equivFin s) ⟨w, hwS⟩ |>.isLt
    have hval : (Finset.equivFin s) ⟨v, hvS⟩ =
        (Finset.equivFin s) ⟨w, hwS⟩ := by
      apply Fin.ext
      rcases hvi with hvi | hvi <;> rcases hwi with hwi | hwi <;> omega
    have hsub : (⟨v, hvS⟩ : {v // v ∈ s}) = ⟨w, hwS⟩ :=
      (Finset.equivFin s).injective hval
    exact congrArg Subtype.val hsub
  omega

/-- The fiber of `π` over `x` within `S`. -/
def _root_.Games.EdgeGame.projectionFiber {V X : Type*} (S : Finset V) (π : V → X) (x : X) : Finset V :=
  S.filter (fun v => π v = x)

/-- The `i`-th cyclic family of `S`: the union over all fibers of `π` of their `i`-th cyclic
label classes. -/
def _root_.Games.EdgeGame.cyclicFamily {V X : Type*} (S : Finset V) (π : V → X) (K : ℕ) (i : Fin K) : Finset V :=
  (S.image π).biUnion (fun x => cyclicClass (projectionFiber S π x) K i)

/-- Membership in the `i`-th exact rank class, used in the finite small-ratio case.  Unlike the
cyclic classes, these classes use one rank per projection fiber and therefore partition the
carrier without a lower bound on every fiber. -/
def _root_.Games.EdgeGame.rankMember {V : Type*} (s : Finset V) {K : ℕ} (i : Fin K) (v : V) : Prop :=
  ∃ hv : v ∈ s,
    let r : Fin s.card := (Finset.equivFin s) ⟨v, hv⟩
    i.val = r.val

/-- The `i`-th exact rank class of the finite set `s` (at most one element). -/
def _root_.Games.EdgeGame.rankClass {V : Type*} (s : Finset V) (K : ℕ) (i : Fin K) : Finset V :=
  s.filter (rankMember s i)

/-- The `i`-th rank family of `S`: the union over all fibers of `π` of their `i`-th rank
classes. -/
def _root_.Games.EdgeGame.rankFamily {V X : Type*} (S : Finset V) (π : V → X) (K : ℕ) (i : Fin K) : Finset V :=
  (S.image π).biUnion (fun x => rankClass (projectionFiber S π x) K i)

theorem _root_.Games.EdgeGame.rank_class_subset
    {V : Type*} (s : Finset V) {K : ℕ} (i : Fin K) :
    rankClass s K i ⊆ s := by
  intro v hv
  exact (Finset.mem_filter.mp (by simpa [rankClass] using hv)).1

theorem _root_.Games.EdgeGame.rank_class_card_le_one
    {V : Type*} (s : Finset V) {K : ℕ} (i : Fin K) :
    (rankClass s K i).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro v hv w hw
  rcases (Finset.mem_filter.mp (by simpa [rankClass] using hv)) with
    ⟨_, ⟨hvS, hvi⟩⟩
  rcases (Finset.mem_filter.mp (by simpa [rankClass] using hw)) with
    ⟨_, ⟨hwS, hwi⟩⟩
  have hval : (Finset.equivFin s) ⟨v, hvS⟩ =
      (Finset.equivFin s) ⟨w, hwS⟩ := by
    apply Fin.ext
    exact hvi.symm.trans hwi
  have hsub : (⟨v, hvS⟩ : {v // v ∈ s}) = ⟨w, hwS⟩ :=
    (Finset.equivFin s).injective hval
  exact congrArg Subtype.val hsub

theorem _root_.Games.EdgeGame.rank_family_subset
    {V X : Type*} (S : Finset V) (π : V → X) {K : ℕ} (i : Fin K) :
    rankFamily S π K i ⊆ S := by
  intro v hv
  rw [rankFamily, Finset.mem_biUnion] at hv
  obtain ⟨x, hx, hv⟩ := hv
  have hv' := rank_class_subset (projectionFiber S π x) i
    (by simpa [rankClass] using hv)
  exact (Finset.mem_filter.mp hv').1

theorem _root_.Games.EdgeGame.rank_family_covers
    {V X : Type*} (S : Finset V) (π : V → X) {K : ℕ}
    (hK : ∀ x ∈ S.image π, (projectionFiber S π x).card ≤ K) :
    ∀ v ∈ S, ∃ i : Fin K, v ∈ rankFamily S π K i := by
  intro v hv
  have hx : π v ∈ S.image π := Finset.mem_image.mpr ⟨v, hv, rfl⟩
  let f := projectionFiber S π (π v)
  have hvf : v ∈ f := by simp [f, projectionFiber, hv]
  let r : Fin f.card := (Finset.equivFin f) ⟨v, hvf⟩
  have hri : r.val < K := lt_of_lt_of_le r.isLt (hK (π v) hx)
  let i : Fin K := ⟨r.val, hri⟩
  refine ⟨i, ?_⟩
  rw [rankFamily, Finset.mem_biUnion]
  refine ⟨π v, hx, ?_⟩
  apply Finset.mem_filter.mpr
  constructor
  · simpa [f] using hvf
  · refine ⟨hvf, ?_⟩
    change i.val = r.val
    rfl

theorem _root_.Games.EdgeGame.rank_family_pairwise_projection
    {V X : Type*} (S : Finset V) (π : V → X) {K : ℕ} (i : Fin K)
    {v w : V} (hv : v ∈ rankFamily S π K i) (hw : w ∈ rankFamily S π K i)
    (hπ : π v = π w) : v = w := by
  rw [rankFamily, Finset.mem_biUnion] at hv hw
  obtain ⟨x, hx, hv⟩ := hv
  obtain ⟨y, hy, hw⟩ := hw
  have hv' : v ∈ projectionFiber S π x ∧
      rankMember (projectionFiber S π x) i v := by
    simpa [rankClass] using hv
  have hw' : w ∈ projectionFiber S π y ∧
      rankMember (projectionFiber S π y) i w := by
    simpa [rankClass] using hw
  have hxv := Finset.mem_filter.mp hv'.1
  have hyw := Finset.mem_filter.mp hw'.1
  have hxy : x = y := hxv.2.symm.trans (hπ.trans hyw.2)
  subst y
  rcases hv'.2 with ⟨hvS, hvi⟩
  rcases hw'.2 with ⟨hwS, hwi⟩
  have hval : (Finset.equivFin (projectionFiber S π x))
      ⟨v, hvS⟩ = (Finset.equivFin (projectionFiber S π x)) ⟨w, hwS⟩ := by
    apply Fin.ext
    exact hvi.symm.trans hwi
  have hsub : (⟨v, hvS⟩ :
      {v // v ∈ projectionFiber S π x}) = ⟨w, hwS⟩ :=
    (Finset.equivFin (projectionFiber S π x)).injective hval
  exact congrArg Subtype.val hsub

theorem _root_.Games.EdgeGame.rank_family_label_card_le_one
    {V X : Type*} (S : Finset V) (π : V → X) {K : ℕ}
    (hK : ∀ x ∈ S.image π, (projectionFiber S π x).card ≤ K) (v : V) :
    (Finset.univ.filter (fun i : Fin K => v ∈ rankFamily S π K i)).card ≤ 1 := by
  by_cases hv : v ∈ S
  · have hx : π v ∈ S.image π := Finset.mem_image.mpr ⟨v, hv, rfl⟩
    let f := projectionFiber S π (π v)
    have hvf : v ∈ f := by simp [f, projectionFiber, hv]
    let r : Fin f.card := (Finset.equivFin f) ⟨v, hvf⟩
    have hri : r.val < K := lt_of_lt_of_le r.isLt (hK (π v) hx)
    let a : Fin K := ⟨r.val, hri⟩
    have hsub :
        (Finset.univ.filter (fun i : Fin K => v ∈ rankFamily S π K i)) ⊆ {a} := by
      intro i hi
      have hi' := Finset.mem_filter.mp hi
      have hiv : v ∈ rankFamily S π K i := hi'.2
      change v ∈ (S.image π).biUnion
        (fun x => rankClass (projectionFiber S π x) K i) at hiv
      rw [Finset.mem_biUnion] at hiv
      obtain ⟨x, hx', hclass⟩ := hiv
      have hclass' := rank_class_subset (projectionFiber S π x) i hclass
      have hxv := Finset.mem_filter.mp hclass'
      have hxeq : x = π v := hxv.2.symm
      subst x
      have hrank : rankMember f i v := by
        have hclass' : v ∈ f ∧ rankMember f i v := by
          simpa [f, rankClass] using hclass
        exact hclass'.2
      rcases hrank with ⟨hvf', hcase⟩
      dsimp at hcase
      apply Finset.mem_singleton.mpr
      apply Fin.ext
      exact hcase
    exact (Finset.card_le_card hsub).trans (by simp)
  · have hnone : ∀ i : Fin K, v ∉ rankFamily S π K i := by
      intro i hi
      exact hv (rank_family_subset S π i hi)
    have hempty :
        (Finset.univ.filter (fun i : Fin K => v ∈ rankFamily S π K i)) = ∅ := by
      ext i
      simp [hnone i]
    rw [hempty]
    simp

omit [Nonempty E] in
theorem _root_.Games.EdgeGame.CoordinateEmbedding.bucket_left_fiber
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (i s : Fin k)
    (emb : CoordinateEmbedding R i) (p : ℕ × ℕ) (x : X)
    (hxmax : (leftWeight R s emb x : ℝ) ≤ 2 * z)
    (hx : 2 ^ p.1 ≤ leftWeight R s emb x ∧
      leftWeight R s emb x < 2 ^ (p.1 + 1)) :
    (projectionFiber
        (((Finset.univ : Finset X).filter (fun v =>
          (2 ^ p.1 ≤ leftWeight R s emb (emb.left v s) ∧
            leftWeight R s emb (emb.left v s) < 2 ^ (p.1 + 1)) ∧
          (leftWeight R s emb (emb.left v s) : ℝ) ≤ 2 * z)).image emb.left)
        (fun v : Fin k → X => v s) x).card =
      leftWeight R s emb x := by
  have hleft : Function.Injective emb.left := emb.left_injective R i
  have hfilter :
      projectionFiber
          (((Finset.univ : Finset X).filter (fun v =>
            (2 ^ p.1 ≤ leftWeight R s emb (emb.left v s) ∧
              leftWeight R s emb (emb.left v s) < 2 ^ (p.1 + 1)) ∧
            (leftWeight R s emb (emb.left v s) : ℝ) ≤ 2 * z)).image emb.left)
          (fun v : Fin k → X => v s) x =
        ((Finset.univ : Finset X).filter (fun v => emb.left v s = x)).image emb.left := by
    ext v
    constructor
    · intro hv
      obtain ⟨v₀, hv₀, hv_eq⟩ := Finset.mem_image.mp
        (Finset.mem_filter.mp hv).1
      apply Finset.mem_image.mpr
      refine ⟨v₀, ?_, hv_eq⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have hvproj := (Finset.mem_filter.mp hv).2
      have hcoord : emb.left v₀ s = x := by
        calc
          emb.left v₀ s = v s := congrFun hv_eq s
          _ = x := hvproj
      exact hcoord
    · intro hv
      obtain ⟨v₀, hv₀, hv_eq⟩ := Finset.mem_image.mp hv
      have hcoord : emb.left v₀ s = x := (Finset.mem_filter.mp hv₀).2
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_image.mpr
        refine ⟨v₀, ?_, hv_eq⟩
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        constructor
        · simpa [hcoord] using hx
        · simpa [hcoord] using hxmax
      · calc
          v s = emb.left v₀ s := (congrFun hv_eq s).symm
          _ = x := hcoord
  rw [hfilter]
  rw [Finset.card_image_iff.mpr]
  · rfl
  · intro a ha b hb hab
    exact hleft hab

omit [Nonempty E] in
theorem _root_.Games.EdgeGame.CoordinateEmbedding.bucket_right_fiber
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (i s : Fin k)
    (emb : CoordinateEmbedding R i) (p : ℕ × ℕ) (y : Y)
    (hymax : (rightWeight R s emb y : ℝ) ≤ 2 * z)
    (hy : 2 ^ p.2 ≤ rightWeight R s emb y ∧
      rightWeight R s emb y < 2 ^ (p.2 + 1)) :
    (projectionFiber
        (((Finset.univ : Finset Y).filter (fun v =>
          (2 ^ p.2 ≤ rightWeight R s emb (emb.right v s) ∧
            rightWeight R s emb (emb.right v s) < 2 ^ (p.2 + 1)) ∧
          (rightWeight R s emb (emb.right v s) : ℝ) ≤ 2 * z)).image emb.right)
        (fun v : Fin k → Y => v s) y).card =
      rightWeight R s emb y := by
  have hright : Function.Injective emb.right := emb.right_injective R i
  have hfilter :
      projectionFiber
          (((Finset.univ : Finset Y).filter (fun v =>
            (2 ^ p.2 ≤ rightWeight R s emb (emb.right v s) ∧
              rightWeight R s emb (emb.right v s) < 2 ^ (p.2 + 1)) ∧
            (rightWeight R s emb (emb.right v s) : ℝ) ≤ 2 * z)).image emb.right)
          (fun v : Fin k → Y => v s) y =
        ((Finset.univ : Finset Y).filter (fun v => emb.right v s = y)).image emb.right := by
    ext v
    constructor
    · intro hv
      obtain ⟨v₀, hv₀, hv_eq⟩ := Finset.mem_image.mp
        (Finset.mem_filter.mp hv).1
      apply Finset.mem_image.mpr
      refine ⟨v₀, ?_, hv_eq⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have hvproj := (Finset.mem_filter.mp hv).2
      have hcoord : emb.right v₀ s = y := by
        calc
          emb.right v₀ s = v s := congrFun hv_eq s
          _ = y := hvproj
      exact hcoord
    · intro hv
      obtain ⟨v₀, hv₀, hv_eq⟩ := Finset.mem_image.mp hv
      have hcoord : emb.right v₀ s = y := (Finset.mem_filter.mp hv₀).2
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_image.mpr
        refine ⟨v₀, ?_, hv_eq⟩
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        constructor
        · simpa [hcoord] using hy
        · simpa [hcoord] using hymax
      · calc
          v s = emb.right v₀ s := (congrFun hv_eq s).symm
          _ = y := hcoord
  rw [hfilter]
  rw [Finset.card_image_iff.mpr]
  · rfl
  · intro a ha b hb hab
    exact hright hab

theorem _root_.Games.EdgeGame.projection_fiber_pairwise_disjoint
    {V X : Type*} (S : Finset V) (π : V → X) :
    (↑(S.image π) : Set X).PairwiseDisjoint (projectionFiber S π) := by
  rw [Finset.pairwiseDisjoint_iff]
  intro x hx y hy hxy
  rcases Set.nonempty_def.mp hxy with ⟨v, hv⟩
  have hv' : v ∈ projectionFiber S π x ∧ v ∈ projectionFiber S π y := by
    simpa using hv
  have hxv := Finset.mem_filter.mp hv'.1
  have hyv := Finset.mem_filter.mp hv'.2
  exact hxv.2.symm.trans hyv.2

theorem _root_.Games.EdgeGame.cyclic_family_card
    {V X : Type*} (S : Finset V) (π : V → X) {K : ℕ} (i : Fin K)
    (hK : ∀ x ∈ S.image π, K ≤ 2 * (projectionFiber S π x).card) :
    (cyclicFamily S π K i).card = (S.image π).card := by
  rw [cyclicFamily, Finset.card_biUnion]
  · calc
      (∑ x ∈ S.image π, (cyclicClass (projectionFiber S π x) K i).card) =
          ∑ _x ∈ S.image π, 1 := by
        apply Finset.sum_congr rfl
        intro x hx
        exact cyclic_class_card (projectionFiber S π x) (hK x hx) i
      _ = (S.image π).card := by simp
  · rw [Finset.pairwiseDisjoint_iff]
    intro x hx y hy hxy
    rcases Set.nonempty_def.mp hxy with ⟨v, hv⟩
    have hv' : v ∈ cyclicClass (projectionFiber S π x) K i ∧
        v ∈ cyclicClass (projectionFiber S π y) K i := by
      simpa using hv
    have hvx : v ∈ projectionFiber S π x := by
      exact (Finset.mem_filter.mp (by simpa [cyclicClass] using hv'.1)).1
    have hvy : v ∈ projectionFiber S π y := by
      exact (Finset.mem_filter.mp (by simpa [cyclicClass] using hv'.2)).1
    have hxv := Finset.mem_filter.mp hvx
    have hyv := Finset.mem_filter.mp hvy
    exact hxv.2.symm.trans hyv.2

theorem _root_.Games.EdgeGame.cyclic_class_subset
    {V : Type*} (s : Finset V) {K : ℕ} (i : Fin K) :
    cyclicClass s K i ⊆ s := by
  intro v hv
  exact (Finset.mem_filter.mp (by simpa [cyclicClass] using hv)).1

theorem _root_.Games.EdgeGame.cyclic_family_subset
    {V X : Type*} (S : Finset V) (π : V → X) {K : ℕ} (i : Fin K) :
    cyclicFamily S π K i ⊆ S := by
  intro v hv
  rw [cyclicFamily, Finset.mem_biUnion] at hv
  obtain ⟨x, hx, hv⟩ := hv
  have hv' : v ∈ projectionFiber S π x ∧ cyclicMember (projectionFiber S π x) i v := by
    simpa [cyclicClass] using hv
  exact (Finset.mem_filter.mp hv'.1).1

theorem _root_.Games.EdgeGame.cyclic_family_covers
    {V X : Type*} (S : Finset V) (π : V → X) {K : ℕ}
    (hK : ∀ x ∈ S.image π, (projectionFiber S π x).card ≤ K) :
    ∀ v ∈ S, ∃ i : Fin K, v ∈ cyclicFamily S π K i := by
  intro v hv
  have hx : π v ∈ S.image π := Finset.mem_image.mpr ⟨v, hv, rfl⟩
  let f := projectionFiber S π (π v)
  have hvf : v ∈ f := by
    simp [f, projectionFiber, hv]
  let r : Fin f.card := (Finset.equivFin f) ⟨v, hvf⟩
  have hri : r.val < K := lt_of_lt_of_le r.isLt (hK (π v) hx)
  let i : Fin K := ⟨r.val, hri⟩
  refine ⟨i, ?_⟩
  rw [cyclicFamily, Finset.mem_biUnion]
  refine ⟨π v, hx, ?_⟩
  apply Finset.mem_filter.mpr
  constructor
  · simpa [f] using hvf
  · have hcyc : cyclicMember f i v := by
      refine ⟨hvf, ?_⟩
      left
      change i.val = r.val
      rfl
    simpa [f] using hcyc

theorem _root_.Games.EdgeGame.cyclic_family_pairwise_projection
    {V X : Type*} (S : Finset V) (π : V → X) {K : ℕ} (i : Fin K)
    {v w : V} (hv : v ∈ cyclicFamily S π K i) (hw : w ∈ cyclicFamily S π K i)
    (hπ : π v = π w) : v = w := by
  rw [cyclicFamily, Finset.mem_biUnion] at hv hw
  obtain ⟨x, hx, hv⟩ := hv
  obtain ⟨y, hy, hw⟩ := hw
  have hv' : v ∈ projectionFiber S π x ∧ cyclicMember (projectionFiber S π x) i v := by
    simpa [cyclicClass] using hv
  have hw' : w ∈ projectionFiber S π y ∧ cyclicMember (projectionFiber S π y) i w := by
    simpa [cyclicClass] using hw
  have hxv := Finset.mem_filter.mp hv'.1
  have hyw := Finset.mem_filter.mp hw'.1
  have hxy : x = y := hxv.2.symm.trans (hπ.trans hyw.2)
  subst y
  rcases hv'.2 with ⟨hvS, hvi⟩
  rcases hw'.2 with ⟨hwS, hwi⟩
  dsimp at hvi hwi
  have hrvlt : ((Finset.equivFin (projectionFiber S π x))
      ⟨v, hvS⟩).val < (projectionFiber S π x).card :=
    (Finset.equivFin (projectionFiber S π x)) ⟨v, hvS⟩ |>.isLt
  have hrwlt : ((Finset.equivFin (projectionFiber S π x))
      ⟨w, hwS⟩).val < (projectionFiber S π x).card :=
    (Finset.equivFin (projectionFiber S π x)) ⟨w, hwS⟩ |>.isLt
  have hval : (Finset.equivFin (projectionFiber S π x)) ⟨v, hvS⟩ =
      (Finset.equivFin (projectionFiber S π x)) ⟨w, hwS⟩ := by
    apply Fin.ext
    rcases hvi with hvi | hvi <;> rcases hwi with hwi | hwi <;> omega
  have hsub : (⟨v, hvS⟩ : {v // v ∈ projectionFiber S π x}) = ⟨w, hwS⟩ :=
    (Finset.equivFin (projectionFiber S π x)).injective hval
  exact congrArg Subtype.val hsub

theorem _root_.Games.EdgeGame.cyclic_family_label_card_le_two
    {V X : Type*} (S : Finset V) (π : V → X) {K : ℕ}
    (hK : ∀ x ∈ S.image π, (projectionFiber S π x).card ≤ K) (v : V) :
    (Finset.univ.filter (fun i : Fin K => v ∈ cyclicFamily S π K i)).card ≤ 2 := by
  by_cases hv : v ∈ S
  · have hx : π v ∈ S.image π := Finset.mem_image.mpr ⟨v, hv, rfl⟩
    let f := projectionFiber S π (π v)
    have hvf : v ∈ f := by simp [f, projectionFiber, hv]
    let r : Fin f.card := (Finset.equivFin f) ⟨v, hvf⟩
    have hri : r.val < K := lt_of_lt_of_le r.isLt (hK (π v) hx)
    let a : Fin K := ⟨r.val, hri⟩
    let labels : Finset (Fin K) :=
      {a} ∪ if h : r.val + f.card < K then {⟨r.val + f.card, h⟩} else ∅
    have hsub :
        (Finset.univ.filter (fun i : Fin K => v ∈ cyclicFamily S π K i)) ⊆ labels := by
      intro i hi
      have hi' := Finset.mem_filter.mp hi
      have hiv : v ∈ cyclicFamily S π K i := hi'.2
      change v ∈ (S.image π).biUnion
        (fun x => cyclicClass (projectionFiber S π x) K i) at hiv
      rw [Finset.mem_biUnion] at hiv
      obtain ⟨x, hx', hclass⟩ := hiv
      have hclass' := cyclic_class_subset (projectionFiber S π x) i hclass
      have hxv := Finset.mem_filter.mp hclass'
      have hxeq : x = π v := hxv.2.symm
      subst x
      have hcyc : cyclicMember f i v := by
        have hclass' : v ∈ f ∧ cyclicMember f i v := by
          simpa [f, cyclicClass] using hclass
        exact hclass'.2
      rcases hcyc with ⟨hvf', hcase⟩
      dsimp at hcase
      rcases hcase with hcase | hcase
      · apply Finset.mem_union_left
        apply Finset.mem_singleton.mpr
        apply Fin.ext
        exact hcase
      · have hlt : r.val + f.card < K := by
          rw [← hcase]
          exact i.isLt
        apply Finset.mem_union_right
        simp [hlt]
        apply Fin.ext
        exact hcase
    have hcard : labels.card ≤ 2 := by
      by_cases hlt : r.val + f.card < K
      · let b : Fin K := ⟨r.val + f.card, hlt⟩
        simpa [labels, hlt, b] using (Finset.card_le_two (a := a) (b := b))
      · simp [labels, hlt]
    exact (Finset.card_le_card hsub).trans hcard
  · have hnone : ∀ i : Fin K, v ∉ cyclicFamily S π K i := by
      intro i hi
      exact hv (cyclic_family_subset S π i hi)
    have hempty :
        (Finset.univ.filter (fun i : Fin K => v ∈ cyclicFamily S π K i)) = ∅ := by
      ext i
      simp [hnone i]
    rw [hempty]
    simp

theorem _root_.Games.EdgeGame.sum_card_filter_le_of_label_count
    {E I : Type*} (H : Finset E) (P : Finset I) (q : I → E → Prop)
    (dq : ∀ i e, Decidable (q i e)) (c : ℕ)
    (hcount : ∀ e ∈ H,
      (@Finset.filter I (fun i => q i e) (fun i => dq i e) P).card ≤ c) :
    ∑ i ∈ P, (@Finset.filter E (q i) (dq i) H).card ≤ c * H.card := by
  calc
    ∑ i ∈ P, (@Finset.filter E (q i) (dq i) H).card =
        ∑ e ∈ H, (@Finset.filter I (fun i => q i e) (fun i => dq i e) P).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    _ ≤ ∑ e ∈ H, c := by
      apply Finset.sum_le_sum
      intro e he
      exact hcount e he
    _ = c * H.card := by simp [Nat.mul_comm]

theorem _root_.Games.EdgeGame.card_le_mul_card_image_of_fiber_bound
    {V X : Type*} (S : Finset V) (π : V → X) (K : ℕ)
    (hK : ∀ x ∈ S.image π, (projectionFiber S π x).card ≤ K) :
    S.card ≤ K * (S.image π).card := by
  have hunion : (S.image π).biUnion (projectionFiber S π) = S := by
    ext v
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨x, hx, hv⟩
      exact (Finset.mem_filter.mp hv).1
    · intro hv
      exact ⟨π v, Finset.mem_image.mpr ⟨v, hv, rfl⟩,
        Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
  calc
    S.card = ((S.image π).biUnion (projectionFiber S π)).card := hunion.symm ▸ rfl
    _ = ∑ x ∈ S.image π, (projectionFiber S π x).card :=
      Finset.card_biUnion (projection_fiber_pairwise_disjoint S π)
    _ ≤ ∑ _x ∈ S.image π, K := by
      apply Finset.sum_le_sum
      intro x hx
      exact hK x hx
    _ = K * (S.image π).card := by simp [Nat.mul_comm]

/-- The finite small-ratio selector.  Exact ranks partition the intact carrier, so this case does
not need the lower-fiber hypothesis used by the dyadic cyclic selector. -/
theorem _root_.Games.EdgeGame.one_to_one_rect_exact_rank
    {E V U X Y : Type*}
    (Hat W : Finset E) (left : E → V) (right : E → U)
    (px : V → X) (py : U → Y) (S : Finset V) (T : Finset U)
    (Kx Ky : ℕ) (N ε : ℝ)
    (hHatST : ∀ e ∈ Hat, left e ∈ S ∧ right e ∈ T)
    (hNpos : 0 < N) (hε : 0 < ε) (hεsmall : ε < 1 / 23)
    (hHat : (1 - 4 * ε) * N ≤ (Hat.card : ℝ))
    (hdef : ((Hat \ W).card : ℝ) ≤ 2 * ε * N)
    (hKxpos : 0 < Kx) (hKypos : 0 < Ky)
    (hKxupper : ∀ x ∈ S.image px, (projectionFiber S px x).card ≤ Kx)
    (hKyupper : ∀ y ∈ T.image py, (projectionFiber T py y).card ≤ Ky) :
    ∃ i : Fin Kx, ∃ j : Fin Ky,
      let M := rankFamily S px Kx i
      let Nset := rankFamily T py Ky j
      (∀ v w, v ∈ M → w ∈ M → px v = px w → v = w) ∧
      (∀ v w, v ∈ Nset → w ∈ Nset → py v = py w → v = w) ∧
      (7 / 8 - 4 * ε) * N / ((Kx : ℝ) * (Ky : ℝ)) ≤
        ((Hat.filter (fun e => left e ∈ M ∧ right e ∈ Nset)).card : ℝ) ∧
      (((Hat.filter (fun e => left e ∈ M ∧ right e ∈ Nset)) \
          (W.filter (fun e => left e ∈ M ∧ right e ∈ Nset))).card : ℝ) ≤
        16 * ε * ((Hat.filter (fun e => left e ∈ M ∧ right e ∈ Nset)).card : ℝ) := by
  classical
  let P : Finset (Fin Kx × Fin Ky) :=
    (Finset.univ : Finset (Fin Kx)).product (Finset.univ : Finset (Fin Ky))
  let M : Fin Kx → Finset V := fun i => rankFamily S px Kx i
  let Nset : Fin Ky → Finset U := fun j => rankFamily T py Ky j
  let q : (Fin Kx × Fin Ky) → E → Prop := fun p e =>
    left e ∈ M p.1 ∧ right e ∈ Nset p.2
  let dq : ∀ p e, Decidable (q p e) := fun p e => Classical.propDecidable (q p e)
  let pair : (Fin Kx × Fin Ky) → Finset E := fun p =>
    Hat.filter (q p)
  let D : Finset E := Hat \ W
  have hP : P.Nonempty := by
    refine ⟨(⟨0, hKxpos⟩, ⟨0, hKypos⟩), ?_⟩
    simp [P]
  have hpair_union : P.biUnion pair = Hat := by
    ext e
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨p, hp, he⟩
      exact (Finset.mem_filter.mp he).1
    · intro he
      have heST := hHatST e he
      obtain ⟨i, hi⟩ := rank_family_covers S px hKxupper (left e) heST.1
      obtain ⟨j, hj⟩ := rank_family_covers T py hKyupper (right e) heST.2
      exact ⟨(i, j), by simp [P], Finset.mem_filter.mpr ⟨he, ⟨hi, hj⟩⟩⟩
  have hpair_disjoint :
      (↑P : Set (Fin Kx × Fin Ky)).PairwiseDisjoint pair := by
    rw [Finset.pairwiseDisjoint_iff]
    intro p hp q' hq hxy
    rcases Set.nonempty_def.mp hxy with ⟨e, he⟩
    have he' : e ∈ pair p ∧ e ∈ pair q' := by simpa using he
    have hep := Finset.mem_filter.mp he'.1
    have heq := Finset.mem_filter.mp he'.2
    have hleftCard :
        (Finset.univ.filter (fun i : Fin Kx => left e ∈ M i)).card ≤ 1 := by
      simpa [M] using rank_family_label_card_le_one S px hKxupper (left e)
    have hrightCard :
        (Finset.univ.filter (fun j : Fin Ky => right e ∈ Nset j)).card ≤ 1 := by
      simpa [Nset] using rank_family_label_card_le_one T py hKyupper (right e)
    have hp1 : p.1 ∈ Finset.univ.filter (fun i : Fin Kx => left e ∈ M i) := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hep.2.1⟩
    have hq1 : q'.1 ∈ Finset.univ.filter (fun i : Fin Kx => left e ∈ M i) := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.2.1⟩
    have hp2 : p.2 ∈ Finset.univ.filter (fun j : Fin Ky => right e ∈ Nset j) := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hep.2.2⟩
    have hq2 : q'.2 ∈ Finset.univ.filter (fun j : Fin Ky => right e ∈ Nset j) := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.2.2⟩
    have hpq1 : p.1 = q'.1 := Finset.card_le_one.mp hleftCard p.1 hp1 q'.1 hq1
    have hpq2 : p.2 = q'.2 := Finset.card_le_one.mp hrightCard p.2 hp2 q'.2 hq2
    exact Prod.ext hpq1 hpq2
  have hpair_sum_nat : ∑ p ∈ P, (pair p).card = Hat.card := by
    rw [← hpair_union, Finset.card_biUnion hpair_disjoint]
  have hpair_sum : (Hat.card : ℝ) = ∑ p ∈ P, ((pair p).card : ℝ) := by
    exact_mod_cast hpair_sum_nat.symm
  have hdiff_count : ∀ e ∈ D,
      (@Finset.filter (Fin Kx × Fin Ky) (fun p => q p e) (fun p => dq p e) P).card ≤ 1 := by
    intro e he
    have hfilter :
        @Finset.filter (Fin Kx × Fin Ky) (fun p => q p e) (fun p => dq p e) P =
          (Finset.univ.filter (fun i : Fin Kx => left e ∈ M i)).product
            (Finset.univ.filter (fun j : Fin Ky => right e ∈ Nset j)) := by
      ext p
      simp [P, q]
    have hleftCard :
        (Finset.univ.filter (fun i : Fin Kx => left e ∈ M i)).card ≤ 1 := by
      simpa [M] using rank_family_label_card_le_one S px hKxupper (left e)
    have hrightCard :
        (Finset.univ.filter (fun j : Fin Ky => right e ∈ Nset j)).card ≤ 1 := by
      simpa [Nset] using rank_family_label_card_le_one T py hKyupper (right e)
    calc
      (@Finset.filter (Fin Kx × Fin Ky) (fun p => q p e) (fun p => dq p e) P).card =
          ((Finset.univ.filter (fun i : Fin Kx => left e ∈ M i)).product
            (Finset.univ.filter (fun j : Fin Ky => right e ∈ Nset j))).card := by
        rw [hfilter]
      _ = (Finset.univ.filter (fun i : Fin Kx => left e ∈ M i)).card *
          (Finset.univ.filter (fun j : Fin Ky => right e ∈ Nset j)).card := by
        simp [Finset.card_product]
      _ ≤ 1 := by nlinarith
  have hdiff_sum_nat :
      ∑ p ∈ P, (@Finset.filter E (q p) (dq p) D).card ≤ D.card := by
    simpa using
      (@sum_card_filter_le_of_label_count E (Fin Kx × Fin Ky) D P q dq 1 hdiff_count)
  have hdiff_sum :
      ∑ p ∈ P, ((@Finset.filter E (q p) (dq p) D).card : ℝ) ≤ 2 * ε * N := by
    have hdiff_sum' :
        ∑ p ∈ P, ((@Finset.filter E (q p) (dq p) D).card : ℝ) ≤ (D.card : ℝ) := by
      exact_mod_cast hdiff_sum_nat
    have hD : (D.card : ℝ) ≤ 2 * ε * N := by
      simpa [D] using hdef
    exact hdiff_sum'.trans hD
  let Bad : Finset (Fin Kx × Fin Ky) := P.filter
    (fun p => ¬ ((@Finset.filter E (q p) (dq p) D).card : ℝ) ≤
      16 * ε * ((pair p).card : ℝ))
  have hBad_sub : Bad ⊆ P := Finset.filter_subset _ _
  have hBad_charge :
      16 * ε * (∑ p ∈ Bad, ((pair p).card : ℝ)) ≤ 2 * ε * N := by
    calc
      16 * ε * (∑ p ∈ Bad, ((pair p).card : ℝ)) =
          ∑ p ∈ Bad, (16 * ε * ((pair p).card : ℝ)) := by
            rw [Finset.mul_sum]
      _ ≤ ∑ p ∈ Bad, ((@Finset.filter E (q p) (dq p) D).card : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        exact (not_le.mp (Finset.mem_filter.mp hp).2).le
      _ ≤ ∑ p ∈ P, ((@Finset.filter E (q p) (dq p) D).card : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hBad_sub
        intro p hp hnot
        positivity
      _ ≤ 2 * ε * N := hdiff_sum
  have hBad_card :
      (∑ p ∈ Bad, ((pair p).card : ℝ)) ≤ N / 8 := by
    have hεmul :
        ε * (16 * (∑ p ∈ Bad, ((pair p).card : ℝ))) ≤ ε * (2 * N) := by
      nlinarith [hBad_charge]
    have hcancel := le_of_mul_le_mul_left hεmul hε
    nlinarith
  let Good : Finset (Fin Kx × Fin Ky) := P \ Bad
  have hGood_sum :
      (7 / 8 - 4 * ε) * N ≤ ∑ p ∈ Good, ((pair p).card : ℝ) := by
    have hsplit :
        (∑ p ∈ Good, ((pair p).card : ℝ)) +
            ∑ p ∈ Bad, ((pair p).card : ℝ) =
          ∑ p ∈ P, ((pair p).card : ℝ) := by
      rw [← Finset.sum_sdiff hBad_sub]
    rw [← hpair_sum] at hsplit
    linarith [hHat, hBad_card]
  have hGood_nonempty : Good.Nonempty := by
    by_contra hne
    have hzero : Good = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hzero, Finset.sum_empty] at hGood_sum
    nlinarith [hεsmall, hNpos]
  have hpairCountNat : P.card = Kx * Ky := by
    simp [P]
  have hpairCount : (P.card : ℝ) = (Kx : ℝ) * (Ky : ℝ) := by
    exact_mod_cast hpairCountNat
  have hden : 0 < (Kx : ℝ) * (Ky : ℝ) := by
    exact mul_pos (by exact_mod_cast hKxpos) (by exact_mod_cast hKypos)
  have hGood_pair : ∃ p ∈ Good,
      (7 / 8 - 4 * ε) * N / ((Kx : ℝ) * (Ky : ℝ)) ≤ (pair p).card := by
    by_contra hnone
    push Not at hnone
    have hlt : ∀ p ∈ Good,
        ((pair p).card : ℝ) < (7 / 8 - 4 * ε) * N /
          ((Kx : ℝ) * (Ky : ℝ)) := by
      intro p hp
      exact hnone p hp
    have hsumlt : ∑ p ∈ Good, ((pair p).card : ℝ) <
        ∑ p ∈ Good, (7 / 8 - 4 * ε) * N /
          ((Kx : ℝ) * (Ky : ℝ)) := by
      exact Finset.sum_lt_sum_of_nonempty hGood_nonempty hlt
    have hsumconst :
        (∑ p ∈ Good, (7 / 8 - 4 * ε) * N /
          ((Kx : ℝ) * (Ky : ℝ))) ≤ (7 / 8 - 4 * ε) * N := by
      have hGoodSub : Good ⊆ P := Finset.sdiff_subset
      have hcoeff : 0 ≤ 7 / 8 - 4 * ε := by
        nlinarith [hεsmall]
      have hsumsub :
          (∑ p ∈ Good, (7 / 8 - 4 * ε) * N /
            ((Kx : ℝ) * (Ky : ℝ))) ≤
            ∑ p ∈ P, (7 / 8 - 4 * ε) * N /
              ((Kx : ℝ) * (Ky : ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hGoodSub
        intro p hp hnot
        exact div_nonneg (mul_nonneg hcoeff (le_of_lt hNpos)) hden.le
      calc
        (∑ p ∈ Good, (7 / 8 - 4 * ε) * N /
            ((Kx : ℝ) * (Ky : ℝ))) ≤
            ∑ p ∈ P, (7 / 8 - 4 * ε) * N /
              ((Kx : ℝ) * (Ky : ℝ)) := hsumsub
        _ = (7 / 8 - 4 * ε) * N := by
          rw [Finset.sum_const, nsmul_eq_mul, hpairCount]
          field_simp [ne_of_gt hden]
    have hcontra : (7 / 8 - 4 * ε) * N < (7 / 8 - 4 * ε) * N :=
      lt_of_le_of_lt hGood_sum (lt_of_lt_of_le hsumlt hsumconst)
    exact (lt_irrefl _ hcontra)
  obtain ⟨p, hpGood, hpMass⟩ := hGood_pair
  refine ⟨p.1, p.2, ?_⟩
  dsimp [M, Nset]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v w hv hw hproj
    exact rank_family_pairwise_projection S px p.1 hv hw hproj
  · intro v w hv hw hproj
    exact rank_family_pairwise_projection T py p.2 hv hw hproj
  · convert hpMass using 1
    norm_cast
    apply congrArg Finset.card
    ext e
    simp [pair, q, M, Nset]
  · have hpnot : p ∉ Bad := by
      exact (Finset.mem_sdiff.mp hpGood).2
    have hpP : p ∈ P := (Finset.mem_sdiff.mp hpGood).1
    have hpbound :
        ((@Finset.filter E (q p) (dq p) D).card : ℝ) ≤
          16 * ε * ((pair p).card : ℝ) := by
      by_contra hbad
      exact hpnot (Finset.mem_filter.mpr ⟨hpP, hbad⟩)
    have hdiff_eq : @Finset.filter E (q p) (dq p) D =
        pair p \ @Finset.filter E (q p) (dq p) W := by
      ext e
      simp only [pair, D, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨heHat, heW⟩, hcond⟩
        refine ⟨⟨heHat, hcond⟩, ?_⟩
        intro heWpred
        exact heW heWpred.1
      · rintro ⟨⟨heHat, hcond⟩, heW⟩
        refine ⟨⟨heHat, ?_⟩, hcond⟩
        intro heWin
        exact heW ⟨heWin, hcond⟩
    have hpbound' :
        ((pair p \ @Finset.filter E (q p) (dq p) W).card : ℝ) ≤
          16 * ε * ((pair p).card : ℝ) := by
      rw [← hdiff_eq]
      exact hpbound
    simp only [pair] at hpbound'
    have hHatFilter : @Finset.filter E (q p) (dq p) Hat = Hat.filter (q p) :=
      Finset.filter_congr_decidable Hat (q p) (dq p)
    have hWFilter : @Finset.filter E (q p) (dq p) W = W.filter (q p) :=
      Finset.filter_congr_decidable W (q p) (dq p)
    rw [hHatFilter, hWFilter] at hpbound'
    convert hpbound' using 1
    · norm_cast
      apply congrArg Finset.card
      ext e
      simp [q, M, Nset]
    · congr 2
      apply congrArg Finset.card
      ext e
      simp [q, M, Nset]

theorem _root_.Games.EdgeGame.one_to_one_rect_generic
    {E V U X Y : Type*}
    (Hat W : Finset E) (left : E → V) (right : E → U)
    (px : V → X) (py : U → Y) (S : Finset V) (T : Finset U)
    (Kx Ky : ℕ) (z ρ : ℝ)
    (hHatST : ∀ e ∈ Hat, left e ∈ S ∧ right e ∈ T)
    (hρ : 0 ≤ ρ)
    (hdef : ((Hat \ W).card : ℝ) ≤ ρ * (Hat.card : ℝ))
    (hKxpos : 0 < Kx) (hKypos : 0 < Ky)
    (hKxupper : ∀ x ∈ S.image px, (projectionFiber S px x).card ≤ Kx)
    (hKxlower : ∀ x ∈ S.image px, Kx ≤ 2 * (projectionFiber S px x).card)
    (hKyupper : ∀ y ∈ T.image py, (projectionFiber T py y).card ≤ Ky)
    (hKylower : ∀ y ∈ T.image py, Ky ≤ 2 * (projectionFiber T py y).card)
    (hKxZ : (Kx : ℝ) ≤ 2 * z) (hKyZ : (Ky : ℝ) ≤ 2 * z) :
    ∃ i : Fin Kx, ∃ j : Fin Ky,
      let M := cyclicFamily S px Kx i
      let N := cyclicFamily T py Ky j
      (∀ v w, v ∈ M → w ∈ M → px v = px w → v = w) ∧
      (∀ v w, v ∈ N → w ∈ N → py v = py w → v = w) ∧
      (S.card : ℝ) / (2 * z) ≤ (M.card : ℝ) ∧
      (T.card : ℝ) / (2 * z) ≤ (N.card : ℝ) ∧
      (((Hat.filter (fun e => left e ∈ M ∧ right e ∈ N)) \
          (W.filter (fun e => left e ∈ M ∧ right e ∈ N))).card : ℝ) ≤
        4 * ρ * ((Hat.filter (fun e => left e ∈ M ∧ right e ∈ N)).card : ℝ) := by
  let P : Finset (Fin Kx × Fin Ky) :=
    (Finset.univ : Finset (Fin Kx)).product (Finset.univ : Finset (Fin Ky))
  let M : Fin Kx → Finset V := fun i => cyclicFamily S px Kx i
  let N : Fin Ky → Finset U := fun j => cyclicFamily T py Ky j
  let q : (Fin Kx × Fin Ky) → E → Prop := fun p =>
    fun e => left e ∈ M p.1 ∧ right e ∈ N p.2
  let dq : ∀ i e, Decidable (q i e) := fun i e => Classical.propDecidable (q i e)
  let pair : (Fin Kx × Fin Ky) → Finset E := fun p =>
    Hat.filter (q p)
  let D : Finset E := Hat \ W
  have hP : P.Nonempty := by
    refine ⟨(⟨0, hKxpos⟩, ⟨0, hKypos⟩), ?_⟩
    simp [P]
  have hpair_union : P.biUnion pair = Hat := by
    ext e
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨p, hp, he⟩
      exact (Finset.mem_filter.mp he).1
    · intro he
      have heST := hHatST e he
      obtain ⟨i, hi⟩ := cyclic_family_covers S px hKxupper (left e) heST.1
      obtain ⟨j, hj⟩ := cyclic_family_covers T py hKyupper (right e) heST.2
      exact ⟨(i, j), by simp [P], Finset.mem_filter.mpr ⟨he, ⟨hi, hj⟩⟩⟩
  have hpair_sum_nat : Hat.card ≤ ∑ p ∈ P, (pair p).card := by
    have hle : (P.biUnion pair).card ≤ ∑ p ∈ P, (pair p).card :=
      Finset.card_biUnion_le
    rw [hpair_union] at hle
    exact hle
  have hdiff_count : ∀ e ∈ D,
      (@Finset.filter (Fin Kx × Fin Ky) (fun i => q i e) (fun i => dq i e) P).card ≤ 4 := by
    intro e he
    have hfilter :
        @Finset.filter (Fin Kx × Fin Ky) (fun p => q p e) (fun p => dq p e) P =
          (Finset.univ.filter (fun i : Fin Kx => left e ∈ M i)).product
            (Finset.univ.filter (fun j : Fin Ky => right e ∈ N j)) := by
      ext p
      simp [P, q]
    have hleft := cyclic_family_label_card_le_two S px hKxupper (left e)
    have hright := cyclic_family_label_card_le_two T py hKyupper (right e)
    have hcard :
        (@Finset.filter (Fin Kx × Fin Ky) (fun i => q i e) (fun i => dq i e) P).card ≤ 4 := by
      calc
        (@Finset.filter (Fin Kx × Fin Ky) (fun i => q i e) (fun i => dq i e) P).card =
          ((Finset.univ.filter (fun i : Fin Kx => left e ∈ M i)).product
            (Finset.univ.filter (fun j : Fin Ky => right e ∈ N j))).card := by
          rw [hfilter]
        _ = (Finset.univ.filter (fun i : Fin Kx => left e ∈ M i)).card *
          (Finset.univ.filter (fun j : Fin Ky => right e ∈ N j)).card := by
          simp [Finset.card_product]
        _ ≤ 4 := by nlinarith
    exact hcard
  have hdiff_sum_nat :
      ∑ i ∈ P, (@Finset.filter E (q i) (dq i) D).card ≤ 4 * D.card := by
    have h := @sum_card_filter_le_of_label_count E (Fin Kx × Fin Ky) D P q dq 4 hdiff_count
    exact h
  have hpair_sum : (Hat.card : ℝ) ≤ ∑ i ∈ P, ((pair i).card : ℝ) := by
    exact_mod_cast hpair_sum_nat
  have hdiff_sum : ∑ i ∈ P, ((@Finset.filter E (q i) (dq i) D).card : ℝ) ≤
      4 * ρ * (Hat.card : ℝ) := by
    have hdiff_sum' : ∑ i ∈ P, ((@Finset.filter E (q i) (dq i) D).card : ℝ) ≤
        4 * (D.card : ℝ) := by
      exact_mod_cast hdiff_sum_nat
    have hD : (D.card : ℝ) ≤ ρ * (Hat.card : ℝ) := by simpa [D] using hdef
    nlinarith
  have hgood : ∃ p ∈ P,
      ((@Finset.filter E (q p) (dq p) D).card : ℝ) ≤
        4 * ρ * ((pair p).card : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hlt : ∀ p ∈ P,
        4 * ρ * ((pair p).card : ℝ) <
          (@Finset.filter E (q p) (dq p) D).card := by
      intro p hp
      exact hnone p hp
    have hsumlt : ∑ p ∈ P, 4 * ρ * ((pair p).card : ℝ) <
        ∑ p ∈ P, ((@Finset.filter E (q p) (dq p) D).card : ℝ) := by
      exact Finset.sum_lt_sum_of_nonempty hP hlt
    have hsumconst : 4 * ρ * (Hat.card : ℝ) ≤
        ∑ p ∈ P, 4 * ρ * ((pair p).card : ℝ) := by
      calc
        4 * ρ * (Hat.card : ℝ) ≤ 4 * ρ *
            (∑ p ∈ P, ((pair p).card : ℝ)) := by
              gcongr
        _ = ∑ p ∈ P, 4 * ρ * ((pair p).card : ℝ) := by
          rw [Finset.mul_sum]
    linarith [hdiff_sum, hsumlt, hsumconst]
  obtain ⟨p, hp, hclose⟩ := hgood
  let i : Fin Kx := p.1
  let j : Fin Ky := p.2
  have hMcard : (M i).card = (S.image px).card := by
    exact cyclic_family_card S px i hKxlower
  have hNcard : (N j).card = (T.image py).card := by
    exact cyclic_family_card T py j hKylower
  have hSle : S.card ≤ Kx * (M i).card := by
    simpa [hMcard] using card_le_mul_card_image_of_fiber_bound S px Kx hKxupper
  have hTle : T.card ≤ Ky * (N j).card := by
    simpa [hNcard] using card_le_mul_card_image_of_fiber_bound T py Ky hKyupper
  have hKxposR : 0 < (Kx : ℝ) := by exact_mod_cast hKxpos
  have hKyposR : 0 < (Ky : ℝ) := by exact_mod_cast hKypos
  have hMsize : (S.card : ℝ) / (2 * z) ≤ (M i).card := by
    have hsizeK : (S.card : ℝ) / (Kx : ℝ) ≤ (M i).card := by
      apply (div_le_iff₀ hKxposR).2
      exact_mod_cast (by simpa [Nat.mul_comm] using hSle)
    exact (div_le_div_of_nonneg_left (by positivity) hKxposR hKxZ).trans hsizeK
  have hNsize : (T.card : ℝ) / (2 * z) ≤ (N j).card := by
    have hsizeK : (T.card : ℝ) / (Ky : ℝ) ≤ (N j).card := by
      apply (div_le_iff₀ hKyposR).2
      exact_mod_cast (by simpa [Nat.mul_comm] using hTle)
    exact (div_le_div_of_nonneg_left (by positivity) hKyposR hKyZ).trans hsizeK
  have hdiff_eq : @Finset.filter E (q p) (dq p) D = pair p \
      @Finset.filter E (q p) (dq p) W := by
    ext e
    simp only [pair, D, q, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨heHat, heW⟩, hcond⟩
      refine ⟨⟨heHat, hcond⟩, ?_⟩
      intro heWpred
      exact heW heWpred.1
    · rintro ⟨⟨heHat, hcond⟩, heW⟩
      refine ⟨⟨heHat, ?_⟩, hcond⟩
      intro heWin
      exact heW ⟨heWin, hcond⟩
  have hclose' :
      ((pair p \ @Finset.filter E (q p) (dq p) W).card : ℝ) ≤
        4 * ρ * (pair p).card := by
    rw [← hdiff_eq]
    exact hclose
  refine ⟨i, j, ?_⟩
  dsimp [M, N]
  refine ⟨?_, ?_, hMsize, hNsize, ?_⟩
  · intro v w hv hw hproj
    exact cyclic_family_pairwise_projection S px p.1 hv hw hproj
  · intro v w hv hw hproj
    exact cyclic_family_pairwise_projection T py p.2 hv hw hproj
  · simpa [i, j, pair, q, M, N, Finset.filter_congr_decidable] using hclose'

/-- Lemma A.5 of the paper (one-to-one rectangle), after selecting the two dyadic endpoint
buckets.

The carrier is an explicit base-incidence carrier.  The repeated endpoints are the images of
the base endpoint parameters under `emb.left` and `emb.right`; this keeps parallel base
incidences distinct while making the coordinate projection used by the paper explicit. -/
theorem _root_.Games.EdgeGame.one_to_one_rect_from_same_weights
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (i s : Fin k)
    (emb : CoordinateEmbedding R i) (Hat W : Finset E) (z η α : ℝ)
    (hz : 0 < z) (hlog : 8 ≤ log2 z)
    (d : ℕ) (hd : 0 < d) (hreg : G.IsBiregular d)
    (hη : 0 < η) (hαpos : 0 < α)
    (hHat : ((1 + α) / 2) * (Fintype.card E : ℝ) ≤ (Hat.card : ℝ))
    (hdef : ((Hat \ W).card : ℝ) ≤ η * (Fintype.card E : ℝ))
    (hweightL : ∀ e ∈ Hat,
      0 < leftWeight R s emb ((emb.left (G.left e)) s) ∧
        (leftWeight R s emb ((emb.left (G.left e)) s) : ℝ) ≤ 2 * z)
    (hweightR : ∀ e ∈ Hat,
      0 < rightWeight R s emb ((emb.right (G.right e)) s) ∧
        (rightWeight R s emb ((emb.right (G.right e)) s) : ℝ) ≤ 2 * z) :
    let m := Nat.ceil (Real.log (2 * z) / Real.log 2) + 1
    ∃ p ∈ (Finset.range m).product (Finset.range m),
      let S := ((Finset.univ : Finset X).filter (fun v =>
        (2 ^ p.1 ≤ leftWeight R s emb (emb.left v s) ∧
          leftWeight R s emb (emb.left v s) < 2 ^ (p.1 + 1)) ∧
        (leftWeight R s emb (emb.left v s) : ℝ) ≤ 2 * z)).image emb.left
      let T := ((Finset.univ : Finset Y).filter (fun v =>
        (2 ^ p.2 ≤ rightWeight R s emb (emb.right v s) ∧
          rightWeight R s emb (emb.right v s) < 2 ^ (p.2 + 1)) ∧
        (rightWeight R s emb (emb.right v s) : ℝ) ≤ 2 * z)).image emb.right
      ∃ a : Fin (min (2 ^ (p.1 + 1)) (Nat.floor (2 * z))),
        ∃ b : Fin (min (2 ^ (p.2 + 1)) (Nat.floor (2 * z))),
        let M := cyclicFamily S (fun v : Fin k → X => v s)
          (min (2 ^ (p.1 + 1)) (Nat.floor (2 * z))) a
        let N := cyclicFamily T (fun v : Fin k → Y => v s)
          (min (2 ^ (p.2 + 1)) (Nat.floor (2 * z))) b
        (∀ v w, v ∈ M → w ∈ M → v s = w s → v = w) ∧
        (∀ v w, v ∈ N → w ∈ N → v s = w s → v = w) ∧
        (S.card : ℝ) / (2 * z) ≤ (M.card : ℝ) ∧
        (T.card : ℝ) / (2 * z) ≤ (N.card : ℝ) ∧
        α * (Fintype.card E : ℝ) /
            (8 * z * (d : ℝ) * (log2 z) ^ 2) ≤ (M.card : ℝ) ∧
        α * (Fintype.card E : ℝ) /
            (8 * z * (d : ℝ) * (log2 z) ^ 2) ≤ (N.card : ℝ) ∧
        (((Hat.filter (fun e =>
          emb.left (G.left e) ∈ M ∧ emb.right (G.right e) ∈ N)) \
          (W.filter (fun e =>
          emb.left (G.left e) ∈ M ∧ emb.right (G.right e) ∈ N))).card : ℝ) ≤
          8 * η * ((Hat.filter (fun e =>
          emb.left (G.left e) ∈ M ∧ emb.right (G.right e) ∈ N)).card : ℝ) := by
  classical
  let m := Nat.ceil (Real.log (2 * z) / Real.log 2) + 1
  dsimp [m]
  let lx : E → X := fun e => (emb.left (G.left e)) s
  let ry : E → Y := fun e => (emb.right (G.right e)) s
  let wL : X → ℕ := fun x => leftWeight R s emb x
  let wR : Y → ℕ := fun y => rightWeight R s emb y
  obtain ⟨p, hp, hmass, hclose⟩ := same_weights_from_z Hat W lx ry wL wR z η
    (Fintype.card E : ℝ) α hz hlog hη
    (by exact_mod_cast Fintype.card_pos_iff.mpr inferInstance) hαpos hHat hdef
    (by intro e he; simpa [lx, wL] using hweightL e he)
    (by intro e he; simpa [ry, wR] using hweightR e he)
  let L : ℕ → X → Prop := fun r x =>
    2 ^ r ≤ leftWeight R s emb x ∧
      leftWeight R s emb x < 2 ^ (r + 1)
  let Rbucket : ℕ → Y → Prop := fun r y =>
    2 ^ r ≤ rightWeight R s emb y ∧
      rightWeight R s emb y < 2 ^ (r + 1)
  have hmass' :
      α * (Fintype.card E : ℝ) /
          (4 * (log2 z) ^ 2) ≤
        ((Hat.filter (fun e => L p.1 (lx e) ∧ Rbucket p.2 (ry e))).card : ℝ) := by
    have hfilter :
        Hat.filter (fun e => L p.1 (lx e) ∧ Rbucket p.2 (ry e)) =
          Hat.filter (fun e =>
            2 ^ p.1 ≤ leftWeight R s emb (emb.left (G.left e) s) ∧
            leftWeight R s emb (emb.left (G.left e) s) < 2 ^ (p.1 + 1) ∧
            2 ^ p.2 ≤ rightWeight R s emb (emb.right (G.right e) s) ∧
            rightWeight R s emb (emb.right (G.right e) s) < 2 ^ (p.2 + 1)) := by
      ext e
      simp [L, Rbucket, lx, ry]
      tauto
    rw [hfilter]
    simpa [wL, wR, lx, ry] using hmass
  have hclose' :
      (((Hat.filter (fun e => L p.1 (lx e) ∧ Rbucket p.2 (ry e))) \
        (W.filter (fun e => L p.1 (lx e) ∧ Rbucket p.2 (ry e)))).card : ℝ) ≤
        2 * η * ((Hat.filter (fun e => L p.1 (lx e) ∧ Rbucket p.2 (ry e))).card : ℝ) := by
    have hfilter :
        Hat.filter (fun e => L p.1 (lx e) ∧ Rbucket p.2 (ry e)) =
          Hat.filter (fun e =>
            2 ^ p.1 ≤ leftWeight R s emb (emb.left (G.left e) s) ∧
            leftWeight R s emb (emb.left (G.left e) s) < 2 ^ (p.1 + 1) ∧
            2 ^ p.2 ≤ rightWeight R s emb (emb.right (G.right e) s) ∧
            rightWeight R s emb (emb.right (G.right e) s) < 2 ^ (p.2 + 1)) := by
      ext e
      simp [L, Rbucket, lx, ry]
      tauto
    have hfilterW :
        W.filter (fun e => L p.1 (lx e) ∧ Rbucket p.2 (ry e)) =
          W.filter (fun e =>
            2 ^ p.1 ≤ leftWeight R s emb (emb.left (G.left e) s) ∧
            leftWeight R s emb (emb.left (G.left e) s) < 2 ^ (p.1 + 1) ∧
            2 ^ p.2 ≤ rightWeight R s emb (emb.right (G.right e) s) ∧
            rightWeight R s emb (emb.right (G.right e) s) < 2 ^ (p.2 + 1)) := by
      ext e
      simp [L, Rbucket, lx, ry]
      tauto
    rw [hfilter, hfilterW]
    simpa [wL, wR, lx, ry] using hclose
  let S : Finset (Fin k → X) :=
    ((Finset.univ : Finset X).filter (fun v =>
      (2 ^ p.1 ≤ leftWeight R s emb (emb.left v s) ∧
        leftWeight R s emb (emb.left v s) < 2 ^ (p.1 + 1)) ∧
      (leftWeight R s emb (emb.left v s) : ℝ) ≤ 2 * z)).image emb.left
  let T : Finset (Fin k → Y) :=
    ((Finset.univ : Finset Y).filter (fun v =>
      (2 ^ p.2 ≤ rightWeight R s emb (emb.right v s) ∧
        rightWeight R s emb (emb.right v s) < 2 ^ (p.2 + 1)) ∧
      (rightWeight R s emb (emb.right v s) : ℝ) ≤ 2 * z)).image emb.right
  have hSbucket : ∀ x ∈ S.image (fun v : Fin k → X => v s), L p.1 x := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v₀, hv₀, hv_eq⟩ := Finset.mem_image.mp hv
    have hcoord : emb.left v₀ s = v s := congrFun hv_eq s
    simpa [L, hcoord] using (Finset.mem_filter.mp hv₀).2.1
  have hTbucket : ∀ y ∈ T.image (fun v : Fin k → Y => v s), Rbucket p.2 y := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨v₀, hv₀, hv_eq⟩ := Finset.mem_image.mp hv
    have hcoord : emb.right v₀ s = v s := congrFun hv_eq s
    simpa [Rbucket, hcoord] using (Finset.mem_filter.mp hv₀).2.1
  have hSfiber : ∀ x ∈ S.image (fun v : Fin k → X => v s),
      (projectionFiber S (fun v : Fin k → X => v s) x).card =
        leftWeight R s emb x := by
    intro x hx
    exact emb.bucket_left_fiber R i s p x
      (by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨v₀, hv₀, hv_eq⟩ := Finset.mem_image.mp hv
        have hcoord : emb.left v₀ s = v s := congrFun hv_eq s
        simpa [hcoord] using (Finset.mem_filter.mp hv₀).2.2)
      (by simpa [L] using hSbucket x hx)
  have hTfiber : ∀ y ∈ T.image (fun v : Fin k → Y => v s),
      (projectionFiber T (fun v : Fin k → Y => v s) y).card =
        rightWeight R s emb y := by
    intro y hy
    exact emb.bucket_right_fiber R i s p y
      (by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨v₀, hv₀, hv_eq⟩ := Finset.mem_image.mp hv
        have hcoord : emb.right v₀ s = v s := congrFun hv_eq s
        simpa [hcoord] using (Finset.mem_filter.mp hv₀).2.2)
      (by simpa [Rbucket] using hTbucket y hy)
  have hSweight : ∀ x ∈ S.image (fun v : Fin k → X => v s),
      0 < leftWeight R s emb x ∧
        (leftWeight R s emb x : ℝ) ≤ 2 * z := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v₀, hv₀, hv_eq⟩ := Finset.mem_image.mp hv
    have hcoord : emb.left v₀ s = v s := congrFun hv_eq s
    have hpred := Finset.mem_filter.mp hv₀
    have hpos : 0 < leftWeight R s emb (emb.left v₀ s) := by
      have hpow : 0 < 2 ^ p.1 := by positivity
      omega
    refine ⟨?_, ?_⟩
    · simpa [hcoord] using hpos
    · simpa [hcoord] using hpred.2.2
  have hTweight : ∀ y ∈ T.image (fun v : Fin k → Y => v s),
      0 < rightWeight R s emb y ∧
        (rightWeight R s emb y : ℝ) ≤ 2 * z := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨v₀, hv₀, hv_eq⟩ := Finset.mem_image.mp hv
    have hcoord : emb.right v₀ s = v s := congrFun hv_eq s
    have hpred := Finset.mem_filter.mp hv₀
    have hpos : 0 < rightWeight R s emb (emb.right v₀ s) := by
      have hpow : 0 < 2 ^ p.2 := by positivity
      omega
    refine ⟨?_, ?_⟩
    · simpa [hcoord] using hpos
    · simpa [hcoord] using hpred.2.2
  let Kx := min (2 ^ (p.1 + 1)) (Nat.floor (2 * z))
  let Ky := min (2 ^ (p.2 + 1)) (Nat.floor (2 * z))
  have hKxupper : ∀ x ∈ S.image (fun v : Fin k → X => v s),
      (projectionFiber S (fun v : Fin k → X => v s) x).card ≤ Kx := by
    intro x hx
    rw [hSfiber x hx]
    rw [Nat.le_min]
    constructor
    · have h := (hSbucket x hx).2
      omega
    · exact Nat.le_floor (by simpa [Kx] using (hSweight x hx).2)
  have hKxlower : ∀ x ∈ S.image (fun v : Fin k → X => v s),
      Kx ≤ 2 * (projectionFiber S (fun v : Fin k → X => v s) x).card := by
    intro x hx
    rw [hSfiber x hx]
    apply le_trans (by exact min_le_left _ _)
    have h := (hSbucket x hx).1
    change 2 ^ p.1 ≤ leftWeight R s emb x at h
    omega
  have hKyupper : ∀ y ∈ T.image (fun v : Fin k → Y => v s),
      (projectionFiber T (fun v : Fin k → Y => v s) y).card ≤ Ky := by
    intro y hy
    rw [hTfiber y hy]
    rw [Nat.le_min]
    constructor
    · have h := (hTbucket y hy).2
      omega
    · exact Nat.le_floor (by simpa [Ky] using (hTweight y hy).2)
  have hKylower : ∀ y ∈ T.image (fun v : Fin k → Y => v s),
      Ky ≤ 2 * (projectionFiber T (fun v : Fin k → Y => v s) y).card := by
    intro y hy
    rw [hTfiber y hy]
    apply le_trans (by exact min_le_left _ _)
    have h := (hTbucket y hy).1
    change 2 ^ p.2 ≤ rightWeight R s emb y at h
    omega
  have hmasspos :
      0 < ((Hat.filter (fun e => L p.1 (lx e) ∧ Rbucket p.2 (ry e))).card : ℝ) := by
    have hnum : 0 < α * (Fintype.card E : ℝ) := by
      have hEpos : 0 < (Fintype.card E : ℝ) := by
        exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
      nlinarith
    have hden : 0 < 4 * (log2 z) ^ 2 := by
      have : 0 < log2 z := by linarith
      positivity
    exact lt_of_lt_of_le (div_pos hnum hden) hmass'
  have hbucket_mem : ∃ e ∈ Hat, L p.1 (lx e) ∧ Rbucket p.2 (ry e) := by
    have hcardpos : 0 < (Hat.filter
        (fun e => L p.1 (lx e) ∧ Rbucket p.2 (ry e))).card := by
      exact_mod_cast hmasspos
    obtain ⟨e, he⟩ := Finset.card_pos.mp hcardpos
    exact ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
  obtain ⟨e₀, he₀, heL, heR⟩ := hbucket_mem
  have hKxpos : 0 < Kx := by
    have hone : (1 : ℕ) ≤ leftWeight R s emb (lx e₀) :=
      Nat.succ_le_iff.mpr (hweightL e₀ he₀).1
    have honeN : 1 ≤ Nat.floor (2 * z) := by
      apply Nat.le_floor
      simpa using (le_trans (by exact_mod_cast hone) (hweightL e₀ he₀).2)
    have hpow : 0 < 2 ^ (p.1 + 1) := by positivity
    omega
  have hKypos : 0 < Ky := by
    have hone : (1 : ℕ) ≤ rightWeight R s emb (ry e₀) :=
      Nat.succ_le_iff.mpr (hweightR e₀ he₀).1
    have honeN : 1 ≤ Nat.floor (2 * z) := by
      apply Nat.le_floor
      simpa using (le_trans (by exact_mod_cast hone) (hweightR e₀ he₀).2)
    have hpow : 0 < 2 ^ (p.2 + 1) := by positivity
    omega
  have hKxZ : (Kx : ℝ) ≤ 2 * z := by
    exact le_trans (by exact_mod_cast (show Kx ≤ Nat.floor (2 * z) from by
      exact min_le_right _ _)) (Nat.floor_le (by positivity))
  have hKyZ : (Ky : ℝ) ≤ 2 * z := by
    exact le_trans (by exact_mod_cast (show Ky ≤ Nat.floor (2 * z) from by
      exact min_le_right _ _)) (Nat.floor_le (by positivity))
  let HatP : Finset E := Hat.filter (fun e => L p.1 (lx e) ∧ Rbucket p.2 (ry e))
  let WP : Finset E := W.filter (fun e => L p.1 (lx e) ∧ Rbucket p.2 (ry e))
  have hHatST : ∀ e ∈ HatP,
      emb.left (G.left e) ∈ S ∧ emb.right (G.right e) ∈ T := by
    intro e he
    have he' := Finset.mem_filter.mp he
    constructor
    · apply Finset.mem_image.mpr
      refine ⟨G.left e, ?_, rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ⟨he'.2.1, (hweightL e he'.1).2⟩⟩
    · apply Finset.mem_image.mpr
      refine ⟨G.right e, ?_, rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ⟨he'.2.2, (hweightR e he'.1).2⟩⟩
  have hHatPleft : HatP.card ≤ d * S.card := by
    let : DecidableEq (Fin k → X) := Classical.decEq _
    let q : E → (Fin k → X) := fun e => emb.left (G.left e)
    have himage : HatP.image q ⊆ S := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      exact (hHatST e he).1
    have hfiber : ∀ x ∈ HatP.image q,
        (projectionFiber HatP q x).card ≤ d := by
      intro x hx
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp hx
      have hsub : projectionFiber HatP q (q e₀) ⊆
          Finset.univ.filter (fun e => G.left e = G.left e₀) := by
        intro e he
        have hq : q e = q e₀ := (Finset.mem_filter.mp he).2
        have hleft : G.left e = G.left e₀ := by
          apply emb.left_injective R i
          exact hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleft⟩
      have hcard := Finset.card_le_card hsub
      calc
        (projectionFiber HatP q (q e₀)).card ≤
            (Finset.univ.filter (fun e => G.left e = G.left e₀)).card := hcard
        _ = G.leftDegree (G.left e₀) := by rfl
        _ = d := hreg.1 _
    have hcard := card_le_mul_card_image_of_fiber_bound HatP q d hfiber
    calc
      HatP.card ≤ d * (HatP.image q).card := hcard
      _ ≤ d * S.card := by
        gcongr
  have hHatPright : HatP.card ≤ d * T.card := by
    let : DecidableEq (Fin k → Y) := Classical.decEq _
    let q : E → (Fin k → Y) := fun e => emb.right (G.right e)
    have himage : HatP.image q ⊆ T := by
      intro y hy
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
      exact (hHatST e he).2
    have hfiber : ∀ y ∈ HatP.image q,
        (projectionFiber HatP q y).card ≤ d := by
      intro y hy
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp hy
      have hsub : projectionFiber HatP q (q e₀) ⊆
          Finset.univ.filter (fun e => G.right e = G.right e₀) := by
        intro e he
        have hq : q e = q e₀ := (Finset.mem_filter.mp he).2
        have hright : G.right e = G.right e₀ := by
          apply emb.right_injective R i
          exact hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hright⟩
      have hcard := Finset.card_le_card hsub
      calc
        (projectionFiber HatP q (q e₀)).card ≤
            (Finset.univ.filter (fun e => G.right e = G.right e₀)).card := hcard
        _ = G.rightDegree (G.right e₀) := by rfl
        _ = d := hreg.2 _
    have hcard := card_le_mul_card_image_of_fiber_bound HatP q d hfiber
    calc
      HatP.card ≤ d * (HatP.image q).card := hcard
      _ ≤ d * T.card := by
        gcongr
  have hdefP : ((HatP \ WP).card : ℝ) ≤ (2 * η) * (HatP.card : ℝ) := by
    simpa [HatP, WP] using hclose'
  obtain ⟨a, b, hab⟩ := one_to_one_rect_generic HatP WP
    (fun e => emb.left (G.left e)) (fun e => emb.right (G.right e))
    (fun v : Fin k → X => v s) (fun v : Fin k → Y => v s) S T Kx Ky z (2 * η)
    hHatST (by positivity) hdefP hKxpos hKypos hKxupper hKxlower hKyupper hKylower
    hKxZ hKyZ
  let M : Finset (Fin k → X) := cyclicFamily S (fun v : Fin k → X => v s) Kx a
  let N : Finset (Fin k → Y) := cyclicFamily T (fun v : Fin k → Y => v s) Ky b
  have hMsize : (S.card : ℝ) / (2 * z) ≤ (M.card : ℝ) := by
    simpa [M] using hab.2.2.1
  have hNsize : (T.card : ℝ) / (2 * z) ≤ (N.card : ℝ) := by
    simpa [N] using hab.2.2.2.1
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hlogR : 0 < log2 z := lt_of_lt_of_le (by norm_num) hlog
  have hMabsolute :
      α * (Fintype.card E : ℝ) /
          (8 * z * (d : ℝ) * (log2 z) ^ 2) ≤ (M.card : ℝ) := by
    have hraw : α * (Fintype.card E : ℝ) /
          (4 * (log2 z) ^ 2) ≤ (d : ℝ) * (S.card : ℝ) := by
      calc
        α * (Fintype.card E : ℝ) /
              (4 * (log2 z) ^ 2) ≤ (HatP.card : ℝ) := hmass'
        _ ≤ (d : ℝ) * (S.card : ℝ) := by exact_mod_cast hHatPleft
    have hA : α * (Fintype.card E : ℝ) ≤
        (d : ℝ) * (S.card : ℝ) * (4 * (log2 z) ^ 2) := by
      exact (div_le_iff₀ (by positivity)).mp hraw
    have hS : α * (Fintype.card E : ℝ) /
        (4 * (log2 z) ^ 2 * (d : ℝ)) ≤ (S.card : ℝ) := by
      apply (div_le_iff₀ (by positivity)).2
      calc
        α * (Fintype.card E : ℝ) ≤
            (d : ℝ) * (S.card : ℝ) * (4 * (log2 z) ^ 2) := hA
        _ = (S.card : ℝ) * (4 * (log2 z) ^ 2 * (d : ℝ)) := by ring
    have hMupper : (S.card : ℝ) ≤ (M.card : ℝ) * (2 * z) := by
      exact (div_le_iff₀ (by positivity)).mp hMsize
    apply (div_le_iff₀ (by positivity)).2
    calc
      α * (Fintype.card E : ℝ) ≤
          (S.card : ℝ) * (4 * (log2 z) ^ 2 * (d : ℝ)) := by
            exact (div_le_iff₀ (by positivity)).mp hS
      _ ≤ ((M.card : ℝ) * (2 * z)) * (4 * (log2 z) ^ 2 * (d : ℝ)) := by
            gcongr
      _ = (M.card : ℝ) * (8 * z * (d : ℝ) * (log2 z) ^ 2) := by ring
  have hNabsolute :
      α * (Fintype.card E : ℝ) /
          (8 * z * (d : ℝ) * (log2 z) ^ 2) ≤ (N.card : ℝ) := by
    have hraw : α * (Fintype.card E : ℝ) /
          (4 * (log2 z) ^ 2) ≤ (d : ℝ) * (T.card : ℝ) := by
      calc
        α * (Fintype.card E : ℝ) /
              (4 * (log2 z) ^ 2) ≤ (HatP.card : ℝ) := hmass'
        _ ≤ (d : ℝ) * (T.card : ℝ) := by exact_mod_cast hHatPright
    have hA : α * (Fintype.card E : ℝ) ≤
        (d : ℝ) * (T.card : ℝ) * (4 * (log2 z) ^ 2) := by
      exact (div_le_iff₀ (by positivity)).mp hraw
    have hT : α * (Fintype.card E : ℝ) /
        (4 * (log2 z) ^ 2 * (d : ℝ)) ≤ (T.card : ℝ) := by
      apply (div_le_iff₀ (by positivity)).2
      calc
        α * (Fintype.card E : ℝ) ≤
            (d : ℝ) * (T.card : ℝ) * (4 * (log2 z) ^ 2) := hA
        _ = (T.card : ℝ) * (4 * (log2 z) ^ 2 * (d : ℝ)) := by ring
    have hNupper : (T.card : ℝ) ≤ (N.card : ℝ) * (2 * z) := by
      exact (div_le_iff₀ (by positivity)).mp hNsize
    apply (div_le_iff₀ (by positivity)).2
    calc
      α * (Fintype.card E : ℝ) ≤
          (T.card : ℝ) * (4 * (log2 z) ^ 2 * (d : ℝ)) := by
            exact (div_le_iff₀ (by positivity)).mp hT
      _ ≤ ((N.card : ℝ) * (2 * z)) * (4 * (log2 z) ^ 2 * (d : ℝ)) := by
            gcongr
      _ = (N.card : ℝ) * (8 * z * (d : ℝ) * (log2 z) ^ 2) := by ring
  refine ⟨p, hp, ?_⟩
  refine ⟨a, b, ?_⟩
  have hfinalHat :
      HatP.filter (fun e =>
        emb.left (G.left e) ∈ cyclicFamily S (fun v : Fin k → X => v s) Kx a ∧
        emb.right (G.right e) ∈ cyclicFamily T (fun v : Fin k → Y => v s) Ky b) =
      Hat.filter (fun e =>
        emb.left (G.left e) ∈ cyclicFamily S (fun v : Fin k → X => v s) Kx a ∧
        emb.right (G.right e) ∈ cyclicFamily T (fun v : Fin k → Y => v s) Ky b) := by
    ext e
    constructor
    · intro he
      exact Finset.mem_filter.mpr ⟨
        (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1,
        (Finset.mem_filter.mp he).2⟩
    · intro he
      have he' := Finset.mem_filter.mp he
      have hM := cyclic_family_subset S (fun v : Fin k → X => v s) a he'.2.1
      have hN := cyclic_family_subset T (fun v : Fin k → Y => v s) b he'.2.2
      have hMx : emb.left (G.left e) s ∈ S.image (fun v : Fin k → X => v s) :=
        Finset.mem_image.mpr ⟨emb.left (G.left e), hM, rfl⟩
      have hNy : emb.right (G.right e) s ∈ T.image (fun v : Fin k → Y => v s) :=
        Finset.mem_image.mpr ⟨emb.right (G.right e), hN, rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨he'.1,
        ⟨hSbucket _ hMx, hTbucket _ hNy⟩⟩, he'.2⟩
  have hfinalW :
      WP.filter (fun e =>
        emb.left (G.left e) ∈ cyclicFamily S (fun v : Fin k → X => v s) Kx a ∧
        emb.right (G.right e) ∈ cyclicFamily T (fun v : Fin k → Y => v s) Ky b) =
      W.filter (fun e =>
        emb.left (G.left e) ∈ cyclicFamily S (fun v : Fin k → X => v s) Kx a ∧
        emb.right (G.right e) ∈ cyclicFamily T (fun v : Fin k → Y => v s) Ky b) := by
    ext e
    constructor
    · intro he
      exact Finset.mem_filter.mpr ⟨
        (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1,
        (Finset.mem_filter.mp he).2⟩
    · intro he
      have he' := Finset.mem_filter.mp he
      have hM := cyclic_family_subset S (fun v : Fin k → X => v s) a he'.2.1
      have hN := cyclic_family_subset T (fun v : Fin k → Y => v s) b he'.2.2
      have hMx : emb.left (G.left e) s ∈ S.image (fun v : Fin k → X => v s) :=
        Finset.mem_image.mpr ⟨emb.left (G.left e), hM, rfl⟩
      have hNy : emb.right (G.right e) s ∈ T.image (fun v : Fin k → Y => v s) :=
        Finset.mem_image.mpr ⟨emb.right (G.right e), hN, rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨he'.1,
        ⟨hSbucket _ hMx, hTbucket _ hNy⟩⟩, he'.2⟩
  rw [← hfinalHat, ← hfinalW]
  have hcoef : (4 : ℝ) * (2 * η) = 8 * η := by ring
  have hclose0 := hab.2.2.2.2
  rw [hcoef] at hclose0
  simp only [S, T, Kx, Ky]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [M, N] using hab.1
  · simpa [M, N] using hab.2.1
  · simpa [M, N] using hMsize
  · simpa [M, N] using hNsize
  · simpa [M, N] using hMabsolute
  · simpa [M, N] using hNabsolute
  · simpa only [M, N, S, T] using hclose0

/-- The finite small-ratio one-to-one rectangle.  Exact ranks replace the dyadic lower-fiber
hypothesis, while the explicit selector inequality supplies the endpoint sizes needed by the
mixing and fortification steps. -/
theorem _root_.Games.EdgeGame.one_to_one_rect_from_exact_rank
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (i s : Fin k)
    (emb : CoordinateEmbedding R i) (Hat W : Finset E)
    (z δ ε : ℝ) (q : ℕ)
    (hqz : z = (q : ℝ)) (hqpos : 0 < q)
    (hδsmall : δ ≤ (7 / 8 - 4 * ε) / (4 * (q : ℝ) ^ 2))
    (d : ℕ) (hd : 0 < d) (hreg : G.IsBiregular d)
    (hε : 0 < ε) (hεsmall : ε < 1 / 23)
    (hHat : (1 - 4 * ε) * (Fintype.card E : ℝ) ≤ (Hat.card : ℝ))
    (hdef : ((Hat \ W).card : ℝ) ≤ 2 * ε * (Fintype.card E : ℝ))
    (hweightL : ∀ e ∈ Hat,
      0 < leftWeight R s emb ((emb.left (G.left e)) s) ∧
        (leftWeight R s emb ((emb.left (G.left e)) s) : ℝ) ≤ 2 * z)
    (hweightR : ∀ e ∈ Hat,
      0 < rightWeight R s emb ((emb.right (G.right e)) s) ∧
        (rightWeight R s emb ((emb.right (G.right e)) s) : ℝ) ≤ 2 * z) :
    ∃ (S : Finset (Fin k → X)) (T : Finset (Fin k → Y))
      (M : Finset (Fin k → X)) (N : Finset (Fin k → Y)),
      (∀ v w, v ∈ M → w ∈ M → v s = w s → v = w) ∧
      (∀ v w, v ∈ N → w ∈ N → v s = w s → v = w) ∧
      M ⊆ S ∧ N ⊆ T ∧
      S ⊆ (Finset.univ : Finset X).image emb.left ∧
      T ⊆ (Finset.univ : Finset Y).image emb.right ∧
      (∀ v ∈ S, (leftWeight R s emb (v s) : ℝ) ≤ 2 * z) ∧
      (∀ v ∈ T, (rightWeight R s emb (v s) : ℝ) ≤ 2 * z) ∧
      δ * (Fintype.card X : ℝ) ≤ (M.card : ℝ) ∧
      δ * (Fintype.card Y : ℝ) ≤ (N.card : ℝ) ∧
      (((Hat.filter (fun e =>
          emb.left (G.left e) ∈ M ∧ emb.right (G.right e) ∈ N)) \
          (W.filter (fun e =>
          emb.left (G.left e) ∈ M ∧ emb.right (G.right e) ∈ N))).card : ℝ) ≤
        16 * ε * ((Hat.filter (fun e =>
          emb.left (G.left e) ∈ M ∧ emb.right (G.right e) ∈ N)).card : ℝ) := by
  classical
  let px : (Fin k → X) → X := fun v => v s
  let py : (Fin k → Y) → Y := fun v => v s
  let S : Finset (Fin k → X) :=
    ((Finset.univ : Finset X).filter (fun x =>
      (leftWeight R s emb (emb.left x s) : ℝ) ≤ 2 * z)).image emb.left
  let T : Finset (Fin k → Y) :=
    ((Finset.univ : Finset Y).filter (fun y =>
      (rightWeight R s emb (emb.right y s) : ℝ) ≤ 2 * z)).image emb.right
  have hSweight : ∀ v ∈ S,
      (leftWeight R s emb (v s) : ℝ) ≤ 2 * z := by
    intro v hv
    obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp hv
    have hbound := (Finset.mem_filter.mp hx).2
    have hcoord : emb.left x s = v s := congrFun hEq s
    simpa [hcoord] using hbound
  have hTweight : ∀ v ∈ T,
      (rightWeight R s emb (v s) : ℝ) ≤ 2 * z := by
    intro v hv
    obtain ⟨y, hy, hEq⟩ := Finset.mem_image.mp hv
    have hbound := (Finset.mem_filter.mp hy).2
    have hcoord : emb.right y s = v s := congrFun hEq s
    simpa [hcoord] using hbound
  have hSfiber : ∀ x ∈ S.image px,
      (projectionFiber S px x).card = leftWeight R s emb x := by
    intro x hx
    have hxweight : (leftWeight R s emb x : ℝ) ≤ 2 * z := by
      obtain ⟨v, hv, hEq⟩ := Finset.mem_image.mp hx
      have hbound := hSweight v hv
      have hcoord : v s = x := hEq
      simpa [hcoord] using hbound
    let A : Finset X := Finset.univ.filter (fun v : X => emb.left v s = x)
    have hfilter : projectionFiber S px x = A.image emb.left := by
      ext v
      constructor
      · intro hv
        have hv' := Finset.mem_filter.mp hv
        obtain ⟨v₀, hv₀, hvEq⟩ := Finset.mem_image.mp hv'.1
        have hcoord : emb.left v₀ s = x := by
          calc
            emb.left v₀ s = v s := congrFun hvEq s
            _ = x := hv'.2
        apply Finset.mem_image.mpr
        exact ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcoord⟩, hvEq⟩
      · intro hv
        obtain ⟨v₀, hv₀, hvEq⟩ := Finset.mem_image.mp hv
        have hcoord : emb.left v₀ s = x := (Finset.mem_filter.mp hv₀).2
        apply Finset.mem_filter.mpr
        refine ⟨?_, ?_⟩
        · apply Finset.mem_image.mpr
          refine ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hvEq⟩
          simpa [hcoord] using hxweight
        · calc
            v s = emb.left v₀ s := (congrFun hvEq s).symm
            _ = x := hcoord
    rw [hfilter]
    rw [Finset.card_image_iff.mpr]
    · rfl
    · intro v hv w hw hEq
      exact emb.left_injective R i hEq
  have hTfiber : ∀ y ∈ T.image py,
      (projectionFiber T py y).card = rightWeight R s emb y := by
    intro y hy
    have hyweight : (rightWeight R s emb y : ℝ) ≤ 2 * z := by
      obtain ⟨v, hv, hEq⟩ := Finset.mem_image.mp hy
      have hbound := hTweight v hv
      have hcoord : v s = y := hEq
      simpa [hcoord] using hbound
    let A : Finset Y := Finset.univ.filter (fun v : Y => emb.right v s = y)
    have hfilter : projectionFiber T py y = A.image emb.right := by
      ext v
      constructor
      · intro hv
        have hv' := Finset.mem_filter.mp hv
        obtain ⟨v₀, hv₀, hvEq⟩ := Finset.mem_image.mp hv'.1
        have hcoord : emb.right v₀ s = y := by
          calc
            emb.right v₀ s = v s := congrFun hvEq s
            _ = y := hv'.2
        apply Finset.mem_image.mpr
        exact ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcoord⟩, hvEq⟩
      · intro hv
        obtain ⟨v₀, hv₀, hvEq⟩ := Finset.mem_image.mp hv
        have hcoord : emb.right v₀ s = y := (Finset.mem_filter.mp hv₀).2
        apply Finset.mem_filter.mpr
        refine ⟨?_, ?_⟩
        · apply Finset.mem_image.mpr
          refine ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hvEq⟩
          simpa [hcoord] using hyweight
        · calc
            v s = emb.right v₀ s := (congrFun hvEq s).symm
            _ = y := hcoord
    rw [hfilter]
    rw [Finset.card_image_iff.mpr]
    · rfl
    · intro v hv w hw hEq
      exact emb.right_injective R i hEq
  have hKxupper : ∀ x ∈ S.image px,
      (projectionFiber S px x).card ≤ 2 * q := by
    intro x hx
    rw [hSfiber x hx]
    obtain ⟨v, hv, hcoord⟩ := Finset.mem_image.mp hx
    have hreal : (leftWeight R s emb x : ℝ) ≤ ((2 * q : ℕ) : ℝ) := by
      have hreal' : (leftWeight R s emb x : ℝ) ≤ 2 * (q : ℝ) := by
        calc
          (leftWeight R s emb x : ℝ) = leftWeight R s emb (v s) := by
            have hcoord' : v s = x := by
              change v s = x at hcoord
              exact hcoord
            rw [hcoord']
          _ ≤ 2 * z := hSweight v hv
          _ = 2 * (q : ℝ) := by simp [hqz]
      simpa using hreal'
    exact_mod_cast hreal
  have hKyupper : ∀ y ∈ T.image py,
      (projectionFiber T py y).card ≤ 2 * q := by
    intro y hy
    rw [hTfiber y hy]
    obtain ⟨v, hv, hcoord⟩ := Finset.mem_image.mp hy
    have hreal : (rightWeight R s emb y : ℝ) ≤ ((2 * q : ℕ) : ℝ) := by
      have hreal' : (rightWeight R s emb y : ℝ) ≤ 2 * (q : ℝ) := by
        calc
          (rightWeight R s emb y : ℝ) = rightWeight R s emb (v s) := by
            have hcoord' : v s = y := by
              change v s = y at hcoord
              exact hcoord
            rw [hcoord']
          _ ≤ 2 * z := hTweight v hv
          _ = 2 * (q : ℝ) := by simp [hqz]
      simpa using hreal'
    exact_mod_cast hreal
  have hHatST : ∀ e ∈ Hat,
      emb.left (G.left e) ∈ S ∧ emb.right (G.right e) ∈ T := by
    intro e he
    constructor
    · apply Finset.mem_image.mpr
      refine ⟨G.left e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact (hweightL e he).2
    · apply Finset.mem_image.mpr
      refine ⟨G.right e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact (hweightR e he).2
  have hEpos : 0 < (Fintype.card E : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hKxpos : 0 < 2 * q := by omega
  have hKypos : 0 < 2 * q := by omega
  obtain ⟨a, b, hab⟩ := one_to_one_rect_exact_rank Hat W
    (fun e => emb.left (G.left e)) (fun e => emb.right (G.right e)) px py S T
    (2 * q) (2 * q) (Fintype.card E : ℝ) ε hHatST hEpos hε hεsmall hHat hdef
    hKxpos hKypos hKxupper hKyupper
  let M : Finset (Fin k → X) := rankFamily S px (2 * q) a
  let N : Finset (Fin k → Y) := rankFamily T py (2 * q) b
  have hMone : ∀ v w, v ∈ M → w ∈ M → v s = w s → v = w := by
    simpa [M, px] using hab.1
  have hNone : ∀ v w, v ∈ N → w ∈ N → v s = w s → v = w := by
    simpa [N, py] using hab.2.1
  have hMsubS : M ⊆ S := by
    intro v hv
    exact rank_family_subset S px a (by simpa [M] using hv)
  have hNsubT : N ⊆ T := by
    intro v hv
    exact rank_family_subset T py b (by simpa [N] using hv)
  have hScover : S ⊆ (Finset.univ : Finset X).image emb.left := by
    intro v hv
    have hv' : v ∈
        ((Finset.univ : Finset X).filter (fun x =>
          (leftWeight R s emb (emb.left x s) : ℝ) ≤ 2 * z)).image emb.left := by
      exact hv
    obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp hv'
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hEq⟩
  have hTcover : T ⊆ (Finset.univ : Finset Y).image emb.right := by
    intro v hv
    have hv' : v ∈
        ((Finset.univ : Finset Y).filter (fun y =>
          (rightWeight R s emb (emb.right y s) : ℝ) ≤ 2 * z)).image emb.right := by
      exact hv
    obtain ⟨y, hy, hEq⟩ := Finset.mem_image.mp hv'
    exact Finset.mem_image.mpr ⟨y, Finset.mem_univ _, hEq⟩
  let : DecidableEq (Fin k → X) := Classical.decEq _
  let : DecidableEq (Fin k → Y) := Classical.decEq _
  let HatRect : Finset E := Hat.filter (fun e =>
    emb.left (G.left e) ∈ M ∧ emb.right (G.right e) ∈ N)
  let WRect : Finset E := W.filter (fun e =>
    emb.left (G.left e) ∈ M ∧ emb.right (G.right e) ∈ N)
  have hmassRaw :
      (7 / 8 - 4 * ε) * (Fintype.card E : ℝ) /
          (((2 * q : ℕ) : ℝ) * ((2 * q : ℕ) : ℝ)) ≤ (HatRect.card : ℝ) := by
    simpa [HatRect, M, N, px, py] using hab.2.2.1
  have hmass :
      (7 / 8 - 4 * ε) * (Fintype.card E : ℝ) /
          (4 * (q : ℝ) ^ 2) ≤ (HatRect.card : ℝ) := by
    convert hmassRaw using 1; norm_num [Nat.cast_mul]; ring
  have hEcardX : (Fintype.card E : ℝ) =
      (d : ℝ) * (Fintype.card X : ℝ) := by
    have hsum : ∑ x : X, G.leftDegree x = Fintype.card E := by
      calc
        ∑ x : X, G.leftDegree x =
            ∑ x : X, ∑ e : E, if G.left e = x then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [leftDegree, Finset.card_filter]
        _ = ∑ e : E, ∑ x : X, if G.left e = x then 1 else 0 := by
          rw [Finset.sum_comm]
        _ = ∑ e : E, 1 := by
          apply Finset.sum_congr rfl
          intro e he
          simp
        _ = Fintype.card E := by simp
    have hsumR : ∑ x : X, (G.leftDegree x : ℝ) = (Fintype.card E : ℝ) := by
      exact_mod_cast hsum
    calc
      (Fintype.card E : ℝ) = ∑ x : X, (G.leftDegree x : ℝ) := hsumR.symm
      _ = ∑ x : X, (d : ℝ) := by simp [hreg.1]
      _ = (d : ℝ) * (Fintype.card X : ℝ) := by simp [mul_comm]
  have hEcardY : (Fintype.card E : ℝ) =
      (d : ℝ) * (Fintype.card Y : ℝ) := by
    have hsum : ∑ y : Y, G.rightDegree y = Fintype.card E := by
      calc
        ∑ y : Y, G.rightDegree y =
            ∑ y : Y, ∑ e : E, if G.right e = y then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro y hy
          rw [rightDegree, Finset.card_filter]
        _ = ∑ e : E, ∑ y : Y, if G.right e = y then 1 else 0 := by
          rw [Finset.sum_comm]
        _ = ∑ e : E, 1 := by
          apply Finset.sum_congr rfl
          intro e he
          simp
        _ = Fintype.card E := by simp
    have hsumR : ∑ y : Y, (G.rightDegree y : ℝ) = (Fintype.card E : ℝ) := by
      exact_mod_cast hsum
    calc
      (Fintype.card E : ℝ) = ∑ y : Y, (G.rightDegree y : ℝ) := hsumR.symm
      _ = ∑ y : Y, (d : ℝ) := by simp [hreg.2]
      _ = (d : ℝ) * (Fintype.card Y : ℝ) := by simp [mul_comm]
  have hHatRectLeft : HatRect.card ≤ d * M.card := by
    let qE : E → (Fin k → X) := fun e => emb.left (G.left e)
    have himage : HatRect.image qE ⊆ M := by
      intro v hv
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp he).2.1
    have hfiber : ∀ x ∈ HatRect.image qE,
        (projectionFiber HatRect qE x).card ≤ d := by
      intro x hx
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp hx
      have hsub : projectionFiber HatRect qE (qE e₀) ⊆
          Finset.univ.filter (fun e => G.left e = G.left e₀) := by
        intro e he
        have hq : qE e = qE e₀ := (Finset.mem_filter.mp he).2
        have hleft : G.left e = G.left e₀ := by
          exact emb.left_injective R i hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleft⟩
      calc
        (projectionFiber HatRect qE (qE e₀)).card ≤
            (Finset.univ.filter (fun e => G.left e = G.left e₀)).card :=
          Finset.card_le_card hsub
        _ = G.leftDegree (G.left e₀) := by rfl
        _ = d := hreg.1 _
    have hcard := card_le_mul_card_image_of_fiber_bound HatRect qE d hfiber
    calc
      HatRect.card ≤ d * (HatRect.image qE).card := hcard
      _ ≤ d * M.card := by gcongr
  have hHatRectRight : HatRect.card ≤ d * N.card := by
    let qE : E → (Fin k → Y) := fun e => emb.right (G.right e)
    have himage : HatRect.image qE ⊆ N := by
      intro v hv
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp he).2.2
    have hfiber : ∀ y ∈ HatRect.image qE,
        (projectionFiber HatRect qE y).card ≤ d := by
      intro y hy
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp hy
      have hsub : projectionFiber HatRect qE (qE e₀) ⊆
          Finset.univ.filter (fun e => G.right e = G.right e₀) := by
        intro e he
        have hq : qE e = qE e₀ := (Finset.mem_filter.mp he).2
        have hright : G.right e = G.right e₀ := by
          exact emb.right_injective R i hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hright⟩
      calc
        (projectionFiber HatRect qE (qE e₀)).card ≤
            (Finset.univ.filter (fun e => G.right e = G.right e₀)).card :=
          Finset.card_le_card hsub
        _ = G.rightDegree (G.right e₀) := by rfl
        _ = d := hreg.2 _
    have hcard := card_le_mul_card_image_of_fiber_bound HatRect qE d hfiber
    calc
      HatRect.card ≤ d * (HatRect.image qE).card := hcard
      _ ≤ d * N.card := by gcongr
  have hdreal : 0 < (d : ℝ) := by exact_mod_cast hd
  have hqreal : 0 < (q : ℝ) := by exact_mod_cast hqpos
  have hcoeff : 0 ≤ 7 / 8 - 4 * ε := by nlinarith [hεsmall]
  have hMlower :
      (7 / 8 - 4 * ε) * (Fintype.card X : ℝ) /
          (4 * (q : ℝ) ^ 2) ≤ (M.card : ℝ) := by
    have hrectdiv : (HatRect.card : ℝ) / (d : ℝ) ≤ (M.card : ℝ) := by
      apply (div_le_iff₀ hdreal).2
      have hcast : (HatRect.card : ℝ) ≤ (d : ℝ) * (M.card : ℝ) := by
        exact_mod_cast hHatRectLeft
      simpa [mul_comm] using hcast
    calc
      (7 / 8 - 4 * ε) * (Fintype.card X : ℝ) /
          (4 * (q : ℝ) ^ 2) =
          ((7 / 8 - 4 * ε) * (Fintype.card E : ℝ) /
            (4 * (q : ℝ) ^ 2)) / (d : ℝ) := by
              rw [hEcardX]
              field_simp [ne_of_gt hdreal, ne_of_gt hqreal]
      _ ≤ (HatRect.card : ℝ) / (d : ℝ) :=
        div_le_div_of_nonneg_right hmass (le_of_lt hdreal)
      _ ≤ (M.card : ℝ) := hrectdiv
  have hNlower :
      (7 / 8 - 4 * ε) * (Fintype.card Y : ℝ) /
          (4 * (q : ℝ) ^ 2) ≤ (N.card : ℝ) := by
    have hrectdiv : (HatRect.card : ℝ) / (d : ℝ) ≤ (N.card : ℝ) := by
      apply (div_le_iff₀ hdreal).2
      have hcast : (HatRect.card : ℝ) ≤ (d : ℝ) * (N.card : ℝ) := by
        exact_mod_cast hHatRectRight
      simpa [mul_comm] using hcast
    calc
      (7 / 8 - 4 * ε) * (Fintype.card Y : ℝ) /
          (4 * (q : ℝ) ^ 2) =
          ((7 / 8 - 4 * ε) * (Fintype.card E : ℝ) /
            (4 * (q : ℝ) ^ 2)) / (d : ℝ) := by
              rw [hEcardY]
              field_simp [ne_of_gt hdreal, ne_of_gt hqreal]
      _ ≤ (HatRect.card : ℝ) / (d : ℝ) :=
        div_le_div_of_nonneg_right hmass (le_of_lt hdreal)
      _ ≤ (N.card : ℝ) := hrectdiv
  have hMdelta : δ * (Fintype.card X : ℝ) ≤ (M.card : ℝ) := by
    calc
      δ * (Fintype.card X : ℝ) ≤
          ((7 / 8 - 4 * ε) / (4 * (q : ℝ) ^ 2)) *
            (Fintype.card X : ℝ) := by
        exact mul_le_mul_of_nonneg_right hδsmall (by positivity)
      _ = (7 / 8 - 4 * ε) * (Fintype.card X : ℝ) /
          (4 * (q : ℝ) ^ 2) := by ring
      _ ≤ (M.card : ℝ) := hMlower
  have hNdelta : δ * (Fintype.card Y : ℝ) ≤ (N.card : ℝ) := by
    calc
      δ * (Fintype.card Y : ℝ) ≤
          ((7 / 8 - 4 * ε) / (4 * (q : ℝ) ^ 2)) *
            (Fintype.card Y : ℝ) := by
        exact mul_le_mul_of_nonneg_right hδsmall (by positivity)
      _ = (7 / 8 - 4 * ε) * (Fintype.card Y : ℝ) /
          (4 * (q : ℝ) ^ 2) := by ring
      _ ≤ (N.card : ℝ) := hNlower
  have hclose :
      (((Hat.filter (fun e =>
          emb.left (G.left e) ∈ M ∧ emb.right (G.right e) ∈ N)) \
          (W.filter (fun e =>
          emb.left (G.left e) ∈ M ∧ emb.right (G.right e) ∈ N))).card : ℝ) ≤
        16 * ε * ((Hat.filter (fun e =>
          emb.left (G.left e) ∈ M ∧ emb.right (G.right e) ∈ N)).card : ℝ) := by
    simpa [HatRect, WRect, M, N, px, py] using hab.2.2.2
  refine ⟨S, T, M, N, hMone, hNone, hMsubS, hNsubT, hScover, hTcover, hSweight, hTweight,
    hMdelta, hNdelta, ?_⟩
  convert hclose using 1
  · norm_cast
    apply congrArg Finset.card
    ext e
    simp [M, N, px, py]
  · congr 2
    apply congrArg Finset.card
    ext e
    simp [M, N, px, py]

/-- The base strategy of the paper's final rectangle step: on a selected coordinate-`s` question,
answer as the repeated strategy does on the unique repeated vertex of `M` (or `N`) over it. The
fallback values only handle questions outside the selected rectangle. -/
def _root_.Games.EdgeGame.projectedCoordinateStrategy
    [Nonempty A] [Nonempty B]
    {k : ℕ} (M : Finset (Fin k → X)) (N : Finset (Fin k → Y)) (s : Fin k)
    (ψ : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B)) :
    Strategy X Y A B :=
  (fun x =>
    if hx : ∃ v, v ∈ M ∧ v s = x then
      ψ.1 (Classical.choose hx) s
    else Classical.choice (inferInstance : Nonempty A),
   fun y =>
    if hy : ∃ v, v ∈ N ∧ v s = y then
      ψ.2 (Classical.choose hy) s
    else Classical.choice (inferInstance : Nonempty B))

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
theorem _root_.Games.EdgeGame.projectedCoordinateStrategy_left
    [Nonempty A] [Nonempty B]
    {k : ℕ} (M : Finset (Fin k → X)) (N : Finset (Fin k → Y)) (s : Fin k)
    (ψ : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B))
    (hone : ∀ v w, v ∈ M → w ∈ M → v s = w s → v = w)
    {v : Fin k → X} (hv : v ∈ M) :
    (projectedCoordinateStrategy M N s ψ).1 (v s) = ψ.1 v s := by
  classical
  have hx : ∃ w, w ∈ M ∧ w s = v s := ⟨v, hv, rfl⟩
  change (if hx' : ∃ w, w ∈ M ∧ w s = v s then
      ψ.1 (Classical.choose hx') s
    else Classical.choice (inferInstance : Nonempty A)) = ψ.1 v s
  rw [dite_eq_left hx]
  have hchoose : Classical.choose hx ∈ M ∧ Classical.choose hx s = v s :=
    Classical.choose_spec hx
  have heq := hone (Classical.choose hx) v hchoose.1 hv hchoose.2
  rw [heq]

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
theorem _root_.Games.EdgeGame.projectedCoordinateStrategy_right
    [Nonempty A] [Nonempty B]
    {k : ℕ} (M : Finset (Fin k → X)) (N : Finset (Fin k → Y)) (s : Fin k)
    (ψ : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B))
    (hone : ∀ v w, v ∈ N → w ∈ N → v s = w s → v = w)
    {v : Fin k → Y} (hv : v ∈ N) :
    (projectedCoordinateStrategy M N s ψ).2 (v s) = ψ.2 v s := by
  classical
  have hy : ∃ w, w ∈ N ∧ w s = v s := ⟨v, hv, rfl⟩
  change (if hy' : ∃ w, w ∈ N ∧ w s = v s then
      ψ.2 (Classical.choose hy') s
    else Classical.choice (inferInstance : Nonempty B)) = ψ.2 v s
  rw [dite_eq_left hy]
  have hchoose : Classical.choose hy ∈ N ∧ Classical.choose hy s = v s :=
    Classical.choose_spec hy
  have heq := hone (Classical.choose hy) v hchoose.1 hv hchoose.2
  rw [heq]

/-- Once both endpoint fibers are one-to-one, the coordinate-`s` source map is injective on the
selected simple carrier.  This is the explicit-incidence version of the paper's final lift. -/
theorem _root_.Games.EdgeGame.one_to_one_source_injective
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (G : EdgeGame X Y A B E) (R : RepeatedEdgeGame G k E')
    (i s : Fin k) (emb : CoordinateEmbedding R i)
    (W : Finset E) (M : Finset (Fin k → X)) (N : Finset (Fin k → Y))
    (hWsimple : W ⊆ G.simpleRepresentativeCarrier)
    (hMone : ∀ v w, v ∈ M → w ∈ M → v s = w s → v = w)
    (hNone : ∀ v w, v ∈ N → w ∈ N → v s = w s → v = w)
    (hMN : ∀ e ∈ W,
      emb.left (G.left e) ∈ M ∧ emb.right (G.right e) ∈ N) :
    ∀ e₁ ∈ W, ∀ e₂ ∈ W,
      R.source (emb.lift e₁) s = R.source (emb.lift e₂) s → e₁ = e₂ := by
  intro e₁ he₁ e₂ he₂ hsource
  have hleft : emb.left (G.left e₁) s = emb.left (G.left e₂) s := by
    calc
      emb.left (G.left e₁) s = R.H.left (emb.lift e₁) s := by
        rw [emb.lift_left]
      _ = G.left (R.source (emb.lift e₁) s) := R.left_eq _ _
      _ = G.left (R.source (emb.lift e₂) s) := by rw [hsource]
      _ = R.H.left (emb.lift e₂) s := (R.left_eq _ _).symm
      _ = emb.left (G.left e₂) s := by rw [emb.lift_left]
  have hright : emb.right (G.right e₁) s = emb.right (G.right e₂) s := by
    calc
      emb.right (G.right e₁) s = R.H.right (emb.lift e₁) s := by
        rw [emb.lift_right]
      _ = G.right (R.source (emb.lift e₁) s) := R.right_eq _ _
      _ = G.right (R.source (emb.lift e₂) s) := by rw [hsource]
      _ = R.H.right (emb.lift e₂) s := (R.right_eq _ _).symm
      _ = emb.right (G.right e₂) s := by rw [emb.lift_right]
  have heqleft := hMone _ _ (hMN e₁ he₁).1 (hMN e₂ he₂).1 hleft
  have heqright := hNone _ _ (hMN e₁ he₁).2 (hMN e₂ he₂).2 hright
  have hbaseleft : G.left e₁ = G.left e₂ := emb.left_injective R i heqleft
  have hbaseright : G.right e₁ = G.right e₂ := emb.right_injective R i heqright
  apply G.simpleRepresentativeCarrier_pair_injective (hWsimple he₁) (hWsimple he₂)
  exact Prod.ext hbaseleft hbaseright

/-- The selected winning incidences transport injectively to accepted incidences of the projected
base rectangle.  This is the paper's assignment-retrieval step before the mixing bounds. -/
theorem _root_.Games.EdgeGame.one_to_one_carrier_strategy
    [Nonempty A] [Nonempty B]
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (G : EdgeGame X Y A B E) (R : RepeatedEdgeGame G k E')
    (i s : Fin k) (emb : CoordinateEmbedding R i)
    (ψ : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B))
    (W : Finset E) (M : Finset (Fin k → X)) (N : Finset (Fin k → Y))
    (hWsimple : W ⊆ G.simpleRepresentativeCarrier)
    (hWwin : ∀ e ∈ W, winsOn R ψ ({s} : Finset (Fin k)) (emb.lift e))
    (hMone : ∀ v w, v ∈ M → w ∈ M → v s = w s → v = w)
    (hNone : ∀ v w, v ∈ N → w ∈ N → v s = w s → v = w) :
    ∃ σ : Strategy X Y A B,
      let S := M.image (fun v : Fin k → X => v s)
      let T := N.image (fun v : Fin k → Y => v s)
      let D := W.filter (fun e => emb.left (G.left e) ∈ M ∧
        emb.right (G.right e) ∈ N)
      (D.card : ℝ) ≤
        ((Finset.univ.filter (fun e =>
          G.rectangleEvent S T e ∧
            G.wins e (σ.1 (G.left e)) (σ.2 (G.right e)))).card : ℝ) := by
  classical
  let σ := projectedCoordinateStrategy M N s ψ
  let S := M.image (fun v : Fin k → X => v s)
  let T := N.image (fun v : Fin k → Y => v s)
  let D := W.filter (fun e => emb.left (G.left e) ∈ M ∧
    emb.right (G.right e) ∈ N)
  have hDsub : D ⊆ W := by
    intro e he
    exact (Finset.mem_filter.mp he).1
  have hDsimple : D ⊆ G.simpleRepresentativeCarrier := by
    intro e he
    exact hWsimple (hDsub he)
  have hDMN : ∀ e ∈ D,
      emb.left (G.left e) ∈ M ∧ emb.right (G.right e) ∈ N := by
    intro e he
    exact (Finset.mem_filter.mp he).2
  have hsource_inj : ∀ e₁ ∈ D, ∀ e₂ ∈ D,
      R.source (emb.lift e₁) s = R.source (emb.lift e₂) s → e₁ = e₂ :=
    one_to_one_source_injective G R i s emb D M N hDsimple hMone hNone hDMN
  let sourceAt : E → E := fun e => R.source (emb.lift e) s
  have hsourceDinj : ∀ e₁ ∈ D, ∀ e₂ ∈ D,
      sourceAt e₁ = sourceAt e₂ → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ heq
    exact hsource_inj e₁ he₁ e₂ he₂ heq
  have hDimagecard : (D.image sourceAt).card = D.card := by
    apply Finset.card_image_iff.mpr
    intro e₁ he₁ e₂ he₂ heq
    exact hsourceDinj e₁ he₁ e₂ he₂ heq
  have hDwin : ∀ e ∈ D,
      G.rectangleEvent S T (sourceAt e) ∧
        G.wins (sourceAt e) (σ.1 (G.left (sourceAt e)))
          (σ.2 (G.right (sourceAt e))) := by
    intro e he
    have heW := Finset.mem_filter.mp he
    have hleftM : emb.left (G.left e) ∈ M := heW.2.1
    have hrightN : emb.right (G.right e) ∈ N := heW.2.2
    have hsourceleft : G.left (sourceAt e) = emb.left (G.left e) s := by
      dsimp [sourceAt]
      calc
        G.left (R.source (emb.lift e) s) = R.H.left (emb.lift e) s :=
          (R.left_eq _ _).symm
        _ = emb.left (G.left e) s := by rw [emb.lift_left]
    have hsourceRight : G.right (sourceAt e) = emb.right (G.right e) s := by
      dsimp [sourceAt]
      calc
        G.right (R.source (emb.lift e) s) = R.H.right (emb.lift e) s :=
          (R.right_eq _ _).symm
        _ = emb.right (G.right e) s := by rw [emb.lift_right]
    have hS : G.left (sourceAt e) ∈ S := by
      apply Finset.mem_image.mpr
      exact ⟨emb.left (G.left e), hleftM, hsourceleft.symm⟩
    have hT : G.right (sourceAt e) ∈ T := by
      apply Finset.mem_image.mpr
      exact ⟨emb.right (G.right e), hrightN, hsourceRight.symm⟩
    refine ⟨⟨hS, hT⟩, ?_⟩
    have hleftanswer := projectedCoordinateStrategy_left M N s ψ hMone hleftM
    have hrightanswer := projectedCoordinateStrategy_right M N s ψ hNone hrightN
    have hwin := hWwin e heW.1
    have hwin_s := hwin s (by simp)
    change G.accept (sourceAt e)
      (σ.1 (G.left (sourceAt e)))
      (σ.2 (G.right (sourceAt e)))
    rw [hsourceleft, hsourceRight, hleftanswer, hrightanswer]
    rw [emb.lift_left, emb.lift_right] at hwin_s
    simpa [sourceAt] using hwin_s
  refine ⟨σ, ?_⟩
  dsimp [S, T, D]
  have hsubimage : D.image sourceAt ⊆ Finset.univ.filter (fun e =>
      G.rectangleEvent S T e ∧
        G.wins e (σ.1 (G.left e)) (σ.2 (G.right e))) := by
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDwin e₀ he₀⟩
  rw [← hDimagecard]
  exact_mod_cast Finset.card_le_card hsubimage

omit [Nonempty E] in
/-- The singleton-coordinate consequence of a robust embedding.  This is the first extraction
step of Appendix A: a strategy winning in coordinate `s` above its threshold yields a
different coordinate and a separable lift that wins on at least a `1 - ε` fraction of base
incidences. -/
theorem _root_.Games.EdgeGame.IsRobustEmbedding.singleton_good
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (γ : ℕ → ℝ) (ε : ℝ)
    (hrobust : IsRobustEmbedding R γ ε)
    (ψ : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B))
    (s : Fin k)
    (hwin : R.H.q.prob (winsOn R ψ ({s} : Finset (Fin k))) ≥ γ 1) :
    ∃ i : Fin k, i ≠ s ∧
      ∃ emb : CoordinateEmbedding R i,
        emb.winProb R ψ ({s} : Finset (Fin k)) ≥ 1 - ε := by
  obtain ⟨i, hi, emb, hemb⟩ := hrobust ψ ({s} : Finset (Fin k))
  have hthreshold : γ ({s} : Finset (Fin k)).card = γ 1 := by
    simp
  have hgood : emb.winProb R ψ ({s} : Finset (Fin k)) ≥ 1 - ε :=
    hemb (by simpa [hthreshold] using hwin)
  exact ⟨i, by simpa using hi, emb, hgood⟩

omit [Nonempty E] in
/-- The singleton extraction of `IsRobustEmbedding.singleton_good`, expressed as the bound on the
mass of bad incidences used by the carrier-cleaning argument. -/
theorem _root_.Games.EdgeGame.IsRobustEmbedding.singleton_bad_mass
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E') (γ : ℕ → ℝ) (ε : ℝ)
    (hrobust : IsRobustEmbedding R γ ε)
    (ψ : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B))
    (s : Fin k)
    (hwin : R.H.q.prob (winsOn R ψ ({s} : Finset (Fin k))) ≥ γ 1) :
    ∃ i : Fin k, i ≠ s ∧
      ∃ emb : CoordinateEmbedding R i,
        G.q.prob (fun e => ¬ winsOn R ψ ({s} : Finset (Fin k)) (emb.lift e)) ≤ ε := by
  obtain ⟨i, hi, emb, hgood⟩ :=
    IsRobustEmbedding.singleton_good R γ ε hrobust ψ s hwin
  refine ⟨i, hi, emb, ?_⟩
  have hbad := G.q.prob_not_eq_one_sub_prob
    (winsOn R ψ ({s} : Finset (Fin k)) ∘ emb.lift)
  dsimp [CoordinateEmbedding.winProb] at hgood
  change G.q.prob (fun e => ¬ winsOn R ψ ({s} : Finset (Fin k)) (emb.lift e)) =
    1 - G.q.prob (winsOn R ψ ({s} : Finset (Fin k)) ∘ emb.lift) at hbad
  rw [hbad]
  linarith

/-- The extraction chain of Appendix A: a singleton robust witness gives the cleaned base
carriers used by the dyadic one-to-one rectangle step. -/
theorem _root_.Games.EdgeGame.exists_clean_carriers_of_robust_embedding
    [Nonempty A] [Nonempty B]
    (G : EdgeGame X Y A B E) {k : ℕ} {E' : Type*}
    [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E')
    (hk : 0 < k) (huniform : G.q = FDist.uniform E)
    (hreg : G.IsBiregular d)
    {ε : ℝ} (hparallel : G.parallelEdgeFraction ≤ ε)
    (hmarginal : HasUniformMarginals R)
    {γ : ℕ → ℝ} (hγ : ∀ m, γ m ≤ G.value)
    (hrobust : IsRobustEmbedding R γ ε) :
    ∃ s : Fin k, ∃ i : Fin k, i ≠ s ∧
      ∃ emb : CoordinateEmbedding R i, ∃ Hat W : Finset E,
        ∃ ψ : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B),
        W ⊆ Hat ∧
        W ⊆ G.simpleRepresentativeCarrier ∧
        (1 - 4 * ε) * (Fintype.card E : ℝ) ≤ (Hat.card : ℝ) ∧
        ((Hat \ W).card : ℝ) ≤ 2 * ε * (Fintype.card E : ℝ) ∧
        (∀ e ∈ W, winsOn R ψ ({s} : Finset (Fin k)) (emb.lift e)) ∧
        (∀ e ∈ Hat,
          0 < leftWeight R s emb ((emb.left (G.left e)) s) ∧
            (leftWeight R s emb ((emb.left (G.left e)) s) : ℝ) ≤
              2 * sizeBlowup R) ∧
        (∀ e ∈ Hat,
          0 < rightWeight R s emb ((emb.right (G.right e)) s) ∧
            (rightWeight R s emb ((emb.right (G.right e)) s) : ℝ) ≤
              2 * sizeBlowup R) ∧
        (∀ e,
          (leftWeight R s emb ((emb.left (G.left e)) s) : ℝ) ≤
            2 * sizeBlowup R →
          (rightWeight R s emb ((emb.right (G.right e)) s) : ℝ) ≤
            2 * sizeBlowup R →
          e ∈ Hat) := by
  let s : Fin k := ⟨0, hk⟩
  obtain ⟨σ, hσ⟩ := G.exists_strategy_value
  let ψ : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B) :=
    coordinatewiseRepeatedStrategy σ
  have hwinbase : γ 1 ≤ G.winProb σ := by
    rw [hσ]
    exact hγ 1
  have hwin : R.H.q.prob (winsOn R ψ ({s} : Finset (Fin k))) ≥ γ 1 := by
    rw [show ψ = coordinatewiseRepeatedStrategy σ from rfl]
    rw [repeated_singleton_winProb_coordinatewise R hmarginal huniform σ s]
    exact hwinbase
  obtain ⟨i, hne, emb, hbad⟩ :=
    IsRobustEmbedding.singleton_bad_mass R γ ε hrobust ψ s hwin
  obtain ⟨W0, hW0sub, hclose0, hW0win⟩ :=
    exists_winning_simple_base_carrier R s i emb ψ ε huniform hbad
  obtain ⟨Hat, W, hsub, hWsimple, hHat, hdef, hWwin, hweightL, hweightR, hHatfull⟩ :=
    exists_clean_full_carriers R s emb d (sizeBlowup R) ε
      hreg hmarginal (by simp) hparallel W0 hW0sub hclose0 ψ hW0win
  refine ⟨s, i, hne, emb, Hat, W, ψ, hsub, hWsimple, hHat, hdef, hWwin, ?_, ?_, ?_⟩
  · simpa using hweightL
  · simpa using hweightR
  · simpa using hHatfull

/-- The paper's asymptotic rectangle selector, in finite form: if `512 ≤ Φ`, `0 < ε < 1/23` and
`δ ≤ (16 Φ log₂(Φ)²)⁻¹`, then every `z > 0` satisfies `8 ≤ log₂ z` (the dyadic large-`z` case) or
`δ ≤ (7/8 - 4ε) / (4 z²)` (the small-`z` case). -/
theorem _root_.Games.EdgeGame.mry_finite_selector_of_size_threshold
    {z Φ δ ε : ℝ}
    (hz : 0 < z) (hΦ : (512 : ℝ) ≤ Φ)
    (hε : 0 < ε ∧ ε < 1 / 23)
    (hδbound : δ ≤ (16 * Φ * (log2 Φ) ^ 2)⁻¹) :
    8 ≤ log2 z ∨ δ ≤ (7 / 8 - 4 * ε) / (4 * z ^ 2) := by
  have log2_le_log2_local {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
      log2 x ≤ log2 y := by
    unfold log2
    exact div_le_div_of_nonneg_right (Real.log_le_log hx hxy)
      (le_of_lt (Real.log_pos one_lt_two))
  by_cases hlarge : 8 ≤ log2 z
  · exact Or.inl hlarge
  · right
    have hzlt : z < (256 : ℝ) := by
      by_contra hn
      have h256z : (256 : ℝ) ≤ z := le_of_not_gt hn
      have hlog := log2_le_log2_local (by norm_num : (0 : ℝ) < 256) h256z
      have hlog256 : log2 (256 : ℝ) = 8 := by
        unfold log2
        rw [show (256 : ℝ) = (2 : ℝ) ^ 8 by norm_num, Real.log_pow]
        field_simp [ne_of_gt (Real.log_pos one_lt_two)]
        norm_num
      linarith
    have hlogΦ : (9 : ℝ) ≤ log2 Φ := by
      have hlog := log2_le_log2_local (by norm_num : (0 : ℝ) < 512) hΦ
      have hlog512 : log2 (512 : ℝ) = 9 := by
        unfold log2
        rw [show (512 : ℝ) = (2 : ℝ) ^ 9 by norm_num, Real.log_pow]
        field_simp [ne_of_gt (Real.log_pos one_lt_two)]
        norm_num
      linarith
    have hΦpos : 0 < Φ := lt_of_lt_of_le (by norm_num) hΦ
    have hlogΦpos : 0 < log2 Φ := lt_of_lt_of_le (by norm_num) hlogΦ
    have hlogsq : (9 : ℝ) ^ 2 ≤ (log2 Φ) ^ 2 := by
      nlinarith
    have hprod : (512 : ℝ) * (9 : ℝ) ^ 2 ≤ Φ * (log2 Φ) ^ 2 := by
      calc
        (512 : ℝ) * (9 : ℝ) ^ 2 ≤ Φ * (9 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hΦ (by positivity)
        _ ≤ Φ * (log2 Φ) ^ 2 :=
          mul_le_mul_of_nonneg_left hlogsq hΦpos.le
    have hden : (16 * 512 * (9 : ℝ) ^ 2 : ℝ) ≤
        16 * Φ * (log2 Φ) ^ 2 := by
      nlinarith [hprod]
    have hden0 : 0 < (16 * 512 * (9 : ℝ) ^ 2 : ℝ) := by norm_num
    have hdenΦ : 0 < 16 * Φ * (log2 Φ) ^ 2 := by positivity
    have hinv : (16 * Φ * (log2 Φ) ^ 2)⁻¹ ≤
        (16 * 512 * (9 : ℝ) ^ 2 : ℝ)⁻¹ :=
      (inv_le_inv₀ hdenΦ hden0).2 hden
    have hnum : (129 / 184 : ℝ) ≤ 7 / 8 - 4 * ε := by
      nlinarith [hε.2]
    have hδsmall : δ ≤ (129 / 184 : ℝ) / (4 * (256 : ℝ) ^ 2) := by
      calc
        δ ≤ (16 * Φ * (log2 Φ) ^ 2)⁻¹ := hδbound
        _ ≤ (16 * 512 * (9 : ℝ) ^ 2 : ℝ)⁻¹ := hinv
        _ ≤ (129 / 184 : ℝ) / (4 * (256 : ℝ) ^ 2) := by norm_num
    have hzsq : (4 : ℝ) * z ^ 2 ≤ 4 * (256 : ℝ) ^ 2 := by
      have hznonneg : 0 ≤ z := hz.le
      nlinarith [sq_nonneg ((256 : ℝ) - z)]
    have hdenz : 0 < (4 : ℝ) * z ^ 2 := by positivity
    have hfinal :
        (129 / 184 : ℝ) / (4 * (256 : ℝ) ^ 2) ≤
          (7 / 8 - 4 * ε) / (4 * z ^ 2) := by
      exact div_le_div₀ (by positivity) hnum hdenz hzsq
    exact hδsmall.trans hfinal

/-- The cap-to-density comparison used in the paper's final rectangle-size calculation.  The
coefficient `1 - 8 * ε` is the stronger coefficient required by the rectangle mass as formed
in the proof; the paper's displayed `1 - 6 * ε` bound follows by the same calculation. -/
theorem _root_.Games.EdgeGame.mry_profile_density_bound_of_cap
    {z Φ δ ε : ℝ}
    (hz : 1 < z) (hzPhi : z ≤ Φ)
    (hε : 0 < ε ∧ ε < 1 / 23)
    (hδbound : δ ≤ (16 * Φ * (log2 Φ) ^ 2)⁻¹) :
    δ ≤ (1 - 8 * ε) / (8 * z * (log2 z) ^ 2) := by
  have hΦ : 1 < Φ := lt_of_lt_of_le hz hzPhi
  have hzpos : 0 < z := lt_trans (by norm_num) hz
  have hΦpos : 0 < Φ := lt_trans (by norm_num) hΦ
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogz : 0 < log2 z := by
    unfold log2
    exact div_pos (Real.log_pos hz) hlog2pos
  have hlogΦ : 0 < log2 Φ := by
    unfold log2
    exact div_pos (Real.log_pos hΦ) hlog2pos
  have hlogmonoLn : Real.log z ≤ Real.log Φ := Real.log_le_log hzpos hzPhi
  have hlogmono : log2 z ≤ log2 Φ := by
    unfold log2
    exact div_le_div_of_nonneg_right hlogmonoLn hlog2pos.le
  have hlogsquare : (log2 z) ^ 2 ≤ (log2 Φ) ^ 2 := by
    rw [sq_le_sq]
    simpa [abs_of_nonneg hlogz.le, abs_of_nonneg hlogΦ.le] using hlogmono
  have hprod : z * (log2 z) ^ 2 ≤ Φ * (log2 Φ) ^ 2 := by
    calc
      z * (log2 z) ^ 2 ≤ Φ * (log2 z) ^ 2 :=
        mul_le_mul_of_nonneg_right hzPhi (sq_nonneg _)
      _ ≤ Φ * (log2 Φ) ^ 2 :=
        mul_le_mul_of_nonneg_left hlogsquare hΦpos.le
  have hdenZ : 0 < 16 * z * (log2 z) ^ 2 := by positivity
  have hdenΦ : 0 < 16 * Φ * (log2 Φ) ^ 2 := by positivity
  have hinv :
      (16 * Φ * (log2 Φ) ^ 2)⁻¹ ≤
        (16 * z * (log2 z) ^ 2)⁻¹ := by
    apply (inv_le_inv₀ hdenΦ hdenZ).2
    calc
      16 * z * (log2 z) ^ 2 = 16 * (z * (log2 z) ^ 2) := by ring
      _ ≤ 16 * (Φ * (log2 Φ) ^ 2) :=
        mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ = 16 * Φ * (log2 Φ) ^ 2 := by ring
  have hnum : (1 / 2 : ℝ) ≤ 1 - 8 * ε := by
    nlinarith [hε.2]
  have hcoef : (1 / 16 : ℝ) ≤ (1 - 8 * ε) / 8 := by
    nlinarith [hnum]
  have hscale :
      (16 * z * (log2 z) ^ 2)⁻¹ ≤
        (1 - 8 * ε) / (8 * z * (log2 z) ^ 2) := by
    calc
      (16 * z * (log2 z) ^ 2)⁻¹ =
          (1 / 16 : ℝ) / (z * (log2 z) ^ 2) := by field_simp
      _ ≤ ((1 - 8 * ε) / 8) / (z * (log2 z) ^ 2) :=
        (div_le_div_iff_of_pos_right (by positivity)).2 hcoef
      _ = (1 - 8 * ε) / (8 * z * (log2 z) ^ 2) := by field_simp
  exact hδbound.trans (hinv.trans hscale)

/-- **MRY, Main Theorem (Theorem 4.1 of the paper).**

For an explicit-edge repeated game with uniform marginals and the stated small blowup, a
regular, mixing, fortified base game of low value admits no robust embedding for any threshold
function bounded by the base value.  The finite rectangle proof is stated with the two explicit
cases `8 ≤ log₂(sizeBlowup R)` and
`δ ≤ (7 / 8 - 4 * ε) / (4 * sizeBlowup R ^ 2)`; the latter is the exact finite endpoint-size
condition supplied by the rank-pair construction. -/
theorem _root_.Games.EdgeGame.mry_no_robust_embedding
    [Nonempty A] [Nonempty B]
    (G : EdgeGame X Y A B E) {k : ℕ} {E' : Type*}
    [Fintype E'] [Nonempty E']
    (R : RepeatedEdgeGame G k E')
    {δ ε Φ : ℝ} {d : ℕ}
    (hk : 0 < k) (hd : 0 < d)
    (huniform : G.q = FDist.uniform E)
    (hregular : G.IsBiregular d)
    (hparallel : G.parallelEdgeFraction ≤ ε)
    (hmixing : G.HasMixing δ ε d)
    (hvalue : G.value ≤ 1 - 20 * ε)
    (hfortified : G.IsFortified δ ε)
    (hmarginal : HasUniformMarginals R)
    (hsize : sizeBlowup R ≤ Φ)
    (hfinite : 8 ≤ log2 (sizeBlowup R) ∨
      δ ≤ (7 / 8 - 4 * ε) / (4 * (sizeBlowup R) ^ 2))
    (hε : 0 < ε ∧ ε < 1 / 23)
    (hδ : 0 < δ)
    (hδbound : δ ≤ (16 * Φ * (log2 Φ) ^ 2)⁻¹) :
    ∀ γ : ℕ → ℝ, (∀ m, γ m ≤ G.value) →
      ¬ IsRobustEmbedding R γ ε := by
  intro γ hγ hrobust
  obtain ⟨s, i, hne, emb, Hat, W, ψ, hsub, hWsimple, hHat, hdef, hWwin, hweightL,
      hweightR, hHatfull⟩ :=
    exists_clean_carriers_of_robust_embedding G R hk huniform hregular hparallel
      hmarginal hγ hrobust
  let z : ℝ := sizeBlowup R
  let α : ℝ := 1 - 8 * ε
  have hz : 0 < z := by
    dsimp [z]
    rw [sizeBlowup_eq_card_ratio]
    positivity
  have hηpos : 0 < 2 * ε := by
    nlinarith [hε.1]
  have hαpos : 0 < α := by
    dsimp [α]
    nlinarith [hε.2]
  have hcarrier : ((1 + α) / 2) * (Fintype.card E : ℝ) ≤ (Hat.card : ℝ) := by
    dsimp [α]
    convert hHat using 1; ring
  have hfinite' : 8 ≤ log2 z ∨
      δ ≤ (7 / 8 - 4 * ε) / (4 * z ^ 2) := by
    simpa [z] using hfinite
  let : Nonempty X :=
    ⟨G.left (Classical.choice (inferInstance : Nonempty E))⟩
  let : Nonempty Y :=
    ⟨G.right (Classical.choice (inferInstance : Nonempty E))⟩
  have hEcardX : (Fintype.card E : ℝ) =
      (d : ℝ) * (Fintype.card X : ℝ) := by
    have hsum : ∑ x : X, G.leftDegree x = Fintype.card E := by
      calc
        ∑ x : X, G.leftDegree x =
            ∑ x : X, ∑ e : E, if G.left e = x then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [leftDegree, Finset.card_filter]
        _ = ∑ e : E, ∑ x : X, if G.left e = x then 1 else 0 := by
          rw [Finset.sum_comm]
        _ = ∑ e : E, 1 := by
          apply Finset.sum_congr rfl
          intro e he
          simp
        _ = Fintype.card E := by simp
    have hsumR : ∑ x : X, (G.leftDegree x : ℝ) = (Fintype.card E : ℝ) := by
      exact_mod_cast hsum
    calc
      (Fintype.card E : ℝ) = ∑ x : X, (G.leftDegree x : ℝ) := hsumR.symm
      _ = ∑ x : X, (d : ℝ) := by simp [hregular.1]
      _ = (d : ℝ) * (Fintype.card X : ℝ) := by simp [mul_comm]
  have hEcardY : (Fintype.card E : ℝ) =
      (d : ℝ) * (Fintype.card Y : ℝ) := by
    have hsum : ∑ y : Y, G.rightDegree y = Fintype.card E := by
      calc
        ∑ y : Y, G.rightDegree y =
            ∑ y : Y, ∑ e : E, if G.right e = y then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro y hy
          rw [rightDegree, Finset.card_filter]
        _ = ∑ e : E, ∑ y : Y, if G.right e = y then 1 else 0 := by
          rw [Finset.sum_comm]
        _ = ∑ e : E, 1 := by
          apply Finset.sum_congr rfl
          intro e he
          simp
        _ = Fintype.card E := by simp
    have hsumR : ∑ y : Y, (G.rightDegree y : ℝ) = (Fintype.card E : ℝ) := by
      exact_mod_cast hsum
    calc
      (Fintype.card E : ℝ) = ∑ y : Y, (G.rightDegree y : ℝ) := hsumR.symm
      _ = ∑ y : Y, (d : ℝ) := by simp [hregular.2]
      _ = (d : ℝ) * (Fintype.card Y : ℝ) := by simp [mul_comm]
  have hselection :
      ∃ (S : Finset (Fin k → X)) (T : Finset (Fin k → Y))
        (M : Finset (Fin k → X)) (N : Finset (Fin k → Y)),
        (∀ v w, v ∈ M → w ∈ M → v s = w s → v = w) ∧
        (∀ v w, v ∈ N → w ∈ N → v s = w s → v = w) ∧
        M ⊆ S ∧ N ⊆ T ∧
        S ⊆ (Finset.univ : Finset X).image emb.left ∧
        T ⊆ (Finset.univ : Finset Y).image emb.right ∧
        (∀ v ∈ S, (leftWeight R s emb (v s) : ℝ) ≤ 2 * z) ∧
        (∀ v ∈ T, (rightWeight R s emb (v s) : ℝ) ≤ 2 * z) ∧
        δ * (Fintype.card X : ℝ) ≤ (M.card : ℝ) ∧
        δ * (Fintype.card Y : ℝ) ≤ (N.card : ℝ) ∧
        (((Hat.filter (fun e =>
            emb.left (G.left e) ∈ M ∧ emb.right (G.right e) ∈ N)) \
            (W.filter (fun e =>
            emb.left (G.left e) ∈ M ∧ emb.right (G.right e) ∈ N))).card : ℝ) ≤
          16 * ε * ((Hat.filter (fun e =>
            emb.left (G.left e) ∈ M ∧ emb.right (G.right e) ∈ N)).card : ℝ) := by
    rcases hfinite' with hlarge | hsmall
    · obtain ⟨p, hp, a, b, hMone0, hNone0, hMsize0, hNsize0, hMabs0, hNabs0, hclose0⟩ :=
        one_to_one_rect_from_same_weights R i s emb Hat W z (2 * ε) α
          hz hlarge d hd hregular hηpos hαpos hcarrier hdef
          hweightL hweightR
      let Kx : ℕ := min (2 ^ (p.1 + 1)) (Nat.floor (2 * z))
      let Ky : ℕ := min (2 ^ (p.2 + 1)) (Nat.floor (2 * z))
      let S : Finset (Fin k → X) :=
        ((Finset.univ : Finset X).filter (fun v =>
          (2 ^ p.1 ≤ leftWeight R s emb (emb.left v s) ∧
            leftWeight R s emb (emb.left v s) < 2 ^ (p.1 + 1)) ∧
          (leftWeight R s emb (emb.left v s) : ℝ) ≤ 2 * z)).image emb.left
      let T : Finset (Fin k → Y) :=
        ((Finset.univ : Finset Y).filter (fun v =>
          (2 ^ p.2 ≤ rightWeight R s emb (emb.right v s) ∧
            rightWeight R s emb (emb.right v s) < 2 ^ (p.2 + 1)) ∧
          (rightWeight R s emb (emb.right v s) : ℝ) ≤ 2 * z)).image emb.right
      let M : Finset (Fin k → X) := cyclicFamily S (fun v => v s) Kx a
      let N : Finset (Fin k → Y) := cyclicFamily T (fun v => v s) Ky b
      have hMone : ∀ v w, v ∈ M → w ∈ M → v s = w s → v = w := by
        simpa [M, Kx, S] using hMone0
      have hNone : ∀ v w, v ∈ N → w ∈ N → v s = w s → v = w := by
        simpa [N, Ky, T] using hNone0
      have hMabs : α * (Fintype.card E : ℝ) /
          (8 * z * (d : ℝ) * (log2 z) ^ 2) ≤ (M.card : ℝ) := by
        simpa [M, Kx, S] using hMabs0
      have hNabs : α * (Fintype.card E : ℝ) /
          (8 * z * (d : ℝ) * (log2 z) ^ 2) ≤ (N.card : ℝ) := by
        simpa [N, Ky, T] using hNabs0
      have hMsubS : M ⊆ S := by
        intro v hv
        exact cyclic_family_subset S (fun v : Fin k → X => v s) a (by simpa [M] using hv)
      have hNsubT : N ⊆ T := by
        intro v hv
        exact cyclic_family_subset T (fun v : Fin k → Y => v s) b (by simpa [N] using hv)
      have hScover : S ⊆ (Finset.univ : Finset X).image emb.left := by
        intro v hv
        have hv' : v ∈
            ((Finset.univ : Finset X).filter (fun x =>
              (2 ^ p.1 ≤ leftWeight R s emb (emb.left x s) ∧
                leftWeight R s emb (emb.left x s) < 2 ^ (p.1 + 1)) ∧
              (leftWeight R s emb (emb.left x s) : ℝ) ≤ 2 * z)).image emb.left := by
          simpa [S] using hv
        obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp hv'
        exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hEq⟩
      have hTcover : T ⊆ (Finset.univ : Finset Y).image emb.right := by
        intro v hv
        have hv' : v ∈
            ((Finset.univ : Finset Y).filter (fun y =>
              (2 ^ p.2 ≤ rightWeight R s emb (emb.right y s) ∧
                rightWeight R s emb (emb.right y s) < 2 ^ (p.2 + 1)) ∧
              (rightWeight R s emb (emb.right y s) : ℝ) ≤ 2 * z)).image emb.right := by
          simpa [T] using hv
        obtain ⟨y, hy, hEq⟩ := Finset.mem_image.mp hv'
        exact Finset.mem_image.mpr ⟨y, Finset.mem_univ _, hEq⟩
      have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlnz : 0 < Real.log z := by
        have hlnz' : 8 * Real.log 2 ≤ Real.log z := by
          exact (le_div_iff₀ hlog2pos).mp (by simpa [log2] using hlarge)
        nlinarith
      have hzgt1 : 1 < z := (Real.log_pos_iff hz.le).mp hlnz
      have hzPhi : z ≤ Φ := by
        simpa [z] using hsize
      have hδcompare : δ ≤ α / (8 * z * (log2 z) ^ 2) :=
        by simpa [α] using
          mry_profile_density_bound_of_cap hzgt1 hzPhi hε hδbound
      have hMdelta : δ * (Fintype.card X : ℝ) ≤ (M.card : ℝ) := by
        calc
          δ * (Fintype.card X : ℝ) ≤
              (α / (8 * z * (log2 z) ^ 2)) * (Fintype.card X : ℝ) := by
            exact mul_le_mul_of_nonneg_right hδcompare (by positivity)
          _ = α * (Fintype.card E : ℝ) /
              (8 * z * (d : ℝ) * (log2 z) ^ 2) := by
            rw [hEcardX]
            field_simp
          _ ≤ (M.card : ℝ) := hMabs
      have hNdelta : δ * (Fintype.card Y : ℝ) ≤ (N.card : ℝ) := by
        calc
          δ * (Fintype.card Y : ℝ) ≤
              (α / (8 * z * (log2 z) ^ 2)) * (Fintype.card Y : ℝ) := by
            exact mul_le_mul_of_nonneg_right hδcompare (by positivity)
          _ = α * (Fintype.card E : ℝ) /
              (8 * z * (d : ℝ) * (log2 z) ^ 2) := by
            rw [hEcardY]
            field_simp
          _ ≤ (N.card : ℝ) := hNabs
      have hSweight : ∀ v ∈ S,
          (leftWeight R s emb (v s) : ℝ) ≤ 2 * z := by
        intro v hv
        obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp hv
        have hupper := (Finset.mem_filter.mp hx).2.2
        have hcoord : emb.left x s = v s := congrFun hEq s
        simpa [hcoord] using hupper
      have hTweight : ∀ v ∈ T,
          (rightWeight R s emb (v s) : ℝ) ≤ 2 * z := by
        intro v hv
        obtain ⟨y, hy, hEq⟩ := Finset.mem_image.mp hv
        have hupper := (Finset.mem_filter.mp hy).2.2
        have hcoord : emb.right y s = v s := congrFun hEq s
        simpa [hcoord] using hupper
      have hclose' : (((Hat.filter (fun e =>
          emb.left (G.left e) ∈ M ∧ emb.right (G.right e) ∈ N)) \
          (W.filter (fun e =>
          emb.left (G.left e) ∈ M ∧ emb.right (G.right e) ∈ N))).card : ℝ) ≤
          8 * (2 * ε) * ((Hat.filter (fun e =>
          emb.left (G.left e) ∈ M ∧ emb.right (G.right e) ∈ N)).card : ℝ) := by
        simpa [S, T, M, N] using hclose0
      have hclose : (((Hat.filter (fun e =>
          emb.left (G.left e) ∈ M ∧ emb.right (G.right e) ∈ N)) \
          (W.filter (fun e =>
          emb.left (G.left e) ∈ M ∧ emb.right (G.right e) ∈ N))).card : ℝ) ≤
          16 * ε * ((Hat.filter (fun e =>
          emb.left (G.left e) ∈ M ∧ emb.right (G.right e) ∈ N)).card : ℝ) := by
        calc
          (((Hat.filter (fun e =>
              emb.left (G.left e) ∈ M ∧ emb.right (G.right e) ∈ N)) \
              (W.filter (fun e =>
              emb.left (G.left e) ∈ M ∧ emb.right (G.right e) ∈ N))).card : ℝ) ≤
              8 * (2 * ε) * ((Hat.filter (fun e =>
              emb.left (G.left e) ∈ M ∧ emb.right (G.right e) ∈ N)).card : ℝ) := hclose'
          _ = 16 * ε * ((Hat.filter (fun e =>
              emb.left (G.left e) ∈ M ∧ emb.right (G.right e) ∈ N)).card : ℝ) := by ring
      exact ⟨S, T, M, N, hMone, hNone, hMsubS, hNsubT, hScover, hTcover, hSweight, hTweight,
        hMdelta, hNdelta, hclose⟩
    · let e₀ : E := Classical.choice (inferInstance : Nonempty E)
      let q : ℕ := (Finset.univ.filter (fun h => R.source h i = e₀)).card
      have hqz : z = (q : ℝ) := by
        simpa [z, q] using
          (sizeBlowup_eq_source_fiber_card R hmarginal i e₀)
      have hqreal : 0 < (q : ℝ) := by
        rw [← hqz]
        exact hz
      have hqpos : 0 < q := by
        exact_mod_cast hqreal
      have hδsmall : δ ≤ (7 / 8 - 4 * ε) / (4 * (q : ℝ) ^ 2) := by
        simpa [hqz] using hsmall
      have hHatSmall : (1 - 4 * ε) * (Fintype.card E : ℝ) ≤ (Hat.card : ℝ) := by
        convert hcarrier using 1; dsimp [α]; ring
      obtain ⟨S, T, M, N, hMone, hNone, hMsubS, hNsubT, hScover, hTcover,
          hSweight, hTweight, hMdelta, hNdelta, hclose⟩ :=
        one_to_one_rect_from_exact_rank R i s emb Hat W z δ ε q hqz hqpos hδsmall
          d hd hregular hε.1 hε.2 hHatSmall hdef hweightL hweightR
      exact ⟨S, T, M, N, hMone, hNone, hMsubS, hNsubT, hScover, hTcover, hSweight, hTweight,
        hMdelta, hNdelta, hclose⟩
  obtain ⟨S, T, M, N, hMone, hNone, hMsubS, hNsubT, hScover, hTcover, hSweight, hTweight,
      hMdelta, hNdelta, hclose0⟩ := hselection
  let U : Finset X := Finset.univ.filter (fun x => emb.left x ∈ M)
  let V : Finset Y := Finset.univ.filter (fun y => emb.right y ∈ N)
  let Ms : Finset X := M.image (fun v : Fin k → X => v s)
  let Ns : Finset Y := N.image (fun v : Fin k → Y => v s)
  have hUimage : U.image emb.left = M := by
    ext v
    constructor
    · intro hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hx).2
    · intro hv
      obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (hScover (hMsubS hv))
      apply Finset.mem_image.mpr
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hEq⟩
      simpa [hEq] using hv
  have hVimage : V.image emb.right = N := by
    ext v
    constructor
    · intro hv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hy).2
    · intro hv
      obtain ⟨y, hy, hEq⟩ := Finset.mem_image.mp (hTcover (hNsubT hv))
      apply Finset.mem_image.mpr
      refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hEq⟩
      simpa [hEq] using hv
  have hUimage_card : (U.image emb.left).card = U.card := by
    apply Finset.card_image_iff.mpr
    intro x hx y hy hxy
    exact emb.left_injective R i hxy
  have hVimage_card : (V.image emb.right).card = V.card := by
    apply Finset.card_image_iff.mpr
    intro x hx y hy hxy
    exact emb.right_injective R i hxy
  have hUcard : (U.card : ℝ) = (M.card : ℝ) := by
    calc
      (U.card : ℝ) = ((U.image emb.left).card : ℝ) := by
        exact_mod_cast hUimage_card.symm
      _ = (M.card : ℝ) := by rw [hUimage]
  have hVcard : (V.card : ℝ) = (N.card : ℝ) := by
    calc
      (V.card : ℝ) = ((V.image emb.right).card : ℝ) := by
        exact_mod_cast hVimage_card.symm
      _ = (N.card : ℝ) := by rw [hVimage]
  have hMimage_card : Ms.card = M.card := by
    apply Finset.card_image_iff.mpr
    intro v hv w hw hEq
    exact hMone v w hv hw hEq
  have hNimage_card : Ns.card = N.card := by
    apply Finset.card_image_iff.mpr
    intro v hv w hw hEq
    exact hNone v w hv hw hEq
  have hMscard : (Ms.card : ℝ) = (M.card : ℝ) := by
    exact_mod_cast hMimage_card
  have hNscard : (Ns.card : ℝ) = (N.card : ℝ) := by
    exact_mod_cast hNimage_card
  have hUlarge : δ * (Fintype.card X : ℝ) ≤ (U.card : ℝ) := by
    rw [hUcard]
    exact hMdelta
  have hVlarge : δ * (Fintype.card Y : ℝ) ≤ (V.card : ℝ) := by
    rw [hVcard]
    exact hNdelta
  have hMslarge : δ * (Fintype.card X : ℝ) ≤ (Ms.card : ℝ) := by
    rw [hMscard]
    exact hMdelta
  have hNslarge : δ * (Fintype.card Y : ℝ) ≤ (Ns.card : ℝ) := by
    rw [hNscard]
    exact hNdelta
  have hMpos : 0 < (M.card : ℝ) := by
    exact lt_of_lt_of_le (mul_pos hδ (by positivity)) hMdelta
  have hNpos : 0 < (N.card : ℝ) := by
    exact lt_of_lt_of_le (mul_pos hδ (by positivity)) hNdelta
  have hMweight : ∀ v ∈ M,
      (leftWeight R s emb (v s) : ℝ) ≤ 2 * z := by
    intro v hv
    exact hSweight v (hMsubS hv)
  have hNweight : ∀ v ∈ N,
      (rightWeight R s emb (v s) : ℝ) ≤ 2 * z := by
    intro v hv
    exact hTweight v (hNsubT hv)
  let HatRect : Finset E := Hat.filter (fun e =>
    emb.left (G.left e) ∈ M ∧ emb.right (G.right e) ∈ N)
  let WRect : Finset E := W.filter (fun e =>
    emb.left (G.left e) ∈ M ∧ emb.right (G.right e) ∈ N)
  have hHatRectEq : HatRect = Finset.univ.filter (G.rectangleEvent U V) := by
    ext e
    constructor
    · intro he
      have he' := Finset.mem_filter.mp he
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change G.left e ∈ U ∧ G.right e ∈ V
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.2.2⟩⟩
    · intro he
      have he' := Finset.mem_filter.mp he
      have hrect : G.left e ∈ U ∧ G.right e ∈ V := by
        simpa [rectangleEvent] using he'.2
      have hL := hMweight _ (Finset.mem_filter.mp hrect.1).2
      have hR := hNweight _ (Finset.mem_filter.mp hrect.2).2
      have heHat : e ∈ Hat := by
        apply hHatfull e
        · simpa [z] using hL
        · simpa [z] using hR
      apply Finset.mem_filter.mpr
      exact ⟨heHat, ⟨(Finset.mem_filter.mp hrect.1).2,
        (Finset.mem_filter.mp hrect.2).2⟩⟩
  have hHatRectCard : (HatRect.card : ℝ) =
      (G.rectangleEdgeCount U V : ℝ) := by
    rw [hHatRectEq]
    rfl
  have hWRectSub : WRect ⊆ HatRect := by
    intro e he
    have he' := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hsub he'.1, he'.2⟩
  have hcloseRect0 : ((HatRect \ WRect).card : ℝ) ≤
      16 * ε * (HatRect.card : ℝ) := by
    simpa [HatRect, WRect] using hclose0
  have hcloseRect : ((HatRect \ WRect).card : ℝ) ≤
      16 * ε * (HatRect.card : ℝ) := by
    exact hcloseRect0
  have hsplitRect : ((HatRect \ WRect).card : ℝ) +
      (WRect.card : ℝ) = (HatRect.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hWRectSub
  have hWRectLower : (1 - 16 * ε) * (HatRect.card : ℝ) ≤
      (WRect.card : ℝ) := by
    linarith only [hsplitRect, hcloseRect]
  have hUpos : 0 < (U.card : ℝ) := by
    rw [hUcard]
    exact hMpos
  have hVpos : 0 < (V.card : ℝ) := by
    rw [hVcard]
    exact hNpos
  have hMspos : 0 < (Ms.card : ℝ) := by
    rw [hMscard]
    exact hMpos
  have hNspos : 0 < (Ns.card : ℝ) := by
    rw [hNscard]
    exact hNpos
  let Q : ℝ := (d : ℝ) / (Fintype.card Y : ℝ) *
    (M.card : ℝ) * (N.card : ℝ)
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast hd
  have hYcardpos : 0 < (Fintype.card Y : ℝ) := by positivity
  have hQpos : 0 < Q := by
    dsimp [Q]
    exact mul_pos (mul_pos (div_pos hdpos hYcardpos) hMpos) hNpos
  have hmixUV := hmixing U V ⟨hUlarge, hVlarge⟩
  have hratioUVlower : (1 - ε) * (d : ℝ) / (Fintype.card Y : ℝ) ≤
      (G.rectangleEdgeCount U V : ℝ) /
        ((U.card : ℝ) * (V.card : ℝ)) := by
    have habs := abs_le.mp hmixUV
    have hlower : -(ε * ((d : ℝ) / (Fintype.card Y : ℝ))) ≤
        (G.rectangleEdgeCount U V : ℝ) /
            ((U.card : ℝ) * (V.card : ℝ)) -
          (d : ℝ) / (Fintype.card Y : ℝ) := by
      simpa [div_eq_mul_inv, mul_assoc] using habs.1
    calc
      (1 - ε) * (d : ℝ) / (Fintype.card Y : ℝ) =
          (d : ℝ) / (Fintype.card Y : ℝ) -
            ε * ((d : ℝ) / (Fintype.card Y : ℝ)) := by ring
      _ ≤ (G.rectangleEdgeCount U V : ℝ) /
          ((U.card : ℝ) * (V.card : ℝ)) := by
        linarith only [hlower]
  have hrectUVlower : (1 - ε) * (d : ℝ) / (Fintype.card Y : ℝ) *
      (U.card : ℝ) * (V.card : ℝ) ≤
        (G.rectangleEdgeCount U V : ℝ) := by
    have h := (le_div_iff₀ (mul_pos hUpos hVpos)).mp hratioUVlower
    simpa [mul_assoc] using h
  have hHatRectLower : (1 - ε) * Q ≤ (HatRect.card : ℝ) := by
    calc
      (1 - ε) * Q = (1 - ε) * (d : ℝ) /
          (Fintype.card Y : ℝ) * (U.card : ℝ) * (V.card : ℝ) := by
        dsimp [Q]
        rw [← hUcard, ← hVcard]
        ring
      _ ≤ (G.rectangleEdgeCount U V : ℝ) := hrectUVlower
      _ = (HatRect.card : ℝ) := by rw [← hHatRectCard]
  have hmixMN := hmixing Ms Ns ⟨hMslarge, hNslarge⟩
  have hratioMNlower : (1 - ε) * (d : ℝ) / (Fintype.card Y : ℝ) ≤
      (G.rectangleEdgeCount Ms Ns : ℝ) /
        ((Ms.card : ℝ) * (Ns.card : ℝ)) := by
    have habs := abs_le.mp hmixMN
    have hlower : -(ε * ((d : ℝ) / (Fintype.card Y : ℝ))) ≤
        (G.rectangleEdgeCount Ms Ns : ℝ) /
            ((Ms.card : ℝ) * (Ns.card : ℝ)) -
          (d : ℝ) / (Fintype.card Y : ℝ) := by
      simpa [div_eq_mul_inv, mul_assoc] using habs.1
    calc
      (1 - ε) * (d : ℝ) / (Fintype.card Y : ℝ) =
          (d : ℝ) / (Fintype.card Y : ℝ) -
            ε * ((d : ℝ) / (Fintype.card Y : ℝ)) := by ring
      _ ≤ (G.rectangleEdgeCount Ms Ns : ℝ) /
          ((Ms.card : ℝ) * (Ns.card : ℝ)) := by
        linarith only [hlower]
  have hrectMNlower : (1 - ε) * Q ≤
      (G.rectangleEdgeCount Ms Ns : ℝ) := by
    have h := (le_div_iff₀ (mul_pos hMspos hNspos)).mp hratioMNlower
    calc
      (1 - ε) * Q = (1 - ε) * (d : ℝ) /
          (Fintype.card Y : ℝ) * (Ms.card : ℝ) * (Ns.card : ℝ) := by
        dsimp [Q]
        rw [hMscard, hNscard]
        ring
      _ ≤ (G.rectangleEdgeCount Ms Ns : ℝ) := by
        simpa [mul_assoc] using h
  have hratioMNupper :
      (G.rectangleEdgeCount Ms Ns : ℝ) /
        ((Ms.card : ℝ) * (Ns.card : ℝ)) ≤
      (1 + ε) * (d : ℝ) / (Fintype.card Y : ℝ) := by
    have habs := abs_le.mp hmixMN
    have hupper :
        (G.rectangleEdgeCount Ms Ns : ℝ) /
            ((Ms.card : ℝ) * (Ns.card : ℝ)) -
          (d : ℝ) / (Fintype.card Y : ℝ) ≤
        ε * ((d : ℝ) / (Fintype.card Y : ℝ)) := by
      simpa [div_eq_mul_inv, mul_assoc] using habs.2
    calc
      (G.rectangleEdgeCount Ms Ns : ℝ) /
          ((Ms.card : ℝ) * (Ns.card : ℝ)) ≤
          (d : ℝ) / (Fintype.card Y : ℝ) +
            ε * ((d : ℝ) / (Fintype.card Y : ℝ)) := by
        linarith only [hupper]
      _ = (1 + ε) * (d : ℝ) / (Fintype.card Y : ℝ) := by ring
  have hrectMNupper : (G.rectangleEdgeCount Ms Ns : ℝ) ≤
      (1 + ε) * Q := by
    have h := (div_le_iff₀ (mul_pos hMspos hNspos)).mp hratioMNupper
    calc
      (G.rectangleEdgeCount Ms Ns : ℝ) ≤
          (1 + ε) * (d : ℝ) / (Fintype.card Y : ℝ) *
            (Ms.card : ℝ) * (Ns.card : ℝ) := by
        simpa [mul_assoc] using h
      _ = (1 + ε) * Q := by
        dsimp [Q]
        rw [hMscard, hNscard]
        ring
  have hrectpos : 0 < (G.rectangleEdgeCount Ms Ns : ℝ) := by
    have hεone : ε < 1 := lt_trans hε.2 (by norm_num)
    have hcoef : 0 < 1 - ε := by linarith only [hεone]
    exact lt_of_lt_of_le (mul_pos hcoef hQpos) hrectMNlower
  obtain ⟨σ, hacc0⟩ := one_to_one_carrier_strategy G R i s emb ψ W M N
    hWsimple hWwin hMone hNone
  let Acc : Finset E := Finset.univ.filter (fun e =>
    G.rectangleEvent Ms Ns e ∧
      G.wins e (σ.1 (G.left e)) (σ.2 (G.right e)))
  have hacc : (WRect.card : ℝ) ≤ (Acc.card : ℝ) := by
    simpa [WRect, Ms, Ns, Acc] using hacc0
  have hε16 : ε ≤ (1 / 16 : ℝ) := by
    exact le_trans (le_of_lt hε.2) (by norm_num)
  have hmul16 : 16 * ε ≤ (1 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hε16 (show (0 : ℝ) ≤ 16 by norm_num)
    norm_num at h ⊢
    exact h
  have hcoef16 : 0 ≤ 1 - 16 * ε := by linarith only [hmul16]
  have hcoef1 : 0 < 1 - ε := by
    have hεone : ε < 1 := lt_trans hε.2 (by norm_num)
    linarith only [hεone]
  have haccLower : (1 - 16 * ε) * (1 - ε) * Q ≤
      (Acc.card : ℝ) := by
    calc
      (1 - 16 * ε) * (1 - ε) * Q =
          (1 - 16 * ε) * ((1 - ε) * Q) := by ring
      _ ≤ (1 - 16 * ε) * (HatRect.card : ℝ) :=
        mul_le_mul_of_nonneg_left hHatRectLower hcoef16
      _ ≤ (WRect.card : ℝ) := hWRectLower
      _ ≤ (Acc.card : ℝ) := hacc
  have hplus : 0 < 1 + ε := by linarith only [hε.1]
  have hratioLower :
      ((1 - 16 * ε) * (1 - ε)) / (1 + ε) ≤
        (Acc.card : ℝ) / (G.rectangleEdgeCount Ms Ns : ℝ) := by
    apply (le_div_iff₀ hrectpos).2
    have hcoeffnonneg : 0 ≤
        ((1 - 16 * ε) * (1 - ε)) / (1 + ε) := by
      exact div_nonneg (mul_nonneg hcoef16 (le_of_lt hcoef1)) (le_of_lt hplus)
    calc
      ((1 - 16 * ε) * (1 - ε)) / (1 + ε) *
          (G.rectangleEdgeCount Ms Ns : ℝ) ≤
          ((1 - 16 * ε) * (1 - ε)) / (1 + ε) *
            ((1 + ε) * Q) :=
        mul_le_mul_of_nonneg_left hrectMNupper hcoeffnonneg
      _ = (1 - 16 * ε) * (1 - ε) * Q := by
        field_simp [ne_of_gt hplus]
      _ ≤ (Acc.card : ℝ) := haccLower
  have hstrict : (1 - 19 * ε) <
      ((1 - 16 * ε) * (1 - ε)) / (1 + ε) := by
    apply (lt_div_iff₀ hplus).2
    nlinarith only [hε.1, sq_nonneg ε]
  have hvalueMargin : G.value + ε ≤ 1 - 19 * ε := by
    linarith only [hvalue]
  have hcount : G.value + ε <
      (Acc.card : ℝ) / (G.rectangleEdgeCount Ms Ns : ℝ) := by
    exact hvalueMargin.trans_lt (hstrict.trans_le hratioLower)
  exact not_fortified_of_strategy_card_ratio G Ms Ns σ δ ε huniform hfortified
    ⟨hMslarge, hNslarge⟩ hrectpos (by simpa [Acc] using hcount)

set_option maxHeartbeats 5000000 in
/-- The Main Theorem for a finite profile, after transporting a finite canonical presentation.
The repeated-record commutation equality is a hypothesis, because an arbitrary black-box scheme
does not provide it from uniform marginals alone. -/
theorem _root_.Games.EdgeGame.mry_no_robust_embedding_of_finite_profile_commutes
    {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    {n k : ℕ}
    (P : MRYFiniteRepeatedEdgeProfile Alphabet k)
    (Gc : MRYFiniteCanonicalGame n Alphabet)
    {X Y A B E C' : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E] [Fintype C']
    [Nonempty A] [Nonempty B] [Nonempty E] [Nonempty C']
    (ex : X ≃ Fin (Gc.1.val + 1)) (ey : Y ≃ Fin (Gc.2.1.val + 1))
    (ea : A ≃ Alphabet) (eb : B ≃ Alphabet) (ee : E ≃ Fin (n + 1))
    (ec : C' ≃ P.carrier n Gc)
    (R' : RepeatedEdgeGame
      (relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame Gc)
        ex ey ea eb ee) k C')
    (hcomm :
      letI := P.carrierFintype n Gc
      letI := P.carrierNonempty n Gc
      R' = relabelRepeatedPresentationWithCarrier
        (P.repeated n Gc) ex ey ea eb ee ec)
    {δ ε : ℝ} {d : ℕ}
    (hk : 0 < k) (hd : 0 < d)
    (huniform :
      (relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame Gc)
        ex ey ea eb ee).q = FDist.uniform E)
    (hregular :
      (relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame Gc)
        ex ey ea eb ee).IsBiregular d)
    (hparallel :
      (relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame Gc)
        ex ey ea eb ee).parallelEdgeFraction ≤ ε)
    (hmixing :
      (relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame Gc)
        ex ey ea eb ee).HasMixing δ ε d)
    (hvalue :
      (relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame Gc)
        ex ey ea eb ee).value ≤ 1 - 20 * ε)
    (hfortified :
      (relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame Gc)
        ex ey ea eb ee).IsFortified δ ε)
    (hmarginal : HasUniformMarginals R')
    (hε : 0 < ε ∧ ε < 1 / 23)
    (hδ : 0 < δ)
    (hΦlarge : (512 : ℝ) ≤ mryFiniteProfileSizeBlowup P n)
    (hδbound : δ ≤
      (16 * mryFiniteProfileSizeBlowup P n *
        (log2 (mryFiniteProfileSizeBlowup P n)) ^ 2)⁻¹) :
    ∀ γ : ℕ → ℝ,
      (∀ m, γ m ≤
        (relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame Gc)
          ex ey ea eb ee).value) →
      ¬ IsRobustEmbedding R' γ ε := by
  let Φ : ℝ := mryFiniteProfileSizeBlowup P n
  have hsize : sizeBlowup R' ≤ Φ := by
    dsimp [Φ]
    exact sizeBlowup_relabelled_finite_profile_le_of_commutes
      P Gc ex ey ea eb ee ec R' hcomm
  have hz : 0 < sizeBlowup R' := by
    rw [sizeBlowup_eq_card_ratio]
    positivity
  have hfinite : 8 ≤ log2 (sizeBlowup R') ∨
      δ ≤ (7 / 8 - 4 * ε) / (4 * (sizeBlowup R') ^ 2) := by
    exact mry_finite_selector_of_size_threshold hz hΦlarge hε hδbound
  exact mry_no_robust_embedding
    (G := relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame Gc)
      ex ey ea eb ee) (R := R') (Φ := Φ) hk hd huniform hregular hparallel
    hmixing hvalue hfortified hmarginal hsize hfinite hε hδ hδbound

set_option maxHeartbeats 5000000 in
/-- The Main Theorem for any label-independent scheme.  The profile and output instances are
derived from the scheme fields; the game-theoretic hypotheses of the paper remain explicit. -/
theorem _root_.Games.EdgeGame.mry_no_robust_embedding_of_scheme
    {X0 Y0 E0 : Type}
    [Fintype X0] [Fintype Y0] [Fintype E0] [Nonempty E0]
    {Alphabet : Type uA} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    {n k : ℕ}
    (scheme : MRYRepeatedEdgeScheme
      (X := X0) (Y := Y0) (A := Alphabet) (B := Alphabet) (E := E0) k)
    (Gc : MRYFiniteCanonicalGame n Alphabet)
    {X Y E : Type} {A B : Type uA}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Nonempty A] [Nonempty B] [Nonempty E]
    (ex : X ≃ Fin (Gc.1.val + 1)) (ey : Y ≃ Fin (Gc.2.1.val + 1))
    (ea : A ≃ Alphabet) (eb : B ≃ Alphabet) (ee : E ≃ Fin (n + 1))
    {δ ε : ℝ} {d : ℕ}
    (hk : 0 < k) (hd : 0 < d)
    (hregular :
      (relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame Gc)
        ex ey ea eb ee).IsBiregular d)
    (hparallel :
      (relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame Gc)
        ex ey ea eb ee).parallelEdgeFraction ≤ ε)
    (hmixing :
      (relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame Gc)
        ex ey ea eb ee).HasMixing δ ε d)
    (hvalue :
      (relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame Gc)
        ex ey ea eb ee).value ≤ 1 - 20 * ε)
    (hfortified :
      (relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame Gc)
        ex ey ea eb ee).IsFortified δ ε)
    (hε : 0 < ε ∧ ε < 1 / 23)
    (hδ : 0 < δ)
    (hΦlarge :
      (512 : ℝ) ≤
        mryFiniteProfileSizeBlowup
          (mryFiniteRepeatedEdgeProfileOfScheme scheme) n)
    (hδbound :
      δ ≤
        (16 * mryFiniteProfileSizeBlowup
            (mryFiniteRepeatedEdgeProfileOfScheme scheme) n *
          (log2 (mryFiniteProfileSizeBlowup
            (mryFiniteRepeatedEdgeProfileOfScheme scheme) n)) ^ 2)⁻¹) :
    letI := scheme.carrierFintype
      (relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame Gc)
        ex ey ea eb ee)
    letI := scheme.carrierNonempty
      (relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame Gc)
        ex ey ea eb ee)
    ∀ γ : ℕ → ℝ,
      (∀ m, γ m ≤
        (relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame Gc)
          ex ey ea eb ee).value) →
      ¬ IsRobustEmbedding
        (scheme.repeated
          (relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame Gc)
            ex ey ea eb ee)) γ ε := by
  let P := mryFiniteRepeatedEdgeProfileOfScheme scheme
  let G' := relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame Gc)
    ex ey ea eb ee
  let := P.carrierFintype n Gc
  let := P.carrierNonempty n Gc
  let := scheme.carrierFintype G'
  let := scheme.carrierNonempty G'
  let R' := scheme.repeated G'
  have huniform : G'.q = FDist.uniform E := by
    simpa [G'] using
      (relabelBasePresentation_q_uniform
        (MRYFiniteCanonicalGame.toEdgeGame Gc) (by rfl) ex ey ea eb ee)
  have hmarginal : HasUniformMarginals R' := by
    dsimp [R']
    exact scheme.uniformMarginals G'
  have hcomm :
      R' =
        relabelRepeatedPresentationWithCarrier
          (P.repeated n Gc) ex ey ea eb ee
          (scheme.relabelCarrierEquiv
            (MRYFiniteCanonicalGame.toEdgeGame Gc) ex ey ea eb ee) := by
    simpa [R', P, G'] using
      (mryFiniteRepeatedEdgeProfileOfScheme_relabel_commutes
        scheme Gc ex ey ea eb ee)
  have hΦlarge' : (512 : ℝ) ≤ mryFiniteProfileSizeBlowup P n := by
    simpa [P] using hΦlarge
  have hδbound' :
      δ ≤ (16 * mryFiniteProfileSizeBlowup P n *
        (log2 (mryFiniteProfileSizeBlowup P n)) ^ 2)⁻¹ := by
    simpa [P] using hδbound
  simpa [R', G'] using
    (mry_no_robust_embedding_of_finite_profile_commutes
      (P := P) (Gc := Gc) ex ey ea eb ee
      (scheme.relabelCarrierEquiv
        (MRYFiniteCanonicalGame.toEdgeGame Gc) ex ey ea eb ee)
      R' hcomm hk hd huniform hregular hparallel hmixing hvalue hfortified hmarginal
      hε hδ hΦlarge' hδbound')

set_option maxHeartbeats 5000000 in
/-- The random game of Lemma D.1 combined with the deterministic Main Theorem: with probability
at least `99/100` the sampled game admits no robust embedding.  The finite parallel-edge, value-gap,
size and rectangle-selector hypotheses are explicit; they are the finite parameter conditions needed
to apply the paper's asymptotic statement. -/
theorem _root_.Games.EdgeGame.random_csp_no_robust_embedding
    {d t k : ℕ} (hd : 0 < d) (ht : 0 < t) (hk : 0 < k)
    {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    [Nonempty (Fin d × Fin t)]
    (β : NNReal) (hβ : β ≤ 1) (η δ Φ : ℝ)
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hdlog : 4 * (1 + Real.log (Fintype.card Alphabet : ℝ)) /
        (η ^ (2 : ℕ) * δ ^ (2 : ℕ)) < (d : ℝ))
    (hbudget :
      (1 / 200 : ℝ) +
          2 * (2 : ℝ) ^ (2 * t) *
            Real.exp (-η ^ (2 : ℕ) * δ ^ (4 : ℕ) * (d : ℝ) * (t : ℝ) / 8) +
          2 * Real.exp (-2 * (t : ℝ)) ≤
        1 / 100)
    (hε : 2 * η < 1 / 23)
    (hgap : (β : ℝ) + η ≤ 1 - 40 * η)
    (hparallel : 200 * (d : ℝ) ^ (2 : ℕ) ≤
      2 * η * (Fintype.card (Fin d × Fin t) : ℝ))
    (family : MRYRepeatedEdgeFamily (fun z :
      (Fin d → Equiv.Perm (Fin t)) ×
        (((Fin d × Fin t) × (Alphabet × Alphabet)) → Bool) =>
      randomCspGame hd ht z) k)
    (hmarginal : ∀ z, letI := family.carrierFintype z; letI := family.carrierNonempty z;
      HasUniformMarginals (family.repeated z))
    (hsize : ∀ z, letI := family.carrierFintype z; letI := family.carrierNonempty z;
      sizeBlowup (family.repeated z) ≤ Φ)
    (hΦlarge : (512 : ℝ) ≤ Φ)
    (hδbound : δ ≤ (16 * Φ * (log2 Φ) ^ 2)⁻¹) :
    ((FDist.uniform (Fin d → Equiv.Perm (Fin t))).prod
        (randomConstraintTable β hβ)).prob
      (fun z =>
        ∀ γ : ℕ → ℝ,
          (∀ m, γ m ≤ (randomCspGame (Alphabet := Alphabet) hd ht z).value) →
          letI := family.carrierFintype z
          letI := family.carrierNonempty z
          ¬ IsRobustEmbedding (family.repeated z) γ (2 * η)) ≥
      (99 / 100 : ℝ) := by
  classical
  let Ω := Fin d → Equiv.Perm (Fin t)
  let Table := ((Fin d × Fin t) × (Alphabet × Alphabet)) → Bool
  let μ : FDist Ω := FDist.uniform Ω
  let ν : FDist Table := randomConstraintTable β hβ
  let Good : Ω × Table → Prop := fun z =>
    (randomCspGame hd ht z).IsBiregular d ∧
      (randomCspGame hd ht z).parallelEdgeCount ≤ 200 * d ^ (2 : ℕ) ∧
      (randomCspGame hd ht z).HasMixing δ η d ∧
      (randomCspGame hd ht z).value ≤ (β : ℝ) + η ∧
      (β : ℝ) - η ≤ (randomCspGame hd ht z).value ∧
      (randomCspGame hd ht z).IsFortified δ (2 * η)
  let NoRobust : Ω × Table → Prop := fun z =>
    let := family.carrierFintype z
    let := family.carrierNonempty z
    ∀ γ : ℕ → ℝ,
      (∀ m, γ m ≤ (randomCspGame hd ht z).value) →
      ¬ IsRobustEmbedding (family.repeated z) γ (2 * η)
  have hgoodprob : (99 / 100 : ℝ) ≤ (μ.prod ν).prob Good := by
    simpa [Good, μ, ν, Ω, Table, randomCspGame] using
      (random_csp hd ht β hβ η δ hη hηhalf hδ hδ1 hdlog hbudget)
  have hgood_to_noRobust : ∀ z, Good z → NoRobust z := by
    intro z hz
    let := family.carrierFintype z
    let := family.carrierNonempty z
    dsimp [NoRobust]
    intro γ hγ hrobust
    have hEposNat : 0 < Fintype.card (Fin d × Fin t) := by
      simpa [Fintype.card_prod] using Nat.mul_pos hd ht
    have hEpos : 0 < (Fintype.card (Fin d × Fin t) : ℝ) := by
      exact_mod_cast hEposNat
    have htposNat : 0 < Fintype.card (Fin t) := by
      simpa using ht
    have htpos : 0 < (Fintype.card (Fin t) : ℝ) := by
      exact_mod_cast htposNat
    have hcount :
        (randomCspGame hd ht z).parallelEdgeCount ≤
          2 * η * (Fintype.card (Fin d × Fin t) : ℝ) := by
      calc
        ((randomCspGame hd ht z).parallelEdgeCount : ℝ) ≤
            (200 * d ^ (2 : ℕ) : ℕ) := by
          exact_mod_cast hz.2.1
        _ = 200 * (d : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ 2 * η * (Fintype.card (Fin d × Fin t) : ℝ) := hparallel
    have hparallel' :
        (randomCspGame hd ht z).parallelEdgeFraction ≤ 2 * η := by
      unfold parallelEdgeFraction
      exact (div_le_iff₀ hEpos).2 hcount
    have hmix' : (randomCspGame hd ht z).HasMixing δ (2 * η) d := by
      intro S T hlarge
      have hmixη := hz.2.2.1 S T hlarge
      have hnum : η * (d : ℝ) ≤ (2 * η) * (d : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ d by positivity]
      have hscale :
          η * (d : ℝ) / (Fintype.card (Fin t) : ℝ) ≤
            (2 * η) * (d : ℝ) / (Fintype.card (Fin t) : ℝ) := by
        exact div_le_div_of_nonneg_right hnum htpos.le
      exact hmixη.trans hscale
    have hvalue' :
        (randomCspGame hd ht z).value ≤ 1 - 20 * (2 * η) := by
      calc
        (randomCspGame hd ht z).value ≤ (β : ℝ) + η := hz.2.2.2.1
        _ ≤ 1 - 40 * η := hgap
        _ = 1 - 20 * (2 * η) := by ring
    have hε' : 0 < 2 * η ∧ 2 * η < 1 / 23 := by
      exact ⟨by positivity, hε⟩
    have hzpos : 0 < sizeBlowup (family.repeated z) := by
      rw [sizeBlowup_eq_card_ratio]
      positivity
    have hfinite' := mry_finite_selector_of_size_threshold hzpos hΦlarge hε' hδbound
    have hMargz : HasUniformMarginals (family.repeated z) := by
      simpa using hmarginal z
    have hsizez : sizeBlowup (family.repeated z) ≤ Φ := by
      simpa using hsize z
    have hmain := mry_no_robust_embedding
      (G := randomCspGame hd ht z) (R := family.repeated z) hk hd (by rfl)
      hz.1 hparallel' hmix' hvalue' hz.2.2.2.2.2 hMargz hsizez
      hfinite' hε' hδ hδbound
    exact hmain γ hγ hrobust
  have hprob := FDist.prob_mono (μ.prod ν) hgood_to_noRobust
  have hfinal : (99 / 100 : ℝ) ≤ (μ.prod ν).prob NoRobust :=
    hgoodprob.trans hprob
  simpa [NoRobust, μ, ν, Ω, Table] using hfinal

set_option maxHeartbeats 5000000 in
/-- `random_csp_no_robust_embedding` with the implicit large-`t` choice of Appendix D made
explicit, so no failure-budget hypothesis remains.  The finite rectangle-selector disjunction used
by the deterministic contradiction is kept. -/
theorem _root_.Games.EdgeGame.random_csp_no_robust_embedding_of_tail_threshold
    {d t k : ℕ} (hd : 0 < d) (ht : 0 < t) (hk : 0 < k)
    {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    [Nonempty (Fin d × Fin t)]
    (β : NNReal) (hβ : β ≤ 1) (η δ Φ : ℝ)
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hdlog : 4 * (1 + Real.log (Fintype.card Alphabet : ℝ)) /
        (η ^ (2 : ℕ) * δ ^ (2 : ℕ)) < (d : ℝ))
    (hbudgetGap : 2 * Real.log 2 <
      η ^ (2 : ℕ) * δ ^ (4 : ℕ) * (d : ℝ) / 8)
    (htgap : Real.log 800 /
        (η ^ (2 : ℕ) * δ ^ (4 : ℕ) * (d : ℝ) / 8 - 2 * Real.log 2) ≤ (t : ℝ))
    (httwo : Real.log 800 / 2 ≤ (t : ℝ))
    (hε : 2 * η < 1 / 23)
    (hgap : (β : ℝ) + η ≤ 1 - 40 * η)
    (hparallel : 200 * (d : ℝ) ^ (2 : ℕ) ≤
      2 * η * (Fintype.card (Fin d × Fin t) : ℝ))
    (family : MRYRepeatedEdgeFamily (fun z :
      (Fin d → Equiv.Perm (Fin t)) ×
        (((Fin d × Fin t) × (Alphabet × Alphabet)) → Bool) =>
      randomCspGame hd ht z) k)
    (hmarginal : ∀ z, letI := family.carrierFintype z; letI := family.carrierNonempty z;
      HasUniformMarginals (family.repeated z))
    (hsize : ∀ z, letI := family.carrierFintype z; letI := family.carrierNonempty z;
      sizeBlowup (family.repeated z) ≤ Φ)
    (hΦlarge : (512 : ℝ) ≤ Φ)
    (hδbound : δ ≤ (16 * Φ * (log2 Φ) ^ 2)⁻¹) :
    ((FDist.uniform (Fin d → Equiv.Perm (Fin t))).prod
        (randomConstraintTable β hβ)).prob
      (fun z =>
        ∀ γ : ℕ → ℝ,
          (∀ m, γ m ≤ (randomCspGame (Alphabet := Alphabet) hd ht z).value) →
          letI := family.carrierFintype z
          letI := family.carrierNonempty z
          ¬ IsRobustEmbedding (family.repeated z) γ (2 * η)) ≥
      (99 / 100 : ℝ) := by
  have htail := random_csp_tail_budget_of_threshold
    (a := η ^ (2 : ℕ) * δ ^ (4 : ℕ) * (d : ℝ) / 8) (t := t)
    hbudgetGap htgap httwo
  apply random_csp_no_robust_embedding
    (d := d) (t := t) (k := k) (Alphabet := Alphabet)
    hd ht hk β hβ η δ Φ hη hηhalf hδ hδ1 hdlog ?_ hε hgap hparallel family
    hmarginal hsize hΦlarge hδbound
  convert htail using 1; ring_nf

set_option maxHeartbeats 5000000 in
/-- The scheme form of `random_csp_no_robust_embedding`.  The scheme's output carrier depends on
the base game, so the theorem installs the carrier instances at each sampled base game instead of
choosing one carrier type globally. -/
theorem _root_.Games.EdgeGame.random_csp_no_robust_embedding_of_scheme_cap
    {d t k : ℕ} (hd : 0 < d) (ht : 0 < t) (hk : 0 < k)
    {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    [Nonempty (Fin d × Fin t)]
    (β : NNReal) (hβ : β ≤ 1) (η δ : ℝ)
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hdlog : 4 * (1 + Real.log (Fintype.card Alphabet : ℝ)) /
        (η ^ (2 : ℕ) * δ ^ (2 : ℕ)) < (d : ℝ))
    (hbudgetGap : 2 * Real.log 2 <
      η ^ (2 : ℕ) * δ ^ (4 : ℕ) * (d : ℝ) / 8)
    (htgap : Real.log 800 /
        (η ^ (2 : ℕ) * δ ^ (4 : ℕ) * (d : ℝ) / 8 - 2 * Real.log 2) ≤ (t : ℝ))
    (httwo : Real.log 800 / 2 ≤ (t : ℝ))
    (hε : 2 * η < 1 / 23)
    (hgap : (β : ℝ) + η ≤ 1 - 40 * η)
    (hparallel : 200 * (d : ℝ) ^ (2 : ℕ) ≤
      2 * η * (Fintype.card (Fin d × Fin t) : ℝ))
    (scheme : MRYRepeatedEdgeScheme
      (X := Fin t) (Y := Fin t) (A := Alphabet) (B := Alphabet)
      (E := Fin d × Fin t) k)
    (hΦlarge : (512 : ℝ) ≤
      scheme.sizeCap (Fintype.card (Fin d × Fin t)))
    (hδbound : δ ≤
      (16 * scheme.sizeCap (Fintype.card (Fin d × Fin t)) *
        (log2 (scheme.sizeCap (Fintype.card (Fin d × Fin t)))) ^ 2)⁻¹) :
    ((FDist.uniform (Fin d → Equiv.Perm (Fin t))).prod
        (randomConstraintTable β hβ)).prob
      (fun z =>
        ∀ γ : ℕ → ℝ,
          (∀ m, γ m ≤ (randomCspGame (Alphabet := Alphabet) hd ht z).value) →
          letI := scheme.carrierFintype (randomCspGame (Alphabet := Alphabet) hd ht z)
          letI := scheme.carrierNonempty (randomCspGame (Alphabet := Alphabet) hd ht z)
          ¬ IsRobustEmbedding
            (scheme.repeated (randomCspGame (Alphabet := Alphabet) hd ht z)) γ (2 * η)) ≥
      (99 / 100 : ℝ) := by
  let family : MRYRepeatedEdgeFamily (fun z :
      (Fin d → Equiv.Perm (Fin t)) ×
        (((Fin d × Fin t) × (Alphabet × Alphabet)) → Bool) =>
      randomCspGame hd ht z) k :=
    { carrier := fun z => scheme.carrier (randomCspGame hd ht z)
      carrierFintype := fun z => scheme.carrierFintype (randomCspGame hd ht z)
      carrierNonempty := fun z => scheme.carrierNonempty (randomCspGame hd ht z)
      repeated := fun z => scheme.repeated (randomCspGame hd ht z) }
  have hmarginal : ∀ z, letI := family.carrierFintype z; letI := family.carrierNonempty z;
      HasUniformMarginals (family.repeated z) := by
    intro z
    dsimp [family]
    exact scheme.uniformMarginals (randomCspGame hd ht z)
  have hsize : ∀ z, letI := family.carrierFintype z; letI := family.carrierNonempty z;
      sizeBlowup (family.repeated z) ≤ scheme.sizeCap (Fintype.card (Fin d × Fin t)) := by
    intro z
    dsimp [family]
    exact scheme.sizeBlowup_le (randomCspGame hd ht z)
  have h := random_csp_no_robust_embedding_of_tail_threshold
    (d := d) (t := t) (k := k) (Alphabet := Alphabet)
    hd ht hk β hβ η δ (scheme.sizeCap (Fintype.card (Fin d × Fin t)))
    hη hηhalf hδ hδ1 hdlog hbudgetGap htgap httwo hε hgap hparallel family
    hmarginal hsize hΦlarge hδbound
  simpa [family] using h

set_option maxHeartbeats 5000000 in
/-- `random_csp_no_robust_embedding` with the paper's maximum-over-games cap, used directly when the
represented sampled universe is finite (`finiteFamilySizeBlowup`).  It keeps a dependent output
carrier and needs no separate per-sample cap hypothesis. -/
theorem _root_.Games.EdgeGame.random_csp_no_robust_embedding_of_finite_family_profile
    {d t k : ℕ} (hd : 0 < d) (ht : 0 < t) (hk : 0 < k)
    {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    [Nonempty (Fin d × Fin t)]
    (β : NNReal) (hβ : β ≤ 1) (η δ : ℝ)
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hdlog : 4 * (1 + Real.log (Fintype.card Alphabet : ℝ)) /
        (η ^ (2 : ℕ) * δ ^ (2 : ℕ)) < (d : ℝ))
    (hbudgetGap : 2 * Real.log 2 <
      η ^ (2 : ℕ) * δ ^ (4 : ℕ) * (d : ℝ) / 8)
    (htgap : Real.log 800 /
        (η ^ (2 : ℕ) * δ ^ (4 : ℕ) * (d : ℝ) / 8 - 2 * Real.log 2) ≤ (t : ℝ))
    (httwo : Real.log 800 / 2 ≤ (t : ℝ))
    (hε : 2 * η < 1 / 23)
    (hgap : (β : ℝ) + η ≤ 1 - 40 * η)
    (hparallel : 200 * (d : ℝ) ^ (2 : ℕ) ≤
      2 * η * (Fintype.card (Fin d × Fin t) : ℝ))
    (family : MRYRepeatedEdgeFamily (fun z :
      (Fin d → Equiv.Perm (Fin t)) ×
        (((Fin d × Fin t) × (Alphabet × Alphabet)) → Bool) =>
      randomCspGame hd ht z) k)
    (hmarginal : ∀ z, letI := family.carrierFintype z; letI := family.carrierNonempty z;
      HasUniformMarginals (family.repeated z))
    (hΦlarge : (512 : ℝ) ≤ finiteFamilySizeBlowup
      (fun z :
        (Fin d → Equiv.Perm (Fin t)) ×
          (((Fin d × Fin t) × (Alphabet × Alphabet)) → Bool) =>
        randomCspGame hd ht z) family)
    (hδbound : δ ≤
      (16 * finiteFamilySizeBlowup
        (fun z :
          (Fin d → Equiv.Perm (Fin t)) ×
            (((Fin d × Fin t) × (Alphabet × Alphabet)) → Bool) =>
          randomCspGame hd ht z) family *
        (log2 (finiteFamilySizeBlowup
          (fun z :
            (Fin d → Equiv.Perm (Fin t)) ×
              (((Fin d × Fin t) × (Alphabet × Alphabet)) → Bool) =>
            randomCspGame hd ht z) family)) ^ 2)⁻¹) :
    ((FDist.uniform (Fin d → Equiv.Perm (Fin t))).prod
        (randomConstraintTable β hβ)).prob
      (fun z =>
        ∀ γ : ℕ → ℝ,
          (∀ m, γ m ≤ (randomCspGame hd ht z).value) →
          letI := family.carrierFintype z
          letI := family.carrierNonempty z
          ¬ IsRobustEmbedding (family.repeated z) γ (2 * η)) ≥
      (99 / 100 : ℝ) := by
  let Φ := finiteFamilySizeBlowup
    (fun z :
      (Fin d → Equiv.Perm (Fin t)) ×
        (((Fin d × Fin t) × (Alphabet × Alphabet)) → Bool) =>
      randomCspGame hd ht z) family
  have hsize : ∀ z, letI := family.carrierFintype z; letI := family.carrierNonempty z;
      sizeBlowup (family.repeated z) ≤ Φ := by
    intro z
    simpa [Φ] using
      (sizeBlowup_le_finiteFamilySizeBlowup
        (fun z :
          (Fin d → Equiv.Perm (Fin t)) ×
            (((Fin d × Fin t) × (Alphabet × Alphabet)) → Bool) =>
          randomCspGame hd ht z) family z)
  exact random_csp_no_robust_embedding_of_tail_threshold
    (d := d) (t := t) (k := k) (Alphabet := Alphabet)
    hd ht hk β hβ η δ Φ hη hηhalf hδ hδ1 hdlog hbudgetGap htgap httwo hε hgap hparallel
    family hmarginal hsize hΦlarge hδbound

set_option maxHeartbeats 5000000 in
/-- `random_csp_no_robust_embedding` with the exact fixed-universe profile
`mryFixedUniverseSizeBlowup` as its blowup cap.  The maximum is over all uniform Boolean
presentations on the same finite endpoint and incidence types as the sampled game, so the random
constraint table is represented directly. -/
theorem _root_.Games.EdgeGame.random_csp_no_robust_embedding_of_fixed_universe_profile
    {d t k : ℕ} (hd : 0 < d) (ht : 0 < t) (hk : 0 < k)
    {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    [Nonempty (Fin d × Fin t)]
    (β : NNReal) (hβ : β ≤ 1) (η δ : ℝ)
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hdlog : 4 * (1 + Real.log (Fintype.card Alphabet : ℝ)) /
        (η ^ (2 : ℕ) * δ ^ (2 : ℕ)) < (d : ℝ))
    (hbudgetGap : 2 * Real.log 2 <
      η ^ (2 : ℕ) * δ ^ (4 : ℕ) * (d : ℝ) / 8)
    (htgap : Real.log 800 /
        (η ^ (2 : ℕ) * δ ^ (4 : ℕ) * (d : ℝ) / 8 - 2 * Real.log 2) ≤ (t : ℝ))
    (httwo : Real.log 800 / 2 ≤ (t : ℝ))
    (hε : 2 * η < 1 / 23)
    (hgap : (β : ℝ) + η ≤ 1 - 40 * η)
    (hparallel : 200 * (d : ℝ) ^ (2 : ℕ) ≤
      2 * η * (Fintype.card (Fin d × Fin t) : ℝ))
    (hX : Nonempty (Fin t)) (hY : Nonempty (Fin t))
    (scheme : MRYRepeatedEdgeScheme
      (X := Fin t) (Y := Fin t) (A := Alphabet) (B := Alphabet)
      (E := Fin d × Fin t) k)
    (hΦlarge : (512 : ℝ) ≤ mryFixedUniverseSizeBlowup hX hY scheme)
    (hδbound : δ ≤
      (16 * mryFixedUniverseSizeBlowup hX hY scheme *
        (log2 (mryFixedUniverseSizeBlowup hX hY scheme)) ^ 2)⁻¹) :
    ((FDist.uniform (Fin d → Equiv.Perm (Fin t))).prod
        (randomConstraintTable β hβ)).prob
      (fun z =>
        ∀ γ : ℕ → ℝ,
          (∀ m, γ m ≤ (randomCspGame (Alphabet := Alphabet) hd ht z).value) →
          letI := scheme.carrierFintype (randomCspGame (Alphabet := Alphabet) hd ht z)
          letI := scheme.carrierNonempty (randomCspGame (Alphabet := Alphabet) hd ht z)
          ¬ IsRobustEmbedding
            (scheme.repeated (randomCspGame (Alphabet := Alphabet) hd ht z)) γ (2 * η)) ≥
      (99 / 100 : ℝ) := by
  let family : MRYRepeatedEdgeFamily (fun z :
      (Fin d → Equiv.Perm (Fin t)) ×
        (((Fin d × Fin t) × (Alphabet × Alphabet)) → Bool) =>
      randomCspGame hd ht z) k :=
    { carrier := fun z => scheme.carrier (randomCspGame hd ht z)
      carrierFintype := fun z => scheme.carrierFintype (randomCspGame hd ht z)
      carrierNonempty := fun z => scheme.carrierNonempty (randomCspGame hd ht z)
      repeated := fun z => scheme.repeated (randomCspGame hd ht z) }
  have hmarginal : ∀ z, letI := family.carrierFintype z; letI := family.carrierNonempty z;
      HasUniformMarginals (family.repeated z) := by
    intro z
    dsimp [family]
    exact scheme.uniformMarginals (randomCspGame hd ht z)
  have hsize : ∀ z, letI := family.carrierFintype z; letI := family.carrierNonempty z;
      sizeBlowup (family.repeated z) ≤ mryFixedUniverseSizeBlowup hX hY scheme := by
    intro z
    dsimp [family]
    let Gz : MRYUniformBaseGame (Fin t) (Fin t) (Fin d × Fin t) Alphabet :=
      (fun e => e.2, fun e => z.1 e.1 e.2, fun e a b => z.2 (e, (a, b)))
    have hG := sizeBlowup_le_mryFixedUniverseSizeBlowup hX hY scheme Gz
    let := scheme.carrierFintype (MRYUniformBaseGame.toEdgeGame Gz)
    let := scheme.carrierNonempty (MRYUniformBaseGame.toEdgeGame Gz)
    change sizeBlowup (scheme.repeated (MRYUniformBaseGame.toEdgeGame Gz)) ≤
      mryFixedUniverseSizeBlowup hX hY scheme
    exact hG
  exact random_csp_no_robust_embedding_of_tail_threshold
    (d := d) (t := t) (k := k) (Alphabet := Alphabet)
    hd ht hk β hβ η δ (mryFixedUniverseSizeBlowup hX hY scheme)
    hη hηhalf hδ hδ1 hdlog hbudgetGap htgap httwo hε hgap hparallel
    family hmarginal hsize hΦlarge hδbound

end

end

end Games.MRY
