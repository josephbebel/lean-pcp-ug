import Games.MRY.NoGo
import Probability.FDist.Iid

/-!
# The ordinary full parallel-repetition scheme

The paper of Moshkovitz–Ramnarayan–Yuen (MRY) first considers the usual `k`-fold verifier: it
samples a uniform vector of base incidences, asks the corresponding question in every coordinate,
and accepts exactly when all base constraints accept. This file defines that construction in the
explicit-edge model, proves that it has uniform coordinate marginals and commutes with relabeling,
and specializes the MRY no-go theorem and its random-CSP instance to it
(`mry_no_robust_embedding_of_full_parallel_repetition`,
`random_csp_no_robust_embedding_of_full_parallel_repetition`).
-/

namespace Games.MRY

open scoped BigOperators

noncomputable section

universe u

section
open Probability Games.EdgeGame

open Classical

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [Nonempty E]

/-- The uniform distribution on `Fin k → E` is the `k`-fold iid product of the uniform
distribution on `E`. -/
theorem _root_.Games.EdgeGame.uniform_function_carrier_eq_iid_uniform (k : ℕ) :
    FDist.uniform (Fin k → E) = FDist.iid (FDist.uniform E) k := by
  apply FDist.ext
  intro r
  rw [FDist.uniform_apply, FDist.iid_apply_pointwise]
  simp

/-- The full `k`-fold parallel repetition of `G`: its incidences are the vectors `Fin k → E` of
base incidences, sampled uniformly, and it accepts when every coordinate accepts. -/
noncomputable def _root_.Games.EdgeGame.fullParallelRepeatedEdgeGame
    (G : EdgeGame X Y A B E) (k : ℕ) :
    RepeatedEdgeGame G k (Fin k → E) where
  H := G.straightRepeat k (Fin k → E) (fun r i => r i)
  source := fun r i => r i
  left_eq := by
    intro r i
    rfl
  right_eq := by
    intro r i
    rfl
  accept_eq := by
    intro r as bs
    rfl
  uniform := rfl

theorem _root_.Games.EdgeGame.fullParallelRepeatedEdgeGame_uniformMarginals
    (G : EdgeGame X Y A B E) (k : ℕ) :
    HasUniformMarginals (fullParallelRepeatedEdgeGame G k) := by
  intro i
  unfold sourceMarginal
  dsimp [fullParallelRepeatedEdgeGame]
  change FDist.map (fun h : Fin k → E => h i) (FDist.uniform (Fin k → E)) =
    FDist.uniform E
  rw [uniform_function_carrier_eq_iid_uniform]
  exact FDist.iid_map_coord (FDist.uniform E) i

/-- The full repetition has size blowup `|E| ^ k / |E|`. -/
theorem _root_.Games.EdgeGame.fullParallelRepeatedEdgeGame_sizeBlowup
    (G : EdgeGame X Y A B E) (k : ℕ) :
    sizeBlowup (fullParallelRepeatedEdgeGame G k) =
      (Fintype.card E : ℝ) ^ k / (Fintype.card E : ℝ) := by
  rw [sizeBlowup_eq_card_ratio]
  simp

/-- Relabeling the base game commutes with full repetition, the carrier `Fin k → E` being
relabeled coordinatewise. -/
theorem _root_.Games.EdgeGame.fullParallelRepeatedEdgeGame_relabel_commutes
    {X Y A B E X' Y' A' B' E' : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B'] [Fintype E']
    [Nonempty E] [Nonempty E']
    (G : EdgeGame X Y A B E) (k : ℕ)
    (ex : X' ≃ X) (ey : Y' ≃ Y) (ea : A' ≃ A) (eb : B' ≃ B)
    (ee : E' ≃ E) :
    fullParallelRepeatedEdgeGame (relabelBasePresentation G ex ey ea eb ee) k =
      relabelRepeatedPresentationWithCarrier
        (fullParallelRepeatedEdgeGame G k) ex ey ea eb ee
        (Equiv.piCongrRight (fun _ => ee)) := by
  let ec : (Fin k → E') ≃ (Fin k → E) := Equiv.piCongrRight (fun _ => ee)
  change fullParallelRepeatedEdgeGame (relabelBasePresentation G ex ey ea eb ee) k =
    relabelRepeatedPresentationWithCarrier
      (fullParallelRepeatedEdgeGame G k) ex ey ea eb ee ec
  rw [RepeatedEdgeGame.mk.injEq]
  constructor
  · rw [EdgeGame.mk.injEq]
    dsimp [fullParallelRepeatedEdgeGame, relabelRepeatedPresentationWithCarrier,
      relabelBasePresentation]
    constructor
    · exact (uniform_map_equiv ec.symm).symm
    constructor
    · funext r'
      funext i
      simp [ec]
    constructor
    · funext r'
      funext i
      simp [ec]
    · funext r' as bs
      simp [ec]
  · funext r'
    funext i
    simp [fullParallelRepeatedEdgeGame, relabelRepeatedPresentationWithCarrier,
      relabelBasePresentation, ec]

/-- Full parallel repetition as an `MRYRepeatedEdgeScheme`, with size cap `n ^ k / n`. -/
noncomputable def _root_.Games.EdgeGame.fullParallelMRYRepeatedEdgeScheme (k : ℕ) :
    MRYRepeatedEdgeScheme (X := X) (Y := Y) (A := A) (B := B) (E := E) k where
  carrier := fun {X' Y' A' B' E'} _ _ _ _ _ _ _ => Fin k → E'
  carrierFintype := fun _ => inferInstance
  carrierNonempty := fun _ => inferInstance
  repeated := by
    intro X' Y' A' B' E' iX' iY' iA' iB' iE' iNE' G
    exact fullParallelRepeatedEdgeGame G k
  uniformMarginals := by
    intro X' Y' A' B' E' iX' iY' iA' iB' iE' iNE' G
    exact fullParallelRepeatedEdgeGame_uniformMarginals G k
  relabelCarrierEquiv := by
    intro X' Y' A' B' E' iX' iY' iA' iB' iE' iNE'
      X Y A B E iX iY iA iB iE iNE G ex ey ea eb ee
    exact Equiv.piCongrRight (fun _ => ee)
  relabelCommutes := by
    intro X' Y' A' B' E' iX' iY' iA' iB' iE' iNE'
      X Y A B E iX iY iA iB iE iNE G ex ey ea eb ee
    simpa using fullParallelRepeatedEdgeGame_relabel_commutes G k ex ey ea eb ee
  sizeCap := fun n => (n : ℝ) ^ k / (n : ℝ)
  sizeBlowup_le := by
    intro X' Y' A' B' E' iX' iY' iA' iB' iE' iNE' G
    rw [fullParallelRepeatedEdgeGame_sizeBlowup]

/-- Full parallel repetition as an `MRYFiniteRepeatedEdgeProfile`, the form with varying endpoint
types used by the finite MRY profile. Its carrier depends only on the number of incidences. -/
noncomputable def _root_.Games.EdgeGame.fullParallelMRYFiniteRepeatedEdgeProfile
    (Alphabet : Type*) (k : ℕ)
    [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet] :
    MRYFiniteRepeatedEdgeProfile Alphabet k :=
  mryFiniteRepeatedEdgeProfileOfScheme
    (fullParallelMRYRepeatedEdgeScheme
      (X := Fin 1) (Y := Fin 1) (A := Alphabet) (B := Alphabet) (E := Fin 1) k)

theorem _root_.Games.EdgeGame.fullParallelMRYFiniteRepeatedEdgeProfile_sizeBlowup
    (Alphabet : Type*) (k n : ℕ)
    [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    (G : MRYFiniteCanonicalGame n Alphabet) :
    let P := fullParallelMRYFiniteRepeatedEdgeProfile Alphabet k
    letI := P.carrierFintype n G
    letI := P.carrierNonempty n G
    sizeBlowup (P.repeated n G) =
      ((n + 1 : ℕ) : ℝ) ^ k / ((n + 1 : ℕ) : ℝ) := by
  let P := fullParallelMRYFiniteRepeatedEdgeProfile Alphabet k
  change sizeBlowup (fullParallelRepeatedEdgeGame
    (MRYFiniteCanonicalGame.toEdgeGame G) k) =
      ((n + 1 : ℕ) : ℝ) ^ k / ((n + 1 : ℕ) : ℝ)
  rw [fullParallelRepeatedEdgeGame_sizeBlowup]
  simp

theorem _root_.Games.EdgeGame.fullParallelMRYFiniteProfileSizeBlowup_eq
    (Alphabet : Type*) (k n : ℕ)
    [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet] :
    mryFiniteProfileSizeBlowup
        (fullParallelMRYFiniteRepeatedEdgeProfile Alphabet k) n =
      ((n + 1 : ℕ) : ℝ) ^ k / ((n + 1 : ℕ) : ℝ) := by
  classical
  let P := fullParallelMRYFiniteRepeatedEdgeProfile Alphabet k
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
    change sizeBlowup (fullParallelRepeatedEdgeGame
      (MRYFiniteCanonicalGame.toEdgeGame G) k) ≤
        ((n + 1 : ℕ) : ℝ) ^ k / ((n + 1 : ℕ) : ℝ)
    rw [fullParallelRepeatedEdgeGame_sizeBlowup]
    simp
  · have himage : ((n + 1 : ℕ) : ℝ) ^ k / ((n + 1 : ℕ) : ℝ) ∈ S := by
      change ((n + 1 : ℕ) : ℝ) ^ k / ((n + 1 : ℕ) : ℝ) ∈
        Finset.univ.image (fun G : MRYFiniteCanonicalGame n Alphabet =>
          letI := P.carrierFintype n G
          letI := P.carrierNonempty n G
          sizeBlowup (P.repeated n G))
      refine Finset.mem_image.mpr ⟨MRYFiniteCanonicalGame.default,
        Finset.mem_univ _, ?_⟩
      change sizeBlowup (fullParallelRepeatedEdgeGame
        (MRYFiniteCanonicalGame.toEdgeGame
          (MRYFiniteCanonicalGame.default : MRYFiniteCanonicalGame n Alphabet)) k) =
        ((n + 1 : ℕ) : ℝ) ^ k / ((n + 1 : ℕ) : ℝ)
      exact fullParallelMRYFiniteRepeatedEdgeProfile_sizeBlowup
        Alphabet k n MRYFiniteCanonicalGame.default
    exact Finset.le_max' S _ himage

/-- For `2 ≤ k` and `512 ≤ n + 1`, the size blowup of the full-repetition profile is at least
`512`. -/
theorem _root_.Games.EdgeGame.fullParallelMRYFiniteProfileSizeBlowup_ge_512
    (Alphabet : Type*) (k n : ℕ)
    [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    (hk : 2 ≤ k) (hn : 512 ≤ n + 1) :
    (512 : ℝ) ≤
      mryFiniteProfileSizeBlowup
        (fullParallelMRYFiniteRepeatedEdgeProfile Alphabet k) n := by
  rw [fullParallelMRYFiniteProfileSizeBlowup_eq]
  let N : ℝ := ((n + 1 : ℕ) : ℝ)
  have hNpos : 0 < N := by
    dsimp [N]
    positivity
  have hNone : 1 ≤ N := by
    dsimp [N]
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
  have hN512 : (512 : ℝ) ≤ N := by
    dsimp [N]
    exact_mod_cast hn
  have hpow : N ^ 2 ≤ N ^ k := pow_le_pow_right₀ hNone hk
  have hquot : N ≤ N ^ k / N := by
    apply (le_div_iff₀ hNpos).2
    simpa [pow_two] using hpow
  change (512 : ℝ) ≤ N ^ k / N
  exact hN512.trans hquot

/-- The relabeling law of `fullParallelRepeatedEdgeGame_relabel_commutes`, in the dependent form
used by the finite MRY profile. -/
theorem _root_.Games.EdgeGame.fullParallelMRYFiniteRepeatedEdgeProfile_relabel_commutes
    (Alphabet : Type*) (k n : ℕ)
    [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    (G : MRYFiniteCanonicalGame n Alphabet)
    {X Y A B E : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Nonempty E]
    (ex : X ≃ Fin (G.1.val + 1)) (ey : Y ≃ Fin (G.2.1.val + 1))
    (ea : A ≃ Alphabet) (eb : B ≃ Alphabet) (ee : E ≃ Fin (n + 1)) :
    let P := fullParallelMRYFiniteRepeatedEdgeProfile Alphabet k
    letI := P.carrierFintype n G
    letI := P.carrierNonempty n G
    fullParallelRepeatedEdgeGame
        (relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame G)
          ex ey ea eb ee) k =
      relabelRepeatedPresentationWithCarrier
        (P.repeated n G) ex ey ea eb ee
        (Equiv.piCongrRight (fun _ => ee)) := by
  let P := fullParallelMRYFiniteRepeatedEdgeProfile Alphabet k
  change fullParallelRepeatedEdgeGame
      (relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame G)
        ex ey ea eb ee) k =
    relabelRepeatedPresentationWithCarrier
      (fullParallelRepeatedEdgeGame (MRYFiniteCanonicalGame.toEdgeGame G) k)
      ex ey ea eb ee (Equiv.piCongrRight (fun _ => ee))
  exact fullParallelRepeatedEdgeGame_relabel_commutes
    (MRYFiniteCanonicalGame.toEdgeGame G) k ex ey ea eb ee

set_option maxHeartbeats 5000000 in
/-- The MRY Main Theorem for ordinary full parallel repetition: a biregular, mixing, fortified
base game of value at most `1 - 20 * ε`, with few parallel edges, admits no robust embedding
into its `k`-fold full repetition when `δ` is small compared to the size blowup. The
uniform-marginal, relabeling and threshold hypotheses of the general theorem are proved here; the
hypotheses on the base game remain explicit. -/
theorem _root_.Games.EdgeGame.mry_no_robust_embedding_of_full_parallel_repetition
    {Alphabet : Type u} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    {n k : ℕ}
    (Gc : MRYFiniteCanonicalGame n Alphabet)
    {X Y E : Type} {A B : Type u}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Nonempty A] [Nonempty B] [Nonempty E]
    (ex : X ≃ Fin (Gc.1.val + 1)) (ey : Y ≃ Fin (Gc.2.1.val + 1))
    (ea : A ≃ Alphabet) (eb : B ≃ Alphabet) (ee : E ≃ Fin (n + 1))
    {δ ε : ℝ} {d : ℕ}
    (hk2 : 2 ≤ k) (hd : 0 < d)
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
    (hn : 512 ≤ n + 1)
    (hδbound :
      δ ≤
        (16 * mryFiniteProfileSizeBlowup
          (fullParallelMRYFiniteRepeatedEdgeProfile Alphabet k) n *
          (log2 (mryFiniteProfileSizeBlowup
            (fullParallelMRYFiniteRepeatedEdgeProfile Alphabet k) n)) ^ 2)⁻¹) :
    ∀ γ : ℕ → ℝ,
      (∀ m, γ m ≤
        (relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame Gc)
          ex ey ea eb ee).value) →
      ¬ IsRobustEmbedding
        (fullParallelRepeatedEdgeGame
          (relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame Gc)
            ex ey ea eb ee) k) γ ε := by
  let scheme := fullParallelMRYRepeatedEdgeScheme
    (X := Fin 1) (Y := Fin 1) (A := Alphabet) (B := Alphabet) (E := Fin 1) k
  let G' := relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame Gc)
    ex ey ea eb ee
  let := scheme.carrierFintype G'
  let := scheme.carrierNonempty G'
  change ∀ γ : ℕ → ℝ,
      (∀ m, γ m ≤ G'.value) →
      ¬ IsRobustEmbedding (scheme.repeated G') γ ε
  have hΦlarge : (512 : ℝ) ≤
      mryFiniteProfileSizeBlowup
        (mryFiniteRepeatedEdgeProfileOfScheme scheme) n := by
    change (512 : ℝ) ≤
      mryFiniteProfileSizeBlowup
        (fullParallelMRYFiniteRepeatedEdgeProfile Alphabet k) n
    exact fullParallelMRYFiniteProfileSizeBlowup_ge_512 Alphabet k n hk2 hn
  have hk : 0 < k := lt_of_lt_of_le (by norm_num) hk2
  have hδbound' :
      δ ≤ (16 * mryFiniteProfileSizeBlowup
        (mryFiniteRepeatedEdgeProfileOfScheme scheme) n *
        (log2 (mryFiniteProfileSizeBlowup
          (mryFiniteRepeatedEdgeProfileOfScheme scheme) n)) ^ 2)⁻¹ := by
    change δ ≤
      (16 * mryFiniteProfileSizeBlowup
        (fullParallelMRYFiniteRepeatedEdgeProfile Alphabet k) n *
        (log2 (mryFiniteProfileSizeBlowup
        (fullParallelMRYFiniteRepeatedEdgeProfile Alphabet k) n)) ^ 2)⁻¹
    exact hδbound
  simpa only [G'] using
    (mry_no_robust_embedding_of_scheme
      (scheme := scheme) (Gc := Gc) ex ey ea eb ee hk hd hregular hparallel hmixing hvalue
      hfortified hε hδ hΦlarge hδbound')

set_option maxHeartbeats 5000000 in
/-- The random-CSP theorem of the appendix for ordinary full parallel repetition: with probability
at least `99 / 100` over a random CSP game, the game admits no robust embedding into its `k`-fold
full repetition. -/
theorem _root_.Games.EdgeGame.random_csp_no_robust_embedding_of_full_parallel_repetition
    {d t k : ℕ} (hd : 0 < d) (ht : 0 < t) (hk2 : 2 ≤ k)
    {Alphabet : Type u} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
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
    (hδbound : δ ≤
      (16 * ((Fintype.card (Fin d × Fin t) : ℝ) ^ k /
        (Fintype.card (Fin d × Fin t) : ℝ)) *
        (log2 (((Fintype.card (Fin d × Fin t) : ℝ) ^ k /
          (Fintype.card (Fin d × Fin t) : ℝ)))) ^ 2)⁻¹) :
    ((FDist.uniform (Fin d → Equiv.Perm (Fin t))).prod
        (randomConstraintTable β hβ)).prob
      (fun z =>
        ∀ γ : ℕ → ℝ,
          (∀ m, γ m ≤ (randomCspGame (Alphabet := Alphabet) hd ht z).value) →
          letI := (fullParallelMRYRepeatedEdgeScheme
            (X := Fin t) (Y := Fin t) (A := Alphabet) (B := Alphabet)
            (E := Fin d × Fin t) k).carrierFintype
              (randomCspGame (Alphabet := Alphabet) hd ht z)
          letI := (fullParallelMRYRepeatedEdgeScheme
            (X := Fin t) (Y := Fin t) (A := Alphabet) (B := Alphabet)
            (E := Fin d × Fin t) k).carrierNonempty
              (randomCspGame (Alphabet := Alphabet) hd ht z)
          ¬ IsRobustEmbedding
            ((fullParallelMRYRepeatedEdgeScheme
              (X := Fin t) (Y := Fin t) (A := Alphabet) (B := Alphabet)
              (E := Fin d × Fin t) k).repeated
                (randomCspGame (Alphabet := Alphabet) hd ht z)) γ (2 * η)) ≥
      (99 / 100 : ℝ) := by
  let scheme := fullParallelMRYRepeatedEdgeScheme
    (X := Fin t) (Y := Fin t) (A := Alphabet) (B := Alphabet)
    (E := Fin d × Fin t) k
  let N : ℝ := (Fintype.card (Fin d × Fin t) : ℝ)
  have hNpos : 0 < N := by
    dsimp [N]
    positivity
  have hηN : 2 * η * N < (1 / 23 : ℝ) * N := by
    exact mul_lt_mul_of_pos_right hε hNpos
  have hpar : 200 * (d : ℝ) ^ (2 : ℕ) ≤ 2 * η * N := by
    simpa [N] using hparallel
  have hpar' : 200 * (d : ℝ) ^ (2 : ℕ) < (1 / 23 : ℝ) * N :=
    hpar.trans_lt hηN
  have hd1 : 1 ≤ d := by omega
  have hd1real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hd2real : (1 : ℝ) ≤ (d : ℝ) ^ (2 : ℕ) := by
    nlinarith [sq_nonneg ((d : ℝ) - 1)]
  have hN512 : (512 : ℝ) ≤ N := by
    nlinarith [hpar', hd2real]
  have hNone : (1 : ℝ) ≤ N := by linarith
  have hpow : N ^ (2 : ℕ) ≤ N ^ k := pow_le_pow_right₀ hNone hk2
  have hquot : N ≤ N ^ k / N := by
    apply (le_div_iff₀ hNpos).2
    simpa [pow_two] using hpow
  have hΦlarge : (512 : ℝ) ≤
      scheme.sizeCap (Fintype.card (Fin d × Fin t)) := by
    simpa [scheme, fullParallelMRYRepeatedEdgeScheme, N] using hN512.trans hquot
  have hδbound' : δ ≤
      (16 * scheme.sizeCap (Fintype.card (Fin d × Fin t)) *
        (log2 (scheme.sizeCap (Fintype.card (Fin d × Fin t)))) ^ 2)⁻¹ := by
    simpa [scheme, fullParallelMRYRepeatedEdgeScheme] using hδbound
  have hk : 0 < k := lt_of_lt_of_le (by norm_num) hk2
  have h := random_csp_no_robust_embedding_of_scheme_cap
    (d := d) (t := t) (k := k) (Alphabet := Alphabet)
    hd ht hk β hβ η δ hη hηhalf hδ hδ1 hdlog hbudgetGap htgap httwo hε hgap hparallel
    scheme hΦlarge hδbound'
  simpa only [scheme, fullParallelMRYRepeatedEdgeScheme] using h

end

end

end Games.MRY
