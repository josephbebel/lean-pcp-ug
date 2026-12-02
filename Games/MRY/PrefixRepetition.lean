import Games.MRY.FullRepetition

/-!
# A concrete non-product MRY repetition scheme

The Moshkovitz–Ramnarayan–Yuen (MRY) theorem is stated for arbitrary repeated-edge carriers with
uniform coordinate marginals. The full product is treated in `Games.MRY.FullRepetition`.
This file constructs a correlated carrier `E × E^(k - 2)`: the first two coordinates of a repeated
edge are the same base edge, while the remaining `k - 2` coordinates are independent. Its image is
a proper subset of `E^k` once `E` has two elements, but the carrier still has uniform marginals and
is invariant under relabeling, and its size blowup is exactly `|E| ^ (k - 2)`.
-/

namespace Games.MRY

open scoped BigOperators

noncomputable section

section
open Probability Games.EdgeGame

open Classical

/-- A uniform product is the product of the two uniform factors. -/
theorem _root_.Games.EdgeGame.mry_uniform_prod_eq_prod_uniform
    {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    FDist.uniform (α × β) =
      (FDist.uniform α).prod (FDist.uniform β) := by
  apply FDist.ext
  intro z
  rw [FDist.prod_apply]
  simp [FDist.uniform_apply, Fintype.card_prod]
  ring

/-- The source map of the prefix carrier: coordinates `0` and `1` are the shared edge `p.1`, and
coordinate `i ≥ 2` is the tail entry `p.2 (i - 2)`. -/
def _root_.Games.EdgeGame.mryPrefixSource
    {E : Type*} {k : ℕ} (hk : 2 ≤ k)
    (p : E × (Fin (k - 2) → E)) (i : Fin k) : E :=
  if hi : i.val < 2 then p.1 else p.2 ⟨i.val - 2, by omega⟩

theorem _root_.Games.EdgeGame.mryPrefixSource_relabel
    {E E' : Type*} {k : ℕ} (hk : 2 ≤ k) (ee : E' ≃ E)
    (p : E' × (Fin (k - 2) → E')) (i : Fin k) :
    mryPrefixSource hk
        (Equiv.prodCongr ee (Equiv.piCongrRight (fun _ => ee)) p) i =
      ee (mryPrefixSource hk p i) := by
  by_cases hi : i.val < 2
  · simp [mryPrefixSource, hi, Equiv.prodCongr]
  · simp [mryPrefixSource, hi, Equiv.prodCongr]

/-- The correlated prefix repetition of `G`: the straight `k`-fold repetition over the carrier
`E × (Fin (k - 2) → E)` (one shared edge and a tail of `k - 2` edges), with source map
`mryPrefixSource`. -/
def _root_.Games.EdgeGame.mryPrefixRepeatedEdgeGame
    {X Y A B E : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Nonempty E]
    {k : ℕ} (hk : 2 ≤ k)
    (G : EdgeGame X Y A B E) :
    RepeatedEdgeGame G k (E × (Fin (k - 2) → E)) where
  H := G.straightRepeat k (E × (Fin (k - 2) → E)) (mryPrefixSource hk)
  source := mryPrefixSource hk
  left_eq := by
    intro p i
    rfl
  right_eq := by
    intro p i
    rfl
  accept_eq := by
    intro p as bs
    rfl
  uniform := rfl

theorem _root_.Games.EdgeGame.mryPrefixRepeatedEdgeGame_uniformMarginals
    {X Y A B E : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Nonempty E]
    {k : ℕ} (hk : 2 ≤ k)
    (G : EdgeGame X Y A B E) :
    HasUniformMarginals (mryPrefixRepeatedEdgeGame hk G) := by
  intro i
  unfold sourceMarginal
  change (FDist.uniform (E × (Fin (k - 2) → E))).map
      (fun p => mryPrefixSource hk p i) = FDist.uniform E
  rw [mry_uniform_prod_eq_prod_uniform]
  by_cases hi : i.val < 2
  · have hfun :
        (fun p : E × (Fin (k - 2) → E) => mryPrefixSource hk p i) =
          Prod.fst := by
      funext p
      simp [mryPrefixSource, hi]
    rw [hfun, FDist.prod_map_fst]
  · let j : Fin (k - 2) := ⟨i.val - 2, by omega⟩
    have hfun :
        (fun p : E × (Fin (k - 2) → E) => mryPrefixSource hk p i) =
          (fun p => p.2 j) := by
      funext p
      simp [mryPrefixSource, hi, j]
    rw [hfun]
    calc
      FDist.map (fun p : E × (Fin (k - 2) → E) => p.2 j)
          ((FDist.uniform E).prod (FDist.uniform (Fin (k - 2) → E))) =
          FDist.map (fun t : Fin (k - 2) → E => t j)
            (FDist.map Prod.snd
              ((FDist.uniform E).prod (FDist.uniform (Fin (k - 2) → E)))) := by
        rw [FDist.map_map]
      _ = FDist.map (fun t : Fin (k - 2) → E => t j)
            (FDist.uniform (Fin (k - 2) → E)) := by
        rw [FDist.prod_map_snd]
      _ = FDist.uniform E := by
        rw [uniform_function_carrier_eq_iid_uniform]
        exact FDist.iid_map_coord (FDist.uniform E) j

theorem _root_.Games.EdgeGame.mryPrefixRepeatedEdgeGame_sizeBlowup
    {X Y A B E : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Nonempty E]
    {k : ℕ} (hk : 2 ≤ k)
    (G : EdgeGame X Y A B E) :
    sizeBlowup (mryPrefixRepeatedEdgeGame hk G) =
      (Fintype.card E : ℝ) ^ (k - 2) := by
  rw [sizeBlowup_eq_card_ratio]
  simp

theorem _root_.Games.EdgeGame.mryPrefixRepeatedEdgeGame_relabel_commutes
    {X Y A B E X' Y' A' B' E' : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B'] [Fintype E']
    [Nonempty E] [Nonempty E']
    {k : ℕ} (hk : 2 ≤ k)
    (G : EdgeGame X Y A B E)
    (ex : X' ≃ X) (ey : Y' ≃ Y) (ea : A' ≃ A) (eb : B' ≃ B)
    (ee : E' ≃ E) :
    mryPrefixRepeatedEdgeGame hk
        (relabelBasePresentation G ex ey ea eb ee) =
      relabelRepeatedPresentationWithCarrier
        (mryPrefixRepeatedEdgeGame hk G) ex ey ea eb ee
        (Equiv.prodCongr ee (Equiv.piCongrRight (fun _ => ee))) := by
  let ec : (E' × (Fin (k - 2) → E')) ≃ (E × (Fin (k - 2) → E)) :=
    Equiv.prodCongr ee (Equiv.piCongrRight (fun _ => ee))
  have hsource : ∀ (p' : E' × (Fin (k - 2) → E')) (i : Fin k),
      mryPrefixSource hk (ec p') i = ee (mryPrefixSource hk p' i) := by
    intro p' i
    exact mryPrefixSource_relabel hk ee p' i
  change mryPrefixRepeatedEdgeGame hk
      (relabelBasePresentation G ex ey ea eb ee) =
    relabelRepeatedPresentationWithCarrier
      (mryPrefixRepeatedEdgeGame hk G) ex ey ea eb ee ec
  rw [RepeatedEdgeGame.mk.injEq]
  constructor
  · rw [EdgeGame.mk.injEq]
    dsimp [mryPrefixRepeatedEdgeGame, relabelRepeatedPresentationWithCarrier,
      relabelBasePresentation]
    constructor
    · exact (uniform_map_equiv ec.symm).symm
    constructor
    · funext p'
      funext i
      simp [EdgeGame.straightRepeat, hsource]
    constructor
    · funext p'
      funext i
      simp [EdgeGame.straightRepeat, hsource]
    · funext p' as bs
      simp [EdgeGame.straightRepeat, hsource]
  · funext p'
    funext i
    dsimp [mryPrefixRepeatedEdgeGame, relabelRepeatedPresentationWithCarrier,
      relabelBasePresentation, ec]
    have hs := mryPrefixSource_relabel hk ee p' i
    have hs' := congrArg ee.symm hs
    simpa using hs'.symm

/-- The correlated prefix construction as an `MRYRepeatedEdgeScheme`, uniform over all base games,
with size cap `n ↦ n ^ (k - 2)`. -/
noncomputable def _root_.Games.EdgeGame.mryPrefixRepeatedEdgeScheme
    {X Y A B E : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Nonempty E]
    (k : ℕ) (hk : 2 ≤ k) :
    MRYRepeatedEdgeScheme (X := X) (Y := Y) (A := A) (B := B) (E := E) k where
  carrier := fun {X' Y' A' B' E'} _ _ _ _ _ _ _ =>
    E' × (Fin (k - 2) → E')
  carrierFintype := fun _ => inferInstance
  carrierNonempty := fun _ => inferInstance
  repeated := by
    intro X' Y' A' B' E' iX' iY' iA' iB' iE' iNE' G
    exact mryPrefixRepeatedEdgeGame hk G
  uniformMarginals := by
    intro X' Y' A' B' E' iX' iY' iA' iB' iE' iNE' G
    exact mryPrefixRepeatedEdgeGame_uniformMarginals hk G
  relabelCarrierEquiv := by
    intro X' Y' A' B' E' iX' iY' iA' iB' iE' iNE'
      X Y A B E iX iY iA iB iE iNE G ex ey ea eb ee
    exact Equiv.prodCongr ee (Equiv.piCongrRight (fun _ => ee))
  relabelCommutes := by
    intro X' Y' A' B' E' iX' iY' iA' iB' iE' iNE'
      X Y A B E iX iY iA iB iE iNE G ex ey ea eb ee
    simpa using mryPrefixRepeatedEdgeGame_relabel_commutes hk G ex ey ea eb ee
  sizeCap := fun n => (n : ℝ) ^ (k - 2)
  sizeBlowup_le := by
    intro X' Y' A' B' E' iX' iY' iA' iB' iE' iNE' G
    exact le_of_eq (mryPrefixRepeatedEdgeGame_sizeBlowup hk G)

theorem _root_.Games.EdgeGame.mryPrefixRepeatedEdgeScheme_sizeCap
    {X Y A B E : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Nonempty E]
    {k : ℕ} (hk : 2 ≤ k) :
    (mryPrefixRepeatedEdgeScheme (X := X) (Y := Y) (A := A) (B := B) (E := E) k hk).sizeCap
      (Fintype.card E) = (Fintype.card E : ℝ) ^ (k - 2) := by
  rfl

/-- The finite canonical profile of the prefix scheme over the alphabet `Alphabet`. -/
noncomputable def _root_.Games.EdgeGame.mryPrefixFiniteRepeatedEdgeProfile
    (Alphabet : Type*) (k : ℕ) (hk : 2 ≤ k)
    [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet] :
    MRYFiniteRepeatedEdgeProfile Alphabet k :=
  mryFiniteRepeatedEdgeProfileOfScheme
    (mryPrefixRepeatedEdgeScheme
      (X := Fin 1) (Y := Fin 1) (A := Alphabet) (B := Alphabet) (E := Fin 1) k hk)

theorem _root_.Games.EdgeGame.mryPrefixFiniteRepeatedEdgeProfile_sizeBlowup
    (Alphabet : Type*) (k n : ℕ) (hk : 2 ≤ k)
    [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    (G : MRYFiniteCanonicalGame n Alphabet) :
    let P := mryPrefixFiniteRepeatedEdgeProfile Alphabet k hk
    letI := P.carrierFintype n G
    letI := P.carrierNonempty n G
    sizeBlowup (P.repeated n G) =
      ((n + 1 : ℕ) : ℝ) ^ (k - 2) := by
  let P := mryPrefixFiniteRepeatedEdgeProfile Alphabet k hk
  change sizeBlowup (mryPrefixRepeatedEdgeGame hk
    (MRYFiniteCanonicalGame.toEdgeGame G))
      = ((n + 1 : ℕ) : ℝ) ^ (k - 2)
  rw [mryPrefixRepeatedEdgeGame_sizeBlowup]
  simp

theorem _root_.Games.EdgeGame.mryPrefixFiniteProfileSizeBlowup_eq
    (Alphabet : Type*) (k n : ℕ) (hk : 2 ≤ k)
    [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet] :
    mryFiniteProfileSizeBlowup
        (mryPrefixFiniteRepeatedEdgeProfile Alphabet k hk) n =
      ((n + 1 : ℕ) : ℝ) ^ (k - 2) := by
  classical
  let P := mryPrefixFiniteRepeatedEdgeProfile Alphabet k hk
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
    exact le_of_eq (mryPrefixFiniteRepeatedEdgeProfile_sizeBlowup
      Alphabet k n hk G)
  · have himage : ((n + 1 : ℕ) : ℝ) ^ (k - 2) ∈ S := by
      change ((n + 1 : ℕ) : ℝ) ^ (k - 2) ∈
        Finset.univ.image (fun G : MRYFiniteCanonicalGame n Alphabet =>
          letI := P.carrierFintype n G
          letI := P.carrierNonempty n G
          sizeBlowup (P.repeated n G))
      refine Finset.mem_image.mpr ⟨MRYFiniteCanonicalGame.default,
        Finset.mem_univ _, ?_⟩
      exact mryPrefixFiniteRepeatedEdgeProfile_sizeBlowup
        Alphabet k n hk MRYFiniteCanonicalGame.default
    exact Finset.le_max' S _ himage

set_option maxHeartbeats 5000000 in
/-- The MRY main theorem specialized to the correlated prefix carrier. The finite profile
threshold is stated directly in terms of the exact blowup `|E| ^ (k - 2)`. -/
theorem _root_.Games.EdgeGame.mry_no_robust_embedding_of_mry_prefix_repetition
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
    (hΦlarge : (512 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (k - 2))
    (hδbound :
      δ ≤
        (16 * (((n + 1 : ℕ) : ℝ) ^ (k - 2)) *
          (log2 (((n + 1 : ℕ) : ℝ) ^ (k - 2))) ^ 2)⁻¹) :
    ∀ γ : ℕ → ℝ,
      (∀ m, γ m ≤
        (relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame Gc)
          ex ey ea eb ee).value) →
      ¬ IsRobustEmbedding
        (mryPrefixRepeatedEdgeGame hk2
          (relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame Gc)
            ex ey ea eb ee)) γ ε := by
  let scheme := mryPrefixRepeatedEdgeScheme
    (X := Fin 1) (Y := Fin 1) (A := Alphabet) (B := Alphabet) (E := Fin 1) k hk2
  let G' := relabelBasePresentation (MRYFiniteCanonicalGame.toEdgeGame Gc)
    ex ey ea eb ee
  let := scheme.carrierFintype G'
  let := scheme.carrierNonempty G'
  change ∀ γ : ℕ → ℝ,
      (∀ m, γ m ≤ G'.value) →
      ¬ IsRobustEmbedding (scheme.repeated G') γ ε
  have hΦlarge' : (512 : ℝ) ≤
      mryFiniteProfileSizeBlowup
        (mryFiniteRepeatedEdgeProfileOfScheme scheme) n := by
    change (512 : ℝ) ≤
      mryFiniteProfileSizeBlowup
        (mryPrefixFiniteRepeatedEdgeProfile Alphabet k hk2) n
    rw [mryPrefixFiniteProfileSizeBlowup_eq]
    exact hΦlarge
  have hk : 0 < k := lt_of_lt_of_le (by norm_num) hk2
  have hδbound' :
      δ ≤ (16 * mryFiniteProfileSizeBlowup
        (mryFiniteRepeatedEdgeProfileOfScheme scheme) n *
        (log2 (mryFiniteProfileSizeBlowup
          (mryFiniteRepeatedEdgeProfileOfScheme scheme) n)) ^ 2)⁻¹ := by
    change δ ≤
      (16 * mryFiniteProfileSizeBlowup
        (mryPrefixFiniteRepeatedEdgeProfile Alphabet k hk2) n *
        (log2 (mryFiniteProfileSizeBlowup
          (mryPrefixFiniteRepeatedEdgeProfile Alphabet k hk2) n)) ^ 2)⁻¹
    rw [mryPrefixFiniteProfileSizeBlowup_eq]
    exact hδbound
  simpa only [G'] using
    (mry_no_robust_embedding_of_scheme
      (scheme := scheme) (Gc := Gc) ex ey ea eb ee hk hd hregular hparallel hmixing hvalue
      hfortified hε hδ hΦlarge' hδbound')

end

end

end Games.MRY
