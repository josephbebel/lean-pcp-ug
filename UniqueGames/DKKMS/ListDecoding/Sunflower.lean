import Grassmann.Graph.ZoomWindow
import Mathlib.Combinatorics.Pigeonhole

/-!
# A sunflower lemma for linear spaces

The Sunflower Lemma for linear spaces (§3.4) of Dinur–Khot–Kindler–Minzer–Safra (DKKMS),
*Towards a proof of the 2-to-1 Games Conjecture?*:

> Let `Y ⊆ Gr(X,r)` be a collection of `N` subspaces, and let `m` be an integer such that
> `(m · 2^r)^r ≤ N`.  Then there exist `m` subspaces `Y₁, …, Y_m ∈ Y` that form a sunflower,
> namely, denoting `Y = ⋂ Yᵢ`, we have `Yᵢ ∩ Yⱼ = Y` for all `1 ≤ i ≠ j ≤ m`.

The paper's proof is an induction on `r`.  At each step one extracts a maximal subfamily whose
members meet pairwise trivially; if it is large we are already done, and otherwise its union is
a small set of points, so some point `x` lies in many members of `Y`.  Passing to `X / ⟨x⟩` drops
the dimension by one and the inductive hypothesis applies.

Because the induction changes the ambient space, the statement quantifies over the ambient
module inside the induction.

This file proves the combinatorial ingredients and assembles them into the induction
(`sunflower_aux`, with the statement `sunflower_linear` at the end).
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open Boolean Grassmann Boolean Grassmann

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V]

/-! ## Sunflowers -/

/-- `T` is a sunflower with core `C`: distinct members meet exactly in `C`. -/
def IsSunflower {r : ℕ} (T : Finset (GrVertex r V)) (C : Submodule F2 V) : Prop :=
  ∀ A ∈ T, ∀ B ∈ T, A ≠ B → (A : Submodule F2 V) ⊓ (B : Submodule F2 V) = C

/-- A family whose members meet pairwise trivially.  Such a family is exactly a sunflower with
core `⊥`. -/
def PairwiseTrivial {r : ℕ} (Z : Finset (GrVertex r V)) : Prop :=
  ∀ A ∈ Z, ∀ B ∈ Z, A ≠ B → (A : Submodule F2 V) ⊓ (B : Submodule F2 V) = ⊥

theorem IsSunflower.of_pairwiseTrivial {r : ℕ} {Z : Finset (GrVertex r V)}
    (hZ : PairwiseTrivial Z) : IsSunflower Z (⊥ : Submodule F2 V) :=
  hZ

theorem PairwiseTrivial.mono {r : ℕ} {Z Z' : Finset (GrVertex r V)} (hZ : PairwiseTrivial Z)
    (hsub : Z' ⊆ Z) : PairwiseTrivial Z' :=
  fun A hA B hB hne => hZ A (hsub hA) B (hsub hB) hne

theorem IsSunflower.mono {r : ℕ} {T T' : Finset (GrVertex r V)} {C : Submodule F2 V}
    (hT : IsSunflower T C) (hsub : T' ⊆ T) : IsSunflower T' C :=
  fun A hA B hB hne => hT A (hsub hA) B (hsub hB) hne

/-! ## Vertices are nontrivial -/

variable [Module.Finite F2 V]

/-- A vertex of positive dimension is a nonzero subspace. -/
theorem grVertex_ne_bot {r : ℕ} (hr : 1 ≤ r) (A : GrVertex r V) :
    (A : Submodule F2 V) ≠ ⊥ := by
  intro h
  have h0 : Module.finrank F2 (A : Submodule F2 V) = 0 := Submodule.finrank_eq_zero.2 h
  rw [A.2] at h0
  omega

/-- Distinct lines meet trivially: the base case of the induction. -/
theorem inf_eq_bot_of_ne_of_finrank_one (A B : GrVertex 1 V) (hne : A ≠ B) :
    (A : Submodule F2 V) ⊓ (B : Submodule F2 V) = ⊥ := by
  classical
  by_contra hbot
  set M : Submodule F2 V := (A : Submodule F2 V) ⊓ (B : Submodule F2 V) with hM
  -- a nonzero intersection inside a line is the whole line
  have hposA : 0 < Module.finrank F2 M := by
    rcases Nat.eq_zero_or_pos (Module.finrank F2 M) with h0 | hpos
    · exact absurd (Submodule.finrank_eq_zero.1 h0) hbot
    · exact hpos
  have hleA : Module.finrank F2 M ≤ 1 := by
    have hmono := Submodule.finrank_mono (hM ▸ (inf_le_left : M ≤ (A : Submodule F2 V)))
    rw [A.2] at hmono
    exact hmono
  have heqA : M = (A : Submodule F2 V) :=
    Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [A.2]; omega)
  have heqB : M = (B : Submodule F2 V) :=
    Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [B.2]; omega)
  exact hne (GrVertex.ext (heqA.symm.trans heqB))

/-- **Base case `r = 1`.**  Any `m` distinct lines form a sunflower with core `⊥`. -/
theorem exists_sunflower_one (m : ℕ) (Y : Finset (GrVertex 1 V)) (hm : m ≤ Y.card) :
    ∃ T ⊆ Y, T.card = m ∧ ∃ C : Submodule F2 V, IsSunflower T C := by
  obtain ⟨T, hTY, hTcard⟩ := Finset.exists_subset_card_eq hm
  exact ⟨T, hTY, hTcard, ⊥, fun A _ B _ hne => inf_eq_bot_of_ne_of_finrank_one A B hne⟩

/-! ## A maximal trivially-intersecting subfamily -/

open Boolean Grassmann
omit [Module.Finite F2 V] in
open Classical in
/-- Among the subfamilies of `Y` whose members meet pairwise trivially there is one of maximum
size. -/
theorem exists_max_pairwiseTrivial {r : ℕ} (Y : Finset (GrVertex r V)) :
    ∃ Z ⊆ Y, PairwiseTrivial Z ∧ ∀ Z' ⊆ Y, PairwiseTrivial Z' → Z'.card ≤ Z.card := by
  classical
  set G : Finset (Finset (GrVertex r V)) :=
    Y.powerset.filter (fun Z => PairwiseTrivial Z) with hG
  have hmem : ∀ Z : Finset (GrVertex r V), Z ∈ G ↔ Z ⊆ Y ∧ PairwiseTrivial Z := by
    intro Z
    rw [hG, Finset.mem_filter, Finset.mem_powerset]
  have hne : G.Nonempty := by
    refine ⟨∅, (hmem ∅).2 ⟨Finset.empty_subset _, ?_⟩⟩
    intro A hA
    exact absurd hA (Finset.notMem_empty A)
  obtain ⟨Z, hZG, hZmax⟩ := Finset.exists_max_image G Finset.card hne
  obtain ⟨hZY, hZtriv⟩ := (hmem Z).1 hZG
  exact ⟨Z, hZY, hZtriv, fun Z' hZ'Y hZ'triv => hZmax Z' ((hmem Z').2 ⟨hZ'Y, hZ'triv⟩)⟩

/-- Maximality means every member of `Y` meets some member of `Z` nontrivially. -/
theorem exists_inf_ne_bot_of_max {r : ℕ} (hr : 1 ≤ r) {Y Z : Finset (GrVertex r V)}
    (hZY : Z ⊆ Y) (hZtriv : PairwiseTrivial Z)
    (hZmax : ∀ Z' ⊆ Y, PairwiseTrivial Z' → Z'.card ≤ Z.card)
    {A : GrVertex r V} (hA : A ∈ Y) :
    ∃ B ∈ Z, ((A : Submodule F2 V) ⊓ (B : Submodule F2 V)) ≠ ⊥ := by
  classical
  by_cases hAZ : A ∈ Z
  · refine ⟨A, hAZ, ?_⟩
    rw [inf_idem]
    exact grVertex_ne_bot hr A
  · -- adding `A` would give a larger trivially-intersecting family, so it must fail
    by_contra hcon
    push Not at hcon
    have hins : PairwiseTrivial (insert A Z) := by
      intro C hC D hD hne
      rcases Finset.mem_insert.1 hC with rfl | hCZ
      · rcases Finset.mem_insert.1 hD with rfl | hDZ
        · exact absurd rfl hne
        · exact hcon D hDZ
      · rcases Finset.mem_insert.1 hD with rfl | hDZ
        · rw [inf_comm]
          exact hcon C hCZ
        · exact hZtriv C hCZ D hDZ hne
    have hsub : insert A Z ⊆ Y := Finset.insert_subset hA hZY
    have hcard := hZmax _ hsub hins
    rw [Finset.card_insert_of_notMem hAZ] at hcard
    omega

/-! ## The union of a trivially-intersecting family is small -/

variable [Fintype V]

open Boolean Grassmann
omit [Module.Finite F2 V] in
open Classical in
/-- The nonzero points covered by a family of `r`-dimensional subspaces. -/
def coveredPoints {r : ℕ} (Z : Finset (GrVertex r V)) : Finset V :=
  Finset.univ.filter fun x => x ≠ 0 ∧ ∃ B ∈ Z, x ∈ (B : Submodule F2 V)

omit [Module.Finite F2 V] in
theorem mem_coveredPoints {r : ℕ} {Z : Finset (GrVertex r V)} {x : V} :
    x ∈ coveredPoints Z ↔ x ≠ 0 ∧ ∃ B ∈ Z, x ∈ (B : Submodule F2 V) := by
  classical
  rw [coveredPoints, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

open Boolean Grassmann
omit [Module.Finite F2 V] in
open Classical in
/-- The number of points of a single `r`-dimensional subspace is `2^r`. -/
theorem card_filter_mem_vertex {r : ℕ} (B : GrVertex r V) :
    (Finset.univ.filter fun x : V => x ∈ (B : Submodule F2 V)).card = 2 ^ r := by
  classical
  have hfin : Fintype ((B : Submodule F2 V) : Type u) := Fintype.ofFinite _
  have hcard : Fintype.card ((B : Submodule F2 V) : Type u) =
      Fintype.card F2 ^ Module.finrank F2 (B : Submodule F2 V) := Module.card_eq_pow_finrank
  rw [← Fintype.card_subtype, hcard, B.2]
  simp

open Grassmann Boolean
omit [Module.Finite F2 V] in
open Classical in
/-- Bound on the number of points covered: at most `|Z| · 2^r`. -/
theorem card_coveredPoints_le {r : ℕ} (Z : Finset (GrVertex r V)) :
    (coveredPoints Z).card ≤ Z.card * 2 ^ r := by
  classical
  have hsub : coveredPoints Z ⊆
      Z.biUnion fun B => Finset.univ.filter fun x : V => x ∈ (B : Submodule F2 V) := by
    intro x hx
    obtain ⟨-, B, hBZ, hxB⟩ := mem_coveredPoints.1 hx
    exact Finset.mem_biUnion.2 ⟨B, hBZ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxB⟩⟩
  calc (coveredPoints Z).card
      ≤ (Z.biUnion fun B =>
          Finset.univ.filter fun x : V => x ∈ (B : Submodule F2 V)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ B ∈ Z, (Finset.univ.filter fun x : V => x ∈ (B : Submodule F2 V)).card :=
        Finset.card_biUnion_le
    _ = Z.card * 2 ^ r := by
        rw [Finset.sum_congr rfl fun B _ => card_filter_mem_vertex B, Finset.sum_const,
          smul_eq_mul]

/-! ## The arithmetic of the induction step

`(m · 2^{r+1})^{r+1}` is comfortably larger than `(m · 2^{r+1}) · (m · 2^r)^r`, which is what
lets the pigeonhole bound feed the inductive hypothesis.
-/

/-- The counting inequality behind the paper's pigeonhole bound
`(N-m+1)/(2^r(m-1)) ≥ (m·2^{r-1})^{r-1}` in the proof of the sunflower lemma. -/
theorem sunflower_arith (m r : ℕ) :
    (m * 2 ^ (r + 1)) * (m * 2 ^ r) ^ r ≤ (m * 2 ^ (r + 1)) ^ (r + 1) := by
  have hmono : (m * 2 ^ r) ^ r ≤ (m * 2 ^ (r + 1)) ^ r :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by norm_num) (by omega))) r
  calc (m * 2 ^ (r + 1)) * (m * 2 ^ r) ^ r
      ≤ (m * 2 ^ (r + 1)) * (m * 2 ^ (r + 1)) ^ r := Nat.mul_le_mul_left _ hmono
    _ = (m * 2 ^ (r + 1)) ^ (r + 1) := (pow_succ' _ _).symm

/-! ## Passing to the quotient by a common point

For `x ≠ 0` the correspondence `grQuotientEquiv` identifies the `(r+1)`-spaces containing `x`
with the `r`-spaces of `X / ⟨x⟩`, and it turns intersections into intersections.  This is the
paper's step "fix `P` with `Ker(P) = span(x)`".
-/

section Quotient

variable {r : ℕ} {x : V}

/-- The correspondence driving the induction step: the `(r+1)`-spaces through `x` are exactly
the `r`-spaces of `X / ⟨x⟩`.  This is `grQuotientEquiv` with the zoom-in `⟨x⟩`. -/
def stepEquiv (hx : x ≠ 0) (r : ℕ) :
    GrVertex r (V ⧸ (F2 ∙ x)) ≃
      {L : GrVertex (r + 1) V // (F2 ∙ x) ≤ (L : Submodule F2 V)} :=
  grQuotientEquiv (F2 ∙ x) (finrank_span_singleton hx) (Nat.succ_le_succ (Nat.zero_le r))

/-- The `(r+1)`-space attached to an `r`-space of the quotient. -/
def liftVertex (hx : x ≠ 0) (K : GrVertex r (V ⧸ (F2 ∙ x))) : GrVertex (r + 1) V :=
  ((stepEquiv hx r K : {L : GrVertex (r + 1) V // (F2 ∙ x) ≤ (L : Submodule F2 V)}) :
    GrVertex (r + 1) V)

omit [Fintype V] in
theorem coe_liftVertex (hx : x ≠ 0) (K : GrVertex r (V ⧸ (F2 ∙ x))) :
    ((liftVertex hx K : GrVertex (r + 1) V) : Submodule F2 V) =
      Submodule.comap (F2 ∙ x).mkQ (K : Submodule F2 (V ⧸ (F2 ∙ x))) :=
  rfl

omit [Fintype V] in
theorem liftVertex_injective (hx : x ≠ 0) :
    Function.Injective (liftVertex (r := r) hx) := fun _ _ h =>
  (stepEquiv hx r).injective (Subtype.ext h)

omit [Fintype V] in
theorem mem_liftVertex (hx : x ≠ 0) (K : GrVertex r (V ⧸ (F2 ∙ x))) :
    x ∈ ((liftVertex hx K : GrVertex (r + 1) V) : Submodule F2 V) :=
  (stepEquiv hx r K).2 (Submodule.mem_span_singleton_self x)

omit [Fintype V] in
/-- Every `(r+1)`-space containing `x` is a lift. -/
theorem exists_liftVertex (hx : x ≠ 0) {A : GrVertex (r + 1) V}
    (hA : x ∈ (A : Submodule F2 V)) : ∃ K, liftVertex hx K = A := by
  refine ⟨(stepEquiv hx r).symm ⟨A, (Submodule.span_singleton_le_iff_mem x _).2 hA⟩, ?_⟩
  show (((stepEquiv hx r) ((stepEquiv hx r).symm
    ⟨A, (Submodule.span_singleton_le_iff_mem x _).2 hA⟩) :
      {L : GrVertex (r + 1) V // (F2 ∙ x) ≤ (L : Submodule F2 V)}) : GrVertex (r + 1) V) = A
  rw [Equiv.apply_symm_apply]

omit [Fintype V] in
/-- Lifting turns intersections in the quotient into intersections upstairs. -/
theorem inf_liftVertex (hx : x ≠ 0) (K K' : GrVertex r (V ⧸ (F2 ∙ x))) :
    ((liftVertex hx K : GrVertex (r + 1) V) : Submodule F2 V) ⊓
        ((liftVertex hx K' : GrVertex (r + 1) V) : Submodule F2 V) =
      Submodule.comap (F2 ∙ x).mkQ
        (((K : Submodule F2 (V ⧸ (F2 ∙ x))) ⊓ (K' : Submodule F2 (V ⧸ (F2 ∙ x))) :
          Submodule F2 (V ⧸ (F2 ∙ x)))) := by
  rw [coe_liftVertex, coe_liftVertex, Submodule.comap_inf]

omit [Fintype V] in
/-- A sunflower in the quotient lifts to a sunflower upstairs. -/
theorem isSunflower_image_liftVertex (hx : x ≠ 0)
    {T : Finset (GrVertex r (V ⧸ (F2 ∙ x)))} {C : Submodule F2 (V ⧸ (F2 ∙ x))}
    (hT : IsSunflower T C) :
    IsSunflower (T.image (liftVertex hx)) (Submodule.comap (F2 ∙ x).mkQ C) := by
  classical
  intro A hA B hB hne
  obtain ⟨K, hK, rfl⟩ := Finset.mem_image.1 hA
  obtain ⟨K', hK', rfl⟩ := Finset.mem_image.1 hB
  have hKK' : K ≠ K' := fun h => hne (by rw [h])
  rw [inf_liftVertex, hT K hK K' hK' hKK']

end Quotient

/-! ## The sunflower lemma -/

open Grassmann Boolean
open Classical in
/-- The induction behind the sunflower lemma, with the ambient module quantified inside so that
the step may pass to `X / ⟨x⟩`. -/
theorem sunflower_aux : ∀ (r : ℕ), 1 ≤ r →
    ∀ (V : Type u) [AddCommGroup V] [Module F2 V] [Fintype V] [Module.Finite F2 V]
      (m : ℕ) (Y : Finset (GrVertex r V)), (m * 2 ^ r) ^ r ≤ Y.card →
      ∃ T ⊆ Y, T.card = m ∧ ∃ C : Submodule F2 V, IsSunflower T C := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    intro V _ _ _ _ m Y hN
    have h2 : m * 2 ≤ Y.card := by simpa using hN
    exact exists_sunflower_one m Y (by omega)
  | succ r hr ih =>
    intro V _ _ _ _ m Y hN
    classical
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨∅, Finset.empty_subset _, Finset.card_empty, ⊥,
        fun A hA => absurd hA (Finset.notMem_empty A)⟩
    obtain ⟨Z, hZY, hZtriv, hZmax⟩ := exists_max_pairwiseTrivial Y
    by_cases hZcard : m ≤ Z.card
    · -- the trivially-intersecting family is already large enough
      obtain ⟨T, hTZ, hTcard⟩ := Finset.exists_subset_card_eq hZcard
      exact ⟨T, hTZ.trans hZY, hTcard, ⊥, (IsSunflower.of_pairwiseTrivial hZtriv).mono hTZ⟩
    · -- otherwise its union is small, so some point lies in many members of `Y`
      push Not at hZcard
      have hScard : (coveredPoints Z).card ≤ m * 2 ^ (r + 1) :=
        (card_coveredPoints_le Z).trans (Nat.mul_le_mul_right _ (by omega))
      -- every member of `Y` meets the covered points
      have hwit : ∀ A ∈ Y, ∃ y ∈ coveredPoints Z, y ∈ (A : Submodule F2 V) := by
        intro A hA
        obtain ⟨B, hBZ, hne⟩ :=
          exists_inf_ne_bot_of_max (by omega) hZY hZtriv hZmax hA
        obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 hne
        rw [Submodule.mem_inf] at hy
        exact ⟨y, mem_coveredPoints.2 ⟨hy0, B, hBZ, hy.2⟩, hy.1⟩
      set w : GrVertex (r + 1) V → V := fun A =>
        if h : ∃ y ∈ coveredPoints Z, y ∈ (A : Submodule F2 V) then h.choose else 0 with hw
      have hwS : ∀ A ∈ Y, w A ∈ coveredPoints Z := by
        intro A hA
        have h := hwit A hA
        rw [hw]
        simp only [dite_eq_left h]
        exact h.choose_spec.1
      have hwA : ∀ A ∈ Y, w A ∈ (A : Submodule F2 V) := by
        intro A hA
        have h := hwit A hA
        rw [hw]
        simp only [dite_eq_left h]
        exact h.choose_spec.2
      have hYne : Y.Nonempty := by
        rw [← Finset.card_pos]
        have hpos : 0 < (m * 2 ^ (r + 1)) ^ (r + 1) := by positivity
        omega
      have hSne : (coveredPoints Z).Nonempty := ⟨w hYne.choose, hwS _ hYne.choose_spec⟩
      have hpig : (coveredPoints Z).card * (m * 2 ^ r) ^ r ≤ Y.card :=
        calc (coveredPoints Z).card * (m * 2 ^ r) ^ r
            ≤ (m * 2 ^ (r + 1)) * (m * 2 ^ r) ^ r := Nat.mul_le_mul_right _ hScard
          _ ≤ (m * 2 ^ (r + 1)) ^ (r + 1) := sunflower_arith m r
          _ ≤ Y.card := hN
      obtain ⟨x, hxS, hxcard⟩ :=
        Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to hwS hSne hpig
      have hx0 : x ≠ 0 := (mem_coveredPoints.1 hxS).1
      -- pass to the quotient by the line through `x`
      have : Fintype (V ⧸ (F2 ∙ x)) := Fintype.ofFinite _
      set Yq : Finset (GrVertex r (V ⧸ (F2 ∙ x))) :=
        Finset.univ.filter fun K => liftVertex hx0 K ∈ Y with hYqdef
      have hFsub : Y.filter (fun A => w A = x) ⊆ Yq.image (liftVertex hx0) := by
        intro A hA
        rw [Finset.mem_filter] at hA
        have hxA : x ∈ (A : Submodule F2 V) := hA.2 ▸ hwA A hA.1
        obtain ⟨K, hK⟩ := exists_liftVertex hx0 hxA
        refine Finset.mem_image.2 ⟨K, ?_, hK⟩
        rw [hYqdef, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hK ▸ hA.1⟩
      have hYqcard : (m * 2 ^ r) ^ r ≤ Yq.card :=
        calc (m * 2 ^ r) ^ r ≤ (Y.filter fun A => w A = x).card := hxcard
          _ ≤ (Yq.image (liftVertex hx0)).card := Finset.card_le_card hFsub
          _ ≤ Yq.card := Finset.card_image_le
      obtain ⟨T', hT'Yq, hT'card, C', hT'sun⟩ := ih (V ⧸ (F2 ∙ x)) m Yq hYqcard
      refine ⟨T'.image (liftVertex hx0), ?_, ?_, Submodule.comap (F2 ∙ x).mkQ C',
        isSunflower_image_liftVertex hx0 hT'sun⟩
      · intro A hA
        obtain ⟨K, hK, rfl⟩ := Finset.mem_image.1 hA
        have := hT'Yq hK
        rw [hYqdef, Finset.mem_filter] at this
        exact this.2
      · rw [Finset.card_image_of_injective _ (liftVertex_injective hx0), hT'card]

/-- **The Sunflower Lemma for linear spaces (DKKMS §3.4).**  A family of `N` `r`-dimensional
subspaces, `r ≥ 1`, with `(m · 2^r)^r ≤ N` contains `m` subspaces forming a sunflower: all
pairwise intersections of distinct members equal one common core. -/
theorem sunflower_linear {r : ℕ} (hr : 1 ≤ r) (m : ℕ)
    (Y : Finset (GrVertex r V)) (hN : (m * 2 ^ r) ^ r ≤ Y.card) :
    ∃ T ⊆ Y, T.card = m ∧ ∃ C : Submodule F2 V, IsSunflower T C :=
  sunflower_aux r hr V m Y hN

end UniqueGames.DKKMS
