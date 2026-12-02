import PCP.MRLowDegree.Section7.Carrier.Product

/-!
# Density transfer for Lemma 7.3: from hyperplane indices to direction–offset pairs

In Lemma 7.3 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*,
the two rich parallel families are selected from a clique that is dense in the product
`Direction × Slice` of directions and affine offsets
(`exists_selectedRichTransverseFamilies_of_finset_card_gt`). The large-clique hypothesis
`hlarge`, however, is a density over the index type `PlowDimRepresentedHyperplaneIndex` of
represented hyperplanes, each carrying a spanning frame and a base point. The map
`ofIndex` to `PlowDimFixedCoreSection8CarrierVertex` (the affine hyperplane, as a point set, that
an index represents; its *carrier*) is many-to-one: it forgets the frame and the base point.

This file compares the two densities. The counting facts are:

* `card_carrierVertex_eq_direction_mul_cardF`: `|CarrierVertex| = |Direction| · |F|`, since
  each direction has exactly `|F|` cosets of its codimension-one submodule
  (`carrierDirectionFiber_card_eq_cardF`);
* `card_index_eq_direction_mul_frameBaseFiber`: `|Index| = |Direction| · M`, with
  `M := |FrameBaseFiber std|` the frame/base multiplicity, the same for every direction
  (`frameBaseFiber_card_const`);
* `cardF_mul_ofIndex_fiber_card`: every carrier vertex has exactly `M / |F|` indices above it
  (Proposition 4.2 uniformity), via the bijection `ofIndexCarrierFiberEquiv`;
* `RepresentedHyperplaneDirection.card_le_card_direction`: `|K| ≤ |Direction|`, via an
  injection by tilted frames.

`selection_density_of_index_density` combines them into the density hypothesis of the
selection step; it is used by `Lemma73Carrier.exists_selectedRichFamilies_of_largeClique`.
-/

namespace PCP.MRLowDegree
section

open PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.ReedMuller

noncomputable section

/-- If every fiber of `f` on the finset `s` has at most `m` elements, then
`|s| ≤ m · |s.image f|`. This is the counting step behind the density transfer along
the many-to-one map `ofIndex : Index → CarrierVertex`. -/
theorem card_le_mul_card_image_of_fiber_le
    {ι M : Type*} [DecidableEq M] (f : ι → M) (s : Finset ι) (m : ℕ)
    (hfiber : ∀ b ∈ s.image f, ({a ∈ s | f a = b}).card ≤ m) :
    s.card ≤ m * (s.image f).card := by
  classical
  rw [Finset.card_eq_sum_card_image f s]
  calc
    ∑ b ∈ s.image f, ({a ∈ s | f a = b}).card
        ≤ ∑ _b ∈ s.image f, m := Finset.sum_le_sum hfiber
    _ = m * (s.image f).card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {k : ℕ}

/-- The uniform frame/base fiber multiplicity `M = |FrameBaseFiber std|`. -/
abbrev plowDimFrameBaseFiberMultiplicity (K F : Type*) [Field K] [Field F] [Algebra K F]
    [Fintype K] [Fintype F] (k : ℕ) : ℕ :=
  Fintype.card (RepresentedHyperplaneDirectionFrameBaseFiber (K := K) (F := F) (k := k)
    (RepresentedHyperplaneDirection.standard (K := K) (F := F) (k := k)))

/-! ## Direction count: `card K ≤ card Direction` (the `1/|H| ← 1/|K|` weakening)

The represented directions are codimension-one `F`-submodules of `F^(k+1)` spanned by
represented `K`-frames.  For `k = n + 1 ≥ 1` we exhibit an injection `K ↪ Direction` by
*tilting the last standard frame axis* by a `K`-scalar `c`: the frame
`e₀, …, e_{n-1}, e_n + c·e_{n+1}` spans a codim-1 submodule `W_c`, and `c ↦ W_c` is
injective (distinct tilts force `e_{n+1} ∈ W_c`, blowing finrank up to `n + 2`).  Hence
`card K ≤ card Direction`, which gives the threshold weakening `1/|Direction| ≤ 1/|K|`. -/

namespace RepresentedHyperplaneDirection

/-- The tilted `K`-frame of the direction-count injection: the `i`-th vector is the standard
axis `e_i`, except that the last one is `e_n + c · e_{n+1}`. -/
def tiltFrameDir {n : ℕ} (c : K) : Fin (n + 1) → Fin (n + 1 + 1) → K :=
  fun i => Pi.single (Fin.castSucc i) (1 : K) +
    (if i = Fin.last n then c • Pi.single (Fin.last (n + 1)) (1 : K) else 0)

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The embedded tilted frame vector `i` has coordinate `1` at `castSucc i₀` if `i = i₀`,
and `0` otherwise. -/
theorem tiltFrameDir_embed_castSucc {n : ℕ} (c : K) (i i₀ : Fin (n + 1)) :
    embeddedSubfieldVector (K := K) (F := F) (tiltFrameDir (n := n) c i) (Fin.castSucc i₀) =
      (if i = i₀ then (1 : F) else 0) := by
  classical
  have hne : (Fin.castSucc i₀ : Fin (n + 1 + 1)) ≠ Fin.last (n + 1) :=
    (Fin.castSucc_lt_last i₀).ne
  simp only [tiltFrameDir, embeddedSubfieldVector, Pi.add_apply]
  by_cases hi : i = Fin.last n
  · subst hi
    by_cases hi₀ : (Fin.last n : Fin (n + 1)) = i₀
    · subst hi₀
      simp [Pi.single_eq_same]
    · have : (Fin.castSucc (Fin.last n) : Fin (n + 1 + 1)) ≠ Fin.castSucc i₀ :=
        fun h => hi₀ (Fin.castSucc_injective _ h)
      simp [hi₀]
  · by_cases hi₀ : i = i₀
    · subst hi₀; simp [hi, Pi.single_eq_same]
    · have : (Fin.castSucc i : Fin (n + 1 + 1)) ≠ Fin.castSucc i₀ :=
        fun h => hi₀ (Fin.castSucc_injective _ h)
      simp [hi, hi₀]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The embedded tilted `K`-frame is `F`-linearly independent. -/
theorem tiltFrameDir_linearIndependent {n : ℕ} (c : K) :
    LinearIndependent F (fun i : Fin (n + 1) =>
      embeddedSubfieldVector (K := K) (F := F) (tiltFrameDir (n := n) c i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a hsum i₀
  have hcoord := congrFun hsum (Fin.castSucc i₀)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
  rw [Finset.sum_eq_single i₀] at hcoord
  · simpa [tiltFrameDir_embed_castSucc] using hcoord
  · intro i _ hne
    rw [tiltFrameDir_embed_castSucc]
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ i₀) h

/-- The tilted represented frame. -/
def tiltFrame {n : ℕ} (c : K) : PlowDimRepresentedHyperplaneFrame K F (n + 1) :=
  ⟨tiltFrameDir (n := n) c, tiltFrameDir_linearIndependent (K := K) (F := F) (n := n) c⟩

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The tilted frame's `(last n)`-axis embeds to `e_n + (algebraMap c)·e_{n+1}`. -/
theorem tiltFrame_last_embed {n : ℕ} (c : K) :
    embeddedSubfieldVector (K := K) (F := F) (tiltFrameDir (n := n) c (Fin.last n)) =
      Pi.single (Fin.castSucc (Fin.last n)) (1 : F) +
        algebraMap K F c • Pi.single (Fin.last (n + 1)) (1 : F) := by
  classical
  simp only [tiltFrameDir, ite_true, embeddedSubfieldVector_add,
    embeddedSubfieldVector_single_one, embeddedSubfieldVector_smul,
    embeddedSubfieldVector_single_one]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The tilted direction `c ↦ W_c` is injective: if `W_c = W_{c'}` with `c ≠ c'`, then
`W_{c'}` contains every standard axis, contradicting codimension one. -/
theorem tiltFrame_directionSubmodule_injective {n : ℕ} :
    Function.Injective (fun c : K =>
      (tiltFrame (K := K) (F := F) (n := n) c).directionSubmodule (K := K) (F := F)) := by
  classical
  intro c c' hWW
  simp only at hWW
  by_contra hcc
  -- `W := W_{c'}`; we show it is everything, contradicting codimension one.
  set W : Submodule F (ManifoldAmbient F (n + 1 + 1)) :=
    (tiltFrame (K := K) (F := F) (n := n) c').directionSubmodule (K := K) (F := F) with hW
  -- Membership of the two `last`-axis generators.
  have hmemc' : (Pi.single (Fin.castSucc (Fin.last n)) (1 : F) +
      algebraMap K F c' • Pi.single (Fin.last (n + 1)) (1 : F)) ∈ W := by
    rw [hW, PlowDimRepresentedHyperplaneFrame.directionSubmodule, ← tiltFrame_last_embed]
    exact Submodule.subset_span ⟨Fin.last n, rfl⟩
  have hmemc : (Pi.single (Fin.castSucc (Fin.last n)) (1 : F) +
      algebraMap K F c • Pi.single (Fin.last (n + 1)) (1 : F)) ∈ W := by
    have hmem_c : (Pi.single (Fin.castSucc (Fin.last n)) (1 : F) +
        algebraMap K F c • Pi.single (Fin.last (n + 1)) (1 : F)) ∈
          (tiltFrame (K := K) (F := F) (n := n) c).directionSubmodule (K := K) (F := F) := by
      rw [PlowDimRepresentedHyperplaneFrame.directionSubmodule, ← tiltFrame_last_embed]
      exact Submodule.subset_span ⟨Fin.last n, rfl⟩
    rw [hWW] at hmem_c; rw [hW]; exact hmem_c
  -- Difference: `(algebraMap (c - c')) • e_{n+1} ∈ W`, and the scalar is a unit.
  have hsub : algebraMap K F (c - c') • Pi.single (Fin.last (n + 1)) (1 : F) ∈ W := by
    have hd := W.sub_mem hmemc hmemc'
    have heq : (Pi.single (Fin.castSucc (Fin.last n)) (1 : F) +
          algebraMap K F c • Pi.single (Fin.last (n + 1)) (1 : F)) -
        (Pi.single (Fin.castSucc (Fin.last n)) (1 : F) +
          algebraMap K F c' • Pi.single (Fin.last (n + 1)) (1 : F)) =
        algebraMap K F (c - c') • Pi.single (Fin.last (n + 1)) (1 : F) := by
      rw [map_sub, sub_smul]; abel
    rwa [heq] at hd
  have hscalar_ne : algebraMap K F (c - c') ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (RingHom.injective _), sub_eq_zero]; exact hcc
  have hlast : Pi.single (Fin.last (n + 1)) (1 : F) ∈ W := by
    have := W.smul_mem (algebraMap K F (c - c'))⁻¹ hsub
    rwa [smul_smul, inv_mul_cancel₀ hscalar_ne, one_smul] at this
  -- Hence `e_n = e_{castSucc (last n)} ∈ W` too.
  have hcastlast : Pi.single (Fin.castSucc (Fin.last n)) (1 : F) ∈ W := by
    have := W.sub_mem hmemc' (W.smul_mem (algebraMap K F c') hlast)
    simpa [smul_smul] using this
  -- Every other standard axis `e_{castSucc i}` (`i ≠ last n`) is a tilted generator.
  have hcastSucc : ∀ i : Fin (n + 1), Pi.single (Fin.castSucc i) (1 : F) ∈ W := by
    intro i
    by_cases hi : i = Fin.last n
    · subst hi; exact hcastlast
    · have hgen : embeddedSubfieldVector (K := K) (F := F)
          (tiltFrameDir (n := n) c' i) = Pi.single (Fin.castSucc i) (1 : F) := by
        simp only [tiltFrameDir, ite_eq_right hi, add_zero, embeddedSubfieldVector_single_one]
      rw [← hgen, hW, PlowDimRepresentedHyperplaneFrame.directionSubmodule]
      exact Submodule.subset_span ⟨i, rfl⟩
  -- `W` contains the whole standard basis `e_0,…,e_{n+1}`, so `W = ⊤`.
  have htop : W = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ j : Fin (n + 1 + 1), x j • Pi.single j (1 : F) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    refine Submodule.sum_mem _ ?_
    intro j _
    refine W.smul_mem _ ?_
    rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
    · exact hcastSucc i
    · exact hlast
  -- Contradiction with codimension one (`finrank (ambient ⧸ W) = 1 ≠ 0`).
  have hcodim := (tiltFrame (K := K) (F := F) (n := n) c').directionSubmodule_codim_one
    (K := K) (F := F)
  rw [← hW, htop] at hcodim
  -- `finrank (M ⧸ ⊤) = 0`, contradicting `= 1`.
  have hsum := Submodule.finrank_quotient_add_finrank
    (⊤ : Submodule F (ManifoldAmbient F (n + 1 + 1)))
  rw [finrank_top] at hsum
  omega

omit [DecidableEq F] [Fintype Fˣ] in
/-- Direction count.  `card K ≤ card Direction` for `k = n + 1`:
the tilted-frame map `c ↦ W_c` injects `K` into represented directions. -/
theorem card_le_card_direction {n : ℕ} :
    Fintype.card K ≤ Fintype.card (RepresentedHyperplaneDirection K F (n + 1)) := by
  classical
  apply Fintype.card_le_of_injective (fun c : K =>
    ofFrame (K := K) (F := F) (tiltFrame (K := K) (F := F) (n := n) c))
  intro c c' h
  apply tiltFrame_directionSubmodule_injective (K := K) (F := F) (n := n)
  exact (ofFrame_eq_iff _ _).1 h

end RepresentedHyperplaneDirection

omit [DecidableEq F] [Fintype Fˣ] in
/-- **Carrier-vertex count.**  `|CarrierVertex| = |Direction| · |F|`: each
direction fiber is the `|F|` cosets of its codimension-one submodule. -/
theorem card_carrierVertex_eq_direction_mul_cardF :
    Fintype.card (PlowDimFixedCoreSection8CarrierVertex K F k) =
      Fintype.card (RepresentedHyperplaneDirection K F k) * Fintype.card F := by
  classical
  calc
    Fintype.card (PlowDimFixedCoreSection8CarrierVertex K F k)
        = Fintype.card
            (Σ d : RepresentedHyperplaneDirection K F k,
              PlowDimFixedCoreSection8CarrierDirectionFiber (K := K) (F := F) (k := k) d) :=
          Fintype.card_congr
            (plowDimFixedCoreSection8CarrierVertexEquivDirectionFiber (K := K) (F := F) (k := k))
    _ = ∑ d : RepresentedHyperplaneDirection K F k,
          Fintype.card
            (PlowDimFixedCoreSection8CarrierDirectionFiber (K := K) (F := F) (k := k) d) := by
          rw [Fintype.card_sigma]
    _ = ∑ _d : RepresentedHyperplaneDirection K F k, Fintype.card F := by
          apply Finset.sum_congr rfl
          intro d _hd
          exact PlowDimFixedCoreSection8CarrierDirectionFiber.carrierDirectionFiber_card_eq_cardF
            (K := K) (F := F) (k := k) d
    _ = Fintype.card (RepresentedHyperplaneDirection K F k) * Fintype.card F := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

omit [DecidableEq F] [Fintype Fˣ] in
/-- **Represented-index count.**  `|Index| = |Direction| · M`, where
`M = |FrameBaseFiber std|` is the uniform frame/base multiplicity. -/
theorem card_index_eq_direction_mul_frameBaseFiber :
    Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) =
      Fintype.card (RepresentedHyperplaneDirection K F k) *
        plowDimFrameBaseFiberMultiplicity K F k := by
  classical
  calc
    Fintype.card (PlowDimRepresentedHyperplaneIndex K F k)
        = Fintype.card
            (Σ d : RepresentedHyperplaneDirection K F k,
              RepresentedHyperplaneDirectionFrameBaseFiber (K := K) (F := F) (k := k) d) :=
          Fintype.card_congr
            (plowDimRepresentedHyperplaneIndexEquivDirectionFrameBaseFiber
              (K := K) (F := F) (k := k))
    _ = ∑ d : RepresentedHyperplaneDirection K F k,
          Fintype.card
            (RepresentedHyperplaneDirectionFrameBaseFiber (K := K) (F := F) (k := k) d) := by
          rw [Fintype.card_sigma]
    _ = ∑ _d : RepresentedHyperplaneDirection K F k,
          plowDimFrameBaseFiberMultiplicity K F k := by
          apply Finset.sum_congr rfl
          intro d _hd
          exact frameBaseFiber_card_const (K := K) (F := F) (k := k) d _
    _ = Fintype.card (RepresentedHyperplaneDirection K F k) *
          plowDimFrameBaseFiberMultiplicity K F k := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

omit [DecidableEq F] [Fintype Fˣ] in
/-- `|F| · |Index| = M · |CarrierVertex|`, from the two product identities. This fixes the
average number `M / |F|` of indices above a carrier vertex; the statement for each
individual carrier vertex is `cardF_mul_ofIndex_fiber_card` below. -/
theorem cardF_mul_card_index_eq_frameBaseFiber_mul_card_carrierVertex :
    Fintype.card F * Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) =
      plowDimFrameBaseFiberMultiplicity K F k *
        Fintype.card (PlowDimFixedCoreSection8CarrierVertex K F k) := by
  rw [card_index_eq_direction_mul_frameBaseFiber (K := K) (F := F) (k := k),
    card_carrierVertex_eq_direction_mul_cardF (K := K) (F := F) (k := k)]
  ring

/-! ## The carrier-fiber bijection (Proposition 4.2 uniformity)

The set `{i // carrier i = V.1}` of represented indices above a carrier vertex `V`
decomposes as `FrameFiber (direction V) × ↥(direction V).dir`: an index `i` above
`V` has frame `(indexEquivFrameBase i).1` spanning `(direction V).dir` (so it lies
in the frame fiber) and base `(indexEquivFrameBase i).2 ∈ V.1` (so the base lies in
the carrier coset, i.e. differs from a fixed point by an element of `(direction V).dir`).

This is the analogue of `carrierFiberEquiv` (the §4 count of `GL`-orbits) for represented
indices above a given carrier vertex `V`. -/

omit [DecidableEq F] [Fintype Fˣ] in
/-- The carrier of an index is the coset of its frame's `F`-span by its base. -/
theorem carrier_plowDimFixedCoreSection8Hyperplane_eq_base_add_directionSubmodule
    (i : PlowDimRepresentedHyperplaneIndex K F k) :
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier =
      (fun v => (plowDimRepresentedHyperplaneIndexEquivFrameBase (K := K) (F := F) (k := k) i).2 + v) ''
        ((plowDimRepresentedHyperplaneIndexEquivFrameBase (K := K) (F := F) (k := k) i).1.directionSubmodule
          (K := K) (F := F) : Set (ManifoldAmbient F (k + 1))) := by
  rw [plowDimFixedCoreSection8Hyperplane,
    plowDimRepresentedHyperplaneOfIndex_eq_toRepresentedHyperplane (K := K) (F := F) (k := k) i]
  have hdir :
      ((plowDimRepresentedHyperplaneIndexEquivFrameBase (K := K) (F := F) (k := k) i).1.toRepresentedHyperplane
        (K := K) (F := F)
        (plowDimRepresentedHyperplaneIndexEquivFrameBase (K := K) (F := F) (k := k) i).2).directionFSubmodule =
        (plowDimRepresentedHyperplaneIndexEquivFrameBase (K := K) (F := F) (k := k) i).1.directionSubmodule
          (K := K) (F := F) := by
    apply SetLike.coe_injective; rfl
  rw [SubfieldAffineFlat.carrier_eq_base_add_directionFSubmodule, hdir]
  rfl

omit [DecidableEq F] [Fintype Fˣ] in
/-- `ofIndex i = V` (carrier-vertex form) iff the index's flat carrier is `V.1`. -/
theorem ofIndex_carrierVertex_eq_iff
    (i : PlowDimRepresentedHyperplaneIndex K F k)
    (V : PlowDimFixedCoreSection8CarrierVertex K F k) :
    PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i = V ↔
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier = V.1 := by
  constructor
  · intro h; rw [← h]; rfl
  · intro h; exact Subtype.ext h

omit [DecidableEq F] [Fintype Fˣ] in
/-- An index above `V` has its direction frame spanning `(direction V).dir`. -/
theorem frame_directionSubmodule_eq_of_ofIndex_eq
    {i : PlowDimRepresentedHyperplaneIndex K F k}
    {V : PlowDimFixedCoreSection8CarrierVertex K F k}
    (hi : (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier = V.1) :
    (plowDimRepresentedHyperplaneIndexEquivFrameBase (K := K) (F := F) (k := k) i).1.directionSubmodule
        (K := K) (F := F) =
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k)
        (PlowDimFixedCoreSection8CarrierVertex.direction (K := K) (F := F) (k := k) V) := by
  have hd := PlowDimFixedCoreSection8CarrierVertex.direction_eq_of_index
    (K := K) (F := F) (k := k) hi
  rw [hd, RepresentedHyperplaneDirection.dir_ofIndex,
    RepresentedHyperplaneDirection.frameOfIndex]

/-- The carrier-fiber bijection.  The represented indices
above a carrier vertex `V` are in bijection with
`FrameFiber (direction V) × ↥(direction V).dir`.  The frame factor reads off the
index's direction frame; the submodule factor is the index's base shifted by the
representative base (so it lands in the codim-1 submodule `(direction V).dir`). -/
noncomputable def ofIndexCarrierFiberEquiv
    (V : PlowDimFixedCoreSection8CarrierVertex K F k) :
    {i : PlowDimRepresentedHyperplaneIndex K F k //
        PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i = V} ≃
      RepresentedHyperplaneDirectionFrameFiber (K := K) (F := F) (k := k)
          (PlowDimFixedCoreSection8CarrierVertex.direction (K := K) (F := F) (k := k) V) ×
        ((PlowDimFixedCoreSection8CarrierVertex.direction (K := K) (F := F) (k := k) V).1 :
          Submodule F (ManifoldAmbient F (k + 1))) := by
  classical
  set dV := PlowDimFixedCoreSection8CarrierVertex.direction (K := K) (F := F) (k := k) V with hdV
  set rep : ManifoldAmbient F (k + 1) :=
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
      (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V)).base
    with hrep
  have hrep_mem : rep ∈ V.1 := by
    rw [hrep, ← PlowDimFixedCoreSection8CarrierVertex.carrier_representative
      (K := K) (F := F) (k := k) V]
    exact (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
      (PlowDimFixedCoreSection8CarrierVertex.representative
        (K := K) (F := F) (k := k) V)).base_mem_carrier
  -- base of an index above `V` lies in `V.1`.
  have hbase_mem : ∀ i : PlowDimRepresentedHyperplaneIndex K F k,
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier = V.1 →
        (plowDimRepresentedHyperplaneIndexEquivFrameBase (K := K) (F := F) (k := k) i).2 ∈ V.1 := by
    intro i hi
    rw [← hi, plowDimFixedCoreSection8Hyperplane,
      plowDimRepresentedHyperplaneOfIndex_eq_toRepresentedHyperplane (K := K) (F := F) (k := k) i]
    exact ((plowDimRepresentedHyperplaneIndexEquivFrameBase (K := K) (F := F) (k := k) i).1.toRepresentedHyperplane
      (K := K) (F := F)
      (plowDimRepresentedHyperplaneIndexEquivFrameBase (K := K) (F := F) (k := k) i).2).base_mem_carrier
  -- the representative flat of `V` has carrier `V.1` and direction carrier `dV.dir`.
  set repFlat := plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
    (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V) with hrepFlat
  have hrepFlat_carrier : repFlat.carrier = V.1 :=
    PlowDimFixedCoreSection8CarrierVertex.carrier_representative (K := K) (F := F) (k := k) V
  have hrepFlat_dir :
      repFlat.directionCarrier =
        (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) dV :
          Set (ManifoldAmbient F (k + 1))) := by
    rw [SubfieldAffineFlat.directionCarrier_eq_largeDirectionSubmodule, hrepFlat]
    show ((plowDimRepresentedHyperplaneDirectionSubmodule (K := K) (F := F)
        (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V)) :
      Set (ManifoldAmbient F (k + 1))) = _
    rw [plowDimRepresentedHyperplaneDirectionSubmodule_eq_ofIndex (K := K) (F := F)]
    rfl
  -- base - rep ∈ dV.dir for any two carrier points.
  have hsub_mem : ∀ i : PlowDimRepresentedHyperplaneIndex K F k,
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier = V.1 →
        (plowDimRepresentedHyperplaneIndexEquivFrameBase (K := K) (F := F) (k := k) i).2 - rep ∈
          RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) dV := by
    intro i hi
    have hbm := hbase_mem i hi
    have hb_mem : (plowDimRepresentedHyperplaneIndexEquivFrameBase (K := K) (F := F) (k := k) i).2 ∈
        repFlat.carrier := by rw [hrepFlat_carrier]; exact hbm
    have hr_mem : rep ∈ repFlat.carrier := by rw [hrepFlat_carrier]; exact hrep_mem
    have := repFlat.sub_mem_directionCarrier_of_mem_carrier hb_mem hr_mem
    rw [hrepFlat_dir] at this
    exact this
  refine Equiv.ofBijective (fun i =>
      (⟨(plowDimRepresentedHyperplaneIndexEquivFrameBase (K := K) (F := F) (k := k) i.1).1,
          (ofFrame_eq_iff_directionSubmodule _ dV).2
            (frame_directionSubmodule_eq_of_ofIndex_eq (K := K) (F := F) (k := k)
              ((ofIndex_carrierVertex_eq_iff (K := K) (F := F) (k := k) i.1 V).1 i.2))⟩,
        ⟨(plowDimRepresentedHyperplaneIndexEquivFrameBase (K := K) (F := F) (k := k) i.1).2 - rep,
          hsub_mem i.1 ((ofIndex_carrierVertex_eq_iff (K := K) (F := F) (k := k) i.1 V).1 i.2)⟩))
    ⟨?_, ?_⟩
  · -- injective: equal frame and equal shifted base ⇒ equal `(frame, base)` ⇒ equal index.
    rintro ⟨i, hi⟩ ⟨i', hi'⟩ hII
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at hII
    obtain ⟨hframe, hbase⟩ := hII
    have hbase' :
          (plowDimRepresentedHyperplaneIndexEquivFrameBase (K := K) (F := F) (k := k) i).2 =
          (plowDimRepresentedHyperplaneIndexEquivFrameBase (K := K) (F := F) (k := k) i').2 := by
      have h := congrArg Subtype.val hbase
      change
        (plowDimRepresentedHyperplaneIndexEquivFrameBase
            (K := K) (F := F) (k := k) i).2 - rep =
          (plowDimRepresentedHyperplaneIndexEquivFrameBase
            (K := K) (F := F) (k := k) i').2 - rep at h
      exact sub_left_injective h
    exact Subtype.ext
      ((plowDimRepresentedHyperplaneIndexEquivFrameBase
        (K := K) (F := F) (k := k)).injective (Prod.ext hframe hbase'))
  · -- surjective: `(fr, w) ↦ equiv.symm (fr, rep + w)`.
    rintro ⟨⟨fr, hfr⟩, ⟨w, hw⟩⟩
    set i : PlowDimRepresentedHyperplaneIndex K F k :=
      (plowDimRepresentedHyperplaneIndexEquivFrameBase (K := K) (F := F) (k := k)).symm
        (fr, rep + w) with hi
    have heq :
        plowDimRepresentedHyperplaneIndexEquivFrameBase (K := K) (F := F) (k := k) i = (fr, rep + w) := by
      rw [hi, Equiv.apply_symm_apply]
    -- `fr` spans `dV.dir`.
    have hfrdir : fr.directionSubmodule (K := K) (F := F) =
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) dV :=
      (ofFrame_eq_iff_directionSubmodule fr dV).1 hfr
    -- carrier of `i` is `V.1`.
    have hcar : (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier = V.1 := by
      rw [carrier_plowDimFixedCoreSection8Hyperplane_eq_base_add_directionSubmodule (K := K) (F := F) (k := k) i,
        heq]
      simp only [hfrdir]
      -- `(rep + w) + dV.dir = rep + dV.dir = V.1`.
      rw [← hrepFlat_carrier,
        SubfieldAffineFlat.carrier_eq_base_add_directionFSubmodule repFlat]
      have hrepdir :
          (repFlat.directionFSubmodule : Set (ManifoldAmbient F (k + 1))) =
            (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) dV :
              Set (ManifoldAmbient F (k + 1))) := by
        rw [← SubfieldAffineFlat.directionCarrier_eq_coe_directionFSubmodule]; exact hrepFlat_dir
      rw [hrepdir, hrepFlat]
      -- the two cosets `(rep + w) + dV.dir` and `rep + dV.dir` coincide (`w ∈ dV.dir`).
      ext x
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨w + v, (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) dV).add_mem hw hv,
          by show rep + (w + v) = rep + w + v; abel⟩
      · rintro ⟨v, hv, rfl⟩
        refine ⟨v - w, (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k) dV).sub_mem hv hw, ?_⟩
        show rep + w + (v - w) = rep + v; abel
    refine ⟨⟨i, (ofIndex_carrierVertex_eq_iff (K := K) (F := F) (k := k) i V).2 hcar⟩, ?_⟩
    -- the forward map returns `(fr, w)`.
    apply Prod.ext
    · apply Subtype.ext; show (plowDimRepresentedHyperplaneIndexEquivFrameBase (K := K) (F := F) (k := k) i).1 = fr
      rw [heq]
    · apply Subtype.ext
      show (plowDimRepresentedHyperplaneIndexEquivFrameBase (K := K) (F := F) (k := k) i).2 - rep = w
      rw [heq]; show rep + w - rep = w; abel

omit [DecidableEq F] [Fintype Fˣ] in
/-- Proposition 4.2 uniformity for `ofIndex`: every carrier vertex `V` has exactly `M / |F|`
represented indices above it, i.e. `|F| · |{i // ofIndex i = V}| = M`, the frame/base
multiplicity.

By `ofIndexCarrierFiberEquiv` the fiber has `|FrameFiber d| · |d.dir| = |FrameFiber d| · |F|^k`
elements, where `d = direction V` (`directionSubmodule_card`). On the other hand
`M = |FrameBaseFiber d| = |FrameFiber d| · |F|^(k+1)` (`frameBaseFiber_card_const` and
`representedHyperplaneDirectionFrameBaseFiberEquivProd`). Multiplying the fiber size by `|F|`
gives `M`. -/
theorem cardF_mul_ofIndex_fiber_card
    (V : PlowDimFixedCoreSection8CarrierVertex K F k) :
    Fintype.card F *
        (Finset.univ.filter (fun i : PlowDimRepresentedHyperplaneIndex K F k =>
          PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i = V)).card =
      plowDimFrameBaseFiberMultiplicity K F k := by
  classical
  set dV := PlowDimFixedCoreSection8CarrierVertex.direction (K := K) (F := F) (k := k) V with hdV
  let : Fintype (dV.1 : Submodule F (ManifoldAmbient F (k + 1))) := Fintype.ofFinite _
  have hfilter :
      (Finset.univ.filter (fun i : PlowDimRepresentedHyperplaneIndex K F k =>
          PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i = V)).card =
        Fintype.card {i : PlowDimRepresentedHyperplaneIndex K F k //
          PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i = V} := by
    rw [Fintype.card_subtype]
  -- The fiber decomposes as `FrameFiber dV × ↥dV.dir`.
  have hfiberCard :
      Fintype.card {i : PlowDimRepresentedHyperplaneIndex K F k //
          PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i = V} =
        Fintype.card (RepresentedHyperplaneDirectionFrameFiber (K := K) (F := F) (k := k) dV) *
          @Fintype.card (dV.1 : Submodule F (ManifoldAmbient F (k + 1))) _ := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr (ofIndexCarrierFiberEquiv (K := K) (F := F) (k := k) V)
  -- `|dV.dir| = |F|^k`.
  have hsubmod : @Fintype.card (dV.1 : Submodule F (ManifoldAmbient F (k + 1))) _ =
      Fintype.card F ^ k :=
    directionSubmodule_card (K := K) (F := F) dV
  -- `|ambient F (k+1)| = |F|^(k+1)`.
  have hamb : Fintype.card (ManifoldAmbient F (k + 1)) = Fintype.card F ^ (k + 1) := by
    simp [ManifoldAmbient, Fintype.card_fin]
  -- `M = |FrameBaseFiber std| = |FrameBaseFiber dV| = |FrameFiber dV| · |F|^(k+1)`.
  have hM :
      plowDimFrameBaseFiberMultiplicity K F k =
        Fintype.card (RepresentedHyperplaneDirectionFrameFiber (K := K) (F := F) (k := k) dV) *
          Fintype.card F ^ (k + 1) := by
    rw [plowDimFrameBaseFiberMultiplicity,
      frameBaseFiber_card_const (K := K) (F := F) (k := k)
        (RepresentedHyperplaneDirection.standard (K := K) (F := F) (k := k)) dV,
      Fintype.card_congr (representedHyperplaneDirectionFrameBaseFiberEquivProd
        (K := K) (F := F) (k := k) dV),
      Fintype.card_prod, hamb]
  rw [hfilter, hfiberCard, hsubmod, hM, pow_succ]
  ring

/-! ## Density transfer

The selection (`exists_selectedRichTransverseFamilies_of_finset_card_gt`) needs a density
hypothesis over the product `Direction × Slice` (`|Slice| = |F|`), with the displayed threshold
`(2d/|F| + 1/|Direction|)·|Direction × Slice| < |U'|`.

The large-clique hypothesis `hlarge` is over the represented index type,
with `(2d/|F| + 1/|K|)·|Index| < |U|`. Two facts connect them:

* the carrier-fiber bound `|F| · |{i // ofIndex i = V}| ≤ M` (the inequality form of
  `cardF_mul_ofIndex_fiber_card`), which through the image bound of
  `card_le_mul_card_image_of_fiber_le` gives `|F|·|U| ≤ M·|U'|`;
* the direction count `|K| ≤ |Direction|`, which gives `1/|Direction| ≤ 1/|K|`.

The lemma below takes both as hypotheses and derives the density hypothesis of the selection.
For `k = n + 1`, the direction count is `card_le_card_direction`.
-/

omit [DecidableEq F] [Fintype Fˣ] in
/-- Density transfer for Lemma 7.3. Let `carrierEquiv` identify carrier vertices with
`Direction × Slice`, where `|Slice| = |F|`, and assume `|K| ≤ |Direction|` and the carrier-fiber
bound `|F| · |{i // ofIndex i = V}| ≤ M`. If
`(2d/|F| + 1/|K|) · |Index| < |U|` for a set `U` of indices, then the image `U'` of `U` in
`Direction × Slice` satisfies `(2d/|Slice| + 1/|Direction|) · |Direction × Slice| < |U'|`. -/
theorem selection_density_of_index_density
    {d : ℕ} {U : Finset (PlowDimRepresentedHyperplaneIndex K F k)}
    {Slice : Type*} [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    (carrierEquiv :
      PlowDimFixedCoreSection8CarrierVertex K F k ≃
        RepresentedHyperplaneDirection K F k × Slice)
    (hSliceCard : Fintype.card Slice = Fintype.card F)
    (hKdir : Fintype.card K ≤ Fintype.card (RepresentedHyperplaneDirection K F k))
    (hfiber :
      ∀ V : PlowDimFixedCoreSection8CarrierVertex K F k,
        Fintype.card F *
            (Finset.univ.filter (fun i : PlowDimRepresentedHyperplaneIndex K F k =>
              PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i = V)).card
          ≤ plowDimFrameBaseFiberMultiplicity K F k)
    (hlarge :
      (((2 * d : ℕ) : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card K : ℝ)) *
          (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ) <
        (U.card : ℝ)) :
    (((2 * d : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card (RepresentedHyperplaneDirection K F k) : ℝ)) *
        (Fintype.card (RepresentedHyperplaneDirection K F k × Slice) : ℝ) <
      (U.image (fun i => carrierEquiv
        (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i))).card := by
  classical
  set M : ℕ := plowDimFrameBaseFiberMultiplicity K F k with hM
  set toProd :
      PlowDimRepresentedHyperplaneIndex K F k → RepresentedHyperplaneDirection K F k × Slice :=
    fun i => carrierEquiv (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i)
      with htoProd
  set U' : Finset (RepresentedHyperplaneDirection K F k × Slice) := U.image toProd with hU'
  -- Each fiber of `toProd` over `U` has at most `M / |F|` elements; the inequalities are
  -- kept multiplied by `|F|` to avoid division.
  have hpfiber :
      ∀ b ∈ U.image toProd,
        Fintype.card F * ({a ∈ U | toProd a = b}).card ≤ M := by
    intro b _hb
    -- The toProd-fiber over `b` is contained in the ofIndex-fiber over `carrierEquiv.symm b`.
    have hsub :
        {a ∈ U | toProd a = b} ⊆
          Finset.univ.filter (fun i : PlowDimRepresentedHyperplaneIndex K F k =>
            PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i =
              carrierEquiv.symm b) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have : toProd a = b := (Finset.mem_filter.1 ha).2
      have : carrierEquiv (PlowDimFixedCoreSection8CarrierVertex.ofIndex
          (K := K) (F := F) (k := k) a) = b := this
      exact carrierEquiv.eq_symm_apply.2 this
    calc
      Fintype.card F * ({a ∈ U | toProd a = b}).card
          ≤ Fintype.card F *
              (Finset.univ.filter (fun i : PlowDimRepresentedHyperplaneIndex K F k =>
                PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i =
                  carrierEquiv.symm b)).card :=
            Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
      _ ≤ M := hfiber (carrierEquiv.symm b)
  -- Sum over the image fibers: `|F| · |U| ≤ M · |U'|`.
  have hcardF_U_le :
      Fintype.card F * U.card ≤ M * U'.card := by
    rw [Finset.card_eq_sum_card_image toProd U, Finset.mul_sum]
    calc
      ∑ b ∈ U.image toProd, Fintype.card F * ({a ∈ U | toProd a = b}).card
          ≤ ∑ _b ∈ U.image toProd, M := Finset.sum_le_sum hpfiber
      _ = M * U'.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm, hU']
  -- The cross-product card identity in `ℕ`: `|F| · |Index| = M · |CarrierVertex|`,
  -- and `|CarrierVertex| = |Direction × Slice|` via `carrierEquiv`.
  have hcardVertex :
      Fintype.card (PlowDimFixedCoreSection8CarrierVertex K F k) =
        Fintype.card (RepresentedHyperplaneDirection K F k × Slice) :=
    Fintype.card_congr carrierEquiv
  have hcross :
      Fintype.card F * Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) =
        M * Fintype.card (RepresentedHyperplaneDirection K F k × Slice) := by
    rw [hM, ← hcardVertex,
      cardF_mul_card_index_eq_frameBaseFiber_mul_card_carrierVertex (K := K) (F := F) (k := k)]
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hKpos : (0 : ℝ) < (Fintype.card K : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hDirpos : (0 : ℝ) < (Fintype.card (RepresentedHyperplaneDirection K F k) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (RepresentedHyperplaneDirection K F k))
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    have : 0 < M := by
      rw [hM]
      exact Fintype.card_pos
    exact_mod_cast this
  have hcardF_U_le_R :
      (Fintype.card F : ℝ) * (U.card : ℝ) ≤ (M : ℝ) * (U'.card : ℝ) := by
    exact_mod_cast hcardF_U_le
  have hcross_R :
      (Fintype.card F : ℝ) * (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ) =
        (M : ℝ) * (Fintype.card (RepresentedHyperplaneDirection K F k × Slice) : ℝ) := by
    exact_mod_cast hcross
  have hKdir_R :
      (Fintype.card K : ℝ) ≤ (Fintype.card (RepresentedHyperplaneDirection K F k) : ℝ) := by
    exact_mod_cast hKdir
  have hSliceCard_R : (Fintype.card Slice : ℝ) = (Fintype.card F : ℝ) := by
    exact_mod_cast hSliceCard
  -- The threshold weakening: `2d/|Slice| + 1/|Dir| ≤ 2d/|F| + 1/|K|`.
  have hthresh_le :
      ((2 * d : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card (RepresentedHyperplaneDirection K F k) : ℝ) ≤
        ((2 * d : ℕ) : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card K : ℝ) := by
    rw [hSliceCard_R]
    have h1 : 1 / (Fintype.card (RepresentedHyperplaneDirection K F k) : ℝ) ≤
        1 / (Fintype.card K : ℝ) := by
      apply one_div_le_one_div_of_le hKpos hKdir_R
    linarith
  -- The product card factors: `|Dir × Slice| = |Dir| · |Slice| = |Dir| · |F|`.
  have hprod_card :
      (Fintype.card (RepresentedHyperplaneDirection K F k × Slice) : ℝ) =
        (Fintype.card (RepresentedHyperplaneDirection K F k) : ℝ) * (Fintype.card F : ℝ) := by
    rw [Fintype.card_prod]
    push_cast
    rw [hSliceCard_R]
  have hthresh_nonneg :
      (0 : ℝ) ≤ ((2 * d : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card (RepresentedHyperplaneDirection K F k) : ℝ) := by
    have hSpos : (0 : ℝ) < (Fintype.card Slice : ℝ) := by rw [hSliceCard_R]; exact hFpos
    positivity
  set thr : ℝ :=
    ((2 * d : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
      1 / (Fintype.card (RepresentedHyperplaneDirection K F k) : ℝ) with hthr
  set thrI : ℝ :=
    ((2 * d : ℕ) : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card K : ℝ) with hthrI
  -- Key chain (multiply `hlarge` by `|F| > 0`, use `hcross`):
  --   |F| · (thrI · |Index|) = thrI · (|F|·|Index|) = thrI · (M · |Dir×Slice|)
  --     ≥ thr · (M · |Dir×Slice|) = M · (thr · |Dir×Slice|).
  --   |F| · |U| > |F| · (thrI · |Index|)   [from hlarge]
  --   |F| · |U| ≤ M · |U'|                  [hcardF_U_le_R]
  -- ⇒ M · (thr · |Dir×Slice|) < M · |U'|  ⇒  thr · |Dir×Slice| < |U'|.
  have hstep1 :
      (Fintype.card F : ℝ) * (thrI *
          (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ)) =
        thrI * ((M : ℝ) * (Fintype.card (RepresentedHyperplaneDirection K F k × Slice) : ℝ)) := by
    rw [← hcross_R]; ring
  have hstep2 :
      (M : ℝ) * (thr *
          (Fintype.card (RepresentedHyperplaneDirection K F k × Slice) : ℝ)) ≤
        thrI * ((M : ℝ) * (Fintype.card (RepresentedHyperplaneDirection K F k × Slice) : ℝ)) := by
    have hvpos : (0 : ℝ) ≤ (M : ℝ) *
        (Fintype.card (RepresentedHyperplaneDirection K F k × Slice) : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_right hthresh_le hvpos
    nlinarith [this]
  have hlargeF :
      (Fintype.card F : ℝ) * (thrI *
          (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ)) <
        (Fintype.card F : ℝ) * (U.card : ℝ) := by
    have := mul_lt_mul_of_pos_left hlarge hFpos
    simpa [hthrI, mul_comm, mul_left_comm, mul_assoc] using this
  have hMlt :
      (M : ℝ) * (thr *
          (Fintype.card (RepresentedHyperplaneDirection K F k × Slice) : ℝ)) <
        (M : ℝ) * (U'.card : ℝ) := by
    calc
      (M : ℝ) * (thr *
            (Fintype.card (RepresentedHyperplaneDirection K F k × Slice) : ℝ))
          ≤ thrI * ((M : ℝ) *
              (Fintype.card (RepresentedHyperplaneDirection K F k × Slice) : ℝ)) := hstep2
      _ = (Fintype.card F : ℝ) * (thrI *
            (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ)) := hstep1.symm
      _ < (Fintype.card F : ℝ) * (U.card : ℝ) := hlargeF
      _ ≤ (M : ℝ) * (U'.card : ℝ) := hcardF_U_le_R
  -- Cancel `M > 0`.
  have hfinal :
      thr * (Fintype.card (RepresentedHyperplaneDirection K F k × Slice) : ℝ) <
        (U'.card : ℝ) :=
    lt_of_mul_lt_mul_left (by linarith [hMlt]) (le_of_lt hMpos)
  simpa [hthr, hU', htoProd] using hfinal

end

end
end PCP.MRLowDegree
