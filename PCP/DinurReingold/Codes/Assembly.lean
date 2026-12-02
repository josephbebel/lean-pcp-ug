import PCP.DinurReingold.Codes.Tanner
import PCP.DinurReingold.Codes.GilbertVarshamov
import PCP.DinurReingold.MGG.Lift
import PCP.DinurReingold.MGG.PermPresentation
import PCP.DinurReingold.FiberPower.Spectral
import PCP.DinurReingold.FiberPower.NegPartition
import PCP.Dinur.Spectral.PerronAllOnes

/-!
# Assembling a sparse-parity-check code family at *every* block length

This file turns the fixed-graph Sipser–Spielman Tanner code of
`PCP.DinurReingold.Codes.Tanner` into a family of binary linear codes with a sparse
parity-check matrix, constant rate and constant relative distance, one at **every** block length
`N : ℕ`, as `PCP.DinurReingold.SparseParityCheckCodeFamily` requires for Dinur–Reingold's
Lemma 2.1. The local codes come from the Gilbert–Varshamov bound of
`PCP.DinurReingold.Codes.GilbertVarshamov`. The expanders are built from the `ZMod 5`-lift of
the Margulis–Gabber–Galil (MGG) graph.

## Main definitions and results

* `BlockCode r Δ s ι` — a single code, at a single (arbitrary finite) block index type
  `ι`, presented by its parity-check matrix: the conditions of `SparseParityCheckCodeFamily`
  at one length, with the code itself *defined* as the kernel of the check matrix
  (so `SparseParityCheckCodeFamily.code_eq_ker` holds by `rfl`).
* `BlockCode.mono` / `trivialBlockCode` / `BlockCode.reindex` / `BlockCode.shorten` —
  generic operations: weakening the constants, the whole-space code (used for the
  finitely many small lengths no graph reaches), transport along a bijection of
  coordinates, and **shortening** (fix `N' - N` coordinates to zero), which is what
  converts the discrete set of Tanner block lengths `|E| = D·n/2` into *every* `N`.
* `nonempty_blockCode_of_tanner` — the Tanner instantiation: the three main theorems of
  `PCP.DinurReingold.Codes.Tanner`
  (`card_nonzero_globalParityCheck_le`, `finrank_tannerCode_ge`, `tannerCode_distance_ge`)
  combined into a `BlockCode` on the edge type `E`.
* `DenseSizes` — the requirement on the set of vertex counts at which a graph must be
  available: not "every `n`", but "a set of ratio tending to `1`". See its docstring.
* `mgg_denseSizes` — the base graphs, the `ZMod 5`-lift of Margulis–Gabber–Galil
  (`PCP.DinurReingold.MGG.Lift`): a simple, loop-free, `8`-regular graph on `5m²`
  vertices for every `m ≥ 2`, whose sizes are dense (`denseSizes_five_mul_sq`).
* `nonempty_spectralWitness_of_quadForm` — the generic upgrade from a real numerical-radius
  bound `|⟨f, Af⟩| ≤ θ·D·‖f‖²` on mean-zero vectors to a `TannerCode.SpectralWitness`.  No
  connectivity input is needed: `θ·D < D` alone forces the top eigenvalue to be simple.
* `denseSizes_expanderGraphAt_fiber` — the amplified expanders, built in one step
  (no iteration) from `mgg_denseSizes` by the fiber-separated power of
  `PCP.DinurReingold.FiberPower.Basic` at word length `t = 19` over the field
  `F_q`, `q = 3^(2^55)` (`PCP.DinurReingold.FiberPower.FieldChoice`,
  `PCP.DinurReingold.FiberPower.NegPartition`): a simple, loop-free, exactly `(q-1)`-regular
  graph on `5m²·q` vertices with normalized spectral bound `mggTheta^19 < 0.096`.  The two
  operator identifications it needs, `mggBaseOp_norm_le` (numerical radius → operator norm for
  the MGG base graph, from the generic `sum_sq_mulVec_le_of_quadForm`) and
  `fiberGraphRegular_mulVec` (the adjacency operator of the oriented-edge presentation, from the
  generic `mulVec_toRegularGraph`), are proved here.
* `exists_localCode_fiber` — the local code at the amplified degree `D = q - 1 = 10n`:
  dimension `5n+1` (rate `> 1/2`) and minimum weight `n+1` (relative distance `> 1/10 > θ`),
  from the Gilbert–Varshamov bound `exists_gvCode` together with a Chernoff/entropy Hamming-ball
  bound (`sum_choose_mul_pow_le_one`). At this degree the crude estimate `C(D,j) ≤ D^j` is far
  too weak, for any choice of field size.
* `exists_blockCodeFamily` — the final assembly, producing constants `r, Δ, s` and a
  `BlockCode r Δ s (Fin N)` for every `N`.

The theorems `eight_pow_sixtyFour` … `exists_lowTheta_localCode` give a Gilbert–Varshamov local
code at degree `8^64` (the degree an iterated squaring of the MGG lift would reach). They are not
used by `exists_blockCodeFamily`; see their section docstring.
-/

namespace PCP.DinurReingold
section
namespace CodeAssembly

open scoped BigOperators
open Finset

noncomputable section

/-- `ZMod 2` is a field; needed throughout for `finrank`/`Submodule` machinery. -/
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The Hamming weight of a word indexed by an arbitrary finite type: the number of nonzero
coordinates, in the form `#{i | x i ≠ 0}` used by `SparseParityCheckCodeFamily.distance_ge` and
by `TannerCode.weight`. -/
def hammingWeight {ι : Type*} [Fintype ι] (x : ι → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ 0).card

theorem one_le_hammingWeight {ι : Type*} [Fintype ι] {x : ι → ZMod 2} (hx : x ≠ 0) :
    1 ≤ hammingWeight x := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩

/-- **A single block code**, presented by its parity-check matrix: a binary linear code
`ker H ≤ (ι → ZMod 2)` with at most `s · |ι|` nonzero check-matrix entries, dimension at
least `r · |ι|`, and minimum nonzero Hamming weight at least `Δ · |ι|`.

These are the conditions of `SparseParityCheckCodeFamily` at one block length, generalized from
`Fin N` to an arbitrary finite index type (the Tanner code
is naturally indexed by a graph's edge type `E`, not by `Fin N`). -/
structure BlockCode (r Δ : ℝ) (s : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Number of parity checks (rows of the check matrix). -/
  numChecks : ℕ
  /-- The parity-check matrix; the code is its kernel. -/
  parityCheck : Matrix (Fin numChecks) ι (ZMod 2)
  /-- Sparsity: `O(|ι|)` nonzero entries. -/
  sparse : (Finset.univ.filter fun p : Fin numChecks × ι => parityCheck p.1 p.2 ≠ 0).card
      ≤ s * Fintype.card ι
  /-- Constant rate. -/
  rate_ge : r * Fintype.card ι ≤
      (Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin parityCheck)) : ℝ)
  /-- Constant relative distance. -/
  dist_ge : ∀ z ∈ LinearMap.ker (Matrix.mulVecLin parityCheck), z ≠ 0 →
      Δ * Fintype.card ι ≤ (hammingWeight z : ℝ)

variable {r Δ : ℝ} {s : ℕ}

/-- Weakening the three constants (smaller rate, smaller distance, larger sparsity
constant). -/
def BlockCode.mono {ι : Type*} [Fintype ι] [DecidableEq ι] {r' Δ' : ℝ} {s' : ℕ}
    (B : BlockCode r Δ s ι) (hr : r' ≤ r) (hΔ : Δ' ≤ Δ) (hs : s ≤ s') :
    BlockCode r' Δ' s' ι where
  numChecks := B.numChecks
  parityCheck := B.parityCheck
  sparse := le_trans B.sparse (Nat.mul_le_mul_right _ hs)
  rate_ge := le_trans (by
      have : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_right hr this) B.rate_ge
  dist_ge := fun z hz hzne => le_trans (by
      have : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_right hΔ this) (B.dist_ge z hz hzne)

/-- The **whole space** as a (degenerate) block code: no parity checks at all. Rate `1`
and minimum weight `1`, so it witnesses `BlockCode r Δ s ι` for any `r ≤ 1`, any `Δ` with
`Δ·|ι| ≤ 1`, and any `s`. Used for the finitely many small block lengths that no graph in
the expander family reaches. -/
def trivialBlockCode (ι : Type*) [Fintype ι] [DecidableEq ι] (hr : r ≤ 1)
    (hΔ : Δ * Fintype.card ι ≤ 1) : BlockCode r Δ s ι where
  numChecks := 0
  parityCheck := 0
  sparse := by simp
  rate_ge := by
    have hker : LinearMap.ker (Matrix.mulVecLin (0 : Matrix (Fin 0) ι (ZMod 2))) = ⊤ := by
      rw [Matrix.mulVecLin_zero, LinearMap.ker_zero]
    rw [hker]
    have hrank : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (ι → ZMod 2))
        = Fintype.card ι := by
      rw [finrank_top]
      simp
    rw [hrank]
    have hcard : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := by positivity
    nlinarith [hcard]
  dist_ge := fun z _ hzne => by
    have h1 : (1 : ℝ) ≤ (hammingWeight z : ℝ) := by
      exact_mod_cast one_le_hammingWeight hzne
    linarith

/-! ## Transport along a bijection of coordinates

The Tanner code is indexed by a graph's edge type `E`; `SparseParityCheckCodeFamily` wants
`Fin N`. Reindexing a parity-check matrix along a bijection of columns preserves all three
properties (it is a permutation of coordinates). -/

section Reindex

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Composition with a bijection of coordinates, as a linear equivalence. -/
def funEquiv (e : ι ≃ κ) : (κ → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2) :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
@[simp] theorem funEquiv_apply (e : ι ≃ κ) (y : κ → ZMod 2) (i : ι) :
    funEquiv e y i = y (e i) := rfl

omit [DecidableEq ι] [DecidableEq κ] in
/-- Cardinality of a filtered `univ` is invariant under reindexing the predicate by a
bijection. -/
theorem card_filter_equiv (e : ι ≃ κ) (P : κ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i : ι => P (e i)).card = (Finset.univ.filter P).card := by
  classical
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))

omit [DecidableEq ι] [DecidableEq κ] in
theorem mulVecLin_submatrix (e : ι ≃ κ) {k : ℕ} (H : Matrix (Fin k) ι (ZMod 2))
    (y : κ → ZMod 2) :
    Matrix.mulVecLin (H.submatrix id e.symm) y = Matrix.mulVecLin H (funEquiv e y) := by
  funext i
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.submatrix_apply, id_eq, dotProduct,
    funEquiv_apply]
  rw [← Equiv.sum_comp e (fun j : κ => H i (e.symm j) * y j)]
  simp

omit [DecidableEq ι] [DecidableEq κ] in
theorem ker_mulVecLin_submatrix (e : ι ≃ κ) {k : ℕ} (H : Matrix (Fin k) ι (ZMod 2)) :
    LinearMap.ker (Matrix.mulVecLin (H.submatrix id e.symm)) =
      (LinearMap.ker (Matrix.mulVecLin H)).comap (funEquiv e).toLinearMap := by
  ext y
  simp [LinearMap.mem_ker, Submodule.mem_comap, mulVecLin_submatrix e H y]

omit [DecidableEq ι] [DecidableEq κ] in
theorem finrank_ker_submatrix (e : ι ≃ κ) {k : ℕ} (H : Matrix (Fin k) ι (ZMod 2)) :
    Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin (H.submatrix id e.symm))) =
      Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin H)) := by
  rw [ker_mulVecLin_submatrix e H, Submodule.comap_equiv_eq_map_symm]
  exact (LinearEquiv.finrank_eq ((funEquiv e).symm.submoduleMap _)).symm

omit [DecidableEq ι] [DecidableEq κ] in
theorem hammingWeight_funEquiv (e : ι ≃ κ) (y : κ → ZMod 2) :
    hammingWeight (funEquiv e y) = hammingWeight y := by
  classical
  unfold hammingWeight
  exact card_filter_equiv e (fun j => y j ≠ 0)

/-- Reindexing a `BlockCode` along a bijection of its coordinate type. -/
def BlockCode.reindex (B : BlockCode r Δ s ι) (e : ι ≃ κ) : BlockCode r Δ s κ where
  numChecks := B.numChecks
  parityCheck := B.parityCheck.submatrix id e.symm
  sparse := by
    classical
    have hcard : (Finset.univ.filter fun p : Fin B.numChecks × κ =>
        B.parityCheck.submatrix id e.symm p.1 p.2 ≠ 0).card =
        (Finset.univ.filter fun p : Fin B.numChecks × ι => B.parityCheck p.1 p.2 ≠ 0).card := by
      have := card_filter_equiv (Equiv.prodCongr (Equiv.refl (Fin B.numChecks)) e.symm)
        (fun p : Fin B.numChecks × ι => B.parityCheck p.1 p.2 ≠ 0)
      exact this
    rw [hcard, Fintype.card_congr e.symm]
    exact B.sparse
  rate_ge := by
    rw [finrank_ker_submatrix e B.parityCheck, Fintype.card_congr e.symm]
    exact B.rate_ge
  dist_ge := by
    intro z hz hzne
    rw [Fintype.card_congr e.symm, ← hammingWeight_funEquiv e z]
    refine B.dist_ge (funEquiv e z) ?_ ?_
    · rw [ker_mulVecLin_submatrix e B.parityCheck] at hz
      exact hz
    · intro h
      apply hzne
      have := congrArg (funEquiv e).symm h
      simpa using this

end Reindex

/-! ## Building a block code from a check matrix with an arbitrary row index type

The Tanner parity-check matrix `TannerCode.globalParityCheck` has rows indexed by
`V × Fin k` (one block of local checks per vertex), not by `Fin numChecks`. Reindexing the
*rows* of a parity-check matrix along a bijection changes neither its kernel nor its
nonzero-entry count. -/

section OfMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Type*} [Fintype ρ] [DecidableEq ρ]

omit [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] in
theorem ker_mulVecLin_row_submatrix {m : ℕ} (e : ρ ≃ Fin m) (H : Matrix ρ ι (ZMod 2)) :
    LinearMap.ker (Matrix.mulVecLin (H.submatrix e.symm id)) =
      LinearMap.ker (Matrix.mulVecLin H) := by
  ext x
  simp only [LinearMap.mem_ker]
  constructor
  · intro hx
    funext j
    have := congrFun hx (e j)
    simpa [Matrix.mulVecLin_apply, Matrix.submatrix_apply, Matrix.mulVec, dotProduct] using this
  · intro hx
    funext i
    have := congrFun hx (e.symm i)
    simpa [Matrix.mulVecLin_apply, Matrix.submatrix_apply, Matrix.mulVec, dotProduct] using this

/-- Package a parity-check matrix with an arbitrary finite row index type as a
`BlockCode` (whose row index is `Fin (Fintype.card ρ)`). -/
def BlockCode.ofMatrix (H : Matrix ρ ι (ZMod 2))
    (hsparse : (Finset.univ.filter fun p : ρ × ι => H p.1 p.2 ≠ 0).card ≤ s * Fintype.card ι)
    (hrate : r * Fintype.card ι ≤
      (Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin H)) : ℝ))
    (hdist : ∀ z ∈ LinearMap.ker (Matrix.mulVecLin H), z ≠ 0 →
      Δ * Fintype.card ι ≤ (hammingWeight z : ℝ)) :
    BlockCode r Δ s ι where
  numChecks := Fintype.card ρ
  parityCheck := H.submatrix (Fintype.equivFin ρ).symm id
  sparse := by
    classical
    have hcard := card_filter_equiv
      (Equiv.prodCongr (Fintype.equivFin ρ).symm (Equiv.refl ι))
      (fun p : ρ × ι => H p.1 p.2 ≠ 0)
    have hrw : (Finset.univ.filter fun p : Fin (Fintype.card ρ) × ι =>
        H.submatrix (Fintype.equivFin ρ).symm id p.1 p.2 ≠ 0).card =
        (Finset.univ.filter fun p : ρ × ι => H p.1 p.2 ≠ 0).card := hcard
    rw [hrw]
    exact hsparse
  rate_ge := by
    rw [ker_mulVecLin_row_submatrix (Fintype.equivFin ρ) H]
    exact hrate
  dist_ge := by
    rw [ker_mulVecLin_row_submatrix (Fintype.equivFin ρ) H]
    exact hdist

end OfMatrix

/-! ## Shortening

The Tanner construction only produces codes at the block lengths `|E| = D·n/2` realized by
the graphs in the expander family, whereas `SparseParityCheckCodeFamily` needs one at
*every* `N`. **Shortening** closes the gap: given a code of length `N' ≥ N`, the subcode of
words vanishing on the last `N' - N` coordinates, read as words of length `N`, is again a
linear code; it loses at most `N' - N` dimensions, keeps the *absolute* minimum distance
(fewer words survive, none of them new), and its parity-check matrix is a submatrix of the
original, so it is at least as sparse. -/

section Shorten

variable {N N' : ℕ}

/-- Zero-extension of a word of length `N` to a word of length `N' ≥ N`. -/
def extendLE : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin N' → ZMod 2) where
  toFun x j := if hj : (j : ℕ) < N then x ⟨j, hj⟩ else 0
  map_add' x y := by funext j; by_cases hj : (j : ℕ) < N <;> simp [hj]
  map_smul' c x := by funext j; by_cases hj : (j : ℕ) < N <;> simp [hj]

@[simp] theorem extendLE_castLE (h : N ≤ N') (x : Fin N → ZMod 2) (j : Fin N) :
    extendLE x (Fin.castLE h j) = x j := by
  simp [extendLE, Fin.castLE]

theorem extendLE_eq_zero (x : Fin N → ZMod 2) {j : Fin N'} (hj : ¬ (j : ℕ) < N) :
    extendLE x j = 0 := by
  simp [extendLE, hj]

theorem castLE_injective (h : N ≤ N') : Function.Injective (Fin.castLE h) := fun a b hab => by
  apply Fin.ext
  simpa [Fin.castLE] using congrArg Fin.val hab

/-- The nonzero coordinates of a zero-extended word are exactly the images of the original
word's nonzero coordinates. -/
theorem filter_extendLE (h : N ≤ N') (x : Fin N → ZMod 2) :
    (Finset.univ.filter fun j : Fin N' => extendLE (N := N) (N' := N') x j ≠ 0) =
      (Finset.univ.filter fun j : Fin N => x j ≠ 0).map ⟨Fin.castLE h, castLE_injective h⟩ := by
  classical
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  constructor
  · intro hj
    by_cases hlt : (j : ℕ) < N
    · refine ⟨⟨j, hlt⟩, ?_, ?_⟩
      · simpa using (by simpa [extendLE, hlt] using hj : x ⟨j, hlt⟩ ≠ 0)
      · exact Fin.ext (by simp [Fin.castLE])
    · exact absurd (extendLE_eq_zero x hlt) hj
  · rintro ⟨i, hi, rfl⟩
    simpa using hi

theorem hammingWeight_extendLE (h : N ≤ N') (x : Fin N → ZMod 2) :
    hammingWeight (extendLE (N := N) (N' := N') x) = hammingWeight x := by
  unfold hammingWeight
  rw [filter_extendLE h x, Finset.card_map]

theorem extendLE_injective (h : N ≤ N') :
    Function.Injective (extendLE (N := N) (N' := N')) := by
  intro x y hxy
  funext j
  have := congrFun hxy (Fin.castLE h j)
  simpa using this

theorem mulVecLin_submatrix_castLE (h : N ≤ N') {k : ℕ} (H : Matrix (Fin k) (Fin N') (ZMod 2))
    (x : Fin N → ZMod 2) :
    Matrix.mulVecLin (H.submatrix id (Fin.castLE h)) x =
      Matrix.mulVecLin H (extendLE (N := N) (N' := N') x) := by
  classical
  funext i
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  have hmap : ∑ j : Fin N, H i (Fin.castLE h j) * x j =
      ∑ j ∈ (Finset.univ : Finset (Fin N)).map ⟨Fin.castLE h, castLE_injective h⟩,
        H i j * extendLE (N := N) (N' := N') x j := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl (fun j _ => by simp)
  rw [hmap]
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro j _ hj
  have hnot : ¬ (j : ℕ) < N := by
    intro hlt
    exact hj (Finset.mem_map.mpr ⟨⟨j, hlt⟩, Finset.mem_univ _, Fin.ext (by simp [Fin.castLE])⟩)
  rw [extendLE_eq_zero x hnot, mul_zero]

theorem ker_submatrix_castLE (h : N ≤ N') {k : ℕ} (H : Matrix (Fin k) (Fin N') (ZMod 2)) :
    LinearMap.ker (Matrix.mulVecLin (H.submatrix id (Fin.castLE h))) =
      (LinearMap.ker (Matrix.mulVecLin H)).comap
        (extendLE (N := N) (N' := N')) := by
  ext x
  simp [LinearMap.mem_ker, Submodule.mem_comap, mulVecLin_submatrix_castLE h H x]

/-- Shortening loses at most `N' - N` dimensions. -/
theorem finrank_ker_submatrix_castLE_ge (h : N ≤ N') {k : ℕ}
    (H : Matrix (Fin k) (Fin N') (ZMod 2)) :
    N ≤ Module.finrank (ZMod 2)
        (LinearMap.ker (Matrix.mulVecLin (H.submatrix id (Fin.castLE h)))) +
      (N' - Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin H))) := by
  let instPiGroupN : AddCommGroup (Fin N → ZMod 2) :=
    Module.addCommMonoidToAddCommGroup (ZMod 2)
  let instPiGroupN' : AddCommGroup (Fin N' → ZMod 2) :=
    Module.addCommMonoidToAddCommGroup (ZMod 2)
  have hcomap := TannerCode.finrank_comap_ge
    (extendLE (N := N) (N' := N')) (LinearMap.ker (Matrix.mulVecLin H))
  rw [← ker_submatrix_castLE h H] at hcomap
  have hW : Module.finrank (ZMod 2) (Fin N → ZMod 2) = N := by simp
  have hU : Module.finrank (ZMod 2) (Fin N' → ZMod 2) = N' := by simp
  rwa [hW, hU] at hcomap

/-- **Shortening a block code.** Given a code of length `N' ≥ N` and constants `r' , s'`
satisfying the stated arithmetic relations (`r' N ≤ r N' - (N' - N)`, `s N' ≤ s' N`), the
shortened code at length `N` is again a block code, with the *same* relative distance
parameter `Δ`. -/
def BlockCode.shorten (B : BlockCode r Δ s (Fin N')) (h : N ≤ N') (hΔ : 0 ≤ Δ)
    {r' : ℝ} {s' : ℕ} (hr' : r' * N ≤ r * N' - ((N' : ℝ) - N)) (hs' : s * N' ≤ s' * N) :
    BlockCode r' Δ s' (Fin N) where
  numChecks := B.numChecks
  parityCheck := B.parityCheck.submatrix id (Fin.castLE h)
  sparse := by
    classical
    have hsub : (Finset.univ.filter fun p : Fin B.numChecks × Fin N =>
        B.parityCheck.submatrix id (Fin.castLE h) p.1 p.2 ≠ 0).card ≤
        (Finset.univ.filter fun p : Fin B.numChecks × Fin N' =>
          B.parityCheck p.1 p.2 ≠ 0).card := by
      refine Finset.card_le_card_of_injOn (fun p => (p.1, Fin.castLE h p.2)) ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, Finset.coe_filter, Set.mem_ofPred_eq,
          Finset.mem_univ, true_and, Matrix.submatrix_apply, id_eq] at hp ⊢
        exact (Finset.mem_filter.mp hp).2
      · intro p _ q _ hpq
        have hpq' : (p.1, Fin.castLE h p.2) = (q.1, Fin.castLE h q.2) := hpq
        rw [Prod.mk.injEq] at hpq'
        exact Prod.ext hpq'.1 (castLE_injective h hpq'.2)
    have hB := B.sparse
    simp only [Fintype.card_fin] at hB ⊢
    exact le_trans (le_trans hsub hB) hs'
  rate_ge := by
    have hfr := finrank_ker_submatrix_castLE_ge h B.parityCheck
    have hle : Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin B.parityCheck)) ≤ N' := by
      have := Submodule.finrank_le (LinearMap.ker (Matrix.mulVecLin B.parityCheck))
      simpa using this
    have hB := B.rate_ge
    simp only [Fintype.card_fin] at hB ⊢
    set K := Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin B.parityCheck)) with hK
    set L := Module.finrank (ZMod 2)
      (LinearMap.ker (Matrix.mulVecLin (B.parityCheck.submatrix id (Fin.castLE h)))) with hL
    have hcast : (N : ℝ) ≤ (L : ℝ) + ((N' : ℝ) - (K : ℝ)) := by
      have h1 : N ≤ L + (N' - K) := hfr
      have h2 : ((N' - K : ℕ) : ℝ) = (N' : ℝ) - (K : ℝ) := by
        have : (K : ℝ) ≤ (N' : ℝ) := by exact_mod_cast hle
        push_cast [Nat.cast_sub hle]
        ring
      have h3 : (N : ℝ) ≤ (L : ℝ) + ((N' - K : ℕ) : ℝ) := by exact_mod_cast h1
      rw [h2] at h3
      exact h3
    linarith
  dist_ge := by
    intro z hz hzne
    have hmem : extendLE (N := N) (N' := N') z ∈
        LinearMap.ker (Matrix.mulVecLin B.parityCheck) := by
      rw [ker_submatrix_castLE h B.parityCheck] at hz
      exact hz
    have hne : extendLE (N := N) (N' := N') z ≠ 0 := fun hcon =>
      hzne (extendLE_injective h (by rw [hcon, map_zero]))
    have hB := B.dist_ge (extendLE (N := N) (N' := N') z) hmem hne
    rw [hammingWeight_extendLE h z] at hB
    simp only [Fintype.card_fin] at hB ⊢
    have hNN' : (N : ℝ) ≤ (N' : ℝ) := by exact_mod_cast h
    nlinarith [hB, hΔ, hNN']

end Shorten

/-! ## The Tanner instantiation

The three main theorems of `PCP.DinurReingold.Codes.Tanner`, combined into a single
`BlockCode` on the graph's edge type. Nothing new is proved here: this is exactly
`card_nonzero_globalParityCheck_le` + `finrank_tannerCode_ge` + `tannerCode_distance_ge`,
with the handshake identity `|V|·D = 2|E|` used to convert the per-vertex bounds into
per-edge (i.e. per-block-length) ones. -/

section Tanner

open TannerCode

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {D : ℕ}

/-- **The Tanner code as a block code.** For a `D`-regular graph `G` with a spectral witness
at normalized bound `θ`, and a local code `S ≤ 𝔽₂^D` of relative minimum distance `≥ δ > θ`,
the Tanner code `C(G,S)` is a block code at length `|E|` with

* sparsity constant `2·(D - dim S)`,
* rate `(2·dim S - D)/D` (positive exactly when the local code's rate exceeds `1/2`),
* relative distance `((δ-θ)/(1-θ))²`. -/
theorem nonempty_blockCode_of_tanner {θ δ : ℝ} (G : RegularGraph V E D)
    (S : Submodule (ZMod 2) (Fin D → ZMod 2)) (W : SpectralWitness G θ)
    (hD : 0 < D) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hδ1 : δ ≤ 1) (hθδ : θ < δ)
    (hSdist : ∀ z ∈ S, z ≠ 0 → δ * D ≤ (hammingWeight z : ℝ)) :
    Nonempty (BlockCode ((2 * (Module.finrank (ZMod 2) S : ℝ) - D) / D)
      (((δ - θ) / (1 - θ)) ^ 2) (2 * (D - Module.finrank (ZMod 2) S)) E) := by
  classical
  obtain ⟨Hloc, hHloc⟩ := exists_localParityCheck S
  have hker : LinearMap.ker (Matrix.mulVecLin (globalParityCheck G Hloc)) = tannerCode G S :=
    (tannerCode_eq_ker_globalParityCheck G S Hloc hHloc).symm
  have hhand : Fintype.card V * D = 2 * Fintype.card E := RegularGraph.card_mul_eq_two_mul_card G
  have hDposR : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨BlockCode.ofMatrix (globalParityCheck G Hloc) ?_ ?_ ?_⟩
  · -- Sparsity: `D · (|V| · k) = (|V| · D) · k = 2|E| · k`.
    have hbase := card_nonzero_globalParityCheck_le G Hloc
    have harith : ∀ k : ℕ, D * (Fintype.card V * k) = 2 * k * Fintype.card E := by
      intro k
      calc D * (Fintype.card V * k) = (Fintype.card V * D) * k := by ring
        _ = (2 * Fintype.card E) * k := by rw [hhand]
        _ = 2 * k * Fintype.card E := by ring
    exact le_trans hbase (le_of_eq (harith _))
  · -- Rate.
    rw [hker]
    have hbase := finrank_tannerCode_ge G S
    have hKS : Module.finrank (ZMod 2) S ≤ D := by
      have h := Submodule.finrank_le S
      simpa using h
    set KS := Module.finrank (ZMod 2) S with hKS'
    set F := Module.finrank (ZMod 2) (tannerCode G S) with hF
    set n := Fintype.card V with hn
    set N := Fintype.card E with hN
    have hbaseR : (N : ℝ) ≤ (F : ℝ) + (n : ℝ) * ((D : ℝ) - (KS : ℝ)) := by
      have h1 : (N : ℝ) ≤ (F : ℝ) + ((n * (D - KS) : ℕ) : ℝ) := by exact_mod_cast hbase
      have h2 : ((n * (D - KS) : ℕ) : ℝ) = (n : ℝ) * ((D : ℝ) - (KS : ℝ)) := by
        push_cast [Nat.cast_sub hKS]
        ring
      rwa [h2] at h1
    have hhandR : (n : ℝ) * (D : ℝ) = 2 * (N : ℝ) := by exact_mod_cast hhand
    have h1 : (n : ℝ) * (KS : ℝ) ≤ (F : ℝ) + (N : ℝ) := by nlinarith [hbaseR, hhandR]
    have hprod : (n : ℝ) * (KS : ℝ) * (D : ℝ) = 2 * (N : ℝ) * (KS : ℝ) := by
      calc (n : ℝ) * (KS : ℝ) * (D : ℝ) = ((n : ℝ) * (D : ℝ)) * (KS : ℝ) := by ring
        _ = 2 * (N : ℝ) * (KS : ℝ) := by rw [hhandR]
    rw [div_mul_eq_mul_div, div_le_iff₀ hDposR]
    nlinarith [mul_le_mul_of_nonneg_right h1 hDposR.le, hprod]
  · -- Distance.
    intro z hz hzne
    rw [hker] at hz
    have hSdist' : ∀ w ∈ S, w ≠ 0 → δ * D ≤ (weight w : ℝ) := hSdist
    exact tannerCode_distance_ge G hD hθ0 hθ1 hδ1 hθδ W S hSdist' hz hzne

end Tanner

/-! ## The expanders -/

/-- A `D`-regular graph on exactly `n` vertices together with a spectral witness at
normalized second-eigenvalue bound `θ`: the hypotheses of `TannerCode.tannerCode_distance_ge`,
collected in a structure so that they can be quantified over `n` (the vertex and edge types vary
with `n`). -/
structure ExpanderGraphAt (D : ℕ) (θ : ℝ) (n : ℕ) where
  /-- The vertex type. -/
  V : Type
  /-- The edge index type. -/
  E : Type
  [fintypeV : Fintype V]
  [fintypeE : Fintype E]
  [decEqV : DecidableEq V]
  [decEqE : DecidableEq E]
  /-- The `D`-regular graph itself. -/
  graph : TannerCode.RegularGraph V E D
  /-- It has exactly `n` vertices. -/
  card_V : Fintype.card V = n
  /-- Its normalized spectral bound is `θ`. -/
  witness : TannerCode.SpectralWitness graph θ

attribute [instance] ExpanderGraphAt.fintypeV ExpanderGraphAt.fintypeE
  ExpanderGraphAt.decEqV ExpanderGraphAt.decEqE

/-! ### Asymptotic size density

The Tanner construction produces a code at block length `N' = D·n/2` for each vertex count `n`
at which an expander is available, whereas `SparseParityCheckCodeFamily` needs one at *every* block
length `N`.
`BlockCode.shorten` closes the gap, but at a price: shortening a length-`N'` code down to
length `N` destroys **one dimension per deleted coordinate**, so the shortened rate is only
`(r·N' - (N' - N))/N`. For that to stay bounded below by a positive constant (say `r/2`) one
needs

  `N' - N ≤ (r/2)·N`,

which is a **multiplicative** condition on the gap, not an additive one. Consequently:

* requiring a graph at *every* vertex count `n ≥ n₀` is far stronger than necessary — only a
  sparse-but-dense-enough set of sizes is used; but
* a merely *bounded ratio* between consecutive available sizes is **not** sufficient either.
  For instance a bound `N_{m+1}/N_m ≤ 9/4` is by itself useless here: `r` can be small, and a
  ratio of `9/4` then makes the shortened rate negative.

What is needed, and what `DenseSizes` records, is a set of available sizes whose *ratio
tends to `1`*. The MGG-lift family `N_m = 5m²` qualifies, since `N_{m+1}/N_m = (1+1/m)² → 1`
(equivalently: its additive gap `5(2m+1) = O(√N_m)` is `o(N_m)`); this is
`denseSizes_five_mul_sq` below. -/

/-- **Asymptotic size density.** The sizes satisfying `P` are dense when, for every ratio
`1 + ε > 1`, every sufficiently large `n` has an admissible size in `[n, (1+ε)·n]`.

This is exactly the granularity `BlockCode.shorten` can absorb; see the section docstring
above for why a merely bounded ratio would *not* do. -/
def DenseSizes (P : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ n' : ℕ, n ≤ n' ∧ (n' : ℝ) ≤ (1 + ε) * n ∧ P n'

theorem DenseSizes.mono {P Q : ℕ → Prop} (h : DenseSizes P) (hPQ : ∀ n, P n → Q n) :
    DenseSizes Q := by
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := h ε hε
  exact ⟨n₀, fun n hn => by
    obtain ⟨n', h1, h2, h3⟩ := hn₀ n hn
    exact ⟨n', h1, h2, hPQ n' h3⟩⟩

/-- The one arithmetic step behind `denseSizes_five_mul_sq`: if `k ≥ 1` and `ε·k ≥ 3`, then
`(k+1)² ≤ (1+ε)·k²`, i.e. consecutive squares are within a factor `1+ε` once `k ≥ 3/ε`. -/
theorem succ_sq_le_of_three_le_mul {ε k : ℝ} (hk : 1 ≤ k) (hεk : 3 ≤ ε * k) :
    (k + 1) ^ 2 ≤ (1 + ε) * k ^ 2 := by
  nlinarith [mul_le_mul_of_nonneg_right hεk (by linarith : (0:ℝ) ≤ k)]

/-- **Dense sizes of the form `c·m²`.** For every `c ≥ 1`, the set `{c·m² : m ≥ 2}`
satisfies `DenseSizes`, because `c(m+1)²/(c m²) = (1+1/m)² → 1`. This is the general form of
the vertex-count density used twice below: at `c = 5` for the raw MGG lift, and at
`c = 5·q` for its fiber-separated power over a field with `q` elements. -/
theorem denseSizes_const_mul_sq {c : ℕ} (hc : 0 < c) :
    DenseSizes (fun n => ∃ m : ℕ, 2 ≤ m ∧ n = c * m ^ 2) := by
  classical
  intro ε hε
  obtain ⟨M, hM3, hMε⟩ : ∃ M : ℕ, 3 ≤ M ∧ (3 : ℝ) / ε ≤ (M : ℝ) := by
    refine ⟨max 3 ⌈(3 : ℝ) / ε⌉₊, le_max_left _ _, le_trans (Nat.le_ceil _) ?_⟩
    exact_mod_cast le_max_right 3 ⌈(3 : ℝ) / ε⌉₊
  refine ⟨c * (M + 1) ^ 2, fun n hn => ?_⟩
  have hex : ∃ m : ℕ, n ≤ c * m ^ 2 :=
    ⟨n, le_trans (Nat.le_self_pow two_ne_zero n) (Nat.le_mul_of_pos_left _ hc)⟩
  have hm : n ≤ c * Nat.find hex ^ 2 := Nat.find_spec hex
  have hMm : M + 1 ≤ Nat.find hex := by
    by_contra hcon
    push Not at hcon
    have hsq : Nat.find hex ^ 2 < (M + 1) ^ 2 :=
      Nat.pow_lt_pow_left (by omega) (by norm_num)
    have hlt : c * Nat.find hex ^ 2 < c * (M + 1) ^ 2 := by
      exact Nat.mul_lt_mul_of_pos_left hsq hc
    exact absurd (le_trans hn hm) (not_le.mpr hlt)
  have hmin : ¬ (n ≤ c * (Nat.find hex - 1) ^ 2) := Nat.find_min hex (by omega)
  refine ⟨c * Nat.find hex ^ 2, hm, ?_, ⟨Nat.find hex, by omega, rfl⟩⟩
  -- The real-number estimate, with `k = m - 1`.
  set m : ℕ := Nat.find hex with hm_def
  have hk1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
    have : 1 ≤ m - 1 := by omega
    exact_mod_cast this
  have hkM : (M : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
    have : M ≤ m - 1 := by omega
    exact_mod_cast this
  have hεk : 3 ≤ ε * ((m - 1 : ℕ) : ℝ) := by
    have h1 : (3 : ℝ) / ε ≤ ((m - 1 : ℕ) : ℝ) := le_trans hMε hkM
    rw [div_le_iff₀ hε] at h1
    linarith
  have hcast : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
    have : m - 1 + 1 = m := by omega
    exact_mod_cast (congrArg (fun x : ℕ => (x : ℝ)) this).symm
  have hstep : ((m : ℝ)) ^ 2 ≤ (1 + ε) * ((m - 1 : ℕ) : ℝ) ^ 2 := by
    rw [hcast]
    exact succ_sq_le_of_three_le_mul hk1 hεk
  have hlow : (c : ℝ) * ((m - 1 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by
    have : c * (m - 1) ^ 2 ≤ n := le_of_lt (not_le.mp hmin)
    exact_mod_cast this
  have hcR : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg _
  push_cast
  calc (c : ℝ) * (m : ℝ) ^ 2 ≤ (c : ℝ) * ((1 + ε) * ((m - 1 : ℕ) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hstep hcR
    _ = (1 + ε) * ((c : ℝ) * ((m - 1 : ℕ) : ℝ) ^ 2) := by ring
    _ ≤ (1 + ε) * (n : ℝ) := mul_le_mul_of_nonneg_left hlow (by linarith)

/-- **The MGG-lift sizes are dense.** `{5m² : m ≥ 2}` — the vertex counts of the graphs
of `PCP.DinurReingold.MGG.Lift`, satisfies `DenseSizes`, because
`5(m+1)²/(5m²) = (1+1/m)² → 1`. -/
theorem denseSizes_five_mul_sq :
    DenseSizes (fun n => ∃ m : ℕ, 2 ≤ m ∧ n = 5 * m ^ 2) :=
  denseSizes_const_mul_sq (by norm_num)

/-! ### The base expanders: the `ZMod 5`-lift of Margulis–Gabber–Galil

`PCP.DinurReingold.MGG.Lift` builds, for every `m ≥ 2`, a **simple, loop-free,
exactly `8`-regular** graph `G̃_m` on `5m²` vertices (`MGGLift.liftGraph`,
`MGGLift.liftGraph_no_parallel`, `MGGLift.card_LVtx`) and proves its spectral bound
`|⟨f, Ãf⟩| ≤ 5√2·‖f‖²` on mean-zero vectors (`MGGLift.liftGraph_spectral_bound`), i.e. the
normalized bound `θ ≤ 5√2/8`. -/

/-- The normalized spectral bound `5√2/8 ≈ 0.884` of the MGG lift. -/
def mggTheta : ℝ := 5 * Real.sqrt 2 / 8

theorem mggTheta_nonneg : 0 ≤ mggTheta := by
  have := Real.sqrt_nonneg 2
  unfold mggTheta
  linarith

theorem mggTheta_lt_one : mggTheta < 1 := by
  have h : Real.sqrt 2 < 1.5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold mggTheta
  linarith

/-! ### Generic: from a real numerical-radius bound to a `TannerCode.SpectralWitness`

Both graph families used in this file (the MGG/`ZMod 5` lift and its fiber-separated power)
arrive with their spectral information in *numerical-radius* form — a bound
`|⟨f, Af⟩| ≤ c·‖f‖²` valid on mean-zero real vectors — whereas `TannerCode.SpectralWitness`
wants the *eigenvalue-list* form.  This section performs that translation once and for all,
for an arbitrary `RegularGraph`.

The key point (and the reason no connectivity/Perron–Frobenius input is needed) is that as
soon as `c < D` the numerical-radius bound *by itself* forces the top eigenvalue `D` to be
simple: a mean-zero `D`-eigenvector would violate it.  Hence the eigenbasis member at a top
index is `±(√|V|)⁻¹ • 𝟙`, and every other eigenbasis member — being orthogonal to it — is
mean-zero, so its eigenvalue is a Rayleigh quotient bounded by `c`. -/

section GenericWitness

open scoped Matrix RealInnerProductSpace

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {D : ℕ}

/-- **Simplicity of the top eigenvalue, from a numerical-radius bound alone.**  If the
quadratic form of the adjacency matrix is bounded by `c < D` on mean-zero vectors, then every
`D`-eigenvector is constant. -/
theorem eigen_top_const_of_quadForm (G : TannerCode.RegularGraph V E D) {c : ℝ} (hc : c < D)
    (hbound : ∀ f : V → ℝ, (∑ v : V, f v = 0) →
      |∑ v : V, f v * (G.toConstraintGraph.adjCountMatrix *ᵥ f) v| ≤ c * ∑ v : V, f v ^ 2)
    {x : V → ℝ} (hx : G.toConstraintGraph.adjCountMatrix *ᵥ x = (D : ℝ) • x) (u v : V) :
    x u = x v := by
  classical
  have : Nonempty V := ⟨u⟩
  set A := G.toConstraintGraph.adjCountMatrix with hA
  have hnpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have : 0 < Fintype.card V := Fintype.card_pos
    exact_mod_cast this
  set k : ℝ := (∑ w : V, x w) / (Fintype.card V : ℝ) with hk
  set y : V → ℝ := fun w => x w - k with hy
  have hysum : ∑ w : V, y w = 0 := by
    simp only [hy, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
    field_simp
    ring
  have hall : A *ᵥ (fun _ : V => (1 : ℝ)) = fun _ : V => ((D : ℕ) : ℝ) :=
    PCP.Dinur.ConstraintGraph.allOnes_eigen _ D (TannerCode.RegularGraph.isRegularWithLoops _)
  have hyeig : A *ᵥ y = (D : ℝ) • y := by
    have hydef : y = x - k • (fun _ : V => (1 : ℝ)) := by
      funext w; simp [hy]
    rw [hydef, Matrix.mulVec_sub, Matrix.mulVec_smul, hx, hall]
    funext w
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hquad : ∑ w : V, y w * (A *ᵥ y) w = (D : ℝ) * ∑ w : V, y w ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hyeig]
    simp [sq]
    ring
  have hbnd := hbound y hysum
  rw [hquad] at hbnd
  have hsqnn : 0 ≤ ∑ w : V, y w ^ 2 := Finset.sum_nonneg fun w _ => sq_nonneg _
  have habs : (D : ℝ) * ∑ w : V, y w ^ 2 ≤ c * ∑ w : V, y w ^ 2 :=
    le_trans (le_abs_self _) hbnd
  have hzero : ∑ w : V, y w ^ 2 = 0 := by nlinarith [hsqnn]
  have hyw : ∀ w : V, y w = 0 := by
    intro w
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => sq_nonneg (y w))).mp hzero w
      (Finset.mem_univ w)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  have hxu : x u = k := by have := hyw u; simp only [hy] at this; linarith
  have hxv : x v = k := by have := hyw v; simp only [hy] at this; linarith
  rw [hxu, hxv]

/-- **The generic numerical-radius → `SpectralWitness` upgrade.**  A `D`-regular graph whose
adjacency quadratic form is bounded by `θ·D < D` on mean-zero real vectors carries a
`TannerCode.SpectralWitness` at normalized bound `θ`. -/
theorem nonempty_spectralWitness_of_quadForm [Nonempty V] (G : TannerCode.RegularGraph V E D)
    {θ : ℝ} (hθ : θ * D < D)
    (hbound : ∀ f : V → ℝ, (∑ v : V, f v = 0) →
      |∑ v : V, f v * (G.toConstraintGraph.adjCountMatrix *ᵥ f) v| ≤ (θ * D) * ∑ v : V, f v ^ 2) :
    Nonempty (TannerCode.SpectralWitness G θ) := by
  classical
  set Gc := G.toConstraintGraph with hGc
  set hA := Gc.isHermitian_adjCountMatrix with hAdef
  set b := hA.eigenvectorBasis with hbdef
  have hreg : Gc.IsRegularWithLoops D := TannerCode.RegularGraph.isRegularWithLoops _
  obtain ⟨i₀, hval, -⟩ := PCP.Dinur.ConstraintGraph.exists_top_index_eq_degree hreg
  have heig : Gc.adjCountMatrix *ᵥ (b i₀).ofLp = (D : ℝ) • (b i₀).ofLp := by
    have h := hA.mulVec_eigenvectorBasis i₀
    rw [show hA.eigenvalues i₀ = Gc.eigenvalues i₀ from rfl, hval] at h
    simpa using h
  obtain ⟨c, hc⟩ : ∃ c : ℝ, (b i₀ : EuclideanSpace ℝ V) =
      c • PCP.Dinur.ConstraintGraph.indicatorVec (Finset.univ : Finset V) := by
    refine ⟨(b i₀ : EuclideanSpace ℝ V) (Classical.arbitrary V), ?_⟩
    exact PCP.Dinur.ConstraintGraph.eq_smul_indicatorVec_univ_of_const _ _
      (fun i => eigen_top_const_of_quadForm G hθ hbound heig i (Classical.arbitrary V))
  have hcsign := PCP.Dinur.ConstraintGraph.scale_eq_or_eq_neg_of_eigenvectorBasis_eq_smul
    (G := Gc) i₀ c hc
  have hcne : c ≠ 0 := by
    have hpos : (0 : ℝ) < Real.sqrt (Fintype.card V) := by
      apply Real.sqrt_pos.mpr
      exact_mod_cast Fintype.card_pos
    rcases hcsign with h | h <;> rw [h]
    · exact inv_ne_zero (ne_of_gt hpos)
    · exact neg_ne_zero.mpr (inv_ne_zero (ne_of_gt hpos))
  have hinner1 : ∀ i : V, ⟪(b i : EuclideanSpace ℝ V),
      PCP.Dinur.ConstraintGraph.indicatorVec (Finset.univ : Finset V)⟫ =
      ∑ v : V, (b i : EuclideanSpace ℝ V) v := by
    intro i
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [PCP.Dinur.ConstraintGraph.indicatorVec_apply]
    simp
  have hmean : ∀ i : V, i ≠ i₀ → ∑ v : V, (b i : EuclideanSpace ℝ V) v = 0 := by
    intro i hi
    have horth : ⟪(b i : EuclideanSpace ℝ V), (b i₀ : EuclideanSpace ℝ V)⟫ = 0 :=
      hA.eigenvectorBasis.orthonormal.2 hi
    rw [hc, real_inner_smul_right, hinner1 i] at horth
    exact (mul_eq_zero.mp horth).resolve_left hcne
  refine ⟨{ i₀ := i₀
            hi₀ := ?_
            hev₀ := hval
            hgap := ?_ }⟩
  · rcases hcsign with h | h
    · exact Or.inl (by rw [hc, h])
    · exact Or.inr (by rw [hc, h]; module)
  · intro i hi
    have heigi : Gc.adjCountMatrix *ᵥ (b i).ofLp = Gc.eigenvalues i • (b i).ofLp :=
      hA.mulVec_eigenvectorBasis i
    have hnorm : ‖(b i : EuclideanSpace ℝ V)‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
    have hsq : ∑ v : V, ((b i : EuclideanSpace ℝ V) v) ^ 2 = 1 := by
      have h : Real.sqrt (∑ v : V, ‖(b i : EuclideanSpace ℝ V) v‖ ^ 2) = 1 := by
        rw [← EuclideanSpace.norm_eq]
        exact hnorm
      have h2 : ∑ v : V, ‖(b i : EuclideanSpace ℝ V) v‖ ^ 2 = 1 := Real.sqrt_eq_one.mp h
      simpa [Real.norm_eq_abs, sq_abs] using h2
    have hquad : ∑ v : V, (b i : EuclideanSpace ℝ V) v *
        (Gc.adjCountMatrix *ᵥ (b i).ofLp) v = Gc.eigenvalues i := by
      rw [heigi]
      have : ∀ v : V, (b i : EuclideanSpace ℝ V) v * (Gc.eigenvalues i • (b i).ofLp) v =
          Gc.eigenvalues i * ((b i : EuclideanSpace ℝ V) v) ^ 2 := by
        intro v; simp [sq]; ring
      simp_rw [this]
      rw [← Finset.mul_sum, hsq, mul_one]
    have hb := hbound (b i).ofLp (hmean i hi)
    rw [hquad, hsq, mul_one] at hb
    exact hb

end GenericWitness

/-! ### Generic: from a numerical-radius bound to an *operator-norm* bound

`FiberSpectralAssembly.nrmV_baseOp_iter_le` iterates the base graph's normalized adjacency
operator `t` times, and only *operator* norms are submultiplicative; the graph families of this
file, however, arrive with their spectral information in *numerical-radius* form
`|⟨f, Af⟩| ≤ c·‖f‖²` on the mean-zero subspace.  For a symmetric matrix the two agree, and the
elementary polarization argument below proves exactly that, with **no** appeal to the spectral
theorem:

* `A` preserves the mean-zero subspace (row sums are constant, by regularity), so `g := Af` is
  again mean-zero and the numerical-radius bound may be applied to `f ± s·g` for every `s`;
* subtracting the two instances kills the diagonal terms and leaves `4s‖g‖² ≤ 2c(‖f‖² + s²‖g‖²)`,
  since `⟨f, Ag⟩ = ⟨g, Af⟩ = ‖g‖²` by symmetry;
* the choice `s = 1/c` (the minimizer of the right-hand side) collapses this to `‖g‖² ≤ c²‖f‖²`.

Everything is stated for a bare `Matrix V V ℝ`, so it applies verbatim to both graph families. -/

section OperatorNorm

open scoped Matrix

variable {V : Type*} [Fintype V]

/-- `mulVec` is linear in the vector, pointwise. -/
theorem mulVec_add_smul (A : Matrix V V ℝ) (f g : V → ℝ) (s : ℝ) (v : V) :
    (A *ᵥ (fun w => f w + s * g w)) v = (A *ᵥ f) v + s * (A *ᵥ g) v := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ => by ring

/-- The bilinear form of a **symmetric** matrix is symmetric. -/
theorem sum_mul_mulVec_comm {A : Matrix V V ℝ} (hA : A.IsSymm) (f g : V → ℝ) :
    ∑ v : V, f v * (A *ᵥ g) v = ∑ v : V, g v * (A *ᵥ f) v := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show A b a = A a b from congrFun (congrFun hA a) b]
  ring

/-- Expansion of the quadratic form at `f + s·g`. -/
theorem quadForm_comb (A : Matrix V V ℝ) (f g : V → ℝ) (s : ℝ) :
    ∑ v : V, (f v + s * g v) * (A *ᵥ (fun w => f w + s * g w)) v
      = (∑ v : V, f v * (A *ᵥ f) v) + s * (∑ v : V, f v * (A *ᵥ g) v)
        + s * (∑ v : V, g v * (A *ᵥ f) v) + s ^ 2 * ∑ v : V, g v * (A *ᵥ g) v := by
  have hpt : ∀ v : V, (f v + s * g v) * (A *ᵥ (fun w => f w + s * g w)) v
      = f v * (A *ᵥ f) v + s * (f v * (A *ᵥ g) v)
        + s * (g v * (A *ᵥ f) v) + s ^ 2 * (g v * (A *ᵥ g) v) := by
    intro v
    rw [mulVec_add_smul A f g s v]
    ring
  simp only [hpt]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Expansion of the squared norm at `f + s·g`. -/
theorem sum_sq_comb (f g : V → ℝ) (s : ℝ) :
    ∑ v : V, (f v + s * g v) ^ 2
      = (∑ v : V, f v ^ 2) + 2 * s * (∑ v : V, f v * g v) + s ^ 2 * ∑ v : V, g v ^ 2 := by
  have hpt : ∀ v : V, (f v + s * g v) ^ 2
      = f v ^ 2 + 2 * s * (f v * g v) + s ^ 2 * g v ^ 2 := fun v => by ring
  simp only [hpt]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- **The arithmetic core of the polarization argument.**  With `F = ‖f‖²`, `G = ‖g‖²`,
`X = ⟨f, Af⟩`, `Z = ⟨g, Ag⟩` and `s = 1/c`, the two numerical-radius instances at `f ± s·g`
force `G ≤ c²·F`. -/
theorem le_sq_mul_of_polarization {F G X Z c s : ℝ} (hc : 0 < c) (hcs : c * s = 1)
    (hp : X + s * G + s * G + s ^ 2 * Z ≤ c * (F + 2 * s * X + s ^ 2 * G))
    (hq : -(X + -s * G + -s * G + (-s) ^ 2 * Z) ≤ c * (F + 2 * -s * X + (-s) ^ 2 * G)) :
    G ≤ c ^ 2 * F := by
  have hcs2 : c * s ^ 2 = s := by
    have : c * s ^ 2 = (c * s) * s := by ring
    rw [this, hcs, one_mul]
  have hsum : 4 * s * G ≤ 2 * c * F + 2 * (c * s ^ 2) * G := by linarith
  rw [hcs2] at hsum
  have h2 : s * G ≤ c * F := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hc.le
  rw [show c * (s * G) = G from by rw [← mul_assoc, hcs, one_mul],
    show c * (c * F) = c ^ 2 * F from by ring] at h3
  exact h3

/-- A matrix with constant row sums preserves the mean-zero subspace. -/
theorem sum_mulVec_eq_zero_of_rowSum {A : Matrix V V ℝ} (hA : A.IsSymm) {D : ℝ}
    (hrow : ∀ u : V, ∑ v : V, A u v = D) (f : V → ℝ) (hf : ∑ v : V, f v = 0) :
    ∑ v : V, (A *ᵥ f) v = 0 := by
  have hkey : ∑ v : V, (A *ᵥ f) v = D * ∑ v : V, f v := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_mul, ← hrow u]
    congr 1
    exact Finset.sum_congr rfl fun v _ => congrFun (congrFun hA u) v
  rw [hkey, hf, mul_zero]

/-- **Numerical radius → operator norm, for a symmetric matrix preserving the mean-zero
subspace.**  This is the finite-dimensional spectral-theorem fact `‖A‖ = w(A)` for self-adjoint
`A`, obtained here by polarization instead (see the section docstring). -/
theorem sum_sq_mulVec_le_of_quadForm {A : Matrix V V ℝ} (hA : A.IsSymm) {c : ℝ} (hc : 0 < c)
    (hpres : ∀ f : V → ℝ, (∑ v : V, f v = 0) → ∑ v : V, (A *ᵥ f) v = 0)
    (hbound : ∀ f : V → ℝ, (∑ v : V, f v = 0) →
      |∑ v : V, f v * (A *ᵥ f) v| ≤ c * ∑ v : V, f v ^ 2)
    (f : V → ℝ) (hf : ∑ v : V, f v = 0) :
    ∑ v : V, ((A *ᵥ f) v) ^ 2 ≤ c ^ 2 * ∑ v : V, f v ^ 2 := by
  have hg0 : ∑ v : V, (A *ᵥ f) v = 0 := hpres f hf
  have hmz : ∀ σ : ℝ, ∑ v : V, (f v + σ * (A *ᵥ f) v) = 0 := by
    intro σ
    rw [Finset.sum_add_distrib, hf, ← Finset.mul_sum, hg0, mul_zero, add_zero]
  have hfg : ∑ v : V, f v * (A *ᵥ (A *ᵥ f)) v = ∑ v : V, ((A *ᵥ f) v) ^ 2 := by
    rw [sum_mul_mulVec_comm hA f (A *ᵥ f)]
    exact Finset.sum_congr rfl fun v _ => (sq _).symm
  have hgf : ∑ v : V, (A *ᵥ f) v * (A *ᵥ f) v = ∑ v : V, ((A *ᵥ f) v) ^ 2 :=
    Finset.sum_congr rfl fun v _ => (sq _).symm
  have hcs : c * (1 / c) = 1 := by field_simp
  refine le_sq_mul_of_polarization (s := 1 / c) (X := ∑ v : V, f v * (A *ᵥ f) v)
    (Z := ∑ v : V, (A *ᵥ f) v * (A *ᵥ (A *ᵥ f)) v) hc hcs ?_ ?_
  · have h := (le_abs_self _).trans (hbound _ (hmz (1 / c)))
    rw [quadForm_comb A f (A *ᵥ f) (1 / c), sum_sq_comb f (A *ᵥ f) (1 / c), hfg, hgf] at h
    exact h
  · have h := (neg_le_abs _).trans (hbound _ (hmz (-(1 / c))))
    rw [quadForm_comb A f (A *ᵥ f) (-(1 / c)), sum_sq_comb f (A *ᵥ f) (-(1 / c)), hfg, hgf] at h
    exact h

end OperatorNorm

/-! ### From the numerical-radius bound to a `TannerCode.SpectralWitness`

`MGGLift.liftGraph_spectral_bound` proves the spectral bound in *numerical-radius* form:
`‖⟨f, Ãf⟩‖ ≤ 5√2·‖f‖²` for every mean-zero `f : Ṽ_m → ℂ`, i.e. the normalized bound
`θ(G̃_m) ≤ 5√2/8 = mggTheta`.  `TannerCode.SpectralWitness` wants the same fact in
*eigenvalue-list* form.  This section performs the translation, in three steps:

1. **The adjacency operator** (`liftGraph_mulVec`): the `ConstraintGraph` adjacency matrix of
   `MGGLift.liftGraph` acts as the neighbour sum `f ↦ (u ↦ ∑ i : Fin 8, f (nbr i u))`, which
   is `MGGLift.LAop`.  This is bookkeeping: each edge index `(v, i) : Ṽ_m × Fin 4`
   contributes the pair `(v, nbr (posLbl i) v)`, and `adjCount` symmetrises, which recovers
   the four *negative* generators through the label involution `lbl`.
2. **Real form** (`liftGraph_quadForm_bound`): the bound transported from `ℂ` to `ℝ` by
   complexifying a real vector.
3. **Min–max** (`liftGraph_eigen_top_const`, `nonempty_spectralWitness_liftGraph`): because
   `5√2 < 8`, *no* mean-zero vector can be an `8`-eigenvector, so the `8`-eigenspace is
   spanned by the all-ones vector.  Hence the eigenbasis member at a top index is
   `±(√|V|)⁻¹ • 𝟙` (with an unspecified sign), and every other
   eigenbasis member — being orthogonal to it — is mean-zero, so its eigenvalue is a Rayleigh
   quotient bounded by `5√2 = mggTheta · 8`.

Note that **no connectivity hypothesis is needed**: the simplicity of the top eigenvalue is
extracted from the spectral bound itself (`8 > 5√2`), not from a Perron–Frobenius argument.
-/

section MGGWitness

open MGGLift
open scoped Matrix RealInnerProductSpace

variable {m : ℕ} [NeZero m]

/-- The `ConstraintGraph` edge multiset of the lift: one ordered pair
`(v, nbr (posLbl i) v)` per edge index `(v, i)`. -/
theorem underlyingMultiset_liftGraph :
    PCP.Dinur.ConstraintGraph.underlyingMultiset
        (MGGLift.liftGraph (m := m)).toConstraintGraph =
      (Finset.univ : Finset (LVtx m × Fin 4)).val.map
        (fun e => (e.1, nbr (posLbl e.2) e.1)) :=
  TannerCode.RegularGraph.underlyingMultiset_toConstraintGraph _

omit [NeZero m] in
/-- Adjacency of the lift is symmetric along the label involution:
`nbr i v = u ↔ nbr (lbl i) u = v`. -/
theorem nbr_eq_comm (i : Fin 8) (u v : LVtx m) : nbr i v = u ↔ nbr (lbl i) u = v := by
  constructor
  · rintro rfl
    exact nbr_lbl_nbr i v
  · rintro rfl
    have h := nbr_lbl_nbr (lbl i) u
    rwa [lbl_lbl] at h

/-- The oriented edge multiplicity of the lift: the number of *positive* generators
carrying `u` to `v`. -/
theorem count_underlyingMultiset_liftGraph (u v : LVtx m) :
    Multiset.count (u, v)
        (PCP.Dinur.ConstraintGraph.underlyingMultiset
          (MGGLift.liftGraph (m := m)).toConstraintGraph) =
      (Finset.univ.filter (fun j : Fin 4 => nbr (posLbl j) u = v)).card := by
  classical
  rw [underlyingMultiset_liftGraph, Multiset.count_map]
  show (Finset.univ.filter
      (fun e : LVtx m × Fin 4 => (u, v) = (e.1, nbr (posLbl e.2) e.1))).card = _
  refine Finset.card_bij' (fun e _ => (e : LVtx m × Fin 4).2) (fun j _ => (u, j)) ?_ ?_ ?_ ?_
  · rintro ⟨w, j⟩ hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨h1, h2⟩ := hw
    subst h1
    exact h2.symm
  · rintro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, true_and]
    exact hj.symm
  · rintro ⟨w, j⟩ hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hw
    rw [hw.1]
  · intro j _
    rfl

/-- Summing a real function against the fibre counts of a map is the same as summing it
along the map: `∑_v #{j : g j = v} · f v = ∑_j f (g j)`. -/
theorem sum_card_fiber_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) (f : β → ℝ) :
    ∑ v : β, ((Finset.univ.filter (fun j : α => g j = v)).card : ℝ) * f v =
      ∑ j : α, f (g j) := by
  classical
  have hcard : ∀ v : β, ((Finset.univ.filter (fun j : α => g j = v)).card : ℝ) =
      ∑ j : α, (if g j = v then (1 : ℝ) else 0) := by
    intro v
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by split <;> simp
  simp_rw [hcard, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- **The adjacency operator of the lift.**  The adjacency matrix of
`liftGraph.toConstraintGraph` acts on
real vectors as the neighbour sum over the eight generators. -/
theorem liftGraph_mulVec (f : LVtx m → ℝ) (u : LVtx m) :
    ((MGGLift.liftGraph (m := m)).toConstraintGraph.adjCountMatrix *ᵥ f) u =
      ∑ i : Fin 8, f (nbr i u) := by
  classical
  have hsplit : ∀ F : Fin 8 → ℝ,
      ∑ i : Fin 8, F i = ∑ j : Fin 4, F (posLbl j) + ∑ j : Fin 4, F (lbl (posLbl j)) := by
    intro F
    have h0 : posLbl 0 = 0 := by decide
    have h1 : posLbl 1 = 1 := by decide
    have h2 : posLbl 2 = 4 := by decide
    have h3 : posLbl 3 = 5 := by decide
    have g0 : lbl (posLbl 0) = 2 := by decide
    have g1 : lbl (posLbl 1) = 3 := by decide
    have g2 : lbl (posLbl 2) = 6 := by decide
    have g3 : lbl (posLbl 3) = 7 := by decide
    rw [Fin.sum_univ_eight, Fin.sum_univ_four, Fin.sum_univ_four, g0, g1, g2, g3,
      h0, h1, h2, h3]
    ring
  have hentry : ∀ v : LVtx m,
      ((MGGLift.liftGraph (m := m)).toConstraintGraph.adjCountMatrix u v) =
        ((Finset.univ.filter (fun j : Fin 4 => nbr (posLbl j) u = v)).card : ℝ) +
        ((Finset.univ.filter (fun j : Fin 4 => nbr (lbl (posLbl j)) u = v)).card : ℝ) := by
    intro v
    show ((_ : ℕ) : ℝ) = _
    rw [← Nat.cast_add]
    congr 1
    rw [show (MGGLift.liftGraph (m := m)).toConstraintGraph.adjCount u v =
      Multiset.count (u, v) (PCP.Dinur.ConstraintGraph.underlyingMultiset
          (MGGLift.liftGraph (m := m)).toConstraintGraph) +
        Multiset.count (v, u) (PCP.Dinur.ConstraintGraph.underlyingMultiset
          (MGGLift.liftGraph (m := m)).toConstraintGraph) from rfl,
      count_underlyingMultiset_liftGraph, count_underlyingMultiset_liftGraph]
    congr 1
    exact congrArg Finset.card (Finset.filter_congr fun j _ => nbr_eq_comm (posLbl j) u v)
  show ∑ v : LVtx m,
      (MGGLift.liftGraph (m := m)).toConstraintGraph.adjCountMatrix u v * f v = _
  simp_rw [hentry, add_mul]
  rw [Finset.sum_add_distrib, sum_card_fiber_mul (fun j : Fin 4 => nbr (posLbl j) u) f,
    sum_card_fiber_mul (fun j : Fin 4 => nbr (lbl (posLbl j)) u) f, hsplit (fun i => f (nbr i u))]

/-- **The spectral bound in real quadratic-form shape.**  For every mean-zero real vector,
`|⟨f, Af⟩| ≤ 5√2 · ‖f‖²`, transported from `MGGLift.liftGraph_spectral_bound` by
complexification. -/
theorem liftGraph_quadForm_bound (f : LVtx m → ℝ) (hf : ∑ v : LVtx m, f v = 0) :
    |∑ v : LVtx m,
        f v * ((MGGLift.liftGraph (m := m)).toConstraintGraph.adjCountMatrix *ᵥ f) v| ≤
      5 * Real.sqrt 2 * ∑ v : LVtx m, f v ^ 2 := by
  classical
  have hFsum : ∑ v : LVtx m, ((f v : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_sum, hf, Complex.ofReal_zero]
  have hLAop : ∀ v : LVtx m, LAop (fun w => ((f w : ℝ) : ℂ)) v =
      ((∑ i : Fin 8, f (nbr i v) : ℝ) : ℂ) := by
    intro v
    simp [LAop]
  have hinn : Linn (fun w => ((f w : ℝ) : ℂ)) (LAop (fun w => ((f w : ℝ) : ℂ))) =
      ((∑ v : LVtx m, f v * ∑ i : Fin 8, f (nbr i v) : ℝ) : ℂ) := by
    simp only [Linn, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hLAop v]
    simp
  have hnrm : Lnrm2 (fun w => ((f w : ℝ) : ℂ)) = ∑ v : LVtx m, f v ^ 2 := by
    simp only [Lnrm2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hb := MGGLift.liftGraph_spectral_bound (fun w => ((f w : ℝ) : ℂ)) hFsum
  rw [hinn, hnrm, Complex.norm_real, Real.norm_eq_abs] at hb
  have hrw : ∑ v : LVtx m,
      f v * ((MGGLift.liftGraph (m := m)).toConstraintGraph.adjCountMatrix *ᵥ f) v =
      ∑ v : LVtx m, f v * ∑ i : Fin 8, f (nbr i v) :=
    Finset.sum_congr rfl fun v _ => by rw [liftGraph_mulVec f v]
  rw [hrw]
  exact hb

theorem five_sqrt_two_lt_eight : 5 * Real.sqrt 2 < 8 := by
  have h : Real.sqrt 2 < 1.5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

/-- **Simplicity of the top eigenvalue, from the spectral bound alone.**  Since `5√2 < 8`,
a mean-zero `8`-eigenvector would violate `liftGraph_quadForm_bound`; hence every
`8`-eigenvector of the lift's adjacency matrix is constant. -/
theorem liftGraph_eigen_top_const {x : LVtx m → ℝ}
    (hx : (MGGLift.liftGraph (m := m)).toConstraintGraph.adjCountMatrix *ᵥ x = (8 : ℝ) • x)
    (u v : LVtx m) : x u = x v := by
  refine eigen_top_const_of_quadForm (MGGLift.liftGraph (m := m))
    (c := 5 * Real.sqrt 2) (by exact_mod_cast five_sqrt_two_lt_eight)
    (fun f hf => liftGraph_quadForm_bound f hf) ?_ u v
  simpa using hx

/-- **The spectral witness for the MGG lift.**  Assembled from
`MGGLift.liftGraph_spectral_bound` alone: the top index comes from
`PCP.Dinur.ConstraintGraph.exists_top_index_eq_degree`, its eigenvector is `±(√|V|)⁻¹ • 𝟙`
by `liftGraph_eigen_top_const`, and every other eigenvalue is bounded by `5√2 = mggTheta·8`
because the corresponding eigenvector is orthogonal to the all-ones vector, hence mean-zero. -/
theorem nonempty_spectralWitness_liftGraph (m : ℕ) [NeZero m] :
    Nonempty (TannerCode.SpectralWitness (MGGLift.liftGraph (m := m)) mggTheta) := by
  classical
  have hθ : mggTheta * ((8 : ℕ) : ℝ) = 5 * Real.sqrt 2 := by
    unfold mggTheta; push_cast; ring
  refine nonempty_spectralWitness_of_quadForm (MGGLift.liftGraph (m := m)) ?_ ?_
  · rw [hθ]; exact_mod_cast five_sqrt_two_lt_eight
  · intro f hf
    rw [hθ]
    exact liftGraph_quadForm_bound f hf

/-- The row sums of the lift's adjacency matrix are all `8`: this is exactly its `8`-regularity
(`TannerCode.RegularGraph.isRegularWithLoops`), cast to `ℝ`. -/
theorem liftGraph_rowSum (u : LVtx m) :
    ∑ v : LVtx m, (MGGLift.liftGraph (m := m)).toConstraintGraph.adjCountMatrix u v = (8 : ℝ) := by
  have hreg : (MGGLift.liftGraph (m := m)).toConstraintGraph.IsRegularWithLoops 8 :=
    TannerCode.RegularGraph.isRegularWithLoops _
  have hcast : ∑ v : LVtx m, (MGGLift.liftGraph (m := m)).toConstraintGraph.adjCountMatrix u v
      = ((∑ v : LVtx m,
          (MGGLift.liftGraph (m := m)).toConstraintGraph.adjCount u v : ℕ) : ℝ) := by
    push_cast
    rfl
  rw [hcast, hreg u]
  norm_num

/-- **The MGG spectral bound in operator-norm form.**  `‖Af‖ ≤ 5√2·‖f‖` for mean-zero real `f`,
where `A` is the neighbour-sum operator.  Obtained from the numerical-radius bound
`liftGraph_quadForm_bound` by the generic polarization argument
`sum_sq_mulVec_le_of_quadForm`; the mean-zero subspace is preserved because the lift is
`8`-regular (`liftGraph_rowSum`). -/
theorem liftGraph_sum_sq_nbr_le (f : LVtx m → ℝ) (hf : ∑ v : LVtx m, f v = 0) :
    ∑ v : LVtx m, (∑ i : Fin 8, f (nbr i v)) ^ 2 ≤ 50 * ∑ v : LVtx m, f v ^ 2 := by
  have hsq : (5 * Real.sqrt 2) ^ 2 = 50 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hkey := sum_sq_mulVec_le_of_quadForm
    (A := (MGGLift.liftGraph (m := m)).toConstraintGraph.adjCountMatrix)
    (PCP.Dinur.ConstraintGraph.isSymm_adjCountMatrix _)
    (c := 5 * Real.sqrt 2) (by positivity)
    (fun g hg => sum_mulVec_eq_zero_of_rowSum
      (PCP.Dinur.ConstraintGraph.isSymm_adjCountMatrix _) liftGraph_rowSum g hg)
    (fun g hg => liftGraph_quadForm_bound g hg) f hf
  rw [hsq] at hkey
  calc ∑ v : LVtx m, (∑ i : Fin 8, f (nbr i v)) ^ 2
      = ∑ v : LVtx m,
          ((MGGLift.liftGraph (m := m)).toConstraintGraph.adjCountMatrix *ᵥ f) v ^ 2 :=
        Finset.sum_congr rfl fun v _ => by rw [liftGraph_mulVec f v]
    _ ≤ 50 * ∑ v : LVtx m, f v ^ 2 := hkey

end MGGWitness

/-- The MGG lift as an `ExpanderGraphAt`: a simple, loop-free `8`-regular graph on
exactly `5m²` vertices with normalized spectral bound `5√2/8`. -/
theorem nonempty_expanderGraphAt_mgg (m : ℕ) (hm : 2 ≤ m) :
    Nonempty (ExpanderGraphAt 8 mggTheta (5 * m ^ 2)) := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨W⟩ := nonempty_spectralWitness_liftGraph m
  exact ⟨{ V := MGGLift.LVtx m
           E := MGGLift.LVtx m × Fin 4
           graph := MGGLift.liftGraph
           card_V := MGGLift.card_LVtx
           witness := W }⟩

/-- **The base expanders, at the MGG bound.** A simple, loop-free `8`-regular expander at
normalized spectral bound `5√2/8`, at a dense set of vertex counts. This is the *base graph* of
the fiber-separated power built below (`denseSizes_expanderGraphAt_fiber`), and it supplies the
entire *structural* half of `exists_tannerIngredients`: existence, exact regularity,
loop-freeness, simplicity, an explicit spectral bound, and size density.  What it does *not*
give is a small enough `θ`; that is what the amplification below is for. -/
theorem mgg_denseSizes : DenseSizes (fun n => Nonempty (ExpanderGraphAt 8 mggTheta n)) := by
  refine DenseSizes.mono denseSizes_five_mul_sq ?_
  rintro n ⟨m, hm, rfl⟩
  exact nonempty_expanderGraphAt_mgg m hm

/-! ## Spectral amplification in one step: the fiber-separated power at `t = 19`

`mgg_denseSizes` supplies simple, loop-free `8`-regular graphs at normalized spectral bound
`mggTheta = 5√2/8 ≈ 0.884`, which is *far* too large for the Sipser–Spielman Tanner estimate:
that needs `θ < δ` with `δ` the relative distance of a local code of rate `> 1/2`, hence
`δ < 1/2` by Plotkin. Some amplification is unavoidable.

The naive amplification — the `t`-step walk graph `G^t` — has `θ(G^t) ≤ θ(G)^t` but is a
**multigraph**: backtracking walks give loops, and distinct walks repeat endpoint pairs. That
destroys `RegularGraph.fst_ne_snd`, which the double counting in
`TannerCode.tannerCode_distance_ge` uses.

`PCP.DinurReingold.FiberPower.Basic` repairs this in one step (no iteration), by
attaching a *fiber*: for an **odd** `t`, the words `w ∈ S^t` are matched equivariantly with
the multiplicative cosets `C_w ⊆ F_q^×` of the subgroup of order `d = (q-1)/8^t`, and one
puts

  `(v, a) ~ (U_w v, a + h)` for `w ∈ S^t`, `h ∈ C_w`.

Every increment `h` is nonzero (no loops) and the cosets partition `F_q \ {0}` (no parallel
edges, and exactly `q - 1` neighbours). Odd `t` is what makes `w ↦ w⁻¹` fixed-point free
(`FiberSeparatedPower.wordInv_ne_self`), and odd `d` is what makes `C ↦ -C` fixed-point free.
The spectrum splits over the additive characters of `F_q`
(`FiberSpectralAssembly.fiberGraph_spectral_bound`): the trivial character contributes
`d·θ(G)^t`, and each nontrivial one a Gauss sum of size `≤ (1 + (K-1)√q)/K`
(`PCP.DinurReingold.norm_sum_unitsCoset_le`), which is negligible against `d ≈ q/K`.

Concretely this file takes `t = 19` and `q = 3^(2^55)` (the field supplied by
`FiberFieldChoice.exists_field_with_valuation`, for which `8^19 = 2^57` divides `q - 1` with
odd quotient), giving normalized bound `mggTheta^19 < 0.096` (`FiberFieldChoice.theta0_pow19_lt`)
at degree `q - 1`. -/

section FiberPower

open FiberSeparatedPower FiberSpectralAssembly MGGLift
open scoped Matrix

set_option maxSynthPendingDepth 3

/-- `DecidableEq` on the oriented-edge type of a simple graph.  Registered as a local instance
because ordinary instance search does not find `Subtype.instDecidableEq` through the
`FiberSeparatedPower.OrientedEdges` abbreviation here (the vertex type's own `DecidableEq` is
the classical one attached to `GaloisField`). -/
local instance instDecidableEqOrientedEdges {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] : DecidableEq (OrientedEdges G) :=
  Subtype.instDecidableEq


/-- The (odd) word length of the fiber-separated power. Oddness is essential: it is what makes
the word involution `w ↦ w⁻¹` fixed-point free (`FiberSeparatedPower.wordInv_ne_self`). -/
def fiberT : ℕ := 19

/-- The number of length-`t` words in the eight MGG generators: `K = 8^19 = 2^57`. -/
def fiberK : ℕ := 8 ^ fiberT

/-- The Galois-field exponent `a = 2^(3t-2) = 2^55` of `FiberFieldChoice`. -/
opaque fiberExp : ℕ := 2 ^ 55

/-- The fiber: the additive group of the Galois field with `q = 3^(2^55)` elements. -/
abbrev FiberFib : Type := FiberNegPartition.Fib fiberT

/-- The field size, defined as the finite field's cardinality so that the numeral
`3 ^ (2 ^ 55)` is never evaluated. -/
def fiberQ : ℕ := Fintype.card FiberFib

attribute [irreducible] fiberT fiberQ

theorem galoisExp_fiberT : FiberNegPartition.galoisExp fiberT = fiberExp := by
  native_decide

theorem fiberCard_eq_pow : Fintype.card FiberFib = 3 ^ fiberExp := by
  calc
    Fintype.card FiberFib = 3 ^ FiberNegPartition.galoisExp fiberT :=
      FiberNegPartition.card_Fib fiberT
    _ = 3 ^ fiberExp := congrArg (fun e : ℕ => 3 ^ e) galoisExp_fiberT

theorem card_FiberFib : Fintype.card FiberFib = fiberQ := by
  unfold fiberQ
  rfl

theorem fiberQ_pos : 0 < fiberQ := by
  rw [← card_FiberFib]
  exact Fintype.card_pos

theorem fiberT_odd : Odd fiberT := by
  refine ⟨9, ?_⟩
  norm_num [fiberT]

theorem fiberK_eq_two_pow : fiberK = 2 ^ (3 * fiberT) := by
  unfold fiberK fiberT
  rw [show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_mul]

theorem fiberK_pos : 0 < fiberK := by
  unfold fiberK fiberT
  positivity

/-- `K = 8^19` divides `q - 1` with an **odd** quotient — the field-theoretic input, from
`FiberFieldChoice.exists_field_with_valuation` (lifting the exponent at `p = 2`). -/
theorem fieldCard_valuation (t : ℕ) (ht : 1 ≤ t) :
    ∃ q : ℕ, Fintype.card (FiberNegPartition.Fib t) = q ∧
      (2 ^ (3 * t) ∣ q - 1) ∧ Odd ((q - 1) / 2 ^ (3 * t)) := by
  obtain ⟨q, -, hq, hdvd, hodd⟩ :=
    FiberFieldChoice.exists_field_with_valuation t ht
  have hcard : Fintype.card (FiberNegPartition.Fib t) = q := by
    rw [FiberNegPartition.card_Fib]
    exact hq.symm ▸ rfl
  exact ⟨q, hcard, hdvd, hodd⟩

theorem fiberQ_valuation : fiberK ∣ fiberQ - 1 ∧ Odd ((fiberQ - 1) / fiberK) := by
  obtain ⟨q, hcard, hdvd, hodd⟩ := fieldCard_valuation fiberT (by norm_num [fiberT])
  have hke : (2 : ℕ) ^ (3 * fiberT) = fiberK := fiberK_eq_two_pow.symm
  rw [← card_FiberFib, hcard]
  rw [hke] at hdvd hodd
  exact ⟨hdvd, hodd⟩

/-- The degree of the fiber-separated power: `|F_q| - 1 = q - 1`.  Stated through
`Fintype.card FiberFib` rather than through the numeral `fiberQ`, so that no proof below ever
has to unfold `3 ^ 2 ^ 55`. -/
def fiberDegree : ℕ := Fintype.card FiberFib - 1

/-- The common size `d = (q-1)/K` of the coset blocks; it is **odd**, which is what makes the
block negation `C ↦ -C` fixed-point free. -/
def fiberD : ℕ := fiberDegree / fiberK

theorem fiberDegree_eq : fiberDegree = Fintype.card FiberFib - 1 := rfl

theorem fiberD_eq : fiberD = (Fintype.card FiberFib - 1) / fiberK := rfl

theorem fiberDegree_eq_numeral : fiberDegree = fiberQ - 1 := by
  rw [fiberDegree_eq, card_FiberFib]

theorem fiberD_odd : Odd fiberD := by
  rw [fiberD_eq, card_FiberFib]
  exact fiberQ_valuation.2

theorem fiberK_dvd_fiberDegree : fiberK ∣ fiberDegree := by
  rw [fiberDegree_eq, card_FiberFib]
  exact fiberQ_valuation.1

/-- `K · d = q - 1`: the `K` blocks of size `d` exhaust the nonzero field elements. -/
theorem fiberK_mul_fiberD : fiberK * fiberD = fiberDegree :=
  Nat.mul_div_cancel' fiberK_dvd_fiberDegree


/-! ### The coset system on `F_q`, with its two quantitative properties

The `NegPartition` structure of `FiberNegPartition.cosetNegPartition` does not record
the two quantitative facts the spectral estimate needs — that all blocks have the same size
`d`, and that a nontrivial additive character sums to a Gauss-sum-size quantity over a block.
Both are proved here from `PCP.DinurReingold.FiberPower.GaussBound` by inspecting the blocks
(`FiberNegPartition.cosetPart_mk`: a block is the image of a multiplicative coset). -/

open scoped Classical in
/-- The coset system: the multiplicative cosets of the order-`d` subgroup of `F_q^×`,
freely permuted by negation (`d` odd, `char F_q = 3 ≠ 2`). -/
noncomputable def fiberNegPartition :
    NegPartition FiberFib (FiberNegPartition.CosetType (F := FiberFib) fiberD) :=
  FiberNegPartition.cosetNegPartition fiberD fiberD_odd
    (FiberNegPartition.neg_one_ne_one_Fib fiberT)

open scoped Classical in
theorem card_fiberCosetType :
    Fintype.card (FiberNegPartition.CosetType (F := FiberFib) fiberD) = fiberK := by
  have hdvd : fiberK ∣ Fintype.card FiberFib - 1 := by
    rw [← fiberDegree_eq]; exact fiberK_dvd_fiberDegree
  exact FiberNegPartition.card_cosetType fiberK_pos hdvd

theorem card_word_fiber : Fintype.card (Word (Fin 8) fiberT) = fiberK := by
  show Fintype.card (Fin fiberT → Fin 8) = fiberK
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rfl

open scoped Classical in
/-- **Every block has exactly `d` elements.** -/
theorem card_cosetPart_fiber (c : FiberNegPartition.CosetType (F := FiberFib) fiberD) :
    (FiberNegPartition.cosetPart fiberD c).card = fiberD := by
  induction c using Quotient.inductionOn with
  | h a =>
    rw [FiberNegPartition.cosetPart_mk, Finset.card_image_of_injective _ Units.val_injective]
    have hdvd : fiberK ∣ Fintype.card FiberFib - 1 := by
      rw [← fiberDegree_eq]; exact fiberK_dvd_fiberDegree
    exact card_unitsCoset fiberK_pos hdvd a

/-- The Gauss-sum bound `(1 + (K-1)√q)/K` on a nontrivial additive character summed over one
block; negligible against the block size `d ≈ q/K`. -/
noncomputable def fiberBoundConst : ℝ :=
  (1 + ((fiberK : ℝ) - 1) * Real.sqrt (Fintype.card FiberFib)) / (fiberK : ℝ)

open scoped Classical in
/-- **The Gauss-sum estimate on a block.** -/
theorem norm_sum_cosetPart_fiber (c : FiberNegPartition.CosetType (F := FiberFib) fiberD)
    {ψ : AddChar FiberFib ℂ} (hψ : ψ ≠ 1) :
    ‖∑ h ∈ FiberNegPartition.cosetPart fiberD c, ψ h‖ ≤ fiberBoundConst := by
  induction c using Quotient.inductionOn with
  | h a =>
    have hdvd : fiberK ∣ Fintype.card FiberFib - 1 := by
      rw [← fiberDegree_eq]; exact fiberK_dvd_fiberDegree
    have hbase := norm_sum_unitsCoset_le (F := FiberFib) fiberK_pos hdvd a hψ
    rw [FiberNegPartition.cosetPart_mk,
      Finset.sum_image (fun x _ y _ hxy => Units.ext hxy)]
    exact hbase

/-! ### The fiber labelling, with block data retained

`FiberSeparatedPower.exists_fiberLabel` produces a labelling but does not record which block of
the input partition each word gets; the quantitative facts above are stated for the input blocks, so
that information is kept here.  The proof is the same equivariant matching of two free
involutions (`FiberSeparatedPower.exists_equiv_comm_of_free_involutions`). -/

/-- `exists_fiberLabel` with the block identification retained. -/
theorem exists_fiberLabel_mem {V S : Type*} [Fintype S] [DecidableEq S]
    (P : PermPresentation V S) {t : ℕ} (ht : Odd t)
    {Fib : Type*} [Fintype Fib] [DecidableEq Fib] [AddCommGroup Fib]
    {Cos : Type*} [Fintype Cos] [DecidableEq Cos] (N : NegPartition Fib Cos)
    (hcard : Fintype.card (Word S t) = Fintype.card Cos) :
    ∃ L : FiberLabel Fib (Word S t) (wordInv P), ∀ w : Word S t, ∃ c : Cos, L.C w = N.part c := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_comm_of_free_involutions (A := Word S t) (B := Cos)
    (wordInv_involutive P) (wordInv_ne_self P ht) N.negIdx_involutive N.negIdx_ne_self hcard
  refine ⟨{ C := fun w => N.part (e w)
            ne_zero := fun hh => N.ne_zero hh
            existsUnique_mem := ?_
            C_winv := ?_ }, fun w => ⟨e w, rfl⟩⟩
  · intro h hh
    obtain ⟨c, hc, hc'⟩ := N.existsUnique_mem h hh
    refine ⟨e.symm c, by simpa using hc, fun w hw => ?_⟩
    have := hc' (e w) hw
    rw [← this, Equiv.symm_apply_apply]
  · intro w
    rw [he w, N.part_negIdx]

/-- **The MGG permutation presentation**, i.e. `MGGLift.mggPermPresentation` with its (unused)
`2 ≤ m` hypothesis dropped, so that it can be named as a function of `m` alone. -/
def mggPP (m : ℕ) : PermPresentation (LVtx m) (Fin 8) where
  inv := lbl
  inv_involutive := lbl_involutive
  inv_ne_self := by decide
  U := nbrPerm
  U_inv := nbrPerm_lbl

open scoped Classical in
/-- **The fiber labelling at `t = 19`, with the two quantitative properties.**  Matching the
`8^19` words with the `8^19` multiplicative cosets equivariantly (both index sets carry free
involutions) yields a labelling all of whose blocks have size `d` and satisfy the Gauss-sum
bound. -/
theorem exists_fiberLabel_quantitative (m : ℕ) :
    ∃ L : FiberLabel FiberFib (Word (Fin 8) fiberT) (wordInv (mggPP m)),
      (∀ w : Word (Fin 8) fiberT, (L.C w).card = fiberD) ∧
      (∀ (ψ : AddChar FiberFib ℂ) (w : Word (Fin 8) fiberT), ψ ≠ 1 →
        ‖FiberSpectralAssembly.eta L ψ w‖ ≤ fiberBoundConst) := by
  obtain ⟨L, hL⟩ := exists_fiberLabel_mem (mggPP m) fiberT_odd fiberNegPartition
    (by rw [card_word_fiber, card_fiberCosetType])
  refine ⟨L, fun w => ?_, fun ψ w hψ => ?_⟩
  · obtain ⟨c, hc⟩ := hL w
    rw [hc]
    exact card_cosetPart_fiber c
  · obtain ⟨c, hc⟩ := hL w
    show ‖∑ h ∈ L.C w, ψ h‖ ≤ fiberBoundConst
    rw [hc]
    exact norm_sum_cosetPart_fiber c hψ


/-! ### The normalized bound achieved, and the two numeric estimates behind it -/

/-- The normalized spectral bound of the fiber-separated power at `t = 19`: the maximum of
`mggTheta^19 < 0.096` (trivial character) and `(1 + (K-1)√q)/(q-1)` (nontrivial characters,
astronomically smaller). -/
def fiberTheta : ℝ := 0.096

theorem fiberTheta_pos : 0 < fiberTheta := by norm_num [fiberTheta]

theorem fiberTheta_lt_one : fiberTheta < 1 := by norm_num [fiberTheta]

/-- The trivial-character contribution: `mggTheta^19 < 0.096` (`FiberFieldChoice.theta0_pow19_lt`;
`t = 19` is chosen to make this bound hold). -/
theorem mggTheta_pow_fiberT_le : mggTheta ^ fiberT ≤ fiberTheta := by
  unfold fiberT fiberTheta
  unfold mggTheta
  exact le_of_lt FiberFieldChoice.theta0_pow19_lt

/-- `10^4 · K² ≤ q`: the field is *vastly* bigger than the square of the number of words
(`10^4·2^114 ≤ 2^128 ≤ 2^(2^55) ≤ 3^(2^55) = q`), which is what makes the Gauss-sum error term
negligible. -/
theorem fiberK_sq_le_card : 10 ^ 4 * fiberK ^ 2 ≤ fiberQ := by
  have h1 : 10 ^ 4 * fiberK ^ 2 ≤ 2 ^ 128 := by
    have hK : fiberK ^ 2 = 2 ^ 114 := by
      rw [fiberK_eq_two_pow, ← pow_mul]
      norm_num [fiberT]
    rw [hK]
    calc 10 ^ 4 * 2 ^ 114 ≤ 2 ^ 14 * 2 ^ 114 := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2 ^ 128 := by rw [← pow_add]
  have h2 : (2 : ℕ) ^ 128 ≤ 2 ^ fiberExp :=
    Nat.pow_le_pow_right (by norm_num) (by native_decide)
  have h3 : (2 : ℕ) ^ fiberExp ≤ 3 ^ fiberExp := Nat.pow_le_pow_left (by norm_num) _
  have h3card : (2 : ℕ) ^ fiberExp ≤ fiberQ := by
    rw [← card_FiberFib, fiberCard_eq_pow]
    exact h3
  exact le_trans h1 (le_trans h2 h3card)

theorem fiberK_le_sqrt_card : 100 * (fiberK : ℝ) ≤ Real.sqrt (Fintype.card FiberFib) := by
  have hnat : 10 ^ 4 * fiberK ^ 2 ≤ Fintype.card FiberFib := by
    rw [card_FiberFib]
    exact fiberK_sq_le_card
  have hR : (100 * (fiberK : ℝ)) ^ 2 ≤ (Fintype.card FiberFib : ℝ) := by
    have : ((10 ^ 4 * fiberK ^ 2 : ℕ) : ℝ) ≤ ((Fintype.card FiberFib : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at this
    nlinarith [this]
  have h0 : (0 : ℝ) ≤ 100 * (fiberK : ℝ) := by positivity
  calc 100 * (fiberK : ℝ) = Real.sqrt ((100 * (fiberK : ℝ)) ^ 2) := (Real.sqrt_sq h0).symm
    _ ≤ Real.sqrt (Fintype.card FiberFib) := Real.sqrt_le_sqrt hR

/-- The real form of `K · d = q - 1`. -/
theorem fiberK_mul_fiberD_real :
    (fiberK : ℝ) * (fiberD : ℝ) = (Fintype.card FiberFib : ℝ) - 1 := by
  have h := fiberK_mul_fiberD
  have h1 : 1 ≤ Fintype.card FiberFib := Fintype.card_pos
  have : ((fiberK * fiberD : ℕ) : ℝ) = ((Fintype.card FiberFib - 1 : ℕ) : ℝ) := by
    rw [h, fiberDegree_eq]
  rw [Nat.cast_sub h1] at this
  push_cast at this
  linarith

theorem fiberK_one_le : (1 : ℝ) ≤ (fiberK : ℝ) := by
  have : 1 ≤ fiberK := fiberK_pos
  exact_mod_cast this

/-- **The Gauss-sum error is below the target bound.**  `(1 + (K-1)√q)/K ≤ 0.096 · d`, because
`√q ≥ 100·K` and `K·d = q - 1`. -/
theorem fiberBoundConst_le : fiberBoundConst ≤ fiberTheta * (fiberD : ℝ) := by
  have hKpos : (0 : ℝ) < (fiberK : ℝ) := by
    have : 0 < fiberK := fiberK_pos
    exact_mod_cast this
  set s : ℝ := Real.sqrt (Fintype.card FiberFib) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s * s = (Fintype.card FiberFib : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hsK : 100 * (fiberK : ℝ) ≤ s := fiberK_le_sqrt_card
  have hK1 : (1 : ℝ) ≤ (fiberK : ℝ) := fiberK_one_le
  have hs1 : (1 : ℝ) ≤ s := by nlinarith
  -- the key inequality, after clearing the denominator `K`
  have hkey : 1 + ((fiberK : ℝ) - 1) * s ≤ fiberTheta * ((fiberK : ℝ) * (fiberD : ℝ)) := by
    rw [fiberK_mul_fiberD_real, ← hss]
    show 1 + ((fiberK : ℝ) - 1) * s ≤ (0.096 : ℝ) * (s * s - 1)
    nlinarith [mul_le_mul_of_nonneg_right hsK hs0, hs1, hK1, hs0]
  rw [fiberBoundConst, div_le_iff₀ hKpos]
  nlinarith [hkey]

/-- The assembled per-character bound: `max (d·θ₀^19) B ≤ 0.096 · d`. -/
theorem fiber_max_le : max ((fiberD : ℝ) * mggTheta ^ fiberT) fiberBoundConst
    ≤ fiberTheta * (fiberD : ℝ) := by
  refine max_le ?_ fiberBoundConst_le
  have hd : (0 : ℝ) ≤ (fiberD : ℝ) := Nat.cast_nonneg _
  have := mggTheta_pow_fiberT_le
  nlinarith [this, hd]



/-! ### Generic: the adjacency operator of `FiberSeparatedPower.toRegularGraph`

`toRegularGraph` presents a simple graph as a `TannerCode.RegularGraph` by listing each
*unordered* edge exactly once, oriented by `vertexIndex`.  Hence the `ConstraintGraph` edge
multiset contains the ordered pair `(u,v)` at most once, and `adjCount u v`, which symmetrises
by adding the count of `(v,u)`, is exactly the `0/1` adjacency indicator of the simple graph.
The adjacency operator is therefore the plain neighbour sum.  This is the generic form of
`liftGraph_mulVec`, and it is what `fiberGraphRegular_mulVec` below is an instance of. -/

section ToRegularGraphOp

variable {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
  {D : ℕ} (hreg : ∀ v : W, Nat.card {u : W // G.Adj v u} = D)

/-- Each oriented pair occurs at most once in the edge multiset, and occurs exactly once when
it is adjacent and correctly oriented. -/
theorem count_underlyingMultiset_toRegularGraph (p : W × W) :
    Multiset.count p (PCP.Dinur.ConstraintGraph.underlyingMultiset
        (toRegularGraph G hreg).toConstraintGraph)
      = if G.Adj p.1 p.2 ∧ vertexIndex p.1 < vertexIndex p.2 then 1 else 0 := by
  classical
  rw [TannerCode.RegularGraph.underlyingMultiset_toConstraintGraph, Multiset.count_map]
  show (Finset.univ.filter (fun e : OrientedEdges G => p = e.1)).card = _
  by_cases hp : G.Adj p.1 p.2 ∧ vertexIndex p.1 < vertexIndex p.2
  · rw [ite_eq_left hp, Finset.card_eq_one]
    refine ⟨⟨p, hp⟩, ?_⟩
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun he => Subtype.ext he.symm, fun he => by rw [he]⟩
  · rw [ite_eq_right hp, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _ he
    exact hp (by rw [he]; exact e.2)

/-- **The adjacency count of the presentation is the adjacency indicator.** -/
theorem adjCount_toRegularGraph (x y : W) :
    (toRegularGraph G hreg).toConstraintGraph.adjCount x y = if G.Adj x y then 1 else 0 := by
  classical
  have hxy := count_underlyingMultiset_toRegularGraph G hreg (x, y)
  have hyx := count_underlyingMultiset_toRegularGraph G hreg (y, x)
  show Multiset.count (x, y) _ + Multiset.count (y, x) _ = _
  rw [hxy, hyx]
  by_cases hadj : G.Adj x y
  · have hne : vertexIndex x ≠ vertexIndex y := fun he => hadj.ne (vertexIndex_injective he)
    rw [ite_eq_left hadj]
    rcases Nat.lt_or_ge (vertexIndex x) (vertexIndex y) with hlt | hge
    · rw [ite_eq_left (⟨hadj, hlt⟩ : G.Adj x y ∧ vertexIndex x < vertexIndex y),
        ite_eq_right (fun hc : G.Adj y x ∧ vertexIndex y < vertexIndex x => by omega)]
    · have hlt2 : vertexIndex y < vertexIndex x := by omega
      rw [ite_eq_right (fun hc : G.Adj x y ∧ vertexIndex x < vertexIndex y => by omega),
        ite_eq_left (⟨hadj.symm, hlt2⟩ : G.Adj y x ∧ vertexIndex y < vertexIndex x)]
  · rw [ite_eq_right hadj, ite_eq_right (fun hc : G.Adj x y ∧ _ => hadj hc.1),
      ite_eq_right (fun hc : G.Adj y x ∧ _ => hadj hc.1.symm)]

/-- **The adjacency operator of the presentation is the neighbour sum.** -/
theorem mulVec_toRegularGraph (f : W → ℝ) (x : W) :
    ((toRegularGraph G hreg).toConstraintGraph.adjCountMatrix *ᵥ f) x
      = ∑ y ∈ Finset.univ.filter (fun y => G.Adj x y), f y := by
  classical
  rw [Finset.sum_filter]
  show ∑ y : W, ((toRegularGraph G hreg).toConstraintGraph.adjCount x y : ℝ) * f y = _
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [adjCount_toRegularGraph G hreg x y]
  by_cases hadj : G.Adj x y <;> simp [hadj]

end ToRegularGraphOp

/-! ### The two operator identifications

The first follows from the generic polarization argument of the `OperatorNorm` section, the
second from the generic oriented-edge count of `adjCount_toRegularGraph`. -/

/-- **Operator-norm bound for the MGG base graph.**  The MGG base graph's normalized adjacency
operator has *operator norm* `≤ mggTheta` on the mean-zero subspace.

`MGGLift.liftGraph_spectral_bound`, and its real form `liftGraph_quadForm_bound` above, give
only the *numerical radius*: `|⟨f, Af⟩| ≤ 5√2·‖f‖²`.  For a **self-adjoint** operator the two
agree, and `A` is self-adjoint because the generator set `Fin 8` is closed under the inverse
involution `lbl` (`MGGLift.nbrPerm_lbl`).  The upgrade is carried out by
`sum_sq_mulVec_le_of_quadForm` — by polarization on `f ± (1/c)·Af`, so no spectral theorem and no
eigenbasis expansion is needed — giving the real form `liftGraph_sum_sq_nbr_le`; the complex case
follows by splitting `h` into its real and imaginary parts, which are individually mean-zero and
on which the real-entried operator acts separately.

The *operator*-norm form (rather than the quadratic form) is what
`FiberSpectralAssembly.nrmV_baseOp_iter_le` needs, because it iterates the base operator `t`
times and only operator norms are submultiplicative. -/
theorem mggBaseOp_norm_le (m : ℕ) [NeZero m] (h : LVtx m → ℂ) (hh : ∑ v : LVtx m, h v = 0) :
    FiberSpectralAssembly.nrmV (FiberSpectralAssembly.baseOp (mggPP m) h)
      ≤ mggTheta * FiberSpectralAssembly.nrmV h := by
  classical
  have hr0 : ∑ v : LVtx m, (h v).re = 0 := by
    rw [← Complex.re_sum, hh, Complex.zero_re]
  have hi0 : ∑ v : LVtx m, (h v).im = 0 := by
    rw [← Complex.im_sum, hh, Complex.zero_im]
  have hbase : ∀ v : LVtx m, FiberSpectralAssembly.baseOp (mggPP m) h v
      = (8 : ℂ)⁻¹ * ∑ i : Fin 8, h (nbr i v) := by
    intro v
    simp [FiberSpectralAssembly.baseOp, mggPP, one_div]
  have hz : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h8 : ‖(8 : ℂ)⁻¹‖ ^ 2 = 1 / 64 := by
    rw [norm_inv]
    norm_num
  have hnormsq : ∀ v : LVtx m, ‖FiberSpectralAssembly.baseOp (mggPP m) h v‖ ^ 2
      = (1 / 64) * ((∑ i : Fin 8, (h (nbr i v)).re) ^ 2
          + (∑ i : Fin 8, (h (nbr i v)).im) ^ 2) := by
    intro v
    rw [hbase v, norm_mul, mul_pow, h8, hz (∑ i : Fin 8, h (nbr i v)), Complex.re_sum,
      Complex.im_sum]
  have hnrm2 : FiberSpectralAssembly.nrm2V (FiberSpectralAssembly.baseOp (mggPP m) h)
      = (1 / 64) * ((∑ v : LVtx m, (∑ i : Fin 8, (h (nbr i v)).re) ^ 2)
          + ∑ v : LVtx m, (∑ i : Fin 8, (h (nbr i v)).im) ^ 2) := by
    rw [FiberSpectralAssembly.nrm2V, Finset.sum_congr rfl (fun v _ => hnormsq v),
      ← Finset.mul_sum, Finset.sum_add_distrib]
  have hnrm2h : FiberSpectralAssembly.nrm2V h
      = (∑ v : LVtx m, (h v).re ^ 2) + ∑ v : LVtx m, (h v).im ^ 2 := by
    rw [FiberSpectralAssembly.nrm2V, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => hz (h v)
  have hre := liftGraph_sum_sq_nbr_le (m := m) (fun v => (h v).re) hr0
  have him := liftGraph_sum_sq_nbr_le (m := m) (fun v => (h v).im) hi0
  have hθ : mggTheta ^ 2 = 50 / 64 := by
    unfold mggTheta
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hsq : FiberSpectralAssembly.nrm2V (FiberSpectralAssembly.baseOp (mggPP m) h)
      ≤ mggTheta ^ 2 * FiberSpectralAssembly.nrm2V h := by
    rw [hnrm2, hnrm2h, hθ]
    linarith [hre, him]
  rw [FiberSpectralAssembly.nrmV, FiberSpectralAssembly.nrmV]
  calc Real.sqrt (FiberSpectralAssembly.nrm2V (FiberSpectralAssembly.baseOp (mggPP m) h))
      ≤ Real.sqrt (mggTheta ^ 2 * FiberSpectralAssembly.nrm2V h) := Real.sqrt_le_sqrt hsq
    _ = mggTheta * Real.sqrt (FiberSpectralAssembly.nrm2V h) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq mggTheta_nonneg]

/-- **The adjacency operator of the fiber-separated power.**  The `ConstraintGraph` adjacency
matrix of `FiberSeparatedPower.fiberGraphRegular` acts on real vectors as the sum over the
`(word, increment)` pairs, i.e. as `FiberSpectralAssembly.fibAdj`.

This is edge-orientation bookkeeping, the analogue of `liftGraph_mulVec` above for the generic
`FiberSeparatedPower.toRegularGraph` presentation:

* `FiberSeparatedPower.OrientedEdges` contains each *unordered* edge of the simple graph exactly
  once (oriented by `vertexIndex`), so `adjCount u v = count (u,v) + count (v,u)` is the
  `0/1` indicator of `(fiberGraph L).Adj u v` (`adjCount_toRegularGraph`);
* hence `(A *ᵥ f) x = ∑_{y ∈ N(x)} f y` (`mulVec_toRegularGraph`);
* and `(w, h) ↦ (U_w x₁, x₂ + h)` is a bijection from the `(word, increment)` pairs onto `N(x)`
  (`FiberSeparatedPower.word_incr_injective` for injectivity, the definition of `fiberGraph.Adj`
  for surjectivity), which turns the neighbour sum into the double sum. -/
theorem fiberGraphRegular_mulVec {m : ℕ} [NeZero m]
    (L : FiberLabel FiberFib (Word (Fin 8) fiberT) (wordInv (mggPP m)))
    [DecidableRel (fiberGraph L).Adj] (f : LVtx m × FiberFib → ℝ) (x : LVtx m × FiberFib) :
    ((fiberGraphRegular L).toConstraintGraph.adjCountMatrix *ᵥ f) x
      = ∑ w : Word (Fin 8) fiberT, ∑ h ∈ L.C w,
          f (wordPerm (mggPP m) w x.1, x.2 + h) := by
  have hmul : ((fiberGraphRegular L).toConstraintGraph.adjCountMatrix *ᵥ f) x
      = ∑ y ∈ Finset.univ.filter (fun y => (fiberGraph L).Adj x y), f y :=
    mulVec_toRegularGraph (fiberGraph L) (card_neighbors L) f x
  rw [hmul, Finset.sum_sigma']
  refine (Finset.sum_bij (fun (p : (_ : Word (Fin 8) fiberT) × FiberFib) _ =>
    ((wordPerm (mggPP m) p.1 x.1, x.2 + p.2) : LVtx m × FiberFib)) ?_ ?_ ?_ ?_).symm
  · rintro ⟨w, h⟩ hp
    rw [Finset.mem_sigma] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨w, h, hp.2, rfl⟩⟩
  · rintro ⟨w, h⟩ hp ⟨w', h'⟩ hp' heq
    rw [Finset.mem_sigma] at hp hp'
    obtain ⟨hw, hh⟩ := word_incr_injective L x hp.2 hp'.2 heq
    subst hw
    subst hh
    rfl
  · intro y hy
    obtain ⟨w, h, hh, rfl⟩ := (Finset.mem_filter.mp hy).2
    exact ⟨⟨w, h⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hh⟩, rfl⟩
  · rintro ⟨w, h⟩ _
    rfl

/-! ### The spectral bound for the fiber-separated power -/

theorem card_fin_eight_pow_fiberT : ((Fintype.card (Fin 8) : ℕ) : ℝ) ^ fiberT = (fiberK : ℝ) := by
  rw [Fintype.card_fin]
  norm_num [fiberT, fiberK]

theorem cast_card_FiberFib_sub_one :
    ((Fintype.card FiberFib - 1 : ℕ) : ℝ) = (fiberK : ℝ) * (fiberD : ℝ) := by
  have h1 : 1 ≤ Fintype.card FiberFib := Fintype.card_pos
  rw [Nat.cast_sub h1, Nat.cast_one, ← fiberK_mul_fiberD_real]

/-- **The numerical-radius bound for the fiber-separated power, in real form.**  Assembled from
`FiberSpectralAssembly.fiberGraph_spectral_bound` (the character decomposition), the two
quantitative coset facts, `mggBaseOp_norm_le` and `fiberGraphRegular_mulVec`. -/
theorem fiberGraph_quadForm_bound {m : ℕ} [NeZero m]
    (L : FiberLabel FiberFib (Word (Fin 8) fiberT) (wordInv (mggPP m)))
    [DecidableRel (fiberGraph L).Adj]
    (hCard : ∀ w : Word (Fin 8) fiberT, (L.C w).card = fiberD)
    (hEta : ∀ (ψ : AddChar FiberFib ℂ) (w : Word (Fin 8) fiberT), ψ ≠ 1 →
      ‖FiberSpectralAssembly.eta L ψ w‖ ≤ fiberBoundConst)
    (f : LVtx m × FiberFib → ℝ) (hf : ∑ x : LVtx m × FiberFib, f x = 0) :
    |∑ x : LVtx m × FiberFib,
        f x * ((fiberGraphRegular L).toConstraintGraph.adjCountMatrix *ᵥ f) x|
      ≤ (fiberTheta * ((Fintype.card FiberFib - 1 : ℕ) : ℝ)) * ∑ x : LVtx m × FiberFib, f x ^ 2 := by
  classical
  set F : LVtx m × FiberFib → ℂ := fun x => ((f x : ℝ) : ℂ) with hF
  have hFsum : ∑ x : LVtx m × FiberFib, F x = 0 := by
    rw [hF]
    rw [← Complex.ofReal_sum, hf, Complex.ofReal_zero]
  have hfibAdj : ∀ x, FiberSpectralAssembly.fibAdj L F x
      = ((∑ w : Word (Fin 8) fiberT, ∑ h ∈ L.C w,
            f (wordPerm (mggPP m) w x.1, x.2 + h) : ℝ) : ℂ) := by
    intro x
    simp only [FiberSpectralAssembly.fibAdj, hF, Complex.ofReal_sum]
  have hinn : FiberSpectralAssembly.innF F (FiberSpectralAssembly.fibAdj L F)
      = ((∑ x : LVtx m × FiberFib, f x * (∑ w : Word (Fin 8) fiberT, ∑ h ∈ L.C w,
            f (wordPerm (mggPP m) w x.1, x.2 + h)) : ℝ) : ℂ) := by
    simp only [FiberSpectralAssembly.innF, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hfibAdj x]
    simp [hF]
  have hnrm : FiberSpectralAssembly.nrm2F F = ∑ x : LVtx m × FiberFib, f x ^ 2 := by
    simp only [FiberSpectralAssembly.nrm2F, hF, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hb := FiberSpectralAssembly.fiberGraph_spectral_bound (d := fiberD) L hCard
    (θG := mggTheta) (boundConst := fiberBoundConst) mggTheta_nonneg
    (fun h hh => mggBaseOp_norm_le m h hh) hEta F hFsum
  rw [hinn, hnrm, Complex.norm_real, Real.norm_eq_abs] at hb
  have hrw : ∑ x : LVtx m × FiberFib,
      f x * ((fiberGraphRegular L).toConstraintGraph.adjCountMatrix *ᵥ f) x =
      ∑ x : LVtx m × FiberFib, f x * (∑ w : Word (Fin 8) fiberT, ∑ h ∈ L.C w,
        f (wordPerm (mggPP m) w x.1, x.2 + h)) :=
    Finset.sum_congr rfl fun x _ => by rw [fiberGraphRegular_mulVec L f x]
  rw [hrw]
  refine le_trans hb ?_
  have hsq : (0 : ℝ) ≤ ∑ x : LVtx m × FiberFib, f x ^ 2 :=
    Finset.sum_nonneg fun x _ => sq_nonneg _
  have hKpos : (0 : ℝ) ≤ (fiberK : ℝ) := Nat.cast_nonneg _
  have hcoef : ((Fintype.card (Fin 8) : ℕ) : ℝ) ^ fiberT *
      max ((fiberD : ℝ) * mggTheta ^ fiberT) fiberBoundConst
      ≤ fiberTheta * ((Fintype.card FiberFib - 1 : ℕ) : ℝ) := by
    rw [card_fin_eight_pow_fiberT, cast_card_FiberFib_sub_one]
    have := fiber_max_le
    nlinarith [this, hKpos]
  exact mul_le_mul_of_nonneg_right hcoef hsq


/-! ### The amplified expanders

`fiberQ = 3 ^ 2 ^ 55` is irreducible (see its definition): the remaining statements are about
`Fintype.card FiberFib` and its derived constants, and letting the unifier unfold `fiberQ` would
make it try to evaluate a numeral with more than `10^16` digits. -/

theorem fiberExp_eq : fiberExp = 4 * 2 ^ 53 := by
  native_decide

/-- `10 ∣ 3^(4e) - 1`, since `3^4 = 81 ≡ 1 (mod 10)`.  Stated for a *variable* exponent: with a
closed exponent the kernel would try to evaluate `3 ^ 2 ^ 55`. -/
theorem ten_dvd_three_pow_sub_one (e : ℕ) : 10 ∣ 3 ^ (4 * e) - 1 := by
  have h1 : (3 : ℕ) ^ (4 * e) = 81 ^ e := by
    rw [pow_mul]
    norm_num
  have h2 : (81 : ℕ) ^ e % 10 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have h3 : 1 ≤ (81 : ℕ) ^ e := Nat.one_le_pow _ _ (by norm_num)
  rw [h1]
  omega

/-- `10 ∣ q - 1`: this is what keeps the Gilbert–Varshamov count at the amplified degree free
of `Nat`-division rounding. -/
theorem ten_dvd_three_pow_sub_one' {a : ℕ} (ha : 4 ∣ a) : 10 ∣ 3 ^ a - 1 := by
  obtain ⟨e, rfl⟩ := ha
  exact ten_dvd_three_pow_sub_one e

theorem ten_dvd_fiberDegree : 10 ∣ fiberDegree := by
  rw [fiberDegree_eq, fiberCard_eq_pow]
  exact ten_dvd_three_pow_sub_one' ⟨2 ^ 53, fiberExp_eq⟩

theorem two_le_card_FiberFib : 2 ≤ Fintype.card FiberFib := by
  have h1 : 1 ≤ fiberK := fiberK_pos
  have h2 : 10 ^ 4 * fiberK ^ 2 ≤ Fintype.card FiberFib := by
    rw [card_FiberFib]
    exact fiberK_sq_le_card
  nlinarith [h1, h2]

theorem fiberDegree_pos : 0 < fiberDegree := by
  have := two_le_card_FiberFib
  rw [fiberDegree_eq]
  omega

/-- **The fiber-separated power as an `ExpanderGraphAt`.**  For every `m ≥ 2`: a simple,
loop-free, exactly `(q-1)`-regular graph on `5m²·q` vertices with normalized spectral bound
`0.096`.

Simplicity, loop-freeness and exact regularity come from `FiberSeparatedPower`'s
`fiberGraph`/`card_neighbors`/`toRegularGraph`; the spectral bound is
`fiberGraph_quadForm_bound` upgraded to eigenvalue form by
`nonempty_spectralWitness_of_quadForm`. -/
theorem nonempty_expanderGraphAt_fiber (m : ℕ) (hm : 2 ≤ m) :
    Nonempty (ExpanderGraphAt fiberDegree fiberTheta (5 * m ^ 2 * fiberQ)) := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨L, hCard, hEta⟩ := exists_fiberLabel_quantitative m
  let : DecidableRel (fiberGraph L).Adj := Classical.decRel _
  have hcardV : Fintype.card (LVtx m × FiberFib) = 5 * m ^ 2 * fiberQ := by
    rw [Fintype.card_prod, MGGLift.card_LVtx, card_FiberFib]
  have hDpos : (0 : ℝ) < ((Fintype.card FiberFib - 1 : ℕ) : ℝ) := by
    have := fiberDegree_pos
    rw [fiberDegree_eq] at this
    exact_mod_cast this
  obtain ⟨W⟩ := nonempty_spectralWitness_of_quadForm (fiberGraphRegular L)
    (θ := fiberTheta) (by nlinarith [fiberTheta_lt_one, hDpos])
    (fun f hf => fiberGraph_quadForm_bound L hCard hEta f hf)
  exact ⟨{ V := LVtx m × FiberFib
           E := OrientedEdges (fiberGraph L)
           graph := fiberGraphRegular L
           card_V := hcardV
           witness := W }⟩

/-- **The amplified expanders.**  A dense set of vertex counts carrying simple, loop-free,
`(q-1)`-regular expanders at normalized spectral bound `0.096`, obtained in one step from
`mgg_denseSizes`, with no iteration. -/
theorem denseSizes_expanderGraphAt_fiber :
    DenseSizes (fun n => Nonempty (ExpanderGraphAt fiberDegree fiberTheta n)) := by
  have hc : 0 < 5 * fiberQ := Nat.mul_pos (by norm_num) fiberQ_pos
  refine DenseSizes.mono (denseSizes_const_mul_sq hc) ?_
  rintro n ⟨m, hm, rfl⟩
  have hrw : 5 * fiberQ * m ^ 2 = 5 * m ^ 2 * fiberQ := by ring
  rw [hrw]
  exact nonempty_expanderGraphAt_fiber m hm

end FiberPower

/-! ### The local code at degree `8^64`

These theorems are a Gilbert–Varshamov local code for an alternative parameterization, in which
the amplification would be an iterated squaring `(D, θ) ↦ (D², θ²)` reaching degree `8^64` at
bound `(5√2/8)^64`. No such squaring step is proved in this library, and these theorems are not
used by `exists_tannerIngredients`, which uses the fiber-separated power above.

They record that at degree `8^64` with `θ·D = 5^64·2^32`, the counting hypothesis of
`exists_gvCode` can be discharged by the crude `C(D,j) ≤ D^j` bound alone. At the fiber-power
degree `q - 1 = 3^(2^55) - 1` that bound is far too weak, which is why the next section uses an
entropy bound. -/

theorem eight_pow_sixtyFour : (8 : ℕ) ^ 64 = 2 ^ 192 := by
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]

theorem five_pow_sixtyFour_mul_le : (5 : ℕ) ^ 64 * 2 ^ 32 ≤ 2 ^ 182 := by
  have h5 : (5 : ℕ) ^ 64 ≤ 2 ^ 150 := by
    calc (5 : ℕ) ^ 64 = (5 ^ 3) ^ 21 * 5 := by rw [← pow_mul, ← pow_succ]
      _ ≤ (2 ^ 7) ^ 21 * 2 ^ 3 := Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) 21) (by norm_num)
      _ = 2 ^ 150 := by rw [← pow_mul, ← pow_add]
  calc (5 : ℕ) ^ 64 * 2 ^ 32 ≤ 2 ^ 150 * 2 ^ 32 := Nat.mul_le_mul_right _ h5
    _ = 2 ^ 182 := by rw [← pow_add]

/-- Crude Hamming-ball bound: `∑_{j<d} C(D,j) ≤ d·D^{d-1}`, from `Nat.choose_le_pow`. -/
theorem sum_choose_le_mul_pow {D d : ℕ} (hD : 1 ≤ D) (hd : 0 < d) :
    ∑ j ∈ Finset.range d, D.choose j ≤ d * D ^ (d - 1) := by
  have hterm : ∀ j ∈ Finset.range d, D.choose j ≤ D ^ (d - 1) := by
    intro j hj
    exact le_trans (Nat.choose_le_pow D j)
      (Nat.pow_le_pow_right hD (by simp only [Finset.mem_range] at hj; omega))
  simpa using Finset.sum_le_card_nsmul (Finset.range d) _ _ hterm

/-- The Gilbert–Varshamov counting hypothesis at `D = 8^64 = 2^192`, `d = 5^64·2^32 + 1`,
dimension `K = 2^191 + 1`: the `2^i` forbidden Hamming balls of radius `d-1` cannot cover
`𝔽₂^D` at any `i < K`.

`∑_{j<d} C(D,j) ≤ d·D^{d-1} ≤ 2^183 · 2^{192(d-1)}`, and
`2^191 + 183 + 192(d-1) ≤ 2^191 + 183 + 2^190 < 2^191 + 2^191 = 2^192 = D`. -/
theorem gvCount_pow_sixtyFour (D : ℕ) (hD : D = (8 : ℕ) ^ 64) :
    ∀ i < 2 ^ 191 + 1,
      2 ^ i * (∑ j ∈ Finset.range (5 ^ 64 * 2 ^ 32 + 1), D.choose j) < 2 ^ D := by
  let K : ℕ := 2 ^ 191 + 1
  have hK : 0 < K := by
    dsimp [K]
    positivity
  refine PCP.DinurReingold.forall_lt_gvCount_of_pred (K := K) hK ?_
  set d : ℕ := 5 ^ 64 * 2 ^ 32 + 1 with hd_def
  have hd1 : d - 1 = 5 ^ 64 * 2 ^ 32 := by omega
  have hdle : d ≤ 2 ^ 183 := by
    have h1 : (5 : ℕ) ^ 64 * 2 ^ 32 ≤ 2 ^ 182 := five_pow_sixtyFour_mul_le
    have h2 : (2 : ℕ) ^ 183 = 2 ^ 182 + 2 ^ 182 := by
      rw [show (183 : ℕ) = 182 + 1 by norm_num, pow_succ]; ring
    have h3 : (1 : ℕ) ≤ 2 ^ 182 := Nat.one_le_two_pow
    omega
  -- the Hamming-ball sum
  have hsum : (∑ j ∈ Finset.range d, D.choose j) ≤ 2 ^ (183 + 192 * (d - 1)) := by
    have hDpos : 1 ≤ D := by
      rw [hD]
      exact Nat.one_le_pow _ _ (by norm_num)
    refine le_trans (sum_choose_le_mul_pow (D := D) (d := d) hDpos (by positivity)) ?_
    calc d * D ^ (d - 1) = d * ((8 : ℕ) ^ 64) ^ (d - 1) := by rw [hD]
      _ = d * (2 ^ 192) ^ (d - 1) := by rw [eight_pow_sixtyFour]
      _ = d * 2 ^ (192 * (d - 1)) := by rw [← pow_mul]
      _ ≤ 2 ^ 183 * 2 ^ (192 * (d - 1)) := Nat.mul_le_mul_right _ hdle
      _ = 2 ^ (183 + 192 * (d - 1)) := by rw [← pow_add]
  -- the exponent inequality
  have hexp : 2 ^ 191 + (183 + 192 * (d - 1)) < 2 ^ 192 := by
    have h1 : 192 * (d - 1) ≤ 2 ^ 190 := by
      calc 192 * (d - 1) ≤ 2 ^ 8 * 2 ^ 182 := by
            rw [hd1]; exact Nat.mul_le_mul (by norm_num) five_pow_sixtyFour_mul_le
        _ = 2 ^ 190 := by rw [← pow_add]
    have h2 : (183 : ℕ) < 2 ^ 190 :=
      lt_of_lt_of_le (by norm_num : (183 : ℕ) < 2 ^ 8)
        (Nat.pow_le_pow_right (by norm_num) (by norm_num))
    have h3 : (2 : ℕ) ^ 191 = 2 ^ 190 + 2 ^ 190 := by
      rw [show (191 : ℕ) = 190 + 1 by norm_num, pow_succ]; ring
    have h4 : (2 : ℕ) ^ 192 = 2 ^ 191 + 2 ^ 191 := by
      rw [show (192 : ℕ) = 191 + 1 by norm_num, pow_succ]; ring
    omega
  have hKsub : K - 1 = 2 ^ 191 := by
    dsimp [K]
  calc 2 ^ (K - 1) * (∑ j ∈ Finset.range d, D.choose j)
      ≤ 2 ^ (K - 1) * 2 ^ (183 + 192 * (d - 1)) := Nat.mul_le_mul_left _ hsum
    _ = 2 ^ (K - 1 + (183 + 192 * (d - 1))) := by rw [← pow_add]
    _ < 2 ^ D := by
      apply Nat.pow_lt_pow_right (by norm_num)
      rw [hKsub, hD, eight_pow_sixtyFour]
      exact hexp

/-- **The local code**, at degree `D = 8^64`: a subspace of `𝔽₂^D` of dimension
`2^191 + 1 > D/2` (so rate `> 1/2`) all of whose nonzero words have Hamming weight
`≥ 5^64·2^32 + 1 > θ·D`. Proved from `exists_gvCode`. -/
theorem exists_lowTheta_localCode :
    ∃ S : Submodule (ZMod 2) (Fin ((8 : ℕ) ^ 64) → ZMod 2),
      Module.finrank (ZMod 2) S = 2 ^ 191 + 1 ∧
      ∀ x ∈ S, x ≠ 0 → 5 ^ 64 * 2 ^ 32 + 1 ≤ hammingWeight x := by
  let D : ℕ := (8 : ℕ) ^ 64
  have hD : D = (8 : ℕ) ^ 64 := rfl
  obtain ⟨S, hdim, hdist⟩ :=
    PCP.DinurReingold.exists_gvCode D (5 ^ 64 * 2 ^ 32 + 1) (by positivity) (2 ^ 191 + 1)
      (gvCount_pow_sixtyFour D hD)
  let S' : Submodule (ZMod 2) (Fin ((8 : ℕ) ^ 64) → ZMod 2) := hD ▸ S
  have hdim' : Module.finrank (ZMod 2) S' = 2 ^ 191 + 1 := by
    simpa only [S', hD] using hdim
  have hdist' : ∀ x ∈ S', x ≠ 0 → 5 ^ 64 * 2 ^ 32 + 1 ≤ PCP.DinurReingold.gvWeight x := by
    simpa only [S', hD] using hdist
  refine ⟨S', hdim', fun x hx hxne => ?_⟩
  have h := hdist' x hx hxne
  simpa [hammingWeight, PCP.DinurReingold.gvWeight, Finset.filter_congr_decidable] using h

/-! ### The local code at the fiber-power degree: Gilbert–Varshamov with an entropy bound

At the amplified degree `D = q - 1` the crude Hamming-ball bound `C(D,j) ≤ D^j` used above is
useless: `log₂ D ≈ 1.585·2^55`, so it only supports relative distances below `1/(2 log₂ D)`,
whereas the target here is `δ > θ = 0.096`.  (This does not depend on the choice of field: at
*any* field size the crude bound needs `δ ≲ 1/log₂ D`, while `θ = mggTheta^t` only decays
geometrically in `t`, and the two never meet.)

What is needed instead is the Chernoff/entropy bound

  `(∑_{j ≤ k} C(D,j)) · λ^k (1-λ)^(D-k) ≤ 1`   for `λ ≤ 1/2`, `k ≤ D`,

proved here from the binomial theorem alone (`sum_choose_mul_pow_le_one`), and applied at
`λ = 1/10`, `k = D/10`.  It gives `∑_{j ≤ D/10} C(D,j) ≤ 10^D / 9^(9D/10)`, after which the whole
Gilbert–Varshamov count reduces to the single numeral inequality `10^10 < 2^5 · 9^9`
(`10000000000 < 12397455168`) — with `≈ 24%` of slack per unit of `D/10`. -/

/-- **Chernoff bound for a Hamming ball.**  For `λ ≤ 1/2` and `k ≤ D`,
`(∑_{j ≤ k} C(D,j)) · λ^k (1-λ)^(D-k) ≤ 1`.

Proof: the whole binomial expansion of `(λ + (1-λ))^D = 1` has nonnegative terms, and on
`j ≤ k` each term `C(D,j)·λ^j(1-λ)^(D-j)` dominates `C(D,j)·λ^k(1-λ)^(D-k)`, because the ratio is
`((1-λ)/λ)^(k-j) ≥ 1`. -/
theorem sum_choose_mul_pow_le_one {D k : ℕ} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 - lam)
    (hk : k ≤ D) :
    (∑ j ∈ Finset.range (k + 1), (D.choose j : ℝ)) * (lam ^ k * (1 - lam) ^ (D - k)) ≤ 1 := by
  have hlam1 : (0 : ℝ) ≤ 1 - lam := by linarith
  have hbin : ∑ j ∈ Finset.range (D + 1),
      lam ^ j * (1 - lam) ^ (D - j) * (D.choose j : ℝ) = 1 := by
    have h := add_pow lam (1 - lam) D
    rw [show lam + (1 - lam) = (1 : ℝ) by ring, one_pow] at h
    exact h.symm
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (D.choose j : ℝ) * (lam ^ k * (1 - lam) ^ (D - k))
        ≤ lam ^ j * (1 - lam) ^ (D - j) * (D.choose j : ℝ) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hjk : j ≤ k := by omega
    have h1 : lam ^ k = lam ^ j * lam ^ (k - j) := by
      rw [← pow_add]; congr 1; omega
    have h2 : (1 - lam) ^ (D - j) = (1 - lam) ^ (k - j) * (1 - lam) ^ (D - k) := by
      rw [← pow_add]; congr 1; omega
    have h3 : lam ^ (k - j) ≤ (1 - lam) ^ (k - j) := pow_le_pow_left₀ hlam0 hlam _
    have h4 : (0 : ℝ) ≤ lam ^ j := pow_nonneg hlam0 _
    have h5 : (0 : ℝ) ≤ (1 - lam) ^ (D - k) := pow_nonneg hlam1 _
    have hc : (0 : ℝ) ≤ (D.choose j : ℝ) := Nat.cast_nonneg _
    have hkey : lam ^ k * (1 - lam) ^ (D - k) ≤ lam ^ j * (1 - lam) ^ (D - j) := by
      rw [h1, h2]
      have hA : lam ^ j * lam ^ (k - j) ≤ lam ^ j * (1 - lam) ^ (k - j) :=
        mul_le_mul_of_nonneg_left h3 h4
      calc lam ^ j * lam ^ (k - j) * (1 - lam) ^ (D - k)
          ≤ lam ^ j * (1 - lam) ^ (k - j) * (1 - lam) ^ (D - k) :=
            mul_le_mul_of_nonneg_right hA h5
        _ = lam ^ j * ((1 - lam) ^ (k - j) * (1 - lam) ^ (D - k)) := by ring
    nlinarith [hkey, hc]
  calc (∑ j ∈ Finset.range (k + 1), (D.choose j : ℝ)) * (lam ^ k * (1 - lam) ^ (D - k))
      = ∑ j ∈ Finset.range (k + 1), (D.choose j : ℝ) * (lam ^ k * (1 - lam) ^ (D - k)) := by
        rw [Finset.sum_mul]
    _ ≤ ∑ j ∈ Finset.range (k + 1), lam ^ j * (1 - lam) ^ (D - j) * (D.choose j : ℝ) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ j ∈ Finset.range (D + 1), lam ^ j * (1 - lam) ^ (D - j) * (D.choose j : ℝ) := by
        have hsub : Finset.range (k + 1) ⊆ Finset.range (D + 1) := by
          intro x hx
          simp only [Finset.mem_range] at hx ⊢
          omega
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
        intro j _ _
        exact mul_nonneg (mul_nonneg (pow_nonneg hlam0 _) (pow_nonneg hlam1 _))
          (Nat.cast_nonneg _)
    _ = 1 := hbin

/-- The `λ = 1/10` instance at block length `D = 10n`, cleared of denominators. -/
theorem sum_choose_ball_le (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (((10 * n).choose j : ℕ) : ℝ)) * (9 ^ (9 * n) / 10 ^ (10 * n))
      ≤ 1 := by
  have h := sum_choose_mul_pow_le_one (D := 10 * n) (k := n) (lam := 1 / 10)
    (by norm_num) (by norm_num) (by omega)
  have hsub : 10 * n - n = 9 * n := by omega
  rw [hsub] at h
  have h10 : (10 : ℝ) ^ (10 * n) = 10 ^ n * 10 ^ (9 * n) := by
    rw [← pow_add]; congr 1; omega
  have hrw : ((1 : ℝ) / 10) ^ n * (1 - 1 / 10) ^ (9 * n) = 9 ^ (9 * n) / 10 ^ (10 * n) := by
    rw [show (1 : ℝ) - 1 / 10 = 9 / 10 by norm_num, div_pow, div_pow, one_pow, h10,
      div_mul_div_comm, one_mul]
  rw [hrw] at h
  exact h

/-- The numeral heart of the count: `10^(10n) < 2^(5n)·9^(9n)` for `n ≥ 1`, i.e.
`10^10 < 2^5·9^9`. -/
theorem ten_pow_lt (n : ℕ) (hn : 1 ≤ n) : (10 : ℕ) ^ (10 * n) < 2 ^ (5 * n) * 9 ^ (9 * n) := by
  have h1 : (10 : ℕ) ^ (10 * n) = (10 ^ 10) ^ n := pow_mul 10 10 n
  have h2 : (2 : ℕ) ^ (5 * n) * 9 ^ (9 * n) = (2 ^ 5 * 9 ^ 9) ^ n := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [h1, h2]
  exact Nat.pow_lt_pow_left (by norm_num) (by omega)

/-- The Gilbert–Varshamov counting hypothesis at block length `D = 10n`, radius `n`, dimension
`5n + 1`. -/
theorem gvCount_fiber (n : ℕ) (hn : 1 ≤ n) :
    ∀ i < 5 * n + 1,
      2 ^ i * (∑ j ∈ Finset.range (n + 1), ((10 * n).choose j)) < 2 ^ (10 * n) := by
  refine forall_lt_gvCount_of_pred (by omega) ?_
  have hK : 5 * n + 1 - 1 = 5 * n := by omega
  rw [hK]
  -- transfer to `ℝ`
  have hS := sum_choose_ball_le n
  have h9 : (0 : ℝ) < 9 ^ (9 * n) := by positivity
  have h10 : (0 : ℝ) < 10 ^ (10 * n) := by positivity
  set S : ℝ := ∑ j ∈ Finset.range (n + 1), (((10 * n).choose j : ℕ) : ℝ) with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have hSle : S * 9 ^ (9 * n) ≤ 10 ^ (10 * n) := by
    rw [mul_div_assoc'] at hS
    rw [div_le_one h10] at hS
    exact hS
  have hkey : (10 : ℝ) ^ (10 * n) < 2 ^ (5 * n) * 9 ^ (9 * n) := by
    have := ten_pow_lt n hn
    exact_mod_cast this
  have hfinal : (2 : ℝ) ^ (5 * n) * S < 2 ^ (10 * n) := by
    have hpow : (2 : ℝ) ^ (10 * n) = 2 ^ (5 * n) * 2 ^ (5 * n) := by
      rw [← pow_add]; congr 1; omega
    have h2 : (0 : ℝ) < 2 ^ (5 * n) := by positivity
    rw [hpow]
    have hstep : S * 9 ^ (9 * n) < 2 ^ (5 * n) * 9 ^ (9 * n) := lt_of_le_of_lt hSle hkey
    have hSlt : S < 2 ^ (5 * n) := lt_of_mul_lt_mul_right hstep (le_of_lt h9)
    exact mul_lt_mul_of_pos_left hSlt h2
  have hcast : ((2 ^ (5 * n) * (∑ j ∈ Finset.range (n + 1), ((10 * n).choose j)) : ℕ) : ℝ)
      < ((2 ^ (10 * n) : ℕ) : ℝ) := by
    push_cast
    simpa [hSdef] using hfinal
  exact_mod_cast hcast

theorem ten_le_fiberDegree : 10 ≤ fiberDegree := by
  have h1 : 1 ≤ fiberK := fiberK_pos
  have h2 : 10 ^ 4 * fiberK ^ 2 ≤ Fintype.card FiberFib := by
    rw [card_FiberFib]
    exact fiberK_sq_le_card
  have h3 : 10 ^ 4 ≤ Fintype.card FiberFib := by nlinarith [h1, h2]
  rw [fiberDegree_eq]
  omega

/-- **The local code at the fiber-power degree.**  A subspace of `𝔽₂^D`, `D = q - 1 = 10n`, of
dimension `5n + 1 > D/2` (rate `> 1/2`) all of whose nonzero words have Hamming weight
`≥ n + 1 > D/10` (relative distance `> 1/10 > 0.096 = fiberTheta`).  Proved from
`exists_gvCode` and the entropy bound above. -/
theorem exists_localCode_fiber :
    ∃ (n : ℕ) (S : Submodule (ZMod 2) (Fin fiberDegree → ZMod 2)),
      fiberDegree = 10 * n ∧ 1 ≤ n ∧
      Module.finrank (ZMod 2) S = 5 * n + 1 ∧
      ∀ x ∈ S, x ≠ 0 → n + 1 ≤ hammingWeight x := by
  obtain ⟨n, hn⟩ := ten_dvd_fiberDegree
  have hn1 : 1 ≤ n := by
    have := ten_le_fiberDegree
    omega
  have hcount : ∀ i < 5 * n + 1,
      2 ^ i * (∑ j ∈ Finset.range (n + 1), (fiberDegree.choose j)) < 2 ^ fiberDegree := by
    rw [hn]
    exact gvCount_fiber n hn1
  obtain ⟨S, hdim, hdist⟩ :=
    PCP.DinurReingold.exists_gvCode fiberDegree (n + 1) (by omega) (5 * n + 1) hcount
  refine ⟨n, S, hn, hn1, hdim, fun x hx hxne => ?_⟩
  have h := hdist x hx hxne
  simpa [hammingWeight, PCP.DinurReingold.gvWeight, Finset.filter_congr_decidable] using h

/-! ## The ingredients, assembled -/

/-- **The Tanner ingredients.** There exist a degree `D`, a normalized spectral bound `θ < 1`, a
local relative distance `δ ≤ 1` with `θ < δ`, a local code `S ≤ 𝔽₂^D` of rate `> 1/2` and
relative distance `≥ δ`, and `D`-regular spectral expanders at bound `θ` on a dense set of vertex
counts. The witnesses are `D = q - 1 = 10n` with `q = 3^(2^55)`, `θ = 0.096` and `δ = 1/10`:

* the expanders are `denseSizes_expanderGraphAt_fiber`, the fiber-separated power of the MGG
  lift at `t = 19` (`mggTheta = 0.884 ↦ mggTheta^19 < 0.096` in one step), which is simple,
  loop-free and exactly `(q-1)`-regular by construction;
* the local code is `exists_localCode_fiber` (Gilbert–Varshamov with the entropy bound), and
  `θ < δ` is the numeral comparison `0.096 < 0.1`;
* `10 ∣ D` (`ten_dvd_fiberDegree`) is what makes the dimension `5n+1` and distance `n+1`
  exactly the rate-`>1/2`, relative-distance-`>1/10` pair required. -/
theorem exists_tannerIngredients :
    ∃ (D : ℕ) (θ δ : ℝ) (S : Submodule (ZMod 2) (Fin D → ZMod 2)),
      0 < D ∧ 0 ≤ θ ∧ θ < 1 ∧ θ < δ ∧ δ ≤ 1 ∧
      (D : ℝ) < 2 * (Module.finrank (ZMod 2) S : ℝ) ∧
      (∀ z ∈ S, z ≠ 0 → δ * D ≤ (hammingWeight z : ℝ)) ∧
      DenseSizes (fun n => Nonempty (ExpanderGraphAt D θ n)) := by
  obtain ⟨n, S, hDn, hn1, hdim, hdist⟩ := exists_localCode_fiber
  have hDR : (fiberDegree : ℝ) = 10 * (n : ℝ) := by
    rw [hDn]; push_cast; ring
  refine ⟨fiberDegree, fiberTheta, 1 / 10, S, fiberDegree_pos,
    le_of_lt fiberTheta_pos, fiberTheta_lt_one, by norm_num [fiberTheta], by norm_num,
    ?_, ?_, denseSizes_expanderGraphAt_fiber⟩
  · -- rate `> 1/2`: `2·(5n+1) = 10n + 2 > 10n = D`
    rw [hdim, hDR]
    push_cast
    linarith
  · -- relative distance: `(1/10)·10n = n ≤ n + 1 ≤ weight`
    intro z hz hzne
    have h := hdist z hz hzne
    have hcast : ((n : ℝ) + 1) ≤ (hammingWeight z : ℝ) := by exact_mod_cast h
    rw [hDR]
    linarith

/-! ## From dense vertex counts to dense block lengths -/

/-- **Step 1**: Tanner block codes at a dense set of block lengths. There are constants
`0 < r ≤ 1`, `0 < Δ` and `s` such that for every `ε > 0` and every large enough `N` there is a
`BlockCode r Δ s (Fin N')` with `N ≤ N' ≤ (1 + ε)·N`. The block lengths `N' = D·n'/2` inherit the
density of the vertex counts `n'`: rounding the target `N` up to `n = ⌊2N/D⌋+1` vertices costs
at most one extra edge count `D/2`, which is absorbed by requiring `N ≥ D/(ε/2)`. -/
theorem exists_tannerBlockCodes :
    ∃ (r Δ : ℝ) (s : ℕ), 0 < r ∧ r ≤ 1 ∧ 0 < Δ ∧
      ∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
        ∃ N' : ℕ, N ≤ N' ∧ (N' : ℝ) ≤ (1 + ε) * N ∧ Nonempty (BlockCode r Δ s (Fin N')) := by
  obtain ⟨D, θ, δ, S, hD, hθ0, hθ1, hθδ, hδ1, hSrate, hSdist, hsupply⟩ :=
    exists_tannerIngredients
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hKD : (Module.finrank (ZMod 2) S : ℝ) ≤ (D : ℝ) := by
    have h : Module.finrank (ZMod 2) S ≤ D := by
      have h' := Submodule.finrank_le S
      simpa using h'
    exact_mod_cast h
  refine ⟨(2 * (Module.finrank (ZMod 2) S : ℝ) - D) / D, ((δ - θ) / (1 - θ)) ^ 2,
    2 * (D - Module.finrank (ZMod 2) S), div_pos (by linarith) hDR, ?_, ?_, ?_⟩
  · rw [div_le_one hDR]; linarith
  · have h1 : 0 < (δ - θ) / (1 - θ) := div_pos (by linarith) (by linarith)
    positivity
  · intro ε hε
    set ε₁ : ℝ := min ε 1 with hε₁def
    have hε₁0 : 0 < ε₁ := lt_min hε one_pos
    have hε₁1 : ε₁ ≤ 1 := min_le_right _ _
    have hε₁ε : ε₁ ≤ ε := min_le_left _ _
    obtain ⟨n₀, hn₀⟩ := hsupply (ε₁ / 2) (by linarith)
    refine ⟨max (D * n₀) ⌈(D : ℝ) / (ε₁ / 2)⌉₊, fun N hN => ?_⟩
    have hN1 : D * n₀ ≤ N := le_trans (le_max_left _ _) hN
    have hN2 : ⌈(D : ℝ) / (ε₁ / 2)⌉₊ ≤ N := le_trans (le_max_right _ _) hN
    have hNDR : (D : ℝ) ≤ (ε₁ / 2) * N := by
      have h1 : (D : ℝ) / (ε₁ / 2) ≤ (N : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast hN2)
      rw [div_le_iff₀ (by linarith)] at h1
      linarith
    -- the vertex count `n = q + 1` with `q = ⌊2N/D⌋`
    obtain ⟨q, w, hqw, hwD⟩ : ∃ q w : ℕ, D * q + w = 2 * N ∧ w < D :=
      ⟨(2 * N) / D, (2 * N) % D, Nat.div_add_mod _ _, Nat.mod_lt _ hD⟩
    have hDq : D * (q + 1) = D * q + D := by ring
    have hA : 2 * N ≤ D * (q + 1) := by omega
    have hB : D * (q + 1) ≤ 2 * N + D := by omega
    have hC : n₀ ≤ q + 1 := by
      rcases Nat.eq_zero_or_pos n₀ with h | h
      · omega
      · have hD1 : D ≤ D * n₀ := Nat.le_mul_of_pos_right _ h
        have hmono : D * n₀ ≤ D * q → n₀ ≤ q := fun hh => Nat.le_of_mul_le_mul_left hh hD
        omega
    obtain ⟨n', hnn', hn'le, ⟨X⟩⟩ := hn₀ (q + 1) hC
    obtain ⟨B⟩ := nonempty_blockCode_of_tanner X.graph S X.witness hD hθ0 hθ1 hδ1 hθδ hSdist
    have hcard : n' * D = 2 * Fintype.card X.E := by
      have h := TannerCode.RegularGraph.card_mul_eq_two_mul_card X.graph
      rwa [X.card_V] at h
    have hcard' : D * n' = 2 * Fintype.card X.E := by rw [Nat.mul_comm]; exact hcard
    refine ⟨Fintype.card X.E, ?_, ?_, ⟨B.reindex (Fintype.equivFin X.E)⟩⟩
    · have h1 : D * (q + 1) ≤ D * n' := Nat.mul_le_mul_left _ hnn'
      omega
    · -- the multiplicative bracket
      have h2N' : (n' : ℝ) * D = 2 * (Fintype.card X.E : ℝ) := by exact_mod_cast hcard
      have hBR : (D : ℝ) * ((q : ℝ) + 1) ≤ 2 * (N : ℝ) + D := by exact_mod_cast hB
      have hn'R : (n' : ℝ) ≤ (1 + ε₁ / 2) * ((q : ℝ) + 1) := by
        have := hn'le
        push_cast at this
        exact this
      have hstep : (n' : ℝ) * D ≤ (1 + ε₁ / 2) * (2 * (N : ℝ) + D) := by
        have h1 : (n' : ℝ) * D ≤ ((1 + ε₁ / 2) * ((q : ℝ) + 1)) * D :=
          mul_le_mul_of_nonneg_right hn'R hDR.le
        nlinarith [mul_le_mul_of_nonneg_left hBR (by linarith : (0:ℝ) ≤ 1 + ε₁ / 2)]
      have hNpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
      nlinarith [hstep, h2N', hNDR, hε₁ε, hε₁1, hε₁0, hNpos]


/-! ## The assembly -/

/-- The arithmetic behind shortening at a *multiplicative* bracket: if the available length
`N' = N + x` overshoots the target `N` by at most `(r/2)·N`, then the shortened code still has
rate at least `r/2`. -/
theorem shorten_rate_ineq {r x nn : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hn : 0 ≤ nn)
    (hx : x ≤ (r / 2) * nn) : (r / 2) * nn ≤ r * (nn + x) - x := by
  nlinarith [mul_le_mul_of_nonneg_left hx (by linarith : (0:ℝ) ≤ 1 - r),
    mul_nonneg (mul_nonneg hr0.le hr0.le) hn]

/-- **Step 2, the final assembly**: constants `r, Δ > 0` and `s`, together with a block code
at *every* block length `N : ℕ`.

For `N` above the threshold `N₀` produced by `exists_tannerBlockCodes` at ratio `1 + r_T/2`,
take the Tanner code at the bracketing length `N' ∈ [N, (1+r_T/2)·N]` and shorten it down to
length exactly `N` (`BlockCode.shorten`), which costs a factor `2` in the rate
(`shorten_rate_ineq`) and in the sparsity constant. For the finitely many `N < N₀`, use the
whole space (`trivialBlockCode`), which is admissible because the fixed relative distance is
capped at `Δ ≤ 1/N₀`, so it demands only weight `≥ 1` there. -/
theorem exists_blockCodeFamily :
    ∃ (r Δ : ℝ) (s : ℕ), 0 < r ∧ 0 < Δ ∧ ∀ N : ℕ, Nonempty (BlockCode r Δ s (Fin N)) := by
  classical
  obtain ⟨rT, ΔT, sT, hrT, hrT1, hΔT, hfam⟩ := exists_tannerBlockCodes
  obtain ⟨N₁, hN₁⟩ := hfam (rT / 2) (by linarith)
  set N₀ : ℕ := N₁ + 1 with hN₀
  have hN₀pos : (0 : ℝ) < (N₀ : ℝ) := by
    have : 0 < N₀ := by omega
    exact_mod_cast this
  refine ⟨min (rT / 2) 1, min ΔT (1 / (N₀ : ℝ)), 2 * sT, lt_min (by linarith) one_pos,
    lt_min hΔT (by positivity), fun N => ?_⟩
  by_cases hN : N < N₀
  · -- Small block lengths: the whole space.
    refine ⟨trivialBlockCode (Fin N) (min_le_right _ _) ?_⟩
    have hcast : (N : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN.le
    have h1 : min ΔT (1 / (N₀ : ℝ)) ≤ 1 / (N₀ : ℝ) := min_le_right _ _
    simp only [Fintype.card_fin]
    calc min ΔT (1 / (N₀ : ℝ)) * (N : ℝ) ≤ (1 / (N₀ : ℝ)) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ 1 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_one hN₀pos]
          exact hcast
  · -- Large block lengths: Tanner at a bracketing length, then shorten.
    push Not at hN
    obtain ⟨N', hle, hup, ⟨B⟩⟩ := hN₁ N (by omega)
    have hNN' : (N : ℝ) ≤ (N' : ℝ) := by exact_mod_cast hle
    have hNpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
    have hgap : (N' : ℝ) - N ≤ (rT / 2) * N := by linarith
    have hshort : (rT / 2) * (N : ℝ) ≤ rT * (N' : ℝ) - ((N' : ℝ) - N) := by
      have h := shorten_rate_ineq (x := (N' : ℝ) - N) (nn := (N : ℝ)) hrT hrT1 hNpos hgap
      have hrw : (N : ℝ) + ((N' : ℝ) - N) = (N' : ℝ) := by ring
      rw [hrw] at h
      exact h
    have hsp : sT * N' ≤ 2 * sT * N := by
      have hN'2 : N' ≤ 2 * N := by
        have : (N' : ℝ) ≤ 2 * (N : ℝ) := by nlinarith
        exact_mod_cast this
      calc sT * N' ≤ sT * (2 * N) := Nat.mul_le_mul_left _ hN'2
        _ = 2 * sT * N := by ring
    exact ⟨(B.shorten hle hΔT.le hshort hsp).mono (min_le_left _ _) (min_le_left _ _)
      (le_refl _)⟩

end

end CodeAssembly
end
end PCP.DinurReingold
