import Hardness.FourToOne.Inner.LowRankGrassmann

/-!
# The column-space invariant, and the failure of Claim 6.56's distribution comparison

TR26-179 (Fei, Minzer and Wang, "On the Hardness of 4-to-1 Games with Perfect Completeness"),
Sections 6.5-6.6.  This file formalizes the *column-space memory* invariant `shadowColumnMemory`
and the resulting quantitative obstruction to the distribution comparison made inside the proof of
Claim 6.56 (`Hardness/FourToOne/ERRATA.md` E90).  The equations are labelled `(6.1)`-`(6.4)` in
this file's own numbering: (6.1) the dimension formula, (6.2) the invariant, (6.3) the union
bound, (6.4) the total-variation lower bound.

## What is refuted

The file refutes the stated distribution comparison, not Claim 6.56's conclusion or Theorem 1.6.
What fails is the specific step that replaces the actual flag law by "pick `Q* ≤ Q` of
codimension at most one, then sample `L` from the ordinary mixed-type level conditioned only on
`Q* ≤ L`", up to exponentially small total variation.

The failure is the loss of the condition that `L + Q` is a compatible mixed-type upper space, and
increasing `s`, `k` or `t` does not make that information disappear.  So this is not a
parameter-tuning issue: the replacement law discards a *structural* constraint, and the invariant
below detects the loss at total variation close to `1 - 2^{-q}`.  A repair that keeps the
mixed-type shadow is described in `Hardness/FourToOne/ERRATA.md` E90; it is not formalized here.

## The invariant

For a subspace `T` of matrices, `C(T) = ∑_{M ∈ T} im M` (`colSpace`).  Under the dictionary of
`Hardness.FourToOne.Inner.TripledPacket` a "matrix" is an element of `F2Vec (ι × ι)` and its
image is `LinearMap.range (bilinOfCoeff M)` (`imSpace`), a subspace of the dual
`F2Vec ι →ₗ[ZMod 2] 𝔽₂`.  With this formulation `tensorRank X` is by definition the `finrank`
of `imSpace X`, so `Remark 6.12`'s rank computation and the column-space computation are the
same calculation.  Concretely `imSpace (∑ x_m ⊗ y_m)` is the span of the
functionals of the *right* factors `y_m` when the *left* factors `x_m` are independent
(`imSpace_sum_tensorOf`); "column" here therefore means "column of the coefficient matrix read as
a functional in the second variable", which is the paper's `im M`.

`colSpaceAt c` first projects a subspace of the packet space onto its critical block `c`
(`unblock`), then takes `colSpace`.

## The dimension formula (6.1)

`dim C(T) = r_d = R(1 - 2^{-d})` for the critical-block projection of a saturated mixed-type
`d`-space, where `R = 2^{2ℓ}s` and the multiplicity at level `d` is `R/2^d`.  This is an exact
equality, with no error term and no probability in it: every parameter character that is nonzero
on `T` contributes its own independent column vectors, and restricting a saturated code to a
lower-dimensional parameter subspace gives the same formula at that dimension.  It is
`finrank_colSpace_lvec_range` (multiplicity form `(2^d - 1) * m`) and
`finrank_colSpaceAt_sigmaAdv`, with `rCol_eq_of_mul` converting to the `R(1 - 2^{-d})` form.

## Main results

* `finrank_colSpace_lvec_range`, `finrank_colSpaceAt_sigmaAdv`, `MGr.finrank_colSpaceAt`: the
  dimension formula (6.1), for advice that is `IsSaturated`
  (`Hardness.FourToOne.Inner.LowRankGrassmann`).
* `finrank_colSpaceAt_hyperplane`: the restriction form of (6.1).  A hyperplane `Q* < Q` is the
  image of a parameter hyperplane `U < 𝔽₂^q` under `Mvec`, and the general formula at a parameter
  subspace is `finrank_colSpace_lvec_on` (`dim = |act(U)|·s`); the surviving characters are
  counted by `card_hadActiveOn`, whose content is that the annihilator of a codimension-`d`
  parameter subspace has dimension `d`, proved by rank-nullity against `surjective_dotFamily`.
* `shadowColumnMemory`: the invariant (6.2), pointwise on the support of the actual flag law.
* `grProb_inf_ne_bot_le`: the union bound (6.3), with its ingredients
  `exists_linearEquiv_apply_eq` (transitivity of `GL` on nonzero vectors) and `grCard_mem_mul`
  (the double count).
* `replacementProb_le`, `tv_ge_of_colMemory`, `tv_ge_quarter`, `not_le_of_tv_gap`,
  `col_bound_le_half`: the assembly of the lower bound (6.4).
* `replacement_hyperplane_colMemory_le`: the hyperplane branch of the replacement law, and with it
  the closed-form `tv_ge_quarter_of_col_regime`.  Its two halves: the deterministic one is
  `colSpaceAt_inf_lt_of_colMemory` (property (6.2) forces `C_c(Q*) < C_c(Q) ⊓ C_c(L)`, so modulo
  `C_c(Q*)` the event is `X ⊓ Y ≠ ⊥`); the half about the law is
  `card_filter_mem_colSpaceAt_congr`, the symmetry of the conditioned family
  `{L ∈ MGr_J(ℰ', e, 2m) : Q* ≤ L}`.

  The symmetry comes from the invertible right actions `X ↦ X Rᵀ` on the critical block
  (`rowAct`, `colBlockAct`; on advice sequences, `twistAdv`).  They preserve `IsSatAdvice`, hence
  the mixed-type level (`MGr_map_colBlockAct`); those whose `R` fixes the preimage of `C_c(Q*)`
  pointwise fix `Q*` itself pointwise (`colBlockAct_eq_self_of_fixing`), hence preserve the
  conditioning; and the pointwise stabiliser of a subspace still acts transitively on the vectors
  outside it (`exists_linearEquiv_fixing_within`, a shear composed with a glued automorphism, with
  no basis and no quotient needed).  The family is not claimed to be uniform on the Grassmannian:
  `finsetProb_le_of_transitive` shows that symmetry alone already yields the union bound (6.3), by
  double counting.
-/

namespace Hardness.FourToOne.Inner

open scoped BigOperators Classical

open Games FourToOne.Outer FourToOne.Middle

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Uniform probabilities on a finite set

`finsetProb` and `condProb` are the counting probabilities of
`Hardness.FourToOne.Inner.LowRankGrassmann`.  We need two more elementary facts about them, stated
in the `ColProb` namespace. -/

namespace ColProb

/-- A counting probability is at most one. -/
theorem finsetProb_le_one {α : Type*} (S : Finset α) (E : α → Prop) : finsetProb S E ≤ 1 := by
  classical
  unfold finsetProb
  rcases Finset.eq_empty_or_nonempty S with rfl | hS
  · simp
  · rw [div_le_one (by exact_mod_cast Finset.card_pos.2 hS)]
    exact_mod_cast Finset.card_filter_le _ _

/-- If every element of `S` satisfies `E` and `S` is nonempty, then `E` has probability one. -/
theorem finsetProb_eq_one {α : Type*} {S : Finset α} {E : α → Prop} (hS : S.Nonempty)
    (hE : ∀ x ∈ S, E x) : finsetProb S E = 1 := by
  classical
  unfold finsetProb
  rw [Finset.filter_true_of_mem hE, div_self]
  exact_mod_cast (Finset.card_pos.2 hS).ne'

end ColProb

open ColProb

/-! ## The column space `C(T)` -/

/-- The image `im M` of a single matrix `M ∈ 𝔽₂^ι ⊗ 𝔽₂^ι`, i.e. the range of the bilinear form
with coefficient matrix `M`, read inside the dual space `(𝔽₂^ι)^*`.  By definition
`Module.finrank (imSpace X) = tensorRank X`. -/
def imSpace (X : F2Vec (ι × ι)) : Submodule (ZMod 2) (F2Vec ι →ₗ[ZMod 2] ZMod 2) :=
  LinearMap.range (bilinOfCoeff X)

theorem finrank_imSpace (X : F2Vec (ι × ι)) :
    Module.finrank (ZMod 2) (imSpace X) = tensorRank X := rfl

/-- **The column-space invariant**: `C(T) = ∑_{M ∈ T} im M`, the span of the images
(equivalently, of all the columns) of all the matrices in the subspace `T`. -/
def colSpace (T : Submodule (ZMod 2) (F2Vec (ι × ι))) :
    Submodule (ZMod 2) (F2Vec ι →ₗ[ZMod 2] ZMod 2) :=
  ⨆ M : T, imSpace (M : F2Vec (ι × ι))

theorem imSpace_le_colSpace {T : Submodule (ZMod 2) (F2Vec (ι × ι))} {M : F2Vec (ι × ι)}
    (hM : M ∈ T) : imSpace M ≤ colSpace T :=
  le_iSup (fun M : T => imSpace (M : F2Vec (ι × ι))) ⟨M, hM⟩

theorem colSpace_le_iff {T : Submodule (ZMod 2) (F2Vec (ι × ι))}
    {S : Submodule (ZMod 2) (F2Vec ι →ₗ[ZMod 2] ZMod 2)} :
    colSpace T ≤ S ↔ ∀ M ∈ T, imSpace M ≤ S := by
  constructor
  · intro h M hM
    exact le_trans (imSpace_le_colSpace hM) h
  · intro h
    exact iSup_le fun M => h (M : F2Vec (ι × ι)) M.2

/-- `C(·)` is monotone. -/
theorem colSpace_mono {T T' : Submodule (ZMod 2) (F2Vec (ι × ι))} (h : T ≤ T') :
    colSpace T ≤ colSpace T' :=
  colSpace_le_iff.2 fun _ hM => imSpace_le_colSpace (h hM)

/-- `C(·)` of the range of a linear map is the supremum of the images of the values. -/
theorem colSpace_range {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (f : M →ₗ[ZMod 2] F2Vec (ι × ι)) :
    colSpace (LinearMap.range f) = ⨆ u : M, imSpace (f u) := by
  refine le_antisymm (colSpace_le_iff.2 ?_) (iSup_le fun u => ?_)
  · rintro N ⟨u, rfl⟩
    exact le_iSup (fun u : M => imSpace (f u)) u
  · exact imSpace_le_colSpace ⟨u, rfl⟩

/-! ### The critical-block projection

The invariant is applied to the *critical block* of a mixed-type space: the matrices
`Lvec(A_c, d, u)` sitting in the block `c ∈ J`.  `unblock c` is the coordinate projection of
`𝒱(ℰ')`'s ambient space onto that block, left inverse to `block c`. -/

/-- The projection of a packet vector onto its `j`-th block, left inverse to `block j`. -/
def unblock {t : ℕ} (j : Fin t) : F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] F2Vec (ι × ι) where
  toFun Z := fun p => Z (j, p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem unblock_apply {t : ℕ} (j : Fin t) (Z : F2Vec (Fin t × ι × ι)) (p : ι × ι) :
    unblock j Z p = Z (j, p) := rfl

@[simp] theorem unblock_block_self {t : ℕ} (j : Fin t) (X : F2Vec (ι × ι)) :
    unblock j (block j X) = X := by funext p; simp

theorem unblock_block_of_ne {t : ℕ} {j k : Fin t} (h : j ≠ k) (X : F2Vec (ι × ι)) :
    unblock j (block k X) = 0 := by funext p; simp [h]

/-- **The critical-block column space**: `C_c(T) = C(π_c T)`, where `π_c` projects a subspace of
the packet space onto its `c`-th block. -/
def colSpaceAt {t : ℕ} (c : Fin t) (T : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) :
    Submodule (ZMod 2) (F2Vec ι →ₗ[ZMod 2] ZMod 2) :=
  colSpace (T.map (unblock c))

theorem colSpaceAt_mono {t : ℕ} (c : Fin t)
    {T T' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (h : T ≤ T') :
    colSpaceAt c T ≤ colSpaceAt c T' :=
  colSpace_mono (Submodule.map_mono h)

/-- The critical block of `Mvec_J(𝒜, u)` is `Lvec(A_c, ℓ, u)`: the non-critical summands sit in
blocks `j ≠ c`, and the critical summands at `c' ≠ c` likewise. -/
theorem unblock_Mvec {t ℓ q : ℕ} {J : Finset (Fin t)} {c : Fin t} (hc : c ∈ J) (s : ℕ)
    (A : MixedAdvice ι t ℓ q) (u : F2Vec (Fin ℓ)) :
    unblock c (Mvec J s A u) = Lvec ℓ s (A.vec c) u := by
  classical
  rw [Mvec, map_add, map_sum, map_sum]
  have h₁ : ∑ c' ∈ J, unblock c (block c' (Lvec ℓ s (A.vec c') u))
      = Lvec ℓ s (A.vec c) u := by
    rw [Finset.sum_eq_single c]
    · exact unblock_block_self c _
    · intro c' _ hc'
      exact unblock_block_of_ne (Ne.symm hc') _
    · intro h; exact absurd hc h
  have h₂ : ∑ j ∈ Jᶜ, unblock c (block j (∑ b : Fin ℓ, u b • A.tensor j b)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_compl] at hj
    refine unblock_block_of_ne (fun h => hj ?_) _
    subst h
    exact hc
  rw [h₁, h₂, add_zero]

/-- The critical block of `σ(𝒜)` is the whole `Lvec` family of the critical component `A_c`. -/
theorem map_unblock_sigmaAdv {t ℓ q : ℕ} {J : Finset (Fin t)} {c : Fin t} (hc : c ∈ J) (s : ℕ)
    (A : MixedAdvice ι t ℓ q) :
    (sigmaAdv J s A).map (unblock c) = LinearMap.range (lvecLin ℓ s (A.vec c)) := by
  rw [sigmaAdv, ← LinearMap.range_comp]
  refine le_antisymm ?_ ?_
  · rintro z ⟨u, rfl⟩
    exact ⟨u, by rw [lvecLin_apply, LinearMap.comp_apply, mvecLin_apply, unblock_Mvec hc]⟩
  · rintro z ⟨u, rfl⟩
    exact ⟨u, by rw [LinearMap.comp_apply, mvecLin_apply, unblock_Mvec hc, lvecLin_apply]⟩

/-- `C_c(σ(𝒜)) = ∑_u im Lvec(A_c, ℓ, u)`. -/
theorem colSpaceAt_sigmaAdv {t ℓ q : ℕ} {J : Finset (Fin t)} {c : Fin t} (hc : c ∈ J) (s : ℕ)
    (A : MixedAdvice ι t ℓ q) :
    colSpaceAt c (sigmaAdv J s A) = ⨆ u : F2Vec (Fin ℓ), imSpace (Lvec ℓ s (A.vec c) u) := by
  rw [colSpaceAt, map_unblock_sigmaAdv hc, colSpace_range]
  exact iSup_congr fun u => by rw [lvecLin_apply]

/-! ## The dimension formula (6.1)

`dim C(T) = r_d = R(1 - 2^{-d})` for the critical-block projection of a saturated mixed-type
`d`-space.  This is an exact identity: no probability and no error term enter it.  The mechanism is
the canonical form of a saturated critical block,
`φ(u) = ∑_{a ≠ 0} ∑_{j ≤ R/2^d} a(u) x_{a,j} y_{a,j}ᵀ`, together with the observation that
spanning over all `u` activates *every* nonzero character `a`, so that each of the `(2^d - 1)` a's
contributes its own `R/2^d` independent column directions. -/

/-- The image of a sum of pure tensors whose *left* factors are linearly independent is the span
of the functionals of the *right* factors. -/
theorem imSpace_sum_tensorOf {σ : Type*} [Fintype σ] [DecidableEq σ] (x y : σ → F2Vec ι)
    (hx : LinearIndependent (ZMod 2) x) :
    imSpace (∑ m : σ, tensorOf (x m) (y m))
      = Submodule.span (ZMod 2) (Set.range fun m : σ => funOfCoeff (y m)) := by
  classical
  set α : F2Vec ι →ₗ[ZMod 2] (σ → ZMod 2) := LinearMap.pi fun m => funOfCoeff (x m) with hα
  set β : (σ → ZMod 2) →ₗ[ZMod 2] (F2Vec ι →ₗ[ZMod 2] ZMod 2) :=
    ∑ m : σ, (LinearMap.proj m).smulRight (funOfCoeff (y m)) with hβ
  have hβapply : ∀ c : σ → ZMod 2, β c = ∑ m : σ, c m • funOfCoeff (y m) := by
    intro c
    simp only [hβ, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
  have hfeq : bilinOfCoeff (∑ m : σ, tensorOf (x m) (y m)) = β.comp α := by
    have hlin : bilinOfCoeff (∑ m : σ, tensorOf (x m) (y m))
        = ∑ m : σ, bilinOfCoeff (tensorOf (x m) (y m)) := by
      have h := map_sum (tensorEquivBilin (ι := ι))
        (fun m : σ => tensorOf (x m) (y m)) Finset.univ
      simp only [tensorEquivBilin_apply] at h
      exact h
    refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
    rw [hlin]
    simp only [LinearMap.sum_apply, bilinOfCoeff_tensorOf, LinearMap.comp_apply, hβ, hα,
      LinearMap.smulRight_apply, LinearMap.proj_apply, LinearMap.pi_apply, smul_eq_mul,
      LinearMap.smul_apply]
  have hαsurj : Function.Surjective α := surjective_dotFamily hx
  rw [imSpace, hfeq, LinearMap.range_comp, LinearMap.range_eq_top.2 hαsurj, Submodule.map_top]
  refine le_antisymm ?_ ?_
  · rintro z ⟨c, rfl⟩
    rw [hβapply]
    exact Submodule.sum_mem _ fun m _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  · rw [Submodule.span_le]
    rintro z ⟨m, rfl⟩
    refine ⟨Pi.single m 1, ?_⟩
    rw [hβapply, Finset.sum_eq_single m]
    · simp
    · intro m' _ hm'; simp [Pi.single_apply, hm']
    · intro h; exact absurd (Finset.mem_univ m) h

/-- `Finset`-indexed form of `imSpace_sum_tensorOf`. -/
theorem imSpace_sum_tensorOf_finset {κ : Type*} [DecidableEq κ] (S : Finset κ)
    (x y : κ → F2Vec ι) (hx : LinearIndependent (ZMod 2) fun m : S => x (m : κ)) :
    imSpace (∑ m ∈ S, tensorOf (x m) (y m))
      = Submodule.span (ZMod 2) ((fun m => funOfCoeff (y m)) '' (S : Set κ)) := by
  classical
  rw [← Finset.sum_coe_sort S (fun m => tensorOf (x m) (y m)),
    imSpace_sum_tensorOf (fun m : S => x (m : κ)) (fun m : S => y (m : κ)) hx,
    Set.image_eq_range]
  rfl

/-- For a nonzero index `k < 2^ℓ` there is a parameter `u` with `Had_ℓ(u, k) = 1`: every nonzero
character of `𝔽₂^ℓ` is activated by some `u`.  This is the "every nonzero character contributes"
step of the dimension formula. -/
theorem exists_Had_eq_one {ℓ k : ℕ} (hk0 : k ≠ 0) (hk : k < 2 ^ ℓ) :
    ∃ u : F2Vec (Fin ℓ), Had ℓ u k = 1 := by
  classical
  have hzmod : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  obtain ⟨b, hb⟩ : ∃ b : Fin ℓ, bitsOf ℓ k b ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    refine hk0 (eq_of_forall_bit_eq ℓ k 0 hk (Nat.two_pow_pos ℓ) fun c hc => ?_)
    have h : ((k / 2 ^ c : ℕ) : ZMod 2) = ((0 : ℕ) : ZMod 2) := by
      simpa [bitsOf, Bit] using hcon ⟨c, hc⟩
    simpa using (natCast_zmod_two_eq_iff _ _).1 h
  have hb1 : bitsOf ℓ k b = 1 := hzmod _ hb
  refine ⟨stdBasis (Fin.rev b), ?_⟩
  rw [Had_eq_dot]
  rw [Finset.sum_eq_single b]
  · rw [stdBasis_apply, if_pos rfl, one_mul, hb1]
  · intro c _ hc
    rw [stdBasis_apply, if_neg (fun h => hc (by simpa using congrArg Fin.rev h)), zero_mul]
  · intro h; exact absurd (Finset.mem_univ b) h

/-! ### The canonical form of a saturated critical block -/

/-- The set of characters *activated* by the parameter `u`: the indices `i` whose Hadamard
coefficient `Had_ℓ(u, 2^ℓ - i - 1)` equals `1` in Equation (6.1). -/
def hadActive (ℓ : ℕ) (u : F2Vec (Fin ℓ)) : Finset ℕ :=
  (Finset.range (2 ^ ℓ - 1)).filter fun i => Had ℓ u (2 ^ ℓ - i - 1) = 1

/-- The left factors `x_{a,j}` of the canonical form of a critical block. -/
def lvecLeft {q : ℕ} (s : ℕ) (A : Fin q → F2Vec ι) (p : ℕ × ℕ) : F2Vec ι :=
  advEntry A (2 * s * p.1 + 2 * p.2)

/-- The right factors `y_{a,j}` of the canonical form of a critical block: these are the vectors
whose functionals span the column space. -/
def lvecRight {q : ℕ} (s : ℕ) (A : Fin q → F2Vec ι) (p : ℕ × ℕ) : F2Vec ι :=
  advEntry A (2 * s * p.1 + 2 * p.2 + 1)

/-- The full index set `{(a, j) : a ≠ 0, j ≤ s}` of the canonical form at parameter dimension
`ℓ` and multiplicity `s`; it has `(2^ℓ - 1)·s` elements. -/
def lvecIndex (ℓ s : ℕ) : Finset (ℕ × ℕ) := Finset.range (2 ^ ℓ - 1) ×ˢ Finset.range s

theorem card_lvecIndex (ℓ s : ℕ) : (lvecIndex ℓ s).card = (2 ^ ℓ - 1) * s := by
  rw [lvecIndex, Finset.card_product, Finset.card_range, Finset.card_range]

theorem hadActive_prod_subset (ℓ s : ℕ) (u : F2Vec (Fin ℓ)) :
    hadActive ℓ u ×ˢ Finset.range s ⊆ lvecIndex ℓ s :=
  Finset.product_subset_product (Finset.filter_subset _ _) (le_refl _)

/-- **The canonical form of Equation (6.1)**: `Lvec(A, ℓ, u) = ∑_{a ∈ act(u)} ∑_{j < s}
x_{a,j} ⊗ y_{a,j}`.  Only the characters activated by `u` contribute. -/
theorem Lvec_canonical (ℓ s : ℕ) {q : ℕ} (A : Fin q → F2Vec ι) (u : F2Vec (Fin ℓ)) :
    Lvec ℓ s A u
      = ∑ p ∈ hadActive ℓ u ×ˢ Finset.range s,
          tensorOf (lvecLeft s A p) (lvecRight s A p) := by
  classical
  have hzmod : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hsplit : Lvec ℓ s A u = ∑ i ∈ hadActive ℓ u, lvecBlock s A i := by
    rw [hadActive, Finset.sum_filter, Lvec]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hzmod (Had ℓ u (2 ^ ℓ - i - 1)) with h | h <;> rw [h] <;> simp
  rw [hsplit, Finset.sum_product]
  exact Finset.sum_congr rfl fun i _ => rfl

/-- The index map `(a, j) ↦ s·a + j` embeds the canonical index set into the range over which
`IsSaturated` asserts independence. -/
theorem lvecIdx_lt {ℓ s : ℕ} {p : ℕ × ℕ} (hp : p ∈ lvecIndex ℓ s) :
    s * p.1 + p.2 < s * (2 ^ ℓ - 1) := by
  rw [lvecIndex, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
  calc s * p.1 + p.2 < s * p.1 + s := by omega
    _ = s * (p.1 + 1) := by ring
    _ ≤ s * (2 ^ ℓ - 1) := Nat.mul_le_mul_left _ (by omega)

/-- The `x`-vectors of the canonical form are linearly independent on any sub-family of the
canonical index set, for a saturated advice component. -/
theorem linearIndependent_lvecLeft {ℓ s q : ℕ} {A : Fin q → F2Vec ι} (hA : IsSaturated ℓ s A)
    {S : Finset (ℕ × ℕ)} (hS : S ⊆ lvecIndex ℓ s) :
    LinearIndependent (ZMod 2) fun p : S => lvecLeft s A (p : ℕ × ℕ) := by
  classical
  let g : ↥S → Fin (s * (2 ^ ℓ - 1)) :=
    fun p => ⟨s * (p : ℕ × ℕ).1 + (p : ℕ × ℕ).2, lvecIdx_lt (hS p.2)⟩
  have hginj : Function.Injective g := by
    rintro ⟨p, hp⟩ ⟨p', hp'⟩ heq
    have h1 := hS hp
    have h2 := hS hp'
    rw [lvecIndex, Finset.mem_product, Finset.mem_range, Finset.mem_range] at h1 h2
    have hs : 0 < s := by omega
    have hval : s * p.1 + p.2 = s * p'.1 + p'.2 := by
      simpa [g, Fin.mk.injEq] using heq
    have e1 : p.1 = p'.1 := by
      have hd := congrArg (fun n : ℕ => n / s) hval
      simpa [Nat.mul_add_div hs, Nat.div_eq_of_lt h1.2, Nat.div_eq_of_lt h2.2] using hd
    have e2 : p.2 = p'.2 := by rw [e1] at hval; omega
    exact Subtype.ext (Prod.ext e1 e2)
  have hfun : ((fun m : Fin (s * (2 ^ ℓ - 1)) => advEntry A (2 * (m : ℕ))) ∘ g)
      = fun p : S => lvecLeft s A (p : ℕ × ℕ) := by
    funext p
    simp only [Function.comp_apply, g, lvecLeft]
    congr 1
    ring
  rw [← hfun]
  exact hA.1.comp g hginj

/-- The `y`-vectors of the canonical form are linearly independent on any sub-family of the
canonical index set, for a saturated advice component. -/
theorem linearIndependent_lvecRight {ℓ s q : ℕ} {A : Fin q → F2Vec ι} (hA : IsSaturated ℓ s A)
    {S : Finset (ℕ × ℕ)} (hS : S ⊆ lvecIndex ℓ s) :
    LinearIndependent (ZMod 2) fun p : S => lvecRight s A (p : ℕ × ℕ) := by
  classical
  let g : ↥S → Fin (s * (2 ^ ℓ - 1)) :=
    fun p => ⟨s * (p : ℕ × ℕ).1 + (p : ℕ × ℕ).2, lvecIdx_lt (hS p.2)⟩
  have hginj : Function.Injective g := by
    rintro ⟨p, hp⟩ ⟨p', hp'⟩ heq
    have h1 := hS hp
    have h2 := hS hp'
    rw [lvecIndex, Finset.mem_product, Finset.mem_range, Finset.mem_range] at h1 h2
    have hs : 0 < s := by omega
    have hval : s * p.1 + p.2 = s * p'.1 + p'.2 := by
      simpa [g, Fin.mk.injEq] using heq
    have e1 : p.1 = p'.1 := by
      have hd := congrArg (fun n : ℕ => n / s) hval
      simpa [Nat.mul_add_div hs, Nat.div_eq_of_lt h1.2, Nat.div_eq_of_lt h2.2] using hd
    have e2 : p.2 = p'.2 := by rw [e1] at hval; omega
    exact Subtype.ext (Prod.ext e1 e2)
  have hfun : ((fun m : Fin (s * (2 ^ ℓ - 1)) => advEntry A (2 * (m : ℕ) + 1)) ∘ g)
      = fun p : S => lvecRight s A (p : ℕ × ℕ) := by
    funext p
    simp only [Function.comp_apply, g, lvecRight]
    congr 2
    ring
  rw [← hfun]
  exact hA.2.comp g hginj

/-- The image of a single critical-block matrix: the span of the functionals of the `y`-vectors
attached to the characters activated by `u`. -/
theorem imSpace_Lvec {ℓ s q : ℕ} {A : Fin q → F2Vec ι} (hA : IsSaturated ℓ s A)
    (u : F2Vec (Fin ℓ)) :
    imSpace (Lvec ℓ s A u)
      = Submodule.span (ZMod 2)
          ((fun p => funOfCoeff (lvecRight s A p)) ''
            ((hadActive ℓ u ×ˢ Finset.range s : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) := by
  classical
  rw [Lvec_canonical ℓ s A u,
    imSpace_sum_tensorOf_finset _ (lvecLeft s A) (lvecRight s A)
      (linearIndependent_lvecLeft hA (hadActive_prod_subset ℓ s u))]

/-- **The column space of a saturated critical block**: spanning over *all* parameters `u`
activates every nonzero character, so `C` is the span of the functionals of **all** the
`(2^ℓ - 1)·s` `y`-vectors. -/
theorem colSpace_lvec_range {ℓ s q : ℕ} {A : Fin q → F2Vec ι} (hA : IsSaturated ℓ s A) :
    (⨆ u : F2Vec (Fin ℓ), imSpace (Lvec ℓ s A u))
      = Submodule.span (ZMod 2)
          ((fun p => funOfCoeff (lvecRight s A p)) '' (lvecIndex ℓ s : Set (ℕ × ℕ))) := by
  classical
  refine le_antisymm (iSup_le fun u => ?_) ?_
  · rw [imSpace_Lvec hA u]
    exact Submodule.span_mono (Set.image_mono
      (by exact_mod_cast Finset.coe_subset.2 (hadActive_prod_subset ℓ s u)))
  · rw [Submodule.span_le]
    rintro z ⟨p, hp, rfl⟩
    have hp' : p ∈ lvecIndex ℓ s := hp
    rw [lvecIndex, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp'
    obtain ⟨u, hu⟩ := exists_Had_eq_one (ℓ := ℓ) (k := 2 ^ ℓ - p.1 - 1)
      (by have := Nat.one_le_two_pow (n := ℓ); omega)
      (by have := Nat.one_le_two_pow (n := ℓ); omega)
    have hmem : p ∈ hadActive ℓ u ×ˢ Finset.range s := by
      rw [Finset.mem_product, hadActive, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
      exact ⟨⟨hp'.1, hu⟩, hp'.2⟩
    have : funOfCoeff (lvecRight s A p) ∈ imSpace (Lvec ℓ s A u) := by
      rw [imSpace_Lvec hA u]
      exact Submodule.subset_span ⟨p, hmem, rfl⟩
    exact le_iSup (fun u : F2Vec (Fin ℓ) => imSpace (Lvec ℓ s A u)) u this

/-- **The dimension formula (6.1), multiplicity form.**  For a saturated critical block with
parameter dimension `ℓ` and multiplicity `s`, `dim C = (2^ℓ - 1)·s`. -/
theorem finrank_colSpace_lvec_range {ℓ s q : ℕ} {A : Fin q → F2Vec ι} (hA : IsSaturated ℓ s A) :
    Module.finrank (ZMod 2) ↥(⨆ u : F2Vec (Fin ℓ), imSpace (Lvec ℓ s A u))
      = (2 ^ ℓ - 1) * s := by
  classical
  have hind : LinearIndependent (ZMod 2)
      fun p : (lvecIndex ℓ s : Finset (ℕ × ℕ)) => funOfCoeff (lvecRight s A (p : ℕ × ℕ)) := by
    have h := (linearIndependent_lvecRight hA (S := lvecIndex ℓ s) (le_refl _)).map'
      (funOfCoeffLin (ι := ι)) (LinearMap.ker_eq_bot.2 funOfCoeffLin_injective)
    exact h
  have hrange : ((fun p => funOfCoeff (lvecRight s A p)) '' (lvecIndex ℓ s : Set (ℕ × ℕ)))
      = Set.range fun p : (lvecIndex ℓ s : Finset (ℕ × ℕ)) =>
          funOfCoeff (lvecRight s A (p : ℕ × ℕ)) := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨(p : ℕ × ℕ), p.2, rfl⟩
  rw [colSpace_lvec_range hA, hrange, finrank_span_eq_card hind, Fintype.card_coe,
    card_lvecIndex]

/-- **The dimension formula (6.1) for a mixed-type space.**  The critical-block column space of
`σ(𝒜)`, for a saturated mixed-type advice sequence of parameters `(ℓ, s)`, has dimension exactly
`(2^ℓ - 1)·s`. -/
theorem finrank_colSpaceAt_sigmaAdv {t ℓ s q : ℕ} {J : Finset (Fin t)} {c : Fin t} (hc : c ∈ J)
    {Es : Fin t → Finset ι} {A : MixedAdvice ι t ℓ q} (hA : IsSatAdvice ℓ s J Es A) :
    Module.finrank (ZMod 2) (colSpaceAt c (sigmaAdv J s A)) = (2 ^ ℓ - 1) * s := by
  rw [colSpaceAt_sigmaAdv hc, finrank_colSpace_lvec_range (hA.2 c hc)]

/-- **The dimension formula (6.1) for a vertex of the mixed-type Grassmann graph**: every
`L ∈ MGr_J(ℰ', ℓ, s)` has `dim C_c(L) = (2^ℓ - 1)·s` at every critical index `c ∈ J`. -/
theorem MGr.finrank_colSpaceAt {t ℓ s : ℕ} {J : Finset (Fin t)} {c : Fin t} (hc : c ∈ J)
    {Es : Fin t → Finset ι} {L : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hL : MGr J Es ℓ s L) :
    Module.finrank (ZMod 2) (colSpaceAt c L) = (2 ^ ℓ - 1) * s := by
  obtain ⟨A, hA, rfl⟩ := hL
  exact finrank_colSpaceAt_sigmaAdv hc hA

/-! ### The dimension formula (6.1) restricted to a parameter subspace

Replacing the full parameter space `𝔽₂^ℓ` by a subspace `U ≤ 𝔽₂^ℓ` keeps exactly the characters
that `U` does *not* annihilate, and those still contribute their own independent column directions.
A subspace of codimension `d` annihilates exactly `2^d` characters (the trivial one included), so
the count drops from `2^ℓ - 1` to `2^ℓ - 2^d`.  At a hyperplane (`d = 1`) this is
`(2^ℓ - 2)·s = (2^{ℓ-1} - 1)·(2s)`, i.e. the *same* formula at parameter dimension `ℓ - 1` and
multiplicity `2s` — this is the sense in which "restricting a saturated code to a lower-dimensional
parameter subspace gives exactly the same formula". -/

/-- The characters activated by *some* parameter of a subspace `U ≤ 𝔽₂^ℓ`: the index set of
Equation (6.1) for the restriction of a saturated critical block to the parameter subspace `U`.
For `U = ⊤` it is all of `{0, …, 2^ℓ - 2}`. -/
def hadActiveOn (ℓ : ℕ) (U : Submodule (ZMod 2) (F2Vec (Fin ℓ))) : Finset ℕ := by
  classical
  exact (Finset.range (2 ^ ℓ - 1)).filter fun i => ∃ u ∈ U, Had ℓ u (2 ^ ℓ - i - 1) = 1

theorem mem_hadActiveOn {ℓ : ℕ} {U : Submodule (ZMod 2) (F2Vec (Fin ℓ))} {i : ℕ} :
    i ∈ hadActiveOn ℓ U ↔ i < 2 ^ ℓ - 1 ∧ ∃ u ∈ U, Had ℓ u (2 ^ ℓ - i - 1) = 1 := by
  classical
  rw [hadActiveOn, Finset.mem_filter, Finset.mem_range]

/-- Every character activated by a single `u ∈ U` is activated by `U`. -/
theorem hadActive_subset_hadActiveOn {ℓ : ℕ} {U : Submodule (ZMod 2) (F2Vec (Fin ℓ))}
    {u : F2Vec (Fin ℓ)} (hu : u ∈ U) : hadActive ℓ u ⊆ hadActiveOn ℓ U := by
  intro i hi
  rw [hadActive, Finset.mem_filter, Finset.mem_range] at hi
  exact mem_hadActiveOn.2 ⟨hi.1, u, hu, hi.2⟩

theorem hadActiveOn_prod_subset (ℓ s : ℕ) (U : Submodule (ZMod 2) (F2Vec (Fin ℓ))) :
    hadActiveOn ℓ U ×ˢ Finset.range s ⊆ lvecIndex ℓ s :=
  Finset.product_subset_product
    (fun _ hi => Finset.mem_range.2 (mem_hadActiveOn.1 hi).1) (le_refl _)

/-- `C(·)` of the image of a subspace is the supremum of the images of its elements. -/
theorem colSpace_map {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (g : M →ₗ[ZMod 2] F2Vec (ι × ι)) (U : Submodule (ZMod 2) M) :
    colSpace (U.map g) = ⨆ u : U, imSpace (g (u : M)) := by
  have h : U.map g = LinearMap.range (g ∘ₗ U.subtype) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [h, colSpace_range]
  rfl

/-- **The restricted form of the canonical-form span.**  Spanning over the parameters of `U`
activates exactly the characters of `hadActiveOn ℓ U`, so the column space is the span of the
functionals of the corresponding `y`-vectors. -/
theorem colSpace_lvec_on {ℓ s q : ℕ} {A : Fin q → F2Vec ι} (hA : IsSaturated ℓ s A)
    (U : Submodule (ZMod 2) (F2Vec (Fin ℓ))) :
    (⨆ u : U, imSpace (Lvec ℓ s A (u : F2Vec (Fin ℓ))))
      = Submodule.span (ZMod 2)
          ((fun p => funOfCoeff (lvecRight s A p)) ''
            ((hadActiveOn ℓ U ×ˢ Finset.range s : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) := by
  classical
  refine le_antisymm (iSup_le fun u => ?_) ?_
  · rw [imSpace_Lvec hA (u : F2Vec (Fin ℓ))]
    refine Submodule.span_mono (Set.image_mono ?_)
    exact_mod_cast Finset.coe_subset.2
      (Finset.product_subset_product (hadActive_subset_hadActiveOn u.2) (le_refl _))
  · rw [Submodule.span_le]
    rintro z ⟨p, hp, rfl⟩
    have hp' : p ∈ hadActiveOn ℓ U ×ˢ Finset.range s := hp
    rw [Finset.mem_product] at hp'
    obtain ⟨hlt, u, huU, hu⟩ := mem_hadActiveOn.1 hp'.1
    have hmem : p ∈ hadActive ℓ u ×ˢ Finset.range s := by
      rw [Finset.mem_product, hadActive, Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨hlt, hu⟩, hp'.2⟩
    have hz : funOfCoeff (lvecRight s A p) ∈ imSpace (Lvec ℓ s A u) := by
      rw [imSpace_Lvec hA u]
      exact Submodule.subset_span ⟨p, hmem, rfl⟩
    exact le_iSup (fun u : U => imSpace (Lvec ℓ s A (u : F2Vec (Fin ℓ)))) ⟨u, huU⟩ hz

/-- **The dimension formula (6.1), restricted to a parameter subspace.**  For a saturated critical
block with parameter dimension `ℓ` and multiplicity `s`, spanning only over the parameters of
`U ≤ 𝔽₂^ℓ` gives a column space of dimension `|act(U)|·s`. -/
theorem finrank_colSpace_lvec_on {ℓ s q : ℕ} {A : Fin q → F2Vec ι} (hA : IsSaturated ℓ s A)
    (U : Submodule (ZMod 2) (F2Vec (Fin ℓ))) :
    Module.finrank (ZMod 2) ↥(⨆ u : U, imSpace (Lvec ℓ s A (u : F2Vec (Fin ℓ))))
      = (hadActiveOn ℓ U).card * s := by
  classical
  have hind : LinearIndependent (ZMod 2)
      fun p : (hadActiveOn ℓ U ×ˢ Finset.range s : Finset (ℕ × ℕ)) =>
        funOfCoeff (lvecRight s A (p : ℕ × ℕ)) := by
    have h := (linearIndependent_lvecRight hA (S := hadActiveOn ℓ U ×ˢ Finset.range s)
      (hadActiveOn_prod_subset ℓ s U)).map'
      (funOfCoeffLin (ι := ι)) (LinearMap.ker_eq_bot.2 funOfCoeffLin_injective)
    exact h
  have hrange : ((fun p => funOfCoeff (lvecRight s A p)) ''
      ((hadActiveOn ℓ U ×ˢ Finset.range s : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)))
      = Set.range fun p : (hadActiveOn ℓ U ×ˢ Finset.range s : Finset (ℕ × ℕ)) =>
          funOfCoeff (lvecRight s A (p : ℕ × ℕ)) := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨(p : ℕ × ℕ), p.2, rfl⟩
  rw [colSpace_lvec_on hA U, hrange, finrank_span_eq_card hind, Fintype.card_coe,
    Finset.card_product, Finset.card_range]

/-! ### Counting the characters a parameter subspace activates -/

/-- Reversal of the parameter coordinates, `u ↦ u ∘ rev`: the change of variable that turns
`Had_ℓ(u,i)` into the dot product `⟨u ∘ rev, bitsOf ℓ i⟩` of `Had_eq_dot`. -/
def revLin (ℓ : ℕ) : F2Vec (Fin ℓ) →ₗ[ZMod 2] F2Vec (Fin ℓ) where
  toFun u := fun c => u (Fin.rev c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem revLin_apply (ℓ : ℕ) (u : F2Vec (Fin ℓ)) (c : Fin ℓ) :
    revLin ℓ u c = u (Fin.rev c) := rfl

theorem revLin_injective (ℓ : ℕ) : Function.Injective (revLin ℓ) := by
  intro u v h
  funext b
  simpa [Fin.rev_rev] using congrFun h (Fin.rev b)

/-- `Had_ℓ(u,i)` is the dot product of the reversed parameter against the binary expansion. -/
theorem Had_eq_funOfCoeff (ℓ : ℕ) (u : F2Vec (Fin ℓ)) (i : ℕ) :
    Had ℓ u i = funOfCoeff (revLin ℓ u) (bitsOf ℓ i) := by
  rw [Had_eq_dot, funOfCoeff_apply]
  rfl

theorem bitsOf_zero (ℓ : ℕ) : bitsOf ℓ 0 = 0 := by
  funext b
  simp [bitsOf]

/-- **The character count of the restricted dimension formula (6.1).**  A parameter subspace
`U ≤ 𝔽₂^ℓ` of codimension `d` annihilates exactly `2^d` characters — the annihilator is the kernel
of the dot-product map against a basis of `U`, which is onto — so `U` activates `2^ℓ - 2^d` of
them.  At a hyperplane (`d = 1`) this is `2^ℓ - 2`. -/
theorem card_hadActiveOn {ℓ d : ℕ} {U : Submodule (ZMod 2) (F2Vec (Fin ℓ))}
    (hU : Module.finrank (ZMod 2) ↥U + d = ℓ) :
    (hadActiveOn ℓ U).card = 2 ^ ℓ - 2 ^ d := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank (ZMod 2) ↥U = n := ⟨_, rfl⟩
  let b : Module.Basis (Fin n) (ZMod 2) ↥U := Module.finBasisOfFinrankEq (ZMod 2) ↥U hn
  set x : Fin n → F2Vec (Fin ℓ) := fun m => revLin ℓ ((b m : F2Vec (Fin ℓ))) with hxdef
  have hxind : LinearIndependent (ZMod 2) x := by
    have h1 : LinearIndependent (ZMod 2) fun m : Fin n => ((b m : ↥U) : F2Vec (Fin ℓ)) :=
      b.linearIndependent.map' U.subtype (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    exact h1.map' (revLin ℓ) (LinearMap.ker_eq_bot.2 (revLin_injective ℓ))
  set Φ : F2Vec (Fin ℓ) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    LinearMap.pi fun m => funOfCoeff (x m) with hΦdef
  have hΦapply : ∀ (v : F2Vec (Fin ℓ)) (m : Fin n), Φ v m = funOfCoeff (x m) v := fun _ _ => rfl
  have hΦsurj : Function.Surjective Φ := surjective_dotFamily hxind
  -- the span of the basis, pushed into the ambient parameter space
  have hspan : Submodule.span (ZMod 2) (Set.range fun m : Fin n => ((b m : ↥U) : F2Vec (Fin ℓ)))
      = U := by
    have h1 : Submodule.map U.subtype (Submodule.span (ZMod 2) (Set.range b))
        = Submodule.map U.subtype ⊤ := by rw [b.span_eq]
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at h1
    have h2 : (Set.range fun m : Fin n => ((b m : ↥U) : F2Vec (Fin ℓ)))
        = (U.subtype '' Set.range (b : Fin n → ↥U)) := Set.range_comp _ _
    rw [h2]
    exact h1
  -- the kernel of `Φ` is the annihilator of `U`, and has dimension `d`
  have hkerrank : Module.finrank (ZMod 2) ↥(LinearMap.ker Φ) = d := by
    have hrank := LinearMap.finrank_range_add_finrank_ker Φ
    rw [LinearMap.range_eq_top.2 hΦsurj, finrank_top] at hrank
    have hfin : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := Module.finrank_fin_fun _
    have hamb : Module.finrank (ZMod 2) (F2Vec (Fin ℓ)) = ℓ := by simp [F2Vec]
    rw [hfin, hamb] at hrank
    omega
  have hcardker :
      (Finset.univ.filter fun v : F2Vec (Fin ℓ) => v ∈ LinearMap.ker Φ).card = 2 ^ d := by
    rw [← Fintype.card_subtype,
      Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥(LinearMap.ker Φ)), ZMod.card, hkerrank]
  -- the characters `U` activates are exactly those outside the kernel
  have hkey : ∀ k : ℕ, (∃ u ∈ U, Had ℓ u k = 1) ↔ bitsOf ℓ k ∉ LinearMap.ker Φ := by
    intro k
    have hzmod : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    have hzero : (∀ u ∈ U, Had ℓ u k = 0) ↔ bitsOf ℓ k ∈ LinearMap.ker Φ := by
      constructor
      · intro h
        rw [LinearMap.mem_ker]
        funext m
        have hb := h ((b m : ↥U) : F2Vec (Fin ℓ)) (b m).2
        rw [Had_eq_funOfCoeff] at hb
        rw [hΦapply, hxdef]
        simpa using hb
      · intro h u hu
        rw [LinearMap.mem_ker] at h
        have hm : ∀ m, funOfCoeff (x m) (bitsOf ℓ k) = 0 := fun m => by
          rw [← hΦapply, h]; rfl
        have hle : U ≤ LinearMap.ker (hadLin ℓ k) := by
          rw [← hspan, Submodule.span_le]
          rintro z ⟨m, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker, hadLin_apply, Had_eq_funOfCoeff]
          exact hm m
        exact hle hu
    constructor
    · rintro ⟨u, hu, hu1⟩ hmem
      have := (hzero.2 hmem) u hu
      rw [hu1] at this
      exact absurd this (by decide +kernel)
    · intro hmem
      by_contra hcon
      refine hmem (hzero.1 fun u hu => ?_)
      by_contra hne
      exact hcon ⟨u, hu, hzmod _ hne⟩
  -- transport the count along the binary expansion
  have himage : (hadActiveOn ℓ U).image (fun i => bitsOf ℓ (2 ^ ℓ - i - 1))
      = Finset.univ.filter fun v : F2Vec (Fin ℓ) => v ∉ LinearMap.ker Φ := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (hkey _).1 (mem_hadActiveOn.1 hi).2
    · intro hv
      obtain ⟨k, hk, rfl⟩ : ∃ k ∈ Finset.range (2 ^ ℓ), bitsOf ℓ k = v := by
        have : v ∈ (Finset.range (2 ^ ℓ)).image (bitsOf ℓ) := by
          rw [image_bitsOf]; exact Finset.mem_univ v
        simpa using this
      rw [Finset.mem_range] at hk
      have hk0 : k ≠ 0 := by
        rintro rfl
        exact hv (by rw [bitsOf_zero]; exact Submodule.zero_mem _)
      refine ⟨2 ^ ℓ - k - 1, mem_hadActiveOn.2 ⟨by omega, ?_⟩, ?_⟩
      · rw [show 2 ^ ℓ - (2 ^ ℓ - k - 1) - 1 = k by omega]
        exact (hkey k).2 hv
      · rw [show 2 ^ ℓ - (2 ^ ℓ - k - 1) - 1 = k by omega]
  have hinj : Set.InjOn (fun i => bitsOf ℓ (2 ^ ℓ - i - 1)) ((hadActiveOn ℓ U : Finset ℕ) : Set ℕ) := by
    intro i hi j hj hij
    have hi' := (mem_hadActiveOn.1 hi).1
    have hj' := (mem_hadActiveOn.1 hj).1
    have := bitsOf_injOn ℓ (x₁ := 2 ^ ℓ - i - 1) (x₂ := 2 ^ ℓ - j - 1)
      (by simp only [Finset.coe_range, Set.mem_Iio]; omega)
      (by simp only [Finset.coe_range, Set.mem_Iio]; omega) hij
    omega
  have hcount := congrArg Finset.card himage
  rw [Finset.card_image_of_injOn hinj] at hcount
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (F2Vec (Fin ℓ)))) (p := fun v => v ∈ LinearMap.ker Φ)
  rw [Finset.card_univ, card_f2Vec_fin, hcardker] at hsplit
  have hpow : (2 : ℕ) ^ d ≤ 2 ^ ℓ := by omega
  omega

/-! ### `r_d = R(1 - 2^{-d})` -/

/-- `r_d = R(1 - 2^{-d})` of Equation (6.1), in integer form `(2^d - 1)·(R/2^d)`, with the common
mass parameter `R = 2^{2ℓ}s`. -/
def rCol (R d : ℕ) : ℕ := (2 ^ d - 1) * (R / 2 ^ d)

/-- Equation (6.1) in multiplicity form: at level `d` the multiplicity is `R/2^d`. -/
theorem rCol_eq_of_mul {R d m : ℕ} (h : R = 2 ^ d * m) : rCol R d = (2 ^ d - 1) * m := by
  rw [rCol, h, Nat.mul_div_cancel_left _ (Nat.two_pow_pos d)]

/-- `Δ = r_{d+1} - r_d = R·2^{-(d+1)}`, in the addition form that avoids truncated subtraction. -/
theorem rCol_succ_eq_add {R d m : ℕ} (h : R = 2 ^ (d + 1) * m) :
    rCol R (d + 1) = rCol R d + m := by
  have hd : R = 2 ^ d * (2 * m) := by rw [h, pow_succ]; ring
  rw [rCol_eq_of_mul h, rCol_eq_of_mul hd]
  obtain ⟨k, hk⟩ : ∃ k, (2 : ℕ) ^ d = k + 1 :=
    ⟨2 ^ d - 1, by have := Nat.one_le_two_pow (n := d); omega⟩
  rw [pow_succ, hk, show (k + 1) * 2 - 1 = 2 * k + 1 from by omega, Nat.add_sub_cancel]
  ring

/-! ## `shadowColumnMemory`: the invariant (6.2) that the actual flag law retains

Take the zoom-out `W` to be the whole ambient packet space, so that no zoom-out is involved.
Sample `L'` as in Claim 6.56, with `Q ≤ L'` and `dim L' = ℓ + 1`, and then a hyperplane `L ≤ L'`.
Since `C(Q), C(L) ≤ C(L')`, *every* sample satisfies `dim(C(Q) ∩ C(L)) ≥ r_q - Δ` with
`Δ = r_{ℓ+1} - r_ℓ = R·2^{-(ℓ+1)}`: the lower space `L` retains almost all of `Q`'s column
directions, even when `L ∩ Q` is only a hyperplane of `Q`.

This is a *pointwise* statement about the support of the actual law, so it holds with probability
one under that law no matter how the law weights its support. -/

/-- The linear-algebra core of (6.2): two subspaces of a common `L'` have column spaces meeting in
codimension at most `dim C(L') - dim C(L)` inside `C(Q)`. -/
theorem finrank_colSpaceAt_add_le {t : ℕ} (c : Fin t)
    {Q L L' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hQ : Q ≤ L') (hL : L ≤ L') :
    Module.finrank (ZMod 2) (colSpaceAt c Q) + Module.finrank (ZMod 2) (colSpaceAt c L)
      ≤ Module.finrank (ZMod 2) (colSpaceAt c L')
        + Module.finrank (ZMod 2) ↥(colSpaceAt c Q ⊓ colSpaceAt c L) := by
  have hsup : colSpaceAt c Q ⊔ colSpaceAt c L ≤ colSpaceAt c L' :=
    sup_le (colSpaceAt_mono c hQ) (colSpaceAt_mono c hL)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (colSpaceAt c Q) (colSpaceAt c L)
  have hmono := Submodule.finrank_mono hsup
  omega

/-- **`shadowColumnMemory`, the invariant (6.2).**

For the actual flag law of Claim 6.56 (`Q ≤ L'`, `L ≤ L'`, with `L'` a saturated mixed-type
space of parameter dimension `e + 1` and multiplicity `m`, `L` one of parameter dimension `e` and
multiplicity `2m`, and `Q` one of parameter dimension `q` and multiplicity `2^{e+1-q} m`), every
sample satisfies

  `r_q ≤ dim (C_c(Q) ∩ C_c(L)) + Δ`,   `r_q = (2^q - 1)·2^{e+1-q}·m`,  `Δ = m`.

With `R = 2^{e+1} m` this is exactly `dim(C(Q) ∩ C(L)) ≥ r_q - Δ` with `Δ = R·2^{-(e+1)}`
(`rCol_eq_of_mul`, `rCol_succ_eq_add`).  It is a pointwise property of the support, with no
probability in its statement. -/
theorem shadowColumnMemory {t e q m : ℕ} {J : Finset (Fin t)} {c : Fin t} (hc : c ∈ J)
    {Es : Fin t → Finset ι}
    {Q L L' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hQ : MGr J Es q (2 ^ (e + 1 - q) * m) Q)
    (hL : MGr J Es e (2 * m) L)
    (hL' : MGr J Es (e + 1) m L')
    (hQL' : Q ≤ L') (hLL' : L ≤ L') :
    (2 ^ q - 1) * (2 ^ (e + 1 - q) * m)
      ≤ Module.finrank (ZMod 2) ↥(colSpaceAt c Q ⊓ colSpaceAt c L) + m := by
  have hdQ := MGr.finrank_colSpaceAt hc hQ
  have hdL := MGr.finrank_colSpaceAt hc hL
  have hdL' := MGr.finrank_colSpaceAt hc hL'
  have hcore := finrank_colSpaceAt_add_le c hQL' hLL'
  rw [hdQ, hdL, hdL'] at hcore
  have key : (2 ^ (e + 1) - 1) * m = (2 ^ e - 1) * (2 * m) + m := by
    obtain ⟨k, hk⟩ : ∃ k, (2 : ℕ) ^ e = k + 1 :=
      ⟨2 ^ e - 1, by have := Nat.one_le_two_pow (n := e); omega⟩
    rw [pow_succ, hk, show (k + 1) * 2 - 1 = 2 * k + 1 from by omega, Nat.add_sub_cancel]
    ring
  omega

/-- A qualitative consequence of (6.2): under the actual law the critical column spaces of `Q` and
`L` always meet nontrivially, since `r_q > Δ` under `1 ≤ q`, `q ≤ e`, `1 ≤ m`.

This is **not** the event that separates the two laws — see `ColMemory`.  Nonzero intersection is
automatic in the replacement's hyperplane branch too, because `C_c(Q*) ≤ C_c(Q) ⊓ C_c(L)` there.
It is the *dimension* in (6.2) that the replacement loses. -/
theorem colSpaceAt_inf_ne_bot {t e q m : ℕ} {J : Finset (Fin t)} {c : Fin t} (hc : c ∈ J)
    {Es : Fin t → Finset ι}
    {Q L L' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hq1 : 1 ≤ q) (hqe : q ≤ e) (hm : 1 ≤ m)
    (hQ : MGr J Es q (2 ^ (e + 1 - q) * m) Q)
    (hL : MGr J Es e (2 * m) L)
    (hL' : MGr J Es (e + 1) m L')
    (hQL' : Q ≤ L') (hLL' : L ≤ L') :
    colSpaceAt c Q ⊓ colSpaceAt c L ≠ ⊥ := by
  have hmem := shadowColumnMemory hc hQ hL hL' hQL' hLL'
  have hq2 : (2 : ℕ) ≤ 2 ^ q := by
    calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq1
  have h1 : 1 ≤ (2 : ℕ) ^ q - 1 := by omega
  have h2 : (2 : ℕ) ≤ 2 ^ (e + 1 - q) := by
    calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (e + 1 - q) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 * m ≤ (2 ^ q - 1) * (2 ^ (e + 1 - q) * m) := by
    calc 2 * m ≤ 2 ^ (e + 1 - q) * m := Nat.mul_le_mul h2 (le_refl m)
      _ = 1 * (2 ^ (e + 1 - q) * m) := (one_mul _).symm
      _ ≤ (2 ^ q - 1) * (2 ^ (e + 1 - q) * m) := Nat.mul_le_mul h1 (le_refl _)
  have hpos : 0 < Module.finrank (ZMod 2) ↥(colSpaceAt c Q ⊓ colSpaceAt c L) := by omega
  intro hbot
  rw [hbot, finrank_bot] at hpos
  exact absurd hpos (lt_irrefl 0)

/-! ## The union bound (6.3)

A fixed `A`-dimensional subspace of an `N`-dimensional `𝔽₂`-space meets a uniformly random
`B`-dimensional subspace nontrivially with probability at most `(2^A-1)(2^B-1)/(2^N-1)`.  This is
self-contained finite probability.  Its one structural input is that a linear automorphism can
move any nonzero vector to any other, which makes "the number of `B`-spaces through a fixed
nonzero vector" independent of the vector. -/

section Grassmann

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V] [Finite V]

/-- The number of `B`-dimensional subspaces of `V`. -/
def grCard (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] (B : ℕ) : ℕ :=
  Nat.card {Y : Submodule (ZMod 2) V // Module.finrank (ZMod 2) Y = B}

/-- The probability that a uniformly random `B`-dimensional subspace of `V` satisfies `P`, with
the convention that it is `0` when there are no `B`-dimensional subspaces. -/
def grProb (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] (B : ℕ)
    (P : Submodule (ZMod 2) V → Prop) : ℝ :=
  (Nat.card {Y : Submodule (ZMod 2) V // Module.finrank (ZMod 2) Y = B ∧ P Y} : ℝ) /
    (grCard V B : ℝ)

theorem grProb_nonneg (B : ℕ) (P : Submodule (ZMod 2) V → Prop) : 0 ≤ grProb V B P := by
  unfold grProb
  positivity

/-- Over `𝔽₂` a line `span {x}` has exactly one nonzero vector, namely `x`. -/
theorem eq_of_mem_span_singleton_ne_zero {x z : V}
    (hz : z ∈ Submodule.span (ZMod 2) ({x} : Set V)) (hz0 : z ≠ 0) : z = x := by
  have hzmod : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rw [Submodule.mem_span_singleton] at hz
  obtain ⟨a, rfl⟩ := hz
  rcases hzmod a with rfl | rfl
  · exact absurd (zero_smul _ x) hz0
  · exact one_smul _ x

/-- **Transitivity of the linear group on nonzero vectors**: any two nonzero vectors of a
finite-dimensional `𝔽₂`-space are related by a linear automorphism.  This is the symmetry that
makes the count of `B`-spaces through a nonzero vector independent of the vector. -/
theorem exists_linearEquiv_apply_eq {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ e : V ≃ₗ[ZMod 2] V, e x = y := by
  classical
  set p := Submodule.span (ZMod 2) ({x} : Set V) with hp
  set r := Submodule.span (ZMod 2) ({y} : Set V) with hr
  obtain ⟨P, hP⟩ := Submodule.exists_isCompl p
  obtain ⟨R, hR⟩ := Submodule.exists_isCompl r
  have hfp : Module.finrank (ZMod 2) p = 1 := finrank_span_singleton hx
  have hfr : Module.finrank (ZMod 2) r = 1 := finrank_span_singleton hy
  have hsp := Submodule.finrank_add_eq_of_isCompl hP
  have hsr := Submodule.finrank_add_eq_of_isCompl hR
  have hPR : Module.finrank (ZMod 2) P = Module.finrank (ZMod 2) R := by omega
  let ψ : P ≃ₗ[ZMod 2] R := LinearEquiv.ofFinrankEq _ _ hPR
  let φ : p ≃ₗ[ZMod 2] r := LinearEquiv.ofFinrankEq _ _ (by rw [hfp, hfr])
  have hxp : x ∈ p := Submodule.mem_span_singleton_self x
  have hφx : (φ ⟨x, hxp⟩ : V) = y := by
    have h0 : (⟨x, hxp⟩ : p) ≠ 0 := fun h => hx (congrArg Subtype.val h)
    have h1 : φ ⟨x, hxp⟩ ≠ 0 := fun h => h0 (by
      have := congrArg φ.symm h
      rwa [φ.symm_apply_apply, map_zero] at this)
    have h2 : (φ ⟨x, hxp⟩ : V) ≠ 0 := fun h => h1 (Subtype.ext h)
    exact eq_of_mem_span_singleton_ne_zero (φ ⟨x, hxp⟩).2 h2
  refine ⟨(p.prodEquivOfIsCompl P hP).symm ≪≫ₗ (φ.prodCongr ψ)
    ≪≫ₗ (r.prodEquivOfIsCompl R hR), ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    show ((p.prodEquivOfIsCompl P hP).symm x) = (⟨x, hxp⟩, 0) from
      Submodule.prodEquivOfIsCompl_symm_apply_left p P hP ⟨x, hxp⟩,
    LinearEquiv.prodCongr_apply, Submodule.coe_prodEquivOfIsCompl']
  rw [hφx, map_zero]
  simpa using add_zero y

/-- The number of `B`-dimensional subspaces through a fixed nonzero vector does not depend on the
vector. -/
theorem grCard_mem_congr {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) (B : ℕ) :
    Nat.card {Y : Submodule (ZMod 2) V // Module.finrank (ZMod 2) Y = B ∧ x ∈ Y}
      = Nat.card {Y : Submodule (ZMod 2) V // Module.finrank (ZMod 2) Y = B ∧ y ∈ Y} := by
  obtain ⟨e, he⟩ := exists_linearEquiv_apply_eq hx hy
  refine Nat.card_congr (Equiv.subtypeEquiv (Submodule.orderIsoMapComap e).toEquiv fun Y => ?_)
  have hmap : (Submodule.orderIsoMapComap e).toEquiv Y = Y.map (e : V →ₗ[ZMod 2] V) := rfl
  rw [hmap]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [← h1]
      exact ((Y.equivMapOfInjective (e : V →ₗ[ZMod 2] V) e.injective).finrank_eq).symm
    · rw [Submodule.mem_map_equiv, ← he, e.symm_apply_apply]
      exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [← h1]
      exact (Y.equivMapOfInjective (e : V →ₗ[ZMod 2] V) e.injective).finrank_eq
    · rw [Submodule.mem_map_equiv, ← he, e.symm_apply_apply] at h2
      exact h2

/-- The number of nonzero vectors of a `d`-dimensional `𝔽₂`-space, as a `Finset` count. -/
theorem card_filter_mem_erase_zero [Fintype V] [DecidableEq V] (Y : Submodule (ZMod 2) V) (d : ℕ)
    (hd : Module.finrank (ZMod 2) Y = d) :
    ((Finset.univ.filter fun z => z ≠ 0 ∧ z ∈ Y) : Finset V).card = 2 ^ d - 1 := by
  classical
  have hY : (Finset.univ.filter fun z => z ≠ 0 ∧ z ∈ Y)
      = (Finset.univ.filter fun z => z ∈ Y).erase 0 := by
    ext z
    simp [Finset.mem_erase, and_comm]
  have hcard : (Finset.univ.filter fun z => z ∈ Y).card = 2 ^ d := by
    rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2) (V := Y), ZMod.card, hd]
  rw [hY, Finset.card_erase_of_mem (by simp), hcard]

/-- **Double counting.**  For a fixed nonzero `x`, the number of `B`-dimensional subspaces through
`x`, times `2^N - 1`, equals the total number of `B`-dimensional subspaces times `2^B - 1`.  This
is where the transitivity of `exists_linearEquiv_apply_eq` is used. -/
theorem grCard_mem_mul {x : V} (hx : x ≠ 0) (B N : ℕ) (hN : Module.finrank (ZMod 2) V = N) :
    Nat.card {Y : Submodule (ZMod 2) V // Module.finrank (ZMod 2) Y = B ∧ x ∈ Y} * (2 ^ N - 1)
      = grCard V B * (2 ^ B - 1) := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  haveI : Finite (Submodule (ZMod 2) V) :=
    Finite.of_injective (fun p : Submodule (ZMod 2) V => (p : Set V)) SetLike.coe_injective
  letI : Fintype (Submodule (ZMod 2) V) := Fintype.ofFinite _
  set G : Finset (Submodule (ZMod 2) V) :=
    Finset.univ.filter (fun Y => Module.finrank (ZMod 2) Y = B) with hGdef
  set Z : Finset V := Finset.univ.filter (fun z => z ≠ 0) with hZdef
  have hbridge : ∀ z : V, (G.filter (fun Y => z ∈ Y)).card
      = Nat.card {Y : Submodule (ZMod 2) V // Module.finrank (ZMod 2) Y = B ∧ z ∈ Y} := by
    intro z
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hGdef, Finset.filter_filter]
  have hGcard : G.card = grCard V B := by
    rw [grCard, Nat.card_eq_fintype_card, Fintype.card_subtype, hGdef]
  have hZcard : Z.card = 2 ^ N - 1 := by
    have := card_filter_mem_erase_zero (⊤ : Submodule (ZMod 2) V) N (by simpa using hN)
    rw [hZdef]
    rw [← this]
    congr 1
    ext z
    simp
  have hYcard : ∀ Y ∈ G, (Z.filter (fun z => z ∈ Y)).card = 2 ^ B - 1 := by
    intro Y hY
    rw [hGdef, Finset.mem_filter] at hY
    have hrw : Z.filter (fun z => z ∈ Y) = Finset.univ.filter (fun z => z ≠ 0 ∧ z ∈ Y) := by
      ext z; simp [hZdef]
    rw [hrw, card_filter_mem_erase_zero Y B hY.2]
  have hdouble : ∑ Y ∈ G, (Z.filter (fun z => z ∈ Y)).card
      = ∑ z ∈ Z, (G.filter (fun Y => z ∈ Y)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  have hL : ∑ Y ∈ G, (Z.filter (fun z => z ∈ Y)).card = G.card * (2 ^ B - 1) := by
    rw [Finset.sum_congr rfl hYcard, Finset.sum_const, smul_eq_mul]
  have hR : ∑ z ∈ Z, (G.filter (fun Y => z ∈ Y)).card
      = Z.card * (G.filter (fun Y => x ∈ Y)).card := by
    rw [Finset.sum_congr rfl (fun z hz => ?_), Finset.sum_const, smul_eq_mul]
    rw [hZdef, Finset.mem_filter] at hz
    rw [hbridge z, hbridge x, grCard_mem_congr hz.2 hx B]
  rw [← hbridge x, ← hGcard, ← hZcard, ← hL, hdouble, hR, Nat.mul_comm]

/-- **The union bound (6.3).**  A *fixed* `A`-dimensional subspace `X` of an `N`-dimensional
`𝔽₂`-space meets a *uniformly random* `B`-dimensional subspace `Y` nontrivially with probability at
most `(2^A - 1)(2^B - 1)/(2^N - 1)`.

This is the probabilistic core of the obstruction: it is applied in the quotient by `C(Q*)`, with
`X = C(Q)/C(Q*)` the fixed `A`-space and `Y = C(L)/C(Q*)` the uniform `B`-space. -/
theorem grProb_inf_ne_bot_le (X : Submodule (ZMod 2) V) {A B N : ℕ}
    (hA : Module.finrank (ZMod 2) X = A) (hN : Module.finrank (ZMod 2) V = N) (hN1 : 1 ≤ N) :
    grProb V B (fun Y => X ⊓ Y ≠ ⊥)
      ≤ ((2 : ℝ) ^ A - 1) * ((2 : ℝ) ^ B - 1) / ((2 : ℝ) ^ N - 1) := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  haveI : Finite (Submodule (ZMod 2) V) :=
    Finite.of_injective (fun p : Submodule (ZMod 2) V => (p : Set V)) SetLike.coe_injective
  letI : Fintype (Submodule (ZMod 2) V) := Fintype.ofFinite _
  have hcast : ∀ n : ℕ, ((2 ^ n - 1 : ℕ) : ℝ) = (2 : ℝ) ^ n - 1 := by
    intro n
    have h1 : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_two_pow
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hNpos : (0 : ℝ) < (2 : ℝ) ^ N - 1 := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ N := by
      apply pow_le_pow_right₀ (by norm_num) hN1
    simp only [pow_one] at this
    linarith
  have hApos : (0 : ℝ) ≤ (2 : ℝ) ^ A - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ A := one_le_pow₀ (by norm_num)
    linarith
  have hBpos : (0 : ℝ) ≤ (2 : ℝ) ^ B - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ B := one_le_pow₀ (by norm_num)
    linarith
  -- The union bound, as a `Finset` inequality.
  set G : Finset (Submodule (ZMod 2) V) :=
    Finset.univ.filter (fun Y => Module.finrank (ZMod 2) Y = B) with hGdef
  set Bad : Finset (Submodule (ZMod 2) V) :=
    Finset.univ.filter (fun Y => Module.finrank (ZMod 2) Y = B ∧ X ⊓ Y ≠ ⊥) with hBaddef
  set Xs : Finset V := Finset.univ.filter (fun z => z ≠ 0 ∧ z ∈ X) with hXsdef
  have hXscard : Xs.card = 2 ^ A - 1 := card_filter_mem_erase_zero X A hA
  have hsub : Bad ⊆ Xs.biUnion (fun z => G.filter (fun Y => z ∈ Y)) := by
    intro Y hY
    rw [hBaddef, Finset.mem_filter] at hY
    obtain ⟨z, hzmem, hz0⟩ := Submodule.ne_bot_iff _ |>.1 hY.2.2
    refine Finset.mem_biUnion.2 ⟨z, ?_, ?_⟩
    · rw [hXsdef, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hz0, (Submodule.mem_inf.1 hzmem).1⟩
    · rw [Finset.mem_filter, hGdef, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, hY.2.1⟩, (Submodule.mem_inf.1 hzmem).2⟩
  have hbridge : ∀ z : V, (G.filter (fun Y => z ∈ Y)).card
      = Nat.card {Y : Submodule (ZMod 2) V // Module.finrank (ZMod 2) Y = B ∧ z ∈ Y} := by
    intro z
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hGdef, Finset.filter_filter]
  have hGcard : G.card = grCard V B := by
    rw [grCard, Nat.card_eq_fintype_card, Fintype.card_subtype, hGdef]
  have hBadcard : Bad.card
      = Nat.card {Y : Submodule (ZMod 2) V // Module.finrank (ZMod 2) Y = B ∧ X ⊓ Y ≠ ⊥} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hBaddef]
  -- `|Bad| · (2^N - 1) ≤ (2^A - 1) · |G| · (2^B - 1)`.
  have hmain : Bad.card * (2 ^ N - 1) ≤ (2 ^ A - 1) * (G.card * (2 ^ B - 1)) := by
    have h1 : Bad.card ≤ ∑ z ∈ Xs, (G.filter (fun Y => z ∈ Y)).card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_biUnion_le)
    have h2 : (∑ z ∈ Xs, (G.filter (fun Y => z ∈ Y)).card) * (2 ^ N - 1)
        = ∑ z ∈ Xs, ((G.filter (fun Y => z ∈ Y)).card * (2 ^ N - 1)) := by
      rw [Finset.sum_mul]
    have h3 : ∀ z ∈ Xs, (G.filter (fun Y => z ∈ Y)).card * (2 ^ N - 1)
        = G.card * (2 ^ B - 1) := by
      intro z hz
      rw [hXsdef, Finset.mem_filter] at hz
      rw [hbridge z, hGcard, grCard_mem_mul hz.2.1 B N hN]
    calc Bad.card * (2 ^ N - 1)
        ≤ (∑ z ∈ Xs, (G.filter (fun Y => z ∈ Y)).card) * (2 ^ N - 1) :=
          Nat.mul_le_mul_right _ h1
      _ = ∑ z ∈ Xs, ((G.filter (fun Y => z ∈ Y)).card * (2 ^ N - 1)) := h2
      _ = ∑ _z ∈ Xs, (G.card * (2 ^ B - 1)) := Finset.sum_congr rfl h3
      _ = Xs.card * (G.card * (2 ^ B - 1)) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (2 ^ A - 1) * (G.card * (2 ^ B - 1)) := by rw [hXscard]
  -- Transfer to `ℝ` and divide.
  rw [grProb, ← hBadcard, ← hGcard]
  rcases Nat.eq_zero_or_pos G.card with hg | hg
  · rw [hg]
    simp only [Nat.cast_zero, div_zero]
    positivity
  · rw [div_le_div_iff₀ (by exact_mod_cast hg) hNpos]
    have hmainR : (Bad.card : ℝ) * ((2 : ℝ) ^ N - 1)
        ≤ ((2 : ℝ) ^ A - 1) * ((G.card : ℝ) * ((2 : ℝ) ^ B - 1)) := by
      have hc : ((Bad.card * (2 ^ N - 1) : ℕ) : ℝ)
          ≤ (((2 ^ A - 1) * (G.card * (2 ^ B - 1)) : ℕ) : ℝ) := by exact_mod_cast hmain
      push_cast [hcast] at hc
      linarith
    exact le_trans hmainR (le_of_eq (by ring))

/-- The regime in which the union bound bites: when the ambient `N` exceeds `A + B`, the bound
`ε_col` is at most `1/2`.  Since `A, B ≤ R` and `N = n - r_{q-1}`, this holds as soon as the
critical block `E'_c` is large compared with the common mass parameter `R = 2^{2ℓ}s`. -/
theorem col_bound_le_half {A B N : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hN : A + B + 1 ≤ N) :
    ((2 : ℝ) ^ A - 1) * ((2 : ℝ) ^ B - 1) / ((2 : ℝ) ^ N - 1) ≤ 1 / 2 := by
  have hA1 : (1 : ℝ) ≤ (2 : ℝ) ^ A := one_le_pow₀ (by norm_num)
  have hB1 : (1 : ℝ) ≤ (2 : ℝ) ^ B := one_le_pow₀ (by norm_num)
  have hAB : (2 : ℝ) ^ A * (2 : ℝ) ^ B = (2 : ℝ) ^ (A + B) := (pow_add 2 A B).symm
  have hNle : (2 : ℝ) ^ (A + B + 1) ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hN
  have hsucc : (2 : ℝ) ^ (A + B + 1) = 2 * (2 : ℝ) ^ (A + B) := by rw [pow_succ]; ring
  have hNpos : (0 : ℝ) < (2 : ℝ) ^ N - 1 := by
    have h2 : (2 : ℝ) ^ (A + B) ≥ 1 := one_le_pow₀ (by norm_num)
    rw [hsucc] at hNle
    linarith
  rw [div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
  rw [hsucc] at hNle
  nlinarith [hA1, hB1, hAB, hNle]

end Grassmann

/-! ## Claim 6.56's replacement law, and the total-variation lower bound (6.4)

Claim 6.56's comparison chooses `Q* = Q` with probability `2^{-q}`, and otherwise a uniformly
random hyperplane `Q* < Q`; it then samples `L` uniformly from the ordinary mixed-type level,
conditioned **only** on `Q* ≤ L`.  The `(1 - 2^{-q})` factor of (6.4) is exactly the probability of
landing in the hyperplane branch. -/

/-- A `Fintype` instance for the subspaces of a finite `𝔽₂`-coordinate space, needed to write
"the hyperplanes of `Q`" as a `Finset`.  It is local to this file. -/
local instance instFintypeSubmoduleF2Vec {κ : Type*} [Fintype κ] [DecidableEq κ] :
    Fintype (Submodule (ZMod 2) (F2Vec κ)) := by
  classical
  have : Finite (Submodule (ZMod 2) (F2Vec κ)) :=
    Finite.of_injective (fun p : Submodule (ZMod 2) (F2Vec κ) => (p : Set (F2Vec κ)))
      SetLike.coe_injective
  exact Fintype.ofFinite _

/-- The hyperplanes `Q* < Q`, i.e. the subspaces of `Q` of codimension exactly one. -/
def hyperplanesIn {t : ℕ} (Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) :
    Finset (Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) := by
  classical
  exact Finset.univ.filter fun Q' =>
    Q' ≤ Q ∧ Module.finrank (ZMod 2) Q' + 1 = Module.finrank (ZMod 2) Q

/-- **Claim 6.56's replacement law**, as the probability it assigns to an event `E` of the lower
space `L`: with probability `2^{-q}` take `Q* = Q`, otherwise a uniformly random hyperplane
`Q* < Q`, and in either case sample `L` uniformly from the mixed-type level `S` conditioned only on
`Q* ≤ L`.  The condition that `L + Q` is a compatible mixed-type upper space is *not* retained —
that omission is what the column-space invariant detects. -/
def replacementProb {t : ℕ} (q : ℕ) (Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))
    (S : Finset (Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))))
    (E : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) → Prop) : ℝ :=
  (1 / 2 : ℝ) ^ q * finsetProb (S.filter fun L => Q ≤ L) E
    + (1 - (1 / 2 : ℝ) ^ q) *
        ((∑ Q' ∈ hyperplanesIn Q, finsetProb (S.filter fun L => Q' ≤ L) E) /
          ((hyperplanesIn Q).card : ℝ))

/-- If the hyperplane branch assigns `E` probability at most `ε`, the replacement law assigns it
probability at most `2^{-q} + (1 - 2^{-q})·ε`: the `Q* = Q` branch is bounded by `1`. -/
theorem replacementProb_le {t : ℕ} {q : ℕ} {Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    {S : Finset (Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)))}
    {E : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) → Prop} {ε : ℝ} (hε : 0 ≤ ε)
    (hhyp : ∀ Q' ∈ hyperplanesIn Q, finsetProb (S.filter fun L => Q' ≤ L) E ≤ ε) :
    replacementProb q Q S E ≤ (1 / 2 : ℝ) ^ q + (1 - (1 / 2 : ℝ) ^ q) * ε := by
  classical
  have hpow0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ q := by positivity
  have hpow1 : (1 / 2 : ℝ) ^ q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have havg : (∑ Q' ∈ hyperplanesIn Q, finsetProb (S.filter fun L => Q' ≤ L) E) /
      ((hyperplanesIn Q).card : ℝ) ≤ ε := by
    rcases Finset.eq_empty_or_nonempty (hyperplanesIn Q) with hH | hH
    · simp [hH, hε]
    · have hcardpos : (0 : ℝ) < ((hyperplanesIn Q).card : ℝ) := by
        exact_mod_cast Finset.card_pos.2 hH
      rw [div_le_iff₀ hcardpos]
      calc (∑ Q' ∈ hyperplanesIn Q, finsetProb (S.filter fun L => Q' ≤ L) E)
          ≤ ∑ _Q' ∈ hyperplanesIn Q, ε := Finset.sum_le_sum hhyp
        _ = ((hyperplanesIn Q).card : ℝ) * ε := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ε * ((hyperplanesIn Q).card : ℝ) := by ring
  have hfirst : finsetProb (S.filter fun L => Q ≤ L) E ≤ 1 := finsetProb_le_one _ _
  unfold replacementProb
  have h1 : (1 / 2 : ℝ) ^ q * finsetProb (S.filter fun L => Q ≤ L) E ≤ (1 / 2 : ℝ) ^ q := by
    nlinarith [finsetProb_nonneg (S.filter fun L => Q ≤ L) E]
  have h2 : (1 - (1 / 2 : ℝ) ^ q) *
      ((∑ Q' ∈ hyperplanesIn Q, finsetProb (S.filter fun L => Q' ≤ L) E) /
        ((hyperplanesIn Q).card : ℝ)) ≤ (1 - (1 / 2 : ℝ) ^ q) * ε := by
    apply mul_le_mul_of_nonneg_left havg (by linarith)
  linarith

/-! ### The actual flag law -/

/-- **The event that separates the two laws**: property (6.2) itself,
`dim(C_c(Q) ∩ C_c(L)) ≥ r - Δ`, written additively as `r ≤ dim(C_c(Q) ∩ C_c(L)) + Δ` to avoid
truncated subtraction.  It is instantiated at `r = r_q` and `Δ = R·2^{-(ℓ+1)} = m`.

Note that the *weaker* event "`C_c(Q) ∩ C_c(L) ≠ ⊥`" does **not** separate the two laws: in the
hyperplane branch of the replacement one always has `C_c(Q*) ≤ C_c(Q) ⊓ C_c(L)`, so a nonzero
intersection is automatic there.  What the replacement loses is the *dimension*: modulo `C_c(Q*)`
the intersection is typically zero, and since `A = r_q - r_{q-1} > Δ` that already violates
(6.2). -/
def ColMemory {t : ℕ} (c : Fin t) (Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) (r Δ : ℕ)
    (L : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) : Prop :=
  r ≤ Module.finrank (ZMod 2) ↥(colSpaceAt c Q ⊓ colSpaceAt c L) + Δ

/-- The support of the actual flag law of Claim 6.56, read as a law on the lower space `L`: the
mixed-type `e`-spaces `L` that sit inside some mixed-type `(e+1)`-space `L'` containing `Q`.  Any
law supported here — in particular the actual law, whatever weights it assigns — gives the
invariant probability one, by `shadowColumnMemory`. -/
def actualSupport {t : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι) (e m : ℕ)
    (Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) :
    Finset (Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) := by
  classical
  exact (mgrFinset J Es e (2 * m)).filter fun L =>
    ∃ L', MGr J Es (e + 1) m L' ∧ Q ≤ L' ∧ L ≤ L'

/-- **The actual law gives the column-space memory probability one.**  This is `shadowColumnMemory`
read as a probability statement; it holds for *any* law supported on `actualSupport`, because the
invariant holds pointwise there. -/
theorem finsetProb_actualSupport_colMemory {t e q m : ℕ} {J : Finset (Fin t)} {c : Fin t}
    (hc : c ∈ J) {Es : Fin t → Finset ι}
    {Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hQ : MGr J Es q (2 ^ (e + 1 - q) * m) Q)
    (hne : (actualSupport J Es e m Q).Nonempty) :
    finsetProb (actualSupport J Es e m Q)
        (fun L => ColMemory c Q ((2 ^ q - 1) * (2 ^ (e + 1 - q) * m)) m L) = 1 := by
  classical
  refine finsetProb_eq_one hne fun L hL => ?_
  rw [actualSupport, Finset.mem_filter] at hL
  obtain ⟨hLmem, L', hL'mem, hQL', hLL'⟩ := hL
  exact shadowColumnMemory hc hQ (mem_mgrFinset.1 hLmem) hL'mem hQL' hLL'

/-! ### The replacement law usually loses the invariant -/

/-- **The reduction of the hyperplane branch to a quotient intersection.**  Property (6.2) forces
`C_c(Q) ⊓ C_c(L)` to sit *strictly* above `C_c(Q*)`.  The containment `C_c(Q*) ≤ C_c(Q) ⊓ C_c(L)`
is automatic — it is exactly why the naive event `C_c(Q) ⊓ C_c(L) ≠ ⊥` does **not** separate the
two laws — and `hΔ : m < A` is what makes the dimension count strict.

This is the deterministic half of `replacement_hyperplane_colMemory_le`: modulo `C_c(Q*)` the
event `ColMemory` implies `X ⊓ Y ≠ ⊥` for `X = C_c(Q)/C_c(Q*)` and `Y = C_c(L)/C_c(Q*)`, so what
remains there is purely a statement about the *law* of `C_c(L)/C_c(Q*)`. -/
theorem colSpaceAt_inf_lt_of_colMemory {t m A r : ℕ} {c : Fin t}
    {Q Q' L : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hQ'Q : Q' ≤ Q) (hQ'L : Q' ≤ L) (hΔ : m < A)
    (hr : Module.finrank (ZMod 2) (colSpaceAt c Q) = r)
    (hA : Module.finrank (ZMod 2) (colSpaceAt c Q)
        = Module.finrank (ZMod 2) (colSpaceAt c Q') + A)
    (hmem : ColMemory c Q r m L) :
    colSpaceAt c Q' < colSpaceAt c Q ⊓ colSpaceAt c L := by
  have hle : colSpaceAt c Q' ≤ colSpaceAt c Q ⊓ colSpaceAt c L :=
    le_inf (colSpaceAt_mono c hQ'Q) (colSpaceAt_mono c hQ'L)
  have hmem' : r ≤ Module.finrank (ZMod 2) ↥(colSpaceAt c Q ⊓ colSpaceAt c L) + m := hmem
  refine lt_of_le_of_ne hle fun heq => ?_
  have : Module.finrank (ZMod 2) (colSpaceAt c Q')
      = Module.finrank (ZMod 2) ↥(colSpaceAt c Q ⊓ colSpaceAt c L) := by rw [heq]
  omega

/-! ## The pointwise stabiliser acts transitively outside the fixed subspace

The transitivity used in `replacement_hyperplane_colMemory_le`: the subgroup of `GL` that fixes a
subspace `Y₀` **pointwise** still moves any vector outside `Y₀` to any other, and can be taken to
preserve an ambient coordinate subspace `Vc ⊇ Y₀` as well.  Over `𝔽₂` the construction is a shear
composed with a glued automorphism, and needs no basis. -/

section Stabilizer

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- In characteristic two every vector is its own negative. -/
theorem add_self_eq_zero_two (x : V) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from by decide, zero_smul]

/-- Two automorphisms of complementary subspaces glue to an automorphism of the whole space. -/
def glueEquiv {P Q : Submodule (ZMod 2) V} (h : IsCompl P Q) (f : ↥P ≃ₗ[ZMod 2] ↥P)
    (g : ↥Q ≃ₗ[ZMod 2] ↥Q) : V ≃ₗ[ZMod 2] V :=
  (P.prodEquivOfIsCompl Q h).symm ≪≫ₗ (f.prodCongr g) ≪≫ₗ (P.prodEquivOfIsCompl Q h)

theorem glueEquiv_apply_left {P Q : Submodule (ZMod 2) V} (h : IsCompl P Q)
    (f : ↥P ≃ₗ[ZMod 2] ↥P) (g : ↥Q ≃ₗ[ZMod 2] ↥Q) {x : V} (hx : x ∈ P) :
    glueEquiv h f g x = (f ⟨x, hx⟩ : V) := by
  rw [glueEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    Submodule.prodEquivOfIsCompl_symm_apply_left P Q h ⟨x, hx⟩, LinearEquiv.prodCongr_apply,
    Submodule.coe_prodEquivOfIsCompl']
  simp

theorem glueEquiv_apply_right {P Q : Submodule (ZMod 2) V} (h : IsCompl P Q)
    (f : ↥P ≃ₗ[ZMod 2] ↥P) (g : ↥Q ≃ₗ[ZMod 2] ↥Q) {x : V} (hx : x ∈ Q) :
    glueEquiv h f g x = (g ⟨x, hx⟩ : V) := by
  rw [glueEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    Submodule.prodEquivOfIsCompl_symm_apply_right P Q h ⟨x, hx⟩, LinearEquiv.prodCongr_apply,
    Submodule.coe_prodEquivOfIsCompl']
  simp

/-- **Transitivity of the pointwise stabiliser of `Y₀` on the vectors outside `Y₀`.**  Any two
vectors outside a subspace `Y₀` are related by an automorphism that fixes `Y₀` *pointwise*.

Write `V = Y₀ ⊕ Z`, `y = a + z`, `y' = a' + z'`.  An automorphism `S` of `Z` carries `z` to `z'`
(`exists_linearEquiv_apply_eq`), and the shear `v ↦ v + g(π_Z v)·(a' + a)` — an involution in
characteristic two, for any functional `g` with `g z' = 1` — repairs the `Y₀`-component.  Both
factors fix `Y₀` pointwise. -/
theorem exists_linearEquiv_fixing_of_notMem [Module.Finite (ZMod 2) V] [Finite V]
    {Y₀ : Submodule (ZMod 2) V} {y y' : V} (hy : y ∉ Y₀) (hy' : y' ∉ Y₀) :
    ∃ R : V ≃ₗ[ZMod 2] V, (∀ x ∈ Y₀, R x = x) ∧ R y = y' := by
  classical
  obtain ⟨Z, hZ⟩ := Submodule.exists_isCompl Y₀
  set pY : V →ₗ[ZMod 2] ↥Y₀ := Y₀.projectionOnto Z hZ with hpYdef
  set pZ : V →ₗ[ZMod 2] ↥Z := Z.projectionOnto Y₀ hZ.symm with hpZdef
  have hsum : ∀ v : V, (pY v : V) + (pZ v : V) = v := by
    intro v
    have h := Submodule.projection_add_projection_eq_self hZ v
    rwa [Submodule.projection_apply, Submodule.projection_apply] at h
  have hpZ_Y : ∀ x ∈ Y₀, pZ x = 0 := fun x hx =>
    Submodule.projectionOnto_apply_of_mem_right hZ.symm hx
  have hpZ_Z : ∀ (x : V) (hx : x ∈ Z), pZ x = ⟨x, hx⟩ := fun x hx =>
    Submodule.projectionOnto_apply_of_mem_left hZ.symm hx
  have hz0 : pZ y ≠ 0 := by
    intro h
    refine hy ?_
    have hs := hsum y
    rw [h, ZeroMemClass.coe_zero, add_zero] at hs
    rw [← hs]; exact (pY y).2
  have hz0' : pZ y' ≠ 0 := by
    intro h
    refine hy' ?_
    have hs := hsum y'
    rw [h, ZeroMemClass.coe_zero, add_zero] at hs
    rw [← hs]; exact (pY y').2
  obtain ⟨S, hS⟩ := exists_linearEquiv_apply_eq (V := ↥Z) hz0 hz0'
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hz0'
  set d : V := ((pY y' : V) + (pY y : V)) with hddef
  have hd : d ∈ Y₀ := add_mem (pY y').2 (pY y).2
  set T' : V →ₗ[ZMod 2] V := LinearMap.id + (LinearMap.smulRight g d) ∘ₗ pZ with hT'def
  have hT'apply : ∀ v : V, T' v = v + g (pZ v) • d := by
    intro v; simp [hT'def]
  have hpZd : pZ d = 0 := hpZ_Y d hd
  have hTinv : ∀ v : V, T' (T' v) = v := by
    intro v
    rw [hT'apply, hT'apply, map_add, map_smul, hpZd, smul_zero, add_zero]
    rw [add_assoc, add_self_eq_zero_two, add_zero]
  refine ⟨(glueEquiv hZ (LinearEquiv.refl (ZMod 2) ↥Y₀) S) ≪≫ₗ
    (LinearEquiv.ofLinearMap T' T' (LinearMap.ext hTinv) (LinearMap.ext hTinv)), ?_, ?_⟩
  · intro x hx
    rw [LinearEquiv.trans_apply, glueEquiv_apply_left hZ _ _ hx]
    simp only [LinearEquiv.refl_apply, LinearEquiv.coe_ofLinearMap]
    rw [hT'apply, hpZ_Y x hx]
    simp
  · rw [LinearEquiv.trans_apply]
    have hgl : (glueEquiv hZ (LinearEquiv.refl (ZMod 2) ↥Y₀) S) y
        = (pY y : V) + ((pZ y' : ↥Z) : V) := by
      conv_lhs => rw [← hsum y]
      rw [map_add, glueEquiv_apply_left hZ _ _ (pY y).2, glueEquiv_apply_right hZ _ _ (pZ y).2]
      simp [hS]
    rw [hgl]
    simp only [LinearEquiv.coe_ofLinearMap]
    rw [hT'apply, map_add, hpZ_Y _ (pY y).2, hpZ_Z _ (pZ y').2]
    simp only [zero_add]
    have hcoe : (⟨(pZ y' : V), (pZ y').2⟩ : ↥Z) = pZ y' := rfl
    rw [hcoe, hg, one_smul, hddef]
    have h2 := hsum y'
    have hre : (pY y : V) + (pZ y' : V) + ((pY y' : V) + (pY y : V))
        = ((pY y' : V) + (pZ y' : V)) + ((pY y : V) + (pY y : V)) := by abel
    rw [hre, add_self_eq_zero_two, add_zero, h2]

/-- The same transitivity, with the automorphism additionally preserving an ambient subspace
`Vc ⊇ Y₀` containing both vectors: run `exists_linearEquiv_fixing_of_notMem` inside `Vc` and glue
the identity on a complement of `Vc`. -/
theorem exists_linearEquiv_fixing_within [Module.Finite (ZMod 2) V] [Finite V]
    {Vc Y₀ : Submodule (ZMod 2) V} (hY : Y₀ ≤ Vc) {y y' : V}
    (hy : y ∈ Vc) (hy' : y' ∈ Vc) (hyn : y ∉ Y₀) (hyn' : y' ∉ Y₀) :
    ∃ R : V ≃ₗ[ZMod 2] V, (∀ x ∈ Y₀, R x = x) ∧ (∀ x ∈ Vc, R x ∈ Vc) ∧ R y = y' := by
  classical
  set Y₁ : Submodule (ZMod 2) ↥Vc := Submodule.comap Vc.subtype Y₀ with hY₁
  have hmem : ∀ (x : V) (hx : x ∈ Vc), (⟨x, hx⟩ : ↥Vc) ∈ Y₁ ↔ x ∈ Y₀ := by
    intro x hx; simp [hY₁]
  obtain ⟨R', hR'fix, hR'y⟩ := exists_linearEquiv_fixing_of_notMem (V := ↥Vc) (Y₀ := Y₁)
    (y := ⟨y, hy⟩) (y' := ⟨y', hy'⟩) (by rw [hmem]; exact hyn) (by rw [hmem]; exact hyn')
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl Vc
  refine ⟨glueEquiv hC R' (LinearEquiv.refl (ZMod 2) ↥C), ?_, ?_, ?_⟩
  · intro x hx
    rw [glueEquiv_apply_left hC _ _ (hY hx), hR'fix ⟨x, hY hx⟩ ((hmem x (hY hx)).2 hx)]
  · intro x hx
    rw [glueEquiv_apply_left hC _ _ hx]
    exact (R' ⟨x, hx⟩).2
  · rw [glueEquiv_apply_left hC _ _ hy, hR'y]

end Stabilizer

/-! ## The right action of `GL` on the critical block

The group that moves the column space while fixing `Q*` is the right action `M ↦ M Rᵀ` on the
critical block, i.e. "apply `R` to every row of the coefficient matrix".  On a pure tensor it is
`x ⊗ y ↦ x ⊗ R y`, so it twists the *right* factors of a saturated advice component — which is
exactly what `IsSaturated` and the column-space formula see. -/

/-- The right action `M ↦ M Rᵀ` on coefficient matrices: apply `R` to every row. -/
def rowAct (R : F2Vec ι →ₗ[ZMod 2] F2Vec ι) : F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (ι × ι) where
  toFun M := fun p => R (fun v => M (p.1, v)) p.2
  map_add' M M' := by
    funext p
    have h : (fun v => (M + M') (p.1, v)) = (fun v => M (p.1, v)) + (fun v => M' (p.1, v)) := rfl
    show R (fun v => (M + M') (p.1, v)) p.2 = _
    rw [h, map_add]
    rfl
  map_smul' c M := by
    funext p
    have h : (fun v => (c • M) (p.1, v)) = c • (fun v => M (p.1, v)) := rfl
    show R (fun v => (c • M) (p.1, v)) p.2 = _
    rw [h, map_smul]
    rfl

@[simp] theorem rowAct_apply (R : F2Vec ι →ₗ[ZMod 2] F2Vec ι) (M : F2Vec (ι × ι)) (p : ι × ι) :
    rowAct R M p = R (fun v => M (p.1, v)) p.2 := rfl

/-- On a pure tensor the right action twists the right factor. -/
theorem rowAct_tensorOf (R : F2Vec ι →ₗ[ZMod 2] F2Vec ι) (x y : F2Vec ι) :
    rowAct R (tensorOf x y) = tensorOf x (R y) := by
  funext p
  rw [rowAct_apply]
  have h : (fun v => tensorOf x y (p.1, v)) = x p.1 • y := by
    funext v; simp [tensorOf]
  rw [h, map_smul]
  simp [tensorOf]

theorem rowAct_comp (R R' : F2Vec ι →ₗ[ZMod 2] F2Vec ι) (M : F2Vec (ι × ι)) :
    rowAct R (rowAct R' M) = rowAct (R ∘ₗ R') M := by
  funext p
  simp [rowAct]

theorem rowAct_injective {R : F2Vec ι →ₗ[ZMod 2] F2Vec ι} (hR : Function.Injective R) :
    Function.Injective (rowAct R) := by
  intro M M' h
  funext p
  have hrow : R (fun v => M (p.1, v)) = R (fun v => M' (p.1, v)) := by
    funext v
    exact congrFun h (p.1, v)
  exact congrFun (hR hrow) p.2

/-- The right action on the packet space: `rowAct R` on the critical block `c`, the identity on
every other block. -/
def colBlockAct {t : ℕ} (c : Fin t) (R : F2Vec ι →ₗ[ZMod 2] F2Vec ι) :
    F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] F2Vec (Fin t × ι × ι) :=
  LinearMap.id + (block c) ∘ₗ (rowAct R - LinearMap.id) ∘ₗ (unblock c)

theorem colBlockAct_apply {t : ℕ} (c : Fin t) (R : F2Vec ι →ₗ[ZMod 2] F2Vec ι)
    (Z : F2Vec (Fin t × ι × ι)) :
    colBlockAct c R Z = Z + block c (rowAct R (unblock c Z) - unblock c Z) := rfl

@[simp] theorem unblock_colBlockAct {t : ℕ} (c : Fin t) (R : F2Vec ι →ₗ[ZMod 2] F2Vec ι)
    (Z : F2Vec (Fin t × ι × ι)) :
    unblock c (colBlockAct c R Z) = rowAct R (unblock c Z) := by
  rw [colBlockAct_apply, map_add, unblock_block_self]
  abel

theorem unblock_colBlockAct_of_ne {t : ℕ} {c j : Fin t} (h : j ≠ c)
    (R : F2Vec ι →ₗ[ZMod 2] F2Vec ι) (Z : F2Vec (Fin t × ι × ι)) :
    unblock j (colBlockAct c R Z) = unblock j Z := by
  rw [colBlockAct_apply, map_add, unblock_block_of_ne h, add_zero]

theorem eq_of_forall_unblock_eq {t : ℕ} {Z Z' : F2Vec (Fin t × ι × ι)}
    (h : ∀ j, unblock j Z = unblock j Z') : Z = Z' := by
  funext p
  exact congrFun (h p.1) p.2

theorem colBlockAct_injective {t : ℕ} (c : Fin t) {R : F2Vec ι →ₗ[ZMod 2] F2Vec ι}
    (hR : Function.Injective R) : Function.Injective (colBlockAct c R) := by
  intro Z Z' h
  refine eq_of_forall_unblock_eq fun j => ?_
  by_cases hj : j = c
  · subst hj
    refine rowAct_injective hR ?_
    rw [← unblock_colBlockAct j R Z, ← unblock_colBlockAct j R Z', h]
  · rw [← unblock_colBlockAct_of_ne hj R Z, ← unblock_colBlockAct_of_ne hj R Z', h]

/-! ### Twisting the right factors of an advice sequence -/

/-- The advice sequence obtained by applying `R` to the right factors (the odd flat indices) of
the critical component `A_c`, leaving every other component alone.  It is the advice-level
shadow of `colBlockAct c R`. -/
def twistAdv {t ℓ q : ℕ} (c : Fin t) (R : F2Vec ι →ₗ[ZMod 2] F2Vec ι)
    (A : MixedAdvice ι t ℓ q) : MixedAdvice ι t ℓ q where
  tensor := A.tensor
  vec := fun j k => if j = c ∧ (k : ℕ) % 2 = 1 then R (A.vec j k) else A.vec j k

@[simp] theorem twistAdv_tensor {t ℓ q : ℕ} (c : Fin t) (R : F2Vec ι →ₗ[ZMod 2] F2Vec ι)
    (A : MixedAdvice ι t ℓ q) : (twistAdv c R A).tensor = A.tensor := rfl

theorem twistAdv_vec_of_ne {t ℓ q : ℕ} {c j : Fin t} (h : j ≠ c)
    (R : F2Vec ι →ₗ[ZMod 2] F2Vec ι) (A : MixedAdvice ι t ℓ q) :
    (twistAdv c R A).vec j = A.vec j := by
  funext k; simp [twistAdv, h]

theorem twistAdv_vec_mem {t ℓ q : ℕ} {c : Fin t} {R : F2Vec ι →ₗ[ZMod 2] F2Vec ι}
    {A : MixedAdvice ι t ℓ q} {S : Finset ι} {j : Fin t} {k : Fin q}
    (hR : ∀ x ∈ coordSubspace S, R x ∈ coordSubspace S) (h : A.vec j k ∈ coordSubspace S) :
    (twistAdv c R A).vec j k ∈ coordSubspace S := by
  by_cases hcond : j = c ∧ (k : ℕ) % 2 = 1
  · simp only [twistAdv, if_pos hcond]
    exact hR _ h
  · simpa only [twistAdv, if_neg hcond] using h

theorem advEntry_twistAdv_even {t ℓ q : ℕ} (c : Fin t) (R : F2Vec ι →ₗ[ZMod 2] F2Vec ι)
    (A : MixedAdvice ι t ℓ q) (n : ℕ) :
    advEntry ((twistAdv c R A).vec c) (2 * n) = advEntry (A.vec c) (2 * n) := by
  unfold advEntry
  by_cases h : 2 * n < q
  · rw [dif_pos h, dif_pos h]
    have h2 : (2 * n) % 2 = 0 := by omega
    simp [twistAdv, h2]
  · rw [dif_neg h, dif_neg h]

theorem advEntry_twistAdv_odd {t ℓ q : ℕ} (c : Fin t) (R : F2Vec ι →ₗ[ZMod 2] F2Vec ι)
    (A : MixedAdvice ι t ℓ q) (n : ℕ) :
    advEntry ((twistAdv c R A).vec c) (2 * n + 1) = R (advEntry (A.vec c) (2 * n + 1)) := by
  unfold advEntry
  by_cases h : 2 * n + 1 < q
  · rw [dif_pos h, dif_pos h]
    have h2 : (2 * n + 1) % 2 = 1 := by omega
    simp [twistAdv, h2]
  · rw [dif_neg h, dif_neg h, map_zero]

theorem lvecLeft_twistAdv {t ℓ q : ℕ} (c : Fin t) (R : F2Vec ι →ₗ[ZMod 2] F2Vec ι)
    (A : MixedAdvice ι t ℓ q) (s : ℕ) (p : ℕ × ℕ) :
    lvecLeft s ((twistAdv c R A).vec c) p = lvecLeft s (A.vec c) p := by
  rw [lvecLeft, lvecLeft, show 2 * s * p.1 + 2 * p.2 = 2 * (s * p.1 + p.2) from by ring,
    advEntry_twistAdv_even]

theorem lvecRight_twistAdv {t ℓ q : ℕ} (c : Fin t) (R : F2Vec ι →ₗ[ZMod 2] F2Vec ι)
    (A : MixedAdvice ι t ℓ q) (s : ℕ) (p : ℕ × ℕ) :
    lvecRight s ((twistAdv c R A).vec c) p = R (lvecRight s (A.vec c) p) := by
  rw [lvecRight, lvecRight, show 2 * s * p.1 + 2 * p.2 + 1 = 2 * (s * p.1 + p.2) + 1 from by ring,
    advEntry_twistAdv_odd]

theorem Lvec_twistAdv {t ℓ q : ℕ} (c : Fin t) (R : F2Vec ι →ₗ[ZMod 2] F2Vec ι)
    (A : MixedAdvice ι t ℓ q) (s : ℕ) (u : F2Vec (Fin ℓ)) :
    Lvec ℓ s ((twistAdv c R A).vec c) u = rowAct R (Lvec ℓ s (A.vec c) u) := by
  classical
  rw [Lvec_canonical, Lvec_canonical, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [rowAct_tensorOf, lvecLeft_twistAdv, lvecRight_twistAdv]

/-- The non-critical blocks of `Mvec_J(𝒜, u)`. -/
theorem unblock_Mvec_notMem {t ℓ q : ℕ} {J : Finset (Fin t)} {j : Fin t} (hj : j ∉ J) (s : ℕ)
    (A : MixedAdvice ι t ℓ q) (u : F2Vec (Fin ℓ)) :
    unblock j (Mvec J s A u) = ∑ b : Fin ℓ, u b • A.tensor j b := by
  classical
  rw [Mvec, map_add, map_sum, map_sum]
  have h₁ : ∑ c' ∈ J, unblock j (block c' (Lvec ℓ s (A.vec c') u)) = 0 := by
    refine Finset.sum_eq_zero fun c' hc' => ?_
    exact unblock_block_of_ne (fun h => hj (by rw [h]; exact hc')) _
  have h₂ : ∑ k ∈ Jᶜ, unblock j (block k (∑ b : Fin ℓ, u b • A.tensor k b))
      = ∑ b : Fin ℓ, u b • A.tensor j b := by
    rw [Finset.sum_eq_single j]
    · exact unblock_block_self j _
    · intro k _ hk
      exact unblock_block_of_ne (Ne.symm hk) _
    · intro h
      exact absurd (Finset.mem_compl.2 hj) h
  rw [h₁, h₂, zero_add]

/-- **The advice-level shadow of the action**: twisting the right factors of `A_c` is the same as
acting on `σ(𝒜)` by `colBlockAct c R`. -/
theorem colBlockAct_Mvec {t ℓ q : ℕ} {J : Finset (Fin t)} {c : Fin t} (hc : c ∈ J)
    (R : F2Vec ι →ₗ[ZMod 2] F2Vec ι) (s : ℕ) (A : MixedAdvice ι t ℓ q) (u : F2Vec (Fin ℓ)) :
    colBlockAct c R (Mvec J s A u) = Mvec J s (twistAdv c R A) u := by
  refine eq_of_forall_unblock_eq fun j => ?_
  by_cases hj : j = c
  · subst hj
    rw [unblock_colBlockAct, unblock_Mvec hc, unblock_Mvec hc, Lvec_twistAdv]
  · rw [unblock_colBlockAct_of_ne hj]
    by_cases hjJ : j ∈ J
    · rw [unblock_Mvec hjJ, unblock_Mvec hjJ, twistAdv_vec_of_ne hj]
    · rw [unblock_Mvec_notMem hjJ, unblock_Mvec_notMem hjJ, twistAdv_tensor]

theorem sigmaAdv_twistAdv {t ℓ q : ℕ} {J : Finset (Fin t)} {c : Fin t} (hc : c ∈ J)
    (R : F2Vec ι →ₗ[ZMod 2] F2Vec ι) (s : ℕ) (A : MixedAdvice ι t ℓ q) :
    sigmaAdv J s (twistAdv c R A) = Submodule.map (colBlockAct c R) (sigmaAdv J s A) := by
  rw [sigmaAdv, sigmaAdv, ← LinearMap.range_comp]
  congr 1
  refine LinearMap.ext fun u => ?_
  rw [LinearMap.comp_apply, mvecLin_apply, mvecLin_apply, colBlockAct_Mvec hc]

/-! ### The column space, read in `𝔽₂^ι` rather than in its dual -/

/-- The span of the *right factors* of a saturated critical component: the preimage of the
critical-block column space under `funOfCoeffLin`. -/
def rightSpan (ℓ s : ℕ) {q : ℕ} (A : Fin q → F2Vec ι) : Submodule (ZMod 2) (F2Vec ι) :=
  Submodule.span (ZMod 2) ((fun p => lvecRight s A p) '' (lvecIndex ℓ s : Set (ℕ × ℕ)))

/-- `C_c(σ(𝒜))` is the `funOfCoeffLin`-image of the right-factor span. -/
theorem colSpaceAt_sigmaAdv_eq_map {t ℓ s q : ℕ} {J : Finset (Fin t)} {c : Fin t} (hc : c ∈ J)
    {A : MixedAdvice ι t ℓ q} (hA : IsSaturated ℓ s (A.vec c)) :
    colSpaceAt c (sigmaAdv J s A) = Submodule.map funOfCoeffLin (rightSpan ℓ s (A.vec c)) := by
  rw [colSpaceAt_sigmaAdv hc, colSpace_lvec_range hA, rightSpan, Submodule.map_span]
  congr 1
  rw [← Set.image_comp]
  rfl

theorem rightSpan_twistAdv {t ℓ q : ℕ} (c : Fin t) (R : F2Vec ι →ₗ[ZMod 2] F2Vec ι)
    (A : MixedAdvice ι t ℓ q) (s : ℕ) :
    rightSpan ℓ s ((twistAdv c R A).vec c) = Submodule.map R (rightSpan ℓ s (A.vec c)) := by
  rw [rightSpan, rightSpan, Submodule.map_span, ← Set.image_comp]
  congr 1
  refine Set.image_congr fun p _ => ?_
  rw [lvecRight_twistAdv]
  rfl

/-- Twisting preserves saturation and the advice conditions, provided `R` is injective and
preserves the coordinate subspace of the critical block. -/
theorem isSatAdvice_twistAdv {t ℓ s q : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    {c : Fin t} (hc : c ∈ J) {R : F2Vec ι →ₗ[ZMod 2] F2Vec ι} (hRinj : Function.Injective R)
    (hR : ∀ x ∈ coordSubspace (Es c), R x ∈ coordSubspace (Es c))
    {A : MixedAdvice ι t ℓ q} (hA : IsSatAdvice ℓ s J Es A) :
    IsSatAdvice ℓ s J Es (twistAdv c R A) := by
  classical
  refine ⟨⟨fun j hj => ⟨fun b => (hA.1.1 j hj).1 b, fun m => ?_⟩, fun c' hc' => ⟨fun m => ?_, ?_⟩⟩,
    fun c' hc' => ?_⟩
  · have hjc : j ≠ c := fun h => hj (by rw [h]; exact hc)
    rw [twistAdv_vec_of_ne hjc]
    exact (hA.1.1 j hj).2 m
  · by_cases hc'c : c' = c
    · have hmem : A.vec c m ∈ coordSubspace (Es c) := by
        rw [← hc'c]; exact (hA.1.2 c' hc').1 m
      rw [hc'c]
      exact twistAdv_vec_mem hR hmem
    · rw [twistAdv_vec_of_ne hc'c]
      exact (hA.1.2 c' hc').1 m
  · intro b
    exact (hA.1.2 c' hc').2 b
  · by_cases hc'c : c' = c
    · have hAc : IsSaturated ℓ s (A.vec c) := by rw [← hc'c]; exact hA.2 c' hc'
      rw [hc'c]
      refine ⟨?_, ?_⟩
      · have hfun : (fun m : Fin (s * (2 ^ ℓ - 1)) => advEntry ((twistAdv c R A).vec c) (2 * m))
            = fun m : Fin (s * (2 ^ ℓ - 1)) => advEntry (A.vec c) (2 * m) := by
          funext m; exact advEntry_twistAdv_even c R A _
        rw [hfun]
        exact hAc.1
      · have hfun :
            (fun m : Fin (s * (2 ^ ℓ - 1)) => advEntry ((twistAdv c R A).vec c) (2 * m + 1))
            = fun m : Fin (s * (2 ^ ℓ - 1)) => R (advEntry (A.vec c) (2 * m + 1)) := by
          funext m; exact advEntry_twistAdv_odd c R A _
        rw [hfun]
        exact hAc.2.map' R (LinearMap.ker_eq_bot.2 hRinj)
    · rw [twistAdv_vec_of_ne hc'c]
      exact hA.2 c' hc'

/-- The action preserves the mixed-type Grassmann graph. -/
theorem MGr_map_colBlockAct {t ℓ s : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι} {c : Fin t}
    (hc : c ∈ J) {R : F2Vec ι →ₗ[ZMod 2] F2Vec ι} (hRinj : Function.Injective R)
    (hR : ∀ x ∈ coordSubspace (Es c), R x ∈ coordSubspace (Es c))
    {L : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hL : MGr J Es ℓ s L) :
    MGr J Es ℓ s (Submodule.map (colBlockAct c R) L) := by
  obtain ⟨A, hA, rfl⟩ := hL
  exact ⟨twistAdv c R A, isSatAdvice_twistAdv hc hRinj hR hA, sigmaAdv_twistAdv hc R s A⟩

/-- The column space of the image: the right-factor span is carried along by `R`. -/
theorem colSpaceAt_map_colBlockAct {t ℓ s q : ℕ} {J : Finset (Fin t)} {c : Fin t} (hc : c ∈ J)
    (R : F2Vec ι →ₗ[ZMod 2] F2Vec ι) {A : MixedAdvice ι t ℓ q}
    (hA' : IsSaturated ℓ s ((twistAdv c R A).vec c)) :
    colSpaceAt c (Submodule.map (colBlockAct c R) (sigmaAdv J s A))
      = Submodule.map funOfCoeffLin (Submodule.map R (rightSpan ℓ s (A.vec c))) := by
  rw [← sigmaAdv_twistAdv hc R s A, colSpaceAt_sigmaAdv_eq_map hc hA', rightSpan_twistAdv]

/-! ### The rows of a fixed subspace lie in the preimage of its column space -/

/-- The `u`-th row of a coefficient matrix, read as a functional, is the value of the associated
bilinear form at the standard basis vector `e_u`. -/
theorem bilinOfCoeff_stdBasis (M : F2Vec (ι × ι)) (u : ι) :
    bilinOfCoeff M (stdBasis u) = funOfCoeff (fun v => M (u, v)) := by
  classical
  refine LinearMap.ext fun y => ?_
  rw [bilinOfCoeff_apply, funOfCoeff_apply, Fintype.sum_prod_type]
  refine (Finset.sum_eq_single u ?_ ?_).trans ?_
  · intro a _ ha
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [stdBasis_apply, if_neg ha]
    ring
  · intro h
    exact absurd (Finset.mem_univ u) h
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [stdBasis_apply, if_pos rfl]
    ring

/-- Every row of every matrix of the critical block of `T` lies in the preimage of `C_c(T)`. -/
theorem funOfCoeff_row_mem_colSpaceAt {t : ℕ} (c : Fin t)
    {T : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} {Z : F2Vec (Fin t × ι × ι)} (hZ : Z ∈ T)
    (u : ι) : funOfCoeff (fun v => unblock c Z (u, v)) ∈ colSpaceAt c T := by
  have hmem : unblock c Z ∈ T.map (unblock c) := ⟨Z, hZ, rfl⟩
  refine imSpace_le_colSpace hmem ?_
  exact ⟨stdBasis u, bilinOfCoeff_stdBasis (unblock c Z) u⟩

/-- **The action fixes a subspace pointwise** as soon as `R` fixes the preimage of its critical
column space pointwise: the rows of its critical block all lie there. -/
theorem colBlockAct_eq_self_of_fixing {t : ℕ} {c : Fin t} {R : F2Vec ι →ₗ[ZMod 2] F2Vec ι}
    {T : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hfix : ∀ x ∈ Submodule.comap funOfCoeffLin (colSpaceAt c T), R x = x)
    {Z : F2Vec (Fin t × ι × ι)} (hZ : Z ∈ T) : colBlockAct c R Z = Z := by
  refine eq_of_forall_unblock_eq fun j => ?_
  by_cases hj : j = c
  · subst hj
    rw [unblock_colBlockAct]
    funext p
    rw [rowAct_apply]
    have hrow : (fun v => unblock j Z (p.1, v)) ∈ Submodule.comap funOfCoeffLin (colSpaceAt j T) :=
      funOfCoeff_row_mem_colSpaceAt j hZ p.1
    rw [hfix _ hrow]
  · rw [unblock_colBlockAct_of_ne hj]

/-- The image of a subspace fixed pointwise is itself. -/
theorem map_colBlockAct_eq_self {t : ℕ} {c : Fin t} {R : F2Vec ι →ₗ[ZMod 2] F2Vec ι}
    {T : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hfix : ∀ x ∈ Submodule.comap funOfCoeffLin (colSpaceAt c T), R x = x) :
    Submodule.map (colBlockAct c R) T = T := by
  refine le_antisymm ?_ ?_
  · rintro z ⟨x, hx, rfl⟩
    rwa [colBlockAct_eq_self_of_fixing hfix hx]
  · intro z hz
    exact ⟨z, hz, colBlockAct_eq_self_of_fixing hfix hz⟩

/-! ## A symmetric family is no more concentrated than uniform

The probabilistic half of the gap, stated for an abstract family `F` of objects carrying a
subspace `Y L`.  All that is used is the *symmetry* hypothesis `htrans`: the number of members of
the family whose subspace contains a given vector `z ∉ W₀` does not depend on `z`.  Double
counting then pins that number to `|F|(2^B-1)/(2^N-1)`, and a union bound over the `2^A - 1`
directions of `X/W₀` gives Equation (6.3) for the family, without assuming that the family is
uniform. -/

section ColCount

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- A `k`-dimensional `𝔽₂`-subspace has `2^k` elements. -/
theorem card_filter_mem_eq [Fintype V] [DecidableEq V] (P : Submodule (ZMod 2) V) {k : ℕ}
    (hP : Module.finrank (ZMod 2) P = k) :
    (Finset.univ.filter fun z => z ∈ P).card = 2 ^ k := by
  rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2) (V := P), ZMod.card, hP]

/-- The number of elements of `P` outside a subspace `Q ≤ P`. -/
theorem card_filter_mem_not_mem [Fintype V] [DecidableEq V] {P Q : Submodule (ZMod 2) V}
    (hQP : Q ≤ P) {k j : ℕ} (hP : Module.finrank (ZMod 2) P = k)
    (hQ : Module.finrank (ZMod 2) Q = j) :
    (Finset.univ.filter fun z => z ∈ P ∧ z ∉ Q).card = 2 ^ k - 2 ^ j := by
  classical
  have hset : (Finset.univ.filter fun z => z ∈ P ∧ z ∉ Q)
      = (Finset.univ.filter fun z => z ∈ P) \ (Finset.univ.filter fun z => z ∈ Q) := by
    ext z
    simp [Finset.mem_sdiff]
  have hsub : (Finset.univ.filter fun z => z ∈ Q) ⊆ (Finset.univ.filter fun z => z ∈ P) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hQP hz
  rw [hset, Finset.card_sdiff_of_subset hsub, card_filter_mem_eq P hP, card_filter_mem_eq Q hQ]

/-- Double counting an incidence relation between two finite sets. -/
theorem sum_card_filter_comm {α β : Type*} (S : Finset α) (F : Finset β) (r : α → β → Prop)
    [∀ a b, Decidable (r a b)] :
    ∑ z ∈ S, (F.filter fun L => r z L).card = ∑ L ∈ F, (S.filter fun z => r z L).card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]

/-- **The union bound (6.3) for a symmetric family.**  `W₀ ≤ X ≤ Amb` are fixed subspaces with
`dim W₀ = w`, `dim X = w + A`, `dim Amb = w + N`; each member `L` of the family carries a subspace
`W₀ ≤ Y L ≤ Amb` with `dim Y L = w + B`; and the family is *symmetric*: the number of `L` with
`z ∈ Y L` is the same for every `z ∈ Amb \ W₀`.

Then the probability that some vector of `X` outside `W₀` lies in `Y L` is at most
`(2^A - 1)(2^B - 1)/(2^N - 1)`, exactly the bound `grProb_inf_ne_bot_le` gives for a *uniform*
`B`-space.  Symmetry alone suffices: no uniformity of the family is assumed. -/
theorem finsetProb_le_of_transitive {α : Type*} [Fintype V] [DecidableEq V]
    {F : Finset α} {Y : α → Submodule (ZMod 2) V}
    {W₀ X Amb : Submodule (ZMod 2) V} {w A B N : ℕ}
    (hW₀ : Module.finrank (ZMod 2) W₀ = w)
    (hX : Module.finrank (ZMod 2) X = w + A)
    (hAmb : Module.finrank (ZMod 2) Amb = w + N)
    (hW₀X : W₀ ≤ X) (hXAmb : X ≤ Amb)
    (hYdim : ∀ L ∈ F, Module.finrank (ZMod 2) (Y L) = w + B)
    (hW₀Y : ∀ L ∈ F, W₀ ≤ Y L) (hYAmb : ∀ L ∈ F, Y L ≤ Amb)
    (htrans : ∀ z ∈ Amb, z ∉ W₀ → ∀ z' ∈ Amb, z' ∉ W₀ →
      (F.filter fun L => z ∈ Y L).card = (F.filter fun L => z' ∈ Y L).card) :
    finsetProb F (fun L => ∃ z ∈ X, z ∉ W₀ ∧ z ∈ Y L)
      ≤ ((2 : ℝ) ^ A - 1) * ((2 : ℝ) ^ B - 1) / ((2 : ℝ) ^ N - 1) := by
  classical
  have hW₀Amb : W₀ ≤ Amb := le_trans hW₀X hXAmb
  have hcast : ∀ n : ℕ, ((2 ^ n - 1 : ℕ) : ℝ) = (2 : ℝ) ^ n - 1 := by
    intro n
    have h1 : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_two_pow
    rw [Nat.cast_sub h1]
    push_cast
    ring
  set Ev : Finset α := F.filter (fun L => ∃ z ∈ X, z ∉ W₀ ∧ z ∈ Y L) with hEvdef
  have hprob : finsetProb F (fun L => ∃ z ∈ X, z ∉ W₀ ∧ z ∈ Y L) = (Ev.card : ℝ) / (F.card : ℝ) :=
    finsetProb_eq_card_div _ _
  -- the degenerate regime `N = 0`: there is nothing outside `W₀` at all
  rcases Nat.eq_zero_or_pos N with rfl | hN1
  · have hEq : W₀ = Amb := by
      refine Submodule.eq_of_le_of_finrank_eq hW₀Amb ?_
      rw [hW₀, hAmb, Nat.add_zero]
    have hEv : Ev = ∅ := by
      rw [hEvdef]
      refine Finset.filter_eq_empty_iff.2 fun L _ => ?_
      rintro ⟨z, hz, hzn, -⟩
      exact hzn (hEq ▸ hXAmb hz)
    rw [hprob, hEv]
    simp
  -- the two vector sets, and the incidence counts
  set p : ℕ := 2 ^ w with hpdef
  have hppos : 0 < p := Nat.two_pow_pos w
  have hfac : ∀ k : ℕ, 2 ^ (w + k) - 2 ^ w = p * (2 ^ k - 1) := by
    intro k
    rw [hpdef, pow_add, Nat.mul_sub, mul_one]
  set D : Finset V := Finset.univ.filter (fun z => z ∈ X ∧ z ∉ W₀) with hDdef
  set Dall : Finset V := Finset.univ.filter (fun z => z ∈ Amb ∧ z ∉ W₀) with hDalldef
  have hDcard : D.card = p * (2 ^ A - 1) := by
    rw [hDdef, card_filter_mem_not_mem hW₀X hX hW₀, hfac]
  have hDallcard : Dall.card = p * (2 ^ N - 1) := by
    rw [hDalldef, card_filter_mem_not_mem hW₀Amb hAmb hW₀, hfac]
  have h2N : 2 ≤ 2 ^ N := by
    calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN1
  have hDallne : Dall.Nonempty := by
    rw [← Finset.card_pos, hDallcard]
    exact Nat.mul_pos hppos (by omega)
  obtain ⟨z₀, hz₀⟩ := hDallne
  have hz₀mem : z₀ ∈ Amb ∧ z₀ ∉ W₀ := by
    rw [hDalldef, Finset.mem_filter] at hz₀
    exact hz₀.2
  set K : ℕ := (F.filter fun L => z₀ ∈ Y L).card with hKdef
  -- every `z ∈ Amb \ W₀` is contained in exactly `K` members of the family
  have hconst : ∀ z ∈ Dall, (F.filter fun L => z ∈ Y L).card = K := by
    intro z hz
    rw [hDalldef, Finset.mem_filter] at hz
    exact htrans z hz.2.1 hz.2.2 z₀ hz₀mem.1 hz₀mem.2
  -- the first double count fixes `K`
  have hinner : ∀ L ∈ F, (Dall.filter fun z => z ∈ Y L).card = p * (2 ^ B - 1) := by
    intro L hL
    have hset : (Dall.filter fun z => z ∈ Y L)
        = Finset.univ.filter (fun z => z ∈ Y L ∧ z ∉ W₀) := by
      ext z
      simp only [hDalldef, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨-, hzn⟩, hzY⟩
        exact ⟨hzY, hzn⟩
      · rintro ⟨hzY, hzn⟩
        exact ⟨⟨hYAmb L hL hzY, hzn⟩, hzY⟩
    rw [hset, card_filter_mem_not_mem (hW₀Y L hL) (hYdim L hL) hW₀, hfac]
  have hcount1 : Dall.card * K = F.card * (p * (2 ^ B - 1)) := by
    have h1 : ∑ z ∈ Dall, (F.filter fun L => z ∈ Y L).card = Dall.card * K := by
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    have h2 : ∑ L ∈ F, (Dall.filter fun z => z ∈ Y L).card = F.card * (p * (2 ^ B - 1)) := by
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    rw [← h1, sum_card_filter_comm Dall F (fun z L => z ∈ Y L), h2]
  have hKcancel : (2 ^ N - 1) * K = F.card * (2 ^ B - 1) := by
    refine Nat.eq_of_mul_eq_mul_left hppos ?_
    calc p * ((2 ^ N - 1) * K) = (p * (2 ^ N - 1)) * K := by ring
      _ = Dall.card * K := by rw [hDallcard]
      _ = F.card * (p * (2 ^ B - 1)) := hcount1
      _ = p * (F.card * (2 ^ B - 1)) := by ring
  -- the second double count bounds the event
  have hEvsum : p * Ev.card ≤ ∑ L ∈ F, (D.filter fun z => z ∈ Y L).card := by
    have hsub : Ev ⊆ F := Finset.filter_subset _ _
    have hlow : ∀ L ∈ Ev, p ≤ (D.filter fun z => z ∈ Y L).card := by
      intro L hL
      rw [hEvdef, Finset.mem_filter] at hL
      obtain ⟨hLF, z₁, hz₁X, hz₁n, hz₁Y⟩ := hL
      have hinj : ∀ u ∈ (Finset.univ.filter fun u : V => u ∈ W₀),
          z₁ + u ∈ D.filter fun z => z ∈ Y L := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp only [hDdef, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨add_mem hz₁X (hW₀X hu), fun hc => hz₁n ?_, ⟩, add_mem hz₁Y (hW₀Y L hLF hu)⟩
        have : z₁ = (z₁ + u) + u := by rw [add_assoc, add_self_eq_zero_two, add_zero]
        rw [this]
        exact add_mem hc hu
      have hcard := Finset.card_le_card_of_injOn (fun u => z₁ + u) hinj
        (fun a _ b _ hab => by simpa using hab)
      rwa [card_filter_mem_eq W₀ hW₀] at hcard
    calc p * Ev.card = Ev.card * p := by ring
      _ = ∑ _L ∈ Ev, p := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ L ∈ Ev, (D.filter fun z => z ∈ Y L).card := Finset.sum_le_sum hlow
      _ ≤ ∑ L ∈ F, (D.filter fun z => z ∈ Y L).card :=
          Finset.sum_le_sum_of_subset hsub
  have hDsum : ∑ L ∈ F, (D.filter fun z => z ∈ Y L).card = D.card * K := by
    have hconstD : ∀ z ∈ D, (F.filter fun L => z ∈ Y L).card = K := by
      intro z hz
      rw [hDdef, Finset.mem_filter] at hz
      exact htrans z (hXAmb hz.2.1) hz.2.2 z₀ hz₀mem.1 hz₀mem.2
    rw [← sum_card_filter_comm D F (fun z L => z ∈ Y L), Finset.sum_congr rfl hconstD,
      Finset.sum_const, smul_eq_mul]
  have hEvle : Ev.card ≤ (2 ^ A - 1) * K := by
    refine Nat.le_of_mul_le_mul_left ?_ hppos
    calc p * Ev.card ≤ D.card * K := by rw [← hDsum]; exact hEvsum
      _ = (p * (2 ^ A - 1)) * K := by rw [hDcard]
      _ = p * ((2 ^ A - 1) * K) := by ring
  have hfinal : Ev.card * (2 ^ N - 1) ≤ (2 ^ A - 1) * (2 ^ B - 1) * F.card := by
    calc Ev.card * (2 ^ N - 1) ≤ ((2 ^ A - 1) * K) * (2 ^ N - 1) :=
          Nat.mul_le_mul_right _ hEvle
      _ = (2 ^ A - 1) * ((2 ^ N - 1) * K) := by ring
      _ = (2 ^ A - 1) * (F.card * (2 ^ B - 1)) := by rw [hKcancel]
      _ = (2 ^ A - 1) * (2 ^ B - 1) * F.card := by ring
  -- transfer to `ℝ`
  have hNpos : (0 : ℝ) < (2 : ℝ) ^ N - 1 := by
    have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hN1
    rw [pow_one] at h1
    linarith
  have hApos : (0 : ℝ) ≤ (2 : ℝ) ^ A - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ A := one_le_pow₀ (by norm_num)
    linarith
  have hBpos : (0 : ℝ) ≤ (2 : ℝ) ^ B - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ B := one_le_pow₀ (by norm_num)
    linarith
  rw [hprob]
  rcases Nat.eq_zero_or_pos F.card with hF | hF
  · rw [hF]
    simp only [Nat.cast_zero, div_zero]
    positivity
  · rw [div_le_div_iff₀ (by exact_mod_cast hF) hNpos]
    have hR : (Ev.card : ℝ) * ((2 : ℝ) ^ N - 1)
        ≤ ((2 : ℝ) ^ A - 1) * ((2 : ℝ) ^ B - 1) * (F.card : ℝ) := by
      have hc : ((Ev.card * (2 ^ N - 1) : ℕ) : ℝ)
          ≤ (((2 ^ A - 1) * (2 ^ B - 1) * F.card : ℕ) : ℝ) := by exact_mod_cast hfinal
      push_cast [hcast] at hc
      linarith
    linarith

end ColCount

/-! ## The conditioned mixed-type family is symmetric -/

/-- The right factors of an advice component supported on `E'_c` span inside `𝔽₂^{E'_c}`. -/
theorem rightSpan_le_coordSubspace {ℓ s q : ℕ} {A : Fin q → F2Vec ι} {S : Finset ι}
    (hA : ∀ k, A k ∈ coordSubspace S) : rightSpan ℓ s A ≤ coordSubspace S := by
  rw [rightSpan, Submodule.span_le]
  rintro z ⟨p, -, rfl⟩
  unfold lvecRight advEntry
  dsimp only
  split
  · exact hA _
  · exact Submodule.zero_mem _

/-- The ambient space of the column-space argument: the `n`-dimensional space
`funOfCoeffLin '' 𝔽₂^{E'_c}`, `n = |E'_c|`. -/
theorem finrank_map_funOfCoeff_coordSubspace (S : Finset ι) :
    Module.finrank (ZMod 2) (Submodule.map funOfCoeffLin (coordSubspace S)) = S.card := by
  rw [← finrank_coordSubspace S]
  exact (((coordSubspace S).equivMapOfInjective funOfCoeffLin
    funOfCoeffLin_injective).finrank_eq).symm

theorem MGr.colSpaceAt_le_ambient {t ℓ s : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    {c : Fin t} (hc : c ∈ J) {L : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hL : MGr J Es ℓ s L) :
    colSpaceAt c L ≤ Submodule.map funOfCoeffLin (coordSubspace (Es c)) := by
  obtain ⟨A, hA, rfl⟩ := hL
  rw [colSpaceAt_sigmaAdv_eq_map hc (hA.2 c hc)]
  exact Submodule.map_mono (rightSpan_le_coordSubspace fun k => (hA.1.2 c hc).1 k)

/-- The action carries the column space along: if `z = funOfCoeff y` lies in `C_c(L)` then
`funOfCoeff (R y)` lies in the column space of the image of `L`. -/
theorem mem_colSpaceAt_map_colBlockAct {t ℓ s : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    {c : Fin t} (hc : c ∈ J) {R : F2Vec ι →ₗ[ZMod 2] F2Vec ι} (hRinj : Function.Injective R)
    (hR : ∀ x ∈ coordSubspace (Es c), R x ∈ coordSubspace (Es c))
    {L : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hL : MGr J Es ℓ s L) {y : F2Vec ι}
    (hy : funOfCoeffLin y ∈ colSpaceAt c L) :
    funOfCoeffLin (R y) ∈ colSpaceAt c (Submodule.map (colBlockAct c R) L) := by
  obtain ⟨A, hA, rfl⟩ := hL
  have hsat := hA.2 c hc
  have hsat' := (isSatAdvice_twistAdv hc hRinj hR hA).2 c hc
  rw [colSpaceAt_sigmaAdv_eq_map hc hsat] at hy
  obtain ⟨x, hx, hxy⟩ := hy
  have hxy' : x = y := funOfCoeffLin_injective hxy
  subst hxy'
  rw [colSpaceAt_map_colBlockAct hc R hsat']
  exact ⟨R x, ⟨x, hx, rfl⟩, rfl⟩

/-- **The symmetry of the conditioned family.**

Condition the mixed-type level on `Q* ≤ L`.  For two vectors `z, z'` of the ambient
`funOfCoeffLin '' 𝔽₂^{E'_c}` *outside* `C_c(Q*)`, the members of the conditioned family whose
column space contains `z` are at least as many as those containing `z'`: the subgroup of
invertible right actions `X ↦ X Rᵀ` on the critical block that fixes `Q*` **pointwise**
(`colBlockAct_eq_self_of_fixing`, `map_colBlockAct_eq_self`) preserves the family
(`MGr_map_colBlockAct`) and still moves `z` to `z'` (`exists_linearEquiv_fixing_within`). -/
theorem card_filter_mem_colSpaceAt_le {t e s : ℕ} {J : Finset (Fin t)} {c : Fin t} (hc : c ∈ J)
    {Es : Fin t → Finset ι} {Q' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hQ'amb : colSpaceAt c Q' ≤ Submodule.map funOfCoeffLin (coordSubspace (Es c)))
    {z z' : F2Vec ι →ₗ[ZMod 2] ZMod 2}
    (hz : z ∈ Submodule.map funOfCoeffLin (coordSubspace (Es c))) (hzn : z ∉ colSpaceAt c Q')
    (hz' : z' ∈ Submodule.map funOfCoeffLin (coordSubspace (Es c)))
    (hzn' : z' ∉ colSpaceAt c Q') :
    (((mgrFinset J Es e s).filter fun L => Q' ≤ L).filter fun L => z ∈ colSpaceAt c L).card
      ≤ (((mgrFinset J Es e s).filter fun L => Q' ≤ L).filter
          fun L => z' ∈ colSpaceAt c L).card := by
  classical
  obtain ⟨y, hyc, rfl⟩ := hz
  obtain ⟨y', hyc', rfl⟩ := hz'
  set Y₀ : Submodule (ZMod 2) (F2Vec ι) := Submodule.comap funOfCoeffLin (colSpaceAt c Q')
    with hY₀def
  have hY₀le : Y₀ ≤ coordSubspace (Es c) := by
    intro x hx
    obtain ⟨x', hx', hxx'⟩ := hQ'amb hx
    rwa [funOfCoeffLin_injective hxx'] at hx'
  have hyn : y ∉ Y₀ := hzn
  have hyn' : y' ∉ Y₀ := hzn'
  obtain ⟨R, hRfix, hRVc, hRy⟩ :=
    exists_linearEquiv_fixing_within (V := F2Vec ι) hY₀le hyc hyc' hyn hyn'
  have hRinj : Function.Injective (R : F2Vec ι →ₗ[ZMod 2] F2Vec ι) := R.injective
  have hRVc' : ∀ x ∈ coordSubspace (Es c), (R : F2Vec ι →ₗ[ZMod 2] F2Vec ι) x ∈
      coordSubspace (Es c) := hRVc
  have hfixQ' : Submodule.map (colBlockAct c (R : F2Vec ι →ₗ[ZMod 2] F2Vec ι)) Q' = Q' :=
    map_colBlockAct_eq_self hRfix
  refine Finset.card_le_card_of_injOn
    (fun L => Submodule.map (colBlockAct c (R : F2Vec ι →ₗ[ZMod 2] F2Vec ι)) L) ?_ ?_
  · intro L hL
    have h1 := Finset.mem_filter.1 hL
    have h2 := Finset.mem_filter.1 h1.1
    have hLMGr : MGr J Es e s L := mem_mgrFinset.1 h2.1
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2
      ⟨mem_mgrFinset.2 (MGr_map_colBlockAct hc hRinj hRVc' hLMGr), ?_⟩, ?_⟩
    · rw [← hfixQ']
      exact Submodule.map_mono h2.2
    · have hRy' : (R : F2Vec ι →ₗ[ZMod 2] F2Vec ι) y = y' := hRy
      have hmem := mem_colSpaceAt_map_colBlockAct hc hRinj hRVc' hLMGr (y := y) h1.2
      rwa [hRy'] at hmem
  · intro a _ b _ hab
    exact Submodule.map_injective_of_injective (colBlockAct_injective c hRinj) hab

/-- The symmetry, as the equality of counts that `finsetProb_le_of_transitive` takes as
hypothesis. -/
theorem card_filter_mem_colSpaceAt_congr {t e s : ℕ} {J : Finset (Fin t)} {c : Fin t} (hc : c ∈ J)
    {Es : Fin t → Finset ι} {Q' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hQ'amb : colSpaceAt c Q' ≤ Submodule.map funOfCoeffLin (coordSubspace (Es c)))
    {z z' : F2Vec ι →ₗ[ZMod 2] ZMod 2}
    (hz : z ∈ Submodule.map funOfCoeffLin (coordSubspace (Es c))) (hzn : z ∉ colSpaceAt c Q')
    (hz' : z' ∈ Submodule.map funOfCoeffLin (coordSubspace (Es c)))
    (hzn' : z' ∉ colSpaceAt c Q') :
    (((mgrFinset J Es e s).filter fun L => Q' ≤ L).filter fun L => z ∈ colSpaceAt c L).card
      = (((mgrFinset J Es e s).filter fun L => Q' ≤ L).filter
          fun L => z' ∈ colSpaceAt c L).card :=
  le_antisymm (card_filter_mem_colSpaceAt_le hc hQ'amb hz hzn hz' hzn')
    (card_filter_mem_colSpaceAt_le hc hQ'amb hz' hzn' hz hzn)

/-- Monotonicity of a counting probability in its event. -/
theorem finsetProb_mono_of_imp {α : Type*} (S : Finset α) {E E' : α → Prop}
    (h : ∀ x ∈ S, E x → E' x) : finsetProb S E ≤ finsetProb S E' := by
  classical
  rw [finsetProb_eq_card_div, finsetProb_eq_card_div]
  have hsub : S.filter E ⊆ S.filter E' := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, h x hx.1 hx.2⟩
  gcongr

/-- **The hyperplane branch of the replacement law loses the column-space memory.**

Fix a hyperplane `Q* < Q`.  Working modulo `C_c(Q*)` inside the `n`-dimensional ambient
`funOfCoeff '' 𝔽₂^{E'_c}` (`n = |E'_c|`, by `finrank_map_funOfCoeff_coordSubspace`), `C_c(Q)` is a
*fixed* `A`-space, while `C_c(L)/C_c(Q*)` is a `B`-space in an `N`-space.  Property (6.2)
*requires* the two to meet, because `A > Δ` (`hΔ`): with a zero quotient intersection one has
`dim(C_c(Q) ∩ C_c(L)) = dim C_c(Q*) = r_q - A < r_q - Δ`.  That deterministic step is
`colSpaceAt_inf_lt_of_colMemory`.

The probability of meeting is then at most `ε_col = (2^A - 1)(2^B - 1)/(2^N - 1)`, which is
Equation (6.3).  The conditioned family `{L ∈ MGr_J(ℰ', e, 2m) : Q* ≤ L}` is not claimed to be
uniform on the Grassmannian, and need not be.  What is proved
(`card_filter_mem_colSpaceAt_congr`) is that it is **symmetric**: the invertible right actions
`X ↦ X Rᵀ` on the critical block whose `R` fixes the preimage of `C_c(Q*)` pointwise preserve the
family (`MGr_map_colBlockAct`) and fix `Q*` pointwise (`map_colBlockAct_eq_self`), and they
already act transitively on the vectors outside `C_c(Q*)` (`exists_linearEquiv_fixing_within`).
Symmetry is all the counting needs: `finsetProb_le_of_transitive` derives `ε_col` from it by
double counting, with the same bound `grProb_inf_ne_bot_le` gives in the uniform case.

The hypotheses `hA`, `hB`, `hN` name the three differences: by the restriction form of the
dimension formula (6.1), `dim C_c(Q*) = r_{q-1}`, `dim C_c(Q) = r_q` and `dim C_c(L) = r_ℓ`, so
`A = r_q - r_{q-1}`, `B = r_ℓ - r_{q-1}` and `N = n - r_{q-1}`.  There `A = 2^{ℓ+1-q}·m` and
`Δ = m`, so `hΔ` holds whenever `q ≤ ℓ`. -/
theorem replacement_hyperplane_colMemory_le {t e m q A B N : ℕ} {J : Finset (Fin t)} {c : Fin t}
    (hc : c ∈ J) {Es : Fin t → Finset ι}
    {Q Q' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hQ : MGr J Es q (2 ^ (e + 1 - q) * m) Q)
    (hQ' : Q' ∈ hyperplanesIn Q)
    (hΔ : m < A)
    (hA : Module.finrank (ZMod 2) (colSpaceAt c Q)
        = Module.finrank (ZMod 2) (colSpaceAt c Q') + A)
    (hB : (2 ^ e - 1) * (2 * m) = Module.finrank (ZMod 2) (colSpaceAt c Q') + B)
    (hN : (Es c).card = Module.finrank (ZMod 2) (colSpaceAt c Q') + N) :
    finsetProb ((mgrFinset J Es e (2 * m)).filter fun L => Q' ≤ L)
        (fun L => ColMemory c Q ((2 ^ q - 1) * (2 ^ (e + 1 - q) * m)) m L)
      ≤ ((2 : ℝ) ^ A - 1) * ((2 : ℝ) ^ B - 1) / ((2 : ℝ) ^ N - 1) := by
  classical
  letI : Finite (F2Vec ι →ₗ[ZMod 2] ZMod 2) :=
    Finite.of_injective (fun f : F2Vec ι →ₗ[ZMod 2] ZMod 2 => (f : F2Vec ι → ZMod 2))
      DFunLike.coe_injective
  letI : Fintype (F2Vec ι →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
  letI : DecidableEq (F2Vec ι →ₗ[ZMod 2] ZMod 2) := Classical.decEq _
  rw [hyperplanesIn, Finset.mem_filter] at hQ'
  obtain ⟨-, hQ'Q, -⟩ := hQ'
  have hXAmb : colSpaceAt c Q ≤ Submodule.map funOfCoeffLin (coordSubspace (Es c)) :=
    MGr.colSpaceAt_le_ambient hc hQ
  have hW₀X : colSpaceAt c Q' ≤ colSpaceAt c Q := colSpaceAt_mono c hQ'Q
  have hQ'amb : colSpaceAt c Q' ≤ Submodule.map funOfCoeffLin (coordSubspace (Es c)) :=
    le_trans hW₀X hXAmb
  have hAmbdim : Module.finrank (ZMod 2) (Submodule.map funOfCoeffLin (coordSubspace (Es c)))
      = Module.finrank (ZMod 2) (colSpaceAt c Q') + N := by
    rw [finrank_map_funOfCoeff_coordSubspace]
    exact hN
  have hmemF : ∀ L ∈ (mgrFinset J Es e (2 * m)).filter fun L => Q' ≤ L,
      MGr J Es e (2 * m) L ∧ Q' ≤ L := by
    intro L hL
    have h := Finset.mem_filter.1 hL
    exact ⟨mem_mgrFinset.1 h.1, h.2⟩
  refine le_trans (finsetProb_mono_of_imp _ ?_)
    (finsetProb_le_of_transitive (Y := fun L => colSpaceAt c L)
      (W₀ := colSpaceAt c Q') (X := colSpaceAt c Q)
      (Amb := Submodule.map funOfCoeffLin (coordSubspace (Es c))) rfl hA hAmbdim hW₀X hXAmb
      (fun L hL => by rw [MGr.finrank_colSpaceAt hc (hmemF L hL).1]; exact hB)
      (fun L hL => colSpaceAt_mono c (hmemF L hL).2)
      (fun L hL => MGr.colSpaceAt_le_ambient hc (hmemF L hL).1)
      (fun z hz hzn z' hz' hzn' =>
        card_filter_mem_colSpaceAt_congr hc hQ'amb hz hzn hz' hzn'))
  intro L hL hmem
  have hlt := colSpaceAt_inf_lt_of_colMemory hQ'Q (hmemF L hL).2 hΔ
    (MGr.finrank_colSpaceAt hc hQ) hA hmem
  obtain ⟨z, hzmem, hzn⟩ := SetLike.exists_of_lt hlt
  exact ⟨z, (Submodule.mem_inf.1 hzmem).1, hzn, (Submodule.mem_inf.1 hzmem).2⟩

/-- **The restriction form of the dimension formula (6.1).**  Restricting a saturated mixed-type
code to a lower-dimensional parameter subspace gives exactly the same formula at that dimension:
a hyperplane `Q* < Q` of a mixed-type `q`-space of multiplicity `m_q` has
`dim C_c(Q*) = (2^{q-1} - 1)·(2·m_q) = r_{q-1}`. -/
theorem finrank_colSpaceAt_hyperplane {t q mq : ℕ} {J : Finset (Fin t)} {c : Fin t} (hc : c ∈ J)
    {Es : Fin t → Finset ι} {Q Q' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hq1 : 1 ≤ q) (hQ : MGr J Es q mq Q) (hQ' : Q' ∈ hyperplanesIn Q) :
    Module.finrank (ZMod 2) (colSpaceAt c Q') = (2 ^ (q - 1) - 1) * (2 * mq) := by
  classical
  obtain ⟨A, hA, rfl⟩ := hQ
  rw [hyperplanesIn, Finset.mem_filter] at hQ'
  obtain ⟨-, hle, hrk⟩ := hQ'
  -- `Q*` is the image of a parameter subspace `U ≤ 𝔽₂^q`
  set F := mvecLin J mq A with hF
  set U : Submodule (ZMod 2) (F2Vec (Fin q)) := Q'.comap F with hUdef
  have hmap : U.map F = Q' := Submodule.map_comap_eq_self (f := F) (q := Q') hle
  have hcol : colSpaceAt c Q'
      = ⨆ u : U, imSpace (Lvec q mq (A.vec c) (u : F2Vec (Fin q))) := by
    rw [colSpaceAt, ← hmap, ← Submodule.map_comp, colSpace_map]
    exact iSup_congr fun u => by
      rw [LinearMap.comp_apply, hF, mvecLin_apply, unblock_Mvec hc]
  rw [hcol, finrank_colSpace_lvec_on (hA.2 c hc) U]
  rcases Nat.eq_zero_or_pos mq with rfl | hmq
  · simp
  -- the parameter subspace is a hyperplane of `𝔽₂^q`, so it activates `2^q - 2` characters
  have hinj : Function.Injective F := mvecLin_injective ⟨c, hc⟩ hmq hq1 hA
  have hUrank : Module.finrank (ZMod 2) ↥U + 1 = q := by
    have hiso : Module.finrank (ZMod 2) ↥U = Module.finrank (ZMod 2) ↥(U.map F) :=
      (U.equivMapOfInjective F hinj).finrank_eq
    rw [hiso, hmap, hrk]
    exact finrank_sigmaAdv ⟨c, hc⟩ hmq hq1 hA
  rw [card_hadActiveOn (d := 1) hUrank]
  have hp : (2 : ℕ) ^ q = 2 * 2 ^ (q - 1) := by
    conv_lhs => rw [show q = 1 + (q - 1) by omega]
    rw [pow_add, pow_one]
  have hp1 : 1 ≤ (2 : ℕ) ^ (q - 1) := Nat.one_le_two_pow
  rw [show 2 ^ q - 2 ^ 1 = (2 ^ (q - 1) - 1) * 2 by omega]
  ring

/-- **(6.4): the total-variation lower bound.**

Under the actual flag law the column-space memory holds with probability one (pointwise on the
support, `finsetProb_actualSupport_colMemory`); under Claim 6.56's replacement law it holds with
probability at most `2^{-q} + (1 - 2^{-q})·ε_col` (`replacementProb_le`).  Hence the two laws are
separated by at least `(1 - 2^{-q})(1 - ε_col)` on this single event, so

  `d_TV(μ_actual, μ_replacement) ≥ (1 - 2^{-q})(1 - ε_col)`.

The `(1 - 2^{-q})` factor is exactly the probability that the replacement lands in the hyperplane
branch.

This refutes the *distribution comparison* made inside the proof of Claim 6.56, not
Claim 6.56's conclusion or Theorem 1.6. -/
theorem tv_ge_of_colMemory {t e q m : ℕ} {J : Finset (Fin t)} {c : Fin t} (hc : c ∈ J)
    {Es : Fin t → Finset ι} {Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hQ : MGr J Es q (2 ^ (e + 1 - q) * m) Q)
    (hne : (actualSupport J Es e m Q).Nonempty)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hhyp : ∀ Q' ∈ hyperplanesIn Q,
      finsetProb ((mgrFinset J Es e (2 * m)).filter fun L => Q' ≤ L)
        (fun L => ColMemory c Q ((2 ^ q - 1) * (2 ^ (e + 1 - q) * m)) m L) ≤ ε) :
    (1 - (1 / 2 : ℝ) ^ q) * (1 - ε)
      ≤ finsetProb (actualSupport J Es e m Q) (fun L => ColMemory c Q ((2 ^ q - 1) * (2 ^ (e + 1 - q) * m)) m L)
        - replacementProb q Q (mgrFinset J Es e (2 * m)) (fun L => ColMemory c Q ((2 ^ q - 1) * (2 ^ (e + 1 - q) * m)) m L) := by
  rw [finsetProb_actualSupport_colMemory hc hQ hne]
  have hrep := replacementProb_le (q := q) (Q := Q) (S := mgrFinset J Es e (2 * m))
    (E := fun L => ColMemory c Q ((2 ^ q - 1) * (2 ^ (e + 1 - q) * m)) m L) hε hhyp
  have hexp : (1 - (1 / 2 : ℝ) ^ q) * (1 - ε)
      = 1 - ((1 / 2 : ℝ) ^ q + (1 - (1 / 2 : ℝ) ^ q) * ε) := by ring
  rw [hexp]
  linarith

/-- **The separation is not exponentially small.**  When the critical block is large enough that
`ε_col ≤ 1/2` (`col_bound_le_half`) and `q ≥ 1`, the two laws differ by at least `1/4` on a single
event — a constant, not something exponentially small in `ℓ`.  Increasing `s`, `k` or `t` does not
help: the discarded information is structural. -/
theorem tv_ge_quarter {t e q m : ℕ} {J : Finset (Fin t)} {c : Fin t} (hc : c ∈ J)
    {Es : Fin t → Finset ι} {Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hq1 : 1 ≤ q)
    (hQ : MGr J Es q (2 ^ (e + 1 - q) * m) Q)
    (hne : (actualSupport J Es e m Q).Nonempty)
    {ε : ℝ} (hε : 0 ≤ ε) (hεhalf : ε ≤ 1 / 2)
    (hhyp : ∀ Q' ∈ hyperplanesIn Q,
      finsetProb ((mgrFinset J Es e (2 * m)).filter fun L => Q' ≤ L)
        (fun L => ColMemory c Q ((2 ^ q - 1) * (2 ^ (e + 1 - q) * m)) m L) ≤ ε) :
    (1 / 4 : ℝ)
      ≤ finsetProb (actualSupport J Es e m Q) (fun L => ColMemory c Q ((2 ^ q - 1) * (2 ^ (e + 1 - q) * m)) m L)
        - replacementProb q Q (mgrFinset J Es e (2 * m)) (fun L => ColMemory c Q ((2 ^ q - 1) * (2 ^ (e + 1 - q) * m)) m L) := by
  have hmain := tv_ge_of_colMemory hc hQ hne hε hhyp
  have hpow : (1 / 2 : ℝ) ^ q ≤ 1 / 2 := by
    have h : (1 / 2 : ℝ) ^ q ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hq1
    rwa [pow_one] at h
  have hquarter : (1 / 4 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ q) * (1 - ε) := by nlinarith
  linarith

/-- **The two laws are not within exponentially small total variation.**  For any `δ < 1/4`, in
particular for any bound exponentially small in `ℓ`, the probability gap on the single event
`ColMemory` already exceeds `δ`, so no comparison with error `δ` can hold.  As with
`tv_ge_of_colMemory`, this concerns the distribution comparison only. -/
theorem not_le_of_tv_gap {t e q m : ℕ} {J : Finset (Fin t)} {c : Fin t} (hc : c ∈ J)
    {Es : Fin t → Finset ι} {Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hq1 : 1 ≤ q)
    (hQ : MGr J Es q (2 ^ (e + 1 - q) * m) Q)
    (hne : (actualSupport J Es e m Q).Nonempty)
    {ε : ℝ} (hε : 0 ≤ ε) (hεhalf : ε ≤ 1 / 2)
    (hhyp : ∀ Q' ∈ hyperplanesIn Q,
      finsetProb ((mgrFinset J Es e (2 * m)).filter fun L => Q' ≤ L)
        (fun L => ColMemory c Q ((2 ^ q - 1) * (2 ^ (e + 1 - q) * m)) m L) ≤ ε)
    {δ : ℝ} (hδ : δ < 1 / 4) :
    ¬ (finsetProb (actualSupport J Es e m Q) (fun L => ColMemory c Q ((2 ^ q - 1) * (2 ^ (e + 1 - q) * m)) m L)
        - replacementProb q Q (mgrFinset J Es e (2 * m)) (fun L => ColMemory c Q ((2 ^ q - 1) * (2 ^ (e + 1 - q) * m)) m L) ≤ δ) := by
  intro hcon
  have := tv_ge_quarter hc hq1 hQ hne hε hεhalf hhyp
  linarith

/-- **(6.4) in closed form**, with `ε_col` supplied by the union bound rather than assumed.

`A = r_q - r_{q-1}`, `B = r_ℓ - r_{q-1}` and `N = n - r_{q-1}` are named by `hA`, `hB`, `hN`; the
side condition `A + B + 1 ≤ N` is the regime "`n` large compared with `R`".  The conclusion is
that the actual flag law and Claim 6.56's replacement law differ by at least `1/4` on the single
event `ColMemory`: a constant, not something exponentially small in `ℓ`.  As with
`tv_ge_of_colMemory`, this concerns the distribution comparison only. -/
theorem tv_ge_quarter_of_col_regime {t e q m A B N : ℕ} {J : Finset (Fin t)} {c : Fin t}
    (hc : c ∈ J) {Es : Fin t → Finset ι} {Q : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hq1 : 1 ≤ q) (hΔ : m < A)
    (hQ : MGr J Es q (2 ^ (e + 1 - q) * m) Q)
    (hne : (actualSupport J Es e m Q).Nonempty)
    (hA : (2 ^ q - 1) * (2 ^ (e + 1 - q) * m)
        = (2 ^ (q - 1) - 1) * (2 * (2 ^ (e + 1 - q) * m)) + A)
    (hB : (2 ^ e - 1) * (2 * m) = (2 ^ (q - 1) - 1) * (2 * (2 ^ (e + 1 - q) * m)) + B)
    (hN : (Es c).card = (2 ^ (q - 1) - 1) * (2 * (2 ^ (e + 1 - q) * m)) + N)
    (hA1 : 1 ≤ A) (hB1 : 1 ≤ B) (hNle : A + B + 1 ≤ N) :
    (1 / 4 : ℝ)
      ≤ finsetProb (actualSupport J Es e m Q) (fun L => ColMemory c Q ((2 ^ q - 1) * (2 ^ (e + 1 - q) * m)) m L)
        - replacementProb q Q (mgrFinset J Es e (2 * m)) (fun L => ColMemory c Q ((2 ^ q - 1) * (2 ^ (e + 1 - q) * m)) m L) := by
  have hNpos : (0 : ℝ) < (2 : ℝ) ^ N - 1 := by
    have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_one] at h1
    linarith
  have hApos : (0 : ℝ) ≤ (2 : ℝ) ^ A - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ A := one_le_pow₀ (by norm_num)
    linarith
  have hBpos : (0 : ℝ) ≤ (2 : ℝ) ^ B - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ B := one_le_pow₀ (by norm_num)
    linarith
  refine tv_ge_quarter hc hq1 hQ hne (by positivity)
    (col_bound_le_half hA1 hB1 hNle) ?_
  intro Q' hQ'
  refine replacement_hyperplane_colMemory_le hc hQ hQ' hΔ ?_ ?_ ?_
  · rw [MGr.finrank_colSpaceAt hc hQ, finrank_colSpaceAt_hyperplane hc hq1 hQ hQ']
    exact hA
  · rw [finrank_colSpaceAt_hyperplane hc hq1 hQ hQ']
    exact hB
  · rw [finrank_colSpaceAt_hyperplane hc hq1 hQ hQ']
    exact hN

/-- **Sanity check on the parameter constraints of `tv_ge_quarter_of_col_regime`.**  Its numeric
hypotheses are simultaneously satisfiable: take `q = 2`, `e = 3`, `m = 1` (so `Q` has
multiplicity `2^{e+1-q}m = 4`) and a critical block of `20` coordinates.  Then `r_q = 12`,
`r_{q-1} = 8`, `A = 4 > m = Δ`, `B = 6` and `N = 12 ≥ A + B + 1`.

The arithmetic is not satisfiable for every choice: at `q = e + 1` one gets
`A = 2^{e+1-q}m = m` and the side condition `hΔ : m < A` fails, so the theorem is vacuous there.
The check covers the numeric constraints only; it does not exhibit the subspaces `Q ≤ L'` and
`L ≤ L'`, i.e. it does not discharge `hQ` or `hne`. -/
theorem col_regime_parameters_consistent :
    (1 ≤ 2) ∧ ((1 : ℕ) < 4) ∧
      ((2 ^ 2 - 1) * (2 ^ (3 + 1 - 2) * 1)
        = (2 ^ (2 - 1) - 1) * (2 * (2 ^ (3 + 1 - 2) * 1)) + 4) ∧
      ((2 ^ 3 - 1) * (2 * 1) = (2 ^ (2 - 1) - 1) * (2 * (2 ^ (3 + 1 - 2) * 1)) + 6) ∧
      ((20 : ℕ) = (2 ^ (2 - 1) - 1) * (2 * (2 ^ (3 + 1 - 2) * 1)) + 12) ∧
      (1 ≤ 4) ∧ (1 ≤ 6) ∧ (4 + 6 + 1 ≤ 12) := by
  norm_num

end

end Hardness.FourToOne.Inner
