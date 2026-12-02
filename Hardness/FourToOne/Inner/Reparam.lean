import Hardness.FourToOne.Inner.SaturatedCodes
import Hardness.FourToOne.Inner.Game3

/-!
# The reparameterization action on raw advice

Parameter symmetry for the advice sequences of §6 of TR26-179 ("On the Hardness of 4-to-1 Games
with Perfect Completeness"). `exists_satAdvice_reparam` (in `SaturatedCodes`) states that for
every saturated advice `𝒜` and every `g ∈ GL(𝔽₂^d)` there is a saturated `𝒜'` with
`Mvec_J(𝒜', u) = Mvec_J(𝒜, g u)`. This file defines that construction as a map `reparamAdvice`
(`R_g`), proves it is invertible with inverse `R_{g⁻¹}` and preserves `IsAdvice` (the raw
condition of Definition 6.13, on which `uniformAdvice` is supported; saturation is not assumed),
and concludes that the uniform law on `adviceFinset` is invariant under it.

The two kinds of component are transformed differently:

* a noncritical component is a `d`-tuple of tensors and is transformed by a linear change of
  the tuple, `a'_{b'} = ∑_b (g e_{b'})_b · a_b`;
* a critical component is a concatenation of `2s`-blocks indexed by the nonzero characters of
  `𝔽₂^d`, and is transformed by a permutation of complete blocks: `reparamVec`, whose index
  permutation `permFlat` moves the block at `χ ∘ g⁻¹` to the position of `χ`.

Both satisfy `T_{R_g 𝒜}(u) = T_𝒜(g u)` (`Mvec_reparamAdvice`), but only the first is a linear
map of the parameter tuple.

## Use

The change-of-basis argument for Step 1 of Lemma 6.51 (`Hardness/FourToOne/ERRATA.md` E95) takes
`g` in the subgroup `H = GL(U_ℓ)` extended by the identity on the last `d - ℓ` coordinates. Such a
`g` fixes `U_ℓ` and `U_{ℓ+1}` setwise, so `R_g` fixes Alice's `L` and Bob's `L'` while replacing
the hidden zoom-in `Q = T_𝒜(U_q)` by `T_𝒜(g U_q)`. Averaging over `H` makes `Q` conditionally
independent of Bob's question given Alice's. `Mspan_reparamAdvice` is the transport of a whole
parameter subspace, which is the form that argument uses.
-/

namespace Hardness.FourToOne.Inner

open scoped BigOperators Classical

open Games FourToOne.Outer FourToOne.Middle

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The map -/

/-- The noncritical half of the reparameterization: the tuple `(a_1, …, a_d)` becomes
`a'_{b'} = ∑_b (g e_{b'})_b · a_b`, so that its contribution at `u` becomes the old contribution
at `g u`. -/
def reparamTensor {d : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (g : F2Vec (Fin d) ≃ₗ[ZMod 2] F2Vec (Fin d)) (T : Fin d → M) : Fin d → M :=
  fun b' => ∑ b : Fin d, (g (stdBasis b')) b • T b

/-- The reparameterization `R_g` on raw advice, the construction used in the proof of
`exists_satAdvice_reparam`.

The critical components are permuted blockwise (`reparamVec`) and the noncritical ones are
recombined linearly (`reparamTensor`); `IsAdvice` forces the unused half of each component to
vanish and both halves preserve that. -/
def reparamAdvice {t d : ℕ} (s : ℕ) (g : F2Vec (Fin d) ≃ₗ[ZMod 2] F2Vec (Fin d))
    (A : MixedAdvice ι t d (advLength d s)) : MixedAdvice ι t d (advLength d s) :=
  ⟨fun j => reparamTensor g (A.tensor j), fun j => reparamVec s g (A.vec j)⟩

@[simp] theorem reparamAdvice_tensor {t d : ℕ} (s : ℕ)
    (g : F2Vec (Fin d) ≃ₗ[ZMod 2] F2Vec (Fin d)) (A : MixedAdvice ι t d (advLength d s))
    (j : Fin t) : (reparamAdvice s g A).tensor j = reparamTensor g (A.tensor j) := rfl

@[simp] theorem reparamAdvice_vec {t d : ℕ} (s : ℕ)
    (g : F2Vec (Fin d) ≃ₗ[ZMod 2] F2Vec (Fin d)) (A : MixedAdvice ι t d (advLength d s))
    (j : Fin t) : (reparamAdvice s g A).vec j = reparamVec s g (A.vec j) := rfl

/-! ## The reparameterization identity `T_{R_g A}(u) = T_A(g u)` -/

/-- The reparameterization identity, noncritical half: the recombined tuple evaluated at `u`
is the old tuple evaluated at `g u` (`sum_smul_reparamTensor` stated for `reparamTensor`). -/
theorem sum_smul_reparamTensor_eq {d : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (g : F2Vec (Fin d) ≃ₗ[ZMod 2] F2Vec (Fin d)) (T : Fin d → M) (u : F2Vec (Fin d)) :
    ∑ b' : Fin d, u b' • reparamTensor g T b' = ∑ b : Fin d, (g u) b • T b :=
  sum_smul_reparamTensor g T u

/-- The reparameterization identity: `Mvec_J(R_g 𝒜, u) = Mvec_J(𝒜, g u)` for every `u`. -/
theorem Mvec_reparamAdvice {t d : ℕ} (s : ℕ) {J : Finset (Fin t)}
    (g : F2Vec (Fin d) ≃ₗ[ZMod 2] F2Vec (Fin d)) (A : MixedAdvice ι t d (advLength d s))
    (u : F2Vec (Fin d)) : Mvec J s (reparamAdvice s g A) u = Mvec J s A (g u) := by
  classical
  rw [Mvec, Mvec]
  congr 1
  · exact Finset.sum_congr rfl fun c _ =>
      congrArg (block c) (Lvec_reparamVec g (A.vec c) u)
  · exact Finset.sum_congr rfl fun j _ =>
      congrArg (block j) (sum_smul_reparamTensor_eq g (A.tensor j) u)

/-- The parameter-span transport of `Mvec_reparamAdvice`: `Mspan_J(R_g 𝒜, U) = Mspan_J(𝒜, g U)`.
This is the form used for Step 1 of Lemma 6.51: `Q`, `L` and `L'` are all `Mspan`s of nested
parameter subspaces (Proposition 6.17). -/
theorem Mspan_reparamAdvice {t d : ℕ} (s : ℕ) {J : Finset (Fin t)}
    (g : F2Vec (Fin d) ≃ₗ[ZMod 2] F2Vec (Fin d)) (A : MixedAdvice ι t d (advLength d s))
    (U : Submodule (ZMod 2) (F2Vec (Fin d))) :
    Mspan J s (reparamAdvice s g A) U = Mspan J s A (U.map (g : F2Vec (Fin d) →ₗ[ZMod 2] _)) := by
  classical
  ext z
  simp only [mem_Mspan, Submodule.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨g u, ⟨u, hu, rfl⟩, (Mvec_reparamAdvice s g A u).symm ▸ rfl⟩
  · rintro ⟨v, ⟨u, hu, rfl⟩, hv⟩
    exact ⟨u, hu, by rw [Mvec_reparamAdvice]; exact hv⟩

/-- `σ(R_g 𝒜) = σ(𝒜)`: the full span is unchanged, because `g` maps the whole parameter space
onto itself. (The spans of proper parameter subspaces do move.) -/
theorem sigmaAdv_reparamAdvice {t d : ℕ} (s : ℕ) {J : Finset (Fin t)}
    (g : F2Vec (Fin d) ≃ₗ[ZMod 2] F2Vec (Fin d)) (A : MixedAdvice ι t d (advLength d s)) :
    sigmaAdv J s (reparamAdvice s g A) = sigmaAdv J s A := by
  classical
  rw [sigmaAdv_eq_Mspan_top, sigmaAdv_eq_Mspan_top, Mspan_reparamAdvice]
  congr 1
  rw [Submodule.map_top]
  exact LinearMap.range_eq_top.2 g.surjective

/-! ## `R_g` preserves the raw advice condition -/

/-- The recombination of a tuple inside a coordinate subspace stays inside it. -/
theorem reparamTensor_mem {d : ℕ} {g : F2Vec (Fin d) ≃ₗ[ZMod 2] F2Vec (Fin d)}
    {W : Submodule (ZMod 2) (F2Vec (ι × ι))} {T : Fin d → F2Vec (ι × ι)}
    (hT : ∀ b, T b ∈ W) (b' : Fin d) : reparamTensor g T b' ∈ W :=
  Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hT b)

/-- Recombining the zero tuple gives the zero tuple. -/
theorem reparamTensor_of_zero {d : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (g : F2Vec (Fin d) ≃ₗ[ZMod 2] F2Vec (Fin d)) {T : Fin d → M} (hT : ∀ b, T b = 0)
    (b' : Fin d) : reparamTensor g T b' = 0 :=
  Finset.sum_eq_zero fun b _ => by rw [hT b, smul_zero]

/-- A reindexed advice entry is an advice entry: `reparamVec` permutes positions. -/
theorem advEntry_reparamVec_mem {d s : ℕ} (g : F2Vec (Fin d) ≃ₗ[ZMod 2] F2Vec (Fin d))
    {B : Fin (advLength d s) → F2Vec ι} {W : Submodule (ZMod 2) (F2Vec ι)}
    (hB : ∀ m, B m ∈ W) (m : Fin (advLength d s)) : reparamVec s g B m ∈ W := hB _

/-- `R_g` preserves `𝒜_J(ℰ', d, s)`, the raw collection of Definition 6.13, which is the
support of `uniformAdvice`. Saturation is not assumed. -/
theorem isAdvice_reparamAdvice {t d s : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (g : F2Vec (Fin d) ≃ₗ[ZMod 2] F2Vec (Fin d)) {A : MixedAdvice ι t d (advLength d s)}
    (hA : IsAdvice J Es A) : IsAdvice J Es (reparamAdvice s g A) := by
  refine ⟨fun j hj => ⟨fun b => ?_, fun m => ?_⟩, fun c hc => ⟨fun m => ?_, fun b => ?_⟩⟩
  · exact reparamTensor_mem (fun b0 => (hA.1 j hj).1 b0) b
  · exact (hA.1 j hj).2 _
  · exact advEntry_reparamVec_mem g (fun m0 => (hA.2 c hc).1 m0) m
  · exact reparamTensor_of_zero g (fun b0 => (hA.2 c hc).2 b0) b

/-- `R_g` also preserves saturation, so it restricts to `𝒜*_J(ℰ', d, s)`. -/
theorem isSatAdvice_reparamAdvice {t d s : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (g : F2Vec (Fin d) ≃ₗ[ZMod 2] F2Vec (Fin d)) {A : MixedAdvice ι t d (advLength d s)}
    (hA : IsSatAdvice d s J Es A) : IsSatAdvice d s J Es (reparamAdvice s g A) :=
  ⟨isAdvice_reparamAdvice g hA.1, fun c hc => isSaturated_reparamVec g (hA.2 c hc)⟩

/-! ## `R_g` is a bijection -/

/-- The block permutation of `permFlat` is undone by the one for `g⁻¹`. -/
theorem reparamVec_reparamVec {d s : ℕ} (g : F2Vec (Fin d) ≃ₗ[ZMod 2] F2Vec (Fin d))
    (B : Fin (advLength d s) → F2Vec ι) :
    reparamVec s g (reparamVec s g.symm B) = B := by
  classical
  funext m
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact absurd m.2 (by simp [advLength])
  have h2s : 0 < 2 * s := by omega
  have hm2 : (m : ℕ) < 2 * s * (2 ^ d - 1) := m.2
  have hlt : ((m : ℕ) / (2 * s)) < 2 ^ d - 1 := Nat.div_lt_of_lt_mul hm2
  show B ⟨permFlat s g.symm (permFlat s g (m : ℕ)), _⟩ = B m
  have hval : permFlat s g.symm (permFlat s g (m : ℕ)) = (m : ℕ) := by
    have hstep : permFlat s g (m : ℕ)
        = 2 * s * blkFwd g.symm ((m : ℕ) / (2 * s)) + (m : ℕ) % (2 * s) := rfl
    rw [hstep, permFlat_block s g.symm _ _ (Nat.mod_lt _ h2s)]
    have : blkFwd g.symm.symm (blkFwd g.symm ((m : ℕ) / (2 * s))) = (m : ℕ) / (2 * s) :=
      blkFwd_symm_blkFwd g.symm hlt
    rw [this]
    exact Nat.div_add_mod _ _
  congr 1
  exact Fin.ext hval

/-- The tuple recombination is undone by the one for `g⁻¹`. -/
theorem reparamTensor_reparamTensor {d : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (g : F2Vec (Fin d) ≃ₗ[ZMod 2] F2Vec (Fin d)) (T : Fin d → M) :
    reparamTensor g (reparamTensor g.symm T) = T := by
  classical
  funext b'
  have h := sum_smul_reparamTensor_eq g.symm T (g (stdBasis b'))
  show ∑ b : Fin d, (g (stdBasis b')) b • reparamTensor g.symm T b = T b'
  rw [h, g.symm_apply_apply, sum_smul_stdBasis_apply]

/-- `R_g` is invertible, with inverse `R_{g⁻¹}`: `R_g (R_{g⁻¹} 𝒜) = 𝒜`. -/
theorem reparamAdvice_reparamAdvice {t d : ℕ} (s : ℕ)
    (g : F2Vec (Fin d) ≃ₗ[ZMod 2] F2Vec (Fin d)) (A : MixedAdvice ι t d (advLength d s)) :
    reparamAdvice s g (reparamAdvice s g.symm A) = A := by
  refine MixedAdvice.ext (funext fun j => ?_) (funext fun j => ?_)
  · exact reparamTensor_reparamTensor g (A.tensor j)
  · exact reparamVec_reparamVec g (A.vec j)

/-- `R_{g⁻¹} (R_g 𝒜) = 𝒜`. -/
theorem reparamAdvice_reparamAdvice_symm {t d : ℕ} (s : ℕ)
    (g : F2Vec (Fin d) ≃ₗ[ZMod 2] F2Vec (Fin d)) (A : MixedAdvice ι t d (advLength d s)) :
    reparamAdvice s g.symm (reparamAdvice s g A) = A := by
  have h := reparamAdvice_reparamAdvice (ι := ι) (t := t) s g.symm A
  rwa [LinearEquiv.symm_symm] at h

theorem reparamAdvice_injective {t d : ℕ} (s : ℕ)
    (g : F2Vec (Fin d) ≃ₗ[ZMod 2] F2Vec (Fin d)) :
    Function.Injective (reparamAdvice (ι := ι) (t := t) (d := d) s g) := by
  intro A B hAB
  have h := congrArg (reparamAdvice s g.symm) hAB
  rwa [reparamAdvice_reparamAdvice_symm, reparamAdvice_reparamAdvice_symm] at h

theorem reparamAdvice_surjective {t d : ℕ} (s : ℕ)
    (g : F2Vec (Fin d) ≃ₗ[ZMod 2] F2Vec (Fin d)) :
    Function.Surjective (reparamAdvice (ι := ι) (t := t) (d := d) s g) :=
  fun A => ⟨reparamAdvice s g.symm A, reparamAdvice_reparamAdvice s g A⟩

/-- `R_g` as an equivalence of the type of mixed advice sequences. -/
def reparamEquiv {t d : ℕ} (s : ℕ) (g : F2Vec (Fin d) ≃ₗ[ZMod 2] F2Vec (Fin d)) :
    MixedAdvice ι t d (advLength d s) ≃ MixedAdvice ι t d (advLength d s) where
  toFun := reparamAdvice s g
  invFun := reparamAdvice s g.symm
  left_inv A := reparamAdvice_reparamAdvice_symm s g A
  right_inv A := reparamAdvice_reparamAdvice s g A

@[simp] theorem reparamEquiv_apply {t d : ℕ} (s : ℕ)
    (g : F2Vec (Fin d) ≃ₗ[ZMod 2] F2Vec (Fin d)) (A : MixedAdvice ι t d (advLength d s)) :
    reparamEquiv s g A = reparamAdvice s g A := rfl

/-! ## The uniform advice law is invariant -/

/-- `R_g` maps `𝒜_J(ℰ', d, s)` onto itself. -/
theorem image_adviceFinset_reparam {t d s : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι)
    (g : F2Vec (Fin d) ≃ₗ[ZMod 2] F2Vec (Fin d)) :
    (adviceFinset (ι := ι) (t := t) (ℓ := d) (q := advLength d s) J Es).image
        (reparamAdvice s g) = adviceFinset J Es := by
  classical
  ext A
  simp only [Finset.mem_image, mem_adviceFinset]
  constructor
  · rintro ⟨B, hB, rfl⟩
    exact isAdvice_reparamAdvice g hB
  · intro hA
    exact ⟨reparamAdvice s g.symm A, isAdvice_reparamAdvice g.symm hA,
      reparamAdvice_reparamAdvice s g A⟩

/-- The uniform law on the raw advice collection is invariant under the parameter
reparameterization `R_g`, for every `g ∈ GL(𝔽₂^d)`: for every `f`,
`∑_{𝒜 ∈ adviceFinset} f (R_g 𝒜) = ∑_{𝒜 ∈ adviceFinset} f 𝒜`.

The proof uses that `R_g` is a bijection of `adviceFinset` (`reparamAdvice_reparamAdvice`). -/
theorem sum_adviceFinset_reparam {t d s : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι)
    (g : F2Vec (Fin d) ≃ₗ[ZMod 2] F2Vec (Fin d)) {M : Type*} [AddCommMonoid M]
    (f : MixedAdvice ι t d (advLength d s) → M) :
    ∑ A ∈ adviceFinset J Es, f (reparamAdvice s g A) = ∑ A ∈ adviceFinset J Es, f A := by
  classical
  refine Finset.sum_nbij' (fun A => reparamAdvice s g A) (fun A => reparamAdvice s g.symm A)
    ?_ ?_ ?_ ?_ ?_
  · intro A hA
    exact mem_adviceFinset.2 (isAdvice_reparamAdvice g (mem_adviceFinset.1 hA))
  · intro A hA
    exact mem_adviceFinset.2 (isAdvice_reparamAdvice g.symm (mem_adviceFinset.1 hA))
  · intro A _
    exact reparamAdvice_reparamAdvice_symm s g A
  · intro A _
    exact reparamAdvice_reparamAdvice s g A
  · intro A _
    rfl

/-- The cardinality form: for every predicate `P`, the advice sequences `𝒜 ∈ 𝒜_J(ℰ', d, s)` with
`P (R_g 𝒜)` are exactly as many as those with `P 𝒜`. -/
theorem card_filter_adviceFinset_reparam {t d s : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι)
    (g : F2Vec (Fin d) ≃ₗ[ZMod 2] F2Vec (Fin d))
    (P : MixedAdvice ι t d (advLength d s) → Prop) :
    ((adviceFinset J Es).filter fun A => P (reparamAdvice s g A)).card
      = ((adviceFinset J Es).filter P).card := by
  classical
  rw [Finset.card_filter, Finset.card_filter]
  exact sum_adviceFinset_reparam (M := ℕ) J Es g (fun A => if P A then 1 else 0)

/-- The probability form: the uniform law on `𝒜_J(ℰ', d, s)` is `R_g`-invariant. -/
theorem finsetProb_adviceFinset_reparam {t d s : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι)
    (g : F2Vec (Fin d) ≃ₗ[ZMod 2] F2Vec (Fin d))
    (P : MixedAdvice ι t d (advLength d s) → Prop) :
    finsetProb (adviceFinset J Es) (fun A => P (reparamAdvice s g A))
      = finsetProb (adviceFinset J Es) P := by
  classical
  rw [finsetProb_eq_card_div, finsetProb_eq_card_div, card_filter_adviceFinset_reparam]

end

end Hardness.FourToOne.Inner
