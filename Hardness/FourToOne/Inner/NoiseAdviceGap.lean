import Hardness.FourToOne.Inner.CheckSpaceGap

/-!
# The noise meets the advice span: the inclusion (‡) fails pointwise

Definition 6.29 of TR26-179 ("On the Hardness of 4-to-1 Games with Perfect Completeness")
compares the two answers on `L + ⊕𝒰`, which Alice's folded question `(ℰ, 𝒰, L + 𝒩(ℰ,𝒰))` does
not determine (see `Hardness/FourToOne/ERRATA.md` E86). A verifier that sees both questions can
instead compare on `⊕𝒰 + (aliceSpace y ⊓ L')`. That space equals `checkSpace y = L + ⊕𝒰`
(`oplusU_sup_aliceSpace_inf_eq_checkSpace`, in `Hardness.FourToOne.Inner.CheckSpaceGap`) exactly
when

    𝒩(ℰ,𝒰) ⊓ L'  ≤  L + ⊕𝒰                                                       (‡)

holds on the support of `game3Questions`. The module `Hardness.FourToOne.Inner.CheckSpaceGap`
shows that the cruder comparison space `aliceSpace ⊓ bobSpace` (its inclusion (†)) is too large.

This file shows that (‡) fails as a pointwise statement about the support.

The failure comes from the advice, not the subspaces. On the support of `game3Questions`:

* `innerJoint` (Definition 6.8) leaves Bob's tripled sets unchanged off the critical index:
  `E'_j = E_j` for `j ≠ c`.
* `uniformAdvice` is uniform on `adviceFinset`, so every `A` with `IsAdvice (critOne c) ℰ' A`
  occurs with positive probability. `IsAdvice` constrains a non-critical tensor entry only by
  `A.tensor j b ∈ 𝔽₂^{E'_j} ⊗ 𝔽₂^{E'_j}` (Definition 6.13).
* `𝒩₂(E_j)` is spanned by the symmetrised tensors of the whole of `𝔽₂^{E_j}`
  (Definition 6.1(2)), and `symTensor a b ∈ 𝔽₂^{E_j} ⊗ 𝔽₂^{E_j}`.

So `A.tensor j b := symTensor a b` at a non-critical `j` is a legal advice entry
(`symTensor_mem_coordSubspace_prod`) whose `Mvec` value is noise. Putting such an entry at a
tensor coordinate `b` that the `ℓ₁`-truncation `𝒜_{[ℓ₁]}` does not see, but the `(ℓ₁+1)`-truncation
`𝒜_{[ℓ₁+1]}` does, produces a vector of `L' \ L` lying in `𝒩(ℰ,𝒰)` and outside `L + ⊕𝒰`.

`sigmaSub_symTensor_gap` below is the witness, at `ℓ₁ = s = 1`, `t = 2`, `c = 0`, `ι = Fin 3` with
the single triple `(0,1,2)`. Like the (†) witness of `CheckSpaceGap`, it is non-degenerate: the
per-edge noise space `𝒩(E_j)` is nonzero, each `U_j` is nonzero, and Definition 6.8's perturbation
`U'_c ≠ U_c` is proper. `L` is nonzero and `L ≤ L'`, so the degenerate case `L = 0` is excluded
too.

## Scope

(‡) is false pointwise, and the acceptance predicate `Games.Game.accept` must be defined at every
question pair, so it cannot rely on (‡). (‡) does hold with high probability (not formalized
here): a non-critical advice tensor is uniform on `𝔽₂^{E'_j} ⊗ 𝔽₂^{E'_j}`, of dimension
`|E_j|² = 9k²`, while `𝒩₂(E_j)` (the symmetric zero-diagonal tensors) has dimension
`(|E_j| choose 2) ≈ 4.5k²`, so a random advice lands in the noise only with probability
`2^{-Ω(k²)}`. The failure set is exponentially small but nonempty, and `uniformAdvice` gives every
member of it positive probability.

Consequently a game comparing on `⊕𝒰 + (aliceSpace y ⊓ L')` is related to Definition 6.29 only
quantitatively: its value bounds the value of Definition 6.29 up to an additive `Pr[(‡) fails]`,
since the two games have the same acceptance predicate off the exceptional set and the comparison
space is larger on it.
-/

namespace Hardness.FourToOne.Inner

open scoped BigOperators Classical

open Games FourToOne.Outer FourToOne.Middle

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Legality: a symmetrised tensor is a legal non-critical advice entry -/

/-- Definition 6.13 constrains a non-critical advice tensor only to `𝔽₂^{E'} ⊗ 𝔽₂^{E'}`, and a
symmetrised tensor of vectors of `𝔽₂^{E'}` satisfies that.  So the advice may be noise. -/
theorem symTensor_mem_coordSubspace_prod {S : Finset ι} {a b : F2Vec ι}
    (ha : a ∈ coordSubspace S) (hb : b ∈ coordSubspace S) :
    symTensor a b ∈ coordSubspace (S ×ˢ S) :=
  Submodule.add_mem _ (tensorOf_mem_coordSubspace ha hb) (tensorOf_mem_coordSubspace hb ha)

/-! ## `Lvec` of the zero vector advice -/

omit [Fintype ι] [DecidableEq ι] in
theorem tensorOf_zero_left (y : F2Vec ι) : tensorOf (0 : F2Vec ι) y = 0 := by
  funext p
  simp [tensorOf]

omit [Fintype ι] [DecidableEq ι] in
theorem lvecBlock_zero {q : ℕ} (s i : ℕ) :
    lvecBlock (ι := ι) s (0 : Fin q → F2Vec ι) i = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  have h : advEntry (0 : Fin q → F2Vec ι) (2 * s * i + 2 * j) = 0 := by
    unfold advEntry
    split <;> rfl
  rw [h, tensorOf_zero_left]

omit [Fintype ι] [DecidableEq ι] in
theorem Lvec_zero_advice {q : ℕ} (ℓ s : ℕ) (u : F2Vec (Fin ℓ)) :
    Lvec (ι := ι) ℓ s (0 : Fin q → F2Vec ι) u = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [lvecBlock_zero, smul_zero]

/-! ## The witness

`ι = Fin 3` with the single triple `(0,1,2)` (`triple3`, from `CheckSpaceGap`), `t = 2`,
critical index `c = 0`, so `j = 1` is non-critical, and `ℓ₁ = s = 1`. -/

/-- `e₀, e₁, e₂ ∈ 𝔽₂^{Fin 3}`. -/
abbrev gapE (i : Fin 3) : F2Vec (Fin 3) := stdBasis i

/-- Alice's subspace family in the witness: `U_0 = U_1 = ⟨e₀⟩`, nonzero and proper. -/
def gapUs : Fin 2 → Submodule (ZMod 2) (F2Vec (Fin 3)) := fun _ => ZMod 2 ∙ gapE 0

/-- Bob's subspace family in the witness: Definition 6.8's perturbation at the critical index,
`U'_0 = U_0 + ⟨e₁⟩`, `U'_1 = U_1`. -/
def gapUs' : Fin 2 → Submodule (ZMod 2) (F2Vec (Fin 3)) :=
  Function.update gapUs 0 (gapUs 0 ⊔ (ZMod 2 ∙ gapE 1))

/-- The tripled packet `(ℰ,𝒰)` of the witness: two copies of the single triple `(0,1,2)`. -/
def gapPacket : TripledPacket (Fin 3) where
  size := 2
  tripled := fun _ => triple3
  sub := fun j => gapUs j ⊓ coordSubspace triple3.carrier
  sub_le := fun _ => inf_le_right

/-- Bob's tripled sets in the witness: `triple3.carrier` at both indices, so they agree with
Alice's off the critical index. -/
def gapEs' : Fin 2 → Finset (Fin 3) := fun _ => triple3.carrier

/-- The advice.  Non-critical index `1` carries two symmetrised tensors, at tensor coordinates
`0` and `1`; coordinate `1` is invisible to `𝒜_{[1]}` and visible to `𝒜_{[2]}`.  The critical
vector advice is zero, which is legal and kills the critical block of every `Mvec` value. -/
def gapAdvice : MixedAdvice (Fin 3) 2 2 (advLength 2 1) where
  tensor := fun j b =>
    if j = 1 then (if b = 0 then symTensor (gapE 0) (gapE 1) else symTensor (gapE 0) (gapE 2))
    else 0
  vec := fun _ _ => 0

/-- `L = σ(𝒜_{[ℓ₁]})` at `ℓ₁ = 1`. -/
def gapL : Submodule (ZMod 2) (F2Vec (Fin 2 × Fin 3 × Fin 3)) :=
  sigmaSub (0 : Fin 2) 1 1 1 (by omega) gapAdvice

/-- `L' = σ(𝒜_{[ℓ₁+1]})` at `ℓ₁ = 1`. -/
def gapL' : Submodule (ZMod 2) (F2Vec (Fin 2 × Fin 3 × Fin 3)) :=
  sigmaSub (0 : Fin 2) 1 1 2 (by omega) gapAdvice

/-- The escaping vector: `block₁(e₀ ⊗ e₂ + e₂ ⊗ e₀)`. -/
def gapWitness : F2Vec (Fin 2 × Fin 3 × Fin 3) :=
  block (1 : Fin 2) (symTensor (gapE 0) (gapE 2))

/-- The separating functional: the coordinate `(1, 0, 2)` of `𝒱(ℰ)`. -/
def gapSep : F2Vec (Fin 2 × Fin 3 × Fin 3) →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 2 × Fin 3 × Fin 3 => ZMod 2) (1, 0, 2)

/-! ### The advice is legal -/

theorem gapAdvice_isAdvice : IsAdvice (critOne (0 : Fin 2)) gapEs' gapAdvice := by
  have huniv : ∀ z : F2Vec (Fin 3), z ∈ coordSubspace triple3.carrier := by
    intro z
    rw [mem_coordSubspace_iff]
    intro i hi
    rw [carrier_triple3] at hi
    exact absurd (Finset.mem_univ i) hi
  constructor
  · intro j hj
    refine ⟨fun b => ?_, fun m => rfl⟩
    show (if j = 1 then _ else 0) ∈ coordSubspace (gapEs' j ×ˢ gapEs' j)
    split
    · split <;> exact symTensor_mem_coordSubspace_prod (huniv _) (huniv _)
    · exact Submodule.zero_mem _
  · intro c hc
    have hc0 : c = 0 := Finset.mem_singleton.1 hc
    subst hc0
    refine ⟨fun m => Submodule.zero_mem _, fun b => ?_⟩
    show (if (0 : Fin 2) = 1 then
        (if b = 0 then symTensor (gapE 0) (gapE 1) else symTensor (gapE 0) (gapE 2)) else 0) = 0
    rfl

/-! ### `Mvec` of the witness advice -/

/-- Every value of the witness advice's `Mvec` is supported in block `1`, and there it is the
corresponding combination of the two symmetrised tensors. -/
theorem gapAdvice_Mvec {q₀ : ℕ} (h : q₀ ≤ 2) (u : F2Vec (Fin q₀)) :
    Mvec (critOne (0 : Fin 2)) (2 ^ (2 - q₀) * 1) (subAdvice h (advLength_sub_le h) gapAdvice) u
      = block (1 : Fin 2)
        (∑ b : Fin q₀, u b • gapAdvice.tensor (1 : Fin 2) (Fin.castLE h b)) := by
  have hvec : (subAdvice h (advLength_sub_le h) gapAdvice).vec (0 : Fin 2) = 0 := rfl
  have hcompl : (critOne (0 : Fin 2))ᶜ = {1} := by decide
  rw [Mvec, Finset.sum_singleton, hcompl, Finset.sum_singleton, hvec, Lvec_zero_advice,
    map_zero, zero_add]
  rfl

/-! ### The three memberships -/

theorem gapWitness_mem_packetN : gapWitness ∈ gapPacket.packetN := by
  have huniv : ∀ z : F2Vec (Fin 3), z ∈ coordSubspace triple3.carrier := by
    intro z
    rw [mem_coordSubspace_iff]
    intro i hi
    rw [carrier_triple3] at hi
    exact absurd (Finset.mem_univ i) hi
  exact TripledPacket.block_N_mem_packetN (P := gapPacket) (1 : Fin 2)
    (Submodule.mem_sup_right (symTensor_mem_N₂ (huniv _) (huniv _)))

theorem gapWitness_mem_gapL' : gapWitness ∈ gapL' := by
  refine ⟨stdBasis (1 : Fin 2), ?_⟩
  rw [mvecLin_apply, gapAdvice_Mvec (q₀ := 2) (by omega)]
  congr 1
  rw [Fin.sum_univ_two]
  show (0 : ZMod 2) • _ + (1 : ZMod 2) • _ = _
  rw [zero_smul, one_smul, zero_add]
  rfl

/-- `L` is nonzero: the witness is not the degenerate `L = 0` configuration. -/
theorem gapL_ne_bot : gapL ≠ ⊥ := by
  intro hbot
  have hmem : block (1 : Fin 2) (symTensor (gapE 0) (gapE 1)) ∈ gapL := by
    refine ⟨stdBasis (0 : Fin 1), ?_⟩
    rw [mvecLin_apply, gapAdvice_Mvec (q₀ := 1) (by omega)]
    congr 1
    rw [Fin.sum_univ_one]
    show (1 : ZMod 2) • _ = _
    rw [one_smul]
    rfl
  rw [hbot, Submodule.mem_bot] at hmem
  have := congrFun hmem (1, 0, 1)
  simp only [block_apply, symTensor, Pi.add_apply, tensorOf_apply, gapE, stdBasis_apply,
    Pi.zero_apply] at this
  exact absurd this (by decide)

theorem gapL_le_gapL' : gapL ≤ gapL' :=
  sigmaSub_mono (0 : Fin 2) 1 1 1 2 (by omega) (by omega) (by omega) gapAdvice

/-! ### The separating functional -/

theorem gapSep_gapWitness : gapSep gapWitness = 1 := by
  show gapE 0 0 * gapE 2 2 + gapE 2 0 * gapE 0 2 = 1
  simp [gapE]

theorem gapSep_gapL : gapL ≤ LinearMap.ker gapSep := by
  rintro v ⟨u, rfl⟩
  rw [LinearMap.mem_ker, mvecLin_apply, gapAdvice_Mvec (q₀ := 1) (by omega)]
  rw [Fin.sum_univ_one]
  show u 0 * (gapE 0 0 * gapE 1 2 + gapE 1 0 * gapE 0 2) = 0
  simp [gapE]

theorem gapSep_oplusU : oplusU gapUs ≤ LinearMap.ker gapSep := by
  refine iSup_le fun j => ?_
  rw [Submodule.map_le_iff_le_comap, tensorSquare, Submodule.span_le]
  rintro z ⟨p, hp, q, hq, rfl⟩
  obtain ⟨cp, rfl⟩ := Submodule.mem_span_singleton.1 hp
  obtain ⟨cq, rfl⟩ := Submodule.mem_span_singleton.1 hq
  simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mem_ker]
  show (if (1 : Fin 2) = j then tensorOf (cp • gapE 0) (cq • gapE 0) (0, 2) else 0) = 0
  split
  · show (cp • gapE 0) 0 * (cq • gapE 0) 2 = 0
    simp [gapE]
  · rfl

/-! ## The refutation -/

/-- The inclusion (‡) is false.

The witness has every property the support of `game3Questions` guarantees: the advice is legal
(`IsAdvice`), Bob's tripled sets agree with Alice's off the critical index (where the escaping
advice entry sits), each `U_j` is nonzero and lies in `𝔽₂^{E_j}`, `U_j ≤ U'_j` with Definition
6.8's perturbation `U'_0 ≠ U_0` proper, the per-edge noise `𝒩(E_j)` is nonzero, and `L` is nonzero
with `L ≤ L'`. Yet `𝒩(ℰ,𝒰) ⊓ L' ⊄ L + ⊕𝒰`. -/
theorem sigmaSub_symTensor_gap :
    IsAdvice (critOne (0 : Fin 2)) gapEs' gapAdvice ∧
      (∀ j, j ≠ (0 : Fin 2) → gapEs' j = (gapPacket.tripled j).carrier) ∧
      (∀ j, gapUs j ≠ ⊥) ∧
      (∀ j, gapUs j ≤ coordSubspace (gapPacket.tripled j).carrier) ∧
      (∀ j, gapUs j ≤ gapUs' j) ∧ gapUs' 0 ≠ gapUs 0 ∧
      (∀ j, N (gapPacket.tripled j) ≠ ⊥) ∧
      gapL ≠ ⊥ ∧ gapL ≤ gapL' ∧
      ¬ (gapPacket.packetN ⊓ gapL' ≤ gapL ⊔ oplusU gapUs) := by
  have he0 : gapE 0 ≠ (0 : F2Vec (Fin 3)) := by
    intro h
    have := congrFun h (0 : Fin 3)
    simp [gapE] at this
  have huniv : ∀ z : F2Vec (Fin 3), z ∈ coordSubspace triple3.carrier := by
    intro z
    rw [mem_coordSubspace_iff]
    intro i hi
    rw [carrier_triple3] at hi
    exact absurd (Finset.mem_univ i) hi
  refine ⟨gapAdvice_isAdvice, fun j _ => rfl, ?_, fun j z _ => huniv z, ?_, ?_, ?_,
    gapL_ne_bot, gapL_le_gapL', ?_⟩
  · -- `U_j ≠ ⊥`
    intro j hbot
    have hmem : gapE 0 ∈ gapUs j := Submodule.mem_span_singleton_self _
    rw [hbot, Submodule.mem_bot] at hmem
    exact he0 hmem
  · -- `U_j ≤ U'_j`
    intro j
    by_cases hj : j = 0
    · subst hj
      show gapUs 0 ≤ Function.update gapUs 0 _ 0
      rw [Function.update_self]
      exact le_sup_left
    · show gapUs j ≤ Function.update gapUs 0 _ j
      rw [Function.update_of_ne hj]
  · -- `U'_0 ≠ U_0`
    show Function.update gapUs 0 _ 0 ≠ gapUs 0
    rw [Function.update_self]
    intro hEq
    have hmem : gapE 1 ∈ gapUs 0 := by
      rw [← hEq]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
    have h1 := congrFun hc (1 : Fin 3)
    simp [gapE] at h1
  · -- `𝒩(E_j) ≠ ⊥`
    intro j hbot
    have hsym : symTensor (gapE 0) (gapE 1) ∈ N (gapPacket.tripled j) :=
      Submodule.mem_sup_right (symTensor_mem_N₂ (huniv _) (huniv _))
    rw [hbot, Submodule.mem_bot] at hsym
    have := congrFun hsym (0, 1)
    simp [symTensor, tensorOf, gapE] at this
  · -- the escape
    intro hle
    have hmem : gapWitness ∈ gapL ⊔ oplusU gapUs :=
      hle ⟨gapWitness_mem_packetN, gapWitness_mem_gapL'⟩
    have hker : gapL ⊔ oplusU gapUs ≤ LinearMap.ker gapSep := sup_le gapSep_gapL gapSep_oplusU
    have := hker hmem
    rw [LinearMap.mem_ker, gapSep_gapWitness] at this
    exact absurd this (by decide)

end

end Hardness.FourToOne.Inner
