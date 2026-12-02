import UniqueGames.ConstantRegime.Decoding.List

/-!
# ConstantRegime: concrete list-decoding (scratch)

This file preserves an earlier concrete constant-regime list-decoding specialization to the tensor
model (`G = V1 ⊗ W`) and the lazy mixed walk `mu`.  The refactored theorem is active Lean code;
the older longer proof attempt remains commented out at the end for reference.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

/-!
## Step 0: show the concrete pairing is nondegenerate (in the `flip` sense)
-/

section PairingNondegenerate

variable (n1 : ℕ) (tailDims : List ℕ)

local notation "G1" => Tensor (n1 :: tailDims)

-- These instances exist globally, but making them local avoids typeclass issues around `.flip`.
local instance listDecodingScratchPairingAddCommGroupG1 : AddCommGroup G1 :=
  UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims))
local instance listDecodingScratchPairingModuleG1 : Module F2 G1 :=
  UniqueGames.instModuleTensor (dims := (n1 :: tailDims))

theorem dotPairing_flip_nondegenerate_tensorScratch :
    (dotPairing (ι := Idx (n1 :: tailDims))).flip.Nondegenerate := by
  classical
  -- `LinearMap.Nondegenerate` is `SeparatingLeft ∧ SeparatingRight`.
  refine ⟨?_, ?_⟩
  · -- SeparatingLeft for the flip: if `∀ x, dotPairing x z = 0` then `z = 0`.
    intro z hz
    have hz' : ∀ x : G1, dotPairing (ι := Idx (n1 :: tailDims)) x z = 0 := by
      intro x
      simpa [LinearMap.BilinForm.flip_apply] using hz x
    have hdot : ∀ a : Idx (n1 :: tailDims) → F2, dot (ι := Idx (n1 :: tailDims)) a z = 0 := by
      intro a
      have : dotPairing (ι := Idx (n1 :: tailDims)) a z = 0 := hz' a
      simp [dotPairing_apply, dot] at this
      exact this
    exact dot_eq_zero_of_forall_left (ι := Idx (n1 :: tailDims)) (v := z) hdot
  · -- SeparatingRight for the flip: if `∀ x, dotPairing z x = 0` then `z = 0`.
    intro z hz
    have hz' : ∀ x : G1, dotPairing (ι := Idx (n1 :: tailDims)) x z = 0 := by
      intro x
      have : dotPairing (ι := Idx (n1 :: tailDims)) z x = 0 := hz x
      -- Use commutativity of the dot product.
      -- (`dotPairing` is definitional `dot`, so we can commute inside the sum.)
      -- We keep this local to avoid adding global simp lemmas.
      classical
      have : dot (ι := Idx (n1 :: tailDims)) z x = 0 := by
        simpa [dotPairing_apply, dot] using this
      have : dot (ι := Idx (n1 :: tailDims)) x z = 0 := by
        -- commute termwise inside the sum
        unfold dot at *
        -- `mul_comm` is not a simp lemma, so do the rewrite via `Finset.sum_congr`.
        simpa using
          (by
            -- rewrite `∑ i, x i * z i` into `∑ i, z i * x i`
            have hxz :
                (∑ i : Idx (n1 :: tailDims), x i * z i) =
                  ∑ i : Idx (n1 :: tailDims), z i * x i := by
              refine Finset.sum_congr rfl ?_
              intro i _hi
              simp [mul_comm]
            -- apply the equality to transport the `0` value
            simpa [hxz] using this)
      simpa [dotPairing_apply, dot] using this
    have hdot : ∀ a : Idx (n1 :: tailDims) → F2, dot (ι := Idx (n1 :: tailDims)) a z = 0 := by
      intro a
      have : dotPairing (ι := Idx (n1 :: tailDims)) a z = 0 := hz' a
      simp [dotPairing_apply, dot] at this
      exact this
    exact dot_eq_zero_of_forall_left (ι := Idx (n1 :: tailDims)) (v := z) hdot

end PairingNondegenerate

/-!
## Step 1–3: instantiate the abstract list-decoding wiring theorem

This proves the core “powered acceptance ⇒ decoder on a quotient” statement for the concrete tensor
model, assuming the Near1-Pinning hypothesis (`Near1PinningParams`).
-/

section Concrete

variable {d n1 : ℕ} {tailDims : List ℕ}

local notation "G1" => Tensor (n1 :: tailDims)
local notation "W1" => Tensor tailDims
local notation "V1" => V1 n1

noncomputable def muMixWalk : G1 → NNReal := muMix (n1 := n1) (tailDims := tailDims)
noncomputable def muWalk : G1 → NNReal := mu (n1 := n1) (tailDims := tailDims)

-- Localize the standard instances for the concrete model.
-- We use the explicit `Tensor` model instances (rather than `instModuleG`) to avoid definitional
-- mismatches when reusing `tensorPairing` / `dotPairing`.
local instance listDecodingScratchConcreteAddCommGroupG1 : AddCommGroup G1 :=
  UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims))
local instance listDecodingScratchConcreteFintypeG1 : Fintype G1 :=
  UniqueGames.instFintypeTensor (dims := (n1 :: tailDims))
local instance listDecodingScratchConcreteDecidableEqG1 : DecidableEq G1 :=
  UniqueGames.instDecidableEqTensor (dims := (n1 :: tailDims))
local instance listDecodingScratchConcreteModuleG1 : Module F2 G1 :=
  UniqueGames.instModuleTensor (dims := (n1 :: tailDims))

local instance listDecodingScratchConcreteFintypeV1 : Fintype V1 := instFintypeV1 (n1 := n1)
local instance listDecodingScratchConcreteDecidableEqV1 : DecidableEq V1 := by classical infer_instance
local instance listDecodingScratchConcreteNonemptyV1 : Nonempty V1 := ⟨0⟩

local instance listDecodingScratchConcreteFintypeW1 : Fintype W1 :=
  instFintypeW (tailDims := tailDims)

structure IsProbDistW (μ : G1 → NNReal) : Prop where
  out : IsProbDist (G := G1) μ

structure Near1PinningParamsW (d : ℕ) (τ : ℝ) (K : ℕ) : Prop where
  out : Near1PinningParams d τ K

structure PoweredAccW (δ : ℝ) (L : ℕ) (F : G1 → V1) : Prop where
  out : δ ≤ equalityAcceptance (convPow (G := G1) muWalk L) F

noncomputable def RSubmodule (y : W1) : Submodule F2 G1 :=
  R (n1 := n1) (tailDims := tailDims) y

noncomputable def RAdd (y : W1) : AddSubgroup G1 :=
  (RSubmodule (n1 := n1) (tailDims := tailDims) y).toAddSubgroup

lemma RSubmodule_rfl (y : W1) :
    RSubmodule (n1 := n1) (tailDims := tailDims) y = R (n1 := n1) (tailDims := tailDims) y := rfl

lemma RAdd_rfl (y : W1) :
    RAdd (n1 := n1) (tailDims := tailDims) y =
      (RSubmodule (n1 := n1) (tailDims := tailDims) y).toAddSubgroup := rfl

-- Prevent `whnf` from unfolding these abbreviations in large statements.
attribute [irreducible] RSubmodule RAdd

/-!
### Explicit instance bundle for performance

We will call polymorphic lemmas using `@...` and provide the concrete instances explicitly. This
avoids brittle/slow typeclass inference for the concrete tensor model.
-/

abbrev instAdd' : AddCommGroup G1 := UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims))
abbrev instFin' : Fintype G1 := UniqueGames.instFintypeTensor (dims := (n1 :: tailDims))
abbrev instDec' : DecidableEq G1 := UniqueGames.instDecidableEqTensor (dims := (n1 :: tailDims))
abbrev instMod' : Module F2 G1 := UniqueGames.instModuleTensor (dims := (n1 :: tailDims))
abbrev instAddMon' : AddCommMonoid G1 := (UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims))).toAddCommMonoid

noncomputable abbrev BpairScratch :
    @Pairing G1 (instAdd' (n1 := n1) (tailDims := tailDims))
      (instMod' (n1 := n1) (tailDims := tailDims)) :=
  tensorPairing n1 tailDims

/-!
## Step 1: package the concrete facts needed to invoke the abstract wiring theorem

These are broken out into small lemmas to keep elaboration fast.
-/

theorem tensorPairing_flip_nondegenerate :
    @LinearMap.BilinForm.Nondegenerate F2 G1 (by infer_instance)
      (instAddMon' (n1 := n1) (tailDims := tailDims))
      (instMod' (n1 := n1) (tailDims := tailDims))
      (@LinearMap.BilinForm.flip F2 G1 (by infer_instance)
        (instAddMon' (n1 := n1) (tailDims := tailDims))
        (instMod' (n1 := n1) (tailDims := tailDims))
        (BpairScratch (n1 := n1) (tailDims := tailDims))) := by
  classical
  -- `tensorPairing` is definitional `dotPairing` on the index set.
  -- Reduce to the lemma proved above in `PairingNondegenerate`.
  change
    (LinearMap.BilinForm.flip
      (dotPairing (ι := Idx (n1 :: tailDims)) :
        LinearMap.BilinForm F2 (Idx (n1 :: tailDims) → F2))).Nondegenerate
  exact dotPairing_flip_nondegenerate (ι := Idx (n1 :: tailDims))

lemma cayleyEigenvalue_muWalk_mem_Icc (hμmix : IsProbDistW (n1 := n1) (tailDims := tailDims) muMixWalk) :
    ∀ r : G1,
      0 ≤ @cayleyEigenvalue G1 (instAdd' (n1 := n1) (tailDims := tailDims))
            (instFin' (n1 := n1) (tailDims := tailDims))
            (instMod' (n1 := n1) (tailDims := tailDims))
            (BpairScratch (n1 := n1) (tailDims := tailDims)) muWalk r ∧
        @cayleyEigenvalue G1 (instAdd' (n1 := n1) (tailDims := tailDims))
            (instFin' (n1 := n1) (tailDims := tailDims))
            (instMod' (n1 := n1) (tailDims := tailDims))
            (BpairScratch (n1 := n1) (tailDims := tailDims)) muWalk r ≤ 1 := by
  intro r
  -- `muWalk` is the lazy version of `muMixWalk`.
  change
    0 ≤ @cayleyEigenvalue G1 (instAdd' (n1 := n1) (tailDims := tailDims))
          (instFin' (n1 := n1) (tailDims := tailDims))
          (instMod' (n1 := n1) (tailDims := tailDims))
          (BpairScratch (n1 := n1) (tailDims := tailDims))
          (lazy (G := G1) muMixWalk) r ∧
      @cayleyEigenvalue G1 (instAdd' (n1 := n1) (tailDims := tailDims))
          (instFin' (n1 := n1) (tailDims := tailDims))
          (instMod' (n1 := n1) (tailDims := tailDims))
          (BpairScratch (n1 := n1) (tailDims := tailDims))
          (lazy (G := G1) muMixWalk) r ≤ 1
  exact
    @cayleyEigenvalue_lazy_mem_Icc G1 (instAdd' (n1 := n1) (tailDims := tailDims))
      (instFin' (n1 := n1) (tailDims := tailDims))
      (instDec' (n1 := n1) (tailDims := tailDims))
      (instMod' (n1 := n1) (tailDims := tailDims))
      (BpairScratch (n1 := n1) (tailDims := tailDims)) (μ := muMixWalk) hμmix.out r

lemma good_to_mixedEigenvalue_ge {τ : ℝ} {r : G1} :
    @Good G1 (instAdd' (n1 := n1) (tailDims := tailDims))
      (instFin' (n1 := n1) (tailDims := tailDims))
      (instMod' (n1 := n1) (tailDims := tailDims))
      (BpairScratch (n1 := n1) (tailDims := tailDims)) muWalk τ r →
      mixedEigenvalue (n1 := n1) (tailDims := tailDims) r ≥ 1 - τ := by
  intro hr
  -- `mixedEigenvalue` is a definitional abbreviation for this concrete Cayley eigenvalue.
  simpa [Good, mixedEigenvalue, muWalk, muMixWalk, BpairScratch, instAdd', instFin', instMod', tensorPairing] using hr

lemma exists_cover_of_near1PinningParams
    {τ : ℝ} {K : ℕ} (hd : tailDims.length + 1 = d)
    (hPin : Near1PinningParamsW d τ K) :
    ∃ ys : Fin K → W1,
      ∀ r : G1,
        @Good G1 (instAdd' (n1 := n1) (tailDims := tailDims))
          (instFin' (n1 := n1) (tailDims := tailDims))
          (instMod' (n1 := n1) (tailDims := tailDims))
          (BpairScratch (n1 := n1) (tailDims := tailDims)) muWalk τ r →
          ∃ t : Fin K, r ∈ (Lambda (n1 := n1) (tailDims := tailDims) (ys t) : Set G1) := by
  classical
  have hPin' : Near1PinningParams d τ K := hPin.out
  rcases (hPin'.2.2 (n1 := n1) (tailDims := tailDims) hd) with ⟨ys, hys⟩
  refine ⟨ys, ?_⟩
  intro r hr
  have hr' : mixedEigenvalue (n1 := n1) (tailDims := tailDims) r ≥ 1 - τ :=
    good_to_mixedEigenvalue_ge (n1 := n1) (tailDims := tailDims) (τ := τ) (r := r) hr
  have hm : r ∈ ⋃ t : Fin K, (Lambda (n1 := n1) (tailDims := tailDims) (ys t) : Set G1) :=
    hys r hr'
  rcases (Set.mem_iUnion.1 hm) with ⟨t, ht⟩
  exact ⟨t, ht⟩

lemma Lambda_subset_ann_RAdd (y : W1) :
    ∀ r : G1,
      r ∈ (Lambda (n1 := n1) (tailDims := tailDims) y : Set G1) →
        @ann G1 (instAdd' (n1 := n1) (tailDims := tailDims))
          (instMod' (n1 := n1) (tailDims := tailDims))
          (BpairScratch (n1 := n1) (tailDims := tailDims))
          (RAdd (n1 := n1) (tailDims := tailDims) y) r := by
  classical
  intro r hr z
  -- `z ∈ RAdd y` means `z` is orthogonal to `Λ_y`.
  have hz :
      ∀ n : G1,
        n ∈ Lambda (n1 := n1) (tailDims := tailDims) y →
          (∑ i : Idx (n1 :: tailDims), n i * (z : G1) i) = 0 := by
    -- Unfold the orthogonal complement `R y`.
    -- Use `simp` rather than rewriting subgroup membership by hand.
    have horth :
        ∀ n : G1, n ∈ Lambda (n1 := n1) (tailDims := tailDims) y →
          tensorPairing n1 tailDims n (z : G1) = 0 := by
      -- membership in `toAddSubgroup` is definitional membership in the `Submodule`.
      have hmem : (z : G1) ∈ (R (n1 := n1) (tailDims := tailDims) y).toAddSubgroup := by
        simpa [RAdd_rfl (n1 := n1) (tailDims := tailDims) y,
          RSubmodule_rfl (n1 := n1) (tailDims := tailDims) y] using z.2
      change
        ∀ n : G1, n ∈ Lambda (n1 := n1) (tailDims := tailDims) y →
          tensorPairing n1 tailDims n (z : G1) = 0 at hmem
      exact hmem
    intro n hn
    rw [← tensorPairing_apply (n1 := n1) (tailDims := tailDims) (x := n) (y := (z : G1))]
    exact horth n hn
  exact hz r hr

/-!
## Concrete list-decoding theorem (refactored)

This is the concrete specialization of the abstract wiring theorem, but written in small pieces so
it elaborates quickly.
-/

theorem constRegime_listDecoding_concrete
    {τ δ : ℝ} {K L : ℕ}
    (hd : tailDims.length + 1 = d)
    (hPin : Near1PinningParamsW d τ K)
    (hK : 0 < K)
    (hL : 0 < L)
    (hb : (1 - τ) ^ L ≤ δ / 2)
    (hμmix : IsProbDistW (n1 := n1) (tailDims := tailDims) muMixWalk)
    (F : G1 → V1)
    (hAcc : PoweredAccW (n1 := n1) (tailDims := tailDims) δ L F) :
    ∃ y : W1,
      ∃ g : (G1 ⧸ RAdd (n1 := n1) (tailDims := tailDims) y) → V1,
        cosetAgreeProb
            (R := RAdd (n1 := n1) (tailDims := tailDims) y)
            (F := F) g
          ≥ δ / (2 * (K : ℝ)) := by
  classical

  -- Restate the concrete tensor instances locally to keep instance search stable in this proof.
  let : AddCommGroup G1 := UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims))
  let : Fintype G1 := UniqueGames.instFintypeTensor (dims := (n1 :: tailDims))
  let : DecidableEq G1 := UniqueGames.instDecidableEqTensor (dims := (n1 :: tailDims))
  let : Module F2 G1 := UniqueGames.instModuleTensor (dims := (n1 :: tailDims))

  have hPin' : Near1PinningParams d τ K := hPin.out
  have hτ0 : 0 < τ := hPin'.1
  have hτ1 : τ < 1 := hPin'.2.1

  -- Use the dot-product pairing directly (to avoid the `tensorPairing` definitional-instance issues).
  let Bdot := dotPairing (ι := Idx (n1 :: tailDims))

  have hB : (Bdot.flip).Nondegenerate := by
    -- `Bdot` is definitionally `dotPairing`, so reuse `dotPairing_flip_nondegenerate`.
    exact dotPairing_flip_nondegenerate (ι := Idx (n1 :: tailDims))

  have hEig : ∀ r : G1,
      0 ≤ cayleyEigenvalue (B := Bdot) (μ := muWalk) r ∧
        cayleyEigenvalue (B := Bdot) (μ := muWalk) r ≤ 1 := by
    intro r
    -- `muWalk` is the lazy version of `muMixWalk`.
    change
      0 ≤ cayleyEigenvalue (B := Bdot) (μ := lazy (G := G1) muMixWalk) r ∧
        cayleyEigenvalue (B := Bdot) (μ := lazy (G := G1) muMixWalk) r ≤ 1
    exact cayleyEigenvalue_lazy_mem_Icc (G := G1) (B := Bdot) (μ := muMixWalk) hμmix.out r

  -- Near1-Pinning provides a `K`-cover of the near-`1` spectrum, stated using `mixedEigenvalue`.
  rcases (hPin'.2.2 (n1 := n1) (tailDims := tailDims) hd) with ⟨ys, hys⟩

  let Λ : Fin K → G1 → Prop :=
    fun t r => r ∈ (Lambda (n1 := n1) (tailDims := tailDims) (ys t) : Set G1)
  have : ∀ t : Fin K, DecidablePred (Λ t) := fun _t => Classical.decPred _

  let Rsub : Fin K → AddSubgroup G1 :=
    fun t => RAdd (n1 := n1) (tailDims := tailDims) (ys t)

  have hGood_to_mixed : ∀ r : G1,
      Good (B := Bdot) (μ := muWalk) τ r → mixedEigenvalue (n1 := n1) (tailDims := tailDims) r ≥ 1 - τ := by
    intro r hr
    -- Unfold `mixedEigenvalue` and `tensorPairing` to reduce to the dot pairing.
    change (1 - τ) ≤ cayleyEigenvalue (B := Bdot) (μ := muWalk) r
    exact hr

  have hcover : ∀ r : G1, Good (B := Bdot) (μ := muWalk) τ r → ∃ t : Fin K, Λ t r := by
    intro r hr
    have hm : mixedEigenvalue (n1 := n1) (tailDims := tailDims) r ≥ 1 - τ := hGood_to_mixed r hr
    have hmem : r ∈ ⋃ t : Fin K, (Lambda (n1 := n1) (tailDims := tailDims) (ys t) : Set G1) :=
      hys r hm
    rcases (Set.mem_iUnion.1 hmem) with ⟨t, ht⟩
    exact ⟨t, ht⟩

  have hΛann : ∀ t : Fin K, ∀ r : G1, Λ t r → ann (B := Bdot) (R := Rsub t) r := by
    intro t r hr z
    -- `z ∈ Rsub t` means `z` is orthogonal (for `tensorPairing`) to `Λ_{ys t}`.
    have hz : ∀ n : G1,
        n ∈ Lambda (n1 := n1) (tailDims := tailDims) (ys t) →
          (∑ i : Idx (n1 :: tailDims), n i * (z : G1) i) = 0 := by
      have horth :
          ∀ n : G1, n ∈ Lambda (n1 := n1) (tailDims := tailDims) (ys t) →
            tensorPairing n1 tailDims n (z : G1) = 0 := by
        have hmem : (z : G1) ∈ Rsub t := z.2
        change (z : G1) ∈ RAdd (n1 := n1) (tailDims := tailDims) (ys t) at hmem
        have hmemR := by
          simpa [RAdd_rfl (n1 := n1) (tailDims := tailDims) (ys t),
            RSubmodule_rfl (n1 := n1) (tailDims := tailDims) (ys t)] using hmem
        change
          ∀ n : G1, n ∈ Lambda (n1 := n1) (tailDims := tailDims) (ys t) →
            tensorPairing n1 tailDims n (z : G1) = 0 at hmemR
        exact hmemR
      intro n hn
      rw [← tensorPairing_apply (n1 := n1) (tailDims := tailDims) (x := n) (y := (z : G1))]
      exact horth n hn
    have hr' : r ∈ Lambda (n1 := n1) (tailDims := tailDims) (ys t) := by
      simpa [Λ] using hr
    exact hz r hr'

  rcases
      (exists_coset_decoder_of_powered_acceptance (G := G1) (S := V1)
          (B := Bdot) (μ := muWalk) (hB := hB)
          (hK := hK) (hL := hL) (hτ0 := hτ0) (hτ1 := hτ1) (hb := hb) (hEig := hEig)
          (F := F) (hAcc := hAcc.out) (Λ := Λ) (Rsub := Rsub)
          (hcover := hcover) (hΛann := hΛann)) with
    ⟨t, g, hg⟩
  refine ⟨ys t, g, ?_⟩
  exact hg

/-!
## Inactive concrete decoder implementation

The active modular proof of `constRegime_listDecoding_concrete` appears above.
The archived `constRegime_listDecoding_concrete_old` retains an earlier
implementation and its recorded heartbeat-timeout issue. The suspected costly steps
were large `dsimp`/`simpa` chains on `tensorPairing` and `muMix`.
-/

/- Inactive implementation archived at
   docs/comment-cleanup/proposed-archives/ListDecodingConcreteScratch-old.txt. -/

end Concrete

end

end UniqueGames.ConstantRegime
