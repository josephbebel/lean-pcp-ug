import UniqueGames.Walk.Powering
import UniqueGames.Walk.Lazy

/-!
# The explicit mixed one-step walk

This file defines the mixed walk on a tensor product space `V₁ ⊗ ... ⊗ V_d` over `F₂`:

* a concrete "multilinear array" model for `V₁ ⊗ ... ⊗ V_d` as functions on a product index type,
* rank-one tensors built from vectors in each factor,
* the component increment distributions `muP`, `muCj`, `muB`,
* the mixed distribution `muMix` and its lazy version `mu`.

The distributions are finite weight functions `G → NNReal`, as used by the generic Fourier
results in `Boolean.FiniteGroup.Cayley`, `UniqueGames.Walk.EqualityTest` and
`UniqueGames.Walk.Powering`.
-/

namespace UniqueGames
section
open Boolean

open scoped BigOperators

noncomputable section

/-! ## A concrete tensor model -/

/-- Index type for a list of dimensions.

`Idx [n₁, ..., n_k]` is definitionally `Fin n₁ × ... × Fin n_k × PUnit`. -/
def Idx : List ℕ → Type
  | [] => PUnit
  | n :: ns => Fin n × Idx ns

/-- Concrete model for `V₁ ⊗ ... ⊗ V_d` as an `F₂`-vector space:
functions on `Idx dims` with values in `F₂`. -/
abbrev Tensor (dims : List ℕ) : Type := Idx dims → F2

/-- The "outer product" along the head factor:
`a : Vec n` and `w : Tensor dims` give a tensor in `Tensor (n :: dims)`. -/
def tensorHead {n : ℕ} {dims : List ℕ} (a : Vec n) (w : Tensor dims) : Tensor (n :: dims)
  | (i, idx) => a i * w idx

/-- Split an index for a concatenated dimension list. -/
def splitIdx : (dims₁ dims₂ : List ℕ) → Idx (dims₁ ++ dims₂) → Idx dims₁ × Idx dims₂
  | [], _dims₂, idx => (PUnit.unit, idx)
  | _n :: ns, dims₂, (i, idx) =>
      let p := splitIdx ns dims₂ idx
      ((i, p.1), p.2)

/-- Tensor concatenation `Tensor dims₁ × Tensor dims₂ → Tensor (dims₁ ++ dims₂)`. -/
def tensorConcat (dims₁ dims₂ : List ℕ) (x : Tensor dims₁) (y : Tensor dims₂) : Tensor (dims₁ ++ dims₂) :=
  fun idx =>
    let p := splitIdx dims₁ dims₂ idx
    x p.1 * y p.2

/-- Cast tensors along an equality of dimension lists. -/
def castTensor {dims dims' : List ℕ} (h : dims = dims') : Tensor dims → Tensor dims' := by
  cases h
  exact id

/-- A dependent product type of vectors matching a dimension list. -/
@[reducible] def VecList : List ℕ → Type
  | [] => PUnit
  | n :: ns => Vec n × VecList ns

/-- Build a rank-one tensor from a list of vectors. -/
@[reducible] def rankOne : (dims : List ℕ) → VecList dims → Tensor dims
  | [], _ => fun _ => 1
  | n :: ns, v =>
      tensorHead (n := n) (a := v.1) (w := rankOne ns v.2)

/-! ## Instances for the concrete tensor model -/

instance instFintypeIdx : ∀ dims : List ℕ, Fintype (Idx dims)
  | [] => by
      simpa [Idx] using (inferInstance : Fintype PUnit)
  | n :: ns => by
      -- `Idx (n::ns) = Fin n × Idx ns`.
      let _ := instFintypeIdx ns
      simpa [Idx] using (inferInstance : Fintype (Fin n × Idx ns))

instance instDecidableEqIdx : ∀ dims : List ℕ, DecidableEq (Idx dims)
  | [] => by
      classical
      simpa [Idx] using (inferInstance : DecidableEq PUnit)
  | n :: ns => by
      classical
      let _ := instDecidableEqIdx ns
      simpa [Idx] using (inferInstance : DecidableEq (Fin n × Idx ns))

instance instFintypeTensor (dims : List ℕ) : Fintype (Tensor dims) := by
  -- `Tensor dims = Idx dims → F2`.
  dsimp [Tensor]
  infer_instance

instance instDecidableEqTensor (dims : List ℕ) : DecidableEq (Tensor dims) := by
  classical
  dsimp [Tensor]
  infer_instance

instance instAddCommGroupTensor (dims : List ℕ) : AddCommGroup (Tensor dims) := by
  dsimp [Tensor]
  infer_instance

instance instModuleTensor (dims : List ℕ) : Module F2 (Tensor dims) := by
  dsimp [Tensor]
  infer_instance

instance instFintypeVecList : ∀ dims : List ℕ, Fintype (VecList dims)
  | [] => by
      simpa [VecList] using (inferInstance : Fintype PUnit)
  | n :: ns => by
      let _ := instFintypeVecList ns
      simpa [VecList] using (inferInstance : Fintype (Vec n × VecList ns))

instance instDecidableEqVecList : ∀ dims : List ℕ, DecidableEq (VecList dims)
  | [] => by
      classical
      simpa [VecList] using (inferInstance : DecidableEq PUnit)
  | n :: ns => by
      classical
      let _ := instDecidableEqVecList ns
      simpa [VecList] using (inferInstance : DecidableEq (Vec n × VecList ns))

instance instAddCommGroupVecList : ∀ dims : List ℕ, AddCommGroup (VecList dims)
  | [] => by
      -- `PUnit` as an additive commutative group.
      classical
      -- `PUnit` inherits the trivial additive group structure.
      simpa [VecList] using (inferInstance : AddCommGroup PUnit)
  | n :: ns => by
      let _ := instAddCommGroupVecList ns
      simpa [VecList] using (inferInstance : AddCommGroup (Vec n × VecList ns))

/-! ## Basic distribution combinators -/

section Distributions

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Uniform distribution on a finite type (as an `NNReal` weight function). -/
noncomputable def unif (A : Type*) [Fintype A] : A → NNReal :=
  fun _ => (Fintype.card A : NNReal)⁻¹

/-- Product distribution. -/
noncomputable def prodDist (μ : A → NNReal) (ν : B → NNReal) : A × B → NNReal :=
  fun x => μ x.1 * ν x.2

variable [DecidableEq B]

/-- Pushforward of a weight function along a map between finite types. -/
noncomputable def pushforward (μ : A → NNReal) (f : A → B) : B → NNReal :=
  fun b => ∑ a : A, if f a = b then μ a else 0

end Distributions

/-! ## Probability normalization lemmas -/

section ProbLemmas

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

lemma isProbDist_unif (A : Type*) [AddCommGroup A] [Fintype A] [DecidableEq A] :
    IsProbDist (G := A) (unif (A := A)) := by
  classical
  unfold IsProbDist unif
  have hcard : (Fintype.card A : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := A))
  -- `∑ a, (1/card) = card * (1/card) = 1`.
  simp [Finset.sum_const, hcard]

omit [AddCommGroup A] [AddCommGroup B] [DecidableEq A] [DecidableEq B] in
lemma isProbDist_prodDist {μ : A → NNReal} {ν : B → NNReal}
    (hμ : IsProbDist (G := A) μ) (hν : IsProbDist (G := B) ν) :
    IsProbDist (G := A × B) (prodDist (μ := μ) (ν := ν)) := by
  classical
  unfold IsProbDist prodDist at *
  -- Rewrite the sum over the product type as an iterated sum.
  calc
    (∑ x : A × B, (↑(μ x.1) : ℝ) * (↑(ν x.2) : ℝ))
        =
      ∑ a : A, ∑ b : B, (μ a : ℝ) * (ν b : ℝ) := by
        simp only [Fintype.sum_prod_type]
    _ =
      (∑ a : A, (μ a : ℝ)) * (∑ b : B, (ν b : ℝ)) := by
        -- This is `sum_mul_sum` in reverse.
        simpa using
          (Finset.sum_mul_sum (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset B))
            (f := fun a : A => (μ a : ℝ)) (g := fun b : B => (ν b : ℝ))).symm
    _ = 1 := by
        simp only [hμ, hν, mul_one]

omit [AddCommGroup A] [AddCommGroup B] [DecidableEq A] in
lemma isProbDist_pushforward {μ : A → NNReal} (hμ : IsProbDist (G := A) μ) (f : A → B) :
    IsProbDist (G := B) (pushforward (μ := μ) f) := by
  classical
  unfold IsProbDist pushforward at *
  -- Move coercions inside the inner sum.
  have hcoe : ∀ b : B,
      ((∑ a : A, if f a = b then μ a else 0 : NNReal) : ℝ)
        =
      ∑ a : A, ((if f a = b then μ a else 0 : NNReal) : ℝ) := by
    intro b
    simp
  -- Swap the order of summation.
  have hswap :
      (∑ b : B, ∑ a : A, ((if f a = b then μ a else 0 : NNReal) : ℝ))
        =
      ∑ a : A, ∑ b : B, ((if f a = b then μ a else 0 : NNReal) : ℝ) := by
    simpa using
      (Finset.sum_comm (s := (Finset.univ : Finset B)) (t := (Finset.univ : Finset A))
        (f := fun b a => ((if f a = b then μ a else 0 : NNReal) : ℝ)))
  -- Each inner `b`-sum contributes exactly `μ a`.
  have hinner : ∀ a : A, (∑ b : B, ((if f a = b then μ a else 0 : NNReal) : ℝ)) = (μ a : ℝ) := by
    intro a
    -- Only the term `b = f a` contributes.
    have hrew :
        (∑ b : B, ((if f a = b then μ a else 0 : NNReal) : ℝ))
          =
        ∑ b : B, if b = f a then (μ a : ℝ) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro b _hb
      by_cases hbf : b = f a
      · have hfa : f a = b := hbf.symm
        -- Both sides are `μ a`.
        rw [ite_eq_left hfa, ite_eq_left hbf]
      · have hfa : f a ≠ b := by
          intro hfa
          exact hbf hfa.symm
        -- Both sides are `0`.
        rw [ite_eq_right hfa, ite_eq_right hbf]
        simp
    simp only [hrew, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  calc
    (∑ b : B, (pushforward (μ := μ) f b : ℝ))
        =
      ∑ b : B, ∑ a : A, ((if f a = b then μ a else 0 : NNReal) : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        simp [pushforward, hcoe b]
    _ =
      ∑ a : A, ∑ b : B, ((if f a = b then μ a else 0 : NNReal) : ℝ) := hswap
    _ =
      ∑ a : A, (μ a : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        simp [hinner a]
    _ = 1 := hμ

end ProbLemmas

/-! ## Rank-one distributions on tensor spaces -/

section RankOneDistributions

variable (dims : List ℕ)

/-- Uniform distribution on `VecList dims`. -/
noncomputable def unifVecList : (dims : List ℕ) → VecList dims → NNReal
  | [], _ => 1
  | n :: ns, v => unif (A := Vec n) v.1 * unifVecList ns v.2

lemma isProbDist_unifVecList : IsProbDist (G := VecList dims) (unifVecList (dims := dims)) := by
  classical
  induction dims with
  | nil =>
      -- Only one element.
      unfold IsProbDist unifVecList
      simp [VecList]
  | cons n ns ih =>
      -- Product of independent uniforms.
      -- `VecList (n::ns) = Vec n × VecList ns`.
      have h1 : IsProbDist (G := Vec n) (unif (A := Vec n)) := isProbDist_unif (A := Vec n)
      have h2 : IsProbDist (G := VecList ns) (unifVecList (dims := ns)) := ih
      exact isProbDist_prodDist (A := Vec n) (B := VecList ns) h1 h2

/-- The distribution of a rank-one tensor with independent uniform vectors in each factor. -/
noncomputable def distRankOne : Tensor dims → NNReal :=
  pushforward (A := VecList dims) (B := Tensor dims) (μ := unifVecList (dims := dims)) (rankOne dims)

lemma isProbDist_distRankOne : IsProbDist (G := Tensor dims) (distRankOne (dims := dims)) := by
  classical
  -- Pushforward preserves total mass.
  exact isProbDist_pushforward (A := VecList dims) (B := Tensor dims)
    (μ := unifVecList (dims := dims)) (hμ := isProbDist_unifVecList (dims := dims)) (f := rankOne dims)

end RankOneDistributions

/-! ## The mixed one-step walk -/

section MixedWalk

variable (n1 : ℕ) (tailDims : List ℕ)

/-- The head factor `V1 = F₂^{n1}`. -/
abbrev V1 : Type := Vec n1
/-- The tail factor `W = V₂ ⊗ ... ⊗ V_d`, with dimensions `tailDims`. -/
abbrev W : Type := Tensor tailDims
/-- The full tensor space `G = V1 ⊗ W`. -/
abbrev G : Type := Tensor (n1 :: tailDims)

instance instFintypeV1 : Fintype (V1 n1) := by
  dsimp [V1]
  infer_instance

instance instFintypeW : Fintype (W tailDims) := by
  dsimp [W]
  infer_instance

instance instFintypeG : Fintype (G n1 tailDims) := by
  dsimp [G]
  infer_instance

instance instDecidableEqG : DecidableEq (G n1 tailDims) := by
  classical
  dsimp [G]
  infer_instance

instance instAddCommGroupG : AddCommGroup (G n1 tailDims) := by
  dsimp [G]
  infer_instance

instance instModuleG : Module F2 (G n1 tailDims) := by
  dsimp [G]
  infer_instance

/-- Given a tail distribution on `W`, lift it to increments `b = a ⊗ w` with `a` uniform in `V1`. -/
noncomputable def liftHead (ν : W tailDims → NNReal) : G n1 tailDims → NNReal :=
  pushforward (A := V1 n1 × W tailDims) (B := G n1 tailDims)
    (μ := prodDist (μ := unif (A := V1 n1)) (ν := ν))
    (fun aw => tensorHead (n := n1) (a := aw.1) (w := aw.2))

/-- The `P` component: `b = a ⊗ (u₂ ⊗ ... ⊗ u_d)` with all `u_i` uniform. -/
noncomputable def muP : G n1 tailDims → NNReal :=
  liftHead (n1 := n1) (tailDims := tailDims) (distRankOne (dims := tailDims))

/-- Tail distribution for the `C_j` component (on `W`).

Here `j` is the factor index in `{2, ..., d-1}`, and we use the split
`tailDims = prefix ++ suffix` where `prefix` has length `j-1` and `suffix` is the remaining tail.
We sample:

* a rank-one prefix tensor,
* two independent rank-one suffix tensors, and add them,
* and take the concatenated tensor in `W`.
-/
noncomputable def tailDistC (j : ℕ) : W tailDims → NNReal := by
  classical
  let k : ℕ := j - 1
  let prefDims : List ℕ := tailDims.take k
  let sufDims : List ℕ := tailDims.drop k
  -- `t1 + t2` where `t1,t2 ~ distRankOne suffix`.
  let suffixSum : Tensor sufDims → NNReal := conv (G := Tensor sufDims)
    (distRankOne (dims := sufDims)) (distRankOne (dims := sufDims))
  -- Concatenate prefix with suffixSum, and cast back to `tailDims` using `take_append_drop`.
  have hcat : prefDims ++ sufDims = tailDims := by
    simp only [List.take_append_drop, prefDims, sufDims]
  let f : Tensor prefDims × Tensor sufDims → Tensor tailDims :=
    fun ps =>
      castTensor hcat (tensorConcat prefDims sufDims ps.1 ps.2)
  exact
    pushforward (A := Tensor prefDims × Tensor sufDims) (B := Tensor tailDims)
      (μ := prodDist (μ := distRankOne (dims := prefDims)) (ν := suffixSum))
      f

/-- The `C_j` component increment distribution on `G`. -/
noncomputable def muCj (j : ℕ) : G n1 tailDims → NNReal :=
  liftHead (n1 := n1) (tailDims := tailDims) (tailDistC (tailDims := tailDims) j)

/-- Tail distribution for the `B` component (on `W`).

A rank-one tensor on the first `length - 2` tail factors, concatenated with an independent
rank-one tensor `u ⊗ v` on the last two factors.
-/
noncomputable def tailDistB : W tailDims → NNReal := by
  classical
  let k : ℕ := tailDims.length - 2
  let prefDims : List ℕ := tailDims.take k
  let sufDims : List ℕ := tailDims.drop k
  have hcat : prefDims ++ sufDims = tailDims := by
    simp only [List.take_append_drop, prefDims, sufDims]
  let f : Tensor prefDims × Tensor sufDims → Tensor tailDims :=
    fun ps =>
      castTensor hcat (tensorConcat prefDims sufDims ps.1 ps.2)
  exact
    pushforward (A := Tensor prefDims × Tensor sufDims) (B := Tensor tailDims)
      (μ := prodDist (μ := distRankOne (dims := prefDims)) (ν := distRankOne (dims := sufDims)))
      f

/-- The `B` component increment distribution on `G`. -/
noncomputable def muB : G n1 tailDims → NNReal :=
  liftHead (n1 := n1) (tailDims := tailDims) (tailDistB (tailDims := tailDims))

/-- The mixed walk distribution `muMix`:
`(1/d) * (muP + sum_{j=2}^{d-1} muCj j + muB)`, where `d = length(tailDims)+1`. -/
noncomputable def muMix : G n1 tailDims → NNReal := by
  classical
  let d : ℕ := tailDims.length + 1
  let invD : NNReal := (1 : NNReal) / d
  -- Sum `j = 2..d-1` by writing `j = k+2` with `k = 0..d-3`.
  let sumC : G n1 tailDims → NNReal :=
    fun b =>
      (Finset.range (d - 2)).sum (fun k => muCj (n1 := n1) (tailDims := tailDims) (k + 2) b)
  exact fun b => invD * (muP (n1 := n1) (tailDims := tailDims) b + sumC b + muB (n1 := n1) (tailDims := tailDims) b)

/-- The lazy mixed walk `mu = 1/2 δ₀ + 1/2 muMix`. -/
noncomputable def mu : G n1 tailDims → NNReal :=
  lazy (G := G n1 tailDims) (muMix (n1 := n1) (tailDims := tailDims))

end MixedWalk

end
