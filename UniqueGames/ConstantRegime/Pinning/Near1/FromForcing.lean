import UniqueGames.Walk.Mixed
import UniqueGames.Walk.DictatorSubspaces
import UniqueGames.Walk.Lazy
import UniqueGames.Walk.MixedProb
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# ConstantRegime: lazy-walk and mixture eigenvalue identities

This file proves:

* the lazy mixed walk eigenvalue is `1/2 * (1 + eigenvalue(muMix))`;
* hence a near-`1` eigenvalue for the lazy walk forces a near-`1` eigenvalue for `muMix`;
* linearity of eigenvalues and the decomposition of `muMix` into its component eigenvalues.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

section LazyReductions

variable {n1 : ℕ} {tailDims : List ℕ}

local notation "G1" => Tensor (n1 :: tailDims)

noncomputable abbrev Bpair :
    @Pairing G1
      (UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims)))
      (UniqueGames.instModuleTensor (dims := (n1 :: tailDims))) :=
  tensorPairing n1 tailDims

noncomputable abbrev eigen (μ : G1 → NNReal) (r : G1) : ℝ :=
  @cayleyEigenvalue G1
    (UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims)))
    (UniqueGames.instFintypeTensor (dims := (n1 :: tailDims)))
    (UniqueGames.instModuleTensor (dims := (n1 :: tailDims)))
    (Bpair (n1 := n1) (tailDims := tailDims)) μ r

noncomputable abbrev muEigenvalue (r : G1) : ℝ :=
  eigen (n1 := n1) (tailDims := tailDims) (μ := mu (n1 := n1) (tailDims := tailDims)) r

noncomputable abbrev muMixEigenvalue (r : G1) : ℝ :=
  eigen (n1 := n1) (tailDims := tailDims) (μ := muMix (n1 := n1) (tailDims := tailDims)) r

theorem muEigenvalue_eq_half_one_add_muMixEigenvalue (r : G1) :
    muEigenvalue (n1 := n1) (tailDims := tailDims) r
      =
    ((1 : ℝ) / 2) * (1 + muMixEigenvalue (n1 := n1) (tailDims := tailDims) r) := by
  classical
  -- `mu` is definitionally the lazy version of `muMix`.
  exact
    (@cayleyEigenvalue_lazy G1
      (UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims)))
      (UniqueGames.instFintypeTensor (dims := (n1 :: tailDims)))
      (UniqueGames.instDecidableEqTensor (dims := (n1 :: tailDims)))
      (UniqueGames.instModuleTensor (dims := (n1 :: tailDims)))
      (Bpair (n1 := n1) (tailDims := tailDims))
      (muMix (n1 := n1) (tailDims := tailDims)) r)

theorem muMixEigenvalue_ge_of_muEigenvalue_ge {τ : ℝ} (r : G1)
    (h : muEigenvalue (n1 := n1) (tailDims := tailDims) r ≥ 1 - τ) :
    muMixEigenvalue (n1 := n1) (tailDims := tailDims) r ≥ 1 - 2 * τ := by
  -- Solve the linear inequality using the lazy identity.
  have hEq := muEigenvalue_eq_half_one_add_muMixEigenvalue (n1 := n1) (tailDims := tailDims) r
  -- `((1/2)*(1 + λ)) ≥ 1 - τ` implies `λ ≥ 1 - 2τ`.
  linarith [h, hEq]

end LazyReductions

section Linearity

variable {G : Type*} [AddCommGroup G] [Fintype G] [Module F2 G]
variable (B : Pairing G) (r : G)

lemma cayleyEigenvalue_add (μ ν : G → NNReal) :
    cayleyEigenvalue (B := B) (μ := fun x : G => μ x + ν x) r
      =
    cayleyEigenvalue (B := B) (μ := μ) r + cayleyEigenvalue (B := B) (μ := ν) r := by
  classical
  unfold cayleyEigenvalue wavg
  -- Everything is pointwise in `x`.
  simp [Finset.sum_add_distrib, add_mul]

lemma cayleyEigenvalue_smul (c : NNReal) (μ : G → NNReal) :
    cayleyEigenvalue (B := B) (μ := fun x : G => c * μ x) r
      =
    (c : ℝ) * cayleyEigenvalue (B := B) (μ := μ) r := by
  classical
  unfold cayleyEigenvalue wavg
  -- Rewrite the integrand and factor out `c`.
  have hrew :
      (∑ x : G, ((c * μ x : NNReal) : ℝ) * chi B r x)
        =
      (c : ℝ) * ∑ x : G, (μ x : ℝ) * chi B r x := by
    -- Pointwise rewrite.
    have hpoint :
        (fun x : G => ((c * μ x : NNReal) : ℝ) * chi B r x)
          =
        fun x : G => (c : ℝ) * ((μ x : ℝ) * chi B r x) := by
      funext x
      simp [mul_left_comm, mul_comm]
    -- Apply `Finset.mul_sum`.
    simp [Finset.mul_sum, mul_left_comm, mul_comm]
  exact hrew

lemma cayleyEigenvalue_finset_sum {ι : Type*} (s : Finset ι) (μ : ι → G → NNReal) :
    cayleyEigenvalue (B := B) (μ := fun x : G => s.sum (fun i => μ i x)) r
      =
    s.sum (fun i => cayleyEigenvalue (B := B) (μ := μ i) r) := by
  classical
  unfold cayleyEigenvalue wavg
  -- Swap the `x` and `i` sums.
  have hcoe : ∀ x : G, ((s.sum (fun i => μ i x) : NNReal) : ℝ) = s.sum (fun i => (μ i x : ℝ)) := by
    intro x
    simp
  calc
    (∑ x : G, ((s.sum (fun i => μ i x) : NNReal) : ℝ) * chi B r x)
        =
      ∑ x : G, (s.sum (fun i => (μ i x : ℝ))) * chi B r x := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        simp [hcoe x]
    _ =
      ∑ x : G, s.sum (fun i => (μ i x : ℝ) * chi B r x) := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        simp [Finset.sum_mul]
    _ =
      s.sum (fun i => ∑ x : G, (μ i x : ℝ) * chi B r x) := by
        -- swap sums
        -- both sides are `Finset.sum` over `Finset.univ` and `s`
        simpa [Finset.sum_sigma'] using
          (Finset.sum_comm (s := (Finset.univ : Finset G)) (t := s)
            (f := fun x i => (μ i x : ℝ) * chi B r x))

end Linearity

section MuMixDecomposition

variable {n1 : ℕ} {tailDims : List ℕ}

local notation "G1" => Tensor (n1 :: tailDims)
local notation "d" => (tailDims.length + 1)

-- Named instances to avoid cross-module constant-name clashes.
local instance instAddCommGroupG1_Near1 : AddCommGroup G1 :=
  UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims))
local instance instFintypeG1_Near1 : Fintype G1 :=
  UniqueGames.instFintypeTensor (dims := (n1 :: tailDims))
local instance instDecidableEqG1_Near1 : DecidableEq G1 :=
  UniqueGames.instDecidableEqTensor (dims := (n1 :: tailDims))
local instance instModuleG1_Near1 : Module F2 G1 :=
  UniqueGames.instModuleTensor (dims := (n1 :: tailDims))

noncomputable abbrev BpairMix :
    @Pairing G1
      (UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims)))
      (UniqueGames.instModuleTensor (dims := (n1 :: tailDims))) :=
  tensorPairing n1 tailDims

noncomputable abbrev eigenMix (μ : G1 → NNReal) (r : G1) : ℝ :=
  @cayleyEigenvalue G1
    (UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims)))
    (UniqueGames.instFintypeTensor (dims := (n1 :: tailDims)))
    (UniqueGames.instModuleTensor (dims := (n1 :: tailDims)))
    (BpairMix (n1 := n1) (tailDims := tailDims)) μ r

noncomputable abbrev muPEigenvalueMix (r : G1) : ℝ :=
  eigenMix (n1 := n1) (tailDims := tailDims) (μ := muP (n1 := n1) (tailDims := tailDims)) r

noncomputable abbrev muBEigenvalueMix (r : G1) : ℝ :=
  eigenMix (n1 := n1) (tailDims := tailDims) (μ := muB (n1 := n1) (tailDims := tailDims)) r

noncomputable abbrev muCjEigenvalueMix (j : ℕ) (r : G1) : ℝ :=
  eigenMix (n1 := n1) (tailDims := tailDims) (μ := muCj (n1 := n1) (tailDims := tailDims) j) r

noncomputable abbrev muMixEigenvalueMix (r : G1) : ℝ :=
  eigenMix (n1 := n1) (tailDims := tailDims) (μ := muMix (n1 := n1) (tailDims := tailDims)) r

/-!
Linearity for the tensor mixture is obtained from the `cayleyEigenvalue`
lemmas in the `Linearity` section. Explicit tensor instances in the `@...`
applications keep the character pairing consistent without expanding it to
raw finite sums.
-/

theorem muMixEigenvalueMix_eq_invD_mul_componentSum (r : G1) :
    muMixEigenvalueMix (n1 := n1) (tailDims := tailDims) r
      =
    (((1 : NNReal) / d : NNReal) : ℝ) *
      (muPEigenvalueMix (n1 := n1) (tailDims := tailDims) r
        +
        (Finset.range (d - 2)).sum (fun k =>
          muCjEigenvalueMix (n1 := n1) (tailDims := tailDims) (k + 2) r)
        +
        muBEigenvalueMix (n1 := n1) (tailDims := tailDims) r) := by
  classical
  /-
  Linearity of the Cayley eigenvalue separates the scaled mixture into its
  pure, prefix, and bilinear components. The calculation uses
  `cayleyEigenvalue_smul`, `cayleyEigenvalue_add`, and
  `cayleyEigenvalue_finset_sum` from the preceding section.
  -/
  unfold muMixEigenvalueMix
  -- Introduce the `C`-sum as a named function, matching the definition of `muMix`.
  let sumC : G1 → NNReal :=
    fun b =>
      (Finset.range (d - 2)).sum (fun k => muCj (n1 := n1) (tailDims := tailDims) (k + 2) b)
  have hmuMix :
      muMix (n1 := n1) (tailDims := tailDims)
        =
      fun b : G1 =>
        ((1 : NNReal) / d) *
          (muP (n1 := n1) (tailDims := tailDims) b + sumC b + muB (n1 := n1) (tailDims := tailDims) b) := by
    funext b
    simp [muMix, sumC, add_assoc]
  -- Rewrite `muMix` in the eigenvalue.
  rw [hmuMix]
  -- Pull out the scalar `1/d`.
  have hsmul :
      eigenMix (n1 := n1) (tailDims := tailDims)
          (μ := fun b : G1 =>
            ((1 : NNReal) / d) *
              (muP (n1 := n1) (tailDims := tailDims) b + sumC b + muB (n1 := n1) (tailDims := tailDims) b))
          r
        =
      (((1 : NNReal) / d : NNReal) : ℝ) *
        eigenMix (n1 := n1) (tailDims := tailDims)
          (μ := fun b : G1 =>
            muP (n1 := n1) (tailDims := tailDims) b + sumC b + muB (n1 := n1) (tailDims := tailDims) b)
          r := by
    -- Use the generic linearity lemma, but instantiate all tensor instances explicitly.
    -- This avoids instance synthesis brittleness in this tensor setting.
    simpa [eigenMix] using
      (@cayleyEigenvalue_smul G1
        (UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims)))
        (UniqueGames.instFintypeTensor (dims := (n1 :: tailDims)))
        (UniqueGames.instModuleTensor (dims := (n1 :: tailDims)))
        (BpairMix (n1 := n1) (tailDims := tailDims))
        r ((1 : NNReal) / d)
        (fun b : G1 =>
          muP (n1 := n1) (tailDims := tailDims) b + sumC b + muB (n1 := n1) (tailDims := tailDims) b))
  -- Expand the inner eigenvalue using additivity + the `C`-sum lemma.
  have hsumC :
      eigenMix (n1 := n1) (tailDims := tailDims) (μ := sumC) r
        =
      (Finset.range (d - 2)).sum (fun k =>
        muCjEigenvalueMix (n1 := n1) (tailDims := tailDims) (k + 2) r) := by
    -- Linearity over the `Finset.sum`.
    simpa [sumC, muCjEigenvalueMix, eigenMix] using
      (@cayleyEigenvalue_finset_sum G1
        (UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims)))
        (UniqueGames.instFintypeTensor (dims := (n1 :: tailDims)))
        (UniqueGames.instModuleTensor (dims := (n1 :: tailDims)))
        (BpairMix (n1 := n1) (tailDims := tailDims))
        r ℕ (Finset.range (d - 2))
        (fun k => muCj (n1 := n1) (tailDims := tailDims) (k + 2)))
  have hsplit :
      eigenMix (n1 := n1) (tailDims := tailDims)
          (μ := fun b : G1 =>
            muP (n1 := n1) (tailDims := tailDims) b + sumC b + muB (n1 := n1) (tailDims := tailDims) b)
          r
        =
      muPEigenvalueMix (n1 := n1) (tailDims := tailDims) r
        +
      (Finset.range (d - 2)).sum (fun k =>
          muCjEigenvalueMix (n1 := n1) (tailDims := tailDims) (k + 2) r)
        +
      muBEigenvalueMix (n1 := n1) (tailDims := tailDims) r := by
    -- Use additivity twice.
    have h₁ :
        eigenMix (n1 := n1) (tailDims := tailDims)
            (μ := fun b : G1 =>
              muP (n1 := n1) (tailDims := tailDims) b + (sumC b + muB (n1 := n1) (tailDims := tailDims) b))
            r
          =
        eigenMix (n1 := n1) (tailDims := tailDims) (μ := muP (n1 := n1) (tailDims := tailDims)) r
          +
        eigenMix (n1 := n1) (tailDims := tailDims)
            (μ := fun b : G1 => sumC b + muB (n1 := n1) (tailDims := tailDims) b)
            r := by
      simpa [eigenMix] using
        (@cayleyEigenvalue_add G1
          (UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims)))
          (UniqueGames.instFintypeTensor (dims := (n1 :: tailDims)))
          (UniqueGames.instModuleTensor (dims := (n1 :: tailDims)))
          (BpairMix (n1 := n1) (tailDims := tailDims))
          r
          (muP (n1 := n1) (tailDims := tailDims))
          (fun b : G1 => sumC b + muB (n1 := n1) (tailDims := tailDims) b))
    have h₂ :
        eigenMix (n1 := n1) (tailDims := tailDims)
            (μ := fun b : G1 => sumC b + muB (n1 := n1) (tailDims := tailDims) b)
            r
          =
        eigenMix (n1 := n1) (tailDims := tailDims) (μ := sumC) r
          +
        eigenMix (n1 := n1) (tailDims := tailDims) (μ := muB (n1 := n1) (tailDims := tailDims)) r := by
      simpa [eigenMix] using
        (@cayleyEigenvalue_add G1
          (UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims)))
          (UniqueGames.instFintypeTensor (dims := (n1 :: tailDims)))
          (UniqueGames.instModuleTensor (dims := (n1 :: tailDims)))
          (BpairMix (n1 := n1) (tailDims := tailDims))
          r sumC
          (muB (n1 := n1) (tailDims := tailDims)))
    have hμ :
        (fun b : G1 =>
            muP (n1 := n1) (tailDims := tailDims) b + sumC b + muB (n1 := n1) (tailDims := tailDims) b)
          =
        fun b : G1 =>
          muP (n1 := n1) (tailDims := tailDims) b + (sumC b + muB (n1 := n1) (tailDims := tailDims) b) := by
      funext b
      simp [add_assoc]
    -- Fold back into the abbreviations.
    simp [h₁, h₂, hsumC, muPEigenvalueMix, muBEigenvalueMix, add_assoc]
  -- Conclude by combining `hsmul` and `hsplit`.
  rw [hsmul]
  rw [hsplit]

end MuMixDecomposition

end

end UniqueGames.ConstantRegime
