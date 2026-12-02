import UniqueGames.Walk.Mixed
import UniqueGames.Walk.DictatorSubspaces
import Boolean.FiniteGroup.BilinearBias
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# ConstantRegime: eigenvalues for head-lifted increment distributions

This file proves a basic algebraic identity used in the constant-regime blueprint:

If an increment distribution on `G = V1 ⊗ W` is obtained by sampling `w ∈ W` from a tail weight
function `ν` and sampling `a ∈ V1` uniformly, then the Cayley eigenvalue at a frequency `r : G`
is exactly the `ν`-weighted probability that the contraction-by-`w` of `r` vanishes.

This lemma is a key bridge from eigenvalues to collision/bias statements on the tail.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

section Pushforward

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]

lemma wavg_pushforward (μ : A → NNReal) (f : A → B) (g : B → ℝ) :
    wavg (μ := pushforward (μ := μ) f) g = wavg (μ := μ) (fun a : A => g (f a)) := by
  classical
  unfold wavg pushforward
  -- Expand and swap the order of summation.
  -- Now swap sums and evaluate the inner `b`-sum.
  -- `∑_b (if f a = b then μ a else 0) * g b = μ a * g (f a)`.
  have hinner : ∀ a : A,
      (∑ b : B, ((if f a = b then μ a else 0 : NNReal) : ℝ) * g b) = (μ a : ℝ) * g (f a) := by
    intro a
    -- Only the `b = f a` term contributes.
    have hrew :
        (∑ b : B, ((if f a = b then μ a else 0 : NNReal) : ℝ) * g b)
          =
        ∑ b : B, if b = f a then (μ a : ℝ) * g b else 0 := by
      refine Finset.sum_congr rfl ?_
      intro b _hb
      by_cases hbf : b = f a
      · subst hbf
        simp
      · have hfa : f a ≠ b := by
          intro h
          exact hbf h.symm
        -- Both sides are `0`.
        simp [hfa, hbf]
    -- Evaluate the indicator sum.
    simp [hrew, Finset.sum_ite_eq', Finset.mem_univ]
  calc
    (∑ b : B, (↑(∑ a : A, if f a = b then μ a else 0) : ℝ) * g b)
        =
      ∑ b : B, (∑ a : A, ((if f a = b then μ a else 0 : NNReal) : ℝ)) * g b := by
        simp
    _ =
      ∑ a : A, ∑ b : B, ((if f a = b then μ a else 0 : NNReal) : ℝ) * g b := by
        -- Distribute and swap sums.
        -- First distribute `(*)` across the `a`-sum.
        have :
            (∑ b : B, (∑ a : A, ((if f a = b then μ a else 0 : NNReal) : ℝ)) * g b)
              =
            ∑ b : B, ∑ a : A, ((if f a = b then μ a else 0 : NNReal) : ℝ) * g b := by
          refine Finset.sum_congr rfl ?_
          intro b _hb
          simp [Finset.sum_mul]
        -- Swap the `a` and `b` sums.
        simpa [this] using
          (Finset.sum_comm (s := (Finset.univ : Finset B)) (t := (Finset.univ : Finset A))
            (f := fun b a => ((if f a = b then μ a else 0 : NNReal) : ℝ) * g b))
    _ =
      ∑ a : A, (μ a : ℝ) * g (f a) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        simp [hinner a]
    _ = ∑ a : A, (μ a : ℝ) * g (f a) := rfl

end Pushforward

section HeadLift

variable {n1 : ℕ} {tailDims : List ℕ}

local notation "V1T" => Vec n1
local notation "WT" => Tensor tailDims
local notation "GT" => Tensor (n1 :: tailDims)

-- Local instances (avoid `abbrev`-related typeclass friction).
local instance : AddCommGroup GT := UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims))
local instance : Fintype GT := UniqueGames.instFintypeTensor (dims := (n1 :: tailDims))
local instance : DecidableEq GT := UniqueGames.instDecidableEqTensor (dims := (n1 :: tailDims))
local instance : Module F2 GT := UniqueGames.instModuleTensor (dims := (n1 :: tailDims))

local instance : AddCommGroup WT := UniqueGames.instAddCommGroupTensor (dims := tailDims)
local instance : Fintype WT := UniqueGames.instFintypeTensor (dims := tailDims)
local instance : DecidableEq WT := UniqueGames.instDecidableEqTensor (dims := tailDims)
local instance : Module F2 WT := UniqueGames.instModuleTensor (dims := tailDims)

local instance : AddCommGroup V1T := by infer_instance
local instance : Fintype V1T := by infer_instance
local instance : DecidableEq V1T := by infer_instance
local instance : Module F2 V1T := by infer_instance

-- Use the concrete dot-product pairing from `DictatorSubspaces`.
local notation "BG" => tensorPairing n1 tailDims

-- A fully explicit character function for `BG` (avoids any instance search at call sites).
noncomputable def chiGT (r x : GT) : ℝ :=
  if BG r x = 0 then (1 : ℝ) else (-1 : ℝ)

@[simp] lemma chiGT_apply (r x : GT) : chiGT (n1 := n1) (tailDims := tailDims) r x = if BG r x = 0 then 1 else -1 :=
  rfl

/-!
`cayleyEigenvalueGT` is a local wrapper for the Cayley eigenvalue that uses the explicit character
function `chiGT` associated to the concrete pairing `BG`.
-/

noncomputable abbrev cayleyEigenvalueGT (μ : GT → NNReal) (r : GT) : ℝ :=
  wavg (μ := μ) (fun x : GT => chiGT (n1 := n1) (tailDims := tailDims) r x)

lemma tensorPairing_comm (x y : GT) :
    BG x y = BG y x := by
  classical
  -- `BG x y = ∑ i, x i * y i`.
  simp only [tensorPairing_apply]
  refine Finset.sum_congr rfl ?_
  intro i _hi
  simp [mul_comm]

lemma tensorPairing_tensorHead_right (r : GT) (a : V1T) (w : WT) :
    BG r (tensorHead (n := n1) (dims := tailDims) a w)
      =
    dot (ι := Fin n1) a (contract (n1 := n1) (tailDims := tailDims) w r) := by
  -- Reduce to the already-proved left version via commutativity.
  calc
    BG r (tensorHead (n := n1) (dims := tailDims) a w)
        =
      BG (tensorHead (n := n1) (dims := tailDims) a w) r := by
        simp [tensorPairing_comm (n1 := n1) (tailDims := tailDims)]
    _ =
      dot (ι := Fin n1) a (contract (n1 := n1) (tailDims := tailDims) w r) := by
        simpa using (tensorPairing_tensorHead (n1 := n1) (tailDims := tailDims) (a := a) (y := w) (x := r))

-- The linear functional `a ↦ dot a s` on `V1`.
@[reducible] noncomputable def headLiftDotLin (s : V1T) : V1T →ₗ[F2] F2 where
  toFun a := dot (ι := Fin n1) a s
  map_add' a₁ a₂ := by
    -- linearity of `dot` in the left argument
    simp [dot, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    classical
    unfold dot
    -- `c • a` is pointwise multiplication by `c` in `F2`.
    -- Pull out the scalar from the finite sum.
    calc
      (∑ i : Fin n1, (c • a) i * s i)
          =
        ∑ i : Fin n1, c * (a i * s i) := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
      _ =
        c * (∑ i : Fin n1, a i * s i) := by
          simpa [mul_assoc] using
            (Finset.mul_sum (s := (Finset.univ : Finset (Fin n1)))
              (f := fun i : Fin n1 => a i * s i) (a := c)).symm

lemma headLiftDotLin_eq_zero_iff (s : V1T) : headLiftDotLin (n1 := n1) s = 0 ↔ s = 0 := by
  constructor
  · intro hs
    -- If the linear functional is zero, then `dot a s = 0` for all `a`,
    -- hence `s = 0` by `dot_eq_zero_of_forall_left`.
    have hdot : ∀ a : V1T, dot (ι := Fin n1) a s = 0 := by
      intro a
      have : headLiftDotLin (n1 := n1) s a = 0 := by
        -- rewrite using `hs`
        simpa using congrArg (fun f : V1T →ₗ[F2] F2 => f a) hs
      change dot (ι := Fin n1) a s = 0 at this
      exact this
    -- Use the generic lemma from `DictatorSubspaces.Dot`.
    exact dot_eq_zero_of_forall_left (ι := Fin n1) (v := s) hdot
  · intro hs
    subst hs
    ext a
    simp [headLiftDotLin, dot]

lemma wavg_unif_signF2_dot (s : V1T) :
    wavg (μ := unif (A := V1T)) (fun a : V1T => signF2 (dot (ι := Fin n1) a s))
      =
    if s = 0 then (1 : ℝ) else 0 := by
  classical
  have : Decidable (headLiftDotLin (n1 := n1) s = 0) := by
    classical
    infer_instance
  have hsum :
      (∑ a : V1T, signF2 (dot (ι := Fin n1) a s))
        =
      if headLiftDotLin (n1 := n1) s = 0 then (Fintype.card V1T : ℝ) else 0 := by
    have h := sum_chiLin (V := V1T) (ℓ := headLiftDotLin (n1 := n1) s)
    change (∑ a : V1T, signF2 (dot (ι := Fin n1) a s)) =
      if headLiftDotLin (n1 := n1) s = 0 then (Fintype.card V1T : ℝ) else 0 at h
    exact h
  have hcard0 : (Fintype.card V1T : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := V1T))
  have hcoeff :
      (((Fintype.card V1T : NNReal)⁻¹ : NNReal) : ℝ) = (1 : ℝ) / (Fintype.card V1T : ℝ) := by
    simp [one_div]
  -- Rewrite the `wavg` explicitly and factor out the constant `unif` coefficient.
  unfold wavg unif
  have hmul :
      (∑ a : V1T, (((Fintype.card V1T : NNReal)⁻¹ : NNReal) : ℝ) * signF2 (dot (ι := Fin n1) a s))
        =
      (((Fintype.card V1T : NNReal)⁻¹ : NNReal) : ℝ) * (∑ a : V1T, signF2 (dot (ι := Fin n1) a s)) := by
    simpa using
      (Finset.mul_sum (s := (Finset.univ : Finset V1T))
        (f := fun a : V1T => signF2 (dot (ι := Fin n1) a s))
        (a := (((Fintype.card V1T : NNReal)⁻¹ : NNReal) : ℝ))).symm
  -- Evaluate the sum and split cases on `headLiftDotLin s = 0`, then rewrite it as `s = 0`.
  rw [hmul, hsum, hcoeff]
  by_cases h : headLiftDotLin (n1 := n1) s = 0
  · have hs : s = 0 := (headLiftDotLin_eq_zero_iff (n1 := n1) s).1 h
    subst hs
    simp [h]
  · have hs : s ≠ 0 := by
      intro hs0
      apply h
      exact (headLiftDotLin_eq_zero_iff (n1 := n1) s).2 hs0
    simp [h, hs]

/-!
## Main lemma: eigenvalue of `liftHead ν`
-/

theorem cayleyEigenvalue_liftHead_eq_wavg_indicator_contract_eq_zero (ν : WT → NNReal) (r : GT) :
    cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
        (μ := liftHead (n1 := n1) (tailDims := tailDims) ν) r
      =
    wavg (μ := ν) (fun w : WT =>
      if contract (n1 := n1) (tailDims := tailDims) w r = 0 then (1 : ℝ) else 0) := by
  classical
  -- Use `wavg_pushforward`.
  have hw :
      wavg (μ := liftHead (n1 := n1) (tailDims := tailDims) ν)
          (fun b : GT => chiGT (n1 := n1) (tailDims := tailDims) r b)
        =
      wavg
        (μ := prodDist (μ := unif (A := V1T)) (ν := ν))
        (fun aw : V1T × WT =>
          chiGT (n1 := n1) (tailDims := tailDims) r (tensorHead (n := n1) (dims := tailDims) aw.1 aw.2)) := by
    -- `liftHead` is a `pushforward` of the product distribution.
    -- Note: `liftHead` is defined in `MixedWalk`.
    change wavg
        (μ := pushforward (prodDist (μ := unif (A := V1T)) (ν := ν))
          (fun aw : V1T × WT => tensorHead (n := n1) (dims := tailDims) aw.1 aw.2))
        (fun b : GT => chiGT (n1 := n1) (tailDims := tailDims) r b)
      =
      wavg
        (μ := prodDist (μ := unif (A := V1T)) (ν := ν))
        (fun aw : V1T × WT =>
          chiGT (n1 := n1) (tailDims := tailDims) r
            (tensorHead (n := n1) (dims := tailDims) aw.1 aw.2))
    exact wavg_pushforward
      (μ := prodDist (μ := unif (A := V1T)) (ν := ν))
      (f := fun aw : V1T × WT => tensorHead (n := n1) (dims := tailDims) aw.1 aw.2)
      (g := fun b : GT => chiGT (n1 := n1) (tailDims := tailDims) r b)
  -- Reduce to the product distribution.
  unfold cayleyEigenvalueGT
  rw [hw]
  -- Expand and swap the `V1`/tail sums.
  unfold wavg
  have hprod :
      (∑ aw : V1T × WT,
          ((prodDist (μ := unif (A := V1T)) (ν := ν) aw : NNReal) : ℝ) *
            chiGT (n1 := n1) (tailDims := tailDims) r
              (tensorHead (n := n1) (dims := tailDims) aw.1 aw.2))
        =
      ∑ w : WT, (ν w : ℝ) *
        (∑ a : V1T,
            ((unif (A := V1T) a : NNReal) : ℝ) *
              chiGT (n1 := n1) (tailDims := tailDims) r
                (tensorHead (n := n1) (dims := tailDims) a w)) := by
    classical
    calc
      (∑ aw : V1T × WT,
          ((prodDist (μ := unif (A := V1T)) (ν := ν) aw : NNReal) : ℝ) *
            chiGT (n1 := n1) (tailDims := tailDims) r
              (tensorHead (n := n1) (dims := tailDims) aw.1 aw.2))
          =
        ∑ a : V1T, ∑ w : WT,
          ((unif (A := V1T) a : NNReal) : ℝ) * (ν w : ℝ) *
            chiGT (n1 := n1) (tailDims := tailDims) r
              (tensorHead (n := n1) (dims := tailDims) a w) := by
          simp [prodDist, mul_comm, Fintype.sum_prod_type, -chiGT_apply]
      _ =
        ∑ w : WT, ∑ a : V1T,
          ((unif (A := V1T) a : NNReal) : ℝ) * (ν w : ℝ) *
            chiGT (n1 := n1) (tailDims := tailDims) r
              (tensorHead (n := n1) (dims := tailDims) a w) := by
          -- swap the `a` and `w` sums
          simpa using
            (Finset.sum_comm (s := (Finset.univ : Finset V1T)) (t := (Finset.univ : Finset WT))
              (f := fun a w =>
                ((unif (A := V1T) a : NNReal) : ℝ) * (ν w : ℝ) *
                  chiGT (n1 := n1) (tailDims := tailDims) r
                    (tensorHead (n := n1) (dims := tailDims) a w)))
      _ =
        ∑ w : WT, (ν w : ℝ) *
          (∑ a : V1T,
              ((unif (A := V1T) a : NNReal) : ℝ) *
                chiGT (n1 := n1) (tailDims := tailDims) r
                  (tensorHead (n := n1) (dims := tailDims) a w)) := by
          refine Finset.sum_congr rfl ?_
          intro w _hw
          -- factor out `ν w` from the inner sum
          have :
              (∑ a : V1T,
                  ((unif (A := V1T) a : NNReal) : ℝ) * (ν w : ℝ) *
                    chiGT (n1 := n1) (tailDims := tailDims) r
                      (tensorHead (n := n1) (dims := tailDims) a w))
                =
              (ν w : ℝ) *
                (∑ a : V1T,
                    ((unif (A := V1T) a : NNReal) : ℝ) *
                      chiGT (n1 := n1) (tailDims := tailDims) r
                        (tensorHead (n := n1) (dims := tailDims) a w)) := by
            -- rewrite pointwise then use `mul_sum`
            calc
              (∑ a : V1T,
                    ((unif (A := V1T) a : NNReal) : ℝ) * (ν w : ℝ) *
                      chiGT (n1 := n1) (tailDims := tailDims) r
                        (tensorHead (n := n1) (dims := tailDims) a w))
                  =
                ∑ a : V1T, (ν w : ℝ) *
                    (((unif (A := V1T) a : NNReal) : ℝ) *
                      chiGT (n1 := n1) (tailDims := tailDims) r
                        (tensorHead (n := n1) (dims := tailDims) a w)) := by
                refine Finset.sum_congr rfl ?_
                intro a _ha
                simp [mul_left_comm, mul_comm, -chiGT_apply]
              _ =
                (ν w : ℝ) *
                  (∑ a : V1T,
                      ((unif (A := V1T) a : NNReal) : ℝ) *
                        chiGT (n1 := n1) (tailDims := tailDims) r
                          (tensorHead (n := n1) (dims := tailDims) a w)) := by
                  simpa using
                    (Finset.mul_sum (s := (Finset.univ : Finset V1T))
                      (f := fun a : V1T =>
                        ((unif (A := V1T) a : NNReal) : ℝ) *
                          chiGT (n1 := n1) (tailDims := tailDims) r
                            (tensorHead (n := n1) (dims := tailDims) a w))
                      (a := (ν w : ℝ))).symm
          exact this
  -- Evaluate the inner `a`-average using `wavg_unif_signF2_dot`.
  have hinner : ∀ w : WT,
      (∑ a : V1T, ((unif (A := V1T) a : NNReal) : ℝ) *
          chiGT (n1 := n1) (tailDims := tailDims) r (tensorHead (n := n1) (dims := tailDims) a w))
        =
      if contract (n1 := n1) (tailDims := tailDims) w r = 0 then (1 : ℝ) else 0 := by
    intro w
    -- Rewrite `chi` using the pairing computation.
    have hchi :
        (fun a : V1T =>
          chiGT (n1 := n1) (tailDims := tailDims) r (tensorHead (n := n1) (dims := tailDims) a w))
          =
        fun a : V1T => signF2 (dot (ι := Fin n1) a (contract (n1 := n1) (tailDims := tailDims) w r)) := by
      funext a
      -- Expand `chiGT` and rewrite the pairing.
      simp [chiGT, signF2,
        tensorPairing_tensorHead_right (n1 := n1) (tailDims := tailDims) (r := r) (a := a) (w := w)]
    have hwavg :
        wavg (μ := unif (A := V1T))
            (fun a : V1T =>
              chiGT (n1 := n1) (tailDims := tailDims) r (tensorHead (n := n1) (dims := tailDims) a w))
          =
        if contract (n1 := n1) (tailDims := tailDims) w r = 0 then (1 : ℝ) else 0 := by
      rw [hchi]
      simpa using
        (wavg_unif_signF2_dot (n1 := n1)
          (s := contract (n1 := n1) (tailDims := tailDims) w r))
    simpa [wavg] using hwavg
  -- Finish: rewrite the product sum using `hprod`, then apply `hinner` pointwise.
  rw [hprod]
  refine Finset.sum_congr rfl ?_
  intro w _hw
  rw [hinner w]

lemma chiGT_eq_chi_explicit (r x : GT) :
    chiGT (n1 := n1) (tailDims := tailDims) r x
      =
    @chi (G := GT)
      (UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims)))
      (UniqueGames.instModuleTensor (dims := (n1 :: tailDims)))
      (BG) r x := by
  rfl

lemma cayleyEigenvalueGT_eq_cayleyEigenvalue_explicit (μ : GT → NNReal) (r : GT) :
    cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims) (μ := μ) r
      =
    @cayleyEigenvalue (G := GT)
      (UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims)))
      (UniqueGames.instFintypeTensor (dims := (n1 :: tailDims)))
      (UniqueGames.instModuleTensor (dims := (n1 :: tailDims)))
      (BG) μ r := by
  classical
  simp [cayleyEigenvalueGT, cayleyEigenvalue, wavg, chiGT, chi, tensorPairing_apply, mul_ite]

theorem cayleyEigenvalue_liftHead_eq_wavg_indicator_contract_eq_zero_explicit
    (ν : WT → NNReal) (r : GT) :
    @cayleyEigenvalue (G := GT)
        (UniqueGames.instAddCommGroupTensor (dims := (n1 :: tailDims)))
        (UniqueGames.instFintypeTensor (dims := (n1 :: tailDims)))
        (UniqueGames.instModuleTensor (dims := (n1 :: tailDims)))
        (BG) (liftHead (n1 := n1) (tailDims := tailDims) ν) r
      =
    wavg (μ := ν) (fun w : WT =>
      if contract (n1 := n1) (tailDims := tailDims) w r = 0 then (1 : ℝ) else 0) := by
  simpa [cayleyEigenvalueGT_eq_cayleyEigenvalue_explicit (n1 := n1) (tailDims := tailDims)] using
    (cayleyEigenvalue_liftHead_eq_wavg_indicator_contract_eq_zero
      (n1 := n1) (tailDims := tailDims) (ν := ν) (r := r))

end HeadLift

end

end UniqueGames.ConstantRegime
