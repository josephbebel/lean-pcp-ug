import UniqueGames.ConstantRegime.Pinning.TailForcing.Interface
import Boolean.FiniteGroup.BilinearBias
import UniqueGames.ConstantRegime.Pinning.RankOne.HeadLiftEigen

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# ConstantRegime: two-factor pure bias equals bilinear bias (axioms-free)

For a 2-factor tensor space `Tensor [m,n]`, the tail forcing interface uses

`pureBias [m,n] s = 𝔼_{t ~ distRankOne}[(-1)^{⟪s,t⟫}]`.

When `t` is sampled as a rank-one tensor `u ⊗ v` with uniform `u : Vec m` and `v : Vec n`,
this is exactly the bilinear bias of the bilinear form induced by `s`.

This file packages that bridge.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

section

variable {m n : ℕ}

local notation "U" => Vec m
local notation "V" => Vec n
local notation "dims2" => ([m, n] : List ℕ)
local notation "T2" => Tensor dims2

-- Named instances to avoid cross-module constant-name clashes.
local instance instAddCommGroupT2_PureBiasBilin : AddCommGroup T2 :=
  UniqueGames.instAddCommGroupTensor (dims := dims2)
local instance instModuleT2_PureBiasBilin : Module F2 T2 :=
  UniqueGames.instModuleTensor (dims := dims2)
local instance instFintypeT2_PureBiasBilin : Fintype T2 :=
  UniqueGames.instFintypeTensor (dims := dims2)

local instance instAddCommGroupU_PureBiasBilin : AddCommGroup U := by infer_instance
local instance instModuleU_PureBiasBilin : Module F2 U := by infer_instance
local instance instFintypeU_PureBiasBilin : Fintype U := by infer_instance
local instance instDecidableEqU_PureBiasBilin : DecidableEq U := by infer_instance

local instance instAddCommGroupV_PureBiasBilin : AddCommGroup V := by infer_instance
local instance instModuleV_PureBiasBilin : Module F2 V := by infer_instance
local instance instFintypeV_PureBiasBilin : Fintype V := by infer_instance
local instance instDecidableEqV_PureBiasBilin : DecidableEq V := by infer_instance

lemma wavg_unif_eq_avg {α : Type*} [AddCommGroup α] [Fintype α] [DecidableEq α] (f : α → ℝ) :
    wavg (μ := unif (A := α)) f = avg f := by
  classical
  unfold wavg unif Boolean.avg Probability.avg
  -- Factor out the constant uniform weight.
  have hmul :
      (∑ a : α, (((Fintype.card α : NNReal)⁻¹ : NNReal) : ℝ) * f a)
        =
      (((Fintype.card α : NNReal)⁻¹ : NNReal) : ℝ) * (∑ a : α, f a) := by
    simpa using
      (Finset.mul_sum (s := (Finset.univ : Finset α)) (f := f)
        (a := (((Fintype.card α : NNReal)⁻¹ : NNReal) : ℝ))).symm
  -- Rewrite the NNReal inverse coefficient as `1 / card`.
  have hcoeff :
      (((Fintype.card α : NNReal)⁻¹ : NNReal) : ℝ) = (1 : ℝ) / (Fintype.card α : ℝ) := by
    simp [one_div]
  rw [hmul, hcoeff]
  -- `Probability.avg f = (∑ f) / card`.
  simp [div_eq_mul_inv, mul_comm]

noncomputable abbrev chiTensorPairingDims2 (r : T2) : T2 → ℝ :=
  @chi (G := T2)
    (UniqueGames.instAddCommGroupTensor (dims := dims2))
    (UniqueGames.instModuleTensor (dims := dims2))
    (tensorPairingDims dims2) r

/-- The bilinear map `β_s(u,v) = ∑_{i,j} s(i,j) u_i v_j`. -/
noncomputable def bilinOfTensor (s : T2) : U →ₗ[F2] V →ₗ[F2] F2 where
  toFun u :=
    { toFun := fun v : V =>
        ∑ i : Fin m, ∑ j : Fin n, s (i, (j, PUnit.unit)) * u i * v j
      map_add' v₁ v₂ := by
        classical
        -- Distribute `v₁ + v₂` through the double sum.
        have hterm : ∀ i : Fin m, ∀ j : Fin n,
            s (i, (j, PUnit.unit)) * u i * (v₁ j + v₂ j)
              =
            s (i, (j, PUnit.unit)) * u i * v₁ j + s (i, (j, PUnit.unit)) * u i * v₂ j := by
          intro i j
          -- `(s*u) * (v₁+v₂) = (s*u)*v₁ + (s*u)*v₂`.
          simp [mul_add, mul_assoc]
        -- Rewrite pointwise and use `sum_add_distrib` twice.
        calc
          (∑ i : Fin m, ∑ j : Fin n, s (i, (j, PUnit.unit)) * u i * (v₁ j + v₂ j))
              =
            ∑ i : Fin m, ∑ j : Fin n,
              (s (i, (j, PUnit.unit)) * u i * v₁ j + s (i, (j, PUnit.unit)) * u i * v₂ j) := by
                refine Finset.sum_congr rfl ?_
                intro i _hi
                refine Finset.sum_congr rfl ?_
                intro j _hj
                simp [hterm i j]
          _ =
            (∑ i : Fin m, ∑ j : Fin n, s (i, (j, PUnit.unit)) * u i * v₁ j)
              +
            (∑ i : Fin m, ∑ j : Fin n, s (i, (j, PUnit.unit)) * u i * v₂ j) := by
                simp [Finset.sum_add_distrib]
      map_smul' c v := by
        classical
        -- Scalar multiplication in `F2` is multiplication.
        have hterm : ∀ i : Fin m, ∀ j : Fin n,
            s (i, (j, PUnit.unit)) * u i * (c * v j)
              =
            c * (s (i, (j, PUnit.unit)) * u i * v j) := by
          intro i j
          simp [mul_assoc, mul_left_comm, mul_comm]
        -- Rewrite pointwise, then pull `c` out of the double sum.
        calc
          (∑ i : Fin m, ∑ j : Fin n, s (i, (j, PUnit.unit)) * u i * (c * v j))
              =
            ∑ i : Fin m, ∑ j : Fin n, c * (s (i, (j, PUnit.unit)) * u i * v j) := by
                refine Finset.sum_congr rfl ?_
                intro i _hi
                refine Finset.sum_congr rfl ?_
                intro j _hj
                simp [hterm i j]
          _ =
            c * (∑ i : Fin m, ∑ j : Fin n, s (i, (j, PUnit.unit)) * u i * v j) := by
                -- pull out `c` from the inner sum, then from the outer sum
                have hinner : ∀ i : Fin m,
                    (∑ j : Fin n, c * (s (i, (j, PUnit.unit)) * u i * v j))
                      =
                    c * (∑ j : Fin n, s (i, (j, PUnit.unit)) * u i * v j) := by
                  intro i
                  simpa using
                    (Finset.mul_sum (s := (Finset.univ : Finset (Fin n)))
                      (f := fun j : Fin n => s (i, (j, PUnit.unit)) * u i * v j) (a := c)).symm
                calc
                  (∑ i : Fin m, ∑ j : Fin n, c * (s (i, (j, PUnit.unit)) * u i * v j))
                      =
                    ∑ i : Fin m, c * (∑ j : Fin n, s (i, (j, PUnit.unit)) * u i * v j) := by
                      refine Finset.sum_congr rfl ?_
                      intro i _hi
                      simp [hinner i]
                  _ =
                    c * (∑ i : Fin m, ∑ j : Fin n, s (i, (j, PUnit.unit)) * u i * v j) := by
                      simpa using
                        (Finset.mul_sum (s := (Finset.univ : Finset (Fin m)))
                          (f := fun i : Fin m => ∑ j : Fin n, s (i, (j, PUnit.unit)) * u i * v j) (a := c)).symm
      }
  map_add' u₁ u₂ := by
    classical
    apply LinearMap.ext
    intro v
    -- Distribute `u₁ + u₂` through the double sum.
    have hterm : ∀ i : Fin m, ∀ j : Fin n,
        s (i, (j, PUnit.unit)) * (u₁ i + u₂ i) * v j
          =
        s (i, (j, PUnit.unit)) * u₁ i * v j + s (i, (j, PUnit.unit)) * u₂ i * v j := by
      intro i j
      simp [add_mul, mul_add, mul_assoc]
    calc
      (∑ i : Fin m, ∑ j : Fin n, s (i, (j, PUnit.unit)) * (u₁ i + u₂ i) * v j)
          =
        ∑ i : Fin m, ∑ j : Fin n,
          (s (i, (j, PUnit.unit)) * u₁ i * v j + s (i, (j, PUnit.unit)) * u₂ i * v j) := by
            refine Finset.sum_congr rfl ?_
            intro i _hi
            refine Finset.sum_congr rfl ?_
            intro j _hj
            simp [hterm i j]
      _ =
        (∑ i : Fin m, ∑ j : Fin n, s (i, (j, PUnit.unit)) * u₁ i * v j)
          +
        (∑ i : Fin m, ∑ j : Fin n, s (i, (j, PUnit.unit)) * u₂ i * v j) := by
            simp [Finset.sum_add_distrib]
  map_smul' c u := by
    classical
    apply LinearMap.ext
    intro v
    -- Scalar multiplication in `F2` is multiplication.
    have hterm : ∀ i : Fin m, ∀ j : Fin n,
        s (i, (j, PUnit.unit)) * (c * u i) * v j
          =
        c * (s (i, (j, PUnit.unit)) * u i * v j) := by
      intro i j
      simp [mul_assoc, mul_left_comm, mul_comm]
    calc
      (∑ i : Fin m, ∑ j : Fin n, s (i, (j, PUnit.unit)) * (c * u i) * v j)
          =
        ∑ i : Fin m, ∑ j : Fin n, c * (s (i, (j, PUnit.unit)) * u i * v j) := by
            refine Finset.sum_congr rfl ?_
            intro i _hi
            refine Finset.sum_congr rfl ?_
            intro j _hj
            simp [hterm i j]
      _ =
        c * (∑ i : Fin m, ∑ j : Fin n, s (i, (j, PUnit.unit)) * u i * v j) := by
            -- same pull-out as above
            have hinner : ∀ i : Fin m,
                (∑ j : Fin n, c * (s (i, (j, PUnit.unit)) * u i * v j))
                  =
                c * (∑ j : Fin n, s (i, (j, PUnit.unit)) * u i * v j) := by
              intro i
              simpa using
                (Finset.mul_sum (s := (Finset.univ : Finset (Fin n)))
                  (f := fun j : Fin n => s (i, (j, PUnit.unit)) * u i * v j) (a := c)).symm
            calc
              (∑ i : Fin m, ∑ j : Fin n, c * (s (i, (j, PUnit.unit)) * u i * v j))
                  =
                ∑ i : Fin m, c * (∑ j : Fin n, s (i, (j, PUnit.unit)) * u i * v j) := by
                  refine Finset.sum_congr rfl ?_
                  intro i _hi
                  simp [hinner i]
              _ =
                c * (∑ i : Fin m, ∑ j : Fin n, s (i, (j, PUnit.unit)) * u i * v j) := by
                  simpa using
                    (Finset.mul_sum (s := (Finset.univ : Finset (Fin m)))
                      (f := fun i : Fin m => ∑ j : Fin n, s (i, (j, PUnit.unit)) * u i * v j) (a := c)).symm

lemma tensorPairingDims_rankOne_eq_sum (s : T2) (u : U) (v : V) :
    tensorPairingDims dims2 s (rankOne dims2 (u, (v, PUnit.unit)))
      =
    ∑ i : Fin m, ∑ j : Fin n, s (i, (j, PUnit.unit)) * u i * v j := by
  classical
  -- Expand the pairing as a sum over `Idx [m,n] = Fin m × (Fin n × PUnit)`,
  -- rewrite as iterated sums, collapse the `PUnit` factor, and unfold `rankOne`.
  simp [tensorPairingDims_apply]
  -- Make the index type explicit so we can apply `Fintype.sum_prod_type`.
  change
    (∑ i : Fin m × (Fin n × PUnit),
        s i * rankOne dims2 (u, (v, PUnit.unit)) i)
      =
    ∑ i : Fin m, ∑ j : Fin n, s (i, (j, PUnit.unit)) * u i * v j
  -- Turn the sum over a product type into iterated sums.
  rw [Fintype.sum_prod_type]
  -- Split the inner `Fin n × PUnit` sum, then collapse the singleton `PUnit` sum.
  simp [Fintype.sum_prod_type, rankOne, tensorHead, Idx,
    mul_assoc, mul_left_comm, mul_comm]

lemma bilinOfTensor_apply_eq_sum (s : T2) (u : U) (v : V) :
    bilinOfTensor (m := m) (n := n) s u v
      =
    ∑ i : Fin m, ∑ j : Fin n, s (i, (j, PUnit.unit)) * u i * v j := by
  classical
  simp [bilinOfTensor]

lemma tensorPairingDims_rankOne_eq_bilinOfTensor (s : T2) (u : U) (v : V) :
    tensorPairingDims dims2 s (rankOne dims2 (u, (v, PUnit.unit)))
      =
    bilinOfTensor (m := m) (n := n) s u v := by
  classical
  rw [tensorPairingDims_rankOne_eq_sum (m := m) (n := n) (s := s) (u := u) (v := v)]
  rw [bilinOfTensor_apply_eq_sum (m := m) (n := n) (s := s) (u := u) (v := v)]

lemma signF2_tensorPairingDims_rankOne_eq_bilinOfTensor (s : T2) (u : U) (v : V) :
    signF2 (tensorPairingDims dims2 s (rankOne dims2 (u, (v, PUnit.unit))))
      =
    signF2 (bilinOfTensor (m := m) (n := n) s u v) := by
  classical
  simp [tensorPairingDims_rankOne_eq_bilinOfTensor (m := m) (n := n) (s := s) (u := u) (v := v)]

/-!
## Two-factor bias as a bilinear average

`wavg_pushforward` converts the rank-one tensor average to an average over
its two vector factors. The pairing identity above identifies the integrand
with the sign of `bilinOfTensor`, yielding `pureBias_two_eq_bilinBias`.
-/

theorem pureBias_two_eq_bilinBias (s : T2) :
    pureBias dims2 s = bilinBias (bilinOfTensor (m := m) (n := n) s) := by
  classical
  -- Step 1: rewrite `pureBias` through the pushforward defining `distRankOne`.
  unfold pureBias cayleyEigenvalue
  have hpush :
      wavg (μ := distRankOne (dims := dims2))
          (fun x : T2 => chiTensorPairingDims2 (m := m) (n := n) s x)
        =
      wavg (μ := unifVecList (dims := dims2)) (fun t : VecList dims2 =>
        chiTensorPairingDims2 (m := m) (n := n) s (rankOne dims2 t)) := by
    change wavg (μ := pushforward (μ := unifVecList (dims := dims2)) (rankOne dims2))
        (fun x : T2 => chiTensorPairingDims2 (m := m) (n := n) s x)
      =
      wavg (μ := unifVecList (dims := dims2)) (fun t : VecList dims2 =>
        chiTensorPairingDims2 (m := m) (n := n) s (rankOne dims2 t))
    exact wavg_pushforward (μ := unifVecList (dims := dims2)) (f := rankOne dims2)
      (g := fun x : T2 => chiTensorPairingDims2 (m := m) (n := n) s x)
  rw [hpush]
  -- Step 2: expand the `VecList [m,n]` average as iterated uniform averages over `u : Vec m`
  -- and `v : Vec n` (the `PUnit` factor is trivial).
  -- We write everything as a sum over `U × (V × PUnit)` to keep the shape explicit.
  have hsum :
      wavg (μ := unifVecList (dims := dims2)) (fun t : VecList dims2 =>
          chiTensorPairingDims2 (m := m) (n := n) s (rankOne dims2 t))
        =
      wavg (μ := unif (A := U)) (fun u : U =>
        wavg (μ := unif (A := V)) (fun v : V =>
          signF2 (bilinOfTensor (m := m) (n := n) s u v))) := by
    -- Unfold `wavg` and `unifVecList` at `dims2 = [m,n]`.
    unfold wavg
    -- `VecList [m,n]` is definitionally `U × (V × PUnit)`.
    change
      (∑ p : U × (V × PUnit),
          (unifVecList (dims := dims2) p : ℝ) *
            chiTensorPairingDims2 (m := m) (n := n) s (rankOne dims2 p))
        =
      (∑ u : U, (unif (A := U) u : ℝ) *
          ∑ v : V, (unif (A := V) v : ℝ) * signF2 (bilinOfTensor (m := m) (n := n) s u v))
    -- Collapse the `PUnit` sum and rewrite the character to a `signF2` of the dot-product pairing.
    -- Keep `tensorPairingDims` opaque (exclude `tensorPairingDims_apply`) so we can rewrite it later.
    simp [chiTensorPairingDims2, unifVecList, VecList, chi_eq_signF2,
      mul_assoc, mul_comm, Fintype.sum_prod_type, -tensorPairingDims_apply]
    -- Now rewrite the `signF2`-pairing term into `signF2 (bilinOfTensor ...)` pointwise.
    apply Fintype.sum_congr
    intro u
    -- Pull out the factor `unif U u` from the inner sum, then rewrite the pairing term.
    calc
      (∑ v : V, (unif (A := U) u : ℝ) * ((unif (A := V) v : ℝ) *
            signF2 (((tensorPairingDims dims2) s) (rankOne dims2 (u, (v, PUnit.unit))))))
          =
        (unif (A := U) u : ℝ) *
          ∑ v : V, (unif (A := V) v : ℝ) *
            signF2 (((tensorPairingDims dims2) s) (rankOne dims2 (u, (v, PUnit.unit)))) := by
          simpa [mul_assoc] using
            (Finset.mul_sum (s := (Finset.univ : Finset V))
              (f := fun v : V =>
                (unif (A := V) v : ℝ) *
                  signF2 (((tensorPairingDims dims2) s) (rankOne dims2 (u, (v, PUnit.unit)))))
              (a := (unif (A := U) u : ℝ))).symm
      _ =
        (unif (A := U) u : ℝ) *
          ∑ v : V, (unif (A := V) v : ℝ) * signF2 (bilinOfTensor (m := m) (n := n) s u v) := by
          have hrewrite :
              (∑ v : V, (unif (A := V) v : ℝ) *
                  signF2 (((tensorPairingDims dims2) s) (rankOne dims2 (u, (v, PUnit.unit)))))
                =
              ∑ v : V, (unif (A := V) v : ℝ) * signF2 (bilinOfTensor (m := m) (n := n) s u v) := by
            apply Fintype.sum_congr
            intro v
            have hsign :
                signF2 (((tensorPairingDims dims2) s) (rankOne dims2 (u, (v, PUnit.unit))))
                  =
                signF2 (bilinOfTensor (m := m) (n := n) s u v) := by
              simpa using
                (signF2_tensorPairingDims_rankOne_eq_bilinOfTensor
                  (m := m) (n := n) (s := s) (u := u) (v := v))
            rw [hsign]
          -- Substitute the rewritten inner sum.
          rw [hrewrite]
  -- Step 3: convert `wavg unif` to `avg` and recognize `bilinBias`.
  rw [hsum]
  unfold bilinBias chiBilin
  -- `wavg unif = avg` on both factors.
  simp [wavg_unif_eq_avg, Boolean.avg]

end

end

end UniqueGames.ConstantRegime
