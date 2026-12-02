import PCP.DHK.HadLintest.PlaneAgreement

/-!
# Inverse theorem for the plane-vs-point test from BLR estimates

This file derives the inverse theorem for the plane-vs-point linearity test of Moshkovitz–Raz
(MR), in the form `LinTestInverseBLRContract` with loss `2 / |F|`, from two BLR inequalities taken
as hypotheses (`BLRLinearityBounds`):

* local lower bound: `Lin(f|plane)³ ≤ BLR(f|plane)` on every sampled plane;
* global upper bound: `BLR(f) ≤ Lin(f)`.

Here `Lin` is the best agreement with a linear function and `BLR` the acceptance probability of
the additive Blum–Luby–Rubinfeld check. Conditioning on the sampled plane, cubic Jensen
(`PCP.DHK.HadLintest.PlaneAgreement`) and the comparison of plane BLR pairs with global BLR
pairs, which loses `2 / |F|` for singular `2 × 2` parameter matrices, give the result.
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace HadLintest
open Probability

variable {F : Type*} {m : ℕ} [Field F] [Fintype F] [DecidableEq F]

/-- The probability, over uniform `x, y ∈ F^m`, that `f x + f y = f (x + y)`. -/
def globalBLRAcceptProb (f : HadAmbient F m → F) : ℝ :=
  eventProb (fun xy : HadAmbient F m × HadAmbient F m =>
    f xy.1 + f xy.2 = f (xy.1 + xy.2))

/-- The probability, over uniform plane parameters `u, v`, that the restriction of `f` to the
plane spanned by `z` and `y` passes the additive BLR check at `u`, `v`. -/
def planeBLRAcceptProb
    (f : HadAmbient F m → F) (z y : HadAmbient F m) : ℝ :=
  eventProb (fun uv : HadPlaneParam F × HadPlaneParam F =>
    planeBLRAdditiveAccepts f z y uv.1 uv.2)

omit [DecidableEq F] in
theorem planeBLRPairEventProb_eq_avg_planeBLRAcceptProb
    (f : HadAmbient F m → F) :
    planeBLRPairEventProb (F := F) (m := m)
        (fun xy : HadAmbient F m × HadAmbient F m =>
          f xy.1 + f xy.2 = f (xy.1 + xy.2)) =
      Probability.avg (fun zy : HadAmbient F m × HadAmbient F m =>
        planeBLRAcceptProb f zy.1 zy.2) := by
  unfold planeBLRPairEventProb planeBLRAcceptProb planeBLRAdditiveAccepts
  rw [eventProb_prod_eq_avg_left
    (A := HadPlaneParam F × HadPlaneParam F)
    (B := HadAmbient F m × HadAmbient F m)]
  apply Probability.avg_eq_of_const
  intro zy
  apply congrArg eventProb
  funext uv
  apply propext
  simp [planePairMap, map_add]

omit [DecidableEq F] in
theorem planeBLRAcceptProb_eq_planeBLRPairEventProb
    (f : HadAmbient F m → F) :
    Probability.avg (fun zy : HadAmbient F m × HadAmbient F m =>
        planeBLRAcceptProb f zy.1 zy.2) =
      planeBLRPairEventProb (F := F) (m := m)
        (fun xy : HadAmbient F m × HadAmbient F m =>
          f xy.1 + f xy.2 = f (xy.1 + xy.2)) :=
  (planeBLRPairEventProb_eq_avg_planeBLRAcceptProb f).symm

/--
The average over planes of the plane BLR acceptance is at most the global BLR acceptance plus
`2 / |F|`, the loss from singular `2 × 2` parameter matrices.
-/
theorem avg_planeBLRAcceptProb_le_globalBLR_add_two_div_card
    (f : HadAmbient F m → F) :
    Probability.avg (fun zy : HadAmbient F m × HadAmbient F m =>
        planeBLRAcceptProb f zy.1 zy.2) ≤
      globalBLRAcceptProb f + 2 / (Fintype.card F : ℝ) := by
  rw [planeBLRAcceptProb_eq_planeBLRPairEventProb, globalBLRAcceptProb]
  exact planeBLRPairEventProb_le_global_add_two_div_card
    (F := F) (m := m)
    (fun xy : HadAmbient F m × HadAmbient F m =>
      f xy.1 + f xy.2 = f (xy.1 + xy.2))

/--
If every plane restriction satisfies `Lin³ ≤ BLR`, the cube of the plane-vs-point acceptance
probability is at most the global BLR acceptance plus `2 / |F|`.
-/
theorem linTestAcceptProb_cube_le_globalBLR_add_two_div_card
    [Nonempty (HadAmbient F m)]
    (f : HadAmbient F m → F) (A : LinTestOracle F m)
    (hlocal :
      ∀ z y : HadAmbient F m,
        planeBestLinearAgreement f z y ^ (3 : ℕ) ≤ planeBLRAcceptProb f z y) :
    linTestAcceptProb f A ^ (3 : ℕ) ≤
      globalBLRAcceptProb f + 2 / (Fintype.card F : ℝ) := by
  have hcube := linTestAcceptProb_cube_le_avg_planeBestLinearAgreement_cube f A
  have hlocal_avg :
      Probability.avg (fun zy : HadAmbient F m × HadAmbient F m =>
          planeBestLinearAgreement f zy.1 zy.2 ^ (3 : ℕ)) ≤
        Probability.avg (fun zy : HadAmbient F m × HadAmbient F m =>
          planeBLRAcceptProb f zy.1 zy.2) :=
    Probability.avg_le_avg' fun zy => hlocal zy.1 zy.2
  exact hcube.trans
    (hlocal_avg.trans (avg_planeBLRAcceptProb_le_globalBLR_add_two_div_card f))

/--
If every plane restriction of `f` satisfies `Lin³ ≤ BLR` and some linear map `L` has agreement
with `f` at least the global BLR acceptance of `f`, then some linear map agrees with `f` on at
least a `p³ - 2 / |F|` fraction of points, where `p` is the acceptance probability with oracle
`A`.
-/
theorem exists_linear_of_linTestAcceptProb_cube_sub_two_div_card_le
    [Nonempty (HadAmbient F m)]
    (f : HadAmbient F m → F) (A : LinTestOracle F m)
    (hlocal :
      ∀ z y : HadAmbient F m,
        planeBestLinearAgreement f z y ^ (3 : ℕ) ≤ planeBLRAcceptProb f z y)
    (hglobal :
      ∃ L : HadAmbient F m →ₗ[F] F,
        globalBLRAcceptProb f ≤ linearAgreementProb f L) :
    ∃ L : HadAmbient F m →ₗ[F] F,
      linTestAcceptProb f A ^ (3 : ℕ) - 2 / (Fintype.card F : ℝ) ≤
        linearAgreementProb f L := by
  rcases hglobal with ⟨L, hL⟩
  refine ⟨L, ?_⟩
  have hcube :=
    linTestAcceptProb_cube_le_globalBLR_add_two_div_card
      (F := F) (m := m) f A hlocal
  linarith

/-- The two BLR inequalities for every word `f` on `F^m`: the local lower bound
`Lin(f|plane)³ ≤ BLR(f|plane)` on every plane, and a linear map whose agreement with `f` is at
least the global BLR acceptance of `f`.

The local lower bound fails for a constant nonzero word, whose plane BLR acceptance is `0` while
its best linear agreement is positive, so this structure is uninhabited.
`FoldedBLRLinearityBounds` asks for both inequalities only for homogeneous words. -/
structure BLRLinearityBounds (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) where
  local_lower :
    ∀ f : HadAmbient F m → F,
      ∀ z y : HadAmbient F m,
        planeBestLinearAgreement f z y ^ (3 : ℕ) ≤ planeBLRAcceptProb f z y
  global_upper :
    ∀ f : HadAmbient F m → F,
      ∃ L : HadAmbient F m →ₗ[F] F,
        globalBLRAcceptProb f ≤ linearAgreementProb f L

/--
`LinTestInverseBLRContract` with loss `2 / |F|`, from the two BLR inequalities.
-/
def linTestInverseBLRContractOfBLRLinearityBounds
    [Nonempty (HadAmbient F m)]
    (B : BLRLinearityBounds F m) :
    LinTestInverseBLRContract F m where
  loss := 2 / (Fintype.card F : ℝ)
  exists_linear := by
    intro f A
    exact exists_linear_of_linTestAcceptProb_cube_sub_two_div_card_le
      (F := F) (m := m) f A (B.local_lower f) (B.global_upper f)

end HadLintest

end

end PCP.DHK
