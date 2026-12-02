import Invariance.Mossel.LongCode.ProjectionBlock.Source
import Invariance.Mossel.LongCode.PaddedProjection.ProductOverlap
import Invariance.Mossel.LongCode.BlockOneEnsemble

/-!
# The product law for the one-coordinate projection block

The `N`-fold tensor prefix of the one-coordinate noisy pair `projectionBlockJointMass q 1 ρ` is the
long-code noise kernel `UniqueGames.longCodeKernel` on `Fin (N+1) → ZMod q`: its weight is
`(1/q)^(N+1) · longCodeKernel ρ y x` (`pairTensorPrefixMass_projectionBlockJointMass_one_weight`),
and pair averages against it are the long-code noise inner products `⟨g, T_ρ f⟩`
(`pairAvg_pairTensorPrefixMass_projectionBlockJointMass_one`). Its left marginal is uniform. These
facts are used in `UniqueGames.RichGames.MISTSource` to apply Mossel's MIST theorem in Section 5.2
of Braverman–Khot–Minzer, *On Rich 2-to-1 Games* (ECCC TR19-141).

The proof starts from
`Invariance.Mossel.FiniteProbabilityMass.pairTensorPrefixMass_weight_eq_finprod`, which writes the
tensor-prefix weight as a product of one-coordinate weights.

The block size is `1`, so a left tensor coordinate is a `LongCodePoint q 1`, a one-entry vector;
the flattening to a long-code point is
`fun i => (nonemptyTensorPowerFinEquiv (LongCodePoint q 1) N z.1 i) 0` (`blockOneLeftEquiv`).
-/

namespace Invariance.Mossel

open UniqueGames
open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

/-- The block-size-one projection joint weight is one noise-kernel coordinate. -/
theorem projectionBlockJointMass_one_weight
    (q : ℕ) [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (x : LongCodePoint q 1) (y : LongCodeValue q) :
    (projectionBlockJointMass q 1 ρ hρ).weight (x, y)
      = ((1 : ℝ) / q) * longCodeCoordKernel (q := q) ρ y (x 0) := by
  show ((1 : ℝ) / q) *
      longCodeKernel (q := q) (R := 1) ρ
        (longCodeConstPoint (q := q) (R := 1) y) x
    = ((1 : ℝ) / q) * longCodeCoordKernel (q := q) ρ y (x 0)
  refine congrArg _ ?_
  unfold longCodeKernel
  rw [Fin.prod_univ_one]
  rfl

/--
The product law (weight form).  The `N`-fold tensor prefix of the
block-size-one projection joint law has weight `(1/q)^(N+1)` times the long-code
noise kernel on `Fin (N+1)` coordinates.
-/
theorem pairTensorPrefixMass_projectionBlockJointMass_one_weight
    (q N : ℕ) [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (z : NonemptyTensorPowerType (LongCodePoint q 1) N ×
      NonemptyTensorPowerType (LongCodeValue q) N) :
    (pairTensorPrefixMass
        (fun _ : ℕ => projectionBlockJointMass q 1 ρ hρ) N).weight z
      = ((1 : ℝ) / q) ^ (N + 1) *
          longCodeKernel (q := q) (R := N + 1) ρ
            (nonemptyTensorPowerFinEquiv (LongCodeValue q) N z.2)
            (fun i : Fin (N + 1) =>
              (nonemptyTensorPowerFinEquiv (LongCodePoint q 1) N z.1 i) 0) := by
  classical
  rw [pairTensorPrefixMass_weight_eq_finprod
    (fun _ : ℕ => projectionBlockJointMass q 1 ρ hρ) z]
  have hfac : ∀ i : Fin (N + 1),
      (projectionBlockJointMass q 1 ρ hρ).weight
          ((nonemptyTensorPowerFinEquiv (LongCodePoint q 1) N z.1 i),
            (nonemptyTensorPowerFinEquiv (LongCodeValue q) N z.2 i))
        = ((1 : ℝ) / q) *
            longCodeCoordKernel (q := q) ρ
              (nonemptyTensorPowerFinEquiv (LongCodeValue q) N z.2 i)
              ((nonemptyTensorPowerFinEquiv (LongCodePoint q 1) N z.1 i) 0) := by
    intro i
    exact projectionBlockJointMass_one_weight q hρ _ _
  calc
    (∏ i : Fin (N + 1),
        (projectionBlockJointMass q 1 ρ hρ).weight
          ((nonemptyTensorPowerFinEquiv (LongCodePoint q 1) N z.1 i),
            (nonemptyTensorPowerFinEquiv (LongCodeValue q) N z.2 i)))
        =
      ∏ i : Fin (N + 1),
        ((1 : ℝ) / q) *
          longCodeCoordKernel (q := q) ρ
            (nonemptyTensorPowerFinEquiv (LongCodeValue q) N z.2 i)
            ((nonemptyTensorPowerFinEquiv (LongCodePoint q 1) N z.1 i) 0) :=
      Finset.prod_congr rfl fun i _ => hfac i
    _ = ((1 : ℝ) / q) ^ (N + 1) *
          ∏ i : Fin (N + 1),
            longCodeCoordKernel (q := q) ρ
              (nonemptyTensorPowerFinEquiv (LongCodeValue q) N z.2 i)
              ((nonemptyTensorPowerFinEquiv (LongCodePoint q 1) N z.1 i) 0) := by
        rw [Finset.prod_mul_distrib]
        simp
    _ = ((1 : ℝ) / q) ^ (N + 1) *
          longCodeKernel (q := q) (R := N + 1) ρ
            (nonemptyTensorPowerFinEquiv (LongCodeValue q) N z.2)
            (fun i : Fin (N + 1) =>
              (nonemptyTensorPowerFinEquiv (LongCodePoint q 1) N z.1 i) 0) := rfl

/--
Flattening the left endpoint: an `N`-fold tensor power of one-entry long-code
points is a long-code point on `Fin (N+1)`.
-/
def blockOneLeftEquiv (q N : ℕ) [NeZero q] :
    NonemptyTensorPowerType (LongCodePoint q 1) N ≃ LongCodePoint q (N + 1) :=
  (nonemptyTensorPowerFinEquiv (LongCodePoint q 1) N).trans
    (Equiv.piCongrRight fun _ : Fin (N + 1) =>
      piFinOneEquiv (fun _ : Fin 1 => ZMod q))

@[simp]
theorem blockOneLeftEquiv_apply (q N : ℕ) [NeZero q]
    (z : NonemptyTensorPowerType (LongCodePoint q 1) N) (i : Fin (N + 1)) :
    blockOneLeftEquiv q N z i =
      (nonemptyTensorPowerFinEquiv (LongCodePoint q 1) N z i) 0 := rfl

theorem card_longCodePoint_pow (q N : ℕ) [NeZero q] :
    ((1 : ℝ) / q) ^ (N + 1)
      = ((Fintype.card (LongCodePoint q (N + 1)) : ℝ))⁻¹ := by
  have hcard : Fintype.card (LongCodePoint q (N + 1)) = q ^ (N + 1) := by
    simpa only [Fintype.card_fin, ZMod.card] using
      (Fintype.card_fun (α := Fin (N + 1)) (β := ZMod q))
  rw [hcard]
  push_cast
  rw [div_pow, one_pow, one_div]

/--
The product law.  Averaging a pair of functions against the `N`-fold tensor
prefix of the block-size-one projection joint law is the long-code noise inner
product `⟨g, T_ρ f⟩` on `(Fin (N+1) → ZMod q)`.
-/
theorem pairAvg_pairTensorPrefixMass_projectionBlockJointMass_one
    (q N : ℕ) [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (F : NonemptyTensorPowerType (LongCodePoint q 1) N → ℝ)
    (G : NonemptyTensorPowerType (LongCodeValue q) N → ℝ) :
    pairAvg (pairTensorPrefixMass
        (fun _ : ℕ => projectionBlockJointMass q 1 ρ hρ) N) F G
      =
    longCodeInner (q := q) (R := N + 1)
      (fun y : LongCodePoint q (N + 1) =>
        G ((nonemptyTensorPowerFinEquiv (LongCodeValue q) N).symm y))
      (longCodeNoise (q := q) (R := N + 1) ρ
        (fun x : LongCodePoint q (N + 1) => F ((blockOneLeftEquiv q N).symm x))) := by
  classical
  set c : ℝ := ((1 : ℝ) / q) ^ (N + 1) with hc
  set L := blockOneLeftEquiv q N with hL
  set eY := nonemptyTensorPowerFinEquiv (LongCodeValue q) N with heY
  set Fflat : LongCodePoint q (N + 1) → ℝ := fun x => F (L.symm x) with hFflat
  set Gflat : LongCodePoint q (N + 1) → ℝ := fun y => G (eY.symm y) with hGflat
  have hc' : c = ((Fintype.card (LongCodePoint q (N + 1)) : ℝ))⁻¹ := by
    rw [hc]; exact card_longCodePoint_pow q N
  have hw : ∀ (z1 : NonemptyTensorPowerType (LongCodePoint q 1) N)
      (z2 : NonemptyTensorPowerType (LongCodeValue q) N),
      (pairTensorPrefixMass
          (fun _ : ℕ => projectionBlockJointMass q 1 ρ hρ) N).weight (z1, z2)
        = c * longCodeKernel (q := q) (R := N + 1) ρ (eY z2) (L z1) :=
    fun z1 z2 =>
      pairTensorPrefixMass_projectionBlockJointMass_one_weight q N hρ (z1, z2)
  -- left-hand side as an explicit double sum over flattened points
  have hLHS :
      pairAvg (pairTensorPrefixMass
          (fun _ : ℕ => projectionBlockJointMass q 1 ρ hρ) N) F G
        =
      ∑ u : LongCodePoint q (N + 1), ∑ v : LongCodePoint q (N + 1),
        (c * longCodeKernel (q := q) (R := N + 1) ρ v u) * (Fflat u * Gflat v) := by
    have hstep1 :
        pairAvg (pairTensorPrefixMass
            (fun _ : ℕ => projectionBlockJointMass q 1 ρ hρ) N) F G
          =
        ∑ z1 : NonemptyTensorPowerType (LongCodePoint q 1) N,
          ∑ z2 : NonemptyTensorPowerType (LongCodeValue q) N,
            (c * longCodeKernel (q := q) (R := N + 1) ρ (eY z2) (L z1)) *
              (F z1 * G z2) := by
      unfold pairAvg FiniteProbabilityMass.avg
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun z1 _ =>
        Finset.sum_congr rfl fun z2 _ => by rw [hw z1 z2]
    rw [hstep1]
    rw [← L.symm.sum_comp
      (fun z1 : NonemptyTensorPowerType (LongCodePoint q 1) N =>
        ∑ z2 : NonemptyTensorPowerType (LongCodeValue q) N,
          (c * longCodeKernel (q := q) (R := N + 1) ρ (eY z2) (L z1)) *
            (F z1 * G z2))]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← eY.symm.sum_comp
      (fun z2 : NonemptyTensorPowerType (LongCodeValue q) N =>
        (c * longCodeKernel (q := q) (R := N + 1) ρ (eY z2) (L (L.symm u))) *
          (F (L.symm u) * G z2))]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  -- right-hand side as the same double sum
  have hRHS :
      longCodeInner (q := q) (R := N + 1) Gflat
          (longCodeNoise (q := q) (R := N + 1) ρ Fflat)
        =
      ∑ v : LongCodePoint q (N + 1), ∑ u : LongCodePoint q (N + 1),
        (c * longCodeKernel (q := q) (R := N + 1) ρ v u) * (Fflat u * Gflat v) := by
    have hunfold :
        longCodeInner (q := q) (R := N + 1) Gflat
            (longCodeNoise (q := q) (R := N + 1) ρ Fflat)
          =
        (∑ v : LongCodePoint q (N + 1),
            Gflat v *
              ∑ u : LongCodePoint q (N + 1),
                longCodeKernel (q := q) (R := N + 1) ρ v u * Fflat u) /
          (Fintype.card (LongCodePoint q (N + 1)) : ℝ) := rfl
    rw [hunfold, div_eq_inv_mul, ← hc', Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← mul_assoc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [hLHS, hRHS, Finset.sum_comm]

/-! ## The left marginal is the uniform one-entry block law -/

theorem longCodeCoordKernel_symm {q : ℕ} [NeZero q] (ρ : ℝ)
    (x y : LongCodeValue q) :
    longCodeCoordKernel (q := q) ρ x y = longCodeCoordKernel (q := q) ρ y x := by
  unfold longCodeCoordKernel
  by_cases h : y = x
  · subst h
    rfl
  · rw [ite_eq_right h, ite_eq_right (fun hc : x = y => h hc.symm)]

/--
The left marginal of the block-size-one projection joint law is the uniform law
on `LongCodePoint q 1`, i.e. exactly the law carried by
`longCodeBlockOneRealCompleteFourierEnsemble`.
-/
theorem marginalLeft_projectionBlockJointMass_one_weight
    (q : ℕ) [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (x : LongCodePoint q 1) :
    (marginalLeft (projectionBlockJointMass q 1 ρ hρ)).weight x
      = (longCodeBlockOneUniformMass q).weight x := by
  classical
  have hq_ne : (q : ℝ) ≠ 0 := by
    have : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_neZero q
    exact ne_of_gt this
  have hweight :
      (marginalLeft (projectionBlockJointMass q 1 ρ hρ)).weight x
        = ∑ y : LongCodeValue q,
            ((1 : ℝ) / q) * longCodeCoordKernel (q := q) ρ y (x 0) :=
    Finset.sum_congr rfl fun y _ => projectionBlockJointMass_one_weight q hρ x y
  have hsum :
      (∑ y : LongCodeValue q, longCodeCoordKernel (q := q) ρ y (x 0)) = 1 := by
    have hfun :
        (fun y : LongCodeValue q => longCodeCoordKernel (q := q) ρ y (x 0))
          = fun y : LongCodeValue q => longCodeCoordKernel (q := q) ρ (x 0) y :=
      funext fun y => longCodeCoordKernel_symm ρ y (x 0)
    rw [hfun]
    exact sum_longCodeCoordKernel_eq_one (q := q) ρ (x 0)
  rw [hweight, ← Finset.mul_sum, hsum, mul_one,
    longCodeBlockOneUniformMass_weight]
  simp [ZMod.card]

end FiniteProbabilityMass

end

end Invariance.Mossel
