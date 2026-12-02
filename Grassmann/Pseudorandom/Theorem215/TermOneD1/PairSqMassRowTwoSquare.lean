import Grassmann.Pseudorandom.Theorem215.Reindexing.StaticTailSourceSupportBound
import Grassmann.Pseudorandom.Basis26.Migrated.SecondThirdCoeff

/-!
# Row product and row-2 square for the D1 case of Term₁

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), D1 case of Term₁. The file proves that the signed
row-fiber product equals the row product `avg_x F_idx(M₀ x)² · F_idx(M₂ x)²`
(`termOne_D1_commonAmbientRowProduct`), which is the `(0,2)` common-ambient pair-square mass; it
proves the averaging identity for a product `lam(left, shared) · psi(shared, right)` over
`Shared × Left × Right`; and it defines the row-2 square `termOne_D1_rowTwoSq`, whose average is
the average of the squared zoom table.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean

universe v

/--
The Term₁ D1 row product `termOne_D1_commonAmbientRowProduct` equals the `(0,2)` common-ambient
pair-square mass `commonAmbientPairSqMass F idx (termOneCreprFin data) 0 2`.
-/
theorem MainTheorem.StaticDecomposition.termOne_D1_commonAmbientRowProduct_eq_pairSqMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.RoleReindexing.termOne_D1_commonAmbientRowProduct data F =
      MainTheorem.Boundary.commonAmbientPairSqMass F idx (termOneCreprFin data) 0 2 := by
  unfold MainTheorem.RoleReindexing.termOne_D1_commonAmbientRowProduct
  unfold MainTheorem.Boundary.commonAmbientPairSqMass CommonAmbient.Factor.commonAmbientFactor
  apply Probability.avg_eq_of_const
  intro x
  simp [MainTheorem.Boundary.commonAmbientCoeffMap]
  ring

open Boolean
/--
The signed Term₁ D1 row-fiber product (the sum over common-ambient frequencies of the row-0
first/third fiber times the row-2 companion fiber) equals the row product
`termOne_D1_commonAmbientRowProduct`. Each fiber is the Fourier coefficient of a squared row
pullback (`termOne_D1_firstFiber_eq_rowZeroPullbackSqCoeff`,
`termOne_D1_companionFiber_eq_rowTwoPullbackSqCoeff`), and Parseval turns the sum of products
of coefficients into the average of the product.
-/
theorem MainTheorem.StaticDecomposition.termOne_D1_rowFiberProduct_eq_commonAmbientRowProduct
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ) :
    (∑ freq : Fin (Fintype.card data.form18BasisIndex) → V,
        (∑ x : termOneD1FirstPairIndex data V,
          termOneD1FirstPairCoeff data B F x *
            (if termOneD1FirstPairRowFreq data x = freq then
              (1 : ℝ) else 0)) *
          ∑ y : termOneD1CompanionPairIndex idx V,
            termOneD1CompanionPairCoeff B F y *
              (if termOneD1CompanionPairRowFreq data y = freq then
                (1 : ℝ) else 0)) =
      MainTheorem.RoleReindexing.termOne_D1_commonAmbientRowProduct data F := by
  classical
  simp_rw [MainTheorem.FrequencyFilters.termOne_D1_firstFiber_eq_rowZeroPullbackSqCoeff
    data B hB F]
  simp_rw [MainTheorem.FrequencyFilters.termOne_D1_companionFiber_eq_rowTwoPullbackSqCoeff
    data B hB F]
  rw [sum_fourierCoeff_mul_eq_avg_mul B hB]
  unfold MainTheorem.RoleReindexing.termOne_D1_commonAmbientRowProduct
  apply Probability.avg_eq_of_const
  intro x
  ring

open Fourier.NormalForm in
/--
On `Shared × Left × Right` with all three types finite and nonempty, the average of
`lam(left, shared) · psi(shared, right)` is the average over `shared` of the product of the
averages of `lam(·, shared)` and `psi(shared, ·)`. This is the step of Lemma 7.2 that pushes the
expectations inside.
-/
theorem MainTheorem.StaticDecomposition.sharedLeftRightProduct_avg_eq_shared_avg_mul_avg
    {Left Shared Right : Type*}
    [Fintype Left] [Fintype Shared] [Fintype Right]
    [Nonempty Left] [Nonempty Shared] [Nonempty Right]
    (lam : Left → Shared → ℝ) (psi : Shared → Right → ℝ) :
    Probability.avg
        (fun x : Shared × Left × Right =>
          lam x.2.1 x.1 * psi x.1 x.2.2) =
      Probability.avg
        (fun shared : Shared =>
          Probability.avg (fun left : Left => lam left shared) *
            Probability.avg (fun right : Right => psi shared right)) := by
  classical
  rw [Appendix.sharedProduct_avg_eq_avg_avg_avg (lam := lam) (psi := psi)]
  apply Probability.avg_eq_of_const
  intro shared
  calc
    Probability.avg
        (fun right : Right =>
          Probability.avg (fun left : Left => lam left shared * psi shared right))
        =
      Probability.avg
        (fun right : Right =>
          Probability.avg (fun left : Left => lam left shared) * psi shared right) := by
          apply Probability.avg_eq_of_const
          intro right
          rw [avg_mul_right]
    _ =
      Probability.avg (fun left : Left => lam left shared) *
        Probability.avg (fun right : Right => psi shared right) := by
          rw [Probability.avg_mul_left]

open Boolean
/-- The row-2 square `x ↦ F_idx(M₂ x)²` on the common ambient space, where `F_idx` is the zoom
table and `M₂` the row-2 map `termOneCreprFin data 2`. -/
noncomputable def MainTheorem.StaticDecomposition.termOne_D1_rowTwoSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (F : HVertex (Fin l) V → ℝ)
    (right : HVertex (Fin (Fintype.card data.form18BasisIndex)) V) : ℝ :=
  (theorem213ZoomLevelTable F idx
    (tupleLinearMapAction
      ((termOneCreprFin data 2 :
          FullRowRankMap (Fin idx.1) (Fin (Fintype.card data.form18BasisIndex))) :
        (Fin idx.1 → F2) →ₗ[F2]
          (Fin (Fintype.card data.form18BasisIndex) → F2)) right)) ^ 2

open Boolean
/-- The average of `termOne_D1_rowTwoSq` is the average of the squared zoom table. -/
theorem MainTheorem.StaticDecomposition.termOne_D1_rowTwoSq_avg_eq_zoomAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] (F : HVertex (Fin l) V → ℝ) :
    Probability.avg
        (fun right : HVertex (Fin (Fintype.card data.form18BasisIndex)) V =>
          MainTheorem.StaticDecomposition.termOne_D1_rowTwoSq data F right) =
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
  unfold MainTheorem.StaticDecomposition.termOne_D1_rowTwoSq
  exact MainTheorem.Boundary.termOneCreprFin_avgSq_eq_zoomAvgSq data F 2

end Grassmann.Pseudorandom
