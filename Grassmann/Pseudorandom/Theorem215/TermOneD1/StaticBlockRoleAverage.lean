import Grassmann.Pseudorandom.Theorem215.Reindexing.StaticTailSourceSupportBound
import Grassmann.Pseudorandom.Basis26.Migrated.SecondThirdCoeff
import Grassmann.Pseudorandom.Theorem215.TermOneD1.CommonAmbientSplitRowFactor

/-!
# Static, block and role averages of the Term₁ D1 row product

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), D1 case of Term₁ (the `termOneD1…` declarations).
Term₁ of the Cauchy–Schwarz bound (30) pairs `λ₁` (matrix `M₁`) with `λ₃` (`M₃`). The row
product `termOne_D1_commonAmbientRowProduct` (`avg_x F_idx(C₀ x)² · F_idx(C₂ x)²`, where `C₀`
and `C₂` are rows 0 and 2 of the common-ambient coefficient map, the coefficient maps of `M₁`
and `M₃`) is rewritten in successively finer value coordinates: as an outer average over the
static coordinates `termOneD1StaticIndex` (held fixed in §7) and an inner average over the live
coordinates `termOneD1LiveIndex` (the variables of the `K_s` expansions); then with the live
coordinates split into the `A,Y,Z` block (the `a, y, z` copies of the Lemma A.2 blocks) and the
`P,Q` block (`termOne_D1_commonAmbientStaticBlockAvg`); then with the live coordinates regrouped
as the Lemma 7.2 roles `shared × left × right` (`termOne_D1_commonAmbientStaticRoleAvg`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/--
The Term₁ D1 row product equals the average over static values `static` of the average over live
values `live` of `g₀(static, live)² · g₂(static, live)²`, where `g_s` is
`termOneD1CommonAmbientSplitRowFactor data F s`, the row-`s` zoom table in split coordinates.
-/
theorem MainTheorem.StaticDecomposition.termOne_D1_commonAmbientRowProduct_eq_staticLiveAvg
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.RoleReindexing.termOne_D1_commonAmbientRowProduct data F =
      Probability.avg
        (fun static : HVertex (termOneD1StaticIndex data) V =>
          Probability.avg
            (fun live : HVertex (termOneD1LiveIndex data) V =>
              (termOneD1CommonAmbientSplitRowFactor data F 0 static live) ^ 2 *
                (termOneD1CommonAmbientSplitRowFactor data F 2 static live) ^ 2)) := by
  classical
  let G : HVertex (termOneD1SplitIndex data) V → ℝ :=
    fun y =>
      (theorem213ZoomLevelTable F idx
            (tupleLinearMapAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
              (fun j => y (termOneReprSplit data j)))) ^
          2 *
        (theorem213ZoomLevelTable F idx
            (tupleLinearMapAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
              (fun j => y (termOneReprSplit data j)))) ^
          2
  calc
    MainTheorem.RoleReindexing.termOne_D1_commonAmbientRowProduct data F =
        Probability.avg (fun y : HVertex (termOneD1SplitIndex data) V => G y) := by
          unfold MainTheorem.RoleReindexing.termOne_D1_commonAmbientRowProduct
          rw [← avg_comp_equiv
            (Equiv.arrowCongr (termOneReprSplit data) (Equiv.refl V)) G]
          apply Probability.avg_eq_of_const
          intro y
          simp [G, Equiv.arrowCongr_apply]
    _ =
        Probability.avg
          (fun static : HVertex (termOneD1StaticIndex data) V =>
            Probability.avg
              (fun live : HVertex (termOneD1LiveIndex data) V =>
                (termOneD1CommonAmbientSplitRowFactor data F 0 static live) ^ 2 *
                  (termOneD1CommonAmbientSplitRowFactor data F 2 static live) ^ 2)) := by
          calc
            Probability.avg (fun y : HVertex (termOneD1SplitIndex data) V => G y)
                =
              Probability.avg
                (fun static : HVertex (termOneD1StaticIndex data) V =>
                  Probability.avg (fun live : HVertex (termOneD1LiveIndex data) V =>
                    G (Sum.elim static live))) := by
                    exact Fourier.NormalForm.avg_sumElim_eq_avg_avg (G := G)
            _ =
              Probability.avg
                (fun static : HVertex (termOneD1StaticIndex data) V =>
                  Probability.avg
                    (fun live : HVertex (termOneD1LiveIndex data) V =>
                      (termOneD1CommonAmbientSplitRowFactor data F 0 static live) ^ 2 *
                        (termOneD1CommonAmbientSplitRowFactor data F 2 static live) ^ 2)) := by
                    apply Probability.avg_eq_of_const
                    intro static
                    apply Probability.avg_eq_of_const
                    intro live
                    rfl

open Boolean
/--
The Term₁ D1 row product in block coordinates: the average over static values and over the
`A,Y,Z` and `P,Q` block assignments of the product of the squared row-0 and row-2 factors
`termOneD1CommonAmbientSplitRowFactorBlocks`.
-/
@[irreducible]
noncomputable def MainTheorem.StaticDecomposition.termOne_D1_commonAmbientStaticBlockAvg
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] (F : HVertex (Fin l) V → ℝ) : ℝ :=
  Probability.avg
    (fun static : HVertex (termOneD1StaticIndex data) V =>
      Probability.avg (fun ayz : termOneD1AYZAssignment data V =>
        Probability.avg (fun pq : termOneD1PQAssignment data V =>
          (termOneD1CommonAmbientSplitRowFactorBlocks data F 0 static ayz pq) ^ 2 *
            (termOneD1CommonAmbientSplitRowFactorBlocks data F 2 static ayz pq) ^ 2)))

open Boolean
/--
The Term₁ D1 row product equals its block-coordinate form
`termOne_D1_commonAmbientStaticBlockAvg`: after the static/live split, the live assignment is
split into its `A,Y,Z` and `P,Q` blocks.
-/
theorem MainTheorem.StaticDecomposition.termOne_D1_commonAmbientRowProduct_eq_staticBlockAvg
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.RoleReindexing.termOne_D1_commonAmbientRowProduct data F =
      MainTheorem.StaticDecomposition.termOne_D1_commonAmbientStaticBlockAvg data F := by
  classical
  rw [MainTheorem.StaticDecomposition.termOne_D1_commonAmbientRowProduct_eq_staticLiveAvg data F]
  unfold MainTheorem.StaticDecomposition.termOne_D1_commonAmbientStaticBlockAvg
  apply Probability.avg_eq_of_const
  intro static
  let blockProduct : termOneD1AYZAssignment data V → termOneD1PQAssignment data V → ℝ :=
    fun ayz pq =>
      (termOneD1CommonAmbientSplitRowFactorBlocks data F 0 static ayz pq) ^ 2 *
        (termOneD1CommonAmbientSplitRowFactorBlocks data F 2 static ayz pq) ^ 2
  calc
    Probability.avg
        (fun live : HVertex (termOneD1LiveIndex data) V =>
          (termOneD1CommonAmbientSplitRowFactor data F 0 static live) ^ 2 *
            (termOneD1CommonAmbientSplitRowFactor data F 2 static live) ^ 2)
        =
          Probability.avg
            (fun live : HVertex (termOneD1LiveIndex data) V =>
              let blocks := termOneD1LiveBlockEquiv data V live
              blockProduct blocks.1 blocks.2) := by
            apply Probability.avg_eq_of_const
            intro live
            simp [blockProduct, termOneD1CommonAmbientSplitRowFactorBlocks]
    _ =
      Probability.avg (fun ayz : termOneD1AYZAssignment data V =>
        Probability.avg (fun pq : termOneD1PQAssignment data V =>
          blockProduct ayz pq)) := by
        exact avg_termOneD1LiveBlockEquiv_eq_avg_avg data blockProduct

open Boolean
/--
The Term₁ D1 row product in role coordinates: the average over static values and over
`shared × left × right` of the product of the squared row-0 and row-2 block factors, where
`shared = (W,Y,D)` and `left = (Q,N,P,T)` are the M₁ role blocks, `right` is the remaining live
coordinates, and the blocks are recovered by `termOneD1LiveRoleEquiv`.
-/
@[irreducible]
noncomputable def MainTheorem.StaticDecomposition.termOne_D1_commonAmbientStaticRoleAvg
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] (F : HVertex (Fin l) V → ℝ) : ℝ :=
  Probability.avg
    (fun static : HVertex (termOneD1StaticIndex data) V =>
      Probability.avg
        (fun shared :
            Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma2 data.HN.carriers.d0Right =>
          Probability.avg
            (fun left :
                Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
                  data.HN.carriers.delta1 data.HN.carriers.phi5
                  data.HN.carriers.phi6 =>
              Probability.avg (fun right : TermOneD1LiveRightAssignment data V =>
                let blocks := (termOneD1LiveRoleEquiv data V).symm (shared, left, right)
                (termOneD1CommonAmbientSplitRowFactorBlocks data F 0 static
                    blocks.1 blocks.2) ^ 2 *
                  (termOneD1CommonAmbientSplitRowFactorBlocks data F 2 static
                    blocks.1 blocks.2) ^ 2))))

open Boolean
/--
The block average `termOne_D1_commonAmbientStaticBlockAvg` equals the role average
`termOne_D1_commonAmbientStaticRoleAvg`, by reindexing the live average along the equivalence
`termOneD1LiveRoleEquiv` between `A,Y,Z`/`P,Q` assignments and `shared/left/right` assignments.
-/
theorem MainTheorem.StaticDecomposition.termOne_D1_commonAmbientStaticBlockAvg_eq_staticRoleAvg
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [Nonempty V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.StaticDecomposition.termOne_D1_commonAmbientStaticBlockAvg data F =
      MainTheorem.StaticDecomposition.termOne_D1_commonAmbientStaticRoleAvg data F := by
  classical
  unfold MainTheorem.StaticDecomposition.termOne_D1_commonAmbientStaticBlockAvg
  unfold MainTheorem.StaticDecomposition.termOne_D1_commonAmbientStaticRoleAvg
  apply Probability.avg_eq_of_const
  intro static
  let e := termOneD1LiveRoleEquiv data V
  let rowProduct :
      termOneD1AYZAssignment data V → termOneD1PQAssignment data V → ℝ :=
    fun ayz pq =>
      (termOneD1CommonAmbientSplitRowFactorBlocks data F 0 static ayz pq) ^ 2 *
        (termOneD1CommonAmbientSplitRowFactorBlocks data F 2 static ayz pq) ^ 2
  let roleProduct :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right →
        Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
          data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6 →
          TermOneD1LiveRightAssignment data V → ℝ :=
    fun shared left right =>
      let blocks := e.symm (shared, left, right)
      rowProduct blocks.1 blocks.2
  calc
    Probability.avg (fun ayz : termOneD1AYZAssignment data V =>
        Probability.avg (fun pq : termOneD1PQAssignment data V => rowProduct ayz pq))
        =
      Probability.avg (fun ayz : termOneD1AYZAssignment data V =>
        Probability.avg (fun pq : termOneD1PQAssignment data V =>
          let roles := e (ayz, pq)
          roleProduct roles.1 roles.2.1 roles.2.2)) := by
          apply Probability.avg_eq_of_const
          intro ayz
          apply Probability.avg_eq_of_const
          intro pq
          simp [roleProduct, rowProduct, e]
    _ =
      Probability.avg
        (fun shared :
            Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma2 data.HN.carriers.d0Right =>
          Probability.avg
            (fun left :
                Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
                  data.HN.carriers.delta1 data.HN.carriers.phi5
                  data.HN.carriers.phi6 =>
              Probability.avg
                (fun right : TermOneD1LiveRightAssignment data V =>
                  roleProduct shared left right))) := by
          exact avg_termOneD1LiveRoleEquiv_eq_avg_avg_avg data roleProduct
    _ =
      Probability.avg
        (fun shared :
            Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma2 data.HN.carriers.d0Right =>
          Probability.avg
            (fun left :
                Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
                  data.HN.carriers.delta1 data.HN.carriers.phi5
                  data.HN.carriers.phi6 =>
              Probability.avg (fun right : TermOneD1LiveRightAssignment data V =>
                let blocks := e.symm (shared, left, right)
                (termOneD1CommonAmbientSplitRowFactorBlocks data F 0 static
                    blocks.1 blocks.2) ^ 2 *
                  (termOneD1CommonAmbientSplitRowFactorBlocks data F 2 static
                    blocks.1 blocks.2) ^ 2))) := by
          rfl

end Grassmann.Pseudorandom
