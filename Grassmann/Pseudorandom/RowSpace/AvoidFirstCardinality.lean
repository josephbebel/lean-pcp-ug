import Grassmann.Pseudorandom.RowSpace.FirstBasisAvoidSampler

/-!
# Counting full-row-rank maps whose row space avoids `e₁`

In Lemma 3.10 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), one averages over full-row-rank `d × (r+1)` binary matrices whose row
space avoids the first basis vector `e₁`. This file counts them. A square `d × (d+1)` such map is
an invertible `d × d` tail block together with an arbitrary linear functional for the first
column (`avoidFirstSquareEquiv`), so there are `2^d · β_{d,d}` of them
(`card_avoidFirstSquare_fin`); with `beta_mul_card_rowSpaceAvoidsFirst_fin` this gives
`2^d · β_{d,r}` maps for every `r` (`card_rowSpaceAvoidsFirst_fin`), where `β_{i,r}` (`beta`) is
the number of full-row-rank `i × r` binary matrices.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

/-- A vector over `Fin d` is the sum of its standard-coordinate contributions. -/
theorem sum_smul_single_one_fin_f2 {d : ℕ} (c : Fin d → F2) :
    (∑ i : Fin d, c i • Pi.single i (1 : F2)) = c := by
  ext j
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    change c i * ((Pi.single i (1 : F2) : Fin d → F2) j) = 0
    rw [Pi.single_eq_of_ne hi.symm]
    simp
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- The linear functional with prescribed values on the standard coordinate basis. -/
def linearFunctionalOfCoeffs (d : ℕ) (u : Fin d → F2) : (Fin d → F2) →ₗ[F2] F2 where
  toFun c := ∑ i : Fin d, c i * u i
  map_add' c e := by
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    simp [Finset.mul_sum, mul_assoc]

/-- Binary linear functionals on `F₂^d` are identified by their coordinate values. -/
def linearFunctionalPiF2Equiv (d : ℕ) :
    ((Fin d → F2) →ₗ[F2] F2) ≃ (Fin d → F2) where
  toFun L := fun i => L (Pi.single i (1 : F2))
  invFun := linearFunctionalOfCoeffs d
  left_inv L := by
    apply LinearMap.ext
    intro c
    calc
      linearFunctionalOfCoeffs d (fun i => L (Pi.single i (1 : F2))) c
          = ∑ i : Fin d, c i • L (Pi.single i (1 : F2)) := by
            rfl
      _ = L (∑ i : Fin d, c i • Pi.single i (1 : F2)) := by
            rw [map_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [map_smul]
      _ = L c := by
            rw [sum_smul_single_one_fin_f2]
  right_inv u := by
    ext i
    change (∑ j : Fin d, ((Pi.single i (1 : F2) : Fin d → F2) j) * u j) = u i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Pi.single_eq_of_ne hji]
      simp
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))

/-- Finite instance for binary linear functionals, via coordinate values. -/
instance fintypeLinearFunctionalPiF2 {d : ℕ} :
    Fintype ((Fin d → F2) →ₗ[F2] F2) :=
  Fintype.ofEquiv (Fin d → F2) (linearFunctionalPiF2Equiv d).symm

/-- There are `2^d` binary linear functionals on `F₂^d`. -/
theorem card_linearFunctionalPiF2 (d : ℕ) :
    Fintype.card ((Fin d → F2) →ₗ[F2] F2) = 2 ^ d := by
  calc
    Fintype.card ((Fin d → F2) →ₗ[F2] F2)
        = Fintype.card (Fin d → F2) := Fintype.card_congr (linearFunctionalPiF2Equiv d)
    _ = 2 ^ d := by
          rw [Fintype.card_fun, Fintype.card_fin]
          have hcard : Fintype.card F2 = 2 := by
            simp [F2]
          rw [hcard]

/-- Delete the first ambient coordinate from a square avoid-first map. -/
def avoidFirstSquareTail {d : ℕ}
    (Q : FullRowRankMap (Fin d) (Fin (d + 1))) (hQ : firstBasisVector d ∉ Q.rowSpace) :
    FullRowRankMap (Fin d) (Fin d) where
  val := (tailProjection d).comp (Q : (Fin d → F2) →ₗ[F2] (Fin (d + 1) → F2))
  property := by
    intro c e htail
    have htail_zero :
        tailProjection d
          (((Q : (Fin d → F2) →ₗ[F2] (Fin (d + 1) → F2)) (c - e))) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr htail
    have hrow_eq := (tailProjection_eq_zero_iff d
      (((Q : (Fin d → F2) →ₗ[F2] (Fin (d + 1) → F2)) (c - e)))).mp htail_zero
    by_cases hcoeff :
        ((Q : (Fin d → F2) →ₗ[F2] (Fin (d + 1) → F2)) (c - e)) 0 = 0
    · have hzero :
          (Q : (Fin d → F2) →ₗ[F2] (Fin (d + 1) → F2)) (c - e) = 0 := by
        rw [hrow_eq, hcoeff]
        ext i
        simp [firstBasisVector]
      have hsub : c - e = 0 := by
        apply Q.2
        rw [map_zero]
        exact hzero
      exact sub_eq_zero.mp hsub
    · have hscaled_mem :
          ((Q : (Fin d → F2) →ₗ[F2] (Fin (d + 1) → F2)) (c - e)) 0 •
            firstBasisVector d ∈ Q.rowSpace := by
        rw [← hrow_eq]
        exact ⟨c - e, rfl⟩
      have hfirst_mem : firstBasisVector d ∈ Q.rowSpace := by
        have h :=
          Q.rowSpace.smul_mem
            (((Q : (Fin d → F2) →ₗ[F2] (Fin (d + 1) → F2)) (c - e)) 0)⁻¹
            hscaled_mem
        rwa [smul_smul, inv_mul_cancel₀ hcoeff, one_smul] at h
      exact False.elim (hQ hfirst_mem)

/-- The first ambient coordinate of a full-row-rank map as a linear functional. -/
def firstCoordinateFunctional {d : ℕ}
    (Q : FullRowRankMap (Fin d) (Fin (d + 1))) : (Fin d → F2) →ₗ[F2] F2 where
  toFun c := ((Q : (Fin d → F2) →ₗ[F2] (Fin (d + 1) → F2)) c) 0
  map_add' c e := by
    rw [map_add]
    rfl
  map_smul' a c := by
    rw [map_smul]
    rfl

/-- Assemble a square-tail block and first-coordinate functional into a full map. -/
def fullRowRankMapOfTailAndFirst {d : ℕ}
    (B : FullRowRankMap (Fin d) (Fin d)) (φ : (Fin d → F2) →ₗ[F2] F2) :
    FullRowRankMap (Fin d) (Fin (d + 1)) where
  val :=
    { toFun := fun c => Fin.cons (φ c)
        ((B : (Fin d → F2) →ₗ[F2] (Fin d → F2)) c)
      map_add' := by
        intro c e
        ext i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · simp
        · simp [map_add]
      map_smul' := by
        intro a c
        ext i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · simp
        · simp [map_smul] }
  property := by
    intro c e hce
    apply B.2
    ext i
    have hi := congr_fun hce i.succ
    exact hi

/-- The assembled map never has ambient `e₁` in its row space. -/
theorem firstBasisVector_notMem_rowSpace_fullRowRankMapOfTailAndFirst {d : ℕ}
    (B : FullRowRankMap (Fin d) (Fin d)) (φ : (Fin d → F2) →ₗ[F2] F2) :
    firstBasisVector d ∉ (fullRowRankMapOfTailAndFirst B φ).rowSpace := by
  intro hmem
  rcases hmem with ⟨c, hc⟩
  have htail_zero :
      (B : (Fin d → F2) →ₗ[F2] (Fin d → F2)) c = 0 := by
    ext i
    have hi := congr_fun hc i.succ
    simp [fullRowRankMapOfTailAndFirst, firstBasisVector] at hi
    exact hi
  have hc_zero : c = 0 := by
    apply B.2
    rw [map_zero]
    exact htail_zero
  have hfirst := congr_fun hc (0 : Fin (d + 1))
  rw [hc_zero] at hfirst
  simp [fullRowRankMapOfTailAndFirst, firstBasisVector] at hfirst

/--
**Zero-augment collapse for the tail-and-first assembly.**  When the affine
augmentation coordinate `a0` is `0`, the semi-diagonal reparametrization
`tupleLinearMapAction (fullRowRankMapOfTailAndFirst B φ)` collapses to plain
`tupleLinearMapAction B` on the tail block, for any first-coordinate functional
`φ`: the `φ`-weighted contribution of `a0` vanishes since `c • (0 : V) = 0`.  So for
`a0 = 0` the resulting tuple is determined by `B` alone, whichever `φ` is used to complete
the `e₁`-avoiding map. -/
theorem tupleLinearMapAction_fullRowRankMapOfTailAndFirst_cons_zero {d : ℕ}
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (B : FullRowRankMap (Fin d) (Fin d)) (φ : (Fin d → F2) →ₗ[F2] F2)
    (w : HVertex (Fin d) V) :
    tupleLinearMapAction
        ((fullRowRankMapOfTailAndFirst B φ : FullRowRankMap (Fin d) (Fin (d + 1))) :
          (Fin d → F2) →ₗ[F2] (Fin (d + 1) → F2))
        (Fin.cons (0 : V) w) =
      tupleLinearMapAction (B : (Fin d → F2) →ₗ[F2] (Fin d → F2)) w := by
  funext k
  show
      frequencyCombination (Fin.cons (0 : V) w)
          ((fullRowRankMapOfTailAndFirst B φ :
              (Fin d → F2) →ₗ[F2] (Fin (d + 1) → F2)) (Pi.single k 1)) =
        frequencyCombination w ((B : (Fin d → F2) →ₗ[F2] (Fin d → F2)) (Pi.single k 1))
  rw [frequencyCombination_cons]
  simp [fullRowRankMapOfTailAndFirst]

/--
Avoid-first square maps are exactly square tail full-row-rank maps together with
a first-coordinate linear functional.
-/
def avoidFirstSquareEquiv (d : ℕ) :
    {Q : FullRowRankMap (Fin d) (Fin (d + 1)) // firstBasisVector d ∉ Q.rowSpace} ≃
      FullRowRankMap (Fin d) (Fin d) × ((Fin d → F2) →ₗ[F2] F2) where
  toFun Q := ⟨avoidFirstSquareTail Q.1 Q.2, firstCoordinateFunctional Q.1⟩
  invFun P :=
    ⟨fullRowRankMapOfTailAndFirst P.1 P.2,
      firstBasisVector_notMem_rowSpace_fullRowRankMapOfTailAndFirst P.1 P.2⟩
  left_inv Q := by
    apply Subtype.ext
    apply Subtype.ext
    apply LinearMap.ext
    intro c
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rfl
    · rfl
  right_inv P := by
    rcases P with ⟨B, φ⟩
    apply Prod.ext
    · apply Subtype.ext
      apply LinearMap.ext
      intro c
      ext i
      rfl
    · apply LinearMap.ext
      intro c
      rfl

/-- There are `2^d · β_{d,d}` full-row-rank `d × (d+1)` maps whose row space avoids `e₁`. -/
theorem card_avoidFirstSquare_fin (d : ℕ) :
    Fintype.card {Q : FullRowRankMap (Fin d) (Fin (d + 1)) //
      firstBasisVector d ∉ Q.rowSpace} =
      2 ^ d * beta d d := by
  calc
    Fintype.card {Q : FullRowRankMap (Fin d) (Fin (d + 1)) //
      firstBasisVector d ∉ Q.rowSpace}
        =
          Fintype.card (FullRowRankMap (Fin d) (Fin d) ×
            ((Fin d → F2) →ₗ[F2] F2)) := Fintype.card_congr (avoidFirstSquareEquiv d)
    _ = beta d d * 2 ^ d := by
          rw [Fintype.card_prod, card_linearFunctionalPiF2]
          rfl
    _ = 2 ^ d * beta d d := by
          rw [mul_comm]

/-- The count of `card_avoidFirstSquare_fin` divided by `β_{d,d}` is `2^d`, over `ℝ`. -/
theorem real_card_avoidFirstSquare_div_beta_self_eq_two_pow (d : ℕ) :
    (Fintype.card {Q : FullRowRankMap (Fin d) (Fin (d + 1)) //
      firstBasisVector d ∉ Q.rowSpace} : ℝ) / (beta d d : ℝ) =
      (2 : ℝ) ^ d := by
  have hcard :
      (Fintype.card {Q : FullRowRankMap (Fin d) (Fin (d + 1)) //
        firstBasisVector d ∉ Q.rowSpace} : ℝ) =
        (2 : ℝ) ^ d * (beta d d : ℝ) := by
    rw [card_avoidFirstSquare_fin]
    norm_num
  have hbeta : (beta d d : ℝ) ≠ 0 := by
    exact_mod_cast beta_self_ne_zero d
  rw [hcard]
  field_simp [hbeta]

/-- There are `2^d · β_{d,r}` full-row-rank `d × (r+1)` maps whose row space avoids `e₁`. -/
theorem card_rowSpaceAvoidsFirst_fin (d r : ℕ) :
    Fintype.card {B : FullRowRankMap (Fin d) (Fin (r + 1)) //
      firstBasisVector r ∉ B.rowSpace} =
      2 ^ d * beta d r := by
  have hcount := beta_mul_card_rowSpaceAvoidsFirst_fin d r
  rw [card_avoidFirstSquare_fin] at hcount
  have hright :
      beta d r * (2 ^ d * beta d d) = beta d d * (2 ^ d * beta d r) := by
    ac_rfl
  rw [hright] at hcount
  exact Nat.mul_left_cancel (beta_self_pos d) hcount

/-- For `d ≤ r`, the count of `card_rowSpaceAvoidsFirst_fin` divided by `β_{d,r}` is `2^d`,
over `ℝ`. -/
theorem real_card_rowSpaceAvoidsFirst_div_beta_eq_two_pow {d r : ℕ} (hdr : d ≤ r) :
    (Fintype.card {B : FullRowRankMap (Fin d) (Fin (r + 1)) //
      firstBasisVector r ∉ B.rowSpace} : ℝ) / (beta d r : ℝ) =
      (2 : ℝ) ^ d := by
  have hcard :
      (Fintype.card {B : FullRowRankMap (Fin d) (Fin (r + 1)) //
        firstBasisVector r ∉ B.rowSpace} : ℝ) =
        (2 : ℝ) ^ d * (beta d r : ℝ) := by
    rw [card_rowSpaceAvoidsFirst_fin]
    norm_num
  have hbeta : (beta d r : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (beta_pos_of_le hdr)
  rw [hcard]
  field_simp [hbeta]

end Grassmann.Pseudorandom
