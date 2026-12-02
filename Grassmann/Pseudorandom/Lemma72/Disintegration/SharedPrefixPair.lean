import Grassmann.Pseudorandom.Lemma72.RoleSupport.M3ResidualMass
import Grassmann.Pseudorandom.Lemma72.Disintegration.SharedPrefixFubini

/-!
# Lemma 7.2 shared-prefix static pairs

In the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), the two static assignments in the first term `Term₁` of
equation (30), one for the `M₁` factor and one for the `M₃` factor, have the same prefix. Here
the static coordinates are those held fixed while §7 Fourier-expands the live ones, and
`termOneD1StaticPrefixTailKernelEquiv` splits a static assignment into a prefix, a tail (the
`M₁`-private coordinates `r(1) \ r(3)`, `Δ_{[2:m]}`, `Ω₁`, `Ω₂`, `v`, `Γ̄`) and a complementary
*kernel* coordinate. The `M₁` assignment has zero kernel coordinate, while the `M₃` assignment
keeps the full kernel. This file identifies the type of such constrained pairs
(`TermOneD1SharedPrefixStaticPair`) with a common prefix, two independent first and third static
tails and the `M₃` kernel (`TermOneD1IndependentStaticTails`), and writes `Term₁` as an average
of `termOneStaticPairWeight` over the constrained pairs.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The static-tail coordinates `r(1) \ r(3)`, `Δ_{[2:m]}`, `Ω₁`, `Ω₂`, `v`, `Γ̄` that remain
after the `Term₁` prefix is split off. -/
abbrev TermOneD1StaticTail
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  HVertex
    (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
      data.HN.carriers.v + data.HN.carriers.gammaBar)) V

/-- At a fixed common prefix and eq. (29) shared frequency `(W,Y,D)`, the paper's `M₁`/`M₃`
product is the average over two independent static tails. -/
theorem termOne_prefixProduct_eq_independentStaticTails
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (pref : HVertex (Fin (termOneD1PrefixLength data)) V)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right) :
    termOneD1PrefixFirstFactor data B F pref shared *
        termOneD1M3PaperFixedStaticSharedFrequencyMass
          data hb B F pref shared =
      Probability.avg
        (fun firstTail : TermOneD1StaticTail data V =>
          Probability.avg
            (fun thirdTail : TermOneD1StaticTail data V =>
              Probability.avg
                (fun kernel :
                    TermOneD1StaticPrefixTailKernel
                      (V := V) data hb =>
                  (∑ left :
                      Eq29.ClearedFrequency.TermOneLeft V
                        data.HN.carriers.psi7a data.HN.carriers.delta1
                        data.HN.carriers.phi5 data.HN.carriers.phi6,
                    (termOneD1FixedStaticRolePrefixCoeff data B F
                      ((termOneD1StaticPrefixTailKernelEquiv
                        data hb).symm
                          ((pref, firstTail), 0)) (shared, left)) ^ 2) *
                    ∑ residual :
                        Eq29.PaperFrequency.TermOneResidual V
                          data.HN.carriers.sigma3 data.HN.carriers.sigma4
                          data.HN.carriers.psi7a data.HN.carriers.delta1,
                      ∑ complement :
                          TermOneD1K3ComplementAssignment data V,
                        (fourierCoeff B
                          (fun live : HVertex
                              (termOneD1LiveIndex data) V =>
                            termOneD1CommonAmbientSplitRowFactor
                              data F 2
                              ((termOneD1StaticPrefixTailKernelEquiv
                                data hb).symm
                                  ((pref, thirdTail), kernel))
                              live)
                          (eq29ClearedK3TargetPAssemble
                            data.HN.carriers.sigma1
                            data.HN.carriers.sigma2
                            data.HN.carriers.sigma3
                            data.HN.carriers.sigma4
                            data.HN.carriers.phi5
                            data.HN.carriers.phi6
                            data.HN.carriers.psi7a
                            data.HN.carriers.d0Right
                            data.HN.carriers.delta1
                            (Eq29.PaperFrequency.termOneK3SourceOfRoles
                              shared
                              ({ Q := 0, N := 0, P := 0, T := 0 } :
                                Eq29.ClearedFrequency.TermOneLeft V
                                  data.HN.carriers.psi7a
                                  data.HN.carriers.delta1
                                  data.HN.carriers.phi5
                                  data.HN.carriers.phi6)
                              residual)
                            complement)) ^ 2))) := by
  rw [← avg_Qt_sum_left_fixedStaticRolePrefixCoeff_kernelEquiv_symm_sq
    data hb B F pref shared 0]
  unfold termOneD1M3PaperFixedStaticSharedFrequencyMass
  dsimp only
  simp_rw [← Probability.avg_sum_comm]
  rw [← avg_avg_mul_separable]
  apply congrArg Probability.avg
  funext firstTail
  apply Probability.avg_eq_of_const
  intro thirdTail
  rw [Probability.avg_mul_left]

/-- A common prefix, two independent static tails, and the `M₃` residual kernel. -/
abbrev TermOneD1IndependentStaticTails
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis) :=
  (TermOneD1PrefixTailAssignment data V ×
    TermOneD1StaticTail data V) ×
    TermOneD1StaticPrefixTailKernel (V := V) data hb

/-- Pairs of form-(18) static assignments with zero kernel coordinate in the first (`M₁`)
assignment and a common prefix. -/
abbrev TermOneD1SharedPrefixStaticPair
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis) :=
  let e :=
    termOneD1StaticPrefixTailKernelEquiv (V := V) data hb
  { pair : HVertex (termOneD1StaticIndex data) V ×
      HVertex (termOneD1StaticIndex data) V //
    (e pair.1).2 = 0 ∧ (e pair.1).1.1 = (e pair.2).1.1 }

/-- The identification of a common prefix with two independent tails and a kernel with a pair of
static assignments sharing that prefix (an instance of `sharedPrefixPairEquiv`). -/
noncomputable def termOneD1IndependentStaticTailsEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis) :
    TermOneD1IndependentStaticTails (V := V) data hb ≃
      TermOneD1SharedPrefixStaticPair (V := V) data hb :=
  sharedPrefixPairEquiv
    (termOneD1StaticPrefixTailKernelEquiv (V := V) data hb)

noncomputable instance
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis) :
    Fintype (TermOneD1SharedPrefixStaticPair (V := V) data hb) :=
  Fintype.ofFinite _

/-- Averaging over independent `Term₁` tails equals averaging over the
corresponding pairs of form-(18) static assignments with a common prefix. -/
theorem avg_independentStaticTails_eq_sharedPrefixPairs
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (G : HVertex (termOneD1StaticIndex data) V →
      HVertex (termOneD1StaticIndex data) V → ℝ) :
    Probability.avg
        (fun x : TermOneD1IndependentStaticTails (V := V) data hb =>
          G
            ((termOneD1IndependentStaticTailsEquiv
              (V := V) data hb x).1.1)
            ((termOneD1IndependentStaticTailsEquiv
              (V := V) data hb x).1.2)) =
      Probability.avg
        (fun pair :
            TermOneD1SharedPrefixStaticPair (V := V) data hb =>
          G pair.1.1 pair.1.2) := by
  exact avg_comp_equiv
    (termOneD1IndependentStaticTailsEquiv (V := V) data hb)
    (fun pair :
        TermOneD1SharedPrefixStaticPair (V := V) data hb =>
      G pair.1.1 pair.1.2)

/-- The form-(18) `Term₁` integrand on a pair of static assignments: the sum over shared
frequencies of the `M₁` prefix-coefficient mass at `firstStatic` times the `M₃` Fourier mass at
`thirdStatic`. -/
noncomputable def termOneStaticPairWeight
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (firstStatic thirdStatic : HVertex (termOneD1StaticIndex data) V) : ℝ :=
  ∑ shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right,
    (∑ left :
        Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
          data.HN.carriers.delta1 data.HN.carriers.phi5
          data.HN.carriers.phi6,
      (termOneD1FixedStaticRolePrefixCoeff data B F firstStatic
        (shared, left)) ^ 2) *
      ∑ residual :
          Eq29.PaperFrequency.TermOneResidual V data.HN.carriers.sigma3
            data.HN.carriers.sigma4 data.HN.carriers.psi7a
            data.HN.carriers.delta1,
        ∑ complement : TermOneD1K3ComplementAssignment data V,
          (fourierCoeff B
            (fun live : HVertex (termOneD1LiveIndex data) V =>
              termOneD1CommonAmbientSplitRowFactor
                data F 2 thirdStatic live)
            (eq29ClearedK3TargetPAssemble
              data.HN.carriers.sigma1 data.HN.carriers.sigma2
              data.HN.carriers.sigma3 data.HN.carriers.sigma4
              data.HN.carriers.phi5 data.HN.carriers.phi6
              data.HN.carriers.psi7a data.HN.carriers.d0Right
              data.HN.carriers.delta1
              (Eq29.PaperFrequency.termOneK3SourceOfRoles
                shared
                ({ Q := 0, N := 0, P := 0, T := 0 } :
                  Eq29.ClearedFrequency.TermOneLeft V
                    data.HN.carriers.psi7a data.HN.carriers.delta1
                    data.HN.carriers.phi5 data.HN.carriers.phi6)
                residual)
              complement)) ^ 2

/-- `Term₁` is the average of `termOneStaticPairWeight` over the pairs whose
first kernel coordinate is zero and whose prefixes agree. -/
theorem avg_termOneFactors_eq_avg_sharedPrefixStaticPairs
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    Probability.avg
        (fun pref : HVertex (Fin (termOneD1PrefixLength data)) V =>
          ∑ shared :
              Eq29.ClearedFrequency.TermOneShared V
                data.HN.carriers.sigma1 data.HN.carriers.sigma2
                data.HN.carriers.d0Right,
            termOneD1PrefixFirstFactor data B F pref shared *
              termOneD1M3PaperFixedStaticSharedFrequencyMass
                data hb B F pref shared) =
      Probability.avg
        (fun pair :
            TermOneD1SharedPrefixStaticPair (V := V) data hb =>
          termOneStaticPairWeight data B F pair.1.1 pair.1.2) := by
  classical
  simp_rw [termOne_prefixProduct_eq_independentStaticTails
    data hb B F]
  simp_rw [← Probability.avg_sum_comm]
  change
    Probability.avg
        (fun pref : HVertex (Fin (termOneD1PrefixLength data)) V =>
          Probability.avg
            (fun firstTail : TermOneD1StaticTail data V =>
              Probability.avg
                (fun thirdTail : TermOneD1StaticTail data V =>
                  Probability.avg
                    (fun kernel :
                        TermOneD1StaticPrefixTailKernel
                          (V := V) data hb =>
                      termOneStaticPairWeight data B F
                        ((termOneD1StaticPrefixTailKernelEquiv
                          data hb).symm ((pref, firstTail), 0))
                        ((termOneD1StaticPrefixTailKernelEquiv
                          data hb).symm
                            ((pref, thirdTail), kernel)))))) =
      Probability.avg
        (fun pair :
            TermOneD1SharedPrefixStaticPair (V := V) data hb =>
          termOneStaticPairWeight data B F pair.1.1 pair.1.2)
  rw [← Probability.avg_prod_eq_avg_avg]
  rw [← Probability.avg_prod_eq_avg_avg]
  rw [← Probability.avg_prod_eq_avg_avg]
  calc
    _ = Probability.avg
        (fun x : TermOneD1IndependentStaticTails (V := V) data hb =>
          termOneStaticPairWeight data B F
            ((termOneD1IndependentStaticTailsEquiv
              (V := V) data hb x).1.1)
            ((termOneD1IndependentStaticTailsEquiv
              (V := V) data hb x).1.2)) := by
          apply Probability.avg_eq_of_const
          intro x
          rfl
    _ = _ := avg_independentStaticTails_eq_sharedPrefixPairs
      data hb (termOneStaticPairWeight data B F)

end Grassmann.Pseudorandom
