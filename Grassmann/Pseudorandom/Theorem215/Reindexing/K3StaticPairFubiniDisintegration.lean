import Grassmann.Pseudorandom.Theorem215.Reindexing.SignedM1PrefixCoefficient

/-!
# Fubini disintegration of the K₃ role-pair mass

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), the bound on `Term₁` of equation (30), which pairs `λ₁`
(matrix `M₁`, Lean row `0`, "row zero") with `λ₃` (`M₃`, Lean row `2`, "row two"). The
`termOneD1…` declarations work in the static/live split of `Term₁`. A *role* is a pair
`(shared, left)` of frequency blocks of (29), `shared = (W, Y, D)` and `left = (Q, N, P, T)`, and
`K₃ = (a, (p+q)_{Δ₀∪Δ₁})` is the set of live variables of `M₃`. The file proves:

* the Fubini disintegration of the K₃-split role-pair mass `termOneD1FixedStaticK3RolePairSum`
  into the role-pair kernels `termOneD1K3RolePairKernel`;
* the signed-square identity: the first/third pair sum of the Term₁ aggregate equals the
  signed fiber-square mass `termOneD1SignedFiberSquareMass`;
* the diagonal normal form of that mass (only equal role pairs contribute), and from it the
  frequency disintegration `termOneD1StaticLiveThirdRoleRangeAggregate_frequencyDisintegration`;
* the normalized right-hand witness for the M₃ shared-frequency submasses used in Lemma 7.2.

Here *static* and *live* refer to the two coordinate blocks `termOneD1StaticIndex` and
`termOneD1LiveIndex` of the §7 split of the coordinates of basis (26): the live ones are the
`K_s` variables on which the factors are Fourier-expanded, the static ones are held fixed.

Results marked "under `hb`" assume `hb : data.form18Basis = data.migratedForm18Basis`: the
form-(18) basis of the normal form `data` is basis (26) of the paper, indexed by the form-(18)
names. `Basis26.exists_normalForm` provides a normal form with this property.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/-- Fubini disintegration of the K₃ role-pair mass: the sum over K₃ selected and complement
assignments of the static average of `termOneD1FixedStaticK3RolePairSum` equals the double sum
over ordered role pairs of `termOneD1K3RolePairKernel`. -/
theorem sum_avg_termOneD1FixedStaticK3RolePairSum_eq_sum_rolePairKernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    (∑ selected : TermOneD1K3SelectedAssignment data V,
      ∑ complement : TermOneD1K3ComplementAssignment data V,
        Probability.avg (fun static : HVertex (termOneD1StaticIndex data) V =>
          termOneD1FixedStaticK3RolePairSum data B F static selected complement)) =
      ∑ role1 : TermOneD1RoleAssignment data V,
        ∑ role2 : TermOneD1RoleAssignment data V,
          termOneD1K3RolePairKernel data B F role1 role2 := by
  classical
  unfold termOneD1FixedStaticK3RolePairSum termOneD1K3RolePairKernel
    sumSumAvgInnerProduct termOneD1K3RoleBatch
  calc
    _ = ∑ selected : TermOneD1K3SelectedAssignment data V,
        ∑ complement : TermOneD1K3ComplementAssignment data V,
          ∑ role1 : TermOneD1RoleAssignment data V,
            ∑ role2 : TermOneD1RoleAssignment data V,
              Probability.avg (fun static : HVertex (termOneD1StaticIndex data) V =>
                termOneD1FixedStaticK3RoleSummand data B F static selected complement
                    role1 *
                  termOneD1FixedStaticK3RoleSummand data B F static selected complement
                    role2) := by
      apply Finset.sum_congr rfl
      intro selected _
      apply Finset.sum_congr rfl
      intro complement _
      rw [Probability.avg_sum_comm]
      apply Finset.sum_congr rfl
      intro role1 _
      rw [Probability.avg_sum_comm]
    _ = ∑ selected : TermOneD1K3SelectedAssignment data V,
        ∑ role1 : TermOneD1RoleAssignment data V,
          ∑ complement : TermOneD1K3ComplementAssignment data V,
            ∑ role2 : TermOneD1RoleAssignment data V,
              Probability.avg (fun static : HVertex (termOneD1StaticIndex data) V =>
                termOneD1FixedStaticK3RoleSummand data B F static selected complement
                    role1 *
                  termOneD1FixedStaticK3RoleSummand data B F static selected complement
                    role2) := by
      apply Finset.sum_congr rfl
      intro selected _
      rw [Finset.sum_comm]
    _ = ∑ role1 : TermOneD1RoleAssignment data V,
        ∑ selected : TermOneD1K3SelectedAssignment data V,
          ∑ complement : TermOneD1K3ComplementAssignment data V,
            ∑ role2 : TermOneD1RoleAssignment data V,
              Probability.avg (fun static : HVertex (termOneD1StaticIndex data) V =>
                termOneD1FixedStaticK3RoleSummand data B F static selected complement
                    role1 *
                  termOneD1FixedStaticK3RoleSummand data B F static selected complement
                    role2) := by
      rw [Finset.sum_comm]
    _ = ∑ role1 : TermOneD1RoleAssignment data V,
        ∑ selected : TermOneD1K3SelectedAssignment data V,
          ∑ role2 : TermOneD1RoleAssignment data V,
            ∑ complement : TermOneD1K3ComplementAssignment data V,
              Probability.avg (fun static : HVertex (termOneD1StaticIndex data) V =>
                termOneD1FixedStaticK3RoleSummand data B F static selected complement
                    role1 *
                  termOneD1FixedStaticK3RoleSummand data B F static selected complement
                    role2) := by
      apply Finset.sum_congr rfl
      intro role1 _
      apply Finset.sum_congr rfl
      intro selected _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro role1 _
      rw [Finset.sum_comm]

open Boolean
/-- The fixed-static role-prefix sum, evaluated at the live frequency assembled from K₃ target and
complement assignments by `eq29ClearedK3TargetPAssemble`, is
`termOneD1FixedStaticK3RolePrefixSum` of those assignments. -/
theorem termOneD1FixedStaticRolePrefixSum_K3Assemble
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V)
    (selected : TermOneD1K3SelectedAssignment data V)
    (complement : TermOneD1K3ComplementAssignment data V) :
    termOneD1FixedStaticRolePrefixSum data B F static
        (eq29ClearedK3TargetPAssemble data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.sigma3
          data.HN.carriers.sigma4 data.HN.carriers.phi5
          data.HN.carriers.phi6 data.HN.carriers.psi7a
          data.HN.carriers.d0Right data.HN.carriers.delta1 selected complement) =
      termOneD1FixedStaticK3RolePrefixSum data B F static selected complement := by
  unfold termOneD1FixedStaticRolePrefixSum
    termOneD1FixedStaticK3RolePrefixSum termOneD1RoleLiveShift
  simp

open Boolean
/-- The signed fiber-square mass of Lemma 7.2: the sum over live frequencies `liveFreq` of the
static average of the square of `∑_x f̂(x) · χ_x(static) · c(liveFreq + shift x)`, where `x` runs
over the Term₁ layout indices, `χ_x` is the `M₁` static character of `x`, `shift x` its `M₁`
live shift, and `c` the `M₃` live coefficient at the fixed static assignment. -/
noncomputable def termOneD1SignedFiberSquareMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) : ℝ :=
  ∑ liveFreq : termOneD1LiveIndex data → V,
    Probability.avg (fun static : HVertex (termOneD1StaticIndex data) V =>
      (∑ x : termOneD1LayoutIndex data V,
        fourierCoeff B (theorem213ZoomLevelTable F idx)
            (termOneD1LayoutFrequency data x) *
          hCharacter B (termOneD1LayoutRowZeroStaticShift data x) static *
            termOneD1RowTwoFixedStaticLiveCoeff data B F static
              (fun live => liveFreq live +
                termOneD1LayoutRowZeroLiveShift data x live)) ^ 2)

open Boolean
/-- Signed-square identity for the Term₁ aggregate: the sum over first/third pairs `x` of
`termOneD1FirstPairCoeff x` times the shifted row-two mass equals
`termOneD1SignedFiberSquareMass`. Linearity of the M₁ row readout and translation in
characteristic two turn the pair sum into the square of one signed rank-layout fiber sum. -/
theorem sum_termOneD1FirstPairCoeff_mul_fixedStaticCompanion_eq_signedFiberSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    (∑ x : termOneD1FirstPairIndex data V,
      termOneD1FirstPairCoeff data B F x *
        termOneD1RowTwoFixedStaticShiftedCompanionMass data B F x) =
      termOneD1SignedFiberSquareMass data B F := by
  classical
  let X := termOneD1LayoutIndex data V
  let coeff : X → ℝ := fun x =>
    fourierCoeff B (theorem213ZoomLevelTable F idx)
      (termOneD1LayoutFrequency data x)
  let staticShift : X → termOneD1StaticIndex data → V :=
    termOneD1LayoutRowZeroStaticShift data
  let liveShift : X → termOneD1LiveIndex data → V :=
    termOneD1LayoutRowZeroLiveShift data
  let g : HVertex (termOneD1StaticIndex data) V →
      (termOneD1LiveIndex data → V) → ℝ :=
    fun static liveFreq =>
      termOneD1RowTwoFixedStaticLiveCoeff data B F static liveFreq
  have hcoeff : ∀ x : X × X,
      termOneD1FirstPairCoeff data B F x = coeff x.1 * coeff x.2 := by
    intro x
    rfl
  have hstatic : ∀ x : X × X,
      termOneD1FirstPairRowZeroStaticShift data x =
        fun s => staticShift x.1 s + staticShift x.2 s := by
    intro x
    funext s
    unfold termOneD1FirstPairRowZeroStaticShift staticShift
      termOneD1LayoutRowZeroStaticShift
    rw [dualFrequencyAction_add]
  have hlive : ∀ x : X × X,
      termOneD1FirstPairRowZeroLiveShift data x =
        fun live => liveShift x.1 live + liveShift x.2 live := by
    intro x
    funext live
    unfold termOneD1FirstPairRowZeroLiveShift liveShift
      termOneD1LayoutRowZeroLiveShift
    rw [dualFrequencyAction_add]
  rw [sum_termOneD1FirstPairCoeff_mul_fixedStaticCompanion_eq_liveStaticAvg]
  unfold termOneD1SignedFiberSquareMass
  exact sum_avg_pair_shifted_autocorrelation_of_pair_eq_sum_avg_sq B coeff
    (termOneD1FirstPairCoeff data B F) staticShift
    (termOneD1FirstPairRowZeroStaticShift data) liveShift
    (termOneD1FirstPairRowZeroLiveShift data) g hcoeff hstatic hlive

open Boolean
/-- Under `hb`, the signed fiber-square mass equals the sum over live frequencies of the static
average of the squared role-prefix sum `termOneD1FixedStaticRolePrefixSum`, obtained by Fourier
inversion over the prefix/static-tail block. The row-two factor stays inside the same static
and live averages. -/
theorem termOneD1SignedFiberSquareMass_eq_rolePrefixSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (hb :
      data.form18Basis = data.migratedForm18Basis) :
    termOneD1SignedFiberSquareMass data B F =
      ∑ liveFreq : termOneD1LiveIndex data → V,
        Probability.avg (fun static : HVertex (termOneD1StaticIndex data) V =>
          (termOneD1FixedStaticRolePrefixSum data B F static liveFreq) ^ 2) := by
  classical
  unfold termOneD1SignedFiberSquareMass
  simp_rw [termOneD1LayoutRowZeroLiveShift_eq_roleFrequency data hb]
  apply Finset.sum_congr rfl
  intro liveFreq _
  apply Probability.avg_eq_of_const
  intro static
  rw [← termOneD1FixedStaticSignedLiveSum_eq_rolePrefixSum
    data B hB F static liveFreq]
  rfl

open Boolean
/-- Under `hb`, the signed fiber-square mass equals the double sum over role pairs of
`termOneD1K3RolePairKernel`. This is the K₃ disintegration that precedes the variable-batch
Cauchy–Schwarz step in Lemma 7.2. -/
theorem termOneD1SignedFiberSquareMass_eq_sum_rolePairKernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (hb :
      data.form18Basis = data.migratedForm18Basis) :
    termOneD1SignedFiberSquareMass data B F =
      ∑ role1 : TermOneD1RoleAssignment data V,
        ∑ role2 : TermOneD1RoleAssignment data V,
          termOneD1K3RolePairKernel data B F role1 role2 := by
  classical
  rw [termOneD1SignedFiberSquareMass_eq_rolePrefixSum
    data B hB F hb]
  let assemble : TermOneD1K3SelectedAssignment data V →
      TermOneD1K3ComplementAssignment data V →
        (termOneD1LiveIndex data → V) :=
    eq29ClearedK3TargetPAssemble
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.phi5 data.HN.carriers.phi6
      data.HN.carriers.psi7a data.HN.carriers.d0Right
      data.HN.carriers.delta1
  let G : (termOneD1LiveIndex data → V) → ℝ := fun liveFreq =>
    Probability.avg (fun static : HVertex (termOneD1StaticIndex data) V =>
      (termOneD1FixedStaticRolePrefixSum data B F static liveFreq) ^ 2)
  calc
    (∑ liveFreq : termOneD1LiveIndex data → V, G liveFreq) =
        ∑ selected : TermOneD1K3SelectedAssignment data V,
          ∑ complement : TermOneD1K3ComplementAssignment data V,
            G (assemble selected complement) := by
      exact sum_cleanKVariableIndex_eq_sum_K3TargetP_complement
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.phi5 data.HN.carriers.phi6
        data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1 G
    _ = ∑ selected : TermOneD1K3SelectedAssignment data V,
          ∑ complement : TermOneD1K3ComplementAssignment data V,
            Probability.avg (fun static : HVertex (termOneD1StaticIndex data) V =>
              termOneD1FixedStaticK3RolePairSum data B F static selected
                complement) := by
      apply Finset.sum_congr rfl
      intro selected _
      apply Finset.sum_congr rfl
      intro complement _
      apply Probability.avg_eq_of_const
      intro static
      rw [← termOneD1FixedStaticK3RolePrefixSum_sq_eq_pairSum]
      exact congrArg (fun x : ℝ => x ^ 2)
        (termOneD1FixedStaticRolePrefixSum_K3Assemble data B F static
          selected complement)
    _ = ∑ role1 : TermOneD1RoleAssignment data V,
          ∑ role2 : TermOneD1RoleAssignment data V,
            termOneD1K3RolePairKernel data B F role1 role2 :=
      sum_avg_termOneD1FixedStaticK3RolePairSum_eq_sum_rolePairKernel data B F

open Boolean
/-- Diagonal normal form of the signed fiber-square mass: under `hb` it equals the sum over
roles of the static average of the squared role-prefix coefficient times the row-two mass
`avg_live (termOneD1CommonAmbientSplitRowFactor data F 2 static live)²`. The off-diagonal role
pairs contribute zero, and the row-two factor is evaluated by Parseval at fixed static
coordinates. -/
theorem termOneD1SignedFiberSquareMass_eq_sum_role_avg_prefixSq_mul_rowTwoMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (hb :
      data.form18Basis = data.migratedForm18Basis) :
    termOneD1SignedFiberSquareMass data B F =
      ∑ role : TermOneD1RoleAssignment data V,
        Probability.avg (fun static : HVertex (termOneD1StaticIndex data) V =>
          (termOneD1FixedStaticRolePrefixCoeff data B F static role) ^ 2 *
            Probability.avg (fun live : HVertex (termOneD1LiveIndex data) V =>
              (termOneD1CommonAmbientSplitRowFactor data F 2 static live) ^ 2)) := by
  rw [termOneD1SignedFiberSquareMass_eq_sum_rolePairKernel
    data B hB F hb]
  rw [sum_sum_termOneD1K3RolePairKernel_eq_sum_diagonal
    data hb B hB F]
  apply Finset.sum_congr rfl
  intro role _
  exact termOneD1K3RolePairKernel_diag_eq_avg_prefixSq_mul_rowTwoMass
    data B hB F role

open Boolean
/-- Frequency disintegration of the Term₁ aggregate, a step of the proof of Lemma 7.2. Under
`hb`, the signed third-role range aggregate equals the sum over roles of the static average of
the squared role-prefix coefficient times the row-two mass.

The proof writes the aggregate as a first/third pair sum, forms the M₁ pair into a signed
Fourier square at fixed static coordinates, and evaluates the M₃ factor by Parseval. -/
theorem termOneD1StaticLiveThirdRoleRangeAggregate_frequencyDisintegration
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (hb :
      data.form18Basis = data.migratedForm18Basis) :
    MainTheorem.StaticDecomposition.termOne_D1_staticLiveThirdRoleRangeAggregate
        data B F =
      ∑ role : TermOneD1RoleAssignment data V,
        Probability.avg (fun static : HVertex (termOneD1StaticIndex data) V =>
          (termOneD1FixedStaticRolePrefixCoeff data B F static role) ^ 2 *
            Probability.avg (fun live : HVertex (termOneD1LiveIndex data) V =>
              (termOneD1CommonAmbientSplitRowFactor data F 2 static live) ^ 2)) := by
  calc
    MainTheorem.StaticDecomposition.termOne_D1_staticLiveThirdRoleRangeAggregate
        data B F =
        ∑ x : termOneD1FirstPairIndex data V,
          termOneD1FirstPairCoeff data B F x *
            termOneD1RowTwoFixedStaticShiftedCompanionMass data B F x :=
      MainTheorem.SignedSquare.termOne_D1_staticLiveThirdRoleRangeAggregate_eq_fixedStaticShiftedCompanionMass
        data hb B hB F
    _ = termOneD1SignedFiberSquareMass data B F :=
      sum_termOneD1FirstPairCoeff_mul_fixedStaticCompanion_eq_signedFiberSq
        data B F
    _ = ∑ role : TermOneD1RoleAssignment data V,
          Probability.avg (fun static : HVertex (termOneD1StaticIndex data) V =>
            (termOneD1FixedStaticRolePrefixCoeff data B F static role) ^ 2 *
              Probability.avg (fun live : HVertex (termOneD1LiveIndex data) V =>
                (termOneD1CommonAmbientSplitRowFactor data F 2 static live) ^ 2)) :=
      termOneD1SignedFiberSquareMass_eq_sum_role_avg_prefixSq_mul_rowTwoMass
        data B hB F hb

open Boolean
/-- Normalized right-hand witness for Lemma 7.2: there are a finite nonempty type `Right` and a
nonnegative `psi` on prefix/shared keys such that the key average of the prefix first factor
times `avg (psi key)` equals the prefix average of the shared-frequency sum of the prefix first
factor times the M₃ submass `termOneD1M3FixedStaticSharedFrequencyMass`, and the global average
of `psi` is at most the average of `termOne_D1_rowTwoSq`. The witness is
`|Shared| · m3(shared)`; the factor `|Shared|` converts the shared average into the paper's
unnormalized shared-frequency sum. -/
theorem termOneD1M3FixedStaticSharedFrequencyMass_exists_prefixSharedRight
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) :
    ∃ Right : Type v, ∃ instRight : Fintype Right,
      ∃ nonemptyRight : Nonempty Right,
      letI : Fintype Right := instRight
      letI : Nonempty Right := nonemptyRight
      ∃ psi : TermOneD1PrefixSharedKey data V → Right → ℝ,
        (∀ key right, 0 ≤ psi key right) ∧
          Probability.avg
              (fun key : TermOneD1PrefixSharedKey data V =>
                termOneD1PrefixFirstFactor data B F key.1 key.2 *
                  Probability.avg (psi key)) =
            Probability.avg
              (fun pref : HVertex (Fin (termOneD1PrefixLength data)) V =>
                ∑ shared :
                    Eq29.ClearedFrequency.TermOneShared V
                      data.HN.carriers.sigma1 data.HN.carriers.sigma2
                      data.HN.carriers.d0Right,
                  termOneD1PrefixFirstFactor data B F pref shared *
                    termOneD1M3FixedStaticSharedFrequencyMass data B F shared) ∧
          Probability.avg
              (fun x : TermOneD1PrefixSharedKey data V × Right =>
                psi x.1 x.2) ≤
            Probability.avg
              (fun right : HVertex (Fin (Fintype.card data.form18BasisIndex)) V =>
                MainTheorem.StaticDecomposition.termOne_D1_rowTwoSq data F right) := by
  classical
  let Prefix := HVertex (Fin (termOneD1PrefixLength data)) V
  let Shared :=
    Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right
  let Key := Prefix × Shared
  let m3 : Shared → ℝ := fun shared =>
    termOneD1M3FixedStaticSharedFrequencyMass data B F shared
  let psi : Key → Key → ℝ := fun key _ =>
    (Fintype.card Shared : ℝ) * m3 key.2
  refine ⟨Key, inferInstance, inferInstance, psi, ?_, ?_, ?_⟩
  · intro key _
    unfold psi m3 termOneD1M3FixedStaticSharedFrequencyMass
    apply mul_nonneg (Nat.cast_nonneg _)
    exact Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Probability.avg_nonneg fun _ => sq_nonneg _
  · calc
      Probability.avg (fun key : Key =>
          termOneD1PrefixFirstFactor data B F key.1 key.2 *
            Probability.avg (psi key)) =
        Probability.avg (fun key : Prefix × Shared =>
          (Fintype.card Shared : ℝ) *
            (termOneD1PrefixFirstFactor data B F key.1 key.2 * m3 key.2)) := by
              apply Probability.avg_eq_of_const
              intro key
              rw [Probability.avg_const]
              ring
      _ = Probability.avg (fun pref : Prefix =>
          ∑ shared : Shared,
            termOneD1PrefixFirstFactor data B F pref shared * m3 shared) := by
              exact (Appendix.avg_sum_eq_product_avg_scaled
                (fun pref shared =>
                  termOneD1PrefixFirstFactor data B F pref shared *
                    m3 shared)).symm
  · calc
      Probability.avg (fun x : Key × Key => psi x.1 x.2) =
          Probability.avg (fun key : Key => (Fintype.card Shared : ℝ) * m3 key.2) := by
            rw [Probability.avg_prod_eq_avg_avg]
            apply Probability.avg_eq_of_const
            intro key
            rw [Probability.avg_const]
      _ = Probability.avg (fun pref : Prefix => ∑ shared : Shared, m3 shared) := by
            exact (Appendix.avg_sum_eq_product_avg_scaled
              (fun _ shared => m3 shared)).symm
      _ = ∑ shared : Shared, m3 shared := by
            rw [Probability.avg_const]
      _ ≤ Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2) := by
            exact sum_termOneD1M3FixedStaticSharedFrequencyMass_le_zoomAvgSq
              data B hB F
      _ = Probability.avg
          (fun right : HVertex (Fin (Fintype.card data.form18BasisIndex)) V =>
            MainTheorem.StaticDecomposition.termOne_D1_rowTwoSq data F right) := by
            exact (MainTheorem.StaticDecomposition.termOne_D1_rowTwoSq_avg_eq_zoomAvgSq
              data F).symm



end Grassmann.Pseudorandom
