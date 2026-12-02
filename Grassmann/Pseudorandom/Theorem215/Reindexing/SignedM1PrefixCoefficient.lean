import Grassmann.Pseudorandom.Theorem215.Reindexing.FixedStaticPrefixInversion

/-!
# Signed M₁ prefix coefficient and diagonality of the role-pair kernels

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), the bound on `Term₁` of equation (30), which pairs `λ₁`
on `M₁` (Lean row `0`) with `λ₃` on `M₃` (Lean row `2`, "row two"). The `termOneD1…`
declarations work in the §7 split of the coordinates of basis (26) into *live* ones (the `K_s`
variables on which the factors are Fourier-expanded) and *static* ones (held fixed). A *role*
`(shared,left)` is a pair of frequency blocks of (29), `shared = (W, Y, D)` and
`left = (Q, N, P, T)`. The file defines the signed
M₁ prefix coefficient `termOneD1FixedStaticRolePrefixCoeff` of a fixed static assignment and a
role, and the M₃ autocorrelation `termOneD1RowTwoFixedStaticRoleAutocorrelation`
between two role translations. It computes the diagonal masses of both, shows that distinct
roles give zero autocorrelation, and concludes that the role-pair kernel sum is diagonal
(`sum_sum_termOneD1K3RolePairKernel_eq_sum_diagonal`). It also writes the kernels with the
expectation over the prefix (the `s`-block of Lemma 3.20), the M₁ static tail `Qt` (its
`t`-block, the static coordinates private to `M₁`) and the remaining static kernel coordinate
in the order used in the paper.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/-- The signed M₁ prefix coefficient of a fixed static assignment and a `(shared,left)` role:
the Fourier coefficient, at the role frequency `(shared, left)`, of the zoom-level table restricted
to the prefix and `Qt` values `(a, Qt)` that the static source layout reads from `static`. -/
noncomputable def termOneD1FixedStaticRolePrefixCoeff
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V)
    (role : TermOneD1RoleAssignment data V) : ℝ :=
  prefixFourierCoefficientFunction B
    (fun y => theorem213ZoomLevelTable F idx
      (finTupleCast (termOnePrefixRankLayout_data data)
        (Fin.append (termOneD1StaticSourceLayout data static).1.1 y)))
    (Fin.append (termOneSharedTail role.1) (termOneLeftTail role.2))
    (termOneD1StaticSourceLayout data static).1.2

open Boolean
/-- On the static fiber `(a, Qt, kernel)` (prefix, M₁ static tail, remaining kernel coordinate),
the M₁ prefix coefficient is the prefix Fourier coefficient at `Qt` of the zoom-level table with
prefix `a`. In particular it does not depend on `kernel`. -/
theorem termOneD1FixedStaticRolePrefixCoeff_kernelEquiv_symm
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (a : HVertex (Fin (termOneD1PrefixLength data)) V)
    (Qt : HVertex
      (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar)) V)
    (kernel : TermOneD1StaticPrefixTailKernel (V := V) data hb)
    (role : TermOneD1RoleAssignment data V) :
    termOneD1FixedStaticRolePrefixCoeff data B F
        ((termOneD1StaticPrefixTailKernelEquiv data hb).symm
          ((a, Qt), kernel)) role =
      prefixFourierCoefficientFunction B
        (fun y => theorem213ZoomLevelTable F idx
          (finTupleCast (termOnePrefixRankLayout_data data)
            (Fin.append a y)))
        (Fin.append (termOneSharedTail role.1) (termOneLeftTail role.2)) Qt := by
  have hvalues := termOneD1StaticPrefixTailValues_kernelEquiv_symm
    data hb (a, Qt) kernel
  have ha := congrArg Prod.fst hvalues
  have hQt := congrArg Prod.snd hvalues
  unfold termOneD1StaticPrefixTailValues at ha hQt
  unfold termOneD1FixedStaticRolePrefixCoeff
  rw [ha, hQt]

open Boolean
/-- The M₁ diagonal of the Term₁ variable batch equals the prefix-parametrized first factor, for
every value of the remaining static kernel coordinate. -/
theorem avg_Qt_sum_left_fixedStaticRolePrefixCoeff_kernelEquiv_symm_sq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (a : HVertex (Fin (termOneD1PrefixLength data)) V)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (kernel : TermOneD1StaticPrefixTailKernel (V := V) data hb) :
    Probability.avg
        (fun Qt : HVertex
            (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.v + data.HN.carriers.gammaBar)) V =>
          ∑ left :
              Eq29.ClearedFrequency.TermOneLeft V
                data.HN.carriers.psi7a data.HN.carriers.delta1
                data.HN.carriers.phi5 data.HN.carriers.phi6,
            (termOneD1FixedStaticRolePrefixCoeff data B F
              ((termOneD1StaticPrefixTailKernelEquiv data hb).symm
                ((a, Qt), kernel)) (shared, left)) ^ 2) =
      termOneD1PrefixFirstFactor data B F a shared := by
  have hprefix :
      (fun y => theorem213ZoomLevelTable F idx
        (finTupleCast (termOnePrefixRankLayout_data data)
          (Fin.append a y))) =
        lemma320PrefixFunction
          (recastTupleFunction (termOneD1PrefixZoomLength data) F) a := by
    funext y
    have hrank := zoomLevel_rankCast (termOnePrefixRankLayout_data data)
      (recastTupleFunction (termOneD1PrefixZoomLength data) F)
      (Fin.append a y)
    rw [recastTupleFunction_recastTupleFunction] at hrank
    unfold theorem213ZoomLevelTable lemma320PrefixFunction
    exact hrank
  simp_rw [termOneD1FixedStaticRolePrefixCoeff_kernelEquiv_symm
    data hb B F]
  rw [hprefix]
  rw [termOneD1PrefixFirstFactor_eq_avg_prefixTailFiberMass]
  apply Probability.avg_eq_of_const
  intro Qt
  rfl

open Boolean
/-- The M₃ diagonal of the Term₁ K₃ variable batch equals the fixed-static row-two square mass.
The proof reindexes by the K₃ target/complement assembly and the role translation, then applies
Parseval. -/
theorem sum_K3_fixedStaticRowTwoShiftedCoeff_sq_eq_avg_live_sq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V)
    (role : TermOneD1RoleAssignment data V) :
    (∑ selected : TermOneD1K3SelectedAssignment data V,
      ∑ complement : TermOneD1K3ComplementAssignment data V,
        (termOneD1RowTwoFixedStaticLiveCoeff data B F static
          (fun live =>
            eq29ClearedK3TargetPAssemble
                data.HN.carriers.sigma1 data.HN.carriers.sigma2
                data.HN.carriers.sigma3 data.HN.carriers.sigma4
                data.HN.carriers.phi5 data.HN.carriers.phi6
                data.HN.carriers.psi7a data.HN.carriers.d0Right
                data.HN.carriers.delta1 selected complement live +
              termOneD1RoleLiveShift data role live)) ^ 2) =
      Probability.avg (fun live : HVertex (termOneD1LiveIndex data) V =>
        (termOneD1CommonAmbientSplitRowFactor data F 2 static live) ^ 2) := by
  classical
  let shift := termOneD1RoleLiveShift data role
  let H : HVertex (termOneD1LiveIndex data) V → ℝ := fun live =>
    termOneD1CommonAmbientSplitRowFactor data F 2 static live
  let G : (termOneD1LiveIndex data → V) → ℝ := fun liveFreq =>
    (fourierCoeff B H (fun live => liveFreq live + shift live)) ^ 2
  calc
    (∑ selected : TermOneD1K3SelectedAssignment data V,
      ∑ complement : TermOneD1K3ComplementAssignment data V,
        G (eq29ClearedK3TargetPAssemble
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4
          data.HN.carriers.phi5 data.HN.carriers.phi6
          data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1 selected complement)) =
        ∑ liveFreq : termOneD1LiveIndex data → V, G liveFreq := by
      exact (sum_cleanKVariableIndex_eq_sum_K3TargetP_complement
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.phi5 data.HN.carriers.phi6
        data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1 G).symm
    _ = ∑ liveFreq : termOneD1LiveIndex data → V,
          (fourierCoeff B H liveFreq) ^ 2 := by
      exact sum_add_right_eq_sum shift
        (fun liveFreq => (fourierCoeff B H liveFreq) ^ 2)
    _ = Probability.avg (fun live : HVertex (termOneD1LiveIndex data) V =>
          (H live) ^ 2) := sum_fourierCoeff_sq_eq_avg_sq B hB H

open Boolean
/-- The M₃ fixed-static live-frequency autocorrelation between the translations of the live
frequency by two Term₁ roles. -/
noncomputable def termOneD1RowTwoFixedStaticRoleAutocorrelation
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V)
    (role1 role2 : TermOneD1RoleAssignment data V) : ℝ :=
  ∑ liveFreq : termOneD1LiveIndex data → V,
    termOneD1RowTwoFixedStaticLiveCoeff data B F static
        (fun live => liveFreq live + termOneD1RoleLiveShift data role1 live) *
      termOneD1RowTwoFixedStaticLiveCoeff data B F static
        (fun live => liveFreq live + termOneD1RoleLiveShift data role2 live)

open Boolean
/-- Distinct Term₁ roles have disjoint translated M₃ Fourier support on every
fixed static fiber. -/
theorem termOneD1RowTwoFixedStaticRoleAutocorrelation_eq_zero_of_ne
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V)
    (role1 role2 : TermOneD1RoleAssignment data V)
    (hne : role1 ≠ role2) :
    termOneD1RowTwoFixedStaticRoleAutocorrelation data B F static role1 role2 =
      0 := by
  classical
  unfold termOneD1RowTwoFixedStaticRoleAutocorrelation
  apply Finset.sum_eq_zero
  intro liveFreq _
  by_cases h1 : termOneD1RowTwoFixedStaticLiveCoeff data B F static
      (fun live => liveFreq live + termOneD1RoleLiveShift data role1 live) = 0
  · rw [h1, zero_mul]
  by_cases h2 : termOneD1RowTwoFixedStaticLiveCoeff data B F static
      (fun live => liveFreq live + termOneD1RoleLiveShift data role2 live) = 0
  · rw [h2, mul_zero]
  exact False.elim (hne
    (termOneD1RowTwoFixedStaticLiveCoeff_pair_ne_zero_imp_roles_eq
      data hb B hB F static liveFreq role1 role2 h1 h2))

open Boolean
/-- The diagonal fixed-static M₃ autocorrelation equals the row-two live square mass, for every
translating Term₁ role. -/
theorem termOneD1RowTwoFixedStaticRoleAutocorrelation_diag_eq_avg_live_sq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V)
    (role : TermOneD1RoleAssignment data V) :
    termOneD1RowTwoFixedStaticRoleAutocorrelation data B F static role role =
      Probability.avg (fun live : HVertex (termOneD1LiveIndex data) V =>
        (termOneD1CommonAmbientSplitRowFactor data F 2 static live) ^ 2) := by
  classical
  let shift := termOneD1RoleLiveShift data role
  let H : HVertex (termOneD1LiveIndex data) V → ℝ := fun live =>
    termOneD1CommonAmbientSplitRowFactor data F 2 static live
  unfold termOneD1RowTwoFixedStaticRoleAutocorrelation
  change (∑ liveFreq : termOneD1LiveIndex data → V,
      fourierCoeff B H (fun live => liveFreq live + shift live) *
        fourierCoeff B H (fun live => liveFreq live + shift live)) = _
  calc
    _ = ∑ liveFreq : termOneD1LiveIndex data → V,
          (fourierCoeff B H (fun live => liveFreq live + shift live)) ^ 2 := by
        simp only [pow_two]
    _ = ∑ liveFreq : termOneD1LiveIndex data → V,
          (fourierCoeff B H liveFreq) ^ 2 := by
        exact sum_add_right_eq_sum shift
          (fun liveFreq => (fourierCoeff B H liveFreq) ^ 2)
    _ = Probability.avg (fun live : HVertex (termOneD1LiveIndex data) V =>
          (H live) ^ 2) := sum_fourierCoeff_sq_eq_avg_sq B hB H

open Boolean
/-- Signed Fubini form of a Term₁ role kernel: it is the static average of the product of the two
M₁ prefix coefficients times the M₃ autocorrelation of the two roles. -/
theorem termOneD1K3RolePairKernel_eq_avg_prefixPair_mul_m3Autocorrelation
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (role1 role2 : TermOneD1RoleAssignment data V) :
    termOneD1K3RolePairKernel data B F role1 role2 =
      Probability.avg (fun static : HVertex (termOneD1StaticIndex data) V =>
        termOneD1FixedStaticRolePrefixCoeff data B F static role1 *
          termOneD1FixedStaticRolePrefixCoeff data B F static role2 *
            termOneD1RowTwoFixedStaticRoleAutocorrelation data B F static
              role1 role2) := by
  classical
  rw [termOneD1K3RolePairKernel_eq_liveShiftedAutocorrelation]
  rw [← Probability.avg_sum_comm]
  apply Probability.avg_eq_of_const
  intro static
  unfold termOneD1FixedStaticRolePrefixCoeff
    termOneD1RowTwoFixedStaticRoleAutocorrelation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro liveFreq _
  ring

open Boolean
/-- Off-diagonal Term₁ role-pair kernels vanish: for `role1 ≠ role2` the kernel is `0`. -/
theorem termOneD1K3RolePairKernel_eq_zero_of_ne
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (role1 role2 : TermOneD1RoleAssignment data V)
    (hne : role1 ≠ role2) :
    termOneD1K3RolePairKernel data B F role1 role2 = 0 := by
  rw [termOneD1K3RolePairKernel_eq_avg_prefixPair_mul_m3Autocorrelation]
  rw [← Probability.avg_const
    (α := HVertex (termOneD1StaticIndex data) V) (0 : ℝ)]
  apply Probability.avg_eq_of_const
  intro static
  rw [termOneD1RowTwoFixedStaticRoleAutocorrelation_eq_zero_of_ne
    data hb B hB F static role1 role2 hne]
  ring

open Boolean
/-- A diagonal Term₁ role kernel is the static average of its squared M₁ prefix coefficient
times the fixed-static row-two live square mass. -/
theorem termOneD1K3RolePairKernel_diag_eq_avg_prefixSq_mul_rowTwoMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (role : TermOneD1RoleAssignment data V) :
    termOneD1K3RolePairKernel data B F role role =
      Probability.avg (fun static : HVertex (termOneD1StaticIndex data) V =>
        (termOneD1FixedStaticRolePrefixCoeff data B F static role) ^ 2 *
          Probability.avg (fun live : HVertex (termOneD1LiveIndex data) V =>
            (termOneD1CommonAmbientSplitRowFactor data F 2 static live) ^ 2)) := by
  rw [termOneD1K3RolePairKernel_eq_avg_prefixPair_mul_m3Autocorrelation]
  apply Probability.avg_eq_of_const
  intro static
  rw [termOneD1RowTwoFixedStaticRoleAutocorrelation_diag_eq_avg_live_sq
    data B hB F static role]
  ring

open Boolean
/-- The double sum of Term₁ role-pair kernels over ordered role pairs equals the sum of its
diagonal terms. -/
theorem sum_sum_termOneD1K3RolePairKernel_eq_sum_diagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) :
    (∑ role1 : TermOneD1RoleAssignment data V,
        ∑ role2 : TermOneD1RoleAssignment data V,
          termOneD1K3RolePairKernel data B F role1 role2) =
      ∑ role : TermOneD1RoleAssignment data V,
        termOneD1K3RolePairKernel data B F role role := by
  classical
  apply Finset.sum_congr rfl
  intro role1 _
  rw [Finset.sum_eq_single role1]
  · intro role2 _ hne
    exact termOneD1K3RolePairKernel_eq_zero_of_ne
      data hb B hB F role1 role2 (Ne.symm hne)
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ role1))

open Boolean
/-- Disintegration of one signed Term₁ role-pair kernel along the prefix, the M₁ static tail
`Qt` and the remaining static kernel coordinate. This is the expectation order of Lemma 7.2:
the `Qt` average is available for the M₁ diagonal, and the kernel coordinate stays inside the M₃
autocorrelation. -/
theorem termOneD1K3RolePairKernel_eq_avg_prefix_tail_kernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (role1 role2 : TermOneD1RoleAssignment data V) :
    termOneD1K3RolePairKernel data B F role1 role2 =
      Probability.avg
        (fun a : HVertex (Fin (termOneD1PrefixLength data)) V =>
          Probability.avg
            (fun Qt : HVertex
                (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
                  data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                  data.HN.carriers.v + data.HN.carriers.gammaBar)) V =>
              Probability.avg
                (fun kernel :
                    TermOneD1StaticPrefixTailKernel (V := V) data hb =>
                  let static :=
                    (termOneD1StaticPrefixTailKernelEquiv data hb).symm
                      ((a, Qt), kernel)
                  termOneD1FixedStaticRolePrefixCoeff data B F static role1 *
                    termOneD1FixedStaticRolePrefixCoeff data B F static role2 *
                      termOneD1RowTwoFixedStaticRoleAutocorrelation data B F
                        static role1 role2))) := by
  rw [termOneD1K3RolePairKernel_eq_avg_prefixPair_mul_m3Autocorrelation]
  exact avg_termOneD1Static_eq_avg_prefix_tail_kernel data hb
    (fun static =>
      termOneD1FixedStaticRolePrefixCoeff data B F static role1 *
        termOneD1FixedStaticRolePrefixCoeff data B F static role2 *
          termOneD1RowTwoFixedStaticRoleAutocorrelation data B F static
            role1 role2)

open Boolean
/-- The double sum of Term₁ role-pair kernels written as the static average of the role-pair sum
of M₁ prefix products times M₃ autocorrelations (Lemma 7.2). -/
theorem sum_sum_termOneD1K3RolePairKernel_eq_avg_rolePairAutocorrelation
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    (∑ role1 : TermOneD1RoleAssignment data V,
      ∑ role2 : TermOneD1RoleAssignment data V,
        termOneD1K3RolePairKernel data B F role1 role2) =
      Probability.avg (fun static : HVertex (termOneD1StaticIndex data) V =>
        ∑ role1 : TermOneD1RoleAssignment data V,
          ∑ role2 : TermOneD1RoleAssignment data V,
            termOneD1FixedStaticRolePrefixCoeff data B F static role1 *
              termOneD1FixedStaticRolePrefixCoeff data B F static role2 *
                termOneD1RowTwoFixedStaticRoleAutocorrelation data B F static
                  role1 role2) := by
  simp_rw [termOneD1K3RolePairKernel_eq_avg_prefixPair_mul_m3Autocorrelation]
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro role1 _
  rw [Probability.avg_sum_comm]

open Boolean
/-- The double sum of Term₁ role-pair kernels in the expectation order of Lemma 7.2: the prefix
average is outermost, then the M₁ static tail `Qt`, and the remaining static kernel coordinate
stays with the M₃ autocorrelation. -/
theorem sum_sum_termOneD1K3RolePairKernel_eq_avg_prefix_tail_kernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    (∑ role1 : TermOneD1RoleAssignment data V,
      ∑ role2 : TermOneD1RoleAssignment data V,
        termOneD1K3RolePairKernel data B F role1 role2) =
      Probability.avg
        (fun a : HVertex (Fin (termOneD1PrefixLength data)) V =>
          Probability.avg
            (fun Qt : HVertex
                (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
                  data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                  data.HN.carriers.v + data.HN.carriers.gammaBar)) V =>
              Probability.avg
                (fun kernel :
                    TermOneD1StaticPrefixTailKernel (V := V) data hb =>
                  let static :=
                    (termOneD1StaticPrefixTailKernelEquiv data hb).symm
                      ((a, Qt), kernel)
                  ∑ role1 : TermOneD1RoleAssignment data V,
                    ∑ role2 : TermOneD1RoleAssignment data V,
                      termOneD1FixedStaticRolePrefixCoeff data B F static role1 *
                        termOneD1FixedStaticRolePrefixCoeff data B F static role2 *
                          termOneD1RowTwoFixedStaticRoleAutocorrelation data B F
                            static role1 role2))) := by
  rw [sum_sum_termOneD1K3RolePairKernel_eq_avg_rolePairAutocorrelation]
  exact avg_termOneD1Static_eq_avg_prefix_tail_kernel data hb
    (fun static =>
      ∑ role1 : TermOneD1RoleAssignment data V,
        ∑ role2 : TermOneD1RoleAssignment data V,
          termOneD1FixedStaticRolePrefixCoeff data B F static role1 *
            termOneD1FixedStaticRolePrefixCoeff data B F static role2 *
              termOneD1RowTwoFixedStaticRoleAutocorrelation data B F static
                role1 role2)


end Grassmann.Pseudorandom
