import Grassmann.Pseudorandom.Theorem215.Reindexing.SignedPrefixFrequencyCollapse

/-!
# Fourier inversion over the prefix in `Term₁`, and the role kernel

Identities from the proof of Lemma 7.2 (the bound on `Term₁` in Theorem 2.15) of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006), at a fixed assignment `static` of the static coordinates. `Term₁` of equation (30)
pairs `λ₁` (matrix `M₁`, Lean row `0`) with `λ₃` (`M₃`, Lean row `2`). In §7 the coordinates of
basis (26) are split into *live* ones, the `K_s` variables on which the `λ_s` are
Fourier-expanded, and *static* ones, held fixed; the `termOneD1…` declarations work in this
static/live split of `Term₁`. A *role* is a pair `(shared, left)` of frequency blocks of (29):
`shared = (W, Y, D)` on `Σ₁, Σ₂, Δ₀''` and `left = (Q, N, P, T)` on `Δ₀', Δ₁, Φ₅, Φ₆` (the `p`-
and `q`-blocks of Lemma 3.20). A role translates a live frequency by `termOneD1RoleLiveShift`.
`K₁` and `K₃ = (a, (p+q)_{Δ₀∪Δ₁})` are the live variables of `M₁` and `M₃`.

## Main results

* `termOneD1FixedStaticSignedLiveSum_eq_rolePrefixSum`: after Fourier inversion over the prefix
  and static-tail coordinates, the signed sum at a fixed static assignment is a sum over roles.
* `termOneD1RowTwoFixedStaticLiveCoeff_pair_ne_zero_imp_roles_eq`: if the `M₃` live
  coefficient is nonzero at two role translates of the same frequency, the roles are equal.
* `termOneD1FixedStaticK3RolePrefixSum_sq_eq_pairSum`: the square of the role sum, with the live
  frequency split along the `K₃` coordinates, expanded over pairs of roles.
* `termOneD1K3RolePairKernel_sq_le_diagonal_mul_diagonal`: Cauchy–Schwarz for the kernel
  `termOneD1K3RolePairKernel` on pairs of roles, and its expression as an autocorrelation of
  translated `M₃` coefficients (`termOneD1K3RolePairKernel_eq_liveShiftedAutocorrelation`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/-- The role sum `termOneD1RolePrefixFourierSum` at the static assignment `static`, weighted at
the role `(shared, left)` by the `M₃` live coefficient `termOneD1RowTwoFixedStaticLiveCoeff` at
the frequency `liveFreq` translated by the live frequency of that role. -/
noncomputable def termOneD1FixedStaticRolePrefixSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V)
    (liveFreq : termOneD1LiveIndex data → V) : ℝ :=
  termOneD1RolePrefixFourierSum data B F static (fun shared left =>
    termOneD1RowTwoFixedStaticLiveCoeff data B F static
      (fun live => liveFreq live +
        termOneLiveFreqOfRoles data shared left
          ({ Z := 0, B := 0 } :
            Eq29.ClearedFrequency.TermOneFreq V
              data.HN.carriers.sigma3 data.HN.carriers.sigma4) live))

open Boolean
/-- At each static assignment and live frequency, the signed sum
`termOneD1FixedStaticSignedLiveSum` equals the role sum `termOneD1FixedStaticRolePrefixSum`.

The proof splits the sum into the coordinates `(pref, Qt, shared, left)` and applies Fourier
inversion over the prefix and static-tail coordinates, leaving the sum over roles.
-/
theorem termOneD1FixedStaticSignedLiveSum_eq_rolePrefixSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V)
    (liveFreq : termOneD1LiveIndex data → V) :
    termOneD1FixedStaticSignedLiveSum data B F static liveFreq =
      termOneD1FixedStaticRolePrefixSum data B F static liveFreq := by
  classical
  let g := fun
      (shared : Eq29.ClearedFrequency.TermOneShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.d0Right)
      (left : Eq29.ClearedFrequency.TermOneLeft V
        data.HN.carriers.psi7a data.HN.carriers.delta1
        data.HN.carriers.phi5 data.HN.carriers.phi6) =>
    termOneD1RowTwoFixedStaticLiveCoeff data B F static
      (fun live => liveFreq live +
        termOneLiveFreqOfRoles data shared left
          ({ Z := 0, B := 0 } :
            Eq29.ClearedFrequency.TermOneFreq V
              data.HN.carriers.sigma3 data.HN.carriers.sigma4) live)
  calc
    termOneD1FixedStaticSignedLiveSum data B F static liveFreq =
        ∑ Qt : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.v + data.HN.carriers.gammaBar) → V,
          ∑ shared :
              Eq29.ClearedFrequency.TermOneShared V
                data.HN.carriers.sigma1 data.HN.carriers.sigma2
                data.HN.carriers.d0Right,
            ∑ left :
                Eq29.ClearedFrequency.TermOneLeft V
                  data.HN.carriers.psi7a data.HN.carriers.delta1
                  data.HN.carriers.phi5 data.HN.carriers.phi6,
              (∑ pref : Fin (termOneD1PrefixLength data) → V,
                fourierCoeff B (theorem213ZoomLevelTable F idx)
                    (termOneD1LayoutFrequency data ((pref, Qt), (shared, left))) *
                  hCharacter B
                    (termOneD1LayoutRowZeroStaticShift data
                      ((pref, Qt), (shared, left))) static) * g shared left := by
      unfold termOneD1FixedStaticSignedLiveSum termOneD1LayoutIndex
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro Qt _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro shared _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro left _
      rw [Finset.sum_mul]
    _ = termOneD1FixedStaticRolePrefixSum data B F static liveFreq := by
      change _ = termOneD1RolePrefixFourierSum data B F static g
      simp_rw [hCharacter_termOneD1LayoutRowZeroStaticShift]
      simp_rw [← termOneD1LayoutFrequency_staticSourceLayout]
      exact termOneD1_fixedStaticSignedSum_eq_rolePrefixFourierSum data B hB F
        (static := static) (g := g)

open Fourier.NormalForm in
/-- Assignments to the seven `K₃` coordinates `Eq29.ClearedK3Index`. -/
abbrev TermOneD1K3SelectedAssignment
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  Eq29.ClearedK3Index data.HN.carriers.sigma1
    data.HN.carriers.sigma2 data.HN.carriers.sigma3
    data.HN.carriers.sigma4 data.HN.carriers.psi7a
    data.HN.carriers.d0Right data.HN.carriers.delta1 → V

open Fourier.NormalForm in
/-- Assignments to the live coordinates outside the image of `eq29ClearedK3TargetP`. -/
abbrev TermOneD1K3ComplementAssignment
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  eq29ClearedK3TargetPComplement data.HN.carriers.sigma1
    data.HN.carriers.sigma2 data.HN.carriers.sigma3
    data.HN.carriers.sigma4 data.HN.carriers.phi5
    data.HN.carriers.phi6 data.HN.carriers.psi7a
    data.HN.carriers.d0Right data.HN.carriers.delta1 → V

open Fourier.NormalForm in
/-- A role: a pair of a shared block `(W, Y, D)` and a left block `(Q, N, P, T)` of Lemma 7.2. -/
abbrev TermOneD1RoleAssignment
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right ×
    Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6

open Fourier.NormalForm in
/-- Pairs of a prefix assignment (of length `termOneD1PrefixLength data`) and a shared block
`(W, Y, D)`; the index over which a maximum is taken in Lemma 7.2. -/
abbrev TermOneD1PrefixSharedKey
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  HVertex (Fin (termOneD1PrefixLength data)) V ×
    Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right

open Boolean
/-- The live frequency `termOneLiveFreqOfRoles` of a role `(shared, left)`, with residual
frequency `(Z, B) = 0`. -/
def termOneD1RoleLiveShift
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (role : TermOneD1RoleAssignment data V) :
    termOneD1LiveIndex data → V :=
  termOneLiveFreqOfRoles data role.1 role.2
    ({ Z := 0, B := 0 } :
      Eq29.ClearedFrequency.TermOneFreq V
        data.HN.carriers.sigma3 data.HN.carriers.sigma4)

open Boolean
/-- If the `M₃` live coefficient at a fixed static assignment is nonzero at both translates
`base + termOneD1RoleLiveShift role₁` and `base + termOneD1RoleLiveShift role₂`, then
`role₁ = role₂` (assuming `hb`, that `form18Basis` is basis (26)). The difference of the two
shifts lies in the image of the `K₁` coordinates and, by the Fourier support of `M₃`, in the
image of the `K₃` coordinates; these images intersect only in zero. -/
theorem termOneD1RowTwoFixedStaticLiveCoeff_pair_ne_zero_imp_roles_eq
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
    (base : termOneD1LiveIndex data → V)
    (role1 role2 : TermOneD1RoleAssignment data V)
    (hne1 : termOneD1RowTwoFixedStaticLiveCoeff data B F static
      (fun live => base live + termOneD1RoleLiveShift data role1 live) ≠ 0)
    (hne2 : termOneD1RowTwoFixedStaticLiveCoeff data B F static
      (fun live => base live + termOneD1RoleLiveShift data role2 live) ≠ 0) :
    role1 = role2 := by
  classical
  let freq0 :
      Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
        data.HN.carriers.sigma4 := { Z := 0, B := 0 }
  let u1 := termOneK1SourceOfRoles data role1.1 role1.2 freq0
  let u2 := termOneK1SourceOfRoles data role2.1 role2.2 freq0
  obtain ⟨T, hT⟩ :=
    termOneD1RowTwoFixedStaticLiveCoeff_pair_ne_zero_imp_exists_shiftSource
      data B hB F static base (termOneD1RoleLiveShift data role1)
        (termOneD1RoleLiveShift data role2) hne1 hne2
  have hshift :
      (fun live =>
          termOneD1RoleLiveShift data role1 live +
            termOneD1RoleLiveShift data role2 live) =
        dualFrequencyAction
          (eq29ClearedK1Map data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.sigma3
            data.HN.carriers.sigma4 data.HN.carriers.phi5
            data.HN.carriers.phi6 data.HN.carriers.psi7a
            data.HN.carriers.d0Right data.HN.carriers.delta1)
          (fun k => u1 k + u2 k) := by
    rw [dualFrequencyAction_add]
    unfold termOneD1RoleLiveShift u1 u2 freq0
    rw [termOneLiveFreqOfRoles_eq_dualFrequencyAction_K1Map,
      termOneLiveFreqOfRoles_eq_dualFrequencyAction_K1Map]
  have hm3 :
      dualFrequencyAction data.m3LiveCoeffMap T =
        dualFrequencyAction
          (eq29ClearedK3Map data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.sigma3
            data.HN.carriers.sigma4 data.HN.carriers.phi5
            data.HN.carriers.phi6 data.HN.carriers.psi7a
            data.HN.carriers.d0Right data.HN.carriers.delta1)
          (dualFrequencyAction data.m3K3SourceMap T) := by
    rw [m3LiveCoeffMap_eq_K3Map_comp data
      (Basis26.readsM3Block_of_migrated data hb),
      dualFrequencyAction_comp]
  have hintersect :
      (fun k => u1 k + u2 k) = 0 := by
    have heq :
        dualFrequencyAction
            (eq29ClearedK1Map data.HN.carriers.sigma1
              data.HN.carriers.sigma2 data.HN.carriers.sigma3
              data.HN.carriers.sigma4 data.HN.carriers.phi5
              data.HN.carriers.phi6 data.HN.carriers.psi7a
              data.HN.carriers.d0Right data.HN.carriers.delta1)
            (fun k => u1 k + u2 k) =
          dualFrequencyAction
            (eq29ClearedK3Map data.HN.carriers.sigma1
              data.HN.carriers.sigma2 data.HN.carriers.sigma3
              data.HN.carriers.sigma4 data.HN.carriers.phi5
              data.HN.carriers.phi6 data.HN.carriers.psi7a
              data.HN.carriers.d0Right data.HN.carriers.delta1)
            (dualFrequencyAction data.m3K3SourceMap T) := by
      rw [← hshift, ← hT, hm3]
    exact (dualFrequencyAction_K1Map_eq_K3Map_imp_eq_zero
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1 _ _ heq).1
  have hu : u1 = u2 :=
    (source_add_eq_zero_iff_eq_of_f2 u1 u2).mp hintersect
  have hroles := termOneK1SourceOfRoles_injective_roles data
    role1.1 role2.1 role1.2 role2.2 freq0 freq0 hu
  exact Prod.ext hroles.1 hroles.2

open Boolean
/-- The role sum `termOneD1RolePrefixFourierSum` with the live frequency assembled from a `K₃`
part `selected` and a complementary part `complement` by `eq29ClearedK3TargetPAssemble`, and
translated by the live frequency of each role. -/
noncomputable def termOneD1FixedStaticK3RolePrefixSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V)
    (selected : TermOneD1K3SelectedAssignment data V)
    (complement : TermOneD1K3ComplementAssignment data V) : ℝ :=
  termOneD1RolePrefixFourierSum data B F static (fun shared left =>
    termOneD1RowTwoFixedStaticLiveCoeff data B F static
      (fun live =>
        eq29ClearedK3TargetPAssemble data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.sigma3
            data.HN.carriers.sigma4 data.HN.carriers.phi5
            data.HN.carriers.phi6 data.HN.carriers.psi7a
            data.HN.carriers.d0Right data.HN.carriers.delta1
            selected complement live +
          termOneD1RoleLiveShift data (shared, left) live))

open Boolean
/-- The summand of `termOneD1FixedStaticK3RolePrefixSum` at one role: the prefix Fourier
coefficient of the role times the `M₃` live coefficient at the translated frequency. -/
noncomputable def termOneD1FixedStaticK3RoleSummand
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V)
    (selected : TermOneD1K3SelectedAssignment data V)
    (complement : TermOneD1K3ComplementAssignment data V)
    (role : TermOneD1RoleAssignment data V) : ℝ :=
  prefixFourierCoefficientFunction B
      (fun y => theorem213ZoomLevelTable F idx
        (finTupleCast (termOnePrefixRankLayout_data data)
          (Fin.append (termOneD1StaticSourceLayout data static).1.1 y)))
      (Fin.append (termOneSharedTail role.1) (termOneLeftTail role.2))
      (termOneD1StaticSourceLayout data static).1.2 *
    termOneD1RowTwoFixedStaticLiveCoeff data B F static
      (fun live =>
        eq29ClearedK3TargetPAssemble data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.sigma3
            data.HN.carriers.sigma4 data.HN.carriers.phi5
            data.HN.carriers.phi6 data.HN.carriers.psi7a
            data.HN.carriers.d0Right data.HN.carriers.delta1
            selected complement live +
          termOneD1RoleLiveShift data role live)

open Boolean
/-- The summand `termOneD1FixedStaticK3RoleSummand` of a fixed role, as a function of the `K₃`
part, the complementary part and the static assignment. Cauchy–Schwarz in Lemma 7.2 is applied
to these functions. -/
noncomputable def termOneD1K3RoleBatch
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (role : TermOneD1RoleAssignment data V) :
    TermOneD1K3SelectedAssignment data V →
      TermOneD1K3ComplementAssignment data V →
        HVertex (termOneD1StaticIndex data) V → ℝ :=
  fun selected complement static =>
    termOneD1FixedStaticK3RoleSummand data B F static selected complement role

open Boolean
/-- The sum over pairs of roles of the products of the summands
`termOneD1FixedStaticK3RoleSummand`. -/
noncomputable def termOneD1FixedStaticK3RolePairSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V)
    (selected : TermOneD1K3SelectedAssignment data V)
    (complement : TermOneD1K3ComplementAssignment data V) : ℝ :=
  ∑ role1 : TermOneD1RoleAssignment data V,
    ∑ role2 : TermOneD1RoleAssignment data V,
      termOneD1FixedStaticK3RoleSummand data B F static selected complement role1 *
        termOneD1FixedStaticK3RoleSummand data B F static selected complement role2

open Boolean
/-- The square of `termOneD1FixedStaticK3RolePrefixSum` equals the sum over pairs of roles
`termOneD1FixedStaticK3RolePairSum`. -/
theorem termOneD1FixedStaticK3RolePrefixSum_sq_eq_pairSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V)
    (selected : TermOneD1K3SelectedAssignment data V)
    (complement : TermOneD1K3ComplementAssignment data V) :
    (termOneD1FixedStaticK3RolePrefixSum data B F static selected complement) ^ 2 =
      termOneD1FixedStaticK3RolePairSum data B F static selected complement := by
  have hsum :
      termOneD1FixedStaticK3RolePrefixSum data B F static selected complement =
        ∑ role : TermOneD1RoleAssignment data V,
          termOneD1FixedStaticK3RoleSummand data B F static selected complement role := by
    unfold termOneD1FixedStaticK3RolePrefixSum
      termOneD1RolePrefixFourierSum termOneD1FixedStaticK3RoleSummand
    rw [Fintype.sum_prod_type]
  rw [hsum]
  exact finset_sum_sq_eq_sum_sum_mul _

/-- The inner product `∑_x ∑_y E_z[f x y z * g x y z]`: counting sums over `x` and `y`, and a
uniform average over `z`. -/
noncomputable def sumSumAvgInnerProduct
    {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (f g : X → Y → Z → ℝ) : ℝ :=
  ∑ x : X, ∑ y : Y, Probability.avg (fun z : Z => f x y z * g x y z)

open Boolean
/-- The inner product `sumSumAvgInnerProduct` of the batches `termOneD1K3RoleBatch` of two roles:
sums over the `K₃` and complementary parts, and an average over static assignments. -/
noncomputable def termOneD1K3RolePairKernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (role1 role2 : TermOneD1RoleAssignment data V) : ℝ :=
  sumSumAvgInnerProduct
    (termOneD1K3RoleBatch data B F role1)
    (termOneD1K3RoleBatch data B F role2)

/-- Cauchy–Schwarz for `sumSumAvgInnerProduct`: `⟨f, g⟩² ≤ ⟨f, f⟩ ⟨g, g⟩`. -/
theorem sum_sum_avg_mul_sq_le_sum_sum_avg_sq_mul_sum_sum_avg_sq
    {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Nonempty Z]
    (f g : X → Y → Z → ℝ) :
    (sumSumAvgInnerProduct f g) ^ 2 ≤
      sumSumAvgInnerProduct f f * sumSumAvgInnerProduct g g := by
  classical
  unfold sumSumAvgInnerProduct
  have hcard : (Fintype.card Z : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Z ≠ 0)
  have hcs :
      (∑ x : X, ∑ y : Y, ∑ z : Z, f x y z * g x y z) ^ 2 ≤
        (∑ x : X, ∑ y : Y, ∑ z : Z, (f x y z) ^ 2) *
          ∑ x : X, ∑ y : Y, ∑ z : Z, (g x y z) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (X × Y × Z))
      (fun xyz => f xyz.1 xyz.2.1 xyz.2.2)
      (fun xyz => g xyz.1 xyz.2.1 xyz.2.2)
    simpa only [Fintype.sum_prod_type] using h
  have havg (h : X → Y → Z → ℝ) :
      (∑ x : X, ∑ y : Y, Probability.avg (fun z : Z => h x y z)) =
        (∑ x : X, ∑ y : Y, ∑ z : Z, h x y z) /
          (Fintype.card Z : ℝ) := by
    unfold Probability.avg
    calc
      (∑ x : X, ∑ y : Y,
          (∑ z : Z, h x y z) / (Fintype.card Z : ℝ)) =
          ∑ x : X, (∑ y : Y, ∑ z : Z, h x y z) /
            (Fintype.card Z : ℝ) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_div]
      _ = (∑ x : X, ∑ y : Y, ∑ z : Z, h x y z) /
          (Fintype.card Z : ℝ) := by
        rw [Finset.sum_div]
  rw [havg, havg, havg]
  calc
    ((∑ x : X, ∑ y : Y, ∑ z : Z, f x y z * g x y z) /
          (Fintype.card Z : ℝ)) ^ 2 =
        (∑ x : X, ∑ y : Y, ∑ z : Z, f x y z * g x y z) ^ 2 /
          (Fintype.card Z : ℝ) ^ 2 := by
      field_simp [hcard]
    _ ≤
        ((∑ x : X, ∑ y : Y, ∑ z : Z, (f x y z) ^ 2) *
            ∑ x : X, ∑ y : Y, ∑ z : Z, (g x y z) ^ 2) /
          (Fintype.card Z : ℝ) ^ 2 := by
      exact div_le_div_of_nonneg_right hcs (sq_nonneg _)
    _ =
        ((∑ x : X, ∑ y : Y, ∑ z : Z, (f x y z) ^ 2) /
            (Fintype.card Z : ℝ)) *
          ((∑ x : X, ∑ y : Y, ∑ z : Z, (g x y z) ^ 2) /
            (Fintype.card Z : ℝ)) := by
      field_simp [hcard]
    _ =
        ((∑ x : X, ∑ y : Y, ∑ z : Z, f x y z * f x y z) /
            (Fintype.card Z : ℝ)) *
          ((∑ x : X, ∑ y : Y, ∑ z : Z, g x y z * g x y z) /
            (Fintype.card Z : ℝ)) := by
      simp only [pow_two]

open Boolean
/-- Cauchy–Schwarz for the role kernel: `K(role₁, role₂)² ≤ K(role₁, role₁) K(role₂, role₂)`. -/
theorem termOneD1K3RolePairKernel_sq_le_diagonal_mul_diagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (role1 role2 : TermOneD1RoleAssignment data V) :
    (termOneD1K3RolePairKernel data B F role1 role2) ^ 2 ≤
      termOneD1K3RolePairKernel data B F role1 role1 *
        termOneD1K3RolePairKernel data B F role2 role2 := by
  exact sum_sum_avg_mul_sq_le_sum_sum_avg_sq_mul_sum_sum_avg_sq
    (X := TermOneD1K3SelectedAssignment data V)
    (Y := TermOneD1K3ComplementAssignment data V)
    (Z := HVertex (termOneD1StaticIndex data) V)
    (termOneD1K3RoleBatch data B F role1)
    (termOneD1K3RoleBatch data B F role2)

open Boolean
/-- The role kernel `termOneD1K3RolePairKernel role₁ role₂` equals the sum over live frequencies
`liveFreq` of the average over static assignments of the product of the two role summands, each
with the `M₃` live coefficient at `liveFreq` translated by the live frequency of its role. -/
theorem termOneD1K3RolePairKernel_eq_liveShiftedAutocorrelation
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (role1 role2 : TermOneD1RoleAssignment data V) :
    termOneD1K3RolePairKernel data B F role1 role2 =
      ∑ liveFreq : termOneD1LiveIndex data → V,
        Probability.avg (fun static : HVertex (termOneD1StaticIndex data) V =>
          (prefixFourierCoefficientFunction B
              (fun y => theorem213ZoomLevelTable F idx
                (finTupleCast (termOnePrefixRankLayout_data data)
                  (Fin.append (termOneD1StaticSourceLayout data static).1.1 y)))
              (Fin.append (termOneSharedTail role1.1) (termOneLeftTail role1.2))
              (termOneD1StaticSourceLayout data static).1.2 *
            termOneD1RowTwoFixedStaticLiveCoeff data B F static
              (fun live => liveFreq live + termOneD1RoleLiveShift data role1 live)) *
          (prefixFourierCoefficientFunction B
              (fun y => theorem213ZoomLevelTable F idx
                (finTupleCast (termOnePrefixRankLayout_data data)
                  (Fin.append (termOneD1StaticSourceLayout data static).1.1 y)))
              (Fin.append (termOneSharedTail role2.1) (termOneLeftTail role2.2))
              (termOneD1StaticSourceLayout data static).1.2 *
            termOneD1RowTwoFixedStaticLiveCoeff data B F static
              (fun live => liveFreq live + termOneD1RoleLiveShift data role2 live))) := by
  classical
  unfold termOneD1K3RolePairKernel sumSumAvgInnerProduct
    termOneD1K3RoleBatch termOneD1FixedStaticK3RoleSummand
  let G : (termOneD1LiveIndex data → V) → ℝ := fun liveFreq =>
    Probability.avg (fun static : HVertex (termOneD1StaticIndex data) V =>
      (prefixFourierCoefficientFunction B
            (fun y => theorem213ZoomLevelTable F idx
              (finTupleCast (termOnePrefixRankLayout_data data)
                (Fin.append (termOneD1StaticSourceLayout data static).1.1 y)))
            (Fin.append (termOneSharedTail role1.1) (termOneLeftTail role1.2))
            (termOneD1StaticSourceLayout data static).1.2 *
          termOneD1RowTwoFixedStaticLiveCoeff data B F static
            (fun live => liveFreq live + termOneD1RoleLiveShift data role1 live)) *
        (prefixFourierCoefficientFunction B
            (fun y => theorem213ZoomLevelTable F idx
              (finTupleCast (termOnePrefixRankLayout_data data)
                (Fin.append (termOneD1StaticSourceLayout data static).1.1 y)))
            (Fin.append (termOneSharedTail role2.1) (termOneLeftTail role2.2))
            (termOneD1StaticSourceLayout data static).1.2 *
          termOneD1RowTwoFixedStaticLiveCoeff data B F static
            (fun live => liveFreq live + termOneD1RoleLiveShift data role2 live)))
  change
    (∑ selected : TermOneD1K3SelectedAssignment data V,
      ∑ complement : TermOneD1K3ComplementAssignment data V,
        G (eq29ClearedK3TargetPAssemble data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.sigma3
          data.HN.carriers.sigma4 data.HN.carriers.phi5
          data.HN.carriers.phi6 data.HN.carriers.psi7a
          data.HN.carriers.d0Right data.HN.carriers.delta1
          selected complement)) = ∑ liveFreq, G liveFreq
  exact (sum_cleanKVariableIndex_eq_sum_K3TargetP_complement
    data.HN.carriers.sigma1 data.HN.carriers.sigma2 data.HN.carriers.sigma3
    data.HN.carriers.sigma4 data.HN.carriers.phi5 data.HN.carriers.phi6
    data.HN.carriers.psi7a data.HN.carriers.d0Right data.HN.carriers.delta1 G).symm


end Grassmann.Pseudorandom
