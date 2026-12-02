import Grassmann.Pseudorandom.Lemma72.Kernel.Averaging
import Grassmann.Pseudorandom.Lemma72.Disintegration.StaticFiberProjection

/-!
# Lemma 7.2 shared-prefix submodule

In the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), the shared prefix in the conditional static average is a
linear constraint on a pair of raw (form-(18)) static assignments. This file defines the linear
prefix readout `termOneD1StaticPrefixLinear` and the prefix-difference map, identifies
`FullSharedPrefixPair` with the kernel of that map and counts it, and shows that the pulled-back
prefix frequency map is injective and that its characters sum to the number of prefixes times
the indicator of a common prefix. The kernel description is what the conditional Parseval step
on submodules needs.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- `tupleLinearMapActionLinear` evaluates to `tupleLinearMapAction`. -/
theorem tupleLinearMapActionLinear_apply_eq
    {κ ι : Type} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι]
    [AddCommGroup V] [Module F2 V]
    (A : (κ → F2) →ₗ[F2] (ι → F2))
    (x : HVertex ι V) (k : κ) :
    tupleLinearMapActionLinear A x k = tupleLinearMapAction A x k := by
  rfl

/-- The linear readout of the prefix from a raw Term1 static assignment. -/
noncomputable def termOneD1StaticPrefixLinear
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis) :
    HVertex (termOneD1StaticIndex data) V →ₗ[F2]
      HVertex (Fin (termOneD1PrefixLength data)) V :=
  (LinearMap.funLeft F2 V
      (Fin.castAdd
        (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.v + data.HN.carriers.gammaBar))).comp
    (tupleLinearMapActionLinear
      (termOneD1StaticPrefixTailFullRowRankMap data hb :
        (Fin (termOneD1PrefixStaticTailLength data) → F2) →ₗ[F2]
          (termOneD1StaticIndex data → F2)))

theorem termOneD1StaticPrefixLinear_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (static : HVertex (termOneD1StaticIndex data) V)
    (j : Fin (termOneD1PrefixLength data)) :
    termOneD1StaticPrefixLinear data hb static j =
      tupleLinearMapAction
        (termOneD1StaticPrefixTailFullRowRankMap data hb :
          (Fin (termOneD1PrefixStaticTailLength data) → F2) →ₗ[F2]
            (termOneD1StaticIndex data → F2)) static
        (Fin.castAdd _ j) := by
  simp only [termOneD1StaticPrefixLinear, LinearMap.comp_apply,
    LinearMap.funLeft_apply]
  exact tupleLinearMapActionLinear_apply_eq _ _ _

/-- The linear prefix readout agrees with the prefix component of the
prefix/tail/kernel equivalence `termOneD1StaticPrefixTailKernelEquiv`. -/
theorem termOneD1StaticPrefixLinear_eq_kernelEquivPrefix
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (static : HVertex (termOneD1StaticIndex data) V) :
    termOneD1StaticPrefixLinear data hb static =
      (termOneD1StaticPrefixTailKernelEquiv data hb static).1.1 := by
  rw [termOneD1StaticPrefixTailKernelEquiv_fst data hb static]
  funext j
  rw [termOneD1StaticPrefixLinear_apply]
  have hAction := congrFun
    (tupleLinearMapAction_termOneD1StaticPrefixTailFullRowRankMap
      data hb static) (Fin.castAdd _ j)
  rw [hAction]
  simp [termOneD1StaticPrefixTailValues, Fin.append]

/-- Every prefix occurs as the prefix of a raw Term1 static assignment. -/
theorem termOneD1StaticPrefixLinear_surjective
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis) :
    Function.Surjective
      (termOneD1StaticPrefixLinear (V := V) data hb) := by
  intro pref
  let split := termOneD1StaticPrefixTailKernelEquiv
    (V := V) data hb
  let static := split.symm ((pref, 0), 0)
  refine ⟨static, ?_⟩
  rw [termOneD1StaticPrefixLinear_eq_kernelEquivPrefix]
  change (split static).1.1 = pref
  rw [show split static = ((pref, 0), 0) by
    exact split.apply_symm_apply ((pref, 0), 0)]

/-- The linear map `(x, y) ↦ prefix(x) - prefix(y)`, whose kernel consists of the pairs with equal
prefix. -/
noncomputable def termOneD1StaticPairPrefixDifference
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis) :
    (HVertex (termOneD1StaticIndex data) V ×
        HVertex (termOneD1StaticIndex data) V) →ₗ[F2]
      HVertex (Fin (termOneD1PrefixLength data)) V where
  toFun pair :=
    termOneD1StaticPrefixLinear data hb pair.1 -
      termOneD1StaticPrefixLinear data hb pair.2
  map_add' first second := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    abel
  map_smul' scalar pair := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_sub]
    rw [RingHom.id_apply]

/-- Every prefix difference occurs for a pair of raw Term1 static assignments. -/
theorem termOneD1StaticPairPrefixDifference_surjective
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis) :
    Function.Surjective
      (termOneD1StaticPairPrefixDifference
        (V := V) data hb) := by
  intro pref
  obtain ⟨static, hstatic⟩ :=
    termOneD1StaticPrefixLinear_surjective data hb pref
  refine ⟨(static, 0), ?_⟩
  change termOneD1StaticPrefixLinear data hb static -
      termOneD1StaticPrefixLinear data hb 0 = pref
  rw [map_zero, sub_zero, hstatic]

/-- `FullSharedPrefixPair` is equivalent to the kernel of the linear prefix-difference map. -/
noncomputable def fullSharedPrefixPairEquivPrefixDifferenceKernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis) :
    FullSharedPrefixPair
        (termOneD1StaticPrefixTailKernelEquiv (V := V) data hb) ≃
      LinearMap.ker
        (termOneD1StaticPairPrefixDifference (V := V) data hb) where
  toFun pair := by
    refine ⟨pair.1, ?_⟩
    change termOneD1StaticPrefixLinear data hb pair.1.1 -
        termOneD1StaticPrefixLinear data hb pair.1.2 = 0
    rw [termOneD1StaticPrefixLinear_eq_kernelEquivPrefix]
    rw [termOneD1StaticPrefixLinear_eq_kernelEquivPrefix]
    exact sub_eq_zero.mpr pair.2
  invFun pair := by
    refine ⟨pair.1, ?_⟩
    have h := pair.2
    change termOneD1StaticPrefixLinear data hb pair.1.1 -
        termOneD1StaticPrefixLinear data hb pair.1.2 = 0 at h
    rw [termOneD1StaticPrefixLinear_eq_kernelEquivPrefix] at h
    rw [termOneD1StaticPrefixLinear_eq_kernelEquivPrefix] at h
    exact sub_eq_zero.mp h
  left_inv pair := by
    apply Subtype.ext
    rfl
  right_inv pair := by
    apply Subtype.ext
    rfl

/-- The number of pairs of raw Term1 static assignments is the number of pairs with a shared
prefix times the number of prefixes. -/
theorem card_termOneD1StaticPair_eq_sharedPrefix_mul_prefix
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis) :
    (Fintype.card
        (HVertex (termOneD1StaticIndex data) V ×
          HVertex (termOneD1StaticIndex data) V) : ℝ) =
      (Fintype.card
          (FullSharedPrefixPair
            (termOneD1StaticPrefixTailKernelEquiv
              (V := V) data hb)) : ℝ) *
        Fintype.card
          (HVertex (Fin (termOneD1PrefixLength data)) V) := by
  let difference := termOneD1StaticPairPrefixDifference
    (V := V) data hb
  have hsurjective : Function.Surjective difference :=
    termOneD1StaticPairPrefixDifference_surjective data hb
  have hcard := card_domain_eq_card_ker_mul_card_of_surjective
    difference hsurjective
  have hkernel :
      Fintype.card (LinearMap.ker difference) =
        Fintype.card
          (FullSharedPrefixPair
            (termOneD1StaticPrefixTailKernelEquiv
              (V := V) data hb)) := by
    exact Fintype.card_congr
      (fullSharedPrefixPairEquivPrefixDifferenceKernel
        data hb).symm
  rw [hkernel] at hcard
  exact hcard

/-- A prefix frequency pulled back to the raw Term1 static coordinates. -/
noncomputable def termOneD1StaticPrefixFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (frequency : HVertex (Fin (termOneD1PrefixLength data)) V) :
    HVertex (termOneD1StaticIndex data) V :=
  dualFrequencyAction
    (termOneD1StaticPrefixTailFullRowRankMap data hb :
      (Fin (termOneD1PrefixStaticTailLength data) → F2) →ₗ[F2]
        (termOneD1StaticIndex data → F2))
    (Fin.append frequency
      (0 : HVertex
        (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.v + data.HN.carriers.gammaBar)) V))

/-- The character of a pulled-back prefix frequency at a raw static assignment equals the
character of the prefix frequency at its prefix readout. -/
theorem hCharacter_termOneD1StaticPrefixFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V)
    (frequency : HVertex (Fin (termOneD1PrefixLength data)) V)
    (static : HVertex (termOneD1StaticIndex data) V) :
    hCharacter B
        (termOneD1StaticPrefixFrequency data hb frequency)
        static =
      hCharacter B frequency
        (termOneD1StaticPrefixLinear data hb static) := by
  unfold termOneD1StaticPrefixFrequency
  rw [← hCharacter_tupleLinearMapAction]
  rw [tupleLinearMapAction_termOneD1StaticPrefixTailFullRowRankMap
    data hb static]
  rw [hCharacter_append]
  simp only [prefixFrequency_append, tailFrequency_append]
  have hzero :
      hCharacter B
          (0 : HVertex
            (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.v + data.HN.carriers.gammaBar)) V)
          (termOneD1StaticSourceLayout data static).1.2 = 1 := by
    exact hCharacter_zero B _
  rw [hzero, mul_one]
  rw [termOneD1StaticPrefixLinear_eq_kernelEquivPrefix]
  rw [termOneD1StaticPrefixTailKernelEquiv_fst data hb static]
  rfl

/-- On a pair of raw static assignments with the same prefix, the product of the two characters of
a pulled-back prefix frequency is `1`. -/
theorem fullSharedPrefixPair_prefixFrequency_character_mul_eq_one
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V)
    (frequency : HVertex (Fin (termOneD1PrefixLength data)) V)
    (pair : FullSharedPrefixPair
      (termOneD1StaticPrefixTailKernelEquiv (V := V) data hb)) :
    hCharacter B
          (termOneD1StaticPrefixFrequency data hb frequency)
          pair.1.1 *
        hCharacter B
          (termOneD1StaticPrefixFrequency data hb frequency)
          pair.1.2 =
      1 := by
  rw [hCharacter_termOneD1StaticPrefixFrequency]
  rw [hCharacter_termOneD1StaticPrefixFrequency]
  rw [termOneD1StaticPrefixLinear_eq_kernelEquivPrefix]
  rw [termOneD1StaticPrefixLinear_eq_kernelEquivPrefix]
  rw [pair.2]
  rw [← pow_two, hCharacter_sq]

/-- For an orthogonal pairing, the pulled-back prefix frequency map is injective. -/
theorem termOneD1StaticPrefixFrequency_injective
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B) :
    Function.Injective
      (termOneD1StaticPrefixFrequency (V := V) data hb) := by
  intro first second heq
  by_contra hne
  have hcharacters
      (value : HVertex (Fin (termOneD1PrefixLength data)) V) :
      hCharacter B first value = hCharacter B second value := by
    obtain ⟨static, hstatic⟩ :=
      termOneD1StaticPrefixLinear_surjective data hb value
    calc
      hCharacter B first value =
          hCharacter B
            (termOneD1StaticPrefixFrequency
              (V := V) data hb first)
            static := by
        rw [hCharacter_termOneD1StaticPrefixFrequency, hstatic]
      _ = hCharacter B
            (termOneD1StaticPrefixFrequency
              (V := V) data hb second)
            static := by
        rw [heq]
      _ = hCharacter B second value := by
        rw [hCharacter_termOneD1StaticPrefixFrequency, hstatic]
  have hzero := avg_hCharacter_mul_eq_if_eq B hB first second
  rw [ite_eq_right hne] at hzero
  have hone :
      Probability.avg (fun value : HVertex
          (Fin (termOneD1PrefixLength data)) V =>
        hCharacter B first value * hCharacter B second value) = 1 := by
    calc
      _ = Probability.avg (fun _ : HVertex
          (Fin (termOneD1PrefixLength data)) V => (1 : ℝ)) := by
        apply Probability.avg_eq_of_const
        intro value
        rw [hcharacters value, ← pow_two, hCharacter_sq]
      _ = 1 := by
        simp [Probability.avg]
  exact zero_ne_one (hzero.symm.trans hone)

/-- The sum of the pulled-back prefix characters at a pair of raw Term1 static assignments is the
number of prefixes times the indicator that the two prefixes agree. -/
theorem sum_termOneD1StaticPrefixFrequency_characters_eq_sharedPrefix
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (first third : HVertex (termOneD1StaticIndex data) V) :
    (∑ frequency : HVertex (Fin (termOneD1PrefixLength data)) V,
        hCharacter B
            (termOneD1StaticPrefixFrequency data hb frequency)
            first *
          hCharacter B
            (termOneD1StaticPrefixFrequency data hb frequency)
            third) =
      (Fintype.card
          (HVertex (Fin (termOneD1PrefixLength data)) V) : ℝ) *
        if termOneD1StaticPrefixLinear data hb first =
            termOneD1StaticPrefixLinear data hb third then
          1
        else
          0 := by
  simp_rw [hCharacter_termOneD1StaticPrefixFrequency]
  exact sum_hCharacter_mul_hCharacter_eq_card_mul_if B hB _ _

end Grassmann.Pseudorandom
