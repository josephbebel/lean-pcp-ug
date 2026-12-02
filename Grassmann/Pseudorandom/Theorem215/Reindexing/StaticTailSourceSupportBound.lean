import Grassmann.Pseudorandom.Theorem215.Reindexing.FunLeftRowSelectorScatter

/-!
# Static-tail source rows: support, injectivity and disintegration

Facts about the static-tail source rows of `Term₁` in the proof of Lemma 7.2 of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006): the support statement for combinations killed by the M₁-only coefficient map,
injectivity of the static-tail source embedding, the full-row-rank map reading the prefix and
static-tail values off a static assignment, and the resulting disintegration of the uniform
average over static coordinates into prefix, `Qt` and kernel coordinates. It also splits the
live average into its `A,Y,Z` and `P,Q` blocks. *Static* and *live* refer to the §7 split of the
coordinates of basis (26) into *live* ones (the `K_s` variables on which the factors are
Fourier-expanded) and *static* ones (held fixed); the prefix and `Qt` are the `s`- and
`t`-blocks of the rank layout of Lemma 3.20 (`Qt` being the static coordinates private to
`M₁`), and row `0` is `M₁`.

Results marked "under `hb`" assume `hb : data.form18Basis = data.migratedForm18Basis`: the
form-(18) basis of the normal form `data` is basis (26) of the paper, indexed by the form-(18)
names. `Basis26.exists_normalForm` provides a normal form with this property.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/-- Under `hb`, if a static-tail source combination `tail` is killed by
`termOneD1M1OnlyStaticTailCoeffMap`, then its row-0 static coefficient vanishes at every static
coordinate outside the common M₁/M₃ support block. -/
theorem termOneD1M1OnlyStaticTailCoeffMap_kernel_supported_on_staticShared
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (tail : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar) → F2)
    (hkernel : termOneD1M1OnlyStaticTailCoeffMap data tail = 0)
    (coord : termOneD1StaticIndex data)
    (hcoord : ¬ (termOneD1StaticIsM1 data coord ∧
      termOneD1StaticIsM3 data coord)) :
    termOneD1StaticCoeffMap data 0 (termOneD1StaticTailSourceMap data tail)
        coord = 0 := by
  classical
  by_cases hM1 : termOneD1StaticIsM1 data coord
  · have hnotM3 : ¬ termOneD1StaticIsM3 data coord := by
      intro hM3
      exact hcoord ⟨hM1, hM3⟩
    let m1Only : TermOneD1StaticM1OnlyIndex data := ⟨coord, hM1, hnotM3⟩
    have h := congr_fun hkernel m1Only
    simpa [termOneD1M1OnlyStaticTailCoeffMap, LinearMap.comp_apply,
      LinearMap.funLeft_apply, m1Only] using h
  · exact termOneD1StaticCoeffMap_zero_off_M1 data (Basis26.readsM1Block_of_migrated data hb) _ coord hM1

open Fourier.NormalForm in
/-- The static-tail source embedding is injective. -/
theorem termOneD1StaticTailSourceMap_injective
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    Function.Injective (termOneD1StaticTailSourceMap data) := by
  intro tail1 tail2 htail
  have hprefix :
      termOneD1StaticTailIntoPrefixTailMap data tail1 =
        termOneD1StaticTailIntoPrefixTailMap data tail2 :=
    termOneD1PrefixStaticTailSourceMap_injective data htail
  funext j
  have h := congr_fun hprefix (Fin.natAdd (termOneD1PrefixLength data) j)
  simpa [termOneD1StaticTailIntoPrefixTailMap, Fin.append] using h

open Boolean
/-- The adapted M₁ live projection vanishes on the source rows preceding the
seven `K₁` role blocks. -/
theorem termOneD1_m1LiveCoeffMap_prefixStaticTailSourceMap_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (c : Fin (termOneD1PrefixStaticTailLength data) → F2) :
    data.m1LiveCoeffMap (termOneD1PrefixStaticTailSourceMap data c) = 0 := by
  rw [m1LiveCoeffMap_eq_K1Map_comp A data (Basis26.readsM1Block_of_migrated data hb)]
  simp only [LinearMap.comp_apply]
  rw [data.m1K1SourceMap_eq_funLeft_m1FirstRowK1SourceRow]
  have hinner :
      (LinearMap.funLeft F2 F2 data.m1FirstRowK1SourceRow)
          (termOneD1PrefixStaticTailSourceMap data c) = 0 := by
    ext k
    rw [LinearMap.funLeft_apply]
    change finTupleCast (termOneD1PrefixStaticTail_add_liveRoleLength data)
        (Fin.append c 0) (data.m1FirstRowK1SourceRow k) = 0
    rw [finTupleCast_apply]
    have hidx :
        Fin.cast (termOneD1PrefixStaticTail_add_liveRoleLength data).symm
            (data.m1FirstRowK1SourceRow k) =
          Fin.natAdd (termOneD1PrefixStaticTailLength data)
            (⟨termOneFirstRowK1TailOffset k,
              by
                have hoffset := termOneFirstRowK1TailOffset_lt_total k
                omega⟩ :
              Fin ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                  data.HN.carriers.d0Right) +
                (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                  data.HN.carriers.phi5 + data.HN.carriers.phi6))) := by
      apply Fin.ext
      simp [Basis26.NormalForm.m1FirstRowK1SourceRow_apply]
      have hlayout := termOneD1PrefixStaticTail_add_liveRoleLength data
      omega
    rw [hidx]
    exact Fin.append_right c 0 _
  rw [hinner, map_zero]

open Boolean
/-- Splitting a repr row gives its static restriction plus its chosen live restriction. -/
theorem termOneD1Coeff_split_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (s : Fin 4)
    (liveMap : (Fin idx.1 → F2) →ₗ[F2] (termOneD1LiveIndex data → F2))
    (hlive : liveMap =
      (LinearMap.funLeft F2 F2
        (fun live => data.blockSplitEquiv.symm (Sum.inr live))).comp
        (data.reprCoeffMapFun s))
    (c : Fin idx.1 → F2) :
    (fun j => data.reprCoeffMapFun s c (data.blockSplitEquiv.symm j)) =
      sumCoordinateCombine F2 (Fin idx.1 → F2) (termOneD1StaticIndex data)
        (termOneD1LiveIndex data) (termOneD1StaticCoeffMap data s)
        liveMap c := by
  rw [hlive]
  funext j
  rcases j with staticCoord | liveCoord <;> rfl

open Boolean
/-- Under `hb`, the full-row-rank map from the prefix-plus-static-tail source rows to the static
coordinates, given by the row-0 static coefficients of the adapted M₁ row.

Its full row rank gives the disintegration used in Lemma 7.2: uniform static form-(18)
coordinates push forward to uniform values of the prefix and of the static Fourier-tail block. -/
noncomputable def termOneD1StaticPrefixTailFullRowRankMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis) :
    FullRowRankMap (Fin (termOneD1PrefixStaticTailLength data))
      (termOneD1StaticIndex data) :=
  ⟨(termOneD1StaticCoeffMap data 0).comp
      (termOneD1PrefixStaticTailSourceMap data), by
    intro c d hstatic
    apply termOneD1PrefixStaticTailSourceMap_injective data
    let ec := termOneD1PrefixStaticTailSourceMap data c
    let ed := termOneD1PrefixStaticTailSourceMap data d
    have hlivec : data.m1LiveCoeffMap ec = 0 :=
      termOneD1_m1LiveCoeffMap_prefixStaticTailSourceMap_eq_zero
        data hb c
    have hlived : data.m1LiveCoeffMap ed = 0 :=
      termOneD1_m1LiveCoeffMap_prefixStaticTailSourceMap_eq_zero
        data hb d
    have hreindexed :
        (fun j => data.reprCoeffMapFun 0 ec (data.blockSplitEquiv.symm j)) =
          (fun j => data.reprCoeffMapFun 0 ed (data.blockSplitEquiv.symm j)) := by
      rw [termOneD1Coeff_split_apply data 0 data.m1LiveCoeffMap rfl ec,
        termOneD1Coeff_split_apply data 0 data.m1LiveCoeffMap rfl ed]
      ext j
      rcases j with staticCoord | liveCoord
      · exact congr_fun hstatic staticCoord
      · change data.m1LiveCoeffMap ec liveCoord =
          data.m1LiveCoeffMap ed liveCoord
        rw [congr_fun hlivec liveCoord, congr_fun hlived liveCoord]
    have hrepr : data.reprCoeffMapFun 0 ec = data.reprCoeffMapFun 0 ed := by
      funext coord
      have h := congr_fun hreindexed (data.blockSplitEquiv coord)
      simpa using h
    have hreprFinsupp : data.reprCoeffMap 0 ec = data.reprCoeffMap 0 ed := by
      apply (Finsupp.linearEquivFunOnFinite F2 F2 data.form18BasisIndex).injective
      simpa [Basis26.NormalForm.reprCoeffMapFun] using hrepr
    have hcoeff : data.HN.coeffMap 0 ec = data.HN.coeffMap 0 ed := by
      apply data.form18Basis.repr.injective
      simpa [Basis26.NormalForm.reprCoeffMap] using hreprFinsupp
    exact (data.HN.normalForm.C 0).2 hcoeff⟩

open Boolean
/-- The tuple action of `termOneD1StaticPrefixTailFullRowRankMap` reads exactly the prefix and
static Fourier-tail blocks of `termOneD1StaticSourceLayout`. -/
theorem tupleLinearMapAction_termOneD1StaticPrefixTailFullRowRankMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (static : HVertex (termOneD1StaticIndex data) V) :
    tupleLinearMapAction
        (termOneD1StaticPrefixTailFullRowRankMap data hb :
          (Fin (termOneD1PrefixStaticTailLength data) → F2) →ₗ[F2]
            (termOneD1StaticIndex data → F2)) static =
      Fin.append (termOneD1StaticSourceLayout data static).1.1
        (termOneD1StaticSourceLayout data static).1.2 := by
  change tupleLinearMapAction
      ((termOneD1StaticCoeffMap data 0).comp
        (termOneD1PrefixStaticTailSourceMap data)) static = _
  rw [← tupleLinearMapAction_comp]
  rw [← termOneD1LayoutFrequency_staticSourceLayout data static]
  ext j
  have hsource :
      termOneD1PrefixStaticTailSourceMap data (Pi.single j (1 : F2)) =
        Pi.single
          (Fin.cast (termOneD1PrefixStaticTail_add_liveRoleLength data)
            (Fin.castAdd _ j)) (1 : F2) := by
    funext k
    let k' := Fin.cast (termOneD1PrefixStaticTail_add_liveRoleLength data).symm k
    have hk : k = Fin.cast (termOneD1PrefixStaticTail_add_liveRoleLength data) k' := by
      simp [k']
    rw [hk]
    simp only [termOneD1PrefixStaticTailSourceMap, LinearMap.coe_mk,
      AddHom.coe_mk, finTupleCast_apply, Fin.cast_inj, Pi.single_apply]
    change Fin.append (Pi.single j (1 : F2)) 0 k' =
      if k' = Fin.castAdd _ j then 1 else 0
    refine Fin.addCases (m := termOneD1PrefixStaticTailLength data)
      (n := (data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
          data.HN.carriers.d0Right) +
        (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
          data.HN.carriers.phi5 + data.HN.carriers.phi6)) ?_ ?_ k'
    · intro i
      simp [Fin.append, Pi.single_apply]
    · intro i
      have hne : Fin.natAdd (termOneD1PrefixStaticTailLength data) i ≠
          Fin.castAdd _ j := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      simp [Fin.append, hne]
  change frequencyCombination (termOneD1LayoutFrequency data _)
      (termOneD1PrefixStaticTailSourceMap data (Pi.single j (1 : F2))) = _
  rw [hsource, frequencyCombination_apply_single]
  exact termOneD1LayoutFrequency_prefixStaticTail data _ _ _ _ j

open Fourier.NormalForm in
/-- The prefix/static-tail value block `(a, Qt)` of the Term₁ rank layout. -/
abbrev TermOneD1PrefixTailAssignment
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  HVertex (Fin (termOneD1PrefixLength data)) V ×
    HVertex
      (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar)) V

open Boolean
/-- The kernel of the tuple action of `termOneD1StaticPrefixTailFullRowRankMap`: the static
assignments with zero prefix and zero static tail. -/
abbrev TermOneD1StaticPrefixTailKernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis) :=
  LinearMap.ker (tupleLinearMapActionLinear (V := V)
    ((termOneD1StaticPrefixTailFullRowRankMap data hb :
      FullRowRankMap (Fin (termOneD1PrefixStaticTailLength data))
        (termOneD1StaticIndex data)) :
      (Fin (termOneD1PrefixStaticTailLength data) → F2) →ₗ[F2]
      (termOneD1StaticIndex data → F2)))

open Boolean
/-- The splitting of static form-(18) assignments into the prefix and `Qt` values read by the
adapted M₁ row, together with a kernel coordinate in `TermOneD1StaticPrefixTailKernel`. -/
noncomputable def termOneD1StaticPrefixTailKernelEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis) :
    HVertex (termOneD1StaticIndex data) V ≃
      TermOneD1PrefixTailAssignment data V ×
      TermOneD1StaticPrefixTailKernel (V := V) data hb :=
  let C := termOneD1StaticPrefixTailFullRowRankMap data hb
  (FullRowRankMap.tupleLinearMapActionEquivProdKer (V := V) C).trans
    (Equiv.prodCongr
      (Fin.appendEquiv (termOneD1PrefixLength data)
        (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.v + data.HN.carriers.gammaBar)).symm
      (Equiv.refl _))

open Boolean
/-- The prefix and `Qt` components of `termOneD1StaticSourceLayout data static`, the values that
the adapted M₁ row reads from a static assignment. -/
noncomputable def termOneD1StaticPrefixTailValues
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (static : HVertex (termOneD1StaticIndex data) V) :
    TermOneD1PrefixTailAssignment data V :=
  ((termOneD1StaticSourceLayout data static).1.1,
    (termOneD1StaticSourceLayout data static).1.2)

open Boolean
/-- The static assignment `(termOneD1StaticPrefixTailKernelEquiv data hb).symm ((a, Qt), kernel)`
has prefix/tail values `(a, Qt)`. -/
theorem termOneD1StaticPrefixTailValues_kernelEquiv_symm
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (values : TermOneD1PrefixTailAssignment data V)
    (kernel : TermOneD1StaticPrefixTailKernel (V := V) data hb) :
  termOneD1StaticPrefixTailValues data
        ((termOneD1StaticPrefixTailKernelEquiv data hb).symm
          (values, kernel)) = values := by
  let C := termOneD1StaticPrefixTailFullRowRankMap data hb
  apply (Fin.appendEquiv (termOneD1PrefixLength data)
    (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
      data.HN.carriers.v + data.HN.carriers.gammaBar)).injective
  change Fin.append
      (termOneD1StaticSourceLayout data
        ((termOneD1StaticPrefixTailKernelEquiv data hb).symm
          (values, kernel))).1.1
      (termOneD1StaticSourceLayout data
        ((termOneD1StaticPrefixTailKernelEquiv data hb).symm
          (values, kernel))).1.2 = Fin.append values.1 values.2
  rw [← tupleLinearMapAction_termOneD1StaticPrefixTailFullRowRankMap
    data hb]
  change tupleLinearMapAction
      (C : (Fin (termOneD1PrefixStaticTailLength data) → F2) →ₗ[F2]
        (termOneD1StaticIndex data → F2))
      ((termOneD1StaticPrefixTailKernelEquiv data hb).symm
        (values, kernel)) = Fin.append values.1 values.2
  simp [termOneD1StaticPrefixTailKernelEquiv, C]
  rfl

open Boolean
/-- Disintegration of the uniform static average: for every `G`, `avg G` equals the iterated
average over the prefix `a`, the static tail `Qt` and the kernel coordinate of `G` at the static
assignment with these coordinates. Unlike the pushforward identity
`avg_comp_termOneD1StaticSourceLayout_prefixTail`, `G` may depend on the whole static
assignment. -/
theorem avg_termOneD1Static_eq_avg_prefix_tail_kernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (G : HVertex (termOneD1StaticIndex data) V → ℝ) :
    Probability.avg G =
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
                  G ((termOneD1StaticPrefixTailKernelEquiv data hb).symm
                    ((a, Qt), kernel))))) := by
  exact avg_eq_avg_avg_avg_comp_equiv
    (termOneD1StaticPrefixTailKernelEquiv (V := V) data hb) G

open Boolean
/-- Uniform static form-(18) coordinates push forward to independent uniform prefix and
static-tail variables of the adapted M₁ row. This is the first expectation in Lemma 7.2 of
TR18-006. -/
theorem avg_comp_termOneD1StaticSourceLayout_prefixTail
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (G : HVertex (Fin (termOneD1PrefixLength data)) V →
      HVertex (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar)) V → ℝ) :
    Probability.avg
        (fun static : HVertex (termOneD1StaticIndex data) V =>
          G (termOneD1StaticSourceLayout data static).1.1
            (termOneD1StaticSourceLayout data static).1.2) =
      Probability.avg (fun a : HVertex (Fin (termOneD1PrefixLength data)) V =>
        Probability.avg (fun Qt : HVertex
          (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.v + data.HN.carriers.gammaBar)) V => G a Qt)) := by
  let C := termOneD1StaticPrefixTailFullRowRankMap data hb
  let e :
      ((Fin (termOneD1PrefixLength data) → V) ×
        (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.v + data.HN.carriers.gammaBar) → V)) ≃
        (Fin (termOneD1PrefixStaticTailLength data) → V) :=
    Fin.appendEquiv (termOneD1PrefixLength data)
      (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar)
  let H : HVertex (Fin (termOneD1PrefixStaticTailLength data)) V → ℝ :=
    fun x => G (e.symm x).1 (e.symm x).2
  calc
    Probability.avg
        (fun static : HVertex (termOneD1StaticIndex data) V =>
          G (termOneD1StaticSourceLayout data static).1.1
            (termOneD1StaticSourceLayout data static).1.2) =
      Probability.avg
        (fun static : HVertex (termOneD1StaticIndex data) V =>
          H (tupleLinearMapAction C static)) := by
            apply Probability.avg_eq_of_const
            intro static
            rw [tupleLinearMapAction_termOneD1StaticPrefixTailFullRowRankMap
              data hb static]
            simp [H, e, termOneD1PrefixStaticTailLength]
    _ = Probability.avg H := FullRowRankMap.avg_tupleLinearMapAction C H
    _ = Probability.avg (fun x :
          HVertex (Fin (termOneD1PrefixLength data)) V ×
            HVertex (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.v + data.HN.carriers.gammaBar)) V =>
          G x.1 x.2) := by
            exact avg_comp_equiv e.symm (fun x => G x.1 x.2)
    _ = Probability.avg (fun a : HVertex (Fin (termOneD1PrefixLength data)) V =>
          Probability.avg (fun Qt : HVertex
            (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.v + data.HN.carriers.gammaBar)) V => G a Qt)) := by
            exact Probability.avg_prod_eq_avg_avg (f := fun a Qt => G a Qt)

/--
Uniform averaging over the live assignments of `Term₁` disintegrates
into the corresponding `A,Y,Z` and `P,Q` block averages.
-/
theorem avg_termOneD1LiveBlockEquiv_eq_avg_avg
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [Nonempty V]
    (data : Basis26.NormalForm A)
    (F : termOneD1AYZAssignment data V → termOneD1PQAssignment data V → ℝ) :
    Probability.avg
        (fun live : HVertex (termOneD1LiveIndex data) V =>
          let blocks := termOneD1LiveBlockEquiv data V live
          F blocks.1 blocks.2) =
      Probability.avg (fun ayz : termOneD1AYZAssignment data V =>
        Probability.avg (fun pq : termOneD1PQAssignment data V =>
          F ayz pq)) := by
  classical
  calc
    Probability.avg
        (fun live : HVertex (termOneD1LiveIndex data) V =>
          let blocks := termOneD1LiveBlockEquiv data V live
          F blocks.1 blocks.2)
        =
          Probability.avg
            (fun blocks : termOneD1AYZAssignment data V × termOneD1PQAssignment data V =>
              F blocks.1 blocks.2) := by
            exact avg_comp_equiv (termOneD1LiveBlockEquiv data V)
              (fun blocks : termOneD1AYZAssignment data V × termOneD1PQAssignment data V =>
                F blocks.1 blocks.2)
    _ =
      Probability.avg (fun ayz : termOneD1AYZAssignment data V =>
        Probability.avg (fun pq : termOneD1PQAssignment data V =>
          F ayz pq)) := by
        exact Probability.avg_prod_eq_avg_avg F

open Fourier.NormalForm in
/-- Index type of all coordinates, static and live, in the §7 static/live split of
Term₁. -/
abbrev termOneD1SplitIndex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :=
  CleanKAmbientSplitIndex data.HN.carriers.g data.HN.carriers.rRows
    data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
    data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
    data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
    data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
    data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
    data.HN.carriers.d0Right data.HN.carriers.delta1



end Grassmann.Pseudorandom
