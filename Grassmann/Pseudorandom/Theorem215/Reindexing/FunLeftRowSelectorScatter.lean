import Grassmann.Pseudorandom.Theorem215.Reindexing.ClearedK1CoefficientMap

/-!
# Coordinate embeddings for the `M₁` frequency in `Term₁`

Coordinate lemmas for the proof of Lemma 7.2 (the bound on `Term₁` in Theorem 2.15) of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006). A frequency of the first factor `λ₁` (matrix `M₁`) is written in the Term₁ rank
layout `(pref, Qt, shared, left)` of Lemma 3.20: a prefix (the `s`-block), the block `Qt` of
static coordinates private to `M₁` (the `t`-block `r(1)\r(3), Δtail, Ω₁, Ω₂, v, Γ̄`), and the
role blocks `shared = (W, Y, D)` and `left = (Q, N, P, T)` of (29) on the seven `K₁` coordinates
`y_{Φ₁}, y_{Φ₂}, p_{Δ₀''}, p_{Δ₀'}, p_{Δ₁}, y_{Φ₅}, y_{Φ₆}`. Here *static* and *live* refer to the
§7 split of the coordinates of basis (26) into those held fixed and the `K_s` variables on
which the factors are Fourier-expanded.

## Main results

* `tupleLinearMapAction_funLeft_natAdd_equiv`: a coordinate map `funLeft` whose row selector is
  a bijection onto the last block of `Fin (n + r)` places the tuple in that block and is zero on
  the first `n` coordinates.
* `tupleLinearMapAction_m1LiveCoeffMap_effective_eq_rankLayout_zero`: the `M₁` live coefficient
  map sends the live assignment with blocks `(shared, left, right)` to the rank-layout frequency
  with zero prefix and zero `Qt`.
* `termOneD1StaticSourceLayout`: the rank-layout coordinates of the `M₁` frequency of a static
  assignment.
* `termOneD1PrefixStaticTailSourceMap` and
  `termOneD1LayoutFrequency_eq_prefixStaticTailSourceMap_add`: a rank-layout frequency is the
  extension by zero of its `(pref, Qt)` part plus the frequency of its role blocks.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v


/-- For a bijection `e : κ ≃ Fin r`, the coordinate map `funLeft (k ↦ natAdd n (e k))` sends a
tuple `x` to `Fin.append 0 (x ∘ e.symm)`: zero on the first `n` coordinates and `x` reindexed by
`e` on the last `r`. -/
theorem tupleLinearMapAction_funLeft_natAdd_equiv
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (n r : ℕ) (e : κ ≃ Fin r) (x : κ → V) :
    tupleLinearMapAction
        (LinearMap.funLeft F2 F2 (fun k => Fin.natAdd n (e k))) x =
      Fin.append (0 : Fin n → V) (fun j => x (e.symm j)) := by
  classical
  funext j
  refine Fin.addCases (m := n) (n := r) ?_ ?_ j
  · intro left
    simp only [tupleLinearMapAction, LinearMap.funLeft_apply,
      frequencyCombination, Fintype.linearCombination_apply, Pi.single_apply,
      Fin.append_left]
    change (∑ k : κ,
      (if Fin.natAdd n (e k) = Fin.castAdd r left then (1 : F2) else 0) • x k) = 0
    apply Finset.sum_eq_zero
    intro k _
    have hne : Fin.natAdd n (e k) ≠ Fin.castAdd r left := by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    simp [hne]
  · intro right
    simp only [tupleLinearMapAction, LinearMap.funLeft_apply,
      frequencyCombination, Fintype.linearCombination_apply, Pi.single_apply,
      Fin.append_right]
    change (∑ k : κ,
      (if Fin.natAdd n (e k) = Fin.natAdd n right then (1 : F2) else 0) • x k) =
        x (e.symm right)
    rw [Finset.sum_eq_single (e.symm right)]
    · simp
    · intro k _ hk
      have hne : e k ≠ right := by
        intro h
        exact hk (e.injective (h.trans (e.apply_symm_apply right).symm))
      simp [hne]
    · simp

/-- `tupleLinearMapAction_funLeft_natAdd_equiv` composed with the cast along `n + r = d`. -/
theorem tupleLinearMapAction_funLeft_cast_natAdd_equiv
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (n r d : ℕ) (h : n + r = d) (e : κ ≃ Fin r) (x : κ → V) :
    tupleLinearMapAction
        (LinearMap.funLeft F2 F2
          (fun k => Fin.cast h (Fin.natAdd n (e k)))) x =
      finTupleCast h (Fin.append (0 : Fin n → V) (fun j => x (e.symm j))) := by
  classical
  funext j
  generalize hj : Fin.cast h.symm j = j'
  have hj' : j = Fin.cast h j' := by
    rw [← hj]
    simp
  subst j
  have hbase := congr_fun (tupleLinearMapAction_funLeft_natAdd_equiv n r e x) j'
  simpa [tupleLinearMapAction, frequencyCombination, LinearMap.funLeft_apply,
    Fintype.linearCombination_apply, finTupleCast, Pi.single_apply] using hbase

open Boolean
/-- The `M₁` live coefficient map sends the live assignment
`termOneD1EffectiveLiveAssignment shared left right` to the rank-layout frequency
`termOneRankLayoutFrequency data 0 0 shared left`: the role blocks `W, Y, D, Q, N, P, T` in
the last coordinates, and zero on the prefix and `Qt` blocks. Assumes `hb`, that `form18Basis` is
basis (26). -/
theorem tupleLinearMapAction_m1LiveCoeffMap_effective_eq_rankLayout_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (shared :
      Grassmann.Pseudorandom.Fourier.NormalForm.Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left :
      Grassmann.Pseudorandom.Fourier.NormalForm.Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (right : TermOneD1LiveRightAssignment data V) :
    tupleLinearMapAction data.m1LiveCoeffMap
        (termOneD1EffectiveLiveAssignment data V shared left right) =
      termOneRankLayoutFrequency data 0 0 shared left := by
  classical
  let K1 := eq29ClearedK1Map data.HN.carriers.sigma1
    data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
    data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
    data.HN.carriers.d0Right data.HN.carriers.delta1
  let eFlat := termOneFirstRowK1TailEquiv
    (sigma1 := data.HN.carriers.sigma1) (sigma2 := data.HN.carriers.sigma2)
    (phi5 := data.HN.carriers.phi5) (phi6 := data.HN.carriers.phi6)
    (psi7a := data.HN.carriers.psi7a) (d0Right := data.HN.carriers.d0Right)
    (delta1 := data.HN.carriers.delta1)
  have hRole :
      data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
          data.HN.carriers.d0Right + data.HN.carriers.psi7a +
          data.HN.carriers.delta1 + data.HN.carriers.phi5 +
          data.HN.carriers.phi6 =
        (data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
            data.HN.carriers.d0Right) +
          (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
            data.HN.carriers.phi5 + data.HN.carriers.phi6) := by omega
  let e := eFlat.trans (finCongr hRole)
  let zeroFreq : Eq29.ClearedFrequency.TermOneFreq V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4 :=
    { Z := 0, B := 0 }
  have hrho : data.m1FirstRowK1SourceRow =
      fun k => Fin.cast (termOneD1PrefixStaticTail_add_liveRoleLength data)
        (Fin.natAdd (termOneD1PrefixStaticTailLength data) (e k)) := by
    funext k
    apply Fin.ext
    rw [Basis26.NormalForm.m1FirstRowK1SourceRow_apply]
    have heval : (e k).val = termOneFirstRowK1TailOffset k := by
      simp [e, eFlat]
    change idx.1 -
          (data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
            data.HN.carriers.d0Right + data.HN.carriers.psi7a +
            data.HN.carriers.delta1 + data.HN.carriers.phi5 +
            data.HN.carriers.phi6) + termOneFirstRowK1TailOffset k =
        termOneD1PrefixStaticTailLength data + (e k).val
    rw [heval]
    have hlayout := termOneD1PrefixStaticTail_add_liveRoleLength data
    omega
  have hK1 :
      tupleLinearMapAction K1
          (termOneD1EffectiveLiveAssignment data V shared left right) =
        fun k => termOneK1SourceOfRoles data shared left
          zeroFreq k := by
    dsimp only [K1]
    rw [tupleLinearMapAction_eq29ClearedK1Map_eq_targetValues]
    funext k
    rcases k with (((k | k) | k) | k) | ((k | k) | k) <;>
      simp [zeroFreq, Eq29.ClearedFrequency.forcedProductEquivTermOneRoles,
        Eq29.ClearedFrequency.ofForcedProduct,
        termOneD1EffectiveLiveAssignment, termOneD1LiveBlockEquiv,
        termOneD1LiveRoleEquiv, cleanKVariableAssignmentEquiv,
        cleanKAYZAssignmentEquiv, cleanKPQAssignmentEquiv,
        eq29ClearedK1Target, termOneK1SourceOfRoles,
        eq29ClearedK1SourceOf, cleanKAYZ_Y1Index, cleanKAYZ_Y2Index,
        cleanKAYZ_Y5Index, cleanKAYZ_Y6Index, cleanKPQ_P0Index,
        cleanKPQ_P0ppIndex, cleanKPQ_P1Index]
  calc
    tupleLinearMapAction data.m1LiveCoeffMap
        (termOneD1EffectiveLiveAssignment data V shared left right) =
      tupleLinearMapAction data.m1K1SourceMap
        (tupleLinearMapAction K1
          (termOneD1EffectiveLiveAssignment data V shared left right)) := by
        rw [m1LiveCoeffMap_eq_K1Map_comp A data (Basis26.readsM1Block_of_migrated data hb)]
        exact (tupleLinearMapAction_comp K1 data.m1K1SourceMap _).symm
    _ = tupleLinearMapAction
        (LinearMap.funLeft F2 F2 data.m1FirstRowK1SourceRow)
        (fun k => termOneK1SourceOfRoles data shared left
          zeroFreq k) := by
        rw [data.m1K1SourceMap_eq_funLeft_m1FirstRowK1SourceRow, hK1]
    _ = finTupleCast (termOneD1PrefixStaticTail_add_liveRoleLength data)
        (Fin.append
          (0 : Fin (termOneD1PrefixStaticTailLength data) → V)
          (fun j => termOneK1SourceOfRoles data shared left zeroFreq (e.symm j))) := by
        rw [hrho]
        exact tupleLinearMapAction_funLeft_cast_natAdd_equiv
          (termOneD1PrefixStaticTailLength data)
          ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
              data.HN.carriers.d0Right) +
            (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
              data.HN.carriers.phi5 + data.HN.carriers.phi6))
          idx.1 (termOneD1PrefixStaticTail_add_liveRoleLength data) e _
    _ = termOneRankLayoutFrequency data 0 0 shared left := by
        apply (finTupleCastEquiv
          (termOneD1PrefixStaticTail_add_liveRoleLength data)).symm.injective
        ext j
        simp only [finTupleCastEquiv]
        have hrole :
            (fun j => termOneK1SourceOfRoles data shared left zeroFreq (e.symm j)) =
              Fin.append (termOneSharedTail shared) (termOneLeftTail left) := by
          funext j
          let k := e.symm j
          have hk := termOne_roleTail_firstRowK1TailOffset data shared left
            zeroFreq k
          have hej : e k = j := e.apply_symm_apply j
          have hjOffset :
              (⟨termOneFirstRowK1TailOffset k,
                by
                  have := termOneFirstRowK1TailOffset_lt_total k
                  omega⟩ :
                Fin ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                    data.HN.carriers.d0Right) +
                  (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                    data.HN.carriers.phi5 + data.HN.carriers.phi6))) = j := by
            apply Fin.ext
            have hejVal := congrArg Fin.val hej
            simpa [e, eFlat] using hejVal
          change termOneK1SourceOfRoles data shared left zeroFreq k =
            Fin.append (termOneSharedTail shared) (termOneLeftTail left) j
          calc
            _ = Fin.append (termOneSharedTail shared) (termOneLeftTail left)
                ⟨termOneFirstRowK1TailOffset k, by
                  have := termOneFirstRowK1TailOffset_lt_total k
                  omega⟩ := by
                    simpa [zeroFreq, termOneSharedTail, termOneLeftTail,
                      Eq29.ClearedFrequency.forcedProductEquivTermOneRoles,
                      Eq29.ClearedFrequency.ofForcedProduct] using hk.symm
            _ = _ := congrArg
              (Fin.append (termOneSharedTail shared) (termOneLeftTail left))
              hjOffset
        rw [hrole]
        have hassoc := congr_fun
          (Fin.append_assoc
            (0 : Fin (termOneD1PrefixLength data) → V)
            (0 : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.v + data.HN.carriers.gammaBar) → V)
            (Fin.append (termOneSharedTail shared) (termOneLeftTail left))) j
        have hzero : Fin.append
            (0 : Fin (termOneD1PrefixLength data) → V)
            (0 : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.v + data.HN.carriers.gammaBar) → V) = 0 := by
          funext k
          exact Fin.addCases (fun i => by simp [Fin.append])
            (fun i => by simp [Fin.append]) k
        rw [hzero] at hassoc
        simpa [termOneRankLayoutFrequency, termOneD1PrefixStaticTailLength,
          finTupleCast, Fin.append] using hassoc

open Boolean
/-- The coefficient map of row `s` (the matrix `M_{s+1}`) restricted to the static
coordinates. -/
noncomputable def termOneD1StaticCoeffMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (s : Fin 4) :
    (Fin idx.1 → F2) →ₗ[F2] (termOneD1StaticIndex data → F2) :=
  (LinearMap.funLeft F2 F2
    (fun staticCoord => data.blockSplitEquiv.symm (Sum.inl staticCoord))).comp
    (data.reprCoeffMapFun s)

open Boolean
/-- The rank-layout coordinates `((pref, Qt), (shared, left))` of the `M₁` frequency
`termOneD1StaticCoeffMap data 0` applied to the static assignment `static`. -/
noncomputable def termOneD1StaticSourceLayout
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (static : HVertex (termOneD1StaticIndex data) V) :
    termOneD1LayoutIndex data V :=
  (termOneD1LayoutEquiv data).symm
    (tupleLinearMapAction (termOneD1StaticCoeffMap data 0) static)

@[simp] theorem termOneD1LayoutFrequency_staticSourceLayout
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (static : HVertex (termOneD1StaticIndex data) V) :
    termOneD1LayoutFrequency data (termOneD1StaticSourceLayout data static) =
      tupleLinearMapAction (termOneD1StaticCoeffMap data 0) static := by
  exact (termOneD1LayoutEquiv data).apply_symm_apply _

open Boolean
/-- The linear map from frequencies on the prefix and `Qt` coordinates to frequencies on
`Fin idx`, extending by zero on the last coordinates, those of the seven `K₁` role blocks. -/
noncomputable def termOneD1PrefixStaticTailSourceMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Fin (termOneD1PrefixStaticTailLength data) → F2) →ₗ[F2]
      (Fin idx.1 → F2) where
  toFun c := finTupleCast (termOneD1PrefixStaticTail_add_liveRoleLength data)
    (Fin.append c 0)
  map_add' c d := by
    funext j
    change Fin.append (c + d) 0
        (Fin.cast (termOneD1PrefixStaticTail_add_liveRoleLength data).symm j) =
      Fin.append c 0
          (Fin.cast (termOneD1PrefixStaticTail_add_liveRoleLength data).symm j) +
        Fin.append d 0
          (Fin.cast (termOneD1PrefixStaticTail_add_liveRoleLength data).symm j)
    let k := Fin.cast (termOneD1PrefixStaticTail_add_liveRoleLength data).symm j
    change Fin.append (c + d) 0 k = Fin.append c 0 k + Fin.append d 0 k
    exact Fin.addCases (fun i => by simp [Fin.append])
      (fun i => by simp [Fin.append]) k
  map_smul' a c := by
    funext j
    change Fin.append (a • c) 0
        (Fin.cast (termOneD1PrefixStaticTail_add_liveRoleLength data).symm j) =
      a • Fin.append c 0
        (Fin.cast (termOneD1PrefixStaticTail_add_liveRoleLength data).symm j)
    let k := Fin.cast (termOneD1PrefixStaticTail_add_liveRoleLength data).symm j
    change Fin.append (a • c) 0 k = a • Fin.append c 0 k
    exact Fin.addCases (fun i => by simp [Fin.append])
      (fun i => by simp [Fin.append]) k

open Fourier.NormalForm in
/-- `termOneD1PrefixStaticTailSourceMap` is injective. -/
theorem termOneD1PrefixStaticTailSourceMap_injective
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    Function.Injective (termOneD1PrefixStaticTailSourceMap data) := by
  intro c d hcd
  funext j
  have h := congr_fun hcd
    (Fin.cast (termOneD1PrefixStaticTail_add_liveRoleLength data)
      (Fin.castAdd _ j))
  simpa [termOneD1PrefixStaticTailSourceMap, finTupleCast] using h

open Boolean
/-- A rank-layout frequency with blocks `(pref, Qt, shared, left)` is the sum of the
frequency `(pref, Qt, 0)` and the rank-layout frequency of `(0, 0, shared, left)`. As `pref` and
`Qt` vary, the frequencies with fixed role blocks form a translate of the image of
`termOneD1PrefixStaticTailSourceMap`. -/
theorem termOneD1LayoutFrequency_eq_prefixStaticTailSourceMap_add
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (pref : Fin (termOneD1PrefixLength data) → V)
    (Qt : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
      data.HN.carriers.v + data.HN.carriers.gammaBar) → V)
    (shared :
      Grassmann.Pseudorandom.Fourier.NormalForm.Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left :
      Grassmann.Pseudorandom.Fourier.NormalForm.Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6) :
    termOneD1LayoutFrequency data ((pref, Qt), (shared, left)) =
      fun k =>
        finTupleCast (termOnePrefixRankLayout_data data)
            (Fin.append pref (Fin.append Qt 0)) k +
          termOneD1LayoutFrequency data ((0, 0), (shared, left)) k := by
  funext k
  unfold termOneD1LayoutFrequency termOneRankLayoutFrequency
  simp only [finTupleCast_apply]
  let k' := Fin.cast (termOnePrefixRankLayout_data data).symm k
  change
    Fin.append pref
        (Fin.append Qt
          (Fin.append (termOneSharedTail shared) (termOneLeftTail left))) k' =
      Fin.append pref (Fin.append Qt 0) k' +
        Fin.append 0
          (Fin.append 0
            (Fin.append (termOneSharedTail shared) (termOneLeftTail left))) k'
  refine Fin.addCases (m := termOneD1PrefixLength data) ?_ ?_ k'
  · intro i
    simp [Fin.append]
  · intro rest
    refine Fin.addCases
      (m := data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar) ?_ ?_ rest
    · intro i
      simp [Fin.append]
    · intro i
      simp [Fin.append]

open Boolean
/-- `dualFrequencyAction` of `termOneD1PrefixStaticTailSourceMap` extends a frequency by zero
on the coordinates of the seven `K₁` role blocks. -/
theorem dualFrequencyAction_termOneD1PrefixStaticTailSourceMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (c : Fin (termOneD1PrefixStaticTailLength data) → V) :
    dualFrequencyAction (termOneD1PrefixStaticTailSourceMap data) c =
      finTupleCast (termOneD1PrefixStaticTail_add_liveRoleLength data)
        (Fin.append c 0) := by
  classical
  funext k
  unfold dualFrequencyAction termOneD1PrefixStaticTailSourceMap
  simp only [LinearMap.coe_mk, AddHom.coe_mk, finTupleCast_apply]
  let k' := Fin.cast (termOneD1PrefixStaticTail_add_liveRoleLength data).symm k
  change
    (∑ j : Fin (termOneD1PrefixStaticTailLength data),
      Fin.append (Pi.single j 1) 0 k' • c j) = Fin.append c 0 k'
  refine Fin.addCases (m := termOneD1PrefixStaticTailLength data) ?_ ?_ k'
  · intro i
    rw [Finset.sum_eq_single i]
    · simp [Fin.append]
    · intro j _ hji
      simp [Fin.append, hji]
    · simp
  · intro i
    simp [Fin.append]

open Boolean
/-- `dualFrequencyAction` of `termOneD1PrefixStaticTailSourceMap` sends `Fin.append pref Qt` to
the frequency `(pref, Qt, 0)`. -/
theorem dualFrequencyAction_termOneD1PrefixStaticTailSourceMap_append
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (pref : Fin (termOneD1PrefixLength data) → V)
    (Qt : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
      data.HN.carriers.v + data.HN.carriers.gammaBar) → V) :
    dualFrequencyAction (termOneD1PrefixStaticTailSourceMap data)
        (Fin.append pref Qt) =
      finTupleCast (termOnePrefixRankLayout_data data)
        (Fin.append pref (Fin.append Qt 0)) := by
  rw [dualFrequencyAction_termOneD1PrefixStaticTailSourceMap]
  funext j
  simp [finTupleCast, Fin.append_assoc]

open Boolean
/-- The linear map sending a frequency on the `Qt` coordinates to the frequency on the prefix
and `Qt` coordinates that is zero on the prefix. -/
noncomputable def termOneD1StaticTailIntoPrefixTailMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar) → F2) →ₗ[F2]
      (Fin (termOneD1PrefixStaticTailLength data) → F2) where
  toFun tail := Fin.append 0 tail
  map_add' tail1 tail2 := by
    funext j
    refine Fin.addCases (fun i => by simp [Fin.append])
      (fun i => by simp [Fin.append]) j
  map_smul' a tail := by
    funext j
    refine Fin.addCases (fun i => by simp [Fin.append])
      (fun i => by simp [Fin.append]) j

open Boolean
/-- The linear map extending a frequency on the `Qt` coordinates by zero on the prefix and on the
seven `K₁` role blocks. -/
noncomputable def termOneD1StaticTailSourceMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar) → F2) →ₗ[F2]
      (Fin idx.1 → F2) :=
  (termOneD1PrefixStaticTailSourceMap data).comp
    (termOneD1StaticTailIntoPrefixTailMap data)

open Boolean
/-- The coefficient map `termOneD1StaticCoeffMap data 0` on frequencies from
`termOneD1StaticTailSourceMap`, restricted to the static coordinates read by `M₁` and not by `M₃`
(`TermOneD1StaticM1OnlyIndex`). Since `M₃` reads the sums `p + q`, the coordinates read by `M₃`
include both the `p` and the `q` coordinates. -/
noncomputable def termOneD1M1OnlyStaticTailCoeffMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar) → F2) →ₗ[F2]
      (TermOneD1StaticM1OnlyIndex data → F2) :=
  (LinearMap.funLeft F2 F2
    (fun coord : TermOneD1StaticM1OnlyIndex data => coord.1)).comp
    ((termOneD1StaticCoeffMap data 0).comp
      (termOneD1StaticTailSourceMap data))

open Boolean
/-- Under `ReadsM1Block`, the static coefficient map of row 0 (`M₁`) vanishes at static
coordinates outside the `M₁` block. -/
theorem termOneD1StaticCoeffMap_zero_off_M1
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hreads : data.ReadsM1Block)
    (c : Fin idx.1 → F2) (coord : termOneD1StaticIndex data)
    (hcoord : ¬ termOneD1StaticIsM1 data coord) :
    termOneD1StaticCoeffMap data 0 c coord = 0 := by
  classical
  have hsupp := hreads c
  have hrepr :
      data.form18Basis.repr (data.HN.coeffMap 0 c)
          (data.blockSplitEquiv.symm (Sum.inl coord)) = 0 := by
    by_contra hne
    exact hcoord (hsupp (Finsupp.mem_support_iff.mpr hne))
  simpa [termOneD1StaticCoeffMap,
    Basis26.NormalForm.reprCoeffMapFun,
    Basis26.NormalForm.reprCoeffMap,
    LinearMap.comp_apply, LinearMap.funLeft_apply] using hrepr


end Grassmann.Pseudorandom
