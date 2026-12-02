import Grassmann.Pseudorandom.Basis26.FirstRow.Space

/-!
# Basis-(26) first-row support lemmas

Coefficient-support lemmas for the first coefficient map `C₀` of the normal form
`Basis26.NormalForm` of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006): the `M₁` alignment support theorem
(`Basis26.firstCoeff_support_subset`), the predicate `Basis26.NormalForm.ReadsM1Block`, the
vanishing of the dual-frequency action off the `M₁` block, and the factorization of the live
`M₁` coefficient map through the §7 first-factor map `eq29ClearedK1Map`
(`m1LiveCoeffMap_eq_K1Map_comp`). The *live* coordinates are the variables of the blocks `K_s`
of the §7 split of the inputs of (26), in which the factors `λ_s` are Fourier-expanded; the
other coordinates are *static*. These lemmas describe the factor `λ₁` of equation (29).
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

variable {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
  (hnormal : ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
  {U : Submodule F2
    (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
      NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
  (hPairDis :
    Disjoint
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
  (hUsup :
    NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)

/-- The image of `coeffMap 0` lands in M₁'s rowspace, via `rowSpace_eq`. -/
theorem Basis26.firstCoeff_mem_rowSpace
    (data : Basis26.NormalForm A) (x : Fin i → F2) :
    data.HN.coeffMap 0 x ∈
      (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace := by
  rw [← data.HN.normalForm.rowSpace_eq 0]
  exact LinearMap.mem_range_self _ x

/--
The `M₁` alignment support theorem (form-(18) ambient basis).

For the form-(18) ambient basis `b = OriginalAmbientBasis`, the repr of
`C₀ x` is supported on the M₁ block `{g, r, v, p, u, y}` and vanishes off it,
i.e. is `0` on every M₂/M₃-specific form-(18) variable `a, q, w, z`.
The support set is a proper subset of the index:
`Basis26.isFirstRowVariable` excludes `a, q, w, z`.
-/
theorem Basis26.firstCoeff_support_subset
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis =
        NormalForm.ambientBasis
          A hnormal data.hPairDis data.hUsup)
    (x : Fin i → F2) :
    ↑((data.form18Basis.repr (data.HN.coeffMap 0 x)).support) ⊆ data.M1Block := by
  rw [← Module.Basis.mem_span_image]
  rw [Basis26.NormalForm.M1Block, hb]
  exact Basis26.firstRowSpace_le_span_firstRowBlock A hnormal
    (U := data.U) data.hPairDis data.hUsup
    (Basis26.firstCoeff_mem_rowSpace A data x)

/--
The `M₁` reading property, stated independently of which basis `form18Basis` is: for every
`x`, the `form18Basis.repr` coordinates of `C₀ x` are supported in the eq. (26) `M₁` block.

This is the only consequence of `hb : data.form18Basis = NormalForm.ambientBasis …` that the
`M₁` statements use, and it also holds for the basis-(26) ambient basis
`Basis26.NormalForm.migratedForm18Basis`.  It is supplied

* for the form-(18) ambient basis by `Basis26.readsM1Block_of_ambient` (below, from `hb`);
* for `migratedForm18Basis` by `Basis26.readsM1Block_of_migrated`, with no hypothesis.

It is the conclusion of `Basis26.firstCoeff_support_subset`. -/
def Basis26.NormalForm.ReadsM1Block {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) : Prop :=
  ∀ x : Fin i → F2,
    ↑((data.form18Basis.repr (data.HN.coeffMap 0 x)).support) ⊆ data.M1Block

/-- The `M₁` reading property for the form-(18) ambient basis. -/
theorem Basis26.readsM1Block_of_ambient
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis =
        NormalForm.ambientBasis
          A hnormal data.hPairDis data.hUsup) :
    data.ReadsM1Block :=
  fun x => Basis26.firstCoeff_support_subset A hnormal data hb x

/--
A coordinate factorization of the eq. (26) `M₁` first-row map: for every splitting
`hs : s + (t + …) = i`, the repr coefficient map `reprCoeffMapFun 0` equals
`readMap ∘ Amap ∘ funLeft (Fin.cast hs)` for some full-row-rank `Amap` whose row space avoids
the first basis vector and some linear `readMap`.

The witness `Amap` is the embedding `c ↦ Fin.cons 0 c` that prepends a zero coordinate. Since
`readMap` is unconstrained, the statement describes only this coordinate shape, not the
paper's σ-face construction. -/
theorem Basis26.NormalForm.m1FirstRow_staticCoords_eq_avoidingMap
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (s t : ℕ)
    (hs :
      s +
          (t +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                data.HN.carriers.d0Right) +
              (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                data.HN.carriers.phi5 + data.HN.carriers.phi6))) =
        i) :
    ∃ Amap :
        FullRowRankMap
          (Fin
            (s +
              (t +
                ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                    data.HN.carriers.d0Right) +
                  (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                    data.HN.carriers.phi5 + data.HN.carriers.phi6)))))
          (Fin
            ((s +
                (t +
                  ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                      data.HN.carriers.d0Right) +
                    (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                      data.HN.carriers.phi5 + data.HN.carriers.phi6)))) +
              1)),
      firstBasisVector _ ∉ Amap.rowSpace ∧
        ∃ readMap :
            (Fin
                ((s +
                    (t +
                      ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                          data.HN.carriers.d0Right) +
                        (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                          data.HN.carriers.phi5 + data.HN.carriers.phi6)))) +
                  1) → F2) →ₗ[F2] (data.form18BasisIndex → F2),
          data.reprCoeffMapFun 0 =
            readMap.comp
              ((Amap :
                  (Fin
                      (s +
                        (t +
                          ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                              data.HN.carriers.d0Right) +
                            (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                              data.HN.carriers.phi5 + data.HN.carriers.phi6)))) →
                    F2) →ₗ[F2]
                    (Fin
                        ((s +
                            (t +
                              ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                                  data.HN.carriers.d0Right) +
                                (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                                  data.HN.carriers.phi5 + data.HN.carriers.phi6)))) +
                          1) → F2)).comp
                (LinearMap.funLeft F2 F2 (Fin.cast hs))) := by
  classical
  set d :=
    s +
      (t +
        (data.HN.carriers.sigma1 + data.HN.carriers.sigma2 + data.HN.carriers.d0Right +
          (data.HN.carriers.psi7a + data.HN.carriers.delta1 + data.HN.carriers.phi5 +
            data.HN.carriers.phi6)))
  -- The `e₁`-avoiding full-row-rank witness: prepend a zero head to the
  -- identity square block, `c ↦ Fin.cons 0 c`.  Its row space is `{v | v 0 = 0}`,
  -- which avoids `firstBasisVector`.
  refine
    ⟨⟨{ toFun := fun c => Fin.cons 0 c
        map_add' := by
          intro c e; ext j
          refine Fin.cases ?_ (fun k => ?_) j <;> simp
        map_smul' := by
          intro a c; ext j
          refine Fin.cases ?_ (fun k => ?_) j <;> simp },
       by
         intro c e h
         funext k
         have hk := congr_fun h k.succ
         simpa using hk⟩,
     ?_, ?_⟩
  · -- Avoiding: `firstBasisVector d ∉ rowSpace`, since every row has `0`-head `0`.
    rintro ⟨c, hc⟩
    have h0 := congr_fun hc 0
    simp [firstBasisVector] at h0
  · -- Factorization: `readMap` reads back the whole coefficient map through the
    -- zero-head augmentation (drop the head, undo the `hs` recast).
    refine
      ⟨(data.reprCoeffMapFun 0).comp
          ((LinearMap.funLeft F2 F2 (Fin.cast hs.symm)).comp
            (LinearMap.funLeft F2 F2 Fin.succ)), ?_⟩
    apply LinearMap.ext
    intro T
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1

/--
Tuple-action form of `m1FirstRow_staticCoords_eq_avoidingMap`.

The paper's `tupleLinearMapAction Amap (Fin.cons a₀ (Fin.append a (Fin.append x
y)))` avoiding shape follows from the F2 factorization
`m1FirstRow_staticCoords_eq_avoidingMap`: applying `tupleLinearMapAction_comp`
twice to the factored map turns the tuple action of `data.reprCoeffMapFun 0` on
any ambient form-(18) frequency `w` into the avoiding matrix's tuple action on the
augmented source `u = tupleLinearMapAction readMap w` (whose head/blocks are the
`a₀ / a / x / y` of the avoiding lemma), post-composed with the `hs` rank recast
`tupleLinearMapAction (funLeft (Fin.cast hs))`.

This is the shape that a σ-absorption change of variables in the style of
`avg_sum_prefixFourierCoefficientFunction_avoiding_cons_append_sq_eq` takes as input. -/
theorem Basis26.NormalForm.m1FirstRow_staticCoords_eq_avoidingMap_tupleAction
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (s t : ℕ)
    (hs :
      s +
          (t +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                data.HN.carriers.d0Right) +
              (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                data.HN.carriers.phi5 + data.HN.carriers.phi6))) =
        i)
    {V : Type*} [AddCommGroup V] [Module F2 V] (w : data.form18BasisIndex → V) :
    ∃ Amap :
        FullRowRankMap
          (Fin
            (s +
              (t +
                ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                    data.HN.carriers.d0Right) +
                  (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                    data.HN.carriers.phi5 + data.HN.carriers.phi6)))))
          (Fin
            ((s +
                (t +
                  ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                      data.HN.carriers.d0Right) +
                    (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                      data.HN.carriers.phi5 + data.HN.carriers.phi6)))) +
              1)),
      firstBasisVector _ ∉ Amap.rowSpace ∧
        ∃ u :
            HVertex
              (Fin
                ((s +
                    (t +
                      ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                          data.HN.carriers.d0Right) +
                        (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                          data.HN.carriers.phi5 + data.HN.carriers.phi6)))) +
                  1)) V,
          tupleLinearMapAction (data.reprCoeffMapFun 0) w =
            tupleLinearMapAction (LinearMap.funLeft F2 F2 (Fin.cast hs))
              (tupleLinearMapAction
                (Amap :
                    (Fin
                        (s +
                          (t +
                            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                                data.HN.carriers.d0Right) +
                              (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                                data.HN.carriers.phi5 + data.HN.carriers.phi6)))) →
                      F2) →ₗ[F2]
                      (Fin
                          ((s +
                              (t +
                                ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                                    data.HN.carriers.d0Right) +
                                  (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                                    data.HN.carriers.phi5 + data.HN.carriers.phi6)))) +
                            1) → F2))
                u) := by
  obtain ⟨Amap, hAvoid, readMap, hfact⟩ :=
    m1FirstRow_staticCoords_eq_avoidingMap A data s t hs
  refine ⟨Amap, hAvoid, tupleLinearMapAction readMap w, ?_⟩
  rw [hfact, ← tupleLinearMapAction_comp, ← tupleLinearMapAction_comp]

/--
The dual-frequency action of the repr coefficient map `reprCoeffMapFun 0` (read in the
form-(18) basis) vanishes on every coordinate outside the M₁ block, assuming
`data.ReadsM1Block`.

This is the dual-frequency form of the M₁ support theorem
`Basis26.firstCoeff_support_subset`: each
basis column `reprCoeffMapFun 0 (Pi.single k 1)` is the form-(18) repr of a
vector of M₁'s rowspace, hence supported on the M₁ block; so off the block every
column entry is `0`, and the dual frequency (a column-weighted sum) is `0` there.
In particular it vanishes on the coordinates `a, q, w, z`.
-/
theorem Basis26.firstCoeff_eq_zero_off_block
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hM1 : data.ReadsM1Block)
    (T : Fin i → V) (coord : data.form18BasisIndex)
    (hcoord : coord ∉ data.M1Block) :
    dualFrequencyAction
        (data.reprCoeffMapFun 0 :
          (Fin i → F2) →ₗ[F2] (data.form18BasisIndex → F2)) T coord = 0 := by
  classical
  unfold dualFrequencyAction
  apply Finset.sum_eq_zero
  intro k _
  have hsupp := hM1 (Pi.single k 1)
  have hnotmem :
      coord ∉ (data.form18Basis.repr (data.HN.coeffMap 0 (Pi.single k 1))).support :=
    fun hmem => hcoord (hsupp hmem)
  have hfzero :
      data.form18Basis.repr (data.HN.coeffMap 0 (Pi.single k 1)) coord = 0 := by
    by_contra h
    exact hnotmem (Finsupp.mem_support_iff.mpr h)
  have hzero : (data.reprCoeffMapFun 0 (Pi.single k 1)) coord = 0 := by
    simpa [Basis26.NormalForm.reprCoeffMapFun,
      Basis26.NormalForm.reprCoeffMap] using hfzero
  rw [hzero, zero_smul]

/--
The Section 7 `ambientFrequency` of a clean frequency `T`, evaluated at
`namedAmbientEquiv coord`, is given by the static/live split of `blockSplitEquiv coord`:
`0` on a static coordinate and `T live` on a live coordinate `live`.

This is the `namedAmbientEquiv` analogue of the cardinality-based reindexing lemma
`dualFrequencyAction_reindex_codomain_apply`. It follows from the block classification
`namedAmbientEquiv_apply` and the `@[simp]` lemmas
`ambientFrequency_static`/`ambientFrequency_live`. -/
theorem Basis26.NormalForm.ambientFrequency_namedAmbientEquiv
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    {V : Type*} [Zero V]
    (T : CleanKFrequency V data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
          data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1)
    (coord : data.form18BasisIndex) :
    Eq29.ClearedFrequency.ambientFrequency data.HN.carriers.g
        data.HN.carriers.rRows data.HN.carriers.v data.HN.carriers.d0Left
        data.HN.carriers.d0Right data.HN.carriers.delta1 data.HN.carriers.deltaTail
        data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.gamma
        data.HN.carriers.gammaBar data.HN.carriers.w data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
        data.HN.carriers.psi7b data.HN.carriers.hpsi T
        (data.namedAmbientEquiv coord) =
      Sum.elim (fun _ => (0 : V)) (fun live => T live) (data.blockSplitEquiv coord) := by
  rw [data.namedAmbientEquiv_apply]
  cases hbs : data.blockSplitEquiv coord with
  | inl s => simp
  | inr live => simp

/--
The M₁ live-coordinate factorization, assuming `data.ReadsM1Block`: the live
projection of the repr coefficient map `reprCoeffMapFun 0` factors, as a
linear map, through the §7 first-factor coefficient map
`eq29ClearedK1Map`:

`m1LiveCoeffMap = K1Map.comp m1K1SourceMap`.

Because `eq29ClearedK1Map` is the "scatter" of its seven source blocks
onto the injective target coordinates `eq29ClearedK1Target`, the only
nontrivial content of this identity is that `m1LiveCoeffMap`'s columns vanish
on every live coordinate outside the seven `K₁` target blocks.  The two cases:

* On-target live coordinates (`c = K1Target k₀`): the identity holds definitionally,
  since `m1K1SourceMap` is defined to read `C₀`'s form-(18) entry at exactly the live
  coordinate `blockSplitEquiv.symm (Sum.inr (K1Target k₀))`, which is what
  `K1Map` scatters back to `c`.
* Off-target live coordinates: `K1Map (m1K1SourceMap v) c = 0`, so the identity
  reduces to `m1LiveCoeffMap v c = 0`, i.e. `C₀`'s live projection vanishes off
  the `K₁` target image.  This follows from `hM1` together with the row-side coordinate
  support fact `data.m1LiveSupport` (the converse of `m1Routing`), a field of the
  normal form established by
  `Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_live_is_K1`. -/
theorem m1LiveCoeffMap_eq_K1Map_comp
    (data : Basis26.NormalForm A)
    (hM1 : data.ReadsM1Block) :
    data.m1LiveCoeffMap =
      (eq29ClearedK1Map data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1).comp data.m1K1SourceMap := by
  classical
  let := NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableIndexFintype A data.U
  -- The F2-level scatter facts of `eq29ClearedK1Map`, via
  -- `dualFrequencyAction = apply` (stated so that the left side is not rewritten).
  have hon : ∀ (w : Eq29.ClearedK1Index data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.phi5 data.HN.carriers.phi6
        data.HN.carriers.psi7a data.HN.carriers.d0Right data.HN.carriers.delta1 → F2)
      (k0 : Eq29.ClearedK1Index data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.phi5 data.HN.carriers.phi6
        data.HN.carriers.psi7a data.HN.carriers.d0Right data.HN.carriers.delta1),
      eq29ClearedK1Map data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
          data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1 w
          (eq29ClearedK1Target (sigma3 := data.HN.carriers.sigma3)
            (sigma4 := data.HN.carriers.sigma4) k0) = w k0 := by
    intro w k0
    rw [← dualFrequencyAction_eq_linearMap_apply,
      dualFrequencyAction_eq29ClearedK1Map_target]
  have hoff : ∀ (w : Eq29.ClearedK1Index data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.phi5 data.HN.carriers.phi6
        data.HN.carriers.psi7a data.HN.carriers.d0Right data.HN.carriers.delta1 → F2)
      (c : CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1),
      (∀ k0, eq29ClearedK1Target (sigma3 := data.HN.carriers.sigma3)
        (sigma4 := data.HN.carriers.sigma4) k0 ≠ c) →
      eq29ClearedK1Map data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
          data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1 w c = 0 := by
    intro w c hc
    rw [← dualFrequencyAction_eq_linearMap_apply,
      dualFrequencyAction_eq29ClearedK1Map_eq_zero_of_not_target
        data.HN.carriers.sigma1 data.HN.carriers.sigma2 data.HN.carriers.sigma3
        data.HN.carriers.sigma4 data.HN.carriers.phi5 data.HN.carriers.phi6
        data.HN.carriers.psi7a data.HN.carriers.d0Right data.HN.carriers.delta1
        w c hc]
  refine LinearMap.ext fun v => funext fun c => ?_
  rw [LinearMap.comp_apply]
  by_cases hc : ∃ k0, eq29ClearedK1Target (sigma3 := data.HN.carriers.sigma3)
      (sigma4 := data.HN.carriers.sigma4) k0 = c
  · obtain ⟨k0, rfl⟩ := hc
    rw [hon (data.m1K1SourceMap v) k0]
    simp only [Basis26.NormalForm.m1LiveCoeffMap,
      Basis26.NormalForm.m1K1SourceMap, LinearMap.comp_apply,
      LinearMap.funLeft_apply]
  · rw [hoff (data.m1K1SourceMap v) c (fun k0 h => hc ⟨k0, h⟩)]
    -- Off the `K₁` targets: the live coordinate `blockSplitEquiv.symm (Sum.inr c)` is not in the
    -- `M₁` block (otherwise `m1LiveSupport`, the converse of `m1Routing`, would put `c` on a
    -- `K₁` target, contradicting `hc`), so by the `M₁` block support theorem the
    -- `form18Basis.repr` coefficient of `C₀`'s live projection there is `0`.
    have hnotM1 : data.blockSplitEquiv.symm (Sum.inr c) ∉ data.M1Block := by
      intro hM1
      exact hc (data.m1LiveSupport c hM1)
    have hsupp := hM1 v
    have hrepr :
        data.form18Basis.repr (data.HN.coeffMap 0 v)
          (data.blockSplitEquiv.symm (Sum.inr c)) = 0 := by
      by_contra hne
      exact hnotM1 (hsupp (Finsupp.mem_support_iff.mpr hne))
    have hzero :
        data.reprCoeffMapFun 0 v (data.blockSplitEquiv.symm (Sum.inr c)) = 0 := by
      simpa [Basis26.NormalForm.reprCoeffMapFun,
        Basis26.NormalForm.reprCoeffMap] using hrepr
    simpa [Basis26.NormalForm.m1LiveCoeffMap,
      LinearMap.comp_apply, LinearMap.funLeft_apply] using hzero

/--
Dual-frequency corollary of `m1LiveCoeffMap_eq_K1Map_comp` at the `K₁`-source level: on the
live coordinates, the dual action of `reprCoeffMapFun 0` on the first source frequency
`q.1.1` equals the `K₁` scatter `eq29ClearedK1Map` of the source read-off
`dualFrequencyAction m1K1SourceMap q.1.1`. -/
theorem Basis26.firstLiveCoeff_eq_routedSource
    (data : Basis26.NormalForm A)
    (hM1 : data.ReadsM1Block)
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (q : NormalForm.SourceFrequencies i V)
    (live :
      CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1) :
    dualFrequencyAction
        (data.reprCoeffMapFun 0 :
          (Fin i → F2) →ₗ[F2] (data.form18BasisIndex → F2)) q.1.1
        (data.blockSplitEquiv.symm (Sum.inr live)) =
      dualFrequencyAction
        (eq29ClearedK1Map data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
          data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1)
        (dualFrequencyAction data.m1K1SourceMap q.1.1) live := by
  rw [dualFrequencyAction_comp, ← m1LiveCoeffMap_eq_K1Map_comp A data hM1,
    ← data.dualFrequencyAction_m1LiveCoeffMap_apply]

/--
M₁ live-projection value identity, for the canonical source frequency.

The dual-frequency action of the repr coefficient map `reprCoeffMapFun 0` (the
eq.(26) `M₁` factor, read in the form-(18) basis) on the first source
frequency `q.1.1`, evaluated at the live coordinate
`blockSplitEquiv.symm (Sum.inr live)`, equals the §7 cleared `λ₁` frequency
`T1 (freqOf13 q) live`, provided `freqOf13 q` is the canonical source frequency,
i.e. its seven `K₁` source blocks agree with the read-off
`dualFrequencyAction m1K1SourceMap q.1.1` (hypothesis `hcanon`).

The hypothesis is necessary: for an arbitrary `freqOf13` the left side is fixed by `data`
while the right side varies freely with `freqOf13`.  The proof composes the §7 identity
`T1_eq_dualFrequencyAction_eq29ClearedK1Map` with the factorization corollary
`Basis26.firstLiveCoeff_eq_routedSource`. -/
theorem Basis26.firstLiveCoeff_apply
    (data : Basis26.NormalForm A)
    (hread : data.ReadsM1Block)
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (freqOf13 : NormalForm.SourceFrequencies i V →
      Eq29.ClearedFrequency V data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1)
    (q : NormalForm.SourceFrequencies i V)
    (live :
      CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1)
    (hcanon :
      eq29ClearedK1SourceOf (freqOf13 q) =
        dualFrequencyAction data.m1K1SourceMap q.1.1) :
    dualFrequencyAction
        (data.reprCoeffMapFun 0 :
          (Fin i → F2) →ₗ[F2] (data.form18BasisIndex → F2)) q.1.1
        (data.blockSplitEquiv.symm (Sum.inr live)) =
      Eq29.ClearedFrequency.T1 (freqOf13 q) live := by
  rw [T1_eq_dualFrequencyAction_eq29ClearedK1Map, hcanon]
  exact Basis26.firstLiveCoeff_eq_routedSource A data hread q live

end

end Grassmann.Pseudorandom
