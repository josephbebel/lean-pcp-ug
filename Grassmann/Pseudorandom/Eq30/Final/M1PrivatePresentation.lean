import Grassmann.Pseudorandom.Eq30.Final.PrivateReadout
import Grassmann.Pseudorandom.Eq30.StaticBatch.TransportLinear
import Grassmann.Pseudorandom.Lemma72.OuterSplit

/-!
# The final M1-private presentation

Part of the proof of equation (30) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), in the bound of `Term₁` (Lemma 7.2, which pairs
`M₁` with `M₃`). This file is linear algebra only: it involves no function `F`, no Fourier
coefficient and no averages.

A static coordinate is *M1-private* when, of the two factors of `Term₁`, only the `M₁` factor
reads it; `Qt` is the block of private coordinates of Lemma 7.2 (the `t`-block of Lemma 3.20),
GammaBar is the pure-left block `u_{Γ̄}`, the private Delta batch is `Δ[2:m]` (its `P` copy is
`p_{Δ[2:m]}`), and *final* coordinates are those after Step 3 of §5.5.

The M1-private batch (`FinalM1PrivateBatch`) consists of the M1-private outer coordinates, the
`P` copy of the private Delta batch and the final GammaBar batch; `m1FinalPrivateSemanticStatic`
is the static assignment it determines, with all other static variables zero. Its readout on the
selected `Qt` source rows of the first paper row (`m1FinalPrivateSelectedReadout`) is a
block-triangular linear map on `X ⊕ GammaBar`:

```text
R(x, g) = (A x, g + C x)
```

where `x` is the five-block non-GammaBar private input, `g` is the final GammaBar input, `A` is
the non-GammaBar-to-non-GammaBar block and `C` is a linear correction into the GammaBar output,
which need not vanish. The GammaBar column `R(0, g) = (0, g)` is
`finalGammaBarSourceReadout_nonGamma` together with `finalGammaBarSourceReadout`, restated here
for the private batch. Several results assume `hb : data.form18Basis = data.migratedForm18Basis`,
i.e. that the form-(18) basis of `data` is basis (26) written on the form-(18) index
(`Basis26.NormalForm.migratedForm18Basis`). The file proves:

1. under `hb`, the block `A` is a relabelling of coordinates, hence bijective
   (`m1FinalNonGammaPrivateReadout_bijective`);
2. the readout is therefore a linear equivalence `m1FinalPrivateReadoutEquiv`, obtained from
   bijectivity; by the block form, its inverse is `(y, h) ↦ (A⁻¹ y, h + C (A⁻¹ y))` in
   characteristic two (this formula is not stated in Lean);
3. the readout of the private-only static assignment vanishes on every other source row
   (`m1FinalPrivateSelectedReadout_support`);
4. the resulting pairing identity `m1FinalPrivatePresentation`, and its shift form
   `m1FinalPrivateStaticShift`, used for the M1 conditional mass.

The readout equivalence is in general different from the identification of index types
`termOneM1FinalPrivateBatchEquivQt`, since the readout may contain the correction `C`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The final M1-private batch: assignments to the M1-private outer coordinates, to the `P` copy of
the private Delta batch, and to the final GammaBar batch. The other static variables (common
outer, M3-private outer, `Psi7b`, `Delta_Q`) are zero in `m1FinalPrivateSemanticStatic`. -/
abbrev MainTheorem.Eq30.FinalM1PrivateBatch
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  (((MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) ×
      MainTheorem.Eq30.FinalStaticDelta data V) ×
    MainTheorem.Eq30.FinalStaticGammaBar data V)

/-- The three-way outer split sends the zero batch to the zero outer
assignment. -/
theorem MainTheorem.Eq30.termOneStaticOuterEquiv_symm_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommMonoid V] [Module F2 V] :
    (MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm ((0, 0), 0) =
      0 := by
  rw [Equiv.symm_apply_eq]
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> funext i <;>
    rcases i with i | i <;> rfl

/-- The private-only semantic static assignment: the common outer key, the
M3-private outer coordinates, `Psi7b`, and `Delta_Q` are all zero; the only
nonzero variables are the M1-private outer block, `Delta_P`, and final
GammaBar. -/
noncomputable def MainTheorem.Eq30.m1FinalPrivateSemanticStatic
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommMonoid V] [Module F2 V]
    (values : MainTheorem.Eq30.FinalM1PrivateBatch data V) :
    HVertex (data.source.simultaneousStaticIndex A) V :=
  MainTheorem.Eq30.semanticStaticOfFinalBatches data V
    ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
      ((0, values.1.1), 0))
    values.2 0 values.1.2 0

/-- A batch with only the GammaBar part nonzero gives the GammaBar-only static assignment
`semanticStaticOfFinalBatches data V 0 gammaBar 0 0 0` studied in
`Grassmann.Pseudorandom.Eq30.Final.PrivateReadout`. -/
theorem MainTheorem.Eq30.m1FinalPrivateSemanticStatic_gammaBarOnly
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommMonoid V] [Module F2 V]
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V) :
    MainTheorem.Eq30.m1FinalPrivateSemanticStatic data V ((0, 0), gammaBar) =
      MainTheorem.Eq30.semanticStaticOfFinalBatches data V 0 gammaBar 0 0 0 := by
  unfold MainTheorem.Eq30.m1FinalPrivateSemanticStatic
  rw [MainTheorem.Eq30.termOneStaticOuterEquiv_symm_zero]

/-- The three-way outer split `termOneStaticOuterEquiv` is additive. -/
theorem MainTheorem.Eq30.termOneStaticOuterEquiv_add'
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommGroup V] [Module F2 V]
    (a b : MainTheorem.Eq30.FinalStaticOuter data V) :
    MainTheorem.Eq30.termOneStaticOuterEquiv data V (a + b) =
      MainTheorem.Eq30.termOneStaticOuterEquiv data V a +
        MainTheorem.Eq30.termOneStaticOuterEquiv data V b := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> funext i <;>
    rcases i with i | i <;> rfl

/-- Hence its inverse is additive. -/
theorem MainTheorem.Eq30.termOneStaticOuterEquiv_symm_add'
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommGroup V] [Module F2 V]
    (a b : ((MainTheorem.Eq30.TermOneCommonOuterIndex data → V) ×
        (MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)) ×
      (MainTheorem.Eq30.TermOneThirdPrivateIndex data → V)) :
    (MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm (a + b) =
      (MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm a +
        (MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm b := by
  apply (MainTheorem.Eq30.termOneStaticOuterEquiv data V).injective
  rw [Equiv.apply_symm_apply,
    MainTheorem.Eq30.termOneStaticOuterEquiv_add' data V,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The private-only semantic static assignment is additive in the batch. -/
theorem MainTheorem.Eq30.m1FinalPrivateSemanticStatic_add
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommGroup V] [Module F2 V]
    (u w : MainTheorem.Eq30.FinalM1PrivateBatch data V) :
    MainTheorem.Eq30.m1FinalPrivateSemanticStatic data V (u + w) =
      MainTheorem.Eq30.m1FinalPrivateSemanticStatic data V u +
        MainTheorem.Eq30.m1FinalPrivateSemanticStatic data V w := by
  unfold MainTheorem.Eq30.m1FinalPrivateSemanticStatic
  have houter :
      (MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
          ((0, (u + w).1.1), 0) =
        (MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
            ((0, u.1.1), 0) +
          (MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
            ((0, w.1.1), 0) := by
    rw [← MainTheorem.Eq30.termOneStaticOuterEquiv_symm_add' data V]
    congr 1
    refine Prod.ext (Prod.ext ?_ rfl) ?_ <;> simp
  rw [houter]
  simpa using
    MainTheorem.Eq30.semanticStaticOfFinalBatches_add data V
      ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm ((0, u.1.1), 0))
      ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm ((0, w.1.1), 0))
      u.2 w.2 0 0 u.1.2 w.1.2 0 0

/-- The readout of the private-only static assignment on the selected `Qt` source rows: the
tuple action of the static part of the first paper row's map on
`m1FinalPrivateSemanticStatic data V values`, evaluated at the source row
`m1FirstRowPhysicalQtSourceRow q`. -/
noncomputable def MainTheorem.Eq30.m1FinalPrivateSelectedReadout
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommMonoid V] [Module F2 V]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (values : MainTheorem.Eq30.FinalM1PrivateBatch data V)
    (q : FirstInputQtIndex data.HN.carriers.n2 data.HN.carriers.deltaTail
      data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.v
      data.HN.carriers.gammaBar) : V :=
  tupleLinearMapAction
    (data.paperStaticMap (data.paperRows hnormal 0))
    (MainTheorem.Eq30.m1FinalPrivateSemanticStatic data V values)
    (data.m1FirstRowPhysicalQtSourceRow q)

/-- The private-only semantic static assignment as an `F2`-linear map.

Additivity is `m1FinalPrivateSemanticStatic_add`; homogeneity is free over
`F2` by `linearMapOfAddF2`. -/
noncomputable def MainTheorem.Eq30.m1FinalPrivateSemanticStaticLinear
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommGroup V] [Module F2 V] :
    MainTheorem.Eq30.FinalM1PrivateBatch data V →ₗ[F2]
      HVertex (data.source.simultaneousStaticIndex A) V :=
  linearMapOfAddF2 (MainTheorem.Eq30.m1FinalPrivateSemanticStatic data V)
    (MainTheorem.Eq30.m1FinalPrivateSemanticStatic_add data V)

/-- The selected readout as an `F2`-linear map on the private batch, defined as the composite of
`m1FinalPrivateSemanticStaticLinear`, the tuple action of the static row map, and restriction to
the selected rows. It agrees with `m1FinalPrivateSelectedReadout` by
`m1FinalPrivateSelectedReadoutLinear_apply`; defining it by proving `map_add'`/`map_smul'` for
the unfolded readout instead times out in `whnf`. -/
noncomputable def MainTheorem.Eq30.m1FinalPrivateSelectedReadoutLinear
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommGroup V] [Module F2 V]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    MainTheorem.Eq30.FinalM1PrivateBatch data V →ₗ[F2]
      (FirstInputQtIndex data.HN.carriers.n2 data.HN.carriers.deltaTail
        data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.v
        data.HN.carriers.gammaBar → V) :=
  (LinearMap.funLeft F2 V data.m1FirstRowPhysicalQtSourceRow).comp
    ((tupleLinearMapActionLinear
        (data.paperStaticMap (data.paperRows hnormal 0))).comp
      (MainTheorem.Eq30.m1FinalPrivateSemanticStaticLinear data V))


/-- The GammaBar column of the block-triangular readout, non-GammaBar part: `R(0, g)` vanishes on
the five non-GammaBar output blocks. This restates `finalGammaBarSourceReadout_nonGamma` for the
private batch. -/
theorem MainTheorem.Eq30.m1FinalPrivateSelectedReadout_gammaBar_nonGamma
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (q : ((((Fin data.HN.carriers.n2 ⊕
        Fin data.HN.carriers.deltaTail) ⊕
      Fin data.HN.carriers.omega1) ⊕
      Fin data.HN.carriers.omega2) ⊕ Fin data.HN.carriers.v)) :
    MainTheorem.Eq30.m1FinalPrivateSelectedReadout data V hnormal
      ((0, 0), gammaBar) (Sum.inl q) = 0 := by
  unfold MainTheorem.Eq30.m1FinalPrivateSelectedReadout
  rw [MainTheorem.Eq30.m1FinalPrivateSemanticStatic_gammaBarOnly]
  exact finalGammaBarSourceReadout_nonGamma data hnormal gammaBar q

/-- The GammaBar column of the block-triangular readout, GammaBar part: under `hb`, `R(0, g)` is `g`
on the GammaBar output block (up to the cast of counts). This restates
`finalGammaBarSourceReadout` for the private batch. -/
theorem MainTheorem.Eq30.m1FinalPrivateSelectedReadout_gammaBar_diagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (g : Fin data.HN.carriers.gammaBar) :
    MainTheorem.Eq30.m1FinalPrivateSelectedReadout data V hnormal
      ((0, 0), gammaBar) (Sum.inr g) =
      gammaBar (Fin.cast data.countsMatch.gammaBar_eq g) := by
  unfold MainTheorem.Eq30.m1FinalPrivateSelectedReadout
  rw [MainTheorem.Eq30.m1FinalPrivateSemanticStatic_gammaBarOnly]
  exact finalGammaBarSourceReadout data hnormal hb gammaBar g

/-- Block `A` is a coordinate restriction. Under `hb`, the non-GammaBar selected `Qt` row `q` is
the basis-(26) vector `basis26 (Sum.inl (firstSelectedPrivateStaticIndex … q))`, so its readout
is the value of `m1FinalPrivateSemanticStatic data V values` at that one static coordinate. In
particular `A` is not a `5 × 5` minor of a change of basis. -/
theorem MainTheorem.Eq30.m1FinalPrivateSelectedReadout_nonGamma
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (values : MainTheorem.Eq30.FinalM1PrivateBatch data V)
    (q : ((((Fin data.HN.carriers.n2 ⊕
        Fin data.HN.carriers.deltaTail) ⊕
      Fin data.HN.carriers.omega1) ⊕
      Fin data.HN.carriers.omega2) ⊕ Fin data.HN.carriers.v)) :
    MainTheorem.Eq30.m1FinalPrivateSelectedReadout data V hnormal values
        (Sum.inl q) =
      MainTheorem.Eq30.m1FinalPrivateSemanticStatic data V values
        (Basis26.firstSelectedPrivateStaticIndex data.countsMatch.rRows_eq
          data.countsMatch.v_eq data.countsMatch.deltaTail_eq
          data.countsMatch.omega1_eq data.countsMatch.omega2_eq q) := by
  classical
  unfold MainTheorem.Eq30.m1FinalPrivateSelectedReadout tupleLinearMapAction
  have hpaperCoeff :
      (data.paperStaticMap (data.paperRows hnormal 0))
          (Pi.single (data.m1FirstRowPhysicalQtSourceRow (Sum.inl q)) 1) =
        fun static =>
          (data.basis26Basis hnormal).repr
            (data.HN.coeffMap 0
              (Pi.single
                (data.m1FirstRowPhysicalQtSourceRow (Sum.inl q)) 1))
            (Sum.inl static) := by
    funext static
    unfold Basis26.NormalForm.paperStaticMap Basis26.NormalForm.paperRows
      Basis26.NormalForm.paperRow
    simp only [LinearMap.comp_apply, LinearMap.funLeft_apply,
      FullRowRankMap.coe_codomainLinEquivAction]
    exact data.paperCoordinateEquiv_apply_split hnormal
      (data.HN.coeffMap 0
        (Pi.single (data.m1FirstRowPhysicalQtSourceRow (Sum.inl q)) 1))
      (Sum.inl static)
  rw [hpaperCoeff]
  -- Resolve the `FirstInputQtIndex` `match` in a type-ascribed `have`; left in
  -- place it stays stuck (the motive blocks iota) and blocks every rewrite.
  have hrow :
      data.HN.coeffMap 0
          (Pi.single (data.m1FirstRowPhysicalQtSourceRow (Sum.inl q)) 1) =
        data.form18Basis
          (m1QtSourceCoord data.blockSplitEquiv (Sum.inl q)) :=
    data.coeffMap_zero_single_m1FirstRowPhysicalQtSourceRow (Sum.inl q)
  rw [hrow, hb, Basis26.NormalForm.migratedForm18Basis_apply,
    data.form18ToBasis26Index_m1QtSourceCoord]
  -- The basis-(26) representation of a basis-(26) atom is the Kronecker delta,
  -- so the frequency pairing collapses to a single semantic static value.
  have hbasis : data.basis26 = data.basis26Basis hnormal := rfl
  rw [hbasis]
  unfold frequencyCombination
  rw [Fintype.linearCombination_apply,
    Finset.sum_eq_single
      (Basis26.firstSelectedPrivateStaticIndex data.countsMatch.rRows_eq
        data.countsMatch.v_eq data.countsMatch.deltaTail_eq
        data.countsMatch.omega1_eq data.countsMatch.omega2_eq q)
      (fun static _ hstatic => by
        rw [(data.basis26Basis hnormal).repr_self_apply,
          ite_eq_right (fun hEq => hstatic (Sum.inl.inj hEq).symm), zero_smul])
      (fun hmem => absurd (Finset.mem_univ _) hmem),
    (data.basis26Basis hnormal).repr_self_apply, ite_eq_left rfl, one_smul]

/-! ### Block `A`: the five selected coordinates

Each of the five non-GammaBar selected `Qt` roles reads one coordinate of the private batch. The
`n2` role passes through the removed-row split `termOneRemovedRowEquiv`. -/

-- The `maxRecDepth` limit is raised: at the default, elaboration hits "maximum
-- recursion depth has been reached" (not a heartbeat timeout) while checking the
-- `rfl` (or, for `_selected_n2` below, the `conv`/`simp`/`rw`/`rfl` chain) against
-- the deeply nested `Sum.inl`/`Sum.inr`/`Fin.cast` selected-index term.  All
-- five overrides in this section (`_selected_n2`, `_selected_deltaTail`,
-- `_selected_omega1`, `_selected_omega2`, `_selected_v`) have the same cause.
set_option maxRecDepth 8000 in
/-- The `n2` selected role reads the M1-private removed-row (`r13`) block. -/
theorem MainTheorem.Eq30.m1FinalPrivateSemanticStatic_selected_n2
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (x1 : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)
    (x2 : MainTheorem.Eq30.FinalStaticDelta data V)
    (j : Fin data.HN.carriers.n2) :
    MainTheorem.Eq30.m1FinalPrivateSemanticStatic data V ((x1, x2), 0)
        (Basis26.firstSelectedPrivateStaticIndex data.countsMatch.rRows_eq
          data.countsMatch.v_eq data.countsMatch.deltaTail_eq
          data.countsMatch.omega1_eq data.countsMatch.omega2_eq
          (Sum.inl (Sum.inl (Sum.inl (Sum.inl j))))) =
      x1 (Sum.inl (Sum.inl (Fin.cast data.HN.carriers.r13_eq_n2.symm j))) := by
  -- `termOneStaticCoreEquiv` matches on `termOneRemovedRowEquiv data row`; the
  -- scrutinee is invisible to `rw` until the two `whnf`s expose it.
  conv_lhs =>
    whnf
    arg 3
    whnf
  simp only [finCongr_apply, Fin.cast_mk]
  rw [MainTheorem.Eq30.termOneRemovedRowEquiv_n2]
  rfl

set_option maxRecDepth 8000 in
/-- The `Δ_[2:m]` selected role reads the `Δ_P` batch. -/
theorem MainTheorem.Eq30.m1FinalPrivateSemanticStatic_selected_deltaTail
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (x1 : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)
    (x2 : MainTheorem.Eq30.FinalStaticDelta data V)
    (j : Fin data.HN.carriers.deltaTail) :
    MainTheorem.Eq30.m1FinalPrivateSemanticStatic data V ((x1, x2), 0)
        (Basis26.firstSelectedPrivateStaticIndex data.countsMatch.rRows_eq
          data.countsMatch.v_eq data.countsMatch.deltaTail_eq
          data.countsMatch.omega1_eq data.countsMatch.omega2_eq
          (Sum.inl (Sum.inl (Sum.inl (Sum.inr j))))) =
      x2 (Fin.cast data.countsMatch.deltaTail_eq j) := by
  rfl

set_option maxRecDepth 8000 in
/-- The `Ω₁` selected role reads the M1-private `Ω₁` outer block. -/
theorem MainTheorem.Eq30.m1FinalPrivateSemanticStatic_selected_omega1
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (x1 : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)
    (x2 : MainTheorem.Eq30.FinalStaticDelta data V)
    (j : Fin data.HN.carriers.omega1) :
    MainTheorem.Eq30.m1FinalPrivateSemanticStatic data V ((x1, x2), 0)
        (Basis26.firstSelectedPrivateStaticIndex data.countsMatch.rRows_eq
          data.countsMatch.v_eq data.countsMatch.deltaTail_eq
          data.countsMatch.omega1_eq data.countsMatch.omega2_eq
          (Sum.inl (Sum.inl (Sum.inr j)))) =
      x1 (Sum.inr (Sum.inl j)) := by
  rfl

set_option maxRecDepth 8000 in
/-- The `Ω₂` selected role reads the M1-private `Ω₂` outer block. -/
theorem MainTheorem.Eq30.m1FinalPrivateSemanticStatic_selected_omega2
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (x1 : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)
    (x2 : MainTheorem.Eq30.FinalStaticDelta data V)
    (j : Fin data.HN.carriers.omega2) :
    MainTheorem.Eq30.m1FinalPrivateSemanticStatic data V ((x1, x2), 0)
        (Basis26.firstSelectedPrivateStaticIndex data.countsMatch.rRows_eq
          data.countsMatch.v_eq data.countsMatch.deltaTail_eq
          data.countsMatch.omega1_eq data.countsMatch.omega2_eq
          (Sum.inl (Sum.inr j))) =
      x1 (Sum.inr (Sum.inr j)) := by
  rfl

set_option maxRecDepth 8000 in
/-- The common `v` selected role reads the M1-private `v` outer block. -/
theorem MainTheorem.Eq30.m1FinalPrivateSemanticStatic_selected_v
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (x1 : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)
    (x2 : MainTheorem.Eq30.FinalStaticDelta data V)
    (j : Fin data.HN.carriers.v) :
    MainTheorem.Eq30.m1FinalPrivateSemanticStatic data V ((x1, x2), 0)
        (Basis26.firstSelectedPrivateStaticIndex data.countsMatch.rRows_eq
          data.countsMatch.v_eq data.countsMatch.deltaTail_eq
          data.countsMatch.omega1_eq data.countsMatch.omega2_eq
          (Sum.inr j)) =
      x1 (Sum.inl (Sum.inr j)) := by
  rfl

/-- The index bijection behind block `A`: the five non-GammaBar selected `Qt` roles correspond to
the M1-private outer coordinates together with the `Δ_P` batch. The `n2 ↦ r13` and `Δ_[2:m]`
components are casts along equalities of counts; the other three are identities. -/
def MainTheorem.Eq30.gateOneSelectedIndexEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    ((((Fin data.HN.carriers.n2 ⊕ Fin data.HN.carriers.deltaTail) ⊕
        Fin data.HN.carriers.omega1) ⊕ Fin data.HN.carriers.omega2) ⊕
      Fin data.HN.carriers.v) ≃
      (MainTheorem.Eq30.TermOneFirstPrivateIndex data ⊕
        Fin data.source.deltaTailCount) where
  toFun
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl j))) =>
        Sum.inl (Sum.inl (Sum.inl
          (Fin.cast data.HN.carriers.r13_eq_n2.symm j)))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr j))) =>
        Sum.inr (Fin.cast data.countsMatch.deltaTail_eq j)
    | Sum.inl (Sum.inl (Sum.inr j)) => Sum.inl (Sum.inr (Sum.inl j))
    | Sum.inl (Sum.inr j) => Sum.inl (Sum.inr (Sum.inr j))
    | Sum.inr j => Sum.inl (Sum.inl (Sum.inr j))
  invFun
    | Sum.inl (Sum.inl (Sum.inl j)) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Fin.cast data.HN.carriers.r13_eq_n2 j))))
    | Sum.inl (Sum.inl (Sum.inr j)) => Sum.inr j
    | Sum.inl (Sum.inr (Sum.inl j)) => Sum.inl (Sum.inl (Sum.inr j))
    | Sum.inl (Sum.inr (Sum.inr j)) => Sum.inl (Sum.inr j)
    | Sum.inr j =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inr
          (Fin.cast data.countsMatch.deltaTail_eq.symm j))))
  left_inv := by
    rintro ((((j | j) | j) | j) | j) <;> simp
  right_inv := by
    rintro (((j | j) | (j | j)) | j) <;> simp

/-- The equivalence of assignment spaces induced by `gateOneSelectedIndexEquiv`, from the
non-GammaBar private batch to assignments on the five non-GammaBar selected `Qt` roles. -/
def MainTheorem.Eq30.gateOneSelectedAssignmentEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :
    ((MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) ×
        MainTheorem.Eq30.FinalStaticDelta data V) ≃
      (((((Fin data.HN.carriers.n2 ⊕ Fin data.HN.carriers.deltaTail) ⊕
          Fin data.HN.carriers.omega1) ⊕ Fin data.HN.carriers.omega2) ⊕
        Fin data.HN.carriers.v) → V) :=
  (Equiv.sumArrowEquivProdArrow (MainTheorem.Eq30.TermOneFirstPrivateIndex data)
      (Fin data.source.deltaTailCount) V).symm.trans
    (Equiv.arrowCongr (MainTheorem.Eq30.gateOneSelectedIndexEquiv data).symm
      (Equiv.refl V))

theorem MainTheorem.Eq30.gateOneSelectedAssignmentEquiv_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    (x : (MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) ×
      MainTheorem.Eq30.FinalStaticDelta data V)
    (q : (((Fin data.HN.carriers.n2 ⊕ Fin data.HN.carriers.deltaTail) ⊕
        Fin data.HN.carriers.omega1) ⊕ Fin data.HN.carriers.omega2) ⊕
      Fin data.HN.carriers.v) :
    MainTheorem.Eq30.gateOneSelectedAssignmentEquiv data V x q =
      Sum.elim x.1 x.2
        (MainTheorem.Eq30.gateOneSelectedIndexEquiv data q) := by
  rfl

/-- Block `A` in closed form: under `hb`, at zero GammaBar input the non-GammaBar selected readout
is the relabelling `gateOneSelectedAssignmentEquiv`. -/
theorem MainTheorem.Eq30.m1FinalPrivateSelectedReadout_nonGamma_gateOne
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (x : (MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) ×
      MainTheorem.Eq30.FinalStaticDelta data V)
    (q : ((((Fin data.HN.carriers.n2 ⊕
        Fin data.HN.carriers.deltaTail) ⊕
      Fin data.HN.carriers.omega1) ⊕
      Fin data.HN.carriers.omega2) ⊕ Fin data.HN.carriers.v)) :
    MainTheorem.Eq30.m1FinalPrivateSelectedReadout data V hnormal
        (x, 0) (Sum.inl q) =
      MainTheorem.Eq30.gateOneSelectedAssignmentEquiv data V x q := by
  rw [MainTheorem.Eq30.m1FinalPrivateSelectedReadout_nonGamma
      data hnormal hb,
    MainTheorem.Eq30.gateOneSelectedAssignmentEquiv_apply]
  rcases q with (((j | j) | j) | j) | j
  · exact MainTheorem.Eq30.m1FinalPrivateSemanticStatic_selected_n2
      data x.1 x.2 j
  · exact MainTheorem.Eq30.m1FinalPrivateSemanticStatic_selected_deltaTail
      data x.1 x.2 j
  · exact MainTheorem.Eq30.m1FinalPrivateSemanticStatic_selected_omega1
      data x.1 x.2 j
  · exact MainTheorem.Eq30.m1FinalPrivateSemanticStatic_selected_omega2
      data x.1 x.2 j
  · exact MainTheorem.Eq30.m1FinalPrivateSemanticStatic_selected_v
      data x.1 x.2 j

/-- Block `A` is bijective: under `hb`, at zero GammaBar input, the non-GammaBar outputs of the
selected readout depend bijectively on the non-GammaBar private input. The GammaBar output of
the same input (the correction `C`) is not described here. -/
theorem MainTheorem.Eq30.m1FinalNonGammaPrivateReadout_bijective
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis) :
    Function.Bijective
      (fun x : (MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) ×
          MainTheorem.Eq30.FinalStaticDelta data V =>
        fun q : ((((Fin data.HN.carriers.n2 ⊕
            Fin data.HN.carriers.deltaTail) ⊕
          Fin data.HN.carriers.omega1) ⊕
          Fin data.HN.carriers.omega2) ⊕ Fin data.HN.carriers.v) =>
          MainTheorem.Eq30.m1FinalPrivateSelectedReadout data V hnormal
            (x, 0) (Sum.inl q)) := by
  -- Block `A` is an index relabelling. Under `hb` the selected `Qt` row is
  -- the basis-(26) vector `basis26 (Sum.inl (firstSelectedPrivateStaticIndex … q))`
  -- (`Basis26.NormalForm.form18ToBasis26Index_m1QtSourceCoord`), so the Kronecker
  -- collapse `m1FinalPrivateSelectedReadout_nonGamma` turns the readout into a single
  -- semantic static coordinate, and the five `m1FinalPrivateSemanticStatic_selected_*`
  -- lemmas identify that coordinate with one entry of the private batch, along
  -- `gateOneSelectedIndexEquiv`. (With the form-(18) rows instead, block `A` would be the
  -- `{deltaTail, omega1, omega2}` submatrix of the six-block `a7PHeadCoordinateEquiv`,
  -- which is not invertible in general.)
  have hmap :
      (fun x : (MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) ×
          MainTheorem.Eq30.FinalStaticDelta data V =>
        fun q : ((((Fin data.HN.carriers.n2 ⊕
            Fin data.HN.carriers.deltaTail) ⊕
          Fin data.HN.carriers.omega1) ⊕
          Fin data.HN.carriers.omega2) ⊕ Fin data.HN.carriers.v) =>
          MainTheorem.Eq30.m1FinalPrivateSelectedReadout data V hnormal
            (x, 0) (Sum.inl q)) =
        MainTheorem.Eq30.gateOneSelectedAssignmentEquiv data V := by
    funext x q
    exact MainTheorem.Eq30.m1FinalPrivateSelectedReadout_nonGamma_gateOne
      data hnormal hb x q
  rw [hmap]
  exact (MainTheorem.Eq30.gateOneSelectedAssignmentEquiv data V).bijective

/-- The linear form of the selected readout agrees with the readout. The two sides are
definitionally equal, but checking this by `rfl` unfolds the basis-(26) static index type and
times out, so the proof unfolds the definitions with `simp only`. -/
theorem MainTheorem.Eq30.m1FinalPrivateSelectedReadoutLinear_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommGroup V] [Module F2 V]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (values : MainTheorem.Eq30.FinalM1PrivateBatch data V)
    (q : FirstInputQtIndex data.HN.carriers.n2 data.HN.carriers.deltaTail
      data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.v
      data.HN.carriers.gammaBar) :
    MainTheorem.Eq30.m1FinalPrivateSelectedReadoutLinear data V hnormal
        values q =
      MainTheorem.Eq30.m1FinalPrivateSelectedReadout data V hnormal values q := by
  simp only [MainTheorem.Eq30.m1FinalPrivateSelectedReadoutLinear,
    MainTheorem.Eq30.m1FinalPrivateSelectedReadout,
    MainTheorem.Eq30.m1FinalPrivateSemanticStaticLinear,
    LinearMap.comp_apply, LinearMap.funLeft_apply,
    tupleLinearMapActionLinear, linearMapOfAddF2,
    LinearMap.coe_mk, AddHom.coe_mk]

/-- The selected readout is additive in the private batch, via its linear form. -/
theorem MainTheorem.Eq30.m1FinalPrivateSelectedReadout_add
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommGroup V] [Module F2 V]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (u w : MainTheorem.Eq30.FinalM1PrivateBatch data V)
    (q : FirstInputQtIndex data.HN.carriers.n2 data.HN.carriers.deltaTail
      data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.v
      data.HN.carriers.gammaBar) :
    MainTheorem.Eq30.m1FinalPrivateSelectedReadout data V hnormal (u + w) q =
      MainTheorem.Eq30.m1FinalPrivateSelectedReadout data V hnormal u q +
        MainTheorem.Eq30.m1FinalPrivateSelectedReadout data V hnormal w q := by
  rw [← MainTheorem.Eq30.m1FinalPrivateSelectedReadoutLinear_apply data V
      hnormal u q,
    ← MainTheorem.Eq30.m1FinalPrivateSelectedReadoutLinear_apply data V
      hnormal w q,
    ← MainTheorem.Eq30.m1FinalPrivateSelectedReadoutLinear_apply data V
      hnormal (u + w) q,
    map_add]
  rfl

/-- A block-triangular map `(x, g) ↦ (a x, c x + b g)` into a sum-indexed assignment space is
bijective when its diagonal blocks `a` and `b` are; the correction `c` is subtracted off. -/
theorem bijective_of_blockTriangularSum
    {X G : Type*} {α β : Type u} {V : Type v} [AddCommGroup V]
    (F : X × G → (α ⊕ β → V))
    (a : X → (α → V)) (c : X → (β → V)) (b : G → (β → V))
    (ha : Function.Bijective a) (hb : Function.Bijective b)
    (hleft : ∀ (p : X × G) (q : α), F p (Sum.inl q) = a p.1 q)
    (hright : ∀ (p : X × G) (q : β), F p (Sum.inr q) = c p.1 q + b p.2 q) :
    Function.Bijective F := by
  constructor
  · rintro ⟨x, g⟩ ⟨x', g'⟩ h
    have hx : a x = a x' := by
      funext q
      rw [← hleft (x, g) q, ← hleft (x', g') q, h]
    obtain rfl : x = x' := ha.1 hx
    have hg : b g = b g' := by
      funext q
      have h1 := congrFun h (Sum.inr q)
      rw [hright (x, g) q, hright (x, g') q] at h1
      exact add_left_cancel h1
    exact Prod.ext rfl (hb.1 hg)
  · intro y
    obtain ⟨x, hx⟩ := ha.2 (fun q => y (Sum.inl q))
    obtain ⟨g, hg⟩ := hb.2 (fun q => y (Sum.inr q) - c x q)
    refine ⟨(x, g), ?_⟩
    funext q
    rcases q with q | q
    · rw [hleft (x, g) q, hx]
    · rw [hright (x, g) q]
      have hgq := congrFun hg q
      rw [hgq]
      abel

/-- The GammaBar diagonal block of the selected readout: the equivalence of assignment spaces
induced by the cast `Fin gammaBar ≃ Fin finalGammaBarCount` along the equality of counts. -/
def MainTheorem.Eq30.gateOneGammaBarEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :
    MainTheorem.Eq30.FinalStaticGammaBar data V ≃
      (Fin data.HN.carriers.gammaBar → V) :=
  (Equiv.arrowCongr (finCongr data.countsMatch.gammaBar_eq)
    (Equiv.refl V)).symm

theorem MainTheorem.Eq30.gateOneGammaBarEquiv_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (g : Fin data.HN.carriers.gammaBar) :
    MainTheorem.Eq30.gateOneGammaBarEquiv data V gammaBar g =
      gammaBar (Fin.cast data.countsMatch.gammaBar_eq g) :=
  rfl

/-- Under `hb`, the linear selected readout is bijective: it is block triangular with bijective
diagonal blocks `gateOneSelectedAssignmentEquiv` and `gateOneGammaBarEquiv`
(`bijective_of_blockTriangularSum`). -/
theorem MainTheorem.Eq30.m1FinalPrivateSelectedReadoutLinear_bijective
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis) :
    Function.Bijective
      (MainTheorem.Eq30.m1FinalPrivateSelectedReadoutLinear data V hnormal) := by
  have hsplit : ∀ p : MainTheorem.Eq30.FinalM1PrivateBatch data V,
      p = ((p.1, (0 : MainTheorem.Eq30.FinalStaticGammaBar data V)) +
        ((0 : (MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) ×
          MainTheorem.Eq30.FinalStaticDelta data V), p.2)) := by
    rintro ⟨x, g⟩
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  have hzero :
      ((0 : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V),
        (0 : MainTheorem.Eq30.FinalStaticDelta data V)) =
        (0 : (MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) ×
          MainTheorem.Eq30.FinalStaticDelta data V) := rfl
  refine bijective_of_blockTriangularSum
    (fun p : MainTheorem.Eq30.FinalM1PrivateBatch data V =>
      MainTheorem.Eq30.m1FinalPrivateSelectedReadoutLinear data V hnormal p)
    (MainTheorem.Eq30.gateOneSelectedAssignmentEquiv data V)
    (fun x q => MainTheorem.Eq30.m1FinalPrivateSelectedReadout data V hnormal
      (x, 0) (Sum.inr q))
    (MainTheorem.Eq30.gateOneGammaBarEquiv data V)
    (MainTheorem.Eq30.gateOneSelectedAssignmentEquiv data V).bijective
    (MainTheorem.Eq30.gateOneGammaBarEquiv data V).bijective ?_ ?_
  · intro p q
    rw [MainTheorem.Eq30.m1FinalPrivateSelectedReadoutLinear_apply]
    conv_lhs => rw [hsplit p]
    rw [MainTheorem.Eq30.m1FinalPrivateSelectedReadout_add, ← hzero,
      MainTheorem.Eq30.m1FinalPrivateSelectedReadout_gammaBar_nonGamma
        data hnormal,
      add_zero,
      MainTheorem.Eq30.m1FinalPrivateSelectedReadout_nonGamma_gateOne
        data hnormal hb]
  · intro p q
    rw [MainTheorem.Eq30.m1FinalPrivateSelectedReadoutLinear_apply]
    conv_lhs => rw [hsplit p]
    rw [MainTheorem.Eq30.m1FinalPrivateSelectedReadout_add, ← hzero,
      MainTheorem.Eq30.m1FinalPrivateSelectedReadout_gammaBar_diagonal
        data hnormal hb,
      MainTheorem.Eq30.gateOneGammaBarEquiv_apply]

/-- Under `hb`, the selected readout as a linear equivalence from the private batch to the
assignments on the selected `Qt` roles, built by `LinearEquiv.ofBijective` from
`m1FinalPrivateSelectedReadoutLinear_bijective`. Mathematically, since block `A` is invertible,
the inverse is `(y, h) ↦ (A⁻¹ y, h + C (A⁻¹ y))` in characteristic two. -/
noncomputable def MainTheorem.Eq30.m1FinalPrivateReadoutEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis) :
    MainTheorem.Eq30.FinalM1PrivateBatch data V ≃ₗ[F2]
      (FirstInputQtIndex data.HN.carriers.n2 data.HN.carriers.deltaTail
        data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.v
        data.HN.carriers.gammaBar → V) :=
  LinearEquiv.ofBijective
    (MainTheorem.Eq30.m1FinalPrivateSelectedReadoutLinear data V hnormal)
    (MainTheorem.Eq30.m1FinalPrivateSelectedReadoutLinear_bijective
      data hnormal hb)

/-- The readout equivalence is the selected readout. -/
theorem MainTheorem.Eq30.m1FinalPrivateReadoutEquiv_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (values : MainTheorem.Eq30.FinalM1PrivateBatch data V)
    (q : FirstInputQtIndex data.HN.carriers.n2 data.HN.carriers.deltaTail
      data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.v
      data.HN.carriers.gammaBar) :
    MainTheorem.Eq30.m1FinalPrivateReadoutEquiv data hnormal hb values q =
      MainTheorem.Eq30.m1FinalPrivateSelectedReadout data V hnormal values q := by
  rw [MainTheorem.Eq30.m1FinalPrivateReadoutEquiv,
    LinearEquiv.ofBijective_apply,
    MainTheorem.Eq30.m1FinalPrivateSelectedReadoutLinear_apply]

/-- A frequency pairing that is supported on an injectively selected family of
coordinates may be read on that family alone. -/
theorem frequencyCombination_comp_of_support
    {κ ι : Type*} {V : Type v} [Fintype κ] [Fintype ι] [DecidableEq κ]
    [AddCommGroup V] [Module F2 V]
    (e : ι → κ) (he : Function.Injective e) (y : κ → V) (T : κ → F2)
    (hy : ∀ k, k ∉ Set.range e → y k = 0) :
    frequencyCombination y T =
      frequencyCombination (fun i => y (e i)) (fun i => T (e i)) := by
  classical
  unfold frequencyCombination
  rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply]
  have hsum :
      (∑ i : ι, T (e i) • y (e i)) =
        ∑ k ∈ Finset.image e (Finset.univ : Finset ι), T k • y k :=
    (Finset.sum_image (f := fun k => T k • y k) (g := e)
      (fun a _ b _ hab => he hab)).symm
  rw [hsum]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro k _ hk
  have hkrange : k ∉ Set.range e := by
    intro hmem
    obtain ⟨i, rfl⟩ := hmem
    exact hk (Finset.mem_image_of_mem e (Finset.mem_univ i))
  rw [hy k hkrange, smul_zero]

/-- The basis-(26) static coefficients of one source row, in the shape used by the
final-GammaBar pairing lemma. -/
theorem MainTheorem.Eq30.paperStaticMap_single_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (i : Fin idx.1) :
    (data.paperStaticMap (data.paperRows hnormal 0)) (Pi.single i 1) =
      fun static =>
        (data.basis26Basis hnormal).repr
          (data.HN.coeffMap 0 (Pi.single i 1)) (Sum.inl static) := by
  funext static
  unfold Basis26.NormalForm.paperStaticMap Basis26.NormalForm.paperRows
    Basis26.NormalForm.paperRow
  simp only [LinearMap.comp_apply, LinearMap.funLeft_apply,
    FullRowRankMap.coe_codomainLinEquivAction]
  exact data.paperCoordinateEquiv_apply_split hnormal
    (data.HN.coeffMap 0 (Pi.single i 1)) (Sum.inl static)

/-- A static assignment carrying only the final GammaBar batch has zero readout on every source
row of the first paper row outside the selected `Qt` rows. The pairing factors through the final
pure-left readout, which the construction identifies with the selected GammaBar source row. -/
theorem MainTheorem.Eq30.gammaBarSourceReadout_support
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (i : Fin idx.1)
    (hi : i ∉ Set.range data.m1FirstRowPhysicalQtSourceRow) :
    tupleLinearMapAction (data.paperStaticMap (data.paperRows hnormal 0))
        (MainTheorem.Eq30.semanticStaticOfFinalBatches data V 0
          gammaBar 0 0 0) i = 0 := by
  classical
  have hgammaBarReadout : ∀ g' : Fin data.HN.carriers.gammaBar,
      Basis26.physicalPureLeftReadout
          (NormalForm.step1PAmbientBasis A data.hnormal data.hUsup
            data.source.finePartition)
          data.source.finePartition
          (data.HN.coeffMap 0 (Pi.single i 1))
          (Sum.inr (Fin.cast data.countsMatch.gammaBar_eq g')) = 0 := by
    intro g'
    have hne : data.m1FirstRowPhysicalQtSourceRow (Sum.inr g') ≠ i := by
      intro hrow
      exact hi ⟨Sum.inr g', hrow⟩
    have hread :
        data.m1PhysicalQtSourceMap (Pi.single i 1) (Sum.inr g') = 0 := by
      rw [data.m1PhysicalQtSourceMap_eq_funLeft, LinearMap.funLeft_apply]
      simp [ hne]
    simpa only [Basis26.NormalForm.m1PhysicalQtSourceMap, LinearMap.pi_apply,
      LinearMap.comp_apply, LinearMap.proj_apply] using hread
  unfold tupleLinearMapAction
  rw [MainTheorem.Eq30.paperStaticMap_single_apply data hnormal i,
    finalGammaBarStaticPairing_eq_pureLeftReadout data hnormal gammaBar
      (data.HN.coeffMap 0 (Pi.single i 1))]
  unfold frequencyCombination
  rw [Fintype.linearCombination_apply]
  apply Finset.sum_eq_zero
  intro finalIndex _
  rcases finalIndex with gamma | g
  · simp
  · have hread := hgammaBarReadout (Fin.cast data.countsMatch.gammaBar_eq.symm g)
    have hcoefficient :
        Basis26.finalPureLeftAmbientReadout A hnormal data.hUsup
            data.source.finePartition
            (data.HN.coeffMap 0 (Pi.single i 1)) (Sum.inr g) = 0 := by
      simpa [Basis26.finalPureLeftAmbientReadout] using hread
    rw [hcoefficient, zero_smul]

section PrivateStaticSupport

/-- Assembling the final batches is assembling the semantic batches at the pair
transported back by `semanticOuterGammaBarEquivFinal`. -/
theorem MainTheorem.Eq30.semanticStaticOfFinalBatches_eq_staticBatches
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psi : MainTheorem.Eq30.FinalStaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V) :
    MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer gammaBar psi
        deltaP deltaQ =
      MainTheorem.Eq30.staticAssignmentOfBatches data V
        ((data.semanticOuterGammaBarEquivFinal V).symm (outer, gammaBar)).1
        ((data.semanticOuterGammaBarEquivFinal V).symm (outer, gammaBar)).2
        psi deltaP deltaQ := by
  simp [MainTheorem.Eq30.semanticStaticOfFinalBatches,
    MainTheorem.Eq30.staticAssignmentOfBatches,
    MainTheorem.Eq30.finalStaticAssignmentOfBatches,
    Basis26.NormalForm.semanticStaticAssignmentEquivFinal,
    Basis26.NormalForm.semanticStaticBatchEquivFinal]

/-- The primal tuple-coordinate action sends `0` to `0`. -/
theorem tupleLinearMapAction_zero {κ : Type w} {ι : Type u} {V : Type v}
    [DecidableEq κ] [Fintype ι] [AddCommMonoid V] [Module F2 V]
    (L : (κ → F2) →ₗ[F2] (ι → F2)) :
    tupleLinearMapAction L (0 : HVertex ι V) = 0 := by
  funext k
  simp [tupleLinearMapAction, frequencyCombination,
    Fintype.linearCombination_apply]

/-- The inverse final pure-left pair equivalence sends `(0, 0)` to `(0, 0)`. -/
theorem Basis26.NormalForm.semanticPureLeftPairEquivFinal_symm_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommMonoid V] [Module F2 V] :
    (data.semanticPureLeftPairEquivFinal V).symm (0, 0) = (0, 0) := by
  have h0 : (Equiv.sumArrowEquivProdArrow
      (Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
        A data.source.finePartition))
      (Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount
        A data.source.finePartition)) V).symm (0, 0) = 0 := by
    funext s
    rcases s with s | s <;> rfl
  have h1 : (Equiv.sumArrowEquivProdArrow
      (Fin (FinePartition.FourthRowRank.fourthGamma A data.hPairDis))
      (Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)) V)
      0 = (0, 0) := rfl
  rw [Basis26.NormalForm.semanticPureLeftPairEquivFinal]
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, h0,
    Basis26.NormalForm.semanticPureLeftAssignmentEquivFinal,
    tupleLinEquivActionEquiv, Equiv.coe_fn_symm_mk,
    tupleLinearMapAction_zero, h1]

/-- After separating off the pure-left pair, the inverse final `(outer, GammaBar)` pair
equivalence leaves the remaining outer coordinates unchanged and acts on the pure-left pair by
the inverse final pure-left pair equivalence `semanticPureLeftPairEquivFinal`. -/
theorem Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_separate
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommMonoid V] [Module F2 V]
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V) :
    cleanKStaticOuterGammaBarSeparateEquiv
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
        (NormalForm.BlockCounts.coreIntersectionCount A)
        data.source.omega1Count data.source.omega2Count
        (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
        (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
        (NormalForm.BlockCounts.pureRightCount A) V
        ((data.semanticOuterGammaBarEquivFinal V).symm (outer, gammaBar)) =
      (((cleanKStaticOuterGammaBarSeparateEquiv
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
          (NormalForm.BlockCounts.coreIntersectionCount A)
          data.source.omega1Count data.source.omega2Count
          (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
            A data.source.finePartition)
          (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount
            A data.source.finePartition)
          (NormalForm.BlockCounts.pureRightCount A) V) (outer, gammaBar)).1,
        (data.semanticPureLeftPairEquivFinal V).symm
          ((cleanKStaticOuterGammaBarSeparateEquiv
            (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
            (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
            (NormalForm.BlockCounts.coreIntersectionCount A)
            data.source.omega1Count data.source.omega2Count
            (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
              A data.source.finePartition)
            (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount
              A data.source.finePartition)
            (NormalForm.BlockCounts.pureRightCount A) V)
            (outer, gammaBar)).2) := by
  rw [Basis26.NormalForm.semanticOuterGammaBarEquivFinal]
  simp [Prod.map]

variable {l : ℕ} {idx : Fin (l + 1)}
  {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- A purely M1-private outer assignment has zero M3-private (`Ω_Q`) part. -/
theorem MainTheorem.Eq30.privateOuter_omegaQ
    (data : Basis26.NormalForm A) (V : Type v) [AddCommMonoid V] [Module F2 V]
    (x1 : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V) :
    ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
      ((0, x1), 0)).2 = 0 := by
  funext o
  rcases o with o | o <;> rfl

/-- A purely M1-private outer assignment has zero `g` coordinates. -/
theorem MainTheorem.Eq30.privateOuter_g
    (data : Basis26.NormalForm A) (V : Type v) [AddCommMonoid V] [Module F2 V]
    (x1 : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)
    (gIdx : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) :
    ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
      ((0, x1), 0)).1.1 (Sum.inl (Sum.inl (Sum.inl (Sum.inl gIdx)))) = 0 :=
  rfl

/-- A purely M1-private outer assignment has zero final `Gamma` coordinates. -/
theorem MainTheorem.Eq30.privateOuter_gamma
    (data : Basis26.NormalForm A) (V : Type v) [AddCommMonoid V] [Module F2 V]
    (x1 : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)
    (gammaIdx : Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
      A data.source.finePartition)) :
    ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
      ((0, x1), 0)).1.1 (Sum.inl (Sum.inr gammaIdx)) = 0 :=
  rfl

/-- A purely M1-private outer assignment has zero `w` coordinates. -/
theorem MainTheorem.Eq30.privateOuter_w
    (data : Basis26.NormalForm A) (V : Type v) [AddCommMonoid V] [Module F2 V]
    (x1 : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)
    (wIdx : Fin (NormalForm.BlockCounts.pureRightCount A)) :
    ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
      ((0, x1), 0)).1.1 (Sum.inr wIdx) = 0 :=
  rfl

/-- A purely M1-private outer assignment has zero common `rRows` coordinates. -/
theorem MainTheorem.Eq30.privateOuter_rRows_common
    (data : Basis26.NormalForm A) (V : Type v) [AddCommMonoid V] [Module F2 V]
    (x1 : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)
    (row : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)))
    (c : Fin (data.HN.carriers.rRows - data.HN.carriers.r13))
    (hrow : MainTheorem.Eq30.termOneRemovedRowEquiv data
      (Fin.cast data.countsMatch.rRows_eq.symm row) = Sum.inl c) :
    ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
        ((0, x1), 0)).1.1 (Sum.inl (Sum.inl (Sum.inl (Sum.inr row)))) = 0 := by
  conv_lhs =>
    whnf
    arg 3
    whnf
  simp only [finCongr_apply]
  rw [hrow]
  rfl

section Coordinates

variable (data : Basis26.NormalForm A) (V : Type v)
  [AddCommMonoid V] [Module F2 V]
  (outer : MainTheorem.Eq30.FinalStaticOuter data V)
  (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V)
  (psi : MainTheorem.Eq30.FinalStaticPsi data V)
  (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)

theorem MainTheorem.Eq30.semanticStaticOfFinalBatches_gIndex
    (gIdx : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) :
    MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer gammaBar psi
        deltaP deltaQ
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inl (Sum.inl gIdx))))))))) =
      outer.1.1 (Sum.inl (Sum.inl (Sum.inl (Sum.inl gIdx)))) := rfl

theorem MainTheorem.Eq30.semanticStaticOfFinalBatches_rRowsIndex
    (row : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) :
    MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer gammaBar psi
        deltaP deltaQ
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inl (Sum.inr row))))))))) =
      outer.1.1 (Sum.inl (Sum.inl (Sum.inl (Sum.inr row)))) := rfl

theorem MainTheorem.Eq30.semanticStaticOfFinalBatches_vIndex
    (vIdx : Fin (NormalForm.BlockCounts.coreIntersectionCount A)) :
    MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer gammaBar psi
        deltaP deltaQ
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inr vIdx)))))))) =
      outer.1.1 (Sum.inl (Sum.inl (Sum.inr vIdx))) := rfl

theorem MainTheorem.Eq30.semanticStaticOfFinalBatches_deltaPIndex
    (dIdx : Fin data.source.deltaTailCount) :
    MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer gammaBar psi
        deltaP deltaQ
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inr (Sum.inl dIdx)))))))) = deltaP dIdx := rfl

theorem MainTheorem.Eq30.semanticStaticOfFinalBatches_deltaQIndex
    (dIdx : Fin data.source.deltaTailCount) :
    MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer gammaBar psi
        deltaP deltaQ
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inr (Sum.inr dIdx)))))))) = deltaQ dIdx := rfl

theorem MainTheorem.Eq30.semanticStaticOfFinalBatches_omega1PIndex
    (o : Fin data.source.omega1Count) :
    MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer gammaBar psi
        deltaP deltaQ
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inr (Sum.inl o))))))) = outer.1.2 (Sum.inl o) := rfl

theorem MainTheorem.Eq30.semanticStaticOfFinalBatches_omega1QIndex
    (o : Fin data.source.omega1Count) :
    MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer gammaBar psi
        deltaP deltaQ
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inr (Sum.inr o))))))) = outer.2 (Sum.inl o) := rfl

theorem MainTheorem.Eq30.semanticStaticOfFinalBatches_omega2PIndex
    (o : Fin data.source.omega2Count) :
    MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer gammaBar psi
        deltaP deltaQ
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inr (Sum.inl o)))))) = outer.1.2 (Sum.inr o) := rfl

theorem MainTheorem.Eq30.semanticStaticOfFinalBatches_omega2QIndex
    (o : Fin data.source.omega2Count) :
    MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer gammaBar psi
        deltaP deltaQ
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inr (Sum.inr o)))))) = outer.2 (Sum.inr o) := rfl

theorem MainTheorem.Eq30.semanticStaticOfFinalBatches_wIndex
    (wIdx : Fin (NormalForm.BlockCounts.pureRightCount A)) :
    MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer gammaBar psi
        deltaP deltaQ (Sum.inl (Sum.inr wIdx)) =
      outer.1.1 (Sum.inr wIdx) := rfl

theorem MainTheorem.Eq30.semanticStaticOfFinalBatches_psiIndex
    (pIdx : Fin data.source.a7KernelCount) :
    MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer gammaBar psi
        deltaP deltaQ (Sum.inr pIdx) = psi pIdx := rfl

theorem MainTheorem.Eq30.semanticStaticOfFinalBatches_gammaIndex
    (γ : Fin (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)) :
    MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer gammaBar psi
        deltaP deltaQ (Sum.inl (Sum.inl (Sum.inl (Sum.inr γ)))) =
      (data.semanticPureLeftAssignmentEquivFinal V).symm
        (Sum.elim (fun j => outer.1.1 (Sum.inl (Sum.inr j))) gammaBar)
        (Sum.inl γ) := rfl

theorem MainTheorem.Eq30.semanticStaticOfFinalBatches_gammaBarIndex
    (γ : Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)) :
    MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer gammaBar psi
        deltaP deltaQ (Sum.inl (Sum.inl (Sum.inr γ))) =
      (data.semanticPureLeftAssignmentEquivFinal V).symm
        (Sum.elim (fun j => outer.1.1 (Sum.inl (Sum.inr j))) gammaBar)
        (Sum.inr γ) := rfl

/-- The private-only static assignment with zero GammaBar batch vanishes outside the five selected
basis-(26) private static coordinates (the range of `firstSelectedPrivateStaticIndex`). -/
theorem MainTheorem.Eq30.m1FinalPrivateSemanticStatic_support
    (data : Basis26.NormalForm A) (V : Type v) [AddCommGroup V] [Module F2 V]
    (x1 : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)
    (x2 : MainTheorem.Eq30.FinalStaticDelta data V)
    (static : data.source.simultaneousStaticIndex A)
    (hstatic : static ∉ Set.range
      (Basis26.firstSelectedPrivateStaticIndex data.countsMatch.rRows_eq
        data.countsMatch.v_eq data.countsMatch.deltaTail_eq
        data.countsMatch.omega1_eq data.countsMatch.omega2_eq)) :
    MainTheorem.Eq30.m1FinalPrivateSemanticStatic data V ((x1, x2), 0) static =
      0 := by
  have hval :
      MainTheorem.Eq30.m1FinalPrivateSemanticStatic data V ((x1, x2), 0) =
        MainTheorem.Eq30.semanticStaticOfFinalBatches data V
          ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm ((0, x1), 0))
          0 0 x2 0 := rfl
  have homegaQ :
      ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm ((0, x1), 0)).2 =
        0 := MainTheorem.Eq30.privateOuter_omegaQ data V x1
  have hpure :
      (data.semanticPureLeftAssignmentEquivFinal V).symm
        (Sum.elim
          (fun j => ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
            ((0, x1), 0)).1.1 (Sum.inl (Sum.inr j)))
          (0 : MainTheorem.Eq30.FinalStaticGammaBar data V)) = 0 := by
    have h1 :
        (fun j => ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
            ((0, x1), 0)).1.1 (Sum.inl (Sum.inr j))) =
          (0 : Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
            A data.source.finePartition) → V) :=
      funext fun j => MainTheorem.Eq30.privateOuter_gamma data V x1 j
    have h2 :
        Sum.elim
            (0 : Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
              A data.source.finePartition) → V)
            (0 : MainTheorem.Eq30.FinalStaticGammaBar data V) = 0 := by
      funext s
      rcases s with s | s <;> rfl
    rw [h1, h2]
    exact tupleLinearMapAction_zero
      data.finalToSemanticPureLeftCoordinateEquiv.symm.toLinearMap
  rw [hval]
  rcases static with ((((((((gIdx | row) | vIdx) | (dP | dQ)) | (o1P | o1Q)) |
    (o2P | o2Q)) | gammaIdx) | gammaBarIdx) | wIdx) | psiIdx
  · rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_gIndex]
    exact MainTheorem.Eq30.privateOuter_g data V x1 gIdx
  · rcases hsplit : MainTheorem.Eq30.termOneRemovedRowEquiv data
        (Fin.cast data.countsMatch.rRows_eq.symm row) with c | j
    · rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_rRowsIndex]
      exact MainTheorem.Eq30.privateOuter_rRows_common data V x1 row c hsplit
    · exfalso
      apply hstatic
      have hr :
          Fin.cast data.countsMatch.rRows_eq.symm row =
            (MainTheorem.Eq30.termOneRemovedRowEquiv data).symm (Sum.inr j) := by
        rw [← hsplit, Equiv.symm_apply_apply]
      rw [MainTheorem.Eq30.termOneRemovedRowEquiv_symm_private] at hr
      have hrv : (row : ℕ) = data.HN.carriers.n0 + data.HN.carriers.n1 +
          (Fin.cast data.HN.carriers.r13_eq_n2 j : ℕ) := by
        have hcongr := congrArg Fin.val hr
        simpa using hcongr
      refine ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Fin.cast data.HN.carriers.r13_eq_n2 j)))), ?_⟩
      simp only [Basis26.firstSelectedPrivateStaticIndex,
        cleanKStaticRRowsIndex, Sum.inl.injEq, Sum.inr.injEq]
      apply Fin.ext
      simpa using hrv.symm
  · exfalso
    apply hstatic
    refine ⟨Sum.inr (Fin.cast data.countsMatch.v_eq.symm vIdx), ?_⟩
    simp [Basis26.firstSelectedPrivateStaticIndex, cleanKStaticVIndex]
  · exfalso
    apply hstatic
    refine ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr
      (Fin.cast data.countsMatch.deltaTail_eq.symm dP)))), ?_⟩
    simp [Basis26.firstSelectedPrivateStaticIndex, cleanKStaticDeltaTailPIndex]
  · rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_deltaQIndex]
    rfl
  · exfalso
    apply hstatic
    refine ⟨Sum.inl (Sum.inl (Sum.inr
      (Fin.cast data.countsMatch.omega1_eq.symm o1P))), ?_⟩
    simp [Basis26.firstSelectedPrivateStaticIndex, cleanKStaticOmega1PIndex]
  · rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_omega1QIndex, homegaQ]
    rfl
  · exfalso
    apply hstatic
    refine ⟨Sum.inl (Sum.inr
      (Fin.cast data.countsMatch.omega2_eq.symm o2P)), ?_⟩
    simp [Basis26.firstSelectedPrivateStaticIndex, cleanKStaticOmega2PIndex]
  · rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_omega2QIndex, homegaQ]
    rfl
  · rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_gammaIndex, hpure]
    rfl
  · rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_gammaBarIndex, hpure]
    rfl
  · rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_wIndex]
    exact MainTheorem.Eq30.privateOuter_w data V x1 wIdx
  · rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_psiIndex]
    rfl

/-- The basis-(26) static coefficient at a selected private role is the corresponding selected
`Qt` source coordinate. -/
theorem MainTheorem.Eq30.basis26Repr_firstSelectedPrivateStaticIndex
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (z : Fin idx.1 → F2)
    (q : ((((Fin data.HN.carriers.n2 ⊕ Fin data.HN.carriers.deltaTail) ⊕
        Fin data.HN.carriers.omega1) ⊕ Fin data.HN.carriers.omega2) ⊕
      Fin data.HN.carriers.v)) :
    (data.basis26Basis hnormal).repr (data.HN.coeffMap 0 z)
        (Sum.inl (Basis26.firstSelectedPrivateStaticIndex
          data.countsMatch.rRows_eq data.countsMatch.v_eq
          data.countsMatch.deltaTail_eq data.countsMatch.omega1_eq
          data.countsMatch.omega2_eq q)) =
      data.m1PhysicalQtSourceMap z (Sum.inl q) := by
  have hbasis : data.basis26 = data.basis26Basis hnormal := rfl
  rw [← hbasis, ← data.form18ToBasis26Index_m1QtSourceCoord q,
    ← data.migratedForm18Basis_repr_apply, ← hb]
  rfl

/-- Under `hb`, the private-only static assignment with zero GammaBar batch has zero readout on
every source row outside the selected `Qt` rows. -/
theorem MainTheorem.Eq30.m1PrivateSourceReadout_support
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (x1 : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)
    (x2 : MainTheorem.Eq30.FinalStaticDelta data V)
    (i : Fin idx.1)
    (hi : i ∉ Set.range data.m1FirstRowPhysicalQtSourceRow) :
    tupleLinearMapAction (data.paperStaticMap (data.paperRows hnormal 0))
        (MainTheorem.Eq30.m1FinalPrivateSemanticStatic data V ((x1, x2), 0))
        i = 0 := by
  classical
  unfold tupleLinearMapAction
  rw [MainTheorem.Eq30.paperStaticMap_single_apply data hnormal i,
    frequencyCombination_comp_of_support
      (Basis26.firstSelectedPrivateStaticIndex data.countsMatch.rRows_eq
        data.countsMatch.v_eq data.countsMatch.deltaTail_eq
        data.countsMatch.omega1_eq data.countsMatch.omega2_eq)
      (Basis26.firstSelectedPrivateStaticIndex_injective
        data.countsMatch.rRows_eq data.countsMatch.v_eq
        data.countsMatch.deltaTail_eq data.countsMatch.omega1_eq
        data.countsMatch.omega2_eq) _ _
      (fun st hst => MainTheorem.Eq30.m1FinalPrivateSemanticStatic_support
        data V x1 x2 st hst)]
  unfold frequencyCombination
  rw [Fintype.linearCombination_apply]
  apply Finset.sum_eq_zero
  intro q _
  have hne : data.m1FirstRowPhysicalQtSourceRow (Sum.inl q) ≠ i := by
    intro hrow
    exact hi ⟨Sum.inl q, hrow⟩
  have hcoeff :
      (data.basis26Basis hnormal).repr
          (data.HN.coeffMap 0 (Pi.single i 1))
          (Sum.inl (Basis26.firstSelectedPrivateStaticIndex
            data.countsMatch.rRows_eq data.countsMatch.v_eq
            data.countsMatch.deltaTail_eq data.countsMatch.omega1_eq
            data.countsMatch.omega2_eq q)) = 0 := by
    rw [MainTheorem.Eq30.basis26Repr_firstSelectedPrivateStaticIndex
        data hnormal hb (Pi.single i 1) q,
      data.m1PhysicalQtSourceMap_eq_funLeft, LinearMap.funLeft_apply]
    simp [ hne]
  rw [hcoeff, zero_smul]

end Coordinates

end PrivateStaticSupport

/-- The tuple-coordinate action preserves addition of assignments. This is the statement of
`tupleLinearMapAction_add`, which is not imported here. -/
theorem tupleLinearMapAction_add'
    {κ ι : Type*} {V : Type v} [DecidableEq κ] [Fintype ι]
    [AddCommGroup V] [Module F2 V]
    (P : (κ → F2) →ₗ[F2] (ι → F2)) (a b : ι → V) :
    tupleLinearMapAction P (a + b) =
      tupleLinearMapAction P a + tupleLinearMapAction P b := by
  ext coordinate
  simp [tupleLinearMapAction, frequencyCombination,
    Fintype.linearCombination_apply, Finset.sum_add_distrib, smul_add]

/-- Under `hb`, the readout of the private-only static assignment vanishes on every source row of
the first paper row outside the selected `Qt` rows. -/
theorem MainTheorem.Eq30.m1FinalPrivateSelectedReadout_support
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (values : MainTheorem.Eq30.FinalM1PrivateBatch data V)
    (i : Fin idx.1)
    (hi : i ∉ Set.range data.m1FirstRowPhysicalQtSourceRow) :
    tupleLinearMapAction (data.paperStaticMap (data.paperRows hnormal 0))
        (MainTheorem.Eq30.m1FinalPrivateSemanticStatic data V values) i = 0 := by
  -- Split off the GammaBar batch. The GammaBar part is
  -- `gammaBarSourceReadout_support`, which rests on
  -- `finalGammaBarStaticPairing_eq_pureLeftReadout` composed with the
  -- readout of the GammaBar source row; the private part is
  -- `m1PrivateSourceReadout_support`, which runs on the static-support lemma
  -- `m1FinalPrivateSemanticStatic_support`.
  obtain ⟨⟨x1, x2⟩, gammaBar⟩ := values
  have hsplit :
      (((x1, x2), gammaBar) : MainTheorem.Eq30.FinalM1PrivateBatch data V) =
        ((x1, x2), (0 : MainTheorem.Eq30.FinalStaticGammaBar data V)) +
          (((0 : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V),
            (0 : MainTheorem.Eq30.FinalStaticDelta data V)), gammaBar) := by
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  rw [hsplit, MainTheorem.Eq30.m1FinalPrivateSemanticStatic_add,
    tupleLinearMapAction_add', Pi.add_apply,
    MainTheorem.Eq30.m1FinalPrivateSemanticStatic_gammaBarOnly,
    MainTheorem.Eq30.gammaBarSourceReadout_support data hnormal gammaBar i hi,
    MainTheorem.Eq30.m1PrivateSourceReadout_support data hnormal hb x1 x2 i hi,
    add_zero]

/-- The final M1-private presentation. Under `hb` there is a linear equivalence `D` from the
M1-private batch to the assignments on the selected `Qt` roles such that, for every batch `values`
and every source frequency `T`, the pairing of the private-only static assignment with the static
part of `T` under the first paper row equals the pairing of `D values` with the selected `Qt` part
`m1PhysicalQtSourceMap T`. So the private assignment is seen only through the selected `Qt`
source coordinates, and since `D` is an equivalence, a uniform private batch gives a uniform
selected `Qt` assignment. The proof takes for `D` the readout `m1FinalPrivateReadoutEquiv`,
which includes the correction `C` and need not be the identity. -/
theorem MainTheorem.Eq30.m1FinalPrivatePresentation
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis) :
    ∃ D : MainTheorem.Eq30.FinalM1PrivateBatch data V ≃ₗ[F2]
        (FirstInputQtIndex data.HN.carriers.n2 data.HN.carriers.deltaTail
          data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.v
          data.HN.carriers.gammaBar → V),
      ∀ (values : MainTheorem.Eq30.FinalM1PrivateBatch data V)
        (T : Fin idx.1 → F2),
        frequencyCombination
            (MainTheorem.Eq30.m1FinalPrivateSemanticStatic data V values)
            ((data.paperStaticMap (data.paperRows hnormal 0)) T) =
          frequencyCombination (D values) (data.m1PhysicalQtSourceMap T) := by
  classical
  refine ⟨MainTheorem.Eq30.m1FinalPrivateReadoutEquiv data hnormal hb, ?_⟩
  intro values T
  rw [← frequencyCombination_tupleLinearMapAction
    (data.paperStaticMap (data.paperRows hnormal 0))
    (MainTheorem.Eq30.m1FinalPrivateSemanticStatic data V values) T]
  rw [frequencyCombination_comp_of_support
    data.m1FirstRowPhysicalQtSourceRow
    (m1FirstRowPhysicalQtSourceRow_injective data) _ T
    (fun i hi => MainTheorem.Eq30.m1FinalPrivateSelectedReadout_support
      data hnormal hb values i hi)]
  have hD :
      (fun q => tupleLinearMapAction
          (data.paperStaticMap (data.paperRows hnormal 0))
          (MainTheorem.Eq30.m1FinalPrivateSemanticStatic data V values)
          (data.m1FirstRowPhysicalQtSourceRow q)) =
        fun q =>
          MainTheorem.Eq30.m1FinalPrivateReadoutEquiv data hnormal hb values q := by
    funext q
    rw [MainTheorem.Eq30.m1FinalPrivateReadoutEquiv_apply]
    rfl
  have hT :
      (fun q => T (data.m1FirstRowPhysicalQtSourceRow q)) =
        data.m1PhysicalQtSourceMap T := by
    rw [data.m1PhysicalQtSourceMap_eq_funLeft]
    rfl
  rw [hD, hT]


/-- Splitting off the common key. The static assignment of the full outer batch
`(common, firstPrivate, 0)` with private `Delta_P` and final `GammaBar` is the sum of the
assignment carrying only `common` and the private-only assignment
`m1FinalPrivateSemanticStatic data V ((firstPrivate, deltaP), gammaBar)`. The M1 conditional
square is taken at the full assignment, while `m1FinalPrivatePresentation` covers only the
private part; since the static assignment enters the coefficient only through a character, this
split lets the presentation be applied at a fixed common key. -/
theorem MainTheorem.Eq30.semanticStaticOfFinalBatches_common_add_m1Private
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommGroup V] [Module F2 V]
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (firstPrivate : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)
    (deltaP : MainTheorem.Eq30.FinalStaticDelta data V)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V) :
    MainTheorem.Eq30.semanticStaticOfFinalBatches data V
        ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
          ((common, firstPrivate), 0))
        gammaBar 0 deltaP 0 =
      MainTheorem.Eq30.semanticStaticOfFinalBatches data V
          ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
            ((common, 0), 0)) 0 0 0 0 +
        MainTheorem.Eq30.m1FinalPrivateSemanticStatic data V
          ((firstPrivate, deltaP), gammaBar) := by
  unfold MainTheorem.Eq30.m1FinalPrivateSemanticStatic
  have houter :
      (MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
          ((common, firstPrivate), 0) =
        (MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
            ((common, 0), 0) +
          (MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
            ((0, firstPrivate), 0) := by
    rw [← MainTheorem.Eq30.termOneStaticOuterEquiv_symm_add' data V]
    congr 1
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp
  rw [houter]
  simpa using
    MainTheorem.Eq30.semanticStaticOfFinalBatches_add data V
      ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm ((common, 0), 0))
      ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
        ((0, firstPrivate), 0))
      0 gammaBar 0 0 0 deltaP 0 0

/-- The final M1-private presentation in shift form. Under `hb` there is a linear equivalence `D`
such that the shift that the private-only static assignment induces on the first-row source
coordinates equals the `Qt`-source shift `tupleLinearMapAction m1PhysicalQtSourceMap (D values)`.
It is `m1FinalPrivatePresentation` evaluated at the coordinate frequencies `Pi.single k 1`. In
this form it is used in `restrictedPaperRowFactor`, whose value is `theorem213ZoomLevelTable`
evaluated at `staticShift + sourceAction`. -/
theorem MainTheorem.Eq30.m1FinalPrivateStaticShift
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis) :
    ∃ D : MainTheorem.Eq30.FinalM1PrivateBatch data V ≃ₗ[F2]
        (FirstInputQtIndex data.HN.carriers.n2 data.HN.carriers.deltaTail
          data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.v
          data.HN.carriers.gammaBar → V),
      ∀ values : MainTheorem.Eq30.FinalM1PrivateBatch data V,
        tupleLinearMapAction (data.paperStaticMap (data.paperRows hnormal 0))
            (MainTheorem.Eq30.m1FinalPrivateSemanticStatic data V values) =
          tupleLinearMapAction data.m1PhysicalQtSourceMap (D values) := by
  classical
  obtain ⟨D, hD⟩ :=
    MainTheorem.Eq30.m1FinalPrivatePresentation data hnormal hb (V := V)
  refine ⟨D, fun values => ?_⟩
  funext k
  exact hD values (Pi.single k 1)


end Grassmann.Pseudorandom
