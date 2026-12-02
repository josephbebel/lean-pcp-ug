import PCP.MRLowDegree.Section8.Lemma81Fibration
import PCP.MRLowDegree.Section8.FiniteGeometrySteps
import PCP.MRLowDegree.Section4.Uniformity
import PCP.MRLowDegree.Section4.SuperFlatCount

/-!
# Single-incidence flag transpose (Moshkovitz–Raz, Section 4)

This file proves two measure-preserving marginalizations ("counting in several manners",
Propositions 4.1–4.3 of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear
size*) behind the transpose of Lemma 8.1 used in the second-moment recount of equation (5) in
the going-up step. Both are stated for an arbitrary real function
`g : CVIncidence K F k → ℝ` on the carrier-vertex incidence type

  `CVIncidence K F k := Σ V : PlowDimFixedCoreSection8CarrierVertex K F k,
                          {p : Fin (k+1) → F // p ∈ V.1}`

(a hyperplane carrier together with a point on it), so the file does not depend on the
going-up oracle; `PCP.MRLowDegree.Section9.Lemma91Boundaries` instantiates `g` with the
agreement indicator.

* `cvIncidence_hyperplaneChart_marginalizes` (hyperplane-chart presentation): sampling a
  represented hyperplane index `i` and a chart point `x : Fin k → F` and reading
  `g ⟨ofIndex i, hyp_i.point x⟩` gives the uniform average over `CVIncidence`. The fiber over
  `(V, p)` is the set of represented frames with carrier `V.1`, of constant size by the frame
  multiplicity count (Proposition 4.1, `exists_frameMultiplicity_const`); the chart point is
  then unique.

* `cvIncidence_codimTwoFlag_marginalizes` (codimension-2 flag presentation): sampling a
  codimension-2 carrier `a`, an internal point `x' : Fin (k-1) → F`, and a hyperplane `V ⊇ a`,
  and reading `g ⟨V.1, a.rep.point x'⟩` gives the same average. The fiber over `(V, p)` is the
  set of codimension-2 carriers inside `V` through `p`, of constant size by
  `exists_codimTwoSubFlagThroughPoint_card_const` (Propositions 4.2/4.3); the internal point is
  then unique.

Both follow from the constant-fiber Fubini identity `avg_preimage_eq_avg_of_fiber_card_const`.
-/

namespace PCP.MRLowDegree
section

open scoped BigOperators

noncomputable section

variable {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
  [DecidableEq F] [Algebra K F]

/-- The carrier-vertex incidence type: a carrier vertex together with an ambient
point on its carrier. It is the common marginal of the two presentations in this file. -/
abbrev CVIncidence (K F : Type*) [Field K] [Fintype K] [Field F] [Fintype F]
    [Algebra K F] (k : ℕ) : Type _ :=
  Σ V : PlowDimFixedCoreSection8CarrierVertex K F k,
    {p : Fin (k + 1) → F // p ∈ V.1}

instance instFintypeCVIncidenceFiber {k : ℕ}
    (V : PlowDimFixedCoreSection8CarrierVertex K F k) :
    Fintype {p : Fin (k + 1) → F // p ∈ V.1} := by
  classical
  exact Subtype.fintype _

instance instFintypeCVIncidence {k : ℕ} : Fintype (CVIncidence K F k) := by
  classical
  infer_instance

instance instDecidableEqCVIncidence {k : ℕ} : DecidableEq (CVIncidence K F k) := by
  classical
  infer_instance

/-! ## LHS: the hyperplane-chart presentation -/

/-- The hyperplane-chart sample map: a represented index `i` and a chart point
`x` map to the carrier-vertex incidence `(ofIndex i, hyp_i.point x)`. -/
def sampleHyperplaneChart {k : ℕ}
    (s : PlowDimRepresentedHyperplaneIndex K F k × (Fin k → F)) : CVIncidence K F k :=
  ⟨PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) s.1,
    ⟨(plowDimFixedCoreSection8Hyperplane (K := K) (F := F) s.1).point s.2,
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) s.1).point_mem_carrier s.2⟩⟩

omit [DecidableEq F] in
/-- `p ∈ hyp_i.carrier` when `ofIndex i = V` and `p ∈ V.1`. -/
theorem mem_hyperplane_carrier_of_ofIndex_eq {k : ℕ}
    {i : PlowDimRepresentedHyperplaneIndex K F k}
    {V : PlowDimFixedCoreSection8CarrierVertex K F k}
    (hi : PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i = V)
    {p : Fin (k + 1) → F} (hp : p ∈ V.1) :
    p ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier := by
  have hcarr : (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier = V.1 := by
    have := congrArg Subtype.val hi
    simpa [PlowDimFixedCoreSection8CarrierVertex.ofIndex] using this
  rw [hcarr]; exact hp

/-- The fiber of `sampleHyperplaneChart` over `⟨V, p⟩` is in bijection with the
represented indices whose carrier vertex is `V`.  For each such `i`, the chart
point realizing `p` is unique (`point_injective`); `p` lies on `hyp_i`'s carrier
because `p ∈ V.1 = (ofIndex i).1 = hyp_i.carrier`. -/
def sampleHyperplaneChartFiberEquiv {k : ℕ}
    (V : PlowDimFixedCoreSection8CarrierVertex K F k)
    (p : Fin (k + 1) → F) (hp : p ∈ V.1) :
    {s : PlowDimRepresentedHyperplaneIndex K F k × (Fin k → F) //
        sampleHyperplaneChart (K := K) (F := F) s = ⟨V, ⟨p, hp⟩⟩} ≃
      {i : PlowDimRepresentedHyperplaneIndex K F k //
        PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i = V} := by
  classical
  refine
    { toFun := fun s => ⟨s.1.1, ?_⟩
      invFun := fun i =>
        ⟨(i.1, (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i.1).coordinateEquivCarrier.symm
            ⟨p, mem_hyperplane_carrier_of_ofIndex_eq (K := K) (F := F) i.2 hp⟩), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h := s.2
    rw [sampleHyperplaneChart, Sigma.mk.injEq] at h
    exact h.1
  · -- the canonical chart point of `p` maps back to `p`.
    rcases i with ⟨i, hi⟩
    have hpt : (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).point
        ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).coordinateEquivCarrier.symm
          ⟨p, mem_hyperplane_carrier_of_ofIndex_eq (K := K) (F := F) hi hp⟩) = p := by
      have := (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).coordinateEquivCarrier.apply_symm_apply
        ⟨p, mem_hyperplane_carrier_of_ofIndex_eq (K := K) (F := F) hi hp⟩
      exact congrArg Subtype.val this
    rw [sampleHyperplaneChart, Sigma.mk.injEq]
    refine ⟨hi, ?_⟩
    rw [Subtype.heq_iff_coe_eq (fun q => by rw [show (PlowDimFixedCoreSection8CarrierVertex.ofIndex
      (K := K) (F := F) (k := k) i) = V from hi])]
    exact hpt
  · rintro ⟨⟨i, x⟩, hs⟩
    apply Subtype.ext
    -- the chart point of the sample is `x`; show the canonical recovery returns it.
    have hxp : (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).point x = p := by
      have h2 := congrArg (fun w : CVIncidence K F k => (w.2 : Fin (k + 1) → F)) hs
      simpa [sampleHyperplaneChart] using h2
    have hi : PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i = V := by
      have h1 := congrArg (fun w : CVIncidence K F k => w.1) hs
      simpa [sampleHyperplaneChart] using h1
    have hcoord : (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).coordinateEquivCarrier.symm
        ⟨p, mem_hyperplane_carrier_of_ofIndex_eq (K := K) (F := F) hi hp⟩ = x := by
      apply (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).point_injective
      have hps : ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).coordinateEquivCarrier
          ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).coordinateEquivCarrier.symm
            ⟨p, mem_hyperplane_carrier_of_ofIndex_eq (K := K) (F := F) hi hp⟩) : Fin (k + 1) → F)
          = p :=
        congrArg Subtype.val ((plowDimFixedCoreSection8Hyperplane
          (K := K) (F := F) i).coordinateEquivCarrier.apply_symm_apply _)
      rw [SubfieldAffineFlat.coordinateEquivCarrier_apply] at hps
      rw [hps, hxp]
    exact Prod.ext rfl hcoord
  · rintro ⟨i, hi⟩
    rfl

omit [DecidableEq F] in
/-- `ofIndex i = V ↔ hyp_i.carrier = V.1`. -/
theorem ofIndex_eq_iff_carrier {k : ℕ}
    (i : PlowDimRepresentedHyperplaneIndex K F k)
    (V : PlowDimFixedCoreSection8CarrierVertex K F k) :
    PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i = V ↔
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier = V.1 := by
  constructor
  · intro h; exact congrArg Subtype.val h
  · intro h; exact Subtype.ext h

/-- The represented indices with carrier vertex `V` biject with the frames whose
carrier is `V.1` (the frame-representation set of Section 4). -/
def ofIndexFiberEquivFrames {k : ℕ}
    (V : PlowDimFixedCoreSection8CarrierVertex K F k) :
    {i : PlowDimRepresentedHyperplaneIndex K F k //
        PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i = V} ≃
      {h : SubfieldAffineFlat K F k (k + 1) // h.carrier = V.1} :=
  Equiv.subtypeEquiv (plowDimRepresentedHyperplaneEquivIndex (K := K) (F := F) (k := k)).symm
    (fun i => by
      rw [ofIndex_eq_iff_carrier]
      rfl)

omit [DecidableEq F] in
/-- The frame multiplicity of Section 4: `#{i // ofIndex i = V}` is constant over `V`. -/
theorem exists_ofIndexFiber_card_const {k : ℕ} :
    ∃ T : ℕ, ∀ V : PlowDimFixedCoreSection8CarrierVertex K F k,
      Fintype.card {i : PlowDimRepresentedHyperplaneIndex K F k //
        PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i = V} = T := by
  classical
  let : Fintype (SubfieldAffineFlat K F k (k + 1)) :=
    SubfieldAffineFlat.fintypeOfFiniteFields (K := K) (F := F) (k := k) (m := k + 1)
  obtain ⟨T, hT⟩ := SubfieldAffineFlat.exists_frameMultiplicity_const (K := K) (F := F) k (k + 1)
  refine ⟨T, fun V => ?_⟩
  rw [Fintype.card_congr (ofIndexFiberEquivFrames (K := K) (F := F) (k := k) V)]
  -- the frame-representation count of any representative flat of `V` equals `T`.
  set s : SubfieldAffineFlat K F k (k + 1) :=
    plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
      (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V) with hsdef
  have hs : s.carrier = V.1 := by
    rw [hsdef]
    simpa [plowDimFixedCoreSection8Hyperplane] using
      PlowDimFixedCoreSection8CarrierVertex.carrier_representative (K := K) (F := F) (k := k) V
  have hcard : Fintype.card {h : SubfieldAffineFlat K F k (k + 1) // h.carrier = V.1} =
      Fintype.card {h : SubfieldAffineFlat K F k (k + 1) // h.carrier = s.carrier} := by
    rw [hs]
  rw [hcard]
  exact hT s

/-- If every carrier vertex has exactly `T` representing indices, every fiber of
`sampleHyperplaneChart` has exactly `T` elements. -/
theorem sampleHyperplaneChart_fiber_card_const {k : ℕ} (T : ℕ)
    (hT : ∀ V : PlowDimFixedCoreSection8CarrierVertex K F k,
      Fintype.card {i : PlowDimRepresentedHyperplaneIndex K F k //
        PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i = V} = T)
    (q : CVIncidence K F k) :
    Fintype.card {s : PlowDimRepresentedHyperplaneIndex K F k × (Fin k → F) //
        sampleHyperplaneChart (K := K) (F := F) s = q} = T := by
  classical
  obtain ⟨V, p, hp⟩ := q
  rw [Fintype.card_congr (sampleHyperplaneChartFiberEquiv (K := K) (F := F) V p hp)]
  exact hT V

/-- **Hyperplane-chart marginalization (Propositions 4.1/4.3).**
Sampling a represented hyperplane index `i` and an internal chart point
`x : Fin k → F`, reading the carrier-vertex incidence `(ofIndex i, hyp_i.point x)`,
marginalizes to the uniform carrier-vertex incidence average.  The fiber over
`(V, p)` is the frame-representation set, of constant size
(`exists_ofIndexFiber_card_const`); the chart point is then unique. -/
theorem cvIncidence_hyperplaneChart_marginalizes {k : ℕ}
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    (g : CVIncidence K F k → ℝ) :
    Probability.avg (fun s : PlowDimRepresentedHyperplaneIndex K F k × (Fin k → F) =>
        g (sampleHyperplaneChart (K := K) (F := F) s)) =
      Probability.avg g := by
  classical
  obtain ⟨T, hT⟩ := exists_ofIndexFiber_card_const (K := K) (F := F) (k := k)
  have : Nonempty (CVIncidence K F k) :=
    ⟨sampleHyperplaneChart (K := K) (F := F)
      (Classical.arbitrary _, fun _ => Classical.arbitrary _)⟩
  have hfiber : ∀ q : CVIncidence K F k,
      Fintype.card {s : PlowDimRepresentedHyperplaneIndex K F k × (Fin k → F) //
        sampleHyperplaneChart (K := K) (F := F) s = q} = T :=
    fun q => sampleHyperplaneChart_fiber_card_const (K := K) (F := F) T hT q
  have hpos : 0 < T := by
    obtain ⟨q⟩ := (inferInstance : Nonempty (CVIncidence K F k))
    rw [← hfiber q]
    refine Fintype.card_pos_iff.mpr ?_
    obtain ⟨V, p, hp⟩ := q
    -- `V` is realised by its own representative index.
    have hi : PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k)
        (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V) = V :=
      PlowDimFixedCoreSection8CarrierVertex.ofIndex_representative (K := K) (F := F) (k := k) V
    exact ⟨(sampleHyperplaneChartFiberEquiv (K := K) (F := F) V p hp).symm ⟨_, hi⟩⟩
  have : ∀ q : CVIncidence K F k,
      Nonempty {s : PlowDimRepresentedHyperplaneIndex K F k × (Fin k → F) //
        sampleHyperplaneChart (K := K) (F := F) s = q} := by
    intro q; rw [← Fintype.card_pos_iff, hfiber q]; exact hpos
  exact avg_preimage_eq_avg_of_fiber_card_const
    (sample := sampleHyperplaneChart (K := K) (F := F)) T hfiber g

/-! ## RHS: the codim-2 carrier-flag presentation -/

/-- The codim-2 carrier-flag sample space: a codim-2 carrier `a`, an internal
point `x' : Fin (k-1) → F` of `a`, and a super-hyperplane `V ⊇ a`. -/
abbrev CodimTwoFlagSample (K F : Type*) [Field K] [Fintype K] [Field F] [Fintype F]
    [Algebra K F] (k : ℕ) : Type _ :=
  Σ a : PlowDimFixedCoreSection8CodimTwoCarrier K F k,
    (Fin (k - 1) → F) × plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a

omit [DecidableEq F] in
/-- The intrinsic point of a codim-2 carrier lies on every super-hyperplane. -/
theorem codimTwoFlag_point_mem {k : ℕ}
    (a : PlowDimFixedCoreSection8CodimTwoCarrier K F k) (x' : Fin (k - 1) → F)
    (V : plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a) :
    (PlowDimFixedCoreSection8CodimTwoCarrier.representative (K := K) (F := F) (k := k) a).point x'
      ∈ V.1.1 := by
  apply V.2
  rw [← PlowDimFixedCoreSection8CodimTwoCarrier.carrier_representative (K := K) (F := F) (k := k) a]
  exact (PlowDimFixedCoreSection8CodimTwoCarrier.representative
    (K := K) (F := F) (k := k) a).point_mem_carrier x'

/-- The codim-2 carrier-flag sample map into carrier-vertex incidence. -/
def sampleCodimTwoFlag {k : ℕ} (s : CodimTwoFlagSample K F k) : CVIncidence K F k :=
  ⟨s.2.2.1,
    ⟨(PlowDimFixedCoreSection8CodimTwoCarrier.representative
        (K := K) (F := F) (k := k) s.1).point s.2.1,
      codimTwoFlag_point_mem (K := K) (F := F) s.1 s.2.1 s.2.2⟩⟩

/-- The codim-2 sub-carrier-through-point set: codim-2 carriers contained in `V`'s
carrier and passing through the point `p`.  This is the sub-flag incidence
fiber of Propositions 4.2/4.3. -/
abbrev CodimTwoSubFlagThroughPoint {k : ℕ}
    (V : PlowDimFixedCoreSection8CarrierVertex K F k) (p : Fin (k + 1) → F) : Type _ :=
  {a : PlowDimFixedCoreSection8CodimTwoCarrier K F k // a.1 ⊆ V.1 ∧ p ∈ a.1}

instance instFintypeCodimTwoSubFlagThroughPoint {k : ℕ}
    (V : PlowDimFixedCoreSection8CarrierVertex K F k) (p : Fin (k + 1) → F) :
    Fintype (CodimTwoSubFlagThroughPoint (K := K) (F := F) (k := k) V p) := by
  classical
  exact Subtype.fintype _

/-- The fiber of `sampleCodimTwoFlag` over `⟨V, p⟩` is in bijection with the
codim-2 sub-carriers of `V` through `p`.  For each such `a`, the internal point
realizing `p` is unique (`point_injective`), and the super-hyperplane is forced
to be `V` (with the sub-carrier witness `a ⊆ V.1`). -/
def sampleCodimTwoFlagFiberEquiv {k : ℕ}
    (V : PlowDimFixedCoreSection8CarrierVertex K F k)
    (p : Fin (k + 1) → F) (hp : p ∈ V.1) :
    {s : CodimTwoFlagSample K F k // sampleCodimTwoFlag (K := K) (F := F) s = ⟨V, ⟨p, hp⟩⟩} ≃
      CodimTwoSubFlagThroughPoint (K := K) (F := F) (k := k) V p := by
  classical
  refine
    { toFun := fun s => ⟨s.1.1, ?_, ?_⟩
      invFun := fun a => ?_
      left_inv := ?_
      right_inv := ?_ }
  · -- `a.1 ⊆ V.1`: the super-hyperplane carrier vertex is `V`.
    have hV : (s.1.2.2.1 : PlowDimFixedCoreSection8CarrierVertex K F k) = V := by
      have := congrArg (fun w : CVIncidence K F k => w.1) s.2
      simpa [sampleCodimTwoFlag] using this
    have hsub := s.1.2.2.2
    rwa [hV] at hsub
  · -- `p ∈ a.1`: `p = a.rep.point x' ∈ a.rep.carrier = a.1`.
    have hpt : (PlowDimFixedCoreSection8CodimTwoCarrier.representative
        (K := K) (F := F) (k := k) s.1.1).point s.1.2.1 = p := by
      have := congrArg (fun w : CVIncidence K F k => (w.2 : Fin (k + 1) → F)) s.2
      simpa [sampleCodimTwoFlag] using this
    have hmem : (PlowDimFixedCoreSection8CodimTwoCarrier.representative
        (K := K) (F := F) (k := k) s.1.1).point s.1.2.1 ∈ s.1.1.1 := by
      rw [← PlowDimFixedCoreSection8CodimTwoCarrier.carrier_representative
        (K := K) (F := F) (k := k) s.1.1]
      exact (PlowDimFixedCoreSection8CodimTwoCarrier.representative
        (K := K) (F := F) (k := k) s.1.1).point_mem_carrier s.1.2.1
    rwa [hpt] at hmem
  · -- inverse: given `a ⊆ V` through `p`, recover the unique internal point and `V`.
    rcases a with ⟨a, hsub, hpa⟩
    have hpcarr : p ∈ (PlowDimFixedCoreSection8CodimTwoCarrier.representative
        (K := K) (F := F) (k := k) a).carrier := by
      rw [PlowDimFixedCoreSection8CodimTwoCarrier.carrier_representative (K := K) (F := F) (k := k) a]
      exact hpa
    refine ⟨⟨a, ((PlowDimFixedCoreSection8CodimTwoCarrier.representative
        (K := K) (F := F) (k := k) a).coordinateEquivCarrier.symm ⟨p, hpcarr⟩, ⟨V, hsub⟩)⟩, ?_⟩
    have hpt : (PlowDimFixedCoreSection8CodimTwoCarrier.representative
        (K := K) (F := F) (k := k) a).point
        ((PlowDimFixedCoreSection8CodimTwoCarrier.representative
          (K := K) (F := F) (k := k) a).coordinateEquivCarrier.symm ⟨p, hpcarr⟩) = p := by
      have hps : (((PlowDimFixedCoreSection8CodimTwoCarrier.representative
          (K := K) (F := F) (k := k) a).coordinateEquivCarrier
          ((PlowDimFixedCoreSection8CodimTwoCarrier.representative
            (K := K) (F := F) (k := k) a).coordinateEquivCarrier.symm ⟨p, hpcarr⟩)) :
          Fin (k + 1) → F) = p :=
        congrArg Subtype.val ((PlowDimFixedCoreSection8CodimTwoCarrier.representative
          (K := K) (F := F) (k := k) a).coordinateEquivCarrier.apply_symm_apply _)
      rwa [SubfieldAffineFlat.coordinateEquivCarrier_apply] at hps
    -- The sample map returns `⟨V, p⟩` (first component `V` by definition, second by `hpt`).
    show (⟨V, ⟨_, _⟩⟩ : CVIncidence K F k) = ⟨V, ⟨p, hp⟩⟩
    exact congrArg (fun q : {p : Fin (k + 1) → F // p ∈ V.1} => (⟨V, q⟩ : CVIncidence K F k))
      (Subtype.ext hpt)
  · -- left_inv: `a` is preserved; the internal point and the hyperplane are forced by
    -- injectivity and proof irrelevance.
    rintro ⟨⟨a, x', V'⟩, hs⟩
    apply Subtype.ext
    have hpt : (PlowDimFixedCoreSection8CodimTwoCarrier.representative
        (K := K) (F := F) (k := k) a).point x' = p := by
      have := congrArg (fun w : CVIncidence K F k => (w.2 : Fin (k + 1) → F)) hs
      simpa [sampleCodimTwoFlag] using this
    have hV' : (V'.1 : PlowDimFixedCoreSection8CarrierVertex K F k) = V := by
      have := congrArg (fun w : CVIncidence K F k => w.1) hs
      simpa [sampleCodimTwoFlag] using this
    -- the canonical recovered internal point equals `x'`.
    have hpcarr : p ∈ (PlowDimFixedCoreSection8CodimTwoCarrier.representative
        (K := K) (F := F) (k := k) a).carrier := hpt ▸
      (PlowDimFixedCoreSection8CodimTwoCarrier.representative
        (K := K) (F := F) (k := k) a).point_mem_carrier x'
    have hcoord : (PlowDimFixedCoreSection8CodimTwoCarrier.representative
        (K := K) (F := F) (k := k) a).coordinateEquivCarrier.symm ⟨p, hpcarr⟩ = x' := by
      apply (PlowDimFixedCoreSection8CodimTwoCarrier.representative
        (K := K) (F := F) (k := k) a).point_injective
      have hps : (((PlowDimFixedCoreSection8CodimTwoCarrier.representative
          (K := K) (F := F) (k := k) a).coordinateEquivCarrier
          ((PlowDimFixedCoreSection8CodimTwoCarrier.representative
            (K := K) (F := F) (k := k) a).coordinateEquivCarrier.symm ⟨p, hpcarr⟩)) :
          Fin (k + 1) → F) = p :=
        congrArg Subtype.val ((PlowDimFixedCoreSection8CodimTwoCarrier.representative
          (K := K) (F := F) (k := k) a).coordinateEquivCarrier.apply_symm_apply _)
      rw [SubfieldAffineFlat.coordinateEquivCarrier_apply] at hps
      rw [hps, hpt]
    -- assemble the Sigma equality: same `a`, internal point `= x'`, super-hyperplane `= V'`.
    refine Sigma.ext rfl ?_
    rw [heq_eq_eq]
    refine Prod.ext ?_ ?_
    · exact hcoord
    · exact Subtype.ext hV'.symm
  · rintro ⟨a, hsub, hpa⟩
    rfl

/-- The representative `SubfieldAffineFlat` (dim `k`) of a carrier vertex `V`,
with carrier `V.1`. -/
def carrierVertexRepFlat {k : ℕ}
    (V : PlowDimFixedCoreSection8CarrierVertex K F k) :
    SubfieldAffineFlat K F k (k + 1) :=
  plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
    (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V)

omit [DecidableEq F] in
@[simp]
theorem carrierVertexRepFlat_carrier {k : ℕ}
    (V : PlowDimFixedCoreSection8CarrierVertex K F k) :
    (carrierVertexRepFlat (K := K) (F := F) (k := k) V).carrier = V.1 :=
  PlowDimFixedCoreSection8CarrierVertex.carrier_representative (K := K) (F := F) (k := k) V

/-- **Bijection underlying the sub-flag-through-point count.**  For a carrier
vertex `V` (with representative dim-`k` flat `s = carrierVertexRepFlat V`,
`s.carrier = V.1`) and a point `p ∈ V.1`, the codim-2 sub-carriers of `V`
through `p` biject with the `(k-1)`-dimensional `K`-subspaces of
`s.directionSubmodule`.  Forward: `a ↦ (a.rep).directionSubmodule`; inverse:
realize the subspace as the unique flat through `p` (`exists_flat_base_directionSubmodule_eq`),
recovering the carrier by `carrier_eq_of_directionSubmodule_eq_of_common_point`. -/
noncomputable def codimTwoSubFlagThroughPointEquiv {k : ℕ}
    (V : PlowDimFixedCoreSection8CarrierVertex K F k)
    (p : Fin (k + 1) → F) (hp : p ∈ V.1) :
    CodimTwoSubFlagThroughPoint (K := K) (F := F) (k := k) V p ≃
      containedSubspaces
        (carrierVertexRepFlat (K := K) (F := F) (k := k) V).directionSubmodule (k - 1) := by
  classical
  set s : SubfieldAffineFlat K F k (k + 1) :=
    carrierVertexRepFlat (K := K) (F := F) (k := k) V with hs
  have hsc : s.carrier = V.1 := carrierVertexRepFlat_carrier (K := K) (F := F) (k := k) V
  have hps : p ∈ s.carrier := by rw [hsc]; exact hp
  -- `s.carrier = p + baseChangeSpan (s.directionSubmodule)`
  have hsform : s.carrier =
      (fun v => p + v) '' (baseChangeSpan (F := F) s.directionSubmodule :
        Set (Fin (k + 1) → F)) := by
    rw [SubfieldAffineFlat.carrier_eq_point_add_directionFSubmodule s hps,
      SubfieldAffineFlat.directionFSubmodule_eq_baseChangeSpan_directionSubmodule s]
  -- Realization function: every `Y ≤ s.directionSubmodule` of dim `k-1` is
  -- realized by a chosen flat through `p`.
  set realFlat : containedSubspaces s.directionSubmodule (k - 1) →
      SubfieldAffineFlat K F (k - 1) (k + 1) :=
    fun Y => Classical.choose
      (SubfieldAffineFlat.exists_flat_base_directionSubmodule_eq (K := K) (F := F)
        (k' := k - 1) (m := k + 1) p Y.2.2) with hrealFlat
  have hrealSpec : ∀ Y : containedSubspaces s.directionSubmodule (k - 1),
      (realFlat Y).directionSubmodule = Y.1 ∧
        (realFlat Y).carrier =
          (fun v => p + v) '' (baseChangeSpan (F := F) Y.1 : Set (Fin (k + 1) → F)) :=
    fun Y => Classical.choose_spec
      (SubfieldAffineFlat.exists_flat_base_directionSubmodule_eq (K := K) (F := F)
        (k' := k - 1) (m := k + 1) p Y.2.2)
  -- `p` lies on every realized flat.
  have hp_real : ∀ Y, p ∈ (realFlat Y).carrier := by
    intro Y
    rw [(hrealSpec Y).2]
    exact ⟨0, Submodule.zero_mem _, by simp⟩
  refine
    { toFun := fun a => ⟨(PlowDimFixedCoreSection8CodimTwoCarrier.representative
          (K := K) (F := F) (k := k) a.1).directionSubmodule, ?_, ?_⟩
      invFun := fun Y =>
        ⟨PlowDimFixedCoreSection8CodimTwoCarrier.ofFlat (K := K) (F := F) (k := k) (realFlat Y),
          ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · -- `a.rep.directionSubmodule ≤ s.directionSubmodule`
    have hsub : (PlowDimFixedCoreSection8CodimTwoCarrier.representative
        (K := K) (F := F) (k := k) a.1).carrier ⊆ s.carrier := by
      rw [PlowDimFixedCoreSection8CodimTwoCarrier.carrier_representative
        (K := K) (F := F) (k := k) a.1, hsc]
      exact a.2.1
    exact SubfieldAffineFlat.directionSubmodule_mono _ s hsub
  · -- finrank `= k-1`
    exact (PlowDimFixedCoreSection8CodimTwoCarrier.representative
      (K := K) (F := F) (k := k) a.1).directionSubmodule_finrank
  · -- `(realFlat Y).carrier ⊆ V.1`
    show (realFlat Y).carrier ⊆ V.1
    rw [← hsc, hsform, (hrealSpec Y).2]
    apply Set.image_mono
    intro x hx
    exact baseChangeSpan_mono (F := F) Y.2.1 hx
  · -- `p ∈ (realFlat Y).carrier`
    show p ∈ (realFlat Y).carrier
    exact hp_real Y
  · -- left_inv
    rintro ⟨a, haV, hpa⟩
    apply Subtype.ext
    -- `Y := a.rep.directionSubmodule`; the realized flat recovers `a`'s carrier.
    have hYale : (PlowDimFixedCoreSection8CodimTwoCarrier.representative
        (K := K) (F := F) (k := k) a).directionSubmodule ≤ s.directionSubmodule := by
      have hsub : (PlowDimFixedCoreSection8CodimTwoCarrier.representative
          (K := K) (F := F) (k := k) a).carrier ⊆ s.carrier := by
        rw [PlowDimFixedCoreSection8CodimTwoCarrier.carrier_representative
          (K := K) (F := F) (k := k) a, hsc]
        exact haV
      exact SubfieldAffineFlat.directionSubmodule_mono _ s hsub
    let Ya : containedSubspaces s.directionSubmodule (k - 1) :=
      ⟨(PlowDimFixedCoreSection8CodimTwoCarrier.representative
          (K := K) (F := F) (k := k) a).directionSubmodule, hYale,
        (PlowDimFixedCoreSection8CodimTwoCarrier.representative
          (K := K) (F := F) (k := k) a).directionSubmodule_finrank⟩
    show PlowDimFixedCoreSection8CodimTwoCarrier.ofFlat
      (K := K) (F := F) (k := k) (realFlat Ya) = a
    apply Subtype.ext
    show (realFlat Ya).carrier = a.1
    -- `(realFlat Ya).directionSubmodule = a.rep.directionSubmodule` and both pass through `p`
    rw [← PlowDimFixedCoreSection8CodimTwoCarrier.carrier_representative
      (K := K) (F := F) (k := k) a]
    apply SubfieldAffineFlat.carrier_eq_of_directionSubmodule_eq_of_common_point
      (realFlat Ya) _ ((hrealSpec Ya).1) (hp_real Ya)
    · -- `p ∈ a.rep.carrier`
      rw [PlowDimFixedCoreSection8CodimTwoCarrier.carrier_representative
        (K := K) (F := F) (k := k) a]
      exact hpa
  · -- right_inv
    intro Y
    apply Subtype.ext
    show (PlowDimFixedCoreSection8CodimTwoCarrier.representative (K := K) (F := F) (k := k)
      (PlowDimFixedCoreSection8CodimTwoCarrier.ofFlat (K := K) (F := F) (k := k)
        (realFlat Y))).directionSubmodule = Y.1
    -- the representative of `ofFlat (realFlat Y)` has the same carrier, hence same direction
    have hcar : (PlowDimFixedCoreSection8CodimTwoCarrier.representative (K := K) (F := F) (k := k)
        (PlowDimFixedCoreSection8CodimTwoCarrier.ofFlat (K := K) (F := F) (k := k)
          (realFlat Y))).carrier = (realFlat Y).carrier := by
      rw [PlowDimFixedCoreSection8CodimTwoCarrier.carrier_representative]
      rfl
    have hdireq := SubfieldAffineFlat.directionFSubmodule_eq_of_carrier_eq
      (PlowDimFixedCoreSection8CodimTwoCarrier.representative (K := K) (F := F) (k := k)
        (PlowDimFixedCoreSection8CodimTwoCarrier.ofFlat (K := K) (F := F) (k := k)
          (realFlat Y))) (realFlat Y) hcar
    have hbc : baseChangeSpan (F := F)
        (PlowDimFixedCoreSection8CodimTwoCarrier.representative (K := K) (F := F) (k := k)
          (PlowDimFixedCoreSection8CodimTwoCarrier.ofFlat (K := K) (F := F) (k := k)
            (realFlat Y))).directionSubmodule
        = baseChangeSpan (F := F) (realFlat Y).directionSubmodule := by
      rw [← SubfieldAffineFlat.directionFSubmodule_eq_baseChangeSpan_directionSubmodule,
        ← SubfieldAffineFlat.directionFSubmodule_eq_baseChangeSpan_directionSubmodule]
      exact hdireq
    rw [baseChangeSpan_injective (F := F) hbc, (hrealSpec Y).1]

omit [DecidableEq F] in
/-- **Codim-2 sub-flag-through-point count (Propositions 4.2/4.3).**
The number of codim-2 carriers `a` contained in a hyperplane carrier `V` and
passing through a point `p ∈ V` is a constant `T`, independent of the incidence
pair `(V, p)`.

Geometrically these `a` are the codimension-one affine subspaces *of the
`k`-dimensional flat `V`* through `p`; translating `p` to the chart origin of
`V` identifies them (`codimTwoSubFlagThroughPointEquiv`) with the
`(k-1)`-dimensional `K`-rational linear subspaces of `directionSubmodule(V)`
(dim `k`).  By sub-Grassmannian uniformity (`contained_submodule_card_uniform`,
via `GLₖ(K)`-transitivity) this count depends only on
`finrank directionSubmodule(V) = k`, hence is the same for every `(V, p)`; the
constant is `|G(k-1, k)(K)|`, the number of hyperplanes through the origin of
`Kᵏ`, evaluated at the standard coordinate `k`-flat. -/
theorem exists_codimTwoSubFlagThroughPoint_card_const {k : ℕ} (hk : 2 ≤ k) :
    ∃ T : ℕ, ∀ (V : PlowDimFixedCoreSection8CarrierVertex K F k)
        (p : Fin (k + 1) → F) (_ : p ∈ V.1),
      Fintype.card (CodimTwoSubFlagThroughPoint (K := K) (F := F) (k := k) V p) = T := by
  classical
  have _ : 2 ≤ k := hk
  -- A reference dim-`k` flat: the standard coordinate `k`-flat in `F^(k+1)`.
  let hkm : k ≤ k + 1 := by omega
  let sref : SubfieldAffineFlat K F k (k + 1) :=
    ⟨0, fun i : Fin k => Pi.single (Fin.castLE hkm i) (1 : K), by
      exact linearIndependent_embeddedSubfieldVector_single_one_comp
        (K := K) (F := F)
        (fun i : Fin k => Fin.castLE hkm i)
        (fun a b hab => Fin.castLE_injective hkm hab)⟩
  refine ⟨Nat.card (containedSubspaces sref.directionSubmodule (k - 1)),
    fun V p hp => ?_⟩
  rw [Fintype.card_congr (codimTwoSubFlagThroughPointEquiv (K := K) (F := F) (k := k) V p hp)]
  rw [← Nat.card_eq_fintype_card]
  -- The count depends only on `finrank directionSubmodule = k`, the same for `V` and `sref`.
  exact contained_submodule_card_uniform
    (carrierVertexRepFlat (K := K) (F := F) (k := k) V).directionSubmodule
    sref.directionSubmodule (k - 1)
    (by rw [(carrierVertexRepFlat (K := K) (F := F) (k := k) V).directionSubmodule_finrank,
      sref.directionSubmodule_finrank])

/-- **Codim-2 carrier-flag marginalization (Propositions 4.2/4.3).**
Sampling a codim-2 carrier `a`, an internal point `x' : Fin (k-1) → F`, and a
super-hyperplane `V ⊇ a`, reading the carrier-vertex incidence
`(V, a.rep.point x')`, marginalizes to the uniform carrier-vertex incidence
average.  The fiber over `(V, p)` is the sub-flag-through-point set, of constant size
(`exists_codimTwoSubFlagThroughPoint_card_const`); the internal point is then
unique and the super-hyperplane forced. -/
theorem cvIncidence_codimTwoFlag_marginalizes {k : ℕ} (hk : 2 ≤ k)
    (g : CVIncidence K F k → ℝ) :
    Probability.avg (fun s : CodimTwoFlagSample K F k =>
        g (sampleCodimTwoFlag (K := K) (F := F) s)) =
      Probability.avg g := by
  classical
  have : Nonempty (PlowDimFixedCoreSection8CodimTwoCarrier K F k) :=
    plowDimFixedCoreSection8CodimTwoCarrier_nonempty (K := K) (F := F) (k := k)
  have : ∀ a : PlowDimFixedCoreSection8CodimTwoCarrier K F k,
      Nonempty (plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a) := by
    intro a
    rw [← Fintype.card_pos_iff]
    have := plowDimLemma81SuperHyperplaneCarrier_two_le (K := K) (F := F) (k := k) (by omega) a
    omega
  obtain ⟨T, hT⟩ := exists_codimTwoSubFlagThroughPoint_card_const (K := K) (F := F) (k := k) hk
  have : Nonempty (CVIncidence K F k) := by
    obtain ⟨a⟩ := (inferInstance : Nonempty (PlowDimFixedCoreSection8CodimTwoCarrier K F k))
    obtain ⟨V⟩ := (inferInstance :
      Nonempty (plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a))
    exact ⟨sampleCodimTwoFlag (K := K) (F := F) ⟨a, (fun _ => Classical.arbitrary _, V)⟩⟩
  have hfiber : ∀ q : CVIncidence K F k,
      Fintype.card {s : CodimTwoFlagSample K F k //
        sampleCodimTwoFlag (K := K) (F := F) s = q} = T := by
    intro q
    obtain ⟨V, p, hp⟩ := q
    rw [Fintype.card_congr (sampleCodimTwoFlagFiberEquiv (K := K) (F := F) V p hp)]
    exact hT V p hp
  have : Nonempty (CodimTwoFlagSample K F k) := by
    obtain ⟨a⟩ := (inferInstance : Nonempty (PlowDimFixedCoreSection8CodimTwoCarrier K F k))
    obtain ⟨V⟩ := (inferInstance :
      Nonempty (plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a))
    exact ⟨⟨a, (fun _ => Classical.arbitrary _, V)⟩⟩
  have hpos : 0 < T := by
    obtain ⟨s0⟩ := (inferInstance : Nonempty (CodimTwoFlagSample K F k))
    rw [← hfiber (sampleCodimTwoFlag (K := K) (F := F) s0)]
    exact Fintype.card_pos_iff.mpr ⟨⟨s0, rfl⟩⟩
  have : ∀ q : CVIncidence K F k,
      Nonempty {s : CodimTwoFlagSample K F k //
        sampleCodimTwoFlag (K := K) (F := F) s = q} := by
    intro q; rw [← Fintype.card_pos_iff, hfiber q]; exact hpos
  exact avg_preimage_eq_avg_of_fiber_card_const
    (sample := sampleCodimTwoFlag (K := K) (F := F)) T hfiber g

end

end
end PCP.MRLowDegree
