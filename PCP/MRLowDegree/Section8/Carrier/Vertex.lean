import PCP.MRLowDegree.Section8.Spotting.DistinctNonedge

/-!
# Carrier vertices for Section 8

The graph of Sections 7 and 8 of Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size*, has the affine hyperplanes themselves as vertices, not ordered
representations of them. This module defines these vertices,
`PlowDimFixedCoreSection8CarrierVertex` (the point sets, or *carriers*, of represented
hyperplanes), with their direction, local views and consistency relation. Same-carrier
consistency is false for arbitrary families of polynomials indexed by representations, and
local views indexed by carriers do not need it.

The main theorem, `direction_ne_of_nonedge`, is the geometric fact used instead: for local views
indexed by carriers, a distinct off-diagonal nonedge has different directions. If two carrier
vertices had the same direction, their carriers would be equal or disjoint; equality
contradicts distinctness, while disjointness makes consistency vacuous.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {k m : ℕ}

namespace SubfieldAffineFlat

/-- Equal affine carriers have the same direction carrier. -/
theorem directionCarrier_eq_of_carrier_eq
    {s t : SubfieldAffineFlat K F k m}
    (hcarrier : s.carrier = t.carrier) :
    s.directionCarrier = t.directionCarrier := by
  ext v
  constructor
  · intro hv
    have hx_s : s.base + v ∈ s.carrier :=
      s.add_directionCarrier_mem_carrier s.base_mem_carrier hv
    have hy_s : s.base ∈ s.carrier := s.base_mem_carrier
    have hx_t : s.base + v ∈ t.carrier := by
      simpa [hcarrier] using hx_s
    have hy_t : s.base ∈ t.carrier := by
      simpa [hcarrier] using hy_s
    have hsub := t.sub_mem_directionCarrier_of_mem_carrier hx_t hy_t
    have hvec : (s.base + v) - s.base = v := by
      funext a
      simp
    simpa [hvec] using hsub
  · intro hv
    have hx_t : t.base + v ∈ t.carrier :=
      t.add_directionCarrier_mem_carrier t.base_mem_carrier hv
    have hy_t : t.base ∈ t.carrier := t.base_mem_carrier
    have hx_s : t.base + v ∈ s.carrier := by
      simpa [hcarrier] using hx_t
    have hy_s : t.base ∈ s.carrier := by
      simpa [hcarrier] using hy_t
    have hsub := s.sub_mem_directionCarrier_of_mem_carrier hx_s hy_s
    have hvec : (t.base + v) - t.base = v := by
      funext a
      simp
    simpa [hvec] using hsub

end SubfieldAffineFlat

variable [Fintype K] [Fintype F]
variable [DecidableEq F] [Fintype Fˣ]

omit [DecidableEq F] [Fintype Fˣ] in
/--
Two represented hyperplane indices with the same carrier have the same quotient direction.
-/
theorem plowDimFixedCoreSection8_ofIndex_eq_of_carrier_eq
    {i j : PlowDimRepresentedHyperplaneIndex K F k}
    (hcarrier :
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier =
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).carrier) :
    RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := k) i =
      RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := k) j := by
  have hdirCarrier :
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).directionCarrier =
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).directionCarrier :=
    SubfieldAffineFlat.directionCarrier_eq_of_carrier_eq
      hcarrier
  have hsub :
      plowDimRepresentedHyperplaneDirectionSubmodule (K := K) (F := F) i =
        plowDimRepresentedHyperplaneDirectionSubmodule (K := K) (F := F) j := by
    apply SetLike.ext
    intro v
    constructor
    · intro hv
      have hvi :
          v ∈
            (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).directionCarrier := by
        rw [SubfieldAffineFlat.directionCarrier_eq_largeDirectionSubmodule
          (K := K) (F := F)
          (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i)]
        exact hv
      have hvj :
          v ∈
            (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).directionCarrier := by
        simpa [hdirCarrier] using hvi
      rw [SubfieldAffineFlat.directionCarrier_eq_largeDirectionSubmodule
        (K := K) (F := F)
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j)] at hvj
      exact hvj
    · intro hv
      have hvj :
          v ∈
            (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).directionCarrier := by
        rw [SubfieldAffineFlat.directionCarrier_eq_largeDirectionSubmodule
          (K := K) (F := F)
          (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j)]
        exact hv
      have hvi :
          v ∈
            (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).directionCarrier := by
        simpa [hdirCarrier] using hvj
      rw [SubfieldAffineFlat.directionCarrier_eq_largeDirectionSubmodule
        (K := K) (F := F)
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i)] at hvi
      exact hvi
  rw [RepresentedHyperplaneDirection.eq_iff_dir_eq]
  rw [← plowDimRepresentedHyperplaneDirectionSubmodule_eq_ofIndex
      (K := K) (F := F) i,
    ← plowDimRepresentedHyperplaneDirectionSubmodule_eq_ofIndex
      (K := K) (F := F) j]
  exact hsub

/-- The affine hyperplanes (as point sets, called carriers) of represented hyperplane indices:
the vertices of the Section 8 graph. -/
abbrev PlowDimFixedCoreSection8CarrierVertex
    (K F : Type*) [Field K] [Field F] [Algebra K F]
    [Fintype K] [Fintype F] (k : ℕ) :=
  {S : Set (ManifoldAmbient F (k + 1)) //
    ∃ i : PlowDimRepresentedHyperplaneIndex K F k,
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier = S}

namespace PlowDimFixedCoreSection8CarrierVertex

instance instFintypeCarrierVertex :
    Fintype (PlowDimFixedCoreSection8CarrierVertex K F k) := by
  classical
  infer_instance

instance instDecidableEqCarrierVertex :
    DecidableEq (PlowDimFixedCoreSection8CarrierVertex K F k) := by
  classical
  infer_instance

/-- The carrier vertex of a represented hyperplane index. -/
def ofIndex (i : PlowDimRepresentedHyperplaneIndex K F k) :
    PlowDimFixedCoreSection8CarrierVertex K F k :=
  ⟨(plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier, ⟨i, rfl⟩⟩

/-- A chosen represented index for a carrier vertex. -/
def representative (V : PlowDimFixedCoreSection8CarrierVertex K F k) :
    PlowDimRepresentedHyperplaneIndex K F k :=
  Classical.choose V.2

omit [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem carrier_representative
    (V : PlowDimFixedCoreSection8CarrierVertex K F k) :
    (plowDimFixedCoreSection8Hyperplane
      (K := K) (F := F) (representative (K := K) (F := F) (k := k) V)).carrier =
      V.1 :=
  Classical.choose_spec V.2

omit [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem ofIndex_representative
    (V : PlowDimFixedCoreSection8CarrierVertex K F k) :
    ofIndex (K := K) (F := F) (k := k)
        (representative (K := K) (F := F) (k := k) V) = V := by
  exact Subtype.ext (carrier_representative (K := K) (F := F) (k := k) V)

/-- The quotient direction of a carrier vertex, computed from any representative. -/
def direction (V : PlowDimFixedCoreSection8CarrierVertex K F k) :
    RepresentedHyperplaneDirection K F k :=
  RepresentedHyperplaneDirection.ofIndex
    (K := K) (F := F) (k := k)
    (representative (K := K) (F := F) (k := k) V)

omit [DecidableEq F] [Fintype Fˣ] in
/-- The carrier direction is independent of the representative used to display the carrier. -/
theorem direction_eq_of_index
    {V : PlowDimFixedCoreSection8CarrierVertex K F k}
    {i : PlowDimRepresentedHyperplaneIndex K F k}
    (hi :
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier =
        V.1) :
    direction (K := K) (F := F) (k := k) V =
      RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := k) i := by
  symm
  exact
    plowDimFixedCoreSection8_ofIndex_eq_of_carrier_eq
      (K := K) (F := F) (k := k)
      (by
        rw [hi]
        exact (carrier_representative (K := K) (F := F) (k := k) V).symm)

/-- A local view on a carrier: a function on its points, independent of any chart. -/
abbrev LocalView (V : PlowDimFixedCoreSection8CarrierVertex K F k) :=
  {x : ManifoldAmbient F (k + 1) // x ∈ V.1} → F

/-- Consistency of two carriers: their local views agree on the intersection of the carriers. -/
def Consistent
    (localView :
      ∀ V : PlowDimFixedCoreSection8CarrierVertex K F k,
        LocalView (K := K) (F := F) (k := k) V)
    (U V : PlowDimFixedCoreSection8CarrierVertex K F k) : Prop :=
  ∀ (x : ManifoldAmbient F (k + 1)) (hxU : x ∈ U.1) (hxV : x ∈ V.1),
    localView U ⟨x, hxU⟩ = localView V ⟨x, hxV⟩

/-- Loopless carrier-level Section 8 consistency graph. -/
def OffDiagonalRelation
    (localView :
      ∀ V : PlowDimFixedCoreSection8CarrierVertex K F k,
        LocalView (K := K) (F := F) (k := k) V)
    (U V : PlowDimFixedCoreSection8CarrierVertex K F k) : Prop :=
  offDiagonalRelation
    (Consistent (K := K) (F := F) (k := k) localView) U V

omit [DecidableEq F] [Fintype Fˣ] in
/--
Carriers with equal directions are equal or disjoint.
-/
theorem carrier_eq_or_disjoint_of_direction_eq
    {U V : PlowDimFixedCoreSection8CarrierVertex K F k}
    (hdir :
      direction (K := K) (F := F) (k := k) U =
        direction (K := K) (F := F) (k := k) V) :
    U.1 = V.1 ∨ Disjoint U.1 V.1 := by
  have hcases :
      (plowDimFixedCoreSection8Hyperplane
          (K := K) (F := F)
          (representative (K := K) (F := F) (k := k) U)).carrier =
          (plowDimFixedCoreSection8Hyperplane
            (K := K) (F := F)
            (representative (K := K) (F := F) (k := k) V)).carrier ∨
        Disjoint
          (plowDimFixedCoreSection8Hyperplane
            (K := K) (F := F)
            (representative (K := K) (F := F) (k := k) U)).carrier
          (plowDimFixedCoreSection8Hyperplane
            (K := K) (F := F)
            (representative (K := K) (F := F) (k := k) V)).carrier :=
    Section8.DistinctNonedge.carrier_eq_or_disjoint_of_ofIndex_eq
      (K := K) (F := F) hdir
  rcases hcases with hsame | hdisjoint
  · left
    rw [← carrier_representative (K := K) (F := F) (k := k) U,
      ← carrier_representative (K := K) (F := F) (k := k) V]
    exact hsame
  · right
    rw [← carrier_representative (K := K) (F := F) (k := k) U,
      ← carrier_representative (K := K) (F := F) (k := k) V]
    exact hdisjoint

omit [DecidableEq F] [Fintype Fˣ] in
/--
The counterpart for carriers of `sameCarrierConsistent`: a distinct nonedge of the carrier-level
consistency graph has distinct directions. This is the case distinction used in the paper's
Section 7 common-neighbor proof.
-/
theorem direction_ne_of_nonedge
    {localView :
      ∀ V : PlowDimFixedCoreSection8CarrierVertex K F k,
        LocalView (K := K) (F := F) (k := k) V}
    {U V : PlowDimFixedCoreSection8CarrierVertex K F k}
    (hne : U ≠ V)
    (hnonedge :
      ¬ OffDiagonalRelation (K := K) (F := F) (k := k) localView U V) :
    direction (K := K) (F := F) (k := k) U ≠
      direction (K := K) (F := F) (k := k) V := by
  intro hdir
  have hcases :
      U.1 = V.1 ∨ Disjoint U.1 V.1 :=
    carrier_eq_or_disjoint_of_direction_eq (K := K) (F := F) (k := k) hdir
  rcases hcases with hsame | hdisjoint
  · apply hne
    exact Subtype.ext hsame
  · apply hnonedge
    refine ⟨hne, ?_⟩
    intro x hxU hxV
    exact False.elim ((Set.disjoint_left.mp hdisjoint) hxU hxV)

end PlowDimFixedCoreSection8CarrierVertex

end

end
end PCP.MRLowDegree
