import PCP.MRLowDegree.Sampling.InternalLineDecomposition
import PCP.MRLowDegree.DimensionInduction.HyperplaneRestriction
import PCP.MRLowDegree.Section4.SuperFlatCount

/-!
# Nonzero internal-line marginalization (Moshkovitz–Raz, Section 4)

This file proves the marginalization theorem `flatInternalLine_nonzeroMarginalizes`
("counting in several manners", Sections 4 and 5.3 of Moshkovitz–Raz, *Sub-constant error low
degree test of almost-linear size*), which supplies the hypothesis `hmarg` of
`flatAgreementDensity_variance_le_of_nonzeroMarginalization` for the two Corollary 5.6 flat
ensembles.

The statement: for a finite family `flatOf : Flat → SubfieldAffineFlat K F k' n`, sampling a
uniform nonzero internal subfield direction `y : Fin k' → K`, a uniform flat `c`, and a uniform
chart point `x`, the ambient line `(flatInternalLineDir (flatOf c) y, (flatOf c).point x)` is
uniform over the nonzero-direction ambient subfield lines `{u : Fin n → K // u ≠ 0} × (Fin n → F)`.

The proof is the constant-fiber Fubini identity `avg_preimage_eq_avg_of_fiber_card_const`: the
fiber over a nonzero `(u, p)` is in bijection with the flats `c` whose carrier contains the line
`lineFlat u p` through `p` in direction `u` (`fiber_card_eq_superflat_card`). The number of
such flats being a constant `N` is the only input that depends on the family (`hcover`); it is
the super-flat count of Proposition 4.4 (`exists_superflatCount_const`) for `1`-flats.

Since the flat's directions are linearly independent over `K` (`direction_linearIndependent`),
`flatInternalLineDir (flatOf c) y` is nonzero for `y ≠ 0`, so the sample map lands in the
nonzero-direction lines.
-/

namespace PCP.MRLowDegree
section

open DHK

open scoped BigOperators

noncomputable section

variable {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
  [DecidableEq F] [Algebra K F]

/-! ## `flatInternalLineDir` as a `K`-linear combination; injectivity -/

omit [Fintype K] [Fintype F] [DecidableEq F] in
/-- `flatInternalLineDir s y`, embedded in `F^n`, is the flat's chart direction vector
at the embedded coordinates `algebraMap ∘ y`. -/
theorem embeddedSubfieldVector_flatInternalLineDir {k' n : ℕ}
    (s : SubfieldAffineFlat K F k' n) (y : Fin k' → K) :
    embeddedSubfieldVector (K := K) (F := F) (flatInternalLineDir (K := K) (F := F) s y) =
      s.directionVector (fun i => algebraMap K F (y i)) := by
  ext j
  simp only [embeddedSubfieldVector, flatInternalLineDir, SubfieldAffineFlat.directionVector,
    subfieldCoordinateCombination, map_sum, map_mul]

omit [Fintype K] [Fintype F] [DecidableEq F] in
/-- The internal-line lift `flatInternalLineDir s` vanishes only at `y = 0`. -/
theorem flatInternalLineDir_eq_zero_iff {k' n : ℕ}
    (s : SubfieldAffineFlat K F k' n) (y : Fin k' → K) :
    flatInternalLineDir (K := K) (F := F) s y = 0 ↔ y = 0 := by
  classical
  constructor
  · intro h
    have hemb : embeddedSubfieldVector (K := K) (F := F)
        (flatInternalLineDir (K := K) (F := F) s y) = 0 := by
      rw [h]; simp
    rw [embeddedSubfieldVector_flatInternalLineDir] at hemb
    have hzero :=
      (subfieldCoordinateCombination_algebraMap_coeff_eq_zero_iff
        (K := K) (F := F) (y := s.direction) s.direction_linearIndependent y).mp hemb
    funext i; exact hzero i
  · intro h; subst h
    funext j; simp [flatInternalLineDir]

omit [Fintype K] [Fintype F] [DecidableEq F] in
/-- A nonzero internal direction lifts to a nonzero ambient direction. -/
theorem flatInternalLineDir_ne_zero {k' n : ℕ}
    (s : SubfieldAffineFlat K F k' n) {y : Fin k' → K} (hy : y ≠ 0) :
    flatInternalLineDir (K := K) (F := F) s y ≠ 0 :=
  fun h => hy ((flatInternalLineDir_eq_zero_iff (K := K) (F := F) s y).mp h)

omit [Fintype K] [Fintype F] [DecidableEq F] in
/-- The internal-line lift is injective in `y`, since the flat's directions are linearly
independent over `K`. -/
theorem flatInternalLineDir_injective {k' n : ℕ}
    (s : SubfieldAffineFlat K F k' n) :
    Function.Injective (flatInternalLineDir (K := K) (F := F) s) := by
  intro y₁ y₂ h
  have hsub : flatInternalLineDir (K := K) (F := F) s (y₁ - y₂) = 0 := by
    funext j
    simp only [flatInternalLineDir, Pi.sub_apply, sub_mul, Pi.zero_apply]
    rw [Finset.sum_sub_distrib]
    have heq : (∑ i, y₁ i * s.direction i j) = ∑ i, y₂ i * s.direction i j := congrFun h j
    rw [heq]; ring
  have := (flatInternalLineDir_eq_zero_iff (K := K) (F := F) s (y₁ - y₂)).mp hsub
  exact sub_eq_zero.mp this

/-! ## The affine line through `p` in direction `u` as a `1`-flat -/

omit [Fintype K] [Fintype F] [DecidableEq F] in
/-- A single nonzero `K`-vector is `K`-linearly independent. -/
theorem singleDir_linearIndependent {n : ℕ} {u : Fin n → K} (hu : u ≠ 0) :
    LinearIndependent K (fun _ : Fin 1 => u) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
  have hthis := congrFun hg j
  simp only [Fin.sum_univ_one, Pi.zero_apply] at hthis
  have hgj : g 0 * u j = 0 := by simpa using hthis
  rw [Subsingleton.elim i 0]
  rcases mul_eq_zero.mp hgj with h | h
  · exact h
  · exact absurd h hj

/-- The affine `1`-flat (line) through `p : Fin n → F` in the embedded direction of
`u : Fin n → K` (`u ≠ 0`).  Its carrier is the affine line `{p + t • embed u}`. -/
def lineFlat {n : ℕ} (u : Fin n → K) (hu : u ≠ 0) (p : Fin n → F) :
    SubfieldAffineFlat K F 1 n :=
  SubfieldAffineFlat.ofKIndependent p (fun _ : Fin 1 => u) (singleDir_linearIndependent hu)

omit [Fintype K] [Fintype F] [DecidableEq F] in
@[simp]
theorem lineFlat_base {n : ℕ} (u : Fin n → K) (hu : u ≠ 0) (p : Fin n → F) :
    (lineFlat (K := K) (F := F) u hu p).base = p := rfl

omit [Fintype K] [Fintype F] [DecidableEq F] in
@[simp]
theorem lineFlat_direction {n : ℕ} (u : Fin n → K) (hu : u ≠ 0) (p : Fin n → F)
    (i : Fin 1) :
    (lineFlat (K := K) (F := F) u hu p).direction i = u := rfl

omit [Fintype K] [Fintype F] [DecidableEq F] in
/-- The chart point of the line flat at coordinate `a` is `p + a 0 • embed u`. -/
theorem lineFlat_point {n : ℕ} (u : Fin n → K) (hu : u ≠ 0) (p : Fin n → F) (a : Fin 1 → F) :
    (lineFlat (K := K) (F := F) u hu p).point a =
      p + (fun j => a 0 * algebraMap K F (u j)) := by
  funext j
  simp only [SubfieldAffineFlat.point, SubfieldAffineFlat.directionVector,
    lineFlat, SubfieldAffineFlat.ofKIndependent, subfieldCoordinateCombination,
    Fin.sum_univ_one, Pi.add_apply]

omit [Fintype K] [Fintype F] [DecidableEq F] in
/-- The base point `p` lies on the line. -/
theorem lineFlat_base_mem {n : ℕ} (u : Fin n → K) (hu : u ≠ 0) (p : Fin n → F) :
    p ∈ (lineFlat (K := K) (F := F) u hu p).carrier := by
  simpa using (lineFlat (K := K) (F := F) u hu p).base_mem_carrier

omit [Fintype K] [Fintype F] [DecidableEq F] in
/-- The point `p + embed u` lies on the line. -/
theorem lineFlat_add_embed_mem {n : ℕ} (u : Fin n → K) (hu : u ≠ 0) (p : Fin n → F) :
    p + embeddedSubfieldVector (K := K) (F := F) u ∈
      (lineFlat (K := K) (F := F) u hu p).carrier := by
  refine ⟨fun _ : Fin 1 => (1 : F), ?_⟩
  rw [lineFlat_point]
  congr 1
  funext j
  simp [embeddedSubfieldVector]

omit [Fintype K] [Fintype F] [DecidableEq F] in
/-- The line carrier as the affine `1`-parameter family `t ↦ p + t • embed u`. -/
theorem lineFlat_carrier_eq_range {n : ℕ} (u : Fin n → K) (hu : u ≠ 0) (p : Fin n → F) :
    (lineFlat (K := K) (F := F) u hu p).carrier =
      Set.range (fun t : F => p + subfieldLineMap (K := K) (F := F) n u t) := by
  ext x
  simp only [SubfieldAffineFlat.carrier, Set.mem_range]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a 0, ?_⟩
    rw [lineFlat_point]
    congr 1
  · rintro ⟨t, rfl⟩
    refine ⟨fun _ : Fin 1 => t, ?_⟩
    rw [lineFlat_point]
    congr 1

/-! ## Containment of the line in a flat and realization of `(u, p)` -/

omit [Fintype K] [Fintype F] [DecidableEq F] in
/-- **The fiber-membership equivalence.**  For a represented flat `s` and a nonzero
ambient direction `u`, the affine line `lineFlat u p` is contained in `s.carrier`
exactly when `s` *realizes* `(u, p)`: there is a (necessarily unique) internal
direction `y ≠ 0` lifting to `u` and a (unique) chart base `x` projecting to `p`. -/
theorem lineFlat_carrier_subset_iff {k' n : ℕ}
    (s : SubfieldAffineFlat K F k' n) {u : Fin n → K} (hu : u ≠ 0) (p : Fin n → F) :
    (lineFlat (K := K) (F := F) u hu p).carrier ⊆ s.carrier ↔
      ∃ (y : Fin k' → K) (x : Fin k' → F),
        y ≠ 0 ∧ flatInternalLineDir (K := K) (F := F) s y = u ∧ s.point x = p := by
  classical
  constructor
  · intro hsub
    -- `p ∈ s.carrier`
    have hp : p ∈ s.carrier := hsub (lineFlat_base_mem (K := K) (F := F) u hu p)
    obtain ⟨x, hx⟩ := id hp
    -- `p + embed u ∈ s.carrier`, hence `embed u ∈ s.directionCarrier`
    have hpu : p + embeddedSubfieldVector (K := K) (F := F) u ∈ s.carrier :=
      hsub (lineFlat_add_embed_mem (K := K) (F := F) u hu p)
    have hdiff : embeddedSubfieldVector (K := K) (F := F) u ∈ s.directionCarrier := by
      have := s.sub_mem_directionCarrier_of_mem_carrier hpu hp
      simpa using this
    -- transfer to the subfield direction carrier, extract `y`
    have hsub' : embeddedSubfieldVector (K := K) (F := F) u ∈ s.subfieldDirectionCarrier :=
      (s.embeddedSubfieldVector_mem_directionCarrier_iff u).mp hdiff
    obtain ⟨c, hc⟩ := hsub'
    -- `s.directionVector (algebraMap ∘ c) = embed (flatInternalLineDir s c)`
    have hcomb : embeddedSubfieldVector (K := K) (F := F)
        (flatInternalLineDir (K := K) (F := F) s c) =
        embeddedSubfieldVector (K := K) (F := F) u := by
      rw [embeddedSubfieldVector_flatInternalLineDir]; exact hc
    have hy : flatInternalLineDir (K := K) (F := F) s c = u :=
      embeddedSubfieldVector_injective hcomb
    have hyne : c ≠ 0 := by
      intro h; apply hu
      rw [← hy, h]; funext j; simp [flatInternalLineDir]
    exact ⟨c, x, hyne, hy, hx⟩
  · rintro ⟨y, x, _hyne, hy, hx⟩
    intro z hz
    rw [lineFlat_carrier_eq_range (K := K) (F := F) u hu p] at hz
    obtain ⟨t, rfl⟩ := hz
    -- `p + subfieldLineMap n u t = s.point (x + subfieldLineMap k' y t)`
    refine ⟨x + subfieldLineMap (K := K) (F := F) k' y t, ?_⟩
    rw [flatPoint_add_internalLine (K := K) (F := F) s y x t, hx, hy]

/-! ## Uniqueness of the realization and the fiber cardinality -/

omit [Fintype K] [Fintype F] [DecidableEq F] in
/-- For a fixed flat `s`, the pair `(y, x)` realizing `(u, p)` is unique: `y` is the
unique `flatInternalLineDir`-preimage of `u`, `x` the unique `point`-preimage of `p`. -/
theorem realize_unique {k' n : ℕ}
    (s : SubfieldAffineFlat K F k' n) {u : Fin n → K} {p : Fin n → F}
    {y₁ y₂ : Fin k' → K} {x₁ x₂ : Fin k' → F}
    (h1 : flatInternalLineDir (K := K) (F := F) s y₁ = u ∧ s.point x₁ = p)
    (h2 : flatInternalLineDir (K := K) (F := F) s y₂ = u ∧ s.point x₂ = p) :
    y₁ = y₂ ∧ x₁ = x₂ :=
  ⟨flatInternalLineDir_injective (K := K) (F := F) s (h1.1.trans h2.1.symm),
    s.point_injective (h1.2.trans h2.2.symm)⟩

open scoped Classical in
/-- **The fiber card equals the super-flat count.**  The fiber of the sample map over
a nonzero `(u, p)` is in bijection with the flats `c` whose carrier contains the line
`lineFlat u p`. -/
theorem fiber_card_eq_superflat_card {k' n : ℕ}
    {Flat : Type*} [Fintype Flat]
    (flatOf : Flat → SubfieldAffineFlat K F k' n)
    {u : Fin n → K} (hu : u ≠ 0) (p : Fin n → F) :
    Fintype.card {ω : ({y : Fin k' → K // y ≠ 0} × Flat) × (Fin k' → F) //
        flatInternalLineDir (K := K) (F := F) (flatOf ω.1.2) ω.1.1.1 = u ∧
          (flatOf ω.1.2).point ω.2 = p } =
      Fintype.card {c : Flat // (lineFlat (K := K) (F := F) u hu p).carrier ⊆ (flatOf c).carrier} := by
  classical
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ω => ⟨ω.1.1.2,
        (lineFlat_carrier_subset_iff (K := K) (F := F) (flatOf ω.1.1.2) hu p).mpr
          ⟨ω.1.1.1.1, ω.1.2, ω.1.1.1.2, ω.2.1, ω.2.2⟩⟩
      invFun := fun c =>
        let h := (lineFlat_carrier_subset_iff (K := K) (F := F) (flatOf c.1) hu p).mp c.2
        ⟨((⟨h.choose, h.choose_spec.choose_spec.1⟩, c.1),
            h.choose_spec.choose),
          ⟨h.choose_spec.choose_spec.2.1, h.choose_spec.choose_spec.2.2⟩⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨⟨⟨⟨y, hy⟩, c⟩, x⟩, hyu, hxp⟩
    set hex := (lineFlat_carrier_subset_iff (K := K) (F := F) (flatOf c) hu p).mp
      ((lineFlat_carrier_subset_iff (K := K) (F := F) (flatOf c) hu p).mpr ⟨y, x, hy, hyu, hxp⟩)
      with hhex
    obtain ⟨huniqY, huniqX⟩ :=
      realize_unique (K := K) (F := F) (flatOf c)
        ⟨hex.choose_spec.choose_spec.2.1, hex.choose_spec.choose_spec.2.2⟩ ⟨hyu, hxp⟩
    apply Subtype.ext
    simp only [Prod.mk.injEq, Subtype.mk.injEq, and_true]
    exact ⟨huniqY, huniqX⟩
  · rintro ⟨c, hc⟩
    rfl

/-! ## The general nonzero internal-line marginalization -/

open scoped Classical in
/-- **Nonzero internal-line marginalization (Sections 4 and 5.3).**
Let `flatOf : Flat → SubfieldAffineFlat K F k' n` be a finite nonempty family with a nonzero
internal direction available. If for every nonzero direction `u` and point `p` exactly `N`
flats of the family contain the line `lineFlat u p` (hypothesis `hcover`, the super-flat count
of Proposition 4.4 for `1`-flats), then for every `g` the average of
`g (flatInternalLineDir (flatOf c) y, (flatOf c).point x)` over `(y ≠ 0, c, x)` equals the
average of `g` over the nonzero-direction ambient subfield lines.

The sample map lands in `{u ≠ 0}` by `flatInternalLineDir_ne_zero`; its fibers all have `N`
elements by `fiber_card_eq_superflat_card`, and `avg_preimage_eq_avg_of_fiber_card_const`
gives the identity. -/
theorem flatInternalLine_nonzeroMarginalizes {k' n : ℕ}
    {Flat : Type*} [Fintype Flat] [Nonempty Flat]
    (flatOf : Flat → SubfieldAffineFlat K F k' n)
    [hyne : Nonempty {y : Fin k' → K // y ≠ 0}]
    (N : ℕ)
    (hcover : ∀ (u : Fin n → K) (hu : u ≠ 0) (p : Fin n → F),
      Fintype.card {c : Flat //
        (lineFlat (K := K) (F := F) u hu p).carrier ⊆ (flatOf c).carrier} = N)
    (g : ((Fin n → K) × (Fin n → F)) → ℝ) :
    Probability.avg (fun s : ({y : Fin k' → K // y ≠ 0} × Flat) × (Fin k' → F) =>
      g (flatInternalLineDir (K := K) (F := F) (flatOf s.1.2) s.1.1.1,
        (flatOf s.1.2).point s.2)) =
      Probability.avg (fun up : {u : Fin n → K // u ≠ 0} × (Fin n → F) => g (up.1.1, up.2)) := by
  classical
  set Point := {u : Fin n → K // u ≠ 0} × (Fin n → F) with hPoint
  -- The sample map into the nonzero-direction ambient lines.
  set sample : (({y : Fin k' → K // y ≠ 0} × Flat) × (Fin k' → F)) → Point :=
    fun s => (⟨flatInternalLineDir (K := K) (F := F) (flatOf s.1.2) s.1.1.1,
        flatInternalLineDir_ne_zero (K := K) (F := F) (flatOf s.1.2) s.1.1.2⟩,
      (flatOf s.1.2).point s.2) with hsample
  -- Every fiber has `N` elements.
  have hfiber : ∀ point : Point, Fintype.card {ω // sample ω = point} = N := by
    intro point
    obtain ⟨⟨u, hu⟩, p⟩ := point
    have hcongr : Fintype.card {ω // sample ω = (⟨u, hu⟩, p)} =
        Fintype.card {ω : (({y : Fin k' → K // y ≠ 0} × Flat) × (Fin k' → F)) //
          flatInternalLineDir (K := K) (F := F) (flatOf ω.1.2) ω.1.1.1 = u ∧
            (flatOf ω.1.2).point ω.2 = p } := by
      refine Fintype.card_congr (Equiv.subtypeEquivRight (fun ω => ?_))
      rw [hsample]
      rw [Prod.ext_iff, Subtype.ext_iff]
    rw [hcongr, fiber_card_eq_superflat_card (K := K) (F := F) flatOf hu p]
    exact hcover u hu p
  -- positivity of `N`: the source domain is nonempty, so some fiber is nonempty.
  obtain ⟨y₀, hy₀⟩ := hyne
  obtain ⟨c₀⟩ := (inferInstance : Nonempty Flat)
  have hN : 0 < N := by
    have hmem : sample ((⟨y₀, hy₀⟩, c₀), 0) = sample ((⟨y₀, hy₀⟩, c₀), 0) := rfl
    have : Nonempty {ω // sample ω = sample ((⟨y₀, hy₀⟩, c₀), 0)} := ⟨⟨_, hmem⟩⟩
    rw [← hfiber (sample ((⟨y₀, hy₀⟩, c₀), 0))]
    exact Fintype.card_pos_iff.mpr this
  have : ∀ point : Point, Nonempty {ω // sample ω = point} := by
    intro point
    rw [← Fintype.card_pos_iff, hfiber point]; exact hN
  -- Constant-fiber Fubini identity.
  have : Nonempty Point := ⟨sample ((⟨y₀, hy₀⟩, c₀), 0)⟩
  have := avg_preimage_eq_avg_of_fiber_card_const (Ω := (({y : Fin k' → K // y ≠ 0} × Flat) ×
      (Fin k' → F))) (Point := Point) sample N hfiber
    (fun up : Point => g (up.1.1, up.2))
  simpa [hsample] using this

end

end
end PCP.MRLowDegree
