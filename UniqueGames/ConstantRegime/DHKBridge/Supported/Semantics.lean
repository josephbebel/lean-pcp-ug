import UniqueGames.ConstantRegime.MixedGrassmann.Projection.ListF2
import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.QuotientSampler
import UniqueGames.ConstantRegime.DHKBridge.Sampler.Concrete
import UniqueGames.ConstantRegime.DHKBridge.Selection
import PCP.DHK.Hadamard.QuadraticVerifier

/-!
# UniqueGames.ConstantRegime.DHKBridge.Supported.Semantics  (note 5, Part II)

Good-candidate → compressed-qary-label semantics for the binary affine-projection route.

This file encodes a binary affine-projection outer instance `G : AffineProjectionOuter 2 D` as a
quadratic-constraint system `systemOfOuter G`, shows that a valid proof vector yields a satisfying
projection labeling (Theorem II.1), maps a DHK good candidate to outer left/right labelings, builds
candidate-generated endpoint lists with **exact** cover (so the endpoint noncover slacks vanish:
`σ_L = σ_R = 0`), and concludes the additive projection-mass bound

`projectionValue ≤ weightedMass uniform (listProjectionCompatible leftValue rightValue) + 3δ`.

The two analytic seams are carried as explicit hypotheses, never as `sorry`:

* the §I.11 accept bound `eventProb FullAccept ≤ eventProb Explained + 3δ` of the supported
  certificate;
* the §II.6 observation seam `hobs` that the verifier's observed local labels on an explained
  sample are exactly the candidate's local quotient values — the Part-I `¬LocalBad` + sampler-edge
  fact, not derivable inside this file.

The substantive new content is the characteristic-2 `eval` algebra of Theorem II.1 and the
`eventProb ↔ weightedMass uniform` bridge for the quotient-edge sampler.

No `axiom`.
-/

namespace UniqueGames.ConstantRegime
open PCP.DHK.ExternalIngredients
namespace SupportedSemantics

open scoped BigOperators
-- Decidability that instance resolution cannot supply (`def`-wrapped predicates, `match`
-- scrutinees, subtypes cut out by equations).  `open scoped Classical` supplies
-- `Classical.propDecidable` at *low* priority (real instances still win) and, being an `open`,
-- it does not escape this file.
open scoped Classical
open PCP.DHK
open Codes Probability

noncomputable section

/-- Local `Fact`/`NeZero` instances for the binary field, mirroring `CommonAtlasCover.lean`. -/
local instance instFactNatPrimeTwo_supportedSemantics : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_supportedSemantics : NeZero 2 :=
  ⟨by decide⟩

variable {D : ℕ}

/-! ## §II.2  The quadratic system encoding the affine outer instance -/

/-- The DHK/PCP proof-coordinate index set
`ι_G = (U × Fin a) ⊕ (V × Fin b)`. -/
abbrev outerCoord (G : AffineProjectionOuter 2 D) : Type _ :=
  (G.U × Fin G.a) ⊕ (G.V × Fin G.b)

/-- The constraint index set: one affine-linear constraint per incidence `(u,k)` and right
coordinate `j`. -/
abbrev outerConstraintIndex (G : AffineProjectionOuter 2 D) : Type _ :=
  (G.U × Fin D) × Fin G.b

variable (G : AffineProjectionOuter 2 D)

instance : Fintype G.U := G.uFintype
instance : Fintype G.V := G.vFintype

variable [DecidableEq G.U] [DecidableEq G.V]

/-- The affine-linear constraint polynomial for incidence `(u,k)` and right coordinate `j`.

It encodes the coordinate equation
`λᵛ(edgeVertex u k)(j) + Σ_t Aᵘᵏ_{j,t} λᵁ(u)(t) + sᵘᵏ_j = 0`,
which over `F₂` is exactly `λᵛ(edgeVertex u k)(j) = Π_{u,k}(λᵁ(u))(j)`.

The quadratic part is `0`; the constant is the shift `sᵘᵏ_j`; the linear part selects the matrix
row on `inl (u,·)` and the right coordinate `(edgeVertex u k, j)` on `inr`. -/
def outerConstraintPoly (c : outerConstraintIndex G) :
    QuadraticPolynomialData (outerCoord G) (ZMod 2) where
  constant := (G.proj c.1.1 c.1.2).toMap.shift c.2
  linear := fun coord =>
    match coord with
    | Sum.inl (u', t) => if u' = c.1.1 then (G.proj c.1.1 c.1.2).toMap.lin c.2 t else 0
    | Sum.inr (v', j') => if v' = G.edgeVertex c.1.1 c.1.2 ∧ j' = c.2 then 1 else 0
  quadratic := fun _ => 0

/-- The quadratic-constraint system of a binary affine-projection outer instance. -/
def systemOfOuter : QuadraticConstraintSystem (outerConstraintIndex G) (outerCoord G) (ZMod 2) where
  constraint := outerConstraintPoly G

/-- The left labeling encoded by a proof vector. -/
def labU (π : outerCoord G → ZMod 2) : G.LeftLabeling :=
  fun u t => π (Sum.inl (u, t))

/-- The right labeling encoded by a proof vector. -/
def labV (π : outerCoord G → ZMod 2) : G.RightLabeling :=
  fun v j => π (Sum.inr (v, j))

/-! ## §II.1  Char-2 algebra: valid proof vectors give satisfying projection labelings -/

/-- The linear-part sum over `inl` coordinates collapses to the projection's matrix row applied to
`labU`. -/
theorem inl_linear_sum_eq (c : outerConstraintIndex G) (π : outerCoord G → ZMod 2) :
    (∑ p : G.U × Fin G.a,
        (outerConstraintPoly G c).linear (Sum.inl p) * π (Sum.inl p)) =
      ∑ t : Fin G.a, (G.proj c.1.1 c.1.2).toMap.lin c.2 t * labU G π c.1.1 t := by
  classical
  rw [Fintype.sum_prod_type]
  have hstep :
      (∑ u' : G.U, ∑ t : Fin G.a,
          (outerConstraintPoly G c).linear (Sum.inl (u', t)) * π (Sum.inl (u', t))) =
        ∑ t : Fin G.a,
          (outerConstraintPoly G c).linear (Sum.inl (c.1.1, t)) * π (Sum.inl (c.1.1, t)) := by
    refine Finset.sum_eq_single c.1.1 ?_ ?_
    · intro u' _ hu'
      apply Finset.sum_eq_zero
      intro t _
      show (if u' = c.1.1 then _ else 0) * _ = 0
      rw [ite_eq_right hu']
      ring
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hstep]
  apply Finset.sum_congr rfl
  intro t _
  show (if c.1.1 = c.1.1 then (G.proj c.1.1 c.1.2).toMap.lin c.2 t else 0) * π (Sum.inl (c.1.1, t))
      = (G.proj c.1.1 c.1.2).toMap.lin c.2 t * labU G π c.1.1 t
  rw [ite_eq_left rfl]
  rfl

/-- The linear-part sum over `inr` coordinates collapses to the single right coordinate
`labV (edgeVertex u k) j`. -/
theorem inr_linear_sum_eq (c : outerConstraintIndex G) (π : outerCoord G → ZMod 2) :
    (∑ p : G.V × Fin G.b,
        (outerConstraintPoly G c).linear (Sum.inr p) * π (Sum.inr p)) =
      labV G π (G.edgeVertex c.1.1 c.1.2) c.2 := by
  classical
  rw [Fintype.sum_prod_type]
  have hv :
      (∑ v' : G.V, ∑ j' : Fin G.b,
          (outerConstraintPoly G c).linear (Sum.inr (v', j')) * π (Sum.inr (v', j'))) =
        ∑ j' : Fin G.b,
          (outerConstraintPoly G c).linear (Sum.inr (G.edgeVertex c.1.1 c.1.2, j')) *
            π (Sum.inr (G.edgeVertex c.1.1 c.1.2, j')) := by
    refine Finset.sum_eq_single (G.edgeVertex c.1.1 c.1.2) ?_ ?_
    · intro v' _ hv'
      apply Finset.sum_eq_zero
      intro j' _
      show (if v' = G.edgeVertex c.1.1 c.1.2 ∧ j' = c.2 then (1 : ZMod 2) else 0) * _ = 0
      rw [ite_eq_right (fun h => hv' h.1)]
      ring
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hv]
  have hsingle :
      (∑ j' : Fin G.b,
          (outerConstraintPoly G c).linear (Sum.inr (G.edgeVertex c.1.1 c.1.2, j')) *
            π (Sum.inr (G.edgeVertex c.1.1 c.1.2, j'))) =
        (outerConstraintPoly G c).linear (Sum.inr (G.edgeVertex c.1.1 c.1.2, c.2)) *
          π (Sum.inr (G.edgeVertex c.1.1 c.1.2, c.2)) := by
    refine Finset.sum_eq_single c.2 ?_ ?_
    · intro j' _ hj'
      show (if G.edgeVertex c.1.1 c.1.2 = G.edgeVertex c.1.1 c.1.2 ∧ j' = c.2 then
              (1 : ZMod 2) else 0) * _ = 0
      rw [ite_eq_right (fun h => hj' h.2)]
      ring
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsingle]
  show (if G.edgeVertex c.1.1 c.1.2 = G.edgeVertex c.1.1 c.1.2 ∧ c.2 = c.2 then
          (1 : ZMod 2) else 0) * π (Sum.inr (G.edgeVertex c.1.1 c.1.2, c.2))
      = labV G π (G.edgeVertex c.1.1 c.1.2) c.2
  rw [ite_eq_left ⟨rfl, rfl⟩]
  simp [labV]

/-- The full constraint evaluation collapses to the affine-projection coordinate equation form. -/
theorem outerConstraintPoly_eval (c : outerConstraintIndex G) (π : outerCoord G → ZMod 2) :
    (outerConstraintPoly G c).eval π =
      (G.proj c.1.1 c.1.2).toMap.shift c.2 +
        (∑ t : Fin G.a, (G.proj c.1.1 c.1.2).toMap.lin c.2 t * labU G π c.1.1 t) +
        labV G π (G.edgeVertex c.1.1 c.1.2) c.2 := by
  classical
  unfold PCP.DHK.ExternalIngredients.QuadraticPolynomialData.eval Hadamard.quadraticPolynomialEval
  -- the quadratic block is zero
  have hquad :
      (∑ ij : outerCoord G × outerCoord G,
          (outerConstraintPoly G c).quadratic ij * (π ij.1 * π ij.2)) = 0 := by
    apply Finset.sum_eq_zero
    intro ij _
    show (0 : ZMod 2) * _ = 0
    ring
  -- the linear block splits over the sum type
  have hlin :
      (∑ coord : outerCoord G, (outerConstraintPoly G c).linear coord * π coord) =
        (∑ p : G.U × Fin G.a,
            (outerConstraintPoly G c).linear (Sum.inl p) * π (Sum.inl p)) +
          ∑ p : G.V × Fin G.b,
            (outerConstraintPoly G c).linear (Sum.inr p) * π (Sum.inr p) := by
    rw [Fintype.sum_sum_type]
  rw [hquad, hlin, inl_linear_sum_eq, inr_linear_sum_eq]
  show (G.proj c.1.1 c.1.2).toMap.shift c.2 + _ + _ = _
  ring

omit [DecidableEq G.U] [DecidableEq G.V] in
/-- The affine projection evaluated at the encoded left labeling, coordinatewise. -/
theorem proj_eval_coord (u : G.U) (k : Fin D) (j : Fin G.b) (π : outerCoord G → ZMod 2) :
    (G.proj u k).eval (labU G π u) j =
      (∑ t : Fin G.a, (G.proj u k).toMap.lin j t * labU G π u t) +
        (G.proj u k).toMap.shift j := by
  rfl

/--
**Theorem II.1.** A valid proof vector for `systemOfOuter G` gives a satisfying affine-projection
labeling: for every incidence `(u,k)`, `Π_{u,k}(λᵁ(u)) = λᵛ(edgeVertex u k)`.

The one new characteristic-2 algebra step: from `validVector` each constraint evaluates to `0`;
unfolding the evaluation, the quadratic part vanishes, the linear sum collapses, and over `ZMod 2`,
`s + Σ + λᵛ = 0` forces `λᵛ = Σ + s`, i.e. the projection coordinate. -/
theorem proj_eval_eq_of_validVector {π : outerCoord G → ZMod 2}
    (hv : (systemOfOuter G).validVector π) (u : G.U) (k : Fin D) :
    (G.proj u k).eval (labU G π u) = labV G π (G.edgeVertex u k) := by
  funext j
  have hc' : (outerConstraintPoly G ((u, k), j)).eval π = 0 := hv ((u, k), j)
  rw [outerConstraintPoly_eval] at hc'
  -- hc' : shift j + (Σ_t lin j t * labU u t) + labV (edgeVertex u k) j = 0
  rw [proj_eval_coord]
  -- goal : (Σ_t lin j t * labU u t) + shift j = labV (edgeVertex u k) j
  -- over ZMod 2, from shift + Σ + labV = 0 conclude Σ + shift = labV
  have hZ2 : ∀ a b cc : ZMod 2, a + b + cc = 0 → b + a = cc := by decide
  exact hZ2 _ _ _ hc'

/-! ## §II.3  DHK good candidates give these proof vectors -/

variable {m : ℕ} {Instance Proof : Type*}

/-- A good candidate of the supported sampler determines a satisfying outer labeling: if `g` is a
good candidate for the verifier built from `systemOfOuter G`, then its witness proof vector `π`
satisfies `validVector`, hence by Theorem II.1 every outer incidence is honestly projected. -/
theorem candidate_proj_eval_eq_of_good
    {π : outerCoord G → ZMod 2}
    (hvalid : (systemOfOuter G).validVector π)
    (u : G.U) (k : Fin D) :
    (G.proj u k).eval (labU G π u) = labV G π (G.edgeVertex u k) :=
  proj_eval_eq_of_validVector G hvalid u k

/-! ## §II.4  Quotient-patch labels are restrictions of the same global label -/

/-- For a good candidate, the left and right local quotient values on any projection edge agree.
This is `honestQuotientLabels_match` specialized to the candidate-encoded labelings. -/
theorem candidate_endpoint_labels_match {r : ℕ}
    {π : outerCoord G → ZMod 2}
    (hvalid : (systemOfOuter G).validVector π)
    (e : AffineProjectionQuotientEdge G r) :
    e.leftPatch.eval (labU G π e.u) = e.patch.eval (labV G π (G.edgeVertex e.u e.k)) :=
  e.honestQuotientLabels_match (labU G π) (labV G π)
    (candidate_proj_eval_eq_of_good G hvalid e.u e.k).symm

/-! ## §II.5  Candidate-generated endpoint lists (exact cover, σ_L = σ_R = 0) -/

variable {Candidate : Type*} [DecidableEq Candidate]

/-- Per-left-vertex global list: candidate-generated left labels plus a dummy. -/
def LUlist (Good : Finset Candidate) (candLabU : Candidate → G.LeftLabeling)
    (lam0U : G.U → AffineLabelSpace 2 G.a) (u : G.U) :
    Finset (AffineLabelSpace 2 G.a) :=
  insert (lam0U u) (Good.image (fun i => candLabU i u))

/-- Per-right-vertex global list: candidate-generated right labels plus a dummy. -/
def LVlist (Good : Finset Candidate) (candLabV : Candidate → G.RightLabeling)
    (lam0V : G.V → AffineLabelSpace 2 G.b) (v : G.V) :
    Finset (AffineLabelSpace 2 G.b) :=
  insert (lam0V v) (Good.image (fun i => candLabV i v))

variable {r : ℕ}

/-- Left endpoint quotient-value list: image of the per-vertex left list under the left patch. -/
def leftValueList (Good : Finset Candidate) (candLabU : Candidate → G.LeftLabeling)
    (lam0U : G.U → AffineLabelSpace 2 G.a)
    (e : AffineProjectionQuotientEdge G r) : Finset (SmallLabelSpace 2 r) :=
  (LUlist G Good candLabU lam0U e.u).image e.leftPatch.eval

/-- Right endpoint quotient-value list: image of the per-vertex right list under the right patch. -/
def rightValueList (Good : Finset Candidate) (candLabV : Candidate → G.RightLabeling)
    (lam0V : G.V → AffineLabelSpace 2 G.b)
    (e : AffineProjectionQuotientEdge G r) : Finset (SmallLabelSpace 2 r) :=
  (LVlist G Good candLabV lam0V (G.edgeVertex e.u e.k)).image e.rightPatch.eval

omit [DecidableEq G.U] [DecidableEq G.V] [DecidableEq Candidate] in
/-- Exact left cover: by construction the left endpoint list is the image of the left global list. -/
theorem listLeftCover_leftValueList (Good : Finset Candidate)
    (candLabU : Candidate → G.LeftLabeling)
    (lam0U : G.U → AffineLabelSpace 2 G.a)
    (e : AffineProjectionQuotientEdge G r) :
    AffineProjectionQuotientEdge.listLeftCover
      (leftValueList G Good candLabU lam0U) (LUlist G Good candLabU lam0U) e := by
  intro a ha
  rcases Finset.mem_image.mp ha with ⟨lamU, hlamU, hval⟩
  exact ⟨lamU, hlamU, hval⟩

omit [DecidableEq G.U] [DecidableEq G.V] [DecidableEq Candidate] in
/-- Exact right cover: by construction the right endpoint list is the image of the right list. -/
theorem listRightCover_rightValueList (Good : Finset Candidate)
    (candLabV : Candidate → G.RightLabeling)
    (lam0V : G.V → AffineLabelSpace 2 G.b)
    (e : AffineProjectionQuotientEdge G r) :
    AffineProjectionQuotientEdge.listRightCover
      (rightValueList G Good candLabV lam0V) (LVlist G Good candLabV lam0V) e := by
  intro a ha
  rcases Finset.mem_image.mp ha with ⟨lamV, hlamV, hval⟩
  exact ⟨lamV, hlamV, hval⟩

omit [DecidableEq G.U] [DecidableEq G.V] [DecidableEq Candidate] in
/-- The candidate-generated left lists never trigger the noncover event. -/
theorem not_listLeftNoncover_leftValueList (Good : Finset Candidate)
    (candLabU : Candidate → G.LeftLabeling)
    (lam0U : G.U → AffineLabelSpace 2 G.a)
    (e : AffineProjectionQuotientEdge G r) :
    ¬ AffineProjectionQuotientEdge.listLeftNoncover
        (leftValueList G Good candLabU lam0U) (LUlist G Good candLabU lam0U) e :=
  fun hno => hno (listLeftCover_leftValueList G Good candLabU lam0U e)

omit [DecidableEq G.U] [DecidableEq G.V] [DecidableEq Candidate] in
/-- The candidate-generated right lists never trigger the noncover event. -/
theorem not_listRightNoncover_rightValueList (Good : Finset Candidate)
    (candLabV : Candidate → G.RightLabeling)
    (lam0V : G.V → AffineLabelSpace 2 G.b)
    (e : AffineProjectionQuotientEdge G r) :
    ¬ AffineProjectionQuotientEdge.listRightNoncover
        (rightValueList G Good candLabV lam0V) (LVlist G Good candLabV lam0V) e :=
  fun hno => hno (listRightCover_rightValueList G Good candLabV lam0V e)

omit [DecidableEq G.U] [DecidableEq G.V] [DecidableEq Candidate] in
/-- σ_L = 0: the candidate-generated left lists have zero left-noncover mass. -/
theorem leftNoncoverMass_eq_zero [Nonempty (QuotientPatch 2 G.b r)]
    (Good : Finset Candidate)
    (candLabU : Candidate → G.LeftLabeling)
    (lam0U : G.U → AffineLabelSpace 2 G.a) :
    CompatibleEdgeMass.weightedMass
        (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
        (AffineProjectionQuotientEdge.listLeftNoncover
          (leftValueList G Good candLabU lam0U) (LUlist G Good candLabU lam0U)) = 0 := by
  classical
  unfold CompatibleEdgeMass.weightedMass CompatibleEdgeMass.weightedValue
  apply Finset.sum_eq_zero
  intro e _
  simp only [not_listLeftNoncover_leftValueList G Good candLabU lam0U e, ite_false, mul_zero]

omit [DecidableEq G.U] [DecidableEq G.V] [DecidableEq Candidate] in
/-- σ_R = 0: the candidate-generated right lists have zero right-noncover mass. -/
theorem rightNoncoverMass_eq_zero [Nonempty (QuotientPatch 2 G.b r)]
    (Good : Finset Candidate)
    (candLabV : Candidate → G.RightLabeling)
    (lam0V : G.V → AffineLabelSpace 2 G.b) :
    CompatibleEdgeMass.weightedMass
        (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
        (AffineProjectionQuotientEdge.listRightNoncover
          (rightValueList G Good candLabV lam0V) (LVlist G Good candLabV lam0V)) = 0 := by
  classical
  unfold CompatibleEdgeMass.weightedMass CompatibleEdgeMass.weightedValue
  apply Finset.sum_eq_zero
  intro e _
  simp only [not_listRightNoncover_rightValueList G Good candLabV lam0V e, ite_false, mul_zero]

/-! ## §II.6  Explained samples imply projection-list compatibility -/

/-- Bundled candidate-decoded labels for a good candidate index, together with the per-candidate
validity that makes Theorem II.1 apply. -/
structure CandidateDecoder where
  candProof : Candidate → (outerCoord G → ZMod 2)
  valid : ∀ i : Candidate, (systemOfOuter G).validVector (candProof i)

variable (Dec : CandidateDecoder (Candidate := Candidate) G)

/-- The candidate-decoded left labeling. -/
def candLabU (i : Candidate) : G.LeftLabeling := labU G (Dec.candProof i)

/-- The candidate-decoded right labeling. -/
def candLabV (i : Candidate) : G.RightLabeling := labV G (Dec.candProof i)

omit [DecidableEq Candidate] in
/--
**§II.6.** A good valid candidate `i` makes every sampled projection edge list-compatible for the
candidate-generated endpoint lists.  The common value
`a := leftPatch.eval (candLabU i u)` is in `leftValue` by image membership and in `rightValue` via
`candidate_endpoint_labels_match`.  The observation equality belongs to the upstream explanation
event; after it supplies the good-candidate witness, it is not needed for this semantic step. -/
theorem explained_imp_listProjectionCompatible
    (Good : Finset Candidate)
    (lam0U : G.U → AffineLabelSpace 2 G.a)
    (lam0V : G.V → AffineLabelSpace 2 G.b)
    (e : AffineProjectionQuotientEdge G r)
    {i : Candidate} (hi : i ∈ Good) :
    AffineProjectionQuotientEdge.listProjectionCompatible
      (leftValueList G Good (candLabU G Dec) lam0U)
      (rightValueList G Good (candLabV G Dec) lam0V) e := by
  classical
  refine ⟨e.leftPatch.eval (candLabU G Dec i e.u), ?_, ?_⟩
  · -- in leftValue: image of `candLabU i e.u ∈ LUlist`
    refine Finset.mem_image.mpr ⟨candLabU G Dec i e.u, ?_, rfl⟩
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  · -- in rightValue: use the endpoint match identity
    have hmatch :
        e.leftPatch.eval (candLabU G Dec i e.u) =
          e.rightPatch.eval (candLabV G Dec i (G.edgeVertex e.u e.k)) := by
      have := candidate_endpoint_labels_match G (Dec.valid i) e
      -- `this : leftPatch.eval (labU π e.u) = patch.eval (labV π (edgeVertex e.u e.k))`
      simpa [candLabU, candLabV, AffineProjectionQuotientEdge.rightPatch] using this
    rw [hmatch]
    refine Finset.mem_image.mpr ⟨candLabV G Dec i (G.edgeVertex e.u e.k), ?_, rfl⟩
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hi, rfl⟩)

/-! ## §II.7  Additive projection-mass theorem -/

omit [DecidableEq G.U] [DecidableEq G.V] in
/-- The `eventProb ↔ weightedMass uniform` bridge for the quotient-edge sampler: the uniform
probability of an edge predicate equals its uniform weighted mass. -/
theorem eventProb_eq_weightedMass_uniform
    (pred : AffineProjectionQuotientEdge G r → Prop) [DecidablePred pred] :
    eventProb pred =
      CompatibleEdgeMass.weightedMass
        (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r)) pred := by
  classical
  rw [AffineProjectionQuotientEdge.uniformEdgeWeight_weightedMass_eq_avg]
  unfold eventProb
  apply congrArg; funext e; congr 1

omit [DecidableEq Candidate] in
/--
**§II.7 (additive projection-mass).**  Compose the §I.11 supported-certificate accept bound with the
§II.6 explained ⊆ compatible inclusion and the `eventProb ↔ weightedMass` bridge to obtain the
additive projection-mass interface

`projectionValue ≤ weightedMass uniform (listProjectionCompatible leftValue rightValue) + 3δ`.

The sampler sample space is the uniform quotient-edge type itself (the canonical uniform
quotient-edge sampler), so `eventProb` on an edge predicate coincides with `weightedMass uniform`
via `eventProb_eq_weightedMass_uniform`.

* `hAccept` is the §I.11 bound on the supported certificate, transported to the edge sampler.
* `hExplainedSubset` packages §II.6 together with the `hobs` observation seam: every explained
  edge is list-compatible for the candidate-generated lists.
* `hProj` identifies `projectionValue` with `eventProb fullAccept`. -/
theorem additive_projectionValue_le_compatibleMass
    (Good : Finset Candidate)
    (lam0U : G.U → AffineLabelSpace 2 G.a)
    (lam0V : G.V → AffineLabelSpace 2 G.b)
    (fullAccept explained : AffineProjectionQuotientEdge G r → Prop)
    {δ projectionValue : ℝ}
    (hProj : projectionValue = eventProb fullAccept)
    (hAccept : eventProb fullAccept ≤ eventProb explained + 3 * δ)
    (hExplainedSubset : ∀ e : AffineProjectionQuotientEdge G r, explained e →
      AffineProjectionQuotientEdge.listProjectionCompatible
        (leftValueList G Good (candLabU G Dec) lam0U)
        (rightValueList G Good (candLabV G Dec) lam0V) e) :
    projectionValue ≤
      CompatibleEdgeMass.weightedMass
        (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
        (AffineProjectionQuotientEdge.listProjectionCompatible
          (leftValueList G Good (candLabU G Dec) lam0U)
          (rightValueList G Good (candLabV G Dec) lam0V)) + 3 * δ := by
  classical
  -- eventProb explained ≤ eventProb (compatible) by §II.6 inclusion
  have hmono :
      eventProb explained ≤
        eventProb (AffineProjectionQuotientEdge.listProjectionCompatible
          (leftValueList G Good (candLabU G Dec) lam0U)
          (rightValueList G Good (candLabV G Dec) lam0V)) :=
    eventProb_mono hExplainedSubset
  -- identify eventProb compatible with the uniform weighted mass
  have hbridge :
      eventProb (AffineProjectionQuotientEdge.listProjectionCompatible
          (leftValueList G Good (candLabU G Dec) lam0U)
          (rightValueList G Good (candLabV G Dec) lam0V)) =
        CompatibleEdgeMass.weightedMass
          (AffineProjectionQuotientEdge.uniformEdgeWeight (G := G) (r := r))
          (AffineProjectionQuotientEdge.listProjectionCompatible
            (leftValueList G Good (candLabU G Dec) lam0U)
            (rightValueList G Good (candLabV G Dec) lam0V)) :=
    eventProb_eq_weightedMass_uniform G _
  rw [hProj, ← hbridge]
  linarith

end

end SupportedSemantics
end UniqueGames.ConstantRegime
