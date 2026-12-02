import Grassmann.Affine.Flat.QuotientCounts
import Games.Projection.Edge.SplitView

/-!
# The affine line-plane incidence projection game

This file realizes the line-plane test as an edge-sampled projection game. A question is an
incident pair of a one-dimensional subspace `L` and a two-dimensional subspace `P` of `V`, the
answers are points of the quotients `V ⧸ L` and `V ⧸ P`, and the projection is the canonical map
`V ⧸ L → V ⧸ P`. Since the quotient depends on the question, fixed reference quotients serve as
the two global answer alphabets and each question quotient is relabeled by a noncomputable linear
equivalence. The game is `|K|`-to-one and has perfect completeness.
-/

namespace Grassmann.BilinearForms

open scoped BigOperators

noncomputable section

namespace AffineLinePlaneGame

open Grassmann.Affine Probability Games

variable {K V : Type*}
variable [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
variable [FiniteDimensional K V]

/-- One-dimensional linear subspaces of `V`. -/
abbrev Line := LinFlat K V 1

/-- Two-dimensional linear subspaces of `V`. -/
abbrev Plane := LinFlat K V 2

/-- An incident linear line-plane pair. -/
def Incidence :=
  {HP : Line (K := K) (V := V) × Plane (K := K) (V := V) //
    HP.1.carrier ≤ HP.2.carrier}

noncomputable instance : Fintype (Incidence (K := K) (V := V)) := by
  classical
  unfold Incidence
  infer_instance

/-- One concrete incident pair supplies fixed answer alphabets and proves that
the incidence sampler is nonempty. -/
structure Frame where
  line : Line (K := K) (V := V)
  plane : Plane (K := K) (V := V)
  line_le_plane : line.carrier ≤ plane.carrier

omit [Fintype K] [Fintype V] in
/-- Quotients by subspaces of the same dimension have equal finrank. -/
theorem quotient_finrank_eq {d : ℕ}
    (W W₀ : LinFlat K V d) :
    Module.finrank K (V ⧸ W.carrier) =
      Module.finrank K (V ⧸ W₀.carrier) := by
  have hW := W.carrier.finrank_quotient_add_finrank
  have hW₀ := W₀.carrier.finrank_quotient_add_finrank
  rw [W.finrank_eq] at hW
  rw [W₀.finrank_eq] at hW₀
  omega

/-- Relabel a question-dependent quotient by a fixed reference quotient of the
same codimension. -/
def quotientRelabel {d : ℕ} (W W₀ : LinFlat K V d) :
    (V ⧸ W.carrier) ≃ₗ[K] (V ⧸ W₀.carrier) :=
  LinearEquiv.ofFinrankEq _ _ (quotient_finrank_eq W W₀)

/-- The canonical quotient map from a line quotient to the quotient by an
incident plane. -/
def incidenceQuotientMap (I : Incidence (K := K) (V := V)) :
    (V ⧸ I.1.1.carrier) →ₗ[K] (V ⧸ I.1.2.carrier) :=
  I.1.1.carrier.mapQ I.1.2.carrier LinearMap.id (by
    intro x hx
    simpa using I.2 hx)

omit [Fintype K] [Fintype V] [FiniteDimensional K V] in
@[simp]
theorem incidenceQuotientMap_mk
    (I : Incidence (K := K) (V := V)) (x : V) :
    incidenceQuotientMap I (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk x := by
  rfl

omit [Fintype K] [Fintype V] [FiniteDimensional K V] in
/-- The quotient map associated with an incidence is onto. -/
theorem incidenceQuotientMap_surjective
    (I : Incidence (K := K) (V := V)) :
    Function.Surjective (incidenceQuotientMap I) := by
  intro y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I.1.2.carrier y
  exact ⟨Submodule.Quotient.mk x, incidenceQuotientMap_mk I x⟩

omit [Fintype K] [Fintype V] in
/-- The kernel of the line-to-plane quotient map is one-dimensional. -/
theorem incidenceQuotientMap_ker_finrank
    (I : Incidence (K := K) (V := V)) :
    Module.finrank K (incidenceQuotientMap I).ker = 1 := by
  have hrange : (incidenceQuotientMap I).range = ⊤ :=
    LinearMap.range_eq_top.mpr (incidenceQuotientMap_surjective I)
  have hrank := LinearMap.finrank_range_add_finrank_ker (incidenceQuotientMap I)
  have hline := I.1.1.carrier.finrank_quotient_add_finrank
  have hplane := I.1.2.carrier.finrank_quotient_add_finrank
  rw [hrange] at hrank
  rw [finrank_top] at hrank
  rw [I.1.1.finrank_eq] at hline
  rw [I.1.2.finrank_eq] at hplane
  omega

/-- A nonempty fiber of a linear map is an affine copy of its kernel. -/
def linearMapFiberEquivKer
    {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N]
    (f : M →ₗ[K] N) (y : N) (x₀ : M) (hx₀ : f x₀ = y) :
    {x : M // f x = y} ≃ f.ker where
  toFun x := ⟨x.1 - x₀, by simp [x.2, hx₀]⟩
  invFun k := ⟨x₀ + k.1, by simp [hx₀]⟩
  left_inv x := by
    apply Subtype.ext
    simp
  right_inv k := by
    apply Subtype.ext
    simp

/-- One fiber of the canonical line-to-plane quotient map. -/
noncomputable def incidenceQuotientFiberFinset
    (I : Incidence (K := K) (V := V))
    (y : V ⧸ I.1.2.carrier) : Finset (V ⧸ I.1.1.carrier) := by
  classical
  exact Finset.univ.filter fun x => incidenceQuotientMap I x = y

/-- Membership in the explicit quotient fiber is the corresponding equality
subtype. -/
noncomputable def incidenceQuotientFiberSubtypeEquiv
    (I : Incidence (K := K) (V := V))
    (y : V ⧸ I.1.2.carrier) :
    ↥(incidenceQuotientFiberFinset I y) ≃
      {x : V ⧸ I.1.1.carrier // incidenceQuotientMap I x = y} := by
  classical
  exact
    { toFun := fun x => ⟨x.1, by
        have hx := x.2
        change x.1 ∈ Finset.univ.filter
          (fun q => incidenceQuotientMap I q = y) at hx
        exact (Finset.mem_filter.mp hx).2⟩
      invFun := fun x => ⟨x.1, by
        change x.1 ∈ Finset.univ.filter fun q => incidenceQuotientMap I q = y
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Every line-to-plane quotient fiber has cardinality equal to the field. -/
theorem incidenceQuotientMap_fiber_card
    (I : Incidence (K := K) (V := V))
    (y : V ⧸ I.1.2.carrier) :
    (incidenceQuotientFiberFinset I y).card = Fintype.card K := by
  classical
  let x₀ := Classical.choose (incidenceQuotientMap_surjective I y)
  have hx₀ : incidenceQuotientMap I x₀ = y :=
    Classical.choose_spec (incidenceQuotientMap_surjective I y)
  calc
    (incidenceQuotientFiberFinset I y).card =
        Fintype.card ↥(incidenceQuotientFiberFinset I y) :=
      (Fintype.card_coe _).symm
    _ = Fintype.card {x : V ⧸ I.1.1.carrier // incidenceQuotientMap I x = y} :=
      Fintype.card_congr (incidenceQuotientFiberSubtypeEquiv I y)
    _ =
        Fintype.card (incidenceQuotientMap I).ker :=
      Fintype.card_congr (linearMapFiberEquivKer (incidenceQuotientMap I) y x₀ hx₀)
    _ = Fintype.card K ^ Module.finrank K (incidenceQuotientMap I).ker :=
      Module.card_eq_pow_finrank
    _ = Fintype.card K := by
      rw [incidenceQuotientMap_ker_finrank I, pow_one]

/-- The fixed-alphabet line-plane incidence game: the question is a uniformly random incident
pair `(L, P)`, plane quotients are the target answers, line quotients the source answers, and the
projection is the canonical quotient map `V ⧸ L → V ⧸ P` read through the relabelings. -/
def game (F : Frame (K := K) (V := V)) :
    EdgeProjectionGame
      (Plane (K := K) (V := V))
      (Line (K := K) (V := V))
      (V ⧸ F.plane.carrier)
      (V ⧸ F.line.carrier)
      (Incidence (K := K) (V := V)) := by
  letI : Nonempty (Incidence (K := K) (V := V)) :=
    ⟨⟨(F.line, F.plane), F.line_le_plane⟩⟩
  exact
    { q := FDist.uniform (Incidence (K := K) (V := V))
      left := fun I => I.1.2
      right := fun I => I.1.1
      proj := fun I b =>
        quotientRelabel I.1.2 F.plane
          (incidenceQuotientMap I
            ((quotientRelabel I.1.1 F.line).symm b)) }

/-- Relabeling the global answer alphabet identifies a game projection fiber
with the corresponding canonical quotient-map fiber. -/
noncomputable def gameProjectionFiberEquiv
    (F : Frame (K := K) (V := V))
    (I : Incidence (K := K) (V := V))
    (a : V ⧸ F.plane.carrier) :
    ↥((game F).projectionFiberFinset I a) ≃
      ↥(incidenceQuotientFiberFinset I
        ((quotientRelabel I.1.2 F.plane).symm a)) := by
  classical
  let lineEquiv := quotientRelabel I.1.1 F.line
  let planeEquiv := quotientRelabel I.1.2 F.plane
  exact
    { toFun := fun b => ⟨lineEquiv.symm b.1, by
        change lineEquiv.symm b.1 ∈ Finset.univ.filter fun q =>
          incidenceQuotientMap I q = planeEquiv.symm a
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        have hb := b.2
        change b.1 ∈ Finset.univ.filter fun source =>
          planeEquiv (incidenceQuotientMap I (lineEquiv.symm source)) = a at hb
        have hproj := (Finset.mem_filter.mp hb).2
        apply planeEquiv.injective
        rw [planeEquiv.apply_symm_apply]
        exact hproj⟩
      invFun := fun q => ⟨lineEquiv q.1, by
        change lineEquiv q.1 ∈ Finset.univ.filter fun source =>
          planeEquiv (incidenceQuotientMap I (lineEquiv.symm source)) = a
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        have hq := q.2
        change q.1 ∈ Finset.univ.filter fun source =>
          incidenceQuotientMap I source = planeEquiv.symm a at hq
        have hmap := (Finset.mem_filter.mp hq).2
        rw [lineEquiv.symm_apply_apply, hmap, planeEquiv.apply_symm_apply]⟩
      left_inv := fun b => by
        apply Subtype.ext
        exact lineEquiv.apply_symm_apply b.1
      right_inv := fun q => by
        apply Subtype.ext
        exact lineEquiv.symm_apply_apply q.1 }

/-- Every fixed-alphabet game projection has exactly `|K|` preimages. -/
theorem game_projectionFiber_card
    (F : Frame (K := K) (V := V))
    (I : Incidence (K := K) (V := V))
    (a : V ⧸ F.plane.carrier) :
    ((game F).projectionFiberFinset I a).card = Fintype.card K := by
  classical
  calc
    ((game F).projectionFiberFinset I a).card =
        Fintype.card ↥((game F).projectionFiberFinset I a) :=
      (Fintype.card_coe _).symm
    _ = Fintype.card ↥(incidenceQuotientFiberFinset I
          ((quotientRelabel I.1.2 F.plane).symm a)) :=
      Fintype.card_congr (gameProjectionFiberEquiv F I a)
    _ = (incidenceQuotientFiberFinset I
          ((quotientRelabel I.1.2 F.plane).symm a)).card :=
      Fintype.card_coe _
    _ = Fintype.card K :=
      incidenceQuotientMap_fiber_card I _

/-- The line-plane game is exactly `|K|`-to-one over any finite field. -/
theorem game_isCardFieldToOne (F : Frame (K := K) (V := V)) :
    (game F).IsDToOne (Fintype.card K) := by
  intro I a
  exact game_projectionFiber_card F I a

/-- Over a two-element field, the line-plane incidence game is an exact
2-to-1 game. -/
theorem game_isTwoToOne_of_card_eq_two
    (F : Frame (K := K) (V := V)) (hK : Fintype.card K = 2) :
    (game F).IsDToOne 2 := by
  simpa only [hK] using game_isCardFieldToOne F

/-- The strategy induced by one ambient point. -/
def pointStrategy (F : Frame (K := K) (V := V)) (x : V) :
    Strategy
      (Plane (K := K) (V := V))
      (Line (K := K) (V := V))
      (V ⧸ F.plane.carrier)
      (V ⧸ F.line.carrier) :=
  (fun P => quotientRelabel P F.plane (Submodule.Quotient.mk x),
    fun H => quotientRelabel H F.line (Submodule.Quotient.mk x))

omit [Fintype K] in
/-- Every ambient point wins every line-plane incidence. -/
theorem pointStrategy_wins
    (F : Frame (K := K) (V := V)) (x : V)
    (I : Incidence (K := K) (V := V)) :
    (game F).wins I
      ((pointStrategy F x).1 ((game F).left I))
      ((pointStrategy F x).2 ((game F).right I)) := by
  change quotientRelabel I.1.2 F.plane (Submodule.Quotient.mk x) =
    quotientRelabel I.1.2 F.plane
      (incidenceQuotientMap I
        ((quotientRelabel I.1.1 F.line).symm
          (quotientRelabel I.1.1 F.line (Submodule.Quotient.mk x))))
  rw [LinearEquiv.symm_apply_apply, incidenceQuotientMap_mk]

omit [Fintype K] in
/-- The affine line-plane incidence game has perfect completeness. -/
theorem pointStrategy_winProb
    (F : Frame (K := K) (V := V)) (x : V) :
    (game F).winProb (pointStrategy F x) = 1 := by
  classical
  unfold EdgeProjectionGame.winProb
  rw [FDist.prob_congr (F := fun _ => True)]
  · exact FDist.prob_true _
  · intro I
    exact iff_true_intro (pointStrategy_wins F x I)

end AffineLinePlaneGame

end

end Grassmann.BilinearForms
