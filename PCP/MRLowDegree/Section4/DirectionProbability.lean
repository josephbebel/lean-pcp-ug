import Probability.Events.ProductConditioning
import PCP.MRLowDegree.Section4.Flats

/-!
# Direction probabilities for represented flats

For a represented `k`-flat in `F^m` whose directions come from the subfield `K`, this file
proves the incidence count behind the self-similarity sampler of Moshkovitz–Raz
(*Sub-constant error low degree test of almost-linear size*): the embedded `K`-directions lying
in the large-field direction span are parametrized exactly by `K^k`
(`subfieldDirectionSpanEquiv`). Consequently a uniformly random subfield direction lands in that
span with probability `|K|^k / |K|^m`.
-/

namespace PCP.MRLowDegree
section


open scoped BigOperators
open Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace SubfieldAffineFlat

variable {k m : ℕ} (s : SubfieldAffineFlat K F k m)

/-- The `K`-linear combination `∑ i, c i • s.direction i` of the flat's direction vectors,
before embedding into `F^m`. -/
def subfieldDirectionVector (c : Fin k → K) : Fin m → K :=
  fun j => ∑ i : Fin k, c i * s.direction i j

/-- Embedding the `K`-direction vector agrees with the large-field direction
vector with embedded coefficients. -/
theorem embeddedSubfieldVector_subfieldDirectionVector (c : Fin k → K) :
    embeddedSubfieldVector (K := K) (F := F) (s.subfieldDirectionVector c) =
      s.directionVector (fun i => algebraMap K F (c i)) := by
  ext j
  simp [subfieldDirectionVector, directionVector, subfieldCoordinateCombination,
    embeddedSubfieldVector, map_sum, map_mul]

/-- The subfield-coordinate direction parametrization is injective. -/
theorem subfieldDirectionVector_injective :
    Function.Injective s.subfieldDirectionVector := by
  intro a b h
  have hemb :
      s.directionVector (fun i => algebraMap K F (a i)) =
        s.directionVector (fun i => algebraMap K F (b i)) := by
    rw [← embeddedSubfieldVector_subfieldDirectionVector s a,
      ← embeddedSubfieldVector_subfieldDirectionVector s b, h]
  have hcoeff :=
    (s.directionVector_eq_iff
      (fun i => algebraMap K F (a i))
      (fun i => algebraMap K F (b i))).1 hemb
  funext i
  exact (RingHom.injective (algebraMap K F)) (congrFun hcoeff i)

/-- The coordinatewise subfield embedding is injective. -/
theorem embeddedSubfieldVector_injective :
    Function.Injective (embeddedSubfieldVector (K := K) (F := F) (m := m)) := by
  intro u v h
  funext j
  exact (RingHom.injective (algebraMap K F)) (congrFun h j)

/--
Embedded `K`-directions in the large-field span of a represented flat are
equivalent to `K^k` coordinates.  This is the finite, represented form of
`span_F(y_i) ∩ K^m = span_K(y_i)`.
-/
def subfieldDirectionSpanEquiv :
    (Fin k → K) ≃
      {u : Fin m → K //
        embeddedSubfieldVector (K := K) (F := F) u ∈ s.directionCarrier} where
  toFun c :=
    ⟨s.subfieldDirectionVector c, by
      rw [embeddedSubfieldVector_subfieldDirectionVector]
      exact s.subfieldDirectionCarrier_subset_directionCarrier ⟨c, rfl⟩⟩
  invFun u :=
    Classical.choose
      ((s.embeddedSubfieldVector_mem_directionCarrier_iff u).1 u.2)
  left_inv c := by
    apply s.subfieldDirectionVector_injective
    have hchoose :=
      Classical.choose_spec
        ((s.embeddedSubfieldVector_mem_directionCarrier_iff
          (s.subfieldDirectionVector c)).1
          (by
            rw [embeddedSubfieldVector_subfieldDirectionVector]
            exact s.subfieldDirectionCarrier_subset_directionCarrier ⟨c, rfl⟩))
    apply embeddedSubfieldVector_injective (K := K) (F := F) (m := m)
    rw [embeddedSubfieldVector_subfieldDirectionVector]
    exact hchoose
  right_inv u := by
    apply Subtype.ext
    have hchoose :=
      Classical.choose_spec
        ((s.embeddedSubfieldVector_mem_directionCarrier_iff u).1 u.2)
    apply embeddedSubfieldVector_injective (K := K) (F := F) (m := m)
    rw [embeddedSubfieldVector_subfieldDirectionVector]
    exact hchoose

/-- The finite type on embedded `K`-directions in a represented direction span,
transported from the coordinate space `K^k`. -/
instance subfieldDirectionSpanFintype [Fintype K] :
    Fintype
      {u : Fin m → K //
        embeddedSubfieldVector (K := K) (F := F) u ∈ s.directionCarrier} :=
  Fintype.ofEquiv (Fin k → K) s.subfieldDirectionSpanEquiv

/-- Cardinality of embedded subfield directions lying in the flat's
large-field direction span. -/
theorem card_subfield_directions_in_directionCarrier [Fintype K] :
    Fintype.card
        {u : Fin m → K //
          embeddedSubfieldVector (K := K) (F := F) u ∈ s.directionCarrier} =
      Fintype.card K ^ k := by
  classical
  have hcard :
      Fintype.card (Fin k → K) =
        Fintype.card
          {u : Fin m → K //
            embeddedSubfieldVector (K := K) (F := F) u ∈ s.directionCarrier} :=
    Fintype.card_congr s.subfieldDirectionSpanEquiv
  rw [← hcard]
  simp [Fintype.card_fin]

/--
A random subfield direction lands in the represented flat's large-field
direction span with probability exactly `|K|^k / |K|^m`.
-/
theorem eventProb_embeddedSubfieldVector_mem_directionCarrier
    [Fintype K] :
    eventProb
        (fun u : Fin m → K =>
          embeddedSubfieldVector (K := K) (F := F) u ∈ s.directionCarrier) =
      (Fintype.card K : ℝ) ^ k / (Fintype.card K : ℝ) ^ m := by
  classical
  calc
    eventProb
        (fun u : Fin m → K =>
          embeddedSubfieldVector (K := K) (F := F) u ∈ s.directionCarrier)
        =
          (Fintype.card
              {u : Fin m → K //
                embeddedSubfieldVector (K := K) (F := F) u ∈ s.directionCarrier} :
              ℝ) /
            (Fintype.card (Fin m → K) : ℝ) := by
          rw [eventProb_eq_filter_card_div]
          rw [Fintype.card_subtype]
    _ = (Fintype.card K : ℝ) ^ k / (Fintype.card K : ℝ) ^ m := by
          rw [card_subfield_directions_in_directionCarrier,
            Fintype.card_fun, Fintype.card_fin]
          norm_num

end SubfieldAffineFlat

end

end
end PCP.MRLowDegree
