import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card

/-!
# Abstract indexed-witness cover

This file formalizes the deterministic finite-set core of the DHK common-explanation bridge,
following `UniqueGames/ConstantRegime/docs/notes/dhk_product_fractional_verdict.md` (Part IV, "indexed witness cover")
and `UniqueGames/ConstantRegime/docs/notes/dhk_to_common_explanation_input_proof.md` (Part IV, §12-§14, §24).

The mathematical content is: if every local label on a patch is the projection of a *common*
explanation index `i`, and the same index supplies a compatible label on the neighbouring patch,
then the projected local lists satisfy two-sided cover agreement.  This is the DHK-faithful
replacement for the false endpoint-product statement — it uses *coherence* (same index), never
independence/decorrelation.

The results are finite-set statements.
-/

namespace UniqueGames.ConstantRegime

variable {ι : Type*} {Ap Aq : Type*} [DecidableEq Ap] [DecidableEq Aq]

/--
**Left-to-right cover.**  Given a finite witness index set `Idx`, endpoint projection maps
`αp, αq`, a compatibility relation `R`, and pointwise compatibility on `Idx`, every label in the
left image list has a compatible partner in the right image list.

This is the deterministic same-index argument: the partner of `αp i` is `αq i`, supplied by the
*same* explanation index `i`. (doc2 §12, left direction.)
-/
theorem indexedWitnessCover_left
    (Idx : Finset ι) (αp : ι → Ap) (αq : ι → Aq) (R : Ap → Aq → Prop)
    (hcompat : ∀ i ∈ Idx, R (αp i) (αq i)) :
    ∀ a ∈ Idx.image αp, ∃ b ∈ Idx.image αq, R a b := by
  intro a ha
  rcases Finset.mem_image.1 ha with ⟨i, hi, rfl⟩
  exact ⟨αq i, Finset.mem_image.2 ⟨i, hi, rfl⟩, hcompat i hi⟩

/--
**Right-to-left cover.**  The mirror statement: every label in the right image list has a
compatible partner in the left image list, again via the same index. (doc2 §12, right direction.)
-/
theorem indexedWitnessCover_right
    (Idx : Finset ι) (αp : ι → Ap) (αq : ι → Aq) (R : Ap → Aq → Prop)
    (hcompat : ∀ i ∈ Idx, R (αp i) (αq i)) :
    ∀ b ∈ Idx.image αq, ∃ a ∈ Idx.image αp, R a b := by
  intro b hb
  rcases Finset.mem_image.1 hb with ⟨i, hi, rfl⟩
  exact ⟨αp i, Finset.mem_image.2 ⟨i, hi, rfl⟩, hcompat i hi⟩

/--
**Two-sided cover.**  Combination of `indexedWitnessCover_left` and `indexedWitnessCover_right`:
the two image lists cover-agree under `R`. (doc2 §12.)
-/
theorem indexedWitnessCover
    (Idx : Finset ι) (αp : ι → Ap) (αq : ι → Aq) (R : Ap → Aq → Prop)
    (hcompat : ∀ i ∈ Idx, R (αp i) (αq i)) :
    (∀ a ∈ Idx.image αp, ∃ b ∈ Idx.image αq, R a b) ∧
      (∀ b ∈ Idx.image αq, ∃ a ∈ Idx.image αp, R a b) :=
  ⟨indexedWitnessCover_left Idx αp αq R hcompat,
    indexedWitnessCover_right Idx αp αq R hcompat⟩

/--
**Cardinality bound.**  Each image list is bounded by the size of the common index set.
(doc2 §13.)
-/
theorem indexedWitnessList_card_le
    (Idx : Finset ι) (αp : ι → Ap) :
    (Idx.image αp).card ≤ Idx.card :=
  Finset.card_image_le

/--
**Nonemptiness.**  A nonempty common index set produces a nonempty image list. (doc2 §14.)
-/
theorem indexedWitnessList_nonempty
    {Idx : Finset ι} (hIdx : Idx.Nonempty) (αp : ι → Ap) :
    (Idx.image αp).Nonempty :=
  hIdx.image αp

/--
**Dummy augmentation, cardinality.**  Adding one coherent dummy global witness keeps the list
within budget `card + 1`. (doc2 §14, Option B.)
-/
theorem indexedWitnessList_insert_card_le
    [DecidableEq ι]
    (Idx : Finset ι) (i₀ : ι) (αp : ι → Ap) :
    ((insert i₀ Idx).image αp).card ≤ Idx.card + 1 :=
  le_trans Finset.card_image_le (Finset.card_insert_le i₀ Idx)

/--
**Dummy augmentation, nonemptiness.**  After inserting the dummy index, the image list is
nonempty unconditionally — this is the API fix for the `FullAtlasPatchCandidateLists.nonempty`
field when the DHK good list might be empty. (doc2 §14, Option B.)
-/
theorem indexedWitnessList_insert_nonempty
    [DecidableEq ι]
    (Idx : Finset ι) (i₀ : ι) (αp : ι → Ap) :
    ((insert i₀ Idx).image αp).Nonempty :=
  (Finset.insert_nonempty i₀ Idx).image αp

/--
**Satisfying common index gives a satisfying list pair.**  If some common index satisfies the
edge relation, the projected lists contain a satisfying pair.  Note this needs no pointwise
compatibility — it is the projection-edge consequence used for outer/projection tests.
(doc1 §10, doc2 §24.)
-/
theorem satIndex_gives_satPair
    {Idx : Finset ι} (αp : ι → Ap) (αq : ι → Aq) {R : Ap → Aq → Prop}
    {i : ι} (hi : i ∈ Idx) (hsat : R (αp i) (αq i)) :
    ∃ a ∈ Idx.image αp, ∃ b ∈ Idx.image αq, R a b :=
  ⟨αp i, Finset.mem_image.2 ⟨i, hi, rfl⟩, αq i, Finset.mem_image.2 ⟨i, hi, rfl⟩, hsat⟩

end UniqueGames.ConstantRegime
