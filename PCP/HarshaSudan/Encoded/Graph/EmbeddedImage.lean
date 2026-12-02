import PCP.HarshaSudan.Encoded.Graph.EmbeddedVector
import PCP.HarshaSudan.Encoded.BinaryField.QuotientWordInjective

/-!
# Testing the embedded graph image

`embeddedVectorTestProgram` tests whether an outer-field vector is the embedded image of a Galois
graph vertex. Its correctness lemma is `embeddedVectorTestProgram_reflect`.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open Polynomial UniqueGames.DKKMS

/-- On `wirePair control y`, returns `[true]` exactly when `y` equals the word
`embeddedVectorProgram control`, i.e. when `y` is the embedded image of the vertex encoded by
`control`. -/
def embeddedVectorTestProgram (z : List Bool) : List Bool :=
  [decide (embeddedVectorProgram (wirePairPrefix z) = wirePairSuffix z)]

theorem embeddedVectorTestProgram_flag (z : List Bool) :
    embeddedVectorTestProgram z = [true] ∨ embeddedVectorTestProgram z = [false] := by
  unfold embeddedVectorTestProgram
  cases decide (embeddedVectorProgram (wirePairPrefix z) = wirePairSuffix z) <;> simp

/-- Correctness of `embeddedVectorTestProgram`: for `beta` a root of the inner modulus in the outer
field, the test accepts the block vector `y` iff each block `y i` is the image of coordinate `i` of
the homogeneous extended encoding of `v` under the embedding of the inner field into the outer
field that sends the root to `beta`. -/
theorem embeddedVectorTestProgram_reflect (outer beta inner : List Bool)
    (hroot : aeval (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0)
    (m : ℕ) (v : ExtendedDeBruijnVertex (m * inner.length))
    (y : Fin (m + 1) → Fin outer.length → Bool) :
    let control := wirePair outer (wirePair beta (wirePair inner (wirePair (List.replicate m false)
      (wirePair (List.replicate v.2.val false) (List.ofFn v.1)))))
    embeddedVectorTestProgram (wirePair control (List.ofFn (fun i => List.ofFn (y i))).flatten)
      = [true] ↔ ∀ i,
      AdjoinRoot.liftAlgHom (modulus inner)
        (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
        (AdjoinRoot.mk (modulus outer) (decode beta)) hroot
        (homogeneousExtendedEncode (modulus inner) m inner.length v i) =
      AdjoinRoot.mk (modulus outer) (decode (List.ofFn (y i))) := by
  let control := wirePair outer (wirePair beta (wirePair inner (wirePair (List.replicate m false)
    (wirePair (List.replicate v.2.val false) (List.ofFn v.1)))))
  let query := List.ofFn (fun i => List.ofFn (y i))
  have hqueryWidth : ∀ b ∈ query, b.length = outer.length := by
    intro b hb
    rcases List.mem_ofFn.mp hb with ⟨i, rfl⟩
    simp
  have hquery (i : Fin (m + 1)) :
      ((query.flatten.drop (i.val * outer.length)).take outer.length) = List.ofFn (y i) := by
    have hi : i.val < query.length := by
      simp only [query, List.length_ofFn]
      exact i.isLt
    have h := take_drop_flatten_of_length outer.length query hqueryWidth i.val hi
    simp only [query, List.getElem_ofFn] at h
    exact h
  dsimp only
  simp only [embeddedVectorTestProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.cons.injEq, decide_eq_true_eq, and_true]
  change embeddedVectorProgram control = query.flatten ↔ _
  constructor
  · intro heq i
    have hs := embeddedVectorProgram_reflect outer beta inner hroot m v i
    change AdjoinRoot.mk (modulus outer)
      (decode (((embeddedVectorProgram control).drop (i.val * outer.length)).take outer.length)) = _ at hs
    rw [heq, hquery] at hs
    exact hs.symm
  · intro hpoint
    have hword (w : List Bool) (hw : w.length = outer.length)
        (a : Fin outer.length → Bool)
        (ha : AdjoinRoot.mk (modulus outer) (decode w) =
          AdjoinRoot.mk (modulus outer) (decode (List.ofFn a))) : w = List.ofFn a := by
      have hrepr : List.ofFn (fun i : Fin outer.length => w.getD i.val false) = w := by
        apply List.ext_getElem
        · simp [hw]
        · intro j hj hj'
          simp [List.getD, hj']
      have hbits : (fun i : Fin outer.length => w.getD i.val false) = a :=
        quotientWord_injective (modulus outer) outer.length
        (modulus_monic outer)
        (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outer))
        (by simp only [hrepr]; exact ha)
      rw [← hrepr, hbits]
    let bs := (List.range (m + 1)).map (fun j => padCoefficientWord outer.length
      (embeddedHomogeneousCoordinateProgram (wirePair outer (wirePair beta
        (wirePair inner (wirePair (List.replicate m false) (wirePair (List.replicate j false)
          (wirePair (List.replicate v.2.val false) (List.ofFn v.1)))))))))
    have hgraph : embeddedVectorProgram control = bs.flatten := by
      rw [embeddedVectorProgram_eq, embeddedVectorWords_eq_flatten]
      simp [control, bs]
    have hlen : bs.length = m + 1 := by simp [bs]
    have hwidth : ∀ b ∈ bs, b.length = outer.length := by
      intro b hb
      rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
      simp
    have hblock (i : Fin (m + 1)) :
        ((bs.flatten.drop (i.val * outer.length)).take outer.length) = bs[i.val]'(by rw [hlen]; exact i.isLt) :=
      take_drop_flatten_of_length outer.length bs hwidth i.val (by rw [hlen]; exact i.isLt)
    rw [hgraph]
    apply congrArg List.flatten
    apply List.ext_getElem
    · simp [hlen, query]
    · intro j hj hj'
      have hlt : j < m + 1 := by rw [hlen] at hj; exact hj
      let i : Fin (m + 1) := ⟨j, hlt⟩
      have hs := embeddedVectorProgram_reflect outer beta inner hroot m v i
      change AdjoinRoot.mk (modulus outer)
        (decode (((embeddedVectorProgram control).drop (i.val * outer.length)).take
          outer.length)) = _ at hs
      rw [hgraph, hblock] at hs
      have hfield := hs.trans (hpoint i)
      have hw := hwidth bs[j] (List.getElem_mem hj)
      simp only [query, List.getElem_ofFn]
      exact hword bs[j] hw (y i) hfield

end BinaryPolynomial
end
end PCP.HarshaSudan
