import PCP.HarshaSudan.Encoded.Verifier.VanishingProduct
import PCP.HarshaSudan.Encoded.MIP.TapeSlot
import PCP.HarshaSudan.Encoded.Verifier.SampleCoordinates
import UniqueGames.DKKMS.WirePair

/-!
# The vanishing denominator on the full random tape

The verifier reads its `r` variety coordinates `y` from the random tape and computes
`Z_S(y) = ∏_i ∏_{a ∈ S} (y_i - a)` for the canonical grid `S`. This file shows that the field
element the program computes is `Z_S` evaluated at the `y`-component of the tape under
`fullMIPCoeffTapeEquiv` (`sampledVanishing_eq_fullTape`), and that it is nonzero when every
coordinate `y_i` lies off the grid (`sampledVanishing_ne_zero_of_offGrid`).
-/

namespace PCP.HarshaSudan
section
namespace HSFullTapeVanishing

open UniqueGames.DKKMS PCP.HarshaSudan.BinaryPolynomial Polynomial

/-- The denominator computed by `vanishingProgram` from the sampled coordinates of the tape `R`
equals `Z_S` evaluated at the variety point that `fullMIPCoeffTapeEquiv` reads from `R`. -/
theorem sampledVanishing_eq_fullTape (r : ℕ) (lower : List Bool) (m N : ℕ)
    (R : RandTape (lower.length * (3 * m + 2 + r)))
    (hN : 0 < N) (hcap : N ≤ 2 ^ lower.length)
    [Fact (Irreducible (modulus lower))] :
    let bits := quotientCoeffEquiv (modulus lower) lower.length
      (modulus_monic lower)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
    let S := PCP.HarshaSudan.canonicalGrid bits hcap
    let sampled := hsSampleCoordinatesProgram r
      (wirePair lower (wirePair (List.replicate m false) (List.ofFn R)))
    AdjoinRoot.mk (modulus lower) (decode (PCP.HarshaSudan.HSVanishingProduct.vanishingProgram r
      (wirePair lower (wirePair (List.replicate N true) (wirePairSuffix sampled))))) =
      MvPolynomial.eval
        ((fullMIPCoeffTapeEquiv (modulus lower) lower.length m r
          (modulus_monic lower)
          (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower)) R).2)
        (zS S) := by
  classical
  let sampled := hsSampleCoordinatesProgram r
    (wirePair lower (wirePair (List.replicate m false) (List.ofFn R)))
  let sampledZ := wirePairSuffix sampled
  let tail : RandTape (lower.length * r) := fun j =>
    sampledZ.getD j.val false
  let bits := quotientCoeffEquiv (modulus lower) lower.length
    (modulus_monic lower)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
  let hcapWord : (List.replicate N true).length ≤ 2 ^ lower.length := by
    simp only [List.length_replicate]
    exact hcap
  let S := PCP.HarshaSudan.canonicalGrid bits hcap
  have hgrid : PCP.HarshaSudan.canonicalGrid bits hcapWord = S := by
    apply Finset.ext
    intro a
    rw [PCP.HarshaSudan.mem_canonicalGrid_iff, PCP.HarshaSudan.mem_canonicalGrid_iff]
    simp only [List.length_replicate]
  let omega := fullMIPCoeffTapeEquiv (modulus lower) lower.length m r
    (modulus_monic lower)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower)) R
  have hlen := hsSampleCoordinatesProgram_length lower m r R
  have hrepr : List.ofFn tail = sampledZ := by
    apply List.ext_getElem
    · simp only [List.length_ofFn]
      rw [hlen.2]
      exact Nat.mul_comm lower.length r
    · intro i hi hi'
      simp [tail, hi']
  have hblock (i : Fin r) :
      frontierFieldSlot lower.length sampledZ i.val =
        List.ofFn (mipTapeSlots lower.length r tail i) := by
    rw [← hrepr]
    have hslot := tapeFieldSlotProgram_reflect_wire tail i
    simp only [tapeFieldSlotProgram_eq_wire, UniqueGames.DKKMS.wirePairPrefix_wirePair,
      UniqueGames.DKKMS.wirePairSuffix_wirePair, List.length_replicate,
      frontierFieldSlot, Nat.mul_comm lower.length i.val] at hslot ⊢
    exact hslot
  have hflat : List.ofFn tail = sampledZ := hrepr
  have hvan := PCP.HarshaSudan.HSVanishingProduct.vanishingProgram_eval_zS r lower N tail hN hcap
  change AdjoinRoot.mk (modulus lower)
      (decode (PCP.HarshaSudan.HSVanishingProduct.vanishingProgram r (wirePair lower
        (wirePair (List.replicate N true) (List.ofFn tail))))) = _ at hvan
  rw [hflat] at hvan
  have hy (i : Fin r) :
      AdjoinRoot.mk (modulus lower)
        (decode (List.ofFn (mipTapeSlots lower.length r tail i))) = omega.2 i := by
    rw [← hblock i]
    exact hsSampleCoordinatesProgram_variety_reflect lower m r R i
  have hyfun : (fun i : Fin r => AdjoinRoot.mk (modulus lower)
      (decode (List.ofFn (mipTapeSlots lower.length r tail i)))) = omega.2 := by
    funext i
    exact hy i
  rw [hyfun, hgrid] at hvan
  simp only [sampled, sampledZ, bits, S, omega] at hvan ⊢
  exact hvan

/-- If every variety coordinate read from the tape lies outside the grid `S`, the denominator
computed by `vanishingProgram` is nonzero. -/
theorem sampledVanishing_ne_zero_of_offGrid (r : ℕ) (lower : List Bool)
    (m N : ℕ) (R : RandTape (lower.length * (3 * m + 2 + r)))
    (hN : 0 < N) (hcap : N ≤ 2 ^ lower.length)
    [Fact (Irreducible (modulus lower))] :
    let bits := quotientCoeffEquiv (modulus lower) lower.length
      (modulus_monic lower)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
    let S := PCP.HarshaSudan.canonicalGrid bits hcap
    (∀ i : Fin r,
      (fullMIPCoeffTapeEquiv (modulus lower) lower.length m r
        (modulus_monic lower)
        (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower)) R).2 i ∉ S) →
    AdjoinRoot.mk (modulus lower) (decode (PCP.HarshaSudan.HSVanishingProduct.vanishingProgram r
      (wirePair lower (wirePair (List.replicate N true)
        (wirePairSuffix (hsSampleCoordinatesProgram r
          (wirePair lower (wirePair (List.replicate m false) (List.ofFn R))))))))) ≠ 0 := by
  intro bits S hoff
  rw [sampledVanishing_eq_fullTape r lower m N R hN hcap]
  exact PCP.HarshaSudan.eval_zS_ne_zero hoff

end HSFullTapeVanishing
end
end PCP.HarshaSudan
