import PCP.HarshaSudan.BinaryField.Irreducibility
import PCP.HarshaSudan.BinaryField.PrimitiveOrder
import PCP.HarshaSudan.BinaryField.PrimitiveExistence

/-!
# Search for a primitive irreducible binary modulus

`primitiveModulusSearch e` scans the `2^e` monic degree-`e` polynomials over `GF(2)` and returns
the coefficient word of the first one that is irreducible and whose root has multiplicative order
`2^e - 1`. `primitiveModulusSearch_spec` shows that for `e > 0` the search succeeds and returns
such a polynomial; this supplies the inner field modulus in the proof of Lemma 4 of
Harsha–Sudan (`lemma4_cube`).
-/

namespace PCP.HarshaSudan
section

/-- The Boolean test applied to each lower-coefficient vector: the candidate polynomial is
irreducible (`irreducibleWord`) and the residue of `X` has order `2^e - 1`
(`BinaryPolynomial.hasPrimitiveOrder`). -/
def primitiveModulusPass (e : ℕ) (bits : Fin e → Bool) : Bool :=
  irreducibleWord e bits &&
    BinaryPolynomial.hasPrimitiveOrder (List.ofFn bits)

theorem primitiveModulusPass_eq_true_iff (e : ℕ) (he : 0 < e)
    (bits : Fin e → Bool) :
    primitiveModulusPass e bits = true ↔
      Irreducible (primitiveModulusCandidate e bits) ∧
        orderOf (AdjoinRoot.root (primitiveModulusCandidate e bits)) =
          2 ^ e - 1 := by
  simp only [primitiveModulusPass, Bool.and_eq_true,
    irreducibleWord_eq_true_iff]
  rw [BinaryPolynomial.hasPrimitiveOrder_iff]
  · rw [modulus_ofFn_eq_candidate]
    simp
  · simpa using he

/-- The coefficient word (with its leading `1`) of the first candidate in `primitiveModulusWords e`
that passes `primitiveModulusPass`, or `none` if there is none. -/
def primitiveModulusSearch (e : ℕ) : Option (List Bool) :=
  ((primitiveModulusWords e).find? (primitiveModulusPass e)).map
    (primitiveModulusWord e)

/-- For `e > 0`, `primitiveModulusSearch e` returns the word of a candidate polynomial that is
monic, irreducible, of degree `e`, has `2^e` residues, and whose root has order `2^e - 1`. -/
theorem primitiveModulusSearch_spec (e : ℕ) (he : 0 < e) :
    ∃ bits : Fin e → Bool,
      primitiveModulusSearch e = some (primitiveModulusWord e bits) ∧
      (primitiveModulusCandidate e bits).Monic ∧
      Irreducible (primitiveModulusCandidate e bits) ∧
      (primitiveModulusCandidate e bits).natDegree = e ∧
      Nat.card (AdjoinRoot (primitiveModulusCandidate e bits)) = 2 ^ e ∧
      orderOf (AdjoinRoot.root (primitiveModulusCandidate e bits)) =
        2 ^ e - 1 := by
  obtain ⟨p, hpmonic, hpirr, hpdeg, _, hporder⟩ :=
    exists_primitiveIrreduciblePolynomial e he
  obtain ⟨bits, hmem, hcandidate⟩ :=
    primitiveModulusWords_complete e p hpmonic hpdeg
  have hpass : primitiveModulusPass e bits = true := by
    apply (primitiveModulusPass_eq_true_iff e he bits).mpr
    rw [hcandidate]
    exact ⟨hpirr, hporder⟩
  have hsome : ((primitiveModulusWords e).find? (primitiveModulusPass e)).isSome := by
    by_contra hnone
    have hfind : (primitiveModulusWords e).find? (primitiveModulusPass e) = none := by
      cases h : (primitiveModulusWords e).find? (primitiveModulusPass e) <;>
        simp_all
    have hfalse := List.find?_eq_none.mp hfind bits hmem
    simp [hpass] at hfalse
  obtain ⟨chosen, hchosen⟩ := Option.isSome_iff_exists.mp hsome
  have hchosenPass : primitiveModulusPass e chosen = true :=
    List.find?_some hchosen
  obtain ⟨hchosenIrr, hchosenOrder⟩ :=
    (primitiveModulusPass_eq_true_iff e he chosen).mp hchosenPass
  have hchosenMonic := primitiveModulusCandidate_monic e chosen
  have hchosenDegree := primitiveModulusCandidate_natDegree e chosen
  let q := primitiveModulusCandidate e chosen
  let : Fact (Irreducible q) := ⟨hchosenIrr⟩
  have hq0 : q ≠ 0 := hchosenMonic.ne_zero
  let : Fintype (AdjoinRoot q) :=
    Module.fintypeOfFintype (AdjoinRoot.powerBasis hq0).basis
  have hcard : Nat.card (AdjoinRoot q) = 2 ^ e := by
    rw [Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := ZMod 2),
      (AdjoinRoot.powerBasis hq0).finrank,
      AdjoinRoot.powerBasis_dim, hchosenDegree]
    norm_num
  refine ⟨chosen, ?_, hchosenMonic, hchosenIrr, hchosenDegree, hcard,
    hchosenOrder⟩
  simp [primitiveModulusSearch, hchosen]

end
end PCP.HarshaSudan
