import PCP.HarshaSudan.Encoded.BooleanRule.ColorTable
import PCP.HarshaSudan.BitIndex
import PCP.HarshaSudan.Encoded.BinaryField.QuotientWordInjective

/-! # Numeric codes for the Boolean rule colors

The theorem colors of the Boolean rule coloring problem are a wildcard and `2^3 · 2^8` tagged
truth tables of ternary rules, `2049` in all; the proof colors are pairs of bits, `4` in all.
This file numbers them injectively (`booleanRuleTheoremCode`, `booleanRuleProofCode`), writes the
numbers as `E`-bit words when `2049 ≤ 2 ^ E`, and maps the words injectively into a binary field
`AdjoinRoot p` of degree `E` (`booleanRuleTheoremFieldCode`, `booleanRuleProofFieldCode`). These
are the field embeddings of the colors used in Proposition 23. -/

namespace PCP.HarshaSudan
section

theorem booleanRuleTheoremColor_card :
    Fintype.card BooleanRuleTheoremColor = 2049 := by
  simp [BooleanRuleTheoremColor]

theorem booleanRuleProofColor_card :
    Fintype.card BooleanRuleProofColor = 4 := by
  simp [BooleanRuleProofColor]

/-- The number in `Fin 8` of the three tag bits (unary, self, false) of a theorem color. -/
def booleanRuleTagIndex (unary selfTag falseTag : Bool) : Fin 8 :=
  (boolFunIndex 3) ![unary, selfTag, falseTag]

theorem booleanRuleTagIndex_injective {u s f u' s' f' : Bool}
    (h : booleanRuleTagIndex u s f = booleanRuleTagIndex u' s' f') :
    u = u' ∧ s = s' ∧ f = f' := by
  have hv := (boolFunIndex 3).injective h
  constructor
  · have := congrFun hv 0
    simpa using this
  constructor
  · have := congrFun hv 1
    simpa using this
  · have := congrFun hv 2
    simpa using this

/-- The number of a theorem color: `0` for the wildcard, and `1 + tag + 8 · table` for a tagged
truth table. It is below `2049` and injective. -/
def booleanRuleTheoremCode : BooleanRuleTheoremColor → ℕ
  | none => 0
  | some (unary, selfTag, falseTag, table) =>
      1 + (booleanRuleTagIndex unary selfTag falseTag).val +
        8 * (booleanRuleTableIndex table).val

theorem booleanRuleTheoremCode_lt (t : BooleanRuleTheoremColor) :
    booleanRuleTheoremCode t < 2049 := by
  cases t with
  | none => decide
  | some data =>
    rcases data with ⟨unary, selfTag, falseTag, table⟩
    have htag := (booleanRuleTagIndex unary selfTag falseTag).isLt
    have htable := (booleanRuleTableIndex table).isLt
    simp only [booleanRuleTheoremCode]
    omega

theorem booleanRuleTheoremCode_injective :
    Function.Injective booleanRuleTheoremCode := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some data =>
      rcases data with ⟨unary, selfTag, falseTag, table⟩
      simp only [booleanRuleTheoremCode] at h
      omega
  | some data =>
    rcases data with ⟨unary, selfTag, falseTag, table⟩
    cases b with
    | none =>
      simp only [booleanRuleTheoremCode] at h
      omega
    | some data' =>
      rcases data' with ⟨unary', selfTag', falseTag', table'⟩
      simp only [booleanRuleTheoremCode] at h
      have htag : (booleanRuleTagIndex unary selfTag falseTag).val =
          (booleanRuleTagIndex unary' selfTag' falseTag').val := by
        have h1 := (booleanRuleTagIndex unary selfTag falseTag).isLt
        have h2 := (booleanRuleTagIndex unary' selfTag' falseTag').isLt
        omega
      have htable : (booleanRuleTableIndex table).val =
          (booleanRuleTableIndex table').val := by omega
      have ⟨hu, hs, hf⟩ := booleanRuleTagIndex_injective (Fin.ext htag)
      have htbl := booleanRuleTableIndex.injective (Fin.ext htable)
      subst unary'
      subst selfTag'
      subst falseTag'
      subst table'
      rfl

/-- The number in `{0, 1, 2, 3}` of a two-bit proof color. -/
def booleanRuleProofCode (a : BooleanRuleProofColor) : ℕ :=
  ((boolFunIndex 2) ![a.1, a.2]).val

theorem booleanRuleProofCode_lt (a : BooleanRuleProofColor) :
    booleanRuleProofCode a < 4 := (boolFunIndex 2 ![a.1, a.2]).isLt

theorem booleanRuleProofCode_injective :
    Function.Injective booleanRuleProofCode := by
  intro a b h
  have hv : (![a.1, a.2] : Fin 2 → Bool) = ![b.1, b.2] :=
    (boolFunIndex 2).injective (Fin.ext h)
  apply Prod.ext
  · have := congrFun hv 0
    simpa using this
  · have := congrFun hv 1
    simpa using this

/-- The `E`-bit binary word of the number of a theorem color, for `2049 ≤ 2 ^ E`. -/
def booleanRuleTheoremWord (E : ℕ) (hcap : 2049 ≤ 2 ^ E)
    (t : BooleanRuleTheoremColor) : Fin E → Bool :=
  (boolFunIndex E).symm
    ⟨booleanRuleTheoremCode t,
      (booleanRuleTheoremCode_lt t).trans_le hcap⟩

theorem booleanRuleTheoremWord_injective (E : ℕ) (hcap : 2049 ≤ 2 ^ E) :
    Function.Injective (booleanRuleTheoremWord E hcap) := by
  intro a b h
  have hfin := (boolFunIndex E).symm.injective h
  exact booleanRuleTheoremCode_injective (congrArg Fin.val hfin)

/-- The `E`-bit binary word of the number of a proof color, for `2049 ≤ 2 ^ E`. -/
def booleanRuleProofWord (E : ℕ) (hcap : 2049 ≤ 2 ^ E)
    (a : BooleanRuleProofColor) : Fin E → Bool :=
  (boolFunIndex E).symm
    ⟨booleanRuleProofCode a,
      lt_of_lt_of_le (booleanRuleProofCode_lt a) (by omega)⟩

theorem booleanRuleProofWord_injective (E : ℕ) (hcap : 2049 ≤ 2 ^ E) :
    Function.Injective (booleanRuleProofWord E hcap) := by
  intro a b h
  have hfin := (boolFunIndex E).symm.injective h
  have hcode : booleanRuleProofCode a = booleanRuleProofCode b :=
    congrArg (fun z : Fin (2 ^ E) => z.val) hfin
  exact booleanRuleProofCode_injective hcode

/-- The theorem-color embedding into `AdjoinRoot p`: the field element whose coefficient word is
`booleanRuleTheoremWord E hcap t`. It is injective when `p` is monic of degree `E`. -/
noncomputable def booleanRuleTheoremFieldCode (p : Polynomial (ZMod 2)) (E : ℕ)
    (hcap : 2049 ≤ 2 ^ E) (t : BooleanRuleTheoremColor) : AdjoinRoot p :=
  AdjoinRoot.mk p (BinaryPolynomial.decode (List.ofFn (booleanRuleTheoremWord E hcap t)))

theorem booleanRuleTheoremFieldCode_injective (p : Polynomial (ZMod 2)) (E : ℕ)
    (hp : p.Monic) (hdegree : p.natDegree = E) (hcap : 2049 ≤ 2 ^ E) :
    Function.Injective (booleanRuleTheoremFieldCode p E hcap) := by
  intro a b h
  exact booleanRuleTheoremWord_injective E hcap
    ((BinaryPolynomial.quotientWord_injective p E hp hdegree) h)

/-- The proof-color embedding into `AdjoinRoot p`: the field element whose coefficient word is
`booleanRuleProofWord E hcap a`. It is injective when `p` is monic of degree `E`. -/
noncomputable def booleanRuleProofFieldCode (p : Polynomial (ZMod 2)) (E : ℕ)
    (hcap : 2049 ≤ 2 ^ E) (a : BooleanRuleProofColor) : AdjoinRoot p :=
  AdjoinRoot.mk p (BinaryPolynomial.decode (List.ofFn (booleanRuleProofWord E hcap a)))

theorem booleanRuleProofFieldCode_injective (p : Polynomial (ZMod 2)) (E : ℕ)
    (hp : p.Monic) (hdegree : p.natDegree = E) (hcap : 2049 ≤ 2 ^ E) :
    Function.Injective (booleanRuleProofFieldCode p E hcap) := by
  intro a b h
  exact booleanRuleProofWord_injective E hcap
    ((BinaryPolynomial.quotientWord_injective p E hp hdegree) h)

end
end PCP.HarshaSudan
