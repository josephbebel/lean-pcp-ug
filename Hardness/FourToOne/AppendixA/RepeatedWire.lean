import UniqueGames.DKKMS.GameEncoding
import UniqueGames.DKKMS.WirePairReader
import Hardness.FourToOne.AppendixA.RepeatedGame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! The fixed-repetition writer for the bundled label-cover wire format. -/

namespace Hardness.FourToOne.RepeatedEncoder

open UniqueGames.DKKMS Turing.MultiTapeTM
open TheoremA2Slice

/-- The `i`-th tail of a nested pair encoding: `wirePairSuffix` applied `i` times. -/
def suffix (i : ℕ) (w : List Bool) : List Bool := wirePairSuffix^[i] w

/-- The length of the `i`-th field of a nested pair encoding. On a bundled-game encoding, fields
`0`–`3` are the unary sizes `nA`, `nB`, `sA`, `sB` (see `header_zero_encode` and its siblings). -/
def header (i : ℕ) (w : List Bool) : ℕ := (wirePairPrefix (suffix i w)).length

/-- The fifth field of a bundled-game encoding: the edge table `edgeBits`. -/
def edgeTable (w : List Bool) : List Bool := wirePairPrefix (suffix 4 w)

/-- The sixth field of a bundled-game encoding: the constraint table `constraintBits`. -/
def constraintTable (w : List Bool) : List Bool := wirePairSuffix (suffix 4 w)

/-- The `i`-th base-`b` digit of `v`, counted from the least significant one. -/
def digit (b v i : ℕ) : ℕ := v / b ^ i % b

/-- Bit `j` of the edge table of the `u`-fold repetition is set. Writing
`j = a * nB ^ u + b` with `a < nA ^ u`, `b < nB ^ u`, the pair `(a, b)` is an edge when every
coordinate pair `(digit nA a i, digit nB b i)` is an edge of the base game, read from its edge
table at index `a_i * nB + b_i`. -/
def edgeAccept (u : ℕ) (w : List Bool) (j : ℕ) : Prop :=
  ∀ i : Fin u,
    (edgeTable w).getD
      (digit (header 0 w) (j / header 1 w ^ u) i * header 1 w +
        digit (header 1 w) (j % header 1 w ^ u) i) false = true

/-- Bit `j` of the constraint table of the `u`-fold repetition is set. The index `j` splits
into an edge index `j / (sA ^ u * sB ^ u)` and a label-pair index `j % (sA ^ u * sB ^ u)`, each
decomposed into mixed-radix coordinates as in `edgeAccept`; the bit is set when every coordinate
entry of the base game's constraint table is set. -/
def constraintAccept (u : ℕ) (w : List Bool) (j : ℕ) : Prop :=
  ∀ i : Fin u,
    (constraintTable w).getD
      ((digit (header 0 w) (j / (header 2 w ^ u * header 3 w ^ u) / header 1 w ^ u) i *
          header 1 w +
        digit (header 1 w) (j / (header 2 w ^ u * header 3 w ^ u) % header 1 w ^ u) i) *
          (header 2 w * header 3 w) +
        (digit (header 2 w) (j % (header 2 w ^ u * header 3 w ^ u) / header 3 w ^ u) i *
          header 3 w +
        digit (header 3 w) (j % (header 2 w ^ u * header 3 w ^ u) % header 3 w ^ u) i))
      false = true

instance (u : ℕ) (w : List Bool) (j : ℕ) : Decidable (edgeAccept u w j) :=
  inferInstanceAs (Decidable (∀ _ : Fin u, _))

instance (u : ℕ) (w : List Bool) (j : ℕ) : Decidable (constraintAccept u w j) :=
  inferInstanceAs (Decidable (∀ _ : Fin u, _))

/-- The edge table of the `u`-fold repetition, computed bit by bit from `edgeAccept`. -/
def edges (u : ℕ) (w : List Bool) : List Bool :=
  (List.range (header 0 w ^ u * header 1 w ^ u)).map fun j => decide (edgeAccept u w j)

/-- The constraint table of the `u`-fold repetition, computed bit by bit from
`constraintAccept`. -/
def constraints (u : ℕ) (w : List Bool) : List Bool :=
  (List.range (header 0 w ^ u * header 1 w ^ u * (header 2 w ^ u * header 3 w ^ u))).map
    fun j => decide (constraintAccept u w j)

/-- The polynomial-time writer: from the encoding of a bundled game it outputs the four sizes
raised to the `u`-th power in unary, followed by the repeated edge and constraint tables. -/
def encode (u : ℕ) (w : List Bool) : List Bool :=
  wirePair (List.replicate (header 0 w ^ u) true)
    (wirePair (List.replicate (header 1 w ^ u) true)
      (wirePair (List.replicate (header 2 w ^ u) true)
        (wirePair (List.replicate (header 3 w ^ u) true) (wirePair (edges u w) (constraints u w)))))

theorem suffix_computableInPolyTime (i : ℕ) : ComputableInPolyTime (suffix i) encBits encBits :=
  iterate_wirePairSuffix_computableInPolyTime i

theorem header_computableInPolyTime (i : ℕ) : ComputableInPolyTime (header i) encBits encUnary :=
  Decoder.unary.computableInPolyTime.comp
    (wirePairPrefix_computableInPolyTime.comp (suffix_computableInPolyTime i))

theorem edgeTable_computableInPolyTime : ComputableInPolyTime edgeTable encBits encBits :=
  wirePairPrefix_computableInPolyTime.comp (suffix_computableInPolyTime 4)

theorem constraintTable_computableInPolyTime :
    ComputableInPolyTime constraintTable encBits encBits :=
  wirePairSuffix_computableInPolyTime.comp (suffix_computableInPolyTime 4)

theorem decide_forall_fin_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {u : ℕ} {p : Fin u → α → Prop} [∀ i x, Decidable (p i x)]
    (hp : ∀ i, ComputableInPolyTime (fun x => decide (p i x)) enc encBool) :
    ComputableInPolyTime (fun x => decide (∀ i, p i x)) enc encBool := by
  induction u with
  | zero =>
    have h : ComputableInPolyTime (fun _ : α => true) enc encBool :=
      ComputableInPolyTime.const true
    exact h.of_enc_eq fun x => by simp
  | succ u ih =>
    have h := ComputableInPolyTime.bool_and' (hp 0) (ih (fun i => hp i.succ))
    exact h.of_enc_eq fun x => by simp only [Fin.forall_fin_succ, Bool.decide_and]

theorem digit_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {base value : α → ℕ} (i : ℕ)
    (hbase : ComputableInPolyTime base enc encUnary)
    (hvalue : ComputableInPolyTime value enc encUnary) :
    ComputableInPolyTime (fun x => digit (base x) (value x) i) enc encUnary :=
  ComputableInPolyTime.unary_mod'
    (ComputableInPolyTime.unary_div' hvalue ((ComputableInPolyTime.unary_pow i).comp hbase)) hbase

theorem repeatedPairIndex_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {a b j : α → ℕ} (u i : ℕ)
    (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => digit (a x) (j x / b x ^ u) i * b x +
      digit (b x) (j x % b x ^ u) i) enc encUnary := by
  have hbu := (ComputableInPolyTime.unary_pow u).comp hb
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul'
      (digit_computableInPolyTime i ha (ComputableInPolyTime.unary_div' hj hbu)) hb)
    (digit_computableInPolyTime i hb (ComputableInPolyTime.unary_mod' hj hbu))

theorem repeatedTableBit_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {table : α → List Bool} {index : α → ℕ}
    (ht : ComputableInPolyTime table enc encBits)
    (hi : ComputableInPolyTime index enc encUnary) :
    ComputableInPolyTime (fun x => decide ((table x).getD (index x) false = true))
      enc encBool := by
  apply (ComputableInPolyTime.optionGetDWithInput
    (ComputableInPolyTime.bitsGetElem? ht hi) (ComputableInPolyTime.const false)).of_enc_eq
  intro x
  simp [List.getD_eq_getElem?_getD]

theorem edgeAccept_computableInPolyTime (u : ℕ) :
    ComputableInPolyTime (fun p : List Bool × ℕ => decide (edgeAccept u p.1 p.2))
      (encPair encBits encUnary) encBool := by
  have hw := ComputableInPolyTime.fst encBits encUnary
  have hj := ComputableInPolyTime.snd encBits encUnary
  let condition (i : Fin u) (p : List Bool × ℕ) : Prop :=
    (edgeTable p.1).getD
      (digit (header 0 p.1) (p.2 / header 1 p.1 ^ u) i * header 1 p.1 +
        digit (header 1 p.1) (p.2 % header 1 p.1 ^ u) i) false = true
  letI (i : Fin u) (p : List Bool × ℕ) : Decidable (condition i p) :=
    inferInstanceAs (Decidable (_ = true))
  have hpoint (i : Fin u) : ComputableInPolyTime (fun p => decide (condition i p))
      (encPair encBits encUnary) encBool := by
    unfold condition
    exact repeatedTableBit_computableInPolyTime (edgeTable_computableInPolyTime.comp hw)
      (repeatedPairIndex_computableInPolyTime u i
        ((header_computableInPolyTime 0).comp hw) ((header_computableInPolyTime 1).comp hw) hj)
  exact (decide_forall_fin_computableInPolyTime hpoint).of_enc_eq fun _ => rfl

theorem constraintAccept_computableInPolyTime (u : ℕ) :
    ComputableInPolyTime (fun p : List Bool × ℕ => decide (constraintAccept u p.1 p.2))
      (encPair encBits encUnary) encBool := by
  have hw := ComputableInPolyTime.fst encBits encUnary
  have hj := ComputableInPolyTime.snd encBits encUnary
  have ha := (header_computableInPolyTime 0).comp hw
  have hb := (header_computableInPolyTime 1).comp hw
  have hc := (header_computableInPolyTime 2).comp hw
  have hd := (header_computableInPolyTime 3).comp hw
  have hlabels := ComputableInPolyTime.unary_mul'
    ((ComputableInPolyTime.unary_pow u).comp hc) ((ComputableInPolyTime.unary_pow u).comp hd)
  let condition (i : Fin u) (p : List Bool × ℕ) : Prop :=
    (constraintTable p.1).getD
      ((digit (header 0 p.1) (p.2 / (header 2 p.1 ^ u * header 3 p.1 ^ u) / header 1 p.1 ^ u) i *
          header 1 p.1 +
        digit (header 1 p.1) (p.2 / (header 2 p.1 ^ u * header 3 p.1 ^ u) % header 1 p.1 ^ u) i) *
          (header 2 p.1 * header 3 p.1) +
        (digit (header 2 p.1) (p.2 % (header 2 p.1 ^ u * header 3 p.1 ^ u) / header 3 p.1 ^ u) i *
          header 3 p.1 +
        digit (header 3 p.1) (p.2 % (header 2 p.1 ^ u * header 3 p.1 ^ u) % header 3 p.1 ^ u) i))
      false = true
  letI (i : Fin u) (p : List Bool × ℕ) : Decidable (condition i p) :=
    inferInstanceAs (Decidable (_ = true))
  have hpoint (i : Fin u) : ComputableInPolyTime (fun p => decide (condition i p))
      (encPair encBits encUnary) encBool := by
    unfold condition
    have hedge := repeatedPairIndex_computableInPolyTime u i ha hb
      (ComputableInPolyTime.unary_div' hj hlabels)
    have hlabel := repeatedPairIndex_computableInPolyTime u i hc hd
      (ComputableInPolyTime.unary_mod' hj hlabels)
    exact repeatedTableBit_computableInPolyTime (constraintTable_computableInPolyTime.comp hw)
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' hedge (ComputableInPolyTime.unary_mul' hc hd)) hlabel)
  exact (decide_forall_fin_computableInPolyTime hpoint).of_enc_eq fun _ => rfl

theorem repeatedHeader_computableInPolyTime (i u : ℕ) :
    ComputableInPolyTime (fun w => header i w ^ u) encBits encUnary :=
  (ComputableInPolyTime.unary_pow u).comp (header_computableInPolyTime i)

theorem edges_computableInPolyTime (u : ℕ) : ComputableInPolyTime (edges u) encBits encBits :=
  ComputableInPolyTime.mapToBitsWithInput (f := fun w j => decide (edgeAccept u w j))
    (ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_mul' (repeatedHeader_computableInPolyTime 0 u)
        (repeatedHeader_computableInPolyTime 1 u)))
    (edgeAccept_computableInPolyTime u)

theorem constraints_computableInPolyTime (u : ℕ) :
    ComputableInPolyTime (constraints u) encBits encBits :=
  ComputableInPolyTime.mapToBitsWithInput (f := fun w j => decide (constraintAccept u w j))
    (ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mul' (repeatedHeader_computableInPolyTime 0 u)
          (repeatedHeader_computableInPolyTime 1 u))
        (ComputableInPolyTime.unary_mul' (repeatedHeader_computableInPolyTime 2 u)
          (repeatedHeader_computableInPolyTime 3 u))))
    (constraintAccept_computableInPolyTime u)

/-- The existing output word has a Frontier polynomial-time writer for each fixed repetition. -/
theorem encode_computableInPolyTime (u : ℕ) : ComputableInPolyTime (encode u) encBits encBits := by
  have hh (i : ℕ) : ComputableInPolyTime (fun w => List.replicate (header i w ^ u) true)
      encBits encBits :=
    (ComputableInPolyTime.bitsReplicate true).comp (repeatedHeader_computableInPolyTime i u)
  have hp {f g : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
      (hg : ComputableInPolyTime g encBits encBits) :
      ComputableInPolyTime (fun w => wirePair (f w) (g w)) encBits encBits :=
    wirePair_computableInPolyTime.comp (hf.prod hg)
  exact hp (hh 0) (hp (hh 1) (hp (hh 2) (hp (hh 3)
    (hp (edges_computableInPolyTime u) (constraints_computableInPolyTime u)))))

theorem header_zero_encode (G : UniqueGames.DKKMS.BundledGame) :
    header 0 G.encode = G.nA := by
  simp [header, suffix, UniqueGames.DKKMS.BundledGame.encode, UniqueGames.DKKMS.unary]

theorem header_one_encode (G : UniqueGames.DKKMS.BundledGame) :
    header 1 G.encode = G.nB := by
  simp [header, suffix, UniqueGames.DKKMS.BundledGame.encode, UniqueGames.DKKMS.unary]

theorem header_two_encode (G : UniqueGames.DKKMS.BundledGame) :
    header 2 G.encode = G.sA := by
  simp [header, suffix, Function.iterate_succ_apply,
    UniqueGames.DKKMS.BundledGame.encode, UniqueGames.DKKMS.unary]

theorem header_three_encode (G : UniqueGames.DKKMS.BundledGame) :
    header 3 G.encode = G.sB := by
  simp [header, suffix, Function.iterate_succ_apply,
    UniqueGames.DKKMS.BundledGame.encode, UniqueGames.DKKMS.unary]

theorem edgeTable_encode (G : UniqueGames.DKKMS.BundledGame) :
    edgeTable G.encode = G.edgeBits := by
  simp [edgeTable, suffix, Function.iterate_succ_apply, UniqueGames.DKKMS.BundledGame.encode]

theorem constraintTable_encode (G : UniqueGames.DKKMS.BundledGame) :
    constraintTable G.encode = G.constraintBits := by
  simp [constraintTable, suffix, Function.iterate_succ_apply, UniqueGames.DKKMS.BundledGame.encode]

theorem edgeAccept_encode_iff (G : BundledGame) (u : ℕ) {j : ℕ}
    (hj : j < G.nA ^ u * G.nB ^ u) :
    (repeatBundled G u).edgeBits.getD j false = true ↔ edgeAccept u G.encode j := by
  have hnB : 0 < G.nB ^ u := by
    rcases Nat.eq_zero_or_pos (G.nB ^ u) with h | h
    · rw [h, Nat.mul_zero] at hj; omega
    · exact h
  set a : Fin (G.nA ^ u) := ⟨j / G.nB ^ u, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj)⟩
    with ha
  set b : Fin (G.nB ^ u) := ⟨j % G.nB ^ u, Nat.mod_lt _ hnB⟩ with hb
  have haval : (a : ℕ) = j / G.nB ^ u := rfl
  have hbval : (b : ℕ) = j % G.nB ^ u := rfl
  have hidx : (a : ℕ) * (repeatBundled G u).nB + (b : ℕ) = j := by
    rw [haval, hbval]
    show j / G.nB ^ u * G.nB ^ u + j % G.nB ^ u = j
    rw [Nat.mul_comm]
    exact Nat.div_add_mod j (G.nB ^ u)
  have h1 := edgeBits_getD_coord (repeatBundled G u) a b
  rw [hidx] at h1
  have h1' : ((repeatBundled G u).edgeBits.getD j false = true)
      ↔ ((a, b) ∈ (repeatBundled G u).game.edges) := by
    rw [h1]; exact decide_eq_true_iff
  have h2 : ((a, b) ∈ (repeatBundled G u).game.edges)
      ↔ ∀ i : Fin u, (finFunctionFinEquiv.symm a i, finFunctionFinEquiv.symm b i)
          ∈ G.game.edges := by
    rw [repeatBundled_edges]
    exact mem_repeatEdges_image G u a b
  rw [edgeAccept, header_zero_encode, header_one_encode, edgeTable_encode]
  refine (h1'.trans h2).trans (forall_congr' fun i => ?_)
  have hA : digit G.nA (j / G.nB ^ u) (i : ℕ)
      = ((finFunctionFinEquiv.symm a i : Fin G.nA) : ℕ) := by
    rw [finFunctionFinEquiv_symm_apply_val, haval, digit]
  have hB : digit G.nB (j % G.nB ^ u) (i : ℕ)
      = ((finFunctionFinEquiv.symm b i : Fin G.nB) : ℕ) := by
    rw [finFunctionFinEquiv_symm_apply_val, hbval, digit]
  rw [hA, hB, edgeBits_getD_coord]
  exact decide_eq_true_iff.symm

theorem constraintAccept_encode_iff (G : BundledGame) (u : ℕ) {j : ℕ}
    (hj : j < G.nA ^ u * G.nB ^ u * (G.sA ^ u * G.sB ^ u)) :
    (repeatBundled G u).constraintBits.getD j false = true ↔ constraintAccept u G.encode j := by
  have hL : 0 < G.sA ^ u * G.sB ^ u := by
    rcases Nat.eq_zero_or_pos (G.sA ^ u * G.sB ^ u) with h | h
    · rw [h, Nat.mul_zero] at hj; omega
    · exact h
  have hsB : 0 < G.sB ^ u := by
    rcases Nat.eq_zero_or_pos (G.sB ^ u) with h | h
    · rw [h, Nat.mul_zero] at hL; omega
    · exact h
  have hnB : 0 < G.nB ^ u := by
    rcases Nat.eq_zero_or_pos (G.nB ^ u) with h | h
    · rw [h, Nat.mul_zero, Nat.zero_mul] at hj; omega
    · exact h
  have hej : j / (G.sA ^ u * G.sB ^ u) < G.nA ^ u * G.nB ^ u :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj)
  set a : Fin (G.nA ^ u) :=
    ⟨j / (G.sA ^ u * G.sB ^ u) / G.nB ^ u,
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (G.nB ^ u) (G.nA ^ u)]; exact hej)⟩ with ha
  set b : Fin (G.nB ^ u) := ⟨j / (G.sA ^ u * G.sB ^ u) % G.nB ^ u, Nat.mod_lt _ hnB⟩ with hb
  set α : Fin (G.sA ^ u) :=
    ⟨j % (G.sA ^ u * G.sB ^ u) / G.sB ^ u,
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (G.sB ^ u) (G.sA ^ u)]; exact Nat.mod_lt _ hL)⟩
    with hα
  set β : Fin (G.sB ^ u) := ⟨j % (G.sA ^ u * G.sB ^ u) % G.sB ^ u, Nat.mod_lt _ hsB⟩ with hβ
  have hidx : ((a : ℕ) * (repeatBundled G u).nB + (b : ℕ))
        * ((repeatBundled G u).sA * (repeatBundled G u).sB)
      + ((α : ℕ) * (repeatBundled G u).sB + (β : ℕ)) = j := by
    show (j / (G.sA ^ u * G.sB ^ u) / G.nB ^ u * G.nB ^ u
            + j / (G.sA ^ u * G.sB ^ u) % G.nB ^ u) * (G.sA ^ u * G.sB ^ u)
          + (j % (G.sA ^ u * G.sB ^ u) / G.sB ^ u * G.sB ^ u
            + j % (G.sA ^ u * G.sB ^ u) % G.sB ^ u) = j
    rw [Nat.mul_comm (j / (G.sA ^ u * G.sB ^ u) / G.nB ^ u),
      Nat.div_add_mod (j / (G.sA ^ u * G.sB ^ u)),
      Nat.mul_comm (j % (G.sA ^ u * G.sB ^ u) / G.sB ^ u),
      Nat.div_add_mod (j % (G.sA ^ u * G.sB ^ u)), Nat.mul_comm,
      Nat.div_add_mod j (G.sA ^ u * G.sB ^ u)]
  have h1 := constraintBits_getD_coord (repeatBundled G u) a b α β
  rw [hidx] at h1
  have h1' : ((repeatBundled G u).constraintBits.getD j false = true)
      ↔ ((α, β) ∈ (repeatBundled G u).game.constraint (a, b)) := by
    rw [h1]; exact decide_eq_true_iff
  have h2 : ((α, β) ∈ (repeatBundled G u).game.constraint (a, b))
      ↔ ∀ i : Fin u, (finFunctionFinEquiv.symm α i, finFunctionFinEquiv.symm β i)
          ∈ G.game.constraint (finFunctionFinEquiv.symm a i, finFunctionFinEquiv.symm b i) := by
    have hc := Games.LabelCover.mem_constraint_congr (repeatLabelCover G u) finFunctionFinEquiv
      finFunctionFinEquiv finFunctionFinEquiv finFunctionFinEquiv
      (finFunctionFinEquiv.symm a, finFunctionFinEquiv.symm b) α β
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hc
    refine hc.trans ?_
    exact mem_repeatLabelCover_constraint G u
      (finFunctionFinEquiv.symm a, finFunctionFinEquiv.symm b)
      (finFunctionFinEquiv.symm α, finFunctionFinEquiv.symm β)
  rw [constraintAccept, header_zero_encode, header_one_encode, header_two_encode,
    header_three_encode, constraintTable_encode]
  refine (h1'.trans h2).trans (forall_congr' fun i => ?_)
  have hA : digit G.nA (j / (G.sA ^ u * G.sB ^ u) / G.nB ^ u) (i : ℕ)
      = ((finFunctionFinEquiv.symm a i : Fin G.nA) : ℕ) := by
    rw [finFunctionFinEquiv_symm_apply_val, digit]
  have hB : digit G.nB (j / (G.sA ^ u * G.sB ^ u) % G.nB ^ u) (i : ℕ)
      = ((finFunctionFinEquiv.symm b i : Fin G.nB) : ℕ) := by
    rw [finFunctionFinEquiv_symm_apply_val, digit]
  have hC : digit G.sA (j % (G.sA ^ u * G.sB ^ u) / G.sB ^ u) (i : ℕ)
      = ((finFunctionFinEquiv.symm α i : Fin G.sA) : ℕ) := by
    rw [finFunctionFinEquiv_symm_apply_val, digit]
  have hD : digit G.sB (j % (G.sA ^ u * G.sB ^ u) % G.sB ^ u) (i : ℕ)
      = ((finFunctionFinEquiv.symm β i : Fin G.sB) : ℕ) := by
    rw [finFunctionFinEquiv_symm_apply_val, digit]
  rw [hA, hB, hC, hD, constraintBits_getD_coord]
  exact decide_eq_true_iff.symm


theorem edges_encode (u : ℕ) (G : UniqueGames.DKKMS.BundledGame) :
    edges u G.encode = (repeatBundled G u).edgeBits := by
  apply List.ext_getElem
  · simp [edges, header_zero_encode, header_one_encode,
      UniqueGames.DKKMS.BundledGame.edgeBits, repeatBundled]
  · intro j hj hj'
    have hbound : j < G.nA ^ u * G.nB ^ u := by
      simpa only [edges, List.length_map, List.length_range, header_zero_encode,
        header_one_encode] using hj
    simp only [edges, List.getElem_map, List.getElem_range]
    rw [← List.getD_eq_getElem _ false hj']
    exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (edgeAccept_encode_iff G u hbound).symm)

theorem constraints_encode (u : ℕ) (G : UniqueGames.DKKMS.BundledGame) :
    constraints u G.encode = (repeatBundled G u).constraintBits := by
  apply List.ext_getElem
  · simp [constraints, header_zero_encode, header_one_encode, header_two_encode,
      header_three_encode, UniqueGames.DKKMS.BundledGame.constraintBits, repeatBundled]
  · intro j hj hj'
    have hbound : j < G.nA ^ u * G.nB ^ u * (G.sA ^ u * G.sB ^ u) := by
      simpa only [constraints, List.length_map, List.length_range, header_zero_encode,
        header_one_encode, header_two_encode, header_three_encode] using hj
    simp only [constraints, List.getElem_map, List.getElem_range]
    rw [← List.getD_eq_getElem _ false hj']
    exact Bool.eq_iff_iff.mpr
      (decide_eq_true_iff.trans (constraintAccept_encode_iff G u hbound).symm)

/-- The writer outputs the encoding of the repeated game `repeatBundled G u` for every encoded
game `G`. -/
theorem encode_eq (u : ℕ) (G : UniqueGames.DKKMS.BundledGame) :
    encode u G.encode = (repeatBundled G u).encode := by
  simp only [encode, header_zero_encode, header_one_encode, header_two_encode,
    header_three_encode, edges_encode, constraints_encode]
  rfl

theorem repeatBundled_computableInPolyTime (u : ℕ) :
    ComputableInPolyTime (fun G => repeatBundled G u)
      bundledGameEncoding.embedding bundledGameEncoding.embedding := by
  have hwire : ComputableInPolyTime BundledGame.encode bundledGameEncoding.embedding encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact ((encode_computableInPolyTime u).comp hwire).of_enc_eq fun G => (encode_eq u G).symm

end Hardness.FourToOne.RepeatedEncoder
