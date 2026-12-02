import PCP.HarshaSudan.Encoded.ComposedTupleCode
import PCP.HarshaSudan.Encoded.ComposedTableRead
import PCP.HarshaSudan.Encoded.MIP.TailRank

/-!
# Answer tuples in their `Encodable` order

For every number `p` of provers and answer width `a`, the list `Encodable.sortedUniv` of answer
tuples `Fin p → Answer a` (sorted by `Encodable.encode`) is the enumeration by the little-endian
value of the concatenated answer bits (`sortedUniv_parentTuple_eq_littleIndex`). This lets a
polynomial-time program enumerate answer tuples in the `Encodable` order with a binary counter;
the order matters because it determines the canonical representative chosen by folding.
-/

namespace PCP.HarshaSudan
section
open Cslib.BitString (lsbValue lsbValue_append)

theorem ofDigits_two_bool (xs : List Bool) :
    Nat.ofDigits 2 (xs.map Bool.toNat) = lsbValue xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [Nat.ofDigits, lsbValue, ih]

theorem indexedTupleCode_bool_lt_iff (s : ℕ) (xs ys : List Bool)
    (hlen : xs.length=ys.length) :
    indexedTupleCode s (xs.map Bool.toNat) < indexedTupleCode s (ys.map Bool.toNat) ↔
      lsbValue xs < lsbValue ys := by
  let f : Fin 2 → ℕ := Fin.val
  have hb (i : Fin 2) : 0 ≤ f i ∧ f i ≤ 1 := by dsimp [f]; omega
  have hh := indexedTupleCode_lt_iff_ofDigits 0 1 (by decide) f (fun _ _ h => h) hb
    xs.length s (xs.map finTwoEquiv.symm) (ys.map finTwoEquiv.symm)
    (by simp) (by simp [hlen])
  have he (b : Bool) : (finTwoEquiv.symm b).val = b.toNat := by cases b <;> rfl
  dsimp only [f] at hh
  simpa only [List.map_map, Function.comp_def, he, ofDigits_two_bool] using hh

theorem encode_bool_eq_toNat (b : Bool) : Encodable.encode b = b.toNat := by cases b <;> rfl

/-- On single answers, the `Encodable` order is the order of little-endian values. -/
theorem encode_answer_lt_iff {a : ℕ} (x y : Answer a) :
    Encodable.encode x < Encodable.encode y ↔ lsbValue (List.ofFn x) < lsbValue (List.ofFn y) := by
  rw [encode_fin_pi_eq_indexedTupleCode, encode_fin_pi_eq_indexedTupleCode]
  simp only [encode_bool_eq_toNat]
  simpa only [List.map_ofFn, Function.comp_def] using
    indexedTupleCode_bool_lt_iff 0 (List.ofFn x) (List.ofFn y) (by simp)

/-- The index of an answer word by its little-endian value `lsbValue (List.ofFn x)`
(`littleAnswerIndex_val`). -/
def littleAnswerIndex (a : ℕ) : Answer a ≃ Fin (2^a) :=
  (Equiv.arrowCongr
    { toFun := Fin.rev, invFun := Fin.rev,
      left_inv := Fin.rev_involutive, right_inv := Fin.rev_involutive }
    (Equiv.refl Bool)).trans
    (boolFunIndex a)

theorem littleAnswerIndex_val {a : ℕ} (x : Answer a) :
    (littleAnswerIndex a x).val = lsbValue (List.ofFn x) := by
  change (boolFunIndex a (fun i => x i.rev)).val = _
  rw [boolFunIndex_val_eq_binaryValue, Cslib.BitString.lsbValue_eq_binaryValue_reverse]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp
    congr 1
    apply Fin.ext
    simp only [Fin.val_rev]
    have hi : i < a := by simpa only [List.length_reverse, List.length_ofFn] using hi'
    omega

theorem natPair_le_mono {a b c d : ℕ} (hac : a ≤ c) (hbd : b ≤ d) :
    Nat.pair a b ≤ Nat.pair c d := by
  exact ((show StrictMono (fun k => Nat.pair k b) from
    fun _ _ h => Nat.pair_lt_pair_left b h).monotone hac).trans
      ((show StrictMono (Nat.pair c) from fun _ _ h => Nat.pair_lt_pair_right c h).monotone hbd)

theorem indexedTupleCode_bool_bounds (s : ℕ) (xs : List Bool) :
    indexedTupleCode s (List.replicate xs.length 0) ≤ indexedTupleCode s (xs.map Bool.toNat) ∧
    indexedTupleCode s (xs.map Bool.toNat) ≤ indexedTupleCode s (List.replicate xs.length 1) := by
  induction xs generalizing s with
  | nil => simp [indexedTupleCode]
  | cons x xs ih =>
    have hh := ih (s+1)
    have hb : 0 ≤ x.toNat ∧ x.toNat ≤ 1 := by cases x <;> decide
    simp only [List.length_cons, List.replicate_succ, List.map_cons, indexedTupleCode]
    exact ⟨Nat.add_le_add_right
      (natPair_le_mono (natPair_le_mono le_rfl hb.1) hh.1) 1,
      Nat.add_le_add_right (natPair_le_mono (natPair_le_mono le_rfl hb.2) hh.2) 1⟩

theorem indexedTupleCode_bool_max_lt_min_sq (s n : ℕ) (hn : 1 ≤ n)
    (hgood : 1 ≤ s ∨ 2 ≤ n) :
    indexedTupleCode s (List.replicate n 1) <
      (indexedTupleCode s (List.replicate n 0))^2 := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hs : 1 ≤ s := by omega
      have hzero : Nat.pair s 0 = s*s+s := by simp [Nat.pair]
      have hone : Nat.pair s 1 = s*s+s+1 := by
        rw [Nat.pair, ite_eq_right (by omega)]
      simp only [List.replicate_succ, List.replicate_zero, indexedTupleCode, hzero, hone]
      have hz (a : ℕ) : Nat.pair a 0 = a*a+a := by simp [Nat.pair]
      rw [hz, hz]
      have hs2 : 2 ≤ s*s+s := by nlinarith
      have htwo : (s*s+s+1)*(s*s+s+1)+(s*s+s+1)+1 <
          2*((s*s+s)*(s*s+s)+(s*s+s)+1) := by nlinarith
      nlinarith only [hs2, htwo]
    | succ n =>
      have ht := ih (s+1) (by omega) (Or.inl (by omega))
      let lo := indexedTupleCode (s+1) (List.replicate (n+1) 0)
      let hi := indexedTupleCode (s+1) (List.replicate (n+1) 1)
      have ht' : hi < lo^2 := ht
      have hhead : Nat.pair s 1 < lo := by
        have hl := indexedTupleCode_cons_lower (s+1) 0 0 (List.replicate n 0) le_rfl
        have hh := indexedPair_lt_next_code s 0 1 (by decide)
        exact hh.trans_le hl
      have hlo : lo ≤ lo^2 := by simpa only [pow_two] using Nat.le_mul_self lo
      have hsq : hi^2 ≤ (lo^2)^2 := Nat.pow_le_pow_left ht'.le 2
      have he : hi^2+Nat.pair s 1+1 < (lo^2+1)^2 := by
        nlinarith only [hsq, hhead, hlo]
      have hl : lo^2+1 ≤ lo^2+Nat.pair s 0+1 := by omega
      have hp := Nat.pow_le_pow_left hl 2
      simp only [List.replicate_succ, indexedTupleCode]
      change Nat.pair (Nat.pair s 1) hi+1 < (Nat.pair (Nat.pair s 0) lo+1)^2
      have hhead0 : Nat.pair s 0 < lo :=
        (natPair_le_mono le_rfl (by omega : 0 ≤ 1)).trans_lt hhead
      have hle : lo ≤ hi := by
        have hh := (indexedTupleCode_bool_bounds (s+1) (List.replicate (n+1) true)).1
        simpa only [List.length_replicate, List.map_replicate, Bool.toNat_true] using hh
      have hphi : Nat.pair (Nat.pair s 1) hi = hi^2+Nat.pair s 1 := by
        rw [Nat.pair, ite_eq_left (hhead.trans_le hle), pow_two]
      have hplo : Nat.pair (Nat.pair s 0) lo = lo^2+Nat.pair s 0 := by
        rw [Nat.pair, ite_eq_left hhead0, pow_two]
      rw [hphi, hplo]
      exact he.trans_le hp

/-- The codes of all answers in `Answer a` lie between the codes `m` and `M` of the all-zero and
all-one words, and `M ≤ pair 1 m`: the hypotheses of `indexedTupleCode_lt_iff_ofDigits`. -/
theorem answerCode_envelope (a : ℕ) :
    let m := indexedTupleCode 0 (List.replicate a 0)
    let M := indexedTupleCode 0 (List.replicate a 1)
    M ≤ Nat.pair 1 m ∧ ∀ x : Answer a, m ≤ Encodable.encode x ∧ Encodable.encode x ≤ M := by
  dsimp only
  constructor
  · rcases a with (_ | _ | a)
    · norm_num [indexedTupleCode, Nat.pair]
    · norm_num [indexedTupleCode, Nat.pair]
    · have hh := indexedTupleCode_bool_max_lt_min_sq 0 (a+2) (by omega) (Or.inr (by omega))
      refine hh.le.trans ?_
      rw [Nat.pair]
      split_ifs <;> nlinarith
  · intro x
    rw [encode_fin_pi_eq_indexedTupleCode]
    simp only [encode_bool_eq_toNat]
    have hh := indexedTupleCode_bool_bounds 0 (List.ofFn x)
    simpa only [List.length_ofFn, List.map_ofFn, Function.comp_def] using hh

theorem ofDigits_littleAnswer_eq_flatten {p a : ℕ} (x : Fin p → Answer a) :
    Nat.ofDigits (2^a) (List.ofFn fun i : Fin p => (littleAnswerIndex a (x i)).val) =
      lsbValue ((List.ofFn fun i : Fin p => List.ofFn (x i)).flatten) := by
  induction p with
  | zero => simp [lsbValue]
  | succ p ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [Nat.ofDigits_cons, List.flatten_cons]
    rw [lsbValue_append, List.length_ofFn, littleAnswerIndex_val, ih]

/-- On answer tuples, the `Encodable` order is the order of the little-endian value of the
concatenated answer bits. -/
theorem encode_parentTuple_lt_iff {p a : ℕ} (x y : Fin p → Answer a) :
    Encodable.encode x < Encodable.encode y ↔
      lsbValue ((List.ofFn fun i : Fin p => List.ofFn (x i)).flatten) <
      lsbValue ((List.ofFn fun i : Fin p => List.ofFn (y i)).flatten) := by
  rw [encode_fin_pi_eq_indexedTupleCode, encode_fin_pi_eq_indexedTupleCode]
  obtain ⟨hM,hbound⟩ := answerCode_envelope a
  let f : Fin (2^a) → ℕ := fun j => Encodable.encode ((littleAnswerIndex a).symm j)
  have hidx (j : Fin (2^a)) :
      lsbValue (List.ofFn ((littleAnswerIndex a).symm j)) = j.val := by
    rw [← littleAnswerIndex_val, Equiv.apply_symm_apply]
  have hf : StrictMono f := by
    intro i j hij
    change Encodable.encode ((littleAnswerIndex a).symm i) <
      Encodable.encode ((littleAnswerIndex a).symm j)
    rw [encode_answer_lt_iff, hidx, hidx]
    exact hij
  have hh := indexedTupleCode_lt_iff_ofDigits _ _ hM f hf
    (fun i => hbound ((littleAnswerIndex a).symm i)) p 0
    (List.ofFn fun i => littleAnswerIndex a (x i))
    (List.ofFn fun i => littleAnswerIndex a (y i)) (by simp) (by simp)
  simpa only [List.map_ofFn, Function.comp_def, f, Equiv.symm_apply_apply,
    ofDigits_littleAnswer_eq_flatten] using hh

/-- The index of an answer tuple by the little-endian value of its concatenated answer bits
(`parentTupleLittleIndex_val`). -/
def parentTupleLittleIndex (p a : ℕ) : (Fin p → Answer a) ≃ Fin (2^(p*a)) :=
  (Equiv.curry (Fin p) (Fin a) Bool).symm.trans
    ((Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool)).trans
      (littleAnswerIndex (p*a)))

theorem parentTupleLittleIndex_val {p a : ℕ} (x : Fin p → Answer a) :
    (parentTupleLittleIndex p a x).val =
      lsbValue ((List.ofFn fun i : Fin p => List.ofFn (x i)).flatten) := by
  change (littleAnswerIndex (p*a) (fun j =>
    x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)).val = _
  rw [littleAnswerIndex_val, jointAnswerWord_eq_ofFn]

theorem parentTupleLittleIndex_encode_strictMono (p a : ℕ) :
    StrictMono (fun j => Encodable.encode ((parentTupleLittleIndex p a).symm j)) := by
  intro i j hij
  rw [encode_parentTuple_lt_iff, ← parentTupleLittleIndex_val,
    ← parentTupleLittleIndex_val, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact hij

/-- The `Encodable` enumeration of answer tuples is the enumeration by `parentTupleLittleIndex`. -/
theorem sortedUniv_parentTuple_eq_littleIndex (p a : ℕ) :
    Encodable.sortedUniv (Fin p → Answer a) = List.ofFn (parentTupleLittleIndex p a).symm := by
  classical
  have hn : (List.ofFn (parentTupleLittleIndex p a).symm).Nodup :=
    List.nodup_ofFn.mpr (parentTupleLittleIndex p a).symm.injective
  have hu : (List.ofFn (parentTupleLittleIndex p a).symm).toFinset = Finset.univ := by
    ext x
    simp only [List.mem_toFinset, List.mem_ofFn, Finset.mem_univ, iff_true]
    exact ⟨parentTupleLittleIndex p a x, (parentTupleLittleIndex p a).symm_apply_apply x⟩
  have hs : (List.ofFn (parentTupleLittleIndex p a).symm).Pairwise
      (Encodable.encode' (Fin p → Answer a) ⁻¹'o (· ≤ ·)) := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    exact (parentTupleLittleIndex_encode_strictMono p a hij).le
  have hh := (List.toFinset_sort (Encodable.encode' (Fin p → Answer a) ⁻¹'o (· ≤ ·)) hn).mpr hs
  rw [hu] at hh
  exact hh

theorem parentTupleLittleIndex_lowBits {p a : ℕ} (j : Fin (2 ^ (p * a))) :
    (List.ofFn fun i : Fin p => List.ofFn ((parentTupleLittleIndex p a).symm j i)).flatten =
      Cslib.BitString.lowBits (p * a) j.val := by
  let word := (List.ofFn fun i : Fin p =>
    List.ofFn ((parentTupleLittleIndex p a).symm j i)).flatten
  have hlen : word.length = p * a := by simp [word, List.length_flatten, List.sum_ofFn]
  have hvalue : Cslib.BitString.lsbValue word = j.val := by
    rw [← parentTupleLittleIndex_val, Equiv.apply_symm_apply]
  simpa only [hlen, hvalue] using (Cslib.BitString.lowBits_lsbValue word).symm

end
end PCP.HarshaSudan

