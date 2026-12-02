import UniqueGames.DKKMS.WirePair
import PCP.HarshaSudan.Encoded.FrontierTableRead
import PCP.HarshaSudan.Inner.ComposedVerifier
import PCP.HarshaSudan.BitIndex

/-!
# Reading the inner verifier's random tables from the tape

The inner random tape of the composed verifier holds the `p` tables `fᵢ` on `Answer a` followed
by five tables on `Fin p → Answer a`, laid out by `fsIndex` and `bsIndex` (`innerTapeEquiv`).
`composedFsBitProgram` and `composedBsBitProgram` read the cell of such a table at a given answer
word or answer tuple. The table widths `2 ^ a` and `2 ^ (p a)` are computed with the tape
length as a cap, so the programs are polynomial time on all inputs, and the `_reflect` lemmas
show they are exact on well-formed inputs.
-/

namespace PCP.HarshaSudan
section
open UniqueGames.DKKMS


/-- The cell `fᵢ(x)` of the inner random tape. The input is `wirePair innerTape (wirePair x i)`, with `x`
an answer word and `i` in unary (`composedFsBitProgram_reflect`). -/
def composedFsBitProgram (z : List Bool) : List Bool :=
  let tape := wirePairPrefix z
  let query := wirePairSuffix z
  [frontierComposedFsBit tape (wirePairPrefix query) (wirePairSuffix query).length]


theorem frontierComposedFsBit_eq_program (tape word : List Bool) (prover : ℕ) :
    [frontierComposedFsBit tape word prover] =
      composedFsBitProgram (wirePair tape (wirePair word (List.replicate prover false))) := by
  simp only [composedFsBitProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate]


theorem composedFsBitProgram_reflect {p a : ℕ} (hp : 1 ≤ p)
    (R : RandTape (innerBits p a)) (i : Fin p) (x : Answer a) :
    composedFsBitProgram (wirePair (List.ofFn R)
      (wirePair (List.ofFn x) (List.replicate i.val false))) =
      [(innerTapeEquiv p a R).1 (i,x)] := by
  have hcap : 2^a ≤ innerBits p a := by
    change 2^a ≤ p*2^a+5*2^(p*a)
    exact (Nat.le_mul_of_pos_left _ hp).trans (Nat.le_add_right _ _)
  have hidx : Cslib.BitString.binaryValue (List.ofFn x) < 2^a := by
    rw [← boolFunIndex_val_eq_binaryValue]
    exact (boolFunIndex a x).isLt
  rw [← frontierComposedFsBit_eq_program]
  simp only [frontierComposedFsBit, List.length_ofFn, Nat.min_eq_right hcap,
    Nat.min_eq_right ((Nat.le_of_lt hidx).trans hcap)]
  rw [innerTapeEquiv_fs_coordinate]
  have haddr : ((fsIndex p a).symm (i,x)).val = i.val*2^a+Cslib.BitString.binaryValue (List.ofFn x) := by
    change (boolFunIndex a x).val + 2^a*i.val = _
    rw [boolFunIndex_val_eq_binaryValue]
    ring
  have hb : i.val*2^a+Cslib.BitString.binaryValue (List.ofFn x) < innerBits p a := by
    rw [← haddr]
    exact lt_of_lt_of_le ((fsIndex p a).symm (i,x)).isLt (Nat.le_add_right _ _)
  have ht : i.val * 2 ^ a + Cslib.BitString.binaryValue (List.ofFn x) <
      (List.ofFn R).length := by simpa only [List.length_ofFn] using hb
  rw [List.getD_eq_getElem _ _ ht]
  simp only [List.getElem_ofFn]
  congr 2
  apply Fin.ext
  exact haddr.symm

/-- Flattening a tuple of answers in row-major order agrees with `finProdFinEquiv`. -/
theorem jointAnswerWord_eq_ofFn {p a : ℕ} (x : Fin p → Answer a) :
    List.ofFn (fun j : Fin (p*a) =>
      x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) =
      (List.ofFn fun i : Fin p => List.ofFn (x i)).flatten := by
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have he : (⟨i.val*a+j.val, by
      have hh := (finProdFinEquiv (i,j)).isLt
      simpa only [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm] using hh⟩ : Fin (p*a)) =
      finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val*a+j.val = j.val+a*i.val
    ring
  rw [he, Equiv.symm_apply_apply]

theorem bsFunctionIndex_val_eq_binaryValue_flatten {p a : ℕ} (x : Fin p → Answer a) :
    ((bsFunctionIndex p a).symm x).val =
      Cslib.BitString.binaryValue ((List.ofFn fun i : Fin p => List.ofFn (x i)).flatten) := by
  change (boolFunIndex (p*a) (fun j =>
    x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)).val = _
  rw [boolFunIndex_val_eq_binaryValue, jointAnswerWord_eq_ofFn]

/-- The cell at the answer tuple `x` of the `j`-th of the five full-answer tables of the inner
random tape. The input is `wirePair innerTape (wirePair a (wirePair x j))`, with `x` the concatenated answer
tuple and `a`, `j` in unary (`composedBsBitProgram_reflect`). -/
def composedBsBitProgram (p : ℕ) (z : List Bool) : List Bool :=
  let tape := wirePairPrefix z
  let query := wirePairSuffix z
  let address := wirePairSuffix query
  [frontierComposedBsBit p tape (wirePairPrefix query).length
    (wirePairPrefix address) (wirePairSuffix address).length]


theorem frontierComposedBsBit_eq_program (p : ℕ) (tape : List Bool) (a : ℕ)
    (word : List Bool) (table : ℕ) :
    [frontierComposedBsBit p tape a word table] =
      composedBsBitProgram p (wirePair tape (wirePair (List.replicate a false)
        (wirePair word (List.replicate table false)))) := by
  simp only [composedBsBitProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate]


theorem composedBsBitProgram_reflect {p a : ℕ} (hp : 1 ≤ p)
    (R : RandTape (innerBits p a)) (j : Fin 5) (x : Fin p → Answer a) :
    composedBsBitProgram p (wirePair (List.ofFn R)
      (wirePair (List.replicate a false)
        (wirePair (List.ofFn fun i : Fin p => List.ofFn (x i)).flatten
          (List.replicate j.val false)))) =
      [(innerTapeEquiv p a R).2 (j,x)] := by
  let word := (List.ofFn fun i : Fin p => List.ofFn (x i)).flatten
  have hwlen : word.length = p*a := by simp [word, List.length_flatten, List.sum_ofFn]
  have hcapA : 2^a ≤ innerBits p a :=
    (Nat.le_mul_of_pos_left _ hp).trans (Nat.le_add_right _ _)
  have hcapB : 2^(p*a) ≤ innerBits p a := by
    change 2^(p*a) ≤ p*2^a+5*2^(p*a)
    omega
  have hidx : Cslib.BitString.binaryValue word < 2^(p*a) := by
    rw [← bsFunctionIndex_val_eq_binaryValue_flatten]
    exact ((bsFunctionIndex p a).symm x).isLt
  change composedBsBitProgram p (wirePair (List.ofFn R)
    (wirePair (List.replicate a false) (wirePair word (List.replicate j.val false)))) = _
  rw [← frontierComposedBsBit_eq_program]
  simp only [frontierComposedBsBit, List.length_ofFn, hwlen, Nat.min_eq_right hcapA,
    Nat.min_eq_right hcapB, Nat.min_eq_right ((Nat.le_of_lt hidx).trans hcapB)]
  rw [innerTapeEquiv_bs_coordinate]
  have haddr : ((bsIndex p a).symm (j,x)).val = j.val*2^(p*a)+Cslib.BitString.binaryValue word := by
    change ((bsFunctionIndex p a).symm x).val+2^(p*a)*j.val = _
    rw [bsFunctionIndex_val_eq_binaryValue_flatten]
    dsimp [word]
    ring
  have hb : p*2^a+j.val*2^(p*a)+Cslib.BitString.binaryValue word < innerBits p a := by
    have hh := ((bsIndex p a).symm (j,x)).isLt
    rw [haddr] at hh
    change p*2^a+j.val*2^(p*a)+Cslib.BitString.binaryValue word < p*2^a+5*2^(p*a)
    omega
  have ht : p * 2 ^ a + j.val * 2 ^ (p * a) + Cslib.BitString.binaryValue word <
      (List.ofFn R).length := by simpa only [List.length_ofFn] using hb
  rw [List.getD_eq_getElem _ _ ht]
  simp only [List.getElem_ofFn]
  congr 2
  apply Fin.ext
  change p*2^a+j.val*2^(p*a)+Cslib.BitString.binaryValue word = p*2^a+((bsIndex p a).symm (j,x)).val
  rw [haddr]
  omega

end
end PCP.HarshaSudan

