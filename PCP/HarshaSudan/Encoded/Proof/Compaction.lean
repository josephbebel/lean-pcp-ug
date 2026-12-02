import PCP.HarshaSudan.Encoded.Proof.ReadBlock
import Mathlib.Data.Finset.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends

/-!
# Dense addresses for proof keys

A proof is indexed by keys `key 0, …, key (n-1)` that may repeat. This file assigns each distinct
key a dense address in `[0, N)`, where `N` is the number of distinct keys: the address of a key is
the number of distinct keys whose first occurrence comes before its own first occurrence
(`proofKeyAddress`). Addresses are injective on keys (`proofKeyAddress_eq_iff`), and for every
assignment of `w`-bit answers to keys, `proofKeyTable` is a proof of length exactly `N * w` in
which block `proofKeyAddress (key i)` is the answer to `key i` (`proofReadBlock_table`). When `n`
and `key` are polynomial-time computable, so are the first occurrence, the count `N` and the
address, by bounded search and counting in Frontier.
-/

namespace PCP.HarshaSudan

/-- The index of the first occurrence of `q` among `key 0, …, key (n-1)` (equal to `n` if `q` does
not occur). -/
def proofKeyFirst {α : Type*} [DecidableEq α] (n : ℕ) (key : ℕ → α) (q : α) : ℕ :=
  (List.range n).findIdx fun i => decide (key i=q)

/-- The indices `i < n` that are first occurrences of their key `key i`; one per distinct key. -/
def proofKeyRepresentatives {α : Type*} [DecidableEq α] (n : ℕ) (key : ℕ → α) : Finset ℕ :=
  (Finset.range n).filter fun i => proofKeyFirst n key (key i)=i

/-- The dense address of the key `q`: the number of first occurrences that come before the first
occurrence of `q`. -/
def proofKeyAddress {α : Type*} [DecidableEq α] (n : ℕ) (key : ℕ → α) (q : α) : ℕ :=
  ((proofKeyRepresentatives n key).filter fun i => i < proofKeyFirst n key q).card

theorem proofKeyFirst_spec {α : Type*} [DecidableEq α] (n : ℕ) (key : ℕ → α)
    {i : ℕ} (hi : i < n) :
    proofKeyFirst n key (key i) ≤ i ∧ key (proofKeyFirst n key (key i))=key i := by
  have hlt : (List.range n).findIdx (fun j => decide (key j=key i)) < (List.range n).length :=
    List.findIdx_lt_length.mpr ⟨i,List.mem_range.mpr hi,by simp⟩
  have hspec := (List.findIdx_eq hlt).mp rfl
  simp only [List.getElem_range,decide_eq_true_eq,decide_eq_false_iff_not] at hspec
  refine ⟨?_,hspec.1⟩
  change (List.range n).findIdx (fun j => decide (key j=key i)) ≤ i
  by_contra h
  exact hspec.2 i (by omega) rfl

theorem proofKeyFirst_mem {α : Type*} [DecidableEq α] (n : ℕ) (key : ℕ → α)
    {i : ℕ} (hi : i < n) :
    proofKeyFirst n key (key i) ∈ proofKeyRepresentatives n key := by
  obtain ⟨hle,hkey⟩ := proofKeyFirst_spec n key hi
  simp only [proofKeyRepresentatives,Finset.mem_filter,Finset.mem_range]
  exact ⟨hle.trans_lt hi,by rw [hkey]⟩

/-- The number of elements of `s` below `i ∈ s` is the index of `i` in the increasing enumeration
of `s`. -/
theorem proofKeyPrefix_rank (s : Finset ℕ) (i : s) :
    (s.filter fun j => j < i.val).card = ((s.orderIsoOfFin rfl).symm i).val := by
  let e := s.orderIsoOfFin rfl
  let k := e.symm i
  have hcard : (Finset.range k.val).card=(s.filter fun j => j < i.val).card := by
    apply Finset.card_bij (fun j hj => (e ⟨j,(Finset.mem_range.mp hj).trans k.isLt⟩).val)
    · intro j hj
      have hjk : (⟨j,(Finset.mem_range.mp hj).trans k.isLt⟩ : Fin s.card) < k := Finset.mem_range.mp hj
      refine Finset.mem_filter.mpr ⟨(e _).property,?_⟩
      have h := e.strictMono hjk
      change (e _).val < (e k).val at h
      simpa only [k,e.apply_symm_apply] using h
    · intro j hj l hl h
      have heq := e.injective (Subtype.ext h)
      exact congrArg Fin.val heq
    · intro j hj
      obtain ⟨hjs,hji⟩ := Finset.mem_filter.mp hj
      let rank := e.symm ⟨j,hjs⟩
      have hrank : rank < k := e.symm.strictMono hji
      refine ⟨rank.val,Finset.mem_range.mpr hrank,?_⟩
      change (e rank).val=j
      exact congrArg Subtype.val (e.apply_symm_apply ⟨j,hjs⟩)
  simpa only [Finset.card_range] using hcard.symm

theorem proofKeyAddress_lt {α : Type*} [DecidableEq α] (n : ℕ) (key : ℕ → α)
    {i : ℕ} (hi : i < n) : proofKeyAddress n key (key i) < (proofKeyRepresentatives n key).card := by
  rw [proofKeyAddress,proofKeyPrefix_rank _ ⟨_,proofKeyFirst_mem n key hi⟩]
  exact ((proofKeyRepresentatives n key).orderIsoOfFin rfl).symm ⟨_,proofKeyFirst_mem n key hi⟩ |>.isLt

theorem proofKeyAddress_eq_iff {α : Type*} [DecidableEq α] (n : ℕ) (key : ℕ → α)
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    proofKeyAddress n key (key i)=proofKeyAddress n key (key j) ↔ key i=key j := by
  constructor
  · intro h
    have hfi := proofKeyFirst_mem n key hi
    have hfj := proofKeyFirst_mem n key hj
    rw [proofKeyAddress,proofKeyAddress,proofKeyPrefix_rank _ ⟨_,hfi⟩,
      proofKeyPrefix_rank _ ⟨_,hfj⟩] at h
    have heq := ((proofKeyRepresentatives n key).orderIsoOfFin rfl).symm.injective (Fin.ext h)
    have hfirst := congrArg Subtype.val heq
    exact (proofKeyFirst_spec n key hi).2.symm.trans
      ((congrArg key hfirst).trans (proofKeyFirst_spec n key hj).2)
  · intro h
    rw [h]

theorem proofKeyRepresentatives_card {α : Type*} [DecidableEq α] (n : ℕ) (key : ℕ → α) :
    (proofKeyRepresentatives n key).card=((Finset.range n).image key).card := by
  have himage : (proofKeyRepresentatives n key).image key=(Finset.range n).image key := by
    apply Finset.Subset.antisymm
    · exact Finset.image_subset_image (Finset.filter_subset _ _)
    · intro q hq
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_image.mpr ⟨_,proofKeyFirst_mem n key (Finset.mem_range.mp hi),
        (proofKeyFirst_spec n key (Finset.mem_range.mp hi)).2⟩
  rw [← himage]
  symm
  apply Finset.card_image_iff.mpr
  intro i hi j hj h
  have hfi := (Finset.mem_filter.mp hi).2
  have hfj := (Finset.mem_filter.mp hj).2
  rw [← hfi,← hfj,h]

/-- The compacted proof: the `w`-bit answers `answer (key i)` to the distinct keys, concatenated in
the order of their first occurrences. -/
def proofKeyTable {α : Type*} [DecidableEq α] (n : ℕ) (key : ℕ → α) (w : ℕ)
    (answer : α → Fin w → Bool) : List Bool :=
  (List.ofFn fun j : Fin (proofKeyRepresentatives n key).card =>
    List.ofFn (answer (key (((proofKeyRepresentatives n key).orderIsoOfFin rfl) j).val))).flatten

theorem proofKeyTable_length {α : Type*} [DecidableEq α] (n : ℕ) (key : ℕ → α) (w : ℕ)
    (answer : α → Fin w → Bool) :
    (proofKeyTable n key w answer).length=(proofKeyRepresentatives n key).card*w := by
  simp [proofKeyTable,List.length_flatten,Function.comp_def]

theorem proofKeyTable_read {α : Type*} [DecidableEq α] (n : ℕ) (key : ℕ → α) (w : ℕ)
    (answer : α → Fin w → Bool) {i : ℕ} (hi : i < n) :
    ((proofKeyTable n key w answer).drop (proofKeyAddress n key (key i)*w)).take w=
      List.ofFn (answer (key i)) := by
  let s := proofKeyRepresentatives n key
  let e := s.orderIsoOfFin rfl
  let f : s := ⟨proofKeyFirst n key (key i),proofKeyFirst_mem n key hi⟩
  let rank := e.symm f
  have haddr : proofKeyAddress n key (key i)=rank.val := proofKeyPrefix_rank s f
  rw [haddr]
  have block_slice (blocks : List (List Bool)) (width : ∀ b ∈ blocks, b.length = w)
      (j : ℕ) (hj : j < blocks.length) :
      ((blocks.flatten.drop (j * w)).take w) = blocks[j] := by
    induction blocks generalizing j with
    | nil => simp at hj
    | cons b bs ih =>
      have hb := width b (List.mem_cons_self ..)
      cases j with
      | zero => simpa only [Nat.zero_mul, List.drop_zero, List.flatten_cons,
          List.getElem_cons_zero, ← hb] using (List.take_left (l₁ := b) (l₂ := bs.flatten))
      | succ j =>
        have hskip : (j + 1) * w = b.length + j * w := by rw [Nat.succ_mul, hb, Nat.add_comm]
        rw [hskip, List.flatten_cons, ← List.drop_drop, List.drop_left]
        exact ih (fun b hm => width b (List.mem_cons_of_mem _ hm)) j (by simpa using hj)
  have hblock := block_slice
    (List.ofFn fun j : Fin s.card => List.ofFn (answer (key (e j).val)))
    (by
      intro b hb
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
      exact List.length_ofFn) rank.val
    (by simpa only [List.length_ofFn] using rank.isLt)
  simp only [List.getElem_ofFn] at hblock
  change _=List.ofFn (answer (key i))
  rw [show proofKeyTable n key w answer=(List.ofFn fun j : Fin s.card =>
    List.ofFn (answer (key (e j).val))).flatten from rfl,hblock]
  rw [e.apply_symm_apply]
  exact congrArg (fun q => List.ofFn (answer q)) (proofKeyFirst_spec n key hi).2


open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem proofKeyFirst_computableInPolyTime {α β : Type} [DecidableEq β]
    {enc : α ↪ List Bool} {encKey : β ↪ List Bool}
    {n : α → ℕ} {key : α → ℕ → β} {query : α → β}
    (hn : ComputableInPolyTime n enc Turing.MultiTapeTM.encUnary)
    (hk : ComputableInPolyTime (fun p : α × ℕ => key p.1 p.2)
      (Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encUnary) encKey)
    (hq : ComputableInPolyTime query enc encKey) :
    ComputableInPolyTime (fun z => proofKeyFirst (n z) (key z) (query z))
      enc Turing.MultiTapeTM.encUnary :=
  findIdxWithInput (unary_range' hn) (decide_eq' hk
    (hq.comp (fst enc Turing.MultiTapeTM.encUnary)))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem proofKeyCount_computableInPolyTime {α β : Type} [DecidableEq β]
    {enc : α ↪ List Bool} {encKey : β ↪ List Bool}
    {n : α → ℕ} {key : α → ℕ → β}
    (hn : ComputableInPolyTime n enc Turing.MultiTapeTM.encUnary)
    (hk : ComputableInPolyTime (fun p : α × ℕ => key p.1 p.2)
      (Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encUnary) encKey) :
    ComputableInPolyTime (fun z => (proofKeyRepresentatives (n z) (key z)).card)
      enc Turing.MultiTapeTM.encUnary := by
  let input := Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encUnary
  have hz := fst enc Turing.MultiTapeTM.encUnary
  have hi := snd enc Turing.MultiTapeTM.encUnary
  have hf := proofKeyFirst_computableInPolyTime (key := fun x : α × ℕ => key x.1)
    (hn.comp hz) (hk.comp ((hz.comp (fst input Turing.MultiTapeTM.encUnary)).prod
      (snd input Turing.MultiTapeTM.encUnary))) hk
  let p (z : α) (i : ℕ) := decide (proofKeyFirst (n z) (key z) (key z i) = i)
  have hp : ComputableInPolyTime (fun x : α × ℕ => p x.1 x.2) input encBool :=
    unary_eq' hf hi
  have h := (length_list Turing.MultiTapeTM.encUnary).comp
    (filterWithInput (unary_range' hn) hp)
  have heq (z : α) : ((List.range (n z)).filter (p z)).length =
      (proofKeyRepresentatives (n z) (key z)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_range (n := n z)).filter (p z)),
      List.toFinset_filter]
    have hr : (List.range (n z)).toFinset = Finset.range (n z) := by
      ext i
      simp
    rw [hr]
    simp [proofKeyRepresentatives, p]
  rw [← funext heq]
  exact h

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem proofKeyAddress_computableInPolyTime {α β : Type} [DecidableEq β]
    {enc : α ↪ List Bool} {encKey : β ↪ List Bool}
    {n : α → ℕ} {key : α → ℕ → β} {query : α → β}
    (hn : ComputableInPolyTime n enc Turing.MultiTapeTM.encUnary)
    (hk : ComputableInPolyTime (fun p : α × ℕ => key p.1 p.2)
      (Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encUnary) encKey)
    (hq : ComputableInPolyTime query enc encKey) :
    ComputableInPolyTime (fun z => proofKeyAddress (n z) (key z) (query z))
      enc Turing.MultiTapeTM.encUnary := by
  have hz := fst enc Turing.MultiTapeTM.encUnary
  have hi := snd enc Turing.MultiTapeTM.encUnary
  have hfirst := proofKeyFirst_computableInPolyTime hn hk hq
  have hf := proofKeyFirst_computableInPolyTime (key := fun x : α × ℕ => key x.1)
    (hn.comp hz) (hk.comp ((hz.comp (fst (Turing.MultiTapeTM.encPair enc
      Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encUnary)).prod
    (snd (Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encUnary))) hk
  let p (z : α) (i : ℕ) :=
    decide (proofKeyFirst (n z) (key z) (key z i) = i) &&
      decide (i < proofKeyFirst (n z) (key z) (query z))
  have hp : ComputableInPolyTime (fun x : α × ℕ => p x.1 x.2)
      (Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encUnary) encBool :=
    bool_and' (unary_eq' hf hi) (unary_lt' hi (hfirst.comp hz))
  have h := (length_list Turing.MultiTapeTM.encUnary).comp
    (filterWithInput (unary_range' hn) hp)
  have heq (z : α) : ((List.range (n z)).filter (p z)).length =
      proofKeyAddress (n z) (key z) (query z) := by
    have hnd := (List.nodup_range (n := n z)).filter (p z)
    rw [← List.toFinset_card_of_nodup hnd, List.toFinset_filter]
    have hr : (List.range (n z)).toFinset = Finset.range (n z) := by
      ext i
      simp
    rw [hr]
    simp [proofKeyAddress, proofKeyRepresentatives, Finset.filter_filter, p]
  rw [← funext heq]
  exact h

theorem proofReadBlock_table {α : Type*} [DecidableEq α] (n : ℕ) (key : ℕ → α) (w : ℕ)
    (answer : α → Fin w → Bool) {i : ℕ} (hi : i < n) :
    proofReadBlock w (proofKeyAddress n key (key i)) (proofKeyTable n key w answer)=
      List.ofFn (answer (key i)) := by
  have h := proofKeyTable_read n key w answer hi
  have hlen := congrArg List.length h
  simp only [List.length_take,List.length_ofFn] at hlen
  have hle : w ≤ ((proofKeyTable n key w answer).drop (proofKeyAddress n key (key i)*w)).length := by omega
  simp only [proofReadBlock,List.take_append,h,Nat.sub_eq_zero_of_le hle,List.take_zero,List.append_nil]

end PCP.HarshaSudan
