import PCP.BGHSV05.EccStar.Program.FrontierRadix
import PCP.BGHSV05.Machine.Radix.FrontierMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison

/-! Deduplicate the ordered address stream between sparse liveness rounds. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

def dedupLiveAddressesFrom (prev : Option ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as =>
    if prev = some a then dedupLiveAddressesFrom (some a) as
    else a :: dedupLiveAddressesFrom (some a) as

theorem dedupLiveAddressesFrom_spec {xs : List ℕ} (hs : xs.Pairwise (· ≤ ·))
    (prev : Option ℕ) (hp : ∀ p ∈ prev.toList, ∀ a ∈ xs, p ≤ a) :
    (dedupLiveAddressesFrom prev xs).Pairwise (· < ·) ∧
      ∀ a, a ∈ dedupLiveAddressesFrom prev xs ↔ a ∈ xs ∧ prev ≠ some a := by
  induction xs generalizing prev with
  | nil => simp [dedupLiveAddressesFrom]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hs
    obtain ⟨hsort, hmem⟩ := ih hxs (some x) (by simpa)
    by_cases he : prev = some x
    · subst prev
      refine ⟨by simpa [dedupLiveAddressesFrom] using hsort, fun a => ?_⟩
      rw [dedupLiveAddressesFrom, ite_eq_left rfl, hmem, List.mem_cons]
      constructor
      · exact fun ⟨ha, hn⟩ => ⟨Or.inr ha, hn⟩
      · rintro ⟨rfl | ha, hn⟩
        · exact (hn rfl).elim
        · exact ⟨ha, hn⟩
    · rw [dedupLiveAddressesFrom, ite_eq_right he, List.pairwise_cons]
      refine ⟨⟨fun a ha => ?_, hsort⟩, fun a => ?_⟩
      · obtain ⟨ha, hn⟩ := (hmem a).mp ha
        have hle := hx a ha
        have hne : x ≠ a := fun h => hn (congrArg some h)
        omega
      · rw [List.mem_cons, hmem, List.mem_cons]
        constructor
        · rintro (rfl | ⟨ha, _⟩)
          · exact ⟨Or.inl rfl, he⟩
          · refine ⟨Or.inr ha, ?_⟩
            intro hv
            have hle : a ≤ x := hp a (by simp [hv]) x (by simp)
            have hge := hx a ha
            have hxa : x = a := by omega
            exact he (hxa ▸ hv)
        · rintro ⟨rfl | ha, _⟩
          · exact Or.inl rfl
          · by_cases hax : a = x
            · exact Or.inl hax
            · exact Or.inr ⟨ha, by simpa [eq_comm] using hax⟩

theorem dedupLiveAddresses_eq_sort {xs : List ℕ} (hs : xs.Pairwise (· ≤ ·)) :
    dedupLiveAddressesFrom none xs = xs.toFinset.sort (· ≤ ·) := by
  obtain ⟨hord, hm⟩ := dedupLiveAddressesFrom_spec hs none (by simp)
  apply hord.eq_of_mem_iff xs.toFinset.sortedLT_sort.pairwise
  intro a
  rw [hm]
  simp

abbrev dedupAddressEncoding := encOption encNat
abbrev dedupAddressRoundEncoding := encPair dedupAddressEncoding encNat

def dedupAddressNext (p : Option ℕ × ℕ) : Option ℕ := some p.2

def dedupAddressEmit (p : Option ℕ × ℕ) : List ℕ :=
  if p.1 = some p.2 then [] else [p.2]

theorem dedupLiveAddresses_stream (s : Option ℕ) (xs : List ℕ) :
    encList encNat (dedupLiveAddressesFrom s xs) =
      streamEmit dedupAddressNext (fun p => encList encNat (dedupAddressEmit p)) s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : s = some a <;>
      simp [dedupLiveAddressesFrom, dedupAddressNext, dedupAddressEmit, streamEmit, ha, ih,
        encList_cons, encList_nil]

theorem computableInO_dedupAddressEmit :
    ComputableInO dedupAddressEmit dedupAddressRoundEncoding (encList encNat)
      (fun p => (dedupAddressRoundEncoding p).length)
      (fun p => (dedupAddressRoundEncoding p).length) := by
  have hf := ComputableInO.fst dedupAddressEncoding encNat
  have hr := ComputableInO.snd dedupAddressEncoding encNat
  have he := ComputableInDegree.natEq.inO_one.comp_linear ((hf.optionGetD 0).prod hr)
  have hb := hf.optionIsSome.and' he
  have hs : ComputableInDegree (fun n : ℕ => [n]) encNat (encList encNat) 1 1 :=
    .of_frame fun _ => by simp [encList_cons, encList_nil]
  refine ((hb.ite (ComputableInO.const []) (hs.inO_one.comp_linear hr)).of_enc_eq
    (g := dedupAddressEmit) (encC := encList encNat) fun p => ?_).mono 5
      (fun _ => ?_) (fun _ => ?_)
  · rcases p with ⟨p, n⟩
    cases p <;> simp [dedupAddressEmit, Function.comp_apply]
  all_goals unfold dedupAddressRoundEncoding; split <;> omega

def dedupAddressStateWidth (xs : List ℕ) (j : ℕ) : ℕ :=
  (dedupAddressEncoding (streamState none dedupAddressNext xs j)).length

def dedupAddressTokenWidth (xs : List ℕ) (j : ℕ) : ℕ :=
  (xs[j]?.map fun n => (encNat n).length + 1).getD 0

theorem dedupAddressStateWidth_succ {xs : List ℕ} {j : ℕ} (hj : j < xs.length) :
    dedupAddressStateWidth xs (j + 1) = dedupAddressTokenWidth xs j := by
  rw [dedupAddressStateWidth, streamState_succ _ _ _ hj, dedupAddressTokenWidth,
    List.getElem?_eq_getElem hj]
  simp [dedupAddressNext, encOption_some, Nat.add_comm]

theorem dedupAddressTokenWidth_sum (xs : List ℕ) :
    (∑ j ∈ Finset.range xs.length, dedupAddressTokenWidth xs j) ≤ (encList encNat xs).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.length_cons, Finset.sum_range_succ', dedupAddressTokenWidth,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD_some,
      encList_cons, List.length_append, length_frame] at ih ⊢
    omega

theorem dedupAddressStateWidth_sum (xs : List ℕ) :
    (∑ j ∈ Finset.range xs.length, dedupAddressStateWidth xs j) ≤
      ∑ j ∈ Finset.range xs.length, dedupAddressTokenWidth xs j := by
  have h := Finset.sum_range_succ (dedupAddressStateWidth xs) xs.length
  rw [Finset.sum_range_succ'] at h
  have hzero : dedupAddressStateWidth xs 0 = 0 := rfl
  rw [hzero, Nat.add_zero] at h
  have he : (∑ j ∈ Finset.range xs.length, dedupAddressStateWidth xs (j + 1)) =
      ∑ j ∈ Finset.range xs.length, dedupAddressTokenWidth xs j :=
    Finset.sum_congr rfl fun _ hj => dedupAddressStateWidth_succ (Finset.mem_range.mp hj)
  omega

def dedupAddressInputEncoding : List ℕ ↪ List Bool :=
  (⟨(fun xs => ((none : Option ℕ), xs)), fun _ _ h => congrArg Prod.snd h⟩ :
    List ℕ ↪ Option ℕ × List ℕ).trans (encPair dedupAddressEncoding (encList encNat))

theorem dedupAddressInputEncoding_length (xs : List ℕ) :
    (dedupAddressInputEncoding xs).length = 1 + (encList encNat xs).length := by
  change (encPair dedupAddressEncoding (encList encNat) (none, xs)).length = _
  simp [encOption_none, Nat.add_comm]

theorem dedupAddressStateWidth_le (xs : List ℕ) (j : ℕ) (hj : j ≤ xs.length) :
    dedupAddressStateWidth xs j ≤ (dedupAddressInputEncoding xs).length := by
  cases j with
  | zero =>
    change 0 ≤ _
    omega
  | succ j =>
    have hj' : j < xs.length := by omega
    rw [dedupAddressStateWidth_succ hj', dedupAddressInputEncoding_length,
      dedupAddressTokenWidth, List.getElem?_eq_getElem hj']
    have h := SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
      _ _ (List.getElem_mem hj')
    simpa [Nat.add_comm] using Nat.add_le_add_right h 1

/-- One native streaming pass retains only the previous address. Its clock is linear
in the encoded stream even when adjacent addresses have unequal widths. -/
theorem computableInO_dedupLiveAddresses :
    ComputableInO (dedupLiveAddressesFrom none) (encList encNat) (encList encNat)
      (fun xs => (encList encNat xs).length) (fun xs => (encList encNat xs).length) := by
  have hn : ComputableInO dedupAddressNext dedupAddressRoundEncoding dedupAddressEncoding
      (fun p => (dedupAddressRoundEncoding p).length)
      (fun p => (dedupAddressRoundEncoding p).length) :=
    ComputableInO.some'.comp_linear (ComputableInO.snd dedupAddressEncoding encNat)
  obtain ⟨cn, hn, _⟩ := Internal.NormalForm.inO hn
  obtain ⟨ce, he, _⟩ := Internal.NormalForm.inO computableInO_dedupAddressEmit
  obtain ⟨cf, hf, _⟩ := Internal.NormalForm.inO
    (ComputableInO.const (encIn := dedupAddressEncoding) (encMid := encUnit) ())
  let C := 2 * (cn + ce) + 1
  let E := dedupAddressInputEncoding
  let rCost (xs : List ℕ) (j : ℕ) := dedupAddressStateWidth xs j + 2 * dedupAddressTokenWidth xs j
  have htoken (xs : List ℕ) (j : ℕ) (hj : j < xs.length) : (encNat xs[j]).length ≤ (E xs).length := by
    have h := SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
      _ _ (List.getElem_mem hj)
    rw [dedupAddressInputEncoding_length]
    omega
  obtain ⟨k, h⟩ := ComputableTidilyInTimeAndSpace.streamFold_pair_sum
    (encIn := E) (encOut := encList encNat)
    Internal.NativeCompiler.frameValueReader (fun a => frame (encNat a)) (fun a => frame_ne_nil _)
    (fun a rest => Internal.NativeCompiler.read_frameValueReader (encNat a) rest)
    (fun _ => none) (fun xs => xs) (fun _ => rfl) hn he hf
    (g := dedupLiveAddressesFrom none)
    (fun xs => by rw [dedupLiveAddresses_stream, encUnit_apply, List.append_nil])
    (roundCost := fun xs j => C * rCost xs j)
    (sMax := fun xs => 3 * C * ((E xs).length + 1))
    (lMax := fun xs => (E xs).length)
    (fun xs j hj => by
      change j < xs.length at hj
      simp only [dedupAddressRoundEncoding, length_encPair]
      change cn * (2 * dedupAddressStateWidth xs j + 1 + (encNat xs[j]).length + 1) +
        ce * (2 * dedupAddressStateWidth xs j + 1 + (encNat xs[j]).length + 1) +
        dedupAddressStateWidth xs j + dedupAddressStateWidth xs (j + 1) +
          (encNat xs[j]).length + 1 ≤ _
      rw [dedupAddressStateWidth_succ hj]
      simp only [rCost, dedupAddressTokenWidth, List.getElem?_eq_getElem hj, Option.map_some,
        Option.getD_some]
      unfold C
      nlinarith)
    (fun xs j hj => by
      have hs := dedupAddressStateWidth_le xs j hj.le
      change _ ≤ (E xs).length at hs
      have ha := htoken xs j hj
      have hb := Nat.mul_le_mul_left (cn + ce) (show
        2 * dedupAddressStateWidth xs j + 1 + (encNat xs[j]).length + 1 ≤
          3 * ((E xs).length + 1) by omega)
      simp only [dedupAddressRoundEncoding, length_encPair]
      change cn * (2 * dedupAddressStateWidth xs j + 1 + (encNat xs[j]).length + 1) +
        ce * (2 * dedupAddressStateWidth xs j + 1 + (encNat xs[j]).length + 1) ≤ _
      unfold C
      nlinarith)
    (fun xs j hj => dedupAddressStateWidth_le xs j hj) htoken
  let D := cf + 3 * C + 5
  have htime (xs : List ℕ) : k * (cf * (dedupAddressStateWidth xs xs.length + 1) +
      (E xs).length + (∑ j ∈ Finset.range xs.length, C * rCost xs j) + (E xs).length + 1) ≤
      k * D * ((E xs).length + 1) := by
    have hS := dedupAddressStateWidth_le xs xs.length le_rfl
    have hs := Nat.mul_le_mul_left cf (Nat.add_le_add_right hS 1)
    have ht := dedupAddressTokenWidth_sum xs
    have hw := dedupAddressStateWidth_sum xs
    have hr : (∑ j ∈ Finset.range xs.length, rCost xs j) ≤ 3 * (E xs).length := by
      simp only [rCost, Finset.sum_add_distrib, ← Finset.mul_sum]
      change _ ≤ 3 * (dedupAddressInputEncoding xs).length
      rw [dedupAddressInputEncoding_length]
      omega
    have hc := Nat.mul_le_mul_left C hr
    rw [Nat.mul_assoc, ← Finset.mul_sum]
    apply Nat.mul_le_mul_left
    unfold D
    nlinarith
  have hp : ComputableInO (dedupLiveAddressesFrom none) E (encList encNat)
      (fun xs => (E xs).length) (fun xs => (E xs).length) := by
    apply ComputableInO.of_bounds h.computableInTimeAndSpace (k * D)
    · exact htime
    · intro xs
      rw [Nat.mul_assoc k D]
      apply Nat.mul_le_mul_left
      have hs := Nat.mul_le_mul_left cf
        (Nat.add_le_add_right (dedupAddressStateWidth_le xs xs.length le_rfl) 1)
      change cf * (dedupAddressStateWidth xs xs.length + 1) +
        3 * C * ((E xs).length + 1) + (E xs).length + 1 ≤ _
      unfold D
      nlinarith
    · exact fun xs => (h.computableInTimeAndSpace.length_le xs).trans (htime xs)
  let L := encList encNat
  have hfill := (ComputableInO.const (encIn := L) (encMid := dedupAddressEncoding) none).prod
    (ComputableInO.id' (encMid := L))
  have hfill' : ComputableInO (fun xs : List ℕ => xs) L E
      (fun xs => (L xs).length + (L xs).length) (fun xs => (L xs).length + (L xs).length) :=
    hfill.of_enc_eq fun _ => rfl
  have hfillLinear : ComputableInO (fun xs : List ℕ => xs) L E
      (fun xs => (L xs).length) (fun xs => (L xs).length) :=
    hfill'.mono 2 (fun _ => by omega) (fun _ => by omega)
  exact hp.comp_linear hfillLinear

def radixLiveAddress (n : ℕ) : RadixRecord ℕ := (encNat n, n)

def radixLiveInput (p : ℕ × List ℕ) : ℕ × List (RadixRecord ℕ) :=
  (p.1, p.2.map radixLiveAddress)

def radixLiveAddresses (p : ℕ × List ℕ) : List ℕ :=
  (frontierRadixSort (radixLiveInput p)).map Prod.snd

def sortDedupLiveAddresses (p : ℕ × List ℕ) : List ℕ :=
  dedupLiveAddressesFrom none (radixLiveAddresses p)

theorem radixLiveAddresses_perm (p : ℕ × List ℕ) :
    (radixLiveAddresses p).Perm p.2 := by
  have h := (frontierRadixStep_perm (0, (radixLiveInput p).2) p.1).map (Prod.snd : RadixRecord ℕ → ℕ)
  simpa [radixLiveAddresses, radixLiveInput, frontierRadixSort, List.map_map, radixLiveAddress,
    Function.comp_def] using h

theorem radixLiveAddresses_sorted (p : ℕ × List ℕ) (h : ∀ n ∈ p.2, (encNat n).length ≤ p.1) :
    (radixLiveAddresses p).Pairwise (· ≤ ·) := by
  unfold radixLiveAddresses radixLiveInput
  rw [frontierRadixSort_stable, List.map_flatMap, List.pairwise_flatMap]
  have hbucket (j n : ℕ) :
      n ∈ (((p.2.map radixLiveAddress).filter fun a => frontierRadixKey a.1 p.1 == j).map
        Prod.snd) → n = j := by
    intro hn
    obtain ⟨record, hr, rfl⟩ := List.mem_map.mp hn
    obtain ⟨hr, hk⟩ := List.mem_filter.mp hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    have he := beq_iff_eq.mp hk
    rw [radixLiveAddress, frontierRadixKey_eq_ofBits (h a ha)] at he
    exact (Nat.foldr_bit_bits a).symm.trans he
  refine ⟨fun j _ => List.pairwise_iff_forall_sublist.mpr ?_,
    List.pairwise_lt_range.imp (fun {j k} hj a ha b hb => ?_)⟩
  · intro a b hab
    have ha := hbucket j a (hab.subset (by simp))
    have hb := hbucket j b (hab.subset (by simp))
    omega
  · have ha' := hbucket j a ha
    have hb' := hbucket k b hb
    omega

theorem sortDedupLiveAddresses_eq (p : ℕ × List ℕ)
    (h : ∀ n ∈ p.2, (encNat n).length ≤ p.1) :
    sortDedupLiveAddresses p = p.2.toFinset.sort (· ≤ ·) := by
  rw [sortDedupLiveAddresses, dedupLiveAddresses_eq_sort (radixLiveAddresses_sorted p h)]
  congr 1
  ext a
  simpa only [List.mem_toFinset] using (radixLiveAddresses_perm p).mem_iff (a := a)

abbrev liveRadixAddressEncoding := encPair encNat (encList encNat)

theorem computableInO_radixLiveInput :
    ComputableInO radixLiveInput liveRadixAddressEncoding (frontierRadixInputEncoding encNat)
      (fun p => (liveRadixAddressEncoding p).length) (fun p => (liveRadixAddressEncoding p).length) := by
  have hbits : ComputableInDegree (fun n : ℕ => encNat n) encNat encBits 1 1 :=
    (ComputableInDegree.id' (enc := encNat)).of_enc_eq fun _ => rfl
  have htag : ComputableInO radixLiveAddress encNat (frontierRadixRecordEncoding encNat)
      (fun n => (encNat n).length) (fun n => (encNat n).length) := by
    have h := hbits.inO_one.prod (ComputableInO.id' (encMid := encNat))
    exact h.mono 2 (fun _ => by omega) (fun _ => by omega)
  have h := (ComputableInO.fst encNat (encList encNat)).prod
    ((computableInO_mapRecords_linear htag).comp_linear (ComputableInO.snd encNat (encList encNat)))
  exact h.mono 2 (fun _ => by unfold liveRadixAddressEncoding; omega)
    (fun _ => by unfold liveRadixAddressEncoding; omega)

def liveSortDedupBudget (d : ℕ) (p : ℕ × List ℕ) : ℕ :=
  (liveRadixAddressEncoding p).length + (frontierRadixSortBudget encNat d (radixLiveInput p) +
    (encList (frontierRadixRecordEncoding encNat) (frontierRadixSort (radixLiveInput p))).length)

/-- Radix sorting followed by the linear adjacent-dedup pass implements sparse set normalization. -/
theorem computableInO_sortDedupLiveAddresses :
    ∃ d : ℕ, ComputableInO sortDedupLiveAddresses liveRadixAddressEncoding (encList encNat)
      (liveSortDedupBudget d) (liveSortDedupBudget d) := by
  obtain ⟨d, hsort⟩ := computableInO_frontierRadixSort encNat
  have hproj := computableInO_mapRecords_linear (ComputableInO.snd encBits encNat)
  have hfinish := computableInO_dedupLiveAddresses.comp_linear hproj
  have h := (hfinish.comp' hsort).comp' computableInO_radixLiveInput
  exact ⟨d, h.of_enc_eq (g := sortDedupLiveAddresses) (encC := encList encNat) fun _ => rfl⟩

theorem encList_length_le_count_mul {α : Type} (enc : α ↪ List Bool) (xs : List α)
    {w : ℕ} (hw : ∀ a ∈ xs, (enc a).length ≤ w) :
    (encList enc xs).length ≤ xs.length * (2 * w + 1) := by
  induction xs with
  | nil => simp [encList_nil]
  | cons a xs ih =>
    have ha := hw a (by simp)
    have ht := ih fun b hb => hw b (by simp [hb])
    simp only [encList_cons, List.length_append, length_frame, List.length_cons, Nat.add_mul]
    omega

theorem liveSortDedupBudget_bound (d : ℕ) (p : ℕ × List ℕ)
    (hw : ∀ n ∈ p.2, (encNat n).length ≤ p.1) :
    liveSortDedupBudget d p ≤
      (p.2.length + 1) * (p.1 + 1) * (16 * (p.1 + 1) + (5 * (p.1 + 1)) ^ d) := by
  let w := p.1 + 1
  let n := p.2.length + 1
  let tagged := (radixLiveInput p).2
  let sorted := frontierRadixSort (radixLiveInput p)
  let E := frontierRadixRecordEncoding encNat
  have hlen : tagged.length = p.2.length := List.length_map _
  have he (q : RadixRecord ℕ) (hq : q ∈ tagged) : (E q).length ≤ 3 * p.1 + 1 := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
    have ha' := hw a ha
    simp only [E, frontierRadixRecordEncoding, length_encPair, radixLiveAddress, encBits_apply]
    omega
  have hp : sorted.Perm tagged := frontierRadixStep_perm (0, tagged) p.1
  have hl : sorted.length = p.2.length := hp.length_eq.trans hlen
  have htag := encList_length_le_count_mul E tagged he
  have hsorted := encList_length_le_count_mul E sorted (fun a ha => he a (hp.mem_iff.mp ha))
  have hlist := encList_length_le_count_mul encNat p.2 hw
  have hmax : listMax (fun r => (E r).length) tagged ≤ 3 * p.1 + 1 :=
    listMax_le he
  have hk : (encNat p.1).length ≤ w := by
    rw [length_encNat_eq_size]
    have h := Nat.log_le_self 2 p.1
    rw [← Nat.log2_eq_log_two, Nat.log2_eq_size_sub_one] at h
    unfold w
    omega
  have hwidth : frontierRadixWidth encNat (radixLiveInput p) + 1 ≤ 5 * w := by
    change (encNat p.1).length + listMax (fun r => (E r).length) tagged + 1 ≤ _
    unfold w at hk ⊢
    omega
  have hpw := Nat.pow_le_pow_left hwidth d
  have hr : (liveRadixAddressEncoding p).length ≤ 3 * n * w := by
    change (encPair encNat (encList encNat) p).length ≤ _
    rw [length_encPair]
    unfold w n at *
    nlinarith
  have ht : (encList E tagged).length ≤ 6 * n * w := by
    rw [hlen] at htag
    unfold n w
    nlinarith
  have hs : (encList E sorted).length ≤ 6 * n * w := by
    rw [hl] at hsorted
    unfold n w
    nlinarith
  have hsrt : frontierRadixSortBudget encNat d (radixLiveInput p) ≤
      w * (6 * n * w + n * (5 * w) ^ d + 1) := by
    unfold frontierRadixSortBudget frontierRadixPassBudget
    change w * ((encList E tagged).length + (tagged.length + 1) *
      (frontierRadixWidth encNat (radixLiveInput p) + 1) ^ d + 1) ≤ _
    rw [show tagged.length + 1 = n from congrArg (· + 1) hlen]
    exact Nat.mul_le_mul_left w (Nat.add_le_add_right
      (Nat.add_le_add ht (Nat.mul_le_mul_left n hpw)) _)
  change (liveRadixAddressEncoding p).length + (frontierRadixSortBudget encNat d (radixLiveInput p) +
    (encList E sorted).length) ≤ n * w * (16 * w + (5 * w) ^ d)
  have hpos : 1 ≤ w := Nat.succ_pos _
  have hn : 1 ≤ n := Nat.succ_pos _
  have hw₁ := Nat.mul_le_mul_left (n * w) hpos
  have hn₁ := Nat.mul_le_mul_right w hn
  nlinarith

end PCP.BGHSV05
