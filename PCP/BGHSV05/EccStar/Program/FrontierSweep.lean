import PCP.BGHSV05.EccStar.Program.FrontierDedup
import PCP.BGHSV05.EccStar.Program.LiveSweep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-! One sparse liveness round driven by the circuit's local argument lookup. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

abbrev LiveSweepInput (σ : Type) := (σ × ℕ) × List ℕ

abbrev liveSweepHeaderEncoding {σ : Type} (enc : σ ↪ List Bool) := encPair enc encNat

abbrev liveSweepEncoding {σ : Type} (enc : σ ↪ List Bool) :=
  encPair (liveSweepHeaderEncoding enc) (encList encNat)

def liveSweepScatter {σ : Type} (args : σ × ℕ → List ℕ) (p : LiveSweepInput σ) :
    List ℕ :=
  p.2.flatMap fun a => a :: args (p.1.1, a)

def liveSweepScattered {σ : Type} (args : σ × ℕ → List ℕ) (p : LiveSweepInput σ) :
    ℕ × List ℕ :=
  (p.1.2, liveSweepScatter args p)

def frontierLiveSweepRound {σ : Type} (args : σ × ℕ → List ℕ) (p : LiveSweepInput σ) :
    LiveSweepInput σ :=
  (p.1, sortDedupLiveAddresses (liveSweepScattered args p))

theorem liveSweepScatter_mem {σ : Type} (args : σ × ℕ → List ℕ)
    (p : LiveSweepInput σ) (n : ℕ) :
    n ∈ liveSweepScatter args p ↔ n ∈ p.2 ++ p.2.flatMap (fun a => args (p.1.1, a)) := by
  simp only [liveSweepScatter, List.mem_flatMap, List.mem_cons, List.mem_append]
  exact ⟨fun ⟨x, hx, h⟩ => h.elim (fun e => Or.inl (e ▸ hx))
    (fun ha => Or.inr ⟨x, hx, ha⟩), fun h =>
      h.elim (fun ha => ⟨n, ha, Or.inl rfl⟩)
        (fun ⟨x, hx, ha⟩ => ⟨x, hx, Or.inr ha⟩)⟩

theorem frontierLiveSweepRound_eq {σ : Type} (args : σ × ℕ → List ℕ) (p : LiveSweepInput σ)
    (hw : ∀ a ∈ p.2, (encNat a).length ≤ p.1.2)
    (ha : ∀ a ∈ p.2, ∀ b ∈ args (p.1.1, a), (encNat b).length ≤ p.1.2) :
    (frontierLiveSweepRound args p).2 =
      ((p.2 ++ p.2.flatMap (fun a => args (p.1.1, a))).toFinset).sort (· ≤ ·) := by
  have h : ∀ b ∈ liveSweepScatter args p, (encNat b).length ≤ p.1.2 := by
    intro b hb
    rcases List.mem_append.mp ((liveSweepScatter_mem args p b).mp hb) with hb | hb
    · exact hw b hb
    · obtain ⟨a, ha', hb⟩ := List.mem_flatMap.mp hb
      exact ha a ha' b hb
  change sortDedupLiveAddresses (liveSweepScattered args p) = _
  rw [sortDedupLiveAddresses_eq _ h]
  congr 1
  ext b
  simpa only [liveSweepScattered, List.mem_toFinset] using liveSweepScatter_mem args p b

theorem liveSweepScatter_length {σ : Type} {args : σ × ℕ → List ℕ} (p : LiveSweepInput σ)
    {b : ℕ} (h : ∀ a ∈ p.2, (args (p.1.1, a)).length ≤ b) :
    (liveSweepScatter args p).length ≤ (b + 1) * p.2.length := by
  unfold liveSweepScatter
  generalize hs : p.2 = xs at h ⊢
  clear hs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun n hn => h n (by simp [hn]))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add]
    omega

def liveSweepWidth {σ : Type} (enc : σ ↪ List Bool) (p : LiveSweepInput σ) : ℕ :=
  (liveSweepHeaderEncoding enc p.1).length + listMax (fun a => (encNat a).length) p.2

def liveSweepScatterBudget {σ : Type} (enc : σ ↪ List Bool) (d : ℕ) (p : LiveSweepInput σ) : ℕ :=
  (liveSweepEncoding enc p).length + (p.2.length + 1) * (liveSweepWidth enc p + 1) ^ d

/-- Stream each marked address and its local arguments without retaining the emitted list. -/
theorem computableInO_liveSweepScatter {σ : Type} {enc : σ ↪ List Bool}
    {args : σ × ℕ → List ℕ} (hargs : ComputableInPolyTime args (encPair enc encNat) (encList encNat)) :
    ∃ d : ℕ, ComputableInO (liveSweepScatter args) (liveSweepEncoding enc) (encList encNat)
      (liveSweepScatterBudget enc d) (liveSweepScatterBudget enc d) := by
  let E := liveSweepHeaderEncoding enc
  let M := liveSweepEncoding enc
  let R := encPair E encNat
  have hn : ComputableInPolyTime (Prod.fst : (σ × ℕ) × ℕ → σ × ℕ) R E :=
    ComputableInPolyTime.fst _ _
  have haddr : ComputableInPolyTime (Prod.snd : (σ × ℕ) × ℕ → ℕ) R encNat :=
    ComputableInPolyTime.snd _ _
  have harg := hargs.comp ((ComputableInPolyTime.fst enc encNat).comp hn |>.prod haddr)
  have he : ComputableInPolyTime (fun a : (σ × ℕ) × ℕ => a.2 :: args (a.1.1, a.2))
      R (encList encNat) := (ComputableInPolyTime.cons encNat).comp (haddr.prod harg)
  obtain ⟨c, d, h⟩ := ComputableInTimeAndSpace.streamFold_pair_list
    (encIn := M) Prod.fst Prod.snd (fun _ => rfl) hn he
    (g := liveSweepScatter args)
    (fun p => by
      change encList encNat (liveSweepScatter args p) =
        streamEmit Prod.fst (fun q => encList encNat (q.2 :: args (q.1.1, q.2))) p.1 p.2
      rcases p with ⟨s, xs⟩
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        change encList encNat ((a :: args (s.1, a)) ++ liveSweepScatter args (s, xs)) = _
        rw [encList_append, ih]
        rfl)
    (lMax := liveSweepWidth enc)
    (fun p j _ => by
      have hconst : streamState p.1 (Prod.fst : (σ × ℕ) × ℕ → σ × ℕ) p.2 j = p.1 := by
        unfold streamState
        induction p.2.take j with
        | nil => rfl
        | cons _ _ ih => exact ih
      rw [hconst]
      exact Nat.le_add_right _ _)
    (fun p _ hj => (le_listMax (f := fun a => (encNat a).length) (List.getElem_mem hj)).trans
      (Nat.le_add_left _ _))
  refine ⟨d, ComputableInO.of_bounds h c ?_ ?_ ?_⟩
  · intro p
    rfl
  · intro p
    apply Nat.mul_le_mul_left
    unfold liveSweepScatterBudget
    have hl := Nat.le_mul_of_pos_left ((liveSweepWidth enc p + 1) ^ d)
      (show 0 < p.2.length + 1 by omega)
    omega
  · exact fun p => h.length_le p

def liveSweepRoundBudget {σ : Type} (enc : σ ↪ List Bool) (args : σ × ℕ → List ℕ)
    (d e : ℕ) (p : LiveSweepInput σ) : ℕ :=
  (liveSweepEncoding enc p).length + liveSweepScatterBudget enc d p +
    liveSortDedupBudget e (liveSweepScattered args p)

/-- Compose the sparse expansion with native radix sorting and adjacent deduplication. -/
theorem computableInO_frontierLiveSweepRound {σ : Type} {enc : σ ↪ List Bool}
    {args : σ × ℕ → List ℕ} (hargs : ComputableInPolyTime args (encPair enc encNat) (encList encNat)) :
    ∃ d e : ℕ, ComputableInO (frontierLiveSweepRound args) (liveSweepEncoding enc)
      (liveSweepEncoding enc) (liveSweepRoundBudget enc args d e) (liveSweepRoundBudget enc args d e) := by
  obtain ⟨d, hscatter⟩ := computableInO_liveSweepScatter hargs
  obtain ⟨e, hsort⟩ := computableInO_sortDedupLiveAddresses
  let E := liveSweepHeaderEncoding enc
  have hhead := ComputableInO.fst E (encList encNat)
  have hprepare : ComputableInO (liveSweepScattered args) (liveSweepEncoding enc)
      liveRadixAddressEncoding
      (fun p => (liveSweepEncoding enc p).length + liveSweepScatterBudget enc d p)
      (fun p => (liveSweepEncoding enc p).length + liveSweepScatterBudget enc d p) :=
    hhead.snd'.prod hscatter
  have hfull := hhead.prod (hsort.comp' hprepare)
  refine ⟨d, e, (hfull.of_enc_eq (g := frontierLiveSweepRound args) (encC := liveSweepEncoding enc)
    (fun _ => rfl)).mono 2 (fun p => ?_) (fun p => ?_)⟩
  all_goals
    unfold liveSweepRoundBudget
    simp only [E, liveSweepEncoding]
    omega

open Codes.Spielman Codes.Spielman.VariableLength EccStarProgramMachine

/-- The one unresolved machine callback for the liveness round. It queries the original
recursive circuit by address, so the round never writes a dense node table. -/
noncomputable def eccSparseNodeArgs (D : StrongRecursiveData) (p : ℕ × ℕ) : List ℕ :=
  natNodeArgs (spielmanSystematicCircuit D p.1) p.2

theorem eccSparseNodeArgs_length (D : StrongRecursiveData) (p : ℕ × ℕ) :
    (eccSparseNodeArgs D p).length ≤ 2 :=
  length_natNodeArgs_le _ _

theorem eccSparseNodeArgs_mem_lt (D : StrongRecursiveData) (p : ℕ × ℕ) {n : ℕ}
    (hn : n ∈ eccSparseNodeArgs D p) : n < (spielmanSystematicCircuit D p.1).nNodes := by
  unfold eccSparseNodeArgs natNodeArgs at hn
  split at hn
  · obtain ⟨f, _, rfl⟩ := List.mem_map.mp hn
    exact f.isLt
  · simp at hn

theorem frontierLiveSweepRound_ecc_eq (D : StrongRecursiveData) (p : LiveSweepInput ℕ)
    (hw : (encNat (spielmanSystematicCircuit D p.1.1).nNodes).length ≤ p.1.2)
    (ha : ∀ a ∈ p.2, a < (spielmanSystematicCircuit D p.1.1).nNodes) :
    (frontierLiveSweepRound (eccSparseNodeArgs D) p).2 =
      natSweepRound (spielmanSystematicCircuit D p.1.1) p.2 := by
  apply frontierLiveSweepRound_eq
  · exact fun a hm => (length_encNat_mono (ha a hm).le).trans hw
  · exact fun a _ b hb => (length_encNat_mono (eccSparseNodeArgs_mem_lt D (p.1.1, a) hb).le).trans hw

theorem frontierLiveSweepRound_ecc_preserves (D : StrongRecursiveData) (p : LiveSweepInput ℕ)
    (ha : ∀ a ∈ p.2, a < (spielmanSystematicCircuit D p.1.1).nNodes)
    (hw : (encNat (spielmanSystematicCircuit D p.1.1).nNodes).length ≤ p.1.2) :
    ∀ a ∈ (frontierLiveSweepRound (eccSparseNodeArgs D) p).2,
      a < (spielmanSystematicCircuit D p.1.1).nNodes := by
  rw [frontierLiveSweepRound_ecc_eq D p hw ha]
  intro a hm
  simp only [natSweepRound, Finset.mem_sort, List.mem_toFinset, List.mem_append, List.mem_flatMap] at hm
  rcases hm with hm | ⟨b, _, hm⟩
  · exact ha a hm
  · exact eccSparseNodeArgs_mem_lt D (p.1.1, b) hm

theorem frontierLiveSweepRound_ecc_iterate (D : StrongRecursiveData) (p : LiveSweepInput ℕ)
    (rounds : ℕ) (hw : (encNat (spielmanSystematicCircuit D p.1.1).nNodes).length ≤ p.1.2)
    (ha : ∀ a ∈ p.2, a < (spielmanSystematicCircuit D p.1.1).nNodes) :
    ((frontierLiveSweepRound (eccSparseNodeArgs D))^[rounds] p).2 =
      (natSweepRound (spielmanSystematicCircuit D p.1.1))^[rounds] p.2 := by
  induction rounds generalizing p with
  | zero => rfl
  | succ rounds ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h := ih (frontierLiveSweepRound (eccSparseNodeArgs D) p) hw
      (frontierLiveSweepRound_ecc_preserves D p ha hw)
    rw [h, frontierLiveSweepRound_ecc_eq D p hw ha]
    rfl

end PCP.BGHSV05
