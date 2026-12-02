import PCP.BGHSV05.Coloring.DeBruijnGraph

/-!
# Multi-tape finite-window dynamics (BGHSV §4)

Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan (*Short PCPs Verifiable in Polylogarithmic Time*)
state the recursive de Bruijn-graph computation argument of §4 for one tape, remark that it extends
to multi-tape machines, and apply it to the two-tape universal machine of §7. This file defines
`k`-tape machines and their configurations on a finite window, the multi-tape analogue of the
single-tape relation in
`PCP.BGHSV05.Coloring.DeBruijnGraph`: every track keeps its symbols and its head position, and
all tracks share one finite-control state. Locality is proved with one head displacement per
track, and restriction to a window may use a different offset on each track. These are the
finite-window facts used by the multi-tape Lemma 4.5 in `PCP.BGHSV05.MultiTape.GoodTriple`.
-/

namespace PCP.BGHSV05
section

noncomputable section

/-- A deterministic `k`-tape machine with one shared state and one transition for all tape reads. -/
structure MultiTuringMachine (Γ Q : Type*) (k : ℕ) where
  δ : Q → (Fin k → Γ) → Q × (Fin k → Γ × TMDir)

/-- A finite window of length `L` of a `k`-tape configuration: each cell stores, on every track,
a tape symbol and an optional state marker. -/
abbrev MultiTMConfig (Γ Q : Type*) (k L : ℕ) :=
  Fin L → (Fin k → Γ × Option Q)

instance multiTMConfigFintype {Γ Q : Type*} [Fintype Γ] [Fintype Q] (k L : ℕ) :
    Fintype (MultiTMConfig Γ Q k L) := by
  infer_instance

/-- Validity for a multi-tape window: every track has one head, and all heads carry one shared
finite-control state. -/
def MultiValid {Γ Q : Type*} {k L : ℕ}
    (σ : MultiTMConfig Γ Q k L) : Prop :=
  ∃ (q : Q) (heads : Fin k → Fin L),
    (∀ j, (σ (heads j) j).2 = some q) ∧
      (∀ j i, i ≠ heads j → (σ i j).2 = none)

namespace MultiValid

variable {Γ Q : Type*} {k L : ℕ} {σ : MultiTMConfig Γ Q k L}

/-- The shared state of a valid configuration. -/
noncomputable def state (hv : MultiValid σ) : Q :=
  Classical.choose hv

/-- The head position on each track of a valid configuration. -/
noncomputable def heads (hv : MultiValid σ) : Fin k → Fin L :=
  Classical.choose (Classical.choose_spec hv)

lemma spec (hv : MultiValid σ) :
    (∀ j, (σ (heads hv j) j).2 = some (state hv)) ∧
      (∀ j i, i ≠ heads hv j → (σ i j).2 = none) :=
  Classical.choose_spec (Classical.choose_spec hv)

/-- A valid configuration has a unique head on each track, independently of the witness used to
present its shared state. -/
lemma eq_heads_of_witness (hv : MultiValid σ)
    {q : Q} {h : Fin k → Fin L}
    (hhead : ∀ j, (σ (h j) j).2 = some q) :
    h = heads hv := by
  funext j
  by_contra hj
  have hnone' := (spec hv).2 j (h j) hj
  rw [hhead j] at hnone'
  cases hnone'

end MultiValid

/-- One finite-window transition of a multi-tape machine.  The old head marker is removed on each
track, the transition writes one symbol per track, and the new shared state is placed at the new
head on every track. -/
def MultiIsSuccessor {Γ Q : Type*} {k L : ℕ}
    (M : MultiTuringMachine Γ Q k)
    (σ σ' : MultiTMConfig Γ Q k L) : Prop :=
  ∃ (q : Q) (heads : Fin k → Fin L),
    (∀ j, (σ (heads j) j).2 = some q) ∧
      (∀ j i, i ≠ heads j → (σ i j).2 = none) ∧
      ∃ nextState : Q, ∃ nextHeads : Fin k → Fin L,
        let read := fun j => (σ (heads j) j).1
        let out := M.δ q read
        nextState = out.1 ∧
          (∀ j, (nextHeads j : ℤ) =
            (heads j : ℤ) + (out.2 j).2.toInt) ∧
          (∀ i j,
            σ' i j =
              (if i = heads j then (out.2 j).1 else (σ i j).1,
                if (i : ℤ) = (nextHeads j : ℤ) then some nextState else none))

/-- The successor relation preserves multi-tape validity. -/
lemma multiIsSuccessor_valid {Γ Q : Type*} {k L : ℕ}
    (M : MultiTuringMachine Γ Q k)
    {σ σ' : MultiTMConfig Γ Q k L}
    (hs : MultiIsSuccessor M σ σ') :
    MultiValid σ' := by
  obtain ⟨_, _, _, _, nextState, nextHeads, _, _, heq⟩ := hs
  refine ⟨nextState, nextHeads, ?_, ?_⟩
  · intro j
    rw [heq]
    simp
  · intro j i hi
    rw [heq]
    have hcoord : (i : ℤ) ≠ (nextHeads j : ℤ) := by
      intro hcoord
      apply hi
      exact Fin.ext (by exact_mod_cast hcoord)
    simp [hcoord]

/-- One multi-tape transition moves each head by at most one cell and changes no cell away from
the old and new heads.  This is the multi-track analogue of `isSuccessor_locality`. -/
lemma multiIsSuccessor_locality {Γ Q : Type*} {k L : ℕ}
    (M : MultiTuringMachine Γ Q k)
    {σ σ' : MultiTMConfig Γ Q k L}
    (hs : MultiIsSuccessor M σ σ') (hv : MultiValid σ) :
    ∃ hv' : MultiValid σ',
      (∀ j, |(MultiValid.heads hv j : ℤ) - (MultiValid.heads hv' j : ℤ)| ≤ 1) ∧
      (∀ j k, k ≠ MultiValid.heads hv j → k ≠ MultiValid.heads hv' j →
        σ' k j = σ k j) := by
  have hv' : MultiValid σ' := multiIsSuccessor_valid M hs
  obtain ⟨q, heads, hhead, hnone, nextState, nextHeads, hstate, hmove, heq⟩ := hs
  have hheads : heads = MultiValid.heads hv :=
    MultiValid.eq_heads_of_witness hv hhead
  have hnewhead : ∀ j, (σ' (nextHeads j) j).2 = some nextState := by
    intro j
    rw [heq]
    simp
  have hnewnone : ∀ j i, i ≠ nextHeads j → (σ' i j).2 = none := by
    intro j i hi
    rw [heq]
    have hcoord : (i : ℤ) ≠ (nextHeads j : ℤ) := by
      intro hcoord
      apply hi
      exact Fin.ext (by exact_mod_cast hcoord)
    simp [hcoord]
  have hheads' : nextHeads = MultiValid.heads hv' :=
    MultiValid.eq_heads_of_witness hv' hnewhead
  refine ⟨hv', ?_, ?_⟩
  · intro j
    rw [← hheads, ← hheads']
    rw [hmove j]
    rcases ((M.δ q (fun j => (σ (heads j) j).1)).2 j).2 with d
    cases d <;> simp [TMDir.toInt]
  · intro j k hkold hknew
    rw [← hheads] at hkold
    rw [← hheads'] at hknew
    rw [heq]
    have hcoord : (k : ℤ) ≠ (nextHeads j : ℤ) := by
      intro hcoord
      apply hknew
      exact Fin.ext (by exact_mod_cast hcoord)
    simp only [hkold, hcoord, ↓reduceIte]
    apply Prod.ext
    · rfl
    · exact (hnone j k hkold).symm

/-- `MultiIsNthSuccessor M n σ σ'`: `σ'` is reached from `σ` by exactly `n` transitions of `M`
inside the window. -/
def MultiIsNthSuccessor {Γ Q : Type*} {k L : ℕ}
    (M : MultiTuringMachine Γ Q k) :
    ℕ → MultiTMConfig Γ Q k L → MultiTMConfig Γ Q k L → Prop
  | 0, σ, σ' => σ' = σ
  | n + 1, σ, σ' => ∃ σm, MultiIsNthSuccessor M n σ σm ∧ MultiIsSuccessor M σm σ'

/-- A bounded multi-tape run moves each track's head by at most the number of transitions and leaves
every cell farther than that from the initial head unchanged. The bound is stated per track, which
is what the multi-tape Lemma 4.5 needs to choose one window offset per track. -/
lemma multiIsNthSuccessor_locality {Γ Q : Type*} {k L n : ℕ}
    (M : MultiTuringMachine Γ Q k)
    {σ σ' : MultiTMConfig Γ Q k L}
    (hn : MultiIsNthSuccessor M n σ σ') (hv : MultiValid σ) :
    ∃ hv' : MultiValid σ',
      (∀ j, |(MultiValid.heads hv' j : ℤ) - (MultiValid.heads hv j : ℤ)| ≤ n) ∧
      (∀ j (k : Fin L), (n : ℤ) < |(k : ℤ) - (MultiValid.heads hv j : ℤ)| →
        σ' k j = σ k j) := by
  induction n generalizing σ σ' with
  | zero =>
    simp only [MultiIsNthSuccessor] at hn
    subst σ'
    exact ⟨hv, by simp, by intro j k _; rfl⟩
  | succ n ih =>
    obtain ⟨σm, hnm, hstep⟩ := hn
    obtain ⟨hvm, hboundm, hfarm⟩ := ih hnm hv
    obtain ⟨hv', hbound1, hfar1⟩ := multiIsSuccessor_locality M hstep hvm
    refine ⟨hv', ?_, ?_⟩
    · intro j
      have hboundm_abs :
          |(MultiValid.heads hvm j : ℤ) - (MultiValid.heads hv j : ℤ)| ≤ (n : ℤ) :=
        hboundm j
      have hbound1_abs :
          |(MultiValid.heads hv' j : ℤ) - (MultiValid.heads hvm j : ℤ)| ≤ (1 : ℤ) := by
        simpa [abs_sub_comm] using hbound1 j
      have htri :
          |(MultiValid.heads hv' j : ℤ) - (MultiValid.heads hv j : ℤ)| ≤
            |(MultiValid.heads hv' j : ℤ) - (MultiValid.heads hvm j : ℤ)| +
              |(MultiValid.heads hvm j : ℤ) - (MultiValid.heads hv j : ℤ)| :=
        abs_sub_le _ _ _
      have hnonneg1 :=
        abs_nonneg ((MultiValid.heads hv' j : ℤ) - (MultiValid.heads hvm j : ℤ))
      have hnonnegm :=
        abs_nonneg ((MultiValid.heads hvm j : ℤ) - (MultiValid.heads hv j : ℤ))
      omega
    · intro j k hk
      have hboundm_abs :
          |(MultiValid.heads hvm j : ℤ) - (MultiValid.heads hv j : ℤ)| ≤ (n : ℤ) :=
        hboundm j
      have hbound1_abs :
          |(MultiValid.heads hv' j : ℤ) - (MultiValid.heads hvm j : ℤ)| ≤ (1 : ℤ) := by
        simpa [abs_sub_comm] using hbound1 j
      have hk' : (n : ℤ) + 1 < |(k : ℤ) - (MultiValid.heads hv j : ℤ)| := by
        simpa using hk
      have htri :
          |(k : ℤ) - (MultiValid.heads hv j : ℤ)| ≤
            |(k : ℤ) - (MultiValid.heads hvm j : ℤ)| +
              |(MultiValid.heads hvm j : ℤ) - (MultiValid.heads hv j : ℤ)| :=
        abs_sub_le _ _ _
      have hnonnegk :=
        abs_nonneg ((k : ℤ) - (MultiValid.heads hvm j : ℤ))
      have hnonnegm :=
        abs_nonneg ((MultiValid.heads hvm j : ℤ) - (MultiValid.heads hv j : ℤ))
      have hkm : (1 : ℤ) < |(k : ℤ) - (MultiValid.heads hvm j : ℤ)| := by
        omega
      have hkne1 : k ≠ MultiValid.heads hvm j := by
        intro hcontra
        rw [hcontra] at hkm
        simp at hkm
      have hkne2 : k ≠ MultiValid.heads hv' j := by
        intro hcontra
        rw [hcontra] at hkm
        omega
      have hstep_eq := hfar1 j k hkne1 hkne2
      have hfar_eq := hfarm j k (by omega)
      rw [hstep_eq, hfar_eq]

/-- Restrict every tape to a possibly different finite interval.  The common child index is the
local coordinate, while `off j` records the physical offset on track `j`. -/
def MultiTMConfig.restrict {Γ Q : Type*} {k L width : ℕ}
    (σ : MultiTMConfig Γ Q k L) (off : Fin k → ℕ)
    (h : ∀ j, off j + width ≤ L) : MultiTMConfig Γ Q k width :=
  fun i j => σ ⟨off j + i, by have hj := h j; omega⟩ j

/-- Restricting a valid configuration to windows containing every head gives a valid
configuration. -/
lemma MultiValid.restrict_valid {Γ Q : Type*} {k L width : ℕ}
    {σ : MultiTMConfig Γ Q k L} (hv : MultiValid σ)
    (off : Fin k → ℕ) (h : ∀ j, off j + width ≤ L)
    (hlo : ∀ j, off j ≤ (MultiValid.heads hv j : ℕ))
    (hhi : ∀ j, (MultiValid.heads hv j : ℕ) < off j + width) :
    MultiValid (σ.restrict off h) := by
  let heads' : Fin k → Fin width := fun j =>
    ⟨(MultiValid.heads hv j : ℕ) - off j, by
      have hjlo := hlo j
      have hjhi := hhi j
      omega⟩
  refine ⟨MultiValid.state hv, heads', ?_, ?_⟩
  · intro j
    have hjlo := hlo j
    have hjhi := hhi j
    have hidx :
        (⟨off j + ((MultiValid.heads hv j : ℕ) - off j), by
          have hj := h j
          omega⟩ : Fin L) = MultiValid.heads hv j := by
      apply Fin.ext
      simp only
      omega
    show (σ ⟨off j + ((MultiValid.heads hv j : ℕ) - off j), by
      have hj := h j
      omega⟩ j).2 = some (MultiValid.state hv)
    rw [hidx]
    exact (MultiValid.spec hv).1 j
  · intro j i hi
    have hjlo := hlo j
    have hidx :
        (⟨off j + (i : ℕ), by
          have hj := h j
          omega⟩ : Fin L) ≠ MultiValid.heads hv j := by
      intro hidx
      apply hi
      apply Fin.ext
      change (i : ℕ) = ((MultiValid.heads hv j : ℕ) - off j)
      have hval := congrArg Fin.val hidx
      simp only at hval
      omega
    show (σ ⟨off j + (i : ℕ), by
      have hj := h j
      omega⟩ j).2 = none
    exact (MultiValid.spec hv).2 j _ hidx

/-- Restriction commutes with one coupled multi-tape step when every track has one cell of margin
on both sides of its old head.  The shared transition is preserved because the vector of read
symbols is read back exactly after the independent coordinate shifts. -/
lemma multiIsSuccessor_restrict {Γ Q : Type*} {k L width : ℕ}
    (M : MultiTuringMachine Γ Q k)
    {σ σ' : MultiTMConfig Γ Q k L}
    (hs : MultiIsSuccessor M σ σ') (hv : MultiValid σ)
    (off : Fin k → ℕ) (h : ∀ j, off j + width ≤ L)
    (hlo : ∀ j, off j + 1 ≤ (MultiValid.heads hv j : ℕ))
    (hhi : ∀ j, (MultiValid.heads hv j : ℕ) + 1 ≤ off j + width - 1) :
    MultiIsSuccessor M (σ.restrict off h) (σ'.restrict off h) := by
  obtain ⟨q, heads, hhead, hnone, nextState, nextHeads, hstate, hmove, heq⟩ := hs
  have hheads : heads = MultiValid.heads hv :=
    MultiValid.eq_heads_of_witness hv hhead
  have hheadlo : ∀ j, off j + 1 ≤ (heads j : ℕ) := by
    intro j
    simpa [hheads] using hlo j
  have hheadhi : ∀ j, (heads j : ℕ) + 1 ≤ off j + width - 1 := by
    intro j
    simpa [hheads] using hhi j
  have hdir : ∀ j,
      -1 ≤ ((M.δ q (fun j => (σ (heads j) j).1)).2 j).2.toInt ∧
        ((M.δ q (fun j => (σ (heads j) j).1)).2 j).2.toInt ≤ 1 := by
    intro j
    rcases ((M.δ q (fun j => (σ (heads j) j).1)).2 j).2 <;>
      simp [TMDir.toInt]
  have hnextlo : ∀ j, off j ≤ (nextHeads j : ℕ) := by
    intro j
    have hjmove := hmove j
    have hjlo := hheadlo j
    have hjdir := hdir j
    omega
  have hnextlt : ∀ j, (nextHeads j : ℕ) < off j + width := by
    intro j
    have hjmove := hmove j
    have hjhi := hheadhi j
    have hjdir := hdir j
    have hj := h j
    omega
  let oldHeads' : Fin k → Fin width := fun j =>
    ⟨(heads j : ℕ) - off j, by
      have hjlo := hheadlo j
      have hjhi := hheadhi j
      omega⟩
  let newHeads' : Fin k → Fin width := fun j =>
    ⟨(nextHeads j : ℕ) - off j, by
      have hjlo := hnextlo j
      have hjlt := hnextlt j
      omega⟩
  have holdShift : ∀ j, off j + (oldHeads' j : ℕ) = (heads j : ℕ) := by
    intro j
    dsimp [oldHeads']
    have hjlo := hheadlo j
    omega
  have hnewShift : ∀ j, off j + (newHeads' j : ℕ) = (nextHeads j : ℕ) := by
    intro j
    dsimp [newHeads']
    have hjlo := hnextlo j
    omega
  have hread :
      (fun j => (σ.restrict off h (oldHeads' j) j).1) =
        (fun j => (σ (heads j) j).1) := by
    funext j
    have hidx :
        (⟨off j + (oldHeads' j : ℕ), by have hj := h j; omega⟩ : Fin L) = heads j := by
      apply Fin.ext
      simp only
      exact holdShift j
    change (σ ⟨off j + (oldHeads' j : ℕ), by have hj := h j; omega⟩ j).1 =
      (σ (heads j) j).1
    rw [hidx]
  have holdcond (i : Fin width) (j : Fin k) :
      i = oldHeads' j ↔
        (⟨off j + (i : ℕ), by have hj := h j; omega⟩ : Fin L) = heads j := by
    constructor
    · intro hi
      apply Fin.ext
      change off j + (i : ℕ) = (heads j : ℕ)
      have hval := congrArg Fin.val hi
      have hjshift := holdShift j
      omega
    · intro hi
      apply Fin.ext
      have hval := congrArg Fin.val hi
      simp only at hval
      have hjshift := holdShift j
      omega
  have hnewcond (i : Fin width) (j : Fin k) :
      ((i : Fin width) : ℤ) = (newHeads' j : ℤ) ↔
        ((⟨off j + (i : ℕ), by have hj := h j; omega⟩ : Fin L) : ℤ) =
          (nextHeads j : ℤ) := by
    have hjshift := hnewShift j
    have hjnextlo := hnextlo j
    push_cast
    omega
  refine ⟨q, oldHeads', ?_, ?_, nextState, newHeads', ?_, ?_, ?_⟩
  · intro j
    have hidx :
        (⟨off j + (oldHeads' j : ℕ), by have hj := h j; omega⟩ : Fin L) = heads j := by
      apply Fin.ext
      simp only
      exact holdShift j
    change (σ ⟨off j + (oldHeads' j : ℕ), by have hj := h j; omega⟩ j).2 = some q
    rw [hidx]
    exact hhead j
  · intro j i hi
    have hidx :
        (⟨off j + (i : ℕ), by have hj := h j; omega⟩ : Fin L) ≠ heads j := by
      intro hidx
      apply hi
      apply Fin.ext
      have hval := congrArg Fin.val hidx
      simp only at hval
      have hjshift := holdShift j
      omega
    change (σ ⟨off j + (i : ℕ), by have hj := h j; omega⟩ j).2 = none
    exact hnone j _ hidx
  · rw [hread]
    exact hstate
  · intro j
    rw [hread]
    have hjmove := hmove j
    have hjshiftold := holdShift j
    have hjshiftnew := hnewShift j
    have hjlo := hheadlo j
    have hjdir := hdir j
    dsimp [oldHeads', newHeads']
    omega
  · intro i j
    change σ' ⟨off j + (i : ℕ), by have hj := h j; omega⟩ j = _
    rw [heq (⟨off j + (i : ℕ), by have hj := h j; omega⟩ : Fin L) j]
    rw [hread]
    congr 1
    · by_cases hiold : i = oldHeads' j
      · have hiold' := (holdcond i j).mp hiold
        rw [ite_eq_left hiold', ite_eq_left hiold]
      · have hiold' : ¬
            (⟨off j + (i : ℕ), by have hj := h j; omega⟩ : Fin L) = heads j := by
          intro hcontra
          exact hiold ((holdcond i j).mpr hcontra)
        rw [ite_eq_right hiold', ite_eq_right hiold]
        rfl
    · by_cases hinew : ((i : Fin width) : ℤ) = (newHeads' j : ℤ)
      · have hinew' := (hnewcond i j).mp hinew
        rw [ite_eq_left hinew', ite_eq_left hinew]
      · have hinew' : ¬
            ((⟨off j + (i : ℕ), by have hj := h j; omega⟩ : Fin L) : ℤ) =
              (nextHeads j : ℤ) := by
          intro hcontra
          exact hinew ((hnewcond i j).mpr hcontra)
        rw [ite_eq_right hinew', ite_eq_right hinew]

/-- Restriction commutes with an `n`-step run as long as every track keeps a margin of `n` cells
around its initial head. The offset may vary with the track, as needed by the five-way recursive
decomposition of the multi-tape construction. -/
lemma multiIsNthSuccessor_restrict {Γ Q : Type*} {k L width : ℕ}
    (M : MultiTuringMachine Γ Q k)
    {σ σ' : MultiTMConfig Γ Q k L}
    (hv : MultiValid σ)
    (off : Fin k → ℕ) (h : ∀ j, off j + width ≤ L) :
    ∀ n : ℕ, MultiIsNthSuccessor M n σ σ' →
      (∀ j, off j + n ≤ (MultiValid.heads hv j : ℕ)) →
      (∀ j, (MultiValid.heads hv j : ℕ) + n ≤ off j + width - 1) →
      MultiIsNthSuccessor M n (σ.restrict off h) (σ'.restrict off h) := by
  intro n
  induction n generalizing σ' with
  | zero =>
    intro hn _ _
    simp only [MultiIsNthSuccessor] at hn
    subst σ'
    rfl
  | succ n ih =>
    intro hn hlo hhi
    obtain ⟨σm, hnm, hstep⟩ := hn
    have hlo' : ∀ j, off j + n ≤ (MultiValid.heads hv j : ℕ) := by
      intro j
      have hjlo := hlo j
      omega
    have hhi' : ∀ j, (MultiValid.heads hv j : ℕ) + n ≤ off j + width - 1 := by
      intro j
      have hjhi := hhi j
      omega
    obtain ⟨hvm, hboundm, _⟩ := multiIsNthSuccessor_locality M hnm hv
    have hvmarginlo : ∀ j, off j + 1 ≤ (MultiValid.heads hvm j : ℕ) := by
      intro j
      have hjlo := hlo j
      have hb := abs_le.mp (hboundm j)
      omega
    have hvmarginhi :
        ∀ j, (MultiValid.heads hvm j : ℕ) + 1 ≤ off j + width - 1 := by
      intro j
      have hjhi := hhi j
      have hb := abs_le.mp (hboundm j)
      omega
    have hrestr :
        MultiIsNthSuccessor M n (σ.restrict off h) (σm.restrict off h) :=
      ih hnm hlo' hhi'
    have hstep' :=
      multiIsSuccessor_restrict M hstep hvm off h hvmarginlo hvmarginhi
    exact ⟨σm.restrict off h, hrestr, hstep'⟩

end
end
end PCP.BGHSV05
