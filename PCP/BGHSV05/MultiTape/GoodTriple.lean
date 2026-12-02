import PCP.BGHSV05.MultiTape.Window

/-!
# Good triples of multi-tape configurations (Lemma 4.5)

This file proves a multi-tape version of Lemma 4.5 of Ben-Sasson, Goldreich, Harsha, Sudan and
Vadhan, *Short PCPs Verifiable in Polylogarithmic Time*, for the finite-window multi-tape machine.
The paper states the lemma for one tape: a good triple of `8L`-symbol configurations is the
combination of two good triples of half the length, at window offsets `h, h' ∈ {0, …, 4}`.  Here
every tape has its own pair of offsets, while the transition still reads one shared state and one
symbol vector.  The proof uses the finite-window restriction and locality theorems of
`PCP.BGHSV05.MultiTape.Window` directly, without encoding the machine into a single tape.  The
main result is `multiLemma4_5`.
-/

namespace PCP.BGHSV05
section

noncomputable section

/-- A valid multi-tape configuration is safe when every track head lies in the middle half of its
length-`8 * L` window. -/
def MultiSafe {Γ Q : Type*} {k L : ℕ}
    (σ : MultiTMConfig Γ Q k (8 * L)) : Prop :=
  ∃ hv : MultiValid σ,
    ∀ j, 2 * L ≤ (MultiValid.heads hv j : ℕ) ∧
      (MultiValid.heads hv j : ℕ) ≤ 6 * L - 1

/-- A multi-tape good triple: a safe initial configuration followed by two `L`-step runs. -/
def MultiGood {Γ Q : Type*} {k : ℕ} (M : MultiTuringMachine Γ Q k) (L : ℕ)
    (σI σM σF : MultiTMConfig Γ Q k (8 * L)) : Prop :=
  MultiSafe σI ∧ MultiIsNthSuccessor M L σI σM ∧ MultiIsNthSuccessor M L σM σF

/-- Splitting an `(a + b)`-step multi-tape run into an `a`-step run followed by a `b`-step run. -/
lemma multiIsNthSuccessor_add {Γ Q : Type*} {k L : ℕ}
    (M : MultiTuringMachine Γ Q k) (a b : ℕ)
    (σ σ'' : MultiTMConfig Γ Q k L) :
    MultiIsNthSuccessor M (a + b) σ σ'' ↔
      ∃ σm, MultiIsNthSuccessor M a σ σm ∧ MultiIsNthSuccessor M b σm σ'' := by
  induction b generalizing σ'' with
  | zero => simp [MultiIsNthSuccessor]
  | succ b ih =>
    constructor
    · rintro ⟨σp, hp, hs⟩
      obtain ⟨σm, ham, hmp⟩ := (ih σp).mp hp
      exact ⟨σm, ham, σp, hmp, hs⟩
    · rintro ⟨σm, ham, σp, hmp, hs⟩
      exact ⟨σp, (ih σp).mpr ⟨σm, ham, hmp⟩, hs⟩

/-- Replace the contents of a length-`width` interval on every track by a multi-tape window. -/
def MultiTMConfig.graft {Γ Q : Type*} {k L width : ℕ}
    (σ : MultiTMConfig Γ Q k L) (off : Fin k → ℕ)
    (τ : MultiTMConfig Γ Q k width) : MultiTMConfig Γ Q k L :=
  fun i j => if hk : (i : ℕ) < off j ∨ off j + width ≤ (i : ℕ) then σ i j
    else τ ⟨(i : ℕ) - off j, by omega⟩ j

/-- A trackwise graft agrees with the original configuration outside every track's window. -/
lemma MultiTMConfig.graft_outside {Γ Q : Type*} {k L width : ℕ}
    (σ : MultiTMConfig Γ Q k L) (off : Fin k → ℕ)
    (τ : MultiTMConfig Γ Q k width) (i : Fin L) (j : Fin k)
    (hi : (i : ℕ) < off j ∨ off j + width ≤ (i : ℕ)) :
    σ.graft off τ i j = σ i j := by
  exact dite_eq_left hi

/-- Restricting a grafted configuration recovers the inserted multi-tape window. -/
lemma MultiTMConfig.restrict_graft {Γ Q : Type*} {k L width : ℕ}
    (σ : MultiTMConfig Γ Q k L) (off : Fin k → ℕ)
    (h : ∀ j, off j + width ≤ L) (τ : MultiTMConfig Γ Q k width) :
    (σ.graft off τ).restrict off h = τ := by
  funext i j
  change (if hk : off j + (i : ℕ) < off j ∨ off j + width ≤ off j + (i : ℕ) then
      σ ⟨off j + (i : ℕ), by have hj := h j; omega⟩ j
    else τ ⟨off j + (i : ℕ) - off j, by omega⟩ j) = τ i j
  rw [dite_eq_right (by omega)]
  apply congrArg (fun x : Fin width => τ x j)
  apply Fin.ext
  simp only
  omega

/-- Reflect one restricted multi-tape step to the full window when the old head is confined to the
window and the full successor agrees with the source outside it. -/
lemma multiIsSuccessor_unrestrict {Γ Q : Type*} {k L width : ℕ}
    (M : MultiTuringMachine Γ Q k) (off : Fin k → ℕ)
    (h : ∀ j, off j + width ≤ L)
    {σ σ' : MultiTMConfig Γ Q k L}
    (hnohead : ∀ (i : Fin L) (j : Fin k),
      (i : ℕ) < off j ∨ off j + width ≤ (i : ℕ) → (σ i j).2 = none)
    (houtside : ∀ (i : Fin L) (j : Fin k),
      (i : ℕ) < off j ∨ off j + width ≤ (i : ℕ) → σ' i j = σ i j)
    (hs : MultiIsSuccessor M (σ.restrict off h) (σ'.restrict off h)) :
    MultiIsSuccessor M σ σ' := by
  obtain ⟨q, heads', hhead', hnone', nextState, nextHeads', hstate', hmove', heq'⟩ := hs
  let heads : Fin k → Fin L := fun j =>
    ⟨off j + (heads' j : ℕ), by have hj := h j; omega⟩
  let nextHeads : Fin k → Fin L := fun j =>
    ⟨off j + (nextHeads' j : ℕ), by have hj := h j; omega⟩
  have hreadVec :
      (fun j => ((σ.restrict off h) (heads' j) j).1) =
        (fun j => (σ (heads j) j).1) := by
    funext j
    rfl
  rw [hreadVec] at hstate' hmove' heq'
  refine ⟨q, heads, ?_, ?_, nextState, nextHeads, ?_, ?_, ?_⟩
  · intro j
    simpa [MultiTMConfig.restrict, heads] using hhead' j
  · intro j i hi
    by_cases hout : (i : ℕ) < off j ∨ off j + width ≤ (i : ℕ)
    · exact hnohead i j hout
    · have hleft : off j ≤ (i : ℕ) := by omega
      have hright : (i : ℕ) - off j < width := by omega
      let i' : Fin width := ⟨(i : ℕ) - off j, hright⟩
      have hidx :
          (⟨off j + (i' : ℕ), by have hj := h j; omega⟩ : Fin L) = i := by
        apply Fin.ext
        dsimp [i']
        omega
      have hi' : i' ≠ heads' j := by
        intro hc
        apply hi
        apply Fin.ext
        have hc' := congrArg Fin.val hc
        have hc'' : (i : ℕ) - off j = (heads' j : ℕ) := by
          simpa [i'] using hc'
        dsimp [heads]
        omega
      have hnone := hnone' j i' hi'
      change (σ ⟨off j + (i' : ℕ), by have hj := h j; omega⟩ j).2 = none at hnone
      rw [hidx] at hnone
      exact hnone
  · exact hstate'
  · intro j
    have hj := hmove' j
    have hj' : (nextHeads' j : ℤ) = (heads' j : ℤ) +
        ((M.δ q (fun j =>
          (σ ⟨off j + (heads' j : ℕ), by have hj := h j; omega⟩ j).1)).2 j).2.toInt := by
      exact hj
    dsimp [heads, nextHeads]
    omega
  · intro i j
    by_cases hout : (i : ℕ) < off j ∨ off j + width ≤ (i : ℕ)
    · have hiold : i ≠ heads j := by
        intro hc
        have hc' := congrArg Fin.val hc
        dsimp [heads] at hc'
        rcases hout with hout | hout <;> omega
      have hnew : (i : ℤ) ≠ (nextHeads j : ℤ) := by
        intro hc
        have hc' : (i : ℕ) = (nextHeads j : ℕ) := by exact_mod_cast hc
        dsimp [nextHeads] at hc'
        rcases hout with hout | hout <;> omega
      rw [houtside i j hout]
      simp [hiold, hnew]
      exact Prod.ext rfl (hnohead i j hout)
    · have hleft : off j ≤ (i : ℕ) := by omega
      have hright : (i : ℕ) - off j < width := by omega
      let i' : Fin width := ⟨(i : ℕ) - off j, hright⟩
      have hidx :
          (⟨off j + (i' : ℕ), by have hj := h j; omega⟩ : Fin L) = i := by
        apply Fin.ext
        dsimp [i']
        omega
      have holdcond (r : Fin width) :
          r = heads' j ↔
            (⟨off j + (r : ℕ), by have hj := h j; omega⟩ : Fin L) = heads j := by
        constructor
        · intro hr
          apply Fin.ext
          have hr' := congrArg Fin.val hr
          dsimp [heads]
          omega
        · intro hr
          apply Fin.ext
          have hr' := congrArg Fin.val hr
          dsimp [heads] at hr'
          omega
      have hnewcond (r : Fin width) :
          (r : ℤ) = (nextHeads' j : ℤ) ↔
            ((⟨off j + (r : ℕ), by have hj := h j; omega⟩ : Fin L) : ℤ) =
              (nextHeads j : ℤ) := by
        dsimp [nextHeads]
        omega
      have heq := heq' i' j
      change σ' ⟨off j + (i' : ℕ), by have hj := h j; omega⟩ j = _ at heq
      rw [hidx] at heq
      rw [heq]
      congr 1
      · by_cases hiold : i' = heads' j
        · have hiold' := (holdcond i').mp hiold
          have hiold'' : i = heads j := by rw [← hidx]; exact hiold'
          simp only [hiold, hiold'', ↓reduceIte]
        · have hiold' :
              (⟨off j + (i' : ℕ), by have hj := h j; omega⟩ : Fin L) ≠ heads j := by
            intro hcontra
            exact hiold ((holdcond i').mpr hcontra)
          have hiold'' : i ≠ heads j := by
            intro hcontra
            exact hiold' (hidx.symm ▸ hcontra)
          simp only [hiold, hiold'', ↓reduceIte]
          change (σ ⟨off j + (i' : ℕ), by have hj := h j; omega⟩ j).1 = (σ i j).1
          rw [hidx]
      · by_cases hinew : (i' : ℤ) = (nextHeads' j : ℤ)
        · have hinew' := (hnewcond i').mp hinew
          have hinew'' : (i : ℤ) = (nextHeads j : ℤ) := by
            rw [← hidx]
            exact hinew'
          simp only [hinew, hinew'', ↓reduceIte]
        · have hinew' :
              ¬ ((⟨off j + (i' : ℕ), by have hj := h j; omega⟩ : Fin L) : ℤ) =
                (nextHeads j : ℤ) := by
            intro hcontra
            exact hinew ((hnewcond i').mpr hcontra)
          have hinew'' : ¬ (i : ℤ) = (nextHeads j : ℤ) := by
            intro hcontra
            exact hinew' (by rw [hidx]; exact hcontra)
          simp only [hinew, hinew'', ↓reduceIte]

/-- Reflect an arbitrary-length restricted multi-tape run to the full configuration by grafting its
intermediate windows back into the source. -/
lemma multiIsNthSuccessor_unrestrict {Γ Q : Type*} {k L width : ℕ}
    (M : MultiTuringMachine Γ Q k) (off : Fin k → ℕ)
    (h : ∀ j, off j + width ≤ L) :
    ∀ (n : ℕ) (σ σ' : MultiTMConfig Γ Q k L),
      (∀ (i : Fin L) (j : Fin k),
        (i : ℕ) < off j ∨ off j + width ≤ (i : ℕ) → (σ i j).2 = none) →
      (∀ (i : Fin L) (j : Fin k),
        (i : ℕ) < off j ∨ off j + width ≤ (i : ℕ) → σ' i j = σ i j) →
      MultiIsNthSuccessor M n (σ.restrict off h) (σ'.restrict off h) →
      MultiIsNthSuccessor M n σ σ' := by
  intro n
  induction n with
  | zero =>
    intro σ σ' hnohead houtside hn
    simp only [MultiIsNthSuccessor] at hn ⊢
    funext i j
    by_cases hout : (i : ℕ) < off j ∨ off j + width ≤ (i : ℕ)
    · exact houtside i j hout
    · have hleft : off j ≤ (i : ℕ) := by omega
      have hright : (i : ℕ) - off j < width := by omega
      let i' : Fin width := ⟨(i : ℕ) - off j, hright⟩
      have hidx :
          (⟨off j + (i' : ℕ), by have hj := h j; omega⟩ : Fin L) = i := by
        apply Fin.ext
        dsimp [i']
        omega
      have hval := congrFun (congrFun hn i') j
      change σ' ⟨off j + (i' : ℕ), by have hj := h j; omega⟩ j =
        σ ⟨off j + (i' : ℕ), by have hj := h j; omega⟩ j at hval
      rw [hidx] at hval
      exact hval
  | succ n ih =>
    intro σ σ' hnohead houtside hn
    obtain ⟨ρw, hnρ, hsρ⟩ := hn
    refine ⟨σ.graft off ρw, ?_, ?_⟩
    · apply ih σ (σ.graft off ρw)
        hnohead (fun i j hi => MultiTMConfig.graft_outside σ off ρw i j hi) ?_
      rw [MultiTMConfig.restrict_graft σ off h ρw]
      exact hnρ
    · apply multiIsSuccessor_unrestrict M off h
      · intro i j hi
        rw [MultiTMConfig.graft_outside σ off ρw i j hi]
        exact hnohead i j hi
      · intro i j hi
        rw [MultiTMConfig.graft_outside σ off ρw i j hi]
        exact houtside i j hi
      · rw [MultiTMConfig.restrict_graft σ off h ρw]
        exact hsρ

/-! ### Lemma 4.5 with one window offset per tape -/

/-- The forward direction of `multiLemma4_5`.  A multi-tape `2 * ℓ` good triple decomposes into
two `ℓ` good triples with an independent window offset on every tape.  The four outer child
configurations `σI', σF', σI'', σF''` are the windows of `σI`, `σM`, `σM`, `σF`, and each of the
two parent runs leaves the tape unchanged outside its trackwise window. -/
lemma multiLemma4_5_forward {Γ Q : Type*} {k : ℕ} [NeZero k]
    (M : MultiTuringMachine Γ Q k) (ℓ : ℕ)
    (σI σM σF : MultiTMConfig Γ Q k (8 * (2 * ℓ)))
    (hgood : MultiGood M (2 * ℓ) σI σM σF) :
    ∃ (hd hd' : Fin k → Fin 5)
      (σI' σM' σF' σI'' σM'' σF'' : MultiTMConfig Γ Q k (8 * ℓ)),
      MultiGood M ℓ σI' σM' σF' ∧ MultiGood M ℓ σI'' σM'' σF'' ∧
      (∀ i : Fin (8 * ℓ), ∀ j : Fin k,
        σI' i j = σI ⟨(hd j).val * (2 * ℓ) + i.val, by
          exact finFive_mul_two_add_lt (hd j) i.isLt⟩ j ∧
        σF' i j = σM ⟨(hd j).val * (2 * ℓ) + i.val, by
          exact finFive_mul_two_add_lt (hd j) i.isLt⟩ j ∧
        σI'' i j = σM ⟨(hd' j).val * (2 * ℓ) + i.val, by
          exact finFive_mul_two_add_lt (hd' j) i.isLt⟩ j ∧
        σF'' i j = σF ⟨(hd' j).val * (2 * ℓ) + i.val, by
          exact finFive_mul_two_add_lt (hd' j) i.isLt⟩ j) ∧
      (∀ i : Fin (8 * (2 * ℓ)), ∀ j : Fin k,
        ((i : ℕ) < (hd j).val * (2 * ℓ) ∨
          (hd j).val * (2 * ℓ) + 8 * ℓ ≤ (i : ℕ)) → σM i j = σI i j) ∧
      (∀ i : Fin (8 * (2 * ℓ)), ∀ j : Fin k,
        ((i : ℕ) < (hd' j).val * (2 * ℓ) ∨
          (hd' j).val * (2 * ℓ) + 8 * ℓ ≤ (i : ℕ)) → σF i j = σM i j) := by
  obtain ⟨hsafe, hIM, hMF⟩ := hgood
  obtain ⟨hvI, hIbounds⟩ := hsafe
  let j₀ : Fin k := ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩
  have hℓ : 0 < ℓ := by
    have hjlt := (MultiValid.heads hvI j₀).isLt
    have hjlo := (hIbounds j₀).1
    omega
  obtain ⟨hvM, hboundM, hfarM⟩ := multiIsNthSuccessor_locality M hIM hvI
  obtain ⟨σh1, hI1, h1M⟩ :=
    (multiIsNthSuccessor_add M ℓ ℓ σI σM).mp (by rwa [← two_mul])
  obtain ⟨σh2, hM2, h2F⟩ :=
    (multiIsNthSuccessor_add M ℓ ℓ σM σF).mp (by rwa [← two_mul])
  obtain ⟨hvH1, hboundH1, _⟩ := multiIsNthSuccessor_locality M hI1 hvI
  obtain ⟨hvH2, hboundH2, _⟩ := multiIsNthSuccessor_locality M hM2 hvM
  obtain ⟨hvF, hboundF, hfarF⟩ := multiIsNthSuccessor_locality M hMF hvM

  have hoffsetI : ∀ j : Fin k, ∃ c : ℕ,
      c ≤ 4 ∧ c * (2 * ℓ) + 2 * ℓ ≤ (MultiValid.heads hvI j : ℕ) ∧
        (MultiValid.heads hvI j : ℕ) ≤ c * (2 * ℓ) + 6 * ℓ - 1 := by
    intro j
    have hjlo := (hIbounds j).1
    have hjlo' : 2 * ℓ ≤ (MultiValid.heads hvI j : ℕ) := by omega
    apply exists_window_offset hℓ hjlo'
    have hjhi := (hIbounds j).2
    have hjlt := (MultiValid.heads hvI j).isLt
    omega
  choose cI hcI hcloI hchiI using hoffsetI
  let hd : Fin k → Fin 5 := fun j => ⟨cI j, by have := hcI j; omega⟩
  let offI : Fin k → ℕ := fun j => (hd j).val * (2 * ℓ)
  have hoffI : ∀ j, offI j + 8 * ℓ ≤ 8 * (2 * ℓ) := by
    intro j
    have hj4 : (hd j).val ≤ 4 := by omega
    have hjmul := Nat.mul_le_mul_right (2 * ℓ) hj4
    dsimp [offI]
    omega
  have hcloIOff : ∀ j, offI j + 2 * ℓ ≤ (MultiValid.heads hvI j : ℕ) := by
    intro j
    simpa [offI, hd] using hcloI j
  have hchiIOff : ∀ j, (MultiValid.heads hvI j : ℕ) ≤ offI j + 6 * ℓ - 1 := by
    intro j
    simpa [offI, hd] using hchiI j

  have hoffsetM : ∀ j : Fin k, ∃ c : ℕ,
      c ≤ 4 ∧ c * (2 * ℓ) + 2 * ℓ ≤ (MultiValid.heads hvM j : ℕ) ∧
        (MultiValid.heads hvM j : ℕ) ≤ c * (2 * ℓ) + 6 * ℓ - 1 := by
    intro j
    have hb := abs_le.mp (hboundM j)
    apply exists_window_offset hℓ
    · have hjlo := (hIbounds j).1
      omega
    · have hjhi := (hIbounds j).2
      omega
  choose cM hcM hcloM hchiM using hoffsetM
  let hd' : Fin k → Fin 5 := fun j => ⟨cM j, by have := hcM j; omega⟩
  let offM : Fin k → ℕ := fun j => (hd' j).val * (2 * ℓ)
  have hoffM : ∀ j, offM j + 8 * ℓ ≤ 8 * (2 * ℓ) := by
    intro j
    have hj4 : (hd' j).val ≤ 4 := by omega
    have hjmul := Nat.mul_le_mul_right (2 * ℓ) hj4
    dsimp [offM]
    omega
  have hcloMOff : ∀ j, offM j + 2 * ℓ ≤ (MultiValid.heads hvM j : ℕ) := by
    intro j
    simpa [offM, hd'] using hcloM j
  have hchiMOff : ∀ j, (MultiValid.heads hvM j : ℕ) ≤ offM j + 6 * ℓ - 1 := by
    intro j
    simpa [offM, hd'] using hchiM j

  have restrict_safe : ∀ (σ : MultiTMConfig Γ Q k (8 * (2 * ℓ)))
      (hv : MultiValid σ) (off : Fin k → ℕ)
      (hoff : ∀ j, off j + 8 * ℓ ≤ 8 * (2 * ℓ))
      (hlo : ∀ j, off j + 2 * ℓ ≤ (MultiValid.heads hv j : ℕ))
      (hhi : ∀ j, (MultiValid.heads hv j : ℕ) ≤ off j + 6 * ℓ - 1),
      MultiSafe (σ.restrict off hoff) := by
    intro σ hv off hoff hlo hhi
    have hrestrictlo : ∀ j, off j ≤ (MultiValid.heads hv j : ℕ) := by
      intro j
      have hjlo := hlo j
      omega
    have hrestricthi : ∀ j, (MultiValid.heads hv j : ℕ) < off j + 8 * ℓ := by
      intro j
      have hjhi := hhi j
      have hjell := hℓ
      omega
    have hv' : MultiValid (σ.restrict off hoff) :=
      MultiValid.restrict_valid hv off hoff
        hrestrictlo hrestricthi
    let localHeads : Fin k → Fin (8 * ℓ) := fun j =>
      ⟨(MultiValid.heads hv j : ℕ) - off j, by
        have hjlo := hlo j
        have hjhi := hhi j
        omega⟩
    have hlocal : localHeads = MultiValid.heads hv' := by
      apply MultiValid.eq_heads_of_witness hv'
      intro j
      have hidx :
          (⟨off j + (localHeads j : ℕ), by have hj := hoff j; omega⟩ :
            Fin (8 * (2 * ℓ))) = MultiValid.heads hv j := by
        have hjlo := hlo j
        apply Fin.ext
        dsimp [localHeads]
        omega
      change (σ ⟨off j + (localHeads j : ℕ), by have hj := hoff j; omega⟩ j).2 = _
      rw [hidx]
      exact (MultiValid.spec hv).1 j
    refine ⟨hv', ?_⟩
    intro j
    have hjlo := hlo j
    have hjhi := hhi j
    rw [← hlocal]
    dsimp [localHeads]
    constructor <;> omega

  have hsafe1 : MultiSafe (σI.restrict offI hoffI) :=
    restrict_safe σI hvI offI hoffI hcloIOff hchiIOff
  have hsafe2 : MultiSafe (σM.restrict offM hoffM) :=
    restrict_safe σM hvM offM hoffM hcloMOff hchiMOff
  have hI1lo : ∀ j, offI j + ℓ ≤ (MultiValid.heads hvI j : ℕ) := by
    intro j
    have hj := hcloIOff j
    omega
  have hI1hi : ∀ j,
      (MultiValid.heads hvI j : ℕ) + ℓ ≤ offI j + 8 * ℓ - 1 := by
    intro j
    have hj := hchiIOff j
    omega
  have hI1' :
      MultiIsNthSuccessor M ℓ (σI.restrict offI hoffI) (σh1.restrict offI hoffI) :=
    multiIsNthSuccessor_restrict M hvI offI hoffI ℓ hI1 hI1lo hI1hi
  have hM2lo : ∀ j, offM j + ℓ ≤ (MultiValid.heads hvM j : ℕ) := by
    intro j
    have hj := hcloMOff j
    omega
  have hM2hi : ∀ j,
      (MultiValid.heads hvM j : ℕ) + ℓ ≤ offM j + 8 * ℓ - 1 := by
    intro j
    have hj := hchiMOff j
    omega
  have h1M' :
      MultiIsNthSuccessor M ℓ (σh1.restrict offI hoffI) (σM.restrict offI hoffI) := by
    have hmarginlo : ∀ j, offI j + ℓ ≤ (MultiValid.heads hvH1 j : ℕ) := by
      intro j
      have hb := abs_le.mp (hboundH1 j)
      have hj := hcloIOff j
      have hj' : (offI j : ℤ) + (2 * ℓ : ℤ) ≤
          (MultiValid.heads hvI j : ℤ) := by exact_mod_cast hj
      omega
    have hmarginhi : ∀ j,
        (MultiValid.heads hvH1 j : ℕ) + ℓ ≤ offI j + 8 * ℓ - 1 := by
      intro j
      have hb := abs_le.mp (hboundH1 j)
      have hj := hchiIOff j
      have hpos : 1 ≤ offI j + 6 * ℓ := by omega
      have hj' : (MultiValid.heads hvI j : ℤ) ≤
          (offI j : ℤ) + (6 * ℓ : ℤ) - 1 := by exact_mod_cast hj
      omega
    exact multiIsNthSuccessor_restrict M hvH1 offI hoffI ℓ h1M hmarginlo hmarginhi
  have hM2' :
      MultiIsNthSuccessor M ℓ (σM.restrict offM hoffM) (σh2.restrict offM hoffM) :=
    multiIsNthSuccessor_restrict M hvM offM hoffM ℓ hM2 hM2lo hM2hi
  have h2F' :
      MultiIsNthSuccessor M ℓ (σh2.restrict offM hoffM) (σF.restrict offM hoffM) := by
    have hmarginlo : ∀ j, offM j + ℓ ≤ (MultiValid.heads hvH2 j : ℕ) := by
      intro j
      have hb := abs_le.mp (hboundH2 j)
      have hj := hcloMOff j
      have hj' : (offM j : ℤ) + (2 * ℓ : ℤ) ≤
          (MultiValid.heads hvM j : ℤ) := by exact_mod_cast hj
      omega
    have hmarginhi : ∀ j,
        (MultiValid.heads hvH2 j : ℕ) + ℓ ≤ offM j + 8 * ℓ - 1 := by
      intro j
      have hb := abs_le.mp (hboundH2 j)
      have hj := hchiMOff j
      have hpos : 1 ≤ offM j + 6 * ℓ := by omega
      have hj' : (MultiValid.heads hvM j : ℤ) ≤
          (offM j : ℤ) + (6 * ℓ : ℤ) - 1 := by exact_mod_cast hj
      omega
    exact multiIsNthSuccessor_restrict M hvH2 offM hoffM ℓ h2F hmarginlo hmarginhi
  have hgood1 : MultiGood M ℓ (σI.restrict offI hoffI) (σh1.restrict offI hoffI)
      (σM.restrict offI hoffI) := ⟨hsafe1, hI1', h1M'⟩
  have hgood2 : MultiGood M ℓ (σM.restrict offM hoffM) (σh2.restrict offM hoffM)
      (σF.restrict offM hoffM) := ⟨hsafe2, hM2', h2F'⟩
  have hitem2 : ∀ i : Fin (8 * (2 * ℓ)), ∀ j : Fin k,
      ((i : ℕ) < offI j ∨ offI j + 8 * ℓ ≤ (i : ℕ)) → σM i j = σI i j := by
    intro i j hi
    have hjlo := hcloIOff j
    have hjhi := hchiIOff j
    have hdist : (2 * ℓ : ℤ) <
        |(i : ℤ) - (MultiValid.heads hvI j : ℤ)| := by
      rw [lt_abs]
      rcases hi with hi | hi <;> omega
    exact hfarM j i hdist
  have hitem3 : ∀ i : Fin (8 * (2 * ℓ)), ∀ j : Fin k,
      ((i : ℕ) < offM j ∨ offM j + 8 * ℓ ≤ (i : ℕ)) → σF i j = σM i j := by
    intro i j hi
    have hjlo := hcloMOff j
    have hjhi := hchiMOff j
    have hdist : (2 * ℓ : ℤ) <
        |(i : ℤ) - (MultiValid.heads hvM j : ℤ)| := by
      rw [lt_abs]
      rcases hi with hi | hi <;> omega
    exact hfarF j i hdist
  refine ⟨hd, hd', σI.restrict offI hoffI, σh1.restrict offI hoffI,
    σM.restrict offI hoffI, σM.restrict offM hoffM, σh2.restrict offM hoffM,
    σF.restrict offM hoffM, hgood1, hgood2, ?_, hitem2, ?_⟩
  · intro i j
    dsimp [MultiTMConfig.restrict, offI, offM]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · exact hitem3

/-- The reverse direction of `multiLemma4_5`.  Safety of the two child triples places the parent
heads inside their trackwise windows, after which grafting the child runs back
(`multiIsNthSuccessor_unrestrict`) rebuilds both full `2 * ℓ`-step runs; safety of `σI` is the
safety clause of the parent triple. -/
lemma multiLemma4_5_reverse {Γ Q : Type*} {k : ℕ} [NeZero k]
    (M : MultiTuringMachine Γ Q k) (ℓ : ℕ)
    (σI σM σF : MultiTMConfig Γ Q k (8 * (2 * ℓ)))
    (hsafe : MultiSafe σI)
    (hdec :
      ∃ (hd hd' : Fin k → Fin 5)
        (σI' σM' σF' σI'' σM'' σF'' : MultiTMConfig Γ Q k (8 * ℓ)),
        MultiGood M ℓ σI' σM' σF' ∧ MultiGood M ℓ σI'' σM'' σF'' ∧
        (∀ i : Fin (8 * ℓ), ∀ j : Fin k,
          σI' i j = σI ⟨(hd j).val * (2 * ℓ) + i.val, by
            exact finFive_mul_two_add_lt (hd j) i.isLt⟩ j ∧
          σF' i j = σM ⟨(hd j).val * (2 * ℓ) + i.val, by
            exact finFive_mul_two_add_lt (hd j) i.isLt⟩ j ∧
          σI'' i j = σM ⟨(hd' j).val * (2 * ℓ) + i.val, by
            exact finFive_mul_two_add_lt (hd' j) i.isLt⟩ j ∧
          σF'' i j = σF ⟨(hd' j).val * (2 * ℓ) + i.val, by
            exact finFive_mul_two_add_lt (hd' j) i.isLt⟩ j) ∧
        (∀ i : Fin (8 * (2 * ℓ)), ∀ j : Fin k,
          ((i : ℕ) < (hd j).val * (2 * ℓ) ∨
            (hd j).val * (2 * ℓ) + 8 * ℓ ≤ (i : ℕ)) → σM i j = σI i j) ∧
        (∀ i : Fin (8 * (2 * ℓ)), ∀ j : Fin k,
          ((i : ℕ) < (hd' j).val * (2 * ℓ) ∨
            (hd' j).val * (2 * ℓ) + 8 * ℓ ≤ (i : ℕ)) → σF i j = σM i j)) :
    MultiGood M (2 * ℓ) σI σM σF := by
  obtain ⟨hd, hd', σI', σM', σF', σI'', σM'', σF'', hg1, hg2, hitem1, hitem2, hitem3⟩ := hdec
  let offI : Fin k → ℕ := fun j => (hd j).val * (2 * ℓ)
  let offM : Fin k → ℕ := fun j => (hd' j).val * (2 * ℓ)
  have hoffI : ∀ j, offI j + 8 * ℓ ≤ 8 * (2 * ℓ) := by
    intro j
    have hj4 : (hd j).val ≤ 4 := by omega
    have hjmul := Nat.mul_le_mul_right (2 * ℓ) hj4
    dsimp [offI]
    omega
  have hoffM : ∀ j, offM j + 8 * ℓ ≤ 8 * (2 * ℓ) := by
    intro j
    have hj4 : (hd' j).val ≤ 4 := by omega
    have hjmul := Nat.mul_le_mul_right (2 * ℓ) hj4
    dsimp [offM]
    omega
  have eI : σI.restrict offI hoffI = σI' := by
    funext i j
    simpa [MultiTMConfig.restrict, offI] using (hitem1 i j).1.symm
  have eF : σM.restrict offI hoffI = σF' := by
    funext i j
    simpa [MultiTMConfig.restrict, offI] using (hitem1 i j).2.1.symm
  have eI' : σM.restrict offM hoffM = σI'' := by
    funext i j
    simpa [MultiTMConfig.restrict, offM] using (hitem1 i j).2.2.1.symm
  have eF' : σF.restrict offM hoffM = σF'' := by
    funext i j
    simpa [MultiTMConfig.restrict, offM] using (hitem1 i j).2.2.2.symm
  have hsafeI : MultiSafe (σI.restrict offI hoffI) := by
    rw [eI]
    exact hg1.1
  have hsafeM : MultiSafe (σM.restrict offM hoffM) := by
    rw [eI']
    exact hg2.1
  have outside_nohead : ∀ (σ : MultiTMConfig Γ Q k (8 * (2 * ℓ)))
      (hv : MultiValid σ) (off : Fin k → ℕ)
      (hoff : ∀ j, off j + 8 * ℓ ≤ 8 * (2 * ℓ))
      (hchild : MultiSafe (σ.restrict off hoff)),
      ∀ (i : Fin (8 * (2 * ℓ))) (j : Fin k),
        ((i : ℕ) < off j ∨ off j + 8 * ℓ ≤ (i : ℕ)) → (σ i j).2 = none := by
    intro σ hv off hoff hchild i j hi
    obtain ⟨hvw, _⟩ := hchild
    let fullHeads : Fin k → Fin (8 * (2 * ℓ)) := fun j =>
      ⟨off j + (MultiValid.heads hvw j : ℕ), by have hj := hoff j; omega⟩
    have hfull : fullHeads = MultiValid.heads hv := by
      apply MultiValid.eq_heads_of_witness hv
      intro j
      have hhead := (MultiValid.spec hvw).1 j
      change (σ ⟨off j + (MultiValid.heads hvw j : ℕ), by
        have hj := hoff j; omega⟩ j).2 = some (MultiValid.state hvw) at hhead
      simpa [fullHeads] using hhead
    apply (MultiValid.spec hv).2 j i
    intro hhead
    have hfullj := congrArg (fun f => f j) hfull
    have hphysical : i = fullHeads j := hhead.trans hfullj.symm
    have hval := congrArg Fin.val hphysical
    dsimp [fullHeads] at hval
    rcases hi with hi | hi <;> omega
  have hsafeParent : MultiSafe σI := hsafe
  have hsafeFinal : MultiSafe σI := hsafeParent
  obtain ⟨hvI, _⟩ := hsafeParent
  have hnoI := outside_nohead σI hvI offI hoffI hsafeI
  have hitem2Off : ∀ (i : Fin (8 * (2 * ℓ))) (j : Fin k),
      ((i : ℕ) < offI j ∨ offI j + 8 * ℓ ≤ (i : ℕ)) → σM i j = σI i j := by
    intro i j hi
    apply hitem2 i j
    simpa [offI] using hi
  have hrun1' : MultiIsNthSuccessor M (ℓ + ℓ) σI' σF' :=
    (multiIsNthSuccessor_add M ℓ ℓ σI' σF').mpr ⟨σM', hg1.2.1, hg1.2.2⟩
  have hrun1 : MultiIsNthSuccessor M (2 * ℓ) σI' σF' := by
    simpa [two_mul] using hrun1'
  have hrestricted1 :
      MultiIsNthSuccessor M (2 * ℓ) (σI.restrict offI hoffI) (σM.restrict offI hoffI) := by
    rw [eI, eF]
    exact hrun1
  have hIM : MultiIsNthSuccessor M (2 * ℓ) σI σM :=
    multiIsNthSuccessor_unrestrict M offI hoffI (2 * ℓ) σI σM hnoI hitem2Off hrestricted1
  obtain ⟨hvM, _, _⟩ := multiIsNthSuccessor_locality M hIM hvI
  have hnoM := outside_nohead σM hvM offM hoffM hsafeM
  have hitem3Off : ∀ (i : Fin (8 * (2 * ℓ))) (j : Fin k),
      ((i : ℕ) < offM j ∨ offM j + 8 * ℓ ≤ (i : ℕ)) → σF i j = σM i j := by
    intro i j hi
    apply hitem3 i j
    simpa [offM] using hi
  have hrun2' : MultiIsNthSuccessor M (ℓ + ℓ) σI'' σF'' :=
    (multiIsNthSuccessor_add M ℓ ℓ σI'' σF'').mpr ⟨σM'', hg2.2.1, hg2.2.2⟩
  have hrun2 : MultiIsNthSuccessor M (2 * ℓ) σI'' σF'' := by
    simpa [two_mul] using hrun2'
  have hrestricted2 :
      MultiIsNthSuccessor M (2 * ℓ) (σM.restrict offM hoffM) (σF.restrict offM hoffM) := by
    rw [eI', eF']
    exact hrun2
  have hMF : MultiIsNthSuccessor M (2 * ℓ) σM σF :=
    multiIsNthSuccessor_unrestrict M offM hoffM (2 * ℓ) σM σF hnoM hitem3Off hrestricted2
  exact ⟨hsafeFinal, hIM, hMF⟩

/-- **Lemma 4.5, multi-tape version.**  If `σI` is safe, then `(σI, σM, σF)` is a good triple of
length `2 * ℓ` if and only if there are offsets `hd j, hd' j ∈ Fin 5` for every tape `j` and two
good triples `(σI', σM', σF')`, `(σI'', σM'', σF'')` of length `ℓ` such that, on every tape `j`,
`σI'`, `σF'` are the windows of `σI`, `σM` at offset `hd j * 2ℓ`, `σI''`, `σF''` are the windows
of `σM`, `σF` at offset `hd' j * 2ℓ`, and `σM` agrees with `σI` (resp. `σF` with `σM`) outside
the first (resp. second) window. -/
theorem multiLemma4_5 {Γ Q : Type*} {k : ℕ} [NeZero k]
    (M : MultiTuringMachine Γ Q k) (ℓ : ℕ)
    (σI σM σF : MultiTMConfig Γ Q k (8 * (2 * ℓ)))
    (hsafe : MultiSafe σI) :
    MultiGood M (2 * ℓ) σI σM σF ↔
      ∃ (hd hd' : Fin k → Fin 5)
        (σI' σM' σF' σI'' σM'' σF'' : MultiTMConfig Γ Q k (8 * ℓ)),
        MultiGood M ℓ σI' σM' σF' ∧ MultiGood M ℓ σI'' σM'' σF'' ∧
        (∀ i : Fin (8 * ℓ), ∀ j : Fin k,
          σI' i j = σI ⟨(hd j).val * (2 * ℓ) + i.val, by
            exact finFive_mul_two_add_lt (hd j) i.isLt⟩ j ∧
          σF' i j = σM ⟨(hd j).val * (2 * ℓ) + i.val, by
            exact finFive_mul_two_add_lt (hd j) i.isLt⟩ j ∧
          σI'' i j = σM ⟨(hd' j).val * (2 * ℓ) + i.val, by
            exact finFive_mul_two_add_lt (hd' j) i.isLt⟩ j ∧
          σF'' i j = σF ⟨(hd' j).val * (2 * ℓ) + i.val, by
            exact finFive_mul_two_add_lt (hd' j) i.isLt⟩ j) ∧
        (∀ i : Fin (8 * (2 * ℓ)), ∀ j : Fin k,
          ((i : ℕ) < (hd j).val * (2 * ℓ) ∨
            (hd j).val * (2 * ℓ) + 8 * ℓ ≤ (i : ℕ)) → σM i j = σI i j) ∧
        (∀ i : Fin (8 * (2 * ℓ)), ∀ j : Fin k,
          ((i : ℕ) < (hd' j).val * (2 * ℓ) ∨
            (hd' j).val * (2 * ℓ) + 8 * ℓ ≤ (i : ℕ)) → σF i j = σM i j) := by
  constructor
  · intro hgood
    exact multiLemma4_5_forward M ℓ σI σM σF hgood
  · intro hdec
    exact multiLemma4_5_reverse M ℓ σI σM σF hsafe hdec

end
end
end PCP.BGHSV05
