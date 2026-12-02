import PCP.BGHSV04.Basic

/-!
# Equal-multiplicity reindexing of local query words

The proximity test of the verifier reads a line-dependent number `N` of input coordinates. To fit
it into a fixed query count `Q`, every local coordinate is repeated equally often (`t` times, with
`N * t = Q`); this preserves relative Hamming distances. This file proves the Hamming and
relative-distance identities for that reindexing (`repeatedQueryCode_distanceToCode`) and the
common multiple `M!` used as `Q`. It does not define an accepting set or a verifier.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- The word of length `N * t` that repeats each letter of `w : Fin N → Alphabet` `t` times
(query `q` reads letter `(finProdFinEquiv.symm q).1`). -/
def repeatQueryWord {N t : ℕ} {Alphabet : Type*}
    (w : Fin N → Alphabet) : Fin (N * t) → Alphabet :=
  fun q => w (finProdFinEquiv.symm q).1

theorem card_filter_cast_repeated
    {N t Q : ℕ} (hRepeat : N * t = Q)
    (P : Fin N → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun q : Fin Q =>
      P ((finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1))).card =
      t * (Finset.univ.filter P).card := by
  let U : Finset (Fin Q) :=
    Finset.univ.filter (fun q =>
      P ((finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1))
  let T : Finset (Fin N × Fin t) :=
    Finset.univ.filter (fun p => P p.1)
  have hU : U.card = T.card := by
    apply Finset.card_bijective
      (fun q : Fin Q => finProdFinEquiv.symm (Fin.cast hRepeat.symm q))
      (by
        simpa [Equiv.trans_apply] using
          ((finCongr hRepeat.symm).trans finProdFinEquiv.symm).bijective)
    intro q
    simp [U, T]
  have hT : T = (Finset.univ.filter P) ×ˢ (Finset.univ : Finset (Fin t)) := by
    ext p
    simp [T]
  rw [hU, hT, Finset.card_product]
  simp [Nat.mul_comm]

/-- Repetition multiplies Hamming distance by `t`. -/
theorem hammingDistance_repeatQueryWord
    {N t : ℕ} {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet]
    (w₁ w₂ : Fin N → Alphabet) :
    PCP.RobustLTC.hammingDistance (repeatQueryWord (t := t) w₁)
        (repeatQueryWord (t := t) w₂) =
      t * PCP.RobustLTC.hammingDistance w₁ w₂ := by
  classical
  let U : Finset (Fin (N * t)) :=
    Finset.univ.filter
      (fun q => repeatQueryWord (t := t) w₁ q ≠ repeatQueryWord (t := t) w₂ q)
  let S : Finset (Fin N) :=
    Finset.univ.filter (fun i => w₁ i ≠ w₂ i)
  let T : Finset (Fin N × Fin t) :=
    Finset.univ.filter (fun p => w₁ p.1 ≠ w₂ p.1)
  have hU : PCP.RobustLTC.hammingDistance (repeatQueryWord (t := t) w₁)
        (repeatQueryWord (t := t) w₂) = U.card := by
    rfl
  have hST : U.card = T.card := by
    apply Finset.card_bijective (fun q : Fin (N * t) => finProdFinEquiv.symm q)
      (finProdFinEquiv.symm).bijective
    intro q
    simp [U, T, repeatQueryWord]
  have hT : T = S ×ˢ (Finset.univ : Finset (Fin t)) := by
    ext p
    simp [S, T]
  rw [hU, hST, hT, Finset.card_product]
  simp [PCP.RobustLTC.hammingDistance, S, Nat.mul_comm]

/-- Repetition preserves relative Hamming distance. -/
theorem relativeDistance_repeatQueryWord
    {N t : ℕ} {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet]
    (hN : 0 < N) (ht : 0 < t) (w₁ w₂ : Fin N → Alphabet) :
    PCP.RobustLTC.relativeDistance (repeatQueryWord (t := t) w₁)
        (repeatQueryWord (t := t) w₂) =
      PCP.RobustLTC.relativeDistance w₁ w₂ := by
  rw [PCP.RobustLTC.relativeDistance, PCP.RobustLTC.relativeDistance,
    hammingDistance_repeatQueryWord]
  simp only [Fintype.card_fin, Nat.cast_mul]
  field_simp

/-- The code of `t`-fold repetitions of the words of `C`. -/
def repeatedQueryCode {N t : ℕ} {Alphabet : Type*}
    (C : Set (Fin N → Alphabet)) :
    Set (Fin (N * t) → Alphabet) :=
  {w | ∃ c ∈ C, w = repeatQueryWord (t := t) c}

theorem repeatedQueryCode_mem
    {N t : ℕ} {Alphabet : Type*}
    {C : Set (Fin N → Alphabet)} {c : Fin N → Alphabet}
    (hc : c ∈ C) :
    repeatQueryWord (t := t) c ∈ repeatedQueryCode (t := t) C :=
  ⟨c, hc, rfl⟩

/-- The distance of a repeated word to the repeated code equals the distance of the original word
to `C`. -/
theorem repeatedQueryCode_distanceToCode
    {N t : ℕ} {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet]
    (hN : 0 < N) (ht : 0 < t)
    (C : Set (Fin N → Alphabet)) (w : Fin N → Alphabet) :
    PCP.RobustLTC.distanceToCode
        (repeatedQueryCode (t := t) C) (repeatQueryWord (t := t) w) =
      PCP.RobustLTC.distanceToCode C w := by
  classical
  by_cases hC : C.Nonempty
  · let S : Finset (Fin N → Alphabet) :=
      Finset.univ.filter (fun c => c ∈ C)
    let T : Finset (Fin (N * t) → Alphabet) :=
      Finset.univ.filter
        (fun c => c ∈ repeatedQueryCode (t := t) C)
    have hS : S.Nonempty := by
      obtain ⟨c, hc⟩ := hC
      exact ⟨c, by simp [S, hc]⟩
    have hT : T.Nonempty := by
      obtain ⟨c, hc⟩ := hC
      exact ⟨repeatQueryWord (t := t) c, by
        simp [T, repeatedQueryCode_mem hc]⟩
    have hmin : ∃ c ∈ C,
        PCP.RobustLTC.distanceToCode C w =
          PCP.RobustLTC.relativeDistance w c := by
      unfold PCP.RobustLTC.distanceToCode
      dsimp
      rw [dite_eq_left hS]
      obtain ⟨c, hcS, hmin⟩ :=
        Finset.exists_mem_eq_inf' hS
          (fun c : Fin N → Alphabet => PCP.RobustLTC.relativeDistance w c)
      exact ⟨c, (Finset.mem_filter.mp hcS).2, hmin⟩
    obtain ⟨c₀, hc₀, hmin₀⟩ := hmin
    apply le_antisymm
    · calc
        PCP.RobustLTC.distanceToCode
              (repeatedQueryCode (t := t) C) (repeatQueryWord (t := t) w) ≤
            PCP.RobustLTC.relativeDistance
              (repeatQueryWord (t := t) w) (repeatQueryWord (t := t) c₀) :=
          PCP.RobustLTC.distanceToCode_le (repeatedQueryCode_mem hc₀)
        _ = PCP.RobustLTC.relativeDistance w c₀ :=
          relativeDistance_repeatQueryWord hN ht w c₀
        _ = PCP.RobustLTC.distanceToCode C w := hmin₀.symm
    · unfold PCP.RobustLTC.distanceToCode
      dsimp
      rw [dite_eq_left hS, dite_eq_left hT]
      apply Finset.le_inf' hT
      intro c hc
      have hcCode : c ∈ repeatedQueryCode (t := t) C :=
        (Finset.mem_filter.mp hc).2
      change ∃ c' ∈ C, c = repeatQueryWord (t := t) c' at hcCode
      obtain ⟨c', hc', rfl⟩ := hcCode
      have hle := PCP.RobustLTC.distanceToCode_le (C := C) (r := w) hc'
      have hle' :
          S.inf' hS (fun c => PCP.RobustLTC.relativeDistance w c) ≤
            PCP.RobustLTC.relativeDistance w c' := by
        simpa [PCP.RobustLTC.distanceToCode, S, hS] using hle
      rw [relativeDistance_repeatQueryWord hN ht]
      exact hle'
  · let S : Finset (Fin N → Alphabet) :=
      Finset.univ.filter (fun c => c ∈ C)
    let T : Finset (Fin (N * t) → Alphabet) :=
      Finset.univ.filter
        (fun c => c ∈ repeatedQueryCode (t := t) C)
    have hS : ¬ S.Nonempty := by
      intro h
      apply hC
      obtain ⟨c, hc⟩ := h
      exact ⟨c, (Finset.mem_filter.mp hc).2⟩
    have hT : ¬ T.Nonempty := by
      intro h
      apply hC
      obtain ⟨c, hc⟩ := h
      have hcCode : c ∈ repeatedQueryCode (t := t) C :=
        (Finset.mem_filter.mp hc).2
      change ∃ c' ∈ C, c = repeatQueryWord (t := t) c' at hcCode
      obtain ⟨c', hc', _⟩ := hcCode
      exact ⟨c', hc'⟩
    unfold PCP.RobustLTC.distanceToCode
    dsimp
    rw [dite_eq_right hS, dite_eq_right hT]

/-- `repeatedQueryCode_distanceToCode` transported along `N * t = Q` to words indexed by
`Fin Q`. -/
theorem repeatedQueryCode_cast_distanceToCode
    {N t Q : ℕ} {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet]
    (hN : 0 < N) (ht : 0 < t) (hRepeat : N * t = Q)
    (C : Set (Fin N → Alphabet)) (w : Fin N → Alphabet) :
    PCP.RobustLTC.distanceToCode
        {v : Fin Q → Alphabet | ∃ c ∈ C, v =
          fun q => repeatQueryWord (t := t) c (Fin.cast hRepeat.symm q)}
        (fun q => repeatQueryWord (t := t) w (Fin.cast hRepeat.symm q)) =
      PCP.RobustLTC.distanceToCode C w := by
  subst Q
  simpa [repeatedQueryCode] using
    (repeatedQueryCode_distanceToCode hN ht C w)

/-- The fixed query count `M!`, divisible by every local arity `N ≤ M`. -/
def factorialQueryCount (M : ℕ) : ℕ := M.factorial

/-- The repetition factor `M! / N` that brings arity `N` up to `factorialQueryCount M`. -/
def factorialQueryRepeat (M N : ℕ) : ℕ :=
  factorialQueryCount M / N

theorem factorialQueryRepeat_spec
    {M N : ℕ} (hN : 0 < N) (hNM : N ≤ M) :
    N * factorialQueryRepeat M N = factorialQueryCount M := by
  have hdvd : N ∣ factorialQueryCount M := Nat.dvd_factorial hN hNM
  simpa [factorialQueryRepeat, factorialQueryCount, Nat.mul_comm] using
    (Nat.div_mul_cancel hdvd)

end

end
end PCP.BGHSV04
