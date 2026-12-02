import PCP.BGHSV05.VerifierSpec

/-! Numerical bounds and the empty implicit input for the Theorem 2.6 family. -/

namespace PCP.BGHSV05

noncomputable section

/-- The `K = 0` entry of Theorem 2.6's family.

There is only one implicit word of length `0`, so the local decision predicate can test the source
language directly, at whatever proof length and query count the positive-`K` construction fixed.
The proximity parameter is a positive constant here (unlike Theorem 2.5's `1/polylog T`), which is
all the far-input case needs. -/
theorem theorem26_zero_entry_of_language
    (language : BinaryPairLanguageFamily) (δ s : ℝ) (hδ0 : 0 < δ) (hs0 : 0 < s)
    (n rexp proofLen queryCount : ℕ) (hproof : 0 < proofLen) :
    Nonempty (VerifierSpecification (Fin n → Bool) 0 proofLen 1 queryCount (Fin (2 ^ rexp))
      (fun x y => language 0 (List.ofFn x) y) δ s 1 1) := by
  let emptyWord : Fin 0 → Fin 2 := Fin.elim0
  let Vq : PCP.QueryPCPVerifier (Fin n → Bool) (0 + proofLen) 1 queryCount (Fin (2 ^ rexp)) :=
    { query := fun _ _ _ => ⟨0, by omega⟩
      acceptLocal := fun x' _ _ => language 0 (List.ofFn x') emptyWord
      validProof := fun _ _ => True }
  let V : PCP.BGHSV04.PCPPVerifier (Fin n → Bool) 0 proofLen 1 queryCount (Fin (2 ^ rexp))
      (fun x y => language 0 (List.ofFn x) y) δ s :=
    { toQueryVerifier := Vq
      completeness := by
        intro x' y hy
        refine ⟨fun _ => ⟨0, by norm_num⟩, ?_⟩
        intro R
        change language 0 (List.ofFn x') emptyWord
        have hyEq : y = emptyWord := Subsingleton.elim _ _
        simpa [hyEq] using hy
      soundness := by
        intro x' y hfar π
        by_cases hLang : language 0 (List.ofFn x') emptyWord
        · have hfarSelf := hfar emptyWord hLang
          have hyEq : y = emptyWord := Subsingleton.elim _ _
          have hdist : PCP.RobustLTC.relativeDistance y emptyWord = 0 := by
            rw [hyEq]
            simp [PCP.RobustLTC.relativeDistance]
          rw [hdist] at hfarSelf
          exact absurd hfarSelf (not_le_of_gt hδ0)
        · simp [Vq, PCP.QueryPCPVerifier.acceptanceProb,
            PCP.QueryPCPVerifier.accepts, hLang]
          exact le_of_lt hs0 }
  exact ⟨{ toPCPPVerifier := V }⟩

/-- Theorem 2.6's displayed numerical regime, at the parameters the construction produces.

Unlike `exists_theorem26_parameterBounds`, this lemma does *not* fix `q := fun _ => 1`: the query
count is a parameter, supplied by the composition chain, and only the paper's `O(1/ε)` bound on it
is used. The additive randomness overhead `A` is read off from `r` rather than chosen. -/
theorem theorem26_parameterBounds_of_construction (T : ℕ → ℕ) (ε : ℕ → ℝ)
    (r q proofLen : ℕ → ℕ) (cA cq : ℕ) (hcA : 0 < cA) (hcq : 0 < cq)
    (hTpos : ∀ m, 0 < T m) (hqpos : ∀ m, 0 < q m) (hℓpos : ∀ m, 0 < proofLen m)
    (hℓle : ∀ m, proofLen m ≤ 2 ^ r m * q m)
    (hrlog : ∀ m, Nat.log 2 (T m + 1) ≤ r m)
    (hA : ∀ᶠ m in Filter.atTop,
      ((r m - Nat.log 2 (T m + 1) : ℕ) : ℝ) ≤
        (cA : ℝ) *
          (Real.rpow (theorem25Log T m : ℝ) (2 * ε m) +
            ((1 : ℝ) / ε m + Real.rpow (theorem25Log T m : ℝ) (ε m)) *
              (theorem25LogLog T m : ℝ)))
    (hq : ∀ᶠ m in Filter.atTop, (q m : ℝ) ≤ (cq : ℝ) / ε m) :
    Theorem26ParameterBounds T ε r q proofLen (fun _ _ => 1) := by
  have hlogpos : ∀ m, 0 < Nat.log 2 (T m + 1) := by
    intro m
    have := hTpos m
    exact Nat.log_pos (by norm_num) (by omega)
  refine ⟨?_, ⟨fun m => r m - Nat.log 2 (T m + 1), cA, cq, hcA, hcq, ?_, ?_⟩, ?_⟩
  · intro m
    have h1 := hlogpos m
    have h2 := hrlog m
    exact ⟨by omega, hqpos m, hℓpos m, hℓle m⟩
  · intro m
    have := hrlog m
    show r m = Nat.log 2 (T m + 1) + (r m - Nat.log 2 (T m + 1))
    omega
  · exact hA.mono fun m h => ⟨h, hq⟩
  · refine ⟨1, 0, 0, 0, by norm_num, ?_⟩
    intro n K
    simp

end

end PCP.BGHSV05
