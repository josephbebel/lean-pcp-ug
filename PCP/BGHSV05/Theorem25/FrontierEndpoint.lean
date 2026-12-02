import PCP.BGHSV05.Theorem25.FrontierSourceCSP
import PCP.BGHSV05.Theorem25.FrontierQueryBounds
import PCP.BGHSV05.VerifierSpec

namespace PCP.BGHSV05

/-- A size-indexed family of verifiers extends to all implicit input lengths. -/
theorem FrontierBinaryPairLanguageInNTIME.theorem25_of_sizeIndexedVerifiers
    (L : FrontierBinaryPairLanguageInNTIME) (s : ℝ) (hs : 0 < s)
    (r q : ℕ → ℕ) (hr : ∀ m, 0 < r m) (hq : ∀ m, 0 < q m)
    (hqpoly : IsPolylogOf q L.time) (hrlog : IsLogPlusLogLogOf r L.time)
    (hV : ∀ (n K : ℕ), 0 < K → ∀ x : Fin n → Bool,
      Nonempty (PCP.BGHSV04.PCPPVerifier Unit K (2 ^ r (n + K) * q (n + K)) 1
        (q (n + K)) (Fin (2 ^ r (n + K))) (fun _ y => L.language K (List.ofFn x) y)
        (1 / (theorem25Log L.time (n + K) : ℝ)) s)) :
    ∃ (r q proofLen : ℕ → ℕ) (δ : ℕ → ℝ) (timeBound : ℕ → ℕ → ℕ),
      Theorem25ParameterBounds L.time r q proofLen δ timeBound ∧
        RestrictedPCPPFamily L.language r q proofLen δ s timeBound := by
  refine ⟨r, q, fun m => 2 ^ r m * q m, fun m => 1 / (theorem25Log L.time m : ℝ),
    fun _ _ => 1, theorem25_parameterBounds_of_polylog_queryBound L.time q r
      L.time_pos hq hr hqpoly hrlog, ?_⟩
  intro n K
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simpa using L.restrictedPCPP_zero_entry s hs n (r (n + 0))
      (2 ^ r (n + 0) * q (n + 0)) (q (n + 0)) (Nat.mul_pos (Nat.two_pow_pos _) (hq _))
  · exact ⟨⟨PCP.BGHSV04.PCPPVerifier.ofPointwise (fun x => (hV n K hK x).some)⟩⟩

/-- Theorem 2.5 for the Frontier nondeterministic time class. -/
theorem FrontierBinaryPairLanguageInNTIME.exists_theorem25
    (L : FrontierBinaryPairLanguageInNTIME) (s : ℝ) (hs : 0 < s) :
    ∃ (r q proofLen : ℕ → ℕ) (δ : ℕ → ℝ) (timeBound : ℕ → ℕ → ℕ),
      Theorem25ParameterBounds L.time r q proofLen δ timeBound ∧
        RestrictedPCPPFamily L.language r q proofLen δ s timeBound := by
  by_cases hs1 : 1 ≤ s
  · exact L.theorem25_of_one_le_soundness s hs1
  classical
  obtain ⟨c, window, cW, c₀, cf, b, _, hc₀, hsource⟩ :=
    L.exists_sizeIndexedSourcePCPP s hs (lt_of_not_ge hs1)
  obtain ⟨cq, dq, hcq, hquery⟩ := exists_frontierPaddedQueryBound L.time c₀ cf b hc₀ s hs
  obtain ⟨cr, hrandom⟩ := frontierNormalizeRandomness c cf
  have hsize (m : ℕ) :
      ∃ r q : ℕ, Nat.log 2 (L.time m + 1) + 1 ≤ r ∧ 0 < q ∧
        r ≤ Nat.log 2 (L.time m + 1) + cr * theorem25LogLog L.time m ∧
        q ≤ cq * theorem25Log L.time m ^ dq ∧
        ∀ (n K : ℕ), n + K = m → 0 < K → ∀ x : Fin n → Bool,
          Nonempty (PCP.BGHSV04.PCPPVerifier Unit K (2 ^ r * q) 1 q (Fin (2 ^ r))
            (fun _ y => L.language K (List.ofFn x) y) (frontierPrefixProximity L.time m) s) := by
    obtain ⟨hlog, hv⟩ := hsource m
    obtain ⟨h, f, q, proofLen, r₀, hhf, _, hr₀, hf, _, hq, hp, hV⟩ :=
      hv _ (frontierPrefixHatProximity_pos L.time m) (two_frontierPrefixHatProximity_lt L.time m)
    obtain ⟨r, hrlow, hrr, hproof, hrhigh⟩ := hrandom (L.time m) f proofLen r₀ hf hr₀ hp
    refine ⟨r, q + 1, hrlow, Nat.succ_pos _, hrhigh, hquery m h f _ q hhf hf hlog hq, ?_⟩
    intro n K hm hK x
    obtain ⟨V⟩ := hV (List.ofFn x) K (by simpa using hm) hK
    exact ⟨frontierPadSourceVerifier V hrr hproof (eight_frontierPrefixHatProximity_le L.time m) hK⟩
  choose r q hrlow hqpos hrhigh hqbound hV using hsize
  refine L.theorem25_of_sizeIndexedVerifiers s hs r q (fun m => by have := hrlow m; omega) hqpos
    ⟨cq, dq, hcq, Filter.Eventually.of_forall hqbound⟩ ?_ ?_
  · refine ⟨cr + 1, Nat.succ_pos _, Filter.Eventually.of_forall ?_⟩
    intro m
    have hlow : (Nat.log 2 (L.time m + 1) : ℝ) ≤ r m := by
      exact_mod_cast (Nat.le_succ _).trans (hrlow m)
    have hhigh : (r m : ℝ) ≤ Nat.log 2 (L.time m + 1) + (cr : ℝ) * theorem25LogLog L.time m := by
      exact_mod_cast hrhigh m
    rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) (theorem25LogLog L.time m)]
  · intro n K hK x
    exact hV (n + K) n K rfl hK x

end PCP.BGHSV05
