import Games.FeigeKilian.McKayWormald.Loops.Factorial

/-!
# McKay–Wormald: loop-tail probability

In the configuration model on `n` vertices of degree `d`, this file bounds the fraction of
pairings that lie in `mckayWormaldNoTripleCarrier` (at most one loop at each vertex, at most two
links between any two vertices) and have more than `L` loops: it is at most
`(d - 1)^(L + 1) / (L + 1)!`. Such a pairing contains an ordered family of `L + 1` loops in
distinct ports, and the probability of that event is bounded in
`Games.FeigeKilian.McKayWormald.Loops.Factorial`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- For `d`-regular configurations with `16 ≤ n * d` and `4 * r ≤ n * d`, the probability that a
uniform pairing contains `r` loops in distinct ports is at most `(d - 1)^r / r!`. -/
theorem loopFamilyPairingProbability_le_factorial_regular_scale
    {n d r : ℕ} (hparity : 2 ∣ n * d) (hn : 0 < n)
    (hlarge : 16 ≤ n * d) (hcount : 4 * r ≤ n * d) :
    loopFamilyPairingProbability n d r ≤
      ((d : ℝ) - 1) ^ r / (r.factorial : ℝ) := by
  have hpos : 0 < n * d / 2 - r := by
    omega
  have hbase := loopFamilyPairingProbability_le_factorial hparity hpos
  have hdenNat : n * d / 2 ≤ 2 * (n * d / 2 - r) := by
    omega
  have hdenReal :
      ((n * d / 2 : ℕ) : ℝ) ≤
        ((2 * (n * d / 2 - r) : ℕ) : ℝ) := by
    exact_mod_cast hdenNat
  have hpow :
      (1 / ((2 * (n * d / 2 - r) : ℕ) : ℝ)) ^ r ≤
        (1 / ((n * d / 2 : ℕ) : ℝ)) ^ r := by
    have hMnat : 0 < n * d / 2 := by
      have hnd : 0 < n * d := by omega
      have hndhalf : 0 < n * d / 2 := by omega
      exact hndhalf
    have hMreal : (0 : ℝ) < (n * d / 2 : ℕ) := by
      exact_mod_cast hMnat
    have hinv :
        1 / ((2 * (n * d / 2 - r) : ℕ) : ℝ) ≤
          1 / ((n * d / 2 : ℕ) : ℝ) := by
      exact one_div_le_one_div_of_le hMreal hdenReal
    exact pow_le_pow_left₀ (by positivity) hinv r
  have hcard :
      ((n * Nat.choose d 2 : ℕ) : ℝ) ^ r ≥ 0 := by
    positivity
  have hhalfNat : 2 * (n * d / 2) = n * d := by
    omega
  have hhalf :
      (2 : ℝ) * ((n * d / 2 : ℕ) : ℝ) =
        (n : ℝ) * (d : ℝ) := by
    exact_mod_cast hhalfNat
  have hM_eq :
      ((n * d / 2 : ℕ) : ℝ) =
        (n : ℝ) * (d : ℝ) / 2 := by
    linarith [hhalf]
  have hnreal : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hn)
  have hd : 0 < d := by
    have hnd : 0 < n * d := by omega
    exact Nat.pos_of_mul_pos_left hnd
  have hdreal : (d : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hd)
  have hscale :
      ((n * Nat.choose d 2 : ℕ) : ℝ) ^ r *
          (1 / ((2 * (n * d / 2 - r) : ℕ) : ℝ)) ^ r ≤
        ((d : ℝ) - 1) ^ r := by
    calc
      ((n * Nat.choose d 2 : ℕ) : ℝ) ^ r *
            (1 / ((2 * (n * d / 2 - r) : ℕ) : ℝ)) ^ r ≤
          ((n * Nat.choose d 2 : ℕ) : ℝ) ^ r *
            (1 / ((n * d / 2 : ℕ) : ℝ)) ^ r := by
        exact mul_le_mul_of_nonneg_left hpow hcard
      _ = ((d : ℝ) - 1) ^ r := by
        rw [← mul_pow]
        norm_num [Nat.cast_mul, Nat.cast_pow, Nat.cast_choose_two]
        rw [hM_eq]
        field_simp [hnreal, hdreal]
  have hfactorial : (0 : ℝ) < (r.factorial : ℝ) := by
    positivity
  calc
    loopFamilyPairingProbability n d r ≤
        (((n * Nat.choose d 2 : ℕ) : ℝ) ^ r *
            (1 / ((2 * (n * d / 2 - r) : ℕ) : ℝ)) ^ r) /
          (r.factorial : ℝ) := hbase
    _ ≤ ((d : ℝ) - 1) ^ r / (r.factorial : ℝ) :=
      div_le_div_of_nonneg_right hscale (le_of_lt hfactorial)

/-- The sharper form of `loopFamilyPairingProbability_le_factorial_regular_scale`: the loop-family
probability is at most `(((d - 1) / 2) / (1 - r / M))^r / r!`, where `M = n * d / 2` is the number
of pairs in a configuration. -/
theorem loopFamilyPairingProbability_le_factorial_regular_residual_scale
    {n d r : ℕ} (hparity : 2 ∣ n * d) (hn : 0 < n)
    (hlarge : 16 ≤ n * d) (hcount : 4 * r ≤ n * d) :
    loopFamilyPairingProbability n d r ≤
      ((((d : ℝ) - 1) / 2) /
        (1 - (r : ℝ) / ((n * d / 2 : ℕ) : ℝ))) ^ r /
        (r.factorial : ℝ) := by
  have hpos : 0 < n * d / 2 - r := by
    omega
  have hbase := loopFamilyPairingProbability_le_factorial hparity hpos
  have hMnat : 0 < n * d / 2 := by
    have hnd : 0 < n * d := by omega
    have hndhalf : 0 < n * d / 2 := by omega
    exact hndhalf
  have hMreal : (0 : ℝ) < (n * d / 2 : ℕ) := by
    exact_mod_cast hMnat
  have hMne : ((n * d / 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt hMreal
  have hhalfNat : 2 * (n * d / 2) = n * d := by
    omega
  have hhalf :
      (2 : ℝ) * ((n * d / 2 : ℕ) : ℝ) =
        (n : ℝ) * (d : ℝ) := by
    exact_mod_cast hhalfNat
  have hM_eq :
      ((n * d / 2 : ℕ) : ℝ) =
        (n : ℝ) * (d : ℝ) / 2 := by
    linarith [hhalf]
  have hnreal : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hn)
  have hd : 0 < d := by
    have hnd : 0 < n * d := by omega
    exact Nat.pos_of_mul_pos_left hnd
  have hdreal : (d : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hd)
  have hrle : r ≤ n * d / 2 := by
    omega
  have hrespos :
      0 < (1 : ℝ) - (r : ℝ) / ((n * d / 2 : ℕ) : ℝ) := by
    apply sub_pos.mpr
    rw [div_lt_one hMreal]
    exact_mod_cast (show r < n * d / 2 by omega)
  have hratio :
      ((n * Nat.choose d 2 : ℕ) : ℝ) *
          (1 / ((2 * (n * d / 2 - r) : ℕ) : ℝ)) =
        ((d : ℝ) - 1) / 2 /
          (1 - (r : ℝ) / ((n * d / 2 : ℕ) : ℝ)) := by
    norm_num [Nat.cast_mul, Nat.cast_sub hrle, Nat.cast_choose_two]
    rw [hM_eq]
    field_simp [hnreal, hdreal, hMne, ne_of_gt hrespos]
  calc
    loopFamilyPairingProbability n d r ≤
        (((n * Nat.choose d 2 : ℕ) : ℝ) ^ r *
            (1 / ((2 * (n * d / 2 - r) : ℕ) : ℝ)) ^ r) /
          (r.factorial : ℝ) := hbase
    _ = ((((d : ℝ) - 1) / 2) /
          (1 - (r : ℝ) / ((n * d / 2 : ℕ) : ℝ))) ^ r /
          (r.factorial : ℝ) := by
      rw [← mul_pow, hratio]

/-- A pairing in `mckayWormaldNoTripleCarrier` with more than `L` loops contains `L + 1` loops in
distinct ports. -/
theorem mckayWormaldNoTripleLoopTail_implies_rLoopPairsInDistinctPorts
    {n d L : ℕ}
    {p : mckayWormaldNoTripleCarrier n d}
    (hL : mckayWormaldLoopPairCount p.1.1 > L) :
    rLoopPairsInDistinctPorts (r := L + 1) p.1.1 := by
  obtain ⟨P, hP⟩ :=
    mckayWormaldNoTripleLoopTail_implies_loopFamilyExtension hL
  exact ⟨P, (loopFamilySemanticExtension_iff_pairingExtends).mpr hP⟩

/-- Among all pairings, the fraction that lie in `mckayWormaldNoTripleCarrier` and have more than
`L` loops is at most the probability of `L + 1` loops in distinct ports. -/
theorem mckayWormaldNoTripleLoopTailProbability_le_loopFamilyPairingProbability
    {n d L : ℕ} :
    (Fintype.card
        {p : mckayWormaldNoTripleCarrier n d //
          mckayWormaldNoTripleLoopTailEvent (L := L) p} : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)
      ≤ loopFamilyPairingProbability n d (L + 1) := by
  let f :
      {p : mckayWormaldNoTripleCarrier n d //
        mckayWormaldNoTripleLoopTailEvent (L := L) p} →
      {p : FinitePairingOn (Fin n × Fin d) //
        rLoopPairsInDistinctPorts (r := L + 1) p} :=
    fun p =>
      ⟨p.1.1.1, by
        apply mckayWormaldNoTripleLoopTail_implies_rLoopPairsInDistinctPorts
        simpa [mckayWormaldNoTripleLoopTailEvent] using p.2⟩
  have hf : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    simpa [f] using congrArg Subtype.val hpq
  have hcard := Fintype.card_le_of_injective f hf
  have hcardR :
      (Fintype.card
          {p : mckayWormaldNoTripleCarrier n d //
            mckayWormaldNoTripleLoopTailEvent (L := L) p} : ℝ) ≤
        (Fintype.card
          {p : FinitePairingOn (Fin n × Fin d) //
            rLoopPairsInDistinctPorts (r := L + 1) p} : ℝ) := by
    exact_mod_cast hcard
  exact div_le_div_of_nonneg_right hcardR (Nat.cast_nonneg _)

/-- Loop tail bound: the fraction of pairings that lie in `mckayWormaldNoTripleCarrier` and have
more than `L` loops is at most `(d - 1)^(L + 1) / (L + 1)!`. -/
theorem mckayWormaldNoTripleLoopTailProbability_le_regular_scale
    {n d L : ℕ} (hparity : 2 ∣ n * d) (hn : 0 < n)
    (hlarge : 16 ≤ n * d) (hcount : 4 * (L + 1) ≤ n * d) :
      (Fintype.card
          {p : mckayWormaldNoTripleCarrier n d //
            mckayWormaldNoTripleLoopTailEvent (L := L) p} : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)
      ≤ ((d : ℝ) - 1) ^ (L + 1) / ((L + 1).factorial : ℝ) := by
  exact (mckayWormaldNoTripleLoopTailProbability_le_loopFamilyPairingProbability
    (n := n) (d := d) (L := L)).trans
    (loopFamilyPairingProbability_le_factorial_regular_scale
      hparity hn hlarge hcount)

end
end
end Games.FeigeKilian
