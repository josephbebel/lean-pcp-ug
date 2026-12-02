import UniqueGames.KhotODonnell.Reduction.Decoding

/-!
# Soundness of the reduction

If the Max-Cut instance has a cut noticeably better than `1/2`, the outer unique game has a
noticeably good labelling.  The chain is:

1. **Markov.**  The gain is an average over left vertices of cloud gains, each at most `ε`
   (`koGain_le_eps`).  So if the average is at least `2β`, at least a `β/ε` fraction of vertices are
   *good*, i.e. have cloud gain at least `β`.
2. **The Long Code test applies.**  Taking `β` above the soundness bound of the cube Long Code
   test (`exists_koGain_le_of_fhat_small`), a good cloud cannot have all its level-1 coefficients
   small, so it has an influential coordinate.
3. **Decoding.**  That coordinate propagates to a `θ/2` fraction of the neighbours' bounded
   candidate lists (`neighbour_fraction_ge`, `koLabelList_card_le`), and
   `UniqueGames.exists_longCodeOuterLabeling_of_good_lists` rounds the lists into a labelling.

The constants are named rather than inlined so that the statement of the main theorem stays
readable; `koSoundnessConst` is the universal constant produced by `exists_koGain_le_of_fhat_small`.

Step 2 rests on the Rademacher lower-tail estimate `Probability.exists_rademacher_lower_tail`.
-/

namespace UniqueGames.KhotODonnell

open Boolean.Cube

noncomputable section

/-! ## Naming the constants -/

/-- The universal constant `C` of the cube soundness theorem `exists_koGain_le_of_fhat_small`: for
`0 < ε ≤ 1/100`, a `[-1,1]`-valued function whose level-1 coefficients are all at most
`4 / log(1/ε)` has gain at most `C ε / log(1/ε)`. -/
def koSoundnessConst : ℝ := exists_koGain_le_of_fhat_small.choose

lemma koSoundnessConst_pos : 0 < koSoundnessConst :=
  exists_koGain_le_of_fhat_small.choose_spec.1

/-- `exists_koGain_le_of_fhat_small` with the constant fixed to `koSoundnessConst`. -/
theorem koGain_le_of_fhat_small {n : ℕ} {eps : ℝ} (heps : 0 < eps) (heps' : eps ≤ 1 / 100)
    {f : Ω (Fin n) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (hsmall : ∀ i, |fhat f ({i} : Finset (Fin n))| ≤ 4 / Real.log (1 / eps)) :
    koGain eps f ≤ koSoundnessConst * eps / Real.log (1 / eps) :=
  exists_koGain_le_of_fhat_small.choose_spec.2 n eps heps heps' f hf hsmall

/-- The influence threshold: a coordinate is influential for the cloud if its level-1 coefficient
exceeds this. -/
def koInflThreshold (eps : ℝ) : ℝ := 4 / Real.log (1 / eps)

/-- A left vertex is *good* if its cloud gain reaches this, strictly above the soundness bound. -/
def koGoodThreshold (eps : ℝ) : ℝ := 2 * koSoundnessConst * eps / Real.log (1 / eps)

/-- The bound on the size of each decoding list, from Parseval. -/
def koListBound (eps : ℝ) : ℕ := ⌈1 / (koInflThreshold eps / 2) ^ 2⌉₊

/-- The outer value the soundness argument guarantees: the measure `koGoodThreshold ε / ε` of good
vertices, times the propagation fraction `koInflThreshold ε / 2`, divided by the list size
`koListBound ε`. -/
def koGamma (eps : ℝ) : ℝ :=
  koGoodThreshold eps / eps * (koInflThreshold eps / 2) / koListBound eps

variable {R D : ℕ} (G : LongCodeOuter R D) [Nonempty G.U] [NeZero D]

/-! ## Step 1: Markov -/

variable [DecidableEq G.V]

omit [DecidableEq G.V] in
/-- **Markov.**  If the average cloud gain is at least `2β`, at least a `β/ε` fraction of left
vertices have cloud gain at least `β`.  The bound uses only that each cloud gain is at most `ε`
(`koGain_le_eps`), which is the completeness bound applied to an arbitrary cut. -/
theorem markov_good_measure {eps β : ℝ} (heps : 0 < eps) (heps3 : eps < 1 / 3) (hβ0 : 0 ≤ β)
    (s : KOVertex G → Bool)
    (hgain : 2 * β ≤ Probability.avg (fun u : G.U => koGain eps (koCloud G s u))) :
    β ≤ eps * Probability.avg (fun u : G.U =>
      if β ≤ koGain eps (koCloud G s u) then (1 : ℝ) else 0) := by
  classical
  have hpt : ∀ u : G.U, koGain eps (koCloud G s u)
      ≤ β + (eps - β) * (if β ≤ koGain eps (koCloud G s u) then (1 : ℝ) else 0) := by
    intro u
    split_ifs with hu
    · have h := koGain_le_eps (le_of_lt heps) heps3 (koCloud_abs_le G s u)
      linarith
    · have h := not_le.mp hu
      linarith
  have havg := Probability.avg_le_avg hpt
  have hsplit : Probability.avg (fun u : G.U => β
        + (eps - β) * (if β ≤ koGain eps (koCloud G s u) then (1 : ℝ) else 0))
      = β + (eps - β) * Probability.avg (fun u : G.U =>
          if β ≤ koGain eps (koCloud G s u) then (1 : ℝ) else 0) := by
    rw [Probability.avg_add, Probability.avg_const, Probability.avg_mul_left]
  have hp0 : 0 ≤ Probability.avg (fun u : G.U =>
      if β ≤ koGain eps (koCloud G s u) then (1 : ℝ) else 0) := by
    refine Probability.avg_nonneg fun u => ?_
    split_ifs <;> norm_num
  rw [hsplit] at havg
  nlinarith [havg, hgain, hp0, hβ0]

/-! ## Step 2: a good cloud has an influential coordinate -/

omit [Nonempty G.U] [DecidableEq G.V] in
/-- **The contrapositive of `koGain_le_of_fhat_small`.**  A cloud whose gain reaches
`koGoodThreshold` has a level-1 coefficient of absolute value at least `koInflThreshold`. -/
theorem exists_influential_of_good {eps : ℝ} (heps : 0 < eps) (heps' : eps ≤ 1 / 100)
    (s : KOVertex G → Bool) (u : G.U)
    (hu : koGoodThreshold eps ≤ koGain eps (koCloud G s u)) :
    ∃ i : Fin R, koInflThreshold eps ≤ |fhat (koCloud G s u) ({i} : Finset (Fin R))| := by
  by_contra hcon
  have hsmall : ∀ i, |fhat (koCloud G s u) ({i} : Finset (Fin R))| ≤ 4 / Real.log (1 / eps) := by
    intro i
    by_contra hi
    exact hcon ⟨i, le_of_lt (not_le.mp hi)⟩
  have hle := koGain_le_of_fhat_small heps heps' (koCloud_abs_le G s u) hsmall
  have hL0 : 0 < Real.log (1 / eps) := Real.log_pos ((one_lt_div heps).mpr (by linarith))
  have hCpos := koSoundnessConst_pos
  have hstrict : koSoundnessConst * eps / Real.log (1 / eps) < koGoodThreshold eps := by
    unfold koGoodThreshold
    rw [div_lt_div_iff_of_pos_right hL0]
    nlinarith
  linarith

/-! ## Step 3: rounding the lists -/

omit [DecidableEq G.V] in
/-- **Soundness of the reduction.**  If the average cloud gain is at least `2·koGoodThreshold ε`,
the outer unique game has a labelling of value at least `koGamma ε`. -/
theorem exists_outerLabeling_of_avgGain_gt [NeZero R] {eps : ℝ}
    (heps : 0 < eps) (heps' : eps ≤ 1 / 100) (s : KOVertex G → Bool)
    (hgain : 2 * koGoodThreshold eps
      ≤ Probability.avg (fun u : G.U => koGain eps (koCloud G s u))) :
    ∃ labU : G.U → Fin R, ∃ labV : G.V → Fin R,
      koGamma eps ≤ longCodeOuterValue G labU labV := by
  classical
  have hL0 : 0 < Real.log (1 / eps) := Real.log_pos ((one_lt_div heps).mpr (by linarith))
  have hCpos := koSoundnessConst_pos
  have hθ : 0 < koInflThreshold eps := by
    unfold koInflThreshold; positivity
  have hβ0 : 0 ≤ koGoodThreshold eps := by
    unfold koGoodThreshold; positivity
  set good : G.U → Prop := fun u => koGoodThreshold eps ≤ koGain eps (koCloud G s u) with hgood
  -- the witness label at each good vertex
  have hex : ∀ u, good u → ∃ i : Fin R,
      koInflThreshold eps ≤ |fhat (koCloud G s u) ({i} : Finset (Fin R))| :=
    fun u hu => exists_influential_of_good G heps heps' s u hu
  let ℓ : ∀ u, good u → Fin R := fun u hu => (hex u hu).choose
  have hℓ : ∀ (u : G.U) (hu : good u),
      koInflThreshold eps ≤ |fhat (koCloud G s u) ({ℓ u hu} : Finset (Fin R))| :=
    fun u hu => (hex u hu).choose_spec
  -- the candidate lists
  let Lst : G.V → Finset (Fin R) := fun v => koLabelList (koInflThreshold eps / 2)
    (cutFun G s v)
  have hMpos : 0 < koListBound eps := by
    unfold koListBound
    refine Nat.ceil_pos.mpr ?_
    positivity
  have hLcard : ∀ v, (Lst v).card ≤ koListBound eps := fun v =>
    koLabelList_card_le (by positivity) (fun z => cutFun_abs_le G s v z)
  -- the propagation hypothesis
  have hc : ∀ u, ∀ hu : good u, koInflThreshold eps / 2
      ≤ Probability.avg (fun k : Fin D =>
          if G.edgePerm u k (ℓ u hu) ∈ Lst (G.edgeVertex u k) then (1 : ℝ) else 0) :=
    fun u hu => neighbour_fraction_ge G s u (ℓ u hu) (le_of_lt hθ) (hℓ u hu)
  obtain ⟨labU, labV, hround⟩ :=
    exists_longCodeOuterLabeling_of_good_lists (M := koListBound eps) G good ℓ Lst
      (koInflThreshold eps / 2) hMpos hLcard hc
  refine ⟨labU, labV, le_trans ?_ hround⟩
  -- the measure of good vertices is at least `β/ε`
  have hmark := markov_good_measure G heps (by linarith) hβ0 s hgain
  have hdiv : koGoodThreshold eps / eps
      ≤ Probability.avg (fun u : G.U => if good u then (1 : ℝ) else 0) := by
    rw [div_le_iff₀ heps]
    linarith [hmark]
  unfold koGamma
  gcongr

end

end UniqueGames.KhotODonnell
