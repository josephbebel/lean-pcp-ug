import UniqueGames.KhotODonnell.Analytic.CubeSoundness
import UniqueGames.KhotODonnell.Reduction.Completeness
import UniqueGames.LongCode.Labeling

/-!
# Decoding: from an influential cloud coordinate to an outer labelling

The soundness half of the reduction needs to turn analytic information — "the cloud at `u` has a
large level-1 Fourier coefficient" — into combinatorial information about the outer unique game.
This file supplies the two standard steps.

* **Parseval bounds the candidate list.**  At most `1/θ²` coordinates can have `|f̂(i)| ≥ θ`, so
  the decoding lists have bounded size.
* **A large cloud coefficient forces many good neighbours.**  Since `ĝ_u(i)` is the *average* over
  `u`'s edges of `f̂_{v_k}(π_k i)`, and each term is at most `1` in absolute value, an average of
  size `θ` forces at least a `θ/2` fraction of the edges to contribute at least `θ/2`
  individually — i.e. to have `π_k i` on their endpoint's list.

Together these give the hypotheses of `UniqueGames.exists_longCodeOuterLabeling_of_good_lists`,
which turns short lists hit by many edges into an outer labelling of large value.
-/

namespace UniqueGames.KhotODonnell

open Boolean.Cube

noncomputable section

variable {R D : ℕ}

/-! ## Swapping the cube average with the edge average -/

lemma cubeAvg_ustAvg_comm {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (F : α → Ω ι → ℝ) :
    Boolean.Cube.avg (fun x => Probability.avg (fun k : α => F k x)) = Probability.avg (fun k : α => Boolean.Cube.avg (F k)) := by
  show (1 / (Fintype.card (Ω ι) : ℝ)) * ∑ x : Ω ι, ((∑ k : α, F k x) / (Fintype.card α : ℝ))
      = (∑ k : α, (1 / (Fintype.card (Ω ι) : ℝ)) * ∑ x : Ω ι, F k x) / (Fintype.card α : ℝ)
  rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_comm]
  ring

variable (G : LongCodeOuter R D) [Nonempty G.U] [NeZero D]

omit [Nonempty G.U] [NeZero D] in
/-- **The cloud's level-1 coefficients are edge-averages of the endpoints'.**  This is where the
edge permutations enter, via `fhat_koPullback_singleton`. -/
theorem fhat_koCloud_singleton (s : KOVertex G → Bool) (u : G.U) (i : Fin R) :
    fhat (koCloud G s u) ({i} : Finset (Fin R))
      = Probability.avg (fun k : Fin D =>
          fhat (cutFun G s (G.edgeVertex u k)) ({G.edgePerm u k i} : Finset (Fin R))) := by
  have hstep : fhat (koCloud G s u) ({i} : Finset (Fin R))
      = Boolean.Cube.avg (fun x => Probability.avg (fun k : Fin D =>
          koPullback (G.edgePerm u k) (cutFun G s (G.edgeVertex u k)) x
            * χ ({i} : Finset (Fin R)) x)) := by
    show Boolean.Cube.avg (fun x => koCloud G s u x * χ ({i} : Finset (Fin R)) x) = _
    refine congrArg Boolean.Cube.avg (funext fun x => ?_)
    show Probability.avg (fun k : Fin D =>
        koPullback (G.edgePerm u k) (cutFun G s (G.edgeVertex u k)) x)
          * χ ({i} : Finset (Fin R)) x = _
    rw [mul_comm, ← Probability.avg_mul_left]
    exact congrArg Probability.avg (funext fun k => by ring)
  rw [hstep, cubeAvg_ustAvg_comm]
  refine congrArg Probability.avg (funext fun k => ?_)
  show fhat (koPullback (G.edgePerm u k) (cutFun G s (G.edgeVertex u k)))
      ({i} : Finset (Fin R)) = _
  rw [fhat_koPullback_singleton]

/-! ## The candidate list -/

/-- The coordinates of `f` whose level-1 Fourier coefficient is at least `θ` in absolute value. -/
def koLabelList (θ : ℝ) (f : Ω (Fin R) → ℝ) : Finset (Fin R) :=
  Finset.univ.filter (fun i => θ ≤ |fhat f ({i} : Finset (Fin R))|)

lemma mem_koLabelList {θ : ℝ} {f : Ω (Fin R) → ℝ} {i : Fin R} :
    i ∈ koLabelList θ f ↔ θ ≤ |fhat f ({i} : Finset (Fin R))| := by
  simp [koLabelList]

/-- A level-1 Fourier coefficient of a `[-1,1]`-valued function is at most `1`. -/
lemma abs_fhat_singleton_le_one {f : Ω (Fin R) → ℝ} (hf : ∀ x, |f x| ≤ 1) (i : Fin R) :
    |fhat f ({i} : Finset (Fin R))| ≤ 1 := by
  have hlv : lvl1 f ≤ 1 := lvl1_le_one hf
  have hmem : fhat f ({i} : Finset (Fin R)) ^ 2 ≤ lvl1 f :=
    Finset.single_le_sum (f := fun j : Fin R => fhat f ({j} : Finset (Fin R)) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [abs_nonneg (fhat f ({i} : Finset (Fin R))), sq_abs (fhat f ({i} : Finset (Fin R)))]

/-- **Parseval bounds the list.**  At most `1/θ²` coordinates can be `θ`-influential. -/
theorem koLabelList_card_mul_le {θ : ℝ} (hθ : 0 ≤ θ) {f : Ω (Fin R) → ℝ}
    (hf : ∀ x, |f x| ≤ 1) : ((koLabelList θ f).card : ℝ) * θ ^ 2 ≤ 1 := by
  classical
  have hsub : koLabelList θ f ⊆ (Finset.univ : Finset (Fin R)) := Finset.filter_subset _ _
  have h1 : ∑ _i ∈ koLabelList θ f, θ ^ 2
      ≤ ∑ i ∈ koLabelList θ f, fhat f ({i} : Finset (Fin R)) ^ 2 := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hge : θ ≤ |fhat f ({i} : Finset (Fin R))| := mem_koLabelList.mp hi
    nlinarith [abs_nonneg (fhat f ({i} : Finset (Fin R))),
      sq_abs (fhat f ({i} : Finset (Fin R))), hθ]
  have h2 : ∑ i ∈ koLabelList θ f, fhat f ({i} : Finset (Fin R)) ^ 2 ≤ lvl1 f :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => sq_nonneg _
  have h3 : lvl1 f ≤ 1 := lvl1_le_one hf
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  linarith

/-- The list size as a natural-number bound: at most `⌈1/θ²⌉₊`. -/
theorem koLabelList_card_le {θ : ℝ} (hθ : 0 < θ) {f : Ω (Fin R) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    (koLabelList θ f).card ≤ ⌈1 / θ ^ 2⌉₊ := by
  have hmul := koLabelList_card_mul_le (θ := θ) (le_of_lt hθ) hf
  have hθ2 : (0 : ℝ) < θ ^ 2 := by positivity
  have hle : ((koLabelList θ f).card : ℝ) ≤ 1 / θ ^ 2 := by
    rw [le_div_iff₀ hθ2]
    linarith
  have h1 : ((koLabelList θ f).card : ℝ) ≤ (⌈1 / θ ^ 2⌉₊ : ℝ) := le_trans hle (Nat.le_ceil _)
  exact_mod_cast h1

/-! ## From a large cloud coefficient to many good neighbours -/

/-- `|𝔼 f| ≤ 𝔼 |f|` for the uniform average. -/
lemma abs_ustAvg_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    |Probability.avg f| ≤ Probability.avg (fun a => |f a|) := by
  have h2 : Probability.avg (fun a => -|f a|) = -Probability.avg (fun a => |f a|) := by
    simpa using Probability.avg_mul_left (-1 : ℝ) (fun a => |f a|)
  have h : Probability.avg (fun a => -|f a|) ≤ Probability.avg f := Probability.avg_le_avg fun a => neg_abs_le _
  rw [h2] at h
  rw [abs_le]
  exact ⟨by linarith, Probability.avg_le_avg fun a => le_abs_self _⟩

omit [Nonempty G.U] in
/-- **A `θ`-influential cloud coordinate has a `θ/2` fraction of good neighbours.**

This is the hypothesis of `UniqueGames.exists_longCodeOuterLabeling_of_good_lists`, with
propagation constant `θ/2`. -/
theorem neighbour_fraction_ge (s : KOVertex G → Bool) (u : G.U) (i : Fin R) {θ : ℝ}
    (hθ : 0 ≤ θ) (h : θ ≤ |fhat (koCloud G s u) ({i} : Finset (Fin R))|) :
    θ / 2 ≤ Probability.avg (fun k : Fin D =>
      if G.edgePerm u k i ∈ koLabelList (θ / 2) (cutFun G s (G.edgeVertex u k))
      then (1 : ℝ) else 0) := by
  classical
  set g : Fin D → ℝ := fun k =>
    fhat (cutFun G s (G.edgeVertex u k)) ({G.edgePerm u k i} : Finset (Fin R)) with hg
  have habs : θ ≤ Probability.avg (fun k : Fin D => |g k|) := by
    refine le_trans h ?_
    rw [fhat_koCloud_singleton]
    exact abs_ustAvg_le g
  -- pointwise: `|g k| ≤ θ/2 + indicator`
  have hpt : ∀ k : Fin D, |g k|
      ≤ θ / 2 + (if G.edgePerm u k i ∈ koLabelList (θ / 2) (cutFun G s (G.edgeVertex u k))
          then (1 : ℝ) else 0) := by
    intro k
    split_ifs with hk
    · have h1 : |g k| ≤ 1 :=
        abs_fhat_singleton_le_one (fun z => cutFun_abs_le G s _ z) _
      linarith
    · have hlt : |g k| < θ / 2 := by
        by_contra hc
        exact hk (mem_koLabelList.mpr (not_lt.mp hc))
      linarith
  have havg := Probability.avg_le_avg hpt
  have hsplit : Probability.avg (fun k : Fin D => θ / 2
        + (if G.edgePerm u k i ∈ koLabelList (θ / 2) (cutFun G s (G.edgeVertex u k))
            then (1 : ℝ) else 0))
      = θ / 2 + Probability.avg (fun k : Fin D =>
          if G.edgePerm u k i ∈ koLabelList (θ / 2) (cutFun G s (G.edgeVertex u k))
          then (1 : ℝ) else 0) := by
    rw [Probability.avg_add, Probability.avg_const]
  linarith [habs, havg, hsplit.symm.le, hsplit.le]

end

end UniqueGames.KhotODonnell
