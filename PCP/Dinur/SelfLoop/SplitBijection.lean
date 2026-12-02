import PCP.Dinur.SelfLoop.WalkSpace
import PCP.Dinur.Powering.WalkFactorization
import PCP.Dinur.Amplification.FirstMomentFactorization
import PCP.Dinur.Powering.WalkMeasure

/-!
# The self-looped split bijection at a move step (Eq (9)–(10))

This module builds the split bijection `selfLoop_sum_split_at_i`, valid for any statistic,
on which the self-looped counting identities of `PCP.Dinur.SelfLoop.Split`
(`selfLoop_avg_Zi_eq`, `selfLoop_avg_Ni_eq_of`, `selfLoop_avg_ZiZj_eq`) rest (Dinur §6,
Eq (9)–(10)).

The bijection decomposes the sum over self-looped `t`-walks that **move at step `i`**
(`pat ⟨i-1⟩ = false`) into a product of

* a prefix stay/move pattern `pre : Fin (i-1) → Bool` and a loopless prefix walk
  `q : u → m` of length `patMoveCount pre`,
* a single move-edge `e : m → m'` of length `1` (the move at step `i`),
* a suffix stay/move pattern `suf : Fin (t-i) → Bool` and a loopless suffix walk
  `r : m' → v` of length `patMoveCount suf`.

It is purely structural (generic over an `AddCommMonoid` target), built from
two applications of `sum_walk_eq_sum_split` (`PCP.Dinur.Powering.WalkFactorization`) and
the `Fin`-pattern split/join combinatorics developed here. The second half of the file
does the same for walks moving at two steps `i < j` (`selfLoop_sum_split_at_two`).

## Contents
* `patJoin` / `patPre` / `patSuf`: the pattern split/join and their round-trips.
* `patMoveCount_join` / `movePrefixCount_join_*`: move-count additivity and alignment.
* `getVertSL_split_mid` / `getVertSL_split_cur`: the vertices of `getVertSL` on an appended
  walk.
* `selfLoop_sum_split_at_i`: the split bijection at one move step.
* `patJoin3` and `selfLoop_sum_split_at_two`: the same at two move steps.

## References

* I. Dinur, *The PCP theorem by gap amplification*.
-/

namespace PCP.Dinur
section

open scoped BigOperators

namespace PoweringData

open ConstraintGraph

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-! ## Decomposing the sum over `selfLoopWalkSpace` -/

omit [Fintype S] [DecidableEq S] in
/-- **The sum over `selfLoopWalkSpace` as an iterated sum.**  Unfolding the `image`-of-
`sigma` definition, summing a statistic `f` over the self-looped walk space equals the
iterated sum over the pattern `pat`, the endpoints `u, v`, and the loopless move-walk
`moves ∈ WL (patMoveCount pat) u v`. -/
theorem sum_selfLoopWalkSpace {M : Type*} [AddCommMonoid M] (P : PoweringData V S)
    (t : ℕ) (f : SelfLoopWalkIndex P t → M) :
    ∑ w ∈ P.selfLoopWalkSpace t, f w =
      ∑ pat : Fin t → Bool, ∑ u : V, ∑ v : V,
        ∑ moves ∈ P.toGraph.finsetWalkLength (patMoveCount pat) u v,
          f ⟨pat, u, v, moves⟩ := by
  classical
  unfold selfLoopWalkSpace
  rw [Finset.sum_image]
  · rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun pat _ => ?_
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_sigma]
  · -- injectivity of the repackaging map.
    rintro ⟨pat1, u1, v1, m1⟩ _ ⟨pat2, u2, v2, m2⟩ _ heq
    simp only [SelfLoopWalkIndex.mk.injEq] at heq
    obtain ⟨hp, hu, hv, hm⟩ := heq
    subst hp; subst hu; subst hv
    simpa using hm

/-! ## (1a) The pattern split/join (pure `Fin`-combinatorics) -/

/-- **Join three pattern segments** `pre ++ [false] ++ suf` into a length-`t` pattern,
placing a forced move (`false`) at position `i-1`. -/
def patJoin {i t : ℕ} (hi : 1 ≤ i) (hle : i ≤ t)
    (pre : Fin (i - 1) → Bool) (suf : Fin (t - i) → Bool) : Fin t → Bool :=
  fun s => if h1 : (s : ℕ) < i - 1 then pre ⟨s, h1⟩
           else if h2 : (s : ℕ) = i - 1 then false
           else suf ⟨(s : ℕ) - i, by have h := s.isLt; omega⟩

/-- **The prefix projection** of a length-`t` pattern: positions `< i-1`. -/
def patPre {i t : ℕ} (hle : i ≤ t) (pat : Fin t → Bool) : Fin (i - 1) → Bool :=
  fun s => pat ⟨s, by have := s.isLt; omega⟩

/-- **The suffix projection** of a length-`t` pattern: positions `≥ i`. -/
def patSuf {i t : ℕ} (_hi : 1 ≤ i) (hle : i ≤ t) (pat : Fin t → Bool) : Fin (t - i) → Bool :=
  fun s => pat ⟨(s : ℕ) + i, by have := s.isLt; omega⟩

/-- Round-trip: `patPre (patJoin pre suf) = pre`. -/
theorem patJoin_pre {i t : ℕ} (hi : 1 ≤ i) (hle : i ≤ t)
    (pre : Fin (i - 1) → Bool) (suf : Fin (t - i) → Bool) :
    patPre hle (patJoin hi hle pre suf) = pre := by
  funext s
  unfold patPre patJoin
  have hs : (s : ℕ) < i - 1 := s.isLt
  simp only [dite_eq_left hs]

/-- Round-trip: `patSuf (patJoin pre suf) = suf`. -/
theorem patJoin_suf {i t : ℕ} (hi : 1 ≤ i) (hle : i ≤ t)
    (pre : Fin (i - 1) → Bool) (suf : Fin (t - i) → Bool) :
    patSuf hi hle (patJoin hi hle pre suf) = suf := by
  funext s
  unfold patSuf patJoin
  have hs1 : ¬ ((s : ℕ) + i < i - 1) := by omega
  have hs2 : ¬ ((s : ℕ) + i = i - 1) := by omega
  simp only [dite_eq_right hs1, dite_eq_right hs2]
  congr 1
  apply Fin.ext
  simp only
  omega

/-- The joined pattern is a move (`false`) at the split position `i-1`. -/
theorem patJoin_mid {i t : ℕ} (hi : 1 ≤ i) (hle : i ≤ t)
    (pre : Fin (i - 1) → Bool) (suf : Fin (t - i) → Bool) :
    patJoin hi hle pre suf ⟨i - 1, by omega⟩ = false := by
  unfold patJoin
  have hs1 : ¬ ((i - 1 : ℕ) < i - 1) := lt_irrefl _
  simp only [dite_eq_right hs1, dite_eq_left]

/-- Round-trip (the other direction): for a pattern with a move at `i-1`,
`patJoin (patPre pat) (patSuf pat) = pat`. -/
theorem patJoin_patPre_patSuf {i t : ℕ} (hi : 1 ≤ i) (hle : i ≤ t)
    (pat : Fin t → Bool) (hmove : pat ⟨i - 1, by omega⟩ = false) :
    patJoin hi hle (patPre hle pat) (patSuf hi hle pat) = pat := by
  funext s
  unfold patJoin patPre patSuf
  by_cases h1 : (s : ℕ) < i - 1
  · simp only [dite_eq_left h1]
  · by_cases h2 : (s : ℕ) = i - 1
    · simp only [dite_eq_right h1, dite_eq_left h2]
      rw [← hmove]; congr 1; apply Fin.ext; simpa using h2.symm
    · simp only [dite_eq_right h1, dite_eq_right h2]
      congr 1; apply Fin.ext; simp only; omega

/-! ## (1a′) Move-count additivity for the join -/

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- **Move-prefix-count alignment at the split (left).**  The number of moves strictly
before position `i-1` in `patJoin pre suf` is exactly `patMoveCount pre`. -/
theorem movePrefixCount_join_pre {i t : ℕ} (hi : 1 ≤ i) (hle : i ≤ t)
    (pre : Fin (i - 1) → Bool) (suf : Fin (t - i) → Bool) :
    movePrefixCount (patJoin hi hle pre suf) (i - 1) = patMoveCount pre := by
  classical
  unfold movePrefixCount patMoveCount
  refine Finset.card_bij'
    (i := fun (s : Fin t) _ => (⟨s, by
        have hmem := Finset.mem_filter.mp ‹s ∈ _›; omega⟩ : Fin (i - 1)))
    (j := fun (s' : Fin (i - 1)) _ => (⟨s', by have := s'.isLt; omega⟩ : Fin t))
    ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_filter] at hs ⊢
    obtain ⟨_, hlt, hfalse⟩ := hs
    refine ⟨Finset.mem_univ _, ?_⟩
    have heval : patJoin hi hle pre suf s = pre ⟨s, hlt⟩ := by
      unfold patJoin; simp only [dite_eq_left hlt]
    rw [heval] at hfalse
    exact hfalse
  · intro s' hs'
    rw [Finset.mem_filter] at hs' ⊢
    obtain ⟨_, hfalse⟩ := hs'
    have hlt : ((s' : ℕ)) < i - 1 := s'.isLt
    refine ⟨Finset.mem_univ _, by exact hlt, ?_⟩
    have heval : patJoin hi hle pre suf ⟨(s' : ℕ), by omega⟩ = pre s' := by
      unfold patJoin; simp only [dite_eq_left hlt]
    rw [heval]; exact hfalse
  · intro s _; rfl
  · intro s' _; rfl

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- **Move-prefix-count alignment at the split (right).**  The number of moves strictly
before position `i` in `patJoin pre suf` is `patMoveCount pre + 1` (the prefix moves
plus the forced move at `i-1`). -/
theorem movePrefixCount_join_cur {i t : ℕ} (hi : 1 ≤ i) (hle : i ≤ t)
    (pre : Fin (i - 1) → Bool) (suf : Fin (t - i) → Bool) :
    movePrefixCount (patJoin hi hle pre suf) i = patMoveCount pre + 1 := by
  classical
  -- The filter `{s < i ∧ patJoin s = false}` is the disjoint union of
  -- `{s < i-1 ∧ ...}` (= the pre-filter) and the singleton `{i-1}` (a forced move).
  unfold movePrefixCount
  have hsplit :
      (Finset.univ.filter (fun s : Fin t => (s : ℕ) < i ∧ patJoin hi hle pre suf s = false))
        = (Finset.univ.filter (fun s : Fin t => (s : ℕ) < i - 1 ∧ patJoin hi hle pre suf s = false))
          ∪ {(⟨i - 1, by omega⟩ : Fin t)} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hlt, hfalse⟩
      by_cases heq : (s : ℕ) = i - 1
      · right; apply Fin.ext; simpa using heq
      · left; exact ⟨by omega, hfalse⟩
    · rintro (⟨hlt, hfalse⟩ | heq)
      · exact ⟨by omega, hfalse⟩
      · subst heq
        refine ⟨by simpa using (by omega : i - 1 < i), ?_⟩
        exact patJoin_mid hi hle pre suf
  rw [hsplit, Finset.card_union_of_disjoint, Finset.card_singleton]
  · have hpre := movePrefixCount_join_pre hi hle pre suf
    unfold movePrefixCount at hpre
    rw [hpre]
  · rw [Finset.disjoint_singleton_right, Finset.mem_filter]
    rintro ⟨_, hlt, _⟩
    simp only at hlt
    omega

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- **Move-count additivity for the join.**  The number of moves in
`patJoin pre suf` is `(moves in pre) + 1 + (moves in suf)`: the prefix block
`[0,i-1)` contributes `patMoveCount pre`, the forced move at `i-1` contributes `1`,
the suffix block `[i,t)` contributes `patMoveCount suf`. -/
theorem patMoveCount_join {i t : ℕ} (hi : 1 ≤ i) (hle : i ≤ t)
    (pre : Fin (i - 1) → Bool) (suf : Fin (t - i) → Bool) :
    patMoveCount (patJoin hi hle pre suf) =
      patMoveCount pre + 1 + patMoveCount suf := by
  classical
  -- `patMoveCount = movePrefixCount … t`; split the full filter into `{<i}` and `{≥i}`.
  have htot : patMoveCount (patJoin hi hle pre suf) =
      movePrefixCount (patJoin hi hle pre suf) i +
        (Finset.univ.filter
          (fun s : Fin t => i ≤ (s : ℕ) ∧ patJoin hi hle pre suf s = false)).card := by
    unfold patMoveCount movePrefixCount
    rw [← Finset.card_filter_add_card_filter_not
      (p := fun s : Fin t => (s : ℕ) < i)]
    congr 1
    · refine Finset.card_bij' (i := fun s _ => s) (j := fun s _ => s) ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact ⟨hs.2, hs.1⟩
      · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact ⟨hs.2, hs.1⟩
      · intro s _; rfl
      · intro s _; rfl
    · refine Finset.card_bij' (i := fun s _ => s) (j := fun s _ => s) ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hs ⊢
        exact ⟨hs.2, hs.1⟩
      · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hs ⊢
        exact ⟨hs.2, hs.1⟩
      · intro s _; rfl
      · intro s _; rfl
  rw [htot, movePrefixCount_join_cur hi hle pre suf]
  -- the suffix block `{i ≤ s ∧ patJoin s = false}` ≅ `{s' : pre suf s' = false}`.
  congr 1
  unfold patMoveCount
  refine Finset.card_bij'
    (i := fun (s : Fin t) hs => (⟨(s : ℕ) - i, by
        have hmem := Finset.mem_filter.mp hs
        have := s.isLt; omega⟩ : Fin (t - i)))
    (j := fun (s' : Fin (t - i)) _ => (⟨(s' : ℕ) + i, by have := s'.isLt; omega⟩ : Fin t))
    ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_filter] at hs ⊢
    obtain ⟨_, hge, hfalse⟩ := hs
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1 : ¬ ((s : ℕ) < i - 1) := by omega
    have h2 : ¬ ((s : ℕ) = i - 1) := by omega
    have heval : patJoin hi hle pre suf s = suf ⟨(s : ℕ) - i, by have := s.isLt; omega⟩ := by
      unfold patJoin; simp only [dite_eq_right h1, dite_eq_right h2]
    rw [heval] at hfalse
    exact hfalse
  · intro s' hs'
    rw [Finset.mem_filter] at hs' ⊢
    obtain ⟨_, hfalse⟩ := hs'
    refine ⟨Finset.mem_univ _, by simp only; omega, ?_⟩
    unfold patJoin
    have h1 : ¬ ((s' : ℕ) + i < i - 1) := by omega
    have h2 : ¬ ((s' : ℕ) + i = i - 1) := by omega
    simp only [dite_eq_right h1, dite_eq_right h2]
    convert hfalse using 2
    apply Fin.ext; simp only; omega
  · intro s hs
    rw [Finset.mem_filter] at hs
    obtain ⟨_, hge, _⟩ := hs
    apply Fin.ext; simp only; omega
  · intro s' _; apply Fin.ext; simp only; omega

/-! ## (1b) The vertices of `getVertSL` on an appended walk -/

omit [Fintype S] [DecidableEq S] in
/-- **The split midpoint reads `m`.**  For the reconstructed walk
`⟨patJoin pre suf, u, v, q.append (e.append r)⟩` with `q.length = patMoveCount pre`,
the self-looped trajectory at step `i-1` is the gluing vertex `m` of `q` and `e`. -/
theorem getVertSL_split_mid [Nonempty S] (P : PoweringData V S) {i t : ℕ}
    (hi : 1 ≤ i) (hle : i ≤ t)
    (pre : Fin (i - 1) → Bool) (suf : Fin (t - i) → Bool)
    {u m m' v : V} (q : P.toGraph.Walk u m) (e : P.toGraph.Walk m m')
    (r : P.toGraph.Walk m' v) (hq : q.length = patMoveCount pre) :
    P.getVertSL t ⟨patJoin hi hle pre suf, u, v, q.append (e.append r)⟩ (i - 1) = m := by
  unfold getVertSL
  simp only
  rw [movePrefixCount_join_pre hi hle pre suf, ← hq, getVert_length_append]

omit [Fintype S] [DecidableEq S] in
/-- **The split current vertex reads `m'`.**  Same reconstructed walk: the self-looped
trajectory at step `i` is the gluing vertex `m'` of `e` and `r`, provided `e.length = 1`. -/
theorem getVertSL_split_cur [Nonempty S] (P : PoweringData V S) {i t : ℕ}
    (hi : 1 ≤ i) (hle : i ≤ t)
    (pre : Fin (i - 1) → Bool) (suf : Fin (t - i) → Bool)
    {u m m' v : V} (q : P.toGraph.Walk u m) (e : P.toGraph.Walk m m')
    (r : P.toGraph.Walk m' v) (hq : q.length = patMoveCount pre) (he : e.length = 1) :
    P.getVertSL t ⟨patJoin hi hle pre suf, u, v, q.append (e.append r)⟩ i = m' := by
  unfold getVertSL
  simp only
  rw [movePrefixCount_join_cur hi hle pre suf]
  -- (q.append (e.append r)).getVert (kpre+1) = (e.append r).getVert 1 = m'.
  rw [getVert_append_prefix P q (e.append r) hq (by omega)]
  rw [show patMoveCount pre + 1 - patMoveCount pre = 1 by omega]
  rw [getVert_append_prefix P e r he (by omega)]
  simp only [Nat.sub_self, SimpleGraph.Walk.getVert_zero]

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- **Pattern-sum split.**  Summing a statistic `g` over patterns, gated by "move at
`i-1`", equals summing `g (patJoin pre suf)` over all prefix/suffix patterns. -/
theorem sum_pat_move_at_i {M : Type*} [AddCommMonoid M] {i t : ℕ}
    (hi : 1 ≤ i) (hle : i ≤ t) (g : (Fin t → Bool) → M) :
    (∑ pat : Fin t → Bool, if pat ⟨i - 1, by omega⟩ = false then g pat else 0)
      = ∑ pre : Fin (i - 1) → Bool, ∑ suf : Fin (t - i) → Bool,
          g (patJoin hi hle pre suf) := by
  classical
  rw [← Finset.sum_filter, ← Fintype.sum_prod_type']
  refine Finset.sum_nbij'
    (i := fun pat => (patPre hle pat, patSuf hi hle pat))
    (j := fun ps => patJoin hi hle ps.1 ps.2)
    ?_ ?_ ?_ ?_ ?_
  · intro pat hpat
    simp only [Finset.mem_univ]
  · intro ps _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    exact patJoin_mid hi hle ps.1 ps.2
  · intro pat hpat
    rw [Finset.mem_filter] at hpat
    exact patJoin_patPre_patSuf hi hle pat hpat.2
  · intro ps _
    obtain ⟨pre, suf⟩ := ps
    rw [Prod.mk.injEq]
    exact ⟨patJoin_pre hi hle pre suf, patJoin_suf hi hle pre suf⟩
  · intro pat hpat
    rw [Finset.mem_filter] at hpat
    rw [patJoin_patPre_patSuf hi hle pat hpat.2]

/-! ## (1c/1d) The split bijection -/

omit [Fintype S] [DecidableEq S] in
/-- **The self-looped split at a move step** (Dinur Eq (9)–(10)). For any
statistic `f` valued in an additive commutative monoid, the sum over self-looped `t`-walks
that *move at step `i`* (`pat ⟨i-1⟩ = false`) decomposes as a product of a prefix
(pattern `pre`, walk `q : u → m`), a single move-edge `e : m → m'`, and a suffix
(pattern `suf`, walk `r : m' → v`), evaluated on the reconstructed walk
`⟨patJoin pre suf, u, v, q.append (e.append r)⟩`.

This is the structural step shared by `selfLoop_avg_Zi_eq`, `selfLoop_avg_Ni_eq_of`, and
`selfLoop_avg_ZiZj_eq`. Built from `sum_selfLoopWalkSpace`, the pattern split/join
(`patPre`/`patSuf`/`patJoin` round-trips, `patMoveCount_join`), and two applications of
`sum_walk_eq_sum_split`. -/
theorem selfLoop_sum_split_at_i {M : Type*} [AddCommMonoid M]
    (P : PoweringData V S) (t i : ℕ) (hi : 1 ≤ i) (hle : i ≤ t)
    (f : SelfLoopWalkIndex P t → M) :
    (∑ w ∈ P.selfLoopWalkSpace t,
        if w.pat ⟨i - 1, by omega⟩ = false then f w else 0)
      = ∑ pre : Fin (i - 1) → Bool, ∑ suf : Fin (t - i) → Bool,
          ∑ u : V, ∑ m : V,
            ∑ q ∈ P.toGraph.finsetWalkLength (patMoveCount pre) u m,
              ∑ m' : V, ∑ v : V,
                ∑ e ∈ P.toGraph.finsetWalkLength 1 m m',
                  ∑ r ∈ P.toGraph.finsetWalkLength (patMoveCount suf) m' v,
                    f ⟨patJoin hi hle pre suf, u, v, q.append (e.append r)⟩ := by
  classical
  rw [P.sum_selfLoopWalkSpace]
  -- Step A: split the `∑ pat` over the move-at-(i-1) patterns into `∑ pre ∑ suf`.
  -- The `if pat⟨i-1⟩=false` selects exactly the joinable patterns.
  rw [show (∑ pat : Fin t → Bool, ∑ u : V, ∑ v : V,
        ∑ moves ∈ P.toGraph.finsetWalkLength (patMoveCount pat) u v,
          (if pat ⟨i - 1, by omega⟩ = false then
            f ⟨pat, u, v, moves⟩ else 0))
      = ∑ pre : Fin (i - 1) → Bool, ∑ suf : Fin (t - i) → Bool,
          ∑ u : V, ∑ v : V,
            ∑ moves ∈ P.toGraph.finsetWalkLength
              (patMoveCount (patJoin hi hle pre suf)) u v,
              f ⟨patJoin hi hle pre suf, u, v, moves⟩ from ?_]
  · -- Step B: per `(pre, suf)`, rewrite the move-count and apply the two walk splits.
    refine Finset.sum_congr rfl fun pre _ => Finset.sum_congr rfl fun suf _ => ?_
    -- patMoveCount (patJoin) = kpre + 1 + ksuf.
    rw [patMoveCount_join hi hle pre suf]
    -- First walk split: kpre + (1 + ksuf).
    have hsplit1 : ∀ u v : V,
        (∑ moves ∈ P.toGraph.finsetWalkLength (patMoveCount pre + 1 + patMoveCount suf) u v,
          f ⟨patJoin hi hle pre suf, u, v, moves⟩)
        = ∑ m : V, ∑ q ∈ P.toGraph.finsetWalkLength (patMoveCount pre) u m,
            ∑ rest ∈ P.toGraph.finsetWalkLength (1 + patMoveCount suf) m v,
              f ⟨patJoin hi hle pre suf, u, v, q.append rest⟩ := by
      intro u v
      rw [show patMoveCount pre + 1 + patMoveCount suf
            = patMoveCount pre + (1 + patMoveCount suf) by ring]
      exact sum_walk_eq_sum_split P.toGraph (patMoveCount pre) (1 + patMoveCount suf) u v _
    rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => hsplit1 u v))]
    refine Finset.sum_congr rfl fun u _ => ?_
    -- Reorder the sums to `∑ m ∑ q ∑ v`, then split the remaining walk at `m'`.
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_congr rfl (fun v _ =>
      sum_walk_eq_sum_split P.toGraph 1 (patMoveCount suf) m v
        (fun rest => f ⟨patJoin hi hle pre suf, u, v, q.append rest⟩))]
    rw [Finset.sum_comm]
  · -- Step A proof: the `∑ pat` reindex by `(patPre, patSuf)` ↔ `patJoin`.
    rw [← sum_pat_move_at_i hi hle (fun pat => ∑ u : V, ∑ v : V,
      ∑ moves ∈ P.toGraph.finsetWalkLength (patMoveCount pat) u v,
        f ⟨pat, u, v, moves⟩)]
    refine Finset.sum_congr rfl fun pat _ => ?_
    -- pull the (pat-only) `if` out through the inner sums.
    by_cases hc : pat ⟨i - 1, by omega⟩ = false
    · simp only [ite_eq_left hc]
    · simp only [ite_eq_right hc, Finset.sum_const_zero]

/-! ## (2a) The three-segment pattern join (two forced moves, at `i-1` and `j-1`)

The two-position split bijection (the structural step of `selfLoop_avg_ZiZj_eq`, Dinur
Eq (11)) decomposes a self-looped `t`-walk that *moves at both step `i` and step `j`*
(`1 ≤ i < j ≤ t`) into five segments:

* a prefix pattern `pre : Fin (i-1) → Bool` (positions `[0, i-1)`),
* a forced move at position `i-1`,
* a gap pattern `gap : Fin (j-i-1) → Bool` (positions `[i, j-1)`),
* a forced move at position `j-1`,
* a suffix pattern `suf : Fin (t-j) → Bool` (positions `[j, t)`).

We build the join `patJoin3` and prove its projections, the two forced moves, and the
move-count additivity `patMoveCount (patJoin3) = kpre + 1 + kgap + 1 + ksuf`. -/

/-- **Join five pattern segments** `pre ++ [false] ++ gap ++ [false] ++ suf` into a
length-`t` pattern, with forced moves (`false`) at positions `i-1` and `j-1`. -/
def patJoin3 {i j t : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjt : j ≤ t)
    (pre : Fin (i - 1) → Bool) (gap : Fin (j - i - 1) → Bool)
    (suf : Fin (t - j) → Bool) : Fin t → Bool :=
  fun s => if h1 : (s : ℕ) < i - 1 then pre ⟨s, h1⟩
           else if h2 : (s : ℕ) = i - 1 then false
           else if h3 : (s : ℕ) < j - 1 then gap ⟨(s : ℕ) - i, by
                  have := s.isLt; omega⟩
           else if h4 : (s : ℕ) = j - 1 then false
           else suf ⟨(s : ℕ) - j, by have := s.isLt; omega⟩

/-- **The prefix projection** of a length-`t` pattern for the two-position split:
positions `< i-1`. -/
def patPre3 {i t : ℕ} (hi : 1 ≤ i) (hit : i ≤ t) (pat : Fin t → Bool) :
    Fin (i - 1) → Bool :=
  fun s => pat ⟨s, by have := s.isLt; omega⟩

/-- **The gap projection**: positions `[i, j-1)`, i.e. `pat (s + i)` for `s < j-i-1`. -/
def patGap3 {i j t : ℕ} (hij : i < j) (hjt : j ≤ t) (pat : Fin t → Bool) :
    Fin (j - i - 1) → Bool :=
  fun s => pat ⟨(s : ℕ) + i, by have := s.isLt; omega⟩

/-- **The suffix projection**: positions `≥ j`, i.e. `pat (s + j)` for `s < t-j`. -/
def patSuf3 {j t : ℕ} (hjt : j ≤ t) (pat : Fin t → Bool) :
    Fin (t - j) → Bool :=
  fun s => pat ⟨(s : ℕ) + j, by have := s.isLt; omega⟩

/-- Round-trip: `patPre3 (patJoin3 pre gap suf) = pre`. -/
theorem patJoin3_pre {i j t : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjt : j ≤ t)
    (pre : Fin (i - 1) → Bool) (gap : Fin (j - i - 1) → Bool)
    (suf : Fin (t - j) → Bool) :
    patPre3 hi (le_of_lt (lt_of_lt_of_le hij hjt)) (patJoin3 hi hij hjt pre gap suf) = pre := by
  funext s
  unfold patPre3 patJoin3
  have hs : (s : ℕ) < i - 1 := s.isLt
  simp only [dite_eq_left hs]

/-- Round-trip: `patGap3 (patJoin3 pre gap suf) = gap`. -/
theorem patJoin3_gap {i j t : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjt : j ≤ t)
    (pre : Fin (i - 1) → Bool) (gap : Fin (j - i - 1) → Bool)
    (suf : Fin (t - j) → Bool) :
    patGap3 hij hjt (patJoin3 hi hij hjt pre gap suf) = gap := by
  funext s
  unfold patGap3 patJoin3
  have hslt : (s : ℕ) < j - i - 1 := s.isLt
  have h1 : ¬ ((s : ℕ) + i < i - 1) := by omega
  have h2 : ¬ ((s : ℕ) + i = i - 1) := by omega
  have h3 : ((s : ℕ) + i < j - 1) := by omega
  simp only [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
  congr 1
  apply Fin.ext; simp only; omega

/-- Round-trip: `patSuf3 (patJoin3 pre gap suf) = suf`. -/
theorem patJoin3_suf {i j t : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjt : j ≤ t)
    (pre : Fin (i - 1) → Bool) (gap : Fin (j - i - 1) → Bool)
    (suf : Fin (t - j) → Bool) :
    patSuf3 hjt (patJoin3 hi hij hjt pre gap suf) = suf := by
  funext s
  unfold patSuf3 patJoin3
  have h1 : ¬ ((s : ℕ) + j < i - 1) := by omega
  have h2 : ¬ ((s : ℕ) + j = i - 1) := by omega
  have h3 : ¬ ((s : ℕ) + j < j - 1) := by omega
  have h4 : ¬ ((s : ℕ) + j = j - 1) := by omega
  simp only [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4]
  congr 1
  apply Fin.ext; simp only; omega

/-- The joined pattern is a move (`false`) at the first split position `i-1`. -/
theorem patJoin3_mid_i {i j t : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjt : j ≤ t)
    (pre : Fin (i - 1) → Bool) (gap : Fin (j - i - 1) → Bool)
    (suf : Fin (t - j) → Bool) :
    patJoin3 hi hij hjt pre gap suf ⟨i - 1, by omega⟩ = false := by
  unfold patJoin3
  have hs1 : ¬ ((i - 1 : ℕ) < i - 1) := lt_irrefl _
  simp only [dite_eq_right hs1, dite_eq_left]

/-- The joined pattern is a move (`false`) at the second split position `j-1`. -/
theorem patJoin3_mid_j {i j t : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjt : j ≤ t)
    (pre : Fin (i - 1) → Bool) (gap : Fin (j - i - 1) → Bool)
    (suf : Fin (t - j) → Bool) :
    patJoin3 hi hij hjt pre gap suf ⟨j - 1, by omega⟩ = false := by
  unfold patJoin3
  have hs1 : ¬ ((j - 1 : ℕ) < i - 1) := by omega
  have hs2 : ¬ ((j - 1 : ℕ) = i - 1) := by omega
  have hs3 : ¬ ((j - 1 : ℕ) < j - 1) := lt_irrefl _
  simp only [dite_eq_right hs1, dite_eq_right hs2, dite_eq_right hs3, dite_eq_left]

/-- Round-trip (the other direction): for a pattern with moves at both `i-1` and `j-1`,
`patJoin3 (patPre3 pat) (patGap3 pat) (patSuf3 pat) = pat`. -/
theorem patJoin3_patPre_patGap_patSuf {i j t : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjt : j ≤ t)
    (pat : Fin t → Bool) (hmi : pat ⟨i - 1, by omega⟩ = false)
    (hmj : pat ⟨j - 1, by omega⟩ = false) :
    patJoin3 hi hij hjt (patPre3 hi (le_of_lt (lt_of_lt_of_le hij hjt)) pat)
      (patGap3 hij hjt pat) (patSuf3 hjt pat) = pat := by
  funext s
  unfold patJoin3 patPre3 patGap3 patSuf3
  by_cases h1 : (s : ℕ) < i - 1
  · simp only [dite_eq_left h1]
  · by_cases h2 : (s : ℕ) = i - 1
    · simp only [dite_eq_right h1, dite_eq_left h2]
      rw [← hmi]; congr 1; apply Fin.ext; simpa using h2.symm
    · by_cases h3 : (s : ℕ) < j - 1
      · simp only [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
        congr 1; apply Fin.ext; simp only; omega
      · by_cases h4 : (s : ℕ) = j - 1
        · simp only [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_left h4]
          rw [← hmj]; congr 1; apply Fin.ext; simpa using h4.symm
        · simp only [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4]
          congr 1; apply Fin.ext; simp only; omega

/-! ## (2a′) Move-count additivity for the three-segment join -/

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- **The move-set of `patJoin3` partitions into five blocks.**  The `false`-positions
of `patJoin3 pre gap suf` are: the prefix block `[0,i-1)` (image of `pre`'s moves), the
forced move `{i-1}`, the gap block `[i,j-1)` (image of `gap`'s moves), the forced move
`{j-1}`, and the suffix block `[j,t)` (image of `suf`'s moves). -/
theorem patMoveCount_join3 {i j t : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjt : j ≤ t)
    (pre : Fin (i - 1) → Bool) (gap : Fin (j - i - 1) → Bool)
    (suf : Fin (t - j) → Bool) :
    patMoveCount (patJoin3 hi hij hjt pre gap suf) =
      patMoveCount pre + 1 + patMoveCount gap + 1 + patMoveCount suf := by
  classical
  -- Count `false`-positions by splitting `Fin t` into `< i`, `[i, j)`, `≥ j`.
  -- Express the join's move count as a filter cardinality.
  show (Finset.univ.filter
        (fun s : Fin t => patJoin3 hi hij hjt pre gap suf s = false)).card = _
  -- Partition the universal filter into the three ranges, then each range further.
  have hltj : (Finset.univ.filter
        (fun s : Fin t => patJoin3 hi hij hjt pre gap suf s = false)).card
      = (Finset.univ.filter
          (fun s : Fin t => (s : ℕ) < j ∧ patJoin3 hi hij hjt pre gap suf s = false)).card
        + (Finset.univ.filter
          (fun s : Fin t => ¬ ((s : ℕ) < j) ∧ patJoin3 hi hij hjt pre gap suf s = false)).card := by
    rw [← Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun s : Fin t => patJoin3 hi hij hjt pre gap suf s = false))
      (p := fun s : Fin t => (s : ℕ) < j)]
    rw [Finset.filter_filter, Finset.filter_filter]
    congr 1
    · congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    · congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rw [hltj]
  -- block C: positions `≥ j` map to `suf`'s moves.
  have hC : (Finset.univ.filter
        (fun s : Fin t => ¬ ((s : ℕ) < j) ∧ patJoin3 hi hij hjt pre gap suf s = false)).card
      = patMoveCount suf := by
    unfold patMoveCount
    refine Finset.card_bij'
      (i := fun (s : Fin t) hs => (⟨(s : ℕ) - j, by
          have hmem := Finset.mem_filter.mp hs
          have := s.isLt; have := hmem.2.1; omega⟩ : Fin (t - j)))
      (j := fun (s' : Fin (t - j)) _ => (⟨(s' : ℕ) + j, by have := s'.isLt; omega⟩ : Fin t))
      ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_filter] at hs ⊢
      obtain ⟨_, hge, hfalse⟩ := hs
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold patJoin3 at hfalse
      have h1 : ¬ ((s : ℕ) < i - 1) := by omega
      have h2 : ¬ ((s : ℕ) = i - 1) := by omega
      have h3 : ¬ ((s : ℕ) < j - 1) := by omega
      have h4 : ¬ ((s : ℕ) = j - 1) := by omega
      simp only [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4] at hfalse
      exact hfalse
    · intro s' hs'
      rw [Finset.mem_filter] at hs' ⊢
      obtain ⟨_, hfalse⟩ := hs'
      refine ⟨Finset.mem_univ _, by simp only; omega, ?_⟩
      unfold patJoin3
      have h1 : ¬ ((s' : ℕ) + j < i - 1) := by omega
      have h2 : ¬ ((s' : ℕ) + j = i - 1) := by omega
      have h3 : ¬ ((s' : ℕ) + j < j - 1) := by omega
      have h4 : ¬ ((s' : ℕ) + j = j - 1) := by omega
      simp only [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4]
      convert hfalse using 2
      apply Fin.ext; simp only; omega
    · intro s hs
      rw [Finset.mem_filter] at hs
      obtain ⟨_, hge, _⟩ := hs
      apply Fin.ext; simp only; omega
    · intro s' _; apply Fin.ext; simp only; omega
  rw [hC]
  -- block A∪B: positions `< j`. Split again at `< i`.
  have hltii : (Finset.univ.filter
        (fun s : Fin t => (s : ℕ) < j ∧ patJoin3 hi hij hjt pre gap suf s = false)).card
      = (Finset.univ.filter
          (fun s : Fin t => (s : ℕ) < i ∧ patJoin3 hi hij hjt pre gap suf s = false)).card
        + (Finset.univ.filter
          (fun s : Fin t => (i ≤ (s : ℕ) ∧ (s : ℕ) < j)
            ∧ patJoin3 hi hij hjt pre gap suf s = false)).card := by
    rw [← Finset.card_filter_add_card_filter_not (p := fun s : Fin t => (s : ℕ) < i)
        (s := Finset.univ.filter (fun s : Fin t => (s : ℕ) < j ∧ patJoin3 hi hij hjt pre gap suf s = false))]
    rw [Finset.filter_filter, Finset.filter_filter]
    congr 1
    · congr 1; ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, hQ⟩, hlt⟩; exact ⟨hlt, hQ⟩
      · rintro ⟨hlt, hQ⟩; exact ⟨⟨by omega, hQ⟩, hlt⟩
    · congr 1; ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hltj, hQ⟩, hge⟩; exact ⟨⟨by omega, hltj⟩, hQ⟩
      · rintro ⟨⟨hge, hltj⟩, hQ⟩; exact ⟨⟨hltj, hQ⟩, by omega⟩
  rw [hltii]
  -- block A: positions `< i` = pre's moves + the forced move {i-1}.
  have hA : (Finset.univ.filter
        (fun s : Fin t => (s : ℕ) < i ∧ patJoin3 hi hij hjt pre gap suf s = false)).card
      = patMoveCount pre + 1 := by
    have hsplit :
        (Finset.univ.filter (fun s : Fin t => (s : ℕ) < i ∧ patJoin3 hi hij hjt pre gap suf s = false))
          = (Finset.univ.filter (fun s : Fin t => (s : ℕ) < i - 1 ∧ patJoin3 hi hij hjt pre gap suf s = false))
            ∪ {(⟨i - 1, by omega⟩ : Fin t)} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hlt, hfalse⟩
        by_cases heq : (s : ℕ) = i - 1
        · right; apply Fin.ext; simpa using heq
        · left; exact ⟨by omega, hfalse⟩
      · rintro (⟨hlt, hfalse⟩ | heq)
        · exact ⟨by omega, hfalse⟩
        · subst heq
          exact ⟨by simpa using (by omega : i - 1 < i), patJoin3_mid_i hi hij hjt pre gap suf⟩
    rw [hsplit, Finset.card_union_of_disjoint, Finset.card_singleton]
    · -- prefix block ≅ pre's moves.
      congr 1
      unfold patMoveCount
      refine Finset.card_bij'
        (i := fun (s : Fin t) hs => (⟨s, by
            have hmem := Finset.mem_filter.mp hs; omega⟩ : Fin (i - 1)))
        (j := fun (s' : Fin (i - 1)) _ => (⟨s', by have := s'.isLt; omega⟩ : Fin t))
        ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_filter] at hs ⊢
        obtain ⟨_, hlt, hfalse⟩ := hs
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold patJoin3 at hfalse
        simp only [dite_eq_left hlt] at hfalse
        exact hfalse
      · intro s' hs'
        rw [Finset.mem_filter] at hs' ⊢
        obtain ⟨_, hfalse⟩ := hs'
        have hlt : ((s' : ℕ)) < i - 1 := s'.isLt
        refine ⟨Finset.mem_univ _, by exact hlt, ?_⟩
        unfold patJoin3
        simp only [dite_eq_left hlt]
        exact hfalse
      · intro s _; rfl
      · intro s' _; rfl
    · rw [Finset.disjoint_singleton_right, Finset.mem_filter]
      rintro ⟨_, hlt, _⟩
      simp only at hlt
      omega
  rw [hA]
  -- block B: positions `[i, j)` = gap's moves + the forced move {j-1}.
  have hB : (Finset.univ.filter
        (fun s : Fin t => (i ≤ (s : ℕ) ∧ (s : ℕ) < j) ∧ patJoin3 hi hij hjt pre gap suf s = false)).card
      = patMoveCount gap + 1 := by
    have hsplit :
        (Finset.univ.filter (fun s : Fin t => (i ≤ (s : ℕ) ∧ (s : ℕ) < j)
            ∧ patJoin3 hi hij hjt pre gap suf s = false))
          = (Finset.univ.filter (fun s : Fin t => (i ≤ (s : ℕ) ∧ (s : ℕ) < j - 1)
              ∧ patJoin3 hi hij hjt pre gap suf s = false))
            ∪ {(⟨j - 1, by omega⟩ : Fin t)} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hge, hlt⟩, hfalse⟩
        by_cases heq : (s : ℕ) = j - 1
        · right; apply Fin.ext; simpa using heq
        · left; exact ⟨⟨hge, by omega⟩, hfalse⟩
      · rintro (⟨⟨hge, hlt⟩, hfalse⟩ | heq)
        · exact ⟨⟨hge, by omega⟩, hfalse⟩
        · subst heq
          exact ⟨⟨by simpa using (by omega : i ≤ j - 1), by simpa using (by omega : j - 1 < j)⟩,
            patJoin3_mid_j hi hij hjt pre gap suf⟩
    rw [hsplit, Finset.card_union_of_disjoint, Finset.card_singleton]
    · -- gap block ≅ gap's moves via `s ↦ s - i`.
      congr 1
      unfold patMoveCount
      refine Finset.card_bij'
        (i := fun (s : Fin t) hs => (⟨(s : ℕ) - i, by
            have hmem := Finset.mem_filter.mp hs
            have := hmem.2.1; omega⟩ : Fin (j - i - 1)))
        (j := fun (s' : Fin (j - i - 1)) _ => (⟨(s' : ℕ) + i, by have := s'.isLt; omega⟩ : Fin t))
        ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_filter] at hs ⊢
        obtain ⟨_, ⟨hge, hlt⟩, hfalse⟩ := hs
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold patJoin3 at hfalse
        have h1 : ¬ ((s : ℕ) < i - 1) := by omega
        have h2 : ¬ ((s : ℕ) = i - 1) := by omega
        have h3 : ((s : ℕ) < j - 1) := hlt
        simp only [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3] at hfalse
        convert hfalse using 2
      · intro s' hs'
        rw [Finset.mem_filter] at hs' ⊢
        obtain ⟨_, hfalse⟩ := hs'
        have hlt : ((s' : ℕ)) < j - i - 1 := s'.isLt
        refine ⟨Finset.mem_univ _, ⟨by simp only; omega, by simp only; omega⟩, ?_⟩
        unfold patJoin3
        have h1 : ¬ ((s' : ℕ) + i < i - 1) := by omega
        have h2 : ¬ ((s' : ℕ) + i = i - 1) := by omega
        have h3 : ((s' : ℕ) + i < j - 1) := by omega
        simp only [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
        convert hfalse using 2
        apply Fin.ext; simp only; omega
      · intro s hs
        rw [Finset.mem_filter] at hs
        obtain ⟨_, ⟨hge, _⟩, _⟩ := hs
        apply Fin.ext; simp only; omega
      · intro s' _; apply Fin.ext; simp only; omega
    · rw [Finset.disjoint_singleton_right, Finset.mem_filter]
      rintro ⟨_, ⟨_, hlt⟩, _⟩
      simp only at hlt
      omega
  rw [hB]
  ring

/-! ## (2a″) `movePrefixCount` alignment of `patJoin3` at the two split positions -/

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- Moves strictly before `i-1` in `patJoin3 pre gap suf` is `patMoveCount pre`. -/
theorem movePrefixCount_join3_pre {i j t : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjt : j ≤ t)
    (pre : Fin (i - 1) → Bool) (gap : Fin (j - i - 1) → Bool) (suf : Fin (t - j) → Bool) :
    movePrefixCount (patJoin3 hi hij hjt pre gap suf) (i - 1) = patMoveCount pre := by
  classical
  unfold movePrefixCount patMoveCount
  refine Finset.card_bij'
    (i := fun (s : Fin t) hs => (⟨s, by
        have hmem := Finset.mem_filter.mp hs; omega⟩ : Fin (i - 1)))
    (j := fun (s' : Fin (i - 1)) _ => (⟨s', by have := s'.isLt; omega⟩ : Fin t))
    ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_filter] at hs ⊢
    obtain ⟨_, hlt, hfalse⟩ := hs
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold patJoin3 at hfalse
    simp only [dite_eq_left hlt] at hfalse
    exact hfalse
  · intro s' hs'
    rw [Finset.mem_filter] at hs' ⊢
    obtain ⟨_, hfalse⟩ := hs'
    have hlt : ((s' : ℕ)) < i - 1 := s'.isLt
    refine ⟨Finset.mem_univ _, by exact hlt, ?_⟩
    unfold patJoin3
    simp only [dite_eq_left hlt]; exact hfalse
  · intro s _; rfl
  · intro s' _; rfl

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- Moves strictly before `i` in `patJoin3` is `patMoveCount pre + 1` (prefix + forced
move at `i-1`). -/
theorem movePrefixCount_join3_curi {i j t : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjt : j ≤ t)
    (pre : Fin (i - 1) → Bool) (gap : Fin (j - i - 1) → Bool) (suf : Fin (t - j) → Bool) :
    movePrefixCount (patJoin3 hi hij hjt pre gap suf) i = patMoveCount pre + 1 := by
  classical
  unfold movePrefixCount
  have hsplit :
      (Finset.univ.filter (fun s : Fin t => (s : ℕ) < i ∧ patJoin3 hi hij hjt pre gap suf s = false))
        = (Finset.univ.filter (fun s : Fin t => (s : ℕ) < i - 1 ∧ patJoin3 hi hij hjt pre gap suf s = false))
          ∪ {(⟨i - 1, by omega⟩ : Fin t)} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨hlt, hfalse⟩
      by_cases heq : (s : ℕ) = i - 1
      · right; apply Fin.ext; simpa using heq
      · left; exact ⟨by omega, hfalse⟩
    · rintro (⟨hlt, hfalse⟩ | heq)
      · exact ⟨by omega, hfalse⟩
      · subst heq
        exact ⟨by simpa using (by omega : i - 1 < i), patJoin3_mid_i hi hij hjt pre gap suf⟩
  rw [hsplit, Finset.card_union_of_disjoint, Finset.card_singleton]
  · have hpre := movePrefixCount_join3_pre hi hij hjt pre gap suf
    unfold movePrefixCount at hpre
    rw [hpre]
  · rw [Finset.disjoint_singleton_right, Finset.mem_filter]
    rintro ⟨_, hlt, _⟩; simp only at hlt; omega

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- Moves strictly before `j-1` in `patJoin3` is `patMoveCount pre + 1 + patMoveCount gap`
(prefix + forced move at `i-1` + gap moves). -/
theorem movePrefixCount_join3_gap {i j t : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjt : j ≤ t)
    (pre : Fin (i - 1) → Bool) (gap : Fin (j - i - 1) → Bool) (suf : Fin (t - j) → Bool) :
    movePrefixCount (patJoin3 hi hij hjt pre gap suf) (j - 1)
      = patMoveCount pre + 1 + patMoveCount gap := by
  classical
  -- moves `< j-1` = moves `< i` (= pre+1) ∪ moves in `[i, j-1)` (= gap).
  unfold movePrefixCount
  have hsplit :
      (Finset.univ.filter (fun s : Fin t => (s : ℕ) < j - 1 ∧ patJoin3 hi hij hjt pre gap suf s = false))
        = (Finset.univ.filter (fun s : Fin t => (s : ℕ) < i ∧ patJoin3 hi hij hjt pre gap suf s = false))
          ∪ (Finset.univ.filter (fun s : Fin t => (i ≤ (s : ℕ) ∧ (s : ℕ) < j - 1)
              ∧ patJoin3 hi hij hjt pre gap suf s = false)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨hlt, hfalse⟩
      by_cases hci : (s : ℕ) < i
      · left; exact ⟨hci, hfalse⟩
      · right; exact ⟨⟨by omega, hlt⟩, hfalse⟩
    · rintro (⟨hlt, hfalse⟩ | ⟨⟨hge, hlt⟩, hfalse⟩)
      · exact ⟨by omega, hfalse⟩
      · exact ⟨hlt, hfalse⟩
  rw [hsplit, Finset.card_union_of_disjoint]
  · have hcuri := movePrefixCount_join3_curi hi hij hjt pre gap suf
    unfold movePrefixCount at hcuri
    rw [hcuri]
    congr 1
    -- the gap block (`[i, j-1)` moves) ≅ gap's moves.
    unfold patMoveCount
    refine Finset.card_bij'
      (i := fun (s : Fin t) hs => (⟨(s : ℕ) - i, by
          have hmem := Finset.mem_filter.mp hs; have := hmem.2.1.1; omega⟩ : Fin (j - i - 1)))
      (j := fun (s' : Fin (j - i - 1)) _ => (⟨(s' : ℕ) + i, by have := s'.isLt; omega⟩ : Fin t))
      ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_filter] at hs ⊢
      obtain ⟨_, ⟨hge, hlt⟩, hfalse⟩ := hs
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold patJoin3 at hfalse
      have h1 : ¬ ((s : ℕ) < i - 1) := by omega
      have h2 : ¬ ((s : ℕ) = i - 1) := by omega
      have h3 : ((s : ℕ) < j - 1) := hlt
      simp only [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3] at hfalse
      convert hfalse using 2
    · intro s' hs'
      rw [Finset.mem_filter] at hs' ⊢
      obtain ⟨_, hfalse⟩ := hs'
      have hlt : ((s' : ℕ)) < j - i - 1 := s'.isLt
      refine ⟨Finset.mem_univ _, ⟨by simp only; omega, by simp only; omega⟩, ?_⟩
      unfold patJoin3
      have h1 : ¬ ((s' : ℕ) + i < i - 1) := by omega
      have h2 : ¬ ((s' : ℕ) + i = i - 1) := by omega
      have h3 : ((s' : ℕ) + i < j - 1) := by omega
      simp only [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
      convert hfalse using 2
      apply Fin.ext; simp only; omega
    · intro s hs
      rw [Finset.mem_filter] at hs
      obtain ⟨_, ⟨hge, _⟩, _⟩ := hs
      apply Fin.ext; simp only; omega
    · intro s' _; apply Fin.ext; simp only; omega
  · rw [Finset.disjoint_left]
    intro s hs hs'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs hs'
    omega

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- Moves strictly before `j` in `patJoin3` is `patMoveCount pre + 1 + patMoveCount gap + 1`
(adds the forced move at `j-1`). -/
theorem movePrefixCount_join3_curj {i j t : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjt : j ≤ t)
    (pre : Fin (i - 1) → Bool) (gap : Fin (j - i - 1) → Bool) (suf : Fin (t - j) → Bool) :
    movePrefixCount (patJoin3 hi hij hjt pre gap suf) j
      = patMoveCount pre + 1 + patMoveCount gap + 1 := by
  classical
  unfold movePrefixCount
  have hsplit :
      (Finset.univ.filter (fun s : Fin t => (s : ℕ) < j ∧ patJoin3 hi hij hjt pre gap suf s = false))
        = (Finset.univ.filter (fun s : Fin t => (s : ℕ) < j - 1 ∧ patJoin3 hi hij hjt pre gap suf s = false))
          ∪ {(⟨j - 1, by omega⟩ : Fin t)} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨hlt, hfalse⟩
      by_cases heq : (s : ℕ) = j - 1
      · right; apply Fin.ext; simpa using heq
      · left; exact ⟨by omega, hfalse⟩
    · rintro (⟨hlt, hfalse⟩ | heq)
      · exact ⟨by omega, hfalse⟩
      · subst heq
        exact ⟨by simpa using (by omega : j - 1 < j), patJoin3_mid_j hi hij hjt pre gap suf⟩
  rw [hsplit, Finset.card_union_of_disjoint, Finset.card_singleton]
  · have hgap := movePrefixCount_join3_gap hi hij hjt pre gap suf
    unfold movePrefixCount at hgap
    rw [hgap]
  · rw [Finset.disjoint_singleton_right, Finset.mem_filter]
    rintro ⟨_, hlt, _⟩; simp only at hlt; omega

/-! ## (2b) The vertices of `getVertSL` for the three-segment split

The reconstructed walk for the two-position split is
`q.append (e1.append (g.append (e2.append r)))` with
`q : u → a` (len `kpre`), `e1 : a → b` (len `1`), `g : b → c` (len `kgap`),
`e2 : c → e` (len `1`), `r : e → v` (len `ksuf`). The self-looped trajectory reads
`a` at `i-1`, `b` at `i`, `c` at `j-1`, `e` at `j`. -/

omit [Fintype S] [DecidableEq S] in
/-- `getVertSL (i-1) = a` (the start of the first move-edge `e1`). -/
theorem getVertSL_join3_at_i_pred [Nonempty S] (P : PoweringData V S) {i j t : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hjt : j ≤ t)
    (pre : Fin (i - 1) → Bool) (gap : Fin (j - i - 1) → Bool) (suf : Fin (t - j) → Bool)
    {u a b c e v : V} (q : P.toGraph.Walk u a) (e1 : P.toGraph.Walk a b)
    (g : P.toGraph.Walk b c) (e2 : P.toGraph.Walk c e) (r : P.toGraph.Walk e v)
    (hq : q.length = patMoveCount pre) :
    P.getVertSL t ⟨patJoin3 hi hij hjt pre gap suf, u, v,
      q.append (e1.append (g.append (e2.append r)))⟩ (i - 1) = a := by
  unfold getVertSL
  simp only
  rw [movePrefixCount_join3_pre hi hij hjt pre gap suf, ← hq, getVert_length_append]

omit [Fintype S] [DecidableEq S] in
/-- `getVertSL i = b` (the end of the first move-edge `e1`). -/
theorem getVertSL_join3_at_i [Nonempty S] (P : PoweringData V S) {i j t : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hjt : j ≤ t)
    (pre : Fin (i - 1) → Bool) (gap : Fin (j - i - 1) → Bool) (suf : Fin (t - j) → Bool)
    {u a b c e v : V} (q : P.toGraph.Walk u a) (e1 : P.toGraph.Walk a b)
    (g : P.toGraph.Walk b c) (e2 : P.toGraph.Walk c e) (r : P.toGraph.Walk e v)
    (hq : q.length = patMoveCount pre) (he1 : e1.length = 1) :
    P.getVertSL t ⟨patJoin3 hi hij hjt pre gap suf, u, v,
      q.append (e1.append (g.append (e2.append r)))⟩ i = b := by
  unfold getVertSL
  simp only
  rw [movePrefixCount_join3_curi hi hij hjt pre gap suf]
  rw [getVert_append_prefix P q _ hq (by omega)]
  rw [show patMoveCount pre + 1 - patMoveCount pre = 1 by omega]
  rw [getVert_append_prefix P e1 _ he1 (by omega)]
  simp only [Nat.sub_self, SimpleGraph.Walk.getVert_zero]

omit [Fintype S] [DecidableEq S] in
/-- `getVertSL (j-1) = c` (the start of the second move-edge `e2`). -/
theorem getVertSL_join3_at_j_pred [Nonempty S] (P : PoweringData V S) {i j t : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hjt : j ≤ t)
    (pre : Fin (i - 1) → Bool) (gap : Fin (j - i - 1) → Bool) (suf : Fin (t - j) → Bool)
    {u a b c e v : V} (q : P.toGraph.Walk u a) (e1 : P.toGraph.Walk a b)
    (g : P.toGraph.Walk b c) (e2 : P.toGraph.Walk c e) (r : P.toGraph.Walk e v)
    (hq : q.length = patMoveCount pre) (he1 : e1.length = 1)
    (hg : g.length = patMoveCount gap) :
    P.getVertSL t ⟨patJoin3 hi hij hjt pre gap suf, u, v,
      q.append (e1.append (g.append (e2.append r)))⟩ (j - 1) = c := by
  unfold getVertSL
  simp only
  rw [movePrefixCount_join3_gap hi hij hjt pre gap suf]
  rw [getVert_append_prefix P q _ hq (by omega)]
  rw [show patMoveCount pre + 1 + patMoveCount gap - patMoveCount pre
        = 1 + patMoveCount gap by omega]
  rw [getVert_append_prefix P e1 _ he1 (by omega)]
  rw [show 1 + patMoveCount gap - 1 = patMoveCount gap by omega]
  rw [← hg, getVert_length_append]

omit [Fintype S] [DecidableEq S] in
/-- `getVertSL j = e` (the end of the second move-edge `e2`). -/
theorem getVertSL_join3_at_j [Nonempty S] (P : PoweringData V S) {i j t : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hjt : j ≤ t)
    (pre : Fin (i - 1) → Bool) (gap : Fin (j - i - 1) → Bool) (suf : Fin (t - j) → Bool)
    {u a b c e v : V} (q : P.toGraph.Walk u a) (e1 : P.toGraph.Walk a b)
    (g : P.toGraph.Walk b c) (e2 : P.toGraph.Walk c e) (r : P.toGraph.Walk e v)
    (hq : q.length = patMoveCount pre) (he1 : e1.length = 1)
    (hg : g.length = patMoveCount gap) (he2 : e2.length = 1) :
    P.getVertSL t ⟨patJoin3 hi hij hjt pre gap suf, u, v,
      q.append (e1.append (g.append (e2.append r)))⟩ j = e := by
  unfold getVertSL
  simp only
  rw [movePrefixCount_join3_curj hi hij hjt pre gap suf]
  rw [getVert_append_prefix P q _ hq (by omega)]
  rw [show patMoveCount pre + 1 + patMoveCount gap + 1 - patMoveCount pre
        = 1 + patMoveCount gap + 1 by omega]
  rw [getVert_append_prefix P e1 _ he1 (by omega)]
  rw [show 1 + patMoveCount gap + 1 - 1 = patMoveCount gap + 1 by omega]
  rw [getVert_append_prefix P g _ hg (by omega)]
  rw [show patMoveCount gap + 1 - patMoveCount gap = 1 by omega]
  rw [getVert_append_prefix P e2 _ he2 (by omega)]
  simp only [Nat.sub_self, SimpleGraph.Walk.getVert_zero]

/-! ## (2c) The two-position pattern-sum split -/

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- **Two-position pattern-sum split.**  Summing a statistic `g` over patterns, gated by
"move at `i-1` AND move at `j-1`", equals summing `g (patJoin3 pre gap suf)` over all
prefix/gap/suffix patterns. -/
theorem sum_pat_move_at_two {M : Type*} [AddCommMonoid M] {i j t : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hjt : j ≤ t) (g : (Fin t → Bool) → M) :
    (∑ pat : Fin t → Bool,
        if pat ⟨i - 1, by omega⟩ = false ∧ pat ⟨j - 1, by omega⟩ = false then g pat else 0)
      = ∑ pre : Fin (i - 1) → Bool, ∑ gap : Fin (j - i - 1) → Bool,
          ∑ suf : Fin (t - j) → Bool, g (patJoin3 hi hij hjt pre gap suf) := by
  classical
  rw [← Finset.sum_filter]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Finset.sum_nbij'
    (i := fun pat => ((patPre3 hi (le_of_lt (lt_of_lt_of_le hij hjt)) pat,
      patGap3 hij hjt pat), patSuf3 hjt pat))
    (j := fun pgs => patJoin3 hi hij hjt pgs.1.1 pgs.1.2 pgs.2)
    ?_ ?_ ?_ ?_ ?_
  · intro pat _; simp only [Finset.mem_univ]
  · intro pgs _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    exact ⟨patJoin3_mid_i hi hij hjt _ _ _, patJoin3_mid_j hi hij hjt _ _ _⟩
  · intro pat hpat
    rw [Finset.mem_filter] at hpat
    exact patJoin3_patPre_patGap_patSuf hi hij hjt pat hpat.2.1 hpat.2.2
  · intro pgs _
    obtain ⟨⟨pre, gap⟩, suf⟩ := pgs
    rw [Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨patJoin3_pre hi hij hjt pre gap suf, patJoin3_gap hi hij hjt pre gap suf⟩,
      patJoin3_suf hi hij hjt pre gap suf⟩
  · intro pat hpat
    rw [Finset.mem_filter] at hpat
    rw [patJoin3_patPre_patGap_patSuf hi hij hjt pat hpat.2.1 hpat.2.2]

/-! ## (2d) The two-position self-looped split -/

omit [Fintype S] [DecidableEq S] in
/-- **The self-looped split at two move steps** (Dinur Eq (11)). For any statistic `f`,
the sum over self-looped `t`-walks that *move at both step `i` and step `j`*
(`1 ≤ i < j ≤ t`) decomposes as a product of a prefix
(pattern `pre`, walk `q : u → a`), a first move-edge `e1 : a → b`, a gap (pattern `gap`,
walk `g : b → c`), a second move-edge `e2 : c → e`, and a suffix (pattern `suf`,
walk `r : e → v`), evaluated on the reconstructed walk
`⟨patJoin3 pre gap suf, u, v, q.append (e1.append (g.append (e2.append r)))⟩`.

The two-position analogue of `selfLoop_sum_split_at_i`; built from `sum_selfLoopWalkSpace`,
the three-segment pattern split/join (`patJoin3` round-trips, `patMoveCount_join3`), and
three applications of `sum_walk_eq_sum_split`. -/
theorem selfLoop_sum_split_at_two {M : Type*} [AddCommMonoid M]
    (P : PoweringData V S) (t i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hjt : j ≤ t)
    (f : SelfLoopWalkIndex P t → M) :
    (∑ w ∈ P.selfLoopWalkSpace t,
        if w.pat ⟨i - 1, by omega⟩ = false ∧ w.pat ⟨j - 1, by omega⟩ = false then f w else 0)
      = ∑ pre : Fin (i - 1) → Bool, ∑ gap : Fin (j - i - 1) → Bool,
          ∑ suf : Fin (t - j) → Bool,
            ∑ u : V, ∑ a : V,
              ∑ q ∈ P.toGraph.finsetWalkLength (patMoveCount pre) u a,
                ∑ b : V, ∑ e1 ∈ P.toGraph.finsetWalkLength 1 a b,
                  ∑ c : V, ∑ g ∈ P.toGraph.finsetWalkLength (patMoveCount gap) b c,
                    ∑ e : V, ∑ e2 ∈ P.toGraph.finsetWalkLength 1 c e,
                      ∑ v : V, ∑ r ∈ P.toGraph.finsetWalkLength (patMoveCount suf) e v,
                        f ⟨patJoin3 hi hij hjt pre gap suf, u, v,
                          q.append (e1.append (g.append (e2.append r)))⟩ := by
  classical
  rw [P.sum_selfLoopWalkSpace]
  -- Step A: reindex the gated `∑ pat` into `∑ pre ∑ gap ∑ suf`.
  rw [show (∑ pat : Fin t → Bool, ∑ u : V, ∑ v : V,
        ∑ moves ∈ P.toGraph.finsetWalkLength (patMoveCount pat) u v,
          (if pat ⟨i - 1, by omega⟩ = false ∧ pat ⟨j - 1, by omega⟩ = false then
            f ⟨pat, u, v, moves⟩ else 0))
      = ∑ pre : Fin (i - 1) → Bool, ∑ gap : Fin (j - i - 1) → Bool,
          ∑ suf : Fin (t - j) → Bool, ∑ u : V, ∑ v : V,
            ∑ moves ∈ P.toGraph.finsetWalkLength
              (patMoveCount (patJoin3 hi hij hjt pre gap suf)) u v,
              f ⟨patJoin3 hi hij hjt pre gap suf, u, v, moves⟩ from ?_]
  · -- Step B: per `(pre, gap, suf)`, rewrite the move-count and apply three walk splits.
    refine Finset.sum_congr rfl fun pre _ => Finset.sum_congr rfl fun gap _ =>
      Finset.sum_congr rfl fun suf _ => ?_
    rw [patMoveCount_join3 hi hij hjt pre gap suf]
    set kpre := patMoveCount pre
    set kgap := patMoveCount gap
    set ksuf := patMoveCount suf
    set PJ := patJoin3 hi hij hjt pre gap suf
    -- First split: kpre + (1 + kgap + 1 + ksuf).
    have hsplit1 : ∀ u v : V,
        (∑ moves ∈ P.toGraph.finsetWalkLength (kpre + 1 + kgap + 1 + ksuf) u v,
          f ⟨PJ, u, v, moves⟩)
        = ∑ a : V, ∑ q ∈ P.toGraph.finsetWalkLength kpre u a,
            ∑ rest1 ∈ P.toGraph.finsetWalkLength (1 + kgap + 1 + ksuf) a v,
              f ⟨PJ, u, v, q.append rest1⟩ := by
      intro u v
      rw [show kpre + 1 + kgap + 1 + ksuf = kpre + (1 + kgap + 1 + ksuf) by ring]
      exact sum_walk_eq_sum_split P.toGraph kpre (1 + kgap + 1 + ksuf) u v _
    rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => hsplit1 u v))]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    -- Split the remaining walk at `b`, then at `c`, then at `e`, moving `∑ v` inward each time.
    rw [show (1 + kgap + 1 + ksuf) = 1 + (kgap + 1 + ksuf) by ring]
    rw [Finset.sum_congr rfl (fun v _ =>
      sum_walk_eq_sum_split P.toGraph 1 (kgap + 1 + ksuf) a v
        (fun rest1 => f ⟨PJ, u, v, q.append rest1⟩))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e1 _ => ?_
    rw [show (kgap + 1 + ksuf) = kgap + (1 + ksuf) by ring]
    rw [Finset.sum_congr rfl (fun v _ =>
      sum_walk_eq_sum_split P.toGraph kgap (1 + ksuf) b v
        (fun rest2 => f ⟨PJ, u, v, q.append (e1.append rest2)⟩))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_congr rfl (fun v _ =>
      sum_walk_eq_sum_split P.toGraph 1 ksuf c v
        (fun rest3 => f ⟨PJ, u, v, q.append (e1.append (g.append rest3))⟩))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]
  · -- Step A proof: reindex by (patPre3, patGap3, patSuf3) ↔ patJoin3.
    rw [← sum_pat_move_at_two hi hij hjt (fun pat => ∑ u : V, ∑ v : V,
      ∑ moves ∈ P.toGraph.finsetWalkLength (patMoveCount pat) u v,
        f ⟨pat, u, v, moves⟩)]
    refine Finset.sum_congr rfl fun pat _ => ?_
    by_cases hc : pat ⟨i - 1, by omega⟩ = false ∧ pat ⟨j - 1, by omega⟩ = false
    · simp only [ite_eq_left hc]
    · simp only [ite_eq_right hc, Finset.sum_const_zero]
