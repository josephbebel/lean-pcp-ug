import UniqueGames.DKKMS.TheoremB.RationalWeights
import UniqueGames.DKKMS.EncodedGapReduction
import UniqueGames.DKKMS.Weighted.UnaryVectorReader

/-!
# Presenting a rationally weighted game as a `MultWeightedGame`

Theorem B (the polynomial-time form of the Unique Games corollary of
Dinur–Khot–Kindler–Minzer–Safra (DKKMS), see `UniqueGames.DKKMS.TheoremB.Interface`) is stated
over finitely presented games `MultWeightedGame`, whose weights are multiplicities over their
total.  `UniqueGames.DKKMS.TheoremB.Interface` shows that the image of
`MultWeightedGame.toWeighted` is a proper subclass of `WeightedBundledGame`
(`no_multWeightedGame_irrationalWeightGame`), so rational weights are necessary;
`UniqueGames.DKKMS.TheoremB.RationalWeights` shows that the games of the DKKMS reduction have
them.  This file shows what is sufficient, and determines the total multiplicity, the quantity
that the unary numerals of `multWeightedGameEncoding` make expensive.

## Which games are presentable

For `G : WeightedBundledGame`, two conditions suffice:

* `AllWeightsRat G`: every weight is rational;
* `G.game.edges = Finset.univ`: the edge set is the whole index.

`present` builds the `MultWeightedGame`, and `toWeighted_present` proves `Q.toWeighted = G` as an
equality of structures, so every property of `G` transfers.  `mem_range_toWeighted_iff` makes this
an iff: the image of `toWeighted` is exactly the rationally weighted games with a full edge index.
The constraint table transfers by `decide` (§4), and a common denominator exists because the edge
index is finite (§2).

The condition `edges = univ` is a normalization: `saturate` (§7) replaces a sparse edge set by
`univ` when the missing indices carry weight `0`, and `value_saturate` shows that the value of
every assignment is unchanged.  `foldedGame_weight_eq_zero_of_not_mem` proves the weight-`0`
condition for `UniqueGames.DKKMS.ThreeLin.foldedGame`, whose edge set `validGoodEdges` is a filter
of `univ`.

Only the first step of the reduction has a sparse edge set.  As
`UniqueGames.DKKMS.TheoremB.SaturableChain` shows, `WeightedTwoToOneSquare.squareGame` absorbs the
source edge set into the edge type and sets `edges := Finset.univ`, and every later step keeps
this (`splitGame`, `addPerfectMass`, `reindexVertices`, and the three fallback games).  So the
emitted games satisfy `edges = univ` by construction.

`saturate` does not preserve `IsDTo1` automatically: with `edges = univ` that predicate also
quantifies over the added indices, so the constraint condition must hold there.  `isDTo1_saturate`
takes the constraint condition at every index as its hypothesis, and the hypothesis can fail:
`SaturableChain.saturate_not_isDTo1` is a Unique Game whose saturation is `IsDTo1 d` for no `d`,
because the inherited constraint at an added index is the empty relation.  For the reduction there
are no added indices (`convertedBundled_mem_edges`), and `SaturableChain.saturateDTo1` defines the
padding constraint instead of inheriting it.

## The total multiplicity (§5, §6)

`UniqueGames.DKKMS.TheoremB.sum_mult_le_of_gapReducesPoly` shows that a reduction of the shape of
Theorem B must output games of polynomially bounded total multiplicity, since
`multWeightedGameEncoding` writes `mult` in unary.  The total multiplicity of a presentation of `G`
is a common denominator of the weights of `G`, and its minimum over all presentations is the lcm of
their denominators:

* `sum_mult_present`: the presentation built from a common denominator `D` has `∑ mult = D`
  exactly, because the weights sum to `1`;
* `lcm_den_dvd_sum_mult`: for any `Q : MultWeightedGame`, the denominator of every weight of
  `Q.toWeighted` divides `∑ Q.mult`, hence so does their lcm, and `lcm ≤ ∑ Q.mult`
  (`lcm_den_le_sum_mult`);
* `exists_present_sum_mult_eq_lcm`: every `Q` has a presentation of the same weighted game whose
  total multiplicity is exactly the lcm.

The lower bound is stated for `Q`'s own weight vector, indexed by `Fin Q.nE`.  Since
`Q.toWeighted = G` forces `Q.nE = G.nE` and identifies the weights, this is the same quantity as
for `G`; `exists_rat_weights` provides the rational vector.

`lcm_den_le_of_gapReducesPoly` (§8) is the resulting necessary condition: the lcm of the weight
denominators of an emitted game must be polynomially bounded in the source length.  This file
gives the presentation of least total multiplicity, not an algorithm computing it;
`RoundedChain.exists_presentsChain_encodeLength` bounds the output length for the rounded
reduction.  The total multiplicity is also at least the number of edges of positive weight
(`card_pos_weight_le_sum_mult`).
-/

noncomputable section

namespace UniqueGames.DKKMS

open scoped BigOperators

namespace MultPresentation

/-! ## §1  Naming the rational behind a rational real -/

/-- The rational whose real image is `x`, for `x ∈ ratReals`, chosen by `Classical.choose`;
`ratOf_cast` is the property used. -/
def ratOf {x : ℝ} (hx : x ∈ ratReals) : ℚ := Classical.choose (mem_ratReals.1 hx)

@[simp] theorem ratOf_cast {x : ℝ} (hx : x ∈ ratReals) : ((ratOf hx : ℚ) : ℝ) = x :=
  Classical.choose_spec (mem_ratReals.1 hx)

theorem ratOf_nonneg {x : ℝ} (hx : x ∈ ratReals) (h : 0 ≤ x) : 0 ≤ ratOf hx := by
  have hc : ((ratOf hx : ℚ) : ℝ) = x := ratOf_cast hx
  have : (0 : ℝ) ≤ ((ratOf hx : ℚ) : ℝ) := by rw [hc]; exact h
  exact_mod_cast this

/-! ## §2  A common denominator

Scaling a nonnegative rational by a multiple of its denominator gives a natural number.  Over the
finite edge index this yields a common denominator for all the weights at once. -/

/-- `D * q` as a natural number, equal to it when `0 ≤ q` and `q.den ∣ D` (`scaleNat_cast`). -/
def scaleNat (q : ℚ) (D : ℕ) : ℕ := (D / q.den) * q.num.toNat

theorem scaleNat_cast {q : ℚ} (hq : 0 ≤ q) {D : ℕ} (hdvd : q.den ∣ D) :
    ((scaleNat q D : ℕ) : ℚ) = (D : ℚ) * q := by
  obtain ⟨k, hk⟩ := hdvd
  have hnum : ((q.num.toNat : ℤ) : ℚ) = (q.num : ℚ) := by
    rw [Int.toNat_of_nonneg (Rat.num_nonneg.2 hq)]
  have hdiv : D / q.den = k := by
    rw [hk, Nat.mul_div_cancel_left _ q.den_pos]
  have hden : (q.den : ℚ) * q = (q.num : ℚ) := Rat.den_mul_eq_num q
  rw [scaleNat, hdiv, hk]
  push_cast
  push_cast at hnum
  rw [hnum]
  rw [show ((q.den : ℚ) * (k : ℚ)) * q = (k : ℚ) * ((q.den : ℚ) * q) by ring, hden]

/-- A common denominator of the weights of `G`: a positive natural `den` such that
`den * weight e` is a natural number `mult e` at every edge index.  `CommonDen.lcm` constructs one
for every game with nonnegative rational weights. -/
structure CommonDen (G : WeightedBundledGame) where
  /-- The common denominator. -/
  den : ℕ
  /-- It is positive. -/
  den_pos : 0 < den
  /-- The scaled weights. -/
  mult : Fin G.nE → ℕ
  /-- `mult e = den * weight e`. -/
  mult_spec : ∀ e, (mult e : ℝ) = (den : ℝ) * G.game.weight e

/-- Any positive common multiple of the weights' denominators is a common denominator. -/
def CommonDen.ofDvd (G : WeightedBundledGame) (hrat : AllWeightsRat G)
    (hnn : ∀ e, 0 ≤ G.game.weight e) (D : ℕ) (hD : 0 < D)
    (hdvd : ∀ e, (ratOf (hrat e)).den ∣ D) : CommonDen G where
  den := D
  den_pos := hD
  mult e := scaleNat (ratOf (hrat e)) D
  mult_spec e := by
    have hq : ((scaleNat (ratOf (hrat e)) D : ℕ) : ℚ) = (D : ℚ) * ratOf (hrat e) :=
      scaleNat_cast (ratOf_nonneg (hrat e) (hnn e)) (hdvd e)
    have hr := congrArg (fun x : ℚ => (x : ℝ)) hq
    push_cast at hr
    rw [ratOf_cast] at hr
    exact hr

/-- The lcm of the denominators of the weights.  By §5 and §6 it is the least total multiplicity
of a presentation. -/
def lcmDen (G : WeightedBundledGame) (hrat : AllWeightsRat G) : ℕ :=
  Finset.univ.lcm fun e => (ratOf (hrat e)).den

theorem den_dvd_lcmDen (G : WeightedBundledGame) (hrat : AllWeightsRat G) (e : Fin G.nE) :
    (ratOf (hrat e)).den ∣ lcmDen G hrat :=
  Finset.dvd_lcm (Finset.mem_univ e)

theorem lcmDen_pos (G : WeightedBundledGame) (hrat : AllWeightsRat G) : 0 < lcmDen G hrat := by
  rw [Nat.pos_iff_ne_zero]
  intro h
  obtain ⟨e, _, he⟩ := Finset.lcm_eq_zero_iff.1 h
  exact absurd he (ratOf (hrat e)).den_pos.ne'

/-- The common denominator given by the lcm of the weights' denominators. -/
def CommonDen.lcm (G : WeightedBundledGame) (hrat : AllWeightsRat G)
    (hnn : ∀ e, 0 ≤ G.game.weight e) : CommonDen G :=
  CommonDen.ofDvd G hrat hnn (lcmDen G hrat) (lcmDen_pos G hrat) (den_dvd_lcmDen G hrat)

@[simp] theorem CommonDen.lcm_den (G : WeightedBundledGame) (hrat : AllWeightsRat G)
    (hnn : ∀ e, 0 ≤ G.game.weight e) : (CommonDen.lcm G hrat hnn).den = lcmDen G hrat := rfl

/-! ## §3  Two extensionality lemmas

The `accepts` field of `WeightedGame` has a type depending on `left` and `right`, so equality of
two games is not a plain `mk.injEq`.  For the constant alphabet families of `WeightedBundledGame`
the dependency is inessential and the following lemmas suffice. -/

theorem weightedGame_ext {nA nB sA sB nE : ℕ}
    {g h : WeightedGame (Fin nA) (Fin nB) (Fin nE) (fun _ => Fin sA) (fun _ => Fin sB)} :
    g.edges = h.edges → g.weight = h.weight → g.left = h.left → g.right = h.right →
      (∀ (e : Fin nE) (σ : Fin sA) (σ' : Fin sB), g.accepts e σ σ' = h.accepts e σ σ') →
      g = h := by
  obtain ⟨e₁, w₁, l₁, r₁, a₁, hn₁, ht₁⟩ := g
  obtain ⟨e₂, w₂, l₂, r₂, a₂, hn₂, ht₂⟩ := h
  intro he hw hl hr ha
  simp only at he hw hl hr ha
  subst he; subst hw; subst hl; subst hr
  have hacc : a₁ = a₂ := by
    funext e σ σ'
    exact ha e σ σ'
  subst hacc
  rfl

theorem weightedBundledGame_ext {G : WeightedBundledGame}
    {g : WeightedGame (Fin G.nA) (Fin G.nB) (Fin G.nE) (fun _ => Fin G.sA) (fun _ => Fin G.sB)}
    (h : g = G.game) :
    (⟨G.nA, G.nB, G.sA, G.sB, G.nE, g⟩ : WeightedBundledGame) = G :=
  congrArg (fun g' => WeightedBundledGame.mk G.nA G.nB G.sA G.sB G.nE g') h

/-! ## §4  The presentation

`present` takes the endpoint tables to be the underlying naturals of the `Fin`-valued endpoints,
the multiplicities from the common denominator, and the constraint table to be `decide` of the
`Prop`-valued constraint (classically decidable). -/

theorem sum_weight_univ (G : WeightedBundledGame) (hed : G.game.edges = Finset.univ) :
    ∑ e : Fin G.nE, G.game.weight e = 1 := by
  rw [← hed]
  exact G.game.weight_total

theorem sum_mult_eq_den {G : WeightedBundledGame} (hed : G.game.edges = Finset.univ)
    (c : CommonDen G) : ∑ e, c.mult e = c.den := by
  have h : ((∑ e, c.mult e : ℕ) : ℝ) = (c.den : ℝ) := by
    push_cast
    rw [Finset.sum_congr rfl fun e (_ : e ∈ Finset.univ) => c.mult_spec e, ← Finset.mul_sum,
      sum_weight_univ G hed, mul_one]
  exact_mod_cast h

open Classical in
/-- The `MultWeightedGame` with the vertices, alphabets, endpoints and constraints of `G` and
multiplicities `c.mult` from a common denominator `c`. -/
def present (G : WeightedBundledGame) (hed : G.game.edges = Finset.univ) (c : CommonDen G) :
    MultWeightedGame where
  nA := G.nA
  nB := G.nB
  sA := G.sA
  sB := G.sB
  nE := G.nE
  leftIdx e := (G.game.left e : ℕ)
  rightIdx e := (G.game.right e : ℕ)
  mult := c.mult
  acc e σ σ' := decide (G.game.accepts e σ σ')
  leftIdx_lt e := (G.game.left e).isLt
  rightIdx_lt e := (G.game.right e).isLt
  total_pos := by rw [sum_mult_eq_den hed c]; exact c.den_pos

@[simp] theorem sum_mult_present (G : WeightedBundledGame) (hed : G.game.edges = Finset.univ)
    (c : CommonDen G) : ∑ e, (present G hed c).mult e = c.den := sum_mult_eq_den hed c

/-- `present` is a right inverse of `MultWeightedGame.toWeighted`:
`(present G hed c).toWeighted = G` as structures, so every property of `G` (`Yes`, `No`,
`IsUniqueGame`, `IsDTo1`, `AlmostPerfect`) transfers. -/
theorem toWeighted_present (G : WeightedBundledGame) (hed : G.game.edges = Finset.univ)
    (c : CommonDen G) : (present G hed c).toWeighted = G := by
  refine weightedBundledGame_ext (weightedGame_ext ?_ ?_ rfl rfl ?_)
  · exact hed.symm
  · funext e
    show (c.mult e : ℝ) / ((∑ e', c.mult e' : ℕ) : ℝ) = G.game.weight e
    rw [sum_mult_eq_den hed c, c.mult_spec e]
    have hd : ((c.den : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 c.den_pos.ne'
    field_simp
  · intro e σ σ'
    exact decide_eq_true_eq

/-- **Rational weights and a full edge index suffice.**  A weighted game whose weights are all
rational and whose edge set is the whole index is `Q.toWeighted` for some `Q : MultWeightedGame`.
With `UniqueGames.DKKMS.TheoremB.no_multWeightedGame_irrationalWeightGame`, which shows that
rationality is necessary, this determines the image of `MultWeightedGame.toWeighted`. -/
theorem exists_present_of_allWeightsRat (G : WeightedBundledGame)
    (hed : G.game.edges = Finset.univ) (hrat : AllWeightsRat G) :
    ∃ Q : MultWeightedGame, Q.toWeighted = G := by
  have hnn : ∀ e, 0 ≤ G.game.weight e := fun e =>
    G.game.weight_nonneg e (by rw [hed]; exact Finset.mem_univ e)
  exact ⟨present G hed (CommonDen.lcm G hrat hnn), toWeighted_present _ _ _⟩

/-- The image of `MultWeightedGame.toWeighted` is exactly the rationally weighted games with a full
edge index.  The forward direction holds because `toWeighted` produces `edges = univ` and weights
`mult e / ∑ mult`; the backward direction is `exists_present_of_allWeightsRat`. -/
theorem mem_range_toWeighted_iff (G : WeightedBundledGame) :
    (∃ Q : MultWeightedGame, Q.toWeighted = G)
      ↔ G.game.edges = Finset.univ ∧ AllWeightsRat G := by
  constructor
  · rintro ⟨Q, rfl⟩
    refine ⟨rfl, fun e => ?_⟩
    show ((Q.mult e : ℝ) / ((∑ e', Q.mult e' : ℕ) : ℝ)) ∈ ratReals
    exact Subfield.div_mem _ (natCast_mem_ratReals _) (natCast_mem_ratReals _)
  · rintro ⟨hed, hrat⟩
    exact exists_present_of_allWeightsRat G hed hrat

/-! ## §5  The total multiplicity is a common denominator

`sum_mult_present` says that the presentation built from `D` has total multiplicity `D`.  This
section proves the converse: the total multiplicity of any presentation is a common denominator,
so the lcm of the denominators is a lower bound; §6 shows it is attained. -/

theorem allWeightsRat_toWeighted (Q : MultWeightedGame) : AllWeightsRat Q.toWeighted := fun e => by
  show ((Q.mult e : ℝ) / ((∑ e', Q.mult e' : ℕ) : ℝ)) ∈ ratReals
  exact Subfield.div_mem _ (natCast_mem_ratReals _) (natCast_mem_ratReals _)

/-- Every `Q : MultWeightedGame` has a rational weight vector, the input of the lemmas below. -/
theorem exists_rat_weights (Q : MultWeightedGame) :
    ∃ r : Fin Q.nE → ℚ, ∀ e, ((r e : ℚ) : ℝ) = Q.toWeighted.game.weight e :=
  ⟨fun e => ratOf (allWeightsRat_toWeighted Q e), fun _ => ratOf_cast _⟩

theorem den_dvd_sum_mult (Q : MultWeightedGame) (e : Fin Q.nE) {r : ℚ}
    (hr : (r : ℝ) = Q.toWeighted.game.weight e) : r.den ∣ ∑ e', Q.mult e' := by
  have hw : Q.toWeighted.game.weight e
      = (Q.mult e : ℝ) / ((∑ e', Q.mult e' : ℕ) : ℝ) := rfl
  have hcast : ((r : ℚ) : ℝ)
      = ((((Q.mult e : ℤ) : ℚ) / (((∑ e', Q.mult e' : ℕ) : ℤ) : ℚ) : ℚ) : ℝ) := by
    rw [hr, hw]
    push_cast
    ring
  have hq : r = ((Q.mult e : ℤ) : ℚ) / (((∑ e', Q.mult e' : ℕ) : ℤ) : ℚ) := by
    exact_mod_cast hcast
  have hdvd := Rat.den_dvd (Q.mult e : ℤ) ((∑ e', Q.mult e' : ℕ) : ℤ)
  rw [Rat.divInt_eq_div, ← hq] at hdvd
  exact_mod_cast hdvd

/-- The total multiplicity of every presentation is a multiple of the lcm of the denominators of its
weights. -/
theorem lcm_den_dvd_sum_mult (Q : MultWeightedGame) (r : Fin Q.nE → ℚ)
    (hr : ∀ e, ((r e : ℚ) : ℝ) = Q.toWeighted.game.weight e) :
    (Finset.univ.lcm fun e => (r e).den) ∣ ∑ e', Q.mult e' :=
  Finset.lcm_dvd fun e _ => den_dvd_sum_mult Q e (hr e)

/-- The lcm of the denominators of the weights is at most the total multiplicity, and so, by
`UniqueGames.DKKMS.TheoremB.sum_mult_le_of_gapReducesPoly`, bounds the length of the unary
encoding from below. -/
theorem lcm_den_le_sum_mult (Q : MultWeightedGame) (r : Fin Q.nE → ℚ)
    (hr : ∀ e, ((r e : ℚ) : ℝ) = Q.toWeighted.game.weight e) :
    (Finset.univ.lcm fun e => (r e).den) ≤ ∑ e', Q.mult e' :=
  Nat.le_of_dvd Q.total_pos (lcm_den_dvd_sum_mult Q r hr)

/-- The total multiplicity is at least the number of edges of positive multiplicity, since each such
edge has multiplicity at least `1`. -/
theorem card_pos_weight_le_sum_mult (Q : MultWeightedGame) :
    (Finset.univ.filter fun e => 0 < Q.mult e).card ≤ ∑ e', Q.mult e' := by
  classical
  calc (Finset.univ.filter fun e => 0 < Q.mult e).card
      = ∑ _e ∈ Finset.univ.filter fun e => 0 < Q.mult e, 1 := by
        rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ e ∈ Finset.univ.filter fun e => 0 < Q.mult e, Q.mult e :=
        Finset.sum_le_sum fun e he => (Finset.mem_filter.1 he).2
    _ ≤ ∑ e', Q.mult e' :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-! ## §6  The minimum is attained

The minimal total multiplicity of a presentation of a given weighted game is exactly the lcm of
the denominators of its weights. -/

/-- The lower bound of §5 is attained: every `Q : MultWeightedGame` has a presentation `Q'` of the
same weighted game whose total multiplicity is exactly the lcm of the weights' denominators. -/
theorem exists_present_sum_mult_eq_lcm (Q : MultWeightedGame) (r : Fin Q.nE → ℚ)
    (hr : ∀ e, ((r e : ℚ) : ℝ) = Q.toWeighted.game.weight e) :
    ∃ Q' : MultWeightedGame, Q'.toWeighted = Q.toWeighted ∧
      ∑ e, Q'.mult e = Finset.univ.lcm fun e => (r e).den := by
  classical
  set G := Q.toWeighted with hG
  have hed : G.game.edges = Finset.univ := rfl
  have hrat : AllWeightsRat G := allWeightsRat_toWeighted Q
  have hnn : ∀ e, 0 ≤ G.game.weight e := fun e =>
    G.game.weight_nonneg e (by rw [hed]; exact Finset.mem_univ e)
  -- the two lcms agree, because the rationals agree
  have hden : ∀ e : Fin G.nE, (ratOf (hrat e)).den = (r e).den := by
    intro e
    have : ratOf (hrat e) = r e := by
      have h1 : ((ratOf (hrat e) : ℚ) : ℝ) = G.game.weight e := ratOf_cast _
      have h2 : ((r e : ℚ) : ℝ) = G.game.weight e := hr e
      exact_mod_cast h1.trans h2.symm
    rw [this]
  refine ⟨present G hed (CommonDen.lcm G hrat hnn), toWeighted_present _ _ _, ?_⟩
  rw [sum_mult_present, CommonDen.lcm_den, lcmDen]
  exact Finset.fold_congr fun e _ => hden e

/-! ## §7  Sparse edge sets

`MultWeightedGame` has no `Finset` of present edges, so `toWeighted` always produces
`edges = univ`.  A weighted game whose missing indices carry weight `0`, such as
`UniqueGames.DKKMS.ThreeLin.foldedGame` (the indices it omits have `edgeWeight = 0`), can include
them at multiplicity `0`.  `saturate` does this, and `value_saturate` shows that values are
unchanged.

The `IsDTo1` predicate ranges over `edges`, so on the saturated game it also ranges over the added
indices; `isDTo1_saturate` takes the constraint condition there as a hypothesis. -/

/-- The same game with every index declared an edge, for nonnegative weights that vanish off the
edge set. -/
def saturate (G : WeightedBundledGame) (hnn : ∀ e, 0 ≤ G.game.weight e)
    (hz : ∀ e, e ∉ G.game.edges → G.game.weight e = 0) : WeightedBundledGame where
  nA := G.nA
  nB := G.nB
  sA := G.sA
  sB := G.sB
  nE := G.nE
  game :=
    { edges := Finset.univ
      weight := G.game.weight
      left := G.game.left
      right := G.game.right
      accepts := G.game.accepts
      weight_nonneg := fun e _ => hnn e
      weight_total := by
        rw [← G.game.weight_total]
        exact (Finset.sum_subset (Finset.subset_univ _) fun e _ he => hz e he).symm }

@[simp] theorem saturate_edges (G : WeightedBundledGame) (hnn : ∀ e, 0 ≤ G.game.weight e)
    (hz : ∀ e, e ∉ G.game.edges → G.game.weight e = 0) :
    (saturate G hnn hz).game.edges = Finset.univ := rfl

@[simp] theorem saturate_weight (G : WeightedBundledGame) (hnn : ∀ e, 0 ≤ G.game.weight e)
    (hz : ∀ e, e ∉ G.game.edges → G.game.weight e = 0) :
    (saturate G hnn hz).game.weight = G.game.weight := rfl

/-- An assignment of the saturated game is an assignment of the original: the vertex sets and the
alphabets are untouched. -/
def satAssign {G : WeightedBundledGame} {hnn : ∀ e, 0 ≤ G.game.weight e}
    {hz : ∀ e, e ∉ G.game.edges → G.game.weight e = 0} (c : G.game.Assignment) :
    (saturate G hnn hz).game.Assignment where
  labelA := c.labelA
  labelB := c.labelB

/-- Including the weight-`0` indices does not change values: every assignment has the same value
in `saturate G` as in `G`. -/
theorem value_saturate (G : WeightedBundledGame) (hnn : ∀ e, 0 ≤ G.game.weight e)
    (hz : ∀ e, e ∉ G.game.edges → G.game.weight e = 0) (c : G.game.Assignment) :
    (saturate G hnn hz).game.value (satAssign c) = G.game.value c := by
  classical
  show wexp Finset.univ G.game.weight
      (fun e => if (saturate G hnn hz).game.Satisfies (satAssign c) e then (1 : ℝ) else 0)
    = wexp G.game.edges G.game.weight (fun e => if G.game.Satisfies c e then (1 : ℝ) else 0)
  rw [wexp, wexp]
  refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_).symm
  rw [hz e he, zero_mul]

theorem yes_saturate {G : WeightedBundledGame} {hnn : ∀ e, 0 ≤ G.game.weight e}
    {hz : ∀ e, e ∉ G.game.edges → G.game.weight e = 0} {t : ℝ} (h : G.Yes t) :
    (saturate G hnn hz).Yes t := by
  obtain ⟨c, hc⟩ := h
  exact ⟨satAssign c, by rw [value_saturate]; exact hc⟩

theorem no_saturate {G : WeightedBundledGame} {hnn : ∀ e, 0 ≤ G.game.weight e}
    {hz : ∀ e, e ∉ G.game.edges → G.game.weight e = 0} {t : ℝ} (h : G.No t) :
    (saturate G hnn hz).No t := by
  intro c
  have : (saturate G hnn hz).game.value c
      = G.game.value ⟨c.labelA, c.labelB⟩ := value_saturate G hnn hz ⟨c.labelA, c.labelB⟩
  rw [this]
  exact h _

/-- `saturate G` is `d`-to-`1` if at every index `e` of `G`, edge or not, the constraint is the
graph of a function `f` all of whose fibres have `d` elements.  The condition at the non-edges
does not follow from `G.IsDTo1 d`. -/
theorem isDTo1_saturate {G : WeightedBundledGame} {hnn : ∀ e, 0 ≤ G.game.weight e}
    {hz : ∀ e, e ∉ G.game.edges → G.game.weight e = 0} {d : ℕ}
    (h : ∀ e : Fin G.nE, ∃ f : Fin G.sA → Fin G.sB,
      (∀ σ σ', G.game.accepts e σ σ' ↔ f σ = σ') ∧
        ∀ σ' : Fin G.sB, Nat.card {σ : Fin G.sA // f σ = σ'} = d) :
    (saturate G hnn hz).IsDTo1 d := fun e _ => h e

/-! ## §8  The consequence for a reduction of the shape of Theorem B

Since multiplicities are written in unary, the lcm of the weight denominators of the emitted games
is bounded by the polynomial output length. -/

theorem four_mul_sum_mult_le_encode_length (Q : MultWeightedGame) :
    4 * (∑ e, Q.mult e) ≤ Q.encode.length := by
  simp only [MultWeightedGame.encode, wirePair_length, length_unary, unaryVec_length_eq_sum]
  omega

open Turing.MultiTapeTM in
theorem lcm_den_le_of_encodedGapReducesPoly {S : Type*} {ES : InstanceEncoding S}
    {sy sn : S → Prop} {ty tn : MultWeightedGame → Prop}
    (h : EncodedGapReducesPoly ES multWeightedGameEncoding sy sn ty tn) :
    ∃ c d : ℕ, ∀ x : S, sy x →
      ∃ Q : MultWeightedGame, ty Q ∧ ∀ r : Fin Q.nE → ℚ,
        (∀ e, ((r e : ℚ) : ℝ) = Q.toWeighted.game.weight e) →
        (Finset.univ.lcm fun e => (r e).den) ≤ c * ((ES.encode x).length + 1) ^ d := by
  obtain ⟨f, hf, hy, _⟩ := h
  obtain ⟨c, d, hbound⟩ := hf.polyBounded_length.exists_le
  refine ⟨c, d, fun x hx => ?_⟩
  obtain ⟨Q, he, hQ⟩ := hy x hx
  refine ⟨Q, hQ, fun r hr => (lcm_den_le_sum_mult Q r hr).trans ?_⟩
  have hlen : Q.encode.length ≤ c * ((ES.encode x).length + 1) ^ d := by
    have hb := hbound (ES.encode x)
    change (f (ES.encode x)).length ≤ _ at hb
    rwa [he] at hb
  exact (show (∑ e, Q.mult e) ≤ Q.encode.length by
    have := four_mul_sum_mult_le_encode_length Q
    omega).trans hlen

/-! ### The folded game is saturable

`ThreeLin.foldedGame` has `edges = validGoodEdges`, a filter of `univ`, and the indices it omits
are the invalid restrictions, whose `edgeWeight` is `0`
(`UniqueGames.DKKMS.ThreeLin.edgeWeight_eq_zero_of_not_valid`).  So `saturate` applies to it.

This section treats only the first step; `foldedBundled` and the 2-to-2-to-Unique conversion
change the edge set (`reindexVertices` maps it, `TwoToTwoUnique` adds to it), and the later steps
are treated in `UniqueGames.DKKMS.TheoremB.SaturableChain`. -/

section Folded

open UniqueGames.DKKMS.ThreeLin Boolean Boolean Boolean

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
variable {inst : ThreeLin ι E} {ell k : ℕ}
variable [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

open Classical in
/-- Every index that `G_folded` omits from its edge set carries weight `0`, the hypothesis of
`saturate`. -/
theorem foldedGame_weight_eq_zero_of_not_mem (hthin : inst.PairwiseThin) {β : ℝ} (h0 : 0 ≤ β)
    (h1 : β ≤ 1) (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k)
    (x : GoodEdge inst ell k) (hx : x ∉ (foldedGame hthin β h0 h1 hne hell hlk).edges) :
    (foldedGame hthin β h0 h1 hne hell hlk).weight x = 0 := by
  rw [foldedGame_weight, edgeWeight_eq_zero_of_not_valid (fun h => hx (mem_validGoodEdges.2 h)),
    zero_div]

end Folded

/-! ## §9  The presentation part of Theorem B, as a general lemma

Combining §4 and §7: if a game is rationally weighted, carries no weight outside its edge set, and
has `d`-to-`1` constraints at every index, then it is presented by a `MultWeightedGame` with the
`Yes`, `No`, `IsDTo1` and alphabet properties preserved.

To use this through saturation one must supply rational weights, zero weight outside the edge set,
and the constraint condition at every index.  `foldedGame_weight_eq_zero_of_not_mem` gives the
zero-weight condition for the first step only.  For the full-index games of the reduction,
`UniqueGames.DKKMS.TheoremB.SaturableChain` gives the alternative described in the module
docstring.  This is an existence statement, not an algorithm. -/

theorem allWeightsRat_saturate {G : WeightedBundledGame} {hnn : ∀ e, 0 ≤ G.game.weight e}
    {hz : ∀ e, e ∉ G.game.edges → G.game.weight e = 0} (hrat : AllWeightsRat G) :
    AllWeightsRat (saturate G hnn hz) := hrat

theorem exists_present_saturate {G : WeightedBundledGame} (hnn : ∀ e, 0 ≤ G.game.weight e)
    (hz : ∀ e, e ∉ G.game.edges → G.game.weight e = 0) (hrat : AllWeightsRat G) :
    ∃ Q : MultWeightedGame, Q.toWeighted = saturate G hnn hz :=
  exists_present_of_allWeightsRat _ rfl (allWeightsRat_saturate hrat)

/-- A game with nonnegative rational weights vanishing off its edge set, and `d`-to-`1` constraints
at every index, is `Q.toWeighted` for a `MultWeightedGame` `Q` with the same alphabet sizes,
`d`-to-`1` constraints, and both sides of the gap. -/
theorem exists_present_of_saturable {G : WeightedBundledGame}
    (hnn : ∀ e, 0 ≤ G.game.weight e)
    (hz : ∀ e, e ∉ G.game.edges → G.game.weight e = 0)
    (hrat : AllWeightsRat G) {d : ℕ}
    (hd : ∀ e : Fin G.nE, ∃ f : Fin G.sA → Fin G.sB,
      (∀ σ σ', G.game.accepts e σ σ' ↔ f σ = σ') ∧
        ∀ σ' : Fin G.sB, Nat.card {σ : Fin G.sA // f σ = σ'} = d) :
    ∃ Q : MultWeightedGame, Q.sA = G.sA ∧ Q.toWeighted.IsDTo1 d ∧
      (∀ t : ℝ, G.Yes t → Q.toWeighted.Yes t) ∧ (∀ t : ℝ, G.No t → Q.toWeighted.No t) := by
  obtain ⟨Q, hQ⟩ := exists_present_saturate hnn hz hrat
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · show Q.toWeighted.sA = G.sA
    rw [hQ]
    rfl
  · rw [hQ]
    exact isDTo1_saturate hd
  · intro t ht
    rw [hQ]
    exact yes_saturate ht
  · intro t ht
    rw [hQ]
    exact no_saturate ht

/-! ## §10  An example

The hypotheses of §4 hold for a game with unequal rational weights, and the lower bound of §5 is
attained there. -/

/-- Two parallel edges of weights `1/3` and `2/3`. -/
def exampleGame : WeightedBundledGame where
  nA := 1
  nB := 1
  sA := 1
  sB := 1
  nE := 2
  game :=
    { edges := Finset.univ
      weight := fun e => if (e : ℕ) = 0 then 1 / 3 else 2 / 3
      left := fun _ => 0
      right := fun _ => 0
      accepts := fun _ _ _ => True
      weight_nonneg := by
        intro e _
        split <;> norm_num
      weight_total := by
        show ∑ e : Fin 2, (if (e : ℕ) = 0 then (1 : ℝ) / 3 else 2 / 3) = 1
        rw [Fin.sum_univ_two]
        norm_num }

theorem exampleGame_allWeightsRat : AllWeightsRat exampleGame := by
  intro e
  show (if (e : ℕ) = 0 then (1 : ℝ) / 3 else 2 / 3) ∈ ratReals
  exact ite_mem_ratReals (mem_ratReals.2 ⟨1 / 3, by norm_num⟩)
    (mem_ratReals.2 ⟨2 / 3, by norm_num⟩)

/-- `exampleGame` is presented by a `MultWeightedGame`. -/
theorem exists_present_exampleGame : ∃ Q : MultWeightedGame, Q.toWeighted = exampleGame :=
  exists_present_of_allWeightsRat exampleGame rfl exampleGame_allWeightsRat

/-- The explicit presentation, at multiplicities `1` and `2` over a total of `3`. -/
def exampleMult : MultWeightedGame where
  nA := 1
  nB := 1
  sA := 1
  sB := 1
  nE := 2
  leftIdx := fun _ => 0
  rightIdx := fun _ => 0
  mult := fun e => if (e : ℕ) = 0 then 1 else 2
  acc := fun _ _ _ => true
  leftIdx_lt := fun _ => Nat.zero_lt_one
  rightIdx_lt := fun _ => Nat.zero_lt_one
  total_pos := by decide

theorem sum_mult_exampleMult : ∑ e, exampleMult.mult e = 3 := by decide

theorem toWeighted_exampleMult : exampleMult.toWeighted = exampleGame := by
  refine weightedBundledGame_ext (G := exampleGame) (weightedGame_ext rfl ?_ rfl rfl ?_)
  · funext e
    show ((exampleMult.mult e : ℕ) : ℝ) / ((∑ e', exampleMult.mult e' : ℕ) : ℝ)
      = if (e : ℕ) = 0 then 1 / 3 else 2 / 3
    rw [sum_mult_exampleMult]
    show ((if (e : ℕ) = 0 then 1 else 2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = _
    by_cases h : (e : ℕ) = 0 <;> simp [h]
  · intro e σ σ'
    show (true = true) = True
    simp

/-- The weights of `exampleMult` as rationals, the input of the lower bound of §5. -/
def exampleRat (e : Fin exampleMult.nE) : ℚ := if (e : ℕ) = 0 then 1 / 3 else 2 / 3

theorem exampleRat_cast (e : Fin exampleMult.nE) :
    ((exampleRat e : ℚ) : ℝ) = exampleMult.toWeighted.game.weight e := by
  show _ = ((exampleMult.mult e : ℕ) : ℝ) / ((∑ e', exampleMult.mult e' : ℕ) : ℝ)
  rw [sum_mult_exampleMult]
  show ((exampleRat e : ℚ) : ℝ) = ((if (e : ℕ) = 0 then 1 else 2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)
  by_cases h : (e : ℕ) = 0 <;> simp [exampleRat, h]

/-- Each weight of `exampleMult` has denominator `3`. -/
theorem exampleRat_den (e : Fin exampleMult.nE) : (exampleRat e).den = 3 := by
  rw [exampleRat]
  split <;> norm_num

/-- The total multiplicity of `exampleMult` is exactly the lcm of the denominators of its weights,
so no presentation of `exampleGame` has total multiplicity below `3` (`lcm_den_le_sum_mult` with
`exampleRat_cast`). -/
theorem exampleMult_sum_mult_eq_lcm :
    (Finset.univ.lcm fun e => (exampleRat e).den) = ∑ e, exampleMult.mult e := by
  rw [funext exampleRat_den, sum_mult_exampleMult]
  decide

/-- Any `MultWeightedGame` with a weight `1/3` has total multiplicity at least `3`.  `exampleMult`
attains this, so the bound of §5 is sharp. -/
theorem three_le_sum_mult_of_weight_third (Q : MultWeightedGame) (e : Fin Q.nE)
    (h : Q.toWeighted.game.weight e = 1 / 3) : 3 ≤ ∑ e', Q.mult e' := by
  have hr : (((1 : ℚ) / 3 : ℚ) : ℝ) = Q.toWeighted.game.weight e := by
    rw [h]; norm_num
  have hdvd := den_dvd_sum_mult Q e hr
  rw [(by norm_num : ((1 : ℚ) / 3).den = 3)] at hdvd
  exact Nat.le_of_dvd Q.total_pos hdvd

theorem exampleMult_weight_zero :
    exampleMult.toWeighted.game.weight ⟨0, Nat.succ_pos 1⟩ = 1 / 3 := by
  show ((exampleMult.mult ⟨0, Nat.succ_pos 1⟩ : ℕ) : ℝ)
      / ((∑ e', exampleMult.mult e' : ℕ) : ℝ) = 1 / 3
  rw [sum_mult_exampleMult, show exampleMult.mult ⟨0, Nat.succ_pos 1⟩ = 1 from rfl]
  norm_num

theorem three_le_sum_mult_exampleMult : 3 ≤ ∑ e, exampleMult.mult e :=
  three_le_sum_mult_of_weight_third exampleMult ⟨0, Nat.succ_pos 1⟩ exampleMult_weight_zero

end MultPresentation

end UniqueGames.DKKMS

end
