import Expanders.ZigZag.SizePadding
import Expanders.ZigZag.Dinur.ExpanderSupply
import Expanders.ZigZag.Base.Graph

/-!
# Loop-count regularization and the size-padded edge-expander supply

This file turns the Reingold–Vadhan–Wigderson (RVW) zig-zag family into Dinur's
`EdgeExpanderSupply Unit`: one graph on `Fin n` for every `n`, all of the same degree, with a
uniform positive edge-expansion bound for `n ≥ 2`.

For `n ≥ 2` the graph on `Fin n` is `regularizedGraph`: the balanced quotient
`ConstraintGraph.paddedQuotient` (from `Expanders.ZigZag.SizePadding`) of the smallest RVW member
with at least `n` vertices along `balancedSurj`, padded with the self-loop counts
`regLoopCountTo`.  Its regularity comes from `paddedQuotient_regular` and
`regLoopCountTo_spec`, its expansion from `quotient_expansion_ge`.  For `n < 2` the graph is
`dummyGraph`, the empty graph with self-loops.  The supply `supplyOfBase` assembles these from
an RVW base graph with `lambda2 ≤ 1/5` and connected family members, and
`exists_relaxedEdgeExpanderSupply_of_rvwBaseGraph` obtains it from an `RVWBaseGraph`.

## Uniform constants

The RVW family members are `d := 2·(D·D)`-regular, so `d` is even.  Hence every
fiber's `d`-degree `|fiber_i|·d` is even, so its parity matches any even target `d'`.
Choosing the smallest RVW step whose size is at least `n` bounds each quotient
fiber by `D⁴` (`minPad_fiber_card_le`).  Thus the target
`uniformDeg D = D⁴ · (2D²)`, independent of `n`, bounds every fiber degree and is even.
`regLoopCountTo` fills the degree deficit with self-loops.
-/

open scoped BigOperators

namespace Expanders.ZigZag

open PCP.Dinur PCP.Dinur.ConstraintGraph
open ZigZag.ConstraintGraph

/-! ## Parity of fiber degrees -/

section LoopCount

variable {V W : Type*} [Fintype V] [DecidableEq W]

/-- **Evenness of a fiber's `d`-degree when `d` is even.**  `|fiber_i| · d` is even
for any fiber size whenever `d` is even; this is the parity condition of
`exists_loopCount_of_even` against any even target. -/
theorem fiber_deg_even_of_even {d : ℕ} (hd : d % 2 = 0) (f : V → W) (i : W) :
    (Finset.univ.filter (fun u => f u = i)).card * d % 2 = 0 := by
  rw [Nat.mul_mod, hd, Nat.mul_zero, Nat.zero_mod]

end LoopCount

/-! ## The loop count for the balanced quotient

We specialize to the balanced residue surjection `f = balancedSurj N n`.  For an even target
`d'` independent of `n`, the half-slack loop count
`c i = (d' − |fiber_i|·d)/2` achieves exact `d'`-regularity, provided `d` is even and
`|fiber_i|·d ≤ d'` for every `i`. -/

section ConcreteLoops

/-- **Loop count padding to a uniform target `d'`.**  The half-slack count
`c i = (d' − |fiber_i|·d)/2` for the fibers of `balancedSurj N n`; used with a target `d'`
independent of `n`. -/
noncomputable def regLoopCountTo (N n d d' : ℕ) (hn : 0 < n) : Fin n → ℕ :=
  fun i => (d' -
    (Finset.univ.filter (fun u => balancedSurj N n hn u = i)).card * d) / 2

/-- **The defining equation of `regLoopCountTo`**: if `d` and `d'` are even and
`|fiber_i|·d ≤ d'` for every `i`, then `|fiber_i|·d + 2 · regLoopCountTo N n d d' hn i = d'`. -/
theorem regLoopCountTo_spec (N n d d' : ℕ) (hn : 0 < n) (hd : d % 2 = 0)
    (hd' : d' % 2 = 0)
    (hub : ∀ i : Fin n,
      (Finset.univ.filter (fun u => balancedSurj N n hn u = i)).card * d ≤ d')
    (i : Fin n) :
    (Finset.univ.filter (fun u => balancedSurj N n hn u = i)).card * d
        + 2 * regLoopCountTo N n d d' hn i
      = d' := by
  unfold regLoopCountTo
  have hle := hub i
  have hpar : (Finset.univ.filter (fun u => balancedSurj N n hn u = i)).card * d % 2 = 0 :=
    fiber_deg_even_of_even hd (balancedSurj N n hn) i
  omega

end ConcreteLoops

/-! ## The minimal RVW step and the uniform fiber-degree bound

For a target degree independent of `n`, the quotient `Fin N → Fin n` uses
the smallest RVW size `N ≥ n`, so that `N < D⁴·n` and hence every fiber has
size `≤ D⁴`.  The minimal step is chosen with `Nat.find`. -/

section MinStep

variable {D : ℕ}

/-- The number of vertices of the `t`-th RVW family member, `Fintype.card (Vtype D t)`; it
equals `(D⁴)^{t+1}` (`sizeAt_eq`). -/
def sizeAt (D t : ℕ) : ℕ := Fintype.card (Vtype D t)

theorem sizeAt_eq (D t : ℕ) : sizeAt D t = ((D * D) * (D * D)) ^ (t + 1) :=
  Vtype_card D t

/-- The "previous-times-`D⁴`" recurrence: `sizeAt D (t+1) = D⁴ · sizeAt D t`. -/
theorem sizeAt_succ (D t : ℕ) : sizeAt D (t + 1) = ((D * D) * (D * D)) * sizeAt D t := by
  rw [sizeAt_eq, sizeAt_eq, pow_succ]; ring

/-- There is *some* step with `n ≤ sizeAt`, so `Nat.find` applies. -/
theorem exists_step_ge (hD : 2 ≤ D) (n : ℕ) : ∃ t, n ≤ sizeAt D t :=
  card_Vtype_unbounded hD n

/-- **The minimal RVW step** whose member has at least `n` vertices. -/
noncomputable def minPadStep (hD : 2 ≤ D) (n : ℕ) : ℕ :=
  Nat.find (exists_step_ge hD n)

/-- The minimal step achieves `n ≤ sizeAt`. -/
theorem n_le_minPadSize (hD : 2 ≤ D) (n : ℕ) : n ≤ sizeAt D (minPadStep hD n) :=
  Nat.find_spec (exists_step_ge hD n)

/-- Below the minimal step the size is `< n`. -/
theorem minPadStep_lt (hD : 2 ≤ D) (n : ℕ) {t : ℕ} (ht : t < minPadStep hD n) :
    sizeAt D t < n :=
  lt_of_not_ge (Nat.find_min (exists_step_ge hD n) ht)

/-- **The uniform size bound `N < D⁴·n` at the minimal step** (for `n ≥ 2`).
If the minimal step is `0`, then `N = D⁴ < D⁴·n` (since `n ≥ 2`); if it is
`t+1`, then `sizeAt D t < n`, so `N = D⁴·sizeAt D t < D⁴·n`. -/
theorem minPadSize_lt (hD : 2 ≤ D) (n : ℕ) (hn : 2 ≤ n) :
    sizeAt D (minPadStep hD n) < ((D * D) * (D * D)) * n := by
  have hD4 : 0 < (D * D) * (D * D) := by positivity
  rcases Nat.eq_zero_or_pos (minPadStep hD n) with ht' | ht'
  · -- minimal step is `0`: `N = D⁴ < D⁴·n`.
    have hz : sizeAt D (minPadStep hD n) = (D * D) * (D * D) := by
      rw [ht', sizeAt_eq]; ring
    rw [hz]
    have hmul : ((D * D) * (D * D)) * 1 < ((D * D) * (D * D)) * n :=
      Nat.mul_lt_mul_of_pos_left (by omega) hD4
    simpa using hmul
  · -- minimal step is `s+1`: `sizeAt D s < n`, so `N = D⁴·sizeAt D s < D⁴·n`.
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : minPadStep hD n ≠ 0)
    have hslt : sizeAt D s < n := minPadStep_lt hD n (by rw [hs]; omega)
    have hz : sizeAt D (minPadStep hD n) = ((D * D) * (D * D)) * sizeAt D s := by
      rw [hs, sizeAt_succ]
    rw [hz]
    exact Nat.mul_lt_mul_of_pos_left hslt hD4

/-- `N / n ≤ D⁴ − 1` at the minimal step (for `n ≥ 2`), from `N < D⁴·n`. -/
theorem minPad_div_le (hD : 2 ≤ D) (n : ℕ) (hn : 2 ≤ n) :
    sizeAt D (minPadStep hD n) / n ≤ ((D * D) * (D * D)) - 1 := by
  have hlt := minPadSize_lt hD n hn
  have hdiv : sizeAt D (minPadStep hD n) / n < (D * D) * (D * D) := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < n)]
    exact hlt
  omega

/-- **The uniform fiber-size bound `|fiber_i| ≤ D⁴`** at the minimal step
(for `n ≥ 2`).  Each fiber of `balancedSurj N n` has size `≤ N/n + 1 ≤ D⁴`. -/
theorem minPad_fiber_card_le (hD : 2 ≤ D) (n : ℕ) (hn : 2 ≤ n)
    (i : Fin n) :
    (Finset.univ.filter
        (fun u => balancedSurj (sizeAt D (minPadStep hD n)) n (by omega) u = i)).card
      ≤ (D * D) * (D * D) := by
  have hub := balancedSurj_fiber_card_upper (sizeAt D (minPadStep hD n)) n (by omega) i
  have hdiv := minPad_div_le hD n hn
  have hD4 : 0 < (D * D) * (D * D) := by positivity
  omega

end MinStep

/-! ## The regularized size-padded graph on `Fin n` (`n ≥ 2`)

Take the minimal RVW step `t = minPadStep hD n`, transport its member
to `Fin N` (`rvwGraphFin H t`, `2(D²)`-regular), take the balanced quotient onto `Fin n`,
then pad with the loop count `regLoopCountTo N n d d'` to the target degree
`d' = D⁴·d = ((D·D)·(D·D))·(2·(D·D))`, which does not depend on `n`.  The fiber
bound `|fiber| ≤ D⁴` gives `|fiber|·d ≤ d'`, and `d` even
makes the parity match, so the loop count achieves exact `d'`-regularity. -/

section Regularized

variable {D : ℕ}

/-- The degree of every graph in the supply: `D⁴ · (2·D²) = ((D·D)·(D·D))·(2·(D·D))`. -/
def uniformDeg (D : ℕ) : ℕ := ((D * D) * (D * D)) * (2 * (D * D))

theorem uniformDeg_pos (hD : 2 ≤ D) : 0 < uniformDeg D := by
  unfold uniformDeg; positivity

theorem uniformDeg_even (D : ℕ) : uniformDeg D % 2 = 0 := by
  unfold uniformDeg
  rw [Nat.mul_mod, Nat.mul_mod 2 (D * D)]
  simp

/-- The minimal-step base size for the quotient onto `Fin n`. -/
noncomputable def padSizeMin (hD : 2 ≤ D) (n : ℕ) : ℕ := sizeAt D (minPadStep hD n)

theorem n_le_padSizeMin (hD : 2 ≤ D) (n : ℕ) : n ≤ padSizeMin hD n :=
  n_le_minPadSize hD n

/-- **The regularized size-padded graph** on `Fin n` (`n ≥ 2`): the balanced quotient of the
minimal-step RVW member onto `Fin n`, padded with self-loops to degree `uniformDeg D`. -/
noncomputable def regularizedGraph (hD : 2 ≤ D)
    (H : RotationGraph (Fin ((D * D) * (D * D))) D) (n : ℕ) (hn : 2 ≤ n) :
    ConstraintGraph (Fin n) Unit :=
  ConstraintGraph.paddedQuotient
    (balancedSurj (Fintype.card (Vtype D (minPadStep hD n))) n (by omega))
    (rvwGraphFin H (minPadStep hD n))
    (regLoopCountTo (Fintype.card (Vtype D (minPadStep hD n))) n
      (2 * (D * D)) (uniformDeg D) (by omega))

/-- **Exact `uniformDeg D`-regularity of `regularizedGraph`.**  The
base is `2(D²)`-regular (`rvwGraphFin_regular`), the fiber bound `|fiber| ≤ D⁴`
(minimal step) gives `|fiber|·(2D²) ≤ D⁴·(2D²) = uniformDeg D`, and the parity
matches (both even), so `regLoopCountTo` achieves the target exactly. -/
theorem regularizedGraph_regular (hD : 2 ≤ D)
    (H : RotationGraph (Fin ((D * D) * (D * D))) D) (n : ℕ) (hn : 2 ≤ n) :
    (regularizedGraph hD H n hn).IsRegularWithLoops (uniformDeg D) := by
  unfold regularizedGraph
  refine ConstraintGraph.paddedQuotient_regular _ _
    (rvwGraphFin_regular H (minPadStep hD n)) _ ?_
  intro i
  refine regLoopCountTo_spec (Fintype.card (Vtype D (minPadStep hD n))) n
    (2 * (D * D)) (uniformDeg D) (by omega) ?_ (uniformDeg_even D) ?_ i
  · -- parity of `2(D²)`
    rw [Nat.mul_mod_right]
  · -- fiber upper bound `|fiber|·(2D²) ≤ uniformDeg D`
    intro j
    have hfc : (Finset.univ.filter
        (fun u => balancedSurj (Fintype.card (Vtype D (minPadStep hD n))) n
          (by omega) u = j)).card ≤ (D * D) * (D * D) :=
      minPad_fiber_card_le hD n hn j
    unfold uniformDeg
    exact Nat.mul_le_mul_right (2 * (D * D)) hfc

end Regularized

/-! ### Expansion bound for a general balanced-quotient padding

The analogue of `paddedGraph_cutRatio_ge` / `paddedGraph_expansion_ge` for an arbitrary base
graph on `Fin N` and loop count `c`; it is applied to the minimal-step `regularizedGraph`. -/

section QuotientExpansion

/-- **Per-cut expansion bound for a general balanced quotient.**  For a nonempty cut `S` of
`Fin n` with `2|S| ≤ n`, and `n ≤ N`, the padded balanced quotient
of a base graph `Gbase` on `Fin N` with edge expansion `≥ h` has cut ratio `≥ h`
at `S`.  The cut of `S` equals the base cut of its preimage `P`, which has at least `|S|`
elements, as does `Pᶜ`; the expansion bound is applied to `P` or to `Pᶜ`, whichever is the
smaller side. -/
theorem quotient_cutRatio_ge {N n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N)
    (Gbase : ConstraintGraph (Fin N) Unit) (c : Fin n → ℕ) {h : ℝ} (hh : 0 ≤ h)
    (hexp : h ≤ Gbase.edgeExpansion)
    (S : Finset (Fin n)) (hSne : S.Nonempty) (hSadm : 2 * S.card ≤ n) :
    h ≤ ((ConstraintGraph.paddedQuotient (balancedSurj N n (by omega)) Gbase c).cutEdgeCount S : ℝ)
        / S.card := by
  set f := balancedSurj N n (by omega : 0 < n) with hf
  set P := (Finset.univ : Finset (Fin N)).filter (fun i => f i ∈ S) with hP
  have hcut : (ConstraintGraph.paddedQuotient f Gbase c).cutEdgeCount S =
      Gbase.cutEdgeCount P := ConstraintGraph.paddedQuotient_cutEdgeCount f Gbase c S
  have hfloor1 : 1 ≤ N / n := (Nat.one_le_div_iff (by omega)).mpr hnN
  have hScardpos : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hSne
  have hScard1 : 1 ≤ S.card := Finset.card_pos.mpr hSne
  have hPlow : S.card * (N / n) ≤ P.card :=
    card_balancedSurj_preimage_lower N n (by omega) S
  have hPge : S.card ≤ P.card := le_trans (Nat.le_mul_of_pos_right S.card hfloor1) hPlow
  have hPc : Pᶜ = (Finset.univ : Finset (Fin N)).filter (fun i => f i ∈ Sᶜ) :=
    filter_preimage_compl f S
  have hPclow : Sᶜ.card * (N / n) ≤ Pᶜ.card := by
    rw [hPc]; exact card_balancedSurj_preimage_lower N n (by omega) Sᶜ
  have hScompl : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hPcge : S.card ≤ Pᶜ.card := by
    have h1 : Sᶜ.card ≤ Pᶜ.card := le_trans (Nat.le_mul_of_pos_right Sᶜ.card hfloor1) hPclow
    omega
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  have hbase : h * S.card ≤ (Gbase.cutEdgeCount P : ℝ) := by
    by_cases hPadm : 2 * P.card ≤ N
    · have hcross : h * P.card ≤ (Gbase.cutEdgeCount P : ℝ) :=
        ConstraintGraph.cutEdgeCount_ge_of_expansion _ hexp P hPne
          (by rw [Fintype.card_fin]; exact hPadm)
      have hmul : h * (S.card : ℝ) ≤ h * (P.card : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ hh; exact_mod_cast hPge
      linarith
    · have hPle : P.card ≤ N := by
        have := Finset.card_le_univ P; rwa [Fintype.card_fin] at this
      have hPccard : Pᶜ.card = N - P.card := by rw [Finset.card_compl, Fintype.card_fin]
      have hPcadm : 2 * Pᶜ.card ≤ Fintype.card (Fin N) := by
        rw [Fintype.card_fin, hPccard]; omega
      have hPcne : Pᶜ.Nonempty := Finset.card_pos.mp (by omega)
      have hcrossc : h * Pᶜ.card ≤ (Gbase.cutEdgeCount Pᶜ : ℝ) :=
        ConstraintGraph.cutEdgeCount_ge_of_expansion _ hexp Pᶜ hPcne hPcadm
      have heq : Gbase.cutEdgeCount P = Gbase.cutEdgeCount Pᶜ :=
        ConstraintGraph.cutEdgeCount_compl _ P
      have hmul : h * (S.card : ℝ) ≤ h * (Pᶜ.card : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ hh; exact_mod_cast hPcge
      rw [heq]; linarith
  rw [hcut, le_div_iff₀ hScardpos]
  linarith [hbase]

/-- **Edge-expansion lower bound for a general balanced quotient** (`n ≥ 2`).
This follows from `le_edgeExpansion_of_forall_cut` and `quotient_cutRatio_ge`. -/
theorem quotient_expansion_ge {N n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N)
    (Gbase : ConstraintGraph (Fin N) Unit) (c : Fin n → ℕ) {h : ℝ} (hh : 0 ≤ h)
    (hexp : h ≤ Gbase.edgeExpansion) :
    h ≤ (ConstraintGraph.paddedQuotient (balancedSurj N n (by omega)) Gbase c).edgeExpansion := by
  have hcardW : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  refine ConstraintGraph.le_edgeExpansion_of_forall_cut _ h hcardW ?_
  intro X hXne hXadm
  rw [Fintype.card_fin] at hXadm
  exact quotient_cutRatio_ge hn hnN Gbase c hh hexp X hXne hXadm

end QuotientExpansion

/-! ### Expansion bound for the regularized minimal-step graph -/

section Regularized

variable {D : ℕ}

/-- **Edge-expansion lower bound for `regularizedGraph`** (`n ≥ 2`): if the RVW member at the
minimal step has edge expansion `≥ h ≥ 0`, so does `regularizedGraph hD H n hn`
(by `quotient_expansion_ge`; the fibers are nonempty since `n ≤ N`). -/
theorem regularizedGraph_expansion_ge (hD : 2 ≤ D)
    (H : RotationGraph (Fin ((D * D) * (D * D))) D) (n : ℕ) (hn : 2 ≤ n)
    {h : ℝ} (hh : 0 ≤ h)
    (hexp : h ≤ (rvwGraphFin H (minPadStep hD n)).edgeExpansion) :
    h ≤ (regularizedGraph hD H n hn).edgeExpansion := by
  unfold regularizedGraph
  exact quotient_expansion_ge hn (n_le_padSizeMin hD n) (rvwGraphFin H (minPadStep hD n)) _ hh hexp

end Regularized

/-! ## The dummy graph for `n < 2`

`EdgeExpanderSupply` demands a `d'`-regular graph on `Fin n` for every `n`,
including `n = 0, 1`.  The expansion bound is required only for `n ≥ 2`, so for
`n < 2` we use the empty graph with `d'/2`
self-loops at every vertex (which raises each degree by `2·(d'/2) = d'` since
`d'` is even).  Its `edgeExpansion` is `0`, which `EdgeExpanderSupply` allows at `n < 2`. -/

section Dummy

/-- The empty constraint graph on `V`. -/
def emptyGraph (V S : Type*) : ConstraintGraph V S := ⟨0⟩

/-- The empty graph has zero degree at every vertex. -/
theorem degree_emptyGraph {V S : Type*} [DecidableEq V] [Fintype V] (i : V) :
    (∑ j : V, (emptyGraph V S).adjCount i j) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  unfold ConstraintGraph.adjCount emptyGraph PCP.Dinur.ConstraintGraph.underlyingMultiset
  simp

variable {V S : Type*} [DecidableEq V] [Fintype V] [Fintype S] [DecidableEq S]

/-- **The `n < 2` dummy graph**: the empty graph plus `d'/2` self-loops at every
vertex.  For an even `d'` this is exactly `d'`-regular. -/
def dummyGraph (V S : Type*) [Fintype V] [Fintype S] [DecidableEq S] (d' : ℕ) :
    ConstraintGraph V S :=
  ZigZag.ConstraintGraph.addSelfLoopsBy (emptyGraph V S) (fun _ => d' / 2)

/-- **The dummy graph is `d'`-regular** when `d'` is even. -/
theorem dummyGraph_regular {d' : ℕ} (hd' : d' % 2 = 0) :
    (dummyGraph V S d').IsRegularWithLoops d' := by
  intro i
  unfold dummyGraph
  rw [ZigZag.ConstraintGraph.degree_addSelfLoopsBy, degree_emptyGraph]
  omega

end Dummy

/-! ## Assembling the `EdgeExpanderSupply Unit`

The graph at `n` is the regularized minimal-step quotient for `n ≥ 2`, and the dummy graph for
`n < 2`; the degree is `uniformDeg D` and the expansion bound is `(D²)·(3/5) > 0`.  The inputs
are an RVW base graph `H` with `lambda2 H ≤ 1/5` and the connectivity `hirr` of every family
member. -/

section Supply

variable {D : ℕ}

/-- The uniform expansion lower bound `(D²)·(3/5)`. -/
noncomputable def uniformExp (D : ℕ) : ℝ := ((D * D : ℕ) : ℝ) * (3 / 5)

theorem uniformExp_nonneg (hD : 2 ≤ D) : 0 ≤ uniformExp D := by
  unfold uniformExp
  have : (0 : ℝ) ≤ ((D * D : ℕ) : ℝ) := by positivity
  positivity

theorem uniformExp_pos (hD : 2 ≤ D) : 0 < uniformExp D := by
  unfold uniformExp
  have h1 : 0 < D * D := Nat.mul_pos (by omega) (by omega)
  have : (0 : ℝ) < ((D * D : ℕ) : ℝ) := by exact_mod_cast h1
  positivity

/-- **The family graph at vertex count `n`**: regularized minimal-step quotient
for `n ≥ 2`, dummy for `n < 2`. -/
noncomputable def supplyGraph (hD : 2 ≤ D)
    (H : RotationGraph (Fin ((D * D) * (D * D))) D) (n : ℕ) :
    ConstraintGraph (Fin n) Unit :=
  if hn : 2 ≤ n then regularizedGraph hD H n hn
  else dummyGraph (Fin n) Unit (uniformDeg D)

/-- **Every family graph is `uniformDeg D`-regular** (for `n ≥ 2` and for `n < 2`). -/
theorem supplyGraph_regular (hD : 2 ≤ D)
    (H : RotationGraph (Fin ((D * D) * (D * D))) D) (n : ℕ) :
    (supplyGraph hD H n).IsRegularWithLoops (uniformDeg D) := by
  unfold supplyGraph
  by_cases hn : 2 ≤ n
  · rw [dite_eq_left hn]; exact regularizedGraph_regular hD H n hn
  · rw [dite_eq_right hn]; exact dummyGraph_regular (uniformDeg_even D)

/-- **The `n ≥ 2` expansion bound for the family graph**: `uniformExp D` is at most the edge
expansion of `supplyGraph hD H n`.  The bound for the minimal-step RVW member comes from
`rvwGraphFin_expansion_ge_signfree`, which uses `hH` and `hirr`. -/
theorem supplyGraph_expansion_ge (hD : 2 ≤ D)
    (H : RotationGraph (Fin ((D * D) * (D * D))) D) (hH : lambda2 H ≤ 1 / 5)
    (hirr : ∀ t, (toConstraintGraph (Gfam H t)).adjCountMatrix.IsIrreducible)
    (n : ℕ) (hn : 2 ≤ n) :
    uniformExp D ≤ (supplyGraph hD H n).edgeExpansion := by
  unfold supplyGraph
  rw [dite_eq_left hn]
  have hbase : uniformExp D ≤ (rvwGraphFin H (minPadStep hD n)).edgeExpansion :=
    (rvwGraphFin_expansion_ge_signfree hD H hH (minPadStep hD n)
      (hirr (minPadStep hD n))).1
  exact regularizedGraph_expansion_ge hD H n hn (uniformExp_nonneg hD) hbase

/-- **The size-padded supply from a base graph.**  Given the RVW base graph `H`
(`λ₂ ≤ 1/5`) and the connectivity (`hirr`) of every family member, the
size-padded, regularized RVW family is an `EdgeExpanderSupply Unit` of degree
`uniformDeg D = D⁴·(2D²)` and edge-expansion bound `uniformExp D = (D²)·(3/5) > 0`
(for `n ≥ 2`).  It combines balanced quotients, loop-count regularization, and the
`n < 2` dummy graphs. -/
noncomputable def supplyOfBase (hD : 2 ≤ D)
    (H : RotationGraph (Fin ((D * D) * (D * D))) D) (hH : lambda2 H ≤ 1 / 5)
    (hirr : ∀ t, (toConstraintGraph (Gfam H t)).adjCountMatrix.IsIrreducible) :
    EdgeExpanderSupply Unit where
  d := uniformDeg D
  h := uniformExp D
  d_pos := uniformDeg_pos hD
  h_pos := uniformExp_pos hD
  graph := supplyGraph hD H
  regular := supplyGraph_regular hD H
  expansion_ge := supplyGraph_expansion_ge hD H hH hirr

/-- **`Nonempty` form of `supplyOfBase`.**  An RVW base graph with `λ₂ ≤ 1/5` whose family
members are connected yields an `EdgeExpanderSupply Unit`. -/
theorem exists_relaxedEdgeExpanderSupply_of_base (hD : 2 ≤ D)
    (H : RotationGraph (Fin ((D * D) * (D * D))) D) (hH : lambda2 H ≤ 1 / 5)
    (hirr : ∀ t, (toConstraintGraph (Gfam H t)).adjCountMatrix.IsIrreducible) :
    Nonempty (EdgeExpanderSupply Unit) :=
  ⟨supplyOfBase hD H hH hirr⟩

/-- **Edge-expander supply from an RVW base graph.**  An `RVWBaseGraph D` (a `D`-regular graph
on `D⁴` vertices with `λ₂ ≤ 1/5`, connected and with a self-loop at every vertex) yields Dinur's
`EdgeExpanderSupply Unit`.  The connectivity of every family member (`hirr`) is
`RVWBaseGraph.isIrreducible_family` (the zig-zag recursion preserves connectivity). -/
theorem exists_relaxedEdgeExpanderSupply_of_rvwBaseGraph (hD : 2 ≤ D)
    (B : RVWBaseGraph D) :
    Nonempty (EdgeExpanderSupply Unit) :=
  exists_relaxedEdgeExpanderSupply_of_base hD B.graph B.lambda2_le
    (fun t => B.isIrreducible_family (by omega) t)

end Supply

end Expanders.ZigZag
