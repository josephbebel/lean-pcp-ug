import PCP.MRLowDegree.Sampling.HittingRateUnbiased
import PCP.LDT.SamplerVariance
import PCP.MRLowDegree.Section4.Flats
import PCP.MRLowDegree.Section4.AffineFlatAlgebra
import PCP.MRLowDegree.Section8.FiniteGeometrySteps

/-!
# Internal-line decomposition for the Corollary 5.6 flat ensembles

This file proves the common part (Sections 4 and 5.3 of Moshkovitz–Raz, *Sub-constant error
low degree test of almost-linear size*) of the two Corollary 5.6 variance bounds used in
Section 8.3: for the ensemble `S^k_{k-2}` of codimension-two carriers and the ensemble
`S^k_{k-1}` of represented hyperplanes.

The geometric fact behind both is that an internal subfield line of a represented affine flat
is an ambient subfield line. For a represented flat `s : SubfieldAffineFlat K F k' n` and an
internal subfield direction `y : Fin k' → K`, the internal line through a chart point `x`,

  `t ↦ s.point (x + subfieldLineMap k' y t)`,

is the ambient subfield line through `s.point x` in the direction

  `flatInternalLineDir s y := fun j => ∑ i, y i * s.direction i j`.

Consequently the per-flat agreement density of a candidate `Q` against a point prover `B` is
the average over internal subfield directions of the ambient `agreementHittingRate` on the
projected line (`flatAgreementDensity_eq_avg_internalLine`); this is the hypothesis
`hsubspace` of the Jensen reduction `subspace_density_variance_le_line_density_variance`.

Everything is stated for a general flat `s`; the two ensembles take
`s = plowDimRepresentedHyperplaneOfIndex h` (`k' = k`, `n = k+1`) and
`s = PlowDimFixedCoreSection8CodimTwoCarrier.representative c` (`k' = k-1`, `n = k+1`). The
marginalization onto ambient lines, which depends on the ensemble and uses the incidence counts
of Section 4, is the hypothesis `hmarg` of
`flatAgreementDensity_variance_le_of_nonzeroMarginalization`. It is taken over nonzero
internal directions only, because `flatInternalLineDir` is `K`-linear and sends `y = 0` to
`u = 0` for every flat.
-/

namespace PCP.MRLowDegree
section

open DHK

open scoped BigOperators
open Codes Probability Codes.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
  [DecidableEq F] [Algebra K F]

/-- The ambient subfield direction obtained by lifting an internal subfield
direction `y : Fin k' → K` through a represented flat `s`: the `K`-linear
combination `j ↦ ∑ i, y i · s.direction i j` of the flat's direction matrix.
This is a `K`-vector, so the lifted line is an ambient subfield line. -/
def flatInternalLineDir {k' n : ℕ}
    (s : SubfieldAffineFlat K F k' n) (y : Fin k' → K) : Fin n → K :=
  fun j => ∑ i : Fin k', y i * s.direction i j

omit [Fintype K] [Fintype F] [DecidableEq F] in
/-- **Affine compatibility of the internal line with the flat chart.**  Pushing
a chart point `x + subfieldLineMap y t` through `s.point` produces the ambient
point `s.point x + subfieldLineMap (flatInternalLineDir s y) t`: the internal
subfield line maps onto the ambient subfield line in the lifted direction. -/
theorem flatPoint_add_internalLine {k' n : ℕ}
    (s : SubfieldAffineFlat K F k' n) (y : Fin k' → K) (x : Fin k' → F) (t : F) :
    s.point (x + subfieldLineMap (K := K) (F := F) k' y t) =
      s.point x +
        subfieldLineMap (K := K) (F := F) n (flatInternalLineDir (K := K) (F := F) s y) t := by
  rw [← SubfieldAffineFlat.point_add_directionVector]
  congr 1
  -- `s.directionVector (subfieldLineMap k' y t) = subfieldLineMap n (flatInternalLineDir s y) t`
  funext j
  simp only [SubfieldAffineFlat.directionVector, subfieldCoordinateCombination,
    subfieldLineMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, flatInternalLineDir]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_mul]
  ring

omit [Fintype K] [DecidableEq F] in
/-- **Chart-line density equals the ambient agreement hitting rate.**  The
subfield-line event density of the per-flat agreement event (in the flat's
`k'`-chart, internal direction `y`, base `x`) equals the ambient
`agreementHittingRate B Q` on the projected line `(flatInternalLineDir s y, s.point x)`. -/
theorem subfieldLineEventDensity_flatChart_eq_agreementHittingRate {k' n : ℕ}
    (s : SubfieldAffineFlat K F k' n)
    (B : (Fin n → F) → F) (Q : MvPolynomial (Fin n) F)
    (y : Fin k' → K) (x : Fin k' → F) :
    subfieldLineEventDensity (K := K) (F := F)
        (fun x' : Fin k' → F =>
          MvPolynomial.eval (s.point x') Q = B (s.point x')) (y, x) =
      agreementHittingRate (K := K) (F := F) B Q
        (flatInternalLineDir (K := K) (F := F) s y, s.point x) := by
  unfold subfieldLineEventDensity agreementHittingRate lowDegreeAgreementEvent
  refine Probability.avg_eq_of_const (fun t => ?_)
  simp only []
  congr 1
  -- the two line points coincide and the agreement event is symmetric in `=`
  rw [flatPoint_add_internalLine (K := K) (F := F) s y x t]
  exact propext eq_comm

omit [DecidableEq F] in
/-- **Shared decomposition.**  The per-flat agreement density of `Q`
against `B` (in the flat's `k'`-chart) is the average over internal subfield
directions `y` of the average over chart bases `x` of the ambient
`agreementHittingRate B Q` evaluated on the projected line.  This is the
`hsubspace` hypothesis of the Jensen reduction
`subspace_density_variance_le_line_density_variance`, with internal line
`Line := Fin k' → K` and line density

  `lineDensity s y := Probability.avg (fun x => agreementHittingRate B Q (flatInternalLineDir s y, s.point x))`.

Proof: the per-flat agreement density is `eventProb` of the chart event, which by
the Section 5.3 unbiasedness `subfieldLineEventDensity_avg_eq_eventProb` equals the
average over `(y, x)` of the chart-line density; rewrite each chart-line density
to the ambient hitting rate via
`subfieldLineEventDensity_flatChart_eq_agreementHittingRate`. -/
theorem flatAgreementDensity_eq_avg_internalLine {k' n : ℕ}
    (s : SubfieldAffineFlat K F k' n)
    (B : (Fin n → F) → F) (Q : MvPolynomial (Fin n) F) :
    eventProb (fun x : Fin k' → F =>
        MvPolynomial.eval (s.point x) Q = B (s.point x)) =
      Probability.avg (fun y : Fin k' → K =>
        Probability.avg (fun x : Fin k' → F =>
          agreementHittingRate (K := K) (F := F) B Q
            (flatInternalLineDir (K := K) (F := F) s y, s.point x))) := by
  classical
  rw [← subfieldLineEventDensity_avg_eq_eventProb (K := K) (F := F)
    (fun x' : Fin k' → F => MvPolynomial.eval (s.point x') Q = B (s.point x'))]
  rw [avg_prod_eq_avg_right]
  refine Probability.avg_eq_of_const (fun y => ?_)
  refine Probability.avg_eq_of_const (fun x => ?_)
  exact subfieldLineEventDensity_flatChart_eq_agreementHittingRate
    (K := K) (F := F) s B Q y x

/-! ## Dropping the zero direction (Sections 5.4–5.5)

The joint `(flat, y, x)` sampler with `y` ranging over all of `Fin k' → K` does not push forward
to the uniform ambient line measure: `flatInternalLineDir s y` is `K`-linear in `y`, so `y = 0`
gives `u = 0` for every flat, and `u = 0` gets weight `|K|^{-k'}` instead of `|K|^{-n}`. The
paper makes the same remark in Section 5.3 (the sampling lemma "considers `y` uniformly
distributed over `ℍ^m`, instead of over `ℍ^m \ {0}`"). Following Sections 5.4–5.5, the lemmas
below split off the zero direction, whose line density is the flat density itself, and
marginalize the remaining directions onto the nonzero ambient lines. -/

/-- **Single-point average split.**  The uniform average over a finite type with a
distinguished point `a` splits into the `1/|α|`-weighted value at `a` plus the
`(|α|−1)/|α|`-weighted average over the complement `{x // x ≠ a}`.  (For `|α| = 1`
the complement is empty and the second term vanishes.) -/
theorem avg_split_off_point {α : Type*} [Fintype α] [DecidableEq α] (a : α) (f : α → ℝ) :
    Probability.avg f =
      (1 / (Fintype.card α : ℝ)) * f a +
      ((Fintype.card α - 1 : ℝ) / (Fintype.card α : ℝ)) *
        Probability.avg (fun x : {y : α // y ≠ a} => f x.1) := by
  classical
  have hcard_pos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  have hcardne : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
  have hsub : (Fintype.card {y : α // y ≠ a} : ℝ) = (Fintype.card α : ℝ) - 1 := by
    have hsingle : Fintype.card {x : α // x = a} = 1 := by
      simp
    rw [Fintype.card_subtype_compl, hsingle, Nat.cast_sub (Nat.succ_le_of_lt hcard_pos)]
    simp
  have hsplit : (∑ x : α, f x) = f a + ∑ x : {y : α // y ≠ a}, f x.1 := by
    rw [← Finset.sum_compl_add_sum {a} f, Finset.sum_singleton, add_comm]; congr 1
    rw [Finset.sum_subtype ({a}ᶜ) (p := fun x => x ≠ a) (by intro x; simp) f]
  unfold Probability.avg
  rw [hsplit, hsub]
  rcases eq_or_ne ((Fintype.card α : ℝ) - 1) 0 with hsubcard | hsubcard
  · have hz : Fintype.card {y : α // y ≠ a} = 0 := by
      have := hsub; rw [hsubcard] at this; exact_mod_cast this
    have hsz : (∑ x : {y : α // y ≠ a}, f x.1) = 0 := by
      have : IsEmpty {y : α // y ≠ a} := Fintype.card_eq_zero_iff.mp hz
      rw [Finset.univ_eq_empty (α := {y : α // y ≠ a})]; simp
    rw [hsz, hsubcard]; simp [div_eq_inv_mul]
  · field_simp

omit [Fintype K] [DecidableEq F] in
/-- **Agreement hitting rate at the zero direction.**  The line through `p` in the
zero subfield direction is the constant point `p`, so its hitting rate is the
single-point agreement indicator `[B p = Q(p)]`. -/
theorem agreementHittingRate_zero_dir {n : ℕ}
    (B : (Fin n → F) → F) (Q : MvPolynomial (Fin n) F) (p : Fin n → F) :
    agreementHittingRate (K := K) (F := F) B Q (0, p) =
      Agreement.propIndicator (B p = MvPolynomial.eval p Q) := by
  unfold agreementHittingRate subfieldLineEventDensity lowDegreeAgreementEvent
  simp only []
  rw [show (fun t : F => Agreement.propIndicator
      (B (p + subfieldLineMap (K := K) (F := F) n (0 : Fin n → K) t) =
        MvPolynomial.eval (p + subfieldLineMap (K := K) (F := F) n (0 : Fin n → K) t) Q)) =
      (fun _ : F => Agreement.propIndicator (B p = MvPolynomial.eval p Q)) from by
    funext t
    have : subfieldLineMap (K := K) (F := F) n (0 : Fin n → K) t = 0 := by
      funext i; simp [subfieldLineMap]
    rw [this, add_zero]]
  exact avg_const _

omit [Fintype K] [DecidableEq F] in
/-- **Internal line density at the zero direction equals the per-flat agreement density.**
Averaging the chart hitting rate over bases `x` at internal direction `y = 0` gives
the per-flat agreement density `eventProb (fun x => Q(s.point x) = B (s.point x))`. -/
theorem lineDensity_zero_dir_eq_flatDensity {k' n : ℕ}
    (s : SubfieldAffineFlat K F k' n)
    (B : (Fin n → F) → F) (Q : MvPolynomial (Fin n) F) :
    Probability.avg (fun x : Fin k' → F =>
      agreementHittingRate (K := K) (F := F) B Q
        (flatInternalLineDir (K := K) (F := F) s 0, s.point x)) =
      eventProb (fun x : Fin k' → F =>
        MvPolynomial.eval (s.point x) Q = B (s.point x)) := by
  have hdir : flatInternalLineDir (K := K) (F := F) s 0 = 0 := by
    funext j; simp [flatInternalLineDir]
  rw [hdir, eventProb_eq_avg_propIndicator]
  refine Probability.avg_eq_of_const (fun x => ?_)
  rw [agreementHittingRate_zero_dir]
  rw [show (B (s.point x) = MvPolynomial.eval (s.point x) Q) =
      (MvPolynomial.eval (s.point x) Q = B (s.point x)) from propext eq_comm]

omit [Fintype K] [DecidableEq F] in
/-- **Per-direction point-variance dominates line-variance (core of Lemma 5.4).**
For any ambient direction `u`, the centered second
moment of the line hitting rate `agreementHittingRate B Q (u, ·)` over base points
is at most that of the point indicator (the `u = 0` rate).  Proof: the centered
hitting rate is the line-average of centered point indicators, so Jensen plus
translation invariance of the base average gives the bound. -/
theorem agreementHittingRate_perDir_pointVar_ge {n : ℕ}
    (B : (Fin n → F) → F) (Q : MvPolynomial (Fin n) F) (u : Fin n → K) (μ : ℝ) :
    Probability.avg (fun p : Fin n → F =>
      (agreementHittingRate (K := K) (F := F) B Q (u, p) - μ) ^ (2 : ℕ)) ≤
    Probability.avg (fun p : Fin n → F =>
      (agreementHittingRate (K := K) (F := F) B Q (0, p) - μ) ^ (2 : ℕ)) := by
  classical
  set ind := fun (z : Fin n → F) =>
    Agreement.propIndicator (lowDegreeAgreementEvent (F := F) B Q z) with hind
  have hrate : ∀ (u : Fin n → K) (p : Fin n → F),
      agreementHittingRate (K := K) (F := F) B Q (u, p) =
        Probability.avg (fun t : F => ind (p + subfieldLineMap (K := K) (F := F) n u t)) := by
    intro u p; rfl
  have hjen : ∀ p : Fin n → F,
      (agreementHittingRate (K := K) (F := F) B Q (u, p) - μ) ^ (2 : ℕ) ≤
        Probability.avg (fun t : F =>
          (ind (p + subfieldLineMap (K := K) (F := F) n u t) - μ) ^ (2 : ℕ)) := by
    intro p
    rw [hrate u p,
      ← avg_sub_const (fun t : F => ind (p + subfieldLineMap (K := K) (F := F) n u t)) μ]
    exact avg_sq_ge_sq_avg _
  calc Probability.avg (fun p : Fin n → F =>
          (agreementHittingRate (K := K) (F := F) B Q (u, p) - μ) ^ (2 : ℕ))
      ≤ Probability.avg (fun p : Fin n → F =>
          Probability.avg (fun t : F =>
            (ind (p + subfieldLineMap (K := K) (F := F) n u t) - μ) ^ (2 : ℕ))) :=
        Probability.avg_le_avg' hjen
    _ = Probability.avg (fun t : F => Probability.avg (fun p : Fin n → F =>
          (ind (p + subfieldLineMap (K := K) (F := F) n u t) - μ) ^ (2 : ℕ))) := avg_swap _
    _ = Probability.avg (fun t : F => Probability.avg (fun p : Fin n → F => (ind p - μ) ^ (2 : ℕ))) := by
        refine Probability.avg_eq_of_const (fun t => ?_)
        exact avg_add_right_const (fun z => (ind z - μ) ^ (2 : ℕ)) _
    _ = Probability.avg (fun p : Fin n → F => (ind p - μ) ^ (2 : ℕ)) := avg_const _
    _ = Probability.avg (fun p : Fin n → F =>
          (agreementHittingRate (K := K) (F := F) B Q (0, p) - μ) ^ (2 : ℕ)) := by
        refine Probability.avg_eq_of_const (fun p => ?_)
        rw [hrate 0 p]; congr 1
        rw [show (fun t : F => ind (p + subfieldLineMap (K := K) (F := F) n (0 : Fin n → K) t)) =
            (fun _ : F => ind p) from by
          funext t
          have : subfieldLineMap (K := K) (F := F) n (0 : Fin n → K) t = 0 := by
            funext i; simp [subfieldLineMap]
          rw [this, add_zero]]
        rw [avg_const]

omit [DecidableEq F] in
/-- **Variance over nonzero ambient lines (Lemmas 5.4–5.5).**
If `1 < |K^n|`, the centered second moment of the agreement hitting rate, averaged over the
nonzero-direction ambient subfield lines `{u // u ≠ 0} × (points)`, is at most `1/|K|`.

Proof: the average over all directions is at most `1/|K|`
(`agreementHittingRate_variance_le_inv_card`). It is the mixture, with weights `1/|K^n|` and
`1 − 1/|K^n|`, of the `u = 0` term and the average over `u ≠ 0`
(`avg_split_off_point`). Each nonzero-direction term is at most the `u = 0` term
(`agreementHittingRate_perDir_pointVar_ge`), so the average over `u ≠ 0` is at most the full
average. -/
theorem agreementHittingRate_nonzero_global_variance_le {n : ℕ}
    (B : (Fin n → F) → F) (Q : MvPolynomial (Fin n) F)
    [DecidableEq (Fin n → K)] (hcardgt : 1 < Fintype.card (Fin n → K)) :
    Probability.avg (fun up : {u : Fin n → K // u ≠ 0} × (Fin n → F) =>
      (agreementHittingRate (K := K) (F := F) B Q (up.1.1, up.2) -
        lowDegreeAgreementProb (K := F) (n := n) B Q) ^ (2 : ℕ)) ≤
      1 / (Fintype.card K : ℝ) := by
  classical
  have : Nonempty {u : Fin n → K // u ≠ 0} := by
    rw [← Fintype.card_pos_iff, Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
  set μ := lowDegreeAgreementProb (K := F) (n := n) B Q with hμ
  set h := fun (u : Fin n → K) =>
    Probability.avg (fun p : Fin n → F =>
      (agreementHittingRate (K := K) (F := F) B Q (u, p) - μ) ^ (2 : ℕ)) with hh
  have hLHS : Probability.avg (fun up : {u : Fin n → K // u ≠ 0} × (Fin n → F) =>
      (agreementHittingRate (K := K) (F := F) B Q (up.1.1, up.2) - μ) ^ (2 : ℕ)) =
      Probability.avg (fun u : {u : Fin n → K // u ≠ 0} => h u.1) := by
    rw [avg_prod_eq_avg_right]
  rw [hLHS]
  have hglobal : Probability.avg (fun u : Fin n → K => h u) ≤ 1 / (Fintype.card K : ℝ) := by
    have hg := agreementHittingRate_variance_le_inv_card (K := K) (F := F) (m := n) B Q
    rw [avg_prod_eq_avg_right] at hg
    exact hg
  set Hne := Probability.avg (fun u : {u : Fin n → K // u ≠ 0} => h u.1) with hHne
  have hmono : Hne ≤ h 0 := by
    rw [hHne]
    refine avg_le_of_forall_le (fun u : {u : Fin n → K // u ≠ 0} => h u.1) (fun u => ?_)
    rw [hh]; exact agreementHittingRate_perDir_pointVar_ge (K := K) (F := F) B Q u.1 μ
  set M := (Fintype.card (Fin n → K) : ℝ) with hM
  have hMpos : (0 : ℝ) < M := by rw [hM]; exact_mod_cast (lt_trans Nat.zero_lt_one hcardgt)
  have hsplit2 : Probability.avg (fun u : Fin n → K => h u) = (1 / M) * (h 0) + ((M - 1) / M) * Hne :=
    avg_split_off_point (0 : Fin n → K) h
  have hge : Hne ≤ Probability.avg (fun u : Fin n → K => h u) := by
    rw [hsplit2]
    have hnn : (0 : ℝ) ≤ (1 / M) * (h 0 - Hne) :=
      mul_nonneg (by positivity) (by linarith [hmono])
    have hcoef : (1 / M) * (h 0) + ((M - 1) / M) * Hne - Hne = (1 / M) * (h 0 - Hne) := by
      field_simp; ring
    linarith [hnn, hcoef]
  linarith [hge, hglobal]

omit [DecidableEq F] in
/-- **Variance bound for a flat ensemble from its nonzero marginalization.**

Let `flatOf : Flat → SubfieldAffineFlat K F k' n` be a finite nonempty family of flats, assume
`1 < |K^{k'}|` and `1 < |K^n|`, and suppose the joint
`(nonzero internal direction y, flat, chart point x)` sampler marginalizes to the nonzero
ambient subfield-line sampler: for every real function `g`,

  `avg_{((y≠0, flat), x)} g (flatInternalLineDir (flatOf flat) y, (flatOf flat).point x)
     = avg_{(u≠0, p)} g (u, p)`  (`hmarg`).

Then the per-flat agreement density of `Q` against `B` has centered second moment at most
`1/|K|`. For the ensembles used, `hmarg` is `flatInternalLine_nonzeroMarginalizes`.

The proof follows Sections 5.4–5.5 of the paper:
* (A) Jensen (`subspace_density_variance_le_line_density_variance`, `Line := y`) bounds
  `V := avg_flat (flatDensity − μ)²` by the joint `avg_{(flat,y)} (lineDensity − μ)²`;
* (B) by `lineDensity_zero_dir_eq_flatDensity` the `y = 0` part of that average is `V`, so
  `avg_split_off_point` gives `V ≤ V_{≠0}`;
* (C) Jensen again moves the square inside the base average;
* (D) the marginalization `hmarg`;
* (E) `agreementHittingRate_nonzero_global_variance_le` (`≤ 1/|K|`). -/
theorem flatAgreementDensity_variance_le_of_nonzeroMarginalization {k' n : ℕ}
    {Flat : Type*} [Fintype Flat] [Nonempty Flat]
    [DecidableEq (Fin n → K)] [DecidableEq (Fin k' → K)]
    (flatOf : Flat → SubfieldAffineFlat K F k' n)
    (B : (Fin n → F) → F) (Q : MvPolynomial (Fin n) F)
    (hcardgt : 1 < Fintype.card (Fin k' → K))
    (hcardgtn : 1 < Fintype.card (Fin n → K))
    (hmarg : ∀ g : ((Fin n → K) × (Fin n → F)) → ℝ,
      Probability.avg (fun s : ({y : Fin k' → K // y ≠ 0} × Flat) × (Fin k' → F) =>
        g (flatInternalLineDir (K := K) (F := F) (flatOf s.1.2) s.1.1.1,
          (flatOf s.1.2).point s.2)) =
      Probability.avg (fun up : {u : Fin n → K // u ≠ 0} × (Fin n → F) => g (up.1.1, up.2))) :
    Probability.avg (fun c : Flat =>
      (eventProb (fun x : Fin k' → F =>
          MvPolynomial.eval ((flatOf c).point x) Q = B ((flatOf c).point x))
        - lowDegreeAgreementProb (K := F) (n := n) B Q) ^ (2 : ℕ)) ≤
      1 / (Fintype.card K : ℝ) := by
  classical
  set μ := lowDegreeAgreementProb (K := F) (n := n) B Q with hμ
  set V := Probability.avg (fun c : Flat =>
      (eventProb (fun x : Fin k' → F =>
          MvPolynomial.eval ((flatOf c).point x) Q = B ((flatOf c).point x)) - μ) ^ (2 : ℕ))
    with hV
  set LD := fun (c : Flat) (y : Fin k' → K) =>
    Probability.avg (fun x : Fin k' → F =>
      agreementHittingRate (K := K) (F := F) B Q
        (flatInternalLineDir (K := K) (F := F) (flatOf c) y, (flatOf c).point x)) with hLD
  -- (A) Jensen reduction with `Line := y`.
  have hjensen :=
    subspace_density_variance_le_line_density_variance
      (Subspace := Flat) (Line := Fin k' → K)
      (lineDensity := fun c y => LD c y)
      (subspaceDensity := fun c =>
        eventProb (fun x : Fin k' → F =>
          MvPolynomial.eval ((flatOf c).point x) Q = B ((flatOf c).point x)))
      (globalDensity := μ)
      (fun c => by
        rw [hLD]
        exact flatAgreementDensity_eq_avg_internalLine (K := K) (F := F) (flatOf c) B Q)
  set J := Probability.avg (fun sample : Flat × (Fin k' → K) => (LD sample.1 sample.2 - μ) ^ (2 : ℕ))
    with hJ
  have hVJ : V ≤ J := hjensen
  have hJ_swap : J = Probability.avg (fun y : Fin k' → K =>
      Probability.avg (fun c : Flat => (LD c y - μ) ^ (2 : ℕ))) := by
    rw [hJ, avg_prod_eq_avg_right]
    exact avg_swap (fun c y => (LD c y - μ) ^ (2 : ℕ))
  have hsplit := avg_split_off_point (0 : Fin k' → K)
    (fun y : Fin k' → K => Probability.avg (fun c : Flat => (LD c y - μ) ^ (2 : ℕ)))
  rw [hJ_swap] at hVJ
  rw [hsplit] at hVJ
  -- (B) the `y = 0` slice equals `V`.
  have hzero : Probability.avg (fun c : Flat => (LD c 0 - μ) ^ (2 : ℕ)) = V := by
    rw [hV]
    refine Probability.avg_eq_of_const (fun c => ?_)
    rw [hLD]; simp only []
    rw [lineDensity_zero_dir_eq_flatDensity (K := K) (F := F) (flatOf c) B Q]
  rw [hzero] at hVJ
  set Vne := Probability.avg (fun y : {z : Fin k' → K // z ≠ 0} =>
      Probability.avg (fun c : Flat => (LD c y.1 - μ) ^ (2 : ℕ))) with hVne
  -- (C)+(D)+(E): the nonzero average is `≤ 1/|K|`.
  have hNe_le : Vne ≤ 1 / (Fintype.card K : ℝ) := by
    -- rewrite `Vne` as an average over `({y≠0} × Flat)` of `(LD c y − μ)²`.
    have hVne' : Vne = Probability.avg (fun yc : {z : Fin k' → K // z ≠ 0} × Flat =>
        (LD yc.2 yc.1.1 - μ) ^ (2 : ℕ)) := by
      rw [hVne,
        ← avg_prod_eq_avg_right
          (fun yc : {z : Fin k' → K // z ≠ 0} × Flat => (LD yc.2 yc.1.1 - μ) ^ (2 : ℕ))]
    rw [hVne']
    -- (C) inner Jensen: push the square inside the base average (`LD` is an `avg_x`).
    refine le_trans (Probability.avg_le_avg' (g := fun yc : {z : Fin k' → K // z ≠ 0} × Flat =>
        Probability.avg (fun x : Fin k' → F =>
          (agreementHittingRate (K := K) (F := F) B Q
            (flatInternalLineDir (K := K) (F := F) (flatOf yc.2) yc.1.1,
              (flatOf yc.2).point x) - μ) ^ (2 : ℕ))) (fun yc => ?_)) ?_
    · rw [hLD]; simp only []
      rw [← avg_sub_const (fun x : Fin k' → F =>
        agreementHittingRate (K := K) (F := F) B Q
          (flatInternalLineDir (K := K) (F := F) (flatOf yc.2) yc.1.1,
            (flatOf yc.2).point x)) μ]
      exact avg_sq_ge_sq_avg _
    · -- Rewrite as a single product average, apply (D) `hmarg`, then (E).
      rw [← avg_prod_eq_avg_right
        (fun s : ({z : Fin k' → K // z ≠ 0} × Flat) × (Fin k' → F) =>
          (agreementHittingRate (K := K) (F := F) B Q
            (flatInternalLineDir (K := K) (F := F) (flatOf s.1.2) s.1.1.1,
              (flatOf s.1.2).point s.2) - μ) ^ (2 : ℕ))]
      rw [hmarg (fun up => (agreementHittingRate (K := K) (F := F) B Q up - μ) ^ (2 : ℕ))]
      exact agreementHittingRate_nonzero_global_variance_le (K := K) (F := F) B Q hcardgtn
  -- V ≤ (1/N) V + (1 − 1/N) Vne gives V ≤ Vne ≤ 1/|K|.
  set N := (Fintype.card (Fin k' → K) : ℝ) with hN
  have hNpos : (0 : ℝ) < N := by
    rw [hN]; exact_mod_cast (lt_trans Nat.zero_lt_one hcardgt)
  have hkey : V ≤ (1 / N) * V + ((N - 1) / N) * Vne := hVJ
  have hVle : V ≤ Vne := by
    have h1 : (N - 1) / N > 0 := div_pos (by
      have : (1 : ℝ) < N := by rw [hN]; exact_mod_cast hcardgt
      linarith) hNpos
    have hstep : ((N - 1) / N) * V ≤ ((N - 1) / N) * Vne := by
      have heq : V - (1 / N) * V = ((N - 1) / N) * V := by field_simp
      linarith [hkey]
    exact le_of_mul_le_mul_left hstep h1
  linarith [hVle, hNe_le]


end

end
end PCP.MRLowDegree
