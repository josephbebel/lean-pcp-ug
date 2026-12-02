import PCP.RobustLTC.CBound
import PCP.Composition.PaperSoundness
import PCP.Polynomial.SchwartzZippel
import PCP.BGHSV04.Verifier.TestPredicates

/-!
# Claim 8.4: robustness of the Zero Propagation test

This file formalizes the line-level distance argument of Claim 8.4 (§8.1) of Ben-Sasson, Goldreich,
Harsha, Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*.
After the paper's interpolation step with `|H| > d`, an accepting zero-propagation line is a pair
of equal evaluations of a degree-`≤ d` polynomial.  The proof keeps the whole line, applies the
univariate root bound to the two corrected polynomials, and then subtracts the distances between
each observed line table and its corrected polynomial before averaging.

The interpolation construction and the verifier of §6--§7 are not part of this file.  The explicit
polynomial representations and the bound on the probability of the corrected identity are
hypotheses here, in the form the paper's argument supplies them.

## Main results

* `zeroPropagation_expectedDistance_ge_claim84`: Claim 8.4 for the diagonal line code.
* `zeroPropagationQuery_expectedDistance_ge_accepts`: the relational form of Claim 8.4 for
  Equation (4), measured on the verifier's query word including the interpolation-node answers.
-/

namespace PCP.BGHSV04
section


open PCP.RobustLTC
open PCP.RobustLTC.Proximity

noncomputable section

set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

/-- The two-table values read across one complete axis-parallel line. -/
def zeroPropagationView {F Ω : Type*}
    (top bot : Ω → F → F) (ω : Ω) : (Fin 2 × F) → F :=
  fun i => ![top ω i.2, bot ω i.2] i.1

/-- The line-level accepting code after the paper's interpolation-to-diagonal step. -/
def zeroPropagationCode {F : Type*} [Field F]
    (d : ℕ) : Set ((Fin 2 × F) → F) :=
  {w | ∃ p : Polynomial F, p.natDegree ≤ d ∧
      (∀ t : F, w (0, t) = p.eval t) ∧
      (∀ t : F, w (1, t) = p.eval t)}

/-- The accepting line code of Equation (4): the second restriction is a degree-`≤ d`
polynomial `p`, and the first is the degree-`≤ d` polynomial `q` whose coefficients are the values
of `p` at the interpolation nodes.  Unlike `zeroPropagationCode`, the two restrictions need not be
the same polynomial. -/
def zeroPropagationRelationCode {F : Type*} [Field F]
    {h : ℕ} (d : ℕ) (nodes : Fin h → F) : Set ((Fin 2 × F) → F) :=
  {w | ∃ p q : Polynomial F,
      p.natDegree ≤ d ∧ q.natDegree ≤ d ∧
      (∀ t : F, w (0, t) = q.eval t) ∧
      (∀ t : F, w (1, t) = p.eval t) ∧
      (∀ t : F, q.eval t = ∑ k : Fin h, p.eval (nodes k) * t ^ (k : ℕ))}

/-- The polynomial in the right-hand side of Equation (4). -/
def zeroPropagationInterpolant {F : Type*} [CommSemiring F]
    {h : ℕ} (p : Polynomial F) (nodes : Fin h → F) : Polynomial F :=
  ∑ k : Fin h, Polynomial.C (p.eval (nodes k)) * Polynomial.X ^ (k : ℕ)

theorem eval_zeroPropagationInterpolant
    {F : Type*} [CommSemiring F] {h : ℕ}
    (p : Polynomial F) (nodes : Fin h → F) (t : F) :
    (zeroPropagationInterpolant p nodes).eval t =
      ∑ k : Fin h, p.eval (nodes k) * t ^ (k : ℕ) := by
  change (Polynomial.evalRingHom t)
      (∑ k : Fin h, Polynomial.C (p.eval (nodes k)) * Polynomial.X ^ (k : ℕ)) = _
  rw [map_sum]
  simp

theorem zeroPropagationRelationCode_nonempty
    {F : Type*} [Field F] {h : ℕ} (d : ℕ) (nodes : Fin h → F) :
    (zeroPropagationRelationCode d nodes : Set ((Fin 2 × F) → F)).Nonempty := by
  let w : (Fin 2 × F) → F := fun _ => 0
  refine ⟨w, ?_⟩
  refine ⟨0, 0, by simp, by simp, ?_, ?_, ?_⟩
  · intro t
    simp [w]
  · intro t
    simp [w]
  · intro t
    simp

/-- The query-level predicate `zeroPropagationQueryAccepts` keeps the node answers separate.  When
it holds, with the node answers equal to the previous restriction at the nodes, the line view lies
in the relational code `zeroPropagationRelationCode`. -/
theorem zeroPropagationQueryAccepts_mem_relationCode
    {F : Type*} [Field F] [Fintype F] {h : ℕ}
    (d : ℕ) (nodes : Fin h → F)
    (previous current : F → F) (nodeValues : Fin h → F)
    (haccepts : zeroPropagationQueryAccepts d nodes previous current nodeValues) :
    zeroPropagationView (fun _ t => current t) (fun _ t => previous t) () ∈
      zeroPropagationRelationCode d nodes := by
  rcases haccepts with ⟨hprevious, hcurrent, hequation, hnode⟩
  rcases hprevious with ⟨p, hpdeg, hpeval⟩
  rcases hcurrent with ⟨q, hqdeg, hqeval⟩
  refine ⟨p, q, hpdeg, hqdeg, ?_, ?_, ?_⟩
  · intro t
    exact hqeval t
  · intro t
    exact hpeval t
  · intro t
    rw [← hqeval t, hequation t]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hnode k, ← hpeval (nodes k)]

/-- The accepting code of Equation (4) on the expanded query carrier, which also records the
answers read at the interpolation nodes. -/
def zeroPropagationQueryRelationCode {F : Type*} [Field F] [Fintype F]
    {h : ℕ} (d : ℕ) (nodes : Fin h → F) :
    Set (zeroPropagationQueryIndex F h → F) :=
  {w | ∃ p q : Polynomial F,
      p.natDegree ≤ d ∧ q.natDegree ≤ d ∧
      (∀ t : F, w (Sum.inl ((1 : Fin 2), t)) = p.eval t) ∧
      (∀ t : F, w (Sum.inl ((0 : Fin 2), t)) = q.eval t) ∧
      (∀ k : Fin h, w (Sum.inr k) = p.eval (nodes k)) ∧
      (∀ t : F, q.eval t = ∑ k : Fin h, p.eval (nodes k) * t ^ (k : ℕ))}

theorem zeroPropagationQueryAccepts_iff_mem_relationCode
    {F : Type*} [Field F] [Fintype F] {h : ℕ}
    (d : ℕ) (nodes : Fin h → F)
    (w : zeroPropagationQueryIndex F h → F) :
    (zeroPropagationQueryAccepts d nodes
        (fun t : F => w (Sum.inl ((1 : Fin 2), t)))
        (fun t : F => w (Sum.inl ((0 : Fin 2), t)))
        (fun k : Fin h => w (Sum.inr k)) ∧
      (∀ k : Fin h,
        w (Sum.inr k) = w (Sum.inl ((1 : Fin 2), nodes k)))) ↔
      w ∈ zeroPropagationQueryRelationCode d nodes := by
  constructor
  · rintro ⟨haccepts, hnode⟩
    rcases haccepts with ⟨hprevious, hcurrent, hequation, hnode'⟩
    rcases hprevious with ⟨p, hpdeg, hpeval⟩
    rcases hcurrent with ⟨q, hqdeg, hqeval⟩
    refine ⟨p, q, hpdeg, hqdeg, ?_, ?_, ?_, ?_⟩
    · intro t
      exact hpeval t
    · intro t
      exact hqeval t
    · intro k
      exact (hnode k).trans (hpeval (nodes k))
    · intro t
      rw [← hqeval t, hequation t]
      apply Finset.sum_congr rfl
      intro k hk
      change w (Sum.inr k) * t ^ (k : ℕ) = p.eval (nodes k) * t ^ (k : ℕ)
      exact congrArg (fun z : F => z * t ^ (k : ℕ))
        ((hnode k).trans (hpeval (nodes k)))
  · rintro ⟨p, q, hpdeg, hqdeg, hprevious, hcurrent, hnode, hequation⟩
    constructor
    · refine ⟨?_, ?_, ?_, ?_⟩
      · exact ⟨p, hpdeg, hprevious⟩
      · exact ⟨q, hqdeg, hcurrent⟩
      · intro t
        calc
          w (Sum.inl ((0 : Fin 2), t)) = q.eval t := hcurrent t
          _ = ∑ k : Fin h, p.eval (nodes k) * t ^ (k : ℕ) := hequation t
          _ = ∑ k : Fin h, w (Sum.inr k) * t ^ (k : ℕ) := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [hnode k]
      · intro k
        exact (hnode k).trans (hprevious (nodes k)).symm
    · intro k
      rw [hnode k, hprevious (nodes k)]

theorem zeroPropagationQueryRelationCode_project_mem
    {F : Type*} [Field F] [Fintype F] {h : ℕ}
    (d : ℕ) (nodes : Fin h → F)
    (w : zeroPropagationQueryIndex F h → F)
    (hw : w ∈ zeroPropagationQueryRelationCode d nodes) :
    (fun q : Fin 2 × F => w (Sum.inl q)) ∈ zeroPropagationRelationCode d nodes := by
  rcases hw with ⟨p, q, hpdeg, hqdeg, hprev, hcurr, hnode, hequation⟩
  refine ⟨p, q, hpdeg, hqdeg, ?_, ?_, ?_⟩
  · intro t
    exact hcurr t
  · intro t
    exact hprev t
  · exact hequation

theorem zeroPropagationQueryRelationCode_nonempty
    {F : Type*} [Field F] [Fintype F] {h : ℕ}
    (d : ℕ) (nodes : Fin h → F) :
    (zeroPropagationQueryRelationCode d nodes :
      Set (zeroPropagationQueryIndex F h → F)).Nonempty := by
  let w : zeroPropagationQueryIndex F h → F := fun _ => 0
  refine ⟨w, ?_⟩
  refine ⟨0, 0, by simp, by simp, ?_, ?_, ?_, ?_⟩
  · intro t
    simp [w]
  · intro t
    simp [w]
  · intro k
    simp [w]
  · intro t
    simp

/-- The distance of a query word from `zeroPropagationQueryRelationCode` is at least the distance of
its line part from `zeroPropagationRelationCode`, scaled by the ratio of carrier sizes.  The ratio
is explicit because the node answers occupy additional coordinates in the query word. -/
theorem zeroPropagationQueryDistance_ge_projectedRelationDistance
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {h : ℕ}
    (d : ℕ) (nodes : Fin h → F)
    (w : zeroPropagationQueryIndex F h → F) :
    ((Fintype.card (Fin 2 × F) : ℝ) /
        (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
        distanceToCode (zeroPropagationRelationCode d nodes)
          (fun q : Fin 2 × F => w (Sum.inl q)) ≤
      distanceToCode (zeroPropagationQueryRelationCode d nodes) w := by
  classical
  have hlinePos : (0 : ℝ) < Fintype.card (Fin 2 × F) := by
    exact_mod_cast Fintype.card_pos
  have hqueryPos : (0 : ℝ) < Fintype.card (zeroPropagationQueryIndex F h) := by
    exact_mod_cast Fintype.card_pos
  have hC : (zeroPropagationQueryRelationCode d nodes :
      Set (zeroPropagationQueryIndex F h → F)).Nonempty :=
    zeroPropagationQueryRelationCode_nonempty d nodes
  let queryCandidates : Finset (zeroPropagationQueryIndex F h → F) :=
    (Finset.univ : Finset (zeroPropagationQueryIndex F h → F)).filter
      (fun c => c ∈ zeroPropagationQueryRelationCode d nodes)
  have hqueryCandidates : queryCandidates.Nonempty := by
    rcases hC with ⟨c, hc⟩
    exact ⟨c, by simp [queryCandidates, hc]⟩
  change ((Fintype.card (Fin 2 × F) : ℝ) /
      (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
      distanceToCode (zeroPropagationRelationCode d nodes)
        (fun q : Fin 2 × F => w (Sum.inl q)) ≤
    (if h : queryCandidates.Nonempty then
      queryCandidates.inf' h (fun c => relativeDistance w c) else 0)
  split
  · next hCand =>
      apply Finset.le_inf' hCand
      intro c hc
      have hcCode : c ∈ zeroPropagationQueryRelationCode d nodes :=
        (Finset.mem_filter.mp hc).2
      have hcProj := zeroPropagationQueryRelationCode_project_mem d nodes c hcCode
      have hlineLe := distanceToCode_le
        (C := zeroPropagationRelationCode d nodes)
        (r := fun q : Fin 2 × F => w (Sum.inl q)) hcProj
      have hscale :
          ((Fintype.card (Fin 2 × F) : ℝ) /
              (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
              relativeDistance
                (fun q : Fin 2 × F => w (Sum.inl q))
                (fun q : Fin 2 × F => c (Sum.inl q)) ≤
            relativeDistance w c := by
        have hsubset :
            (Finset.univ.filter (fun q : Fin 2 × F =>
              w (Sum.inl q) ≠ c (Sum.inl q))).card ≤
              (Finset.univ.filter (fun q : zeroPropagationQueryIndex F h =>
                w q ≠ c q)).card := by
          let embed : (Fin 2 × F) → zeroPropagationQueryIndex F h := Sum.inl
          refine Finset.card_le_card_of_injOn embed ?_ ?_
          · intro q hq
            have hq' : w (Sum.inl q) ≠ c (Sum.inl q) :=
              (Finset.mem_filter.mp hq).2
            apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_univ _, ?_⟩
            intro heq
            apply hq'
            exact heq
          · intro a ha b hb hab
            exact Sum.inl.inj hab
        have hcard :
            (hammingDistance
                (fun q : Fin 2 × F => w (Sum.inl q))
                (fun q : Fin 2 × F => c (Sum.inl q)) : ℝ) ≤
              hammingDistance w c := by
          exact_mod_cast hsubset
        unfold relativeDistance
        have hcardLine :
            (Fintype.card (Fin 2 × F) : ℝ) ≠ 0 := ne_of_gt hlinePos
        have hcardQuery :
            (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) ≠ 0 :=
          ne_of_gt hqueryPos
        field_simp [hcardLine, hcardQuery]
        exact hcard
      exact (mul_le_mul_of_nonneg_left hlineLe (by positivity)).trans hscale
  · next hEmpty =>
      exact (hEmpty hqueryCandidates).elim

/-- The zero codeword witnesses that every line-level accepting code is nonempty. -/
theorem zeroPropagationCode_nonempty
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (d : ℕ) :
    (zeroPropagationCode d : Set ((Fin 2 × F) → F)).Nonempty := by
  let w : (Fin 2 × F) → F := fun _ => 0
  refine ⟨w, ?_⟩
  refine ⟨0, by simp, ?_, ?_⟩ <;> intro t <;> simp [w]

/-- Exact relative distance of a pair of line tables from the accepting line code. -/
def zeroPropagationDistance {F Ω : Type*} [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) (top bot : Ω → F → F) (ω : Ω) : ℝ :=
  distanceToCode (zeroPropagationCode d) (zeroPropagationView top bot ω)

/-- Convert a finite Hamming-count lower bound into relative distance. -/
theorem relativeDistance_ge_of_hammingDistance_ge
    {Index Alphabet : Type*} [Fintype Index] [Fintype Alphabet]
    [DecidableEq Index] [DecidableEq Alphabet]
    {x y : Index → Alphabet} {a : ℕ}
    (h : a ≤ PCP.RobustLTC.hammingDistance x y) :
    (a : ℝ) / (Fintype.card Index : ℝ) ≤ relativeDistance x y := by
  unfold relativeDistance
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

/-- Two distinct polynomials of degree `≤ d` disagree on at least `|F| - d` field points. -/
theorem polynomial_eval_hammingDistance_ge
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} {p q : Polynomial F}
    (hpdeg : p.natDegree ≤ d) (hqdeg : q.natDegree ≤ d) (hneq : p ≠ q) :
    Fintype.card F - d ≤
      hammingDistance (fun t : F => p.eval t) (fun t : F => q.eval t) := by
  have hpoly : p - q ≠ 0 := by
    intro hzero
    apply hneq
    apply Polynomial.ext
    intro t
    have hval := congrArg (fun r : Polynomial F => r.coeff t) hzero
    exact sub_eq_zero.mp (by
      simpa only [Polynomial.coeff_sub, Polynomial.coeff_zero] using hval)
  have hroot : Probability.eventProb (fun t : F => p.eval t = q.eval t) ≤
      (d : ℝ) / (Fintype.card F : ℝ) := by
    have h := PCP.polynomial_zero_eventProb_le_natDegree_div_card (p - q) hpoly
    have hdeg : (p - q).natDegree ≤ d := by
      exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le hpdeg hqdeg)
    have hdegR : ((p - q).natDegree : ℝ) ≤ d := by
      exact_mod_cast hdeg
    have heq : (fun t : F => (p - q).eval t = 0) =
        fun t => p.eval t = q.eval t := by
      funext t
      simp [sub_eq_zero]
    rw [heq] at h
    exact h.trans (div_le_div_of_nonneg_right hdegR (Nat.cast_nonneg _))
  let good : Finset F := Finset.univ.filter fun t => p.eval t ≠ q.eval t
  have hgood : (good.card : ℝ) / (Fintype.card F : ℝ) ≥
      1 - (d : ℝ) / (Fintype.card F : ℝ) := by
    have hcomp := Probability.eventProb_not_eq_one_sub
      (fun t : F => p.eval t = q.eval t)
    have hprob : Probability.eventProb (fun t : F => t ∈ good) =
        (good.card : ℝ) / (Fintype.card F : ℝ) :=
      Probability.eventProb_mem_finset good
    have heq : (fun t : F => p.eval t ≠ q.eval t) = fun t => t ∈ good := by
      funext t
      simp [good]
    have hneprob : Probability.eventProb (fun t : F => p.eval t ≠ q.eval t) =
        1 - Probability.eventProb (fun t : F => p.eval t = q.eval t) := by
      exact hcomp
    rw [heq, hprob] at hneprob
    linarith [hneprob, hroot]
  have hgoodNat : Fintype.card F - d ≤ good.card := by
    have hcardF : (Fintype.card F : ℝ) > 0 := by
      exact_mod_cast Fintype.card_pos
    have hcard' : (1 - (d : ℝ) / (Fintype.card F : ℝ)) *
        (Fintype.card F : ℝ) ≤ good.card := by
      exact (le_div_iff₀ hcardF).mp hgood
    have hcard : (Fintype.card F : ℝ) - (d : ℝ) ≤ good.card := by
      have heq : (1 - (d : ℝ) / (Fintype.card F : ℝ)) *
          (Fintype.card F : ℝ) = (Fintype.card F : ℝ) - d := by
        field_simp [ne_of_gt hcardF]
      rw [heq] at hcard'
      exact hcard'
    by_cases hdc : d ≤ Fintype.card F
    · rw [← Nat.cast_sub hdc] at hcard
      exact_mod_cast hcard
    · have hsub : Fintype.card F - d = 0 :=
        Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hdc)
      rw [hsub]
      exact Nat.zero_le _
  simpa [good, hammingDistance] using hgoodNat

/-- Robustness of Equation (4) on one complete axis-parallel line: if the corrected current
polynomial differs from the interpolant of the corrected previous polynomial, then the line view is
at relative distance at least `(1 - correctedDegree / |F|) / 2` from every relational codeword. -/
theorem corrected_relation_pair_distance_ge
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {h lineDegree correctedDegree : ℕ} (nodes : Fin h → F)
    {previous current : F → F} {pprev pcurrent : Polynomial F}
    (hprev : ∀ t, previous t = pprev.eval t)
    (hcurr : ∀ t, current t = pcurrent.eval t)
    (hdegPrev : pprev.natDegree ≤ correctedDegree)
    (hdegCurr : pcurrent.natDegree ≤ correctedDegree)
    (hlineDegree : lineDegree ≤ correctedDegree)
    (hrel : ∃ t : F,
      pcurrent.eval t ≠ (zeroPropagationInterpolant pprev nodes).eval t) :
    ∀ w ∈ zeroPropagationRelationCode lineDegree nodes,
      ((1 - (correctedDegree : ℝ) / (Fintype.card F : ℝ)) / 2 : ℝ) ≤
        relativeDistance
          (zeroPropagationView (fun _ t => current t) (fun _ t => previous t) ()) w := by
  intro w hw
  rcases hw with ⟨p, q, hpdeg, hqdeg, hwcurr, hwprev, hequation⟩
  have hneq : pprev ≠ p ∨ pcurrent ≠ q := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hpprev, hpcurrent⟩
    rcases hrel with ⟨t, ht⟩
    apply ht
    rw [hpcurrent, hpprev]
    simpa [eval_zeroPropagationInterpolant] using hequation t
  have hpair : Fintype.card F - correctedDegree ≤
      hammingDistance
        (zeroPropagationView (fun _ t => current t) (fun _ t => previous t) ()) w := by
    rcases hneq with hpneq | hqneq
    · have hline := polynomial_eval_hammingDistance_ge hdegPrev
        (hpdeg.trans hlineDegree) hpneq
      have hembed : hammingDistance (fun t : F => previous t)
          (fun t : F => p.eval t) ≤
          hammingDistance
            (zeroPropagationView (fun _ t => current t) (fun _ t => previous t) ()) w := by
        unfold hammingDistance
        let embed : F → Fin 2 × F := fun t => (1, t)
        refine Finset.card_le_card_of_injOn embed ?_ ?_
        · intro t ht
          have ht' : previous t ≠ p.eval t :=
            (Finset.mem_filter.mp ht).2
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, ?_⟩
          simpa [embed, zeroPropagationView, hwprev t] using ht'
        · intro a ha b hb hab
          exact congrArg Prod.snd hab
      have hline' : Fintype.card F - correctedDegree ≤
          hammingDistance (fun t : F => previous t) (fun t : F => p.eval t) := by
        simpa only [hprev] using hline
      exact hline'.trans hembed
    · have hline := polynomial_eval_hammingDistance_ge hdegCurr
        (hqdeg.trans hlineDegree) hqneq
      have hembed : hammingDistance (fun t : F => current t)
          (fun t : F => q.eval t) ≤
          hammingDistance
            (zeroPropagationView (fun _ t => current t) (fun _ t => previous t) ()) w := by
        unfold hammingDistance
        let embed : F → Fin 2 × F := fun t => (0, t)
        refine Finset.card_le_card_of_injOn embed ?_ ?_
        · intro t ht
          have ht' : current t ≠ q.eval t :=
            (Finset.mem_filter.mp ht).2
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, ?_⟩
          simpa [embed, zeroPropagationView, hwcurr t] using ht'
        · intro a ha b hb hab
          exact congrArg Prod.snd hab
      have hline' : Fintype.card F - correctedDegree ≤
          hammingDistance (fun t : F => current t) (fun t : F => q.eval t) := by
        simpa only [hcurr] using hline
      exact hline'.trans hembed
  by_cases hdc : correctedDegree ≤ Fintype.card F
  · have hrel := relativeDistance_ge_of_hammingDistance_ge hpair
    rw [Nat.cast_sub hdc] at hrel
    have hcardR : (0 : ℝ) < Fintype.card F := by
      exact_mod_cast Fintype.card_pos
    simp only [Fintype.card_prod, Fintype.card_fin] at hrel
    have heq : (1 - (correctedDegree : ℝ) / (Fintype.card F : ℝ)) / 2 =
        ((Fintype.card F : ℝ) - correctedDegree) /
          (Fintype.card (Fin 2 × F) : ℝ) := by
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      field_simp [ne_of_gt hcardR]
      ring
    rw [heq]
    simpa only [Fintype.card_prod, Fintype.card_fin] using hrel
  · have hneg : (1 - (correctedDegree : ℝ) / (Fintype.card F : ℝ)) / 2 ≤ 0 := by
      have hdc' : (Fintype.card F : ℝ) ≤ correctedDegree := by
        exact_mod_cast (Nat.le_of_not_ge hdc)
      have hcardR : (0 : ℝ) < Fintype.card F := by
        exact_mod_cast Fintype.card_pos
      have hone : (1 : ℝ) ≤ (correctedDegree : ℝ) / (Fintype.card F : ℝ) := by
        apply (le_div_iff₀ hcardR).2
        simpa using hdc'
      linarith
    exact hneg.trans (relativeDistance_nonneg _ _)

/-- Finite Hamming distance satisfies the triangle inequality. -/
theorem hammingDistance_sub_le
    {Index Alphabet : Type*} [Fintype Index] [DecidableEq Index]
    [DecidableEq Alphabet]
    {x y z : Index → Alphabet} :
    hammingDistance x z ≤ hammingDistance x y + hammingDistance y z := by
  classical
  unfold hammingDistance
  let A := (Finset.univ : Finset Index).filter (fun i => x i ≠ y i)
  let B := (Finset.univ : Finset Index).filter (fun i => y i ≠ z i)
  have hsubset : (Finset.univ : Finset Index).filter (fun i => x i ≠ z i) ⊆ A ∪ B := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases hxy : x i = y i
    · apply Finset.mem_union.mpr
      right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        intro hyz
        apply hi
        rw [hxy, hyz]
        ⟩
    · apply Finset.mem_union.mpr
      left
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
  calc
    _ ≤ (A ∪ B).card := Finset.card_le_card hsubset
    _ ≤ A.card + B.card := Finset.card_union_le _ _
    _ = _ := by rfl

/-- A corrected pair of distinct degree-bounded polynomials is far from every diagonal codeword. -/
theorem corrected_pair_distance_ge
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} {top bot : F → F} {ptop pbot : Polynomial F}
    (htop : ∀ t, top t = ptop.eval t)
    (hbot : ∀ t, bot t = pbot.eval t)
    (hdegTop : ptop.natDegree ≤ d) (hdegBot : pbot.natDegree ≤ d)
    (hneq : top ≠ bot) :
    ∀ w ∈ zeroPropagationCode d,
      ((1 - (d : ℝ) / (Fintype.card F : ℝ)) / 2 : ℝ) ≤
        relativeDistance (zeroPropagationView (fun _ t => top t) (fun _ t => bot t) ()) w := by
  intro w hw
  rcases hw with ⟨p, hpdeg, hwtop, hwbot⟩
  have hpoly : ptop - pbot ≠ 0 := by
    intro hzero
    apply hneq
    funext t
    rw [htop t, hbot t]
    have hval := congrArg (fun q : Polynomial F => q.eval t) hzero
    have hval' : ptop.eval t - pbot.eval t = 0 := by
      simpa using hval
    exact sub_eq_zero.mp hval'
  have hroot : Probability.eventProb (fun t : F => ptop.eval t = pbot.eval t) ≤
      (d : ℝ) / (Fintype.card F : ℝ) := by
    have h := PCP.polynomial_zero_eventProb_le_natDegree_div_card (ptop - pbot) hpoly
    have hdeg : (ptop - pbot).natDegree ≤ d := by
      exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdegTop hdegBot)
    have hdegR : ((ptop - pbot).natDegree : ℝ) ≤ d := by
      exact_mod_cast hdeg
    have heq : (fun t : F => (ptop - pbot).eval t = 0) =
        fun t => ptop.eval t = pbot.eval t := by
      funext t
      simp [sub_eq_zero]
    rw [heq] at h
    exact h.trans (div_le_div_of_nonneg_right hdegR (Nat.cast_nonneg _))
  have hbad : (Fintype.card F : ℕ) - d ≤
      hammingDistance (zeroPropagationView (fun _ t => top t) (fun _ t => bot t) ()) w := by
    let good : Finset F := Finset.univ.filter fun t => ptop.eval t ≠ pbot.eval t
    have hgood : (good.card : ℝ) / (Fintype.card F : ℝ) ≥
        1 - (d : ℝ) / (Fintype.card F : ℝ) := by
      have hcomp := Probability.eventProb_not_eq_one_sub
        (fun t : F => ptop.eval t = pbot.eval t)
      have hprob : Probability.eventProb (fun t : F => t ∈ good) =
          (good.card : ℝ) / (Fintype.card F : ℝ) := Probability.eventProb_mem_finset good
      have heq : (fun t : F => ptop.eval t ≠ pbot.eval t) = fun t => t ∈ good := by
        funext t
        simp [good]
      have hneprob : Probability.eventProb (fun t : F => ptop.eval t ≠ pbot.eval t) =
          1 - Probability.eventProb (fun t : F => ptop.eval t = pbot.eval t) := by
        change Probability.eventProb (fun t : F => ptop.eval t ≠ pbot.eval t) =
          1 - Probability.eventProb (fun t : F => ptop.eval t = pbot.eval t) at hcomp
        exact hcomp
      rw [heq, hprob] at hneprob
      linarith [hneprob, hroot]
    have hgoodNat : Fintype.card F - d ≤ good.card := by
      have hcardF : (Fintype.card F : ℝ) > 0 := by exact_mod_cast Fintype.card_pos
      have hcard' : (1 - (d : ℝ) / (Fintype.card F : ℝ)) *
          (Fintype.card F : ℝ) ≤ good.card := by
        exact (le_div_iff₀ hcardF).mp hgood
      have hcard : (Fintype.card F : ℝ) - (d : ℝ) ≤ good.card := by
        have heq : (1 - (d : ℝ) / (Fintype.card F : ℝ)) *
            (Fintype.card F : ℝ) = (Fintype.card F : ℝ) - d := by
          field_simp [ne_of_gt hcardF]
        rw [heq] at hcard'
        exact hcard'
      by_cases hdc : d ≤ Fintype.card F
      · rw [← Nat.cast_sub hdc] at hcard
        exact_mod_cast hcard
      · have hsub : Fintype.card F - d = 0 :=
          Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hdc)
        rw [hsub]
        exact Nat.zero_le _
    let q : (Fin 2 × F) → F :=
      zeroPropagationView (fun _ t => top t) (fun _ t => bot t) ()
    let choose : F → Fin 2 × F := fun t =>
      if top t ≠ w (0, t) then (0, t) else (1, t)
    let bad : Finset (Fin 2 × F) :=
      Finset.univ.filter (fun i => q i ≠ w i)
    have hchoose : ∀ t ∈ good, choose t ∈ bad := by
      intro t ht
      have hneq : top t ≠ bot t := by
        intro heq
        have ht' : ptop.eval t ≠ pbot.eval t := by simpa [good] using ht
        apply ht'
        calc
          ptop.eval t = top t := (htop t).symm
          _ = bot t := heq
          _ = pbot.eval t := hbot t
      have hdiag : w (0, t) = w (1, t) := by
        exact (hwtop t).trans (hwbot t).symm
      by_cases htopdiff : top t ≠ w (0, t)
      · have hmem : q (0, t) ≠ w (0, t) := by
          simpa [q, zeroPropagationView] using htopdiff
        have hchooseEq : choose t = (0, t) := by simp [choose, htopdiff]
        rw [hchooseEq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
      · have htopEq : top t = w (0, t) := by exact not_ne_iff.mp htopdiff
        have hbotdiff : bot t ≠ w (1, t) := by
          intro hbotEq
          apply hneq
          rw [htopEq, hdiag, ← hbotEq]
        have hmem : q (1, t) ≠ w (1, t) := by
          simpa [q, zeroPropagationView] using hbotdiff
        have hchooseEq : choose t = (1, t) := by simp [choose, htopEq]
        rw [hchooseEq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
    have hchoose_inj : (good : Set F).InjOn choose := by
      intro t₁ ht₁ t₂ ht₂ heq
      have hsecond : ∀ t, (choose t).2 = t := by
        intro t
        by_cases h : top t ≠ w (0, t)
        · rw [show choose t = (0, t) by simp [choose, h]]
        · have heq : top t = w (0, t) := not_ne_iff.mp h
          rw [show choose t = (1, t) by simp [choose, heq]]
      calc
        t₁ = (choose t₁).2 := (hsecond t₁).symm
        _ = (choose t₂).2 := congrArg Prod.snd heq
        _ = t₂ := hsecond t₂
    have hcardBad : good.card ≤ bad.card := by
      rw [← Finset.card_image_of_injOn hchoose_inj]
      exact Finset.card_le_card (by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨t, ht, rfl⟩
        exact hchoose t ht)
    exact hgoodNat.trans (by simpa [bad, q, hammingDistance] using hcardBad)
  have hdist : (1 - (d : ℝ) / (Fintype.card F : ℝ)) / 2 ≤
      relativeDistance (zeroPropagationView (fun _ t => top t) (fun _ t => bot t) ()) w := by
    by_cases hdc : d ≤ Fintype.card F
    · have hrel := relativeDistance_ge_of_hammingDistance_ge hbad
      rw [Nat.cast_sub hdc] at hrel
      have hcardR : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
      simp only [Fintype.card_prod, Fintype.card_fin] at hrel
      have heq : (1 - (d : ℝ) / (Fintype.card F : ℝ)) / 2 =
          ((Fintype.card F : ℝ) - d) /
            (Fintype.card (Fin 2 × F) : ℝ) := by
        simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
        field_simp [ne_of_gt hcardR]
        ring
      rw [heq]
      simpa only [Fintype.card_prod, Fintype.card_fin] using hrel
    · have hneg : (1 - (d : ℝ) / (Fintype.card F : ℝ)) / 2 ≤ 0 := by
        have hdc' : (Fintype.card F : ℝ) ≤ d := by
          exact_mod_cast (Nat.le_of_not_ge hdc)
        have hcardR : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
        have hone : (1 : ℝ) ≤ (d : ℝ) / (Fintype.card F : ℝ) := by
          apply (le_div_iff₀ hcardR).2
          simpa using hdc'
        linarith
      exact hneg.trans (relativeDistance_nonneg _ _)
  exact hdist

/-- Move a corrected-word lower bound through the finite code infimum. -/
theorem distanceToCode_ge_sub_relativeDistance_of_forall
    {Index Alphabet : Type*} [Fintype Index] [Fintype Alphabet]
    [DecidableEq Index] [DecidableEq Alphabet]
    {C : Set (Index → Alphabet)} {r q : Index → Alphabet} {a : ℝ}
    (hC : C.Nonempty)
    (hforall : ∀ w ∈ C, a ≤ relativeDistance q w) :
    a - relativeDistance r q ≤ distanceToCode C r := by
  classical
  unfold distanceToCode
  dsimp
  split
  · next hne =>
      apply Finset.le_inf' hne
      intro w hw
      have hwC : w ∈ C := by simpa using hw
      have htri := hammingDistance_sub_le (x := q) (y := r) (z := w)
      have htri' : relativeDistance q w ≤
          relativeDistance q r + relativeDistance r w := by
        unfold relativeDistance at *
        have hnum : (hammingDistance q w : ℝ) ≤
            hammingDistance q r + hammingDistance r w := by
          exact_mod_cast htri
        calc
          _ ≤ (hammingDistance q r + hammingDistance r w : ℝ) /
              (Fintype.card Index : ℝ) :=
            div_le_div_of_nonneg_right hnum
              (show (0 : ℝ) ≤ (Fintype.card Index : ℝ) by positivity)
          _ = (hammingDistance q r : ℝ) / (Fintype.card Index : ℝ) +
              (hammingDistance r w : ℝ) / (Fintype.card Index : ℝ) := by ring
      have hsymm : relativeDistance q r = relativeDistance r q := by
        unfold relativeDistance
        congr 1
        simp [hammingDistance, ne_comm]
      nlinarith [hforall w hwC, htri', hsymm]
  · next hempty =>
      exact (hempty (by
        rcases hC with ⟨w, hw⟩
        exact ⟨w, by simp [hw]⟩)).elim

/-- Distance from a word on the expanded Equation (4) query carrier to its relational code. -/
def zeroPropagationQueryRelationDistance
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {h : ℕ} (d : ℕ) (nodes : Fin h → F)
    (w : zeroPropagationQueryIndex F h → F) : ℝ :=
  distanceToCode (zeroPropagationQueryRelationCode d nodes) w

/-- Averaged relational Claim 8.4, with the node answers retained in the query word: closeness `ε`
of each restriction to its corrected polynomial and probability `≤ η` of the corrected identity
give expected distance at least `(1 - correctedDegree / |F| - 2ε) / 2 - η`, scaled by the ratio of
carrier sizes. -/
theorem zeroPropagationQuery_expectedDistance_ge_relation
    {F Ω : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype Ω] [Nonempty Ω] {h : ℕ}
    (lineDegree correctedDegree : ℕ) (nodes : Fin h → F)
    (queryView : Ω → zeroPropagationQueryIndex F h → F)
    (previous current : Ω → F → F)
    (pprev pcurrent : Ω → Polynomial F)
    {ε η : ℝ}
    (hviewPrev : ∀ ω t,
      queryView ω (Sum.inl ((1 : Fin 2), t)) = previous ω t)
    (hviewCurr : ∀ ω t,
      queryView ω (Sum.inl ((0 : Fin 2), t)) = current ω t)
    (hdegPrev : ∀ ω, (pprev ω).natDegree ≤ correctedDegree)
    (hdegCurr : ∀ ω, (pcurrent ω).natDegree ≤ correctedDegree)
    (hlineDegree : lineDegree ≤ correctedDegree)
    (hclosePrev : Probability.avg (fun ω =>
      relativeDistance (previous ω) (fun t => (pprev ω).eval t)) ≤ ε)
    (hcloseCurr : Probability.avg (fun ω =>
      relativeDistance (current ω) (fun t => (pcurrent ω).eval t)) ≤ ε)
    (hidentity : Probability.eventProb (fun ω => ∀ t : F,
      (pcurrent ω).eval t =
        (zeroPropagationInterpolant (pprev ω) nodes).eval t) ≤ η) :
    ((Fintype.card (Fin 2 × F) : ℝ) /
        (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
        ((1 - (correctedDegree : ℝ) / (Fintype.card F : ℝ) - 2 * ε) / 2 - η) ≤
      Probability.avg (fun ω =>
        zeroPropagationQueryRelationDistance lineDegree nodes (queryView ω)) := by
  classical
  let C : Set ((Fin 2 × F) → F) := zeroPropagationRelationCode lineDegree nodes
  have hC : C.Nonempty := zeroPropagationRelationCode_nonempty lineDegree nodes
  let good : Ω → Prop := fun ω => ∃ t : F,
    (pcurrent ω).eval t ≠ (zeroPropagationInterpolant (pprev ω) nodes).eval t
  have hratio : (0 : ℝ) ≤
      (Fintype.card (Fin 2 × F) : ℝ) /
        (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) := by positivity
  have hlocal : ∀ ω, good ω →
      ((1 - (correctedDegree : ℝ) / (Fintype.card F : ℝ)) / 2 -
        (relativeDistance (previous ω) (fun t => (pprev ω).eval t) +
          relativeDistance (current ω) (fun t => (pcurrent ω).eval t)) / 2 : ℝ) ≤
        distanceToCode C
          (zeroPropagationView (fun _ t => current ω t)
            (fun _ t => previous ω t) ()) := by
    intro ω hω
    have hforall : ∀ w ∈ C,
        (1 - (correctedDegree : ℝ) / (Fintype.card F : ℝ)) / 2 ≤
          relativeDistance
            (zeroPropagationView (fun _ t => (pcurrent ω).eval t)
              (fun _ t => (pprev ω).eval t) ()) w := by
      intro w hw
      exact corrected_relation_pair_distance_ge nodes
        (fun _ => rfl) (fun _ => rfl) (hdegPrev ω) (hdegCurr ω) hlineDegree hω w hw
    have hsub := distanceToCode_ge_sub_relativeDistance_of_forall hC hforall
      (r := zeroPropagationView (fun _ t => current ω t)
        (fun _ t => previous ω t) ())
      (q := zeroPropagationView (fun _ t => (pcurrent ω).eval t)
        (fun _ t => (pprev ω).eval t) ())
      (a := (1 - (correctedDegree : ℝ) / (Fintype.card F : ℝ)) / 2)
    have hview : relativeDistance
        (zeroPropagationView (fun _ t => current ω t)
          (fun _ t => previous ω t) ())
        (zeroPropagationView (fun _ t => (pcurrent ω).eval t)
          (fun _ t => (pprev ω).eval t) ()) =
        (relativeDistance (current ω) (fun t => (pcurrent ω).eval t) +
          relativeDistance (previous ω) (fun t => (pprev ω).eval t)) / 2 := by
      unfold relativeDistance hammingDistance zeroPropagationView
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Nat.cast_add]
      ring_nf
      ac_rfl
    rw [hview] at hsub
    convert hsub using 1; ring
  let ratio : ℝ :=
    (Fintype.card (Fin 2 × F) : ℝ) /
      (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)
  let a : ℝ := (1 - (correctedDegree : ℝ) / (Fintype.card F : ℝ)) / 2
  have hpoint : ∀ ω,
      ratio *
        ((a -
          (if good ω then 0 else 1 : ℝ)) -
          (relativeDistance (previous ω) (fun t => (pprev ω).eval t) +
            relativeDistance (current ω) (fun t => (pcurrent ω).eval t)) / 2) ≤
      zeroPropagationQueryRelationDistance lineDegree nodes (queryView ω) := by
    intro ω
    have htrans := zeroPropagationQueryDistance_ge_projectedRelationDistance
      lineDegree nodes (queryView ω)
    have hproj : (fun q : Fin 2 × F => queryView ω (Sum.inl q)) =
        zeroPropagationView (fun _ t => current ω t)
          (fun _ t => previous ω t) () := by
      funext q
      rcases q with ⟨side, t⟩
      fin_cases side
      · simpa [zeroPropagationView] using hviewCurr ω t
      · simpa [zeroPropagationView] using hviewPrev ω t
    rw [hproj] at htrans
    by_cases hω : good ω
    · rw [ite_eq_left hω]
      have hgood := hlocal ω hω
      simpa [ratio, a, zeroPropagationQueryRelationDistance] using
        (mul_le_mul_of_nonneg_left hgood hratio).trans htrans
    · rw [ite_eq_right hω]
      have hnonneg := distanceToCode_nonneg
        (zeroPropagationQueryRelationCode lineDegree nodes) (queryView ω)
      have hnonneg' : 0 ≤
          zeroPropagationQueryRelationDistance lineDegree nodes (queryView ω) := hnonneg
      have hcloseNonneg : 0 ≤ relativeDistance (previous ω)
          (fun t => (pprev ω).eval t) + relativeDistance (current ω)
          (fun t => (pcurrent ω).eval t) :=
        add_nonneg (relativeDistance_nonneg _ _) (relativeDistance_nonneg _ _)
      have hbound : (1 - (correctedDegree : ℝ) / (Fintype.card F : ℝ)) / 2 - 1 -
          (relativeDistance (previous ω) (fun t => (pprev ω).eval t) +
            relativeDistance (current ω) (fun t => (pcurrent ω).eval t)) / 2 ≤ 0 := by
        have hdegree : (0 : ℝ) ≤
            (correctedDegree : ℝ) / (Fintype.card F : ℝ) := by positivity
        linarith
      simpa [ratio, a, zeroPropagationQueryRelationDistance] using
        (mul_nonpos_of_nonneg_of_nonpos hratio hbound).trans hnonneg'
  have havg := Probability.avg_le_avg hpoint
  have havgBadIndicator : Probability.avg (fun ω => if good ω then (0 : ℝ) else 1) =
      Probability.eventProb (fun ω => ¬ good ω) := by
    unfold Probability.eventProb
    congr 1
    funext ω
    by_cases hω : good ω <;> simp [hω]
  have hbadProb : Probability.eventProb (fun ω => ¬ good ω) =
      Probability.eventProb (fun ω => ∀ t : F,
        (pcurrent ω).eval t =
          (zeroPropagationInterpolant (pprev ω) nodes).eval t) := by
    congr 1
    funext ω
    simp [good]
  have hclose : Probability.avg (fun ω =>
      (relativeDistance (previous ω) (fun t => (pprev ω).eval t) +
        relativeDistance (current ω) (fun t => (pcurrent ω).eval t)) / 2) ≤ ε := by
    rw [show (fun ω =>
      (relativeDistance (previous ω) (fun t => (pprev ω).eval t) +
        relativeDistance (current ω) (fun t => (pcurrent ω).eval t)) / 2) = fun ω =>
      (1 / 2 : ℝ) * relativeDistance (previous ω) (fun t => (pprev ω).eval t) +
        (1 / 2 : ℝ) * relativeDistance (current ω) (fun t => (pcurrent ω).eval t) by
      funext ω
      ring]
    rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left]
    linarith
  have hrewrite : Probability.avg (fun ω =>
      ratio * ((a - (if good ω then 0 else 1 : ℝ)) -
        (relativeDistance (previous ω) (fun t => (pprev ω).eval t) +
          relativeDistance (current ω) (fun t => (pcurrent ω).eval t)) / 2)) =
      ratio * (a - Probability.eventProb (fun ω => ∀ t : F,
        (pcurrent ω).eval t =
          (zeroPropagationInterpolant (pprev ω) nodes).eval t) -
        Probability.avg (fun ω =>
          (relativeDistance (previous ω) (fun t => (pprev ω).eval t) +
            relativeDistance (current ω) (fun t => (pcurrent ω).eval t)) / 2)) := by
    calc
      _ = ratio * (Probability.avg (fun ω => a - (if good ω then 0 else 1 : ℝ)) -
          Probability.avg (fun ω =>
            (relativeDistance (previous ω) (fun t => (pprev ω).eval t) +
              relativeDistance (current ω) (fun t => (pcurrent ω).eval t)) / 2)) := by
        rw [Probability.avg_mul_left, Probability.avg_sub]
      _ = _ := by
        rw [Probability.avg_sub, Probability.avg_const, havgBadIndicator, hbadProb]
  simp only [ratio, a] at havg hrewrite
  rw [hrewrite] at havg
  nlinarith [havg, hclose, hidentity]

/-- The relational Claim 8.4 bound for the verifier's query code.  The code accepted by
`zeroPropagationQueryAccepts` is contained in the relational Equation (4) code, so the bound of
`zeroPropagationQuery_expectedDistance_ge_relation` transfers to the distance from the accepted
query words, with the interpolation-node answers kept as separate coordinates. -/
theorem zeroPropagationQuery_expectedDistance_ge_accepts
    {F Ω : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype Ω] [Nonempty Ω] {h : ℕ}
    (lineDegree correctedDegree : ℕ) (nodes : Fin h → F)
    (queryView : Ω → zeroPropagationQueryIndex F h → F)
    (previous current : Ω → F → F)
    (pprev pcurrent : Ω → Polynomial F)
    {ε η : ℝ}
    (hviewPrev : ∀ ω t,
      queryView ω (Sum.inl ((1 : Fin 2), t)) = previous ω t)
    (hviewCurr : ∀ ω t,
      queryView ω (Sum.inl ((0 : Fin 2), t)) = current ω t)
    (hdegPrev : ∀ ω, (pprev ω).natDegree ≤ correctedDegree)
    (hdegCurr : ∀ ω, (pcurrent ω).natDegree ≤ correctedDegree)
    (hlineDegree : lineDegree ≤ correctedDegree)
    (hclosePrev : Probability.avg (fun ω =>
      relativeDistance (previous ω) (fun t => (pprev ω).eval t)) ≤ ε)
    (hcloseCurr : Probability.avg (fun ω =>
      relativeDistance (current ω) (fun t => (pcurrent ω).eval t)) ≤ ε)
    (hidentity : Probability.eventProb (fun ω => ∀ t : F,
      (pcurrent ω).eval t =
        (zeroPropagationInterpolant (pprev ω) nodes).eval t) ≤ η) :
    ((Fintype.card (Fin 2 × F) : ℝ) /
        (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) *
        ((1 - (correctedDegree : ℝ) / (Fintype.card F : ℝ) - 2 * ε) / 2 - η) ≤
      Probability.avg (fun ω =>
        distanceToCode
          {w : zeroPropagationQueryIndex F h → F |
            zeroPropagationQueryAccepts lineDegree nodes
              (fun t : F => w (Sum.inl ((1 : Fin 2), t)))
              (fun t : F => w (Sum.inl ((0 : Fin 2), t)))
              (fun k : Fin h => w (Sum.inr k))}
          (queryView ω)) := by
  classical
  let relationCode : Set ((zeroPropagationQueryIndex F h) → F) :=
    zeroPropagationQueryRelationCode lineDegree nodes
  let acceptsCode : Set ((zeroPropagationQueryIndex F h) → F) :=
    {w |
      zeroPropagationQueryAccepts lineDegree nodes
        (fun t : F => w (Sum.inl ((1 : Fin 2), t)))
        (fun t : F => w (Sum.inl ((0 : Fin 2), t)))
        (fun k : Fin h => w (Sum.inr k))}
  have haccepts : acceptsCode.Nonempty := by
    refine ⟨fun _ => 0, ?_⟩
    refine ⟨⟨0, by simp, by intro t; simp⟩,
      ⟨0, by simp, by intro t; simp⟩, ?_, ?_⟩
    · intro t
      simp
    · intro k
      simp
  have hsubset : acceptsCode ⊆ relationCode := by
    intro w hw
    change zeroPropagationQueryAccepts lineDegree nodes
      (fun t : F => w (Sum.inl ((1 : Fin 2), t)))
      (fun t : F => w (Sum.inl ((0 : Fin 2), t)))
      (fun k : Fin h => w (Sum.inr k)) at hw
    change w ∈ zeroPropagationQueryRelationCode lineDegree nodes
    apply (zeroPropagationQueryAccepts_iff_mem_relationCode lineDegree nodes w).mp
    rcases hw with ⟨hprev, hcurr, hequation, hnode⟩
    exact ⟨⟨hprev, hcurr, hequation, hnode⟩, hnode⟩
  have hpoint : ∀ ω,
      distanceToCode relationCode (queryView ω) ≤
        distanceToCode acceptsCode (queryView ω) := by
    intro ω
    obtain ⟨c, hc, hclosest⟩ :=
      exists_closest_word (C := acceptsCode) (r := queryView ω) haccepts
    calc
      distanceToCode relationCode (queryView ω) ≤
          relativeDistance (queryView ω) c :=
        distanceToCode_le (hsubset hc)
      _ = distanceToCode acceptsCode (queryView ω) := hclosest.symm
  have hrelation := zeroPropagationQuery_expectedDistance_ge_relation
    lineDegree correctedDegree nodes queryView previous current pprev pcurrent
    hviewPrev hviewCurr hdegPrev hdegCurr hlineDegree hclosePrev hcloseCurr hidentity
  calc
    _ ≤ Probability.avg (fun ω =>
        zeroPropagationQueryRelationDistance lineDegree nodes (queryView ω)) := hrelation
    _ ≤ Probability.avg (fun ω => distanceToCode acceptsCode (queryView ω)) := by
      apply Probability.avg_le_avg
      intro ω
      simpa [relationCode, zeroPropagationQueryRelationDistance] using hpoint ω
    _ = _ := by rfl

/-- Line-level Zero Propagation robustness with explicit losses: if the two tables are on average
`ε`-close to degree-`≤ d` polynomials that coincide with probability at most `η`, the expected
distance from the diagonal line code is at least `(1 - d / |F| - 2ε) / 2 - η`. -/
theorem zeroPropagation_expectedDistance_ge
    {F Ω : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype Ω] [Nonempty Ω]
    (d : ℕ)
    (top bot top' bot' : Ω → F → F)
    (ptop pbot : Ω → Polynomial F)
    {ε η : ℝ}
    (hrepTop : ∀ ω t, top' ω t = (ptop ω).eval t)
    (hrepBot : ∀ ω t, bot' ω t = (pbot ω).eval t)
    (hdegTop : ∀ ω, (ptop ω).natDegree ≤ d)
    (hdegBot : ∀ ω, (pbot ω).natDegree ≤ d)
    (hcloseTop : Probability.avg (fun ω =>
      relativeDistance (top ω) (top' ω)) ≤ ε)
    (hcloseBot : Probability.avg (fun ω =>
      relativeDistance (bot ω) (bot' ω)) ≤ ε)
    (hidentity : Probability.eventProb (fun ω => top' ω = bot' ω) ≤ η) :
    (1 - (d : ℝ) / (Fintype.card F : ℝ) - 2 * ε) / 2 - η ≤
      Probability.avg (fun ω => zeroPropagationDistance d top bot ω) := by
  classical
  let C : Set ((Fin 2 × F) → F) := zeroPropagationCode d
  have hC : C.Nonempty := zeroPropagationCode_nonempty d
  let good : Ω → Prop := fun ω => top' ω ≠ bot' ω
  have hlocal : ∀ ω, good ω →
      ((1 - (d : ℝ) / (Fintype.card F : ℝ)) / 2 -
        (relativeDistance (top ω) (top' ω) +
          relativeDistance (bot ω) (bot' ω)) / 2 : ℝ) ≤
        zeroPropagationDistance d top bot ω := by
    intro ω hω
    have hforall : ∀ w ∈ C,
        (1 - (d : ℝ) / (Fintype.card F : ℝ)) / 2 ≤
          relativeDistance (zeroPropagationView (fun _ t => top' ω t)
            (fun _ t => bot' ω t) ()) w := by
      intro w hw
      exact corrected_pair_distance_ge
        (fun t => hrepTop ω t) (fun t => hrepBot ω t)
        (hdegTop ω) (hdegBot ω) hω w hw
    have hsub := distanceToCode_ge_sub_relativeDistance_of_forall hC hforall
      (r := zeroPropagationView (fun _ t => top ω t) (fun _ t => bot ω t) ())
      (q := zeroPropagationView (fun _ t => top' ω t) (fun _ t => bot' ω t) ())
      (a := (1 - (d : ℝ) / (Fintype.card F : ℝ)) / 2)
    have hsymmTop : relativeDistance (top' ω) (top ω) =
        relativeDistance (top ω) (top' ω) := by
      unfold relativeDistance
      congr 1
      simp [hammingDistance, ne_comm]
    have hsymmBot : relativeDistance (bot' ω) (bot ω) =
        relativeDistance (bot ω) (bot' ω) := by
      unfold relativeDistance
      congr 1
      simp [hammingDistance, ne_comm]
    have hview : relativeDistance
        (zeroPropagationView (fun _ t => top ω t) (fun _ t => bot ω t) ())
        (zeroPropagationView (fun _ t => top' ω t) (fun _ t => bot' ω t) ()) =
        (relativeDistance (top' ω) (top ω) +
          relativeDistance (bot' ω) (bot ω)) / 2 := by
      unfold relativeDistance hammingDistance zeroPropagationView
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ne_comm,
        Nat.cast_add]
      ring_nf
      ac_rfl
    rw [hview] at hsub
    rw [hsymmTop, hsymmBot] at hsub
    exact hsub
  have hpoint : ∀ ω,
      (1 - (d : ℝ) / (Fintype.card F : ℝ)) / 2 -
          (if good ω then 0 else 1 : ℝ) -
          (relativeDistance (top ω) (top' ω) +
            relativeDistance (bot ω) (bot' ω)) / 2 ≤
        zeroPropagationDistance d top bot ω := by
    intro ω
    have heps : 0 ≤ ε := by
      exact le_trans
        (Probability.avg_nonneg (fun ω => relativeDistance_nonneg _ _)) hcloseTop
    by_cases hω : good ω
    · rw [ite_eq_left hω]
      linarith [hlocal ω hω]
    · rw [ite_eq_right hω]
      have hnonneg := distanceToCode_nonneg C
        (zeroPropagationView (fun _ t => top ω t) (fun _ t => bot ω t) ())
      have hnonneg' : 0 ≤ zeroPropagationDistance d top bot ω := by
        exact hnonneg
      have hcloseNonneg : 0 ≤ relativeDistance (top ω) (top' ω) +
          relativeDistance (bot ω) (bot' ω) :=
        add_nonneg (relativeDistance_nonneg _ _) (relativeDistance_nonneg _ _)
      have hbound : (1 - (d : ℝ) / (Fintype.card F : ℝ)) / 2 - 1 ≤ 0 := by
        have hcard : (0 : ℝ) ≤ (d : ℝ) / (Fintype.card F : ℝ) := by positivity
        linarith
      linarith
  have havg := Probability.avg_le_avg hpoint
  have havgBadIndicator : Probability.avg (fun ω => if good ω then (0 : ℝ) else 1) =
      Probability.eventProb (fun ω => ¬ good ω) := by
    unfold Probability.eventProb
    congr 1
    funext ω
    by_cases hω : good ω <;> simp [hω]
  have hbadProb : Probability.eventProb (fun ω => ¬ good ω) =
      Probability.eventProb (fun ω => top' ω = bot' ω) := by
    congr 1
    funext ω
    simp [good]
  have hclose : Probability.avg (fun ω =>
      (relativeDistance (top ω) (top' ω) +
        relativeDistance (bot ω) (bot' ω)) / 2) ≤ ε := by
    rw [show (fun ω =>
      (relativeDistance (top ω) (top' ω) +
        relativeDistance (bot ω) (bot' ω)) / 2) = fun ω =>
      (1 / 2 : ℝ) * relativeDistance (top ω) (top' ω) +
        (1 / 2 : ℝ) * relativeDistance (bot ω) (bot' ω) by
      funext ω; ring]
    rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left]
    linarith
  have hrewrite : Probability.avg (fun ω =>
      ((1 - (d : ℝ) / (Fintype.card F : ℝ)) / 2 -
        (if good ω then 0 else 1)) -
        (relativeDistance (top ω) (top' ω) +
          relativeDistance (bot ω) (bot' ω)) / 2) =
      (1 - (d : ℝ) / (Fintype.card F : ℝ)) / 2 -
        Probability.eventProb (fun ω => top' ω = bot' ω) -
        Probability.avg (fun ω =>
          (relativeDistance (top ω) (top' ω) +
            relativeDistance (bot ω) (bot' ω)) / 2) := by
    calc
      _ = Probability.avg (fun ω =>
          ((1 - (d : ℝ) / (Fintype.card F : ℝ)) / 2 -
            (if good ω then 0 else 1)) -
            ((relativeDistance (top ω) (top' ω) +
              relativeDistance (bot ω) (bot' ω)) / 2)) := by
        congr 1
      _ = Probability.avg (fun ω =>
          (1 - (d : ℝ) / (Fintype.card F : ℝ)) / 2 -
            (if good ω then 0 else 1)) -
          Probability.avg (fun ω =>
            (relativeDistance (top ω) (top' ω) +
              relativeDistance (bot ω) (bot' ω)) / 2) := Probability.avg_sub _ _
      _ = _ := by
        rw [Probability.avg_sub, Probability.avg_const, havgBadIndicator, hbadProb]
  rw [hrewrite] at havg
  linarith [havg, hclose, hidentity]

/-- **Claim 8.4.** With closeness `8ε`, identity probability `≤ ε` and `d / |F| ≤ ε`, the expected
distance from the diagonal line code is at least `(1 - 19ε) / 2`. -/
theorem zeroPropagation_expectedDistance_ge_claim84
    {F Ω : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype Ω] [Nonempty Ω]
    (d : ℕ)
    (top bot top' bot' : Ω → F → F)
    (ptop pbot : Ω → Polynomial F)
    {ε : ℝ}
    (hrepTop : ∀ ω t, top' ω t = (ptop ω).eval t)
    (hrepBot : ∀ ω t, bot' ω t = (pbot ω).eval t)
    (hdegTop : ∀ ω, (ptop ω).natDegree ≤ d)
    (hdegBot : ∀ ω, (pbot ω).natDegree ≤ d)
    (hcloseTop : Probability.avg (fun ω =>
      relativeDistance (top ω) (top' ω)) ≤ 8 * ε)
    (hcloseBot : Probability.avg (fun ω =>
      relativeDistance (bot ω) (bot' ω)) ≤ 8 * ε)
    (hidentity : Probability.eventProb (fun ω => top' ω = bot' ω) ≤ ε)
    (hdegree : (d : ℝ) / (Fintype.card F : ℝ) ≤ ε) :
    (1 - 19 * ε) / 2 ≤
      Probability.avg (fun ω => zeroPropagationDistance d top bot ω) := by
  have h := zeroPropagation_expectedDistance_ge d top bot top' bot' ptop pbot
    (ε := 8 * ε) (η := ε) hrepTop hrepBot hdegTop hdegBot
    hcloseTop hcloseBot hidentity
  nlinarith [h]

end
end
end PCP.BGHSV04
