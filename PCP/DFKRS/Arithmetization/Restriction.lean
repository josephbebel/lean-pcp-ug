import PCP.DFKRS.Arithmetization.System

/-!
# Candidate stage polynomials for DFKRS Claim 5.16

The restriction argument of Claim 5.16 of Dinur–Fischer–Kindler–Raz–Safra (DFKRS) compares a
candidate sum-check low-degree function (LDF) with the honest partial-sum LDF at each stage.
This file makes the candidate stage polynomial explicit by substituting the stage
coordinate and a zero tail, and proves the claim: if the conjunction of root, path and leaf
equations holds with probability above the Schwartz–Zippel threshold, the candidate agrees
with the honest partial sum at every stage (`sumcheckCandidateStages_agreement`).
-/

namespace PCP.DFKRS
section

noncomputable section

variable {F : Type*} [Field F]

/-- Substitute the tagged stage coordinate and zero tail into a candidate LDF.
The remaining variables are exactly the first `j+1` suffix coordinates. -/
def sumcheckCandidateStageSubstitution {d : ℕ} (a : Fin d → F) (j : Fin d) :
    Fin (d + 1) → MvPolynomial (Fin (j.val + 1)) F :=
  Fin.cases (MvPolynomial.C (a j))
    (fun i => if h : i.val < j.val + 1 then
      MvPolynomial.X ⟨i.val, h⟩ else 0)

theorem sumcheckCandidateStageSubstitution_degree_le {d : ℕ}
    (a : Fin d → F) (j : Fin d) (i : Fin (d + 1)) :
    (sumcheckCandidateStageSubstitution a j i).totalDegree ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [sumcheckCandidateStageSubstitution]
  · by_cases h : i.val ≤ j.val
    · have h' : i ≤ j := by exact h
      simp [sumcheckCandidateStageSubstitution, h']
    · have h' : ¬ i ≤ j := by
        intro hij
        exact h hij
      simp [sumcheckCandidateStageSubstitution, h']

/-- The candidate stage polynomial `g'_j` from the proof of Claim 5.16. -/
def sumcheckCandidatePartialLDF {d R : ℕ} (f : LDF F (d + 1) R)
    (a : Fin d → F) (j : Fin d) :
    LDF F (j.val + 1) R :=
  (f.comp (sumcheckCandidateStageSubstitution a j)
    (sumcheckCandidateStageSubstitution_degree_le a j)).ofLE (by
      exact le_of_eq (Nat.mul_one R))

/-! ### Full-cube lifts and the conjunction event -/

/-- The substitution that reads a polynomial in the first `m` coordinates as a polynomial on
`F^d`. A prefix polynomial is compared with its honest counterpart on the full cube, so the
unused suffix coordinates remain sampled in the probability below. -/
def sumcheckPrefixLiftProjection {d m : ℕ} (hm : m ≤ d) :
    Fin m → MvPolynomial (Fin d) F :=
  fun i => MvPolynomial.X (Fin.castLE hm i)

theorem sumcheckPrefixLiftProjection_degree_le {d m : ℕ} (hm : m ≤ d)
    (i : Fin m) :
    (sumcheckPrefixLiftProjection (F := F) hm i).totalDegree ≤ 1 := by
  simp [sumcheckPrefixLiftProjection]

/-- The LDF on `F^d` obtained from a prefix polynomial by ignoring the remaining
coordinates of the cube. -/
def sumcheckPrefixLift {d m r : ℕ} (hm : m ≤ d) (p : LDF F m r) :
    LDF F d r :=
  (p.comp (sumcheckPrefixLiftProjection (F := F) hm)
    (sumcheckPrefixLiftProjection_degree_le hm)).ofLE (by
      exact le_of_eq (Nat.mul_one r))

theorem sumcheckPrefixLift_eval {d m r : ℕ} (hm : m ≤ d) (p : LDF F m r)
    (x : Fin d → F) :
    (sumcheckPrefixLift hm p).eval x =
      p.eval (fun i => x (Fin.castLE hm i)) := by
  unfold sumcheckPrefixLift
  rw [LDF.ofLE_eval, LDF.comp_eval]
  congr 1
  funext i
  simp [sumcheckPrefixLiftProjection]

/-- The event of DFKRS Claim 5.16 at the leaf point `x`: all root, path and leaf equations of
the conjunction indexed by `x` hold. It differs from `RestrictedEqSystem.Assignment.satFrac`,
which counts individual tagged residuals. -/
def sumcheckConjunctionSatisfied {F : Type} [Field F] [DecidableEq F]
    {d r : ℕ} (H : Finset F)
    (κ : (Fin d → H) → F) (a : Fin d → F) (hd : 0 < d)
    (f : LDF F (d + 1) r) (core : SumcheckCore (F := F) d → F)
    (x : Fin d → F) : Prop :=
  ∀ tag : SumcheckEquationTag d,
    sumcheckEquationValue H κ a hd tag x f core = 0

theorem sumcheckCandidatePartialLDF_eval {d R : ℕ} (f : LDF F (d + 1) R)
    (a : Fin d → F) (j : Fin d) (x : Fin (j.val + 1) → F) :
    (sumcheckCandidatePartialLDF f a j).eval x =
      f.eval (sumcheckStageNode a j (sumcheckZeroTail (by omega) x)) := by
  unfold sumcheckCandidatePartialLDF
  rw [LDF.ofLE_eval, LDF.comp_eval]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [sumcheckCandidateStageSubstitution, sumcheckStageNode]
  · by_cases h : i.val ≤ j.val
    · have h' : i ≤ j := by exact h
      simp [sumcheckCandidateStageSubstitution, sumcheckZeroTail, h',
        sumcheckStageNode]
    · have h' : ¬ i ≤ j := by
        intro hij
        exact h hij
      simp [sumcheckCandidateStageSubstitution, sumcheckZeroTail, h',
        sumcheckStageNode]

/-- The leaf case of Claim 5.16: if the core agrees with `E` and the conjunction holds with
probability `δ` above the threshold `max R D / |F|`, where `D = (n+1)(|H|-1) + r`, then the
candidate LDF at the last stage equals the honest partial sum everywhere. The common degree
`max R D` is explicit because the candidate and honest stage LDFs need not have the same
degree bound. -/
theorem sumcheckCandidateLeaf_agreement
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n r R : ℕ} (H : Finset F) (κ : (Fin (n + 1) → H) → F)
    (f : LDF F ((n + 1) + 1) R)
    (core : SumcheckCore (F := F) (n + 1) → F)
    (E : LDF F (n + 1) r)
    (chain : DHK.Sumcheck.PolynomialHonestChain H (n + 1)
      (sumcheckProductTerminalPolynomial H κ E))
    (a : Fin (n + 1) → F) (hd : 0 < n + 1)
    (hcore : ∀ x : Fin (n + 1) → F, core (Sum.inr x) = E.eval x)
    (δ : ℝ)
    (hthreshold :
      ((max R ((n + 1) * (H.card - 1) + r) : ℕ) : ℝ) /
        (Fintype.card F : ℝ) < δ)
    (hconj : δ ≤ Probability.eventProb (fun x : Fin (n + 1) → F =>
      sumcheckConjunctionSatisfied H κ a hd f core x)) :
    ∀ x : Fin (n + 1) → F,
      (sumcheckCandidatePartialLDF f a (Fin.last n)).eval x =
        (sumcheckProductPartialLDF H κ E chain (n + 1)).eval x := by
  let j : Fin (n + 1) := Fin.last n
  let D := (n + 1) * (H.card - 1) + r
  let p : LDF F (n + 1) (max R D) :=
    (sumcheckCandidatePartialLDF f a j).ofLE (Nat.le_max_left R D)
  let q : LDF F (n + 1) (max R D) :=
    (sumcheckProductPartialLDF H κ E chain (n + 1)).ofLE (Nat.le_max_right R D)
  have hconj_agree : δ ≤ Probability.eventProb (fun x : Fin (n + 1) → F =>
      p.eval x = q.eval x) := by
    refine hconj.trans (Probability.eventProb_mono ?_)
    intro x hx
    have hleaf := hx SumcheckEquationTag.leaf
    change f.eval (sumcheckStageNode a (sumcheckLeafStage hd) x) -
        (sumcheckKappaLDF H κ).eval x * core (Sum.inr x) = 0 at hleaf
    have hleaf' : f.eval (sumcheckStageNode a (sumcheckLeafStage hd) x) =
        (sumcheckKappaLDF H κ).eval x * E.eval x := by
      rw [hcore x] at hleaf
      exact sub_eq_zero.mp hleaf
    have hj : j = sumcheckLeafStage hd := by
      apply Fin.ext
      rfl
    have hzero :
        sumcheckZeroTail (d := n + 1) (k := n + 1) (by omega) x = x := by
      funext i
      change (if hi : i.val < n + 1 then x ⟨i.val, hi⟩ else 0) = x i
      rw [dite_eq_left i.isLt]
    have hcand :
        (sumcheckCandidatePartialLDF f a j).eval x =
          f.eval (sumcheckStageNode a j x) := by
      rw [sumcheckCandidatePartialLDF_eval]
      rw [hzero]
    have hhonest := sumcheckProductPartialLDF_leaf H κ E chain x
    have hraw :
        (sumcheckCandidatePartialLDF f a j).eval x =
          (sumcheckProductPartialLDF H κ E chain (n + 1)).eval x := by
      calc
        _ = f.eval (sumcheckStageNode a j x) := hcand
        _ = f.eval (sumcheckStageNode a (sumcheckLeafStage hd) x) := by rw [hj]
        _ = (sumcheckKappaLDF H κ).eval x * E.eval x := hleaf'
        _ = (sumcheckProductPartialLDF H κ E chain (n + 1)).eval x := hhonest.symm
    dsimp [p, q]
    exact hraw
  have hpoly : p.poly = q.poly :=
    LDF.poly_eq_of_eventProb_agree_gt (lt_of_lt_of_le hthreshold hconj_agree)
  intro x
  have h := LDF.eval_eq_of_poly_eq hpoly x
  dsimp [p, q] at h
  have hj : j = (Fin.last n : Fin (n + 1)) := by
    rfl
  simpa [hj] using h

/-- The path case of Claim 5.16: under the same probability hypothesis, equality of the
candidate and honest polynomials at stage `i + 1` implies equality at stage `i`, through the
path equation. -/
theorem sumcheckCandidatePath_agreement
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n r R : ℕ} (H : Finset F) (κ : (Fin (n + 1) → H) → F)
    (f : LDF F ((n + 1) + 1) R)
    (core : SumcheckCore (F := F) (n + 1) → F)
    (E : LDF F (n + 1) r)
    (chain : DHK.Sumcheck.PolynomialHonestChain H (n + 1)
      (sumcheckProductTerminalPolynomial H κ E))
    (a : Fin (n + 1) → F) (i : Fin n)
    (δ : ℝ)
    (hthreshold :
      ((max R ((n + 1) * (H.card - 1) + r) : ℕ) : ℝ) /
        (Fintype.card F : ℝ) < δ)
    (hconj : δ ≤ Probability.eventProb (fun x : Fin (n + 1) → F =>
      sumcheckConjunctionSatisfied H κ a (by omega) f core x))
    (hnext : ∀ u : Fin (i.val + 2) → F,
      (sumcheckCandidatePartialLDF f a i.succ).eval u =
        (sumcheckProductPartialLDF H κ E chain (i.val + 2)).eval u) :
    ∀ u : Fin (i.val + 1) → F,
      (sumcheckCandidatePartialLDF f a i.castSucc).eval u =
        (sumcheckProductPartialLDF H κ E chain (i.val + 1)).eval u := by
  let D := (n + 1) * (H.card - 1) + r
  have hm : i.val + 1 ≤ n + 1 := by omega
  let p : LDF F (n + 1) (max R D) :=
    (sumcheckPrefixLift hm (sumcheckCandidatePartialLDF f a i.castSucc)).ofLE
      (Nat.le_max_left R D)
  let q : LDF F (n + 1) (max R D) :=
    (sumcheckPrefixLift hm
      (sumcheckProductPartialLDF H κ E chain (i.val + 1))).ofLE
        (Nat.le_max_right R D)
  have hconj_agree : δ ≤ Probability.eventProb (fun x : Fin (n + 1) → F =>
      p.eval x = q.eval x) := by
    refine hconj.trans (Probability.eventProb_mono ?_)
    intro x hx
    let u : Fin (i.val + 1) → F :=
      fun t => x (Fin.castLE hm t)
    have hpath := hx (SumcheckEquationTag.path i)
    change f.eval (sumcheckStageNode a (sumcheckPathStage i)
        (sumcheckZeroTail (by omega) u)) -
        ∑ z : H, f.eval (sumcheckStageNode a (sumcheckPathNext i)
          (sumcheckZeroTail (by omega) (Fin.snoc u (z : F)))) = 0 at hpath
    have hcurStage : (i.castSucc : Fin (n + 1)) =
        sumcheckPathStage (d := n + 1) i := by
      apply Fin.ext
      rfl
    have hnextStage : (i.succ : Fin (n + 1)) =
        sumcheckPathNext (d := n + 1) i := by
      apply Fin.ext
      rfl
    have hleft :
        (sumcheckCandidatePartialLDF f a i.castSucc).eval u =
          f.eval (sumcheckStageNode a (sumcheckPathStage i)
            (sumcheckZeroTail (by omega) u)) := by
      have h := sumcheckCandidatePartialLDF_eval f a i.castSucc u
      simpa [hcurStage] using h
    have hright :
        (∑ z : H, f.eval (sumcheckStageNode a (sumcheckPathNext i)
          (sumcheckZeroTail (by omega) (Fin.snoc u (z : F))))) =
          ∑ z : H, (sumcheckProductPartialLDF H κ E chain
            (i.val + 2)).eval (Fin.snoc u (z : F)) := by
      apply Finset.sum_congr rfl
      intro z _hz
      have hc := sumcheckCandidatePartialLDF_eval f a i.succ
        (Fin.snoc u (z : F))
      have hn := hnext (Fin.snoc u (z : F))
      calc
        _ = (sumcheckCandidatePartialLDF f a i.succ).eval
            (Fin.snoc u (z : F)) := by
          simpa [hnextStage] using hc.symm
        _ = (sumcheckProductPartialLDF H κ E chain (i.val + 2)).eval
            (Fin.snoc u (z : F)) := hn
    have hhonest := sumcheckProductPartialLDF_path H κ E chain
      (k := i.val) (by omega) u
    have hraw :
        (sumcheckCandidatePartialLDF f a i.castSucc).eval u =
          (sumcheckProductPartialLDF H κ E chain (i.val + 1)).eval u := by
      calc
        _ = f.eval (sumcheckStageNode a (sumcheckPathStage i)
            (sumcheckZeroTail (by omega) u)) := hleft
        _ = ∑ z : H, f.eval (sumcheckStageNode a (sumcheckPathNext i)
            (sumcheckZeroTail (by omega) (Fin.snoc u (z : F)))) :=
          sub_eq_zero.mp hpath
        _ = ∑ z : H, (sumcheckProductPartialLDF H κ E chain
            (i.val + 2)).eval (Fin.snoc u (z : F)) := hright
        _ = (sumcheckProductPartialLDF H κ E chain (i.val + 1)).eval u :=
          hhonest.symm
    dsimp [p, q]
    rw [sumcheckPrefixLift_eval, sumcheckPrefixLift_eval]
    exact hraw
  have hpoly : p.poly = q.poly :=
    LDF.poly_eq_of_eventProb_agree_gt (lt_of_lt_of_le hthreshold hconj_agree)
  intro u
  have h := LDF.eval_eq_of_poly_eq hpoly (sumcheckZeroTail hm u)
  dsimp [p, q] at h
  rw [sumcheckPrefixLift_eval, sumcheckPrefixLift_eval] at h
  have hprefix :
      (fun t : Fin (i.val + 1) =>
        (sumcheckZeroTail hm u) (Fin.castLE hm t)) = u := by
    funext t
    change (if ht : (Fin.castLE hm t).val < i.val + 1 then
      u ⟨(Fin.castLE hm t).val, ht⟩ else 0) = u t
    have ht : (Fin.castLE hm t).val < i.val + 1 := by
      simpa using t.isLt
    rw [dite_eq_left ht]
    congr 1
  rw [hprefix] at h
  exact h

/-- **DFKRS Claim 5.16.** If the conjunction of sum-check equations holds with probability
`δ` above the threshold `max R D / |F|`, where `D = (n+1)(|H|-1) + r`, and the core agrees with
`E`, then the candidate stage polynomial equals the honest partial sum at every stage. The
proof is a descending induction over the stage index, a constructive form of the paper's
maximal-differing-stage argument: the leaf is the base case, and each path equation
propagates equality from the next stage to the current one. -/
theorem sumcheckCandidateStages_agreement
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n r R : ℕ} (H : Finset F) (κ : (Fin (n + 1) → H) → F)
    (f : LDF F ((n + 1) + 1) R)
    (core : SumcheckCore (F := F) (n + 1) → F)
    (E : LDF F (n + 1) r)
    (chain : DHK.Sumcheck.PolynomialHonestChain H (n + 1)
      (sumcheckProductTerminalPolynomial H κ E))
    (a : Fin (n + 1) → F) (hd : 0 < n + 1)
    (hcore : ∀ x : Fin (n + 1) → F, core (Sum.inr x) = E.eval x)
    (δ : ℝ)
    (hthreshold :
      ((max R ((n + 1) * (H.card - 1) + r) : ℕ) : ℝ) /
        (Fintype.card F : ℝ) < δ)
    (hconj : δ ≤ Probability.eventProb (fun x : Fin (n + 1) → F =>
      sumcheckConjunctionSatisfied H κ a hd f core x)) :
    ∀ j : Fin (n + 1), ∀ x : Fin (j.val + 1) → F,
      (sumcheckCandidatePartialLDF f a j).eval x =
        (sumcheckProductPartialLDF H κ E chain (j.val + 1)).eval x := by
  intro j
  refine Fin.reverseInduction
    (motive := fun j : Fin (n + 1) =>
      ∀ x : Fin (j.val + 1) → F,
        (sumcheckCandidatePartialLDF f a j).eval x =
          (sumcheckProductPartialLDF H κ E chain (j.val + 1)).eval x)
    ?_ ?_ j
  · simpa using sumcheckCandidateLeaf_agreement H κ f core E chain a hd hcore δ
      hthreshold hconj
  · intro i ih
    exact sumcheckCandidatePath_agreement H κ f core E chain a i δ hthreshold
      hconj ih

end
end
