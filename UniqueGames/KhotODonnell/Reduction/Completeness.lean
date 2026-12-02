import UniqueGames.KhotODonnell.Reduction.Instance
import UniqueGames.LongCode.OuterLabels

/-!
# Completeness of the reduction

Given a labelling of the outer unique game, the **dictator cut** puts `(v, z)` on the side
`z(labV v)`.  Its clouds are averages of dictators, and because distinct dictators are
`A_ε`-orthogonal (`koForm_chi_chi`) the completeness comes out as an *exact identity*:

  `⟨g_u, A_ε g_u⟩ = ε · Pr_{k,k'}[ a_k = a_{k'} ]`,

where `a_k` is the label that edge `k` pulls back from its right endpoint.  Everything above
level 1 cancels because `ĝ_u` is supported on singletons, and the level-1 cross terms cancel
because `⟨χ_i, A_ε χ_j⟩ = 0` for `i ≠ j`.

Two simplifications over the Max-Cut reduction of Khot–Kindler–Mossel–O'Donnell (KKMO) follow:

* **No folding is needed.**  In KKMO the constant function has to be excluded by folding; here
  `c₀ = -1 < 0` penalises it automatically.
* **An outer game of value `1/2` suffices.**  The agreement probability `Pr_{k,k'}[a_k = a_{k'}]`
  is at least `localSat(u)²`, so a half-satisfied outer game still leaves gain `Ω(ε)` — which is
  exactly what `UniqueGames.DKKMS.UGHalfStatement` provides.
-/

namespace UniqueGames.KhotODonnell

open Boolean.Cube

noncomputable section

variable {R D : ℕ} (eps : ℝ) (G : LongCodeOuter R D) [Nonempty G.U] [NeZero D]

/-! ## Bilinearity over edge averages -/

omit [NeZero D] in
/-- `koForm` of a pair of edge-averages is the average of `koForm` over pairs of edges.  This is
the interchange that lets the cloud be analysed one edge at a time. -/
lemma koForm_avg (h : Fin D → Ω (Fin R) → ℝ) :
    koForm eps (fun x => Probability.avg (fun k => h k x)) (fun y => Probability.avg (fun k => h k y))
      = Probability.avg (fun kk : Fin D × Fin D => koForm eps (h kk.1) (h kk.2)) := by
  have hlhs : koForm eps (fun x => Probability.avg (fun k => h k x)) (fun y => Probability.avg (fun k => h k y))
      = -∑ x : Ω (Fin R), ∑ y : Ω (Fin R),
          koKernel eps x y * Probability.avg (fun k => h k x) * Probability.avg (fun k => h k y) := by
    rw [sum_sum_koKernel_mul]; ring
  have hrhs : ∀ kk : Fin D × Fin D, koForm eps (h kk.1) (h kk.2)
      = -∑ x : Ω (Fin R), ∑ y : Ω (Fin R), koKernel eps x y * h kk.1 x * h kk.2 y := by
    intro kk; rw [sum_sum_koKernel_mul]; ring
  have hswap : Probability.avg (fun kk : Fin D × Fin D =>
        ∑ x : Ω (Fin R), ∑ y : Ω (Fin R), koKernel eps x y * h kk.1 x * h kk.2 y)
      = ∑ x : Ω (Fin R), ∑ y : Ω (Fin R),
          koKernel eps x y * Probability.avg (fun k => h k x) * Probability.avg (fun k => h k y) := by
    rw [avg_sum']
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [avg_sum']
    exact Finset.sum_congr rfl fun y _ =>
      avg_prod_mul (koKernel eps x y) (fun k => h k x) (fun k => h k y)
  rw [hlhs]
  simp only [hrhs]
  have hneg : Probability.avg (fun kk : Fin D × Fin D =>
        -∑ x : Ω (Fin R), ∑ y : Ω (Fin R), koKernel eps x y * h kk.1 x * h kk.2 y)
      = -Probability.avg (fun kk : Fin D × Fin D =>
        ∑ x : Ω (Fin R), ∑ y : Ω (Fin R), koKernel eps x y * h kk.1 x * h kk.2 y) := by
    simpa using Probability.avg_mul_left (-1 : ℝ) (fun kk : Fin D × Fin D =>
      ∑ x : Ω (Fin R), ∑ y : Ω (Fin R), koKernel eps x y * h kk.1 x * h kk.2 y)
  rw [hneg, hswap]

/-! ## The dictator cut -/

variable (labU : G.U → Fin R) (labV : G.V → Fin R)

/-- The **dictator cut**: at the copy of the cube sitting over `v`, cut according to coordinate
`labV v`. -/
def koDictatorCut : KOVertex G → Bool := fun p => p.2 (labV p.1)

omit [Nonempty G.U] [NeZero D] in
lemma cutFun_koDictatorCut (v : G.V) :
    cutFun G (koDictatorCut G labV) v = χ ({labV v} : Finset (Fin R)) := by
  funext z
  show sgn (z (labV v)) = ∏ i ∈ ({labV v} : Finset (Fin R)), sgn (z i)
  rw [Finset.prod_singleton]

/-- The label that edge `(u,k)` pulls back from its right endpoint. -/
def pullLabel (u : G.U) (k : Fin D) : Fin R :=
  (G.edgePerm u k).symm (labV (G.edgeVertex u k))

omit [Nonempty G.U] [NeZero D] in
/-- An outer edge is satisfied exactly when its pulled-back label is the left label. -/
lemma edgeSatisfied_iff (u : G.U) (k : Fin D) :
    longCodeOuterEdgeSatisfied G labU labV u k
      = if pullLabel G labV u k = labU u then (1 : ℝ) else 0 := by
  unfold longCodeOuterEdgeSatisfied pullLabel
  have hiff : (G.edgePerm u k (labU u) = labV (G.edgeVertex u k))
      ↔ ((G.edgePerm u k).symm (labV (G.edgeVertex u k)) = labU u) := by
    constructor
    · intro h; rw [← h, Equiv.symm_apply_apply]
    · intro h; rw [← h, Equiv.apply_symm_apply]
  exact if_congr hiff rfl rfl

omit [Nonempty G.U] [NeZero D] in
/-- The cloud of the dictator cut is the average of the pulled-back dictators. -/
lemma koCloud_koDictatorCut (u : G.U) :
    koCloud G (koDictatorCut G labV) u
      = fun x => Probability.avg (fun k : Fin D => χ ({pullLabel G labV u k} : Finset (Fin R)) x) := by
  funext x
  unfold koCloud
  refine congrArg Probability.avg (funext fun k => ?_)
  rw [cutFun_koDictatorCut, koPullback_chi_singleton]
  rfl

/-! ## The exact completeness identity -/

omit [Nonempty G.U] [NeZero D] in
/-- **The gain of the dictator cut at `u` is exactly `ε` times the agreement probability of the
pulled-back labels.**

The proof expands the cloud by bilinearity (`koForm_avg`) and evaluates each pair with
`koForm_chi_chi`: distinct dictators are `A_ε`-orthogonal, so the cross terms vanish. -/
theorem koGain_koDictatorCut (u : G.U) :
    koGain eps (koCloud G (koDictatorCut G labV) u)
      = eps * Probability.avg (fun kk : Fin D × Fin D =>
          if pullLabel G labV u kk.1 = pullLabel G labV u kk.2 then (1 : ℝ) else 0) := by
  classical
  rw [koGain, koCloud_koDictatorCut]
  rw [koForm_avg eps (fun k => χ ({pullLabel G labV u k} : Finset (Fin R)))]
  have hkk : ∀ kk : Fin D × Fin D,
      koForm eps (χ ({pullLabel G labV u kk.1} : Finset (Fin R)))
          (χ ({pullLabel G labV u kk.2} : Finset (Fin R)))
        = eps * (if pullLabel G labV u kk.1 = pullLabel G labV u kk.2 then (1 : ℝ) else 0) := by
    intro kk
    rw [koForm_chi_chi, Finset.card_singleton, koCoeff_one]
    have hiff : (({pullLabel G labV u kk.1} : Finset (Fin R)) = {pullLabel G labV u kk.2})
        ↔ (pullLabel G labV u kk.1 = pullLabel G labV u kk.2) :=
      ⟨fun h => Finset.singleton_injective h, fun h => by rw [h]⟩
    rw [if_congr hiff rfl rfl]
    split_ifs <;> ring
  simp only [hkk]
  exact Probability.avg_mul_left eps _

/-! ## From per-vertex agreement to the outer value -/

/-- The local satisfied-edge fraction at a left vertex. -/
def koLocalSat (u : G.U) : ℝ :=
  Probability.avg (fun k : Fin D => if pullLabel G labV u k = labU u then (1 : ℝ) else 0)

omit [Nonempty G.U] [NeZero D] in
/-- **Two edges that both agree with the left label agree with each other**, so the agreement
probability dominates the square of the local satisfied fraction. -/
lemma sq_koLocalSat_le_agree (u : G.U) :
    (koLocalSat G labU labV u) ^ 2
      ≤ Probability.avg (fun kk : Fin D × Fin D =>
          if pullLabel G labV u kk.1 = pullLabel G labV u kk.2 then (1 : ℝ) else 0) := by
  classical
  set f : Fin D → ℝ := fun k => if pullLabel G labV u k = labU u then (1 : ℝ) else 0 with hf
  have hsq : (koLocalSat G labU labV u) ^ 2
      = Probability.avg (fun p : Fin D × Fin D => 1 * f p.1 * f p.2) := by
    rw [avg_prod_mul]
    unfold koLocalSat
    rw [hf]
    ring
  rw [hsq]
  refine Probability.avg_le_avg fun p => ?_
  by_cases h1 : pullLabel G labV u p.1 = labU u
  · by_cases h2 : pullLabel G labV u p.2 = labU u
    · simp [hf, h1, h2]
    · simp [hf, h2]
      positivity
  · simp [hf, h1]
    positivity

omit [Nonempty G.U] [NeZero D] in
lemma koLocalSat_eq_avg_edgeSatisfied (u : G.U) :
    koLocalSat G labU labV u
      = Probability.avg (fun k : Fin D => longCodeOuterEdgeSatisfied G labU labV u k) := by
  unfold koLocalSat
  exact congrArg Probability.avg (funext fun k => (edgeSatisfied_iff G labU labV u k).symm)

omit [Nonempty G.U] [NeZero D] in
/-- Averaging the local satisfied fractions recovers the outer value. -/
lemma avg_koLocalSat : Probability.avg (fun u : G.U => koLocalSat G labU labV u)
    = longCodeOuterValue G labU labV := by
  unfold longCodeOuterValue
  rw [show (fun u : G.U => koLocalSat G labU labV u)
      = fun u : G.U => Probability.avg (fun k : Fin D => longCodeOuterEdgeSatisfied G labU labV u k) from
    funext fun u => koLocalSat_eq_avg_edgeSatisfied G labU labV u]
  exact avg_avg_eq_avg_prod _

/-! ## Completeness -/

omit [NeZero D] in
/-- **The dictator cut has gain at least `ε` times the square of the outer value.**

There is no error term and no lower bound on `R`.  The two inequalities used are
`localSat(u)² ≤ Pr_{k,k'}[a_k = a_{k'}]` (`sq_koLocalSat_le_agree`) and
`(𝔼_u localSat(u))² ≤ 𝔼_u[localSat(u)²]`. -/
theorem koGain_dictatorCut_ge (heps : 0 ≤ eps) :
    eps * (longCodeOuterValue G labU labV) ^ 2
      ≤ Probability.avg (fun u : G.U => koGain eps (koCloud G (koDictatorCut G labV) u)) := by
  have hpt : ∀ u : G.U, eps * (koLocalSat G labU labV u) ^ 2
      ≤ koGain eps (koCloud G (koDictatorCut G labV) u) := by
    intro u
    rw [koGain_koDictatorCut]
    exact mul_le_mul_of_nonneg_left (sq_koLocalSat_le_agree G labU labV u) heps
  have h1 : Probability.avg (fun u : G.U => eps * (koLocalSat G labU labV u) ^ 2)
      ≤ Probability.avg (fun u : G.U => koGain eps (koCloud G (koDictatorCut G labV) u)) :=
    Probability.avg_le_avg hpt
  have h2 : Probability.avg (fun u : G.U => eps * (koLocalSat G labU labV u) ^ 2)
      = eps * Probability.avg (fun u : G.U => (koLocalSat G labU labV u) ^ 2) :=
    Probability.avg_mul_left eps _
  have h3 : (longCodeOuterValue G labU labV) ^ 2
      ≤ Probability.avg (fun u : G.U => (koLocalSat G labU labV u) ^ 2) := by
    rw [← avg_koLocalSat G labU labV]
    exact avg_sq_ge_sq_avg _
  have h4 : eps * (longCodeOuterValue G labU labV) ^ 2
      ≤ eps * Probability.avg (fun u : G.U => (koLocalSat G labU labV u) ^ 2) :=
    mul_le_mul_of_nonneg_left h3 heps
  linarith [h1, h2, h4]

variable [DecidableEq G.V]

/-- **Completeness of the reduction.**  A labelling of value `c` for the outer unique game yields
a cut of the Max-Cut-Gain instance of fraction at least `1/2 + ε c² / 2`: the dictator cut
`koDictatorCut`. -/
theorem koCutFraction_dictatorCut_ge (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / 2) :
    1 / 2 + eps * (longCodeOuterValue G labU labV) ^ 2 / 2
      ≤ (koOperator eps G heps0 heps1).cutFraction (koDictatorCut G labV) := by
  refine NegProbOp.half_add_half_mul_le_cutFraction _ ?_
  rw [koOperator_gain_eq_cloud]
  exact koGain_dictatorCut_ge eps G labU labV heps0

/-- **The value-`1/2` case**, which is what `UniqueGames.DKKMS.UGHalfStatement` supplies: a
half-satisfied outer game still leaves gain `ε/4`, hence a cut of `1/2 + ε/8`. -/
theorem koCutFraction_ge_of_half (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / 2)
    (hval : 1 / 2 ≤ longCodeOuterValue G labU labV) :
    1 / 2 + eps / 8 ≤ (koOperator eps G heps0 heps1).cutFraction (koDictatorCut G labV) := by
  refine le_trans ?_ (koCutFraction_dictatorCut_ge eps G labU labV heps0 heps1)
  have hsq : (1 / 2 : ℝ) ^ 2 ≤ (longCodeOuterValue G labU labV) ^ 2 := by nlinarith
  nlinarith

end

end UniqueGames.KhotODonnell
