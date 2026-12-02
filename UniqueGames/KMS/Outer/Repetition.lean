import UniqueGames.KMS.Outer.Points
import Probability.Average.Fubini
import Mathlib.Data.Set.Pairwise.Lattice
import Mathlib.Data.Fintype.Perm
import Probability.FDist.Conditioning
import Probability.FDist.Iid
import Probability.FDist.Pi.Basic
import Probability.FDist.Uniform

/-!
# Factorization of the point-list law for the outer repetition

The Khot–Minzer–Safra (KMS) outer verifier samples a list of `q` points in the coordinate space
of the retained variables. On a legitimate tuple the retained variable sets of distinct equations
are disjoint, so this uniform point-list law is exactly the product of the per-equation uniform
point-list laws (`adviceAvg_pointVariables_eq_avg_keptVars`). The file then rewrites the points
game over ordered equation tuples: `pointsExp` is the average over ordered tuples with legitimate
image, and `pointsValue` is the acceptance probability of the dependent sample
`orderedPointSampleDist` (`pointsValue_eq_orderedPointSampleDist_prob`). Conditioning on
legitimacy costs at most the inverse of the legitimacy mass
(`orderedPointSampleDist_prob_le_unconditioned_div_legit`). This is the form in which the points
game is compared with the repeated one-coordinate game.
-/

noncomputable section

namespace UniqueGames.KMS
namespace OuterPoints

open scoped BigOperators


open DKKMS
open UniqueGames.DKKMS.ThreeLin Boolean

universe u v

variable {ι : Type u} {E : Type v} [DecidableEq ι] [Fintype ι] [DecidableEq E]
  [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

omit [Fintype ι] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- Coordinates on a disjoint finite union are the dependent product of the local coordinates. -/
def coordSpaceBiUnionEquiv {U : Finset E} {W : E -> Finset ι}
    (hW : (U : Set E).PairwiseDisjoint (fun e => (W e : Set ι))) :
    coordSpace (U.biUnion W) ≃
      (∀ e : (U : Set E), coordSpace (W e)) := by
  let hset : (U.biUnion W : Set ι) =
      ⋃ e ∈ (U : Set E), (W e : Set ι) := by
    ext i
    simp
  let es : ↥(U.biUnion W) ≃
      Σ e : (U : Set E), ↥(W e) :=
    (Set.equivOfEq hset).trans (Set.biUnionEqSigmaOfDisjoint hW)
  let ef : (↥(U.biUnion W) -> F2) ≃
      ((Σ e : (U : Set E), ↥(W e)) -> F2) :=
    Equiv.arrowCongr es (Equiv.refl F2)
  let ecurry : ((Σ e : (U : Set E), ↥(W e)) -> F2) ≃
      (∀ e : (U : Set E), ↥(W e) -> F2) :=
    Equiv.piCurry (fun _ _ => F2)
  let elocal :
      (∀ e : (U : Set E), ↥(W e) -> F2) ≃
        (∀ e : (U : Set E), coordSpace (W e)) :=
    Equiv.piCongrRight (fun e => (coordSpaceEquiv (W e)).symm.toEquiv)
  exact (coordSpaceEquiv (U.biUnion W)).toEquiv.trans
    (ef.trans (ecurry.trans elocal))

omit [Fintype ι] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- The coordinate equivalence lifted to a list of `q` points. -/
def pointAdviceBiUnionEquiv {q : ℕ} {U : Finset E} {W : E -> Finset ι}
    (hW : (U : Set E).PairwiseDisjoint (fun e => (W e : Set ι))) :
    PointAdvice ι q (U.biUnion W) ≃
      (∀ e : (U : Set E), PointAdvice ι q (W e)) :=
  (Equiv.arrowCongr (Equiv.refl (Fin q)) (coordSpaceBiUnionEquiv hW)).trans
    (Equiv.piComm (fun (_ : Fin q) (e : (U : Set E)) => coordSpace (W e)))

omit [Fintype ι] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- Glue per-equation point lists into the global point list on the disjoint union. -/
def gluePointAdvice {q : ℕ} {U : Finset E} {W : E -> Finset ι}
    (hW : (U : Set E).PairwiseDisjoint (fun e => (W e : Set ι)))
    (xs : ∀ e : (U : Set E), PointAdvice ι q (W e)) :
    PointAdvice ι q (U.biUnion W) :=
  (pointAdviceBiUnionEquiv hW).symm xs

omit [Fintype ι] [Fintype E] [Module.Finite F2 (Space ι)] in
/-- The uniform average over point lists on a disjoint union is the product-space average over
the per-equation point lists. This is an exact finite reindexing. -/
theorem adviceAvg_biUnion_eq_avg_local
    {q : ℕ} {U : Finset E} {W : E -> Finset ι}
    (hW : (U : Set E).PairwiseDisjoint (fun e => (W e : Set ι)))
    (f : PointAdvice ι q (U.biUnion W) -> ℝ) :
    adviceAvg q (U.biUnion W) f =
      Probability.avg (fun xs : ∀ e : (U : Set E), PointAdvice ι q (W e) =>
        f (gluePointAdvice hW xs)) := by
  unfold adviceAvg
  exact (Probability.avg_equiv (pointAdviceBiUnionEquiv hW).symm f).symm

omit [Fintype ι] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- The retained windows of a valid restriction of a legitimate tuple are pairwise disjoint. -/
theorem keptVars_pairwiseDisjoint
    {inst : ThreeLin ι E} {U : Finset E} (hU : inst.Legit U)
    {p : ∀ e ∈ U, Option ι}
    (hp : inst.ValidRestriction U (toRestriction U p)) :
    (U : Set E).PairwiseDisjoint
      (fun e => (keptVars inst (toRestriction U p) e : Set ι)) := by
  intro e he e' he' hne
  simpa only [Finset.disjoint_coe] using
    (Finset.disjoint_of_subset_left
      (keptVars_subset hp he)
      (Finset.disjoint_of_subset_right
        (keptVars_subset hp he') (hU e he e' he' hne)))

omit [Fintype ι] [Fintype E] [Module.Finite F2 (Space ι)] in
/-- The factorization `adviceAvg_biUnion_eq_avg_local` for the retained variables of a valid
restriction of a legitimate tuple. -/
theorem adviceAvg_pointVariables_eq_avg_keptVars
    {inst : ThreeLin ι E} {U : Finset E} (hU : inst.Legit U)
    {p : ∀ e ∈ U, Option ι}
    (hp : inst.ValidRestriction U (toRestriction U p)) (q : ℕ)
    (f : PointAdvice ι q (pointVariables inst U p) -> ℝ) :
    adviceAvg q (pointVariables inst U p) f =
      Probability.avg (fun xs :
        ∀ e : (U : Set E), PointAdvice ι q (keptVars inst (toRestriction U p) e) =>
        f (gluePointAdvice
          (W := fun e => keptVars inst (toRestriction U p) e)
          (keptVars_pairwiseDisjoint hU hp) xs)) := by
  simpa [pointVariables, restrictVars] using
    (adviceAvg_biUnion_eq_avg_local
      (q := q) (U := U)
      (W := fun e => keptVars inst (toRestriction U p) e)
      (keptVars_pairwiseDisjoint hU hp) f)

omit [Fintype ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- A cardinality-`k` set has exactly `k!` ordered `Fin k`-indexed enumerations. -/
theorem orderedImageFiber_card_eq_factorial
    {k : ℕ} {U : Finset E} (hU : U.card = k) :
    (Finset.univ.filter (fun es : Fin k → E => Finset.univ.image es = U)).card = k.factorial := by
  classical
  let A := {es : Fin k → E // Finset.univ.image es = U}
  let enum : Fin k ≃ U := (Finset.equivFinOfCardEq hU).symm
  let lift : A → (Fin k → U) := fun es i =>
    ⟨es.1 i, by
      have hi : es.1 i ∈ Finset.univ.image es.1 := by
        exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
      rw [es.2] at hi
      exact hi⟩
  have hlift_inj : ∀ es : A, Function.Injective (lift es) := by
    intro es i j hij
    have himage : (Finset.univ.image es.1).card =
        (Finset.univ : Finset (Fin k)).card := by
      rw [es.2]
      simp [hU]
    have hinjOn :=
      (Finset.card_image_iff (s := (Finset.univ : Finset (Fin k)))
        (f := es.1)).mp himage
    exact hinjOn (Finset.mem_univ i) (Finset.mem_univ j)
      (congrArg Subtype.val hij)
  have hlift_surj : ∀ es : A, Function.Surjective (lift es) := by
    intro es u
    have huimage : u.1 ∈ Finset.univ.image es.1 := by
      rw [es.2]
      exact u.2
    rcases Finset.mem_image.mp huimage with ⟨i, _, hval⟩
    refine ⟨i, ?_⟩
    exact Subtype.ext hval
  have hlift_bij : ∀ es : A, Function.Bijective (lift es) := by
    intro es
    exact ⟨hlift_inj es, hlift_surj es⟩
  let toEquiv : A → (Fin k ≃ U) := fun es =>
    Equiv.ofBijective (lift es) (hlift_bij es)
  let inv : (Fin k ≃ U) → A := fun g =>
    ⟨fun i => (g i).1, by
      apply Finset.ext
      intro x
      constructor
      · intro hx
        rcases Finset.mem_image.mp hx with ⟨i, _, hval⟩
        rw [← hval]
        exact (g i).2
      · intro hx
        let ux : U := ⟨x, hx⟩
        rcases g.surjective ux with ⟨i, hi⟩
        have hval' := congrArg (fun z : U => (z : E)) hi
        have hux : (ux : E) = x := by simp [ux]
        rw [hux] at hval'
        exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hval'⟩⟩
  have hto_inv : ∀ es : A, inv (toEquiv es) = es := by
    intro es
    apply Subtype.ext
    funext i
    rfl
  have hinv_to : ∀ g : (Fin k ≃ U), toEquiv (inv g) = g := by
    intro g
    apply Equiv.ext
    intro i
    apply Subtype.ext
    rfl
  let eA : A ≃ (Fin k ≃ U) :=
    { toFun := toEquiv
      invFun := inv
      left_inv := hto_inv
      right_inv := hinv_to }
  have hcardA : Fintype.card A = k.factorial := by
    calc
      Fintype.card A = Fintype.card (Fin k ≃ U) := Fintype.card_congr eA
      _ = (Fintype.card (Fin k)).factorial := Fintype.card_equiv enum
      _ = k.factorial := by simp
  have hfilter :
      (Finset.univ.filter (fun es : Fin k → E => Finset.univ.image es = U)).card =
        Fintype.card A := by
    simpa [A] using
      (Finset.card_subtype (p := fun es : Fin k → E => Finset.univ.image es = U)
        (s := (Finset.univ : Finset (Fin k → E)))).symm
  rw [hfilter, hcardA]

omit [Fintype ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- If every set in `S` has `k` elements, the ordered `k`-tuples whose image lies in `S` and
satisfies `P` number `|S.filter P| * k!`. -/
theorem orderedImageEvent_card_eq_filter_card_mul_factorial
    {k : ℕ} {S : Finset (Finset E)}
    (hcard : ∀ U ∈ S, U.card = k)
    (P : Finset E → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun es : Fin k → E =>
      Finset.univ.image es ∈ S ∧ P (Finset.univ.image es))).card =
      (S.filter P).card * k.factorial := by
  classical
  let g : (Fin k → E) → Finset E := fun es => Finset.univ.image es
  let s := Finset.univ.filter (fun es : Fin k → E => g es ∈ S ∧ P (g es))
  have hmaps : ∀ es ∈ s, g es ∈ S.filter P := by
    intro es hes
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hes).2.1,
      (Finset.mem_filter.1 hes).2.2⟩
  have hcardfiber := Finset.card_eq_sum_card_fiberwise
    (f := g) (s := s) (t := S.filter P) (H := by
      intro es hes
      exact hmaps es hes)
  have hfiber_eq : ∀ U ∈ S.filter P,
      {es ∈ s | g es = U}.card = k.factorial := by
    intro U hU
    have hUcard : U.card = k := hcard U (Finset.mem_filter.1 hU).1
    have hfilter_eq :
        (Finset.univ.filter (fun es : Fin k → E =>
          g es ∈ S ∧ P (g es))).filter (fun es => g es = U) =
          Finset.univ.filter (fun es : Fin k → E => g es = U) := by
      ext es
      constructor
      · intro hes
        have hes' := Finset.mem_filter.1 hes
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hes'.2⟩
      · intro hes
        have heq := Finset.mem_filter.1 hes
        have hS : g es ∈ S := by
          rw [heq.2]
          exact (Finset.mem_filter.1 hU).1
        have hP : P (g es) := by
          rw [heq.2]
          exact (Finset.mem_filter.1 hU).2
        exact Finset.mem_filter.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨hS, hP⟩⟩, heq.2⟩
    rw [hfilter_eq]
    exact orderedImageFiber_card_eq_factorial hUcard
  calc
    (Finset.univ.filter (fun es : Fin k → E =>
      Finset.univ.image es ∈ S ∧ P (Finset.univ.image es))).card = s.card := by rfl
    _ = ∑ U ∈ S.filter P, {es ∈ s | g es = U}.card := hcardfiber
    _ = ∑ _ ∈ S.filter P, k.factorial := by
      apply Finset.sum_congr rfl
      intro U hU
      exact hfiber_eq U hU
    _ = (S.filter P).card * k.factorial := by
      simp

omit [Fintype ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- A sum over legitimate tuples, multiplied by `k!`, is the sum over ordered `k`-tuples with
legitimate image. -/
theorem sum_legitTuples_mul_factorial_eq_sum_orderedImage
    {inst : ThreeLin ι E} {k : ℕ} (f : Finset E → ℝ) :
    (∑ U ∈ legitTuples inst k, f U) * (k.factorial : ℝ) =
      ∑ es ∈ Finset.univ.filter (fun es : Fin k → E =>
        Finset.univ.image es ∈ legitTuples inst k),
        f (Finset.univ.image es) := by
  classical
  let S : Finset (Finset E) := legitTuples inst k
  let g : (Fin k → E) → Finset E := fun es => Finset.univ.image es
  let s := Finset.univ.filter (fun es : Fin k → E => g es ∈ S)
  have hmaps : ∀ es ∈ s, g es ∈ S := by
    intro es hes
    exact (Finset.mem_filter.1 hes).2
  have hcardfiber : ∀ U ∈ S, {es ∈ s | g es = U}.card = k.factorial := by
    intro U hU
    have hUcard : U.card = k := card_of_mem_legitTuples hU
    have hfilter_eq :
        s.filter (fun es => g es = U) =
          Finset.univ.filter (fun es : Fin k → E => g es = U) := by
      ext es
      constructor
      · intro hes
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hes).2⟩
      · intro hes
        have heq := Finset.mem_filter.1 hes
        have hS : g es ∈ S := by
          rw [heq.2]
          exact hU
        exact Finset.mem_filter.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hS⟩, heq.2⟩
    rw [hfilter_eq]
    simpa [S, g] using orderedImageFiber_card_eq_factorial hUcard
  have hsumfiber : ∀ U ∈ S,
      (∑ es ∈ s with g es = U, f (g es)) =
        (k.factorial : ℝ) * f U := by
    intro U hU
    have hfilter_eq :
        s.filter (fun es => g es = U) =
          Finset.univ.filter (fun es : Fin k → E => g es = U) := by
      ext es
      constructor
      · intro hes
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hes).2⟩
      · intro hes
        have heq := Finset.mem_filter.1 hes
        have hS : g es ∈ S := by
          rw [heq.2]
          exact hU
        exact Finset.mem_filter.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hS⟩, heq.2⟩
    rw [hfilter_eq]
    calc
      (∑ es with g es = U, f (g es)) =
          ∑ es with g es = U, f U := by
            apply Finset.sum_congr rfl
            intro es hes
            exact congrArg f (Finset.mem_filter.1 hes).2
      _ = ((Finset.univ.filter (fun es : Fin k → E => g es = U)).card : ℝ) * f U := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = (({es ∈ s | g es = U}.card : ℝ) * f U) := by
        rw [hfilter_eq]
      _ = (k.factorial : ℝ) * f U := by
        rw [hcardfiber U hU]
  have hfiberSum :
      (∑ U ∈ S, ∑ es ∈ s with g es = U, f (g es)) =
        ∑ es ∈ s, f (g es) :=
    Finset.sum_fiberwise_of_maps_to hmaps (fun es => f (g es))
  calc
    (∑ U ∈ legitTuples inst k, f U) * (k.factorial : ℝ) =
        (∑ U ∈ S, f U) * (k.factorial : ℝ) := by rfl
    _ = ∑ U ∈ S, (k.factorial : ℝ) * f U := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro U _
      ring
    _ = ∑ U ∈ S, ∑ es ∈ s with g es = U, f (g es) := by
      apply Finset.sum_congr rfl
      intro U hU
      exact (hsumfiber U hU).symm
    _ = ∑ es ∈ s, f (g es) := hfiberSum
    _ = ∑ es ∈ Finset.univ.filter (fun es : Fin k → E =>
        Finset.univ.image es ∈ legitTuples inst k),
        f (Finset.univ.image es) := by rfl

omit [Module.Finite F2 (Space ι)] in
/-- `pointsExp`, an average over legitimate tuples, is the normalized average over ordered tuples
with legitimate image. -/
theorem pointsExp_eq_orderedImage_avg
    {inst : ThreeLin ι E} {β : ℝ} {q k : ℕ}
    (f : Finset E → Finset ι → Advice ι q → ℝ) :
    pointsExp inst β q k f =
      ((legitTuples inst k).card : ℝ)⁻¹ *
        (k.factorial : ℝ)⁻¹ *
          ∑ es ∈ Finset.univ.filter (fun es : Fin k → E =>
            Finset.univ.image es ∈ legitTuples inst k),
            wexp (restrictionFinset inst (Finset.univ.image es))
              (restrictionWeight inst β (Finset.univ.image es)) (fun p =>
                let V := pointVariables inst (Finset.univ.image es) p
                adviceAvg q V (fun x =>
                  f (Finset.univ.image es) V (liftAdvice x))) := by
  classical
  let F : Finset E → ℝ := fun U =>
    wexp (restrictionFinset inst U) (restrictionWeight inst β U) (fun p =>
      let V := pointVariables inst U p
      adviceAvg q V (fun x => f U V (liftAdvice x)))
  have hreindex :=
    sum_legitTuples_mul_factorial_eq_sum_orderedImage (inst := inst) (k := k) F
  unfold pointsExp
  rw [avgOn_eq_sum_inv]
  calc
    (∑ U ∈ legitTuples inst k,
        ((legitTuples inst k).card : ℝ)⁻¹ * F U) =
        ((legitTuples inst k).card : ℝ)⁻¹ *
          ∑ U ∈ legitTuples inst k, F U := by
      rw [Finset.mul_sum]
    _ = ((legitTuples inst k).card : ℝ)⁻¹ *
          (k.factorial : ℝ)⁻¹ *
            ∑ es ∈ Finset.univ.filter (fun es : Fin k → E =>
              Finset.univ.image es ∈ legitTuples inst k), F (Finset.univ.image es) := by
      rw [← hreindex]
      have hfact : (k.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hfact]
    _ = ((legitTuples inst k).card : ℝ)⁻¹ *
          (k.factorial : ℝ)⁻¹ *
            ∑ es ∈ Finset.univ.filter (fun es : Fin k → E =>
              Finset.univ.image es ∈ legitTuples inst k),
            wexp (restrictionFinset inst (Finset.univ.image es))
              (restrictionWeight inst β (Finset.univ.image es)) (fun p =>
                let V := pointVariables inst (Finset.univ.image es) p
                adviceAvg q V (fun x =>
                  f (Finset.univ.image es) V (liftAdvice x))) := by
      rfl

omit [Module.Finite F2 (Space ι)] in
/-- The ordered-tuple form of `pointsExp` with the point average written as the product of the
per-equation point-list averages. -/
theorem pointsExp_eq_orderedImage_localPointAdviceAvg
    {inst : ThreeLin ι E} {β : ℝ} {q k : ℕ}
    (f : Finset E → Finset ι → Advice ι q → ℝ) :
    pointsExp inst β q k f =
      ((legitTuples inst k).card : ℝ)⁻¹ *
        (k.factorial : ℝ)⁻¹ *
          ∑ es : Fin k → E, if hU :
              Finset.univ.image es ∈ legitTuples inst k then
            wexp (restrictionFinset inst (Finset.univ.image es))
              (restrictionWeight inst β (Finset.univ.image es)) (fun p =>
                if hweight :
                    restrictionWeight inst β (Finset.univ.image es) p = 0 then 0 else
                  let hvalid : inst.ValidRestriction
                      (Finset.univ.image es) (toRestriction (Finset.univ.image es) p) :=
                    validRestriction_of_restrictionWeight_ne_zero hweight
                  let V := pointVariables inst (Finset.univ.image es) p
                  Probability.avg (fun xs :
                      ∀ e : ((Finset.univ.image es : Finset E) : Set E),
                        PointAdvice ι q
                          (keptVars inst
                            (toRestriction (Finset.univ.image es) p) e) =>
                    f (Finset.univ.image es) V
                      (liftAdvice (gluePointAdvice
                        (W := fun e => keptVars inst
                          (toRestriction (Finset.univ.image es) p) e)
                        (keptVars_pairwiseDisjoint
                          (legit_of_mem_legitTuples hU) hvalid) xs)))) else 0 := by
  classical
  rw [pointsExp_eq_orderedImage_avg (inst := inst) (β := β) (q := q) (k := k) f]
  apply congrArg (fun z : ℝ =>
    ((legitTuples inst k).card : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ * z)
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro es _
  by_cases hU : Finset.univ.image es ∈ legitTuples inst k
  · have hlocal :
      wexp (restrictionFinset inst (Finset.univ.image es))
          (restrictionWeight inst β (Finset.univ.image es)) (fun p =>
            let V := pointVariables inst (Finset.univ.image es) p
            adviceAvg q V (fun x =>
              f (Finset.univ.image es) V (liftAdvice x))) =
        wexp (restrictionFinset inst (Finset.univ.image es))
          (restrictionWeight inst β (Finset.univ.image es)) (fun p =>
            if hweight :
                restrictionWeight inst β (Finset.univ.image es) p = 0 then 0 else
              let hvalid : inst.ValidRestriction
                  (Finset.univ.image es) (toRestriction (Finset.univ.image es) p) :=
                validRestriction_of_restrictionWeight_ne_zero hweight
              let V := pointVariables inst (Finset.univ.image es) p
              Probability.avg (fun xs :
                  ∀ e : ((Finset.univ.image es : Finset E) : Set E),
                    PointAdvice ι q
                      (keptVars inst
                        (toRestriction (Finset.univ.image es) p) e) =>
                f (Finset.univ.image es) V
                  (liftAdvice (gluePointAdvice
                    (W := fun e => keptVars inst
                      (toRestriction (Finset.univ.image es) p) e)
                    (keptVars_pairwiseDisjoint
                      (legit_of_mem_legitTuples hU) hvalid) xs)))) := by
      apply wexp_congr_of_ne_zero _ _ _
      intro p _ hweight
      have hlegit : inst.Legit (Finset.univ.image es) :=
        legit_of_mem_legitTuples hU
      have hvalid : inst.ValidRestriction
          (Finset.univ.image es) (toRestriction (Finset.univ.image es) p) :=
        validRestriction_of_restrictionWeight_ne_zero hweight
      have hfactor := adviceAvg_pointVariables_eq_avg_keptVars hlegit hvalid q
        (fun x => f (Finset.univ.image es)
          (pointVariables inst (Finset.univ.image es) p) (liftAdvice x))
      simp only [dite_eq_right hweight]
      convert hfactor using 1
      rfl
    simpa [hU] using hlocal
  · simp [hU]

omit [DecidableEq E] [Fintype ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- Every ordered `k`-tuple has the same mass under iid uniform equation sampling. -/
theorem iid_uniform_prob_eq_card_mul_mass
    [Nonempty E] {k : ℕ} (Q : (Fin k → E) → Prop) [DecidablePred Q] :
    (Probability.FDist.iid (Probability.FDist.uniform E) k).prob Q =
      ((Finset.univ.filter Q).card : ℝ) *
        (((Fintype.card E : NNReal)⁻¹) ^ k : ℝ) := by
  classical
  unfold Probability.FDist.prob Probability.FDist.probNNReal
  rw [NNReal.coe_sum]
  have hmass : ∀ es : Fin k → E,
      ((Probability.FDist.iid (Probability.FDist.uniform E) k).p es : ℝ) =
        (((Fintype.card E : NNReal)⁻¹) ^ k : ℝ) := by
    intro es
    rw [Probability.FDist.iid_apply_pointwise]
    simp [Probability.FDist.uniform_apply]
  calc
    (∑ a, ↑(if Q a then
        (Probability.FDist.iid (Probability.FDist.uniform E) k).p a else 0))
        = ∑ a, if Q a then (((Fintype.card E : NNReal)⁻¹) ^ k : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro a _
          by_cases hQ : Q a <;> simp [hQ, hmass a]
    _ = ∑ a ∈ Finset.univ.filter Q,
        (((Fintype.card E : NNReal)⁻¹) ^ k : ℝ) := by
          rw [Finset.sum_filter]
    _ = ((Finset.univ.filter Q).card : ℝ) *
        (((Fintype.card E : NNReal)⁻¹) ^ k : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

omit [Fintype ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- If some legitimate `k`-tuple exists, iid uniform sampling of `k` equations has a legitimate
image with positive probability. -/
theorem iid_uniform_legitImage_probNNReal_ne_zero_of_nonempty
    [Nonempty E] {inst : ThreeLin ι E} {k : ℕ}
    (hlegit : (legitTuples inst k).Nonempty) :
    (Probability.FDist.iid (Probability.FDist.uniform E) k).probNNReal
      (fun es => Finset.univ.image es ∈ legitTuples inst k) ≠ 0 := by
  classical
  rcases hlegit with ⟨U, hU⟩
  have hcard : U.card = k := card_of_mem_legitTuples hU
  let enum : Fin k ≃ U := (Finset.equivFinOfCardEq hcard).symm
  let es : Fin k → E := fun i => (enum i : E)
  have himage : Finset.univ.image es = U := by
    apply Finset.ext
    intro x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨i, _, hval⟩
      rw [← hval]
      exact (enum i).property
    · intro hx
      let ux : U := ⟨x, hx⟩
      rcases enum.surjective ux with ⟨i, hi⟩
      have hval' := congrArg (fun z : U => (z : E)) hi
      have hux : (ux : E) = x := by simp [ux]
      rw [hux] at hval'
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hval'⟩
  intro hzero
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (f := fun es : Fin k → E =>
        if Finset.univ.image es ∈ legitTuples inst k then
          (Probability.FDist.iid (Probability.FDist.uniform E) k).p es else 0)
      (s := (Finset.univ : Finset (Fin k → E)))
      (by intro es _; positivity)).mp hzero es (Finset.mem_univ _)
  have hmass :
      (Probability.FDist.iid (Probability.FDist.uniform E) k).p es ≠ 0 := by
    rw [Probability.FDist.iid_apply_pointwise]
    simp [Probability.FDist.uniform_apply]
  have hterm' :
      (Probability.FDist.iid (Probability.FDist.uniform E) k).p es = 0 := by
    simpa only [himage, ite_eq_left hU] using hterm
  exact hmass hterm'

omit [Fintype ι] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- The uniform average of an indicator over legitimate tuples equals the probability of the
event for `k` iid uniform equations conditioned on a legitimate image. -/
theorem avgOn_legitTuples_indicator_eq_conditioned_iid_uniform_image_prob
    [Nonempty E] {inst : ThreeLin ι E} {k : ℕ}
    (hlegit : (legitTuples inst k).Nonempty)
    (P : Finset E → Prop) [DecidablePred P] :
    Probability.avgOn (legitTuples inst k) (fun U => if P U then (1 : ℝ) else 0) =
      ((Probability.FDist.iid (Probability.FDist.uniform E) k).cond
        (fun es => Finset.univ.image es ∈ legitTuples inst k)
        (iid_uniform_legitImage_probNNReal_ne_zero_of_nonempty
          (inst := inst) (k := k) hlegit)).prob
        (fun es => P (Finset.univ.image es)) := by
  classical
  let S : Finset (Finset E) := legitTuples inst k
  let μ := Probability.FDist.iid (Probability.FDist.uniform E) k
  let L : (Fin k → E) → Prop := fun es => Finset.univ.image es ∈ S
  have hS : S.Nonempty := by
    simpa [S] using hlegit
  have hcard : ∀ U ∈ S, U.card = k := by
    intro U hU
    exact card_of_mem_legitTuples hU
  have hL' : μ.probNNReal L ≠ 0 := by
    simpa [μ, L, S] using
      (iid_uniform_legitImage_probNNReal_ne_zero_of_nonempty
        (inst := inst) (k := k) hlegit)
  have hnumCard := orderedImageEvent_card_eq_filter_card_mul_factorial
    (S := S) hcard P
  have hdenCard0 := orderedImageEvent_card_eq_filter_card_mul_factorial
    (S := S) hcard (fun _ => True)
  have hnumCard' :
      (Finset.univ.filter (fun es : Fin k → E =>
        L es ∧ P (Finset.univ.image es))).card =
        (S.filter P).card * k.factorial := by
    simpa [L] using hnumCard
  have hdenCard :
      (Finset.univ.filter (fun es : Fin k → E => L es)).card =
        S.card * k.factorial := by
    simpa [L] using hdenCard0
  have hnumProb := iid_uniform_prob_eq_card_mul_mass (E := E) (k := k)
    (fun es : Fin k → E => L es ∧ P (Finset.univ.image es))
  have hdenProb := iid_uniform_prob_eq_card_mul_mass (E := E) (k := k) L
  have hcond := Probability.FDist.cond_prob_eq μ L
    (fun es : Fin k → E => P (Finset.univ.image es)) hL'
  change Probability.avgOn S (fun U => if P U then (1 : ℝ) else 0) =
    (μ.cond L hL').prob (fun es => P (Finset.univ.image es))
  rw [hcond, hnumProb, hdenProb]
  let c : ℝ := (((Fintype.card E : NNReal)⁻¹) ^ k : ℝ)
  have hc : c ≠ 0 := by
    dsimp [c]
    positivity
  have hS0 : S.card ≠ 0 := Finset.card_ne_zero.mpr hS
  have hnum' :
      (((Finset.univ.filter (fun es : Fin k → E =>
        L es ∧ P (Finset.univ.image es))).card : ℝ) * c) =
        ((S.filter P).card : ℝ) * (k.factorial : ℝ) * c := by
    rw [hnumCard']
    push_cast
    ring
  have hden' :
      (((Finset.univ.filter (fun es : Fin k → E => L es)).card : ℝ) * c) =
        (S.card : ℝ) * (k.factorial : ℝ) * c := by
    rw [hdenCard]
    push_cast
    ring
  rw [hnum', hden']
  have hkfact : (k.factorial : ℝ) ≠ 0 := by positivity
  have hSreal : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS0
  simp only [Probability.avgOn]
  split_ifs with hzero
  · exact (hS0 hzero).elim
  · field_simp [hc, hkfact, hSreal]
    have hcardP : ((S.filter P).card : ℝ) =
        ∑ x ∈ S, if P x then (1 : ℝ) else 0 := by
      exact_mod_cast (Finset.card_filter P S)
    rw [hcardP]

omit [Fintype ι] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- The uniform average of an indicator on a finite dependent product is the probability of the
event under the product of the uniform laws. -/
theorem avg_indicator_eq_pi_uniform_prob
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {α : κ → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (P : (∀ i, α i) → Prop) [DecidablePred P] :
    Probability.avg (fun xs => if P xs then (1 : ℝ) else 0) =
      (Probability.FDist.pi
        (fun i => Probability.FDist.uniform (α i))).prob P := by
  classical
  unfold Probability.avg Probability.FDist.prob
  unfold Probability.FDist.probNNReal
  simp [Probability.FDist.pi_apply,
    Probability.FDist.uniform_apply]
  have hsum :
      (∑ x : (∀ i, α i),
          ↑(if P x then
            (∏ i, (Fintype.card (α i) : NNReal))⁻¹ else 0)) =
        ∑ x : (∀ i, α i),
          if P x then
            ((∏ i, (Fintype.card (α i) : NNReal))⁻¹ : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro x _hx
    by_cases hP : P x <;> simp [hP]
  rw [hsum, ← Finset.sum_filter]
  simp [div_eq_mul_inv]

omit [Fintype ι] [Fintype E] [Module.Finite F2 (Space ι)] in
/-- For a valid restriction of a legitimate tuple, the point-list average of an indicator is the
probability of the event under the product of the per-equation uniform point-list laws. -/
theorem adviceAvg_pointVariables_indicator_eq_pi_uniform_prob
    {inst : ThreeLin ι E} {U : Finset E} (hU : inst.Legit U)
    {p : ∀ e ∈ U, Option ι}
    (hp : inst.ValidRestriction U (toRestriction U p)) (q : ℕ)
    (P : Advice ι q → Prop) [DecidablePred P] :
    adviceAvg q (pointVariables inst U p) (fun x =>
      if P (liftAdvice x) then (1 : ℝ) else 0) =
      (Probability.FDist.pi (fun e : (U : Set E) =>
        Probability.FDist.uniform
          (PointAdvice ι q (keptVars inst (toRestriction U p) e)))).prob
        (fun xs => P (liftAdvice (gluePointAdvice
          (W := fun e => keptVars inst (toRestriction U p) e)
          (keptVars_pairwiseDisjoint hU hp) xs))) := by
  rw [adviceAvg_pointVariables_eq_avg_keptVars hU hp q]
  exact avg_indicator_eq_pi_uniform_prob _

open Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- The restriction-weighted point-list average of an indicator is a mixture, over restrictions,
of probabilities under products of uniform per-equation laws. -/
theorem restrictionWeightedAdviceAvg_indicator_eq_wexp_pi_uniform_prob
    {inst : ThreeLin ι E} {β : ℝ} {q k : ℕ} {U : Finset E}
    (hU : U ∈ legitTuples inst k)
    (P : Finset E → Finset ι → Advice ι q → Prop) :
    wexp (restrictionFinset inst U) (restrictionWeight inst β U) (fun p =>
      let V := pointVariables inst U p
      adviceAvg q V (fun x =>
        if P U V (liftAdvice x) then (1 : ℝ) else 0)) =
    wexp (restrictionFinset inst U) (restrictionWeight inst β U) (fun p =>
      if hweight : restrictionWeight inst β U p = 0 then 0 else
        let hvalid : inst.ValidRestriction U (toRestriction U p) :=
          validRestriction_of_restrictionWeight_ne_zero hweight
        let V := pointVariables inst U p
        (Probability.FDist.pi (fun e : (U : Set E) =>
          Probability.FDist.uniform
            (PointAdvice ι q (keptVars inst (toRestriction U p) e)))).prob
          (fun xs => P U V (liftAdvice (gluePointAdvice
            (W := fun e => keptVars inst (toRestriction U p) e)
            (keptVars_pairwiseDisjoint (legit_of_mem_legitTuples hU) hvalid) xs)))) := by
  apply wexp_congr_of_ne_zero _ _ _
  intro p _ hweight
  have hlegit : inst.Legit U := legit_of_mem_legitTuples hU
  have hvalid : inst.ValidRestriction U (toRestriction U p) :=
    validRestriction_of_restrictionWeight_ne_zero hweight
  have hfactor := adviceAvg_pointVariables_indicator_eq_pi_uniform_prob hlegit hvalid q
    (P U (pointVariables inst U p))
  simp only [dite_eq_right hweight]
  convert hfactor using 1

omit [Module.Finite F2 (Space ι)] in
/-- The restriction-weighted point-list average, rewritten with the per-equation point-list
averages.

Zero-weight restrictions are kept explicit in the right-hand side because they need not be
valid; their weighted contribution is zero. -/
theorem restrictionWeightedAdviceAvg_eq_localPointAdviceAvg
    {inst : ThreeLin ι E} {β : ℝ} {q k : ℕ} {U : Finset E}
    (hU : U ∈ legitTuples inst k)
    (f : Finset E → Finset ι → Advice ι q → ℝ) :
    wexp (restrictionFinset inst U) (restrictionWeight inst β U) (fun p =>
      let V := pointVariables inst U p
      adviceAvg q V (fun x => f U V (liftAdvice x))) =
    wexp (restrictionFinset inst U) (restrictionWeight inst β U) (fun p =>
      if hweight : restrictionWeight inst β U p = 0 then 0 else
        let hvalid : inst.ValidRestriction U (toRestriction U p) :=
          validRestriction_of_restrictionWeight_ne_zero hweight
        let V := pointVariables inst U p
        Probability.avg (fun xs :
            ∀ e : (U : Set E),
              PointAdvice ι q (keptVars inst (toRestriction U p) e) =>
          f U V (liftAdvice (gluePointAdvice
            (W := fun e => keptVars inst (toRestriction U p) e)
            (keptVars_pairwiseDisjoint
              (legit_of_mem_legitTuples hU) hvalid) xs)))) := by
  apply wexp_congr_of_ne_zero _ _ _
  intro p hp hweight
  have hlegit : inst.Legit U := legit_of_mem_legitTuples hU
  have hvalid : inst.ValidRestriction U (toRestriction U p) :=
    validRestriction_of_restrictionWeight_ne_zero hweight
  have hfactor := adviceAvg_pointVariables_eq_avg_keptVars hlegit hvalid q
    (fun x => f U (pointVariables inst U p) (liftAdvice x))
  simp only [dite_eq_right hweight]
  convert hfactor using 1
  rfl

/-- A restriction choice on the tuple `U`: for each `e ∈ U`, keep `e` whole (`none`) or single
out one variable. -/
abbrev RestrictionType (U : Finset E) :=
  ∀ e ∈ U, Option ι

/-- Per-equation point lists for the restriction `p`: for each `e ∈ U`, a list of `q` points in
the coordinate space of the retained variables of `e`. -/
abbrev LocalPointAdviceType (inst : ThreeLin ι E) (q : ℕ) (U : Finset E)
    (p : RestrictionType U) :=
  ∀ e : (U : Set E), PointAdvice ι q (keptVars inst (toRestriction U p) e)

/-- The outer verifier's sample for a fixed tuple `U`: a restriction choice together with the
per-equation point lists for it. -/
abbrev LocalPointPayload (inst : ThreeLin ι E) (q : ℕ) (U : Finset E) :=
  Σ p : RestrictionType U, LocalPointAdviceType inst q U p

omit [Module.Finite F2 (Space ι)] in
/-- The law of the payload on a fixed tuple `U`: the restriction with weight
`restrictionWeight inst β U`, then independent uniform point lists for each equation. -/
def localPointPayloadDist
    (inst : ThreeLin ι E) (β : ℝ) (q : ℕ) (U : Finset E)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    Probability.FDist (LocalPointPayload inst q U) where
  p := fun z =>
    Real.toNNReal (restrictionWeight inst β U z.1) *
      (Probability.FDist.pi (fun e : (U : Set E) =>
        Probability.FDist.uniform
          (PointAdvice ι q (keptVars inst (toRestriction U z.1) e)))).p z.2
  mass_one := by
    classical
    apply NNReal.eq
    simp only [NNReal.coe_sum, NNReal.coe_mul]
    calc
      (∑ z : LocalPointPayload inst q U,
          (Real.toNNReal (restrictionWeight inst β U z.1) : ℝ) *
            ((Probability.FDist.pi (fun e : (U : Set E) =>
              Probability.FDist.uniform
                (PointAdvice ι q (keptVars inst (toRestriction U z.1) e)))).p z.2 : ℝ)) =
          ∑ z : LocalPointPayload inst q U,
            restrictionWeight inst β U z.1 *
              ((Probability.FDist.pi (fun e : (U : Set E) =>
                Probability.FDist.uniform
                  (PointAdvice ι q (keptVars inst (toRestriction U z.1) e)))).p z.2 : ℝ) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [Real.coe_toNNReal _ (restrictionWeight_nonneg hβ0 hβ1 U z.1)]
      _ =
          ∑ p : RestrictionType U,
            ∑ xs : LocalPointAdviceType inst q U p,
              restrictionWeight inst β U p *
                ((Probability.FDist.pi (fun e : (U : Set E) =>
                  Probability.FDist.uniform
                    (PointAdvice ι q (keptVars inst (toRestriction U p) e)))).p xs : ℝ) := by
        rw [Fintype.sum_sigma]
      _ = ∑ p : RestrictionType U,
          restrictionWeight inst β U p *
            ∑ xs : LocalPointAdviceType inst q U p,
              ((Probability.FDist.pi (fun e : (U : Set E) =>
                Probability.FDist.uniform
                  (PointAdvice ι q (keptVars inst (toRestriction U p) e)))).p xs : ℝ) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum]
      _ = ∑ p : RestrictionType U, restrictionWeight inst β U p := by
        apply Finset.sum_congr rfl
        intro p _
        have hmass :=
          (Probability.FDist.pi (fun e : (U : Set E) =>
            Probability.FDist.uniform
              (PointAdvice ι q (keptVars inst (toRestriction U p) e)))).mass_one
        have hmassReal :
            (∑ xs : LocalPointAdviceType inst q U p,
              ((Probability.FDist.pi (fun e : (U : Set E) =>
                Probability.FDist.uniform
                  (PointAdvice ι q (keptVars inst (toRestriction U p) e)))).p xs : ℝ)) = 1 := by
          exact_mod_cast hmass
        rw [hmassReal]
        ring
      _ = ∑ p ∈ restrictionFinset inst U, restrictionWeight inst β U p := by
        have hrest : restrictionFinset inst U = Finset.univ := by
          ext p
          simp [restrictionFinset]
        rw [hrest]
      _ = 1 := sum_restrictionWeight inst β U

omit [Module.Finite F2 (Space ι)] in
/-- The probability of an event under `localPointPayloadDist` as a restriction-weighted sum of
product point-list probabilities. -/
theorem localPointPayloadDist_prob
    (inst : ThreeLin ι E) (β : ℝ) (q : ℕ) (U : Finset E)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (P : LocalPointPayload inst q U → Prop) [DecidablePred P] :
    (localPointPayloadDist inst β q U hβ0 hβ1).prob P =
      wexp (restrictionFinset inst U) (restrictionWeight inst β U) (fun p =>
        (Probability.FDist.pi (fun e : (U : Set E) =>
          Probability.FDist.uniform
            (PointAdvice ι q (keptVars inst (toRestriction U p) e)))).prob
          (fun xs => P ⟨p, xs⟩)) := by
  classical
  unfold Probability.FDist.prob Probability.FDist.probNNReal
    localPointPayloadDist DKKMS.wexp
  simp only [NNReal.coe_sum]
  calc
    (∑ z : LocalPointPayload inst q U,
        ((if P z then
          Real.toNNReal (restrictionWeight inst β U z.1) *
            (Probability.FDist.pi (fun e : (U : Set E) =>
              Probability.FDist.uniform
                (PointAdvice ι q (keptVars inst (toRestriction U z.1) e)))).p z.2
        else 0 : NNReal) : ℝ)) =
        ∑ p : RestrictionType U,
          ∑ xs : LocalPointAdviceType inst q U p,
            ((if P ⟨p, xs⟩ then
              Real.toNNReal (restrictionWeight inst β U p) *
                (Probability.FDist.pi (fun e : (U : Set E) =>
                  Probability.FDist.uniform
                    (PointAdvice ι q (keptVars inst (toRestriction U p) e)))).p xs
            else 0 : NNReal) : ℝ) := by
      rw [Fintype.sum_sigma]
    _ = ∑ p : RestrictionType U,
          (Real.toNNReal (restrictionWeight inst β U p) : ℝ) *
            ∑ xs : LocalPointAdviceType inst q U p,
              if P ⟨p, xs⟩ then
                ((Probability.FDist.pi (fun e : (U : Set E) =>
                  Probability.FDist.uniform
                    (PointAdvice ι q (keptVars inst (toRestriction U p) e)))).p xs : ℝ)
              else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro xs _
      by_cases hP : P ⟨p, xs⟩ <;> simp [hP]
    _ = ∑ p : RestrictionType U,
          restrictionWeight inst β U p *
            ∑ xs : LocalPointAdviceType inst q U p,
              if P ⟨p, xs⟩ then
                ((Probability.FDist.pi (fun e : (U : Set E) =>
                  Probability.FDist.uniform
                    (PointAdvice ι q (keptVars inst (toRestriction U p) e)))).p xs : ℝ)
              else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Real.coe_toNNReal _ (restrictionWeight_nonneg hβ0 hβ1 U p)]
    _ = ∑ p ∈ restrictionFinset inst U,
          restrictionWeight inst β U p *
            (∑ xs : LocalPointAdviceType inst q U p,
              ((if P ⟨p, xs⟩ then
                (Probability.FDist.pi (fun e : (U : Set E) =>
                  Probability.FDist.uniform
                    (PointAdvice ι q (keptVars inst (toRestriction U p) e)))).p xs
              else 0 : NNReal) : ℝ)) := by
      have hrest : restrictionFinset inst U = Finset.univ := by
        ext p
        simp [restrictionFinset]
      rw [hrest]
      apply Finset.sum_congr rfl
      intro p _
      congr 1
      apply Finset.sum_congr rfl
      intro xs _
      by_cases hP : P ⟨p, xs⟩ <;> simp [hP]

open Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- On a legitimate tuple, the restriction-weighted point-list average of an indicator is the
probability of the corresponding event under `localPointPayloadDist`. -/
theorem restrictionWeightedAdviceAvg_eq_localPointPayloadDist_prob
    {inst : ThreeLin ι E} {β : ℝ} {q k : ℕ} {U : Finset E}
    (hU : U ∈ legitTuples inst k) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (P : Finset E → Finset ι → Advice ι q → Prop) :
    wexp (restrictionFinset inst U) (restrictionWeight inst β U) (fun p =>
      let V := pointVariables inst U p
      adviceAvg q V (fun x =>
        if P U V (liftAdvice x) then (1 : ℝ) else 0)) =
      (localPointPayloadDist inst β q U hβ0 hβ1).prob (fun z =>
        if hweight : restrictionWeight inst β U z.1 = 0 then False else
          let hvalid : inst.ValidRestriction U (toRestriction U z.1) :=
            validRestriction_of_restrictionWeight_ne_zero hweight
          let V := pointVariables inst U z.1
          P U V (liftAdvice (gluePointAdvice
            (W := fun e => keptVars inst (toRestriction U z.1) e)
            (keptVars_pairwiseDisjoint
              (legit_of_mem_legitTuples hU) hvalid) z.2))) := by
  classical
  rw [localPointPayloadDist_prob inst β q U hβ0 hβ1]
  have hmix := restrictionWeightedAdviceAvg_indicator_eq_wexp_pi_uniform_prob
    (β := β) hU P
  rw [hmix]
  apply wexp_congr_of_ne_zero _ _ _
  intro p _ hweight
  simp only [dite_eq_right hweight]

omit [Fintype ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- Under iid uniform equations conditioned on a legitimate image, each ordered tuple with
legitimate image has mass `1 / (k! * |legitTuples inst k|)`, and the others have mass `0`. -/
theorem conditioned_iid_uniform_legitImage_apply
    [Nonempty E] {inst : ThreeLin ι E} {k : ℕ}
    (hlegit : (legitTuples inst k).Nonempty) (es : Fin k → E) :
    (((Probability.FDist.iid (Probability.FDist.uniform E) k).cond
        (fun xs => Finset.univ.image xs ∈ legitTuples inst k)
        (iid_uniform_legitImage_probNNReal_ne_zero_of_nonempty
          (inst := inst) (k := k) hlegit)).p es : ℝ) =
      if Finset.univ.image es ∈ legitTuples inst k then
        ((legitTuples inst k).card : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹
      else 0 := by
  classical
  let S : Finset (Finset E) := legitTuples inst k
  let μ := Probability.FDist.iid (Probability.FDist.uniform E) k
  let L : (Fin k → E) → Prop := fun xs => Finset.univ.image xs ∈ S
  have hS : S.Nonempty := by
    simpa [S] using hlegit
  have hcard : ∀ U ∈ S, U.card = k := by
    intro U hU
    exact card_of_mem_legitTuples hU
  have hL : μ.probNNReal L ≠ 0 := by
    simpa [μ, L, S] using
      (iid_uniform_legitImage_probNNReal_ne_zero_of_nonempty
        (inst := inst) (k := k) hlegit)
  have hdenCard := orderedImageEvent_card_eq_filter_card_mul_factorial
    (S := S) hcard (fun _ => True)
  have hdenCard' :
      (Finset.univ.filter (fun xs : Fin k → E => L xs)).card =
        S.card * k.factorial := by
    simpa [L] using hdenCard
  have hdenProb := iid_uniform_prob_eq_card_mul_mass (E := E) (k := k) L
  let c : ℝ := (((Fintype.card E : NNReal)⁻¹) ^ k : ℝ)
  have hc : c ≠ 0 := by
    dsimp [c]
    positivity
  have hden : μ.prob L = (S.card : ℝ) * (k.factorial : ℝ) * c := by
    rw [hdenProb, hdenCard']
    push_cast
    rfl
  have hdenNN : (μ.probNNReal L : ℝ) = (S.card : ℝ) * (k.factorial : ℝ) * c := by
    exact hden
  have hpoint : ∀ xs : Fin k → E, (μ.p xs : ℝ) = c := by
    intro xs
    dsimp [μ, c]
    rw [Probability.FDist.iid_apply_pointwise]
    simp [Probability.FDist.uniform_apply]
  have hlocal :
      ((μ.cond L hL).p es : ℝ) =
        if L es then (S.card : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ else 0 := by
    by_cases hEs : L es
    · rw [Probability.FDist.cond_apply_of_mem μ L hL hEs]
      rw [NNReal.coe_div, hpoint es, hdenNN]
      simp only [hEs, ite_true]
      have hS0 : S.card ≠ 0 := Finset.card_ne_zero.mpr hS
      have hfact : (k.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hS0, hfact, hc]
    · rw [Probability.FDist.cond_apply_of_not_mem μ L hL hEs]
      simp [hEs]
  simpa [μ, L, S] using hlocal

/-- An ordered outer sample: an ordered tuple of `k` equations together with a payload on its
image. -/
abbrev OrderedPointSample (inst : ThreeLin ι E) (q k : ℕ) :=
  Σ es : Fin k → E, LocalPointPayload inst q (Finset.univ.image es)

open Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- The outer sample law: `k` iid uniform equations conditioned on a legitimate image, followed
by the payload law `localPointPayloadDist` on that image. -/
def orderedPointSampleDist
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hlegit : (legitTuples inst k).Nonempty) :
    Probability.FDist (OrderedPointSample inst q k) := by
  let μ := Probability.FDist.iid (Probability.FDist.uniform E) k
  let L : (Fin k → E) → Prop := fun es =>
    Finset.univ.image es ∈ legitTuples inst k
  let hL : μ.probNNReal L ≠ 0 := by
    simpa [μ, L] using
      (iid_uniform_legitImage_probNNReal_ne_zero_of_nonempty
        (inst := inst) (k := k) hlegit)
  exact (μ.cond L hL).bind (fun es =>
    (localPointPayloadDist inst β q (Finset.univ.image es) hβ0 hβ1).map
      (fun z => (⟨es, z⟩ : OrderedPointSample inst q k)))

open Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- The probability of an event under `orderedPointSampleDist` as a normalized sum over ordered
tuples with legitimate image. -/
theorem orderedPointSampleDist_prob
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hlegit : (legitTuples inst k).Nonempty)
    (P : OrderedPointSample inst q k → Prop) [DecidablePred P] :
    (orderedPointSampleDist inst β q k hβ0 hβ1 hlegit).prob P =
      ((legitTuples inst k).card : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ *
        ∑ es : Fin k → E,
          if Finset.univ.image es ∈ legitTuples inst k then
            (localPointPayloadDist inst β q (Finset.univ.image es) hβ0 hβ1).prob
              (fun z => P ⟨es, z⟩)
          else 0 := by
  let S : Finset (Finset E) := legitTuples inst k
  let μ := Probability.FDist.iid (Probability.FDist.uniform E) k
  let L : (Fin k → E) → Prop := fun es => Finset.univ.image es ∈ S
  have hL : μ.probNNReal L ≠ 0 := by
    simpa [μ, L, S] using
      (iid_uniform_legitImage_probNNReal_ne_zero_of_nonempty
        (inst := inst) (k := k) hlegit)
  let κ : (Fin k → E) → Probability.FDist (OrderedPointSample inst q k) :=
    fun es =>
      (localPointPayloadDist inst β q (Finset.univ.image es) hβ0 hβ1).map
        (fun z => (⟨es, z⟩ : OrderedPointSample inst q k))
  have hκ (es : Fin k → E) :
      (κ es).prob P =
        (localPointPayloadDist inst β q (Finset.univ.image es) hβ0 hβ1).prob
          (fun z => P ⟨es, z⟩) := by
    dsimp [κ]
    rw [Probability.FDist.prob_map_preimage]
  have hpoint (es : Fin k → E) :
      ((μ.cond L hL).p es : ℝ) =
        if L es then (S.card : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ else 0 := by
    simpa [μ, L, S] using
      (conditioned_iid_uniform_legitImage_apply
        (inst := inst) (k := k) hlegit es)
  change ((μ.cond L hL).bind κ).prob P = _
  rw [Probability.FDist.prob_bind]
  calc
    (∑ es : Fin k → E, ((μ.cond L hL).p es : ℝ) * (κ es).prob P) =
        ∑ es : Fin k → E,
          ((μ.cond L hL).p es : ℝ) *
            (localPointPayloadDist inst β q (Finset.univ.image es) hβ0 hβ1).prob
              (fun z => P ⟨es, z⟩) := by
      apply Finset.sum_congr rfl
      intro es _
      rw [hκ es]
    _ = ∑ es : Fin k → E,
          (if L es then (S.card : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ else 0) *
            (localPointPayloadDist inst β q (Finset.univ.image es) hβ0 hβ1).prob
              (fun z => P ⟨es, z⟩) := by
      apply Finset.sum_congr rfl
      intro es _
      rw [hpoint es]
    _ = (S.card : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ *
          ∑ es : Fin k → E,
            if L es then
              (localPointPayloadDist inst β q (Finset.univ.image es) hβ0 hβ1).prob
                (fun z => P ⟨es, z⟩)
            else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro es _
      by_cases hEs : L es <;> simp [hEs]

open Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- The outer sample law without the legitimacy conditioning: `k` iid uniform equations followed
by the payload law on their image. -/
def unconditionedOrderedPointSampleDist
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    Probability.FDist (OrderedPointSample inst q k) := by
  let μ := Probability.FDist.iid (Probability.FDist.uniform E) k
  exact μ.bind (fun es =>
    (localPointPayloadDist inst β q (Finset.univ.image es) hβ0 hβ1).map
      (fun z => (⟨es, z⟩ : OrderedPointSample inst q k)))

open Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- An event under the conditioned sample `orderedPointSampleDist` has probability at most its
probability under `unconditionedOrderedPointSampleDist` divided by the probability that the
image is legitimate. -/
theorem orderedPointSampleDist_prob_le_unconditioned_div_legit
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hlegit : (legitTuples inst k).Nonempty)
    (P : OrderedPointSample inst q k → Prop) [DecidablePred P] :
    (orderedPointSampleDist inst β q k hβ0 hβ1 hlegit).prob P ≤
      (unconditionedOrderedPointSampleDist inst β q k hβ0 hβ1).prob P /
        (Probability.FDist.iid (Probability.FDist.uniform E) k).prob
          (fun es => Finset.univ.image es ∈ legitTuples inst k) := by
  let μ := Probability.FDist.iid (Probability.FDist.uniform E) k
  let L : (Fin k → E) → Prop := fun es =>
    Finset.univ.image es ∈ legitTuples inst k
  let κ : (Fin k → E) → Probability.FDist (OrderedPointSample inst q k) :=
    fun es =>
      (localPointPayloadDist inst β q (Finset.univ.image es) hβ0 hβ1).map
        (fun z => (⟨es, z⟩ : OrderedPointSample inst q k))
  have hL : μ.probNNReal L ≠ 0 := by
    simpa [μ, L] using
      (iid_uniform_legitImage_probNNReal_ne_zero_of_nonempty
        (inst := inst) (k := k) hlegit)
  have hLpos : 0 < μ.prob L := by
    unfold Probability.FDist.prob
    exact_mod_cast (pos_iff_ne_zero.mpr hL)
  have hpoint (es : Fin k → E) :
      ((μ.cond L hL).p es : ℝ) =
        if L es then (μ.p es : ℝ) / μ.prob L else 0 := by
    by_cases hes : L es
    · rw [Probability.FDist.cond_apply_of_mem μ L hL hes]
      simp [Probability.FDist.prob, hes]
    · rw [Probability.FDist.cond_apply_of_not_mem μ L hL hes]
      simp [hes]
  have hcond :
      ((μ.cond L hL).bind κ).prob P =
        (∑ es : Fin k → E,
          if L es then (μ.p es : ℝ) * (κ es).prob P else 0) / μ.prob L := by
    rw [Probability.FDist.prob_bind]
    calc
      (∑ es : Fin k → E, ((μ.cond L hL).p es : ℝ) * (κ es).prob P) =
          ∑ es : Fin k → E,
            (if L es then (μ.p es : ℝ) / μ.prob L else 0) * (κ es).prob P := by
        apply Finset.sum_congr rfl
        intro es _
        rw [hpoint es]
      _ = ∑ es : Fin k → E,
            (if L es then (μ.p es : ℝ) * (κ es).prob P / μ.prob L else 0) := by
        apply Finset.sum_congr rfl
        intro es _
        by_cases hes : L es
        · simp only [ite_eq_left hes]
          ring
        · simp [hes]
      _ = (∑ es : Fin k → E,
            if L es then (μ.p es : ℝ) * (κ es).prob P else 0) / μ.prob L := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro es _
        by_cases hes : L es <;> simp [hes]
  have hnum :
      (∑ es : Fin k → E,
        if L es then (μ.p es : ℝ) * (κ es).prob P else 0) ≤
        ∑ es : Fin k → E, (μ.p es : ℝ) * (κ es).prob P := by
    refine Finset.sum_le_sum ?_
    intro es _
    by_cases hes : L es
    · simp [hes]
    · rw [ite_eq_right hes]
      exact mul_nonneg (NNReal.coe_nonneg _) ((κ es).prob_nonneg P)
  change ((μ.cond L hL).bind κ).prob P ≤ (μ.bind κ).prob P / μ.prob L
  rw [hcond, Probability.FDist.prob_bind]
  exact div_le_div_of_nonneg_right hnum (le_of_lt hLpos)

open Boolean
omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- `pointsExp` of an indicator is the probability of the corresponding event under
`orderedPointSampleDist`. -/
theorem pointsExp_indicator_eq_orderedPointSampleDist_prob
    [Nonempty E] {inst : ThreeLin ι E} {β : ℝ} {q k : ℕ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hlegit : (legitTuples inst k).Nonempty)
    (P : Finset E → Finset ι → Advice ι q → Prop) :
    pointsExp inst β q k (fun U V a => if P U V a then (1 : ℝ) else 0) =
      (orderedPointSampleDist inst β q k hβ0 hβ1 hlegit).prob (fun z =>
        if hU : Finset.univ.image z.1 ∈ legitTuples inst k then
          if hweight :
              restrictionWeight inst β (Finset.univ.image z.1) z.2.1 = 0 then False else
            let hvalid : inst.ValidRestriction
                (Finset.univ.image z.1) (toRestriction (Finset.univ.image z.1) z.2.1) :=
              validRestriction_of_restrictionWeight_ne_zero hweight
            let V := pointVariables inst (Finset.univ.image z.1) z.2.1
            P (Finset.univ.image z.1) V (liftAdvice (gluePointAdvice
              (W := fun e => keptVars inst
                (toRestriction (Finset.univ.image z.1) z.2.1) e)
              (keptVars_pairwiseDisjoint (legit_of_mem_legitTuples hU) hvalid) z.2.2))
        else False) := by
  let Q : OrderedPointSample inst q k → Prop := fun z =>
    if hU : Finset.univ.image z.1 ∈ legitTuples inst k then
      if hweight :
          restrictionWeight inst β (Finset.univ.image z.1) z.2.1 = 0 then False else
        let hvalid : inst.ValidRestriction
            (Finset.univ.image z.1) (toRestriction (Finset.univ.image z.1) z.2.1) :=
          validRestriction_of_restrictionWeight_ne_zero hweight
        let V := pointVariables inst (Finset.univ.image z.1) z.2.1
        P (Finset.univ.image z.1) V (liftAdvice (gluePointAdvice
          (W := fun e => keptVars inst
            (toRestriction (Finset.univ.image z.1) z.2.1) e)
          (keptVars_pairwiseDisjoint (legit_of_mem_legitTuples hU) hvalid) z.2.2))
    else False
  change pointsExp inst β q k (fun U V a => if P U V a then (1 : ℝ) else 0) =
    (orderedPointSampleDist inst β q k hβ0 hβ1 hlegit).prob Q
  calc
    pointsExp inst β q k (fun U V a => if P U V a then (1 : ℝ) else 0) =
        ((legitTuples inst k).card : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ *
          ∑ es ∈ Finset.univ.filter (fun es : Fin k → E =>
            Finset.univ.image es ∈ legitTuples inst k),
            wexp (restrictionFinset inst (Finset.univ.image es))
              (restrictionWeight inst β (Finset.univ.image es)) (fun p =>
                let V := pointVariables inst (Finset.univ.image es) p
                adviceAvg q V (fun x =>
                  if P (Finset.univ.image es) V (liftAdvice x) then (1 : ℝ) else 0)) :=
      pointsExp_eq_orderedImage_avg (inst := inst) (β := β) (q := q) (k := k)
        (fun U V a => if P U V a then (1 : ℝ) else 0)
    _ = ((legitTuples inst k).card : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ *
          ∑ es : Fin k → E,
            if Finset.univ.image es ∈ legitTuples inst k then
              wexp (restrictionFinset inst (Finset.univ.image es))
                (restrictionWeight inst β (Finset.univ.image es)) (fun p =>
                  let V := pointVariables inst (Finset.univ.image es) p
                  adviceAvg q V (fun x =>
                    if P (Finset.univ.image es) V (liftAdvice x) then (1 : ℝ) else 0))
            else 0 := by
      rw [Finset.sum_filter]
    _ = ((legitTuples inst k).card : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ *
          ∑ es : Fin k → E,
            if Finset.univ.image es ∈ legitTuples inst k then
              (localPointPayloadDist inst β q (Finset.univ.image es) hβ0 hβ1).prob
                (fun z => Q ⟨es, z⟩)
            else 0 := by
      apply congrArg (fun z : ℝ =>
        ((legitTuples inst k).card : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ * z)
      apply Finset.sum_congr rfl
      intro es _
      by_cases hU : Finset.univ.image es ∈ legitTuples inst k
      · simp only [ite_eq_left hU]
        simpa only [Q, dite_eq_left hU] using
          (restrictionWeightedAdviceAvg_eq_localPointPayloadDist_prob
            (inst := inst) (β := β) (q := q) (k := k)
            (U := Finset.univ.image es) hU hβ0 hβ1 P)
      · simp [hU]
    _ = (orderedPointSampleDist inst β q k hβ0 hβ1 hlegit).prob Q := by
      symm
      exact orderedPointSampleDist_prob inst β q k hβ0 hβ1 hlegit Q

omit [Module.Finite F2 (Space ι)] in
open Classical in
/-- The value `pointsValue` of a strategy pair is its acceptance probability under the ordered
sample `orderedPointSampleDist`. -/
theorem pointsValue_eq_orderedPointSampleDist_prob
    [Nonempty E] {inst : ThreeLin ι E} {β : ℝ} {q k : ℕ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hlegit : (legitTuples inst k).Nonempty)
    (s₁ : Finset E → Advice ι q → Space ι)
    (s₂ : Finset ι → Advice ι q → Space ι) :
    pointsValue inst β q k s₁ s₂ =
      (orderedPointSampleDist inst β q k hβ0 hβ1 hlegit).prob (fun z =>
        if hU : Finset.univ.image z.1 ∈ legitTuples inst k then
          if hweight :
              restrictionWeight inst β (Finset.univ.image z.1) z.2.1 = 0 then False else
            let hvalid : inst.ValidRestriction
                (Finset.univ.image z.1) (toRestriction (Finset.univ.image z.1) z.2.1) :=
              validRestriction_of_restrictionWeight_ne_zero hweight
            let V := pointVariables inst (Finset.univ.image z.1) z.2.1
            pointsAccepts inst (Finset.univ.image z.1) V
              (s₁ (Finset.univ.image z.1) (liftAdvice (gluePointAdvice
                (W := fun e => keptVars inst
                  (toRestriction (Finset.univ.image z.1) z.2.1) e)
                (keptVars_pairwiseDisjoint (legit_of_mem_legitTuples hU) hvalid) z.2.2)))
              (s₂ V (liftAdvice (gluePointAdvice
                (W := fun e => keptVars inst
                  (toRestriction (Finset.univ.image z.1) z.2.1) e)
                (keptVars_pairwiseDisjoint (legit_of_mem_legitTuples hU) hvalid) z.2.2)))
        else False) := by
  simpa [pointsValue] using
    (pointsExp_indicator_eq_orderedPointSampleDist_prob
      (inst := inst) (β := β) (q := q) (k := k) hβ0 hβ1 hlegit
      (fun U V a => pointsAccepts inst U V (s₁ U a) (s₂ V a)))


end OuterPoints
end UniqueGames.KMS
