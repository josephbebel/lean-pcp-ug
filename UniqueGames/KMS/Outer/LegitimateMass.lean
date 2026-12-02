import UniqueGames.KMS.Outer.Repetition
import UniqueGames.KMS.Outer.Soundness
import UniqueGames.KMS.Outer.ValueComparison

/-!
# Mass of the legitimate ordered equation tuples

The Khot–Minzer–Safra (KMS) outer game samples a legitimate tuple of `k` equations; the paper
discards the non-legitimate tuples using the regularity of the 3Lin instance. This file makes that
estimate explicit: for a regular instance with `241 * k ≤ |E|`, the image of `k` independent
uniform equations is legitimate with probability at least `1 - 241 * k * (k - 1) / (2 * |E|)`
(`iid_uniform_legitImage_prob_ge_of_regular`). Combined with the comparison between the
conditioned points game and the unconditioned repeated one-coordinate game, and with Rao's
parallel repetition theorem for projection games, this bounds the value `pointsValue` of the
points game.
-/

noncomputable section

namespace UniqueGames.KMS
namespace OuterPoints

open scoped BigOperators

open ConstantRegime
open DKKMS
open DKKMS.ThreeLin
open Probability

universe u v

variable {ι : Type u} {E : Type v} [DecidableEq ι] [Fintype ι] [DecidableEq E]
  [Fintype E] [Fintype (Space ι)]

omit [DecidableEq ι] [Fintype ι] [Fintype E] [Fintype (Space ι)] in
theorem image_finSnoc_eq_insert {n : ℕ} (es : Fin n → E) (e : E) :
    Finset.univ.image (FDist.finSnoc es e) = insert e (Finset.univ.image es) := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨i, -, hix⟩
    by_cases hi : i = Fin.last n
    · subst i
      exact Finset.mem_insert.2 (Or.inl (by simpa [FDist.finSnoc, Fin.last] using hix.symm))
    · have hiVal : i.val < n := by
        by_contra hnot
        have hval : i.val = n := by omega
        apply hi
        exact Fin.ext hval
      let j : Fin n := ⟨i.val, hiVal⟩
      have hj : j.castSucc = i := by
        apply Fin.ext
        rfl
      rw [← hj] at hix
      exact Finset.mem_insert.2 (Or.inr (Finset.mem_image.2 ⟨j, Finset.mem_univ _, by
        simpa [FDist.finSnoc] using hix⟩))
  · intro hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_image.2 ⟨Fin.last n, Finset.mem_univ _, by
        simp [FDist.finSnoc, Fin.last]⟩
    · rcases Finset.mem_image.mp hx with ⟨j, -, hj⟩
      exact Finset.mem_image.2 ⟨j.castSucc, Finset.mem_univ _, by
        simpa [FDist.finSnoc] using hj⟩

open Probability
omit [Fintype ι] [Fintype (Space ι)] in
open Classical in
theorem card_legitOrderedImage_succ_lower_bound
    {inst : ThreeLin ι E} (hreg : inst.IsRegular) (n : ℕ) :
    let previous : Finset (Fin n → E) := Finset.univ.filter fun es =>
      Finset.univ.image es ∈ legitTuples inst n
    let next : Finset (Fin (n + 1) → E) := Finset.univ.filter fun es =>
      Finset.univ.image es ∈ legitTuples inst (n + 1)
    previous.card * (Fintype.card E - 241 * n) ≤ next.card := by
  dsimp
  let previous : Finset (Fin n → E) := Finset.univ.filter fun es =>
    Finset.univ.image es ∈ legitTuples inst n
  let next : Finset (Fin (n + 1) → E) := Finset.univ.filter fun es =>
    Finset.univ.image es ∈ legitTuples inst (n + 1)
  let extensions : (Fin n → E) → Finset E := fun es =>
    inst.extSet (n + 1) (Finset.univ.image es)
  let pairs := previous.sigma extensions
  have hprevious_mem : ∀ es ∈ previous,
      Finset.univ.image es ∈ legitTuples inst n := by
    intro es hes
    exact (Finset.mem_filter.1 hes).2
  have hextension_lower : ∀ es ∈ previous,
      Fintype.card E - 241 * n ≤ (extensions es).card := by
    intro es hes
    have hU := hprevious_mem es hes
    have hcard : (Finset.univ.image es).card + 1 = n + 1 := by
      rw [card_of_mem_legitTuples hU]
    have hcount := card_notExtends_le (inst := inst) hreg
      (legit_of_mem_legitTuples hU) (legitB_of_mem_legitTuples hU) hcard
    dsimp [extensions]
    omega
  have hpair_card :
      previous.card * (Fintype.card E - 241 * n) ≤ pairs.card := by
    calc
      previous.card * (Fintype.card E - 241 * n) =
          ∑ _es ∈ previous, (Fintype.card E - 241 * n) := by
            simp
      _ ≤ ∑ es ∈ previous, (extensions es).card :=
        Finset.sum_le_sum fun es hes => hextension_lower es hes
      _ = pairs.card := by rw [Finset.card_sigma]
  have hmaps : Set.MapsTo
      (fun z : (Σ es : Fin n → E, E) => FDist.finSnoc z.1 z.2)
      (↑pairs : Set (Σ es : Fin n → E, E))
      (↑next : Set (Fin (n + 1) → E)) := by
    intro z hz
    have hz' := Finset.mem_sigma.1 hz
    have hU := hprevious_mem z.1 hz'.1
    have hext := mem_extSet.1 hz'.2
    apply Finset.mem_filter.2
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [image_finSnoc_eq_insert]
    exact hext
  have hinj : (↑pairs : Set (Σ es : Fin n → E, E)).InjOn
      (fun z : (Σ es : Fin n → E, E) => FDist.finSnoc z.1 z.2) := by
    intro a ha b hb hab
    apply Sigma.ext
    · funext i
      simpa [FDist.finSnoc] using congrFun hab i.castSucc
    · exact heq_of_eq (by simpa [FDist.finSnoc, Fin.last] using congrFun hab (Fin.last n))
  have hmap : pairs.card ≤ next.card :=
    Finset.card_le_card_of_injOn _ hmaps hinj
  exact hpair_card.trans hmap

open Probability
omit [Fintype ι] [Fintype (Space ι)] in
open Classical in
/-- For a regular instance with `241 * k ≤ |E|`, `k` independent uniform equations form a
legitimate tuple with probability at least `1 - 241 * k * (k - 1) / (2 * |E|)`. -/
theorem iid_uniform_legitImage_prob_ge_of_regular
    [Nonempty E] {inst : ThreeLin ι E} {k : ℕ}
    (hreg : inst.IsRegular)
    (hsmall : (241 : ℝ) * (k : ℝ) ≤ (Fintype.card E : ℝ)) :
    1 - (241 : ℝ) * (k : ℝ) * ((k - 1 : ℕ) : ℝ) /
          (2 * (Fintype.card E : ℝ)) ≤
      (FDist.iid (FDist.uniform E) k).prob
        (fun es => Finset.univ.image es ∈ legitTuples inst k) := by
  let N : ℝ := Fintype.card E
  let L : ∀ n : ℕ, Finset (Fin n → E) := fun n => Finset.univ.filter fun es =>
    Finset.univ.image es ∈ legitTuples inst n
  have hNpos : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card E)
  have hrec : ∀ n : ℕ,
      (L n).card * (Fintype.card E - 241 * n) ≤ (L (n + 1)).card := by
    intro n
    simpa [L] using card_legitOrderedImage_succ_lower_bound hreg n
  have hempty : (∅ : Finset E) ∈ legitTuples inst 0 := by
    apply mem_legitTuples.2
    exact ⟨by simp, by simp [Legit], by simp [LegitB]⟩
  have hLzero : L 0 = Finset.univ := by
    ext es
    constructor
    · intro
      exact Finset.mem_univ _
    · intro
      apply Finset.mem_filter.2
      refine ⟨Finset.mem_univ _, ?_⟩
      have himage : Finset.univ.image es = (∅ : Finset E) := by simp
      rw [himage]
      exact hempty
  have hbound : ∀ n : ℕ,
      (241 : ℝ) * (n : ℝ) ≤ N →
        N ^ n *
            (1 - (241 : ℝ) * (n : ℝ) * ((n - 1 : ℕ) : ℝ) / (2 * N)) ≤
          (L n).card := by
    intro n
    induction n with
    | zero =>
        intro
        simp [hLzero]
    | succ n ih =>
        intro hsmall'
        have hsmall_prev : (241 : ℝ) * (n : ℝ) ≤ N := by
          have hsucc : (241 : ℝ) * ((n : ℝ) + 1) ≤ N := by
            simpa [Nat.cast_succ] using hsmall'
          linarith
        have hprev := ih hsmall_prev
        have hsmallNat : 241 * n ≤ Fintype.card E := by
          exact_mod_cast (show (241 : ℝ) * (n : ℝ) ≤
            (Fintype.card E : ℝ) by simpa [N] using hsmall_prev)
        have hrecNat := hrec n
        have hrecReal :
            (L n).card * (N - (241 : ℝ) * (n : ℝ)) ≤ (L (n + 1)).card := by
          have hrecReal' :
              ((L n).card : ℝ) *
                  ((Fintype.card E - 241 * n : ℕ) : ℝ) ≤
                (L (n + 1)).card := by
            exact_mod_cast hrecNat
          have hsub :
              ((Fintype.card E - 241 * n : ℕ) : ℝ) =
                N - (241 : ℝ) * (n : ℝ) := by
            rw [Nat.cast_sub hsmallNat]
            norm_num [N]
          rw [hsub] at hrecReal'
          exact hrecReal'
        have hfactor : 0 ≤ N - (241 : ℝ) * (n : ℝ) := by
          linarith
        have hmul := mul_le_mul_of_nonneg_right hprev hfactor
        have hsum :
            (241 : ℝ) * (n : ℝ) * ((n - 1 : ℕ) : ℝ) / (2 * N) +
                (241 : ℝ) * (n : ℝ) / N =
                (241 : ℝ) * ((n + 1 : ℕ) : ℝ) *
                (((n + 1 : ℕ) - 1 : ℕ) : ℝ) / (2 * N) := by
          by_cases hn : n = 0
          · simp [hn]
          · have hpred : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
              have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
              rw [Nat.cast_sub hn1]
              norm_num
            rw [hpred]
            norm_num [Nat.cast_add, Nat.cast_one]
            field_simp [ne_of_gt hNpos]
            ring
        have ha : 0 ≤
            (241 : ℝ) * (n : ℝ) * ((n - 1 : ℕ) : ℝ) / (2 * N) := by
          positivity
        have hb : 0 ≤ (241 : ℝ) * (n : ℝ) / N := by
          positivity
        have hprod :
            1 - (241 : ℝ) * (n : ℝ) * ((n - 1 : ℕ) : ℝ) / (2 * N) -
                (241 : ℝ) * (n : ℝ) / N ≤
              (1 - (241 : ℝ) * (n : ℝ) * ((n - 1 : ℕ) : ℝ) / (2 * N)) *
                (1 - (241 : ℝ) * (n : ℝ) / N) := by
          nlinarith [mul_nonneg ha hb]
        have hprod' :
            1 - (241 : ℝ) * ((n + 1 : ℕ) : ℝ) *
                (((n + 1 : ℕ) - 1 : ℕ) : ℝ) / (2 * N) ≤
              (1 - (241 : ℝ) * (n : ℝ) * ((n - 1 : ℕ) : ℝ) / (2 * N)) *
                (1 - (241 : ℝ) * (n : ℝ) / N) := by
          linarith [hprod, hsum]
        have hscaled := mul_le_mul_of_nonneg_left hprod'
          (by positivity : 0 ≤ N ^ (n + 1))
        have hfactor_eq :
            N ^ (n + 1) *
                ((1 - (241 : ℝ) * (n : ℝ) * ((n - 1 : ℕ) : ℝ) / (2 * N)) *
                  (1 - (241 : ℝ) * (n : ℝ) / N)) =
              (N ^ n *
                  (1 - (241 : ℝ) * (n : ℝ) * ((n - 1 : ℕ) : ℝ) / (2 * N))) *
                (N - (241 : ℝ) * (n : ℝ)) := by
          rw [pow_succ]
          field_simp [ne_of_gt hNpos]
        calc
          N ^ (n + 1) *
                (1 - (241 : ℝ) * ((n + 1 : ℕ) : ℝ) *
                  (((n + 1 : ℕ) - 1 : ℕ) : ℝ) / (2 * N))
              ≤ N ^ (n + 1) *
                ((1 - (241 : ℝ) * (n : ℝ) * ((n - 1 : ℕ) : ℝ) / (2 * N)) *
                  (1 - (241 : ℝ) * (n : ℝ) / N)) := hscaled
          _ = (N ^ n *
                (1 - (241 : ℝ) * (n : ℝ) * ((n - 1 : ℕ) : ℝ) / (2 * N))) *
              (N - (241 : ℝ) * (n : ℝ)) := hfactor_eq
          _ ≤ (L n).card * (N - (241 : ℝ) * (n : ℝ)) := hmul
          _ ≤ (L (n + 1)).card := hrecReal
  have hboundk := hbound k hsmall
  let c : ℝ := (((Fintype.card E : NNReal)⁻¹) ^ k : ℝ)
  have hprob := iid_uniform_prob_eq_card_mul_mass (E := E) (k := k)
    (fun es : Fin k → E => Finset.univ.image es ∈ legitTuples inst k)
  have hprob' :
      (FDist.iid (FDist.uniform E) k).prob
          (fun es => Finset.univ.image es ∈ legitTuples inst k) =
        (L k).card * c := by
    simpa [L, c] using hprob
  have hpow :
      N ^ k *
          (1 - (241 : ℝ) * (k : ℝ) * ((k - 1 : ℕ) : ℝ) / (2 * N)) *
          (N⁻¹) ^ k =
        1 - (241 : ℝ) * (k : ℝ) * ((k - 1 : ℕ) : ℝ) / (2 * N) := by
    calc
      N ^ k *
          (1 - (241 : ℝ) * (k : ℝ) * ((k - 1 : ℕ) : ℝ) / (2 * N)) *
          (N⁻¹) ^ k =
        (N ^ k * (N⁻¹) ^ k) *
          (1 - (241 : ℝ) * (k : ℝ) * ((k - 1 : ℕ) : ℝ) / (2 * N)) := by ring
      _ = 1 - (241 : ℝ) * (k : ℝ) * ((k - 1 : ℕ) : ℝ) / (2 * N) := by
        rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt hNpos), one_pow, one_mul]
  have hmul := mul_le_mul_of_nonneg_right hboundk (by positivity : 0 ≤ (N⁻¹) ^ k)
  rw [hprob']
  have hc : c = (N⁻¹) ^ k := by
    simp [c, N]
  rw [hc]
  calc
    1 - (241 : ℝ) * (k : ℝ) * ((k - 1 : ℕ) : ℝ) / (2 * N) =
        N ^ k *
          (1 - (241 : ℝ) * (k : ℝ) * ((k - 1 : ℕ) : ℝ) / (2 * N)) *
          (N⁻¹) ^ k := hpow.symm
    _ ≤ (L k).card * (N⁻¹) ^ k := hmul

open Games.Rao Probability
open Classical in
/-- If the one-coordinate game `pointBaseGame` has value at most `1 - ε`, then for a regular
instance every strategy pair wins the `k`-equation points game with probability at most
`(exp (-(α * ε ^ 2 / 2) * k) + η) / (1 - η)`, where `α = raoTheorem4RealAlpha` is the constant of
Rao's parallel repetition theorem and `η = 241 * k * (k - 1) / (2 * |E|)` bounds the
non-legitimate mass. -/
theorem pointsValue_le_repeatedGame_exp_conditioned_of_regular
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hlegit : (legitTuples inst k).Nonempty) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hval : (pointBaseGame inst β q hβ0 hβ1).value ≤ 1 - ε)
    (hreg : inst.IsRegular)
    (hsmall : (241 : ℝ) * (k : ℝ) ≤ (Fintype.card E : ℝ))
    (hloss : (241 : ℝ) * (k : ℝ) * ((k - 1 : ℕ) : ℝ) /
        (2 * (Fintype.card E : ℝ)) < 1)
    (s₁ : Finset E → Advice ι q → Space ι)
    (s₂ : Finset ι → Advice ι q → Space ι) :
    pointsValue inst β q k s₁ s₂ ≤
      (Real.exp (-(raoTheorem4RealAlpha * ε ^ 2 / 2) * k) +
        (241 : ℝ) * (k : ℝ) * ((k - 1 : ℕ) : ℝ) /
          (2 * (Fintype.card E : ℝ))) /
        (1 - (241 : ℝ) * (k : ℝ) * ((k - 1 : ℕ) : ℝ) /
          (2 * (Fintype.card E : ℝ))) := by
  let μ : FDist (Fin k → E) := FDist.iid (FDist.uniform E) k
  let L : (Fin k → E) → Prop := fun es =>
    Finset.univ.image es ∈ legitTuples inst k
  let η : ℝ := (241 : ℝ) * (k : ℝ) * ((k - 1 : ℕ) : ℝ) /
    (2 * (Fintype.card E : ℝ))
  have hmass : 1 - η ≤ μ.prob L := by
    simpa [μ, L, η] using
      (iid_uniform_legitImage_prob_ge_of_regular
        (inst := inst) hreg hsmall)
  have hLnn : μ.probNNReal L ≠ 0 := by
    simpa [μ, L] using
      (iid_uniform_legitImage_probNNReal_ne_zero_of_nonempty
        (inst := inst) (k := k) hlegit)
  have hLpos : 0 < μ.prob L := by
    unfold FDist.prob
    exact_mod_cast (pos_iff_ne_zero.mpr hLnn)
  have hη0 : 0 ≤ η := by
    dsimp [η]
    positivity
  have hη1 : η < 1 := by
    simpa [η] using hloss
  have hdenpos : 0 < 1 - η := by linarith
  have hnumη0 :
      0 ≤ Real.exp (-(raoTheorem4RealAlpha * ε ^ 2 / 2) * k) + η := by
    exact add_nonneg (Real.exp_pos _).le hη0
  have hnum_le :
      Real.exp (-(raoTheorem4RealAlpha * ε ^ 2 / 2) * k) +
          (1 - μ.prob L) ≤
        Real.exp (-(raoTheorem4RealAlpha * ε ^ 2 / 2) * k) + η := by
    linarith
  have hstep₁ :
      (Real.exp (-(raoTheorem4RealAlpha * ε ^ 2 / 2) * k) +
          (1 - μ.prob L)) / μ.prob L ≤
        (Real.exp (-(raoTheorem4RealAlpha * ε ^ 2 / 2) * k) + η) /
          μ.prob L :=
    div_le_div_of_nonneg_right hnum_le hLpos.le
  have hstep₂ :
      (Real.exp (-(raoTheorem4RealAlpha * ε ^ 2 / 2) * k) + η) / μ.prob L ≤
        (Real.exp (-(raoTheorem4RealAlpha * ε ^ 2 / 2) * k) + η) /
          (1 - η) := by
    apply (div_le_div_iff₀ hLpos hdenpos).2
    exact mul_le_mul_of_nonneg_left hmass hnumη0
  have hupper := pointsValue_le_repeatedGame_exp_conditioned
    inst β q k hβ0 hβ1 hlegit hε0 hε1 hval s₁ s₂
  have hupper' :
      pointsValue inst β q k s₁ s₂ ≤
        (Real.exp (-(raoTheorem4RealAlpha * ε ^ 2 / 2) * k) +
            (1 - μ.prob L)) / μ.prob L := by
    simpa [μ, L] using hupper
  calc
    pointsValue inst β q k s₁ s₂ ≤
        (Real.exp (-(raoTheorem4RealAlpha * ε ^ 2 / 2) * k) +
            (1 - μ.prob L)) / μ.prob L := hupper'
    _ ≤ (Real.exp (-(raoTheorem4RealAlpha * ε ^ 2 / 2) * k) + η) /
          (1 - η) := hstep₁.trans hstep₂
    _ = (Real.exp (-(raoTheorem4RealAlpha * ε ^ 2 / 2) * k) +
          (241 : ℝ) * (k : ℝ) * ((k - 1 : ℕ) : ℝ) /
            (2 * (Fintype.card E : ℝ))) /
          (1 - (241 : ℝ) * (k : ℝ) * ((k - 1 : ℕ) : ℝ) /
            (2 * (Fintype.card E : ℝ))) := by rfl

open Games.Rao Probability
open Classical in
/-- The bound of `pointsValue_le_repeatedGame_exp_conditioned_of_regular`, starting instead from a
value bound `1 - ε₀` for the `m`-fold repetition of `pointBaseGame`: the exponent then involves
the number `k / m` of blocks of length `m`. -/
theorem pointsValue_le_repeatedGame_block_exp_conditioned_of_regular
    [Nonempty E] (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hlegit : (legitTuples inst k).Nonempty) {ε₀ : ℝ}
    (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1) {m : ℕ}
    (hgap :
      ((pointBaseGame inst β q hβ0 hβ1).parallelRepeat m).value ≤ 1 - ε₀)
    (hreg : inst.IsRegular)
    (hsmall : (241 : ℝ) * (k : ℝ) ≤ (Fintype.card E : ℝ))
    (hloss : (241 : ℝ) * (k : ℝ) * ((k - 1 : ℕ) : ℝ) /
        (2 * (Fintype.card E : ℝ)) < 1)
    (s₁ : Finset E → Advice ι q → Space ι)
    (s₂ : Finset ι → Advice ι q → Space ι) :
    pointsValue inst β q k s₁ s₂ ≤
      (Real.exp
          (-(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) * ((k / m : ℕ) : ℝ)) +
        (241 : ℝ) * (k : ℝ) * ((k - 1 : ℕ) : ℝ) /
          (2 * (Fintype.card E : ℝ))) /
      (1 - (241 : ℝ) * (k : ℝ) * ((k - 1 : ℕ) : ℝ) /
        (2 * (Fintype.card E : ℝ))) := by
  let μ : FDist (Fin k → E) := FDist.iid (FDist.uniform E) k
  let L : (Fin k → E) → Prop := fun es =>
    Finset.univ.image es ∈ legitTuples inst k
  let η : ℝ := (241 : ℝ) * (k : ℝ) * ((k - 1 : ℕ) : ℝ) /
    (2 * (Fintype.card E : ℝ))
  have hmass : 1 - η ≤ μ.prob L := by
    simpa [μ, L, η] using
      (iid_uniform_legitImage_prob_ge_of_regular
        (inst := inst) hreg hsmall)
  have hLnn : μ.probNNReal L ≠ 0 := by
    simpa [μ, L] using
      (iid_uniform_legitImage_probNNReal_ne_zero_of_nonempty
        (inst := inst) (k := k) hlegit)
  have hLpos : 0 < μ.prob L := by
    unfold FDist.prob
    exact_mod_cast (pos_iff_ne_zero.mpr hLnn)
  have hη0 : 0 ≤ η := by
    dsimp [η]
    positivity
  have hη1 : η < 1 := by
    simpa [η] using hloss
  have hdenpos : 0 < 1 - η := by linarith
  have hnumη0 :
      0 ≤ Real.exp (-(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) *
          ((k / m : ℕ) : ℝ)) + η := by
    exact add_nonneg (Real.exp_pos _).le hη0
  have hrepeat := pointBaseGame_parallelRepeat_value_le_exp_of_block_gap
    inst β q hβ0 hβ1 hε0 hε1 hgap k
  have hupper := pointsValue_le_repeatedGame_value_conditioned
    inst β q k hβ0 hβ1 hlegit s₁ s₂
  have hupper' :
      pointsValue inst β q k s₁ s₂ ≤
        (((pointBaseGame inst β q hβ0 hβ1).parallelRepeat k).value +
          (1 - μ.prob L)) / μ.prob L := by
    simpa [μ, L] using hupper
  have hnum_le :
      ((pointBaseGame inst β q hβ0 hβ1).parallelRepeat k).value +
          (1 - μ.prob L) ≤
        Real.exp (-(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) *
          ((k / m : ℕ) : ℝ)) + η := by
    exact add_le_add hrepeat (by linarith)
  have hstep₁ :
      (((pointBaseGame inst β q hβ0 hβ1).parallelRepeat k).value +
          (1 - μ.prob L)) / μ.prob L ≤
        (Real.exp (-(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) *
          ((k / m : ℕ) : ℝ)) + η) / μ.prob L := by
    exact div_le_div_of_nonneg_right hnum_le hLpos.le
  have hstep₂ :
      (Real.exp (-(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) *
          ((k / m : ℕ) : ℝ)) + η) / μ.prob L ≤
        (Real.exp (-(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) *
          ((k / m : ℕ) : ℝ)) + η) / (1 - η) := by
    apply (div_le_div_iff₀ hLpos hdenpos).2
    exact mul_le_mul_of_nonneg_left hmass hnumη0
  calc
    pointsValue inst β q k s₁ s₂ ≤
        (((pointBaseGame inst β q hβ0 hβ1).parallelRepeat k).value +
          (1 - μ.prob L)) / μ.prob L := hupper'
    _ ≤ (Real.exp (-(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) *
          ((k / m : ℕ) : ℝ)) + η) / (1 - η) :=
      hstep₁.trans hstep₂
    _ = (Real.exp
          (-(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) * ((k / m : ℕ) : ℝ)) +
        (241 : ℝ) * (k : ℝ) * ((k - 1 : ℕ) : ℝ) /
          (2 * (Fintype.card E : ℝ))) /
      (1 - (241 : ℝ) * (k : ℝ) * ((k - 1 : ℕ) : ℝ) /
        (2 * (Fintype.card E : ℝ))) := by
      rfl

end OuterPoints
end UniqueGames.KMS
