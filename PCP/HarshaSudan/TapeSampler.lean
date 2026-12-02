import PCP.HarshaSudan.PCPClass
import Probability.Events.Basic

/-!
# Sampling a finite space from a bit tape

Every verifier in this component draws its randomness from a **bit tape**
`RandTape r = Fin r → Bool`, whose cardinality is a power of two.  The sample spaces the
constructions use are not: the composed sample space of §B.2 of Arora–Sudan, *Improved
low-degree testing and its applications*, has the factor `|F| − (a₂+p)` (the curve parameter
`t₁` of the composed verifier avoids the `a₂+p` forced nodes), and `V₂`'s sample space
is `F^N` for a field of odd characteristic.  So no bijection `RandTape r ≃ Ω` exists and a bit
tape can only *approximate* the uniform distribution on `Ω`.

`exists_tapeSampler` is the approximation: spending `t` bits beyond `⌈log₂ |Ω|⌉` gives a sampler
`samp : RandTape r' → Ω` under which every event's probability exceeds its uniform probability
by at most `2^{-t}`.  That one-sided bound is what a soundness argument needs, and the
`2^{-t}` is absorbed into the verifier's error parameter.

This module imports only `RandTape` and `Probability.eventProb`, so both
`PCP.HarshaSudan.AroraSafra.CircuitVerifier` (for `V₂`) and `PCP.HarshaSudan.AroraSudan.Lemma5`
(for the composed verifier) can use it.
-/

namespace PCP.HarshaSudan
section
namespace AroraSudan

open scoped BigOperators

noncomputable section

/-- `eventProb` as a normalized count.

`PCP.HarshaSudan.AroraSudan.eventProb_eq_card_div` states the same fact, but its module imports
`PCP.HarshaSudan.AroraSudan.Composition`; this primed copy keeps this module's imports small. -/
theorem eventProb_eq_card_div' {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    Probability.eventProb E =
      (((Finset.univ : Finset Ω).filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  classical
  simp only [Probability.eventProb, Probability.avg]
  congr 1
  convert Finset.sum_boole (fun ω => E ω) Finset.univ using 3

/-! ## Sampling a non-power-of-two space from a bit tape

`MIPVerifier`'s randomness is a bit tape `RandTape r' = Fin r' → Bool`, while §B.2's sample space
is `ComposedSample` (in `PCP.HarshaSudan.AroraSudan.Composition`), whose cardinality is
`2^r · 2^{r₂} · |F|^{pm} · |F|^{3m} · |F|² · (|F| − (a₂+p))`.

The last factor is `|NonForcedParam F (a₂+p)|` and it is not a power of two: the composed
verifier samples the curve's anchor parameter away from the `k = a₂+p` forced nodes.  So no
bijection `RandTape r' ≃ ComposedSample` exists, whatever `|F|` is, and the composed verifier can
only approximate the uniform composed sample from a bit tape.  Spending `t` bits beyond
`⌈log₂ |Ω|⌉` makes the approximation good to `2^{-t}` in the sense the soundness argument needs:
every event's probability under the tape exceeds its uniform probability by at most `2^{-t}`. -/

/-- **A residue class is thin.**  Every fiber of `i ↦ i % N` on `{0, …, M−1}` has at most
`⌈M/N⌉ ≤ M/N + 1` elements: the map `i ↦ i / N` is injective on a fixed residue class and lands
in `{0, …, ⌊M/N⌋}`. -/
theorem card_fiber_mod_le (M N x : ℕ) :
    (Finset.univ.filter (fun i : Fin M => (i : ℕ) % N = x)).card ≤ M / N + 1 := by
  classical
  have hmaps : ∀ i ∈ Finset.univ.filter (fun i : Fin M => (i : ℕ) % N = x),
      (i : ℕ) / N ∈ Finset.range (M / N + 1) := by
    intro i _
    simp only [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.div_le_div_right i.isLt.le
  have hinj : Set.InjOn (fun i : Fin M => (i : ℕ) / N)
      (Finset.univ.filter (fun i : Fin M => (i : ℕ) % N = x)) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_univ, true_and] at ha hb
    have h1 : (a : ℕ) = N * ((a : ℕ) / N) + (a : ℕ) % N := (Nat.div_add_mod _ _).symm
    have h2 : (b : ℕ) = N * ((b : ℕ) / N) + (b : ℕ) % N := (Nat.div_add_mod _ _).symm
    have hab' : (a : ℕ) / N = (b : ℕ) / N := hab
    exact Fin.ext (by rw [h1, h2, ha, hb, hab'])
  calc (Finset.univ.filter (fun i : Fin M => (i : ℕ) % N = x)).card
      ≤ (Finset.range (M / N + 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = M / N + 1 := Finset.card_range _

/-- **The mod-reduction sampler's pullback bound.**  An event of `e` residues pulls back under
`i ↦ i % N` to at most `e · (M/N + 1)` points of `Fin M`. -/
theorem card_preimage_mod_le (M N : ℕ) (hN : 0 < N) (P : Fin N → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun i : Fin M => P ⟨(i : ℕ) % N, Nat.mod_lt _ hN⟩)).card ≤
      (Finset.univ.filter P).card * (M / N + 1) := by
  classical
  have hsub : (Finset.univ.filter (fun i : Fin M => P ⟨(i : ℕ) % N, Nat.mod_lt _ hN⟩)) ⊆
      (Finset.univ.filter P).biUnion
        (fun x : Fin N => Finset.univ.filter (fun i : Fin M => (i : ℕ) % N = (x : ℕ))) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_biUnion.2 ⟨⟨(i : ℕ) % N, Nat.mod_lt _ hN⟩, by simpa using hi, by simp⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ x ∈ Finset.univ.filter P,
        (Finset.univ.filter (fun i : Fin M => (i : ℕ) % N = (x : ℕ))).card
      ≤ ∑ _x ∈ Finset.univ.filter P, (M / N + 1) :=
        Finset.sum_le_sum fun x _ => card_fiber_mod_le M N (x : ℕ)
    _ = (Finset.univ.filter P).card * (M / N + 1) := by
        rw [Finset.sum_const, smul_eq_mul]

/-- **The arithmetic behind the sampler's slack.**  `e(M/N + 1)/M = e·⌊M/N⌋/M + e/M ≤ e/N + N/M`,
and `N/M ≤ 2^{-t}` whenever `N·2^t ≤ M`. -/
theorem tape_prob_bound {N M e t : ℕ} (hN : 0 < N) (heN : e ≤ N) (hNM : N * 2 ^ t ≤ M) :
    ((e * (M / N + 1) : ℕ) : ℝ) / M ≤ (e : ℝ) / N + 1 / 2 ^ t := by
  have hMpos : 0 < M := lt_of_lt_of_le (Nat.mul_pos hN (Nat.two_pow_pos t)) hNM
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hM' : (0 : ℝ) < M := by exact_mod_cast hMpos
  have he0 : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg _
  have hkey : ((M / N : ℕ) : ℝ) * (N : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self M N
  have h1 : (e : ℝ) * ((M / N : ℕ) : ℝ) / M ≤ (e : ℝ) / N := by
    rw [div_le_div_iff₀ hM' hN']
    nlinarith [he0, hkey]
  have h2 : (e : ℝ) / M ≤ 1 / 2 ^ t := by
    have hmul : (e * 2 ^ t : ℕ) ≤ M := le_trans (Nat.mul_le_mul_right _ heN) hNM
    have hmul' : (e : ℝ) * 2 ^ t ≤ (M : ℝ) := by exact_mod_cast hmul
    rw [div_le_div_iff₀ hM' (by positivity)]
    linarith
  have hrw : ((e * (M / N + 1) : ℕ) : ℝ) / M
      = (e : ℝ) * ((M / N : ℕ) : ℝ) / M + (e : ℝ) / M := by
    push_cast; ring
  rw [hrw]; linarith

/-- **A bit tape samples any nonempty finite space, with slack `2^{-t}`.**  There is a map
`samp : RandTape r' → Ω` with `r' ≤ ⌈log₂ |Ω|⌉ + t` such that every event `E` has probability at
most `Pr[E] + 2^{-t}` under `samp` of a uniform tape.

The sampler is `i ↦ i mod N` with `M = 2^{r'}` and `N = |Ω|`: every fibre has at most
`⌈M/N⌉ ≤ M/N + 1` elements, so an event of `e` points has tape-probability at most
`e(M/N + 1)/M ≤ e/N + e/M ≤ Pr[E] + N/M`, and `N/M ≤ 2^{-t}` by the choice of `r'`. -/
theorem exists_tapeSampler (Ω : Type*) [Fintype Ω] [Nonempty Ω] (t : ℕ) :
    ∃ (r' : ℕ) (samp : RandTape r' → Ω),
      r' ≤ Nat.clog 2 (Fintype.card Ω) + t ∧
      ∀ E : Ω → Prop,
        Probability.eventProb (fun R : RandTape r' => E (samp R)) ≤
          Probability.eventProb E + (1 : ℝ) / 2 ^ t := by
  classical
  set N := Fintype.card Ω with hNdef
  have hN : 0 < N := Fintype.card_pos
  set r' : ℕ := Nat.clog 2 N + t with hr'def
  set M : ℕ := 2 ^ r' with hMdef
  have hcardTape : Fintype.card (RandTape r') = M := by
    simp [hMdef]
  -- `N · 2^t ≤ M`, from spending `t` bits beyond `⌈log₂ N⌉`.
  have hNM : N * 2 ^ t ≤ M := by
    have h1 : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by norm_num) N
    calc N * 2 ^ t ≤ 2 ^ Nat.clog 2 N * 2 ^ t := Nat.mul_le_mul_right _ h1
      _ = M := by rw [hMdef, hr'def, pow_add]
  let eTape : RandTape r' ≃ Fin M := (Fintype.equivFin (RandTape r')).trans (finCongr hcardTape)
  let enum : Fin N ≃ Ω := (Fintype.equivFin Ω).symm
  refine ⟨r', fun R => enum ⟨(eTape R : ℕ) % N, Nat.mod_lt _ hN⟩, le_rfl, ?_⟩
  intro E
  have hL : Probability.eventProb (fun R : RandTape r' => E (enum ⟨(eTape R : ℕ) % N, Nat.mod_lt _ hN⟩))
      = ((Finset.univ.filter
          (fun i : Fin M => E (enum ⟨(i : ℕ) % N, Nat.mod_lt _ hN⟩))).card : ℝ) / M := by
    rw [Probability.eventProb_equiv eTape _
      (fun i : Fin M => E (enum ⟨(i : ℕ) % N, Nat.mod_lt _ hN⟩)) (fun _ => Iff.rfl),
      eventProb_eq_card_div']
    simp
  have hR : Probability.eventProb E = ((Finset.univ.filter (fun x : Fin N => E (enum x))).card : ℝ) / N := by
    rw [Probability.eventProb_equiv enum.symm E (fun x : Fin N => E (enum x)) (fun ω => by simp [enum]),
      eventProb_eq_card_div']
    simp
  rw [hL, hR]
  set T := Finset.univ.filter (fun x : Fin N => E (enum x)) with hT
  have hTN : T.card ≤ N := by
    simpa [hNdef] using (Finset.card_filter_le (Finset.univ : Finset (Fin N)) _).trans
      (le_of_eq (Finset.card_univ.trans (Fintype.card_fin N)))
  have hcount : (Finset.univ.filter
      (fun i : Fin M => E (enum ⟨(i : ℕ) % N, Nat.mod_lt _ hN⟩))).card ≤ T.card * (M / N + 1) :=
    card_preimage_mod_le M N hN (fun x : Fin N => E (enum x))
  have hMpos : 0 < M := lt_of_lt_of_le (Nat.mul_pos hN (Nat.two_pow_pos t)) hNM
  have hM' : (0 : ℝ) < M := by exact_mod_cast hMpos
  refine le_trans ?_ (tape_prob_bound hN hTN hNM)
  have hcount' : ((Finset.univ.filter
      (fun i : Fin M => E (enum ⟨(i : ℕ) % N, Nat.mod_lt _ hN⟩))).card : ℝ)
      ≤ ((T.card * (M / N + 1) : ℕ) : ℝ) := by exact_mod_cast hcount
  exact (div_le_div_iff_of_pos_right hM').2 hcount'

end

end AroraSudan
end
end PCP.HarshaSudan
