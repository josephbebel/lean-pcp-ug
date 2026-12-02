import PCP.HarshaSudan.AroraSafra.CircuitVerifier
import PCP.HarshaSudan.AroraSafra.TapeRank
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

/-!
# Explicit tape and point ranks for the prime-field sampler

Explicit ranks for bit tapes (little-endian) and for points of `(ZMod q)^m` (base `q`), the point
sampler `primePointSampler` they define, its one-sided sampling bound, and the circuit-verifier
specification for `V₂` driven by this sampler.  The explicit ranks are independent of `Fintype`
enumerations, so the executable verifiers of `PCP.HarshaSudan.Encoded` can use the same sampler.
-/

namespace PCP.HarshaSudan
open AroraSudan

/-- The base-`q` rank of a point of `(ZMod q)^m`: coordinate `i` is digit `i`. -/
def primePointRankEquiv (q m : ℕ) [NeZero q] : (Fin m → ZMod q) ≃ Fin (q^m) :=
  (Equiv.piCongrRight fun _ => (ZMod.finEquiv q).toEquiv.symm).trans finFunctionFinEquiv

/-- The point sampler on `(ZMod q)^m`: read the tape of `⌈log₂ q^m⌉ + t` bits as a little-endian
number, reduce it modulo `q^m`, and decode the result in base `q` (`primePointRankEquiv`). -/
def primePointSampler (q m t : ℕ) [NeZero q] :
    RandTape (Nat.clog 2 (q^m)+t) → (Fin m → ZMod q) :=
  fun R => (primePointRankEquiv q m).symm
    ⟨(primeTapeRankEquiv _ R).val % (q^m), Nat.mod_lt _ (pow_pos (NeZero.pos q) m)⟩

/-- On a tape of `⌈log₂ q^m⌉ + t` bits, the rank sampler overestimates the probability of any
event by at most `2^{-t}`, as in `exists_tapeSampler`. -/
theorem primePointSampler_eventProb (q m t : ℕ) [NeZero q]
    (E : (Fin m → ZMod q) → Prop) :
    Probability.eventProb (fun R => E (primePointSampler q m t R)) ≤
      Probability.eventProb E + (1 : ℝ)/2^t := by
  classical
  let N := q^m
  let r := Nat.clog 2 N+t
  let M := 2^r
  let enum := (primePointRankEquiv q m).symm
  have hN : 0 < N := pow_pos (NeZero.pos q) m
  have hNM : N*2^t ≤ M := by
    have hh := Nat.le_pow_clog (by decide : 1 < 2) N
    dsimp only [M,r]
    rw [pow_add]
    exact Nat.mul_le_mul_right _ hh
  have hL : Probability.eventProb (fun R => E (primePointSampler q m t R)) =
      (((Finset.univ : Finset (Fin M)).filter
        (fun i => E (enum ⟨i.val%N,Nat.mod_lt _ hN⟩))).card : ℝ)/M := by
    change Probability.eventProb (fun R : RandTape r =>
      E (enum ⟨(primeTapeRankEquiv r R).val%N,Nat.mod_lt _ hN⟩)) = _
    rw [Probability.eventProb_equiv (primeTapeRankEquiv r) _
      (fun i : Fin M => E (enum ⟨i.val%N,Nat.mod_lt _ hN⟩)) (fun _ => Iff.rfl),
      eventProb_eq_card_div']
    simp [M]
  have hR : Probability.eventProb E =
      (((Finset.univ : Finset (Fin N)).filter (fun i => E (enum i))).card : ℝ)/N := by
    rw [Probability.eventProb_equiv enum.symm E (fun i => E (enum i)) (fun _ => by simp [enum]),
      eventProb_eq_card_div']
    simp [N]
  rw [hL,hR]
  have hcount := card_preimage_mod_le M N hN (fun i => E (enum i))
  have he : ((Finset.univ : Finset (Fin N)).filter (fun i => E (enum i))).card ≤ N := by
    exact (Finset.card_filter_le _ _).trans (by simp [N])
  have hM : (0 : ℝ) < M := by dsimp only [M]; positivity
  apply le_trans ?_ (tape_prob_bound hN he hNM)
  exact (div_le_div_iff_of_pos_right hM).mpr (by exact_mod_cast hcount)

theorem primePointRankEquiv_symm_val (q m : ℕ) [NeZero q] (r : Fin (q^m)) (i : Fin m) :
    ((primePointRankEquiv q m).symm r i).val = r.val/q^i.val%q := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q => rfl

/-- `V₂` driven by the rank sampler satisfies `CircuitVerifier.Spec`, with error
`errorDegree h d k / q + 2^{-t}`. -/
theorem primePointSampler_circuit_spec {q : ℕ} [Fact q.Prime] (m N h k d t : ℕ) :
    (AroraSafra.tapeCircuitVerifier (m := m) (h := h) (k := k)
      (primePointSampler q N t)).Spec d ((AroraSafra.errorDegree h d k : ℝ)/q+1/2^t) := by
  have hs := AroraSafra.tapeCircuitVerifier_spec (m := m) (h := h) (k := k)
    (primePointSampler_eventProb q N t) d
  simpa only [ZMod.card] using hs

end PCP.HarshaSudan

