import PCP.DHK.Machine.Circuit.FrontierLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-! State size invariant for the bounded Frontier circuit interpreter. -/

namespace PCP.DHK.Encoding

/-- The interpreter keeps a linear number of words of at most linear binary length. -/
def CircuitPosition.Bounded (bound : ℕ) (pos : CircuitPosition) : Prop :=
  pos.2.length ≤ bound ∧ pos.1.2.1.length ≤ bound ∧ pos.1.2.2.1.length ≤ bound ∧
    pos.1.2.2.2 < 2 ^ bound ∧ (∀ v ∈ pos.1.2.2.1, v < 2 ^ bound) ∧
      ∀ f ∈ pos.1.2.1, f.1 ≤ 6 ∧ f.2 < 2 ^ bound

theorem CircuitPosition.Bounded.mono {a b : ℕ} {pos : CircuitPosition}
    (h : CircuitPosition.Bounded a pos) (hab : a ≤ b) :
    CircuitPosition.Bounded b pos := by
  obtain ⟨hb, hs, he, hv, henv, hframes⟩ := h
  have hpow : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hab
  exact ⟨hb.trans hab, hs.trans hab, he.trans hab, hv.trans_le hpow,
    fun v hv => (henv v hv).trans_le hpow,
    fun f hf => ⟨(hframes f hf).1, (hframes f hf).2.trans_le hpow⟩⟩

theorem CircuitPosition.Bounded.push {bound : ℕ} {bits rest : List Bool}
    {stack : List CircuitFrame} {env : List ℕ} {value : ℕ} {mode : Bool}
    (h : CircuitPosition.Bounded bound ((mode, stack, env, value), bits))
    (hlen : rest.length ≤ bits.length) (frame : CircuitFrame)
    (htag : frame.1 ≤ 6) (hval : frame.2 < 2 ^ (bound + 1)) :
    CircuitPosition.Bounded (bound + 1) ((true, frame :: stack, env, 0), rest) := by
  have hs := h.2.1
  obtain ⟨hb, _, he, _, henv, hframes⟩ := h.mono (Nat.le_succ bound)
  refine ⟨hlen.trans hb, by simpa using Nat.succ_le_succ hs, he, by positivity, henv, ?_⟩
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact ⟨htag, hval⟩
  · exact hframes f hf

theorem CircuitPosition.Bounded.leaf {bound : ℕ} {bits rest : List Bool}
    {stack : List CircuitFrame} {env : List ℕ} {old value : ℕ} {mode : Bool}
    (h : CircuitPosition.Bounded bound ((mode, stack, env, old), bits))
    (hlen : rest.length ≤ bits.length) (hval : value < 2 ^ bound) :
    CircuitPosition.Bounded bound ((false, stack, env, value), rest) :=
  ⟨hlen.trans h.1, h.2.1, h.2.2.1, hval, h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem circuitEnterStep_bounded {p width bound : ℕ} {stack : List CircuitFrame} {env : List ℕ}
    {bits : List Bool} {next : CircuitPosition} (hp : 0 < p) (hpow : p ≤ 2 ^ bound)
    (h : CircuitPosition.Bounded bound ((true, stack, env, 0), bits))
    (hn : circuitEnterStep (p, width, stack, env, bits) = some next) :
    CircuitPosition.Bounded (bound + 1) next := by
  obtain ⟨⟨tag, rest⟩, hread, htag⟩ := Option.bind_eq_some_iff.mp hn
  have hlen : rest.length ≤ bits.length := (readUnary_tail_lt hread).le
  rcases tag with _ | _ | _ | _ | _ | tag
  · obtain ⟨⟨v, tail⟩, hv, rfl⟩ := Option.map_eq_some_iff.mp htag
    have ha : evalAlgCircuitAux 1 p width env.length (fun i => env[i.val]) bits =
        some (v, tail) := (evalAlgCircuitAux_variable hread).trans hv
    exact (h.leaf ((evalCircuitVariable_tail_le hv).trans hlen)
      ((evalAlgCircuitAux_value_lt hp ha).trans_le hpow)).mono (Nat.le_succ bound)
  · obtain ⟨⟨v, tail⟩, hv, rfl⟩ := Option.map_eq_some_iff.mp htag
    have ha : evalAlgCircuitAux 1 p width env.length (fun i => env[i.val]) bits =
        some (v, tail) := (evalAlgCircuitAux_constant hread).trans hv
    exact (h.leaf ((evalCircuitConstant_tail_le hv).trans hlen)
      ((evalAlgCircuitAux_value_lt hp ha).trans_le hpow)).mono (Nat.le_succ bound)
  all_goals simp [circuitEnterTagged] at htag
  all_goals subst next
  all_goals exact h.push hlen _ (by decide) (by positivity)

theorem circuitReturnStep_bounded {p bound : ℕ} {frame : CircuitFrame} {stack : List CircuitFrame}
    {env : List ℕ} {value : ℕ} {bits : List Bool} {next : CircuitReturn}
    (hp : 0 < p) (hpow : p ≤ 2 ^ bound)
    (h : CircuitPosition.Bounded bound ((false, frame :: stack, env, value), bits))
    (hn : circuitReturnStep p frame stack env value = some next) :
    CircuitPosition.Bounded (bound + 1) (next, bits) := by
  obtain ⟨hb, hs, he, hv, henv, hframes⟩ := h
  change env.length ≤ bound at he
  have hstack : CircuitPosition.Bounded bound ((false, stack, env, value), bits) :=
    ⟨hb, by simpa using (Nat.le_succ stack.length).trans hs, he, hv, henv,
      fun f hf => hframes f (List.mem_cons_of_mem _ hf)⟩
  have hv' := (hstack.mono (Nat.le_succ bound)).2.2.2.1
  obtain ⟨tag, payload⟩ := frame
  rcases tag with _ | _ | _ | _ | _ | _ | _ | tag
  all_goals simp [circuitReturnStep] at hn
  all_goals subst next
  · exact hstack.push le_rfl _ (by change 3 ≤ 6; decide) hv'
  · exact hstack.push le_rfl _ (by change 4 ≤ 6; decide) hv'
  · exact (hstack.leaf le_rfl ((Nat.mod_lt _ hp).trans_le hpow)).mono (Nat.le_succ bound)
  · exact (hstack.leaf le_rfl ((Nat.mod_lt _ hp).trans_le hpow)).mono (Nat.le_succ bound)
  · refine (show CircuitPosition.Bounded bound ((false, stack, env.take payload, value), bits)
        from ⟨hb, hstack.2.1, ?_, hv, ?_, hstack.2.2.2.2.2⟩).mono (Nat.le_succ bound)
    · simpa only [List.length_take] using (Nat.min_le_right payload env.length).trans he
    · exact fun v hmem => henv v (List.mem_of_mem_take hmem)
  · have hlen : env.length < 2 ^ (bound + 1) := by
      have := Nat.lt_two_pow_self (n := bound + 1)
      omega
    have hpush := hstack.push le_rfl (5, env.length) (by change 5 ≤ 6; decide) hlen
    refine ⟨hpush.1, hpush.2.1, ?_, hpush.2.2.2.1, ?_, hpush.2.2.2.2.2⟩
    · simpa using Nat.succ_le_succ he
    · intro v hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hpush.2.2.2.2.1 v hmem
      · simpa using (List.mem_singleton.mp hmem ▸ hv' : v < 2 ^ (bound + 1))

theorem circuitAdvance_bounded {p width bound : ℕ} {pos next : CircuitPosition}
    (hp : 0 < p) (hpow : p ≤ 2 ^ bound) (hb : CircuitPosition.Bounded bound pos)
    (hn : circuitAdvance p width (some pos) = some next) :
    CircuitPosition.Bounded (bound + 1) next := by
  obtain ⟨⟨enter, stack, env, value⟩, bits⟩ := pos
  cases enter
  · cases stack with
    | nil =>
      cases hn
      exact hb.mono (Nat.le_succ bound)
    | cons frame rest =>
      obtain ⟨state, hstep, rfl⟩ := Option.map_eq_some_iff.mp hn
      exact circuitReturnStep_bounded hp hpow hb hstep
  · exact circuitEnterStep_bounded hp hpow
      ⟨hb.1, hb.2.1, hb.2.2.1, by positivity, hb.2.2.2.2⟩ hn

theorem circuitRun_bounded {p width bound : ℕ} (hp : 0 < p) (hpow : p ≤ 2 ^ bound)
    (fuel : ℕ) (pos next : CircuitPosition) (hb : CircuitPosition.Bounded bound pos)
    (hn : circuitRun p width fuel (some pos) = some next) :
    CircuitPosition.Bounded (bound + fuel) next := by
  induction fuel generalizing bound pos with
  | zero =>
    cases hn
    exact hb
  | succ fuel ih =>
    rw [circuitRun] at hn
    cases hs : circuitAdvance p width (some pos) with
    | none => rw [hs, circuitRun_rejected] at hn; contradiction
    | some state =>
      rw [hs] at hn
      have hp' := hpow.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ bound))
      convert ih hp' state (circuitAdvance_bounded hp hpow hb hs) hn using 1
      omega

open Turing.MultiTapeTM in
theorem CircuitPosition.Bounded.encoded_length {bound : ℕ} {pos : CircuitPosition}
    (h : CircuitPosition.Bounded bound pos) :
    (encCircuitPosition pos).length ≤ 100 * (bound + 1) ^ 2 := by
  obtain ⟨hb, hs, he, hv, henv, hframes⟩ := h
  have hval := length_encNat_le_of_lt_two_pow hv
  have hes := length_encList_le encNat pos.1.2.2.1
    (fun v hv => length_encNat_le_of_lt_two_pow (henv v hv))
  have hfs := length_encList_le encCircuitFrame pos.1.2.1 (b := bound + 13) (by
    intro f hf
    obtain ⟨htag, hval⟩ := hframes f hf
    have hsize := length_encNat_le_of_lt_two_pow hval
    simp only [encCircuitFrame, length_encPair, encUnary_apply, List.length_replicate]
    omega)
  have he' := hes.trans (Nat.mul_le_mul_right (2 * bound + 1) he)
  have hs' := hfs.trans (Nat.mul_le_mul_right (2 * (bound + 13) + 1) hs)
  simp only [encCircuitPosition, encCircuitReturn, length_encPair, encBits_apply,
    encBool_apply, List.length_singleton]
  nlinarith

open Turing.MultiTapeTM in
theorem circuitInitial_bounded (x : ℕ × ℕ × List ℕ × List Bool) :
    let n := (encCircuitPacketData x).length
    x.1 < 2 ^ n ∧ CircuitPosition.Bounded n ((true, [], x.2.2.1, 0), x.2.2.2) := by
  obtain ⟨p, width, env, bits⟩ := x
  let n := (encCircuitPacketData (p, width, env, bits)).length
  change p < 2 ^ n ∧ CircuitPosition.Bounded n ((true, [], env, 0), bits)
  have sizes : (encNat p).length ≤ n ∧ (encList encNat env).length ≤ n ∧ bits.length ≤ n := by
    simp only [n, encCircuitEnvironment, length_encPair, encBits_apply]
    omega
  have numeric {v : ℕ} (hv : (encNat v).length ≤ n) : v < 2 ^ n := by
    rw [encNat_apply, Nat.size_eq_bits_len] at hv
    exact Nat.size_le.mp hv
  refine ⟨numeric sizes.1, sizes.2.2, Nat.zero_le n,
    (length_le_length_encList encNat env).trans sizes.2.1, by positivity, ?_, ?_⟩
  · intro v hv
    apply numeric
    have hmem : (encNat v).length ∈ env.map (fun a => (encNat a).length) :=
      List.mem_map.mpr ⟨v, hv, rfl⟩
    exact (List.le_sum_of_mem hmem).trans ((sum_length_le_length_encList encNat env).trans sizes.2.1)
  · simp

end PCP.DHK.Encoding
