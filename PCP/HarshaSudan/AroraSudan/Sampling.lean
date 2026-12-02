import PCP.HarshaSudan.AroraSafra.PointSampler

/-!
# The composed sample space over a prime field

A mixed-radix enumeration of the composed verifier's joint sample (with the forced curve
parameters `1, …, k` removed from the non-forced coordinate), its exact cardinality, and the
sampler `primeComposedSampler` built from it, whose event probabilities exceed the uniform ones
by at most `1/2^t` (`primeComposedSampler_eventProb`).
-/

namespace PCP.HarshaSudan.AroraSudan

/-- An explicit enumeration of the residues in `ZMod q` other than the forced values `1, …, k`
(for `k < q`): `0` has rank `0`, and a residue `v > k` has rank `v - k`. -/
def primeNonForcedRankEquiv (q k : ℕ) [Fact q.Prime] (hk : k < q) :
    NonForcedParam (ZMod q) k ≃ Fin (q-k) := by
  have hallowed (x : NonForcedParam (ZMod q) k) : x.1.val = 0 ∨ k < x.1.val := by
    by_cases hx : x.1.val = 0
    · exact Or.inl hx
    · right
      by_contra hle
      have hi : x.1.val-1 < k := by omega
      apply x.2 ⟨x.1.val-1,hi⟩
      apply ZMod.val_injective
      simp only [forcedCoord, ZMod.val_natCast]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ x.1.val), Nat.mod_eq_of_lt (ZMod.val_lt x.1)]
  refine
    { toFun := fun x => ⟨if x.1.val = 0 then 0 else x.1.val-k, ?_⟩
      invFun := fun s => ⟨((if s.val = 0 then 0 else s.val+k : ℕ) : ZMod q), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hx := hallowed x
    have hlt := ZMod.val_lt x.1
    split_ifs <;> omega
  · intro i he
    have hn : (if s.val = 0 then 0 else s.val+k : ℕ) < q := by
      have hs := s.isLt
      split_ifs <;> omega
    have hi : i.val+1 < q := by have hh := i.isLt; omega
    have hv := congrArg ZMod.val he
    simp only [forcedCoord, ZMod.val_natCast, Nat.mod_eq_of_lt hn,
      Nat.mod_eq_of_lt hi] at hv
    split_ifs at hv; omega
  · intro x
    apply Subtype.ext
    apply ZMod.val_injective
    have hx := hallowed x
    have hlt := ZMod.val_lt x.1
    dsimp only
    by_cases hz : x.1.val = 0
    · simp [hz]
    · have hpos : x.1.val-k ≠ 0 := by omega
      simp only [ite_eq_right hz, ite_eq_right hpos, ZMod.val_natCast]
      rw [Nat.sub_add_cancel (by omega : k ≤ x.1.val), Nat.mod_eq_of_lt hlt]
  · intro s
    apply Fin.ext
    have hn : (if s.val = 0 then 0 else s.val+k : ℕ) < q := by
      have hs := s.isLt
      split_ifs <;> omega
    dsimp only
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hn]
    split_ifs <;> omega

/-- The cardinality `2^r · 2^r₂ · q^(m(p+3)+2) · (q - (a₂+p))` of the composed sample space
`ComposedSample (ZMod q) m r r₂ p a₂` (`card_primeComposedSample`). -/
def primeComposedSampleCount (q m r r₂ p a₂ : ℕ) : ℕ :=
  2^r * 2^r₂ * q^(m*(p+3)+2) * (q-(a₂+p))

/-- A mixed-radix ranking of `ComposedSample (ZMod q) m r r₂ p a₂` by
`Fin (primeComposedSampleCount q m r r₂ p a₂)`, built coordinate by coordinate from explicit
rankings of the two random tapes, the `p` anchor points, the plane frame and the curve tail. -/
def primeComposedSampleRankEquiv (q m r r₂ p a₂ : ℕ) [Fact q.Prime]
    (hk : a₂+p < q) :
    ComposedSample (ZMod q) m r r₂ p a₂ ≃
      Fin (primeComposedSampleCount q m r r₂ p a₂) := by
  let point := primePointRankEquiv q m
  let anchors := (Equiv.piCongrRight fun _ : Fin p => point).trans finFunctionFinEquiv
  let plane := (Equiv.prodCongr point
    ((Equiv.prodCongr point point).trans finProdFinEquiv)).trans finProdFinEquiv
  let tail := (Equiv.prodCongr (primePointRankEquiv q 2)
    (primeNonForcedRankEquiv q (a₂+p) hk)).trans finProdFinEquiv
  let middle := (Equiv.prodCongr plane tail).trans finProdFinEquiv
  let body := (Equiv.prodCongr anchors middle).trans finProdFinEquiv
  let tapes := (Equiv.prodCongr (primeTapeRankEquiv r₂) body).trans finProdFinEquiv
  let whole := (Equiv.prodCongr (primeTapeRankEquiv r) tapes).trans finProdFinEquiv
  exact ((composedSampleEquiv (ZMod q) m r r₂ p a₂).trans whole).trans
    (finCongr (by simp only [primeComposedSampleCount, Nat.mul_add, pow_add, pow_mul]; ring))

theorem card_primeComposedSample (q m r r₂ p a₂ : ℕ) [Fact q.Prime]
    (hk : a₂+p < q) :
    Fintype.card (ComposedSample (ZMod q) m r r₂ p a₂) =
      primeComposedSampleCount q m r r₂ p a₂ := by
  exact (Fintype.card_congr (primeComposedSampleRankEquiv q m r r₂ p a₂ hk)).trans
    (Fintype.card_fin _)

/-- The composed sampler on a random tape of length `⌈log₂ N⌉ + t`, where
`N = primeComposedSampleCount q m r r₂ p a₂`: read the tape as a little-endian number, reduce it
modulo `N`, and unrank the result with `primeComposedSampleRankEquiv`. -/
def primeComposedSampler (q m r r₂ p a₂ t : ℕ) [Fact q.Prime]
    (hk : a₂+p < q) :
    RandTape (Nat.clog 2 (primeComposedSampleCount q m r r₂ p a₂)+t) →
      ComposedSample (ZMod q) m r r₂ p a₂ :=
  fun R => (primeComposedSampleRankEquiv q m r r₂ p a₂ hk).symm
    ⟨(primeTapeRankEquiv _ R).val % primeComposedSampleCount q m r r₂ p a₂, by
      apply Nat.mod_lt
      have hq : 0 < q := NeZero.pos q
      have hsub : 0 < q-(a₂+p) := Nat.sub_pos_of_lt hk
      unfold primeComposedSampleCount
      positivity⟩

/-- Every event has probability under `primeComposedSampler` at most its probability under the
uniform distribution on `ComposedSample (ZMod q) m r r₂ p a₂`, plus `1/2^t`. -/
theorem primeComposedSampler_eventProb (q m r r₂ p a₂ t : ℕ) [Fact q.Prime]
    (hk : a₂+p < q) (E : ComposedSample (ZMod q) m r r₂ p a₂ → Prop) :
    Probability.eventProb (fun R => E (primeComposedSampler q m r r₂ p a₂ t hk R)) ≤
      Probability.eventProb E + (1 : ℝ)/2^t := by
  classical
  let N := primeComposedSampleCount q m r r₂ p a₂
  let rr := Nat.clog 2 N+t
  let M := 2^rr
  let enum := (primeComposedSampleRankEquiv q m r r₂ p a₂ hk).symm
  have hN : 0 < N := by
    have hq : 0 < q := NeZero.pos q
    have hsub : 0 < q-(a₂+p) := Nat.sub_pos_of_lt hk
    dsimp only [N, primeComposedSampleCount]
    positivity
  have hNM : N*2^t ≤ M := by
    have hh := Nat.le_pow_clog (by decide : 1 < 2) N
    dsimp only [M,rr]
    rw [pow_add]
    exact Nat.mul_le_mul_right _ hh
  have hL : Probability.eventProb (fun R =>
        E (primeComposedSampler q m r r₂ p a₂ t hk R)) =
      (((Finset.univ : Finset (Fin M)).filter
        (fun i => E (enum ⟨i.val%N,Nat.mod_lt _ hN⟩))).card : ℝ)/M := by
    change Probability.eventProb (fun R : RandTape rr =>
      E (enum ⟨(primeTapeRankEquiv rr R).val%N,Nat.mod_lt _ hN⟩)) = _
    rw [Probability.eventProb_equiv (primeTapeRankEquiv rr) _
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

end PCP.HarshaSudan.AroraSudan
