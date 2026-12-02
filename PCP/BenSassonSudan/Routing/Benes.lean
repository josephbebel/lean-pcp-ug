import PCP.BenSassonSudan.Routing.BenesSplit
import PCP.BenSassonSudan.DeBruijn.Schedule
import PCP.BenSassonSudan.Theorem9.CnfLayout

/-!
# Wrapped routing and shuffle-exchange realizability

Theorem 9 of Ben-Sasson–Sudan needs the wrapped de Bruijn graph to be a *rearrangeable network*:
every permutation of the `2 ^ k` words is realized by `m` vertex-disjoint
directed paths, one per word, all starting and ending in layer zero.

This file removes all the graph bookkeeping from that statement.  Because every
packet occupies layer `t % m` at time `t`, two packets collide exactly when they
carry the same *word*; so a routing is the same thing as a list of `m` branch
rules, each depending only on the retained shift tail (`branchRespectsShiftTail`,
which `PCP.BenSassonSudan.DeBruijn.Schedule` shows is exactly the condition making one stage a
permutation of the words), whose composite is the prescribed permutation.

`RealizesIn k n f` records that data, and:

* `RealizesIn.comp`, `realizesIn_zero`, `realizesIn_one_cyclicShift` are the
  closure properties of the realizable maps;
* `realizesIn_of_forall_of_le` upgrades "every permutation is realized in `n`
  stages" to any larger number of stages, by padding with pure shift stages;
* `scheduledRouting_*` are the four fields of a `WrappedRouting` for a schedule.

The file then identifies the network with the Beneš network of
`PCP.BenSassonSudan.Routing.BenesSplit`: `realizesIn_one_of_changesOnly` makes one stage a switch column on the last
coordinate followed by the shift, and `changesOnly_conj` transports a column
along the shift, so `realizesIn_k_of_columnsProduct_descendingPass` shows that
*one omega pass is exactly one descending pass of switch columns*.

The remaining input is a statement about the omega network, `exists_windowSeq`:
the **Linial--Tarsi interpolation lemma**, that every permutation of the cube is
the last window of a stream of `4 * k - 2` columns all of whose `k`-windows are
bijections.  It is proved in the Linial--Tarsi section below.
`realizesIn_of_windows` turns it into `RealizesIn k (3 * k - 2)`, and padding gives
`3 * k` stages (`exists_realizesIn_omega_three_passes`) and any number `m > 5 * k` of stages
(`exists_tailRespectingSchedule`), the layer budget of Definition 5.5.

The `Parker` section gives a second, *conditional* proof of the three-pass bound from
**Parker's lemma** (`ParkerTail`, "the inverse of one omega pass is two omega passes, up to one
free column"), which is not proved here: `columnsProduct_threePasses` and
`realizesIn_three_passes_of_parker` assume it. `exists_realizesIn_omega_three_passes` does not.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

/-! ## Realizable word maps -/

/-- `RealizesIn k n f`: the word map `f` on `k`-bit words is the composite of `n`
shuffle-exchange stages whose branch rules depend only on the retained shift
tail.  Equivalently (see `scheduledRouting_disjoint`) `f` is realized by `n`
steps of collision-free simultaneous routing in the wrapped de Bruijn graph. -/
def RealizesIn (k n : ℕ) [NeZero k] (f : (Fin k → Bool) → (Fin k → Bool)) : Prop :=
  ∃ branches : List ((Fin k → Bool) → Bool),
    branches.length = n ∧ (∀ b ∈ branches, branchRespectsShiftTail b) ∧
    scheduledWord branches = f

variable {k : ℕ} [NeZero k]

theorem scheduledWord_append (l₁ l₂ : List ((Fin k → Bool) → Bool))
    (w : Fin k → Bool) :
    scheduledWord (l₁ ++ l₂) w = scheduledWord l₂ (scheduledWord l₁ w) := by
  induction l₁ generalizing w with
  | nil => rfl
  | cons b l ih => simpa [scheduledWord] using ih (routingWordStep (b w) w)

/-- The identity is realized by the empty schedule. -/
theorem realizesIn_zero : RealizesIn k 0 id :=
  ⟨[], rfl, by simp, rfl⟩

theorem branchRespectsShiftTail_const_false :
    branchRespectsShiftTail (fun _ : Fin k → Bool => false) := fun _ _ _ => rfl

/-- One pure shift stage realizes the cyclic shift. -/
theorem realizesIn_one_cyclicShift :
    RealizesIn k 1 (cyclicShift (k := k)) := by
  refine ⟨[fun _ => false], rfl, ?_, ?_⟩
  · intro b hb
    rw [List.mem_singleton.mp hb]
    exact branchRespectsShiftTail_const_false
  · funext w
    rfl

/-- Composites of realizable maps are realizable, with the stage counts added.
Note the order: `f` is performed first. -/
theorem RealizesIn.comp {a b : ℕ} {f g : (Fin k → Bool) → (Fin k → Bool)}
    (hf : RealizesIn k a f) (hg : RealizesIn k b g) :
    RealizesIn k (a + b) (fun w => g (f w)) := by
  obtain ⟨l₁, hl₁, hb₁, hs₁⟩ := hf
  obtain ⟨l₂, hl₂, hb₂, hs₂⟩ := hg
  refine ⟨l₁ ++ l₂, by simp [hl₁, hl₂], ?_, ?_⟩
  · intro b hb
    rcases List.mem_append.mp hb with h | h
    · exact hb₁ b h
    · exact hb₂ b h
  · funext w
    rw [scheduledWord_append, hs₁, hs₂]

/-! ## The cyclic shift as a permutation -/

theorem cyclicShift_bijective : Function.Bijective (cyclicShift (k := k)) := by
  have h := scheduledWord_bijective (k := k) [fun _ => false]
    (by
      intro b hb
      rw [List.mem_singleton.mp hb]
      exact branchRespectsShiftTail_const_false)
  have hfun : scheduledWord (k := k) [fun _ => false] = cyclicShift := by
    funext w; rfl
  rwa [hfun] at h

/-- The cyclic shift, as a permutation of the words. -/
def cyclicShiftPerm (k : ℕ) [NeZero k] : Equiv.Perm (Fin k → Bool) :=
  Equiv.ofBijective _ cyclicShift_bijective

@[simp] theorem cyclicShiftPerm_apply (w : Fin k → Bool) :
    cyclicShiftPerm k w = cyclicShift w := rfl

/-- Padding: if every permutation is realized in `n` stages, then every
permutation is realized in `n + 1` stages, by performing one pure shift stage
first and realizing the residual permutation afterwards. -/
theorem realizesIn_succ_of_forall {n : ℕ}
    (h : ∀ σ : Equiv.Perm (Fin k → Bool), RealizesIn k n σ)
    (σ : Equiv.Perm (Fin k → Bool)) : RealizesIn k (n + 1) σ := by
  -- `σ ∘ (cyclicShift)⁻¹` performed after one shift stage is `σ`.
  have : (fun w => (((cyclicShiftPerm k).symm.trans σ) : Equiv.Perm _)
      (cyclicShift w)) = σ := by
    funext w
    show σ ((cyclicShiftPerm k).symm (cyclicShift w)) = σ w
    rw [show cyclicShift w = cyclicShiftPerm k w from rfl, Equiv.symm_apply_apply]
  have hcomp' := (realizesIn_one_cyclicShift (k := k)).comp
    (h ((cyclicShiftPerm k).symm.trans σ))
  rw [this] at hcomp'
  simpa [Nat.add_comm] using hcomp'

theorem realizesIn_of_forall_of_le {n m : ℕ}
    (h : ∀ σ : Equiv.Perm (Fin k → Bool), RealizesIn k n σ) (hnm : n ≤ m) :
    ∀ σ : Equiv.Perm (Fin k → Bool), RealizesIn k m σ := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact fun σ => realizesIn_succ_of_forall ih σ

/-! ## From a schedule to a routing -/

theorem wrappedNext_val {m : ℕ} [NeZero m] (i : Fin m) :
    (wrappedNext i).val = (i.val + 1) % m := rfl

theorem wrappedLayerAdvance_succ {m : ℕ} [NeZero m] (n : ℕ) (i : Fin m) :
    wrappedLayerAdvance (n + 1) i = wrappedNext (wrappedLayerAdvance n i) := by
  apply Fin.ext
  rw [wrappedNext_val, wrappedLayerAdvance_eq_mod, wrappedLayerAdvance_eq_mod,
    Nat.mod_add_mod]
  congr 1

variable {m : ℕ} [NeZero m]

theorem scheduledRouting_start (branches : List ((Fin k → Bool) → Bool))
    (w : Fin k → Bool) :
    scheduledVertexAt (m := m) branches 0 w 0 = (w, 0) := by
  simp [scheduledVertexAt, scheduledWord, wrappedLayerAdvance]

theorem scheduledRouting_finish (branches : List ((Fin k → Bool) → Bool))
    (hlen : branches.length = m) (w : Fin k → Bool) :
    scheduledVertexAt (m := m) branches m w 0 = (scheduledWord branches w, 0) := by
  have htake : branches.take m = branches := by
    rw [← hlen]; exact List.take_length
  simp [scheduledVertexAt, htake, wrappedLayerAdvance_period]

theorem scheduledRouting_step (branches : List ((Fin k → Bool) → Bool))
    (w : Fin k → Bool) {t : ℕ} (ht : t < branches.length) :
    ∃ b : Bool, scheduledVertexAt (m := m) branches (t + 1) w 0 =
      wrappedDeBruijnNeighbor b (scheduledVertexAt (m := m) branches t w 0) := by
  have hgetd : branches[t]? = some branches[t] := List.getElem?_eq_getElem ht
  have htake : branches.take (t + 1) = branches.take t ++ [branches[t]] := by
    rw [List.take_add_one, hgetd]
    rfl
  refine ⟨branches[t] (scheduledWord (branches.take t) w), ?_⟩
  have hword : scheduledWord (branches.take (t + 1)) w =
      routingWordStep (branches[t] (scheduledWord (branches.take t) w))
        (scheduledWord (branches.take t) w) := by
    rw [htake, scheduledWord_append]
    rfl
  ext
  · simpa [scheduledVertexAt, wrappedDeBruijnNeighbor, routingWordStep] using
      congrFun hword _
  · simp [scheduledVertexAt, wrappedDeBruijnNeighbor, wrappedLayerAdvance_succ]

theorem scheduledRouting_disjoint (branches : List ((Fin k → Bool) → Bool))
    (hbranches : ∀ b ∈ branches, branchRespectsShiftTail b) (t : ℕ) :
    Function.Injective (fun w => scheduledVertexAt (m := m) branches t w 0) :=
  scheduledVertexAt_injective branches hbranches t 0

/-! ## A stage is a switch column followed by the shift

This identifies the shuffle-exchange stages of `RealizesIn` with the switch
columns of `PCP.BenSassonSudan.Routing.BenesSplit`: the branch bit of a stage toggles the *last*
coordinate of the word, which the shift then moves into first position. -/

section Columns

variable {k : ℕ} [NeZero k]

theorem sub_one_ne_lastBit {j : Fin k} (hj : j ≠ firstBit) :
    (⟨j.val - 1, by
      have _hj0 : j.val ≠ 0 := by
        intro h0
        exact hj (Fin.ext (by simpa [firstBit] using h0))
      omega⟩ : Fin k) ≠ lastBit := by
  have hj0 : j.val ≠ 0 := by
    intro hj0
    exact hj (Fin.ext (by simpa [firstBit] using hj0))
  intro hlast
  have hval := congrArg Fin.val hlast
  simp only [Fin.val_mk, lastBit] at hval
  omega

/-- Toggling the first bit after the shift is toggling the last bit before it. -/
theorem toggleFirst_cyclicShift (w : Fin k → Bool) :
    toggleFirst (cyclicShift w) = cyclicShift (flipCoord (lastBit : Fin k) w) := by
  funext j
  by_cases hj : j = firstBit
  · subst hj
    rw [toggleFirst_eq_not, cyclicShift_eq_lastBit, cyclicShift_eq_lastBit,
      flipCoord_self]
  · rw [toggleFirst_eq_self_of_ne _ hj, cyclicShift_eq_previous _ hj,
      cyclicShift_eq_previous _ hj, flipCoord_apply,
      Function.update_of_ne (sub_one_ne_lastBit hj)]

/-- One stage, in terms of a switch column at the last coordinate. -/
theorem routingWordStep_eq_cyclicShift (b : Bool) (w : Fin k → Bool) :
    routingWordStep b w =
      cyclicShift (if b then flipCoord (lastBit : Fin k) w else w) := by
  cases b
  · rfl
  · simpa [routingWordStep] using toggleFirst_cyclicShift w

omit [NeZero k] in
/-- A permutation changing only coordinate `j` flips the `j`-th bit of exactly
one element of every pair `{x, x ⊕ eⱼ}`. -/
theorem changesOnly_apply_flip {j : Fin k} {f : Equiv.Perm (Fin k → Bool)}
    (hf : ChangesOnly j f) (x : Fin k → Bool) :
    f (flipCoord j x) j = !(f x j) := by
  by_cases hbit : f (flipCoord j x) j = f x j
  · exfalso
    refine flipCoord_ne j x (f.injective ?_)
    funext i
    by_cases hi : i = j
    · subst hi; exact hbit
    · rw [hf _ _ hi, hf _ _ hi, flipCoord_apply, Function.update_of_ne hi]
  · cases hfx : f x j <;> cases hfy : f (flipCoord j x) j <;> simp_all

omit [NeZero k] in
/-- A permutation changing only coordinate `j` is determined by that
coordinate. -/
theorem changesOnly_eq {j : Fin k} {f : Equiv.Perm (Fin k → Bool)}
    (hf : ChangesOnly j f) (x : Fin k → Bool) :
    f x = if f x j = x j then x else flipCoord j x := by
  funext i
  by_cases hi : i = j
  · subst hi
    by_cases h : f x i = x i
    · simp [h]
    · rw [ite_eq_right h, flipCoord_self]
      cases hx : x i <;> cases hfx : f x i <;> simp_all
  · rw [hf _ _ hi]
    by_cases h : f x j = x j
    · simp [h]
    · rw [ite_eq_right h, flipCoord_apply, Function.update_of_ne hi]

omit [NeZero k] in
/-- Two words agreeing off coordinate `j` are equal or differ by the flip. -/
theorem eq_or_eq_flipCoord {j : Fin k} {u v : Fin k → Bool}
    (h : ∀ i, i ≠ j → u i = v i) : v = u ∨ v = flipCoord j u := by
  by_cases hj : u j = v j
  · left
    funext i
    by_cases hi : i = j
    · subst hi; exact hj.symm
    · exact (h i hi).symm
  · right
    funext i
    by_cases hi : i = j
    · subst hi
      rw [flipCoord_self]
      cases hu : u i <;> cases hv : v i <;> simp_all
    · rw [flipCoord_apply, Function.update_of_ne hi]
      exact (h i hi).symm

/-- **Stages are switch columns.**  Every switch column at the last
coordinate, followed by the shift, is a single shuffle-exchange stage. -/
theorem realizesIn_one_of_changesOnly {f : Equiv.Perm (Fin k → Bool)}
    (hf : ChangesOnly (lastBit : Fin k) f) :
    RealizesIn k 1 (fun w => cyclicShift (f w)) := by
  classical
  refine ⟨[fun w => xor (f w (lastBit : Fin k)) (w (lastBit : Fin k))], rfl,
    ?_, ?_⟩
  · intro b hb
    rw [List.mem_singleton.mp hb]
    intro u v huv
    -- the shift tail of `u` is the whole word except its last bit
    have hoff : ∀ i : Fin k, i ≠ lastBit → u i = v i := by
      intro i hi
      have hi1 : (⟨i.val + 1, by
          have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
          have : i.val ≠ k - 1 := by
            intro h
            exact hi (Fin.ext (by simp [lastBit, h]))
          omega⟩ : Fin k) ≠ firstBit := by
        intro h
        have := congrArg Fin.val h
        simp [firstBit] at this
      have hu := cyclicShift_succ_of_ne_last u hi
      have hv := cyclicShift_succ_of_ne_last v hi
      calc u i = cyclicShift u _ := hu.symm
        _ = cyclicShift v _ := huv _ hi1
        _ = v i := hv
    rcases eq_or_eq_flipCoord hoff with hv | hv
    · rw [hv]
    · rw [hv]
      simp only [changesOnly_apply_flip hf, flipCoord_self]
      cases hfu : f u (lastBit : Fin k) <;> cases hu : u (lastBit : Fin k) <;>
        simp_all
  · funext w
    show routingWordStep _ w = _
    rw [routingWordStep_eq_cyclicShift]
    congr 1
    rw [changesOnly_eq hf w]
    by_cases h : f w (lastBit : Fin k) = w (lastBit : Fin k)
    · rw [ite_eq_left h, ite_eq_right (by simp [h])]
    · rw [ite_eq_right h, ite_eq_left (by
        cases hfw : f w (lastBit : Fin k) <;> cases hw : w (lastBit : Fin k) <;>
          simp_all)]

end Columns

/-! ## One omega pass is one descending pass of switch columns

`k` consecutive stages shift the word `k` times, and `cyclicShift ^ k = 1`, so
they compose to a product of switch columns.  The `t`-th stage contributes a
column on the coordinate that the `t` remaining shifts carry to `lastBit`,
namely `k - 1 - t`: the coordinates descend. -/

section Pass

variable {k : ℕ} [NeZero k]

/-- The index rotation induced by the cyclic shift on words. -/
def rotIndex (k : ℕ) [NeZero k] : Equiv.Perm (Fin k) where
  toFun j := ⟨(j.val + 1) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne k))⟩
  invFun j := ⟨(j.val + (k - 1)) % k,
    Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne k))⟩
  left_inv := by
    intro j
    have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
    apply Fin.ext
    show ((j.val + 1) % k + (k - 1)) % k = j.val
    rw [Nat.mod_add_mod, show j.val + 1 + (k - 1) = j.val + k from by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  right_inv := by
    intro j
    have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
    apply Fin.ext
    show ((j.val + (k - 1)) % k + 1) % k = j.val
    rw [Nat.mod_add_mod, show j.val + (k - 1) + 1 = j.val + k from by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

theorem rotIndex_val (j : Fin k) : (rotIndex k j).val = (j.val + 1) % k := rfl

theorem rotIndex_pow_val (n : ℕ) (j : Fin k) :
    ((rotIndex k ^ n) j).val = (j.val + n) % k := by
  induction n generalizing j with
  | zero => simpa using (Nat.mod_eq_of_lt j.isLt).symm
  | succ n ih =>
      have hstep : (rotIndex k ^ (n + 1)) j = (rotIndex k ^ n) (rotIndex k j) := by
        rw [pow_succ]
        rfl
      rw [hstep, ih, rotIndex_val, Nat.mod_add_mod]
      congr 1
      omega

theorem rotIndex_pow_self_eq_one : rotIndex k ^ k = 1 := by
  refine Equiv.ext fun j => Fin.ext ?_
  rw [rotIndex_pow_val]
  show (j.val + k) % k = j.val
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

/-- The shift reads coordinate `j` of the word at the rotated index. -/
theorem cyclicShift_rotIndex (w : Fin k → Bool) (j : Fin k) :
    cyclicShift w (rotIndex k j) = w j := by
  by_cases hj : j = lastBit
  · subst hj
    have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
    have h0 : rotIndex k (lastBit : Fin k) = firstBit := by
      apply Fin.ext
      rw [rotIndex_val]
      show ((k - 1) + 1) % k = 0
      rw [show k - 1 + 1 = k from by omega, Nat.mod_self]
    rw [h0, cyclicShift_eq_lastBit]
  · have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
    have hjlt : j.val + 1 < k := by
      have : j.val ≠ k - 1 := fun h => hj (Fin.ext (by simp [lastBit, h]))
      omega
    have hrot : rotIndex k j = ⟨j.val + 1, hjlt⟩ := by
      apply Fin.ext
      rw [rotIndex_val]
      exact Nat.mod_eq_of_lt hjlt
    rw [hrot]
    exact cyclicShift_succ_of_ne_last w hj

theorem cyclicShift_apply_symm (w : Fin k → Bool) (i : Fin k) :
    cyclicShift w i = w ((rotIndex k).symm i) := by
  conv_lhs => rw [← Equiv.apply_symm_apply (rotIndex k) i]
  exact cyclicShift_rotIndex w _

theorem cyclicShiftPerm_pow_apply (n : ℕ) (w : Fin k → Bool) (i : Fin k) :
    ((cyclicShiftPerm k ^ n) w) i = w ((((rotIndex k).symm) ^ n) i) := by
  induction n generalizing w i with
  | zero => simp
  | succ n ih =>
      have hstep : (cyclicShiftPerm k ^ (n + 1)) w =
          (cyclicShiftPerm k ^ n) (cyclicShift w) := by
        rw [pow_succ]
        rfl
      have hsymm : (((rotIndex k).symm) ^ (n + 1)) i =
          ((rotIndex k).symm) ((((rotIndex k).symm) ^ n) i) := by
        rw [pow_succ']
        rfl
      rw [hstep, ih, cyclicShift_apply_symm, hsymm]

/-- `k` shifts are the identity. -/
theorem cyclicShiftPerm_pow_self_eq_one : cyclicShiftPerm k ^ k = 1 := by
  refine Equiv.ext fun w => funext fun i => ?_
  rw [cyclicShiftPerm_pow_apply]
  have hinv : ((rotIndex k).symm) ^ k = 1 := by
    have : ((rotIndex k).symm) = (rotIndex k)⁻¹ := rfl
    rw [this, inv_pow, rotIndex_pow_self_eq_one, inv_one]
  rw [hinv]
  rfl

/-- **Transport of a switch column along the shift.** -/
theorem changesOnly_conj {j : Fin k} {f : Equiv.Perm (Fin k → Bool)}
    (hf : ChangesOnly j f) :
    ChangesOnly (rotIndex k j)
      (cyclicShiftPerm k * f * (cyclicShiftPerm k)⁻¹) := by
  intro x i hi
  have hne : (rotIndex k).symm i ≠ j := by
    intro h
    apply hi
    rw [← h, Equiv.apply_symm_apply]
  have hval : ((cyclicShiftPerm k * f * (cyclicShiftPerm k)⁻¹) x) i =
      f ((cyclicShiftPerm k)⁻¹ x) ((rotIndex k).symm i) := by
    simp only [Equiv.Perm.mul_apply, cyclicShiftPerm_apply]
    exact cyclicShift_apply_symm _ _
  have hback : ((cyclicShiftPerm k)⁻¹ x) ((rotIndex k).symm i) = x i := by
    have hx : cyclicShift ((cyclicShiftPerm k)⁻¹ x) = x := by
      show (cyclicShiftPerm k) ((cyclicShiftPerm k)⁻¹ x) = x
      exact (Equiv.eq_symm_apply (cyclicShiftPerm k)).mp rfl
    conv_rhs => rw [← hx]
    exact (cyclicShift_apply_symm _ _).symm
  rw [hval, hf _ _ hne, hback]

theorem changesOnly_conjPow (n : ℕ) {j : Fin k} {f : Equiv.Perm (Fin k → Bool)}
    (hf : ChangesOnly j f) :
    ChangesOnly ((rotIndex k ^ n) j)
      (cyclicShiftPerm k ^ n * f * (cyclicShiftPerm k ^ n)⁻¹) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
      have hcoord : (rotIndex k ^ (n + 1)) j = rotIndex k ((rotIndex k ^ n) j) := by
        rw [pow_succ']
        rfl
      have hperm : cyclicShiftPerm k ^ (n + 1) * f * (cyclicShiftPerm k ^ (n + 1))⁻¹ =
          cyclicShiftPerm k * (cyclicShiftPerm k ^ n * f * (cyclicShiftPerm k ^ n)⁻¹) *
            (cyclicShiftPerm k)⁻¹ := by
        rw [pow_succ']
        group
      rw [hcoord, hperm]
      exact changesOnly_conj ih

/-! ### The coordinates of a pass -/

/-- The coordinate the `t`-th stage of a pass acts on: the `t` shifts still to
come carry `k - 1 - t` to `lastBit`. -/
def passCoord (k : ℕ) [NeZero k] (t : ℕ) : Fin k :=
  ⟨k - 1 - t, by
    have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
    omega⟩

theorem rotIndex_pow_passCoord {t : ℕ} (ht : t < k) :
    (rotIndex k ^ t) (passCoord k t) = lastBit := by
  apply Fin.ext
  rw [rotIndex_pow_val]
  show (k - 1 - t + t) % k = (lastBit : Fin k).val
  rw [show k - 1 - t + t = k - 1 from by omega]
  simp only [lastBit]
  exact Nat.mod_eq_of_lt (by omega)

/-- The column coordinates of a `n`-stage pass, head = last applied. -/
def passList (k : ℕ) [NeZero k] : ℕ → List (Fin k)
  | 0 => []
  | n + 1 => passCoord k n :: passList k n

theorem passList_length (n : ℕ) : (passList k n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [passList, ih]

theorem passList_getElem (n : ℕ) (hn : n ≤ k) (i : ℕ) (hi : i < n) :
    (passList k n)[i]'(by rw [passList_length]; exact hi) =
      ⟨k - n + i, by omega⟩ := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      cases i with
      | zero =>
          apply Fin.ext
          show (passCoord k n).val = k - (n + 1) + 0
          simp only [passCoord]
          omega
      | succ i =>
          have hi' : i < n := by omega
          have := ih (by omega) i hi'
          apply Fin.ext
          rw [show (passList k (n + 1))[i + 1]'(by rw [passList_length]; exact hi) =
            (passList k n)[i]'(by rw [passList_length]; exact hi') from rfl, this]
          show k - n + i = k - (n + 1) + (i + 1)
          omega

/-- A full pass uses every coordinate once, in descending order of
application. -/
theorem passList_self : passList k k = List.finRange k := by
  refine List.ext_getElem (by simp [passList_length]) fun i h₁ h₂ => ?_
  have hi : i < k := by rw [passList_length] at h₁; exact h₁
  rw [passList_getElem k le_rfl i hi]
  apply Fin.ext
  simp

/-! ### The pass theorem -/

omit [NeZero k] in
theorem ColumnsProduct.eq_one_of_nil {σ : Equiv.Perm (Fin k → Bool)}
    (h : ColumnsProduct ([] : List (Fin k)) σ) : σ = 1 := by
  cases h
  rfl

omit [NeZero k] in
theorem ColumnsProduct.of_cons {j : Fin k} {l : List (Fin k)}
    {σ : Equiv.Perm (Fin k → Bool)} (h : ColumnsProduct (j :: l) σ) :
    ∃ f τ : Equiv.Perm (Fin k → Bool),
      ChangesOnly j f ∧ ColumnsProduct l τ ∧ σ = f * τ := by
  cases h with
  | cons hf hτ => exact ⟨_, _, hf, hτ, rfl⟩

/-- **A prefix of a pass.**  The composite of the first `n` stages of a pass is
`n` shifts applied after a product of switch columns on the coordinates
`k-1, k-2, …, k-n` (in order of application). -/
theorem realizesIn_of_columnsProduct_passList :
    ∀ n : ℕ, n ≤ k → ∀ σ : Equiv.Perm (Fin k → Bool),
      ColumnsProduct (passList k n) σ →
        RealizesIn k n (fun w => (cyclicShiftPerm k ^ n) (σ w)) := by
  intro n
  induction n with
  | zero =>
      intro _ σ hσ
      rw [ColumnsProduct.eq_one_of_nil hσ]
      have hfun : (fun w => (cyclicShiftPerm k ^ 0)
          ((1 : Equiv.Perm (Fin k → Bool)) w))
          = (id : (Fin k → Bool) → (Fin k → Bool)) := by
        funext w
        simp
      rw [hfun]
      exact realizesIn_zero
  | succ n ih =>
      intro hn σ hσ
      obtain ⟨f, τ, hf, hτ, rfl⟩ := ColumnsProduct.of_cons hσ
      have hIH := ih (by omega) τ hτ
      -- the conjugated column acts on the last coordinate, so it is a stage
      have hg : ChangesOnly (lastBit : Fin k)
          (cyclicShiftPerm k ^ n * f * (cyclicShiftPerm k ^ n)⁻¹) := by
        have := changesOnly_conjPow n hf
        rwa [rotIndex_pow_passCoord (by omega : n < k)] at this
      have hstage := realizesIn_one_of_changesOnly hg
      have hcomp := hIH.comp hstage
      have heq : (fun w => cyclicShift
          ((cyclicShiftPerm k ^ n * f * (cyclicShiftPerm k ^ n)⁻¹)
            ((cyclicShiftPerm k ^ n) (τ w)))) =
          fun w => (cyclicShiftPerm k ^ (n + 1)) ((f * τ) w) := by
        funext w
        have hinner : (cyclicShiftPerm k ^ n * f * (cyclicShiftPerm k ^ n)⁻¹)
            ((cyclicShiftPerm k ^ n) (τ w)) =
            (cyclicShiftPerm k ^ n) (f (τ w)) := by
          simp only [Equiv.Perm.mul_apply]
          rw [Equiv.Perm.inv_eq_iff_eq.mpr rfl]
        rw [hinner]
        have : (cyclicShiftPerm k ^ (n + 1)) ((f * τ) w) =
            cyclicShift ((cyclicShiftPerm k ^ n) (f (τ w))) := by
          rw [pow_succ']
          rfl
        rw [this]
      rwa [heq] at hcomp

/-- **One omega pass is one descending pass of switch columns.**  A product of
switch columns on the coordinates `0, 1, …, k-1` — that is, *applied* in the
descending order `k-1, k-2, …, 0` — is realized by exactly `k` shuffle-exchange
stages. -/
theorem realizesIn_k_of_columnsProduct_descendingPass
    (σ : Equiv.Perm (Fin k → Bool))
    (hσ : ColumnsProduct (List.finRange k) σ) : RealizesIn k k σ := by
  have h := realizesIn_of_columnsProduct_passList k le_rfl σ (by rwa [passList_self])
  have hid : (fun w => (cyclicShiftPerm k ^ k) (σ w)) = fun w => σ w := by
    funext w
    rw [cyclicShiftPerm_pow_self_eq_one]
    rfl
  rwa [hid] at h

end Pass

/-! ## Splitting the Beneš order into its two halves -/

section Halves

variable {k : ℕ} [NeZero k]

omit [NeZero k] in
theorem ColumnsProduct.of_append {l₁ l₂ : List (Fin k)}
    {σ : Equiv.Perm (Fin k → Bool)} (h : ColumnsProduct (l₁ ++ l₂) σ) :
    ∃ σ₁ σ₂ : Equiv.Perm (Fin k → Bool),
      ColumnsProduct l₁ σ₁ ∧ ColumnsProduct l₂ σ₂ ∧ σ = σ₁ * σ₂ := by
  induction l₁ generalizing σ with
  | nil => exact ⟨1, σ, ColumnsProduct.nil, by simpa using h, (one_mul σ).symm⟩
  | cons j l ih =>
      obtain ⟨f, τ, hf, hτ, rfl⟩ := ColumnsProduct.of_cons h
      obtain ⟨σ₁, σ₂, h₁, h₂, rfl⟩ := ih hτ
      exact ⟨f * σ₁, σ₂, ColumnsProduct.cons hf h₁, h₂, by group⟩

omit [NeZero k] in
/-- The Beneš order is a list followed by its reverse: the descending half is
applied first (it is the *second* half of the list), the ascending half last. -/
theorem benesOrder_eq_append (l : List (Fin k)) :
    benesOrder l = l ++ l.reverse := by
  induction l with
  | nil => rfl
  | cons j l ih => simp [benesOrder, ih]

omit [NeZero k] in
theorem benesOrder_descendingCoords :
    benesOrder (descendingCoords k) = descendingCoords k ++ List.finRange k := by
  rw [benesOrder_eq_append, descendingCoords, List.reverse_reverse]

end Halves

/-! ## Parker's simulation of the ascending half (conditional) -/

section Parker

variable {k : ℕ} [NeZero k]

/-! ### A calculus of column schedules

Everything in this subsection is elementary bookkeeping about `ColumnsProduct`,
independent of the shuffle-exchange network.  It isolates the three moves that
any proof of Parker's lemma needs: idle stages may be inserted anywhere
(`ColumnsProduct.of_sublist`), two consecutive columns on the same coordinate
merge (`ColumnsProduct.merge_cons`), and — the only non-formal move — a block of
columns may be replaced by any other schedule that is rearrangeable for the same
set of coordinates (`columnsProduct_pair` is the two-coordinate case, the braid
relation `C i · C j ⊆ C j · C i · C j`). -/

omit [NeZero k] in
theorem changesOnly_one (j : Fin k) :
    ChangesOnly j (1 : Equiv.Perm (Fin k → Bool)) := fun _ _ _ => rfl

omit [NeZero k] in
theorem ChangesOnly.mul {j : Fin k} {f g : Equiv.Perm (Fin k → Bool)}
    (hf : ChangesOnly j f) (hg : ChangesOnly j g) : ChangesOnly j (f * g) := by
  intro x i hi
  show f (g x) i = x i
  rw [hf _ _ hi, hg _ _ hi]

omit [NeZero k] in
/-- A column on `j` moves a word at most by the flip at `j`. -/
theorem ChangesOnly.eq_or_eq_flip {j : Fin k} {f : Equiv.Perm (Fin k → Bool)}
    (hf : ChangesOnly j f) (x : Fin k → Bool) :
    f x = x ∨ f x = flipCoord j x :=
  eq_or_eq_flipCoord (fun i hi => (hf x i hi).symm)

omit [NeZero k] in
/-- **Every switch column is an involution**: on each pair `{x, x ⊕ eⱼ}` it is
either the identity or the transposition. -/
theorem ChangesOnly.mul_self {j : Fin k} {f : Equiv.Perm (Fin k → Bool)}
    (hf : ChangesOnly j f) : f * f = 1 := by
  refine Equiv.ext fun x => ?_
  show f (f x) = x
  rcases hf.eq_or_eq_flip x with h | h
  · rw [h, h]
  · rcases hf.eq_or_eq_flip (flipCoord j x) with h' | h'
    · exact absurd (f.injective (h'.trans h.symm)) (flipCoord_ne j x)
    · rw [h, h', flipCoord_involutive]

omit [NeZero k] in
theorem ChangesOnly.inv_eq {j : Fin k} {f : Equiv.Perm (Fin k → Bool)}
    (hf : ChangesOnly j f) : f⁻¹ = f :=
  inv_eq_of_mul_eq_one_right hf.mul_self

omit [NeZero k] in
/-- Concatenating schedules multiplies the products. -/
theorem ColumnsProduct.append {l₁ l₂ : List (Fin k)}
    {σ₁ σ₂ : Equiv.Perm (Fin k → Bool)} (h₁ : ColumnsProduct l₁ σ₁)
    (h₂ : ColumnsProduct l₂ σ₂) : ColumnsProduct (l₁ ++ l₂) (σ₁ * σ₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | @cons j l f τ hf _ ih => simpa [mul_assoc] using ColumnsProduct.cons hf ih

omit [NeZero k] in
/-- **Idle stages.**  A schedule realizes everything any subsequence of it
realizes: the unused stages are set to the identity column. -/
theorem ColumnsProduct.of_sublist {l₁ l₂ : List (Fin k)} (hl : l₁.Sublist l₂) :
    ∀ {σ : Equiv.Perm (Fin k → Bool)}, ColumnsProduct l₁ σ → ColumnsProduct l₂ σ := by
  induction hl with
  | slnil => exact fun h => h
  | cons a _ ih =>
      intro σ h
      simpa using ColumnsProduct.cons (changesOnly_one a) (ih h)
  | cons_cons a _ ih =>
      intro σ h
      obtain ⟨f, τ, hf, hτ, rfl⟩ := h.of_cons
      exact ColumnsProduct.cons hf (ih hτ)

omit [NeZero k] in
/-- A schedule only moves the coordinates it lists: the converse direction to
`columnsProduct_benesOrder`. -/
theorem ColumnsProduct.freeOn {l : List (Fin k)} {σ : Equiv.Perm (Fin k → Bool)}
    (h : ColumnsProduct l σ) : FreeOn l σ := by
  induction h with
  | nil => intro x i _; rfl
  | @cons j l f τ hf _ ih =>
      intro x i hi
      have hij : i ≠ j := fun hij => hi (by simp [hij])
      have hil : i ∉ l := fun hil => hi (by simp [hil])
      show f (τ x) i = x i
      rw [hf _ _ hij, ih x i hil]

omit [NeZero k] in
/-- Two consecutive columns on the same coordinate merge into one. -/
theorem ColumnsProduct.merge_cons {j : Fin k} {l : List (Fin k)}
    {σ : Equiv.Perm (Fin k → Bool)} (h : ColumnsProduct (j :: j :: l) σ) :
    ColumnsProduct (j :: l) σ := by
  obtain ⟨f, τ, hf, hτ, rfl⟩ := h.of_cons
  obtain ⟨g, ρ, hg, hρ, rfl⟩ := hτ.of_cons
  rw [← mul_assoc]
  exact ColumnsProduct.cons (hf.mul hg) hρ

omit [NeZero k] in
/-- **The braid relation for switch columns.**  Every permutation moving only
the two coordinates `i` and `j` is a product of columns on `j`, `i`, `j` — in
particular `C i · C j ⊆ C j · C i · C j`, so columns on distinct coordinates can
be transposed at the cost of one extra column.  This is the two-coordinate case
of `columnsProduct_benesOrder`, and the reason a schedule is not merely a
multiset of coordinates. -/
theorem columnsProduct_pair {i j : Fin k} {σ : Equiv.Perm (Fin k → Bool)}
    (hσ : FreeOn [j, i] σ) : ColumnsProduct [j, i, j] σ := by
  have h : ColumnsProduct [j, i, i, j] σ := columnsProduct_benesOrder [j, i] σ hσ
  obtain ⟨f, τ, hf, hτ, rfl⟩ := h.of_cons
  exact ColumnsProduct.cons hf hτ.merge_cons

/-! ### `A = D⁻¹`: the ascending half is the inverse of one descending pass -/

omit [NeZero k] in
/-- **Reversing a schedule inverts the product.**  Columns are involutions, so
`(c₁ ⋯ cₙ)⁻¹ = cₙ ⋯ c₁`. -/
theorem ColumnsProduct.inv_reverse {l : List (Fin k)}
    {σ : Equiv.Perm (Fin k → Bool)} (h : ColumnsProduct l σ) :
    ColumnsProduct l.reverse σ⁻¹ := by
  induction h with
  | nil => simpa using ColumnsProduct.nil
  | @cons j l f τ hf _ ih =>
      have hgoal : (f * τ)⁻¹ = τ⁻¹ * f := by rw [mul_inv_rev, hf.inv_eq]
      rw [List.reverse_cons, hgoal]
      exact ih.snoc hf

omit [NeZero k] in
/-- **The ascending half of the Beneš order realizes exactly the inverses of the
permutations realized by one omega pass.**  This is the identity `A = D⁻¹` that
turns Parker's simulation into its classical form, "the inverse omega network is
contained in two omega passes". -/
theorem columnsProduct_descendingCoords_iff (σ : Equiv.Perm (Fin k → Bool)) :
    ColumnsProduct (descendingCoords k) σ ↔ ColumnsProduct (List.finRange k) σ⁻¹ := by
  constructor
  · intro h
    have h' := h.inv_reverse
    rwa [descendingCoords, List.reverse_reverse] at h'
  · intro h
    have h' : ColumnsProduct (List.finRange k).reverse σ := by
      simpa using h.inv_reverse
    exact h'

/-! ### Parker's hypothesis -/

omit [NeZero k] in
/-- An all-idle schedule realizes the identity. -/
theorem columnsProduct_one (l : List (Fin k)) :
    ColumnsProduct l (1 : Equiv.Perm (Fin k → Bool)) := by
  induction l with
  | nil => exact ColumnsProduct.nil
  | cons j l ih => simpa using ColumnsProduct.cons (changesOnly_one j) ih

theorem sublist_twoPasses_one :
    ([0] : List (Fin 1)).Sublist (List.finRange 1 ++ List.finRange 1) := by decide

theorem sublist_twoPasses_two :
    ([0, 1, 0] : List (Fin 2)).Sublist (List.finRange 2 ++ List.finRange 2) := by decide

/-- **The base case `k ≤ 2` of Parker's lemma**, in the strong form: for at most
two coordinates *every* permutation is realized by two omega passes.  For one
coordinate a single column is already everything; for two coordinates the braid
schedule `[0, 1, 0]` is the tight Beneš network, and it is a subsequence of the
two-pass schedule `[0, 1, 0, 1]`.

The statement does not fail at `k = 3`: direct enumeration shows that two descending passes
already realize all of `S₈` there.  The hypothesis is `k ≤ 2` only because that is what `decide`
closes cheaply. -/
theorem columnsProduct_twoPasses_of_le_two (hk : k ≤ 2)
    (σ : Equiv.Perm (Fin k → Bool)) :
    ColumnsProduct (List.finRange k ++ List.finRange k) σ := by
  have hk0 : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  interval_cases k
  · have hf : ChangesOnly (0 : Fin 1) σ := by
      intro x i hi
      fin_cases i
      exact absurd rfl hi
    have h1 : ColumnsProduct [(0 : Fin 1)] σ := by
      simpa using ColumnsProduct.cons hf ColumnsProduct.nil
    exact ColumnsProduct.of_sublist sublist_twoPasses_one h1
  · have hfree : FreeOn [(0 : Fin 2), 1] σ := by
      intro x i hi
      exfalso
      revert hi
      fin_cases i <;> simp
    have h1 : ColumnsProduct [(0 : Fin 2), 1, 0] σ := columnsProduct_pair hfree
    exact ColumnsProduct.of_sublist sublist_twoPasses_two h1

/-! ### Absorbing a trailing column into the next pass

The three-pass theorem does **not** need the ascending half in `2 * k` stages:
one extra column on coordinate `0`, applied *before* the two passes, is free,
because in the Beneš order that column is adjacent to the coordinate-`0` column
that closes the preceding descending pass, and two columns on one coordinate
merge.  This is what lets Parker's hypothesis be stated in its weaker "tail" form
below while `columnsProduct_threePasses` keeps its `3 * k` count. -/

omit [NeZero k] in
/-- Two equal consecutive coordinates merge anywhere in a schedule, not only at
its head. -/
theorem ColumnsProduct.merge_middle {j : Fin k} {l₁ l₂ : List (Fin k)}
    {σ : Equiv.Perm (Fin k → Bool)} (h : ColumnsProduct (l₁ ++ j :: j :: l₂) σ) :
    ColumnsProduct (l₁ ++ j :: l₂) σ := by
  obtain ⟨σ₁, σ₂, h₁, h₂, rfl⟩ := ColumnsProduct.of_append h
  exact ColumnsProduct.append h₁ h₂.merge_cons

theorem exists_eq_succ_of_neZero (k : ℕ) [NeZero k] : ∃ m : ℕ, k = m + 1 :=
  ⟨k - 1, by have := Nat.pos_of_ne_zero (NeZero.ne k); omega⟩

/-- A descending pass starts with the column on coordinate `0` (the list
`List.finRange k` is head-first the *last* column applied), so a column on `0`
sitting immediately in front of a pass is absorbed by it. -/
theorem ColumnsProduct.absorb_zero {l : List (Fin k)}
    {σ : Equiv.Perm (Fin k → Bool)}
    (h : ColumnsProduct (l ++ (0 : Fin k) :: List.finRange k) σ) :
    ColumnsProduct (l ++ List.finRange k) σ := by
  obtain ⟨m, rfl⟩ := exists_eq_succ_of_neZero k
  rw [List.finRange_succ] at h ⊢
  exact h.merge_middle

/-- The ascending half of the Beneš order is a schedule on the coordinates
`1, …, k-1` followed (in order of application: *preceded*) by one column on
coordinate `0`. -/
theorem descendingCoords_eq_append (k : ℕ) [NeZero k] :
    descendingCoords k = (List.finRange k).tail.reverse ++ [(0 : Fin k)] := by
  obtain ⟨m, rfl⟩ := exists_eq_succ_of_neZero k
  rw [descendingCoords, List.finRange_succ]
  simp

/-- Parker's tail simulation hypothesis for switch-column products.

A product with schedule `descendingCoords k` is required to admit the schedule
`List.finRange k ++ List.finRange k ++ [0]`: two omega passes with an extra
column on coordinate `0`, in the list convention of `ColumnsProduct`.

This hypothesis is not proved in this library. The conditional theorems
`columnsProduct_threePasses` and `realizesIn_three_passes_of_parker` take it as
an assumption. The unconditional `exists_realizesIn_omega_three_passes` instead
uses the Linial--Tarsi construction and does not assume `ParkerTail`. -/
def ParkerTail (k : ℕ) [NeZero k] : Prop :=
  ∀ σ : Equiv.Perm (Fin k → Bool), ColumnsProduct (descendingCoords k) σ →
    ColumnsProduct (List.finRange k ++ List.finRange k ++ [(0 : Fin k)]) σ

/-- **The tail form is Parker's lemma one dimension down.**  If every product of
switch columns on the coordinates `1, …, k-1` *applied in ascending order* is a
product of two descending passes on those same coordinates — Parker's lemma for
the sub-range `[1, k)`, with coordinate `0` a spectator the columns may still
read — then the tail form holds.

Proof: the ascending half `descendingCoords k` splits as
`(List.finRange k).tail.reverse ++ [0]`, i.e. as a column on coordinate `0`
applied *first* and then an ascending schedule on `1, …, k-1`; replace the
latter by two passes and pad with idle stages.  Note this does **not** bootstrap:
the tail form at dimension `k` does not give the untailed form at dimension `k`,
so an induction on `k` would still need a separate gluing lemma. -/
theorem columnsProduct_ascendingHalf_tail_of_subrange
    (h : ∀ τ : Equiv.Perm (Fin k → Bool),
      ColumnsProduct (List.finRange k).tail.reverse τ →
        ColumnsProduct ((List.finRange k).tail ++ (List.finRange k).tail) τ)
    (σ : Equiv.Perm (Fin k → Bool)) (hσ : ColumnsProduct (descendingCoords k) σ) :
    ColumnsProduct (List.finRange k ++ List.finRange k ++ [(0 : Fin k)]) σ := by
  rw [descendingCoords_eq_append] at hσ
  obtain ⟨τ, ρ, hτ, hρ, rfl⟩ := ColumnsProduct.of_append hσ
  have hsub : ((List.finRange k).tail ++ (List.finRange k).tail ++
      [(0 : Fin k)]).Sublist (List.finRange k ++ List.finRange k ++ [(0 : Fin k)]) :=
    ((List.tail_sublist _).append (List.tail_sublist _)).append (List.Sublist.refl _)
  exact ColumnsProduct.of_sublist hsub (ColumnsProduct.append (h τ hτ) hρ)

/-- **Three descending passes realize every permutation of the cube**, *given*
Parker's lemma in its tail form.  This is the schedule form of the three-pass
rearrangeability theorem via the Beneš decomposition: the Beneš order is split into its
two halves, the descending half is one pass, the ascending half is two passes plus
one column on coordinate `0` (`ParkerTail`), and that extra column is absorbed by
the descending half sitting right behind it (`ColumnsProduct.absorb_zero`).

The proof of `exists_realizesIn_omega_three_passes` uses the Linial--Tarsi construction
instead and does not need `ParkerTail`. -/
theorem columnsProduct_threePasses (hParker : ParkerTail k)
    (σ : Equiv.Perm (Fin k → Bool)) :
    ColumnsProduct (List.finRange k ++ List.finRange k ++ List.finRange k) σ := by
  have hbenes := columnsProduct_descendingCoords σ
  rw [benesOrder_descendingCoords] at hbenes
  obtain ⟨σ₁, σ₂, h₁, h₂, rfl⟩ := ColumnsProduct.of_append hbenes
  have hcat := ColumnsProduct.append (hParker σ₁ h₁) h₂
  have hlist : (List.finRange k ++ List.finRange k ++ [(0 : Fin k)]) ++
      List.finRange k =
      (List.finRange k ++ List.finRange k) ++ ((0 : Fin k) :: List.finRange k) := by
    simp
  rw [hlist] at hcat
  exact ColumnsProduct.absorb_zero hcat

/-- **Parker's simulation, in its classical `2 * k` form**, as a
*conditional* statement: the ascending half of the Beneš order — switch columns
applied on the coordinates `0, 1, …, k-1`, i.e. the list `descendingCoords k`
read head-first — is realized by two omega passes **as soon as Parker's lemma
holds in its untailed form** `hParker`.

The three-pass theorem via the Beneš decomposition needs only the
weaker tail form (`ParkerTail`), whose trailing column on
coordinate `0` is absorbed by the descending half in front of it.  This statement
is the classical one, and it records exactly what
the untailed form buys: one omega pass fewer for the ascending half alone. -/
theorem exists_realizesIn_ascendingHalf
    (hParker : ∀ τ : Equiv.Perm (Fin k → Bool),
      ColumnsProduct (List.finRange k) τ →
        ColumnsProduct (List.finRange k ++ List.finRange k) τ⁻¹)
    (σ : Equiv.Perm (Fin k → Bool))
    (hσ : ColumnsProduct (descendingCoords k) σ) : RealizesIn k (2 * k) σ := by
  have hinv : ColumnsProduct (List.finRange k) σ⁻¹ :=
    (columnsProduct_descendingCoords_iff σ).mp hσ
  have h2 : ColumnsProduct (List.finRange k ++ List.finRange k) σ := by
    have h := hParker σ⁻¹ hinv
    rwa [inv_inv] at h
  obtain ⟨σ₁, σ₂, h₁, h₂, hsplit⟩ := ColumnsProduct.of_append h2
  have hcomp := (realizesIn_k_of_columnsProduct_descendingPass σ₂ h₂).comp
    (realizesIn_k_of_columnsProduct_descendingPass σ₁ h₁)
  have hfun : (fun w => σ₁ (σ₂ w)) = ⇑σ := by
    funext w
    rw [hsplit]
    rfl
  rw [hfun] at hcomp
  rwa [show k + k = 2 * k from by omega] at hcomp

/-- **Rearrangeability of the three-pass shuffle-exchange network via the Beneš
decomposition**, from the schedule form `columnsProduct_threePasses` and the
descending-pass theorem: each of the three descending passes is one omega pass,
i.e. `k` stages.  Conditional on Parker's lemma; the unconditional
`exists_realizesIn_omega_three_passes` is proved in the Linial--Tarsi section
instead. -/
theorem realizesIn_three_passes_of_parker (hParker : ParkerTail k)
    (σ : Equiv.Perm (Fin k → Bool)) : RealizesIn k (3 * k) σ := by
  obtain ⟨σ₁₂, σ₃, h₁₂, h₃, hsplit⟩ :=
    ColumnsProduct.of_append (columnsProduct_threePasses hParker σ)
  obtain ⟨σ₁, σ₂, h₁, h₂, hsplit'⟩ := ColumnsProduct.of_append h₁₂
  have hcomp := ((realizesIn_k_of_columnsProduct_descendingPass σ₃ h₃).comp
    (realizesIn_k_of_columnsProduct_descendingPass σ₂ h₂)).comp
    (realizesIn_k_of_columnsProduct_descendingPass σ₁ h₁)
  have hfun : (fun w => σ₁ (σ₂ (σ₃ w))) = ⇑σ := by
    funext w
    rw [hsplit, hsplit']
    rfl
  rw [hfun] at hcomp
  rwa [show k + k + k = 3 * k from by omega] at hcomp

end Parker

/-! ## The shift-register (column) picture, after Linial and Tarsi

A shuffle-exchange stage moves the word one place along and writes a fresh bit
into the vacated first position, so a whole schedule is nothing but a *stream of
columns*: functions `c t : (Fin k → Bool) → Bool`, one per stage, and the word
after `t` stages is the window `(c t, c (t-1), …, c (t-k+1))` read on the input.
The schedule is collision-free exactly when every window of `k` consecutive
columns is a bijection of the cube — Linial and Tarsi's *balanced matrices*.

This section proves that dictionary (`realizesIn_of_windows`), which converts the
combinatorial statement `exists_windowSeq` — every permutation is the last window
of a stream of `4 * k - 2` columns whose windows are all bijective, that is of
`3 * k - 2` stages — into `RealizesIn`.  This proof does not use Parker's lemma: Linial and Tarsi,
*Interpolation between bases and the shuffle-exchange network*, European J.
Combin. 10 (1989) 29–39, prove that statement by an elementary construction, and
their bound `3k - 2` is *better* than Parker's `3k` and Wu--Feng's `3k - 1`. -/

section Columns

variable {k : ℕ} [NeZero k]

/-- One stage in shift-register form: shift the word along and write the fresh
bit `b` into the first coordinate. -/
def stepWord (w : Fin k → Bool) (b : Bool) : Fin k → Bool :=
  Function.update (cyclicShift w) (firstBit : Fin k) b

theorem stepWord_apply_of_ne {w : Fin k → Bool} {b : Bool} {j : Fin k}
    (hj : j ≠ firstBit) : stepWord w b j = cyclicShift w j :=
  Function.update_of_ne hj _ _

@[simp] theorem stepWord_firstBit (w : Fin k → Bool) (b : Bool) :
    stepWord w b (firstBit : Fin k) = b := Function.update_self _ _ _

/-- The branch form of a stage: writing the bit `b` is toggling the last
coordinate before the shift exactly when `b` differs from it. -/
theorem routingWordStep_eq_stepWord (b : Bool) (w : Fin k → Bool) :
    routingWordStep b w = stepWord w (xor b (w (lastBit : Fin k))) := by
  funext j
  by_cases hj : j = firstBit
  · subst hj
    rw [stepWord_firstBit]
    cases b
    · simp [routingWordStep]
    · rw [show routingWordStep true w = toggleFirst (cyclicShift w) from rfl,
        toggleFirst_eq_not, cyclicShift_eq_lastBit]
      cases w (lastBit : Fin k) <;> simp
  · rw [stepWord_apply_of_ne hj, routingWordStep_tail _ _ hj]

/-- Words whose shifts agree off the first coordinate agree off the last: the
shift loses exactly the last coordinate. -/
theorem agree_off_lastBit_of_cyclicShift {u v : Fin k → Bool}
    (huv : ∀ j : Fin k, j ≠ firstBit → cyclicShift u j = cyclicShift v j) :
    ∀ i : Fin k, i ≠ lastBit → u i = v i := by
  intro i hi
  have hi1 : (⟨i.val + 1, by
      have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
      have : i.val ≠ k - 1 := by
        intro h
        exact hi (Fin.ext (by simp [lastBit, h]))
      omega⟩ : Fin k) ≠ firstBit := by
    intro h
    have := congrArg Fin.val h
    simp [firstBit] at this
  calc u i = cyclicShift u _ := (cyclicShift_succ_of_ne_last u hi).symm
    _ = cyclicShift v _ := huv _ hi1
    _ = v i := cyclicShift_succ_of_ne_last v hi

/-- Prepending a column at the *old* end of a window: the word is shifted back
and the freshly prescribed bit `d` becomes the oldest coordinate.  This is the
step Phase 1 of the Linial--Tarsi construction takes on the `B` side, where the
stream is built from its right end. -/
def unstepWord (w : Fin k → Bool) (d : Bool) : Fin k → Bool :=
  fun j => if j = (lastBit : Fin k) then d else w (rotIndex k j)

@[simp] theorem unstepWord_lastBit (w : Fin k → Bool) (d : Bool) :
    unstepWord w d (lastBit : Fin k) = d := by simp [unstepWord]

theorem unstepWord_apply_of_ne {w : Fin k → Bool} {d : Bool} {j : Fin k}
    (hj : j ≠ lastBit) : unstepWord w d j = w (rotIndex k j) := by
  simp [unstepWord, hj]

/-! ### Linial--Tarsi's Lemma 3.1, in window form

A bijective window `P` pairs up the points of the cube: `x` is matched with the
unique `y` whose window differs from `x`'s exactly in the coordinate that the
next step discards — the last coordinate when the stream grows forwards, the
first when it grows backwards.  Extending `P` by a column `c` is a bijection
precisely when `c` properly 2-colours that matching, so extending *two* windows
by *one* column is exactly the two-colouring lemma `boundedOrbitColor_separates` of
`PCP.BenSassonSudan.Routing.BenesSplit`. -/

/-- Find the preimage of a binary word by scanning the finite cube in numeric order. -/
def cubePreimage (P : (Fin k → Bool) → (Fin k → Bool))
    (y : Fin k → Bool) : Fin k → Bool :=
  wordOfNat k (((List.range (2 ^ k)).find?
    (fun n => wnum (P (wordOfNat k n)) == wnum y)).getD 0)

omit [NeZero k] in
theorem cubePreimage_apply (P : (Fin k → Bool) → (Fin k → Bool))
    (hP : Function.Bijective P) (y : Fin k → Bool) :
    P (cubePreimage P y) = y := by
  let p : ℕ → Bool := fun n => wnum (P (wordOfNat k n)) == wnum y
  obtain ⟨x, hx⟩ := hP.2 y
  have hex : ∃ j ∈ List.range (2 ^ k), p j = true := by
    refine ⟨wnum x, List.mem_range.mpr (wnum_lt_two_pow x), ?_⟩
    simp [p, wordOfNat_wnum, hx]
  have hs : ((List.range (2 ^ k)).find? p).isSome = true :=
    List.find?_isSome.mpr hex
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hs
  have hjp : p j = true := List.find?_some hj
  have hnum : wnum (P (wordOfNat k j)) = wnum y := by
    simpa only [p, beq_iff_eq] using hjp
  have hword : P (wordOfNat k j) = y := wnum_injective hnum
  change P (wordOfNat k (((List.range (2 ^ k)).find? p).getD 0)) = y
  rw [hj, Option.getD_some]
  exact hword

omit [NeZero k] in
theorem cubePreimage_left (P : (Fin k → Bool) → (Fin k → Bool))
    (hP : Function.Bijective P) (x : Fin k → Bool) :
    cubePreimage P (P x) = x := by
  apply hP.1
  exact cubePreimage_apply P hP (P x)

/-- The perfect matching a bijective window induces at coordinate `j`. Its
inverse is the bounded cube search, so the matching evaluates directly. -/
def windowMatching (j : Fin k) {P : (Fin k → Bool) → (Fin k → Bool)}
    (hP : Function.Bijective P) : Equiv.Perm (Fin k → Bool) where
  toFun x := cubePreimage P (flipCoord j (P x))
  invFun x := cubePreimage P (flipCoord j (P x))
  left_inv x := by
    apply hP.1
    change P (cubePreimage P (flipCoord j
      (P (cubePreimage P (flipCoord j (P x)))))) = P x
    rw [cubePreimage_apply P hP, cubePreimage_apply P hP, flipCoord_involutive]
  right_inv x := by
    apply hP.1
    change P (cubePreimage P (flipCoord j
      (P (cubePreimage P (flipCoord j (P x)))))) = P x
    rw [cubePreimage_apply P hP, cubePreimage_apply P hP, flipCoord_involutive]

omit [NeZero k] in
theorem windowMatching_apply (j : Fin k) {P : (Fin k → Bool) → (Fin k → Bool)}
    (hP : Function.Bijective P) (x : Fin k → Bool) :
    windowMatching j hP x = cubePreimage P (flipCoord j (P x)) := rfl

omit [NeZero k] in
theorem apply_windowMatching (j : Fin k) {P : (Fin k → Bool) → (Fin k → Bool)}
    (hP : Function.Bijective P) (x : Fin k → Bool) :
    P (windowMatching j hP x) = flipCoord j (P x) := by
  rw [windowMatching_apply]
  exact cubePreimage_apply P hP _

omit [NeZero k] in
theorem windowMatching_involutive (j : Fin k) {P : (Fin k → Bool) → (Fin k → Bool)}
    (hP : Function.Bijective P) (x : Fin k → Bool) :
    windowMatching j hP (windowMatching j hP x) = x := by
  have h := apply_windowMatching j hP (windowMatching j hP x)
  rw [apply_windowMatching j hP x, flipCoord_involutive] at h
  exact hP.1 h

omit [NeZero k] in
theorem windowMatching_ne (j : Fin k) {P : (Fin k → Bool) → (Fin k → Bool)}
    (hP : Function.Bijective P) (x : Fin k → Bool) :
    windowMatching j hP x ≠ x := by
  intro hx
  have h := apply_windowMatching j hP x
  rw [hx] at h
  exact flipCoord_ne j (P x) h.symm

/-- A column properly colouring the last-coordinate matching of a bijective
window extends it *forwards* to a bijective window. -/
theorem bijective_stepWord {P : (Fin k → Bool) → (Fin k → Bool)}
    (hP : Function.Bijective P) {c : (Fin k → Bool) → Bool}
    (hc : ∀ x, c (windowMatching (lastBit : Fin k) hP x) ≠ c x) :
    Function.Bijective (fun x => stepWord (P x) (c x)) := by
  classical
  have hinj : Function.Injective (fun x => stepWord (P x) (c x)) := by
    intro x y hxy
    have hshift : ∀ j : Fin k, j ≠ firstBit →
        cyclicShift (P x) j = cyclicShift (P y) j := by
      intro j hj
      have hj' : stepWord (P x) (c x) j = stepWord (P y) (c y) j := congrFun hxy j
      rwa [stepWord_apply_of_ne hj, stepWord_apply_of_ne hj] at hj'
    rcases eq_or_eq_flipCoord (agree_off_lastBit_of_cyclicShift hshift) with hPy | hPy
    · exact hP.1 hPy.symm
    · exfalso
      have hy : y = windowMatching (lastBit : Fin k) hP x := by
        refine hP.1 ?_
        rw [apply_windowMatching _ hP x, hPy]
      have hfirst : c x = c y := by
        have h0 : stepWord (P x) (c x) (firstBit : Fin k) =
            stepWord (P y) (c y) (firstBit : Fin k) := congrFun hxy _
        rwa [stepWord_firstBit, stepWord_firstBit] at h0
      rw [hy] at hfirst
      exact hc x hfirst.symm
  exact (Finite.injective_iff_bijective).mp hinj

/-- A column properly colouring the first-coordinate matching of a bijective
window extends it *backwards* to a bijective window. -/
theorem bijective_unstepWord {Q : (Fin k → Bool) → (Fin k → Bool)}
    (hQ : Function.Bijective Q) {c : (Fin k → Bool) → Bool}
    (hc : ∀ x, c (windowMatching (firstBit : Fin k) hQ x) ≠ c x) :
    Function.Bijective (fun x => unstepWord (Q x) (c x)) := by
  classical
  have hinj : Function.Injective (fun x => unstepWord (Q x) (c x)) := by
    intro x y hxy
    have hoff : ∀ i : Fin k, i ≠ firstBit → Q x i = Q y i := by
      intro i hi
      have hpre : (rotIndex k).symm i ≠ lastBit := by
        intro h
        apply hi
        rw [← Equiv.apply_symm_apply (rotIndex k) i, h]
        apply Fin.ext
        have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
        rw [rotIndex_val]
        show ((k - 1) + 1) % k = (firstBit : Fin k).val
        rw [show k - 1 + 1 = k from by omega, Nat.mod_self]
        rfl
      have hj' : unstepWord (Q x) (c x) ((rotIndex k).symm i) =
          unstepWord (Q y) (c y) ((rotIndex k).symm i) := congrFun hxy _
      rwa [unstepWord_apply_of_ne hpre, unstepWord_apply_of_ne hpre,
        Equiv.apply_symm_apply] at hj'
    rcases eq_or_eq_flipCoord hoff with hQy | hQy
    · exact hQ.1 hQy.symm
    · exfalso
      have hy : y = windowMatching (firstBit : Fin k) hQ x := by
        refine hQ.1 ?_
        rw [apply_windowMatching _ hQ x, hQy]
      have hlast : c x = c y := by
        have h0 : unstepWord (Q x) (c x) (lastBit : Fin k) =
            unstepWord (Q y) (c y) (lastBit : Fin k) := congrFun hxy _
        rwa [unstepWord_lastBit, unstepWord_lastBit] at h0
      rw [hy] at hlast
      exact hc x hlast.symm
  exact (Finite.injective_iff_bijective).mp hinj

/-- The computed common column from the bounded ranks of alternating cycles. -/
def commonColumn {P Q : (Fin k → Bool) → (Fin k → Bool)}
    (hP : Function.Bijective P) (hQ : Function.Bijective Q) :
    (Fin k → Bool) → Bool :=
  let α := windowMatching (lastBit : Fin k) hP
  let β := windowMatching (firstBit : Fin k) hQ
  boundedOrbitColor (wnum (k := k)) (α * β) α

/-- Linial--Tarsi Lemma 3.1: the computed column extends both windows. -/
theorem commonColumn_spec {P Q : (Fin k → Bool) → (Fin k → Bool)}
    (hP : Function.Bijective P) (hQ : Function.Bijective Q) :
    Function.Bijective (fun x => stepWord (P x) (commonColumn hP hQ x)) ∧
    Function.Bijective (fun x => unstepWord (Q x) (commonColumn hP hQ x)) := by
  have ⟨hcP, hcQ⟩ := boundedOrbitColor_separates
    (α := windowMatching (lastBit : Fin k) hP)
    (β := windowMatching (firstBit : Fin k) hQ)
    (wnum (k := k)) (wnum_injective (k := k))
    (windowMatching_involutive _ hP) (windowMatching_involutive _ hQ)
    (windowMatching_ne _ hP) (windowMatching_ne _ hQ)
  exact ⟨bijective_stepWord hP hcP, bijective_unstepWord hQ hcQ⟩

/-- **Linial--Tarsi, Lemma 3.1** (window form).  Two bijective windows can be
extended by one and the same column — the first forwards, the second backwards.
The column is `commonColumn`, whose bounded construction is executable. -/
theorem exists_common_column {P Q : (Fin k → Bool) → (Fin k → Bool)}
    (hP : Function.Bijective P) (hQ : Function.Bijective Q) :
    ∃ c : (Fin k → Bool) → Bool,
      Function.Bijective (fun x => stepWord (P x) (c x)) ∧
      Function.Bijective (fun x => unstepWord (Q x) (c x)) := by
  exact ⟨commonColumn hP hQ, commonColumn_spec hP hQ⟩

/-- The one-window case: every bijective window can be extended forwards. -/
theorem exists_column {P : (Fin k → Bool) → (Fin k → Bool)}
    (hP : Function.Bijective P) :
    ∃ c : (Fin k → Bool) → Bool,
      Function.Bijective (fun x => stepWord (P x) (c x)) :=
  let ⟨c, hc, _⟩ := exists_common_column hP hP
  ⟨c, hc⟩

/-- **One stage from two consecutive windows.**  If `V` is a bijection, `W` is
injective and `W x` is `V x` shifted with the fresh bit `c x`, then the induced
map on words is a single shuffle-exchange stage: the branch function
`w ↦ c (V⁻¹ w) ⊕ w_last` respects the shift tail *precisely because* `W` is
injective. -/
theorem realizesIn_one_of_step {V W : (Fin k → Bool) → (Fin k → Bool)}
    {c : (Fin k → Bool) → Bool} (hV : Function.Bijective V)
    (hW : Function.Injective W)
    (hstep : ∀ x, W x = stepWord (V x) (c x))
    {g : (Fin k → Bool) → (Fin k → Bool)} (hg : ∀ x, g (V x) = W x) :
    RealizesIn k 1 g := by
  classical
  set e : (Fin k → Bool) ≃ (Fin k → Bool) := Equiv.ofBijective V hV with he
  have heV : ∀ x, e x = V x := fun _ => rfl
  refine ⟨[fun w => xor (c (e.symm w)) (w (lastBit : Fin k))], rfl, ?_, ?_⟩
  · intro b hb
    rw [List.mem_singleton.mp hb]
    intro u v huv
    -- `u` and `v` agree off the last coordinate
    have hoff : ∀ i : Fin k, i ≠ lastBit → u i = v i := by
      intro i hi
      have hi1 : (⟨i.val + 1, by
          have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
          have : i.val ≠ k - 1 := by
            intro h
            exact hi (Fin.ext (by simp [lastBit, h]))
          omega⟩ : Fin k) ≠ firstBit := by
        intro h
        have := congrArg Fin.val h
        simp [firstBit] at this
      calc u i = cyclicShift u _ := (cyclicShift_succ_of_ne_last u hi).symm
        _ = cyclicShift v _ := huv _ hi1
        _ = v i := cyclicShift_succ_of_ne_last v hi
    rcases eq_or_eq_flipCoord hoff with hv | hv
    · rw [hv]
    · -- the two windows differ only at the fresh bit, so injectivity flips it
      have hvu : v ≠ u := by
        rw [hv]
        exact flipCoord_ne _ u
      have hne : e.symm u ≠ e.symm v := by
        intro h
        refine hvu ?_
        rw [← e.apply_symm_apply v, ← e.apply_symm_apply u, h]
      have hagree : ∀ j : Fin k, j ≠ firstBit →
          W (e.symm u) j = W (e.symm v) j := by
        intro j hj
        have hVu : V (e.symm u) = u := by rw [← heV]; exact e.apply_symm_apply u
        have hVv : V (e.symm v) = v := by rw [← heV]; exact e.apply_symm_apply v
        rw [hstep, hstep, stepWord_apply_of_ne hj, stepWord_apply_of_ne hj, hVu, hVv]
        exact huv j hj
      have hfirst : W (e.symm u) (firstBit : Fin k) ≠ W (e.symm v) (firstBit : Fin k) := by
        intro hfe
        refine hne (hW ?_)
        funext j
        by_cases hj : j = firstBit
        · subst hj; exact hfe
        · exact hagree j hj
      rw [hstep, hstep, stepWord_firstBit, stepWord_firstBit] at hfirst
      have hulast : v (lastBit : Fin k) = !u (lastBit : Fin k) := by
        rw [hv, flipCoord_self]
      show xor (c (e.symm u)) (u (lastBit : Fin k)) =
        xor (c (e.symm v)) (v (lastBit : Fin k))
      rw [hulast]
      cases hcu : c (e.symm u) <;> cases hcv : c (e.symm v) <;>
        cases hu : u (lastBit : Fin k) <;> simp_all
  · funext w
    have hw : V (e.symm w) = w := by rw [← heV]; exact e.apply_symm_apply w
    have hxor : xor (xor (c (e.symm w)) (w (lastBit : Fin k))) (w (lastBit : Fin k))
        = c (e.symm w) := by
      cases c (e.symm w) <;> cases w (lastBit : Fin k) <;> simp
    show routingWordStep (xor (c (e.symm w)) (w (lastBit : Fin k))) w = g w
    rw [routingWordStep_eq_stepWord, hxor]
    calc stepWord w (c (e.symm w)) = stepWord (V (e.symm w)) (c (e.symm w)) := by rw [hw]
      _ = W (e.symm w) := (hstep _).symm
      _ = g (V (e.symm w)) := (hg _).symm
      _ = g w := by rw [hw]

/-- **The column dictionary.**  A stream of columns whose `k`-windows `win t` are
all bijective realizes, in `m` stages, the permutation carrying the first window
to the last. -/
theorem realizesIn_of_windows {m : ℕ}
    (win : ℕ → (Fin k → Bool) → (Fin k → Bool))
    (col : ℕ → (Fin k → Bool) → Bool)
    (hbij : ∀ t ≤ m, Function.Bijective (win t))
    (hstep : ∀ t < m, ∀ x, win (t + 1) x = stepWord (win t x) (col t x))
    {g : (Fin k → Bool) → (Fin k → Bool)} (hg : ∀ x, g (win 0 x) = win m x) :
    RealizesIn k m g := by
  induction m generalizing win col g with
  | zero =>
      have hid : g = id := by
        funext w
        obtain ⟨x, rfl⟩ := (hbij 0 le_rfl).2 w
        simpa using hg x
      rw [hid]
      exact realizesIn_zero
  | succ m ih =>
      -- the first stage, then the remaining `m` stages of the shifted stream
      have hV := hbij 0 (by omega)
      have hV1 := hbij 1 (by omega)
      set e0 : (Fin k → Bool) ≃ (Fin k → Bool) := Equiv.ofBijective _ hV with he0
      set e1 : (Fin k → Bool) ≃ (Fin k → Bool) := Equiv.ofBijective _ hV1 with he1
      have he0app : ∀ x, e0 x = win 0 x := fun _ => rfl
      have he1app : ∀ x, e1 x = win 1 x := fun _ => rfl
      have hone : RealizesIn k 1 (fun w => win 1 (e0.symm w)) := by
        refine realizesIn_one_of_step hV hV1.1 (fun x => hstep 0 (by omega) x) ?_
        intro x
        show win 1 (e0.symm (win 0 x)) = win 1 x
        congr 1
        exact (show e0.symm (e0 x) = x from e0.symm_apply_apply x)
      have hrest : RealizesIn k m (fun w => win (m + 1) (e1.symm w)) := by
        refine ih (fun t => win (t + 1)) (fun t => col (t + 1))
          (fun t ht => hbij (t + 1) (by omega))
          (fun t _ x => hstep (t + 1) (by omega) x) ?_
        intro x
        show win (m + 1) (e1.symm (win 1 x)) = win (m + 1) x
        congr 1
        exact (show e1.symm (e1 x) = x from e1.symm_apply_apply x)
      have hcomp := hone.comp hrest
      have hfun : (fun w => win (m + 1) (e1.symm (win 1 (e0.symm w)))) = g := by
        funext w
        obtain ⟨x, rfl⟩ := hV.2 w
        have h0 : e0.symm (win 0 x) = x := e0.symm_apply_apply x
        have h1 : e1.symm (win 1 x) = x := e1.symm_apply_apply x
        rw [h0, h1, hg x]
      rw [hfun] at hcomp
      rwa [Nat.add_comm] at hcomp

/-! ### Windows of a column stream -/

/-- The `k`-window of the column stream `C` starting at position `s`: coordinate
`j` of the window holds the column `s + (k - 1 - j)`, so the newest column sits
in `firstBit` and the oldest in `lastBit`. -/
def windowAt (C : ℕ → (Fin k → Bool) → Bool) (s : ℕ) :
    (Fin k → Bool) → (Fin k → Bool) :=
  fun x j => C (s + (k - 1 - j.val)) x

omit [NeZero k] in
theorem windowAt_apply (C : ℕ → (Fin k → Bool) → Bool) (s : ℕ)
    (x : Fin k → Bool) (j : Fin k) :
    windowAt C s x j = C (s + (k - 1 - j.val)) x := rfl

/-- Moving the window one step forward is one shift-register stage. -/
theorem windowAt_succ (C : ℕ → (Fin k → Bool) → Bool) (s : ℕ)
    (x : Fin k → Bool) :
    windowAt C (s + 1) x = stepWord (windowAt C s x) (C (s + k) x) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  funext j
  by_cases hj : j = firstBit
  · subst hj
    rw [stepWord_firstBit, windowAt_apply]
    have hv : (firstBit : Fin k).val = 0 := rfl
    congr 1
    omega
  · have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    rw [stepWord_apply_of_ne hj, cyclicShift_eq_previous _ hj, windowAt_apply,
      windowAt_apply]
    have hjk : j.val < k := j.isLt
    congr 1
    show s + 1 + (k - 1 - j.val) = s + (k - 1 - (j.val - 1))
    omega

/-- Moving the window one step backward is one `unstepWord`. -/
theorem windowAt_unstep (C : ℕ → (Fin k → Bool) → Bool) (s : ℕ)
    (x : Fin k → Bool) :
    windowAt C s x = unstepWord (windowAt C (s + 1) x) (C s x) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  funext j
  by_cases hj : j = lastBit
  · subst hj
    rw [unstepWord_lastBit, windowAt_apply]
    have hv : (lastBit : Fin k).val = k - 1 := rfl
    congr 1
    omega
  · have hjlast : j.val ≠ k - 1 := fun h => hj (Fin.ext (by simp [lastBit, h]))
    have hjk : j.val < k := j.isLt
    have hrot : (rotIndex k j).val = j.val + 1 := by
      rw [rotIndex_val]
      exact Nat.mod_eq_of_lt (by omega)
    rw [unstepWord_apply_of_ne hj, windowAt_apply, windowAt_apply, hrot]
    congr 1
    omega

/-- Two points have the same window exactly when the columns of that window do
not separate them. -/
theorem windowAt_eq_iff (C : ℕ → (Fin k → Bool) → Bool) (s : ℕ)
    (x y : Fin k → Bool) :
    windowAt C s x = windowAt C s y ↔
      ∀ p, s ≤ p → p ≤ s + k - 1 → C p x = C p y := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  constructor
  · intro h p hp1 hp2
    have hlt : s + k - 1 - p < k := by omega
    have := congrFun h ⟨s + k - 1 - p, hlt⟩
    rw [windowAt_apply, windowAt_apply] at this
    have hidx : s + (k - 1 - (s + k - 1 - p)) = p := by omega
    rwa [hidx] at this
  · intro h
    funext j
    have hjk : j.val < k := j.isLt
    rw [windowAt_apply, windowAt_apply]
    exact h _ (by omega) (by omega)

/-! ### Phase 1: the double greedy -/

/-- The state carried by Phase 1 of the Linial--Tarsi construction: the running
`[A|U]`-window, the running `[Uᴿ|B]`-window, and the proofs that both are
bijective. -/
structure LTState (k : ℕ) [NeZero k] where
  /-- The running `[A|U]`-window, grown forwards. -/
  fwd : (Fin k → Bool) → (Fin k → Bool)
  /-- The running `[Uᴿ|B]`-window, grown backwards. -/
  bwd : (Fin k → Bool) → (Fin k → Bool)
  /-- The forward window is balanced. -/
  hfwd : Function.Bijective fwd
  /-- The backward window is balanced. -/
  hbwd : Function.Bijective bwd

/-- The column supplied by Lemma 3.1 (`exists_common_column`) for the current
state: it extends `fwd` forwards and `bwd` backwards, both bijectively. -/
def LTState.col (p : LTState k) : (Fin k → Bool) → Bool :=
  commonColumn p.hfwd p.hbwd

theorem LTState.col_spec (p : LTState k) :
    Function.Bijective (fun x => stepWord (p.fwd x) (p.col x)) ∧
      Function.Bijective (fun x => unstepWord (p.bwd x) (p.col x)) :=
  commonColumn_spec p.hfwd p.hbwd

/-- One Phase-1 step: extend both running windows by the common column. -/
def LTState.next (p : LTState k) : LTState k where
  fwd := fun x => stepWord (p.fwd x) (p.col x)
  bwd := fun x => unstepWord (p.bwd x) (p.col x)
  hfwd := p.col_spec.1
  hbwd := p.col_spec.2

/-- The initial Phase-1 state: the `A`-window is the identity, the `B`-window is
`σ`. -/
def ltInit (σ : Equiv.Perm (Fin k → Bool)) : LTState k where
  fwd := id
  bwd := σ
  hfwd := Function.bijective_id
  hbwd := σ.bijective

/-- The Phase-1 iteration. -/
def ltIter (σ : Equiv.Perm (Fin k → Bool)) (i : ℕ) : LTState k :=
  LTState.next^[i] (ltInit σ)

theorem ltIter_succ (σ : Equiv.Perm (Fin k → Bool)) (i : ℕ) :
    ltIter σ (i + 1) = LTState.next (ltIter σ i) :=
  Function.iterate_succ_apply' _ _ _

/-- The Phase-1 columns, one-based: `ltU σ i` is `u_i`. -/
def ltU (σ : Equiv.Perm (Fin k → Bool)) (i : ℕ) : (Fin k → Bool) → Bool :=
  (ltIter σ (i - 1)).col

theorem ltU_succ (σ : Equiv.Perm (Fin k → Bool)) (i : ℕ) :
    ltU σ (i + 1) = (ltIter σ i).col := rfl

/-- The column stream `[A | U]`: the `k` columns of the identity followed by the
Phase-1 columns.  Column `p < k` of `A` reads coordinate `k - 1 - p`. -/
def ltAU (σ : Equiv.Perm (Fin k → Bool)) (p : ℕ) : (Fin k → Bool) → Bool :=
  fun x => if h : p < k then x ⟨k - 1 - p, by omega⟩ else ltU σ (p - (k - 1)) x

theorem ltAU_of_lt (σ : Equiv.Perm (Fin k → Bool)) {p : ℕ} (hp : p < k)
    (x : Fin k → Bool) : ltAU σ p x = x ⟨k - 1 - p, by omega⟩ := by
  simp only [ltAU, hp, dite_true]

theorem ltAU_of_ge (σ : Equiv.Perm (Fin k → Bool)) {p : ℕ} (hp : k ≤ p)
    (x : Fin k → Bool) : ltAU σ p x = ltU σ (p - (k - 1)) x := by
  have hp' : ¬ p < k := by omega
  simp only [ltAU, hp', dite_false]

/-- The column stream `[Uᴿ | B]`: the Phase-1 columns in reverse order followed
by the `k` columns of `σ`. -/
def ltUB (σ : Equiv.Perm (Fin k → Bool)) (p : ℕ) : (Fin k → Bool) → Bool :=
  fun x => if h : p < k - 1 then ltU σ (k - 1 - p) x
    else σ x ⟨2 * k - 2 - p, by
      have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
      omega⟩

theorem ltUB_of_lt (σ : Equiv.Perm (Fin k → Bool)) {p : ℕ} (hp : p < k - 1)
    (x : Fin k → Bool) : ltUB σ p x = ltU σ (k - 1 - p) x := by
  simp only [ltUB, hp, dite_true]

theorem ltUB_of_ge (σ : Equiv.Perm (Fin k → Bool)) {p : ℕ} (hp : k - 1 ≤ p)
    (x : Fin k → Bool) : ltUB σ p x = σ x ⟨2 * k - 2 - p, by
      have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
      omega⟩ := by
  have hp' : ¬ p < k - 1 := by omega
  simp only [ltUB, hp', dite_false]

/-- Phase 1, forward half: the `i`-th state's forward window is the window of
`[A | U]` at position `i`. -/
theorem ltIter_fwd (σ : Equiv.Perm (Fin k → Bool)) (i : ℕ) :
    (ltIter σ i).fwd = windowAt (ltAU σ) i := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  induction i with
  | zero =>
      funext x j
      have hjk : j.val < k := j.isLt
      show x j = windowAt (ltAU σ) 0 x j
      rw [windowAt_apply, ltAU_of_lt σ (by omega)]
      exact congrArg x (Fin.ext (show j.val = k - 1 - (0 + (k - 1 - j.val)) from by omega))
  | succ i ih =>
      rw [ltIter_succ]
      funext x
      show stepWord ((ltIter σ i).fwd x) ((ltIter σ i).col x) = _
      rw [ih, windowAt_succ]
      congr 1
      rw [ltAU_of_ge σ (by omega), show i + k - (k - 1) = i + 1 by omega, ltU_succ]

/-- Phase 1, backward half: the `i`-th state's backward window is the window of
`[Uᴿ | B]` at position `k - 1 - i`. -/
theorem ltIter_bwd (σ : Equiv.Perm (Fin k → Bool)) :
    ∀ i : ℕ, i ≤ k - 1 → (ltIter σ i).bwd = windowAt (ltUB σ) (k - 1 - i) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  intro i
  induction i with
  | zero =>
      intro _
      funext x j
      have hjk : j.val < k := j.isLt
      show σ x j = windowAt (ltUB σ) (k - 1 - 0) x j
      rw [windowAt_apply, ltUB_of_ge σ (by omega)]
      exact congrArg (σ x)
        (Fin.ext (show j.val = 2 * k - 2 - (k - 1 - 0 + (k - 1 - j.val)) from by omega))
  | succ i ih =>
      intro hi
      rw [ltIter_succ]
      funext x
      show unstepWord ((ltIter σ i).bwd x) ((ltIter σ i).col x) = _
      rw [ih (by omega)]
      rw [windowAt_unstep (ltUB σ) (k - 1 - (i + 1)) x,
        show k - 1 - (i + 1) + 1 = k - 1 - i by omega]
      congr 1
      rw [ltUB_of_lt σ (show k - 1 - (i + 1) < k - 1 by omega),
        show k - 1 - (k - 1 - (i + 1)) = i + 1 by omega, ltU_succ]

/-- Every window of `[A | U]` is balanced. -/
theorem bijective_windowAt_ltAU (σ : Equiv.Perm (Fin k → Bool)) (i : ℕ) :
    Function.Bijective (windowAt (ltAU σ) i) := by
  rw [← ltIter_fwd]
  exact (ltIter σ i).hfwd

/-- Every window of `[Uᴿ | B]` is balanced. -/
theorem bijective_windowAt_ltUB (σ : Equiv.Perm (Fin k → Bool)) {q : ℕ}
    (hq : q ≤ k - 1) : Function.Bijective (windowAt (ltUB σ) q) := by
  have h := ltIter_bwd σ (k - 1 - q) (by omega)
  rw [show k - 1 - (k - 1 - q) = q by omega] at h
  rw [← h]
  exact (ltIter σ (k - 1 - q)).hbwd

/-! ### Phase 2: the fold -/

omit [NeZero k] in
theorem eq_of_xor_eq_xor_right {a b c : Bool} (h : xor a c = xor b c) : a = b := by
  cases c <;> cases a <;> cases b <;> simp_all

omit [NeZero k] in
theorem eq_of_xor_eq_xor_left {a b c : Bool} (h : xor c a = xor c b) : a = b := by
  cases c <;> cases a <;> cases b <;> simp_all

/-- The folded Phase-2 columns.  With `m = k - 1`: `w_i = u_i` for `2 i ≤ m`,
`w_i = u_i + u_{m-i}` for `2 i > m` and `i < m`, and `w_m = u_m + a_k`. -/
def ltW (σ : Equiv.Perm (Fin k → Bool)) (i : ℕ) : (Fin k → Bool) → Bool :=
  fun x => if 2 * i ≤ k - 1 then ltU σ i x
    else if i < k - 1 then xor (ltU σ i x) (ltU σ (k - 1 - i) x)
    else xor (ltU σ i x) (x (firstBit : Fin k))

theorem ltW_of_small (σ : Equiv.Perm (Fin k → Bool)) {i : ℕ}
    (h : 2 * i ≤ k - 1) (x : Fin k → Bool) : ltW σ i x = ltU σ i x := by
  simp only [ltW, h, ite_true]

theorem ltW_of_mid (σ : Equiv.Perm (Fin k → Bool)) {i : ℕ}
    (h1 : k - 1 < 2 * i) (h2 : i < k - 1) (x : Fin k → Bool) :
    ltW σ i x = xor (ltU σ i x) (ltU σ (k - 1 - i) x) := by
  have h1' : ¬ 2 * i ≤ k - 1 := by omega
  simp only [ltW, h1', ite_false, h2, ite_true]

theorem ltW_of_last (σ : Equiv.Perm (Fin k → Bool)) {i : ℕ}
    (h1 : k - 1 < 2 * i) (h2 : ¬ i < k - 1) (x : Fin k → Bool) :
    ltW σ i x = xor (ltU σ i x) (x (firstBit : Fin k)) := by
  have h1' : ¬ 2 * i ≤ k - 1 := by omega
  simp only [ltW, h1', ite_false, h2, ite_false]

/-- The Linial--Tarsi column stream `[A | W | Uᴿ | B]`, of length `4 * k - 2`. -/
def ltCol (σ : Equiv.Perm (Fin k → Bool)) (p : ℕ) : (Fin k → Bool) → Bool :=
  fun x => if h : p < k then x ⟨k - 1 - p, by omega⟩
    else if h2 : p ≤ 2 * k - 2 then ltW σ (p - (k - 1)) x
    else if h3 : p ≤ 3 * k - 3 then ltU σ (3 * k - 2 - p) x
    else σ x ⟨4 * k - 3 - p, by
      have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
      omega⟩

theorem ltCol_A (σ : Equiv.Perm (Fin k → Bool)) {p : ℕ} (hp : p < k)
    (x : Fin k → Bool) : ltCol σ p x = x ⟨k - 1 - p, by omega⟩ := by
  simp only [ltCol, hp, dite_true]

theorem ltCol_W (σ : Equiv.Perm (Fin k → Bool)) {p : ℕ} (hp1 : k ≤ p)
    (hp2 : p ≤ 2 * k - 2) (x : Fin k → Bool) :
    ltCol σ p x = ltW σ (p - (k - 1)) x := by
  have h1 : ¬ p < k := by omega
  simp only [ltCol, h1, dite_false, hp2, dite_true]

theorem ltCol_U (σ : Equiv.Perm (Fin k → Bool)) {p : ℕ} (hp1 : 2 * k - 1 ≤ p)
    (hp2 : p ≤ 3 * k - 3) (x : Fin k → Bool) :
    ltCol σ p x = ltU σ (3 * k - 2 - p) x := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have h1 : ¬ p < k := by omega
  have h2 : ¬ p ≤ 2 * k - 2 := by omega
  simp only [ltCol, h1, dite_false, h2, dite_false, hp2, dite_true]

theorem ltCol_B (σ : Equiv.Perm (Fin k → Bool)) {p : ℕ} (hp : 3 * k - 2 ≤ p)
    (x : Fin k → Bool) : ltCol σ p x = σ x ⟨4 * k - 3 - p, by
      have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
      omega⟩ := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have h1 : ¬ p < k := by omega
  have h2 : ¬ p ≤ 2 * k - 2 := by omega
  have h3 : ¬ p ≤ 3 * k - 3 := by omega
  simp only [ltCol, h1, dite_false, h2, dite_false, h3, dite_false]

/-- Column `k - 1` of the stream is `a_k`, the `firstBit` coordinate. -/
theorem ltCol_ak (σ : Equiv.Perm (Fin k → Bool)) (x : Fin k → Bool) :
    ltCol σ (k - 1) x = x (firstBit : Fin k) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  rw [ltCol_A σ (by omega)]
  exact congrArg x (Fin.ext (show k - 1 - (k - 1) = 0 from by omega))

theorem ltAU_ak (σ : Equiv.Perm (Fin k → Bool)) (x : Fin k → Bool) :
    ltAU σ (k - 1) x = x (firstBit : Fin k) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  rw [ltAU_of_lt σ (by omega)]
  exact congrArg x (Fin.ext (show k - 1 - (k - 1) = 0 from by omega))

/-! ### Recovering the Phase-1 columns from the folded ones -/

/-- **Case (a).**  Inside `[A | W]` the fold is unitriangular: knowing `a_k` and
`w_1, …, w_i` one recovers `u_1, …, u_i`. -/
theorem ltU_eq_of_ltW_prefix (σ : Equiv.Perm (Fin k → Bool)) {i : ℕ}
    {x y : Fin k → Bool}
    (hak : x (firstBit : Fin k) = y (firstBit : Fin k))
    (hw : ∀ l, 1 ≤ l → l ≤ i → ltW σ l x = ltW σ l y) :
    ∀ l, 1 ≤ l → l ≤ i → ltU σ l x = ltU σ l y := by
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro hl1 hli
    have hw' := hw l hl1 hli
    by_cases h1 : 2 * l ≤ k - 1
    · rwa [ltW_of_small σ h1, ltW_of_small σ h1] at hw'
    · by_cases h2 : l < k - 1
      · rw [ltW_of_mid σ (by omega) h2, ltW_of_mid σ (by omega) h2] at hw'
        rw [ih (k - 1 - l) (by omega) (by omega) (by omega)] at hw'
        exact eq_of_xor_eq_xor_right hw'
      · rw [ltW_of_last σ (by omega) h2, ltW_of_last σ (by omega) h2, hak] at hw'
        exact eq_of_xor_eq_xor_right hw'

/-- **Case (b), first half.**  In a window straddling `W | Uᴿ`, the `u_l` with
`2 l ≤ m` are recovered directly. -/
theorem ltU_eq_of_fold_small (σ : Equiv.Perm (Fin k → Bool)) {i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ k - 1) {x y : Fin k → Bool}
    (hw : ∀ l, i ≤ l → l ≤ k - 1 → ltW σ l x = ltW σ l y)
    (hu : ∀ l, k - 1 - i < l → l ≤ k - 1 → ltU σ l x = ltU σ l y) :
    ∀ l, 1 ≤ l → 2 * l ≤ k - 1 → l ≤ k - 1 - i → ltU σ l x = ltU σ l y := by
  intro l hl1 hl2 hl3
  by_cases hli : i ≤ l
  · have hw' := hw l hli (by omega)
    rwa [ltW_of_small σ hl2, ltW_of_small σ hl2] at hw'
  · by_cases hhalf : 2 * l = k - 1
    · exact hu l (by omega) (by omega)
    · have hml : k - 1 - l ≤ k - 1 := by omega
      have hw' := hw (k - 1 - l) (by omega) hml
      have hback : k - 1 - (k - 1 - l) = l := by omega
      rw [ltW_of_mid σ (by omega) (by omega), ltW_of_mid σ (by omega) (by omega),
        hback, hu (k - 1 - l) (by omega) hml] at hw'
      exact eq_of_xor_eq_xor_left hw'

/-- **Case (b).**  A window straddling `W | Uᴿ` determines every `u_l`. -/
theorem ltU_eq_of_fold (σ : Equiv.Perm (Fin k → Bool)) {i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ k - 1) {x y : Fin k → Bool}
    (hw : ∀ l, i ≤ l → l ≤ k - 1 → ltW σ l x = ltW σ l y)
    (hu : ∀ l, k - 1 - i < l → l ≤ k - 1 → ltU σ l x = ltU σ l y) :
    ∀ l, 1 ≤ l → l ≤ k - 1 → ltU σ l x = ltU σ l y := by
  intro l hl1 hl2
  by_cases hbig : k - 1 - i < l
  · exact hu l hbig hl2
  · by_cases hsmall : 2 * l ≤ k - 1
    · exact ltU_eq_of_fold_small σ hi1 hik hw hu l hl1 hsmall (by omega)
      -- the remaining case: `2 l > m`, so `m - l < l` and `m - l ≥ i`
    · have hw' := hw l (by omega) hl2
      rw [ltW_of_mid σ (by omega) (by omega), ltW_of_mid σ (by omega) (by omega),
        ltU_eq_of_fold_small σ hi1 hik hw hu (k - 1 - l) (by omega) (by omega)
          (by omega)] at hw'
      exact eq_of_xor_eq_xor_right hw'

/-- **Case (b), the `a_k` column.**  `w_m = u_m + a_k` recovers `a_k`. -/
theorem firstBit_eq_of_fold (σ : Equiv.Perm (Fin k → Bool)) {i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ k - 1) {x y : Fin k → Bool}
    (hw : ∀ l, i ≤ l → l ≤ k - 1 → ltW σ l x = ltW σ l y)
    (hu : ∀ l, k - 1 - i < l → l ≤ k - 1 → ltU σ l x = ltU σ l y) :
    x (firstBit : Fin k) = y (firstBit : Fin k) := by
  have hw' := hw (k - 1) hik le_rfl
  rw [ltW_of_last σ (by omega) (by omega), ltW_of_last σ (by omega) (by omega),
    hu (k - 1) (by omega) le_rfl] at hw'
  exact eq_of_xor_eq_xor_left hw'

/-! ### The three window ranges of `[A | W | Uᴿ | B]` -/

/-- On the `A` block the folded stream agrees with the Phase-1 stream `[A | U]`. -/
theorem ltCol_eq_ltAU_of_lt (σ : Equiv.Perm (Fin k → Bool)) {p : ℕ} (hp : p < k)
    (x : Fin k → Bool) : ltCol σ p x = ltAU σ p x := by
  rw [ltCol_A σ hp, ltAU_of_lt σ hp]

/-- On the `Uᴿ | B` blocks the folded stream is the Phase-1 stream `[Uᴿ | B]`. -/
theorem ltCol_eq_ltUB (σ : Equiv.Perm (Fin k → Bool)) {p : ℕ}
    (hp : 2 * k - 1 ≤ p) (x : Fin k → Bool) :
    ltCol σ p x = ltUB σ (p - (2 * k - 1)) x := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  by_cases hpc : p ≤ 3 * k - 3
  · rw [ltCol_U σ hp hpc, ltUB_of_lt σ (by omega),
      show k - 1 - (p - (2 * k - 1)) = 3 * k - 2 - p from by omega]
  · rw [ltCol_B σ (by omega), ltUB_of_ge σ (by omega)]
    exact congrArg (σ x)
      (Fin.ext (show 4 * k - 3 - p = 2 * k - 2 - (p - (2 * k - 1)) from by omega))

/-- **Case (c).**  A window of `[A | W | Uᴿ | B]` lying inside `Uᴿ | B` is a
Phase-1 window. -/
theorem windowAt_ltCol_right (σ : Equiv.Perm (Fin k → Bool)) {s : ℕ}
    (hs : 2 * k - 1 ≤ s) :
    windowAt (ltCol σ) s = windowAt (ltUB σ) (s - (2 * k - 1)) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  funext x j
  have hjk : j.val < k := j.isLt
  rw [windowAt_apply, windowAt_apply, ltCol_eq_ltUB σ (by omega),
    show s + (k - 1 - j.val) - (2 * k - 1) = s - (2 * k - 1) + (k - 1 - j.val)
      from by omega]

theorem bijective_windowAt_ltCol_right (σ : Equiv.Perm (Fin k → Bool)) {s : ℕ}
    (hs1 : 2 * k - 1 ≤ s) (hs2 : s ≤ 3 * k - 2) :
    Function.Bijective (windowAt (ltCol σ) s) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  rw [windowAt_ltCol_right σ hs1]
  exact bijective_windowAt_ltUB σ (by omega)

/-- **Case (a).**  A window of `[A | W | Uᴿ | B]` lying inside `A | W` is an
invertible column transform of the Phase-1 window `[A | U]` at the same
position. -/
theorem bijective_windowAt_ltCol_left (σ : Equiv.Perm (Fin k → Bool)) {s : ℕ}
    (hs : s ≤ k - 1) : Function.Bijective (windowAt (ltCol σ) s) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  refine Finite.injective_iff_bijective.mp ?_
  intro x y hxy
  rw [windowAt_eq_iff] at hxy
  have hak : x (firstBit : Fin k) = y (firstBit : Fin k) := by
    have h := hxy (k - 1) (by omega) (by omega)
    rwa [ltCol_ak, ltCol_ak] at h
  have hw : ∀ l, 1 ≤ l → l ≤ s → ltW σ l x = ltW σ l y := by
    intro l hl1 hl2
    have h := hxy (k - 1 + l) (by omega) (by omega)
    rwa [ltCol_W σ (by omega) (by omega), ltCol_W σ (by omega) (by omega),
      show k - 1 + l - (k - 1) = l from by omega] at h
  have hu := ltU_eq_of_ltW_prefix σ hak hw
  have hAU : windowAt (ltAU σ) s x = windowAt (ltAU σ) s y := by
    rw [windowAt_eq_iff]
    intro p hp1 hp2
    by_cases hpk : p < k
    · rw [← ltCol_eq_ltAU_of_lt σ hpk, ← ltCol_eq_ltAU_of_lt σ hpk]
      exact hxy p hp1 hp2
    · rw [ltAU_of_ge σ (by omega), ltAU_of_ge σ (by omega)]
      exact hu (p - (k - 1)) (by omega) (by omega)
  exact (bijective_windowAt_ltAU σ s).1 hAU

/-- **Case (b).**  A window of `[A | W | Uᴿ | B]` straddling `W | Uᴿ` is an
invertible column transform of the Phase-1 window `[a_k, u_1, …, u_m]`. -/
theorem bijective_windowAt_ltCol_mid (σ : Equiv.Perm (Fin k → Bool)) {s : ℕ}
    (hs1 : k ≤ s) (hs2 : s ≤ 2 * k - 2) :
    Function.Bijective (windowAt (ltCol σ) s) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hi1 : 1 ≤ s - (k - 1) := by omega
  have hik : s - (k - 1) ≤ k - 1 := by omega
  refine Finite.injective_iff_bijective.mp ?_
  intro x y hxy
  rw [windowAt_eq_iff] at hxy
  have hw : ∀ l, s - (k - 1) ≤ l → l ≤ k - 1 → ltW σ l x = ltW σ l y := by
    intro l hl1 hl2
    have h := hxy (k - 1 + l) (by omega) (by omega)
    rwa [ltCol_W σ (by omega) (by omega), ltCol_W σ (by omega) (by omega),
      show k - 1 + l - (k - 1) = l from by omega] at h
  have hu : ∀ l, k - 1 - (s - (k - 1)) < l → l ≤ k - 1 →
      ltU σ l x = ltU σ l y := by
    intro l hl1 hl2
    have h := hxy (3 * k - 2 - l) (by omega) (by omega)
    rwa [ltCol_U σ (by omega) (by omega), ltCol_U σ (by omega) (by omega),
      show 3 * k - 2 - (3 * k - 2 - l) = l from by omega] at h
  have huall := ltU_eq_of_fold σ hi1 hik hw hu
  have hak := firstBit_eq_of_fold σ hi1 hik hw hu
  have hAU : windowAt (ltAU σ) (k - 1) x = windowAt (ltAU σ) (k - 1) y := by
    rw [windowAt_eq_iff]
    intro p hp1 hp2
    by_cases hpk : p < k
    · rw [show p = k - 1 from by omega, ltAU_ak, ltAU_ak]
      exact hak
    · rw [ltAU_of_ge σ (by omega), ltAU_of_ge σ (by omega)]
      exact huall (p - (k - 1)) (by omega) (by omega)
  exact (bijective_windowAt_ltAU σ (k - 1)).1 hAU

/-- **Linial--Tarsi interpolation.**

*Statement.*  For every permutation `σ` of the cube there is a stream of columns
`col 0, col 1, …` whose windows `win t` (the `k` most recent columns, newest in
coordinate `firstBit`) are **all bijections**, with `win 0 = id` and
`win (3k-2) = σ`.  By `realizesIn_of_windows` this is exactly
"`σ` is routed by `3 * k - 2` shuffle-exchange stages", i.e. the rearrangeability
of the `(3k-2)`-stage shuffle-exchange network — better than Parker's `3k` and
than Wu--Feng's `3k - 1`, and all this file needs.

*Reference.*  N. Linial and M. Tarsi, *Interpolation between bases and the
shuffle-exchange network*, European J. Combin. **10** (1989) 29–39: Lemma 3.1 and
Theorem 3.2.  In their language a window is a *balanced* `N × k` 0-1 matrix and
the statement is: for balanced `A`, `B` there is a `(2k-2)`-column matrix `M`
with every `k`-window of `[A | M | B]` balanced.

*The construction*, formalized above (write `m = k - 1`, `A = [a_1, …, a_k]` for
the columns of `x` and `B = [b_1, …, b_k]` for those of `σ x`; `ltCol` is the
resulting stream `[A | W | Uᴿ | B]` of `4k - 2` columns, so `3k - 2` stages).

1. **Lemma 3.1 (the engine).**  `exists_common_column`: for bijective windows
   `P`, `Q` there is one column `c` extending `P` forwards (`stepWord`) and `Q`
   backwards (`unstepWord`), both bijectively.  The two windows induce the
   fixed-point-free involutions `windowMatching lastBit hP` and
   `windowMatching firstBit hQ` — flip the coordinate about to be discarded and
   pull back — a column extends a window iff it 2-colours that involution
   (`bijective_stepWord`, `bijective_unstepWord`), and the union of two
   fixed-point-free involutions is 2-colourable
   (`boundedOrbitColor_separates`, the same lemma that drives the Beneš looping
   decomposition `exists_benes_split`).
2. **Phase 1 (double greedy).**  `LTState.next` iterates Lemma 3.1 from
   `ltInit σ` (forward window `id`, backward window `σ`), producing columns
   `u_1, …, u_m` (`ltU`) that agree with *both* the running `[A|U]`-window and
   the running `[Uᴿ|B]`-window: `ltIter_fwd` and `ltIter_bwd` identify the two
   running windows with `windowAt (ltAU σ)` and `windowAt (ltUB σ)`, so every
   window of `[A | U]` and of `[Uᴿ | B]` is balanced
   (`bijective_windowAt_ltAU`, `bijective_windowAt_ltUB`).  Balancedness is
   invariant under permuting columns, which is what lets the same `U` serve both
   sides.
3. **Phase 2 (the fold).**  `[A | U | Uᴿ | B]` is *not* balanced (a window
   straddling `U | Uᴿ` repeats a column), so `ltW` replaces `U` by
   `w_i = u_i` for `2i ≤ m`, `w_i = u_i + u_{m-i}` for `2i > m` and `i < m`, and
   `w_m = u_m + a_k`.
4. **Why it works.**  Balancedness is preserved by invertible column transforms,
   which here take the form "recover the Phase-1 columns from the folded ones":
   `ltU_eq_of_ltW_prefix` for a window inside `[A | W]` (unitriangular: `u_j` is
   `w_j` corrected by `u_{m-j}` with `m - j < j`, or by `a_k`), and
   `ltU_eq_of_fold` together with `firstBit_eq_of_fold` for a window straddling
   `W | Uᴿ` (pair up `{l, m-l}`: one of `w_l`, `w_{m-l}` is always available, as
   is one of `u_l`, `u_{m-l}`).  Windows inside `[Uᴿ | B]` are Phase 1's
   (`windowAt_ltCol_right`).  The three ranges are
   `bijective_windowAt_ltCol_left`, `_mid` and `_right`. -/
theorem exists_windowSeq (σ : Equiv.Perm (Fin k → Bool)) :
    ∃ (win : ℕ → (Fin k → Bool) → (Fin k → Bool))
      (col : ℕ → (Fin k → Bool) → Bool),
      win 0 = id ∧ (∀ x, win (3 * k - 2) x = σ x) ∧
      (∀ t ≤ 3 * k - 2, Function.Bijective (win t)) ∧
      (∀ t < 3 * k - 2, ∀ x, win (t + 1) x = stepWord (win t x) (col t x)) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  refine ⟨fun t => windowAt (ltCol σ) t, fun t => ltCol σ (t + k), ?_, ?_, ?_, ?_⟩
  · funext x j
    have hjk : j.val < k := j.isLt
    show windowAt (ltCol σ) 0 x j = x j
    rw [windowAt_apply, ltCol_A σ (by omega)]
    exact congrArg x
      (Fin.ext (show k - 1 - (0 + (k - 1 - j.val)) = j.val from by omega))
  · intro x
    have h := congrFun (windowAt_ltCol_right σ (s := 3 * k - 2) (by omega)) x
    rw [show 3 * k - 2 - (2 * k - 1) = k - 1 from by omega] at h
    have hb : (⇑σ : (Fin k → Bool) → (Fin k → Bool)) =
        windowAt (ltUB σ) (k - 1 - 0) := ltIter_bwd σ 0 (by omega)
    rw [show k - 1 - 0 = k - 1 from by omega] at hb
    show windowAt (ltCol σ) (3 * k - 2) x = σ x
    rw [h, ← hb]
  · intro t ht
    show Function.Bijective (windowAt (ltCol σ) t)
    by_cases h1 : t ≤ k - 1
    · exact bijective_windowAt_ltCol_left σ h1
    · by_cases h2 : t ≤ 2 * k - 2
      · exact bijective_windowAt_ltCol_mid σ (by omega) h2
      · exact bijective_windowAt_ltCol_right σ (by omega) ht
  · intro t _ x
    exact windowAt_succ (ltCol σ) t x

/-- **The Linial--Tarsi bound**: every permutation of the cube is routed by
`3 * k - 2` shuffle-exchange stages. -/
theorem realizesIn_linialTarsi (σ : Equiv.Perm (Fin k → Bool)) :
    RealizesIn k (3 * k - 2) σ := by
  obtain ⟨win, col, h0, hm, hbij, hstep⟩ := exists_windowSeq σ
  refine realizesIn_of_windows win col hbij hstep ?_
  intro x
  rw [h0]
  exact (hm x).symm

/-- **Rearrangeability of the three-pass shuffle-exchange network.**  `3 * k`
stages suffice, because `3 * k - 2` already do (`realizesIn_linialTarsi`) and
`realizesIn_of_forall_of_le` pads any schedule with idle shift stages. -/
theorem exists_realizesIn_omega_three_passes (k : ℕ) [NeZero k]
    (σ : Equiv.Perm (Fin k → Bool)) : RealizesIn k (3 * k) σ :=
  realizesIn_of_forall_of_le (fun τ => realizesIn_linialTarsi τ) (by omega) σ

end Columns

/-- Every permutation of the words is realized by a schedule of exactly `m`
tail-respecting stages once `m` exceeds the paper's `5 * k` routing budget. -/
theorem exists_tailRespectingSchedule {k m : ℕ} [NeZero k] [NeZero m]
    (hm : 5 * k < m) (σ : Equiv.Perm (Fin k → Bool)) : RealizesIn k m σ :=
  realizesIn_of_forall_of_le (exists_realizesIn_omega_three_passes k)
    (by omega) σ

end

end
end PCP.BenSassonSudan
