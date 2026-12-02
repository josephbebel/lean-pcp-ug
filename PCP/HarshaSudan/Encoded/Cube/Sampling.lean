import PCP.HarshaSudan.Encoded.Cube.Schedule
import PCP.HarshaSudan.Encoded.PrimeField.Sampler

/-!
# The cube point-space cap

`compressionPointCapProgram` supplies a unary bound on the size of `(ZMod q)^N`.
The bound is polynomial in the answer width by the randomness budget of the field schedule.
-/

namespace PCP.HarshaSudan
open AroraSudan

/-- If `N·⌈log₂ q⌉ ≤ K·max floor ⌈log₂ (a+2)⌉`, then `q^N ≤ (a+2)^(2K(floor+1))`: a randomness
budget linear in `⌈log₂ (a+2)⌉` bounds the whole space `(ZMod q)^N` by a fixed polynomial in `a`. -/
theorem primePoint_card_le_polynomial (q N K floor a : ℕ)
    (hbudget : N*Nat.clog 2 q ≤ K*max floor (Nat.clog 2 (a+2))) :
    q^N ≤ (a+2)^(2*K*(floor+1)) := by
  let L := Nat.clog 2 (a+2)
  let M := max floor L
  have hL : 0 < L := Nat.clog_pos (by decide) (by omega)
  have hM : M ≤ (floor+1)*L := by
    have hh : M ≤ floor+L := by dsimp only [M]; omega
    nlinarith
  have hpow : 2^L ≤ (a+2)^2 := by
    have hh := two_pow_clog_le (a+2) (by omega)
    dsimp only [L]
    nlinarith
  calc
    q^N ≤ (2^(Nat.clog 2 q))^N := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) q) N
    _ = 2^(N*Nat.clog 2 q) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ 2^(K*M) := Nat.pow_le_pow_right (by decide) hbudget
    _ ≤ 2^(K*((floor+1)*L)) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hM)
    _ = (2^L)^(K*(floor+1)) := by rw [← pow_mul]; congr 1; ring
    _ ≤ ((a+2)^2)^(K*(floor+1)) := Nat.pow_le_pow_left hpow _
    _ = (a+2)^(2*K*(floor+1)) := by rw [← pow_mul]; congr 1; ring


/-- For every number `p` of provers and `floor ≥ 4`, the whole point space `(ZMod q)^m` of the
computed field, `m = 8·mv + 1`, has at most as many points as the cap `compressionPointCapProgram`
allows. -/
theorem compressionPointCapProgram_covers (p z floor c₀ c₁ : ℕ) (ρ : ℝ)
    (hfloor : 4≤floor) (a : List Bool) :
    let M := max floor (Nat.clog 2 (a.length+2))
    let b := Nat.clog 2 M
    let mv := (z+6)*(M/b)+1
    (compressionCubeFieldProgram p z floor c₀ c₁ ρ a).length^(4*mv+4*mv+1) ≤
      (compressionPointCapProgram p z floor c₀ c₁ ρ a).length := by
  let M := max floor (Nat.clog 2 (a.length+2))
  let b := Nat.clog 2 M
  let mv := (z+6)*(M/b)+1
  let q := (compressionCubeFieldProgram p z floor c₀ c₁ ρ a).length
  let A := 1+Nat.clog 2 (compressionFieldCoefficient c₁ ρ)+
    (c₁+2)*(Nat.clog 2 (p+c₀+3000*(z+8)+10)+3)
  let B := 3*(c₁+2)
  let S := 8*(z+6)+9
  have hM : 4≤M := hfloor.trans (le_max_left _ _)
  have hbM : b≤M := Nat.clog_le_of_le_pow (Nat.le_of_lt (Nat.lt_two_pow_self (n := M)))
  have hm : 8*mv+1≤S*M := by
    have hmain := Nat.mul_le_mul_left (8*(z+6)) (Nat.div_le_self M b)
    dsimp only [mv,S]
    nlinarith only [hmain,hM]
  have hmb : (8*mv+1)*b≤S*M := by
    have hmain := Nat.mul_le_mul_left (8*(z+6)) (Nat.div_mul_le_self M b)
    have hconst := Nat.mul_le_mul_left 9 hbM
    dsimp only [mv,S]
    nlinarith only [hmain,hconst]
  have hq : Nat.clog 2 q≤A+B*b := compressionCubeFieldProgram_clog p z floor c₀ c₁ ρ hfloor a
  have hbudget : (4*mv+4*mv+1)*Nat.clog 2 q≤compressionPointCoefficient p z c₀ c₁ ρ*M := by
    have hdim : 4*mv+4*mv+1=8*mv+1 := by omega
    rw [hdim]
    calc
      (8*mv+1)*Nat.clog 2 q≤(8*mv+1)*(A+B*b) := Nat.mul_le_mul_left _ hq
      _=(8*mv+1)*A+((8*mv+1)*b)*B := by ring
      _≤(S*M)*A+(S*M)*B := Nat.add_le_add (Nat.mul_le_mul_right A hm) (Nat.mul_le_mul_right B hmb)
      _=compressionPointCoefficient p z c₀ c₁ ρ*M := by dsimp only [compressionPointCoefficient,A,B,S]; ring
  rw [compressionPointCapProgram,List.length_replicate]
  exact primePoint_card_le_polynomial q (4*mv+4*mv+1) _ floor a.length hbudget

end PCP.HarshaSudan
