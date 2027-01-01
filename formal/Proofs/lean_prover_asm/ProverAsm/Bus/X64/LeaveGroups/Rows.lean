module

public import ProverAsm.Bus.X64.LeaveGroups.Facts
public import ProverAsm.Bus.X64.ProductsInto.Facts
import all ProverAsm.Contract.Bus.Lanes

/-!
# `leave_groups`: the rows it writes

- `x4_byte`, `group_byte`: an `F192x4`'s bytes at the field library's lanes (`Closure.lanes`) are its lanes' limbs,
  lane `i` of limb `k` the word `32 k + 8 i`; so byte `t` of limb `k` of lane `p` of a group's `F192x8` `j` is at
  `192 j + 96 (p / 4) + 32 k + 8 (p % 4) + t`, the byte the code's copy moves to row `64 g + j + 8 p`;
- `rowOf`, `rowOf_eq`: the model's rows (`Vertical.toRows`), row `i` of group `i / 64`: the identity where the runs
  cover the group, else lane `i % 64 / 8` of the group's `F192x8` `i % 8`.
-/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Statement.Commit
open ProverAsm.Contract.Bus.Callees ProverAsm.FieldLanes ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.ProductsInto (limbW)

@[expose] public section

/-- Row `i` of the model's rows. -/
def rowOf (ly : Layer) (i : Nat) : E := (ProverAsm.Model.Gkr.Vertical.toRows ly.groups ly.ones).getD i 0

end

public section

theorem toRows_size (ly : Layer) :
    (ProverAsm.Model.Gkr.Vertical.toRows ly.groups ly.ones).size = 64 * ly.groups.size := by
  simp only [ProverAsm.Model.Gkr.Vertical.toRows, Array.size_ofFn]
  rfl

/-- **Row `i` of the model's rows.** -/
theorem rowOf_eq (ly : Layer) {i : Nat} (hi : i < 64 * ly.groups.size) :
    rowOf ly i = if ProverAsm.Model.Gkr.Vertical.covered ly.ones (16 * (i / 64)) (16 * (i / 64) + 16) then 1
      else ProverAsm.Model.Gkr.Vertical.written ly.groups (i / 64) ⟨i % 8, by omega⟩ ⟨i % 64 / 8, by omega⟩ := by
  unfold rowOf ProverAsm.Model.Gkr.Vertical.toRows
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  split
  · rfl
  · exact absurd hi ‹_›

/-- A written group's `F192x8`s. -/
theorem written_some {gs : Array (Option ProverAsm.Model.Gkr.Vertical.Group)} {g : Nat} (hg : g < gs.size)
    {grp : ProverAsm.Model.Gkr.Vertical.Group} (h : gs[g] = some grp) :
    ProverAsm.Model.Gkr.Vertical.written gs g = grp := by
  simp [ProverAsm.Model.Gkr.Vertical.written, Array.getElem?_eq_getElem hg, h]

theorem byte_arith (r i t : Nat) (ht : t < 8) :
    r / 2 ^ (8 * (8 * i + t)) % 256 = r / 2 ^ (64 * i) % 2 ^ 64 / 2 ^ (8 * t) % 256 := by
  have e : 2 ^ 64 = 2 ^ (8 * t) * 2 ^ (64 - 8 * t) := by rw [← Nat.pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← Nat.pow_add,
    show 64 * i + 8 * t = 8 * (8 * i + t) by omega]
  refine (Nat.mod_mod_of_dvd _ ?_).symm
  exact ⟨2 ^ (64 - 8 * t - 8), by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]; congr 1; omega⟩

/-- Byte `8 i + t` of a 256-bit register's 32 bytes: byte `t` of its lane `i`. -/
theorem toBytes32_getElem? (r : BitVec 256) {i t : Nat} (hi : i < 4) (ht : t < 8) :
    (Int.toBytes 32 (r.toNat : Int))[8 * i + t]? = some (byteOf (r.lane 64 i) t) := by
  rw [toBytes_getElem? 32 _ _ (by omega), byteOf_mod]
  congr 2
  simp only [BitVec.lane, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [← byte_arith _ _ _ ht]
  have h1 : (2 : Int) ^ (8 * (8 * i + t)) = ((2 ^ (8 * (8 * i + t)) : Nat) : Int) := by norm_cast
  rw [h1, ← Int.natCast_ediv]
  omega

/-- **An `F192x4`'s bytes, at the field library's lanes**: byte `t` of limb `k` of lane `i` at `32 k + 8 i + t`. -/
theorem x4_byte {d : DataMem} {a : BitVec 64} {v : Fin 4 → E} (h : X4At d a v) {k i t : Nat} (hk : k < 3)
    (hi : i < 4) (ht : t < 8) :
    d.get? (a + BitVec.ofNat 64 (32 * k + (8 * i + t))) = some (byteOf (limbW (v ⟨i, hi⟩) ⟨k, hk⟩) t) := by
  obtain ⟨x, hb, hv⟩ := h
  have hl := regBytes_length x.regs
  rw [hb _ (by rw [hl]; omega), ← List.getElem?_eq_getElem, ← hv]
  have hx : limbW (x.get ⟨i, hi⟩) ⟨k, hk⟩ = (x.regs ⟨k, hk⟩).lane 64 i := by
    simp only [limbW, F192x4.get]
    interval_cases k <;> rfl
  rw [hx]
  have l32 : ∀ r : BitVec 256, (Int.toBytes 32 (r.toNat : Int)).length = 32 := fun _ ↦ Int.toBytes_length _ _
  unfold regBytes
  interval_cases k
  · rw [List.getElem?_append_left (by rw [List.length_append, l32, l32]; omega),
      List.getElem?_append_left (by rw [l32]; omega), Nat.mul_zero, Nat.zero_add]
    exact toBytes32_getElem? _ hi ht
  · rw [List.getElem?_append_left (by rw [List.length_append, l32, l32]; omega),
      List.getElem?_append_right (by rw [l32]; omega), l32, show 32 * 1 + (8 * i + t) - 32 = 8 * i + t by omega]
    exact toBytes32_getElem? _ hi ht
  · rw [List.getElem?_append_right (by rw [List.length_append, l32, l32]; omega), List.length_append, l32, l32,
      show 32 * 2 + (8 * i + t) - (32 + 32) = 8 * i + t by omega]
    exact toBytes32_getElem? _ hi ht

/-- **A group's bytes, at the field library's lanes**: byte `t` of limb `k` of lane `p` of its `F192x8` `j` at
`192 j + 96 (p / 4) + 32 k + 8 (p % 4) + t`. -/
theorem group_byte {d : DataMem} {a : BitVec 64} {grp : ProverAsm.Model.Gkr.Vertical.Group}
    (h : GroupAt d a (some grp)) {j p k t : Nat} (hj : j < 8) (hp : p < 8) (hk : k < 3) (ht : t < 8) :
    d.get? (a + BitVec.ofNat 64 (192 * j + (96 * (p / 4) + (32 * k + (8 * (p % 4) + t))))) =
      some (byteOf (limbW (grp ⟨j, hj⟩ ⟨p, hp⟩) ⟨k, hk⟩) t) := by
  obtain ⟨h0, h1⟩ := h ⟨j, hj⟩
  have hv : ∀ q (hq : q < 8), (fun q ↦ if h : q < 8 then grp ⟨j, hj⟩ ⟨q, h⟩ else (0 : E)) q = grp ⟨j, hj⟩ ⟨q, hq⟩ :=
    fun q hq ↦ by simp [hq]
  rcases Nat.lt_or_ge p 4 with hp4 | hp4
  · have := x4_byte h0 hk (i := p) hp4 ht
    simp only [off, hv p hp] at this
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
    rw [show p / 4 = 0 by omega, show p % 4 = p by omega]
    simpa using this
  · have := x4_byte h1 hk (i := p - 4) (by omega) ht
    simp only [off, show 4 + (p - 4) = p by omega, hv p hp] at this
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at this
    rw [show p / 4 = 1 by omega, show p % 4 = p - 4 by omega, Nat.mul_one]
    exact this

end

end ProverAsm.Bus.X64.LeaveGroups
