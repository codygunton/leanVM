module

public import ProverX64V3Clmul.Whir.Chunks.Contract
public import ProverAsm.Runtime.X64.CallRule

/-!
# Example states of WHIR's chunk jobs

A job's precondition is a long conjunction, so each job shows a state that meets it. Here is how such a state is made: one array of words from `exB`, which
holds the chain, the closure's data, the buffer and the stack, and one table of bytes at a label above `2^20`.

- `exMem`, `exM`: the memory and the machine. `ex_word`, `ex_bytes`, `ex_mapped`, `ex_label`: what it holds, each by a check of the array.
- `in_ex`: a range of it, by its numbers.
-/

namespace ProverX64V3Clmul.Whir.ChunkWalk

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

/-- The array's address. -/
def exB : Nat := 0x10000

/-- The place of the array's byte `o`. -/
abbrev exP (o : Nat) : BitVec 64 := BitVec.ofNat 64 (exB + o)

/-- Byte `i` of the words `ws`. -/
def exByte (ws : List Nat) (i : Nat) : UInt8 := UInt8.ofNat (ws.getD (i / 8) 0 / 256 ^ (i % 8))

def exMem (ws : List Nat) (l : BitVec 64) (bs : List UInt8) : DataMem :=
  writeBytes (writeBytes ∅ (exP 0) (exByte ws) (8 * ws.length)) l (fun i ↦ bs.getD i 0) bs.length

/-- The machine at a claim's entry: the chunks `s` to `e`, the environment at `data`, RSP at byte `sp` of the array. -/
def exM (ws : List Nat) (l : BitVec 64) (bs : List UInt8) (sp s e : Nat) : MachineData :=
  { regs := { rsp := UInt64.ofBitVec (exP sp), rdi := UInt64.ofBitVec (exP 0), rsi := UInt64.ofBitVec (BitVec.ofNat 64 s),
              rdx := UInt64.ofBitVec (BitVec.ofNat 64 e) },
    dmem := exMem ws l bs, fsBase := 0 }

/-- The bytes `bs'` are in the array from byte `o`. -/
def holds (ws : List Nat) (o : Nat) (bs' : List UInt8) : Bool :=
  (List.range bs'.length).all fun i ↦ Nat.blt (o + i) (8 * ws.length) && exByte ws (o + i) == bs'.getD i 0

end

public section

variable {ws : List Nat} {l : BitVec 64} {bs : List UInt8}

theorem in_ex {o n : Nat} (h : exB + o + n ≤ 2 ^ 64) (hn : 0 < n) {p : BitVec 64} : InRange (exP o) n p ↔ exB + o ≤ p.toNat ∧ p.toNat < exB + o + n := by
  have e : (exP o).toNat = exB + o := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [inRange_iff (by omega), e]

theorem ex_label (hb : l.toNat + bs.length ≤ 2 ^ 64) : BytesAt (exMem ws l bs) l bs := fun i hi ↦ by
  rw [exMem, get?_writeBytes _ _ _ _ _ (by omega), toNat_add_ofNat_sub l (by omega), ite_eq_left hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

section
variable (hw : exB + 8 * ws.length ≤ 2 ^ 20) (hl : 2 ^ 20 ≤ l.toNat) (hb : l.toNat + bs.length ≤ 2 ^ 64)
include hw hl hb

theorem ex_get {i : Nat} (hi : i < 8 * ws.length) : (exMem ws l bs).get? (exP i) = some (exByte ws i) := by
  have e : (exP i).toNat = exB + i := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have e0 : (exP 0).toNat = exB + 0 := rfl
  have h1 : (exP i - l).toNat = 2 ^ 64 - l.toNat + (exB + i) := by
    rw [BitVec.toNat_sub, e]; have := l.isLt; omega
  have h2 : (exP i - exP 0).toNat = i := by rw [BitVec.toNat_sub, e, e0]; omega
  rw [exMem, get?_writeBytes _ _ _ _ _ (by omega), h1, ite_eq_right (by omega), get?_writeBytes _ _ _ _ _ (by omega), h2, ite_eq_left hi]

theorem ex_bytes {o : Nat} {bs' : List UInt8} (h : holds ws o bs' = true) : BytesAt (exMem ws l bs) (exP o) bs' := fun i hi ↦ by
  have h1 := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  rw [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at h1
  rw [show exP o + BitVec.ofNat 64 i = exP (o + i) by rw [← BitVec.ofNat_add, Nat.add_assoc], ex_get hw hl hb h1.1, h1.2]
  rfl

theorem ex_mapped {o n : Nat} (h : o + n ≤ 8 * ws.length) : Mapped (exMem ws l bs) (exP o) n := fun i hi ↦ by
  rw [show exP o + BitVec.ofNat 64 i = exP (o + i) by rw [← BitVec.ofNat_add, Nat.add_assoc], ex_get hw hl hb (by omega)]
  rfl

theorem ex_word {s v : Nat} (hs : s < ws.length) (h : ws.getD s 0 = v) (hv : v < 2 ^ 64) : WordAt (exMem ws l bs) (exP (8 * s)) 8 v := by
  refine wordAt_of_digits hv fun i hi ↦ ?_
  rw [show exP (8 * s) + BitVec.ofNat 64 i = exP (8 * s + i) by rw [← BitVec.ofNat_add, Nat.add_assoc], ex_get hw hl hb (by omega), exByte,
    show (8 * s + i) / 8 = s by omega, show (8 * s + i) % 8 = i by omega, h]

end

end

end ProverX64V3Clmul.Whir.ChunkWalk
