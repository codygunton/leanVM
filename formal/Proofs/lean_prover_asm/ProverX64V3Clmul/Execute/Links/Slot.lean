module

public import ProverX64V3Clmul.Execute.Links.Probe

/-!
# `link` (x86-64): the insert slot's search on the machine

`slot_spec`: from the search's first group (`slot`) for the hash `h` in `hR`, the machine reaches the
writes (`put`) with RDX `findInsertSlot`'s bucket and RSI its control byte (`SlotDone`), memory and
the registers of `Lay.sk` kept. A slot found through a small table's trailing bytes is full: the
fix-up takes the lowest special byte of the group at the control bytes (`RawTable.fixup`). As
`Segment::over`'s, for any copy `L`.
-/

namespace ProverX64V3Clmul.Execute.Links

open NativeRustcX64 NativeRustcX64.Sym

open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable

open ProverAsm.Runtime (WordAt)

open ProverX64V3Clmul.Pool.Fixups (ctz_spec load0_eval and_mask_mod)

@[expose] public section

/-- **The search's facts at `st`**, the frame at `F`, `self` at `a`, the table `t` (control bytes at
`ctrl`, 16-aligned): RSP, R14; RAX `ctrl`, RCX the mask; the control bytes in memory, each group
apart from the frame and `self`; a bucket not full. -/
structure SlotAt {K V : Type} (L : Lay) (F a ctrl : BitVec 64) (t : RawTable K V)
    (st : MachineData) : Prop where
  base : Base F a L.sz st.dmem
  rsp : rspOf st = F + 8#64
  r14 : reg st .r14 = a
  rax : reg st .rax = ctrl
  rcx : reg st .rcx = BitVec.ofNat 64 t.mask
  ctrlB : ∀ j < t.mask + 16, st.dmem.get? (ctrl + BitVec.ofNat 64 j) = some (t.ctrl j)
  grpR : ∀ pos ≤ t.mask, Off F a L.sz st.dmem (ctrl + BitVec.ofNat 64 pos) 16
  align : ctrl.toNat % 16 = 0
  shape : t.Shape
  notFull : ∃ e ≤ t.mask, ¬ t.Full e
  maskLt : t.mask < 2 ^ 64

end

public section

variable {K V : Type} {L : Lay} {F a ctrl : BitVec 64} {t : RawTable K V} {st0 st : MachineData}

variable [Host] {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {k : Nat}

end

end ProverX64V3Clmul.Execute.Links
