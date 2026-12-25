module

public import ProverAsm.Witness.Commit

/-!
# The witness writing sink's heap off the entry ranges

`jobHeap_entryOff`: at `transform_pre`'s entry `sTr`, the witness sink's heap (`jobHeap`, the live block of `8`
bytes at `0x61000`) holds no byte of the entry ranges that the held hypothesis `HoEntryHeapOff` (fix (A)'s entry
clause, the part `TransformPre` does not give) names: the dispatcher's `IN_TASK` byte (`0x37100`), the statics a
dispatch reads (`TOPOLOGY` at `0x2000`, `POOL` at `0x3000`, the worker's cell at `0x6000`, `GLOBAL_PANIC_COUNT` at
`0x6008`), the stack argument (`0x720010`), the window's header (`0x30000`), the table's header (`0x10000`), the
source (`0x32000`), the result (`0x36000`) and the sink's `call` slot (`0x35028`). Concrete address checks, a byte
of the block at a time.
-/

@[expose] public section

namespace ProverAsm.Witness.Commit

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

/-- **The witness sink's heap at `transform`'s entry is off the held entry ranges.** -/
theorem jobHeap_entryOff : ∀ q, HeapAt jobHeap sTr.dmem q →
    q ≠ scr.tbs 0 + addrOf inTaskDtpoffLabel ∧
      ¬ (InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨
        InRange (0x6000 : BitVec 64) 8 q ∨ InRange (addrOf globalPanicCountLabel) 8 q) ∧
      ¬ (InRange (off (rspOf sTr) 8) 8 q ∨ InRange (reg sTr .rdx) 33 q ∨ InRange (reg sTr .rsi) 48 q ∨
        InRange (reg sTr .r8) 32 q ∨ InRange (reg sTr .rdi) 48 q) ∧
      ¬ InRange (aTr.sink.vtable + BitVec.ofNat 64 vtableCall) 8 q := by
  rintro q ⟨b, hb, hin⟩
  rw [show jobHeap sTr.dmem = [(0x61000, 8)] from rfl, List.mem_singleton] at hb
  subst hb
  have hi : (q - 0x61000).toNat < 8 := hin
  have hq : q = 0x61000 + BitVec.ofNat 64 (q - 0x61000).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  generalize (q - 0x61000).toNat = i at hq hi
  subst hq
  simp only [InRange]
  interval_cases i <;> decide +kernel

end ProverAsm.Witness.Commit
