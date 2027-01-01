module

public import ProverX64V3Clmul.Runtime.Threads.Start.Frame
public import Elf.X64.Sym
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Runtime.SpawnHooksDrop
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.SpawnHooksDrop
public import Bridge.ProverX64V3Clmul.Code.Runtime.DropBoxFnOnceSlice
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.DropBoxFnOnceSlice

/-!
# The spawn hooks' two callees, whole (threads, a thread's start)

The spawn hooks call two functions of the program (`Start/Hooks.lean`), each walked here from its entry to its
return as a run on one frame (`FAcc`):

- **`SpawnHooks::drop`** (`SpawnHooksDrop.code`, the hooks' 23, RDI the old hooks' word at the hooks' `fb + 8`). Its
  frame is the 56 bytes below its return address; the word at RDI is in the hooks' frame above it. The walk's one
  region is the 176 bytes at `b`: the callee's 56 bytes and return address (`b` to `b + 64`) and the hooks' 112-byte
  frame (`b + 64`), the word at `b + 72`. From the word `0` (a new thread's `SPAWN_HOOKS`) the function stores the
  `0` it read and returns (`sd_run`).
- **`drop_glue<[Box<dyn FnOnce() + Send>]>`** (`DropBoxFnOnceSlice.code`, the hooks' 72, RSI the slice's length):
  its frame is the 56 bytes below its return address. From a length `0` (the empty vector of hooks) it returns at once
  (`drop0_run`).
-/

namespace ProverAsm.Threads.Start.Hooks

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

/-- At `SpawnHooks::drop`'s entry: region 0 the 176 bytes at `b`, RSP at `56`, RDI at `72`, the word there `0`. -/
def sdEntry : SState := (init [176] [(.rsp, .ptr 0 56), (.rdi, .ptr 0 72)]).withKnownBytes 0 72 8 (.lit 0)

/-- At `drop_glue`'s entry: region 0 its 56 bytes below RSP and the return address, RSI (the length) `0`. -/
def dEntry0 : SState := init [64] [(.rsp, .ptr 0 56), (.rsi, .lit 0)]

end

set_option Elab.async false

sym_walk sdWalk := run ProverX64V3Clmul.Runtime.SpawnHooksDrop.code ProverX64V3Clmul.Runtime.SpawnHooksDrop.jumpTargets
  [] 0 sdEntry
sym_walk dWalk0 := run ProverX64V3Clmul.Runtime.DropBoxFnOnceSlice.code
  ProverX64V3Clmul.Runtime.DropBoxFnOnceSlice.jumpTargets [] 0 dEntry0

public section

variable [Host] {k : Nat} {b : BitVec 64}

/-- The state at `SpawnHooks::drop`'s entry: RSP `b + 56`, RDI `b + 72`, the word there `0`. -/
theorem sdEntry_match {u : MachineData} (h : rspOf u = b + 56#64) (hd : reg u .rdi = b + 72#64)
    (h0 : ∀ i < 8, u.dmem.get? (b + BitVec.ofNat 64 (72 + i)) = some 0) (ret : BitVec 64) :
    Match (envF b 176 u ret) sdEntry u :=
  have hm : Match (envF b 176 u ret) (init [176] [(.rsp, .ptr 0 56), (.rdi, .ptr 0 72)]) u :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨by show rspOf u = b + BitVec.ofInt 64 56; rw [h]; rfl,
      by show reg u .rdi = b + BitVec.ofInt 64 72; rw [hd]; rfl, trivial⟩ trivial trivial trivial
  hm.withKnownBytes fun i hi ↦ by
      show u.dmem.get? (b + BitVec.ofNat 64 (72 + i)) = some (byteOf (BitVec.ofNat 64 0) i)
      rw [h0 i hi]
      simp [byteOf]

/-- **`SpawnHooks::drop` of no hooks** (placed at `k`, its region the 176 bytes at `b`, the word at `b + 72` `0`):
to its return address (the word at `b + 56`), RSP `b + 64`, the callee-saved registers and DF kept, the word `0`
again, the 8 bytes at `b + 168` kept, the region mapped. -/
theorem sd_run (hp : Placed ProverX64V3Clmul.Runtime.SpawnHooksDrop.code k) (hnw : b.toNat + 176 ≤ 2 ^ 64)
    {u : MachineState} (hpc : u.pc = Host.addrOf (k + 0)) (hrsp : rspOf u.data = b + 56#64)
    (hrdi : reg u.data .rdi = b + 72#64) (hf : Mapped u.data.dmem b 176)
    (h0 : ∀ i < 8, u.data.dmem.get? (b + BitVec.ofNat 64 (72 + i)) = some 0) :
    Eventually (FAcc b 176) (fun st ↦
      st.pc = Int64.ofBitVec (BitVec.ofNat 64 (wordOf u.data.dmem (b + BitVec.ofNat 64 56) 8)) ∧
      rspOf st.data = b + BitVec.ofNat 64 64 ∧ Saved u.data st.data ∧ st.data.df = u.data.df ∧
      WordAt st.data.dmem (b + BitVec.ofNat 64 72) 8 0 ∧
      (∀ q, InRange (b + BitVec.ofNat 64 168) 8 q → st.data.dmem.get? q = u.data.dmem.get? q) ∧
      Mapped st.data.dmem b 176) u :=
  fwalk (ret := 0) hp sdWalk hnw hpc hf (sdEntry_match hrsp hrdi h0 0) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨hq.trans (congrArg Int64.ofBitVec (load_frame hf (by omega))),
      leaf_ptr hs rfl, leaf_saved hs rfl rfl rfl rfl rfl, hs.df,
      word_val_at hs (r := 0) (o := 72) (m := 8) (v := .lit 0) rfl (by omega) (by decide) (by decide) rfl
        (by decide),
      leaf_bytes_kept hs (by omega) (by decide), leaf_mapped hnw hf hs⟩, trivial⟩

/-- **`drop_glue` of an empty slice** (placed at `k`, its frame the 64 bytes at `b`, RSI `0`): to its return address
(the word at `b + 56`), RSP `b + 64`, the callee-saved registers and DF kept, the frame mapped. -/
theorem drop0_run (hp : Placed ProverX64V3Clmul.Runtime.DropBoxFnOnceSlice.code k) (hnw : b.toNat + 64 ≤ 2 ^ 64)
    {u : MachineState} (hpc : u.pc = Host.addrOf (k + 0)) (hrsp : rspOf u.data = b + 56#64)
    (hrsi : reg u.data .rsi = 0) (hf : Mapped u.data.dmem b 64) :
    Eventually (FAcc b 64) (fun st ↦
      st.pc = Int64.ofBitVec (BitVec.ofNat 64 (wordOf u.data.dmem (b + BitVec.ofNat 64 56) 8)) ∧
      rspOf st.data = b + BitVec.ofNat 64 64 ∧ Saved u.data st.data ∧ st.data.df = u.data.df ∧
      Mapped st.data.dmem b 64) u :=
  fwalk (ret := 0) hp dWalk0 hnw hpc hf
    (match_ofMachine ⟨rfl, trivial⟩ ⟨by show rspOf u.data = b + BitVec.ofInt 64 56; rw [hrsp]; rfl, hrsi, trivial⟩
      trivial trivial trivial) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨hq.trans (congrArg Int64.ofBitVec (load_frame hf (by omega))),
      leaf_ptr hs rfl, leaf_saved hs rfl rfl rfl rfl rfl, hs.df, leaf_mapped hnw hf hs⟩, trivial⟩

end

end ProverAsm.Threads.Start.Hooks
