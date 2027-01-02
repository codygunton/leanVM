import ProverX64V3Clmul.Runtime.Witness.Joint.Host
import ProverX64V3Clmul.Shim.C12.GotMemTarget
import ProverX64V3Clmul.Shim.C12.GotAllocTarget
import ProverX64V3Clmul.Shim.C12.GotFreeTarget
import ProverX64V3Clmul.Shim.C12.Log10Target
import ProverX64V3Clmul.Shim.C12.DestructorTarget

/-!
# C12.01–03 and C12.17's calls through the GOT, on the joint host

Each of these rows takes a contract of the C library, a call (for the destructor a jump) through the function's GOT
slot at directive `k`, the slot bound and 8 bytes of stack. On `hostS`:

- the contracts are those of the witness library (`cContracts`), for the runtime `wrt 64` and a stack of 64 bytes;
- each call site is a directive of a placed pinned function, the first such directive of its code (`siteIn`);
- the state is Prove's entry `mJ` (`EntryProve.mP`), which meets `RtPre`: so its GOT slots hold their functions and
  it has 64 bytes of stack. For the destructor RDX holds the handle's word (`mD`).

So each row's first conclusion is reached: the call enters the function with its return address pushed; for the
destructor, the tail call returns. The function and directive of each site: `malloc` and `realloc` in
`RawVecInner::finish_grow` (fiat-shamir), `calloc` in `Table::padding` (`DerefTable`), `posix_memalign` in
`__rust_alloc`, `free` in `Vec<F192>`'s drop, `memcpy` in `string_of`, `memset` in `__rust_alloc_zeroed`, `memmove` in
`Drain::drop`, `bcmp` in `equal_blocks`' closure, `log10` in `execute_once`, `__cxa_thread_atexit_impl` in
`thread_local::destructors::register`.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open Kraken.X64 NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- A call through `l`'s GOT slot. -/
def gotCall (l : Label) : Directive :=
  .instr (.regular .W64 .W64 (.call (.mem ⟨some .rip, none, .sub (.label (gotLabel l)) .after_current_instruction, none⟩)))

/-- A jump through `l`'s GOT slot. -/
def gotJmp (l : Label) : Directive :=
  .instr (.regular .W64 .W64 (.jmp (.mem ⟨some .rip, none, .sub (.label (gotLabel l)) .after_current_instruction, none⟩)))

/-- The index of the first directive `d` in `F`. -/
def siteIn (F : List Directive) (d : Directive) : Nat := (F.findIdx? (· = d)).getD 0

/-- A directive of a placed pinned function is in the host's program. -/
theorem site_of {f : Fn} (hf : f ∈ functions) (hn : f.sym ∉ standLabels) {d : Directive}
    (h : f.code[siteIn f.code d]? = some d) : ∃ k : Nat, Host.prog[k]? = some d := by
  obtain ⟨k, hk⟩ := placedS hf hn
  exact ⟨_, List.IsInfixAt.getElem?_of hk.1 h rfl⟩

theorem site_malloc : ∃ k : Nat, Host.prog[k]? = some (gotCall "malloc") :=
  site_of (f := Place.Runtime1.fFinishGrowFiatShamir) (Place.Lists.in_Runtime1 (List.mem_of_getElem?
    (show Place.Runtime1.fns[18]? = some Place.Runtime1.fFinishGrowFiatShamir from rfl))) (by decide +kernel)
    (by decide +kernel)

theorem site_realloc : ∃ k : Nat, Host.prog[k]? = some (gotCall "realloc") :=
  site_of (f := Place.Runtime1.fFinishGrowFiatShamir) (Place.Lists.in_Runtime1 (List.mem_of_getElem?
    (show Place.Runtime1.fns[18]? = some Place.Runtime1.fFinishGrowFiatShamir from rfl))) (by decide +kernel)
    (by decide +kernel)

theorem site_calloc : ∃ k : Nat, Host.prog[k]? = some (gotCall "calloc") :=
  site_of (f := Place.Witness2.fTablePadding2) (Place.Lists.in_Witness2 (List.mem_of_getElem?
    (show Place.Witness2.fns[11]? = some Place.Witness2.fTablePadding2 from rfl))) (by decide +kernel)
    (by decide +kernel)

theorem site_memalign : ∃ k : Nat, Host.prog[k]? = some (gotCall "posix_memalign") :=
  site_of (f := Place.Isa1.fRustcRustAlloc) (Place.Lists.in_Isa1 (List.mem_of_getElem?
    (show Place.Isa1.fns[42]? = some Place.Isa1.fRustcRustAlloc from rfl))) (by decide +kernel)
    (by decide +kernel)

theorem site_free : ∃ k : Nat, Host.prog[k]? = some (gotCall "free") :=
  site_of (f := Place.Field1.fGf264x3F192Vec2) (Place.Lists.in_Field1 (List.mem_of_getElem?
    (show Place.Field1.fns[18]? = some Place.Field1.fGf264x3F192Vec2 from rfl))) (by decide +kernel)
    (by decide +kernel)

theorem site_memcpy : ∃ k : Nat, Host.prog[k]? = some (gotCall "memcpy") :=
  site_of (f := Place.Prove2.fLeanvmProverPinStringOf) (Place.Lists.in_Prove2 (List.mem_of_getElem?
    (show Place.Prove2.fns[1]? = some Place.Prove2.fLeanvmProverPinStringOf from rfl))) (by decide +kernel)
    (by decide +kernel)

theorem site_memset : ∃ k : Nat, Host.prog[k]? = some (gotCall "memset") :=
  site_of (f := Place.Isa1.fRustcRustAllocZeroed) (Place.Lists.in_Isa1 (List.mem_of_getElem?
    (show Place.Isa1.fns[44]? = some Place.Isa1.fRustcRustAllocZeroed from rfl))) (by decide +kernel)
    (by decide +kernel)

theorem site_memmove : ∃ k : Nat, Host.prog[k]? = some (gotCall "memmove") :=
  site_of (f := Place.Std1.fDrainDrain) (Place.Lists.in_Std1 (List.mem_of_getElem?
    (show Place.Std1.fns[11]? = some Place.Std1.fDrainDrain from rfl))) (by decide +kernel)
    (by decide +kernel)

theorem site_bcmp : ∃ k : Nat, Host.prog[k]? = some (gotCall "bcmp") :=
  site_of (f := Place.Whir1.fEqualBlocksClosure0Shim) (Place.Lists.in_Whir1 (List.mem_of_getElem?
    (show Place.Whir1.fns[30]? = some Place.Whir1.fEqualBlocksClosure0Shim from rfl))) (by decide +kernel)
    (by decide +kernel)

theorem site_log10 : ∃ k : Nat, Host.prog[k]? = some (gotCall "log10") :=
  site_of (f := Place.Execute1.fExecuteExecuteOnce) (Place.Lists.in_Execute1 (List.mem_of_getElem?
    (show Place.Execute1.fns[8]? = some Place.Execute1.fExecuteExecuteOnce from rfl))) (by decide +kernel)
    (by decide +kernel)

theorem site_cxa : ∃ k : Nat, Host.prog[k]? = some (gotJmp "__cxa_thread_atexit_impl") :=
  site_of (f := Place.Runtime1.fRegister) (Place.Lists.in_Runtime1 (by simp [Place.Runtime1.fns])) (by decide +kernel)
    (by decide +kernel)

/-! ## The state and the contracts -/

/-- Prove's entry state on the host. -/
abbrev mJ : MachineData := EntryProve.mP slotOf (startOf cellsAt)

theorem rtJ : RtPre (wrt 64) 64 σ0 mJ := EntryProve.rtPre factsS

theorem slot_bound (l : Label) (hl : l ∈ runtimeSyms) : SlotBound mJ l := (rtJ.2.2.2.2.1.1 l hl).1

theorem stack8 : StackOk mJ 8 := ProverX64V3Clmul.Runtime.StackOk.mono rtJ.1 (by decide)

theorem cj : CContracts (wrt 64) 64 EntryProve.tbP := by
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, -⟩ := stand_placed
  exact cContracts h1 flagsS h2 h3

/-! ## The rows -/

/-- **C12.01 on the joint host**: `memcpy`'s call. -/
example : ∃ k, MemcpySpec (wrt 64) 64 ∧ Host.prog[k]? = some (gotCall "memcpy") ∧ SlotBound mJ "memcpy" ∧ StackOk mJ 8 ∧
    _root_.step1 Host.exe ⟨mJ, Host.addrOf k⟩ (fun st ↦ st.pc = Kraken.label! "memcpy" ∧
      retOf st.data = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf mJ - 8#64) := by
  obtain ⟨k, hk⟩ := site_memcpy
  have hs := slot_bound "memcpy" (by decide)
  exact ⟨k, cj.memcpy, hk, hs, stack8, (Deployment.C12.Target.memcpyGotReturn_holds 64 k mJ cj.memcpy hk hs stack8).1⟩

/-- **C12.01 on the joint host**: `memset`'s call. -/
example : ∃ k, MemsetSpec (wrt 64) 64 ∧ Host.prog[k]? = some (gotCall "memset") ∧ SlotBound mJ "memset" ∧ StackOk mJ 8 ∧
    _root_.step1 Host.exe ⟨mJ, Host.addrOf k⟩ (fun st ↦ st.pc = Kraken.label! "memset" ∧
      retOf st.data = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf mJ - 8#64) := by
  obtain ⟨k, hk⟩ := site_memset
  have hs := slot_bound "memset" (by decide)
  exact ⟨k, cj.memset, hk, hs, stack8, (Deployment.C12.Target.memsetGotReturn_holds 64 k mJ cj.memset hk hs stack8).1⟩

/-- **C12.01 on the joint host**: `memmove`'s call. -/
example : ∃ k, MemmoveSpec (wrt 64) 64 ∧ Host.prog[k]? = some (gotCall "memmove") ∧ SlotBound mJ "memmove" ∧ StackOk mJ 8 ∧
    _root_.step1 Host.exe ⟨mJ, Host.addrOf k⟩ (fun st ↦ st.pc = Kraken.label! "memmove" ∧
      retOf st.data = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf mJ - 8#64) := by
  obtain ⟨k, hk⟩ := site_memmove
  have hs := slot_bound "memmove" (by decide)
  exact ⟨k, cj.memmove, hk, hs, stack8,
    (Deployment.C12.Target.memmoveGotReturn_holds 64 k mJ cj.memmove hk hs stack8).1⟩

/-- **C12.01 on the joint host**: `bcmp`'s call. -/
example : ∃ k, BcmpSpec 64 ∧ Host.prog[k]? = some (gotCall "bcmp") ∧ SlotBound mJ "bcmp" ∧ StackOk mJ 8 ∧
    _root_.step1 Host.exe ⟨mJ, Host.addrOf k⟩ (fun st ↦ st.pc = Kraken.label! "bcmp" ∧
      retOf st.data = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf mJ - 8#64) := by
  obtain ⟨k, hk⟩ := site_bcmp
  have hs := slot_bound "bcmp" (by decide)
  exact ⟨k, cj.bcmp, hk, hs, stack8, (Deployment.C12.Target.bcmpGotReturn_holds 64 k mJ cj.bcmp hk hs stack8).1⟩

/-- **C12.02 on the joint host**: `malloc`'s call. -/
example : ∃ k, MallocSpec (wrt 64) 64 ∧ Host.prog[k]? = some (gotCall "malloc") ∧ SlotBound mJ "malloc" ∧
    StackOk mJ 8 ∧ _root_.step1 Host.exe ⟨mJ, Host.addrOf k⟩ (fun st ↦ st.pc = Kraken.label! "malloc" ∧
      retOf st.data = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf mJ - 8#64) := by
  obtain ⟨k, hk⟩ := site_malloc
  have hs := slot_bound "malloc" (by decide)
  exact ⟨k, cj.malloc, hk, hs, stack8,
    (Deployment.C12.Target.mallocGotReturn_holds (wrt 64) 64 k σ0 mJ cj.malloc hk hs stack8).1⟩

/-- **C12.02 on the joint host**: `calloc`'s call. -/
example : ∃ k, CallocSpec (wrt 64) 64 ∧ Host.prog[k]? = some (gotCall "calloc") ∧ SlotBound mJ "calloc" ∧
    StackOk mJ 8 ∧ _root_.step1 Host.exe ⟨mJ, Host.addrOf k⟩ (fun st ↦ st.pc = Kraken.label! "calloc" ∧
      retOf st.data = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf mJ - 8#64) := by
  obtain ⟨k, hk⟩ := site_calloc
  have hs := slot_bound "calloc" (by decide)
  exact ⟨k, cj.calloc, hk, hs, stack8,
    (Deployment.C12.Target.callocGotReturn_holds (wrt 64) 64 k σ0 mJ cj.calloc hk hs stack8).1⟩

/-- **C12.02 on the joint host**: `posix_memalign`'s call. -/
example : ∃ k, PosixMemalignSpec (wrt 64) 64 ∧ Host.prog[k]? = some (gotCall "posix_memalign") ∧
    SlotBound mJ "posix_memalign" ∧ StackOk mJ 8 ∧ _root_.step1 Host.exe ⟨mJ, Host.addrOf k⟩ (fun st ↦
      st.pc = Kraken.label! "posix_memalign" ∧ retOf st.data = Host.addrOf (k + 1) ∧
      rspOf st.data = rspOf mJ - 8#64) := by
  obtain ⟨k, hk⟩ := site_memalign
  have hs := slot_bound "posix_memalign" (by decide)
  exact ⟨k, cj.memalign, hk, hs, stack8,
    (Deployment.C12.Target.posix_memalignGotReturn_holds (wrt 64) 64 k σ0 mJ cj.memalign hk hs stack8).1⟩

/-- **C12.03 on the joint host**: `free`'s call. -/
example : ∃ k, FreeSpec (wrt 64) 64 ∧ Host.prog[k]? = some (gotCall "free") ∧ SlotBound mJ "free" ∧
    StackOk mJ 8 ∧ _root_.step1 Host.exe ⟨mJ, Host.addrOf k⟩ (fun st ↦ st.pc = Kraken.label! "free" ∧
      retOf st.data = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf mJ - 8#64) := by
  obtain ⟨k, hk⟩ := site_free
  have hs := slot_bound "free" (by decide)
  exact ⟨k, cj.free, hk, hs, stack8,
    (Deployment.C12.Target.freeGotReturn_holds (wrt 64) 64 k 0 σ0 mJ cj.free hk hs stack8).1⟩

/-- **C12.03 on the joint host**: `realloc`'s call. -/
example : ∃ k, ReallocSpec (wrt 64) 64 ∧ Host.prog[k]? = some (gotCall "realloc") ∧ SlotBound mJ "realloc" ∧
    StackOk mJ 8 ∧ _root_.step1 Host.exe ⟨mJ, Host.addrOf k⟩ (fun st ↦ st.pc = Kraken.label! "realloc" ∧
      retOf st.data = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf mJ - 8#64) := by
  obtain ⟨k, hk⟩ := site_realloc
  have hs := slot_bound "realloc" (by decide)
  exact ⟨k, cj.realloc, hk, hs, stack8,
    (Deployment.C12.Target.reallocGotReturn_holds (wrt 64) 64 k 0 σ0 mJ cj.realloc hk hs stack8).1⟩

/-- **C12.17 (log10) on the joint host**: `log10`'s call. -/
example : ∃ k, Log10Spec (wrt 64) 64 ∧ Host.prog[k]? = some (gotCall "log10") ∧ SlotBound mJ "log10" ∧ StackOk mJ 8 ∧
    _root_.step1 Host.exe ⟨mJ, Host.addrOf k⟩ (fun st ↦ st.pc = Kraken.label! "log10" ∧
      retOf st.data = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf mJ - 8#64) := by
  obtain ⟨k, hk⟩ := site_log10
  have hs := slot_bound "log10" (by decide)
  exact ⟨k, cj.log10, hk, hs, stack8, (Deployment.C12.Target.log10GotReturn_holds (wrt 64) 64 k mJ cj.log10 hk hs stack8).1⟩

/-- Prove's entry state with the address of the handle's word in RDX. -/
abbrev mD : MachineData := { mJ with regs := mJ.regs.set64 .rdx (addrOf dsoHandleWordLabel) }

theorem rspD : rspOf mD = rspOf mJ := by
  show (mJ.regs.set64 .rdx (addrOf dsoHandleWordLabel)).get64 .rsp = mJ.regs.get64 .rsp
  exact NativeRustcX64.Sym.get64_set64_ne _ _ (by decide : Reg64.rdx ≠ Reg64.rsp)

theorem rtD : RtPre (wrt 64) 64 σ0 mD :=
  ProverX64V3Clmul.Runtime.RtPre.of_same (W := fun _ ↦ False) rtJ rspD (fun _ h ↦ h) (fun _ _ ↦ rfl) (fun _ h ↦ h.elim) fun _ _ _ _ h ↦ h

/-- **C12.17 (destructor) on the joint host**: all premises of the tail call hold at Prove's entry with the handle in RDX, so it returns
`0` with `RtPost`, or ends at `DtorNoMemory`. -/
example : ∃ k, CxaThreadAtexitSpec (wrt 64) 64 ∧ CxaThreadAtexitLinked ∧
    Host.prog[k]? = some (gotJmp "__cxa_thread_atexit_impl") ∧ SlotBound mD "__cxa_thread_atexit_impl" ∧
    RtPre (wrt 64) 64 σ0 mD ∧ CallRule mD ∧ reg mD .rdx = addrOf dsoHandleWordLabel ∧
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf mD ∧ rspOf st.data = rspOf mD + 8#64 ∧
      st.data.df = false ∧ (reg st.data .rax).setWidth 32 = 0#32 ∧ ∃ σ', RtPost (wrt 64) 64 σ0 σ' (fun _ ↦ False) mD st.data ∧ σ'.live = σ0.live ∧
        HoleKept mD st.data) ∨ DtorNoMemory mD st) ⟨mD, Host.addrOf k⟩ := by
  obtain ⟨k, hk⟩ := site_cxa
  have hs : SlotBound mD "__cxa_thread_atexit_impl" := slot_bound "__cxa_thread_atexit_impl" (by decide)
  have hc : CallRule mD := ⟨by rw [rspD]; exact (show (0x40000008#64).toNat % 16 = 8 by decide), rfl⟩
  have hd : reg mD .rdx = addrOf dsoHandleWordLabel := by
    show (mJ.regs.set64 .rdx (addrOf dsoHandleWordLabel)).get64 .rdx = _
    exact NativeRustcX64.Sym.get64_set64_self _ _ _
  exact ⟨k, cj.cxa, factsS.cxa, hk, hs, rtD, hc, hd,
    Deployment.C12.Target.destructorTailReturn_holds (wrt 64) 64 k σ0 mD cj.cxa factsS.cxa hk hs rtD hc hd⟩

end ProverX64V3Clmul.Runtime.Witness.Joint
