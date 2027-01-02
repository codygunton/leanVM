import ProverX64V3Clmul.Runtime.Witness.Joint.P04
import ProverX64V3Clmul.Runtime.Witness.Joint.LibBase
import ProverX64V3Clmul.Shim.C12.GotCall

/-!
# C12.01 to C12.03 and C12.17: calls that meet the library's preconditions

`Got.lean` has the premises of these rows on the joint host, and the step to the callee's entry. Each row also says that
a call whose state at the entry meets the callee's precondition returns with its postcondition. Here there is such a call
for each function (`CallAt`): the directive, the state before it, the state at the entry, the precondition there, and the
return.

The states before the calls have the memory of a process with a pool of two threads (`TwoState.dT`), RSP `0x20100000`,
and the arguments in registers. The buffers are 64 bytes at `0x20002000` and `0x20003000`; `memmove`'s two buffers
overlap; `free` and `realloc` get the live block of 64 bytes. The states are built: no run is shown to reach them.

Each `CallAt` also says `LibBase` of the state before the call (`LibBase.lean`): the library has two threads (`tls 0` and `tls 1`), a live block
of 64 bytes at `0x100004D0` and owns bytes (the allocator's bump word). The premises of each row's second conjunct hold at the callee's entry:
`MemcpyPre`, `StackOk` and `DataRule` for `memcpy` and `memset` (`memmove`: `MemmovePre`, `DataRule`), `BcmpPre`, `RtPre` with a positive size for
`malloc` and `calloc`, `PosixMemalignPre`, `FreePre` and `realloc`'s block for the live block, `StackOk`, the calling rule and a positive argument for `log10`.
`cxa_call` is the same for the jump of `__cxa_thread_atexit_impl` (C12.17, `destructorTailReturn`), at RSP `0x20100008` with the handle's word in RDX.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open Kraken.X64 NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Runtime.LibcWitness.Two (End)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand ProverAsm.Witness.TwoState
open ProverX64V3Clmul.Runtime.Got (callData got_enter got_call rsp_callData)
open ProverX64V3Clmul.Shim.P04 (Edge)

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- **A call through `l`'s GOT slot that meets the precondition `P` at the callee's entry**, and returns with `Q`. -/
def CallAt (l : Label) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∃ (k : Nat) (m a : MachineData), Host.prog[k]? = some (gotCall l) ∧ SlotBound m l ∧ StackOk m 8 ∧
    _root_.step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.data = a) ∧ P a ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m ∧ Q a st.data)
      ⟨m, Host.addrOf k⟩ ∧ LibBase m

/-- The state before a call: the arguments in RDI, RSI and RDX. -/
def mArg [End] (rdi rsi rdx : UInt64) : MachineData where
  regs := { rsp := 0x20100000, rdi, rsi, rdx }
  dmem := dT slotOf (startOf cellsAt) []
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

section
variable [End] {rdi rsi rdx : UInt64}

theorem arg_stack : StackAt (mArg rdi rsi rdx) (64 + 8) 0x200F0000 0x20100000 := ⟨rfl, by decide, by decide, by decide⟩

theorem arg_rt : RtPre (wrt 64) (64 + 8) sT (mArg rdi rsi rdx) := arg_stack.rtPre factsS no_data rfl

theorem arg_mapped {A n : Nat} (h : A + n ≤ 0x40001000) : Mapped (mArg rdi rsi rdx).dmem (BitVec.ofNat 64 A) n :=
  dT_mapped no_data h

omit [End] in
/-- The state at the callee's entry, as an `Edge` from the state before the call. -/
theorem edge_callData {k : Nat} {l : Label} {m : MachineData} (hd : Host.prog[k]? = some (gotCall l)) (hslot : SlotBound m l)
    (hs : StackOk m 8) : Edge k 0 l m ⟨callData m (Host.addrOf (k + 1)).toBitVec, Kraken.label! l⟩ := by
  obtain ⟨h1, h2, h3⟩ := (got_enter hd hslot hs _).1
    (got_call (P := fun _ => False) (Q := fun _ _ => False) (l := l) (fun _ h => h.elim) hd hslot hs).1
  refine ⟨h1, h2, h3, rfl, fun r hr => ?_, fun p hp => ProverAsm.Bus.X64.Flush.isSome_storeInt _ _ (by decide) hp,
    fun p hp => ProverAsm.Bus.X64.Flush.get?_storeInt_out _ (by decide) (by unfold InRange at hp; omega)⟩
  refine NativeRustcX64.Sym.get64_set64_ne _ _ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> decide

/-- **A call from `mArg`**, if the callee's precondition follows at each state that the call leads to. -/
theorem call_at {l : Label} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (hspec : Spec (Kraken.label! l) P Q)
    (hsite : ∃ k : Nat, Host.prog[k]? = some (gotCall l)) (hl : l ∈ runtimeSyms) (rdi rsi rdx : UInt64)
    (hP : ∀ k c, Edge k 0 l (mArg rdi rsi rdx) c → P c.data) : CallAt l P Q := by
  obtain ⟨k, hd⟩ := hsite
  have hr := arg_rt (rdi := rdi) (rsi := rsi) (rdx := rdx)
  have hslot : SlotBound (mArg rdi rsi rdx) l := (hr.2.2.2.2.1.1 l hl).1
  have hs : StackOk (mArg rdi rsi rdx) 8 := ProverX64V3Clmul.Runtime.StackOk.mono hr.1 (by decide)
  have he := edge_callData hd hslot hs
  have h := got_call hspec hd hslot hs
  have ha : _root_.step1 Host.exe ⟨mArg rdi rsi rdx, Host.addrOf k⟩ (fun st ↦ st.data = callData (mArg rdi rsi rdx) (Host.addrOf (k + 1)).toBitVec) :=
    (got_enter hd hslot hs _).2 rfl
  exact ⟨k, _, _, hd, hslot, hs, ha, hP k _ he, h.2 _ ha (hP k _ he), libBase_of no_data rfl⟩

end

/-- The return address is at `0x200FFFF8`. -/
theorem edge_rsp [End] {k : Nat} {l : Label} {rdi rsi rdx : UInt64} {c : MachineState} (e : Edge k 0 l (mArg rdi rsi rdx) c) :
    rspOf c.data = 0x200FFFF8#64 := e.rsp.trans (by
  rw [show rspOf (mArg rdi rsi rdx) = 0x20100000#64 from rfl]
  decide)

/-- The calling rule holds there: the state before the call has RSP at a multiple of 16. -/
theorem edge_rule [End] {k : Nat} {l : Label} {rdi rsi rdx : UInt64} {c : MachineState} (e : Edge k 0 l (mArg rdi rsi rdx) c) : CallRule c.data :=
  ⟨by rw [edge_rsp e]; decide, e.df⟩

/-- So does the rule on the library's data, if the callee writes the 64 bytes from `0x20002000`. -/
theorem edge_data [End] {k : Nat} {l : Label} {rdi rsi rdx : UInt64} {c : MachineState} (e : Edge k 0 l (mArg rdi rsi rdx) c)
    (h1 : reg c.data .rdi = 0x20002000#64) (h3 : reg c.data .rdx = 64#64) : DataRule (wrt 64) (CopyMem 64 c.data) c.data :=
  .of_rt (edge_rule e) (e.rtPre arg_rt) fun q hq => (area_off (arg_stack (rdi := rdi) (rsi := rsi) (rdx := rdx)) (A := 0x20002000) (n := 64)
    (by decide) (by decide) (by rw [h1, h3] at hq; exact hq)).2

/-- **C12.01, `memcpy`** (`memcpyGotReturn`, second conjunct at the callee's entry): 64 bytes between two buffers. -/
theorem memcpy_call : CallAt "memcpy" (fun a => MemcpyPre a ∧ StackOk a 64 ∧ DataRule (wrt 64) (CopyMem 64 a) a)
    (fun a m' => UpToScratch 64 MemcpyPost a m' ∧ m'.df = false) := by
  obtain ⟨_⟩ := WarmProve.end_exists
  refine call_at cj.memcpy site_memcpy (by decide) 0x20002000 0x20003000 64 fun k c e => ?_
  have h1 : reg c.data .rdi = 0x20002000#64 := e.args .rdi (by simp)
  have h2 : reg c.data .rsi = 0x20003000#64 := e.args .rsi (by simp)
  have h3 : reg c.data .rdx = 64#64 := e.args .rdx (by simp)
  have hs := e.stack arg_rt.1
  refine ⟨?_, hs, edge_data e h1 h3⟩
  unfold MemcpyPre
  rw [h1, h2, h3, edge_rsp e]
  exact ⟨ProverX64V3Clmul.Runtime.StackOk.mono hs (Nat.zero_le _), fun i hi => e.kept _ (arg_mapped (A := 0x20002000) (n := 64) (by decide) i hi),
    fun i hi => e.kept _ (arg_mapped (A := 0x20003000) (n := 64) (by decide) i hi), by unfold NoWrap; decide, by unfold NoWrap; decide,
    by unfold Apart; decide, by unfold Apart; decide⟩

/-- **C12.01, `memset`**: 64 bytes. -/
theorem memset_call : CallAt "memset" (fun a => MemsetPre a ∧ StackOk a 64 ∧ DataRule (wrt 64) (CopyMem 64 a) a)
    (fun a m' => UpToScratch 64 MemsetPost a m' ∧ m'.df = false) := by
  obtain ⟨_⟩ := WarmProve.end_exists
  refine call_at cj.memset site_memset (by decide) 0x20002000 0 64 fun k c e => ?_
  have h1 : reg c.data .rdi = 0x20002000#64 := e.args .rdi (by simp)
  have h3 : reg c.data .rdx = 64#64 := e.args .rdx (by simp)
  have hs := e.stack arg_rt.1
  refine ⟨?_, hs, edge_data e h1 h3⟩
  unfold MemsetPre
  rw [h1, h3, edge_rsp e]
  exact ⟨ProverX64V3Clmul.Runtime.StackOk.mono hs (Nat.zero_le _), fun i hi => e.kept _ (arg_mapped (A := 0x20002000) (n := 64) (by decide) i hi),
    by unfold NoWrap; decide, by unfold Apart; decide⟩

/-- **C12.01, `memmove`**: 64 bytes, the source 16 bytes above the destination. -/
theorem memmove_call : CallAt "memmove" (fun a => MemmovePre 64 a ∧ DataRule (wrt 64) (CopyMem 64 a) a)
    (fun a m' => UpToScratch 64 MemmovePost a m' ∧ m'.df = false) := by
  obtain ⟨_⟩ := WarmProve.end_exists
  refine call_at cj.memmove site_memmove (by decide) 0x20002000 0x20002010 64 fun k c e => ?_
  have h1 : reg c.data .rdi = 0x20002000#64 := e.args .rdi (by simp)
  have h2 : reg c.data .rsi = 0x20002010#64 := e.args .rsi (by simp)
  have h3 : reg c.data .rdx = 64#64 := e.args .rdx (by simp)
  refine ⟨?_, edge_data e h1 h3⟩
  unfold MemmovePre
  rw [h1, h2, h3, edge_rsp e]
  exact ⟨e.stack arg_rt.1, fun i hi => e.kept _ (arg_mapped (A := 0x20002000) (n := 64) (by decide) i hi),
    fun i hi => e.kept _ (arg_mapped (A := 0x20002010) (n := 64) (by decide) i hi), by unfold NoWrap; decide, by unfold NoWrap; decide,
    by unfold Apart; decide⟩

/-- **C12.01, `bcmp`**: two buffers of 64 bytes. -/
theorem bcmp_call : CallAt "bcmp" (fun a => BcmpPre 64 a ∧ CallRule a) (BcmpPost 64) := by
  obtain ⟨_⟩ := WarmProve.end_exists
  refine call_at cj.bcmp site_bcmp (by decide) 0x20002000 0x20003000 64 fun k c e => ?_
  have h1 : reg c.data .rdi = 0x20002000#64 := e.args .rdi (by simp)
  have h2 : reg c.data .rsi = 0x20003000#64 := e.args .rsi (by simp)
  have h3 : reg c.data .rdx = 64#64 := e.args .rdx (by simp)
  refine ⟨?_, edge_rule e⟩
  unfold BcmpPre
  rw [h1, h2, h3]
  exact ⟨e.stack arg_rt.1, fun i hi => e.kept _ (arg_mapped (A := 0x20002000) (n := 64) (by decide) i hi),
    fun i hi => e.kept _ (arg_mapped (A := 0x20003000) (n := 64) (by decide) i hi), by unfold NoWrap; decide, by unfold NoWrap; decide⟩

/-- **C12.02, `malloc`**: 64 bytes. -/
theorem malloc_call : CallAt "malloc" (fun a => RtPre (wrt 64) 64 sT a ∧ 0 < (reg a .rdi).toNat ∧ CallRule a)
    (fun a m' => (∃ σ', Allocated (wrt 64) 64 sT σ' a m' (reg m' .rax) (reg a .rdi).toNat (MallocAligned (reg a .rdi).toNat)) ∧ m'.df = false) := by
  obtain ⟨_⟩ := WarmProve.end_exists
  refine call_at (cj.malloc sT) site_malloc (by decide) 64 0 0 fun k c e => ⟨e.rtPre arg_rt, ?_, edge_rule e⟩
  rw [show reg c.data .rdi = 64#64 from e.args .rdi (by simp)]
  decide

/-- **C12.02, `calloc`**: 4 elements of 16 bytes. -/
theorem calloc_call : CallAt "calloc" (fun a => RtPre (wrt 64) 64 sT a ∧ 0 < (reg a .rdi).toNat * (reg a .rsi).toNat ∧ CallRule a)
    (fun a m' => CallocPost (wrt 64) 64 sT a m' ∧ m'.df = false) := by
  obtain ⟨_⟩ := WarmProve.end_exists
  refine call_at (cj.calloc sT) site_calloc (by decide) 4 16 0 fun k c e => ⟨e.rtPre arg_rt, ?_, edge_rule e⟩
  rw [show reg c.data .rdi = 4#64 from e.args .rdi (by simp), show reg c.data .rsi = 16#64 from e.args .rsi (by simp)]
  decide

/-- **C12.02, `posix_memalign`**: 128 bytes at a multiple of 64, the address written at `0x20002000`. -/
theorem memalign_call : CallAt "posix_memalign" (fun a => PosixMemalignPre (wrt 64) 64 sT a ∧ CallRule a)
    (fun a m' => PosixMemalignPost (wrt 64) 64 sT a m' ∧ m'.df = false) := by
  obtain ⟨_⟩ := WarmProve.end_exists
  refine call_at (cj.memalign sT) site_memalign (by decide) 0x20002000 64 128 fun k c e => ?_
  have h1 : reg c.data .rdi = 0x20002000#64 := e.args .rdi (by simp)
  have h2 : reg c.data .rsi = 64#64 := e.args .rsi (by simp)
  have h3 : reg c.data .rdx = 128#64 := e.args .rdx (by simp)
  refine ⟨?_, edge_rule e⟩
  unfold PosixMemalignPre
  dsimp only
  rw [h1, h2, h3]
  refine ⟨e.rtPre arg_rt, ⟨6, by decide, by decide⟩, fun i hi => e.kept _ (arg_mapped (A := 0x20002000) (n := 8) (by decide) i hi),
    by unfold NoWrap; decide, fun i hi => ?_, got_free factsS fun q hq => ?_, by decide⟩
  · have := area_off (arg_stack (rdi := 0x20002000) (rsi := 64) (rdx := 128)) (A := 0x20002000) (n := 8) (by decide) (by decide)
      (ProverAsm.Runtime.inRange_add hi)
    exact ⟨this.2, fun h => this.1 (e.scratch_in arg_rt.1 h)⟩
  · have := rgN (A := 0x20002000) (n := 8) hq (by decide)
    omega

/-- The live block's bytes are off the stack. -/
theorem block_stack [End] {k : Nat} {l : Label} {rdi rsi rdx : UInt64} {c : MachineState} (e : Edge k 0 l (mArg rdi rsi rdx) c) :
    ∀ i < 64, ¬ scratchRet c.data 64 (0x100004D0#64 + BitVec.ofNat 64 i) := fun i hi h => by
  have h1 := rgN (A := 0x100004D0) (n := 64) (ProverAsm.Runtime.inRange_add hi) (by decide)
  have h2 := arg_stack.inside (e.scratch_in arg_rt.1 h)
  omega

/-- **C12.03, `free`**: the live block of 64 bytes. -/
theorem free_call : CallAt "free" (fun a => FreePre (wrt 64) 64 sT 64 a ∧ CallRule a)
    (fun a m' => FreePost (wrt 64) 64 sT 64 a m' ∧ m'.df = false) := by
  obtain ⟨_⟩ := WarmProve.end_exists
  refine call_at (cj.free sT 64) site_free (by decide) 0x100004D0 0 0 fun k c e => ?_
  have h1 : reg c.data .rdi = 0x100004D0#64 := e.args .rdi (by simp)
  refine ⟨?_, edge_rule e⟩
  unfold FreePre
  dsimp only
  rw [h1]
  exact ⟨e.rtPre arg_rt, .inr ⟨block_live, fun i hi => e.kept _ (arg_mapped (A := 0x100004D0) (n := 64) (by decide) i hi),
    by unfold NoWrap; decide, block_stack e⟩⟩

/-- **C12.03, `realloc`**: the live block from 64 to 128 bytes. -/
theorem realloc_call : CallAt "realloc" (fun a => RtPre (wrt 64) 64 sT a ∧ (reg a .rdi, 64) ∈ sT.live ∧ Mapped a.dmem (reg a .rdi) 64 ∧
      NoWrap (reg a .rdi) 64 ∧ (∀ i < 64, ¬ scratchRet a 64 (reg a .rdi + BitVec.ofNat 64 i)) ∧ 0 < (reg a .rsi).toNat ∧ CallRule a)
    (fun a m' => let p := reg a .rdi; let n := (reg a .rsi).toNat; let q := reg m' .rax
      (∃ σ', ((q = 0 ∧ RtPost (wrt 64) 64 sT σ' (fun _ ↦ False) a m' ∧ σ'.live = sT.live ∧ Host.refuses) ∨
        (q ≠ 0 ∧ RtPostRel (wrt 64) 64 sT σ' (InRange p 64) (InRange p 64) a m' ∧ Handed 64 sT σ' (InRange p 64) a m' q n ∧
          MallocAligned n q ∧ BytesAt m'.dmem q (bytesOf a.dmem p (min 64 n)) ∧
          σ'.live = (q, n) :: sT.live.erase (p, 64))) ∧ HoleKept a m') ∧ m'.df = false) := by
  obtain ⟨_⟩ := WarmProve.end_exists
  refine call_at (cj.realloc sT 64) site_realloc (by decide) 0x100004D0 128 0 fun k c e => ?_
  have h1 : reg c.data .rdi = 0x100004D0#64 := e.args .rdi (by simp)
  have h2 : reg c.data .rsi = 128#64 := e.args .rsi (by simp)
  rw [h1, h2]
  exact ⟨e.rtPre arg_rt, block_live, fun i hi => e.kept _ (arg_mapped (A := 0x100004D0) (n := 64) (by decide) i hi),
    by unfold NoWrap; decide, block_stack e, by decide, edge_rule e⟩

/-- The vector registers before the call of `log10`: `1` in the low 64 bits of XMM0. -/
def logZ : RegZmms := { ({} : RegZmms) with zmm0 := 1#512 }

/-- The state before the call of `log10`: `mArg` with these. -/
def mLog [End] : MachineData := { mArg 0 0 0 with zmms := logZ }

theorem rtPre_zmms {rt : Runtime} {S : Nat} {σ : RtState} {m : MachineData} (z : RegZmms) (h : RtPre rt S σ m) :
    RtPre rt S σ { m with zmms := z } := h

theorem callData_zmms (m : MachineData) (z : RegZmms) (x : BitVec 64) : (callData { m with zmms := z } x).zmms = z := rfl

/-- **C12.17, `log10`**, of a positive argument. -/
theorem log10_call : CallAt "log10" (fun a => StackOk a 64 ∧ CallRule a ∧ 0 < a.zmms.zmm0.toNat % 2 ^ 64 ∧ a.zmms.zmm0.toNat % 2 ^ 64 < 2 ^ 63 ∧
    (wrt 64).DataOk (scratchRet a 64) a.dmem) (NoEffectPost 64) := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hd⟩ := site_log10
  have hr : RtPre (wrt 64) (64 + 8) sT mLog := rtPre_zmms logZ (arg_rt (rdi := 0) (rsi := 0) (rdx := 0))
  have hslot : SlotBound mLog "log10" := (hr.2.2.2.2.1.1 "log10" (by decide)).1
  have hs : StackOk mLog 8 := ProverX64V3Clmul.Runtime.StackOk.mono hr.1 (by decide)
  have hc := (edge_callData hd hslot hs).rtPre hr
  have ha : _root_.step1 Host.exe ⟨mLog, Host.addrOf k⟩ (fun st ↦ st.data = callData mLog (Host.addrOf (k + 1)).toBitVec) :=
    (got_enter hd hslot hs _).2 rfl
  have hz : (callData mLog (Host.addrOf (k + 1)).toBitVec).zmms.zmm0 = 1#512 := by
    rw [show (callData mLog (Host.addrOf (k + 1)).toBitVec).zmms = logZ from callData_zmms _ _ _]; rfl
  have hrl : CallRule (callData mLog (Host.addrOf (k + 1)).toBitVec) :=
    ⟨by rw [(edge_callData hd hslot hs).rsp]; exact (show (0x20100000#64 - 8#64).toNat % 16 = 8 by decide), (edge_callData hd hslot hs).df⟩
  have hP := And.intro hc.1 (And.intro hrl <| And.intro (show 0 < (callData mLog (Host.addrOf (k + 1)).toBitVec).zmms.zmm0.toNat % 2 ^ 64 by rw [hz, BitVec.toNat_one (by decide)]; decide)
    (And.intro (show (callData mLog (Host.addrOf (k + 1)).toBitVec).zmms.zmm0.toNat % 2 ^ 64 < 2 ^ 63 by rw [hz, BitVec.toNat_one (by decide)]; decide)
      (show (wrt 64).DataOk _ _ from fun p b hp ↦ ⟨(hp _ _ hc.2.1).2, fun hw ↦ hc.2.2.2.1 p hw (hp _ _ hc.2.1).1⟩)))
  exact ⟨k, _, _, hd, hslot, hs, ha, hP, (got_call cj.log10 hd hslot hs).2 _ ha hP, libBase_of no_data rfl⟩

/-- The state at the tail call of the destructor registration: RSP `0x20100008` (the entry of a function), the handle's word in RDX. -/
abbrev mCxa [End] : MachineData := mCall [] 0 0 (addrOf dsoHandleWordLabel)

/-- **C12.17, `__cxa_thread_atexit_impl`**: all premises of `destructorTailReturn` at the tail call of a function, on the base state, and its conclusion. -/
theorem cxa_call [End] : ∃ k, LibBase mCxa ∧ CxaThreadAtexitSpec (wrt 64) 64 ∧ CxaThreadAtexitLinked ∧
    Host.prog[k]? = some (gotJmp "__cxa_thread_atexit_impl") ∧ SlotBound mCxa "__cxa_thread_atexit_impl" ∧ RtPre (wrt 64) 64 sT mCxa ∧
    CallRule mCxa ∧ reg mCxa .rdx = addrOf dsoHandleWordLabel ∧
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf mCxa ∧ rspOf st.data = rspOf mCxa + 8#64 ∧
      st.data.df = false ∧ (reg st.data .rax).setWidth 32 = 0#32 ∧ ∃ σ', RtPost (wrt 64) 64 sT σ' (fun _ ↦ False) mCxa st.data ∧
        σ'.live = sT.live ∧ HoleKept mCxa st.data) ∨ DtorNoMemory mCxa st) ⟨mCxa, Host.addrOf k⟩ := by
  obtain ⟨k, hk⟩ := site_cxa
  have hs64 := mCall_stack (es := []) (rdi := 0) (rsi := 0) (rdx := addrOf dsoHandleWordLabel) (S := 64) (by decide)
  have hr : RtPre (wrt 64) 64 sT mCxa := hs64.rtPre factsS no_data rfl
  have hs : SlotBound mCxa "__cxa_thread_atexit_impl" := (hr.2.2.2.2.1.1 _ (by decide)).1
  have hc : CallRule mCxa := ⟨mCall_rsp _ _ _ _, rfl⟩
  have hd : reg mCxa .rdx = addrOf dsoHandleWordLabel := by
    show (UInt64.ofBitVec (addrOf dsoHandleWordLabel)).toBitVec = _
    rfl
  exact ⟨k, libBase_of no_data rfl, cj.cxa, factsS.cxa, hk, hs, hr, hc, hd,
    Deployment.C12.Target.destructorTailReturn_holds (wrt 64) 64 k sT mCxa cj.cxa factsS.cxa hk hs hr hc hd⟩

#guard_axioms memcpy_call
#guard_axioms memset_call
#guard_axioms memmove_call
#guard_axioms bcmp_call
#guard_axioms malloc_call
#guard_axioms calloc_call
#guard_axioms memalign_call
#guard_axioms free_call
#guard_axioms realloc_call
#guard_axioms log10_call
#guard_axioms cxa_call

end ProverX64V3Clmul.Runtime.Witness.Joint
