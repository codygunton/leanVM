module

public import ProverAsm.Runtime.LibcWitness.Realloc
public import ProverAsm.Runtime.LibcWitness.Pool
public import ProverAsm.Runtime.LibcWitness.Image
public import ProverAsm.Heavy
public import Bridge.ProverAsm.Statement.Runtime
public import Bridge.Elf.X64.BinaryBridge
import all Bridge.Elf.X64.BinaryBridge
public import NativeRustcX64.Callees
public import Elf.X64.Linear
public meta import Bridge.Elf.X64.BinaryBridge
public meta import Elf.X64.Frame
public meta import ProverAsm.Runtime.LibcWitness.Code
public meta import ProverAsm.Runtime.LibcWitness.Image
public meta import Bridge.NativeRustcX64.Code.Common.Memcpy
public meta import Bridge.NativeRustcX64.Code.Common.Memset
public meta import Bridge.ProverAsm.Statement.Runtime
public meta import Bridge.ProverAsm.Statement.Runtime.Pool
public meta import ProverAsm.Runtime.LibcWitness.Heap
public meta import ProverAsm.Runtime.LibcWitness.Confine

/-!
# The witness host

`host`: the `Host` that `mkX64Host` builds from `spec`, the witness's C library (`libc`), rustc's
`memcpy` and `memset`, and `TOPOLOGY` and `POOL` as read-only sections, at `lay`. No instruction
of it writes the vector registers or the direction flag (`host_dfKept`).

The kernel checks the layout through `structuralOk_of_linear` and `host_all` over the code
functions of `spec` (`mkX64Host_prog_all`), never evaluating `mkX64Host`'s program.
-/

public section

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime

/-- A host whose program writes neither the vector registers nor the direction flag keeps the
direction flag. -/
theorem dfKept_of_all [h : Host] (hall : h.prog.all noZmmsDf = true) : DfKept := by
  have e : stripZmmsDfHost h = h := by
    obtain ⟨prog, layout, had⟩ := h
    change prog.all noZmmsDf = true at hall
    have hp : stripProg zmmsDfKeep ⟨prog, layout, had⟩ = prog := by
      apply List.ext_getElem?
      intro i
      rw [stripProg, List.getElem?_map, @Host.exe_getElem? ⟨prog, layout, had⟩ i]
      cases hd : prog[i]? with
      | none => rfl
      | some d =>
        have hno : noZmmsDf d = true := List.all_eq_true.mp hall d (List.mem_of_getElem? hd)
        simp [stripWith, zmmsDfKeep, hno]
    have hl : ∀ q (_ : q = prog), HEq (stripLayout ⟨prog, layout, had⟩ q) layout := by
      intro q hq
      subst hq
      cases layout
      rfl
    have mk : ∀ {p p' : Program} {l : Kraken.Layout p} {l' : Kraken.Layout p'} {a a'},
        p = p' → HEq l l' → (Host.mk p l a : Host) = Host.mk p' l' a' := by
      intro p p' l l' a a' hpp hll
      subst hpp
      cases hll
      rfl
    exact mk hp (hl _ hp)
  exact e ▸ dfKept_stripZmmsDf h

/-- `lea d(b), r`, `mov r, d(b)`, `mov d(b), r`, `mov $i, r` and `call l`, 64 bits wide. -/
@[expose] def leaI (r b : Reg64) (d : Int64) : Instr := .regular .W64 .W64 (.lea (.low r .W64) ⟨some (.reg b), none, .int64 d⟩)
@[expose] def stI (b : Reg64) (d : Int64) (r : Reg64) : Instr :=
  .regular .W64 .W64 (.mov (.mem ⟨some (.reg b), none, .int64 d⟩) (.regOrMem (.reg (.low r .W64))))
@[expose] def ldI (r b : Reg64) (d : Int64) : Instr :=
  .regular .W64 .W64 (.mov (.reg (.low r .W64)) (.regOrMem (.mem ⟨some (.reg b), none, .int64 d⟩)))
@[expose] def immI (r : Reg64) (i : Int64) : Instr := .regular .W64 .W64 (.mov (.reg (.low r .W64)) (.imm (.int64 i)))
@[expose] def callI (l : Label) : Instr := .regular .W64 .W64 (.call (.rel (.sub (.label l) .after_current_instruction)))
@[expose] def retI : Instr := .regular .W64 .W64 .ret

/-- The code of the job that the witness host carries for the test with two workers (`TwoOnce.lean`), without its label. A
claim keeps the address of its task's word (RDI + 8 RSI) and the job's data in its frame, calls `malloc(64)` and stores the
pointer in that word; then it calls `Once::call` on the job's `Once` word (data + 16), with the closure `initCode`. -/
@[expose] def pairCode : List Instr := [
  .regular .W64 .W64 (.lea (.low .rax .W64) ⟨some (.reg .rdi), some ⟨.rsi, .W64⟩, .int64 0⟩),
  leaI .rsp .rsp (-24), stI .rsp 0 .rax, stI .rsp 8 .rdi, immI .rdi 64, callI "malloc",
  ldI .rcx .rsp 0, stI .rcx 0 .rax, ldI .rsi .rsp 8, leaI .rdi .rsi 16, leaI .rdx .rsi 32,
  callI "_RNvMs0_NtNtNtNtCs8ZKwes1zzDd_3std3sys4sync4once5futexNtB5_4Once4call",
  leaI .rsp .rsp 24, retI]

/-- The closure of the job's `Once`: it calls `malloc(64)` and stores the pointer in the shared value (data + 24). -/
@[expose] def initCode : List Instr := [
  leaI .rax .rdi 24, leaI .rsp .rsp (-8), stI .rsp 0 .rax, immI .rdi 64, callI "malloc",
  ldI .rcx .rsp 0, stI .rcx 0 .rax, leaI .rsp .rsp 8, retI]

/-- The job and its closure, after their labels. -/
def pairJob : List Directive := .label "libcw_pair_job" :: pairCode.map .instr
def pairInit : List Directive := .label "libcw_pair_init" :: initCode.map .instr

/-- The offset of `CURRENT`, and the rest of std's statics that the two setups name (`spawnStatics`, `topoStatics`). -/
@[expose] def stdLabels : List Label := [currentDtpoffLabel, spawnMinLabel, minStackDlsymLabel, envLockLabel, statxStateLabel,
  "_RNvNtNtNtCskADBYZwJmSU_4core2io5error12os_functions12OS_FUNCTIONS", "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux9getrandom6DEVICE", "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux9getrandom19GETRANDOM_AVAILABLE.0",
  "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux9getrandom23GRND_INSECURE_AVAILABLE.0", keysDtpoffLabel]

/-- The witness's functions and sections. -/
@[expose] def spec : X64ElfSpec where
  codeFns := [("libc", libc), (Common.Memcpy.entryLabel, Common.Memcpy.code),
    (Common.Memset.entryLabel, Common.Memset.code), ("libcw_pair_job", pairJob),
    ("libcw_pair_init", pairInit)]
  rodataSecs := [(topologyLabel, List.replicate 24 0), (poolLabel, List.replicate 16 0),
    (globalPanicCountLabel, List.replicate 8 0), (workerIdDtpoffLabel, [])] ++ ((startLocals ++ startStatics).map (·.1) ++ stdLabels ++ imgMap.map (·.1)).map fun l ↦ (l, [])
  gotSyms := []
  hiddenSyms := []

/-- A layout of `spec`: every instruction, alignment and no-op 4 bytes, the functions at multiples of `0x100000`;
`WORKER_ID`'s `@DTPOFF` `0x80`, the offsets of `startLocals` from `0x90`, `CURRENT`'s `0x98`, `KEYS`' `0xD8`; `startStatics` from `0x9200`,
the rest of `stdLabels` from `0x9300`, `TOPOLOGY` at `topoW`, `POOL` at `poolW` and `GLOBAL_PANIC_COUNT` at `panicW`; the GOT slots of
`runtimeSyms` and `threadSyms`, in their order, 8 bytes apart from `gotW`; the setups' image and the other slots as `imgMap` and `slotMap` have them. -/
@[expose] def lay : X64ElfLayout where
  codeAddrs := [0x100000, 0x200000, 0x300000, 0x400000, 0x500000]
  instrSizes := spec.codeFns.map fun f ↦ (f.2.filter NativeRustc.ElfWitness.sizedByLayout).map fun _ ↦ 4
  rodataAddrs := [0x8000, 0x8800, 0x9800, 0x80, 0x90, 0xA0, 0xA8, 0xC8, 0x9200, 0x9208, 0x9218, 0x9220,
    0x98, 0x9300, 0x9308, 0x9310, 0x9320, 0x9328, 0x9330, 0x9338, 0x9339, 0xD8] ++ imgMap.map (·.2)
  gotAddrs := ((runtimeSyms ++ threadSyms).zipIdx.map fun (l, j) ↦ (l, gotW.toNat + 8 * j)) ++ slotMap

/-- The layout passes `mkX64Host`'s checks, by the kernel through `structuralOk_of_linear` (each
section walked once, no radix tree). -/
theorem lay_structuralOk : lay.structuralOk spec = true := by
  apply structuralOk_of_linear <;> decide +kernel

/-- **The witness host.** -/
@[expose] instance host : Host := mkX64Host spec lay lay_structuralOk

/-- No directive of the host writes the vector registers or the direction flag: none of the code
functions' does (`noZmmsDf` holds of every label, data word and byte array). -/
theorem host_all : host.prog.all noZmmsDf = true :=
  mkX64Host_prog_all spec lay lay_structuralOk noZmmsDf (by decide +kernel) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl)

/-- The host's program has only the instructions of `plainOp`: no `xchg`, no `lock` prefix. -/
theorem host_plain : host.prog.all plain = true :=
  mkX64Host_prog_all spec lay lay_structuralOk plain (by decide +kernel) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)

theorem host_dfKept : DfKept := dfKept_of_all host_all

/-- Where a structurally checked layout does not start at `0`, no directive is there. -/
theorem addrOf_ne_zero (s : X64ElfSpec) (l : X64ElfLayout) (hst : l.structuralOk s = true)
    (h0 : (NativeRustc.ElfWitness.flatStartAddr (l.sortedSections s)).toBitVec.toNat ≠ 0) (k : Nat) :
    @Host.addrOf (mkX64Host s l hst) k ≠ 0 := by
  have hst' := hst
  simp only [X64ElfLayout.structuralOk, Bool.and_eq_true] at hst'
  have hne : l.sortedSections s ≠ [] := fun h ↦ h0 (by rw [h]; rfl)
  have hw := NativeRustc.ElfWitness.flatSecsOk_noWrap (l.flatLayout s) (.int64 0) (l.sortedSections s) hne rfl hst'.1.2
  dsimp only at hw
  intro he
  have he' : ((l.flatLayout s).apply (NativeRustc.ElfWitness.flattenProg (.int64 0) (l.sortedSections s))).addrOf k = 0 := by
    rw [← NativeRustc.ElfWitness.Sizes.toLayout_apply]
    exact he
  have hs := NativeRustc.ElfWitness.sizeBefore_le_total
    ((l.flatLayout s).apply (NativeRustc.ElfWitness.flattenProg (.int64 0) (l.sortedSections s))) k
  unfold Kraken.Executable.addrOf at he'
  have h1 := congrArg (fun x : Int64 ↦ x.toBitVec.toNat) he'
  dsimp only at h1
  rw [Int64.toBitVec_add, BitVec.toNat_add] at h1
  change (_ + (BitVec.ofNat 64 _).toNat) % 2 ^ 64 = 0 at h1
  rw [BitVec.toNat_ofNat] at h1
  change (NativeRustc.ElfWitness.flatStartAddr (l.sortedSections s)).toBitVec.toNat + _ < 2 ^ 64 at hw
  change ((NativeRustc.ElfWitness.flatStartAddr (l.sortedSections s)).toBitVec.toNat + _) % 2 ^ 64 = 0 at h1
  omega

/-- No directive of the host is at the address `0`. -/
theorem host_addr_ne (k : Nat) : Host.addrOf k ≠ 0 :=
  addrOf_ne_zero spec lay lay_structuralOk (by decide +kernel) k

theorem host_libc : ∃ k, NativeRustcX64.Placed libc k :=
  (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 0 (by decide)

theorem host_memcpy : ∃ k, NativeRustcX64.Placed Common.Memcpy.code k :=
  (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 1 (by decide)

theorem host_memset : ∃ k, NativeRustcX64.Placed Common.Memset.code k :=
  (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 2 (by decide)

/-- A section's address. -/
theorem host_sec (i : Nat) (hi : i < spec.rodataSecs.length) :
    addrOf (spec.rodataSecs[i]'hi).1 = BitVec.ofNat 64 (lay.rodataAddrs.getD i 0) :=
  congrArg Int64.toBitVec ((X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.1 i hi)

/-- `WORKER_ID`'s `@DTPOFF` in the witness host. -/
theorem host_wid : addrOf workerIdDtpoffLabel = 0x80#64 := host_sec 3 (by decide +kernel)

/-- `CURRENT`'s: the witness's runtime fits the host (`RuntimeFits`). -/
theorem host_current : addrOf currentDtpoffLabel = curW := host_sec 12 (by decide +kernel)

/-- The offsets of the words that a worker writes when it starts: none in `CURRENT`. -/
theorem host_startLocals : ∀ l ∈ startLocals, ∃ o, 0x90 ≤ o ∧ o + l.2 ≤ 0x100 ∧ (o + l.2 ≤ 0x98 ∨ 0xA0 ≤ o) ∧ addrOf l.1 = BitVec.ofNat 64 o := by
  intro l hl
  simp only [startLocals, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact ⟨0x90, by decide, by decide, by decide, host_sec 4 (by decide +kernel)⟩
  · exact ⟨0xA0, by decide, by decide, by decide, host_sec 5 (by decide +kernel)⟩
  · exact ⟨0xA8, by decide, by decide, by decide, host_sec 6 (by decide +kernel)⟩
  · exact ⟨0xC8, by decide, by decide, by decide, host_sec 7 (by decide +kernel)⟩

/-- The statics that a worker writes when it starts. -/
theorem host_startStatics : ∀ l ∈ startStatics, ∃ a, 0x9200 ≤ a ∧ a + l.2 ≤ 0x9300 ∧ addrOf l.1 = BitVec.ofNat 64 a := by
  intro l hl
  simp only [startStatics, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact ⟨0x9200, by decide, by decide, host_sec 8 (by decide +kernel)⟩
  · exact ⟨0x9208, by decide, by decide, host_sec 9 (by decide +kernel)⟩
  · exact ⟨0x9218, by decide, by decide, host_sec 10 (by decide +kernel)⟩
  · exact ⟨0x9220, by decide, by decide, host_sec 11 (by decide +kernel)⟩

/-! ### std's statics that the setups name -/

theorem host_dlsym : addrOf minStackDlsymLabel = 0x9308#64 := host_sec 14 (by decide +kernel)
theorem host_envLock : addrOf envLockLabel = 0x9310#64 := host_sec 15 (by decide +kernel)
theorem host_device : addrOf "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux9getrandom6DEVICE" = 0x9330#64 := host_sec 18 (by decide +kernel)
theorem host_spawnHooks : addrOf spawnHooksDtpoffLabel = 0xC8#64 := host_sec 7 (by decide +kernel)

/-- `ThreadId`'s `COUNTER`: the number of the next thread. -/
@[expose] def threadCounterLabel : Label := "_RNvNvMNtNtCs8ZKwes1zzDd_3std6thread2idNtB4_8ThreadId3new7COUNTER"

/-- Its address in the witness host. -/
abbrev ctrW : BitVec 64 := 0x9200#64

theorem host_counter : addrOf threadCounterLabel = ctrW := host_sec 8 (by decide +kernel)

theorem host_spawnMin : addrOf spawnMinLabel = 0x9300#64 := host_sec 13 (by decide +kernel)

/-- The statics that a worker's start writes. -/
theorem host_starts : startStatics.map (fun l ↦ (addrOf l.1, l.2)) =
    [(ctrW, 8), (0x9208#64, 16), (0x9218#64, 8), (0x9220#64, 8)] := by
  simp only [startStatics, List.map_cons, List.map_nil]
  exact congr (congrArg _ (congrArg (·, 8) (host_sec 8 (by decide +kernel)))) (congr (congrArg _ (congrArg (·, 16) (host_sec 9 (by decide +kernel))))
    (congr (congrArg _ (congrArg (·, 8) (host_sec 10 (by decide +kernel)))) (congrArg (fun a ↦ [(a, 8)]) (host_sec 11 (by decide +kernel)))))

theorem counter_mem [Kraken.Labels] (tb : BitVec 64) : (addrOf threadCounterLabel, 8) ∈ spawnStatics tb := by
  simp [spawnStatics, startStatics, threadCounterLabel]

/-- The GOT slots of `threadSyms`, after the runtime's. -/
theorem host_threadGot : ∀ l ∈ threadSyms, ∃ a, 0xA068 ≤ a ∧ a + 8 ≤ 0xA100 ∧ gotAddr l = BitVec.ofNat 64 a := by
  have hc : ∀ l ∈ threadSyms, ∃ j < 6, lay.lookupGot l = some (0xA068 + 8 * j) := by decide +kernel
  intro l hl
  obtain ⟨j, hj, h⟩ := hc l hl
  exact ⟨0xA068 + 8 * j, by omega, by omega,
    congrArg Int64.toBitVec ((X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.2 l _ h)⟩

theorem host_topo : addrOf topologyLabel = topoW := by
  have := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.1 0 (by decide +kernel)
  unfold addrOf
  exact (congrArg Int64.toBitVec this).trans (by decide)

theorem host_pool : addrOf poolLabel = poolW := by
  have := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.1 1 (by decide +kernel)
  unfold addrOf
  exact (congrArg Int64.toBitVec this).trans (by decide)

theorem host_panic : addrOf globalPanicCountLabel = panicW := by
  have := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.1 2 (by decide +kernel)
  unfold addrOf
  exact (congrArg Int64.toBitVec this).trans (by decide)

/-- The runtime's GOT slots: the `j`-th of `runtimeSyms` at `gotW + 8 j`. -/
theorem host_got : ∀ l ∈ runtimeSyms,
    gotAddr l = gotW + BitVec.ofNat 64 (8 * runtimeSyms.idxOf l) := by
  have h := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.2
  have hc : ∀ l ∈ runtimeSyms, (Int64.ofNat ((lay.lookupGot l).getD 0)).toBitVec =
      gotW + BitVec.ofNat 64 (8 * runtimeSyms.idxOf l) := by decide +kernel
  have hs : ∀ l ∈ runtimeSyms, (lay.lookupGot l).isSome = true := by decide +kernel
  intro l hl
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hs l hl)
  unfold gotAddr
  rw [h l a ha]
  have := hc l hl
  rwa [ha, Option.getD_some] at this

end ProverAsm.Runtime.LibcWitness

end
