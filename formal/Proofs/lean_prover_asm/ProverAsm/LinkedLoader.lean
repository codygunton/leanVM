module

public import Bridge.ProverAsm.StatementX64.BinaryX64
import Elf.X64.Linear
import Elf.X64.LoaderSlot
import ProverAsm.Runtime.LibcWitness.Bcmp

/-!
# The loader row's slot requirement (untrusted)

`loaderBounds_slot`: `LoaderBounds` requires the loader slot of EVERY loader-bound symbol, `abort`
included, so an image without one fails it rather than passing vacuously. The negative case: an image
without `abort`'s slot (here the empty file, which `x64LoaderSlot` cannot parse) does not meet
`LoaderBounds`. `flatSecsOk_sorted`: accepted sections are pairwise apart. `placed_of_mem_X`: each section of `X` is placed on the extension host, from its
address. `pltJmp_of_instance`: on the host of a `LinkedRuntimeInstance`, the stub `pltStubSec` that it
places at `x64PltStub` (Kraken's `jmpq *_Unwind_Resume@GOTPCREL(%rip)`) jumps through the slot: from the
stub's label, with the slot holding `_Unwind_Resume`'s address, the machine reaches it in the same state
(`PltJmp "_Unwind_Resume"`, derived, not assumed). Its proof follows the witness's
`LibcWitness.tlsGetAddr_plt`.
-/

namespace ProverAsm.Statement.X64

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open NativeRustcX64.Sym (loadInt_of_get? ofBytes_natCast)
open ProverAsm.Runtime.LibcWitness (wordOf_eq_ofBytes)
open Kraken.X64 (Operation)

public section

/-- `LoaderBounds` gives every loader-bound symbol's slot. -/
theorem loaderBounds_slot {elfBytes : ByteArray} {bias : Nat} {loaded : Label → Option Nat}
    (h : LoaderBounds elfBytes bias loaded) {l : Label} (hl : l ∈ proverLoaderSyms) :
    (x64LoaderSlot elfBytes l).isSome := by
  obtain ⟨-, s, hs, -⟩ := h.2.2.2 l hl
  simp [hs]

/-- **A GOT slot's word on the linked process**: the slot that the code reads holds the symbol's label, and it does not
wrap around. `hg` is `LinkedRuntimeInstance`'s clause of the slot labels. -/
theorem gotSlot_of_loader [Kraken.Labels] {elfBytes : ByteArray} {bias : Nat} {loaded : Label → Option Nat}
    {m : MachineData} (hB : LoaderBounds elfBytes bias loaded) (hI : LoaderImage elfBytes bias loaded m)
    {l : Label} (hl : l ∈ proverLoaderSyms)
    (hg : ∃ s, x64LoaderSlot elfBytes l = some s ∧
      Kraken.Labels.label? (gotLabel l) = some (Int64.ofNat s)) :
    ProverAsm.Runtime.WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧
      NoWrap (gotAddr l) 8 := by
  obtain ⟨s, hs, hlab⟩ := hg
  obtain ⟨-, s1, h1, hb⟩ := hB.2.2.2 l hl
  obtain ⟨s2, h2, hw, he⟩ := hI l hl
  obtain rfl : s = s1 := Option.some.inj (hs.symm.trans h1)
  obtain rfl : s = s2 := Option.some.inj (hs.symm.trans h2)
  have ha : gotAddr l = BitVec.ofNat 64 s := by
    unfold gotAddr
    rw [Kraken.Labels.label!_of_label? hlab]
    rfl
  rw [ha, he]
  refine ⟨hw, ?_⟩
  unfold NoWrap
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **The labels of the loader's slots** on a `LinkedRuntimeInstance`: each function that the ingested code or a setup
calls through a GOT slot has its slot label at the slot that the loader fills. -/
theorem gotLabel_of_instance {elfBytes : ByteArray} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}
    {hX : lay.structuralOkExt proverX64ElfSpec X = true} {bias : Nat} {loaded : Label → Option Nat}
    (h : LinkedRuntimeInstance elfBytes lay X hX bias loaded) {l : Label} (hl : l ∈ proverGotSyms ++ setupLoaderSyms) :
    letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
    ∃ s, x64LoaderSlot elfBytes l = some s ∧ Kraken.Labels.label? (gotLabel l) = some (Int64.ofNat s) := by
  obtain ⟨-, -, -, -, -, -, -, hG, hS, -⟩ := h
  rcases List.mem_append.mp hl with hl | hl
  · obtain ⟨s, h1, -, h2⟩ := hG l hl
    exact ⟨s, h1, h2⟩
  · exact hS l hl

/-- **The loader's slots of two functions are apart**, as the code addresses them. -/
theorem gotSlots_apart [Kraken.Labels] {elfBytes : ByteArray} {bias : Nat} {loaded : Label → Option Nat}
    (hB : LoaderBounds elfBytes bias loaded) {l l' : Label} (hl : l ∈ proverLoaderSyms) (hl' : l' ∈ proverLoaderSyms)
    (hg : ∃ s, x64LoaderSlot elfBytes l = some s ∧ Kraken.Labels.label? (gotLabel l) = some (Int64.ofNat s))
    (hg' : ∃ s, x64LoaderSlot elfBytes l' = some s ∧ Kraken.Labels.label? (gotLabel l') = some (Int64.ofNat s))
    (hne : l ≠ l') : Apart (gotAddr l) 8 (gotAddr l') 8 := by
  have key : ∀ {l : Label}, l ∈ proverLoaderSyms →
      (∃ s, x64LoaderSlot elfBytes l = some s ∧ Kraken.Labels.label? (gotLabel l) = some (Int64.ofNat s)) →
      x64LoaderSlot elfBytes l = some (gotAddr l).toNat := by
    intro l hl ⟨s, hs, hlab⟩
    obtain ⟨-, s1, h1, hb⟩ := hB.2.2.2 l hl
    obtain rfl : s = s1 := Option.some.inj (hs.symm.trans h1)
    have ha : gotAddr l = BitVec.ofNat 64 s := by
      unfold gotAddr
      rw [Kraken.Labels.label!_of_label? hlab]
      rfl
    rw [ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hs
  exact x64LoaderSlot_apart (key hl hg) (key hl' hg') hne

/-- **A symbol that no object defines**: its label is `0`, so its slot holds `0`. -/
theorem label_of_missing [Kraken.Labels] {elfBytes : ByteArray} {bias : Nat} {loaded : Label → Option Nat}
    {m : MachineData} (hI : LoaderImage elfBytes bias loaded m) {l : Label} (hl : l ∈ proverLoaderSyms)
    (h0 : loaded l = none) : (Kraken.label! l).toBitVec.toNat = 0 := by
  obtain ⟨-, -, -, he⟩ := hI l hl
  rw [he, h0, boundWord]

/-- **A weak symbol that an object defines** has a label that is not `0`: the code's test takes it for present. The
file is an accepted one, so its own first byte is at the bias. -/
theorem label_ne_zero_of_present [Kraken.Labels] {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf proverX64ElfSpec elfBytes lay = .ok ()) {bias : Nat} {loaded : Label → Option Nat}
    {m : MachineData} (hB : LoaderBounds elfBytes bias loaded) (hI : LoaderImage elfBytes bias loaded m)
    {l : Label} (hl : l ∈ proverLoaderSyms) (hw : l ∈ proverWeakSyms) {a : Nat} (ha : loaded l = some a) :
    (Kraken.label! l).toBitVec.toNat ≠ 0 := by
  obtain ⟨-, -, -, he⟩ := hI l hl
  obtain ⟨-, hO, hb, hs⟩ := hB
  have hlt := (hs l hl).1 a ha
  have hn : a ≠ bias := fun e ↦ hO (verifyX64Elf_inImage_zero hok rfl) l hw (by rw [ha, e])
  rw [he, ha]
  clear he
  show modelAddr bias a ≠ 0
  unfold modelAddr
  omega

/-- The loader's functions with a slot on the F2 line: `proverGotSyms ++ setupLoaderSyms` before the union's ingested code
read seven of the setups' slots. -/
private def f2SlotSyms : List Label :=
  ["malloc", "calloc", "realloc", "posix_memalign", "free", "memcpy", "memmove", "memset", "bcmp", "syscall",
    "log10", "__cxa_thread_atexit_impl", "__errno_location", "close", "dlsym", "getpid", "getrandom",
    "pthread_attr_destroy", "pthread_attr_init", "pthread_attr_setstacksize", "pthread_create", "pthread_detach",
    "pthread_setspecific", "read", "sched_getaffinity", "sysconf", "write", "open64", "lseek64", "fstat64",
    "stat64", "statx", "getenv", "strlen", "pthread_self", "pthread_setname_np", "pthread_key_create",
    "pthread_key_delete"]

/-- Seven names moved from `setupLoaderSyms` to `proverGotSyms`; the two lists together have the same members, each once,
so the conditions on the loader (`proverLoaderSyms`) are the same. -/
example : (proverGotSyms ++ setupLoaderSyms).Perm f2SlotSyms ∧ f2SlotSyms.Nodup := by decide +kernel

/-- `SCRATCH`'s `…@TLSLD` operand is one of the thread-locals the code reaches. -/
theorem scratchTlsIndexLabel_mem : ProverAsm.Runtime.scratchTlsIndexLabel ∈ tlsIndexSyms := by
  decide

/-- A `…@TLSLD` operand names its thread-local. -/
theorem tlsSymOf_append (s : String) : tlsSymOf (s ++ "@TLSLD") = s := by
  rw [tlsSymOf, String.length_append, Nat.add_sub_cancel, String.toList_append,
    List.take_left' String.length_toList, String.ofList_toList]

/-- `SCRATCH`'s `…@TLSLD` operand names `SCRATCH`. -/
theorem tlsSymOf_scratch : tlsSymOf ProverAsm.Runtime.scratchTlsIndexLabel = ProverAsm.Runtime.scratchLabel := by
  rw [show ProverAsm.Runtime.scratchTlsIndexLabel = ProverAsm.Runtime.scratchLabel ++ "@TLSLD" by decide,
    tlsSymOf_append]

/-- `SCRATCH`'s `@DTPOFF` operand is the one `LinkedTlsLayout` binds for its `…@TLSLD` operand. -/
theorem scratchDtpoffLabel_eq : dtpoffLabelOf ProverAsm.Runtime.scratchTlsIndexLabel = ProverAsm.Runtime.scratchDtpoffLabel := by
  rw [dtpoffLabelOf, tlsSymOf_scratch, x64DtpoffLabel]
  decide

/-- **`SCRATCH`'s `@DTPOFF` label on the linked host**, from the ELF's thread-local layout: the host's labels
RESOLVE it (`label?`, not `label!`'s default) to `SCRATCH`'s thread-pointer offset in the ELF's TLS segment,
modulo `2^64`. The assembly-level end statements need no resolution premise (`label!` is total, and they take the
workers' scratches at whatever value the code adds, `hostScratchOff`); on the linked host this is the fact that
the value is the ELF's own. -/
theorem scratch_label_of_layout [Kraken.Labels] {elfBytes : ByteArray} (h : LinkedTlsLayout elfBytes) :
    ∃ va memsz al v, x64TlsSegment elfBytes = some (va, memsz, al) ∧
      x64TlsSymValue elfBytes ProverAsm.Runtime.scratchLabel = some v ∧
      Kraken.Labels.label? ProverAsm.Runtime.scratchDtpoffLabel = some (Int64.ofInt (x64TlsTpoff v memsz al)) := by
  obtain ⟨va, memsz, al, hseg, -, hall⟩ := h
  obtain ⟨v, hv, hl⟩ := hall _ scratchTlsIndexLabel_mem
  rw [scratchDtpoffLabel_eq] at hl
  rw [tlsSymOf_scratch] at hv
  exact ⟨va, memsz, al, v, hseg, hv, hl⟩

/-- **The linked host resolves `SCRATCH`'s `@DTPOFF` label.** -/
theorem scratch_resolved_of_layout [Kraken.Labels] {elfBytes : ByteArray} (h : LinkedTlsLayout elfBytes) :
    (Kraken.Labels.label? ProverAsm.Runtime.scratchDtpoffLabel).isSome := by
  obtain ⟨_, _, _, _, _, _, hl⟩ := scratch_label_of_layout h
  simp [hl]

/-- **Accepted sections are pairwise apart**: `flatSecsOk` checks each sorted section against the next; by
transitivity every earlier section ends before every later one starts. On the linked host this gives the
apartness of any two checked sections (GOT slots, statics, relocated tables, code) and of the further
sections `X`, with no runtime premise. -/
theorem flatSecsOk_sorted {I C : Type} (l : Sizes) :
    ∀ (secs : List (FlatSec I C)) (k : Nat), flatSecsOk l secs k = true →
      ∀ (i j : Nat) (hij : i < j) (hj : j < secs.length),
        secs[i].vaddr + secs[i].byteLen ≤ secs[j].vaddr
  | [], _, _, _, _, _, hj => by simp at hj
  | [_], _, _, i, j, hij, hj => by simp at hj; omega
  | s₁ :: s₂ :: rest, k, h, i, j, hij, hj => by
    simp only [flatSecsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨-, h12⟩, hrest⟩ := h
    have ih := flatSecsOk_sorted l (s₂ :: rest) _ hrest
    match i, j with
    | 0, 1 => simpa using h12
    | 0, j + 2 =>
      have := ih 0 (j + 1) (by omega) (by simpa using hj)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this ⊢
      omega
    | i + 1, j + 1 =>
      simpa using ih i j (by omega) (by simpa using hj)

/-- **A section of `X` is placed** on the extension host. -/
theorem placed_of_mem_X {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}
    (hst : lay.structuralOkExt spec X = true) {sec : FlatSec Instr ConstExpr} (hs : sec ∈ X) :
    letI : Host := mkX64HostExt spec lay X hst
    ∃ k, Placed sec.prog k ∧ Host.addrOf k = Int64.ofNat sec.vaddr :=
  X64ElfLayout.structuralOkExt_placed spec lay X hst (List.mem_append_right _ hs)

/-- **A `@DTPOFF` window resolves on the extension host**: the label of each window of
`lay.dtpoffAddrs` is RESOLVED (`label?`) at the window's address. -/
theorem dtpoff_label_ext {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}
    (hst : lay.structuralOkExt spec X = true) {l : Label} {va : Nat} (h : (l, va) ∈ lay.dtpoffAddrs) :
    letI : Host := mkX64HostExt spec lay X hst
    Kraken.Labels.label? l = some (Int64.ofNat va) := by
  letI : Host := mkX64HostExt spec lay X hst
  obtain ⟨k, hp, ha⟩ :=
    X64ElfLayout.structuralOkExt_placed spec lay X hst (List.mem_append_left X (mem_rawSections_dtpoff spec lay h))
  have h0 : Host.prog.findIdx? (· = .label l) = some k :=
    hp.2 0 (by simp [x64DtpoffFlatSec])
  have hk : Host.prog.findIdx? (·.isLabel l) = some k := by
    rw [← h0]
    congr 1
    funext d
    exact Bool.eq_iff_iff.mpr (by simp [Kraken.Directive.isLabel_iff])
  exact (Kraken.label?_eq_some_addrOf hk).trans (congrArg some ha)

/-- **The linked ELF's thread-local layout from acceptance** (`LinkedElfTheorems`' `LinkedTlsLayout`
conjunct), on the extension host: lane A's `verifyX64Elf_tls` gives the segment, its residue and each
thread-local's value and window; `dtpoff_label_ext` resolves the window's label; the window's address is
the thread-pointer offset modulo `2 ^ 64` (`int64_ofNat_emod_toNat`). -/
theorem linkedTlsLayout_of_verify {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf proverX64ElfSpec elfBytes lay = .ok ())
    {X : List (FlatSec Instr ConstExpr)} (hX : lay.structuralOkExt proverX64ElfSpec X = true) :
    letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
    LinkedTlsLayout elfBytes := by
  letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
  obtain ⟨va, memsz, al, hseg, hres, hall⟩ :=
    verifyX64Elf_tls hok (by simp [proverX64ElfSpec, tlsIndexSyms])
  refine ⟨va, memsz, al, hseg, hres, fun ld hld => ?_⟩
  obtain ⟨v, hv, -, hw⟩ := hall (tlsSymOf ld) (List.mem_map_of_mem hld)
  refine ⟨v, hv, ?_⟩
  rw [dtpoffLabelOf, dtpoff_label_ext hX hw, int64_ofNat_emod_toNat]

/-- **The placed stub jumps through `_Unwind_Resume`'s slot** (`PltJmp`), on the host of a
`LinkedRuntimeInstance`: from the stub's label `_Unwind_Resume@PLT`, one zero-size step past the label,
then `jmpq *_Unwind_Resume@GOTPCREL(%rip)`, whose effective address is the slot (`gotAddr`) and whose
target is the word read there. -/
theorem pltJmp_of_instance {elfBytes : ByteArray} {lay : X64ElfLayout}
    {X : List (FlatSec Instr ConstExpr)} {hX : lay.structuralOkExt proverX64ElfSpec X = true}
    {bias : Nat} {loaded : Label → Option Nat} (h : LinkedRuntimeInstance elfBytes lay X hX bias loaded) :
    letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
    ProverAsm.Runtime.PltJmp "_Unwind_Resume" := by
  letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨p, -, -, -, hmem, -, -⟩, -⟩ := h
  obtain ⟨k, hp, -⟩ := placed_of_mem_X hX hmem
  intro m hw
  have hl : Kraken.label! ("_Unwind_Resume" ++ "@PLT") = Host.addrOf k :=
    label_eq_addrOf (by simpa [pltStubSec, x64CodeFlatSec, labelFirst] using hp.2 0 (by
      simp [pltStubSec, x64CodeFlatSec]))
  have hk : ([.label ("_Unwind_Resume" ++ "@PLT"), .instr (pltStubInstr "_Unwind_Resume")] :
      List Directive).IsInfixAt Host.prog k := hp.1
  rw [hl]
  refine (Host.eventually_of_interp (p := [.instr (pltStubInstr "_Unwind_Resume")]) hk
    (post := fun st ↦ st = ⟨m, Host.addrOf (k + 1)⟩) ?_).bind fun st e ↦ ?_
  · simp [Directive.interp, Kraken.Effects.All]
  · subst e
    refine Host.eventually_of_interp (p := []) hk.cons.2 ?_
    have hld : Mem.loadInt m.dmem (gotAddr "_Unwind_Resume") 8 =
        some ((Kraken.label! "_Unwind_Resume").toBitVec.toNat : Int) := by
      rw [loadInt_of_get? m.dmem _ 8 (fun i ↦ (m.dmem.get? (gotAddr "_Unwind_Resume" +
        BitVec.ofNat 64 i)).getD 0) fun i hi ↦ ?_, ofBytes_natCast, ← wordOf_eq_ofBytes, hw.2]
      have := hw.1 i hi
      revert this
      cases m.dmem.get? (gotAddr "_Unwind_Resume" + BitVec.ofNat 64 i) <;> simp
    have ha : ∀ u : Int64, BitVec.zeroExtend 64 (BitVec.ofInt Width.W64.bits
        (u.toInt + 0 + (Kraken.label! (gotLabel "_Unwind_Resume") - u).toInt)) =
        gotAddr "_Unwind_Resume" := fun u ↦ by
      rw [gotAddr]
      generalize Kraken.label! (gotLabel "_Unwind_Resume") = L
      simp only [Int.add_zero, Int64.toInt, Int64.toBitVec_sub, Width.bits]
      rw [BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.ofInt_toInt, BitVec.add_comm,
        BitVec.sub_add_cancel]
      rfl
    simp only [pltStubInstr, Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp,
      AddrExpr.interp, MachineData.load, ConstExpr.interp!]
    rw [ha, show Width.W64.bytes = 8 from rfl, hld]
    unfold Kraken.require_access
    dsimp only
    split <;> simp [Kraken.Effects.All, BitVec.ofInt_natCast]

end

/-- An image without `abort`'s loader slot fails `LoaderBounds`. -/
example : ¬ LoaderBounds ByteArray.empty 0 (fun _ ↦ some 0) := fun h ↦ by
  have hs := loaderBounds_slot h (l := "abort") (by simp [proverLoaderSyms, proverImportedStops])
  have h0 : x64LoaderSlot ByteArray.empty "abort" = none := by decide
  simp [h0] at hs

end ProverAsm.Statement.X64
