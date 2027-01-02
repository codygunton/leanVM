module

public import ProverAsm.Runtime.X64.Cause.Library
public import ProverAsm.Runtime.X64.BcmpDf
public import ProverAsm.Runtime.X64.Hrk.Bounds
public import ProverAsm.Runtime.LibcWitness.Common
public import ProverAsm.Runtime.LibcWitness.Pinned.Entropy
public import ProverAsm.Runtime.Bytes
public import Elf.X64.LibStep
import Elf.X64.Sym.Lemmas
import ProverAsm.Heavy

/-!
# The library that does what its contracts allow

`contractLib rt tb e` is a library beside a program, with an entry for each function of `Fn`. Its answers to a call are the states that the function's contracts allow (`Allowed`), for the runtime `rt`, the thread's block `tb` and `errno` at `e`; of these, the ones in `more`. So it meets each
of these contracts by its definition, whatever the program is, and no code of a library is needed.

What is to be proved is that it answers. **`allowed_exists`**: the contracts allow an answer to each call, also to one that returns into the library. The answer that is shown there refuses each request for memory. `ContractGrant.lean` has one that grants it.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64.Sym (get64_set64_self get64_set64_ne)
open NativeRustcX64 NativeRustcX64.LibStep ProverAsm.Runtime ProverAsm.Runtime.Cause ProverAsm.Runtime.Hrk
open Kraken (Labels)

@[expose] public section

/-- The library's functions. `plt`: the linkage table's entry of `__tls_get_addr`. -/
inductive Fn
  | malloc | calloc | realloc | memalign | free | memcpy | memmove | memset | bcmp | tls | plt | errno | getrandom | syscall | read | open64 | log10 | cxa

/-- All of them. -/
def Fn.all : List Fn := [.malloc, .calloc, .realloc, .memalign, .free, .memcpy, .memmove, .memset, .bcmp, .tls, .plt, .errno, .getrandom, .syscall, .read, .open64, .log10, .cxa]

/-- The function's label. -/
def Fn.label : Fn → Label
  | .malloc => "malloc"
  | .calloc => "calloc"
  | .realloc => "realloc"
  | .memalign => "posix_memalign"
  | .free => "free"
  | .memcpy => "memcpy"
  | .memmove => "memmove"
  | .memset => "memset"
  | .bcmp => "bcmp"
  | .tls => "__tls_get_addr"
  | .plt => "__tls_get_addr" ++ "@PLT"
  | .errno => "__errno_location"
  | .getrandom => "getrandom"
  | .syscall => "syscall"
  | .read => "read"
  | .open64 => "open64"
  | .log10 => "log10"
  | .cxa => "__cxa_thread_atexit_impl"

/-- The state `t` is the return of the call entered at `m`, with `Q`. -/
def Ret (Q : MachineData → MachineData → Prop) (m : MachineData) (t : MachineState) : Prop := t.pc = retOf m ∧ rspOf t.data = rspOf m + 8#64 ∧ Q m t.data

/-- No result that asks std for the same call again. -/
def noAgain : AskRel := fun _ _ _ _ ↦ False

/-- **What the contracts of the function say of its answer `t`** to the call entered at `m`. -/
def Fn.Ok [Labels] (rt : Runtime) (tb e : BitVec 64) : Fn → MachineData → MachineState → Prop
  | .malloc, m, t => ∀ S σ, RtPre rt S σ m ∧ 0 < (reg m .rdi).toNat ∧ CallRule m →
      Ret (fun m m' ↦ (∃ σ', Allocated rt S σ σ' m m' (reg m' .rax) (reg m .rdi).toNat (MallocAligned (reg m .rdi).toNat)) ∧ m'.df = false) m t
  | .calloc, m, t => ∀ S σ, RtPre rt S σ m ∧ 0 < (reg m .rdi).toNat * (reg m .rsi).toNat ∧ CallRule m → Ret (fun m m' ↦ CallocPost rt S σ m m' ∧ m'.df = false) m t
  | .realloc, m, t => ∀ S σ n0, RtPre rt S σ m ∧ (reg m .rdi, n0) ∈ σ.live ∧ Mapped m.dmem (reg m .rdi) n0 ∧
      NoWrap (reg m .rdi) n0 ∧ (∀ i < n0, ¬ scratchRet m S (reg m .rdi + BitVec.ofNat 64 i)) ∧ 0 < (reg m .rsi).toNat ∧ CallRule m →
      Ret (fun m m' ↦ let p := reg m .rdi; let n := (reg m .rsi).toNat; let q := reg m' .rax
      (∃ σ', ((q = 0 ∧ RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live) ∨
        (q ≠ 0 ∧ RtPostRel rt S σ σ' (InRange p n0) (InRange p n0) m m' ∧ Handed S σ σ' (InRange p n0) m m' q n ∧
          MallocAligned n q ∧ BytesAt m'.dmem q (bytesOf m.dmem p (min n0 n)) ∧
          σ'.live = (q, n) :: σ.live.erase (p, n0))) ∧ HoleKept m m') ∧ m'.df = false) m t
  | .memalign, m, t => ∀ S σ, PosixMemalignPre rt S σ m ∧ CallRule m → Ret (fun m m' ↦ PosixMemalignPost rt S σ m m' ∧ m'.df = false) m t
  | .free, m, t => ∀ S σ n, FreePre rt S σ n m ∧ CallRule m → Ret (fun m m' ↦ FreePost rt S σ n m m' ∧ m'.df = false) m t
  | .memcpy, m, t => ∀ S, MemcpyPre m ∧ StackOk m S ∧ DataRule rt (CopyMem S m) m → Ret (fun m m' ↦ UpToScratch S MemcpyPost m m' ∧ m'.df = false) m t
  | .memmove, m, t => ∀ S, MemmovePre S m ∧ DataRule rt (CopyMem S m) m → Ret (fun m m' ↦ UpToScratch S MemmovePost m m' ∧ m'.df = false) m t
  | .memset, m, t => ∀ S, MemsetPre m ∧ StackOk m S ∧ DataRule rt (CopyMem S m) m → Ret (fun m m' ↦ UpToScratch S MemsetPost m m' ∧ m'.df = false) m t
  | .bcmp, m, t => ∀ S, BcmpPre S m ∧ CallRule m → Ret (fun m m' ↦ BcmpPost S m m' ∧ m'.df = false) m t
  | .tls, m, t => ∀ S σ, RtPre rt S σ m ∧ Mapped m.dmem (reg m .rdi) 16 ∧ NoWrap (reg m .rdi) 16 ∧ CallRule m →
      Ret (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧
      reg m' .rax = tb + BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + 8#64) 8) ∧ HoleKept m m') ∧ m'.df = false) m t
  | .plt, m, t => t = ⟨m, Kraken.label! "__tls_get_addr"⟩
  | .errno, m, t => ∀ S σ, CallPre rt S σ m → Ret (fun m m' ↦ NoEffectPost S m m' ∧ reg m' .rax = e ∧ ErrnoOwned σ m'.dmem e ∧ m'.df = false) m t
  | .getrandom, m, t => ∀ S σ, Linked m "getrandom" ∧ CallPre rt S σ m ∧ LenOk (reg m .rsi) ∧ FlagsOk (reg m .rdx) ∧ CallerBytes σ S m (reg m .rdi) (reg m .rsi).toNat →
      Ret (fun m m' ↦ IoPostWith rt noAgain S σ (InRange (reg m .rdi) (reg m .rsi).toNat) (fun m' ↦ FailedIntr e m' ∨ reg m' .rax = 0) m m' ∧ CountOk (reg m .rsi).toNat m' ∧ seenE.getrandom m m') m t
  | .syscall, m, t => (∀ S σ, CallPre rt S σ m ∧ (reg m .rdi).toNat = 318 ∧ LenOk (reg m .rdx) ∧ FlagsOk (reg m .rcx) ∧ CallerBytes σ S m (reg m .rsi) (reg m .rdx).toNat →
      Ret (fun m m' ↦ IoPostWith rt noAgain S σ (InRange (reg m .rsi) (reg m .rdx).toNat) (fun m' ↦ FailedIntr e m' ∨ reg m' .rax = 0) m m' ∧ CountOk (reg m .rdx).toNat m' ∧ seenE.syscall m m') m t) ∧
      ∀ S, FutexWakePre S m ∧ CallRule m → Ret (fun m m' ↦ NoEffectPost S m m' ∧ m'.df = false) m t
  | .read, m, t => ∀ S σ, CallPre rt S σ m ∧ LenOk (reg m .rdx) ∧ CallerBytes σ S m (reg m .rsi) (reg m .rdx).toNat →
      Ret (fun m m' ↦ IoPostWith rt noAgain S σ (InRange (reg m .rsi) (reg m .rdx).toNat) (FailedIntr e) m m' ∧ CountOk (reg m .rdx).toNat m' ∧ seenE.read m m') m t
  | .open64, m, t => ∀ S σ, CallPre rt S σ m ∧ CallerBytes σ S m (reg m .rdi) 13 ∧ BytesAt m.dmem (reg m .rdi) urandomPath ∧ reg m .rsi = 524288#64 ∧ reg m .rdx = 438#64 →
      Ret (fun m m' ↦ IoPostWith rt noAgain S σ (fun _ ↦ False) (fun m' ↦ (reg m' .rax).setWidth 32 = -1#32 ∧ Interrupted m'.dmem e) m m' ∧ seenE.open64 m m') m t
  | .log10, m, t => ∀ S, StackOk m S → Ret (NoEffectPost S) m t
  | .cxa, m, t => ∀ S σ, RtPre rt S σ m ∧ CallRule m ∧ reg m .rdx = (Kraken.label! dsoHandleWordLabel).toBitVec →
      Ret (fun m m' ↦ ((∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧ HoleKept m m') ∧ (reg m' .rax).setWidth 32 = 0#32) ∧ m'.df = false) m t

/-- The library's entries. -/
def LibEntry [Labels] (a : Int64) : Prop := ∃ f : Fn, a = Kraken.label! f.label

/-- **The contracts allow the answer `t`** to the call at `s`. -/
def Allowed [Labels] (rt : Runtime) (tb e : BitVec 64) (s t : MachineState) : Prop := t.data.fsBase = s.data.fsBase ∧ ∀ f : Fn, s.pc = Kraken.label! f.label → f.Ok rt tb e s.data t

/-- **The library**: each state that the contracts allow, and that is in `more`, is an answer. `off`: the program has no code at an entry. -/
def contractLib [Host] (rt : Runtime) (tb e : BitVec 64) (more : MachineState → MachineState → Prop) (off : ∀ k d, Host.prog[k]? = some d → 0 < Host.layout.size k → LibEntry (Host.addrOf k) → IsData d) : Lib where
  entry := LibEntry
  ans s t := Allowed rt tb e s t ∧ more s t
  off := off
  fs _ _ h := h.1.1

/-- The return of the call entered at `m` with `v` in RAX and the data memory `d`. -/
def back (m : MachineData) (v : BitVec 64) (d : DataMem) : MachineState := ⟨{ m with regs := (m.regs.set64 .rsp (rspOf m + 8#64)).set64 .rax v, dmem := d }, retOf m⟩

end

public section

/-! ## It answers -/

section
variable {m : MachineData} {v : BitVec 64} {d : DataMem}

private theorem bytes_len (d : DataMem) (a : BitVec 64) (n : Nat) : (bytesOf d a n).length = n := by
  unfold bytesOf
  rw [List.length_map, List.length_range]

private theorem bytes_get (d : DataMem) (a : BitVec 64) (n i : Nat) (h : i < (bytesOf d a n).length) : (bytesOf d a n)[i] = (d.get? (a + BitVec.ofNat 64 i)).getD 0 := by
  simp only [bytesOf, List.getElem_map, List.getElem_range]

private theorem short_ne {n : BitVec 64} (h1 : 0 < n.toNat) (h2 : n.toNat ≤ 16) : n ≠ -1#64 ∧ n ≠ 0 := ⟨by bv_omega, by bv_omega⟩

/-- RSP at the return. -/
theorem back_rsp : rspOf (back m v d).data = rspOf m + 8#64 := by
  show ((m.regs.set64 .rsp (rspOf m + 8#64)).set64 .rax v).get64 .rsp = _
  rw [get64_set64_ne _ _ (by decide), get64_set64_self]

/-- RAX at the return. -/
theorem back_rax : reg (back m v d).data .rax = v := by
  show ((m.regs.set64 .rsp (rspOf m + 8#64)).set64 .rax v).get64 .rax = v
  exact get64_set64_self _ _ _

/-- The return has the callee-saved registers. -/
theorem back_saved (h : Kept m.dmem d) : Saved m (back m v d).data := by
  refine ⟨fun r hr ↦ ?_, h⟩
  show ((m.regs.set64 .rsp (rspOf m + 8#64)).set64 .rax v).get64 r = _
  rw [get64_set64_ne _ _ (by rintro rfl; cases hr), get64_set64_ne _ _ (by rintro rfl; cases hr)]

/-- No byte goes. -/
theorem kept_self : Kept d d := fun _ h ↦ h

/-- It is a return. -/
theorem ret_back {Q : MachineData → MachineData → Prop} (h : Q m (back m v d).data) : Ret Q m (back m v d) := ⟨rfl, back_rsp, h⟩

/-- It leaves the hole alone. -/
theorem hole_back : HoleKept m (back m v m.dmem).data := fun _ _ h ↦ h

private theorem effect_back {S : Nat} : NoEffectPost S m (back m v m.dmem).data := ⟨fun _ _ ↦ rfl, back_saved kept_self⟩

variable [Labels] {rt : Runtime} {S : Nat} {σ : RtState}

private theorem post_back (h : RtPre rt S σ m) (G : BitVec 64 → Prop) : RtPost rt S σ σ G m (back m v m.dmem).data := rtPost_same h (back_saved kept_self) rfl G

/-- **A return of a call for bytes that writes nothing.** -/
theorem io_back {G : BitVec 64 → Prop} {again : MachineData → Prop} (h : CallPre rt S σ m) (ha : ¬ again (back m v m.dmem).data) : IoPostWith rt noAgain S σ G again m (back m v m.dmem).data :=
  ⟨⟨σ, post_back h.1 G, fun _ h ↦ .inl h, rfl, hole_back, fun h ↦ absurd h ha⟩, h.2.1⟩

private theorem null_back {n : Nat} {al : BitVec 64 → Prop} (h : RtPre rt S σ m) : Allocated rt S σ σ m (back m 0 m.dmem).data (reg (back m 0 m.dmem).data .rax) n al :=
  ⟨post_back h _, .inl ⟨back_rax, rfl, trivial⟩, hole_back⟩

omit [Labels] in
/-- A written string. -/
private theorem written (f : Nat → UInt8) {L : List UInt8} (hL : L.length = (reg m .rdx).toNat) (hf : ∀ i (h : i < L.length), L[i] = f i) :
    BytesAt (writeBytes m.dmem (reg m .rdi) f (reg m .rdx).toNat) (reg m .rdi) L ∧ SameOutside m.dmem (writeBytes m.dmem (reg m .rdi) f (reg m .rdx).toNat) (InRange (reg m .rdi) (reg m .rdx).toNat) := by
  have hn := (reg m .rdx).isLt
  refine ⟨fun i hi ↦ ?_, fun p hp ↦ ?_⟩
  · rw [get?_writeBytes _ _ _ _ _ (by omega), toNat_add_ofNat_sub _ (by omega), ite_eq_left (by omega), hf i hi]
  · rw [get?_writeBytes _ _ _ _ _ (by omega), ite_eq_right (show ¬ _ < _ from hp)]

end

section
variable [Labels] {rt : Runtime} {tb e : BitVec 64} {m : MachineData}

/-- A `malloc` may return null. -/
theorem malloc_refused : Fn.malloc.Ok rt tb e m (back m 0 m.dmem) := fun _ σ h ↦ ret_back ⟨⟨σ, null_back h.1⟩, h.2.2.2⟩

private theorem calloc_ok : Fn.calloc.Ok rt tb e m (back m 0 m.dmem) := fun _ σ h ↦ ret_back ⟨⟨σ, null_back h.1, fun h ↦ absurd back_rax h⟩, h.2.2.2⟩

private theorem realloc_ok : Fn.realloc.Ok rt tb e m (back m 0 m.dmem) := fun _ σ _ h ↦ ret_back ⟨⟨σ, .inl ⟨back_rax, post_back h.1 _, rfl⟩, hole_back⟩, h.2.2.2.2.2.2.2⟩

private theorem memalign_ok : Fn.memalign.Ok rt tb e m (back m 12#64 m.dmem) := fun _ σ h ↦ ret_back ⟨⟨σ, .inr ⟨by rw [back_rax]; decide, post_back h.1.1 _, rfl, trivial⟩, hole_back⟩, h.2.2⟩

private theorem free_ok (hfree : ∀ (σ : RtState) d b, rt.Inv σ d → rt.Inv { σ with live := σ.live.erase b } d) : Fn.free.Ok rt tb e m (back m 0 m.dmem) := by
  refine fun S σ n h ↦ ret_back ⟨?_, h.2.2⟩
  obtain ⟨⟨hp, hl⟩, -⟩ := h
  by_cases h0 : reg m .rdi = 0
  · exact ⟨σ, .inl ⟨h0, post_back hp _, rfl⟩, hole_back⟩
  · refine ⟨{ σ with live := σ.live.erase (reg m .rdi, n) }, .inr ⟨h0, ?_, rfl⟩, hole_back⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := post_back (v := 0) hp (InRange (reg m .rdi) n)
    have sub : ∀ b ∈ σ.live.erase (reg m .rdi, n), b ∈ σ.live := fun b hb ↦ List.mem_of_mem_erase hb
    exact ⟨savedOff_of_saved (back_saved kept_self), hfree _ _ _ h2, ⟨fun b hb ↦ h3.1 b (sub b hb), h3.2.1.sublist List.erase_sublist, fun b hb ↦ h3.2.2 b (sub b hb)⟩, h4, h5,
      ⟨h6.1, fun b hb ↦ h6.2.1 b (sub b hb), h6.2.2⟩, h7, h8⟩

private theorem memcpy_ok : Fn.memcpy.Ok rt tb e m (back m (reg m .rdi) (writeBytes m.dmem (reg m .rdi) (fun i ↦ (m.dmem.get? (reg m .rsi + BitVec.ofNat 64 i)).getD 0) (reg m .rdx).toNat)) := by
  refine fun S h ↦ ret_back ?_
  obtain ⟨h1, h2⟩ := written (fun i ↦ (m.dmem.get? (reg m .rsi + BitVec.ofNat 64 i)).getD 0) (L := bytesOf m.dmem (reg m .rsi) (reg m .rdx).toNat) (bytes_len _ _ _) fun _ h ↦ bytes_get _ _ _ _ h
  exact ⟨⟨⟨_, ⟨back_rax, h1, h2, back_saved (kept_writeBytes _ _ _ _)⟩, fun _ _ ↦ rfl⟩, kept_writeBytes _ _ _ _⟩, h.2.2.1.2⟩

private theorem memmove_ok : Fn.memmove.Ok rt tb e m (back m (reg m .rdi) (writeBytes m.dmem (reg m .rdi) (fun i ↦ (m.dmem.get? (reg m .rsi + BitVec.ofNat 64 i)).getD 0) (reg m .rdx).toNat)) := by
  refine fun S h ↦ ret_back ?_
  obtain ⟨h1, h2⟩ := written (fun i ↦ (m.dmem.get? (reg m .rsi + BitVec.ofNat 64 i)).getD 0) (L := bytesOf m.dmem (reg m .rsi) (reg m .rdx).toNat) (bytes_len _ _ _) fun _ h ↦ bytes_get _ _ _ _ h
  exact ⟨⟨⟨_, ⟨back_rax, h1, h2, back_saved (kept_writeBytes _ _ _ _)⟩, fun _ _ ↦ rfl⟩, kept_writeBytes _ _ _ _⟩, h.2.1.2⟩

private theorem memset_ok : Fn.memset.Ok rt tb e m (back m (reg m .rdi) (writeBytes m.dmem (reg m .rdi) (fun _ ↦ UInt8.ofNat (reg m .rsi).toNat) (reg m .rdx).toNat)) := by
  refine fun S h ↦ ret_back ?_
  obtain ⟨h1, h2⟩ := written (m := m) (fun _ ↦ UInt8.ofNat (reg m .rsi).toNat) (L := List.replicate (reg m .rdx).toNat (UInt8.ofNat (reg m .rsi).toNat)) List.length_replicate fun _ _ ↦ List.getElem_replicate _
  exact ⟨⟨⟨_, ⟨back_rax, h1, h2, back_saved (kept_writeBytes _ _ _ _)⟩, fun _ _ ↦ rfl⟩, kept_writeBytes _ _ _ _⟩, h.2.2.1.2⟩

open Classical in
private theorem bcmp_ok : Fn.bcmp.Ok rt tb e m (back m (if bytesOf m.dmem (reg m .rdi) (reg m .rdx).toNat = bytesOf m.dmem (reg m .rsi) (reg m .rdx).toNat then 0 else 1#64) m.dmem) := by
  refine fun S h ↦ ret_back ⟨⟨?_, effect_back⟩, h.2.2⟩
  rw [back_rax]
  split
  · exact ⟨fun _ ↦ by assumption, fun _ ↦ by decide⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by assumption)⟩

private theorem tls_ok {v : BitVec 64} (hv : v = tb + BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + 8#64) 8)) : Fn.tls.Ok rt tb e m (back m v m.dmem) := by
  rintro _ σ ⟨h1, -, -, -, h5⟩
  exact ret_back ⟨⟨σ, post_back h1 _, rfl, back_rax.trans hv, hole_back⟩, h5⟩

private theorem plt_ok : Fn.plt.Ok rt tb e m ⟨m, Kraken.label! "__tls_get_addr"⟩ := by
  show (⟨m, Kraken.label! "__tls_get_addr"⟩ : MachineState) = ⟨m, Kraken.label! "__tls_get_addr"⟩
  exact Eq.refl _

private theorem errno_ok (herr : ∀ σ d, rt.Inv σ d → ErrnoOwned σ d e) : Fn.errno.Ok rt tb e m (back m e m.dmem) := fun _ _ h ↦ ret_back ⟨effect_back, back_rax, herr _ _ h.1.2.1, h.2.1⟩

private theorem getrandom_ok : Fn.getrandom.Ok rt tb e m (back m (reg m .rsi) m.dmem) := by
  refine fun S σ ⟨_, h1, ⟨h2, h3⟩, _⟩ ↦ ret_back ⟨io_back h1 ?_, .inr (by rw [back_rax]), ?_⟩
  · rintro (h | h)
    · exact absurd (back_rax.symm.trans h.1) (short_ne h2 h3).1
    · exact absurd (back_rax.symm.trans h) (short_ne h2 h3).2
  · show reg (back m (reg m .rsi) m.dmem).data .rax ≠ -1#64
    rw [back_rax]; exact (short_ne h2 h3).1

private theorem syscall_ok : Fn.syscall.Ok rt tb e m (back m (reg m .rdx) m.dmem) := by
  refine ⟨fun S σ ⟨h1, _, ⟨h2, h3⟩, _⟩ ↦ ret_back ⟨io_back h1 ?_, .inr (by rw [back_rax]), ?_⟩, fun S h ↦ ret_back ⟨effect_back, h.2.2⟩⟩
  · rintro (h | h)
    · exact absurd (back_rax.symm.trans h.1) (short_ne h2 h3).1
    · exact absurd (back_rax.symm.trans h) (short_ne h2 h3).2
  · show reg (back m (reg m .rdx) m.dmem).data .rax ≠ -1#64
    rw [back_rax]; exact (short_ne h2 h3).1

private theorem read_ok : Fn.read.Ok rt tb e m (back m (reg m .rdx) m.dmem) := by
  refine fun S σ ⟨h1, ⟨h2, h3⟩, _⟩ ↦ ret_back ⟨io_back h1 ?_, .inr (by rw [back_rax]), ?_⟩
  · exact fun h ↦ absurd (back_rax.symm.trans h.1) (short_ne h2 h3).1
  · show reg (back m (reg m .rdx) m.dmem).data .rax ≠ -1#64 ∧ reg (back m (reg m .rdx) m.dmem).data .rax ≠ 0#64
    rw [back_rax]; exact short_ne h2 h3

private theorem open64_ok : Fn.open64.Ok rt tb e m (back m 0 m.dmem) := by
  refine fun S σ ⟨h1, _⟩ ↦ ret_back ⟨io_back h1 ?_, ?_⟩
  · rw [back_rax]; exact fun h ↦ absurd h.1 (by decide)
  · show (reg (back m 0 m.dmem).data .rax).setWidth 32 ≠ -1#32
    rw [back_rax]; decide

private theorem log10_ok : Fn.log10.Ok rt tb e m (back m 0 m.dmem) := fun _ _ ↦ ret_back effect_back

private theorem cxa_ok : Fn.cxa.Ok rt tb e m (back m 0 m.dmem) := fun _ σ h ↦ ret_back ⟨⟨⟨σ, post_back h.1 _, rfl, hole_back⟩, by rw [back_rax]; decide⟩, h.2.1.2⟩

end

/-- **Each function has a return that its contracts allow.** -/
private theorem ok_exists [Labels] {rt : Runtime} {tb e : BitVec 64} {m : MachineData} (hfree : ∀ (σ : RtState) d b, rt.Inv σ d → rt.Inv { σ with live := σ.live.erase b } d) (herr : ∀ σ d, rt.Inv σ d → ErrnoOwned σ d e) (f : Fn) :
    ∃ t, f.Ok rt tb e m t ∧ t.data.fsBase = m.fsBase := by
  cases f with
  | malloc => exact ⟨_, malloc_refused, rfl⟩
  | calloc => exact ⟨_, calloc_ok, rfl⟩
  | realloc => exact ⟨_, realloc_ok, rfl⟩
  | memalign => exact ⟨_, memalign_ok, rfl⟩
  | free => exact ⟨_, free_ok hfree, rfl⟩
  | memcpy => exact ⟨_, memcpy_ok, rfl⟩
  | memmove => exact ⟨_, memmove_ok, rfl⟩
  | memset => exact ⟨_, memset_ok, rfl⟩
  | bcmp => exact ⟨_, bcmp_ok, rfl⟩
  | tls =>
    obtain ⟨v, hv⟩ : ∃ v, v = tb + BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + 8#64) 8) := ⟨_, rfl⟩
    exact ⟨back m v m.dmem, tls_ok hv, rfl⟩
  | plt => exact ⟨_, plt_ok, rfl⟩
  | errno => exact ⟨_, errno_ok herr, rfl⟩
  | getrandom => exact ⟨_, getrandom_ok, rfl⟩
  | syscall => exact ⟨_, syscall_ok, rfl⟩
  | read => exact ⟨_, read_ok, rfl⟩
  | open64 => exact ⟨_, open64_ok, rfl⟩
  | log10 => exact ⟨_, log10_ok, rfl⟩
  | cxa => exact ⟨_, cxa_ok, rfl⟩

/-- **The contracts allow an answer to each call**, where the library's functions are at different places. Of the runtime: a block can go out of the list of the live ones (`hfree`), and `e` is in its memory (`herr`). -/
theorem allowed_exists [Labels] {rt : Runtime} {tb e : BitVec 64} (hne : ∀ f g : Fn, Kraken.label! f.label = Kraken.label! g.label → f = g) (hfree : ∀ (σ : RtState) d b, rt.Inv σ d → rt.Inv { σ with live := σ.live.erase b } d)
    (herr : ∀ σ d, rt.Inv σ d → ErrnoOwned σ d e) (s : MachineState) (h : LibEntry s.pc) : ∃ t, Allowed rt tb e s t := by
  obtain ⟨m, pc⟩ := s
  obtain ⟨f, rfl⟩ := h
  obtain ⟨t, h1, h2⟩ := ok_exists (tb := tb) (m := m) hfree herr f
  refine ⟨t, h2, fun g hg ↦ ?_⟩
  obtain rfl := hne f g hg
  exact h1

end

end ProverAsm.Runtime.LibcWitness

#guard_axioms ProverAsm.Runtime.LibcWitness.allowed_exists
