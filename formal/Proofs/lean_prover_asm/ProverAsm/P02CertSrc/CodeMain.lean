module

public import ProverAsm.P02CertSrc.LoadedNames
import ProverAsm.Heavy

/-!
# The code of the file by main's own matcher

The rule for the thread-local pair that the linker relaxed (the 12 bytes `CodeAt.pair`) is written here beside main's checker, which refuses these bytes; it changes no file of main.
`verifyX64ElfBytes` tests each function: its range can be executed and not written, no relocation touches it, and
`matchX64Program` accepts its bytes. `SecCode` is that test, on the whole function (`SecCode.isMain`), or, where the linker relaxed a thread-local access, on each
stretch between the pairs, with the linker's 12 bytes at each pair. Nothing else decodes or compares an instruction.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge

@[expose] public section

/-- `movq %fs:0, %rax` with three prefixes of `0x66`: what the linker puts for a local-dynamic access. -/
def relaxedBytes : List UInt8 := [0x66, 0x66, 0x66, 0x64, 0x48, 0x8b, 0x04, 0x25, 0, 0, 0, 0]

/-- The access as rustc writes it, 7 and 5 bytes: `leaq l(%rip), %rdi; callq __tls_get_addr@PLT`. -/
def accessPair (l : Label) : Program :=
  [.instr (.regular .W64 .W64 (.lea (.low .rdi .W64) { base := some .rip, idx := none, disp := .sub (.label l) .after_current_instruction })),
    .instr (.regular .W64 .W64 (.call (.rel (.sub (.label "__tls_get_addr@PLT") .after_current_instruction))))]

/-- No instruction names a `tls_index`. -/
def noIndex (ds : Program) : Bool := ds.all fun
  | .instr i => !(instrLabels i).any (·.endsWith "@TLSLD")
  | _ => true

/-- **The program `ds` is in `bs` from `off` on, with the sizes `ns`**; `bs` are the bytes at `va`. `main`: main's `matchX64Program` accepts these bytes.
`pair`: it accepts the bytes before the first relaxed access; then come the linker's 12 bytes, and then the rest. -/
inductive CodeAt (bs : ByteArray) (va : Nat) (adr : Label → Option Nat) : Nat → Program → List Nat → Prop
  | main {off : Nat} {ds : Program} {ns : List Nat} (hi : noIndex ds = true)
      (h : matchX64Program (bs.extract off (off + ns.sum)) (va + off) ds adr = .ok ns) : CodeAt bs va adr off ds ns
  | pair {off : Nat} {ds es : Program} {ns ms : List Nat} {l : Label} (h : CodeAt bs va adr off ds ns) (hl : l.endsWith "@TLSLD" = true)
      (hb : (bs.extract (off + ns.sum) (off + ns.sum + 12)).data.toList = relaxedBytes) (r : CodeAt bs va adr (off + ns.sum + 12) es ms) :
      CodeAt bs va adr off (ds ++ accessPair l ++ es) (ns ++ 7 :: 5 :: ms)

/-- **The code of the section is in the file**, as `verifyX64ElfBytes` asks it of a function: its range can be executed and not written, no relocation
touches it, and the bytes there are its program, with the sizes of the layout. -/
def SecCode (f : File) (adr : Label → Option Nat) (s : FlatSec Instr ConstExpr) : Prop :=
  f.isExecNonWritable s.vaddr s.byteLen = true ∧ f.noRelasInRange s.vaddr s.byteLen = true ∧
    ∃ bs ns, f.vaddrToSlice s.vaddr s.byteLen = some bs ∧ CodeAt bs s.vaddr adr 0 s.prog ns ∧ ns.sum = s.byteLen ∧ instrSizeList s.prog ns = s.dirSizes

end

public section

variable {f : File} {adr : Label → Option Nat} {bs : ByteArray} {va : Nat}

/-- The bytes that `vaddrToSlice` gives are as many as asked. -/
theorem slice_size {va n : Nat} (h : f.vaddrToSlice va n = some bs) : bs.size = n := by
  unfold File.vaddrToSlice sliceBytes at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · obtain rfl := Option.some.inj h
      rw [ByteArray.size_extract]
      omega
    · cases h

theorem noIndex_pair {l : Label} (hl : l.endsWith "@TLSLD" = true) (ds es : Program) : noIndex (ds ++ accessPair l ++ es) = false := by
  unfold noIndex
  rw [List.all_append, List.all_append, show (accessPair l).all _ = false by
    show (!([l] : List Label).any (·.endsWith "@TLSLD") && _) = false
    rw [List.any_cons, hl]
    rfl, Bool.and_false, Bool.false_and]

/-- **Without a thread-local access it is main's test of a function, word for word.** -/
theorem SecCode.isMain {s : FlatSec Instr ConstExpr} (h : SecCode f adr s) (hi : noIndex s.prog = true) :
    f.isExecNonWritable s.vaddr s.byteLen = true ∧ f.noRelasInRange s.vaddr s.byteLen = true ∧
      ∃ bs ns, f.vaddrToSlice s.vaddr s.byteLen = some bs ∧ matchX64Program bs s.vaddr s.prog adr = .ok ns ∧ ns.sum = s.byteLen ∧
        instrSizeList s.prog ns = s.dirSizes := by
  obtain ⟨va, ds, sz, k⟩ := s
  obtain ⟨h1, h2, bs, ns, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, bs, ns, h3, ?_, h5, h6⟩
  dsimp only at h3 h4 h5 hi ⊢
  cases h4 with
  | main _ h => rwa [Nat.zero_add, h5, ← slice_size h3, ByteArray.extract_zero_size, Nat.add_zero] at h
  | pair _ hl _ _ => rw [noIndex_pair hl] at hi; cases hi

end

#guard_axioms SecCode.isMain

end ProverAsm.Runtime.X64
