module

public import ProverAsm.Runtime.X64.LoadedNames
import ProverAsm.Heavy

/-!
# The code of the layout against the file, with every operand's address

`verifyX64Elf` compares the functions of the specification, and looks up a label only in the specification's own
functions, tables and GOT slots. It says nothing of a function of `X`, and refuses an operand that names an object of
`X`. This file runs the checker's own decoder and its own test of an instruction (`decodeX64Instr`, `x64InstrMatches`)
with the addresses of the prover's own part (`layoutAddr spec lay P`) and no label let through.

**The further sections are in two parts, `X = P ++ lib`.** `P` is the prover's own: functions and data of this file. `lib`
is the code of other files, the C library's among them, which the contracts of `RuntimeContracts` speak of.

- `codeFileOk f adr secs`: each section of `secs` that has an instruction is in the file. `codeFile_at` says what that
  gives on the host.
- `offFile f s`: the section is off the pages of the file's segments. The check asks it of `lib`, so that no part of
  `lib` stands where the file has bytes.
- `namesOk` (`LoadedNames.lean`): no name of the prover comes from `lib`, and each thread-local has the file's own
  binding.
- **Nothing compares the model library `lib` with the installed library.** That the installed library does what
  `RuntimeContracts` says is trust, and no premise states it.
- **One pair is accepted only in a form that is not its own** (`tlsLea`, `tlsCall`): `leaq x@TLSLD(%rip), %rdi; callq
  __tls_get_addr@PLT`, one directly after the other, where the linker put `movq %fs:0, %rax` in their 12 bytes. The
  pair as it is written is refused. That the call's contract is what this instruction does is a premise on the process, open: no
  theorem here says it.
- `proverRunOk`: the check on the file. `proverRun_facts`: `FileAt` and "mapped" for both images.

Not checked, where `verifyX64Elf` has a test: the relocations of `spec.gotSyms`, the hidden symbols, and the alignment of
a function.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecOnce (execOnly)

@[expose] public section

/-- `movq %fs:0, %rax` with three prefixes of `0x66`: what the linker puts for a local-dynamic access. -/
def tlsBytes : List UInt8 := [0x66, 0x66, 0x66, 0x64, 0x48, 0x8b, 0x04, 0x25, 0, 0, 0, 0]

/-- The bytes `bs` from `off` are `tlsBytes`. -/
def tlsBytesAt (bs : ByteArray) (off : Nat) : Bool := (bs.extract off (off + 12)).data.toList == tlsBytes

/-- **The instruction `i` of `n` bytes at `off` is the first half of a relaxed thread-local access**: `leaq x@TLSLD(%rip),
%rdi` of 7 bytes, where the 12 bytes from `off` are the linker's. -/
def tlsLea (bs : ByteArray) (off n : Nat) (i : Instr) : Bool :=
  match i with
  | .regular .W64 .W64 (.lea (.low .rdi .W64)
      { base := some .rip, idx := none, disp := .sub (.label l) .after_current_instruction }) =>
    n == 7 && l.endsWith "@TLSLD" && tlsBytesAt bs off
  | _ => false

/-- **The second half**: `callq __tls_get_addr@PLT` of 5 bytes, the last of the linker's 12. -/
def tlsCall (bs : ByteArray) (off n : Nat) (i : Instr) : Bool :=
  match i with
  | .regular .W64 .W64 (.call (.rel (.sub (.label l) .after_current_instruction))) =>
    n == 5 && l == "__tls_get_addr@PLT" && Nat.ble 7 off && tlsBytesAt bs (off - 7)
  | _ => false

/-- A half of such an access. -/
def tlsIn (bs : ByteArray) (off n : Nat) (i : Instr) : Bool := tlsLea bs off n i || tlsCall bs off n i

/-- **The instruction `i` of `n` bytes is at `off`** in the bytes `bs` of the address `va`: the decoded one matches. An
instruction that names a `tls_index` does not: an executable has the pair only as `tlsLea` and `tlsCall`. -/
def instrAt (bs : ByteArray) (va : Nat) (adr : Label → Option Nat) (off n : Nat) (i : Instr) : Bool :=
  !(instrLabels i).any (·.endsWith "@TLSLD") && match decodeX64Instr bs off (va + off) with
  | .ok (dec, len) => len == n && x64InstrMatches i dec (va + off) (va + off + len) adr fun _ ↦ false
  | .error _ => false

/-- It is there, or it is a half of a relaxed thread-local access. -/
def instrIn (bs : ByteArray) (va : Nat) (adr : Label → Option Nat) (off n : Nat) (i : Instr) : Bool :=
  instrAt bs va adr off n i || tlsIn bs off n i

/-- The directives from the offset `off` are in the bytes `bs` of the address `va`. No data may be between. `half`: the
first half of a relaxed access is just before `off`, so the next directive must be its call. -/
def codeIn (bs : ByteArray) (va : Nat) (adr : Label → Option Nat) : Program → List Nat → Nat → Bool → Bool
  | [], _, off, half => !half && off == bs.size
  | .label _ :: ds, _ :: ns, off, half => !half && codeIn bs va adr ds ns off false
  | .instr i :: ds, n :: ns, off, false =>
    (instrAt bs va adr off (max 1 n) i && codeIn bs va adr ds ns (off + max 1 n) false) ||
      (tlsLea bs off (max 1 n) i && codeIn bs va adr ds ns (off + max 1 n) true)
  | .instr i :: ds, n :: ns, off, true =>
    tlsCall bs off (max 1 n) i && codeIn bs va adr ds ns (off + max 1 n) false
  | .align a (some 0x90) :: ds, n :: ns, off, half =>
    !half && a != 0 && (a - (va + off) % a) % a == max 1 n && checkNopPadding bs off (max 1 n) && codeIn bs va adr ds ns (off + max 1 n) false
  | _, _, _, _ => false

/-- The section has an instruction. -/
def hasCode (s : FlatSec Instr ConstExpr) : Bool :=
  s.prog.any fun
    | .instr _ => true
    | _ => false

/-- **The section's code is in the file**, in a segment that can be executed and not written, and no relocation touches
it. -/
def secIn (f : File) (adr : Label → Option Nat) (s : FlatSec Instr ConstExpr) : Bool :=
  f.isExecNonWritable s.vaddr s.byteLen && f.noRelasInRange s.vaddr s.byteLen &&
    match f.vaddrToSlice s.vaddr s.byteLen with
    | some bs => codeIn bs s.vaddr adr s.prog s.dirSizes 0 false
    | none => false

/-- **Every section of `secs` with an instruction is in the file.** -/
def codeFileOk (f : File) (adr : Label → Option Nat) (secs : List (FlatSec Instr ConstExpr)) : Bool :=
  secs.all fun s ↦ !hasCode s || secIn f adr s

/-- The section is off the pages of the file's segments. -/
def offFile (f : File) (s : FlatSec Instr ConstExpr) : Bool :=
  f.loadSegments.all fun p ↦ decide (s.vaddr + s.byteLen ≤ pageAlignDown p.pVaddr PAGE_SIZE ∨
    pageAlignUp (p.pVaddr + p.pMemsz) PAGE_SIZE ≤ s.vaddr)

/-- A constant of the standard library's code, whose bytes no image lists. -/
def setupConst : Label × List UInt8 := (".LCPI1124_0", [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0])

/-- **The read-only objects of `I` are in no segment that can be executed.** -/
def dataOk (f : File) (adr : Label → Option Nat) (I : Image) : Bool :=
  (roRg I).all fun r ↦ (adr r.1).any fun a ↦ (f.vaddrFlags (a + r.2.1) r.2.2).any fun g ↦ g &&& PF_X == 0

/-- **The one check on the file `bs` and the layout**: `P` is the prover's own part of the further sections, `lib` the
other files' code. Each address that is compared with the file is of `P` or of the specification. -/
def proverRunOk (spec : X64ElfSpec) (lay : X64ElfLayout) (P lib : List (FlatSec Instr ConstExpr)) (bs : ByteArray) :
    Bool :=
  proverLayoutOk spec lay (P ++ lib) && proverCodeOk spec P &&
    match NativeRustc.Binary.Elf64.parse bs with
    | .ok f => imagesOk spec lay P f && (f.ehdr.eMachine == EM_X86_64 && f.hasNonExecStack &&
        codeFileOk f (layoutAddr spec lay P) (lay.rawSectionsExt spec P) && lib.all (offFile f) &&
        namesOk f (layoutAddr spec lay P) (lay.rawSectionsExt spec P) lib &&
        dataOk f (layoutAddr spec lay P) proveImageAll && dataOk f (layoutAddr spec lay P) execOnly &&
        partOk f (layoutAddr spec lay P) setupConst.1 0 setupConst.2)
    | .error _ => false

end

public section

variable {f : File} {adr : Label → Option Nat} {spec : X64ElfSpec} {lay : X64ElfLayout}
  {X : List (FlatSec Instr ConstExpr)}

/-- Each instruction of the directives is in the bytes at its offset. -/
theorem instr_of_codeIn {bs : ByteArray} {va : Nat} : ∀ {F : Program} {ns : List Nat} {off : Nat} {half : Bool},
    codeIn bs va adr F ns off half = true → ∀ {j : Nat} {i : Instr}, F[j]? = some (.instr i) →
      ∃ n, instrIn bs va adr (off + ((F.zipWith directiveBytes ns).take j).sum) (max 1 n) i = true ∧ ns[j]? = some n
  | [], _, _, _, _, j, i, hj => by simp at hj
  | _ :: _, [], _, half, h, _, _, _ => by cases half <;> simp [codeIn] at h
  | d :: ds, n :: ns, off, half, h, j, i, hj => by
    have next : ∀ {half'}, codeIn bs va adr ds ns (off + directiveBytes d n) half' = true → ∀ {k : Nat},
        ds[k]? = some (.instr i) →
        ∃ n', instrIn bs va adr (off + (((d :: ds).zipWith directiveBytes (n :: ns)).take (k + 1)).sum) (max 1 n') i =
          true ∧ (n :: ns)[k + 1]? = some n' := fun h k hk ↦ by
      obtain ⟨n', h1, h2⟩ := instr_of_codeIn h hk
      refine ⟨n', ?_, by simpa using h2⟩
      rwa [List.zipWith_cons_cons, List.take_succ_cons, List.sum_cons, ← Nat.add_assoc]
    cases d with
    | label l =>
      cases j with
      | zero => cases hj
      | succ k =>
        simp only [codeIn, Bool.and_eq_true] at h
        exact next h.2 hj
    | instr e =>
      have key : instrIn bs va adr off (max 1 n) e = true ∧
          ∃ half', codeIn bs va adr ds ns (off + max 1 n) half' = true := by
        unfold instrIn tlsIn
        cases half with
        | false =>
          simp only [codeIn, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
          exact h.elim (fun h ↦ ⟨.inl h.1, _, h.2⟩) fun h ↦ ⟨.inr (.inl h.1), _, h.2⟩
        | true =>
          simp only [codeIn, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
          exact ⟨.inr (.inr h.1), _, h.2⟩
      obtain ⟨h1, half', h2⟩ := key
      cases j with
      | zero =>
        cases hj
        exact ⟨n, by simpa using h1, rfl⟩
      | succ k => exact next h2 hj
    | align a b =>
      cases j with
      | zero => cases hj
      | succ k =>
        cases b with
        | none => simp [codeIn] at h
        | some v =>
          by_cases hv : v = 0x90
          · subst hv
            simp only [codeIn, Bool.and_eq_true] at h
            exact next h.2 hj
          · simp [codeIn, hv] at h
    | _ => simp [codeIn] at h

/-- **Each instruction of a checked section is in the file at the host's address**: at the place `k + j` of the program,
`n` bytes long, it is `instrIn` the section's bytes, which the program can not write and no relocation touches.

It does not state what the check has besides: that the bytes of a padding are `nop`s of the right length, and that the
two halves of a relaxed access are together. `instrIn` is a match of the checker's decoder, not a theorem on what the
processor does. -/
theorem codeFile_at {secs : List (FlatSec Instr ConstExpr)} (hX : lay.structuralOkExt spec X = true)
    (h : codeFileOk f adr secs = true) {s : FlatSec Instr ConstExpr} (hs : s ∈ secs)
    (hr : s ∈ lay.rawSectionsExt spec X) (hc : hasCode s = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∃ k bs, NativeRustcX64.Placed s.prog k ∧ f.vaddrToSlice s.vaddr s.byteLen = some bs ∧
      f.isExecNonWritable s.vaddr s.byteLen = true ∧ f.noRelasInRange s.vaddr s.byteLen = true ∧
      ∀ j i, s.prog[j]? = some (.instr i) →
        Host.addrOf (k + j) = Int64.ofNat (s.vaddr + secOffset s j) ∧
          ∃ n, instrIn bs s.vaddr adr (secOffset s j) (max 1 n) i = true ∧ s.dirSizes[j]? = some n := by
  let : Host := mkX64HostExt spec lay X hX
  have h := List.all_eq_true.mp h s hs
  rw [hc, Bool.not_true, Bool.false_or] at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h1
  obtain ⟨k, hP, hk⟩ := X64ElfLayout.structuralOkExt_addrOf hX hr
  split at h2
  · next bs hb =>
    refine ⟨k, bs, hP, hb, h1, h3, fun j i hj ↦
      ⟨hk j (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hj).1), ?_⟩⟩
    have := instr_of_codeIn h2 hj
    rwa [Nat.zero_add] at this
  · cases h2

variable {P lib : List (FlatSec Instr ConstExpr)} {bs : ByteArray}

/-- The layout's part of the check. -/
theorem proverRun_layout (h : proverRunOk spec lay P lib bs = true) : proverLayoutOk spec lay (P ++ lib) = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

/-- **The code's part of the check**: the prover's functions are in the specification or in `P`, all code of these two is
in the file with the addresses of these two, `lib` is off it, and `namesOk` holds (`names_of_check`). -/
theorem proverRun_code (h : proverRunOk spec lay P lib bs = true) : proverCodeOk spec P = true ∧
    ∃ f, NativeRustc.Binary.Elf64.parse bs = .ok f ∧
      codeFileOk f (layoutAddr spec lay P) (lay.rawSectionsExt spec P) = true ∧
      lib.all (offFile f) = true ∧ namesOk f (layoutAddr spec lay P) (lay.rawSectionsExt spec P) lib = true := by
  refine ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2, ?_⟩
  have h := (Bool.and_eq_true_iff.mp h).2
  split at h
  · next f hf =>
    simp only [Bool.and_eq_true] at h
    exact ⟨f, hf, h.2.1.1.1.1.1.2, h.2.1.1.1.1.2, h.2.1.1.1.2⟩
  · cases h

/-- **The read-only objects of both images are in memory.** -/
theorem proverRun_facts (hX : lay.structuralOkExt spec (P ++ lib) = true) (h : proverRunOk spec lay P lib bs = true)
    {d : DataMem} (hL : BytesLoaded bs d) :
    letI : Host := mkX64HostExt spec lay (P ++ lib) hX
    FileAt proveImageAll d ∧ (∀ r ∈ proveImageAll.readOnly, Mapped d r.1 r.2) ∧
      FileAt execOnly d ∧ ∀ r ∈ execOnly.readOnly, Mapped d r.1 r.2 := by
  let : Host := mkX64HostExt spec lay (P ++ lib) hX
  have h := (Bool.and_eq_true_iff.mp h).2
  split at h
  · next f hf =>
    obtain ⟨hP, hE⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
    have hL := hL f hf
    have ha := own_host hX
    exact ⟨fileAt_of_check hL ha hP, mapped_of_check hL ha hP, fileAt_of_check hL ha hE, mapped_of_check hL ha hE⟩
  · cases h

/-- **The constant's bytes at the entry.** -/
theorem setupConst_at (hX : lay.structuralOkExt spec (P ++ lib) = true) (h : proverRunOk spec lay P lib bs = true)
    {d : DataMem} (hL : BytesLoaded bs d) :
    letI : Host := mkX64HostExt spec lay (P ++ lib) hX
    BytesAt d (addrOf setupConst.1) setupConst.2 := by
  let : Host := mkX64HostExt spec lay (P ++ lib) hX
  have h := (Bool.and_eq_true_iff.mp h).2
  split at h
  · next f hf =>
    simp only [Bool.and_eq_true] at h
    simpa using part_of_check (hL f hf) (own_host hX) h.2.2
  · cases h

end

#guard_axioms codeFile_at
#guard_axioms setupConst_at
#guard_axioms proverRun_code
#guard_axioms proverRun_facts

end ProverAsm.Runtime.X64
