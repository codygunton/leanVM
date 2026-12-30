module

public import ProverAsm.Runtime.X64.LoadedLayout
import ProverAsm.Heavy

/-!
# The code of the layout against the file, with every operand's address

`verifyX64Elf` compares the functions of the specification, and looks up a label only in the specification's own
functions, tables and GOT slots. It says nothing of a function of `X`, and refuses an operand that names an object of
`X`. This file runs the checker's own decoder and its own test of an instruction (`decodeX64Instr`, `x64InstrMatches`) on
**every section of the layout that has an instruction**, a function of the specification or of `X`, with the addresses of
the whole layout (`layoutAddr`) and no label let through.

- `codeFileOk f adr secs`: the check. `codeFile_at`: each instruction is in the file at the host's address, with its size,
  and the decoded instruction matches it.
- **One pair is accepted that is not in the file** (`tlsIn`): `leaq x@TLSLD(%rip), %rdi; callq __tls_get_addr@PLT`, where
  the linker put `movq %fs:0, %rax` in its 12 bytes. The checker refuses it. That the call's contract is what this
  instruction does is a premise on the process, open: no theorem here says it.
- `proverRunOk`: the check on the file with this test in the place of `verifyX64Elf`. `proverRun_facts`: what
  `proverFile_facts` gives.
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

/-- **The instruction `i` of `n` bytes at `off` is a half of a relaxed thread-local access**: the 7 bytes of the `leaq` of
a `tls_index`, or the 5 of the call after it. -/
def tlsIn (bs : ByteArray) (off n : Nat) (i : Instr) : Bool :=
  match i with
  | .regular _ _ (.lea r a) =>
    n == 7 && (match r with
      | .low .rdi _ => true
      | _ => false) && tlsBytesAt bs off &&
      match extractX64LabelAddend a.disp with
      | some (l, 0) => l.endsWith "@TLSLD"
      | _ => false
  | .regular _ _ (.call (.rel e)) =>
    n == 5 && Nat.ble 7 off && tlsBytesAt bs (off - 7) &&
      match extractX64LabelAddend e with
      | some (l, 0) => l == "__tls_get_addr@PLT"
      | _ => false
  | _ => false

/-- **The instruction `i` of `n` bytes is at `off`** in the bytes `bs` of the address `va`. -/
def instrIn (bs : ByteArray) (va : Nat) (adr : Label → Option Nat) (off n : Nat) (i : Instr) : Bool :=
  (match decodeX64Instr bs off (va + off) with
    | .ok (dec, len) => len == n && x64InstrMatches i dec (va + off) (va + off + len) adr fun _ ↦ false
    | .error _ => false) || tlsIn bs off n i

/-- The directives from the offset `off` are in the bytes `bs` of the address `va`. No data may be between. -/
def codeIn (bs : ByteArray) (va : Nat) (adr : Label → Option Nat) : Program → List Nat → Nat → Bool
  | [], _, off => off == bs.size
  | .label _ :: ds, _ :: ns, off => codeIn bs va adr ds ns off
  | .instr i :: ds, n :: ns, off =>
    instrIn bs va adr off (max 1 n) i && codeIn bs va adr ds ns (off + max 1 n)
  | .align _ (some 0x90) :: ds, n :: ns, off =>
    checkNopPadding bs off (max 1 n) && codeIn bs va adr ds ns (off + max 1 n)
  | _, _, _ => false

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
    | some bs => codeIn bs s.vaddr adr s.prog s.dirSizes 0
    | none => false

/-- **Every section with an instruction is in the file.** -/
def codeFileOk (f : File) (adr : Label → Option Nat) (secs : List (FlatSec Instr ConstExpr)) : Bool :=
  secs.all fun s ↦ !hasCode s || secIn f adr s

/-- **The one check on the file `bs` and the layout**, with this test of the code. -/
def proverRunOk (spec : X64ElfSpec) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr)) (bs : ByteArray) : Bool :=
  proverLayoutOk spec lay X &&
    match NativeRustc.Binary.Elf64.parse bs with
    | .ok f => imagesOk spec lay X f && codeFileOk f (layoutAddr spec lay X) (lay.rawSectionsExt spec X)
    | .error _ => false

end

public section

variable {f : File} {adr : Label → Option Nat} {spec : X64ElfSpec} {lay : X64ElfLayout}
  {X : List (FlatSec Instr ConstExpr)}

/-- Each instruction of the directives is in the bytes at its offset. -/
theorem instr_of_codeIn {bs : ByteArray} {va : Nat} : ∀ {F : Program} {ns : List Nat} {off : Nat},
    codeIn bs va adr F ns off = true → ∀ {j : Nat} {i : Instr}, F[j]? = some (.instr i) →
      ∃ n, instrIn bs va adr (off + ((F.zipWith directiveBytes ns).take j).sum) (max 1 n) i = true ∧ ns[j]? = some n
  | [], _, _, _, j, i, hj => by simp at hj
  | _ :: _, [], _, h, _, _, _ => by simp [codeIn] at h
  | d :: ds, n :: ns, off, h, j, i, hj => by
    have next : codeIn bs va adr ds ns (off + directiveBytes d n) = true → ∀ {k : Nat}, ds[k]? = some (.instr i) →
        ∃ n', instrIn bs va adr (off + (((d :: ds).zipWith directiveBytes (n :: ns)).take (k + 1)).sum) (max 1 n') i =
          true ∧ (n :: ns)[k + 1]? = some n' := fun h k hk ↦ by
      obtain ⟨n', h1, h2⟩ := instr_of_codeIn h hk
      refine ⟨n', ?_, by simpa using h2⟩
      rwa [List.zipWith_cons_cons, List.take_succ_cons, List.sum_cons, ← Nat.add_assoc]
    cases d with
    | label l =>
      cases j with
      | zero => cases hj
      | succ k => exact next h hj
    | instr e =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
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

/-- **Each instruction of the layout is in the file at the host's address**, for a section with code of the
specification or of `X`: at the place `k + j` of the program, `n` bytes long, it is `instrIn` the section's bytes. -/
theorem codeFile_at (hX : lay.structuralOkExt spec X = true)
    (h : codeFileOk f adr (lay.rawSectionsExt spec X) = true) {s : FlatSec Instr ConstExpr}
    (hs : s ∈ lay.rawSectionsExt spec X) (hc : hasCode s = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∃ k bs, NativeRustcX64.Placed s.prog k ∧ f.vaddrToSlice s.vaddr s.byteLen = some bs ∧
      f.isExecNonWritable s.vaddr s.byteLen = true ∧ ∀ j i, s.prog[j]? = some (.instr i) →
        Host.addrOf (k + j) = Int64.ofNat (s.vaddr + secOffset s j) ∧
          ∃ n, instrIn bs s.vaddr adr (secOffset s j) (max 1 n) i = true ∧ s.dirSizes[j]? = some n := by
  let : Host := mkX64HostExt spec lay X hX
  have h := List.all_eq_true.mp h s hs
  rw [hc, Bool.not_true, Bool.false_or] at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨k, hP, hk⟩ := X64ElfLayout.structuralOkExt_addrOf hX hs
  split at h2
  · next bs hb =>
    refine ⟨k, bs, hP, hb, (Bool.and_eq_true_iff.mp h1).1, fun j i hj ↦
      ⟨hk j (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hj).1), ?_⟩⟩
    have := instr_of_codeIn h2 hj
    rwa [Nat.zero_add] at this
  · cases h2

/-- The layout's part of the check. -/
theorem proverRun_layout {bs : ByteArray} (h : proverRunOk spec lay X bs = true) : proverLayoutOk spec lay X = true :=
  (Bool.and_eq_true_iff.mp h).1

/-- The code's part of the check, with the host's addresses. -/
theorem proverRun_code {bs : ByteArray} (h : proverRunOk spec lay X bs = true) :
    ∃ f, NativeRustc.Binary.Elf64.parse bs = .ok f ∧
      codeFileOk f (layoutAddr spec lay X) (lay.rawSectionsExt spec X) = true := by
  have h := (Bool.and_eq_true_iff.mp h).2
  split at h
  · next f hf => exact ⟨f, hf, (Bool.and_eq_true_iff.mp h).2⟩
  · cases h

/-- **The read-only objects of both images are in memory.** -/
theorem proverRun_facts (hX : lay.structuralOkExt spec X = true) {bs : ByteArray}
    (h : proverRunOk spec lay X bs = true) {d : DataMem} (hL : BytesLoaded bs d) :
    letI : Host := mkX64HostExt spec lay X hX
    FileAt proveImageAll d ∧ (∀ r ∈ proveImageAll.readOnly, Mapped d r.1 r.2) ∧
      FileAt execOnly d ∧ ∀ r ∈ execOnly.readOnly, Mapped d r.1 r.2 := by
  let : Host := mkX64HostExt spec lay X hX
  have h := (Bool.and_eq_true_iff.mp h).2
  split at h
  · next f hf =>
    obtain ⟨hP, hE⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
    have hL := hL f hf
    have ha := layoutAddr_host hX
    exact ⟨fileAt_of_check hL ha hP, mapped_of_check hL ha hP, fileAt_of_check hL ha hE, mapped_of_check hL ha hE⟩
  · cases h

end

#guard_axioms codeFile_at
#guard_axioms proverRun_code
#guard_axioms proverRun_facts

end ProverAsm.Runtime.X64
