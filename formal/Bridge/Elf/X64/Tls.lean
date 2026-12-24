module

public import Bridge.Elf.Binary.Elf64

/-!
# The thread-local layout of a linked x86-64 executable

The pinned assembly reaches its thread-locals local-dynamically (`leaq S@TLSLD(%rip), %rdi; callq
__tls_get_addr@PLT`, then `S@DTPOFF+a(%rax)`). The linker of an EXECUTABLE relaxes each access to the
local-exec form: the pair becomes the 12 bytes of `mov %fs:0, %rax` with three `data16` prefixes
(`x64RelaxedTlsBytes`, `Bridge.Elf.Binary.DecodeX64`), and the 32-bit displacement of each `S@DTPOFF+a`
operand in code becomes the thread-pointer offset of `S` plus `a`. In x86-64 variant II, for the TLS segment
of the executable (module 1), that offset is `st_value(S) - alignUp(p_memsz, p_align)`
(`x64TlsTpoff`), computed here in `Int`.

- `x64TlsSegment`: `(p_vaddr, p_memsz, p_align)` of the ONE `PT_TLS` program header.
- `x64TlsSymValue`: the module-relative `st_value` of the ONE `.symtab` symbol of that name, which must be
  `STT_TLS` and defined in a section.
- `x64TlsSupported`: the layouts the formula is claimed for. It rejects a file that is not an
  executable (`ET_EXEC`, or `ET_DYN` with `DF_1_PIE`: no claim for a shared object), a `p_align` that is
  not a power of two (`0` and `1` mean no alignment), a nonzero residue `p_vaddr % p_align` (for which the
  loader's block offset differs from the linker's), `p_filesz > p_memsz`, and a block of `2 ^ 31` bytes
  or more (so each offset fits a sign-extended `disp32`).
- `x64DtpoffWindows`: the address of the `@DTPOFF` label of each thread-local, its offset modulo `2 ^ 64`;
  `x64DtpoffWindows_sound` states what an accepted result gives.

TRUST (not checked here): the loader places the block of module 1 so that it ends at the thread pointer
`TP` and stores `TP` at `%fs:0` (the x86-64 variant II convention of the System V psABI), with `TP` aligned
to at least `p_align`. Equal displacements do NOT show that the relaxed instruction has the effects of the
modelled pair (registers, flags, the pushed return address): that simulation obligation is stated with the
model (`ProverAsm.Statement.X64`), not here.
-/

namespace NativeRustcX64.BinaryBridge

open NativeRustc.Binary.Elf64

@[expose] public section

/-- `PT_TLS`, the program header of the thread-local storage template. -/
def PT_TLS : UInt32 := 7

/-- `(p_type, p_vaddr, p_memsz, p_align)` of program header `i` of `elfBytes`, read at the header table of
`f`; `none` past the file's end. (`Phdr` does not hold `p_align`.) -/
def x64PhdrTypeVaMemAlign (elfBytes : ByteArray) (f : File) (i : Nat) : Option (UInt32 × Nat × Nat × Nat) := do
  let base := f.ehdr.ePhoff + i * f.ehdr.ePhentsize
  let t ← readU32LE elfBytes base
  let va ← readU64LE elfBytes (base + 16)
  let msz ← readU64LE elfBytes (base + 40)
  let al ← readU64LE elfBytes (base + 48)
  pure (t, va.toNat, msz.toNat, al.toNat)

/-- **The TLS segment** of the ELF `elfBytes`: `(p_vaddr, p_memsz, p_align)` of its one `PT_TLS` program
header. `none` when the file does not parse, or has no `PT_TLS` header or several. -/
def x64TlsSegment (elfBytes : ByteArray) : Option (Nat × Nat × Nat) :=
  match parse elfBytes with
  | .error _ => none
  | .ok f =>
    let tls := (List.range f.ehdr.ePhnum).filterMap fun i =>
      match x64PhdrTypeVaMemAlign elfBytes f i with
      | some (t, va, msz, al) => if t == PT_TLS then some (va, msz, al) else none
      | none => none
    match tls with
    | [s] => some s
    | _ => none

/-- Whether the `.symtab` symbol `s` is a thread-local defined in a section (`STT_TLS`,
`0 < st_shndx < SHN_LORESERVE`). -/
def x64SymIsDefinedTls (s : Sym) : Bool :=
  (s.info &&& 0xF) == STT_TLS && s.shndx != SHN_UNDEF && s.shndx < SHN_LORESERVE

/-- **A thread-local's module-relative value**: the `st_value` of the one `.symtab` symbol named `sym`,
which must be a thread-local defined in a section (`x64SymIsDefinedTls`). `none` when the file does not
parse, when no symbol or several symbols have that name, or when the one symbol is not such a
thread-local. -/
def x64TlsSymValue (elfBytes : ByteArray) (sym : String) : Option Nat :=
  match parse elfBytes with
  | .error _ => none
  | .ok f =>
    let target := sym.toUTF8.data.toList
    match f.symtab.filter (·.nameBytes == target) with
    | [s] => if x64SymIsDefinedTls s then some s.value else none
    | _ => none

/-- `n` rounded up to the alignment `a` (`a ≤ 1`: `n` itself). -/
def x64TlsAlignUp (n a : Nat) : Nat := if a ≤ 1 then n else (n + a - 1) / a * a

/-- The thread-pointer offset (x86-64 variant II, local exec) of the thread-local whose module-relative
value is `v`, in the TLS segment of size `memsz` and alignment `al`, in `Int`. -/
def x64TlsTpoff (v memsz al : Nat) : Int := (v : Int) - (x64TlsAlignUp memsz al : Int)

/-- Whether `elfBytes` is an executable: `ET_EXEC`, or `ET_DYN` whose `DT_FLAGS_1` has `DF_1_PIE`. A
shared object fails. -/
def x64IsExecutable (f : File) : Bool :=
  f.ehdr.eType == ET_EXEC ||
    (f.ehdr.eType == ET_DYN &&
      match f.dynEntries with
      | some es => es.any fun (tag, val) => tag == DT_FLAGS_1 && (val &&& DF_1_PIE) != 0
      | none => false)

/-- `p_filesz` of the one `PT_TLS` program header of `f` (`Phdr` holds it); `none` with zero or several. -/
def x64TlsFilesz (f : File) : Option Nat :=
  match f.phdrs.filter (·.pType == PT_TLS) with
  | [p] => some p.pFilesz
  | _ => none

/-- **The TLS layouts the offset formula is claimed for** (the segment `(va, memsz, al)` of `elfBytes`):
an executable, `al` `0`, `1` or a power of two, residue `va % al = 0`, `p_filesz ≤ p_memsz`, and the
rounded block below `2 ^ 31` bytes. Every other layout is rejected. -/
def x64TlsSupported (elfBytes : ByteArray) (va memsz al : Nat) : Bool :=
  match parse elfBytes with
  | .error _ => false
  | .ok f =>
    x64IsExecutable f &&
      (decide (al ≤ 1) || al &&& (al - 1) == 0) &&
      (decide (al ≤ 1) || va % al == 0) &&
      (match x64TlsFilesz f with
        | some fsz => decide (fsz ≤ memsz)
        | none => false) &&
      decide (x64TlsAlignUp memsz al < 2 ^ 31)

/-- The `@DTPOFF` label of the thread-local `sym`. -/
def x64DtpoffLabel (sym : String) : String := sym ++ "@DTPOFF"

/-- The address of the `@DTPOFF` label of each thread-local of `syms` in the segment of size `memsz` and
alignment `al`: its thread-pointer offset modulo `2 ^ 64`. Each symbol must resolve (`x64TlsSymValue`) and
lie in the segment (`v ≤ memsz`). -/
def x64DtpoffWindowsAux (elfBytes : ByteArray) (memsz al : Nat) :
    List String → Except String (List (String × Nat))
  | [] => .ok []
  | s :: ss =>
    match x64TlsSymValue elfBytes s with
    | none => .error s!"TLS: `{s}` is not one defined STT_TLS symbol of .symtab"
    | some v =>
      if v ≤ memsz then
        match x64DtpoffWindowsAux elfBytes memsz al ss with
        | .error e => .error e
        | .ok rest => .ok ((x64DtpoffLabel s, ((x64TlsTpoff v memsz al) % (2 ^ 64 : Int)).toNat) :: rest)
      else .error s!"TLS: `{s}` at {v} lies outside the TLS segment of {memsz} bytes"

/-- **The `@DTPOFF` windows** of the thread-locals `syms` in `elfBytes`: the one TLS segment, accepted by
`x64TlsSupported`, and the label `sym@DTPOFF` of each at `x64TlsTpoff v memsz al` modulo `2 ^ 64`. -/
def x64DtpoffWindows (elfBytes : ByteArray) (syms : List String) : Except String (List (String × Nat)) :=
  match x64TlsSegment elfBytes with
  | none => .error "TLS: no single PT_TLS program header"
  | some (va, memsz, al) =>
    if x64TlsSupported elfBytes va memsz al then x64DtpoffWindowsAux elfBytes memsz al syms
    else .error s!"TLS: unsupported TLS segment (p_vaddr {hexNat va}, p_memsz {memsz}, p_align {al}): \
      not an executable, p_align not 0, 1 or a power of two, a nonzero residue, p_filesz > p_memsz, or \
      a block of 2^31 bytes or more"

theorem x64DtpoffWindowsAux_sound {elfBytes : ByteArray} {memsz al : Nat} :
    ∀ {syms : List String} {ws : List (String × Nat)},
      x64DtpoffWindowsAux elfBytes memsz al syms = .ok ws →
      ∀ s ∈ syms, ∃ v, x64TlsSymValue elfBytes s = some v ∧ v ≤ memsz ∧
        (x64DtpoffLabel s, ((x64TlsTpoff v memsz al) % (2 ^ 64 : Int)).toNat) ∈ ws
  | [], _, _, s, hs => by simp at hs
  | t :: ts, ws, h, s, hs => by
    cases hv : x64TlsSymValue elfBytes t with
    | none => exact absurd h (by simp [x64DtpoffWindowsAux, hv])
    | some v =>
      by_cases hle : v ≤ memsz
      · cases hr : x64DtpoffWindowsAux elfBytes memsz al ts with
        | error e => exact absurd h (by simp [x64DtpoffWindowsAux, hv, hle, hr])
        | ok rest =>
          simp only [x64DtpoffWindowsAux, hv, hle, hr, ↓reduceIte, Except.ok.injEq] at h
          subst h
          rcases List.mem_cons.mp hs with rfl | hs'
          · exact ⟨v, hv, hle, List.mem_cons_self⟩
          · obtain ⟨v', hv', hle', hm⟩ := x64DtpoffWindowsAux_sound hr s hs'
            exact ⟨v', hv', hle', List.mem_cons_of_mem _ hm⟩
      · exact absurd h (by simp [x64DtpoffWindowsAux, hv, hle])

theorem x64TlsSupported_residue {elfBytes : ByteArray} {va memsz al : Nat}
    (h : x64TlsSupported elfBytes va memsz al = true) : al ≤ 1 ∨ va % al = 0 := by
  unfold x64TlsSupported at h
  cases hp : parse elfBytes with
  | error e => rw [hp] at h; exact absurd h (by simp)
  | ok f =>
    rw [hp] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact h.1.1.2

/-- **What accepted `@DTPOFF` windows give**: the one TLS segment `(va, memsz, al)`, its start aligned
(`al ≤ 1 ∨ va % al = 0`), and for each thread-local of `syms` its value `v` (the one defined `STT_TLS`
symbol of that name, inside the segment) with its label at `x64TlsTpoff v memsz al` modulo `2 ^ 64`. -/
theorem x64DtpoffWindows_sound {elfBytes : ByteArray} {syms : List String} {ws : List (String × Nat)}
    (h : x64DtpoffWindows elfBytes syms = .ok ws) :
    ∃ va memsz al, x64TlsSegment elfBytes = some (va, memsz, al) ∧ (al ≤ 1 ∨ va % al = 0) ∧
      ∀ s ∈ syms, ∃ v, x64TlsSymValue elfBytes s = some v ∧ v ≤ memsz ∧
        (x64DtpoffLabel s, ((x64TlsTpoff v memsz al) % (2 ^ 64 : Int)).toNat) ∈ ws := by
  cases hseg : x64TlsSegment elfBytes with
  | none => exact absurd h (by simp [x64DtpoffWindows, hseg])
  | some p =>
    obtain ⟨va, memsz, al⟩ := p
    by_cases hs : x64TlsSupported elfBytes va memsz al = true
    · simp only [x64DtpoffWindows, hseg, hs, ↓reduceIte] at h
      exact ⟨va, memsz, al, rfl, x64TlsSupported_residue hs, x64DtpoffWindowsAux_sound h⟩
    · exact absurd h (by simp [x64DtpoffWindows, hseg, hs])

/-- The window's address, read back as a 64-bit label value, is the offset modulo `2 ^ 64`. -/
theorem int64_ofNat_emod_toNat (t : Int) : Int64.ofNat ((t % (2 ^ 64 : Int)).toNat) = Int64.ofInt t := by
  apply Int64.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  simp only [Int64.toBitVec_ofInt, BitVec.toNat_ofInt]
  have h0 : 0 ≤ t % (2 ^ 64 : Int) := Int.emod_nonneg _ (by decide)
  have h1 : t % (2 ^ 64 : Int) < 2 ^ 64 := Int.emod_lt_of_pos _ (by decide)
  show (BitVec.ofNat 64 _).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  norm_cast

end

end NativeRustcX64.BinaryBridge
