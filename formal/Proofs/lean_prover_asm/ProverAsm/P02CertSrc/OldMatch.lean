module

public import Bridge.Elf.X64.Basic
public import Bridge.Elf.Binary.DecodeX64

/-!
# The old checker: the comparison of code

Copied from `formal/Bridge/Elf/Binary/DecodeX64.lean` of the held checker tree `e584b425c5`: the linker's 12 bytes at a thread-local pair, and `matchX64Program`, which accepts them.

**One difference in form.** The old `x64InstrMatches` lets a label that no table has pass if `allowExt` allows it and it does not end in `@DTPOFF`. Main's has only the first condition. So `x64InstrMatches` here is
main's, with both conditions in the argument. The two agree but for a conditional jump to a label `…@DTPOFF`, which the old one lets pass if `allowExt` has it: the pinned list `proverExtern` has none (read in the list, no theorem).
-/

namespace OldElf

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustcX64

@[expose] public section

/-- The comparison of one instruction: main's, where a thread-local's offset must resolve. -/
def x64InstrMatches (expected decoded : Instr) (pc nextPc : Nat) (lookupLabel : Label → Option Nat)
    (allowExt : Label → Bool := fun _ => false) : Bool :=
  NativeRustc.Binary.X64.x64InstrMatches expected decoded pc nextPc lookupLabel fun l => allowExt l && !l.endsWith "@DTPOFF"

/-! ## The relaxed local-dynamic thread-local access

The linker of an executable relaxes `leaq S@TLSLD(%rip), %rdi` (7 bytes) followed by `callq
__tls_get_addr@PLT` (5 bytes) to `mov %fs:0, %rax` with three `data16` prefixes, the same 12 bytes
(`x64RelaxedTlsBytes`). The matchers accept the pair at such bytes and give the two directives their
unrelaxed sizes 7 and 5, so every later directive keeps its address. They accept the `lea` only when the
next directive is the `call`, and the `call` only 7 bytes after the start of the 12 bytes. No other path
can end at that point: a decode from any of the first 7 bytes either meets the `0x64` prefix (rejected) or
runs past it. This checks bytes and sizes only: the effects of the relaxed instruction are not those of
the pair (no return address pushed, no caller-saved register clobbered, RAX the thread pointer). -/

/-- `data16 data16 data16 mov %fs:0, %rax`, the linker's relaxation of a local-dynamic pair. -/
def x64RelaxedTlsBytes : List UInt8 := [0x66, 0x66, 0x66, 0x64, 0x48, 0x8B, 0x04, 0x25, 0, 0, 0, 0]

/-- Whether the 12 bytes of `bs` at `off` are `x64RelaxedTlsBytes`. -/
def x64RelaxedTlsAt (bs : ByteArray) (off : Nat) : Bool :=
  (List.range 12).all fun i => readU8 bs (off + i) == x64RelaxedTlsBytes[i]?

/-- The `…@TLSLD` label of a RIP-relative operand. -/
def x64TlsLdOperand? : ConstExpr → Option Label
  | .label l | .sub (.label l) .after_current_instruction => if l.endsWith "@TLSLD" then some l else none
  | _ => none

/-- `leaq S@TLSLD(%rip), %rdi`. -/
def x64IsTlsLdLea : Instr → Bool
  | .regular _ .W64 (.lea (.low .rdi _) { base := some .rip, idx := none, disp, seg := none }) => (x64TlsLdOperand? disp).isSome
  | _ => false

/-- `callq __tls_get_addr@PLT`. -/
def x64IsTlsGetAddrCall : Instr → Bool
  | .regular _ _ (.call (.rel (.label "__tls_get_addr@PLT")))
  | .regular _ _ (.call (.rel (.sub (.label "__tls_get_addr@PLT") .after_current_instruction))) => true
  | _ => false

/-- The `lea` of a local-dynamic pair: `x64IsTlsLdLea`, the next directive `x64IsTlsGetAddrCall`. -/
def x64TlsLeaPair (e : Instr) (ds : Program) : Bool :=
  x64IsTlsLdLea e && match ds with
    | .instr c :: _ => x64IsTlsGetAddrCall c
    | _ => false

/-- The size the matchers give the directive `.instr e` (followed by `ds`) at offset `off` of `bs` when it
is half of a relaxed pair: `7` for its `lea`, `5` for its `call`. -/
def x64RelaxedTlsSize? (bs : ByteArray) (off : Nat) (e : Instr) (ds : Program) : Option Nat :=
  if x64TlsLeaPair e ds && x64RelaxedTlsAt bs off then some 7
  else if x64IsTlsGetAddrCall e && decide (7 ≤ off) && x64RelaxedTlsAt bs (off - 7) then some 5
  else none

/-- Pass 2 over a linked x86-64 function slice: decode every instruction and verify exact 1-to-1
correspondence with `prog` under complete label and GOT slot tables, returning the verified
per-instruction byte-size list. -/
def matchX64Program (bytes : ByteArray) (vaddr : Nat) (prog : Program)
    (lookupLabel : Label → Option Nat)
    (allowExt : Label → Bool := fun _ => false) : Except String (List Nat) := do
  let rec go (off idx : Nat) (sizesRev : List Nat) : Program → Except String (List Nat)
    | [] =>
      if off == bytes.size then pure sizesRev.reverse
      else throw s!"x86-64 trailing bytes at {hexNat (vaddr + off)}"
    | .label _ :: ds => go off (idx + 1) sizesRev ds
    | .align align (some 0x90) :: ds => do
      if align == 0 then throw "zero alignment"
      let curPc := vaddr + off
      let padLen := (align - (curPc % align)) % align
      if padLen == 0 || !checkNopPadding bytes off padLen then
        throw s!"invalid NOP padding for .align {align} at {hexNat curPc} (directive #{idx})"
      go (off + padLen) (idx + 1) (padLen :: sizesRev) ds
    | .instr expected :: ds =>
      match x64RelaxedTlsSize? bytes off expected ds with
      | some len => go (off + len) (idx + 1) (len :: sizesRev) ds
      | none => do
        let (decoded, len) ← decodeX64Instr bytes off (vaddr + off)
        if len == 0 then throw s!"zero-length x86-64 instruction at {hexNat (vaddr + off)}"
        if !x64InstrMatches expected decoded (vaddr + off) (vaddr + off + len) lookupLabel allowExt then
          throw s!"x86-64 instruction mismatch at {hexNat (vaddr + off)} (directive #{idx}, len={len})"
        go (off + len) (idx + 1) (len :: sizesRev) ds
    | _ :: _ => throw s!"unexpected data directive in x86-64 code section at {hexNat (vaddr + off)}"
  go 0 0 [] prog

end

end OldElf
