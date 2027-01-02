module

public import ProverX64V3Clmul.Execute.ExecOnce.Walks0
public import ProverX64V3Clmul.Execute.SegRun.Frame
public import ProverX64V3Clmul.Execute.SegWalk.ErrCallees
public import ProverAsm.Model.End.ProgramLaws
public import Bridge.ProverAsm.Statement.Runtime.Libc
public import ProverX64V3Clmul.Execute.ExecOnce.Format

/-!
# `execute_once` (x86-64): the call and the entry facts of part P0

A call of `execute_once` (`Call`): the runtime, the callees' stack `S`, the runtime's state, the
witness's names, `main_frame`, the entry state. Its frame (`Call.fr`) is a `SegRun.Fr` of
`frameSize` bytes, so its outer memory, `Heapish`, `Clean`, `RtNow` and the calls into the runtime
are `SegRun/Frame.lean`'s.

`Entry c`: what part P0 (the entry's tests) reads of the entry: the frame's runtime facts, the
result and the `Vec` writable (`Clean`, apart from the GOT slots), the program, the public input and
the witness's entries read-only areas, `main_frame` at the program's `120`, the witness's length,
each entry's name a `&str` at `8` over a read-only area, of fewer than `2^63` bytes (a Rust string's
`isize::MAX` bound, which `format_inner`'s contract asks of its argument), the message's template;
the program's sites (`SegWalk.SitesAt`) and the strings `ExecError::new` reads (`ErrBytesAt`), each
byte a read-only area. The contract's precondition gives it.

`Twice c i`: entry `i`'s name is an earlier entry's; `NoTwiceBelow c i`: no entry below `i` repeats
an earlier one's. `c.GivenTwice`: some entry repeats one (`Execute.givenTwice`'s condition).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverAsm.Model.End (StrRefAt)

@[expose] public section

/-- A call of `execute_once`. -/
structure Call where
  rt : Runtime
  S : Nat
  σ : RtState
  names : List String
  mf : Nat
  m0 : MachineData

namespace Call

/-- The function's frame. -/
abbrev fr (c : Call) : Fr := ⟨c.rt, c.S, frameSize, c.σ, c.m0⟩

/-- The witness's length. -/
abbrev n (c : Call) : Nat := c.names.length

/-- The result's address. -/
abbrev res (c : Call) : BitVec 64 := reg c.m0 .rdi

/-- The program's address. -/
abbrev prog (c : Call) : BitVec 64 := reg c.m0 .rsi

/-- The witness's address. -/
abbrev wit (c : Call) : BitVec 64 := reg c.m0 .rdx

/-- The public input's address. -/
abbrev pub (c : Call) : BitVec 64 := reg c.m0 .r8

/-- The Keccak steps' `Vec`'s address. -/
abbrev vec (c : Call) : BitVec 64 := reg c.m0 .r9

/-- Entry `i` of the witness, 48 bytes. -/
def entryAt (c : Call) (i : Nat) : BitVec 64 := c.wit + BitVec.ofNat 64 (48 * i)

/-- Entry `i`'s name is an earlier entry's. -/
def Twice (c : Call) (i : Nat) : Prop := ∃ j < i, c.names[j]? = c.names[i]?

/-- No entry below `i` repeats an earlier entry's name. -/
def NoTwiceBelow (c : Call) (i : Nat) : Prop := ∀ i' < i, ¬ c.Twice i'

/-- Some entry repeats an earlier entry's name (`Execute.givenTwice`). -/
def GivenTwice (c : Call) : Prop := ∃ i < c.n, c.Twice i

end Call

/-- **The `n` bytes at `p` of a name**: read-only data, or no byte, at any address. -/
def NameArea (f : Fr) (p : BitVec 64) (n : Nat) : Prop := NoWrap p n ∧ (0 < n → f.Area p n)

/-- **What part P0 reads of the entry.** The argument regions that it writes, the result and the `Vec`, are apart from each
other and from the program and the public input, which it only reads. -/
structure Entry [Kraken.Labels] (c : Call) : Prop where
  ok : c.fr.Ok
  df : c.m0.df = false
  align : (rspOf c.m0).toNat % 16 = 8
  res : c.fr.Area c.res 296
  resGot : GotApart c.res 296
  vec : c.fr.Area c.vec 24
  vecGot : GotApart c.vec 24
  prog : c.fr.Area c.prog 216
  pub : c.fr.Area c.pub 48
  args : Apart c.res 296 c.prog 216 ∧ Apart c.res 296 c.pub 48 ∧ Apart c.res 296 c.vec 24 ∧
    Apart c.prog 216 c.vec 24 ∧ Apart c.pub 48 c.vec 24
  mf : WordAt c.m0.dmem (c.prog + 120#64) 4 c.mf
  len : (reg c.m0 .rcx).toNat = c.n
  witNw : NoWrap c.wit (48 * c.n)
  wit : ∀ i < c.n, c.fr.Area (c.entryAt i) 48 ∧ Apart (c.entryAt i) 48 c.res 296 ∧
    Apart (c.entryAt i) 48 c.vec 24
  tmpl : c.fr.Area (addrOf twiceTemplateLabel) twiceTemplateBytes.length ∧
    BytesAt c.m0.dmem (addrOf twiceTemplateLabel) twiceTemplateBytes
  names : ∀ i (h : i < c.n), StrRefAt c.m0.dmem (c.entryAt i + 8#64) c.names[i] ∧
    ∀ p : BitVec 64, WordAt c.m0.dmem (c.entryAt i + 8#64) 8 p.toNat →
      NameArea c.fr p c.names[i].utf8ByteSize
  nameLen : ∀ i (h : i < c.n), c.names[i].utf8ByteSize < 2 ^ 63
  sites : SegWalk.SitesAt c.m0.dmem c.prog ∧
    ∀ q, SegWalk.sitesFoot c.m0.dmem c.prog q → c.fr.Area q 1
  errBytes : ErrBytesAt c.m0.dmem
  errAreas : ∀ r ∈ errConstRegions, c.fr.Area r.1 r.2

end

end ProverX64V3Clmul.Execute.ExecOnce
