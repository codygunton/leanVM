module

public import ProverX64V3Clmul.Execute.SegWalk.Callees

/-!
# `execute_once`'s `format!("witness stream `{}` given twice", name)` (x86-64)

`execute_once` (`execute.rs:829`) formats the fault's message with `alloc::fmt::format::format_inner`
(standard library code, left as a contract, as `SiteFormatSpec` is for `ExecError::new`'s
`format!("{} (line {})", ...)`): the template `.Lanon.fa7bb112913a791c48da4d7d7df50f96.467` (33
bytes: the literal `witness stream ``, an argument, the literal `` given twice`), one argument, a
`&String` formatted by `<String as Display>::fmt`. The result is a fresh `String`; its content is
not assumed (the end statement reads only the error's status and `pc`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk (ReadOk OutOk SiteFormatPost formatInnerLabel)

@[expose] public section

/-- The template of `format!("witness stream `{}` given twice", name)`. -/
def twiceTemplateLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.467"

/-- The template's bytes as the pinned standard library encodes them (`.asciz`, 33 bytes). -/
def twiceTemplateBytes : List UInt8 :=
  [0x10] ++ "witness stream `".toUTF8.toList ++ [0xc0, 0x0d] ++ "` given twice".toUTF8.toList ++ [0]

/-- `<String as Display>::fmt` (the copy `execute_once` takes the address of). -/
def stringDisplayLabel : Label :=
  "_RNvXsq_NtCsgFX3jaOk65H_5alloc6stringNtB5_6StringNtNtCskADBYZwJmSU_4core3fmt7Display3fmt.294"

/-- `format_inner(out, template, args)`'s precondition for `format!("witness stream `{}` given
twice", name)` (RDI, RSI, RDX), with `S` bytes of stack and the runtime at `σ`: the direction flag
clear, RSP `8` modulo `16`; RSI the template, its bytes; RDX, even as in `SiteFormatPre`, one argument
of 16 bytes, the value's
address `ps` and its formatter's: the value a `String` (its pointer `q` at `8`, its length `sl` at
`16`, below `2^63`), formatted by `stringDisplayLabel`; RDI the 24 bytes of the returned `String`
(`OutOk`); `format_inner`'s two constants (`FmtConstsAt`); every byte the call reads `ReadOk`. -/
def TwiceFormatPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  let a := reg m .rdx
  ∃ ps q sl : Nat, RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ a.toNat % 2 = 0 ∧
    reg m .rsi = addrOf twiceTemplateLabel ∧ BytesAt m.dmem (reg m .rsi) twiceTemplateBytes ∧
    WordAt m.dmem a 8 ps ∧ WordAt m.dmem (a + 8#64) 8 (addrOf stringDisplayLabel).toNat ∧
    WordAt m.dmem (BitVec.ofNat 64 ps + 8#64) 8 q ∧ WordAt m.dmem (BitVec.ofNat 64 ps + 16#64) 8 sl ∧
    sl < 2 ^ 63 ∧ OutOk σ m S (reg m .rdi) 24 ∧ FmtConstsAt m.dmem ∧
    ∀ r ∈ [(reg m .rsi, twiceTemplateBytes.length), (a, 16), (BitVec.ofNat 64 ps, 24),
      (BitVec.ofNat 64 q, sl)] ++ fmtConstRegions, ReadOk σ m S (reg m .rdi) r

/-- **`format_inner`'s contract on `format!("witness stream `{}` given twice", name)`**: as
`SiteFormatSpec`'s, a fresh `String`, the hole left alone (`SiteFormatPost`). A failed allocation
ends at a stop entry. An instance of `FormatInnerSpec` (`Execute/FormatOf.lean`), an open
hypothesis. -/
def TwiceFormatSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecOrStop (Kraken.label! formatInnerLabel) (TwiceFormatPre rt S σ) (SiteFormatPost rt S σ)

end

end ProverX64V3Clmul.Execute.ExecOnce
