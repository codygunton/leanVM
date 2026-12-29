module

public import ProverX64V3Clmul.Execute.SegWalk.RunIn
public import ProverX64V3Clmul.Execute.SegWalk.Callees
public import ProverAsm.Runtime.X64.FormatConfined
public import ProverX64V3Clmul.Runtime.Ghost.Fns

/-!
# `format_inner`'s contract under a run (x86-64)

`FormatInnerSpec` is the contract in the program's own run. Under a run `E` (`RunCfg`) the call also takes bytes of the run:

- `RdLive`: a byte that the run may read while the runtime's live blocks are live;
- `FmtIn`: its stack, the 24 bytes of its result, what it reads (`fmtRegs`), and that no byte that it writes becomes frozen;
  `FormatInnerFn`: the contract, for any template;
- `SiteIn`: the same for `ExecError::new`'s template, whose arguments are found in memory (`SiteReg`).

`formatInner_E` and `siteFormat_E` (`Execute/FormatRun.lean`) prove them from the pinned code.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- **A byte that the run may read**: at any time, or while the runtime's block that holds it is live. -/
def RdLive (E : RunCfg) (σ : RtState) (q : BitVec 64) : Prop := (∀ d, E.Rd d q) ∨ InWords σ.live q

/-- **The bytes of the run `E` that `format_inner` takes** with `S` bytes of stack. -/
structure FmtIn [Kraken.Labels] (E : RunCfg) (S : Nat) (σ : RtState) (ps : List FmtPiece) (xs : List FmtArg) (m : MachineData) : Prop where
  stk : E.OnStk S m
  out : Owns E (InRange (reg m .rdi) 24)
  rd : ∀ r ∈ fmtRegs ps xs m, ∀ q, InRange r.1 r.2 q → RdLive E σ q
  /-- No byte that the call may write becomes frozen. -/
  thaw : Thaw E σ S m fun q ↦ InRange (reg m .rdi) 24 q ∨ scratchRet m S q

/-- **`format_inner`'s contract under the run `E`**, for any template. -/
def FormatInnerFn [Host] (E : RunCfg) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ ps xs ts, SpecOrAllocR E.tr (Kraken.label! fmtInnerLabel) (fun m ↦ FormatInnerPre rt S σ ps xs ts m ∧ FmtIn E S σ ps xs m)
    (FormatInnerPost rt S σ (fmtText ps ts))

/-- A region that `format_inner` reads on `ExecError::new`'s template (`SiteFormatPre`): the template, the two arguments, the `&str` and its bytes, the `u32`,
the constants. -/
def SiteReg [Kraken.Labels] (m : MachineData) (r : BitVec 64 × Nat) : Prop :=
  ∃ ps pn q sl : Nat, WordAt m.dmem (reg m .rdx) 8 ps ∧ WordAt m.dmem (reg m .rdx + 16#64) 8 pn ∧ WordAt m.dmem (BitVec.ofNat 64 ps) 8 q ∧
    WordAt m.dmem (BitVec.ofNat 64 ps + 8#64) 8 sl ∧
      r ∈ [(reg m .rsi, 13), (reg m .rdx, 32), (BitVec.ofNat 64 ps, 16), (BitVec.ofNat 64 q, sl), (BitVec.ofNat 64 pn, 4)] ++ fmtConstRegions

/-- **The bytes of the run `E` that `format_inner` takes on that template**, besides its stack. -/
structure SiteIn [Kraken.Labels] (E : RunCfg) (S : Nat) (σ : RtState) (m : MachineData) : Prop where
  out : Owns E (InRange (reg m .rdi) 24)
  rd : ∀ r, SiteReg m r → Reads E (InRange r.1 r.2)
  /-- No byte that the call may write becomes frozen. -/
  thaw : Thaw E σ S m fun q ↦ InRange (reg m .rdi) 24 q ∨ scratchRet m S q

end

public section

/-- Such a byte is the run's to read at a memory where the runtime is in `σ`. -/
theorem RdLive.at [Host] {E : RunCfg} (hE : E.Ok) {σ : RtState} {q : BitVec 64} (h : RdLive E σ q) {d : DataMem} (hinv : E.rt.Inv σ d) (hla : LiveApart σ d) :
    E.Rd d q := h.elim (fun h ↦ h d) fun h ↦ (hE.live σ d hinv hla q h).1

/-- `format_inner`'s contract, in the program's own run, which may stop at any stop entry. -/
theorem FormatInnerFn.of_seq [Host] {rt : Runtime} {S : Nat} (h : FormatInnerSpec rt S) : FormatInnerFn (seqStopCfg rt) rt S :=
  fun σ ps xs ts m hm ↦ h σ ps xs ts m hm.1

end

end ProverX64V3Clmul.Execute.SegWalk
