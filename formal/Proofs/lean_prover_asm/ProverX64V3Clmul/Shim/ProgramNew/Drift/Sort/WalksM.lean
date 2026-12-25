module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.FieldKClosure03

/-!
# `drift::sort`'s walks: the depth, the push and the merges

Every edge check is its own theorem, by the kernel on the walk's states.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Model.Sort.Drift
open ProverX64V3Clmul.Isa.FieldKClosure03

set_option Elab.async false

@[expose] public section

sym_walk wDp := run code (jumpTable code) cuts dp.i dp.S

sym_walk wPs := run code (jumpTable code) cuts ps.i ps.S

sym_walk wMh := run code (jumpTable code) cuts mh.i mh.S

sym_walk wMh2 := run code (jumpTable code) cuts mh2.i mh2.S

sym_walk wQl := run code (jumpTable code) cuts ql.i ql.S

sym_walk wQr := run code (jumpTable code) cuts qr.i qr.S

sym_walk wCp := run code (jumpTable code) cuts cp.i cp.S

sym_walk wMc := run code (jumpTable code) cuts mc.i mc.S

sym_walk wMd := run code (jumpTable code) cuts md.i md.S

sym_walk wMu := run code (jumpTable code) cuts mu.i mu.S

sym_walk wMf := run code (jumpTable code) cuts mf.i mf.S

theorem okDpPs : edgeOkF 18 σDp dp ps 2 wDp.S0 (writable dp) = true := by
  decide +kernel

theorem okDpMh : edgeOkF 18 σDp dp mh 2 wDp.S1 (writable dp) = true := by
  decide +kernel

theorem okPsHd : edgeOkF 18 σPsHd ps hd 2 wPs.S0 (writable ps) = true := by
  decide +kernel

theorem okPsMh : edgeOkF 18 σPsEnd ps mh 2 wPs.S1 (writable ps) = true := by
  decide +kernel

theorem okPsPs : edgeOkF 18 σPsEnd ps ps 2 wPs.S2 (writable ps) = true := by
  decide +kernel

theorem okMhPs : edgeOkF 18 [] mh ps 2 wMh.S0 (writable mh) = true := by
  decide +kernel

theorem okMhMh2 : edgeOkF 18 σMh2 mh mh2 2 wMh.S1 (writable mh) = true := by
  decide +kernel

/-- The merges' callees may write the windows. -/
def clim3 : List (Nat × Nat × Nat) := [(2, 0, 32), (3, 0, 32), (4, 0, 32)]

theorem okMh2Ql : callOk2 σM [] [] mh2 ql 2 wMh2.S0 (writable mh2) [] [] = true := by
  decide +kernel

theorem okMh2Qr : callOk2 σM [] [] mh2 qr 2 wMh2.S1 (writable mh2) [] [] = true := by
  decide +kernel

theorem okMh2Cp : edgeOkF 18 σM mh2 cp 2 wMh2.S2 (writable mh2) = true := by
  decide +kernel

theorem okMh2Ps : edgeOkF 18 (σEmpty (.lit 1)) mh2 ps 2 wMh2.S3 (writable mh2) = true := by
  decide +kernel

theorem okMh2Mh : edgeOkF 18 (σEmpty (.var 50)) mh2 mh 2 wMh2.S4 (writable mh2) = true := by
  decide +kernel

theorem okMh2Cp2 : edgeOkF 18 σM mh2 cp 2 wMh2.S5 (writable mh2) = true := by
  decide +kernel

theorem okMh2Ps2 : edgeOkF 18 (σEmpty (.lit 1)) mh2 ps 2 wMh2.S6 (writable mh2) = true := by
  decide +kernel

theorem okMh2Mh2 : edgeOkF 18 (σEmpty (.var 50)) mh2 mh 2 wMh2.S7 (writable mh2) = true := by
  decide +kernel

theorem okMh2Mh3 : edgeOkF 18 (σJoin (.var 50)) mh2 mh 2 wMh2.S8 (writable mh2) = true := by
  decide +kernel

theorem okMh2Ps3 : edgeOkF 18 (σJoin (.lit 1)) mh2 ps 2 wMh2.S9 (writable mh2) = true := by
  decide +kernel

theorem okQlCp : edgeOkF 18 [] ql cp 2 wQl.S0 (writable ql) = true := by
  decide +kernel

theorem okQlPs : edgeOkF 18 (σMerged (.lit 1)) ql ps 2 wQl.S1 (writable ql) = true := by
  decide +kernel

theorem okQlMh : edgeOkF 18 (σMerged (.var 50)) ql mh 2 wQl.S2 (writable ql) = true := by
  decide +kernel

theorem okQlQr : callOk2 [] [] [] ql qr 2 wQl.S3 (writable ql) [] [] = true := by
  decide +kernel

theorem okQrPs : edgeOkF 18 (σMerged (.lit 1)) qr ps 2 wQr.S0 (writable qr) = true := by
  decide +kernel

theorem okQrMh : edgeOkF 18 (σMerged (.var 50)) qr mh 2 wQr.S1 (writable qr) = true := by
  decide +kernel

theorem okQrCp : edgeOkF 18 [] qr cp 2 wQr.S2 (writable qr) = true := by
  decide +kernel

theorem okCpPs : edgeOkF 18 (σMerged (.lit 1)) cp ps 2 wCp.S0 (writable cp) = true := by
  decide +kernel

theorem okCpMh : edgeOkF 18 (σMerged (.var 50)) cp mh 2 wCp.S1 (writable cp) = true := by
  decide +kernel

theorem okCpMc : callOk2 σMc [] [] cp mc 2 wCp.S2 (writable cp) [] [] = true := by
  decide +kernel

theorem okMcMu : edgeOkF 18 σMu mc mu 2 wMc.S0 (writable mc) = true := by
  decide +kernel

theorem okMcMd : edgeOkF 18 σMd mc md 2 wMc.S1 (writable mc) = true := by
  decide +kernel

theorem okMdMf : callOk2 [] [] [] md mf 2 wMd.S0 (writable md) clim3 [] = true := by
  decide +kernel

theorem okMdMd : edgeOkF 18 σMdN md md 2 wMd.S1 (writable md) = true := by
  decide +kernel

theorem okMdMf2 : callOk2 [] [] [] md mf 2 wMd.S2 (writable md) clim3 [] = true := by
  decide +kernel

theorem okMdMf3 : callOk2 [] [] [] md mf 2 wMd.S3 (writable md) clim3 [] = true := by
  decide +kernel

theorem okMdMd2 : edgeOkF 18 σMdN md md 2 wMd.S4 (writable md) = true := by
  decide +kernel

theorem okMdMf4 : callOk2 [] [] [] md mf 2 wMd.S5 (writable md) clim3 [] = true := by
  decide +kernel

theorem okMuMf : callOk2 [] [] [] mu mf 2 wMu.S0 (writable mu) clim3 [] = true := by
  decide +kernel

theorem okMuMu : edgeOkF 18 σMuN mu mu 2 wMu.S1 (writable mu) = true := by
  decide +kernel

theorem okMuMf2 : callOk2 [] [] [] mu mf 2 wMu.S2 (writable mu) clim3 [] = true := by
  decide +kernel

theorem okMuMf3 : callOk2 [] [] [] mu mf 2 wMu.S3 (writable mu) clim3 [] = true := by
  decide +kernel

theorem okMuMu2 : edgeOkF 18 σMuN mu mu 2 wMu.S4 (writable mu) = true := by
  decide +kernel

theorem okMuMf4 : callOk2 [] [] [] mu mf 2 wMu.S5 (writable mu) clim3 [] = true := by
  decide +kernel

theorem okMfPs : edgeOkF 18 (σMerged (.lit 1)) mf ps 2 wMf.S0 (writable mf) = true := by
  decide +kernel

theorem okMfMh : edgeOkF 18 (σMerged (.var 50)) mf mh 2 wMf.S1 (writable mf) = true := by
  decide +kernel

/-- The push's depth byte `i`: the depth (49) at the stack's length (26), else as it was. -/
def pushB (i : Nat) : Sym :=
  .ite (.cmp .eq .W64 (.var 26) (.lit i)) (.un .trunc .W8 (.var 49)) (.load 0 (142 + i) 1)

/-- The push's run word `i`: the run (25) at the stack's length, else as it was. -/
def pushE (i : Nat) : Sym := .ite (.cmp .eq .W64 (.var 26) (.lit i)) (.var 25) (.load 0 (208 + 8 * i) 8)

/-- A leaf's writes to the run stack are the push's, on each of its `66` slots. -/
def PushW (Sy : SState) : Bool :=
  (List.range 66).all fun i => findWrite 0 (142 + i) Sy.mem == some (pushB i, 0) &&
    (List.range 8).all fun t => findWrite 0 (208 + 8 * i + t) Sy.mem == some (pushE i, t)

theorem wPs_push : PushW wPs.S0 = true ∧ PushW wPs.S1 = true ∧ PushW wPs.S2 = true ∧
    PushW wPs.S3 = true ∧ PushW wPs.S4 = true := by
  decide +kernel

/-- The return, the frame written. -/
theorem okPsRet : exitOk F ps.toCut wPs.S3 (.var 16) [(0, 0, F)] = true := by
  decide +kernel

/-- The final `quicksort`, a tail call: RSP back at the entry's, the callee-saved registers the
entry's, the whole slice, the scratch, the limit `2 ilog2 (len | 1)`, no ancestor; the frame
written. -/
theorem wPs_out : wPs.S4.reg .rsp = some (.ptr 0 784) ∧
    [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all (fun q => wPs.S4.reg q == some (.var q.idx)) = true ∧
    wPs.S4.reg .rdi = some (.var 5) ∧ wPs.S4.reg .rsi = some (.var 4) ∧ wPs.S4.reg .rdx = some (.var 3) ∧
    wPs.S4.reg .rcx = some (.var 2) ∧ wPs.S4.reg .r8 = some (limOf (.var 4) (.reg .r8)) ∧
    wPs.S4.reg .r9 = some (.lit 0) ∧ writesWithin wPs.S4 [(0, 0, F)] = true := by
  decide +kernel

/-- The merges' walks keep the run stack. -/
theorem wMerge_stack : StackKept wMh.S0 = true ∧ StackKept wMh.S1 = true ∧ StackKept wMh2.S0 = true ∧
    StackKept wMh2.S1 = true ∧ StackKept wMh2.S2 = true ∧ StackKept wMh2.S3 = true ∧
    StackKept wMh2.S4 = true ∧ StackKept wMh2.S5 = true ∧ StackKept wMh2.S6 = true ∧
    StackKept wMh2.S7 = true ∧ StackKept wMh2.S8 = true ∧ StackKept wMh2.S9 = true ∧
    StackKept wQl.S0 = true ∧ StackKept wQl.S1 = true ∧ StackKept wQl.S2 = true ∧ StackKept wQl.S3 = true ∧
    StackKept wQr.S0 = true ∧ StackKept wQr.S1 = true ∧ StackKept wQr.S2 = true ∧
    StackKept wCp.S0 = true ∧ StackKept wCp.S1 = true ∧ StackKept wCp.S2 = true ∧
    StackKept wMc.S0 = true ∧ StackKept wMc.S1 = true ∧
    StackKept wMd.S0 = true ∧ StackKept wMd.S1 = true ∧ StackKept wMd.S2 = true ∧ StackKept wMd.S3 = true ∧
    StackKept wMd.S4 = true ∧ StackKept wMd.S5 = true ∧
    StackKept wMu.S0 = true ∧ StackKept wMu.S1 = true ∧ StackKept wMu.S2 = true ∧ StackKept wMu.S3 = true ∧
    StackKept wMu.S4 = true ∧ StackKept wMu.S5 = true ∧ StackKept wMf.S0 = true ∧ StackKept wMf.S1 = true := by
  decide +kernel

/-- `mh2`'s calls of `quicksort`: the left run (`S0`) at the merge's start, the right one (`S1`) after
it; the whole scratch, the limit of the run's length, no ancestor. -/
theorem wMh2_call : wMh2.S0.reg .rsp = some (.ptr 0 0) ∧ wMh2.S0.reg .rdi = some startS ∧
    wMh2.S0.reg .rsi = some (shr1 topS) ∧ wMh2.S0.reg .rdx = some (.var 3) ∧ wMh2.S0.reg .rcx = some (.var 2) ∧
    wMh2.S0.reg .r8 = some (limOf (shr1 topS) (.reg .r8)) ∧ wMh2.S0.reg .r9 = some (.lit 0) ∧
    wMh2.S1.reg .rsp = some (.ptr 0 0) ∧ wMh2.S1.reg .rdi = some (add64 startS (shl5 (shr1 topS))) ∧
    wMh2.S1.reg .rsi = some (shr1 (.var 25)) ∧ wMh2.S1.reg .rdx = some (.var 3) ∧
    wMh2.S1.reg .rcx = some (.var 2) ∧ wMh2.S1.reg .r8 = some (limOf (shr1 (.var 25)) (.reg .r8)) ∧
    wMh2.S1.reg .r9 = some (.lit 0) := by
  decide +kernel

/-- `ql`'s call of `quicksort`: the right run, the whole scratch, the limit of the run's length, no
ancestor. -/
theorem wQl_call : wQl.S3.reg .rsp = some (.ptr 0 0) ∧ wQl.S3.reg .rdi = some rightS ∧
    wQl.S3.reg .rsi = some (.var 53) ∧ wQl.S3.reg .rdx = some (.var 3) ∧ wQl.S3.reg .rcx = some (.var 2) ∧
    wQl.S3.reg .r8 = some (limOf (.var 53) (.reg .r8)) ∧ wQl.S3.reg .r9 = some (.lit 0) := by
  decide +kernel

/-- `cp`'s call of `memcpy`: the shorter run into the scratch. -/
theorem wCp_call : wCp.S2.reg .rsp = some (.ptr 0 0) ∧ wCp.S2.reg .rdi = some (.var 3) ∧
    wCp.S2.reg .rsi = some (.ite (.and (.not (.cmp .ult .W64 (.var 52) (.var 53)))
      (.not (.cmp .eq .W64 (.var 52) (.var 53)))) rightS (.var 55)) ∧
    wCp.S2.reg .rdx = some (shl5 shortS) := by
  decide +kernel

/-- What a merge step writes: the frame and the output entry (region 4). -/
def limO : List (Nat × Nat × Nat) := [(0, 0, F), (4, 0, 32)]

/-- A merge step's output entry: the 32 bytes of region `r`. -/
def OutFrom (r : Nat) (Sy : SState) : Bool :=
  [0, 8, 16, 24].all fun o => (List.range 8).all fun t => findWrite 4 (o + t) Sy.mem == some (.load r o 8, t)

/-- The merge from the end's output: the left run's entry (region 3) when the scratch's key is below
its, else the scratch's (region 2). -/
theorem wMd_out : OutFrom 3 wMd.S0 = true ∧ OutFrom 3 wMd.S1 = true ∧ OutFrom 3 wMd.S2 = true ∧
    OutFrom 2 wMd.S3 = true ∧ OutFrom 2 wMd.S4 = true ∧ OutFrom 2 wMd.S5 = true ∧
    writesWithin wMd.S0 limO = true ∧ writesWithin wMd.S1 limO = true ∧ writesWithin wMd.S2 limO = true ∧
    writesWithin wMd.S3 limO = true ∧ writesWithin wMd.S4 limO = true ∧ writesWithin wMd.S5 limO = true := by
  decide +kernel

/-- The merge from the start's output: the right run's entry (region 2) when its key is below the
scratch's, else the scratch's (region 3). -/
theorem wMu_out : OutFrom 2 wMu.S0 = true ∧ OutFrom 2 wMu.S1 = true ∧ OutFrom 2 wMu.S2 = true ∧
    OutFrom 3 wMu.S3 = true ∧ OutFrom 3 wMu.S4 = true ∧ OutFrom 3 wMu.S5 = true ∧
    writesWithin wMu.S0 limO = true ∧ writesWithin wMu.S1 limO = true ∧ writesWithin wMu.S2 limO = true ∧
    writesWithin wMu.S3 limO = true ∧ writesWithin wMu.S4 limO = true ∧ writesWithin wMu.S5 limO = true := by
  decide +kernel

/-- The last `memcpy`'s arguments after the merge from the end: the scratch's rest to the left run's
rest's end. -/
def MdCall (Sy : SState) : Bool :=
  Sy.reg .rsp == some (.ptr 0 0) && Sy.reg .rdi == some mdR12 && Sy.reg .rsi == some (.var 3) &&
    Sy.reg .rdx == some (.bin .sub .W64 mdRbp (.var 3))

/-- The last `memcpy`'s arguments after the merge from the start: the scratch's rest to the output. -/
def MuCall (Sy : SState) : Bool :=
  Sy.reg .rsp == some (.ptr 0 0) && Sy.reg .rdi == some (add64 (.lit 32) (.var 65)) &&
    Sy.reg .rsi == some muRsi && Sy.reg .rdx == some (.bin .sub .W64 (.var 66) muRsi)

theorem wMd_call : MdCall wMd.S0 = true ∧ MdCall wMd.S2 = true ∧ MdCall wMd.S3 = true ∧
    MdCall wMd.S5 = true := by
  decide +kernel

theorem wMu_call : MuCall wMu.S0 = true ∧ MuCall wMu.S2 = true ∧ MuCall wMu.S3 = true ∧
    MuCall wMu.S5 = true := by
  decide +kernel

/-- The depth keeps the run stack. -/
theorem wDp_stack : StackKept wDp.S0 = true ∧ StackKept wDp.S1 = true := by
  decide +kernel


end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort
