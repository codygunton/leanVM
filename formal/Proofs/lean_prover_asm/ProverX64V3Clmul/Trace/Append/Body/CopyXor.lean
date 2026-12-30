module

public import ProverX64V3Clmul.Trace.Append.Body.Copy
public import ProverX64V3Clmul.Trace.Append.Body.ResizeSeg
public meta import ProverX64V3Clmul.Trace.Append.Body.ResizeSeg
public meta import ProverX64V3Clmul.Trace.Append.States
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# The `XOR` table's copy's walks (x86-64)

`xor_copyOk`: the `XOR` table's copy, directives 47 to 195 of `xorRsz`, has the `SET` table's walks at its own directives, so
`copy_spec` holds of it. It ends at the job, `.LBB507_40` (directive 195), from which the code stores the job's words in the frame
and calls `__tls_get_addr`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Execute.RowSetAppend

/-- The copy's cuts in `xorRsz`, as `CopyCuts.cuts xorCuts`. -/
@[expose] public def cutsXC : List Nat := [105, 144, 154, 167, 182, 195]

/-- The `XOR` table's copy's directives. -/
@[expose] public def xorCuts : CopyCuts := ⟨47, 50, 105, 144, 154, 167, 182, 195⟩

set_option Elab.async false

sym_walk xcDstW := run xorTab.seg (jumpTable xorTab.seg) cutsXC 47 dstS
sym_walk xcRetW := run xorTab.seg (jumpTable xorTab.seg) cutsXC 50 frS
sym_walk xcV16W := run xorTab.seg (jumpTable xorTab.seg) cutsXC 105 v16S
sym_walk xcV4W := run xorTab.seg (jumpTable xorTab.seg) cutsXC 144 v4S
sym_walk xcRemW := run xorTab.seg (jumpTable xorTab.seg) cutsXC 154 frS
sym_walk xcS1W := run xorTab.seg (jumpTable xorTab.seg) cutsXC 167 s1S
sym_walk xcS4W := run xorTab.seg (jumpTable xorTab.seg) cutsXC 182 s4S
sym_walk xcFailW := run xorTab.fail2 (jumpTable xorTab.fail2) [] 0 frS

public section

/-- **The `XOR` table's copy's walks.** -/
theorem xor_copyOk : CopyOk xorTab xorCuts where
  dst := xcDstW.trans rfl
  dstPost := xcRetW.trans rfl
  v16 := xcV16W.trans rfl
  v4 := xcV4W.trans rfl
  rem := xcRemW.trans rfl
  s1 := xcS1W.trans rfl
  s4 := xcS4W.trans rfl
  fail2 := xcFailW.trans rfl
  lFail2 := rfl

/-- The job's label. -/
theorem xorJob_label : xorTab.seg[xorCuts.job]? = some (.label ".LRowSetAppend_40") := rfl

end

end ProverX64V3Clmul.Trace.Append.Body
