import ProverAsm.Wave0.Cert.Final

/-!
# Negative controls: the evaluations that the certificates rest on refuse changed inputs

Function 102 (29 directives at `0x11ac0`), one relocation chunk, the label table, the scan and the call. The first line of
each group is the unchanged input.
-/

namespace Wave0.Cert

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge Wave0.Host

noncomputable section

noncomputable def nLen : Nat := sz102.sum
/-- The function's bytes, the byte `k` changed. -/
noncomputable def nRd (a k : Nat) : Rd := rdOf nLen fun i =>
  bif Nat.blt i nLen then some (bif Nat.beq i k then imgByte imgTree (a + i) ^^^ 1 else imgByte imgTree (a + i)) else none
noncomputable def nOk (r : Rd) (va : Nat) (refs : KTree) (o : Nat) (szs : List Nat) (ls : List (Nat × Nat)) : Bool :=
  pieceG r (fun off => win imgTree (72384 + off) 12) va (ovL refs fun _ => none) (ovA refs fun _ => false)
    (ovX refs fun _ => none) ProverX64V3Clmul.Execute.ExecuteCellGrowOne.code 0 29 0 o szs ls

#kernel_true neg_fn_ok : nOk (win imgTree 72384 nLen) 72384 FnG.refs_102 nLen sz102 FnG.l_102_0
#kernel_true neg_fn_byte0 : !nOk (nRd 72384 0) 72384 FnG.refs_102 nLen sz102 FnG.l_102_0
#kernel_true neg_fn_byte40 : !nOk (nRd 72384 40) 72384 FnG.refs_102 nLen sz102 FnG.l_102_0
#kernel_true neg_fn_addr : !nOk (win imgTree 72384 nLen) 72400 FnG.refs_102 nLen sz102 FnG.l_102_0
#kernel_true neg_fn_refs : !nOk (win imgTree 72384 nLen) 72384 .tip nLen sz102 FnG.l_102_0
#kernel_true neg_fn_size : !nOk (win imgTree 72384 nLen) 72384 FnG.refs_102 nLen (sz102.map (· + 1)) FnG.l_102_0
#kernel_true neg_fn_label : !nOk (win imgTree 72384 nLen) 72384 FnG.refs_102 nLen sz102 []
#kernel_true neg_link : !linkOk .tip ext0 ph0 imgSize B0 72384 nLen sz102 FnG.refs_102
#kernel_true neg_rel : !relChunk relTabs.1 1 50 rl0_0
#kernel_true neg_table : !tableLen labels0 1 24006 restK
#kernel_true neg_scan : !scanOk 4096 32768 [] [unwStub]
#kernel_true neg_call : !callT imgTree 0x18908 0x1b9c0 && !callT imgTree 0x188fb 0x1c110 && !callT imgTree 0x18907 0x1c110
#kernel_true neg_entry : !(lkT labels0 Entry.prove.label == some 0x1b9c0)

end

end Wave0.Cert
