module

public import ProverX64V3Clmul.Trace.Append.InlineD
public import ProverX64V3Clmul.Trace.Append.XorDispatch

/-!
# The `XOR` dispatch's inline path, from `xor_dispatch`

`xor_dispatch`'s inline case (`XEnd`'s second disjunct) gives `PInline .xor` after
`__tls_get_addr`'s call with the job's invariant (`AppendInv`) for its layout `tblLayout`;
`xor_inline` runs `drow_inline` from there, to `.LBB507_95`, where the `drain` path's join ends too.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

section
variable [Host]

/-- **The `XOR` dispatch's inline path**: from `xor_dispatch`'s inline case (`PInline .xor` with the
job's invariant for `tblLayout`), with the tasks' ranges consecutive and the rows apart, the frame
data memory, 16-aligned, its spill bytes none of the job's bytes, and the pool `PoolAt` with its bytes, the
workers' array and the statics in no row and off the frame, the machine reaches `.LBB507_95` with
the table's rows written (`AppendBytes`, outside the spill slot at `F + 32`), memory kept and the pool
between two dispatches (`drow_inline`). -/
theorem xor_inline {K0 : Nat} (hcode : Placed code K0) {F it : BitVec 64} {Q : Parts} {start : Nat}
    {tp dp : BitVec 64} {cp : Nat → BitVec 64} {src : Nat → Nat → BitVec 64}
    {bytes : Nat → Nat → UInt8} {T : Nat} {d2 : DataMem} {p wp cell : BitVec 64}
    (hr : RowsApart .drow cp (Q.tpos start (Q.idx Q.P 0)) cell) {st : MachineState}
    (h : PInline .xor F it (Q.idx Q.P 0) (chunksOf (start + Q.rowsBefore Q.P 0)) dp T d2 st)
    (hinv : AppendInv Tbl.xor.kind
      (tblLayout F Q start tp dp (chunksOf (start + Q.rowsBefore Q.P 0)) cp src bytes) st.data.dmem)
    (hfm : Mapped st.data.dmem (F - 8#64) 176) (hfnw : NoWrap (F - 8#64) 176) (hal : F.toNat % 16 = 0)
    (hsp : ∀ q, InRange (slot F 32) 24 q →
      ¬ (tblLayout F Q start tp dp (chunksOf (start + Q.rowsBefore Q.P 0)) cp src bytes).J .drow q)
    (hpool : PoolAt p wp T st.data.dmem)
    (hpr : ∀ q, (InRange p poolBytes q ∨ InRange wp (workerBytes * T) q ∨ Statics q) →
      OffRows .drow (tblLayout F Q start tp dp (chunksOf (start + Q.rowsBefore Q.P 0)) cp src bytes) q ∧
        ¬ InRange (F - 8#64) 176 q) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! Tbl.xor.lEndD ∧
      reg st'.data .rsp = F ∧ st'.data.df = false ∧
      AppendBytes .drow cp bytes (Q.tpos start) (Q.idx Q.P 0) (InRange (slot F 32) 16) st.data.dmem
        st'.data.dmem ∧
      Kept st.data.dmem st'.data.dmem ∧ PoolAt p wp T st'.data.dmem) st :=
  drow_inline .xor (.inl rfl) hcode (Q.tpos_consecutive start) hr rfl rfl h hinv hfm hfnw hal hsp
    hpool hpr

end

end

end ProverX64V3Clmul.Trace.Append
