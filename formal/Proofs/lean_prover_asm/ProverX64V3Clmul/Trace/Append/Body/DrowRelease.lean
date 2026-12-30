module

public import ProverX64V3Clmul.Trace.Append.Body.DrowWait
public import ProverAsm.Heavy
public import Elf.X64.Sym.Cfg.Acc

/-!
# From a `.drow` table's wait to the dispatch lock's release (x86-64)

From the wait's `out` (`drow_quiet`'s `out`), with R13 the `Pool` `p`, RSP the frame `F`, RBP `0` and the guard's word at `F
+ 24` the dispatch lock's address `p + 536` (`DOut`): the result mutex taken, `GLOBAL_PANIC_COUNT` tested, the mutex's poison
byte, the payload taken and `p + 552 := 0`, the mutex released, the dispatch lock released through the guard, and no payload:
the dispatch's end (`D.lEnd`). With the tested bytes known (`XVals`) every side exit's test fails (`drow_relSel`); the side
exits (the mutex contended or poisoned, a panicking thread, a waiter, a payload) are not claimed. The walk is
`DrowPool.Ok.wRel`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

section
variable [Host] {D : DrowTab} {P : DrowPool D}

/-- **At the wait's `out`** (`XOut` for a `.drow` table). -/
structure DOut {D : DrowTab} (P : DrowPool D) (k : Nat) (p F : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + P.oRel)
  rsp : reg st.data .rsp = F
  r13 : reg st.data .r13 = p
  rbp : reg st.data .rbp = 0
  df : st.data.df = false
  frameM : Mapped st.data.dmem (slot F 24) 8
  frameNw : NoWrap (slot F 24) 8
  gpcM : Mapped st.data.dmem (addrOf globalPanicCountLabel) 8
  gpcNw : NoWrap (addrOf globalPanicCountLabel) 8
  poolM : Mapped st.data.dmem (p + BitVec.ofNat 64 536) 32
  poolNw : NoWrap (p + BitVec.ofNat 64 536) 32
  apF : Apart (p + BitVec.ofNat 64 536) 32 (slot F 24) 8
  apG : Apart (p + BitVec.ofNat 64 536) 32 (addrOf globalPanicCountLabel) 8
  guard : WordAt st.data.dmem (slot F 24) 8 (p + BitVec.ofNat 64 536).toNat

end

end

public section

section
variable [Host] {D : DrowTab} {P : DrowPool D} {k : Nat} {p F : BitVec 64}

/-- **A table's release with the bytes it tests known** (`XVals`, `xrel_sel` for the table): the dispatch lock `1`, the
result mutex and its poison byte `0`, no payload, `GLOBAL_PANIC_COUNT` `0`. Every side exit's test fails, so the release ends
at the dispatch's end (`D.lEnd`) with its writes. -/
theorem drow_relSel (hX : P.Ok) (hp : Placed code k) {st : MachineState} (h : DOut P k p F st) (hv : XVals p st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Kraken.label! D.lEnd ∧ XRelW p F st.data.dmem st'.data) st := by
  have w1 := hX.wRel
  rw [wMRel, Option.map_some] at w1
  refine rel_run (hX.inRel.placed hp) w1 (fun lf hlf ↦ ?_)
    ⟨h.frameM, h.frameNw, h.gpcM, h.gpcNw, h.poolM, h.poolNw, h.apF, h.apG⟩ h.df hv h.pc
    (relHeld_match h.rsp h.r13 h.rbp h.guard rfl)
  obtain ⟨lf, hlf', rfl⟩ := List.mem_map.mp hlf
  have hc := mrel_check wMRel lf hlf'
  refine ⟨?_, hc.2.imp_left fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩⟩
  · have := hc.1
    show match stopRelabel P.f lf.stop with | .out _ | .at _ => True | _ => False
    cases hs : lf.stop <;> rw [hs] at this <;> trivial
  · show stopRelabel P.f lf.stop = _
    rw [h1, stopRelabel, hX.fEnd]

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.drow_relSel
