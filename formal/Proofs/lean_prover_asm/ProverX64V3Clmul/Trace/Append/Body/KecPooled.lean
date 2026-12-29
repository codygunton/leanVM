module

public import ProverX64V3Clmul.Trace.Append.Body.KecPool
public import ProverX64V3Clmul.Trace.Append.Body.XSiteRel

/-!
# The `KECCAK` table's pooled dispatch, but for its job (x86-64)

- `kec_open`: from `POOL`'s test (block 701) to the opening store.
- `kec_opening`: there, `Opening` for the pool's contract, at the view of `drain`'s call.
- `kec_release`: from the dispatch's result at the wait's end to `.LRowSetAppend_634` (block 773, the fix-up's start), with the
  release's writes (`XRelL .r12`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat} {σ : RtState}
  {l : Nat → BitVec 64 × Nat} {st o : MachineState} {mL : MachineData} {n : Nat}

/-- **From the `KECCAK` table's `POOL` test to its opening store** (x86-64): with `PoolWayFreeNew` at `st`, two threads or more and the
task count `n` at `F + 128`. No other end. -/
theorem kec_open (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (wf : PoolWayFreeNew rt C m σ l st.data.dmem) (hown : ∀ q, low C.F S q → ¬ σ.own q)
    (hn : WordAt st.data.dmem (slot C.F 128) 8 n) (hpc : st.pc = Host.addrOf (K0 + b701Offset)) (hsp : reg st.data .rsp = C.F)
    (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (fun o ↦ ∃ mL, kecSite.At K0 rt S C m σ l st mL n o) st :=
  PSite.open_run kecSite_ok kecSite_code hcode h hT wf (fun h8 ↦ absurd h8 List.not_mem_nil) hown hn hpc hsp hdf

/-- **The `KECCAK` table's `Opening`** at the contract's view of `drain`'s call, whose wait ends at `.LRowSetAppend_592` (block 713). -/
theorem kec_opening (h : AppendCallSite rt S Sw Sd C m) (hcode : Placed code K0) (hbud : rt.budget ≤ Sd + drainFrame)
    (ho : kecSite.At K0 rt S C m σ l st mL n o) (hroom : CounterRoom C.T n 0) :
    Opening rt S Sd C .kec (slot C.F 96) n m σ l o (kecSite.view K0 C Sd o.data)
      (kecSite.waitCtx C.p (kecSite.view K0 C Sd o.data)).Slot (fun _ ↦ False) (Host.addrOf (K0 + b708Offset + 18))
      (fun st ↦ ∃ r, Open.Pos ((kecSite.ctx C Sd o.data).seen kecSite.fin (Host.addrOf (K0 + kcert.call + 1)) o.data) kecSite.fin code
        K0 kecSite.head 60 r st)
      (Quiet.Inv (kecSite.waitCtx C.p (kecSite.view K0 C Sd o.data)) (K0 + b708Offset) kecSite.waitTable) (fun _ ↦ False) :=
  PSite.At.opening kecSite_ok h hcode hbud ho hroom

/-- **The `KECCAK` table's release** (x86-64): from the wait's end with the bytes it tests known (`XVals`), to `.LRowSetAppend_634`
with its writes. -/
theorem kec_relSel (hcode : Placed code K0) {p F : BitVec 64} (ho : kecSite.Out K0 p F st) (hv : XVals p st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! ".LRowSetAppend_634" ∧ XRelL .r12 p F st.data.dmem st'.data) st := by
  obtain ⟨lv, hw, hc⟩ := kecRelCode
  have hrbx : reg st.data .rbx = p + BitVec.ofNat 64 536 := ho.fr
  refine rel_run (krelSeg_at.placed hcode) hw hc ho.mem ho.df hv
    (ho.pc.trans (congrArg Host.addrOf (by rw [Nat.add_assoc, kec_out]))) ?_
  refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
  · exact ho.rsp.trans (slot_back F 88).symm
  · exact (ho.pr : reg st.data .r12 = p).trans (pool_back p).symm
  · exact hrbx.trans (add_ofInt_zero _).symm

/-- **From the dispatch's result to the fix-up** (x86-64): the opening `o`, and a state `st` at the wait's end with what the pool's
contract returns for the view of `drain`'s call (`ClaimRunIn.dispatch`'s shape). The code is at `.LRowSetAppend_634` with the
release's writes. -/
theorem kec_release (h : AppendCallSite rt S Sw Sd C m) (hcode : Placed code K0) {st0 : MachineState}
    (ho : kecSite.At K0 rt S C m σ l st0 mL n o)
    {job : Job} {lines : Nat → BitVec 64 × Nat} {σ1 : RtState} {priv : BitVec 64 → Prop} {out : Int64}
    {J₀ I stop : MachineState → Prop} {eff : Claim → DataMem → DataMem} {W R : Claim → BitVec 64 → Prop} {Jb : BitVec 64 → Prop}
    (hA : DispatchAt rt Sd C.T C.tbs C.off job C.cell σ1 lines C.wp o (kecSite.view K0 C Sd o.data)
      (kecSite.waitCtx C.p (kecSite.view K0 C Sd o.data)).Slot priv out J₀ I stop)
    (hc : Confined eff W R C.cell)
    (hJ : ∀ stk mem, JobOk (dispOf rt Sd C.T C.tbs C.off job C.cell σ1 lines 0 (kecSite.view K0 C Sd o.data)
      (kecSite.waitCtx C.p (kecSite.view K0 C Sd o.data)).Slot priv stop stk mem) Jb R W)
    (hpc : st.pc = Host.addrOf (K0 + b708Offset + 18))
    (hI : Quiet.Inv (kecSite.waitCtx C.p (kecSite.view K0 C Sd o.data)) (K0 + b708Offset) kecSite.waitTable st)
    (hE : ∃ σ' lines', DrainEnd Sd C.T job 0 eff (LateFree σ1 C.wp C.T C.tbs) rt σ1 C.tbs C.off lines (kecSite.view K0 C Sd o.data)
      { kecSite.view K0 C Sd o.data with dmem := st.data.dmem } σ' lines') :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Kraken.label! ".LRowSetAppend_634" ∧ XRelL .r12 C.p C.F st.data.dmem st'.data) st := by
  obtain ⟨-, -, -, hrsp, hrdi, hpr, hfr, -, -⟩ := ho.entry (Sd := Sd) kecSite_ok
  obtain ⟨hout, hv⟩ := PSite.dispatch_out kecSite_ok h ho.two hcode hrsp hrdi hpr hfr (ho.view_guard (Sd := Sd) kecSite_ok h)
    (ho.vals (Sd := Sd) kecSite_ok h) hA hc hJ hpc hI hE
  exact kec_relSel hcode hout hv

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.kec_open
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.kec_opening
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.kec_relSel
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.kec_release
