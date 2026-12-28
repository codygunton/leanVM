module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceCalls
public import ProverX64V3Clmul.Execute.ExecOnce.PoolFrom
public import ProverX64V3Clmul.Execute.ExecOnce.CallOpen
import ProverAsm.Heavy

/-!
# The interpreter's precondition at the real runtime (x86-64)

`AtCalls` says the callee's precondition for each real runtime behind the walk's. Here the walk's runtime owns the
shared memory of `execute_once`'s entry (`topoVocab`), so there is one: `TABLE` and the pool's environment are read out
of it.

- `topo_table`: `bounded_dlog`'s `TABLE` in the shared memory;
- `calls_real`: `SegRunPre` or `WalkMemPre` at the real runtime, with the shared memory that it has there.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Execute
open ProverAsm.Model.End (HeapBlock)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt TableMem)
open LeanVM.Parameters (E)

@[expose] public section

/-- **At the interpreter's call, the callee's precondition at the real runtime** `rt`, in the state `r`: the frame's
budget split, the pool's environment `topoEnv W` with `T` threads. -/
def RealCall [Host] (k : Nat) (c : Call) (cp : Compiled) (wit : List (String × List (List E))) (wb : List Region)
    (pr : LeanVM.Semantics.LeanIsaProgram) (v0 v1 : E) (rt : Runtime) (S T : Nat) (W : BitVec 64 → Prop) (seg : Bool)
    (r : RtState) (t : Option GPowHdr) (st : MachineState) : Prop :=
  ∃ (d0 : MachineData) (pb bl : List Region), SegIn c d0 st.data ∧ (∀ b ∈ pb, b ∈ r.live ∧ b ∉ bl) ∧
    if seg then
      (st.pc = Kraken.label! segRunLabel ∧ retOf st.data = Host.addrOf (k + 1230)) ∧
        SegRunPre (fixedKit (eoReadsOf c wb pb) rowsHeld) (topoEnv W) rt S r (planNew cp wit).1 pr T
          (seedState cp wit c.mf v0 v1) [] bl t st.data
    else
      (st.pc = Kraken.label! ExecuteMem.entryLabel ∧ retOf st.data = Host.addrOf (k + 1250)) ∧
        reg st.data .r9 = c.fr.base + 88#64 ∧
        WalkMemPre (fixedKit (eoReadsOf c wb pb) rowsHeld) rt (S + 2448) r (planNew cp wit).1 pr
          (seedState cp wit c.mf v0 v1) [] .never bl t st.data

end

public section

variable [Host] {tb cell : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} {w0 w : DataMem}
  {σ r : RtState} {m m2 : MachineData} {H Hq X W : BitVec 64 → Prop} {F0 : HeapBlock → Prop} {rt : Runtime}

/-- **`TABLE` is in the shared memory.** -/
theorem topo_table {h0 : HistPre ((readyVocab tb cell off σs ms).tabled w0).whole σ H m F0} {d : DataMem}
    (h : (topoVocab ((readyVocab tb cell off σs ms).tabled w0) σ H m F0 h0 X w).Sh.At r d Hq) :
    ∃ t, DlogTableAt r d t ∧ ∀ q, TableMem t q → Hq q := by
  obtain ⟨⟨H1, h1, -, -, h4⟩, -, -⟩ := h
  obtain ⟨⟨Ha, Hb, -, ⟨t, ht, hHb, -⟩, -, hH⟩, -⟩ := h1
  exact ⟨t, ht, fun q hq ↦ h4.held_mono (d := { m with dmem := d }) (.inl ((hH q).mpr (.inr ((hHb q).mpr hq))))⟩

/-- **The callee's precondition at the real runtime**, and the shared memory there. `hro`: the pool's dispatches write
none of the read-only regions. -/
theorem calls_real {h0 : HistPre ((readyVocab tb cell off σs ms).tabled w0).whole σ H m F0} {S T k : Nat}
    {program : ProverAsm.Model.Shim.Program} {cp : Compiled} {wit : List (String × List (List E))} {wb : List Region}
    {pr : LeanVM.Semantics.LeanIsaProgram} {v0 v1 : E} {seg : Bool} {st : MachineState} (hT : TopologyAt T w)
    (hro : ∀ p, InRegions segRunImageRegions p → ¬ W p ∧ ¬ InRange (addrOf topologyLabel) topoBytes p)
    (h : AtCalls k (onceCall (topoVocab ((readyVocab tb cell off σs ms).tabled w0) σ H m F0 h0 X w) rt (S + segRunFrame)
      σ (HeldMem σ H) program m2) cp wit wb pr v0 v1 seg st) :
    ∃ r t Hq, (topoVocab ((readyVocab tb cell off σs ms).tabled w0) σ H m F0 h0 X w).Sh.At r st.data.dmem Hq ∧
      RealCall k (onceCall (topoVocab ((readyVocab tb cell off σs ms).tabled w0) σ H m F0 h0 X w) rt (S + segRunFrame)
        σ (HeldMem σ H) program m2) cp wit wb pr v0 v1 rt S T W seg r t st := by
  obtain ⟨d0, pb, σ', bl, a1, a2, a3, a5, a4⟩ := h
  obtain ⟨r, Hq, t, b1, b2, b3⟩ := rtOpen_call a2 fun _ _ hh ↦ topo_table hh
  have hp : PoolIn (topoEnv W) r (S + segRunFrame) T bl st.data := poolIn_of b2 hT b3 a3 hro
  refine ⟨r, t, Hq, b2, d0, pb, bl, a1, fun b hb ↦ ⟨b1.real.sub b (a5 b hb).1, (a5 b hb).2⟩, ?_⟩
  cases seg with
  | true => exact ⟨a4.1, a4.2 rfl b1 hp⟩
  | false => exact ⟨a4.1, a4.2.1, a4.2.2 rfl b1 hp⟩

#guard_axioms topo_table
#guard_axioms calls_real

end

end ProverX64V3Clmul.Execute.ExecOnce
