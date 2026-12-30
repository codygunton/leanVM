module

public import ProverX64V3Clmul.Execute.ExecOnce.CallerAt
public import ProverX64V3Clmul.Execute.ExecOnce.KeptAt
public import ProverAsm.Contract.Prove.Handoff.ExecutionOnPath
import ProverAsm.Heavy

/-!
# What the next stage of Prove gets: the state after the drop of the trace (x86-64)

**`AtCommit`** is all that is proved of the state at 2658 of `prove_execution`, for one runtime, one pool, one set of scratches and one witness: the packet, the state that the process keeps, the
caller's own blocks, the image, the whole `Witness` and the program's tables. **`DropDone.atCommit`** gives it at the end of the trace's drop, from what the run has at `cpu::prove`'s entry and at 118.

It says nothing of the run after 2658. `Handover` gives the preconditions of the commitment from it.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End (HeapBlock)

@[expose] public section

/-- **The state `st` at 2658**, after the build from `m` (118) with the window `cut` (1856) and the drop of the trace. The runtime is at `σ`; `T`, `pool`, `wp`, `sc`: the pool of `T` threads and its
scratches; `w`: the witness. `b`: the call of Prove. `H`: the memory that the calls of Prove share. `S`, `k`: `prove_execution`'s stack and code. `hold`: the blocks that the frame holds. -/
structure AtCommit [Host] (b : ProverX64V3Clmul.Shim.Ctx) (H : BitVec 64 → Prop) (S k : Nat) (tb : BitVec 64) (off : Nat) (x : ProverAsm.Statement.Input) (pi : BitVec 64)
    (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m cut : MachineData) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches)
    (w : ProverAsm.Model.Witness.Columns.StackWitness) (st : MachineState) : Prop where
  /-- The state is at 2658. -/
  pc : st.pc = Host.addrOf (k + 2658)
  /-- `w` is the witness that the model builds from the build's arguments. -/
  built : ∃ chunk, 0 < chunk ∧ ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w
  /-- The packet: the committed stack, the layout, and the pool, which is ready and in its place. The trace's blocks are handed back, so the list of freed blocks is empty. -/
  packet : PacketAt b.rt S σ tb off x pi a hold [] m cut T pool wp sc w st.data
  /-- The state that a later call of Prove needs. -/
  kept : ∃ t, KeptState σ tb off (WarmMem σ T pool wp sc (tb + addrOf workerIdDtpoffLabel) st.data.dmem) t st.data
  /-- The ready state, with the pool set up, for the memory that the process keeps. -/
  ready : ReadyOff σ tb (tb + addrOf workerIdDtpoffLabel) off (WarmMem σ T pool wp sc (tb + addrOf workerIdDtpoffLabel) st.data.dmem) st.data
  /-- The image: its bytes, off the runtime, the heap, the callees' stack and the frame. -/
  image : WideImage S σ tb off st.data
  /-- The caller's own heap blocks are live, and have their bytes but for the output's. -/
  caller : CallerKept b H σ st.data
  /-- The whole `Witness` in the frame, and its buffers share no byte. -/
  witness : WitnessKept a w st.data
  /-- The program's tables of powers, and `TABLES` built. -/
  powers : ProgramPowersAt σ st.data.dmem ∧ TablesBuilt st.data.dmem

end

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {H H' M : BitVec 64 → Prop} {σ σ1 : RtState} {m m1 cut : MachineData} {tb : BitVec 64} {off S k : Nat} {t : Option ProverX64V3Clmul.Hints.GPowHdr}
  {a : BuildArgs} {x : ProverAsm.Statement.Input} {pi : BitVec 64} {hold : List (BitVec 64 × Nat)} {Z R : BitVec 64 → Prop} {buf : BitVec 64} {n unit cap : Nat} {e f : MachineState}

/-- **`AtCommit` for the names of a packet at 2658.** `W`, `hp`, `K`, `hf`, `Y`: what stands with the packet `P` at the end of the drop. `hl`, `hI`, `E`: `cpu::prove`'s entry `m`: the executor's image, Prove's image, the caller's blocks. `hr`, `hb`, `hc`, `I`: the build's start `m1`,
in the run from `m`. -/
theorem AtCommit.of_packet {σd : RtState} {T chunk : Nat} {pool wp : BitVec 64} {sc : Scratches} {w : ProverAsm.Model.Witness.Columns.StackWitness} (h0 : 0 < chunk)
    (hw : ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w) (pc : f.pc = Host.addrOf (k + 2658)) (P : PacketAt b.rt S σd tb off x pi a hold [] m1 cut T pool wp sc w f.data)
    (W : WitnessKept a w f.data) (hp : ProgramPowersAt σd f.data.dmem ∧ TablesBuilt f.data.dmem) (K : RetainedAt σ1 M m1 σd tb off T pool wp sc f.data)
    (hf : ∀ q, FixedByte q → f.data.dmem.get? q = m1.dmem.get? q) (Y : StaysAt S σ1 M tb (buildFreed a m1) m1 σd T pool wp sc f.data) (hl : ExecLoaded Z σ m tb off)
    (hI : CallImage proveImageAll σ tb off n unit R buf cap m) (E : EntryBlocks b H H' σ m) (hr : ReadyFrom Z σ m σ1 tb off M m1) (hb : BuildFrom Z σ m S σ1 tb M t a m1)
    (hc : BlocksFrom (OwnBlocks σ H') m σ1 M a m1) (I : WideImage S σ1 tb off m1) : AtCommit b H S k tb off x pi hold a m1 cut σd T pool wp sc w f := by
  obtain ⟨-, -, -, -, htb, hoff, -, hP, hpl, -⟩ := id P
  have hrsp : rspOf f.data = rspOf m1 := P.1
  exact {
    pc := pc
    built := ⟨chunk, h0, hw⟩
    packet := P
    kept := KeptState.at_cut hl hI hr hb I K Y hf htb hoff hP hpl
    ready := K.ready.toReadyOff
    image := {
      link := I.link
      file := I.file.of_same fun r h q hq ↦ hf q ⟨r, h, hq⟩
      loader := I.loader.of_same fun r h q hq ↦ hf q ⟨r, h, hq⟩
      image := K.ready.image
      imageOffFrame := by rw [hrsp]; exact I.imageOffFrame }
    caller := EntryBlocks.kept E hc Y
    witness := W
    powers := hp }

/-- **`AtCommit` at the end of the trace's drop.** `hl`, `hI`, `E`: `cpu::prove`'s entry `m`: the executor's image, Prove's image, the caller's blocks. `hr`, `hb`, `hc`, `I`: the build's start `m1`,
in the run from `m`. -/
theorem _root_.ProverAsm.Contract.Prove.Handoff.DropDone.atCommit (h : DropDone b.rt S k σ1 M tb off x pi hold a m1 cut e f) (hl : ExecLoaded Z σ m tb off)
    (hI : CallImage proveImageAll σ tb off n unit R buf cap m) (E : EntryBlocks b H H' σ m) (hr : ReadyFrom Z σ m σ1 tb off M m1) (hb : BuildFrom Z σ m S σ1 tb M t a m1)
    (hc : BlocksFrom (OwnBlocks σ H') m σ1 M a m1) (I : WideImage S σ1 tb off m1) : ∃ σd T pool wp sc w, AtCommit b H S k tb off x pi hold a m1 cut σd T pool wp sc w f := by
  obtain ⟨_, T, pool, wp, sc, chunk, w, h0, hw, -, -, -, -, pc, σd, -, P, W, hp, -, -, -, -, K, hf, Y⟩ := h
  exact ⟨σd, T, pool, wp, sc, w, .of_packet h0 hw pc P W hp K hf Y hl hI E hr hb hc I⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.AtCommit.of_packet
#guard_axioms ProverAsm.Contract.Prove.Handoff.DropDone.atCommit
