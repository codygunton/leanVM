import ProverX64V3Clmul.Runtime.Witness.Joint.States.KeccakTwo.FromCommitted
import ProverX64V3Clmul.Runtime.Witness.Joint.States.KeccakTwo.Rows
import ProverAsm.Witness.X64.FromCommitted.Placed
import ProverX64V3Clmul.Runtime.Witness.Joint.FixedTogether
import ProverAsm.Model.Orch.Model
import ProverAsm.Commit.X64.Keep.DmemExt
import ProverAsm.Runtime.Bytes
import ProverX64V3Clmul.Shim.ProveJoin.Rows.ToOpening
import ProverAsm.Heavy

/-!
# C9.11: the premises of the rebuild hold together, with two threads, at the call in `prove_execution`

The state is one directive before the callee's entry: `prove_execution` is at its call of `Witness::from_committed` (6326), and the machine takes the step. The host is the model `ColdLib.host2` with the one model library `holeLib`, which is code.
The pool is ready and has a second worker (`T = 2`): the second thread is in the runtime's state.

- **`rebuild_met`**: one call meets all premises of the row: the step from 6326 to the callee's entry, the return address 6327, the column as the window of `q_keccak` in the stack that the caller holds, the result's place in the caller's frame, and all premises
  of the callee's contract on the placed code (`fromCommitted_spec_placed`), with the whole precondition `FromCommittedPre`.
- **`rebuild_runs`**: so from the call the machine comes to 6327 with the callee's postcondition and the caller's RSP, or to a stop.

**Not shown**: that a run of `prove_execution` comes to the state before the call. Nothing here uses where the library's code stands.
-/

namespace ProverAsm.Witness.KeccakTwo

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.LibcWitness XmssAsm.Witness
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.KeccakGkr
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Witness.EntryProve (tbP)
open ProverAsm.Witness.TwoState
open ProverAsm.Witness.Place.All ProverAsm.Witness.PlaceCells ProverAsm.Witness.CallLabels ProverAsm.Witness.ColdLib ProverAsm.Witness.SeqHost
open ProverAsm.Witness.States (holeLib workerStack busCalls_two)
open ProverAsm.Model.KeccakGkr.Stage (toGkrShape)
open ProverX64V3Clmul.Shim.ProveJoin.Rows (execCode fromCommittedCall)
open LeanVM.Protocol.Verifier (qkeccak)

/-! ## The state before the call -/

/-- The word of the return address, as the call writes it. -/
def retEnt (ra : BitVec 64) : ProverAsm.Witness.Commit.Ent := (BitVec.ofNat 64 0x22000008, 8, (List.range 8).map fun i ↦ UInt8.ofNat (ra.toNat / 256 ^ i))

/-- **The call's data**, with the word of the return address. -/
def entR (ra : BitVec 64) : List ProverAsm.Witness.Commit.Ent := entK ++ [retEnt ra]

theorem data_ret (ra : BitVec 64) : Data (entR ra) where
  len e he := by
    rcases List.mem_append.mp he with h | h
    · exact data_keccak.len e h
    · obtain rfl := List.mem_singleton.mp h
      simp [retEnt]
  lay := by
    show Commit.LayOk [(BitVec.ofNat 64 0x20002000, 88), (BitVec.ofNat 64 0x20003000, 40), (BitVec.ofNat 64 0x20004000, 96), (BitVec.ofNat 64 0x20005000, 216), (BitVec.ofNat 64 0x20006000, 38400),
      (BitVec.ofNat 64 0x20010000, 98304), (BitVec.ofNat 64 0x20040000, 262144), (BitVec.ofNat 64 0x20090000, 288), (BitVec.ofNat 64 0x21000000, 2560000), (BitVec.ofNat 64 0x22000008, 8)]
    decide
  area e he := by
    rcases List.mem_append.mp he with h | h
    · exact data_keccak.area e h
    · obtain rfl := List.mem_singleton.mp h
      show 0x20000000 ≤ (BitVec.ofNat 64 0x22000008).toNat ∧ (BitVec.ofNat 64 0x22000008).toNat + 8 ≤ 0x28000000
      decide

section
variable [Host] [LibcWitness.Two.End] {G C : Label → Nat} {ra : BitVec 64}

/-- **The registers and the memory before the call**: RSP is the caller's. The word below it, where the call writes the return address, has this address already, as a call before would leave it. -/
def mCall (G C : Label → Nat) (ra : BitVec 64) : MachineData where
  regs := { rsp := 0x22000010, rdi := 0x220001F0, rsi := 9, rdx := 12, rcx := 1, r8 := 0x20040000, r9 := 0x8000 }
  dmem := dT G C (entR ra)
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem col_ret : HoldsAt (dT G C (entR ra)) (BitVec.ofNat 64 0x20040000) (colV.toList.flatMap K.toBytes) :=
  dT_holds (data_ret ra) (BitVec.ofNat 64 0x20040000, 262144, colV.toList.flatMap K.toBytes) (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))

/-- The call's write changes no byte. -/
theorem put_ret : put (dT G C (entR ra)) (BitVec.ofNat 64 0x22000008) ra = dT G C (entR ra) := by
  have h : HoldsAt (dT G C (entR ra)) (BitVec.ofNat 64 0x22000008) ((List.range 8).map fun i ↦ UInt8.ofNat (ra.toNat / 256 ^ i)) := dT_holds (data_ret ra) (retEnt ra) (List.mem_append_right _ (.head _))
  refine ProverAsm.Commit.X64.Keep.dmem_ext fun q ↦ ?_
  by_cases hq : InRange (BitVec.ofNat 64 0x22000008) 8 q
  · obtain ⟨i, hi, rfl⟩ : ∃ i < 8, q = BitVec.ofNat 64 0x22000008 + BitVec.ofNat 64 i := ⟨(q - BitVec.ofNat 64 0x22000008).toNat, hq, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
    rw [(put_word _ _ ra).byte hi, h i (by simpa using hi)]
    simp
  · exact ProverAsm.Runtime.LibcWitness.get?_storeInt_out _ (by decide) (Nat.le_of_not_lt hq)

/-- The state at the callee's entry is the one after the push. -/
theorem after_call : ({ mCall G C ra with regs := (mCall G C ra).regs.set64 .rsp (rspOf (mCall G C ra) - 8#64), dmem := put (mCall G C ra).dmem (rspOf (mCall G C ra) - 8#64) ra } : MachineData) = mFc (entR ra) G C := by
  have e : rspOf (mCall G C ra) - 8#64 = BitVec.ofNat 64 0x22000008 := by
    show (0x22000010 : BitVec 64) - 8#64 = _
    decide
  have er : (mCall G C ra).regs.set64 .rsp (BitVec.ofNat 64 0x22000008) = (mFc (entR ra) G C).regs := rfl
  have hp : put (mCall G C ra).dmem (BitVec.ofNat 64 0x22000008) ra = (mFc (entR ra) G C).dmem := put_ret
  rw [e, er, hp]
  rfl

theorem ret_entry : retOf (mFc (entR ra) G C) = Int64.ofBitVec ra := by
  have h := put_word (dT G C (entR ra)) (BitVec.ofNat 64 0x22000008) ra
  rw [put_ret] at h
  exact retOf_word (m := mFc (entR ra) G C) h

end

/-- The directive 6326 is the direct call. -/
theorem call_code : execCode[fromCommittedCall]? = some (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label ProverX64V3Clmul.Shim.ProveJoin.Rows.fromCommittedLabel) .after_current_instruction))))) := by decide +kernel

/-- **The step of a direct call**, as one state. -/
theorem call_state [Host] {k : Nat} {l : Label} {m : MachineData} (hd : Host.prog[k]? = some (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label l) .after_current_instruction)))))) (hm : Mapped m.dmem (rspOf m - 8#64) 8)
    (hw : NoWrap (rspOf m - 8#64) 8) : step1 Host.exe ⟨m, Host.addrOf k⟩
      (· = ⟨{ m with regs := m.regs.set64 .rsp (rspOf m - 8#64), dmem := put m.dmem (rspOf m - 8#64) (Host.addrOf (k + 1)).toBitVec }, Kraken.label! l⟩) :=
  Sym.StepRel.lift (Sym.instr_off hd) (NativeRustcX64.Sym.step1_mono (step1In_fr (LibcWitness.call_step (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) hd hm hw (fun _ _ ↦ trivial) rfl)) fun _ h ↦ h.1.symm)

/-- **The step of the call**, at any directive `i` that calls `from_committed`. -/
theorem call_entry [Host] [LibcWitness.Two.End] {G C : Label → Nat} {cd i : Nat} (hp : Placed execCode cd)
    (hi : execCode[i]? = some (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label ProverX64V3Clmul.Shim.ProveJoin.Rows.fromCommittedLabel) .after_current_instruction)))))) :
    step1 Host.exe ⟨mCall G C (Host.addrOf (cd + i + 1)).toBitVec, Host.addrOf (cd + i)⟩
      (· = ⟨mFc (entR (Host.addrOf (cd + i + 1)).toBitVec) G C, Kraken.label! ProverX64V3Clmul.Shim.ProveJoin.Rows.fromCommittedLabel⟩) := by
  have e : rspOf (mCall G C (Host.addrOf (cd + i + 1)).toBitVec) - 8#64 = BitVec.ofNat 64 0x22000008 := by
    show (0x22000010 : BitVec 64) - 8#64 = _
    decide
  have hm : Mapped (mCall G C (Host.addrOf (cd + i + 1)).toBitVec).dmem (BitVec.ofNat 64 0x22000008) 8 := dT_mapped (A := 0x22000008) (data_ret _) (by decide)
  have h := call_state (m := mCall G C (Host.addrOf (cd + i + 1)).toBitVec) (hp.1.getElem?_of hi rfl) (e ▸ hm) (by rw [e]; unfold NoWrap; decide)
  rw [after_call] at h
  exact h

attribute [local irreducible] fromCommittedCall

/-! ## The row -/

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **All premises of the rebuild at its call**, in `prove_execution`'s code at `cd`: `cpu` is the state at the call and `st` the one a step later. -/
structure RebuildCall [Host] {T : ProverAsm.Model.Orch.Types} (cd k kT kL kB kBL kLin : Nat) (rt : Runtime) (S B : Nat) (cell tb : BitVec 64) (off : Nat) (σ : RtState) (threads : Nat) (pool wp : BitVec 64) (sc : Scratches)
    (l : ProverAsm.Model.Orch.Layout T) (steps : Nat) (stackAddr : BitVec 64) (stack : Array K) (cpu st : MachineState) : Prop where
  caller : Placed execCode cd
  code : Placed ProverX64V3Clmul.KeccakGkr.WitnessFromCommitted.code k
  label : Kraken.label! fromCommittedLabel = Host.addrOf k
  tasks : Placed ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0.code kT
  lanes : Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure12.code kL
  block : Placed ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code kB
  blockLanes : Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure1.code kBL
  linear : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin
  library : LoneLib rt tb ∧ HoleOff rt ∧ DrainSpecMachine rt (B + 1500) cell off
  room : rt.budget ≤ B ∧ Keccak.linearStack ≤ B ∧ B + 2484 ≤ S
  thread : sc.tbs 0 = tb ∧ sc.off = off
  at_ : cpu.pc = Host.addrOf (cd + fromCommittedCall)
  step : step1 Host.exe cpu (· = st)
  entry : st.pc = Host.addrOf k
  ret : retOf st.data = Host.addrOf (cd + fromCommittedCall + 1)
  pushed : rspOf st.data + 8#64 = rspOf cpu.data
  result : reg st.data .rdi = rspOf cpu.data + 480#64
  window : (l.window qkeccak).1 + 2 ^ (l.window qkeccak).2 ≤ stack.size
  offset : (reg cpu.data .rbx).toNat = (l.window qkeccak).1
  held : SliceAt 8 8 (KAt fun _ ↦ True) cpu.data.dmem stackAddr.toNat stack.toList
  column : reg st.data .r8 = stackAddr + BitVec.ofNat 64 (8 * (l.window qkeccak).1)
  pre : FromCommittedPre rt S σ threads pool wp cell sc (toGkrShape (ProverAsm.Model.Orch.shape steps)) steps (stack.extract (l.window qkeccak).1 ((l.window qkeccak).1 + 2 ^ (l.window qkeccak).2)) st.data

/-- **All premises of the rebuild hold together**, with two threads, for the column of one step: the machine takes the step of the call. -/
theorem rebuild_met {T : ProverAsm.Model.Orch.Types} : ∃ (cd k kT kL kB kBL kLin : Nat) (rt : Runtime) (S B : Nat) (cell tb : BitVec 64) (off : Nat) (σ : RtState) (pool wp : BitVec 64) (sc : Scratches) (l : ProverAsm.Model.Orch.Layout T)
    (stackAddr : BitVec 64) (stack : Array K) (cpu st : MachineState), RebuildCall cd k kT kL kB kBL kLin rt S B cell tb off σ 2 pool wp sc l 1 stackAddr stack cpu st ∧ σ.tls 1 ≠ 0 := by
  obtain ⟨_⟩ := WarmProve.end_exists
  have hb := busCalls_two (startOf cellsAt scratchDtpoffLabel)
  obtain ⟨cd, hcd⟩ := placed_at hb.list 9 (b := 1) rfl rfl
  obtain ⟨k, hk⟩ := gkr_placed hb.list 56 rfl
  obtain ⟨kT, hkT⟩ := gkr_placed hb.list 59 rfl
  obtain ⟨kL, hL⟩ := gkr_placed hb.list 2 rfl
  obtain ⟨kB, hB⟩ := gkr_placed hb.list 54 rfl
  obtain ⟨kBL, hBL⟩ := gkr_placed hb.list 1 rfl
  obtain ⟨kLin, hLin⟩ := placed_at hb.list 5 (b := 3) rfl rfl
  have hl : Kraken.label! fromCommittedLabel = Host.addrOf k := hk.label (j := 0) rfl
  have hp := from_committed_at (B := States.libBudget) (S := 0x40000) hostFacts2 ColdFill.threads2 (data_ret (Host.addrOf (cd + fromCommittedCall + 1)).toBitVec) col_ret (by decide)
  have hc : colV.extract 0 (0 + 2 ^ 15) = colV := by
    rw [Nat.zero_add, ← colV_size, Array.extract_size]
  refine ⟨cd, k, kT, kL, kB, kBL, kLin, holeLib, 0x40000, 68548, WarmProve.cellW, tbP, startOf cellsAt scratchDtpoffLabel, sK, LibcWitness.Two.pE, LibcWitness.Two.wE, WarmProve.scW (startOf cellsAt),
    ⟨[], [], [], List.replicate (qkeccak + 1) (some ⟨15, 0⟩), ⟨15, 1⟩, [], []⟩, BitVec.ofNat 64 0x20040000, colV, _, _, {
      caller := hcd
      code := hk
      label := hl
      tasks := hkT
      lanes := hL
      block := hB
      blockLanes := hBL
      linear := hLin
      library := ⟨loneLib_of_contracts hb.contracts.1 hb.df.bcmp, States.holeOff_lib, hb.contracts.2.1 _ (by decide) (by decide)⟩
      room := ⟨by decide, by decide, by decide⟩
      thread := ⟨WarmProve.tb_eq.symm, rfl⟩
      at_ := rfl
      step := call_entry (G := slotOf) (C := startOf cellsAt) hcd call_code
      entry := hl
      ret := ret_entry.trans (Int64.ofBitVec_toBitVec _)
      pushed := by show (0x22000008 : BitVec 64) + 8#64 = 0x22000010; decide
      result := by show (0x220001F0 : BitVec 64) = 0x22000010 + 480#64; decide
      window := by
        show 0 + 2 ^ 15 ≤ colV.size
        rw [colV_size]
        decide
      offset := rfl
      held := column_of col_ret fun _ _ _ ↦ trivial
      column := rfl
      pre := ?_ }, ?_⟩
  · show FromCommittedPre _ _ _ _ _ _ _ _ _ _ (colV.extract 0 (0 + 2 ^ 15)) _
    rw [hc, shapeV]
    exact hp
  · exact (hp.2.2.2.1.2.2.2.1 (Nat.le_refl 2)).2.1 1 (by decide) (by decide)

/-- **The run from the call**: to the caller's next directive, with the callee's postcondition and the caller's RSP, or to a stop. -/
theorem RebuildCall.runs [Host] {T : ProverAsm.Model.Orch.Types} {cd k kT kL kB kBL kLin : Nat} {rt : Runtime} {S B : Nat} {cell tb : BitVec 64} {off : Nat} {σ : RtState} {threads : Nat} {pool wp : BitVec 64} {sc : Scratches}
    {l : ProverAsm.Model.Orch.Layout T} {steps : Nat} {stackAddr : BitVec 64} {stack : Array K} {cpu st : MachineState} (h : RebuildCall cd k kT kL kB kBL kLin rt S B cell tb off σ threads pool wp sc l steps stackAddr stack cpu st) :
    Eventually (step1 Host.exe) (fun e ↦ (e.pc = Host.addrOf (cd + fromCommittedCall + 1) ∧ rspOf e.data = rspOf cpu.data ∧
      FromCommittedPost rt S σ threads pool wp cell sc (toGkrShape (ProverAsm.Model.Orch.shape steps)) steps (stack.extract (l.window qkeccak).1 ((l.window qkeccak).1 + 2 ^ (l.window qkeccak).2)) st.data e.data) ∨ AtStop e) cpu := by
  obtain ⟨m, a⟩ := st
  obtain rfl : a = Host.addrOf k := h.entry
  have H : FromCommittedSpec rt S cell tb off := ProverAsm.Witness.X64.FromCommitted.fromCommitted_spec_placed h.code h.label h.tasks h.lanes h.block h.blockLanes h.linear h.library.1 h.room.1 h.room.2.1 h.room.2.2 h.library.2.2
  refine .step _ _ h.step fun s hs ↦ ?_
  subst hs
  rw [← h.label]
  refine (H σ threads pool wp sc _ steps _ h.thread.1 h.thread.2 m h.pre).mono fun e he ↦ he.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h1.trans h.ret, h2.trans h.pushed, h3⟩) id

/-- **`rebuild_met`'s call runs** to the caller's next directive, or to a stop. -/
theorem rebuild_runs {T : ProverAsm.Model.Orch.Types} : ∃ (cd k kT kL kB kBL kLin : Nat) (rt : Runtime) (S B : Nat) (cell tb : BitVec 64) (off : Nat) (σ : RtState) (pool wp : BitVec 64) (sc : Scratches) (l : ProverAsm.Model.Orch.Layout T)
    (stackAddr : BitVec 64) (stack : Array K) (cpu st : MachineState), RebuildCall cd k kT kL kB kBL kLin rt S B cell tb off σ 2 pool wp sc l 1 stackAddr stack cpu st ∧
      Eventually (step1 Host.exe) (fun e ↦ (e.pc = Host.addrOf (cd + fromCommittedCall + 1) ∧ rspOf e.data = rspOf cpu.data ∧
        FromCommittedPost rt S σ 2 pool wp cell sc (toGkrShape (ProverAsm.Model.Orch.shape 1)) 1 (stack.extract (l.window qkeccak).1 ((l.window qkeccak).1 + 2 ^ (l.window qkeccak).2)) st.data e.data) ∨ AtStop e) cpu := by
  obtain ⟨cd, k, kT, kL, kB, kBL, kLin, rt, S, B, cell, tb, off, σ, pool, wp, sc, l, stackAddr, stack, cpu, st, h, -⟩ := rebuild_met (T := T)
  exact ⟨cd, k, kT, kL, kB, kBL, kLin, rt, S, B, cell, tb, off, σ, pool, wp, sc, l, stackAddr, stack, cpu, st, h, h.runs⟩

end ProverAsm.Witness.KeccakTwo

#guard_axioms ProverAsm.Witness.KeccakTwo.rebuild_met
#guard_axioms ProverAsm.Witness.KeccakTwo.rebuild_runs
