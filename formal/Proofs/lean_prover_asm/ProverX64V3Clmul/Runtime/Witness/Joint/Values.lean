import ProverX64V3Clmul.Runtime.Witness.Joint.MlePar
import ProverAsm.Bus.X64.TableInputs.Powers
import ProverAsm.Runtime.X64.LoadedStatics
import Bridge.ProverAsm.Statement.Prove
import ProverX64V3Clmul.Mle.C1.AllocTarget
import ProverX64V3Clmul.Mle.C1.EqEvalTarget
import ProverX64V3Clmul.Mle.C1.PowersTarget
import ProverX64V3Clmul.Mle.C1.SumsTarget

/-!
# C1.01's sums, C1.03's powers, C1.04's point and the returns of C1.05 and C1.06 on the joint host

Each example has the placed code, a state that meets the theorem's premises, and the call's end from that state:

- `sums_joint` (C1.01): one row of one chunk of eight words, zeros. One turn reaches the reduction, and the reduction reaches the loop's end;
- `powers_joint` (C1.03): the first three powers of `0`;
- `eqEval_joint` (C1.04): two points of three scalars;
- `returns_joint` (C1.05, C1.06): the states of `c105_joint` and `c106_joint`, two threads, sizes that the assertions take. So each call returns, or
  stops at a failed allocation.

The states are built. No run is shown to reach them.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness LeanVM.Parameters
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand
open ProverX64V3Clmul.Mle.EvalPar
open ProverAsm.Witness.TwoState ProverAsm.Witness.EntryProve
open ProverAsm.Runtime.LibcWitness.Two (End)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-! ## C1.01 -/

/-- The row's buffer at `0x1000`, the weights at `0x1040`, the row at `0x1100`: zeros. -/
def dRow : DataMem := writeBytes ∅ 0x1000#64 (fun _ ↦ 0) 320

/-- One row of one chunk. -/
def xRow : ProverX64V3Clmul.Mle.MleEval.RowCtx := ⟨0x1000, 0x1100, 0x1040, 1, 8, 1⟩

/-- The registers at the first turn: the sums `0`, `G_SPILL` in XMM0. -/
def mRow : MachineData where
  regs := { rax := 0x1000, rdx := 64, rsi := 0x10e0, r8 := 64, r14 := 8, r12 := 0x1100, r15 := 8, r9 := 0x10e0 }
  zmms := { zmm0 := ProverAsm.FieldE.gSpill.zeroExtend 512 }
  dmem := dRow
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem dRow_mapped {a : BitVec 64} {n : Nat} (h : 0x1000 ≤ a.toNat ∧ a.toNat + n ≤ 0x1140) : Mapped dRow a n := fun i hi => by
  have e : (a + BitVec.ofNat 64 i - 0x1000#64).toNat < 320 := by bv_omega
  rw [dRow, get?_writeBytes _ _ _ _ _ (by decide), ite_eq_left e]
  rfl

theorem row_pre : ProverX64V3Clmul.Mle.MleEval.RowPre xRow mRow where
  rax := by decide +kernel
  rdx := by decide +kernel
  rsi := by decide +kernel
  r8 := by decide +kernel
  r14 := by decide +kernel
  hP := rfl
  hW := by decide
  bufM := dRow_mapped (by decide)
  bufNW := by unfold NoWrap; decide
  wpM := dRow_mapped (by decide)
  wpNW := by unfold NoWrap; decide
  tpM := dRow_mapped (by decide)
  tpNW := by unfold NoWrap; decide
  bufWp := by unfold Apart; decide
  bufTp := by unfold Apart; decide

/-- **C1.01's sums on the joint host**: the turn's premises hold, one turn leaves the unreduced sum for the reduction, and from there the
loop ends with the row's value stored. -/
theorem sums_joint : ∃ (k : Nat), Placed ProverX64V3Clmul.Field.MultilinearMleEval.code k ∧ ProverX64V3Clmul.Mle.MleEval.RowPre xRow mRow ∧
    ProverX64V3Clmul.Mle.MleEval.DotAt k xRow mRow 0 0 ⟨mRow, Host.addrOf (k + 92)⟩ ∧
    Eventually (step1 Host.exe) (ProverX64V3Clmul.Mle.MleEval.AtFold k xRow mRow 0) ⟨mRow, Host.addrOf (k + 92)⟩ ∧
    Eventually (step1 Host.exe) (ProverX64V3Clmul.Mle.MleEval.AtL24 k xRow mRow) ⟨mRow, Host.addrOf (k + 92)⟩ := by
  obtain ⟨k, hk⟩ := placedS_Field_MultilinearMleEval
  have x0 : mRow.zmms.get (AvxReg.xmm .mm0) = ProverAsm.FieldE.gSpill := by decide +kernel
  have regs : reg mRow .rcx = 0#64 ∧ reg mRow .r12 = xRow.tp + 0#64 ∧ reg mRow .r15 = 8#64 ∧ reg mRow .r9 = xRow.wp + 160#64 ∧
      reg mRow .r10 = 0#64 := by decide +kernel
  have acc : ProverX64V3Clmul.Pool.MleEvalPar.Eval.AccIn mRow.zmms fun _ ↦ 0#256 := by
    unfold ProverX64V3Clmul.Pool.MleEvalPar.Eval.AccIn
    decide +kernel
  have hd : ProverX64V3Clmul.Mle.MleEval.DotAt k xRow mRow 0 0 ⟨mRow, Host.addrOf (k + 92)⟩ := {
    pc := rfl
    base := ⟨fun _ _ => rfl, x0, rfl, fun _ h => h, fun _ _ => rfl⟩
    rcx := regs.1
    r12 := regs.2.1
    r15 := regs.2.2.1
    r9 := regs.2.2.2.1
    r10 := regs.2.2.2.2
    lt := by decide
    clt := by decide
    acc := acc
    rows := fun x hx => absurd hx (Nat.not_lt_zero x) }
  have hf := (Deployment.C1.Target.dot_step_holds hk row_pre hd).mono (q := ProverX64V3Clmul.Mle.MleEval.AtFold k xRow mRow 0)
    fun _ h => h.elim (fun h => absurd h.clt (by decide)) id
  exact ⟨k, hk, row_pre, hd, hf, hf.bind fun _ h => (Deployment.C1.Target.row_end_holds hk row_pre h).mono
    fun _ h => h.elim (fun h => absurd h.lt (by decide)) id⟩

/-! ## C1.03 and C1.04 -/

section
variable [End]

/-- The call of `powers`: the result at RDI, a scalar at RSI, three powers. -/
def mPowers : MachineData where
  regs := { rsp := 0x20100008, rdi := 0x20001000, rsi := 0x20003100, rdx := 3 }
  dmem := dT slotOf (startOf cellsAt) esM
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

/-- The call of `eq_eval`: the result at RDI, the same three scalars twice. -/
def mPoint : MachineData where
  regs := { rsp := 0x20100008, rdi := 0x20001000, rsi := 0x20003100, rdx := 3, rcx := 0x20003100, r8 := 3 }
  dmem := dT slotOf (startOf cellsAt) esM
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem mPowers_mem : mPowers.dmem = dT slotOf (startOf cellsAt) esM := by delta mPowers; exact Eq.refl _

theorem mPoint_mem : mPoint.dmem = dT slotOf (startOf cellsAt) esM := by delta mPoint; exact Eq.refl _

omit [End] in
/-- An argument, as a region that the call may write. -/
theorem arg_region {m : MachineData} {S : Nat} (hs : StackAt m S 0x200F0008 0x20100008) {r : BitVec 64 × Nat} (hr : r ∈ rsM) :
    OffStack m S r.1 r.2 ∧ (∀ i < r.2, ¬ sT.own (off r.1 i)) ∧ GotApart r.1 r.2 := by
  obtain ⟨p1, p2, p3⟩ := (args_call factsS).place r hr
  exact ⟨hs.off (by unfold NoWrap; omega) p3, fun _ hi => ((args_call factsS).calm r hr _ (ProverAsm.Runtime.inRange_add hi)).2.1,
    got_free factsS fun q hq => Nat.le_trans (by decide) ((args_call factsS).calm r hr q hq).2.2.1⟩

omit [End] in
/-- A table of the image, as a region that the call reads. -/
theorem table_region {m : MachineData} {S : Nat} (hs : StackAt m S 0x200F0008 0x20100008) {t : Label × List UInt8}
    (ht : t ∈ proveImageAll.tables) : (OffStack m S (addrOf t.1) t.2.length ∧ (∀ i < t.2.length, ¬ sT.own (off (addrOf t.1) i)) ∧
      GotApart (addrOf t.1) t.2.length) ∧ (addrOf t.1).toNat + t.2.length ≤ 0x5000000 := by
  have hx := table_label ht
  have hl : t.2.length ≤ 0x4000 := (by decide +kernel : ∀ t ∈ proveImageAll.tables, t.2.length ≤ 0x4000) t ht
  have h := part_at factsS hx (o := 0) (n := t.2.length) (by omega)
  rw [show addrOf t.1 + BitVec.ofNat 64 0 = addrOf t.1 from BitVec.add_zero _] at h
  have hn : (addrOf t.1).toNat + t.2.length ≤ 0x5000000 := by omega
  have hw : ∀ q, InRange (addrOf t.1) t.2.length q → 0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000 := fun q hq => by
    have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
    omega
  exact ⟨⟨hs.low_off hn, fun i hi ho => by
    have h1 := hw _ (ProverAsm.Runtime.inRange_add hi)
    have h2 := own_at (show sT.own (addrOf t.1 + BitVec.ofNat 64 i) from ho)
    omega, got_free factsS fun q hq => Nat.le_trans (by decide) (hw q hq).1⟩, hn⟩

omit [End] in
theorem powers_tables : ∀ t ∈ ProverAsm.Contract.Bus.TableInputs.powersTables, t ∈ proveImageAll.tables := by decide +kernel

theorem powers_pre : ProverX64V3Clmul.Field.Powers.PowersPre (wrt 64) 64 sT (ProverAsm.Bus.X64.TableInputs.eOf 0) mPowers := by
  have hD := data_mle
  have hs : StackAt mPowers (64 + ProverX64V3Clmul.Field.Powers.powersFrame) 0x200F0008 0x20100008 := ⟨rfl, by decide, by decide, by decide⟩
  have out := arg_region hs (r := (0x20001000#64, 24)) List.mem_cons_self
  have inp := arg_region hs (r := (0x20003100#64, 72)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ProverAsm.Bus.X64.TableInputs.pre_of (n := 3) ⟨hs.rtPre factsS hD mPowers_mem, rfl, by show (0x20100008#64).toNat % 16 = 8; decide,
    dT_mapped (A := 0x20001000) hD (by decide), rfl, by decide, ⟨by show NoWrap 0x20003100#64 24; unfold NoWrap; decide, fun i hi => ?_⟩,
    hs.tables factsS hD mPowers_mem powers_tables, ⟨⟨fun r hr => ?_, List.pairwise_singleton _ _⟩, fun t ht => ?_, fun t ht r hr => ?_⟩⟩
  · have hi : i < 24 := hi
    refine (point_mle (G := slotOf) (C := startOf cellsAt) i (by show i < 72; omega)).trans ?_
    exact congrArg some ((List.getElem_eq_getD 0).trans
      (((by decide +kernel : ∀ i < 24, (pt3.flatMap E.toBytes).getD i 0 = ([(0 : E)].flatMap E.toBytes).getD i 0) i hi).trans (List.getElem_eq_getD 0).symm))
  · obtain rfl := List.mem_singleton.mp hr
    exact out
  · rcases List.mem_cons.mp ht with rfl | ht
    · refine ⟨hs.off (by show NoWrap 0x20003100#64 24; unfold NoWrap; decide) (.inl (by show (0x20003100#64).toNat + 24 ≤ 0x200F0008; decide)),
        fun i hi => inp.2.1 i (Nat.lt_trans hi (by show 24 < 72; decide)), ?_⟩
      exact got_free factsS fun q hq => by
        have := rgN (A := 0x20003100) (n := 24) hq (by decide)
        omega
    · obtain ⟨t, h, rfl⟩ := List.mem_map.mp ht
      exact (table_region hs (powers_tables t h)).1
  · obtain rfl := List.mem_singleton.mp hr
    rcases List.mem_cons.mp ht with rfl | ht
    · show Apart 0x20003100#64 24 0x20001000#64 24
      unfold Apart
      decide
    · obtain ⟨t, h, rfl⟩ := List.mem_map.mp ht
      have hn := (table_region hs (powers_tables t h)).2
      have hr : (reg mPowers .rdi).toNat = 0x20001000 := by show (0x20001000#64).toNat = _; decide
      refine .inl ?_
      show (addrOf t.1).toNat + t.2.length ≤ (reg mPowers .rdi).toNat
      omega

omit [End] in
/-- `eq_eval`'s constants are in the image. -/
theorem point_tables : ∀ t ∈ [((".LCPI763_2" : Label), ([1, 0, 0, 0] : List UInt8)), (".LCPI763_1", ProverX64V3Clmul.Field.Powers.spillBytes)],
    t ∈ proveImageAll.tables := by decide +kernel

theorem eqEval_pre : ProverX64V3Clmul.Mle.EqEval.EqEvalPre pt3 pt3 mPoint := by
  have hD := data_mle
  have hs : StackAt mPoint 0 0x200F0008 0x20100008 := ⟨rfl, by decide, by decide, by decide⟩
  have ht := hs.tables factsS hD mPoint_mem point_tables
  have h1 := ht _ List.mem_cons_self
  have h2 := ht _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have n1 := (table_region hs (point_tables _ List.mem_cons_self)).2
  have n2 := (table_region hs (point_tables _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
  have hb : (0x20003100#64).toNat + 24 * pt3.length < 2 ^ 64 := by decide
  exact ⟨point_words, rfl, hb, point_words, rfl, hb, ProverAsm.Runtime.X64.wordAt_bytes h1.1.1, by
    have : (addrOf (".LCPI763_2" : Label)).toNat + 4 ≤ 0x5000000 := n1
    exact Nat.le_trans this (by decide), ProverAsm.Runtime.X64.wordAt_bytes h2.1.1, h2.1.2, by
    have : (addrOf (".LCPI763_1" : Label)).toNat + 16 ≤ 0x5000000 := n2
    exact Nat.le_trans this (by decide), dT_mapped (A := 0x20001000) hD (by decide), by show NoWrap 0x20001000#64 24; unfold NoWrap; decide,
    (hs.rtPre factsS hD mPoint_mem).1, by show Apart 0x20001000#64 24 0x20100008#64 8; unfold Apart; decide⟩

end

/-- **C1.03's powers on the joint host.** -/
theorem powers_joint : ∃ (k : Nat) (m : MachineData), Placed ProverX64V3Clmul.Field.FieldPowers.code k ∧ MallocSpec (wrt 64) 64 ∧
    ProverX64V3Clmul.Field.Powers.PowersPre (wrt 64) 64 sT (ProverAsm.Bus.X64.TableInputs.eOf 0) m ∧ reg m .rdx = 3#64 ∧
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ProverX64V3Clmul.Field.Powers.PowersPost (wrt 64) 64 sT (ProverAsm.Bus.X64.TableInputs.eOf 0) m st.data) ∨ ProverAsm.Statement.AtAllocFailure st)
      ⟨m, Kraken.Labels.label! ProverX64V3Clmul.Field.FieldPowers.entryLabel⟩ := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placed_powers
  obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := mle_premises
  exact ⟨k, mPowers, hk, h.malloc, powers_pre, rfl, Deployment.C1.Target.powers_spec_holds hk h.malloc sT (ProverAsm.Bus.X64.TableInputs.eOf 0) _ powers_pre⟩

/-- **C1.04's point on the joint host.** -/
theorem eqEval_joint : ∃ (k : Nat) (m : MachineData), Placed ProverX64V3Clmul.Field.MultilinearEqEval.code k ∧
    ProverX64V3Clmul.Mle.EqEval.EqEvalPre pt3 pt3 m ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ProverX64V3Clmul.Mle.EqEval.EqEvalPost pt3 pt3 m st.data) ⟨m, Kraken.label! ProverX64V3Clmul.Field.MultilinearEqEval.entryLabel⟩ := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placed_eqEval
  exact ⟨k, mPoint, hk, eqEval_pre, Deployment.C1.Target.eq_eval_spec_holds hk pt3 pt3 _ eqEval_pre⟩

/-! ## C1.05 and C1.06 -/

open ProverAsm.Contract.Commit.MleEvalPar in
/-- **The returns of C1.05 and C1.06 on the joint host**: the contracts hold, one state meets their preconditions, and its threads and sizes are
those for which a stop is a named failed allocation. -/
theorem returns_joint : ∃ (km kt kr ke kp kl kf kd kj : Nat) (m : MachineData), MlePremises km kt kr ke kp kl kf kd kj ∧
    MleEvalSpecNamed (failStage (evalCalls ke kp kf)) (wrt 64) (ProverX64V3Clmul.Mle.MleEval.evalStack (calleeStack 64)) WarmProve.cellW EntryProve.tbP (startOf cellsAt scratchDtpoffLabel) ∧
    MleEvalPre (wrt 64) (ProverX64V3Clmul.Mle.MleEval.evalStack (calleeStack 64)) sT 2 LibcWitness.Two.pE LibcWitness.Two.wE WarmProve.cellW scJ
      (Commit.zs 8) pt3 m ∧
    MleEvalParSpecNamed (failStage (evalParCalls km ke kp kf)) (wrt 64) (closedStack 64) WarmProve.cellW EntryProve.tbP (startOf cellsAt scratchDtpoffLabel) ∧
    MleEvalParPre (wrt 64) (closedStack 64) sT 2 LibcWitness.Two.pE LibcWitness.Two.wE WarmProve.cellW scJ (Commit.zs 8) pt3 m ∧
    FewThreads 2 ∧ (Commit.zs 8).length = 2 ^ pt3.length ∧ ParFits (Commit.zs 8).length pt3.length := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨km, kt, kr, ke, kp, kl, kf, kd, kj, h⟩ := mle_premises
  exact ⟨km, kt, kr, ke, kp, kl, kf, kd, kj, _, h,
    mleEval_named_libc h.eval h.packed h.ladder h.fill h.doubling h.job h.fits h.malloc h.memalign h.free h.tls h.plt h.drain (Nat.le_refl _),
    mleEval_pre_two factsS threadsS (by decide),
    mleEvalPar_named_libc h.evalPar h.rows h.row h.eval h.packed h.ladder h.fill h.doubling h.job h.fits h.malloc h.memalign h.free h.tls h.plt
      h.drain (Nat.le_refl _),
    mleEvalPar_pre_two factsS threadsS (by decide), by unfold FewThreads; decide, by decide, args_fit⟩

#guard_axioms sums_joint
#guard_axioms powers_joint
#guard_axioms eqEval_joint
#guard_axioms returns_joint

end ProverX64V3Clmul.Runtime.Witness.Joint
