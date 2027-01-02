module

public import ProverAsm.Bus.X64.Table.Prove.Msg.Slots
import ProverAsm.Bus.X64.Table.Prove.Msg.SlotWalks
import all ProverAsm.Bus.X64.Table.Prove.Msg.SlotWalks
import ProverAsm.Bus.X64.Table.Prove.Ceil
import ProverAsm.Bus.X64.Table.Prove.Msg.Job
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# A table's first active round, eight rows a half or more: the job's environment (2203 to 2230 or 2343)

`env_set`: the environment's words, `IN_TASK` is set, and the choice: the pool (2230) for two threads and two tasks at least, the thread itself (2343) else.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Mle (F192.ofE)
open ProverAsm.Bus.X64.Table.Prove.Bind (recOf bufOf)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

open ProverAsm.Bus.X64.Table (SplatsAt)

set_option Elab.async false

public section

section
variable [Host] {c : TCall} {k r i Sr : Nat} {g q v s : BitVec 64} {rs : List (BitVec 64)} {σ' σ'' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {sp : Sponge}
  {bytes : List UInt8} {pv : VecHdr} {m m' : MachineData} {L : List (Nat × Nat)} {bs : List (BitVec 64 × Nat)}

/-- Words of the frame are not at `IN_TASK`. -/
theorem WordsIn.busy (H : HomeC c) {ws : List (Nat × BitVec 64)} {os : List Nat} (ho : ws.map (·.1) = os) (hc : (os.all fun o ↦ Nat.blt o 3833) = true) (h : WordsIn c ws m) : WordsIn c ws (clr (itOf c) m) :=
  allOf_mk fun p hp ↦ (frame_busy H (Nat.blt_eq.mp (List.all_eq_true.mp hc p.1 (ho ▸ List.mem_map_of_mem hp)))).mpr (mem_of_allOf h hp)

theorem Busy.keptC (H : HomeC c) (h : Busy c r i g q rs v s σ' lines P d sp bytes pv m) : KeptC c (depth c.m0) σ' lines (ownE c i g q rs [(v, 384 * sideOf c r i d), (s, slotBytes * c.T)] P d pv) (clr (itOf c) m) := h.slots.job.keptC H

theorem tasks_le (he : Entry c) (h : JobW c r i g q rs v [(s, slotBytes * c.T)] σ' lines P d sp bytes pv m) : 0 < tasksN c r ∧ tasksN c r < 2 ^ 59 := by
  have h1 := (h.buf.ent.sizes he).2.2.2.1
  have h2 := h.buf.large
  show 0 < (blocksOf c r + 16 - 1) / 16 ∧ (blocksOf c r + 16 - 1) / 16 < 2 ^ 59
  omega

/-- **The environment, `IN_TASK`, and the choice.** -/
theorem env_set (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) :
    Stretch k 2203 (EmptyAt c r i g q rs v s σ' lines P d sp bytes pv) fun st ↦
      At k 2230 (fun m ↦ Busy c r i g q rs v s σ' lines P d sp bytes pv m ∧ Empties (clr (itOf c) m).dmem s c.T ∧ SlotRegs c s m ∧ 2 ≤ c.T ∧ 2 ≤ tasksN c r) st ∨
        At k 2343 (fun m ↦ Busy c r i g q rs v s σ' lines P d sp bytes pv m ∧ Empties (clr (itOf c) m).dmem s c.T ∧ SlotRegs c s m) st := by
  rintro m ⟨h, hem⟩
  have H : HomeC c := he.home hS
  have V := Entry.siteHome he (v := (tableCollectVtableLabel, _)) (.tail _ (.tail _ (.head _)))
  let own := ownE c i g q rs [(v, 384 * sideOf c r i d), (s, slotBytes * c.T)] P d pv
  have hso : (s, slotBytes * c.T) ∈ own := ownE_two.mem_iff.mpr (.head _)
  have hbase : ∀ b ∈ ownE c i g q rs [] P d pv, b ∈ own := fun _ hb ↦ ownE_two.mem_iff.mpr (.tail _ (ownE_cons.mem_iff.mpr (.tail _ hb)))
  have k0 := h.job.keptC H
  have some0 : (m.dmem.get? (itOf c)).isSome := by rw [show m.dmem.get? (itOf c) = some 0 from k0.task_some]; rfl
  have kc := k0.set H (by omega) (s := m) rfl rfl ⟨fun _ _ ↦ rfl, fun _ h ↦ h⟩
  have sc : Stay c [] own m (clr (itOf c) m) := stay_eq rfl fun q ↦ by
    by_cases e : q = itOf c
    · rw [e, clr_self]; exact k0.task_some.symm
    · rw [clr_off e]
  have mc := h.stay he H sc kc hbase rfl rfl rfl
  have ec := hem.keep (sc.blocks.same hso le_rfl) le_rfl
  obtain ⟨hT0, hT⟩ := threads_few k0
  obtain ⟨hn0, hn⟩ := tasks_le he h.job
  obtain ⟨t1, t2⟩ := topo_seen H k0
  obtain ⟨perf, eff, t0, t8, -, hTT, -⟩ := k0.ready.1.1
  have tread : ∀ q, InRange (addrOf topologyLabel) topoBytes q → DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := fun q hq ↦ .inr (.inl hq)
  have iseen := task_seen H some0
  have hap : Apart (itOf c) 1 (addrOf topologyLabel) 20 := ProverAsm.Runtime.Fragment.apart_of_disjoint Nat.one_pos (by decide) iseen.noWrap H.wraps.1 fun q hq hq' ↦ V.reads (by have := tread q hq'; rwa [task_byte hq] at this)
  let vs : List (BitVec 64) := [itOf c, addrOf topologyLabel, BitVec.ofNat 64 c.T, s, BitVec.ofNat 64 (tasksN c r), BitVec.ofNat 64 perf, BitVec.ofNat 64 eff]
  have hrs : envT.regions (gh c vs) = frameReg c.m0 :: [(itOf c, 1), (addrOf topologyLabel, 20)] := rfl
  have fp := frame_ptr (k := k) (st := ⟨m, Host.addrOf (k + 2203)⟩) H hrs
  have hbp := h.job.buf.ent.act.turn.body.rbp
  let L1 : List (Nat × Nat) := [(1064, 1088), (640, 664), (1472, 1488)]
  -- What each leaf has.
  have key : ∀ (lf : Leaf) (st1 : MachineState), lf.Holds (envT.envAt k (gh c vs) m) k st1 → (lf.S.reg .r15 = some (.var 22) ∧ lf.S.reg .r13 = some (.var 21) ∧ lf.S.reg .r14 = some (.reg .r14) ∧ lf.S.reg .r12 = some (.reg .r12) ∧ lf.S.reg .rbx = some (.reg .rbx)) →
      ([(1064, .var 21), (1072, .var 22), (1080, .var 21), (640, .var 22), (648, .lit 1), (656, .var 21), (1472, .ptr 0 648), (1480, .ptr 0 984)].all fun p : Nat × Sym ↦ hasWord envT lf.S 0 (p.1 + 8) p.2) = true →
      KeptC c (depth c.m0) σ' lines own (clr (itOf c) st1.data) → (st1.data.dmem.get? (itOf c)).isSome → Stay c L1 own (clr (itOf c) m) (clr (itOf c) st1.data) →
      Busy c r i g q rs v s σ' lines P d sp bytes pv st1.data ∧ Empties (clr (itOf c) st1.data).dmem s c.T ∧ SlotRegs c s st1.data := by
    intro lf st1 hl ⟨a1, a2, a3, a4, a5⟩ hw k1 i1 s1
    refine ⟨⟨mc.stay he H s1 k1 hbase (hl.1.regs _ _ a3) (hl.1.regs _ _ a4) (hl.1.regs _ _ a5), ?_, i1⟩, ec.keep (s1.blocks.same hso le_rfl) le_rfl, ⟨hl.1.regs _ _ a1, hl.1.regs _ _ a2⟩⟩
    exact WordsIn.busy H (os := envOs) rfl (by decide) (words_in (st := ⟨m, Host.addrOf (k + 2203)⟩) H hrs hl hw ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fp 640, rfl, fp 976, trivial⟩)
  refine busy_walk 1 (st := ⟨m, _⟩) H kc some0 hbp hp wEnv hrs ⟨iseen, t1, trivial⟩ ⟨⟨.inr hap, trivial⟩, trivial, trivial⟩ (fun r hr ↦ (Option.some.inj (hr.symm.trans (by rw [hrs]; rfl)))) rfl rfl
    trivial ⟨frame_in H hrs (.ofNat h.words.1), frame_in H hrs (.of h.words.2.2.1 rfl), frame_in H hrs (.ofNat h.words.2.1), frame_in H hrs (.of h.job.buf.ent.act.turn.words2.inTask ?_), frame_in H hrs (.of (h.job.run.at (o := 32) (x := BitVec.ofNat 64 (tasksN c r)) (by simp [runWs])) rfl), ?_, t2, ?_, .ofNat t8, trivial⟩
    ⟨rfl, trivial⟩ trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) ⟨trivial, trivial, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, L1, depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 i1 s1 ↦ .done _ (.inl (.inr ⟨hl.2.2, key _ st1 hl (by decide +kernel) (by decide +kernel) k1 i1 s1⟩))⟩,
      ⟨8, L1, depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 i1 s1 ↦ .done _ (.inl (.inr ⟨hl.2.2, key _ st1 hl (by decide +kernel) (by decide +kernel) k1 i1 s1⟩))⟩,
      ⟨8, L1, depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 i1 s1 ↦ ?_⟩, trivial⟩
  · show (itOf c + BitVec.ofInt 64 0).toNat = _
    rw [add_ofInt_zero]
  · intro j hj
    obtain rfl : j = 0 := by simp only at hj; omega
    show m.dmem.get? (itOf c + BitVec.ofNat 64 0 + BitVec.ofNat 64 0) = some _
    rw [BitVec.add_zero, BitVec.add_zero, k0.task_some]
    exact congrArg some (show (0 : UInt8) = Sym.byteOf 0#64 0 by decide)
  · show ByteWord m.dmem (addrOf topologyLabel + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 perf)
    rw [BitVec.add_zero]
    exact .ofNat t0
  obtain ⟨hB, hE, hR⟩ := key _ st1 hl (by decide +kernel) (by decide +kernel) k1 i1 s1
  refine .done _ (.inl (.inl ⟨hl.2.2, hB, hE, hR, ?_, ?_⟩))
  · have e := hl.2.1.1
    change CmpOp.ult.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf)) (BitVec.ofNat 64 2) = false at e
    rw [add64, (natE _ _).2, ult64, ofNat_word (by omega), ofNat_word (by omega), decide_eq_false_iff_not] at e
    omega
  · have e := hl.2.1.2.1
    change CmpOp.ult.apply .W64 (BitVec.ofNat 64 (tasksN c r)) (BitVec.ofNat 64 2) = false at e
    rw [ult64, ofNat_word (by omega), ofNat_word (by omega), decide_eq_false_iff_not] at e
    omega

end

end

#guard_axioms env_set

end ProverAsm.Bus.X64.Table.Prove.Msg
