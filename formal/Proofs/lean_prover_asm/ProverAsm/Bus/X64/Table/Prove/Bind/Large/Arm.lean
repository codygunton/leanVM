module

public import ProverAsm.Bus.X64.Table.Prove.Bind.Large.Tags
public import ProverAsm.Bus.X64.Table.Prove.Busy
import ProverAsm.Bus.X64.Table.Prove.Bind.Large.TagWalks
import all ProverAsm.Bus.X64.Table.Prove.Bind.Large.TagWalks
import ProverAsm.Bus.X64.Table.Prove.Bind.Large.Job
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The fold of a large table: the environments and `IN_TASK` (4201 to 4224 or 4338)

- `Armed`: the state while `IN_TASK` is set and the job has not run: with the byte cleared, all slots are empty and the environment's words are in the frame.
- `arm`: with two threads and two tasks the machine is at the dispatch (4224), else where the thread does all tasks itself (4338).
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The words of the slots' view and of the job's environment. -/
def envWs (c : TCall) (q : BitVec 64) : List (Nat × BitVec 64) := [(640, q), (648, 1), (656, BitVec.ofNat 64 c.T), (688, gf c.m0 640), (696, gf c.m0 1064)]

/-- **The state while `IN_TASK` is set**, before the job. -/
structure Armed [Kraken.Labels] (c : TCall) (r i : Nat) (X : State) (v : BitVec 64 × Nat) (q : BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (rk : E) (sp : Sponge) (bytes : List UInt8)
    (pv : VecHdr) (m : MachineData) : Prop where
  some : (m.dmem.get? (itOf c)).isSome
  st : Tagged c r i X v q σ' lines P d rk sp bytes pv c.T (clr (itOf c) m)
  env : WordsIn c (envWs c q) (clr (itOf c) m)

end

public section

section
variable [Host] {c : TCall} {k r i : Nat} {X : State} {v : BitVec 64 × Nat} {q : BitVec 64} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {rk : E} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr}

omit [Host] in
/-- The vtable of the fold's job. -/
theorem foldVt_mem : (".Lanon.fa7bb112913a791c48da4d7d7df50f96.11", (tableVtables.lookup ".Lanon.fa7bb112913a791c48da4d7d7df50f96.11").getD "") ∈ tableVtables := by decide +kernel

/-- **`IN_TASK` is set**, and the choice. -/
theorem arm (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) :
    Stretch k 4201 (Tagged c r i X v q σ' lines P d rk sp bytes pv c.T) fun st ↦
      At k 4224 (fun m ↦ Armed c r i X v q σ' lines P d rk sp bytes pv m ∧ 2 ≤ c.T) st ∨ At k 4338 (Armed c r i X v q σ' lines P d rk sp bytes pv) st := by
  intro m h
  have H : HomeC c := he.home hS
  have k0 := h.st.kept
  have V := Entry.siteHome he foldVt_mem
  have some0 : (m.dmem.get? (itOf c)).isSome := by rw [show m.dmem.get? (itOf c) = some 0 from k0.task_some]; rfl
  have kc := k0.set H (by omega) (s := m) rfl rfl ⟨fun _ _ ↦ rfl, fun _ h ↦ h⟩
  have sc : Stay c [] (slotsOf c q :: (P.blocks c.a.n ++ pv.block 1)) m (clr (itOf c) m) := stay_eq rfl fun q ↦ by
    by_cases e : q = itOf c
    · rw [e, clr_self]; exact k0.task_some.symm
    · rw [clr_off e]
  have mc := h.still he H (Nat.le_refl _) kc sc h.st.r15 h.st.r12 h.st.r13 h.st.r14
  obtain ⟨hT0, hT⟩ := threads_few k0
  obtain ⟨perf, eff, t0, t8, t16, hTT, -⟩ := k0.ready.1.1
  obtain ⟨tseen, tz⟩ := topo_seen H k0
  have tread : ∀ q, InRange (addrOf topologyLabel) topoBytes q → DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := fun q hq ↦ .inr (.inl hq)
  have iseen := task_seen H some0
  have hap : Apart (itOf c) 1 (addrOf topologyLabel) 20 := ProverAsm.Runtime.Fragment.apart_of_disjoint Nat.one_pos (by decide) iseen.noWrap H.wraps.1 fun q hq hq' ↦ V.reads (by have := tread q hq'; rwa [task_byte hq] at this)
  have z0 : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  let vs : List (BitVec 64) := [recOf P i, off P.tables (tableBytes * 6), BitVec.ofNat 64 (tasksN c r), q, BitVec.ofNat 64 c.T, BitVec.ofNat 64 perf, BitVec.ofNat 64 eff, itOf c, addrOf topologyLabel]
  have hrs : envT.regions (gh c vs) = frameReg c.m0 :: [(itOf c, 1), (addrOf topologyLabel, 20)] := rfl
  have hlim : ((heldClear [(640, 664), (688, 704)] && clearAll [(640, 664), (688, 704)] jobOs && clearAll [(640, 664), (688, 704)] laneOs && clear [(640, 664), (688, 704)] 1016 1) && clearAll [(640, 664), (688, 704)] (endOs ++ [192, 1120, 480, 384])) = true := by decide
  have hTw : ((Sym.var 23).eval (envT.envAt k (gh c vs) m)).toNat = c.T := ofNat_word (by omega)
  have key : ∀ (lf : Leaf) (st1 : MachineState), lf.Holds (envT.envAt k (gh c vs) m) k st1 → (lf.S.reg .r15 = some (.var 19) ∧ lf.S.reg .r12 = some (.var 20) ∧ lf.S.reg .r13 = some (.var 21) ∧ lf.S.reg .r14 = some (.var 22)) →
      (hasWord envT lf.S 0 648 (.var 22) = true ∧ hasWord envT lf.S 0 656 (.lit 1) = true ∧ hasWord envT lf.S 0 664 (.var 23) = true ∧ hasWord envT lf.S 0 696 (.ptr 0 (640 + 8 : Nat)) = true ∧ hasWord envT lf.S 0 704 (.ptr 0 (1064 + 8 : Nat)) = true) →
      KeptC c (depth c.m0) σ' lines (slotsOf c q :: (P.blocks c.a.n ++ pv.block 1)) (clr (itOf c) st1.data) → (st1.data.dmem.get? (itOf c)).isSome →
      Stay c [(640, 664), (688, 704)] (slotsOf c q :: (P.blocks c.a.n ++ pv.block 1)) (clr (itOf c) m) (clr (itOf c) st1.data) → Armed c r i X v q σ' lines P d rk sp bytes pv st1.data := by
    intro lf st1 hl ⟨a1, a2, a3, a4⟩ ⟨w1, w2, w3, w4, w5⟩ k1 i1 s1
    have w := fun {o : Nat} {x : Sym} (ho : o < 3833) (hx : hasWord envT lf.S 0 (o + 8) x = true) ↦ (frame_busy (m := st1.data) H ho).mpr (tmpl_word H (st := ⟨m, st1.pc⟩) hrs hl hx)
    have hp' : ∀ n : Nat, (Sym.ptr 0 ((n + 8 : Nat) : Int)).eval (envT.envAt k (gh c vs) m) = gf c.m0 n := frame_ptr (k := k) (st := ⟨m, Host.addrOf 0⟩) H hrs
    refine ⟨i1, mc.still he H (Nat.le_refl _) k1 s1 (hl.1.regs _ (.var 19) a1) (hl.1.regs _ (.var 20) a2) (hl.1.regs _ (.var 21) a3) (hl.1.regs _ (.var 22) a4) hlim, w (o := 640) (by decide) w1, w (o := 648) (by decide) w2, w (o := 656) (by decide) w3, ?_, ?_, trivial⟩
    · exact hp' 640 ▸ w (o := 688) (by decide) w4
    · exact hp' 1064 ▸ w (o := 696) (by decide) w5
  have hsum : BinOp.add.apply .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf) = BitVec.ofNat 64 c.T := by rw [add64, ← BitVec.ofNat_add, hTT, Nat.add_comm]
  refine busy_walk (A := envT) 1 (st := ⟨m, _⟩) H kc some0 h.st.at_.held.rounds.body.rbp hp wEnv hrs ⟨iseen, tseen, trivial⟩ ⟨⟨.inr hap, trivial⟩, trivial, trivial⟩ (fun r hr ↦ (Option.some.inj (hr.symm.trans (by rw [hrs]; rfl)))) rfl rfl
    ⟨h.st.r15, h.st.r12, h.st.r13, h.st.r14, trivial⟩ ⟨frame_in H hrs (.ofNat h.st.count.1), frame_in H hrs (.of h.st.at_.held.rounds.words2.inTask ?_), ?_, tz, ?_, .ofNat t8, trivial⟩ ⟨rfl, trivial⟩ trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    ⟨trivial, trivial, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [(640, 664), (688, 704)], depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 i1 s1 ↦ .done _ (.inl (.inr ⟨hl.2.2, key _ st1 hl (by decide +kernel) (by decide +kernel) k1 i1 s1⟩))⟩,
      ⟨8, [(640, 664), (688, 704)], depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 i1 s1 ↦ .done _ (.inl (.inr ⟨hl.2.2, key _ st1 hl (by decide +kernel) (by decide +kernel) k1 i1 s1⟩))⟩,
      ⟨8, [(640, 664), (688, 704)], depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 i1 s1 ↦ .done _ (.inl (.inl ⟨hl.2.2, key _ st1 hl (by decide +kernel) (by decide +kernel) k1 i1 s1, ?_⟩))⟩, trivial⟩
  · show (itOf c + BitVec.ofInt 64 0).toNat = _
    rw [add_ofInt_zero]
  · intro j hj
    obtain rfl : j = 0 := by simp only at hj; omega
    show m.dmem.get? (itOf c + BitVec.ofNat 64 0 + BitVec.ofNat 64 0) = _
    rw [z0, z0, k0.task_some]
    exact congrArg Option.some (show (0 : UInt8) = Sym.byteOf 0#64 0 by decide)
  · show ByteWord m.dmem (addrOf topologyLabel + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 perf)
    rw [z0]
    exact .ofNat t0
  · have e := hl.2.1.1
    change (CmpOp.ult.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf)) (BitVec.ofNat 64 1) || CmpOp.eq.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf)) (BitVec.ofNat 64 1)) = false at e
    rw [hsum, eq64, Bool.or_eq_false_iff, decide_eq_false_iff_not] at e
    refine Classical.byContradiction fun hx ↦ e.2 ?_
    rw [show c.T = 1 by omega]

end

end

#guard_axioms arm

end ProverAsm.Bus.X64.Table.Prove.Bind
