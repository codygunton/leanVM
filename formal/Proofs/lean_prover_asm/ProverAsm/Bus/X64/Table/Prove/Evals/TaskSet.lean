module

public import ProverAsm.Bus.X64.Table.Prove.Evals.State
public import ProverAsm.Bus.X64.Table.Prove.Busy
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Table.Prove.Evals.Walks
import all ProverAsm.Bus.X64.Table.Prove.Evals.Walks
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The values of a table's columns: `IN_TASK` is set, and cleared (5135 to 5147 or 5264, 5258 to 5302)

- `Busy`: the state while `IN_TASK` is set: with the byte cleared it is `Mid`.
- `task_set`: the store, and the choice: more than one thread and more than one column, or the thread does the work itself. `TOPOLOGY` is set up.
- `task_clear`: the store that clears it after the dispatch.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Evals

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **The state while `IN_TASK` is set**: with the byte cleared it is `Mid`. -/
structure Busy [Kraken.Labels] (c : TCall) (i : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (res : BitVec 64) (cb : List ClaimBufs) (evp : BitVec 64) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  mid : Mid c i σ' lines P d res cb evp sp bytes pv (clr (itOf c) m)
  some : (m.dmem.get? (itOf c)).isSome
  tables : FW c (clr (itOf c) m) 480 P.tables.toNat

end

public section

section
variable [Kraken.Labels] {c : TCall}

end

section
variable [Host] {c : TCall} {k i : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {res evp : BitVec 64} {cb : List ClaimBufs} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr}
  {m m' : MachineData} {L : List (Nat × Nat)}

theorem Mid.keptC (H : HomeC c) (h : Mid c i σ' lines P d res cb evp sp bytes pv m) : KeptC c (depth c.m0) σ' lines (P.blocks c.a.n ++ evalBlocks res cb (evp, ncols c i) ++ pv.block 1) m := h.finals.body.keptC H

omit [Host] in
theorem mid_blocks {b : BitVec 64 × Nat} (h : b ∈ P.blocks c.a.n ++ claimBlocks res cb ++ pv.block 1) : b ∈ P.blocks c.a.n ++ evalBlocks res cb (evp, ncols c i) ++ pv.block 1 :=
  (List.mem_append.mp h).elim (fun h ↦ List.mem_append_left _ ((List.mem_append.mp h).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_left _ h))) (List.mem_append_right _)

/-- **`IN_TASK` is set**, and the choice. -/
theorem task_set (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) :
    Stretch k 5135 (fun m ↦ Mid c i σ' lines P d res cb evp sp bytes pv m ∧ Regs c i P evp m ∧ reg m .rax = itOf c)
      fun st ↦ (At k 5147 (fun m ↦ Busy c i σ' lines P d res cb evp sp bytes pv m ∧ Regs c i P evp m ∧ 2 ≤ c.T ∧ 2 ≤ ncols c i) st ∨
        At k 5264 (fun m ↦ Busy c i σ' lines P d res cb evp sp bytes pv m ∧ Regs c i P evp m) st) := by
  rintro m ⟨h, g, hax⟩
  have H : HomeC c := he.home hS
  have V := Entry.siteHome he (v := (tableCollectVtableLabel, _)) (.tail _ (.tail _ (.head _)))
  have k0 := h.keptC H
  have some0 : (m.dmem.get? (itOf c)).isSome := by rw [show m.dmem.get? (itOf c) = some 0 from k0.task_some]; rfl
  have kc := k0.set H (by omega) (s := m) rfl rfl ⟨fun _ _ ↦ rfl, fun _ h ↦ h⟩
  have sc : Stay c [] (P.blocks c.a.n ++ evalBlocks res cb (evp, ncols c i) ++ pv.block 1) m (clr (itOf c) m) := stay_eq rfl fun q ↦ by
    by_cases e : q = itOf c
    · rw [e, clr_self]; exact k0.task_some.symm
    · rw [clr_off e]
  have mc := h.stay he H sc kc fun _ hb ↦ mid_blocks hb
  obtain ⟨-, n1, -, -⟩ := Entry.inp_sizes he h.lt
  -- `TOPOLOGY`.
  obtain ⟨perf, eff, t0, t8, t16, hT, -⟩ := k0.ready.1.1
  have hTf := he.threads
  unfold FewThreads at hTf
  have tread : ∀ q, InRange (addrOf topologyLabel) topoBytes q → DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := fun q hq ↦ .inr (.inl hq)
  have htw := H.wraps.1
  have tseen : Seen c.S c.m0 m.dmem (addrOf topologyLabel, 20) := ⟨Nat.succ_pos 19, htw, fun j hj ↦ by
      simp only at hj
      rcases Nat.lt_or_ge j 8 with h1 | h1
      · exact t0.1 j h1
      rcases Nat.lt_or_ge j 16 with h2 | h2
      · have := t8.1 (j - 8) (by omega)
        rwa [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, show 8 + (j - 8) = j by omega] at this
      · have := t16.1 (j - 16) (by omega)
        rwa [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add, show 16 + (j - 16) = j by omega] at this,
    fun q hq ↦ (H.poolByte (.inl (tread q hq))).1⟩
  have iseen := task_seen H some0
  have hap : Apart (itOf c) 1 (addrOf topologyLabel) 20 := ProverAsm.Runtime.Fragment.apart_of_disjoint Nat.one_pos (by decide) iseen.noWrap htw fun q hq hq' ↦ V.reads (by have := tread q hq'; rwa [task_byte hq] at this)
  let X : BitVec 64 := BitVec.ofNat 64 (ncols c i)
  have hrs : taskT.regions (gh c [itOf c, addrOf topologyLabel, BitVec.ofNat 64 i, P.tables, BitVec.ofNat 64 c.a.n, BitVec.ofNat 64 (24 * ncols c i), evp, X, BitVec.ofNat 64 perf, BitVec.ofNat 64 eff]) =
    frameReg c.m0 :: [(itOf c, 1), (addrOf topologyLabel, 20)] := rfl
  have z0 : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  have hbp := h.finals.body.rbp
  -- What each leaf has.
  let env := taskT.envAt k (gh c [itOf c, addrOf topologyLabel, BitVec.ofNat 64 i, P.tables, BitVec.ofNat 64 c.a.n, BitVec.ofNat 64 (24 * ncols c i), evp, X, BitVec.ofNat 64 perf, BitVec.ofNat 64 eff]) m
  have key : ∀ (lf : Leaf) (st1 : MachineState), lf.Holds env k st1 → (lf.S.reg .r13 = some (.var 21) ∧ lf.S.reg .r15 = some (.var 22) ∧ lf.S.reg .rbx = some (.var 23) ∧ lf.S.reg .r12 = some (.var 24) ∧
      lf.S.reg .r14 = some (.var 25)) → hasWord taskT lf.S 0 488 (.var 22) = true → KeptC c (depth c.m0) σ' lines (P.blocks c.a.n ++ evalBlocks res cb (evp, ncols c i) ++ pv.block 1) (clr (itOf c) st1.data) →
      (st1.data.dmem.get? (itOf c)).isSome → Stay c [(480, 488)] (P.blocks c.a.n ++ evalBlocks res cb (evp, ncols c i) ++ pv.block 1) (clr (itOf c) m) (clr (itOf c) st1.data) →
      Busy c i σ' lines P d res cb evp sp bytes pv st1.data ∧ Regs c i P evp st1.data := by
    intro lf st1 hl ⟨a1, a2, a3, a4, a5⟩ hw k1 i1 s1
    exact ⟨⟨mc.stay he H s1 k1 fun _ hb ↦ mid_blocks hb, i1, (frame_busy H (by decide)).mpr (tmpl_word H (st := ⟨m, st1.pc⟩) hrs hl (o := 480) (v := .var 22) hw)⟩,
      ⟨hl.1.regs _ _ a1, hl.1.regs _ _ a2, hl.1.regs _ _ a3, hl.1.regs _ _ a4, hl.1.regs _ _ a5⟩⟩
  refine busy_walk 1 (st := ⟨m, _⟩) H kc some0 hbp hp wTask hrs ⟨iseen, tseen, trivial⟩ ⟨⟨.inr hap, trivial⟩, trivial, trivial⟩ (fun r hr ↦ (Option.some.inj (hr.symm.trans (by rw [hrs]; rfl)))) rfl rfl
    ⟨g.r13, g.r15, g.rbx, g.r12, g.r14, hax.trans ?_, trivial⟩ ⟨frame_in H hrs (.ofNat h.len), .of (v := 0#64) t16 rfl, ?_, .ofNat t8, trivial⟩ ⟨rfl, trivial⟩ trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    ⟨trivial, trivial, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [(480, 488)], depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 i1 s1 ↦ .done _ (.inl (.inr ⟨hl.2.2, key _ st1 hl (by decide +kernel) (by decide +kernel) k1 i1 s1⟩))⟩,
      ⟨8, [(480, 488)], depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 i1 s1 ↦ .done _ (.inl (.inr ⟨hl.2.2, key _ st1 hl (by decide +kernel) (by decide +kernel) k1 i1 s1⟩))⟩,
      ⟨8, [(480, 488)], depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 i1 s1 ↦ ?_⟩, trivial⟩
  · show itOf c = itOf c + BitVec.ofInt 64 0
    rw [add_ofInt_zero]
  · show ByteWord m.dmem (addrOf topologyLabel + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 perf)
    rw [z0]
    exact .ofNat t0
  obtain ⟨hB, hR⟩ := key _ st1 hl (by decide +kernel) (by decide +kernel) k1 i1 s1
  refine .done _ (.inl (.inl ⟨hl.2.2, hB, hR, ?_, ?_⟩))
  · have e := hl.2.1.1
    change (CmpOp.ult.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf)) (BitVec.ofNat 64 1) || CmpOp.eq.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf)) (BitVec.ofNat 64 1)) = false at e
    rw [add64, ← BitVec.ofNat_add, ult64, eq64, ofNat_word (by omega), ofNat_word (by omega), Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not] at e
    obtain ⟨e1, e2⟩ := e
    refine Classical.byContradiction fun hx ↦ e2 ?_
    rw [show eff + perf = 1 by omega]
  · have e := hl.2.1.2.1
    change CmpOp.ult.apply .W64 X (BitVec.ofNat 64 2) = false at e
    rw [ult64, ofNat_word (by omega), ofNat_word (by omega), decide_eq_false_iff_not] at e
    omega

/-- **`IN_TASK` is cleared after the dispatch.** -/
theorem task_clear (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) :
    Stretch k 5258 (fun m ↦ Busy c i σ' lines P d res cb evp sp bytes pv m ∧ reg m .r13 = BitVec.ofNat 64 i ∧ reg m .r12 = BitVec.ofNat 64 (24 * ncols c i) ∧ reg m .rax = itOf c ∧
        Statement.Bus.EsAt (clr (itOf c) m).dmem evp (evalsAt d i))
      (At k 5302 (EvalsCut c i σ' lines P d res cb (evp, ncols c i) sp bytes pv)) := by
  rintro m ⟨h, h13, h12, hax, hv⟩
  have H : HomeC c := he.home hS
  have kc := h.mid.keptC H
  obtain ⟨n0, n1, -, -⟩ := Entry.inp_sizes he h.mid.lt
  let X : BitVec 64 := BitVec.ofNat 64 (ncols c i)
  have hrs : dispT.regions (gh c [itOf c, 0, BitVec.ofNat 64 i, reg m .r15, reg m .rbx, BitVec.ofNat 64 (24 * ncols c i), evp, X]) = frameReg c.m0 :: [(itOf c, 1)] := rfl
  have hbp : reg m .rbp = rspOf c.m0 - 8#64 := h.mid.finals.body.rbp
  refine busy_walk 1 (st := ⟨m, _⟩) H kc h.some hbp hp wDisp hrs ⟨task_seen H h.some, trivial⟩ ⟨trivial, trivial⟩ (fun r hr ↦ (Option.some.inj (hr.symm.trans (by rw [hrs]; rfl)))) rfl rfl
    ⟨h13, rfl, rfl, h12, hax.trans ?_, trivial⟩ ⟨frame_in H hrs (.ofNat ((frame_busy H (by decide)).mp h.mid.len)), frame_in H hrs (.of ((frame_busy H (by decide)).mp h.mid.buf.1) rfl), trivial⟩
    trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) ⟨trivial, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 i1 s1 ↦ ?_⟩, ⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 i1 s1 ↦ .done _ (.inl ⟨hl.2.2, ?_⟩)⟩, trivial⟩
  · show itOf c = itOf c + BitVec.ofInt 64 0
    rw [add_ofInt_zero]
  · have e := hl.2.1.1
    change CmpOp.eq.apply .W64 X (BitVec.ofNat 64 0) = true at e
    rw [eq64, decide_eq_true_eq] at e
    have := congrArg BitVec.toNat e
    rw [ofNat_word (by omega)] at this
    exact absurd this (by show ¬ ncols c i = 0; omega)
  have hz := busy_zero hl (j := 1) (by rw [hrs]; rfl) (by decide +kernel)
  have ceq : ∀ q, st1.data.dmem.get? q = (clr (itOf c) st1.data).dmem.get? q := fun q ↦ by
    by_cases e : q = itOf c
    · rw [e, clr_self, hz]
    · rw [clr_off e]
  have k2 := k1.unset H (by omega) hz
  have s2 : Stay c [] (P.blocks c.a.n ++ evalBlocks res cb (evp, ncols c i) ++ pv.block 1) (clr (itOf c) st1.data) st1.data := stay_eq rfl ceq
  have s := s1.trans s2 fun _ h ↦ h
  refine (h.mid.stay he H s k2 fun _ hb ↦ mid_blocks hb).cut he (tmpl_reg hl (v := .var 21) (by decide +kernel)) (tmpl_reg hl (v := .var 25) (by decide +kernel)) (tmpl_reg hl (v := .var 24) (by decide +kernel))
    (s.word (os := [480]) (by decide) (by decide) h.tables) (es_keep hv ((s.blocks.same (b := (evp, 24 * ncols c i)) ?_ le_rfl).head ?_))
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)))
  · rw [Entry.evals_eq he h.mid.lt h.mid.run, List.length_map]

end

#guard_axioms task_clear
#guard_axioms task_set

end

end ProverAsm.Bus.X64.Table.Prove.Evals
