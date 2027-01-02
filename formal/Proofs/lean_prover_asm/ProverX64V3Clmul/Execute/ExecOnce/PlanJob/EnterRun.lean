module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Enter
public import ProverX64V3Clmul.Runtime.SetupsFrom
public import ProverAsm.Contract.Prove.PoolOf
public meta import ProverX64V3Clmul.Execute.ExecOnce.Disp
public meta import ProverX64V3Clmul.Execute.ExecOnce.DispInit
public meta import ProverX64V3Clmul.Runtime.DispKit.OnceDone
import ProverX64V3Clmul.Shim.ProgramNew.Valid.Facts
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the runs from 244 to the dispatch's lock (262) or its inline path (371)

- `enter_topo`: `TOPOLOGY` not detected: through its setup;
- `enter_ends`, `enter_det`: `TOPOLOGY` detected: the head's walk alone;
- `enter_pool`: from `POOL`'s test (259) to the lock, through `POOL`'s setup if there is no pool;
- **`plan_enter`**: all of them;
- `enter_pool_of`, **`plan_enter_from_of`**: the same with `PoolOf W`: the pool at the lock is that of 244 or the one of the setup, whose address is in `W` (`PoolEndsOf`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverAsm.Contract.Prove (RtMove Source)
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit.X64 (InRegions Scratches PoolReady)
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverX64V3Clmul.Hints (GPowHdr TableMem tableLabel tableBytes)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Execute.ExecOnce.Disp (eoK eoD eoH eoRs lvOf initKr iCuts)

@[expose] public section

/-- **At the lock** (262): the pool is set up, `T ≥ 2` threads, two tasks or more. -/
structure AtLock [Host] (k : Nat) (c : Call) (tb cell : BitVec 64) (off : Nat) (σs : RtState) (ms : MachineData) (n T : Nat) (r1 : RtState)
    (H1 : BitVec 64 → Prop) (d1 : MachineData) (p wp : BitVec 64) (sc : Scratches) (M : BitVec 64 → Prop) (t : Option GPowHdr) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 262)
  n2 : 2 ≤ n
  T2 : 2 ≤ T
  st : HeadS c tb d1 st.data
  voc : VocabSt tb cell off σs ms r1 d1.dmem M t
  mem : ∀ q, H1 q ↔ vocabMem tb M t q
  names : PoolNames r1 tb cell off M d1.dmem T p wp sc

end

public section

set_option Elab.async false in
sym_walk dOnce := run code jt iCuts 259 (onceS 2912)

/-- `POOL`'s test with the pool set up. -/
theorem ok_dOnce : doneOk poolInitLabel initKr 3131 262 (lvOf (run code jt iCuts 259 (onceS 2912))) = true := by
  rw [dOnce]; decide +kernel

section
variable [Kraken.Labels] {rt : Runtime} {c : Call} {tb cell : BitVec 64} {off T : Nat} {σs : RtState} {ms : MachineData} {r : RtState} {H M : BitVec 64 → Prop}
  {d : MachineData} {t : Option GPowHdr} {line : BitVec 64 × Nat}

omit [Kraken.Labels] in
private theorem table_in : Obj.In proveImage (.static (gPowTablesLabel, 56)) ∧ Obj.In proveImage (.static (tableLabel, tableBytes)) := by decide +kernel

/-- **The process's cold state** at a point of the walk with no pool. -/
theorem coldAt_real (h : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H d.dmem) (hv : VocabSt tb cell off σs ms r d.dmem M t)
    (hc : PoolCold r tb cell off M d.dmem) (hl : TlsScratch r 1 (fun _ ↦ tb) off (fun _ ↦ line) d.dmem) : ColdAt proveImage rt r tb off line d :=
  ⟨h.rt, hc.once, hc.std, hv.cellEq ▸ hc.worker, hc.threads, hl, hv.ready.panic, hv.ready.random, h.img.file,
    ⟨h.img.loader.got, h.img.loader.weak, h.img.loader.tls, h.img.loader.scratch, h.img.loader.cxa⟩, h.img.image, h.img.hole⟩

/-- **The kit's facts of the head in this state.** -/
theorem headCold_real (he : Entry c) (hS : 8 ≤ c.S) (hvn : NoWrap (addrOf eoK.vt) (vtableCall + 8))
    (h : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H d.dmem) (hm : ∀ q, H q ↔ vocabMem tb M t q)
    (hl : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → M q) : HeadCold proveImage eoK (eoCtx rt c (eoX tb off T)) r tb off line d where
  it := rfl
  cell := rfl
  main := rfl
  offE := rfl
  w0 := rfl
  fr := kit_frame he hS
  mapped q hq := (h.stk q ((kit_stk he hS).1 hq)).1
  stk q hq := by
    obtain ⟨-, h2, h3, h4⟩ := h.stk q ((kit_stk he hS).1 hq)
    exact ⟨h2, h.img.stk q ((kit_stk he hS).1 hq), fun hx ↦ h3 ((hm q).2 (.inl (.inl (hl q hx)))), h4⟩
  vtSlot := by decide +kernel
  vtNw := hvn

/-- The prover's image is off `TABLE`, and the tables' blocks are live. -/
theorem image_table {S : Nat} {m : MachineData} (h : ImageHere proveImage S r tb off m) (hv : VocabSt tb cell off σs ms r d.dmem M t) {o : Obj} (ho : o ∈ setupObjs)
    {q : BitVec 64} (hq : InRange (o.at tb).1 (o.at tb).2 q) : ¬ TableMem t q := by
  have hn : Obj.static (tableLabel, tableBytes) ≠ o := fun e ↦ (show Obj.static (tableLabel, tableBytes) ∉ setupObjs by decide +kernel) (e ▸ ho)
  rintro (hx | ⟨g, rfl, b, hb, hx⟩)
  · exact obj_disjoint h.link table_in.2 (setupObj_in h.sub ho) hn hx hq
  · exact ((h.image _ (Obj.region (setupObj_in h.sub ho))).2 q hq).2 b (hv.table.2.2.2.2.2.2.2.1 b hb).1 hx

theorem table_live (hv : VocabSt tb cell off σs ms r d.dmem M t) : ∀ b ∈ gPowBlocks d.dmem, b ∈ r.live := fun _ hb ↦
  ProverX64V3Clmul.Shim.ProgramNew.gPowBlocks_live hv.ready.tables hb

/-- No pool, or `T` threads and a pool with names. -/
theorem names_real (hv : VocabSt tb cell off σs ms r d.dmem M t) (ht : TopologyAt T d.dmem) :
    PoolCold r tb cell off M d.dmem ∨ ∃ p wp sc, PoolNames r tb cell off M d.dmem T p wp sc := by
  rcases hv.ready.pool with h | ⟨T', p, wp, sc, h⟩
  · exact .inl h
  · obtain ⟨a, b, h1, h2, -, h3, -⟩ := ht
    obtain ⟨a', b', h1', h2', -, h3', -⟩ := h.2.2.1.1.1
    have e1 : a = a' := h1.2.symm.trans h1'.2
    have e2 : b = b' := h2.2.symm.trans h2'.2
    subst e1 e2 h3 h3'
    exact .inr ⟨p, wp, sc, h⟩

theorem it_offstk (h : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H d.dmem) : ¬ OnStk c (tb + addrOf inTaskDtpoffLabel) := fun hx ↦
  h.img.stk _ hx ⟨_, Obj.region (o := .cell (inTaskDtpoffLabel, 1)) (setupObj_in h.img.sub (by decide +kernel)), ProverAsm.Runtime.inRange_self Nat.one_pos⟩

end

section
variable [Host] {rt : Runtime} {k : Nat} {c : Call} {nc : Nat} {hs : List (Nat × List RHint)} {ctrl : BitVec 64} {N : Nat} {tb cell : BitVec 64} {off : Nat}
  {σs : RtState} {ms : MachineData} {r : RtState} {H : BitVec 64 → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **`enter_topo`, with no pool after it.** -/
theorem enter_topo_cold {Stp : MachineState → Prop} (hset : TopoEnds Stp rt tb) (hp : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N)
    (hvn : NoWrap (addrOf eoK.vt) (vtableCall + 8)) {St : Nat} (hdk : ProverAsm.Runtime.Topo.TopologyInitDfIn (ProverAsm.Runtime.TopologyInitEnd ProverAsm.Runtime.AtStop) rt St tb)
    (hSt : rt.budget ≤ St ∧ St + 8 ≤ c.S) (htopo : TopologyInitSpec rt St tb) (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    (h : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H st.data.dmem) (ht : TopoCold st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ ∃ r1 H1 d1 T, Entered rt c tb off (readyVocab tb cell off σs ms) r H st.data r1 H1 d1 T ∧ PoolUninit d1.dmem ∧
      (AtInlU eoK k (eoCtx rt c (eoX tb off T)) eoRs d1 st' ∨
        AtPoolU eoK eoRs k (eoCtx rt c (eoX tb off T)) 259 ((hs.length + 1023) / 1024) d1 st')) st := by
  have hS : 8 ≤ c.S := by omega
  obtain ⟨M, t, hv, hm⟩ := vocab_iff.1 h.sh
  have hcold : PoolCold r tb cell off M st.data.dmem := by
    rcases hv.ready.pool with hx | ⟨T, p, wp, sc, hx⟩
    · exact hx
    · exact absurd ht (not_topoCold hx.2.2.1.1.1)
  obtain ⟨line, hsc, hline⟩ := hcold.scratch
  have ca := coldAt_real h hv hcold hsc
  have hc : HeadCold proveImage eoK (eoCtx rt c (eoX tb off 0)) r tb off line st.data := headCold_real he hS hvn h hm fun q hq ↦ (hline q hq).1
  have hl := h.img.link
  have hI := h.img.sub
  refine (eo_topo hp he2 hc.it hSt.2 (hset.topoCold (line := line) hSt.1 hdk htopo hl hI) hA
    (headInvT_of_cold ca hl hI hc hv.ready.inTask ht) fun m hk hso hr ↦ coldCall_of_head ca hl hI hc ht hSt.2 hk hso hr).mono fun s1 h1 ↦ ?_
  rcases h1 with h1 | ⟨r1, T, d1, hT, h1⟩
  · exact .inl h1
  obtain ⟨ca1, -, -⟩ := hT.cold ca hl hI hc
  have hio := it_offstk h
  have hlt : T < 2 ^ 64 := by
    obtain ⟨_, _, _, -, -, -, -, -, ⟨-, -, -, -, hlt, -⟩, -⟩ := hT.post
    exact hlt
  obtain ⟨⟨t', hv1, ht1⟩, -⟩ := hT.vocab (rt := rt) eoD.okSl hl hI proveImage_statics hv ca hline hc
    (fun q hq hx ↦ (h.stk q ((kit_stk he hS).1 hq)).2.2.1 ((hm q).2 hx))
    (fun q ⟨g, hg, hq⟩ ↦ image_table h.img hv hg hq) (table_live hv) ca1
  have mv0 := hT.move (tb := tb) eoD.okSl (kit_frame he hS)
  have mv := mv0.mono fun q hq ↦ headWr_of (X := eoX tb off 0) he hS rfl (fun _ ↦ topoG_obj) hq
  have grow : ∀ q, vocabMem tb (fun q ↦ M q ∨ False ∨ NewBytes r r1 q) t' q → H q ∨ Source r st.data (fun _ ↦ False) q := fun q hq ↦ by
    rcases hq with ((hq | hq | ⟨b, hb, hn, hq⟩) | hq) | hq
    · exact .inl ((hm q).2 (.inl (.inl hq)))
    · exact hq.elim
    · exact .inr (mv.new b hb hn q hq)
    · exact .inl ((hm q).2 (.inl (.inr hq)))
    · exact .inl ((hm q).2 (.inr ((ht1 q).1 hq)))
  refine .inr ⟨r1, vocabMem tb (fun q ↦ M q ∨ False ∨ NewBytes r r1 q) t', d1, T, ?_, ca1.once, h1⟩
  have pts : PoolToStart st.data.dmem := ⟨hcold.once, fun hx ↦ not_topoCold hx ht⟩
  have own : OwnScratch r tb off H st.data.dmem line := ⟨hsc, fun q hq ↦ (hm q).2 (.inl (.inl (hq.elim (fun hx ↦ hv.ready.thread q (.inl hx)) fun hx ↦ (hline q hx).1)))⟩
  exact
    { lt := hlt
      topo := hT.inv.pub.topo
      mv := mv
      real := h.move mv ca1.run (vocab_iff.2 ⟨_, t', hv1, fun _ ↦ Iff.rfl⟩) grow
      names := by
        refine ⟨fun q h1 h2 h3 ↦ ?_, fun q hq ↦ ?_, fun b hb ↦ ?_⟩
        · by_cases e : q = tb + addrOf inTaskDtpoffLabel
          · rw [e, zero_byte hv1.ready.inTask, zero_byte hv.ready.inTask]
          · refine mv0.same q fun hx ↦ hx.elim h1 fun hx ↦ ?_
            rcases hx with hx | hx | hx
            · exact h2 ((kit_stk he hS).1 hx)
            · exact e hx
            · exact h3 (.inl (.inl ⟨fun ⟨_, hx⟩ ↦ not_topoCold hx ht, hx⟩))
        · rcases names_cold ca1.once ca1.scratch ⟨T, hT.inv.pub.topo⟩ hq with ⟨-, hx⟩ | ⟨hx, hy⟩
          · exact .inl (.inl (.inr (.inl ⟨pts, hx.imp_right (.imp_right (.imp_right fun hx ↦ ⟨line, own, hx⟩))⟩)))
          · exact .inl (.inr ⟨h.tableCold mv hx, hy⟩)
        · obtain ⟨-, rfl⟩ := frees_cold ca1.once ca1.scratch hb
          exact .inl (.inl ⟨pts, line, own, rfl⟩)
      up := fun q hq ↦ ((hm q).1 hq).imp (Or.imp_left .inl) (ht1 q).2
      grow := grow
      acct := fun b hb ↦ by
        by_cases hb' : b ∈ r.live
        · exact .inl hb'
        · exact .inr fun q hq ↦ .inl (.inl (.inr (.inr ⟨b, hb, hb', hq⟩)))
      topoS := fun hc ↦ absurd ht hc
      words := fun _ hT ↦ absurd ht (not_topoCold hT)
      frame := fun o h1 h2 ↦ by
        obtain ⟨a1, a2, a3, a4⟩ := frame_hi (rt := rt) (X := eoX tb off 0) he hS h1 h2
        have hs := (kit_stk (rt := rt) (X := eoX tb off 0) he hS).1 ((kit_frame he hS).frame_stk a1)
        obtain ⟨b1, b2, -, -⟩ := h.stk _ hs
        refine hT.same _ fun hx ↦ ?_
        rcases hx with ⟨hx | hx | hx, -⟩ | hx | hx | hx | hx
        · exact hio (by have hx : c.fr.base + BitVec.ofNat 64 o = tb + addrOf inTaskDtpoffLabel := hx; exact hx ▸ hs)
        · exact a2 hx
        · exact a3 hx
        · exact a4 hx
        · obtain ⟨o, ho, hq⟩ := topoG_obj hx
          exact h.img.stk _ hs ⟨_, Obj.region (setupObj_in hI ho), hq⟩
        · exact b2 hx
        · exact isNone_absurd b1 hx
      regs := hT.regs
      df := hT.df }

/-- **`TOPOLOGY` not detected**: through its setup to the inline path or to `POOL`'s test. -/
theorem enter_topo {Stp : MachineState → Prop} (hset : TopoEnds Stp rt tb) (hp : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N)
    (hvn : NoWrap (addrOf eoK.vt) (vtableCall + 8)) {St : Nat} (hdk : ProverAsm.Runtime.Topo.TopologyInitDfIn (ProverAsm.Runtime.TopologyInitEnd ProverAsm.Runtime.AtStop) rt St tb)
    (hSt : rt.budget ≤ St ∧ St + 8 ≤ c.S) (htopo : TopologyInitSpec rt St tb) (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    (h : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H st.data.dmem) (ht : TopoCold st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ ∃ r1 H1 d1 T, Entered rt c tb off (readyVocab tb cell off σs ms) r H st.data r1 H1 d1 T ∧
      (AtInlU eoK k (eoCtx rt c (eoX tb off T)) eoRs d1 st' ∨
        AtPoolU eoK eoRs k (eoCtx rt c (eoX tb off T)) 259 ((hs.length + 1023) / 1024) d1 st')) st :=
  (enter_topo_cold hset hp he he2 hvn hdk hSt htopo hA h ht).mono fun _ h ↦ h.imp_right fun ⟨r1, H1, d1, T, h1, _, h2⟩ ↦ ⟨r1, H1, d1, T, h1, h2⟩

/-- **`TOPOLOGY` detected**: the head's walk writes only the frame and `IN_TASK`; the inline path has fewer than two tasks or threads. -/
theorem enter_ends (hp : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N) (hS : 8 ≤ c.S) (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    (h : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H st.data.dmem) {T : Nat} (ht : TopologyAt T st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ (AtInlU eoK k (eoCtx rt c (eoX tb off T)) eoRs st.data st' ∧ ((hs.length + 1023) / 1024 < 2 ∨ T % 2 ^ 64 < 2)) ∨
        AtPoolU eoK eoRs k (eoCtx rt c (eoX tb off T)) 259 ((hs.length + 1023) / 1024) st.data st') st := by
  obtain ⟨M, t, hv, -⟩ := vocab_iff.1 h.sh
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8⟩ := eo_headRegs (rt := rt) (X := eoX tb off T) he2 rfl hA rfl rfl fun _ _ ↦ rfl
  have hfr := kit_frame (rt := rt) (X := eoX tb off T) he hS
  have hs : ∀ q, InRange (eoCtx rt c (eoX tb off T)).base eoK.fsz q → OnStk c q := fun q hq ↦ (kit_stk he hS).1 (hfr.frame_stk hq)
  have obj : ∀ {o : Obj}, o ∈ setupObjs → ∀ q, InRange (o.at tb).1 (o.at tb).2 q → ¬ OnStk c q := fun ho q hq hx ↦
    h.img.stk q hx ⟨_, Obj.region (setupObj_in h.img.sub ho), hq⟩
  have hnw := h.img.link.noWrap (Obj.region (setupObj_in h.img.sub (o := .static (topologyLabel, 24)) (by decide +kernel)))
  exact head_endsU eoH hp
    { pc := hA.pc
      rsp := h1
      it := h2
      cnt := h3
      nLt := h4
      df := h5
      nt := h8
      regs := h6
      fr := hfr
      frMapped := fun i hi ↦ (h.stk _ (hs _ (ProverAsm.Runtime.inRange_add hi))).1
      frIt := fun q hq e ↦ it_offstk h (show OnStk c (tb + addrOf inTaskDtpoffLabel) by have e : q = tb + addrOf inTaskDtpoffLabel := e; exact e ▸ hs q hq)
      frTopo := fun q hq hx ↦ obj (o := .static (topologyLabel, 24)) (by decide +kernel) q (Nat.lt_of_lt_of_le hx (show topoBytes ≤ 24 by decide)) (hs q hq)
      topo := ht
      inTask := hv.ready.inTask
      topoNw := by
        have : (addrOf topologyLabel).toNat + 24 ≤ 2 ^ 64 := hnw
        unfold NoWrap topoBytes
        omega
      itStatics := fun hx ↦ by
        have hit := setupObj_in h.img.sub (o := .cell (inTaskDtpoffLabel, 1)) (by decide +kernel)
        have key : ∀ {o : Obj}, o ∈ setupObjs → .cell (inTaskDtpoffLabel, 1) ≠ o → ¬ InRange (o.at tb).1 (o.at tb).2 (tb + addrOf inTaskDtpoffLabel) := fun ho hne ↦
          obj_disjoint h.img.link hit (setupObj_in h.img.sub ho) hne (ProverAsm.Runtime.inRange_self Nat.one_pos)
        rcases hx with hx | hx | hx
        · exact key (o := .static (topologyLabel, 24)) (by decide +kernel) nofun (Nat.lt_of_lt_of_le hx (show topoBytes ≤ 24 by decide))
        · exact key (o := .static (poolLabel, 16)) (by decide +kernel) nofun (Nat.lt_of_lt_of_le hx (show poolStaticBytes ≤ 16 by decide))
        · exact key (o := .static (globalPanicCountLabel, 8)) (by decide +kernel) nofun hx }

/-- `enter_ends`, without the inline path's reason. -/
theorem enter_det (hp : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N) (hS : 8 ≤ c.S) (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    (h : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H st.data.dmem) {T : Nat} (ht : TopologyAt T st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ AtInlU eoK k (eoCtx rt c (eoX tb off T)) eoRs st.data st' ∨
        AtPoolU eoK eoRs k (eoCtx rt c (eoX tb off T)) 259 ((hs.length + 1023) / 1024) st.data st') st :=
  (enter_ends hp he he2 hS hA h ht).mono fun _ h ↦ h.imp_left And.left

/-- **`enter_pool` with the address of the pool**: the pool at the lock is in `W`, if so is the one at the head, if there is one, and a new one. -/
theorem enter_pool_of {W : BitVec 64 → Prop} {Stp : MachineState → Prop} (hset : PoolEndsOf W Stp rt tb off) (hp : Placed code k) (he : Entry c)
    (hvn : NoWrap (addrOf eoK.vt) (vtableCall + 8)) {Sp : Nat} (hdk : ProverX64V3Clmul.DispKit.PoolInitEnds rt Sp tb off) (hSp : rt.budget ≤ Sp ∧ Sp + 8 ≤ c.S)
    (hpool : PoolInitSpec rt Sp tb off) {d : MachineData} (h : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H d.dmem) {T n : Nat} (hlt : T < 2 ^ 64)
    (ht : TopologyAt T d.dmem) (hP : AtPoolU eoK eoRs k (eoCtx rt c (eoX tb off T)) 259 n d st) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ ∃ r1 H1 d1, Entered rt c tb off (readyVocab tb cell off σs ms) r H d r1 H1 d1 T ∧ (PoolOf W d.dmem → PoolOf W d1.dmem) ∧
      ∃ p wp sc M t, AtLock k c tb cell off σs ms n T r1 H1 d1 p wp sc M t st') st := by
  have hS : 8 ≤ c.S := by omega
  obtain ⟨M, t, hv, hm⟩ := vocab_iff.1 h.sh
  have hio := it_offstk h
  have hl := h.img.link
  have hI := h.img.sub
  have h2 : 2 ≤ T := hP.T2
  rcases names_real hv ht with hcold | ⟨p, wp, sc, names⟩
  · obtain ⟨line, hsc, hline⟩ := hcold.scratch
    have ca := coldAt_real h hv hcold hsc
    have hc : HeadCold proveImage eoK (eoCtx rt c (eoX tb off T)) r tb off line d := headCold_real he hS hvn h hm fun q hq ↦ (hline q hq).1
    refine (poolSetup_step_of hp (lv := lvOf (run code jt Disp.iCuts 259 (onceS 2912))) (lv' := lvOf (run code jt [262] 3131 (callS 2912)))
      (Disp.dIni.trans (by rw [Disp.dIni]; rfl)) Disp.ok_dIni (Disp.dIniB.trans (by rw [Disp.dIniB]; rfl)) Disp.ok_dIniB Disp.ok_initKr eoD.okSl eoD.okHs hSp.2
      (hset.run hSp.1 hpool hdk) (headInvU_of_cold ca hl hI hc hv.ready.inTask ht) (poolSetupHead_of_cold ca hl hI hc ht hlt) hP).mono fun s1 h1 ↦ ?_
    rcases h1 with h1 | ⟨r1, p, wp, d1, hT, hWp, h1⟩
    · exact .inl h1
    obtain ⟨M', ⟨t', hv1, ht1⟩, names, hg, hu, ha, -⟩ := hT.vocab (rt := rt) rfl eoD.okSl hl hI proveImage_statics hv ca hline hc
      (fun q hq hx ↦ (h.stk q ((kit_stk he hS).1 hq)).2.2.1 ((hm q).2 hx)) (fun q ⟨g, hg, hq⟩ ↦ image_table h.img hv hg hq) (table_live hv) h2 hlt ht
    have mv0 := hT.move eoD.okSl (kit_frame he hS) fun q hq ↦ hq.elim (fun hq ↦ (h.stk q ((kit_stk he hS).1 hq)).1) fun hq ↦ by
      subst hq
      exact BarFix.mapped hv.ready.inTask.1 (ProverAsm.Runtime.inRange_self Nat.one_pos)
    have mv := mv0.mono fun q hq ↦ headWr_of (X := eoX tb off T) he hS rfl
        (fun _ hx ↦ (poolW_obj (T := T) (ca.main ▸ hx)).imp fun _ hx ↦ ⟨hx.1, hx.2.2⟩) hq
    have grow : ∀ q, vocabMem tb M' t' q → H q ∨ Source r d (fun _ ↦ False) q := fun q hq ↦ by
      rcases hq with (hq | hq) | hq
      · exact (hg q hq).imp_left fun hq ↦ (hm q).2 (.inl (.inl hq))
      · exact .inl ((hm q).2 (.inl (.inr hq)))
      · exact .inl ((hm q).2 (.inr ((ht1 q).1 hq)))
    have real := h.move mv hT.inv.rt (vocab_iff.2 ⟨_, t', hv1, fun _ ↦ Iff.rfl⟩) grow
    refine .inr ⟨r1, vocabMem tb M' t', d1, ?_, fun _ ↦ .of_ready names.2.2.1 h2 hWp, p, wp, _, M', t', h1.pc, h1.n2, h2,
      .of_t (X := (initCtx (eoCtx rt c (eoX tb off T)) p wp r1.tls).X) he hS rfl hio h1 (fun q hq hs ↦ (real.stk q hs).2.2.1 (.inl (.inl (names.2.2.2.2 q (.inl hq)).1))),
      hv1, fun _ ↦ Iff.rfl, names⟩
    have offO : ∀ q, (∃ o ∈ setupObjs, InRange (o.at tb).1 (o.at tb).2 q) → ¬ OnStk c q := fun q ⟨o, ho, hq⟩ hs ↦
      h.img.stk _ hs ⟨_, Obj.region (setupObj_in hI ho), hq⟩
    exact
      { lt := hlt
        topo := hT.inv.pub.topo
        words := fun _ ht' ↦ ⟨topologyAt_unique ht ht' ▸ hT.inv.pub.topo, fun _ _ _ hp ↦ absurd hcold.once hp.not_uninit⟩
        mv := mv
        real := real
        names := by
          have pts : PoolToStart d.dmem := ⟨hcold.once, fun hx ↦ by have := topologyAt_unique hx ht; omega⟩
          have own : OwnScratch r tb off H d.dmem line :=
            ⟨hsc, fun q hq ↦ (hm q).2 (.inl (.inl (hq.elim (fun hx ↦ hv.ready.thread q (.inl hx)) fun hx ↦ (hline q hx).1)))⟩
          have cold : ∀ {q}, InRange (addrOf poolLabel) 16 q ∨ InStatics (spawnStatics tb) q ∨ StartStatic q ∨ InScratch (scratchCell tb off) line q →
              (readyVocab tb cell off σs ms).writes r d.dmem H q := fun hx ↦
            .inl (.inr (.inl ⟨pts, hx.imp_right (.imp_right (.imp_right fun hx ↦ ⟨line, own, hx⟩))⟩))
          obtain ⟨S, m, m', -, -, -, hk, -, hpost, -⟩ := hT.post
          obtain ⟨-, hmain, -, -, -, -, -, -, hfr, -, hw, -⟩ := hpost
          have fresh : ∀ {q}, r.own q ∨ (m.dmem.get? q).isNone → Source r d (fun _ ↦ False) q := fun hx ↦ hx.imp_right fun hx ↦ .inl (isNone_of_kept hk hx)
          refine ⟨fun q h1 h2 h3 ↦ ?_, fun q hq ↦ ?_, fun b hb ↦ ?_⟩
          · by_cases e : q = tb + addrOf inTaskDtpoffLabel
            · rw [e, zero_byte hv1.ready.inTask, zero_byte hv.ready.inTask]
            · refine mv0.same q fun hx ↦ hx.elim h1 fun hx ↦ ?_
              rcases hx with hx | hx | hx
              · exact h2 ((kit_stk he hS).1 hx)
              · exact e hx
              · have hx : PoolWrites tb T q := ca.main ▸ hx
                exact h3 (cold (hx.imp_right fun hx ↦ .inl hx.2))
          · rcases names_warm names.2.2.1 names.2.1 h2 hq with hx | (⟨i, h0, hi, hx | ⟨l, hl', hx⟩⟩ | ⟨i, h0, hi, hx⟩) | hx | ⟨i, hi, hx⟩ | ⟨hx, hy⟩
            · exact .inr ((hT.fresh q hx).imp_right .inl)
            · exact .inr (fresh (hfr q (.inr ⟨i, h0, hi, hx⟩)).1)
            · exact .inr (fresh ((hw i h0 hi).2.2.1 q (.inr ⟨h0, l, hl', hx⟩)).1)
            · exact .inr (fresh ((hw i h0 hi).2.2.1 q (.inl hx)).1)
            · exact .inl (cold (.inr (.inr (.inl hx))))
            · rcases Nat.eq_zero_or_pos i with rfl | h0
              · have hx : InScratch (scratchCell (r1.tls 0) off) line q := hx
                rw [hmain, ca.main] at hx
                exact .inl (cold (.inr (.inr (.inr hx))))
              · rcases hx with hx | hx
                · exact .inr (fresh ((hw i h0 hi).2.1 q hx).1)
                · have hx : InRange (lineBlock (if i = 0 then line else scratchEmpty)).1 (lineBlock (if i = 0 then line else scratchEmpty)).2 q := hx
                  rw [ite_eq_right (by omega)] at hx
                  exact absurd hx (Nat.not_lt_zero _)
            · exact .inl (.inr ⟨h.tableCold mv hx, hy⟩)
          · obtain ⟨i, hi, rfl⟩ := frees_warm names.2.2.1 names.2.1 h2 hb
            rcases Nat.eq_zero_or_pos i with rfl | h0
            · exact .inl (.inl ⟨pts, line, own, rfl⟩)
            · refine .inr fun j hj ↦ ?_
              have hj : j < (lineBlock (if i = 0 then line else scratchEmpty)).2 := hj
              rw [ite_eq_right (by omega)] at hj
              exact absurd hj (Nat.not_lt_zero _)
        up := fun q hq ↦ ((hm q).1 hq).imp (Or.imp_left (hu q)) (ht1 q).2
        grow := grow
        acct := fun b hb ↦ (ha b hb).imp_right fun hx q hq ↦ .inl (.inl (hx q hq))
        topoS := fun _ q hq ↦ by
          have htop : Obj.static (topologyLabel, 24) ∈ setupObjs := by decide +kernel
          have hx := (h.img.image _ (Obj.region (setupObj_in hI htop)))
          have hq : InRange (Obj.at tb (.static (topologyLabel, 24))).1 24 q := hq
          have stk : ¬ OnStk c q := offO q ⟨_, htop, hq⟩
          refine hT.same q fun hw ↦ ?_
          rcases hw with ⟨hw, hn⟩ | hw | hw | hw | hw
          · exact (headW_stk (kit_frame he hS) eoD.okSl hw).elim hn fun hw ↦ stk ((kit_stk he hS).1 hw)
          · exact stk ((kit_stk (rt := rt) (X := eoX tb off T) he hS).1 ((kit_frame he hS).out_stack hw).1)
          · obtain ⟨o, ho, hne, hin⟩ := poolW_obj (T := T) (ca.main ▸ hw)
            exact obj_disjoint hl (setupObj_in hI htop) (setupObj_in hI ho) hne.symm hq hin
          · exact (hx.2 q hq).1 hw
          · exact isNone_absurd (BarFix.mapped hx.1 hq) hw
        frame := fun o h1 h2 ↦ by
          obtain ⟨a1, a2, a3, a4⟩ := frame_hi (rt := rt) (X := eoX tb off T) he hS h1 h2
          have hs := (kit_stk (rt := rt) (X := eoX tb off T) he hS).1 ((kit_frame he hS).frame_stk a1)
          obtain ⟨b1, b2, -, -⟩ := h.stk _ hs
          refine hT.same _ fun hx ↦ ?_
          rcases hx with ⟨hx | hx | hx, -⟩ | hx | hx | hx | hx
          · exact hio (by have hx : c.fr.base + BitVec.ofNat 64 o = tb + addrOf inTaskDtpoffLabel := hx; exact hx ▸ hs)
          · exact a2 hx
          · exact a3 hx
          · exact a4 hx
          · exact offO _ ((poolW_obj (T := T) (ca.main ▸ hx)).imp fun _ hx ↦ ⟨hx.1, hx.2.2⟩) hs
          · exact b2 hx
          · exact isNone_absurd b1 hx
        regs := hT.regs
        df := hT.df }
  · -- the pool is set up
    have hst : HeadS c tb d st.data := .of_u (X := eoX tb off T) he hS rfl hio hP.rsp hP.df hP.keep hP.regs
    have pin : Obj.static (poolLabel, 16) ∈ setupObjs := by decide +kernel
    have hpb : ∀ q, InRange (addrOf poolLabel) 16 q → ¬ OnStk c q ∧ (d.dmem.get? q).isSome ∧ st.data.dmem.get? q = d.dmem.get? q := fun q hq ↦ by
      have hr := Obj.region (tb := tb) (setupObj_in hI pin)
      have ho : ¬ OnStk c q := fun hs ↦ h.img.stk q hs ⟨_, hr, hq⟩
      refine ⟨ho, BarFix.mapped (h.img.image _ hr).1 hq, hst.same q ho fun e ↦ ?_⟩
      exact obj_disjoint hl (setupObj_in hI pin) (setupObj_in hI (o := .cell (inTaskDtpoffLabel, 1)) (by decide +kernel)) nofun hq
        (e ▸ ProverAsm.Runtime.inRange_self Nat.one_pos)
    have hnw : NoWrap (addrOf poolLabel) 12 := by
      have : (addrOf poolLabel).toNat + 16 ≤ 2 ^ 64 := hl.noWrap (Obj.region (tb := tb) (setupObj_in hI pin))
      unfold NoWrap
      omega
    have hfr := kit_frame (rt := rt) (X := eoX tb off T) he hS
    have hs : ∀ q, InRange (c.fr.base - 8#64) 2912 q → OnStk c q := fun q hq ↦ (kit_stk (rt := rt) (X := eoX tb off T) he hS).1 (hfr.frame_stk hq)
    have hon : WordAt d.dmem (addrOf poolLabel + BitVec.ofNat 64 8) 4 0 := (names.2.2.1.1.2.1 h2).pool.2.1
    refine (once_step hp (lv := lvOf (run code jt Disp.iCuts 259 (onceS 2912))) (dOnce.trans (by rw [dOnce]; rfl)) ok_dOnce
      (base := c.fr.base - 8#64) hfr.frame_nw hP.pc hP.rsp (fun i hi ↦ hst.kept _ (h.stk _ (hs _ (ProverAsm.Runtime.inRange_add hi))).1) hnw
      (fun i hi ↦ hst.kept _ (hpb _ (ProverAsm.Runtime.inRange_add (by omega))).2.1)
      (ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ (hpb _ (ProverAsm.Runtime.inRange_add (by omega))).1 (hs _ hin))
      (hon.of_agree fun i hi ↦ (hpb _ (by rw [ProverAsm.Runtime.add_ofNat_add]; exact ProverAsm.Runtime.inRange_add (by omega))).2.2)).mono fun s1 h1 ↦ ?_
    obtain ⟨a1, a2, a3, a4, a5⟩ := h1
    exact .inr ⟨r, H, d, .refl h hlt ht, id, p, wp, sc, M, t, a1, hP.n2, h2,
      { rsp := a2.trans (kit_rsp c)
        df := a5.trans hst.df
        kept := fun q hq ↦ by rw [a3]; exact hst.kept q hq
        same := fun q h1 h2 ↦ (a3 q).trans (hst.same q h1 h2)
        it := (a3 _).trans hst.it
        frame := fun o h1 h2 ↦ (a3 _).trans (hst.frame o h1 h2)
        slot := hst.slot.of_agree fun i _ ↦ a3 _
        regs := fun x hx ↦ (a4 x hx).trans (hst.regs x hx) }, hv, hm, names⟩

/-- **From `POOL`'s test to the lock**, through `POOL`'s setup if there is no pool. -/
theorem enter_pool {Stp : MachineState → Prop} (hset : PoolEnds Stp rt tb off) (hp : Placed code k) (he : Entry c)
    (hvn : NoWrap (addrOf eoK.vt) (vtableCall + 8)) {Sp : Nat} (hdk : ProverX64V3Clmul.DispKit.PoolInitEnds rt Sp tb off) (hSp : rt.budget ≤ Sp ∧ Sp + 8 ≤ c.S)
    (hpool : PoolInitSpec rt Sp tb off) {d : MachineData} (h : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H d.dmem) {T n : Nat} (hlt : T < 2 ^ 64)
    (ht : TopologyAt T d.dmem) (hP : AtPoolU eoK eoRs k (eoCtx rt c (eoX tb off T)) 259 n d st) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ ∃ r1 H1 d1, Entered rt c tb off (readyVocab tb cell off σs ms) r H d r1 H1 d1 T ∧
      ∃ p wp sc M t, AtLock k c tb cell off σs ms n T r1 H1 d1 p wp sc M t st') st :=
  (enter_pool_of (W := fun _ ↦ True) ⟨fun hS hs hc ↦ (hset.run hS hs hc).of_true⟩ hp he hvn hdk hSp hpool h hlt ht hP).mono fun _ h ↦ h.imp_right fun ⟨r1, H1, d1, h1, _, h2⟩ ↦ ⟨r1, H1, d1, h1, h2⟩

/-- **`plan_enter_from` with the address of the pool** (`enter_pool_of`). -/
theorem plan_enter_from_of {W : BitVec 64 → Prop} {Stp : MachineState → Prop} (hsT : TopoCold st.data.dmem → TopoEnds Stp rt tb) (hsP : PoolEndsOf W Stp rt tb off) (hp : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N)
    (hvn : NoWrap (addrOf eoK.vt) (vtableCall + 8)) {St Sp : Nat} (hdk : ProverX64V3Clmul.DispKit.SetupsDf rt St Sp tb off)
    (hSt : rt.budget ≤ St ∧ St + 8 ≤ c.S) (hSp : rt.budget ≤ Sp ∧ Sp + 8 ≤ c.S) (htopo : TopologyInitSpec rt St tb) (hpool : PoolInitSpec rt Sp tb off)
    (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st) (h : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ ∃ r1 H1 d1 T, Entered rt c tb off (readyVocab tb cell off σs ms) r H st.data r1 H1 d1 T ∧ (PoolOf W st.data.dmem → PoolOf W d1.dmem) ∧
      ((st'.pc = Host.addrOf (k + 371) ∧ HeadS c tb d1 st'.data) ∨
        ∃ p wp sc M t, AtLock k c tb cell off σs ms ((hs.length + 1023) / 1024) T r1 H1 d1 p wp sc M t st')) st := by
  have hS : 8 ≤ c.S := by omega
  have next : ∀ {r1 : RtState} {H1 : BitVec 64 → Prop} {d1 : MachineData} {T : Nat} {s1 : MachineState},
      Entered rt c tb off (readyVocab tb cell off σs ms) r H st.data r1 H1 d1 T → (PoolOf W st.data.dmem → PoolOf W d1.dmem) → (AtInlU eoK k (eoCtx rt c (eoX tb off T)) eoRs d1 s1 ∨
        AtPoolU eoK eoRs k (eoCtx rt c (eoX tb off T)) 259 ((hs.length + 1023) / 1024) d1 s1) →
      Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ ∃ r1 H1 d1 T, Entered rt c tb off (readyVocab tb cell off σs ms) r H st.data r1 H1 d1 T ∧ (PoolOf W st.data.dmem → PoolOf W d1.dmem) ∧
        ((st'.pc = Host.addrOf (k + 371) ∧ HeadS c tb d1 st'.data) ∨
          ∃ p wp sc M t, AtLock k c tb cell off σs ms ((hs.length + 1023) / 1024) T r1 H1 d1 p wp sc M t st')) s1 := by
    intro r1 H1 d1 T s1 E go hx
    rcases hx with hx | hx
    · exact .done _ (.inr ⟨r1, H1, d1, T, E, go, .inl ⟨hx.pc, .of_u (X := eoX tb off T) he hS rfl (it_offstk E.real) hx.rsp hx.df hx.keep hx.regs⟩⟩)
    · exact (enter_pool_of hsP hp he hvn hdk.2 hSp hpool E.real E.lt E.topo hx).mono fun s2 h2 ↦ h2.imp_right fun ⟨r2, H2, d2, E2, go2, hy⟩ ↦
        ⟨r2, H2, d2, T, E.trans h.rt.2.1 E2, fun h ↦ go2 (go h), .inr hy⟩
  obtain ⟨M, t, hv, -⟩ := vocab_iff.1 h.sh
  rcases hv.ready.topology with ht | ⟨T, hlt, ht⟩
  · refine (enter_topo_cold (hsT ht) hp he he2 hvn hdk.1 hSt htopo hA h ht).bind fun s1 h1 ↦ ?_
    rcases h1 with h1 | ⟨r1, H1, d1, T, E, hu, h1⟩
    · exact .done _ (.inl h1)
    · exact next E (fun _ ↦ .of_uninit hu) h1
  · exact (enter_det hp he he2 hS hA h ht).bind fun s1 h1 ↦ next (.refl h hlt ht) id h1

/-- **From 244 to the dispatch's lock or its inline path**, or to a stop of a setup. `TOPOLOGY`'s stops are asked only if it is not set at 244 (`hsT`). -/
theorem plan_enter_from {Stp : MachineState → Prop} (hsT : TopoCold st.data.dmem → TopoEnds Stp rt tb) (hsP : PoolEnds Stp rt tb off) (hp : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N)
    (hvn : NoWrap (addrOf eoK.vt) (vtableCall + 8)) {St Sp : Nat} (hdk : ProverX64V3Clmul.DispKit.SetupsDf rt St Sp tb off)
    (hSt : rt.budget ≤ St ∧ St + 8 ≤ c.S) (hSp : rt.budget ≤ Sp ∧ Sp + 8 ≤ c.S) (htopo : TopologyInitSpec rt St tb) (hpool : PoolInitSpec rt Sp tb off)
    (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st) (h : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ ∃ r1 H1 d1 T, Entered rt c tb off (readyVocab tb cell off σs ms) r H st.data r1 H1 d1 T ∧
      ((st'.pc = Host.addrOf (k + 371) ∧ HeadS c tb d1 st'.data) ∨
        ∃ p wp sc M t, AtLock k c tb cell off σs ms ((hs.length + 1023) / 1024) T r1 H1 d1 p wp sc M t st')) st :=
  (plan_enter_from_of (W := fun _ ↦ True) hsT ⟨fun hS hs hc ↦ (hsP.run hS hs hc).of_true⟩ hp he he2 hvn hdk hSt hSp htopo hpool hA h).mono fun _ h ↦ h.imp_right fun ⟨r1, H1, d1, T, h1, _, h2⟩ ↦ ⟨r1, H1, d1, T, h1, h2⟩

/-- **From 244 to the dispatch's lock or its inline path**, or to a stop of a setup. -/
theorem plan_enter {Stp : MachineState → Prop} (hset : SetupStops Stp rt tb off) (hp : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N)
    (hvn : NoWrap (addrOf eoK.vt) (vtableCall + 8)) {St Sp : Nat} (hdk : ProverX64V3Clmul.DispKit.SetupsDf rt St Sp tb off)
    (hSt : rt.budget ≤ St ∧ St + 8 ≤ c.S) (hSp : rt.budget ≤ Sp ∧ Sp + 8 ≤ c.S) (htopo : TopologyInitSpec rt St tb) (hpool : PoolInitSpec rt Sp tb off)
    (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st) (h : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ ∃ r1 H1 d1 T, Entered rt c tb off (readyVocab tb cell off σs ms) r H st.data r1 H1 d1 T ∧
      ((st'.pc = Host.addrOf (k + 371) ∧ HeadS c tb d1 st'.data) ∨
        ∃ p wp sc M t, AtLock k c tb cell off σs ms ((hs.length + 1023) / 1024) T r1 H1 d1 p wp sc M t st')) st :=
  plan_enter_from (fun _ ↦ hset.topoEnds) hset.poolEnds hp he he2 hvn hdk hSt hSp htopo hpool hA h

end

end

#guard_axioms plan_enter_from_of
#guard_axioms plan_enter_from
#guard_axioms plan_enter

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
