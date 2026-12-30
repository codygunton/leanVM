module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.Run
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.Walks

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): `Mem::link`

`Cell` with neither cell written: `Mem::link(ma, a2, a3)` (`5259`), then the bumps (`5260`,
`5262`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes

open ProverX64V3Clmul.Runtime (AllocAbort FailStop)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (u32Arg)

@[expose] public section

variable [Host] {c : Ctx} {s0 s : LS} {L : Nat} {m0 : MachineData} {o1 a2 a3 : Nat}

omit [Host] in
/-- `Mem::link`'s pools are among the walk's read-only data. -/
theorem memLinkPools_mem [Kraken.Labels] :
    ∀ r ∈ HashTable.poolRegions memLinkPools, r ∈ roData := by
  intro r hr
  simp only [HashTable.poolRegions, memLinkPools, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false, SegWalk.poolBytes, List.length_append, List.length_replicate] at hr
  rcases hr with rfl | rfl
  · exact List.mem_append_left _ (List.mem_append_right _ (by simp [addrOf]))
  · exact List.mem_append_left _ (List.mem_append_right _ (by simp [addrOf]))

/-- **`Mem::link`'s constant pools at its call** (RSP `R - 8`): the walk's read-only data. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.Held.linkPoolsOk {m : MachineData}
    (H : Held c s m.dmem) (hrsp : rspOf m = c.R - 8#64) :
    LinkPoolsOk s.σ m c.S (memRegions c.ma s.hm s.mem) s.tb := by
  have e8 : rspOf m - BitVec.ofNat 64 c.S = c.R - BitVec.ofNat 64 (c.S + 8) := by
    rw [hrsp, BitVec.ofNat_add]; abel
  refine ⟨H.wconsts.2.2.2.2.2, fun r hr ↦ H.roTable r (memLinkPools_mem r hr), fun r hr ↦ ?_⟩
  have hq := memLinkPools_mem r hr
  refine ⟨⟨(H.roOk r hq).2.1, by rw [e8]; exact H.stack.2.2 r hq, (H.roOk r hq).2.2⟩,
    fun q hqm ↦ (H.ro q ?_ r hq).symm⟩
  exact (regions_perm c s).mem_iff.mpr (List.mem_append_right _ hqm)

/-- **`Mem::link(ma, a2, a3)`** at its call (`5259`), the cut's RDI the `Mem`, ESI `a2`, EDX `a3`,
R13 `a2`, R15 `a3`: the bumps (`5262`) with the `Mem` linked. -/
theorem link_step {k : Nat} (hpl : Placed ExecuteMem.code k) (h0 : On c s0 L m0)
    {st : MachineState} (h : ModeRun c s0 L m0 o1 a2 a3 s st.data)
    (hpc : st.pc = Host.addrOf (k + 5259)) (hrdi : reg st.data .rdi = c.ma)
    (h2 : u32Arg st.data .rsi = a2) (h3 : u32Arg st.data .rdx = a3)
    (h13 : reg st.data .r13 = BitVec.ofNat 64 a2) (h15 : reg st.data .r15 = BitVec.ofNat 64 a3)
    (hlink : MemLinkSpec c.rt c.S) (hlen : ∀ k, (s.mem.links k).length < 2 ^ 59) (hbaby : BabyBlocksPos) {R : MachineState → Prop} {F : Prop}
    (hstop : ∀ st, FailStop F st → Eventually (step1 Host.exe) R st)
    (hok : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 5262) → ∀ s' : LS,
      AtTail c s0 L m0 o1 a2 a3 s' st'.data → s'.mem = s.mem.link a2 a3 →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hu : ∀ {m1 : MachineData} {r : Reg64}, (∀ r, r ≠ .rsp → reg m1 r = reg st.data r) →
      r ≠ .rsp → u32Arg m1 r = u32Arg st.data r := fun hr hne ↦ by
    unfold u32Arg; rw [hr _ hne]
  refine h.call (Wc := fun _ ↦ False) (eb := []) (x' := s.mem.link a2 a3) (rt := fun _ _ ↦ True)
    hpl h0 wC5259 (call_leaves _ (by simp)) hpc (hlink s.σ s.hm s.mem s.tb).at
    (fun m1 hr hrsp1 H1 hpre ↦ by
      rw [hr .rdi (by decide), hrdi]; exact ⟨hpre, H1.linkPoolsOk hrsp1, hlen⟩)
    (fun m1 m' hr hq ↦ by
      rw [hr .rdi (by decide), hrdi, hu hr (r := .rsi) (by decide), hu hr (r := .rdx) (by decide),
        h2, h3] at hq
      exact hq)
    (fun p hp ↦ hp.elim) hbaby (fun _ h ↦ hstop _ (.inl h))
    fun st2 hpc2 σ' hm' tb' hrun _ _ _ _ _ hsaved ↦ ?_
  have H := hrun rfl
  obtain ⟨hwf, hm⟩ := H.run.on.none_match 0
  refine walk_then hpl w5260 hwf ⟨trivial, trivial⟩ hpc2 hm ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
  obtain ⟨hrsp, hw, hrsi, hr13, hr15⟩ := w5260_leaf
  have H3 := H.leaf hwf hm3 hrsp hw (by decide) (by simp) (by decide) (by decide)
  refine hok st3 hpc3 _ (H3.tail ((hm3.regs .rsi _ hrsi).trans (ptr2_eval _ _ _ _)) ?_ ?_) rfl
  · exact (hm3.regs .r13 _ hr13).trans ((hsaved .r13 rfl).trans h13)
  · exact (hm3.regs .r15 _ hr15).trans ((hsaved .r15 rfl).trans h15)

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes
