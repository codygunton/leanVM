module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.Run
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.Walks

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): `Mem::link`

`Cell` with neither cell written: `Mem::link(ma, a2, a3)` (`5259`), then the bumps (`5260`,
`5262`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (u32Arg)

@[expose] public section

variable [Host] {c : Ctx} {s0 s : LS} {L : Nat} {m0 : MachineData} {o1 a2 a3 : Nat}

/-- **`Mem::link(ma, a2, a3)`** at its call (`5259`), the cut's RDI the `Mem`, ESI `a2`, EDX `a3`,
R13 `a2`, R15 `a3`: the bumps (`5262`) with the `Mem` linked. -/
theorem link_step {k : Nat} (hpl : Placed ExecuteMem.code k) (h0 : On c s0 L m0)
    {st : MachineState} (h : ModeRun c s0 L m0 o1 a2 a3 s st.data)
    (hpc : st.pc = Host.addrOf (k + 5259)) (hrdi : reg st.data .rdi = c.ma)
    (h2 : u32Arg st.data .rsi = a2) (h3 : u32Arg st.data .rdx = a3)
    (h13 : reg st.data .r13 = BitVec.ofNat 64 a2) (h15 : reg st.data .r15 = BitVec.ofNat 64 a3)
    (hlink : MemLinkSpec c.rt c.S) (hbaby : BabyBlocksPos) {R : MachineState → Prop}
    (hstop : ∀ st, AtStop st → Eventually (step1 Host.exe) R st)
    (hok : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 5262) → ∀ s' : LS,
      AtTail c s0 L m0 o1 a2 a3 s' st'.data → s'.mem = s.mem.link a2 a3 →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hu : ∀ {m1 : MachineData} {r : Reg64}, (∀ r, r ≠ .rsp → reg m1 r = reg st.data r) →
      r ≠ .rsp → u32Arg m1 r = u32Arg st.data r := fun hr hne ↦ by
    unfold u32Arg; rw [hr _ hne]
  refine h.call (Wc := fun _ ↦ False) (eb := []) (x' := s.mem.link a2 a3) (rt := fun _ _ ↦ True)
    hpl h0 wC5259 (call_leaves _ (by simp)) hpc (hlink s.σ s.hm s.mem s.tb)
    (fun m1 hr hpre ↦ by rw [hr .rdi (by decide), hrdi]; exact hpre)
    (fun m1 m' hr hq ↦ by
      rw [hr .rdi (by decide), hrdi, hu hr (r := .rsi) (by decide), hu hr (r := .rdx) (by decide),
        h2, h3] at hq
      exact hq)
    (fun p hp ↦ hp.elim) hbaby hstop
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
