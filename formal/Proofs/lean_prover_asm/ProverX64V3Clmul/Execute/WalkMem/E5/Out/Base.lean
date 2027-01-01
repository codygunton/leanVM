module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.Lanes
public import ProverX64V3Clmul.Execute.WalkMem.E5.Out.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E5.Out.Model
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): the output's base

After the inlined `keccak_f` (4718, `RoundsDone`), the handler takes the output's base
`cell_at(fp, out)?` (`wBase`): past `MAX_CELLS`, `ExecError::new` for `OutOfMemory` and the error
exit (`oom_exitAt`), `OpPost`'s error branch (`runOp_keccak_base_error`); else on to
`.LBB484_860` (5750) with RCX the base: `base_step`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Out

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E3 (slot_load)
open ProverX64V3Clmul.Execute.WalkMem.E5 (keccakCellAt_ok runOp_keccak_base_error)
open ProverX64V3Clmul.Execute.WalkMem.E5.Pre (RoundsDone kWords cellOf cellParts_eq add_eval
  ult_eval sNone)
open ProverAsm.Model.Execute (Op maxCells keccakOffsets)
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open LeanVM.Semantics (KeccakFlags KeccakState)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {L : Nat}

/-- **The test of the output's base** (4718): `fp + out` in range, at 5750 with the base in RCX; past `MAX_CELLS`, at 5738; `RoundsDone` still, no stop on the way. -/
theorem base_cut (hpl : Placed ExecuteMem.code k) {mo : Vector Nat 4} {tail b8 cap out : Nat} {xs : Vector Nat 2}
    {fl : KeccakFlags} {pb : Nat} {lanes : KeccakState} {s0 : LS} {m0 : MachineData}
    (h0 : On c s0 L m0) {s : LS} {m : MachineData} {st : MachineState}
    (hD : RoundsDone c s0 L m0 (keccakOffsets mo tail b8 cap out xs) fl pb out lanes s m st.data)
    (hpc : st.pc = Host.addrOf (k + 4718)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + if s0.r.fp + out < maxCells then 5750 else 5738) ∧
      RoundsDone c s0 L m0 (keccakOffsets mo tail b8 cap out xs) fl pb out lanes s m st'.data ∧
      (s0.r.fp + out < maxCells → reg st'.data .rcx = BitVec.ofNat 64 (s0.r.fp + out))) st := by
  set offs := keccakOffsets mo tail b8 cap out xs with hoffs
  have hP := hD.done
  have hon := hD.on
  -- The words the walks read: `fp` (`48(%rsp)`), `out` (`2080`), the program (`72`).
  have hfpM : WordAt m.dmem (c.slot 48) 8 s0.r.fp := hP.words (48, 8, s0.r.fp) (by simp [kWords])
  have hfpW := hD.keep (by decide) (by decide) (by decide) hfpM
  have houtW := hD.keep (by decide) (by decide) (by decide) hP.out
  have hfp : s0.r.fp < 2 ^ 64 := E1.wordAt_lt hfpM
  have hfp32 : s0.r.fp < 2 ^ 32 := by
    have := E1.wordAt_lt hon.held.fp; rwa [hP.same.1] at this
  have hout : out < 2 ^ 32 := by
    have := E1.wordAt_lt (hP.ent.offs 7 (by decide)); simpa [offs, keccakOffsets] using this
  -- The base's walk.
  set env := c.env st.data [] [] 0 with henv
  have hwf : env.WFRo := hon.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm : Match env sNone st.data := hon.handler_match (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  have hbase : baseS.eval env = BitVec.ofNat 64 (out + s0.r.fp) :=
    add_eval (slot_load (o := 2080) houtW) (slot_load (o := 48) hfpW) (by omega)
  have hc : baseOut.eval env = !decide (out + s0.r.fp < maxCells) := by
    show (!(SBool.cmp .ult .W64 baseS (.lit 268435456)).eval env) = _
    rw [ult_eval hbase (by omega)]
  obtain ⟨⟨hww0, hrsp0⟩, hww1, hrsp1, hrcx1⟩ := base_leaves
  refine walk_then hpl base_eq hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, hc1, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc1, hpc1⟩ ↦ ?_, trivial⟩
  · have hge : ¬ s0.r.fp + out < maxCells := by
      have h : baseOut.eval env = true := hc1.1
      rw [hc] at h; simp at h; omega
    rw [ite_eq_right hge]
    exact .done _ ⟨hpc1, hD.quiet h0 hwf hm1 hrsp0 hww0, fun h ↦ absurd h hge⟩
  · have hlt : s0.r.fp + out < maxCells := by
      have h : baseOut.eval env = false := hc1.1
      rw [hc] at h; simp at h; omega
    rw [ite_eq_left hlt]
    exact .done _ ⟨hpc1, hD.quiet h0 hwf hm1 hrsp1 hww1, fun _ ↦ (hm1.regs .rcx _ hrcx1).trans (hbase.trans (by rw [Nat.add_comm]))⟩

/-- **The output's base** (4718, `RoundsDone`): `fp + out` past `MAX_CELLS`, `ExecError::new` and
the error exit, `OpPost`'s error branch; else at 5750 `RoundsDone` still, the base in range and in
RCX. -/
theorem base_step (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {mo : Vector Nat 4} {tail b8 cap out : Nat} {xs : Vector Nat 2}
    {fl : KeccakFlags} {pb : Nat} {lanes : KeccakState} {s0 : LS} {m0 : MachineData}
    (h0 : On c s0 L m0) {s : LS} {m : MachineData} {st : MachineState}
    (hD : RoundsDone c s0 L m0 (keccakOffsets mo tail b8 cap out xs) fl pb out lanes s m st.data)
    (hpc : st.pc = Host.addrOf (k + 4718)) {R : MachineState → Prop}
    (herr : ∀ st', OpPost c k s0 L (.keccak mo tail b8 cap out xs fl) m0 st' → R st')
    (hgo : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 5750) →
      RoundsDone c s0 L m0 (keccakOffsets mo tail b8 cap out xs) fl pb out lanes s m st'.data →
      s0.r.fp + out < maxCells → reg st'.data .rcx = BitVec.ofNat 64 (s0.r.fp + out) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  set offs := keccakOffsets mo tail b8 cap out xs with hoffs
  have hP := hD.done
  have hprM : WordAt m.dmem (c.slot 72) 8 c.ph.program.toNat :=
    hP.words (72, 8, c.ph.program.toNat) (by simp [kWords])
  -- The model's cells, as `PushDone` has them.
  have hok : ∀ i < 17, E5.keccakCellAt offs s0.r.fp i = .ok (cellOf offs s0.r.fp i) := fun i hi ↦
    keccakCellAt_ok (cellParts_eq offs i) (hP.inr i hi)
  refine (base_cut hpl h0 hD hpc).bind fun st1 ⟨hpc1, hD1, hrcx⟩ ↦ ?_
  by_cases hlt : s0.r.fp + out < maxCells
  · rw [ite_eq_left hlt] at hpc1
    exact hgo st1 hpc1 hD1 hlt (hrcx hlt)
  · -- Past `MAX_CELLS` (5738): `ExecError::new` and the error exit.
    have hge : maxCells ≤ s0.r.fp + out := Nat.le_of_not_lt hlt
    rw [ite_eq_right hlt] at hpc1
    obtain ⟨lv, hw2, hl2⟩ := bEr_ok
    refine (oom_exitAt hpl hS hbaby (oo := 464) (of := 1024) (by decide) (by decide)
      (.inl (by decide)) (by decide) bE_eq bE_leaf hw2 hl2 hD1.on hpc1
      (prog_load (op := 72) (hD1.keep (by decide) (by decide) (by decide) hprM))
      fun _ hm ↦ hD1.on.pcIs_dx hm bE_dx).mono ?_
    rintro st' (⟨hpc', hkl, s', eb, hon', hstep', herrAt, hfresh, -, -⟩ | hstop)
    · refine herr st' (.inl ⟨fun p hp ↦ (hkl p (.inl hp)).trans (hD1.keeps p hp), .inr (.inr
        ⟨hpc', s', eb, .outOfMemory, hon', Step.trans h0 hD1.on hD1.step hstep', herrAt, hfresh,
          ?_⟩)⟩)
      exact runOp_keccak_base_error _ _ _ _ mo tail b8 cap out xs fl (cellOf offs s0.r.fp) hok
        hP.reads hP.input hge
    · exact herr st' (.inr (hstop.with ⟨_, runOp_keccak_base_error _ _ _ _ mo tail b8 cap out xs fl (cellOf offs s0.r.fp) hok
        hP.reads hP.input hge⟩))

end

#guard_axioms base_step

end ProverX64V3Clmul.Execute.WalkMem.E5.Out
