module

public import ProverX64V3Clmul.Execute.WalkMem.Head
public import ProverX64V3Clmul.Execute.WalkMem.ErrCall

/-!
# `walk::<Mem>`'s loop head: its errors (x86-64)

The head fails twice: `HaltOutsideMain` (`.LBB484_1165`, the pc past `ending_pc`, `ExecError::new`
returning to 8018) and `StepLimit` (`.LBB484_1158`, the step count at the limit, returning to
7951). Both then copy the error to the result (`.LBB484_1056`) and take the error exit
(`.LBB484_1099`, 7658). `head_err`: from the loop's state at the call, with the model's walk
failing there, `ErrSt` (or a stop), as a handler's error path (`On.errNewPre`, `On.of_errNew`,
`ErrAt.of_copy`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec ErrNewPost NewErrAt errBytes faultBytes
  execErrorNewLabel)
open ProverX64V3Clmul.Execute.SegRun (ErrAt ErrIs walkResBytes)
open ProverAsm.Model.Execute (walk ExecError)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {a : Start} {L : Nat}

/-- **A head's error**: from the loop's state `s` at `m0` (`HeadCore`), a walk's leaf at
`ExecError::new`'s call, returning to `i`: `out` the slot `144` (RDI), the fault the slot `464`
(RCX) whose tag `t` (not `5`) the leaf wrote, the program from the slot `40` (RSI), the leaf's
other writes in `lim` (frame bytes or the `Mem`'s scratch, none `Held` reads, none a fixed local),
EDX the pc of the model's error `e`, `t` its fault's tag.
From `i` the walk `hw'` copies the error to the result and reaches the error exit. With the model's
walk failing with `e` at `s`: `ErrSt`, or a stop. -/
theorem head_err (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {s : LS} {m0 : MachineData} (H : HeadCore c a L s m0)
    {ex : List Region} {ro : List Nat} {i : Nat}
    (hwf : (c.env m0 ex ro (Host.addrOf (k + i)).toBitVec).WFRo) {S : SState} {st1 : MachineState}
    (hm1 : Match (c.env m0 ex ro (Host.addrOf (k + i)).toBitVec) S st1.data)
    (hpc1 : st1.pc = Kraken.Labels.label! execErrorNewLabel)
    (hret1 : retOf st1.data = Host.addrOf (k + i))
    (hrdi1 : S.reg .rdi = some (.ptr 0 152)) (hrcx1 : S.reg .rcx = some (.ptr 0 472))
    (hrsi1 : S.reg .rsi = some (.load 0 48 8)) (hrsp1 : S.reg .rsp = some (.ptr 0 0))
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hW : ∀ p, limW (c.env m0 ex ro (Host.addrOf (k + i)).toBitVec) lim p →
      (InRange (c.R - 8#64) frameBytes p ∨ c.memScratch p) ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p)
    {t : Nat} (ht : t < 2 ^ 32) (htag : ∀ j < 4, findWrite 0 (472 + j) S.mem = some (.lit t, j))
    (h5 : t ≠ 5) {S' : SState}
    (hw' : run ExecuteMem.code jt [7658] i (handlerS [] [] [] []) = some [⟨[], S', .at 7658⟩])
    (hleaf : copiesAt S'.mem 1 0 104 152 = true ∧ writesWithin S' [(1, 0, 104)] = true ∧
      S'.reg .rsp = some (.ptr 0 8))
    {e : ExecError} (hfail : walk c.plan c.stop s.ks s.mem s.r = .error e) {vp : Sym}
    (hrdx1 : S.reg .rdx = some vp)
    (hvp : vp.eval (c.env m0 ex ro (Host.addrOf (k + i)).toBitVec) = BitVec.ofNat 64 e.pc)
    (hpe : e.pc < 2 ^ 32) (hte : t = SegWalk.faultTag e.fault) {n : Nat} :
    Eventually (step1 Host.exe) (HeadGoal k c a L n) st1 := by
  have hon0 := H.on
  have hnw := hon0.frame_noWrap
  set env := c.env m0 ex ro (Host.addrOf (k + i)).toBitVec with henv
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := c.env_base_fixed _ _ _ _ c.fixedRegs_frame
  have hslot : ∀ o, (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval env = c.slot o := fun o ↦
    (eval_ptr hb0 (o + 8)).trans (by simpa using (c.slot_add o 0).symm)
  -- At `ExecError::new`'s call.
  have hk1 : Kept m0.dmem st1.data.dmem := hm1.kept_ro hwf
  have hs1 : SameOutside m0.dmem st1.data.dmem (limW env lim) := hm1.sameOutside_within hwf hw
  have hrsp : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs .rsp _ hrsp1]
    exact (eval_ptr hb0 0).trans (by simp)
  have hdf1 : st1.data.df = false := hm1.df.trans hon0.df
  have hrdi : reg st1.data .rdi = c.slot 144 := (hm1.regs .rdi _ hrdi1).trans (hslot 144)
  have hrcx : reg st1.data .rcx = c.slot 464 := (hm1.regs .rcx _ hrcx1).trans (hslot 464)
  have hrsi : reg st1.data .rsi = c.ph.program := by
    rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hrsi1]
    show env.load 0 (40 + 8) 8 = _
    rw [load_slot' (hon0.slotWord (o := 40) (n := 8) (v := c.ph.program.toNat) (by simp [slotWords])),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have P := hon0.errNewPre hrsp hdf1 hk1 hs1 (fun p hp ↦ ⟨(hW p hp).1, (hW p hp).2.1⟩)
    (oo := 144) (of := 464) hrdi (by decide) hrcx (by decide) (by decide) hrsi
  refine ((hS.part s.σ).at _).leaf (env := env) ⟨hpc1, hret1⟩ P (fun st2 hpc2 hrsp2 hpost ↦ ?_)
    fun st' h ↦ .done _ (.inr (.inr (.inl ((h.imp (hon0.wide hk1 hs1 (fun p hp ↦ (hW p hp).2.1) hrsi)).with ⟨e, H.rel.1.symm.trans hfail⟩))))
  -- Back from `ExecError::new`: the loop's state with the runtime's new state.
  have hrsp2' : rspOf st2.data = c.R := by rw [hrsp2, hrsp]; exact BitVec.sub_add_cancel _ _
  have hout : ∀ p, InRange (reg st1.data .rdi) errBytes p →
      InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p := by
    intro p hp
    rw [hrdi] at hp
    obtain ⟨h1, h2⟩ := slot_range hnw (o := 144) (n := errBytes) (by decide) (by decide) hp
    have hl : limW (c.env m0 [] [] 0) [(0, 152, 256)] p :=
      ⟨(0, 152, 256), List.mem_singleton_self _, c.R - 8#64, frameBytes, rfl, h1, by
        have : errBytes = 104 := rfl
        simp only; omega⟩
    have hok := (hon0.spills_ok (ex := []) (ro := []) (ret := 0)
      (lim := [(0, 152, 256)]) (hl := true) (by decide) p hl).1
    have hf : InRange (c.R - 8#64) frameBytes p := by
      have hnw' := hnw
      unfold NoWrap at hnw'
      rw [inRange_iff hnw']
      have : frameBytes = 2696 := rfl
      have : errBytes = 104 := rfl
      omega
    exact ⟨hf, hok.2⟩
  obtain ⟨σ', tb', eb, hon2, hstep2, hnew, hfresh, -⟩ :=
    hon0.of_errNew hrsp hdf1 hk1 hs1 hW hout hpost hrsp2' hbaby
  -- The fault's tag, which the leaf wrote to slot `464` and `ExecError::new` copied.
  have htag1 : WordAt st1.data.dmem (c.slot 464) 4 t := by
    have hv : ((Sym.lit t).eval env).toNat = t := by
      rw [lit_eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have := slot_write (c := c) hm1 hb0 (o := 464) (n := 4) (v := .lit t) htag (by decide)
      (by rw [hv]; omega)
    rwa [hv] at this
  have htag2 : WordAt st2.data.dmem (c.slot 144 + 24#64) 4 t := by
    obtain ⟨-, -, -, -, -, -, hf, -⟩ := hnew
    have hw := wordAt_copy (d := st1.data.dmem) (d' := st2.data.dmem) (a := c.slot 464)
      (a' := c.slot 144 + 24#64) (o := 0) (n := 4) (v := t) (fun j hj ↦ by
        rw [Nat.zero_add, BitVec.add_assoc, ← BitVec.ofNat_add, ← hrdi]
        exact hf j (by have : faultBytes = 72 := rfl; omega) |>.trans (by rw [hrcx]))
      (by rw [BitVec.add_zero]; exact htag1)
    rwa [BitVec.add_zero] at hw
  -- Back at `i`: the copy to the result and the error exit.
  set env2 := c.env st2.data [] [] 0 with henv2
  have hb0₂ : env2.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb1₂ : env2.regions[1]? = some (c.res, walkResBytes) := rfl
  have hwf2 : env2.WFRo := hon2.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm2 : Match env2 (handlerS [] [] [] []) st2.data :=
    hon2.handler_match (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  obtain ⟨hcopy, hww3, hrsp3⟩ := hleaf
  refine walk_then hpl hw' hwf2 ⟨trivial, trivial⟩ hpc2 hm2
    ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ .done _ (.inr (.inl ⟨hpc3, ?_⟩)), trivial⟩
  have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept_ro hwf2
  have hs3 : SameOutside st2.data.dmem st3.data.dmem (limW env2 [(1, 0, 104)]) :=
    hm3.sameOutside_within hwf2 hww3
  have hmemR : (c.res, walkResBytes) ∈ c.fixedRegs := by simp [Ctx.fixedRegs]
  have hnwR : NoWrap c.res walkResBytes := hon2.fixed_noWrap hmemR
  have hres : ∀ p, limW env2 [(1, 0, 104)] p → InRange c.res walkResBytes p := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    rw [List.mem_singleton.mp hq] at hb h1 h2
    have hb' : (c.res, walkResBytes) = (b, sz) := Option.some.inj (hb1₂.symm.trans hb)
    have hbr : b = c.res := (congrArg Prod.fst hb').symm
    rw [hbr] at h1 h2
    have hnwR' := hnwR
    unfold NoWrap at hnwR'
    rw [inRange_iff hnwR']
    have : walkResBytes = 104 := rfl
    simp only at h1 h2
    omega
  have hrsp3' : rspOf st3.data = c.R := by
    show st3.data.regs.get64 .rsp = _
    rw [hm3.regs .rsp _ hrsp3]
    exact (eval_ptr hb0₂ 8).trans (BitVec.sub_add_cancel _ _)
  have hdf3 : st3.data.df = false := hm3.df.trans hon2.df
  have hmap : ∀ j < 104,
      (env2.mem0.get? (env2.base 0 + BitVec.ofNat 64 (152 + j))).isSome := fun j hj ↦ by
    rw [Env.base_eq hb0₂]
    exact (hon2.held.frame_mapped (Hints.inRange_off0 (b := c.R - 8#64) (n := frameBytes)
      (by have : frameBytes = 2696 := rfl; omega))).1
  have hstep3 := hstep2.then_fixed hon2 hk3 hs3 fun p hp ↦ ⟨_, hmemR, hres p hp⟩
  have hcp : ∀ j < errBytes, st3.data.dmem.get? (c.res + BitVec.ofNat 64 j) =
      st2.data.dmem.get? (reg st1.data .rdi + BitVec.ofNat 64 j) := fun j hj ↦ by
    have hc := Match.copy_bytes hm3 hcopy hb1₂ (by decide) hmap j hj
    rw [Nat.zero_add] at hc
    rw [hc, hrdi, c.slot_add 144 j, Env.base_eq hb0₂]
    rfl
  refine ⟨{ s with σ := σ', tb := tb' }, eb, hon2.of_res hrsp3' hdf3 hk3 (hs3.mono hres),
    H.acc.step hon0 hstep3,
    ErrAt.of_copy hnew (by rw [hrdi]; exact htag2) h5 hcp,
    ⟨e, H.rel.1.symm.trans hfail, ErrIs.of_copy hnew (by rw [hrdi]; exact htag2) hcp hte ?_⟩, hfresh⟩
  -- EDX at the call, the error's pc.
  show ((reg st1.data .rdx).setWidth 32).toNat = e.pc
  rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hrdx1, hvp, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  omega

end

end ProverX64V3Clmul.Execute.WalkMem
