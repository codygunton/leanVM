module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.ErrNew
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.HeadWalk
public import ProverX64V3Clmul.Execute.SegWalk.Loop.AccStep
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Inv
public import ProverX64V3Clmul.Execute.SegWalk.Loop.EnvIn

/-!
# `walk::<Segment>`'s loop head: its errors (x86-64)

The head's two errors, `HaltOutsideMain` (`hwA`) and the step limit (`hwE`), both write the fault's
tag to slot `528` and call `ExecError::new` into slot `192`; back from it (`hwE1`, `hwE2`) the
error is copied to the result and the code goes on to the error exit (10251). `head_err`: from the
loop at `s` where the model's walk fails, such a call's leaf reaches `ErrSt`, or a stop.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegRun (ErrAt walkResBytes)
open ProverAsm.Model.Segments (segInterp Walk)

public section

variable [Host] {E : RunCfg} {k : Nat} {c : Ctx} {a : Start}

/-- **An error of the head**: from the loop at `s` at `m0` (`On`, `Acc`, the segment's own ranges
the start's), the model's walk from the start failing, a walk's leaf `S` at `ExecError::new`'s call
(returning to `r`) with the fault's tag `t` (not `Stop`'s `5`) at slot `528`, its writes in `lim`;
the loop's bytes the run's (`LoopIn`); back at `r`, the walk `hret` copying the error to the result: the error exit, or a stop. -/
theorem head_err (hR : E.Ok) (hF : E.Full) (hpl : Placed code k) (hE : ExecErrorNewE E c.rt c.hS) {s : LS} {m0 : MachineData} (hL : LoopIn E c s m0)
    (h : On c s m0) (acc : Acc c a s [] m0) (hown : s.mem.seg.own = a.x0.2.2.1.own)
    (hfail : ∃ e, Walk (segInterp c.plan) c.stop a.x0 (.error e)) {r : Nat} {S : SState}
    {st : MachineState} (hm : Match (c.env m0 [] [] (Host.addrOf (k + r)).toBitVec) S st.data)
    (hpc : Stop.Ok (c.env m0 [] [] (Host.addrOf (k + r)).toBitVec) k st (.call execErrorNewLabel r))
    {t : Nat} {lim : List (Nat × Nat × Nat)} (hS : ErrCallS S t lim) (ht : t < 2 ^ 32) (h5 : t ≠ 5)
    {S' : SState} (hret : run code headJt [10251] r hSA = some [⟨[], S', .at 10251⟩]) (hS' : CopyS S') :
    Eventually E.tr (fun st ↦ ErrSt k c a st ∨ E.Stp st) st := by
  set env := c.env m0 [] [] (Host.addrOf (k + r)).toBitVec with henv
  have hr0 : env.regions[0]? = some (c.R - 8#64, frameRegBytes) := LoopEnv.env_fixed c.loopRegs_frame
  have hb0 : env.base 0 = c.R - 8#64 := c.env_base c.loopRegs_frame
  have hwf : env.WFRo := h.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hnw : NoWrap (c.R - 8#64) frameRegBytes :=
    (h.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
  obtain ⟨hrdi1, hrcx1, hrsi1, hrsp1, hr151, hww1, hff1, htag⟩ := hS
  have hslot : ∀ o, (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval env = c.slot o := fun o ↦
    (LoopEnv.env_ptr c.loopRegs_frame (o + 8)).trans (c.slot_eq o)
  -- At `ExecError::new`'s call.
  have hk1 : Kept m0.dmem st.data.dmem := hm.kept_ro hwf
  have hs1 : SameOutside m0.dmem st.data.dmem (limW env lim) := hm.sameOutside_within hwf hww1
  have hok1 := h.frameFree_ok (ex := []) (ret := (Host.addrOf (k + r)).toBitVec) hff1
  have hrsp : rspOf st.data = c.R - 8#64 := by
    show st.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp1]
    exact (LoopEnv.env_ptr c.loopRegs_frame 0).trans (by simp)
  have hdf1 : st.data.df = false := hm.df.trans h.df
  have hrdi : reg st.data .rdi = c.slot 192 := (hm.regs .rdi _ hrdi1).trans (hslot 192)
  have hrcx : reg st.data .rcx = c.slot 528 := (hm.regs .rcx _ hrcx1).trans (hslot 528)
  have hw88 : WordAt m0.dmem (c.slot 88) 8 c.ph.program.toNat :=
    h.slot (w := (88, 8, c.ph.program.toNat)) (by simp [slotWords])
  rw [← c.slot_eq] at hw88
  have hrsi : reg st.data .rsi = c.ph.program := by
    rw [show reg st.data .rsi = _ from hm.regs .rsi _ hrsi1]
    show env.load 0 (88 + 8) 8 = _
    rw [LoopEnv.load_of_wordAt hb0 hw88, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have P := h.errNewPre hrsp hdf1 hk1 hs1 (fun p hp ↦ (hok1 p hp).1) hrdi (by decide) hrcx (by decide)
    (by decide) hrsi
  have hoff : ∀ p, ¬ InRange (frameReg c.R).1 (frameReg c.R).2 p → st.data.dmem.get? p = m0.dmem.get? p := fun p hp ↦ hs1 p fun hw ↦ hp (hok1 p hw).1
  have hin : ErrIn E s.σ c.hS st.data := (hL.hctx 0 0).errIn hR hrsp hoff
    (fun p hp ↦ by rw [hrdi] at hp; exact slot_inFrame hnw (by decide) (by decide) hp)
    (fun p hp ↦ by rw [hrcx] at hp; exact slot_inFrame hnw (by decide) (by decide) hp)
    (hrsi.trans (by show _ = BitVec.ofNat 64 c.ph.program.toNat; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]))
    (SegOn.call h.on h.held.frame h.rsp h.align hrsp hdf1 hk1 hoff).toSegOn rfl
  refine NativeRustcX64.Sym.Cfg.call_leafSR (env := env) hpc (hE s.σ) ⟨P, hin⟩ (fun st2 hpc2 hrsp2 hpost ↦ ?_)
    fun st' h ↦ .done _ (.inr h)
  -- Back from `ExecError::new`: the loop's state with the runtime's new state.
  have hrsp2' : rspOf st2.data = c.R := by rw [hrsp2, hrsp]; exact BitVec.sub_add_cancel _ _
  have hout : ∀ p, InRange (reg st.data .rdi) errBytes p → c.inFrame p ∧
      ¬ (slotBytes c p ∨ heldFrame c p ∨ (true ∧ InRange (c.slot 1384) 8 p)) := by
    intro p hp
    rw [hrdi] at hp
    obtain ⟨h1, h2⟩ := slot_range hnw (o := 192) (n := errBytes) (by decide) (by decide) hp
    have hE' : errBytes = 104 := rfl
    exact h.frameFree_ok (ex := []) (ret := (Host.addrOf (k + r)).toBitVec) hOut_free p
      ⟨(0, 200, 304), List.mem_singleton_self _, _, _, hr0, by simp only; omega, by simp only; omega⟩
  have hkc : Kept st.data.dmem st2.data.dmem := by
    obtain ⟨-, σ', eb, hrp, -⟩ := hpost
    exact (hL.hctx 0 0).kept hF P.1 hrp
  have hr15 : reg st.data .r15 = reg m0 .r15 := hm.regs _ _ hr151
  obtain ⟨σ', eb, hon2, hstep2, hnew, hfresh, -⟩ :=
    h.of_errNew hrsp hdf1 hk1 hs1 hok1 hout hpost hkc hrsp2' hr15
  -- The fault's tag `t`, which the walk wrote to slot `528` and `ExecError::new` copied.
  have htag1 : ∀ i < 4, st.data.dmem.get? (reg st.data .rcx + BitVec.ofNat 64 i) =
      some (UInt8.ofNat (t / 256 ^ i)) := by
    intro i hi
    have hf : findWrite 0 (536 + i) S.mem = some (.lit t, i) := by
      simpa using List.all_eq_true.mp htag i (List.mem_range.mpr hi)
    rw [hrcx, ← c.slot_eq, BitVec.add_assoc, ← BitVec.ofNat_add,
      hm.mem 0 _ _ hr0 (528 + 8 + i) (by have : frameRegBytes = 2808 := rfl; omega)]
    unfold memByte
    rw [show 528 + 8 + i = 536 + i by omega, hf]
    simp only [Sym.byteOf, Sym.eval, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show t < 2 ^ 64 by omega), Nat.pow_mul]
  have htag2 : WordAt st2.data.dmem (reg st.data .rdi + 24#64) 4 t := by
    obtain ⟨-, -, -, -, -, -, hb, -⟩ := hnew
    refine wordAt_of_digits (by omega) fun i hi ↦ ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (hb i (by have : faultBytes = 72 := rfl; omega)).trans (htag1 i hi)
  -- Back at `r`: the error copied to the result, on to the error exit.
  set env2 := c.env st2.data [] [] 0 with henv2
  have hwf2 : env2.WFRo := hon2.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm2 : Match env2 hSA st2.data := hon2.handler_match (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  obtain ⟨hcp, hww3, hrsp3, hr153⟩ := hS'
  refine (hL.fixed hR).walk hR hpl hret hwf2 ⟨trivial, trivial⟩ hpc2 hm2
    ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ .done _ (.inl ?_), trivial⟩
  obtain ⟨hon3, hlift, herr⟩ := hon2.err_exit hwf2 hm3 hrsp3 hr153 hww3 hcp (by decide)
    (hrdi.trans (c.slot_eq 192).symm) hnew htag2 h5
  exact ⟨hpc3, s.withRt σ', eb, hon3, acc.step h hown (hlift hstep2), herr, hfail,
    h.not_held hfresh a.tb0, hown⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
