module

public import ProverX64V3Clmul.Execute.SegRun.Top.AtRet
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Ret
public import ProverX64V3Clmul.Execute.SegRun.Top.ReadyEntry
import ProverAsm.Heavy

/-!
# `segments::run` (x86-64) with `execute_once`'s postcondition

- `Leave.ret_leave`: the epilogue, from 4843 to the caller: the return address, RSP, the saved registers, no change of memory;
- `segRun_shared`: from the run of `segments::run` to its epilogue, in any context of the call `e` that starts with the ready state (`ReadyCtx`), its return with
  `SegRunPostShared`; `segRun_shared_and`: with one more fact of the epilogue's memory.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

namespace Leave
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.Ends (LeafIs callsTo walk_meets)
open ProverX64V3Clmul.Execute.SegmentsRun (code)

public section

variable [Host] {c : Ctx} {σ : RtState} {bl eb : List Region} {tb : Option GPowHdr} {st : MachineState}

/-- **The epilogue** (4843): to the caller, with no change of memory. -/
theorem ret_leave (hp : Placed code c.k) (hL : Layout c) (h : Ret c σ bl eb tb st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf c.m0 ∧ rspOf st'.data = rspOf c.m0 + 8#64 ∧ st'.data.dmem = st.data.dmem ∧ st'.data.df = false ∧
      ∀ r, calleeSaved r = true → st'.data.regs.get64 r = c.m0.regs.get64 r) st := by
  have hb := h.base
  have B := hb.sofar.toBase (bl := []) hL.align rfl hb.at'.2 hb.df (fun x hx ↦ absurd hx List.not_mem_nil)
    List.nodup_nil
  have D := B.dropping (EW := Ends.NoX)
  have hwf := D.wf B (ex := []) (ret := (Host.addrOf (c.k + 0)).toBitVec) (by simp) (by simp) (by simp)
  have hm := D.dmatch (F := 2456) (ret := (Host.addrOf (c.k + 0)).toBitVec) (ws := []) (by simp)
  refine walk_meets (r := 0) hp epi_meets hwf rfl (by simp [callsTo, epiSp]) hb.at'.1 hm
    fun sp hsp lf st1 his hl ↦ ?_
  obtain ⟨hm1, -, hpc⟩ := hl
  simp only [epiSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
  subst hsp
  have hw : ∀ {o v : Nat}, WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) 8 v →
      (Sym.load 0 (o + 8) 8).eval (Ends.denv 2456 c.R st.data [] (Host.addrOf (c.k + 0)).toBitVec) =
        BitVec.ofNat 64 v := fun h ↦ Ends.denv_load_slot h
  have hreg : ∀ i (hi : i < savedRegs.length), (savedRegs[i], Sym.load 0 (2392 + 8 * i + 8) 8) ∈ epiRegs →
      st1.data.regs.get64 savedRegs[i] = c.m0.regs.get64 savedRegs[i] := fun i hi hr ↦ by
    refine (his.reg hm1 hr).trans ((hw (hb.saved.1 i hi)).trans ?_)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine .done _ ⟨?_, ?_, hm1.dmem_eq_ro hwf his.2.2.1, hm1.df.trans hb.df, ?_⟩
  · rw [his.2.1] at hpc
    have hret : wordOf c.m0.dmem (rspOf c.m0) 8 = (retOf c.m0).toBitVec.toNat :=
      (Ends.wordAt_retOf hL.ret_mapped).2
    have h2 := hw (o := 2440) hb.saved.2
    rw [hret, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h2
    refine hpc.trans ((congrArg Int64.ofBitVec h2).trans ?_)
    exact Int64.ofBitVec_toBitVec _
  · refine (his.reg hm1 (r := .rsp) (v := .ptr 0 2456) (by simp [epiRegs])).trans ?_
    show (Ends.denv 2456 c.R st.data [] (Host.addrOf (c.k + 0)).toBitVec).base 0 +
      BitVec.ofInt 64 2456 = _
    rw [show (Ends.denv 2456 c.R st.data [] (Host.addrOf (c.k + 0)).toBitVec).base 0 = c.R - 8#64 from
      Env.base_eq rfl]
    unfold Ctx.R
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    congr 1
  · have h0 := hreg 0 (by decide) (by simp [epiRegs, savedRegs])
    have h1 := hreg 1 (by decide) (by simp [epiRegs, savedRegs])
    have h2 := hreg 2 (by decide) (by simp [epiRegs, savedRegs])
    have h3 := hreg 3 (by decide) (by simp [epiRegs, savedRegs])
    have h4 := hreg 4 (by decide) (by simp [epiRegs, savedRegs])
    have h5 := hreg 5 (by decide) (by simp [epiRegs, savedRegs])
    intro r hr
    cases r <;> simp [calleeSaved] at hr
    all_goals first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5

end

end Leave

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPostShared)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)
open ProverX64V3Clmul.Hints (TableMem)

public section

variable [Host] {cell : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} {e : Ctx} {H : BitVec 64 → Prop} {G : Ctx → Prop} {Stop : MachineState → Prop}
  {w : DataMem} {s0 : MachineState}

/-- **`segments::run` returns with `SegRunPostShared`** and with the fact `Y` of the memory, the result's place and the steps' `Vec`, or stops. `hrun`: its run to the epilogue, in some context of the family `G`; `hG`: each one starts with the
ready state of the call `e`, and has its code and its facts; `hW` to `hk`: the call's entry (`ready_start`, `tabled`). -/
theorem segRun_shared_and {Y : DataMem → BitVec 64 → BitVec 64 → Prop} (hrun : Eventually (step1 Host.exe) (fun st' ↦ (∃ c, G c ∧ AtRet c st' ∧ Y st'.data.dmem c.res c.la) ∨ Stop st') s0)
    (hG : ∀ c, G c → (∃ M, ReadyCtx cell off σs ms e c H M) ∧ EntryPre c ∧ Placed ProverX64V3Clmul.Execute.SegmentsRun.code c.k ∧ Layout c ∧ ReadsOff c) (hL : Layout e)
    (hla : LiveApart e.σ0 e.m0.dmem) (hbl : ∀ b ∈ e.bl0, b ∈ e.σ0.live) (hW : ∀ q, e.E.writes e.m0 q → HeldMem e.σ0 H q) (hT : ∀ q, TableMem e.tb0 q → HeldMem e.σ0 H q)
    (hk : TablesKept w e.σ0 e.m0.dmem H) : Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf e.m0 ∧ rspOf st'.data = rspOf e.m0 + 8#64 ∧
      SegRunPostShared e.K ((readyVocab (e.σ0.tls 0) cell off σs ms).tabled w).whole e.rt e.S e.σ0 H e.plan e.prog e.threads e.x0 e.es0 e.bl0 e.m0 st'.data ∧ Y st'.data.dmem (reg e.m0 .rdi) (reg e.m0 .r8)) ∨ Stop st') s0 :=
  hrun.bind fun st1 h1 ↦ by
    rcases h1 with ⟨c, hc, ⟨σ, bl, eb, tb, hR, hA⟩, hY⟩ | h1
    · obtain ⟨⟨M, K⟩, hpre, hp, hLc, hr⟩ := hG c hc
      have hs : rspOf c.m0 = rspOf e.m0 := by rw [K.from.regs]; rfl
      have hret : retOf c.m0 = retOf e.m0 := by
        have h1 := (Ends.wordAt_retOf hLc.ret_mapped).2
        have h2 := (Ends.wordAt_retOf hL.ret_mapped).2
        rw [hs, K.from.ret] at h1
        have h3 := BitVec.eq_of_toNat_eq (h1.symm.trans h2)
        rw [← Int64.ofBitVec_toBitVec (retOf c.m0), h3, Int64.ofBitVec_toBitVec]
      refine (Leave.ret_leave hp hLc hR).mono fun st2 ⟨h1, h2, h3, h4, h5⟩ ↦ .inl ⟨h1.trans hret, by rw [h2, hs], ?_⟩
      refine ⟨K.ret hla hbl hW hT hpre hr hR hA h3 h4 h5 hk, ?_⟩
      have er : ∀ r, reg c.m0 r = reg e.m0 r := fun r ↦ by rw [K.from.regs]; rfl
      rw [h3, ← er, ← er]
      exact hY
    · exact .done _ (.inr h1)

/-- **`segments::run` returns with `SegRunPostShared`**, or stops. `hrun`: its run to the epilogue, in some context of the family `G`; `hG`: each one starts with the
ready state of the call `e`, and has its code and its facts; `hW` to `hk`: the call's entry (`ready_start`, `tabled`). -/
theorem segRun_shared (hrun : Eventually (step1 Host.exe) (fun st' ↦ (∃ c, G c ∧ AtRet c st') ∨ Stop st') s0)
    (hG : ∀ c, G c → (∃ M, ReadyCtx cell off σs ms e c H M) ∧ EntryPre c ∧ Placed ProverX64V3Clmul.Execute.SegmentsRun.code c.k ∧ Layout c ∧ ReadsOff c) (hL : Layout e)
    (hla : LiveApart e.σ0 e.m0.dmem) (hbl : ∀ b ∈ e.bl0, b ∈ e.σ0.live) (hW : ∀ q, e.E.writes e.m0 q → HeldMem e.σ0 H q) (hT : ∀ q, TableMem e.tb0 q → HeldMem e.σ0 H q)
    (hk : TablesKept w e.σ0 e.m0.dmem H) : Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf e.m0 ∧ rspOf st'.data = rspOf e.m0 + 8#64 ∧
      SegRunPostShared e.K ((readyVocab (e.σ0.tls 0) cell off σs ms).tabled w).whole e.rt e.S e.σ0 H e.plan e.prog e.threads e.x0 e.es0 e.bl0 e.m0 st'.data) ∨ Stop st') s0 :=
  (segRun_shared_and (Y := fun _ _ _ ↦ True) (hrun.mono fun _ h ↦ h.imp_left fun ⟨c, h1, h2⟩ ↦ ⟨c, h1, h2, trivial⟩) hG hL hla hbl hW hT hk).mono
    fun _ h ↦ h.imp_left fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_shared_and
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_shared
