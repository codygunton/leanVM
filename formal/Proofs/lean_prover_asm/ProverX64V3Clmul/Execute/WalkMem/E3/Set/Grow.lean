module

public import ProverX64V3Clmul.Runtime.FailStop
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Look

/-!
# `walk::<Mem>`'s `Set` handler (x86-64): `Mem::grow` and the moves between cuts

- `SetSt.noWrite`: a walk's leaf that writes nothing and keeps R15 and `k`'s lanes keeps `SetSt`.
- `SetSt.grow`: `Mem::grow(ma, a)` (6716 or 6734) and its return: `SetSt` with the `Mem` grown,
  at the directive after the call.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Set

open ProverX64V3Clmul.Runtime (FailStop)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverAsm.Model.Execute (Op maxCells Cell CellState)
open LeanVM.Parameters (E K)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {kv : E}

/-- **A leaf that writes nothing** and keeps RSP, R15 and `k`'s lanes keeps `SetSt`. -/
theorem SetSt.noWrite {m0 m : MachineData} {a : Nat} {s' : LS} (h : SetSt c s L m0 a kv s' m)
    {ex : List Region} {ro : List Nat} {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo)
    {S : SState} {m' : MachineData} (hm : Match (c.env m ex ro ret) S m') (hmem : S.mem = [])
    (hrsp : S.reg .rsp = some (.ptr 0 8)) (h15 : S.reg .r15 = some (.reg .r15))
    (hbx : S.reg .rbx = some (.reg .rbx)) (hbp : S.reg .rbp = some (.reg .rbp))
    (h14 : S.reg .r14 = some (.reg .r14)) : SetSt c s L m0 a kv s' m' := by
  have hd : m'.dmem = m.dmem := hm.dmem_eq_ro hwf hmem
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hrs : rspOf m' = rspOf m := by
    show m'.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp, show Sym.ptr 0 8 = Sym.ptr 0 ((8 : Nat) : Int) from rfl, eval_ptr hb0 8,
      BitVec.sub_add_cancel]
    exact h.on.rsp.symm
  have hdf : m'.df = m.df := hm.df
  have hr : ∀ r : Reg64, S.reg r = some (.reg r) → reg m' r = reg m r := fun r hr ↦ hm.regs r _ hr
  have hstep : Step c s' s' [] m m' :=
    Step.of_fixed h.on (fun p hp ↦ by rw [hd]; exact hp) (W := fun _ ↦ False)
      (fun p _ ↦ by rw [hd]) (fun _ hp ↦ hp.elim)
  exact ⟨h.on0, h.on.congr hd hrs hdf, Step.trans h.on0 h.on h.step hstep,
    fun p hp ↦ by rw [hd]; exact h.keeps p hp, hd ▸ h.count, h.lt, by rw [hr _ h15]; exact h.r15,
    by rw [hr _ hbx, hr _ hbp, hr _ h14]; exact h.lanes, hd ▸ h.spills, h.same⟩

/-- **`Mem::grow(ma, a)`** (a walk from directive `i` to its call, back at `j`), `used ≤ a`: at
`j`, `SetSt` with the `Mem` `grow a`, the runtime and `TABLE` the callee's; or a stop. -/
theorem SetSt.grow (hpl : Placed ExecuteMem.code k) (hg : MemGrowSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {i j : Nat} {S : SState}
    (hw : run code jt [] i sNone = some [⟨[], S, .call memGrowLabel j⟩])
    (hS : writesWithin S [(0, 0, 8)] = true ∧ frameFree false [] [(0, 0, 8)] = true ∧
      S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some (.ptr 2 0) ∧
      S.reg .rsi = some (.reg .r15) ∧ S.reg .r15 = some (.reg .r15) ∧
      S.reg .rbx = some (.reg .rbx) ∧ S.reg .rbp = some (.reg .rbp) ∧
      S.reg .r14 = some (.reg .r14))
    {m0 m : MachineData} {a : Nat} {s' : LS} (h : SetSt c s L m0 a kv s' m)
    (hle : s'.mem.used ≤ a) {R : MachineState → Prop}
    {F : Prop} (hstop : ∀ st, FailStop F st → Eventually (step1 Host.exe) R st)
    (cont : ∀ st : MachineState, st.pc = Host.addrOf (k + j) →
      ∀ (σ' : RtState) (hm' : MemHdrs) (tb' : Option Hints.GPowHdr),
      SetSt c s L m0 a kv { s' with σ := σ', mem := s'.mem.grow a, hm := hm', tb := tb' } st.data →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + i)⟩ := by
  obtain ⟨hw1, hok1, hrsp1, hrdi1, hrsi1, h15, hbx, hbp, h14⟩ := hS
  have hwf : (c.env m [] [] (Host.addrOf (k + j)).toBitVec).WFRo :=
    h.on.env_wf (by simp) (by simp) (by simp)
  have hm : Match (c.env m [] [] (Host.addrOf (k + j)).toBitVec) sNone m :=
    h.on.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hnw := h.on.frame_noWrap
  have ha32 : a < 2 ^ 32 := by have := h.lt; unfold maxCells at this; omega
  refine walk_then hpl hw hwf ⟨rfl, trivial⟩ rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have hb2 : (c.env m [] [] (Host.addrOf (k + j)).toBitVec).regions[2]? = some (c.ma, memBytes) :=
    rfl
  have hr1 : ∀ r : Reg64, S.reg r = some (.reg r) → reg st1.data r = reg m r :=
    fun r hr ↦ hm1.regs r _ hr
  have hrdi : reg st1.data .rdi = c.ma := by
    show st1.data.regs.get64 .rdi = _
    rw [hm1.regs .rdi _ hrdi1]
    have := eval_ptr hb2 0
    simpa using this
  have hrsi : reg st1.data .rsi = BitVec.ofNat 64 a := (hm1.regs .rsi _ hrsi1).trans h.r15
  have hrsiN : (reg st1.data .rsi).toNat = a := by rw [hrsi, E1.toNat_ofNat_lt (by omega)]
  refine h.on.memCall_leaf hwf hm1 hrsp1 hw1 hok1 hpc1 ((hg s'.σ s'.hm s'.mem s'.tb).at _)
    (fun hP ↦ ⟨by rw [hrdi]; exact hP, by rw [hrsiN]; exact ha32, by rw [hrsiN]; exact hle⟩)
    (ret' := fun x' eb _ _ ↦ x' = s'.mem.grow a ∧ eb = [])
    (fun m' hQ ↦ ⟨s'.mem.grow a, [], by
      rw [hrdi, hrsiN] at hQ
      exact hQ.ret_mono fun _ _ _ ↦ ⟨rfl, rfl⟩⟩) (Wc := fun _ ↦ False) (fun _ hp ↦ hp.elim)
    hbaby (FailStop.onAbort hstop) fun st2 hpc2 x' eb σ' hm' tb' hon hstep hret hkeep hsv hfr hs ↦ ?_
  obtain ⟨rfl, rfl⟩ := hret
  -- What the call keeps: the frame above `R` and the callee-saved registers.
  have hkeepF : ∀ p, InRange c.R walkFrame p → st2.data.dmem.get? p = m.dmem.get? p := fun p hp ↦
    (hfr p hp id).trans (hs p (not_leafW_ret hnw hp))
  have hcs : ∀ r : Reg64, calleeSaved r = true → S.reg r = some (.reg r) →
      reg st2.data r = reg m r := fun r hc hr ↦ (hsv.1 r hc).trans (hr1 r hr)
  have wk : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n → WordAt m.dmem (c.slot o) n v →
      WordAt st2.data.dmem (c.slot o) n v := fun hle' hn hw' ↦
    wordAt_keep hw' fun p hp ↦ hkeepF p (slot_above hnw hle' hn hp)
  refine cont st2 hpc2 σ' hm' tb' ⟨h.on0, hon, Step.trans h.on0 h.on h.step hstep,
    fun p hp ↦ (hkeepF p (local_above hnw hp)).trans (h.keeps p hp), wk (by decide) (by decide) h.count,
    h.lt, by rw [hcs .r15 rfl h15]; exact h.r15,
    by rw [hcs .rbx rfl hbx, hcs .rbp rfl hbp, hcs .r14 rfl h14]; exact h.lanes,
    ⟨wk (by decide) (by decide) h.spills.1, wk (by decide) (by decide) h.spills.2.1,
      wk (by decide) (by decide) h.spills.2.2⟩, h.same⟩

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Set
