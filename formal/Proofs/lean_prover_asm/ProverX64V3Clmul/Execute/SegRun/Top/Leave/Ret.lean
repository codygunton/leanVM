module

public import Elf.MemMono
public import Elf.X64.Sym.Basic
public import Elf.X64.Sym.Cfg.At
public import Elf.X64.Sym.Cfg.Cut
public import Elf.X64.Sym.Cfg.Cut2
public import Elf.X64.Sym.Cfg.Frame
public import Elf.X64.Sym.Cfg.RtKeep
public import Elf.X64.Sym.Mem
public import Elf.X64.Sym.Run
public import Elf.X64.Sym.Types
public import Elf.X64.Sym.Walk
public import ProverAsm.Commit.X64.Mem
public import ProverAsm.FieldLanes.X4
public import ProverAsm.Heavy
public import ProverAsm.Model.Execute.EmitCount
public import ProverAsm.Model.HashTable.Rehash
public import ProverAsm.Model.Hints.GPow
public import ProverAsm.Model.Segments.E2Facts
public import ProverAsm.Model.Segments.E2Links
public import ProverAsm.Model.Segments.E2b
public import ProverAsm.Model.Segments.E3
public import ProverAsm.Model.Segments.E3Links
public import ProverAsm.Model.Segments.FixupsOk
public import ProverAsm.Model.Segments.Frame
public import ProverAsm.Model.Segments.MemInv
public import ProverAsm.Model.Segments.OverFrom
public import ProverAsm.Model.Segments.Reorder
public import ProverAsm.Model.Segments.SegEmitsTail
public import ProverAsm.Model.Segments.SegMachine
public import ProverAsm.Model.Segments.Serial
public import ProverAsm.Model.Segments.SerialInv
public import ProverAsm.Model.Segments.SerialKeep
public import ProverAsm.Model.Segments.Sim.Esc
public import ProverAsm.Model.Segments.Sim.Hist
public import ProverAsm.Model.Segments.Sim.Link
public import ProverAsm.Model.Segments.Sim.Store
public import ProverAsm.Runtime.Sites.Common
public import ProverAsm.Runtime.X64.CallR
public import ProverX64V3Clmul.Execute.Ends.Basic
public import ProverX64V3Clmul.Execute.Ends.BasicTail
public import ProverX64V3Clmul.Execute.Ends.Drop
public import ProverX64V3Clmul.Execute.ExecOnce.Contract
public import ProverX64V3Clmul.Execute.ExecOnce.ContractTail
public import ProverX64V3Clmul.Execute.SegRun.Frame
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Bridge
public import ProverX64V3Clmul.Execute.SegRun.Top.Cuts
public import ProverX64V3Clmul.Execute.SegRun.Top.CutsTail
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Cut
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.RetWalk
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Free
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Stack
public import ProverX64V3Clmul.Execute.SegWalk.Held
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Shared
public import ProverX64V3Clmul.Execute.SegWalk.Loop.State
public import ProverX64V3Clmul.Execute.SegWalk.Op
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Execute.WalkMem.Handler
public import ProverX64V3Clmul.Execute.WalkMem.Rows
public import ProverX64V3Clmul.Hints.Contract
public import ProverX64V3Clmul.Hints.DlogUnique
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Pool.FinishCall.Frame
public import ProverX64V3Clmul.Pool.GPowers.Fill
public import ProverX64V3Clmul.Runtime.Publish
public meta import ProverAsm.Heavy

/-!
# `segments::run`'s return (x86-64): from the epilogue to its postcondition

`ret_run`: from the cut `Ret` (4843) the epilogue returns to the caller with `SegRunPost`. The
postcondition is the cut's `Sofar` read at the return; the memory does not change.

`SegRunPost` says of every block it returns that it was handed out: `Sofar.handed` for the call's own,
`Sofar.tabSrc` for those of a `TABLE` built since the entry.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (GPowHdr TableMem tableNew TableStep DlogTableAt dlog_unique)
open ProverX64V3Clmul.Execute.Ends (LeafIs callsTo walk_meets)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre SegRunPost segRunFrame)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
public section
/-- A new table's block is one of the table's. -/
theorem mem_blocks_of_new {tb tb' : Option GPowHdr} {b : Region} (h : b ∈ tableNew tb tb') :
    ∃ g, tb' = some g ∧ b ∈ g.blocks ProverAsm.Model.Hints.babyTable := by
  rcases tb with _ | x <;> rcases tb' with _ | y
  · exact absurd h List.not_mem_nil
  · exact ⟨y, rfl, h⟩
  · exact absurd h List.not_mem_nil
  · exact absurd h List.not_mem_nil
variable [Host] {c : Ctx} {σ : RtState} {bl eb : List Region} {tb : Option GPowHdr}
  {st : MachineState}
/-- **The postcondition at the return**: a machine with the cut's memory, the saved registers the
entry's. -/
theorem Ret.post (h : Ret c σ bl eb tb st)
    (hpre : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    {m : MachineData} (hd : m.dmem = st.data.dmem) (hdf : m.df = false)
    (hsv : ∀ r, calleeSaved r = true → m.regs.get64 r = c.m0.regs.get64 r) :
    SegRunPost c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.m0 m := by
  have hso := h.base.sofar
  have ht0 := hpre.table.1
  have hobj : ∀ p, InRegions c.bl0 p → c.W p := fun p ⟨b, hb, hp⟩ ↦
    .inl ⟨b, List.mem_append_right _ hb, hp⟩
  obtain ⟨r, hrun, hr⟩ := h.run
  refine ⟨σ, bl, eb, tableNew c.tb0 tb, tb, ?_, hdf, ?_, ?_, ?_, hso.swap, h.disjoint ht0, ?_, ?_,
    r, hrun, ?_⟩
  · refine ⟨⟨hsv, ?_⟩, ?_, ?_, ?_, fun p hp ↦ ?_, ?_, hso.threads⟩
    · rw [hd]; exact hso.kept
    · rw [hd]; exact hso.inv
    · rw [hd]; exact hso.apart
    · rw [hd]
      refine fun p hp ↦ hso.same p fun h' ↦ hp ?_
      rcases h' with h' | h' | h' | h' | h'
      · exact .inl h'
      · exact .inr (.inl h')
      · exact .inr (.inr (.inl (h'.elim .inl fun h ↦ .inr (.inr h))))
      · exact .inr (.inr (.inl (.inr (.inl h'))))
      · exact .inr (.inr (.inr h'))
    · rcases hso.own p hp with h' | h' | h'
      · exact .inl h'
      · exact .inr (.inl h')
      · exact .inr (.inr ((hobj p h').elim .inl fun h ↦ .inr (.inr h)))
    · rw [hd]; exact hso.got
  · intro p hp hn
    rw [hd]
    exact hso.hole p hp hn
  · refine c.E.keep σ σ (c.virt st.data.dmem) m c.threads hso.pool ⟨rfl, rfl⟩ ?_ (fun q _ ↦ ?_)
      (fun b hb _ ↦ hb) (fun b hb hn ↦ absurd hb hn) (fun q _ hq ↦ .inl hq) fun p hp hn ↦ ?_
    · rw [hd]; exact hso.apart
    · rw [hd]; rfl
    · rw [hd]; exact hn
  · exact hso.own
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · refine (hso.handed b hb).imp_right fun h' ↦ ?_
      unfold Handed at h' ⊢
      rw [hd]
      exact h'
    · obtain ⟨g, hg, hbg⟩ := mem_blocks_of_new hb
      obtain ⟨ht, -, -⟩ := hso.table _ ht0
      rw [hg] at ht
      have hl := (tableBlocks_live ht b hbg).1
      have hla := hso.apart.2.2 b hl
      refine .inr ⟨by rw [hd]; exact hla.1, hla.2.1, fun i hi ↦
        ⟨hso.tabSrc b hb i hi, hso.apart.1 b hl i hi, fun hsc ↦ ?_⟩⟩
      exact ProverAsm.Commit.X64.not_inRange_of_apart' (hso.stackLive b hl) hla.2.1
        hso.stack_noWrap (ProverX64V3Clmul.Hints.inRange_off0 hi) hsc
  · intro tb1 ht1
    obtain rfl : tb1 = c.tb0 := dlog_unique ht1 ht0 fun _ _ ↦ rfl
    obtain ⟨h1, h2, h3⟩ := hso.table _ ht0
    rw [hd]
    exact ⟨h1, h2, rfl, h3⟩
  · rw [hd]
    exact hr
/-- **From the epilogue (4843) to the caller**, with `segments::run`'s postcondition. -/
theorem ret_run (hp : Placed code c.k) (hL : Layout c)
    (hpre : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (h : Ret c σ bl eb tb st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf c.m0 ∧
      rspOf st'.data = rspOf c.m0 + 8#64 ∧ SegRunPost c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads
        c.x0 c.es0 c.bl0 c.m0 st'.data) st := by
  have hb := h.base
  have B := hb.sofar.toBase (bl := []) rfl hb.at'.2 hb.df (fun x hx ↦ absurd hx List.not_mem_nil)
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
  refine .done _ ⟨?_, ?_, Ret.post h hpre (hm1.dmem_eq_ro hwf his.2.2.1) (hm1.df.trans hb.df) ?_⟩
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
#guard_axioms ret_run
end ProverX64V3Clmul.Execute.SegRun.Top.Leave
