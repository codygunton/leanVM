module

public import Elf.X64.Sym.Cfg.Cut
public import Elf.X64.Sym.Cfg.Cut2
public import Elf.X64.Sym.Cfg.RtKeep
public import Elf.X64.Sym.Run
public import ProverAsm.Heavy
public import ProverAsm.Model.Segments.SegMachine
public import ProverX64V3Clmul.Execute.ExecOnce.Contract
public import ProverX64V3Clmul.Execute.FormatContract
public import ProverX64V3Clmul.Execute.SegRun.Top.AgreeObjsTail
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Bridge
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Cut
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Back
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.BackTail
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Write
public import ProverX64V3Clmul.Execute.SegWalk.Loop.State
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Execute.WalkMem.Handler
public import ProverX64V3Clmul.Hints.Contract
public import ProverX64V3Clmul.Hints.DlogUnique
public meta import ProverAsm.Heavy

/-!
# `segments::run` (x86-64): what its precondition gives for the whole call

- `Sofar.entry`: `Sofar` at the entry, nothing done yet;
- `Static c p`: a byte the precondition makes static at the entry (`Serial.St`: data memory, not the
  runtime's, off the stack, none of what the call writes, none of `TABLE`'s);
- `Sofar.static`: at any later cut such a byte is still none of the runtime's, in no block of the
  call's own and in none of the objects.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (GPowHdr TableMem tableNew DlogTableAt OffTable dlog_unique inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre segRunFrame segRunImageRegions)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (St image_static reads_static)
open ProverAsm.Commit.X64 (InRange.exists)
@[expose] public section
/-- **The call's entry**: `segments::run`'s precondition, and what the pool's environment reads is not
`TABLE`'s, nor is the plan's first word, which the call does not write either (`Join`'s `TableOff` at the
entry, and `planHead_static`). -/
structure EntryPre [Host] (c : Ctx) : Prop extends
    SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0 where
  tabReads : ∀ q, c.E.reads c.m0 q → ¬ TableMem c.tb0 q
  planOff : ∀ q, InRange c.pl 8 q → ¬ TableMem c.tb0 q ∧ ¬ WalkMem.WalkW c.m0 c.bl0 q
/-- **A byte static at the entry** (`Serial.St`). -/
abbrev Static [Host] (c : Ctx) (p : BitVec 64) : Prop := St c c.σ0 c.bl0 c.tb0 c.m0.dmem p
end
public section
variable [Host] {c : Ctx} {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d : DataMem}
  {p : BitVec 64}
/-- The read-only image is static at the entry. -/
theorem image_static0 (hpre : EntryPre c) (hp : InRegions segRunImageRegions p) : Static c p :=
  image_static (d := c.m0.dmem) hpre.toSegRunPre hp
/-- `__errno_location`'s GOT slot is one of the image's regions. -/
theorem errnoSlot_mem {i : Nat} (hi : i < 8) :
    InRegions segRunImageRegions (ProverX64V3Clmul.Hints.errnoSlot + BitVec.ofNat 64 i) :=
  ⟨(ProverX64V3Clmul.Hints.errnoSlot, 8), List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_append_right _ (.tail _ (.tail _ (.head _))))))), inRange_off0 hi⟩
/-- The shared reads are static at the entry. -/
theorem reads_static0 (hpre : EntryPre c) (hp : c.K.reads p) : Static c p :=
  reads_static (d := c.m0.dmem) hpre.toSegRunPre hp
/-- **A static byte at a later cut**: still data memory and none of the runtime's, in no block of the
call's own, off the stack and the objects. -/
theorem Sofar.static (h : Sofar c σ lv tb d) (hs : Static c p) :
    Good σ d p ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) p ∧ ¬ InRegions (objRegions c ++ lv) p := by
  obtain ⟨⟨h1, h2⟩, h3, h4, -⟩ := hs
  have hb : ¬ InRegions c.bl0 p := fun ⟨b, hb, hin⟩ ↦ h4 ⟨b, List.mem_append_right _ hb, hin⟩
  refine ⟨⟨fun ho ↦ ?_, h.kept p (fun h' ↦ h'.elim h1 hb) h2⟩, h3, fun ⟨r, hr, hin⟩ ↦ ?_⟩
  · rcases h.own p ho with h' | h' | h'
    · exact h1 h'
    · exact isSome_isNone h2 h'
    · exact hb h'
  · rcases List.mem_append.mp hr with hr | hr
    · exact h4 ⟨r, List.mem_append_left _ hr, hin⟩
    · exact h.lv_not_entry hr h1 hb h2 hin
/-- A static byte is none the call writes itself. -/
theorem Sofar.static_off (h : Sofar c σ lv tb d) (hs : Static c p) : ¬ Wable c lv p := fun hw ↦
  have ⟨_, h2, h3⟩ := Sofar.static h hs
  hw.elim (fun h' ↦ h2 (scratchRet_of_scratch h')) h3
end
#guard_axioms Sofar.static
end ProverX64V3Clmul.Execute.SegRun.Top.Leave
