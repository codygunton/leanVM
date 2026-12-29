module

public import ProverAsm.Model.Segments.E2Facts
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Cut
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.BackDef

/-!
# Part of `Entry` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Leave.Entry`:
`reads_static0`, `errnoSlot_mem`, `EntryPre`, `Static`, `static`, `static_off`, `image_static0`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (GPowHdr TableMem DlogTableAt OffTable inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame segRunImageRegions)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (St)
@[expose] public section
/-- **A byte static at the entry** (`Serial.St`). -/
abbrev Static [Host] (c : Ctx) (p : BitVec 64) : Prop := St c c.σ0 c.bl0 c.tb0 c.m0.dmem p
/-- **What the call keeps of its entry's facts**, also after a setup of the pool in it (`EntryPre.rebase`): those of
`StartPre` that say nothing of the runtime's invariant, of the pool's state or of the objects' contents. The fields have
the names and the forms of `SegRunPre`'s; `image`, `imageStat`, `readsStat`: the read-only data, and that it and the
shared reads are static; `tabOff`: `TABLE`'s header is in none of the caller's blocks. -/
structure EntryPre [Host] (c : Ctx) : Prop where
  df : c.m0.df = false
  align : (rspOf c.m0).toNat % 16 = 8
  shared : ∃ ph, c.K.Shared c.m0.dmem (reg c.m0 .rsi) c.plan c.prog ph ∧
    WordAt c.m0.dmem (reg c.m0 .rdx + 728#64) 8 ph.program.toNat
  planWF : ProverAsm.Model.Execute.PlanWF c.plan
  ins : WalkMem.InsMatch c.plan c.prog
  readsGot : ∀ p, c.K.reads p → ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i
  image : ExecOnce.SegRunImage c.m0.dmem
  imageStat : ∀ p, InRegions segRunImageRegions p → Static c p
  readsStat : ∀ p, c.K.reads p → Static c p
  disj : Disjoint (objRegions c)
  ro : ∀ r ∈ WalkMem.roData, Mapped c.m0.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧
    Apart r.1 r.2 (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8) ∧
    ∀ i < r.2, ¬ c.σ0.own (r.1 + BitVec.ofNat 64 i)
  consts : ProverX64V3Clmul.Hints.HintsConsts c.σ0 c.m0 (c.S + segRunFrame) ∧ ProverX64V3Clmul.Hints.VtableAt c.m0.dmem ∧
    ProverX64V3Clmul.Hints.VtableOffStack c.σ0 c.m0 (c.S + segRunFrame) ∧ ProverX64V3Clmul.Hints.ConstsOffTable
  table : DlogTableAt c.σ0 c.m0.dmem c.tb0 ∧ ProverX64V3Clmul.Hints.TableOffStack c.m0 (c.S + segRunFrame) ∧
    ProverX64V3Clmul.Hints.TableBlocksOffStack c.tb0 c.m0 (c.S + segRunFrame)
  tabOff : ∀ q, InRange (addrOf ProverX64V3Clmul.Hints.tableLabel) ProverX64V3Clmul.Hints.tableBytes q → ¬ InRegions c.bl0 q
  errConsts : ErrConstsAt c.σ0 c.m0 (c.S + segRunFrame) ∧ OffTable c.tb0 errConstRegions ∧
    ∀ p, InRegions errConstRegions p → ¬ WalkMem.WalkW c.m0 c.bl0 p ∧ ¬ c.K.reads p
  roReads : ∀ p, InRegions segRunImageRegions p → ¬ c.K.reads p
  noPrint : c.plan.NoPrint
  planHead : ∀ p, InRange (reg c.m0 .rsi) 8 p → ¬ c.σ0.own p ∧ ¬ InRegions c.bl0 p ∧ (c.m0.dmem.get? p).isSome ∧
    ¬ scratchRet c.m0 (c.S + segRunFrame) p
  runRo : ProverAsm.Statement.TablesAt c.m0 (c.S + segRunFrame) ExecOnce.runRoData ∧
    NotOwned c.σ0 (ProverAsm.Statement.tableRegions ExecOnce.runRoData) ∧
    ∀ p, InRegions (ProverAsm.Statement.tableRegions ExecOnce.runRoData) p → ¬ WalkMem.WalkW c.m0 c.bl0 p ∧
      ¬ TableMem c.tb0 p ∧ ¬ c.E.writes c.m0 p
  segRo : ExecOnce.SegRunRoAt c.m0.dmem ∧ ExecOnce.RoPlaced c.E c.S c.σ0 c.bl0 c.tb0 c.m0 ExecOnce.segRunRoRegions
  segPools : SegWalk.SegPoolsAt c.m0.dmem ∧ ExecOnce.RoPlaced c.E c.S c.σ0 c.bl0 c.tb0 c.m0 SegWalk.segPoolRegions
  hole : HoleUnmapped c.m0.dmem
end
public section
variable [Host] {c : Ctx} {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d : DataMem}
  {p : BitVec 64}
/-- The read-only image is static at the entry. -/
theorem image_static0 (hpre : EntryPre c) (hp : InRegions segRunImageRegions p) : Static c p := hpre.imageStat p hp
/-- `__errno_location`'s GOT slot is one of the image's regions. -/
theorem errnoSlot_mem {i : Nat} (hi : i < 8) :
    InRegions segRunImageRegions (ProverX64V3Clmul.Hints.errnoSlot + BitVec.ofNat 64 i) :=
  ⟨(ProverX64V3Clmul.Hints.errnoSlot, 8), List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_append_right _ (.tail _ (.tail _ (.head _))))))), inRange_off0 hi⟩
/-- The shared reads are static at the entry. -/
theorem reads_static0 (hpre : EntryPre c) (hp : c.K.reads p) : Static c p := hpre.readsStat p hp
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
end ProverX64V3Clmul.Execute.SegRun.Top.Leave
