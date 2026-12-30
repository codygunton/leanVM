module

public import ProverAsm.Layout.X64.Build.Back.Facts
public import ProverAsm.Contract.Prove.ColdMovedStart
import ProverAsm.Heavy

/-!
# The build's start without the steps' lanes

The build frees the block of the steps' lanes at 2022. A fill after that can set the pool up, and the pool can lie in
that block. The proof then goes on from the moved start (`WarmStartAt.moved`), for the arguments without the lanes
(`BuildArgs.freeLanes`).

- `WarmStartAt.freeLanes`: a start of the build is one for these arguments;
- `WarmStartAt.gone_freed`: the blocks that may be gone at the setup's call are the start's line and the lanes' block.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Layout.X64.Build
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowBlocks)
open ProverAsm.Layout.X64.Build.Back (freed1)
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

public section

/-- Without the lanes' block fewer blocks are freed. -/
theorem taken_freeLanes (a : BuildArgs) : a.freeLanes.taken.Sublist a.taken :=
  (List.Sublist.refl _).append (List.nil_sublist _)

/-- The build frees the lanes' block and those of the arguments without the lanes. -/
theorem taken_split {a : BuildArgs} {b : BitVec 64 × Nat} (hb : b ∈ a.taken) : b ∈ a.freeLanes.taken ∨ b ∈ freed1 a :=
  (List.mem_append.1 hb).imp_left (List.mem_append_left _)

theorem freed1_taken {a : BuildArgs} {b : BitVec 64 × Nat} (hb : b ∈ freed1 a) : b ∈ a.taken :=
  List.mem_append_right _ hb

theorem args_freeLanes (a : BuildArgs) (m : MachineData) : (argRegions a.freeLanes m).Sublist (argRegions a m) :=
  (List.Sublist.refl _).append ((taken_freeLanes a).append (List.Sublist.refl _))

theorem caller_freeLanes (a : BuildArgs) (m : MachineData) :
    (callerRegions a.freeLanes m).Sublist (callerRegions a m) :=
  (args_freeLanes a m).append (List.Sublist.refl _)

private theorem up {rs rs' : List (BitVec 64 × Nat)} {q : BitVec 64} (h : rs.Sublist rs') (hq : InRegions rs q) :
    InRegions rs' q :=
  let ⟨r, hr, hin⟩ := hq
  ⟨r, h.subset hr, hin⟩

variable [Host] {cold : Option Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {tb : BitVec 64} {off T : Nat}
  {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs}
  {pool wp : BitVec 64} {sc : Scratches} {line0 : BitVec 64 × Nat} {m0 : MachineData}

/-- **A start of the build is one for the arguments without the steps' lanes.** -/
theorem WarmStartAt.freeLanes (F : WarmStartAt cold rt S σ0 tb off prog img steps a T pool wp sc m0) :
    WarmStartAt cold rt S σ0 tb off prog img steps a.freeLanes T pool wp sc m0 where
  rows := ⟨F.rows.logSize, F.rows.memGe, F.rows.memLe, F.rows.stepsLe, F.rows.size, F.rows.code, F.rows.trace,
    F.rows.agrees⟩
  counters := ⟨F.counters.size, F.counters.below⟩
  layout := F.layout
  admitted := F.admitted
  args := ⟨F.args.1, F.args.2.1, ⟨F.args.2.2.1.1, F.args.2.2.1.2.1, F.args.2.2.1.2.2.1, fun h ↦ absurd rfl h⟩,
    fun h ↦ absurd rfl h, F.args.2.2.2.2⟩
  liveIn := F.liveIn
  eight := F.eight
  frame := F.frame
  stackOffLive := F.stackOffLive
  align := F.align
  df := F.df
  runtime := F.runtime
  link := F.link
  buildLink := F.buildLink
  file := F.file
  loader := F.loader
  image := F.image
  imageOffFrame := F.imageOffFrame
  hole := F.hole
  tables := F.tables
  built := F.built
  tablesOff := fun q hq hx ↦ F.tablesOff q hq (up (caller_freeLanes a m0) hx)
  owned := fun b hb ↦ F.owned b ((((taken_freeLanes a).append (List.Sublist.refl _)).append
    (List.Sublist.refl _)).subset hb)
  layoutOffTaken := fun q hq hx ↦ F.layoutOffTaken q hq (up (taken_freeLanes a) hx)
  regions := ⟨fun r hr ↦ F.regions.1 r ((args_freeLanes a m0).subset hr), F.regions.2.sublist (args_freeLanes a m0)⟩
  frameOff := fun q hq hx ↦ F.frameOff q hq (up (args_freeLanes a m0) hx)
  readsOff := F.readsOff
  tbs := F.tbs
  offEq := F.offEq
  ready := F.ready
  places := F.places
  placed := F.placed
  inTask := F.inTask
  scratchOff := fun q hq hx ↦ F.scratchOff q hq (up ((caller_freeLanes a m0).cons_cons _) hx)
  offPool := fun b hb ↦ F.offPool b (((caller_freeLanes a m0).cons_cons _).subset hb)
  tlsOffImage := F.tlsOffImage
  thread := F.thread

/-- **After the build has freed the lanes, the start's line and the lanes' block may be gone.** They are off all that
the arguments without the lanes are read from. -/
theorem WarmStartAt.gone_freed (F : WarmStartAt cold rt S σ0 tb off prog img steps a 1 pool wp
    (coldScratch tb off line0) m0) :
    GoneOk S σ0 a.freeLanes m0 line0 (lineBlock line0 :: freed1 a) where
  line := List.mem_cons_self
  live b hb h0 := (List.mem_cons.1 hb).elim (fun e ↦ F.gone_line.live b (List.mem_singleton.2 e) h0) fun hb ↦
    F.arg_live (List.mem_append_left _ (freed1_taken hb))
  caller q hq hx := by
    obtain ⟨b, hb, hq⟩ := hq
    rcases List.mem_cons.1 hb with rfl | hb
    · exact F.gone_line.caller q ⟨_, List.mem_singleton_self _, hq⟩ (up ((caller_freeLanes a m0).cons_cons _) hx)
    have hbl : b ∈ σ0.live := F.arg_live (List.mem_append_left _ (freed1_taken hb))
    obtain ⟨r, hr, hx⟩ := hx
    rcases List.mem_cons.1 hr with rfl | hr
    · exact F.frame_off_live hbl hq hx
    rcases List.mem_append.1 hr with hr | hr
    · have hbn := (F.runtime.2.2.1.2.2 b hbl).2.1
      have hrn := (F.mine ((args_freeLanes a m0).subset hr)).2.1
      obtain ⟨-, p2, p3⟩ := List.pairwise_append.1 F.regions.2
      obtain ⟨p4, -, p6⟩ := List.pairwise_append.1 p2
      have hbt := freed1_taken hb
      rcases List.mem_append.1 hr with hr | hr
      · exact not_both_of_apart (p3 r hr b (List.mem_append_left _ hbt)) hrn hbn hx hq
      rcases List.mem_append.1 hr with hr | hr
      · have hr : r ∈ (List.range a.mem.pages.size).map (fun p ↦ (a.pages p, 32 * 2 ^ 16)) ++
            (if a.pagesCap = 0 then [] else [(a.pagesBuf, 8 * a.pagesCap)]) ++
            (if a.urCap = 0 then [] else [(a.urBuf, 4 * a.urCap)]) :=
          (List.mem_append.1 hr).elim id fun h ↦ absurd h List.not_mem_nil
        exact not_both_of_apart ((List.pairwise_append.1 p4).2.2 r hr b hb) hrn hbn hx hq
      · exact not_both_of_apart (p6 b hbt r hr) hbn hrn hq hx
    · exact F.layoutOffTaken q ⟨r, hr, hx⟩ ⟨b, freed1_taken hb, hq⟩
  tables q hq hx := by
    obtain ⟨b, hb, hq⟩ := hq
    rcases List.mem_cons.1 hb with rfl | hb
    · exact F.gone_line.tables q ⟨_, List.mem_singleton_self _, hq⟩ hx
    · exact F.tablesOff q hx ⟨b, List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
        (freed1_taken hb))), hq⟩

end

#guard_axioms WarmStartAt.freeLanes
#guard_axioms WarmStartAt.gone_freed

end ProverAsm.Contract.Prove.EntryImage
