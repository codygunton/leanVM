import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.Pass
import ProverX64V3Clmul.Execute.HintHandlersTarget
import ProverX64V3Clmul.Execute.SegRun.Top.EventsWalk
import ProverAsm.Heavy

/-!
# C6.12: the serial walk at a hint's handler

`segments::run` calls `walk::<Mem>` for the program of the loop (`Entry.lean`), with no stop. The walk comes to the handler of the loop's witness hint, which pops two cells from a stream of 22 entries. No step on
this way can fail: the prologue, the loop's head and the hint's dispatch allocate nothing.

- `EntryOf.framed`: words of our choice in the frame of the call;
- `serial_pre`: the precondition of the walk at the call;
- `serial_hint`: the run to the handler;
- **`serial_hint_met`**: all premises of the serial half of `HintHandlers`, the tag 6, hold together at that state.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Launch

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.Execute (Plan WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun.Top (Sofar Layout EnvW)
open Cells1216 (wf)

section
variable [Host] {c : SegRun.Top.Ctx} {tls : BitVec 64} {off Sw : Nat} {σ : RtState} {xb : List Region} {d : DataMem}

/-- **Words of our choice in the call's frame**, where the blocks and the objects have theirs. -/
theorem frame_puts (R : Real c tls off Sw) {pr : BitVec 64} (so : SegRun.Top.Sofar c σ (xb ++ c.bl0) c.tb0 d) (hx : ∀ b ∈ newB, b ∈ xb) (hb : ∀ e ∈ newPuts ++ objPuts c pr, Has d e) (w : Nat → BitVec 64) :
    ∃ d', SegRun.Top.Sofar c σ (xb ++ c.bl0) c.tb0 d' ∧ (∀ e ∈ newPuts ++ objPuts c pr, Has d' e) ∧ (∀ p, σ.own p → d'.get? p = d.get? p) ∧ Has d' (c.R, 2440, wf w) := by
  obtain ⟨d', so', hw, hW, hso, -, hc⟩ := frame_write so R.layout (wf w)
  exact ⟨d', so', fun e he ↦ hc e ((List.mem_append.1 he).elim (fun he ↦ .inl (List.mem_append_left _ (hx _ (newPuts_reg ▸ List.mem_map_of_mem he))))
    fun he ↦ .inr (List.mem_of_mem_tail (show reg e ∈ (SegRun.Top.objRegions c).tail from List.mem_map_of_mem (f := reg) he))) (hb e he), fun p hp ↦ hso p fun hq ↦ (so.wOk p (hW p hq)).1 hp, hw⟩

/-- **The entry for the loop with the words `w` in the call's frame.** -/
theorem EntryOf.framed (R : Real c tls off Sw) (E : EntryOf c σ xb d) (w : Nat → BitVec 64) : ∃ d', EntryOf c σ xb d' ∧ Has d' (c.R, 2440, wf w) := by
  obtain ⟨d', so, hb, ho, hw⟩ := frame_puts R E.ok.so E.blocks E.bytes w
  exact ⟨d', ⟨again_ok R so E.blocks hb, E.blocks, E.heap.frame ho, hb⟩, hw⟩

/-- The machine at the call of the walk from the call `e` of `segments::run`, in the memory `d`. -/
def walkMachine (e : SegRun.Top.Ctx) (d : DataMem) : MachineData :=
  { e.m0 with
    regs := { e.m0.regs with rsp := ⟨e.R - 8#64⟩, rdi := ⟨e.R + 1024#64⟩, rsi := ⟨e.pl⟩, rdx := ⟨e.ma⟩, rcx := ⟨e.ra⟩, r8 := ⟨e.la⟩, r9 := ⟨e.R + 1744#64⟩ }
    df := false
    dmem := d }

/-- **The walk's precondition**, with no stop, where the frame's words are 0. -/
theorem serial_pre (R : Real c tls off Sw) {q0 : BitVec 64} {plan : Plan} {prog : LeanVM.Semantics.LeanIsaProgram} (A : AgainOk c (EnvW c) theKit q0 plan prog (St 0) [] σ xb [(pl, 2128)] objB d)
    (hw : Has d (c.R, 2440, wf fun _ ↦ 0)) :
    WalkMemPre theKit c.rt c.S σ plan prog (St 0) [] .never objB c.tb0 (walkMachine (again c (EnvW c) theKit q0 plan prog (St 0) [] σ objB d) d) := by
  refine SegRun.Top.Serial.walkPre_of (c := again c (EnvW c) theKit q0 plan prog (St 0) [] σ objB d) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (A.start R.start R.layout).toSegRunPre ⟨?_, fun i hi ↦ ?_⟩ counts0.2
  · exact has_part hw 218 0 4 (by decide) (by decide) rfl
  · have h := hw (1744 + i) (by show 1744 + i < 2440; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
    exact Option.isSome_iff_exists.2 ⟨_, h⟩

omit [Host] in
theorem sizes0 : ProverAsm.Model.Segments.SizesBy (St 0) := .of_seed (fun _ ↦ rfl) rfl rfl (Nat.zero_le _)

/-- **The walk comes to the hint's handler**, and to no stop before it. -/
theorem serial_hint {k : Nat} (hp : NativeRustcX64.Placed ExecuteMem.code k) {m : MachineData} {rt : Runtime} {S : Nat} {tb : Option GPowHdr}
    (P : WalkMemPre theKit rt S σ thePlan theProg (St 0) [] .never objB tb m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + jtTarget 0 6) ∧ ∃ (x : WalkMem.Ctx) (s : LS) (L : Nat) (hp sp : BitVec 64), x.K = theKit ∧ x.rt = rt ∧ x.S = S ∧
      (s.mem, s.r) = ((St 0).1, (St 0).2.1) ∧ HintPre x s L 0 1 hp sp theHint 0 st.data) ⟨m, Host.addrOf k⟩ := by
  have hin : WalkIn .never (St 0) := ⟨nofun, sizes0⟩
  refine (entry_goes hp babyBlocksPos hin P).bind fun st1 h1 ↦ ?_
  obtain ⟨ph, s, hpc, hx, hI⟩ := h1
  obtain ⟨hm, hr, hks⟩ : s.mem = (St 0).1 ∧ s.r = (St 0).2.1 ∧ s.ks = (St 0).2.2 := ⟨congrArg (·.1) hx, congrArg (·.2.1) hx, congrArg (·.2.2) hx⟩
  refine (head_never hp rfl hpc hI rfl (by rw [hr]; rfl) (by rw [hr]; decide)).bind fun st2 h2 ↦ ?_
  have hp0 : s.r.pc = 0 := by rw [hr]; rfl
  rcases h2 with h2 | ⟨h0, -⟩
  · refine (top_step hp h2).mono fun st3 h3 ↦ ?_
    obtain ⟨s', l, h1, h2, h, sid, hi, -, hl, hg, hup, -, -, hP, -, hpc3⟩ := h3
    obtain ⟨-, rfl⟩ := plan_lists (show thePlan.lists s.r.pc = some l from hl)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    have hu : (s.mem, s.r) = (s'.mem, s'.r) := Except.ok.inj ((hintsUpTo_zero _ _ _).symm.trans hup)
    exact ⟨hpc3, _, s', _, h1, h2, rfl, rfl, rfl, by rw [← hu, hm, hr], hP⟩
  · have h0 : thePlan.hintsAt s.r.pc = [] := h0
    rw [hp0] at h0
    cases h0

/-- The code and the library of the serial walk. -/
theorem Real.walkLib (R : Real c tls off Sw) : Deployment.C6.Target.WalkLib c.rt c.S := by
  have key : ∀ f ∈ Frozen.P06.pinnedFns, ∃ k, NativeRustcX64.Placed f.2 k := R.linked.code.2
  have hs : WalkMem.walkMemCode ⊆ Frozen.P06.pinnedFns.map Prod.snd := fun b hb ↦ R.linked.code.1 (List.mem_append_left _ (SegRun.Top.walkMemCode_sub hb))
  exact ⟨WalkMemPlaced.of_codes hs key, placeValue_of_codes hs key, R.linked.keccakPool, ⟨_, _, _, _, R.runtime⟩, by rw [R.stack]; omega⟩

end

/-- **All premises of the serial half of `HintHandlers` hold together** for the witness hint of the loop (the tag 6): a state at the hint's handler, which the walk reaches from its call, with the library and the
code. The stream has 22 entries, and the hint takes two cells. -/
theorem serial_hint_met : ∃ (_ : Host) (rt : Runtime) (S k : Nat) (m0 : MachineData) (t : Nat → MachineState) (j : Nat) (x : WalkMem.Ctx) (s : LS) (L : Nat) (hp sp : BitVec 64),
    Deployment.C6.Target.WalkLib rt S ∧ NativeRustcX64.Placed ExecuteMem.code k ∧ ProverX64V3Clmul.DispKit.Trace t ∧ t 0 = ⟨m0, Host.addrOf k⟩ ∧ (t j).pc = Host.addrOf (k + jtTarget 0 6) ∧
      x.K = theKit ∧ x.rt = rt ∧ x.S = S ∧ hintTag theHint = 6 ∧ s.r.streams = #[⟨some ents, 0⟩] ∧ HintPre x s L 0 1 hp sp theHint 0 (t j).data := by
  obtain ⟨_, c, tls, off, Sw, P, l, R, -, S0⟩ := real_exists
  obtain ⟨σ, xb, d0, E0, -, -⟩ := entry_of R (warm_carried R.layout) S0
  obtain ⟨d, E, hw⟩ := E0.framed R fun _ ↦ 0
  obtain ⟨k, hk⟩ := R.walkLib.code.walk
  obtain ⟨t, ht, h0⟩ := ProverX64V3Clmul.DispKit.trace_exists (fun _ h ↦ absurd h (R.noLib _)) ⟨walkMachine (call2 c σ d) d, Host.addrOf k⟩
  obtain ⟨j, -, hpc, x, s, L, h1, h2, a1, a2, a3, a4, a5⟩ := (serial_hint hk (serial_pre R E.ok hw)).along_trace ht (by rw [h0]; exact R.base) h0
  exact ⟨_, c.rt, c.S, k, _, t, j, x, s, L, h1, h2, R.walkLib, hk, ht, h0, hpc, a1, a2, a3, rfl, by rw [show s.r = _ from congrArg Prod.snd a4]; rfl, a5⟩

#guard_axioms serial_hint_met

end ProverX64V3Clmul.Runtime.Witness.Joint.Launch
