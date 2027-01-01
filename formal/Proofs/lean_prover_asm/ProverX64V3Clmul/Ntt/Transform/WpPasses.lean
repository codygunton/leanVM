module

public import ProverX64V3Clmul.Ntt.Transform.WpLoop
public import ProverX64V3Clmul.Ntt.GatheredRun.Closed
public import ProverAsm.Runtime.X64.LoneClaim
import ProverAsm.Heavy

/-!
# `transform`: all the gathered passes whose source is in the window (461 to 820)

- `Call.PassEnv`: what the code from 438 to 820 needs of the call and its callees.
- `Call.Head`: at a pass's head (461), from the layer `s`: the record between two passes, and the pass's source in the
  window. `Call.Tail`: at the end of a pass (452). `Call.Past`: past the passes (820).
- `Call.PassEnv.pool_pass`: a pass on the pool, from 619 to its end.
- `Call.PassEnv.passes`: the induction on the passes. The plan's layers are done, or a stop is reached.

The premise `Call.InlRuns` is the inline call of a pass's task closure (728): with one thread, or for a pass of one
task, `transform` runs the closure itself. `Call.PassEnv.inlRuns` (`WpInline.lean`) proves it.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.GatheredRun

set_option Elab.async false

@[expose] public section

section
variable [Host]

/-- **What the code from 438 to 820 needs**: the placed code of `transform`, of the closure and of the closure's
callees, the stops `Stp` of a refused `posix_memalign`, the entry's facts, the caller's memory, `S` bytes of stack for a claim, the C library's contracts on the
thread's block, and the pool's contract. -/
structure Call.PassEnv (c : Call) (Stp : MachineState → Prop) (it : BitVec 64) (k S : Nat) : Prop where
  code : NativeRustcX64.Placed AdditiveNttF64Transform.code k
  run : ∃ kg, NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code kg
  register : ∃ kr, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr
  alloc : ∃ ka, NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka
  finish : ∃ kf, NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf ∧
    ∀ st, ClaimNull (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → Stp st
  ok : StopsOk Stp
  lanes : c.a.numNtts ≤ 4096
  num : ∃ ks kl k0 k1 k2 kt, NumPlaced ks kl k0 k1 k2 kt
  lib : LoneLib c.rt (c.sc.tbs 0)
  pre : Pre c
  itOk : c.ItOk it
  addr : it = c.sc.tbs 0 + addrOf inTaskDtpoffLabel
  clear : WordAt c.m0.dmem it 1 0
  inTask : c.InTaskTls it
  arg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q
  offShared : c.OffShared it
  pub : c.PubShared it
  inl : c.InlShared it
  tls : c.ScratchTls it
  pass : c.PassShared it
  caller : c.CallerOff it
  callerPool : c.CallerPool it
  msg : ReadsLanes c.T c.a.N c.a.numNtts c.a.start → c.a.msgPtr ≠ 0#64
  stack : S + 1384 ≤ c.S
  room : c.rt.budget + 2384 ≤ S
  drain : DrainSpecMachine c.rt S c.cell c.sc.off

/-- **Memory at a cut of a pass** from the layer `s`, before it runs: the record, and the pass's source. -/
def Call.Before (c : Call) (it : BitVec 64) (s : Nat) (inP : Bool) (σ : RtState) (ls : Nat → BitVec 64 × Nat)
    (d : DataMem) : Prop := c.LateP it σ ls d ∧ c.SrcRows s inP d

/-- **Memory between two passes**, the layers from `start` to `s` done. -/
def Call.Done (c : Call) (it : BitVec 64) (s : Nat) (d : DataMem) : Prop := ∃ σ ls, c.LateP it σ ls d ∧ c.RowsAt s d

/-- **At a pass's head** (461), from the layer `s`. -/
def Call.Head (c : Call) (k : Nat) (it : BitVec 64) (s : Nat) (inP : Bool) (st : MachineState) : Prop :=
  ∃ σ ls, c.LandsM k c.RtGone (c.Before it s inP σ ls) c461k (c.WAt it s (winSrc inP).tag) st

/-- **At the end of a pass** (452) from the layer `s`, its source's tag `t`. -/
def Call.Tail (c : Call) (k : Nat) (it : BitVec 64) (s t : Nat) (st : MachineState) : Prop :=
  c.LandsM k c.RtGone (c.Done it (s + c.gAt s)) c452 (fun g d => c.WAt it s t g d ∧ (g 83).toNat = c.gAt s) st

/-- **Past the gathered passes** (820): the layers up to `deep_start` are done. -/
def Call.Past (c : Call) (k : Nat) (it : BitVec 64) (st : MachineState) : Prop :=
  ∃ s t, c.LandsM k c.RtGone (c.Done it (planDeepStart c.T c.a.N c.a.numNtts c.a.start)) c820p (c.WAt it s t) st

/-- **The inline call of a pass's task closure** (728), for every pass whose source is in the window: a stop, or the end
of the pass. -/
def Call.InlRuns (c : Call) (Stp : MachineState → Prop) (k : Nat) (it : BitVec 64) : Prop :=
  ∀ s inP σ ls st, c.LayerOk s → c.LandsM k c.RtGone (c.Before it s inP σ ls) c728 (c.WInl it s inP) st →
    Eventually (step1 Host.exe) (fun st' => Stp st' ∨ c.Tail k it s (winSrc inP).tag st') st

end

end

public section

section
variable [Host] {Stp : MachineState → Prop} {k S : Nat} {c : Call} {it : BitVec 64} {s : Nat} {inP : Bool} {σ : RtState}
  {ls : Nat → BitVec 64 × Nat} {st : MachineState}

/-- The stack of a dispatch. -/
theorem Call.PassEnv.pool (H : c.PassEnv Stp it k S) : S + drainFrame + 624 ≤ c.S := by
  have := H.stack
  have : drainFrame = 128 := rfl
  omega

/-- **The code's own writes keep the window's words.** -/
theorem Call.PassEnv.window (H : c.PassEnv Stp it k S) {d d' : DataMem} (hw : SameOutside d d' (c.WD it)) :
    ∀ b < 8 * (c.a.windowRows * c.a.numNtts), d'.get? (c.a.w + BitVec.ofNat 64 b) =
      d.get? (c.a.w + BitVec.ofNat 64 b) :=
  fun _ hb => hw _ fun hx => (H.pre.wd_quiet H.itOk H.inl H.pub H.caller H.callerPool hx).1.window
    (ProverAsm.Runtime.inRange_ofLt hb)

/-- The code's own writes keep the memory before a pass. -/
theorem Call.PassEnv.before (H : c.PassEnv Stp it k S) : c.Stable it (c.Before it s inP σ ls) :=
  fun _ _ ⟨h1, h2⟩ hk hw => ⟨h1.write H.pre H.itOk H.inl H.pub H.caller H.callerPool hk hw,
    h2.keep H.pre (H.window hw)⟩

/-- The code's own writes keep the memory between two passes. -/
theorem Call.PassEnv.done (H : c.PassEnv Stp it k S) : c.Stable it (c.Done it s) :=
  fun _ _ ⟨σ, ls, h1, h2⟩ hk hw => ⟨σ, ls, h1.write H.pre H.itOk H.inl H.pub H.caller H.callerPool hk hw,
    h2.keep (H.window hw)⟩

/-- **A pass on the pool**, from directive 619 to its end. -/
theorem Call.PassEnv.pool_pass (H : c.PassEnv Stp it k S) (hl : c.LayerOk s)
    (h : c.LandsM k c.RtGone (c.Before it s inP σ ls) c619 (c.WPool it s inP) st) :
    Eventually (step1 Host.exe) (fun st' => Stp st' ∨ c.Tail k it s (winSrc inP).tag st') st := by
  obtain ⟨⟨g, hA⟩, hL, hR⟩ := h
  obtain ⟨kg, hkg⟩ := H.run
  obtain ⟨kr, hkr⟩ := H.register
  obtain ⟨ka, hka⟩ := H.alloc
  obtain ⟨kf, hkf, hnull⟩ := H.finish
  obtain ⟨_, _, _, _, _, _, P⟩ := H.num
  have hroom := H.room
  refine (Call.wPool_gathered H.code hkg hkr hka hkf H.ok hnull (P.wide (Nat.le_refl 1824)) H.pre hl H.offShared H.pub H.inl H.tls
    H.pass H.pool (by omega) (by omega) H.lanes H.drain hA hL).bind fun st1 h1 => ?_
  rcases h1 with h1 | ⟨ev, tb, stream, m, -, -, hS0, hG⟩
  · exact .done _ (.inl h1)
  refine (hG.at452 hS0 hL H.code H.pre hl H.itOk H.arg H.pub H.inl H.caller H.callerPool H.pool (fun _ hq => hq)
    hA).mono fun st2 ⟨h2, ⟨σ', ls', h3⟩, h4⟩ => .inr ⟨⟨g, h2⟩, σ', ls', h3, ?_⟩
  exact hG.rows hS0 hL H.pre hl H.inl H.pool h4 hR

/-- **A pass**, from its head to its end. -/
theorem Call.PassEnv.one_pass (H : c.PassEnv Stp it k S) (hI : c.InlRuns Stp k it) (hl : c.LayerOk s)
    (h : c.Head k it s inP st) :
    Eventually (step1 Host.exe) (fun st' => Stp st' ∨ c.Tail k it s (winSrc inP).tag st') st := by
  obtain ⟨σ, ls, h⟩ := h
  refine (Call.wDispatch H.pre H.code hl H.before h).bind fun st1 h1 => ?_
  rcases h1 with h1 | h1
  · exact hI s inP σ ls st1 hl h1
  · exact H.pool_pass hl h1

omit [Host] in
/-- A pass has a layer. -/
theorem Call.LayerOk.pos (hl : c.LayerOk s) : 0 < c.gAt s := by
  have h1 : 1 ≤ planFit (2 ^ 17) c.a.numNtts := (Nat.le_log2 (by omega)).mpr (Nat.le_max_right _ _)
  have h2 := hl.2
  unfold Call.gAt
  omega

/-- **From the end of a pass past all the passes.** -/
theorem Call.PassEnv.passes (H : c.PassEnv Stp it k S) (hI : c.InlRuns Stp k it) : ∀ (n s t : Nat) (st : MachineState),
    planDeepStart c.T c.a.N c.a.numNtts c.a.start - s ≤ n → c.LayerOk s → c.Tail k it s t st →
      Eventually (step1 Host.exe) (fun st' => Stp st' ∨ c.Past k it st') st
  | 0, s, _, _, hn, hl, _ => by
    have := hl.2
    omega
  | n + 1, s, t, st, hn, hl, h => by
    obtain ⟨⟨g, hA⟩, hd⟩ := h
    have hpos := hl.pos
    refine (Call.w452 H.pre H.code hl H.done hA hd).bind fun st1 h1 => ?_
    rcases h1 with ⟨hlt, hB, σ, ls, h1, h2⟩ | ⟨he, h1⟩
    · have hl' : c.LayerOk (s + c.gAt s) := ⟨Nat.le_trans hl.1 (Nat.le_add_right _ _), hlt⟩
      refine (H.one_pass (inP := false) hI hl' ⟨σ, ls, hB, h1, h2⟩).bind fun st2 h3 => ?_
      rcases h3 with h3 | h3
      · exact .done _ (.inl h3)
      · exact H.passes hI n (s + c.gAt s) _ st2 (by omega) hl' h3
    · rw [he] at h1
      exact .done _ (.inr ⟨s, t, h1⟩)

/-- **All the gathered passes after a transpose**, from the first pass's head. -/
theorem Call.PassEnv.all (H : c.PassEnv Stp it k S) (hI : c.InlRuns Stp k it) (hl : c.LayerOk s) (h : c.Head k it s inP st) :
    Eventually (step1 Host.exe) (fun st' => Stp st' ∨ c.Past k it st') st :=
  (H.one_pass hI hl h).bind fun st1 h1 => h1.elim (fun h1 => .done _ (.inl h1)) fun h1 =>
    H.passes hI _ s _ st1 (Nat.le_refl _) hl h1

/-- **After the transpose**, from directive 439 to the first pass's head: the record and the transpose's tiles give the
memory before the pass. -/
theorem Call.PassEnv.head (H : c.PassEnv Stp it k S) {g : Nat → BitVec 64}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c439t (fun g d => c.TiledAt it g d ∧ g 47 = g 30) g st
      (rtRel c.RtGone)) (hL : c.Late it σ ls st.data.dmem) :
    Eventually (step1 Host.exe) (c.Head k it c.a.start true) st :=
  (Call.s439t H.pre H.code (H.before (s := c.a.start) (inP := true)) hA
    ⟨hL.lateP, rfl, hL.core.out.block H.pre⟩).mono fun _ h => ⟨σ, ls, h⟩

end

end

#guard_axioms Call.PassEnv.pool_pass
#guard_axioms Call.PassEnv.all
#guard_axioms Call.PassEnv.head

end ProverX64V3Clmul.Ntt.Transform
