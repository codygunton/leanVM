module

public import ProverX64V3Clmul.Execute.SegWalk.AllocArm.Path
public import ProverX64V3Clmul.Execute.SegWalk.AllocKit.StepArm
public import ProverX64V3Clmul.Execute.SegWalk.AllocKit.LoopLift
public import ProverX64V3Clmul.Execute.SegWalk.Loop.HintExits
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `AllocArm` handler (x86-64): the loop's obligation

`hintOk`: hint `4` (`AllocArm`) meets `Loop.HintOk`, given `ExecError::new`, the cache's insert,
`over`, the events' `grow_one`, `spread` and `GPow::find` (on its stack `T` below its frame) on
the callees' stack below the walk's frame. From the loop's `HintPre`: the handler's precondition
(`AllocKit.Pre`), the hint's fields in full (`HintPre.armFields`) and its sizes' slice only read
(`armAt`: the slice's bytes are among the shared reads, `HintPre.refReads`, so none of the loop's
own regions, the runtime's, `TABLE`'s or the callees' stack); then the handler's contract
(`arm_spec`), lifted by `AllocKit.hint_post_alloc` with the exits `armExits`. The model:
`runHintS` of the hint is `armE` (`arm_step`), which keeps the rows, the pending counts and the
bumps (`armE_keeps`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.AllocArm

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Loop
open ProverX64V3Clmul.Execute.WalkMem (hintTag)
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow babyTable)

public section

/-- **`armE` keeps the rows, the pending counts and the bumps** where it succeeds. -/
theorem armE_keeps {s : SegMem GPow} {fp nf ptr sel nf' : Nat} {sizes : List Nat}
    {s' : SegMem GPow} (h : AllocKit.armE s fp nf ptr sel sizes = .ok (nf', s')) :
    SegKeeps s s' :=
  AllocKit.cellThen_keeps (fun _ _ _ _ h1 ↦ AllocKit.logThen_keeps (fun _ _ _ _ h2 ↦ by
    split at h2
    · exact AllocKit.allocE_keeps h2
    · cases h2) h1) h

variable [Host] {k : Nat} {c : Ctx} {s : LS} {m : MachineData} {i n : Nat} {hp sp : BitVec 64}
  {sid : Nat}

/-- **The sizes' slice** is among the shared reads. -/
theorem armAt_reads {ptr sel : Nat} {sizes : List Nat} (P : HintPre c s i n hp sp (.allocArm ptr sel sizes) sid m) {p : BitVec 64}
    (hw : WordAt m.dmem (hintAddr hp i + 24#64) 8 p.toNat) {x : BitVec 64} (hx : InRange p (4 * sizes.length) x) : c.K.reads x := by
  obtain ⟨-, -, _, -, hlen', -⟩ := P.armFields ptr sel sizes rfl
  exact P.refReads x (show ∃ sp len : Nat, WordAt m.dmem (hintAddr hp i + 24#64) 8 sp ∧
      WordAt m.dmem (hintAddr hp i + 32#64) 8 len ∧ InRange (BitVec.ofNat 64 sp) (4 * len) x from
    ⟨p.toNat, sizes.length, hw, hlen', by rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩)

/-- **The hint `AllocArm { ptr, sel, sizes }` at its handler's entry** (`ArmAt`): its fields in
full; a non-empty sizes' slice only read, its bytes among the shared reads. -/
theorem armAt {ptr sel : Nat} {sizes : List Nat}
    (P : HintPre c s i n hp sp (.allocArm ptr sel sizes) sid m) :
    AllocKit.ArmAt (c.hctx s (hintAddr hp i) sid m) ptr sel sizes := by
  have hF := P.armFields ptr sel sizes rfl
  refine ⟨hF, fun p hw hlen ↦ ?_⟩
  have H := P.on.held
  have O := P.on.on.held
  obtain ⟨-, -, p', hw', hlen', hmap, hnw, -⟩ := hF
  obtain rfl : p = p' := BitVec.eq_of_toNat_eq (hw.2.symm.trans hw'.2)
  have hpos : 0 < 4 * sizes.length := by omega
  -- The slice's bytes are shared reads.
  have hreads : ∀ x, InRange p (4 * sizes.length) x → c.K.reads x := fun x hx ↦ armAt_reads P hw hx
  -- So none of the loop's own regions'.
  have own : ∀ b ∈ s.ownRegions c, ∀ x, InRange p (4 * sizes.length) x → InRange b.1 b.2 x →
      False := fun b hb x hx hbx ↦ H.reads x ⟨b, hb, hbx⟩ (hreads x hx)
  have hfrL : (c.R - 8#64, frameRegBytes) ∈ c.loopRegs := List.mem_of_getElem? c.loopRegs_frame
  have hsaL : (c.sa, segBytes) ∈ c.loopRegs := List.mem_append_right _ List.mem_cons_self
  have hnwW : NoWrap (c.R - 8#64 - BitVec.ofNat 64 c.hS) (c.hS + 16) := by
    have := ProverX64V3Clmul.Execute.SegWalk.stack_noWrap P.on.on.rt.1
    rwa [P.on.rsp, c.win_eq] at this
  refine
    { mapped := hmap
      noWrap := hnw
      notOwned := fun x ⟨r, hr, hx⟩ ↦ by
        rw [List.mem_singleton.1 hr] at hx
        exact (H.readsOk x (hreads x hx)).1
      frame := apart_of_bytes (x := (p, _)) (b := (c.R - 8#64, frameRegBytes)) hnw
        (H.disj.1 _ ((c.loopRegs_sublist s).subset hfrL)) hpos (show 0 < frameRegBytes by decide)
        (own _ (c.loopRegs_own s _ hfrL))
      seg := fun r hr ↦ ?_
      table := fun r hr ↦ ?_
      stack := apart_of_bytes (x := (p, _)) (b := (_, c.hS + 16)) hnw hnwW hpos (by omega)
        fun x hx hst ↦ (H.readsOk x (hreads x hx)).2.2.2 (by rw [c.win_eq]; exact hst) }
  · simp only [List.mem_append, List.mem_cons] at hr
    rcases hr with (rfl | hpg) | hb
    · exact apart_of_bytes (x := (p, _)) hnw (O.disj.1 _ List.mem_cons_self) hpos (show 0 < segBytes by decide)
        (own _ (c.loopRegs_own s _ hsaL))
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hpg
      exact apart_of_bytes (x := (p, _)) hnw
        (O.disj.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_append_left _ hpg))))))
        hpos (Nat.mul_pos (by decide) (by decide))
        (own _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpg))))))
    · exact apart_of_bytes (x := (p, _)) hnw (O.disj.1 _ (mem_segRegions hb)) hpos (O.pos r hb)
        (own _ (List.mem_append_left _ (List.mem_append_right _ hb)))
  · rw [List.mem_singleton.1 hr]
    refine ⟨apart_of_bytes (x := (p, _)) (b := (_, tableBytes)) hnw O.table.2.1 hpos (show 0 < tableBytes by decide)
      fun x hx ht ↦ (H.readsOk x (hreads x hx)).2.2.1 (.inl ht), fun y hy b hb ↦ ?_⟩
    have ht := O.table
    change s.tb = some y at hy
    rw [hy] at ht
    exact apart_of_bytes (x := (p, _)) hnw (ht.2.2.2.2.2.2.2.2.1.1 b (List.mem_cons_of_mem _ hb))
      hpos (tableBlocks_pos ht.2.2.2.2.2.1 b hb)
      fun x hx hbx ↦ (H.readsOk x (hreads x hx)).2.2.1 (.inr ⟨y, hy, b, hb, hbx⟩)

variable {K : WalkKit GPow} {LK : LoopKit} {E : RunCfg} {rt : Runtime} {S : Nat}

/-- **`AllocArm` meets the loop's obligation** (`HintOk`, hint `4`), given `ExecError::new`, the
cache's insert, `over`, the events' `grow_one`, `spread` and `GPow::find` (on `T`,
`T + findFrame` the callees') on the callees' stack below the walk's frame and its return slot. -/
theorem hintOk (hR : E.Ok) (hF : E.Full) (hE : ExecErrorNewE E rt (S - (walkFrame + 8)))
    (hI : CacheInsertE E rt (S - (walkFrame + 8))) (hO : OverE E rt (S - (walkFrame + 8)))
    (hG : GrowOneE E ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      rt (S - (walkFrame + 8)))
    (hSp : SpreadE E rt (S - (walkFrame + 8))) (hFd : FindE E rt (S - (walkFrame + 8))) : Loop.HintOk E K LK rt S 4 := by
  intro k hpl c s i n hp sp h sid m hIs htag P hL hroom
  obtain ⟨-, -, hrt, hS⟩ := hIs
  obtain ⟨ptr, sel, sizes, rfl⟩ : ∃ ptr sel sizes, h = .allocArm ptr sel sizes := by
    cases h with
    | allocArm ptr sel sizes => exact ⟨ptr, sel, sizes, rfl⟩
    | _ => simp [hintTag] at htag
  subst hrt hS
  have Pre : AllocKit.Pre (c.hctx s (hintAddr hp i) sid m) s.r.nextFree :=
    { P.toHandler with locals2 := P.locals2, nfW := P.on.held.nextFree }
  have hOn : SegWalk.On E k (c.hctx s (hintAddr hp i) sid m) := ⟨hpl, hR, hF, hL.hctx hroom _ _, hL.at P.hintReads.2⟩
  show Eventually E.tr _ (⟨m, Host.addrOf (k + 384)⟩ : MachineState)
  refine AllocKit.hint_post_alloc hR hL P (exits := AllocKit.armExits)
    (fun e he ↦ by simp only [AllocKit.armExits, List.mem_cons, List.not_mem_nil, or_false] at he
                   rcases he with rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun e he ↦ by
      simp only [AllocKit.armExits, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact Arith.exits_ok hR hpl 9660 (by simp [Arith.errExits])
      · exact exit_10190 hR hpl
      · exact exit_9580 hR hpl
      · exact exit_9874 hR hpl
      · exact exit_9593 hR hpl)
    (AllocKit.arm_step _ _ _ _ _ _) (fun _ _ h ↦ armE_keeps h)
    (arm_spec hOn (hroom.mono (show 2 ≤ 1 + 6 by decide) (by decide)) hE hI hL.cache hO hG hSp hFd Pre (armAt P) fun p hw d x hx ↦ hL.reads d x (armAt_reads P hw hx))

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.AllocArm.armAt
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.AllocArm.hintOk

end ProverX64V3Clmul.Execute.SegWalk.AllocArm
