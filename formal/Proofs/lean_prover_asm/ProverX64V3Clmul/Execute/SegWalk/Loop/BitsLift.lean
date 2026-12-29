module

public import ProverX64V3Clmul.Execute.SegWalk.PutEach.Contract
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.HeapBase
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.BitsBase
public import ProverX64V3Clmul.Execute.SegWalk.Loop.HintLift
public import ProverX64V3Clmul.Execute.SegWalk.Loop.HintExits
import ProverX64V3Clmul.Execute.SegWalk.GLog.Model
import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Observe

/-!
# `walk::<Segment>`'s bit and limb hints (x86-64): the loop's obligation, shared

The bit and limb handlers (`Log2Ceil`, `BitDecompose`, `BitDecomposeExp`, `WindowsExp`,
`DigitDecomposeExp`, `FieldLimbs`) end as `PutEach.HSpec` says. `hint_post_hspec` lifts such an
end to the loop's `HintPost`, given that `runHintS` of the hint is the handler's model `res` with
the run unchanged, and that a machine `res` succeeds with keeps the rows, the pending counts and
the bumps; the error exits are `PutEach.errExits`, through the frame's scratch `528..608`
(`exit_10233`'s).

The model's parts keep the rows, the pending counts and the bumps: `heapBase_keeps`,
`bitsBase_keeps`, `putEachSeg_keeps`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (Fault Run RHint runHintS heapBaseS bitsBaseS maxCells PresS)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.PutEach (HSpec errExits putEachSeg putEachSeg_succ)

public section

/-- **What a bit or limb hint's machine keeps**: the rows, the pending counts, the bumps. -/
abbrev SegKeeps (s s' : SegMem GPow) : Prop :=
  s'.seg.rows = s.seg.rows ∧ s'.seg.pending = s.seg.pending ∧ s'.seg.nbump = s.seg.nbump

theorem SegKeeps.rfl' (s : SegMem GPow) : SegKeeps s s := ⟨rfl, rfl, rfl⟩

theorem SegKeeps.trans {s t u : SegMem GPow} (h : SegKeeps s t) (h' : SegKeeps t u) :
    SegKeeps s u :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

/-- `observe` keeps them. -/
theorem observe_segKeeps (s : SegMem GPow) (c : Nat) : SegKeeps s (s.observe c).2 :=
  have o := Arith.Back.observe_keeps s c
  ⟨o.2.2.1, o.2.2.2.1, o.1⟩

/-- `put` keeps them. -/
theorem put_segKeeps (s : SegMem GPow) (c : Nat) (v : LeanVM.Parameters.E) :
    SegKeeps s (s.put c v) :=
  ⟨SegMem.put_rows _ _ _, SegMem.put_pending _ _ _, SegMem.put_nbump _ _ _⟩

/-- **`putEachSeg` keeps them**: each of its writes is a `put`. -/
theorem putEachSeg_keeps (s : SegMem GPow) (b : Nat) (f : Nat → LeanVM.Parameters.E) :
    ∀ j, SegKeeps s (putEachSeg s b f j)
  | 0 => SegKeeps.rfl' s
  | j + 1 => by
    rw [putEachSeg_succ]
    exact (putEachSeg_keeps s b f j).trans (put_segKeeps _ _ _)

/-- **`heapBaseS` keeps them**: `observe`'s machine and `g_log_below`'s do. -/
theorem heapBase_keeps {cell b : Nat} {s s' : SegMem GPow}
    (h : heapBaseS (M := SegMem GPow) cell s = .ok (b, s')) : SegKeeps s s' := by
  let P : SegMem GPow → Prop := SegKeeps s
  have hget : ∀ c, PresS P (ProverAsm.Model.Execute.Machine.getS c) := fun c m a m' hm hx ↦ by
    have e : m' = (ProverAsm.Model.Execute.Machine.get m c).2 :=
      (congrArg Prod.snd (Except.ok.inj hx)).symm
    rw [e, get_seg]
    exact hm.trans (observe_segKeeps m c)
  have hlog : ∀ x bd f, PresS P (ProverAsm.Model.Execute.Machine.gLogOrS x bd f) :=
    fun x bd f m a m' hm hx ↦ by
      have hk : SegKeeps m (m.gLogBelow x bd).2 :=
        ⟨gLogBelow_rows m x bd, gLogBelow_pending m x bd, gLogBelow_nbump m x bd⟩
      rw [gLogOrS_seg, gLogE] at hx
      rcases hb : m.gLogBelow x bd with ⟨_ | k, m1⟩ <;> rw [hb] at hx hk
      · simp [gLogRes] at hx
      · simp only [gLogRes, Except.ok.injEq, Prod.mk.injEq] at hx
        obtain ⟨-, rfl⟩ := hx
        exact hm.trans hk
  refine (?_ : PresS P (heapBaseS cell)) s b s' (SegKeeps.rfl' s) h
  unfold heapBaseS
  repeat' first
    | with_reducible exact ProverAsm.Model.Execute.PresS.lift _
    | with_reducible exact hget _
    | with_reducible exact hlog _ _ _
    | with_reducible refine ProverAsm.Model.Execute.PresS.bind ?_ fun _ ↦ ?_

/-- **`bitsBaseS` keeps them**: a stack destination keeps the machine, a heap one is
`heap_base`'s. -/
theorem bitsBase_keeps {fp nbits b : Nat} {bits : LeanVM.Prover.Exec.BitsDest}
    {s s' : SegMem GPow} (h : bitsBaseS (M := SegMem GPow) fp bits nbits s = .ok (b, s')) :
    SegKeeps s s' := by
  cases bits with
  | stack base =>
    by_cases hr : fp + base + nbits ≤ maxCells
    · rw [ObsKit.bits_stack_ok hr] at h
      cases h
      exact SegKeeps.rfl' s
    · rw [ObsKit.bits_stack_err (by omega)] at h
      cases h
  | heap p =>
    by_cases hc : fp + p < maxCells
    · rcases hh : heapBaseS (M := SegMem GPow) (fp + p) s with f | ⟨hb, s1⟩
      · rw [ObsKit.bits_heap_err hc hh] at h
        cases h
      · by_cases hr : hb + nbits ≤ maxCells
        · rw [ObsKit.bits_heap_ok hc hh hr] at h
          cases h
          exact heapBase_keeps hh
        · rw [ObsKit.bits_heap_run_err hc hh (by omega)] at h
          cases h
    · rw [ObsKit.bits_heap_cell_err (by omega)] at h
      cases h

variable [Host] {E : RunCfg} {k : Nat} {c : Ctx} {s : LS} {i n : Nat} {hp sp : BitVec 64} {h : RHint}
  {sid : Nat} {m : MachineData}

/-- **A bit or limb handler's end lifted to the loop's** (`HintPost`): from its entry at
directive `entry`, `PutEach.HSpec` of the model `res` with frame writes `fw` that miss the
loop's (`HintKeep`), `runHintS` of the hint `res` with the run unchanged, and `res`'s machine
keeping the rows, the pending counts and the bumps. -/
theorem hint_post_hspec (hR : E.Ok) (hI : LoopIn E c s m) (hpl : Placed SegmentsSegment.code k) (P : HintPre c s i n hp sp h sid m)
    {entry : Nat} {fw : BitVec 64 → Prop} (hfw : ∀ p, fw p → ¬ HintKeep c p)
    {res : Except Fault (SegMem GPow)} (hrun : runHintS s.r h sid s.mem = res.map (s.r, ·))
    (hkeep : ∀ s', res = .ok s' → SegKeeps s.mem s')
    (H : HSpec E k entry (c.hctx s (hintAddr hp i) sid m) fw res) :
    Eventually E.tr (HintPost E c k s h sid m) ⟨m, Host.addrOf (k + entry)⟩ := by
  refine Eventually.bindR H fun st hst ↦
    hint_post hR hI P (fw := fw) (kept := PutEach.kept) (by simp [PutEach.kept]) hfw
      (exits := errExits) (sc := [(528, 80)]) (by decide) (fun e he ↦ by
        simp only [errExits, List.mem_cons, List.not_mem_nil, or_false] at he
        have hsub : ∀ r ∈ ([] : List (Nat × Nat)), r ∈ [(528, 80)] := by simp
        rcases he with rfl | rfl | rfl | rfl
        · exact (exit_9580 hR hpl).mono hsub
        · exact (exit_9593 hR hpl).mono hsub
        · exact (exit_10190 hR hpl).mono hsub
        · exact exit_10233 hR hpl) ?_
  unfold HintOut
  rcases hst with ⟨hpc, s', hres, hN⟩ | ⟨e, he, hpc, f, tag, s', hres, hrows, hO, h93⟩ | hs
  · exact .inl ⟨hpc, s.r, s', by rw [hrun, hres]; rfl, hN, ⟨rfl, rfl, rfl, rfl, rfl⟩,
      hkeep s' hres⟩
  · have hrun' : runHintS s.r h sid s.mem = .error f := by rw [hrun, hres]; rfl
    refine .inr (.inl ?_)
    simp only [errExits, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨9580, by simp [errExits], hpc, f, tag, s', hrun', hO, trivial, hrows⟩
    · exact ⟨9593, by simp [errExits], hpc, f, tag, s', hrun', hO, h93 rfl, hrows⟩
    · exact ⟨10190, by simp [errExits], hpc, f, tag, s', hrun', hO, trivial, hrows⟩
    · exact ⟨10233, by simp [errExits], hpc, f, tag, s', hrun', hO, trivial, hrows⟩
  · exact .inr (.inr (.inr hs))

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.heapBase_keeps
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.bitsBase_keeps
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.hint_post_hspec

end ProverX64V3Clmul.Execute.SegWalk.Loop
