module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Entry.Open
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Entry.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Env

/-!
# `walk::<Segment>`'s prologue: its environment (x86-64)

The prologue's walk (`wEntry`, `Entry/Walks.lean`) runs in the environment of the entry `m`
(`Opened.env`): the loop's regions (`Ctx.loopRegs`: the frame, the result, the run, the steps'
header, the segment), then the plan's words `8` to `80`, the stop, the program's word `16` and
`free`'s GOT slot, read-only (`entryEx`).

- `Opened.loop_disj`: the loop's regions pairwise apart at the entry;
- `Opened.env_wf`: the environment is well formed;
- `Opened.entry_match`: the entry matches `entryS`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Plan WalkState)
open ProverAsm.Model.Segments (SegOut)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (inRange_off0)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.WalkMem (PlanHdr)
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)
open ProverX64V3Clmul.Execute.LoopEntry (Kind)

@[expose] public section

/-- **The prologue's extra regions**: the plan's words `8` to `80`, the stop, the program's word
`16` (the ops' length), `free`'s GOT slot. -/
def entryEx [Kraken.Labels] (m : MachineData) (ph : PlanHdr) : List Region :=
  [(reg m .rsi + 8#64, 72), (reg m .r9, 24), (ph.program + 16#64, 8), (gotAddr "free", 8)]

section
variable [Kraken.Labels] {K : WalkKit GPow} {LK : LoopKit} {rt : Runtime} {S : Nat} {σ : RtState}
  {plan : Plan} {x : WalkState GPow × SegOut} {stop : ProverAsm.Model.Segments.Stop} {pg : Nat → BitVec 64}
  {pgt ga : BitVec 64} {n : Nat} {bl : List Region} {m : MachineData}
  (E : Opened K LK S σ plan x pg pgt ga n bl m)

/-- **The prologue's environment.** -/
def Opened.env (rt : Runtime) (stop : ProverAsm.Model.Segments.Stop) : Env :=
  (E.c rt stop).env m (entryEx m E.ph) entryRo 0

end

end

public section

section
variable [Kraken.Labels] {K : WalkKit GPow} {LK : LoopKit} {rt : Runtime} {S : Nat} {σ : RtState}
  {plan : Plan} {x : WalkState GPow × SegOut} {stop : ProverAsm.Model.Segments.Stop} {pg : Nat → BitVec 64}
  {pgt ga : BitVec 64} {n : Nat} {bl : List Region} {m : MachineData}
  (E : Opened K LK S σ plan x pg pgt ga n bl m)
  (P : SegWalkPre K rt S σ plan x stop pg pgt ga n bl m) (hS : walkFrame + 8 ≤ S)

include P hS in
/-- **The frame is in the entry's stack.** -/
theorem Opened.frame_scratch {p : BitVec 64}
    (hp : InRange (frameReg (E.c rt stop).R).1 (frameReg (E.c rt stop).R).2 p) :
    scratchRet m S p :=
  LoopEntry.frame_scratch (F := walkFrame) (pre_stackN P).1 (pre_stackN P).2 hS hp

include P hS in
theorem Opened.frame_noWrap :
    NoWrap (frameReg (E.c rt stop).R).1 (frameReg (E.c rt stop).R).2 :=
  LoopEntry.frame_noWrap (F := walkFrame) (pre_stackN P).1 (pre_stackN P).2 hS

/-- The objects, the loop's way round, pairwise apart. -/
theorem pre_objs_disj (P : SegWalkPre K rt S σ plan x stop pg pgt ga n bl m) :
    Disjoint [(reg m .rdi, walkResBytes), (reg m .rcx, runBytes), (reg m .r8, 24),
      (reg m .rdx, segBytes)] := by
  have h := LoopEntry.disjoint_sublist (List.sublist_append_left _ bl) P.disj
  exact LoopEntry.disjoint_perm (.cons _ (List.perm_append_singleton _ _).symm) h

theorem pre_objs_kind (P : SegWalkPre K rt S σ plan x stop pg pgt ga n bl m) :
    Kind (objByte m bl) [(reg m .rdi, walkResBytes), (reg m .rcx, runBytes), (reg m .r8, 24),
      (reg m .rdx, segBytes)] := by
  intro r hr
  refine ⟨(pre_objs_disj P).1 r hr, ?_, fun q hq ↦ ⟨r, ?_, hq⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> (dsimp only; decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp

include P hS in
/-- **The loop's regions pairwise apart** at the entry: the frame on the entry's stack, the
objects off it. -/
theorem Opened.loop_disj : Disjoint (E.c rt stop).loopRegs := by
  refine LoopEntry.disjoint_of_kinds (A := scratchRet m S) (B := objByte m bl)
    (l := [frameReg (E.c rt stop).R]) ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩
    (pre_objs_disj P) (fun r hr ↦ ?_) (pre_objs_kind P) fun q hs hob ↦ (pre_obj_ok P hob).2.1 hs
  · rw [List.mem_singleton.mp hr]; exact E.frame_noWrap P hS
  · rw [List.mem_singleton.mp hr]
    exact ⟨E.frame_noWrap P hS, by simp [frameReg], fun q hq ↦ E.frame_scratch P hS hq⟩

include P hS in
/-- The loop's regions: data memory, not wrapping. -/
theorem Opened.loop_ok :
    ∀ r ∈ (E.c rt stop).loopRegs, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 := by
  intro r hr
  refine ⟨?_, (E.loop_disj P hS).1 r hr⟩
  simp only [Ctx.loopRegs, Ctx.fixedRegs, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · intro i hi
    exact (pre_scratch_ok P (E.frame_scratch P hS (inRange_off0 hi))).1
  · exact P.res
  · exact P.objsMapped.2.1
  · exact P.objsMapped.2.2
  · exact P.objsMapped.1

/-- The plan's ranges, at the entry. -/
theorem Opened.planReads' (q : Region) (hq : PlanRange (E.c rt stop) q) :
    NoWrap q.1 q.2 ∧ ∀ j < q.2, K.reads (q.1 + BitVec.ofNat 64 j) :=
  E.planReads (E.c rt stop) rfl rfl rfl rfl q hq

/-- **The program's word `16`**, among the shared reads. -/
theorem Opened.prog16 (rt : Runtime) (stop : ProverAsm.Model.Segments.Stop) :
    NoWrap (E.ph.program + 16#64) 8 ∧ ∀ i < 8, K.reads (E.ph.program + 16#64 + BitVec.ofNat 64 i) := by
  obtain ⟨hnw, hr⟩ := E.planReads' (rt := rt) (stop := stop) _ (.inr (.inl rfl))
  change NoWrap (E.ph.program + 8#64) 16 at hnw
  change ∀ j < 16, K.reads (E.ph.program + 8#64 + BitVec.ofNat 64 j) at hr
  have e : E.ph.program + 16#64 = E.ph.program + 8#64 + 8#64 := by rw [BitVec.add_assoc]; rfl
  refine ⟨?_, fun i hi ↦ ?_⟩
  · unfold NoWrap at hnw ⊢
    rw [e, toNat_add_of_lt (by omega)]
    omega
  · have := hr (8 + i) (by omega)
    rwa [e, BitVec.add_assoc (E.ph.program + 8#64), ← BitVec.ofNat_add]

include P hS in
/-- **The prologue's environment is well formed.** -/
theorem Opened.env_wf : (E.env rt stop).WFRo := by
  obtain ⟨hnw5, hr5⟩ := E.planReads' (rt := rt) (stop := stop) _ (.inl rfl)
  obtain ⟨hnw7, hr7⟩ := E.prog16 rt stop
  have hgot := P.rt.2.2.2.2.1.1 "free" (by simp [runtimeSyms])
  have hloop := E.loop_disj (rt := rt) (stop := stop) P hS
  -- a region of the loop's: the frame on the stack, or an object
  have hkinds : ∀ r ∈ (E.c rt stop).loopRegs, ∀ q, InRange r.1 r.2 q →
      scratchRet m S q ∨ objByte m bl q := by
    intro r hr q hq
    simp only [Ctx.loopRegs, Ctx.fixedRegs, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | hr
    · exact .inl (E.frame_scratch P hS hq)
    · exact .inr (((pre_objs_kind P) r
        (by simpa [Opened.c, Ctx.res, Ctx.ra, Ctx.la, Ctx.sa] using hr)).2.2 q hq)
  have hpos : ∀ r ∈ (E.c rt stop).loopRegs, 0 < r.2 := by
    intro r hr
    simp only [Ctx.loopRegs, Ctx.fixedRegs, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · simp [frameReg]
    all_goals (dsimp only; decide)
  -- an extra region apart from the loop's, its bytes neither on the stack nor an object's
  have hsep : ∀ e : Region, NoWrap e.1 e.2 → 0 < e.2 →
      (∀ q, InRange e.1 e.2 q → ¬ scratchRet m S q ∧ ¬ objByte m bl q) →
      ∀ r ∈ (E.c rt stop).loopRegs, Apart e.1 e.2 r.1 r.2 := fun e hnw hp hq r hr ↦
    LoopEntry.apart_of_sep hnw (hloop.1 r hr) hp (hpos r hr) (A := fun q ↦ InRange e.1 e.2 q)
      (fun q h ↦ h) fun q hq' he ↦ (hkinds r hr q hq').elim (hq q he).1 (hq q he).2
  have hrd : ∀ q, K.reads q → ¬ scratchRet m S q ∧ ¬ objByte m bl q := fun q hq ↦
    ⟨(pre_reads_ok P hq).2.2.1, fun hob ↦ (pre_obj_ok P hob).2.2.1 hq⟩
  have hreads : ∀ {a : BitVec 64} {k : Nat}, (∀ i < k, K.reads (a + BitVec.ofNat 64 i)) →
      ∀ q, InRange a k q → ¬ scratchRet m S q ∧ ¬ objByte m bl q := fun {a k} h q hq ↦ by
    have e : q = a + BitVec.ofNat 64 (q - a).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [e]; exact hrd _ (h _ hq)
  refine LoopEnv.env_wf (E.loop_ok P hS) (fun _ _ _ _ hij ha hb ↦ LoopEntry.disjoint_getElem hloop hij ha hb)
    (fun e he ↦ ?_) (fun e he ↦ ?_) fun j j' e e' _ hro he _ ↦ ?_
  · simp only [entryEx, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨fun i hi ↦ (pre_reads_ok P (hr5 i hi)).1, hnw5⟩
    · exact ⟨P.stopOk.1, P.stopOk.2.1⟩
    · exact ⟨fun i hi ↦ (pre_reads_ok P (hr7 i hi)).1, hnw7⟩
    · exact ⟨hgot.1.1, hgot.2.1⟩
  · simp only [entryEx, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact hsep _ hnw5 (by dsimp only; decide) (hreads hr5)
    · refine hsep _ P.stopOk.2.1 (by dsimp only; decide) fun q hq ↦ ⟨(P.stopOk.2.2 q hq).2, fun hob ↦
        (P.stopOk.2.2 q hq).1 (.inl hob)⟩
    · exact hsep _ hnw7 (by dsimp only; decide) (hreads hr7)
    · refine hsep _ hgot.2.1 (by dsimp only; decide) fun q hq ↦ ?_
      have hg : gotByte q := by
        refine ⟨"free", by simp [runtimeSyms], (q - gotAddr "free").toNat, hq, ?_⟩
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      exact ⟨fun hs ↦ (pre_scratch_ok P hs).2.2 hg, fun hob ↦ (pre_obj_ok P hob).2.2.2.2.1 hg⟩
  · have hj : j < 4 := (List.getElem?_eq_some_iff.mp he).1
    have hj' : j' < 4 := by
      rename_i he'
      exact (List.getElem?_eq_some_iff.mp he').1
    exfalso
    simp only [Ctx.loopRegs, Ctx.fixedRegs, List.length_cons, List.length_nil, List.cons_append,
      List.nil_append, entryRo, List.mem_cons, List.not_mem_nil, or_false] at hro
    omega

/-- The regions' bases. -/
theorem Opened.env_regions :
    (E.env rt stop).regions[0]? = some ((E.c rt stop).R - 8#64, frameRegBytes) ∧
    (E.env rt stop).regions[1]? = some (reg m .rdi, walkResBytes) ∧
    (E.env rt stop).regions[2]? = some (reg m .rcx, runBytes) ∧
    (E.env rt stop).regions[3]? = some (reg m .r8, 24) ∧
    (E.env rt stop).regions[4]? = some (reg m .rdx, segBytes) ∧
    (E.env rt stop).regions[5]? = some (reg m .rsi + 8#64, 72) ∧
    (E.env rt stop).regions[6]? = some (reg m .r9, 24) ∧
    (E.env rt stop).regions[7]? = some (E.ph.program + 16#64, 8) ∧
    (E.env rt stop).regions[8]? = some (gotAddr "free", 8) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A pointer into a region of the environment. -/
theorem Opened.env_ptr {j : Nat} {b : BitVec 64} {sz : Nat}
    (hj : (E.env rt stop).regions[j]? = some (b, sz)) (o : Nat) :
    (Sym.ptr j (o : Int)).eval (E.env rt stop) = b + BitVec.ofNat 64 o :=
  eval_ptr hj o

/-- **The entry matches `entryS`.** -/
theorem Opened.entry_match : Match (E.env rt stop) entryS m := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := E.env_regions (rt := rt) (stop := stop)
  have hp0 : ∀ {j : Nat} {b : BitVec 64} {sz : Nat}, (E.env rt stop).regions[j]? = some (b, sz) →
      (Sym.ptr j 0).eval (E.env rt stop) = b := fun hb ↦ by
    have := E.env_ptr hb 0
    simpa using this
  have hprog : (Sym.load 5 64 8).eval (E.env rt stop) = E.ph.program := by
    show (E.env rt stop).load 5 64 8 = _
    have e : reg m .rsi + 8#64 + BitVec.ofNat 64 64 = reg m .rsi + 72#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [LoopEnv.load_of_wordAt (Env.base_eq h5) (by rw [e]; exact E.planAt.program),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine match_ofMachine_ro (by
      show RegionsOk (((E.c rt stop).loopRegs ++ entryEx m E.ph).map (·.2)) _
      exact LoopEnv.regionsOk_snd _)
    ⟨?_, (hp0 h1).symm, (hp0 h2).symm, (hp0 h3).symm, (hp0 h4).symm, ?_, (hp0 h6).symm, trivial⟩
    ⟨Env.base_eq h8, trivial⟩ trivial ⟨?_, trivial⟩
  · show rspOf m = (Sym.ptr 0 ((2800 : Nat) : Int)).eval (E.env rt stop)
    rw [E.env_ptr h0 2800]
    show rspOf m = rspOf m - BitVec.ofNat 64 walkFrame - 8#64 + BitVec.ofNat 64 2800
    rw [BitVec.sub_sub, show BitVec.ofNat 64 walkFrame + 8#64 = 2800#64 from rfl,
      show BitVec.ofNat 64 2800 = 2800#64 from rfl, BitVec.sub_add_cancel]
  · show reg m .rsi = (E.env rt stop).base 5 + BitVec.ofInt 64 (-8)
    rw [Env.base_eq h5, BitVec.add_assoc,
      show (8#64 : BitVec 64) + BitVec.ofInt 64 (-8) = 0#64 by decide, BitVec.add_zero]
  · show (Sym.load 5 64 8).eval (E.env rt stop) = (E.env rt stop).base 7 + BitVec.ofInt 64 (-16)
    rw [hprog, Env.base_eq h7, BitVec.add_assoc,
      show (16#64 : BitVec 64) + BitVec.ofInt 64 (-16) = 0#64 by decide, BitVec.add_zero]

end

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
