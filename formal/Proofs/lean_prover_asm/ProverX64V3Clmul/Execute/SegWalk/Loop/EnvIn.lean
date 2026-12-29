module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Inv
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Env

/-!
# `walk::<Segment>`'s loop under a run (x86-64): a piece's walk

`FixedIn E c`: the regions of a piece's environment that every piece has (`Ctx.loopRegs`: the frame, the result, the `Run`, the header of the Keccak steps' `Vec`, the
segment) are bytes of the run `E`; `LoopIn.fixed`, `CallIn.fixed`. `FixedIn.walk`: a walk in a piece's environment (`Ctx.env`) is a run of `E`, its extra regions
readable, and writable where they are not read-only.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Hints (inRange_off0)

@[expose] public section

/-- **The regions that every piece of the loop has are the run's** (see the module's docstring). -/
def FixedIn (E : RunCfg) (c : Ctx) : Prop := ∀ r ∈ c.loopRegs, Owns E (InRange r.1 r.2)

end

public section

variable {E : RunCfg} {c : Ctx}

private theorem fixedIn_of (hf : Owns E (InRange (frameReg c.R).1 (frameReg c.R).2)) (h1 : Owns E (InRange c.res walkResBytes)) (h2 : Owns E (InRange c.ra runBytes))
    (h3 : Owns E (InRange c.la 24)) (h4 : Owns E (InRange c.sa segBytes)) : FixedIn E c := by
  intro r hr
  simp only [Ctx.loopRegs, Ctx.fixedRegs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl | rfl | rfl) | rfl
  exacts [hf, h1, h2, h3, h4]

theorem LoopIn.fixed [Host] {s : LS} {m : MachineData} (h : LoopIn E c s m) (hE : E.Ok) : FixedIn E c :=
  fixedIn_of (fun d q hq ↦ hE.stk d q (h.hin.frame q hq)) h.res h.run h.lanes h.hin.seg

theorem CallIn.fixed [Host] {a : Start} (h : CallIn E c a) (hE : E.Ok) (hs : StackOk c.m0 c.S) (hS : walkFrame + 8 ≤ c.S) : FixedIn E c :=
  fixedIn_of (fun d q hq ↦ hE.stk d q (h.walk.stk q (Ctx.stack_sub hs hS (.inl hq)))) h.walk.res h.walk.run h.walk.lanes h.walk.seg

/-- **A walk in a piece's environment is a run of `E`** (see the module's docstring). -/
theorem FixedIn.walkX [Host] (h : FixedIn E c) (hE : E.Ok) {ex : List Region} {ro : List Nat} {ret : BitVec 64} {st : MachineState}
    (hex : ∀ e ∈ ex, ∀ q, InRange e.1 e.2 q → E.Rd st.data.dmem q)
    (hro : ∀ j e, ex[j]? = some e → 5 + j ∉ ro → ∀ q, InRange e.1 e.2 q → E.Wr st.data.dmem q) {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {m : MachineData}
    (hp : NativeRustcX64.Placed code k) {i : Nat} {S : SState} {lv : List Leaf} (hw : run code jt cuts i S = some lv) (hwf : (c.env m ex ro ret).WFRo)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (c.env m ex ro ret) k) lv) (hpc : st.pc = Host.addrOf (k + i)) (hm : Match (c.env m ex ro ret) S st.data)
    {R : MachineState → Prop} (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (c.env m ex ro ret) k st' → Eventually E.tr R st') lv) : Eventually E.tr R st := by
  have hlen : c.loopRegs.length = 5 := rfl
  have key : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.env m ex ro ret).regions[r]? = some (b, n) →
      (b, n) ∈ c.loopRegs ∨ ∃ j, r = 5 + j ∧ ex[j]? = some (b, n) := fun r b n hr ↦ by
    change (c.loopRegs ++ ex)[r]? = some (b, n) at hr
    rcases Nat.lt_or_ge r 5 with hlt | hge
    · rw [List.getElem?_append_left (by omega)] at hr
      exact .inl (List.mem_of_getElem? hr)
    · rw [List.getElem?_append_right (by omega), hlen] at hr
      exact .inr ⟨r - 5, by omega, hr⟩
  refine ProverAsm.Runtime.walkE hE hp hw hwf hret (fun r b n hr i hi ↦ ?_) (fun r b n hr hn i hi ↦ ?_) hpc hm cont
  · rcases key r b n hr with hr | ⟨j, -, hj⟩
    · exact (h _ hr _ _ (inRange_off0 hi)).1
    · exact hex _ (List.mem_of_getElem? hj) _ (inRange_off0 hi)
  · rcases key r b n hr with hr | ⟨j, rfl, hj⟩
    · exact (h _ hr _ _ (inRange_off0 hi)).2
    · exact hro j _ hj hn _ (inRange_off0 hi)

/-- `FixedIn.walkX` without extra regions. -/
theorem FixedIn.walk [Host] (h : FixedIn E c) (hE : E.Ok) {ro : List Nat} {ret : BitVec 64} {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}
    {m : MachineData} (hp : NativeRustcX64.Placed code k) {i : Nat} {S : SState} {lv : List Leaf} (hw : run code jt cuts i S = some lv)
    (hwf : (c.env m [] ro ret).WFRo) (hret : AllOf (fun lf ↦ lf.stop.RetOk (c.env m [] ro ret) k) lv) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i))
    (hm : Match (c.env m [] ro ret) S st.data) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (c.env m [] ro ret) k st' → Eventually E.tr R st') lv) : Eventually E.tr R st :=
  h.walkX hE (fun _ h ↦ absurd h List.not_mem_nil) (fun _ _ h ↦ by simp at h) hp hw hwf hret hpc hm cont

/-- `FixedIn.walkX` with one extra region `5`, which is read only. -/
theorem FixedIn.walk1 [Host] (h : FixedIn E c) (hE : E.Ok) {x : Region} {ret : BitVec 64} {st : MachineState} (hx : ∀ q, InRange x.1 x.2 q → E.Rd st.data.dmem q)
    {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {m : MachineData} (hp : NativeRustcX64.Placed code k) {i : Nat} {S : SState}
    {lv : List Leaf} (hw : run code jt cuts i S = some lv) (hwf : (c.env m [x] [5] ret).WFRo) (hret : AllOf (fun lf ↦ lf.stop.RetOk (c.env m [x] [5] ret) k) lv)
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match (c.env m [x] [5] ret) S st.data) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (c.env m [x] [5] ret) k st' → Eventually E.tr R st') lv) : Eventually E.tr R st :=
  h.walkX hE (fun e he ↦ by rw [List.mem_singleton.1 he]; exact hx) (fun j e hj hn ↦ by
    have := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.length_cons, List.length_nil] at this
    exact absurd (by simp; omega) hn) hp hw hwf hret hpc hm cont

/-! ## The regions of the pieces -/

/-- Bytes that the run holds, by their range. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.Has.at_range {d : DataMem} {b : BitVec 64} {n : Nat} (h : Has E d b n) {q : BitVec 64} (hq : InRange b n q) :
    E.Rd d q ∧ E.Wr d q := by
  have := h _ hq
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

/-- The loop's bytes at its head's state. -/
theorem LoopInv.loopIn [Kraken.Labels] {a : Start} {s : LS} {m : MachineData} (h : LoopInv c a s m) (hCI : CallIn E c a) : LoopIn E c s m :=
  hCI.loopIn h.on h.acc.toAcc h.model.mem

/-- **A range of the plan's is the run's to read.** -/
theorem LoopIn.plan [Kraken.Labels] {s s' : LS} {m : MachineData} {d d' : DataMem} (h : LoopIn E c s m) (H : Held c s' d) {x : Region} (hx : PlanRange c x) :
    ∀ q, InRange x.1 x.2 q → E.Rd d' q := h.at (H.planReads x hx).2 d'

/-- **An element of the taken streams' `Vec` is the run's.** -/
theorem LoopIn.stream [Host] {s : LS} {m m' : MachineData} (h : LoopIn E c s m) (hE : E.Ok) (hon : On c s m') {i : Nat} (hi : i < s.r.streams.size) :
    ∀ q, InRange (s.hs.ptr + BitVec.ofNat 64 (40 * i)) 40 q → E.Rd m'.dmem q := fun q hq ↦ by
  have hsz := hon.held.taken.1
  obtain ⟨b, hb, hin⟩ := LoopEnv.VecHdr.inBlock_of (h := s.hs) (size := 40) (i := i) (by omega) hq
  exact ((h.has_block hE hon rfl (LS.hs_blocks hb)).at_range hin).1

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
