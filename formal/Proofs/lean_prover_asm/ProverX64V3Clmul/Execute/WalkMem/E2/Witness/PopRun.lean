module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Witness.Loop
public import ProverX64V3Clmul.Execute.WalkMem.E2.Witness.Popped

/-!
# `walk::<Mem>`'s `WitnessStack` and `WitnessHeap` handlers (x86-64): the pop and the values

The pop's states: `PopReady` (its walk's start, the loop at `s1`, a step from the hint's entry), `AtPop` (the call), `Popped` (the next
instruction, the stream having popped `vs`).

- `pop_before`: the bounds check, to the call; `pop_at`: into `Stream::pop`; `pop_ret`: its return (`pop_call`);
- `popped_run`: the values' loop (`popped_step`, `loop_run` of `body_step`), then `HintPost` from the model's `runHint` (`endAt_lift`);
- `pop_run`: all of it. Both handlers' success paths end here.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Witness

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverAsm.Model.Execute (RHint Mem Fault maxCells putRun runHint popStream Stream)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk (popLabel)
open LeanVM.Parameters (E)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {h : RHint}
  {sid : Nat} {m : MachineData}

/-- **Before the pop**, at `i0` of its walk: the loop at `s1`, a step from the hint's entry `m` at `s`, the locals and the rest of `s`
kept; RBX the stream, R14 the hint, RBP the `Mem`, R15 the run's base `b`. -/
structure PopReady (c : Ctx) (k L i0 : Nat) (s s1 : LS) (m : MachineData) (b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i0)
  on : On c s1 L st.data
  step : Step c s s1 [] m st.data
  keeps : KeepsLocals c true m st.data
  same : Same s s1
  rbx : reg st.data .rbx = reg m .rbx
  r14 : reg st.data .r14 = reg m .r14
  rbp : reg st.data .rbp = c.ma
  r15 : reg st.data .r15 = BitVec.ofNat 64 b

/-- **At the pop's call** `iC`: RDI the result's slot `oo`, RSI the taken stream `sid`, RDX `len`. -/
structure AtPop (c : Ctx) (k L iC oo : Nat) (s s1 : LS) (m : MachineData) (b sid len : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + iC)
  on : On c s1 L st.data
  step : Step c s s1 [] m st.data
  keeps : KeepsLocals c true m st.data
  same : Same s s1
  rdi : reg st.data .rdi = c.slot oo
  rsi : reg st.data .rsi = s1.hs.ptr + BitVec.ofNat 64 (40 * sid)
  rdx : (reg st.data .rdx).toNat = len
  lenLt : len < 2 ^ 32
  r15 : reg st.data .r15 = BitVec.ofNat 64 b

/-- **Back from a pop of `vs`** at `iR`: the loop at `s2`, `s1` with the streams after the pop; the slot `oo` holds `Ok` of the values. -/
structure Popped (c : Ctx) (k L iR oo : Nat) (s s1 s2 : LS) (m : MachineData) (b : Nat) (vs : List E) (streams' : Array Stream)
    (ptr : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + iR)
  on : On c s2 L st.data
  step : Step c s s2 [] m st.data
  keeps : KeepsLocals c true m st.data
  same : Same s s2
  mem : s2.mem = s1.mem
  run : s2.r = { s1.r with streams := streams' }
  streams : s2.hs = s1.hs
  ok : WordAt st.data.dmem (c.slot oo) 4 (2 ^ 32 - 1)
  len : WordAt st.data.dmem (c.slot oo + 16#64) 8 vs.length
  ptrAt : WordAt st.data.dmem (c.slot oo + 8#64) 8 ptr.toNat
  vals : Vals c st.data.dmem ptr vs
  r15 : reg st.data .r15 = BitVec.ofNat 64 b

/-- **To the pop's call**: from `PopReady` at `i0`, `AtPop` at `iC`, `len` the hint's `u32` at `off`. -/
theorem pop_before (hpl : Placed ExecuteMem.code k) {i0 iC iR oo off : Nat} (WP : PopWalk i0 iC iR oo off) (hoff : off + 4 ≤ 40)
    (H : HintPre c s L i n hp sp h sid m) {s1 : LS} {b : Nat} {st0 : MachineState} (h0 : PopReady c k L i0 s s1 m b st0) {len : Nat}
    (hlenF : WordAt m.dmem (hintAt hp i + BitVec.ofNat 64 off) 4 len) (hi : sid < s1.r.streams.size) :
    Eventually (step1 Host.exe) (AtPop c k L iC oo s s1 m b sid len) st0 := by
  obtain ⟨hpc, hon1, hstep1, kl1, hsame, hrbx, hr14, hrbp, hr15⟩ := h0
  obtain ⟨⟨jB, cuts, S0, S1, hw, hmem1, hrsp1, hrdi1, hrsi1, hrdx1, hr151⟩, -⟩ := WP
  have hlLt : len < 2 ^ 32 := by have := lt_of_wordAt hlenF; simpa using this
  have hsidLt := H.sidLt
  have hrbxV : reg st0.data .rbx = BitVec.ofNat 64 sid := by
    rw [hrbx]
    apply BitVec.eq_of_toNat_eq
    rw [H.rbx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  set env := c.env st0.data (hintEx hp i) [5] 0 with henv
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb5 : env.regions[5]? = some (hintAt hp i, 40) := rfl
  have hwf : env.WFRo := hon1.env_wf_ro (H.ex_ok hstep1 hon1)
    (fun j hj ↦ by simp [hintEx] at hj; subst hj; simp)
  have hm : Match env hintS st0.data := by
    refine hon1.handler_match (regs := [(.r14, .ptr 5 0), (.rbp, .ptr 2 0)]) (ws := []) (al := [])
      (labs := []) (bd := []) (by simp) (by simp) ?_ (by simp) (by simp)
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact (hr14.trans H.r14).trans ((eval_ptr hb5 0).trans (BitVec.add_zero _)).symm
    · exact hrbp.trans ((eval_ptr
        (c.env_base_fixed st0.data _ [5] _ (j := 2) rfl) 0).trans (BitVec.add_zero _)).symm
  -- The loads: the taken streams' count and pointer, the hint's `len`.
  have w712 : WordAt st0.data.dmem (c.slot 712) 8 s1.r.streams.size :=
    hon1.slots.1 (712, 8, _) (by simp [slotWords])
  have w1272 : WordAt st0.data.dmem (c.slot 1272) 8 s1.hs.ptr.toNat :=
    hon1.slots.1 (1272, 8, _) (by simp [slotWords])
  have hsize : s1.r.streams.size < 2 ^ 64 := by have := lt_of_wordAt w712; simpa using this
  have h712 : env.load 0 720 8 = BitVec.ofNat 64 s1.r.streams.size := E3.slot_load w712
  have h1272 : env.load 0 1280 8 = BitVec.ofNat 64 s1.hs.ptr.toNat := E3.slot_load w1272
  have hLen : env.load 5 off 4 = BitVec.ofNat 64 len :=
    load_of_wordAt (o := off) (Env.base_eq hb5) (H.word_kept hstep1 hon1 hlenF hoff)
  have hslot : ∀ o, (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval env = c.slot o := fun o ↦
    (eval_ptr hb0 (o + 8)).trans (slot_eq c o)
  refine walk_then hpl hw hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨_, ⟨hc1, _⟩, _⟩ ↦ ?_, fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  · -- The bounds check's panic: dead.
    have h' : boundsC.eval env = true := hc1
    rw [show boundsC.eval env = decide (s1.r.streams.size ≤ sid) from ule_eval h712 hsize hrbxV (by omega)] at h'
    exact absurd hi (Nat.not_lt.mpr (of_decide_eq_true h'))
  obtain ⟨hd1, -, -, hon'⟩ := hon1.leaf_quiet hwf hm1 hmem1 hrsp1
  have hrsi : reg st1.data .rsi = s1.hs.ptr + BitVec.ofNat 64 (40 * sid) := by
    rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hrsi1]
    show BinOp.apply .add .W64 (env.load 0 1280 8) (BinOp.apply .mul .W64
      (BinOp.apply .add .W64 (env.regs .rbx) (BinOp.apply .mul .W64 (env.regs .rbx)
        (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8)) = _
    rw [h1272, show env.regs .rbx = BitVec.ofNat 64 sid from hrbxV]
    have := s1.hs.ptr.isLt
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_ofNat, Nat.reducePow]
    omega
  refine .done _ ⟨hpc1, hon', Step.trans H.on hon1 hstep1 (Step.of_fixed hon1 (fun p hp ↦ by rw [hd1]; exact hp) (W := fun _ ↦ False)
    (fun p _ ↦ by rw [hd1]) (fun _ hp ↦ hp.elim)), fun p hp ↦ by rw [hd1]; exact kl1 p hp, hsame, (hm1.regs .rdi _ hrdi1).trans (hslot oo), hrsi, ?_, hlLt,
    (hm1.regs .r15 _ hr151).trans hr15⟩
  rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hrdx1]
  show (env.load 5 off 4).toNat = _
  rw [hLen, BitVec.toNat_ofNat]
  omega

/-- **Into the pop**: from `AtPop`, `Stream::pop`'s entry, the arguments and R15 kept, only the return address written. -/
theorem pop_at (hpl : Placed ExecuteMem.code k) {i0 iC iR oo off : Nat} (WP : PopWalk i0 iC iR oo off) {s1 : LS} {b len : Nat}
    {st0 : MachineState} (h0 : AtPop c k L iC oo s s1 m b sid len st0) {R : MachineState → Prop}
    (cont : (c.env st0.data [] [] (Host.addrOf (k + iR)).toBitVec).WFRo → ∀ (S1 : SState) (st1 : MachineState),
      Match (c.env st0.data [] [] (Host.addrOf (k + iR)).toBitVec) S1 st1.data → S1.reg .rsp = some (.ptr 0 0) →
      writesWithin S1 [(0, 0, 8)] = true → frameFree true [] [(0, 0, 8)] = true →
      Stop.Ok (c.env st0.data [] [] (Host.addrOf (k + iR)).toBitVec) k st1 (.call popLabel iR) →
      reg st1.data .rdi = c.slot oo → reg st1.data .rsi = s1.hs.ptr + BitVec.ofNat 64 (40 * sid) →
      (reg st1.data .rdx).toNat = len → reg st1.data .r15 = reg st0.data .r15 → Eventually (step1 Host.exe) R st1) :
    Eventually (step1 Host.exe) R st0 := by
  obtain ⟨-, S, hw, hrsp1, hrdi1, hrsi1, hrdx1, hr151, hww1, hff1⟩ := WP
  have hwf : (c.env st0.data [] [] (Host.addrOf (k + iR)).toBitVec).WFRo := h0.on.env_wf (by simp) (by simp) (by simp)
  refine walk_then hpl hw hwf ⟨rfl, trivial⟩ h0.pc (h0.on.handler_match (by simp) (by simp) (by simp) (by simp) (by simp))
    ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  exact cont hwf S st1 hm1 hrsp1 hww1 hff1 hpc1 ((hm1.regs .rdi _ hrdi1).trans h0.rdi) ((hm1.regs .rsi _ hrsi1).trans h0.rsi)
    ((congrArg BitVec.toNat (hm1.regs .rdx _ hrdx1)).trans h0.rdx) (hm1.regs .r15 _ hr151)

/-- **The pop's call, succeeding**: from `AtPop`, `Popped` at the next instruction, or a failed allocation. -/
theorem pop_ret (hpl : Placed ExecuteMem.code k) (hpop : Spec (Kraken.Labels.label! popLabel) Pop.PopPre Pop.PopPost)
    (hPS : Pop.popFrame ≤ c.S) {i0 iC iR oo off : Nat} (WP : PopWalk i0 iC iR oo off) (hoF : oo + 8 + 24 ≤ frameBytes)
    (hoo : frameFree true [] [(0, oo + 8, oo + 8 + 24)] = true) (hon : On c s L m) {s1 : LS} {b len : Nat} {st0 : MachineState}
    (h0 : AtPop c k L iC oo s s1 m b sid len st0) {vs : List E} {streams' : Array Stream}
    (hps : popStream s1.r.streams sid len = .ok (vs, streams')) :
    Eventually (step1 Host.exe) (fun st ↦ AllocAbort st ∨ ∃ s2 ptr, Popped c k L iR oo s s1 s2 m b vs streams' ptr st) st0 := by
  obtain ⟨st, es, hst, hes, he, hlenv, hstr⟩ := popStream_ok hps
  refine pop_at hpl WP h0 fun hwf S1 st1 hm1 hrsp1 hww1 hff1 hpc1 hrdi hrsi hrdx h15 ↦ ?_
  refine pop_call hpop hPS h0.on hwf hm1 hrsp1 hww1 hff1 hpc1 hoF hoo hrdi hrsi hst hes he
    (hlenv.trans (by rw [hrdx, Nat.mod_eq_of_lt h0.lenLt])) (fun st h ↦ .done _ (.inl h)) ?_
  intro st2 hpc2 s' hon2 hstep2 hmem2 hr2 ⟨hks2, hes2, hrh2, hhk2⟩ hhs2 kl2 hsv2 _ hok2 hlen2 ⟨hd, hptr2, hnw2, hvals2⟩
  exact .done _ (.inr ⟨s', hd.ptr, hpc2, hon2, Step.trans hon h0.on h0.step hstep2, h0.keeps.trans kl2,
    ⟨hks2.trans h0.same.1, hes2.trans h0.same.2.1, hrh2.trans h0.same.2.2.1, hhk2.trans h0.same.2.2.2⟩, hmem2, hr2.trans (by rw [hstr]; rfl),
    hhs2, hok2, hlen2, hptr2, ⟨hnw2, fun v hv ↦ (hvals2 v hv).1, fun v hv q hq ↦ (hvals2 v hv).2 q hq⟩,
    (hsv2.1 .r15 rfl).trans (h15.trans h0.r15)⟩)

/-- **The values**: from `Popped` at `iR`, the model's `runHint` the puts of `vs` from `b` with the streams after: `HintPost`. -/
theorem popped_run (hpl : Placed ExecuteMem.code k) (hG : MemGrowSpec c.rt c.S) (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S)
    {iR iE iH iX oo : Nat} {P : PutCode} (WR : PoppedWalk iR iE iH oo) (WL : LoopWalks iH iX P) (hon : On c s L m) {s1 s2 : LS} {b : Nat}
    {vs : List E} {streams' : Array Stream} {ptr : BitVec 64} {st2 : MachineState} (h2 : Popped c k L iR oo s s1 s2 m b vs streams' ptr st2)
    (hb : b + vs.length ≤ maxCells)
    (hrun : runHint s.mem s.r h sid = (putRun s1.mem b vs).map (·, { s1.r with streams := streams' })) :
    Eventually (step1 Host.exe) (HintPost c k s L h sid m) st2 := by
  have hrun' : runHint s.mem s.r h sid = (putRun s2.mem b vs).map (·, s2.r) := by rw [hrun, h2.mem, h2.run]
  refine ((popped_step hpl WR h2.pc h2.on hb h2.ok h2.len h2.ptrAt h2.r15).bind
    fun st3 h3 ↦ ?_).mono fun st4 h4 ↦ endAt_lift hon h2.on h2.step h2.keeps h2.same h4 hrun'
  rcases h3 with h3 | h3
  · exact loop_run (body_step put_cell hpl hG hC hSp WL h2.on h2.vals hb) 0 st3 h3
  · exact .done _ h3

/-- **The pop and the values**: from `PopReady` at `i0`, the stream popping `vs`, and the model's `runHint` the puts of `vs` from `b`
with the streams after: `HintPost`. -/
theorem pop_run (hpl : Placed ExecuteMem.code k) (hG : MemGrowSpec c.rt c.S)
    (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S)
    (hpop : Spec (Kraken.Labels.label! popLabel) Pop.PopPre Pop.PopPost)
    (hPS : Pop.popFrame ≤ c.S) {i0 iC iR iE iH iX oo off : Nat} {P : PutCode}
    (WP : PopWalk i0 iC iR oo off) (WR : PoppedWalk iR iE iH oo) (WL : LoopWalks iH iX P)
    (hoF : oo + 8 + 24 ≤ frameBytes) (hoo : frameFree true [] [(0, oo + 8, oo + 8 + 24)] = true)
    (hoff : off + 4 ≤ 40) (H : HintPre c s L i n hp sp h sid m) {s1 : LS} {b : Nat} {st0 : MachineState}
    (h0 : PopReady c k L i0 s s1 m b st0) {len : Nat}
    (hlenF : WordAt m.dmem (hintAt hp i + BitVec.ofNat 64 off) 4 len) (hb : b + len ≤ maxCells)
    {vs : List E} {streams' : Array Stream}
    (hps : popStream s1.r.streams sid len = .ok (vs, streams'))
    (hrun : runHint s.mem s.r h sid =
      (putRun s1.mem b vs).map (·, { s1.r with streams := streams' })) :
    Eventually (step1 Host.exe) (HintPost c k s L h sid m) st0 := by
  obtain ⟨_, _, hst, -, -, hlenv, -⟩ := popStream_ok hps
  refine (pop_before hpl WP hoff H h0 hlenF (getElem?_eq_some_iff.mp hst).1).bind fun st1 h1 ↦
    (pop_ret hpl hpop hPS WP hoF hoo H.on h1 hps).bind fun st2 h2 ↦ ?_
  rcases h2 with h2 | ⟨s2, ptr, h2⟩
  · exact .done _ (.inr h2)
  · exact popped_run hpl hG hC hSp WR WL H.on h2 (by omega) hrun

#guard_axioms pop_run

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Witness
