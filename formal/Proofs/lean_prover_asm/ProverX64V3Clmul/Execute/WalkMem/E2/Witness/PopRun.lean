module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Witness.Loop
public import ProverX64V3Clmul.Execute.WalkMem.E2.Witness.Popped

/-!
# `walk::<Mem>`'s `WitnessStack` and `WitnessHeap` handlers (x86-64): the pop and the values

`pop_at`: from the pop's walk to the call. `pop_run`: from the pop's walk (`PopWalk`, at `i0`) with the loop at `s1`, a step from the hint's
entry, and the stream popping `vs`: the bounds check,
`Stream::pop` (`pop_call`), its return (`popped_step`) and the values' loop (`loop_run` of
`body_step`), then `HintPost` from the model's `runHint` (`endAt_lift`). Both handlers' success
paths end here.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Witness

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverAsm.Model.Execute (RHint Mem Fault maxCells putRun runHint popStream Stream)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk (popLabel)
open LeanVM.Parameters (E)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {h : RHint}
  {sid : Nat} {m : MachineData}

/-- **At the pop's call**: from `i0` (`PopWalk`), the loop at `s1` (a step from the entry `m`), RBX the stream, R14 the hint, RBP the
`Mem`: the call of `Stream::pop` into slot `oo` on the taken stream `sid`, `len` in EDX. -/
theorem pop_at (hpl : Placed ExecuteMem.code k) {i0 iR oo off : Nat} (WP : PopWalk i0 iR oo off) (hoff : off + 4 ≤ 40)
    (H : HintPre c s L i n hp sp h sid m) {s1 : LS} {st0 : MachineState}
    (hpc : st0.pc = Host.addrOf (k + i0)) (hon1 : On c s1 L st0.data) (hstep1 : Step c s s1 [] m st0.data)
    (hrbx : reg st0.data .rbx = reg m .rbx) (hr14 : reg st0.data .r14 = reg m .r14) (hrbp : reg st0.data .rbp = c.ma) {len : Nat}
    (hlenF : WordAt m.dmem (hintAt hp i + BitVec.ofNat 64 off) 4 len) {R : MachineState → Prop}
    (hi : sid < s1.r.streams.size)
    (cont : (c.env st0.data (hintEx hp i) [5] (Host.addrOf (k + iR)).toBitVec).WFRo → ∀ (S1 : SState) (st1 : MachineState),
      Match (c.env st0.data (hintEx hp i) [5] (Host.addrOf (k + iR)).toBitVec) S1 st1.data → S1.reg .rsp = some (.ptr 0 0) →
      writesWithin S1 [(0, 0, 8)] = true → frameFree true [5] [(0, 0, 8)] = true →
      Stop.Ok (c.env st0.data (hintEx hp i) [5] (Host.addrOf (k + iR)).toBitVec) k st1 (.call popLabel iR) →
      reg st1.data .rdi = c.slot oo → reg st1.data .rsi = s1.hs.ptr + BitVec.ofNat 64 (40 * sid) →
      (reg st1.data .rdx).toNat % 2 ^ 32 = len → reg st1.data .r15 = reg st0.data .r15 → Eventually (step1 Host.exe) R st1) :
    Eventually (step1 Host.exe) R st0 := by
  obtain ⟨jB, cuts, S0, S1, hw, ⟨hrsp1, hrdi1, hrsi1, hrdx1, hr151, hww1, hff1⟩⟩ := WP
  have hlLt : len < 2 ^ 32 := by have := lt_of_wordAt hlenF; simpa using this
  have hsidLt := H.sidLt
  have hrbxV : reg st0.data .rbx = BitVec.ofNat 64 sid := by
    rw [hrbx]
    apply BitVec.eq_of_toNat_eq
    rw [H.rbx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  set env := c.env st0.data (hintEx hp i) [5] (Host.addrOf (k + iR)).toBitVec with henv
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
  refine walk_then hpl hw hwf ⟨trivial, rfl, trivial⟩ hpc hm
    ⟨fun st1 ⟨_, ⟨hc1, _⟩, _⟩ ↦ ?_, fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  · -- The bounds check's panic: dead.
    have h' : boundsC.eval env = true := hc1
    rw [show boundsC.eval env = decide (s1.r.streams.size ≤ sid) from ule_eval h712 hsize hrbxV (by omega)] at h'
    exact absurd hi (Nat.not_lt.mpr (of_decide_eq_true h'))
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
  exact cont hwf S1 st1 hm1 hrsp1 hww1 hff1 hpc1 ((hm1.regs .rdi _ hrdi1).trans (hslot oo)) hrsi (by
    rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hrdx1]
    show (env.load 5 off 4).toNat % 2 ^ 32 = _
    rw [hLen, BitVec.toNat_ofNat]
    omega) (hm1.regs .r15 _ hr151)

/-- **The pop and the values**: from `i0` (`PopWalk`, the result at slot `oo`, `len` the hint's
`u32` at `off`), the loop at `s1` (a step from the entry `m`, the locals kept, the rest of `s`), RBX
the stream, R14 the hint, RBP the `Mem`, R15 the run's base `b`; the stream popping `vs`, and the
model's `runHint` the puts of `vs` from `b` with the streams after: `HintPost`. -/
theorem pop_run (hpl : Placed ExecuteMem.code k) (hG : MemGrowSpec c.rt c.S)
    (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S)
    (hpop : Spec (Kraken.Labels.label! popLabel) Pop.PopPre Pop.PopPost)
    (hPS : Pop.popFrame ≤ c.S) {i0 iR iE iH iX oo off : Nat} {P : PutCode}
    (WP : PopWalk i0 iR oo off) (WR : PoppedWalk iR iE iH oo) (WL : LoopWalks iH iX P)
    (hoF : oo + 8 + 24 ≤ frameBytes) (hoo : frameFree true [] [(0, oo + 8, oo + 8 + 24)] = true)
    (hoff : off + 4 ≤ 40) (H : HintPre c s L i n hp sp h sid m) {s1 : LS} {st0 : MachineState}
    (hpc : st0.pc = Host.addrOf (k + i0)) (hon1 : On c s1 L st0.data)
    (hstep1 : Step c s s1 [] m st0.data) (kl1 : KeepsLocals c true m st0.data)
    (hsame1 : Same s s1) (hrbx : reg st0.data .rbx = reg m .rbx)
    (hr14 : reg st0.data .r14 = reg m .r14) (hrbp : reg st0.data .rbp = c.ma) {b len : Nat}
    (hr15 : reg st0.data .r15 = BitVec.ofNat 64 b)
    (hlenF : WordAt m.dmem (hintAt hp i + BitVec.ofNat 64 off) 4 len) (hb : b + len ≤ maxCells)
    {vs : List E} {streams' : Array Stream}
    (hps : popStream s1.r.streams sid len = .ok (vs, streams'))
    (hrun : runHint s.mem s.r h sid =
      (putRun s1.mem b vs).map (·, { s1.r with streams := streams' })) :
    Eventually (step1 Host.exe) (HintPost c k s L h sid m) st0 := by
  obtain ⟨st, es, hst, hes, he, hlenv, hstr⟩ := popStream_ok hps
  refine pop_at hpl WP hoff H hpc hon1 hstep1 hrbx hr14 hrbp hlenF (getElem?_eq_some_iff.mp hst).1
    fun hwf S1 st1 hm1 hrsp1 hww1 hff1 hpc1 hrdi hrsi hrdx h15 ↦ ?_
  refine pop_call hpop hPS hon1 hwf hm1 hrsp1 hww1 hff1 hpc1 hoF hoo hrdi hrsi hst hes he (hlenv.trans hrdx.symm)
    (fun st h ↦ .done _ (.inr h)) ?_
  intro st2 hpc2 s' hon2 hstep2 hmem2 hr2 ⟨hks2, hes2, hrh2, hhk2⟩ kl2 hsv2 _ hok2 hlen2
    ⟨hd, hptr2, hnw2, hvals2⟩
  have hb' : b + vs.length ≤ maxCells := by omega
  have hr15' : reg st2.data .r15 = BitVec.ofNat 64 b :=
    (hsv2.1 .r15 rfl).trans (h15.trans hr15)
  have hV : Vals c st2.data.dmem hd.ptr vs :=
    ⟨hnw2, fun v hv ↦ (hvals2 v hv).1, fun v hv q hq ↦ (hvals2 v hv).2 q hq⟩
  have hstepT : Step c s s' [] m st2.data := Step.trans H.on hon1 hstep1 hstep2
  have hsame : Same s s' := ⟨hks2.trans hsame1.1, hes2.trans hsame1.2.1,
    hrh2.trans hsame1.2.2.1, hhk2.trans hsame1.2.2.2⟩
  have hrun' : runHint s.mem s.r h sid = (putRun s'.mem b vs).map (·, s'.r) := by
    rw [hrun, hmem2, hr2, hstr]; rfl
  refine ((popped_step hpl WR hpc2 hon2 hb' hok2 hlen2 hptr2 hr15').bind
    fun st3 h3 ↦ ?_).mono fun st4 h4 ↦ endAt_lift H.on hon2 hstepT (kl1.trans kl2) hsame h4 hrun'
  rcases h3 with h3 | h3
  · exact loop_run (body_step put_cell hpl hG hC hSp WL hon2 hV hb') 0 st3 h3
  · exact .done _ h3

#guard_axioms pop_run

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Witness
