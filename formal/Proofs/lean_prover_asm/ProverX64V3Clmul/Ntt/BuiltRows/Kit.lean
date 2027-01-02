module

public import ProverX64V3Clmul.Ntt.BuiltRows.Site
public import ProverX64V3Clmul.Ntt.Deep.IpResize
import ProverAsm.Heavy

/-!
# `built_rows`' two closures: the kit for their walks

- `Frame.keep`: the frame where its bytes agree. `capW_sub`, `headW_sub`, `proW_sub`: its lists of words.
- `BrAt.use`, `BrArgs.R.off_foot`: the site's facts on a shared byte.
- `go`: a walk of a copy's code within `Rd` and `Wr`.
- `Cx`'s lemmas: what the walks ask of a claim in a state of the dispatch. `Cx.here`: the end of a segment with no call.
  `Cx.move`: the claim after writes of its own.
- `lift`: a segment's end before the copies is one of the job: the shared bytes and the rows behind are as they were.
-/

namespace ProverX64V3Clmul.Ntt.BuiltRows

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.GatheredRun (regsOk apart_of)
open ProverX64V3Clmul.Ntt.Deep (fr cellOf Frame gbase Rested wenv wenv_wf1 wenv_wf2 fr_add fr_top fr_nw dn_toNat
  gbase_sub gbase_stk jWr_own jWr_stk jWr_cell jWr_tok)

set_option Elab.async false

public section

/-! ## The frame -/

section
variable {m0 : MachineData} {ws ws' : List (Nat × BitVec 64)} {d d' : DataMem} {x : BrArgs} {i : Nat}
  {cell : BitVec 64} {w : Nat × BitVec 64}

/-- The slots of the frame's words. -/
theorem bodyW_at (hw : w ∈ bodyW x m0 i cell) : 8 ≤ w.1 ∧ w.1 + 8 ≤ 160 := by
  simp only [bodyW, blkW, capW, headW, proW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | (simp; done) | (cases x.v <;> simp [Arm.n])

theorem capW_sub (hw : w ∈ capW x m0 i cell) : w ∈ bodyW x m0 i cell :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)

theorem headW_sub (hw : w ∈ headW x m0 cell) : w ∈ capW x m0 i cell := by
  unfold capW
  iterate 5 refine List.mem_cons_of_mem _ ?_
  exact hw

theorem proW_sub (hw : w ∈ proW m0) : w ∈ headW x m0 cell :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))

/-- **The frame survives** a change of memory that keeps its bytes. -/
theorem Frame.keep (h : Frame ws m0 d) (hw : ∀ w ∈ ws, 8 ≤ w.1 ∧ w.1 + 8 ≤ 160)
    (hs : ∀ o, 8 ≤ o → o < 168 → d'.get? (fr m0 o) = d.get? (fr m0 o)) : Frame ws m0 d' := by
  refine ⟨fun w hin => (h.words w hin).of_agree fun i hi => ?_, fun j hj => ?_⟩
  · have := hw w hin
    rw [fr_add]
    exact hs _ (by omega) (by omega)
  · have e := hs (160 + j) (by omega) (by omega)
    rw [← fr_add, fr_top] at e
    exact e.trans (h.ret j hj)

theorem Frame.body (h : Frame (bodyW x m0 i cell) m0 d)
    (hs : ∀ o, 8 ≤ o → o < 168 → d'.get? (fr m0 o) = d.get? (fr m0 o)) : Frame (bodyW x m0 i cell) m0 d' :=
  Frame.keep h (fun _ hw => bodyW_at hw) hs

/-- A word more. -/
theorem Frame.cons (h : Frame ws m0 d) (hw : WordAt d (fr m0 w.1) 8 w.2.toNat) : Frame (w :: ws) m0 d :=
  ⟨fun v hv => by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hw
    · exact h.words v hv, h.ret⟩

end

/-- **A walk of a copy's code**, within bytes `Rd` and `Wr` that hold its regions. Its environment is that of the
machine `d`, which can be one before the walk's start. -/
theorem go [Host] {v : Arm} {k : Nat} (hk : NativeRustcX64.Placed v.code k) {d : MachineData}
    {rs : List (BitVec 64 × Nat)} {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} {jt : List (Nat × Nat)}
    {cuts : List Nat} {i : Nat} {S : SState} {lv : List Leaf} (hw : run v.code jt cuts i S = some lv)
    {st : MachineState} (hwf : (wenv d rs ro vars ret).WFRo)
    (hret : AllOf (fun lf => lf.stop.RetOk (wenv d rs ro vars ret) k) lv) {Rd Wr : BitVec 64 → Prop}
    (hRd : ∀ p ∈ rs, ∀ q, InRange p.1 p.2 q → Rd q)
    (hWr : ∀ (r : Nat) (p : BitVec 64 × Nat), rs[r]? = some p → r ∉ ro → ∀ q, InRange p.1 p.2 q → Wr q)
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match (wenv d rs ro vars ret) S st.data)
    {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (wenv d rs ro vars ret) k st' →
      Eventually (step1Acc Rd Wr Host.exe) R st') lv) : Eventually (step1Acc Rd Wr Host.exe) R st :=
  walk_thenAcc hk hw hwf hret
    (fun r b n hb _ hj => hRd (b, n) (List.mem_of_getElem? (show rs[r]? = some (b, n) from hb)) _
      (ProverAsm.Runtime.inRange_ofLt hj))
    (fun r b n hb hr _ hj => hWr r (b, n) hb hr _ (ProverAsm.Runtime.inRange_ofLt hj)) hpc hm cont

/-! ## The site -/

section
variable [Host] {D : Disp} {x : BrArgs} {k ka kf kr N0 : Nat} {c : Claim} {m0 : MachineData} {γ : Ghost}
  {d : DataMem} {q : BitVec 64} {st : MachineState} {line : BitVec 64 × Nat} {sv : Reg64 → BitVec 64}

/-- A byte that the claims share. -/
theorem BrAt.use (o : BrAt D x k ka kf kr N0) (hq : x.R q) : ¬ D.Local q ∧ (D.mem.get? q).isSome ∧
    ¬ RtMem D.σ D.T D.lines D.mem q ∧ ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q := by
  obtain ⟨h1, h2, h3, -, h5⟩ := o.bytes q (.inl hq)
  exact ⟨h1, h2, h3, h5⟩

omit [Host] in
/-- A claim's tasks are tasks of the job. -/
theorem claim_lt {n i : Nat} (hco : ClaimOf D.T n c) (hi : i < c.stop) : i < n := Nat.lt_of_lt_of_le hi hco.2.1

/-- A byte of a claim's part of the output. -/
theorem BrAt.out (o : BrAt D x k ka kf kr N0) (hco : ClaimOf D.T D.job.tasks c) (hq : x.W c q) : ¬ D.Local q ∧
    (D.mem.get? q).isSome ∧ ¬ RtMem D.σ D.T D.lines D.mem q ∧ ¬ D.Fixed q ∧ ¬ x.R q ∧
    ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q := by
  obtain ⟨i, -, h2, h3⟩ := hq
  have hi : i < x.cnt := o.tasks ▸ claim_lt hco h2
  obtain ⟨h1, h2, h4, -, h5⟩ := o.bytes q (.inr ⟨i, hi, h3⟩)
  exact ⟨h1, h2, h4, (o.outOff i hi q h3).2, (o.outOff i hi q h3).1, h5⟩

theorem rd_wr (h : Wr0 D c m0 γ q) : Rd0 D x c m0 γ q := .inr (.inr h)

/-- The read-only regions of a walk are read. -/
theorem rd_region {p : BitVec 64 × Nat} (hp : p ∈ x.rs) (hq : InRange p.1 p.2 q) : Rd0 D x c m0 γ q :=
  .inl (.inl ⟨p, hp, hq⟩)

namespace Cx

variable (C : Cx D x k ka kf kr N0 c m0 γ d)
include C

theorem room : 288 ≤ D.S := Nat.le_trans (Nat.le_add_left _ _) C.at_.roomRt

theorem loc (hq : scratchRet m0 D.S q) : D.Local q := LocalJob.scratch_local C.pre.stk C.co hq

theorem foot : FootOk D (fun _ _ => False) c γ where
  rows _ h := h.elim
  cells := C.at_.cells
  hands := C.hands

/-- Each byte of the footprint. -/
theorem facts (hq : jWr D True (fun _ _ => False) c m0 γ q) :
    ¬ D.Id q ∧ (d.get? q).isSome ∧ ¬ γ.rt.own q ∧ GotApart q 1 :=
  foot_facts C.at_.entryOk C.foot C.co C.pre.stk C.ghost C.solid hq

theorem stk_map (hq : scratchRet m0 D.S q) : (d.get? q).isSome := (C.facts (jWr_stk hq)).2.1

theorem cell_map : Mapped d (cellOf D c) scratchCellBytes := fun _ hj =>
  (C.facts (jWr_cell (ProverAsm.Runtime.inRange_ofLt hj))).2.1

theorem cell_nw : NoWrap (cellOf D c) scratchCellBytes := (C.at_.entryOk.tls _ C.co.2.2).1.2.2.2.2.2.2.2.2.2

theorem cell_stk (hq : InRange (cellOf D c) scratchCellBytes q) : ¬ scratchRet m0 D.S q := fun h =>
  C.at_.entryOk.cell_loc C.co.2.2 hq (C.loc h)

theorem tok_stk (hq : InWords (γ.tok c.worker) q) : ¬ scratchRet m0 D.S q := fun h =>
  C.at_.entryOk.loc_src (C.loc h) (src_iff.2 (C.hands q hq))

theorem tok_cell (hq : InWords (γ.tok c.worker) q) : ¬ InRange (cellOf D c) scratchCellBytes q := fun h =>
  C.at_.entryOk.cell_src C.co.2.2 h (src_iff.2 (C.hands q hq))

/-- The frame as a region. -/
theorem frame_reg : Mapped d (fr m0 0) 168 ∧ NoWrap (fr m0 0) 168 :=
  have hN : 160 ≤ D.S := Nat.le_trans (by decide) C.room
  ⟨fun _ hj => C.stk_map (ProverX64V3Clmul.Ntt.Deep.fr_in C.pre.stack hN (ProverAsm.Runtime.inRange_ofLt hj)),
    fr_nw C.pre.stack hN⟩

theorem frame_stk (hq : InRange (fr m0 0) 168 q) : scratchRet m0 D.S q :=
  ProverX64V3Clmul.Ntt.Deep.fr_in C.pre.stack (Nat.le_trans (by decide) C.room) hq

theorem fr_stk {o : Nat} (ho : o < 168) : scratchRet m0 D.S (fr m0 o) :=
  ProverX64V3Clmul.Ntt.Deep.fr_stk C.pre.stack (Nat.le_trans (by decide) C.room) ho

/-- A region off the stack is apart from the frame. -/
theorem frame_apart {b : BitVec 64} {n : Nat} (hn : 0 < n) (h : ∀ q, InRange b n q → ¬ scratchRet m0 D.S q) :
    Apart (fr m0 0) 168 b n :=
  ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) hn fun _ hj hin =>
    h _ (ProverAsm.Runtime.inRange_ofLt hj) (C.frame_stk hin)

/-- A region that the claims share: data memory, off the claim's stack. -/
theorem region {p : BitVec 64 × Nat} (hp : p ∈ x.rs) : (Mapped d p.1 p.2 ∧ NoWrap p.1 p.2) ∧
    ∀ q, InRange p.1 p.2 q → ¬ scratchRet m0 D.S q := by
  have hR : ∀ q, InRange p.1 p.2 q → x.R q := fun q hq => .inl ⟨p, hp, hq⟩
  refine ⟨⟨fun j hj => ?_, C.at_.nw p hp⟩, fun q hq h => (C.at_.use (hR q hq)).1 (C.loc h)⟩
  have h := C.at_.use (hR _ (ProverAsm.Runtime.inRange_ofLt hj))
  exact (C.solid _ h.2.1 h.2.2.1).1

/-- The job's words now. -/
theorem region_eq {r : BitVec 64 × Nat} (hr : r ∈ x.rs) :
    ∀ j < r.2, d.get? (r.1 + BitVec.ofNat 64 j) = D.mem.get? (r.1 + BitVec.ofNat 64 j) := fun _ hj =>
  C.words _ (.inl ⟨r, hr, ProverAsm.Runtime.inRange_ofLt hj⟩)

theorem usize {a : BitVec 64} {n v : Nat} (h : UsizeAt D.mem (off a n) v) {r : Nat} (hr : (a, r) ∈ x.rs)
    (hn : n + 8 ≤ r) : UsizeAt d (off a n) v :=
  ProverAsm.Bus.X64.UsizeAt.of_eq h fun j hj => by
    have e := C.region_eq hr (n + j) (by simp only; omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at e

/-- The claims share no byte of a claim's footprint. -/
theorem off_foot (hq : x.R q) : ¬ jWr D True (fun _ _ => False) c m0 γ q := fun h => by
  obtain ⟨h1, -, h3, h4⟩ := C.at_.use hq
  rcases jWr_own h with h | h | h
  · exact h1 (C.loc h)
  · exact h4 _ C.co.2.2 h
  · exact h3 (C.hands _ h)

/-- **The end of a segment with no call of the runtime**: the code wrote only the claim's footprint. -/
theorem here {st st' : MachineState} {e : Nat}
    {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop} (hd : st.data.dmem = d)
    (hk : Kept d st'.data.dmem) (hs : SameOutside d st'.data.dmem (jWr D True (fun _ _ => False) c m0 γ))
    (hB : B c m0 (e + 1) (γ.tok c.worker) st') :
    Post0 D B c m0 e γ st (fun _ => False) st' := by
  subst hd
  have E := C.at_.entryOk
  have hhole : ∀ p, InHole p → (st.data.dmem.get? p).isNone → (st'.data.dmem.get? p).isNone := fun p _ hn => by
    rw [hs p fun h => not_isSome hn (C.facts h).2.1]
    exact hn
  have hG' : GhostOk D.rt D.T γ st'.data.dmem :=
    LocalJob.ghostOk_congr C.ghost (fun q hq => hs q fun h => (C.facts h).2.2.1 hq) hk
      fun l hl j hj => hs _ fun h => (C.facts h).2.2.2 l hl j hj (BarFix.self _)
  refine ⟨γ, [], hB, hG', ⟨fun q _ hq => hk q hq, fun _ _ => rfl, fun _ hb => .inl hb, fun _ hq => .inl hq,
    fun _ hb hn => absurd hb hn, fun _ hb => .inl hb, fun _ hq => .inl hq, rfl, rfl⟩, fun _ h => h.elim,
    fun h => absurd trivial h, fun h => h.elim, fun _ hq => .inl hq, fun b hb h => .inr (h.resolve_left fun h => h hb),
    fun _ h => absurd h List.not_mem_nil, hhole, fun q hq => hs q fun h => hq (.inl ⟨h, (C.facts h).1⟩), ?_⟩
  rw [ite_eq_right (Nat.succ_ne_zero e)]

/-- **The claim after writes of its own**, with the same ghost state. -/
theorem move {d' : DataMem} (hk : Kept d d') (hs : SameOutside d d' (jWr D True (fun _ _ => False) c m0 γ)) :
    Cx D x k ka kf kr N0 c m0 γ d' where
  at_ := C.at_
  co := C.co
  pre := C.pre
  words q hq := (hs q (C.off_foot hq)).trans (C.words q hq)
  solid q h1 h2 := ⟨hk q (C.solid q h1 h2).1, (C.solid q h1 h2).2⟩
  hands := C.hands
  ghost := LocalJob.ghostOk_congr C.ghost (fun q hq => hs q fun h => (C.facts h).2.2.1 hq) hk
    fun l hl j hj => hs _ fun h => (C.facts h).2.2.2 l hl j hj (BarFix.self _)

/-- A word of the job, now. -/
theorem word {a : BitVec 64} {r o v : Nat} (hr : (a, r) ∈ x.rs) (hu : UsizeAt D.mem (off a o) v) (ho : o + 8 ≤ r) :
    WordAt d (a + BitVec.ofNat 64 o) 8 v :=
  ProverAsm.Bus.X64.wordAt_of_usizeAt (C.usize hu hr ho)

theorem word0 {a : BitVec 64} {r v : Nat} (hr : (a, r) ∈ x.rs) (hu : UsizeAt D.mem a v) (ho : 8 ≤ r) :
    WordAt d (a + BitVec.ofNat 64 0) 8 v :=
  C.word (o := 0) hr (by rw [off, BitVec.add_zero]; exact hu) ho

end Cx

/-- **The frames, the cell and the GOT slots** of a growth. -/
theorem Cx.rroom (C : Cx D x k ka kf kr N0 c m0 γ d) :
    ReservePcsSeg.Room (resOf k x m0 (cellOf D c) line sv) d := by
  have hN := C.room
  have h0 := C.pre.stack
  have hb : (gbase m0).toNat = (rspOf m0).toNat - 288 := by rw [gbase_sub]; exact dn_toNat h0 hN
  have h1 := h0.1
  have h2 := h0.2.1
  have hc40 : (cellOf D c).toNat + 40 ≤ 2 ^ 64 := C.cell_nw
  have stk : ∀ j < 136, scratchRet m0 D.S (gbase m0 + BitVec.ofNat 64 j) := fun j hj => gbase_stk h0 hN (by omega)
  refine ⟨fun j hj => C.stk_map (stk j hj), ?_, fun j hj => ?_, ?_, ?_, fun l hl => ?_⟩
  · show (gbase m0).toNat + 136 ≤ 2 ^ 64
    omega
  · show (d.get? (cellOf D c + 8#64 + BitVec.ofNat 64 j)).isSome
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact C.cell_map _ (by unfold scratchCellBytes; omega)
  · show (cellOf D c + BitVec.ofNat 64 8).toNat + 16 ≤ 2 ^ 64
    rw [toNat_add_ofNat _ 8 (by omega)]
    omega
  · refine ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun j hj hin => ?_
    exact C.cell_stk (BarFix.sub (k := 8) hin (by decide) (by decide)) (stk j hj)
  · have hl' : l ∈ runtimeSyms := by
      simp only [ReservePcsSeg.got3, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> decide
    obtain ⟨g1, g2, -⟩ := C.ghost.1.2.2.1 l hl'
    have hw := ReservePcsSeg.W8.of_wordAt g1
    rw [ProverX64V3Clmul.Trace.ofNat_toNat'] at hw
    refine ⟨hw, g2, ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun j hj hin => ?_⟩
    refine (C.facts (jWr_stk (stk j hj))).2.2.2 l hl' _ hin ?_
    rw [BarFix.at_off]
    exact BarFix.self _

/-- **A claim's steps have the growth's own bytes.** -/
theorem Cx.racc (C : Cx D x k ka kf kr N0 c m0 γ d) :
    ReservePcsSeg.Acc (X64.Conf.claim D.rt (Rd0 D x c m0 γ) (Wr0 D c m0 γ)) (resOf k x m0 (cellOf D c) line sv) where
  al := by
    have := C.pre.align
    have := (rspOf m0).isLt
    show (gbase m0).toNat % 16 = 8
    rw [gbase_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  frame j hj := by
    have h : Wr0 D c m0 γ (gbase m0 + BitVec.ofNat 64 j) := jWr_stk (gbase_stk C.pre.stack C.room (by omega))
    exact ⟨rd_wr h, h⟩
  cell j hj := by
    have h : Wr0 D c m0 γ (cellOf D c + BitVec.ofNat 64 8 + BitVec.ofNat 64 j) :=
      jWr_cell (LocalJob.inRange_add (by unfold scratchCellBytes; omega) (by decide))
    exact ⟨rd_wr h, h⟩
  got l hl j hj := by
    refine .inl (.inr ⟨l, ?_, ProverAsm.Runtime.inRange_ofLt hj⟩)
    simp only [ReservePcsSeg.got3, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> decide

/-- **A byte of the footprint that a call leaves as it was**: not on the callee's stack, and not among the bytes `G`
that the call takes or writes. -/
theorem keep_call {S : Nat} {m m' : MachineData} {σ' : RtState} {G Rel : BitVec 64 → Prop}
    (hc : SegCall D True (fun _ _ => False) c m0 γ d S m) (hp : RtPostRel D.rt S γ.rt σ' G Rel m m') {q : BitVec 64}
    (hq : Wr0 D c m0 γ q) (hs : ¬ scratch m S q) (hG : ¬ G q) : m'.dmem.get? q = m.dmem.get? q :=
  have hf := hc.foot q hq
  post_keep hp (hc.kept _ hf.2.1) hf.2.2.1 hs hG

/-- The environment of the two walks: the frame and the cell. -/
theorem Cx.wf2 (C : Cx D x k ka kf kr N0 c m0 γ st.data.dmem) (ret : BitVec 64) :
    (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) ret).WFRo :=
  wenv_wf2 C.frame_reg ⟨C.cell_map, C.cell_nw⟩ (C.frame_apart (by decide) fun q => C.cell_stk)

theorem Cx.rd2 (C : Cx D x k ka kf kr N0 c m0 γ d) :
    ∀ p ∈ [(fr m0 0, 168), (cellOf D c, scratchCellBytes)], ∀ q, InRange p.1 p.2 q →
      Wr0 D c m0 γ q := fun p hp q hq => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact jWr_stk (C.frame_stk hq)
  · exact jWr_cell hq

/-! ## From a segment before the copies to a segment of the job -/

/-- **The end of a segment before the copies** is one of the job: the shared bytes and the rows behind are as they were.
-/
theorem lift (C : Cx D x k ka kf kr N0 c m0 γ d) {st st' : MachineState} (hd : st.data.dmem = d) {e : Nat}
    {fr : BitVec 64 → Prop} (hne : e + 1 ≠ segs c) (hgood : ∀ i, c.start ≤ i → i < c.start + e / 4 → x.Good i d)
    (he : e / 4 ≤ c.stop - c.start) (h : Post0 D (BrAtB k ka kf D x) c m0 e γ st fr st') :
    SegPost D True False x.W x.Q segs (BrBd k ka kf D x) c m0 e γ st fr st' := by
  subst hd
  obtain ⟨γ', bs, hB, hG', hg, h1, h2, -, h4, h5, h6, h7, hs, hbs⟩ := h
  rw [ite_eq_right (Nat.succ_ne_zero e)] at hbs
  -- a byte of the output, and a shared byte
  have same : ∀ q, (x.R q ∨ x.W c q) → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq => hs q fun h => by
    have hu : (D.mem.get? q).isSome ∧ ¬ RtMem D.σ D.T D.lines D.mem q := hq.elim (fun hq => (C.at_.use hq).2.imp_right
      And.left) fun hq => ⟨(C.at_.out C.co hq).2.1, (C.at_.out C.co hq).2.2.1⟩
    obtain ⟨s1, s2, -⟩ := C.solid q hu.1 hu.2
    rcases h with h | h | h
    · rcases hq with hq | hq
      · exact C.off_foot hq h.1
      · have o := C.at_.out C.co hq
        rcases jWr_own h.1 with h | h | h
        · exact o.1 (C.loc h)
        · exact o.2.2.2.2.2 _ C.co.2.2 h
        · exact o.2.2.1 (C.hands _ h)
    · exact s2 h
    · exact not_isSome h s1
  refine ⟨γ', bs, ⟨hB, fun q hq => (same q (.inl hq)).trans (C.words q hq), fun i hi1 hi2 j hj l hl => ?_⟩, hG', hg, h1,
    h2, fun h => h.elim, h4, h5, h6, h7, fun q hq => hs q fun h => hq (h.imp_left fun h => ⟨?_, h.2⟩), ?_⟩
  · -- the rows behind
    have hi2 : i < c.start + e / 4 := by rwa [Nat.add_sub_cancel] at hi2
    refine fun t ht => (same _ (.inr ⟨i, hi1, by have := C.co.1; omega, ?_⟩)).trans (hgood i hi1 hi2 j hj l hl t ht)
    have ht8 : t < 8 := by rwa [ProverAsm.Commit.X64.Keep.length_toBytes] at ht
    rw [off, ProverAsm.Runtime.add_ofNat_add]
    refine ProverAsm.Runtime.inRange_ofLt ?_
    have h := Nat.mul_le_mul_right x.lanes hj
    rw [Nat.succ_mul] at h
    unfold BrArgs.outLen
    omega
  · rcases h.1 with h | h
    · exact h.elim
    · exact .inr h
  · rw [ite_eq_right hne]
    exact hbs

omit [Host] in
/-- The bytes of the segments before the copies are among the job's. -/
theorem wr_lift (h : Wr0 D c m0 γ q) : jWr D True x.W c m0 γ q := h.elim False.elim .inr
theorem rd_lift (h : Rd0 D x c m0 γ q) : jRd D True (fun _ => x.R) x.W c m0 γ q :=
  h.elim .inl fun h => .inr (h.imp_right wr_lift)

omit [Host] in
/-- The calls that end a segment, within more bytes. -/
theorem rtCall_mono [Kraken.Labels] {stop : MachineState → Prop} {rt : Runtime} {tb : BitVec 64} {Rd Wr Rd' Wr' : BitVec 64 → Prop}
    {st : MachineState} {G G' : MachineState → Prop} (h1 : ∀ q, Rd q → Rd' q) (h2 : ∀ q, Wr q → Wr' q)
    (hG : ∀ s, G s → G' s) (h : RtCallIn rt tb Rd Wr stop st G) : RtCallIn rt tb Rd' Wr' stop st G' := by
  refine RtCallIn.mono hG ?_
  rcases h with ⟨S, σ, a1, a2, a3, a4, a5, a6, a7, a8, h⟩ | ⟨S, σ, a1, a2, a3, a4, ad, a5, h⟩ |
    ⟨S, σ, a1, a2, a3, a4, a5, a6, h⟩ | ⟨S, σ, a1, a2, a3, a4, a5, a6, h⟩ | ⟨S, σ, a1, a2, a3, a4, a5, a6, h⟩
  · exact .inl ⟨S, σ, a1, a2, a3, a4, a5, a6, fun q hq => h1 q (a7 q hq), fun q hq => h2 q (a8 q hq), h⟩
  · exact .inr (.inl ⟨S, σ, a1, a2, a3, a4, ad, fun q hq => ⟨h1 q (a5 q hq).1, h2 q (a5 q hq).2⟩, h⟩)
  · exact .inr (.inr (.inl ⟨S, σ, a1, a2, a3, a4, fun q hq => ⟨h1 q (a5 q hq).1, h2 q (a5 q hq).2⟩,
      fun q hq => h2 q (a6 q hq), h⟩))
  · exact .inr (.inr (.inr (.inl ⟨S, σ, a1, a2, a3, a4, a5, fun q hq => ⟨h1 q (a6 q hq).1, h2 q (a6 q hq).2⟩, h⟩)))
  · exact .inr (.inr (.inr (.inr ⟨S, σ, a1, a2, a3, a4, a5, fun q hq => ⟨h1 q (a6 q hq).1, h2 q (a6 q hq).2⟩, h⟩)))

omit [Host] in
theorem free_mono [Kraken.Labels] {rt : Runtime} {Rd Wr Rd' Wr' : BitVec 64 → Prop} {st : MachineState}
    {G G' : (BitVec 64 → Prop) → MachineState → Prop} (h1 : ∀ q, Rd q → Rd' q) (h2 : ∀ q, Wr q → Wr' q)
    (hG : ∀ f s, G f s → G' f s) (h : FreeIn rt Rd Wr st G) : FreeIn rt Rd' Wr' st G' := by
  obtain ⟨S, σ, n, a1, a2, a3, a4, a5, h⟩ := h
  exact ⟨S, σ, n, a1, a2, a3, a4, fun q hq => ⟨h1 q (a5 q hq).1, h2 q (a5 q hq).2⟩, fun s hs => hG _ s (h s hs)⟩

end

end

#guard_axioms go
#guard_axioms Cx.move
#guard_axioms lift

end ProverX64V3Clmul.Ntt.BuiltRows
