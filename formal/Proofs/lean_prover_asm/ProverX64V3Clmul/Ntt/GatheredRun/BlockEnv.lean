module

public import ProverX64V3Clmul.Ntt.GatheredRun.BlockPlace
public import ProverX64V3Clmul.Ntt.GatheredRun.CopyEntry
public import ProverX64V3Clmul.Ntt.GatheredRun.LoopHead
public import ProverX64V3Clmul.Ntt.GatheredRun.Seg1
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure: the places and the words of a block's write-back

- `InLoop`: what holds of memory at each point of the claim's loop, while its rows change: the shared bytes are the
  dispatch's, the claim's footprint is data memory, the frame's words, the scratch, the job's invariant.
- `InLoop.start`: it holds at the loop's head, from what `loop_run` is given.
- `InLoop.env`: the four copies' places (`CopyEnv`, so `Lines`), for a block of a task that the claim has.
- `AtOut`: the frame's words at a write-back (1180, 1207). `AtOut.stream`, `AtOut.copy`: from these and `InLoop`, the
  words that the four ways read (`StreamPre`, `CopyPre`).
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverAsm.Contract.Commit.TransformJobs (gpassWords)

set_option Elab.async false

@[expose] public section

/-- **In claim `c`'s loop, at the memory `d`.** -/
structure InLoop [Kraken.Labels] (D : Disp) (y : GJob) (c : Claim) (m0 : MachineData) (γ : Ghost)
    (line : BitVec 64 × Nat) (len : Nat) (d : DataMem) : Prop where
  pre : ClaimPre D.S D.job D.cell (fun _ => True) (fun _ => False) (fun _ _ => True) c m0
  stk : rspOf m0 = D.stk c.worker
  read : ∀ q, y.R q → d.get? q = D.mem.get? q
  foot : ∀ q, jWr D True y.W c m0 γ q → (d.get? q).isSome ∧ GotApart q 1
  tok : γ.tok c.worker = lineTok line
  rt : ∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q
  got : WordAt d (gotAddr "memcpy") 8 (Kraken.label! "memcpy").toBitVec.toNat ∧ NoWrap (gotAddr "memcpy") 8
  enough : y.need ≤ 8 * len
  loop : Loop y m0 (cellOf D c) line d
  scr : ScratchF d (cellOf D c) line (2 ^ 64 - 1) len
  inv : y.Inv d
  nonnull : line.1 ≠ 0#64

/-- **The frame's words at the write-back of block `bl`** of task `x`, for the lanes from `8 t`. -/
structure AtOut (y : GJob) (m0 : MachineData) (bl x t : Nat) (d : DataMem) : Prop where
  rows : WordAt d (fr m0 48) 8 y.gp.B
  resid : WordAt d (fr m0 88) 8 (8 * x)
  block : WordAt d (fr m0 160) 8 bl
  first : WordAt d (fr m0 184) 8 y.gp.firstRow
  lanes : WordAt d (fr m0 192) 8 y.gp.numNtts
  bytes : WordAt d (fr m0 240) 8 (64 * t)
  place : WordAt d (fr m0 40) 8 (y.place bl x t)

/-- The values of the six words that give the block's place. -/
def outVals (y : GJob) (bl x t : Nat) (o : Nat) : BitVec 64 :=
  if o = 48 then BitVec.ofNat 64 y.gp.B else if o = 88 then BitVec.ofNat 64 (8 * x) else
    if o = 160 then BitVec.ofNat 64 bl else if o = 184 then BitVec.ofNat 64 y.gp.firstRow else
      if o = 192 then BitVec.ofNat 64 y.gp.numNtts else BitVec.ofNat 64 (64 * t)

end

public section

/-- A byte of a range is at an offset of it, by numbers. The range comes before the bound, so that `omega` knows `n`. -/
theorem inRange_to {a q : BitVec 64} {A n : Nat} (e : a.toNat = A) (hq : InRange a n q) (h : A + n ≤ 2 ^ 64) :
    A ≤ q.toNat ∧ q.toNat < A + n := by
  subst e
  exact (NativeRustcX64.Sym.inRange_iff h).1 hq

/-- The converse of `inRange_to`. -/
theorem inRange_of {a q : BitVec 64} {A n : Nat} (e : a.toNat = A) (hq : A ≤ q.toNat ∧ q.toNat < A + n)
    (h : A + n ≤ 2 ^ 64) : InRange a n q := by
  subst e
  exact (NativeRustcX64.Sym.inRange_iff h).2 hq

/-- The address `B` below `b`, by a sum. A sum keeps `omega` from a difference of a difference. -/
theorem below_toNat {b : BitVec 64} {B : Nat} (h : B ≤ b.toNat) : (b - BitVec.ofNat 64 B).toNat + B = b.toNat := by
  rw [ProverAsm.Commit.X64.toNat_sub_ofNat h]
  exact Nat.sub_add_cancel h

/-- **A callee's stack is on the claim's**: `b` is the callee's RSP, `o` bytes below the claim's, and the bytes are `n`
from `B` below `b`. -/
theorem callee_in {m0 : MachineData} {N B o n : Nat} {a b q : BitVec 64} (h0 : StackOk m0 N)
    (eb : b.toNat + o = (rspOf m0).toNat) (hB : B + o ≤ N) (ha : a.toNat + B = b.toNat) (hn : n ≤ B + o + 8)
    (hq : InRange a n q) : scratchRet m0 N q := by
  have h1 := h0.1
  have h2 := h0.2.1
  have e0 := below_toNat h1
  have n1 : a.toNat + n ≤ 2 ^ 64 := by omega
  have n2 : (rspOf m0 - BitVec.ofNat 64 N).toNat + (N + 8) ≤ 2 ^ 64 := by omega
  have h3 := (NativeRustcX64.Sym.inRange_iff n1).1 hq
  refine (NativeRustcX64.Sym.inRange_iff n2).2 ?_
  omega

/-- The part of a callee's stack that is below the frame's offset 8. -/
theorem callee_low {m0 : MachineData} {N B o n : Nat} {a b q : BitVec 64} (h0 : StackOk m0 N)
    (eb : b.toNat + o = (rspOf m0).toNat) (hB : B + o ≤ N) (ha : a.toNat + B = b.toNat) (hn : n + 504 ≤ B + o)
    (hq : InRange a n q) : InRange (rspOf m0 - BitVec.ofNat 64 N) (N - 504) q := by
  have h1 := h0.1
  have h2 := h0.2.1
  have e0 := below_toNat h1
  have n1 : a.toNat + n ≤ 2 ^ 64 := by omega
  have h3 := (NativeRustcX64.Sym.inRange_iff n1).1 hq
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 504 := ⟨N - 504, by omega⟩
  rw [Nat.add_sub_cancel]
  have n2 : (rspOf m0 - BitVec.ofNat 64 (M + 504)).toNat + M ≤ 2 ^ 64 := by omega
  refine (NativeRustcX64.Sym.inRange_iff n2).2 ?_
  omega

/-- The frame's address, by a sum. -/
theorem fr0_toNat {m0 : MachineData} {N : Nat} (h0 : StackOk m0 N) (hN : 512 ≤ N) :
    (fr m0 0).toNat + 512 = (rspOf m0).toNat := by
  rw [fr_toNat h0 hN (o := 0) (by decide), Nat.add_zero]
  exact Nat.sub_add_cancel (Nat.le_trans hN h0.1)

/-- A word of the pass. -/
theorem GJob.Inv.word [Kraken.Labels] {y : GJob} {d : DataMem} (h : y.Inv d) (i o v : Nat)
    (hi : (gpassWords y.gp y.src y.stream)[i]? = some (o, v)) : WordAt d (y.pass + BitVec.ofNat 64 o) 8 v := by
  obtain ⟨⟨-, -, -, -, -, hw, -⟩, -⟩ := h
  exact ProverAsm.Bus.X64.wordAt_of_usizeAt (hw (o, v) (List.mem_of_getElem? hi))

/-- The window does not wrap around. -/
theorem GJob.Inv.win_nw [Kraken.Labels] {y : GJob} {d : DataMem} (h : y.Inv d) : y.w.toNat + y.winLen ≤ 2 ^ 64 :=
  h.1.2.2.2.2.2.2.2.2.2.2.2.2.1

section
variable [Host] {k ka kf N : Nat} {D : Disp} {y : GJob} {c : Claim} {m0 : MachineData} {γ : Ghost}
  {line : BitVec 64 × Nat} {len : Nat} {d : DataMem} {bl x t : Nat}

/-- **`InLoop` at the loop's head.** -/
theorem InLoop.start (h : Site D y) (hG : GrowOk D y) (hco : ClaimOf D.T D.job.tasks c) (S : Still D y c m0 d)
    (hen : y.need ≤ 8 * len) (hl : Loop y m0 (cellOf D c) line d) (hs : ScratchF d (cellOf D c) line (2 ^ 64 - 1) len)
    (ht : γ.tok c.worker = lineTok line) (hg : GhostOk D.rt D.T γ d) (hpl : Solid D γ d)
    (hh : ∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q) : InLoop D y c m0 γ line len d := by
  have hff : ∀ q, jWr D True y.W c m0 γ q → ¬ D.Id q ∧ (d.get? q).isSome ∧ ¬ γ.rt.own q ∧ GotApart q 1 :=
    fun q hq => foot_facts h.ok (h.footOk hG hh) hco S.stk hg hpl hq
  have hm : "memcpy" ∈ runtimeSyms := by decide
  obtain ⟨g1, g2, -⟩ := hg.1.2.2.1 _ hm
  -- the lines are a live block
  have h0 : 0 < line.2 := by
    have h1 := (GJob.group_bounds hG.small).2.1
    have h2 := y.need_split
    have h3 : len ≤ line.2 := hs.2.2.2.1.2
    omega
  have hin : lineBlock line ∈ γ.tok c.worker := by
    rw [ht]
    unfold lineTok
    rw [ite_eq_left h0]
    exact List.mem_singleton_self _
  have hne : line.1 ≠ 0#64 := (hg.1.2.1.2.2 _ (hg.2.1 _ hco.2.2 _ hin)).2.2.1
  exact ⟨S.pre, S.stk, fun q hq => S.mem q (.inl hq), fun q hq => ⟨(hff q hq).2.1, (hff q hq).2.2.2⟩, ht, hh, ⟨g1, g2⟩,
    hen, hl, hs, h.inv.agree (fun q hq => S.mem q (.inl (.inl hq))) fun i hi =>
      (hpl _ (h.bytes _ (.inr (ProverAsm.Runtime.inRange_ofLt hi))).2.1
        (h.bytes _ (.inr (ProverAsm.Runtime.inRange_ofLt hi))).2.2.1).1, hne⟩

/-- **The places of a block's write-back**, its group at `s` in the lines. -/
theorem InLoop.env (h : Site D y) (hG : GrowOk D y) (hco : ClaimOf D.T D.job.tasks c)
    (L : InLoop D y c m0 γ line len d) (hx : BlockIx y bl x t) (h1 : c.start ≤ x) (h2 : x < c.stop) {s : BitVec 64}
    (hs : ∀ q, InRange s (64 * (8 * y.rows)) q → InRange line.1 (lineBytes * line.2) q)
    (hsn : NoWrap s (64 * (8 * y.rows))) :
    CopyEnv d (y.dst bl x t) s y.pass (fr m0 0) y.rows y.gp.numNtts D.rt.budget (scratchRet m0 D.S)
      (jRd D True (fun _ => y.R) y.W c m0 γ) (jWr D True y.W c m0 γ) := by
  have hroom := hG.room
  have hO := h.ok
  have h0 : StackOk m0 D.S := L.pre.2.2.2.1
  have h01 := h0.1
  have h02 := h0.2.1
  have hF0 : (fr m0 0).toNat = (rspOf m0).toNat - 512 + 0 := fr_toNat h0 (by omega) (by decide)
  have hloc : ∀ q, scratchRet m0 D.S q → D.Local q := fun q hq => LocalJob.scratch_local L.stk hco hq
  -- the lines' bytes are the claim's rows
  have hW : ∀ c' < 8 * y.rows, ∀ q, InRange (y.dst bl x t c') 64 q → y.W c q := fun c' hc' q hq =>
    line_W h.gpOk hx hc' h1 h2 hq
  -- the group's bytes are the worker's lines
  have hsw : ∀ q, InRange s (64 * (8 * y.rows)) q → InWords (γ.tok c.worker) q := fun q hq =>
    lines_words L.tok (hs q hq)
  have hsj : ∀ q, InRange s (64 * (8 * y.rows)) q → jWr D True y.W c m0 γ q := fun q hq => by
    obtain ⟨b, hb, hin⟩ := hsw q hq
    exact .inr (.inr (.inr ⟨b, hb, .inl trivial, hin⟩))
  have hpR : ∀ q, InRange y.pass 193 q → y.R q := fun q hq => .inl ⟨(y.pass, 193), by simp [GJob.reads], hq⟩
  -- the callee's stack and the frame are on the claim's
  have hbud : D.rt.budget ≤ (fr m0 0).toNat ∧ D.rt.budget + 512 ≤ D.S ∧ D.rt.budget + 520 ≤ D.rt.budget + 512 + 8 := by
    omega
  have hstk : ∀ q, InRange (fr m0 0 - BitVec.ofNat 64 D.rt.budget) (D.rt.budget + 520) q → scratchRet m0 D.S q :=
    fun q hq => callee_in h0 (fr0_toNat h0 (by omega)) hbud.2.1 (below_toNat hbud.1) hbud.2.2 hq
  -- a byte of the footprint is in no GOT slot
  have hgo : ∀ q, InRange (gotAddr "memcpy") 8 q → ¬ jWr D True y.W c m0 γ q := fun q hq hj => by
    refine (L.foot q hj).2 "memcpy" (by decide) _ hq ?_
    rw [BarFix.at_off]
    exact BarFix.self q
  refine ⟨⟨fun c' hc' => line_nw h.gpOk L.inv.win_nw hx hc',
      fun c' hc' j hj => (L.foot _ (.inl (hW c' hc' _ (ProverAsm.Runtime.inRange_ofLt hj)))).1,
      fun c1 hc1 c2 hc2 hne q hq => line_sep h.gpOk h.winNw hx hc1 hc2 hne hq, hsn,
      fun j hj => (L.foot _ (hsj _ (ProverAsm.Runtime.inRange_ofLt hj))).1, h.passNw, fun j hj => ?_,
      fun c' hc' q hq => ⟨fun hq' => ?_, fun hq' => ?_, fun hq' => ?_⟩, L.inv.word 17 184 _ rfl,
      fun c' hc' q hq => ⟨.inr (.inr (.inl (hW c' hc' q hq))), .inl (hW c' hc' q hq)⟩, fun q hq => ?_⟩,
    fun q hq hq' => ?_, by omega, by omega, fr_al L.pre.2.2.2.2.1, hstk, fun j hj => ?_, fun q hq => ⟨.inr (.inr (.inr (.inl hq))),
      .inr (.inl hq)⟩, L.got.1, L.got.2, fun q hq => ⟨fun h' => hgo q hq (.inr (.inl h')),
        fun c' hc' h' => hgo q hq (.inl (hW c' hc' q h'))⟩, fun q hq => .inl (.inr ⟨"memcpy", by decide, hq⟩)⟩
  · -- the pass is data memory
    have hq := hpR _ (ProverAsm.Runtime.inRange_ofLt (a := y.pass) hj)
    rw [L.read _ hq]
    exact (h.use (c := c) (.inl hq)).2.1
  · -- a line is off the group
    exact (h.use (.inr (hW c' hc' q hq))).2.2.1 (L.rt q (hsw q hq'))
  · exact (h.winOff q (hW c' hc' q hq).win).1 (hpR q hq')
  · exact (h.use (.inr (hW c' hc' q hq))).1 (hloc q hq')
  · rcases hq with hq | hq | hq
    · exact .inr (.inr (hsj q hq))
    · exact .inl (hpR q hq)
    · exact .inr (.inr (.inr (.inl hq)))
  · -- the group and the pass are off the stack
    rcases hq with hq | hq
    · exact hO.loc_src (hloc q hq') (src_iff.2 (L.rt q (hsw q hq)))
    · exact (h.use (c := c) (.inl (hpR q hq))).1 (hloc q hq')
  · exact (L.foot _ (.inr (.inl (hstk _ (ProverAsm.Runtime.inRange_ofLt hj))))).1

/-- The stage and the scratch are in the lines. -/
theorem InLoop.groups (L : InLoop D y c m0 γ line len d) :
    ((∀ q, InRange line.1 (64 * (8 * y.rows)) q → InRange line.1 (lineBytes * line.2) q) ∧
      NoWrap line.1 (64 * (8 * y.rows))) ∧
    (y.rest = y.group → (∀ q, InRange (line.1 + BitVec.ofNat 64 (8 * y.group)) (64 * (8 * y.rows)) q →
      InRange line.1 (lineBytes * line.2) q) ∧
      NoWrap (line.1 + BitVec.ofNat 64 (8 * y.group)) (64 * (8 * y.rows))) := by
  have hen := L.enough
  have hsp := y.need_split
  have hle : len ≤ line.2 := L.scr.2.2.2.1.2
  have hnw : line.1.toNat + 64 * line.2 ≤ 2 ^ 64 := L.scr.2.2.2.2.2.2.1
  have hgr : y.group = y.rows * 64 := rfl
  have hp : 0 < y.rows := Nat.two_pow_pos _
  refine ⟨⟨fun q hq => ?_, ?_⟩, fun hr => ⟨fun q hq => ?_, ?_⟩⟩
  · have hlt : (q - line.1).toNat < 64 * (8 * y.rows) := hq
    show (q - line.1).toNat < 64 * line.2
    omega
  · unfold NoWrap
    omega
  · have hlt : (q - (line.1 + BitVec.ofNat 64 (8 * y.group))).toNat < 64 * (8 * y.rows) := hq
    rw [← BarFix.at_off (line.1 + BitVec.ofNat 64 (8 * y.group)) q, BitVec.add_assoc, ← BitVec.ofNat_add]
    refine ProverAsm.Runtime.inRange_ofLt ?_
    unfold lineBytes
    omega
  · unfold NoWrap
    rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
    omega

omit [Host] in
/-- The frame's address `o`, from its start. -/
theorem fr_base (m0 : MachineData) (o : Nat) : fr m0 0 + BitVec.ofNat 64 o = fr m0 o := by
  rw [fr_add, Nat.zero_add]

/-- A word that the loop keeps in the frame. -/
theorem InLoop.word (L : InLoop D y c m0 γ line len d) {o : Nat} {v : BitVec 64}
    (hw : (o, v) ∈ loopWords y m0 (cellOf D c) line) : WordAt d (fr m0 0 + BitVec.ofNat 64 o) 8 v.toNat := by
  rw [fr_base]
  exact L.loop.words (o, v) hw

/-- The stream byte in the frame. -/
theorem InLoop.byte (L : InLoop D y c m0 γ line len d) :
    d.get? (fr m0 0 + BitVec.ofNat 64 23) = some (if y.stream then 1 else 0) := by
  rw [fr_base]
  exact L.loop.strm

/-- **The words of a streamed copy**: `oa`, `on`, `os` the offsets of the group's alignment word, lines and address. -/
theorem AtOut.stream (hG : GrowOk D y) (L : InLoop D y c m0 γ line len d) (O : AtOut y m0 bl x t d) {s : BitVec 64}
    (E : CopyEnv d (y.dst bl x t) s y.pass (fr m0 0) y.rows y.gp.numNtts D.rt.budget (scratchRet m0 D.S)
      (jRd D True (fun _ => y.R) y.W c m0 γ) (jWr D True y.W c m0 γ)) (hst : y.stream = true) {oa on os : Nat}
    (ha : (oa, 0#64) ∈ loopWords y m0 (cellOf D c) line)
    (hn : (on, BitVec.ofNat 64 (y.group / 8)) ∈ loopWords y m0 (cellOf D c) line)
    (hs : (os, s) ∈ loopWords y m0 (cellOf D c) line) :
    StreamPre d (fr m0 0) y.pass s oa on os (y.place bl x t) y.rows := by
  obtain ⟨-, g2, g3, -, -⟩ := GJob.group_bounds hG.small
  have hgr : y.group = y.rows * 64 := rfl
  refine ⟨E.high, fun j hj => ?_, E.lines.pnw, E.lines.pmap, ?_, L.word ha, ?_, L.word hs, ?_,
    L.inv.word 12 144 _ rfl, Nat.two_pow_pos _, by omega⟩
  · rw [frame_shift _ D.rt.budget j]
    exact E.smap _ (by omega)
  · rw [L.byte, hst]
    rfl
  · have e : (BitVec.ofNat 64 (y.group / 8)).toNat = 8 * y.rows := by
      rw [BitVec.toNat_ofNat]
      omega
    have h := L.word hn
    rwa [e] at h
  · rw [fr_base]
    exact O.place

/-- **The words of a copy with `memcpy`**: `oN`, `oG` the offsets of the group's words and address. -/
theorem AtOut.copy (h : Site D y) (hG : GrowOk D y) (L : InLoop D y c m0 γ line len d) (hx : BlockIx y bl x t)
    (O : AtOut y m0 bl x t d) (hst : y.stream = false) {s : BitVec 64} {oN oG : Nat}
    (hn : (oN, BitVec.ofNat 64 y.group) ∈ loopWords y m0 (cellOf D c) line)
    (hs : (oG, s) ∈ loopWords y m0 (cellOf D c) line) :
    CopyPre d (fr m0 0) y.pass s y.w (y.w + BitVec.ofNat 64 (8 * y.place bl x t)) oN oG y.rows (outVals y bl x t) := by
  obtain ⟨-, g2, g3, -, -⟩ := GJob.group_bounds hG.small
  have hgr : y.group = y.rows * 64 := rfl
  have hb := (hx.bounds h.gpOk).1
  refine ⟨?_, L.inv.word 12 144 _ rfl, L.inv.word 16 176 _ rfl, ?_, L.word hs,
    L.word (v := y.pass) (by simp [loopWords, bodyWords]), fun o ho => ?_, ?_, Nat.two_pow_pos _, by omega⟩
  · rw [L.byte, hst]
    rfl
  · have e : (BitVec.ofNat 64 y.group).toNat = 64 * y.rows := by
      rw [BitVec.toNat_ofNat]
      omega
    have h := L.word hn
    rwa [e] at h
  · have small : ∀ {o n : Nat}, WordAt d (fr m0 o) 8 n →
        WordAt d (fr m0 0 + BitVec.ofNat 64 o) 8 (BitVec.ofNat 64 n).toNat := fun hw => by
      rw [fr_base, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ProverX64V3Clmul.Trace.lt_of_wordAt hw)]
      exact hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl
    · exact small O.rows
    · exact small O.resid
    · exact small O.block
    · exact small O.first
    · exact small O.lanes
    · exact small O.bytes
  · -- the address of the block's first line
    show BitVec.ofNat 64 (64 * t) + y.w + BitVec.ofNat 64 y.gp.numNtts * (BitVec.ofNat 64 (8 * x) +
      BitVec.ofNat 64 y.gp.B * BitVec.ofNat 64 bl - BitVec.ofNat 64 y.gp.firstRow) * BitVec.ofNat 64 8 = _
    have e1 : BitVec.ofNat 64 (8 * x) + BitVec.ofNat 64 y.gp.B * BitVec.ofNat 64 bl - BitVec.ofNat 64 y.gp.firstRow =
        BitVec.ofNat 64 (y.first bl x) := by
      rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, show 8 * x + y.gp.B * bl = y.first bl x + y.gp.firstRow by
        unfold GJob.first
        rw [Nat.mul_comm y.gp.B bl]
        omega, BitVec.ofNat_add, BitVec.add_sub_cancel]
    rw [e1, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, BitVec.add_comm (BitVec.ofNat 64 (64 * t)) y.w, BitVec.add_assoc,
      ← BitVec.ofNat_add]
    refine congrArg (fun n => y.w + BitVec.ofNat 64 n) ?_
    unfold GJob.place
    rw [Nat.mul_comm y.gp.numNtts]
    omega

/-! ## The write-backs -/

/-- **The write-back of a block from the scratch**, from 1180, streamed or not. -/
theorem scratch_out (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (h : Site D y)
    (hG : GrowOk D y) (hL : LaneOk y) (hco : ClaimOf D.T D.job.tasks c) {st : MachineState}
    (L : InLoop D y c m0 γ line len st.data.dmem) (hx : BlockIx y bl x t) (h1 : c.start ≤ x) (h2 : x < c.stop)
    (O : AtOut y m0 bl x t st.data.dmem) (hr : y.rest = y.group) (hpc : st.pc = Host.addrOf (k + 1180))
    (hsp : rspOf st.data = fr m0 8) (h15 : reg st.data .r15 = y.pass) (hdf : st.data.df = false)
    (h13 : reg st.data .r13 = y.w) (hbp : reg st.data .rbp = BitVec.ofNat 64 (y.gp.step * y.gp.numNtts)) :
    Eventually (RunStepIn Host.exe D.rt.loose (jRd D True (fun _ => y.R) y.W c m0 γ) (jWr D True y.W c m0 γ))
      (BlockOut k st.data.dmem (y.dst bl x t) (line.1 + BitVec.ofNat 64 (8 * y.group)) y.pass (fr m0 8) y.rows
        (CopyMem (fr m0 0) D.rt.budget)) st := by
  have hsp' : rspOf st.data = fr m0 0 + 8#64 := hsp.trans (fr_base m0 8).symm
  obtain ⟨a1, a2⟩ := L.groups.2 hr
  have E := L.env h hG hco hx h1 h2 a1 a2
  rw [show fr m0 8 = fr m0 0 + 8#64 from (fr_base m0 8).symm]
  cases hst : y.stream
  · exact scratch_memcpy (Nat.le_refl _) hk E (O.copy h hG L hx hst (by simp [loopWords, hr]) (by simp [loopWords]))
      hpc hsp' h15 hdf h13 hbp
  · exact (toRun (scratch_copy hk (O.stream hG L E hst (by simp [loopWords]) (by simp [loopWords, hr])
      (by simp [loopWords])) (E.lines.mono fun q hq => E.frame_stk hq)
      (fun c' hc' => line_align h.gpOk L.inv.win_nw hx hL.eight (hL.align hst) hc') hpc hsp' h15 hdf h13 hbp)).monoR
      fun s' hs => hs.out _

/-- **The write-back of the first block from the stage**, from 1207, streamed or not. -/
theorem stage_out (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (h : Site D y) (hG : GrowOk D y)
    (hL : LaneOk y) (hco : ClaimOf D.T D.job.tasks c) {st : MachineState}
    (L : InLoop D y c m0 γ line len st.data.dmem) (hx : BlockIx y bl x t) (h1 : c.start ≤ x) (h2 : x < c.stop)
    (O : AtOut y m0 bl x t st.data.dmem) (hpc : st.pc = Host.addrOf (k + 1207))
    (hsp : rspOf st.data = fr m0 8) (h15 : reg st.data .r15 = y.pass) (hdf : st.data.df = false)
    (hw : WordAt st.data.dmem (fr m0 176) 8 y.w.toNat)
    (hI : WordAt st.data.dmem (fr m0 24) 8 (y.gp.step * y.gp.numNtts)) :
    Eventually (RunStepIn Host.exe D.rt.loose (jRd D True (fun _ => y.R) y.W c m0 γ) (jWr D True y.W c m0 γ))
      (BlockOut k st.data.dmem (y.dst bl x t) line.1 y.pass (fr m0 8) y.rows (CopyMem (fr m0 0) D.rt.budget)) st := by
  have hsp' : rspOf st.data = fr m0 0 + 8#64 := hsp.trans (fr_base m0 8).symm
  obtain ⟨b1, b2⟩ := L.groups.1
  have E := L.env h hG hco hx h1 h2 b1 b2
  rw [show fr m0 8 = fr m0 0 + 8#64 from (fr_base m0 8).symm]
  rw [← fr_base] at hw hI
  cases hst : y.stream
  · exact stage_memcpy (Nat.le_refl _) hk E (O.copy h hG L hx hst (by simp [loopWords]) (by simp [loopWords])) hpc
      hsp' h15 hdf hw hI
  · exact (toRun (stage_copy hk (O.stream hG L E hst (by simp [loopWords]) (by simp [loopWords])
      (by simp [loopWords])) (E.lines.mono fun q hq => E.frame_stk hq)
      (fun c' hc' => line_align h.gpOk L.inv.win_nw hx hL.eight (hL.align hst) hc') hpc hsp' h15 hdf hw hI)).monoR
      fun s' hs => hs.out _

end

end

#guard_axioms InLoop.env
#guard_axioms scratch_out
#guard_axioms stage_out

end ProverX64V3Clmul.Ntt.GatheredRun
