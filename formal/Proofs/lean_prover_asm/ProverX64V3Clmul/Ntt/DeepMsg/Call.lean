module

public import ProverX64V3Clmul.Ntt.DeepMsg.Layers
public import ProverX64V3Clmul.Ntt.DeepMsg.Place
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `DeepPass::with_message`'s closure on the pool, the tasks: to the sink's call, or to the return

- `msg_call`: at the sink's entry the machine is at the call's position (`OwnNext`): the sink's contract holds of the
  arguments, and the rows are in the worker's own block.
- `task_run`: a task from the loop's head to that call.
- `seg4`: the resize, the frame of the loop, and the first task. `seg0_back`: from the sink's return, the next task or the closure's return.
-/

namespace ProverX64V3Clmul.Ntt.DeepMsg

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.HandOver (HoSinkRep)
open ProverX64V3Clmul.Ntt.Deep (toNat_ofNat_lt dn_toNat callee_stk length_deepRows)
open ProverX64V3Clmul.Ntt.GatheredRun (toRun apart_of lineTok_pos lines_words)

set_option Elab.async false

public section

section
variable [Host] {Loc : Type} {D : Disp} {x : MsgArgs} {k ka kf kr N0 : Nat} {P : SinkParts Loc} {Bad : BitVec 64 → Prop}
  {Q : DataMem × (Claim → Loc) → Prop} {c : Claim} {m0 : MachineData} {γ : Ghost} {d d' : DataMem}
  {st s1 : MachineState} {i : Nat} {line : BitVec 64 × Nat} {s : DataMem × (Claim → Loc)}

/-- **A claim's own writes are a step of its worker**, and the other workers' scratches stay at rest. -/
theorem Cx.own_step (C : Cx D x k ka kf kr N0 P Bad c m0 γ d) (hk : Kept d d') (hs : SameOutside d d' (Wr0 D c m0 γ)) :
    GhostStep c.worker γ γ d d' ∧
      ∀ w < D.T, w ≠ c.worker → AtRest D.tbs D.off γ d w → AtRest D.tbs D.off γ d' w := by
  have C1 := C.move hk hs
  have hg : GhostStep c.worker γ γ d d' := ⟨fun q _ hq => hk q hq, fun _ _ => rfl, fun _ hb => .inl hb,
    fun _ hq => .inl hq, fun _ hb hn => absurd hb hn, fun _ hb => .inl hb, fun _ hq => .inl hq, rfl, rfl⟩
  refine ⟨hg, (C.glob.step C.at_ C.ghost C.co C.pre.stk C1.ghost hg (fun _ hq => .inl hq)
    (fun b hb h => h.resolve_left fun h => h hb) (fun p _ hn => ?_) fun q hq => hs q fun h => hq (.inl
      ⟨h, (C.facts h).1⟩)).2.2⟩
  rw [hs p fun h => not_isSome hn (C.facts h).2.1]
  exact hn

/-- **At the sink's entry.** -/
theorem msg_call (J : JobPlace D P) (r : HoSinkRep D P) (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem)
    (hR : poolRep D P (msgTramp D x k ka kf P) Q st.data.dmem γ s) (hlo : c.start ≤ i) (hi : i < c.stop)
    (ht : γ.tok c.worker = lineTok line) (hk : Kept st.data.dmem s1.data.dmem)
    (hs : SameOutside st.data.dmem s1.data.dmem (Wr0 D c m0 γ)) (Z : Sunk k D x c m0 i (γ.tok c.worker) line s1) {e : Nat}
    (he : ¬ e + 1 < (if i = c.start then 5 else 1)) :
    OwnNext D P (msgTramp D x k ka kf P) Bad c m0 i e γ st s (fun _ => False) none s1 := by
  have o := C.at_
  have E := o.entryOk
  have hw := C.co.2.2
  have C1 := C.move hk hs
  obtain ⟨hgs, hrest⟩ := C.own_step hk hs
  have h0 := C.pre.stack
  have h1 := h0.1
  have h2 := h0.2.1
  have hsh := o.shape
  have hfit := hsh.chunk_le
  have hcp := hsh.chunk_pos
  have hroom := o.roomSink
  obtain ⟨hlb, hlnw, -⟩ := Z.loop.fit
  have htl := C.task_lt hi
  -- the block
  have hblk : P.blk (P.first + i * 2 ^ P.k) = msgBlk x i := o.blk i (by rw [o.tasks]; exact htl)
  have hlen : (P.blk (P.first + i * 2 ^ P.k)).length = x.chunk := by
    rw [hblk, msgBlk, length_deepRows, MsgArgs.chunk, Nat.mul_comm]
  have hrdx : reg s1.data .rdx = line.1 := Z.rdx
  have tok : ∀ q, InRange line.1 (8 * x.chunk) q → InWords (γ.tok c.worker) q := fun q hq => lines_words ht (by
    have : (q - line.1).toNat < 8 * x.chunk := hq
    show (q - line.1).toNat < 64 * line.2
    omega)
  have tokAt : ∀ j < 8 * (P.blk (P.first + i * 2 ^ P.k)).length,
      InWords (γ.tok c.worker) (off (reg s1.data .rdx) j) := fun j hj => by
    rw [hlen] at hj
    rw [hrdx]
    exact tok _ (ProverAsm.Runtime.inRange_ofLt hj)
  -- the job's bytes
  have hjm : ∀ q, JobByte P.J P.H st.data.dmem q → ¬ Wr0 D c m0 γ q := fun q hq h => by
    rcases wr_own h with h | h
    · exact (msg_byte J o r hR hq).1.1 (C.loc h)
    · exact job_mine J o r hR hw h hq
  have hH : P.H s1.data.dmem = P.H st.data.dmem := (jobByte_same r.reads fun q hq => hs q (hjm q hq)).1
  -- the callee's stack
  have hsp : rspOf s1.data = rspOf m0 - BitVec.ofNat 64 240 := Z.rsp.trans (fr_zero m0)
  have hcs : ∀ q, scratchRet s1.data P.S q → scratchRet m0 D.S q := fun q hq => callee_stk h1 h2 hsp hroom hq
  have hloc : ∀ q, scratchRet s1.data P.S q → D.Local q := fun q hq => C.loc (hcs q hq)
  have e160 := dn_toNat h0 (j := 240) (by omega)
  have hcall : SinkCallAt D.rt P.S P.sink P.J P.H γ.rt (P.first + i * 2 ^ P.k) (P.blk (P.first + i * 2 ^ P.k))
      s1.data := by
    refine ⟨⟨⟨by rw [hsp, e160]; omega, by rw [hsp, e160]; omega, fun j hj => C1.stk_map (hcs _
        (ProverAsm.Runtime.inRange_ofLt hj))⟩, C1.ghost.1.1, C1.ghost.1.2.1, fun q hq => (C1.facts (jWr_stk
          (hcs q hq))).2.2.1, C1.ghost.1.2.2, fun l hl j hj hq => (C1.facts (jWr_stk (hcs _ hq))).2.2.2 l hl j hj
            (BarFix.self _)⟩,
      ?_, ?_, ?_, ?_, Z.df, by rw [hsp, e160]; have := C.pre.align; omega, fun q hq hj =>
        (msg_byte J o r hR (.inl hj)).1.1 (hloc q hq), fun q hj => ⟨(msg_byte J o r hR (.inl hj)).1.2.2.1, o.got q hj⟩,
      fun b hb => (hR.2.1 b (hH ▸ hb)).1, ?_, fun j hj => (C1.facts (jWr_tok (tokAt j hj))).2.2.1, ?_, fun j hj h =>
        job_mine J o r hR hw (.inr (tokAt j hj)) (.inl h), ?_, fun b hb q hq h => (msg_byte J o r hR (.inr
          ⟨b, hH ▸ hb, hq⟩)).1.1 (hloc q h)⟩
    · rw [o.sink]
      exact Z.rdi
    · have h1 : i * 2 ^ x.lt ≤ i * x.chunk := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hsh.pos)
      have h2 := hsh.task_le htl
      rw [Nat.mul_comm x.chunk] at h2
      rw [Z.rsi, o.first, o.logRows, Nat.zero_add, toNat_ofNat_lt (by omega)]
    · rw [Z.rcx, hlen, toNat_ofNat_lt (by omega)]
    · rw [hrdx, hblk]
      exact Z.rows
    · have hnw : NoWrap line.1 (8 * x.chunk) := by
        unfold NoWrap
        omega
      rw [hrdx, hlen]
      exact ⟨hnw, apart_of (by omega) (by omega) fun q hq hs => C1.tok_stk (tok q hq) (hcs q hs)⟩
    · rw [hrdx, hlen]
      exact fun l hl j hj hin => (C1.facts (jWr_tok (tok _ hin))).2.2.2 l hl j hj (BarFix.self _)
    · intro j hj b hb hin
      exact job_mine J o r hR hw (.inr (tokAt j hj)) (.inr ⟨b, hH ▸ hb, hin⟩)
  unfold OwnNext
  have hN : nextPos (msgTramp D x k ka kf P).np (msgTramp D x k ka kf P).ne (fun c i ↦ (P.segs c i).length) c (.own i e) =
      some (.call i 0) := by
    show (if i < c.stop then (if e + 1 < (if i = c.start then 5 else 1) then some (SinkPos.own i (e + 1))
      else some (.call i 0)) else if e + 1 < 1 then some (.own i (e + 1)) else none) = _
    rw [ite_eq_left hi, ite_eq_right he]
  rw [hN]
  have hhead : (γ.tok c.worker).headD (0, 0) = (line.1, 64 * line.2) := by
    rw [ht, show line = (line.1, line.2) from rfl, lineTok_pos (by omega)]
    rfl
  have hent : EntOk (msgTramp D x k ka kf P) c m0 i γ s1.data := by
    refine ⟨Z.rsp.trans ?_, hrdx.trans ?_⟩
    · show _ = ((m0.regs.set64 .rsp (fr m0 0)).set64 .rdx ((γ.tok c.worker).headD (0, 0)).1).get64 .rsp
      rw [get64_set64_ne _ _ (by decide), get64_set64_self]
    · show _ = ((m0.regs.set64 .rsp (fr m0 0)).set64 .rdx ((γ.tok c.worker).headD (0, 0)).1).get64 .rdx
      rw [get64_set64_self, hhead]
  have hfrm : MsgFrm k D x c m0 i s1.data (γ.tok c.worker) s1.data.dmem :=
    { pre := C.pre
      lo := hlo
      hi := hi
      rbx := Z.rbx
      regs := Z.regs
      rsp := Z.rsp
      back := Z.ret
      loop := ⟨line, Z.loop, hrdx⟩ }
  have hpc : s1 = ⟨s1.data, P.sink.entry⟩ := by
    show s1 = (⟨s1.data, P.sink.entry⟩ : MachineState)
    rw [o.sink, ← Z.pc]
  exact ⟨rfl, γ, hgs, fun _ h => h, fun _ h => h.elim, hrest, C1.ghost, C1.glob, fun q hq => hs q fun h =>
    hq (.inl h), s1.data, hpc, hent, hcall, (J.fresh C1.glob.pool).1, fun q hq => o.bad q (.inl ⟨_, hw,
      LocalJob.scratch_stk C.pre.stk (hcs q hq)⟩), hfrm⟩

/-- **A task, from the loop's head to the sink's call.** -/
theorem task_run (J : JobPlace D P) (r : HoSinkRep D P) (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem)
    (hR : poolRep D P (msgTramp D x k ka kf P) Q st.data.dmem γ s) (hlo : c.start ≤ i) (hi : i < c.stop)
    (ht : γ.tok c.worker = lineTok line) (hk : Kept st.data.dmem s1.data.dmem)
    (hs : SameOutside st.data.dmem s1.data.dmem (Wr0 D c m0 γ))
    (H : AtHead k D x c m0 i (γ.tok c.worker) line s1) {e : Nat} (he : ¬ e + 1 < (if i = c.start then 5 else 1)) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ)) (fun s2 =>
      OwnNext D P (msgTramp D x k ka kf P) Bad c m0 i e γ st s (fun _ => False) none s2) s1 := by
  have C1 := C.move hk hs
  refine (src_run C1 ht hi H).bindR fun s2 ⟨b1, b2, S⟩ => ?_
  have C2 := C1.move b1 b2
  refine (layers_run C2 ht hi S).bindR fun s3 ⟨c1, c2, Y⟩ => ?_
  have C3 := C2.move c1 c2
  refine (toRun (sink_run C3 Y ht)).monoR fun s4 ⟨d1, d2, U⟩ => ?_
  exact msg_call J r C hR hlo hi ht (fun q hq => d1 q (c1 q (b1 q (hk q hq)))) (fun q hq =>
    (d2 q hq).trans ((c2 q hq).trans ((b2 q hq).trans (hs q hq)))) U he

/-- **Segment 4**: to the sink's call for the claim's first task. -/
theorem seg4 (J : JobPlace D P) (r : HoSinkRep D P) (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem)
    (hR : poolRep D P (msgTramp D x k ka kf P) Q st.data.dmem γ s)
    (h : At4 k ka kf D x c m0 (γ.tok c.worker) st) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ)) (fun s1 =>
      OwnNext D P (msgTramp D x k ka kf P) Bad c m0 c.start 4 γ st s (fun _ => False) none s1) st := by
  refine (ready_run C h).bindR fun s1 ⟨a1, a2, line, len, ht, R⟩ => ?_
  have C1 := C.move a1 a2
  refine (resize_run C1 ht R).bindR fun s2 ⟨b1, b2, len2, Z⟩ => ?_
  have C2 := C1.move b1 b2
  refine (toRun (loop_run C2 ht Z)).bindR fun s3 ⟨c1, c2, H⟩ => ?_
  exact task_run J r C hR (Nat.le_refl _) C.co.1 ht (fun q hq => c1 q (b1 q (a1 q hq)))
    (fun q hq => (c2 q hq).trans ((b2 q hq).trans (a2 q hq))) H (by rw [ite_eq_left rfl]; decide)

/-- **Segment 0 from the sink's return**: to the sink's call for the next task, or to the closure's return. -/
theorem seg0_back (J : JobPlace D P) (r : HoSinkRep D P) (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem)
    (hR : poolRep D P (msgTramp D x k ka kf P) Q st.data.dmem γ s) (hi : c.start < i) (hi' : i ≤ c.stop)
    (hpc : st.pc = Host.addrOf (k + 227)) (hrsp : rspOf st.data = fr m0 8) (hdf : st.data.df = false)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (i - 1)) (hRg : Regs x (reg st.data))
    (hL : Loop x m0 (cellOf D c) (γ.tok c.worker) line st.data.dmem) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ)) (fun s1 =>
      OwnNext D P (msgTramp D x k ka kf P) Bad c m0 i 0 γ st s (fun _ => False) none s1) st := by
  refine (toRun (back_run C hi hi' hpc hrsp hdf hbx hRg hL)).bindR fun s1 ⟨a1, a2, h⟩ => ?_
  rcases h with ⟨h1, H⟩ | ⟨h1, h2, h3, h4, h5⟩
  · exact task_run J r C hR (Nat.le_of_lt hi) h1 hL.tok a1 a2 H (by rw [ite_eq_right (by omega)]; decide)
  · have C1 := C.move a1 a2
    obtain ⟨len, s1', -⟩ := h5.scr
    refine (toRun (end_run C1 h2 h3 h4 h5.frame_load h5.flag s1')).monoR fun s2 ⟨w1, w2, w3, w4, w5, w6, w7⟩ => ?_
    have hp := C.here (B := fun c m0 _ tk st => MsgFin D c m0 tk st) (e := 0) rfl (fun q hq => w1 q (a1 q hq))
      (fun q hq => (w2 q fun h => hq (jWr_cell h)).trans (a2 q hq)) ⟨w5, w6, w7, w3, line, w4, hL.tok⟩
    refine next_of_post C.at_ C.ghost C.glob C.co C.pre.stk hp fun γ' hB _ _ => ?_
    have hN : nextPos (msgTramp D x k ka kf P).np (msgTramp D x k ka kf P).ne (fun c i ↦ (P.segs c i).length) c
        (.own i 0) = none := by
      show (if i < c.stop then (if 0 + 1 < (if i = c.start then 5 else 1) then some (SinkPos.own i (0 + 1))
        else some (.call i 0)) else if 0 + 1 < 1 then some (.own i (0 + 1)) else none) = _
      rw [ite_eq_right (show ¬ i < c.stop by omega)]
      rfl
    rw [hN]
    exact hB

end

end

#guard_axioms msg_call
#guard_axioms seg4
#guard_axioms seg0_back

end ProverX64V3Clmul.Ntt.DeepMsg
