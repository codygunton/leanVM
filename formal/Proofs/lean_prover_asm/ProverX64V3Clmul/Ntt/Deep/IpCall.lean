module

public import ProverX64V3Clmul.Ntt.Deep.IpLayers
public import ProverX64V3Clmul.Ntt.Deep.IpSeg3
public import ProverX64V3Clmul.Ntt.Deep.IpPlace
import ProverAsm.Heavy

/-!
# `DeepPass::in_place`'s closure on the pool, segment 4: from the lines ready to the sink's call

- `ip_call`: at the sink's entry the machine is at the call's position (`OwnNext`): the sink's contract holds of the
  arguments, and the rows are in the worker's own block.
- `seg4`: the resize, `run_layers` and the call.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.HandOver (HoSinkRep)
open ProverX64V3Clmul.Ntt.GatheredRun (toRun apart_of lineTok_pos lines_words live_apart)

set_option Elab.async false

public section

section
variable [Host] {Loc : Type} {D : Disp} {x : IpArgs} {k ka kf kr N0 : Nat} {P : SinkParts Loc} {Bad : BitVec 64 → Prop}
  {Q : DataMem × (Claim → Loc) → Prop} {c : Claim} {m0 : MachineData} {γ : Ghost} {d d' : DataMem}
  {st s1 : MachineState} {i : Nat} {line : BitVec 64 × Nat} {len : Nat} {s : DataMem × (Claim → Loc)}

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

omit [Host] in
/-- **The rows' block**: the lines are in the worker's hands, and they hold the task. -/
theorem Cx.rows_tok (ht : γ.tok c.worker = lineTok line) (hen : x.chunk ≤ 8 * len) (hle : len ≤ line.2)
    {q : BitVec 64} (hq : InRange line.1 (8 * x.chunk) q) : InWords (γ.tok c.worker) q := lines_words ht (by
  have : (q - line.1).toNat < 8 * x.chunk := hq
  show (q - line.1).toNat < 64 * line.2
  omega)

/-- **At the sink's entry.** -/
theorem ip_call (J : JobPlace D P) (r : HoSinkRep D P) (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem)
    (hR : poolRep D P (ipTramp D x k ka kf P) Q st.data.dmem γ s) (hlo : c.start ≤ i) (hi : i < c.stop)
    (ht : γ.tok c.worker = lineTok line) (hk : Kept st.data.dmem s1.data.dmem)
    (hs : SameOutside st.data.dmem s1.data.dmem (Wr0 D c m0 γ)) (Z : Sunk k D x c m0 i line len s1) :
    OwnNext D P (ipTramp D x k ka kf P) Bad c m0 i 4 γ st s (fun _ => False) none s1 := by
  have o := C.at_
  have E := o.entryOk
  have hw := C.co.2.2
  have C1 := C.move hk hs
  obtain ⟨hgs, hrest⟩ := C.own_step hk hs
  have h0 := C.pre.stack
  have h1 := h0.1
  have h2 := h0.2.1
  have hsh := o.shape
  have hfit := hsh.fits
  have hcp := hsh.chunk_pos
  have hroom := o.roomSink
  have hle : len ≤ line.2 := Z.scr.2.2.2.1.2
  have hen := Z.enough
  have htl := C.task_lt hi
  -- the block
  have hblk : P.blk (P.first + i * 2 ^ P.k) = ipBlk x D.mem i := o.blk i (by rw [o.tasks]; exact htl)
  have hlen : (P.blk (P.first + i * 2 ^ P.k)).length = x.chunk := by
    rw [hblk, ipBlk, length_deepRows, ← x.chunk_eq]
  have hrdx : reg s1.data .rdx = line.1 := Z.rdx
  have tok : ∀ q, InRange line.1 (8 * x.chunk) q → InWords (γ.tok c.worker) q := fun q => Cx.rows_tok ht hen hle
  have tokAt : ∀ j < 8 * (P.blk (P.first + i * 2 ^ P.k)).length,
      InWords (γ.tok c.worker) (off (reg s1.data .rdx) j) := fun j hj => by
    rw [hlen] at hj
    rw [hrdx]
    exact tok _ (ProverAsm.Runtime.inRange_ofLt hj)
  -- the job's bytes
  have hjm : ∀ q, JobByte P.J P.H st.data.dmem q → ¬ Wr0 D c m0 γ q := fun q hq h => by
    rcases wr_own h with h | h
    · exact (ip_byte J o r hR hq).1.1 (C.loc h)
    · exact job_mine J o r hR hw h hq
  have hH : P.H s1.data.dmem = P.H st.data.dmem := (jobByte_same r.reads fun q hq => hs q (hjm q hq)).1
  -- the callee's stack
  have hsp : rspOf s1.data = rspOf m0 - BitVec.ofNat 64 160 := Z.rsp.trans (fr_zero m0)
  have hcs : ∀ q, scratchRet s1.data P.S q → scratchRet m0 D.S q := fun q hq => callee_stk h1 h2 hsp hroom hq
  have hloc : ∀ q, scratchRet s1.data P.S q → D.Local q := fun q hq => C.loc (hcs q hq)
  have e160 := dn_toNat h0 (j := 160) (by omega)
  have hcall : SinkCallAt D.rt P.S P.sink P.J P.H γ.rt (P.first + i * 2 ^ P.k) (P.blk (P.first + i * 2 ^ P.k))
      s1.data := by
    refine ⟨⟨⟨by rw [hsp, e160]; omega, by rw [hsp, e160]; omega, fun j hj => C1.stk_map (hcs _
        (ProverAsm.Runtime.inRange_ofLt hj))⟩, C1.ghost.1.1, C1.ghost.1.2.1, fun q hq => (C1.facts (jWr_stk
          (hcs q hq))).2.2.1, C1.ghost.1.2.2, fun l hl j hj hq => (C1.facts (jWr_stk (hcs _ hq))).2.2.2 l hl j hj
            (BarFix.self _)⟩,
      ?_, ?_, ?_, ?_, Z.df, by rw [hsp, e160]; have := C.pre.align; omega, fun q hq hj =>
        (ip_byte J o r hR (.inl hj)).1.1 (hloc q hq), fun q hj => ⟨(ip_byte J o r hR (.inl hj)).1.2.2.1, o.got q hj⟩,
      fun b hb => (hR.2.1 b (hH ▸ hb)).1, ?_, fun j hj => (C1.facts (jWr_tok (tokAt j hj))).2.2.1, ?_, fun j hj h =>
        job_mine J o r hR hw (.inr (tokAt j hj)) (.inl h), ?_, fun b hb q hq h => (ip_byte J o r hR (.inr
          ⟨b, hH ▸ hb, hq⟩)).1.1 (hloc q h)⟩
    · rw [o.sink]
      exact Z.rdi
    · have hd := hsh.dom
      have e1 := hsh.first_eq i
      have e2 : x.tasks * 2 ^ x.lt = x.held := Nat.div_mul_cancel hsh.held
      have e3 : i * 2 ^ x.lt ≤ x.tasks * 2 ^ x.lt := Nat.mul_le_mul_right _ (Nat.le_of_lt htl)
      have e4 : 2 ^ x.p.logD ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) hsh.dim
      rw [Z.rsi, o.first, o.logRows, toNat_ofNat_lt (by omega)]
    · rw [Z.rcx, hlen, toNat_ofNat_lt (by omega)]
    · rw [hrdx, hblk]
      exact Z.rows
    · have hnw : NoWrap line.1 (8 * x.chunk) := by
        have : line.1.toNat + 64 * line.2 ≤ 2 ^ 64 := Z.scr.2.2.2.2.2.2.1
        unfold NoWrap
        omega
      rw [hrdx, hlen]
      exact ⟨hnw, apart_of (by omega) (by omega) fun q hq hs => C1.tok_stk (tok q hq) (hcs q hs)⟩
    · rw [hrdx, hlen]
      exact fun l hl j hj hin => (C1.facts (jWr_tok (tok _ hin))).2.2.2 l hl j hj (BarFix.self _)
    · intro j hj b hb hin
      exact job_mine J o r hR hw (.inr (tokAt j hj)) (.inr ⟨b, hH ▸ hb, hin⟩)
  unfold OwnNext
  have hN : nextPos (ipTramp D x k ka kf P).np (ipTramp D x k ka kf P).ne (fun c i ↦ (P.segs c i).length) c (.own i 4) =
      some (.call i 0) := by
    show (if i < c.stop then (if 4 + 1 < 5 then some (SinkPos.own i (4 + 1)) else some (.call i 0))
      else if 4 + 1 < 1 then some (.own i (4 + 1)) else none) = _
    rw [ite_eq_left hi]
    rfl
  rw [hN]
  have hhead : (γ.tok c.worker).headD (0, 0) = (line.1, 64 * line.2) := by
    rw [ht, show line = (line.1, line.2) from rfl, lineTok_pos (by omega)]
    rfl
  have hent : EntOk (ipTramp D x k ka kf P) c m0 i γ s1.data := by
    refine ⟨Z.rsp.trans ?_, hrdx.trans ?_⟩
    · show _ = ((m0.regs.set64 .rsp (fr m0 0)).set64 .rdx ((γ.tok c.worker).headD (0, 0)).1).get64 .rsp
      rw [get64_set64_ne _ _ (by decide), get64_set64_self]
    · show _ = ((m0.regs.set64 .rsp (fr m0 0)).set64 .rdx ((γ.tok c.worker).headD (0, 0)).1).get64 .rdx
      rw [get64_set64_self, hhead]
  have hfrm : IpFrm k D x c m0 i s1.data (γ.tok c.worker) s1.data.dmem :=
    { pre := C.pre
      lo := hlo
      hi := hi
      r15 := Z.r15
      rsp := Z.rsp
      back := Z.ret
      frame := Z.frame.sub fun _ hw => capW_sub (headW_sub hw)
      scr := ⟨line, len, Z.scr, ht, hen, hrdx⟩ }
  have hpc : s1 = ⟨s1.data, P.sink.entry⟩ := by
    show s1 = (⟨s1.data, P.sink.entry⟩ : MachineState)
    rw [o.sink, ← Z.pc]
  exact ⟨rfl, γ, hgs, fun _ h => h, fun _ h => h.elim, hrest, C1.ghost, C1.glob, fun q hq => hs q fun h =>
    hq (.inl h), s1.data, hpc, hent, hcall, (J.fresh C1.glob.pool).1, fun q hq => o.bad q (.inl ⟨_, hw,
      LocalJob.scratch_stk C.pre.stk (hcs q hq)⟩), hfrm⟩

/-- **Segment 4.** -/
theorem seg4 (J : JobPlace D P) (r : HoSinkRep D P) (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem)
    (hR : poolRep D P (ipTramp D x k ka kf P) Q st.data.dmem γ s) (hlo : c.start ≤ i) (hi : i < c.stop)
    (h : At4 k ka kf D x c m0 i (γ.tok c.worker) st) :
    Eventually (RunStepIn Host.exe D.rt (Rd0 D x c m0 γ) (Wr0 D c m0 γ)) (fun s1 => D.stop s1 ∨
      OwnNext D P (ipTramp D x k ka kf P) Bad c m0 i 4 γ st s (fun _ => False) none s1) st := by
  refine (ready_run C h).bindR fun s1 ⟨a1, a2, line, len, ht, R⟩ => ?_
  have C1 := C.move a1 a2
  refine (resize_run C1 ht R).bindR fun s2 ⟨b1, b2, len2, Z⟩ => ?_
  have C2 := C1.move b1 b2
  refine (layers_run C2 ht Z hi).bindR fun s3 h3 => ?_
  rcases h3 with h3 | ⟨c1, c2, Y⟩
  · exact .done _ (.inl h3)
  have C3 := C2.move c1 c2
  refine (toRun (sink_run C3 Y ht)).monoR fun s4 ⟨d1, d2, U⟩ => .inr ?_
  exact ip_call J r C hR hlo hi ht (fun q hq => d1 q (c1 q (b1 q (a1 q hq)))) (fun q hq =>
    (d2 q hq).trans ((c2 q hq).trans ((b2 q hq).trans (a2 q hq)))) U

end

end

#guard_axioms ip_call
#guard_axioms seg4

end ProverX64V3Clmul.Ntt.Deep
