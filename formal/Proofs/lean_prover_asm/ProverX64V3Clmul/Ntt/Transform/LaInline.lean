module

public import ProverX64V3Clmul.Ntt.Transform.LaPool
public import ProverX64V3Clmul.Ntt.Transform.WpInline
import ProverAsm.Heavy

/-!
# `transform`: the inline call of the first pass on a lane-major message (728 to 452), and the pass as a whole

With one thread, or for a pass of one task, `transform` calls the pass's task closure itself, for every task
(`GatheredRun.lone_lanes`).

- `Call.lane_site`: the closure's site at its entry.
- `Call.InlAt.lone`: from 728 to the closure's return. `Call.InlAt.tail`: to `Call.Tail`, the end of the pass.
- `Call.lanes_pass`: the first pass, from the return of `__tls_get_addr` at 439 to `Call.Tail`, on either path.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.GatheredRun

set_option Elab.async false

@[expose] public section

/-- **The dispatch of one worker** for the pass's claim entered at `e`, `S` bytes of stack for it. -/
abbrev Call.gldisp [Kraken.Labels] (c : Call) (Stp : MachineState → Prop) (S : Nat) (σ : RtState) (e : MachineData) : Disp :=
  loneDisp c.rt S c.sc.tbs c.sc.off c.passJob c.cell σ c.sc.lines e Stp

/-- **After the closure's return** (729), `s` the state at 728 and `e` the closure's entry: what the call keeps, the
record at the entry, and the claim's end. -/
structure Call.LaneRet [Host] (c : Call) (Stp : MachineState → Prop) (it : BitVec 64) (k S : Nat) (ev tb : BitVec 64) (stream : Bool) (σ : RtState)
    (r12 : BitVec 64) (s : DataMem) (e : MachineData) (st : MachineState) : Prop where
  late : c.LateP it σ c.sc.lines e.dmem
  ret : retOf e = Host.addrOf (k + 729)
  rsp : rspOf e = c.fbase
  layers : reg e .r12 = r12
  kept : Kept s e.dmem
  same : SameOutside s e.dmem (InRange c.fbase 8)
  fin : LoneEnd (c.gldisp Stp S σ e) c.T (c.gjob ev tb stream).W ((c.gjob ev tb stream).Q e.dmem) ⟨0, c.passStep / 8, 0⟩ e
    st

end

public section

section
variable [Host] {Stp : MachineState → Prop} {k ka kf kg kr ks kl k0 k1 k2 kt S Sc : Nat} {c : Call} {it ev tb : BitVec 64} {stream : Bool}
  {σ : RtState} {e : MachineData} {g : Nat → BitVec 64}

/-- **The closure's site at its entry**, for the claim of all tasks. -/
theorem Call.lane_site (H : c.PassEnv Stp it k S) (L : c.LateP it σ c.sc.lines e.dmem)
    (hsp : rspOf e = c.fbase) (hN : NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N)
    (hI : (c.gjob ev tb stream).Inv e.dmem) : Site (c.gldisp Stp S σ e) (c.gjob ev tb stream) := by
  have hp := H.pre
  have hS := H.stack
  have hin := H.inl
  have ht := H.tls
  have hs := H.pub
  have hroom := H.room
  have R0 := L.core.loneRoom hp hs hS hsp
  have hB2 : c.fbase.toNat + 632 ≤ 2 ^ 64 := hp.fr_nw
  have hnw : ∀ {o n : Nat}, o + n ≤ 632 → 0 < n → NoWrap (c.fr o) n := fun {o n} hon hn => by
    unfold NoWrap
    show (c.fbase + BitVec.ofNat 64 o).toNat + n ≤ 2 ^ 64
    rw [po_add (by omega)]
    omega
  have hstk : ∀ q, ¬ scratchRet c.m0 c.S q → ¬ LoneStk S e q := fun q hq hx => hq (hp.lone_stk hS hsp hx)
  have win : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → InRegions (c.inRs ev tb) q := fun q hq =>
    ⟨(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)), List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self),
      hq⟩
  obtain ⟨ev', tb', hN', -, -, hIn⟩ := hp.inputs hin
  obtain ⟨rfl, rfl⟩ := ntt_unique hN hN'
  have inp := fun {q : BitVec 64} (hq : InRegions (c.inRs ev tb) q) =>
    L.core.lone_byte (Stp := Stp) (job := c.passJob) hp hs hS hsp (.inl (hstk q (hIn q hq).1)) (hp.input_pool hN hq).1
      (hIn q hq).2.2.1 (not_gone (hIn q hq).2.1 (hIn q hq).2.2.2.2.2.2 (hIn q hq).2.2.2.1) (hIn q hq).2.2.2.1
      (hIn q hq).2.2.2.2.2.2
  have tls : ∀ q, TlsByte q → e.dmem.get? q = c.m0.dmem.get? q := fun q hq => L.same hp (ht.far hq)
  refine ⟨R0.entryOk, runEntry_eq, rfl, hI, hnw (o := 216) (n := 32) (by decide) (by decide),
    hnw (o := 328) (n := 193) (by decide) (by decide), fun q hq => ?_, ⟨fun i hi => ?_, ht.index.2.1,
      ht.index.2.2.of_agree fun i hi => ?_⟩, ht.dtp, hp.passGp_ok, hp.window_nw,
    fun q hq => ⟨Call.gwindow hp hin ht hN hq, ?_⟩, ht.cxa, by show c.rt.budget + 568 ≤ S; omega⟩
  · rcases hq with (hq | ⟨l, hl', hq⟩) | hq
    · rcases greads_cases hp hq with ⟨hq, h88⟩ | hq | hq
      · have hst := hp.fr_stk hq
        exact L.core.lone_byte (Stp := Stp) (job := c.passJob) hp hs hS hsp (.inr (by rw [hsp]; omega))
          (fun hx => (hp.pool_off hx).1 hst) (hp.stk_got hst) (hp.stk_gone hs hst) (fun hx => hs.scr q hx hst)
          (hp.stk_some hst)
      · exact inp hq
      · have hF := ht.far hq
        exact L.core.lone_byte (Stp := Stp) (job := c.passJob) hp hs hS hsp (.inl (hstk q hF.stack)) (ht.pool q hq) (ht.got q hq)
          (not_gone hF.own hF.some hF.scr) hF.scr hF.some
    · have hsym : l ∈ runtimeSyms ∧ l ≠ "__tls_get_addr" := by
        simp only [GJob.gotSyms, List.mem_cons, List.not_mem_nil, or_false] at hl'
        rcases hl' with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp [runtimeSyms], by decide⟩
      exact R0.got_free hsym.1 hsym.2 hq
    · exact inp (win q hq)
  · show (e.dmem.get? _).isSome
    rw [tls _ (ProverAsm.Runtime.inRange_ofLt hi)]
    exact ht.index.1 i hi
  · exact tls _ (LocalJob.inRange_add (k := 8) (n := 16) (by omega) (show 16 ≤ 2 ^ 32 by decide))
  · obtain ⟨h1, -, h3, -⟩ := hIn q (win q hq)
    have hP := (hp.input_pool hN (win q hq)).1
    exact R0.unfixed (hstk q h1) (fun hx => hP (.inl (fixed_reads (c := c) (hx.imp_right .inl)))) h3

/-- **The inline call, from 728 to the closure's return.** -/
theorem Call.InlAt.lone (H : c.PassEnv Stp it k S) (P : NumPlaced ks kl k0 k1 k2 kt)
    (hkg : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code kg)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hnull : ∀ st, ClaimNull (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → Stp st) (hSc : Sc + 624 ≤ c.S)
    {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c728 (c.InlAt Sc it) g s (rtRel c.σ.own)) :
    Eventually (step1 Host.exe) (fun st => Stp st ∨ ∃ ev tb stream σ e,
      c.LaneRet Stp it k S ev tb stream σ (g 83) s.data.dmem e st) s := by
  have hp := H.pre
  have hs := H.pub
  obtain ⟨-, stream, hal, henv⟩ := Call.InlAt.env hp H.itOk H.arg hSc hA
  obtain ⟨ev, tb, hntt, htab, hks, hI⟩ := hp.inputs H.inl
  have hN := hA.p.1
  have hrl := hN.1.plan.2.2.2.2.2.2.2.2.2
  have hS := H.stack
  have hroom := H.room
  have h8 := Call.eight_le_step hrl
  obtain ⟨_, _, -, -, -, -, h0⟩ := hp.topo
  refine (Call.inl_enter H.code hA).bind fun e1 ⟨hpc, hret, hsp, hdi, hsi, hdx, h12, hdf, hk1, hs1⟩ => ?_
  obtain ⟨e, pc⟩ := e1
  change pc = c.passJob.entry at hpc
  subst hpc
  have hD : c.DAt Sc it g e := hN.1.step hp H.itOk (fun _ _ => rfl) (hdf.trans hN.1.df) hk1
    (hs1.mono fun _ hq => .inl (Nat.lt_of_lt_of_le hq (by decide)))
  have hk0 : KeptOff c.σ.own c.m0.dmem e.dmem := fun p h1 h2 => hk1 p (hA.kept.getRt h1 h2)
  obtain ⟨σ, hat, hth, hlive, hown, hPR⟩ := hD.poolReady hp hSc H.offShared hk0
  have L : c.LateP it σ c.sc.lines e.dmem := hD.memAt.lateP hp hSc H.offShared hk0 hat hth hlive
    (fun q hq => (hown q hq).imp_right .inl) hPR.1.2.2.2.1
  have hsame : ∀ q, InRegions (c.inRs ev tb) q → e.dmem.get? q = c.m0.dmem.get? q := fun q hq => by
    obtain ⟨h1, h2, -, -, h5, h6, h7⟩ := hI q hq
    exact hD.memAt.far_same hp hSc h1 h2 h5 h6 h7
  have hR := hD.runInv hp H.itOk H.arg hSc hk0 henv hs1 hntt htab hks hsame
  have hInv : (c.gjob ev tb stream).Inv e.dmem := ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2⟩
  obtain ⟨hst, hal8⟩ := hp.callee_ok (N := S) (by omega) hsp fun q hq =>
    hk0 q (hp.pre.2.2.1.2.2.2.1 q hq) (hp.stk_some hq)
  have hg : (c.gjob ev tb stream).gp.g ≤ 18 := Nat.le_trans (Nat.min_le_right _ _)
    (Nat.le_of_lt_succ (ProverAsm.Commit.X64.Keep.planFit_lt (by decide)))
  have hpre : ClaimPre S c.passJob c.cell (fun _ => True) (fun _ => False) (fun _ _ => True)
      ⟨0, c.passJob.tasks, 0⟩ e :=
    ⟨hdi, by rw [hsi]; rfl, by rw [hdx]; exact hN.2.2.2.2.1, hst, hal8, fun _ _ h => h, hPR.1.2.2.1, trivial, trivial,
      hdf.trans hN.1.df⟩
  refine (lone_lanes (y := c.gjob ev tb stream) P H.lib hkg hkr hka hkf hnull (hp.laneOk hrl (H.msg hrl) ev tb hal) rfl
    (Call.lane_site H L hsp hntt hInv) ⟨by show c.rt.budget + 640 ≤ S; omega, (L.core.loneRoom hp hs hS hsp).got, hg,
      GJob.need_fits hg⟩ hroom (by show 0 < c.passStep / 8; omega) hpre h0 L.core.scratch fun w hw _ q hq =>
        ⟨fun hx => ?_, fun hx => hs.scr q (cell_region hw hq) (hp.callee_stk (by omega) hsp hx).1⟩).mono fun st h =>
    h.imp_right fun h => ⟨ev, tb, stream, σ, e, L, hret, hsp, h12, hk1, hs1, h⟩
  exact (hI q ⟨(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)),
    List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), hx⟩).2.2.2.1 (cell_region hw hq)

/-- **From the closure's return to the end of the pass**, `s` the state at 728. -/
theorem Call.LaneRet.tail {s st : MachineState} (h : c.LaneRet Stp it k S ev tb stream σ (g 83) s.data.dmem e st)
    (H : c.PassEnv Stp it k S)
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c728 (c.InlAt Sc it) g s (rtRel c.σ.own)) :
    Eventually (step1 Host.exe) (c.Tail k it c.a.start 3) st := by
  have hp := H.pre
  have hS := H.stack
  have L := h.late
  have F := h.fin
  have hW : ∀ q, (c.gjob ev tb stream).W ⟨0, c.passStep / 8, 0⟩ q →
      InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q := fun q hq => hq.win
  have hrl := hA.p.1.1.plan.2.2.2.2.2.2.2.2.2
  -- the ghost `30` is the thread's block
  obtain ⟨-, f30, hrs⟩ := block_free
  have hA1 : At2 k c.m0 fsz c.Out (fun _ _ => False) c728 (c.InlAt Sc it)
      (setG g 30 (it - addrOf inTaskDtpoffLabel)) s (rtRel c.σ.own) :=
    hA.update (by decide) hrs f30 (fun _ => Iff.rfl) ⟨hA.p.1.block _, hA.p.2⟩
  have hN := hA1.p.1
  have own : ∀ q, InRegions c.regs q ∨ q = it → ¬ c.σ.own q := by
    rintro q (hq | rfl)
    · exact (hp.regs_off H.arg H.pool hq).1
    · exact H.itOk.2.1
  obtain ⟨σ', ls', L'⟩ := L.lone hp H.inl hS h.rsp F rfl hW fun _ _ hq => hq.1
  obtain ⟨bs, _, _, hQ, -, -, -, hkept⟩ := id F.run
  have rows : c.RowsAt (c.a.start + c.passG) st.data.dmem := by
    refine Call.rows_of_bytes hp fun b hb => ?_
    have ht : (c.gjob ev tb stream).task b < c.passStep / 8 := Call.gjob_task hrl b
    exact (hQ.2 _ ⟨b, hb, rfl, Nat.zero_le _, ht⟩).trans (Call.gjob_byte hp hb (Nat.zero_le _) ht)
  refine (ret_729 H.code (F.pc.trans h.ret)).mono fun st' ⟨p1, p2, p3, p4, hm⟩ => ?_
  have hk' : Kept st.data.dmem st'.data.dmem := fun q hq => by rw [hm q]; exact hq
  refine ⟨⟨setG g 30 (it - addrOf inTaskDtpoffLabel), ?_⟩, σ', ls',
    L'.write hp H.itOk H.inl H.pub H.caller H.callerPool hk' fun q _ => hm q, rows.keep fun b _ => hm _⟩
  have hA' : At2 k c.m0 fsz c.Out (fun _ _ => False) (pCut 728 729 regs728) (c.InlAt Sc it)
      (setG g 30 (it - addrOf inTaskDtpoffLabel)) s (rtRel c.σ.own) := by
    rw [← c728_cut]
    exact hA1
  refine Call.at452_of hp hA' (fun _ hq => .inl hq) (hN.1.wAt hp hA1 setG_eq) hN.2.1 p1 ?_ ?_ (p4.trans F.df)
    (fun q hn hx => hk' q (hkept q (fun hx => hn (L.core.gone_of (fun _ h => h) hx)) (h.kept q hx)))
    (fun q hq => hp.regs_gone H.itOk H.inl H.pub H.caller (own q hq) hq) fun q hq hw => ?_
  · rw [p2, F.rsp, h.rsp]
  · rw [p3, setG_ne (by decide)]
    exact (F.regs .r12 rfl).trans h.layers
  · have h8 : ¬ InRange c.fbase 8 q := fun hx => hw (passSite_ok.slotWr hx)
    exact (hm q).trans ((L.lone_regs H h.rsp F rfl hW hq h8).trans (h.same q h8))

/-- **The first pass on the inline path, from 728 to its end** (452), for a lane-major message. -/
theorem Call.InlAt.tail (H : c.PassEnv Stp it k S) (hSc : Sc + 624 ≤ c.S) {s : MachineState}
    (hA : c.Lands k c728 (c.InlAt Sc it) s) :
    Eventually (step1 Host.exe) (fun st => Stp st ∨ c.Tail k it c.a.start 3 st) s := by
  obtain ⟨g, hA⟩ := hA
  obtain ⟨kg, hkg⟩ := H.run
  obtain ⟨kr, hkr⟩ := H.register
  obtain ⟨ka, hka⟩ := H.alloc
  obtain ⟨kf, hkf, hnull⟩ := H.finish
  obtain ⟨_, _, _, _, _, _, P⟩ := H.num
  refine (Call.InlAt.lone H P hkg hkr hka hkf hnull hSc hA).bind fun st h => ?_
  rcases h with h | ⟨ev, tb, stream, σ, e, h⟩
  · exact .done _ (.inl h)
  · exact (h.tail H hA).mono fun _ h => .inr h

/-- **The first pass, for a lane-major message**, from the return of `__tls_get_addr` (439) to its end (452). -/
theorem Call.lanes_pass (H : c.PassEnv Stp it k S) (hSc : Sc + 624 ≤ c.S) {tb : BitVec 64}
    (he : it = tb + addrOf inTaskDtpoffLabel) {s0 s : MachineState}
    (hA : c.AfterTls k Sc tb s0 s) (hb : WordAt s.data.dmem it 1 0) :
    Eventually (step1 Host.exe) (fun st => Stp st ∨ c.Tail k it c.a.start 3 st) s := by
  refine (Call.to_dispatch H.pre H.code H.itOk H.arg hSc he hA hb).bind fun s1 h1 => ?_
  rcases h1 with h1 | ⟨g, h1⟩
  · exact Call.InlAt.tail H hSc h1
  · obtain ⟨kg, hkg⟩ := H.run
    obtain ⟨kr, hkr⟩ := H.register
    obtain ⟨ka, hka⟩ := H.alloc
    obtain ⟨kf, hkf, hnull⟩ := H.finish
    obtain ⟨_, _, _, _, _, _, P⟩ := H.num
    exact Call.PoolAt.tail P H.code hkg hkr hka hkf H.ok hnull H.pre H.itOk H.arg hSc H.offShared H.pub H.inl H.tls H.caller
      H.callerPool H.pool H.room H.drain (H.msg h1.p.1.1.plan.2.2.2.2.2.2.2.2.2) h1

end

end

#guard_axioms Call.lane_site
#guard_axioms Call.InlAt.tail
#guard_axioms Call.lanes_pass

end ProverX64V3Clmul.Ntt.Transform
