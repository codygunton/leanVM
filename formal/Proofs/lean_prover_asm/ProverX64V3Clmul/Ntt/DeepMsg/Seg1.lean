module

public import ProverX64V3Clmul.Ntt.DeepMsg.Seg0
public import ProverX64V3Clmul.Runtime.RegisterCall
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `DeepPass::with_message`'s closure on the pool, segment 1: to the borrow or to `register`

- `tls_run`: from `__tls_get_addr`'s return to the borrow (42), or to the call of `register` (`Found`). A cell in use and a destroyed one have no run.
- `seg1`: the segment. `register` ends in a tail call into the C library, whose return is boundary 2.
-/

namespace ProverX64V3Clmul.Ntt.DeepMsg

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.GatheredRun (regsOk toRun)
open ProverX64V3Clmul.Ntt.Deep (wenv wenv_wf1 regs_get slots_leaf ofInt_zero cellV regL slotsOk)

set_option Elab.async false

@[expose] public section

/-- **The cell found**, from `__tls_get_addr`'s return in the memory `d`: at the borrow, or at the call of `register`. -/
structure Found [Host] (k : Nat) (D : Disp) (x : MsgArgs) (c : Claim) (m0 : MachineData) (d : DataMem)
    (st : MachineState) : Prop where
  kept : Kept d st.data.dmem
  same : SameOutside d st.data.dmem (InRange (fr m0 0) 248)
  df : st.data.df = false
  rbx : reg st.data .rbx = BitVec.ofNat 64 c.start
  r14 : reg st.data .r14 = cellOf D c
  regs : Regs x (reg st.data)
  frame : Frame (proW x m0) m0 st.data.dmem
  place : (st.pc = Host.addrOf (k + 42) ∧ rspOf st.data = fr m0 8) ∨
    (st.pc = Kraken.label! regL ∧ retOf st.data = Host.addrOf (k + 355) ∧ rspOf st.data = fr m0 0)

end

public section

section
variable [Host] {Loc : Type} {D : Disp} {x : MsgArgs} {k ka kf kr N0 : Nat} {P : SinkParts Loc} {Bad : BitVec 64 → Prop}
  {c : Claim} {m0 : MachineData} {γ : Ghost} {st : MachineState}

/-- The code's address of the cell. -/
theorem Cx.cell_eq {d : DataMem} (C : Cx D x k ka kf kr N0 P Bad c m0 γ d) :
    D.tbs c.worker + addrOf scratchDtpoffLabel = cellOf D c := by
  have hd : BitVec.ofNat 64 D.off = addrOf scratchDtpoffLabel := C.at_.dtp
  rw [← hd]
  exact rfl

/-- **From `__tls_get_addr`'s return to the borrow, or to `register`.** -/
theorem tls_run (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (hpc : st.pc = Host.addrOf (k + 36))
    (hrsp : rspOf st.data = fr m0 8) (hdf : st.data.df = false) (hax : reg st.data .rax = D.tbs c.worker)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 c.start) (hR : Regs x (reg st.data))
    (hF : Frame (proW x m0) m0 st.data.dmem) {line : BitVec 64 × Nat}
    (hline : ScratchAt st.data.dmem (cellOf D c) line) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (Found k D x c m0 st.data.dmem) st := by
  obtain ⟨E, hE⟩ : ∃ E, E = wenv st.data [(fr m0 0, 248), (cellOf D c, scratchCellBytes)] [1] (fun _ => 0)
    (Host.addrOf (k + 355)).toBitVec := ⟨_, rfl⟩
  have hwf : E.WFRo := by
    rw [hE]
    refine wenv_wf1 (fun p hp => ?_) (fun r h1 h2 => ?_) fun p hp => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact C.frame_reg
      · exact ⟨C.cell_map, C.cell_nw⟩
    · simp only [List.length_cons, List.length_nil] at h2
      rw [List.mem_singleton]
      omega
    · rw [List.mem_singleton] at hp
      subst hp
      exact C.frame_apart (show 0 < scratchCellBytes by decide) fun q => C.cell_stk
  have hr : ∀ r, E.regs r = reg st.data r := fun r => by rw [hE]; rfl
  have hc : cellV.eval E = cellOf D c := by
    show BinOp.apply .add .W64 (E.regs .rax) (addrOf scratchDtpoffLabel) = _
    rw [ProverX64V3Clmul.Trace.add_apply, hr, hax, C.cell_eq]
  have hc32 : cell32V.eval E = cellOf D c + BitVec.ofInt 64 32 := by
    show BinOp.apply .add .W64 (E.regs .rax)
      (BinOp.apply .add .W64 (addrOf scratchDtpoffLabel) (BitVec.ofNat 64 32)) = _
    rw [ProverX64V3Clmul.Trace.add_apply, ProverX64V3Clmul.Trace.add_apply, ← BitVec.add_assoc, hr, hax, C.cell_eq]
    rfl
  have hm : Match E sT st.data := by
    subst hE
    exact match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨hrsp.trans (fr_add m0 0 8).symm, trivial⟩ trivial trivial
      ⟨hc.trans (ofInt_zero _), hc32, trivial⟩
  have hb0 : E.regions[0]? = some (fr m0 0, 248) := by rw [hE]; rfl
  have hE0 : E.mem0 = st.data.dmem := by rw [hE]; rfl
  have lb : E.load 1 0 8 = BitVec.ofNat 64 0 := by
    rw [hE]
    refine ProverX64V3Clmul.Trace.eval_load ?_
    show WordAt st.data.dmem (cellOf D c + BitVec.ofNat 64 0) 8 0
    rw [BitVec.add_zero]
    exact hline.1
  obtain ⟨b, hb, hb01⟩ := hline.2.2.2.2.1
  have ls : E.load 1 32 1 = BitVec.ofNat 64 b := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load hb
  -- what both leaves keep
  have fin : ∀ {S : SState} {s : MachineState} {rs : List (Reg64 × Sym)}, Match E S s.data →
      slotsOk 248 0 [] S = true → regsOk rs S = true → (∀ w ∈ [(Reg64.r14, cellV), (.rbx, .reg .rbx), (.rbp, .reg .rbp),
        (.r13, .reg .r13)], w ∈ rs) → ((s.pc = Host.addrOf (k + 42) ∧ rspOf s.data = fr m0 8) ∨
        (s.pc = Kraken.label! regL ∧ retOf s.data = Host.addrOf (k + 355) ∧ rspOf s.data = fr m0 0)) →
      Found k D x c m0 st.data.dmem s := fun {S s rs} hm' ok hrs hsub hpl => by
    obtain ⟨h1, h2, -, h4⟩ := slots_leaf hm' hwf hb0 ok
    rw [hE0] at h1 h2 h4
    have g : ∀ {r v}, (r, v) ∈ [(Reg64.r14, cellV), (.rbx, .reg .rbx), (.rbp, .reg .rbp), (.r13, .reg .r13)] →
        reg s.data r = v.eval E := fun h => regs_get hm' hrs (hsub _ h)
    refine ⟨h1, h2, hm'.df.trans (by rw [hE]; exact hdf), ((g (v := .reg .rbx) (by simp)).trans (hr _)).trans hbx,
      (g (v := cellV) (by simp)).trans hc, ⟨((g (v := .reg .rbp) (by simp)).trans (hr _)).trans hR.rbp,
        ((g (v := .reg .r13) (by simp)).trans (hr _)).trans hR.r13⟩,
      hF.move (fun w hw => proW_at hw) fun o h16 ho => ?_, hpl⟩
    have h := h4 o ho (by omega) fun w hw => absurd hw List.not_mem_nil
    rwa [fr_add, Nat.zero_add] at h
  have hsp8 : fr m0 0 + BitVec.ofNat 64 8 = fr m0 8 := fr_add m0 0 8
  have hp0 : ∀ {S : SState} {s : MachineState} {rs : List (Reg64 × Sym)} {o : Nat}, Match E S s.data →
      regsOk ((.rsp, .ptr 0 o) :: rs) S = true → rspOf s.data = fr m0 o := fun {S s rs o} hm' hrs => by
    refine (regs_get hm' hrs List.mem_cons_self).trans ?_
    rw [hE]
    show fr m0 0 + BitVec.ofInt 64 o = _
    rw [BitVec.ofInt_natCast, fr_add, Nat.zero_add]
  obtain ⟨⟨o1, r1⟩, o2, r2⟩ := wT_ok
  subst hE
  refine go C.at_.code wT_run hwf ⟨trivial, rfl, trivial, trivial, trivial⟩ (fun p hp q hq => ?_)
    (fun r p hp hr q hq => ?_) hpc hm ⟨?_, ?_, ?_, ?_, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact rd_wr (jWr_stk (C.frame_stk hq))
    · exact rd_wr (jWr_cell hq)
  · rcases r with _ | _ | r
    · cases hp
      exact jWr_stk (C.frame_stk hq)
    · exact absurd (List.mem_singleton_self 1) hr
    · simp at hp
  · -- the destroyed state: the byte is neither 0 nor 1
    rintro s ⟨-, ⟨h1, h2, -⟩, -⟩
    exfalso
    simp only [cDeadM, cFirstM, stateM, SBool.eval, Sym.eval] at h1 h2
    rw [ls] at h1 h2
    rcases hb01 with rfl | rfl
    · exact absurd h2 (by decide)
    · exact absurd h1 (by decide)
  · rintro s ⟨hm', -, hpc'⟩
    exact .done _ (fin hm' o1 r1 (fun w hw => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      (.inr ⟨hpc'.1, hpc'.2, hp0 (o := 0) hm' r1⟩))
  · -- the cell in use
    rintro s ⟨-, ⟨h1, -⟩, -⟩
    exfalso
    simp only [cBusyM, SBool.eval, Sym.eval] at h1
    rw [lb] at h1
    exact absurd h1 (by decide)
  · rintro s ⟨hm', -, hpc'⟩
    exact .done _ (fin hm' o2 r2 (fun w hw => List.mem_cons_of_mem _ hw) (.inl ⟨hpc', hp0 (o := 8) hm' r2⟩))

/-- **Segment 1**: the borrow, or `register`'s tail call into the C library. -/
theorem seg1 (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (hdf : st.data.df = false)
    (h : At1 k D x c m0 (γ.tok c.worker) st) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ))
      (fun s => Post0 D (MsgBd k ka kf D x c.start) c m0 1 γ st (fun _ => False) s ∨
        QuietIn (D.rt.at γ.rt) (D.tbs c.worker) (Rd0 D x c m0 γ) (Wr0 D c m0 γ) s
          (Post0 D (MsgBd k ka kf D x c.start) c m0 1 γ st fun _ => False)) st := by
  obtain ⟨⟨line, hline, htok⟩, hsp, hbx, hR, hpc, hax, hF⟩ := h
  refine (toRun (tls_run C hpc hsp hdf hax hbx hR hF hline)).bindR fun s T => ?_
  have hO := C.at_.entryOk
  have hroom := C.at_.roomRt
  have h0 := C.pre.stack
  have hsame : SameOutside st.data.dmem s.data.dmem (scratchRet m0 D.S) := T.same.mono fun q hq => C.frame_stk hq
  rcases T.place with ⟨hpc, hsp⟩ | ⟨hpc, hret, hsp⟩
  · -- the borrow
    refine .done _ (.inl (C.here rfl T.kept (hsame.mono fun q hq => jWr_stk hq) ⟨C.pre, Nat.le_refl _, T.df, rfl,
      ⟨line, LocalJob.scratchAt_congr hline (fun q hq => hsame q (C.cell_stk hq)) fun j hj =>
        T.kept _ (hline.2.2.2.2.2.2.2.1 j hj), htok⟩, hsp, .inr hpc, T.rbx, T.r14, T.regs, T.frame⟩))
  · -- `register`
    have hrsp0 : rspOf s.data = rspOf m0 - BitVec.ofNat 64 240 := hsp.trans (fr_zero m0)
    have hq1 : QuietCall D m0 γ st.data.dmem (D.rt.budget + 56) s.data :=
      QuietCall.of hO C.co C.pre.stk h0 C.ghost C.solid T.kept hsame T.df (j := 240) hrsp0 (by omega)
    have hpre : ProverX64V3Clmul.Runtime.Register.RegisterPre D.rt D.rt.budget γ.rt s.data :=
      ⟨hq1.pre, .of_sub C.pre.align hrsp0 (by decide) hq1.df, (RtPre.gotAt hq1.pre
        (List.singleton_sublist.mpr (show "__cxa_thread_atexit_impl" ∈ runtimeSyms by decide)) (areas := [])
        fun _ h => absurd h List.not_mem_nil).1, C.at_.cxa⟩
    have hrun := ProverX64V3Clmul.Runtime.Register.register_call C.at_.register hpre
      (Rd := Rd0 D x c m0 γ) (Wr := Wr0 D c m0 γ)
      (fun q hq => ⟨rd_wr (jWr_stk (hq1.sub q hq)), jWr_stk (hq1.sub q hq)⟩)
      fun j hj => .inl (.inr ⟨_, by simp [ProverX64V3Clmul.Ntt.GatheredRun.GJob.gotSyms],
        ProverAsm.Runtime.inRange_ofLt hj⟩)
    have es : (⟨s.data, Kraken.label! ProverX64V3Clmul.Runtime.Register.entryLabel⟩ : MachineState) = s := by
      show _ = (⟨s.data, s.pc⟩ : MachineState)
      rw [hpc]
      rfl
    rw [es] at hrun
    refine (toRun hrun).monoR fun s2 hC => .inr ?_
    have hsp2 : rspOf s2.data = fr m0 0 := hC.rsp.trans hsp
    have h56 : ∀ q, InRange (rspOf s.data - 56#64) 56 q → scratchRet s.data 56 q := fun q hq => BarFix.toRet hq
    have hs2 : SameOutside st.data.dmem s2.data.dmem (scratchRet m0 D.S) := fun q hq => by
      refine (hC.same q fun h' => hq ?_).trans (hsame q hq)
      exact scratchRet_down h0 hrsp0 (by omega) (h56 q h')
    have hq2 : QuietCall D m0 γ st.data.dmem D.rt.budget s2.data :=
      QuietCall.of hO C.co C.pre.stk h0 C.ghost C.solid (fun q hq => hC.saved.2 q (T.kept q hq)) hs2 hC.df (j := 240)
        (hsp2.trans (fr_zero m0)) (by omega)
    refine hq2.cxaIn trivial (fun h => h) (Nat.succ_ne_zero 1) (Nat.le_refl _)
      (.of_sub C.pre.align (hsp2.trans (fr_zero m0)) (by decide) hC.df) hC.pc hC.dso fun σ' st' hp hl h1 h2 h3 => ?_
    -- the frame is above `register`'s 56 bytes, and the C library's
    have hab : ∀ o, o < 248 → st'.data.dmem.get? (fr m0 o) = s.data.dmem.get? (fr m0 o) := fun o ho =>
      (hq2.stack hO C.solid hp (C.fr_stk ho) (fr_above h0 (hsp2.trans (fr_zero m0)) (Nat.le_refl _) (by omega)
        ho)).trans (hC.same _ (fr_above h0 hrsp0 (Nat.le_refl _) (by omega) ho))
    have hreg : ∀ g, calleeSaved g = true → reg st'.data g = reg s.data g := fun g hg' =>
      (hp.1.1 g hg').trans (hC.saved.1 g hg')
    obtain ⟨-, hline'⟩ := hq2.line hO C.co C.solid hp hl hline htok
    refine ⟨C.pre, Nat.le_refl _, h3, rfl, ⟨line, hline', htok⟩, ?_, .inl (h1.trans (hC.ret.trans hret)),
      (hreg .rbx rfl).trans T.rbx, (hreg .r14 rfl).trans T.r14,
      ⟨(hreg .rbp rfl).trans T.regs.rbp, (hreg .r13 rfl).trans T.regs.r13⟩,
      T.frame.move (fun w hw => proW_at hw) fun o _ ho => hab o ho⟩
    rw [h2, hsp2]
    exact fr_add m0 0 8

end

end

#guard_axioms tls_run
#guard_axioms seg1

end ProverX64V3Clmul.Ntt.DeepMsg
