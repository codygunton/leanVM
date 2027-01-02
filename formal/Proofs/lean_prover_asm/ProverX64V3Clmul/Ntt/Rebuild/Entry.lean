module

public import ProverX64V3Clmul.Ntt.Rebuild.Kit
public import ProverX64V3Clmul.Ntt.Deep.IpSeg1
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `Rebuild::run`'s closure: the first two segments

- `entry_seg`: from the claim's entry to the call of `__tls_get_addr`, whose return is boundary 1.
- `tls_seg`: from that return to the borrow, or to the call of `__cxa_thread_atexit_impl` in `register`, for a worker's
  first use of its `SCRATCH`.
-/

namespace ProverX64V3Clmul.Ntt.Rebuild

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverX64V3Clmul.Ntt.GatheredRun (regsOk toRun reserveSym keep_byte scratchF_congr lines_words reserve_at Bare
  lineTok_pos lineTok_zero live_apart wf3 apart_of)
open ProverX64V3Clmul.Ntt.Deep
open ProverX64V3Clmul.Ntt.RunClosure02 (code)

set_option Elab.async false

@[expose] public section

/-- **At the call of `__tls_get_addr`**, from the entry in the memory `d`. -/
structure Entered [Host] (k : Nat) (D : Disp) (x : RbArgs) (m0 : MachineData) (d : DataMem) (st : MachineState) :
    Prop where
  pc : st.pc = Kraken.label! "__tls_get_addr@PLT"
  ret : retOf st.data = Host.addrOf (k + 28)
  rsp : rspOf st.data = fr m0 0
  rdi : reg st.data .rdi = addrOf scratchTlsIndexLabel
  rbp : reg st.data .rbp = BitVec.ofNat 64 x.rows
  df : st.data.df = false
  kept : Kept d st.data.dmem
  same : SameOutside d st.data.dmem (scratchRet m0 D.S)
  frame : Frame (headW x m0) m0 st.data.dmem

/-- **At the borrow, or at the call of `register`**, from `__tls_get_addr`'s return in the memory `d`. -/
structure Tasked [Host] (k : Nat) (D : Disp) (x : RbArgs) (c : Claim) (m0 : MachineData) (d : DataMem)
    (st : MachineState) : Prop where
  kept : Kept d st.data.dmem
  same : SameOutside d st.data.dmem (InRange (fr m0 0) 328)
  df : st.data.df = false
  r14 : reg st.data .r14 = cellOf D c
  rbp : reg st.data .rbp = BitVec.ofNat 64 x.rows
  frame : Frame (headW x m0) m0 st.data.dmem
  place : (st.pc = Host.addrOf (k + 34) ∧ rspOf st.data = fr m0 8) ∨
    (st.pc = Kraken.label! regL ∧ retOf st.data = Host.addrOf (k + 619) ∧ rspOf st.data = fr m0 0)

end

public section

section
variable [Host] {D : Disp} {x : RbArgs} {k ka kf kr kl N0 : Nat} {c : Claim} {m0 : MachineData} {γ : Ghost}
  {d : DataMem} {st s : MachineState} {e : Nat} {line : BitVec 64 × Nat} {len : Nat} {sv : Reg64 → BitVec 64}
  {nc q : BitVec 64}

/-- **From the entry to the call of `__tls_get_addr`.** -/
theorem enter_run (C : Cx D x k ka kf kr kl N0 c m0 γ st.data.dmem) (hpc : st.pc = D.job.entry)
    (hreg : ∀ r, reg st.data r = reg m0 r) (hdf : st.data.df = false) (hF : Frame [] m0 st.data.dmem) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (Entered k D x m0 st.data.dmem) st := by
  have hin : (x.env, 64) ∈ x.rs := env_rs (by simp)
  have hin2 : (x.aRows, 8) ∈ x.rs := env_rs (by simp)
  have W := C.at_.words
  obtain ⟨E, hE⟩ : ∃ E, E = wenv st.data [(fr m0 0, 328), (x.env, 64), (x.aRows, 8)] [1, 2] (fun _ => 0)
    (Host.addrOf (k + 28)).toBitVec := ⟨_, rfl⟩
  have hwf : E.WFRo := by
    rw [hE]
    refine wenv_wf1 (fun p hp => ?_) (fun r h1 h2 => ?_) fun p hp => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact C.frame_reg
      · exact (C.region hin).1
      · exact (C.region hin2).1
    · simp only [List.length_cons, List.length_nil] at h2
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact C.frame_apart (show 0 < 64 by decide) (C.region hin).2
      · exact C.frame_apart (show 0 < 8 by decide) (C.region hin2).2
  have l : ∀ {o : Nat} {v : BitVec 64}, UsizeAt D.mem (off x.env o) v.toNat → o + 8 ≤ 64 → E.load 1 o 8 = v :=
    fun h ho => by
      rw [hE]
      exact load_addr (C.word (a := x.env) (r := 64) hin h ho)
  have l2 : E.load 2 0 8 = BitVec.ofNat 64 x.rows := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load (C.word0 (a := x.aRows) (r := 8) hin2 W.rows (by decide))
  have hm : Match E sE st.data := by
    have e1 := l W.e0 (by decide)
    rw [hE] at e1 ⊢
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial
      ⟨e1.trans (ofInt_zero _), trivial⟩
    · show reg st.data .rsp = fr m0 0 + BitVec.ofInt 64 320
      rw [hreg]
      exact ((fr_add m0 0 320).trans (fr_top m0)).symm
    · show reg st.data .rdi = x.env + BitVec.ofInt 64 0
      rw [hreg, C.pre.rdi]
      exact ofInt_zero _
  have hv : ∀ r, E.regs r = reg m0 r := fun r => by rw [hE]; exact hreg r
  have hb0 : E.regions[0]? = some (fr m0 0, 328) := by rw [hE]; rfl
  have hE0 : E.mem0 = st.data.dmem := by rw [hE]; rfl
  have hdE : E.df = st.data.df := by rw [hE]; rfl
  obtain ⟨S0, hw, ok, hrs⟩ := wE_ok
  have fin : ∀ s : MachineState, Match E S0 s.data → s.pc = Kraken.label! "__tls_get_addr@PLT" →
      retOf s.data = Host.addrOf (k + 28) → Entered k D x m0 st.data.dmem s := by
    intro s hm hpc1 hret
    obtain ⟨hk, hs, hw, hu⟩ := slots_leaf hm hwf hb0 ok
    rw [hE0] at hk hs hu
    refine ⟨hpc1, hret, (regs_get hm hrs (r := .rsp) (v := .ptr 0 0) (by simp)).trans ?_,
      regs_get hm hrs (r := .rdi) (v := .label scratchTlsIndexLabel) (by simp),
      (regs_get hm hrs (r := .rbp) (v := .load 2 0 8) (by simp)).trans l2, hm.df.trans (hdE.trans hdf), hk,
      fun q hq => hs q fun h => hq (C.frame_stk h), ⟨fun w hin => ?_, fun j hj => ?_⟩⟩
    · rw [hE]
      exact (ofInt_zero _).symm
    · have go : ∀ (o : Nat) (v : Sym) (a : BitVec 64), (o, v) ∈ proWs → o + 8 ≤ 328 → v.eval E = a →
          WordAt s.data.dmem (fr m0 o) 8 a.toNat := by
        intro o v a h1 h2 h3
        have h := hw (o, v) h1 h2
        rwa [fr_add, Nat.zero_add, h3] at h
      simp only [headW, proW, List.mem_cons, List.not_mem_nil, or_false] at hin
      rcases hin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact go 56 (.reg .rsi) _ (by simp [proWs]) (by decide) (hv .rsi)
      · exact go 72 (.reg .rdx) _ (by simp [proWs]) (by decide) (hv .rdx)
      · exact go 112 (.load 1 8 8) _ (by simp [proWs]) (by decide) (l W.e8 (by decide))
      · exact go 64 (.load 1 16 8) _ (by simp [proWs]) (by decide) (l W.e16 (by decide))
      · exact go 168 (.load 1 24 8) _ (by simp [proWs]) (by decide) (l W.e24 (by decide))
      · exact go 160 (.load 1 32 8) _ (by simp [proWs]) (by decide) (l W.e32 (by decide))
      · exact go 152 (.load 1 40 8) _ (by simp [proWs]) (by decide) (l W.e40 (by decide))
      · exact go 32 (.load 1 48 8) _ (by simp [proWs]) (by decide) (l W.e48 (by decide))
      · exact go 24 (.load 1 56 8) _ (by simp [proWs]) (by decide) (l W.e56 (by decide))
      · exact go 272 (.reg .rbx) _ (by simp [proWs]) (by decide) (hv .rbx)
      · exact go 280 (.reg .r12) _ (by simp [proWs]) (by decide) (hv .r12)
      · exact go 288 (.reg .r13) _ (by simp [proWs]) (by decide) (hv .r13)
      · exact go 296 (.reg .r14) _ (by simp [proWs]) (by decide) (hv .r14)
      · exact go 304 (.reg .r15) _ (by simp [proWs]) (by decide) (hv .r15)
      · exact go 312 (.reg .rbp) _ (by simp [proWs]) (by decide) (hv .rbp)
    · have h := hu (320 + j) (by omega) (by omega) fun w hw => by
        simp only [proWs, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only <;> omega
      rw [fr_add, Nat.zero_add, ← fr_add, fr_top] at h
      exact h.trans (hF.ret j hj)
  subst hE
  refine go C.at_.code hw hwf ⟨rfl, trivial⟩ (fun p hp q hq => ?_) (fun r p hp hr q hq => ?_)
    (hpc.trans C.at_.entry) hm ⟨?_, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact rd_wr (jWr_stk (C.frame_stk hq))
    · exact rd_region hin hq
    · exact rd_region hin2 hq
  · rcases r with _ | _ | _ | r
    · cases hp
      exact jWr_stk (C.frame_stk hq)
    · exact absurd (by simp) hr
    · exact absurd (by simp) hr
    · simp at hp
  · rintro s ⟨hm, -, hpc'⟩
    exact .done _ (fin s hm hpc'.1 hpc'.2)

/-- **The entry's segment**: `RtCallIn` at `__tls_get_addr`, with boundary 1 at each return. -/
theorem entry_seg (C : Cx D x k ka kf kr kl N0 c m0 γ st.data.dmem) (hpc : st.pc = D.job.entry)
    (hreg : ∀ r, reg st.data r = reg m0 r) (hdf : st.data.df = false) (hF : Frame [] m0 st.data.dmem)
    (hrest : Rested D c (γ.tok c.worker) st.data.dmem) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ))
      (fun s => RtCallIn (D.rt.at γ.rt) (D.tbs c.worker) (Rd0 D x c m0 γ) (Wr0 D c m0 γ) D.stop s
        (Post0 D (Loc D x (At1 k D x)) c m0 e γ st fun _ => False)) st := by
  have hO := C.at_.entryOk
  have hroom := C.at_.roomRt
  refine (toRun (enter_run C hpc hreg hdf hF)).monoR fun s E => ?_
  have hq : QuietCall D m0 γ st.data.dmem D.rt.budget s.data :=
    QuietCall.of hO C.co C.pre.stk C.pre.stack C.ghost C.solid E.kept E.same E.df (j := 320)
      (E.rsp.trans (fr_zero m0)) (by omega)
  have hin : (addrOf scratchTlsIndexLabel, 16) ∈ x.rs := env_rs (by simp)
  -- the `tls_index` at the call is the dispatch's
  have htls : ∀ j < 16, s.data.dmem.get? (addrOf scratchTlsIndexLabel + BitVec.ofNat 64 j) =
      D.mem.get? (addrOf scratchTlsIndexLabel + BitVec.ofNat 64 j) := fun j hj =>
    (E.same _ ((C.region hin).2 _ (ProverAsm.Runtime.inRange_ofLt hj))).trans (C.region_eq hin j hj)
  refine hq.tls trivial (fun h => h) (Nat.succ_ne_zero e) (Nat.le_refl _)
      (.of_sub (n := 320) C.pre.align (E.rsp.trans (fr_zero m0)) (by decide) E.df) E.pc ?_ ?_ (fun q hq' => ?_)
    fun σ' st' hp hl h1 h2 h3 h4 => ?_
  · rw [E.rdi]
    exact fun j hj => by rw [htls j hj]; exact C.at_.tls.1 j hj
  · rw [E.rdi]
    exact C.at_.tls.2.1
  · rw [E.rdi] at hq'
    exact .inl ⟨_, hin, hq'⟩
  · obtain ⟨line, hline, htok⟩ := hrest
    obtain ⟨-, hline'⟩ := hq.line hO C.co C.solid hp hl hline htok
    refine ⟨C.pre, h3, ⟨line, hline', htok⟩, h1.trans E.ret, ?_, ?_, (hp.1.1 .rbp rfl).trans E.rbp,
      Frame.head E.frame fun o _ ho => ?_⟩
    · rw [h2, E.rsp]
      exact fr_add m0 0 8
    · rw [h4, E.rdi]
      have e : wordOf s.data.dmem (addrOf scratchTlsIndexLabel + 8#64) 8 = 0 := by
        refine (wordOf_congr fun j hj => ?_).trans C.at_.tls.2.2.2
        have := htls (8 + j) (by omega)
        rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
      rw [e]
      exact BitVec.add_zero _
    · exact hq.stack hO C.solid hp (C.fr_stk ho) (fr_above C.pre.stack (E.rsp.trans (fr_zero m0)) (Nat.le_refl _)
        (by omega) ho)

/-- The code's address of the cell. -/
theorem Cx.cell_eq {d : DataMem} (C : Cx D x k ka kf kr kl N0 c m0 γ d) :
    D.tbs c.worker + addrOf scratchDtpoffLabel = cellOf D c := by
  have hd : BitVec.ofNat 64 D.off = addrOf scratchDtpoffLabel := C.at_.dtp
  rw [← hd]
  exact rfl

/-- **From `__tls_get_addr`'s return to the borrow, or to `register`.** -/
theorem tls_run (C : Cx D x k ka kf kr kl N0 c m0 γ st.data.dmem) (hpc : st.pc = Host.addrOf (k + 28))
    (hrsp : rspOf st.data = fr m0 8) (hdf : st.data.df = false) (hax : reg st.data .rax = D.tbs c.worker)
    (hbp : reg st.data .rbp = BitVec.ofNat 64 x.rows) (hF : Frame (headW x m0) m0 st.data.dmem)
    (hline : ScratchAt st.data.dmem (cellOf D c) line) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (Tasked k D x c m0 st.data.dmem) st := by
  obtain ⟨E, hE⟩ : ∃ E, E = wenv st.data [(fr m0 0, 328), (cellOf D c, scratchCellBytes)] [1] (fun _ => 0)
    (Host.addrOf (k + 619)).toBitVec := ⟨_, rfl⟩
  have hwf : E.WFRo := by
    rw [hE]
    exact wenv_wf2 C.frame_reg ⟨C.cell_map, C.cell_nw⟩ (C.frame_apart (by decide) fun q => C.cell_stk)
  have hc : cellV.eval E = cellOf D c := by
    rw [hE]
    show BinOp.apply .add .W64 (reg st.data .rax) (addrOf scratchDtpoffLabel) = _
    rw [ProverX64V3Clmul.Trace.add_apply, hax, C.cell_eq]
  have hc32 : cell32V.eval E = cellOf D c + 32#64 := by
    rw [hE]
    show BinOp.apply .add .W64 (reg st.data .rax)
      (BinOp.apply .add .W64 (addrOf scratchDtpoffLabel) (BitVec.ofNat 64 32)) = _
    rw [ProverX64V3Clmul.Trace.add_apply, ProverX64V3Clmul.Trace.add_apply, ← BitVec.add_assoc, hax, C.cell_eq]
  have hm : Match E sT st.data := by
    rw [hE] at hc hc32 ⊢
    exact match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨hrsp.trans (fr_add m0 0 8).symm, trivial⟩ trivial trivial
      ⟨hc.trans (ofInt_zero _), hc32, trivial⟩
  have hflag : E.load 1 0 8 = BitVec.ofNat 64 0 := by
    rw [hE]
    refine ProverX64V3Clmul.Trace.eval_load ?_
    show WordAt st.data.dmem (cellOf D c + BitVec.ofNat 64 0) 8 0
    rw [BitVec.add_zero]
    exact hline.1
  have hbusy : cBusyV.eval E = false := by
    simp only [cBusyV, SBool.eval, Sym.eval, hflag]
    decide
  obtain ⟨b, hb, hb01⟩ := hline.2.2.2.2.1
  have hst : E.load 1 32 1 = BitVec.ofNat 64 b := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load hb
  have hdead : cDeadV.eval E = true → cFirstV.eval E = true → False := by
    simp only [cDeadV, cFirstV, stateV, SBool.eval, Sym.eval, hst]
    rcases hb01 with rfl | rfl <;> decide
  obtain ⟨S0, S1, S2, hw, ⟨a1, a2⟩, a3, a4⟩ := wT_ok
  have hb0 : E.regions[0]? = some (fr m0 0, 328) := by rw [hE]; rfl
  have hE0 : E.mem0 = st.data.dmem := by rw [hE]; rfl
  have hdE : E.df = st.data.df := by rw [hE]; rfl
  have hv : ∀ r, E.regs r = reg st.data r := fun r => by rw [hE]; rfl
  have fin : ∀ {S : SState} {s : MachineState}, Match E S s.data → slotsOk 328 0 [] S = true →
      reg s.data .r14 = cellV.eval E → reg s.data .rbp = E.regs .rbp →
      ((s.pc = Host.addrOf (k + 34) ∧ rspOf s.data = fr m0 8) ∨
        (s.pc = Kraken.label! regL ∧ retOf s.data = Host.addrOf (k + 619) ∧ rspOf s.data = fr m0 0)) →
      Tasked k D x c m0 st.data.dmem s := by
    intro S s hm' ok h14 h5 hpl
    obtain ⟨h1, h2, -, h4⟩ := slots_leaf hm' hwf hb0 ok
    rw [hE0] at h1 h2 h4
    refine ⟨h1, h2, hm'.df.trans (hdE.trans hdf), h14.trans hc, h5.trans ((hv _).trans hbp),
      Frame.head hF fun o h8 ho => ?_, hpl⟩
    have h := h4 o ho (by omega) fun w hw => absurd hw List.not_mem_nil
    rwa [fr_add, Nat.zero_add] at h
  have r0 : (Sym.ptr 0 0).eval E = fr m0 0 := by
    rw [hE]
    exact (ofInt_zero _).symm
  have r8 : (Sym.ptr 0 8).eval E = fr m0 8 := by
    rw [hE]
    exact fr_add m0 0 8
  subst hE
  refine go C.at_.code hw hwf ⟨trivial, rfl, trivial, trivial, trivial⟩ (fun p hp q hq => rd_wr (C.rd2 p hp q hq))
    (fun r p hp hr q hq => C.rd2 p (List.mem_of_getElem? hp) q hq) hpc hm ⟨?_, ?_, ?_, ?_, trivial⟩
  · rintro s ⟨-, ⟨h1, h2, -⟩, -⟩
    exact (hdead h1 h2).elim
  · rintro s ⟨hm', -, hpc'⟩
    exact .done _ (fin hm' a1 (regs_get hm' a2 (r := .r14) (v := cellV) (by simp))
      (regs_get hm' a2 (r := .rbp) (v := .reg .rbp) (by simp)) (.inr ⟨hpc'.1, hpc'.2,
        (regs_get hm' a2 (r := .rsp) (v := .ptr 0 0) (by simp)).trans r0⟩))
  · rintro s ⟨-, ⟨h1, -⟩, -⟩
    exact absurd (hbusy.symm.trans h1) (by decide)
  · rintro s ⟨hm', -, hpc'⟩
    exact .done _ (fin hm' a3 (regs_get hm' a4 (r := .r14) (v := cellV) (by simp))
      (regs_get hm' a4 (r := .rbp) (v := .reg .rbp) (by simp)) (.inl ⟨hpc',
        (regs_get hm' a4 (r := .rsp) (v := .ptr 0 8) (by simp)).trans r8⟩))

/-- **The second segment**: from `__tls_get_addr`'s return to the borrow, or `register`'s tail call into the C library.
-/
theorem tls_seg (C : Cx D x k ka kf kr kl N0 c m0 γ st.data.dmem) (hdf : st.data.df = false)
    (h : At1 k D x c m0 (γ.tok c.worker) st) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ))
      (fun s => Post0 D (Loc D x (At2 k D x)) c m0 e γ st (fun _ => False) s ∨
        RtCallIn (D.rt.at γ.rt) (D.tbs c.worker) (Rd0 D x c m0 γ) (Wr0 D c m0 γ) D.stop s
          (Post0 D (Loc D x (At2 k D x)) c m0 e γ st fun _ => False)) st := by
  obtain ⟨⟨line, hline, htok⟩, hpc0, hsp0, hax, hbp, hF⟩ := h
  refine (toRun (tls_run C hpc0 hsp0 hdf hax hbp hF hline)).bindR fun s T => ?_
  have hO := C.at_.entryOk
  have hroom := C.at_.roomRt
  have h0 := C.pre.stack
  have hsame : SameOutside st.data.dmem s.data.dmem (scratchRet m0 D.S) := T.same.mono fun q hq => C.frame_stk hq
  rcases T.place with ⟨hpc, hsp⟩ | ⟨hpc, hret, hsp⟩
  · -- the borrow
    refine .done _ (.inl (C.here rfl T.kept (hsame.mono fun q hq => jWr_stk hq) ⟨C.pre, T.df,
      ⟨line, LocalJob.scratchAt_congr hline (fun q hq => hsame q (C.cell_stk hq)) fun j hj =>
        T.kept _ (hline.2.2.2.2.2.2.2.1 j hj), htok⟩, hsp, .inr hpc, T.r14, T.rbp, T.frame⟩))
  · -- `register`
    have hrsp0 : rspOf s.data = rspOf m0 - BitVec.ofNat 64 320 := hsp.trans (fr_zero m0)
    have hq1 : QuietCall D m0 γ st.data.dmem (D.rt.budget + 56) s.data :=
      QuietCall.of hO C.co C.pre.stk h0 C.ghost C.solid T.kept hsame T.df (j := 320) hrsp0 (by omega)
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
      QuietCall.of hO C.co C.pre.stk h0 C.ghost C.solid (fun q hq => hC.saved.2 q (T.kept q hq)) hs2 hC.df (j := 320)
        (hsp2.trans (fr_zero m0)) (by omega)
    refine hq2.cxa trivial (fun h => h) (fun _ h hr => C.at_.stop _ (.inr ⟨h, hr⟩)) (Nat.succ_ne_zero e) (Nat.le_refl _)
      (.of_sub C.pre.align (hsp2.trans (fr_zero m0)) (by decide) hC.df) hC.pc hC.dso fun σ' st' hp hl h1 h2 h3 => ?_
    -- the frame is above `register`'s 56 bytes, and the C library's
    have hab : ∀ o, o < 328 → st'.data.dmem.get? (fr m0 o) = s.data.dmem.get? (fr m0 o) := fun o ho =>
      (hq2.stack hO C.solid hp (C.fr_stk ho) (fr_above h0 (hsp2.trans (fr_zero m0)) (Nat.le_refl _) (by omega)
        ho)).trans (hC.same _ (fr_above h0 hrsp0 (Nat.le_refl _) (by omega) ho))
    have hreg : ∀ g, calleeSaved g = true → reg st'.data g = reg s.data g := fun g hg' =>
      (hp.1.1 g hg').trans (hC.saved.1 g hg')
    obtain ⟨-, hline'⟩ := hq2.line hO C.co C.solid hp hl hline htok
    refine ⟨C.pre, h3, ⟨line, hline', htok⟩, ?_, .inl (h1.trans (hC.ret.trans hret)),
      (hreg .r14 rfl).trans T.r14, (hreg .rbp rfl).trans T.rbp, Frame.head T.frame fun o _ ho => hab o ho⟩
    rw [h2, hsp2]
    exact fr_add m0 0 8

end

end

#guard_axioms entry_seg
#guard_axioms tls_seg

end ProverX64V3Clmul.Ntt.Rebuild
