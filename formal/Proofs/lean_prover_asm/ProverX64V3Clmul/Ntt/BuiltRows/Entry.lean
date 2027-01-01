module

public import ProverX64V3Clmul.Ntt.BuiltRows.Kit
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `built_rows`' two closures: the entry's segment

`entry_seg`: from the claim's entry to the call of `__tls_get_addr`, whose return is boundary 1. A claim is not empty,
so the code takes the TLS block once.
-/

namespace ProverX64V3Clmul.Ntt.BuiltRows

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverX64V3Clmul.Ntt.GatheredRun (regsOk toRun reserveSym keep_byte scratchF_congr lines_words reserve_at Bare
  lineTok_pos lineTok_zero live_apart wf3 apart_of)
open ProverX64V3Clmul.Ntt.Deep

set_option Elab.async false

@[expose] public section

/-- **At the call of `__tls_get_addr`**, from the entry in the memory `d`. -/
structure Entered [Host] (k : Nat) (D : Disp) (x : BrArgs) (c : Claim) (m0 : MachineData) (d : DataMem)
    (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! "__tls_get_addr@PLT"
  ret : retOf st.data = Host.addrOf (k + 15)
  rsp : rspOf st.data = fr m0 0
  rdi : reg st.data .rdi = addrOf scratchTlsIndexLabel
  rbx : reg st.data .rbx = BitVec.ofNat 64 c.start
  r13 : reg st.data .r13 = x.e
  df : st.data.df = false
  kept : Kept d st.data.dmem
  same : SameOutside d st.data.dmem (scratchRet m0 D.S)
  frame : Frame (proW m0) m0 st.data.dmem

end

public section

section
variable [Host] {D : Disp} {x : BrArgs} {k ka kf kr N0 : Nat} {c : Claim} {m0 : MachineData} {γ : Ghost}
  {d : DataMem} {st s : MachineState} {i e : Nat} {line : BitVec 64 × Nat} {len : Nat} {sv : Reg64 → BitVec 64}
  {nc q : BitVec 64}

omit [Host] in
/-- The claim's stop, as a word. -/
theorem BrPre.stop (h : BrPre D x c m0) : reg m0 .rdx = BitVec.ofNat 64 c.stop := by
  rw [← h.hi]
  exact (ProverX64V3Clmul.Trace.ofNat_toNat' _).symm

omit [Host] in
theorem BrPre.start (h : BrPre D x c m0) : reg m0 .rsi = BitVec.ofNat 64 c.start := by
  rw [← h.lo]
  exact (ProverX64V3Clmul.Trace.ofNat_toNat' _).symm

/-- **From the entry to the call of `__tls_get_addr`.** -/
theorem enter_run (C : Cx D x k ka kf kr N0 c m0 γ st.data.dmem) (hpc : st.pc = D.job.entry)
    (hreg : ∀ r, reg st.data r = reg m0 r) (hdf : st.data.df = false) (hF : Frame [] m0 st.data.dmem) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (Entered k D x c m0 st.data.dmem) st := by
  have hin : (x.env, 8) ∈ x.rs := by simp [BrArgs.rs]
  obtain ⟨hr1, hr2⟩ := C.region hin
  have hwf : (wenv st.data [(fr m0 0, 168), (x.env, 8)] [1] (fun _ => 0) (Host.addrOf (k + 15)).toBitVec).WFRo := by
    refine wenv_wf1 (fun p hp => ?_) (fun r h1 h2 => ?_) fun p hp => ?_
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact C.frame_reg
      · rw [List.mem_singleton] at hp
        subst hp
        exact hr1
    · rw [List.mem_singleton]
      simp only [List.length_cons, List.length_nil] at h2
      omega
    · rw [List.mem_singleton] at hp
      subst hp
      exact C.frame_apart (show 0 < 8 by decide) hr2
  have hm : Match (wenv st.data [(fr m0 0, 168), (x.env, 8)] [1] (fun _ => 0) (Host.addrOf (k + 15)).toBitVec) sE
      st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show reg st.data .rsp = fr m0 0 + BitVec.ofInt 64 160
      rw [hreg]
      exact ((fr_add m0 0 160).trans (fr_top m0)).symm
    · show reg st.data .rdi = x.env + BitVec.ofInt 64 0
      rw [hreg, C.pre.rdi]
      exact ofInt_zero _
  have he : (wenv st.data [(fr m0 0, 168), (x.env, 8)] [1] (fun _ => 0) (Host.addrOf (k + 15)).toBitVec).load 1 0 8 =
      x.e := by
    have h := C.usize (n := 0) (by rw [off, BitVec.add_zero]; exact C.at_.words.env) hin (by decide)
    exact load_addr (ProverAsm.Bus.X64.wordAt_of_usizeAt h)
  obtain ⟨S0, S1, hw, ok, hrs⟩ := wE_ok x.v
  refine go C.at_.code hw hwf ⟨trivial, rfl, trivial⟩ (fun p hp q hq => ?_) (fun r p hp hr q hq => ?_)
    (hpc.trans C.at_.entry) hm ⟨?_, ?_, trivial⟩
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact rd_wr (jWr_stk (C.frame_stk hq))
    · rw [List.mem_singleton] at hp
      subst hp
      exact rd_region hin hq
  · rcases r with _ | _ | r
    · cases hp
      exact jWr_stk (C.frame_stk hq)
    · exact absurd (List.mem_singleton_self 1) hr
    · simp at hp
  · -- the claim is not empty
    rintro s ⟨-, ⟨hc, -⟩, -⟩
    exfalso
    have hc : (!(low .W64 (reg st.data .rsi)).ult (low .W64 (reg st.data .rdx))) = true := hc
    rw [low_W64, low_W64, hreg, hreg] at hc
    have hc : (!decide ((reg m0 .rsi).toNat < (reg m0 .rdx).toNat)) = true := hc
    rw [C.pre.lo, C.pre.hi, decide_eq_true C.co.1] at hc
    exact Bool.false_ne_true hc
  · rintro s ⟨hm, -, hpc'⟩
    obtain ⟨hk, hs, hw, hu⟩ := slots_leaf hm hwf rfl ok
    refine .done _ ⟨hpc'.1, hpc'.2, (regs_get hm hrs List.mem_cons_self).trans (ofInt_zero _).symm,
      regs_get hm hrs (r := .rdi) (v := .label scratchTlsIndexLabel) (by simp),
      ?_, (regs_get hm hrs (r := .r13) (v := .load 1 0 8) (by simp)).trans he, hm.df.trans hdf, hk,
      fun q hq => hs q fun h => hq (C.frame_stk h), ⟨fun w hin => ?_, fun j hj => ?_⟩⟩
    · refine (regs_get hm hrs (r := .rbx) (v := .reg .rsi) (by simp)).trans ?_
      show reg st.data .rsi = _
      rw [hreg, C.pre.start]
    · simp only [proW, List.mem_cons, List.not_mem_nil, or_false] at hin
      have go : ∀ (o : Nat) (v : Sym) (a : BitVec 64), (o, v) ∈ [(72, Sym.reg .rdx),
          (112, .reg .rbx), (120, .reg .r12), (128, .reg .r13), (136, .reg .r14), (144, .reg .r15), (152, .reg .rbp)] →
          o + 8 ≤ 168 → v.eval (wenv st.data [(fr m0 0, 168), (x.env, 8)] [1] (fun _ => 0)
            (Host.addrOf (k + 15)).toBitVec) = a → WordAt s.data.dmem (fr m0 o) 8 a.toNat := by
        intro o v a h1 h2 h3
        have h := hw (o, v) h1 h2
        rwa [fr_add, Nat.zero_add, h3] at h
      rcases hin with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact go 72 (.reg .rdx) _ (by simp) (by decide) (hreg .rdx)
      · exact go 112 (.reg .rbx) _ (by simp) (by decide) (hreg .rbx)
      · exact go 120 (.reg .r12) _ (by simp) (by decide) (hreg .r12)
      · exact go 128 (.reg .r13) _ (by simp) (by decide) (hreg .r13)
      · exact go 136 (.reg .r14) _ (by simp) (by decide) (hreg .r14)
      · exact go 144 (.reg .r15) _ (by simp) (by decide) (hreg .r15)
      · exact go 152 (.reg .rbp) _ (by simp) (by decide) (hreg .rbp)
    · have h := hu (160 + j) (by omega) (by omega) fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
      rw [fr_add, Nat.zero_add, ← fr_add, fr_top] at h
      exact h.trans (hF.ret j hj)

/-- **The entry's segment**: `RtCallIn` at `__tls_get_addr`, with boundary 1 at each return. -/
theorem entry_seg (C : Cx D x k ka kf kr N0 c m0 γ st.data.dmem) (hpc : st.pc = D.job.entry)
    (hreg : ∀ r, reg st.data r = reg m0 r) (hdf : st.data.df = false) (hF : Frame [] m0 st.data.dmem)
    (hrest : Rested D c (γ.tok c.worker) st.data.dmem) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ))
      (fun s => RtCallIn (D.rt.at γ.rt) (D.tbs c.worker) (Rd0 D x c m0 γ) (Wr0 D c m0 γ) D.stop s
        (Post0 D (Loc D x c.start (At1 k D x)) c m0 e γ st fun _ => False)) st := by
  have hO := C.at_.entryOk
  have hroom := C.at_.roomRt
  refine (toRun (enter_run C hpc hreg hdf hF)).monoR fun s E => ?_
  have hq : QuietCall D m0 γ st.data.dmem D.rt.budget s.data :=
    QuietCall.of hO C.co C.pre.stk C.pre.stack C.ghost C.solid E.kept E.same E.df (j := 160)
      (E.rsp.trans (fr_zero m0)) (by omega)
  have hin : (addrOf scratchTlsIndexLabel, 16) ∈ x.rs := by simp [BrArgs.rs]
  -- the `tls_index` at the call is the dispatch's
  have htls : ∀ j < 16, s.data.dmem.get? (addrOf scratchTlsIndexLabel + BitVec.ofNat 64 j) =
      D.mem.get? (addrOf scratchTlsIndexLabel + BitVec.ofNat 64 j) := fun j hj =>
    (E.same _ ((C.region hin).2 _ (ProverAsm.Runtime.inRange_ofLt hj))).trans (C.region_eq hin j hj)
  refine hq.tls trivial (fun h => h) (Nat.succ_ne_zero e) (Nat.le_refl _)
      (.of_sub (n := 160) C.pre.align (E.rsp.trans (fr_zero m0)) (by decide) E.df) E.pc ?_ ?_ (fun q hq' => ?_)
    fun σ' st' hp hl h1 h2 h3 h4 => ?_
  · rw [E.rdi]
    exact fun j hj => by rw [htls j hj]; exact C.at_.tls.1 j hj
  · rw [E.rdi]
    exact C.at_.tls.2.1
  · rw [E.rdi] at hq'
    exact .inl ⟨_, hin, hq'⟩
  · obtain ⟨line, hline, htok⟩ := hrest
    obtain ⟨-, hline'⟩ := hq.line hO C.co C.solid hp hl hline htok
    refine ⟨C.pre, h3, C.co.1, ⟨line, hline', htok⟩, ?_, (hp.1.1 .rbx rfl).trans E.rbx,
      (hp.1.1 .r13 rfl).trans E.r13, .inl ⟨h1.trans E.ret, ?_, Frame.keep E.frame (fun w hw => bodyW_at (x := x)
        (i := c.start) (cell := cellOf D c) (capW_sub (headW_sub (proW_sub hw)))) fun o _ ho => ?_⟩⟩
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

end

end

#guard_axioms entry_seg

end ProverX64V3Clmul.Ntt.BuiltRows
