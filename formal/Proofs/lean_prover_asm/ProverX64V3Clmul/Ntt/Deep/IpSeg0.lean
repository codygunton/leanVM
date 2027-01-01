module

public import ProverX64V3Clmul.Ntt.Deep.IpKit
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `DeepPass::in_place`'s closure on the pool, segment 0: to the head

- `seg0_enter`: from the entry to `__tls_get_addr`, each of whose returns is boundary 1.
- `back_run`: from the sink's return the code gives the borrow back. There is a next task: the head (29), which is
  boundary 1. There is none: the closure's return.
- `seg0_back`: the two ends in the pool's form.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverX64V3Clmul.Ntt.GatheredRun (regsOk toRun)

set_option Elab.async false

@[expose] public section

/-- The bytes that a claim's own code reads and writes. -/
abbrev Rd0 [Kraken.Labels] (D : Disp) (x : IpArgs) (c : Claim) (m0 : MachineData) (γ : Ghost) : BitVec 64 → Prop :=
  jRd D True (fun _ => x.R) (fun _ _ => False) c m0 γ
abbrev Wr0 (D : Disp) (c : Claim) (m0 : MachineData) (γ : Ghost) : BitVec 64 → Prop :=
  jWr D True (fun _ _ => False) c m0 γ

/-- **At the call of `__tls_get_addr`**, from the entry in the memory `d`. -/
structure Entered [Host] (k : Nat) (D : Disp) (x : IpArgs) (c : Claim) (m0 : MachineData) (d : DataMem)
    (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! "__tls_get_addr@PLT"
  ret : retOf st.data = Host.addrOf (k + 16)
  rsp : rspOf st.data = fr m0 0
  rdi : reg st.data .rdi = addrOf scratchTlsIndexLabel
  r15 : reg st.data .r15 = BitVec.ofNat 64 c.start
  df : st.data.df = false
  kept : Kept d st.data.dmem
  same : SameOutside d st.data.dmem (scratchRet m0 D.S)
  frame : Frame (proW x m0) m0 st.data.dmem

end

public section

section
variable [Host] {Loc : Type} {D : Disp} {x : IpArgs} {k ka kf kr N0 : Nat} {P : SinkParts Loc} {Bad : BitVec 64 → Prop}
  {c : Claim} {m0 : MachineData} {γ : Ghost} {st : MachineState}

omit [Host] in
/-- The claim's stop, as a word. -/
theorem IpPre.stop (h : IpPre D x c m0) : reg m0 .rdx = BitVec.ofNat 64 c.stop := by
  rw [← h.hi]
  exact (ProverX64V3Clmul.Trace.ofNat_toNat' _).symm

omit [Host] in
theorem IpPre.start (h : IpPre D x c m0) : reg m0 .rsi = BitVec.ofNat 64 c.start := by
  rw [← h.lo]
  exact (ProverX64V3Clmul.Trace.ofNat_toNat' _).symm

/-- The read-only regions of a walk are read. -/
theorem rd_region {p : BitVec 64 × Nat} (hp : p ∈ x.rs) {q : BitVec 64} (hq : InRange p.1 p.2 q) :
    Rd0 D x c m0 γ q := .inl (.inl ⟨p, hp, hq⟩)

theorem rd_wr {q : BitVec 64} (h : Wr0 D c m0 γ q) : Rd0 D x c m0 γ q := .inr (.inr h)

/-- **From the entry to the call of `__tls_get_addr`.** -/
theorem enter_run (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (hpc : st.pc = D.job.entry)
    (hreg : ∀ r, reg st.data r = reg m0 r) (hdf : st.data.df = false) (hF : Frame [] m0 st.data.dmem) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (Entered k D x c m0 st.data.dmem) st := by
  have hin : (x.env, 8) ∈ x.rs := by simp [IpArgs.rs]
  obtain ⟨hr1, hr2⟩ := C.region hin
  have hwf : (wenv st.data [(fr m0 0, 168), (x.env, 8)] [1] (fun _ => 0) (Host.addrOf (k + 16)).toBitVec).WFRo := by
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
  have hm : Match (wenv st.data [(fr m0 0, 168), (x.env, 8)] [1] (fun _ => 0) (Host.addrOf (k + 16)).toBitVec) sE
      st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show reg st.data .rsp = fr m0 0 + BitVec.ofInt 64 160
      rw [hreg]
      exact ((fr_add m0 0 160).trans (fr_top m0)).symm
    · show reg st.data .rdi = x.env + BitVec.ofInt 64 0
      rw [hreg, C.pre.rdi]
      exact ofInt_zero _
  have he : (wenv st.data [(fr m0 0, 168), (x.env, 8)] [1] (fun _ => 0) (Host.addrOf (k + 16)).toBitVec).load 1 0 8 =
      x.e := by
    have h := C.glob.usize (n := 0) (by rw [off, BitVec.add_zero]; exact C.at_.words.env.1) hin (by decide)
    exact load_addr (ProverAsm.Bus.X64.wordAt_of_usizeAt h)
  obtain ⟨ok, hrs⟩ := wE_ok
  refine go C.at_.code wE hwf ⟨trivial, rfl, trivial⟩ (fun p hp q hq => ?_) (fun r p hp hr q hq => ?_)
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
      ?_, hm.df.trans hdf, hk, fun q hq => hs q fun h => hq (C.frame_stk h), ⟨fun w hin => ?_, fun j hj => ?_⟩⟩
    · refine (regs_get hm hrs (r := .r15) (v := .reg .rsi) (by simp)).trans ?_
      show reg st.data .rsi = _
      rw [hreg, C.pre.start]
    · simp only [proW, List.mem_cons, List.not_mem_nil, or_false] at hin
      have go : ∀ (o : Nat) (v : Sym) (a : BitVec 64), (o, v) ∈ [(96, Sym.load 1 0 8), (104, .reg .rdx),
          (112, .reg .rbx), (120, .reg .r12), (128, .reg .r13), (136, .reg .r14), (144, .reg .r15), (152, .reg .rbp)] →
          o + 8 ≤ 168 → v.eval (wenv st.data [(fr m0 0, 168), (x.env, 8)] [1] (fun _ => 0)
            (Host.addrOf (k + 16)).toBitVec) = a → WordAt s.data.dmem (fr m0 o) 8 a.toNat := by
        intro o v a h1 h2 h3
        have h := hw (o, v) h1 h2
        rwa [fr_add, Nat.zero_add, h3] at h
      rcases hin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact go 96 (.load 1 0 8) _ (by simp) (by decide) he
      · exact go 104 (.reg .rdx) _ (by simp) (by decide) (hreg .rdx)
      · exact go 112 (.reg .rbx) _ (by simp) (by decide) (hreg .rbx)
      · exact go 120 (.reg .r12) _ (by simp) (by decide) (hreg .r12)
      · exact go 128 (.reg .r13) _ (by simp) (by decide) (hreg .r13)
      · exact go 136 (.reg .r14) _ (by simp) (by decide) (hreg .r14)
      · exact go 144 (.reg .r15) _ (by simp) (by decide) (hreg .r15)
      · exact go 152 (.reg .rbp) _ (by simp) (by decide) (hreg .rbp)
    · have h := hu (160 + j) (by omega) (by omega) fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
      rw [fr_add, Nat.zero_add, ← fr_add, fr_top] at h
      exact h.trans (hF.ret j hj)

/-- **Segment 0 from the entry**: `QuietIn` at `__tls_get_addr`, with boundary 1 at each return. -/
theorem seg0_enter (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (hpc : st.pc = D.job.entry)
    (hreg : ∀ r, reg st.data r = reg m0 r) (hdf : st.data.df = false) (hF : Frame [] m0 st.data.dmem)
    (hrest : Rested D c (γ.tok c.worker) st.data.dmem) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ))
      (fun s => QuietIn (D.rt.at γ.rt) (D.tbs c.worker) (Rd0 D x c m0 γ) (Wr0 D c m0 γ) s
        (Post0 D (IpBd k ka kf D x c.start) c m0 0 γ st fun _ => False)) st := by
  have hO := C.at_.entryOk
  have hroom := C.at_.roomRt
  refine (toRun (enter_run C hpc hreg hdf hF)).monoR fun s E => ?_
  have hq : QuietCall D m0 γ st.data.dmem D.rt.budget s.data :=
    QuietCall.of hO C.co C.pre.stk C.pre.stack C.ghost C.solid E.kept E.same E.df (j := 160)
      (E.rsp.trans (fr_zero m0)) (by omega)
  have hin : (addrOf scratchTlsIndexLabel, 16) ∈ x.rs := by simp [IpArgs.rs]
  -- the `tls_index` at the call is the dispatch's
  have htls : ∀ j < 16, s.data.dmem.get? (addrOf scratchTlsIndexLabel + BitVec.ofNat 64 j) =
      D.mem.get? (addrOf scratchTlsIndexLabel + BitVec.ofNat 64 j) := fun j hj =>
    (E.same _ ((C.region hin).2 _ (ProverAsm.Runtime.inRange_ofLt hj))).trans (C.glob.region hin j hj)
  refine hq.tlsIn trivial (fun h => h) (Nat.succ_ne_zero 0) (Nat.le_refl _)
    (.of_sub C.pre.align (E.rsp.trans (fr_zero m0)) (by decide) E.df) E.pc ?_ ?_ (fun q hq' => ?_)
    fun σ' st' hp hl h1 h2 h3 h4 => ?_
  · rw [E.rdi]
    exact fun j hj => by rw [htls j hj]; exact C.at_.tls.1 j hj
  · rw [E.rdi]
    exact C.at_.tls.2.1
  · rw [E.rdi] at hq'
    exact .inl ⟨_, hin, hq'⟩
  · obtain ⟨line, hline, htok⟩ := hrest
    obtain ⟨-, hline'⟩ := hq.line hO C.co C.solid hp hl hline htok
    refine ⟨C.pre, Nat.le_refl _, h3, C.co.1, ⟨line, hline', htok⟩, ?_, (hp.1.1 .r15 rfl).trans E.r15,
      .inl ⟨h1.trans E.ret, ?_, E.frame.move (fun w hw => bodyW_at (cell := cellOf D c)
        (capW_sub (headW_sub (proW_sub hw)))) fun o _ ho _ => ?_⟩⟩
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

/-! ## From the sink's return -/

/-- **From the sink's return**: the borrow is given back, and there is a next task, or none. -/
theorem back_run (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) {i : Nat} (hi : c.start < i) (hi' : i ≤ c.stop)
    (hpc : st.pc = Host.addrOf (k + 192)) (hrsp : rspOf st.data = fr m0 8) (hdf : st.data.df = false)
    (h15 : reg st.data .r15 = BitVec.ofNat 64 (i - 1)) (hF : Frame (headW x m0 (cellOf D c)) m0 st.data.dmem)
    {line : BitVec 64 × Nat} {len : Nat} (hscr : ScratchF st.data.dmem (cellOf D c) line (2 ^ 64 - 1) len) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe)
      (fun s => Kept st.data.dmem s.data.dmem ∧
        SameOutside st.data.dmem s.data.dmem (InRange (cellOf D c) scratchCellBytes) ∧
        s.data.df = false ∧ ScratchAt s.data.dmem (cellOf D c) line ∧
        ((i < c.stop ∧ s.pc = Host.addrOf (k + 29) ∧ rspOf s.data = fr m0 8 ∧
            reg s.data .r15 = BitVec.ofNat 64 i) ∨
          (i = c.stop ∧ s.pc = retOf m0 ∧ rspOf s.data = rspOf m0 + 8#64 ∧
            ∀ r, calleeSaved r = true → reg s.data r = reg m0 r))) st := by
  have hstop : c.stop < 2 ^ 64 := by rw [← C.pre.hi]; exact (reg m0 .rdx).isLt
  have hap : Apart (fr m0 0) 168 (cellOf D c) scratchCellBytes := C.frame_apart (by decide) fun q => C.cell_stk
  have hwf : (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0).WFRo :=
    wenv_wf2 C.frame_reg ⟨C.cell_map, C.cell_nw⟩ hap
  have fl : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ headW x m0 (cellOf D c) →
      (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0).load 0 o 8 = v :=
    fun h => hF.load rfl h
  have hm : Match (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0) sN st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = fr m0 0 + BitVec.ofInt 64 8
      exact hrsp.trans (fr_add m0 0 8).symm
    · exact (fl (o := 8) (v := cellOf D c) (by simp [headW])).trans (ofInt_zero _)
  -- the flag that the code writes is 0
  have lflag : (Sym.bin .add .W64 (.load 1 0 8) (.lit 1)).eval
      (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0) = BitVec.ofNat 64 0 := by
    have e : (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0).load 1 0 8 =
        BitVec.ofNat 64 (2 ^ 64 - 1) := ProverX64V3Clmul.Trace.eval_load (by
      show WordAt st.data.dmem (cellOf D c + BitVec.ofNat 64 0) 8 (2 ^ 64 - 1)
      rw [BitVec.add_zero]
      exact hscr.1)
    show BinOp.apply .add .W64 (Env.load _ 1 0 8) (BitVec.ofNat 64 1) = _
    rw [ProverX64V3Clmul.Trace.add_apply, e]
    decide
  have l15 : (Sym.bin .add .W64 (.reg .r15) (.lit 1)).eval
      (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0) = BitVec.ofNat 64 i := by
    show BinOp.apply .add .W64 (reg st.data .r15) (BitVec.ofNat 64 1) = _
    rw [ProverX64V3Clmul.Trace.add_apply, h15, ← BitVec.ofNat_add, show i - 1 + 1 = i by omega]
  have hlast : cLastV.eval (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0) =
      decide (c.stop = i) := by
    show (low .W64 (Env.load _ 0 104 8) == low .W64 ((Sym.bin .add .W64 (.reg .r15) (.lit 1)).eval _)) = _
    rw [low_W64, low_W64, l15, fl (o := 104) (v := reg m0 .rdx) (by simp [headW, proW]), C.pre.stop, Bool.eq_iff_iff,
      beq_iff_eq, decide_eq_true_iff]
    refine ⟨fun e => ?_, fun e => by rw [e]⟩
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    omega
  -- what both leaves write
  have wr : ∀ {S : SState} {s : MachineState},
      Match (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0) S s.data →
      S.mem = [⟨1, 0, 8, .bin .add .W64 (.load 1 0 8) (.lit 1)⟩] →
      ProverX64V3Clmul.Trace.writesIn [1] S = true → Kept st.data.dmem s.data.dmem ∧
        SameOutside st.data.dmem s.data.dmem (InRange (cellOf D c) scratchCellBytes) ∧ s.data.df = false ∧
        ScratchAt s.data.dmem (cellOf D c) line := by
    intro S s hm hmem hin1
    have hb1 : (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0).regions[1]? =
        some (cellOf D c, scratchCellBytes) := rfl
    have hk : Kept st.data.dmem s.data.dmem := hm.kept_ro hwf
    refine ⟨hk, fun q hq => ?_, hm.df.trans hdf, ScratchF.scratchAt (len := len) ?_⟩
    · refine ProverX64V3Clmul.Trace.get?_of_unwritten (rs := [1]) hm hwf hin1 fun r hr b sz hb hin => hq ?_
      obtain rfl := List.mem_singleton.mp hr
      rw [hb1] at hb
      cases hb
      exact hin
    · refine hscr.setFlag hk (R := fun q => s.data.dmem.get? q ≠ st.data.dmem.get? q)
        (fun q hq => Classical.not_not.mp hq) (fun j h8 hj hne => hne ?_) ?_
      · refine ProverX64V3Clmul.Ntt.GatheredRun.keep_byte (ws := [(0, 8)]) hm hb1 (by rw [hmem]; decide) hj ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro ab rfl
        simp only
        omega
      · have h := ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm.bytesAt_write hb1 (o := 0) (by decide)
          (ProverX64V3Clmul.Runtime.wroteAt_get (r := 1) (n := 8) (v := .bin .add .W64 (.load 1 0 8) (.lit 1))
            (by rw [hmem]; decide)))
        rw [lflag, BitVec.add_zero] at h
        exact h
  obtain ⟨⟨m1, r1⟩, m2, r2⟩ := wN_ok
  refine go C.at_.code wN_run hwf ⟨trivial, trivial, trivial⟩ (fun p hp q hq => ?_) (fun r p hp _ q hq => ?_) hpc hm
    ⟨?_, ?_, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact rd_wr (jWr_stk (C.frame_stk hq))
    · exact rd_wr (jWr_cell hq)
  · rcases r with _ | _ | r
    · cases hp
      exact jWr_stk (C.frame_stk hq)
    · cases hp
      exact jWr_cell hq
    · simp at hp
  · -- the return
    rintro s ⟨hm', ⟨hc, -⟩, hpc'⟩
    obtain ⟨w1, w2, w3, w4⟩ := wr hm' m1 wN_in.1
    have hc : cLastV.eval _ = true := hc
    rw [hlast, decide_eq_true_iff] at hc
    refine .done _ ⟨w1, w2, w3, w4, .inr ⟨hc.symm, ?_, ?_, fun r hr => ?_⟩⟩
    · rw [hpc']
      show Int64.ofBitVec (Env.load _ 0 160 8) = _
      refine ProverX64V3Clmul.Ntt.HandOver.ret_load ?_ hF.ret fun j hj => ?_
      · show fr m0 0 + BitVec.ofNat 64 160 = _
        rw [fr_add]
        exact fr_top m0
      · rw [← hF.ret j hj]
        have h := C.stk_map (C.fr_stk (o := 160 + j) (by omega))
        rwa [← fr_add, fr_top] at h
    · refine (regs_get hm' r1 (r := .rsp) (v := .ptr 0 168) (by simp)).trans ?_
      show fr m0 0 + BitVec.ofNat 64 168 = _
      rw [fr_add, show 0 + 168 = 160 + 8 from rfl, ← fr_add, fr_top]
    · have l : ∀ {r : Reg64} {o : Nat}, (r, Sym.load 0 o 8) ∈ [(Reg64.rsp, Sym.ptr 0 168), (.rbx, .load 0 112 8),
          (.r12, .load 0 120 8), (.r13, .load 0 128 8), (.r14, .load 0 136 8), (.r15, .load 0 144 8),
          (.rbp, .load 0 152 8)] → (o, reg m0 r) ∈ headW x m0 (cellOf D c) → reg s.data r = reg m0 r :=
        fun h1 h2 => (regs_get hm' r1 h1).trans (fl h2)
      cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
      · exact l (o := 112) (by simp) (by simp [headW, proW])
      · exact l (o := 152) (by simp) (by simp [headW, proW])
      · exact l (o := 120) (by simp) (by simp [headW, proW])
      · exact l (o := 128) (by simp) (by simp [headW, proW])
      · exact l (o := 136) (by simp) (by simp [headW, proW])
      · exact l (o := 144) (by simp) (by simp [headW, proW])
  · -- the head
    rintro s ⟨hm', ⟨hc, -⟩, hpc'⟩
    obtain ⟨w1, w2, w3, w4⟩ := wr hm' m2 wN_in.2
    have hc : cLastV.eval _ = false := hc
    rw [hlast, decide_eq_false_iff_not] at hc
    exact .done _ ⟨w1, w2, w3, w4, .inl ⟨by omega, hpc', (regs_get hm' r2 List.mem_cons_self).trans (fr_add m0 0 8),
      (regs_get hm' r2 (r := .r15) (v := .bin .add .W64 (.reg .r15) (.lit 1)) (by simp)).trans l15⟩⟩

/-- **Segment 0 from the sink's return, with a next task**: boundary 1. -/
theorem seg0_back (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) {i : Nat} (hi : c.start < i) (hi' : i ≤ c.stop)
    (hpc : st.pc = Host.addrOf (k + 192)) (hrsp : rspOf st.data = fr m0 8) (hdf : st.data.df = false)
    (h15 : reg st.data .r15 = BitVec.ofNat 64 (i - 1)) (hF : Frame (headW x m0 (cellOf D c)) m0 st.data.dmem)
    {line : BitVec 64 × Nat} {len : Nat} (hscr : ScratchF st.data.dmem (cellOf D c) line (2 ^ 64 - 1) len)
    (htok : γ.tok c.worker = lineTok line) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ))
      (fun s => (i < c.stop ∧ Post0 D (IpBd k ka kf D x i) c m0 0 γ st (fun _ => False) s) ∨
        (i = c.stop ∧ Post0 D (fun c m0 _ tk st => IpFin D c m0 tk st) c m0 0 γ st (fun _ => False) s)) st := by
  refine (toRun (back_run C hi hi' hpc hrsp hdf h15 hF hscr)).monoR fun s ⟨w1, w2, w3, w4, h⟩ => ?_
  have hs : SameOutside st.data.dmem s.data.dmem (Wr0 D c m0 γ) := w2.mono fun q hq => jWr_cell hq
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · refine .inl ⟨h1, C.here rfl w1 hs ⟨C.pre, Nat.le_of_lt hi, w3, h1, ⟨line, w4, htok⟩, h3, h4, .inr ⟨h2, ?_⟩⟩⟩
    exact hF.move (fun w hw => bodyW_at (capW_sub (headW_sub hw))) fun o _ ho _ =>
      w2 _ fun h => C.cell_stk h (C.fr_stk ho)
  · exact .inr ⟨h1, C.here rfl w1 hs ⟨h2, h3, h4, w3, line, w4, htok⟩⟩

end

end

#guard_axioms seg0_enter
#guard_axioms seg0_back

end ProverX64V3Clmul.Ntt.Deep
