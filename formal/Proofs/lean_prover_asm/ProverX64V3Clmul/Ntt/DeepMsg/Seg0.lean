module

public import ProverX64V3Clmul.Ntt.DeepMsg.Kit
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `DeepPass::with_message`'s closure on the pool, segment 0: from the entry to `__tls_get_addr`

- `Rd0`, `Wr0`: the bytes that a claim's own code reads and writes.
- `enter_run`: the prologue. It keeps the caller's registers and the environment's words in the frame (`proW`).
- `seg0_enter`: each return of `__tls_get_addr` is boundary 1.
- `end_run`: from the end of the loop (290) the borrow is given back, and the closure returns.
-/

namespace ProverX64V3Clmul.Ntt.DeepMsg

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverX64V3Clmul.Ntt.GatheredRun (regsOk toRun)
open ProverX64V3Clmul.Ntt.Deep (wenv wenv_wf1 wenv_wf2 regs_get slots_leaf load_addr ofInt_zero toNat_ofNat_lt)

set_option Elab.async false

@[expose] public section

/-- The bytes that a claim's own code reads and writes. -/
abbrev Rd0 [Kraken.Labels] (D : Disp) (x : MsgArgs) (c : Claim) (m0 : MachineData) (γ : Ghost) : BitVec 64 → Prop :=
  jRd D True (fun _ => x.R) (fun _ _ => False) c m0 γ
abbrev Wr0 (D : Disp) (c : Claim) (m0 : MachineData) (γ : Ghost) : BitVec 64 → Prop :=
  jWr D True (fun _ _ => False) c m0 γ

/-- **At the call of `__tls_get_addr`**, from the entry in the memory `d`. -/
structure Entered [Host] (k : Nat) (D : Disp) (x : MsgArgs) (c : Claim) (m0 : MachineData) (d : DataMem)
    (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! "__tls_get_addr@PLT"
  ret : retOf st.data = Host.addrOf (k + 36)
  rsp : rspOf st.data = fr m0 0
  rdi : reg st.data .rdi = addrOf scratchTlsIndexLabel
  rbx : reg st.data .rbx = BitVec.ofNat 64 c.start
  regs : Regs x (reg st.data)
  df : st.data.df = false
  kept : Kept d st.data.dmem
  same : SameOutside d st.data.dmem (scratchRet m0 D.S)
  frame : Frame (proW x m0) m0 st.data.dmem

end

public section

section
variable [Host] {Loc : Type} {D : Disp} {x : MsgArgs} {k ka kf kr N0 : Nat} {P : SinkParts Loc} {Bad : BitVec 64 → Prop}
  {c : Claim} {m0 : MachineData} {γ : Ghost} {st : MachineState}

omit [Host] in
/-- The claim's stop, as a word. -/
theorem MsgPre.stop (h : MsgPre D x c m0) : reg m0 .rdx = BitVec.ofNat 64 c.stop := by
  rw [← h.hi]
  exact (ProverX64V3Clmul.Trace.ofNat_toNat' _).symm

omit [Host] in
theorem MsgPre.start (h : MsgPre D x c m0) : reg m0 .rsi = BitVec.ofNat 64 c.start := by
  rw [← h.lo]
  exact (ProverX64V3Clmul.Trace.ofNat_toNat' _).symm

/-- The read-only regions of a walk are read. -/
theorem rd_region {p : BitVec 64 × Nat} (hp : p ∈ x.rs) {q : BitVec 64} (hq : InRange p.1 p.2 q) :
    Rd0 D x c m0 γ q := .inl (.inl ⟨p, hp, hq⟩)

theorem rd_wr {q : BitVec 64} (h : Wr0 D c m0 γ q) : Rd0 D x c m0 γ q := .inr (.inr h)

/-- **The environment of a walk that writes the frame**, and reads regions `rs` that every claim shares. -/
theorem Cx.wf_read (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) {rs : List (BitVec 64 × Nat)}
    (hrs : ∀ p ∈ rs, p ∈ x.rs ∧ 0 < p.2) {ro : List Nat} (hro : ∀ r, 0 < r → r ≤ rs.length → r ∈ ro)
    {vars : Nat → BitVec 64} {ret : BitVec 64} : (wenv st.data ((fr m0 0, 248) :: rs) ro vars ret).WFRo :=
  wenv_wf1 (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact C.frame_reg
      · exact (C.region (hrs p hp).1).1) hro
    fun p hp => C.frame_apart (hrs p hp).2 (C.region (hrs p hp).1).2

/-- Its bytes are read. -/
theorem Cx.rd_read (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) {rs : List (BitVec 64 × Nat)}
    (hrs : ∀ p ∈ rs, p ∈ x.rs ∧ 0 < p.2) : ∀ p ∈ (fr m0 0, 248) :: rs, ∀ q, InRange p.1 p.2 q → Rd0 D x c m0 γ q :=
  fun p hp q hq => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact rd_wr (jWr_stk (C.frame_stk hq))
    · exact rd_region (hrs p hp).1 hq

/-- Only the frame is written. -/
theorem Cx.wr_read (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) {rs : List (BitVec 64 × Nat)} {ro : List Nat}
    (hro : ∀ r, 0 < r → r ≤ rs.length → r ∈ ro) : ∀ (r : Nat) (p : BitVec 64 × Nat),
      ((fr m0 0, 248) :: rs)[r]? = some p → r ∉ ro → ∀ q, InRange p.1 p.2 q → Wr0 D c m0 γ q := fun r p hp hr q hq => by
  have h1 := (List.getElem?_eq_some_iff.mp hp).1
  rw [List.length_cons] at h1
  obtain rfl : r = 0 := Classical.byContradiction fun h => hr (hro r (by omega) (by omega))
  cases hp
  exact jWr_stk (C.frame_stk hq)

/-- The environment's region. -/
theorem MsgArgs.env_rs : (x.env, 96) ∈ x.rs := by simp [MsgArgs.rs]

/-- **From the entry to the call of `__tls_get_addr`.** -/
theorem enter_run (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (hpc : st.pc = D.job.entry)
    (hreg : ∀ r, reg st.data r = reg m0 r) (hdf : st.data.df = false) (hF : Frame [] m0 st.data.dmem) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (Entered k D x c m0 st.data.dmem) st := by
  have hrs : ∀ p ∈ [(x.env, 96), (x.a0, 8)], p ∈ x.rs ∧ 0 < p.2 := fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [MsgArgs.rs]
  have hro : ∀ r, 0 < r → r ≤ [(x.env, 96), (x.a0, 8)].length → r ∈ [1, 2] := fun r h1 h2 => by
    simp only [List.length_cons, List.length_nil] at h2
    rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl <;> simp
  have hwf := C.wf_read hrs hro (vars := fun _ => 0) (ret := (Host.addrOf (k + 36)).toBitVec)
  obtain ⟨E, hE⟩ : ∃ E, E = wenv st.data [(fr m0 0, 248), (x.env, 96), (x.a0, 8)] [1, 2] (fun _ => 0)
    (Host.addrOf (k + 36)).toBitVec := ⟨_, rfl⟩
  have ev : ∀ {o : Nat} {v : Nat}, (o, v) ∈ [(0, x.a0.toNat), (8, x.out.toNat), (16, x.a2.toNat), (24, x.mp.toNat),
      (32, x.msg.length), (40, x.ntt.toNat), (48, x.a6.toNat), (56, x.a7.toNat), (64, x.a8.toNat), (72, x.a9.toNat),
      (80, x.a10.toNat), (88, x.a11.toNat)] → o + 8 ≤ 96 → E.load 1 o 8 = BitVec.ofNat 64 v := fun h ho => by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load (C.word MsgArgs.env_rs (C.at_.words.env _ h) ho)
  have av : ∀ {o : Nat} {a : BitVec 64}, (o, a.toNat) ∈ [(0, x.a0.toNat), (8, x.out.toNat), (16, x.a2.toNat),
      (24, x.mp.toNat), (32, x.msg.length), (40, x.ntt.toNat), (48, x.a6.toNat), (56, x.a7.toNat), (64, x.a8.toNat),
      (72, x.a9.toNat), (80, x.a10.toNat), (88, x.a11.toNat)] → o + 8 ≤ 96 → E.load 1 o 8 = a := fun h ho =>
    (ev h ho).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _)
  have hm : Match E sE st.data := by
    have l0 := av (o := 0) (a := x.a0) (by simp) (by decide)
    subst hE
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = fr m0 0 + BitVec.ofInt 64 240
      rw [hreg]
      exact ((fr_add m0 0 240).trans (fr_top m0)).symm
    · show reg st.data .rdi = x.env + BitVec.ofInt 64 0
      rw [hreg, C.pre.rdi]
      exact ofInt_zero _
    · exact l0.trans (ofInt_zero _)
  have hr : ∀ r, E.regs r = reg m0 r := fun r => by rw [hE]; exact hreg r
  have hb0 : E.regions[0]? = some (fr m0 0, 248) := by rw [hE]; rfl
  have hE0 : E.mem0 = st.data.dmem := by rw [hE]; rfl
  have t0 : E.load 2 0 8 = BitVec.ofNat 64 x.chunk := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load (C.word0 (a := x.a0) (r := 8) (by simp [MsgArgs.rs]) C.at_.words.task
      (by decide))
  obtain ⟨ok, hrg⟩ := wE_ok
  subst hE
  refine go C.at_.code wE hwf ⟨rfl, trivial⟩ (C.rd_read hrs) (C.wr_read hro) (hpc.trans C.at_.entry) hm ⟨?_, trivial⟩
  rintro s ⟨hm', -, hpc'⟩
  obtain ⟨hk, hs, hw, hu⟩ := slots_leaf hm' hwf hb0 ok
  refine .done _ ⟨hpc'.1, hpc'.2, (regs_get hm' hrg List.mem_cons_self).trans (ofInt_zero _).symm,
    regs_get hm' hrg (r := .rdi) (v := .label scratchTlsIndexLabel) (by simp),
    (regs_get hm' hrg (r := .rbx) (v := .reg .rsi) (by simp)).trans ((hr _).trans C.pre.start),
    ⟨(regs_get hm' hrg (r := .rbp) (v := .load 2 0 8) (by simp)).trans t0,
      (regs_get hm' hrg (r := .r13) (v := .load 1 8 8) (by simp)).trans (av (by simp) (by decide))⟩,
    hm'.df.trans hdf, hk, fun q hq => hs q fun h => hq (C.frame_stk h), ⟨fun w hin => ?_, fun j hj => ?_⟩⟩
  · have put : ∀ (o : Nat) (v : Sym) (a : BitVec 64), (o, v) ∈ proS → o + 8 ≤ 248 → v.eval _ = a →
        WordAt s.data.dmem (fr m0 o) 8 a.toNat := fun o v a h1 h2 h3 => by
      have h := hw (o, v) h1 h2
      rwa [fr_add, Nat.zero_add, h3] at h
    simp only [proW, List.mem_cons, List.not_mem_nil, or_false] at hin
    rcases hin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    · exact put 64 (.reg .rdx) _ (by simp [proS]) (by decide) (hr .rdx)
    · exact put 160 (.load 1 0 8) _ (by simp [proS]) (by decide) (av (by simp) (by decide))
    · exact put 168 (.load 1 16 8) _ (by simp [proS]) (by decide) (av (by simp) (by decide))
    · exact put 88 (.load 1 24 8) _ (by simp [proS]) (by decide) (av (by simp) (by decide))
    · exact put 40 (.load 1 32 8) _ (by simp [proS]) (by decide) (ev (by simp) (by decide))
    · exact put 152 (.load 1 40 8) _ (by simp [proS]) (by decide) (av (by simp) (by decide))
    · exact put 144 (.load 1 48 8) _ (by simp [proS]) (by decide) (av (by simp) (by decide))
    · exact put 136 (.load 1 56 8) _ (by simp [proS]) (by decide) (av (by simp) (by decide))
    · exact put 128 (.load 1 64 8) _ (by simp [proS]) (by decide) (av (by simp) (by decide))
    · exact put 120 (.load 1 72 8) _ (by simp [proS]) (by decide) (av (by simp) (by decide))
    · exact put 80 (.load 1 80 8) _ (by simp [proS]) (by decide) (av (by simp) (by decide))
    · exact put 112 (.load 1 88 8) _ (by simp [proS]) (by decide) (av (by simp) (by decide))
    · exact put 192 (.reg .rbx) _ (by simp [proS]) (by decide) (hr .rbx)
    · exact put 200 (.reg .r12) _ (by simp [proS]) (by decide) (hr .r12)
    · exact put 208 (.reg .r13) _ (by simp [proS]) (by decide) (hr .r13)
    · exact put 216 (.reg .r14) _ (by simp [proS]) (by decide) (hr .r14)
    · exact put 224 (.reg .r15) _ (by simp [proS]) (by decide) (hr .r15)
    · exact put 232 (.reg .rbp) _ (by simp [proS]) (by decide) (hr .rbp)
  · have h := hu (240 + j) (by omega) (by omega) fun w hw => by
      have h : ∀ w ∈ proS, w.1 + 8 ≤ 240 := by decide
      have := h w hw
      omega
    rw [fr_add, Nat.zero_add, ← fr_add, fr_top] at h
    exact h.trans (hF.ret j hj)

/-- **Segment 0 from the entry**: `QuietIn` at `__tls_get_addr`, with boundary 1 at each return. -/
theorem seg0_enter (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (hpc : st.pc = D.job.entry)
    (hreg : ∀ r, reg st.data r = reg m0 r) (hdf : st.data.df = false) (hF : Frame [] m0 st.data.dmem)
    (hrest : Rested D c (γ.tok c.worker) st.data.dmem) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ))
      (fun s => QuietIn (D.rt.at γ.rt) (D.tbs c.worker) (Rd0 D x c m0 γ) (Wr0 D c m0 γ) s
        (Post0 D (MsgBd k ka kf D x c.start) c m0 0 γ st fun _ => False)) st := by
  have hO := C.at_.entryOk
  have hroom := C.at_.roomRt
  refine (toRun (enter_run C hpc hreg hdf hF)).monoR fun s E => ?_
  have hq : QuietCall D m0 γ st.data.dmem D.rt.budget s.data :=
    QuietCall.of hO C.co C.pre.stk C.pre.stack C.ghost C.solid E.kept E.same E.df (j := 240)
      (E.rsp.trans (fr_zero m0)) (by omega)
  have hin : (addrOf scratchTlsIndexLabel, 16) ∈ x.rs := by simp [MsgArgs.rs]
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
    refine ⟨C.pre, Nat.le_refl _, h3, rfl, ⟨line, hline', htok⟩, ?_, (hp.1.1 .rbx rfl).trans E.rbx,
      ⟨(hp.1.1 .rbp rfl).trans E.regs.rbp, (hp.1.1 .r13 rfl).trans E.regs.r13⟩, h1.trans E.ret, ?_,
      E.frame.move (fun w hw => proW_at hw) fun o _ ho => ?_⟩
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

/-! ## The end -/

/-- **From the end of the loop** (290): the borrow is given back, and the closure returns. -/
theorem end_run (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem)
    (hpc : st.pc = Host.addrOf (k + 290)) (hrsp : rspOf st.data = fr m0 8) (hdf : st.data.df = false)
    (hF : Frame (headW x m0 (cellOf D c)) m0 st.data.dmem) (hflag : st.data.dmem.get? (fr m0 15) = some 2)
    {line : BitVec 64 × Nat} {len : Nat} (hscr : ScratchF st.data.dmem (cellOf D c) line (2 ^ 64 - 1) len) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe)
      (fun s => Kept st.data.dmem s.data.dmem ∧
        SameOutside st.data.dmem s.data.dmem (InRange (cellOf D c) scratchCellBytes) ∧
        s.data.df = false ∧ ScratchAt s.data.dmem (cellOf D c) line ∧ s.pc = retOf m0 ∧
        rspOf s.data = rspOf m0 + 8#64 ∧ ∀ r, calleeSaved r = true → reg s.data r = reg m0 r) st := by
  have hap : Apart (fr m0 0) 248 (cellOf D c) scratchCellBytes := C.frame_apart (by decide) fun q => C.cell_stk
  have hwf : (wenv st.data [(fr m0 0, 248), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0).WFRo :=
    wenv_wf2 C.frame_reg ⟨C.cell_map, C.cell_nw⟩ hap
  have fl : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ headW x m0 (cellOf D c) →
      (wenv st.data [(fr m0 0, 248), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0).load 0 o 8 = v :=
    fun h => hF.load rfl h
  have hm : Match (wenv st.data [(fr m0 0, 248), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0) sX st.data := by
    have h : Match (wenv st.data [(fr m0 0, 248), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0)
        (initRo [] [248, 40] [(.rsp, .ptr 0 8)] [] [] [(.load 0 16 8, 1, 0)]) st.data := by
      refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
      · show reg st.data .rsp = fr m0 0 + BitVec.ofInt 64 8
        exact hrsp.trans (fr_add m0 0 8).symm
      · exact (fl (o := 16) (v := cellOf D c) (by simp [headW])).trans (ofInt_zero _)
    refine h.withKnownBytes (r := 0) (off := 15) (n := 1) (v := .lit 2) fun j hj => ?_
    obtain rfl : j = 0 := by omega
    show st.data.dmem.get? (fr m0 0 + BitVec.ofNat 64 15) = some (Sym.byteOf (BitVec.ofNat 64 2) 0)
    rw [fr_add, hflag]
    decide
  -- the flag that the code writes is 0
  have lflag : (Sym.bin .add .W64 (.load 1 0 8) (.lit 1)).eval
      (wenv st.data [(fr m0 0, 248), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0) = BitVec.ofNat 64 0 := by
    have e : (wenv st.data [(fr m0 0, 248), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0).load 1 0 8 =
        BitVec.ofNat 64 (2 ^ 64 - 1) := ProverX64V3Clmul.Trace.eval_load (by
      show WordAt st.data.dmem (cellOf D c + BitVec.ofNat 64 0) 8 (2 ^ 64 - 1)
      rw [BitVec.add_zero]
      exact hscr.1)
    show BinOp.apply .add .W64 (Env.load _ 1 0 8) (BitVec.ofNat 64 1) = _
    rw [ProverX64V3Clmul.Trace.add_apply, e]
    decide
  obtain ⟨hmem, hin1, r1⟩ := wX_ok
  refine go C.at_.code wX hwf ⟨trivial, trivial⟩ (fun p hp q hq => ?_) (fun r p hp _ q hq => ?_) hpc hm ⟨?_, trivial⟩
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
  · rintro s ⟨hm', -, hpc'⟩
    have hb1 : (wenv st.data [(fr m0 0, 248), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0).regions[1]? =
        some (cellOf D c, scratchCellBytes) := rfl
    have hk : Kept st.data.dmem s.data.dmem := hm'.kept_ro hwf
    refine .done _ ⟨hk, fun q hq => ?_, hm'.df.trans hdf, ScratchF.scratchAt (len := len) ?_, ?_, ?_, fun r hr => ?_⟩
    · refine ProverX64V3Clmul.Trace.get?_of_unwritten (rs := [1]) hm' hwf hin1 fun r hr b sz hb hin => hq ?_
      obtain rfl := List.mem_singleton.mp hr
      rw [hb1] at hb
      cases hb
      exact hin
    · refine hscr.setFlag hk (R := fun q => s.data.dmem.get? q ≠ st.data.dmem.get? q)
        (fun q hq => Classical.not_not.mp hq) (fun j h8 hj hne => hne ?_) ?_
      · refine ProverX64V3Clmul.Ntt.GatheredRun.keep_byte (ws := [(0, 8)]) hm' hb1 (by rw [hmem]; decide) hj ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro ab rfl
        simp only
        omega
      · have h := ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm'.bytesAt_write hb1 (o := 0) (by decide)
          (ProverX64V3Clmul.Runtime.wroteAt_get (r := 1) (n := 8) (v := .bin .add .W64 (.load 1 0 8) (.lit 1))
            (by rw [hmem]; decide)))
        rw [lflag, BitVec.add_zero] at h
        exact h
    · rw [hpc']
      show Int64.ofBitVec (Env.load _ 0 240 8) = _
      refine ProverX64V3Clmul.Ntt.HandOver.ret_load ?_ hF.ret fun j hj => ?_
      · show fr m0 0 + BitVec.ofNat 64 240 = _
        rw [fr_add]
        exact fr_top m0
      · rw [← hF.ret j hj]
        have h := C.stk_map (C.fr_stk (o := 240 + j) (by omega))
        rwa [← fr_add, fr_top] at h
    · refine (regs_get hm' r1 (r := .rsp) (v := .ptr 0 248) (by simp)).trans ?_
      show fr m0 0 + BitVec.ofNat 64 248 = _
      rw [fr_add, show 0 + 248 = 240 + 8 from rfl, ← fr_add, fr_top]
    · have l : ∀ {r : Reg64} {o : Nat}, (r, Sym.load 0 o 8) ∈ [(Reg64.rsp, Sym.ptr 0 248), (.rbx, .load 0 192 8),
          (.r12, .load 0 200 8), (.r13, .load 0 208 8), (.r14, .load 0 216 8), (.r15, .load 0 224 8),
          (.rbp, .load 0 232 8)] → (o, reg m0 r) ∈ headW x m0 (cellOf D c) → reg s.data r = reg m0 r :=
        fun h1 h2 => (regs_get hm' r1 h1).trans (fl h2)
      cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
      · exact l (o := 192) (by simp) (by simp [headW, proW])
      · exact l (o := 232) (by simp) (by simp [headW, proW])
      · exact l (o := 200) (by simp) (by simp [headW, proW])
      · exact l (o := 208) (by simp) (by simp [headW, proW])
      · exact l (o := 216) (by simp) (by simp [headW, proW])
      · exact l (o := 224) (by simp) (by simp [headW, proW])

end

end

#guard_axioms seg0_enter
#guard_axioms end_run

end ProverX64V3Clmul.Ntt.DeepMsg
