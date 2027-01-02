module

public import ProverX64V3Clmul.Ntt.Rebuild.Tasks
public import ProverX64V3Clmul.Ntt.Rebuild.Entry
public import ProverX64V3Clmul.Ntt.Rebuild.Regrow
public import ProverX64V3Clmul.Ntt.Rebuild.Resize
public import ProverX64V3Clmul.Ntt.GatheredRun.GrowStates
public import ProverAsm.Runtime.X64.LoneClaim
public import ProverAsm.Runtime.X64.LoneDisp
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `Rebuild::run`'s closure: the job

- `run_start`, `run_end`: from the lines ready to the first batch, and from the last one to the return.
- `last_seg`: the last segment: the resize, the loops, the return.
- `RbAtB.stable`: a boundary holds wherever the claim's stack and its scratch agree.
- `localJob`: **the job of `Rebuild::run` is a `LocalJob`**. `lone_claim`:
    the claim of all batches on the caller's thread.
-/

namespace ProverX64V3Clmul.Ntt.Rebuild

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverX64V3Clmul.Ntt.GatheredRun (regsOk toRun reserveSym keep_byte scratchF_congr lines_words reserve_at Bare
  lineTok_pos lineTok_zero live_apart wf3 apart_of lines_mapped mid_stable)
open ProverX64V3Clmul.Ntt.Deep
open ProverX64V3Clmul.Ntt.RunClosure02 (code)
open ProverAsm.Witness.X64.Tramp (Copied)
open LeanVM.Parameters ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.GatheredRun (lanesOf layersWide lanes_ofFn layers_lane runLayersTables_pos nttEvals_pos)
open ProverAsm.Commit.X64.RunLayers.Wide (RunLayersLivePre RunLayersLivePost LiveRd)

open ProverX64V3Clmul.Ntt.BuiltRows (rtCall_mono free_mono)

set_option Elab.async false

public section

section
variable [Host] {D : Disp} {x : RbArgs} {k ka kf kr kl N0 : Nat} {c : Claim} {m0 : MachineData} {γ : Ghost}
  {d : DataMem} {st s : MachineState} {t e n : Nat} {line : BitVec 64 × Nat} {len : Nat} {sv : Reg64 → BitVec 64}
  {nc q : BitVec 64}
  {tk : List (BitVec 64 × Nat)} {M d0 : DataMem} {len : Nat}

/-! ## The start and the end -/

/-- **From the lines ready to the claim's first batch.** -/
theorem run_start (C : Cx D x k ka kf kr kl N0 c m0 γ st.data.dmem) (htok : γ.tok c.worker = lineTok line)
    (Z : Sized k x m0 (cellOf D c) line len st) :
    Eventually (step1Acc (Rd1 D x c m0 γ) (Wr1 D x c m0 γ) Host.exe)
      (BatAt D x k ka kf kr kl N0 c m0 γ line len st.data.dmem c.start) st := by
  have hle := Z.scr.2.2.2.1.2
  have hlnw : line.1.toNat + 64 * line.2 ≤ 2 ^ 64 := Z.scr.2.2.2.2.2.2.1
  have hen := Z.enough
  have hwe : x.words = x.rows * 128 := rfl
  have hw62 := C.at_.shape.words_le
  have hrp := C.at_.shape.rows_pos
  have hlt := C.co.1
  have hstop : c.stop < 2 ^ 64 := by rw [← C.pre.hi]; exact (reg m0 .rdx).isLt
  have hrs : ∀ p ∈ [(cellOf D c, scratchCellBytes)], RoReg D x c m0 γ st.data.dmem p := fun p hp => by
    rw [List.mem_singleton.mp hp]
    exact C.ro_cell
  have hro : ∀ r, 0 < r → r ≤ [(cellOf D c, scratchCellBytes)].length → r ∈ [1] := fun r h1 h2 => by
    simp only [List.length_cons, List.length_nil] at h2
    rw [List.mem_singleton]
    omega
  obtain ⟨E, hE⟩ : ∃ E, E = wenv st.data ((fr m0 0, 328) :: [(cellOf D c, scratchCellBytes)]) [1] (fun _ => 0) 0 :=
    ⟨_, rfl⟩
  have hwf : E.WFRo := hE ▸ wf_ro C.stk_fr hrs hro
  have hE0 : E.mem0 = st.data.dmem := by rw [hE]; rfl
  have hdE : E.df = st.data.df := by rw [hE]; rfl
  have hv : ∀ r, E.regs r = reg st.data r := fun r => by rw [hE]; rfl
  have hb0 : E.regions[0]? = some (fr m0 0, 0 + 328) := by rw [hE]; rfl
  have fl : ∀ {o' : Nat} {v : BitVec 64}, (o', v) ∈ capW x m0 (cellOf D c) → E.load 0 o' 8 = v := fun h => by
    rw [hE]
    exact Z.frame.load rfl h
  have f1 : E.load 0 56 8 = BitVec.ofNat 64 c.start := by
    rw [← C.pre.start]
    exact fl (by simp [capW, headW])
  have f2 : E.load 0 72 8 = BitVec.ofNat 64 c.stop := by
    rw [← C.pre.stop]
    exact fl (by simp [capW, headW, proW])
  have f3 : E.load 0 64 8 = x.self := fl (by simp [capW, headW, proW])
  have g1 : E.load 1 16 8 = line.1 := by
    rw [hE]
    exact load_addr Z.scr.2.2.1
  have ebx : (Sym.reg .rbx).eval E = BitVec.ofNat 64 x.words := (hv _).trans Z.task.rbx
  have e13 : (Sym.reg .r13).eval E = BitVec.ofNat 64 (8 * len) := (hv _).trans Z.r13
  have estg : stageV.eval E = BitVec.ofNat 64 (x.rows * 64) := by
    rw [Nat.mul_comm]
    exact ProverX64V3Clmul.Ntt.Transpose.shl6_eval (v := .reg .rbp) ((hv _).trans Z.task.rbp)
  have hc1 : (cMoreV (.reg .rbx) (.reg .r13)).eval E = false :=
    (cMoreV_eval ebx e13 (by omega) (by omega)).trans (decide_eq_false (by omega))
  have hc2 : (cMoreV stageV (.reg .rbx)).eval E = false :=
    (cMoreV_eval estg ebx (by omega) (by omega)).trans (decide_eq_false (by omega))
  have hc3 : cIdleV.eval E = false := by
    show (!(low .W64 (E.load 0 56 8)).ult (low .W64 (E.load 0 72 8))) = false
    rw [low_W64, low_W64, f1, f2]
    show (!decide ((BitVec.ofNat 64 c.start).toNat < (BitVec.ofNat 64 c.stop).toNat)) = false
    rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt hstop, decide_eq_true hlt]
    rfl
  have hm : Match E sG st.data := by
    rw [hE]
    exact match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨Z.rsp.trans (fr_add m0 0 8).symm, Z.r14.trans (ofInt_zero _), trivial⟩
      trivial trivial trivial
  have r8 : (Sym.ptr 0 8).eval E = fr m0 8 := by
    rw [hE]
    exact fr_add m0 0 8
  obtain ⟨S0, S1, S2, S3, hw, ok, hr⟩ := wG_ok
  have fin : ∀ s : MachineState, Match E S3 s.data → s.pc = Host.addrOf (k + 104) →
      BatAt D x k ka kf kr kl N0 c m0 γ line len st.data.dmem c.start s := by
    intro s hm' hpc'
    obtain ⟨u1, u2, u3⟩ := leaf_frame (s := 0) hm' hwf (fun u => by rw [fr_add, Nat.zero_add, Nat.zero_add]) hb0 ok
      (by rw [hE0]; exact Z.frame) (nw := [(48, BitVec.ofNat 64 (x.rows * 64)), (88, line.1), (104, x.scr line.1),
        (128, x.self + 24#64)]) (fun n hn => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl | rfl | rfl
        · exact ⟨(48, stageV), by simp [runWs], rfl, estg⟩
        · exact ⟨(88, .load 1 16 8), by simp [runWs], rfl, g1⟩
        · refine ⟨(104, .bin .add .W64 (.load 1 16 8) (.bin .mul .W64 stageV (.lit 8))), by simp [runWs], rfl, ?_⟩
          show BinOp.apply .add .W64 (E.load 1 16 8) (BinOp.apply .mul .W64 (stageV.eval E) (BitVec.ofNat 64 8)) = _
          rw [g1, estg, ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.add_apply, Nat.mul_comm]
          rfl
        · refine ⟨(128, .bin .add .W64 (.lit 24) (.load 0 64 8)), by simp [runWs], rfl, ?_⟩
          show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (E.load 0 64 8) = _
          rw [f3, ProverX64V3Clmul.Trace.add_apply, BitVec.add_comm]) (fun v hv => .inr (by
        simp only [runWs, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> simp)) rfl
    rw [hE0] at u2 u3
    have hs : SameOutside st.data.dmem s.data.dmem (scratchRet m0 D.S) := u3.mono fun q hq => C.frame_stk hq
    have hs1 : SameOutside st.data.dmem s.data.dmem (Wr1 D x c m0 γ) := hs.mono fun q hq => wr1_stk hq
    refine ⟨hpc', C.move1 u2 hs1, (regs_get hm' hr (r := .rsp) (v := .ptr 0 8) (by simp)).trans r8,
      hm'.df.trans (hdE.trans Z.df), u1.sub fun w hw => ?_, scratchF_congr Z.scr (fun q hq => hs q (C.cell_stk hq))
        fun a ha => u2 _ (Z.scr.2.2.2.2.2.2.2.1 a ha), hen, htok, fun r _ l _ hp => ?_, u2, hs1⟩
    · simp only [bodyW, restW, capW, headW, List.cons_append, List.nil_append, List.mem_cons] at hw ⊢
      rw [C.pre.start]
      rcases hw with h | h | h | h | h | h | h
      · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr (.inl h))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr h)))))
    · exfalso
      unfold Prog at hp
      generalize r / 2 ^ x.ls = a at hp
      generalize r % 2 ^ x.ls = b at hp
      omega
  have hpc := Z.pc
  subst hE
  refine go C.at_.code hw hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ (rd_ro C.stk_fr hrs) (wr_ro C.stk_fr hro)
    hpc hm ⟨?_, ?_, ?_, ?_, trivial⟩
  · rintro s ⟨-, ⟨h1, -⟩, -⟩
    exact absurd (hc1.symm.trans h1) (by decide)
  · rintro s ⟨-, ⟨h1, -⟩, -⟩
    exact absurd (hc2.symm.trans h1) (by decide)
  · rintro s ⟨-, ⟨h1, -⟩, -⟩
    exact absurd (hc3.symm.trans h1) (by decide)
  · rintro s ⟨hm', -, hpc'⟩
    exact .done _ (fin s hm' hpc')

/-- **The claim's end**, from the memory `d0` of its last segment. -/
structure Ended (D : Disp) (x : RbArgs) (c : Claim) (m0 : MachineData) (γ : Ghost) (d0 : DataMem) (s : MachineState) :
    Prop where
  kept : Kept d0 s.data.dmem
  same : SameOutside d0 s.data.dmem (Wr1 D x c m0 γ)
  df : s.data.df = false
  fin : RbFin D c m0 (γ.tok c.worker) s
  rows : x.Q c [] s.data.dmem

/-- **From the last batch to the return**: the borrow is given back. -/
theorem run_end (hpc : st.pc = Host.addrOf (k + 575)) (h14 : reg st.data .r14 = cellOf D c)
    (H : Loop D x k ka kf kr kl N0 c m0 γ line len d0 (bodyW x m0 (cellOf D c) line.1 c.stop) c.stop 0 0 0 st.data) :
    Eventually (step1Acc (Rd1 D x c m0 γ) (Wr1 D x c m0 γ) Host.exe) (Ended D x c m0 γ d0) st := by
  have C := H.cx
  have hscr := H.scr
  have hF := H.frame
  have hap : Apart (fr m0 0) 328 (cellOf D c) scratchCellBytes := C.frame_apart (by decide) fun q => C.cell_stk
  have hwf : (wenv st.data [(fr m0 0, 328), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0).WFRo :=
    wenv_wf2 C.frame_reg ⟨C.cell_map, C.cell_nw⟩ hap
  have fl : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ bodyW x m0 (cellOf D c) line.1 c.stop →
      (wenv st.data [(fr m0 0, 328), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0).load 0 o 8 = v :=
    fun h => hF.load rfl h
  have hm : Match (wenv st.data [(fr m0 0, 328), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0) sX st.data :=
    match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨H.rsp.trans (fr_add m0 0 8).symm, h14.trans (ofInt_zero _), trivial⟩ trivial
      trivial trivial
  -- the flag that the code writes is 0
  have lflag : (Sym.bin .add .W64 (.load 1 0 8) (.lit 1)).eval
      (wenv st.data [(fr m0 0, 328), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0) = BitVec.ofNat 64 0 := by
    have e : (wenv st.data [(fr m0 0, 328), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0).load 1 0 8 =
        BitVec.ofNat 64 (2 ^ 64 - 1) := ProverX64V3Clmul.Trace.eval_load (by
      show WordAt st.data.dmem (cellOf D c + BitVec.ofNat 64 0) 8 (2 ^ 64 - 1)
      rw [BitVec.add_zero]
      exact hscr.1)
    show BinOp.apply .add .W64 (Env.load _ 1 0 8) (BitVec.ofNat 64 1) = _
    rw [ProverX64V3Clmul.Trace.add_apply, e]
    decide
  obtain ⟨S0, hw, hmem, hin1, r1⟩ := wX_ok
  refine go C.at_.code hw hwf ⟨trivial, trivial⟩ (fun p hp q hq => ?_) (fun r p hp _ q hq => ?_) hpc hm ⟨?_, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact rd1_wr (wr1_stk (C.frame_stk hq))
    · exact rd1_wr (wr_lift (jWr_cell hq))
  · rcases r with _ | _ | r
    · cases hp
      exact wr1_stk (C.frame_stk hq)
    · cases hp
      exact wr_lift (jWr_cell hq)
    · simp at hp
  rintro s ⟨hm', -, hpc'⟩
  have hb1 : (wenv st.data [(fr m0 0, 328), (cellOf D c, scratchCellBytes)] [] (fun _ => 0) 0).regions[1]? =
      some (cellOf D c, scratchCellBytes) := rfl
  have hk : Kept st.data.dmem s.data.dmem := hm'.kept_ro hwf
  have hs : SameOutside st.data.dmem s.data.dmem (InRange (cellOf D c) scratchCellBytes) := fun q hq => by
    refine ProverX64V3Clmul.Trace.get?_of_unwritten (rs := [1]) hm' hwf hin1 fun r hr b sz hb hin => hq ?_
    obtain rfl := List.mem_singleton.mp hr
    rw [hb1] at hb
    cases hb
    exact hin
  have hline : ScratchAt s.data.dmem (cellOf D c) line := by
    refine ScratchF.scratchAt (len := len) (hscr.setFlag hk (R := fun q => s.data.dmem.get? q ≠ st.data.dmem.get? q)
      (fun q hq => Classical.not_not.mp hq) (fun j h8 hj hne => hne ?_) ?_)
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
  refine .done _ ⟨fun q hq => hk q (H.kept q hq), fun q hq => (hs q fun h => hq (wr_lift (jWr_cell h))).trans
    (H.same q hq), hm'.df.trans H.df, ⟨?_, ?_, fun r hr => ?_, line, hline, H.tok⟩, rfl, fun r hr h1 h2 l hl u hu =>
      (hs _ fun h => ?_).trans (H.held r hr l hl ⟨h1, .inl h2⟩ u hu)⟩
  · rw [hpc']
    show Int64.ofBitVec (Env.load _ 0 320 8) = _
    refine ProverX64V3Clmul.Ntt.HandOver.ret_load ?_ hF.ret fun j hj => ?_
    · show fr m0 0 + BitVec.ofNat 64 320 = _
      rw [fr_add]
      exact fr_top m0
    · rw [← hF.ret j hj]
      have h := C.stk_map (C.fr_stk (o := 320 + j) (by omega))
      rwa [← fr_add, fr_top] at h
  · refine (regs_get hm' r1 (r := .rsp) (v := .ptr 0 328) (by simp)).trans ?_
    show fr m0 0 + BitVec.ofNat 64 328 = _
    rw [fr_add, show 0 + 328 = 320 + 8 from rfl, ← fr_add, fr_top]
  · have l : ∀ {r : Reg64} {o : Nat}, (r, Sym.load 0 o 8) ∈ ([(.rsp, .ptr 0 328), (.rbx, .load 0 272 8),
        (.r12, .load 0 280 8), (.r13, .load 0 288 8), (.r14, .load 0 296 8), (.r15, .load 0 304 8),
        (.rbp, .load 0 312 8)] : List (Reg64 × Sym)) → (o, reg m0 r) ∈ bodyW x m0 (cellOf D c) line.1 c.stop →
        reg s.data r = reg m0 r := fun h1 h2 => (regs_get hm' r1 h1).trans (fl h2)
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact l (o := 272) (by simp) (by simp [bodyW, restW, proW])
    · exact l (o := 312) (by simp) (by simp [bodyW, restW, proW])
    · exact l (o := 280) (by simp) (by simp [bodyW, restW, proW])
    · exact l (o := 288) (by simp) (by simp [bodyW, restW, proW])
    · exact l (o := 296) (by simp) (by simp [bodyW, restW, proW])
    · exact l (o := 304) (by simp) (by simp [bodyW, restW, proW])
  · rw [ProverAsm.Commit.X64.Keep.length_toBytes] at hu
    exact (C.at_.outU (row_in hr (word_in hl hu))).2.2.2.2.2 _ C.co.2.2 h

/-- Steps within more bytes. -/
theorem run_lift {P : MachineState → Prop}
    (h : Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ)) P st) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd1 D x c m0 γ) (Wr1 D x c m0 γ)) P st :=
  Eventually.of_imp (fun _ _ h => runStepIn_mono (fun _ => rd_lift) (fun _ => wr_lift) h) h

/-- **The last segment**: from the lines ready to the claim's return. -/
theorem last_seg (C : Cx D x k ka kf kr kl N0 c m0 γ st.data.dmem) (h : At4 k ka kf D x c m0 (γ.tok c.worker) st) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd1 D x c m0 γ) (Wr1 D x c m0 γ))
        (fun s => D.stop s ∨ Ended D x c m0 γ st.data.dmem s) st := by
  refine (run_lift (ready_run C h)).bindR fun s1 ⟨a1, a2, line, len, ht, R⟩ => ?_
  have C1 := C.move a1 a2
  refine (run_lift (resize_run C1 ht R)).bindR fun s2 ⟨b1, b2, len, Z⟩ => ?_
  have C2 := C1.move b1 b2
  refine (toRun (run_start C2 ht Z)).bindR fun s3 R3 => ?_
  have hlt := C.co.1
  refine (tasks_run (c.stop - c.start - 1) c.start s3 (by omega) (Nat.le_refl _) R3).bindR fun s4 h => ?_
  rcases h with h | ⟨h1, h2, h3⟩
  · exact .done _ (.inl h)
  refine (toRun (run_end h1 h2 h3)).monoR fun s E => .inr ⟨fun q hq => E.kept q (b1 q (a1 q hq)), fun q hq => ?_, E.df,
    E.fin, E.rows⟩
  have h0 : ¬ Wr0 D c m0 γ q := fun h => hq (wr_lift h)
  exact (E.same q hq).trans ((b2 q h0).trans (a2 q h0))

/-! ## Stability -/

omit [Host] in
theorem Rested.stable (h : Rested D c tk d) (hc : ∀ q, InRange (cellOf D c) scratchCellBytes q → M.get? q = d.get? q)
    (hm : ∀ b ∈ tk, Mapped M b.1 b.2) : Rested D c tk M := by
  obtain ⟨line, h1, h2⟩ := h
  exact ⟨line, LocalJob.scratchAt_congr h1 hc (lines_mapped fun b hb => hm b (by rwa [h2])), h2⟩

theorem Ready.stable {cell : BitVec 64} (h : Ready k x m0 cell line len st)
    (hf : ∀ o, 8 ≤ o → o < 328 → M.get? (fr m0 o) = st.data.dmem.get? (fr m0 o))
    (hc : ∀ q, InRange cell scratchCellBytes q → M.get? q = st.data.dmem.get? q)
    (hm : Mapped M line.1 (lineBytes * line.2)) : Ready k x m0 cell line len ⟨{ st.data with dmem := M }, st.pc⟩ :=
  ⟨h.rsp, h.df, Frame.cap h.frame hf, scratchF_congr h.scr hc hm, ⟨h.task.rbx, h.task.rbp⟩, h.place⟩

/-- **The place of a claim is stable.** -/
theorem RbAtB.stable (hN : 448 ≤ D.S) (hco : ClaimOf D.T D.job.tasks c) (h : RbAtB k ka kf D x c m0 n tk st)
    (hm : ∀ b ∈ tk, Mapped M b.1 b.2)
    (hag : ∀ q, D.Local q ∨ Scr D.tbs D.off c.worker tk q → M.get? q = st.data.dmem.get? q) :
    RbAtB k ka kf D x c m0 n tk ⟨{ st.data with dmem := M }, st.pc⟩ := by
  obtain ⟨hpre, hdf, h⟩ := h
  have h0 := hpre.stack
  have hst : ∀ q, scratchRet m0 D.S q → M.get? q = st.data.dmem.get? q := fun q hq =>
    hag q (.inl (LocalJob.scratch_local hpre.stk hco hq))
  have hf : ∀ o, 8 ≤ o → o < 328 → M.get? (fr m0 o) = st.data.dmem.get? (fr m0 o) := fun o _ ho =>
    hst _ (fr_stk h0 (by omega) ho)
  have hg : ∀ o, o < 456 → M.get? (gbase m0 + BitVec.ofNat 64 o) =
      st.data.dmem.get? (gbase m0 + BitVec.ofNat 64 o) := fun o ho => hst _ (gbase_stk h0 hN ho)
  have hc : ∀ q, InRange (cellOf D c) scratchCellBytes q → M.get? q = st.data.dmem.get? q := fun q hq =>
    hag q (.inr (.inl hq))
  have hlm : ∀ {line : BitVec 64 × Nat}, tk = lineTok line → Mapped M line.1 (lineBytes * line.2) := fun e =>
    lines_mapped fun b hb => hm b (by rwa [e])
  have w8 : ∀ (o : Nat) (v : BitVec 64), o + 8 ≤ 456 →
      ReservePcsSeg.W8 st.data.dmem (gbase m0 + BitVec.ofNat 64 o) v →
      ReservePcsSeg.W8 M (gbase m0 + BitVec.ofNat 64 o) v := fun o v ho hw => hw.move fun i hi => by
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact hg _ (by omega)
  refine ⟨hpre, hdf, ?_⟩
  match n, h with
  | 0, ⟨h1, h2, h3, h4⟩ =>
    refine ⟨h1, h2, ⟨fun w hw => absurd hw List.not_mem_nil, fun j hj => ?_⟩, Rested.stable h4 hc hm⟩
    have e := hf (320 + j) (by omega) (by omega)
    rw [← fr_add, fr_top] at e
    exact e.trans (h3.ret j hj)
  | 1, ⟨h1, h2, h3, h4, h5, h6⟩ => exact ⟨Rested.stable h1 hc hm, h2, h3, h4, h5, Frame.head h6 hf⟩
  | 2, ⟨h1, h2, h3, h4, h5, h6⟩ => exact ⟨Rested.stable h1 hc hm, h2, h3, h4, h5, Frame.head h6 hf⟩
  | 3, ⟨line, len, h⟩ =>
    refine ⟨line, len, ?_⟩
    rcases h with ⟨ht, R⟩ | ⟨sv, nc, A, F, h⟩
    · exact .inl ⟨ht, R.stable hf hc (hlm ht)⟩
    · have hln : Mapped M line.1 (lineBytes * line.2) := lines_mapped fun b hb => hm b (by
        rcases h with ⟨ht, -⟩ | ⟨q, ht, -⟩
        · rwa [ht]
        · rw [ht]
          exact List.mem_cons_of_mem _ hb)
      refine .inr ⟨sv, nc, ⟨A.rsp, scratchF_congr A.scr hc hln, A.nums, ?_⟩, Frame.cap F hf, ?_⟩
      · rcases A.place with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
        · exact .inl ⟨h1, h2, mid_stable h3 fun o _ ho => hg o (by omega)⟩
        · exact .inr ⟨h1, h2, mid_stable h3 fun o _ ho => hg o (by omega), w8 24 _ (by decide) h4⟩
      · exact h.imp id fun ⟨q, h1, h2, h3, h4⟩ => ⟨q, h1, h2, w8 16 _ (by decide) h3, h4⟩
  | 4, h =>
    rcases h with ⟨line, len, ht, R⟩ | ⟨line, len, sv, nc, q, ht, F, G⟩
    · exact .inl ⟨line, len, ht, R.stable hf hc (hlm ht)⟩
    · exact .inr ⟨line, len, sv, nc, q, ht, ⟨F.pc, F.rsp, F.bare.congr hc, F.nums,
        mid_stable F.mid fun o _ ho => hg o (by omega), F.align⟩, Frame.cap G hf⟩
  | n + 5, ⟨h1, h2, h3, h4⟩ => exact ⟨h1, h2, h3, Rested.stable h4 hc hm⟩

/-! ## The job -/

/-- **The end of a segment with writes in the rows built**, with the same ghost state. -/
theorem Cx.here1 (C : Cx D x k ka kf kr kl N0 c m0 γ st.data.dmem) (E : Ended D x c m0 γ st.data.dmem s) :
    SegPost D True False x.W x.Q segs (RbBd k ka kf D x) c m0 4 γ st (fun _ => False) s := by
  have hhole : ∀ p, InHole p → (st.data.dmem.get? p).isNone → (s.data.dmem.get? p).isNone := fun p _ hn => by
    rw [E.same p fun h => not_isSome hn (C.facts1 h).2.1]
    exact hn
  refine ⟨γ, [], ⟨⟨C.pre, E.df, E.fin⟩, fun q hq => (E.same q (C.off_foot1 hq)).trans (C.words q hq)⟩,
    (C.move1 E.kept E.same).ghost, ⟨fun q _ hq => E.kept q hq, fun _ _ => rfl, fun _ hb => .inl hb,
    fun _ hq => .inl hq, fun _ hb hn => absurd hb hn, fun _ hb => .inl hb, fun _ hq => .inl hq, rfl, rfl⟩,
    fun _ h => h.elim, fun h => absurd trivial h, fun h => h.elim, fun _ hq => .inl hq,
    fun b hb h => .inr (h.resolve_left fun h => h hb), fun _ h => absurd h List.not_mem_nil, hhole,
    fun q hq => E.same q fun h => hq (.inl ⟨h, (C.facts1 h).1⟩), ?_⟩
  rw [ite_eq_left (show 4 + 1 = segs c from rfl)]
  exact E.rows

/-- A segment's end, with the boundary by its number. -/
theorem post_mono {B B' : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop}
    {fr : BitVec 64 → Prop} (hB : ∀ tk s, B c m0 (e + 1) tk s → B' c m0 (e + 1) tk s)
    (h : Post0 D B c m0 e γ st fr s) : Post0 D B' c m0 e γ st fr s := by
  obtain ⟨γ', bs, h1, h2⟩ := h
  exact ⟨γ', bs, hB _ _ h1, h2⟩

/-- **The walk of the job's segments.** -/
theorem walk_seg (C : Cx D x k ka kf kr kl N0 c m0 γ st.data.dmem) (hn : e < segs c)
    (hB : RbBd k ka kf D x c m0 e (γ.tok c.worker) st) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd1 D x c m0 γ) (Wr1 D x c m0 γ))
      (fun s => D.stop s ∨ SegPost D True False x.W x.Q segs (RbBd k ka kf D x) c m0 e γ st (fun _ => False) s ∨
        FreeIn (D.rt.at γ.rt) (Rd1 D x c m0 γ) (Wr1 D x c m0 γ) s
          (SegPost D True False x.W x.Q segs (RbBd k ka kf D x) c m0 e γ st) ∨
        ReallocIn (D.rt.at γ.rt) (Rd1 D x c m0 γ) (Wr1 D x c m0 γ) s
          (SegPost D True False x.W x.Q segs (RbBd k ka kf D x) c m0 e γ st) ∨
        RtCallIn (D.rt.at γ.rt) (D.tbs c.worker) (Rd1 D x c m0 γ) (Wr1 D x c m0 γ) D.stop s
          (SegPost D True False x.W x.Q segs (RbBd k ka kf D x) c m0 e γ st fun _ => False)) st := by
  obtain ⟨⟨-, hdf, hat⟩, -⟩ := hB
  have hn : e < 5 := hn
  match e, hat with
  | 0, ⟨h1, h2, h3, h4⟩ =>
    have go : ∀ fr s, Post0 D (Loc D x (At1 k D x)) c m0 0 γ st fr s →
        SegPost D True False x.W x.Q segs (RbBd k ka kf D x) c m0 0 γ st fr s := fun fr s h =>
      lift C rfl (by decide) (post_mono (fun _ _ h => h) h)
    exact (run_lift (entry_seg C h1 h2 hdf h3 h4)).monoR fun s h => .inr (.inr (.inr (.inr
      (rtCall_mono (fun _ => rd_lift) (fun _ => wr_lift) (go _) h))))
  | 1, h =>
    have go : ∀ fr s, Post0 D (Loc D x (At2 k D x)) c m0 1 γ st fr s →
        SegPost D True False x.W x.Q segs (RbBd k ka kf D x) c m0 1 γ st fr s := fun fr s h =>
      lift C rfl (by decide) (post_mono (fun _ _ h => h) h)
    exact (run_lift (tls_seg C hdf h)).monoR fun s h => .inr (h.imp (go _ s) fun h => .inr (.inr
      (rtCall_mono (fun _ => rd_lift) (fun _ => wr_lift) (go _) h)))
  | 2, h =>
    have go : ∀ fr s, Post0 D (Loc D x (At3 k ka kf D x)) c m0 2 γ st fr s →
        SegPost D True False x.W x.Q segs (RbBd k ka kf D x) c m0 2 γ st fr s := fun fr s h =>
      lift C rfl (by decide) (post_mono (fun _ _ h => h) h)
    exact (run_lift (borrow_seg C hdf h)).monoR fun s h => h.imp_right fun h => h.imp (go _ s) fun h => .inr (.inr
      (rtCall_mono (fun _ => rd_lift) (fun _ => wr_lift) (go _) h))
  | 3, h =>
    have go : ∀ fr s, Post0 D (Loc D x (At4 k ka kf D x)) c m0 3 γ st fr s →
        SegPost D True False x.W x.Q segs (RbBd k ka kf D x) c m0 3 γ st fr s := fun fr s h =>
      lift C rfl (by decide) (post_mono (fun _ _ h => h) h)
    exact (run_lift (grow_seg C h)).monoR fun s h => h.imp_right fun h => h.imp (go _ s) fun h => .inl
      (free_mono (fun _ => rd_lift) (fun _ => wr_lift) go h)
  | 4, h => exact (last_seg C h).monoR fun s h => h.imp_right fun h => .inl (C.here1 h)
  | n + 5, _ => omega

omit [Host] in
/-- A byte is in one row. -/
theorem row_one (hnw : NoWrap x.out (8 * (x.outRows * x.n))) {r r' : Nat} (hr : r < x.outRows) (hr' : r' < x.outRows)
    (h : InRange (x.rowAt r) (8 * x.n) q) (h' : InRange (x.rowAt r') (8 * x.n) q) : r = r' := by
  have hnw : x.out.toNat + 8 * (x.outRows * x.n) ≤ 2 ^ 64 := hnw
  have h0 : 0 < x.n := Nat.pos_of_ne_zero fun h0 => by
    rw [h0] at h
    exact Nat.not_lt_zero _ h
  have m := Nat.mul_le_mul_right x.n hr
  have m' := Nat.mul_le_mul_right x.n hr'
  rw [Nat.succ_mul] at m m'
  have e : (x.rowAt r).toNat = x.out.toNat + 8 * (r * x.n) := toNat_add_ofNat _ _ (by omega)
  have e' : (x.rowAt r').toNat = x.out.toNat + 8 * (r' * x.n) := toNat_add_ofNat _ _ (by omega)
  rw [NativeRustcX64.Sym.inRange_iff (by omega), e] at h
  rw [NativeRustcX64.Sym.inRange_iff (by omega), e'] at h'
  rcases Nat.lt_trichotomy r r' with hlt | rfl | hlt
  · have := Nat.mul_le_mul_right x.n hlt
    rw [Nat.succ_mul] at this
    omega
  · rfl
  · have := Nat.mul_le_mul_right x.n hlt
    rw [Nat.succ_mul] at this
    omega

/-- The site's facts do not name the cause of a refused request. -/
theorem _root_.ProverX64V3Clmul.Ntt.Rebuild.RbAt.because (h : RbAt D x k ka kf kr kl N0) (short : Prop) (hs : ∀ st, @ClaimStop (Host.because short) (@ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls (Host.because short) kf) st → D.stop st) : @RbAt (Host.because short) D x k ka kf kr kl N0 := by
  because_of h at short

/-- **The job of `Rebuild::run` is a `LocalJob`**: its claims share what they read,
    and each claim leaves the rows of its
batches in the rows built. -/
theorem localJob (h : RbAt D x k ka kf kr kl N0) :
    LocalJob D True False (fun _ => x.R) x.W x.Q segs (RbBd k ka kf D x) where
  pos c := by unfold segs; omega
  apart c c' _ _ hap q hq := by
    refine ⟨fun hq' => ?_, (h.out hq).2.2.2.2.1⟩
    obtain ⟨r, h1, h2, h3, h4⟩ := hq
    obtain ⟨r', h5, h6, h7, h8⟩ := hq'
    obtain rfl := row_one h.outNw h1 h5 h4 h8
    unfold RangesApart at hap
    omega
  bytes c q _ hq := h.bytes q (hq.imp_right fun ⟨_, h1, _, _, h4⟩ => row_in h1 h4)
  fixed c q _ hq := (h.out hq).2.2.2.1
  frame c bs d d' _ hQ hag := ⟨hQ.1, fun r hr h1 h2 l hl u hu => (hag _ (.inr (.inl ⟨r, hr, h1, h2, word_in hl (by
    rwa [ProverAsm.Commit.X64.Keep.length_toBytes] at hu)⟩))).trans (hQ.2 r hr h1 h2 l hl u hu)⟩
  start c m0 tk _ hp hstk _ hm _ hl := by
    obtain ⟨p1, p2, p3, p4, p5, -, -, -, -, p6⟩ := hp
    exact ⟨⟨⟨p1.trans h.data, p2, p3, p4, p5, hstk⟩, p6, rfl, fun _ => rfl,
      ⟨fun w hw => absurd hw List.not_mem_nil, fun _ _ => rfl⟩, hl⟩, fun q hq => hm q (.inl hq)⟩
  stable c m0 n tk st M hco hb hm _ hag := by
    obtain ⟨h1, h2⟩ := hb
    exact ⟨h1.stable (Nat.le_trans (Nat.le_add_left _ _) h.roomRt) hco hm fun q hq => hag q (hq.imp_right fun hq =>
      .inr (.inr hq)), fun q hq => (hag q (.inr (.inl hq))).trans (h2 q hq)⟩
  walk c m0 n γ st hco hn hb hg _ hpl htok _ _ _ _ :=
    walk_seg ⟨h, hco, hb.1.1, hb.2, hpl, htok, hg⟩ hn hb
  done c m0 tk st _ hb := by
    obtain ⟨⟨-, hdf, a, b, r, l⟩, -⟩ := hb
    exact ⟨a, b, r, hdf, l⟩

end

section
variable [Host] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {e : MachineData} {x : RbArgs} {k ka kf kr kl N0 : Nat}

/-- **The claim of all batches on the caller's thread.** -/
theorem lone_claim {Stp : MachineState → Prop} (L : LoneLib rt (tbs 0)) (h : RbAt (loneDisp rt S tbs off job cell σ lines e Stp) x k ka kf kr kl N0)
    (hpos : 0 < job.tasks)
    (hpre : ClaimPre S job cell (fun _ => True) (fun _ => False) (fun _ _ => True) ⟨0, job.tasks, 0⟩ e) (h0 : 0 < T)
    (ht : TlsScratch σ T tbs off lines e.dmem)
    (hoff : ∀ w < T, w ≠ 0 → ∀ q, InRange (scratchCell (tbs w) off) scratchCellBytes q →
      ¬ x.W ⟨0, job.tasks, 0⟩ q ∧ ¬ scratchRet e S q) :
    Eventually (step1 Host.exe) (fun st => Stp st ∨ LoneEnd (loneDisp rt S tbs off job cell σ lines e Stp) T x.W x.Q
      ⟨0, job.tasks, 0⟩ e st) ⟨e, job.entry⟩ :=
  LocalJob.lone (c := ⟨0, job.tasks, 0⟩) (m0 := e) (localJob h) rfl L h.entryOk (fun _ hs => hs)
    ⟨hpos, Nat.le_refl _, Nat.zero_lt_one⟩ hpre rfl (fun hx => hx.elim) rfl h0 ht hoff

end

end

#guard_axioms localJob
#guard_axioms lone_claim

end ProverX64V3Clmul.Ntt.Rebuild
