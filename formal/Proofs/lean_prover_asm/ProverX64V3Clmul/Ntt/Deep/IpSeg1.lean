module

public import ProverX64V3Clmul.Ntt.Deep.IpSeg0
public import ProverX64V3Clmul.Ntt.Deep.IpRows
public import ProverX64V3Clmul.Runtime.RegisterCall
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `DeepPass::in_place`'s closure on the pool, segment 1: from the head to the borrow or to `register`

- `tls_run`: from `__tls_get_addr`'s return to the head: the cell's address in the frame.
- `head_run`: from the head, by a division of 64 or 32 bits, to the borrow (99) or to the call of `register`
  (`Tasked`): the task's rows and its words in the registers and in the frame.
- `seg1`: the segment. A cell in use, a destroyed one, a task past the window and a task with no words have no run.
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

/-- **A task taken**, from the head in the memory `d`: at the borrow, or at the call of `register`. -/
structure Tasked [Host] (k : Nat) (D : Disp) (x : IpArgs) (c : Claim) (m0 : MachineData) (i : Nat) (d : DataMem)
    (st : MachineState) : Prop where
  kept : Kept d st.data.dmem
  same : SameOutside d st.data.dmem (InRange (fr m0 0) 168)
  df : st.data.df = false
  rbx : reg st.data .rbx = cellOf D c
  r12 : reg st.data .r12 = x.a7
  task : Task x i (reg st.data)
  frame : Frame (capW x m0 (cellOf D c)) m0 st.data.dmem
  place : (st.pc = Host.addrOf (k + 99) ∧ rspOf st.data = fr m0 8) ∨
    (st.pc = Kraken.label! regL ∧ retOf st.data = Host.addrOf (k + 229) ∧ rspOf st.data = fr m0 0)

/-- The regions of the head's walk. -/
def headRs (D : Disp) (x : IpArgs) (c : Claim) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(fr m0 0, 168), (x.e, 16), (x.view, 24), (x.clp, 8), (x.cl, 80), (x.a0, 8), (x.a1, 81), (x.a2, 8),
    (cellOf D c, scratchCellBytes)]

/-- The division's results. -/
def divV (x : IpArgs) (j : Nat) : BitVec 64 :=
  if j = 0 then BitVec.ofNat 64 (x.len / x.chunk) else BitVec.ofNat 64 (x.len % x.chunk)

/-- The environment of the head's walk, at the head's machine `d`. -/
def headE [Host] (k : Nat) (D : Disp) (x : IpArgs) (c : Claim) (m0 d : MachineData) : Env :=
  wenv d (headRs D x c m0) [1, 2, 3, 4, 5, 6, 7, 8] (divV x) (Host.addrOf (k + 229)).toBitVec

end

public section

section
variable [Host] {Loc : Type} {D : Disp} {x : IpArgs} {k ka kf kr N0 : Nat} {P : SinkParts Loc} {Bad : BitVec 64 → Prop}
  {c : Claim} {m0 : MachineData} {γ : Ghost} {st : MachineState} {i : Nat}

/-- The code's address of the cell. -/
theorem Cx.cell_eq {d : DataMem} (C : Cx D x k ka kf kr N0 P Bad c m0 γ d) :
    D.tbs c.worker + addrOf scratchDtpoffLabel = cellOf D c := by
  have hd : BitVec.ofNat 64 D.off = addrOf scratchDtpoffLabel := C.at_.dtp
  rw [← hd]
  exact rfl

/-- **From `__tls_get_addr`'s return to the head.** -/
theorem tls_run (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (hpc : st.pc = Host.addrOf (k + 16))
    (hrsp : rspOf st.data = fr m0 8) (hax : reg st.data .rax = D.tbs c.worker)
    (hF : Frame (proW x m0) m0 st.data.dmem) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (fun s => s.pc = Host.addrOf (k + 29) ∧
      rspOf s.data = fr m0 8 ∧ s.data.df = st.data.df ∧ reg s.data .r15 = reg st.data .r15 ∧
      Kept st.data.dmem s.data.dmem ∧ SameOutside st.data.dmem s.data.dmem (InRange (fr m0 0) 168) ∧
      Frame (headW x m0 (cellOf D c)) m0 s.data.dmem) st := by
  have hwf : (wenv st.data [(fr m0 0, 168)] [] (fun _ => 0) 0).WFRo :=
    wenv_wf1 (fun p hp => by rw [List.mem_singleton] at hp; subst hp; exact C.frame_reg)
      (fun r h1 h2 => by simp only [List.length_nil] at h2; omega) fun p hp => absurd hp List.not_mem_nil
  have hm : Match (wenv st.data [(fr m0 0, 168)] [] (fun _ => 0) 0) sT st.data :=
    match_ofMachine_ro ⟨rfl, trivial⟩ ⟨hrsp.trans (fr_add m0 0 8).symm, trivial⟩ trivial trivial trivial
  have hc : cellV.eval (wenv st.data [(fr m0 0, 168)] [] (fun _ => 0) 0) = cellOf D c := by
    show BinOp.apply .add .W64 (reg st.data .rax) (addrOf scratchDtpoffLabel) = _
    rw [ProverX64V3Clmul.Trace.add_apply, hax, C.cell_eq]
  have hc8 : cell8V.eval (wenv st.data [(fr m0 0, 168)] [] (fun _ => 0) 0) = cellOf D c + 8#64 := by
    show BinOp.apply .add .W64 (reg st.data .rax)
      (BinOp.apply .add .W64 (addrOf scratchDtpoffLabel) (BitVec.ofNat 64 8)) = _
    rw [ProverX64V3Clmul.Trace.add_apply, ProverX64V3Clmul.Trace.add_apply, ← BitVec.add_assoc, hax, C.cell_eq]
  obtain ⟨ok, hrs⟩ := wT_ok
  refine go C.at_.code wT hwf ⟨trivial, trivial⟩ (fun p hp q hq => ?_) (fun r p hp _ q hq => ?_) hpc hm ⟨?_, trivial⟩
  · rw [List.mem_singleton] at hp
    subst hp
    exact rd_wr (jWr_stk (C.frame_stk hq))
  · have hp := List.mem_of_getElem? hp
    rw [List.mem_singleton] at hp
    subst hp
    exact jWr_stk (C.frame_stk hq)
  · rintro s ⟨hm', -, hpc'⟩
    obtain ⟨h1, h2, h3, h4⟩ := slots_leaf hm' hwf rfl ok
    refine .done _ ⟨hpc', (regs_get hm' hrs List.mem_cons_self).trans (fr_add m0 0 8), hm'.df,
      regs_get hm' hrs (r := .r15) (v := .reg .r15) (by simp), h1, h2, ?_⟩
    have keep : ∀ o, 40 ≤ o → o < 168 → s.data.dmem.get? (fr m0 o) = st.data.dmem.get? (fr m0 o) := fun o h1 h2 => by
      have h := h4 o h2 (by omega) fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> simp only <;> omega
      rwa [fr_add, Nat.zero_add] at h
    refine ⟨fun w hw => ?_, fun j hj => ?_⟩
    · rcases List.mem_cons.mp hw with rfl | hw
      · have h := h3 (8, cellV) (by simp) (by decide)
        rwa [fr_add, hc] at h
      rcases List.mem_cons.mp hw with rfl | hw
      · have h := h3 (32, cell8V) (by simp) (by decide)
        rwa [fr_add, hc8] at h
      · refine (hF.words w hw).of_agree fun j hj => ?_
        have hb : 96 ≤ w.1 ∧ w.1 + 8 ≤ 160 := by
          simp only [proW, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        rw [fr_add]
        exact keep _ (by omega) (by omega)
    · have h := keep (160 + j) (by omega) (by omega)
      rw [← fr_add, fr_top] at h
      exact h.trans (hF.ret j hj)

/-! ## The head -/

/-- The regions of the head's walk in the job's. -/
theorem headRs_mem {p : BitVec 64 × Nat} (hp : p ∈ headRs D x c m0) :
    p = (fr m0 0, 168) ∨ p = (cellOf D c, scratchCellBytes) ∨ p ∈ x.rs := by
  simp only [headRs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [IpArgs.rs]

theorem Cx.headE_wf (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) : (headE k D x c m0 st.data).WFRo := by
  refine wenv_wf1 (fun p hp => ?_) (fun r h1 h2 => ?_) fun p hp => ?_
  · rcases headRs_mem (D := D) (x := x) (c := c) (m0 := m0) hp with rfl | rfl | hp
    · exact C.frame_reg
    · exact ⟨C.cell_map, C.cell_nw⟩
    · exact (C.region hp).1
  · simp only [List.length_cons, List.length_nil] at h2
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · have hn : 0 < p.2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [scratchCellBytes]
    rcases headRs_mem (D := D) (x := x) (c := c) (m0 := m0) (List.mem_cons_of_mem _ hp) with rfl | rfl | hp'
    · refine absurd hp fun hp => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
      rcases hp with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;>
        exact absurd h (by decide)
    · exact C.frame_apart (show 0 < scratchCellBytes by decide) fun q => C.cell_stk
    · exact C.frame_apart hn (C.region hp').2

/-- **The words that the head loads.** -/
structure HeadLoads (D : Disp) (x : IpArgs) (c : Claim) (env : Env) : Prop where
  e : env.load 0 96 8 = x.e
  cell : env.load 0 8 8 = cellOf D c
  clp : env.load 1 0 8 = x.clp
  view : env.load 1 8 8 = x.view
  w : env.load 2 0 8 = x.w
  chunk : env.load 2 8 8 = BitVec.ofNat 64 x.chunk
  len : env.load 2 16 8 = BitVec.ofNat 64 x.len
  cl : env.load 3 0 8 = x.cl
  a0 : env.load 4 0 8 = x.a0
  a1 : env.load 4 8 8 = x.a1
  a2 : env.load 4 16 8 = x.a2
  ntt : env.load 4 24 8 = x.ntt
  a4 : env.load 4 32 8 = x.a4
  a5 : env.load 4 40 8 = x.a5
  a6 : env.load 4 48 8 = x.a6
  a7 : env.load 4 56 8 = x.a7
  a8 : env.load 4 64 8 = x.a8
  a9 : env.load 4 72 8 = x.a9
  first : env.load 5 0 8 = BitVec.ofNat 64 x.ft
  task : env.load 7 0 8 = BitVec.ofNat 64 x.chunk

theorem Cx.head_loads (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem)
    (hF : Frame (headW x m0 (cellOf D c)) m0 st.data.dmem) : HeadLoads D x c (headE k D x c m0 st.data) := by
  have W := C.at_.words
  obtain ⟨-, he0, he8, hc, hv0, hv8, hv16⟩ := W.env
  have ncl : (x.cl, 80) ∈ x.rs := by simp [IpArgs.rs]
  have cap : ∀ {o : Nat} {a : BitVec 64}, (o, a.toNat) ∈ [(0, x.a0.toNat), (8, x.a1.toNat), (16, x.a2.toNat),
      (24, x.ntt.toNat), (32, x.a4.toNat), (40, x.a5.toNat), (48, x.a6.toNat), (56, x.a7.toNat), (64, x.a8.toNat),
      (72, x.a9.toNat)] → o + 8 ≤ 80 → (headE k D x c m0 st.data).load 4 o 8 = a := fun h ho =>
    load_addr (C.word ncl (W.caps _ h) ho)
  exact
    { e := hF.load rfl (by simp [headW, proW])
      cell := hF.load rfl (by simp [headW])
      clp := load_addr (C.word0 (a := x.e) (r := 16) (by simp [IpArgs.rs]) he0 (by decide))
      view := load_addr (C.word (a := x.e) (r := 16) (by simp [IpArgs.rs]) he8 (by decide))
      w := load_addr (C.word0 (a := x.view) (r := 24) (by simp [IpArgs.rs]) hv0 (by decide))
      chunk := ProverX64V3Clmul.Trace.eval_load (C.word (a := x.view) (r := 24) (by simp [IpArgs.rs]) hv8 (by decide))
      len := ProverX64V3Clmul.Trace.eval_load (C.word (a := x.view) (r := 24) (by simp [IpArgs.rs]) hv16 (by decide))
      cl := load_addr (C.word0 (a := x.clp) (r := 8) (by simp [IpArgs.rs]) hc (by decide))
      a0 := cap (by simp) (by decide)
      a1 := cap (by simp) (by decide)
      a2 := cap (by simp) (by decide)
      ntt := cap (by simp) (by decide)
      a4 := cap (by simp) (by decide)
      a5 := cap (by simp) (by decide)
      a6 := cap (by simp) (by decide)
      a7 := cap (by simp) (by decide)
      a8 := cap (by simp) (by decide)
      a9 := cap (by simp) (by decide)
      first := ProverX64V3Clmul.Trace.eval_load
        (C.word0 (a := x.a0) (r := 8) (by simp [IpArgs.rs]) W.first (by decide))
      task := ProverX64V3Clmul.Trace.eval_load
        (C.word0 (a := x.a2) (r := 8) (by simp [IpArgs.rs]) W.task (by decide)) }

theorem Cx.head_match (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem)
    (hF : Frame (headW x m0 (cellOf D c)) m0 st.data.dmem) (hrsp : rspOf st.data = fr m0 8) :
    Match (headE k D x c m0 st.data) sH st.data := by
  have L := C.head_loads hF
  have z := fun a : BitVec 64 => ofInt_zero a
  have hm : Match (headE k D x c m0 st.data) (initRo [1, 2, 3, 4, 5, 6, 7, 8] [168, 16, 24, 8, 80, 8, 81, 8, 40]
      [(.rsp, .ptr 0 8)] [] [] headA) st.data := match_ofMachine_ro
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
    ⟨hrsp.trans (fr_add m0 0 8).symm, trivial⟩ trivial trivial ⟨L.e.trans (z _), L.view.trans (z _), L.clp.trans (z _),
      L.cl.trans (z _), L.a0.trans (z _), L.a1.trans (z _), L.a2.trans (z _), L.cell.trans (z _), trivial⟩
  refine hm.withKnownBytes (r := 6) (off := 80) (n := 1) (v := .lit 1) fun j hj => ?_
  obtain rfl : j = 0 := by omega
  have h := C.at_.words.defer 0 (by decide)
  have e := C.glob.region (r := (x.a1, 81)) (by simp [IpArgs.rs]) 80 (show 80 < 81 by decide)
  rw [off, BitVec.add_zero] at h
  show st.data.dmem.get? (x.a1 + BitVec.ofNat 64 80) = _
  refine (e.trans h).trans ?_
  show some (1 : UInt8) = some (Sym.byteOf (BitVec.ofNat 64 1) 0)
  decide

/-- **A leaf at the borrow or at `register`.** -/
theorem Cx.tasked (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (hi : i < c.stop)
    (hF : Frame (headW x m0 (cellOf D c)) m0 st.data.dmem) (hdf : st.data.df = false)
    (h15 : reg st.data .r15 = BitVec.ofNat 64 i) {S : SState} {s : MachineState}
    (hm : Match (headE k D x c m0 st.data) S s.data) (ok : slotsOk 168 0 taskWs S = true) (hrs : regsOk taskRs S = true)
    (hpl : (s.pc = Host.addrOf (k + 99) ∧ rspOf s.data = fr m0 8) ∨
      (s.pc = Kraken.label! regL ∧ retOf s.data = Host.addrOf (k + 229) ∧ rspOf s.data = fr m0 0)) :
    Tasked k D x c m0 i st.data.dmem s := by
  have L := C.head_loads hF
  have hsh := C.at_.shape
  have ht : i < x.tasks := by
    have h1 := C.co.2.1
    rw [C.at_.tasks] at h1
    omega
  have hle := hsh.task_le ht
  have hl := hsh.len
  obtain ⟨h1, h2, h3, h4⟩ := slots_leaf hm C.headE_wf rfl ok
  have hoff : offI.eval (headE k D x c m0 st.data) = BitVec.ofNat 64 (i * x.chunk) := by
    show BinOp.apply .mul .W64 ((headE k D x c m0 st.data).load 2 8 8) (reg st.data .r15) = _
    rw [L.chunk, h15, ProverX64V3Clmul.Trace.mul_apply, Nat.mul_comm]
  have hrest : (Sym.bin .sub .W64 (.load 2 16 8) offI).eval (headE k D x c m0 st.data) =
      BitVec.ofNat 64 (x.len - i * x.chunk) := by
    show BinOp.apply .sub .W64 ((headE k D x c m0 st.data).load 2 16 8) (offI.eval (headE k D x c m0 st.data)) = _
    rw [L.len, hoff, ProverX64V3Clmul.Ntt.HandOver.sub_ofNat (by omega) (by omega)]
  refine ⟨h1, h2, hm.df.trans hdf, (regs_get hm hrs (r := .rbx) (v := .load 0 8 8) (by simp [taskRs])).trans L.cell,
    (regs_get hm hrs (r := .r12) (v := .load 4 56 8) (by simp [taskRs])).trans L.a7, ⟨?_, ?_, ?_, ?_⟩,
    ⟨fun w hw => ?_, fun j hj => ?_⟩, hpl⟩
  · refine (regs_get hm hrs (r := .r13) (v := rowI) (by simp [taskRs])).trans ?_
    show BinOp.apply .add .W64 ((headE k D x c m0 st.data).load 2 0 8)
      ((Sym.bin .shl .W64 offI (.lit 3)).eval (headE k D x c m0 st.data)) = _
    rw [ProverX64V3Clmul.Trace.add_apply, L.w, ProverX64V3Clmul.Ntt.Transpose.shl3_eval hoff]
    rfl
  · refine (regs_get hm hrs (r := .rbp) (v := lenI) (by simp [taskRs])).trans ?_
    have hc : (SBool.not (.cmp .ult .W64 (.bin .sub .W64 (.load 2 16 8) offI) (.load 2 8 8))).eval
        (headE k D x c m0 st.data) = true := by
      show (!(low .W64 ((Sym.bin .sub .W64 (.load 2 16 8) offI).eval (headE k D x c m0 st.data))).ult
        (low .W64 ((headE k D x c m0 st.data).load 2 8 8))) = true
      rw [low_W64, low_W64, hrest, L.chunk]
      show (!decide ((BitVec.ofNat 64 (x.len - i * x.chunk)).toNat < (BitVec.ofNat 64 x.chunk).toNat)) = true
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        decide_eq_false (by omega)]
      rfl
    show (if (SBool.not (.cmp .ult .W64 (.bin .sub .W64 (.load 2 16 8) offI) (.load 2 8 8))).eval
      (headE k D x c m0 st.data) then (headE k D x c m0 st.data).load 2 8 8 else _) = _
    rw [hc, ite_eq_left rfl, L.chunk]
  · refine (regs_get hm hrs (r := .r14) (v := taskI) (by simp [taskRs])).trans ?_
    show BinOp.apply .add .W64 (reg st.data .r15) ((headE k D x c m0 st.data).load 5 0 8) = _
    rw [ProverX64V3Clmul.Trace.add_apply, h15, L.first, ← BitVec.ofNat_add, Nat.add_comm]
  · exact (regs_get hm hrs (r := .r15) (v := .reg .r15) (by simp [taskRs])).trans h15
  · have put : ∀ (o : Nat) (v : Sym) (a : BitVec 64), (o, v) ∈ taskWs → o + 8 ≤ 168 →
        v.eval (headE k D x c m0 st.data) = a → WordAt s.data.dmem (fr m0 o) 8 a.toNat := fun o v a g1 g2 g3 => by
      have h := h3 (o, v) g1 g2
      rwa [fr_add, Nat.zero_add, g3] at h
    unfold capW at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact put 24 (.load 7 0 8) _ (by simp [taskWs]) (by decide) L.task
    rcases List.mem_cons.mp hw with rfl | hw
    · exact put 56 (.load 4 32 8) _ (by simp [taskWs]) (by decide) L.a4
    rcases List.mem_cons.mp hw with rfl | hw
    · exact put 88 (.load 4 64 8) _ (by simp [taskWs]) (by decide) L.a8
    rcases List.mem_cons.mp hw with rfl | hw
    · exact put 40 (.load 4 72 8) _ (by simp [taskWs]) (by decide) L.a9
    rcases List.mem_cons.mp hw with rfl | hw
    · exact put 80 (.load 4 40 8) _ (by simp [taskWs]) (by decide) L.a5
    rcases List.mem_cons.mp hw with rfl | hw
    · exact put 72 (.load 4 48 8) _ (by simp [taskWs]) (by decide) L.a6
    rcases List.mem_cons.mp hw with rfl | hw
    · exact put 64 (.load 4 24 8) _ (by simp [taskWs]) (by decide) L.ntt
    refine (hF.words w hw).of_agree fun j hj => ?_
    have hb : w.1 = 8 ∨ w.1 = 32 ∨ (96 ≤ w.1 ∧ w.1 + 8 ≤ 160) := by
      simp only [headW, proW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have h := h4 (w.1 + j) (by omega) (by omega) fun v hv => by
      simp only [taskWs, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
    rw [fr_add, Nat.zero_add] at h
    rw [fr_add]
    exact h
  · have h := h4 (160 + j) (by omega) (by omega) fun v hv => by
      simp only [taskWs, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
    rw [fr_add, Nat.zero_add, ← fr_add, fr_top] at h
    exact h.trans (hF.ret j hj)

/-- **From the head to the borrow, or to `register`.** -/
theorem head_run (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (hi : i < c.stop)
    (hpc : st.pc = Host.addrOf (k + 29)) (hrsp : rspOf st.data = fr m0 8) (hdf : st.data.df = false)
    (h15 : reg st.data .r15 = BitVec.ofNat 64 i) (hF : Frame (headW x m0 (cellOf D c)) m0 st.data.dmem)
    {line : BitVec 64 × Nat} (hline : ScratchAt st.data.dmem (cellOf D c) line) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (Tasked k D x c m0 i st.data.dmem) st := by
  have L := C.head_loads hF
  have hwf := C.headE_wf
  have hsh := C.at_.shape
  have hpos := hsh.chunk_pos
  have hc61 := hsh.fits
  have hl60 := hsh.len
  have ht : i < x.tasks := by
    have h1 := C.co.2.1
    rw [C.at_.tasks] at h1
    omega
  have htl := hsh.tasks_le
  have hdiv : x.len / x.chunk = x.tasks := by rw [hsh.len_eq, Nat.mul_div_cancel _ hpos]
  have hmod : x.len % x.chunk = 0 := by rw [hsh.len_eq, Nat.mul_mod_left]
  have hcnt : cntI.eval (headE k D x c m0 st.data) = BitVec.ofNat 64 x.tasks :=
    ProverX64V3Clmul.Ntt.HandOver.nS_eval (by show divV x 0 = _; rw [divV, ite_eq_left rfl, hdiv])
      (by show divV x 1 = _; rw [divV, ite_eq_right (by decide), hmod])
  have hin : cInI.eval (headE k D x c m0 st.data) = true := by
    show (low .W64 (reg st.data .r15)).ult (low .W64 (cntI.eval (headE k D x c m0 st.data))) = true
    rw [low_W64, low_W64, hcnt, h15]
    refine decide_eq_true ?_
    show (BitVec.ofNat 64 i).toNat < (BitVec.ofNat 64 x.tasks).toNat
    rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    exact ht
  have hflag : (headE k D x c m0 st.data).load 8 0 8 = BitVec.ofNat 64 0 := ProverX64V3Clmul.Trace.eval_load (by
    show WordAt st.data.dmem (cellOf D c + BitVec.ofNat 64 0) 8 0
    rw [BitVec.add_zero]
    exact hline.1)
  have hbusy : cBusyI.eval (headE k D x c m0 st.data) = false := by
    simp only [cBusyI, SBool.eval, Sym.eval, hflag]
    decide
  obtain ⟨b, hb, hb01⟩ := hline.2.2.2.2.1
  have hst : (headE k D x c m0 st.data).load 8 32 1 = BitVec.ofNat 64 b := ProverX64V3Clmul.Trace.eval_load hb
  have hdead : cDeadI.eval (headE k D x c m0 st.data) = true → cFirstI.eval (headE k D x c m0 st.data) = true →
      False := by
    simp only [cDeadI, cFirstI, stateI, SBool.eval, Sym.eval, hst]
    rcases hb01 with rfl | rfl <;> decide
  have hRd : ∀ p ∈ headRs D x c m0, ∀ q, InRange p.1 p.2 q → Rd0 D x c m0 γ q := fun p hp q hq => by
    rcases headRs_mem hp with rfl | rfl | hp
    · exact rd_wr (jWr_stk (C.frame_stk hq))
    · exact rd_wr (jWr_cell hq)
    · exact rd_region hp hq
  have hWr : ∀ (r : Nat) (p : BitVec 64 × Nat), (headRs D x c m0)[r]? = some p → r ∉ [1, 2, 3, 4, 5, 6, 7, 8] →
      ∀ q, InRange p.1 p.2 q → Wr0 D c m0 γ q := fun r p hp hr q hq => by
    have h9 : r < 9 := (List.getElem?_eq_some_iff.mp hp).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    obtain rfl : r = 0 := by omega
    cases hp
    exact jWr_stk (C.frame_stk hq)
  have hr8 : (headE k D x c m0 st.data).load 2 8 8 = BitVec.ofNat 64 x.chunk := L.chunk
  obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := wH_ok
  refine go C.at_.code wH_run hwf ⟨trivial, trivial, trivial, trivial⟩ hRd hWr hpc (C.head_match hF hrsp)
    ⟨?_, ?_, ?_, trivial⟩
  · -- the task has words
    rintro s ⟨-, ⟨hc, -⟩, -⟩
    exfalso
    have hc : (low .W64 (BinOp.apply .and .W64 ((headE k D x c m0 st.data).load 2 8 8)
      ((headE k D x c m0 st.data).load 2 8 8)) == low .W64 (BitVec.ofNat 64 0)) = true := hc
    rw [hr8] at hc
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at hc
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    omega
  · -- the 32-bit division
    rintro ⟨m1, pc1⟩ ⟨hm1, ⟨hs, -⟩, hpc1⟩
    change pc1 = _ at hpc1
    subst hpc1
    have hs : (low .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 ((headE k D x c m0 st.data).load 2 16 8)
      ((headE k D x c m0 st.data).load 2 8 8)) (BitVec.ofNat 64 32)) == low .W64 (BitVec.ofNat 64 0)) = true := hs
    have h32 : x.len < 2 ^ 32 ∧ x.chunk < 2 ^ 32 := by
      rw [L.len, hr8] at hs
      have hsh : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
      simp only [BinOp.apply, low_W64, ext_W64, hsh, beq_iff_eq] at hs
      have := congrArg BitVec.toNat hs
      change ((BitVec.ofNat 64 x.len ||| BitVec.ofNat 64 x.chunk) >>> 32).toNat = (0#64).toNat at this
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow] at this
      have h1 : x.len ≤ x.len ||| x.chunk := Nat.left_le_or
      have h2 : x.chunk ≤ x.len ||| x.chunk := by rw [Nat.or_comm]; exact Nat.left_le_or
      simp at this
      omega
    have hdi : m1.regs.get64 .rdi = BitVec.ofNat 64 x.chunk := (hm1.regs _ _ a2).trans hr8
    have hax : m1.regs.get64 .rax = UnOp.apply .trunc .W32 (BitVec.ofNat 64 x.len) :=
      (hm1.regs _ _ a1).trans (by
        show UnOp.apply .trunc .W32 ((headE k D x c m0 st.data).load 2 16 8) = _
        rw [L.len])
    have hlow : ∀ v, v < 2 ^ 32 → (low .W32 (BitVec.ofNat 64 v)).toNat = v := fun v hv => by
      rw [toNat_low, BitVec.toNat_ofNat]
      simp only [Width.bits]
      omega
    have hlowt : (low .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 x.len))).toNat = x.len := by
      simp only [UnOp.apply]
      rw [toNat_low, toNat_ext, toNat_low, BitVec.toNat_ofNat]
      simp only [Width.bits]
      omega
    refine Eventually.bindR (step_divAcc (i := 0) (j := 1) (Or.inl rfl)
      (NativeRustcX64.Sym.Cfg.placed_infix C.at_.code code_61) hm1
      (by rw [hm1.regs _ _ a3]; rfl) (by
        rw [hdi]
        intro h0
        have := congrArg BitVec.toNat h0
        rw [hlow _ h32.2] at this
        exact absurd this (by simpa using Nat.pos_iff_ne_zero.mp hpos))
      (by
        show divV x 0 = _
        rw [divV, ite_eq_left rfl, udivW, hax, hdi, hlowt, hlow _ h32.2])
      (by
        show divV x 1 = _
        rw [divV, ite_eq_right (by decide), umodW, hax, hdi, hlowt, hlow _ h32.2])) fun st2 ⟨hpc2, hm2⟩ => ?_
    obtain ⟨⟨o1, r1⟩, o2, r2⟩ := w32_ok
    refine go C.at_.code w32_run hwf ⟨trivial, rfl, trivial, trivial, trivial, trivial⟩ hRd hWr hpc2 hm2
      ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
    · rintro s ⟨-, ⟨h1, h2, -⟩, -⟩
      exact (hdead h1 h2).elim
    · rintro s ⟨hm', -, hpc'⟩
      exact .done _ (C.tasked hi hF hdf h15 hm' o2 (regsOk_tail (regsOk_tail r2)) (.inr ⟨hpc'.1, hpc'.2,
        (regs_get hm' r2 (r := .rsp) (v := .ptr 0 0) (by simp)).trans (ofInt_zero _).symm⟩))
    · rintro s ⟨-, ⟨h1, -⟩, -⟩
      exact absurd (hbusy.symm.trans h1) (by decide)
    · rintro s ⟨hm', -, hpc'⟩
      exact .done _ (C.tasked hi hF hdf h15 hm' o1 (regsOk_tail r1) (.inl ⟨hpc',
        (regs_get hm' r1 (r := .rsp) (v := .ptr 0 8) (by simp)).trans (fr_add m0 0 8)⟩))
    · rintro s ⟨-, ⟨h1, -⟩, -⟩
      exact absurd (hin.symm.trans h1) (by decide)
  · -- the 64-bit division
    rintro ⟨m1, pc1⟩ ⟨hm1, -, hpc1⟩
    change pc1 = _ at hpc1
    subst hpc1
    have hdi : m1.regs.get64 .rdi = BitVec.ofNat 64 x.chunk := (hm1.regs _ _ b2).trans hr8
    have hax : m1.regs.get64 .rax = BitVec.ofNat 64 x.len := (hm1.regs _ _ b1).trans L.len
    have e1 : (BitVec.ofNat 64 x.chunk).toNat = x.chunk := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have e2 : (BitVec.ofNat 64 x.len).toNat = x.len := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    refine Eventually.bindR (step_divAcc (i := 0) (j := 1) (Or.inr rfl)
      (NativeRustcX64.Sym.Cfg.placed_infix C.at_.code code_43) hm1
      (by rw [hm1.regs _ _ b3]; rfl) (by
        rw [hdi, low_W64]
        intro h0
        have := congrArg BitVec.toNat h0
        rw [e1] at this
        exact absurd this (by simpa using Nat.pos_iff_ne_zero.mp hpos))
      (by
        show divV x 0 = _
        rw [divV, ite_eq_left rfl, udivW, hax, hdi, low_W64, low_W64, e1, e2])
      (by
        show divV x 1 = _
        rw [divV, ite_eq_right (by decide), umodW, hax, hdi, low_W64, low_W64, e1, e2])) fun st2 ⟨hpc2, hm2⟩ => ?_
    obtain ⟨⟨o1, r1⟩, o2, r2⟩ := w64_ok
    refine go C.at_.code w64_run hwf ⟨trivial, trivial, rfl, trivial, trivial, trivial⟩ hRd hWr hpc2 hm2
      ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
    · rintro s ⟨-, ⟨h1, -⟩, -⟩
      have h1 : (!cInI.eval (headE k D x c m0 st.data)) = true := h1
      rw [hin] at h1
      exact absurd h1 (by decide)
    · rintro s ⟨-, ⟨h1, h2, -⟩, -⟩
      exact (hdead h1 h2).elim
    · rintro s ⟨hm', -, hpc'⟩
      exact .done _ (C.tasked hi hF hdf h15 hm' o2 (regsOk_tail (regsOk_tail r2)) (.inr ⟨hpc'.1, hpc'.2,
        (regs_get hm' r2 (r := .rsp) (v := .ptr 0 0) (by simp)).trans (ofInt_zero _).symm⟩))
    · rintro s ⟨-, ⟨h1, -⟩, -⟩
      exact absurd (hbusy.symm.trans h1) (by decide)
    · rintro s ⟨hm', -, hpc'⟩
      exact .done _ (C.tasked hi hF hdf h15 hm' o1 (regsOk_tail r1) (.inl ⟨hpc',
        (regs_get hm' r1 (r := .rsp) (v := .ptr 0 8) (by simp)).trans (fr_add m0 0 8)⟩))

/-! ## The segment -/

/-- **From a task taken to boundary 2**: the borrow, or `register`'s tail call into the C library. -/
theorem tasked_end (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (hlo : c.start ≤ i) (hi : i < c.stop)
    {line : BitVec 64 × Nat} (hline : ScratchAt st.data.dmem (cellOf D c) line) (htok : γ.tok c.worker = lineTok line)
    {s : MachineState} (T : Tasked k D x c m0 i st.data.dmem s) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ))
      (fun s => Post0 D (IpBd k ka kf D x i) c m0 1 γ st (fun _ => False) s ∨
        QuietIn (D.rt.at γ.rt) (D.tbs c.worker) (Rd0 D x c m0 γ) (Wr0 D c m0 γ) s
          (Post0 D (IpBd k ka kf D x i) c m0 1 γ st fun _ => False)) s := by
  have hO := C.at_.entryOk
  have hroom := C.at_.roomRt
  have h0 := C.pre.stack
  have hsame : SameOutside st.data.dmem s.data.dmem (scratchRet m0 D.S) := T.same.mono fun q hq => C.frame_stk hq
  rcases T.place with ⟨hpc, hsp⟩ | ⟨hpc, hret, hsp⟩
  · -- the borrow
    refine .done _ (.inl (C.here rfl T.kept (hsame.mono fun q hq => jWr_stk hq) ⟨C.pre, hlo, T.df, hi,
      ⟨line, LocalJob.scratchAt_congr hline (fun q hq => hsame q (C.cell_stk hq)) fun j hj =>
        T.kept _ (hline.2.2.2.2.2.2.2.1 j hj), htok⟩, hsp, .inr hpc, T.rbx, T.r12, T.task, T.frame⟩))
  · -- `register`
    have hrsp0 : rspOf s.data = rspOf m0 - BitVec.ofNat 64 160 := hsp.trans (fr_zero m0)
    have hq1 : QuietCall D m0 γ st.data.dmem (D.rt.budget + 56) s.data :=
      QuietCall.of hO C.co C.pre.stk h0 C.ghost C.solid T.kept hsame T.df (j := 160) hrsp0 (by omega)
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
      QuietCall.of hO C.co C.pre.stk h0 C.ghost C.solid (fun q hq => hC.saved.2 q (T.kept q hq)) hs2 hC.df (j := 160)
        (hsp2.trans (fr_zero m0)) (by omega)
    refine hq2.cxaIn trivial (fun h => h) (Nat.succ_ne_zero 1) (Nat.le_refl _)
      (.of_sub C.pre.align (hsp2.trans (fr_zero m0)) (by decide) hC.df) hC.pc hC.dso fun σ' st' hp hl h1 h2 h3 => ?_
    -- the frame is above `register`'s 56 bytes, and the C library's
    have hab : ∀ o, o < 168 → st'.data.dmem.get? (fr m0 o) = s.data.dmem.get? (fr m0 o) := fun o ho =>
      (hq2.stack hO C.solid hp (C.fr_stk ho) (fr_above h0 (hsp2.trans (fr_zero m0)) (Nat.le_refl _) (by omega)
        ho)).trans (hC.same _ (fr_above h0 hrsp0 (Nat.le_refl _) (by omega) ho))
    have hreg : ∀ g, calleeSaved g = true → reg st'.data g = reg s.data g := fun g hg' =>
      (hp.1.1 g hg').trans (hC.saved.1 g hg')
    obtain ⟨-, hline'⟩ := hq2.line hO C.co C.solid hp hl hline htok
    refine ⟨C.pre, hlo, h3, hi, ⟨line, hline', htok⟩, ?_, .inl (h1.trans (hC.ret.trans hret)),
      (hreg .rbx rfl).trans T.rbx, (hreg .r12 rfl).trans T.r12, ⟨(hreg .r13 rfl).trans T.task.r13,
        (hreg .rbp rfl).trans T.task.rbp, (hreg .r14 rfl).trans T.task.r14, (hreg .r15 rfl).trans T.task.r15⟩,
      T.frame.move (fun w hw => bodyW_at (capW_sub hw)) fun o _ ho _ => hab o ho⟩
    rw [h2, hsp2]
    exact fr_add m0 0 8

/-- **Segment 1.** -/
theorem seg1 (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (hlo : c.start ≤ i) (hi : i < c.stop)
    (hdf : st.data.df = false) (h : At1 k D x c m0 i (γ.tok c.worker) st) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ))
      (fun s => Post0 D (IpBd k ka kf D x i) c m0 1 γ st (fun _ => False) s ∨
        QuietIn (D.rt.at γ.rt) (D.tbs c.worker) (Rd0 D x c m0 γ) (Wr0 D c m0 γ) s
          (Post0 D (IpBd k ka kf D x i) c m0 1 γ st fun _ => False)) st := by
  obtain ⟨⟨line, hline, htok⟩, hsp, h15, ⟨hpc, hax, hF⟩ | ⟨hpc, hF⟩⟩ := h
  · refine (toRun (tls_run C hpc hsp hax hF)).bindR fun s1 ⟨a1, a2, a3, a4, a5, a6, a7⟩ => ?_
    have hs : SameOutside st.data.dmem s1.data.dmem (scratchRet m0 D.S) := a6.mono fun q hq => C.frame_stk hq
    have C1 : Cx D x k ka kf kr N0 P Bad c m0 γ s1.data.dmem := C.move a5 (hs.mono fun q hq => jWr_stk hq)
    have hline1 : ScratchAt s1.data.dmem (cellOf D c) line :=
      LocalJob.scratchAt_congr hline (fun q hq => hs q (C.cell_stk hq)) fun j hj =>
        a5 _ (hline.2.2.2.2.2.2.2.1 j hj)
    refine (toRun (head_run C1 hi a1 a2 (a3.trans hdf) (a4.trans h15) a7 hline1)).bindR fun s T => ?_
    exact tasked_end C hlo hi hline htok { T with
      kept := fun q hq => T.kept q (a5 q hq)
      same := fun q hq => (T.same q hq).trans (a6 q hq) }
  · exact (toRun (head_run C hi hpc hsp hdf h15 hF hline)).bindR fun s T => tasked_end C hlo hi hline htok T

end

end

#guard_axioms head_run
#guard_axioms seg1

end ProverX64V3Clmul.Ntt.Deep
