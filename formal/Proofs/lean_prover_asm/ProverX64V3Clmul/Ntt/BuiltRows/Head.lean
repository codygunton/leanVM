module

public import ProverX64V3Clmul.Ntt.BuiltRows.Kit
public import ProverX64V3Clmul.Ntt.Deep.IpSeg1
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `built_rows`' two closures: the head's segment

`head_seg`: from `__tls_get_addr`'s return or from the head to the borrow, or to the call of `__cxa_thread_atexit_impl`
in `register`, for a worker's first use of its `SCRATCH`. The head divides the number of the parts by the one part of a
chunk, and it tests the part's index and its run.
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

/-- **A task taken**, from the head in the memory `d`: at the borrow, or at the call of `register`. -/
structure Tasked [Host] (k : Nat) (D : Disp) (x : BrArgs) (c : Claim) (m0 : MachineData) (i : Nat) (d : DataMem)
    (st : MachineState) : Prop where
  kept : Kept d st.data.dmem
  same : SameOutside d st.data.dmem (InRange (fr m0 0) 168)
  df : st.data.df = false
  r15 : reg st.data .r15 = cellOf D c
  rbx : reg st.data .rbx = BitVec.ofNat 64 i
  task : Task x i (reg st.data)
  frame : Frame (capW x m0 i (cellOf D c)) m0 st.data.dmem
  blk : x.v.n (Frame [blkW x i] m0 st.data.dmem) (reg st.data .rbp = BitVec.ofNat 64 (x.part i).blk)
  place : (st.pc = Host.addrOf (k + x.v.n 90 89) ∧ rspOf st.data = fr m0 8) ∨
    (st.pc = Kraken.label! regL ∧ retOf st.data = Host.addrOf (k + x.v.n 257 236) ∧ rspOf st.data = fr m0 0)

/-- The regions of the head's walk. -/
def headRs (D : Disp) (x : BrArgs) (c : Claim) (m0 : MachineData) (i : Nat) : List (BitVec 64 × Nat) :=
  [(fr m0 0, 168), (x.e, 16), (x.view, 24), (x.clp, 8), (x.cl, 24), (x.partAt i, 48), ((x.part i).run, 8), (x.aLog, 1),
    (x.aLanes, 8), (cellOf D c, scratchCellBytes)]

/-- The results of the division by the one part of a chunk. -/
def divV (x : BrArgs) (j : Nat) : BitVec 64 := if j = 0 then BitVec.ofNat 64 x.cnt else 0

/-- The environment of the head's walk, at the head's machine `d`. -/
def headE [Host] (k : Nat) (D : Disp) (x : BrArgs) (c : Claim) (m0 : MachineData) (i : Nat) (d : MachineData) : Env :=
  wenv d (headRs D x c m0 i) [1, 2, 3, 4, 5, 6, 7, 8, 9] (divV x) (Host.addrOf (k + x.v.n 257 236)).toBitVec

end

public section

section
variable [Host] {D : Disp} {x : BrArgs} {k ka kf kr N0 : Nat} {c : Claim} {m0 : MachineData} {γ : Ghost}
  {d : DataMem} {st s : MachineState} {i e : Nat} {line : BitVec 64 × Nat} {len : Nat} {sv : Reg64 → BitVec 64}
  {nc q : BitVec 64}

/-- The code's address of the cell. -/
theorem Cx.cell_eq {d : DataMem} (C : Cx D x k ka kf kr N0 c m0 γ d) :
    D.tbs c.worker + addrOf scratchDtpoffLabel = cellOf D c := by
  have hd : BitVec.ofNat 64 D.off = addrOf scratchDtpoffLabel := C.at_.dtp
  rw [← hd]
  exact rfl

/-- **From `__tls_get_addr`'s return to the head.** -/
theorem tls_run (C : Cx D x k ka kf kr N0 c m0 γ st.data.dmem) (hpc : st.pc = Host.addrOf (k + 15))
    (hrsp : rspOf st.data = fr m0 8) (hax : reg st.data .rax = D.tbs c.worker)
    (h13 : reg st.data .r13 = x.e)
    (hF : Frame (proW m0) m0 st.data.dmem) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (fun s => s.pc = Host.addrOf (k + 30) ∧
      rspOf s.data = fr m0 8 ∧ s.data.df = st.data.df ∧ reg s.data .r15 = cellOf D c ∧
      reg s.data .rbx = reg st.data .rbx ∧ reg s.data .r13 = x.e ∧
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
  obtain ⟨S0, hw, ok, hrs⟩ := wT_ok x.v
  refine go C.at_.code hw hwf ⟨trivial, trivial⟩ (fun p hp q hq => ?_) (fun r p hp _ q hq => ?_) hpc hm ⟨?_, trivial⟩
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
      (regs_get hm' hrs (r := .r15) (v := cellV) (by simp)).trans hc,
      regs_get hm' hrs (r := .rbx) (v := .reg .rbx) (by simp),
      (regs_get hm' hrs (r := .r13) (v := .reg .r13) (by simp)).trans h13, h1, h2, ?_⟩
    have keep : ∀ o, 72 ≤ o → o < 168 → s.data.dmem.get? (fr m0 o) = st.data.dmem.get? (fr m0 o) := fun o h1 h2 => by
      have h := h4 o h2 (by omega) fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl <;> simp only <;> omega
      rwa [fr_add, Nat.zero_add] at h
    refine ⟨fun w hw => ?_, fun j hj => ?_⟩
    · rcases List.mem_cons.mp hw with rfl | hw
      · have h := h3 (16, cellV) (by simp) (by decide)
        rwa [fr_add, hc] at h
      rcases List.mem_cons.mp hw with rfl | hw
      · have h := h3 (32, cell8V) (by simp) (by decide)
        rwa [fr_add, hc8] at h
      rcases List.mem_cons.mp hw with rfl | hw
      · have h := h3 (64, .reg .r13) (by simp) (by decide)
        rwa [fr_add, show (Sym.reg .r13).eval (wenv st.data [(fr m0 0, 168)] [] (fun _ => 0) 0) = x.e from h13] at h
      · refine (hF.words w hw).of_agree fun j hj => ?_
        have hb : 72 ≤ w.1 ∧ w.1 + 8 ≤ 160 := by
          simp only [proW, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        rw [fr_add]
        exact keep _ (by omega) (by omega)
    · have h := keep (160 + j) (by omega) (by omega)
      rw [← fr_add, fr_top] at h
      exact h.trans (hF.ret j hj)

/-! ## The head -/

theorem env_rs {p : BitVec 64 × Nat} (h : p ∈ [(x.env, 8), (x.e, 16), (x.view, 24), (x.clp, 8), (x.cl, 24), (x.aLog, 1),
    (x.aLanes, 8), (x.b, 40), (x.s, 16), (x.vec, 24), (x.aSub, 8), (x.aDim, 8), (x.aDeep, 8), (x.aNum, 8),
    (addrOf scratchTlsIndexLabel, 16)]) : p ∈ x.rs := List.mem_append_left _ h

theorem part_rs {p : BitVec 64 × Nat} (hi : i < x.cnt) (h : p = (x.partAt i, 48) ∨ p ∈ x.taskRs i) : p ∈ x.rs := by
  refine List.mem_append_right _ (h.elim (fun h => List.mem_append_left _ (List.mem_append_right _ ?_)) fun h =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, h⟩))
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, h.symm⟩

/-- The regions of the head's walk in the job's. -/
theorem headRs_mem (hi : i < x.cnt) {p : BitVec 64 × Nat} (hp : p ∈ headRs D x c m0 i) :
    p = (fr m0 0, 168) ∨ p = (cellOf D c, scratchCellBytes) ∨ p ∈ x.rs ∧ 0 < p.2 := by
  simp only [headRs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inr ⟨env_rs (by simp), by simp⟩)
  · exact .inr (.inr ⟨env_rs (by simp), by simp⟩)
  · exact .inr (.inr ⟨env_rs (by simp), by simp⟩)
  · exact .inr (.inr ⟨env_rs (by simp), by simp⟩)
  · exact .inr (.inr ⟨part_rs hi (.inl rfl), by simp⟩)
  · exact .inr (.inr ⟨part_rs hi (.inr (by simp [BrArgs.taskRs])), by simp⟩)
  · exact .inr (.inr ⟨env_rs (by simp), by simp⟩)
  · exact .inr (.inr ⟨env_rs (by simp), by simp⟩)
  · exact .inr (.inl rfl)

theorem Cx.task_lt (C : Cx D x k ka kf kr N0 c m0 γ d) (hi : i < c.stop) : i < x.cnt := C.at_.tasks ▸ claim_lt C.co hi

theorem Cx.headE_wf (C : Cx D x k ka kf kr N0 c m0 γ st.data.dmem) (hi : i < c.stop) :
    (headE k D x c m0 i st.data).WFRo := by
  have hc := C.task_lt hi
  refine wenv_wf1 (fun p hp => ?_) (fun r h1 h2 => ?_) fun p hp => ?_
  · rcases headRs_mem (D := D) (x := x) (c := c) (m0 := m0) hc hp with rfl | rfl | hp
    · exact C.frame_reg
    · exact ⟨C.cell_map, C.cell_nw⟩
    · exact (C.region hp.1).1
  · simp only [List.length_cons, List.length_nil] at h2
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · rcases headRs_mem (D := D) (x := x) (c := c) (m0 := m0) hc (List.mem_cons_of_mem _ hp) with rfl | rfl | hp'
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
      exact absurd hp (by simp [scratchCellBytes])
    · exact C.frame_apart (show 0 < scratchCellBytes by decide) fun q => C.cell_stk
    · exact C.frame_apart hp'.2 (C.region hp'.1).2

/-- **The words that the head loads.** -/
structure HeadLoads (D : Disp) (x : BrArgs) (c : Claim) (i : Nat) (env : Env) : Prop where
  clp : env.load 1 0 8 = x.clp
  view : env.load 1 8 8 = x.view
  parts : env.load 2 0 8 = x.parts
  one : env.load 2 8 8 = BitVec.ofNat 64 1
  cnt : env.load 2 16 8 = BitVec.ofNat 64 x.cnt
  cl : env.load 3 0 8 = x.cl
  aLog : env.load 4 0 8 = x.aLog
  aLanes : env.load 4 8 8 = x.aLanes
  b : env.load 4 16 8 = x.b
  dst : env.load 5 0 8 = (x.part i).dst
  dstLen : env.load 5 8 8 = BitVec.ofNat 64 (x.part i).dstLen
  run : env.load 5 16 8 = (x.part i).run
  runLen : env.load 5 24 8 = BitVec.ofNat 64 (x.part i).runLen
  lp : env.load 5 32 8 = (x.part i).lp
  liveLen : env.load 5 40 8 = BitVec.ofNat 64 (x.part i).live.length
  pos : env.load 6 0 8 = BitVec.ofNat 64 (x.part i).pos
  log : env.load 7 0 1 = BitVec.ofNat 64 x.lb
  lanes : env.load 8 0 8 = BitVec.ofNat 64 x.lanes

theorem Cx.head_loads (C : Cx D x k ka kf kr N0 c m0 γ st.data.dmem) (hi : i < c.stop) :
    HeadLoads D x c i (headE k D x c m0 i st.data) := by
  have W := C.at_.words
  have hc := C.task_lt hi
  have P := W.part i hc
  have np : (x.partAt i, 48) ∈ x.rs := part_rs hc (.inl rfl)
  have nr : ((x.part i).run, 8) ∈ x.rs := part_rs hc (.inr (by simp [BrArgs.taskRs]))
  have hlog : WordAt st.data.dmem (x.aLog + BitVec.ofNat 64 0) 1 x.lb := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact W.log.of_agree fun j hj => C.region_eq (r := (x.aLog, 1)) (env_rs (by simp)) j hj
  exact
    { clp := load_addr (C.word (a := x.e) (r := 16) (env_rs (by simp)) W.e0 (by decide))
      view := load_addr (C.word (a := x.e) (r := 16) (env_rs (by simp)) W.e8 (by decide))
      parts := load_addr (C.word (a := x.view) (r := 24) (env_rs (by simp)) W.view0 (by decide))
      one := ProverX64V3Clmul.Trace.eval_load (C.word (a := x.view) (r := 24) (env_rs (by simp)) W.view8 (by decide))
      cnt := ProverX64V3Clmul.Trace.eval_load (C.word (a := x.view) (r := 24) (env_rs (by simp)) W.view16 (by decide))
      cl := load_addr (C.word0 (a := x.clp) (r := 8) (env_rs (by simp)) W.clp (by decide))
      aLog := load_addr (C.word (a := x.cl) (r := 24) (env_rs (by simp)) W.cl0 (by decide))
      aLanes := load_addr (C.word (a := x.cl) (r := 24) (env_rs (by simp)) W.cl8 (by decide))
      b := load_addr (C.word (a := x.cl) (r := 24) (env_rs (by simp)) W.cl16 (by decide))
      dst := load_addr (C.word np P.dst (by decide))
      dstLen := ProverX64V3Clmul.Trace.eval_load (C.word np P.dstLen (by decide))
      run := load_addr (C.word np P.run (by decide))
      runLen := ProverX64V3Clmul.Trace.eval_load (C.word np P.runLen (by decide))
      lp := load_addr (C.word np P.lp (by decide))
      liveLen := ProverX64V3Clmul.Trace.eval_load (C.word np P.liveLen (by decide))
      pos := ProverX64V3Clmul.Trace.eval_load (C.word0 nr P.pos (by decide))
      log := ProverX64V3Clmul.Trace.eval_load hlog
      lanes := ProverX64V3Clmul.Trace.eval_load
        (C.word0 (a := x.aLanes) (r := 8) (env_rs (by simp)) W.lanes (by decide)) }

/-- The offset of part `i`, and its address. -/
theorem offI_eval {env : Env} (L : HeadLoads D x c i env) (hbx : env.regs .rbx = BitVec.ofNat 64 i) :
    offI.eval env = BitVec.ofNat 64 i := by
  show BinOp.apply .mul .W64 (env.load 2 8 8) (env.regs .rbx) = _
  rw [L.one, hbx, ProverX64V3Clmul.Trace.mul_apply, Nat.one_mul]

theorem partI_eval {env : Env} (L : HeadLoads D x c i env) (hbx : env.regs .rbx = BitVec.ofNat 64 i) :
    partI.eval env = x.partAt i := by
  have h2 : (Sym.bin .add .W64 offI (.bin .mul .W64 offI (.lit 2))).eval env = BitVec.ofNat 64 (3 * i) := by
    show BinOp.apply .add .W64 (offI.eval env) (BinOp.apply .mul .W64 (offI.eval env) (BitVec.ofNat 64 2)) = _
    rw [offI_eval L hbx, ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add,
      show i + i * 2 = 3 * i by omega]
  show BinOp.apply .add .W64 (env.load 2 0 8) (BinOp.apply .shl .W64
    ((Sym.bin .add .W64 offI (.bin .mul .W64 offI (.lit 2))).eval env) (BitVec.ofNat 64 4)) = _
  rw [h2, L.parts, ProverX64V3Clmul.Trace.add_apply]
  have e : BinOp.apply .shl .W64 (BitVec.ofNat 64 (3 * i)) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (48 * i) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 by decide, BitVec.shiftLeft_eq_mul_twoPow]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (BitVec.twoPow 64 4).toNat = 16 by decide,
      Nat.mod_mul_mod, show 3 * i * 16 = 48 * i by omega]
  rw [e]
  rfl

theorem Cx.head_match (C : Cx D x k ka kf kr N0 c m0 γ st.data.dmem) (hi : i < c.stop) (hrsp : rspOf st.data = fr m0 8)
    (h13 : reg st.data .r13 = x.e) (h15 : reg st.data .r15 = cellOf D c) (hbx : reg st.data .rbx = BitVec.ofNat 64 i) :
    Match (headE k D x c m0 i st.data) sH st.data := by
  have L := C.head_loads hi
  have z := fun a : BitVec 64 => ofInt_zero a
  exact match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
    ⟨hrsp.trans (fr_add m0 0 8).symm, h13.trans (z _), h15.trans (z _), trivial⟩ trivial trivial
    ⟨(partI_eval L hbx).trans (z _), L.run.trans (z _), L.aLog.trans (z _), L.aLanes.trans (z _), L.view.trans (z _),
      L.clp.trans (z _), L.cl.trans (z _), trivial⟩

omit [Host] in
/-- A shift count that fits. -/
theorem log_eval : ∀ l < 64, UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 l) = BitVec.ofNat 64 l ∧
    shiftCount .W64 (BitVec.ofNat 64 l) = l := by decide +kernel

theorem wordsI_eval {env : Env} (L : HeadLoads D x c i env) (hS : x.Shape) :
    wordsI.eval env = BitVec.ofNat 64 x.words := by
  have hl : x.lb < 64 := by have := hS.dim; unfold BrArgs.lb; omega
  obtain ⟨e1, e2⟩ := log_eval _ hl
  show BinOp.apply .shl .W64 (env.load 8 0 8) (UnOp.apply (.zext .W8) .W32 (env.load 7 0 1)) = _
  rw [L.lanes, L.log, e1]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [e2]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]
  rfl

theorem blockI_eval {env : Env} (L : HeadLoads D x c i env) (hS : x.Shape) (hp : (x.part i).pos < 2 ^ 64)
    (hb : (x.part i).pos / 2 ^ x.lb = (x.part i).blk) : blockI.eval env = BitVec.ofNat 64 (x.part i).blk := by
  have hl : x.lb < 64 := by have := hS.dim; unfold BrArgs.lb; omega
  obtain ⟨e1, e2⟩ := log_eval _ hl
  show BinOp.apply .shr .W64 (env.load 6 0 8) (UnOp.apply (.zext .W8) .W32 (env.load 7 0 1)) = _
  rw [L.pos, L.log, e1]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [e2]
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 64 (x.part i).pos >>> x.lb).toNat = _
  rw [BitVec.toNat_ushiftRight, toNat_ofNat_lt hp, Nat.shiftRight_eq_div_pow, hb, toNat_ofNat_lt]
  rw [← hb]
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hp

/-- **A leaf at the borrow or at `register`.** -/
theorem Cx.tasked (C : Cx D x k ka kf kr N0 c m0 γ st.data.dmem) (hi : i < c.stop)
    (hF : Frame (headW x m0 (cellOf D c)) m0 st.data.dmem) (hdf : st.data.df = false)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 i) {S : SState} {s : MachineState}
    (hm : Match (headE k D x c m0 i st.data) S s.data) (ok : slotsOk 168 0 (taskWs x.v) S = true)
    (hrs : regsOk (taskRs x.v) S = true)
    (hpl : (s.pc = Host.addrOf (k + x.v.n 90 89) ∧ rspOf s.data = fr m0 8) ∨
      (s.pc = Kraken.label! regL ∧ retOf s.data = Host.addrOf (k + x.v.n 257 236) ∧ rspOf s.data = fr m0 0)) :
    Tasked k D x c m0 i st.data.dmem s := by
  have L := C.head_loads hi
  have hsh := C.at_.shape
  have hc := C.task_lt hi
  have T := hsh.task i hc
  have P := C.at_.words.part i hc
  obtain ⟨h1, h2, h3, h4⟩ := slots_leaf hm (C.headE_wf hi) rfl ok
  have hblk := blockI_eval L hsh P.pos.1 T.blk
  have hwords := wordsI_eval L hsh
  have put : ∀ (o : Nat) (v : Sym) (a : BitVec 64), (o, v) ∈ taskWs x.v → o + 8 ≤ 168 →
      v.eval (headE k D x c m0 i st.data) = a → WordAt s.data.dmem (fr m0 o) 8 a.toNat := fun o v a g1 g2 g3 => by
    have h := h3 (o, v) g1 g2
    rwa [fr_add, Nat.zero_add, g3] at h
  have hv40 : x.v.n 40 48 + 8 ≤ 168 := by cases x.v <;> decide
  -- a byte that the head does not write
  have keep : ∀ o, 8 ≤ o → o < 168 → (o < 24 ∨ (32 ≤ o ∧ o < 40) ∨ (64 ≤ o ∧ o < 88) ∨ 112 ≤ o) →
      s.data.dmem.get? (fr m0 o) = st.data.dmem.get? (fr m0 o) := fun o ho1 ho2 ho3 => by
    have h := h4 o ho2 (by omega) fun w hw => by
      generalize x.v = v at hw
      cases v <;> simp only [taskWs, Arm.n, List.cons_append, List.nil_append, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hw
      · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
      · rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
    rwa [fr_add, Nat.zero_add] at h
  have hret : ∀ j < 8, s.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) :=
    fun j hj => by
      have h := keep (160 + j) (by omega) (by omega) (by omega)
      rw [← fr_add, fr_top] at h
      exact h.trans (hF.ret j hj)
  refine ⟨h1, h2, hm.df.trans hdf,
    (regs_get hm hrs (r := .r15) (v := .ptr 9 0) (by simp [taskRs])).trans (ofInt_zero _).symm,
    (regs_get hm hrs (r := .rbx) (v := .reg .rbx) (by simp [taskRs])).trans hbx,
    ⟨(regs_get hm hrs (r := .r12) (v := .load 4 16 8) (by simp [taskRs])).trans L.b,
      (regs_get hm hrs (r := .r14) (v := .load 5 0 8) (by simp [taskRs])).trans L.dst⟩,
    ⟨fun w hw => ?_, hret⟩, ?_, hpl⟩
  · unfold capW at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact put 88 (.load 5 8 8) _ (by simp [taskWs]) (by decide) L.dstLen
    rcases List.mem_cons.mp hw with rfl | hw
    · exact put (x.v.n 40 48) (.load 5 40 8) _ (by simp [taskWs]) hv40 L.liveLen
    rcases List.mem_cons.mp hw with rfl | hw
    · exact put 56 (.load 5 32 8) _ (by simp [taskWs]) (by decide) L.lp
    rcases List.mem_cons.mp hw with rfl | hw
    · exact put 24 wordsI _ (by simp [taskWs]) (by decide) hwords
    rcases List.mem_cons.mp hw with rfl | hw
    · exact put 96 (.load 4 8 8) _ (by simp [taskWs]) (by decide) L.aLanes
    refine (hF.words w hw).of_agree fun j hj => ?_
    have hb : w.1 = 16 ∨ w.1 = 32 ∨ w.1 = 64 ∨ w.1 = 72 ∨ (112 ≤ w.1 ∧ w.1 + 8 ≤ 160) := by
      simp only [headW, proW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [fr_add]
    exact keep _ (by omega) (by omega) (by omega)
  · generalize hv : x.v = v at hrs put ⊢
    cases v
    · refine ⟨fun w hw => ?_, hret⟩
      rw [List.mem_singleton.mp hw, blkW, hv]
      exact put 104 blockI _ (by simp [taskWs, Arm.n]) (by decide) hblk
    · exact (regs_get hm hrs (r := .rbp) (v := blockI) (by simp [taskRs, Arm.n])).trans hblk

/-- **From the head to the borrow, or to `register`.** -/
theorem head_run (C : Cx D x k ka kf kr N0 c m0 γ st.data.dmem) (hi : i < c.stop)
    (hpc : st.pc = Host.addrOf (k + 30)) (hrsp : rspOf st.data = fr m0 8) (hdf : st.data.df = false)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 i) (h13 : reg st.data .r13 = x.e) (h15 : reg st.data .r15 = cellOf D c)
    (hF : Frame (headW x m0 (cellOf D c)) m0 st.data.dmem)
    {line : BitVec 64 × Nat} (hline : ScratchAt st.data.dmem (cellOf D c) line) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (Tasked k D x c m0 i st.data.dmem) st := by
  have L := C.head_loads hi
  have hwf := C.headE_wf hi
  have hsh := C.at_.shape
  have ht := C.task_lt hi
  have hcn := hsh.cnt
  have hcnt : cntI.eval (headE k D x c m0 i st.data) = BitVec.ofNat 64 x.cnt :=
    ProverX64V3Clmul.Ntt.HandOver.nS_eval rfl rfl
  have hin : cInI.eval (headE k D x c m0 i st.data) = true := by
    show (low .W64 (reg st.data .rbx)).ult (low .W64 (cntI.eval (headE k D x c m0 i st.data))) = true
    rw [low_W64, low_W64, hcnt, hbx]
    refine decide_eq_true ?_
    show (BitVec.ofNat 64 i).toNat < (BitVec.ofNat 64 x.cnt).toNat
    rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    exact ht
  have hend : cEndI.eval (headE k D x c m0 i st.data) = false := by
    show (low .W64 ((headE k D x c m0 i st.data).load 2 16 8) == low .W64 (offI.eval (headE k D x c m0 i st.data))) = _
    rw [low_W64, low_W64, L.cnt, offI_eval L hbx, beq_eq_false_iff_ne]
    intro h
    have := congrArg BitVec.toNat h
    rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)] at this
    omega
  have hrunl : cNoRunI.eval (headE k D x c m0 i st.data) = false := by
    show (low .W64 ((headE k D x c m0 i st.data).load 5 24 8) == low .W64 (BitVec.ofNat 64 0)) = _
    rw [low_W64, low_W64, L.runLen, beq_eq_false_iff_ne]
    intro h
    have := congrArg BitVec.toNat h
    rw [toNat_ofNat_lt (C.at_.words.part i ht).runLen.1] at this
    exact (hsh.task i ht).runLen this
  have hflag : (headE k D x c m0 i st.data).load 9 0 8 = BitVec.ofNat 64 0 := ProverX64V3Clmul.Trace.eval_load (by
    show WordAt st.data.dmem (cellOf D c + BitVec.ofNat 64 0) 8 0
    rw [BitVec.add_zero]
    exact hline.1)
  have hbusy : cBusyI.eval (headE k D x c m0 i st.data) = false := by
    simp only [cBusyI, SBool.eval, Sym.eval, hflag]
    decide
  obtain ⟨b, hb, hb01⟩ := hline.2.2.2.2.1
  have hst : (headE k D x c m0 i st.data).load 9 32 1 = BitVec.ofNat 64 b := ProverX64V3Clmul.Trace.eval_load hb
  have hdead : cDeadI.eval (headE k D x c m0 i st.data) = true → cFirstI.eval (headE k D x c m0 i st.data) = true →
      False := by
    simp only [cDeadI, cFirstI, stateI, SBool.eval, Sym.eval, hst]
    rcases hb01 with rfl | rfl <;> decide
  have hRd : ∀ p ∈ headRs D x c m0 i, ∀ q, InRange p.1 p.2 q → Rd0 D x c m0 γ q := fun p hp q hq => by
    rcases headRs_mem ht hp with rfl | rfl | ⟨hp, -⟩
    · exact rd_wr (jWr_stk (C.frame_stk hq))
    · exact rd_wr (jWr_cell hq)
    · exact rd_region hp hq
  have hWr : ∀ (r : Nat) (p : BitVec 64 × Nat), (headRs D x c m0 i)[r]? = some p → r ∉ [1, 2, 3, 4, 5, 6, 7, 8, 9] →
      ∀ q, InRange p.1 p.2 q → Wr0 D c m0 γ q := fun r p hp hr q hq => by
    have h9 : r < 10 := (List.getElem?_eq_some_iff.mp hp).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    obtain rfl : r = 0 := by omega
    cases hp
    exact jWr_stk (C.frame_stk hq)
  have hr8 : (headE k D x c m0 i st.data).load 2 8 8 = BitVec.ofNat 64 1 := L.one
  obtain ⟨S0, S1, S2, hw, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨Q0, Q1, Q2, Q3, Q4, Q5, hq, ⟨o1, r1⟩, o2, r2⟩,
    P0, P1, P2, P3, P4, P5, hp, ⟨o3, r3⟩, o4, r4⟩ := wH_ok x.v
  refine go C.at_.code hw hwf ⟨trivial, trivial, trivial, trivial⟩ hRd hWr hpc (C.head_match hi hrsp h13 h15 hbx)
    ⟨?_, ?_, ?_, trivial⟩
  · -- a chunk has one part
    rintro s ⟨-, ⟨hc, -⟩, -⟩
    exfalso
    have hc : (low .W64 (BinOp.apply .and .W64 ((headE k D x c m0 i st.data).load 2 8 8)
      ((headE k D x c m0 i st.data).load 2 8 8)) == low .W64 (BitVec.ofNat 64 0)) = true := hc
    rw [hr8] at hc
    exact absurd hc (by decide)
  · -- the 32-bit division
    rintro ⟨m1, pc1⟩ ⟨hm1, ⟨hs, -⟩, hpc1⟩
    change pc1 = _ at hpc1
    subst hpc1
    have hs : (low .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 ((headE k D x c m0 i st.data).load 2 16 8)
      ((headE k D x c m0 i st.data).load 2 8 8)) (BitVec.ofNat 64 32)) == low .W64 (BitVec.ofNat 64 0)) = true := hs
    have h32 : x.cnt < 2 ^ 32 := by
      rw [L.cnt, hr8] at hs
      have hsh : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
      simp only [BinOp.apply, low_W64, ext_W64, hsh, beq_iff_eq] at hs
      have := congrArg BitVec.toNat hs
      change ((BitVec.ofNat 64 x.cnt ||| BitVec.ofNat 64 1) >>> 32).toNat = (0#64).toNat at this
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by decide),
        Nat.shiftRight_eq_div_pow] at this
      have h1 : x.cnt ≤ x.cnt ||| 1 := Nat.left_le_or
      simp at this
      omega
    have hdi : m1.regs.get64 .r8 = BitVec.ofNat 64 1 := (hm1.regs _ _ a2).trans hr8
    have hax : m1.regs.get64 .rax = UnOp.apply .trunc .W32 (BitVec.ofNat 64 x.cnt) :=
      (hm1.regs _ _ a1).trans (by
        show UnOp.apply .trunc .W32 ((headE k D x c m0 i st.data).load 2 16 8) = _
        rw [L.cnt])
    have hlow1 : (low .W32 (BitVec.ofNat 64 1)).toNat = 1 := by decide
    have hlowt : (low .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 x.cnt))).toNat = x.cnt := by
      simp only [UnOp.apply]
      rw [toNat_low, toNat_ext, toNat_low, BitVec.toNat_ofNat]
      simp only [Width.bits]
      omega
    refine Eventually.bindR (step_divAcc (i := 0) (j := 1) (Or.inl rfl)
      (NativeRustcX64.Sym.Cfg.placed_infix C.at_.code (code_53 x.v)) hm1
      (by rw [hm1.regs _ _ a3]; rfl) (by rw [hdi]; decide)
      (by
        show BitVec.ofNat 64 x.cnt = _
        rw [udivW, hax, hdi, hlowt, hlow1, Nat.div_one])
      (by
        show 0 = _
        rw [umodW, hax, hdi, hlowt, hlow1, Nat.mod_one]
        rfl)) fun st2 ⟨hpc2, hm2⟩ => ?_
    refine go C.at_.code hp hwf ⟨trivial, trivial, trivial, trivial, rfl, trivial, trivial, trivial⟩ hRd hWr hpc2 hm2
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · rintro s ⟨-, ⟨h1, -⟩, -⟩
      have h1 : (!cInI.eval (headE k D x c m0 i st.data)) = true := h1
      rw [hin] at h1
      exact absurd h1 (by decide)
    · rintro s ⟨-, ⟨h1, -⟩, -⟩
      exact absurd (hend.symm.trans h1) (by decide)
    · rintro s ⟨-, ⟨h1, -⟩, -⟩
      exact absurd (hrunl.symm.trans h1) (by decide)
    · rintro s ⟨-, ⟨h1, h2, -⟩, -⟩
      exact (hdead h1 h2).elim
    · rintro s ⟨hm', -, hpc'⟩
      exact .done _ (C.tasked hi hF hdf hbx hm' o4 (regsOk_tail (regsOk_tail r4)) (.inr ⟨hpc'.1, hpc'.2,
        (regs_get hm' r4 (r := .rsp) (v := .ptr 0 0) (by simp)).trans (ofInt_zero _).symm⟩))
    · rintro s ⟨-, ⟨h1, -⟩, -⟩
      exact absurd (hbusy.symm.trans h1) (by decide)
    · rintro s ⟨hm', -, hpc'⟩
      exact .done _ (C.tasked hi hF hdf hbx hm' o3 (regsOk_tail r3) (.inl ⟨hpc',
        (regs_get hm' r3 (r := .rsp) (v := .ptr 0 8) (by simp)).trans (fr_add m0 0 8)⟩))
  · -- the 64-bit division
    rintro ⟨m1, pc1⟩ ⟨hm1, -, hpc1⟩
    change pc1 = _ at hpc1
    subst hpc1
    have hdi : m1.regs.get64 .r8 = BitVec.ofNat 64 1 := (hm1.regs _ _ b2).trans hr8
    have hax : m1.regs.get64 .rax = BitVec.ofNat 64 x.cnt := (hm1.regs _ _ b1).trans L.cnt
    have e1 : (BitVec.ofNat 64 1).toNat = 1 := rfl
    have e2 : (BitVec.ofNat 64 x.cnt).toNat = x.cnt := toNat_ofNat_lt (by omega)
    refine Eventually.bindR (step_divAcc (i := 0) (j := 1) (Or.inr rfl)
      (NativeRustcX64.Sym.Cfg.placed_infix C.at_.code (code_43 x.v)) hm1
      (by rw [hm1.regs _ _ b3]; rfl) (by rw [hdi]; decide)
      (by
        show BitVec.ofNat 64 x.cnt = _
        rw [udivW, hax, hdi, low_W64, low_W64, e1, e2, Nat.div_one])
      (by
        show 0 = _
        rw [umodW, hax, hdi, low_W64, low_W64, e1, e2, Nat.mod_one]
        rfl)) fun st2 ⟨hpc2, hm2⟩ => ?_
    refine go C.at_.code hq hwf ⟨trivial, trivial, trivial, rfl, trivial, trivial, trivial, trivial⟩ hRd hWr hpc2 hm2
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · rintro s ⟨-, ⟨h1, -⟩, -⟩
      exact absurd (hend.symm.trans h1) (by decide)
    · rintro s ⟨-, ⟨h1, -⟩, -⟩
      exact absurd (hrunl.symm.trans h1) (by decide)
    · rintro s ⟨-, ⟨h1, h2, -⟩, -⟩
      exact (hdead h1 h2).elim
    · rintro s ⟨hm', -, hpc'⟩
      exact .done _ (C.tasked hi hF hdf hbx hm' o2 (regsOk_tail (regsOk_tail r2)) (.inr ⟨hpc'.1, hpc'.2,
        (regs_get hm' r2 (r := .rsp) (v := .ptr 0 0) (by simp)).trans (ofInt_zero _).symm⟩))
    · rintro s ⟨-, ⟨h1, -⟩, -⟩
      exact absurd (hbusy.symm.trans h1) (by decide)
    · rintro s ⟨hm', -, hpc'⟩
      exact .done _ (C.tasked hi hF hdf hbx hm' o1 (regsOk_tail r1) (.inl ⟨hpc',
        (regs_get hm' r1 (r := .rsp) (v := .ptr 0 8) (by simp)).trans (fr_add m0 0 8)⟩))
    · rintro s ⟨-, ⟨h1, -⟩, -⟩
      exact absurd (hin.symm.trans h1) (by decide)

/-- **From a task taken to the next boundary**: the borrow, or `register`'s tail call into the C library. -/
theorem tasked_end (C : Cx D x k ka kf kr N0 c m0 γ st.data.dmem) (hi : i < c.stop)
    {line : BitVec 64 × Nat} (hline : ScratchAt st.data.dmem (cellOf D c) line) (htok : γ.tok c.worker = lineTok line)
    {s : MachineState} (T : Tasked k D x c m0 i st.data.dmem s) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ))
      (fun s => Post0 D (Loc D x i (At2 k D x)) c m0 e γ st (fun _ => False) s ∨
        RtCallIn (D.rt.at γ.rt) (D.tbs c.worker) (Rd0 D x c m0 γ) (Wr0 D c m0 γ) D.stop s
          (Post0 D (Loc D x i (At2 k D x)) c m0 e γ st fun _ => False)) s := by
  have hO := C.at_.entryOk
  have hroom := C.at_.roomRt
  have h0 := C.pre.stack
  have hsame : SameOutside st.data.dmem s.data.dmem (scratchRet m0 D.S) := T.same.mono fun q hq => C.frame_stk hq
  rcases T.place with ⟨hpc, hsp⟩ | ⟨hpc, hret, hsp⟩
  · -- the borrow
    refine .done _ (.inl (C.here rfl T.kept (hsame.mono fun q hq => jWr_stk hq) ⟨C.pre, T.df, hi,
      ⟨line, LocalJob.scratchAt_congr hline (fun q hq => hsame q (C.cell_stk hq)) fun j hj =>
        T.kept _ (hline.2.2.2.2.2.2.2.1 j hj), htok⟩, hsp, .inr hpc, T.r15, T.rbx, T.task, T.frame, T.blk⟩))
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
    refine hq2.cxa trivial (fun h => h) (fun _ h hr => C.at_.stop _ (.inr ⟨h, hr⟩)) (Nat.succ_ne_zero e) (Nat.le_refl _)
      (.of_sub C.pre.align (hsp2.trans (fr_zero m0)) (by decide) hC.df) hC.pc hC.dso fun σ' st' hp hl h1 h2 h3 => ?_
    -- the frame is above `register`'s 56 bytes, and the C library's
    have hab : ∀ o, o < 168 → st'.data.dmem.get? (fr m0 o) = s.data.dmem.get? (fr m0 o) := fun o ho =>
      (hq2.stack hO C.solid hp (C.fr_stk ho) (fr_above h0 (hsp2.trans (fr_zero m0)) (Nat.le_refl _) (by omega)
        ho)).trans (hC.same _ (fr_above h0 hrsp0 (Nat.le_refl _) (by omega) ho))
    have hreg : ∀ g, calleeSaved g = true → reg st'.data g = reg s.data g := fun g hg' =>
      (hp.1.1 g hg').trans (hC.saved.1 g hg')
    obtain ⟨-, hline'⟩ := hq2.line hO C.co C.solid hp hl hline htok
    have hblk : x.v.n (Frame [blkW x i] m0 st'.data.dmem) (reg st'.data .rbp = BitVec.ofNat 64 (x.part i).blk) := by
      have hin : ∀ w ∈ [blkW x i], 8 ≤ w.1 ∧ w.1 + 8 ≤ 160 := fun w hw => bodyW_at (x := x) (m0 := m0) (i := i)
        (cell := cellOf D c) (by rw [List.mem_singleton.mp hw]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      have hb := T.blk
      generalize x.v = v at hb
      cases v
      · exact Frame.keep hb hin fun o _ ho => hab o ho
      · exact (hreg .rbp rfl).trans hb
    refine ⟨C.pre, h3, hi, ⟨line, hline', htok⟩, ?_, .inl (h1.trans (hC.ret.trans hret)),
      (hreg .r15 rfl).trans T.r15, (hreg .rbx rfl).trans T.rbx, ⟨(hreg .r12 rfl).trans T.task.r12,
        (hreg .r14 rfl).trans T.task.r14⟩, Frame.keep T.frame (fun w hw => bodyW_at (capW_sub hw))
        fun o _ ho => hab o ho, hblk⟩
    rw [h2, hsp2]
    exact fr_add m0 0 8

/-- **The head**: from boundary `1 + 4 t` to `2 + 4 t`. -/
theorem head_seg (C : Cx D x k ka kf kr N0 c m0 γ st.data.dmem) (hi : i < c.stop)
    (hdf : st.data.df = false) (h : At1 k D x c m0 i (γ.tok c.worker) st) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ))
      (fun s => Post0 D (Loc D x i (At2 k D x)) c m0 e γ st (fun _ => False) s ∨
        RtCallIn (D.rt.at γ.rt) (D.tbs c.worker) (Rd0 D x c m0 γ) (Wr0 D c m0 γ) D.stop s
          (Post0 D (Loc D x i (At2 k D x)) c m0 e γ st fun _ => False)) st := by
  obtain ⟨⟨line, hline, htok⟩, hsp, hbx, h13, ⟨hpc, hax, hF⟩ | ⟨hpc, h15, hF⟩⟩ := h
  · refine (toRun (tls_run C hpc hsp hax h13 hF)).bindR fun s1 ⟨a1, a2, a3, a4, a8, a9, a5, a6, a7⟩ => ?_
    have hs : SameOutside st.data.dmem s1.data.dmem (scratchRet m0 D.S) := a6.mono fun q hq => C.frame_stk hq
    have C1 : Cx D x k ka kf kr N0 c m0 γ s1.data.dmem := C.move a5 (hs.mono fun q hq => jWr_stk hq)
    have hline1 : ScratchAt s1.data.dmem (cellOf D c) line :=
      LocalJob.scratchAt_congr hline (fun q hq => hs q (C.cell_stk hq)) fun j hj =>
        a5 _ (hline.2.2.2.2.2.2.2.1 j hj)
    refine (toRun (head_run C1 hi a1 a2 (a3.trans hdf) (a8.trans hbx) a9 a4 a7 hline1)).bindR fun s T => ?_
    exact tasked_end C hi hline htok { T with
      kept := fun q hq => T.kept q (a5 q hq)
      same := fun q hq => (T.same q hq).trans (a6 q hq) }
  · exact (toRun (head_run C hi hpc hsp hdf hbx h13 h15 hF hline)).bindR fun s T => tasked_end C hi hline htok T

end

end

#guard_axioms head_run
#guard_axioms head_seg

end ProverX64V3Clmul.Ntt.BuiltRows
