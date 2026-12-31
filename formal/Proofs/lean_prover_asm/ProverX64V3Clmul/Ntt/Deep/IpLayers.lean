module

public import ProverX64V3Clmul.Ntt.Deep.IpResize
public import ProverX64V3Clmul.Ntt.Deep.IpRows
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `DeepPass::in_place`'s closure on the pool: the calls of `run_layers` and of the sink

- `layers_run`: from the lines sized (157) to the return of `run_layers` (180). The lines hold the deep layers of the
  task's rows (`Rowed`).
- `sink_run`: from there to the sink's entry (`Sunk`).
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverX64V3Clmul.Ntt.GatheredRun (toRun regsOk scratchF_congr lines_words apart_of RunLayersWidePre LayersRd
  runLayersTables_pos nttEvals_pos)

set_option Elab.async false

@[expose] public section

/-- The RSP at `run_layers`' entry: 48 bytes below the closure's frame. -/
def lowB (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 208

/-- Task `i`'s rows after the deep layers: the block that the sink is handed. -/
def ipBlk (x : IpArgs) (d : DataMem) (i : Nat) : List K :=
  deepRows x.p x.lt (x.ft + i) (winBuf d x.w x.p.numNtts x.firstRow)

/-- **At the return of `run_layers`** (180): the lines `line` hold the task's rows. -/
structure Rowed [Host] (k : Nat) (D : Disp) (x : IpArgs) (c : Claim) (m0 : MachineData) (i : Nat)
    (line : BitVec 64 × Nat) (len : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 180)
  rsp : rspOf st.data = lowB m0 + 8#64
  df : st.data.df = false
  frame : Frame (bodyW x m0 (cellOf D c)) m0 st.data.dmem
  scr : ScratchF st.data.dmem (cellOf D c) line (2 ^ 64 - 1) len
  enough : x.chunk ≤ 8 * len
  task : Task x i (reg st.data)
  rbx : reg st.data .rbx = line.1
  rows : KsAt st.data.dmem line.1 (ipBlk x D.mem i)

/-- **At the sink's entry**: its arguments, the frame and the borrowed scratch. -/
structure Sunk [Host] (k : Nat) (D : Disp) (x : IpArgs) (c : Claim) (m0 : MachineData) (i : Nat)
    (line : BitVec 64 × Nat) (len : Nat) (st : MachineState) : Prop where
  pc : st.pc = x.s.entry
  ret : retOf st.data = Host.addrOf (k + 192)
  rsp : rspOf st.data = fr m0 0
  df : st.data.df = false
  frame : Frame (bodyW x m0 (cellOf D c)) m0 st.data.dmem
  scr : ScratchF st.data.dmem (cellOf D c) line (2 ^ 64 - 1) len
  enough : x.chunk ≤ 8 * len
  rows : KsAt st.data.dmem line.1 (ipBlk x D.mem i)
  rdi : reg st.data .rdi = x.s.data
  rsi : reg st.data .rsi = BitVec.ofNat 64 (x.firstRow + i * 2 ^ x.lt)
  rdx : reg st.data .rdx = line.1
  rcx : reg st.data .rcx = BitVec.ofNat 64 x.chunk
  r15 : reg st.data .r15 = BitVec.ofNat 64 i

end

public section

/-! ## The stack at `run_layers`' entry -/

section
variable {m0 m : MachineData} {N : Nat}

/-- The frame starts 48 bytes above it. -/
theorem low_fr (m0 : MachineData) (o : Nat) : lowB m0 + BitVec.ofNat 64 (48 + o) = fr m0 o :=
  fr_dn m0 (j := 208) (by decide) (by decide) o

theorem low_stk (h0 : StackOk m0 N) (hN : 208 ≤ N) {o : Nat} (ho : o < 216) :
    scratchRet m0 N (lowB m0 + BitVec.ofNat 64 o) := dn_stk h0 hN ho

theorem low_toNat (h0 : StackOk m0 N) (hN : 208 ≤ N) : (lowB m0).toNat = (rspOf m0).toNat - 208 := dn_toNat h0 hN

theorem low_in (h0 : StackOk m0 N) (hN : 208 ≤ N) {q : BitVec 64} (hq : InRange (lowB m0) 216 q) :
    scratchRet m0 N q := by
  rw [← BarFix.at_off (lowB m0) q]
  exact low_stk h0 hN hq

/-- The stack of a function entered at `j` bytes below the entry's RSP is on the claim's stack. -/
theorem callee_stk (h1 : N ≤ (rspOf m0).toNat) (h2 : (rspOf m0).toNat + 8 ≤ 2 ^ 64) {S j : Nat}
    (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 j) (hj : S + j ≤ N) {q : BitVec 64} (hq : scratchRet m S q) :
    scratchRet m0 N q := by
  have e := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := j) (by omega)
  have e1 : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - j - S := by
    rw [hr, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), e]
  have e2 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := N) h1
  unfold scratchRet at hq ⊢
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e1]; omega), e1] at hq
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e2]; omega), e2]
  omega

/-- A word of the frame, as a walk at `run_layers`' call loads it. -/
theorem Frame.loadLow [Kraken.Labels] {env : Env} {ws : List (Nat × BitVec 64)} (h : Frame ws m0 env.mem0)
    (hb : env.base 0 = lowB m0) {o : Nat} {v : BitVec 64} (hw : (o, v) ∈ ws) : env.load 0 (48 + o) 8 = v := by
  have e : WordAt env.mem0 (fr m0 o) 8 v.toNat := h.words (o, v) hw
  have ea : env.base 0 + BitVec.ofNat 64 (48 + o) = fr m0 o :=
    (congrArg (fun a => a + BitVec.ofNat 64 (48 + o)) hb).trans (low_fr m0 o)
  rw [← ea] at e
  exact load_addr (r := 0) (o := 48 + o) e

end

section
variable [Host] {Loc : Type} {D : Disp} {x : IpArgs} {k ka kf kr N0 : Nat} {P : SinkParts Loc} {Bad : BitVec 64 → Prop}
  {c : Claim} {m0 : MachineData} {γ : Ghost} {d : DataMem} {st : MachineState} {i : Nat} {line : BitVec 64 × Nat}
  {len : Nat} {q : BitVec 64}

/-- **A byte that the claims share**, for a claim in a state. -/
theorem Cx.shared (C : Cx D x k ka kf kr N0 P Bad c m0 γ d) (hq : x.R q) : (d.get? q).isSome ∧
    ¬ scratchRet m0 D.S q ∧ ¬ InWords (γ.tok c.worker) q ∧ d.get? q = D.mem.get? q := by
  obtain ⟨h1, h2, h3, -⟩ := C.at_.use hq
  exact ⟨(C.solid _ h2 h3).1, fun h => h1 (C.loc h), fun h => h3 (C.glob.hands C.co h), C.glob.words q hq⟩

/-- A task of the claim. -/
theorem Cx.task_lt (C : Cx D x k ka kf kr N0 P Bad c m0 γ d) (hi : i < c.stop) : i < x.tasks := by
  have h1 := C.co.2.1
  rw [C.at_.tasks] at h1
  omega

/-- The task's rows are in the window, a region of the job. -/
theorem Cx.row_rs (C : Cx D x k ka kf kr N0 P Bad c m0 γ d) (hi : i < c.stop)
    (hq : InRange (x.rowAddr i) (8 * x.chunk) q) : InRegions x.rs q := by
  have hle := C.at_.shape.task_le (C.task_lt hi)
  have hj : (q - x.rowAddr i).toNat < 8 * x.chunk := hq
  refine ⟨winRegion x.w x.p.numNtts x.held, by simp [IpArgs.rs], ?_⟩
  have e := BarFix.at_off (x.rowAddr i) q
  generalize (q - x.rowAddr i).toNat = j at hj e
  rw [← e]
  show InRange x.w (8 * x.len) (x.w + BitVec.ofNat 64 (8 * (i * x.chunk)) + BitVec.ofNat 64 j)
  rw [ProverAsm.Runtime.add_ofNat_add]
  exact ProverAsm.Runtime.inRange_ofLt (by omega)

/-- The task's rows are in the window. -/
theorem Cx.row_in (C : Cx D x k ka kf kr N0 P Bad c m0 γ d) (hi : i < c.stop)
    (hq : InRange (x.rowAddr i) (8 * x.chunk) q) : x.R q :=
  .inl (C.row_rs hi hq)

theorem Cx.row_nw (C : Cx D x k ka kf kr N0 P Bad c m0 γ d) (hi : i < c.stop) :
    NoWrap (x.rowAddr i) (8 * x.chunk) := by
  have hle := C.at_.shape.task_le (C.task_lt hi)
  have hw : NoWrap x.w (8 * x.len) := C.at_.nw (winRegion x.w x.p.numNtts x.held) (by simp [IpArgs.rs])
  have hp := C.at_.shape.chunk_pos
  unfold NoWrap at hw ⊢
  unfold IpArgs.rowAddr
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- The task's rows are not at the null address. -/
theorem Cx.row_ne (C : Cx D x k ka kf kr N0 P Bad c m0 γ d) (hi : i < c.stop) : x.rowAddr i ≠ 0 := fun h => by
  have hle := C.at_.shape.task_le (C.task_lt hi)
  have hw : NoWrap x.w (8 * x.len) := C.at_.nw (winRegion x.w x.p.numNtts x.held) (by simp [IpArgs.rs])
  have hp := C.at_.shape.chunk_pos
  unfold NoWrap at hw
  have e : (x.rowAddr i).toNat = x.w.toNat + 8 * (i * x.chunk) := toNat_add_ofNat _ _ (by omega)
  rw [h] at e
  refine C.at_.winNe (BitVec.eq_of_toNat_eq ?_)
  have e0 : (0 : BitVec 64).toNat = 0 := rfl
  omega

/-! ## `run_layers` -/

/-- **From 157 to `run_layers`' entry**: its arguments. -/
theorem enter_layers (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem)
    (Z : Sized k x m0 i (cellOf D c) line len st) (hi : i < c.stop) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (fun s => s.pc = Kraken.label! runLayersLabel ∧
      retOf s.data = Host.addrOf (k + 180) ∧ rspOf s.data = lowB m0 ∧ s.data.df = false ∧
      Kept st.data.dmem s.data.dmem ∧ SameOutside st.data.dmem s.data.dmem (InRange (lowB m0) 216) ∧
      Frame (bodyW x m0 (cellOf D c)) m0 s.data.dmem ∧ Task x i (reg s.data) ∧ reg s.data .rbx = line.1 ∧
      reg s.data .rdi = x.ntt ∧ reg s.data .rsi = line.1 ∧ reg s.data .rdx = BitVec.ofNat 64 x.chunk ∧
      reg s.data .rcx = x.rowAddr i ∧ reg s.data .r8 = BitVec.ofNat 64 x.chunk ∧
      reg s.data .r9 = BitVec.ofNat 64 x.p.logD ∧ stackArg s.data 1 = x.p.numNtts ∧
      stackArg s.data 2 = x.p.deepStart ∧ stackArg s.data 3 = x.p.logD - x.lt ∧ stackArg s.data 4 = x.ft + i ∧
      stackArg s.data 5 = 0) st := by
  have h0 := C.pre.stack
  have hN : 208 ≤ D.S := Nat.le_trans (Nat.le_add_left _ _) C.at_.roomLay
  have hsh := C.at_.shape
  have W := C.at_.words
  have ht := C.task_lt hi
  have hsub := hsh.sub_lt ht
  have hdim := hsh.dim
  have hds := hsh.deep
  obtain ⟨E, hE⟩ : ∃ E, E = wenv st.data [(lowB m0, 216), (x.a4, 8), (x.a7, 8), (x.a6, 8), (x.a5, 8),
    (cellOf D c, scratchCellBytes)] [1, 2, 3, 4, 5] (fun _ => 0) (Host.addrOf (k + 180)).toBitVec := ⟨_, rfl⟩
  have mem : ∀ p ∈ [(x.a4, 8), (x.a7, 8), (x.a6, 8), (x.a5, 8), (cellOf D c, scratchCellBytes)],
      p = (cellOf D c, scratchCellBytes) ∨ p ∈ x.rs := fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [IpArgs.rs]
  have hwf : E.WFRo := by
    rw [hE]
    refine wenv_wf1 (fun p hp => ?_) (fun r h1 h2 => ?_) fun p hp => ?_
    · rcases List.mem_cons.mp hp with rfl | hp
      · refine ⟨fun j hj => C.stk_map (low_stk h0 hN hj), ?_⟩
        have h1 := h0.1
        have h2 := h0.2.1
        show (lowB m0).toNat + 216 ≤ 2 ^ 64
        rw [low_toNat h0 hN]
        omega
      · rcases mem p hp with rfl | hp
        · exact ⟨C.cell_map, C.cell_nw⟩
        · exact (C.region hp).1
    · simp only [List.length_cons, List.length_nil] at h2
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · have hn : 0 < p.2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [scratchCellBytes]
      refine apart_of (by decide) hn fun q h1 h2 => ?_
      have hs := low_in h0 hN h1
      rcases mem p hp with rfl | hp
      · exact C.cell_stk h2 hs
      · exact (C.region hp).2 q h2 hs
  have hE0 : E.mem0 = st.data.dmem := by rw [hE]; rfl
  have hb0 : E.regions[0]? = some (lowB m0, 216) := by rw [hE]; rfl
  have fl : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ bodyW x m0 (cellOf D c) → E.load 0 (48 + o) 8 = v := fun h =>
    Frame.loadLow (by rw [hE0]; exact Z.frame) (by rw [hE]; rfl) h
  have l4 : E.load 0 104 8 = x.a4 := fl (o := 56) (by simp [bodyW, capW])
  have l7 : E.load 0 96 8 = x.a7 := fl (o := 48) (by simp [bodyW])
  have l6 : E.load 0 120 8 = x.a6 := fl (o := 72) (by simp [bodyW, capW])
  have l5 : E.load 0 128 8 = x.a5 := fl (o := 80) (by simp [bodyW, capW])
  have lc : E.load 0 56 8 = cellOf D c := fl (o := 8) (by simp [bodyW, capW, headW])
  have ln : E.load 0 112 8 = x.ntt := fl (o := 64) (by simp [bodyW, capW])
  have v1 : E.load 1 0 8 = BitVec.ofNat 64 x.p.logD := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load (C.word0 (a := x.a4) (r := 8) (by simp [IpArgs.rs]) W.logD (by decide))
  have v2 : E.load 2 0 8 = BitVec.ofNat 64 (x.p.logD - x.lt) := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load (C.word0 (a := x.a7) (r := 8) (by simp [IpArgs.rs]) W.outer (by decide))
  have v3 : E.load 3 0 8 = BitVec.ofNat 64 x.p.deepStart := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load (C.word0 (a := x.a6) (r := 8) (by simp [IpArgs.rs]) W.deep (by decide))
  have v4 : E.load 4 0 8 = BitVec.ofNat 64 x.p.numNtts := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load (C.word0 (a := x.a5) (r := 8) (by simp [IpArgs.rs]) W.ntts (by decide))
  have v5 : E.load 5 16 8 = line.1 := by
    rw [hE]
    exact load_addr Z.scr.2.2.1
  have hm : Match E sG st.data := by
    subst hE
    exact match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨Z.rsp.trans (low_fr m0 8).symm, trivial⟩ trivial
      trivial ⟨l4.trans (ofInt_zero _), l7.trans (ofInt_zero _), l6.trans (ofInt_zero _), l5.trans (ofInt_zero _),
        lc.trans (ofInt_zero _), trivial⟩
  obtain ⟨ok, hrs⟩ := wG_ok
  have hc := hsh.fits
  have hlen : 8 * len < 2 ^ 64 := by
    have h1 := Z.scr.2.2.2.1.2
    have h2 : line.1.toNat + 64 * line.2 ≤ 2 ^ 64 := Z.scr.2.2.2.2.2.2.1
    have h3 := hsh.chunk_pos
    have := Z.enough
    omega
  have hq : ∀ p ∈ [(lowB m0, 216), (x.a4, 8), (x.a7, 8), (x.a6, 8), (x.a5, 8), (cellOf D c, scratchCellBytes)],
      ∀ q, InRange p.1 p.2 q → Rd0 D x c m0 γ q := fun p hp q hq => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact rd_wr (jWr_stk (low_in h0 hN hq))
    · rcases mem p hp with rfl | hp
      · exact rd_wr (jWr_cell hq)
      · exact .inl (.inl ⟨p, hp, hq⟩)
  subst hE
  refine go C.at_.code wG_run hwf ⟨trivial, rfl, trivial⟩ hq (fun r p hp hr q hq => ?_) Z.pc hm ⟨?_, ?_, trivial⟩
  · have hr6 := (List.getElem?_eq_some_iff.mp hp).1
    simp only [List.length_cons, List.length_nil] at hr6
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain rfl : r = 0 := by omega
    cases hp
    exact jWr_stk (low_in h0 hN hq)
  · -- the lines are not shorter than the task
    rintro s ⟨-, ⟨h1, -⟩, -⟩
    exfalso
    have h1 : (!(low .W64 (reg st.data .rsi)).ult (low .W64 (reg st.data .r12)) &&
      !(low .W64 (reg st.data .rsi) == low .W64 (reg st.data .r12))) = true := h1
    rw [low_W64, low_W64, Z.rsi, Z.r12, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at h1
    obtain ⟨h1, h2⟩ := h1
    have h1 : decide ((BitVec.ofNat 64 x.chunk).toNat < (BitVec.ofNat 64 (8 * len)).toNat) = false := h1
    have h1 := of_decide_eq_false h1
    rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt hlen] at h1
    have := Z.enough
    rw [show x.chunk = 8 * len by omega, beq_self_eq_true] at h2
    cases h2
  · rintro s ⟨hm', -, hpc⟩
    obtain ⟨u1, u2, u3, u4⟩ := slots_leaf hm' hwf hb0 ok
    have hsp : rspOf s.data = lowB m0 := (regs_get hm' hrs List.mem_cons_self).trans (ofInt_zero _).symm
    have arg : ∀ {j : Nat} {w : Sym} {v : Nat}, (8 * j, w) ∈ [(8, Sym.load 4 0 8), (16, .load 3 0 8),
        (24, .load 2 0 8), (32, .reg .r14), (40, .lit 0)] → 8 * j + 8 ≤ 216 → w.eval (wenv st.data [(lowB m0, 216),
          (x.a4, 8), (x.a7, 8), (x.a6, 8), (x.a5, 8), (cellOf D c, scratchCellBytes)] [1, 2, 3, 4, 5] (fun _ => 0)
          (Host.addrOf (k + 180)).toBitVec) = BitVec.ofNat 64 v → v < 2 ^ 64 → stackArg s.data j = v :=
      fun {j w v} h1 h2 h3 h4 => by
        have e := (u3 _ h1 h2).2
        rw [h3, toNat_ofNat_lt h4] at e
        show wordOf s.data.dmem (rspOf s.data + BitVec.ofNat 64 (8 * j)) 8 = v
        rw [hsp]
        exact e
    have hn61 : x.p.numNtts ≤ x.chunk := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have h63 : 2 ^ (x.p.logD - x.lt) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    refine .done _ ⟨hpc.1, hpc.2, hsp, hm'.df.trans Z.df, u1, u2, Z.frame.move (fun _ hw => bodyW_at hw)
        fun o h8 ho _ => ?_, Z.task.leaf hm' (fun _ => rfl) hrs fun w hw => by
          simp only [List.mem_cons]
          exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hw))))))),
      (regs_get hm' hrs (r := .rbx) (v := .load 5 16 8) (by simp)).trans v5,
      (regs_get hm' hrs (r := .rdi) (v := .load 0 112 8) (by simp)).trans ln,
      (regs_get hm' hrs (r := .rsi) (v := .load 5 16 8) (by simp)).trans v5,
      (regs_get hm' hrs (r := .rdx) (v := .reg .rsi) (by simp)).trans Z.rsi,
      (regs_get hm' hrs (r := .rcx) (v := .reg .r13) (by simp)).trans Z.task.r13,
      (regs_get hm' hrs (r := .r8) (v := .reg .rbp) (by simp)).trans Z.task.rbp,
      (regs_get hm' hrs (r := .r9) (v := .load 1 0 8) (by simp)).trans v1,
      arg (j := 1) (w := .load 4 0 8) (by simp) (by decide) v4 (by omega),
      arg (j := 2) (w := .load 3 0 8) (by simp) (by decide) v3 (by omega),
      arg (j := 3) (w := .load 2 0 8) (by simp) (by decide) v2 (by omega),
      arg (j := 4) (w := .reg .r14) (by simp) (by decide) Z.task.r14 (by omega),
      arg (j := 5) (w := .lit 0) (by simp) (by decide) rfl (by decide)⟩
    have e := u4 (48 + o) (by omega) (by omega) fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
    rwa [low_fr] at e

/-- **`run_layers` on a task**: from 157 to its return. -/
theorem layers_run (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (ht : γ.tok c.worker = lineTok line)
    (Z : Sized k x m0 i (cellOf D c) line len st) (hi : i < c.stop) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ)) (fun s =>
      Kept st.data.dmem s.data.dmem ∧ SameOutside st.data.dmem s.data.dmem (Wr0 D c m0 γ) ∧
        Rowed k D x c m0 i line len s) st := by
  have h0 := C.pre.stack
  have hlay := C.at_.roomLay
  have hN : 208 ≤ D.S := Nat.le_trans (Nat.le_add_left _ _) hlay
  have hsh := C.at_.shape
  have hdim := hsh.dim
  have hds := hsh.deep
  have hle := hsh.le
  have hfit := hsh.fits
  have hcp := hsh.chunk_pos
  refine (toRun (enter_layers C Z hi)).bindR fun s1
    ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ => ?_
  have hsame1 : SameOutside st.data.dmem s1.data.dmem (scratchRet m0 D.S) := a6.mono fun q hq => low_in h0 hN hq
  have C1 := C.move a5 (hsame1.mono fun q hq => jWr_stk hq)
  have hscr1 : ScratchF s1.data.dmem (cellOf D c) line (2 ^ 64 - 1) len :=
    scratchF_congr Z.scr (fun q hq => hsame1 q (C.cell_stk hq)) fun a ha => a5 _ (Z.scr.2.2.2.2.2.2.2.1 a ha)
  have hllen : len ≤ line.2 := Z.scr.2.2.2.1.2
  have hlnw : line.1.toNat + 64 * line.2 ≤ 2 ^ 64 := Z.scr.2.2.2.2.2.2.1
  have hlmap : Mapped s1.data.dmem line.1 (64 * line.2) := hscr1.2.2.2.2.2.2.2.1
  have hen := Z.enough
  -- the task's words are in the worker's lines
  have hl : ∀ q, InRange line.1 (8 * x.chunk) q → InWords (γ.tok c.worker) q := fun q hq => lines_words ht (by
    have : (q - line.1).toNat < 8 * x.chunk := hq
    show (q - line.1).toNat < 64 * line.2
    omega)
  obtain ⟨xs, hxl, hxs⟩ := words_at (d := s1.data.dmem) (a := line.1) (n := x.chunk) (fun j hj => hlmap j (by omega))
    (by unfold NoWrap; omega)
  obtain ⟨ys, hy⟩ : ∃ ys, ys = taskWords x D.mem i := ⟨_, rfl⟩
  have hyl : ys.length = x.chunk := by rw [hy]; exact length_taskWords
  have rowIn : ∀ j < 8 * x.chunk, x.R (x.rowAddr i + BitVec.ofNat 64 j) := fun j hj =>
    C.row_in hi (ProverAsm.Runtime.inRange_ofLt hj)
  have hys : KsAt s1.data.dmem (x.rowAddr i) ys := by
    rw [hy]
    refine ProverX64V3Clmul.Ntt.HandOver.ksAt_of_agree (window_rows hsh (fun j hj => (C.at_.use (rowIn j hj)).2.1)
      (C.row_nw hi)) fun j hj => (C1.shared (rowIn j ?_)).2.2.2
    rwa [length_taskWords] at hj
  -- the callee's stack
  have hroom : D.rt.budget + N0 + 208 ≤ D.S := hlay
  have hcs : ∀ q, scratchRet s1.data (D.rt.budget + N0) q → scratchRet m0 D.S q := fun q hq =>
    callee_stk h0.1 h0.2.1 a3 hroom hq
  have hst : StackOk s1.data (D.rt.budget + N0) := by
    have h1 := h0.1
    have h2 := h0.2.1
    have e := low_toNat h0 hN
    refine ⟨by rw [a3, e]; omega, by rw [a3, e]; omega, fun j hj => C1.stk_map (hcs _ ?_)⟩
    exact ProverAsm.Runtime.inRange_ofLt hj
  -- a region that the claims share
  have shared : ∀ {b : BitVec 64} {n : Nat}, 0 < n → NoWrap b n → (∀ q, InRange b n q → x.R q) →
      OffStack s1.data (D.rt.budget + N0) b n ∧ Apart b n line.1 (8 * xs.length) := fun {b n} hn hw hR =>
    ⟨⟨hw, apart_of hn (by omega) fun q h1 h2 => (C1.shared (hR q h1)).2.1 (hcs q h2)⟩,
      apart_of hn (by omega) fun q h1 h2 => (C1.shared (hR q h1)).2.2.1 (hl q (by rwa [hxl] at h2))⟩
  have reg_rs : ∀ {r : BitVec 64 × Nat}, r ∈ x.rs → ∀ q, InRange r.1 r.2 q → x.R q := fun hr q hq => .inl ⟨_, hr, hq⟩
  have ntt_rs : ∀ r ∈ nttRegions x.ntt x.ev x.tb x.p.logD, r ∈ x.rs := fun r hr =>
    List.mem_append_right _ (List.mem_append_left _ hr)
  have tab_rs : ∀ t ∈ runLayersTables, (addrOf t.1, t.2.length) ∈ x.rs := fun t ht =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨t, List.mem_append_left _ ht, rfl⟩))
  have hgm : "memcpy" ∈ runtimeSyms := by decide
  obtain ⟨g1, g2, -⟩ := C1.ghost.1.2.2.1 _ hgm
  have hgr : ∀ q, InRange (gotAddr "memcpy") 8 q → x.R q := fun q hq => .inr ⟨"memcpy", by decide, hq⟩
  have hargm : ∀ q, InRange (off (rspOf s1.data) 8) 48 q → scratchRet m0 D.S q := fun q hq => by
    have hj : (q - off (rspOf s1.data) 8).toNat < 48 := hq
    have e := BarFix.at_off (off (rspOf s1.data) 8) q
    generalize (q - off (rspOf s1.data) 8).toNat = j at hj e
    rw [← e, a3, off, ProverAsm.Runtime.add_ofNat_add]
    exact low_stk h0 hN (by omega)
  -- where the table is not empty
  have hb0 : 0 < 8 * (ipArgs x i line.1 xs ys).buf.length := by
    show 0 < 8 * xs.length
    omega
  have hbq : ∀ q, InRange (ipArgs x i line.1 xs ys).bufPtr (8 * (ipArgs x i line.1 xs ys).buf.length) q →
      InWords (γ.tok c.worker) q := fun q hq => hl q (by
    have hq : InRange line.1 (8 * xs.length) q := hq
    rwa [hxl] at hq)
  have hnwl : NoWrap line.1 (8 * x.chunk) := by
    unfold NoWrap
    omega
  have hcall : ∀ (hpos : 0 < x.p.logD), RunLayersWidePre (D.rt.budget + N0) x.p.logD x.ev x.tb
      (ipArgs x i line.1 xs ys) s1.data := fun hpos => by
    refine ⟨a4, ?_, hst, fun t ht => ?_, fun t ht => ?_, ⟨g1, g2⟩, fun q hq => ⟨fun h => (C1.shared (hgr q hq)).2.1
        (hcs q h), fun h => (C1.shared (hgr q hq)).2.2.1 (hbq q h)⟩, ?_, fun r hr => ?_, b2, ?_, hxs,
      ⟨?_, apart_of hb0 (by omega) fun q h1 h2 => C1.tok_stk (hbq q h1) (hcs q h2)⟩, ?_,
      hsh.pos, ⟨b4, C.row_ne hi, ?_, hyl.trans hxl.symm, hys, ?_, ?_⟩, ?_, ⟨b7, b8, b9, b10, b11⟩, rfl,
      fun j hj => C1.stk_map (hargm _ (ProverAsm.Runtime.inRange_ofLt hj)), ⟨?_, apart_of (by decide) hb0
        fun q h1 h2 => C1.tok_stk (hbq q h2) (hargm q h1)⟩,
      ⟨?_, hds, Nat.le_refl _, hdim, hsh.sub_lt (C.task_lt hi)⟩⟩
    · have e := low_toNat h0 hN
      have h16 := C.pre.align
      have h1 := h0.1
      rw [a3, e]
      omega
    · have hr := tab_rs t ht
      have h1 := (C1.region hr).1
      have g := shared (runLayersTables_pos t ht) h1.2 (reg_rs hr)
      exact ⟨⟨fun j hj => (C1.shared (reg_rs hr _ (ProverAsm.Runtime.inRange_ofLt hj))).2.2.2.trans
        (C.at_.words.tabs t (List.mem_append_left _ ht) j hj), C.at_.aligned t (List.mem_append_left _ ht)⟩, h1.1, h1.2,
        g.1.2⟩
    · have hr := tab_rs t ht
      exact apart_of hb0 (runLayersTables_pos t ht) fun q h1 h2 => (C1.shared (reg_rs hr q h2)).2.2.1 (hbq q h1)
    · rw [b1]
      exact nttAt_agree C.at_.words.table fun r hr j hj =>
        (C1.shared (reg_rs (ntt_rs r hr) _ (ProverAsm.Runtime.inRange_ofLt hj))).2.2.2
    · rw [b1] at hr
      have hp : 0 < r.2 := by
        simp only [nttRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact (by decide : 0 < nttBytes)
        · exact Nat.mul_pos (by decide) (nttEvals_pos hpos)
        · exact Nat.mul_pos (by decide) hpos
      exact shared hp (C.at_.nw r (ntt_rs r hr)) (reg_rs (ntt_rs r hr))
    · show (reg s1.data .rdx).toNat = xs.length
      rw [b3, toNat_ofNat_lt (by omega), hxl]
    · show line.1.toNat + 8 * xs.length ≤ 2 ^ 64
      rw [hxl]
      omega
    · show xs.length = 2 ^ (x.p.logD - (x.p.logD - x.lt)) * x.p.numNtts
      rw [hxl, Nat.sub_sub_self hle, x.chunk_eq]
    · show (reg s1.data .r8).toNat = ys.length
      rw [b5, toNat_ofNat_lt (by omega), hyl]
    · rw [hyl]
      exact (shared (by omega) (C.row_nw hi) fun q => C.row_in hi).1
    · rw [hyl]
      exact (shared (by omega) (C.row_nw hi) fun q => C.row_in hi).2
    · show (reg s1.data .r9).toNat = x.p.logD
      rw [b6, toNat_ofNat_lt (by omega)]
    · have e := low_toNat h0 hN
      have h1 := h0.1
      have h2 := h0.2.1
      show (rspOf s1.data).toNat + 56 ≤ 2 ^ 64
      rw [a3, e]
      omega
    · show x.p.logD - x.lt ≤ x.p.deepStart
      have := hsh.sub
      omega
  -- the call's entry has `RunLayersPre`'s clauses on the GOT slot: the task's rows hold no byte of a GOT slot
  have _hG : ProverX64V3Clmul.Ntt.GatheredRun.LayersGot (D.rt.budget + N0) (ipArgs x i line.1 xs ys) s1.data :=
    (hcall hsh.dimPos).layersGot fun s hs q hq hq' => by
      have hs' : some (x.rowAddr i, ys) = some s := hs
      obtain rfl := Option.some.inj hs'
      have hq'' : InRange (x.rowAddr i) (8 * ys.length) q := hq'
      rw [hyl] at hq''
      exact C.at_.rsGot q (C.row_rs hi hq'') "memcpy" hgm (q - gotAddr "memcpy").toNat hq
        (by rw [BarFix.at_off]; exact BarFix.self q)
  have R := C.at_.layers x.p.logD x.ev x.tb (ipArgs x i line.1 xs ys) D.rt (Rd0 D x c m0 γ) (Wr0 D c m0 γ) s1.data
    (hcall hsh.dimPos) (fun q hq => ?_) fun q hq => ?_
  · have es : (⟨s1.data, Kraken.label! runLayersLabel⟩ : MachineState) = s1 := by
      show _ = (⟨s1.data, s1.pc⟩ : MachineState)
      rw [a1]
    rw [es] at R
    refine Eventually.monoR R fun s hs => ?_
    obtain ⟨p1, p2, Q⟩ := hs
    have hsame2 : SameOutside s1.data.dmem s.data.dmem fun q =>
        InRange line.1 (8 * xs.length) q ∨ scratch s1.data (D.rt.budget + N0) q := Q.same
    have hw : ∀ q, InRange line.1 (8 * xs.length) q ∨ scratch s1.data (D.rt.budget + N0) q → Wr0 D c m0 γ q :=
      fun q hq => hq.elim (fun hq => jWr_tok (hl q (by rwa [hxl] at hq))) fun hq => jWr_stk (hcs q (BarFix.toRet hq))
    have hk2 : Kept s1.data.dmem s.data.dmem := Q.saved.2
    have hreg : ∀ g, calleeSaved g = true → reg s.data g = reg s1.data g := Q.saved.1
    refine ⟨fun q hq => hk2 q (a5 q hq), fun q hq => (hsame2 q fun h => hq (hw q h)).trans
        (hsame1 q fun h => hq (jWr_stk h)), p1.trans a2, by rw [p2, a3], Q.df,
      a7.move (fun _ hw => bodyW_at hw) fun o _ ho _ => hsame2 _ fun h => ?_,
      scratchF_congr hscr1 (fun q hq => hsame2 q fun h => ?_) fun a ha => hk2 _ (hlmap a ha), hen,
      a8.of_regs (hreg _ rfl) (hreg _ rfl) (hreg _ rfl) (hreg _ rfl), (hreg _ rfl).trans a9, ?_⟩
    · exact h.elim (fun h => C1.tok_stk (hl _ (by rwa [hxl] at h)) (C1.fr_stk ho))
        (fr_above h0 a3 (by decide) hroom ho)
    · exact h.elim (fun h => C1.tok_cell (hl _ (by rwa [hxl] at h)) hq) fun h => C1.cell_stk hq (hcs q (BarFix.toRet h))
    · -- the rows
      unfold ipBlk
      rw [deepRows_eq]
      refine ProverAsm.Commit.X64.Keep.ksAt_ofFn (f := fun r l => ProverAsm.Model.Ntt.layers
        (ProverAsm.Model.Ntt.AdditiveNtt.standard x.p.logD).twiddle x.p.logD x.p.deepStart (x.p.logD - x.p.deepStart)
        (winBuf D.mem x.w x.p.numNtts x.firstRow) ((x.ft + i) * 2 ^ x.lt + r) l) (by
        rw [← x.chunk_eq]
        exact hnwl) fun r hr l hl => ?_
      have h := Q.rows r (by
        show r < 2 ^ (x.p.logD - (x.p.logD - x.lt))
        rwa [Nat.sub_sub_self hle]) l hl
      rw [hy, layersWide_deep hsh line.1 xs hr hl] at h
      exact h
  · -- what it reads
    rcases hq with ⟨r, hr, hq⟩ | ⟨p, hp, hq⟩ | hq | hq | hq | hq
    · rcases List.mem_append.mp hr with hr | hr
      · rw [b1] at hr
        exact .inl (reg_rs (ntt_rs r hr) q hq)
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
        exact .inl (reg_rs (tab_rs u hu) q hq)
    · have hp : some (x.rowAddr i, ys) = some p := hp
      cases hp
      exact .inl (C.row_in hi (by rwa [hyl] at hq))
    · exact .inl (hgr q hq)
    · exact rd_wr (jWr_tok (hl q (by
        have hq : InRange line.1 (8 * xs.length) q := hq
        rwa [hxl] at hq)))
    · exact rd_wr (jWr_stk (hcs q hq))
    · exact rd_wr (jWr_stk (hargm q hq))
  · -- what it writes
    rcases hq with hq | hq
    · have hq : InRange line.1 (8 * xs.length) q := hq
      exact jWr_tok (hl q (by rwa [hxl] at hq))
    · exact jWr_stk (hcs q (BarFix.toRet hq))

/-! ## The sink -/

/-- **From `run_layers`' return to the sink's entry.** -/
theorem sink_run (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (Z : Rowed k D x c m0 i line len st)
    (hlt : γ.tok c.worker = lineTok line) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (fun s => Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem (Wr0 D c m0 γ) ∧ Sunk k D x c m0 i line len s) st := by
  have h0 := C.pre.stack
  have hN : 208 ≤ D.S := Nat.le_trans (Nat.le_add_left _ _) C.at_.roomLay
  have hsh := C.at_.shape
  have W := C.at_.words
  have hvt : (x.s.vtable + BitVec.ofNat 64 vtableCall, 8) ∈ x.rs := by simp [IpArgs.rs]
  obtain ⟨E, hE⟩ : ∃ E, E = wenv st.data [(lowB m0, 216), (x.a8, 16), (x.a9, 8),
    (x.s.vtable + BitVec.ofNat 64 vtableCall, 8)] [1, 2, 3] (fun _ => 0) (Host.addrOf (k + 192)).toBitVec := ⟨_, rfl⟩
  have mem : ∀ p ∈ [(x.a8, 16), (x.a9, 8), (x.s.vtable + BitVec.ofNat 64 vtableCall, 8)], p ∈ x.rs ∧ 0 < p.2 :=
    fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> simp [IpArgs.rs]
  have hwf : E.WFRo := by
    rw [hE]
    refine wenv_wf1 (fun p hp => ?_) (fun r h1 h2 => ?_) fun p hp => ?_
    · rcases List.mem_cons.mp hp with rfl | hp
      · refine ⟨fun j hj => C.stk_map (low_stk h0 hN hj), ?_⟩
        have h1 := h0.1
        have h2 := h0.2.1
        show (lowB m0).toNat + 216 ≤ 2 ^ 64
        rw [low_toNat h0 hN]
        omega
      · exact (C.region (mem p hp).1).1
    · simp only [List.length_cons, List.length_nil] at h2
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · exact apart_of (by decide) (mem p hp).2 fun q h1 h2 => (C.region (mem p hp).1).2 q h2 (low_in h0 hN h1)
  have hE0 : E.mem0 = st.data.dmem := by rw [hE]; rfl
  have hb0 : E.regions[0]? = some (lowB m0, 216) := by rw [hE]; rfl
  have fl : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ bodyW x m0 (cellOf D c) → E.load 0 (48 + o) 8 = v := fun h =>
    Frame.loadLow (by rw [hE0]; exact Z.frame) (by rw [hE]; rfl) h
  have l8 : E.load 0 136 8 = x.a8 := fl (o := 88) (by simp [bodyW, capW])
  have l9 : E.load 0 88 8 = x.a9 := fl (o := 40) (by simp [bodyW, capW])
  have ln : E.load 0 72 8 = BitVec.ofNat 64 x.chunk := fl (o := 24) (by simp [bodyW, capW])
  have v1 : E.load 1 0 8 = x.s.data := by
    rw [hE]
    exact load_addr (C.word0 (a := x.a8) (r := 16) (by simp [IpArgs.rs]) W.sink (by decide))
  have v2 : E.load 1 8 8 = x.s.vtable := by
    rw [hE]
    exact load_addr (C.word (a := x.a8) (r := 16) (by simp [IpArgs.rs]) W.vtable (by decide))
  have hlt63 : x.lt ≤ 63 := Nat.le_trans hsh.le hsh.dim
  have v3 : E.load 2 0 1 = BitVec.ofNat 64 x.lt := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load
      (low_byte (C.word0 (a := x.a9) (r := 8) (by simp [IpArgs.rs]) W.logTask (by decide)) (by omega))
  have v4 : E.load 3 0 8 = x.s.entry.toBitVec := by
    rw [hE]
    refine load_addr ?_
    show WordAt st.data.dmem (x.s.vtable + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 0) 8 _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact W.slot.1.of_agree fun j hj => C.glob.region hvt j hj
  have hm : Match E sI st.data := by
    subst hE
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨Z.rsp, trivial⟩ trivial trivial
      ⟨l8.trans (ofInt_zero _), l9.trans (ofInt_zero _), v2.trans ?_, trivial⟩
    show x.s.vtable = x.s.vtable + BitVec.ofNat 64 vtableCall + BitVec.ofInt 64 (-40)
    rw [BitVec.add_assoc, show BitVec.ofNat 64 vtableCall + BitVec.ofInt 64 (-40) = 0#64 by decide, BitVec.add_zero]
  obtain ⟨ok, hrs⟩ := wI_ok
  have hq : ∀ p ∈ [(lowB m0, 216), (x.a8, 16), (x.a9, 8), (x.s.vtable + BitVec.ofNat 64 vtableCall, 8)],
      ∀ q, InRange p.1 p.2 q → Rd0 D x c m0 γ q := fun p hp q hq => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact rd_wr (jWr_stk (low_in h0 hN hq))
    · exact .inl (.inl ⟨p, (mem p hp).1, hq⟩)
  subst hE
  refine go C.at_.code wI_run hwf ⟨trivial, rfl, trivial⟩ hq (fun r p hp hr q hq => ?_) Z.pc hm ⟨?_, ?_, trivial⟩
  · have hr4 := (List.getElem?_eq_some_iff.mp hp).1
    simp only [List.length_cons, List.length_nil] at hr4
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain rfl : r = 0 := by omega
    cases hp
    exact jWr_stk (low_in h0 hN hq)
  · -- there is a sink
    rintro s ⟨-, ⟨h1, -⟩, -⟩
    exfalso
    have h1 : (low .W64 (BinOp.apply .and .W64 (Env.load _ 1 0 8) (Env.load _ 1 0 8)) ==
      low .W64 (BitVec.ofNat 64 0)) = true := h1
    rw [v1] at h1
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h1
    exact C.at_.dataNe h1
  · rintro s ⟨hm', -, hpc⟩
    obtain ⟨u1, u2, -, u4⟩ := slots_leaf hm' hwf hb0 ok
    have hs2 : SameOutside st.data.dmem s.data.dmem (InRange (fr m0 0) 8) := fun q hq => by
      by_cases hin : InRange (lowB m0) 216 q
      · have hj : (q - lowB m0).toNat < 216 := hin
        have e := BarFix.at_off (lowB m0) q
        generalize (q - lowB m0).toNat = j at hj e
        subst e
        refine u4 j hj (fun hw => hq ?_) fun w hw => absurd hw List.not_mem_nil
        rw [show j = 48 + (j - 48) by omega, low_fr, ← Nat.zero_add (j - 48), ← fr_add]
        exact ProverAsm.Runtime.inRange_ofLt (by omega)
      · exact u2 q hin
    have hstk : ∀ q, InRange (fr m0 0) 8 q → scratchRet m0 D.S q := fun q hq => C.frame_stk (by
      have : (q - fr m0 0).toNat < 8 := hq
      show (q - fr m0 0).toNat < 168
      omega)
    have hk : Kept st.data.dmem s.data.dmem := u1
    have hrows : ∀ a, InRange line.1 (64 * line.2) a → s.data.dmem.get? a = st.data.dmem.get? a := fun a ha =>
      hs2 a fun h => C.tok_stk (lines_words hlt ha) (hstk a h)
    have hen := Z.enough
    have hllen : len ≤ line.2 := Z.scr.2.2.2.1.2
    refine .done _ ⟨hk, hs2.mono fun q hq => jWr_stk (hstk q hq), ?_, hpc.2, ?_, hm'.df.trans Z.df,
      Z.frame.move (fun _ hw => bodyW_at hw) fun o h8 ho _ => hs2 _ fun h => ?_,
      scratchF_congr Z.scr (fun q hq => hs2 q fun h => C.cell_stk hq (hstk q h)) fun a ha =>
        hk _ (Z.scr.2.2.2.2.2.2.2.1 a ha), hen,
      ProverX64V3Clmul.Ntt.HandOver.ksAt_of_agree Z.rows fun j hj => hrows _ ?_,
      (regs_get hm' hrs (r := .rdi) (v := .load 1 0 8) (by simp)).trans v1, ?_,
      (regs_get hm' hrs (r := .rdx) (v := .reg .rbx) (by simp)).trans Z.rbx,
      (regs_get hm' hrs (r := .rcx) (v := .load 0 72 8) (by simp)).trans ln,
      (regs_get hm' hrs (r := .r15) (v := .reg .r15) (by simp [keepRs])).trans Z.task.r15⟩
    · refine Eq.trans hpc.1 ?_
      show Int64.ofBitVec (Env.load _ 3 0 8) = _
      rw [v4]
      exact Int64.ofBitVec_toBitVec _
    · exact (regs_get hm' hrs List.mem_cons_self).trans (low_fr m0 0)
    · have h : (fr m0 o - fr m0 0).toNat < 8 := h
      rw [← Nat.zero_add o, ← fr_add, toNat_add_ofNat_sub _ (by omega)] at h
      omega
    · rw [ipBlk, length_deepRows, ← x.chunk_eq] at hj
      exact ProverAsm.Runtime.inRange_ofLt (by omega)
    · refine (regs_get hm' hrs (r := .rsi) (v := .bin .shl .W64 (.reg .r14)
        (.un (.zext .W8) .W32 (.load 2 0 1))) (by simp)).trans ?_
      show BinOp.apply .shl .W64 (reg st.data .r14) ((Sym.un (.zext .W8) .W32 (.load 2 0 1)).eval _) = _
      rw [ProverX64V3Clmul.Ntt.HandOver.eval_zext8' v3 (by omega), Z.task.r14,
        ProverX64V3Clmul.Ntt.HandOver.shl_ofNat _ hlt63, hsh.first_eq]

end

end

#guard_axioms layers_run
#guard_axioms sink_run

end ProverX64V3Clmul.Ntt.Deep
