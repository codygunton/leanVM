module

public import ProverX64V3Clmul.Ntt.DeepMsg.Grow
public import ProverX64V3Clmul.Ntt.Transpose.Zero
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `DeepPass::with_message`'s closure on the pool: the resize of the worker's lines

`resize_run`: from the lines ready (`Ready`) to directive 97 with a length that is enough (`Sized`). `memset`
zeroes the new lines but the last, the code zeroes the last one, and it writes the length in the cell. All the writes
are in the claim's footprint.
-/

namespace ProverX64V3Clmul.Ntt.DeepMsg

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverX64V3Clmul.Ntt.Deep (wenv wenv_wf1 wenv_wf2 regs_get slots_leaf same_leaf load_addr ofInt_zero toNat_ofNat_lt)
open ProverX64V3Clmul.Ntt.GatheredRun (toRun regsOk keep_byte scratchF_congr lines_words wf3)

set_option Elab.async false

@[expose] public section

/-- **At 97 the length is enough**: the scratch is borrowed, its lines are `line`, its length `len`. -/
structure Sized [Host] (k : Nat) (x : MsgArgs) (c : Claim) (m0 : MachineData) (cell : BitVec 64)
    (line : BitVec 64 × Nat) (len : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 97)
  rsp : rspOf st.data = fr m0 8
  df : st.data.df = false
  frame : Grows x c m0 cell st.data.dmem
  scr : ScratchF st.data.dmem cell line (2 ^ 64 - 1) len
  enough : x.chunk ≤ 8 * len
  rbx : reg st.data .rbx = BitVec.ofNat 64 (8 * len)
  regs : Regs x (reg st.data)

/-- **At 67**, with lines to add, in the memory `d`. -/
structure At67 [Host] (k : Nat) (x : MsgArgs) (m0 : MachineData) (cell : BitVec 64) (len : Nat) (d : DataMem)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 67)
  rsp : rspOf st.data = fr m0 8
  df : st.data.df = false
  mem : ∀ q, st.data.dmem.get? q = d.get? q
  rcx : reg st.data .rcx = cell
  r14 : reg st.data .r14 = BitVec.ofNat 64 len
  rbx : reg st.data .rbx = BitVec.ofNat 64 x.need
  r12 : reg st.data .r12 = BitVec.ofNat 64 (x.need - len)
  r15 : reg st.data .r15 = BitVec.ofNat 64 len
  rbp : reg st.data .rbp = BitVec.ofNat 64 x.chunk

/-- **At 86**: RDI is the last new line, R14 its index. -/
structure At86 [Host] (k : Nat) (x : MsgArgs) (c : Claim) (m0 : MachineData) (cell : BitVec 64)
    (line : BitVec 64 × Nat) (len : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 86)
  rsp : rspOf st.data = fr m0 8
  df : st.data.df = false
  frame : Grows x c m0 cell st.data.dmem
  scr : ScratchF st.data.dmem cell line (2 ^ 64 - 1) len
  rdi : reg st.data .rdi = line.1 + BitVec.ofNat 64 (64 * (x.need - 1))
  r14 : reg st.data .r14 = BitVec.ofNat 64 (x.need - 1)
  rbp : reg st.data .rbp = BitVec.ofNat 64 x.chunk

end

public section

section
variable [Host] {Loc : Type} {D : Disp} {x : MsgArgs} {k ka kf kr N0 : Nat} {P : SinkParts Loc} {Bad : BitVec 64 → Prop}
  {c : Claim} {m0 : MachineData} {γ : Ghost} {st : MachineState} {line : BitVec 64 × Nat} {len : Nat}

/-- **From the return of `do_reserve_and_handle`, or from 67, to 67.** -/
theorem to67 (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (hrsp : rspOf st.data = fr m0 8)
    (hdf : st.data.df = false) (hF : Grows x c m0 (cellOf D c) st.data.dmem)
    (hs : ScratchF st.data.dmem (cellOf D c) line (2 ^ 64 - 1) len)
    (hpc : st.pc = Host.addrOf (k + 370) ∨ (st.pc = Host.addrOf (k + 67) ∧ reg st.data .rcx = cellOf D c ∧
      reg st.data .r14 = BitVec.ofNat 64 len))
    (hbx : reg st.data .rbx = BitVec.ofNat 64 x.need) (h12 : reg st.data .r12 = BitVec.ofNat 64 (x.need - len))
    (h15 : reg st.data .r15 = BitVec.ofNat 64 len) (hbp : reg st.data .rbp = BitVec.ofNat 64 x.chunk) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (At67 k x m0 (cellOf D c) len st.data.dmem) st := by
  rcases hpc with hpc | ⟨hpc, hcx, h14⟩
  · have hwf : (wenv st.data [(fr m0 0, 248), (cellOf D c, scratchCellBytes)] [0, 1] (fun _ => 0) 0).WFRo :=
      wenv_wf2 C.frame_reg ⟨C.cell_map, C.cell_nw⟩ (C.frame_apart (by decide) fun q => C.cell_stk)
    have lc : (wenv st.data [(fr m0 0, 248), (cellOf D c, scratchCellBytes)] [0, 1] (fun _ => 0) 0).load 0 16 8 =
        cellOf D c := Frame.load hF rfl (by simp [headW])
    have hm : Match (wenv st.data [(fr m0 0, 248), (cellOf D c, scratchCellBytes)] [0, 1] (fun _ => 0) 0) sC st.data :=
      match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨hrsp.trans (fr_add m0 0 8).symm, trivial⟩ trivial trivial
        ⟨lc.trans (ofInt_zero _), trivial⟩
    have hl : (wenv st.data [(fr m0 0, 248), (cellOf D c, scratchCellBytes)] [0, 1] (fun _ => 0) 0).load 1 24 8 =
        BitVec.ofNat 64 len := ProverX64V3Clmul.Trace.eval_load hs.2.2.2.1.1
    obtain ⟨g1, g2⟩ := wC_ok
    refine go C.at_.code wC hwf ⟨trivial, trivial⟩ (fun p hp q hq => rd_wr (C.rd2 p hp q hq))
      (fun r p hp _ q hq => C.rd2 p (List.mem_of_getElem? hp) q hq) hpc hm ⟨?_, trivial⟩
    rintro s ⟨hm', -, hpc'⟩
    exact .done _ ⟨hpc', (regs_get hm' g2 List.mem_cons_self).trans (fr_add m0 0 8), hm'.df.trans hdf,
      same_leaf hm' hwf g1, (regs_get hm' g2 (r := .rcx) (v := .load 0 16 8) (by simp)).trans lc,
      (regs_get hm' g2 (r := .r14) (v := .load 1 24 8) (by simp)).trans hl,
      (regs_get hm' g2 (r := .rbx) (v := .reg .rbx) (by simp)).trans hbx,
      (regs_get hm' g2 (r := .r12) (v := .reg .r12) (by simp)).trans h12,
      (regs_get hm' g2 (r := .r15) (v := .reg .r15) (by simp)).trans h15,
      (regs_get hm' g2 (r := .rbp) (v := .reg .rbp) (by simp)).trans hbp⟩
  · exact .done _ ⟨hpc, hrsp, hdf, fun _ => rfl, hcx, h14, hbx, h12, h15, hbp⟩

omit [Host] in
/-- A byte of the frame above the return address slot, off the stack of a callee that the closure calls. -/
theorem fr_off_low {N S o : Nat} (h0 : StackOk m0 N) (hS : S + 240 ≤ N) (h8 : 8 ≤ o) (ho : o < 248) :
    ¬ InRange (fr m0 0 - BitVec.ofNat 64 S) (S + 8) (fr m0 o) := by
  have h1 := h0.1
  have h2 := h0.2.1
  have e0 := fr_toNat h0 (by omega) (o := 0) (by decide)
  have e1 : (fr m0 0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - 240 - S := by
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), e0]
    omega
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e1]; omega), e1, fr_toNat h0 (by omega) ho]
  omega

omit [Host] in
/-- The stack of that callee is on the claim's. -/
theorem fr_low {N S : Nat} (h0 : StackOk m0 N) (hS : S + 240 ≤ N) {q : BitVec 64}
    (hq : InRange (fr m0 0 - BitVec.ofNat 64 S) (S + 8) q) : scratchRet m0 N q := by
  have h1 := h0.1
  have h2 := h0.2.1
  have e0 := fr_toNat h0 (by omega) (o := 0) (by decide)
  have e1 : (fr m0 0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - 240 - S := by
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), e0]
    omega
  have e2 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := N) h1
  unfold scratchRet
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e1]; omega), e1] at hq
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e2]; omega), e2]
  omega

/-- **After `memset`**, to the last new line. -/
theorem last_run (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (hpc : st.pc = Host.addrOf (k + 80))
    (hrsp : rspOf st.data = fr m0 8) {n : Nat} (h1 : len < n) (hn : n ≤ 2 ^ 58)
    (h13 : reg st.data .r13 = line.1) (h14 : reg st.data .r14 = BitVec.ofNat 64 len)
    (h12 : reg st.data .r12 = BitVec.ofNat 64 (n - len)) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (fun s => s.pc = Host.addrOf (k + 86) ∧
      rspOf s.data = fr m0 8 ∧ s.data.df = st.data.df ∧ (∀ q, s.data.dmem.get? q = st.data.dmem.get? q) ∧
      reg s.data .rdi = line.1 + BitVec.ofNat 64 (64 * (n - 1)) ∧ reg s.data .r14 = BitVec.ofNat 64 (n - 1) ∧
      reg s.data .rbp = reg st.data .rbp) st := by
  have hf := C.frame_reg
  have hwf : (wenv st.data [(fr m0 0, 248)] [0] (fun _ => 0) 0).WFRo :=
    wenv_wf1 (rs := []) (fun p hp => by rw [List.mem_singleton] at hp; rw [hp]; exact hf)
      (fun r h1 h2 => absurd h2 (by simp only [List.length_nil]; omega)) fun p hp => absurd hp List.not_mem_nil
  have hm : Match (wenv st.data [(fr m0 0, 248)] [0] (fun _ => 0) 0) sZ st.data :=
    match_ofMachine_ro ⟨rfl, trivial⟩ ⟨hrsp.trans (fr_add m0 0 8).symm, trivial⟩ trivial trivial trivial
  have hsum : (Sym.bin .add .W64 (.reg .r14) (.reg .r12)).eval (wenv st.data [(fr m0 0, 248)] [0] (fun _ => 0) 0) =
      BitVec.ofNat 64 n := by
    show BinOp.apply .add .W64 (reg st.data .r14) (reg st.data .r12) = _
    rw [ProverX64V3Clmul.Trace.add_apply, h14, h12, ← BitVec.ofNat_add, show len + (n - len) = n by omega]
  have hsum' : (Sym.bin .add .W64 (.reg .r12) (.reg .r14)).eval (wenv st.data [(fr m0 0, 248)] [0] (fun _ => 0) 0) =
      BitVec.ofNat 64 n := by
    show BinOp.apply .add .W64 (reg st.data .r12) (reg st.data .r14) = _
    rw [ProverX64V3Clmul.Trace.add_apply, h14, h12, ← BitVec.ofNat_add, show n - len + len = n by omega]
  obtain ⟨g1, g2⟩ := wZ_ok
  refine go C.at_.code wZ hwf ⟨trivial, trivial⟩ (fun p hp q hq => ?_) (fun r p hp hr q hq => ?_) hpc hm ⟨?_, trivial⟩
  · rw [List.mem_singleton] at hp
    subst hp
    exact rd_wr (jWr_stk (C.frame_stk hq))
  · have := (List.getElem?_eq_some_iff.mp hp).1
    simp only [List.length_cons, List.length_nil] at this
    exact absurd (List.mem_singleton.mpr (by omega)) hr
  · rintro s ⟨hm', -, hpc'⟩
    refine .done _ ⟨hpc', (regs_get hm' g2 List.mem_cons_self).trans (fr_add m0 0 8), hm'.df, same_leaf hm' hwf g1,
      (regs_get hm' g2 (r := .rdi) (v := lastM) (by simp)).trans ?_,
      (regs_get hm' g2 (r := .r14) (v := .bin .sub .W64 (.bin .add .W64 (.reg .r12) (.reg .r14)) (.lit 1))
        (by simp)).trans ?_, regs_get hm' g2 (r := .rbp) (v := .reg .rbp) (by simp)⟩
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551552) (BinOp.apply .add .W64
        ((Sym.bin .shl .W64 (.bin .add .W64 (.reg .r14) (.reg .r12)) (.lit 6)).eval
          (wenv st.data [(fr m0 0, 248)] [0] (fun _ => 0) 0)) (reg st.data .r13)) = _
      rw [ProverX64V3Clmul.Trace.add_apply, ProverX64V3Clmul.Trace.add_apply,
        ProverX64V3Clmul.Ntt.Transpose.shl6_eval hsum, h13, BitVec.add_comm (BitVec.ofNat 64 (64 * n)) line.1,
        show 64 * n = 64 * (n - 1) + 64 by omega, BitVec.ofNat_add, ProverX64V3Clmul.Ntt.Transpose.m64_add]
    · show BinOp.apply .sub .W64 ((Sym.bin .add .W64 (.reg .r12) (.reg .r14)).eval _) (BitVec.ofNat 64 1) = _
      rw [hsum', ProverX64V3Clmul.Ntt.HandOver.sub_ofNat (by omega) (by omega)]

/-- **From 67 to the last new line**: `memset` zeroes the new lines before it. -/
theorem zero_run {d : DataMem} (C0 : Cx D x k ka kf kr N0 P Bad c m0 γ d) (hF : Grows x c m0 (cellOf D c) d)
    (hs : ScratchF d (cellOf D c) line (2 ^ 64 - 1) len) (ht : γ.tok c.worker = lineTok line) (hlt : len < x.need)
    (hcap : x.need ≤ line.2) (hmax : x.need ≤ 2 ^ 58) (A : At67 k x m0 (cellOf D c) len d st) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ)) (fun s => Kept d s.data.dmem ∧
      SameOutside d s.data.dmem (Wr0 D c m0 γ) ∧ At86 k x c m0 (cellOf D c) line len s) st := by
  have hmk : Kept d st.data.dmem := fun q hq => by rw [A.mem]; exact hq
  have C := C0.move hmk fun q _ => A.mem q
  have h0 := C.pre.stack
  have hroom : D.rt.budget + 240 ≤ D.S := Nat.le_trans (by omega) C.at_.roomRt
  have hF1 : Grows x c m0 (cellOf D c) st.data.dmem := hF.move fun o _ _ => A.mem _
  have hs1 : ScratchF st.data.dmem (cellOf D c) line (2 ^ 64 - 1) len :=
    scratchF_congr hs (fun q _ => A.mem q) fun a ha => hmk _ (hs.2.2.2.2.2.2.2.1 a ha)
  have hlnw : line.1.toNat + 64 * line.2 ≤ 2 ^ 64 := hs.2.2.2.2.2.2.1
  have hlmap : Mapped st.data.dmem line.1 (64 * line.2) := hs1.2.2.2.2.2.2.2.1
  have hl : ∀ q, InRange line.1 (lineBytes * line.2) q → InWords (γ.tok c.worker) q := fun q hq => lines_words ht hq
  have hgm : "memset" ∈ runtimeSyms := by decide
  obtain ⟨g1, g2, -⟩ := C.ghost.1.2.2.1 _ hgm
  have hgo : ∀ q, InRange (gotAddr "memset") 8 q → ¬ Wr0 D c m0 γ q := fun q hq hj => by
    refine (C.facts hj).2.2.2 _ hgm _ hq ?_
    rw [BarFix.at_off]
    exact BarFix.self q
  obtain ⟨E, hE⟩ : ∃ E, E = wenv st.data [(fr m0 0, 248), (cellOf D c, scratchCellBytes), (gotAddr "memset", 8)] [1, 2]
    (fun _ => 0) (Host.addrOf (k + 80)).toBitVec := ⟨_, rfl⟩
  have hwf : E.WFRo := by
    rw [hE]
    refine wenv_wf1 (fun p hp => ?_) (fun r h1 h2 => ?_) fun p hp => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact C.frame_reg
      · exact ⟨C.cell_map, C.cell_nw⟩
      · exact ⟨g1.1, g2⟩
    · simp only [List.length_cons, List.length_nil] at h2
      rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl <;> simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact C.frame_apart (show 0 < scratchCellBytes by decide) fun q => C.cell_stk
      · exact C.frame_apart (show 0 < 8 by decide) fun q hq h' => hgo q hq (jWr_stk h')
  have hm0 : Match E sD st.data := by
    rw [hE]
    exact match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨A.rsp.trans (fr_add m0 0 8).symm, A.rcx.trans (ofInt_zero _), trivial⟩
      ⟨rfl, trivial⟩ trivial trivial
  have hb0 : E.regions[0]? = some (fr m0 0, 248) := by rw [hE]; rfl
  have hdE : E.df = st.data.df := by rw [hE]; rfl
  have hv : ∀ r, E.regs r = reg st.data r := fun r => by rw [hE]; rfl
  have hE0 : E.mem0 = st.data.dmem := by rw [hE]; rfl
  have hptr : E.load 1 16 8 = line.1 := by
    rw [hE]
    exact load_addr hs1.2.2.1
  have hgot : E.load 2 0 8 = (Kraken.label! "memset").toBitVec := by
    rw [hE]
    refine load_addr ?_
    show WordAt st.data.dmem (gotAddr "memset" + BitVec.ofNat 64 0) 8 _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact g1
  have hnew : newM.eval E = line.1 + BitVec.ofNat 64 (64 * len) := by
    show BinOp.apply .add .W64 (E.load 1 16 8) ((Sym.bin .shl .W64 (.reg .r14) (.lit 6)).eval E) = _
    have h12 : (Sym.reg .r14).eval E = BitVec.ofNat 64 len := (hv .r14).trans A.r14
    rw [ProverX64V3Clmul.Trace.add_apply, hptr, ProverX64V3Clmul.Ntt.Transpose.shl6_eval h12]
  have hz : zeroM.eval E = BitVec.ofNat 64 (64 * (x.need - len - 1)) := by
    refine ProverX64V3Clmul.Ntt.Transpose.shl6_eval ?_
    show BinOp.apply .add .W64 (UnOp.apply .not .W64 (E.regs .r15)) (E.regs .rbx) = _
    rw [ProverX64V3Clmul.Trace.add_apply, hv, hv, A.r15, A.rbx]
    simp only [UnOp.apply, low_W64, ext_W64]
    exact ProverX64V3Clmul.Ntt.Transpose.not_add_ofNat hlt (by omega)
  have hdx : (reg st.data .r12).toNat = x.need - len := by
    rw [A.r12]
    exact toNat_ofNat_lt (by omega)
  have hcond : ∀ b : Bool, (SBool.cmp .ult .W64 (.reg .r12) (.lit 2)).eval E = b → b = decide (x.need - len < 2) := by
    rintro b rfl
    show (low .W64 (E.regs .r12)).ult (low .W64 (BitVec.ofNat 64 2)) = _
    rw [low_W64, low_W64, hv]
    show decide ((reg st.data .r12).toNat < (BitVec.ofNat 64 2).toNat) = _
    rw [hdx, show (BitVec.ofNat 64 2).toNat = 2 from rfl]
  obtain ⟨⟨p1, p2⟩, c1, c2⟩ := wD_ok
  -- the two ends of the walk
  have hrun : Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (fun s =>
      (Kept d s.data.dmem ∧ SameOutside d s.data.dmem (Wr0 D c m0 γ) ∧ At86 k x c m0 (cellOf D c) line len s) ∨
      (2 ≤ x.need - len ∧ Match E wD.S1 s.data ∧ s.pc = Kraken.label! "memset" ∧
        retOf s.data = Host.addrOf (k + 80))) st := by
    subst hE
    refine go C.at_.code wD hwf ⟨trivial, rfl, trivial⟩ (fun p hp q hq => ?_) (fun r p hp hr q hq => ?_) A.pc hm0
      ⟨?_, ?_, trivial⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact rd_wr (jWr_stk (C.frame_stk hq))
      · exact rd_wr (jWr_cell hq)
      · exact .inl (.inr ⟨"memset", by decide, hq⟩)
    · rcases r with _ | _ | _ | r
      · cases hp
        exact jWr_stk (C.frame_stk hq)
      · exact absurd (by simp) hr
      · exact absurd (by simp) hr
      · simp at hp
    · rintro s ⟨hm, hc, hpc⟩
      have h2 := hcond _ hc.1
      have h2 : x.need - len < 2 := of_decide_eq_true h2.symm
      have hsm := same_leaf hm hwf p1
      have hsd : ∀ q, s.data.dmem.get? q = d.get? q := fun q => (hsm q).trans (A.mem q)
      have e : len = x.need - 1 := by omega
      refine .done _ (.inl ⟨fun q hq => by rw [hsd]; exact hq, fun q _ => hsd q, hpc,
        (regs_get hm p2 List.mem_cons_self).trans (fr_add m0 0 8), hm.df.trans A.df,
        hF.move fun o _ _ => hsd _, scratchF_congr hs (fun q _ => hsd q)
          fun a ha => by rw [hsd]; exact hs.2.2.2.2.2.2.2.1 a ha, ?_, ?_,
        (regs_get hm p2 (r := .rbp) (v := .reg .rbp) (by simp)).trans ((hv _).trans A.rbp)⟩)
      · rw [← e]
        exact (regs_get hm p2 (r := .rdi) (v := newM) (by simp)).trans hnew
      · rw [← e]
        exact (regs_get hm p2 (r := .r14) (v := .reg .r14) (by simp)).trans ((hv _).trans A.r14)
    · rintro s ⟨hm, hc, hpc⟩
      have h2 := hcond _ hc.1
      have h2 : ¬ x.need - len < 2 := of_decide_eq_false h2.symm
      refine .done _ (.inr ⟨by omega, hm, ?_, hpc.2⟩)
      refine Eq.trans hpc.1 ?_
      show Int64.ofBitVec (Env.load _ 2 0 8) = _
      rw [hgot]
      exact Int64.ofBitVec_toBitVec _
  refine (toRun hrun).bindR fun s1 h => ?_
  rcases h with h | ⟨h2, hm, hpc1, hrt⟩
  · exact .done _ h
  -- `memset`
  obtain ⟨u1, u2, u3, u4⟩ := slots_leaf hm hwf hb0 c1
  rw [hE0] at u1 u2 u4
  have hsp : rspOf s1.data = fr m0 0 := by
    refine (regs_get hm c2 List.mem_cons_self).trans ?_
    rw [hE]
    exact (ofInt_zero _).symm
  have hdi : reg s1.data .rdi = line.1 + BitVec.ofNat 64 (64 * len) :=
    (regs_get hm c2 (r := .rdi) (v := newM) (by simp)).trans hnew
  have hdx1 : (reg s1.data .rdx).toNat = 64 * (x.need - len - 1) := by
    rw [(regs_get hm c2 (r := .rdx) (v := zeroM) (by simp)).trans hz]
    exact toNat_ofNat_lt (by omega)
  have C1 := C.move u1 (u2.mono fun q hq => jWr_stk (C.frame_stk hq))
  have hstkS : ∀ q, scratchRet s1.data D.rt.budget q →
      InRange (fr m0 0 - BitVec.ofNat 64 D.rt.budget) (D.rt.budget + 8) q := fun q hq => by
    unfold scratchRet at hq
    rwa [hsp] at hq
  have hstk : ∀ q, scratchRet s1.data D.rt.budget q → scratchRet m0 D.S q := fun q hq => fr_low h0 hroom (hstkS q hq)
  have hsok : StackOk s1.data D.rt.budget := by
    have h1 := h0.1
    have h2 := h0.2.1
    have e0 := fr_toNat h0 (by omega) (o := 0) (by decide)
    refine ⟨by rw [hsp, e0]; omega, by rw [hsp, e0]; omega, fun i hi => C1.stk_map (fr_low h0 hroom ?_)⟩
    rw [hsp]
    exact ProverAsm.Runtime.inRange_ofLt hi
  -- the zeroed bytes are lines
  have hz : ∀ q, InRange (line.1 + BitVec.ofNat 64 (64 * len)) (64 * (x.need - len - 1)) q →
      InWords (γ.tok c.worker) q := fun q hq => hl q (by
    rw [← BarFix.at_off (line.1 + BitVec.ofNat 64 (64 * len)) q, ProverAsm.Runtime.add_ofNat_add]
    refine ProverAsm.Runtime.inRange_ofLt ?_
    have : (q - (line.1 + BitVec.ofNat 64 (64 * len))).toNat < 64 * (x.need - len - 1) := hq
    unfold lineBytes
    omega)
  have hpre : MemsetPre s1.data ∧ StackOk s1.data D.rt.budget ∧ CallRule s1.data ∧
      (∀ q, scratchRet s1.data D.rt.budget q → Rd0 D x c m0 γ q) ∧
      ∀ q, InRange (reg s1.data .rdi) (reg s1.data .rdx).toNat q ∨ scratchRet s1.data D.rt.budget q → Wr0 D c m0 γ q := by
    refine ⟨⟨ProverX64V3Clmul.Runtime.StackOk.mono hsok (Nat.zero_le _), ?_, ?_, ?_⟩, hsok,
      .of_sub C.pre.align (hsp.trans (fr_zero m0)) (by decide) (hm.df.trans (hdE.trans A.df)),
      fun q hq => rd_wr (jWr_stk (hstk q hq)), fun q hq => ?_⟩
    · show Mapped s1.data.dmem (reg s1.data .rdi) (reg s1.data .rdx).toNat
      rw [hdi, hdx1]
      intro a ha
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact u1 _ (hlmap _ (by omega))
    · show NoWrap (reg s1.data .rdi) (reg s1.data .rdx).toNat
      rw [hdi, hdx1]
      unfold NoWrap
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    · show Apart (reg s1.data .rdi) (reg s1.data .rdx).toNat (rspOf s1.data) 8
      rw [hdi, hdx1, hsp]
      refine ProverX64V3Clmul.Trace.apart_of_not_inRange (by omega) (by decide) fun a ha hin => ?_
      refine C.tok_stk (hz _ hin) ?_
      rw [fr_add]
      exact C.fr_stk (by omega)
    · rcases hq with hq | hq
      · rw [hdi, hdx1] at hq
        exact jWr_tok (hz q hq)
      · exact jWr_stk (hstk q hq)
  have hcall := X64.memsetR_claim (Rd := Rd0 D x c m0 γ) (Wr := Wr0 D c m0 γ) (Nat.le_refl D.rt.budget) s1.data hpre
  have es : (⟨s1.data, Kraken.label! "memset"⟩ : MachineState) = s1 := by
    show _ = (⟨s1.data, s1.pc⟩ : MachineState)
    rw [hpc1]
  rw [es] at hcall
  refine Eventually.bindR hcall fun s2 h => ?_
  obtain ⟨hpc2, hsp2, ⟨⟨⟨dm, ⟨-, -, hso, hsaved⟩, hsc⟩, hkept⟩, hdf2⟩⟩ := h
  have hreg : ∀ g, calleeSaved g = true → reg s2.data g = reg s1.data g := fun g hg => hsaved.1 g hg
  rw [hdi, hdx1] at hso
  -- what the call leaves
  have m2 : ∀ q, ¬ InRange (fr m0 0 - BitVec.ofNat 64 D.rt.budget) (D.rt.budget + 8) q → ¬ InWords (γ.tok c.worker) q →
      s2.data.dmem.get? q = s1.data.dmem.get? q := fun q h1 h2 =>
    (hsc q fun h' => h1 (hstkS q (BarFix.toRet h'))).trans (hso q fun h' => h2 (hz q h'))
  have C2 := C1.move hkept fun q hq => m2 q (fun h' => hq (jWr_stk (fr_low h0 hroom h'))) fun h' => hq (jWr_tok h')
  have f2 : ∀ o, 8 ≤ o → o < 248 → s2.data.dmem.get? (fr m0 o) = s1.data.dmem.get? (fr m0 o) := fun o h8 ho =>
    m2 _ (fr_off_low h0 hroom h8 ho) fun h' => C.tok_stk h' (C.fr_stk ho)
  refine (toRun (last_run C2 (hpc2.trans hrt) (hsp2.trans (by rw [hsp]; exact fr_add m0 0 8)) hlt hmax
    ((hreg .r13 rfl).trans ((regs_get hm c2 (r := .r13) (v := .load 1 16 8) (by simp)).trans hptr))
    ((hreg .r14 rfl).trans ((regs_get hm c2 (r := .r14) (v := .reg .r14) (by simp)).trans ((hv _).trans A.r14)))
    ((hreg .r12 rfl).trans ((regs_get hm c2 (r := .r12) (v := .reg .r12) (by simp)).trans
      ((hv _).trans A.r12))))).monoR ?_
  rintro s ⟨t1, t2, t3, t4, t5, t6, t7⟩
  have hk : Kept d s.data.dmem := fun q hq => by
    rw [t4]
    exact hkept q (u1 q (hmk q hq))
  have hcellk : ∀ q, InRange (cellOf D c) scratchCellBytes q → s.data.dmem.get? q = d.get? q := fun q hq =>
    (t4 q).trans ((m2 q (fun h' => C.cell_stk hq (fr_low h0 hroom h')) fun h' => C.tok_cell h' hq).trans
      ((u2 q fun h' => C.cell_stk hq (C.frame_stk h')).trans (A.mem q)))
  refine ⟨hk, fun q hq => ?_, t1, t2, t3.trans hdf2, hF1.move fun o h8 ho => ?_,
    scratchF_congr hs hcellk fun a ha => hk _ (hs.2.2.2.2.2.2.2.1 a ha), t5, t6, t7.trans ((hreg .rbp rfl).trans
      ((regs_get hm c2 (r := .rbp) (v := .reg .rbp) (by simp)).trans ((hv _).trans A.rbp)))⟩
  · exact (t4 q).trans ((m2 q (fun h' => hq (jWr_stk (fr_low h0 hroom h'))) fun h' => hq (jWr_tok h')).trans
      ((u2 q fun h' => hq (jWr_stk (C.frame_stk h'))).trans (A.mem q)))
  · have e := u4 o ho (by omega) fun w hw => absurd hw List.not_mem_nil
    simp only [fr_add, Nat.zero_add] at e
    exact (t4 _).trans ((f2 o (by omega) ho).trans e)

/-- **From 86 to 97**: the last new line zeroed, the new length in the cell. -/
theorem len_run (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (ht : γ.tok c.worker = lineTok line)
    (hpos : 0 < x.need) (hcap : x.need ≤ line.2) (A : At86 k x c m0 (cellOf D c) line len st) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (fun s => Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem (Wr0 D c m0 γ) ∧ Sized k x c m0 (cellOf D c) line x.need s) st := by
  have hal : line.1.toNat % 64 = 0 := A.scr.2.2.2.2.2.1
  have hlnw : line.1.toNat + 64 * line.2 ≤ 2 ^ 64 := A.scr.2.2.2.2.2.2.1
  have hlmap : Mapped st.data.dmem line.1 (64 * line.2) := A.scr.2.2.2.2.2.2.2.1
  obtain ⟨a, ha⟩ : ∃ a, a = line.1 + BitVec.ofNat 64 (64 * (x.need - 1)) := ⟨_, rfl⟩
  have hdi := A.rdi
  rw [← ha] at hdi
  have hat : a.toNat = line.1.toNat + 64 * (x.need - 1) := by
    rw [ha]
    exact toNat_add_ofNat _ _ (by omega)
  -- the last line is one of the lines
  have hlast : ∀ q, InRange a 64 q → InWords (γ.tok c.worker) q := fun q hq => lines_words ht (by
    have h64 : (q - a).toNat < 64 := hq
    rw [← BarFix.at_off a q, ha, ProverAsm.Runtime.add_ofNat_add]
    rw [ha] at h64
    refine ProverAsm.Runtime.inRange_ofLt ?_
    unfold lineBytes
    omega)
  have hwf : (wenv st.data [(fr m0 0, 248), (cellOf D c, scratchCellBytes), (a, 64)] [0] (fun _ => 0) 0).WFRo := by
    refine wf3 C.frame_reg ⟨C.cell_map, C.cell_nw⟩ ⟨fun j hj => ?_, ?_⟩ (C.frame_apart (by decide) fun q => C.cell_stk)
      (C.frame_apart (by decide) fun q hq => C.tok_stk (hlast q hq))
      (ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun j hj hin =>
        C.tok_cell (hlast _ (ProverAsm.Runtime.inRange_ofLt hj)) hin)
    · rw [ha, ProverAsm.Runtime.add_ofNat_add]
      exact hlmap _ (by omega)
    · unfold NoWrap
      rw [hat]
      omega
  have hm0 : Match (wenv st.data [(fr m0 0, 248), (cellOf D c, scratchCellBytes), (a, 64)] [0] (fun _ => 0) 0) sF
      st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨A.rsp.trans (fr_add m0 0 8).symm, hdi.trans (ofInt_zero _),
      trivial⟩ trivial ⟨?_, trivial⟩ ⟨(Frame.load A.frame rfl (o := 16) (v := cellOf D c)
        (by simp [headW])).trans (ofInt_zero _), trivial⟩
    show (BinOp.apply .and .W64 (a + BitVec.ofInt 64 0) (BitVec.ofNat 64 31)).toNat < 1
    rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [ProverX64V3Clmul.Ntt.Transpose.and31 (by rw [hat]; omega)]
    exact Nat.one_pos
  obtain ⟨g1, g2, g3, g4⟩ := wF_ok
  have hb1 : (wenv st.data [(fr m0 0, 248), (cellOf D c, scratchCellBytes), (a, 64)] [0] (fun _ => 0) 0).regions[1]? =
      some (cellOf D c, scratchCellBytes) := rfl
  have hinc : incM.eval (wenv st.data [(fr m0 0, 248), (cellOf D c, scratchCellBytes), (a, 64)] [0] (fun _ => 0) 0) =
      BitVec.ofNat 64 x.need := by
    show BinOp.apply .add .W64 (reg st.data .r14) (BitVec.ofNat 64 1) = _
    rw [ProverX64V3Clmul.Trace.add_apply, A.r14, ← BitVec.ofNat_add, show x.need - 1 + 1 = x.need by omega]
  refine go C.at_.code wF hwf ⟨trivial, trivial⟩ (fun p hp q hq => ?_) (fun r p hp hr q hq => ?_) A.pc hm0
    ⟨?_, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact rd_wr (jWr_stk (C.frame_stk hq))
    · exact rd_wr (jWr_cell hq)
    · exact rd_wr (jWr_tok (hlast q hq))
  · rcases r with _ | _ | _ | r
    · exact absurd List.mem_cons_self hr
    · cases hp
      exact jWr_cell hq
    · cases hp
      exact jWr_tok (hlast q hq)
    · simp at hp
  · rintro s ⟨hm, -, hpc⟩
    have hkept : Kept st.data.dmem s.data.dmem := hm.kept_ro hwf
    have hsame : SameOutside st.data.dmem s.data.dmem fun q =>
        InRange (cellOf D c) scratchCellBytes q ∨ InWords (γ.tok c.worker) q := fun q hq => by
      refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf g2 fun r hr b sz hb hin => hq ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · cases hb
        exact .inl hin
      · cases hb
        exact .inr (hlast q hin)
    have hlenw : WordAt s.data.dmem (cellOf D c + 24#64) 8 x.need := by
      have e := ProverX64V3Clmul.Trace.wordAt_of_bytesAt
        (hm.bytesAt_write hb1 (o := 24) (by decide) (ProverX64V3Clmul.Runtime.wroteAt_get g4))
      rwa [hinc, toNat_ofNat_lt (show x.need < 2 ^ 64 by omega)] at e
    have hscr : ScratchF s.data.dmem (cellOf D c) line (2 ^ 64 - 1) x.need :=
      A.scr.setLen hkept (R := fun q => s.data.dmem.get? q ≠ st.data.dmem.get? q)
        (fun q hq => Classical.not_not.mp hq) (fun j hj ho hne => hne (keep_byte hm hb1 g3 hj (by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro ab rfl
          simp only
          omega))) hlenw hcap
    have hneed : x.need = (x.chunk + 7) / 8 := rfl
    exact .done _ ⟨hkept, hsame.mono fun q hq => hq.elim jWr_cell jWr_tok, hpc,
      (regs_get hm g1 List.mem_cons_self).trans (fr_add m0 0 8), hm.df.trans A.df,
      A.frame.move fun o _ ho => hsame _ fun h =>
        h.elim (fun h => C.cell_stk h (C.fr_stk ho)) fun h => C.tok_stk h (C.fr_stk ho), hscr,
by omega, (regs_get hm g1 (r := .rbx) (v := .bin .shl .W64 incM (.lit 3)) (by simp)).trans
        (ProverX64V3Clmul.Ntt.Transpose.shl3_eval hinc),
      (regs_get hm g1 (r := .rbp) (v := .reg .rbp) (by simp)).trans A.rbp,
      (regs_get hm g1 (r := .r13) (v := .load 0 48 8) (by simp)).trans
        (Frame.load A.frame rfl (o := 48) (v := x.out) (by simp [headW]))⟩

/-- **The resize**: from the lines ready to directive 97 with a length that is enough. -/
theorem resize_run (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (ht : γ.tok c.worker = lineTok line)
    (R : Ready k x c m0 (cellOf D c) line len st) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ)) (fun s => Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem (Wr0 D c m0 γ) ∧ ∃ len, Sized k x c m0 (cellOf D c) line len s) st := by
  have hfit := C.at_.shape.chunk_le
  have hneed : x.need = (x.chunk + 7) / 8 := rfl
  rcases R.place with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
  · exact .done _ ⟨fun _ h' => h', fun _ _ => rfl, len, h1, R.rsp, R.df, R.frame, R.scr, h2, h3, R.rbp, h4⟩
  · refine (toRun (to67 C R.rsp R.df R.frame R.scr h1 h4 h5 h6 R.rbp)).bindR fun s1 A => ?_
    refine (zero_run C R.frame R.scr ht (by omega) h3 (by omega) A).bindR fun s2 ⟨b1, b2, B⟩ => ?_
    refine (toRun (len_run (C.move b1 b2) ht (by omega) h3 B)).monoR ?_
    rintro s ⟨t1, t2, t3⟩
    exact ⟨fun q hq => t1 q (b1 q hq), fun q hq => (t2 q hq).trans (b2 q hq), _, t3⟩

end

end

#guard_axioms resize_run

end ProverX64V3Clmul.Ntt.DeepMsg
