module

public import ProverX64V3Clmul.Ntt.Deep.IpGrow
public import ProverX64V3Clmul.Ntt.Transpose.Zero
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `DeepPass::in_place`'s closure on the pool: the resize of the worker's lines

`resize_run`: from the lines ready (`Ready`) to directive 157 with a length that is enough (`Sized`). `memset`
zeroes the new lines but the last, the code zeroes the last one, and it writes the length in the cell. All the writes
are in the claim's footprint.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverX64V3Clmul.Ntt.GatheredRun (toRun regsOk keep_byte scratchF_congr lines_words wf3)

set_option Elab.async false

@[expose] public section

/-- **At 157 the length is enough**: the scratch is borrowed, its lines are `line`, its length `len`. -/
structure Sized [Host] (k : Nat) (x : IpArgs) (m0 : MachineData) (i : Nat) (cell : BitVec 64) (line : BitVec 64 × Nat)
    (len : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 157)
  rsp : rspOf st.data = fr m0 8
  df : st.data.df = false
  frame : Frame (bodyW x m0 cell) m0 st.data.dmem
  scr : ScratchF st.data.dmem cell line (2 ^ 64 - 1) len
  task : Task x i (reg st.data)
  enough : x.chunk ≤ 8 * len
  r12 : reg st.data .r12 = BitVec.ofNat 64 (8 * len)
  rsi : reg st.data .rsi = BitVec.ofNat 64 x.chunk

/-- **At 122**, with lines to add, in the memory `d`. -/
structure At122 [Host] (k : Nat) (x : IpArgs) (m0 : MachineData) (i len : Nat) (d : DataMem) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 122)
  rsp : rspOf st.data = fr m0 8
  df : st.data.df = false
  mem : ∀ q, st.data.dmem.get? q = d.get? q
  rcx : reg st.data .rcx = BitVec.ofNat 64 len
  rdx : reg st.data .rdx = BitVec.ofNat 64 (x.need - len)
  rbx : reg st.data .rbx = BitVec.ofNat 64 len
  r12 : reg st.data .r12 = BitVec.ofNat 64 x.need
  task : Task x i (reg st.data)

/-- **At 146**: RDI is the last new line, RCX its index. -/
structure At146 [Host] (k : Nat) (x : IpArgs) (m0 : MachineData) (i : Nat) (cell : BitVec 64) (line : BitVec 64 × Nat)
    (len : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 146)
  rsp : rspOf st.data = fr m0 8
  df : st.data.df = false
  frame : Frame (bodyW x m0 cell) m0 st.data.dmem
  scr : ScratchF st.data.dmem cell line (2 ^ 64 - 1) len
  rdi : reg st.data .rdi = line.1 + BitVec.ofNat 64 (64 * (x.need - 1))
  rcx : reg st.data .rcx = BitVec.ofNat 64 (x.need - 1)
  task : Task x i (reg st.data)

end

public section

section
variable [Host] {Loc : Type} {D : Disp} {x : IpArgs} {k ka kf kr N0 : Nat} {P : SinkParts Loc} {Bad : BitVec 64 → Prop}
  {c : Claim} {m0 : MachineData} {γ : Ghost} {st : MachineState} {i : Nat} {line : BitVec 64 × Nat} {len : Nat}

omit [Host] in
/-- The registers that a task is in. -/
theorem Task.of_regs {r r' : Reg64 → BitVec 64} (h : Task x i r) (h13 : r' .r13 = r .r13) (hbp : r' .rbp = r .rbp)
    (h14 : r' .r14 = r .r14) (h15 : r' .r15 = r .r15) : Task x i r' :=
  ⟨h13.trans h.r13, hbp.trans h.rbp, h14.trans h.r14, h15.trans h.r15⟩

/-- A task's registers at a leaf of a walk that keeps them. -/
theorem Task.leaf {env : Env} {S : SState} {m m1 : MachineData} (h : Task x i (reg m)) (hm : Match env S m1)
    (he : ∀ r, env.regs r = reg m r) {rs : List (Reg64 × Sym)} (hr : regsOk rs S = true)
    (hs : ∀ w ∈ keepRs, w ∈ rs) : Task x i (reg m1) := by
  have g : ∀ r, (r, Sym.reg r) ∈ keepRs → reg m1 r = reg m r := fun r hin =>
    (regs_get hm hr (hs _ hin)).trans (he r)
  exact h.of_regs (g .r13 (by simp [keepRs])) (g .rbp (by simp [keepRs])) (g .r14 (by simp [keepRs]))
    (g .r15 (by simp [keepRs]))

/-- **From the return of `do_reserve_and_handle`, or from 122, to 122.** -/
theorem to122 (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (hrsp : rspOf st.data = fr m0 8)
    (hdf : st.data.df = false) (hF : Frame (bodyW x m0 (cellOf D c)) m0 st.data.dmem)
    (hs : ScratchF st.data.dmem (cellOf D c) line (2 ^ 64 - 1) len) (hT : Task x i (reg st.data))
    (hpc : (st.pc = Host.addrOf (k + 240) ∧ WordAt st.data.dmem (fr m0 16) 8 (x.need - len)) ∨
      (st.pc = Host.addrOf (k + 122) ∧ reg st.data .rcx = BitVec.ofNat 64 len ∧
        reg st.data .rdx = BitVec.ofNat 64 (x.need - len)))
    (hbx : reg st.data .rbx = BitVec.ofNat 64 len) (h12 : reg st.data .r12 = BitVec.ofNat 64 x.need) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (At122 k x m0 i len st.data.dmem) st := by
  rcases hpc with ⟨hpc, hw⟩ | ⟨hpc, hcx, hdx⟩
  · have hwf : (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [0, 1] (fun _ => 0) 0).WFRo :=
      wenv_wf2 C.frame_reg ⟨C.cell_map, C.cell_nw⟩ (C.frame_apart (by decide) fun q => C.cell_stk)
    have hm : Match (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [0, 1] (fun _ => 0) 0) sC st.data :=
      match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨hrsp.trans (fr_add m0 0 8).symm, trivial⟩ trivial trivial
        ⟨(hF.load rfl (o := 8) (v := cellOf D c) (by simp [bodyW, capW, headW])).trans (ofInt_zero _), trivial⟩
    have hl : (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [0, 1] (fun _ => 0) 0).load 1 24 8 =
        BitVec.ofNat 64 len := ProverX64V3Clmul.Trace.eval_load hs.2.2.2.1.1
    have ha : (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes)] [0, 1] (fun _ => 0) 0).load 0 16 8 =
        BitVec.ofNat 64 (x.need - len) := ProverX64V3Clmul.Trace.eval_load (by
      show WordAt st.data.dmem (fr m0 0 + BitVec.ofNat 64 16) 8 _
      rw [fr_add]
      exact hw)
    obtain ⟨g1, g2⟩ := wC_ok
    refine go C.at_.code wC hwf ⟨trivial, trivial⟩ (fun p hp q hq => rd_wr (C.rd2 p hp q hq))
      (fun r p hp _ q hq => C.rd2 p (List.mem_of_getElem? hp) q hq) hpc hm ⟨?_, trivial⟩
    rintro s ⟨hm', -, hpc'⟩
    exact .done _ ⟨hpc', (regs_get hm' g2 List.mem_cons_self).trans (fr_add m0 0 8), hm'.df.trans hdf,
      same_leaf hm' hwf g1, (regs_get hm' g2 (r := .rcx) (v := .load 1 24 8) (by simp)).trans hl,
      (regs_get hm' g2 (r := .rdx) (v := .load 0 16 8) (by simp)).trans ha,
      (regs_get hm' g2 (r := .rbx) (v := .reg .rbx) (by simp)).trans hbx,
      (regs_get hm' g2 (r := .r12) (v := .reg .r12) (by simp)).trans h12,
      hT.leaf hm' (fun _ => rfl) g2 fun w hw => by simp only [List.mem_cons]; exact .inr (.inr (.inr (.inr (.inr hw))))⟩
  · exact .done _ ⟨hpc, hrsp, hdf, fun _ => rfl, hcx, hdx, hbx, h12, hT⟩

omit [Host] in
/-- A byte of the frame above the return address slot, off the stack of a callee that the closure calls. -/
theorem fr_off_low {N S o : Nat} (h0 : StackOk m0 N) (hS : S + 160 ≤ N) (h8 : 8 ≤ o) (ho : o < 168) :
    ¬ InRange (fr m0 0 - BitVec.ofNat 64 S) (S + 8) (fr m0 o) := by
  have h1 := h0.1
  have h2 := h0.2.1
  have e0 := fr_toNat h0 (by omega) (o := 0) (by decide)
  have e1 : (fr m0 0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - 160 - S := by
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), e0]
    omega
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e1]; omega), e1, fr_toNat h0 (by omega) ho]
  omega

omit [Host] in
/-- The stack of that callee is on the claim's. -/
theorem fr_low {N S : Nat} (h0 : StackOk m0 N) (hS : S + 160 ≤ N) {q : BitVec 64}
    (hq : InRange (fr m0 0 - BitVec.ofNat 64 S) (S + 8) q) : scratchRet m0 N q := by
  have h1 := h0.1
  have h2 := h0.2.1
  have e0 := fr_toNat h0 (by omega) (o := 0) (by decide)
  have e1 : (fr m0 0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - 160 - S := by
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), e0]
    omega
  have e2 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := N) h1
  unfold scratchRet
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e1]; omega), e1] at hq
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e2]; omega), e2]
  omega

/-- **After `memset`**, to the last new line. -/
theorem last_run (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (hpc : st.pc = Host.addrOf (k + 139))
    (hrsp : rspOf st.data = fr m0 8) (hp : WordAt st.data.dmem (fr m0 16) 8 line.1.toNat) {n : Nat} (h1 : len < n)
    (hn : n ≤ 2 ^ 58) (h12 : reg st.data .r12 = BitVec.ofNat 64 len)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (n - len))
    (hT : Task x i (reg st.data)) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (fun s => s.pc = Host.addrOf (k + 146) ∧
      rspOf s.data = fr m0 8 ∧ s.data.df = st.data.df ∧ (∀ q, s.data.dmem.get? q = st.data.dmem.get? q) ∧
      reg s.data .rdi = line.1 + BitVec.ofNat 64 (64 * (n - 1)) ∧ reg s.data .rcx = BitVec.ofNat 64 (n - 1) ∧
      Task x i (reg s.data)) st := by
  have hf := C.frame_reg
  have hwf : (wenv st.data [(fr m0 0, 168)] [0] (fun _ => 0) 0).WFRo :=
    wenv_wf1 (rs := []) (fun p hp => by rw [List.mem_singleton] at hp; rw [hp]; exact hf)
      (fun r h1 h2 => absurd h2 (by simp only [List.length_nil]; omega)) fun p hp => absurd hp List.not_mem_nil
  have hm : Match (wenv st.data [(fr m0 0, 168)] [0] (fun _ => 0) 0) sZ st.data :=
    match_ofMachine_ro ⟨rfl, trivial⟩ ⟨hrsp.trans (fr_add m0 0 8).symm, trivial⟩ trivial trivial trivial
  have hsum : endV.eval (wenv st.data [(fr m0 0, 168)] [0] (fun _ => 0) 0) = BitVec.ofNat 64 n := by
    show BinOp.apply .add .W64 (reg st.data .r12) (reg st.data .rbx) = _
    rw [ProverX64V3Clmul.Trace.add_apply, h12, hbx, ← BitVec.ofNat_add, show len + (n - len) = n by omega]
  have hptr : (wenv st.data [(fr m0 0, 168)] [0] (fun _ => 0) 0).load 0 16 8 = line.1 := load_addr (by
    show WordAt st.data.dmem (fr m0 0 + BitVec.ofNat 64 16) 8 _
    rw [fr_add]
    exact hp)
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
      (regs_get hm' g2 (r := .rdi) (v := lastV) (by simp)).trans ?_,
      (regs_get hm' g2 (r := .rcx) (v := .bin .sub .W64 endV (.lit 1)) (by simp)).trans ?_,
      hT.leaf hm' (fun _ => rfl) g2 fun w hw => by simp only [List.mem_cons]; exact .inr (.inr (.inr hw))⟩
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551552) (BinOp.apply .add .W64
        ((wenv st.data [(fr m0 0, 168)] [0] (fun _ => 0) 0).load 0 16 8)
        ((Sym.bin .shl .W64 endV (.lit 6)).eval (wenv st.data [(fr m0 0, 168)] [0] (fun _ => 0) 0))) = _
      rw [ProverX64V3Clmul.Trace.add_apply, ProverX64V3Clmul.Trace.add_apply,
        ProverX64V3Clmul.Ntt.Transpose.shl6_eval hsum, hptr, show 64 * n = 64 * (n - 1) + 64 by omega,
        BitVec.ofNat_add, ProverX64V3Clmul.Ntt.Transpose.m64_add]
    · show BinOp.apply .sub .W64 (endV.eval (wenv st.data [(fr m0 0, 168)] [0] (fun _ => 0) 0)) (BitVec.ofNat 64 1) = _
      rw [hsum, ProverX64V3Clmul.Ntt.HandOver.sub_ofNat (by omega) (by omega)]

/-- **From 122 to the last new line**: `memset` zeroes the new lines before it. -/
theorem zero_run {d : DataMem} (C0 : Cx D x k ka kf kr N0 P Bad c m0 γ d) (hF : Frame (bodyW x m0 (cellOf D c)) m0 d)
    (hs : ScratchF d (cellOf D c) line (2 ^ 64 - 1) len) (ht : γ.tok c.worker = lineTok line) (hlt : len < x.need)
    (hcap : x.need ≤ line.2) (hmax : x.need ≤ 2 ^ 58) (A : At122 k x m0 i len d st) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ)) (fun s => Kept d s.data.dmem ∧
      SameOutside d s.data.dmem (Wr0 D c m0 γ) ∧ At146 k x m0 i (cellOf D c) line len s) st := by
  have hmk : Kept d st.data.dmem := fun q hq => by rw [A.mem]; exact hq
  have C := C0.move hmk fun q _ => A.mem q
  have h0 := C.pre.stack
  have hroom : D.rt.budget + 160 ≤ D.S := Nat.le_trans (by omega) C.at_.roomRt
  have hF1 : Frame (bodyW x m0 (cellOf D c)) m0 st.data.dmem := hF.move (fun _ hw => bodyW_at hw) fun o _ _ _ => A.mem _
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
  obtain ⟨E, hE⟩ : ∃ E, E = wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes), (gotAddr "memset", 8)] [1, 2]
    (fun _ => 0) (Host.addrOf (k + 139)).toBitVec := ⟨_, rfl⟩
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
    exact match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨A.rsp.trans (fr_add m0 0 8).symm, trivial⟩ ⟨rfl, trivial⟩ trivial
      ⟨(hF1.load rfl (o := 8) (v := cellOf D c) (by simp [bodyW, capW, headW])).trans (ofInt_zero _), trivial⟩
  have hb0 : E.regions[0]? = some (fr m0 0, 168) := by rw [hE]; rfl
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
  have hnew : newV.eval E = line.1 + BitVec.ofNat 64 (64 * len) := by
    show BinOp.apply .add .W64 (E.load 1 16 8) ((Sym.bin .shl .W64 (.reg .rcx) (.lit 6)).eval E) = _
    have h12 : (Sym.reg .rcx).eval E = BitVec.ofNat 64 len := (hv .rcx).trans A.rcx
    rw [ProverX64V3Clmul.Trace.add_apply, hptr, ProverX64V3Clmul.Ntt.Transpose.shl6_eval h12]
  have hz : zeroV.eval E = BitVec.ofNat 64 (64 * (x.need - len - 1)) := by
    refine ProverX64V3Clmul.Ntt.Transpose.shl6_eval ?_
    show BinOp.apply .add .W64 (UnOp.apply .not .W64 (E.regs .rbx)) (E.regs .r12) = _
    rw [ProverX64V3Clmul.Trace.add_apply, hv, hv, A.rbx, A.r12]
    simp only [UnOp.apply, low_W64, ext_W64]
    exact ProverX64V3Clmul.Ntt.Transpose.not_add_ofNat hlt (by omega)
  have hdx : (reg st.data .rdx).toNat = x.need - len := by
    rw [A.rdx]
    exact toNat_ofNat_lt (by omega)
  have hcond : ∀ b : Bool, (SBool.cmp .ult .W64 (.reg .rdx) (.lit 2)).eval E = b → b = decide (x.need - len < 2) := by
    rintro b rfl
    show (low .W64 (E.regs .rdx)).ult (low .W64 (BitVec.ofNat 64 2)) = _
    rw [low_W64, low_W64, hv]
    show decide ((reg st.data .rdx).toNat < (BitVec.ofNat 64 2).toNat) = _
    rw [hdx, show (BitVec.ofNat 64 2).toNat = 2 from rfl]
  obtain ⟨⟨p1, p2⟩, c1, c2⟩ := wD_ok
  -- the two ends of the walk
  have hrun : Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (fun s =>
      (Kept d s.data.dmem ∧ SameOutside d s.data.dmem (Wr0 D c m0 γ) ∧ At146 k x m0 i (cellOf D c) line len s) ∨
      (2 ≤ x.need - len ∧ Match E wD.S1 s.data ∧ s.pc = Kraken.label! "memset" ∧
        retOf s.data = Host.addrOf (k + 139))) st := by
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
        hF.move (fun _ hw => bodyW_at hw) fun o _ _ _ => hsd _, scratchF_congr hs (fun q _ => hsd q)
          fun a ha => by rw [hsd]; exact hs.2.2.2.2.2.2.2.1 a ha, ?_, ?_,
        A.task.leaf hm hv p2 fun w hw => by simp only [List.mem_cons]; exact .inr (.inr (.inr hw))⟩)
      · rw [← e]
        exact (regs_get hm p2 (r := .rdi) (v := newV) (by simp)).trans hnew
      · rw [← e]
        exact (regs_get hm p2 (r := .rcx) (v := .reg .rcx) (by simp)).trans A.rcx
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
    (regs_get hm c2 (r := .rdi) (v := newV) (by simp)).trans hnew
  have hdx1 : (reg s1.data .rdx).toNat = 64 * (x.need - len - 1) := by
    rw [(regs_get hm c2 (r := .rdx) (v := zeroV) (by simp)).trans hz]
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
  have f2 : ∀ o, 8 ≤ o → o < 168 → s2.data.dmem.get? (fr m0 o) = s1.data.dmem.get? (fr m0 o) := fun o h8 ho =>
    m2 _ (fr_off_low h0 hroom h8 ho) fun h' => C.tok_stk h' (C.fr_stk ho)
  have hw16 : WordAt s2.data.dmem (fr m0 16) 8 line.1.toNat := by
    have e := u3 (16, .load 1 16 8) (by simp) (by decide)
    simp only [fr_add, Nat.zero_add] at e
    rw [show (Sym.load 1 16 8).eval E = line.1 from hptr] at e
    refine e.of_agree fun j hj => ?_
    rw [fr_add]
    exact f2 _ (by omega) (by omega)
  have hsv : ∀ r, calleeSaved r = true → (r, Sym.reg r) ∈ keepRs → reg s2.data r = reg st.data r := fun r h1 h2 =>
    (hreg r h1).trans ((regs_get hm c2 (r := r) (v := .reg r) (by
      simp only [List.mem_cons]
      exact .inr (.inr (.inr (.inr (.inr (.inr h2))))))).trans (hv r))
  refine (toRun (last_run C2 (hpc2.trans hrt) (hsp2.trans (by rw [hsp]; exact fr_add m0 0 8)) hw16 hlt hmax
    ((hreg .r12 rfl).trans ((regs_get hm c2 (r := .r12) (v := .reg .rcx) (by simp)).trans ((hv _).trans A.rcx)))
    ((hreg .rbx rfl).trans ((regs_get hm c2 (r := .rbx) (v := .reg .rdx) (by simp)).trans ((hv _).trans A.rdx)))
    (A.task.of_regs (hsv .r13 rfl (by simp [keepRs])) (hsv .rbp rfl (by simp [keepRs]))
      (hsv .r14 rfl (by simp [keepRs])) (hsv .r15 rfl (by simp [keepRs]))))).monoR ?_
  rintro s ⟨t1, t2, t3, t4, t5, t6, t7⟩
  have hk : Kept d s.data.dmem := fun q hq => by
    rw [t4]
    exact hkept q (u1 q (hmk q hq))
  have hcellk : ∀ q, InRange (cellOf D c) scratchCellBytes q → s.data.dmem.get? q = d.get? q := fun q hq =>
    (t4 q).trans ((m2 q (fun h' => C.cell_stk hq (fr_low h0 hroom h')) fun h' => C.tok_cell h' hq).trans
      ((u2 q fun h' => C.cell_stk hq (C.frame_stk h')).trans (A.mem q)))
  refine ⟨hk, fun q hq => ?_, t1, t2, t3.trans hdf2, hF1.move (fun _ hw => bodyW_at hw) fun o h8 ho hx => ?_,
    scratchF_congr hs hcellk fun a ha => hk _ (hs.2.2.2.2.2.2.2.1 a ha), t5, t6, t7⟩
  · exact (t4 q).trans ((m2 q (fun h' => hq (jWr_stk (fr_low h0 hroom h'))) fun h' => hq (jWr_tok h')).trans
      ((u2 q fun h' => hq (jWr_stk (C.frame_stk h'))).trans (A.mem q)))
  · have e := u4 o ho (by omega) fun w hw => by
      rw [List.mem_singleton] at hw
      rw [hw]
      simp only
      omega
    simp only [fr_add, Nat.zero_add] at e
    exact (t4 _).trans ((f2 o h8 ho).trans e)

/-- **From 146 to 157**: the last new line zeroed, the new length in the cell. -/
theorem len_run (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (ht : γ.tok c.worker = lineTok line)
    (hpos : 0 < x.need) (hcap : x.need ≤ line.2) (A : At146 k x m0 i (cellOf D c) line len st) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (fun s => Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem (Wr0 D c m0 γ) ∧ Sized k x m0 i (cellOf D c) line x.need s) st := by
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
  have hwf : (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes), (a, 64)] [0] (fun _ => 0) 0).WFRo := by
    refine wf3 C.frame_reg ⟨C.cell_map, C.cell_nw⟩ ⟨fun j hj => ?_, ?_⟩ (C.frame_apart (by decide) fun q => C.cell_stk)
      (C.frame_apart (by decide) fun q hq => C.tok_stk (hlast q hq))
      (ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun j hj hin =>
        C.tok_cell (hlast _ (ProverAsm.Runtime.inRange_ofLt hj)) hin)
    · rw [ha, ProverAsm.Runtime.add_ofNat_add]
      exact hlmap _ (by omega)
    · unfold NoWrap
      rw [hat]
      omega
  have hm0 : Match (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes), (a, 64)] [0] (fun _ => 0) 0) sF
      st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨A.rsp.trans (fr_add m0 0 8).symm, hdi.trans (ofInt_zero _),
      trivial⟩ trivial ⟨?_, trivial⟩ ⟨(A.frame.load rfl (o := 8) (v := cellOf D c)
        (by simp [bodyW, capW, headW])).trans (ofInt_zero _), trivial⟩
    show (BinOp.apply .and .W64 (a + BitVec.ofInt 64 0) (BitVec.ofNat 64 31)).toNat < 1
    rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [ProverX64V3Clmul.Ntt.Transpose.and31 (by rw [hat]; omega)]
    exact Nat.one_pos
  obtain ⟨g1, g2, g3, g4⟩ := wF_ok
  have hb1 : (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes), (a, 64)] [0] (fun _ => 0) 0).regions[1]? =
      some (cellOf D c, scratchCellBytes) := rfl
  have hinc : incV.eval (wenv st.data [(fr m0 0, 168), (cellOf D c, scratchCellBytes), (a, 64)] [0] (fun _ => 0) 0) =
      BitVec.ofNat 64 x.need := by
    show BinOp.apply .add .W64 (reg st.data .rcx) (BitVec.ofNat 64 1) = _
    rw [ProverX64V3Clmul.Trace.add_apply, A.rcx, ← BitVec.ofNat_add, show x.need - 1 + 1 = x.need by omega]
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
      A.frame.move (fun _ hw => bodyW_at hw) fun o _ ho _ => hsame _ fun h =>
        h.elim (fun h => C.cell_stk h (C.fr_stk ho)) fun h => C.tok_stk h (C.fr_stk ho), hscr,
      A.task.leaf hm (fun _ => rfl) g1 fun w hw => by simp only [List.mem_cons]; exact .inr (.inr (.inr hw)), by omega,
      (regs_get hm g1 (r := .r12) (v := .bin .shl .W64 incV (.lit 3)) (by simp)).trans
        (ProverX64V3Clmul.Ntt.Transpose.shl3_eval hinc),
      (regs_get hm g1 (r := .rsi) (v := .load 0 24 8) (by simp)).trans
        (A.frame.load rfl (o := 24) (v := BitVec.ofNat 64 x.chunk) (by simp [bodyW, capW]))⟩

/-- **The resize**: from the lines ready to directive 157 with a length that is enough. -/
theorem resize_run (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (ht : γ.tok c.worker = lineTok line)
    (R : Ready k x m0 i (cellOf D c) line len st) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ)) (fun s => Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem (Wr0 D c m0 γ) ∧ ∃ len, Sized k x m0 i (cellOf D c) line len s) st := by
  have hfit := C.at_.shape.fits
  have hneed : x.need = (x.chunk + 7) / 8 := rfl
  rcases R.place with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩
  · exact .done _ ⟨fun _ h' => h', fun _ _ => rfl, len, h1, R.rsp, R.df, R.frame, R.scr, R.task, h2, h3, h4⟩
  · refine (toRun (to122 C R.rsp R.df R.frame R.scr R.task h1 h4 h5)).bindR fun s1 A => ?_
    refine (zero_run C R.frame R.scr ht (by omega) h3 (by omega) A).bindR fun s2 ⟨b1, b2, B⟩ => ?_
    refine (toRun (len_run (C.move b1 b2) ht (by omega) h3 B)).monoR ?_
    rintro s ⟨t1, t2, t3⟩
    exact ⟨fun q hq => t1 q (b1 q hq), fun q hq => (t2 q hq).trans (b2 q hq), _, t3⟩

end

end

#guard_axioms resize_run

end ProverX64V3Clmul.Ntt.Deep
