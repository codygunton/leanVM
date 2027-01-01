import ProverX64V3Clmul.Shim.ExecuteJoin.Exit.Release
import ProverAsm.Heavy

/-!
# The entry's own code after `cpu::execute::execute`: from the run's words to the return (x86-64)

- `Now.small`: where the buffer is too small (130), the run and the program freed, status 3 (243);
- `Now.fits`: after the words (352), the same, status 0;
- `Now.ret`: the epilogue (243).
-/

namespace ProverX64V3Clmul.Shim.ExecuteExit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Shim.ProveExec.Sites
open ProverX64V3Clmul.Shim.Drop (Blk Within notin_of_pfx within_add and_self_eq0)
open ProverX64V3Clmul.Shim.Drop.Trace (sl sl_in sl_len Runs CapOk)
open ProverX64V3Clmul.Shim.ExecuteJoin (Call entryFrame)
open ProverX64V3Clmul.Execute.Word (unwrittenConst)
open ProverAsm.Contract.Layout (traceBlocks)
open ProverAsm.Model.End (ProgramRepr HeapBlock)

/-! ## The blocks -/

theorem r153 : Runs (sl ec 153 2) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧ x = .fall ∧ S'.reg .rdi = some (.ptr 0 416) := by decide +kernel

theorem r156 : Runs (sl ec 156 2) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧ x = .jump ".LLeanvmProverExecute_52" ∧ S'.reg .rbx = some (.lit 3) := by decide +kernel

theorem r239 : Runs (sl ec 239 3) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧ x = .fall ∧ S'.reg .rdi = some (.ptr 0 704) ∧ keepB s0 [.rbx] S' = true := by decide +kernel

theorem r379 : Runs (sl ec 379 3) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧ x = .fall ∧ S'.reg .rdi = some (.ptr 0 416) := by decide +kernel

theorem r383 : Runs (sl ec 383 1) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧ x = .fall ∧ S'.reg .rdi = some (.ptr 0 704) := by decide +kernel

theorem r385 : Runs (sl ec 385 2) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧ x = .jump ".LLeanvmProverExecute_53" ∧ S'.reg .rbx = some (.lit 0) := by decide +kernel

/-- The caller's registers in the frame, as the epilogue reads them. -/
abbrev popped : List (Reg64 × Nat) := [(.rbx, 920), (.r12, 928), (.r13, 936), (.r14, 944), (.r15, 952), (.rbp, 960)]

theorem r243 : Runs (sl ec 243 10) s0 fun S' x ↦ x = .ret (.load 0 968 8) ∧ S'.mem = [] ∧ S'.reg .rsp = some (.ptr 0 976) ∧ S'.reg .rax = some (.un .trunc .W32 (.reg .rbx)) ∧
    (popped.all fun p ↦ decide (S'.reg p.1 = some (.load 0 p.2 8))) = true := by decide +kernel

theorem rCalls : callOk ec 155 (init [8] [(.rsp, .ptr 0 8)]) ProverX64V3Clmul.Execute.TraceTraceTrace2.entryLabel = true ∧ callOk ec 382 (init [8] [(.rsp, .ptr 0 8)]) ProverX64V3Clmul.Execute.TraceTraceTrace2.entryLabel = true ∧
    callOk ec 242 (init [8] [(.rsp, .ptr 0 8)]) ProverX64V3Clmul.Isa.ProgramProgramProgram.entryLabel = true ∧ callOk ec 384 (init [8] [(.rsp, .ptr 0 8)]) ProverX64V3Clmul.Isa.ProgramProgramProgram.entryLabel = true := by
  decide +kernel

theorem rLabels : ec[239]? = some (.label ".LLeanvmProverExecute_52") ∧ ec[243]? = some (.label ".LLeanvmProverExecute_53") := by decide +kernel

section
variable [Host]

/-- **The entry's code and what it calls, in the program.** -/
structure Codes (k kt kd kh kw : Nat) : Prop where
  entry : Placed ec k
  trace : Placed ProverX64V3Clmul.Execute.TraceTraceTrace2.code kt
  program : Placed ProverX64V3Clmul.Isa.ProgramProgramProgram.code kd
  hints : Placed ProverX64V3Clmul.Isa.IsaRHintHashMap.code kh
  word : Placed ProverX64V3Clmul.Execute.MemoryWord.code kw

/-- **The constants that the callees read**: the jump table of the hint map's drop, and the word of a cell that no step wrote. -/
structure Consts (c : Call) (σ1 : RtState) (m1 : MachineData) (all : List Blk) : Prop where
  jt : HintsJtAt m1.dmem
  jtOff : Const c σ1 m1 all ((Kraken.label! hintsJtLabel).toBitVec, 64)
  jtGot : GotApart (Kraken.label! hintsJtLabel).toBitVec 64
  zero : BytesAt m1.dmem (addrOf unwrittenConst) (List.replicate 24 0)
  zeroWrap : NoWrap (addrOf unwrittenConst) 24
  zeroOff : Const c σ1 m1 all (addrOf unwrittenConst, 24)

/-- A `Vec`'s buffer of `cap` elements of `sz` bytes. -/
abbrev optBl (sz cap : Nat) (p : BitVec 64) : List Blk := if cap = 0 then [] else [(p, sz * cap)]

/-- **The run and the program in the frame**, with the blocks that they own. -/
structure Objs (c : Call) (d : DataMem) (PR : ProgramRepr) (p : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (pb ub : BitVec 64) (P pcap ucap : Nat) (pg : Nat → BitVec 64) : Prop where
  pages : Pages c d pb P pcap pg
  pcap : wordOf d (c.base + BitVec.ofNat 64 360) 8 = pcap
  ucap : wordOf d (c.base + BitVec.ofNat 64 392) 8 = ucap
  uptr : wordOf d (c.base + BitVec.ofNat 64 400) 8 = ub.toNat
  trace : CapOk d (c.base + BitVec.ofNat 64 416)
  program : PR.programAt d (c.base + BitVec.ofNat 64 704) p bl

/-- **The blocks of the run and of the program**, as the code frees them. -/
def runBl (c : Call) (d : DataMem) (bl : List HeapBlock) (pb ub : BitVec 64) (P pcap ucap : Nat) (pg : Nat → BitVec 64) : List Blk :=
  pageBl pg P ++ optBl 8 pcap pb ++ optBl 4 ucap ub ++ traceBlocks d (c.base + BitVec.ofNat 64 416) ++ bl

variable {c : Call} {σ1 : RtState} {m1 : MachineData} {all : List Blk} {X : BitVec 64 → Prop} {k kt kd kh kw : Nat} {R : MachineState → Prop} {σ : RtState} {st : MachineState}
  {PR : ProgramRepr} {p : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {pb ub : BitVec 64} {P pcap ucap : Nat} {pg : Nat → BitVec 64}

theorem ptr_frm (m : MachineData) (o : Nat) : (Sym.ptr 0 (o : Int)).eval (En c m []) = c.base + BitVec.ofNat 64 o := by
  show c.base + BitVec.ofInt 64 (o : Int) = _
  rw [BitVec.ofInt_natCast]

theorem runBl_buf (hP : P ≠ 0) (hle : P ≤ pcap) (S : Start c σ1 m1 (runBl c m1.dmem bl pb ub P pcap ucap pg) X) : (pb, 8 * pcap) ∈ runBl c m1.dmem bl pb ub P pcap ucap pg ∧ (pb, 8 * pcap) ∉ [] ++ pageBl pg P := by
  have h1 : (pb, 8 * pcap) ∈ optBl 8 pcap pb := by rw [optBl, ite_eq_right (by omega)]; exact List.mem_singleton_self _
  have hp : pageBl pg P ++ optBl 8 pcap pb <+: runBl c m1.dmem bl pb ub P pcap ucap pg := by
    unfold runBl
    exact (List.prefix_append _ _).trans ((List.prefix_append _ _).trans (List.prefix_append _ _))
  exact ⟨hp.subset (List.mem_append_right _ h1), notin_of_pfx hp S.nodup h1⟩

/-- **The buffer is too small** (130 to 243): the run and the program freed, 3 in RBX. -/
theorem Now.small (S : Start c σ1 m1 (runBl c m1.dmem bl pb ub P pcap ucap pg) X) (K : Codes k kt kd kh kw) (Z : Consts c σ1 m1 (runBl c m1.dmem bl pb ub P pcap ucap pg)) (hX : ∀ o < 976, ¬ X (c.base + BitVec.ofNat 64 o)) (O : Objs c m1.dmem PR p bl pb ub P pcap ucap pg)
    (N : Now c σ1 m1 (runBl c m1.dmem bl pb ub P pcap ucap pg) X [] σ st.data) (hpc : st.pc = Host.addrOf (k + 130))
    (cont : ∀ st' σ', st'.pc = Host.addrOf (k + 243) → Now c σ1 m1 (runBl c m1.dmem bl pb ub P pcap ucap pg) X (runBl c m1.dmem bl pb ub P pcap ucap pg) σ' st'.data → st'.data.regs.get64 .rbx = 3#64 → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hp := K.entry
  have q5 : pageBl pg P ++ optBl 8 pcap pb ++ optBl 4 ucap ub ++ traceBlocks m1.dmem (c.base + BitVec.ofNat 64 416) ++ bl <+: runBl c m1.dmem bl pb ub P pcap ucap pg := List.prefix_rfl
  have q4 := (List.prefix_append _ _).trans q5
  have q3 := (List.prefix_append _ _).trans q4
  have q2 := (List.prefix_append _ _).trans q3
  have q1 := (List.prefix_append _ _).trans q2
  refine N.pages S hp hX pagesSmall O.pages (by rw [List.nil_append]; exact q1) (fun h ↦ runBl_buf h O.pages.le S) hpc fun st1 σ1' hpc1 N1 _ hb1 ↦ ?_
  rw [List.nil_append] at N1
  refine N1.opt S hp hX bufSmall O.pcap hpc1 q2 (fun m _ hk ↦ (hk .rbx (by simp)).trans hb1) fun st2 σ2 hpc2 N2 _ ↦ ?_
  refine N2.opt S hp hX readsSmall (p := ub) O.ucap hpc2 q3 (fun m Nm _ ↦ ?_) fun st3 σ3 hpc3 N3 _ ↦ ?_
  · show (En c m []).load 0 400 8 = _
    rw [Nm.frmLoad S hX [] (by decide), O.uptr, ofNat_toNat']
  refine N3.run S hp r153 rfl (by decide) noWrites (N3.wf0 S) N3.start0 hpc3 fun st4 S4 x ⟨e', hdi⟩ N4 hm4 hpc4 ↦ ?_
  subst e'
  refine N4.trace S K.trace hp rCalls.1 hpc4 ((hm4.regs _ _ hdi).trans (ptr_frm _ 416)) (fun o ho _ ↦ hX o ho) O.trace q4 fun st5 σ5 hpc5 _ N5 ↦ ?_
  refine N5.run S hp r156 rfl (by decide) noWrites (N5.wf0 S) N5.start0 hpc5 fun st6 S6 x ⟨e', hbx⟩ N6 hm6 hpc6 ↦ ?_
  subst e'
  refine N6.run S hp r239 rfl (by decide) noWrites (N6.wf0 S) N6.start0 (hpc6.trans (ec_label hp rLabels.1)) fun st7 S7 x ⟨e', hdi, hk⟩ N7 hm7 hpc7 ↦ ?_
  subst e'
  refine N7.program S K.program K.hints hp rCalls.2.2.1 hpc7 ((hm7.regs _ _ hdi).trans (ptr_frm _ 704)) (fun o ho _ ↦ hX o ho) O.program Z.jt Z.jtOff Z.jtGot q5 fun st8 σ8 hpc8 hr8 N8 ↦ ?_
  exact cont st8 σ8 hpc8 N8 ((hr8 .rbx rfl).trans ((keepB_reg hk N6.start0 hm7 .rbx (by simp)).trans (hm6.regs _ _ hbx)))

/-- **After the run's words** (352 to 243): the run and the program freed, 0 in RBX. R14 has the reads' buffer. -/
theorem Now.fits (S : Start c σ1 m1 (runBl c m1.dmem bl pb ub P pcap ucap pg) X) (K : Codes k kt kd kh kw) (Z : Consts c σ1 m1 (runBl c m1.dmem bl pb ub P pcap ucap pg)) (hX : ∀ o < 976, ¬ X (c.base + BitVec.ofNat 64 o)) (O : Objs c m1.dmem PR p bl pb ub P pcap ucap pg)
    (N : Now c σ1 m1 (runBl c m1.dmem bl pb ub P pcap ucap pg) X [] σ st.data) (hpc : st.pc = Host.addrOf (k + 352)) (h14 : st.data.regs.get64 .r14 = ub)
    (cont : ∀ st' σ', st'.pc = Host.addrOf (k + 243) → Now c σ1 m1 (runBl c m1.dmem bl pb ub P pcap ucap pg) X (runBl c m1.dmem bl pb ub P pcap ucap pg) σ' st'.data → st'.data.regs.get64 .rbx = 0#64 → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hp := K.entry
  have q5 : pageBl pg P ++ optBl 8 pcap pb ++ optBl 4 ucap ub ++ traceBlocks m1.dmem (c.base + BitVec.ofNat 64 416) ++ bl <+: runBl c m1.dmem bl pb ub P pcap ucap pg := List.prefix_rfl
  have q4 := (List.prefix_append _ _).trans q5
  have q3 := (List.prefix_append _ _).trans q4
  have q2 := (List.prefix_append _ _).trans q3
  have q1 := (List.prefix_append _ _).trans q2
  refine N.pages S hp hX pagesFits O.pages (by rw [List.nil_append]; exact q1) (fun h ↦ runBl_buf h O.pages.le S) hpc fun st1 σ1' hpc1 N1 hk1 hb1 ↦ ?_
  rw [List.nil_append] at N1
  refine N1.opt S hp hX bufFits O.pcap hpc1 q2 (fun m _ hk ↦ (hk .rbx (by simp)).trans hb1) fun st2 σ2 hpc2 N2 hk2 ↦ ?_
  have h142 : st2.data.regs.get64 .r14 = ub := (hk2 .r14 (by simp)).trans ((hk1 .r14 (by simp)).trans h14)
  refine N2.opt S hp hX readsFits O.ucap hpc2 q3 (fun m _ hk ↦ (hk .r14 (by simp)).trans h142) fun st3 σ3 hpc3 N3 _ ↦ ?_
  refine N3.run S hp r379 rfl (by decide) noWrites (N3.wf0 S) N3.start0 hpc3 fun st4 S4 x ⟨e', hdi⟩ N4 hm4 hpc4 ↦ ?_
  subst e'
  refine N4.trace S K.trace hp rCalls.2.1 hpc4 ((hm4.regs _ _ hdi).trans (ptr_frm _ 416)) (fun o ho _ ↦ hX o ho) O.trace q4 fun st5 σ5 hpc5 _ N5 ↦ ?_
  refine N5.run S hp r383 rfl (by decide) noWrites (N5.wf0 S) N5.start0 hpc5 fun st6 S6 x ⟨e', hdi⟩ N6 hm6 hpc6 ↦ ?_
  subst e'
  refine N6.program S K.program K.hints hp rCalls.2.2.2 hpc6 ((hm6.regs _ _ hdi).trans (ptr_frm _ 704)) (fun o ho _ ↦ hX o ho) O.program Z.jt Z.jtOff Z.jtGot q5 fun st7 σ7 hpc7 _ N7 ↦ ?_
  refine N7.run S hp r385 rfl (by decide) noWrites (N7.wf0 S) N7.start0 hpc7 fun st8 S8 x ⟨e', hbx⟩ N8 hm8 hpc8 ↦ ?_
  subst e'
  exact cont st8 σ7 (hpc8.trans (ec_label hp rLabels.2)) N8 (hm8.regs _ _ hbx)

/-- **The epilogue** (243): the caller's registers and the return address from the frame. -/
theorem Now.ret {all d : List Blk} (S : Start c σ1 m1 all X) (hp : Placed ec k) (hX : ∀ o < 976, ¬ X (c.base + BitVec.ofNat 64 o)) (N : Now c σ1 m1 all X d σ st.data) (hpc : st.pc = Host.addrOf (k + 243))
    (cont : ∀ st', st'.pc = Int64.ofBitVec (BitVec.ofNat 64 (wordOf m1.dmem (c.base + BitVec.ofNat 64 968) 8)) → rspOf st'.data = c.base + BitVec.ofNat 64 976 → st'.data.df = false → st'.data.dmem = st.data.dmem →
      (∀ p ∈ popped, st'.data.regs.get64 p.1 = BitVec.ofNat 64 (wordOf m1.dmem (c.base + BitVec.ofNat 64 p.2) 8)) → st'.data.regs.get64 .rax = UnOp.apply .trunc .W32 (st.data.regs.get64 .rbx) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨S', x, hx, e', hmem, hsp, hax, hpop⟩ := r243
  subst e'
  have hl := ec_len
  have hwf := N.wf0 S
  refine exec_at (sl_in hp (by omega) (by decide)) hx hwf nofun hpc N.start0 fun st' hm' hpc' ↦ ?_
  refine cont st' ?_ ((hm'.regs _ _ hsp).trans (ptr_frm _ 976)) (hm'.df.trans N.pt.df) (hm'.dmem_eq hwf hmem) (fun q hq ↦ ?_) (hm'.regs _ _ hax)
  · refine hpc'.trans ?_
    show Int64.ofBitVec ((En c st.data []).load 0 968 8) = _
    rw [N.frmLoad S hX [] (by decide)]
  · have h1 := List.all_eq_true.mp hpop q hq
    refine (hm'.regs _ _ (of_decide_eq_true h1)).trans ?_
    show (En c st.data []).load 0 q.2 8 = _
    refine N.frmLoad S hX [] ?_
    simp only [popped, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end

#guard_axioms Now.small
#guard_axioms Now.fits
#guard_axioms Now.ret

end ProverX64V3Clmul.Shim.ExecuteExit
