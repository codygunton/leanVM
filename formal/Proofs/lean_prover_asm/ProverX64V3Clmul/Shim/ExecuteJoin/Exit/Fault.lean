import ProverX64V3Clmul.Shim.ExecuteJoin.Exit.Success
import ProverX64V3Clmul.Shim.Start
import ProverAsm.Heavy

/-!
# `FaultReturns` (x86-64)

From the return of `cpu::execute::execute` with a fault, the entry's code writes the fault's PC to the output, gives back the fault's name and its message, the witness and the program, and returns with the fault's status.

- `Now.faultHead` (61 to 167): the PC in the output's word 3, and the fault's words in registers;
- `Now.faultBlocks` (167 to 175): the blocks of the fault;
- `Now.faultMid` (175 to 185 or 231): the status and the witness's words to the frame;
- `Now.faultWitness` (185 to 237): the witness, by the loop's second copy (`Loop.fault`);
- **`fault_returns`**.
-/

namespace ProverX64V3Clmul.Shim.ExecuteExit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Statement
open ProverX64V3Clmul.KeccakGkr (InBlocks inRange_num toNat_add_of_lt toNat_sub_of_le)
open ProverX64V3Clmul.Shim.Drop (Blk wordOf_eq_of loadW and_self_eq0)
open ProverX64V3Clmul.Shim.Drop.Trace (sl Runs)
open ProverX64V3Clmul.Shim.ExecuteJoin
open ProverX64V3Clmul.Shim.ProveExec.Sites (callOk gotS)
open ProverX64V3Clmul.DispKit (BackFrom)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverAsm.Model.End (HeapBlock fieldOf vecBlock wBlocks faultIdx)
open ProverAsm.Model.Shim (faultStatusOf)

/-! ## The blocks -/

/-- The start of a block that reads and writes the output. -/
abbrev sR : SState := init [976, 32] [(.rsp, .ptr 0 0), (.r15, .ptr 1 0)]

theorem f61 : Runs (sl ec 61 2) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .cond (.cmp .eq .W64 (.load 0 64 8) (.lit 18446744073709551615)) ".LLeanvmProverExecute_31" ∧ S'.mem = [] ∧ keepB s0 [.r15] S' = true := by
  decide +kernel

theorem f158 : Runs (sl ec 158 9) sR fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [(1, 24, 32)] = true ∧ noCall x = true ∧
    x = .cond (zr 0 72) ".LLeanvmProverExecute_33" ∧ S'.mem = [⟨1, 24, 8, .load 0 168 4⟩] ∧ S'.reg .rdi = some (.load 0 80 8) ∧ S'.reg .rbp = some (.load 0 96 4) ∧ S'.reg .rbx = some (.load 0 104 8) ∧ S'.reg .r14 = some (.load 0 112 8) := by
  decide +kernel

theorem f168 : Runs (sl ec 168 3) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .cond (.not (.cmp .eq .W32 (.reg .rbp) (.lit 5))) ".LLeanvmProverExecute_36" ∧ keepB s0 [.rbp, .rbx, .r14] S' = true := by
  decide +kernel

theorem f171 : Runs (sl ec 171 2) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0)) ".LLeanvmProverExecute_36" ∧ keepB s0 [.rbp, .r14] S' = true := by
  decide +kernel

theorem f173 : Runs (sl ec 173 1) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧ x = .fall ∧ S'.reg .rdi = some (.reg .r14) ∧ keepB s0 [.rbp] S' = true := by
  decide +kernel

/-- The status, as the code computes it from the fault's number. -/
abbrev stSym : Sym := .bin .or .W32 (.reg .rbp) (.lit 32)

theorem f175 : Runs (sl ec 175 10) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [(0, 8, 32)] = true ∧ noCall x = true ∧
    x = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 0 48 8) (.load 0 48 8)) (.lit 0)) ".LLeanvmProverExecute_49" ∧ S'.mem = [⟨0, 24, 8, .load 0 48 8⟩, ⟨0, 8, 8, .load 0 40 8⟩, ⟨0, 16, 4, stSym⟩] := by
  decide +kernel

theorem f185 : Runs (sl ec 185 3) sG fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .jump (Loop.fault.lab 10) ∧ S'.reg .r13 = some (.lit 0) ∧ S'.reg .rbp = some (.load 1 0 8) := by
  decide +kernel

theorem f237 : Runs (sl ec 237 2) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧ x = .fall ∧ S'.reg .rbx = some (.load 0 16 4) := by
  decide +kernel

theorem fCalls : callOk ec 167 (gotS "free@GOTPCREL" "free") "free" = true ∧ callOk ec 174 (gotS "free@GOTPCREL" "free") "free" = true := by
  decide +kernel

theorem fLabels : ec[158]? = some (.label ".LLeanvmProverExecute_31") ∧ ec[168]? = some (.label ".LLeanvmProverExecute_33") ∧ ec[175]? = some (.label ".LLeanvmProverExecute_36") := by
  decide +kernel

/-! ## What the code writes -/

section
variable [Host] {c : Call}

/-- The fault's PC in the output. -/
def Xp (c : Call) (q : BitVec 64) : Prop := InRange (reg c.m .rsi + BitVec.ofNat 64 24) 8 q

/-- The status and the witness's words in the frame. -/
def Xs (c : Call) (q : BitVec 64) : Prop := InRange (c.base + BitVec.ofNat 64 8) 24 q

theorem out_add (hc : c.Legal) {o : Nat} (ho : o < 32) : (reg c.m .rsi + BitVec.ofNat 64 o).toNat = (reg c.m .rsi).toNat + o := by
  have hw := hc.outWrap
  unfold NoWrap at hw
  exact toNat_add_of_lt (by omega)

theorem xp_toNat (hc : c.Legal) {q : BitVec 64} : Xp c q ↔ (reg c.m .rsi).toNat + 24 ≤ q.toNat ∧ q.toNat < (reg c.m .rsi).toNat + 32 := by
  have hw := hc.outWrap
  unfold NoWrap at hw
  unfold Xp
  rw [inRange_num (out_add hc (by omega)) (by omega)]

omit [Host] in
theorem xp_io : ∀ q, Xp c q → InRange (reg c.m .rsi) 32 q := fun q h ↦ by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.range_exists h
  rw [add_ofNat_add]
  exact ProverAsm.Runtime.inRange_add (by omega)

theorem xp_frm (hc : c.Legal) {o : Nat} (ho : o < 976) : ¬ Xp c (c.base + BitVec.ofNat 64 o) := fun h ↦ io_stk hc (.inl (xp_io _ h)) (frm_obj hc ho)

theorem xs_obj (hc : c.Legal) : ∀ q, Xs c q → scratchRet c.m c.n q := fun q h ↦ by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.range_exists h
  rw [add_ofNat_add]
  exact frm_obj hc (by omega)

theorem xs_iff (hc : c.Legal) {o : Nat} (ho : o < 976) : Xs c (c.base + BitVec.ofNat 64 o) ↔ 8 ≤ o ∧ o < 32 := by
  have h := rsp_facts hc
  unfold Xs
  rw [inRange_num (frm_toNat hc (o := 8) (by omega) (.inl (by omega))) (by omega), frm_toNat hc (by omega) (.inl ho)]
  omega

theorem xp_out (hc : c.Legal) : ∀ q, Xp c q → Out c q := fun q h ↦ .inl (.inl (by
  rw [xp_toNat hc] at h
  rw [show ProverAsm.Statement.at' (reg c.m .rsi) 16 = reg c.m .rsi + BitVec.ofNat 64 16 from rfl, inRange_num (out_add hc (by omega)) (by have hw := hc.outWrap; unfold NoWrap at hw; omega)]
  omega))

theorem xs_out (hc : c.Legal) : ∀ q, Xs c q → Out c q := fun q h ↦ by
  have h0 := rsp_facts hc
  right
  unfold Xs at h
  rw [inRange_num (frm_toNat hc (o := 8) (by omega) (.inl (by omega))) (by omega)] at h
  rw [inRange_num (toNat_sub_of_le (S := c.n) (by omega)) (by omega)]
  omega

/-! ## The fault in its slot -/

/-- **The fault's words** in the slot at 64(%rsp): the capacity `n1` and the address `a1` of its site, its number `i`, the capacity `n2` and the address `a2` of a message, and its PC. -/
structure FaultSlot (c : Call) (d : DataMem) (i pc n1 a1 n2 a2 : Nat) : Prop where
  tag : wordOf d (c.base + BitVec.ofNat 64 64) 8 = 2 ^ 64 - 1
  cap : wordOf d (c.base + BitVec.ofNat 64 72) 8 = n1
  ptr : wordOf d (c.base + BitVec.ofNat 64 80) 8 = a1
  idx : wordOf d (c.base + BitVec.ofNat 64 96) 4 = i
  cap2 : wordOf d (c.base + BitVec.ofNat 64 104) 8 = n2
  ptr2 : wordOf d (c.base + BitVec.ofNat 64 112) 8 = a2
  at_ : wordOf d (c.base + BitVec.ofNat 64 168) 4 = pc

/-- The fault's blocks. -/
abbrev faultBl (i n1 a1 n2 a2 : Nat) : List Blk := vecBlock 1 n1 a1 ++ if i = 5 then vecBlock 1 n2 a2 else []

theorem load_frmN (m : MachineData) (rest : List Blk) (o n : Nat) : (En c m rest).load 0 o n = BitVec.ofNat 64 (wordOf m.dmem (c.base + BitVec.ofNat 64 o) n) := by
  rw [loadW, Env.base_ofMachine m ((c.base, 976) :: rest) (fun _ ↦ 0) 0 (r := 0) rfl]
  rfl

variable {σ1 : RtState} {m1 : MachineData} {all : List Blk} {X : BitVec 64 → Prop} {k : Nat} {st : MachineState} {R : MachineState → Prop} {i pc n1 a1 n2 a2 : Nat}

/-- **The fault's words read, and its PC written** (61 to 167 or 168). -/
theorem Now.faultHead (S : Start c σ1 st.data all (Xp c)) (hp : Placed ec k) (hpc : st.pc = Host.addrOf (k + 61)) (h15 : st.data.regs.get64 .r15 = reg c.m .rsi) (Q : FaultSlot c st.data.dmem i pc n1 a1 n2 a2)
    (cont : ∀ st', st'.pc = Host.addrOf (k + if n1 = 0 then 168 else 167) → Now c σ1 st.data all (Xp c) [] σ1 st'.data → wordOf st'.data.dmem (reg c.m .rsi + BitVec.ofNat 64 24) 8 = pc → reg st'.data .rdi = BitVec.ofNat 64 a1 →
      st'.data.regs.get64 .rbp = BitVec.ofNat 64 i → st'.data.regs.get64 .rbx = BitVec.ofNat 64 n2 → st'.data.regs.get64 .r14 = BitVec.ofNat 64 a2 → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hc := S.legal
  have N := S.now
  refine N.run S hp f61 rfl (by decide) noWrites (N.wf0 S) N.start0 hpc fun st1 S' x ⟨e', hmem, hk⟩ N1 hm1 hpc1 ↦ ?_
  subst e'
  have hcd : (SBool.cmp .eq .W64 (.load 0 64 8) (.lit 18446744073709551615)).eval (En c st.data []) = true := by
    show CmpOp.apply .eq .W64 ((En c st.data []).load 0 64 8) (BitVec.ofNat 64 18446744073709551615) = _
    rw [load_frm, Q.tag]
    decide
  simp only [PcOk, hcd, ↓reduceIte] at hpc1
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq (N.wf0 S) hmem
  have h151 : st1.data.regs.get64 .r15 = reg c.m .rsi := (keepB_reg hk N.start0 hm1 .r15 (by simp)).trans h15
  have hA : Area c st1.data (reg c.m .rsi, 32) := N1.ioArea S hc.outWrap (by decide) fun i hi ↦ .inl (ProverAsm.Runtime.inRange_add hi)
  have hwf : (En c st1.data [(reg c.m .rsi, 32)]).WF := N1.pt.wf hc (fun b hb ↦ by rw [List.mem_singleton] at hb; subst hb; exact hA) (List.pairwise_singleton _ _)
  have hmR : Match (En c st1.data [(reg c.m .rsi, 32)]) sR st1.data := N1.start (rest := [(reg c.m .rsi, 32)]) (sz := [32]) (kr := [(.r15, .ptr 1 0)]) (al := []) rfl ⟨h151.trans (BitVec.add_zero _).symm, trivial⟩ trivial
  refine N1.run S hp f158 rfl (by decide) (fun p hp b sz hb q h1 h2 ↦ ?_) hwf hmR (hpc1.trans (ec_label hp fLabels.1)) fun st2 S2 x ⟨e', hmem2, hdi, hbp, hbx, h14⟩ N2 hm2 hpc2 ↦ ?_
  · rw [List.mem_singleton] at hp
    subst hp
    cases hb
    exact .inr ((xp_toNat hc).mpr ⟨h1, h2⟩)
  subst e'
  have ld : ∀ o n, (En c st1.data [(reg c.m .rsi, 32)]).load 0 o n = BitVec.ofNat 64 (wordOf st.data.dmem (c.base + BitVec.ofNat 64 o) n) := fun o n ↦ by rw [load_frmN, hd1]
  have hcd2 : (zr 0 72).eval (En c st1.data [(reg c.m .rsi, 32)]) = decide (n1 = 0) := by
    show CmpOp.apply .eq .W64 ((En c st1.data [(reg c.m .rsi, 32)]).load 0 72 8) (BitVec.ofNat 64 0) = _
    rw [ld, word_eq0, Q.cap]
  simp only [PcOk, hcd2] at hpc2
  refine cont st2 ?_ N2 ?_ ?_ ?_ ?_ ?_
  · by_cases h : n1 = 0
    · simp only [h, decide_true, ↓reduceIte] at hpc2 ⊢
      exact hpc2.trans (ec_label hp fLabels.2.1)
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc2 ⊢
      exact hpc2
  · refine (word_written hm2 (r := 1) (o := 24) (b := reg c.m .rsi) rfl (by decide) (v := .load 0 168 4) (by rw [hmem2]; decide)).trans ?_
    show ((En c st1.data [(reg c.m .rsi, 32)]).load 0 168 4).toNat = pc
    rw [ld, Q.at_, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    rw [← Q.at_]
    rw [ProverX64V3Clmul.Shim.wordOf_four]
    omega
  · exact (hm2.regs _ _ hdi).trans ((ld 80 8).trans (by rw [Q.ptr]))
  · exact (hm2.regs _ _ hbp).trans ((ld 96 4).trans (by rw [Q.idx]))
  · exact (hm2.regs _ _ hbx).trans ((ld 104 8).trans (by rw [Q.cap2]))
  · exact (hm2.regs _ _ h14).trans ((ld 112 8).trans (by rw [Q.ptr2]))

/-- **The fault's blocks given back** (167 to 175). -/
theorem Now.faultBlocks (S : Start c σ1 m1 all X) (hp : Placed ec k) {σ : RtState} (N : Now c σ1 m1 all X [] σ st.data) (hpc : st.pc = Host.addrOf (k + if n1 = 0 then 168 else 167)) (hdi : reg st.data .rdi = BitVec.ofNat 64 a1) (hi : i < 10) (hn2 : n2 < 2 ^ 64)
    (hbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 i) (hbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 n2) (h14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 a2) (hpf : faultBl i n1 a1 n2 a2 <+: all)
    (cont : ∀ st' σ', st'.pc = Host.addrOf (k + 175) → Now c σ1 m1 all X (faultBl i n1 a1 n2 a2) σ' st'.data → st'.data.regs.get64 .rbp = BitVec.ofNat 64 i → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have tail : ∀ (st1 : MachineState) (σ2 : RtState), st1.pc = Host.addrOf (k + 168) → Now c σ1 m1 all X (vecBlock 1 n1 a1) σ2 st1.data → (∀ r ∈ [Reg64.rbp, .rbx, .r14], st1.data.regs.get64 r = st.data.regs.get64 r) → Eventually (step1 Host.exe) R st1 := fun st1 σ2 hpc1 N1 hk1 ↦ by
    refine N1.run S hp f168 rfl (by decide) noWrites (N1.wf0 S) N1.start0 hpc1 fun st2 S2 x ⟨e', hk⟩ N2 hm2 hpc2 ↦ ?_
    subst e'
    have hk2 := fun r hr ↦ (keepB_reg hk N1.start0 hm2 r hr).trans (hk1 r hr)
    have hcd : (SBool.not (.cmp .eq .W32 (.reg .rbp) (.lit 5))).eval (En c st1.data []) = decide (i ≠ 5) := by
      show (!CmpOp.apply .eq .W32 (st1.data.regs.get64 .rbp) (BitVec.ofNat 64 5)) = _
      rw [hk1 .rbp (by simp), hbp]
      have : ∀ i < 10, (!CmpOp.apply .eq .W32 (BitVec.ofNat 64 i) (BitVec.ofNat 64 5)) = decide (i ≠ 5) := by decide
      exact this i hi
    simp only [PcOk, hcd] at hpc2
    by_cases h5 : i = 5
    swap
    · simp only [h5, ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at hpc2
      refine cont st2 σ2 (hpc2.trans (ec_label hp fLabels.2.2)) ?_ ((hk2 .rbp (by simp)).trans hbp)
      rw [faultBl, ite_eq_right h5, List.append_nil]
      exact N2
    simp only [h5, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc2
    refine N2.run S hp f171 rfl (by decide) noWrites (N2.wf0 S) N2.start0 hpc2 fun st3 S3 x ⟨e', hk⟩ N3 hm3 hpc3 ↦ ?_
    subst e'
    have hk3 := keepB_reg hk N2.start0 hm3
    have hbp3 := (hk3 .rbp (by simp)).trans ((hk2 .rbp (by simp)).trans hbp)
    have hcd : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0)).eval (En c st2.data []) = decide (n2 = 0) := by
      show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st2.data.regs.get64 .rbx) (st2.data.regs.get64 .rbx)) (BitVec.ofNat 64 0) = _
      rw [hk2 .rbx (by simp), hbx, and_self_eq0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn2]
    simp only [PcOk, hcd] at hpc3
    by_cases h0 : n2 = 0
    · simp only [h0, decide_true, ↓reduceIte] at hpc3
      refine cont st3 σ2 (hpc3.trans (ec_label hp fLabels.2.2)) ?_ hbp3
      rw [faultBl, ite_eq_left h5, show vecBlock 1 n2 a2 = [] by rw [vecBlock, ite_eq_left h0], List.append_nil]
      exact N3
    simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc3
    have hbl : faultBl i n1 a1 n2 a2 = vecBlock 1 n1 a1 ++ [(BitVec.ofNat 64 a2, 1 * n2)] := by rw [faultBl, ite_eq_left h5, show vecBlock 1 n2 a2 = [(BitVec.ofNat 64 a2, 1 * n2)] by rw [vecBlock, ite_eq_right h0]]
    rw [hbl] at hpf cont
    refine N3.run S hp f173 rfl (by decide) noWrites (N3.wf0 S) N3.start0 hpc3 fun st4 S4 x ⟨e', hdi4, hk⟩ N4 hm4 hpc4 ↦ ?_
    subst e'
    have hk4 := keepB_reg hk N3.start0 hm4
    exact N4.free S (b := (BitVec.ofNat 64 a2, 1 * n2)) (N4.freeGot S hp fCalls.2 hpc4) ((hm4.regs _ _ hdi4).trans ((hk3 .r14 (by simp)).trans ((hk2 .r14 (by simp)).trans h14))) hpf
      fun st5 σ5 hpc5 hr5 N5 ↦ cont st5 σ5 hpc5 N5 ((hr5 .rbp rfl).trans ((hk4 .rbp (by simp)).trans hbp3))
  by_cases h0 : n1 = 0
  · rw [ite_eq_left h0] at hpc
    exact tail st σ hpc (by rw [vecBlock, ite_eq_left h0]; exact N) fun _ _ ↦ rfl
  rw [ite_eq_right h0] at hpc
  have hbl : vecBlock 1 n1 a1 = [(BitVec.ofNat 64 a1, 1 * n1)] := by rw [vecBlock, ite_eq_right h0]
  refine N.free S (b := (BitVec.ofNat 64 a1, 1 * n1)) (N.freeGot S hp fCalls.1 hpc) hdi ?_ fun st1 σ2 hpc1 hr N1 ↦ tail st1 σ2 hpc1 (by rw [hbl]; exact N1) (saved_sub (by decide) hr)
  rw [List.nil_append, ← hbl]
  exact (List.prefix_append _ _).trans hpf

omit [Host] in
/-- The status's four bytes. -/
theorem status_word [Kraken.Labels] {env : Env} {S' : SState} {m : MachineData} (hm : Match env S' m) {b : BitVec 64} (hb : env.regions[0]? = some (b, 976)) (hi : i < 10) (hv : stSym.eval env = BitVec.ofNat 64 (32 + i)) (hw : ∀ j < 4, findWrite 0 (16 + j) S'.mem = some (stSym, j)) :
    wordOf m.dmem (b + BitVec.ofNat 64 16) 4 = 32 + i := by
  have h := hm.bytesAt_write hb (show 16 + 4 ≤ 976 by decide) hw
  rw [hv] at h
  have g : ∀ j < 4, m.dmem.get? (b + BitVec.ofNat 64 16 + BitVec.ofNat 64 j) = some (NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 (32 + i)) j) := fun j hj ↦ by
    have := h j (by simpa using hj)
    simpa using this
  have key : ∀ i < 10, ((List.range 4).map fun j ↦ 256 ^ j * (NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 (32 + i)) j).toNat).sum = 32 + i := by decide
  refine Eq.trans ?_ (key i hi)
  unfold wordOf
  congr 1
  refine List.map_congr_left fun j hj ↦ ?_
  rw [g j (List.mem_range.mp hj)]
  simp [Nat.mul_comm]

/-- **The status and the witness's words** (175 to 185 or 231): the address `w` at 8(%rsp), the length `n` at 24(%rsp), the status at 16(%rsp). -/
theorem Now.faultMid (S : Start c σ1 m1 all (Xs c)) (hp : Placed ec k) {d : List Blk} {σ : RtState} (N : Now c σ1 m1 all (Xs c) d σ st.data) (hpc : st.pc = Host.addrOf (k + 175)) (hi : i < 10) (hbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 i) {w n : Nat}
    (hw : wordOf m1.dmem (c.base + BitVec.ofNat 64 40) 8 = w) (hn : wordOf m1.dmem (c.base + BitVec.ofNat 64 48) 8 = n)
    (cont : ∀ st', st'.pc = Host.addrOf (k + if n = 0 then 231 else 185) → Now c σ1 m1 all (Xs c) d σ st'.data → wordOf st'.data.dmem (c.base + BitVec.ofNat 64 8) 8 = w → wordOf st'.data.dmem (c.base + BitVec.ofNat 64 24) 8 = n →
      wordOf st'.data.dmem (c.base + BitVec.ofNat 64 16) 4 = 32 + i → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hc := S.legal
  have hnlt : n < 2 ^ 64 := by rw [← hn]; exact Drop.wordOf8_lt _ _
  have hwlt : w < 2 ^ 64 := by rw [← hw]; exact Drop.wordOf8_lt _ _
  have ld : ∀ o, 32 ≤ o → o + 8 ≤ 976 → (En c st.data []).load 0 o 8 = BitVec.ofNat 64 (wordOf m1.dmem (c.base + BitVec.ofNat 64 o) 8) := fun o h1 h2 ↦ by
    rw [load_frm, N.frmWord S h2 fun j hj h ↦ by rw [xs_iff hc (by omega)] at h; omega]
  refine N.run S hp f175 rfl (by decide) (fun p hp b sz hb q h1 h2 ↦ ?_) (N.wf0 S) N.start0 hpc fun st1 S' x ⟨e', hmem⟩ N1 hm1 hpc1 ↦ ?_
  · rw [List.mem_singleton] at hp
    subst hp
    cases hb
    refine .inr ?_
    have h0 := rsp_facts hc
    unfold Xs
    rw [inRange_num (frm_toNat hc (o := 8) (by omega) (.inl (by omega))) (by omega), ← base_toNat hc]
    dsimp only at h1 h2
    omega
  subst e'
  have l48 := (ld 48 (by omega) (by omega)).trans (congrArg _ hn)
  have l40 := (ld 40 (by omega) (by omega)).trans (congrArg _ hw)
  have hcd : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 48 8) (.load 0 48 8)) (.lit 0)).eval (En c st.data []) = decide (n = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((En c st.data []).load 0 48 8) ((En c st.data []).load 0 48 8)) (BitVec.ofNat 64 0) = _
    rw [l48, and_self_eq0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnlt]
  simp only [PcOk, hcd] at hpc1
  refine cont st1 ?_ N1 ?_ ?_ ?_
  · by_cases h : n = 0
    · simp only [h, decide_true, ↓reduceIte] at hpc1 ⊢
      exact hpc1.trans (ec_label hp (wLabels .fault (115, 20) (by simp)))
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1 ⊢
      exact hpc1
  · refine (word_written hm1 (r := 0) (o := 8) (b := c.base) rfl (by decide) (v := .load 0 40 8) (by rw [hmem]; decide)).trans ?_
    refine (congrArg BitVec.toNat l40).trans ?_
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwlt]
  · refine (word_written hm1 (r := 0) (o := 24) (b := c.base) rfl (by decide) (v := .load 0 48 8) (by rw [hmem]; decide)).trans ?_
    refine (congrArg BitVec.toNat l48).trans ?_
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnlt]
  · refine status_word hm1 (b := c.base) rfl hi ?_ (by rw [hmem]; decide)
    show BinOp.apply .or .W32 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 32) = _
    rw [hbp]
    have : ∀ i < 10, BinOp.apply .or .W32 (BitVec.ofNat 64 i) (BitVec.ofNat 64 32) = BitVec.ofNat 64 (32 + i) := by decide
    exact this i hi

/-- **The witness freed** (185 or 231 to 237). -/
theorem Now.faultWitness (S : Start c σ1 m1 all X) (hp : Placed ec k) (hX : ∀ o < 976, ¬ X (c.base + BitVec.ofNat 64 o)) {w : BitVec 64} {n cap : Nat} (W : Wit .fault c m1.dmem w n cap) (hpf : wBlocks m1.dmem w.toNat n cap <+: all) {σ : RtState}
    (N : Now c σ1 m1 all X [] σ st.data) (hpc : st.pc = Host.addrOf (k + if n = 0 then 231 else 185)) (cont : ∀ st' σ', st'.pc = Host.addrOf (k + 237) → Now c σ1 m1 all X (wBlocks m1.dmem w.toNat n cap) σ' st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  by_cases h0 : n = 0
  · rw [ite_eq_left h0] at hpc
    exact Now.buffer (L := .fault) S hp hX W hpf (σ3 := σ) (by rw [h0]; exact N) hpc cont
  rw [ite_eq_right h0] at hpc
  obtain ⟨ga, gw⟩ := N.gotArea S
  have hwf : (En c st.data [(gotAddr "free", 8)]).WF := N.pt.wf S.legal (fun b hb ↦ by rw [List.mem_singleton] at hb; subst hb; exact ga) (List.pairwise_singleton _ _)
  have hmG : Match (En c st.data [(gotAddr "free", 8)]) sG st.data := N.start (rest := [(gotAddr "free", 8)]) (sz := [8]) (kr := []) (al := [(.label "free@GOTPCREL", 1, 0)]) rfl trivial ⟨(BitVec.add_zero _).symm, trivial⟩
  refine N.run S hp f185 rfl (by decide) noWrites hwf hmG hpc fun st2 S2 x ⟨e', h13, hbp⟩ N2 hm2 hpc2 ↦ ?_
  subst e'
  refine Now.elements (L := .fault) S hp hX W hpf _ 0 σ st2 rfl (by omega) N2 (hpc2.trans (ec_label hp (wLabels .fault (77, 10) (by simp)))) ?_ (hm2.regs _ _ h13) fun st3 σ3 hpc3 N3 ↦ N3.buffer S hp hX W hpf hpc3 cont
  refine (hm2.regs _ _ hbp).trans ?_
  show (En c st.data [(gotAddr "free", 8)]).load 1 0 8 = _
  rw [load_area st.data (rest := [(gotAddr "free", 8)]) (r := 0) rfl]
  show BitVec.ofNat 64 (wordOf st.data.dmem (gotAddr "free" + 0#64) 8) = _
  rw [BitVec.add_zero, gw, ofNat_toNat']

end

end ProverX64V3Clmul.Shim.ExecuteExit
