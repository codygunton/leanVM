import ProverX64V3Clmul.Shim.ExecuteJoin.Exit.Fault
import ProverAsm.Heavy

/-!
# `FaultReturns`: the blocks of the fault arm joined (x86-64)

- `slot_fault`: a fault in the slot is `FaultSlot`, and its blocks are `faultBl`;
- **`fault_returns`**.
-/

namespace ProverX64V3Clmul.Shim.ExecuteExit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Statement
open ProverX64V3Clmul.KeccakGkr (InBlocks)
open ProverX64V3Clmul.Shim.Drop (Blk wordOf_eq_of notin_of_pfx)
open ProverX64V3Clmul.Shim.ExecuteJoin
open ProverX64V3Clmul.DispKit (BackFrom)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverAsm.Model.End (HeapBlock fieldOf vecBlock wBlocks faultIdx)
open ProverAsm.Model.Shim (faultStatusOf)
open ProverAsm.Model.Execute (ExecError)

section
variable [Host] {c : Call}

/-- A start with its blocks in another order, and with other objects to write. -/
theorem Start.swap {σ1 : RtState} {m1 : MachineData} {L L' : List Blk} {X X' : BitVec 64 → Prop} (S : Start c σ1 m1 L X) (h : L.Perm L') (hX : ∀ q, X' q → Obj c q) : Start c σ1 m1 L' X' where
  legal := S.legal
  pt := S.pt
  nodup := h.nodup_iff.mp S.nodup
  live := fun b hb ↦ S.live b (h.mem_iff.mpr hb)
  off := fun b hb ↦ S.off b (h.mem_iff.mpr hb)
  io := hX

omit [Host] in
/-- **A fault in the slot.** -/
theorem slot_fault {d : DataMem} {e : ExecError} {ebl : List HeapBlock} (h : ResultIn d (c.base + 64#64) (.error e) ebl) :
    ∃ n1 a1 n2 a2, FaultSlot c d (faultIdx e.fault) e.pc n1 a1 n2 a2 ∧ n2 < 2 ^ 64 ∧ ebl = faultBl (faultIdx e.fault) n1 a1 n2 a2 := by
  have f : ∀ j, fieldOf d (c.base + 64#64) j = wordOf d (c.base + BitVec.ofNat 64 (64 + 8 * j)) 8 := fun j ↦ by
    unfold fieldOf
    rw [← add_ofNat_add]
  obtain ⟨h0, -, h3, h12, hb⟩ := h
  simp only [f] at h0 h3 h12 hb
  exact ⟨_, _, _, _, ⟨h0, rfl, rfl, (ProverX64V3Clmul.Shim.wordOf_four _ _).trans h3, rfl, rfl, (ProverX64V3Clmul.Shim.wordOf_four _ _).trans h12⟩, Drop.wordOf8_lt _ _, hb⟩

omit [Host] in
/-- The number of a fault, and its status. -/
theorem fault_idx (f : ProverAsm.Model.Execute.Fault) : faultIdx f < 10 ∧ faultStatusOf f = 32 + faultIdx f := by
  cases f <;> simp [faultIdx, faultStatusOf]

/-- **`FaultReturns`.** From `cpu::execute::execute`'s return with a fault, the entry's code writes the fault's PC, gives back the fault, the witness and the program, and returns with the fault's status. -/
theorem fault_returns : FaultReturns := by
  intro c k σ M t p bl m2 e st hl hp hc A _ back hB
  obtain ⟨σ', H', ebl, SS, HO, hres⟩ := hB
  obtain ⟨kt, kd, kh, kw, K⟩ := codes_placed hl.1 hp
  rw [A.result] at hres
  have B : After c k σ M t p bl m2 σ' H' st.data := ⟨hc, A, SS⟩
  obtain ⟨n1, a1, n2, a2, Q, hn2, hE⟩ := slot_fault hres
  obtain ⟨hi, hst⟩ := fault_idx e.fault
  generalize faultIdx e.fault = i at Q hE hi hst
  have hpm : (witBl c m2 ++ (ebl ++ bl)).Perm (ebl ++ (witBl c m2 ++ bl)) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right bl
  have S0 : Start c σ' st.data (ebl ++ (witBl c m2 ++ bl)) (Xp c) := (B.start HO (back_rsp B back)).swap hpm fun q h ↦ .inr (.inl (xp_io q h))
  refine Now.faultHead S0 hp (back.1.trans A.frame.ret) (after_r15 B) Q fun s1 pc1 N1 hpcw hdi hbp hbx h14 ↦ ?_
  have F1 := (since_refl S0).step S0 N1 (xp_out hc)
  have S1 : Start c σ' s1.data (ebl ++ (witBl c m2 ++ bl)) (Xs c) := next_same N1 S0 fun q h ↦ .inl (xs_obj hc q h)
  have frm1 : ∀ o, 32 ≤ o ∧ o < 64 ∨ 656 ≤ o → o < 976 → s1.data.dmem.get? (c.base + BitVec.ofNat 64 o) = m2.dmem.get? (c.base + BitVec.ofNat 64 o) := fun o h1 h2 ↦
    (N1.frm S0 h2 (xp_frm hc h2)).trans (B.frm (by omega) h2)
  have w1 : ∀ o, 32 ≤ o ∧ o + 8 ≤ 64 → wordOf s1.data.dmem (c.base + BitVec.ofNat 64 o) 8 = wordOf m2.dmem (c.base + BitVec.ofNat 64 o) 8 := fun o ho ↦ wordOf_eq_of fun i hi ↦ by
    rw [add_ofNat_add]
    exact frm1 _ (.inl (by omega)) (by omega)
  have fw : ∀ j, fieldOf m2.dmem (c.base + 32#64) j = wordOf m2.dmem (c.base + BitVec.ofNat 64 (32 + 8 * j)) 8 := fun j ↦ by
    unfold fieldOf
    rw [← add_ofNat_add]
  refine Now.faultBlocks S1 hp S1.now pc1 hdi hi hn2 hbp hbx h14 (by rw [← hE]; exact List.prefix_append _ _) fun s2 σ2 pc2 N2 hbp2 ↦ ?_
  rw [← hE] at N2
  refine Now.faultMid S1 hp N2 pc2 hi hbp2 ((w1 40 (by omega)).trans ((fw 1).symm.trans A.witness.1)) ((w1 48 (by omega)).trans ((fw 2).symm.trans A.witness.2.1)) fun s3 pc3 N3 w8 w24 w16 ↦ ?_
  have F3 := F1.step S1 N3 (xs_out hc)
  have S3 : Start c σ2 s3.data (witBl c m2 ++ bl) X0 := N3.next S1 fun _ h ↦ h.elim
  have frm3 : ∀ o, 32 ≤ o ∧ o < 64 ∨ 656 ≤ o → o < 976 → s3.data.dmem.get? (c.base + BitVec.ofNat 64 o) = m2.dmem.get? (c.base + BitVec.ofNat 64 o) := fun o h1 h2 ↦
    (N3.frm S1 h2 fun h ↦ by rw [xs_iff hc h2] at h; omega).trans (frm1 o h1 h2)
  have blk3 : ∀ b ∈ witBl c m2 ++ bl, ∀ q, InRange b.1 b.2 q → s3.data.dmem.get? q = m2.dmem.get? q := fun b hb q hq ↦ by
    have hm := List.mem_append_right ebl hb
    refine (N3.blk S1 hm (notin_of_pfx List.prefix_rfl S1.nodup hb) hq).trans ((N1.blk S0 hm List.not_mem_nil hq).trans ?_)
    exact (B.old (List.mem_append.mpr (List.mem_append.mp hb).symm)).2.2.2.2.2 q hq
  have frmT : ∀ o, 656 ≤ o → o < 976 → s3.data.dmem.get? (c.base + BitVec.ofNat 64 o) = m2.dmem.get? (c.base + BitVec.ofNat 64 o) := fun o h1 h2 ↦ frm3 o (.inr h1) h2
  have hpr := B.programOf frmT fun b hb ↦ blk3 b (List.mem_append_right _ hb)
  have Z := ((B.consts S0.live).step (d := []) S0 N1).step S1 N3
  obtain ⟨W, hW⟩ := B.witOf (L := .fault) w24 w8 (wordOf_eq_of fun i hi ↦ by rw [add_ofNat_add]; exact frm3 _ (.inl (by omega)) (by omega)) fun b hb ↦ blk3 b (List.mem_append_left _ hb)
  refine Now.faultWitness S3 hp (fun _ _ h ↦ h) W (by rw [hW]; exact List.prefix_append _ _) S3.now pc3 fun s4 σ4 pc4 N4 ↦ ?_
  rw [hW] at N4
  refine N4.run S3 hp f237 rfl (by decide) noWrites (N4.wf0 S3) N4.start0 pc4 fun s5 S5 x ⟨e5, hb5⟩ N5 hm5 pc5 ↦ ?_
  subst e5
  refine N5.run S3 hp r239 rfl (by decide) noWrites (N5.wf0 S3) N5.start0 pc5 fun s6 S6 x ⟨e6, hdi6, hk6⟩ N6 hm6 pc6 ↦ ?_
  subst e6
  refine N6.program S3 K.program K.hints hp rCalls.2.2.1 pc6 ((hm6.regs _ _ hdi6).trans (ptr_frm _ 704)) (fun _ _ _ h ↦ h) hpr Z.jt Z.jtOff Z.jtGot List.prefix_rfl fun s7 σ7 pc7 hr7 N7 ↦ ?_
  have hbx7 : s7.data.regs.get64 .rbx = BitVec.ofNat 64 (32 + i) := by
    refine (hr7 .rbx rfl).trans ((keepB_reg hk6 N5.start0 hm6 .rbx (by simp)).trans ((hm5.regs _ _ hb5).trans ?_))
    show (En c s4.data []).load 0 16 4 = _
    rw [load_frmN, N4.frmWord S3 (by decide) fun _ _ h ↦ h, w16]
  have hds : ∀ b ∈ [] ++ [] ++ ebl ++ (witBl c m2 ++ bl), b ∈ witBl c m2 ++ (ebl ++ bl) := fun b hb ↦ hpm.mem_iff.mpr (by simpa using hb)
  refine to_return B HO hp S3 (fun _ _ h ↦ h) (B.back_word frmT) (B.saved frmT) N7 (F3.step S3 N7 fun _ h ↦ h.elim) hds pc7 fun out h1 h2 h3 h4 ↦ ⟨h1, ?_, ⟨?_, ?_⟩, h2⟩
  · show (out.data.regs.get64 .rax).toNat % 2 ^ 32 = _
    rw [h4, hbx7, hst]
    have : ∀ i < 10, (UnOp.apply .trunc .W32 (BitVec.ofNat 64 (32 + i))).toNat % 2 ^ 32 = 32 + i := by decide
    exact this i hi
  -- the output
  · have same : ∀ o, 16 ≤ o → o < 24 → out.data.dmem.get? (reg c.m .rsi + BitVec.ofNat 64 o) = m2.dmem.get? (reg c.m .rsi + BitVec.ofNat 64 o) := fun o h5 h6 ↦ by
      have hq : Io c (reg c.m .rsi + BitVec.ofNat 64 o) := .inl (ProverAsm.Runtime.inRange_add (by omega))
      rw [h3]
      refine (N7.out S3 hq fun h ↦ h).trans ((N3.out S1 hq fun h ↦ io_stk hc hq (xs_obj hc _ h)).trans ((N1.out S0 hq fun h ↦ ?_).trans (B.io hq)))
      rw [xp_toNat hc, out_add hc (by omega)] at h
      omega
    have hz := (ProverX64V3Clmul.KeccakGkr.Prove.wordAt_of_natAt A.out.2.1).2
    rw [ProverAsm.Statement.at'] at hz
    refine out_word (fun q hq ↦ by rw [h3]; exact (N7.pt.obj q hq).1) (by omega) ((wordOf_eq_of fun i hi ↦ ?_).trans hz) (by decide)
    rw [add_ofNat_add]
    exact same _ (by omega) (by omega)
  · refine out_word (fun q hq ↦ by rw [h3]; exact (N7.pt.obj q hq).1) (by omega) ((wordOf_eq_of fun i hi ↦ ?_).trans hpcw) ?_
    · have hq : Io c (reg c.m .rsi + BitVec.ofNat 64 (24 + i)) := .inl (ProverAsm.Runtime.inRange_add (by omega))
      rw [add_ofNat_add, h3]
      exact (N7.out S3 hq fun h ↦ h).trans (N3.out S1 hq fun h ↦ io_stk hc hq (xs_obj hc _ h))
    · rw [← hpcw]
      exact Drop.wordOf8_lt _ _

end

end ProverX64V3Clmul.Shim.ExecuteExit

#guard_axioms ProverX64V3Clmul.Shim.ExecuteExit.fault_returns
