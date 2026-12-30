module

public import ProverX64V3Clmul.Shim.Drop.Compiled.Scan

/-!
# The `CompiledProgram` drop: a full bucket

The drop of the `t`th full bucket, from `b10` (the scan's mask not zero) to `b6` (its bit cleared):

- `b10`, `b11` (`bucket_b10`): the bucket's address from the mask's lowest bit, its `Vec`'s buffer and
  end saved in the frame, the first `RHint` (`El`), or `b20` if there is none (`Bk`);
- `b16` (`elem_b16`): the jump on the `RHint`'s tag through `.LJTI191_0` (`jt_target`), its `String`
  or `Vec` freed if it owns one (`b12`, `b17`, `b18`, `b13`);
- `b15` (`elem_b15`): the next `RHint`, or `b20`; `elems` loops over them by induction;
- `b20`, `b21`, `b22` (`Cx.bucket_end`): the `Vec`'s buffer freed if its capacity is not zero.
-/

namespace ProverX64V3Clmul.Shim.Drop.Compiled

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverAsm.Model.End ProverX64V3Clmul.Isa.IsaCompiledProgramCompiledProgram
open ProverX64V3Clmul.Shim.Drop.Hints (hF E LW fb fi fiAt ctz32_lo ctzShl lowest_unique bk_end
  infix_take infix_drop m_n m_bk)

@[expose] public section

/-- **At the `t`th full bucket**: the scan's state, the mask not zero, the bucket's `Vec`'s buffer
at frame `16`, the bucket's end at `32`, the full buckets left at `40`. -/
structure Bk [Kraken.Labels] (m0 : MachineData) (a : BitVec 64) (t g B : Nat) (st : MachineState) :
    Prop where
  scan : Scan m0 a t g B st
  hB : B ≠ 0
  ht : t < itm m0 a
  l16 : LW m0 st.data.dmem 16 (vptr m0 a t)
  l32 : LW m0 st.data.dmem 32 (bk m0 a t + BitVec.ofNat 64 32).toNat
  l40 : LW m0 st.data.dmem 40 (itm m0 a - t)

/-- **At the `j`th `RHint` of the `t`th full bucket**: `Bk`, R14 sixteen bytes into it, R12 the
`RHint`s left. -/
structure El [Kraken.Labels] (m0 : MachineData) (a : BitVec 64) (t g B j : Nat) (st : MachineState) :
    Prop extends Bk m0 a t g B st where
  hj : j < vlen m0 a t
  r14 : st.data.regs.get64 .r14 = elem m0 a t j + BitVec.ofNat 64 16
  r12 : (st.data.regs.get64 .r12).toNat = vlen m0 a t - j

end

public section

/-- The frame words `Bk` reads. -/
theorem Bk.keep [Kraken.Labels] {m0 : MachineData} {a : BitVec 64} {t g B : Nat} {st st' : MachineState}
    (K : Bk m0 a t g B st)
    (hr : ∀ r ∈ [Reg64.r15, .r13, .rbp, .rbx], st'.data.regs.get64 r = st.data.regs.get64 r)
    (hw : ∀ off ∈ [8, 16, 24, 32, 40], wordOf st'.data.dmem (fb m0 + BitVec.ofNat 64 off) 8 =
      wordOf st.data.dmem (fb m0 + BitVec.ofNat 64 off) 8) : Bk m0 a t g B st' where
  scan := K.scan.keep hr fun off hoff ↦ hw off (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff ⊢; omega)
  hB := K.hB
  ht := K.ht
  l16 := (hw 16 (by simp)).trans K.l16
  l32 := (hw 32 (by simp)).trans K.l32
  l40 := (hw 40 (by simp)).trans K.l40

variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {a : BitVec 64}
  {m0 mp : MachineData} {d : List Blk} {st : MachineState} {t g B : Nat}

/-- The `t`th full bucket of the scan: its address, from the mask's lowest bit. -/
theorem bucket_at (I : Scan m0 a t g B st) (hB : B ≠ 0) :
    BinOp.apply .sub .W64 (st.data.regs.get64 .r13)
        (BinOp.apply .shl .W32 (UnOp.apply .ctz .W32 (st.data.regs.get64 .r15)) (BitVec.ofNat 64 5)) =
      bk m0 a t + BitVec.ofNat 64 32 := by
  have ht := I.grp.tlt
  obtain ⟨hge, hlt, hb, hlow⟩ := I.grp.hit hB
  have hx : (st.data.regs.get64 .r15).toNat % 2 ^ 16 ≠ 0 := by rw [I.r15]; exact hB
  obtain ⟨hcb, hcl, hc16⟩ := ctz32_lo _ hx
  rw [I.r15] at hcb hcl
  have e := lowest_unique hcb hcl hb hlow
  have hsh := ctzShl _ hc16
  rw [e] at hsh
  have hfi : fiAt m0.dmem (ctl m0 a) (msk m0 a) t = (fi m0.dmem (ctl m0 a) (msk m0 a))[t] := by
    unfold fiAt; rw [List.getD_eq_getElem _ _ ht]
  rw [show BinOp.apply .shl .W32 _ _ = BitVec.ofNat 64 (32 * ((fi m0.dmem (ctl m0 a) (msk m0 a))[t] - 16 * g))
    from BitVec.eq_of_toNat_eq (by
      rw [hsh, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [I.r13, bk_end _ _ _ hge, bk, hfi]
  rfl

/-! ## `b10`, `b11`: the bucket -/

omit [Host] in
theorem b10_split : b10.take 5 ≠ [] ∧ b10.drop 5 ≠ [] ∧ 5 + (b10.drop 5).length = b10.length := by
  decide

section
variable (C : Cx k rt S Sf σ a m0 mp)
include C

/-- **`b10`, `b11`**: the `t`th full bucket's address, its `Vec`'s buffer and end saved; no `RHint`,
`b20` (`Bk`); else the first `RHint` (`El`, at `b16`). -/
theorem bucket_b10 (T : Tail hF rt S σ (cb m0 a) m0 mp (pre m0 a t) st)
    (I : Scan m0 a t g B st) (hB : B ≠ 0) (h40 : LW m0 st.data.dmem 40 (itm m0 a - t))
    (hpc : st.pc = Host.addrOf (k + b10Offset)) {R : MachineState → Prop}
    (empty : ∀ st', Tail hF rt S σ (cb m0 a) m0 mp (pre m0 a t) st' → Bk m0 a t g B st' →
      vlen m0 a t = 0 → st'.pc = Host.addrOf (k + b20Offset) → Eventually (step1 Host.exe) R st')
    (first : ∀ st', Tail hF rt S σ (cb m0 a) m0 mp (pre m0 a t) st' → El m0 a t g B 0 st' →
      st'.pc = Host.addrOf (k + b16Offset) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have ht : t < itm m0 a := by have := I.grp.tlt; rwa [C.fi_len] at this
  have hd : pre m0 a t <+: pre m0 a (itm m0 a) := pre_le (by omega)
  obtain ⟨hs1, hs2, hs3⟩ := b10_split
  -- `b10.take 5`: the bucket's end in RCX.
  refine C.run T (infix_take b10_in_code 5) hs1 (q10a_exit ▸ q10a.run) (fun _ h ↦ by cases h)
    (wf0 (ret := 0) (C.frmOk T)) (m_n T.rsp 0) (by rw [q10a_mem]; simp) ⟨q10a_regs.1, rfl⟩ hpc
    fun st1 T1 hm1 hfw1 hpc1 ↦ ?_
  obtain ⟨-, hrcx1, hk1⟩ := q10a_regs
  have hw1 : ∀ off, off + 8 ≤ hF.P + 16 → wordOf st1.data.dmem (fb m0 + BitVec.ofNat 64 off) 8 =
      wordOf st.data.dmem (fb m0 + BitVec.ofNat 64 off) 8 := fun off hle ↦ hfw1 off hle (by rw [q10a_mem]; simp)
  have hr1 : ∀ r ∈ [Reg64.r15, .r13, .rbx, .rbp], st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ hm1.regs r _ (hk1 r (reg_sub (by decide) hr))
  have I1 : Scan m0 a t g B st1 := I.keep (fun r hr ↦ hr1 r (reg_sub (by decide) hr)) fun off hoff ↦
    hw1 off (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; rcases hoff with rfl | rfl <;> decide)
  have ercx : st1.data.regs.get64 .rcx = bk m0 a t + BitVec.ofNat 64 32 := by
    rw [hm1.regs _ _ hrcx1]
    exact bucket_at I hB
  simp only [PcOk] at hpc1
  rw [List.length_take_of_le (by omega), Nat.add_assoc] at hpc1
  -- `b10.drop 5`: the buffer and the end saved, the length tested.
  have hwf2 := wf1 (ret := 0) (a := (bk m0 a t, 32)) (C.frmOk T1) (C.bkArea T1 hd ht)
  refine C.run T1 (infix_drop b10_in_code 5) hs2 (q10b_exit ▸ q10b.run) (fun _ h ↦ by cases h) hwf2
    (m_bk T1.rsp 0 ercx) (by rw [q10b_mem]; decide) ⟨q10b_regs.1, rfl⟩ hpc1 fun st2 T2 hm2 hfw2 hpc2 ↦ ?_
  obtain ⟨-, hr12, hk2⟩ := q10b_regs
  have hw2 : ∀ off ∈ [8, 24, 40], wordOf st2.data.dmem (fb m0 + BitVec.ofNat 64 off) 8 =
      wordOf st1.data.dmem (fb m0 + BitVec.ofNat 64 off) 8 := fun off hoff ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
    rcases hoff with rfl | rfl | rfl <;> exact hfw2 _ (by decide) (by rw [q10b_mem]; decide)
  have hr2 : ∀ r ∈ [Reg64.r15, .r13, .rbx, .rbp], st2.data.regs.get64 r = st1.data.regs.get64 r :=
    fun r hr ↦ hm2.regs r _ (hk2 r (reg_sub (by decide) hr))
  have hbw : ∀ off, off + 8 ≤ 32 → wordOf st1.data.dmem (bk m0 a t + BitVec.ofNat 64 off) 8 =
      wordOf m0.dmem (bk m0 a t + BitVec.ofNat 64 off) 8 := fun off ho ↦ C.bk_word T1 hd ht ho (by decide)
  have hl : ∀ {off : Nat}, off + 8 ≤ 32 → (E m0 st1.data [(bk m0 a t, 32)]).load 1 off 8 =
      BitVec.ofNat 64 (wordOf m0.dmem (bk m0 a t + BitVec.ofNat 64 off) 8) := fun ho ↦ by
    rw [load_rest (r := 0) rfl, hbw _ ho]
  have K : Bk m0 a t g B st2 := {
    scan := I1.keep (fun r hr ↦ hr2 r (reg_sub (by decide) hr)) fun off hoff ↦ hw2 off (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff ⊢; omega)
    hB := hB
    ht := ht
    l16 := by
      unfold LW
      rw [loc_written hm2 rfl (by decide) (v := .load 1 16 8) (by rw [q10b_mem]; decide)]
      show ((E m0 st1.data [(bk m0 a t, 32)]).load 1 16 8).toNat = _
      rw [hl (by decide), toNat_ofNat_word]
      rfl
    l32 := by
      unfold LW
      rw [loc_written hm2 rfl (by decide) (v := .ptr 1 32) (by rw [q10b_mem]; decide)]
      rfl
    l40 := (hw2 40 (by simp)).trans ((hw1 40 (by decide)).trans h40) }
  have hlen : (E m0 st1.data [(bk m0 a t, 32)]).load 1 24 8 = BitVec.ofNat 64 (vlen m0 a t) := by
    rw [hl (by decide)]; rfl
  have hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 24 8) (.load 1 24 8)) (.lit 0)).eval
      (E m0 st1.data [(bk m0 a t, 32)]) = decide (vlen m0 a t = 0) := by
    simp only [SBool.eval, Sym.eval]
    rw [hlen, and_self_eq0, toNat_field]
  simp only [PcOk, hc] at hpc2
  by_cases hv : vlen m0 a t = 0
  · simp only [hv, decide_true, ↓reduceIte, C.lbl label_14_at, label_14_eq] at hpc2
    exact empty st2 T2 K hv hpc2
  · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc2
    rw [Nat.add_assoc, Nat.add_assoc, hs3, b10_next] at hpc2
    -- `b11`: the first `RHint`.
    refine C.run T2 b11_in_code (List.cons_ne_nil _ _) (q11_exit ▸ q11.run) (fun _ h ↦ by cases h)
      (wf0 (ret := 0) (C.frmOk T2)) (m_n T2.rsp 0) (by rw [q11_mem]; simp) ⟨q11_regs.1, rfl⟩ hpc2
      fun st3 T3 hm3 hfw3 hpc3 ↦ ?_
    obtain ⟨-, hr14, hk3⟩ := q11_regs
    have hw3 : ∀ off, off + 8 ≤ hF.P + 16 → wordOf st3.data.dmem (fb m0 + BitVec.ofNat 64 off) 8 =
        wordOf st2.data.dmem (fb m0 + BitVec.ofNat 64 off) 8 := fun off hle ↦ hfw3 off hle (by rw [q11_mem]; simp)
    have hr3 : ∀ r ∈ [Reg64.r15, .r12, .r13, .rbx, .rbp], st3.data.regs.get64 r = st2.data.regs.get64 r :=
      fun r hr ↦ hm3.regs r _ (hk3 r (reg_sub (by decide) hr))
    simp only [PcOk, C.lbl label_9_at, label_9_eq] at hpc3
    refine first st3 T3 {
      toBk := K.keep (fun r hr ↦ hr3 r (reg_sub (by decide) hr)) fun off hoff ↦ hw3 off (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
        rcases hoff with rfl | rfl | rfl | rfl | rfl <;> decide)
      hj := by omega
      r14 := by
        rw [hm3.regs _ _ hr14]
        show BinOp.apply .add .W64 ((E m0 st2.data []).load 0 16 8) (BitVec.ofNat 64 16) = _
        rw [load_frameN K.l16]
        simp only [BinOp.apply, low_W64, ext_W64, elem, Nat.mul_zero, BitVec.add_zero]
      r12 := by
        rw [hr3 _ (by simp), hm2.regs _ _ hr12]
        show ((E m0 st1.data [(bk m0 a t, 32)]).load 1 24 8).toNat = _
        rw [hlen, toNat_field, Nat.sub_zero] } hpc3

end

end

end ProverX64V3Clmul.Shim.Drop.Compiled
