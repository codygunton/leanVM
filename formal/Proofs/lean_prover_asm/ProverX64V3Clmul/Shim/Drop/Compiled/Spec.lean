module

public import ProverX64V3Clmul.Shim.Drop.Compiled.Elem
public import ProverX64V3Clmul.Shim.Drop.Compiled.Repr
import ProverAsm.Heavy

/-!
# `drop_glue::<CompiledProgram>` meets `CompiledDropSpec`

The drop gives the runtime back the program's blocks (`cb`), in order: `prog`'s buffer, each full
bucket's `RHint`s' buffers and its `Vec`'s buffer, the hint map's table.

- `C0.s_b1` (`b1`): `prog`'s buffer freed;
- `Cx.bucket_end` (`b20` to `b22`): a bucket's `Vec`'s buffer freed if its capacity is not zero;
- `Cx.buckets`: the full buckets from the `t`th on, by induction on those left, to `b23`;
- `Cx.tbl_end` (`b23`, `b24`): the table's block freed;
- `C0.s_hints` (`b2` to `b4`): the hint map, from its mask to `b25`;
- `C0.s_end` (`b25`, `b32`, `b34`, `b36`): `fn_ranges` and `src_lines` own no block; the return;
- `comp_spec`: the drop in `Run`'s form (`Pre`, `Post`), the stages chained;
- `compiledDrop_spec`: `ProgramNew.CompiledDropSpec`, from `comp_spec` with the callees' stack `S - 96`
  and `compiled_layout`.
-/

namespace ProverX64V3Clmul.Shim.Drop.Compiled

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverAsm.Model.End ProverX64V3Clmul.Isa.IsaCompiledProgramCompiledProgram
open ProverX64V3Clmul.Shim.Drop.Hints (hF E LW got fb table ups ups_zero grpMsk nlo nlo_lt nlo_grp
  not32_lo grpInv_start grp0 b20_test b21_rdi hF_cover hF_ok words_nil nS_reg m_n m_k m_f)

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {a : BitVec 64}
  {m0 mp : MachineData} {st : MachineState} {t g B : Nat}

/-! ## `prog`'s buffer -/

section
variable (C : C0 k rt S Sf σ a m0 mp)
include C

/-- **`b1`**: `prog`'s buffer freed (its capacity not zero); then `b2`. -/
theorem C0.s_b1 (T : Tail hF rt S σ (cb m0 a) m0 mp [] st) (h13 : st.data.regs.get64 .r13 = a)
    (h0 : fieldOf m0.dmem a 0 ≠ 0) (hpc : st.pc = Host.addrOf (k + b1Offset)) {R : MachineState → Prop}
    (cont : ∀ st', Tail hF rt S σ (cb m0 a) m0 mp (b0s m0 a) st' → st'.data.regs.get64 .r13 = a →
      st'.pc = Host.addrOf (k + b2Offset) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hv : b0s m0 a = [(BitVec.ofNat 64 (fieldOf m0.dmem a 1), 48 * fieldOf m0.dmem a 0)] := by
    simp [b0s, vecBlock, h0]
  have hp : [] ++ (BitVec.ofNat 64 (fieldOf m0.dmem a 1), 48 * fieldOf m0.dmem a 0) :: [] <+: cb m0 a := by
    rw [List.nil_append, ← hv]
    exact List.prefix_append _ _
  have hwf := wf2 (ret := (Host.addrOf (k + b1Offset + b1.length)).toBitVec) (a := (a, 128)) (b := got)
    (C.frmOk T) (C.pArea T) (C.gotArea T) C.p_got
  refine T.call C.V C.P C.hdk C.hSf C.hfree (b1_in_code.trans C.hp.1 (List.cons_ne_nil _ _))
    (q1_exit ▸ q1.run) hwf rfl (m_pg T.rsp _ h13 fun _ hj ↦ C.got_byte T hj) rfl rfl q1_mem q1_regs.1
    q1_keeps q1_regs.2 ?_ hpc hp fun st3 T3 hpc3 hsv _ ↦ ?_
  · show (E m0 st.data [(a, 128), got] _).load 1 8 8 = _
    rw [load_rest (r := 0) rfl, C.pword T (o := 8) (j := 1) rfl (by decide)]
  · rw [List.nil_append, ← hv] at T3
    rw [Nat.add_assoc, b1_next] at hpc3
    exact cont st3 T3 ((hsv .r13 rfl).trans h13) hpc3

/-! ## The end -/

/-- **A field that owns no block**: its test `bt` at `kt` goes on to `kn`, the program in R13. -/
theorem C0.skip {d : List Blk} (T : Tail hF rt S σ (cb m0 a) m0 mp d st) (h13 : st.data.regs.get64 .r13 = a)
    {bt : List Directive} {kt kn : Nat} {St : SState} {c : SBool} {l : Label}
    (hk : bt.IsInfixAt Isa.IsaCompiledProgramCompiledProgram.code kt) (hne : bt ≠ [])
    (hx : exec bt pS = some (St, .cond c l)) (hmem : St.mem = [])
    (hreg : ∀ r ∈ [Reg64.rsp, .r13], St.reg r = pS.reg r)
    (hc : c.eval (E m0 st.data [(a, 128)] 0) = true) (hl : Kraken.label! l = Host.addrOf (k + kn))
    (hpc : st.pc = Host.addrOf (k + kt)) {R : MachineState → Prop}
    (cont : ∀ st', Tail hF rt S σ (cb m0 a) m0 mp d st' → st'.data.regs.get64 .r13 = a →
      st'.pc = Host.addrOf (k + kn) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hm := m_p T.rsp 0 h13
  refine T.test C.hdk (hk.trans C.hp.1 hne) hx (wf1 (ret := 0) (a := (a, 128)) (C.frmOk T) (C.pArea T)) hm rfl
    hmem ⟨hreg .rsp (by simp), by decide⟩ hpc fun st1 T1 hm1 _ hpc1 ↦ ?_
  rw [hc, hl] at hpc1
  exact cont st1 T1 ((reg_kept hm hm1 (hreg .r13 (by simp)) (by decide)).trans h13) hpc1

/-- `cmpq $0` on the program's word `j`, zero. -/
theorem C0.cz_true {d : List Blk} (T : Tail hF rt S σ (cb m0 a) m0 mp d st) {o j : Nat} (ho : o = 8 * j)
    (hj : j < 16) (h0 : fieldOf m0.dmem a j = 0) : (cz o).eval (E m0 st.data [(a, 128)] 0) = true := by
  show CmpOp.apply .eq .W64 ((E m0 st.data [(a, 128)] 0).load 1 o 8) (BitVec.ofNat 64 0) = _
  rw [load_rest (r := 0) rfl, eq0, toNat_ofNat_word, C.pword T ho hj]
  exact decide_eq_true h0

/-- **The end** (`b25`, `b32`, `b34`, `b36`): `fn_ranges`' length and capacity and `src_lines`'
capacity zero, no block left; the return. -/
theorem C0.s_end (T : Tail hF rt S σ (cb m0 a) m0 mp (cb m0 a) st) (h13 : st.data.regs.get64 .r13 = a)
    (h3 : fieldOf m0.dmem a 3 = 0) (h5 : fieldOf m0.dmem a 5 = 0) (h6 : fieldOf m0.dmem a 6 = 0)
    (hpc : st.pc = Host.addrOf (k + b25Offset)) :
    Eventually (step1 Host.exe) (Done hF rt S σ (cb m0 a) m0) st := by
  have hq := q25_34_regs
  have hc5 : (tz 40).eval (E m0 st.data [(a, 128)] 0) = true := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((E m0 st.data [(a, 128)] 0).load 1 40 8)
      ((E m0 st.data [(a, 128)] 0).load 1 40 8)) (BitVec.ofNat 64 0) = _
    rw [load_rest (r := 0) rfl, and_self_eq0, toNat_ofNat_word, C.pword T (o := 40) (j := 5) rfl (by decide)]
    exact decide_eq_true h5
  refine C.skip T h13 b25_in_code (List.cons_ne_nil _ _) (q25_exit ▸ q25.run) q25_34_mem.1
    (fun r hr ↦ (hq r hr).1) hc5 (kn := b32Offset) (by rw [C.lbl label_24_at, label_24_eq]) hpc fun st1 T1 h13a hpc1 ↦ ?_
  refine C.skip T1 h13a b32_in_code (List.cons_ne_nil _ _) (q32_exit ▸ q32.run) q25_34_mem.2.1
    (fun r hr ↦ (hq r hr).2.1) (C.cz_true T1 (o := 24) (j := 3) rfl (by decide) h3)
    (kn := b34Offset) (by rw [C.lbl label_26_at, label_26_eq]) hpc1 fun st2 T2 h13b hpc2 ↦ ?_
  refine C.skip T2 h13b b34_in_code (List.cons_ne_nil _ _) (q34_exit ▸ q34.run) q25_34_mem.2.2
    (fun r hr ↦ (hq r hr).2.2) (C.cz_true T2 (o := 48) (j := 6) rfl (by decide) h6)
    (kn := b36Offset) (by rw [C.lbl label_27_at, label_27_eq]) hpc2 fun st3 T3 _ hpc3 ↦ ?_
  exact ret_done C.V C.P C.hdk T3 (rest := []) (b36_in_code.trans C.hp.1 (List.cons_ne_nil _ _))
    (q36_exit ▸ q36.run) (wf0 (C.frmOk T3)) (m_n T3.rsp 0) q36_mem q36_regs.1 q36_regs.2 hF_cover hpc3

end

/-! ## The hint map -/

section
variable (C : Cx k rt S Sf σ a m0 mp)
include C

/-- A `Bk` after a call of `free`: the callee-saved registers and the locals as before. -/
theorem Cx.bk_call {st3 : MachineState} (K : Bk m0 a t g B st)
    (hsv : ∀ r, calleeSaved r = true → st3.data.regs.get64 r = st.data.regs.get64 r)
    (hloc : ∀ a, Loc hF m0 a → st3.data.dmem.get? a = st.data.dmem.get? a) : Bk m0 a t g B st3 :=
  K.keep (fun r hr ↦ hsv r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> rfl)) fun off hoff ↦ C.loc_word hloc (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; omega) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; omega)

/-- **`b20` to `b22`**: the bucket's `Vec`'s buffer freed if its capacity is not zero; then `b6`. -/
theorem Cx.bucket_end (T : Tail hF rt S σ (cb m0 a) m0 mp
      (pre m0 a t ++ ups (rbk m0 a t) (vlen m0 a t)) st) (K : Bk m0 a t g B st)
    (hpc : st.pc = Host.addrOf (k + b20Offset)) {R : MachineState → Prop}
    (cont : ∀ st', Tail hF rt S σ (cb m0 a) m0 mp (pre m0 a (t + 1)) st' →
      Bk m0 a t g B st' → st'.pc = Host.addrOf (k + b6Offset) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have ht := K.ht
  have hd : pre m0 a t ++ ups (rbk m0 a t) (vlen m0 a t) <+: pre m0 a (itm m0 a) := pfx_el ht le_rfl
  refine C.run T b20_in_code (List.cons_ne_nil _ _) (q20_exit ▸ q20.run) (fun _ h ↦ by cases h)
    (wf1 (ret := 0) (a := (bk m0 a t, 32)) (C.frmOk T) (C.bkArea T hd ht)) (m_k T.rsp 0 K.l32)
    (by rw [q20_mem]; simp) ⟨q20_regs .rsp (by simp), rfl⟩ hpc fun st1 T1 hm1 hfw1 hpc1 ↦ ?_
  have K1 : Bk m0 a t g B st1 := K.keep
    (fun r hr ↦ reg_kept (m_k T.rsp 0 K.l32) hm1 (q20_regs r (reg_sub (by decide) hr))
      (by revert r; decide)) (words_nil q20_mem hfw1)
  have hcap : (SBool.cmp .eq .W64 (.load 1 8 8) (.lit 0)).eval (E m0 st.data [(bk m0 a t, 32)]) =
      decide (vcap m0 a t = 0) := by
    simp only [SBool.eval, Sym.eval]
    rw [load_rest (r := 0) rfl, C.bk_word T hd ht (off := 8) (n := 8) (by decide) (by decide), eq0,
      toNat_ofNat_word]
    rfl
  simp only [PcOk, hcap] at hpc1
  by_cases hc : vcap m0 a t = 0
  · simp only [hc, decide_true, ↓reduceIte, C.lbl label_16_at, label_16_eq] at hpc1
    have hv : vblk m0 a t = [] := by simp [vblk, vecBlock, hc]
    exact cont st1 (by rw [← pfx_vec, hv, List.append_nil]; exact T1) K1 hpc1
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b20_next] at hpc1
    have hv : vblk m0 a t = [(BitVec.ofNat 64 (vptr m0 a t), 40 * vcap m0 a t)] := by
      simp [vblk, vecBlock, hc]
    have hp : pre m0 a t ++ ups (rbk m0 a t) (vlen m0 a t) ++
        (BitVec.ofNat 64 (vptr m0 a t), 40 * vcap m0 a t) :: [] <+: cb m0 a := by
      rw [← hv, pfx_vec]
      exact C.pfx_pre (by omega)
    have hwf := wf1 (ret := (Host.addrOf (k + b21Offset + b21.length)).toBitVec) (a := got)
      (C.frmOk T1) (C.gotArea T1)
    refine T1.call C.V C.P C.hdk C.hSf C.hfree (b := (BitVec.ofNat 64 (vptr m0 a t), 40 * vcap m0 a t))
      (b21_in_code.trans C.hp.1 (List.cons_ne_nil _ _))
      (q21_exit ▸ q21.run) hwf rfl (m_f T1.rsp _ fun _ hi ↦ C.got_byte T1 hi) rfl rfl q21_mem
      q21_regs.1 q21_keeps q21_regs.2 (load_frameN K1.l16) hpc1 hp fun st3 T3 hpc3 hsv hloc ↦ ?_
    have K3 := C.bk_call K1 hsv hloc
    rw [show pre m0 a t ++ ups (rbk m0 a t) (vlen m0 a t) ++
      [(BitVec.ofNat 64 (vptr m0 a t), 40 * vcap m0 a t)] = pre m0 a (t + 1) by rw [← hv, pfx_vec]] at T3
    rw [Nat.add_assoc, b21_next] at hpc3
    -- `b22`: back to `b6`.
    refine C.run T3 b22_in_code (List.cons_ne_nil _ _) (q22_exit ▸ q22.run) (fun _ h ↦ by cases h)
      (wf0 (ret := 0) (C.frmOk T3)) (m_n T3.rsp 0) (by rw [q22_mem]; simp)
      ⟨q22_regs .rsp (by simp), rfl⟩ hpc3 fun st4 T4 hm4 hfw4 hpc4 ↦ ?_
    simp only [PcOk, C.lbl label_16_at, label_16_eq] at hpc4
    exact cont st4 T4 (K3.keep (fun r hr ↦ hm4.regs r _ ((q22_regs r (reg_sub (by decide) hr)).trans
      (nS_reg (reg_ne (by decide) hr)))) (words_nil q22_mem hfw4)) hpc4

/-- **The full buckets from the `t`th on**, from `b7`, by induction on those left: their blocks
given back, at the end (`b23`). -/
theorem Cx.buckets (T : Tail hF rt S σ (cb m0 a) m0 mp (pre m0 a t) st)
    (I : Scan m0 a t g B st) (hrcx : (st.data.regs.get64 .rcx).toNat = itm m0 a - t)
    (hpc : st.pc = Host.addrOf (k + b7Offset)) {R : MachineState → Prop}
    (cont : ∀ st', Tail hF rt S σ (cb m0 a) m0 mp (pre m0 a (itm m0 a)) st' →
      LW m0 st'.data.dmem 8 a.toNat → LW m0 st'.data.dmem 24 (msk m0 a) →
      st'.pc = Host.addrOf (k + b23Offset) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨N, hN⟩ : ∃ N, itm m0 a - t = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing t g B st with
  | _ N ih =>
  have ht : t < itm m0 a := by have := I.grp.tlt; rwa [C.fi_len] at this
  refine scan_to10 C T I (pre_le ht.le) hrcx hpc fun st1 g1 B1 T1 I1 h40 hB1 hpc1 ↦ ?_
  have after : ∀ st2, Tail hF rt S σ (cb m0 a) m0 mp
      (pre m0 a t ++ ups (rbk m0 a t) (vlen m0 a t)) st2 → Bk m0 a t g1 B1 st2 →
      st2.pc = Host.addrOf (k + b20Offset) → Eventually (step1 Host.exe) R st2 :=
    fun st2 T2 K2 hpc2 ↦ C.bucket_end T2 K2 hpc2 fun st3 T3 K3 hpc3 ↦
      scan_b6 C T3 K3.scan K3.hB K3.l40 hpc3 (fun st4 T4 h8 h24 hl hpc4 ↦ by
        rw [hl] at T4; exact cont st4 T4 h8 h24 hpc4)
        fun st4 T4 I4 hrcx4 hpc4 ↦ ih (itm m0 a - (t + 1)) (by omega) T4 I4 hrcx4 hpc4 rfl
  refine bucket_b10 C T1 I1 hB1 h40 hpc1 (fun st2 T2 K2 hv hpc2 ↦ ?_) fun st2 T2 L2 hpc2 ↦ ?_
  · refine after st2 ?_ K2 hpc2
    rw [hv, ups_zero, List.append_nil]
    exact T2
  · refine C.elems (j := 0) ?_ L2 hpc2 after
    rw [ups_zero, List.append_nil]
    exact T2

/-- **The table** (`b23`, `b24`): every bucket's blocks given back, the table's block freed; then
`b25`, the program in R13. -/
theorem Cx.tbl_end (T : Tail hF rt S σ (cb m0 a) m0 mp (pre m0 a (itm m0 a)) st)
    (h8 : LW m0 st.data.dmem 8 a.toNat) (h24 : LW m0 st.data.dmem 24 (msk m0 a))
    (hpc : st.pc = Host.addrOf (k + b23Offset)) {R : MachineState → Prop}
    (cont : ∀ st', Tail hF rt S σ (cb m0 a) m0 mp (cb m0 a) st' → st'.data.regs.get64 .r13 = a →
      st'.pc = Host.addrOf (k + b25Offset) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨ret, hret⟩ : ∃ ret, ret = (Host.addrOf (k + b24Offset + b24.length)).toBitVec := ⟨_, rfl⟩
  have hwf := wf2 (ret := ret) (a := (a, 128)) (b := got) (C.frmOk T) (C.pArea T) (C.gotArea T) C.p_got
  have hm := m_t T.rsp ret h8 fun _ hi ↦ C.got_byte T hi
  obtain ⟨h1, h2⟩ := C.table_nat
  have hpow := (C.tab C.mask).1
  have hmsk : (E m0 st.data [(a, 128), got] ret).load 0 24 8 = BitVec.ofNat 64 (msk m0 a) := load_frameN h24
  have hc : (SBool.cmp .eq .W64 (.bin .add .W64 (.bin .shl .W64 (.load 0 24 8) (.lit 5)) (.load 0 24 8))
      (.lit 18446744073709551567)).eval (E m0 st.data [(a, 128), got] ret) = false := by
    simp only [SBool.eval, Sym.eval]
    rw [hmsk]
    exact b20_test hpow (by
      generalize (2 : Nat) ^ 64 = N at h2 ⊢
      omega)
  refine C.run T b23_in_code (List.cons_ne_nil _ _) (q23_exit ▸ q23.run) (fun _ h ↦ by cases h) hwf hm
    (by rw [q23_mem]; simp) ⟨q23_regs.1, rfl⟩ hpc fun st1 T1 hm1 _ hpc1 ↦ ?_
  simp only [PcOk, hc, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b23_next] at hpc1
  have h13 : st1.data.regs.get64 .r13 = a := by
    rw [hm1.regs _ _ q23_regs.2]
    exact load_frame h8
  have hp : pre m0 a (itm m0 a) ++ table (ctl m0 a) (msk m0 a) :: [] <+: cb m0 a :=
    ⟨[], (List.append_nil _).trans C.all_eq.symm⟩
  refine T1.call C.V C.P C.hdk C.hSf C.hfree (b24_in_code.trans C.hp.1 (List.cons_ne_nil _ _))
    (q24_exit ▸ q24.run) hwf hret hm1 (hm1.dmem_eq hwf q23_mem) rfl q24_mem q24_regs.1 q24_keeps q24_regs.2
    ?_ hpc1 hp fun st3 T3 hpc3 hsv _ ↦ ?_
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (BinOp.apply .sub .W64
      ((E m0 st.data [(a, 128), got] ret).load 1 72 8)
      (BinOp.apply .shl .W64 ((E m0 st.data [(a, 128), got] ret).load 0 24 8) (BitVec.ofNat 64 5))) = _
    rw [hmsk, load_rest (r := 0) rfl, C.hword T (o := 72) (j := 0) rfl (by decide)]
    exact b21_rdi _ _
  · rw [← C.all_eq] at T3
    rw [Nat.add_assoc, b24_next] at hpc3
    exact cont st3 T3 ((hsv .r13 rfl).trans h13) hpc3

/-- **The groups' scan's start** (`b4`): group `0`'s mask, then the full buckets and the table. -/
theorem Cx.s_b4 (hi0 : itm m0 a ≠ 0) (T : Tail hF rt S σ (cb m0 a) m0 mp (b0s m0 a) st)
    (h8 : LW m0 st.data.dmem 8 a.toNat) (h24 : LW m0 st.data.dmem 24 (msk m0 a))
    (hitm : (st.data.regs.get64 .rcx).toNat = itm m0 a) (hpc : st.pc = Host.addrOf (k + b4Offset))
    {R : MachineState → Prop}
    (cont : ∀ st', Tail hF rt S σ (cb m0 a) m0 mp (cb m0 a) st' → st'.data.regs.get64 .r13 = a →
      st'.pc = Host.addrOf (k + b25Offset) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hal := C.grp_al (g := 0) (by omega)
  rw [grp0] at hal
  have hwf := wf2 (ret := 0) (a := (a, 128)) (b := (ctl m0 a, 16)) (C.frmOk T)
    (C.pArea T) (by have := C.grpArea T (List.prefix_append _ _) (g := 0) (by omega); rwa [grp0] at this)
    (by have := C.p_grp (g := 0) (by omega); rwa [grp0] at this)
  have hc : wordOf st.data.dmem (a + BitVec.ofNat 64 72) 8 = (ctl m0 a).toNat := by
    rw [C.hword T (o := 72) (j := 0) rfl (by decide), toNat_field]
  refine C.run T b4_in_code (List.cons_ne_nil _ _) (q4_exit ▸ q4.run) (fun _ h ↦ by cases h) hwf
    (m_g0 T.rsp 0 h8 hc hal.2) (by rw [q4_mem]; simp) ⟨q4_regs.1, rfl⟩ hpc fun st3 T3 hm3 hfw3 hpc3 ↦ ?_
  simp only [PcOk, C.lbl label_5_at, label_5_eq] at hpc3
  obtain ⟨-, hr13, hrbp, hrbx, hrcx, hr15⟩ := q4_regs
  have hw3 : ∀ off, off + 8 ≤ hF.P + 16 → wordOf st3.data.dmem (fb m0 + BitVec.ofNat 64 off) 8 =
      wordOf st.data.dmem (fb m0 + BitVec.ofNat 64 off) 8 := fun off hle ↦ hfw3 off hle (by rw [q4_mem]; simp)
  have hctl : (E m0 st.data [(a, 128), (ctl m0 a, 16)]).load 1 72 8 = ctl m0 a := by
    rw [load_rest (r := 0) rfl, hc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  generalize hx : (grpMsk 2).eval (E m0 st.data [(a, 128), (ctl m0 a, 16)]) = x
  have I : Scan m0 a 0 0 (nlo x) st3 := {
    r15 := by rw [hm3.regs _ _ hr15, ← hx]; exact not32_lo _
    r13 := by
      rw [hm3.regs _ _ hr13]
      show (E m0 st.data [(a, 128), (ctl m0 a, 16)]).load 1 72 8 = _
      rw [hctl, Nat.mul_zero, BitVec.sub_zero]
    rbp := by
      rw [hm3.regs _ _ hrbp]
      show BinOp.apply .add .W64 ((E m0 st.data [(a, 128), (ctl m0 a, 16)]).load 1 72 8) (BitVec.ofNat 64 16) = _
      rw [hctl]
      simp only [BinOp.apply, low_W64, ext_W64, Nat.mul_zero, Nat.zero_add]
    rbx := by rw [hm3.regs _ _ hrbx]; rfl
    l8 := (hw3 8 (by decide)).trans h8
    l24 := (hw3 24 (by decide)).trans h24
    grp := grpInv_start (by rw [C.fi_len]; omega) (nlo_lt x) fun j hj ↦ by
      rw [← hx, nlo_grp 2 hj]
      have := C.grp_byte T (List.prefix_append _ _) (g := 0) (by omega) hj
      rwa [grp0, Nat.mul_zero, Nat.zero_add] at this
    hg := Nat.zero_le _ }
  have hrcx3 : (st3.data.regs.get64 .rcx).toNat = itm m0 a - 0 := by
    rw [hm3.regs _ _ hrcx, Nat.sub_zero]
    exact hitm
  exact C.buckets (t := 0) (by rw [pre_zero]; exact T3) I hrcx3 hpc3 fun st4 T4 h84 h244 hpc4 ↦
    C.tbl_end T4 h84 h244 hpc4 cont

end

section
variable (C : C0 k rt S Sf σ a m0 mp)
include C

/-- `testq` on the hint map's word `j`. -/
theorem C0.tz_hint {d : List Blk} (T : Tail hF rt S σ (cb m0 a) m0 mp d st) {o j : Nat}
    (ho : o = 72 + 8 * j) (hj : j < 4) :
    (tz o).eval (E m0 st.data [(a, 128)] 0) = decide (fieldOf m0.dmem (hA a) j = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((E m0 st.data [(a, 128)] 0).load 1 o 8)
    ((E m0 st.data [(a, 128)] 0).load 1 o 8)) (BitVec.ofNat 64 0) = _
  rw [load_rest (r := 0) rfl, and_self_eq0, toNat_ofNat_word, C.hword T ho hj]

/-- **The hint map** (`b2` to `b24`): its blocks given back; then `b25`, the program in R13. -/
theorem C0.s_hints (T : Tail hF rt S σ (cb m0 a) m0 mp (b0s m0 a) st) (h13 : st.data.regs.get64 .r13 = a)
    (hpc : st.pc = Host.addrOf (k + b2Offset)) {R : MachineState → Prop}
    (cont : ∀ st', Tail hF rt S σ (cb m0 a) m0 mp (cb m0 a) st' → st'.data.regs.get64 .r13 = a →
      st'.pc = Host.addrOf (k + b25Offset) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hm := m_p T.rsp 0 h13
  refine T.test C.hdk (b2_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q2_exit ▸ q2.run)
    (wf1 (ret := 0) (a := (a, 128)) (C.frmOk T) (C.pArea T)) hm rfl q2_mem ⟨q2_regs.1, rfl⟩ hpc
    fun st1 T1 hm1 _ hpc1 ↦ ?_
  have h13a : st1.data.regs.get64 .r13 = a :=
    (reg_kept hm hm1 (q2_regs.2.1.trans (by decide)) (by decide)).trans h13
  rw [C.tz_hint T (o := 80) (j := 1) rfl (by decide)] at hpc1
  by_cases hm0 : msk m0 a = 0
  · -- The empty singleton: no block.
    have hnil : cb m0 a = b0s m0 a := by
      have h0 : hintsBlocks m0.dmem (hA a) = [] := by
        unfold hintsBlocks; simp only [show fieldOf m0.dmem (hA a) 1 = 0 from hm0, ↓reduceIte]
      rw [cb, h0, List.append_nil]
    simp only [hm0, decide_true, ↓reduceIte, C.lbl label_19_at, label_19_eq] at hpc1
    exact cont st1 (by rw [hnil] at T1 ⊢; exact T1) h13a hpc1
  have C' : Cx k rt S Sf σ a m0 mp := ⟨C, hm0⟩
  simp only [hm0, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b2_next] at hpc1
  have hrax : st1.data.regs.get64 .rax = BitVec.ofNat 64 (msk m0 a) := by
    rw [hm1.regs _ _ q2_regs.2.2]
    show (E m0 st.data [(a, 128)] 0).load 1 80 8 = _
    rw [load_rest (r := 0) rfl, C.hword T (o := 80) (j := 1) rfl (by decide)]
  -- `b3`: the mask and the program saved, the items tested.
  refine C.run T1 b3_in_code (List.cons_ne_nil _ _) (q3_exit ▸ q3.run) (fun _ h ↦ by cases h)
    (wf1 (ret := 0) (a := (a, 128)) (C.frmOk T1) (C.pArea T1)) (m_p T1.rsp 0 h13a) q3_written
    ⟨q3_regs.1, rfl⟩ hpc1 fun st2 T2 hm2 _ hpc2 ↦ ?_
  have h8 : LW m0 st2.data.dmem 8 a.toNat := by
    unfold LW
    rw [loc_written hm2 rfl (by decide) q3_find8]
    show (a + BitVec.ofInt 64 0).toNat = a.toNat
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have h24 : LW m0 st2.data.dmem 24 (msk m0 a) := by
    unfold LW
    rw [loc_written hm2 rfl (by decide) q3_find24]
    show (st1.data.regs.get64 .rax).toNat = _
    rw [hrax, toNat_field]
  have hitm : (st2.data.regs.get64 .rcx).toNat = itm m0 a := by
    rw [hm2.regs _ _ q3_regs.2]
    show ((E m0 st1.data [(a, 128)] 0).load 1 96 8).toNat = _
    rw [load_rest (r := 0) rfl, C.hword T1 (o := 96) (j := 3) rfl (by decide), toNat_field]
  simp only [PcOk] at hpc2
  rw [C.tz_hint T1 (o := 96) (j := 3) rfl (by decide)] at hpc2
  by_cases hi0 : itm m0 a = 0
  · -- No item: the table's block alone.
    simp only [hi0, decide_true, ↓reduceIte, C.lbl label_17_at, label_17_eq] at hpc2
    exact C'.tbl_end (by rw [hi0, pre_zero]; exact T2) h8 h24 hpc2 cont
  · simp only [hi0, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b3_next] at hpc2
    exact C'.s_b4 hi0 T2 h8 h24 hitm hpc2 cont

end

/-! ## The contract -/

/-- **`drop_glue::<CompiledProgram>` in `Run`'s form**, using `free`'s contract (`FreeSpec`, its stack
`Sf` within the drop's callees' `S`): the program at RDI, its hint map's table well formed, the jump
table's entries, `fn_ranges` and `src_lines` without a block; its blocks given back. -/
theorem comp_spec (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S)
    (a : BitVec 64) (σ : RtState) :
    Spec (Kraken.label! entryLabel)
      (fun m ↦ Pre hF rt S σ (objs a) (cb m a) m ∧ reg m .rdi = a ∧ HintsTableOk m.dmem (hA a) ∧ JtAt m.dmem ∧
        fieldOf m.dmem a 3 = 0 ∧ fieldOf m.dmem a 5 = 0 ∧ fieldOf m.dmem a 6 = 0)
      (fun m m' ↦ Post hF rt S σ (cb m a) m m' ∧ HoleKept m m') := by
  intro m0 ⟨V, hrdi, htab, hjt, h3, h5, h6⟩
  rw [hp.label entry_at, entry_eq]
  have hst := Left.of_kept (σ := σ) (all := cb m0 a) (m := m0) (dm := (⟨m0, 0⟩ : MachineState).data.dmem) fun _ h ↦ h
  have hwf : (E m0 m0 [(a, 128)] 0).WF :=
    wf1 ⟨V.frm_mapped hst, V.frm_noWrap⟩
      (V.area_obj hst (o := (a, 128)) (by simp [objs]) within_self (Nat.succ_pos 127))
  refine df_then hdk (exec_at (R := fun st ↦ Match (E m0 m0 [(a, 128)] 0) q0.out st.data ∧
      PcOk (E m0 m0 [(a, 128)] 0) q0.exit (Host.addrOf (k + b0Offset + b0.length)) st)
    (b0_in_code.trans hp.1 (List.cons_ne_nil _ _)) q0.run hwf (fun _ h ↦ by rw [q0_exit] at h; cases h) rfl
    (m_e hrdi) fun st h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  have P := V.pushed hwf hm1 q0_find q0_written q0_regs.1
  have C : C0 k rt S Sf σ a m0 st1.data := ⟨V, P, hp, hdk, hfree, hSf, htab, hjt⟩
  have T : Tail hF rt S σ (cb m0 a) m0 st1.data [] st1 :=
    ⟨P.rsp, hdf1.trans V.df, ⟨σ, Frame.refl P.pre, rfl⟩, List.nil_prefix, ProverAsm.Runtime.HoleKept.refl _⟩
  have h13 : st1.data.regs.get64 .r13 = a := by
    rw [hm1.regs _ _ q0_regs.2]
    show a + BitVec.ofInt 64 0 = a
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hc0 : (cz 0).eval (E m0 m0 [(a, 128)] 0) = decide (fieldOf m0.dmem a 0 = 0) := by
    show CmpOp.apply .eq .W64 ((E m0 m0 [(a, 128)] 0).load 1 0 8) (BitVec.ofNat 64 0) = _
    rw [load_rest (r := 0) rfl, eq0, toNat_ofNat_word]
    rfl
  rw [q0_exit] at hpc1
  simp only [PcOk, hc0] at hpc1
  -- From `b2` on.
  have rest : ∀ st', Tail hF rt S σ (cb m0 a) m0 st1.data (b0s m0 a) st' →
      st'.data.regs.get64 .r13 = a → st'.pc = Host.addrOf (k + b2Offset) →
      Eventually (step1 Host.exe) (Done hF rt S σ (cb m0 a) m0) st' :=
    fun st2 T2 h2 hpc2 ↦ C.s_hints T2 h2 hpc2 fun st3 T3 h13' hpc3 ↦ C.s_end T3 h13' h3 h5 h6 hpc3
  by_cases h0 : fieldOf m0.dmem a 0 = 0
  · simp only [h0, decide_true, ↓reduceIte, hp.label label_2_at, label_2_eq] at hpc1
    exact rest st1 (by rw [show b0s m0 a = [] by simp [b0s, vecBlock, h0]]; exact T) h13 hpc1
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b0_next] at hpc1
    exact C.s_b1 T h13 h0 hpc1 rest

omit [Host] in
/-- The blocks left after giving back `ds`, from distinct blocks. -/
theorem mem_eraseAll_nodup {b : Blk} : ∀ {ds l : List Blk}, l.Nodup → b ∈ eraseAll ds l → b ∈ l ∧ b ∉ ds
  | [], _, _, h => ⟨h, by simp⟩
  | x :: ds, l, hn, h => by
    have h' : b ∈ eraseAll ds (l.erase x) := h
    obtain ⟨h1, h2⟩ := mem_eraseAll_nodup (hn.erase x) h'
    obtain ⟨h3, h4⟩ := hn.mem_erase_iff.mp h1
    exact ⟨h4, fun hm ↦ (List.mem_cons.mp hm).elim h3 h2⟩

omit [Host] in
/-- The live blocks, apart and of positive sizes, are distinct. -/
theorem live_distinct {d : DataMem} (h : LiveApart σ d) : σ.live.Nodup := by
  refine List.Pairwise.imp_of_mem (fun {x y} hx _ hap he ↦ ?_) h.2.1
  subst he
  have := (h.2.2 x hx).2.2.2.2.1
  unfold Apart at hap
  omega

/-- **`drop_glue::<CompiledProgram>` meets `CompiledDropSpec`**, using `free`'s contract (`FreeSpec`, its
stack `Sf`, `96` bytes below the drop's `S`: its frame, `88` bytes, and the call's return address). -/
theorem compiledDrop_spec (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hS : Sf + 96 ≤ S) :
    ProgramNew.CompiledDropSpec rt S := by
  intro σ cbs prog hints cbl m hpre
  obtain ⟨hrt, hdf, hlen, hb, hcb, hca, hnd, hlive, hco, hdis, hgcp, ⟨hjt, hjg⟩, htab⟩ := hpre
  obtain ⟨hcbl, h3, h5, h6⟩ := compiled_layout hlen hb hcb hca
  clear hcb hca
  subst hcbl
  obtain ⟨⟨hjnw, hjst⟩, hjm, hjap, hjo, hje⟩ := hjt
  have hS96 : S - 96 + hF.P + 8 = S := by show S - 96 + 88 + 8 = S; omega
  have hself : ∀ {x : BitVec 64} {n i : Nat}, i < n → InRange x n (x + BitVec.ofNat 64 i) := fun hi ↦ by
    unfold InRange
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi
  have hT := hrt.1.1
  have htop := hrt.1.2.1
  have hlo : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := KeccakGkr.toNat_sub_of_le hT
  have hnwp : NoWrap (reg m .rdi) 128 := (hco _ List.mem_cons_self).2.1
  -- The jump table: apart from the program and its blocks, off the drop's stack.
  have hjobj : ∀ o ∈ (reg m .rdi, 128) :: cb m (reg m .rdi), ∀ i < 64, ¬ InRange o.1 o.2 (jtA + BitVec.ofNat 64 i) :=
    fun o ho i hi h ↦ hjap _ ⟨_, List.mem_singleton_self _, hself hi⟩ ⟨o, ho, h⟩
  have hjs : ∀ i < 64, ¬ scratchRet m S (jtA + BitVec.ofNat 64 i) := fun i hi h ↦ by
    have hnw : NoWrap jtA 64 := hjnw
    unfold NoWrap at hnw
    have hap : Apart jtA 64 (rspOf m - BitVec.ofNat 64 S) (S + 8) := hjst
    unfold Apart at hap
    rw [scratchRet_iff hT htop, KeccakGkr.toNat_add_of_lt (by omega)] at h
    rw [hlo] at hap
    omega
  have V : Pre hF rt (S - 96) σ (objs (reg m .rdi)) (cb m (reg m .rdi)) m := by
    refine ⟨hF_ok, by rw [hS96]; exact hrt, hdf, fun o ho ↦ ?_, List.pairwise_pair.mpr ?_, hlive, hnd,
      fun b hbm i hi ↦ ⟨by rw [hS96]; exact ((hco b (List.mem_cons_of_mem _ hbm)).2.2 i hi).2, fun o ho h ↦ ?_⟩⟩
    · simp only [objs, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · obtain ⟨hm, hnw, hs⟩ := hco _ List.mem_cons_self
        exact ⟨hm, hnw, fun i hi ↦ ⟨(hs i hi).1, by rw [hS96]; exact (hs i hi).2⟩, hgcp⟩
      · exact ⟨hjm, hjnw, fun i hi ↦ ⟨hjo i hi, by rw [hS96]; exact hjs i hi⟩, hjg⟩
    · exact apart_symm (apart_of_off hjnw hnwp (Nat.succ_pos 63) (Nat.succ_pos 127) fun i hi ↦
        hjobj _ List.mem_cons_self i hi)
    · simp only [objs, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · have hnb : NoWrap b.1 b.2 := hdis.1 b (List.mem_cons_of_mem _ hbm)
        exact not_inRange_of_apart' hnb hnwp (apart_symm ((List.pairwise_cons.mp hdis.2).1 b hbm)) (hself hi) h
      · have h' : InRange jtA 64 (b.1 + BitVec.ofNat 64 i) := h
        obtain ⟨e, hj⟩ := inRange_eq_add h'
        exact hjobj b (List.mem_cons_of_mem _ hbm) _ hj (by rw [← e]; exact hself hi)
  have h := comp_spec (S := S - 96) hp hdk hfree (by omega) (reg m .rdi) σ m
    ⟨V, rfl, htab, hje, h3, h5, h6⟩
  have hdn := live_distinct hrt.2.2.1
  refine h.mono fun st ⟨h1, h2, ⟨σ', hpost, hlv, hdf'⟩, hhk⟩ ↦ ⟨h1, h2, σ', hdf', ?_, fun b hbm hl ↦ ?_,
    fun b hbl hbn ↦ ?_, fun b hbl ↦ ?_, hhk⟩
  · rw [hS96] at hpost
    exact hpost
  · rw [hlv] at hl
    exact (mem_eraseAll_nodup hdn hl).2 hbm
  · rw [hlv]
    exact mem_eraseAll hbl hbn
  · rw [hlv] at hbl
    exact (mem_eraseAll_nodup hdn hbl).1

end

end ProverX64V3Clmul.Shim.Drop.Compiled

#guard_axioms ProverX64V3Clmul.Shim.Drop.Compiled.compiledDrop_spec
