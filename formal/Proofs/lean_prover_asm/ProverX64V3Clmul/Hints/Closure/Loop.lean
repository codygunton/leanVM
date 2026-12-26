module

public import ProverX64V3Clmul.Hints.Closure.Head
public import ProverX64V3Clmul.Hints.Closure.Probe

/-!
# `TABLE`'s closure: the loop

- `found_step`: `b20`, `b21`: `g^j` found, `note` keeps the table.
- `miss_step`: `b9` (`Index::insert`), `b10`: `g^j` missed, `note` inserts it.
- `iter_step`: one turn, from `LAt j` at `b11` to `LAt (j + 1)` at `b11`, or at `b3` after the
  last exponent (`head_step`, `probe_step`).
- `loop_step`: the turns from `j` to `131072`.
-/

namespace ProverX64V3Clmul.Hints.ClosureProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters
open ProverX64V3Clmul.Execute.HintsGPowClosure02
open ProverAsm.Statement (AtAllocFailure)
open ProverX64V3Clmul.Hints.ExtendProof (add_off inRange_elim apart_of_pred run_blk load_word
  alignAt_eval align_eval)
open ProverX64V3Clmul.Hints (wordAt_of_kword apart_symm)

/-! ## The turn's ends -/

public section

variable [Host] {k : Nat} {c : CCall}

/-- Where the turn after `j` goes: the loop's head, or `b3` after the last exponent. -/
abbrev nextOff (j : Nat) : Nat := if j + 1 = 131072 then b3Offset else b11Offset

/-- **`g^j` found**, at `b20`: `note` keeps the table; `b20`, then `b21` after the last. -/
theorem found_step (hp : Placed code k) (hdk : DfKept) (C : CCtx c) {j : Nat} (hj : j < 131072)
    {σ : RtState} {h : GPowHdr} {d0 : MachineData} (cr : CCarry c σ (h.blocks (tAt j)) d0)
    (hg : GPowAt d0.dmem c.loc h (tAt j)) (h27 : WordAt d0.dmem (c.base + BitVec.ofNat 64 8) 8 27)
    (hsl : WordAt d0.dmem c.slot 8 0) {y : BitVec 64} (hy : FindProof.kOf y = (tAt j).pow j)
    {st : MachineState} (Q : QAt k c j b20Offset d0 y st)
    (hf : ((tAt j).index.find (FindProof.kOf y)).isSome) :
    Eventually (step1 Host.exe) (fun st' ↦ AtAllocFailure st' ∨ LAt k c (j + 1) (nextOff j) st') st := by
  have hcov : (tAt j).covers j = true :=
    covers_of (tAt_inv j (by omega)).2 (show j ≤ 131071 by omega)
  have he : tAt (j + 1) = tAt j := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hf
    rw [tAt_succ, note_eq hcov, ← hy, hv]
    rfl
  have cr0 := cr.congr C Q.mem
  refine run_fr hdk C cr0 (b20_in_code.trans hp.1 (List.cons_ne_nil _ _)) q20.run
    (fun _ h ↦ by rw [q20_exit] at h; cases h) Q.pc Q.rsp q20_mem fun st1 hpc1 hr1 hd1 hdf1 ↦ ?_
  obtain ⟨hrdx1, hk1⟩ := q20_regs
  have k1 : ∀ r, r ≠ .rdx → reg st1.data r = reg st.data r := fun r hr' ↦
    keep_frS hk1 Q.rsp hr1 (mem_erase_all hr')
  have edx1 : reg st1.data .rdx = BitVec.ofNat 64 (j + 1) := (hr1 _ _ hrdx1).trans Q.r15
  have hd10 : st1.data.dmem = d0.dmem := hd1.trans Q.mem
  have er1 : rspOf st1.data = c.base + 8#64 := (k1 .rsp (by decide)).trans Q.rsp
  have mkL : ∀ (st' : MachineState) o, st'.pc = Host.addrOf (k + o) →
      rspOf st'.data = c.base + 8#64 → st'.data.df = false → (∀ r, reg st'.data r = reg st1.data r) →
      st'.data.dmem = d0.dmem → LAt k c (j + 1) o st' := fun st' o hpc hr hdf hk hd ↦
    ⟨hpc, hr, hdf, Q.regs.keep fun r hr' ↦ (hk r).trans (k1 r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl | rfl | rfl <;> decide)),
      (hk .rdx).trans edx1, by rw [hd]; exact h27, by rw [hd]; exact hsl, σ, h,
      by rw [he]; exact cr.congr C hd, by rw [he, hd]; exact hg⟩
  rw [q20_exit] at hpc1
  by_cases hlast : j + 1 = 131072
  · have hc : (SBool.not (.cmp .eq .W64 (.reg .r15) (.lit 131072))).eval (frEnv c st.data 0) =
        false := by
      show (!(CmpOp.apply .eq .W64 (reg st.data .r15) (BitVec.ofNat 64 131072))) = false
      rw [Q.r15, eq_ofNat (by omega) (by decide)]
      simp [hlast]
    simp only [PcOk, hc, Bool.false_eq_true, ↓reduceIte] at hpc1
    -- `b21`: on to `b3`.
    refine run_fr hdk C (cr0.congr C hd1) (b21_in_code.trans hp.1 (List.cons_ne_nil _ _)) q21.run
      (fun _ h ↦ by rw [q21_exit] at h; cases h) (by rw [hpc1, Nat.add_assoc, b20_next]) er1
      q21_mem fun st2 hpc2 hr2 hd2 hdf2 ↦ ?_
    rw [q21_exit] at hpc2
    simp only [PcOk] at hpc2
    rw [hp.label label_24_at, label_24_eq] at hpc2
    have k2 : ∀ r, reg st2.data r = reg st1.data r := fun r ↦
      keep_frS q21_regs er1 hr2 (mem_allRegs r)
    exact .done _ (.inr (mkL st2 _ (by rw [hpc2]; simp [nextOff, hlast]) ((k2 .rsp).trans er1)
      (hdf2.trans (hdf1.trans Q.df)) k2 (hd2.trans hd10)))
  · have hc : (SBool.not (.cmp .eq .W64 (.reg .r15) (.lit 131072))).eval (frEnv c st.data 0) =
        true := by
      show (!(CmpOp.apply .eq .W64 (reg st.data .r15) (BitVec.ofNat 64 131072))) = true
      rw [Q.r15, eq_ofNat (by omega) (by decide)]
      simp [hlast]
    simp only [PcOk, hc, ↓reduceIte] at hpc1
    rw [hp.label label_3_at, label_3_eq] at hpc1
    exact .done _ (.inr (mkL st1 _ (by rw [hpc1]; simp [nextOff, hlast]) er1 (hdf1.trans Q.df)
      (fun _ ↦ rfl) hd10))

/-- **`g^j` missed**, at `b9`: `Index::insert(&index, g^j, j)`, so the table is `tAt (j + 1)`;
`b10`. -/
theorem miss_step (hp : Placed code k) (hdk : DfKept) (C : CCtx c)
    (hins : InsertAllocSpec c.rt (c.U + 1232)) {j : Nat} (hj : j < 131072) {σ : RtState} {h : GPowHdr}
    {d0 : MachineData} (cr : CCarry c σ (h.blocks (tAt j)) d0) (hg : GPowAt d0.dmem c.loc h (tAt j))
    (h27 : WordAt d0.dmem (c.base + BitVec.ofNat 64 8) 8 27) (hsl : WordAt d0.dmem c.slot 8 0)
    {y : BitVec 64} (hy : FindProof.kOf y = (tAt j).pow j) {st : MachineState}
    (Q : QAt k c j b9Offset d0 y st) (hf : (tAt j).index.find (FindProof.kOf y) = none) :
    Eventually (step1 Host.exe) (fun st' ↦ AtAllocFailure st' ∨ LAt k c (j + 1) (nextOff j) st') st := by
  obtain ⟨hinv, hcovU⟩ := tAt_inv j (by omega)
  have hcov := covers_of hcovU (show j ≤ 131071 by omega)
  have hT := C.T; have htop := C.top; have hb := C.base_toNat; have := c.N_eq
  have he : tAt (j + 1) = withIndex (tAt j) ((tAt j).index.insert (FindProof.kOf y) j) := by
    rw [tAt_succ, note_eq hcov, ← hy, hf]
    rfl
  have hy0 : FindProof.kOf y ≠ 0 := by rw [hy, hinv.pow_eq hcov]; exact ProverAsm.Model.Hints.gpow_ne_zero j
  have cr0 := cr.congr C Q.mem
  have hg0 : GPowAt st.data.dmem c.loc h (tAt j) := by rw [Q.mem]; exact hg
  -- `b9`: the call.
  let ret9 := (Host.addrOf (k + b9Offset + b9.length)).toBitVec
  have hwf9 := frEnv_wf C cr0 ret9
  refine run_blk hdk (b9_in_code.trans hp.1 (List.cons_ne_nil _ _)) q9.run hwf9 (fun _ _ ↦ rfl)
    Q.pc (frEnv_match Q.rsp ret9) fun st1 hm1 hpc1 hdf1 ↦ ?_
  rw [q9_exit] at hpc1
  obtain ⟨hrsp1, hrdi1, hk1⟩ := q9_regs
  obtain ⟨cr1, ag1⟩ := blk_step C cr0 hm1 hwf9 rfl rfl (hi := 8) (by decide) fun w hw ↦ by
    rw [q9_mem, List.mem_singleton] at hw; subst hw; exact ⟨rfl, by decide⟩
  have e1 : ∀ r ∈ [Reg64.rbx, .rdx, .rsi, .rbp, .r12, .r13, .r14, .r15],
      reg st1.data r = reg st.data r := fun r hr' ↦ hm1.regs _ _ (hk1 r hr')
  have ersp1 : rspOf st1.data = c.base :=
    (hm1.regs _ _ hrsp1).trans ((ptr_eval (rs := []) 0).trans (LogMissProof.add_zero' _))
  have erdi1 : reg st1.data .rdi = c.idx := (hm1.regs _ _ hrdi1).trans Q.regs.r12
  have ersi1 : reg st1.data .rsi = y := (e1 .rsi (by simp)).trans Q.rsi
  have hg1 : GPowAt st1.data.dmem c.loc h (tAt j) := hg0.of_agree fun q hq ↦ ag1 q fun ⟨h1, h2⟩ ↦ by
    rcases hq with hq | hq
    · obtain ⟨i, hi, rfl⟩ := inRange_elim hq
      have hi' : i < 648 := hi
      rw [add_off, (frame_byte C (j := 32 + i) (by omega)).2] at h1 h2
      omega
    · exact cr0.blk_not_stk C hq (by rw [C.stk_iff]; omega)
  have hdx1 : ((reg st1.data .rdx).setWidth 32).toNat = j := by
    rw [e1 .rdx (by simp), Q.rdx, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  refine insert_call C hins cr1 hg1 hinv ersp1 (hdf1.trans Q.df) erdi1 (by rw [ersi1]; exact hy0)
    (by rw [ersi1]; exact hf) hdx1 hpc1 (fun st' hs ↦ .done _ (.inl hs))
    fun st2 σ2 hi hpc2 hrsp2 hdf2 cr2 hg2 hsv2 hkeep2 hkeepG2 ↦ ?_
  rw [ersi1, ← he] at cr2 hg2
  have hsv : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r14, .r15], reg st2.data r = reg st1.data r :=
    fun r hr' ↦ hsv2 r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl <;> rfl)
  -- `b10`.
  refine run_fr hdk C cr2 (b10_in_code.trans hp.1 (List.cons_ne_nil _ _)) q10.run
    (fun _ h ↦ by rw [q10_exit] at h; cases h) (by rw [hpc2, Nat.add_assoc, b9_next]) hrsp2 q10_mem
    fun st3 hpc3 hr3 hd3 hdf3 ↦ ?_
  obtain ⟨hrsp3, hrdx3, hk3⟩ := q10_regs
  have e3 : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st3.data r = reg st2.data r :=
    fun r hr' ↦ hr3 _ _ (hk3 r hr')
  have er15 : reg st2.data .r15 = BitVec.ofNat 64 (j + 1) :=
    (hsv .r15 (by simp)).trans ((e1 .r15 (by simp)).trans Q.r15)
  have edx3 : reg st3.data .rdx = BitVec.ofNat 64 (j + 1) := (hr3 _ _ hrdx3).trans er15
  have er3 : rspOf st3.data = c.base + 8#64 := (hr3 _ _ hrsp3).trans (ptr_eval (rs := []) 8)
  -- What the call and `b9` keep: `27` at the frame's `8`, the slot.
  have hw27 : WordAt st3.data.dmem (c.base + BitVec.ofNat 64 8) 8 27 := by
    rw [hd3]
    refine h27.of_agree fun i hi ↦ ?_
    rw [add_off]
    obtain ⟨hfb, hfn⟩ := frame_byte C (j := 8 + i) (by omega)
    have hidxN : c.idx.toNat = c.base.toNat + 56 := by
      rw [idx_eq]; exact (frame_byte C (j := 56) (by decide)).2
    rw [hkeep2 _ hfb (fun hq ↦ ?_), ag1 _ (fun ⟨_, h2⟩ ↦ by rw [hfn] at h2; omega), Q.mem]
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hidxN]; simp only [indexBytes]; omega), hidxN,
      hfn] at hq
    simp only [indexBytes] at hq
    omega
  have hs0 : WordAt st3.data.dmem c.slot 8 0 := by
    rw [hd3]
    refine hsl.of_agree fun i hi ↦ ?_
    rw [hkeepG2 _ (.inl (inRange_off0 hi)), ag1 _ (fun ⟨h1, h2⟩ ↦
      C.g_not_stk (.inl (inRange_off0 hi)) (by rw [C.stk_iff]; omega)), Q.mem]
  have mkL : ∀ o, st3.pc = Host.addrOf (k + o) → LAt k c (j + 1) o st3 := fun o hpc ↦
    ⟨hpc, er3, hdf3.trans hdf2, Q.regs.keep fun r hr' ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl | rfl | rfl <;>
          exact ((e3 _ (by simp)).trans (hsv _ (by simp))).trans (e1 _ (by simp)),
      edx3, hw27, hs0, σ2, { h with index := hi }, cr2.congr C hd3, by rw [hd3]; exact hg2⟩
  rw [q10_exit] at hpc3
  by_cases hlast : j + 1 = 131072
  · have hc : (SBool.cmp .eq .W64 (.reg .r15) (.lit 131072)).eval (frEnv c st2.data 0) = true := by
      show CmpOp.apply .eq .W64 (reg st2.data .r15) (BitVec.ofNat 64 131072) = true
      rw [er15, eq_ofNat (by omega) (by decide)]
      simp [hlast]
    simp only [PcOk, hc, ↓reduceIte] at hpc3
    rw [hp.label label_24_at, label_24_eq] at hpc3
    exact .done _ (.inr (mkL _ (by rw [hpc3]; simp [nextOff, hlast])))
  · have hc : (SBool.cmp .eq .W64 (.reg .r15) (.lit 131072)).eval (frEnv c st2.data 0) = false := by
      show CmpOp.apply .eq .W64 (reg st2.data .r15) (BitVec.ofNat 64 131072) = false
      rw [er15, eq_ofNat (by omega) (by decide)]
      simp [hlast]
    simp only [PcOk, hc, Bool.false_eq_true, ↓reduceIte] at hpc3
    exact .done _ (.inr (mkL _ (by rw [hpc3, Nat.add_assoc, b10_next]; simp [nextOff, hlast])))

/-- **One turn of the loop**: from `LAt j` at `b11` to `LAt (j + 1)` at `b11`, or at `b3` after the
last exponent, or an allocation failure. -/
theorem iter_step (hp : Placed code k) (hdk : DfKept) (C : CCtx c)
    (hins : InsertAllocSpec c.rt (c.U + 1232)) {j : Nat} (hj : j < 131072) {st : MachineState}
    (H : LAt k c j b11Offset st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtAllocFailure st' ∨ LAt k c (j + 1) (nextOff j) st') st := by
  obtain ⟨hpc, hr, hdf, L, hdx, h27, hsl, σ, h, cr, hg⟩ := H
  have hinv := (tAt_inv j (by omega)).1
  refine head_step hp hdk C hj hpc hr hdf L hdx h27 cr hg
    (fun y st' hy Q hf ↦ miss_step hp hdk C hins hj cr hg h27 hsl hy Q hf)
    fun y st' hy Q hrdi hrcx hr13 ↦ probe_step hp hdk C cr hg hinv Q hrdi hrcx hr13
      (fun st'' Q' hf ↦ miss_step hp hdk C hins hj cr hg h27 hsl hy Q' hf)
      fun st'' Q' hf ↦ found_step hp hdk C hj cr hg h27 hsl hy Q' hf

/-- **The loop**: from `LAt j` at its head to `LAt 131072` at `b3`, or an allocation failure. -/
theorem loop_step (hp : Placed code k) (hdk : DfKept) (C : CCtx c)
    (hins : InsertAllocSpec c.rt (c.U + 1232)) : ∀ n j st, 131072 - j = n → j < 131072 →
    LAt k c j b11Offset st →
    Eventually (step1 Host.exe) (fun st' ↦ AtAllocFailure st' ∨ LAt k c 131072 b3Offset st') st := by
  intro n
  induction n with
  | zero => intro j st hn hj; omega
  | succ n ih =>
    intro j st hn hj H
    refine (iter_step hp hdk C hins hj H).bind fun st' h' ↦ ?_
    rcases h' with h' | h'
    · exact .done _ (.inl h')
    by_cases hlast : j + 1 = 131072
    · simp only [nextOff, hlast, ↓reduceIte] at h'
      exact .done _ (.inr h')
    · simp only [nextOff, hlast, ↓reduceIte] at h'
      exact ih (j + 1) st' (by omega) (by omega) h'

end

end ProverX64V3Clmul.Hints.ClosureProof
