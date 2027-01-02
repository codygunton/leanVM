module

public import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.Kernel
import ProverAsm.Heavy

/-!
# A whole row's fold (x86-64)

`fold1_go`, `fold3_go`: from the place where the rows' addresses are in the registers to the row's end (132), the destination has the folded row, `RowFold.out`, and nothing
else is changed but the code's own places in the frame (`RowFold.Left`). `RowFold.Const` is what the code reads besides the rows: the weights and the field.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.FoldPass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Model.KeccakGkr.Power
open ProverX64V3Clmul.KeccakGkr.ProverSumsClosure12
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
open ProverX64V3Clmul.KeccakGkr.Layer.Pass (wroteS wrote8 wrote8_at)
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off ldW ld ptr0)
open ProverX64V3Clmul.KeccakGkr.Value (Win Win.walk Win.byte)

@[expose] public section

/-- The field at `fp` and the weights at `ep`: weight `b` of the other rows is the entry `b + 1`. -/
structure RowFold.Const (J : RowFold) (fp ep : BitVec 64) (d : DataMem) : Prop where
  bar : WordAt d (fp + BitVec.ofNat 64 88) 8 (J.F.barrett 2)
  md : ∀ k < 3, WordAt d (fp + BitVec.ofNat 64 (48 + 8 * k)) 8 (J.F.modulus k)
  wt : ∀ b < J.N, ∀ m < 3, WordAt d (ep + BitVec.ofNat 64 (24 * b + 24 + 8 * m)) 8 (J.E b m)

/-- The registers that a row's fold changes. -/
def foldRegs : List Reg64 := [.rax, .rdx, .rdi, .r8, .r9]

/-- **After the row's fold.** -/
structure RowFold.Left (J : RowFold) (d d' : MachineData) : Prop where
  regs : ∀ r, r ∉ foldRegs → reg d' r = reg d r
  df : d'.df = d.df
  kept : Kept d.dmem d'.dmem
  same : SameOutside d.dmem d'.dmem J.Wrote
  out : ∀ j < 4800, WordAt d'.dmem (J.D + BitVec.ofNat 64 (8 * j)) 8 (J.out j)

end

public section

section
variable {J : RowFold} {Rd Wr : BitVec 64 → Prop}

/-- The rows' words stay when only the frame changes. -/
theorem Rows.frame {d0 d d' : DataMem} (W : Win Rd Wr d0 (J.regs 0 38400) (List.range' 1 (J.N + 1)))
    (hs : ∀ q, (∀ i < 1472, q ≠ J.B + BitVec.ofNat 64 i) → d'.get? q = d.get? q) (h : J.Rows d) : J.Rows d' := by
  obtain ⟨nB, -, -, aR⟩ := win_apart W
  have key : ∀ a, a = J.lo ∨ (∃ b < J.N, a = J.rw b) → ∀ j < 38400, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j) := fun a ha j hj ↦ by
    obtain ⟨n1, -, a2⟩ := aR a ha
    exact hs _ fun i hi e ↦ not_in a2 n1 nB hj (e ▸ LibcWitness.inRange_ofNat hi (by decide))
  exact ⟨fun j hj ↦ (h.lo j hj).of_agree fun t ht ↦ by rw [add_off]; exact key _ (.inl rfl) _ (by omega),
    fun b hb j hj ↦ (h.rw b hb j hj).of_agree fun t ht ↦ by rw [add_off]; exact key _ (.inr ⟨b, hb, rfl⟩) _ (by omega)⟩

/-- **The loop's effect, after the code before it.** -/
theorem left_of {x0 : BitVec 64} {tmp : List (Nat × Nat)} {m0 s0 d : MachineData} (ht : ∀ z ∈ tmp, 216 ≤ z.1 ∧ z.2 ≤ 1464) (h : KAt J x0 tmp s0 400 d)
    (hr : ∀ r, r ∉ foldRegs → reg s0 r = reg m0 r) (hdf : s0.df = m0.df) (hk : Kept m0.dmem s0.dmem)
    (hs : SameOutside m0.dmem s0.dmem fun q ↦ ∃ i, (56 ≤ i ∧ i < 80 ∨ 216 ≤ i ∧ i < 1464) ∧ q = J.B + BitVec.ofNat 64 i) : J.Left m0 d where
  regs r hr' := (h.regs r fun e ↦ hr' (e ▸ by simp [foldRegs])).trans (hr r hr')
  df := h.df.trans hdf
  kept q hq := h.kept q (hk q hq)
  same q hq := (h.same q fun hw ↦ hq (hw.imp_right fun ⟨z, hz, i, h1, h2, e⟩ ↦ ⟨i, .inr (by have := ht z hz; omega), e⟩)).trans (hs q fun hw ↦ hq (.inr hw))
  out j hj := by
    have := h.out (j / 1600) (by omega) (j % 1600) (by omega)
    rwa [Nat.div_add_mod] at this

end

section
variable [Host] {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop} {J : RowFold}

/-- The spread constants' words, from the store of the term `v`. -/
theorem spread {m : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {d' : MachineData} {S : SState} (hm : Match (wenv m ((J.B, 1472) :: rs) ro 0) S d')
    {o n : Nat} (ho : o + 8 ≤ 1472) (hw : wrote8 S 0 o = true) (hv : ((wroteS S 0 o).eval (wenv m ((J.B, 1472) :: rs) ro 0)).toNat = n) :
    WordAt d'.dmem (J.B + BitVec.ofNat 64 o) 8 n :=
  LibcWitness.wordAt_of_write hm (r := 0) (b := J.B) (sz := 1472) rfl ho (wrote8_at hw)
    (by rw [hv]; exact Nat.mod_eq_of_lt (by rw [← hv]; exact BitVec.isLt _))

/-- What the code before a loop changes. -/
theorem pre_same {m : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {d' : MachineData} {S : SState} (hwf : (wenv m ((J.B, 1472) :: rs) ro 0).WFRo)
    (hm : Match (wenv m ((J.B, 1472) :: rs) ro 0) S d') (hw : writesWithin S [(0, 56, 80), (0, 216, 1464)] = true) :
    SameOutside m.dmem d'.dmem fun q ↦ ∃ i, (56 ≤ i ∧ i < 80 ∨ 216 ≤ i ∧ i < 1464) ∧ q = J.B + BitVec.ofNat 64 i := fun q hq ↦
  Win.byte hwf hm hw fun p hp b n hg i h1 h2 e ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> cases hg
    · exact hq ⟨i, .inl ⟨h1, h2⟩, e⟩
    · exact hq ⟨i, .inr ⟨h1, h2⟩, e⟩

/-- RSP is 8 modulo 16 at the frame's base, so the copy of a weight to the stack is aligned. -/
theorem frAl {m : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} (h : J.B.toNat % 16 = 8) :
    ((alignFactAt 0 56 16).1.eval (wenv m ((J.B, 1472) :: rs) ro 0)).toNat < (alignFactAt 0 56 16).2 := by
  have hb : (wenv m ((J.B, 1472) :: rs) ro 0).base 0 = J.B := rfl
  simp only [alignFactAt, Sym.eval, BinOp.apply, hb]
  simp only [ext, low, Width.bits, BitVec.setWidth_eq, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofInt]
  norm_num
  rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **The fold of a row with one other row.** -/
theorem fold1_go (hp : Placed code k) (hl : Lift tr Rd Wr) (hN : J.N = 1) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 275))
    (W : Win Rd Wr st.data.dmem (J.regs 0 38400) (List.range' 1 (J.N + 1))) {vp ep fp : BitVec 64}
    (W1 : Win Rd Wr st.data.dmem [(J.B, 1472), (vp + 8#64, 8), (ep, 48), (fp, 96)] [1, 2, 3]) (hs : Start J st.data) (hal : J.B.toNat % 16 = 8)
    (h14 : reg st.data .r14 = fp) (hax : reg st.data .rax + reg st.data .rdi * 8#64 = J.rw 0) (hC : J.Const fp ep st.data.dmem)
    (hv : WordAt st.data.dmem (J.B + BitVec.ofNat 64 144) 8 vp.toNat) (he : WordAt st.data.dmem (vp + 8#64) 8 ep.toNat) :
    Eventually tr (fun s ↦ s.pc = Host.addrOf (k + 132) ∧ J.Left st.data s.data) st := by
  let E := wenv st.data [(J.B, 1472), (vp + 8#64, 8), (ep, 48), (fp, 96)] [1, 2, 3] 0
  have e1 : (Sym.load 0 144 8).eval E = vp + 8#64 + BitVec.ofInt 64 (-8) := by
    rw [show (Sym.load 0 144 8).eval E = vp from ldW (b := J.B) rfl hv, BitVec.add_assoc]
    exact (BitVec.add_zero _).symm
  have e2 : (Sym.load 1 0 8).eval E = ep + BitVec.ofInt 64 0 :=
    (ldW (env := E) (b := vp + 8#64) rfl (by rwa [show vp + 8#64 + BitVec.ofNat 64 0 = vp + 8#64 from BitVec.add_zero _])).trans (ptr0 _).symm
  have hm : Match E pre1S st.data := match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hs.rsp, h14.trans (ptr0 _).symm, trivial⟩ trivial ⟨frAl hal, trivial⟩ ⟨e1, e2, trivial⟩
  have hF : ConstsOk E J.F (barS 3) (modS 3) := ⟨(load_nat (b := fp) rfl hC.bar).symm, fun k hk ↦ (load_nat (b := fp) rfl (hC.md k hk)).symm⟩
  have hE : ∀ m < 3, ((eqS 2 0 m).eval E).toNat = J.E 0 m := fun m hm ↦ load_nat (b := ep) rfl (hC.wt 0 (by omega) m hm)
  refine Win.walk hl hp pre1 (ret := 0) W1 hpc hm ⟨trivial, trivial⟩ ⟨fun s ⟨h1, _, h3⟩ ↦ ?_, trivial⟩
  have same := pre_same W1.wf h1 pre1_writes
  have hk : Kept st.data.dmem s.data.dmem := h1.kept_ro W1.wf
  have rg : ∀ r, r ∉ foldRegs → reg s.data r = reg st.data r := fun r hr ↦ by
    by_cases h4 : r = .rsp
    · subst h4; exact (h1.regs .rsp _ pre1_regs.2.1).trans hs.rsp.symm
    by_cases h5 : r = .r14
    · subst h5; exact (h1.regs .r14 _ pre1_regs.2.2.1).trans ((ptr0 _).trans h14.symm)
    have h : ∀ r', r' ∈ foldRegs → r ≠ r' := fun r' h e ↦ hr (e ▸ h)
    exact h1.regs r _ (pre1_regs.1 r h4 h5 (h _ (by simp [foldRegs])) (h _ (by simp [foldRegs])) (h _ (by simp [foldRegs])) (h _ (by simp [foldRegs])))
  have hR : J.Rows s.data.dmem := Rows.frame W (fun q hq ↦ same q fun ⟨i, hi, e⟩ ↦ hq i (by omega) e) hs.rows
  have so : ∀ k < 3, ∀ m < 3, (split1.getD k []).getD m 0 + 32 ≤ 1472 := by decide
  have mo : ∀ k < 2, modO1.getD k 0 + 32 ≤ 1472 := by decide
  have C : CAt J 568 modO1 (fun _ ↦ split1) s.data.dmem :=
    { bar := fun c hc ↦ spread h1 (by omega) (const1_writes.1 c hc) (by rw [(const1_sym c hc).1]; exact hF.b2.symm)
      md := fun k hk c hc ↦ spread h1 (by have := mo k hk; omega) (const1_writes.2 k hk c hc)
        (by rw [(const1_sym c hc).2 k hk]; exact (hF.md k (Nat.lt_succ_of_lt hk)).symm)
      sp := fun b hb k hk m hm c hc ↦ by
        obtain rfl : b = 0 := by omega
        exact spread h1 (by have := so k hk m hm; omega) (split1_writes k hk m hm c hc)
          ((congrArg BitVec.toNat (XorForm.eval_eq_of_check E (split1_sym k hk m hm c hc))).trans (splitS_toNat hF hE hk hm)) }
  have h12 : ∀ c < 4, (lane64 (s.data.zmms.get512 .mm12) c).toNat = J.F.modulus 2 := fun c hc ↦ by
    have e := h1.vregs .mm12 _ mm12_kept.2 c (by show 64 * c < 512; omega)
    rw [e, hF.md 2 (by decide)]
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> rfl
  have hS : Start J s.data := ⟨(rg .rsp (by simp [foldRegs])).trans hs.rsp, (rg .rbx (by simp [foldRegs])).trans hs.rbx, (rg .r11 (by simp [foldRegs])).trans hs.r11, hR⟩
  have hax' : reg s.data .rax = J.rw 0 := (h1.regs .rax _ pre1_regs.2.2.2.1).trans hax
  have K0 : KAt J 0 [] s.data 0 s.data := ⟨fun _ _ ↦ rfl, h1.regs .rdx _ pre1_regs.2.2.2.2, rfl, fun _ h ↦ h, fun _ _ ↦ rfl,
    fun _ _ e he ↦ absurd he (by omega)⟩
  refine (iterate (fun i hi st' h' ↦ loop1_step hp hl hN (win_kept W hk) hS hax' C i hi st' h') ⟨K0, h3, h12⟩ 400 (Nat.le_refl _)).monoR fun s' ⟨hK, hpc', _⟩ ↦
    ⟨hpc', left_of (fun _ h ↦ absurd h List.not_mem_nil) hK rg h1.df hk same⟩

/-- **The fold of a row with three other rows.** -/
theorem fold3_go (hp : Placed code k) (hl : Lift tr Rd Wr) (hN : J.N = 3) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 482))
    (W : Win Rd Wr st.data.dmem (J.regs 0 38400) (List.range' 1 (J.N + 1))) {ep fp : BitVec 64}
    (W1 : Win Rd Wr st.data.dmem [(J.B, 1472), (ep, 96), (fp, 96)] [1, 2]) (hs : Start J st.data) (hal : J.B.toNat % 16 = 8)
    (h14 : reg st.data .r14 = fp) (h12 : reg st.data .r12 = ep) (h8 : reg st.data .r8 = J.rw 0) (h10 : reg st.data .r10 = J.rw 1) (hax : reg st.data .rax = J.rw 2)
    (hC : J.Const fp ep st.data.dmem) : Eventually tr (fun s ↦ s.pc = Host.addrOf (k + 132) ∧ J.Left st.data s.data) st := by
  let E := wenv st.data [(J.B, 1472), (ep, 96), (fp, 96)] [1, 2] 0
  have hm : Match E pre3S st.data := match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨hs.rsp, h14.trans (ptr0 _).symm, h12.trans (ptr0 _).symm, trivial⟩ trivial
    ⟨frAl hal, trivial⟩ trivial
  have hF : ConstsOk E J.F (barS 2) (modS 2) := ⟨(load_nat (b := fp) rfl hC.bar).symm, fun k hk ↦ (load_nat (b := fp) rfl (hC.md k hk)).symm⟩
  have hE : ∀ b < 3, ∀ m < 3, ((eqS 1 b m).eval E).toNat = J.E b m := fun b hb m hm ↦ load_nat (b := ep) rfl (hC.wt b (by omega) m hm)
  refine Win.walk hl hp pre3 (ret := 0) W1 hpc hm ⟨trivial, trivial⟩ ⟨fun s ⟨h1, _, h3⟩ ↦ ?_, trivial⟩
  have same := pre_same W1.wf h1 pre3_writes
  have hk : Kept st.data.dmem s.data.dmem := h1.kept_ro W1.wf
  have rg' : ∀ r, r ∉ [Reg64.rdx, .rdi, .r9] → reg s.data r = reg st.data r := fun r hr ↦ by
    by_cases h4 : r = .rsp
    · subst h4; exact (h1.regs .rsp _ pre3_regs.2.1).trans hs.rsp.symm
    by_cases h5 : r = .r14
    · subst h5; exact (h1.regs .r14 _ pre3_regs.2.2.1).trans ((ptr0 _).trans h14.symm)
    by_cases h6 : r = .r12
    · subst h6; exact (h1.regs .r12 _ pre3_regs.2.2.2.1).trans ((ptr0 _).trans h12.symm)
    have h : ∀ r', r' ∈ [Reg64.rdx, .rdi, .r9] → r ≠ r' := fun r' h e ↦ hr (e ▸ h)
    exact h1.regs r _ (pre3_regs.1 r h4 h5 h6 (h _ (by simp)) (h _ (by simp)) (h _ (by simp)))
  have rg : ∀ r, r ∉ foldRegs → reg s.data r = reg st.data r := fun r hr ↦ rg' r fun h ↦ hr (by revert h; cases r <;> simp [foldRegs])
  have hR : J.Rows s.data.dmem := Rows.frame W (fun q hq ↦ same q fun ⟨i, hi, e⟩ ↦ hq i (by omega) e) hs.rows
  have so : ∀ b < 3, ∀ k < 3, ∀ m < 3, ((split3.getD b []).getD k []).getD m 0 + 32 ≤ 1472 := by decide
  have mo : ∀ k < 3, modO3.getD k 0 + 32 ≤ 1472 := by decide
  have C : CAt J 440 modO3 (fun b ↦ split3.getD b []) s.data.dmem :=
    { bar := fun c hc ↦ spread h1 (by omega) (const3_writes.1 c hc) (by rw [(const3_sym c hc).1]; exact hF.b2.symm)
      md := fun k hk c hc ↦ spread h1 (by have := mo k hk; omega) (const3_writes.2 k hk c hc) (by rw [(const3_sym c hc).2 k hk]; exact (hF.md k hk).symm)
      sp := fun b hb k hk m hm c hc ↦ by
        have hb : b < 3 := by omega
        exact spread h1 (by have := so b hb k hk m hm; omega) (split3_writes b hb k hk m hm c hc)
          ((congrArg BitVec.toNat (XorForm.eval_eq_of_check E (split3_sym b hb k hk m hm c hc))).trans (splitS_toNat hF (hE b hb) hk hm)) }
  have hS : Start J s.data := ⟨(rg .rsp (by simp [foldRegs])).trans hs.rsp, (rg .rbx (by simp [foldRegs])).trans hs.rbx, (rg .r11 (by simp [foldRegs])).trans hs.r11, hR⟩
  have K0 : KAt J (-12800#64) tmp3 s.data 0 s.data := ⟨fun _ _ ↦ rfl, h1.regs .rdx _ pre3_regs.2.2.2.2, rfl, fun _ h ↦ h, fun _ _ ↦ rfl,
    fun _ _ e he ↦ absurd he (by omega)⟩
  refine (iterate (fun i hi st' h' ↦ loop3_step hp hl hN (win_kept W hk) hS ((rg' .r8 (by simp)).trans h8) ((rg' .r10 (by simp)).trans h10)
    ((rg' .rax (by simp)).trans hax) C i hi st' h') ⟨K0, h3⟩ 400 (Nat.le_refl _)).monoR fun s' ⟨hK, hpc'⟩ ↦ ⟨hpc', left_of (by decide) hK rg h1.df hk same⟩

end

end

end ProverX64V3Clmul.KeccakGkr.Layer.FoldPass
