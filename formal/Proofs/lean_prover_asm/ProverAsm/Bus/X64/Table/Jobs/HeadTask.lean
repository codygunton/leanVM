module

public import ProverAsm.Bus.X64.Table.Jobs.Head

/-!
# The job of `table_sumcheck::fold_and_message`: from a task's head to its first block
-/

namespace ProverAsm.Bus.X64.Table.Fold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.Bus.FoldAndMessageClosure0Closure1 (code)

@[expose] public section

def hdCh : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14]
def hdL : List (Nat × Nat) := [(8, 24), (32, 56), (224, 288)]

end

public section

theorem ev_shr [Kraken.Labels] {env : Env} {s : Sym} {a : Nat} (hs : s.eval env = BitVec.ofNat 64 a) (ha : a < 2 ^ 64) {j : Nat} (hj : j < 64) :
    (Sym.bin .shr .W64 s (.lit j)).eval env = BitVec.ofNat 64 (a / 2 ^ j) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hs, shiftCount_lit .W64 j hj]
  apply BitVec.eq_of_toNat_eq
  have h1 : a / 2 ^ j < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha
  show (BitVec.ofNat 64 a >>> j).toNat = _
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt h1, Nat.shiftRight_eq_div_pow]

theorem nin {ch : List Reg64} {r : Reg64} (h : ch.any (· == r) = false) : r ∉ ch := fun hn ↦ by
  rw [List.any_eq_true.2 ⟨r, hn, by cases r <;> rfl⟩] at h
  cases h

theorem ev_reg [Kraken.Labels] {p : Ph} {bs : List (BitVec 64 × Nat)} {d : MachineData} {r : Reg64} {v : BitVec 64} (h : reg d r = v) : (Sym.reg r).eval (p.env bs d) = v := h

variable [Host] {x : Cx} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {st : MachineState} {h : Hd}

/-- One register set. -/
theorem mv_step (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) {e j : Nat} {r : Reg64} {v : Sym} (hg : goes cp [j] e j [r] [(r, v)] [] [] = true)
    (A : AtF x k e st) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + j)) [r] [] (fun _ ↦ False) st st' → reg st'.data r = v.eval (cp.env [(rspOf x.m0 - 2080#64, 2088)] st.data) → Eventually tr R st') : Eventually tr R st := by
  obtain ⟨hr, s0⟩ := A.ctl (vl := []) (fun _ hm ↦ by cases hm)
  exact PSt.to hlift hpl hr A.good s0 hg (fun _ hm ↦ by cases hm) (by simp [cp]) (by simp [cp]) fun s1 d1 r1 _ ↦ cont s1 d1 (r1 (r, v) (by simp))

/-- **The chunks' blocks are counted.** -/
theorem mins_step (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) (A : AtF x k 262 st) {n w : Nat} (hw : 0 < w) (hn : n ≤ 32) (h64 : n * w < 2 ^ 64) (hw64 : w < 2 ^ 64)
    (hsi : reg st.data .rsi = BitVec.ofNat 64 w) (hcx : reg st.data .rcx = BitVec.ofNat 64 (n * w)) (hdi : reg st.data .rdi = BitVec.ofNat 64 (n * w)) (h8 : reg st.data .r8 = BitVec.ofNat 64 (n * w))
    (h9 : reg st.data .r9 = BitVec.ofNat 64 (n * w)) {R : MachineState → Prop}
    (cont : ∀ st' e, e = 312 ∨ e = 327 → Did x (Host.addrOf (k + e)) [.rax, .rcx, .rdx, .rdi] [] (fun _ ↦ False) st st' → reg st'.data .rax = BitVec.ofNat 64 n →
      reg st'.data .rcx = BitVec.ofNat 64 n → reg st'.data .rdi = BitVec.ofNat 64 n → Eventually tr R st') : Eventually tr R st := by
  have q := quots_ok
  have g := mid_ok
  simp only [Bool.and_eq_true] at q g
  obtain ⟨⟨⟨⟨⟨⟨-, q5⟩, q6⟩, q7⟩, q8⟩, q9⟩, q10⟩ := q
  obtain ⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩ := g
  have tr32 : ∀ (env : Env) (r : Reg64), (Sym.reg r).eval env = BitVec.ofNat 64 n → (Sym.un .trunc .W32 (.reg r)).eval env = BitVec.ofNat 64 n := fun env r he ↦ by
    show UnOp.apply .trunc .W32 ((Sym.reg r).eval env) = _
    rw [he]
    simp only [UnOp.apply, low, ext, Width.bits]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hd : n * w / w = n := Nat.mul_div_cancel _ hw
  have F : ∀ a : BitVec 64, False ∨ False → False := fun _ h ↦ h.elim id id
  -- the rest from each place where the first two counts are known
  have two : ∀ s2 e, e = 278 ∨ e = 293 → Did x (Host.addrOf (k + e)) [.rax, .rcx, .rdx] [] (fun _ ↦ False) st s2 → reg s2.data .rax = BitVec.ofNat 64 n → reg s2.data .rcx = BitVec.ofNat 64 n →
      Eventually tr R s2 := by
    intro s2 e he d2 ha hc
    have A2 := A.next d2 (by simp)
    have hg : goes cp [296] e 296 [.rcx] [(.rcx, .ite (.cmp .ult .W64 (.reg .rax) (.reg .rcx)) (.reg .rax) (.reg .rcx))] [] [] = true := by
      rcases he with rfl | rfl
      exacts [g3, g4]
    refine mv_step hlift hpl hg A2 fun s3 d3 c3 ↦ ?_
    have c3 : reg s3.data .rcx = BitVec.ofNat 64 n := c3.trans ((ev_min (ev_reg ha) (ev_reg hc) (by omega) (by omega)).trans (by rw [Nat.min_self]))
    have d13 := d2.trans d3 F
    have A3 := A2.next d3 (by simp)
    refine quot_step hlift hpl q8 A3 ((d13.regs _ (by simp)).trans h8) ((d13.regs _ (by simp)).trans hsi) h64 hw64 hw fun s4 e4 he4 d4 a4 _ ↦ ?_
    rw [hd] at a4
    have A4 := A3.next d4 (by simp)
    have d14 := d13.trans d4 F
    have c4 : reg s4.data .rcx = BitVec.ofNat 64 n := (d4.regs _ (by simp)).trans c3
    have fin : ∀ s5 i, quotOk i 311 326 .r9 .rsi = true → Did x (Host.addrOf (k + i)) [.rdi] [] (fun _ ↦ False) s4 s5 → reg s5.data .rdi = BitVec.ofNat 64 n → Eventually tr R s5 := by
      intro s5 i hq d5 i5
      have A5 := A4.next d5 (by simp)
      have d15 := d14.trans d5 F
      refine quot_step hlift hpl hq A5 ((d15.regs _ (by simp)).trans h9) ((d15.regs _ (by simp)).trans hsi) h64 hw64 hw fun s6 e6 he6 d6 a6 _ ↦ ?_
      rw [hd] at a6
      exact cont s6 e6 (by omega) ((d15.trans d6 F).mono (by simp) (by simp) fun _ h ↦ h) a6 ((d6.regs _ (by simp)).trans ((d5.regs _ (by simp)).trans c4)) ((d6.regs _ (by simp)).trans i5)
    rcases he4 with rfl | rfl
    · exact mv_step hlift hpl g5 A4 fun s5 d5 i5 ↦ fin s5 304 q9 d5 (i5.trans a4)
    · exact mv_step hlift hpl g6 A4 fun s5 d5 i5 ↦ fin s5 319 q10 d5 (i5.trans (tr32 _ _ a4))
  refine quot_step hlift hpl q5 A hcx hsi h64 hw64 hw fun s1 e1 he1 d1 a1 _ ↦ ?_
  rw [hd] at a1
  have A1 := A.next d1 (by simp)
  have sec : ∀ s2 i, quotOk i 277 292 .rdi .rsi = true → Did x (Host.addrOf (k + i)) [.rcx] [] (fun _ ↦ False) s1 s2 → reg s2.data .rcx = BitVec.ofNat 64 n → Eventually tr R s2 := by
    intro s2 i hq d2 c2
    have A2 := A1.next d2 (by simp)
    have d12 := d1.trans d2 F
    refine quot_step hlift hpl hq A2 ((d12.regs _ (by simp)).trans hdi) ((d12.regs _ (by simp)).trans hsi) h64 hw64 hw fun s3 e3 he3 d3 a3 _ ↦ ?_
    rw [hd] at a3
    exact two s3 e3 (by omega) ((d12.trans d3 F).mono (by simp) (by simp) fun _ h ↦ h) a3 ((d3.regs _ (by simp)).trans c2)
  rcases he1 with rfl | rfl
  · exact mv_step hlift hpl g1 A1 fun s2 d2 c2 ↦ sec s2 270 q6 d2 (c2.trans a1)
  · exact mv_step hlift hpl g2 A1 fun s2 d2 c2 ↦ sec s2 285 q7 d2 (c2.trans (tr32 _ _ a1))

/-- **The head's end.** -/
theorem fin_step (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) (H : HdMem x h) {e : Nat} (he : e = 312 ∨ e = 327) (A : AtF x k e st) {t : Nat} (ht : 32 * t < h.blocks)
    (hb : h.blocks < 2 ^ 63) (hsi : reg st.data .rsi = BitVec.ofNat 64 h.w) (h10 : reg st.data .r10 = h.fcl) (h14 : reg st.data .r14 = BitVec.ofNat 64 t)
    (hax : reg st.data .rax = BitVec.ofNat 64 (h.nb t)) (hcx : reg st.data .rcx = BitVec.ofNat 64 (h.nb t)) (hdi : reg st.data .rdi = BitVec.ofNat 64 (h.nb t))
    (hR : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a) {lo hi : BitVec 64} (fl : FW x st.data 8 lo) (fh : FW x st.data 0 hi) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + 835)) [.rax, .rcx, .rdx, .rdi, .r8, .r9, .r10, .r13, .r14] [(32, 40), (224, 288)] (fun _ ↦ False) st st' → reg st'.data .r8 = 0 → reg st'.data .r9 = h.r →
      reg st'.data .r10 = off lo 544 → reg st'.data .r13 = off hi 544 → FW x st'.data 216 (BitVec.ofNat 64 t) → (∀ o ∈ [24, 224, 232, 240, 248, 256, 264, 272], FW x st'.data o ((h.tk t).v o)) →
      Eventually tr R st') : Eventually tr R st := by
  have hg : finOk e = true := by
    have := fin_ok
    rw [Bool.and_eq_true] at this
    rcases he with rfl | rfl
    exacts [this.1, this.2]
  let bs : List (BitVec 64 × Nat) := [(rspOf x.m0 - 2080#64, 2088), (h.fcl, 48), (h.bA, 8)]
  have hr : Rgs x fp bs := by
    refine ⟨by rw [A.fsz]; rfl, by decide, fun i a n h0 hb hro ↦ ?_, fun i a n h0 hb hro ↦ ?_, fun i a n i' a' n' h0 h0' hne hb hb' hro hro' ↦ ?_⟩
    all_goals have hi : i < 3 := (List.getElem?_eq_some_iff.1 hb).1
    · interval_cases i <;> cases hb
      exacts [H.oF, H.oB]
    all_goals exact absurd (show i ∈ [1, 2] by simp; omega) hro
  have hwf := hr.wf A.good A.kept
  let env := fp.env bs st.data
  have l8 : (Sym.load 1 8 8).eval env = h.bA := rd_load hwf (r := 1) (n := 48) rfl H.oF hR H.f8 (by decide)
  have s0 : PSt fp bs k e st.data [] (fun _ ↦ 0) [] st := by
    refine hr.start A.good A.kept A.pc ⟨rfl, rfl, rfl, trivial⟩ (fun _ hm ↦ by cases hm) ?_ (fun _ hm ↦ by cases hm) ?_ (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm)
    · simp only [fp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨A.rsp.trans (rsp_ptr x), h10.trans (BitVec.add_zero _).symm⟩
    · simp only [fp, List.mem_singleton, forall_eq]
      exact l8.trans (BitVec.add_zero _).symm
  have n0 : 0 < h.nb t := by unfold Hd.nb; omega
  have n1 : h.nb t ≤ 32 := by unfold Hd.nb; omega
  have w64 : 192 * h.w < 2 ^ 64 := by have := H.small; have := Nat.le_mul_of_pos_left h.w (show 0 < h.blocks by omega); omega
  have od := H.odd
  have e1 : m1S.eval env = BitVec.ofNat 64 (h.nb t) := (ev_min (ev_reg hax) (ev_reg hdi) (by omega) (by omega)).trans (by rw [Nat.min_self])
  have e2 : m2S.eval env = BitVec.ofNat 64 (h.nb t) := (ev_min' e1 (ev_reg hcx) (by omega) (by omega)).trans (by rw [Nat.min_self])
  have e3 : t32S.eval env = BitVec.ofNat 64 (32 * t) := (ev_shl (j := 5) (ev_reg h14) (by decide)).trans (by congr 1; omega)
  have lb : (Sym.load 2 0 8).eval env = BitVec.ofNat 64 h.blocks := rd_load hwf (r := 2) (n := 8) rfl H.oB hR H.b0 (by decide)
  have e4 : m3S.eval env = BitVec.ofNat 64 (min h.blocks (32 * t + 32)) := ev_min lb (ev_add e3 (ev_lit 32)) (by omega) (by omega)
  have e5 : m4S.eval env = BitVec.ofNat 64 (h.nb t) := by
    rw [m4S, ev_ite, ev_not, eval_ult e4 e3 (by omega) (by omega), show decide (min h.blocks (32 * t + 32) < 32 * t) = false from decide_eq_false (by omega)]
    rw [Bool.not_false, ite_eq_left rfl, ev_sub e4 e3 (by omega)]
    congr 1
    unfold Hd.nb
    omega
  have e6 : nbS.eval env = BitVec.ofNat 64 (h.nb t) := (ev_min e2 e5 (by omega) (by omega)).trans (by rw [Nat.min_self])
  have e7 : (Sym.bin .add .W64 (.reg .rsi) (.lit 18446744073709551615)).eval env = BitVec.ofNat 64 (2 * h.m) := by
    rw [ev_add (show (Sym.reg .rsi).eval env = _ from hsi) (ev_lit _)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  have e8 : halfS.eval env = BitVec.ofNat 64 h.m := (ev_shr (j := 1) e7 (by omega) (by decide)).trans (by rw [show 2 * h.m / 2 ^ 1 = h.m by omega])
  refine PSt.to (L := [(32, 40), (224, 288)]) (W := fun _ ↦ False) hlift hpl hr A.good s0 hg ?_ (by decide) (by simp [fp]) fun s1 d1 r1 m1 ↦ ?_
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    rw [show SBool.eval _ _ = _ from ev_zero e6 n0 (by omega)]
    exact Bool.false_ne_true
  · have A1 := A.next d1 (by simp)
    have wf1 := hr.wf A.good A1.kept
    have fw : ∀ (o : Nat) (s : Sym) (v : BitVec 64), o ≤ 2072 → (Loc.mem 0 (8 + o), s) ∈ [((.mem 0 224 : Loc), Sym.reg .r14), (.mem 0 280, t32S), (.mem 0 272, nbS), (.mem 0 264, .load 1 24 8), (.mem 0 32, .load 1 32 8), (.mem 0 256, .load 1 40 8),
        (.mem 0 248, .bin .sub .W64 (.bin .add .W64 (.reg .rsi) (.lit 18446744073709551615)) halfS), (.mem 0 232, .bin .add .W64 (.bin .sub .W64 halfS (.reg .rsi)) (.lit 1)),
        (.mem 0 240, .bin .add .W64 (.bin .shl .W64 (.reg .rsi) (.lit 6)) (.bin .mul .W64 (.bin .shl .W64 (.reg .rsi) (.lit 6)) (.lit 2)))] → s.eval env = v → FW x s1.data o v := fun o s v ho hs hv ↦
      (at_rdF hr wf1 (l := .mem 0 (8 + o)) (by simp [frOk, A.fsz]; omega)).symm.trans ((m1 _ hs).trans hv)
    refine cont s1 d1 (r1 (.r8, .lit 0) (by simp)) ((r1 (.r9, .load 1 16 8) (by simp)).trans (rd_load hwf (r := 1) (n := 48) rfl H.oF hR H.f16 (by decide)))
      ((r1 (.r10, .bin .add .W64 (.load 0 16 8) (.lit 544)) (by simp)).trans ?_) ((r1 (.r13, .bin .add .W64 (.load 0 8 8) (.lit 544)) (by simp)).trans ?_) (fw 216 (.reg .r14) _ (by decide) (by simp) (ev_reg h14)) ?_
    · have : (Sym.load 0 16 8).eval env = lo := fw_eval (o := 8) A hr fl (by decide)
      show BinOp.apply .add .W64 ((Sym.load 0 16 8).eval env) 544#64 = _
      rw [this]
      simp only [BinOp.apply, low_W64, ext_W64]
    · have : (Sym.load 0 8 8).eval env = hi := fw_eval (o := 0) A hr fh (by decide)
      show BinOp.apply .add .W64 ((Sym.load 0 8 8).eval env) 544#64 = _
      rw [this]
      simp only [BinOp.apply, low_W64, ext_W64]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨fw 24 _ _ (by decide) (by simp) (rd_load hwf (r := 1) (n := 48) rfl H.oF hR H.f32 (by decide)), fw 224 (.bin .add .W64 (.bin .sub .W64 halfS (.reg .rsi)) (.lit 1)) _ (by decide) (by simp) ?_, fw 232 _ _ (by decide) (by simp) (eval192 (ev_reg hsi)),
        fw 240 _ _ (by decide) (by simp) ((ev_sub e7 e8 (by omega)).trans ?_), fw 248 _ _ (by decide) (by simp) (rd_load hwf (r := 1) (n := 48) rfl H.oF hR H.f40 (by decide)),
        fw 256 _ _ (by decide) (by simp) (rd_load hwf (r := 1) (n := 48) rfl H.oF hR H.f24 (by decide)), fw 264 _ _ (by decide) (by simp) e6, fw 272 _ _ (by decide) (by simp) e3⟩
      · show BinOp.apply .add .W64 (BinOp.apply .sub .W64 (halfS.eval env) (reg st.data .rsi)) 1#64 = BitVec.ofNat 64 (2 ^ 64 - h.m)
        rw [e8, hsi]
        simp only [BinOp.apply, low_W64, ext_W64]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
        omega
      · rw [show 2 * h.m - h.m = h.m by omega]
        rfl

/-- **From the head of task `t` to its first block.** -/
theorem head_task (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) (H : HdMem x h) (A : AtF x k 95 st) {t : Nat} (ht : 32 * t < h.blocks) (hb : h.blocks < 2 ^ 63)
    (hbx : reg st.data .rbx = h.mrc) (h14 : reg st.data .r14 = BitVec.ofNat 64 t) (hR : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + 835)) hdCh hdL (fun _ ↦ False) st st' → reg st'.data .rsi = BitVec.ofNat 64 h.w → reg st'.data .r8 = 0 → reg st'.data .r9 = h.r →
      reg st'.data .r10 = off (h.tk t).lo 544 → reg st'.data .r13 = off (h.tk t).hi 544 → FW x st'.data 216 (BitVec.ofNat 64 t) → (∀ o ∈ tkO, FW x st'.data o ((h.tk t).v o)) → Eventually tr R st') :
    Eventually tr R st := by
  have hg := A.good
  have od := H.odd
  have hw0 : 0 < h.w := by omega
  have sm := H.small
  have wle : h.w ≤ h.blocks * h.w := Nat.le_mul_of_pos_left h.w (by omega)
  have F : ∀ a : BitVec 64, False ∨ False → False := fun _ h ↦ h.elim id id
  have hF : ∀ a : BitVec 64, False → x.O a := fun _ h ↦ h.elim
  -- the closure's words
  let bs : List (BitVec 64 × Nat) := [(rspOf x.m0 - 2080#64, 2088), (h.mrc, 16), (h.vw, 96)]
  have hr : Rgs x mp bs := by
    refine ⟨by rw [A.fsz]; rfl, by decide, fun i a n h0 hb hro ↦ ?_, fun i a n h0 hb hro ↦ ?_, fun i a n i' a' n' h0 h0' hne hb hb' hro hro' ↦ ?_⟩
    all_goals have hi : i < 3 := (List.getElem?_eq_some_iff.1 hb).1
    · interval_cases i <;> cases hb
      exacts [H.oM, H.oV]
    all_goals exact absurd (show i ∈ [1, 2] by simp; omega) hro
  have hwf := hr.wf A.good A.kept
  have l8 : (Sym.load 1 8 8).eval (mp.env bs st.data) = h.vw := rd_load hwf (r := 1) (n := 16) rfl H.oM hR H.m8 (by decide)
  have s0 : PSt mp bs k 95 st.data [] (fun _ ↦ 0) [] st := by
    refine hr.start A.good A.kept A.pc ⟨rfl, rfl, rfl, trivial⟩ (fun _ hm ↦ by cases hm) ?_ (fun _ hm ↦ by cases hm) ?_ (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm)
    · simp only [mp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨A.rsp.trans (rsp_ptr x), hbx.trans (BitVec.add_zero _).symm⟩
    · simp only [mp, List.mem_singleton, forall_eq]
      exact l8.trans (BitVec.add_zero _).symm
  have ld8 : (Sym.load 2 8 8).eval (mp.env bs st.data) = BitVec.ofNat 64 (32 * h.w) := rd_load hwf (r := 2) (n := 96) rfl H.oV hR (H.v8 0 (by decide)) (by decide)
  refine PSt.to (L := []) (W := fun _ ↦ False) hlift hpl hr hg s0 first_ok ?_ (by simp [mp]) (by simp [mp]) fun s1 d1 r1 _ ↦ ?_
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    rw [show SBool.eval _ _ = _ from ev_zero ld8 (by omega) (by omega)]
    exact Bool.false_ne_true
  have i1 : reg s1.data .rsi = h.vw := (r1 (.rsi, .load 1 8 8) (by simp)).trans l8
  have j1 : reg s1.data .r10 = h.fcl := (r1 (.r10, .load 1 0 8) (by simp)).trans (rd_load hwf (r := 1) (n := 16) rfl H.oM hR H.m0 (by decide))
  have a1 : reg s1.data .rdi = BitVec.ofNat 64 (32 * h.w) := (r1 (.rdi, .load 2 8 8) (by simp)).trans ld8
  have b1 : reg s1.data .rcx = BitVec.ofNat 64 (h.blocks * h.w) := (r1 (.rcx, .load 2 16 8) (by simp)).trans (rd_load hwf (r := 2) (n := 96) rfl H.oV hR (H.v16 0 (by decide)) (by decide))
  have t1 : reg s1.data .r14 = BitVec.ofNat 64 t := (d1.regs _ (by simp)).trans h14
  have A1 := A.next d1 (by simp)
  have R1 : ∀ a, x.R a → s1.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (d1.read hg (by simp) hF ha).trans (hR a ha)
  -- the four chunks
  have ck := cks_ok
  simp only [Bool.and_eq_true] at ck
  obtain ⟨⟨⟨k0, k1⟩, k2⟩, k3⟩ := ck
  have tCW : t * (32 * h.w) < h.blocks * h.w := by
    rw [← Nat.mul_assoc, Nat.mul_comm t 32]
    exact Nat.mul_lt_mul_of_pos_right ht hw0
  have len : min (32 * h.w) (h.blocks * h.w - 32 * h.w * t) = h.nb t * h.w := by
    unfold Hd.nb
    rw [show h.blocks * h.w - 32 * h.w * t = (h.blocks - 32 * t) * h.w by rw [Nat.sub_mul, Nat.mul_right_comm]]
    rcases Nat.le_total 32 (h.blocks - 32 * t) with hl | hl
    · rw [Nat.min_eq_left hl, Nat.min_eq_left (Nat.mul_le_mul_right _ hl)]
    · rw [Nat.min_eq_right hl, Nat.min_eq_right (Nat.mul_le_mul_right _ hl)]
  have bse : 32 * h.w * t = 32 * t * h.w := Nat.mul_right_comm ..
  have l96 : ∀ {d : MachineData} {so o : Nat} {v : BitVec 64}, ((wp so).env (bsW x h) d).WFRo → (∀ a, x.R a → d.dmem.get? a = x.m0.dmem.get? a) → WAt x.m0.dmem h.vw o v → o + 8 ≤ 96 →
      (Sym.load 1 o 8).eval ((wp so).env (bsW x h) d) = v := fun hwf hR hv ho ↦ rd_load hwf (r := 1) (n := 96) rfl H.oV hR hv ho
  have cw64 : 32 * h.w < 2 ^ 64 := by omega
  have cpos : 0 < 32 * h.w := by omega
  refine chunk_step (q := ck0) (vv := fun r ↦ if r = .r8 then BitVec.ofNat 64 (32 * h.w) else BitVec.ofNat 64 (h.blocks * h.w)) hlift hpl H k0 A1 a1 b1 t1 i1 j1 (H.v0 0 (by decide)) R1 cpos tCW cw64 sm
    (fun d hw hR e he ↦ ?_) (fun d hw hR ↦ ev_zero (l96 hw hR (H.v8 1 (by decide)) (by decide)) cpos cw64) fun s2 d2 f2 n2 e2 ↦ ?_
  · simp only [ck0, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact l96 hw hR (H.v8 1 (by decide)) (by decide)
    · exact l96 hw hR (H.v16 1 (by decide)) (by decide)
  have A2 := A1.next d2 (nin rfl)
  have R2 : ∀ a, x.R a → s2.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (d2.read hg (by rw [A.fsz]; decide) hF ha).trans (R1 a ha)
  have n2 : reg s2.data .rcx = BitVec.ofNat 64 (h.nb t * h.w) := n2.trans (by rw [len])
  have f2 : FW x s2.data 8 (h.tk t).lo := by rw [bse] at f2; exact f2
  refine chunk_step (q := ck1) (vv := fun r ↦ if r = .r9 then BitVec.ofNat 64 (32 * h.w) else BitVec.ofNat 64 (h.blocks * h.w)) hlift hpl H k1 A2 (e2 (.r8, .load 1 32 8) (by simp [ck0])) (e2 (.rdi, .load 1 40 8) (by simp [ck0]))
    ((d2.regs _ (nin rfl)).trans t1) ((d2.regs _ (nin rfl)).trans i1) ((d2.regs _ (nin rfl)).trans j1) (H.v0 1 (by decide)) R2 cpos tCW cw64 sm
    (fun d hw hR e he ↦ ?_) (fun d hw hR ↦ ev_zero (l96 hw hR (H.v8 2 (by decide)) (by decide)) cpos cw64) fun s3 d3 f3 n3 e3 ↦ ?_
  · simp only [ck1, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact l96 hw hR (H.v8 2 (by decide)) (by decide)
    · exact l96 hw hR (H.v16 2 (by decide)) (by decide)
  have A3 := A2.next d3 (nin rfl)
  have R3 : ∀ a, x.R a → s3.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (d3.read hg (by rw [A.fsz]; decide) hF ha).trans (R2 a ha)
  have n3 : reg s3.data .rdi = BitVec.ofNat 64 (h.nb t * h.w) := n3.trans (by rw [len])
  have f3 : FW x s3.data 0 (h.tk t).hi := by rw [bse] at f3; exact f3
  have g3 : ∀ {r}, r ∉ [Reg64.rax, .rcx, .rdx, .rdi, .r8, .r9] → s3.data.regs.get64 r = s1.data.regs.get64 r := fun hr ↦
    (d3.regs _ fun hn ↦ hr (mem_ch (by decide) hn)).trans (d2.regs _ fun hn ↦ hr (mem_ch (by decide) hn))
  refine chunk_step (q := ck2) (vv := fun r ↦ if r = .r11 then BitVec.ofNat 64 (32 * h.w) else BitVec.ofNat 64 (h.blocks * h.w)) hlift hpl H k2 A3 (e3 (.r9, .load 1 56 8) (by simp [ck1])) (e3 (.r8, .load 1 64 8) (by simp [ck1]))
    ((g3 (nin rfl)).trans t1) ((g3 (nin rfl)).trans i1) ((g3 (nin rfl)).trans j1) (H.v0 2 (by decide)) R3 cpos tCW cw64 sm
    (fun d hw hR e he ↦ ?_) (fun d hw hR ↦ ev_zero (l96 hw hR (H.v8 3 (by decide)) (by decide)) cpos cw64) fun s4 d4 f4 n4 e4 ↦ ?_
  · simp only [ck2, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact l96 hw hR (H.v8 3 (by decide)) (by decide)
    · exact l96 hw hR (H.v16 3 (by decide)) (by decide)
  have A4 := A3.next d4 (nin rfl)
  have R4 : ∀ a, x.R a → s4.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (d4.read hg (by rw [A.fsz]; decide) hF ha).trans (R3 a ha)
  have n4 : reg s4.data .r8 = BitVec.ofNat 64 (h.nb t * h.w) := n4.trans (by rw [len])
  have f4 : FW x s4.data 40 (h.tk t).lu := by rw [bse] at f4; exact f4
  have g4 : ∀ {r}, r ∉ [Reg64.rax, .rcx, .rdx, .rdi, .r8, .r9, .r11] → s4.data.regs.get64 r = s1.data.regs.get64 r := fun hr ↦
    (d4.regs _ fun hn ↦ hr (mem_ch (by decide) hn)).trans (g3 fun hn ↦ hr (mem_ch (by decide) hn))
  have lW : ∀ {d : MachineData} {so : Nat}, ((wp so).env (bsW x h) d).WFRo → (∀ a, x.R a → d.dmem.get? a = x.m0.dmem.get? a) →
      (Sym.load 3 0 8).eval ((wp so).env (bsW x h) d) = BitVec.ofNat 64 h.w := fun hwf hR ↦ rd_load hwf (r := 3) (n := 8) rfl H.oW hR H.w0 (by decide)
  refine chunk_step (q := ck3) (vv := fun _ ↦ BitVec.ofNat 64 h.w) hlift hpl H k3 A4 (e4 (.r11, .load 1 80 8) (by simp [ck2])) (e4 (.r9, .load 1 88 8) (by simp [ck2]))
    ((g4 (nin rfl)).trans t1) ((g4 (nin rfl)).trans i1) ((g4 (nin rfl)).trans j1) (H.v0 3 (by decide)) R4 cpos tCW cw64 sm
    (fun d hw hR e he ↦ ?_) (fun d hw hR ↦ ev_zero (lW hw hR) hw0 (by omega)) fun s5 d5 f5 n5 e5 ↦ ?_
  · simp only [ck3, List.mem_singleton] at he
    subst he
    exact lW hw hR
  have A5 := A4.next d5 (nin rfl)
  have R5 : ∀ a, x.R a → s5.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (d5.read hg (by rw [A.fsz]; decide) hF ha).trans (R4 a ha)
  have n5 : reg s5.data .r9 = BitVec.ofNat 64 (h.nb t * h.w) := n5.trans (by rw [len])
  have f5 : FW x s5.data 32 (h.tk t).hu := by rw [bse] at f5; exact f5
  have i5 : reg s5.data .rsi = BitVec.ofNat 64 h.w := e5 (.rsi, .load 3 0 8) (by simp [ck3])
  have nbw : h.nb t * h.w < 2 ^ 64 := by
    have : h.nb t * h.w ≤ h.blocks * h.w := Nat.mul_le_mul_right _ (by unfold Hd.nb; omega)
    omega
  -- their blocks
  refine mins_step hlift hpl A5 (n := h.nb t) hw0 (by unfold Hd.nb; omega) nbw (by omega) i5 ((d5.regs _ (nin rfl)).trans ((d4.regs _ (nin rfl)).trans ((d3.regs _ (nin rfl)).trans n2)))
    ((d5.regs _ (nin rfl)).trans ((d4.regs _ (nin rfl)).trans n3)) ((d5.regs _ (nin rfl)).trans n4) n5 fun s6 e he d6 a6 b6 c6 ↦ ?_
  have A6 := A5.next d6 (by simp)
  have R6 : ∀ a, x.R a → s6.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (d6.read hg (by simp) hF ha).trans (R5 a ha)
  have fsz2 := A.fsz
  have p2 : FW x s6.data 8 (h.tk t).lo := (((f2.did d3 hg hF (by decide) (by rw [fsz2]; decide)).did d4 hg hF (by decide) (by rw [fsz2]; decide)).did d5 hg hF (by decide) (by rw [fsz2]; decide)).did d6 hg hF (by decide) (by rw [fsz2]; decide)
  have p3 : FW x s6.data 0 (h.tk t).hi := ((f3.did d4 hg hF (by decide) (by rw [fsz2]; decide)).did d5 hg hF (by decide) (by rw [fsz2]; decide)).did d6 hg hF (by decide) (by rw [fsz2]; decide)
  have p4 : FW x s6.data 40 (h.tk t).lu := (f4.did d5 hg hF (by decide) (by rw [fsz2]; decide)).did d6 hg hF (by decide) (by rw [fsz2]; decide)
  have p5 : FW x s6.data 32 (h.tk t).hu := f5.did d6 hg hF (by decide) (by rw [fsz2]; decide)
  have g6 : ∀ {r}, r ∉ [Reg64.rax, .rcx, .rdx, .rdi, .rsi, .r8, .r9, .r11] → s6.data.regs.get64 r = s1.data.regs.get64 r := fun hr ↦
    (d6.regs _ fun hn ↦ hr (mem_ch (by decide) hn)).trans ((d5.regs _ fun hn ↦ hr (mem_ch (by decide) hn)).trans (g4 fun hn ↦ hr (mem_ch (by decide) hn)))
  refine fin_step hlift hpl H he A6 ht hb ((d6.regs _ (nin rfl)).trans i5) ((g6 (nin rfl)).trans j1) ((g6 (nin rfl)).trans t1) a6 b6 c6 R6 p2 p3 fun s7 d7 r8 r9 r10 r13 w216 w7 ↦ ?_
  have m : ∀ {pc : Int64} {ch : List Reg64} {L : List (Nat × Nat)} {a b : MachineState}, Did x pc ch L (fun _ ↦ False) a b → (ch.all fun r ↦ hdCh.any (· == r)) = true →
      (L.all fun q ↦ hdL.any fun q' ↦ decide (q'.1 ≤ q.1) && decide (q.2 ≤ q'.2)) = true → Did x pc hdCh hdL (fun _ ↦ False) a b := fun d h1 h2 ↦ d.mono (fun _ hr ↦ mem_ch h1 hr) (fW_mono h2) fun _ h ↦ h
  have D := (((((((m d1 (by decide) (by decide)).trans (m d2 (by decide) (by decide)) F).trans (m d3 (by decide) (by decide)) F).trans (m d4 (by decide) (by decide)) F).trans
    (m d5 (by decide) (by decide)) F).trans (m d6 (by decide) (by decide)) F).trans (m d7 (by decide) (by decide)) F).mono (ch' := hdCh) (L' := hdL) (W' := fun _ ↦ False) (by simp)
      (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) fun _ h ↦ h
  refine cont s7 D ((d7.regs _ (nin rfl)).trans ((d6.regs _ (nin rfl)).trans i5)) r8 r9 r10 r13 w216 fun o ho ↦ ?_
  have c : o ∈ [24, 224, 232, 240, 248, 256, 264, 272] ∨ o = 8 ∨ o = 0 ∨ o = 40 ∨ o = 32 := by
    simp only [tkO, List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
    omega
  rcases c with c | rfl | rfl | rfl | rfl
  · exact w7 o c
  · exact p2.did d7 hg hF (by decide) (by rw [fsz2]; decide)
  · exact p3.did d7 hg hF (by decide) (by rw [fsz2]; decide)
  · exact p4.did d7 hg hF (by decide) (by rw [fsz2]; decide)
  · exact p5.did d7 hg hF (by decide) (by rw [fsz2]; decide)

end

end ProverAsm.Bus.X64.Table.Fold
