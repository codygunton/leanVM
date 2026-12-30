module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.PowLoop

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): `g^o2` by squaring, run

- `On.lookup_wf`, `PSt.lookup_match`: the product's environment (the lookup `.LCPI484_1`, region
  `5`) is well formed and matches `sMul`.
- `pow_loop`: from the loop's head (4766), RAX `e > 0`, RDX `0`, RCX `r`, RSI `b`, the product
  (4782) with RCX `powAcc r b e`.
- `pow_entry`: from 4733, EBX `o2`, the product with RCX `powAcc 1 2 o2`, `g^o2` in `K`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Field.Inv (sqT mulT spillLo spillHi eval_sqT eval_mulT sqP_eq)
open ProverX64V3Clmul.Pool.GPowers (powAcc powAcc_zero powAcc_pos shrd_zero bit0_apply half_apply
  kOf_powAcc)
open LeanVM.Semantics (DerefMode)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s0 : LS} {L : Nat} {m0 : MachineData} {o3 : Nat}
  {mode : DerefMode}

/-! ## The lookup's environment -/

/-- The lookup's region. -/
abbrev lookupEx : List Region := [(addrOf lcpi1Label, 16)]

theorem lookup_mem_roData : (addrOf lcpi1Label, 16) ∈ roData := by
  simp [roData]

/-- **The product's environment is well formed**: the lookup is read-only data, apart from the
fixed regions. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.lookup_wf {s : LS} {m : MachineData} (h : On c s L m) (ret : BitVec 64) :
    (c.env m lookupEx [5] ret).WFRo := by
  have hq := h.held.roOk _ lookup_mem_roData
  refine h.env_wf (fun e he ↦ ?_) (fun e he r hr ↦ ?_) fun j j' e e' hne _ hj hj' ↦ ?_
  · rw [List.mem_singleton] at he; subst he; exact ⟨hq.1, hq.2.1⟩
  · rw [List.mem_singleton] at he; subst he
    exact (h.held.ro r (List.mem_append_left _ hr) _ lookup_mem_roData).symm
  · rcases j with _ | j <;> rcases j' with _ | j' <;> simp at hj hj' hne

/-- **The product's state at the loop's multiplication** (4766): the lookup's words and the
reduction constant's. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.lookup_match {s : LS} {m : MachineData} (h : On c s L m) {pc steps fp : Nat}
    (hit : IterLocals c pc steps fp m.dmem) (ret : BitVec 64) :
    Match (c.env m lookupEx [5] ret) sMul m := by
  set env := c.env m lookupEx [5] ret with henv
  have hb5 : env.regions[5]? = some (addrOf lcpi1Label, 16) := rfl
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hW := h.held.wconsts
  refine h.handler_match (fun l hl ↦ ?_) (fun q hq ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun w hw i hi ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil)
  · rw [List.mem_singleton] at hl; subst hl; exact Env.base_eq hb5
  · rw [List.mem_singleton] at hq; subst hq
    show (BinOp.apply .and .W64 ((Sym.ptr 5 0).eval env) (BitVec.ofNat 64 15)).toNat < 1
    rw [show (Sym.ptr 5 0).eval env = addrOf lcpi1Label from
      (eval_ptr hb5 0).trans (BitVec.add_zero _)]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
    rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have := hW.2.1
    omega
  · rcases List.mem_append.mp hw with hw | hw
    · simp only [spillWords, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> simp only at hi ⊢ <;> rw [Env.base_eq hb5]
      · show m.dmem.get? (addrOf lcpi1Label + BitVec.ofNat 64 (0 + i)) =
          some (Sym.byteOf (BitVec.ofNat 64 Field.Inv.spillLo) i)
        rw [hW.1 (0 + i) (by simp [Field.Inv.spillBytes]; omega)]
        interval_cases i <;> rfl
      · show m.dmem.get? (addrOf lcpi1Label + BitVec.ofNat 64 (8 + i)) =
          some (Sym.byteOf (BitVec.ofNat 64 Field.Inv.spillHi) i)
        rw [hW.1 (8 + i) (by simp [Field.Inv.spillBytes]; omega)]
        interval_cases i <;> rfl
    · exact c27_words hit (Env.base_eq hb0) w hw i hi

/-! ## The loop's arithmetic -/

theorem lowBit_eval {env : Env} {e : Nat} (h : env.regs .rax = BitVec.ofNat 64 e) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 1)) (.lit 0)).eval env =
      decide (e % 2 = 0) := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.regs .rax) (BitVec.ofNat 64 1))
    (BitVec.ofNat 64 0) = _
  rw [h, bit0_apply]

theorem half_eval {env : Env} {e : Nat} (h : env.regs .rax = BitVec.ofNat 64 e) (he : e < 2 ^ 64)
    (h0 : env.regs .rdx = 0#64) :
    (Sym.tern .shrd .W64 (.reg .rax) (.reg .rdx) (.lit 1)).eval env = BitVec.ofNat 64 (e / 2) ∧
      (Sym.bin .shr .W64 (.reg .rdx) (.lit 1)).eval env = 0#64 := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 1) = 1 := rfl
  refine ⟨?_, ?_⟩
  · show TernOp.apply .shrd .W64 (env.regs .rax) (env.regs .rdx) (BitVec.ofNat 64 1) = _
    rw [h, h0, shrd_zero, half_apply e he]
  · show BinOp.apply .shr .W64 (env.regs .rdx) (BitVec.ofNat 64 1) = _
    simp only [BinOp.apply, h0, hs, low_W64, ext_W64]
    rfl

theorem done_eval {env : Env} {e : Nat} (h : env.regs .rax = BitVec.ofNat 64 e) (he : e < 2 ^ 64)
    (h0 : env.regs .rdx = 0#64) :
    (SBool.cmp .eq .W64 (.bin .or .W64 (.tern .shrd .W64 (.reg .rax) (.reg .rdx) (.lit 1))
      (.bin .shr .W64 (.reg .rdx) (.lit 1))) (.lit 0)).eval env = decide (e / 2 = 0) := by
  obtain ⟨h1, h2⟩ := half_eval h he h0
  show CmpOp.apply .eq .W64 (BinOp.apply .or .W64
    ((Sym.tern .shrd .W64 (.reg .rax) (.reg .rdx) (.lit 1)).eval env)
    ((Sym.bin .shr .W64 (.reg .rdx) (.lit 1)).eval env)) (BitVec.ofNat 64 0) = _
  rw [h1, h2]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.or_zero]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-! ## The loop -/

/-- **The loop** from its head (4766): RAX `e > 0` (below `2^64`), RDX `0`, RCX `r`, RSI `b`;
the product (4782) with RCX `powAcc r b e`, `PSt`, memory and `powKept` kept. -/
theorem pow_loop (hpl : Placed ExecuteMem.code k) {s : LS} {R : MachineState → Prop} :
    ∀ e, ∀ {st : MachineState} {r b : BitVec 64}, PSt c s0 L m0 o3 mode s st.data →
      st.pc = Host.addrOf (k + 4766) → 0 < e → e < 2 ^ 64 →
      reg st.data .rax = BitVec.ofNat 64 e → reg st.data .rdx = 0#64 →
      reg st.data .rcx = r → reg st.data .rsi = b →
      (∀ st' : MachineState, st'.pc = Host.addrOf (k + 4782) → PSt c s0 L m0 o3 mode s st'.data →
        st'.data.dmem = st.data.dmem → reg st'.data .rcx = powAcc r b e →
        (∀ x ∈ powKept, reg st'.data x = reg st.data x) → Eventually (step1 Host.exe) R st') →
      Eventually (step1 Host.exe) R st := by
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
  intro st r b P hpc he0 he64 hax hdx hcx hsi cont
  obtain ⟨L0, L1, M0, M1, Q0⟩ := pow_leaves
  have hit := P.iter0.keep P.keeps
  -- The multiplication (4766).
  set env := c.env st.data lookupEx [5] 0 with henv
  have hwf : env.WFRo := P.on.lookup_wf 0
  have hm : Match env sMul st.data := P.on.lookup_match hit 0
  have hbit := lowBit_eval (env := env) hax
  -- The squaring (4742), from RCX `r'`.
  have sqr : ∀ (st1 : MachineState) (r' : BitVec 64), st1.pc = Host.addrOf (k + 4742) →
      PSt c s0 L m0 o3 mode s st1.data → st1.data.dmem = st.data.dmem →
      reg st1.data .rax = BitVec.ofNat 64 e → reg st1.data .rdx = 0#64 →
      reg st1.data .rcx = r' → reg st1.data .rsi = b →
      powAcc r b e = powAcc r' (ProverAsm.FieldE.square64 b) (e / 2) →
      (∀ x ∈ powKept, reg st1.data x = reg st.data x) → Eventually (step1 Host.exe) R st1 := by
    intro st1 r' hpc1 P1 hd1 hax1 hdx1 hcx1 hsi1 hacc hk1
    set env1 := c.env st1.data [] [] 0 with henv1
    have hwf1 : env1.WFRo := P1.on.env_wf (by simp) (by simp) (by simp)
    have hm1 : Match env1 sNone st1.data :=
      P1.on.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
    have hdone := done_eval (env := env1) hax1 he64 hdx1
    obtain ⟨hh1, hh2⟩ := half_eval (env := env1) hax1 he64 hdx1
    obtain ⟨qmem, qrsp, qsi, qax, qdx, qkeep⟩ := Q0
    refine walk_then hpl pSqr hwf1 ⟨trivial, trivial, trivial⟩ hpc1 hm1
      ⟨fun st2 ⟨hm2, hc, hpc2⟩ ↦ ?_, fun st2 ⟨hm2, hc, hpc2⟩ ↦ ?_, trivial⟩
    all_goals
      obtain ⟨P2, hd2⟩ := P1.quiet hwf1 hm2 qmem qrsp
      have hk2 : ∀ x ∈ powKept, reg st2.data x = reg st.data x := fun x hx ↦
        (hm2.regs x _ (qkeep x (List.mem_cons_of_mem _ hx))).trans (hk1 x hx)
      have hcx2 : reg st2.data .rcx = r' := (hm2.regs .rcx _ (qkeep .rcx (by simp))).trans hcx1
      have hc' : SBool.eval env1 _ = _ := hc.1
      rw [hdone] at hc'
    · -- The exponent `0` after halving: the product.
      have h0 : e / 2 = 0 := of_decide_eq_true hc'
      refine cont st2 hpc2 P2 (hd2.trans hd1) (by rw [hcx2, hacc, h0, powAcc_zero]) hk2
    · -- On: the loop's head with the square and the halved exponent.
      have h0 : e / 2 ≠ 0 := of_decide_eq_false hc'
      refine ih (e / 2) (by omega) P2 hpc2 (by omega) (by omega)
        ((hm2.regs .rax _ qax).trans hh1) ((hm2.regs .rdx _ qdx).trans hh2) hcx2
        (show reg st2.data .rsi = ProverAsm.FieldE.square64 b by
          rw [show reg st2.data .rsi = _ from hm2.regs .rsi _ qsi, eval_sqT, sqP_eq]
          show ProverAsm.FieldE.square64 (env1.regs .rsi) = _
          rw [show env1.regs .rsi = b from hsi1])
        fun st3 hpc3 P3 hd3 hcx3 hk3 ↦ cont st3 hpc3 P3 (hd3.trans (hd2.trans hd1))
          (by rw [hcx3, hacc]) fun x hx ↦ (hk3 x hx).trans (hk2 x hx)
  obtain ⟨m0mem, m0rsp, m0keep⟩ := M0
  obtain ⟨m1mem, m1rsp, m1cx, m1keep⟩ := M1
  refine walk_then hpl pMul hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
  · -- The low bit clear: RCX unchanged.
    have hc' : SBool.eval env _ = _ := hc.1
    rw [hbit] at hc'
    have hev : e % 2 = 0 := of_decide_eq_true hc'
    obtain ⟨P1, hd1⟩ := P.quiet hwf hm1 m0mem m0rsp
    have hr : ∀ x ∈ [Reg64.rax, .rcx, .rdx, .rsi] ++ powKept, reg st1.data x = reg st.data x :=
      fun x hx ↦ hm1.regs x _ (m0keep x hx)
    exact sqr st1 r hpc1 P1 hd1 ((hr .rax (by simp)).trans hax) ((hr .rdx (by simp)).trans hdx)
      ((hr .rcx (by simp)).trans hcx) ((hr .rsi (by simp)).trans hsi)
      (by rw [powAcc_pos r b (by omega), ite_eq_right (by omega)])
      fun x hx ↦ hr x (List.mem_append_right _ hx)
  · -- The low bit set: RCX times RSI.
    have hc' : SBool.eval env _ = _ := hc.1
    rw [hbit] at hc'
    have hod : e % 2 = 1 := by have := of_decide_eq_false hc'; omega
    obtain ⟨P1, hd1⟩ := P.quiet hwf hm1 m1mem m1rsp
    have hr : ∀ x ∈ [Reg64.rax, .rdx, .rsi] ++ powKept, reg st1.data x = reg st.data x :=
      fun x hx ↦ hm1.regs x _ (m1keep x hx)
    refine sqr st1 (ProverAsm.FieldE.mul64 r b) hpc1 P1 hd1 ((hr .rax (by simp)).trans hax)
      ((hr .rdx (by simp)).trans hdx) ?_ ((hr .rsi (by simp)).trans hsi)
      (by rw [powAcc_pos r b (by omega), ite_eq_left hod])
      fun x hx ↦ hr x (List.mem_append_right _ hx)
    rw [show reg st1.data .rcx = _ from hm1.regs .rcx _ m1cx, eval_mulT]
    show ProverAsm.FieldE.mul64 (env.regs .rcx) (env.regs .rsi) = _
    rw [show env.regs .rcx = r from hcx, show env.regs .rsi = b from hsi]

/-- **`g^o2`** (4733): EBX `o2`; the product (4782) with RCX `powAcc 1 2 o2`, `PSt`, memory and
`powKept` kept. -/
theorem pow_entry (hpl : Placed ExecuteMem.code k) {s : LS} {st : MachineState}
    (P : PSt c s0 L m0 o3 mode s st.data) (hpc : st.pc = Host.addrOf (k + 4733)) {o2 : Nat}
    (ho2 : o2 < 2 ^ 32) (hbx : (reg st.data .rbx).toNat % 2 ^ 32 = o2) {R : MachineState → Prop}
    (cont : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 4782) → PSt c s0 L m0 o3 mode s st'.data →
      st'.data.dmem = st.data.dmem → reg st'.data .rcx = powAcc 1#64 2#64 o2 →
      (∀ x ∈ powKept, reg st'.data x = reg st.data x) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨L0, L1, -, -, -⟩ := pow_leaves
  obtain ⟨l0mem, l0rsp, l0cx, l0keep⟩ := L0
  obtain ⟨l1mem, l1rsp, l1cx, l1ax, l1dx, l1si, l1keep⟩ := L1
  set env := c.env st.data [] [] 0 with henv
  have hwf : env.WFRo := P.on.env_wf (by simp) (by simp) (by simp)
  have hm : Match env sNone st.data :=
    P.on.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hlo : (Sym.un .trunc .W32 (.reg .rbx)).eval env = BitVec.ofNat 64 o2 := by
    apply BitVec.eq_of_toNat_eq
    show (UnOp.apply .trunc .W32 (env.regs .rbx)).toNat = _
    simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [show env.regs .rbx = reg st.data .rbx from rfl]
    omega
  have hz : (SBool.cmp .eq .W32 (.bin .and .W32 (.reg .rbx) (.reg .rbx)) (.lit 0)).eval env =
      decide (o2 = 0) := by
    show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.regs .rbx) (env.regs .rbx))
      (BitVec.ofNat 64 0) = _
    simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.and_self]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.zero_mod]
    rw [show env.regs .rbx = reg st.data .rbx from rfl]
    omega
  refine walk_then hpl pPow0 hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
  · have hc' : SBool.eval env _ = _ := hc.1
    rw [hz] at hc'
    have h0 : o2 = 0 := of_decide_eq_true hc'
    obtain ⟨P1, hd1⟩ := P.quiet hwf hm1 l0mem l0rsp
    refine cont st1 hpc1 P1 hd1 ?_ fun x hx ↦ hm1.regs x _ (l0keep x hx)
    rw [show reg st1.data .rcx = _ from hm1.regs .rcx _ l0cx, h0, powAcc_zero]
    rfl
  · have hc' : SBool.eval env _ = _ := hc.1
    rw [hz] at hc'
    have h0 : o2 ≠ 0 := of_decide_eq_false hc'
    obtain ⟨P1, hd1⟩ := P.quiet hwf hm1 l1mem l1rsp
    exact pow_loop hpl o2 P1 hpc1 (by omega) (by omega)
      ((hm1.regs .rax _ l1ax).trans hlo) (hm1.regs .rdx _ l1dx) (hm1.regs .rcx _ l1cx)
      (hm1.regs .rsi _ l1si) fun st2 hpc2 P2 hd2 hcx2 hk2 ↦ cont st2 hpc2 P2 (hd2.trans hd1) hcx2
        fun x hx ↦ (hk2 x hx).trans (hm1.regs x _ (l1keep x hx))

omit [Host] in
/-- `F64::pow(g, e)` is `g^e`. -/
theorem kOf_powAcc_g (e : Nat) :
    ProverAsm.FieldE.kOf (powAcc 1#64 2#64 e) = LeanVM.Parameters.g ^ e := by
  rw [kOf_powAcc]
  show (1 : LeanVM.Parameters.K) * _ = _
  rw [one_mul]
  rfl

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref
