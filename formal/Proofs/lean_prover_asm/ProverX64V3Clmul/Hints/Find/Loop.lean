module

public import ProverX64V3Clmul.Hints.Find.Eval
public import ProverX64V3Clmul.Hints.RunKit
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.Runtime.Common
public import ProverX64V3Clmul.Pool.Basic
import ProverX64V3Clmul.Runtime.DfWalk

/-!
# `GPow::find`'s loops

The loops of `GPow::find` over the coarse index, from the loop's head `b10` with `y = x / g^d`:

- `In`: a state at a block of the loops, the fixed registers (`Regs`) and memory `d1`.
- `step9`: `b9`, after a miss on `y`: on to `y / g` at the head, or past 64 divisions to `b5`.
- `probe_loop`: a probe loop over the slots from the home slot of `y` ends; its measure is the
  offset of an empty slot (`exists_empty`). `GPow::find`'s probe and `bounded_dlog`'s use it.
- `probe`: the probe loop `b13`-`b15` from the home slot of `y`, to `b16` on the key `y`, to `b9`
  on an empty slot.
- `head`: `b10` and `b11`, the home slot and its tag test.
- `outer`: the loop, by the divisions left; it ends at `b16` with `resolve x` found, or at `b5`
  with `resolve x = none`.

A bounds check that fails calls `panic_bounds_check`, a stop entry.
-/

namespace ProverX64V3Clmul.Hints.FindProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Execute.GPowFind
open ProverX64V3Clmul.Runtime ProverAsm.Model.Hints LeanVM.Parameters

@[expose] public section

/-- The coarse index as the loops read it: `2 ^ e` slots at `slots`, their tags at `tags`. -/
structure Co where
  t : Index
  e : Nat
  slots : BitVec 64
  tags : BitVec 64

/-- The slot count. -/
abbrev Co.n (c : Co) : Nat := c.t.slots.size

/-- The coarse index in memory `d`. -/
structure Co.At (c : Co) (d : DataMem) : Prop where
  wf : c.t.WF
  pow : c.n = 2 ^ c.e
  e0 : 0 < c.e
  e60 : c.e ≤ 60
  key : ∀ i < c.n, KeccakF.WordAt d (c.slots + BitVec.ofNat 64 (16 * i))
    (c.t.slots[i]!).1.lane.toBitVec
  exp : ∀ i < c.n, WordAt d (c.slots + BitVec.ofNat 64 (16 * i) + 8#64) 4 (c.t.slots[i]!).2
  tag : ∀ i < c.n, d.get? (c.tags + BitVec.ofNat 64 i) = some c.t.tags[i]!
  slotsNW : NoWrap c.slots (16 * c.n)
  tagsNW : NoWrap c.tags c.n

/-- **The index's tags and slots are the run's to read** in the memory `d`. -/
structure CoRd (C : RunCfg) (c : Co) (d : DataMem) : Prop where
  tags : ∀ i < c.n, C.Rd d (c.tags + BitVec.ofNat 64 i)
  slots : ∀ i < 16 * c.n, C.Rd d (c.slots + BitVec.ofNat 64 i)

/-- The loops' fixed registers. -/
structure Regs (c : Co) (E bound x s : BitVec 64) (m : MachineData) : Prop where
  rsp : rspOf m = E - 72#64
  rbx : reg m .rbx = bound
  rcx : reg m .rcx = mixMul
  r8 : reg m .r8 = 0x800000000000000D#64
  r9 : reg m .r9 = BitVec.ofNat 64 c.e
  r10 : reg m .r10 = c.tags
  r11 : reg m .r11 = BitVec.ofNat 64 (c.n - 1)
  rax : reg m .rax = BitVec.ofNat 64 c.n
  r14 : reg m .r14 = c.slots
  rsi : reg m .rsi = x
  r13 : reg m .r13 = s

/-- The registers `Regs` names but RSP. -/
def fixedRegs : List Reg64 := [.rbx, .rcx, .r8, .r9, .r10, .r11, .rax, .r14, .rsi, .r13]

/-- The `K` of a lane. -/
abbrev kOf (y : BitVec 64) : K := ⟨UInt64.ofBitVec y⟩

/-- The home slot of `y` in the coarse index. -/
abbrev homeOf (c : Co) (y : BitVec 64) : Nat := (home c.n (kOf y)).1

variable [Host]

/-- A state at the loops' block at offset `o`. -/
structure In (k : Nat) (c : Co) (E bound x s : BitVec 64) (d1 : DataMem) (o : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + o)
  regs : Regs c E bound x s st.data
  mem : st.data.dmem = d1
  df : st.data.df = false

/-- The slot at offset `j` from the home slot of `y`. -/
abbrev slotAt (c : Co) (y : BitVec 64) (j : Nat) : K × Nat := c.t.slots[(homeOf c y + j) % c.n]!

/-- The slots at offsets below `j` from the home slot of `y` are full and hold other keys. -/
def FullBelow (c : Co) (y : BitVec 64) (j : Nat) : Prop :=
  ∀ j' < j, (slotAt c y j').1 ≠ 0 ∧ (slotAt c y j').1 ≠ kOf y

/-- At the probe `b13`, offset `j` from the home slot of `y`. -/
structure Probe (k : Nat) (c : Co) (E bound x s : BitVec 64) (d1 : DataMem) (d j : Nat)
    (y : BitVec 64) (st : MachineState) : Prop where
  at_ : In k c E bound x s d1 b13Offset st
  rdx : reg st.data .rdx = BitVec.ofNat 64 d
  r15 : reg st.data .r15 = y
  rdi : reg st.data .rdi = BitVec.ofNat 64 ((homeOf c y + j) % c.n)

end

/-! ## Facts -/

public section

theorem Regs.keep {c : Co} {E bound x s : BitVec 64} {m m' : MachineData} (h : Regs c E bound x s m)
    (hr : rspOf m' = E - 72#64) (hk : ∀ r ∈ fixedRegs, reg m' r = reg m r) :
    Regs c E bound x s m' where
  rsp := hr
  rbx := (hk .rbx (by simp [fixedRegs])).trans h.rbx
  rcx := (hk .rcx (by simp [fixedRegs])).trans h.rcx
  r8 := (hk .r8 (by simp [fixedRegs])).trans h.r8
  r9 := (hk .r9 (by simp [fixedRegs])).trans h.r9
  r10 := (hk .r10 (by simp [fixedRegs])).trans h.r10
  r11 := (hk .r11 (by simp [fixedRegs])).trans h.r11
  rax := (hk .rax (by simp [fixedRegs])).trans h.rax
  r14 := (hk .r14 (by simp [fixedRegs])).trans h.r14
  rsi := (hk .rsi (by simp [fixedRegs])).trans h.rsi
  r13 := (hk .r13 (by simp [fixedRegs])).trans h.r13

theorem Co.At.n_pos {c : Co} {d : DataMem} (h : c.At d) : 2 ≤ c.n :=
  two_le_of_pow ⟨c.e, h.e0, h.pow⟩

theorem Co.At.n_le {c : Co} {d : DataMem} (h : c.At d) : c.n ≤ 2 ^ 60 := by
  have := h.slotsNW
  unfold NoWrap at this
  omega

theorem Co.At.e_lt {c : Co} {d : DataMem} (h : c.At d) : c.e < 64 := by
  have := h.e60; omega

theorem Co.At.n_sub {c : Co} {d : DataMem} (h : c.At d) : c.n - 1 = 2 ^ c.e - 1 := by
  rw [h.pow]

/-- The home slot in the machine's form. -/
theorem Co.At.home_eq {c : Co} {d : DataMem} (h : c.At d) (y : BitVec 64) :
    homeOf c y = (mixB y).toNat &&& (2 ^ c.e - 1) := by
  simp only [homeOf, home, mix_eq, h.pow]

theorem Co.At.home_lt {c : Co} {d : DataMem} (h : c.At d) (y : BitVec 64) : homeOf c y < c.n := by
  rw [h.home_eq, Nat.and_two_pow_sub_one_eq_mod, ← h.pow]
  exact Nat.mod_lt _ (by have := h.n_pos; omega)

/-- The tag bit of the home slot. -/
theorem Co.At.tag_eq {c : Co} {d : DataMem} (h : c.At d) (y : BitVec 64) :
    (home c.n (kOf y)).2 = (1 : UInt8) <<< ((((mixB y).toNat >>> c.e) &&& 7).toUInt8) := by
  simp only [home, mix_eq, h.pow, Nat.log2_two_pow]

variable [Kraken.Labels]

/-- The frame's environment: region 0 the 88 bytes from 80 below `E`. -/
abbrev stkEnv (E : BitVec 64) (m : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine m [(E - 80#64, 88)] (fun _ ↦ 0) ret

omit [Kraken.Labels] in
theorem stk_wf {E : BitVec 64} {m : MachineData} {ret : BitVec 64}
    (hfr : Mapped m.dmem (E - 80#64) 88 ∧ NoWrap (E - 80#64) 88) : (stkEnv E m ret).WF :=
  Env.wf_of ⟨hfr, trivial⟩ (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)

omit [Kraken.Labels] in
theorem ptr8 (E : BitVec 64) : E - 80#64 + BitVec.ofInt 64 8 = E - 72#64 := by
  simp only [show BitVec.ofInt 64 8 = 8#64 from rfl]; bv_omega

theorem stk_match {E : BitVec 64} {m : MachineData} {ret : BitVec 64} (hr : rspOf m = E - 72#64) :
    Match (stkEnv E m ret) stkS m :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hr.trans (ptr8 E).symm, trivial⟩ trivial trivial trivial

/-- A stop: the machine at `panic_bounds_check`. -/
theorem panic_stop {st : MachineState} (h : st.pc = Kraken.label! panicLabel) : AtStop st :=
  ⟨panicLabel, by decide, h⟩

end

/-! ## The probe loop -/

public section

/-- **A probe loop over the slots ends.** A loop at offset `j` from the home slot of `y` (`P j`)
that goes on to `j + 1` only past a full slot holding another key ends: an empty slot stops it
(`exists_empty`). Each step knows `j < n` and the slots before it (`FullBelow`), from which
`find_of_empty` and `find_of_found` decide `Index.find`. -/
theorem probe_loop {c : Co} (hwf : c.t.WF) {y : BitVec 64} {R : MachineState → Prop}
    {tr : MachineState → (MachineState → Prop) → Prop}
    (P : Nat → MachineState → Prop)
    (hstep : ∀ j st, P j st → j < c.n → FullBelow c y j →
      (∀ st', (slotAt c y j).1 ≠ 0 → (slotAt c y j).1 ≠ kOf y → P (j + 1) st' →
        Eventually tr R st') →
      Eventually tr R st)
    {st : MachineState} (hst : P 0 st) : Eventually tr R st := by
  have hn := two_le_of_pow hwf.pow
  obtain ⟨j0, hj0, hem⟩ := exists_empty hwf
  obtain ⟨e0, he0, hoff⟩ :=
    exists_offset (n := c.n) (Nat.lt_of_lt_of_le (by decide) hn) (homeOf c y) hj0
  have hemp : (slotAt c y e0).1 = 0 := by
    show (c.t.slots[(homeOf c y + e0) % c.n]!).1 = 0
    rw [hoff]; exact hem
  -- The loop meets the empty slot at offset `e0` at the latest.
  suffices h : ∀ m j st, e0 - j = m → j ≤ e0 → FullBelow c y j → P j st →
      Eventually tr R st from h _ 0 st rfl (Nat.zero_le _) (fun _ h ↦ absurd h
        (Nat.not_lt_zero _)) hst
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro j st hm hje hfull hP
  refine hstep j st hP (by omega) hfull fun st' h0 hne hP' ↦ ?_
  have hlt : j < e0 := Nat.lt_of_le_of_ne hje fun h ↦ h0 (by rw [h]; exact hemp)
  refine ih (e0 - (j + 1)) (by omega) (j + 1) st' rfl hlt (fun j' hj' ↦ ?_) hP'
  rcases Nat.lt_or_ge j' j with hj | hj
  · exact hfull j' hj
  · obtain rfl : j' = j := by omega
    exact ⟨h0, hne⟩

end

/-! ## The steps -/

public section

variable [Host] {k : Nat} {c : Co} {E bound x s : BitVec 64} {d1 : DataMem}

/-- **A block of the loops run** from `st` at its offset, the direction flag kept. -/
theorem run_block {ds : List Directive} {o : Nat} {S S' : SState} {ex : Exit} {env : Env}
    {st : MachineState} {R : MachineState → Prop}
    (hk : ds.IsInfixAt Host.prog (k + o)) (hx : exec ds S = some (S', ex)) (hwf : env.WF)
    (hret : ∀ l, ex = .call l → env.ret = (Host.addrOf (k + o + ds.length)).toBitVec)
    (hpc : st.pc = Host.addrOf (k + o)) (hm : Match env S st.data)
    (cont : ∀ st', Match env S' st'.data → PcOk env ex (Host.addrOf (k + o + ds.length)) st' →
      st'.data.df = st.data.df → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  block_then hm (exec_at (R := fun st' ↦ Match env S' st'.data ∧
      PcOk env ex (Host.addrOf (k + o + ds.length)) st') hk hx hwf hret hpc hm
    fun _ h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st' ⟨h1, h2⟩ hd ↦ cont st' h1 h2 hd

omit [Host] in
theorem fixed_sub9 :
    ∀ r ∈ fixedRegs, r ∈ [Reg64.rax, .rbx, .rcx, .rsi, .r8, .r9, .r10, .r11, .r13, .r14] := by
  intro r hr
  simp only [fixedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

omit [Host] in
theorem fixed_sub_loop (l : List Reg64) (hl : ∀ r ∈ fixedRegs, List.elem r l = false) :
    ∀ r ∈ fixedRegs, r ∈ loopRegs.removeAll l := by
  intro r hr
  simp only [List.removeAll, List.mem_filter, Bool.not_eq_true']
  refine ⟨?_, hl r hr⟩
  simp only [fixedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [loopRegs]

omit [Host] in
/-- The fixed registers are none of the ones a block of the loops writes. -/
theorem fixed_not (l : List Reg64) (h : ∀ r ∈ l, r ∈ [Reg64.rdx, .rdi, .rbp, .r12, .r15]) :
    ∀ r ∈ fixedRegs, List.elem r l = false := by
  intro r hr
  rw [Bool.eq_false_iff]
  intro he
  have hm : r ∈ l := by
    induction l with
    | nil => simp at he
    | cons a l ih =>
      simp only [List.elem] at he
      split at he
      · rename_i hb
        exact Reg64.eq_of_beq hb ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih (fun r' h' ↦ h r' (List.mem_cons_of_mem _ h')) he)
  have := h r hm
  simp only [fixedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr this
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at this

omit [Host] in
theorem kOf_eq {a : K} {y : BitVec 64} (h : a.lane.toBitVec = y) : a = kOf y := by
  cases a with
  | ofLane l =>
    simp only [kOf, K.ofLane.injEq]
    exact UInt64.toBitVec_inj.mp (h.trans (UInt64.toBitVec_ofBitVec y).symm)

/-- **`b9`**: the count `d + 1` and `y / g`; past 64 divisions on to `b5`, else to the head. -/
theorem step9 (hp : Placed code k) {C : RunCfg} (hC : C.Ok)
    (hfr : Mapped d1 (E - 80#64) 88 ∧ NoWrap (E - 80#64) 88) (hfE : ∀ i < 88, C.Mine (E - 80#64 + BitVec.ofNat 64 i)) {R : MachineState → Prop}
    {d : Nat} {y : BitVec 64} {st : MachineState} (hst : In k c E bound x s d1 b9Offset st)
    (hrdx : reg st.data .rdx = BitVec.ofNat 64 d) (hy : reg st.data .r15 = y) (hd : d < 64)
    (hhead : ∀ st', In k c E bound x s d1 b10Offset st' → reg st'.data .rdx = BitVec.ofNat 64 (d + 1) →
      reg st'.data .r15 = divB y → d + 1 < 64 → Eventually C.tr R st')
    (hmiss : ∀ st', In k c E bound x s d1 b5Offset st' → d + 1 = 64 → Eventually C.tr R st') :
    Eventually C.tr R st := by
  have hwf : (stkEnv E st.data 0).WF := stk_wf (hst.mem ▸ hfr)
  refine run_blk hC (b9_in_code.trans hp.1 (List.cons_ne_nil _ _)) p9.run hwf (.cons (.of_mine hfE) .nil)
    (fun _ h ↦ by rw [p9_exit] at h; cases h) hst.pc (stk_match (ret := 0) hst.regs.rsp)
    fun st' hm hpc hdf ↦ ?_
  rw [p9_exit] at hpc
  simp only [PcOk] at hpc
  obtain ⟨hrdx', hr15', hrsp', hkeep⟩ := p9_regs
  have hmem : st'.data.dmem = d1 := (hm.dmem_eq hwf p9_mem).trans hst.mem
  have hregs : Regs c E bound x s st'.data :=
    hst.regs.keep ((hm.regs _ _ hrsp').trans (ptr8 E)) fun r hr ↦ hm.regs _ _ (hkeep r (fixed_sub9 r hr))
  have hin : ∀ o, st'.pc = Host.addrOf (k + o) → In k c E bound x s d1 o st' :=
    fun o h ↦ ⟨h, hregs, hmem, hdf.trans hst.df⟩
  have hd' : reg st'.data .rdx = BitVec.ofNat 64 (d + 1) := by
    show st'.data.regs.get64 .rdx = _
    rw [hm.regs _ _ hrdx']
    simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .rdx = reg st.data .rdx from rfl, hrdx, BitVec.ofNat_add]
  have hc : (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .rdx) (.lit 1)) (.lit 64)).eval
      (stkEnv E st.data 0) = decide (d + 1 = 64) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits,
      BitVec.setWidth_eq, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .rdx = reg st.data .rdx from rfl, hrdx, ← BitVec.ofNat_add]
    by_cases h : d + 1 = 64
    · simp [h]
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
      intro he
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat] at this
      omega
  rw [hc] at hpc
  by_cases h64 : d + 1 = 64
  · simp only [h64, decide_true, ↓reduceIte] at hpc
    exact hmiss st' (hin _ (by rw [hpc, hp.label label_15_at, label_15_eq])) h64
  · simp only [h64, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc
    refine hhead st' (hin _ (by rw [hpc, Nat.add_assoc, b9_next])) hd' ?_ (by omega)
    show st'.data.regs.get64 .r15 = _
    rw [hm.regs _ _ hr15', divS_eval hst.regs.r8, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .r15 = reg st.data .r15 from rfl, hy]

end

end ProverX64V3Clmul.Hints.FindProof
