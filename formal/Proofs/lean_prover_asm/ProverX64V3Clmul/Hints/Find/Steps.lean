module

public import ProverX64V3Clmul.Hints.Find.Loop

/-!
# `GPow::find`'s loop blocks, one at a time

From the loop's head `b10` with `y` in R15 and the division count `d` in RDX:

- `step10`: the home slot of `y` in RDI, the mix in R12.
- `step11`: the tag test at the home slot; clear (`Index.find` misses `y`), to `b9`.
- `step12`: the alignment block, on to the probe `b13`.
- `step13`, `step14`, `step15`: the probe's slot, empty to `b9`, the key `y` to `b16`, else the
  next slot.
- `step16`: the exponent in the slot, `d + k` in RDX and the flag in AL; on to `b17`.

Each block writes no memory and keeps `Regs`, the loop's fixed registers (`keep_run`).
-/

namespace ProverX64V3Clmul.Hints.FindProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Execute.GPowFind
open ProverX64V3Clmul.Runtime ProverAsm.Model.Hints LeanVM.Parameters

public section

theorem fixed_loop : ∀ r ∈ fixedRegs, r ∈ loopRegs := by
  intro r hr
  simp only [fixedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [loopRegs]

/-- A register of the loop's not in `l`. -/
theorem mem_removeAll {r : Reg64} {l : List Reg64} (h1 : r ∈ loopRegs) (h2 : List.elem r l = false) :
    r ∈ loopRegs.removeAll l := by
  simp only [List.removeAll, List.mem_filter, h2, Bool.not_false, and_true]
  exact h1

theorem load_eq_wordOf [Kraken.Labels] (env : Env) (r off n : Nat) :
    env.load r off n = BitVec.ofNat 64 (wordOf env.mem0 (env.base r + BitVec.ofNat 64 off) n) := by
  have ha : ∀ i, env.base r + BitVec.ofNat 64 (off + i) =
      env.base r + BitVec.ofNat 64 off + BitVec.ofNat 64 i := fun i ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [Env.load, ofBytes_natCast, ProverX64V3Clmul.Pool.natOfBytes_map_range, BitVec.ofInt_natCast,
    wordOf]
  simp only [ha]

/-- An environment's load of the byte `b`. -/
theorem load1_of_get? [Kraken.Labels] {env : Env} {r off : Nat} {b : UInt8}
    (h : env.mem0.get? (env.base r + BitVec.ofNat 64 off) = some b) :
    env.load r off 1 = BitVec.ofNat 64 b.toNat := by
  rw [load_eq_wordOf]
  congr 1
  simp only [wordOf, List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.pow_zero, Nat.mul_one, Nat.add_zero]
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h, Option.getD_some]

/-- The address of slot or tag `i < n` of a block of `w n` bytes that does not wrap. -/
theorem toNat_off {a : BitVec 64} {w n i : Nat} (hw : 0 < w) (hnw : NoWrap a (w * n)) (hi : i < n) :
    (a + BitVec.ofNat 64 (w * i)).toNat = a.toNat + w * i := by
  unfold NoWrap at hnw
  have : w * i < w * n := Nat.mul_lt_mul_of_pos_left hi hw
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

variable [Host] {C : RunCfg} {k : Nat} {c : Co} {E bound x s : BitVec 64} {d1 : DataMem}

/-- **A block of the loops that writes no memory and keeps the fixed registers**, run from `In`
at `o` in an environment `env` of the state, its regions `ro` only read: on with `Regs`, the memory and the direction flag. -/
theorem keep_run {ds : List Directive} {o : Nat} {S S' : SState} {ex : Exit} {env : Env}
    {st : MachineState} {R : MachineState → Prop} (hC : C.Ok) (ro : List Nat)
    (hk : ds.IsInfixAt Host.prog (k + o))
    (hx : exec ds { S with roRegions := ro } = some ({ S' with roRegions := ro }, ex) ∧ S'.roRegions = [])
    (hwf : env.WF) (hr0 : env.roRegions = []) (hin : C.HasAll st.data.dmem ro env.regions)
    (hex : ∀ l, ex ≠ .call l) (hst : In k c E bound x s d1 o st) (hm : Match env S st.data)
    (hmem0 : env.mem0 = st.data.dmem) (hmem : S'.mem = [])
    (hrsp : ∃ v, S'.reg .rsp = some v ∧ v.eval env = E - 72#64)
    (hkeep : ∀ r ∈ fixedRegs, S'.reg r = some (.reg r))
    (hreg : ∀ r, (Sym.reg r).eval env = reg st.data r)
    (cont : ∀ st', Match env S' st'.data → PcOk env ex (Host.addrOf (k + o + ds.length)) st' →
      Regs c E bound x s st'.data → st'.data.dmem = d1 → st'.data.df = false →
      Eventually C.tr R st') :
    Eventually C.tr R st :=
  run_blkRo hC ro hk hx hwf hr0 hin (fun l h ↦ absurd h (hex l)) hst.pc hm fun st' hm' hpc hdf ↦ by
    obtain ⟨v, hv, hve⟩ := hrsp
    exact cont st' hm' hpc
      (hst.regs.keep ((hm'.regs _ _ hv).trans hve) fun r hr ↦ (hm'.regs _ _ (hkeep r hr)).trans (hreg r))
      ((hm'.dmem_eq hwf hmem).trans (hmem0.trans hst.mem)) (hdf.trans hst.df)

/-- **`b10`**: the home slot of `y` in RDI, the mix in R12; on to the tag test `b11`. -/
theorem step10 (hp : Placed code k) (hC : C.Ok) (hco : c.At d1)
    (hfr : Mapped d1 (E - 80#64) 88 ∧ NoWrap (E - 80#64) 88)
    (hfE : ∀ i < 88, C.Mine (E - 80#64 + BitVec.ofNat 64 i)) {R : MachineState → Prop}
    {y : BitVec 64} {st : MachineState} (hst : In k c E bound x s d1 b10Offset st)
    (hy : reg st.data .r15 = y)
    (cont : ∀ st', In k c E bound x s d1 b11Offset st' → reg st'.data .rdx = reg st.data .rdx →
      reg st'.data .r15 = y → reg st'.data .rdi = BitVec.ofNat 64 (homeOf c y) →
      reg st'.data .r12 = mixB y → Eventually C.tr R st') :
    Eventually C.tr R st := by
  have hwf : (stkEnv E st.data 0).WF := stk_wf (hst.mem ▸ hfr)
  obtain ⟨hrdi, hr12, hk⟩ := p10_regs
  have hkeep := fun r hr ↦ hk r (fixed_sub_loop _ (fixed_not _ (by simp)) r hr)
  refine keep_run hC [] (b10_in_code.trans hp.1 (List.cons_ne_nil _ _)) p10_ro hwf rfl (.cons (.of_mine hfE) .nil)
    (fun _ h ↦ by rw [p10_exit] at h; cases h) hst (stk_match hst.regs.rsp) rfl p10_mem
    ⟨_, p10_rsp, ptr8 E⟩ hkeep (fun _ ↦ rfl) fun st' hm hpc hregs hmem hdf ↦ ?_
  have hlt := hco.home_lt y
  have hn := hco.n_le
  have hidx : idxS.eval (stkEnv E st.data 0) = BitVec.ofNat 64 (homeOf c y) := by
    apply BitVec.eq_of_toNat_eq
    rw [idxS_eval hst.regs.rcx hco.e_lt (hst.regs.r11.trans (by rw [hco.n_sub])),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Env.ofMachine_regs,
      show st.data.regs.get64 .r15 = reg st.data .r15 from rfl, hy, ← hco.home_eq]
  rw [p10_exit] at hpc
  have hc : (SBool.not (.cmp .ult .W64 idxS (.reg .rax))).eval (stkEnv E st.data 0) = false := by
    simp only [SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, hidx, Sym.eval,
      Env.ofMachine_regs]
    rw [show st.data.regs.get64 .rax = reg st.data .rax from rfl, hst.regs.rax]
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show homeOf c y < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show c.n < 2 ^ 64 by omega), hlt, decide_true, Bool.not_true]
  simp only [PcOk, hc, Bool.false_eq_true, ↓reduceIte] at hpc
  refine cont st' ⟨by rw [hpc, Nat.add_assoc, b10_next], hregs, hmem, hdf⟩
    ((hm.regs _ _ (hk .rdx (mem_removeAll (by simp [loopRegs]) rfl))).trans rfl) ((hm.regs _ _ (hk .r15 (mem_removeAll (by simp [loopRegs]) rfl))).trans hy)
    ((hm.regs _ _ hrdi).trans hidx) ((hm.regs _ _ hr12).trans ?_)
  rw [mixS_eval hst.regs.rcx]
  exact congrArg mixB hy

/-- The tag byte `i < n` of the coarse index: its environment. -/
abbrev tagEnv (c : Co) (i : Nat) (m : MachineData) : Env :=
  Env.ofMachine m [(c.tags + BitVec.ofNat 64 i, 1)]

/-- **`b11`**: the tag test at the home slot of `y`. Clear: `Index.find` misses `y`, on to `b9`.
Set: on to `b12`. -/
theorem step11 (hp : Placed code k) (hC : C.Ok) (hco : c.At d1) (hcr : CoRd C c d1) {R : MachineState → Prop}
    {y : BitVec 64} {st : MachineState} (hst : In k c E bound x s d1 b11Offset st)
    (hy : reg st.data .r15 = y) (hrdi : reg st.data .rdi = BitVec.ofNat 64 (homeOf c y))
    (hr12 : reg st.data .r12 = mixB y)
    (hmiss : ∀ st', In k c E bound x s d1 b9Offset st' → reg st'.data .rdx = reg st.data .rdx →
      reg st'.data .r15 = y → c.t.find (kOf y) = none → Eventually C.tr R st')
    (hset : ∀ st', In k c E bound x s d1 b12Offset st' → reg st'.data .rdx = reg st.data .rdx →
      reg st'.data .r15 = y → reg st'.data .rdi = BitVec.ofNat 64 (homeOf c y) →
      Eventually C.tr R st') :
    Eventually C.tr R st := by
  have hlt := hco.home_lt y
  have hn := hco.n_le
  set i := homeOf c y with hi
  have hnw := hco.tagsNW
  have htag := hco.tag i hlt
  have ha : (c.tags + BitVec.ofNat 64 i).toNat = c.tags.toNat + i := by
    have := toNat_off (w := 1) Nat.one_pos (by rw [Nat.one_mul]; exact hnw) hlt
    rwa [Nat.one_mul] at this
  have hwf : (tagEnv c i st.data).WF := by
    refine Env.wf_of ⟨⟨fun j hj ↦ ?_, ?_⟩, trivial⟩ (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
    · obtain rfl : j = 0 := by omega
      simp only [Env.ofMachine_mem0, hst.mem, BitVec.add_zero, htag, Option.isSome_some]
    · unfold NoWrap at hnw ⊢; omega
  have hbase : (tagEnv c i st.data).base 0 = c.tags + BitVec.ofNat 64 i := rfl
  have hm : Match (tagEnv c i st.data) tagS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩
    simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .r10 = reg st.data .r10 from rfl, hst.regs.r10,
      show st.data.regs.get64 .rdi = reg st.data .rdi from rfl, hrdi, hbase,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  obtain hk := p11_regs
  have hkeep := fun r hr ↦ hk r (fixed_sub_loop _ (fixed_not _ (by simp)) r hr)
  refine keep_run hC [0] (b11_in_code.trans hp.1 (List.cons_ne_nil _ _)) p11_ro hwf rfl
    (.cons (.of_rd (by decide) fun j hj ↦ by
      obtain rfl : j = 0 := by omega
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hst.mem]
      exact hcr.tags i hlt) .nil)
    (fun _ h ↦ by rw [p11_exit] at h; cases h) hst hm rfl p11_mem
    ⟨_, p11_rsp, hst.regs.rsp⟩ hkeep (fun _ ↦ rfl) fun st' hm' hpc hregs hmem hdf ↦ ?_
  have hb : (tagEnv c i st.data).load 0 0 1 = BitVec.ofNat 64 (c.t.tags[i]!).toNat := by
    refine load1_of_get? ?_
    rw [hbase, Env.ofMachine_mem0, hst.mem, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact htag
  have htc := tagC_eval (env := tagEnv c i st.data) hco.e_lt hst.regs.r9 _ hb
  have hbit : ((((tagEnv c i st.data).regs .r12) >>> c.e) &&& 7#64).toNat =
      ((mixB y).toNat >>> c.e) &&& 7 := by
    rw [Env.ofMachine_regs, show st.data.regs.get64 .r12 = reg st.data .r12 from rfl, hr12,
      BitVec.toNat_and, BitVec.toNat_ushiftRight]
    rfl
  rw [hbit] at htc
  have hiff := tagBit_iff (c.t.tags[i]!) (((mixB y).toNat >>> c.e) &&& 7) (by
    have := Nat.and_le_right (n := (mixB y).toNat >>> c.e) (m := 7); omega)
  rw [p11_exit] at hpc
  have hrdx := (hm'.regs _ _ (hk .rdx (mem_removeAll (by simp [loopRegs]) rfl))).trans rfl
  have hr15 := (hm'.regs _ _ (hk .r15 (mem_removeAll (by simp [loopRegs]) rfl))).trans hy
  by_cases hset' : tagC.eval (tagEnv c i st.data) = true
  · simp only [PcOk, SBool.eval, hset', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc
    exact hset st' ⟨by rw [hpc, Nat.add_assoc, b11_next], hregs, hmem, hdf⟩ hrdx hr15
      ((hm'.regs _ _ (hk .rdi (mem_removeAll (by simp [loopRegs]) rfl))).trans hrdi)
  · simp only [PcOk, SBool.eval, Bool.not_eq_true] at hset' hpc
    simp only [hset', Bool.not_false, ↓reduceIte] at hpc
    refine hmiss st' ⟨by rw [hpc, hp.label label_14_at, label_14_eq], hregs, hmem, hdf⟩ hrdx hr15
      (find_of_tag ?_)
    rw [htc] at hset'
    have := mt hiff.mpr (by simpa using hset')
    show c.t.tags[i]! &&& (home c.n (kOf y)).2 = 0
    rw [hco.tag_eq]
    simpa using this

/-- **`b12`**: on to the probe `b13`. -/
theorem step12 (hp : Placed code k) (hC : C.Ok)
    (hfr : Mapped d1 (E - 80#64) 88 ∧ NoWrap (E - 80#64) 88)
    (hfE : ∀ i < 88, C.Mine (E - 80#64 + BitVec.ofNat 64 i)) {R : MachineState → Prop}
    {st : MachineState} (hst : In k c E bound x s d1 b12Offset st)
    (cont : ∀ st', In k c E bound x s d1 b13Offset st' → (∀ r ∈ loopRegs, reg st'.data r = reg st.data r) →
      Eventually C.tr R st') :
    Eventually C.tr R st := by
  have hwf : (stkEnv E st.data 0).WF := stk_wf (hst.mem ▸ hfr)
  refine keep_run hC [] (b12_in_code.trans hp.1 (List.cons_ne_nil _ _)) p12_ro hwf rfl (.cons (.of_mine hfE) .nil)
    (fun _ h ↦ by rw [p12_exit] at h; cases h) hst (stk_match hst.regs.rsp) rfl p12_mem
    ⟨_, p12_rsp, ptr8 E⟩ (fun r hr ↦ p12_regs r (fixed_loop r hr)) (fun _ ↦ rfl)
    fun st' hm hpc hregs hmem hdf ↦ ?_
  rw [p12_exit] at hpc
  exact cont st' ⟨by rw [hpc, Nat.add_assoc, b12_next], hregs, hmem, hdf⟩
    fun r hr ↦ (hm.regs _ _ (p12_regs r hr)).trans rfl


/-! ## The probe -/

/-- Slot `i < n` of the coarse index: its environment, the key's word and the exponent's `u32`. -/
abbrev slotEnv (c : Co) (i : Nat) (m : MachineData) : Env :=
  Env.ofMachine m [(c.slots + BitVec.ofNat 64 (16 * i), 12)]

omit [Host] in
theorem slot_wf {d : DataMem} (hco : c.At d) {i : Nat} (hi : i < c.n) {m : MachineData}
    (hmem : m.dmem = d) : (slotEnv c i m).WF := by
  have hkey := wordAt_of_kword (hco.key i hi)
  have hexp := hco.exp i hi
  have ha := toNat_off (w := 16) (by decide) hco.slotsNW hi
  have hnw := hco.slotsNW
  refine Env.wf_of ⟨⟨fun j hj ↦ ?_, ?_⟩, trivial⟩ (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
  · rw [Env.ofMachine_mem0, hmem]
    rcases Nat.lt_or_ge j 8 with h8 | h8
    · exact hkey.1 j h8
    · have := hexp.1 (j - 8) (by omega)
      rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add,
        show 8 + (j - 8) = j by omega] at this
  · show (c.slots + BitVec.ofNat 64 (16 * i)).toNat + 12 ≤ 2 ^ 64
    unfold NoWrap at hnw
    rw [ha]
    omega

omit [Host] in
theorem shl4_ofNat {i : Nat} (hi : 16 * i < 2 ^ 64) :
    BitVec.ofNat 64 i <<< 4 = BitVec.ofNat 64 (16 * i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), show (2 : Nat) ^ 4 = 16 from rfl, Nat.mul_comm]

theorem slot_match {i : Nat} (hco : c.At d1) (hi : i < c.n) {m : MachineData}
    (h14 : reg m .r14 = c.slots) (hrdi : reg m .rdi = BitVec.ofNat 64 i) :
    Match (slotEnv c i m) slotS m := by
  have hn := hco.n_le
  refine match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩
  simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, Env.ofMachine_regs,
    shiftCount, shiftMask]
  rw [show m.regs.get64 .r14 = reg m .r14 from rfl, h14,
    show m.regs.get64 .rdi = reg m .rdi from rfl, hrdi,
    show ((4#64).setWidth 8).toNat &&& 63 = 4 from rfl, shl4_ofNat (by omega),
    show (slotEnv c i m).base 0 = c.slots + BitVec.ofNat 64 (16 * i) from rfl,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

theorem slot_key {i : Nat} (hco : c.At d1) (hi : i < c.n) {m : MachineData} (hmem : m.dmem = d1) :
    (slotEnv c i m).load 0 0 8 = (c.t.slots[i]!).1.lane.toBitVec := by
  have h := wordAt_of_kword (hco.key i hi)
  rw [load_eq_wordOf, show (slotEnv c i m).base 0 = c.slots + BitVec.ofNat 64 (16 * i) from rfl,
    show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Env.ofMachine_mem0, hmem, h.2,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem slot_exp {i : Nat} (hco : c.At d1) (hi : i < c.n) {m : MachineData} (hmem : m.dmem = d1) :
    (slotEnv c i m).load 0 8 4 = BitVec.ofNat 64 (c.t.slots[i]!).2 := by
  have h := hco.exp i hi
  rw [load_eq_wordOf, show (slotEnv c i m).base 0 = c.slots + BitVec.ofNat 64 (16 * i) from rfl,
    Env.ofMachine_mem0, hmem, show BitVec.ofNat 64 8 = 8#64 from rfl, h.2]

/-- **`b13`**: the key of slot `i`. Empty: on to `b9`. Full: on to `b14`, the key in R12. -/
theorem step13 (hp : Placed code k) (hC : C.Ok) (hco : c.At d1) (hcr : CoRd C c d1) {R : MachineState → Prop}
    {i : Nat} (hi : i < c.n) {st : MachineState} (hst : In k c E bound x s d1 b13Offset st)
    (hrdi : reg st.data .rdi = BitVec.ofNat 64 i)
    (hempty : ∀ st', In k c E bound x s d1 b9Offset st' →
      (∀ r ∈ loopRegs.removeAll [.r12], reg st'.data r = reg st.data r) →
      (c.t.slots[i]!).1 = 0 → Eventually C.tr R st')
    (hfull : ∀ st', In k c E bound x s d1 b14Offset st' →
      (∀ r ∈ loopRegs.removeAll [.r12], reg st'.data r = reg st.data r) →
      (c.t.slots[i]!).1 ≠ 0 → reg st'.data .r12 = (c.t.slots[i]!).1.lane.toBitVec →
      Eventually C.tr R st') :
    Eventually C.tr R st := by
  obtain ⟨hr12, hk⟩ := p13_regs
  have hkeep := fun r hr ↦ hk r (fixed_sub_loop _ (fixed_not _ (by simp)) r hr)
  refine keep_run hC [0] (b13_in_code.trans hp.1 (List.cons_ne_nil _ _)) p13_ro
    (slot_wf hco hi hst.mem) rfl (.cons (.of_rd (by decide) fun j hj ↦ by
      rw [hst.mem, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hcr.slots _ (by omega)) .nil)
    (fun _ h ↦ by rw [p13_exit] at h; cases h) hst
    (slot_match hco hi hst.regs.r14 hrdi) rfl p13_mem ⟨_, p13_rsp, hst.regs.rsp⟩ hkeep
    (fun _ ↦ rfl) fun st' hm hpc hregs hmem hdf ↦ ?_
  have hkey := slot_key hco hi hst.mem
  have hrest : ∀ r ∈ loopRegs.removeAll [.r12], reg st'.data r = reg st.data r :=
    fun r hr ↦ (hm.regs _ _ (hk r hr)).trans rfl
  rw [p13_exit] at hpc
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low, ext, Width.bits,
    BitVec.setWidth_eq, hkey, BitVec.and_self] at hpc
  by_cases h0 : (c.t.slots[i]!).1 = 0
  · have : (c.t.slots[i]!).1.lane.toBitVec = 0#64 := by rw [h0]; rfl
    simp only [this, beq_self_eq_true, ↓reduceIte] at hpc
    exact hempty st' ⟨by rw [hpc, hp.label label_14_at, label_14_eq], hregs, hmem, hdf⟩ hrest h0
  · have : ((c.t.slots[i]!).1.lane.toBitVec == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro he
      apply h0
      exact (kOf_eq he).trans rfl
    simp only [this, Bool.false_eq_true, ↓reduceIte] at hpc
    exact hfull st' ⟨by rw [hpc, Nat.add_assoc, b13_next], hregs, hmem, hdf⟩ hrest h0
      ((hm.regs _ _ hr12).trans hkey)


/-- **`b14`**: the key in R12 against `y` in R15. Equal: on to `b16`; else to `b15`. -/
theorem step14 (hp : Placed code k) (hC : C.Ok)
    (hfr : Mapped d1 (E - 80#64) 88 ∧ NoWrap (E - 80#64) 88)
    (hfE : ∀ i < 88, C.Mine (E - 80#64 + BitVec.ofNat 64 i)) {R : MachineState → Prop}
    {st : MachineState} (hst : In k c E bound x s d1 b14Offset st)
    (heq : ∀ st', In k c E bound x s d1 b16Offset st' →
      (∀ r ∈ loopRegs, reg st'.data r = reg st.data r) → reg st.data .r12 = reg st.data .r15 →
      Eventually C.tr R st')
    (hne : ∀ st', In k c E bound x s d1 b15Offset st' →
      (∀ r ∈ loopRegs, reg st'.data r = reg st.data r) → reg st.data .r12 ≠ reg st.data .r15 →
      Eventually C.tr R st') :
    Eventually C.tr R st := by
  have hwf : (stkEnv E st.data 0).WF := stk_wf (hst.mem ▸ hfr)
  refine keep_run hC [] (b14_in_code.trans hp.1 (List.cons_ne_nil _ _)) p14_ro hwf rfl (.cons (.of_mine hfE) .nil)
    (fun _ h ↦ by rw [p14_exit] at h; cases h) hst (stk_match hst.regs.rsp) rfl p14_mem
    ⟨_, p14_rsp, ptr8 E⟩ (fun r hr ↦ p14_regs r (fixed_loop r hr)) (fun _ ↦ rfl)
    fun st' hm hpc hregs hmem hdf ↦ ?_
  have hrest : ∀ r ∈ loopRegs, reg st'.data r = reg st.data r :=
    fun r hr ↦ (hm.regs _ _ (p14_regs r hr)).trans rfl
  rw [p14_exit] at hpc
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low, Width.bits, BitVec.setWidth_eq,
    Env.ofMachine_regs] at hpc
  by_cases h : reg st.data .r12 = reg st.data .r15
  · rw [show st.data.regs.get64 .r12 = reg st.data .r12 from rfl,
      show st.data.regs.get64 .r15 = reg st.data .r15 from rfl, h] at hpc
    simp only [beq_self_eq_true, ↓reduceIte] at hpc
    exact heq st' ⟨by rw [hpc, hp.label label_13_at, label_13_eq], hregs, hmem, hdf⟩ hrest h
  · rw [show st.data.regs.get64 .r12 = reg st.data .r12 from rfl,
      show st.data.regs.get64 .r15 = reg st.data .r15 from rfl,
      (beq_eq_false_iff_ne).mpr h] at hpc
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc
    exact hne st' ⟨by rw [hpc, Nat.add_assoc, b14_next], hregs, hmem, hdf⟩ hrest h

/-- **`b15`**: the next slot, `(i + 1) mod n`; on to `b13`. -/
theorem step15 (hp : Placed code k) (hC : C.Ok) (hco : c.At d1)
    (hfr : Mapped d1 (E - 80#64) 88 ∧ NoWrap (E - 80#64) 88)
    (hfE : ∀ i < 88, C.Mine (E - 80#64 + BitVec.ofNat 64 i)) {R : MachineState → Prop}
    {i : Nat} (hi : i < c.n) {st : MachineState} (hst : In k c E bound x s d1 b15Offset st)
    (hrdi : reg st.data .rdi = BitVec.ofNat 64 i)
    (cont : ∀ st', In k c E bound x s d1 b13Offset st' →
      (∀ r ∈ loopRegs.removeAll [.rdi], reg st'.data r = reg st.data r) →
      reg st'.data .rdi = BitVec.ofNat 64 ((i + 1) % c.n) → Eventually C.tr R st') :
    Eventually C.tr R st := by
  have hwf : (stkEnv E st.data 0).WF := stk_wf (hst.mem ▸ hfr)
  obtain ⟨hr, hk⟩ := p15_regs
  have hkeep := fun r hr ↦ hk r (fixed_sub_loop _ (fixed_not _ (by simp)) r hr)
  refine keep_run hC [] (b15_in_code.trans hp.1 (List.cons_ne_nil _ _)) p15_ro hwf rfl (.cons (.of_mine hfE) .nil)
    (fun _ h ↦ by rw [p15_exit] at h; cases h) hst (stk_match hst.regs.rsp) rfl p15_mem
    ⟨_, p15_rsp, ptr8 E⟩ hkeep (fun _ ↦ rfl) fun st' hm hpc hregs hmem hdf ↦ ?_
  rw [p15_exit] at hpc
  have hn := hco.n_le
  have hn2 := hco.n_pos
  refine cont st' ⟨by rw [hpc, hp.label label_4_at, label_4_eq], hregs, hmem, hdf⟩
    (fun r hr ↦ (hm.regs _ _ (hk r hr)).trans rfl) ((hm.regs _ _ hr).trans ?_)
  simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, Env.ofMachine_regs]
  rw [show st.data.regs.get64 .rdi = reg st.data .rdi from rfl, hrdi,
    show st.data.regs.get64 .r11 = reg st.data .r11 from rfl, hst.regs.r11, hco.n_sub]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    show (1 : Nat) % 2 ^ 64 = 1 from rfl, Nat.mod_eq_of_lt (show i + 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 2 ^ c.e - 1 < 2 ^ 64 by rw [← hco.pow]; omega),
    Nat.and_two_pow_sub_one_eq_mod, ← hco.pow,
    Nat.mod_eq_of_lt (show (i + 1) % c.n < 2 ^ 64 by have := Nat.mod_lt (i + 1) (show 0 < c.n by omega); omega)]

/-- At `b17` after the probe found its key: the frame, the bound, R13 and memory as in the loop,
`r` in RDX and the flag `1` in AL. -/
structure Found (k : Nat) (E bound s : BitVec 64) (d1 : DataMem) (r : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + b17Offset)
  rsp : rspOf st.data = E - 72#64
  rbx : reg st.data .rbx = bound
  r13 : reg st.data .r13 = s
  mem : st.data.dmem = d1
  df : st.data.df = false
  rdx : reg st.data .rdx = BitVec.ofNat 64 r
  al : (reg st.data .rax).getLsbD 0 = true

/-- **`b16`**: slot `i`'s exponent `e` and `d + e` in RDX, the flag `1` in AL; on to `b17`. -/
theorem step16 (hp : Placed code k) (hC : C.Ok) (hco : c.At d1) (hcr : CoRd C c d1) {R : MachineState → Prop}
    {i d : Nat} (hi : i < c.n) {st : MachineState} (hst : In k c E bound x s d1 b16Offset st)
    (hrdi : reg st.data .rdi = BitVec.ofNat 64 i) (hrdx : reg st.data .rdx = BitVec.ofNat 64 d)
    (cont : ∀ st', Found k E bound s d1 ((c.t.slots[i]!).2 + d) st' →
      Eventually C.tr R st') :
    Eventually C.tr R st := by
  have hwf := slot_wf hco hi hst.mem
  refine run_blkRo hC [0] (b16_in_code.trans hp.1 (List.cons_ne_nil _ _)) p16_ro hwf rfl
    (.cons (.of_rd (by decide) fun j hj ↦ by
      rw [hst.mem, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hcr.slots _ (by omega)) .nil)
    (fun _ h ↦ by rw [p16_exit] at h; cases h) hst.pc (slot_match hco hi hst.regs.r14 hrdi)
    fun st' hm hpc hdf ↦ ?_
  obtain ⟨hrax, hrdx', hk⟩ := p16_regs
  have hexp := slot_exp hco hi hst.mem
  rw [p16_exit] at hpc
  refine cont st' ⟨by rw [hpc, Nat.add_assoc, b16_next], (hm.regs _ _ (hk .rsp (by simp))).trans
    hst.regs.rsp, (hm.regs _ _ (hk .rbx (by simp))).trans hst.regs.rbx,
    (hm.regs _ _ (hk .r13 (by simp))).trans hst.regs.r13,
    (hm.dmem_eq hwf p16_mem).trans hst.mem, hdf.trans hst.df, (hm.regs _ _ hrdx').trans ?_,
    ?_⟩
  · simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, Env.ofMachine_regs,
      hexp]
    rw [show st.data.regs.get64 .rdx = reg st.data .rdx from rfl, hrdx, BitVec.ofNat_add]
  · rw [show reg st'.data .rax = st'.data.regs.get64 .rax from rfl, hm.regs _ _ hrax]
    simp only [Sym.eval, BinOp.apply, low, Width.bits, BitVec.replaceLow]
    rw [BitVec.getLsbD_setWidth, BitVec.append_eq, BitVec.getLsbD_append]
    rfl

end

end ProverX64V3Clmul.Hints.FindProof
