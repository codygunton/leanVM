module

public import ProverX64V3Clmul.Hints.Dlog.Eval
public import ProverX64V3Clmul.Hints.Find.Outer
public import ProverAsm.Runtime.LibcWitness.Heap

/-!
# `bounded_dlog`'s loop blocks, one at a time

The loop over the giant steps probes the baby table's `index` (`FindProof.Co`, the same layout
`GPow::find` probes), from the head `b10` with `y` in RSI and the giant step `a` in R14:

- `DRegs`: the fixed registers, and the vector registers (`Vecs`): the giant step in XMM0, `27` in
  XMM1, the product's lookup in XMM2.
- `step10`: the home slot of `y` in RCX, the mix in R12.
- `step11`: the tag test; clear (`Index.find` misses `y`), to `b9`. `step12`: on to the probe.
- `step13`, `step14`, `step15`: the probe's slot, empty to `b9`, the key `y` to `b16`, else the
  next slot.
- `step16`: `(a << 17) | j` at `out + 16`, the flag `1` in R10; on to `b17` (`AtEnd`).
- `step9`: `a + 1` and `y · giant`; at `a + 1` the count, on to `b17`, else to the head.

Each block but `b16` writes no memory and keeps `DRegs` (`keep_run`).
-/

namespace ProverX64V3Clmul.Hints.DlogProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Execute.HintsBoundedDlog
open ProverX64V3Clmul.Runtime ProverAsm.Model.Hints LeanVM.Parameters
open ProverX64V3Clmul.Hints.FindProof (Co Co.At kOf homeOf mixB mixMul tagC tagC_eval tagBit_iff
  find_of_tag load1_of_get? toNat_off slotEnv slot_wf slot_key slot_exp shl4_ofNat kOf_eq)
open ProverAsm.Runtime.LibcWitness (wordAt_of_byteOf)
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt inRange_num)

@[expose] public section

/-- **The loop's vector registers**: the giant step's word `gw`, `27`, the product's lookup. -/
structure Vecs (gw : BitVec 64) (m : MachineData) : Prop where
  giant : lane64 (m.zmms.get512 .mm0) 0 = gw
  t27 : lane64 (m.zmms.get512 .mm1) 0 = 27#64
  sp0 : lane64 (m.zmms.get512 .mm2) 0 = BitVec.ofNat 64 Field.Inv.spillLo
  sp1 : lane64 (m.zmms.get512 .mm2) 1 = BitVec.ofNat 64 Field.Inv.spillHi

/-- **The loop's fixed registers**: RSP `sp`, the index's mask, slot count, `log2`, tags and
slots, the mix's multiplier, the `None` tag in R10, `out`, the count `G`, R13, the vectors. -/
structure DRegs (c : Co) (sp out G s gw : BitVec 64) (m : MachineData) : Prop where
  rsp : reg m .rsp = sp
  rbx : reg m .rbx = BitVec.ofNat 64 (c.n - 1)
  rax : reg m .rax = BitVec.ofNat 64 c.n
  r8 : reg m .r8 = mixMul
  r9 : reg m .r9 = BitVec.ofNat 64 c.e
  r10 : reg m .r10 = 0#64
  r11 : reg m .r11 = c.tags
  r15 : reg m .r15 = c.slots
  rdi : reg m .rdi = out
  rdx : reg m .rdx = G
  r13 : reg m .r13 = s
  vecs : Vecs gw m

/-- The registers `DRegs` names. -/
def dfixed : List Reg64 := [.rsp, .rbx, .rax, .r8, .r9, .r10, .r11, .r15, .rdi, .rdx, .r13]

/-- A state at the loop's block at offset `o`, memory `d1`. -/
structure DIn [Host] (k : Nat) (c : Co) (sp out G s gw : BitVec 64) (d1 : DataMem) (o : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + o)
  regs : DRegs c sp out G s gw st.data
  mem : st.data.dmem = d1
  df : st.data.df = false

/-- **The index's tags and slots are the run's to read** in the memory `d`. -/
structure CoRd (C : RunCfg) (c : Co) (d : DataMem) : Prop where
  tags : ∀ i < c.n, C.Rd d (c.tags + BitVec.ofNat 64 i)
  slots : ∀ i < 16 * c.n, C.Rd d (c.slots + BitVec.ofNat 64 i)

/-- **At `b17`**, about to write the result `r`: RSP, `out`, R13, the tag in R10, and memory `d1`
but `(a << 17) | j` at `out + 16` for a result. -/
structure AtEnd [Host] (k : Nat) (sp out s : BitVec 64) (d1 : DataMem) (r : Option Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b17Offset)
  rsp : reg st.data .rsp = sp
  rdi : reg st.data .rdi = out
  r13 : reg st.data .r13 = s
  df : st.data.df = false
  r10 : reg st.data .r10 = if r.isSome then 1#64 else 0#64
  same : SameOutside d1 st.data.dmem (InRange (out + 16#64) 16)
  kept : Kept d1 st.data.dmem
  val : ∀ v, r = some v → WordAt st.data.dmem (out + 16#64) 16 v

end

/-! ## The vector registers -/

public section

variable [Kraken.Labels]

theorem vecOk_atoms {m : MachineData} {rs : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64}
    {ret : BitVec 64} (r : RegMm) : VecOk (Env.ofMachine m rs vs ret) (atoms r) (m.zmms.get512 r) := by
  intro j hj
  have h8 : j < 8 := by have : AvxWidth.W512.bits = 512 := rfl; omega
  simp only [vlaneAt, atoms, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h8,
    Option.map_some, Option.getD_some, Sym.eval]
  rfl

/-- A loop state's vector registers, their lanes. -/
theorem match_vec {m : MachineData} {rs : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hm : Match (Env.ofMachine m rs vs ret) S m) :
    Match (Env.ofMachine m rs vs ret) (vecS S) m :=
  ((hm.withVReg .mm0 (vecOk_atoms _)).withVReg .mm1 (vecOk_atoms _)).withVReg .mm2 (vecOk_atoms _)

/-- A block whose result keeps the vector registers' lanes keeps `Vecs`. -/
theorem Vecs.keep {gw : BitVec 64} {m m' : MachineData} {rs : List (BitVec 64 × Nat)}
    {vs : Nat → BitVec 64} {ret : BitVec 64} {S' : SState} (h : Vecs gw m)
    (hm : Match (Env.ofMachine m rs vs ret) S' m')
    (hv : S'.vreg .mm0 = some (atoms .mm0) ∧ S'.vreg .mm1 = some (atoms .mm1) ∧
      S'.vreg .mm2 = some (atoms .mm2)) : Vecs gw m' := by
  have e : ∀ r, S'.vreg r = some (atoms r) → ∀ j < 8,
      lane64 (m'.zmms.get512 r) j = lane64 (m.zmms.get512 r) j := fun r hl j hj ↦ by
    have : AvxWidth.W512.bits = 512 := rfl
    rw [hm.vregs r _ hl j (by omega), ← vecOk_atoms (m := m) (rs := rs) (vs := vs) (ret := ret) r j
      (by omega)]
  exact ⟨(e _ hv.1 0 (by decide)).trans h.giant, (e _ hv.2.1 0 (by decide)).trans h.t27,
    (e _ hv.2.2 0 (by decide)).trans h.sp0, (e _ hv.2.2 1 (by decide)).trans h.sp1⟩

omit [Kraken.Labels] in
theorem DRegs.keep {c : Co} {sp out G s gw : BitVec 64} {m m' : MachineData}
    (h : DRegs c sp out G s gw m) (hk : ∀ r ∈ dfixed, reg m' r = reg m r) (hv : Vecs gw m') :
    DRegs c sp out G s gw m' where
  rsp := (hk .rsp (by simp [dfixed])).trans h.rsp
  rbx := (hk .rbx (by simp [dfixed])).trans h.rbx
  rax := (hk .rax (by simp [dfixed])).trans h.rax
  r8 := (hk .r8 (by simp [dfixed])).trans h.r8
  r9 := (hk .r9 (by simp [dfixed])).trans h.r9
  r10 := (hk .r10 (by simp [dfixed])).trans h.r10
  r11 := (hk .r11 (by simp [dfixed])).trans h.r11
  r15 := (hk .r15 (by simp [dfixed])).trans h.r15
  rdi := (hk .rdi (by simp [dfixed])).trans h.rdi
  rdx := (hk .rdx (by simp [dfixed])).trans h.rdx
  r13 := (hk .r13 (by simp [dfixed])).trans h.r13
  vecs := hv

/-- The loop's states without regions. -/
theorem match_loop (m : MachineData) : Match (Env.ofMachine m []) loopS m :=
  match_vec (match_ofMachine trivial trivial trivial trivial trivial)

omit [Kraken.Labels] in
theorem wf_loop (m : MachineData) : (Env.ofMachine m []).WF := Env.wf_of trivial .nil

omit [Kraken.Labels] in
/-- The fixed registers are the loop's, but none of `l`. -/
theorem dfixed_sub {l : List Reg64} (h : dfixed.all (fun r ↦ !(l.elem r)) = true) :
    ∀ r ∈ dfixed, r ∈ loopRegs.removeAll l := by
  intro r hr
  simp only [List.removeAll, List.mem_filter]
  refine ⟨?_, List.all_eq_true.mp h r hr⟩
  simp only [dfixed, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [loopRegs]

omit [Kraken.Labels] in
theorem dfixed_loop : ∀ r ∈ dfixed, r ∈ loopRegs := by
  intro r hr
  simp only [dfixed, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [loopRegs]

end

/-! ## The steps -/

public section

variable [Host] {C : RunCfg} {k : Nat} {c : Co} {sp out G s gw : BitVec 64} {d1 : DataMem}

/-- **A loop block that writes no memory and keeps `DRegs`**, from `DIn` at `o`, its symbolic state
`vecS S` matched in an environment of the state's machine. -/
theorem keep_run {ds : List Directive} {o : Nat} {S S' : SState} {ex : Exit}
    {rs : List (BitVec 64 × Nat)} {st : MachineState} {R : MachineState → Prop} (hC : C.Ok) (ro : List Nat)
    (hk : ds.IsInfixAt Host.prog (k + o))
    (hx : exec ds { vecS S with roRegions := ro } = some ({ S' with roRegions := ro }, ex) ∧ S'.roRegions = [])
    (hwf : (Env.ofMachine st.data rs).WF) (hin : C.HasAll st.data.dmem ro rs) (hex : ∀ l, ex ≠ .call l)
    (hst : DIn k c sp out G s gw d1 o st) (hm : Match (Env.ofMachine st.data rs) S st.data)
    (hmem : S'.mem = []) (hkeep : ∀ r ∈ dfixed, S'.reg r = some (.reg r))
    (hv : S'.vreg .mm0 = some (atoms .mm0) ∧ S'.vreg .mm1 = some (atoms .mm1) ∧
      S'.vreg .mm2 = some (atoms .mm2))
    (cont : ∀ st', Match (Env.ofMachine st.data rs) S' st'.data →
      PcOk (Env.ofMachine st.data rs) ex (Host.addrOf (k + o + ds.length)) st' →
      DRegs c sp out G s gw st'.data → st'.data.dmem = d1 → st'.data.df = false →
      Eventually C.tr R st') :
    Eventually C.tr R st :=
  run_blkRo hC ro hk hx hwf rfl hin (fun l h ↦ absurd h (hex l)) hst.pc (match_vec hm) fun st' hm' hpc hdf ↦
    cont st' hm' hpc
      (hst.regs.keep (fun r hr ↦ hm'.regs _ _ (hkeep r hr)) (hst.regs.vecs.keep hm' hv))
      ((hm'.dmem_eq hwf hmem).trans hst.mem) (hdf.trans hst.df)

/-- **`b10`**: the home slot of `y` in RCX, the mix in R12; on to the tag test `b11`. -/
theorem step10 (hp : Placed code k) (hC : C.Ok) (hco : c.At d1) {R : MachineState → Prop}
    {y : BitVec 64} {st : MachineState} (hst : DIn k c sp out G s gw d1 b10Offset st)
    (hy : reg st.data .rsi = y)
    (cont : ∀ st', DIn k c sp out G s gw d1 b11Offset st' →
      (∀ r ∈ loopRegs.removeAll [.rcx, .r12], reg st'.data r = reg st.data r) →
      reg st'.data .rcx = BitVec.ofNat 64 (homeOf c y) → reg st'.data .r12 = mixB y →
      Eventually C.tr R st') :
    Eventually C.tr R st := by
  obtain ⟨hrcx, hr12, hk⟩ := p10_regs
  refine keep_run (S := init []) hC [] (b10_in_code.trans hp.1 (List.cons_ne_nil _ _)) p10_ro
    (wf_loop _) .nil (fun _ h ↦ by rw [p10_exit] at h; cases h) hst
    (match_ofMachine trivial trivial trivial trivial trivial) p10_mem
    (fun r hr ↦ hk r (dfixed_sub (l := [.rcx, .r12]) rfl r hr))
    p10_vregs fun st' hm hpc hregs hmem hdf ↦ ?_
  have hlt := hco.home_lt y
  have hn := hco.n_le
  have hidx : idxD.eval (Env.ofMachine st.data []) = BitVec.ofNat 64 (homeOf c y) := by
    apply BitVec.eq_of_toNat_eq
    rw [idxD_eval hst.regs.r8 hco.e_lt (hst.regs.rbx.trans (by rw [hco.n_sub])),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Env.ofMachine_regs,
      show st.data.regs.get64 .rsi = reg st.data .rsi from rfl, hy, ← hco.home_eq]
  rw [p10_exit] at hpc
  have hc : (SBool.not (.cmp .ult .W64 idxD (.reg .rax))).eval (Env.ofMachine st.data []) = false := by
    simp only [SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, hidx, Sym.eval,
      Env.ofMachine_regs]
    rw [show st.data.regs.get64 .rax = reg st.data .rax from rfl, hst.regs.rax]
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show homeOf c y < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show c.n < 2 ^ 64 by omega), hlt, decide_true, Bool.not_true]
  simp only [PcOk, hc, Bool.false_eq_true, ↓reduceIte] at hpc
  refine cont st' ⟨by rw [hpc, Nat.add_assoc, b10_next], hregs, hmem, hdf⟩
    (fun r hr ↦ hm.regs _ _ (hk r hr)) ((hm.regs _ _ hrcx).trans hidx) ((hm.regs _ _ hr12).trans ?_)
  rw [mixD_eval hst.regs.r8]
  exact congrArg mixB hy

/-- The tag byte `i < n` of the index: its environment. -/
abbrev tagEnv (c : Co) (i : Nat) (m : MachineData) : Env :=
  Env.ofMachine m [(c.tags + BitVec.ofNat 64 i, 1)]

/-- **`b11`**: the tag test at the home slot of `y`. Clear: `Index.find` misses `y`, on to `b9`.
Set: on to `b12`. -/
theorem step11 (hp : Placed code k) (hC : C.Ok) (hco : c.At d1) (hcr : CoRd C c d1) {R : MachineState → Prop}
    {y : BitVec 64} {st : MachineState} (hst : DIn k c sp out G s gw d1 b11Offset st)
    (hrcx : reg st.data .rcx = BitVec.ofNat 64 (homeOf c y)) (hr12 : reg st.data .r12 = mixB y)
    (hmiss : ∀ st', DIn k c sp out G s gw d1 b9Offset st' →
      (∀ r ∈ loopRegs.removeAll [.rbp, .r12], reg st'.data r = reg st.data r) →
      c.t.find (kOf y) = none → Eventually C.tr R st')
    (hset : ∀ st', DIn k c sp out G s gw d1 b12Offset st' →
      (∀ r ∈ loopRegs.removeAll [.rbp, .r12], reg st'.data r = reg st.data r) →
      Eventually C.tr R st') :
    Eventually C.tr R st := by
  have hlt := hco.home_lt y
  have hn := hco.n_le
  set i := homeOf c y with hi
  have hnw := hco.tagsNW
  have htag := hco.tag i hlt
  have hwf : (tagEnv c i st.data).WF := by
    refine Env.wf_of ⟨⟨fun j hj ↦ ?_, ?_⟩, trivial⟩ (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
    · obtain rfl : j = 0 := by omega
      simp only [Env.ofMachine_mem0, hst.mem, BitVec.add_zero, htag, Option.isSome_some]
    · unfold NoWrap at hnw ⊢
      have := toNat_off (w := 1) Nat.one_pos (by rw [Nat.one_mul]; exact hnw) hlt
      rw [Nat.one_mul] at this
      show (c.tags + BitVec.ofNat 64 i).toNat + 1 ≤ 2 ^ 64
      omega
  have hbase : (tagEnv c i st.data).base 0 = c.tags + BitVec.ofNat 64 i := rfl
  have hm : Match (tagEnv c i st.data) (init [1] [] [] [] [(.bin .add .W64 (.reg .r11) (.reg .rcx), 0, 0)])
      st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩
    simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .r11 = reg st.data .r11 from rfl, hst.regs.r11,
      show st.data.regs.get64 .rcx = reg st.data .rcx from rfl, hrcx, hbase,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hk := p11_regs
  refine keep_run hC [0] (b11_in_code.trans hp.1 (List.cons_ne_nil _ _)) p11_ro hwf
    (.cons (.of_rd (by decide) fun j hj ↦ by
      obtain rfl : j = 0 := by omega
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hst.mem]
      exact hcr.tags i hlt) .nil)
    (fun _ h ↦ by rw [p11_exit] at h; cases h) hst hm p11_mem
    (fun r hr ↦ hk r (dfixed_sub (l := [.rbp, .r12]) rfl r hr))
    p11_vregs fun st' hm' hpc hregs hmem hdf ↦ ?_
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
  have hrest : ∀ r ∈ loopRegs.removeAll [.rbp, .r12], reg st'.data r = reg st.data r :=
    fun r hr ↦ hm'.regs _ _ (hk r hr)
  by_cases hset' : tagC.eval (tagEnv c i st.data) = true
  · simp only [PcOk, SBool.eval, hset', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc
    exact hset st' ⟨by rw [hpc, Nat.add_assoc, b11_next], hregs, hmem, hdf⟩ hrest
  · simp only [PcOk, SBool.eval, Bool.not_eq_true] at hset' hpc
    simp only [hset', Bool.not_false, ↓reduceIte] at hpc
    refine hmiss st' ⟨by rw [hpc, hp.label label_17_at, label_17_eq], hregs, hmem, hdf⟩ hrest
      (find_of_tag ?_)
    rw [htc] at hset'
    have := mt hiff.mpr (by simpa using hset')
    show c.t.tags[i]! &&& (ProverAsm.Model.Hints.home c.n (kOf y)).2 = 0
    rw [hco.tag_eq]
    simpa using this

/-- **`b12`**: on to the probe `b13`. -/
theorem step12 (hp : Placed code k) (hC : C.Ok) {R : MachineState → Prop} {st : MachineState}
    (hst : DIn k c sp out G s gw d1 b12Offset st)
    (cont : ∀ st', DIn k c sp out G s gw d1 b13Offset st' →
      (∀ r ∈ loopRegs, reg st'.data r = reg st.data r) → Eventually C.tr R st') :
    Eventually C.tr R st := by
  refine keep_run (S := init []) hC [] (b12_in_code.trans hp.1 (List.cons_ne_nil _ _)) p12_ro
    (wf_loop _) .nil (fun _ h ↦ by rw [p12_exit] at h; cases h) hst
    (match_ofMachine trivial trivial trivial trivial trivial) p12_mem
    (fun r hr ↦ p12_regs r (dfixed_loop r hr)) p12_vregs
    fun st' hm hpc hregs hmem hdf ↦ ?_
  rw [p12_exit] at hpc
  exact cont st' ⟨by rw [hpc, Nat.add_assoc, b12_next], hregs, hmem, hdf⟩
    fun r hr ↦ hm.regs _ _ (p12_regs r hr)

/-! ## The probe -/

theorem slot_match {i : Nat} (hco : c.At d1) (hi : i < c.n) {m : MachineData}
    (h15 : reg m .r15 = c.slots) (hrcx : reg m .rcx = BitVec.ofNat 64 i) :
    Match (slotEnv c i m) (init [12] [] [] [] [(slotA, 0, 0)]) m := by
  have hn := hco.n_le
  refine match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩
  simp only [slotA, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq,
    Env.ofMachine_regs, shiftCount, shiftMask]
  rw [show m.regs.get64 .r15 = reg m .r15 from rfl, h15,
    show m.regs.get64 .rcx = reg m .rcx from rfl, hrcx,
    show ((4#64).setWidth 8).toNat &&& 63 = 4 from rfl, shl4_ofNat (by omega),
    show (slotEnv c i m).base 0 = c.slots + BitVec.ofNat 64 (16 * i) from rfl,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **`b13`**: the key of slot `i`. Empty: on to `b9`. Full: on to `b14`, the key in R12. -/
theorem step13 (hp : Placed code k) (hC : C.Ok) (hco : c.At d1) (hcr : CoRd C c d1) {R : MachineState → Prop}
    {i : Nat} (hi : i < c.n) {st : MachineState} (hst : DIn k c sp out G s gw d1 b13Offset st)
    (hrcx : reg st.data .rcx = BitVec.ofNat 64 i)
    (hempty : ∀ st', DIn k c sp out G s gw d1 b9Offset st' →
      (∀ r ∈ loopRegs.removeAll [.r12], reg st'.data r = reg st.data r) →
      (c.t.slots[i]!).1 = 0 → Eventually C.tr R st')
    (hfull : ∀ st', DIn k c sp out G s gw d1 b14Offset st' →
      (∀ r ∈ loopRegs.removeAll [.r12], reg st'.data r = reg st.data r) →
      (c.t.slots[i]!).1 ≠ 0 → reg st'.data .r12 = (c.t.slots[i]!).1.lane.toBitVec →
      Eventually C.tr R st') :
    Eventually C.tr R st := by
  obtain ⟨hr12, hk⟩ := p13_regs
  refine keep_run hC [0] (b13_in_code.trans hp.1 (List.cons_ne_nil _ _)) p13_ro
    (slot_wf hco hi hst.mem) (.cons (.of_rd (by decide) fun j hj ↦ by
      rw [hst.mem, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hcr.slots _ (by omega)) .nil) (fun _ h ↦ by rw [p13_exit] at h; cases h) hst
    (slot_match hco hi hst.regs.r15 hrcx) p13_mem
    (fun r hr ↦ hk r (dfixed_sub (l := [.r12]) rfl r hr)) p13_vregs
    fun st' hm hpc hregs hmem hdf ↦ ?_
  have hkey := slot_key hco hi hst.mem
  have hrest : ∀ r ∈ loopRegs.removeAll [.r12], reg st'.data r = reg st.data r :=
    fun r hr ↦ hm.regs _ _ (hk r hr)
  rw [p13_exit] at hpc
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low, ext, Width.bits,
    BitVec.setWidth_eq, hkey, BitVec.and_self] at hpc
  by_cases h0 : (c.t.slots[i]!).1 = 0
  · have : (c.t.slots[i]!).1.lane.toBitVec = 0#64 := by rw [h0]; rfl
    simp only [this, beq_self_eq_true, ↓reduceIte] at hpc
    exact hempty st' ⟨by rw [hpc, hp.label label_17_at, label_17_eq], hregs, hmem, hdf⟩ hrest h0
  · have : ((c.t.slots[i]!).1.lane.toBitVec == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro he
      exact h0 ((kOf_eq he).trans rfl)
    simp only [this, Bool.false_eq_true, ↓reduceIte] at hpc
    exact hfull st' ⟨by rw [hpc, Nat.add_assoc, b13_next], hregs, hmem, hdf⟩ hrest h0
      ((hm.regs _ _ hr12).trans hkey)

/-- **`b14`**: the key in R12 against `y` in RSI. Equal: on to `b16`; else to `b15`. -/
theorem step14 (hp : Placed code k) (hC : C.Ok) {R : MachineState → Prop} {st : MachineState}
    (hst : DIn k c sp out G s gw d1 b14Offset st)
    (heq : ∀ st', DIn k c sp out G s gw d1 b16Offset st' →
      (∀ r ∈ loopRegs, reg st'.data r = reg st.data r) → reg st.data .r12 = reg st.data .rsi →
      Eventually C.tr R st')
    (hne : ∀ st', DIn k c sp out G s gw d1 b15Offset st' →
      (∀ r ∈ loopRegs, reg st'.data r = reg st.data r) → reg st.data .r12 ≠ reg st.data .rsi →
      Eventually C.tr R st') :
    Eventually C.tr R st := by
  refine keep_run (S := init []) hC [] (b14_in_code.trans hp.1 (List.cons_ne_nil _ _)) p14_ro
    (wf_loop _) .nil (fun _ h ↦ by rw [p14_exit] at h; cases h) hst
    (match_ofMachine trivial trivial trivial trivial trivial) p14_mem
    (fun r hr ↦ p14_regs r (dfixed_loop r hr)) p14_vregs
    fun st' hm hpc hregs hmem hdf ↦ ?_
  have hrest : ∀ r ∈ loopRegs, reg st'.data r = reg st.data r :=
    fun r hr ↦ hm.regs _ _ (p14_regs r hr)
  rw [p14_exit] at hpc
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low, Width.bits, BitVec.setWidth_eq,
    Env.ofMachine_regs] at hpc
  by_cases h : reg st.data .r12 = reg st.data .rsi
  · rw [show st.data.regs.get64 .r12 = reg st.data .r12 from rfl,
      show st.data.regs.get64 .rsi = reg st.data .rsi from rfl, h] at hpc
    simp only [beq_self_eq_true, ↓reduceIte] at hpc
    exact heq st' ⟨by rw [hpc, hp.label label_15_at, label_15_eq], hregs, hmem, hdf⟩ hrest h
  · rw [show st.data.regs.get64 .r12 = reg st.data .r12 from rfl,
      show st.data.regs.get64 .rsi = reg st.data .rsi from rfl, (beq_eq_false_iff_ne).mpr h] at hpc
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc
    exact hne st' ⟨by rw [hpc, Nat.add_assoc, b14_next], hregs, hmem, hdf⟩ hrest h

/-- **`b15`**: the next slot, `(i + 1) mod n`; on to `b13`. -/
theorem step15 (hp : Placed code k) (hC : C.Ok) (hco : c.At d1) {R : MachineState → Prop}
    {i : Nat} (hi : i < c.n) {st : MachineState} (hst : DIn k c sp out G s gw d1 b15Offset st)
    (hrcx : reg st.data .rcx = BitVec.ofNat 64 i)
    (cont : ∀ st', DIn k c sp out G s gw d1 b13Offset st' →
      (∀ r ∈ loopRegs.removeAll [.rcx], reg st'.data r = reg st.data r) →
      reg st'.data .rcx = BitVec.ofNat 64 ((i + 1) % c.n) → Eventually C.tr R st') :
    Eventually C.tr R st := by
  obtain ⟨hr, hk⟩ := p15_regs
  refine keep_run (S := init []) hC [] (b15_in_code.trans hp.1 (List.cons_ne_nil _ _)) p15_ro
    (wf_loop _) .nil (fun _ h ↦ by rw [p15_exit] at h; cases h) hst
    (match_ofMachine trivial trivial trivial trivial trivial) p15_mem
    (fun r hr ↦ hk r (dfixed_sub (l := [.rcx]) rfl r hr)) p15_vregs
    fun st' hm hpc hregs hmem hdf ↦ ?_
  rw [p15_exit] at hpc
  have hn := hco.n_le
  have hn2 := hco.n_pos
  refine cont st' ⟨by rw [hpc, hp.label label_6_at, label_6_eq], hregs, hmem, hdf⟩
    (fun r hr ↦ hm.regs _ _ (hk r hr)) ((hm.regs _ _ hr).trans ?_)
  simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, Env.ofMachine_regs]
  rw [show st.data.regs.get64 .rcx = reg st.data .rcx from rfl, hrcx,
    show st.data.regs.get64 .rbx = reg st.data .rbx from rfl, hst.regs.rbx, hco.n_sub]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    show (1 : Nat) % 2 ^ 64 = 1 from rfl, Nat.mod_eq_of_lt (show i + 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 2 ^ c.e - 1 < 2 ^ 64 by rw [← hco.pow]; omega),
    Nat.and_two_pow_sub_one_eq_mod, ← hco.pow,
    Nat.mod_eq_of_lt (show (i + 1) % c.n < 2 ^ 64 by
      have := Nat.mod_lt (i + 1) (show 0 < c.n by omega); omega)]

/-- **`b16`**: slot `i`'s exponent `j` and `(a << 17) | j` at `out + 16`, the flag `1` in R10; on to
`b17`. `out`'s 32 bytes are mapped and apart from the slots. -/
theorem step16 (hp : Placed code k) (hC : C.Ok) (hco : c.At d1) (hcr : CoRd C c d1) {R : MachineState → Prop}
    {i a : Nat} (hi : i < c.n) (ha : a < 2 ^ 64) (homap : Mapped d1 out 32) (hom : ∀ q, InRange out 32 q → C.Mine q) (honw : NoWrap out 32)
    (hoap : Apart out 32 c.slots (16 * c.n)) {st : MachineState}
    (hst : DIn k c sp out G s gw d1 b16Offset st) (hrcx : reg st.data .rcx = BitVec.ofNat 64 i)
    (hr14 : reg st.data .r14 = BitVec.ofNat 64 a)
    (cont : ∀ st', AtEnd k sp out s d1 (some ((a <<< 17) ||| (c.t.slots[i]!).2)) st' →
      Eventually C.tr R st') :
    Eventually C.tr R st := by
  have hn := hco.n_le
  have hsnw := hco.slotsNW
  have ha16 := toNat_off (w := 16) (by decide) hsnw hi
  set env := Env.ofMachine st.data [(c.slots + BitVec.ofNat 64 (16 * i), 12), (out, 32)] with henv
  have hswf := slot_wf hco hi hst.mem
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨fun j hj ↦ hswf.mapped 0 _ _ rfl j hj, hswf.noWrap 0 _ _ rfl⟩,
      ⟨by show Mapped st.data.dmem out 32; rw [hst.mem]; exact homap, honw⟩, trivial⟩
      (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    rw [List.mem_singleton] at he; subst he
    unfold Apart at hoap ⊢
    simp only
    rw [ha16]
    omega
  have hm : Match env foundS st.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg st.data .rdi = out + BitVec.ofInt 64 0
      rw [hst.regs.rdi, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · exact (slot_match hco hi hst.regs.r15 hrcx).aliases slotA 0 0 rfl
  refine run_blkRo hC [0] (b16_in_code.trans hp.1 (List.cons_ne_nil _ _)) p16_ro hwf rfl
    (.cons (.of_rd (by decide) fun j hj ↦ by
      rw [hst.mem, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hcr.slots _ (by omega)) (.cons (.of_mine fun j hj ↦ hom _ (inRange_off0 hj)) .nil))
    (fun _ h ↦ by rw [p16_exit] at h; cases h) hst.pc hm fun st' hm' hpc hdf ↦ ?_
  rw [p16_exit] at hpc
  obtain ⟨hr10, hrdi, hk⟩ := p16_regs
  -- The slot's exponent, below `2 ^ 32`.
  have hexp : env.load 0 8 4 = BitVec.ofNat 64 (c.t.slots[i]!).2 := slot_exp hco hi hst.mem
  have hjlt : (c.t.slots[i]!).2 < 2 ^ 64 := by
    have := (hco.exp i hi).2
    have := ProverX64V3Clmul.Pool.GPowers.wordOf_lt d1 (c.slots + BitVec.ofNat 64 (16 * i) + 8#64) 4
    omega
  have hb1 : env.regions[1]? = some (out, 32) := rfl
  have hw16 : WordAt st'.data.dmem (out + BitVec.ofNat 64 16) 8
      ((BitVec.ofNat 64 a <<< 17) ||| BitVec.ofNat 64 (c.t.slots[i]!).2).toNat := by
    have := wordAt_of_byteOf (hm'.bytesAt_write hb1 (o := 16) (n := 8) (by decide)
      (v := .bin .or .W64 (.bin .shl .W64 (.reg .r14) (.lit 17)) (.load 0 8 4))
      (by rw [p16_mem]; decide))
    have e : (Sym.bin .or .W64 (.bin .shl .W64 (.reg .r14) (.lit 17)) (.load 0 8 4)).eval env =
        (BitVec.ofNat 64 a <<< 17) ||| BitVec.ofNat 64 (c.t.slots[i]!).2 := by
      simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, shiftCount,
        shiftMask, hexp]
      rw [show env.regs .r14 = reg st.data .r14 from rfl, hr14]
      rfl
    rwa [e] at this
  have hw24 : WordAt st'.data.dmem (out + BitVec.ofNat 64 24) 8 (BitVec.ofNat 64 a >>> 47).toNat := by
    have := wordAt_of_byteOf (hm'.bytesAt_write hb1 (o := 24) (n := 8) (by decide)
      (v := .bin .shr .W64 (.reg .r14) (.lit 47)) (by rw [p16_mem]; decide))
    have e : (Sym.bin .shr .W64 (.reg .r14) (.lit 47)).eval env = BitVec.ofNat 64 a >>> 47 := by
      simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, shiftCount,
        shiftMask]
      rw [show env.regs .r14 = reg st.data .r14 from rfl, hr14]
      rfl
    rwa [e] at this
  have hout16 : out + BitVec.ofNat 64 16 = out + 16#64 := rfl
  have hout24 : out + BitVec.ofNat 64 24 = out + 16#64 + 8#64 := by
    rw [BitVec.add_assoc]; rfl
  refine cont st' ⟨by rw [hpc, Nat.add_assoc, b16_next], ?_, ?_, ?_, hdf.trans hst.df, ?_, ?_, ?_, ?_⟩
  · exact (hm'.regs _ _ (hk .rsp (by simp))).trans hst.regs.rsp
  · exact (hm'.regs _ _ hrdi).trans (by
      show out + BitVec.ofInt 64 0 = out
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
  · exact (hm'.regs _ _ (hk .r13 (by simp))).trans hst.regs.r13
  · show st'.data.regs.get64 .r10 = _
    rw [hm'.regs _ _ hr10]
    rfl
  · -- Memory is `d1` but at `out + 16` to `out + 32`.
    intro q hq
    rw [← hst.mem]
    refine hm'.get?_mem0 hwf fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [p16_mem] at hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    have hwr : w.r = 1 ∧ 16 ≤ w.off ∧ w.off + w.n ≤ 32 := by
      rcases hw' with rfl | rfl <;> simp
    rw [hwr.1, hb1] at hbs
    cases hbs
    unfold NoWrap at honw
    rw [inRange_num (show (out + 16#64).toNat = out.toNat + 16 by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, toNat_add_of_lt (by omega)]) (by omega)]
    omega
  · exact fun p hp ↦ by
      have := hm'.kept hwf p (by rw [Env.ofMachine_mem0, hst.mem]; exact hp)
      exact this
  · intro v hv
    cases hv
    have := wordAt16_of (hout16 ▸ hw16) (hout24 ▸ hw24)
    rwa [result_eq a _ ha hjlt] at this

/-! ## The giant step -/

/-- **`b9`**: `a + 1` and `y · giant`; at `a + 1` the count `G` on to `b17`, else to the head. -/
theorem step9 (hp : Placed code k) (hC : C.Ok) {R : MachineState → Prop} {a : Nat}
    {y : BitVec 64} {st : MachineState} (hst : DIn k c sp out G s gw d1 b9Offset st)
    (hr14 : reg st.data .r14 = BitVec.ofNat 64 a) (hy : reg st.data .rsi = y) (haG : a < G.toNat)
    (hhead : ∀ st', DIn k c sp out G s gw d1 b10Offset st' →
      reg st'.data .r14 = BitVec.ofNat 64 (a + 1) →
      reg st'.data .rsi = ProverAsm.FieldE.mul64 y gw → a + 1 < G.toNat →
      Eventually C.tr R st')
    (hend : ∀ st', AtEnd k sp out s d1 none st' → a + 1 = G.toNat →
      Eventually C.tr R st') :
    Eventually C.tr R st := by
  obtain ⟨hr14', hrsi', hk⟩ := p9_regs
  refine keep_run (S := init []) hC [] (b9_in_code.trans hp.1 (List.cons_ne_nil _ _)) p9_ro
    (wf_loop _) .nil (fun _ h ↦ by rw [p9_exit] at h; cases h) hst
    (match_ofMachine trivial trivial trivial trivial trivial) p9_mem
    (fun r hr ↦ hk r (dfixed_sub (l := [.rsi, .r14]) rfl r hr))
    p9_vregs fun st' hm hpc hregs hmem hdf ↦ ?_
  have hGlt := G.isLt
  have hna : (BitVec.ofNat 64 a + 1#64) = BitVec.ofNat 64 (a + 1) := by
    rw [BitVec.ofNat_add]
  have hc : (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .r14) (.lit 1)) (.reg .rdx)).eval
      (Env.ofMachine st.data []) = decide (a + 1 = G.toNat) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits,
      BitVec.setWidth_eq, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .r14 = reg st.data .r14 from rfl, hr14,
      show st.data.regs.get64 .rdx = reg st.data .rdx from rfl, hst.regs.rdx,
      show BitVec.ofNat 64 1 = 1#64 from rfl, hna]
    by_cases h : a + 1 = G.toNat
    · simp only [h, decide_true, beq_iff_eq]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
      intro he
      have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact h this
  rw [p9_exit] at hpc
  simp only [PcOk, hc] at hpc
  by_cases hG : a + 1 = G.toNat
  · simp only [hG, decide_true, ↓reduceIte] at hpc
    refine hend st' ⟨by rw [hpc, hp.label label_16_at, label_16_eq], hregs.rsp, hregs.rdi,
      hregs.r13, hdf, by rw [hregs.r10]; rfl, fun q _ ↦ by rw [hmem], fun q hq ↦ by rw [hmem]; exact hq,
      fun _ h ↦ by cases h⟩ hG
  · simp only [hG, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc
    refine hhead st' ⟨by rw [hpc, Nat.add_assoc, b9_next], hregs, hmem, hdf⟩
      ((hm.regs _ _ hr14').trans ?_) ((hm.regs _ _ hrsi').trans ?_) (by omega)
    · simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, Env.ofMachine_regs]
      rw [show st.data.regs.get64 .r14 = reg st.data .r14 from rfl, hr14]
      exact hna
    · rw [mulV_eval (env := Env.ofMachine st.data []) hst.regs.vecs.t27
        (vecOk_spill (env := Env.ofMachine st.data []) hst.regs.vecs.sp0 hst.regs.vecs.sp1)]
      simp only [Sym.eval, Env.ofMachine_regs]
      rw [show st.data.regs.get64 .rsi = reg st.data .rsi from rfl, hy]
      exact congrArg _ hst.regs.vecs.giant

end

end ProverX64V3Clmul.Hints.DlogProof
