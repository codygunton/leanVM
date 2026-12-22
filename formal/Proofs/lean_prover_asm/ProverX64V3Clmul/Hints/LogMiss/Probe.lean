module

public import ProverX64V3Clmul.Hints.LogMiss.Pow
public import ProverX64V3Clmul.Hints.Find.Outer

/-!
# `GPow::log_miss`: the probe of `index` for `g^k` (`b5` to `b10`)

From `b5` with `y = g^k` in RSI and its home slot in RDI: the tag test (`b5`), the slot count's
check (`b6`), the slots' block (`b7`), then the probe loop `b8`-`b10` (`FindProof.probe_loop`). A
clear tag or an empty slot: `Index.find` misses `y`, on to the insertion `b12`; the key `y`: on to
`b14`.
-/

namespace ProverX64V3Clmul.Hints.LogMissProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr LeanVM.Parameters ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.GPowLogMiss ProverX64V3Clmul.Calib ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.LibcWitness (load_of_wordAt)

public section

variable [Host] {k : Nat} {c : Call}

/-- The fixed registers of the probe: RSI `y`, RCX the mask, RDX. -/
structure PRegs (c : Call) (h : GPowHdr) (t : GPow) (y dx : BitVec 64) (m : MachineData) : Prop where
  rsi : reg m .rsi = y
  rcx : reg m .rcx = BitVec.ofNat 64 ((idxOf h t).n - 1)
  rdx : reg m .rdx = dx

omit [Host] in
theorem PRegs.keep {h : GPowHdr} {t : GPow} {y dx : BitVec 64} {m m' : MachineData}
    (P : PRegs c h t y dx m) (hk : ∀ r ∈ [Reg64.rsi, .rcx, .rdx], reg m' r = reg m r) :
    PRegs c h t y dx m' :=
  ⟨(hk .rsi (by simp)).trans P.rsi, (hk .rcx (by simp)).trans P.rcx, (hk .rdx (by simp)).trans P.rdx⟩

omit [Host] in
/-- The registers a block keeps, from its `regs16` lemma. -/
theorem keepOf {m m' : MachineData} {l : List Reg64} (hk : ∀ r ∈ regs16.removeAll l, reg m' r = reg m r)
    (r : Reg64) (h1 : l.elem r = false) : reg m' r = reg m r :=
  hk r (mem_rm (by cases r <;> simp [regs16]) h1)

/-- A block without regions, from an `At` state: the state after it, its registers, memory equal. -/
theorem run_plain {ds : List Directive} {o : Nat} {S' : SState} {ex : Exit} {σ : RtState}
    {h : GPowHdr} {t : GPow} {tb : Option GPowHdr} {st : MachineState} {R : MachineState → Prop}
    (hdk : DfKept) (hk : ds.IsInfixAt Host.prog (k + o)) (hx : exec ds (init []) = some (S', ex))
    (hex : ∀ l, ex ≠ .call l) (hst : At k c σ h t tb o st) (hmem : S'.mem = [])
    (cont : ∀ st', PcOk (Env.ofMachine st.data []) ex (Host.addrOf (k + o + ds.length)) st' →
      (∀ r v, S'.reg r = some v → reg st'.data r = v.eval (Env.ofMachine st.data [])) →
      st'.data.dmem = st.data.dmem → st'.data.df = st.data.df → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  FindProof.run_block hdk hk hx (Env.wf_of (env := Env.ofMachine st.data []) trivial .nil)
    (fun l h ↦ absurd h (hex l)) hst.pc
    (match_ofMachine trivial trivial trivial trivial trivial) fun st' hm hpc hdf ↦
      cont st' hpc (fun r v hv ↦ hm.regs r v hv)
        (hm.dmem_eq (Env.wf_of (env := Env.ofMachine st.data []) trivial .nil) hmem) hdf

/-- The probe loop's state at `b8`, offset `j` from the home slot of `y`. -/
structure PLoop (k : Nat) (c : Call) (σ : RtState) (h : GPowHdr) (t : GPow) (tb : Option GPowHdr)
    (y dx : BitVec 64) (j : Nat) (st : MachineState) : Prop where
  at_ : At k c σ h t tb b8Offset st
  regs : PRegs c h t y dx st.data
  rax : reg st.data .rax = (idxOf h t).slots
  rdi : reg st.data .rdi = BitVec.ofNat 64 ((FindProof.homeOf (idxOf h t) y + j) % (idxOf h t).n)

/-- **The probe from `b6`**: the slot count's check, the slots' block, the loop. -/
theorem probe6 (hp : Placed code k) (hdk : DfKept) (C : Ctx c) {σ : RtState} {h : GPowHdr}
    {t : GPow} {tb : Option GPowHdr} {R : MachineState → Prop}
    {y dx : BitVec 64} {st : MachineState} (hst : At k c σ h t tb b6Offset st)
    (P : PRegs c h t y dx st.data)
    (hrdi : reg st.data .rdi = BitVec.ofNat 64 (FindProof.homeOf (idxOf h t) y))
    (hr8 : reg st.data .r8 = BitVec.ofNat 64 (idxOf h t).n)
    (hmiss : ∀ st', At k c σ h t tb b12Offset st' → PRegs c h t y dx st'.data →
      t.index.find (FindProof.kOf y) = none → Eventually (step1 Host.exe) R st')
    (hfound : ∀ st', At k c σ h t tb b14Offset st' → reg st'.data .rdx = dx →
      (t.index.find (FindProof.kOf y)).isSome → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have cr := hst.cr
  have hco := idx_at cr
  have hnle := hco.n_le
  have hn2 := hco.n_pos
  set ci := idxOf h t with hci
  have hanw := C.a_noWrap
  unfold NoWrap at hanw
  have hall : ∀ r ∈ [Reg64.rsp, .rbx, .r12, .r13], r ∈ regs16 := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [regs16]
  have hP : ∀ r ∈ [Reg64.rsi, .rcx, .rdx], r ∈ regs16 := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp [regs16]
  -- `b6`: the slot count is not zero.
  refine run_plain hdk (b6_in_code.trans hp.1 (List.cons_ne_nil _ _)) p6.run
    (fun _ h ↦ by rw [p6_exit] at h; cases h) hst p6_mem fun st6 hpc6 hr6 hd6 hdf6 ↦ ?_
  have hk6 : ∀ r ∈ regs16, reg st6.data r = reg st.data r := fun r hr ↦ hr6 _ _ (p6_regs r hr)
  rw [p6_exit] at hpc6
  have hc6 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r8) (.reg .r8)) (.lit 0)).eval
      (Env.ofMachine st.data []) = false := by
    show (CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .r8) (reg st.data .r8))
      (BitVec.ofNat 64 0)) = false
    rw [hr8]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_eq_false_iff_ne]
    intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    omega
  simp only [PcOk, hc6, Bool.false_eq_true, ↓reduceIte] at hpc6
  have hat6 : At k c σ h t tb b7Offset st6 :=
    At.keep C hst (by rw [hpc6, Nat.add_assoc, b6_next]) (fun r hr ↦ hk6 r (hall r hr)) hdf6 hd6
  -- `b7`: the slots' block.
  have hwf7 := gp_wf (vs := fun _ ↦ 0) (ret := 0) C hat6.cr (n := 136) (by decide)
  have hm7 : Match (Env.ofMachine st6.data [(c.a, 136)]) gpS st6.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩
    show reg st6.data .rbx = c.a + BitVec.ofInt 64 0
    rw [hat6.rbx, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine FindProof.run_block hdk (b7_in_code.trans hp.1 (List.cons_ne_nil _ _)) p7.run hwf7
    (fun _ h ↦ by rw [p7_exit] at h; cases h) hat6.pc hm7 fun st7 hm7' hpc7 hdf7 ↦ ?_
  obtain ⟨hrax7, hk7⟩ := p7_regs
  have hk7' : ∀ r ∈ regs16.removeAll [.rax], reg st7.data r = reg st6.data r :=
    fun r hr ↦ hm7'.regs _ _ (hk7 r hr)
  have hd7 : st7.data.dmem = st6.data.dmem := hm7'.dmem_eq hwf7 p7_mem
  rw [p7_exit] at hpc7
  simp only [PcOk] at hpc7
  have l32 : (Env.ofMachine st6.data [(c.a, 136)]).load 0 32 8 = ci.slots := by
    have hw := hat6.cr.gp.2.2.2.1.1.2.1
    rw [FindProof.add_ofNat_add'] at hw
    rw [load_of_wordAt (env := Env.ofMachine st6.data [(c.a, 136)]) (r := 0) (off := 32) hw,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  have hat7 : At k c σ h t tb b8Offset st7 :=
    At.keep C hat6 (by rw [hpc7, Nat.add_assoc, b7_next])
      (fun r hr ↦ keepOf hk7' r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> rfl)) hdf7 hd7
  have P7 : PRegs c h t y dx st7.data := P.keep fun r hr ↦ by
    rw [keepOf hk7' r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> rfl), hk6 r (hP r hr)]
  have L0 : PLoop k c σ h t tb y dx 0 st7 := ⟨hat7, P7, (hm7'.regs _ _ hrax7).trans l32, by
    rw [keepOf hk7' .rdi rfl, hk6 .rdi (by simp [regs16]), hrdi, Nat.add_zero,
      Nat.mod_eq_of_lt (hco.home_lt y)]⟩
  -- The loop.
  refine FindProof.probe_loop hco.wf (y := y) (PLoop k c σ h t tb y dx) (fun j st P hj hfull next ↦ ?_) L0
  set q := (FindProof.homeOf ci y + j) % ci.n with hq
  have hqlt : q < ci.n := Nat.mod_lt _ (by omega)
  -- `b8`: the slot's key.
  have hco' := idx_at P.at_.cr
  have Prdi : reg st.data .rdi = BitVec.ofNat 64 q := P.rdi
  have Prax : reg st.data .rax = ci.slots := P.rax
  have hwf8 := FindProof.slot_wf hco' hqlt (m := st.data) rfl
  have hm8 : Match (FindProof.slotEnv ci q st.data) slotS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩
    simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, Env.ofMachine_regs,
      shiftCount, shiftMask]
    rw [show st.data.regs.get64 .rax = reg st.data .rax from rfl, Prax,
      show st.data.regs.get64 .rdi = reg st.data .rdi from rfl, Prdi,
      show ((4#64).setWidth 8).toNat &&& 63 = 4 from rfl, FindProof.shl4_ofNat (by omega),
      show (FindProof.slotEnv ci q st.data).base 0 = ci.slots + BitVec.ofNat 64 (16 * q) from rfl,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine FindProof.run_block hdk (b8_in_code.trans hp.1 (List.cons_ne_nil _ _)) p8.run hwf8
    (fun _ h ↦ by rw [p8_exit] at h; cases h) P.at_.pc hm8 fun st8 hm8' hpc8 hdf8 ↦ ?_
  obtain ⟨hr88, hk8⟩ := p8_regs
  have hk8' : ∀ r ∈ regs16.removeAll [.r8], reg st8.data r = reg st.data r :=
    fun r hr ↦ hm8'.regs _ _ (hk8 r hr)
  have hd8 : st8.data.dmem = st.data.dmem := hm8'.dmem_eq hwf8 p8_mem
  have hkey := FindProof.slot_key hco' hqlt (m := st.data) rfl
  rw [p8_exit] at hpc8
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low, ext, Width.bits,
    BitVec.setWidth_eq, hkey, BitVec.and_self] at hpc8
  rw [← hci] at hpc8
  have hkeep8 : ∀ r ∈ [Reg64.rsp, .rbx, .r12, .r13], reg st8.data r = reg st.data r := fun r hr ↦
    keepOf hk8' r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                      rcases hr with rfl | rfl | rfl | rfl <;> rfl)
  have P8 : PRegs c h t y dx st8.data := P.regs.keep fun r hr ↦ keepOf hk8' r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> rfl)
  by_cases h0 : (ci.t.slots[q]!).1 = 0
  · -- An empty slot: `y` missed.
    have : (ci.t.slots[q]!).1.lane.toBitVec = 0#64 := by rw [h0]; rfl
    simp only [this, beq_self_eq_true, ↓reduceIte] at hpc8
    rw [hp.label label_13_at, label_13_eq] at hpc8
    exact hmiss st8 (At.keep C P.at_ hpc8 hkeep8 hdf8 hd8) P8
      (FindProof.find_of_empty hco.wf hj hfull h0)
  have hne0 : ((ci.t.slots[q]!).1.lane.toBitVec == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro he
    exact h0 ((FindProof.kOf_eq he).trans rfl)
  simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hpc8
  have hat8 : At k c σ h t tb b9Offset st8 :=
    At.keep C P.at_ (by rw [hpc8, Nat.add_assoc, b8_next]) hkeep8 hdf8 hd8
  have h88 : reg st8.data .r8 = (ci.t.slots[q]!).1.lane.toBitVec := (hm8'.regs _ _ hr88).trans hkey
  -- `b9`: the key against `y`.
  refine run_plain hdk (b9_in_code.trans hp.1 (List.cons_ne_nil _ _)) p9.run
    (fun _ h ↦ by rw [p9_exit] at h; cases h) hat8 p9_mem fun st9 hpc9 hr9 hd9 hdf9 ↦ ?_
  have hk9 : ∀ r ∈ regs16, reg st9.data r = reg st8.data r := fun r hr ↦ hr9 _ _ (p9_regs r hr)
  rw [p9_exit] at hpc9
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low_W64, Env.ofMachine_regs] at hpc9
  rw [show st8.data.regs.get64 .r8 = reg st8.data .r8 from rfl, h88,
    show st8.data.regs.get64 .rsi = reg st8.data .rsi from rfl, P8.rsi] at hpc9
  by_cases heq : (ci.t.slots[q]!).1.lane.toBitVec = y
  · -- The key `y`: found.
    simp only [heq, beq_self_eq_true, ↓reduceIte] at hpc9
    rw [hp.label label_14_at, label_14_eq] at hpc9
    have hy : (ci.t.slots[q]!).1 = FindProof.kOf y := FindProof.kOf_eq heq
    have hfind := FindProof.find_of_found hco.wf (fun h ↦ h0 (hy.trans h))
      (hy ▸ FindProof.slot_some hqlt)
    refine hfound st9 (At.keep C hat8 hpc9 (fun r hr ↦ hk9 r (hall r hr)) hdf9 hd9)
      ((hk9 .rdx (by simp [regs16])).trans P8.rdx) (by
        show (ci.t.find (FindProof.kOf y)).isSome = true
        rw [hfind]; rfl)
  · simp only [(beq_eq_false_iff_ne).mpr heq, Bool.false_eq_true, ↓reduceIte] at hpc9
    have hat9 : At k c σ h t tb b10Offset st9 :=
      At.keep C hat8 (by rw [hpc9, Nat.add_assoc, b9_next]) (fun r hr ↦ hk9 r (hall r hr)) hdf9 hd9
    have P9 : PRegs c h t y dx st9.data := P8.keep fun r hr ↦ hk9 r (hP r hr)
    -- `b10`: the next slot.
    refine run_plain hdk (b10_in_code.trans hp.1 (List.cons_ne_nil _ _)) p10.run
      (fun _ h ↦ by rw [p10_exit] at h; cases h) hat9 p10_mem fun st10 hpc10 hr10 hd10 hdf10 ↦ ?_
    obtain ⟨hrdi10, hk10⟩ := p10_regs
    have hk10' : ∀ r ∈ regs16.removeAll [.rdi], reg st10.data r = reg st9.data r :=
      fun r hr ↦ hr10 _ _ (hk10 r hr)
    rw [p10_exit] at hpc10
    simp only [PcOk] at hpc10
    rw [hp.label label_10_at, label_10_eq] at hpc10
    have hne' : (ci.t.slots[q]!).1 ≠ FindProof.kOf y := fun h ↦
      heq ((congrArg (fun a : K ↦ a.lane.toBitVec) h).trans (UInt64.toBitVec_ofBitVec y))
    refine next st10 h0 hne' ⟨At.keep C hat9 hpc10 (fun r hr ↦ keepOf hk10' r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> rfl)) hdf10 hd10,
      P9.keep fun r hr ↦ keepOf hk10' r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> rfl),
      by rw [keepOf hk10' .rax rfl, hk9 .rax (by simp [regs16]),
        keepOf hk8' .rax rfl]; exact Prax, ?_⟩
    rw [hr10 _ _ hrdi10]
    simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, Env.ofMachine_regs]
    rw [show st9.data.regs.get64 .rdi = reg st9.data .rdi from rfl, hk9 .rdi (by simp [regs16]),
      keepOf hk8' .rdi rfl, Prdi,
      show st9.data.regs.get64 .rcx = reg st9.data .rcx from rfl, P9.rcx, hco.n_sub]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show q < 2 ^ 64 by omega),
      show (1 : Nat) % 2 ^ 64 = 1 from rfl, Nat.mod_eq_of_lt (show q + 1 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 2 ^ ci.e - 1 < 2 ^ 64 by rw [← hco.pow]; omega),
      Nat.and_two_pow_sub_one_eq_mod, ← hco.pow,
      Nat.mod_eq_of_lt (show (FindProof.homeOf ci y + (j + 1)) % ci.n < 2 ^ 64 by
        have := Nat.mod_lt (FindProof.homeOf ci y + (j + 1)) (show 0 < ci.n by omega); omega), hq,
      Nat.mod_add_mod, Nat.add_assoc]

/-- **The probe**, from `b5`: on to `b12` with `y` missed, or to `b14` with `y` found. -/
theorem probe (hp : Placed code k) (hdk : DfKept) (C : Ctx c) {σ : RtState} {h : GPowHdr}
    {t : GPow} {tb : Option GPowHdr} {R : MachineState → Prop}
    {y dx : BitVec 64} {st : MachineState} (hst : At k c σ h t tb b5Offset st)
    (P : PRegs c h t y dx st.data)
    (hrdi : reg st.data .rdi = BitVec.ofNat 64 (FindProof.homeOf (idxOf h t) y))
    (hr8 : reg st.data .r8 = BitVec.ofNat 64 (idxOf h t).n) (hr9 : reg st.data .r9 = FindProof.mixB y)
    (hmiss : ∀ st', At k c σ h t tb b12Offset st' → PRegs c h t y dx st'.data →
      t.index.find (FindProof.kOf y) = none → Eventually (step1 Host.exe) R st')
    (hfound : ∀ st', At k c σ h t tb b14Offset st' → reg st'.data .rdx = dx →
      (t.index.find (FindProof.kOf y)).isSome → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have cr := hst.cr
  have hco := idx_at cr
  have hlt := hco.home_lt y
  have hnle := hco.n_le
  have hn2 := hco.n_pos
  set ci := idxOf h t with hci
  set i := FindProof.homeOf ci y with hi
  have hix := cr.gp.2.2.2.1
  have hanw := C.a_noWrap
  have h648 : gpowBytes = 648 := rfl
  unfold NoWrap at hanw
  -- `b5`: the tag test.
  have htnw := hco.tagsNW
  have htag := hco.tag i hlt
  have hta : Apart c.a gpowBytes ci.tags ci.n :=
    List.rel_of_pairwise_cons (List.Pairwise.of_cons cr.disj.2)
      (show (h.index.tags, t.index.slots.size) ∈ h.blocks t by simp [GPowHdr.blocks, IndexHdr.blocks])
  set env := Env.ofMachine st.data [(c.a, 136), (ci.tags + BitVec.ofNat 64 i, 1)] with henv
  have hti : (ci.tags + BitVec.ofNat 64 i).toNat = ci.tags.toNat + i := by
    unfold NoWrap at htnw; rw [toNat_add_of_lt (by omega)]
  have hwf : env.WF := by
    unfold NoWrap at htnw
    refine Env.wf_of ⟨⟨fun j hj ↦ cr.fr.1 _ (C.heap.2.1 j (by omega)),
        by show c.a.toNat + 136 ≤ 2 ^ 64; omega⟩,
      ⟨fun j hj ↦ by
        obtain rfl : j = 0 := by omega
        show (st.data.dmem.get? (ci.tags + BitVec.ofNat 64 i + BitVec.ofNat 64 0)).isSome
        rw [add_zero', htag]; rfl,
        by show (ci.tags + BitVec.ofNat 64 i).toNat + 1 ≤ 2 ^ 64; rw [hti]; omega⟩, trivial⟩
      (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    rw [List.mem_singleton] at he; subst he
    unfold Apart at hta ⊢
    show c.a.toNat + 136 ≤ (ci.tags + BitVec.ofNat 64 i).toNat ∨
      (ci.tags + BitVec.ofNat 64 i).toNat + 1 ≤ c.a.toNat
    rw [hti]; omega
  have l56 : env.load 0 56 8 = ci.tags := by
    have hw := hix.2.1.2.1
    rw [FindProof.add_ofNat_add', FindProof.add_ofNat_add'] at hw
    rw [load_of_wordAt (env := env) (r := 0) (off := 56) hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  have hm : Match env tagS st.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ trivial trivial trivial ⟨?_, ?_, trivial⟩
    · show reg st.data .rbx = c.a + BitVec.ofInt 64 0
      rw [hst.rbx, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · show BinOp.apply .add .W64 (env.load 0 56 8) (reg st.data .rdi) =
        ci.tags + BitVec.ofNat 64 i + BitVec.ofInt 64 0
      rw [l56, hrdi, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
  refine FindProof.run_block hdk (b5_in_code.trans hp.1 (List.cons_ne_nil _ _)) p5.run hwf
    (fun _ h ↦ by rw [p5_exit] at h; cases h) hst.pc hm fun st5 hm5 hpc5 hdf5 ↦ ?_
  have hk5 : ∀ r ∈ regs16.removeAll [.rax, .r9, .r10], reg st5.data r = reg st.data r :=
    fun r hr ↦ hm5.regs _ _ (p5_regs r hr)
  have hd5 : st5.data.dmem = st.data.dmem := hm5.dmem_eq hwf p5_mem
  have hkeep5 : ∀ r ∈ [Reg64.rsp, .rbx, .r12, .r13], reg st5.data r = reg st.data r := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact keepOf hk5 _ rfl
  have P5 : PRegs c h t y dx st5.data := P.keep fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact keepOf hk5 _ rfl
  have hb : env.load 1 0 1 = BitVec.ofNat 64 (ci.t.tags[i]!).toNat := by
    refine FindProof.load1_of_get? ?_
    rw [show env.base 1 = ci.tags + BitVec.ofNat 64 i from rfl, add_zero', Env.ofMachine_mem0]
    exact htag
  have h8e : env.regs .r8 = BitVec.ofNat 64 (2 ^ ci.e) := by
    rw [Env.ofMachine_regs, show st.data.regs.get64 .r8 = reg st.data .r8 from rfl, hr8, hco.pow]
  have htc := tagL_eval (env := env) hco.e_lt h8e _ hb
  have hbit : ((env.regs .r9 >>> ci.e) &&& 7#64).toNat = ((FindProof.mixB y).toNat >>> ci.e) &&& 7 := by
    rw [Env.ofMachine_regs, show st.data.regs.get64 .r9 = reg st.data .r9 from rfl, hr9,
      BitVec.toNat_and, BitVec.toNat_ushiftRight]
    rfl
  rw [hbit] at htc
  have hiff := FindProof.tagBit_iff (ci.t.tags[i]!) (((FindProof.mixB y).toNat >>> ci.e) &&& 7) (by
    have := Nat.and_le_right (n := (FindProof.mixB y).toNat >>> ci.e) (m := 7); omega)
  rw [p5_exit] at hpc5
  by_cases hset : tagL.eval env = true
  · simp only [PcOk, SBool.eval, hset, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc5
    have hat5 : At k c σ h t tb b6Offset st5 :=
      At.keep C hst (by rw [hpc5, Nat.add_assoc, b5_next]) hkeep5 hdf5 hd5
    exact probe6 hp hdk C hat5 P5 ((keepOf hk5 .rdi rfl).trans hrdi) ((keepOf hk5 .r8 rfl).trans hr8)
      hmiss hfound
  · simp only [Bool.not_eq_true] at hset
    simp only [PcOk, SBool.eval, hset, Bool.not_false, ↓reduceIte] at hpc5
    rw [hp.label label_13_at, label_13_eq] at hpc5
    refine hmiss st5 (At.keep C hst hpc5 hkeep5 hdf5 hd5) P5 (FindProof.find_of_tag ?_)
    rw [htc] at hset
    have := mt hiff.mpr (by simpa using hset)
    show ci.t.tags[i]! &&& (ProverAsm.Model.Hints.home ci.n (FindProof.kOf y)).2 = 0
    rw [hco.tag_eq]
    simpa using this

end

end ProverX64V3Clmul.Hints.LogMissProof
