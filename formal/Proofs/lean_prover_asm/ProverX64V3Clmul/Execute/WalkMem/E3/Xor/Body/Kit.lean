module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.Common
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.Bumps
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.ReadWalks
public import ProverX64V3Clmul.Execute.WalkMem.ReadEnsure

/-!
# `walk::<Mem>`'s `Xor`/`Mul` handler (x86-64): moving `XRun` between cuts

- `XRun.next'`: a step to `s'` at `m'` keeping the locals but the iteration's (`KeepsLocals false`)
  and the bytecode count's slot carries the cut.
- `XRun.next`: a step keeping the frame above `R`; `XRun.same`: a leaf that wrote nothing.
- `pageB_false`, `slot_notLim`, `On.read_match`: the reads' page check, a frame slot off a leaf's
  spills, the reads' entry (`sRead`) matched.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun (pageCells)
open ProverX64V3Clmul.Execute.WalkMem.E3 (cellEx cellEx_base5 cellEx_base6 low16_eval entry_eval
  cell_eval)

@[expose] public section

/-! ## The reads' checks and spills -/

section
variable [Kraken.Labels] {env : Env}

/-- **`ab`'s page check** (`pageB`) fails when the page is in the table. -/
theorem pageB_false {a n : Nat} (hr : env.regs .r12 = BitVec.ofNat 64 a) (ha : a < 2 ^ 32)
    (hn : env.load 2 16 8 = BitVec.ofNat 64 n) (hn64 : n < 2 ^ 64) (hlt : a / pageCells < n) :
    pageB.eval env = false := by
  have hs : (Sym.bin .shr .W32 (.reg .r12) (.lit 16)).eval env = BitVec.ofNat 64 (a / pageCells) := by
    apply BitVec.eq_of_toNat_eq
    simp [Sym.eval, BinOp.apply, low, ext, Width.bits, shiftCount, shiftMask, hr,
      Nat.shiftRight_eq_div_pow, pageCells]
    omega
  show (!CmpOp.apply .ult .W64 ((Sym.bin .shr .W32 (.reg .r12) (.lit 16)).eval env)
    (env.load 2 16 8)) = false
  have hp : a / pageCells < 2 ^ 64 := by unfold pageCells; omega
  rw [hs, hn]
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult,
    E1.toNat_ofNat_lt hp, E1.toNat_ofNat_lt hn64]
  simpa using hlt

/-- **`aa`'s page check** (`pageA`) fails when the page is in the table. -/
theorem pageA_false {a n : Nat} (hr : env.regs .rbp = BitVec.ofNat 64 a) (ha : a < 2 ^ 32)
    (hn : env.load 2 16 8 = BitVec.ofNat 64 n) (hn64 : n < 2 ^ 64) (hlt : a / pageCells < n) :
    pageA.eval env = false := by
  show (!(E4.Deref.Tail.pageLt .rbp).eval env) = false
  rw [E4.Deref.Tail.pageLt_eval hr ha hn hn64]
  simpa using hlt

/-- **The tag's test**: R15's low byte zero iff `Xor`. -/
theorem tag_eval {isXor : Bool} {m : MachineData} (h : TagR15 isXor m)
    (hr : env.regs .r15 = reg m .r15) : tagC.eval env = isXor := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.regs .r15) (env.regs .r15))
    (BitVec.ofNat 64 0) = _
  unfold TagR15 at h
  rw [hr]
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.and_self, h]
  cases isXor <;> decide

/-- `a` in 32 bits, truncated, is `a`. -/
theorem trunc_eval {r : Reg64} {a : Nat} (hr : env.regs r = BitVec.ofNat 64 a) (ha : a < 2 ^ 32) :
    (Sym.un .trunc .W32 (.reg r)).eval env = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  show (UnOp.apply .trunc .W32 (env.regs r)).toNat = _
  rw [hr]
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

end

/-- **A frame slot off a leaf's spills** (`lim`, region `0` only, each range missing the slot's
offsets `[o + 8, o + 8 + n)`) is not written. -/
theorem slot_notLim {c : Ctx} {env : Env} (hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes))
    (hnw : NoWrap (c.R - 8#64) frameBytes) {lim : List (Nat × Nat × Nat)}
    (hl0 : lim.all (fun q ↦ q.1 == 0) = true) {o n : Nat} (hle : o + 8 + n ≤ frameBytes) (hn : 0 < n)
    (hmiss : lim.all (fun q ↦ decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)) = true)
    {p : BitVec 64} (hp : InRange (c.slot o) n p) : ¬ limW env lim p := by
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  have hpr := slot_range hnw hle hn hp
  have h0 : q.1 = 0 := by simpa using List.all_eq_true.mp hl0 q hq
  have hq' := List.all_eq_true.mp hmiss q hq
  rw [h0, hb0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hq'
  omega

variable [Host] {c : Ctx} {s0 s : LS} {L : Nat} {m0 m : MachineData}

/-- **The cut carried** by a step to `s'` at `m'` that keeps the locals (`KeepsLocals false`) and
the bytecode count's slot. -/
theorem XRun.next' (h0 : On c s0 L m0) (h : XRun c s0 L m0 s m) {s' : LS} {m' : MachineData}
    (hon : On c s' L m') (hst : Step c s s' [] m m') (hk : KeepsLocals c false m m')
    (hcount : WordAt m'.dmem (c.slot 1264) 8 (s0.r.bytecodeCount s0.r.pc - 1)) :
    XRun c s0 L m0 s' m' where
  on := hon
  step := Step.trans h0 h.on h.step hst
  keeps := fun p hp ↦ (hk p (.inl hp)).trans (h.keeps p hp)
  pc := wordAt_keep h.pc fun p hp ↦ hk p (.inr (.inl (.inl hp)))
  program := wordAt_keep h.program fun p hp ↦ hk p (.inr (.inl (.inr (.inr (.inr (.inr (.inr
    (.inl hp))))))))
  steps := wordAt_keep h.steps fun p hp ↦ hk p (.inr (.inl (.inr (.inr (.inr (.inl hp))))))
  count := hcount

/-- **The cut carried** by a step that keeps the frame above `R`. -/
theorem XRun.next (h0 : On c s0 L m0) (h : XRun c s0 L m0 s m) {s' : LS} {m' : MachineData}
    (hon : On c s' L m') (hst : Step c s s' [] m m')
    (hfr : ∀ p, InRange c.R walkFrame p → m'.dmem.get? p = m.dmem.get? p) :
    XRun c s0 L m0 s' m' :=
  have hnw := h.on.frame_noWrap
  h.next' h0 hon hst (fun p hp ↦ hfr p (local_above hnw hp))
    (wordAt_keep h.count fun p hp ↦ hfr p (slot_above hnw (by decide) (by decide) hp))

/-- **A leaf that wrote nothing**, RSP `R`: the cut carried. -/
theorem XRun.same (h0 : On c s0 L m0) (h : XRun c s0 L m0 s m) {m' : MachineData}
    (hd : m'.dmem = m.dmem) (hrsp : rspOf m' = c.R) (hdf : m'.df = m.df) : XRun c s0 L m0 s m' :=
  h.next h0 (h.on.congr hd (hrsp.trans h.on.rsp.symm) hdf)
    (Step.of_fixed h.on (fun p hp ↦ by rw [hd]; exact hp) (W := fun _ ↦ False)
      (fun p _ ↦ by rw [hd]) (fun _ hp ↦ hp.elim))
    fun p _ ↦ by rw [hd]

/-- **The cut carried** by a step that keeps the fixed locals, given the words it keeps. -/
theorem XRun.of_slots (h0 : On c s0 L m0) (h : XRun c s0 L m0 s m) {s' : LS} {m' : MachineData}
    (hon : On c s' L m') (hst : Step c s s' [] m m') (hk : KeepsSlots c m m')
    (h20 : WordAt m'.dmem (c.slot 20) 4 s0.r.pc)
    (h72 : WordAt m'.dmem (c.slot 72) 8 c.ph.program.toNat)
    (h1232 : WordAt m'.dmem (c.slot 1232) 8 s0.r.steps)
    (h1264 : WordAt m'.dmem (c.slot 1264) 8 (s0.r.bytecodeCount s0.r.pc - 1)) :
    XRun c s0 L m0 s' m' :=
  ⟨hon, Step.trans h0 h.on h.step hst, fun p hp ↦ (hk p hp).trans (h.keeps p hp), h20, h72, h1232,
    h1264⟩

/-- **A read's entry** (`sRead e r o`), the cell `a` covered and in `r`, `e` its page's shift, the
spill slot `o` (`104` or `56`) 16-aligned: the cell's environment well formed and matched. -/
theorem On.read_match (h : On c s L m) {a : Nat} (hlt : a < s.mem.used) {r : Reg64}
    (hr : reg m r = BitVec.ofNat 64 a) {e : Sym}
    (he : ∀ {env : Env}, env.regs r = BitVec.ofNat 64 a →
      (Sym.bin .shr .W32 e (.lit 16)).eval env = BitVec.ofNat 64 (a / pageCells))
    {o : Nat} (ho : o = 104 ∨ o = 56) (ret : BitVec 64) :
    (c.env m (cellEx s.hm a) [5] ret).WFRo ∧ Match (c.env m (cellEx s.hm a) [5] ret) (sRead e r o) m := by
  have H := h.held
  have hpg : a < pageCells * s.mem.pages := Nat.lt_of_lt_of_le hlt H.mem.mem.usedLe
  have hpgi : a / pageCells < s.mem.pages := E4.Deref.Tail.page_lt H.mem hlt
  have hb5 := cellEx_base5 (c := c) (s := s) m a [5] ret
  have hb6 := cellEx_base6 (c := c) (s := s) m a [5] ret
  have hb0 : (c.env m (cellEx s.hm a) [5] ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hr' : (c.env m (cellEx s.hm a) [5] ret).regs r = BitVec.ofNat 64 a := hr
  have hptr : (c.env m (cellEx s.hm a) [5] ret).load 2 8 8 = s.hm.pt.ptr :=
    (E3.mem_load (o := 8) H.mem.mem.pages.hdr.2).trans
      (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hpgp : (c.env m (cellEx s.hm a) [5] ret).load 5 0 8 = s.hm.pg (a / pageCells) := by
    refine (E1.load_of_wordAt ?_).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    rw [hb5, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact H.mem.mem.pages.ptr _ hpgi
  have hz : ∀ b : BitVec 64, b + BitVec.ofInt 64 0 = b := fun b ↦ BitVec.add_zero b
  refine ⟨E3.On.cell_wf h hpg ret,
    h.handler_match (by simp) (fun q hq ↦ ?_) (by simp) (by simp) (fun p hp ↦ ?_)⟩
  · -- The spill slot is 16-aligned: `R` is.
    simp only [List.mem_singleton] at hq
    subst hq
    have hal := h.align
    obtain ⟨hS, hR⟩ := h.stackN
    have hR8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
    rcases ho with rfl | rfl <;>
    · simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
      rw [Env.base_eq hb0, show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add, hR8]
      simp only [BitVec.toNat_ofInt]
      norm_num
      omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · show (E4.Deref.entryOf e).eval _ = _ + _
      rw [hb5, hz]
      exact entry_eval hptr (he hr')
    · show (E4.Deref.cellOf 5 (.reg r)).eval _ = _ + _
      rw [hb6, hz]
      exact cell_eval hpgp (low16_eval hr') (Nat.mod_lt _ (by decide))

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
