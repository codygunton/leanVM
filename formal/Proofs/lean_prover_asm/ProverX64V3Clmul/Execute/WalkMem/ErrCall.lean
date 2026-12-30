module

public import ProverX64V3Clmul.Execute.WalkMem.MemCall
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Held
public import ProverX64V3Clmul.Execute.WalkMem.ErrCopy
public import ProverX64V3Clmul.Execute.WalkMem.Leaf
public import ProverX64V3Clmul.Execute.WalkMem.WideAt

/-!
# `walk::<Mem>`'s handlers: the loop's state after `ExecError::new` (x86-64)

A handler that fails calls `ExecError::new(out, program, pc, &fault)` with `out` and the fault in
its frame. The call leaves the `Mem`: `MemCallPost.of_keep` states its postcondition
(`ErrNewPost`) as a call on the `Mem` that writes only `out`, and `On.of_memCall` puts the loop's
state back together. `On.errNewPre`: the call's precondition (`ExecErrorNewAllocSpec`'s), `out` and the
fault in the frame. `On.of_errNew`: from the loop's state at `m0`, spills and the call, the loop
holds the state with the runtime's new state and `TABLE`'s, a `Step` handing out the error's
blocks, and the error at `out`; `On.of_frameCallW`, the same for any call that writes only frame
bytes (`On.of_frameCall`: one range of them).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open NativeRustcX64.Sym (Env SState Match writesWithin eval_ptr)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)
open ProverAsm.Model.Hints (babyTable)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le not_isNone_of_isSome)
open ProverX64V3Clmul.Runtime (inRange_iff)
open ProverX64V3Clmul.Execute.SegWalk (ErrNewPost NewErrAt errBytes faultBytes u32Arg OutOk)
open ProverX64V3Clmul.Execute.SegRun (ErrAt walkResBytes)

@[expose] public section

variable [Host] {c : Ctx} {s : LS} {L : Nat}

omit [Host] in
/-- A frame slot's address, as region `0`'s offset `o + 8`. -/
theorem slot_toNat (hnw : NoWrap (c.R - 8#64) frameBytes) {o : Nat} (ho : o + 8 < frameBytes) :
    (c.slot o).toNat = (c.R - 8#64).toNat + (o + 8) := by
  have ha : c.slot o = c.R - 8#64 + BitVec.ofNat 64 (o + 8) := by simpa using c.slot_add o 0
  have hF : frameBytes = 2696 := rfl
  unfold NoWrap at hnw
  rw [ha, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o + 8) (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- **`ExecError::new`'s precondition from the loop**: from the loop's state `s` at `m0`, the
handler spills frame bytes and the hint name (`W0`, off what `Held` reads) and calls
`ExecError::new` (RSP `R - 8`) with `out` (RDI) the frame slot `oo` and the fault (RCX) the slot
`of`, apart, and the program (RSI) the plan's. The fault's slot is a `ConstArea`: the frame lies
above the callee's stack and is none of the runtime's. The sites' bytes are among the plan's reads
(`shared_sitesReads`), so `readsOk` keeps them off the runtime and the stack; the strings are
`Held`'s (`errConsts`). -/
theorem On.errNewPre {m0 m : MachineData} (h : On c s L m0)
    (hrsp : rspOf m = c.R - 8#64) (hdf : m.df = false) (hk0 : Kept m0.dmem m.dmem)
    {W0 : BitVec 64 → Prop} (hs0 : SameOutside m0.dmem m.dmem W0)
    (hW0 : ∀ p, W0 p → (InRange (c.R - 8#64) frameBytes p ∨ c.memScratch p) ∧
      ¬ HeldReads c s p)
    {oo of : Nat} (hrdi : reg m .rdi = c.slot oo) (hoo : oo + 8 + errBytes ≤ frameBytes)
    (hrcx : reg m .rcx = c.slot of) (hof : of + 8 + faultBytes ≤ frameBytes)
    (hap : oo + errBytes ≤ of ∨ of + faultBytes ≤ oo) (hrsi : reg m .rsi = c.ph.program) :
    SegWalk.ErrNewPre c.rt c.S s.σ m := by
  have P := h.memCallPre hrsp hdf hk0 hs0 hW0
  have H1 : Held c s m.dmem := h.held.of_agree hk0 fun p hp ↦ hs0 p fun hw ↦ (hW0 p hw).2 hp
  have hnw := h.frame_noWrap
  obtain ⟨hS, hR⟩ := h.stackN
  have hF : frameBytes = 2696 := rfl
  have hE : errBytes = 104 := rfl
  have hFa : faultBytes = 72 := rfl
  have hR8 : (c.R - 8#64).toNat = c.R.toNat - 8 := toNat_sub_of_le (S := 8) (by omega)
  have hFr : c.frameReg ∈ s.regions c := List.mem_append_left _ (by simp [Ctx.fixedRegs])
  -- A slot's bytes are frame bytes.
  have inF : ∀ {o n : Nat}, o + 8 + n ≤ frameBytes → 0 < n → ∀ p, InRange (c.slot o) n p →
      InRange (c.R - 8#64) frameBytes p := by
    intro o n hle hn p hp
    have ht := slot_toNat hnw (o := o) (by omega)
    unfold NoWrap at hnw
    rw [inRange_iff (by rw [ht]; omega), ht] at hp
    rw [inRange_iff hnw]
    omega
  have mapped : ∀ {o n : Nat}, o + 8 + n ≤ frameBytes → Mapped m.dmem (c.slot o) n := by
    intro o n hle i hi
    rw [c.slot_add]
    exact hk0 _ (h.held.mapped c.frameReg (by simp [Ctx.fixedRegs]) _ (by
      show o + 8 + i < frameBytes; omega))
  have hto := slot_toNat hnw (o := oo) (by omega)
  have htf := slot_toNat hnw (o := of) (by omega)
  have hstk : (rspOf m - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 8 - c.S := by
    rw [hrsp, toNat_sub_of_le (by rw [hR8]; omega), hR8]
  have e : rspOf m - BitVec.ofNat 64 c.S = c.R - BitVec.ofNat 64 (c.S + 8) := by
    rw [hrsp, BitVec.ofNat_add]; abel
  refine ⟨P.rt, hdf, P.align, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hrdi]; exact mapped hoo
  · rw [hrdi]; unfold NoWrap at hnw ⊢; rw [hto]; omega
  · rintro p ⟨r, hr, hp⟩
    simp only [List.mem_singleton] at hr
    subst hr
    rw [hrdi] at hp
    exact h.held.notOwned p ⟨c.frameReg, hFr, inF hoo (by decide) p hp⟩
  · intro l hl i hi hp
    rw [hrdi] at hp
    exact h.held.got c.frameReg hFr l hl i hi (inF hoo (by decide) _ hp)
  · rw [hrdi]; unfold Apart; rw [hto, hstk]; omega
  · rw [hrcx]; exact mapped hof
  · rw [hrcx]; unfold NoWrap at hnw ⊢; rw [htf]; omega
  · rw [hrcx]; unfold Apart; rw [htf, hstk]; omega
  · rw [hrcx]
    intro i hi
    exact h.held.notOwned _ ⟨c.frameReg, hFr, inF hof (by decide) _ (Hints.inRange_off0 hi)⟩
  · rw [hrcx, hrdi]; unfold Apart; rw [hto, htf]; omega
  · rw [hrsi]; exact c.K.shared_sites _ _ _ _ _ H1.shared
  · -- The sites' bytes are the plan's reads: none of the runtime's, off the callee's stack.
    rw [hrsi]
    intro q hq
    obtain ⟨hno, -, -, hst⟩ := H1.readsOk q (c.K.shared_sitesReads _ _ _ _ _ H1.shared q hq)
    refine ⟨hno, fun hs ↦ hst (inRange_mono (n := c.S + 8) (by omega) ?_)⟩
    unfold scratchRet at hs
    rwa [e] at hs
  · exact H1.errConstsAt hrsp

omit [Host] in
/-- An error's site block is not empty. -/
theorem NewErrAt.pos {d : DataMem} {out : BitVec 64} {f : Nat → Option UInt8} {pc : Nat}
    {eb : List Region} (h : NewErrAt d out f pc eb) : ∀ b ∈ eb, 0 < b.2 := by
  intro b hb
  obtain ⟨cap, ptr, -, -, -, heb, -⟩ := h
  rcases heb with ⟨-, rfl⟩ | ⟨hc, rfl⟩
  · cases hb
  · rw [List.mem_singleton.mp hb]; exact Nat.pos_of_ne_zero hc

/-- **The loop after a call that writes only the frame bytes `W`** : from the loop's state `s` at
`m0`, the handler spills frame bytes (`W0`, off what `Held` reads and the fixed locals) and calls a
function (RSP `R - 8`) whose `RtPost` writes, beside the runtime's memory and its stack, only the
frame bytes `W` (off what `Held` reads and the fixed locals), owned by none after, handing out the
blocks `eb`; it returns with RSP back at `R`. Then the loop holds the state with the callee's runtime
and `TABLE`, a `Step` from `m0` handing out `eb`, the frame kept off `W`. -/
theorem On.of_frameCallW {m0 m m' : MachineData} (h : On c s L m0)
    (hrsp : rspOf m = c.R - 8#64) (hdf : m.df = false) (hk0 : Kept m0.dmem m.dmem)
    {W0 : BitVec 64 → Prop} (hs0 : SameOutside m0.dmem m.dmem W0)
    (hW0 : ∀ p, W0 p → (InRange (c.R - 8#64) frameBytes p ∨ c.memScratch p) ∧
      ¬ HeldReads c s p ∧ ¬ slotBytes c p)
    {W : BitVec 64 → Prop}
    (hout : ∀ p, W p →
      InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p)
    {σ' : RtState} (hrp : RtPost c.rt c.S s.σ σ' W m m') (hdf' : m'.df = false)
    (hno : ∀ p, W p → ¬ σ'.own p) {eb : List Region} (hswap : LiveSwap s.σ σ' [] eb)
    (hhand : ∀ b ∈ eb, Handed c.S s.σ σ' (fun _ ↦ False) m m' b.1 b.2) (hpos : ∀ b ∈ eb, 0 < b.2)
    (hrsp' : rspOf m' = c.R) (hbaby : BabyBlocksPos) :
    ∃ (σ'' : RtState) (tb' : Option GPowHdr),
      On c { s with σ := σ'', tb := tb' } L m' ∧ Step c s { s with σ := σ'', tb := tb' } eb m0 m' ∧
      (∀ b ∈ eb, b ∉ s.blocks) ∧
      ∀ p, InRange (c.R - 8#64) frameBytes p → ¬ W p →
        m'.dmem.get? p = m.dmem.get? p := by
  have P := h.memCallPre hrsp hdf hk0 hs0 fun p hp ↦ ⟨(hW0 p hp).1, (hW0 p hp).2.1⟩
  have H1 : Held c s m.dmem := h.held.of_agree hk0 fun p hp ↦ hs0 p fun hw ↦ (hW0 p hw).2.1 hp
  have hnwF : NoWrap (c.R - 8#64) frameBytes := h.frame_noWrap
  have hFr : c.frameReg ∈ s.regions c := by rw [regions_cons]; exact List.mem_cons_self
  -- `out` is in the frame: off the `Mem`'s footprint and `TABLE`'s memory.
  have hfoot : ∀ p, W p →
      ¬ memFoot c.ma s.hm s.mem p ∧ ¬ TableMem s.tb p := by
    intro p hp
    have hf := (hout p hp).1
    refine ⟨?_, ?_⟩
    · rintro (⟨r, hr, hpr⟩ | ⟨h0, hpc⟩)
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact not_inRange_of_apart
            (h.fixed_apart (i := 0) (j := 2) (a := c.frameReg) (b := (c.ma, memBytes)) (by decide)
              rfl rfl) hnwF (h.fixed_noWrap (r := (c.ma, memBytes)) (by simp [Ctx.fixedRegs])) hf hpr
        · exact H1.frame_not_block hf ⟨r, LS.mem_blocks.1 hr, hpr⟩
      · have hmask : WordAt m.dmem (c.ma + 704#64) 8 0 := by
          have e : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          have hm := H1.mem.mem.links.hdr.mask
          rwa [e, h0] at hm
        have hE := H1.empty.1 _ H1.mem.mem.links.hdr.ptr hmask
        exact not_inRange_of_apart (hE.2.2.2.2 _ hFr) hE.1 hnwF hpc hf
    · rintro (hT | ⟨x, hx, b, hb, hpb⟩)
      · exact not_inRange_of_apart (H1.offTable _ hFr).1 hnwF H1.table.2.1 hf hT
      · have ht := H1.table
        unfold Hints.DlogTableAt at ht
        rw [hx] at ht
        exact not_inRange_of_apart ((H1.offTable _ hFr).2 x hx b hb) hnwF
          (ht.2.2.2.2.2.2.2.2.1.1 b (List.mem_cons_of_mem _ hb)) hf hpb
  have hmc := MemCallPost.of_keepW P (W := W) (eb := eb)
    (ret := fun hm' _ ↦ hm' = s.hm) hfoot (KeccakGkr.Frame.of_post hrp)
    ⟨hrp.1.1, fun p hp ↦ hrp.1.2 p fun h ↦ hp (h.resolve_right id)⟩ hdf' hno hswap hhand rfl
  -- A frame byte off `out` is kept: not the runtime's, mapped, above the callee's stack.
  have hkeep : ∀ p, InRange (c.R - 8#64) frameBytes p → ¬ W p →
      m'.dmem.get? p = m.dmem.get? p := by
    intro p hp hno'
    obtain ⟨hmap, hnown⟩ := H1.frame_mapped hp
    obtain ⟨hS, hR⟩ := h.stackN
    have hfb : frameBytes = 2696 := rfl
    have hN2 : (c.R - 8#64).toNat = c.R.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
    refine hrp.2.2.2.1 p fun h' ↦ ?_
    rcases h' with h' | h' | h' | h'
    · exact hnown h'
    · unfold scratch at h'
      rw [hrsp] at h'
      have hN3 : (c.R - 8#64 - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 8 - c.S := by
        rw [KeccakGkr.toNat_sub_of_le (by rw [hN2]; omega), hN2]
      rw [KeccakGkr.inRange_num hN3 (by omega)] at h'
      rw [KeccakGkr.inRange_num (n := frameBytes) hN2 (by omega)] at hp
      omega
    · exact hno' h'
    · exact not_isNone_of_isSome hmap h'
  -- The error's block is new: its bytes were the runtime's or unmapped, none of a block's.
  have hfresh : ∀ b ∈ eb, b ∉ s.blocks := by
    intro b hb hbs
    have hpos := hpos b hb
    have h0 := Hints.inRange_off0 (b := b.1) hpos
    rcases ((hhand b hb).2.2 0 hpos).1 with ho | hu | hf
    · exact H1.notOwned _ ⟨b, List.mem_append_right _ hbs, h0⟩ ho
    · exact not_isNone_of_isSome ((H1.live b hbs).2.1 0 hpos) hu
    · exact hf
  obtain ⟨σ'', hm', tb', hon, hstep, rfl, -⟩ :=
    h.of_memCall hrsp hk0 hs0 hW0 hmc (fun p hp ↦ hout p hp) hrsp' hbaby
  exact ⟨σ'', tb', hon, hstep, hfresh, hkeep⟩

/-- **The loop after a call that writes only the frame bytes `out`** (`n` of them):
`On.of_frameCallW` at `InRange out n`. -/
theorem On.of_frameCall {m0 m m' : MachineData} (h : On c s L m0)
    (hrsp : rspOf m = c.R - 8#64) (hdf : m.df = false) (hk0 : Kept m0.dmem m.dmem)
    {W0 : BitVec 64 → Prop} (hs0 : SameOutside m0.dmem m.dmem W0)
    (hW0 : ∀ p, W0 p → (InRange (c.R - 8#64) frameBytes p ∨ c.memScratch p) ∧
      ¬ HeldReads c s p ∧ ¬ slotBytes c p)
    {out : BitVec 64} {n : Nat}
    (hout : ∀ p, InRange out n p →
      InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p)
    {σ' : RtState} (hrp : RtPost c.rt c.S s.σ σ' (InRange out n) m m') (hdf' : m'.df = false)
    (hno : NotOwned σ' [(out, n)]) {eb : List Region} (hswap : LiveSwap s.σ σ' [] eb)
    (hhand : ∀ b ∈ eb, Handed c.S s.σ σ' (fun _ ↦ False) m m' b.1 b.2) (hpos : ∀ b ∈ eb, 0 < b.2)
    (hrsp' : rspOf m' = c.R) (hbaby : BabyBlocksPos) :
    ∃ (σ'' : RtState) (tb' : Option GPowHdr),
      On c { s with σ := σ'', tb := tb' } L m' ∧ Step c s { s with σ := σ'', tb := tb' } eb m0 m' ∧
      (∀ b ∈ eb, b ∉ s.blocks) ∧
      ∀ p, InRange (c.R - 8#64) frameBytes p → ¬ InRange out n p →
        m'.dmem.get? p = m.dmem.get? p :=
  h.of_frameCallW hrsp hdf hk0 hs0 hW0 hout hrp hdf'
    (fun p hp ↦ hno p ⟨_, List.mem_singleton_self _, hp⟩) hswap hhand hpos hrsp' hbaby

/-- **The loop after `ExecError::new`**: from the loop's state `s` at `m0`, the handler spills
frame bytes and the hint name (`W0`, off what `Held` reads and the fixed locals) and calls
`ExecError::new` (RSP `R - 8`) into `out`, frame bytes off what `Held` reads and the fixed locals;
it returns in `ErrNewPost`, RSP back at `R`. Then the loop holds the state with the callee's
runtime and `TABLE`, a `Step` from `m0` handing out the error's blocks `eb`, and the error at
`out` owns them (`On.of_frameCall`). -/
theorem On.of_errNew {m0 m m' : MachineData} (h : On c s L m0)
    (hrsp : rspOf m = c.R - 8#64) (hdf : m.df = false) (hk0 : Kept m0.dmem m.dmem)
    {W0 : BitVec 64 → Prop} (hs0 : SameOutside m0.dmem m.dmem W0)
    (hW0 : ∀ p, W0 p → (InRange (c.R - 8#64) frameBytes p ∨ c.memScratch p) ∧
      ¬ HeldReads c s p ∧ ¬ slotBytes c p)
    (hout : ∀ p, InRange (reg m .rdi) errBytes p →
      InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p)
    {f : Nat → Option UInt8} (hpost : ErrNewPost c.rt c.S s.σ f m m')
    (hrsp' : rspOf m' = c.R) (hbaby : BabyBlocksPos) :
    ∃ (σ' : RtState) (tb' : Option GPowHdr) (eb : List Region),
      On c { s with σ := σ', tb := tb' } L m' ∧ Step c s { s with σ := σ', tb := tb' } eb m0 m' ∧
      NewErrAt m'.dmem (reg m .rdi) f (u32Arg m .rdx) eb ∧ (∀ b ∈ eb, b ∉ s.blocks) ∧
      ∀ p, InRange (c.R - 8#64) frameBytes p → ¬ InRange (reg m .rdi) errBytes p →
        m'.dmem.get? p = m.dmem.get? p := by
  obtain ⟨hdf', σ', eb, hrp, hno, hnew, hswap, hhand, -⟩ := hpost
  obtain ⟨σ'', tb', hon, hstep, hfresh, hkeep⟩ :=
    h.of_frameCall hrsp hdf hk0 hs0 hW0 hout hrp hdf' hno hswap hhand (NewErrAt.pos hnew) hrsp' hbaby
  exact ⟨σ'', tb', eb, hon, hstep, hnew, hfresh, hkeep⟩

omit [Host] in
/-- Region `0`'s byte `o + 8` is the slot `o`'s. -/
theorem slot_eq (c : Ctx) (o : Nat) : c.R - 8#64 + BitVec.ofNat 64 (o + 8) = c.slot o := by
  simpa using (c.slot_add o 0).symm

omit [Host] in
/-- A local's byte is a frame byte. -/
theorem local_inFrame (hnw : NoWrap (c.R - 8#64) frameBytes) {hl : Bool} {p : BitVec 64}
    (hp : slotBytes c p ∨ iterBytes c p ∨ (hl ∧ hintLoopBytes c p)) :
    InRange (c.R - 8#64) frameBytes p := by
  obtain ⟨r, hr, h1, h2⟩ := local_range hnw hp
  have hle := localRanges_le hl r hr
  have hnw' := hnw
  unfold NoWrap at hnw'
  rw [inRange_iff hnw']
  omega

omit [Host] in
/-- A slot's `n` bytes are a range of region `0` in `limW`. -/
theorem limW_of_slot {env : Env} (hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes))
    (hnw : NoWrap (c.R - 8#64) frameBytes) {o n : Nat} (hle : o + 8 + n ≤ frameBytes) (hn : 0 < n)
    {p : BitVec 64} (hp : InRange (c.slot o) n p) : limW env [(0, o + 8, o + 8 + n)] p := by
  obtain ⟨h1, h2⟩ := slot_range hnw hle hn hp
  exact ⟨(0, o + 8, o + 8 + n), List.mem_singleton_self _, c.R - 8#64, frameBytes, hb0, h1, by
    simp only; omega⟩

/-! ## The error's pc -/

/-- **EDX at a call is the pass's pc**: from the loop at `m`, a leaf that loaded it from its slot. -/
theorem On.pcIs_dx {m m' : MachineData} (h : On c s L m) {ex : List Region} {ro : List Nat}
    {ret : BitVec 64} {S : SState} (hm : Match (c.env m ex ro ret) S m') (hdx : dxOk S = true) :
    c.PcIs (u32Arg m' .rdx) := by
  intro q hq
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have key : ∀ o, (o, 4, q) ∈ slotWords c s L → S.reg .rdx = some (.load 0 (o + 8) 4) →
      u32Arg m' .rdx = q := by
    intro o ho hr
    have hw : WordAt m.dmem (c.slot o) 4 q := h.slots.1 _ ho
    have hlt : q < 256 ^ 4 := by rw [← hw.2]; exact ProverX64V3Clmul.Trace.wordOf_lt' _ _ _
    have he : reg m' .rdx = BitVec.ofNat 64 q := by
      rw [show reg m' .rdx = _ from hm.regs .rdx _ hr]
      show (c.env m ex ro ret).load 0 (o + 8) 4 = _
      rw [ProverX64V3Clmul.Pool.load_eq_wordOf, Env.base_eq hb0,
        show c.R - 8#64 + BitVec.ofNat 64 (o + 8) = c.slot o by simpa using (c.slot_add o 0).symm]
      exact congrArg _ hw.2
    unfold u32Arg
    rw [he, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  simp only [dxOk, Bool.or_eq_true, beq_iff_eq] at hdx
  rcases hdx with hdx | hdx
  · exact key 20 (List.mem_append_right _ (by simp [Ctx.pcWords, hq])) hdx
  · exact key 80 (List.mem_append_right _ (by simp [Ctx.pcWords, hq])) hdx

/-- **A word of the slot `20` is the pass's pc.** -/
theorem On.pcIs_word {m : MachineData} (h : On c s L m) {pc : Nat}
    (hw : WordAt m.dmem (c.slot 20) 4 pc) : c.PcIs pc := fun q hq ↦
  hw.2.symm.trans (h.slots.1 (20, 4, q) (List.mem_append_right _ (by simp [Ctx.pcWords, hq]))).2

/-- **A conflict's pc is the pass's**: the `Mem`'s word `764`. -/
theorem pcIs_of_mem {d : DataMem} (H : Held c s d) {pc : Nat}
    (hw : WordAt d (c.ma + 764#64) 4 pc) : c.PcIs pc :=
  fun q hq ↦ hw.2.symm.trans (H.pcAt q hq).2

/-- **The pc of a call on the `Mem`**, read at the call past the leaf's spills, is the pass's. -/
theorem On.pcIs_call {m m1 : MachineData} (h : On c s L m) {ret : BitVec 64} {S : SState}
    {lim : List (Nat × Nat × Nat)} {hl : Bool} (hwf : (c.env m [] [] ret).WFRo)
    (hm : Match (c.env m [] [] ret) S m1) (hw : writesWithin S lim = true)
    (hf : frameFree hl [] lim = true) {pc : Nat} (hpc : WordAt m1.dmem (c.ma + 764#64) 4 pc) :
    c.PcIs pc :=
  pcIs_of_mem (h.held.of_agree (hm.kept_ro hwf) fun p hp ↦ hm.sameOutside_within hwf hw p fun hl' ↦
    (h.spills_ok (ex := []) (ret := ret) hf p hl').1.2.1 hp) hpc

/-! ## The error's exit -/

omit [Host] in
/-- **The fault's tag from its bytes**: a `NewErrAt` whose fault bytes `f` hold the `u32` `t` has
`t` at `24`. -/
theorem NewErrAt.tag {d : DataMem} {out : BitVec 64} {f : Nat → Option UInt8} {pc : Nat}
    {eb : List Region} (h : NewErrAt d out f pc eb) {t : Nat} (ht : t < 256 ^ 4)
    (hf : ∀ i < 4, f i = some (UInt8.ofNat (t / 256 ^ i))) : WordAt d (out + 24#64) 4 t := by
  obtain ⟨-, -, -, -, -, -, hb, -⟩ := h
  refine wordAt_of_digits ht fun i hi ↦ ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (hb i (by have : faultBytes = 72 := rfl; omega)).trans (hf i hi)

omit [Host] in
/-- A byte a leaf wrote in a range of `a :: l` is in `a` or in `l`. -/
theorem limW_cons {env : Env} {a : Nat × Nat × Nat} {l : List (Nat × Nat × Nat)} {p : BitVec 64}
    (h : limW env (a :: l) p) : limW env [a] p ∨ limW env l p := by
  obtain ⟨q, hq, rest⟩ := h
  rcases List.mem_cons.mp hq with rfl | hq
  · exact .inl ⟨q, List.mem_singleton_self _, rest⟩
  · exact .inr ⟨q, hq, rest⟩

/-- **The error written to the result, the leaf also writing frame scratch**: from the loop at
`s` at `m`, a walk's leaf (from `sNone`'s environment) whose RSP is `R` and which wrote only the
result's 104 bytes and frame scratch `lim` off the locals (`frameFree`), holding the bytes of the
`NewErrAt` at `src` of the memory `d0` (its fault owning `ef`, its pc the pass's): the loop still at `s`, the locals kept,
every step to `m` a step to the leaf, and the error at the result. -/
theorem On.err_exit_own {m m' : MachineData} (h : On c s L m) {ret : BitVec 64} {S : SState}
    (hm : Match (c.env m [] [] ret) S m') (hrsp : S.reg .rsp = some (.ptr 0 8))
    {lim : List (Nat × Nat × Nat)} (hww : writesWithin S ((1, 0, 104) :: lim) = true)
    (hff : frameFree true [] lim = true) {d0 : DataMem} {f : Nat → Option UInt8}
    {pc t : Nat} {eb ef : List Region} {src : BitVec 64} (hnew : NewErrAt d0 src f pc eb)
    (hF : FaultOwns d0 (src + 24#64) t ef) (hne : ∀ b ∈ eb, ∀ x ∈ ef, b.1 ≠ x.1) (hpcI : c.PcIs pc)
    (hres : ∀ i < 104, m'.dmem.get? (c.res + BitVec.ofNat 64 i) =
      d0.get? (src + BitVec.ofNat 64 i)) :
    On c s L m' ∧ KeepsLocals c true m m' ∧
      (∀ {s0 : LS} {eb0 : List Region} {m0 : MachineData}, Step c s0 s eb0 m0 m →
        Step c s0 s eb0 m0 m') ∧ ErrFor c m'.dmem (eb ++ ef) t := by
  set env := c.env m [] [] ret with henv
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb1 : env.regions[1]? = some (c.res, walkResBytes) := rfl
  have hwf : env.WFRo := h.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hnw := h.frame_noWrap
  have hk : Kept m.dmem m'.dmem := hm.kept_ro hwf
  have hs : SameOutside m.dmem m'.dmem (limW env ((1, 0, 104) :: lim)) :=
    hm.sameOutside_within hwf hww
  have hok := h.spills_ok (ex := []) (ro := []) (ret := ret) hff
  have hmemR : (c.res, walkResBytes) ∈ c.fixedRegs := by simp [Ctx.fixedRegs]
  have hnwR : NoWrap c.res walkResBytes := h.fixed_noWrap hmemR
  have hres' : ∀ p, limW env [(1, 0, 104)] p → InRange c.res walkResBytes p := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    rw [List.mem_singleton.mp hq] at hb h1 h2
    have hb' : (c.res, walkResBytes) = (b, sz) := Option.some.inj (hb1.symm.trans hb)
    have hbr : b = c.res := (congrArg Prod.fst hb').symm
    rw [hbr] at h1 h2
    have hnwR' := hnwR
    unfold NoWrap at hnwR'
    rw [inRange_iff hnwR']
    have : walkResBytes = 104 := rfl
    simp only at h1 h2
    omega
  have hapRF : Apart (c.R - 8#64) frameBytes c.res walkResBytes :=
    h.fixed_apart (i := 0) (j := 1) (a := c.frameReg) (b := (c.res, walkResBytes)) (by decide)
      rfl rfl
  have hrsp' : rspOf m' = c.R := by
    show m'.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    exact (eval_ptr hb0 8).trans (BitVec.sub_add_cancel _ _)
  have hdf : m'.df = false := hm.df.trans h.df
  have hfix : ∀ p, limW env ((1, 0, 104) :: lim) p → InRegions c.fixedRegs p := fun p hp ↦ by
    rcases limW_cons hp with hp | hp
    · exact ⟨_, hmemR, hres' p hp⟩
    · exact c.frame_or_name (hok p hp).1.1
  refine ⟨h.of_fixed hrsp' hdf hk hs fun p hp ↦ ?_, fun p hp ↦ hs p fun hw ↦ ?_,
    fun hst ↦ hst.then_fixed h hk hs hfix, ErrFor.of_copyF hnew hF hne hpcI fun i hi ↦ hres i hi⟩
  · refine ⟨hfix p hp, ?_⟩
    rcases limW_cons hp with hp | hp
    · exact ⟨h.res_not_heldReads (hres' p hp),
        fun hl ↦ h.res_not_frame (hres' p hp) (local_inFrame (hl := false) hnw (.inl hl))⟩
    · exact (hok p hp).1.2
  · rcases limW_cons hw with hw | hw
    · exact not_inRange_of_apart hapRF hnw hnwR (local_inFrame hnw hp) (hres' p hw)
    · exact (hok p hw).2 hp

/-- **`On.err_exit_own`** for a fault that owns nothing (its tag not `5`). -/
theorem On.err_exit_scr {m m' : MachineData} (h : On c s L m) {ret : BitVec 64} {S : SState}
    (hm : Match (c.env m [] [] ret) S m') (hrsp : S.reg .rsp = some (.ptr 0 8))
    {lim : List (Nat × Nat × Nat)} (hww : writesWithin S ((1, 0, 104) :: lim) = true)
    (hff : frameFree true [] lim = true) {d0 : DataMem} {f : Nat → Option UInt8}
    {pc t : Nat} {eb : List Region} {src : BitVec 64} (hnew : NewErrAt d0 src f pc eb)
    (ht : WordAt d0 (src + 24#64) 4 t) (h5 : t ≠ 5) (hpcI : c.PcIs pc)
    (hres : ∀ i < 104, m'.dmem.get? (c.res + BitVec.ofNat 64 i) =
      d0.get? (src + BitVec.ofNat 64 i)) :
    On c s L m' ∧ KeepsLocals c true m m' ∧
      (∀ {s0 : LS} {eb0 : List Region} {m0 : MachineData}, Step c s0 s eb0 m0 m →
        Step c s0 s eb0 m0 m') ∧ ErrFor c m'.dmem eb t := by
  have := h.err_exit_own hm hrsp hww hff hnew ⟨ht, .inl ⟨h5, rfl⟩⟩ (fun _ _ _ h ↦ absurd h List.not_mem_nil) hpcI hres
  rwa [List.append_nil] at this

/-- **The error written to the result**: `On.err_exit_scr` with no frame scratch, the leaf writing
only the result's 104 bytes. -/
theorem On.err_exit {m m' : MachineData} (h : On c s L m) {ret : BitVec 64} {S : SState}
    (hm : Match (c.env m [] [] ret) S m') (hrsp : S.reg .rsp = some (.ptr 0 8))
    (hww : writesWithin S [(1, 0, 104)] = true) {d0 : DataMem} {f : Nat → Option UInt8}
    {pc t : Nat} {eb : List Region} {src : BitVec 64} (hnew : NewErrAt d0 src f pc eb)
    (ht : WordAt d0 (src + 24#64) 4 t) (h5 : t ≠ 5) (hpcI : c.PcIs pc)
    (hres : ∀ i < 104, m'.dmem.get? (c.res + BitVec.ofNat 64 i) =
      d0.get? (src + BitVec.ofNat 64 i)) :
    On c s L m' ∧ KeepsLocals c true m m' ∧
      (∀ {s0 : LS} {eb0 : List Region} {m0 : MachineData}, Step c s0 s eb0 m0 m →
        Step c s0 s eb0 m0 m') ∧ ErrFor c m'.dmem eb t :=
  h.err_exit_scr hm hrsp (lim := []) hww rfl hnew ht h5 hpcI hres

end

end ProverX64V3Clmul.Execute.WalkMem
