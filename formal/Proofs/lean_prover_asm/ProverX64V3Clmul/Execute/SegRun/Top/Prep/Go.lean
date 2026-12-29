module

public import Elf.X64.Sym.Cfg.Cut
public import Elf.X64.Sym.Cfg.Cut2
public import ProverAsm.Model.Segments.SegMachine
public import ProverX64V3Clmul.Execute.Ends.Drop
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Stack
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Write
public import ProverX64V3Clmul.Execute.SegWalk.Loop.State
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Execute.WalkMem.Handler
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Own
public import ProverX64V3Clmul.Execute.SegRun.Top.Step

/-!
# `segments::run`'s dispatch's preparation (x86-64): what part (b) keeps of `Ready`

`Go c σ d σ' d'`: the runtime at `σ'`, memory `d'` were reached from `Ready`'s (`σ`, `d`) by part
(b)'s code and callees: memory stays mapped; a safe byte of `d` (`Safe`: data memory, not the
runtime's, off the call's stack) stays but in the `Mem`'s table (`Mem + 48`, `648` bytes: the
g-power table's `GPow::new(0)` is put there); the runtime owns only what it owned or unmapped
bytes; the live blocks stay live, and a new one holds only bytes that were the runtime's or
unmapped; the frame's bytes no code of the part writes (`KeepO`) stay.

- `Go.refl`, `Go.write` (the part's own writes: the frame's, a new block's, the `Mem`'s table's),
  `Go.call` (a callee's `RtPost`, its result `G` in the frame);
- what it keeps of `Ready`: a live block's bytes (`Go.live_eq`), the frame's words (`Go.word`),
  the callees' environments (`Go.runEnv`, `Go.argsEnv`: `segments::run`'s precondition puts what
  they read off the `Mem`, `runFoot_offTab`), the prediction (`Go.pred`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverX64V3Clmul.Hints (GPowHdr inRange_off inRange_off0 TableMem)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame SegRunPre segRunRoRegions runRoData)
open ProverX64V3Clmul.Execute.SegRun (PredAt ArgsAt)
open ProverAsm.Commit.X64 (InRange.exists not_inRange_of_apart')

public section

/-! ## The frame's bytes the part keeps -/

/-- **The frame's bytes part (b) writes in no walk and no callee**: `R + o` outside the closure's
environment (`448`, `704`, `1704` to `1719`), the outputs' `Vec` (`528`), `par_lo` (`768`), the
pages' `Vec` (`776`), the captures and `GPow::new`'s table (`1024` to `1671`) and the table's copy
(`1744` to `2391`). -/
@[expose] def KeepO (o : Nat) : Prop :=
  o < 448 ∨ (456 ≤ o ∧ o < 528) ∨ (552 ≤ o ∧ o < 704) ∨ (712 ≤ o ∧ o < 768) ∨
    (800 ≤ o ∧ o < 1024) ∨ (2392 ≤ o ∧ o < 2448)

/-- The `Mem`'s g-power table's bytes, which the part replaces. -/
@[expose] def InTab [Kraken.Labels] (c : Ctx) (p : BitVec 64) : Prop := InRange (c.ma + 48#64) 648 p

/-- The `Mem`'s table's bytes are the `Mem`'s. -/
theorem inTab_ma [Kraken.Labels] {c : Ctx} {p : BitVec 64} (h : InTab c p) : InRange c.ma WalkMem.memBytes p :=
  ProverX64V3Clmul.Hints.inRange_sub (o := 48) (N := 648) (M := 768) (by decide) h

/-- **From `Ready`'s runtime `σ` and memory `d`** to `σ'`, `d'` along part (b). -/
structure Go [Host] (c : Ctx) (σ : RtState) (d : DataMem) (σ' : RtState) (d' : DataMem) :
    Prop where
  kept : KeptOff σ.own d d'
  safe : ∀ p, Safe c σ d p → ¬ InTab c p → d'.get? p = d.get? p
  own : ∀ p, σ'.own p → σ.own p ∨ (d.get? p).isNone
  live : ∀ x ∈ σ.live, x ∈ σ'.live
  fresh : ∀ x ∈ σ'.live, x ∉ σ.live →
    0 < x.2 ∧ ∀ p, InRange x.1 x.2 p → σ.own p ∨ (d.get? p).isNone
  frame : ∀ o, KeepO o → d'.get? (c.R + BitVec.ofNat 64 o) = d.get? (c.R + BitVec.ofNat 64 o)
  threads : SameThreads σ σ'

variable [Host] {c : Ctx} {σ σ1 σ' : RtState} {lv : List Region} {tb : Option GPowHdr}
  {d d1 d' : DataMem}

theorem Go.refl (c : Ctx) (σ : RtState) (d : DataMem) : Go c σ d σ d :=
  ⟨fun _ _ h ↦ h, fun _ _ _ ↦ rfl, fun _ h ↦ .inl h, fun _ h ↦ h, fun _ h hn ↦ absurd h hn,
    fun _ _ ↦ rfl, ⟨rfl, rfl⟩⟩

/-- **A byte that the runtime owns or that is unmapped** was the runtime's or unmapped at `Ready`. -/
theorem Go.back (h : Go c σ d σ1 d1) {p : BitVec 64} (hp : σ1.own p ∨ (d1.get? p).isNone) :
    σ.own p ∨ (d.get? p).isNone := by
  refine hp.elim (h.own p) fun hn ↦ or_iff_not_imp_left.mpr fun ho ↦ ?_
  cases e : d.get? p with
  | none => rfl
  | some v => exact absurd (h.kept p ho (by rw [e]; rfl)) fun hs ↦ isSome_isNone hs hn

/-- **The part's own writes** `W`, each a byte that was not safe at `Ready` (the call's stack, a
block handed out since) or the `Mem`'s table's, none of the frame's kept bytes. -/
theorem Go.write (h : Go c σ d σ1 d1) (hk : Kept d1 d') {W : BitVec 64 → Prop}
    (hso : SameOutside d1 d' W) (hW : ∀ p, W p → Safe c σ d p → InTab c p)
    (hF : ∀ o, KeepO o → ¬ W (c.R + BitVec.ofNat 64 o)) : Go c σ d σ1 d' :=
  ⟨fun p ho hp ↦ hk p (h.kept p ho hp),
    fun p hs ht ↦ (hso p fun hw ↦ ht (hW p hw hs)).trans (h.safe p hs ht), h.own, h.live, h.fresh,
    fun o ho ↦ (hso _ (hF o ho)).trans (h.frame o ho), h.threads⟩

/-- **The frame's byte `R + o` across a callee** from RSP `R - 8` that writes `G` for its caller:
unchanged off `G` (above the callee's stack, mapped, not the runtime's). -/
theorem call_frame (hso : Sofar c σ1 lv tb d1) {m m' : MachineData} (hd : m.dmem = d1)
    (hrsp : rspOf m = c.R - 8#64) {G : BitVec 64 → Prop}
    (hs : SameOutside m.dmem m'.dmem fun p ↦ σ1.own p ∨
      scratch m (c.S + WalkMem.walkFrame) p ∨ G p ∨ (m.dmem.get? p).isNone) {o : Nat}
    (ho : o < 2448) (hG : ¬ G (c.R + BitVec.ofNat 64 o)) :
    m'.dmem.get? (c.R + BitVec.ofNat 64 o) = m.dmem.get? (c.R + BitVec.ofNat 64 o) := by
  subst hd
  have hst := hso.frame_stack (frame_in (c := c) o ho)
  refine hs _ fun h ↦ ?_
  rcases h with h | h | h | h
  · exact hso.rtPre.2.2.2.1 _ hst h
  · exact frame_notCallee hso hrsp ho (scratchRet_of_scratch h)
  · exact hG h
  · exact isSome_isNone (hso.stack_mapped hst) h

/-- **A callee's return** from RSP `R - 8` (`RtPost`; each byte of its result `G` one that was not
safe at `Ready`, on the call's stack or in a block handed out since, or the `Mem`'s table's; none
of the frame's kept bytes), the runtime given nothing, the live blocks kept, a new one made of the
runtime's or unmapped bytes. -/
theorem Go.call (h : Go c σ d σ1 d1) (hso : Sofar c σ1 lv tb d1) {m m' : MachineData}
    (hd : m.dmem = d1) (hrsp : rspOf m = c.R - 8#64) {G : BitVec 64 → Prop}
    (hpost : RtPost c.rt (c.S + WalkMem.walkFrame) σ1 σ' G m m')
    (hG : ∀ p, G p → Safe c σ d p → InTab c p)
    (hGF : ∀ o, KeepO o → ¬ G (c.R + BitVec.ofNat 64 o))
    (hgift : ∀ p, σ'.own p → σ1.own p ∨ (m.dmem.get? p).isNone)
    (hlive : ∀ x ∈ σ1.live, x ∈ σ'.live)
    (hnew : ∀ x ∈ σ'.live, x ∉ σ1.live →
      0 < x.2 ∧ ∀ p, InRange x.1 x.2 p → σ1.own p ∨ (m.dmem.get? p).isNone) :
    Go c σ d σ' m'.dmem := by
  subst hd
  have hback : ∀ p, σ1.own p ∨ (m.dmem.get? p).isNone → σ.own p ∨ (d.get? p).isNone := fun _ hp ↦ h.back hp
  refine ⟨fun p ho hp ↦ hpost.1.2 p (fun h' ↦ (h.own p (h'.elim id False.elim)).elim ho (isSome_isNone hp)) (h.kept p ho hp),
    fun p hs ht ↦ ?_,
    fun p hp ↦ hback p (hgift p hp), fun x hx ↦ hlive x (h.live x hx), fun x hx hn ↦ ?_,
    fun o ho ↦ ?_, ⟨hpost.threads.1.trans h.threads.1, hpost.threads.2.trans h.threads.2⟩⟩
  · refine (hpost.2.2.2.1 p fun hw ↦ ?_).trans (h.safe p hs ht)
    rcases hw with hw | hw | hw | hw
    · exact (h.own p hw).elim hs.1.1 (isSome_isNone hs.1.2)
    · exact hs.2 (scratchRet_of_scratch (scratch_callee hrsp hw))
    · exact ht (hG p hw hs)
    · exact isSome_isNone (h.kept p hs.1.1 hs.1.2) hw
  · by_cases hx1 : x ∈ σ1.live
    · exact h.fresh x hx1 hn
    · obtain ⟨h1, h2⟩ := hnew x hx hx1
      exact ⟨h1, fun p hp ↦ hback p (h2 p hp)⟩
  · have ho' : o < 2448 := by unfold KeepO at ho; omega
    exact (call_frame hso rfl hrsp hpost.2.2.2.1 ho' (hGF o ho)).trans (h.frame o ho)

/-- **A new block's bytes were not safe at `Ready`.** -/
theorem Go.new_unsafe (h : Go c σ d σ1 d1) {x : Region} (hx : x ∈ σ1.live) (hn : x ∉ σ.live)
    {p : BitVec 64} (hp : InRange x.1 x.2 p) : ¬ Safe c σ d p := fun hs ↦
  ((h.fresh x hx hn).2 p hp).elim hs.1.1 (isSome_isNone hs.1.2)

/-- **A block live at `Ready` keeps its bytes**: it is apart from the `Mem`. -/
theorem Go.live_eq (hL : Layout c) (h : Go c σ d σ' d') (hso : Sofar c σ lv tb d) {x : Region}
    (hx : x ∈ σ.live) {p : BitVec 64} (hp : InRange x.1 x.2 p) : d'.get? p = d.get? p := by
  refine h.safe p (hso.live_safe hx hp) fun ht ↦ ?_
  have hma : (c.ma, 768) ∈ objRegions c := List.mem_cons_of_mem _ List.mem_cons_self
  exact not_inRange_of_apart' (hso.objsLive _ hma x hx) (hL.objs_noWrap _ hma)
    (hso.apart.2.2 x hx).2.1 (ProverX64V3Clmul.Hints.inRange_sub (o := 48) (N := 648) (M := 768)
      (by decide) ht) hp

/-- **A word of the frame's kept bytes stays.** -/
theorem Go.word (h : Go c σ d σ' d') {o n v : Nat}
    (hw : WordAt d (c.R + BitVec.ofNat 64 o) n v) (ho : ∀ i < n, KeepO (o + i)) :
    WordAt d' (c.R + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.frame _ (ho i hi)

/-- **The frame's words at the loop's head stay** (`HeadSlots`). -/
theorem Go.slots (h : Go c σ d σ' d') {it : BitVec 64} (hs : HeadSlots c it d) :
    HeadSlots c it d' := by
  have w : ∀ (o : Nat) {v : Nat}, o + 8 ≤ 448 ∨ (552 ≤ o ∧ o + 8 ≤ 704) ∨
      (712 ≤ o ∧ o + 8 ≤ 768) ∨ (800 ≤ o ∧ o + 8 ≤ 1024) →
      WordAt d (c.R + BitVec.ofNat 64 o) 8 v → WordAt d' (c.R + BitVec.ofNat 64 o) 8 v :=
    fun o _ ho hw ↦ h.word hw fun i hi ↦ by unfold KeepO; omega
  exact ⟨w 8 (by decide) hs.ma, w 120 (by decide) hs.ra, w 272 (by decide) hs.la,
    w 320 (by decide) hs.res, w 440 (by decide) hs.pl, w 1016 (by decide) hs.plan8,
    w 760 (by decide) hs.plan16, w 752 (by decide) hs.plan40, w 1008 (by decide) hs.plan32,
    w 976 (by decide) hs.links, w 656 (by decide) hs.g, w 968 (by decide) hs.prog,
    w 1000 (by decide) hs.counts, w 992 (by decide) hs.rows, w 64 (by decide) hs.inTask,
    w 744 (by decide) hs.zero, w 984 (by decide) hs.mask, w 432 (by decide) hs.anon⟩

/-! ## The callees' environments -/

section Env

variable {yp : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {bl : List Region}

/-- The `Mem`'s table's bytes are the `Mem`'s, which the call writes. -/
theorem inTab_walkW {p : BitVec 64} (hp : InTab c p) : WalkMem.WalkW (c.virt d) bl p :=
  ⟨(c.ma, WalkMem.memBytes), List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self),
    ProverX64V3Clmul.Hints.inRange_sub (o := 48) (N := 648) (M := 768)
      (by decide) hp⟩

/-- **What the callees' environment reads is off the `Mem`'s table** (`SegRunPre`'s `wOk`,
`errConsts`, `runRo`; the `Mem`'s plan word lies past it). -/
theorem runFoot_offTab
    (hp : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads yp es bl tb (c.virt d))
    {p : BitVec 64} (hf : RunFoot c tb p) : ¬ InTab c p := fun ht ↦ by
  have hw := inTab_walkW (d := d) (bl := bl) ht
  obtain ⟨-, -, hK, -, hT, hro, hlk, hfr, hvt, her, -⟩ := hp.wOk p hw
  rcases hf with h | h | h | ⟨r, hr, h⟩ | (⟨l, hl, h⟩ | h | h) | h | h | ⟨q, hq, h⟩
  · exact hK h
  · exact hT h
  · obtain ⟨i, hi, rfl⟩ := InRange.exists h
    unfold InTab InRange at ht
    have e : c.ma + 728#64 + BitVec.ofNat 64 i - (c.ma + 48#64) = BitVec.ofNat 64 (680 + i) := by
      rw [BitVec.ofNat_add]
      have : BitVec.ofNat 64 680 = 728#64 - 48#64 := rfl
      rw [this]
      bv_omega
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
    omega
  · exact hro r hr h
  · exact hlk l hl h
  · exact hfr h
  · exact her h
  · exact hvt h
  · exact (hp.errConsts.2.2 p h).1 hw
  · exact (hp.runRo.2.2 p ⟨_, List.mem_map.mpr ⟨q, hq, rfl⟩, h⟩).1 hw

/-- **What `Prediction::args`' environment reads is off the `Mem`'s table** (`SegRunPre.segRo`). -/
theorem argsFoot_offTab
    (hp : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads yp es bl tb (c.virt d))
    {p : BitVec 64} (hf : ArgsFoot p) : ¬ InTab c p := fun ht ↦ by
  have hw := inTab_walkW (d := d) (bl := bl) ht
  have key : ∀ r ∈ segRunRoRegions, ¬ InRange r.1 r.2 p := fun r hr h ↦ by
    obtain ⟨i, hi, e⟩ := InRange.exists h
    exact ((hp.segRo.2.1 r hr).2.2.2 i hi).2.2.1 (e ▸ hw)
  rcases hf with h | ⟨q, hq, h⟩
  · exact key _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)) h
  · rw [argsConsts_len q hq] at h
    exact key (addrOf q.1, 16) (List.mem_append_right _ (List.mem_append_right _
      (List.mem_map.mpr ⟨q, hq, rfl⟩))) h

/-- **The callees' environment along part (b).** -/
theorem Go.runEnv (hL : Layout c) (h : Go c σ d σ' d') (hso : Sofar c σ lv tb d)
    (hp : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads yp es bl tb (c.virt d))
    (henv : RunEnv c σ tb d) : RunEnv c σ' tb d' :=
  (henv.swap h.own h.live).agree (fun p hq ↦ h.kept p (henv.kitSafe p hq).2.1 (henv.mapped hq)) fun p hf ↦
    h.safe p (RunFoot.safe hL hso henv hf) (runFoot_offTab hp hf)

/-- **`Prediction::args`' environment along part (b).** -/
theorem Go.argsEnv (h : Go c σ d σ' d')
    (hp : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads yp es bl tb (c.virt d))
    (henv : ArgsEnv c σ d) : ArgsEnv c σ' d' :=
  (henv.swap h.own).agree fun p hf ↦
    h.safe p (ArgsFoot.safe henv hf) (argsFoot_offTab hp hf)

end Env

/-! ## The prediction and the bounds -/

/-- An element of a `Vec` of live blocks keeps its bytes. -/
theorem Go.elem (hL : Layout c) (h : Go c σ d σ' d') (hso : Sofar c σ lv tb d) {a : BitVec 64}
    {hv : VecHdr} {len size : Nat} (hva : ProverAsm.Statement.TranscriptTier.VecHdrAt d a hv len)
    (hl : ∀ b ∈ hv.block size, b ∈ σ.live) {i : Nat} (hi : i < len) :
    SegWalk.AgreeAt d d' (hv.ptr + BitVec.ofNat 64 (size * i)) size := fun j hj ↦ by
  obtain ⟨r, hr, hin⟩ := vec_elem_in hva hi hj
  exact h.live_eq hL hso (hl r hr) hin

/-- **The prediction along part (b)**: its bytes at `R + 328` kept, its blocks live at `Ready`. -/
theorem Go.pred (hL : Layout c) (h : Go c σ d σ' d') (hso : Sofar c σ lv tb d)
    {p : Prediction Arg} {hc hd ha : VecHdr} (hp : PredAt d (c.R + 328#64) hc hd p)
    (hA : ArgsAt d (c.R + 384#64) ha p.args) (hcl : ∀ b ∈ hc.block 8, b ∈ σ.live)
    (hdl : ∀ b ∈ hd.block 8, b ∈ σ.live) (hal : ∀ b ∈ ha.block 48, b ∈ σ.live) :
    PredAt d' (c.R + 328#64) hc hd p ∧ ArgsAt d' (c.R + 384#64) ha p.args := by
  have hf : ∀ o n, (∀ i < n, KeepO (o + i)) →
      SegWalk.AgreeAt d d' (c.R + BitVec.ofNat 64 o) n := fun o n ho i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.frame _ (ho i hi)
  exact ⟨hp.agree (hf 328 96 fun i hi ↦ by unfold KeepO; omega)
      (fun i hi ↦ h.elem hL hso hp.cursors hcl hi) (fun i hi ↦ h.elem hL hso hp.dcurs hdl hi),
    hA.agree (hf 384 24 fun i hi ↦ by unfold KeepO; omega)
      fun i hi ↦ h.elem hL hso hA.hdr hal hi⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
