module

public import ProverX64V3Clmul.Execute.SegRun.Top.AgreeObjs
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Free

/-!
# `segments::run`'s cuts (x86-64): the facts' bytes are safe

A byte is *safe* (`Safe`) when it is good (`Good`: data memory the runtime does not own) and off
the call's stack and return address (`scratchRet`). A leaf that writes only the frame, and a call
into the runtime that writes only its own scratch stack, what the runtime owns, and unmapped
memory (`RtPost` with no bytes given), change no safe byte. Every byte the objects
(`ObjsFoot`), the callees' environment (`RunFoot`) and `Prediction::args`' environment (`ArgsFoot`)
read is safe (`ObjsFoot.safe`, `RunFoot.safe`, `ArgsFoot.safe`), so their agreement lemmas
(`ObjsHeld.agree`, `RunEnv.agree`, `ArgsEnv.agree`) carry them across both.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce (runRoData segRunFrame)
open ProverAsm.Commit.X64 (InRange.exists not_inRange_of_apart')
open ProverX64V3Clmul.Execute.SegRun.Args (argsConsts emptyTableLabel)

public section

variable [Host] {c : Ctx} {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d : DataMem}

/-- **A safe byte**: good (data memory the runtime does not own), off the call's stack and return
address. -/
@[expose] def Safe (c : Ctx) (σ : RtState) (d : DataMem) (p : BitVec 64) : Prop :=
  Good σ d p ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) p

/-- A live block's bytes are safe. -/
theorem Sofar.live_safe (h : Sofar c σ lv tb d) {x : Region} (hx : x ∈ σ.live) {p : BitVec 64}
    (hp : InRange x.1 x.2 p) : Safe c σ d p :=
  ⟨live_good h.apart hx hp,
    not_inRange_of_apart' (h.stackLive x hx) (h.apart.2.2 x hx).2.1 h.stack_noWrap hp⟩

/-- An object's bytes are safe. -/
theorem Sofar.obj_safe (hL : Layout c) (h : Sofar c σ lv tb d) {r : Region} (hr : r ∈ objRegions c)
    {p : BitVec 64} (hp : InRange r.1 r.2 p) : Safe c σ d p := by
  have hw := h.wOk p (.inr ⟨r, List.mem_append_left _ hr, hp⟩)
  exact ⟨⟨hw.1, hw.2.2.2.2⟩,
    not_inRange_of_apart' (h.objsOff r hr) (hL.objs_noWrap r hr) h.stack_noWrap hp⟩

/-- The pool's environment reads `POOL`'s `Once` word. -/
theorem Sofar.pool_reads (h : Sofar c σ lv tb d) {i : Nat} (hi : i < 4) :
    c.E.reads σ (c.virt d) (addrOf ProverAsm.Runtime.poolLabel + 8#64 + BitVec.ofNat 64 i) :=
  c.E.poolReads _ _ _ h.next.ok i hi

/-- `POOL`'s `Once` word is safe: a callee keeps it, so the pool stays set up. -/
theorem Sofar.pool_safe (h : Sofar c σ lv tb d) {i : Nat} (hi : i < 4) :
    Safe c σ d (addrOf ProverAsm.Runtime.poolLabel + 8#64 + BitVec.ofNat 64 i) :=
  have r := h.reads _ (h.pool_reads hi)
  ⟨⟨r.1, r.2.2⟩, r.2.1⟩

/-- A byte the pool's environment reads is in none of the call's own blocks and in no object. -/
theorem Sofar.pool_off (h : Sofar c σ lv tb d) {i : Nat} (hi : i < 4) {r : Region} (hr : r ∈ objRegions c ++ lv) :
    ¬ InRange r.1 r.2 (addrOf ProverAsm.Runtime.poolLabel + 8#64 + BitVec.ofNat 64 i) := fun hin ↦
  (h.wOk _ (.inr ⟨r, hr, hin⟩)).2.2.1 (h.pool_reads hi)

/-- An area's bytes are safe. -/
theorem Area.safe {a : BitVec 64} {n : Nat} (h : Area c σ d a n) {p : BitVec 64}
    (hp : InRange a n p) : Safe c σ d p := by
  obtain ⟨i, hi, rfl⟩ := InRange.exists hp
  exact ⟨⟨h.2.2.2 i hi, h.1 i hi⟩, h.2.2.1 i hi⟩

/-- A constant's bytes (`ConstArea`, mapped) are safe, the call's stack not wrapping. -/
theorem constArea_safe0
    (hs : NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8))
    {a : BitVec 64} {n : Nat} (hA : ConstArea σ (c.virt d) (c.S + segRunFrame) a n) {p : BitVec 64}
    (hp : InRange a n p) (hm : (d.get? p).isSome) : Safe c σ d p := by
  obtain ⟨hnw, hap, hno⟩ := hA
  obtain ⟨i, hi, rfl⟩ := InRange.exists hp
  exact ⟨⟨hno i hi, hm⟩, not_inRange_of_apart' hap hnw hs (inRange_off0 hi)⟩

/-- A constant's bytes (`ConstArea`, mapped) are safe. -/
theorem constArea_safe (h : Sofar c σ lv tb d) {a : BitVec 64} {n : Nat}
    (hA : ConstArea σ (c.virt d) (c.S + segRunFrame) a n) {p : BitVec 64} (hp : InRange a n p)
    (hm : (d.get? p).isSome) : Safe c σ d p :=
  constArea_safe0 h.stack_noWrap hA hp hm

omit [Host] in
/-- The 16-byte constants of `Prediction::args` are 16 bytes. -/
theorem argsConsts_len : ∀ q ∈ argsConsts, q.2.length = 16 := by
  simp [argsConsts]

omit [Host] in
/-- `segments::run`'s constant pools are 16 bytes. -/
theorem runRoData_len : ∀ q ∈ runRoData, q.2.length = 16 := by
  simp [runRoData]

/-- **What `Prediction::args`' environment reads is safe.** -/
theorem ArgsFoot.safe (h : ArgsEnv c σ d) {p : BitVec 64} (hp : ArgsFoot p) : Safe c σ d p := by
  rcases hp with hp | ⟨q, hq, hp⟩
  · exact h.table.safe hp
  · rw [argsConsts_len q hq] at hp
    exact (h.consts q hq).1.safe hp

omit [Host] in
/-- `FROBENIUS`' bytes are data memory. -/
theorem frob_mapped {a : BitVec 64} (hf : Field.Inv.FrobeniusAt d a) {i : Nat} (hi : i < 6144) :
    (d.get? (a + BitVec.ofNat 64 i)).isSome := by
  have hj : i / 2048 < 3 := by omega
  have hk : i % 2048 / 8 < 256 := by omega
  have hn : 2048 * (i / 2048) + (8 * (i % 2048 / 8) + i % 8) = i := by omega
  have e := hf _ hj _ hk (i % 8) (by simp only [List.length_map, List.length_range]; omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add, hn] at e
  rw [e]
  rfl

/-- **What the callees' environment reads is safe.** -/
theorem RunFoot.safe (hL : Layout c) (h : Sofar c σ lv tb d) (henv : RunEnv c σ tb d)
    {p : BitVec 64} (hp : RunFoot c tb p) : Safe c σ d p := by
  rcases hp with hp | hp | hp | ⟨q, hq, hp⟩ | (⟨l, hl, hp⟩ | hp) | hp | ⟨r, hr, hp⟩ | ⟨q, hq, hp⟩
  · obtain ⟨h1, h2, h3, -⟩ := henv.readsOk p hp
    exact ⟨⟨h2, h1⟩, h3⟩
  · exact ⟨table_good henv.table.1 h.apart hp, henv.table_off h hp⟩
  · obtain ⟨i, hi, rfl⟩ := InRange.exists hp
    refine h.obj_safe hL (r := (c.ma, WalkMem.memBytes)) (by simp [objRegions]) ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_off0 (show 728 + i < 768 by omega)
  · exact (henv.ro q hq).safe hp
  · obtain ⟨hb, -, hca⟩ := henv.consts.1.1 l hl
    obtain ⟨i, hi, rfl⟩ := InRange.exists hp
    refine constArea_safe h hca (inRange_off0 hi) ?_
    have e : d.get? (addrOf l + BitVec.ofNat 64 i) = _ :=
      hb i (by simpa [Field.Inv.spillBytes] using hi)
    rw [e]
    rfl
  · obtain ⟨i, hi, rfl⟩ := InRange.exists hp
    exact constArea_safe h henv.consts.1.2.2 (inRange_off0 hi) (frob_mapped henv.consts.1.2.1.1 hi)
  · obtain ⟨i, hi, rfl⟩ := InRange.exists hp
    exact constArea_safe h henv.consts.2.2.1 (inRange_off0 hi) (henv.consts.2.1.1.1 i hi)
  · obtain ⟨i, hi, rfl⟩ := InRange.exists hp
    exact constArea_safe h (henv.errConsts.1.2 r hr) (inRange_off0 hi)
      (errBytesAt_mapped henv.errConsts.1.1 hr i hi)
  · rw [runRoData_len q hq] at hp
    exact (henv.runRo q hq).1.safe hp

/-- **What the segment workers' kit reads is safe** (`RunEnv.kitSafe`). -/
theorem RunEnv.kit_safe (henv : RunEnv c σ tb d) {p : BitVec 64}
    (hp : InRegions c.KS.ro p ∨ c.KS.reads p) : Safe c σ d p :=
  ⟨⟨(henv.kitSafe p hp).2.1, (henv.kitSafe p hp).1⟩, (henv.kitSafe p hp).2.2⟩

/-- **What the objects read is safe**, their blocks `bl` live. -/
theorem ObjsFoot.safe (hL : Layout c) (h : Sofar c σ lv tb d) (henv : RunEnv c σ tb d)
    {w : ProverAsm.Model.Execute.WalkState ProverAsm.Model.Hints.GPow}
    {es : List ProverAsm.Model.Trace.Emit} {bl : List Region} (ho : ObjsHeld c σ tb d w es bl)
    (hbl : ∀ r ∈ bl, r ∈ σ.live) {p : BitVec 64} (hp : ObjsFoot c tb d bl p) : Safe c σ d p := by
  rcases hp with hp | hp | hp | ⟨r, hr, hp⟩ | hp | hp | ⟨ctrl, h1, h2, hp⟩
  · exact h.obj_safe hL (r := (c.ma, WalkMem.memBytes)) (by simp [objRegions]) hp
  · exact h.obj_safe hL (r := (c.ra, SegRun.runBytes)) (by simp [objRegions]) hp
  · exact h.obj_safe hL (r := (c.la, 24)) (by simp [objRegions]) hp
  · exact h.live_safe (hbl r hr) hp
  · exact RunFoot.safe hL h henv (.inl hp)
  · exact RunFoot.safe hL h henv (.inr (.inl hp))
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hEG⟩ := ho
    obtain ⟨a1, a2, a3, -, a5⟩ := hEG ctrl h1 h2
    obtain ⟨i, hi, rfl⟩ := InRange.exists hp
    refine ⟨⟨a3 _ ⟨_, List.mem_singleton_self _, hp⟩, ?_⟩,
      not_inRange_of_apart' (a5 _ (List.mem_append_left _ List.mem_cons_self)) a1 h.stack_noWrap
        hp⟩
    rw [a2 i (by simpa using hi)]
    rfl

/-- **A safe byte stays** across a change of memory confined to the frame (`R - 8`'s `2456`
bytes, the call's stack), the runtime's bytes and unmapped ones. -/
theorem Safe.keep (_h : Sofar c σ lv tb d) {d' : DataMem}
    (hso : SameOutside d d' fun q ↦ σ.own q ∨ scratchRet c.m0 (c.S + segRunFrame) q ∨
      (d.get? q).isNone) {p : BitVec 64} (hp : Safe c σ d p) : d'.get? p = d.get? p :=
  hso p fun hq ↦ by
    rcases hq with hq | hq | hq
    · exact hp.1.1 hq
    · exact hp.2 hq
    · exact isSome_isNone hp.1.2 hq

end

end ProverX64V3Clmul.Execute.SegRun.Top
