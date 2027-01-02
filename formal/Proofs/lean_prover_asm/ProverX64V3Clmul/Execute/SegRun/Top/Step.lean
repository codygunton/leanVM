module

public import ProverX64V3Clmul.Execute.SegRun.Top.AllocCall
public import ProverX64V3Clmul.Execute.SegRun.Top.Safe

/-!
# `segments::run`'s cuts (x86-64): the environments and the objects across a step

A *step* (`Step c σ d σ' d'`) keeps memory mapped, changes no safe byte (`Safe`), gives the
runtime only bytes it owned or unmapped ones, keeps every live block live, and makes live only
blocks of the runtime's or unmapped bytes. A leaf that writes only the call's stack
(`Step.leaf`) and a call of `__rust_alloc` (`Step.alloc`) are steps.

Across a step the callees' environment, `Prediction::args`' and the objects stay
(`RunEnv.step`, `ArgsEnv.step`, `ObjsHeld.step`): first the runtime's state (`*.swap`, memory
fixed: a byte the facts need not the runtime's and mapped is not the runtime's after), then memory
(`*.agree`, on what they read, safe: `*Foot.safe`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints

open ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

open ProverAsm.Commit.X64 (InRange.exists)

public section

variable [Host] {c : Ctx} {σ σ' : RtState} {lv : List Region} {tb : Option GPowHdr}
  {d d' : DataMem}

/-- **A step** from the runtime at `σ`, memory `d`, to `σ'`, `d'`. -/
structure Step (c : Ctx) (σ : RtState) (d : DataMem) (σ' : RtState) (d' : DataMem) : Prop where
  kept : KeptOff σ.own d d'
  safe : ∀ p, Safe c σ d p → d'.get? p = d.get? p
  own : ∀ p, σ'.own p → σ.own p ∨ (d.get? p).isNone
  live : ∀ x ∈ σ.live, x ∈ σ'.live
  fresh : ∀ x ∈ σ'.live, x ∉ σ.live →
    0 < x.2 ∧ ∀ p, InRange x.1 x.2 p → σ.own p ∨ (d.get? p).isNone
  threads : SameThreads σ σ'

/-- **A leaf's step**: memory kept mapped, changed only on the call's stack. -/
theorem Step.leaf (hk : Kept d d') {W : BitVec 64 → Prop} (hso : SameOutside d d' W)
    (hW : ∀ p, W p → scratchRet c.m0 (c.S + segRunFrame) p) : Step c σ d σ d' :=
  ⟨fun p _ ↦ hk p, fun p hp ↦ hso p fun hw ↦ hp.2 (hW p hw), fun _ h ↦ .inl h, fun _ h ↦ h,
    fun _ hx hnx ↦ absurd hx hnx, rfl, rfl⟩

/-- **`__rust_alloc`'s step** (`Allocated`), called from RSP `R - 8`. -/
theorem Step.alloc {m m' : MachineData} (hrsp : rspOf m = c.R - 8#64) {q : BitVec 64} {n : Nat}
    {al : BitVec 64 → Prop} (ha : Allocated c.rt (c.S + WalkMem.walkFrame) σ σ' m m' q n al Host.refuses) :
    Step c σ m.dmem σ' m'.dmem := by
  obtain ⟨hpost, hcase, -⟩ := ha
  refine ⟨fun p hp ↦ hpost.1.2 p fun h ↦ h.elim hp id, fun p hp ↦ hpost.2.2.2.1 p fun h ↦ ?_,
    fun x hx ↦ (hpost.2.2.2.2.1 x hx).elim .inl fun h' ↦ h'.elim .inr False.elim,
    fun x hx ↦ ?_, fun x hx hnx ↦ ?_, hpost.2.2.2.2.2.2⟩
  · rcases h with h | h | h | h
    · exact hp.1.1 h
    · exact hp.2 (scratchRet_of_scratch (scratch_callee hrsp h))
    · exact h
    · exact isSome_isNone hp.1.2 h
  · rcases hcase with ⟨-, hl, -⟩ | ⟨-, -, -, hl⟩
    · rw [hl.1]; exact hx
    · rw [hl]; exact List.mem_cons_of_mem _ hx
  · rcases hcase with ⟨-, hl, -⟩ | ⟨-, hH, -, hl⟩
    · rw [hl] at hx; exact absurd hx hnx
    · have hpos := (hpost.2.2.1.2.2 x hx).2.2.2.2.1
      rw [hl] at hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · refine ⟨hpos, fun p hp ↦ ?_⟩
        obtain ⟨i, hi, rfl⟩ := InRange.exists hp
        obtain ⟨hsrc, -⟩ := hH.2.2 i hi
        exact hsrc.elim .inl fun h ↦ h.elim .inr False.elim
      · exact absurd hx' hnx

/-- An area with the runtime at `σ'`, a byte it owns one `σ` owned or unmapped. -/
theorem Area.swap {a : BitVec 64} {n : Nat} (h : Area c σ d a n)
    (hown : ∀ p, σ'.own p → σ.own p ∨ (d.get? p).isNone) : Area c σ' d a n :=
  ⟨h.1, h.2.1, h.2.2.1, fun i hi ho ↦ (hown _ ho).elim (h.2.2.2 i hi) (isSome_isNone (h.1 i hi))⟩

/-- A constant's area, mapped, with the runtime at `σ'`. -/
theorem ConstArea.swap {m : MachineData} {S : Nat} {a : BitVec 64} {n : Nat}
    (h : ConstArea σ m S a n) (hm : ∀ i < n, (m.dmem.get? (a + BitVec.ofNat 64 i)).isSome)
    (hown : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone) : ConstArea σ' m S a n :=
  ⟨h.1, h.2.1, fun i hi ho ↦ (hown _ ho).elim (h.2.2 i hi) (isSome_isNone (hm i hi))⟩

/-- **The callees' environment with the runtime at `σ'`**, memory fixed. -/
theorem RunEnv.swap (h : RunEnv c σ tb d) (hown : ∀ p, σ'.own p → σ.own p ∨ (d.get? p).isNone)
    (hlive : ∀ x ∈ σ.live, x ∈ σ'.live) : RunEnv c σ' tb d := by
  have nown : ∀ p, ¬ σ.own p → (d.get? p).isSome → ¬ σ'.own p := fun p h1 h2 ho ↦
    (hown p ho).elim h1 (isSome_isNone h2)
  obtain ⟨hl, hf, hfa⟩ := h.consts.1
  obtain ⟨hmap, -, hno, -, -⟩ := h.table.1
  refine ⟨h.shared, fun p hp ↦ ?_, h.jt, h.wconsts, h.roTable, h.constsTable,
    fun r hr ↦ (h.ro r hr).swap hown,
    ⟨⟨fun l hlm ↦ ⟨(hl l hlm).1, (hl l hlm).2.1, ConstArea.swap (hl l hlm).2.2 (fun i hi ↦ by
        rw [(hl l hlm).1 i (by simpa [Field.Inv.spillBytes] using hi)]; rfl) hown⟩,
      ⟨hf.1, ⟨hf.2.1.1, ConstArea.swap hf.2.1.2 (fun i hi ↦ hf.2.1.1 i hi) hown⟩, hf.2.2⟩,
      ConstArea.swap hfa (fun i hi ↦ frob_mapped hf.1 hi) hown⟩, h.consts.2.1,
      ConstArea.swap h.consts.2.2.1 (fun i hi ↦ h.consts.2.1.1.1 i hi) hown, h.consts.2.2.2⟩,
    ⟨DlogTableAt.swap h.table.1 (fun p hp ↦ nown p (hno p hp) ?_) ?_, h.table.2.1, h.table.2.2⟩,
    ⟨⟨h.errConsts.1.1, fun r hr ↦
      ConstArea.swap (h.errConsts.1.2 r hr) (errBytesAt_mapped h.errConsts.1.1 hr) hown⟩,
      h.errConsts.2⟩,
    fun q hq ↦ ⟨(h.runRo q hq).1.swap hown, (h.runRo q hq).2.1, (h.runRo q hq).2.2⟩,
    fun p hp ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h.readsOk p hp
    exact ⟨h1, nown p h2 h1, h3, h4⟩
  · obtain ⟨r, hr, hin⟩ := hp
    rw [List.mem_singleton] at hr
    subst hr
    obtain ⟨i, hi, rfl⟩ := InRange.exists hin
    exact hmap i hi
  · intro g hg b hb
    subst hg
    exact hlive b ((tableBlocks_live h.table.1) b hb).1
  · obtain ⟨h1, h2, h3⟩ := h.kitSafe p hp
    exact ⟨h1, nown p h2 h1, h3⟩

/-- **`Prediction::args`' environment with the runtime at `σ'`**, memory fixed. -/
theorem ArgsEnv.swap (h : ArgsEnv c σ d) (hown : ∀ p, σ'.own p → σ.own p ∨ (d.get? p).isNone) :
    ArgsEnv c σ' d :=
  ⟨h.table.swap hown, h.tableWords, fun q hq ↦ ⟨(h.consts q hq).1.swap hown, (h.consts q hq).2⟩,
    h.groupPool⟩

/-- **The objects with the runtime at `σ'`**, memory fixed: what the runtime owns more is unmapped, the live blocks stay, and a new one is the runtime's or
unmapped. -/
theorem ObjsHeld.swapRt {w : ProverAsm.Model.Execute.WalkState ProverAsm.Model.Hints.GPow}
    {es : List ProverAsm.Model.Trace.Emit} {bl : List Region} (ho : ObjsHeld c σ tb d w es bl)
    (hown : ∀ q, σ'.own q → σ.own q ∨ (d.get? q).isNone) (hlive : ∀ x ∈ σ.live, x ∈ σ'.live)
    (hfresh : ∀ x ∈ σ'.live, x ∉ σ.live → 0 < x.2 ∧ ∀ q, InRange x.1 x.2 q → σ.own q ∨ (d.get? q).isNone) : ObjsHeld c σ' tb d w es bl := by
  obtain ⟨hm, hs', ent, hc, pcs, rh, hk, hM, hR, hE, h240, hRS, hV, hH, hbl, ⟨hEG, hAl⟩⟩ := ho
  refine ⟨hm, hs', ent, hc, pcs, rh, hk, ?_, hR, hE, h240, hRS, hV, hH, hbl, ⟨?_, hAl⟩⟩
  · refine hM.frame (d' := d) (fun _ _ ↦ rfl) (fun b hb ↦ hlive b (hM.live b hb).1)
      (fun g hg b hb ↦ ?_) (fun b hb hnb p hin hma ↦ ?_) (G := fun _ ↦ False)
      (fun p ho ↦ (hown p ho).elim .inl fun h ↦ .inr (.inl h)) (fun _ h ↦ False.elim h)
    · subst hg
      exact hlive b ((tableBlocks_live hM.table) b hb).1
    · obtain ⟨i, hi, rfl⟩ := InRange.exists hma
      rcases (hfresh b hb hnb).2 _ hin with ho | hn
      · exact hM.notOwned _ ⟨_, List.mem_cons_self, inRange_off0 hi⟩ ho
      · exact isSome_isNone (hM.mapped i hi) hn
  · intro ctrl h1 h2
    obtain ⟨a1, a2, a3, a4, a5⟩ := hEG ctrl h1 h2
    have hgood : ∀ p, InRange ctrl 16 p → ¬ σ.own p ∧ (d.get? p).isSome := fun p hp ↦ by
      refine ⟨a3 _ ⟨_, List.mem_singleton_self _, hp⟩, ?_⟩
      obtain ⟨i, hi, rfl⟩ := InRange.exists hp
      rw [a2 i (by simpa using hi)]
      rfl
    refine ⟨a1, a2, fun p hp ho ↦ ?_, a4, fun r hr ↦ ?_⟩
    · obtain ⟨r, hr, hin⟩ := hp
      rw [List.mem_singleton] at hr
      subst hr
      obtain ⟨g1, g2⟩ := hgood p hin
      exact (hown p ho).elim g1 (isSome_isNone g2)
    · rcases List.mem_append.mp hr with hr | hr
      swap
      · exact a5 _ (List.mem_append_right _ hr)
      rcases List.mem_cons.mp hr with rfl | hr
      · exact a5 _ (List.mem_append_left _ List.mem_cons_self)
      · by_cases hx : r ∈ σ.live
        · exact a5 _ (List.mem_append_left _ (List.mem_cons_of_mem _ hx))
        · obtain ⟨hpos, hbad⟩ := hfresh r hr hx
          exact apart_of_inRange (by decide) hpos fun p h1 h2 ↦ by
            obtain ⟨g1, g2⟩ := hgood p h1
            exact (hbad p h2).elim g1 (isSome_isNone g2)

/-- **The objects with the runtime at `σ'`**, memory fixed, across a step's runtime. -/
theorem ObjsHeld.swap {w : ProverAsm.Model.Execute.WalkState ProverAsm.Model.Hints.GPow}
    {es : List ProverAsm.Model.Trace.Emit} {bl : List Region} (ho : ObjsHeld c σ tb d w es bl)
    (hs : Step c σ d σ' d') : ObjsHeld c σ' tb d w es bl := ho.swapRt hs.own hs.live hs.fresh

/-- **The callees' environment across a step.** -/
theorem RunEnv.step (hL : Layout c) (h : Sofar c σ lv tb d) (henv : RunEnv c σ tb d)
    (hs : Step c σ d σ' d') : RunEnv c σ' tb d' :=
  (henv.swap hs.own hs.live).agree (fun p hp ↦ hs.kept p (henv.kitSafe p hp).2.1 (henv.mapped hp)) fun p hp ↦ hs.safe p (RunFoot.safe hL h henv hp)

/-- **`Prediction::args`' environment across a step.** -/
theorem ArgsEnv.step (h : ArgsEnv c σ d) (hs : Step c σ d σ' d') : ArgsEnv c σ' d' :=
  (h.swap hs.own).agree fun p hp ↦ hs.safe p (ArgsFoot.safe h hp)

/-- **The objects across a step**, their blocks `bl` live. -/
theorem ObjsHeld.step (hL : Layout c) (h : Sofar c σ lv tb d) (henv : RunEnv c σ tb d)
    {w : ProverAsm.Model.Execute.WalkState ProverAsm.Model.Hints.GPow}
    {es : List ProverAsm.Model.Trace.Emit} {bl : List Region} (ho : ObjsHeld c σ tb d w es bl)
    (hbl : ∀ r ∈ bl, r ∈ σ.live) (hs : Step c σ d σ' d') : ObjsHeld c σ' tb d' w es bl :=
  (ho.swap hs).agree fun p hp ↦ hs.safe p (ObjsFoot.safe hL h henv ho hbl hp)

end

end ProverX64V3Clmul.Execute.SegRun.Top
