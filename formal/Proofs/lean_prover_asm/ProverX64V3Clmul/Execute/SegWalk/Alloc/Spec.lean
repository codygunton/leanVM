module

public import ProverX64V3Clmul.Execute.SegWalk.Alloc.Path
public import ProverX64V3Clmul.Execute.SegWalk.AllocKit.Lift
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Alloc` hint (x86-64): `Spec`

`spec`: from `Alloc`'s entry `.LBB520_76` (507) under `HandlerPre`, the hint `Alloc { ptr, size }`
(`HintAt`), the program and the pc's other copies (`HintLocals2`) and `next_free` at `524(%rsp)`.
The entry walk (`wStart`) stores `ptr` to `48(%rsp)` and the size in R12D, then jumps to the path
(4242). The machine at 4242 is the entry's but for those 4 frame bytes (`start_step`, a step of
the machine to itself, `PieceCore.at`), so `PathPre` holds there (`start_pre`) and `path_spec`
gives the path's end, which is the handler's (`HandlerNext.of_step`, `ErrOut.of_step`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Alloc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Execute (maxCells)
open FrameAddress (toNat_ofNat_lt wordAt_lt apart_shrink)
open ProverAsm.Runtime.LibcWitness (wordAt_of_write)

@[expose] public section

/-- The entry's ghosts: the frame from a callee's return slot (17), the hint (21). -/
def gS (c : HCtx) (j : Nat) : BitVec 64 :=
  if j = 17 then c.R - 8#64 else if j = 21 then c.q else 0

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {ptr size nf : Nat}

/-- The entry's environment. -/
abbrev ES (k : Nat) (c : HCtx) : Env := start.envAt k (gS c) c.m0

theorem ES_regions : (ES k c).regions = [(c.R - 8#64, frameBytes), (c.q, 12)] := by
  simp [Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, start, gS]

theorem start_wf (H : HandlerPre c) : (ES k c).WFRo := by
  have hreg := ES_regions (k := k) (c := c)
  have hA : Apart (c.R - 8#64) frameBytes c.q 12 :=
    (ProverX64V3Clmul.KeccakGkr.apart_symm (apart_shrink H.hint.frame (n' := 12) (by decide)))
  have hnw := H.hint.noWrap
  refine Env.wf_of_ro (by
      rw [hreg]
      exact ⟨⟨H.frame.mapped, H.frame.noWrap⟩,
        ⟨fun i hi ↦ H.hint.mapped i (by simp only [hintBytes]; omega),
          by show NoWrap c.q 12; unfold NoWrap at hnw ⊢; simp only [hintBytes] at hnw; omega⟩, trivial⟩) ?_
  intro r r' b b' n n' hr hne h1 h2
  rw [hreg] at h1 h2
  have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
  have hr'2 : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
  have hro : (ES k c).roRegions = [1] := rfl
  rw [hro, List.mem_singleton] at hr
  obtain rfl : r = 0 := by omega
  obtain rfl : r' = 1 := by omega
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    Prod.mk.injEq] at h1 h2
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨rfl, rfl⟩ := h2
  exact hA

theorem start_match (H : HandlerPre c) : Match (ES k c) start.S c.m0 := by
  have hreg := ES_regions (k := k) (c := c)
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw ↦ by cases hw) (fun p hp ↦ by cases hp)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
  simp only [start, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · show rspOf c.m0 = (ES k c).base 0 + BitVec.ofInt 64 8
    rw [Env.base_eq (by rw [hreg]; rfl), H.rsp]
    exact (BitVec.sub_add_cancel _ _).symm
  · show reg c.m0 .rdi = (ES k c).base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (by rw [hreg]; rfl), H.rdi, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]

/-- A `u32` of the hint, loaded. -/
theorem hint_u32 (hb : (ES k c).base 1 = c.q) {o v : Nat} (hw : WordAt c.m0.dmem (c.q + BitVec.ofNat 64 o) 4 v) :
    (Sym.load 1 o 4).eval (ES k c) = BitVec.ofNat 64 v :=
  load_word hb hw

/-- **A frame word away from `48` to `52`** is kept by a write there. -/
theorem keep_word (H : HFrame c) {d d' : DataMem} (hw : SameOutside d d' (InRange (c.R + 48#64) 4))
    {o n v : Nat} (hon : o + n ≤ 2800) (hsep : o + n ≤ 48 ∨ 52 ≤ o)
    (h : WordAt d (c.R + BitVec.ofNat 64 o) n v) : WordAt d' (c.R + BitVec.ofNat 64 o) n v := by
  have hnwF : NoWrap (c.R - 8#64) 2808 := H.frame.noWrap
  refine h.of_agree fun i hi ↦ hw _ fun hp ↦ ?_
  have e1 : c.R + BitVec.ofNat 64 o = c.R - 8#64 + BitVec.ofNat 64 (o + 8) := by
    rw [FrameAddress.sub8_add _ _ (by omega), Nat.add_sub_cancel]
  have e2 : c.R + 48#64 = c.R - 8#64 + BitVec.ofNat 64 56 := by
    rw [FrameAddress.sub8_add _ _ (by omega)]
  rw [e1] at hp
  rw [e2] at hp
  have := inRange_of_lt (c.R - 8#64 + BitVec.ofNat 64 (o + 8)) hi
  by_cases hn : n = 0
  · omega
  · exact not_both_off hnwF (o := o + 8) (k := n) (o' := 56) (k' := 4) (by omega) (by decide)
      (by omega) this hp

/-- **The entry's step to the path**: the machine at 4242 the entry's, but for `ptr` at `48`. -/
theorem start_step (H : HandlerPre c) {m1 : MachineData}
    (hw : SameOutside c.m0.dmem m1.dmem (InRange (c.R + 48#64) 4)) (hk : Kept c.m0.dmem m1.dmem) :
    SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W c.σ c.h c.s c.tb
      c.m0 m1 := by
  have hF : ∀ p, InRange (c.R + 48#64) 4 p → InRange (frameReg c.R).1 (frameReg c.R).2 p :=
    fun p hp ↦ PutKit.frIn_of (X := px c) (fr := [(48, 4)]) H.toHFrame
      (fun q hq ↦ by rw [List.mem_singleton.1 hq]; decide) _ (List.mem_singleton_self _) p hp
  have hs0 : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W c.σ c.h
      c.s c.tb c.m0 c.m0 :=
    SegStep.of_writes (X := fun _ ↦ False) H.on.rt.2.1 H.on.rt.2.2.1 H.on.rt.2.2.2.2.1
      H.on.held.live (fun _ h ↦ h) (fun _ _ ↦ rfl) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim)
      (fun _ _ _ _ h ↦ h) H.on.held rfl (fun _ h ↦ h.elim)
  exact SegStep.of_writes (X := InRange (c.R + 48#64) 4) H.on.rt.2.1 H.on.rt.2.2.1
    H.on.rt.2.2.2.2.1 H.on.held.live hk hw (fun p hp ↦ .inr (.inr (hF p hp)))
    (fun p hp ho ↦ H.frame.notOwned p ⟨_, List.mem_singleton_self _, hF p hp⟩ ho)
    (fun l hl i hi hp ↦ H.frame.got l hl i hi (hF _ hp))
    (H.on.held.agree hk fun p hf ↦ hw p fun hp ↦
      PutKit.frame_not_foot (X := px c) H.toHFrame hs0 (hF p hp) hf) rfl
    fun p hp ↦ mapped_byte H.frame.mapped (hF p hp)

/-- **`Alloc`'s contract**: from its entry (507), `Spec`. -/
theorem spec (hp : On ρ k c) (hE : ExecErrorNewE ρ c.rt c.S)
    (hI : CacheInsertE ρ c.rt c.S) (hcs : CacheSound c.s) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S) (H : HandlerPre c)
    (hh : HintAt c.m0.dmem c.q ptr size) (hL2 : HintLocals2 c.m0.dmem c.R c.prog c.pc)
    (hnf : WordAt c.m0.dmem (c.R + 524#64) 4 nf) : Spec ρ k c ptr size nf := by
  have hreg := ES_regions (k := k) (c := c)
  have hb0 : (ES k c).base 0 = c.R - 8#64 := Env.base_eq (by rw [hreg]; rfl)
  have hb1 : (ES k c).base 1 = c.q := Env.base_eq (by rw [hreg]; rfl)
  have hwf := start_wf (k := k) H
  have hin : start.In (ρ.Rd c.m0.dmem) (ρ.Wr c.m0.dmem) (gS c) :=
    cut_regs (ES_regions (k := 0)) ⟨fun i hi ↦ (hp.frameR _).reg i (show i < FrameAddress.frameBytes + 8 from hi), (hp.hintN (n := 12) (by decide)).reg (by decide), trivial⟩
  refine walkE hp.ok hp.code wStart hwf ⟨trivial, trivial⟩ (st := ⟨c.m0, _⟩) (fun r b n hb i hi ↦ (hin r b n hb i hi).1)
    (fun r b n hb hr i hi ↦ (hin r b n hb i hi).2 hr) rfl (start_match H) ⟨fun st hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  obtain ⟨hlim, hw48, hr12, hr15, hrbp, hrsp⟩ := ok_start
  obtain ⟨m1, pc⟩ := st
  have hpc' : pc = Host.addrOf (k + 4242) := hpc
  subst hpc'
  have hk : Kept c.m0.dmem m1.dmem := hm.kept_ro hwf
  -- The walk wrote only `48(%rsp)`'s 4 bytes.
  have hw : SameOutside c.m0.dmem m1.dmem (InRange (c.R + 48#64) 4) := fun p hp ↦
    hm.sameOutside_within hwf hlim p fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ hp (by
      simp only [List.mem_singleton] at hq
      subst hq
      rw [hreg] at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at h1 h2
      exact (PutKit.lim0_in (X := px c) (lo := 56) (hi := 60) H.toHFrame (by decide) (by decide)
        h1 h2).1)
  have hptr : WordAt m1.dmem (c.R + 48#64) 4 ptr := by
    have := wordAt_of_write hm (by rw [hreg]; rfl) (by decide) hw48 (x := ptr) (by
      rw [hint_u32 hb1 hh.1, toNat_ofNat_lt (by have := wordAt_lt hh.1; simp at this; omega)]
      exact Nat.mod_eq_of_lt (by simpa using wordAt_lt hh.1))
    rwa [FrameAddress.sub8_add _ _ (by decide)] at this
  have hrsp1 : rspOf m1 = c.R := by
    show m1.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (ES k c).base 0 + BitVec.ofInt 64 8 = _
    rw [hb0]
    exact BitVec.sub_add_cancel _ _
  have hr15' : reg m1 .r15 = reg c.m0 .r15 := hm.regs .r15 _ hr15
  have hsz : ((reg m1 .r12).setWidth 32).toNat = size := by
    have hs : size < 2 ^ 32 := by simpa using wordAt_lt hh.2
    show ((m1.regs.get64 .r12).setWidth 32).toNat = _
    rw [hm.regs .r12 _ hr12, hint_u32 hb1 hh.2, BitVec.toNat_setWidth, toNat_ofNat_lt (by omega)]
    exact Nat.mod_eq_of_lt hs
  have hdf : m1.df = false := hm.df.trans H.on.df
  have hs := start_step H hw hk
  have L := H.locals
  have kw := fun {o n v : Nat} (hon : o + n ≤ 2800) (hsep : o + n ≤ 48 ∨ 52 ≤ o)
    (h : WordAt c.m0.dmem (c.R + BitVec.ofNat 64 o) n v) ↦ keep_word H.toHFrame hw hon hsep h
  have hloc : HintLocals m1.dmem c.R c.sa c.fp c.prog c.pc :=
    ⟨by have := kw (o := 0) (n := 8) (by decide) (.inl (by decide))
          (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact L.seg)
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this,
      kw (by decide) (.inr (by decide)) L.fpW, L.fpLt,
      ⟨kw (by decide) (.inr (by decide)) L.c27.1, kw (by decide) (.inr (by decide)) L.c27.2⟩,
      kw (by decide) (.inr (by decide)) L.progW, kw (by decide) (.inr (by decide)) L.pcW,
      kw (by decide) (.inr (by decide)) L.cache⟩
  let c' := c.at c.σ c.h c.s c.tb m1
  have H' : PathPre c' ptr size nf :=
    { toPieceCore := PieceCore.at H.toPieceCore hs hrsp1 hdf rfl hloc
      r12 := hsz
      locals2 := ⟨kw (by decide) (.inr (by decide)) hL2.progW,
        kw (by decide) (.inl (by decide)) hL2.pcW⟩
      alloc := ⟨hptr, kw (by decide) (.inr (by decide)) hnf⟩ }
  have hkeep : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw c p →
      m1.dmem.get? p = c.m0.dmem.get? p := fun p _ hfw ↦
    (hw p fun h48 ↦ hfw (.inr (.inl (by
      have hnwF : NoWrap (c.R - 8#64) 2808 := H.frame.noWrap
      have e1 : c.R + 24#64 = c.R - 8#64 + BitVec.ofNat 64 32 := by
        rw [FrameAddress.sub8_add _ _ (by omega)]
      have e2 : c.R + 48#64 = c.R - 8#64 + BitVec.ofNat 64 56 := by
        rw [FrameAddress.sub8_add _ _ (by omega)]
      rw [e2] at h48
      rw [e1]
      have hnw32 : NoWrap (c.R - 8#64 + BitVec.ofNat 64 32) 28 := by
        unfold NoWrap at hnwF ⊢
        rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)]; omega
      have h' : c.R - 8#64 + BitVec.ofNat 64 56 =
          c.R - 8#64 + BitVec.ofNat 64 32 + BitVec.ofNat 64 24 := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [h'] at h48
      exact inRange_of_off hnw32 (by decide) h48))))
  have hsaved : ∀ r ∈ kept, reg m1 r = reg c.m0 r := fun r hr ↦ by
    simp only [kept, List.mem_singleton] at hr; subst hr; exact hr15'
  refine (path_spec (c := c') (hp.at H.sites hs (.refl _) hp.hin.room) hE hI hcs hO hG hSp H').monoR fun st h ↦ ?_
  rcases h with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | h
  · exact .inl ⟨h1, h2, h3, HandlerNext.of_step H.toHFrame hs hrsp1 rfl hsaved hkeep
      (fun _ h ↦ h) h4, h5⟩
  · exact .inr (.inl ⟨h1, h2, ErrOut.of_step H.toHFrame hs hrsp1 rfl hsaved hkeep (fun _ h ↦ h) h3
      fun eb he ↦ he.1.1.pos⟩)
  · exact .inr (.inr (.inl ⟨h1, h2, h3, ErrOut.of_step H.toHFrame hs hrsp1 rfl hsaved hkeep
      (fun _ h ↦ h) h4 fun eb he ↦ he.1.pos⟩))
  · exact .inr (.inr (.inr h))

end

end ProverX64V3Clmul.Execute.SegWalk.Alloc
