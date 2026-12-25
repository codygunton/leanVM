module

public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Free
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.Bridge

/-!
# `segments::run`'s links' static empty group (x86-64): in no live block, from step to step

`SegRunPre.emptyLive` says at the entry that the static empty group the links point to while empty
is in no live block. The loop's steps to `Ready` carry it to `Head`'s and `Ready`'s `pre`:

- `emptyLive_step`: across a callee that may free blocks and hand some out, off whose writes the
  group is: a block handed out is made of the runtime's memory, unmapped bytes or freed blocks, none
  of which holds a byte of the group;
- `emptyLive_walk`: across `walk::<Mem>`, from its precondition and the parts of its postcondition;
- `ObjsHeld.emptyLive`: after a merge, from the objects held.

A callee that changes the links must leave an empty table empty at the same group (`LinksKept`).
OPEN for `walk::<Mem>`: its postcondition does not say it. Producer: its loop's proof, whose steps
keep it (`WalkMem.Step.mask`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions LiveSwap)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr OffTable TableMem TableStep DlogTableAt tableNew inRange_off0)
open ProverX64V3Clmul.Execute.WalkMem (EmptyGroupOk WalkMemPre MemWalkKit walkFrame)
open ProverAsm.Commit.X64 (InRange.exists not_inRange_of_apart')

public section

/-- **An empty links' table was empty before, at the same group**: the `Mem` at `ma`, from memory `d`
to `d'`. -/
@[expose] def LinksKept (ma : BitVec 64) (d d' : DataMem) : Prop :=
  ∀ ctrl : BitVec 64, WordAt d' (ma + 696#64) 8 ctrl.toNat → WordAt d' (ma + 704#64) 8 0 →
    WordAt d (ma + 696#64) 8 ctrl.toNat ∧ WordAt d (ma + 704#64) 8 0

/-- `n` bytes below `a` and the eight at it end below `2 ^ 64`. -/
theorem stack_top {a n : Nat} (h1 : n ≤ a) (h2 : a + 8 ≤ 2 ^ 64) : a - n + (n + 8) ≤ 2 ^ 64 := by
  omega

variable {σ σ' : RtState} {m m' : MachineData} {S : Nat} {bl nb : List Region}

/-- **A block handed out holds no byte of `n` good bytes** apart from the live blocks: it is one of
the old blocks `bl`, or made of the runtime's memory, unmapped bytes or `bl`'s. -/
theorem apart_handed {a : BitVec 64} {n : Nat} (hn : 0 < n) (ha : NoWrap a n)
    (hg : ∀ p, InRange a n p → Good σ m.dmem p) (hlv : ∀ r ∈ σ.live, Apart a n r.1 r.2)
    (hla : LiveApart σ m.dmem) (hla' : LiveApart σ' m'.dmem) (hbl : ∀ b ∈ bl, b ∈ σ.live)
    {b : Region} (hb : b ∈ σ'.live)
    (hh : b ∈ bl ∨ Handed S σ σ' (InRegions bl) m m' b.1 b.2) : Apart a n b.1 b.2 := by
  rcases hh with hh | hh
  · exact hlv b (hbl b hh)
  refine apart_of_inRange hn (hla'.2.2 b hb).2.2.2.2.1 fun p hp hpb ↦ ?_
  obtain ⟨hi, he⟩ := eq_add_of_inRange hpb
  have hsrc := (hh.2.2 _ hi).1
  rw [he] at hsrc
  rcases hsrc with ho | hu | ⟨y, hy, hpy⟩
  · exact (hg p hp).1 ho
  · exact isSome_isNone (hg p hp).2 hu
  · have hyl := hbl y hy
    exact not_inRange_of_apart' (hlv y hyl) ha (hla.2.2 y hyl).2.1 hp hpy

variable [Kraken.Labels]

/-- The group's bytes are good: data memory the runtime does not own. -/
theorem group_good {ma ctrl : BitVec 64} {rs : List Region} (h : EmptyGroupOk σ m.dmem ma rs)
    (h1 : WordAt m.dmem (ma + 696#64) 8 ctrl.toNat) (h2 : WordAt m.dmem (ma + 704#64) 8 0)
    {p : BitVec 64} (hp : InRange ctrl 16 p) : Good σ m.dmem p := by
  obtain ⟨-, a20, a3, -, -⟩ := h ctrl h1 h2
  have a2 : BytesAt m.dmem ctrl (List.replicate 16 0xFF) := a20
  refine ⟨a3 p ⟨_, List.mem_singleton_self _, hp⟩, ?_⟩
  obtain ⟨i, hi, rfl⟩ := InRange.exists hp
  rw [a2 i (by simpa using hi)]
  rfl

/-- **The group is in no live block after a callee** that took `σ` to `σ'` (`RtPost`), given the bytes
`G`, the live blocks `bl` swapped for `nb`, each one of `bl` or handed out; the group is none of the
callee's stack or of `G`. -/
theorem emptyLive_step {rt : Runtime} {G : BitVec 64 → Prop} {ma : BitVec 64}
    (h : EmptyGroupOk σ m.dmem ma σ.live) (hla : LiveApart σ m.dmem)
    (hpost : RtPost rt S σ σ' G m m') (hbl : ∀ b ∈ bl, b ∈ σ.live) (hsw : LiveSwap σ σ' bl nb)
    (hnb : ∀ b ∈ nb, b ∈ bl ∨ Handed S σ σ' (InRegions bl) m m' b.1 b.2)
    (hl : LinksKept ma m.dmem m'.dmem)
    (hoff : ∀ ctrl : BitVec 64, WordAt m.dmem (ma + 696#64) 8 ctrl.toNat →
      WordAt m.dmem (ma + 704#64) 8 0 → ∀ p, InRange ctrl 16 p → ¬ scratch m S p ∧ ¬ G p) :
    EmptyGroupOk σ' m'.dmem ma σ'.live := by
  intro ctrl h1 h2
  obtain ⟨h1', h2'⟩ := hl ctrl h1 h2
  obtain ⟨a1, a20, -, a4, a5⟩ := h ctrl h1' h2'
  have a2 : BytesAt m.dmem ctrl (List.replicate 16 0xFF) := a20
  have hg : ∀ p, InRange ctrl 16 p → Good σ m.dmem p := fun p hp ↦ group_good h h1' h2' hp
  obtain ⟨-, -, hla', hso, hown, -⟩ := hpost
  refine ⟨a1, fun i hi ↦ ?_, ?_, a4, fun x hx ↦ ?_⟩
  · have hp : InRange ctrl 16 (ctrl + BitVec.ofNat 64 i) :=
      inRange_off0 (show i < 16 by simpa using hi)
    obtain ⟨hs, hG⟩ := hoff ctrl h1' h2' _ hp
    rw [hso _ fun hR ↦ hR.elim (hg _ hp).1 fun hR ↦ hR.elim hs fun hR ↦
      hR.elim hG (isSome_isNone (hg _ hp).2)]
    exact a2 i hi
  · rintro p ⟨x, hx, hp⟩ ho
    rw [List.mem_singleton] at hx
    subst hx
    exact (hown p ho).elim (hg p hp).1 fun hR ↦
      hR.elim (isSome_isNone (hg p hp).2) (hoff ctrl h1' h2' p hp).2
  · rcases (hsw x).1 hx with ⟨hx0, -⟩ | hxn
    · exact a5 x hx0
    · exact apart_handed (by decide) a1 hg a5 hla hla' hbl hx (hnb x hxn)

end

public section

variable [Host] {σ σ' : RtState} {tb tb' : Option GPowHdr} {bl : List Region}

/-- **The group is in no live block after `walk::<Mem>`**: from its precondition, the group in none
at the call (`he`), and its postcondition's parts; `hl` is OPEN (the module doc). -/
theorem emptyLive_walk {K : MemWalkKit} {rt : Runtime} {S : Nat}
    {plan : ProverAsm.Model.Execute.Plan} {prog : LeanVM.Semantics.LeanIsaProgram}
    {x : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {stop : ProverAsm.Model.Execute.Stop} {nb : List Region} {m m' : MachineData}
    (hp : WalkMemPre K rt S σ plan prog x es stop bl tb m)
    (he : EmptyGroupOk σ m.dmem (reg m .rdx) σ.live)
    (hpost : RtPost rt (S + walkFrame) σ σ' (fun p ↦ WalkMem.WalkW m bl p ∨ TableMem tb' p) m m')
    (hsw : LiveSwap σ σ' bl nb)
    (hnb : ∀ b ∈ nb, b ∈ bl ∨ Handed (S + walkFrame) σ σ' (InRegions bl) m m' b.1 b.2)
    (ht : DlogTableAt σ' m'.dmem tb') (hts : TableStep tb tb') (htn : ∀ b ∈ tableNew tb tb', b ∈ nb)
    (hl : LinksKept (reg m .rdx) m.dmem m'.dmem) :
    EmptyGroupOk σ' m'.dmem (reg m .rdx) σ'.live := by
  have hla : LiveApart σ m.dmem := hp.rt.2.2.1
  have hbl : ∀ b ∈ bl, b ∈ σ.live := fun b hb ↦ (hp.live b hb).1
  refine emptyLive_step he hla hpost hbl hsw hnb hl fun ctrl h1 h2 p hin ↦ ⟨fun hs ↦ ?_, ?_⟩
  · obtain ⟨a1, -, -, -, a5⟩ := hp.empty.1 ctrl h1 h2
    have hnw : NoWrap (rspOf m - BitVec.ofNat 64 (S + walkFrame)) (S + walkFrame + 8) := by
      obtain ⟨k1, k2, -⟩ := hp.rt.1
      unfold NoWrap
      rw [toNat_sub_ofNat_le k1]
      exact stack_top k1 k2
    exact not_inRange_of_apart' (a5 _ (List.mem_append_left _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self)))))) a1 hnw hin (scratchRet_of_scratch hs)
  · obtain ⟨a1, -, -, -, a5⟩ := hp.empty.1 ctrl h1 h2
    have hoff := hp.empty.2 ctrl h1 h2 (ctrl, 16) List.mem_cons_self
    rintro (⟨r, hr, hpr⟩ | h3 | ⟨g, hg, b, hb, hpb⟩)
    · have hr' : r ∈ [(reg m .rdi, walkResBytes), (reg m .rdx, WalkMem.memBytes),
          (reg m .rcx, runBytes), (reg m .r8, 24),
          (rspOf m - BitVec.ofNat 64 (S + walkFrame), S + walkFrame + 8)] ++ bl := by
        simp only [List.cons_append, List.nil_append, List.mem_cons] at hr ⊢
        rcases hr with hr | hr | hr | hr | hr
        · exact .inl hr
        · exact .inr (.inl hr)
        · exact .inr (.inr (.inl hr))
        · exact .inr (.inr (.inr (.inl hr)))
        · exact .inr (.inr (.inr (.inr (.inr hr))))
      exact not_inRange_of_apart' (a5 r hr') a1 (hp.disj.1 r hr) hin hpr
    · exact not_inRange_of_apart' hoff.1 a1 ht.2.1 hin h3
    · subst hg
      have hbl' := tableBlocks_live ht b hb
      refine not_inRange_of_apart' ?_ a1 hbl'.2.2 hin hpb
      cases tb with
      | some g0 =>
        have e : g = g0 := Option.some.inj (hts rfl)
        exact hoff.2 g0 rfl b (by rw [← e]; exact hb)
      | none =>
        exact apart_handed (by decide) a1 (fun q hq ↦ group_good he h1 h2 hq)
          (he ctrl h1 h2).2.2.2.2 hla hpost.2.2.1 hbl hbl'.1 (hnb b (htn b hb))

/-- **The group is in no live block where the objects are held** (after the merges). -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.ObjsHeld.emptyLive {c : Ctx} {d : DataMem}
    {w : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} (h : ObjsHeld c σ tb d w es bl) :
    EmptyGroupOk σ d c.ma σ.live := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEG⟩ := h
  intro ctrl h1 h2
  obtain ⟨a1, a2, a3, a4, a5⟩ := hEG ctrl h1 h2
  exact ⟨a1, a2, a3, a4, fun r hr ↦ a5 r (List.mem_append_left _ (List.mem_cons_of_mem _ hr))⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
