module

public import ProverX64V3Clmul.Execute.SegWalk.Put.Held
public import ProverX64V3Clmul.Execute.SegWalk.Glue
public import ProverX64V3Clmul.Execute.SegWalk.Callees
import ProverAsm.Heavy

/-!
# The handler's inlined `Segment::slot`, `observe` and `put` steps (x86-64)

`walk::<Segment>` inlines `Segment::slot` (`segments.rs:536`) at every cell access, and
`observe`'s and `put`'s writes after it. The pieces of `Xor`/`Mul` (and of the other handlers)
share these steps:

- `slot_own`: an own cell, in its page (`(%pgt)[c >> 16] + 32 · (c & 0xffff)`): the page's
  pointer in the page table, the cell there, `slot` keeping the machine;
- `over_step`: any other cell, through `Segment::over` (`OverSpec`): a step to `slot`'s machine,
  RAX the cell's place in its overlay bucket;
- `abandon_step`: `movb $1, 264(sa)`, a step to `s.abandon`;
- `event_step`: an event pushed into the events' `Vec` with its room already there (`16(sa)` the
  length, the element at `ptr + 32 · len`), a step to `s.event e`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (Segment SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {d : DataMem} {sa : BitVec 64}
  {h : SegHdrs} {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat}
  {gh : GPowHdr} {tb : Option GPowHdr} {W : BitVec 64 → Prop} {m m' : MachineData} {c : Nat}

omit [Kraken.Labels] in
/-- `slot` of an own cell: the cell in memory's pages, the machine kept. -/
theorem slot_own_eq (hc : s.own c = true) : s.slot c = (s.mem.cells c, s) := by
  simp [SegMem.slot, hc]

omit [Kraken.Labels] in
/-- `slot` of any other cell: `over`. -/
theorem slot_over_eq (hc : s.own c = false) : s.slot c = s.over c := by
  simp [SegMem.slot, hc]

/-- **An own cell's slot**, its page `c / 2^16` one of the `n`: the page's pointer in the page
table's slot, the cell `slot` gives at `cellAddr pg c`, the machine kept. -/
theorem slot_own (H : SegHeld σ d sa h s pg pgt ga n gh tb) (hc : s.own c = true)
    (hcn : c / pageCells < n) :
    WordAt d (pgt + BitVec.ofNat 64 (8 * (c / pageCells))) 8 (pg (c / pageCells)).toNat ∧
      CellAt d (cellAddr pg c) (s.slot c).1 ∧ (s.slot c).2 = s := by
  have hk : c < pageCells * n := by
    rw [Nat.div_lt_iff_lt_mul (by decide)] at hcn; rwa [Nat.mul_comm]
  have hr : segReads s.seg c = true := by
    simp only [segReads, Bool.or_eq_true]
    exact .inl hc
  rw [slot_own_eq hc]
  exact ⟨H.page _ hcn, H.cells c hk hr, rfl⟩

/-- **A slot through `Segment::over`**: `over`'s returned post (`OverSpec`, its argument `c`), `c`
not own, is a step to `slot`'s machine, RAX the cell's place in its overlay bucket, holding the
cell `slot` gives. -/
theorem over_step (hc : s.own c = false)
    (hp : SegCallPost rt S σ sa h s pg pgt ga n gh tb (s.over c).2 (fun _ ↦ False)
      (fun h' m' ↦ ∃ i ≤ h'.x.over.mask, (h'.x.over.ctrl i).toNat < 0x80 ∧
        h'.x.over.key i = c ∧ reg m' .rax = bucketAt h'.x.overCtrl i + 8#64 ∧
        CellAt m'.dmem (reg m' .rax) (s.over c).1) m m') :
    ∃ σ' h' tb', (∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r) ∧ m'.df = false ∧
      SegStep rt S σ sa h s pg pgt ga n gh tb (scratch m S) σ' h' (s.slot c).2 tb' m m' ∧
      ∃ i ≤ h'.x.over.mask, (h'.x.over.ctrl i).toNat < 0x80 ∧ h'.x.over.key i = c ∧
        reg m' .rax = bucketAt h'.x.overCtrl i + 8#64 ∧ CellAt m'.dmem (reg m' .rax) (s.slot c).1 := by
  obtain ⟨σ', h', tb', hsv, hdf, hs, hret⟩ := SegStep.of_post hp
  rw [slot_over_eq hc]
  exact ⟨σ', h', tb', hsv, hdf, hs.mono fun p hp ↦ hp.elim id False.elim, hret⟩

/-- **The abandoned flag set** (`movb $1, 264(sa)`), memory changed only in that byte: a step to
`s.abandon`. -/
theorem abandon_step (O : SegOn rt S σ sa h s pg pgt ga n gh tb m) (hk : Kept m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem (InRange (sa + 264#64) 1))
    (h1 : m'.dmem.get? (sa + 264#64) = some 1) :
    SegStep rt S σ sa h s pg pgt ga n gh tb W σ h s.abandon tb m m' := by
  have hnwS : NoWrap sa segBytes := O.held.disj.1 _ List.mem_cons_self
  have hseg : ∀ a, InRange (sa + 264#64) 1 a → InRange sa segBytes a := fun a ha ↦
    inRange_of_off (o := 264) (k := 1) hnwS (by decide) ha
  exact SegStep.of_writes (X := InRange sa segBytes) O.rt.2.1 O.rt.2.2.1 O.rt.2.2.2.2.1
    O.held.live hk (fun a ha ↦ hs a fun h ↦ ha (hseg a h)) (fun p hp ↦ .inl (.inl hp))
    (fun p hp ↦ O.held.notOwned p ⟨_, List.mem_cons_self, hp⟩)
    (fun l hl i hi hp ↦ O.held.got _ List.mem_cons_self l hl i hi hp)
    (O.held.abandon hk hs h1) rfl fun p hp ↦ mapped_byte (O.held.mapped _ List.mem_cons_self) hp

/-- The events' new element lies in the events' block, the machine's region. -/
theorem event_slot_in (H : SegHeld σ d sa h s pg pgt ga n gh tb)
    (hlt : s.seg.events.size < h.x.events.cap.toNat) {p : BitVec 64}
    (hp : InRange (h.x.events.ptr + BitVec.ofNat 64 (32 * s.seg.events.size)) 32 p) :
    InRegions h.blocks p := by
  have hcap : h.x.events.cap ≠ 0 := fun e0 ↦ by rw [e0] at hlt; simp at hlt
  have heb : (h.x.events.ptr, 32 * h.x.events.cap.toNat) ∈ h.blocks := by
    rw [blocks_eq]
    refine List.mem_append_left _ ?_
    simp only [VecHdr.block, hcap, ↓reduceIte, List.mem_singleton]
  have hnw : NoWrap h.x.events.ptr (32 * h.x.events.cap.toNat) :=
    H.disj.1 _ (mem_segRegions heb)
  exact ⟨_, heb, inRange_of_off (o := 32 * s.seg.events.size) (k := 32) hnw
    (by show 32 * s.seg.events.size + 32 ≤ 32 * h.x.events.cap.toNat; omega) hp⟩

/-- **An event pushed into the events' `Vec`, its room already there**: memory changed only in
the length (`16(sa)`), which holds the length plus one, and the new element (`ptr + 32 · len`),
which holds the event: a step to `s.event e`. -/
theorem event_step (O : SegOn rt S σ sa h s pg pgt ga n gh tb m) (hk : Kept m.dmem m'.dmem)
    {e : ProverAsm.Model.Segments.Event} (hlt : s.seg.events.size < h.x.events.cap.toNat)
    (hs : SameOutside m.dmem m'.dmem (fun p ↦ InRange (sa + 16#64) 8 p ∨
      InRange (h.x.events.ptr + BitVec.ofNat 64 (32 * s.seg.events.size)) 32 p))
    (hlen : WordAt m'.dmem (sa + 16#64) 8 (s.seg.events.size + 1))
    (he : EventAt m'.dmem (h.x.events.ptr + BitVec.ofNat 64 (32 * s.seg.events.size)) e) :
    SegStep rt S σ sa h s pg pgt ga n gh tb W σ h (s.event e) tb m m' := by
  have H := O.held
  have hnwS : NoWrap sa segBytes := H.disj.1 _ List.mem_cons_self
  have h16 : ∀ p, InRange (sa + 16#64) 8 p → InRange sa segBytes p := fun p hp ↦
    inRange_of_off (o := 16) (k := 8) hnwS (by decide) hp
  have hX : ∀ p, (InRange (sa + 16#64) 8 p ∨
      InRange (h.x.events.ptr + BitVec.ofNat 64 (32 * s.seg.events.size)) 32 p) →
      InRegions (segRegions sa ga pgt n pg h gh s.mem.g) p := fun p hp ↦ by
    rcases hp with hp | hp
    · exact ⟨_, List.mem_cons_self, h16 p hp⟩
    · obtain ⟨b, hb, hpb⟩ := event_slot_in H hlt hp
      exact ⟨b, mem_segRegions hb, hpb⟩
  refine SegStep.of_writes O.rt.2.1 O.rt.2.2.1 O.rt.2.2.2.2.1 H.live hk hs
    (fun p hp ↦ .inl (hp.elim (fun hp ↦ .inl (h16 p hp)) fun hp ↦ .inr (.inl (event_slot_in H hlt hp))))
    (fun p hp ↦ H.notOwned p (hX p hp))
    (fun l hl i hi hp ↦ by
      obtain ⟨r, hr, hpr⟩ := hX _ hp
      exact H.got r hr l hl i hi hpr)
    (H.event hk hlt (fun p _ h1 h2 ↦ hs p fun h ↦ h.elim h1 h2) hlen he) rfl fun p hp ↦ by
      rcases hp with hp | hp
      · exact mapped_byte (H.mapped _ List.mem_cons_self) (h16 p hp)
      · obtain ⟨b, hb, hpb⟩ := event_slot_in H hlt hp
        exact mapped_byte (H.live b hb).2.1 hpb

end

#guard_axioms slot_own
#guard_axioms over_step
#guard_axioms abandon_step
#guard_axioms event_step

end ProverX64V3Clmul.Execute.SegWalk.Arith
