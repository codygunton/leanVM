module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.Frame
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Stop
public import Bridge.ProverAsm.Statement.RawVec

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: an observe's steps

An inlined `observe(x)` (`Segment::observe`, `segments.rs:572`), for any cell `x`, on the machine
at a cut (`PC.SegH`), the semantic steps the walks' leaves take:

- `SegH.init`: the piece's entry;
- `SegH.abandon`: `movb $1, 264(sa)`, the machine `sc.abandon`;
- `SegH.event`: an event pushed into the events' room, the machine `sc.event e`;
- `call_pre`: a call from a cut, its `SegCallPre`;
- `SegH.over`: `Segment::over(x)` (`OverSpec`), the machine `(sc.slot x).2` and RAX its cell;
- `SegH.grow`: `grow_one<Event>` (`EventGrowSpec`), the same machine with room for one event;
- `leaf_rsp`, `leaf_kept`, `panic_leaf`: a leaf's RSP and memory, the bounds panic.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Segments (SegMem Event)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **`grow_one<Event>` on the segment's events** (`RawVec<Event>::grow_one`, RDI the events'
`RawVecInner` at the segment's `0`): it returns with the same machine in tables with room for one
more event, or it stops. `growVec_seg` (`Arith/Bump.lean`) for the events gives it from
`GrowOneSpecFor eventGrowOneSym 32 8`. -/
def EventGrowSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ sa h (s : SegMem GPow) pg pgt ga n gh tb, SpecOrStop (Kraken.label! eventGrowOneSym)
    (fun m ↦ SegCallPre rt S σ sa h s pg pgt ga n gh tb m ∧ reg m .rdi = sa)
    (fun m m' ↦ SegCallPost rt S σ sa h s pg pgt ga n gh tb s (fun _ ↦ False)
      (fun h' _ ↦ s.seg.events.size < h'.x.events.cap.toNat) m m')

end

public section

variable [Host] {k : Nat} {r : PC}

namespace PC

variable {sc : SegMem GPow} {hc : SegHdrs} {d d' d1 d2 : MachineData}

/-- **The piece's entry**: the machine `s` in the tables `h`. -/
theorem SegH.init (P : r.Pre) : r.SegH r.s r.h r.m :=
  ⟨rfl, r.σ, r.tb, SegStep.of_writes (X := fun _ ↦ False) P.on.rt.2.1 P.on.rt.2.2.1
    P.on.rt.2.2.2.2.1 P.on.held.live (fun _ h ↦ h) (fun _ _ ↦ rfl) (fun _ h ↦ h.elim)
    (fun _ h ↦ h.elim) (fun _ _ _ _ h ↦ h) P.on.held rfl⟩

/-- **The abandoned flag set** (`movb $1, 264(sa)`), memory changed only in that byte: the
machine `sc.abandon`. -/
theorem SegH.abandon (P : r.Pre) (hS : r.SegH sc hc d) (hr : rspOf d = r.c.R)
    (hdf : d.df = false) (hk : Kept d.dmem d'.dmem)
    (hs : SameOutside d.dmem d'.dmem (InRange (r.c.sa + 264#64) 1))
    (h1 : d'.dmem.get? (r.c.sa + 264#64) = some 1) : r.SegH sc.abandon hc d' := by
  obtain ⟨hown, σc, tbc, hst⟩ := hS
  exact SegH.of_step P hown hst hr (abandon_step (W := r.W) (step_on P hst hr hdf) hk hs h1)
    (fun _ h ↦ h) rfl

/-- **An event pushed into the events' room**: memory changed only in the length (`16(sa)`), which
holds the length plus one, and the new element, which holds the event: the machine `sc.event e`. -/
theorem SegH.event (P : r.Pre) (hS : r.SegH sc hc d) (hr : rspOf d = r.c.R)
    (hdf : d.df = false) (hk : Kept d.dmem d'.dmem) {e : Event}
    (hlt : sc.seg.events.size < hc.x.events.cap.toNat)
    (hs : SameOutside d.dmem d'.dmem (fun p ↦ InRange (r.c.sa + 16#64) 8 p ∨
      InRange (hc.x.events.ptr + BitVec.ofNat 64 (32 * sc.seg.events.size)) 32 p))
    (hlen : WordAt d'.dmem (r.c.sa + 16#64) 8 (sc.seg.events.size + 1))
    (he : EventAt d'.dmem (hc.x.events.ptr + BitVec.ofNat 64 (32 * sc.seg.events.size)) e) :
    r.SegH (sc.event e) hc d' := by
  obtain ⟨hown, σc, tbc, hst⟩ := hS
  exact SegH.of_step P hown hst hr
    (event_step (W := r.W) (step_on P hst hr hdf) hk hlt hs hlen he) (fun _ h ↦ h) rfl

/-- **A call from a cut**: the machine at `d0` on its segment (RSP `R`), memory changed only in
the frame since, RSP `R - 8`: the callee's `SegCallPre` with `S` bytes of stack. -/
theorem call_pre (P : r.Pre) {σc : RtState} {tbc : Option GPowHdr}
    (hst : SegStep r.c.rt (r.c.S + 8) r.σ r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb
      r.W σc hc sc tbc r.m d) (hr : rspOf d = r.c.R) (hdf : d.df = false)
    (hr1 : rspOf d1 = r.c.R - 8#64) (hdf1 : d1.df = false) (hk : Kept d.dmem d1.dmem)
    (hw : SameOutside d.dmem d1.dmem (InRange (frameReg r.c.R).1 (frameReg r.c.R).2)) :
    SegCallPre r.c.rt r.c.S σc r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc d1 :=
  SegOn.call (step_on P hst hr hdf) (step_frameOk P hst) hr P.pre.align hr1 hdf1 hk hw

/-- **`Segment::over(x)`'s return**, `x` not own, called with the machine at `d1` on its segment
(RSP `R - 8`): the machine `(sc.slot x).2`, RAX the cell's place in its overlay bucket holding
`(sc.slot x).1`. -/
theorem SegH.over (P : r.Pre) {σc : RtState} {tbc : Option GPowHdr} {x : Nat}
    (hown : sc.seg.own = r.s.seg.own)
    (hst : SegStep r.c.rt (r.c.S + 8) r.σ r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb
      r.W σc hc sc tbc r.m d1) (hr1 : rspOf d1 = r.c.R - 8#64) (hx : sc.own x = false)
    (hp : SegCallPost r.c.rt r.c.S σc r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc
      (sc.over x).2 (fun _ ↦ False)
      (fun h' m' ↦ ∃ i ≤ h'.x.over.mask, (h'.x.over.ctrl i).toNat < 0x80 ∧
        h'.x.over.key i = x ∧ reg m' .rax = bucketAt h'.x.overCtrl i + 8#64 ∧
        CellAt m'.dmem (reg m' .rax) (sc.over x).1) d1 d2) :
    ∃ hc', r.SegH (sc.slot x).2 hc' d2 ∧ Saved d1 d2 ∧ d2.df = false ∧
      CellAt d2.dmem (reg d2 .rax) (sc.slot x).1 := by
  obtain ⟨σ', h', tb', hsv, hdf, hs, i, -, -, -, -, hcell⟩ := over_step hx hp
  refine ⟨h', SegH.call P hown hst hr1 hs (fun p hp ↦ .inl hp) ?_, hsv, hdf, hcell⟩
  rw [slot_over_eq hx]
  exact (over_fields sc x).1

/-- **`grow_one<Event>`'s return**, called with the machine at `d1` on its segment (RSP `R - 8`):
the same machine in tables `hc'` with room for one more event. -/
theorem SegH.grow (P : r.Pre) {σc : RtState} {tbc : Option GPowHdr}
    (hown : sc.seg.own = r.s.seg.own)
    (hst : SegStep r.c.rt (r.c.S + 8) r.σ r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb
      r.W σc hc sc tbc r.m d1) (hr1 : rspOf d1 = r.c.R - 8#64)
    (hp : SegCallPost r.c.rt r.c.S σc r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc sc
      (fun _ ↦ False) (fun h' _ ↦ sc.seg.events.size < h'.x.events.cap.toNat) d1 d2) :
    ∃ hc', r.SegH sc hc' d2 ∧ Saved d1 d2 ∧ d2.df = false ∧
      sc.seg.events.size < hc'.x.events.cap.toNat := by
  obtain ⟨σ', h', tb', hsv, hdf, hs, hlt⟩ := SegStep.of_post hp
  exact ⟨h', SegH.call P hown hst hr1 hs (fun p hp ↦ hp.elim .inl fun h ↦ h.elim) rfl, hsv, hdf,
    hlt⟩

/-! ## Leaves -/

variable {A : Cut2} {more : List (Nat × Nat)} {Q : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState} {S : SState} {O : BitVec 64 → Prop}

/-- **A leaf's RSP**, the frame's `8`: `R`. -/
theorem leaf_rsp (hrs : A.rs = rsFS ++ more) (hg : r.Gh g)
    (hm : Match (A.envAt k g st.data) S st'.data) (hrsp : S.reg .rsp = some (.ptr 0 8)) :
    rspOf st'.data = r.c.R := by
  show st'.data.regs.get64 .rsp = _
  rw [hm.regs .rsp _ hrsp]
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = r.c.R
  rw [base0 hrs hg]
  exact BitVec.sub_add_cancel _ _

/-- **A leaf's memory** keeps the entry's data memory. -/
theorem leaf_kept (hA : At2 k r.m 8 O NoH A Q g st)
    (hm : Match (A.envAt k g st.data) S st'.data) : Kept r.m.dmem st'.data.dmem :=
  hA.kept.trans (hm.kept_ro hA.wf)

/-- **The bounds panic** (`.LBB520_898`) from a leaf at RSP `R`: a stop entry. -/
theorem panic_leaf (hp : Placed ProverX64V3Clmul.Execute.SegmentsSegment.code k) (P : r.Pre)
    (hA : At2 k r.m 8 O NoH A Q g st) (hrs : A.rs = rsFS ++ more) (hg : r.Gh g)
    (hm : Match (A.envAt k g st.data) S st'.data) (hrsp : S.reg .rsp = some (.ptr 0 8))
    (hpc : st'.pc = Host.addrOf (k + panicAt)) :
    Eventually (step1 Host.exe) AtStop st' := by
  have hr := leaf_rsp hrs hg hm hrsp
  have hk := leaf_kept hA hm
  have hnwF : NoWrap (r.c.R - 8#64) 2808 := P.fr.noWrap
  obtain ⟨d, pc⟩ := st'
  dsimp only at hpc hr hk ⊢
  subst hpc
  have e : rspOf d - 8#64 = r.c.R - 8#64 := by rw [hr]
  exact stop898 hp (by rw [e]; exact fun i hi ↦ hk _ (P.fr.mapped i (by show i < 2808; omega)))
    (by rw [e]; unfold NoWrap at hnwF ⊢; omega)

end PC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB
