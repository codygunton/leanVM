module

public import Elf.X64.Sym.Cfg.Cut
public import Elf.X64.Sym.Cfg.Cut2
public import ProverAsm.Commit.X64.Mem
public import ProverAsm.Model.HashTable.Rehash
public import ProverAsm.Model.Segments.WalkEntries
public import ProverX64V3Clmul.Execute.ExecOnce.Contract
public import ProverX64V3Clmul.Execute.ExecOnce.ContractTail
public import ProverX64V3Clmul.Execute.FormatContract
public import ProverX64V3Clmul.Execute.SegRun.Launch.Keep
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.PreKeep
public import ProverX64V3Clmul.Execute.SegRun.Top.Safe
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Back
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Stack
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Swap
public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Field.Inv.Contract
public import ProverX64V3Clmul.Hints.Contract

/-!
# `segments::run` (x86-64): its precondition across a call that changes the objects

`walk::<Mem>` changes the objects and may build `TABLE`; the loop then goes on under the same
precondition at the new state. `Back`: what such a call leaves, beside `Sofar` before and after:
the runtime came to own bytes of the objects' old blocks `bl` only, memory changed only in what the
walk writes, `TABLE`'s memory and the stack, and each block of the new ones `nb` is an old one or was
handed out. `SegRunPre.back`: `segments::run`'s precondition after it.

The read-only facts of the precondition are about *static* bytes (`St`: data memory the runtime does
not own, off the stack, none the walk writes, none `TABLE`'s). `Back.static`: a static byte keeps
its value and is static after the call, and no block handed out holds it. The precondition's facts on
what the walk writes next (`wOk`) come back from `Sofar` and from the static bytes.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions LiveSwap)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr TableMem DlogTableAt TableStep tableNew OffTable ConstArea inRange_off0)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce
open ProverAsm.Commit.X64 (InRange.exists)
@[expose] public section
/-- **A static byte**: data memory the runtime does not own, off the call's stack, none the walk
writes, none `TABLE`'s. -/
def St [Host] (c : Ctx) (σ : RtState) (bl : List Region) (tb : Option GPowHdr) (d : DataMem)
    (p : BitVec 64) : Prop :=
  Good σ d p ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) p ∧ ¬ WalkMem.WalkW (c.virt d) bl p ∧
    ¬ TableMem tb p
end
public section
variable [Host] {c : Ctx} {σ σ' : RtState} {bl own nb : List Region} {tb tb' : Option GPowHdr}
  {d d' : DataMem} {x : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {p : BitVec 64}
/-- **The image's read-only data is static** at a cut that holds the precondition. -/
theorem image_static
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d))
    (hp : InRegions segRunImageRegions p) : St c σ bl tb d p := by
  have hla : LiveApart σ d := h.rt.2.2.1
  have hsw : NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8) :=
    noWrap_below h.rt.1.1 h.rt.1.2.1
  have tab : ∀ {rs : List Region}, OffTable tb rs → ∀ {r : Region}, r ∈ rs → NoWrap r.1 r.2 →
      InRange r.1 r.2 p → ¬ TableMem tb p := fun ho _ hr hn hq ↦
    offTable_byte h.table.1 hla ho hr hn hq
  have placed : ∀ {rs : List Region}, RoPlaced c.E c.S σ bl tb (c.virt d) rs → InRegions rs p →
      St c σ bl tb d p := fun hR hq ↦ by
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := hR.byte hq
    exact ⟨⟨h3, h1⟩, h2, h4, h5⟩
  obtain ⟨r, hr, hin⟩ := hp
  unfold segRunImageRegions at hr
  rcases List.mem_append.mp hr with hr | hr
  swap
  · rcases List.mem_append.mp hr with hr | hr
    · exact placed h.segRo.2.1 ⟨r, hr, hin⟩
    · exact placed h.segPools.2 ⟨r, hr, hin⟩
  rcases List.mem_append.mp hr with hr | hr
  swap
  · have hq : InRegions (ProverAsm.Statement.tableRegions runRoData) p := ⟨r, hr, hin⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    have hb := (h.runRo.1 t ht).2
    have hw := h.runRo.2.2 p hq
    have hno := h.runRo.2.1 p hq
    obtain ⟨i, hi, rfl⟩ := InRange.exists hin
    exact ⟨⟨hno, hb.1 i hi⟩,
      ProverAsm.Commit.X64.not_inRange_of_apart' hb.2.2 hb.2.1 hsw hin,
      hw.1, hw.2.1⟩
  rcases List.mem_append.mp hr with hr | hr
  swap
  · have hw := h.errConsts.2.2 p ⟨r, hr, hin⟩
    have ht := tab h.errConsts.2.1 hr (h.errConsts.1.2 r hr).1 hin
    obtain ⟨i, hi, rfl⟩ := InRange.exists hin
    have hs := constArea_safe0 hsw (h.errConsts.1.2 r hr) hin
      (errBytesAt_mapped h.errConsts.1.1 hr i hi)
    exact ⟨hs.1, hs.2, hw.1, ht⟩
  rcases List.mem_append.mp hr with hr | hr
  · have ht := tab h.roTable hr (h.ro r hr).2.1 hin
    have hw : ¬ WalkMem.WalkW (c.virt d) bl p := fun hw ↦ (h.wOk p hw).2.2.2.2.2.1 r hr hin
    obtain ⟨i, hi, rfl⟩ := InRange.exists hin
    have hs := constArea_safe0 hsw ⟨(h.ro r hr).2.1, (h.ro r hr).2.2.1, (h.ro r hr).2.2.2⟩ hin
      ((h.ro r hr).1 i hi)
    exact ⟨hs.1, hs.2, hw, ht⟩
  have key : ConstArea σ (c.virt d) (c.S + segRunFrame) r.1 r.2 → (d.get? p).isSome →
      ¬ WalkMem.WalkW (c.virt d) bl p → St c σ bl tb d p := fun hA hm hw ↦
    have hs := constArea_safe0 hsw hA hin hm
    ⟨hs.1, hs.2, hw, tab h.constsTable hr hA.1 hin⟩
  rcases List.mem_append.mp hr with hr' | hr'
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr'
    refine key (h.consts.1.1 l hl).2.2 ?_ fun hw ↦ (h.wOk p hw).2.2.2.2.2.2.1 l hl hin
    obtain ⟨i, hi, rfl⟩ := InRange.exists hin
    have e : d.get? (addrOf l + BitVec.ofNat 64 i) = _ :=
      (h.consts.1.1 l hl).1 i (by simpa [Field.Inv.spillBytes] using hi)
    rw [e]
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl
    · refine key h.consts.1.2.2 ?_ fun hw ↦ (h.wOk p hw).2.2.2.2.2.2.2.1 hin
      obtain ⟨i, hi, rfl⟩ := InRange.exists hin
      exact frob_mapped h.consts.1.2.1.1 hi
    · refine key h.consts.2.2.1 ?_ fun hw ↦ (h.wOk p hw).2.2.2.2.2.2.2.2.1 hin
      obtain ⟨i, hi, rfl⟩ := InRange.exists hin
      exact h.consts.2.1.1.1 i hi
    · refine key h.consts.1.2.1.2.1.2 ?_ fun hw ↦ (h.wOk p hw).2.2.2.2.2.2.2.2.2.1 hin
      obtain ⟨i, hi, rfl⟩ := InRange.exists hin
      exact h.consts.1.2.1.2.1.1 i hi
/-- **The shared reads are static.** -/
theorem reads_static
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d))
    (hp : c.K.reads p) : St c σ bl tb d p :=
  have ⟨h1, h2, h3, h4⟩ := h.readsOk p hp
  ⟨⟨h2, h1⟩, h3, fun hw ↦ (h.wOk p hw).2.2.1 hp, h4⟩
end
end ProverX64V3Clmul.Execute.SegRun.Top.Serial
